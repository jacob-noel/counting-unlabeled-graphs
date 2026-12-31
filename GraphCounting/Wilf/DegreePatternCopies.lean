module

public import GraphCounting.Wilf.DegreePatternScore

/-! # The second stage of Table 11.1 inside the five-stage network

The grid, depth and first rank specify the node. We verify the image of
this description and compare the local score with the carry of that
same node in the entire network. The only arithmetic input is the
projected cost product at a cut with a retained completion.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine.PatternJoin

open Insertion.Strip LocalDivision Fourier
open scoped Classical

variable {n a h k : ℕ} [Fact h.Prime] {S : Finset ℕ}
    (ha : 0 < a) (hn : n < h)

abbrev tree (k : ℕ) (S : Finset ℕ) :=
  (Table.patternTree n ha k h).tree (Table.join_patterns a k S hn)

def address (v : (tree ha hn k S).stage.Node) : Table.EmptyAt n h × ℕ × ℕ :=
  let t := (tree ha hn k S).label v
  (t.1,treeCode n a k (header t.1.1) (t.2.map letterCode))

theorem read_iff (b : Table.Sides n) (x : Table.GridAt h b) (p : ℕ × ℕ) (w : List ℕ) :
    treeRead n a k (header b) p = (true,w) ↔
      ∃ v : (tree ha hn k S).stage.Node, address ha hn v = (⟨b,x⟩,p) ∧
        ((tree ha hn k S).label v).2.map letterCode = w := by
  rw [treeRead_iff b ha k x]
  let T := tree ha hn k S
  constructor
  · rintro ⟨u,valid,rfl,rfl⟩
    obtain ⟨v,eq⟩ := (T.complete _ _).mpr valid
    exact ⟨v,by simp only [address,show (tree ha hn k S).label v = _ from eq],
      by rw [show (tree ha hn k S).label v = _ from eq]⟩
  · rintro ⟨v,eq,rfl⟩
    have valid := T.valid v
    have data := Prod.mk.inj eq
    change (Table.patternTree n ha k h).valid (T.label v).1 (T.label v).2 at valid
    rw [show (T.label v).1 = ⟨b,x⟩ from data.1] at valid
    refine ⟨_,valid,rfl,?_⟩
    rw [← data.2]
    change treeCode n a k (header b) ((T.label v).2.map letterCode) =
      treeCode n a k (header (T.label v).1.1) ((T.label v).2.map letterCode)
    rw [show (T.label v).1 = ⟨b,x⟩ from data.1]

theorem read_address (v : (tree ha hn k S).stage.Node) :
    treeRead n a k (header (address ha hn v).1.1) (address ha hn v).2 =
      (true,((tree ha hn k S).label v).2.map letterCode) :=
  (read_iff ha hn (S := S) _ (address ha hn v).1.2 _ _).mpr ⟨v,rfl,rfl⟩

theorem address_injective :
    Function.Injective (address ha hn (k := k) (S := S)) := by
  intro v v' e
  have eq := read_address ha hn v
  rw [e,read_address] at eq
  apply (tree ha hn k S).unique
  have root := congrArg Prod.fst e
  exact Prod.ext root
    ((List.map_injective_iff.mpr letterCode_injective) (Prod.mk.inj eq).2.symm)

variable (pos : 0 < n) (wide : degreeCap n + 2*n < h)
    (hs : ∀ d ∈ S, d < n) (bound : ∀ d ∈ S, min d (n-1-d) ≤ k)

/-- Put the node of the reversed pattern tree into the full network. -/
def node (v : (tree ha hn k S).stage.Node) :
    (Table.network pos ha wide hs bound).Node := .inr (.inl v)

variable (b : Table.Sides n) (x : Table.GridAt h b)
    (product : List ℕ → ℕ) (reads : ReadsProduct ha k S hn b x product)

include reads in
theorem excess (v : (tree ha hn k S).stage.Node) (base : (address ha hn v).1 = ⟨b,x⟩) :
    (Table.network pos ha wide hs bound).excess (node ha hn pos wide hs bound v) =
      joinExcess n a k (header b) product (((tree ha hn k S).label v).2.map letterCode) := by
  unfold node Table.network
  erw [Stage.network_excess]
  unfold Table.calculation
  erw [Stage.excess_right,Stage.excess_left,Stage.excess_reverse]
  let T := tree ha hn k S
  let r := fun t : Base n h => ((project n.factorial h t).val : ℤ)
  change -T.stage.excess r v = _
  have label : T.label v = (⟨b,x⟩,(T.label v).2) := Prod.ext base rfl
  rw [T.excess r (by simp [r]),label,joinExcess_eq ha k S hn b x product reads]

include reads in
theorem score (v : (tree ha hn k S).stage.Node) (p : ℕ × ℕ)
    (eq : address ha hn v = (⟨b,x⟩,p)) (i : ℕ) :
    let G := Table.network pos ha wide hs bound
    let z := G.carry (node ha hn pos wide hs bound v)
    joinScore n a k (header b) product p i = if i < z.natAbs then z.sign else 0 := by
  let G := Table.network pos ha wide hs bound
  let j := node ha hn pos wide hs bound v
  have read := read_address ha hn v
  rw [eq] at read
  have base := congrArg Prod.fst eq
  have mul : joinExcess n a k (header b) product (((tree ha hn k S).label v).2.map letterCode) =
      (n.factorial : ℤ) * G.carry j :=
    (excess ha hn pos wide hs bound b x product reads v base).symm.trans (G.mul_carry j).symm
  rw [joinScore]
  dsimp only
  rw [read]
  dsimp only
  rw [mul,Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_div_cancel_left _ (Nat.factorial_pos n),
    Int.sign_mul,Int.sign_eq_one_of_pos (Int.natCast_pos.mpr (Nat.factorial_pos n)),one_mul]
  rfl

include reads in
theorem score_copy (v : (tree ha hn k S).stage.Node) (p : ℕ × ℕ)
    (eq : address ha hn v = (⟨b,x⟩,p))
    (i : Fin ((Table.network pos ha wide hs bound).carry (node ha hn pos wide hs bound v)).natAbs) :
    joinScore n a k (header b) product p i.val =
      (Table.network pos ha wide hs bound).sign ⟨node ha hn pos wide hs bound v,i⟩ := by
  rw [score ha hn pos wide hs bound b x product reads v p eq,ite_eq_left i.isLt]
  rfl

include reads in
theorem score_invalid (p : ℕ × ℕ) (i : ℕ)
    (bad : ¬∃ v : (tree ha hn k S).stage.Node, address ha hn v = (⟨b,x⟩,p) ∧
      i < ((Table.network pos ha wide hs bound).carry (node ha hn pos wide hs bound v)).natAbs) :
    joinScore n a k (header b) product p i = 0 := by
  by_cases ok : (treeRead n a k (header b) p).1 = true
  · obtain ⟨v,eq,_⟩ := (read_iff ha hn (S := S) b x p _).mp (Prod.ext ok rfl)
    rw [score ha hn pos wide hs bound b x product reads v p eq,ite_eq_right (fun lt => bad ⟨v,eq,lt⟩)]
  · simp [joinScore,ok]

end GraphCounting.Wilf.Degrees.Reserve.Machine.PatternJoin
