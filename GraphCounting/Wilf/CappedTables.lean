module

public import GraphCounting.Complexity.BatchList
public import GraphCounting.Wilf.CappedGraph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! # One interval for all the answers in Lemma 2.1 and Proposition 3.1

At order N, each entry is the integer numerator with denominator N!.
The identities `cast_layerCount` and `cast_count` identify these entries
with the rational sums in the paper. Every coordinate of a table is
decoded from the same reply list.
-/

@[expose] public section

namespace GraphCounting.Wilf.Capped

open Turing.MultiTapeTM ComputableInPolyTime

theorem nodup_orders (J : ℕ) : (orders J).Nodup :=
  List.nodup_range.map (fun _ _ h => Nat.add_left_cancel h)

/-- The four unary parameters of Lemma 2.1, with j = −ρ.
The sample interval is independent of the target cap c. -/
structure Target where
  m : ℕ
  j : ℕ
  c : ℕ
  J : ℕ
  positive : 0 < m
  offset : j ≤ m*c
  size : m ≤ J
  loss : j ≤ J

def Target.parameters : Target ↪ (ℕ × ℕ) × (ℕ × ℕ) where
  toFun x := ((x.m,x.j),(x.c,x.J))
  inj' := by
    rintro ⟨m,j,c,J,_,_,_,_⟩ ⟨m',j',c',J',_,_,_,_⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := h
    rfl

abbrev encTarget := Target.parameters.trans (encProd encRequest encRequest)

theorem parameters_poly :
    ComputableInPolyTime Target.parameters encTarget (encProd encRequest encRequest) :=
  (show ComputableInPolyTime id encTarget encTarget from id').of_enc_eq (fun _ => rfl)

def decodeLayers (x : Target) (answers : List ℕ) :=
  (List.range (x.J+1)).map fun d =>
    decodeLayer x.m x.j x.c x.J d (fun i => answers.getD i 0)

theorem decodeLayers_eq (x : Target) :
    decodeLayers x ((requests x.m x.j x.J).map (Function.uncurry count)) =
      (List.range (x.J+1)).map (layerCount (x.m*x.c-x.j) x.c x.m) := by
  apply List.map_congr_left
  intro d hd
  exact requests_eq x.positive (Nat.sub_add_cancel x.offset) x.size x.loss
    (Nat.le_of_lt_succ (List.mem_range.mp hd))

theorem decodeLayers_poly :
    ComputableInPolyTime (Function.uncurry decodeLayers) (encProd encTarget (encList encNat))
      (encList encNat) := by
  let input := encProd encTarget (encList encNat)
  have p := parameters_poly.comp (fst encTarget (encList encNat))
  have a := snd encTarget (encList encNat)
  unfold Function.uncurry decodeLayers
  apply mapWithInput (range.comp (unary_add' p.snd'.snd' (const 1)))
  have base := fst input encUnary
  have args := p.comp base
  have answer := a.comp (base.comp (fst (encProd input encUnary) encUnary))
  have value := decodeLayer_poly args.fst'.fst' args.fst'.snd' args.snd'.fst' args.snd'.snd'
    (snd input encUnary)
    (reply := fun t i => t.1.2.getD i 0)
    (listGetDWithInput answer (snd (encProd input encUnary) encUnary) 0)
  exact value

/-- Lemma 2.1, with entries in increasing order of loss from 0 to J. -/
noncomputable def layersBatch :
    BatchList encTarget encUnary
      (fun x => (List.range (x.J+1)).map (layerCount (x.m*x.c-x.j) x.c x.m))
      unaryCount where
  queries x := (requests x.m x.j x.J).map UnaryPair.pack
  width x := layerWidth x.m x.J
  decode := Function.uncurry decodeLayers
  queries_poly := (map UnaryPair.pack_poly).comp
    (requests_poly parameters_poly.fst'.fst' parameters_poly.fst'.snd' parameters_poly.snd'.snd')
  width_poly := layerWidth_poly parameters_poly.fst'.fst' parameters_poly.snd'.snd'
  decode_poly := decodeLayers_poly
  size := by
    intro x p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
    rw [unaryCount, Function.comp_apply, UnaryPair.unpack_pack]
    exact count_size ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left x.m (mem_orders.mp hc).2)) _
  correct x := by
    simp only [unaryCount, List.map_map, Function.comp_def, UnaryPair.unpack_pack]
    exact decodeLayers_eq x

theorem layersBatch_interval (x : Target) :
    layersBatch.queries x = (orders x.J).map (fun c => UnaryPair.pack (x.m*c-x.j,c)) ∧
    (layersBatch.queries x).length = 2*x.J+1 ∧ (layersBatch.queries x).Nodup := by
  have eq : layersBatch.queries x = (orders x.J).map (fun c => UnaryPair.pack (x.m*c-x.j,c)) :=
    List.map_map
  rw [eq]
  refine ⟨rfl, (List.length_map _).trans (length_orders _), (nodup_orders x.J).map ?_⟩
  intro i j h
  exact congrArg Prod.snd ((Function.LeftInverse.injective UnaryPair.unpack_pack) h)

/-- Read all the decoded numerators over the common denominator N!. -/
theorem layersBatch_values (x : Target) :
    let n := x.m*x.c-x.j
    let answers := (layersBatch.queries x).map unaryCount
    (layersBatch.decode (x,answers)).map (fun v : ℕ => (v : ℚ) / n.factorial) =
      (List.range (x.J+1)).map fun d => ∑ s ∈ layer n x.c x.m d, weight s := by
  dsimp only
  rw [layersBatch.correct, List.map_map]
  apply List.map_congr_left
  intro d _
  rw [Function.comp_apply, cast_layerCount,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- Row N lists the caps 0 through N, including the row (0,0). -/
def capTargets (J : ℕ) :=
  (List.range (J+1)).flatMap fun n => (List.range (n+1)).map (n, ·)

theorem mem_capTargets {J n c : ℕ} : (n,c) ∈ capTargets J ↔ c ≤ n ∧ n ≤ J := by
  simp [capTargets, and_comm]

theorem nodup_capTargets (J : ℕ) : (capTargets J).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ _ => List.nodup_range.map (fun _ _ h => congrArg Prod.snd h), ?_⟩
  apply List.nodup_range.imp
  intro n m ne p hn hm
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hn
  obtain ⟨_,_,e⟩ := List.mem_map.mp hm
  exact ne (congrArg Prod.fst e.symm)

theorem cutoff_capTargets {J : ℕ} (hJ : 1 ≤ J) : cutoff (capTargets J) = J :=
  le_antisymm (cutoff_le hJ (fun _ hp => (mem_capTargets.mp hp).2))
    (le_cutoff (p := (J,0)) (mem_capTargets.mpr ⟨Nat.zero_le _, le_rfl⟩))

theorem capTargets_poly :
    ComputableInPolyTime capTargets encUnary (encList encRequest) := by
  unfold capTargets
  apply flatMapWithInput (range.comp (unary_add' id' (const 1)))
  have n := snd encUnary encUnary
  apply mapWithInput (range.comp (unary_add' n (const 1)))
  exact (n.comp (fst encRequest encUnary)).prod (snd encRequest encUnary)

/-- Proposition 3.1. The same maximum-order rule as in §7 takes
the entire triangle of requests to a single interval of graph orders. -/
noncomputable def capsBatch :
    BatchList encUnary encUnary
      (fun J => (capTargets J).map (Function.uncurry count)) u where
  queries J := orders (cutoff (capTargets J))
  width J := graphWidth (cutoff (capTargets J))
  decode p := capAnswers (capTargets p.1) p.2
  queries_poly := orders_poly (cutoff_poly capTargets_poly)
  width_poly := graphWidth_poly (cutoff_poly capTargets_poly)
  decode_poly := capAnswers_poly (capTargets_poly.comp (fst encUnary (encList encNat)))
    (snd encUnary (encList encNat))
  size _ n hn := (graph_bits n).trans
    (Nat.add_le_add_right (Nat.choose_le_choose _ (mem_orders.mp hn).2) _)
  correct J := capAnswers_eq (capTargets J)

theorem capsBatch_interval {J : ℕ} (hJ : 1 ≤ J) :
    capsBatch.queries J = orders J ∧ (capsBatch.queries J).length = 2*J+1 ∧
    (capsBatch.queries J).Nodup := by
  have eq : capsBatch.queries J = orders J := congrArg orders (cutoff_capTargets hJ)
  exact ⟨eq, by rw [eq, length_orders], eq.symm ▸ nodup_orders J⟩

/-- The order in each row fixes its denominator. -/
theorem capsBatch_values {J : ℕ} (hJ : 1 ≤ J) :
    (capTargets J).zipWith (fun p (v : ℕ) => (v : ℚ) / p.1.factorial)
      (capsBatch.decode (J,(orders J).map u)) =
        (capTargets J).map (Function.uncurry F) := by
  rw [← (capsBatch_interval hJ).1, capsBatch.correct, List.zipWith_map_right, List.zipWith_self]
  apply List.map_congr_left
  rintro ⟨n,c⟩ _
  simp only [Function.uncurry_apply_pair, cast_count]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

end GraphCounting.Wilf.Capped
