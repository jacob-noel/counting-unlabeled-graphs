module

public import GraphCounting.Wilf.DiagonalPaths

/-! # The unique labeling attached to an ordered pair of axes and a square -/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Diagonal

open Finset Tiles Drawing
open scoped Classical

variable {V α : Type} {m : ℕ}

abbrev Position (m : ℕ) := Bool × Fin m

def code (x : Position m) : Tag := (x.1,parity x.2)

/-- Same-axis pairs have no orientation unless their indices are consecutive. -/
def write (B : Square m (Tile α)) (x y : Position m) : Edge α :=
  if x.1 = y.1 then
    if parity x.2 = parity y.2 then .filler (code x)
    else if x.2.val+1 = y.2.val then .arrow (code x)
    else if y.2.val+1 = x.2.val then .arrow (code y)
    else .plain x.1
  else if x.1 then .cell (parity y.2) (parity x.2) (sign y.2 x.2,B y.2 x.2)
  else .cell (parity x.2) (parity y.2) (sign x.2 y.2,B x.2 y.2)

theorem write_symm (B : Square m (Tile α)) (x y : Position m) :
    write B x y = write B y x := by
  unfold write code
  by_cases eq : x.1 = y.1
  · rw [eq]
    by_cases bit : parity x.2 = parity y.2
    · simp [bit]
    simp [bit,Ne.symm bit]
    split_ifs <;> first | rfl | omega
  · cases hx : x.1 <;> cases hy : y.1 <;> simp_all

theorem write_perm (B : Square m (Tile α)) (x y : Position m) :
    permits (code x) (write B x y) := by
  unfold write code
  split_ifs <;> simp [permits] <;> grind

theorem write_fill (B : Square m (Tile α)) (x y : Position m) (c : Tag) :
    write B x y = .filler c ↔ code x = c ∧ code y = c := by
  unfold write code
  split_ifs <;> simp [Prod.ext_iff] <;> grind

theorem write_arrow (B : Square m (Tile α)) (a : Bool) (i j : Fin m) :
    write B (a,i) (a,j) = .arrow (code (a,i)) ↔ i.val+1 = j.val := by
  have flip (eq : i.val+1 = j.val) : parity i ≠ parity j := by simp [parity_step eq]
  simp only [write,code,ite_true]
  split_ifs <;> simp [Prod.ext_iff] <;> grind

variable [DecidableEq V]

def draw (e : Listing V m) (B : Square m (Tile α)) : Drawing V α :=
  ⟨fun x => code (e.symm x),fun s =>
    let p := (pair_cases s).choose
    let q := (pair_cases s).choose_spec.choose
    write B (e.symm p) (e.symm q)⟩

variable (e : Listing V m) (B : Square m (Tile α))

theorem edge_draw (x y : V) : (draw e B).edge x y = write B (e.symm x) (e.symm y) := by
  by_cases h : x = y
  · subst y
    simp [edge,draw,write]
  rw [← edge_pair _ _ _ h]
  let s := pair x y h
  obtain ⟨hne,eq⟩ := (pair_cases s).choose_spec.choose_spec
  change write B _ _ = _
  rcases pair_eq.mp eq with ⟨a,b⟩|⟨a,b⟩
  · exact congrArg₂ (fun p q => write B (e.symm p) (e.symm q)) a.symm b.symm
  · rw [write_symm]
    exact congrArg₂ (fun p q => write B (e.symm p) (e.symm q)) a.symm b.symm

@[simp] theorem edge_at (x y : Position m) : (draw e B).edge (e x) (e y) = write B x y := by
  simp [edge_draw]

@[simp] theorem color_at (x : Position m) : (draw e B).color (e x) = code x := by
  simp [draw]

theorem order_draw : (draw e B).Ordered e where
  axis a i := by rw [axis,color_at]; rfl
  arrow a i j := by rw [Arrow,edge_at,color_at,write_arrow]

@[simp] theorem get_at [Nonempty α] (i j : Fin m) :
    (draw e B).get (e (false,i)) (e (true,j)) = (sign i j,B i j) := by
  rw [Drawing.get,edge_at]
  rfl

variable [Fintype V]

theorem parity_count (odd : m = 2*(m/2)+1) (b : Bool) :
    #{i : Fin m | parity i = b} = quota m b := by
  rw [← card_range (quota m b)]
  apply card_bij (fun i _ => i.val/2)
  · intro i hi
    have := (mem_filter.mp hi).2
    rw [mem_range]
    cases b <;> simp [parity,quota] at * <;> omega
  · intro i hi j hj eq
    have ei := (mem_filter.mp hi).2
    have ej := (mem_filter.mp hj).2
    cases b <;> simp [parity] at ei ej <;> omega
  · intro n hn
    rw [mem_range] at hn
    let i := 2*n+b.toNat
    have lt : i < m := by cases b <;> simp [quota,i] at * <;> omega
    exact ⟨⟨i,lt⟩,mem_filter.mpr ⟨mem_univ _, by cases b <;> simp [parity,i]⟩,
      by cases b <;> simp [i]; omega⟩

theorem base_draw (odd : m = 2*(m/2)+1) : (draw e B).Base m := by
  have points (c : Tag) : num (draw e B).color (· = c) = quota m c.2 := by
    rw [num,← parity_count odd c.2]
    symm
    apply card_bij (fun i _ => e (c.1,i))
    · intro i hi
      simp [code,(mem_filter.mp hi).2]
    · exact fun _ _ _ _ eq => (Prod.mk.inj (e.injective eq)).2
    · intro x hx
      obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective x
      have hcol : (draw e B).color (e (a,i)) = c := (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hx |>.2
      obtain ⟨ha,hb⟩ := (show a = c.1 ∧ parity i = c.2 by
        simpa [code,Prod.ext_iff] using hcol)
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hb⟩,by rw [ha]⟩
  refine ⟨points,?_,?_⟩
  · intro c
    let S := univ.filter fun x => (draw e B).color x = c
    have size : S.card = quota m c.2 := by simpa [S,num] using points c
    have iff (s : Pairs V) : (draw e B).label s = .filler c ↔ s.val ⊆ S := by
      obtain ⟨x,y,h,rfl⟩ := pair_cases s
      rw [edge_pair,edge_draw,write_fill]
      rw [pair,insert_subset_iff,singleton_subset_iff,mem_filter,mem_filter]
      simp [draw]
    rw [← size,← card_powersetCard,num]
    apply card_bij (fun s _ => s.val)
    · intro s hs
      exact mem_powersetCard.mpr ⟨(iff s).mp (mem_filter.mp hs).2,s.property⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro s hs
      obtain ⟨sub,eq⟩ := mem_powersetCard.mp hs
      exact ⟨⟨s,eq⟩,mem_filter.mpr ⟨mem_univ _,(iff _).mpr sub⟩,rfl⟩
  · intro v s hv
    obtain ⟨x,y,h,rfl⟩ := pair_cases s
    rw [edge_pair,edge_draw]
    rcases (show v = x ∨ v = y by simpa [pair] using hv) with rfl|rfl
    · exact write_perm _ _ _
    · rw [write_symm]
      exact write_perm _ _ _

end GraphCounting.Wilf.Diagonal
