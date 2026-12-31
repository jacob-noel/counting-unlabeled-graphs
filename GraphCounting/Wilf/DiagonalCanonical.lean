module

public import GraphCounting.Wilf.DiagonalPlace

/-! # Checking a labeled square and recovering each pair from its order -/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Diagonal

open Finset Drawing Tiles
open scoped Classical

variable {V α : Type} [DecidableEq V] [Fintype V] {m : ℕ}
  (e : Listing V m) (B : Square m (Tile α))

private theorem endpoints (odd : m = 2*(m/2)+1) (c : Tag) :
    ((draw e B).chosen c).card = m/2 ∧ Separate ((draw e B).chosen c) := by
  let i (k : Fin (m/2)) : Fin m := ⟨2*k.val + c.2.toNat, by
    cases h : c.2 <;> simp <;> omega⟩
  let j (k : Fin (m/2)) : Fin m := ⟨(i k).val + 1, by
    simp [i]; cases h : c.2 <;> simp <;> omega⟩
  let p (k : Fin (m/2)) := (e (c.1,i k), e (c.1,j k))
  have left : Function.Injective (fun k => (p k).1) := by
    intro k l h
    have := congrArg Fin.val (Prod.mk.inj (e.injective h)).2
    dsimp [i] at this
    omega
  have right : Function.Injective (fun k => (p k).2) := by
    intro k l h
    have := congrArg Fin.val (Prod.mk.inj (e.injective h)).2
    dsimp [j,i] at this
    omega
  have eq : (draw e B).chosen c = univ.image p := by
    ext u
    rw [chosen,mem_filter,and_iff_right (mem_univ _),mem_image]
    constructor
    · obtain ⟨x,y⟩ := u
      obtain ⟨⟨a,r⟩,rfl⟩ := e.surjective x
      obtain ⟨⟨b,s⟩,rfl⟩ := e.surjective y
      rintro ⟨col, ar⟩
      change (draw e B).Arrow (e (a,r)) (e (b,s)) at ar
      have ax := ((base_draw e B odd).arrow ar).1
      rw [(order_draw e B).axis,(order_draw e B).axis] at ax
      subst b
      rw [(order_draw e B).arrow] at ar
      have same : a = c.1 ∧ parity r = c.2 := by simpa [code,Prod.ext_iff] using col
      let k : Fin (m/2) := ⟨r.val/2,by omega⟩
      have hr : i k = r := by
        apply Fin.ext
        simp [i,k,← same.2,parity]
        by_cases h : r.val%2 = 1 <;> simp [h] <;> omega
      have hs : j k = s := Fin.ext (by simp [j,hr,ar])
      exact ⟨k,mem_univ _,by simp [p,hr,hs,same.1]⟩
    · rintro ⟨k,_,rfl⟩
      refine ⟨?_, ((order_draw e B).arrow _ _ _).mpr rfl⟩
      simp only [p,color_at,code,Prod.ext_iff]
      cases h : c.2 <;> simp [parity,i,h]
  rw [eq]
  constructor
  · rw [card_image_of_injective _ (fun _ _ h => left (congrArg Prod.fst h)),card_univ,Fintype.card_fin]
  · constructor
    · intro x hx y hy h
      obtain ⟨k,_,rfl⟩ := mem_image.mp hx
      obtain ⟨l,_,rfl⟩ := mem_image.mp hy
      exact congrArg _ (left h)
    · intro x hx y hy h
      obtain ⟨k,_,rfl⟩ := mem_image.mp hx
      obtain ⟨l,_,rfl⟩ := mem_image.mp hy
      exact congrArg _ (right h)

variable [Nonempty α]

omit [DecidableEq V] [Fintype V] [Nonempty α] in
theorem sign_zero (i j : Fin m) : sign i j = 1 ↔ i = j := by
  unfold sign
  split_ifs <;> omega

theorem tests_draw (odd : m = 2*(m/2)+1) : (draw e B).Tests m := by
  have h := base_draw e B odd
  refine ⟨h, fun c => (h.oriented_arrows c).1.trans (endpoints e B odd c).1,
    fun c => (h.oriented_arrows c).2.mpr (endpoints e B odd c).2, ?_, ?_⟩
  all_goals
    let p := fun i => (e (false,i),e (true,i))
    have eq : (draw e B).zeroes false = univ.image p := by
      ext ⟨x,y⟩
      obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective x
      obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective y
      cases a <;> cases b <;>
        simp [zeroes,(order_draw e B).axis,sign_zero,p]
  · rw [(h.oriented_zero false).1,eq,card_image_of_injective,card_univ,Fintype.card_fin]
    exact fun _ _ h => (Prod.mk.inj (e.injective (Prod.mk.inj h).1)).2
  · rw [(h.oriented_zero false).2,eq]
    constructor <;> intro x hx y hy he <;>
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx <;>
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy <;>
      exact congrArg p (Prod.mk.inj (e.injective he)).2

variable {e} {d : Drawing V α} {R : Rules α}

theorem Tests.restore (h : d.Tests m) (odd : m = 2*(m/2)+1) (all : d.complete R)
    (o : d.Ordered e) : d = draw e (fun i j => (d.get (e (false,i)) (e (true,j))).2) := by
  let B : Square m (Tile α) := fun i j => (d.get (e (false,i)) (e (true,j))).2
  have col (x : Position m) : d.color (e x) = code x := h.colors odd o _ _
  have same (a : Bool) (i j : Fin m) : d.edge (e (a,i)) (e (a,j)) = write B (a,i) (a,j) := by
    have ax : d.axis (e (a,i)) = d.axis (e (a,j)) := (o.axis _ _).trans (o.axis _ _).symm
    have to' := o.arrow a i j
    have from' := o.arrow a j i
    rcases h.same ax with ⟨ce,f⟩|⟨ne,plain|arr|arr⟩
    · simp [col,code] at ce
      simp [f,write,code,col,ce]
    · have notto : ¬d.Arrow (e (a,i)) (e (a,j)) := by simp [Arrow,plain]
      have notfrom : ¬d.Arrow (e (a,j)) (e (a,i)) := by rw [Arrow,d.symm,plain]; simp
      simp [bit,col,code] at ne
      simp [write,plain,mt to'.mpr notto,mt from'.mpr notfrom,ne,o.axis]
    · rw [arr,col]
      exact ((write_arrow B _ _ _).mpr (to'.mp arr)).symm
    · rw [d.symm,arr,col,write_symm]
      exact ((write_arrow B _ _ _).mpr (from'.mp arr)).symm
  have diff (i j : Fin m) : d.edge (e (false,i)) (e (true,j)) = write B (false,i) (true,j) := by
    rw [h.row (o.axis _ _) (o.axis _ _)]
    have eq := congrFun (congrFun (h.signs odd all o) i) j
    change (d.get (e (false,i)) (e (true,j))).1 = sign i j at eq
    simp only [bit,col,code,write,B,Bool.false_eq_true,ite_false,← eq,Prod.mk.eta]
  have edge (x y : V) : d.edge x y = (draw e B).edge x y := by
    obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective y
    rw [edge_at]
    cases a <;> cases b
    · exact same _ _ _
    · exact diff _ _
    · rw [d.symm,write_symm]; exact diff _ _
    · exact same _ _ _
  have color : d.color = (draw e B).color := by
    funext x
    obtain ⟨p,rfl⟩ := e.surjective x
    rw [col,color_at]
  have label : d.label = (draw e B).label := by
    funext s
    obtain ⟨x,y,ne,rfl⟩ := pair_cases s
    rw [edge_pair,edge_pair,edge]
  exact congrArg₂ Drawing.mk color label

end GraphCounting.Wilf.Diagonal
