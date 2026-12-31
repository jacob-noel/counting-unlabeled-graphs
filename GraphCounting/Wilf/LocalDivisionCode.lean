module

public import GraphCounting.Wilf.LocalDivisionAddress
public import GraphCounting.Wilf.LocalDivisionBudget

/-! # The fixed-width code for a graph carry

The three initial fields are a direction, a depth and the copy index.
A row records a complete type and the partial grid tuple. A column
records a complete tuple and the partial type. Unused fields are zero.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.LocalDivision.Unrestricted

variable {n h : ℕ} {β : Type}

namespace Code

def pad (k : ℕ) (u : List ℕ) := u ++ List.replicate (k-u.length) 0

theorem pad_unique {k : ℕ} {u v : List ℕ} (len : u.length = v.length)
    (eq : pad k u = pad k v) : u = v :=
  List.append_inj_left eq len

def grid (e : β ≃ Fin h) (y : β) := (e y).val

def fields (e : β ≃ Fin h) (i : ℕ) : Address n β → List ℕ
  | .inl (s,u) => 0 :: u.length :: i ::
      (List.ofFn (fun k => (multiplicity s k).val) ++ pad (n+1) (u.map (grid e)))
  | .inr (y,u) => 1 :: u.length :: i ::
      (List.ofFn (fun k => grid e (y k)) ++ pad n (u.map Fin.val))

theorem length (e : β ≃ Fin h) (hn : 0 < n) (i : ℕ) (z : Address n β) (ok : valid hn z) :
    (fields e i z).length = fieldCount n := by
  rcases z with ⟨s,u⟩ | ⟨y,u⟩
  · have le : u.length ≤ n := ok.1
    simp only [fields, pad, List.length_cons, List.length_append, List.length_ofFn,
      List.length_map, List.length_replicate, fieldCount]
    omega
  · have le : u.length ≤ n-1 := ok.1
    simp only [fields, pad, List.length_cons, List.length_append, List.length_ofFn,
      List.length_map, List.length_replicate, fieldCount]
    omega

theorem fits (e : β ≃ Fin h) (hn : 0 < n) (i : ℕ) (hi : i < base n h)
    (z : Address n β) (ok : valid hn z) (x : ℕ) (hx : x ∈ fields e i z) : x < base n h := by
  have grid_lt (p) : grid e p < base n h := (e p).isLt.trans_le (le_max_left _ _)
  have count_lt (p : Fin (n+1)) : p.val < base n h := p.isLt.trans_le (le_max_right _ _)
  have big : n < base n h := (Nat.lt_succ_self n).trans_le (le_max_right _ _)
  rcases z with ⟨s,u⟩ | ⟨y,u⟩
  · have le : u.length ≤ n := ok.1
    simp only [fields, pad, List.mem_cons, List.mem_append, List.mem_ofFn,
      List.mem_map,List.mem_replicate] at hx
    rcases hx with rfl | rfl | rfl | ⟨k,rfl⟩ | ⟨p,_,rfl⟩ | ⟨_,rfl⟩
    · omega
    · omega
    · exact hi
    · exact count_lt _
    · exact grid_lt _
    · omega
  · have le : u.length ≤ n-1 := ok.1
    simp only [fields, pad, List.mem_cons, List.mem_append, List.mem_ofFn,
      List.mem_map,List.mem_replicate] at hx
    rcases hx with rfl | rfl | rfl | ⟨k,rfl⟩ | ⟨p,_,rfl⟩ | ⟨_,rfl⟩
    · omega
    · omega
    · exact hi
    · exact grid_lt _
    · exact count_lt _
    · omega

theorem unique (e : β ≃ Fin h) {i j : ℕ} {a b : Address n β}
    (eq : fields e i a = fields e j b) : a = b ∧ i = j := by
  have inj : Function.Injective (grid e) := fun _ _ h => e.injective (Fin.ext h)
  rcases a with ⟨s,u⟩ | ⟨y,u⟩ <;> rcases b with ⟨t,v⟩ | ⟨w,v⟩ <;>
    simp only [fields,List.cons.injEq] at eq
  · obtain ⟨_,le,ij,rest⟩ := eq
    obtain ⟨types,pads⟩ := List.append_inj rest (by simp)
    have st : s = t := multiplicity_unique
      (funext fun k => Fin.ext (congrFun (List.ofFn_injective types) k))
    have uv := List.map_injective_iff.mpr inj (pad_unique (by simp [le]) pads)
    exact ⟨by rw [st, uv],ij⟩
  · cases eq.1
  · cases eq.1
  · obtain ⟨_,le,ij,rest⟩ := eq
    obtain ⟨points,pads⟩ := List.append_inj rest (by simp)
    have yw : y = w := funext fun k => inj (congrFun (List.ofFn_injective points) k)
    have uv := List.map_injective_iff.mpr Fin.val_injective (pad_unique (by simp [le]) pads)
    exact ⟨by rw [yw, uv],ij⟩

end Code

namespace Factors

variable {A R : Type} [CommRing A] [Fintype β] [DecidableEq β] (F : Factors n β A)
  (hn : 0 < n) (hL : (n.factorial : A) = 0) (palette : F.HasColors)
  [CommRing R] (ρ : R →+ ZMod n.factorial) (one : ρ 1 = 1) (extract : A →+ R)
  (fixed : ∀ s, extract (F.determinant s) = Membership.fixedGraphs s.val)
  (e : β ≃ Fin h)

def record (c : (F.network hn hL palette ρ one extract fixed).Copy) :
    Fields.Record (fieldCount n) (base n h) := by
  let p := F.copyAddress hn hL palette ρ one extract fixed c
  have ok := ((F.copy_image hn hL palette ρ one extract fixed p).mp ⟨c,rfl⟩).1
  have lt : p.2.val < base n h := by
    have eq : Fintype.card β = h := (Fintype.card_congr e).trans (Fintype.card_fin h)
    unfold base
    rw [← eq]
    exact p.2.isLt
  exact ⟨Code.fields e p.2.val p.1, Code.length e hn _ _ ok, Code.fits e hn _ lt _ ok⟩

def code : (F.network hn hL palette ρ one extract fixed).Copy ↪ Word (budget n h) where
  toFun c := (F.record hn hL palette ρ one extract fixed e c).pack
  inj' := by
    intro c d eq
    have items := ((F.record hn hL palette ρ one extract fixed e c).pack_read _).mpr eq.symm
    rw [Fields.Record.read_pack] at items
    apply F.copy_unique hn hL palette ρ one extract fixed
    obtain ⟨p,q⟩ := Code.unique e items.symm
    exact Prod.ext p (Fin.ext q)

end Factors

end GraphCounting.Wilf.LocalDivision.Unrestricted
