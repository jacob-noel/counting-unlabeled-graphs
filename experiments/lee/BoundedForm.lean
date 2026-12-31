import DecodeLeaves
import GraphForm

/-! # The bounded-radius representative of §11.1

Number the vertices of the leaf encoding, canonize the resulting
bounded-degree graph, and decode the nonleaves in increasing order.
Invariance makes the numbering of the intermediate graph immaterial.
-/

noncomputable section

namespace GraphCounting.Wilf.Degrees.Bounded

open scoped Classical

variable {n k : ℕ} {G H : SimpleGraph (Fin n)}

def Within (k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v, min (G.degree v) (n-1-G.degree v) ≤ k

def table (G : SimpleGraph (Fin n)) :=
  (encode G).map (Fintype.equivFin (Nodes (paint G)))

def number (G : SimpleGraph (Fin n)) : encode G ≃g table G :=
  SimpleGraph.Iso.map _ _

theorem table_bound (h : Within k G) : ∀ v, (table G).degree v ≤ 3*k+3 := by
  intro v
  obtain ⟨w,rfl⟩ := (number G).surjective v
  rw [(number G).degree_eq]
  exact encode_bound h w

def representative (k : ℕ) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  decode n (Placement.simpleForm (3*k+3) (table G))

theorem representative_iso (h : Within k G) : Nonempty (G ≃g representative k G) := by
  obtain ⟨e⟩ := Placement.simple_sound (by omega) (table_bound h)
  exact decode_spec ((number G).trans e)

/-- The leaf encodings of two n-vertex graphs need not have a common
size until the isomorphism has been used. -/
theorem decode_same {m r Δ : ℕ} {X : SimpleGraph (Fin m)} {Y : SimpleGraph (Fin r)}
    (hd : 2 ≤ Δ) (hx : ∀ v, X.degree v ≤ Δ) (hy : ∀ v, Y.degree v ≤ Δ)
    (e : X ≃g Y) :
    decode n (Placement.simpleForm Δ X) = decode n (Placement.simpleForm Δ Y) := by
  have eq : m = r := by simpa using Fintype.card_congr e.toEquiv
  subst r
  rw [Placement.simple_same hd hx hy ⟨e⟩]

theorem representative_same (hg : Within k G) (hh : Within k H) (iso : Nonempty (G ≃g H)) :
    representative k G = representative k H := by
  obtain ⟨e⟩ := encode_iff.mp iso
  exact decode_same (by omega) (table_bound hg) (table_bound hh)
    ((number G).symm.trans (e.trans (number H)))

theorem representative_eq_iff (hg : Within k G) (hh : Within k H) :
    representative k G = representative k H ↔ Nonempty (G ≃g H) := by
  refine ⟨fun eq => ?_,representative_same hg hh⟩
  obtain ⟨left⟩ := representative_iso hg
  obtain ⟨right⟩ := representative_iso hh
  rw [eq] at left
  exact ⟨left.trans right.symm⟩

end GraphCounting.Wilf.Degrees.Bounded

#print axioms GraphCounting.Wilf.Degrees.Bounded.representative_eq_iff
