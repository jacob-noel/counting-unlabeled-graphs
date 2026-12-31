module

public import GraphCounting.Wilf.DegreeReservation
public import GraphCounting.Wilf.DegreeReserveBits

/-! # The reservation at the computed witness length -/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Ready

open LocalDivision Insertion Reserve.Machine Cslib.BitString

variable {bits : List Bool} {k d : ℕ} (p : Ready bits k d)

/-- A working representation for each integer position of Table 11.1. -/
def positionView : p.network.Position ↪ View where
  toFun := view (positive bits.length k)
  inj' := view_inj _

/-- The very same embedding supplies the image test, word recovery and
the polynomial-time forward computation. Its domain has the width
calculated before any witness is read. -/
theorem reservation :
    ∃ e : Word (reservedWidth (bits,k,d)) ↪ p.network.Position,
      (∀ z, (readWord (bits,k,d) (p.positionView z)).1 = true ↔ z ∈ Set.range e) ∧
      (∀ w, readWord (bits,k,d) (p.positionView (e w)) = (true,(equivFin _ w).val)) ∧
      (∀ w, writeWord (bits,k,d) (equivFin _ w).val = p.positionView (e w)) := by
  have big : 130^2 ≤ k := (by decide : 130^2 ≤ Lower.cutoff).trans p.large
  have low : d ≤ (bits.length-1)/2 → d ≤ k := by
    have := p.bound d p.last
    omega
  obtain ⟨params,room⟩ := Reserve.layout big p.mid (lt p.last) low p.parity
  obtain ⟨m,size⟩ := params.even
  rw [reservedWidth,copyWidth_eq size]
  exact ⟨reserveBits params p.common p.last p.bound room size,
    readWord_image params rfl p.common p.last p.bound room size,
    readWord_reserve params rfl p.common p.last p.bound room size,
    writeWord_eq params rfl p.common p.last p.bound room size⟩

end GraphCounting.Wilf.Degrees.Ready
