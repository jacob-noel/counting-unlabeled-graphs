module

public import GraphCounting.Wilf.LocalDivisionGraph
public import GraphCounting.Wilf.LocalDivisionVerifier
public import GraphCounting.Wilf.Membership.PartitionTime

/-! # Floor positions for unrestricted graphs

Use n multiplicities followed by an n²-bit binary index. The first
2^b positions at the identity type are reserved in increasing order.
The index is little-endian, so taking its first b bits inverts this map.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.LocalDivision.Unrestricted.Floor

open Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime
open Finset (single_le_sum mem_univ)
open GraphCounting.Wilf.Membership (M_mul_z fixedGraphs A identity_mem A_identity)
open GraphCounting.Wilf.Membership.PartitionWord

variable {n b : ℕ}

abbrev Position (n : ℕ) := Σ s : Shape n, Fin (weight s / n.factorial)

theorem size (s : Shape n) : weight s / n.factorial = A s.val := by
  have eq := M_mul_z s.property
  have h := Nat.factorial_pos n
  rw [← eq] at h
  unfold weight A
  rw [← eq]
  exact Nat.mul_div_mul_left _ _ (Nat.pos_of_mul_pos_right h)

theorem room (s : Shape n) : weight s / n.factorial ≤ 2^(n*n) := by
  apply le_trans _ (u_le n)
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos n)
  have h := single_le_sum (f := weight) (fun _ _ => Nat.zero_le _) (mem_univ s)
  rw [total] at h
  exact (Nat.mul_div_le _ _).trans h

abbrev bits (n : ℕ) := width n + n*n

def name (p : Position n) : Word (bits n) :=
  Fin.append (encode p.1.val p.1.property)
    ((equivFin (n*n)).symm ⟨p.2.val,p.2.isLt.trans_le (room p.1)⟩)

def first (a : ℕ × List Bool) := a.2.take (width a.1)
def suffix (a : ℕ × List Bool) := a.2.drop (width a.1)
def shape (a : ℕ × List Bool) := value a.1 (first a)
def index (a : ℕ × List Bool) := binaryValue (suffix a).reverse

def check (a : ℕ × List Bool) : Bool :=
  if Membership.PartitionWord.valid a.1 (first a) then decide (index a < A (shape a)) else false

def reserved (budget : ℕ → ℕ) (a : ℕ × List Bool) : Bool :=
  if (pieces a.1 (first a)).count 1 == a.1 then decide (index a < 2^budget a.1) else false

def inverse (budget : ℕ → ℕ) (a : ℕ × List Bool) := (suffix a).take (budget a.1)

theorem fields_of_append (w : Word (width n)) (j : Word (n*n)) :
    first (n, List.ofFn (Fin.append w j)) = List.ofFn w ∧
    suffix (n, List.ofFn (Fin.append w j)) = List.ofFn j := by
  simp only [first, suffix, List.ofFn_fin_append]
  constructor
  · simpa only [List.length_ofFn] using (List.take_left (l₁ := List.ofFn w) (l₂ := List.ofFn j))
  · simpa only [List.length_ofFn] using (List.drop_left (l₁ := List.ofFn w) (l₂ := List.ofFn j))

theorem read_name (p : Position n) :
    shape (n, List.ofFn (name p)) = p.1.val ∧ index (n, List.ofFn (name p)) = p.2.val := by
  unfold shape index name
  rw [(fields_of_append _ _).1, (fields_of_append _ _).2, decode_encode, binaryValue_reverse_ofFn,
    Equiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩

theorem name_unique : Function.Injective (name (n := n)) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ e
  obtain ⟨a,b⟩ := read_name (n := n) ⟨s,i⟩
  obtain ⟨c,d⟩ := read_name (n := n) ⟨t,j⟩
  rw [e] at a b
  have eq : s = t := Subtype.ext (a.symm.trans c)
  subst t
  exact congrArg (Sigma.mk s) (Fin.ext (b.symm.trans d))

theorem check_name (w : Word (bits n)) :
    check (n, List.ofFn w) = true ↔ w ∈ Set.range (name (n := n)) := by
  constructor
  · obtain ⟨⟨v,j⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) (width n) (n*n)).surjective w
    change check (n,List.ofFn (Fin.append v j)) = true → _
    rw [check, shape, index, (fields_of_append _ _).1, (fields_of_append _ _).2,
      binaryValue_reverse_ofFn]
    split
    · rename_i h
      intro hi
      let s : Shape n := ⟨value n (List.ofFn v),valid_iff.mp h⟩
      have le : (equivFin (n*n) j).val < weight s / n.factorial := by
        rw [size]
        exact of_decide_eq_true hi
      refine ⟨⟨s,⟨_,le⟩⟩,?_⟩
      change Fin.append (encode _ (valid_iff.mp h)) ((equivFin (n*n)).symm (equivFin (n*n) j)) = _
      rw [encode_decode h, Equiv.symm_apply_apply]
      rfl
    · simp
  · rintro ⟨p,rfl⟩
    have h : Membership.PartitionWord.valid n (first (n,List.ofFn (name p))) = true := by
      apply valid_iff.mpr
      change shape (n,List.ofFn (name p)) ∈ Membership.partitions n
      rw [(read_name p).1]
      exact p.1.property
    have le := p.2.isLt.trans_eq (size p.1)
    simp only [check, h, ite_true, (read_name p).1, (read_name p).2, decide_eq_true_eq]
    exact le

def identityShape (n : ℕ) : Shape n := ⟨_,identity_mem n⟩

def reserve (fit : 2^b ≤ A (identityShape n).val) (w : Word b) : Position n :=
  ⟨identityShape n, ⟨(equivFin b w).val, by rw [size]; exact (equivFin b w).isLt.trans_le fit⟩⟩

theorem reserve_unique (fit : 2^b ≤ A (identityShape n).val) :
    Function.Injective (reserve fit) := by
  intro x y e
  apply (equivFin b).injective
  apply Fin.ext
  exact congrArg (fun i : Position n => i.2.val) e

theorem reserved_name (budget : ℕ → ℕ) (fit : 2^budget n ≤ A (identityShape n).val)
    (p : Position n) :
    reserved budget (n, List.ofFn (name p)) = true ↔ p ∈ Set.range (reserve fit) := by
  have h : (pieces n (first (n,List.ofFn (name p)))).count 1 = p.1.val.count 1 := by
    rw [← (read_name p).1, shape, value, Multiset.coe_count]
  have iff : p.1.val.count 1 = n ↔ p.1 = identityShape n := by
    constructor
    · intro h
      apply Subtype.ext
      apply Eq.symm
      apply Multiset.eq_of_le_of_card_le (Multiset.le_count_iff_replicate_le.mp h.ge)
      obtain ⟨eq,pos⟩ := Membership.mem_partitions.mp p.1.property
      simpa [identityShape,eq] using
        Multiset.card_nsmul_le_sum (show ∀ x ∈ p.1.val, 1 ≤ x from pos)
    · intro he
      rw [he]
      simp [identityShape]
  simp only [reserved,h,beq_iff_eq,iff,(read_name p).2]
  constructor
  · split
    · rename_i hs
      intro hi
      obtain ⟨s,k⟩ := p
      change s = _ at hs
      subst s
      refine ⟨(equivFin _).symm ⟨k.val,of_decide_eq_true hi⟩,?_⟩
      apply congrArg (Sigma.mk (identityShape n))
      apply Fin.ext
      exact congrArg (@Fin.val (2^budget n))
        ((equivFin (budget n)).apply_symm_apply ⟨k.val,of_decide_eq_true hi⟩)
    · simp
  · rintro ⟨w,rfl⟩
    simp [reserve]

theorem inverse_name (budget : ℕ → ℕ) (fit : 2^budget n ≤ A (identityShape n).val)
    (w : Word (budget n)) :
    inverse budget (n, List.ofFn (name (reserve fit w))) = List.ofFn w := by
  have le : budget n ≤ n*n := by
    have h := room (identityShape n)
    rw [size] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (fit.trans h)
  unfold inverse name
  rw [(fields_of_append _ _).2]
  apply List.ext_getElem
  · simp [min_eq_left le]
  intro i hi hj
  rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn, equivFin_symm_apply]
  have eq := congrFun ((equivFin _).symm_apply_apply w) ⟨i,by simpa using hj⟩
  rw [equivFin_symm_apply] at eq
  exact eq

def reader (budget : ℕ → ℕ) (signed : ℕ × List Bool → ℤ) : Reader ℕ where
  width := bits
  valid := check
  reserved := reserved budget
  inverse := inverse budget
  signed := signed

variable {budget : ℕ → ℕ} {signed : ℕ × List Bool → ℤ}

theorem uniform (hb : ComputableInPolyTime budget encUnary encUnary)
    (hs : ComputableInPolyTime signed (encProd encUnary encBits) encIntBin) :
    (reader budget signed).Uniform encUnary := by
  have n := fst encUnary encBits
  have w := snd encUnary encBits
  have st : ComputableInPolyTime first (encProd encUnary encBits) encBits :=
    bitsTakeWithInput w (width_poly.comp n)
  have tail : ComputableInPolyTime suffix (encProd encUnary encBits) encBits :=
    bitsDropWithInput w (width_poly.comp n)
  have idx : ComputableInPolyTime index (encProd encUnary encBits) encNat :=
    bitsBinaryValue.comp (bitsReverse.comp tail)
  have parts := pieces_poly n st
  exact {
    width := unary_add' width_poly (unary_mul' id' id')
    valid := (valid_poly n st).ite (binary_lt' idx (floor_poly parts)) (const false)
    reserved := (unary_beq (countWithInput parts (const 1)) n).ite
      (binary_lt' idx (binary_pow' (const 2) (hb.comp n))) (const false)
    inverse := bitsTakeWithInput tail (hb.comp n)
    signed := hs
  }

variable {β S R : Type} [Fintype β] [DecidableEq β] [CommRing S] [CommRing R]
  (F : Factors n β S) (hn : 0 < n) (hL : (n.factorial : S) = 0) (palette : F.HasColors)
  (ρ : R →+ ZMod n.factorial) (one : ρ 1 = 1) (extract : S →+ R)
  (fixed : ∀ s, extract (F.determinant s) = fixedGraphs s.val)

/-- With the identity reservation in place only the description of a
signed copy depends on the two prefix trees. -/
def codes (fit : 2^budget n ≤ A (identityShape n).val)
    (copy : (F.network hn hL palette ρ one extract fixed).Copy ↪ Word (budget n))
    (read : ∀ c, signed (n, List.ofFn (copy c)) =
      (F.network hn hL palette ρ one extract fixed).sign c)
    (invalid : ∀ w : Word (budget n), w ∉ Set.range copy → signed (n, List.ofFn w) = 0) :
    (reader budget signed).Codes n (F.network hn hL palette ρ one extract fixed) where
  b := budget n
  position := ⟨name, name_unique⟩
  copy := copy
  reserve := ⟨reserve fit, reserve_unique fit⟩
  check := check_name
  image := reserved_name budget fit
  recover := inverse_name budget fit
  read := read
  invalid := invalid

theorem count (fit : 2^budget n ≤ A (identityShape n).val)
    (copy : (F.network hn hL palette ρ one extract fixed).Copy ↪ Word (budget n))
    (read : ∀ c, signed (n, List.ofFn (copy c)) =
      (F.network hn hL palette ρ one extract fixed).sign c)
    (invalid : ∀ w : Word (budget n), w ∉ Set.range copy → signed (n, List.ofFn w) = 0) :
    Cslib.Complexity.acceptCount (reader budget signed).verify n (bits n+1) = u n :=
  (codes F hn hL palette ρ one extract fixed fit copy read invalid).count_eq (total n)

end GraphCounting.Wilf.LocalDivision.Unrestricted.Floor
