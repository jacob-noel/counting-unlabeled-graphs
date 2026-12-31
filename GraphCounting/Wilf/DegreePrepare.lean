module

public import GraphCounting.Wilf.DegreeParityTime
public import GraphCounting.Wilf.LocalDivisionVerifier
public import GraphCounting.Wilf.DegreeRadiusTime
public import GraphCounting.Wilf.DegreeReflectTime
public import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime

/-! # From an input mask to the signed count of Table 11.1

The normalized input consists of the oriented mask and the two degrees
used in the reservation. If the final degree is the order, the parity
test has failed. Otherwise these same data specify the network and
the reservation parameters in the proof of the large window.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees

open Insertion Strip Upper Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

abbrev Prepared := List Bool × ℕ × ℕ
abbrev encPrepared := encProd encBits (encProd encUnary encUnary)

def prepare (bits : List Bool) : Prepared :=
  let k := radius bits.length (allowedSet bits)
  let A := orient bits k
  (A,k,lastChoice A k)

theorem prepare_time : ComputableInPolyTime prepare encBits encPrepared := by
  have a := orient_time id' radius_time
  exact a.prod (radius_time.prod (lastChoice_time a radius_time))

def reservedWidth (x : Prepared) := copyWidth x.1.length x.2.1 x.2.2

theorem reservedWidth_time : ComputableInPolyTime reservedWidth encPrepared encUnary := by
  have data := snd encBits (encProd encUnary encUnary)
  exact copyWidth_time (length_bits.comp (fst _ _)) data.fst' data.snd'

structure Ready (bits : List Bool) (k d : ℕ) : Prop where
  large : Lower.cutoff ≤ k
  mid : 2*k ≤ bits.length-1
  common : k ∈ allowedSet bits
  last : d ∈ allowedSet bits
  bound : ∀ u ∈ allowedSet bits, min u (bits.length-1-u) ≤ k
  parity : Even ((bits.length-1)*k+d)

theorem prepare_spec (bits : List Bool)
    (large : Lower.cutoff ≤ radius bits.length (allowedSet bits)) :
    let (A,k,d) := prepare bits
    (d = A.length ∧ R bits = 0) ∨ (Ready A k d ∧ R A = R bits) := by
  let k := radius bits.length (allowedSet bits)
  let A := orient bits k
  have pos : 0 < k := (by decide : 0 < Lower.cutoff).trans_le large
  obtain ⟨_,mem,bound,eq⟩ := orient_spec bits pos
  have len : A.length = bits.length := orient_length _ _
  have same : R A = R bits := by rw [allowed_count,allowed_count,len]; exact eq
  rcases lastChoice_spec A mem with ⟨no,zero⟩ | ⟨hd,parity⟩
  · exact Or.inl ⟨no,by rw [← same,allowed_count,zero]⟩
  · refine Or.inr ⟨⟨large,?_,mem,hd,?_,parity⟩,same⟩
    · change 2*k ≤ A.length-1
      rw [len]
      exact radius_mid _ _
    · change ∀ u ∈ allowedSet A, min u (A.length-1-u) ≤ k
      rw [len]
      exact bound

/-- The hypotheses of §11, before the tests for reserving floor positions.
The allowed set need not contain k or even permit a graph of this order. -/
structure SignedInput (bits : List Bool) (k : ℕ) : Prop where
  nonzero : 0 < k
  mid : 2*k ≤ bits.length-1
  bound : ∀ u ∈ allowedSet bits, min u (bits.length-1-u) ≤ k

variable {bits : List Bool} {k d : ℕ}

theorem Ready.lt {u : ℕ} (h : u ∈ allowedSet bits) : u < bits.length :=
  Finset.mem_range.mp (Finset.mem_filter.mp h).1

local instance Ready.prime (n : ℕ) : Fact (Fourier.Machine.H n).Prime :=
  ⟨(Fourier.Machine.grid_spec n).1⟩

namespace SignedInput

theorem of_mask (bits : List Bool) (hk : 0 < radius bits.length (allowedSet bits)) :
    SignedInput bits (radius bits.length (allowedSet bits)) :=
  ⟨hk,radius_mid _ _,radius_bound _ _⟩

variable (p : SignedInput bits k)

include p in
theorem order : 2 ≤ bits.length := by
  have := p.nonzero
  have := p.mid
  omega

include p in
theorem grid :
    Fourier.degreeCap bits.length + 2*bits.length < Fourier.Machine.H bits.length ∧
    Fourier.Machine.H bits.length ≤ 2*(Fourier.degreeCap bits.length + 2*bits.length) := by
  obtain ⟨_,wide,limit⟩ := Fourier.Machine.grid_spec bits.length
  rw [Fourier.Machine.D,Fourier.Machine.actual p.order] at wide limit
  exact ⟨wide,limit.le⟩

/-- The network of Table 11.1 depends only on the mask and the radius. -/
def network : LocalDivision.Network :=
  Table.network (by have := p.order; omega : 0 < bits.length)
    (lt_of_lt_of_le (by decide : 0 < 2) (block_lower (n := bits.length) (k := k)))
    p.grid.1 (fun _ h => Ready.lt h) p.bound

end SignedInput

namespace Ready

variable (p : Ready bits k d)

include p in
theorem input : SignedInput bits k :=
  ⟨(by decide : 0 < Lower.cutoff).trans_le p.large,p.mid,p.bound⟩

include p in
theorem order : 2 ≤ bits.length := p.input.order

include p in
theorem grid :
    Fourier.degreeCap bits.length + 2*bits.length < Fourier.Machine.H bits.length ∧
    Fourier.Machine.H bits.length ≤ 2*(Fourier.degreeCap bits.length + 2*bits.length) :=
  p.input.grid

abbrev network : LocalDivision.Network := p.input.network

theorem window_with_width :
    ∃ w : Window p.network (R bits), w.b = reservedWidth (bits,k,d) := by
  have low : d ≤ (bits.length-1)/2 → d ≤ k := by
    have := p.bound d p.last
    omega
  obtain ⟨_,w,eq,_⟩ := large_window_with_width p.common p.last p.bound
    (fun _ h => lt h) p.mid p.large p.grid.1 p.grid.2 low p.parity
  rw [allowed_count]
  exact ⟨w,eq⟩

theorem window : Nonempty (Window p.network (R bits)) := by
  obtain ⟨w,_⟩ := p.window_with_width
  exact ⟨w⟩

/-- The computed width pays for all signed copies on the same network
whose positions contain the reservation. -/
theorem capacity :
    Fintype.card p.network.Copy ≤ 2 ^ reservedWidth (bits,k,d) ∧
    2 ^ reservedWidth (bits,k,d) ≤ Fintype.card p.network.Position := by
  obtain ⟨w,eq⟩ := p.window_with_width
  rw [← eq]
  have room := Fintype.card_le_of_injective _ w.reserve.injective
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at room
  exact ⟨w.space,room⟩

end Ready

open LocalDivision

/-- Each admissible mask and pair of degrees needs codes for its specified network. -/
def DescribesTable (D : Reader Prepared) : Prop :=
  ∀ {A k d} (p : Ready A k d), Nonempty (D.Codes (A,k,d) p.network)

def impossible (x : Prepared) := decide (x.2.2 = x.1.length)

theorem impossible_time : ComputableInPolyTime impossible encPrepared encBool := by
  have data := snd encBits (encProd encUnary encUnary)
  exact decide_eq' data.snd' (length_bits.comp (fst _ _))

def readLarge (D : Reader Prepared) (bits : List Bool) : ℕ :=
  let x := prepare bits
  if impossible x then 0 else acceptCount D.verify x (D.width x + 1)

theorem readLarge_mem {D : Reader Prepared} (uniform : D.Uniform encPrepared) :
    readLarge D ∈ SharpP encBits := by
  have zero : (fun _ : Prepared => (0 : ℕ)) ∈ SharpP encPrepared :=
    mem_SharpP_of_polyTime (const 0)
  have count := mem_SharpP_of_polyTime_length uniform.verify_poly
    (unary_add' uniform.width (const 1))
  exact SharpP.comp_mem (SharpP.ite_mem impossible_time zero count) prepare_time

theorem readLarge_eq {D : Reader Prepared} (codes : DescribesTable D) (bits : List Bool)
    (large : Lower.cutoff ≤ radius bits.length (allowedSet bits)) : readLarge D bits = R bits := by
  have spec := prepare_spec bits large
  unfold readLarge
  generalize prepare bits = x at spec ⊢
  obtain ⟨A,k,d⟩ := x
  rcases spec with ⟨same,zero⟩ | ⟨ready,eq⟩
  · simp [impossible,same,zero]
  · have lt := Ready.lt ready.last
    have ok : impossible (A,k,d) = false := decide_eq_false (ne_of_lt lt)
    obtain ⟨w⟩ := ready.window
    obtain ⟨c⟩ := codes ready
    dsimp only
    rw [ok,ite_eq_right (by decide),← eq]
    exact c.count_eq w.total

end GraphCounting.Wilf.Degrees
