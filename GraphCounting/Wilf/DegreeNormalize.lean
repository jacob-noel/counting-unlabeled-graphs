module

public import GraphCounting.Wilf.DegreeWindow
public import GraphCounting.Wilf.FourierMachine

/-! # Normalizing an indicator vector for the large-radius calculation -/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees

open Finset Insertion Upper
open scoped Classical

variable {n k : ℕ} {S : Finset ℕ}

def reflect (n : ℕ) (S : Finset ℕ) := S.image (fun d => n-1-d)

theorem reflect_lt (hs : ∀ d ∈ S, d < n) : ∀ d ∈ reflect n S, d < n := by
  intro t ht
  obtain ⟨d,h,rfl⟩ := mem_image.mp ht
  have := hs d h
  omega

theorem reflect_twice (hs : ∀ d ∈ S, d < n) : reflect n (reflect n S) = S := by
  rw [reflect,reflect,image_image]
  exact image_congr (g := id) (fun d hd => by have := hs d hd; simp; omega) |>.trans image_id

theorem complement
    (G : SimpleGraph (Fin n)) (h : Passes (· ∈ S) G) :
    Passes (· ∈ reflect n S) Gᶜ := by
  intro v
  simpa only [reflect, SimpleGraph.degree_compl, Fintype.card_fin] using
    (mem_image_of_mem (fun d => n-1-d) (h v))

def complementOn (n : ℕ) : Quotient (graphIso n) ≃ Quotient (graphIso n) :=
  let f := Quotient.map (sa := graphIso n) (sb := graphIso n) (·ᶜ) (by
    rintro G H ⟨e⟩
    refine ⟨⟨e.toEquiv,?_⟩⟩
    intro i j
    change Hᶜ.Adj (e i) (e j) ↔ Gᶜ.Adj i j
    simp [SimpleGraph.compl_adj,e.map_adj_iff])
  have inv : Function.Involutive f := by
    intro q
    induction q using Quotient.inductionOn with
    | _ G => exact congrArg (Quotient.mk (graphIso n)) (compl_compl G)
  ⟨f,f,inv,inv⟩

theorem count_reflect (hs : ∀ d ∈ S, d < n) :
    count n (· ∈ S) = count n (· ∈ reflect n S) := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (complementOn n)
  intro q
  induction q using Quotient.inductionOn with
  | _ G =>
    change Passes (· ∈ S) G ↔ Passes (· ∈ reflect n S) Gᶜ
    exact ⟨complement G,fun h => by
      simpa only [reflect_twice hs,compl_compl] using complement Gᶜ h⟩

theorem normalize (hs : ∀ d ∈ S, d < n) (hk : 0 < radius n S) :
    ∃ A : Finset ℕ, (∀ d ∈ A, d < n) ∧ radius n S ∈ A ∧
      (∀ d ∈ A, min d (n-1-d) ≤ radius n S) ∧ count n (· ∈ A) = count n (· ∈ S) := by
  have ne : S.Nonempty := by
    by_contra! e
    simp [e,radius] at hk
  obtain ⟨d,hd,e⟩ := exists_mem_eq_sup S ne (fun d => min d (n-1-d))
  change radius n S = min d (n-1-d) at e
  by_cases le : d ≤ n-1-d
  · exact ⟨S,hs,by rw [e,min_eq_left le]; exact hd,radius_bound n S,rfl⟩
  refine ⟨reflect n S,reflect_lt hs,?_,?_,(count_reflect hs).symm⟩
  · rw [e,min_eq_right (le_of_not_ge le)]
    exact mem_image_of_mem _ hd
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    rw [Nat.sub_sub_self (show u ≤ n-1 by have := hs u hu; omega),min_comm]
    exact radius_bound _ _ _ hu

theorem parity_zero (odd : ¬ Even n) (all : ∀ d ∈ S, ¬ Even d) :
    count n (· ∈ S) = 0 := by
  have empty : IsEmpty {q : Quotient (graphIso n) // Allowed (· ∈ S) q} := by
    constructor
    rintro ⟨q,h⟩
    induction q using Quotient.inductionOn with
    | _ G =>
      change Passes (· ∈ S) G at h
      have ev := G.even_card_odd_degree_vertices
      have allOdd : ∀ v, Odd (G.degree v) := fun v => Nat.not_even_iff_odd.mp (all _ (h v))
      exact odd (by simpa [allOdd] using ev)
  simp [count]

theorem last_degree (hk : k ∈ S) (hn : 0 < n) :
    count n (· ∈ S) = 0 ∨ ∃ d ∈ S, Even ((n-1)*k + d) := by
  by_cases test : Even (n*k)
  · exact Or.inr ⟨k,hk,by rwa [← Nat.succ_mul,show (n-1).succ = n by omega]⟩
  have odd : ¬ Even n := fun h => test (h.mul_right k)
  by_cases ex : (S.filter Even).Nonempty
  · let d := (S.filter Even).min' ex
    have h : d ∈ S.filter Even := min'_mem _ _
    have prev : Even (n-1) := by rw [Nat.even_iff] at odd ⊢; omega
    exact Or.inr ⟨d,(mem_filter.mp h).1,(prev.mul_right k).add (mem_filter.mp h).2⟩
  · exact Or.inl (parity_zero odd (fun d hd ev => ex ⟨d,mem_filter.mpr ⟨hd,ev⟩⟩))

def allowedSet (bits : List Bool) : Finset ℕ :=
  (range bits.length).filter fun i => bits[i]? = some true

theorem allowed_count (bits : List Bool) :
    R bits = count bits.length (· ∈ allowedSet bits) :=
  count_congr fun _ lt => by simp [allowedSet,lt]

open Fourier.Machine

/-- Specialize the finite construction to the actual input mask and
the first prime of §9.3. The parity test may settle the count first. -/
theorem mask_window (bits : List Bool) (large : Lower.cutoff ≤ radius bits.length (allowedSet bits)) :
    R bits = 0 ∨ ∃ G : LocalDivision.Network, Nonempty (Window G (R bits)) := by
  let n := bits.length
  let S := allowedSet bits
  let k := radius n S
  have hk : 0 < k := (by decide : 0 < Lower.cutoff).trans_le large
  have mid : 2*k ≤ n-1 := radius_mid n S
  have order : 2 ≤ n := by omega
  have hs : ∀ d ∈ S, d < n := fun _ h => mem_range.mp (mem_filter.mp h).1
  obtain ⟨A,ha,mem,bound,eq⟩ := normalize hs hk
  rw [allowed_count, ← eq]
  rcases last_degree mem (by omega : 0 < n) with zero|⟨d,hd,parity⟩
  · exact Or.inl zero
  have low : d ≤ (n-1)/2 → d ≤ k := by
    have le : min d (n-1-d) ≤ k := bound d hd
    omega
  obtain ⟨prime,wide,limit⟩ := grid_spec n
  rw [Fourier.Machine.D,actual order] at wide limit
  let : Fact (Fourier.Machine.H n).Prime := ⟨prime⟩
  obtain ⟨pos,W,_⟩ := large_window mem hd bound ha mid large wide limit.le low parity
  exact Or.inr ⟨_,⟨W⟩⟩

end GraphCounting.Wilf.Degrees
