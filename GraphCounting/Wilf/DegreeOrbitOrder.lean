module

public import GraphCounting.Wilf.PairPhases

/-! # Ordering the outside bits by the first pair in each orbit

Read the upper triangle in row order. An orbit contributes its first
pair, including when a rotation exchanges the two endpoints. The two
vertex periods suffice to bound the scan independently of the order
of the entire permutation.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open scoped Classical

variable {n : ℕ} {σ : Equiv.Perm (Fin n)}

theorem exists_orbitCode (o : PairOrbit σ) :
    ∃ k, ∃ i j : Fin n, ∃ lt : i < j,
      pairClass σ i j lt.ne = o ∧ k = i.val*n + j.val := by
  refine Quotient.inductionOn o ?_
  rintro ⟨⟨i,j⟩,ne⟩
  rcases lt_or_gt_of_ne (show i ≠ j from ne) with lt | gt
  · exact ⟨_,i,j,lt,rfl,rfl⟩
  · exact ⟨_,j,i,gt,pairClass_swap σ j i gt.ne,rfl⟩

def orbitCode (o : PairOrbit σ) : ℕ := Nat.find (exists_orbitCode o)

theorem orbitCode_spec (o : PairOrbit σ) :
    ∃ i j : Fin n, ∃ lt : i < j,
      pairClass σ i j lt.ne = o ∧ orbitCode o = i.val*n + j.val :=
  Nat.find_spec (exists_orbitCode o)

/-- Reading an orbit code by division and remainder recovers its first pair. -/
theorem orbitCode_endpoints (o : PairOrbit σ) :
    ∃ i j : Fin n, ∃ lt : i < j, pairClass σ i j lt.ne = o ∧
      orbitCode o / n = i.val ∧ orbitCode o % n = j.val := by
  obtain ⟨i,j,lt,same,eq⟩ := orbitCode_spec o
  refine ⟨i,j,lt,same,?_⟩
  rw [eq,Nat.mul_comm i.val n,Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt),
    Nat.div_eq_of_lt j.isLt,add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
  exact ⟨rfl,rfl⟩

theorem orbitCode_le {i j : Fin n} (lt : i < j) :
    orbitCode (pairClass σ i j lt.ne) ≤ i.val*n + j.val :=
  Nat.find_min' (exists_orbitCode (pairClass σ i j lt.ne)) ⟨i,j,lt,rfl,rfl⟩

theorem orbitCode_lt (o : PairOrbit σ) : orbitCode o < n*n := by
  obtain ⟨i,j,_,_,val⟩ := orbitCode_spec o
  rw [val]
  calc
    i.val*n + j.val < i.val*n + n := Nat.add_lt_add_left j.isLt _
    _ = (i.val+1)*n := (Nat.succ_mul _ _).symm
    _ ≤ n*n := Nat.mul_le_mul_right _ i.isLt

theorem orbitCode_injective : Function.Injective (orbitCode (σ := σ)) := by
  intro o p same
  obtain ⟨i,j,_,eo,qi,rj⟩ := orbitCode_endpoints o
  obtain ⟨u,v,_,ep,qu,rv⟩ := orbitCode_endpoints p
  rw [same,qu] at qi
  rw [same,rv] at rj
  cases Fin.ext qi
  cases Fin.ext rj
  exact eo.symm.trans ep

/-- Code of an unordered pair, obtained by sorting its endpoints. -/
def pairIndex (n i j : ℕ) : ℕ := min i j * n + max i j

theorem pairIndex_of_lt {i j : Fin n} (lt : i < j) :
    pairIndex n i.val j.val = i.val*n + j.val := by
  have le : i.val ≤ j.val := lt.le
  rw [pairIndex,min_eq_left le,max_eq_right le]

theorem pairIndex_swap (n i j : ℕ) : pairIndex n i j = pairIndex n j i := by
  rw [pairIndex,pairIndex,min_comm,max_comm]

private theorem sorted_bound {i j : Fin n} (ne : i ≠ j) :
    orbitCode (pairClass σ i j ne) ≤ pairIndex n i.val j.val := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · rw [pairIndex_of_lt lt]
    exact orbitCode_le lt
  · rw [pairClass_swap σ i j ne,pairIndex_swap,pairIndex_of_lt gt]
    exact orbitCode_le gt

private theorem period_le (v : Fin n) : cycleLen (classOf σ v) ≤ n := by
  simpa only [cycleLen,Fintype.card_fin] using Finset.card_le_univ (vertices (classOf σ v))

private theorem reduce_power (v : Fin n) (t p : ℕ) (div : cycleLen (classOf σ v) ∣ p) :
    (σ ^ (t % p)) v = (σ ^ t) v := by
  have mem : v ∈ vertices (classOf σ v) := (mem_vertices _ _).mpr rfl
  exact ((isCycleOn_vertices _).pow_apply_eq_pow_apply mem).mpr
    ((Nat.mod_modEq t p).of_dvd div)

/-- Reducing the exponent modulo the product preserves both images.
There is no need to compute the least period of the unordered pair. -/
theorem short_rotation (σ : Equiv.Perm (Fin n)) (i j : Fin n) (t : ℕ) :
    ∃ r < n*n, (σ ^ r) i = (σ ^ t) i ∧ (σ ^ r) j = (σ ^ t) j := by
  let x := cycleLen (classOf σ i)
  let y := cycleLen (classOf σ j)
  have pos : 0 < x*y := Nat.mul_pos (cycleLen_pos _) (cycleLen_pos _)
  have le : x*y ≤ n*n := Nat.mul_le_mul (period_le i) (period_le j)
  exact ⟨t % (x*y), (Nat.mod_lt t pos).trans_le le, reduce_power i t _ (dvd_mul_right x y),
    reduce_power j t _ (dvd_mul_left y x)⟩

theorem orbitCode_eq_iff {i j : Fin n} (lt : i < j) :
    orbitCode (pairClass σ i j lt.ne) = i.val*n + j.val ↔
      ∀ t < n*n, i.val*n + j.val ≤ pairIndex n ((σ ^ t) i).val ((σ ^ t) j).val := by
  constructor
  · intro eq t _
    have ne := (σ ^ t).injective.ne lt.ne
    have same := (pairClass_eq_iff (σ := σ) lt.ne ne).mpr ⟨t,.inl ⟨rfl,rfl⟩⟩
    rw [← eq,same]
    exact sorted_bound ne
  · intro least
    refine le_antisymm (orbitCode_le lt) ?_
    obtain ⟨u,v,uv,same,val⟩ := orbitCode_spec (pairClass σ i j lt.ne)
    rw [val]
    obtain ⟨t,h⟩ := (pairClass_eq_iff lt.ne uv.ne).mp same.symm
    obtain ⟨r,small,hi,hj⟩ := short_rotation σ i j t
    have bound := least r small
    rw [hi,hj] at bound
    rcases h with ⟨a,b⟩ | ⟨a,b⟩
    · rwa [a,b,pairIndex_of_lt uv] at bound
    · rwa [a,b,pairIndex_swap,pairIndex_of_lt uv] at bound

end GraphCounting.Wilf.Insertion.Strip
