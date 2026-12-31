module

public import GraphCounting.Wilf.DegreePatternCut
public import GraphCounting.Wilf.DegreeNetwork

/-! # The weighted sum at a vertex of the pattern tree

We identify the actual tree value with the product for its word cut.
The coefficient cutoff applies to the entire product. The root is
also available directly, even in a fiber with no retained pattern.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip.Table

open Finset Fourier Cost LocalDivision LaurentPolynomial
open GraphCounting.Wilf.Membership (M)
open scoped Classical

variable {n a h : ℕ} [Fact h.Prime] (ha : 0 < a) (k : ℕ) (S : Finset ℕ)
    (hn : n < h) (b : Sides n) (x : GridAt h b)

/-- The product evaluated before projecting to a residue. -/
def patternEdge (p : Prefix b.2 a) : Base n h :=
  (M n b.1.val : Base n h) * Truncated.coefficients _ _ (costSum (n*k)
    (p.product (monomial (Truncated.z _ (degreeCap n)) b.2
      (fun c => AdjoinRoot.of _ ((factorialGrid hn).point (x c)))) *
      C (AdjoinRoot.of _ (filterWeight (factorialGrid hn) S b.2 x))))

theorem patternEdge_eq (p : Prefix b.2 a) :
    patternEdge k S hn b x p = (M n b.1.val : Base n h) *
      ∑ P : Pattern b.2 a with p.accepts P ∧ patternCost P ≤ n*k,
        evaluate P (gateAt (factorialGrid hn) S b.2 x) := by
  exact congrArg ((M n b.1.val : Base n h) * ·)
    (p.join (factorialGrid hn) (AdjoinRoot.of _) (Truncated.z _ (degreeCap n))
      (Truncated.coefficients _ _) Truncated.coefficients_z_mul k S x)

theorem patternTree_root :
    (patternTree n ha k h).value (split a k S hn) ⟨b,x⟩ [] = joined k S hn ⟨b,x⟩ := by
  rw [Words.root_value,join_patterns a k S hn]
  rfl

private theorem sum_at {I J L A : Type} [Fintype J] [DecidableEq I] [DecidableEq L]
    [AddCommMonoid A] {m : ℕ} (T : Words I J L m) (f : J → A) (i : I) (u : List L) :
    T.value f i u = ∑ j with T.root j = i ∧ (T.word j).take u.length = u, f j := by
  unfold Words.value grouped
  exact sum_congr (filter_congr fun _ _ => Prod.mk.injEq _ _ _ _ |>.to_iff) fun _ _ => rfl

private theorem in_fiber {J : Type} [Fintype J] {p : J → Prop} {dec : DecidablePred p}
    {j : J} : j ∈ @Finset.filter _ p dec univ ↔ p j := by
  let _ := dec
  exact mem_filter.trans (and_iff_right (mem_univ _))

theorem patternTree_cut (P : Pattern b.2 a) (d : ℕ) (le : d ≤ 2*n.choose 2+1) :
    (patternTree n ha k h).value (split a k S hn) ⟨b,x⟩ ((patternWord ha P).take d) =
      patternEdge k S hn b x (wordCut ha P d) := by
  rw [patternEdge_eq,mul_sum,sum_at,List.length_take,patternWord_length,min_eq_left le]
  symm
  refine sum_bij (fun Q hQ => ⟨b,⟨Q,(mem_filter.mp hQ).2.2⟩,x⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro Q hQ
    exact in_fiber.mpr ⟨rfl,(wordCut_iff ha P Q d).mp
      (mem_filter.mp hQ).2.1⟩
  · intro Q _ U _ eq
    simpa using eq
  · rintro ⟨c,q,y⟩ hy
    have pair := in_fiber.mp hy
    have same : (⟨c,y⟩ : EmptyAt n h) = ⟨b,x⟩ := pair.1
    cases same
    exact ⟨q.val,mem_filter.mpr ⟨mem_univ _,(wordCut_iff ha P q.val d).mpr pair.2,
      q.property⟩,rfl⟩

end GraphCounting.Wilf.Insertion.Strip.Table
