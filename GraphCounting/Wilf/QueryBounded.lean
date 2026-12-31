module

public import GraphCounting.Wilf.QueryOrders

/-! # Following the requests through the batch operations

A bound need only hold for intermediate inputs that actually occur.
In a sum over a box each freed coordinate satisfies the range check,
independently of whether the record describes a partition.
-/

@[expose] public section

namespace GraphCounting.Wilf.Query

open Finset Turing.MultiTapeTM ComputableInPolyTime

variable {Y U : Type} {src : Y ↪ List Bool} {dst : U ↪ List Bool}

def Bounded (src : Y ↪ List Bool) (ok : Y → Prop) (budget f : Y → ℕ) : Prop :=
  ∃ b : Batch src Capped.encRequest f (Function.uncurry Capped.count),
    ∀ y, ok y → ∀ p ∈ b.queries y, p.1 ≤ budget y

namespace Bounded

variable {f : Y → ℕ} {ok : Y → Prop} {budget : Y → ℕ}

theorem pre (h : Bounded src ok budget f) {q : U → Y} (hq : ComputableInPolyTime q dst src)
    {good : U → Prop} (hok : ∀ x, good x → ok (q x)) :
    Bounded dst good (budget ∘ q) (fun x => f (q x)) := by
  obtain ⟨r, bounds⟩ := h
  exact ⟨{
    queries := fun x => r.queries (q x)
    width := fun x => r.width (q x)
    decode := fun p => r.decode (q p.1, p.2)
    queries_poly := r.queries_poly.comp hq
    width_poly := r.width_poly.comp hq
    decode_poly := r.decode_poly.comp ((hq.comp (fst _ _)).prod (snd _ _))
    size := fun x => r.size (q x)
    correct := fun x => r.correct (q x)
  }, fun x h => bounds _ (hok x h)⟩

theorem post (h : Bounded src ok budget f) {d : Y × ℕ → ℕ}
    (hd : ComputableInPolyTime d (encProd src encNat) encNat) :
    Bounded src ok budget (fun y => d (y, f y)) := by
  obtain ⟨r, bounds⟩ := h
  exact ⟨{
    queries := r.queries
    width := r.width
    decode := fun p => d (p.1, r.decode p)
    queries_poly := r.queries_poly
    width_poly := r.width_poly
    decode_poly := hd.comp ((fst _ _).prod r.decode_poly)
    size := r.size
    correct := fun y => congrArg (fun a => d (y, a)) (r.correct y)
  }, bounds⟩

/-- Apply a test before constructing the batch. Failed tests give the
empty request list and a zero summand, so the common cutoff only sees
the retained cells and shifts. -/
theorem select_of (h : Bounded src ok budget f) {keep : Y → Bool} {good : Y → Prop}
    (time : ComputableInPolyTime keep src encBool) (pass : ∀ y, good y → keep y → ok y) :
    Bounded src good budget (fun y => if keep y then f y else 0) := by
  obtain ⟨r,bounds⟩ := h
  refine ⟨{
    queries := fun y => if keep y then r.queries y else []
    width := r.width
    decode := fun p => if keep p.1 then r.decode p else 0
    queries_poly := time.ite r.queries_poly (const [])
    width_poly := r.width_poly
    decode_poly := (time.comp (fst src (encList encNat))).ite r.decode_poly (const 0)
    size := ?_
    correct := ?_
  },?_⟩
  · intro y q hq
    split at hq
    · exact r.size y q hq
    · simp at hq
  · intro y
    by_cases test : keep y = true <;> simp [test,r.correct]
  · intro y hy q hq
    dsimp only at hq
    split at hq
    · exact bounds y (pass y hy ‹keep y = true›) q hq
    · simp at hq

theorem select (h : Bounded src ok budget f) {keep : Y → Bool}
    (time : ComputableInPolyTime keep src encBool) :
    Bounded src ok budget (fun y => if keep y then f y else 0) :=
  h.select_of time fun _ hy _ => hy

theorem sum_range {n : Y → ℕ} {F : Y × ℕ → ℕ}
    (hn : ComputableInPolyTime n src encUnary)
    (h : Bounded (encProd src encUnary) (fun p => ok p.1 ∧ p.2 < n p.1) (budget ∘ Prod.fst) F) :
    Bounded src ok budget (fun y => ∑ i ∈ range (n y), F (y, i)) := by
  obtain ⟨r, bounds⟩ := h
  let inputs (y : Y) := (List.range (n y)).map (fun i => (y, i))
  have hp : ComputableInPolyTime inputs src (encList (encProd src encUnary)) :=
    mapWithInput (ComputableInPolyTime.range.comp hn) id'
  let run (p : Y × List ℕ) := (r.decodeMany (inputs p.1, p.2)).sum
  refine ⟨{
    queries := fun y => (inputs y).flatMap r.queries
    width := fun y => ((inputs y).map r.width).sum
    decode := run
    queries_poly := ?_
    width_poly := unary_sum.comp ((map r.width_poly).comp hp)
    decode_poly := binary_sum.comp (r.decodeMany_poly.comp ((hp.comp (fst _ _)).prod (snd _ _)))
    size := ?_
    correct := ?_
  }, ?_⟩
  · simpa only [Function.comp_def, List.flatMap_def] using
      (flatten _).comp ((map r.queries_poly).comp hp)
  · intro y z hz
    obtain ⟨p, hp, hz⟩ := List.mem_flatMap.mp hz
    exact (r.size p z hz).trans (List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩))
  · intro y
    dsimp only [run]
    rw [r.decodeMany_correct]
    simp only [inputs, List.map_map, Function.comp_def, ← List.toFinset_range,
      List.sum_toFinset _ List.nodup_range]
  · intro y valid z hz
    obtain ⟨p, hp, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact bounds _ ⟨valid, List.mem_range.mp hi⟩ z hz

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open FromTable (box box_insert)

def within (ok : Y → Prop) (n : Y → ℕ) (p : Y × (ι → ℕ)) : Prop :=
  ok p.1 ∧ ∀ i, p.2 i < n p.1

variable {n : Y → ℕ} {F : Y × (ι → ℕ) → ℕ}

theorem sum_box (hn : ComputableInPolyTime n src encUnary)
    (h : Bounded (encProd src (encPi encUnary)) (within ok n) (budget ∘ Prod.fst) F) (T : Finset ι) :
    Bounded (encProd src (encPi encUnary)) (within ok n) (budget ∘ Prod.fst)
      (fun p => ∑ b ∈ box T (n p.1) p.2, F (p.1, b)) := by
  induction T using Finset.induction_on with
  | empty =>
    simpa only [box, notMem_empty, ite_false, Fintype.piFinset_singleton, sum_singleton] using h
  | @insert i T hi ih =>
    simp_rw [box_insert T hi]
    have first := fst src (encPi (Index := ι) encUnary)
    have orig := fst (encProd src (encPi (Index := ι) encUnary)) encUnary
    have old := (snd src (encPi (Index := ι) encUnary)).comp orig
    have val := snd (encProd src (encPi (Index := ι) encUnary)) encUnary
    have step := (first.comp orig).prod (pi_update old val i)
    refine sum_range (ok := within ok n) (budget := budget ∘ Prod.fst)
      (hn.comp first) (ih.pre step ?_)
    intro p hp
    refine ⟨hp.1.1, fun j => ?_⟩
    change Function.update p.1.2 i p.2 j < n p.1.1
    by_cases e : j = i
    · subst j
      simpa using hp.2
    · simpa [e] using hp.1.2 j

theorem sum_all (hn : ComputableInPolyTime n src encUnary) (pos : ∀ y, 0 < n y)
    (h : Bounded (encProd src (encPi encUnary)) (within ok n) (budget ∘ Prod.fst) F) :
    Bounded src ok budget (fun y => ∑ b ∈ Fintype.piFinset (fun _ : ι => range (n y)), F (y, b)) := by
  have init : ComputableInPolyTime (fun y : Y => (y, fun _ : ι => 0))
      src (encProd src (encPi encUnary)) := id'.prod (const _)
  simpa only [box, mem_univ, ite_true, Function.comp_def] using
    (sum_box hn h univ).pre init (good := ok) (fun y hy => ⟨hy, fun _ => pos y⟩)

/-- Concatenate the two lists of requests. Only the final operation
on the decoded binary answers depends on their signs. -/
theorem sub {g : Y → ℕ} (hf : Bounded src ok budget f) (hg : Bounded src ok budget g) :
    Bounded src ok budget (fun y => f y - g y) := by
  obtain ⟨r, hr⟩ := hf
  obtain ⟨s, hs⟩ := hg
  refine ⟨{
    queries := fun y => r.queries y ++ s.queries y
    width := fun y => r.width y + s.width y
    decode := fun p => r.decode (p.1, p.2.take (r.queries p.1).length) -
      s.decode (p.1, p.2.drop (r.queries p.1).length)
    queries_poly := (listAppend _).comp (r.queries_poly.prod s.queries_poly)
    width_poly := unary_add' r.width_poly s.width_poly
    decode_poly := ?_
    size := ?_
    correct := ?_
  }, ?_⟩
  · have key := fst src (encList encNat)
    have answers := snd src (encList encNat)
    have len := r.queries_poly.length_list'.comp key
    exact binary_sub' (r.decode_poly.comp (key.prod (listTakeWithInput answers len)))
      (s.decode_poly.comp (key.prod (listDropWithInput answers len)))
  · intro y q hq
    rcases List.mem_append.mp hq with h | h
    · exact (r.size y q h).trans (Nat.le_add_right _ _)
    · exact (s.size y q h).trans (Nat.le_add_left _ _)
  · intro y
    rw [List.map_append, List.take_left' (List.length_map _), List.drop_left' (List.length_map _),
      r.correct, s.correct]
  · intro y hy p hp
    rcases List.mem_append.mp hp with e | e
    · exact hr _ hy _ e
    · exact hs _ hy _ e

end Bounded
end GraphCounting.Wilf.Query
