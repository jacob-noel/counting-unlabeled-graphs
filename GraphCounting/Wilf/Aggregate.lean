module

public import GraphCounting.Complexity.Batch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi

/-! # Summing over a fixed number of unary coordinates

Each outer summation concatenates all inner query lists before any
replies arrive. Splitting the list of answers and adding the binary
outputs are polynomial-time operations, also for empty ranges.
-/

@[expose] public section

namespace GraphCounting.Wilf

open Finset Turing.MultiTapeTM ComputableInPolyTime

variable {Y U : Type} {src : Y ↪ List Bool} {dst : U ↪ List Bool}

def FromTable (table : ℕ → ℕ → ℕ) (src : Y ↪ List Bool) (f : Y → ℕ) : Prop :=
  Nonempty (Batch src (encProd encUnary encUnary) f (Function.uncurry table))

namespace FromTable

variable {table : ℕ → ℕ → ℕ}

variable {f : Y → ℕ}

theorem pre (h : FromTable table src f) {q : U → Y} (hq : ComputableInPolyTime q dst src) :
    FromTable table dst (fun x => f (q x)) := by
  obtain ⟨r⟩ := h
  exact ⟨{
    queries := fun x => r.queries (q x)
    width := fun x => r.width (q x)
    decode := fun p => r.decode (q p.1, p.2)
    queries_poly := r.queries_poly.comp hq
    width_poly := r.width_poly.comp hq
    decode_poly := r.decode_poly.comp ((hq.comp (fst _ _)).prod (snd _ _))
    size := fun x => r.size (q x)
    correct := fun x => r.correct (q x)
  }⟩

theorem post (h : FromTable table src f) {d : Y × ℕ → ℕ}
    (hd : ComputableInPolyTime d (encProd src encNat) encNat) :
    FromTable table src (fun y => d (y, f y)) := by
  obtain ⟨r⟩ := h
  exact ⟨{
    queries := r.queries
    width := r.width
    decode := fun p => d (p.1, r.decode p)
    queries_poly := r.queries_poly
    width_poly := r.width_poly
    decode_poly := hd.comp ((fst _ _).prod r.decode_poly)
    size := r.size
    correct := fun y => congrArg (fun a => d (y, a)) (r.correct y)
  }⟩

theorem sum_range {n : Y → ℕ} {F : Y × ℕ → ℕ}
    (hn : ComputableInPolyTime n src encUnary) (h : FromTable table (encProd src encUnary) F) :
    FromTable table src (fun y => ∑ i ∈ range (n y), F (y, i)) := by
  obtain ⟨r⟩ := h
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
  }⟩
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

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Free the coordinates in T, retaining the supplied values outside it. -/
def box (T : Finset ι) (n : ℕ) (a : ι → ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun i => if i ∈ T then range n else {a i}

theorem box_insert (T : Finset ι) {i : ι} (hi : i ∉ T) (n : ℕ) (a : ι → ℕ)
    (F : (ι → ℕ) → ℕ) :
    ∑ b ∈ box (insert i T) n a, F b =
      ∑ j ∈ range n, ∑ b ∈ box T n (Function.update a i j), F b := by
  have cov : ∀ b ∈ box (insert i T) n a, b i ∈ range n := by
    intro b hb
    simpa using (Fintype.mem_piFinset.mp hb i)
  rw [← sum_fiberwise_of_maps_to cov]
  refine sum_congr rfl fun j hj => ?_
  let U (h : ι) := if h ∈ insert i T then range n else {a h}
  have eq : Function.update U i {j} = fun h =>
      if h ∈ T then range n else {Function.update a i j h} := by
    funext h
    by_cases e : h = i
    · simp [e, hi]
    · simp [U, e]
  unfold box
  rw [← Fintype.piFinset_update_singleton_eq_filter_piFinset_eq U i (by simpa [U] using hj), eq]

variable {n : Y → ℕ} {F : Y × (ι → ℕ) → ℕ}

theorem sum_box (hn : ComputableInPolyTime n src encUnary)
    (h : FromTable table (encProd src (encPi encUnary)) F) (T : Finset ι) :
    FromTable table (encProd src (encPi encUnary))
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
    exact sum_range (hn.comp first) (ih.pre step)

theorem sum_all (hn : ComputableInPolyTime n src encUnary)
    (h : FromTable table (encProd src (encPi encUnary)) F) :
    FromTable table src (fun y => ∑ b ∈ Fintype.piFinset (fun _ : ι => range (n y)), F (y, b)) := by
  have init : ComputableInPolyTime (fun y : Y => (y, fun _ : ι => 0))
      src (encProd src (encPi encUnary)) := id'.prod (const _)
  simpa only [box, mem_univ, ite_true] using (sum_box hn h univ).pre init

/-- Concatenate the two lists of requests. Only the final operation
on the decoded binary answers depends on their signs. -/
theorem sub {g : Y → ℕ} (hf : FromTable table src f) (hg : FromTable table src g) :
    FromTable table src (fun y => f y - g y) := by
  obtain ⟨r⟩ := hf
  obtain ⟨s⟩ := hg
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
  }⟩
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

end FromTable

end GraphCounting.Wilf
