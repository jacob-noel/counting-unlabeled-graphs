module

public import GraphCounting.Wilf.TileTests

/-!
# Three-symbol windows as ordinary tiles

A row of symbols determines a unique row of overlapping triples.
Missing neighbours are represented by `none` exactly at the two ends.
The vertical test reads the upper triple and only the lower centre.
The correspondence is bijective for every side length, including zero
and one, and preserves all statistics of the centre symbols.
-/

@[expose] public section

namespace GraphCounting.Wilf.Windows

open Tiles

abbrev Triple (α : Type) := Option α × α × Option α

variable {α : Type} {m ℓ : ℕ}

/-- Extract the actual neighbours of one symbol. -/
def window (row : Fin m → α) (j : Fin m) : Triple α :=
  (if j.val = 0 then none else some (row ⟨j.val - 1, by omega⟩),
   row j,
   if h : j.val + 1 = m then none else some (row ⟨j.val + 1, by omega⟩))

/-- Lift the entire square without any auxiliary choices. -/
def expand (A : Square m α) : Square m (Triple α) :=
  fun i j => window (A i) j

/-- Forget both neighbours. -/
def centres (B : Square m (Triple α)) : Square m α :=
  fun i j => (B i j).2.1

@[simp] theorem centres_expand (A : Square m α) : centres (expand A) = A := rfl

/-- The conditions of the original tableau. -/
structure Rules (α : Type) where
  site : Mark → Mark → Triple α → Prop
  step : Triple α → α → Prop

structure Tableau (R : Rules α) (ℓ : ℕ) (A : Square m α) : Prop where
  site : ∀ i j, R.site (boundary ℓ i) (boundary ℓ j) (window (A i) j)
  step : ∀ i i' j, i.val + 1 = i'.val → R.step (window (A i) j) (A i' j)

/-- Only the column mark controls the left and right ends. -/
def ends (col : Mark) (w : Triple α) : Prop :=
  (w.1 = none ↔ col.first = true) ∧ (w.2.2 = none ↔ col.last = true)

/-- Consecutive windows agree on both shared symbols. -/
def overlap (u v : Triple α) : Prop :=
  u.2.2 = some v.2.1 ∧ v.1 = some u.2.1

/-- These three predicates are independent of the side length and input. -/
def tiles (R : Rules α) : Tiles.Rules (Triple α) where
  site i j w := ends j w ∧ R.site i j w
  horizontal := overlap
  vertical u v := R.step u v.2.1

theorem window_ends (row : Fin m → α) (ℓ : ℕ) (j : Fin m) :
    ends (boundary ℓ j) (window row j) := by
  unfold ends window boundary
  simp only [decide_eq_true_eq]
  constructor <;> split <;> simp_all

theorem window_overlap (row : Fin m → α) (j k : Fin m) (e : j.val + 1 = k.val) :
    overlap (window row j) (window row k) := by
  have left : k.val ≠ 0 := by omega
  have right : j.val + 1 ≠ m := by omega
  simp only [overlap, window, dite_eq_right right, ite_eq_right left, Option.some.injEq]
  exact ⟨congrArg row (Fin.ext e), congrArg row (Fin.ext (by dsimp; omega))⟩

variable {R : Rules α} {A : Square m α} {B : Square m (Triple α)}

theorem Tableau.grid (h : Tableau R ℓ A) : Grid (tiles R) ℓ (expand A) where
  site i j := ⟨window_ends _ _ _, h.site i j⟩
  vertical i i' j e := h.step i i' j e
  horizontal i j k e := window_overlap (A i) j k e

theorem grid_expand_iff : Grid (tiles R) ℓ (expand A) ↔ Tableau R ℓ A :=
  ⟨fun h => ⟨fun i j => (h.site i j).2, h.vertical⟩, Tableau.grid⟩

/-- Interior neighbours are fixed by one adjacent tile. At an endpoint
the site test fixes the missing neighbour. This argument is independent
of the machine's site and step predicates. -/
theorem window_unique {row : Fin m → Triple α}
    (boundaryOK : ∀ j, ends (boundary ℓ j) (row j))
    (adjacent : ∀ j k : Fin m, j.val + 1 = k.val → overlap (row j) (row k))
    (j : Fin m) :
    window (fun k => (row k).2.1) j = row j := by
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · by_cases first : j.val = 0
    · have missing := (boundaryOK j).1.mpr (by simp [boundary, first])
      simp [window, first, missing]
    · let k : Fin m := ⟨j.val - 1, by omega⟩
      have prev := (adjacent k j (by dsimp [k]; omega)).2
      simp only [window, ite_eq_right first]
      exact prev.symm
  · by_cases last : j.val + 1 = m
    · have missing := (boundaryOK j).2.mpr (by simp [boundary, last])
      simp [window, last, missing]
    · let k : Fin m := ⟨j.val + 1, by omega⟩
      have next := (adjacent j k rfl).1
      simp only [window, dite_eq_right last]
      exact next.symm

theorem expand_centres (h : Grid (tiles R) ℓ B) : expand (centres B) = B := by
  funext i j
  exact window_unique (row := B i) (ℓ := ℓ) (fun k => (h.site i k).1)
    (fun k k' e => h.horizontal i k k' e) j

theorem tableau_centres (h : Grid (tiles R) ℓ B) : Tableau R ℓ (centres B) := by
  rw [← grid_expand_iff, expand_centres h]
  exact h

/-- The projection onto centres detects validity and the unique lift. -/
theorem grid_iff :
    Grid (tiles R) ℓ B ↔ Tableau R ℓ (centres B) ∧ expand (centres B) = B := by
  refine ⟨fun h => ⟨tableau_centres h, expand_centres h⟩, ?_⟩
  rintro ⟨h, eq⟩
  exact eq ▸ h.grid

theorem unique_grid (h : Tableau R ℓ A) :
    ∃! B : Square m (Triple α), Grid (tiles R) ℓ B ∧ centres B = A := by
  refine ⟨expand A, ⟨h.grid, rfl⟩, ?_⟩
  rintro B ⟨good, eq⟩
  rw [← eq, expand_centres good]

/-- The lift is parsimonious, even with arbitrary additional conditions
on the original array. -/
def constrainedEquiv (R : Rules α) (ℓ m : ℕ) (test : Square m α → Prop) :
    {A : Square m α // Tableau R ℓ A ∧ test A} ≃
    {B : Square m (Triple α) // Grid (tiles R) ℓ B ∧ test (centres B)} where
  toFun A := ⟨expand A.val, A.property.1.grid, A.property.2⟩
  invFun B := ⟨centres B.val, tableau_centres B.property.1, B.property.2⟩
  left_inv _ := rfl
  right_inv B := Subtype.ext (expand_centres B.property.1)

def gridEquiv (R : Rules α) (ℓ m : ℕ) :
    {A : Square m α // Tableau R ℓ A} ≃
    {B : Square m (Triple α) // Grid (tiles R) ℓ B} where
  toFun A := ⟨expand A.val, A.property.grid⟩
  invFun B := ⟨centres B.val, tableau_centres B.property⟩
  left_inv _ := rfl
  right_inv B := Subtype.ext (expand_centres B.property)

/-- Count the positions satisfying a fixed test of the marks and symbol. -/
def population (ℓ : ℕ) (test : Mark → Mark → α → Bool) (A : Square m α) : ℕ :=
  ((Finset.univ : Finset (Fin m × Fin m)).filter fun z =>
    test (boundary ℓ z.1) (boundary ℓ z.2) (A z.1 z.2)).card

/-- The corresponding population on tiles is exactly the same statistic. -/
theorem population_expand (ℓ : ℕ) (test : Mark → Mark → α → Bool) (A : Square m α) :
    population ℓ (fun i j w => test i j w.2.1) (expand A) = population ℓ test A := rfl

theorem population_gridEquiv (R : Rules α) (ℓ : ℕ) (test : Mark → Mark → α → Bool)
    (A : {A : Square m α // Tableau R ℓ A}) :
    population ℓ (fun i j w => test i j w.2.1) ((gridEquiv R ℓ m) A).val =
      population ℓ test A.val := rfl

/-- In particular one can count distinguished symbols on the first row,
without assuming that a first row exists. -/
theorem first_row_population (ℓ : ℕ) (test : α → Bool) (A : Square m α) :
    population ℓ (fun i _ w => i.first && test w.2.1) (expand A) =
      population ℓ (fun i _ x => i.first && test x) A := rfl

/-- Restriction to any specified population remains a bijection. -/
def populationEquiv (R : Rules α) (ℓ m : ℕ) (test : Mark → Mark → α → Bool) (k : ℕ) :
    {A : Square m α // Tableau R ℓ A ∧ population ℓ test A = k} ≃
    {B : Square m (Triple α) // Grid (tiles R) ℓ B ∧
      population ℓ (fun i j w => test i j w.2.1) B = k} :=
  constrainedEquiv R ℓ m (fun A => population ℓ test A = k)

end GraphCounting.Wilf.Windows
