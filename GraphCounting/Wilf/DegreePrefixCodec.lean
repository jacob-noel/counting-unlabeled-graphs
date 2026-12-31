module

public import GraphCounting.Wilf.DegreeLexTime

/-! # The prefix code of Lemma 11.1

A nonempty prefix is named by its depth and the rank of its first
completion. On reading a proposed rank we unrank the whole word, take
the indicated prefix, and check that its interval starts there. The
root has its own name even when there are no retained completions.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

/-- The second field at depth zero is the value of the omitted rank. -/
def prefixCode (count : List ℕ → ℕ) (u : List ℕ) : ℕ × ℕ :=
  (u.length,rank count u)

def readPrefix (count : List ℕ → ℕ) (a m : ℕ) (p : ℕ × ℕ) : Bool × List ℕ :=
  if p.1 = 0 then (decide (p.2 = 0),[])
  else
    let u := (unrank count a m p.2).take p.1
    (decide (p.1 ≤ m) && decide (p.2 < count []) &&
      decide (rank count u = p.2) && decide (0 < count u),u)

/-- The two interval bounds and the first-completion law needed from
a language of fixed-length words. -/
def PrefixRanks (count : List ℕ → ℕ) (a m : ℕ) : Prop :=
  ∀ u, 0 < count u → u.length ≤ m ∧ rank count u < count [] ∧
    (unrank count a m (rank count u)).take u.length = u

section Correct

variable {count : List ℕ → ℕ} {a m : ℕ} {u v : List ℕ} {p : ℕ × ℕ}

theorem prefixCode_nil (count : List ℕ → ℕ) : prefixCode count [] = (0,0) := by
  simp [prefixCode,rank]

private theorem unrank_size (count : List ℕ → ℕ) (a m r : ℕ) :
    (unrank count a m r).length = m := by
  unfold unrank
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply',advance,ih]

/-- Any accepted name is exactly the name of the recovered prefix.
This direction uses only the explicit checks and the unranking length. -/
theorem readPrefix_sound (h : readPrefix count a m p = (true,u)) :
    (u = [] ∨ 0 < count u) ∧ prefixCode count u = p := by
  unfold readPrefix at h
  split at h
  next zero =>
    obtain ⟨eq,rfl⟩ := Prod.mk.inj h
    rw [prefixCode_nil]
    exact ⟨Or.inl rfl,Prod.ext zero.symm (of_decide_eq_true eq).symm⟩
  next =>
    obtain ⟨ok,rfl⟩ := Prod.mk.inj h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨len,_⟩,same⟩,pos⟩ := ok
    refine ⟨Or.inr pos,Prod.ext ?_ same⟩
    rw [prefixCode,List.length_take,unrank_size,Nat.min_eq_left len]

theorem readPrefix_code (laws : PrefixRanks count a m) (hu : u = [] ∨ 0 < count u) :
    readPrefix count a m (prefixCode count u) = (true,u) := by
  by_cases empty : u = []
  · rw [empty,prefixCode_nil]
    rfl
  have pos := hu.resolve_left empty
  obtain ⟨len,lt,first⟩ := laws u pos
  simp [prefixCode,readPrefix,empty,len,lt,first,pos]

theorem readPrefix_iff (laws : PrefixRanks count a m) :
    readPrefix count a m p = (true,u) ↔
      (u = [] ∨ 0 < count u) ∧ prefixCode count u = p := by
  refine ⟨readPrefix_sound,?_⟩
  rintro ⟨hu,rfl⟩
  exact readPrefix_code laws hu

theorem readPrefix_image (laws : PrefixRanks count a m) (p : ℕ × ℕ) :
    (readPrefix count a m p).1 = true ↔
      ∃ u, (u = [] ∨ 0 < count u) ∧ prefixCode count u = p := by
  constructor
  · intro ok
    exact ⟨_,readPrefix_sound (Prod.ext ok rfl)⟩
  · rintro ⟨u,hu,rfl⟩
    rw [readPrefix_code laws hu]

theorem prefixCode_inj (laws : PrefixRanks count a m)
    (hu : u = [] ∨ 0 < count u) (hv : v = [] ∨ 0 < count v)
    (same : prefixCode count u = prefixCode count v) : u = v := by
  have h := readPrefix_code laws hu
  rw [same,readPrefix_code laws hv] at h
  exact (Prod.mk.inj h).2.symm

end Correct

open Turing.MultiTapeTM ComputableInPolyTime

abbrev encPrefixCode := encProd encUnary encNat

variable {X : Type} {src : X ↪ List Bool} {count : X → List ℕ → ℕ}
    {a m : X → ℕ} {u : X → List ℕ} {p : X → ℕ × ℕ}

theorem prefixCode_time
    (hc : ComputableInPolyTime (fun y => count y.1 y.2) (encProd src (encList encUnary)) encNat)
    (hu : ComputableInPolyTime u src (encList encUnary)) :
    ComputableInPolyTime (fun x => prefixCode (count x) (u x)) src encPrefixCode :=
  hu.length_list'.prod (rank_time hc hu)

theorem readPrefix_time
    (hc : ComputableInPolyTime (fun y => count y.1 y.2) (encProd src (encList encUnary)) encNat)
    (ha : ComputableInPolyTime a src encUnary) (hm : ComputableInPolyTime m src encUnary)
    (hp : ComputableInPolyTime p src encPrefixCode) :
    ComputableInPolyTime (fun x => readPrefix (count x) (a x) (m x) (p x))
      src (encProd encBool (encList encUnary)) := by
  have depth := hp.fst'
  have r := hp.snd'
  have word := listTakeWithInput (unrank_time hc ha hm r) depth
  have total := hc.comp (id'.prod (const []))
  have size := hc.comp (id'.prod word)
  have bounds := bool_and' (unary_le' depth hm) (binary_lt' r total)
  have first := decide_eq' (rank_time hc word) r
  have ok := bool_and' (bool_and' bounds first) (binary_lt' (const 0) size)
  exact ite_decide (unary_beq depth (const 0))
    ((decide_eq' r (const 0)).prod (const [])) (ok.prod word)

end GraphCounting.Wilf.Degrees.Reserve.Machine
