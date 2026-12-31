module

public import GraphCounting.Wilf.DegreeBinomialTime
public import GraphCounting.Wilf.LocalDivisionFloor

/-! # Numbering the edges of a middle graph

The pair i < j occupies position binom(j,2) + i. Thus the lower labels
occupy precisely the initial segment used in binomial unranking.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Binomial

open Finset Reflection Reflection.Machine
open scoped Classical

variable {n m : ℕ}

def index (i j : ℕ) := (max i j).choose 2 + min i j

theorem index_swap (i j : ℕ) : index i j = index j i := by
  rw [index,index,max_comm,min_comm]

theorem index_order {i j : ℕ} (h : i < j) : index i j = j.choose 2 + i := by
  rw [index,max_eq_right h.le,min_eq_left h.le]

theorem index_limit {i j : ℕ} (lt : i < j) (hj : j < n) : index i j < n.choose 2 := by
  rw [index_order lt]
  apply lt_of_lt_of_le _ (Nat.choose_le_choose 2 hj)
  rw [Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1 = 2 from rfl]
  omega

theorem index_unique {i j u v : ℕ} (h : i < j) (g : u < v) (e : index i j = index u v) :
    i = u ∧ j = v := by
  have eq : j = v := by
    rcases lt_trichotomy j v with lt|eq|gt
    · have := index_limit h lt
      rw [e,index_order g] at this
      omega
    · exact eq
    · have := index_limit g gt
      rw [← e,index_order h] at this
      omega
  subst v
  rw [index_order h,index_order g] at e
  exact ⟨Nat.add_left_cancel e,rfl⟩

theorem index_all {t : ℕ} (h : t < n.choose 2) :
    ∃ i j : Fin n, i < j ∧ index i.val j.val = t := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    by_cases e : t < n.choose 2
    · obtain ⟨i,j,ij,hij⟩ := ih e
      exact ⟨i.castSucc,j.castSucc,Fin.castSucc_lt_castSucc_iff.mpr ij,hij⟩
    rw [Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1 = 2 from rfl] at h
    have le : t - n.choose 2 < n := by omega
    exact ⟨⟨_,le.trans (Nat.lt_succ_self n)⟩,Fin.last n,le,
      (index_order le).trans (Nat.add_sub_of_le (by omega))⟩

def graph (n : ℕ) (f : ℕ → Bool) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ f (index i.val j.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [index_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def key : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun i j => index i.val j.val,fun _ _ => index_swap _ _⟩

theorem ordered {e : Sym2 (Fin n)} {f : ℕ → Bool} (he : e ∈ (graph n f).edgeFinset) :
    ∃ i j : Fin n, i < j ∧ e = s(i,j) ∧ f (index i.val j.val) = true := by
  induction e using Sym2.inductionOn with
  | mk i j =>
    have a : (graph n f).Adj i j := SimpleGraph.mem_edgeFinset.mp he
    rcases lt_or_gt_of_ne a.1 with lt|gt
    · exact ⟨i,j,lt,rfl,a.2⟩
    · exact ⟨j,i,gt,Sym2.eq_swap,a.symm.2⟩

theorem graph_size (n : ℕ) (f : ℕ → Bool) :
    (graph n f).edgeFinset.card = count (n.choose 2) f := by
  refine card_bij (fun e _ => key e) ?_ ?_ ?_
  · intro e he
    obtain ⟨i,j,lt,rfl,set⟩ := ordered he
    exact mem_filter.mpr ⟨mem_range.mpr (index_limit lt j.isLt),set⟩
  · intro e he g hg same
    obtain ⟨i,j,lt,rfl,_⟩ := ordered he
    obtain ⟨u,v,lt',rfl,_⟩ := ordered hg
    obtain ⟨a,b⟩ := index_unique (Fin.lt_def.mp lt) (Fin.lt_def.mp lt') same
    rw [Fin.ext a,Fin.ext b]
  · intro t ht
    obtain ⟨i,j,ij,e⟩ := index_all (mem_range.mp (mem_filter.mp ht).1)
    exact ⟨s(i,j),SimpleGraph.mem_edgeFinset.mpr
      (show (graph n f).Adj i j from ⟨ij.ne,by rw [e]; exact (mem_filter.mp ht).2⟩),e⟩

def makeGraph (n m r : ℕ) :=
  make n fun i j => decide (i ≠ j) && bit (n.choose 2) m r (index i j)

def edgeAt (n : ℕ) (B : Board) (t : ℕ) :=
  (List.range n).any fun i => (List.range n).any fun j =>
    decide (i < j ∧ index i j = t) && read B i j

def rankGraph (n : ℕ) (B : Board) := rank (n.choose 2) (edgeAt n B)

theorem makeGraph_eq (n m r : ℕ) :
    makeGraph n m r = board (graph n (bit (n.choose 2) m r)) := by
  apply make_eq
  intro i j
  simp [graph,Fin.ext_iff]

theorem edgeAt_eq (f : ℕ → Bool) (t : ℕ) (h : t < n.choose 2) :
    edgeAt n (board (graph n f)) t = f t := by
  apply Bool.eq_iff_iff.mpr
  simp only [edgeAt,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,j,hj,⟨lt,rfl⟩,e⟩
    have adj := (read_board (graph n f) ⟨i,hi⟩ ⟨j,hj⟩).symm.trans e
    exact (of_decide_eq_true adj).2
  · intro ht
    obtain ⟨i,j,ij,rfl⟩ := index_all h
    exact ⟨i.val,i.isLt,j.val,j.isLt,⟨ij,rfl⟩,(read_board _ i j).trans
      (decide_eq_true ⟨ij.ne,ht⟩)⟩

theorem rank_make {r : ℕ} (h : r < (n.choose 2).choose m) :
    rankGraph n (makeGraph n m r) = r := by
  rw [makeGraph_eq,rankGraph,rank_congr (edgeAt_eq _)]
  exact (round_trip h).2

noncomputable def fromRank (n m : ℕ) : Fin ((n.choose 2).choose m) ↪ FixedSize n m where
  toFun r := ⟨graph n (bit (n.choose 2) m r.val),
    (graph_size _ _).trans (round_trip r.isLt).1⟩
  inj' := by
    intro r s e
    have eq := congrArg (fun g : FixedSize n m => board g.val) e
    apply Fin.ext
    rw [← rank_make r.isLt, ← rank_make s.isLt, makeGraph_eq, makeGraph_eq]
    exact congrArg (rankGraph n) eq

end GraphCounting.Wilf.Degrees.Binomial
