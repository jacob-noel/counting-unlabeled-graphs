module

public import GraphCounting.Wilf.FourierMachine
public import GraphCounting.Wilf.DegreeOutsideProduct

/-! # The weighted product over the outside orbits in §11.3

At the first pair of each orbit the prefix fixes its bit or leaves it
free. The two possible weights already account for all pairs in the
orbit, so a free bit contributes their sum exactly once.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion.Strip Fourier.Machine

def weightedOutside (m n a : ℕ) (h : Header) (u : List ℕ)
    (w : ℕ → ℕ → Bool → List ℕ) : List ℕ :=
  let keys := outsideKeys n a h
  baseCodec.prod m (keys.map fun key =>
    let i := keys.idxOf key
    let weight := w (key / n) (key % n)
    if i < u.length then weight (decide (u.getD i 0 = 1))
    else baseCodec.add m (weight false) (weight true))

section Correctness

open scoped Classical

private theorem free_or_fixed (m : ℕ) (W : Prop → Scalar m) (fixed value : Bool) :
    (if fixed then baseCodec.encode m (W (value = true))
     else baseCodec.add m (baseCodec.encode m (W False)) (baseCodec.encode m (W True))) =
      baseCodec.encode m (factor (permits (if fixed then some value else none)) W) := by
  cases fixed <;> cases value <;> simp [factor,permits,baseCodec.add_eq]

theorem weightedOutside_eq {n a : ℕ} (m : ℕ) (b : Table.Sides n) (ha : 0 < a)
    (P : Pattern b.2 a) (d : ℕ) (u : List ℕ)
    (len : u.length = d - (orderedColumns b.2 ha).length * (a+1))
    (ok : ∀ o : Outside b.2 a, agreesUpTo [if P.2 o then 1 else 0]
      (piece u 1 ((orderedOutside b.2 a).idxOf o)))
    (w : ℕ → ℕ → Bool → List ℕ) (W : PairOrbit (Table.rep b.1) → Prop → Scalar m)
    (hw : ∀ (i j : Fin n) (ne : i ≠ j) (e : Bool),
      w i.val j.val e = baseCodec.encode m (W (pairClass (Table.rep b.1) i j ne) (e = true))) :
    weightedOutside m n a (header b) u w =
      baseCodec.encode m (∏ o : Outside b.2 a, factor (permits ((wordCut ha P d).outside o))
        (W o.val)) := by
  let key := fun o : Outside b.2 a => orbitCode o.val
  let term := fun o : Outside b.2 a => factor (permits ((wordCut ha P d).outside o)) (W o.val)
  have inj : Function.Injective key := orbitCode_injective.comp Subtype.val_injective
  have keys : outsideKeys n a (header b) = (orderedOutside b.2 a).map key := by
    rw [outsideKeys_eq,orderedOutside,map_inKeyOrder]
  have nd : (orderedOutside b.2 a).Nodup := by
    let _ := LinearOrder.lift' key inj
    exact sort_nodup _ _
  have all : (orderedOutside b.2 a).toFinset = univ := by ext o; simp [orderedOutside]
  have prod : ((orderedOutside b.2 a).map term).prod = ∏ o, term o := by
    rw [← List.prod_toFinset _ nd,all]
  rw [weightedOutside,keys,← prod,← baseCodec.prod_eq]
  simp only [List.map_map]
  apply congrArg (baseCodec.prod m)
  apply List.map_congr_left
  intro o _
  obtain ⟨i,j,lt,same,left,right⟩ := orbitCode_endpoints o.val
  simp only [Function.comp_apply,index_map inj,term,← outsideEntry b ha P d u len o (ok o)]
  simp only [key,left,right,hw i j lt.ne,same,Bool.false_eq_true,eq_self]
  simpa only [decide_eq_true_eq] using free_or_fixed m (W o.val)
    (decide ((orderedOutside b.2 a).idxOf o < u.length))
    (decide (u.getD ((orderedOutside b.2 a).idxOf o) 0 = 1))

end Correctness

open Turing.MultiTapeTM ComputableInPolyTime

theorem weightedOutside_time {X : Type} {src : X ↪ List Bool}
    {m n a : X → ℕ} {h : X → Header} {u : X → List ℕ} {w : X → ℕ → ℕ → Bool → List ℕ}
    (hm : ComputableInPolyTime m src encUnary)
    (hn : ComputableInPolyTime n src encUnary) (ha : ComputableInPolyTime a src encUnary)
    (hh : ComputableInPolyTime h src encHeader) (hu : ComputableInPolyTime u src (encList encUnary))
    (hw : ComputableInPolyTime
      (fun y : X × ℕ × ℕ × Bool => w y.1 y.2.1 y.2.2.1 y.2.2.2)
      (encProd src (encProd encUnary (encProd encUnary encBool))) (encList encNat)) :
    ComputableInPolyTime (fun x => weightedOutside (m x) (n x) (a x) (h x) (u x) (w x))
      src (encList encNat) := by
  have keys := outsideKeys_time hn ha hh
  apply baseCodec.prod_poly hm
  apply mapWithInput keys
  have p := fst src encUnary
  have key := snd src encUnary
  have i := idxOfWithInput (keys.comp p) key
  have suffix := hu.comp p
  have row := unary_div' key (hn.comp p)
  have col := unary_mod' key (hn.comp p)
  have bit := decide_eq' (listGetDWithInput suffix i 0) (const 1)
  exact ite_decide (unary_lt' i suffix.length_list')
    (hw.comp (p.prod (row.prod (col.prod bit))))
    (baseCodec.add_poly (hm.comp p)
      (hw.comp (p.prod (row.prod (col.prod (const false)))))
      (hw.comp (p.prod (row.prod (col.prod (const true))))))

end GraphCounting.Wilf.Degrees.Reserve.Machine
