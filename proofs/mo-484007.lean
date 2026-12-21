import OMAStatements.S_mo_484007
import Mathlib

/-!
# The least target of a cofinal rank embedding

Source: https://mathoverflow.net/questions/484007/query-about-extender-embeddings
Credit: @Cameron-Lyons

For c an ordinal, let H(c) be the first beth fixed point above c.
Take the least l admitting a witness from some k. Its domain height
H(k) is strictly below l. At a target parameter t form the forest of
partial elementary maps from rank cuts below H(d) to corresponding
cuts below H(t), allowing every d with H(d) < t. Each level requires
preservation of all formulas evaluated on the FULL rank structures,
but with parameters from that level. Formula evaluation here involves
only satisfaction for set structures.

The forest at k is well founded, since a branch would glue to a
witness with target k. Its nodes are small and a decreasing ordinal
labelling can be coded by a single set of Kuratowski pairs. If the
embedding extended, the first-order assertion that such a labelling
exists would hold at l in the target. But there the restriction
graphs of the given embedding are present one by one, since each has
rank below H(l). This yields a descending sequence of labels in the
ambient universe. No closure assumption on the inner model under
countable sequences is being made.

In the class language the test relation on codes is a definitional
expansion. Every ingredient of edge l is computed with sets whose
existence and values agree in the target: finite-stage beth iterations,
bounded graphs and pure membership satisfaction for set structures.
The graph in the code determines all values used by part and same.
Extending a graph arbitrarily off its cut is just a Lean convenience.
This is why the model need not contain the branch as a set.
-/

namespace OMA.S_mo_484007

open Set Function Order
open scoped Classical Ordinal Cardinal ZFSet

noncomputable section

/-! ## Cofinality and beth closure of the two heights -/

lemma normal_b : IsNormal (fun a : Ord => (Cardinal.beth a).ord) :=
  Cardinal.isNormal_ord.comp Cardinal.isNormal_beth

lemma increasing (k : Ord) : StrictMono (step k) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [step]
  exact normal_b.strictMono.le_apply.trans_lt (lt_succ _)

lemma below (k : Ord) (n : ℕ) : step k n < height k :=
  ((increasing k) (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup _ _)

lemma start_lt (k : Ord) (n : ℕ) : k < step k n :=
  (show k < step k 0 from lt_succ k).trans_le ((increasing k).monotone (Nat.zero_le n))

lemma base_lt (k : Ord) : k < height k := (start_lt k 0).trans (below k 0)

lemma fixed_height (k : Ord) : (Cardinal.beth (height k)).ord = height k := by
  refine le_antisymm ?_ normal_b.strictMono.le_apply
  have hb : BddAbove (Set.range (step k)) := ⟨height k, by
    rintro _ ⟨n, rfl⟩
    exact (below k n).le⟩
  rw [show (Cardinal.beth (height k)).ord = ⨆ n, (Cardinal.beth (step k n)).ord
    from normal_b.map_iSup hb]
  exact Ordinal.iSup_le fun i => ((lt_succ _).trans (below k (i+1))).le

lemma count_limit (k : Ord) : countableLimit (height k) :=
  ⟨step k, increasing k, below k, fun _ h => Ordinal.lt_iSup_iff.mp h⟩

lemma closed_succ {a k : Ord} (h : a < height k) : succ a < height k := by
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp h
  exact (succ_le_of_lt hn).trans_lt (below k n)

lemma small_nat (k : Ord) (n : ℕ) : (n : Ord) < height k := by
  refine (Ordinal.natCast_lt_omega0 n).trans_le ?_
  rw [← fixed_height k, ← Cardinal.ord_aleph0]
  exact Cardinal.isNormal_ord.monotone (Cardinal.aleph0_le_beth _)

/-! ## Restriction codes and their rank bounds -/

lemma key {k k' : Ord} {n n' : ℕ} {f g : Z → Z}
    (eq : node k n f = node k' n' g) : k = k' ∧ n = n' ∧ same k n f g := by
  obtain ⟨e1,e2⟩ := ZFSet.pair_inj.mp eq
  obtain ⟨e3,e4⟩ := ZFSet.pair_inj.mp e2
  have hk := Ordinal.toZFSet_injective e1
  have hn := Nat.cast_injective (Ordinal.toZFSet_injective e3)
  subst k' n'
  refine ⟨rfl,rfl,fun x hx => ?_⟩
  have hm : ZFSet.pair x (f x) ∈ graph (step k n) f :=
    ZFSet.mem_range.mpr ⟨⟨x, ZFSet.mem_vonNeumann.mpr hx⟩,rfl⟩
  rw [e4] at hm
  obtain ⟨⟨y,_⟩,he⟩ := ZFSet.mem_range.mp hm
  obtain ⟨rfl,he'⟩ := ZFSet.pair_inj.mp he
  exact he'.symm

lemma pair_bound {x y : Z} {a : Ord} (hx : low a x) (hy : low a y) :
    low (succ (succ a)) (ZFSet.pair x y) := by
  unfold low at *
  rw [ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_singleton, ZFSet.rank_pair]
  exact max_lt (succ_le_succ (succ_le_of_lt hx) |>.trans_lt (lt_succ _))
    (succ_le_succ (max_le (succ_le_of_lt hx) (succ_le_of_lt hy)) |>.trans_lt (lt_succ _))

lemma pair_low {x y : Z} {l : Ord} (hx : low (height l) x) (hy : low (height l) y) :
    low (height l) (ZFSet.pair x y) := by
  have hm := max_lt hx hy
  have hp := pair_bound (x := x) (y := y) (a := succ (max x.rank y.rank))
    ((le_max_left _ _).trans_lt (lt_succ _)) ((le_max_right _ _).trans_lt (lt_succ _))
  exact lt_trans hp (closed_succ (closed_succ (closed_succ hm)))

lemma node_low {k l : Ord} {n : ℕ} {j : Z → Z} (h : part k l n j) :
    low (height l) (node k n j) := by
  have ha : step k n < l := (below k n).trans h.1
  have hl := base_lt l
  apply pair_low
  · rw [low, Ordinal.rank_toZFSet]
    exact (start_lt k n).trans (ha.trans hl)
  apply pair_low
  · rw [low, Ordinal.rank_toZFSet]
    exact small_nat l n
  suffices (graph (step k n) j).rank ≤ succ (succ (step l n)) from
    this.trans_lt (closed_succ (closed_succ (below l n)))
  apply ZFSet.rank_le_iff.mpr
  intro y hy
  obtain ⟨⟨x,hx⟩,rfl⟩ := ZFSet.mem_range.mp hy
  have hx' := ZFSet.mem_vonNeumann.mp hx
  exact pair_bound (hx'.trans (ha.trans (start_lt l n))) (h.2.2.1 x hx')

/-! ## Restricting and changing representatives -/

lemma shrink {k l : Ord} {j : Z → Z} {m n : ℕ} (hn : n ≤ m)
    (h : part k l m j) : part k l n j := by
  obtain ⟨ha,hb,himage,hV,hel⟩ := h
  refine ⟨ha,hb,?_,fun i hi => hV i (hi.trans_le hn),?_⟩
  · intro x hx
    rcases hn.eq_or_lt with he|hlt
    · exact he.symm ▸ himage x (he ▸ hx)
    let v : Fin 2 → Z := fun i => if i = 0 then x else V_ (step k n)
    have hv : ∀ i, low (step k m) (v i) := by
      intro i
      dsimp only [v]
      split
      · exact lt_trans hx (increasing k hlt)
      · simpa only [low, ZFSet.rank_vonNeumann] using increasing k hlt
    have hm : j x ∈ j (V_ (step k n)) :=
      (hel 2 (.mem 0 1) v hv).mp (ZFSet.mem_vonNeumann.mpr hx)
    rw [hV n hlt] at hm
    exact ZFSet.mem_vonNeumann.mp hm
  · intro r p v hv
    exact hel r p v (fun i => lt_of_lt_of_le (hv i) ((increasing k).monotone hn))

lemma subst_part {k l : Ord} {n : ℕ} {f g : Z → Z} (hp : part k l n f)
    (he : same k n f g) : part k l n g := by
  obtain ⟨ha,⟨hc,hfix⟩,hr,hV,hp⟩ := hp
  have ho (i : Ord) (hi : i ≤ k) : f i.toZFSet = g i.toZFSet := by
    apply he
    rw [low, Ordinal.rank_toZFSet]
    exact hi.trans_lt (start_lt k n)
  refine ⟨ha,⟨(ho k le_rfl).symm.trans hc, fun i hi => (ho i hi.le).symm.trans (hfix i hi)⟩,
    fun x hx => ?_, fun i hi => ?_, ?_⟩
  · rw [← he x hx]
    exact hr x hx
  · have ht : low (step k n) (V_ (step k i)) := by
      rw [low, ZFSet.rank_vonNeumann]
      exact increasing k hi
    rw [← he _ ht, hV i hi]
  · intro r p v hv
    have e : f ∘ v = g ∘ v := funext fun i => he _ (hv i)
    rw [← e]
    exact hp r p v hv

/-! ## An external branch gives a single coherent map -/

lemma glue {k l : Ord} (m : ℕ → ℕ) (f : ℕ → Z → Z)
    (hm : ∀ i, m (i+1) = m i + 1)
    (hp : ∀ i, part k l (m i) (f i))
    (he : ∀ i, same k (m i) (f i) (f (i+1))) :
    ∃ j, witness k l j := by
  have inc : StrictMono m := strictMono_nat_of_lt_succ fun i => by rw [hm]; omega
  have run (x : Z) (i j : ℕ) (hij : i ≤ j) (hx : low (step k (m i)) x) :
      f i x = f j x := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      exact ih.trans (he j x (lt_of_lt_of_le hx ((increasing k).monotone (inc.monotone hj))))
  have limit (x : Z) : ∃ y, ∀ i, low (step k (m i)) x → f i x = y := by
    by_cases h : ∃ i, low (step k (m i)) x
    · obtain ⟨i,hi⟩ := h
      refine ⟨f i x, fun j hj => ?_⟩
      rcases le_total i j with ij|ji
      · exact (run x i j ij hi).symm
      · exact run x j i ji hj
    · exact ⟨x,fun i hi => False.elim (h ⟨i,hi⟩)⟩
  choose j hj using limit
  refine ⟨j, fun n => shrink (inc.le_apply (x := n)) ?_⟩
  exact subst_part (hp n) (fun x hx => hj x n hx)

lemma branch_witness {l : Ord} (s : ℕ → Z) (hs : ∀ i, edge l (s (i+1)) (s i)) :
    ∃ k j, witness k l j := by
  choose a m f g hf hg hfg hu hv using hs
  have hd (i : ℕ) := key ((hu i).symm.trans (hv (i+1)))
  have he (i : ℕ) : a i = a 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hd i).1.symm.trans ih
  refine ⟨a 0, glue m f (fun i => (hd i).2.1.symm)
    (fun i => (he i) ▸ hf i) ?_⟩
  intro i x hx
  have hx' : low (step (a i) (m i)) x := by rwa [he i]
  exact (hfg i x hx').trans ((hd i).2.2 x (lt_trans hx' (increasing _ (Nat.lt_succ_self _))))

/-! ## Elementarity and cofinality of the union -/

lemma tuple_bound {k : Ord} {r : ℕ} (v : Fin r → Z) (hv : ∀ i, low (height k) (v i)) :
    ∃ n, ∀ i, low (step k n) (v i) := by
  induction r with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ r ih =>
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp (hv 0)
    obtain ⟨m, hm⟩ := ih (fun i => v i.succ) (fun i => hv i.succ)
    refine ⟨max m n, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact hn.trans_le ((increasing k).monotone (le_max_right _ _))
    | succ i => exact lt_of_lt_of_le (hm i) ((increasing k).monotone (le_max_left _ _))

lemma whole {k l : Ord} {j : Z → Z} (h : witness k l j) :
    elementary (height k) (height l) j ∧ cofinal (height k) (height l) j := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp hx
    exact lt_trans ((h n).2.2.1 x hn) (below l n)
  · intro r p v hv
    obtain ⟨n,hn⟩ := tuple_bound v hv
    exact (h n).2.2.2.2 r p v hn
  · intro y hy
    obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp hy
    refine ⟨V_ (step k n), ?_, ?_⟩
    · rw [low, ZFSet.rank_vonNeumann]
      exact below k n
    · rw [(h (n+1)).2.2.2.1 n (Nat.lt_succ_self _)]
      exact ZFSet.mem_vonNeumann.mpr hn

/-! ## A single first-order sentence for decreasing labels -/

def ranked (M : Set Z) (k : Ord) :=
  ∃ R ∈ M,
    (∀ x ∈ M, low (height k) x → ∃ a ∈ M, ZFSet.pair x a ∈ R) ∧
    (∀ x ∈ M, ∀ y ∈ M, edge k x y →
      ∀ a ∈ M, ∀ b ∈ M, ZFSet.pair x a ∈ R → ZFSet.pair y b ∈ R → a ∈ b)

def rankingTest : Test :=
  .some 0 (.both
    (.all 1 (.imp (.cut 1) (.some 2 (.entry 0 1 2))))
    (.all 1 (.all 2 (.imp (.link 1 2)
      (.all 3 (.all 4 (.imp (.entry 0 1 3) (.imp (.entry 0 2 4) (.mem 3 4)))))))))

lemma ranking_truth (M : Set Z) (k : Ord) (v : ℕ → Z) :
    holds M k rankingTest v ↔ ranked M k := by
  simp [rankingTest, holds, ranked, Function.update]

lemma no_descent {M : Set Z} {l : Ord} (hr : ranked M l)
    (s : ℕ → Z) (hm : ∀ n, s n ∈ M) (hb : ∀ n, low (height l) (s n))
    (he : ∀ n, edge l (s (n+1)) (s n)) : False := by
  obtain ⟨R,_,exist,dec⟩ := hr
  choose a ha hentry using fun n => exist (s n) (hm n) (hb n)
  have down (n : ℕ) : (a (n+1)).rank < (a n).rank :=
    ZFSet.rank_lt_of_mem (dec _ (hm (n+1)) _ (hm n) (he n)
      _ (ha (n+1)) _ (ha n) (hentry (n+1)) (hentry n))
  obtain ⟨_,⟨n,rfl⟩,least⟩ :=
    wellFounded_lt.has_min (Set.range fun i => (a i).rank) ⟨_,⟨0,rfl⟩⟩
  exact least _ ⟨n+1,rfl⟩ (down n)

/-! ## Coding a well-founded ranking as a set -/

lemma rank_small (l : Ord) (none : ¬∃ k j, witness k l j) : ranked univ l := by
  let A := ↥(V_ (height l))
  let S := Shrink.{0} A
  let e : S ≃ A := (equivShrink.{0} A).symm
  let x : S → Z := fun a => (e a).val
  let r : S → S → Prop := fun u v => edge l (x u) (x v)
  have wf : WellFounded r := by
    apply wellFounded_iff_isEmpty_descending_chain.mpr
    exact ⟨fun s => none (branch_witness (x ∘ s.val) s.property)⟩
  let : IsWellFounded S r := ⟨wf⟩
  let keyOf : S → Z := fun u => (IsWellFounded.rank r u).toZFSet
  let R := ZFSet.range fun u => ZFSet.pair (x u) (keyOf u)
  refine ⟨R,mem_univ _,?_,?_⟩
  · intro y _ hy
    let i : S := e.symm ⟨y,ZFSet.mem_vonNeumann.mpr hy⟩
    have hx : x i = y := by simp [x,i]
    refine ⟨keyOf i,mem_univ _,ZFSet.mem_range.mpr ⟨i,?_⟩⟩
    exact congrArg (fun z => ZFSet.pair z (keyOf i)) hx
  · intro u _ v _ huv a _ b _ ha hb
    obtain ⟨s,hs⟩ := ZFSet.mem_range.mp ha
    obtain ⟨t,ht⟩ := ZFSet.mem_range.mp hb
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp hs
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp ht
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
      (IsWellFounded.rank_lt_of_rel (show r s t from huv))

/-! ## Transfer at the least target -/

theorem pull_down {k l : Ord} {j : Z → Z} (h : witness k l j) (ext : extendsTo k l j) :
    ∃ δ f, witness δ k f := by
  obtain ⟨J,M,_,inside,_,_,element⟩ := ext
  by_contra missing
  have hr := rank_small k missing
  let v : ℕ → Z := fun _ => ∅
  have moved : ranked M l :=
    (ranking_truth M l _).mp ((element rankingTest v).mp ((ranking_truth univ k v).mpr hr))
  let s : ℕ → Z := fun n => node k n j
  have hb : ∀ n, low (height l) (s n) := fun n => node_low (h n)
  apply no_descent moved s (fun n => inside _ (hb n)) hb
  exact fun n => ⟨k,n,j,j,h n,h (n+1),fun _ _ => rfl,rfl,rfl⟩

theorem least_target (hex : ∃ k l j, witness k l j) :
    ∃ k l j, counterexample k l j := by
  let S := {l | ∃ k j, witness k l j}
  have ne : S.Nonempty := by
    obtain ⟨k,l,j,h⟩ := hex
    exact ⟨l,k,j,h⟩
  obtain ⟨l,⟨k,j,h⟩,hm⟩ := wellFounded_lt.has_min S ne
  obtain ⟨hel,hco⟩ := whole h
  have hkl := (h 0).1
  exact ⟨k,l,j,hel,hco,(h 0).2.1,base_lt k,hkl,base_lt l,fixed_height l,count_limit l,
    fun he => hm k (pull_down h he) ((base_lt k).trans hkl)⟩

end

end OMA.S_mo_484007

theorem OMA.solution : type_of% @OMA.S_mo_484007.main := by
  exact OMA.S_mo_484007.least_target
