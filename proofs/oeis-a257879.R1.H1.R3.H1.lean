import OMAReductions.R_oeis_a257879_R1_H1_R3

-- Credit: @a458312
-- Rules and proof of basic invariants from the original reduction by @perturbedmuffin.
-- See @JJYYY-JJY for the qualitative coverage of negative labels in A257876.
-- Matching argument adapted from the A257879 note by @Cameron-Lyons.
-- Earlier effective estimates in the notes by @sunidhiashtekar and @PythonProgrammer77.

/-!
Assume a positive proportion of the negative magnitudes through H is missing.
The subgroup they generate has small index. The endpoint arguments 'saturation'
and 'bridge' use many paths avoiding the sources of short descents, rather than
a single path with both endpoints far from all those sources. The resulting
time bound is linear in H. This allows almostMatching to force a linear excess
of descents for every prefix omitting a prescribed site.
-/

namespace KWalk
open OMA.S_oeis_a257879 OMA.R_oeis_a257879_R1

-- The next indexing and bound lemmas are adapted from @Qwert-ly.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ddeb059479a9d851a93e61fac0026524ba06192a/reductions/oeis-a257879.R1.H1.R1.lean#L25-L169 (via LTS Wiki)
noncomputable def xTerm (a1 : ℕ) (d1 : ℤ) (i : ℕ) : ℕ :=
  (state a1 d1 i).1.getD 0 0

variable (a : ℕ) (d : ℤ)

lemma xTerm_eq_aSeq (i : ℕ) : aSeq a d (i + 1) = xTerm a d i := by
  have hl := (inv a d i).2.2.1
  change (state a d (i + 1)).1.reverse.getD i 0 = (state a d i).1.getD 0 0
  rw [fst_getD_le a d i (i + 1) i (by omega) (by omega),
    List.getD_eq_getElem _ _ (by rw [List.length_reverse, hl]; omega),
    List.getElem_reverse, List.getD_eq_getElem _ _ (by omega)]
  apply getElem_congr_idx
  omega

lemma xTerm_inj : Function.Injective (xTerm a d) := by
  intro i j h
  rw [← xTerm_eq_aSeq, ← xTerm_eq_aSeq] at h
  exact Nat.succ.inj (a_inj a d (show 1 ≤ i + 1 by omega) (show 1 ≤ j + 1 by omega) h)

lemma step_lists (A : List ℕ) (D : List ℤ) :
    let z := (step (A, D)).1.getD 0 0
    step (A, D) = (z :: A, ((z : ℤ) - A.getD 0 0) :: D) := by
  unfold step
  simp only
  split
  · rfl
  · simp [List.getD]

lemma state_mem_iff (t v : ℕ) (e : ℤ) :
    (v ∈ (state a d t).1 ↔ ∃ j ≤ t, xTerm a d j = v) ∧
    (e ∈ (state a d t).2 ↔ e = d ∨ ∃ j < t,
      (xTerm a d (j + 1) : ℤ) - xTerm a d j = e) := by
  induction t with
  | zero => simp [state, xTerm, List.getD, eq_comm]
  | succ t ih =>
    have hs : state a d (t + 1) =
        (xTerm a d (t + 1) :: (state a d t).1,
          ((xTerm a d (t + 1) : ℤ) - xTerm a d t) :: (state a d t).2) :=
      step_lists (state a d t).1 (state a d t).2
    rw [hs]
    simp only [List.mem_cons, ih.1, ih.2]
    constructor
    · constructor
      · rintro (h | ⟨j, hj, h⟩)
        · exact ⟨t + 1, le_rfl, h.symm⟩
        · exact ⟨j, by omega, h⟩
      · rintro ⟨j, hj, h⟩
        by_cases he : j = t + 1
        · subst j; exact Or.inl h.symm
        · exact Or.inr ⟨j, by omega, h⟩
    · constructor
      · rintro (h | h | ⟨j, hj, h⟩)
        · exact Or.inr ⟨t, by omega, h.symm⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, by omega, h⟩
      · rintro (h | ⟨j, hj, h⟩)
        · exact Or.inr (Or.inl h)
        by_cases he : j = t
        · subst j; exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨j, by omega, h⟩)

-- On an ascent both searches block every smaller positive target other than the source.
lemma step_props (A : List ℕ) (D : List ℤ)
    (hneStep : (step (A, D)).1.getD 0 0 ≠ A.getD 0 0) :
    let y := A.getD 0 0
    let z := (step (A, D)).1.getD 0 0
    (z < y ∧ 1 ≤ z ∧ (z : ℤ) - y ∉ D) ∨
    (y < z ∧ ∀ v : ℕ, 1 ≤ v → v < z → v ≠ y → v ∈ A ∨ (v : ℤ) - y ∈ D) := by
  unfold step
  simp only
  set y := A.getD 0 0
  set g := Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - y) ∉ D ∧ v ∉ A) (y - 1) with hg
  by_cases h : g ≠ 0
  · rw [if_pos h]
    have hp := Nat.findGreatest_of_ne_zero hg.symm h
    have hl : g ≤ y - 1 := Nat.findGreatest_le (y - 1)
    exact Or.inl ⟨show g < y by omega, hp.1, hp.2.1⟩
  rw [if_neg h]
  let S := {u : ℕ | 0 < u ∧ (u : ℤ) ∉ D ∧ y + u ∉ A}
  have hzy : y + sInf S ≠ y := by
    change (if g ≠ 0 then (g :: A, ((g : ℤ) - y) :: D)
      else ((y + sInf S) :: A, ((sInf S : ℕ) : ℤ) :: D)).1.getD 0 0 ≠ y at hneStep
    rw [if_neg h] at hneStep
    exact hneStep
  refine Or.inr ⟨show y < y + sInf S by omega, ?_⟩
  intro v hv hvz hne
  change v < y + sInf S at hvz
  by_contra! hf
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hz : g = 0 := by omega
    rw [hg] at hz
    exact Nat.findGreatest_eq_zero_iff.mp hz hv (by omega) ⟨hv, hf.2, hf.1⟩
  · have hm : v - y ∈ S := by
      refine ⟨by omega, ?_, ?_⟩
      · rw [Nat.cast_sub hgt.le]; exact hf.2
      · rw [Nat.add_sub_of_le hgt.le]; exact hf.1
    have := Nat.sInf_le hm
    omega

lemma blocked (i v : ℕ) (hu : ¬ xTerm a d (i + 1) < xTerm a d i)
    (hv : 1 ≤ v) (hz : v < xTerm a d (i + 1)) :
    v ∈ (state a d i).1 ∨ (v : ℤ) - xTerm a d i ∈ (state a d i).2 := by
  by_cases he : v = xTerm a d i
  · exact Or.inl ((state_mem_iff a d i v d).1.mpr ⟨i, le_rfl, he.symm⟩)
  have hne : xTerm a d (i + 1) ≠ xTerm a d i :=
    fun h => (show i + 1 ≠ i by omega) (xTerm_inj a d h)
  rcases step_props (state a d i).1 (state a d i).2 hne with hd | hs
  · exact (hu hd.1).elim
  · exact hs.2 v hv hz he

lemma linear_bound (i : ℕ) : xTerm a d i ≤ max a (2 * i + 1) := by
  induction i with
  | zero => exact le_max_left a _
  | succ i ih =>
    by_cases hd : xTerm a d (i + 1) < xTerm a d i
    · omega
    let A := (state a d i).1.toFinset
    let D := (state a d i).2.toFinset
    let f := fun e : ℤ => (e + xTerm a d i).toNat
    have sub : Finset.range (xTerm a d (i + 1)) ⊆ insert 0 (A ∪ D.image f) := by
      intro v hv
      by_cases h : v = 0
      · exact Finset.mem_insert.mpr (Or.inl h)
      refine Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr ?_))
      rcases blocked a d i v hd (by omega) (Finset.mem_range.mp hv) with ha | he
      · exact Or.inl (List.mem_toFinset.mpr ha)
      · exact Or.inr (Finset.mem_image.mpr
          ⟨(v : ℤ) - xTerm a d i, List.mem_toFinset.mpr he, by simp [f]⟩)
    have hc := Finset.card_le_card sub
    rw [Finset.card_range] at hc
    have hA : A.card = i + 1 :=
      (List.toFinset_card_of_nodup (inv a d i).1).trans (inv a d i).2.2.1
    have hD : D.card = i + 1 :=
      (List.toFinset_card_of_nodup (inv a d i).2.1).trans (inv a d i).2.2.2.1
    have hi : (D.image f).card ≤ D.card := Finset.card_image_le
    have hu := Finset.card_union_le A (D.image f)
    have hz := Finset.card_insert_le 0 (A ∪ D.image f)
    omega

end KWalk

namespace KWalk
open OMA.S_oeis_a257879 OMA.R_oeis_a257879_R1 Finset Filter
noncomputable section
open scoped Classical

section
def delta (x : ℕ → ℕ) (i : ℕ) : ℤ := (x (i+1) : ℤ) - x i

structure Rule (x : ℕ → ℕ) (d : ℤ) : Prop where
  inj : Function.Injective x
  dif : Function.Injective (delta x)
  seed : ∀ i, delta x i ≠ d
  bound : ∀ i, x i ≤ max (x 0) (2 * i + 1)
  block : ∀ i v : ℕ, 1 ≤ v →
    ((x i < x (i+1) ∧ v < x (i+1)) ∨ (x (i+1) < v ∧ v < x i)) →
    (∃ j ≤ i, x j = v) ∨ (v : ℤ) - x i = d ∨ ∃ j < i, delta x j = (v : ℤ) - x i

lemma lowerBlocked (A : List ℕ) (D : List ℤ) (v : ℕ)
    (hv : 1 ≤ v) (hz : (step (A, D)).1.getD 0 0 < v) (hu : v < A.getD 0 0) :
    v ∈ A ∨ (v : ℤ) - A.getD 0 0 ∈ D := by
  by_contra! h
  let y := A.getD 0 0
  let P := fun u : ℕ => 1 ≤ u ∧ (u : ℤ) - y ∉ D ∧ u ∉ A
  have hp : P v := ⟨hv, h.2, h.1⟩
  have hy : v < y := hu
  have hl : v ≤ Nat.findGreatest P (y-1) := Nat.le_findGreatest (by omega) hp
  have hn : Nat.findGreatest P (y-1) ≠ 0 := by omega
  unfold step at hz
  simp only at hz
  rw [if_pos hn] at hz
  exact (not_lt.mpr hl) hz

lemma freshDelta (a : ℕ) (d : ℤ) (i : ℕ) :
    delta (xTerm a d) i ∉ (state a d i).2 := by
  have hs : state a d (i + 1) =
      (xTerm a d (i + 1) :: (state a d i).1,
        delta (xTerm a d) i :: (state a d i).2) :=
    step_lists (state a d i).1 (state a d i).2
  have hd := (inv a d (i + 1)).2.1
  rw [hs] at hd
  exact (List.nodup_cons.mp hd).1

lemma rule (a : ℕ) (d : ℤ) : Rule (xTerm a d) d := by
  have hf (i : ℕ) := mt (state_mem_iff a d i 0 (delta (xTerm a d) i)).2.mpr
    (freshDelta a d i)
  refine ⟨xTerm_inj a d, ?_, fun i e => hf i (.inl e), linear_bound a d, ?_⟩
  · intro i j h
    rcases lt_trichotomy i j with hl|he|hg
    · exact (hf j (.inr ⟨i, hl, h⟩)).elim
    · exact he
    · exact (hf i (.inr ⟨j, hg, h.symm⟩)).elim
  · intro i v hv hm
    let e := (v : ℤ) - xTerm a d i
    apply Or.imp (state_mem_iff a d i v e).1.mp (state_mem_iff a d i v e).2.mp
    rcases hm with ⟨hu, hz⟩|⟨hz, hu⟩
    · exact blocked a d i v (by omega) hv hz
    · exact lowerBlocked (state a d i).1 (state a d i).2 v hv hz hu
end

section
variable {x : ℕ → ℕ} {d : ℤ}

def rises (x : ℕ → ℕ) (n : ℕ) := (range n).filter (fun i => x i < x (i+1))
def falls (x : ℕ → ℕ) (n : ℕ) := (range n).filter (fun i => x (i+1) < x i)
def upLen (x : ℕ → ℕ) (i : ℕ) : ℕ := x (i+1) - x i
def dnLen (x : ℕ → ℕ) (i : ℕ) : ℕ := x i - x (i+1)

lemma mem_rises {i n : ℕ} : i ∈ rises x n ↔ i < n ∧ x i < x (i+1) := by
  simp [rises]
lemma mem_falls {i n : ℕ} : i ∈ falls x n ↔ i < n ∧ x (i+1) < x i := by
  simp [falls]

lemma counts (w : Rule x d) (n : ℕ) : (rises x n).card + (falls x n).card = n := by
  have he : falls x n = (range n).filter (fun i => ¬ x i < x (i+1)) := by
    ext i
    have hn : x i ≠ x (i+1) := w.inj.ne (by omega)
    rw [mem_falls, mem_filter, mem_range]
    omega
  unfold rises
  rw [he, card_filter_add_card_filter_not, card_range]

lemma injUp (w : Rule x d) (n : ℕ) : Set.InjOn (upLen x) (rises x n) := by
  intro i hi j hj he
  have := (mem_rises.mp hi).2
  have := (mem_rises.mp hj).2
  apply w.dif
  unfold upLen at he
  unfold delta
  omega

lemma injDn (w : Rule x d) (n : ℕ) : Set.InjOn (dnLen x) (falls x n) := by
  intro i hi j hj he
  have := (mem_falls.mp hi).2
  have := (mem_falls.mp hj).2
  apply w.dif
  unfold dnLen at he
  unfold delta
  omega

lemma distances (x : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ falls x n, dnLen x i) + x n = x 0 + ∑ i ∈ rises x n, upLen x i := by
  unfold falls rises
  rw [sum_filter, sum_filter]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    unfold upLen dnLen at *
    split_ifs <;> omega

lemma minSum (s : Finset ℕ) (hp : ∀ i ∈ s, 0 < i) :
    s.card * (s.card+1) ≤ 2 * ∑ i ∈ s, i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · let m := s.max' hn
      have hm : m ∈ s := s.max'_mem hn
      have hc : s.card ≤ m := by
        have hsub : s ⊆ Icc 1 m := fun i hi => mem_Icc.mpr ⟨hp i hi, s.le_max' i hi⟩
        simpa using card_le_card hsub
      have hh := ih (s.erase m) (erase_ssubset hm) (fun i hi => hp i (mem_of_mem_erase hi))
      have hs := sum_erase_add _ (fun i : ℕ => i) hm
      have h := card_erase_add_one hm
      nlinarith
    · simp [not_nonempty_iff_eq_empty.mp hn]

lemma minDown (w : Rule x d) (n : ℕ) :
    (falls x n).card * ((falls x n).card + 1) ≤
      2 * ∑ i ∈ falls x n, dnLen x i := by
  have h := minSum ((falls x n).image (dnLen x)) (by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    exact Nat.sub_pos_of_lt (mem_falls.mp hi).2)
  rw [card_image_of_injOn (injDn w n), sum_image (injDn w n)] at h
  exact h
end

section
variable {x : ℕ → ℕ} {d : ℤ}

def used (x : ℕ → ℕ) (d : ℤ) (n : ℕ) (e : ℤ) : Prop :=
  e = d ∨ ∃ i < n, delta x i = e

lemma usedMono {m n : ℕ} {e : ℤ} (hmn : m ≤ n) (h : used x d m e) : used x d n e := by
  rcases h with he|⟨j, hj, he⟩
  · exact Or.inl he
  · exact Or.inr ⟨j, by omega, he⟩
end

section
variable {x : ℕ → ℕ} {d : ℤ}

def sources (x : ℕ → ℕ) (n b : ℕ) :=
  (range n).filter (fun j => delta x j = -(b : ℤ))

lemma oneSource (w : Rule x d) (n b : ℕ) : (sources x n b).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro i hi j hj
  exact w.dif ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

lemma priorOfNoShort (w : Rule x d) {n h : ℕ}
    (hh : 1 ≤ h) (ha : ¬used x d n (-(h : ℤ))) {i : ℕ} (hs : ∀ k : ℕ, 0 < k → k < h → delta x i ≠ -(k : ℤ)) (hin : i < n)
    (hx : h < x i) : ∃ j < i, x j + h = x i := by
  have hn : x i ≠ x (i+1) := w.inj.ne (by omega)
  let v := x i - h
  have hv : 1 ≤ v := by unfold v; omega
  have he : (v : ℤ) - x i = -(h : ℤ) := by unfold v; omega
  have hvx : v < x i := by unfold v; omega
  have hb : (x i < x (i+1) ∧ v < x (i+1)) ∨ (x (i+1) < v ∧ v < x i) := by
    by_contra! hbad
    have hfall : x (i+1) < x i := by omega
    let k := x i - x (i+1)
    have hk : 0 < k := by unfold k; omega
    have hkh : k ≤ h := by unfold k v at *; omega
    have ed : delta x i = -(k : ℤ) := by unfold delta k; omega
    rcases hkh.eq_or_lt with heq|hlt
    · exact ha (.inr ⟨i, hin, by rw [heq] at ed; exact ed⟩)
    exact hs k hk hlt ed
  rcases w.block i v hv hb with ⟨j, hj, ej⟩|hd|⟨j, hj, ej⟩
  · have hjne : j ≠ i := by intro hji; subst j; omega
    exact ⟨j, by omega, by unfold v at ej; omega⟩
  · exact (ha (.inl (he.symm.trans hd))).elim
  · exact (ha (.inr ⟨j, by omega, ej.trans he⟩)).elim

def marked (x : ℕ → ℕ) (n : ℕ) (E : Finset ℕ) := (range n).filter (fun i => x i ∈ E)

lemma cardMarked (w : Rule x d) (n : ℕ) (E : Finset ℕ) : (marked x n E).card ≤ E.card := by
  have h : (marked x n E).image x ⊆ E := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hi).2
  simpa [card_image_of_injective _ w.inj] using card_le_card h

lemma excessSum (w : Rule x d) {n K : ℕ} (T : Finset ℕ)
    (ht : T ⊆ rises x n) (hu : ∀ i ∈ T, upLen x i < K) :
    2 * ∑ i ∈ T, upLen x i ≤ K*K := by
  have hsub : T.image (upLen x) ⊆ range K := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (hu i hi)
  have he := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i) hsub
    (by intro i _ _; omega)
  rw [sum_image ((injUp w n).mono (by intro i hi; exact ht hi))] at he
  rw [mul_comm]
  exact (Nat.mul_le_mul_right 2 he).trans (by
    rw [sum_range_id_mul_two]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))

lemma countBudget {n p q a K E : ℕ} (hc : p+q=n) (hp : p ≤ K+E)
    (hq : q*(q+1) ≤ 2*a + K*K + 2*E*(2*n+1+a)) :
    n ≤ 2*K + 6*E + 2*a + 2 := by
  by_contra! h
  have hn : (2*K + 6*E + 2*a + 3)*n ≤ n*n := Nat.mul_le_mul_right _ h
  have hl : q + K + E ≥ n := by omega
  have hg : (n - (K+E))^2 ≤ q^2 := Nat.pow_le_pow_left (by omega) _
  have hw : (n - (K+E) + (K+E))^2 = n^2 := by rw [Nat.sub_add_cancel (by omega)]
  have he := Nat.mul_le_mul_right (2*a+2) (show E+1 ≤ n by omega)
  have hi := Nat.mul_le_mul_right (K+E) (Nat.sub_le n (K+E))
  nlinarith [congrArg (fun v => v*(K+E)) (Nat.sub_add_cancel (show K+E ≤ n by omega))]

lemma compactBound (w : Rule x d) {n K : ℕ} (E : Finset ℕ)
    (bound : ∀ i < n, x i ∉ E → upLen x i < K) :
    n ≤ 2*K + 6*E.card + 2*x 0 + 2 := by
  let R := rises x n
  let T := R.filter (fun i => x i ∉ E)
  let S := R.filter (fun i => x i ∈ E)
  have hs : S ⊆ marked x n E := by
    intro i hi
    have hh := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp hh.1).1, hh.2⟩
  have hcs := (card_le_card hs).trans (cardMarked w n E)
  have ht : T ⊆ rises x n := filter_subset _ _
  have hu : ∀ i ∈ T, upLen x i < K := by
    intro i hi
    obtain ⟨hr, hm⟩ := mem_filter.mp hi
    exact bound i (mem_rises.mp hr).1 hm
  have ts : S.card + T.card = (rises x n).card :=
    card_filter_add_card_filter_not (s := R) (fun i => x i ∈ E)
  have hct : T.card ≤ K := by
    have sub : T.image (upLen x) ⊆ range K := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      exact mem_range.mpr (hu i hi)
    have hc := card_le_card sub
    rw [card_range, card_image_of_injOn ((injUp w n).mono (by intro i hi; exact ht hi))] at hc
    exact hc
  refine countBudget (counts w n) (by omega) ?_
  have hsum : (∑ i ∈ S, upLen x i) + (∑ i ∈ T, upLen x i) =
      ∑ i ∈ rises x n, upLen x i := sum_filter_add_sum_filter_not R _ _
  have huS : ∑ i ∈ S, upLen x i ≤ E.card*(2*n+1+x 0) := by
    refine le_trans (sum_le_sum (g := fun _ => 2*n+1+x 0) ?_) ?_
    · intro i hi
      have := (mem_rises.mp (mem_filter.mp hi).1).1
      have := w.bound (i+1)
      unfold upLen
      omega
    · simpa using Nat.mul_le_mul_right (2*n+1+x 0) hcs
  have hd := minDown w n
  have he := distances x n
  have huT := excessSum w T ht hu
  nlinarith

lemma modRepresent {g b r : ℕ} (hg : 0 < g) (hr : Nat.gcd g b ∣ r) :
    ∃ k < g, k*b ≡ r [MOD g] := by
  let f := Nat.gcd g b
  let s := g/f
  have hf : 0 < f := Nat.gcd_pos_of_pos_left b hg
  have hfg : f ∣ g := Nat.gcd_dvd_left g b
  have hfb : f ∣ b := Nat.gcd_dvd_right g b
  have hs : s*f = g := Nat.div_mul_cancel hfg
  have sub (v : ℕ) (hv : f ∣ v) : v % g ∈ (range s).image (fun t => t*f) := by
    have hv' : f ∣ v % g := (Nat.mod_modEq v g).dvd_iff hfg |>.mpr hv
    have he := Nat.div_mul_cancel hv'
    have hlt : v % g / f < s := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le f)
      rw [he, hs]
      exact Nat.mod_lt v hg
    exact mem_image.mpr ⟨_, mem_range.mpr hlt, he⟩
  let phi := fun k : ℕ => k*b % g
  have hinj : Set.InjOn phi (range s) := by
    intro i hi j hj he
    have heq : i ≡ j [MOD s] :=
      Nat.ModEq.cancel_right_div_gcd hg (show i*b ≡ j*b [MOD g] from he)
    exact (Nat.mod_eq_of_lt (mem_range.mp hi)).symm.trans
      (Eq.trans heq (Nat.mod_eq_of_lt (mem_range.mp hj)))
  have hsub : (range s).image phi ⊆ (range s).image (fun t => t*f) := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact sub _ (dvd_mul_of_dvd_right hfb i)
  have heq := eq_of_subset_of_card_le hsub (by
    rw [card_image_of_injOn hinj]
    exact card_image_le)
  have hm := sub r hr
  rw [← heq] at hm
  obtain ⟨k, hk, ek⟩ := mem_image.mp hm
  exact ⟨k, (mem_range.mp hk).trans_le (Nat.div_le_self _ _), ek⟩

/-- Sums of magnitudes of omitted negative differences, each at most h. -/
inductive Reach (x : ℕ → ℕ) (d : ℤ) (n h : ℕ) : ℕ → Prop
  | zero : Reach x d n h 0
  | step {l b : ℕ} : Reach x d n h l → 0 < b → b ≤ h → ¬used x d n (-(b : ℤ)) →
      Reach x d n h (l+b)

lemma Reach.restrictLength {n h l m : ℕ} (hl : Reach x d n h l) (hm : m ≤ n) : Reach x d m h l := by
  induction hl with
  | zero => exact .zero
  | step _ hb hbh ha ih => exact .step ih hb hbh (fun he => ha (usedMono hm he))

lemma Reach.repeatStep {n h b l : ℕ} (hl : Reach x d n h l) (hb : 0 < b) (hbh : b ≤ h)
    (ha : ¬used x d n (-(b : ℤ))) (k : ℕ) : Reach x d n h (l + k*b) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc]
    exact .step ih hb hbh ha

/-- The omitted lengths generate every multiple of g modulo h, with short witnesses. -/
def Spans (x : ℕ → ℕ) (d : ℤ) (n h g : ℕ) :=
  ∀ r : ℕ, g ∣ r → ∃ l ≤ 2*h*(h-g), l ≡ r [MOD h] ∧ Reach x d n h l

lemma selfSpans (x : ℕ → ℕ) (d : ℤ) (n h : ℕ) : Spans x d n h h :=
  fun _ hr => ⟨0, Nat.zero_le _, hr.zero_modEq_nat, .zero⟩

lemma double_le_of_dvd_ne {g f : ℕ} (hg : 0 < g) (hf : f ∣ g) (hne : f ≠ g) : 2*f ≤ g := by
  obtain ⟨u, hu⟩ := hf
  have hu' : 2 ≤ u := by
    by_contra! h
    interval_cases u <;> simp_all
  rw [hu, mul_comm 2 f]
  exact Nat.mul_le_mul_left f hu'

lemma spansGrow {m n h g b : ℕ} (hg : 0 < g) (hd : g ∣ h) (he : Spans x d n h g)
    (hm : m ≤ n) (hb : 0 < b) (hl : b < h) (hb' : ¬ g ∣ b) (ha : ¬used x d m (-(b : ℤ))) :
    Spans x d m h (Nat.gcd g b) := by
  intro r hr
  obtain ⟨k, hk, hkr⟩ := modRepresent hg hr
  have hgh := Nat.le_of_dvd (show 0 < h by omega) hd
  have hkb : k*b ≤ g*h := Nat.mul_le_mul hk.le hl.le
  let t := r + g*h - k*b
  have ht : g ∣ t := by
    apply Nat.ModEq.dvd'
    exact hkr.trans (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _))
  obtain ⟨l, hl', hmr, hreach⟩ := he t ht
  have hdiv := Nat.gcd_dvd_left g b
  have hsmall := double_le_of_dvd_ne hg hdiv (by
    intro eq
    exact hb' (eq ▸ Nat.gcd_dvd_right g b))
  have hs : 2*h*(h-g) + g*h ≤ 2*h*(h-Nat.gcd g b) := by
    nlinarith only [Nat.mul_le_mul_left h (show 2*(h-g)+g ≤ 2*(h-Nat.gcd g b) by omega)]
  refine ⟨l + k*b, by omega, ?_, (hreach.restrictLength hm).repeatStep hb hl.le ha k⟩
  have hr' := hmr.add_right (k*b)
  have htt : t+k*b = r+g*h := by unfold t; omega
  rw [htt] at hr'
  exact hr'.trans (Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _))

def stops (x : ℕ → ℕ) (n h : ℕ) :=
  (Ico 1 h).biUnion (fun b => (sources x n b).image x)

lemma mem_stops {i n h b : ℕ} (hi : i < n) (hb : 0 < b) (hbh : b < h)
    (he : delta x i = -(b : ℤ)) : x i ∈ stops x n h :=
  mem_biUnion.mpr ⟨b, mem_Ico.mpr ⟨hb, hbh⟩,
    mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, he⟩, rfl⟩⟩

lemma stopsCard (w : Rule x d) (n h : ℕ) : (stops x n h).card ≤ h := by
  refine le_trans card_biUnion_le ?_
  refine le_trans (sum_le_sum (g := fun _ => 1) (fun b _ =>
      card_image_le.trans (oneSource w n b))) ?_
  simp

lemma followMultiple (w : Rule x d) {n h : ℕ}
    (hh : 0 < h) (ha : ¬used x d n (-(h : ℤ)))
    (z k : ℕ) (hz : 0 < z) {j : ℕ} (hj : j < n) (he : x j = z+k*h)
    (hs : ∀ v ∈ stops x n h, z < v → v ≡ z [MOD h] → False) :
    ∃ i ≤ j, x i = z := by
  induction k generalizing j with
  | zero => exact ⟨j, le_rfl, by simpa using he⟩
  | succ k ih =>
    have hm : x j ≡ z [MOD h] := by
      rw [he]
      exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
    rw [Nat.succ_mul] at he
    have hn : ∀ b : ℕ, 0 < b → b < h → delta x j ≠ -(b : ℤ) := by
      intro b hb hlt ed
      exact hs _ (mem_stops hj hb hlt ed) (by omega) hm
    obtain ⟨r, hr, er⟩ := priorOfNoShort w hh ha hn hj (by omega)
    obtain ⟨i, hi, ei⟩ := ih (j:=r) (by omega) (by omega)
    exact ⟨i, by omega, ei⟩

def near (B : Finset ℕ) (W : ℕ) :=
  insert 0 (B.biUnion (fun z => Icc (z-W) (z+W)))

lemma far {B : Finset ℕ} {W u v : ℕ} (hu : u ∉ near B W)
    (hv : v ∈ B) (h1 : u ≤ v+W) (h2 : v ≤ u+W) : False :=
  hu (mem_insert.mpr (.inr (mem_biUnion.mpr ⟨v,hv,mem_Icc.mpr ⟨by omega,h1⟩⟩)))

def Catches (x : ℕ → ℕ) (n g W : ℕ) (E F : Finset ℕ) :=
  ∀ i j L : ℕ, j ≤ n → j ≤ i+1 → x j = x i + L → W ≤ L → g ∣ L → x i ∈ E ∨ x j ∈ F

lemma unusedGap (w : Rule x d) {n g W : ℕ} (hg : 0 < g) {E F : Finset ℕ}
    (cut : Catches x n g W E F) :
    ∃ k : ℕ, W ≤ k ∧ k ≤ W+E.card+F.card+1 ∧ ¬used x d n ((k*g : ℕ) : ℤ) := by
  let f := fun k : ℕ => ((k*g : ℕ) : ℤ)
  let A := marked x n E
  let C := (range n).filter (fun i => x (i+1) ∈ F)
  let T := insert d ((A ∪ C).image (delta x))
  have sub : C.image (fun i => x (i+1)) ⊆ F := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hi).2
  have hc := card_le_card sub
  rw [card_image_of_injective _ (fun i j he => Nat.succ.inj (w.inj he))] at hc
  have ha : A.card ≤ E.card := cardMarked w n E
  have ht : T.card ≤ E.card+F.card+1 := by
    refine le_trans (card_insert_le _ _) (Nat.add_le_add_right
      (le_trans card_image_le ((card_union_le _ _).trans ?_)) _)
    omega
  have hf : Function.Injective f := by
    intro k j he
    exact Nat.eq_of_mul_eq_mul_right hg (Int.ofNat_inj.mp he)
  have hn : ¬ (Icc W (W+E.card+F.card+1)).image f ⊆ T := by
    intro hs
    have := (card_le_card hs).trans ht
    rw [card_image_of_injective _ hf, Nat.card_Icc] at this
    omega
  obtain ⟨v,hv,hv'⟩ := not_subset.mp hn
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
  obtain ⟨hk0,hk1⟩ := mem_Icc.mp hk
  refine ⟨k,hk0,hk1,?_⟩
  rintro (he|⟨i,hi,he⟩)
  · exact hv' (mem_insert.mpr (.inl he))
  · apply hv'
    refine mem_insert.mpr (.inr (mem_image.mpr ⟨i,mem_union.mpr ?_,he⟩))
    unfold delta at he
    rcases cut i (i+1) (k*g) hi le_rfl (by omega)
        (hk0.trans (Nat.le_mul_of_pos_right _ hg)) (dvd_mul_left _ _) with h|h
    · exact .inl (mem_filter.mpr ⟨mem_range.mpr hi,h⟩)
    · exact .inr (mem_filter.mpr ⟨mem_range.mpr hi,h⟩)

lemma spanBound (w : Rule x d) {n g W : ℕ} (hg : 0 < g) (hw : 0 < W)
    {E F : Finset ℕ} (cut : Catches x n g W E F) :
    n ≤ 2*W*g + (2*g+6)*(E.card+F.card) + 2*g + 2*x 0 + 2 := by
  obtain ⟨k,hk,hl,ha⟩ := unusedGap w hg cut
  let L := k*g
  have hL : W ≤ L := hk.trans (Nat.le_mul_of_pos_right _ hg)
  let D := E ∪ F.image (fun z => z-L)
  have hd : D.card ≤ E.card + F.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have hu : ∀ i < n, x i ∉ D → upLen x i < L := by
    intro i hi hx
    by_contra! hbad
    have hn : delta x i ≠ (L : ℤ) := fun he => ha (.inr ⟨i,hi,he⟩)
    unfold upLen at hbad
    unfold delta at hn
    have hb : x i + L < x (i+1) := by omega
    rcases w.block i (x i+L) (by omega) (.inl ⟨by omega,hb⟩) with ⟨j,hj,he⟩|he|⟨j,hj,he⟩
    · apply hx
      rcases cut i j L (by omega) (by omega) he hL (dvd_mul_left _ _) with h|h
      · exact mem_union.mpr (.inl h)
      · exact mem_union.mpr (.inr (mem_image.mpr ⟨x j,h,by omega⟩))
    · exact ha (.inl (show (L : ℤ) = d by omega))
    · exact ha (.inr ⟨j,by omega,show delta x j = (L : ℤ) by omega⟩)
  have hc := compactBound w D hu
  have hkg : L ≤ (W+E.card+F.card+1)*g := Nat.mul_le_mul_right g hl
  nlinarith

lemma absentBefore (w : Rule x d) {b n j : ℕ} (hj : j ∈ sources x n b) :
    ¬used x d j (-(b : ℤ)) := by
  have he : delta x j = -(b : ℤ) := (mem_filter.mp hj).2
  rintro (hd|⟨l,hl,el⟩)
  · exact w.seed j (he.trans hd)
  · have := w.dif (he.trans el.symm)
    omega

end


/-! ## Translation losses in the cyclic group -/

section
variable {h : ℕ}

/-- Number of elements leaving a finite set on translating by c. -/
def leak (A : Finset (ZMod h)) (c : ZMod h) := (A.filter (fun a => a+c ∉ A)).card

lemma leakZero (A : Finset (ZMod h)) : leak A 0 = 0 := by simp [leak]

lemma leakNeg (A : Finset (ZMod h)) (s : ZMod h) : leak A (-s) = leak A s := by
  have he : (A.filter (fun a => a+s ∈ A)).card =
      (A.filter (fun a => a+ -s ∈ A)).card := by
    apply card_bij' (fun a _ => a+s) (fun b _ => b+ -s)
    · intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).2,by simpa using (mem_filter.mp ha).1⟩
    · intro b hb
      exact mem_filter.mpr ⟨(mem_filter.mp hb).2,by simpa using (mem_filter.mp hb).1⟩
    · intro _ _; simp
    · intro _ _; simp
  have h₁ := card_filter_add_card_filter_not (s:=A) (fun a => a+s ∈ A)
  have h₂ := card_filter_add_card_filter_not (s:=A) (fun a => a+ -s ∈ A)
  unfold leak
  omega

lemma leakAdd (A : Finset (ZMod h)) (s t : ZMod h) :
    leak A (s+t) ≤ leak A s + leak A t := by
  let B := A.filter (fun a => a+t ∉ A)
  have sub : A.filter (fun a => a+(s+t) ∉ A) ⊆
      A.filter (fun a => a+s ∉ A) ∪ B.image (fun a => a-s) := by
    intro a ha
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    refine mem_union.mpr ?_
    by_cases hc : a+s ∈ A
    · exact .inr (mem_image.mpr ⟨a+s, mem_filter.mpr ⟨hc,by rwa [add_assoc]⟩,by simp⟩)
    · exact .inl (mem_filter.mpr ⟨ha,hc⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

lemma leakBack (A : Finset (ZMod h)) (s t : ZMod h) :
    leak A s ≤ leak A (s+t) + leak A t := by
  simpa only [add_neg_cancel_right, leakNeg] using leakAdd A (s+t) (-t)

lemma leakGrowth {A C D : Finset (ZMod h)} {s : ZMod h} (hsub : A ⊆ C)
    (step : ∀ a ∈ A, a+s ∈ C ∨ a+s ∈ D) :
    leak A s ≤ C.card - A.card + D.card := by
  have hs : (A.filter (fun a => a+s ∉ A)).image (fun a => a+s) ⊆ (C \ A) ∪ D := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    exact mem_union.mpr ((step a ha).imp_left fun hc => mem_sdiff.mpr ⟨hc,hb⟩)
  have := (card_le_card hs).trans (card_union_le _ _)
  rw [card_image_of_injective _ (fun _ _ => add_right_cancel), card_sdiff_of_subset hsub] at this
  exact this

lemma modBound [NeZero h] (A : Finset (ZMod h)) : A.card ≤ h := by
  simpa only [ZMod.card] using card_le_univ A

lemma injectWindow (h : ℕ) {U : Finset ℕ}
    (hu : U ⊆ Icc 1 h) : Set.InjOn (fun a : ℕ => (a : ZMod h)) U := by
  intro i hi j hj he
  obtain ⟨hi,hi'⟩ := mem_Icc.mp (hu hi)
  obtain ⟨hj,hj'⟩ := mem_Icc.mp (hu hj)
  have hm := (ZMod.natCast_eq_natCast_iff i j h).mp he
  have hc : i-1 ≡ j-1 [MOD h] := by
    apply Nat.ModEq.add_left_cancel' 1
    rwa [show 1+(i-1)=i by omega, show 1+(j-1)=j by omega]
  unfold Nat.ModEq at hc
  rw [Nat.mod_eq_of_lt (by omega : i-1 < h), Nat.mod_eq_of_lt (by omega : j-1 < h)] at hc
  omega
end

section
/-- A dense set of omitted magnitudes in [1,h], all multiples of g. Other
omitted magnitudes may also be used to generate the multiples of g. -/
structure Many (x : ℕ → ℕ) (d : ℤ) (n h g : ℕ) (U : Finset ℕ) : Prop where
  pos : 0 < h
  hd : g ∣ h
  top : h ∈ U
  window : U ⊆ Icc 1 h
  divides : ∀ b ∈ U, g ∣ b
  free : ∀ b ∈ U, ¬used x d n (-(b : ℤ))
  dense : h ≤ 8*U.card
  gen : Spans x d n h g

variable {x : ℕ → ℕ} {d : ℤ} {n h g : ℕ} {U : Finset ℕ}

def smallMoves (x : ℕ → ℕ) (d : ℤ) (n : ℕ) {h : ℕ} (A : Finset (ZMod h)) :=
  ∀ b : ℕ, 0 < b → b ≤ h → ¬used x d n (-(b : ℤ)) → 32768 * leak A (b : ZMod h) ≤ 2*h

lemma crossing {A : Finset (ZMod h)} (hs : smallMoves x d n A)
    {l : ℕ} (hl : Reach x d n h l) (r : ℕ) (hr : r ≤ 32768 * leak A (l : ZMod h)) :
    ∃ z, r ≤ 32768 * leak A z ∧ 32768 * leak A z ≤ r+2*h := by
  induction hl with
  | zero =>
    rw [Nat.cast_zero,leakZero] at hr
    exact ⟨0,by rw [leakZero]; omega,by rw [leakZero]; omega⟩
  | @step l b _ hb hbh ha ih =>
    by_cases hlt : r ≤ 32768*leak A (l : ZMod h)
    · exact ih hlt
    · rw [Nat.cast_add] at hr
      have := hs b hb hbh ha
      have := leakAdd A (l : ZMod h) b
      exact ⟨_,hr,by omega⟩

/-- Nine disjoint translates of U would not fit in the cyclic group. -/
lemma bands (m : Many x d n h g U) {A : Finset (ZMod h)} (hs : smallMoves x d n A)
    {l : ℕ} (hl : Reach x d n h l) : 32768*leak A (l : ZMod h) ≤ 64*h := by
  have hh := m.pos
  let : NeZero h := ⟨hh.ne'⟩
  by_contra! hbad
  have hc (i : ℕ) : ∃ z, 8*h*(min i 8) ≤ 32768*leak A z ∧
                        32768*leak A z ≤ 8*h*(min i 8)+2*h := by
    refine crossing hs hl _ ?_
    have := Nat.mul_le_mul_left (8*h) (min_le_right i 8)
    omega
  choose z hz using hc
  let f : ℕ × ℕ → ZMod h := fun p => z p.1 + (p.2 : ZMod h)
  let S := (range 9) ×ˢ U
  have interval (p : ℕ × ℕ) (hp : p ∈ S) :
      8*h*p.1 ≤ 32768*leak A (f p) + 2*h ∧ 32768*leak A (f p) ≤ 8*h*p.1+4*h := by
    obtain ⟨hi,hb⟩ := mem_product.mp hp
    have := mem_range.mp hi
    have he := hz p.1
    rw [min_eq_left (show p.1 ≤ 8 by omega)] at he
    obtain ⟨hpos,hmax⟩ := mem_Icc.mp (m.window hb)
    have := hs p.2 hpos hmax (m.free p.2 hb)
    have := leakAdd A (z p.1) p.2
    have := leakBack A (z p.1) p.2
    unfold f
    omega
  have cmp (p q : ℕ × ℕ) (hp : p ∈ S) (hq : q ∈ S) (eq : f p = f q) : p.1 ≤ q.1 := by
    by_contra! hcmp
    have h₁ := (interval p hp).1
    rw [eq] at h₁
    have h₂ := (interval q hq).2
    have := Nat.mul_le_mul_left (8*h) (Nat.succ_le_of_lt hcmp)
    rw [Nat.mul_succ] at this
    omega
  have hf : Set.InjOn f S := by
    intro p hp q hq he
    have eq := le_antisymm (cmp p q hp hq he) (cmp q p hq hp he.symm)
    refine Prod.ext eq (injectWindow h m.window (mem_product.mp hp).2 (mem_product.mp hq).2 ?_)
    unfold f at he
    rw [eq] at he
    exact add_left_cancel he
  have ht := modBound (S.image f)
  rw [card_image_of_injOn hf, card_product, card_range] at ht
  have := m.dense
  omega

lemma spread (m : Many x d n h g U) {A : Finset (ZMod h)} (hs : smallMoves x d n A)
    {s : ℕ} (hd : g ∣ s) : 32768*leak A (s : ZMod h) ≤ 64*h := by
  obtain ⟨l,_,he,hl⟩ := m.gen s hd
  rw [← (ZMod.natCast_eq_natCast_iff _ _ _).mpr he]
  exact bands m hs hl
end

section
variable {h g : ℕ} [NeZero h]

def circ (h g : ℕ) [NeZero h] : Finset (ZMod h) := univ.filter (fun z => g ∣ z.val)

lemma inCirc (z : ZMod h) : z ∈ circ h g ↔ g ∣ z.val := by simp [circ]

lemma castCirc {z : ℕ} (hg : g ∣ h) : (z : ZMod h) ∈ circ h g ↔ g ∣ z := by
  rw [inCirc,ZMod.val_natCast]
  exact (Nat.mod_modEq z h).dvd_iff hg

lemma subCirc {z t : ZMod h} (hg : g ∣ h) (hz : z ∈ circ h g) (ht : t ∈ circ h g) :
    z - t ∈ circ h g := by
  have he : (((z-t).val + t.val : ℕ) : ZMod h) = (z.val : ZMod h) := by simp
  have hh := ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).dvd_iff hg
  exact (inCirc _).mpr ((Nat.dvd_add_left (inCirc _ |>.mp ht)).mp
    (hh.mpr ((inCirc _).mp hz)))

lemma circCard (hg : g ∣ h) : h/g ≤ (circ h g).card := by
  have hp := Nat.pos_of_dvd_of_pos hg (NeZero.pos h)
  let f : ℕ → ZMod h := fun b => ↑(b*g)
  have bound (b : ℕ) (hb : b ∈ range (h/g)) : b*g < h := by
    have := Nat.mul_lt_mul_of_pos_right (mem_range.mp hb) hp
    rwa [Nat.div_mul_cancel hg] at this
  have hinj : Set.InjOn f (range (h/g)) := by
    intro b hb c hc he
    have hm := (ZMod.natCast_eq_natCast_iff (b*g) (c*g) h).mp he
    unfold Nat.ModEq at hm
    rw [Nat.mod_eq_of_lt (bound b hb), Nat.mod_eq_of_lt (bound c hc)] at hm
    exact Nat.eq_of_mul_eq_mul_right hp hm
  have hsub : (range (h/g)).image f ⊆ circ h g := by
    intro z hz
    obtain ⟨b,_,rfl⟩ := mem_image.mp hz
    exact (castCirc hg).mpr (dvd_mul_left _ _)
  have hc := card_le_card hsub
  rwa [card_image_of_injOn hinj,card_range] at hc

/-- Count a pair consisting of a present residue and an absent residue
according to their difference in the subgroup of multiples of g. -/
lemma circPairs (hg : g ∣ h) (A : Finset (ZMod h)) :
    (A ∩ circ h g).card * (circ h g \ A).card ≤ ∑ t ∈ circ h g, leak A t := by
  let B (t : ZMod h) := (A.filter (fun z => z+t ∉ A)).image (fun z => (z,z+t))
  have sub : (A ∩ circ h g) ×ˢ (circ h g \ A) ⊆ (circ h g).biUnion B := by
    rintro ⟨z,w⟩ hp
    obtain ⟨hz,hw⟩ := mem_product.mp hp
    obtain ⟨hz,hzg⟩ := mem_inter.mp hz
    obtain ⟨hwg,hw⟩ := mem_sdiff.mp hw
    refine mem_biUnion.mpr ⟨w-z,subCirc hg hwg hzg,mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,?_⟩,?_⟩⟩
    · simpa only [add_sub_cancel] using hw
    · simp
  rw [← card_product]
  exact (card_le_card sub).trans
    (card_biUnion_le.trans (sum_le_sum (fun t _ => card_image_le)))

lemma nearFull {x : ℕ → ℕ} {d : ℤ} {n : ℕ} {U : Finset ℕ}
    (m : Many x d n h g U) {A : Finset (ZMod h)} (hs : smallMoves x d n A)
    (hu : h ≤ 16*(A ∩ circ h g).card) : 32*(circ h g \ A).card ≤ h := by
  have ht (t : ZMod h) (ht : t ∈ circ h g) : 32768*leak A t ≤ 64*h := by
    have hh := spread m hs ((inCirc _).mp ht)
    rwa [ZMod.natCast_zmod_val] at hh
  have ha := Nat.mul_le_mul_left 32768 (circPairs m.hd A)
  rw [Finset.mul_sum] at ha
  have hb := sum_le_sum ht
  simp only [sum_const, smul_eq_mul] at hb
  have hc := (ha.trans hb).trans (Nat.mul_le_mul_right _ (modBound _))
  apply Nat.le_of_mul_le_mul_left _ m.pos
  nlinarith only [hc,Nat.mul_le_mul_right (circ h g \ A).card hu]
end

/-! ## Growth from the two ends of a jump -/

section
variable {h g : ℕ} [NeZero h]

def band (h k : ℕ) (ok : ℕ → Prop) : Finset (ZMod h) :=
  ((Icc 1 ((k+1)*h)).filter ok).image (fun b : ℕ => (b : ZMod h))

omit [NeZero h] in
lemma bandMem {k : ℕ} {ok : ℕ → Prop} {z : ZMod h} :
    z ∈ band h k ok ↔ ∃ b : ℕ, 0 < b ∧ b ≤ (k+1)*h ∧ ok b ∧ (b : ZMod h)=z := by
  simp only [band,mem_image,mem_filter,mem_Icc,and_assoc,Nat.succ_le_iff]

omit [NeZero h] in
lemma bandGrow (h k : ℕ) (ok : ℕ → Prop) : band h k ok ⊆ band h (k+1) ok := by
  intro z hz
  obtain ⟨b,hb,hb',ho,he⟩ := bandMem.mp hz
  exact bandMem.mpr ⟨b,hb,hb'.trans (Nat.mul_le_mul_right h (by omega)),ho,he⟩

lemma calm (h : ℕ) [NeZero h] (ok : ℕ → Prop) :
    ∃ k < 32768, 32768*((band h (k+1) ok).card - (band h k ok).card) ≤ h := by
  by_contra! hbad
  have bound (k : ℕ) (hk : k ≤ 32768) : k*(h+1) ≤ 32768*(band h k ok).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := ih (by omega)
      have := hbad k (by omega)
      rw [Nat.succ_mul]
      omega
  have := bound 32768 le_rfl
  have := modBound (band h 32768 ok)
  omega

variable {x : ℕ → ℕ} {d : ℤ} {n : ℕ} {U : Finset ℕ}

/-- If there are few forbidden sites in a fixed multiple of h around an
endpoint, the allowed paths reach almost every residue of the given coset. -/
lemma saturation (m : Many x d n h g U) (ok : ℕ → Prop) (D : Finset (ZMod h))
    (thin : 32768*D.card ≤ h)
    (first : ∀ b ∈ U, ok b ∨ (b : ZMod h) ∈ D)
    (step : ∀ a b : ℕ, 0 < a → ok a → 0 < b → b ≤ h → ¬used x d n (-(b : ℤ)) →
      a+b ≤ 32769*h → ok (a+b) ∨ (↑(a+b : ℕ) : ZMod h) ∈ D) :
    ∃ A : Finset (ZMod h), 32*(circ h g \ A).card ≤ h ∧
      ∀ z ∈ A, ∃ t : ℕ, 0 < t ∧ t ≤ 32769*h ∧ ok t ∧ (t : ZMod h) = z := by
  obtain ⟨k,hk,hc⟩ := calm h ok
  let A := band h k ok
  have hi : (k+2)*h ≤ 32769*h := Nat.mul_le_mul_right _ (by omega)
  have hc' : h ≤ (k+1)*h := Nat.le_mul_of_pos_left h (by omega)
  have sub : U.image (fun b : ℕ => (b : ZMod h)) ⊆ A ∩ circ h g ∪ D := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    refine mem_union.mpr ((first _ hb).imp_left fun ho => mem_inter.mpr ⟨?_,?_⟩)
    · obtain ⟨hp,hq⟩ := mem_Icc.mp (m.window hb)
      exact bandMem.mpr ⟨b,hp,hq.trans hc',ho,rfl⟩
    · exact (castCirc m.hd).mpr (m.divides b hb)
  have hcard := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injOn (injectWindow h m.window)] at hcard
  refine ⟨A, nearFull m ?_ (by have := m.dense; omega), ?_⟩
  · intro b hb hbh ha
    have grow (z : ZMod h) (hz : z ∈ A) : z + (b : ZMod h) ∈ band h (k+1) ok ∨
        z + (b : ZMod h) ∈ D := by
      obtain ⟨a,hp,hq,ho,rfl⟩ := bandMem.mp hz
      have hub : a+b ≤ (k+1+1)*h := by rw [Nat.succ_mul]; omega
      rw [← Nat.cast_add]
      exact (step a b hp ho hb hbh ha (hub.trans hi)).imp_left fun hh =>
        bandMem.mpr ⟨_,by omega,hub,hh,rfl⟩
    have ht := leakGrowth (bandGrow h k ok) grow
    unfold A
    omega
  · intro z hz
    obtain ⟨a,hp,hq,ho,rfl⟩ := bandMem.mp hz
    exact ⟨a,hp,hq.trans (Nat.mul_le_mul_right _ (by omega)),ho,rfl⟩
end

section
def neighbours (h : ℕ) (B : Finset ℕ) (v : ℕ) :=
  B.filter (fun z => z ≤ v+32769*h ∧ v ≤ z+32769*h)

def clusters (h : ℕ) (B : Finset ℕ) :=
  (near B (32769*h)).filter (fun v => h < 32768*(neighbours h B v).card)

lemma thinOutside {h : ℕ} {B : Finset ℕ} {v : ℕ} (hv : v ∉ clusters h B) :
    32768*(neighbours h B v).card ≤ h := by
  by_contra! hbad
  have hp : (neighbours h B v).Nonempty := card_pos.mp (by omega)
  obtain ⟨z,hz⟩ := hp
  obtain ⟨hb,h₁,h₂⟩ := mem_filter.mp hz
  exact hv (mem_filter.mpr ⟨by by_contra hn; exact far hn hb h₂ h₁,hbad⟩)

/-- Count nearby pairs by the short-fall endpoint first. -/
lemma sumNear (h : ℕ) (S B : Finset ℕ) :
    ∑ v ∈ S, (neighbours h B v).card ≤ B.card * (65538*h+1) := by
  have hs : ∑ v ∈ S, (neighbours h B v).card =
      ∑ z ∈ B, (neighbours h S z).card := by
    unfold neighbours
    simp only [Finset.card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => sum_congr rfl fun v _ => ?_
    exact if_congr and_comm rfl rfl
  rw [hs]
  have hi (z : ℕ) (_ : z ∈ B) : (neighbours h S z).card ≤ 65538*h+1 := by
    have hsub : neighbours h S z ⊆ Icc (z-32769*h) (z+32769*h) := by
      intro v hv
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hv
      exact mem_Icc.mpr ⟨by omega,h₁⟩
    have := card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  simpa only [sum_const, smul_eq_mul] using sum_le_sum hi

lemma clustersBound {h : ℕ} (hh : 0 < h) (B : Finset ℕ) :
    (clusters h B).card ≤ 2200000000 * B.card := by
  let S := clusters h B
  have hp (v : ℕ) (hv : v ∈ S) : h ≤ 32768 * (neighbours h B v).card :=
    le_of_lt (mem_filter.mp hv).2
  have h₁ := sum_le_sum hp
  rw [sum_const, smul_eq_mul, ← Finset.mul_sum] at h₁
  have h₂ := Nat.mul_le_mul_left 32768 (sumNear h S B)
  have h₃ := Nat.mul_le_mul_left B.card (show 65538*h+1 ≤ 65539*h by omega)
  apply Nat.le_of_mul_le_mul_right _ hh
  change S.card*h ≤ _
  nlinarith only [h₁,h₂,h₃,Nat.zero_le (B.card*h)]
end

section
variable {x : ℕ → ℕ} {d : ℤ} {n h g : ℕ} {U : Finset ℕ}

lemma priorClean (w : Rule x d) {b i : ℕ} (hb : 0 < b) (hbh : b ≤ h)
    (hu : ¬used x d n (-(b : ℤ))) (hi : i < n) (hx : b < x i)
    (ht : x i ∉ stops x n h) : ∃ j < i, x j + b = x i :=
  priorOfNoShort w hb hu (fun _ hp hlt he =>
    ht (mem_stops hi hp (hlt.trans_le hbh) he)) hi hx

def later (x : ℕ → ℕ) (n i t : ℕ) := ∀ j < n, x j = x i + t → i < j

def sooner (x : ℕ → ℕ) (n h j t : ℕ) :=
  ∃ k < j, x k + t = x j ∧ x k ∉ stops x n h

variable [NeZero h]

lemma lowerEnd (w : Rule x d) (m : Many x d n h g U) {i : ℕ}
    (hi : 0 < x i) (hle : x i ∉ clusters h (stops x n h)) :
    ∃ A : Finset (ZMod h), 32*(circ h g \ A).card ≤ h ∧
      ∀ z ∈ A, ∃ t : ℕ, 0 < t ∧ t ≤ 32769*h ∧ later x n i t ∧ (t : ZMod h) = z := by
  let D := (neighbours h (stops x n h) (x i)).image (fun v => (↑(v-x i : ℕ) : ZMod h))
  have thin : 32768*D.card ≤ h :=
    (Nat.mul_le_mul_left _ card_image_le).trans (thinOutside hle)
  have extend (a b : ℕ) (hold : a = 0 ∨ later x n i a) (hb : 0 < b) (hbh : b ≤ h)
      (hu : ¬used x d n (-(b : ℤ))) (ht : a+b ≤ 32769*h) :
      later x n i (a+b) ∨ (↑(a+b : ℕ) : ZMod h) ∈ D := by
    by_cases hz : x i + (a+b) ∈ stops x n h
    · exact .inr (mem_image.mpr ⟨_,mem_filter.mpr ⟨hz,by omega,by omega⟩,by simp⟩)
    left
    intro k hk he
    obtain ⟨j,hj,hje⟩ := priorClean w hb hbh hu hk (by omega) (by rwa [he])
    rcases hold with ha|hp
    · have := w.inj (show x j = x i by omega)
      omega
    · exact lt_trans (hp _ (hj.trans hk) (by omega)) hj
  apply saturation m _ D thin
  · intro b hb
    obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp (m.window hb)
    simpa only [zero_add] using extend 0 b (.inl rfl) hb₁ hb₂ (m.free b hb) (by omega)
  · intro a b _ ho
    exact extend a b (.inr ho)

lemma upperEnd (w : Rule x d) (m : Many x d n h g U) {j : ℕ}
    (hj : j < n) (high : 32769*h < x j)
    (hs : x j ∉ stops x n h) (hle : x j ∉ clusters h (stops x n h)) :
    ∃ A : Finset (ZMod h), 32*(circ h g \ A).card ≤ h ∧
      ∀ z ∈ A, ∃ t : ℕ, 0 < t ∧ t ≤ 32769*h ∧ sooner x n h j t ∧ (t : ZMod h) = z := by
  let D := (neighbours h (stops x n h) (x j)).image (fun v => (↑(x j-v : ℕ) : ZMod h))
  have thin : 32768*D.card ≤ h :=
    (Nat.mul_le_mul_left _ card_image_le).trans (thinOutside hle)
  have extend (a b : ℕ) (hold : a = 0 ∨ sooner x n h j a) (hb : 0 < b) (hbh : b ≤ h)
      (hu : ¬used x d n (-(b : ℤ))) (ht : a+b ≤ 32769*h) :
      sooner x n h j (a+b) ∨ (↑(a+b : ℕ) : ZMod h) ∈ D := by
    obtain ⟨k,hk,hke,hkz⟩ : ∃ k ≤ j, x k + a = x j ∧ x k ∉ stops x n h := by
      rcases hold with ha|⟨k,hk,hke,hkz⟩
      · exact ⟨j,le_rfl,by omega,hs⟩
      · exact ⟨k,hk.le,hke,hkz⟩
    obtain ⟨p,hp,hpe⟩ := priorClean w hb hbh hu (hk.trans_lt hj) (by omega) hkz
    by_cases hz : x p ∈ stops x n h
    · exact .inr (mem_image.mpr ⟨_,mem_filter.mpr ⟨hz,by omega,by omega⟩,
        by rw [show x j - x p = a+b by omega]⟩)
    exact .inl ⟨p,by omega,by omega,hz⟩
  apply saturation m _ D thin
  · intro b hb
    obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp (m.window hb)
    simpa only [zero_add] using extend 0 b (.inl rfl) hb₁ hb₂ (m.free b hb) (by omega)
  · intro a b _ ho
    exact extend a b (.inr ho)
end

/-! ## Connecting paths through an unobstructed residue class -/

section
variable {x : ℕ → ℕ} {d : ℤ} {n h g M : ℕ} {U : Finset ℕ}

def slots (h g : ℕ) := (Icc 1 (h/g)).image (fun t => t*g)

lemma slotsCard (h g : ℕ) : (slots h g).card ≤ h/g := by
  refine card_image_le.trans ?_
  simp only [Nat.card_Icc, Nat.add_sub_cancel, le_refl]

lemma occupy {b : ℕ} (hg : 0 < g) (hb : 0 < b) (hh : b ≤ h) (hd : g ∣ b) :
    b ∈ slots h g := by
  exact mem_image.mpr ⟨b/g,mem_Icc.mpr
    ⟨Nat.div_pos (Nat.le_of_dvd hb hd) hg,Nat.div_le_div_right hh⟩,Nat.div_mul_cancel hd⟩

lemma Many.fits (m : Many x d n h g U) : U ⊆ slots h g := by
  intro b hb
  obtain ⟨hp,hh⟩ := mem_Icc.mp (m.window hb)
  exact occupy (Nat.pos_of_dvd_of_pos m.hd m.pos) hp hh (m.divides b hb)

lemma Many.small (m : Many x d n h g U) : g ≤ 8 := by
  have hc := (card_le_card m.fits).trans (slotsCard h g)
  have := Nat.mul_le_mul_right g m.dense
  have := (Nat.mul_le_mul_right g hc).trans (Nat.div_mul_le_self h g)
  apply Nat.le_of_mul_le_mul_left _ m.pos
  nlinarith

def highStops (x : ℕ → ℕ) (n h M : ℕ) := (stops x n h).filter (fun z => M < z)

def clamped (x : ℕ → ℕ) (n h g M : ℕ) :=
  ∀ b : ℕ, 0 < b → b < h → ¬g ∣ b → ∀ j ∈ sources x n b, x j ≤ M

lemma room (w : Rule x d) (m : Many x d n h g U) (low : clamped x n h g M) :
    (highStops x n h M).card + U.card ≤ h/g := by
  have hs : highStops x n h M ⊆ ((slots h g) \ U).biUnion (fun b => (sources x n b).image x) := by
    intro z hz
    obtain ⟨hz,hv⟩ := mem_filter.mp hz
    obtain ⟨b,hb,hz⟩ := mem_biUnion.mp hz
    obtain ⟨hp,hh⟩ := mem_Ico.mp hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have hg : g ∣ b := by
      by_contra hn
      exact (not_le_of_gt hv) (low b hp hh hn j hj)
    have hbu : b ∉ U := by
      intro hu
      exact m.free b hu (.inr ⟨j,mem_range.mp (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩)
    exact mem_biUnion.mpr ⟨b,mem_sdiff.mpr ⟨occupy (Nat.pos_of_dvd_of_pos m.hd m.pos)
      hp hh.le hg,hbu⟩,mem_image.mpr ⟨j,hj,rfl⟩⟩
  have hc := (card_le_card hs).trans (card_biUnion_le.trans
    (sum_le_sum (g:=fun _ => 1) (fun b _ => card_image_le.trans (oneSource w n b))))
  rw [sum_const, smul_eq_mul, mul_one, card_sdiff_of_subset m.fits] at hc
  have := card_le_card m.fits
  have := slotsCard h g
  omega

variable [NeZero h]

lemma connectingResidue (w : Rule x d) (m : Many x d n h g U) (low : clamped x n h g M)
    (A C : Finset (ZMod h)) (ha : 32*(circ h g \ A).card ≤ h)
    (hc : 32*(circ h g \ C).card ≤ h) (v L : ℕ) (hg : g ∣ L) :
    ∃ z ∈ A, (L : ZMod h)-z ∈ C ∧
      ∀ t ∈ highStops x n h M, (t : ZMod h) ≠ (v : ZMod h)+z := by
  let S := (highStops x n h M).image (fun t : ℕ => (t : ZMod h)-(v : ZMod h))
  let T := (circ h g \ C).image (fun z => (L : ZMod h)-z)
  have bad : ¬circ h g ⊆ ((circ h g \ A) ∪ T) ∪ S := by
    intro hsub
    have he := (circCard m.hd).trans ((card_le_card hsub).trans (card_union_le _ _))
    have ht : T.card ≤ (circ h g \ C).card := card_image_le
    have hs : S.card ≤ (highStops x n h M).card := card_image_le
    have := card_union_le (circ h g \ A) T
    have := room w m low
    have := m.dense
    have := m.pos
    omega
  obtain ⟨z,hz,hbad⟩ := not_subset.mp bad
  refine ⟨z,?_,?_,?_⟩
  · by_contra hn
    exact hbad (mem_union.mpr (.inl (mem_union.mpr (.inl (mem_sdiff.mpr ⟨hz,hn⟩)))))
  · by_contra hn
    have he := subCirc m.hd ((castCirc m.hd).mpr hg) hz
    exact hbad (mem_union.mpr (.inl (mem_union.mpr (.inr
      (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨he,hn⟩,by simp⟩)))))
  · intro t ht he
    exact hbad (mem_union.mpr (.inr (mem_image.mpr ⟨t,ht,by rw [he]; simp⟩)))
end

section
variable {x : ℕ → ℕ} {d : ℤ} {n h g M : ℕ} {U : Finset ℕ}

/-- The two endpoint paths can be joined using only steps of length h in
between. The time order is strict on both ends. -/
lemma bridge (w : Rule x d) (m : Many x d n h g U) (low : clamped x n h g M)
    {i j L : ℕ} (hj : j < n) (hji : j ≤ i+1) (he : x j = x i + L)
    (hl : 65538*h ≤ L) (hg : g ∣ L)
    (hi : M < x i) (hs : x j ∉ stops x n h)
    (ha : x i ∉ clusters h (stops x n h)) (hc : x j ∉ clusters h (stops x n h)) : False := by
  let : NeZero h := ⟨m.pos.ne'⟩
  have hh := m.pos
  obtain ⟨A,hA,hA'⟩ := lowerEnd w m (i:=i) (by omega) ha
  obtain ⟨C,hC,hC'⟩ := upperEnd w m hj (by omega) hs hc
  obtain ⟨z,hz,hzc,hout⟩ := connectingResidue w m low A C hA hC (x i) L hg
  obtain ⟨b,_,hbh,hb,hbz⟩ := hA' z hz
  obtain ⟨r,_,hrh,hr,hrz⟩ := hC' _ hzc
  obtain ⟨p,hp,hpe,_⟩ := hr
  have hmod : b+r ≡ L [MOD h] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_add,hbz,hrz,add_sub_cancel]
  obtain ⟨k,hk⟩ := hmod.dvd'
  have eq : x p = x i+b + k*h := by rw [mul_comm k,← hk]; omega
  have clean (v : ℕ) (hv : v ∈ stops x n h) (hle : x i+b < v)
      (hm : v ≡ x i+b [MOD h]) : False := by
    refine hout v (mem_filter.mpr ⟨hv,by omega⟩) ?_
    rw [← hbz,← Nat.cast_add]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  obtain ⟨q,hq,hqe⟩ := followMultiple w hh (m.free _ m.top) (x i+b) k
    (by omega) (hp.trans hj) eq clean
  have := hb q (hq.trans_lt (hp.trans hj)) hqe
  omega

lemma manyCatch (w : Rule x d) (m : Many x d (n+1) h g U) (low : clamped x (n+1) h g M) :
    Catches x n g (65538*h)
      (range (M+1) ∪ clusters h (stops x (n+1) h))
      (stops x (n+1) h ∪ clusters h (stops x (n+1) h)) := by
  intro i j L hj hji he hl hg
  by_contra! hbad
  simp only [mem_union,mem_range,not_or] at hbad
  exact bridge w m low (j:=j) (i:=i) (by omega) hji he hl hg
    (by omega) hbad.2.1 hbad.1.2 hbad.2.2

lemma manyLength (w : Rule x d) (m : Many x d (n+1) h g U) (low : clamped x (n+1) h g M) :
    x 0 + 2*(n+1) + 2 ≤ 200000000000*h + 5*x 0 + 44*M := by
  have hh := m.pos
  have hg := Nat.pos_of_dvd_of_pos m.hd hh
  have hl := spanBound w hg (by omega) (manyCatch w m low)
  let B := stops x (n+1) h
  let E := clusters h B
  have hb : B.card ≤ h := stopsCard w _ _
  have hc : E.card ≤ 2200000000 * B.card := clustersBound hh B
  have he := card_union_le (range (M+1)) E
  rw [card_range] at he
  have hf := card_union_le B E
  have hu := m.small
  have hp := Nat.mul_le_mul_left (2*(65538*h)) hu
  have hq := Nat.mul_le_mul_right ((range (M+1) ∪ E).card + (B ∪ E).card)
    (show 2*g+6 ≤ 22 by omega)
  change n ≤ 2*(65538*h)*g + (2*g+6)*((range (M+1) ∪ E).card + (B ∪ E).card)
    + 2*g + 2*x 0 + 2 at hl
  omega
end

/-! ## Linear time for negative density -/

section
variable {x : ℕ → ℕ} {d : ℤ} {n h g : ℕ} {U : Finset ℕ}

lemma Many.improve (m : Many x d n h g U)
    {k b : ℕ} (hk : k ≤ n) (hb : 0 < b) (hbh : b < h) (hbg : ¬g ∣ b)
    (hu : ¬used x d k (-(b : ℤ))) : Many x d k h (Nat.gcd g b) U := by
  have hd := Nat.gcd_dvd_left g b
  exact ⟨m.pos,hd.trans m.hd,m.top,m.window,fun u hv => hd.trans (m.divides u hv),
    fun u hv he => m.free u hv (usedMono hk he),m.dense,
    spansGrow (Nat.pos_of_dvd_of_pos m.hd m.pos) m.hd m.gen hk hb hbh hbg hu⟩

def cost (a h : ℕ) := 640000000000*h + 16*a

lemma absorbCost {a n h g : ℕ} (hg : 0 < g)
    (hl : a+2*(n+1)+2 ≤ 200000000000*h+5*a+44*(cost a h*(g/2)^6)) :
    a+2*(n+1)+2 ≤ cost a h*g^6 := by
  have h₁ := Nat.le_mul_of_pos_right (cost a h) (pow_pos hg 6)
  have h₂ := Nat.pow_le_pow_left (show 2*(g/2) ≤ g by omega) 6
  rw [mul_pow] at h₂
  have h₃ := Nat.mul_le_mul_left (cost a h) h₂
  have h₄ : 64*(cost a h*(g/2)^6) ≤ cost a h*g^6 := by
    nlinarith only [h₃]
  have h₅ : 64*(200000000000*h + 5*a) ≤ 20*cost a h := by unfold cost; omega
  omega

/-- A positive fraction of unvisited negative labels forces a linear time bound.
When a fall is not a multiple of g, use its own starting time as the new
horizon and adjoin its magnitude as an additional omitted generator. -/
theorem densityBudget (w : Rule x d) (m : Many x d n h g U) :
    x 0 + 2*n + 2 ≤ cost (x 0) h*g^6 := by
  induction g using Nat.strong_induction_on generalizing n with
  | h g ih =>
    have hg := Nat.pos_of_dvd_of_pos m.hd m.pos
    cases n with
    | zero =>
      have := m.pos
      refine le_trans ?_ (Nat.le_mul_of_pos_right _ (pow_pos hg 6))
      unfold cost
      omega
    | succ n =>
      apply absorbCost hg
      apply manyLength w m
      intro b hb hbh hbg j hj
      have hj' : j < n+1 := mem_range.mp (mem_filter.mp hj).1
      have hf := double_le_of_dvd_ne hg (Nat.gcd_dvd_left g b)
        (by intro eq; exact hbg (eq ▸ Nat.gcd_dvd_right g b))
      have prior := ih (Nat.gcd g b) (by omega)
        (m.improve hj'.le hb hbh hbg (absentBefore w hj))
      have hc := prior.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (show Nat.gcd g b ≤ g/2 by omega) 6))
      have := w.bound j
      omega

lemma choiceDivisor (x : ℕ → ℕ) (d : ℤ) (n : ℕ) (hh : 0 < h) (hu : U ⊆ Icc 1 h)
    (hf : ∀ b ∈ U, ¬used x d n (-(b : ℤ))) (g : ℕ) (hd : g ∣ h)
    (sp : Spans x d n h g) :
    ∃ k : ℕ, k ∣ h ∧ Spans x d n h k ∧ ∀ b ∈ U, k ∣ b := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    by_cases hdone : ∀ b ∈ U, g ∣ b
    · exact ⟨g,hd,sp,hdone⟩
    push Not at hdone
    obtain ⟨b,hb,hbg⟩ := hdone
    have hg := Nat.pos_of_dvd_of_pos hd hh
    obtain ⟨hp,hq⟩ := mem_Icc.mp (hu hb)
    have hlt : b < h := lt_of_le_of_ne hq (by rintro rfl; exact hbg hd)
    have hf' := double_le_of_dvd_ne hg (Nat.gcd_dvd_left g b)
      (by intro eq; exact hbg (eq ▸ Nat.gcd_dvd_right g b))
    exact ih _ (by omega : Nat.gcd g b < g) ((Nat.gcd_dvd_left g b).trans hd)
      (spansGrow hg hd sp le_rfl hp hlt hbg (hf b hb))

def unhit (x : ℕ → ℕ) (d : ℤ) (n H : ℕ) :=
  (Icc 1 H).filter (fun b : ℕ => ¬used x d n (-(b : ℤ)))

def linearTime (a H : ℕ) := 83886080000000000*H + 2097152*a

/-- Fewer than one eighth of the first H negative labels are absent after
an explicit time linear in H and the starting point. -/
theorem sevenEighths (w : Rule x d) {H : ℕ} (hh : 0 < H)
    (ht : linearTime (x 0) H ≤ n) : 8*(unhit x d n H).card < H := by
  by_contra! hbad
  let V := unhit x d n H
  have hv : V.Nonempty := card_pos.mp (by unfold V; omega)
  let t := V.max' hv
  have hm : t ∈ V := V.max'_mem hv
  obtain ⟨hp,hq⟩ := mem_Icc.mp (mem_filter.mp hm).1
  have hu : V ⊆ Icc 1 t := by
    intro b hb
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hb).1).1,V.le_max' b hb⟩
  have hf : ∀ b ∈ V, ¬used x d n (-(b : ℤ)) := fun b hb => (mem_filter.mp hb).2
  obtain ⟨k,hk,hsp,hv'⟩ := choiceDivisor x d n hp hu hf t (dvd_refl t) (selfSpans _ _ _ _)
  have m : Many x d n t k V := ⟨hp,hk,hm,hu,hv',hf,hq.trans hbad,hsp⟩
  have hc := (densityBudget w m).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left m.small 6))
  unfold cost at hc
  unfold linearTime at ht
  omega
end


section
variable {x : ℕ → ℕ} {d : ℤ}

lemma matchedAscents (w : Rule x d) {m n : ℕ} (hm : 1 ≤ m)
    (miss : ∀ i ≤ n, x i ≠ m) {i : ℕ} (hi : i ∈ rises x n) (hx : m < x i) :
    used x d n ((m : ℤ) - x i) := by
  obtain ⟨hi, hu⟩ := mem_rises.mp hi
  rcases w.block i m hm (.inl ⟨hu, by omega⟩) with ⟨j, hj, he⟩|he|⟨j, hj, he⟩
  · exact (miss j (by omega) he).elim
  · exact .inl he
  · exact .inr ⟨j, by omega, he⟩

lemma fit (w : Rule x d) (m n : ℕ) (S : Finset ℕ)
    (hs : ∀ i ∈ S, m < x i → used x d n ((m : ℤ) - x i)) :
    S.card ≤ (falls x n).card + m + 2 := by
  let f := fun e : ℤ => ((m : ℤ) - e).toNat
  let T := insert d ((falls x n).image (delta x))
  have sub : S.image x ⊆ range (m+1) ∪ T.image f := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    apply mem_union.mpr
    rcases le_or_gt (x i) m with hl|hu
    · exact .inl (mem_range.mpr (by omega))
    right
    refine mem_image.mpr ⟨(m : ℤ) - x i, mem_insert.mpr ?_, by simp [f]⟩
    rcases hs i hi hu with he|⟨j, hj, he⟩
    · exact .inl he
    · refine .inr (mem_image.mpr ⟨j, mem_falls.mpr ⟨hj, ?_⟩, he⟩)
      unfold delta at he
      omega
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range, card_image_of_injective _ w.inj] at hc
  have h₁ : (T.image f).card ≤ T.card := card_image_le
  have h₂ : T.card ≤ (falls x n).card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  omega

lemma earlyFalls (w : Rule x d) {m n : ℕ} (hm : 1 ≤ m)
    (miss : ∀ i ≤ n, x i ≠ m) :
    n ≤ 2*(falls x n).card + m+2 := by
  have := fit w m n (rises x n) (fun _ => matchedAscents w hm miss)
  have := counts w n
  omega
end

section
variable {x : ℕ → ℕ} {d : ℤ} {n m r H : ℕ}

lemma almostMatching (w : Rule x d) (hm : 1 ≤ m) (miss : ∀ i ≤ n, x i ≠ m)
    (r : ℕ) (hb : max (x 0) (2*r+1) ≤ H) :
    (rises x n).card + (falls x r).card ≤ (falls x n).card + m+2+(unhit x d n H).card := by
  let T := (unhit x d n H).image (fun b => m+b)
  let S := rises x n ∪ falls x r
  let C := S.filter (fun i => x i ∉ T)
  have hc : C.card ≤ (falls x n).card + m+2 := by
    refine fit w m n _ ?_
    intro i hi hx
    obtain ⟨hu,ht⟩ := mem_filter.mp hi
    rcases mem_union.mp hu with hu|hf
    · exact matchedAscents w hm miss hu hx
    have := (mem_falls.mp hf).1
    have := w.bound i
    rw [show (m : ℤ)-x i = -((x i - m : ℕ) : ℤ) by omega]
    by_contra hn
    exact ht (mem_image.mpr ⟨x i-m,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hn⟩,
      by omega⟩)
  have hsub : S.image x ⊆ C.image x ∪ T := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    by_cases h : x i ∈ T
    · exact mem_union.mpr (.inr h)
    exact mem_union.mpr (.inl (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,rfl⟩))
  have hd : Disjoint (rises x n) (falls x r) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (not_lt_of_ge (mem_rises.mp hi).2.le) (mem_falls.mp hj).2
  have ha := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_image_of_injective _ w.inj,card_image_of_injective _ w.inj] at ha
  have ht : T.card ≤ (unhit x d n H).card := card_image_le
  rw [← card_union_of_disjoint hd]
  change S.card ≤ _
  omega

theorem finiteLinearBias (w : Rule x d) (hm : 1 ≤ m) (miss : ∀ i ≤ n, x i ≠ m)
    (ha : x 0 ≤ r) (ht : linearTime (x 0) (2*r+1) ≤ n) :
    4*n + r ≤ 8*(falls x n).card + 6*m+12 := by
  have hr : r ≤ n := by unfold linearTime at ht; omega
  have h₁ := earlyFalls w (n:=r) hm (fun i hi => miss i (hi.trans hr))
  have h₂ := almostMatching w hm miss r (H:=2*r+1) (by omega)
  have h₃ := sevenEighths w (by omega) ht
  have h₄ := counts w n
  omega

def rate : ℕ := 300000000000000000

/-- Missing a fixed positive site requires a positive linear excess of falls. -/
theorem linearBias (w : Rule x d) (hm : 1 ≤ m) (miss : ∀ i ≤ n, x i ≠ m)
    (hn : rate*(x 0 + 1) ≤ n) :
    (4*rate+1)*n ≤ rate*(8*(falls x n).card + 6*m+13) := by
  let r := n/rate
  have hp : 0 < rate := by unfold rate; omega
  have ha : x 0+1 ≤ r := (Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm])
  have he : rate*r ≤ n := Nat.mul_div_le n rate
  have hf : n < rate*r+rate := by
    have := Nat.mod_add_div n rate
    have := Nat.mod_lt n hp
    unfold r
    omega
  have ht : linearTime (x 0) (2*r+1) ≤ n := by
    unfold rate at he
    unfold linearTime
    omega
  have := finiteLinearBias w hm miss (by omega : x 0 ≤ r) ht
  unfold rate at hf ⊢
  omega
end

section
theorem negativeDensity (a : ℕ) (d : ℤ) (H n : ℕ) (hh : 1 ≤ H)
    (ht : 83886080000000000*H + 2097152*a ≤ n) :
    8*((Icc 1 H).filter (fun b : ℕ => -(b : ℤ) ∉ (state a d n).2)).card < H := by
  have he : (Icc 1 H).filter (fun b : ℕ => -(b : ℤ) ∉ (state a d n).2) =
      unhit (xTerm a d) d n H := by
    ext b
    rw [unhit,mem_filter,mem_filter,(state_mem_iff a d n 0 (-(b : ℤ))).2]
    rfl
  rw [he]
  exact sevenEighths (rule a d) hh ht
end

end
end KWalk

open KWalk

theorem OMA.solution : OMA.R_oeis_a257879_R1_H1_R3.H1 := by
  intro a d m n hm hn miss
  have hx : ∀ i ≤ n, xTerm a d i ≠ m :=
    fun i hi he => miss i hi ((xTerm_eq_aSeq a d i).trans he)
  have ht : rate*(xTerm a d 0+1) ≤ n := hn
  have he := linearBias (rule a d) hm hx ht
  unfold falls rate xTerm at he
  exact he
