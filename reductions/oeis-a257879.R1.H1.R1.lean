import OMAReductions.R_oeis_a257879_R1

-- Reduction oeis-a257879.R1.H1.R1 of step oeis-a257879.R1.H1
-- Credit: @Qwert-ly

namespace OMA.R_oeis_a257879_R1_H1_R1

open OMA.S_oeis_a257879 OMA.R_oeis_a257879_R1

/-- Eventually at most 53 percent of the first 100 * k transitions are descents. -/
def H1 : Prop :=
  ∀ (a1 : ℕ) (d1 : ℤ), ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ((Finset.range (100 * k)).filter (fun i =>
      (state a1 d1 (i + 1)).1.getD 0 0 < (state a1 d1 i).1.getD 0 0)).card ≤ 53 * k

/-- At arbitrarily large scales at least 45 percent descend by at most 50 * k. -/
def H2 : Prop :=
  ∀ (a1 : ℕ) (d1 : ℤ) (K : ℕ), ∃ k : ℕ, K ≤ k ∧
    45 * k ≤ ((Finset.range (100 * k)).filter (fun i =>
      (state a1 d1 (i + 1)).1.getD 0 0 < (state a1 d1 i).1.getD 0 0 ∧
      (state a1 d1 i).1.getD 0 0 - (state a1 d1 (i + 1)).1.getD 0 0 ≤ 50 * k)).card

section

private noncomputable def xTerm (a1 : ℕ) (d1 : ℤ) (i : ℕ) : ℕ :=
  (state a1 d1 i).1.getD 0 0

private noncomputable def descCount (a1 : ℕ) (d1 : ℤ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun i => xTerm a1 d1 (i + 1) < xTerm a1 d1 i)).card

private noncomputable def shortDescCount (a1 : ℕ) (d1 : ℤ) (N L : ℕ) : ℕ :=
  ((Finset.range N).filter (fun i => xTerm a1 d1 (i + 1) < xTerm a1 d1 i ∧
    xTerm a1 d1 i - xTerm a1 d1 (i + 1) ≤ L)).card

variable (a : ℕ) (d : ℤ)

private lemma xTerm_eq_aSeq (i : ℕ) : aSeq a d (i + 1) = xTerm a d i := by
  have hl := (inv a d i).2.2.1
  change (state a d (i + 1)).1.reverse.getD i 0 = (state a d i).1.getD 0 0
  rw [fst_getD_le a d i (i + 1) i (by omega) (by omega),
    List.getD_eq_getElem _ _ (by rw [List.length_reverse, hl]; omega),
    List.getElem_reverse, List.getD_eq_getElem _ _ (by omega)]
  apply getElem_congr_idx
  omega

private lemma xTerm_inj : Function.Injective (xTerm a d) := by
  intro i j h
  rw [← xTerm_eq_aSeq, ← xTerm_eq_aSeq] at h
  exact Nat.succ.inj (a_inj a d (show 1 ≤ i + 1 by omega) (show 1 ≤ j + 1 by omega) h)

private lemma step_lists (A : List ℕ) (D : List ℤ) :
    let z := (step (A, D)).1.getD 0 0
    step (A, D) = (z :: A, ((z : ℤ) - A.getD 0 0) :: D) := by
  unfold step
  simp only
  split
  · rfl
  · simp [List.getD]

private lemma state_mem_iff (t v : ℕ) (e : ℤ) :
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
private lemma step_props (A : List ℕ) (D : List ℤ)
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

private lemma blocked (i v : ℕ) (hu : ¬ xTerm a d (i + 1) < xTerm a d i)
    (hv : 1 ≤ v) (hz : v < xTerm a d (i + 1)) :
    v ∈ (state a d i).1 ∨ (v : ℤ) - xTerm a d i ∈ (state a d i).2 := by
  by_cases he : v = xTerm a d i
  · exact Or.inl ((state_mem_iff a d i v d).1.mpr ⟨i, le_rfl, he.symm⟩)
  have hne : xTerm a d (i + 1) ≠ xTerm a d i :=
    fun h => (show i + 1 ≠ i by omega) (xTerm_inj a d h)
  rcases step_props (state a d i).1 (state a d i).2 hne with hd | hs
  · exact (hu hd.1).elim
  · exact hs.2 v hv hz he

private lemma linear_bound (i : ℕ) : xTerm a d i ≤ max a (2 * i + 1) := by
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

-- Below b, early descents consume distinct slots. Above the cutoff, each
-- upward source requires either the seed or a descent longer than L.
private lemma count_bound (m t r b L : ℕ) (hm : 1 ≤ m)
    (miss : ∀ j ≤ t, xTerm a d j ≠ m)
    (early : ∀ j < r, xTerm a d j < b)
    (high : ∀ i < t, b ≤ xTerm a d i → m + L < xTerm a d i) :
    t + descCount a d r + shortDescCount a d t L ≤
      b + 1 + 2 * descCount a d t := by
  let x := xTerm a d
  let B := (Finset.range t).filter (fun i => x (i + 1) < x i)
  let U := (Finset.range t).filter (fun i => ¬ x (i + 1) < x i)
  let E := (Finset.range r).filter (fun i => x (i + 1) < x i)
  let P := U.filter (fun i => x i < b)
  let Q := U.filter (fun i => ¬ x i < b)
  let C := B.filter (fun j => x j - x (j + 1) ≤ L)
  let W := B.filter (fun j => ¬ x j - x (j + 1) ≤ L)
  have ht : B.card + U.card = t := by
    exact (Finset.card_filter_add_card_filter_not (s := Finset.range t)
      (fun i => x (i + 1) < x i)).trans (Finset.card_range t)
  have hu : P.card + Q.card = U.card :=
    Finset.card_filter_add_card_filter_not (s := U) (fun i => x i < b)
  have hb : C.card + W.card = B.card :=
    Finset.card_filter_add_card_filter_not (s := B) (fun j => x j - x (j + 1) ≤ L)
  have hc : C.card = shortDescCount a d t L := by
    simp only [C, B, Finset.filter_filter, shortDescCount, x]
  have hd : Disjoint E P := by
    refine Finset.disjoint_left.mpr ?_
    intro i he hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 (Finset.mem_filter.mp he).2
  have lowSub : (E ∪ P).image x ⊆ Finset.range b := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    apply Finset.mem_range.mpr
    rcases Finset.mem_union.mp hj with he | hp
    · exact early j (Finset.mem_range.mp (Finset.mem_filter.mp he).1)
    · exact (Finset.mem_filter.mp hp).2
  have low := Finset.card_le_card lowSub
  have hx : Function.Injective x := xTerm_inj a d
  rw [Finset.card_image_of_injective _ hx, Finset.card_union_of_disjoint hd,
    Finset.card_range] at low
  let f := fun i : ℕ => (m : ℤ) - x i
  let g := fun j : ℕ => (x (j + 1) : ℤ) - x j
  have hf : Function.Injective f := by
    intro i j hij
    dsimp [f] at hij
    apply hx
    omega
  have highSub : Q.image f ⊆ insert d (W.image g) := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hiU, hbi⟩ := Finset.mem_filter.mp hi
    obtain ⟨hit, hnd⟩ := Finset.mem_filter.mp hiU
    have hi' := Finset.mem_range.mp hit
    have hlarge : m + L < x i := high i hi' (le_of_not_gt hbi)
    have hz : m < x (i + 1) := by omega
    rcases blocked a d i m hnd hm hz with ha | he
    · obtain ⟨j, hj, heq⟩ := (state_mem_iff a d i m d).1.mp ha
      exact (miss j (by omega) heq).elim
    apply Finset.mem_insert.mpr
    rcases (state_mem_iff a d i m (f i)).2.mp he with h | ⟨j, hj, hdiff⟩
    · exact Or.inl h
    change (x (j + 1) : ℤ) - x j = (m : ℤ) - x i at hdiff
    refine Or.inr (Finset.mem_image.mpr ⟨j, ?_, hdiff⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
  have hq := Finset.card_le_card highSub
  rw [Finset.card_image_of_injective _ hf] at hq
  have hins := Finset.card_insert_le d (W.image g)
  have him : (W.image g).card ≤ W.card := Finset.card_image_le
  change t + E.card + shortDescCount a d t L ≤ b + 1 + 2 * B.card
  omega

private lemma prefix_imbalance (m N t : ℕ) (hm : 1 ≤ m)
    (miss : ∀ j ≤ N, xTerm a d j ≠ m) (ht : t ≤ N) :
    t ≤ 2 * descCount a d t + m + 1 := by
  have h := count_bound a d m t 0 m 0 hm (fun j hj => miss j (hj.trans ht))
    (by intro j hj; omega) (by
      intro i hi hle
      have := miss i (by omega)
      omega)
  omega

private lemma exclusion_inequality (m N r L : ℕ) (hm : 1 ≤ m)
    (miss : ∀ j ≤ N, xTerm a d j ≠ m) (_hr : 1 ≤ r) (hrN : r ≤ N)
    (ha : a ≤ L) (hl : 2 * r ≤ L) :
    2 * N + r + 2 * shortDescCount a d N L ≤
      3 * m + 2 * L + 5 + 4 * descCount a d N := by
  have hp := prefix_imbalance a d m N r hm miss hrN
  have hc := count_bound a d m N r (m + L + 1) L hm miss (by
    intro j hj
    have := linear_bound a d j
    omega) (by intro i hi h; omega)
  omega

end

theorem main : H1 → H2 → OMA.R_oeis_a257879_R1.H1 := by
  intro h1 h2 a d m hm
  by_cases hz : m = 0
  · refine ⟨0 + 1, le_rfl, (xTerm_eq_aSeq a d 0).trans ?_⟩
    change a = m
    omega
  obtain ⟨K, hK⟩ := h1 a d
  obtain ⟨k, hk, hs⟩ := h2 a d (max K (max a (m + 2)))
  have hb := hK k (by omega)
  change descCount a d (100 * k) ≤ 53 * k at hb
  change 45 * k ≤ shortDescCount a d (100 * k) (50 * k) at hs
  by_contra h
  have miss : ∀ j ≤ 100 * k, xTerm a d j ≠ m := by
    intro j _ he
    exact h ⟨j + 1, by omega, (xTerm_eq_aSeq a d j).trans he⟩
  have := exclusion_inequality a d m (100 * k) (25 * k) (50 * k) (by omega)
    miss (by omega) (by omega) (by omega) (by omega)
  omega

end OMA.R_oeis_a257879_R1_H1_R1
