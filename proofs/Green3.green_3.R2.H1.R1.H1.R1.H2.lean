import OMAReductions.R_Green3_green_3_R2_H1_R1_H1_R1
import Mathlib

/-! FGY §3 toolbox (Franchi–Gowers–Yip, arXiv:2607.06073), toward Theorem 3.12 (R2.H1.R1.H1).
Discrepancy `d_A([a,b]) = 2|A ∩ [a,b]| - (b - a)`, left/right balanced intervals,
Lemma 3.3, Corollary 3.4(ii), the 'subinterval discrepancy' bound, and Lemma 3.5.
Lean by @vincentkoc, drafted with AI assistance (Grok Bot). -/

open Set MeasureTheory

namespace OMA.Green3Sec3

/-- `d_A([a,b])`. -/
noncomputable def dA (A : Set ℝ) (a b : ℝ) : ℝ := 2 * volume.real (A ∩ Icc a b) - (b - a)

/-- `[a,b]` is left balanced w.r.t. `A` (FGY Def. 3.2, with the convention for `a = b`). -/
def LeftBal (A : Set ℝ) (a b : ℝ) : Prop := a ≤ b ∧ a ∈ A ∧ ∀ x ∈ Icc a b, 0 ≤ dA A a x
/-- `[a,b]` is right balanced w.r.t. `A`. -/
def RightBal (A : Set ℝ) (a b : ℝ) : Prop := a ≤ b ∧ b ∈ A ∧ ∀ x ∈ Icc a b, 0 ≤ dA A x b
variable {A B : Set ℝ}

lemma fin_inter (A : Set ℝ) (a b : ℝ) : volume (A ∩ Icc a b) ≠ ⊤ :=
  ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_right)

lemma vol_split (hA : MeasurableSet A) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    volume.real (A ∩ Icc a c) = volume.real (A ∩ Icc a b) + volume.real (A ∩ Icc b c) := by
  have hu : A ∩ Icc a c = (A ∩ Icc a b) ∪ (A ∩ Icc b c) := by
    rw [← inter_union_distrib_left, Icc_union_Icc_eq_Icc hab hbc]
  have hnull : volume.real ((A ∩ Icc a b) ∩ (A ∩ Icc b c)) = 0 :=
    measureReal_mono_null (s₂ := Icc b b) (fun t ht => ⟨ht.2.2.1, ht.1.2.2⟩)
      (by rw [Real.volume_real_Icc]; simp) measure_Icc_lt_top.ne
  have h := measureReal_union_add_inter₀ (μ := volume) (s := A ∩ Icc a b)
    (hA.inter measurableSet_Icc).nullMeasurableSet (fin_inter A a b) (fin_inter A b c)
  rw [hnull, add_zero] at h
  rw [hu, h]

lemma dA_split (hA : MeasurableSet A) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    dA A a c = dA A a b + dA A b c := by
  unfold dA; rw [vol_split hA hab hbc]; ring

lemma dA_le_len (A : Set ℝ) {a b : ℝ} (hab : a ≤ b) : dA A a b ≤ b - a := by
  unfold dA
  have : volume.real (A ∩ Icc a b) ≤ b - a := by
    calc _ ≤ volume.real (Icc a b) := measureReal_mono inter_subset_right measure_Icc_lt_top.ne
      _ = b - a := by rw [Real.volume_real_Icc, max_eq_left (by linarith)]
  linarith

lemma dA_of_disj {a b : ℝ} (h : A ∩ Icc a b = ∅) : dA A a b = -(b - a) := by
  unfold dA; rw [h]; simp

/-- Two closed sets filling a nondegenerate interval in measure must meet there. -/
lemma inter_nonempty (hA : IsClosed A) (hB : IsClosed B) {c d : ℝ} (hcd : c < d)
    (hAne : (A ∩ Icc c d).Nonempty) (hBne : (B ∩ Icc c d).Nonempty)
    (h : d - c ≤ volume.real (A ∩ Icc c d) + volume.real (B ∩ Icc c d)) :
    (Icc c d ∩ (A ∩ B)).Nonempty := by
  by_contra hE
  rw [not_nonempty_iff_eq_empty] at hE
  have hdisj : Disjoint (A ∩ Icc c d) (B ∩ Icc c d) := by
    rw [Set.disjoint_left]
    intro t htA htB
    have : t ∈ Icc c d ∩ (A ∩ B) := ⟨htA.2, htA.1, htB.1⟩
    rw [hE] at this; exact this
  have hS : volume.real ((A ∩ Icc c d) ∪ (B ∩ Icc c d)) =
      volume.real (A ∩ Icc c d) + volume.real (B ∩ Icc c d) :=
    measureReal_union hdisj (hB.measurableSet.inter measurableSet_Icc) (fin_inter A c d)
      (fin_inter B c d)
  have hcover : Icc c d ⊆ A ∪ B := by
    intro t ht
    by_contra htU
    have hUo : IsOpen (A ∪ B)ᶜ := (hA.union hB).isOpen_compl
    have hne : ((A ∪ B)ᶜ ∩ Ioo c d).Nonempty := by
      have : t ∈ closure (Ioo c d) := by rw [closure_Ioo hcd.ne]; exact ht
      exact mem_closure_iff.mp this _ hUo htU
    have hpos : 0 < volume.real ((A ∪ B)ᶜ ∩ Ioo c d) :=
      ENNReal.toReal_pos ((hUo.inter isOpen_Ioo).measure_ne_zero volume hne)
        (ne_top_of_le_ne_top measure_Icc_lt_top.ne
          (measure_mono (inter_subset_right.trans Ioo_subset_Icc_self)))
    have hsub : (A ∪ B)ᶜ ∩ Ioo c d ⊆ Icc c d \ ((A ∩ Icc c d) ∪ (B ∩ Icc c d)) := by
      rintro y ⟨hyU, hy⟩
      refine ⟨Ioo_subset_Icc_self hy, ?_⟩
      rintro (h1 | h1)
      · exact hyU (Or.inl h1.1)
      · exact hyU (Or.inr h1.1)
    have hdiff := measureReal_sdiff (μ := volume) (s₁ := Icc c d)
      (s₂ := (A ∩ Icc c d) ∪ (B ∩ Icc c d))
      (union_subset inter_subset_right inter_subset_right)
      ((hA.measurableSet.inter measurableSet_Icc).union (hB.measurableSet.inter measurableSet_Icc))
      measure_Icc_lt_top.ne
    have hle := measureReal_mono (μ := volume) hsub
      (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono sdiff_subset))
    rw [hdiff, hS, Real.volume_real_Icc, max_eq_left (by linarith)] at hle
    linarith
  obtain ⟨x, hx⟩ := hAne
  obtain ⟨y, hy⟩ := hBne
  have := (isPreconnected_closed_iff.mp isPreconnected_Icc) A B hA hB hcover ⟨x, hx.2, hx.1⟩
    ⟨y, hy.2, hy.1⟩
  rw [hE] at this
  exact not_nonempty_empty this

/-- Reflection `y ↦ x - y` preserves discrepancy. -/
lemma refl_dA (hB : MeasurableSet B) (x p q : ℝ) :
    dA ((fun y => x - y) ⁻¹' B) p q = dA B (x - q) (x - p) := by
  have hpre : (fun y => x - y) ⁻¹' (B ∩ Icc (x - q) (x - p)) =
      (fun y => x - y) ⁻¹' B ∩ Icc p q := by
    ext y
    simp only [mem_preimage, mem_inter_iff, mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
  unfold dA
  rw [← hpre, (Measure.measurePreserving_sub_left volume x).measureReal_preimage
    (hB.inter measurableSet_Icc).nullMeasurableSet]
  ring

open Pointwise in
lemma empty_of_not {S : Set ℝ} {p q : ℝ} (h : ¬ ∃ t ∈ S, p ≤ t ∧ t ≤ q) : S ∩ Icc p q = ∅ := by
  ext t
  simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
  intro h1 h2 h3
  exact h ⟨t, h1, h2, h3⟩

lemma empty_mono {S : Set ℝ} {p q p' q' : ℝ} (h : S ∩ Icc p q = ∅) (h1 : p ≤ p') (h2 : q' ≤ q) :
    S ∩ Icc p' q' = ∅ := by
  rw [← subset_empty_iff, ← h]
  exact inter_subset_inter_right _ (Icc_subset_Icc h1 h2)

/-- A closed set missing `[p,q]` misses a neighbourhood of it. -/
lemma gap (hA : IsClosed A) {p q : ℝ} (hpq : p ≤ q) (h : A ∩ Icc p q = ∅) :
    ∃ η > 0, A ∩ Icc (p - η) (q + η) = ∅ := by
  obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_cthickening_subset_open hA.isOpen_compl
    (show Icc p q ⊆ Aᶜ from fun t ht htA => by
      have : t ∈ A ∩ Icc p q := ⟨htA, ht⟩
      rw [h] at this; exact this)
  refine ⟨δ, hδ, ?_⟩
  ext t
  simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
  intro htA ht1 ht2
  have hm : t ∈ Metric.cthickening δ (Icc p q) := by
    refine Metric.mem_cthickening_of_dist_le t (max p (min t q)) δ (Icc p q)
      ⟨le_max_left _ _, max_le hpq (min_le_right _ _)⟩ ?_
    rw [Real.dist_eq, abs_le]
    constructor
    · have : max p (min t q) ≤ t + δ := max_le (by linarith) (by linarith [min_le_left t q])
      linarith
    · have : t - δ ≤ min t q := le_min (by linarith) (by linarith)
      linarith [le_max_right p (min t q)]
  exact hsub hm htA

/-- Translation `y ↦ y - x` preserves discrepancy. -/
lemma shift_dA (hA : MeasurableSet A) (x p q : ℝ) :
    dA ((fun y => y - x) ⁻¹' A) p q = dA A (p - x) (q - x) := by
  have hpre : (fun y => y - x) ⁻¹' (A ∩ Icc (p - x) (q - x)) =
      (fun y => y - x) ⁻¹' A ∩ Icc p q := by
    ext y
    simp only [mem_preimage, mem_inter_iff, mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
  unfold dA
  rw [← hpre, (measurePreserving_sub_right volume x).measureReal_preimage
    (hA.inter measurableSet_Icc).nullMeasurableSet]
  ring

/-- `(A + x) ∩ B ∩ [p,q] ≠ ∅` from the discrepancy inequality, both sets meeting `[p,q]`. -/
lemma meet_shift (hA : IsClosed A) (hB : IsClosed B) {p q x : ℝ} (hpq : p ≤ q)
    (hAne : ∃ s ∈ A, p - x ≤ s ∧ s ≤ q - x) (hBne : ∃ t ∈ B, p ≤ t ∧ t ≤ q)
    (h : 0 ≤ dA A (p - x) (q - x) + dA B p q) : ∃ t ∈ B, p ≤ t ∧ t ≤ q ∧ t - x ∈ A := by
  have hA' : IsClosed ((fun y => y - x) ⁻¹' A) := hA.preimage (continuous_id.sub continuous_const)
  obtain ⟨s, hs, h1, h2⟩ := hAne
  obtain ⟨t, ht, h3, h4⟩ := hBne
  rcases eq_or_lt_of_le hpq with hpq' | hpq'
  · refine ⟨t, ht, h3, h4, ?_⟩
    have : t - x = s := by linarith
    rw [this]; exact hs
  · rw [← shift_dA hA.measurableSet] at h
    unfold dA at h
    obtain ⟨y, hy, hyA, hyB⟩ := inter_nonempty hA' hB hpq'
      ⟨s + x, show s + x - x ∈ A by simpa using hs, by linarith, by linarith⟩ ⟨t, ht, h3, h4⟩
      (by linarith)
    exact ⟨y, hyB, hy.1, hy.2, hyA⟩

/-- FGY Lemma 3.8. Here `D` is any upper bound for the discrepancies of `B` (e.g. `d(B)`). -/
theorem lemma_3_8 (hA : IsClosed A) (hB : IsClosed B) {a b c d D : ℝ} (hI : RightBal A a b)
    (hJ : LeftBal B c d) (hD : ∀ p q, p ≤ q → dA B p q ≤ D) (hDI : D ≤ dA A a b) {x : ℝ}
    (hx1 : c - b ≤ x) (hx2 : x ≤ c - b + 2 * volume.real (B ∩ Icc c d)) :
    ∃ u ∈ A ∩ Icc a b, ∃ v ∈ B ∩ Icc c d, v - u = x := by
  have hAm := hA.measurableSet
  have hBm := hB.measurableSet
  have hab := hI.1
  have hcd := hJ.1
  have hIlen := dA_le_len A hab
  have hJD := hD c d hcd
  have hdJ : dA B c d = 2 * volume.real (B ∩ Icc c d) - (d - c) := rfl
  have hxda : x ≤ d - a := by linarith
  have hvol : volume.real (B ∩ Icc c d) ≤ d - c := by
    calc _ ≤ volume.real (Icc c d) := measureReal_mono inter_subset_right measure_Icc_lt_top.ne
      _ = d - c := by rw [Real.volume_real_Icc, max_eq_left (by linarith)]
  rcases le_or_gt x (d - b) with hxdb | hxdb
  · rcases le_or_gt x (c - a) with hxca | hxca
    · have g1 : 0 ≤ dA B c (b + x) := hJ.2.2 _ ⟨by linarith, by linarith⟩
      have g2 : 0 ≤ dA A (c - x) b := hI.2.2 _ ⟨by linarith, by linarith⟩
      have e : b + x - x = b := by ring
      obtain ⟨t, htB, ht1, ht2, htA⟩ := meet_shift hA hB (p := c) (q := b + x) (x := x)
        (by linarith) ⟨b, hI.2.1, by linarith, by linarith⟩ ⟨c, hJ.2.1, le_rfl, by linarith⟩
        (by rw [e]; linarith)
      exact ⟨t - x, ⟨htA, by linarith, by linarith⟩, t, ⟨htB, by linarith, by linarith⟩, by ring⟩
    · have hBK : ∃ t ∈ B, a + x ≤ t ∧ t ≤ b + x := by
        by_contra hne
        obtain ⟨η, hη, hgap⟩ := gap hB (by linarith) (empty_of_not hne)
        have hη' : 0 < min η (a + x - c) := lt_min hη (by linarith)
        have hη'1 : min η (a + x - c) ≤ η := min_le_left _ _
        have hη'2 : min η (a + x - c) ≤ a + x - c := min_le_right _ _
        have hempty' := empty_mono hgap (p' := a + x - min η (a + x - c)) (q' := b + x)
          (by linarith) (by linarith)
        have s1 := dA_split hBm (a := c) (b := a + x - min η (a + x - c)) (c := b + x)
          (by linarith) (by linarith)
        rw [dA_of_disj hempty'] at s1
        have g1 : 0 ≤ dA B c (b + x) := hJ.2.2 _ ⟨by linarith, by linarith⟩
        have g2 := hD c (a + x - min η (a + x - c)) (by linarith)
        linarith
      have g1 : 0 ≤ dA B c (b + x) := hJ.2.2 _ ⟨by linarith, by linarith⟩
      have s1 := dA_split hBm (a := c) (b := a + x) (c := b + x) (by linarith) (by linarith)
      have g2 := hD c (a + x) (by linarith)
      have e1 : a + x - x = a := by ring
      have e2 : b + x - x = b := by ring
      obtain ⟨t, htB, ht1, ht2, htA⟩ := meet_shift hA hB (p := a + x) (q := b + x) (x := x)
        (by linarith) ⟨b, hI.2.1, by linarith, by linarith⟩ hBK (by rw [e1, e2]; linarith)
      exact ⟨t - x, ⟨htA, by linarith, by linarith⟩, t, ⟨htB, by linarith, by linarith⟩, by ring⟩
  · have hB1 : x - d + b ≤ dA B c d := by rw [hdJ]; linarith
    rcases lt_or_ge x (c - a) with hxca | hxca
    · have hAK : ∃ s ∈ A, c - x ≤ s ∧ s ≤ d - x := by
        by_contra hne
        obtain ⟨η, hη, hgap⟩ := gap hA (by linarith) (empty_of_not hne)
        have hη' : 0 < min η (b - (d - x)) := lt_min hη (by linarith)
        have hη'1 : min η (b - (d - x)) ≤ η := min_le_left _ _
        have hη'2 : min η (b - (d - x)) ≤ b - (d - x) := min_le_right _ _
        have hempty' := empty_mono hgap (p' := c - x) (q' := d - x + min η (b - (d - x)))
          (by linarith) (by linarith)
        have s1 := dA_split hAm (a := c - x) (b := d - x + min η (b - (d - x))) (c := b)
          (by linarith) (by linarith)
        rw [dA_of_disj hempty'] at s1
        have g1 : 0 ≤ dA A (c - x) b := hI.2.2 _ ⟨by linarith, by linarith⟩
        have g2 := dA_le_len A (a := d - x + min η (b - (d - x))) (b := b) (by linarith)
        linarith
      have g1 : 0 ≤ dA A (c - x) b := hI.2.2 _ ⟨by linarith, by linarith⟩
      have s1 := dA_split hAm (a := c - x) (b := d - x) (c := b) (by linarith) (by linarith)
      have g2 := dA_le_len A (a := d - x) (b := b) (by linarith)
      obtain ⟨t, htB, ht1, ht2, htA⟩ := meet_shift hA hB (p := c) (q := d) (x := x) hcd hAK
        ⟨c, hJ.2.1, le_rfl, hcd⟩ (by linarith)
      exact ⟨t - x, ⟨htA, by linarith, by linarith⟩, t, ⟨htB, ht1, ht2⟩, by ring⟩
    · have hAK : ∃ s ∈ A, a ≤ s ∧ s ≤ d - x := by
        by_contra hne
        have hempty := empty_of_not hne
        obtain ⟨η, hη, hgap⟩ := gap hA (by linarith) hempty
        have hη' : 0 < min η (b - (d - x)) := lt_min hη (by linarith)
        have hη'1 : min η (b - (d - x)) ≤ η := min_le_left _ _
        have hη'2 : min η (b - (d - x)) ≤ b - (d - x) := min_le_right _ _
        have hempty2 := empty_mono hgap (p' := d - x) (q' := d - x + min η (b - (d - x)))
          (by linarith) (by linarith)
        have s1 := dA_split hAm (a := a) (b := d - x) (c := b) (by linarith) (by linarith)
        have s2 := dA_split hAm (a := d - x) (b := d - x + min η (b - (d - x))) (c := b)
          (by linarith) (by linarith)
        rw [dA_of_disj hempty] at s1
        rw [dA_of_disj hempty2] at s2
        have g2 := dA_le_len A (a := d - x + min η (b - (d - x))) (b := b) (by linarith)
        have s3 := dA_split hBm (a := c) (b := a + x) (c := d) (by linarith) (by linarith)
        have g3 := hD c (a + x) (by linarith)
        have g4 := dA_le_len B (a := a + x) (b := d) (by linarith)
        linarith
      have hBK : ∃ t ∈ B, a + x ≤ t ∧ t ≤ d := by
        by_contra hne
        rcases eq_or_lt_of_le (show c ≤ a + x by linarith) with hc | hc
        · exact hne ⟨c, hJ.2.1, by linarith, hcd⟩
        obtain ⟨η, hη, hgap⟩ := gap hB (by linarith) (empty_of_not hne)
        have hη' : 0 < min η (a + x - c) := lt_min hη (by linarith)
        have hη'1 : min η (a + x - c) ≤ η := min_le_left _ _
        have hη'2 : min η (a + x - c) ≤ a + x - c := min_le_right _ _
        have hempty' := empty_mono hgap (p' := a + x - min η (a + x - c)) (q' := d)
          (by linarith) (by linarith)
        have s1 := dA_split hBm (a := c) (b := a + x - min η (a + x - c)) (c := d)
          (by linarith) (by linarith)
        rw [dA_of_disj hempty'] at s1
        have g := hD c (a + x - min η (a + x - c)) (by linarith)
        linarith
      have s1 := dA_split hAm (a := a) (b := d - x) (c := b) (by linarith) (by linarith)
      have g2 := dA_le_len A (a := d - x) (b := b) (by linarith)
      have s3 := dA_split hBm (a := c) (b := a + x) (c := d) (by linarith) (by linarith)
      have g3 := hD c (a + x) (by linarith)
      have e1 : a + x - x = a := by ring
      obtain ⟨s, hs, hs1, hs2⟩ := hAK
      obtain ⟨t, htB, ht1, ht2, htA⟩ := meet_shift hA hB (p := a + x) (q := d) (x := x)
        (by linarith) ⟨s, hs, by linarith, hs2⟩ hBK (by rw [e1]; linarith)
      exact ⟨t - x, ⟨htA, by linarith, by linarith⟩, t, ⟨htB, by linarith, ht2⟩, by ring⟩

lemma leftBal_refl (hA : MeasurableSet A) {a b : ℝ} (x : ℝ) (h : LeftBal A a b) :
    RightBal ((fun y => x - y) ⁻¹' A) (x - b) (x - a) := by
  refine ⟨by linarith [h.1], ?_, fun z hz => ?_⟩
  · show x - (x - a) ∈ A; rw [sub_sub_cancel]; exact h.2.1
  · rw [refl_dA hA, sub_sub_cancel]; exact h.2.2 _ ⟨by linarith [hz.2], by linarith [hz.1]⟩

open Pointwise in
/-- FGY Corollary 3.9, first assertion. -/
theorem cor_3_9_left (hA : IsClosed A) (hB : IsClosed B) {a b c d D : ℝ} (hI : LeftBal A a b)
    (hJ : LeftBal B c d) (hD : ∀ p q, p ≤ q → dA B p q ≤ D) (hDI : D ≤ dA A a b) :
    Icc (a + c) (a + c + 2 * volume.real (B ∩ Icc c d)) ⊆ (A ∩ Icc a b) + (B ∩ Icc c d) := by
  intro x hx
  have hA' : IsClosed ((fun y => (0 : ℝ) - y) ⁻¹' A) :=
    hA.preimage (continuous_const.sub continuous_id)
  have hI' := leftBal_refl hA.measurableSet 0 hI
  have hd' : dA ((fun y => (0 : ℝ) - y) ⁻¹' A) (0 - b) (0 - a) = dA A a b := by
    rw [refl_dA hA.measurableSet, sub_sub_cancel, sub_sub_cancel]
  obtain ⟨u, ⟨huA, hu1, hu2⟩, v, hvB, huv⟩ := lemma_3_8 hA' hB hI' hJ hD (by rw [hd']; exact hDI)
    (x := x) (by linarith [hx.1]) (by linarith [hx.2])
  exact Set.mem_add.mpr ⟨0 - u, ⟨huA, by linarith, by linarith⟩, v, hvB, by linarith⟩

open Pointwise in
lemma dA_ge (A : Set ℝ) {a b : ℝ} : -(b - a) ≤ dA A a b := by
  unfold dA
  have := measureReal_nonneg (μ := volume) (s := A ∩ Icc a b)
  linarith

/-- Local structure of a finite union of closed intervals just to the right of a point. -/
lemma local_struct (s : Finset (ℝ × ℝ)) (M : ℝ) : ∃ ε > 0,
    Ioo M (M + ε) ⊆ (⋃ p ∈ s, Icc p.1 p.2) ∨ (⋃ p ∈ s, Icc p.1 p.2) ∩ Ioo M (M + ε) = ∅ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, Or.inr (by simp)⟩
  | insert p s hp ih =>
    obtain ⟨ε, hε, h⟩ := ih
    have hloc : ∃ δ > 0, Ioo M (M + δ) ⊆ Icc p.1 p.2 ∨ Icc p.1 p.2 ∩ Ioo M (M + δ) = ∅ := by
      by_cases h1 : p.1 ≤ M ∧ M < p.2
      · exact ⟨p.2 - M, by linarith [h1.2],
          Or.inl fun t ht => ⟨by linarith [ht.1, h1.1], by linarith [ht.2]⟩⟩
      · by_cases h2 : M < p.1
        · refine ⟨p.1 - M, by linarith, Or.inr ?_⟩
          ext t
          simp only [mem_inter_iff, mem_Icc, mem_Ioo, mem_empty_iff_false, iff_false]
          rintro ⟨⟨h3, _⟩, _, h4⟩
          linarith
        · refine ⟨1, one_pos, Or.inr ?_⟩
          ext t
          simp only [mem_inter_iff, mem_Icc, mem_Ioo, mem_empty_iff_false, iff_false]
          rintro ⟨⟨h3, h5⟩, h6, _⟩
          have h2' : p.1 ≤ M := not_lt.mp h2
          have : p.2 ≤ M := by
            by_contra h7
            exact h1 ⟨h2', not_le.mp h7⟩
          linarith
    obtain ⟨δ, hδ, h'⟩ := hloc
    refine ⟨min ε δ, lt_min hε hδ, ?_⟩
    have hsub1 : Ioo M (M + min ε δ) ⊆ Ioo M (M + ε) :=
      Ioo_subset_Ioo le_rfl (by linarith [min_le_left ε δ])
    have hsub2 : Ioo M (M + min ε δ) ⊆ Ioo M (M + δ) :=
      Ioo_subset_Ioo le_rfl (by linarith [min_le_right ε δ])
    rw [Finset.set_biUnion_insert]
    rcases h' with h' | h'
    · exact Or.inl ((hsub2.trans h').trans subset_union_left)
    · rcases h with h | h
      · exact Or.inl ((hsub1.trans h).trans subset_union_right)
      · right
        rw [union_inter_distrib_right]
        rw [← subset_empty_iff] at h h' ⊢
        exact union_subset ((inter_subset_inter_right _ hsub2).trans h')
          ((inter_subset_inter_right _ hsub1).trans h)

/-- Existence of the maximal left-balanced interval starting at a point of `A`. -/
lemma exists_maxLB (hA : MeasurableSet A) (hfin : volume A ≠ ⊤) {c : ℝ} (hc : c ∈ A) :
    ∃ M, LeftBal A c M ∧ ∀ y, LeftBal A c y → y ≤ M := by
  set S := {y | LeftBal A c y} with hSdef
  have hcS : c ∈ S := ⟨le_rfl, hc, fun x hx => by
    have : x = c := le_antisymm hx.2 hx.1
    rw [this]
    have := dA_ge A (a := c) (b := c)
    linarith⟩
  have hbdd : BddAbove S := ⟨c + 2 * volume.real A, fun y hy => by
    have h1 := hy.2.2 y ⟨hy.1, le_rfl⟩
    unfold dA at h1
    have := measureReal_mono (μ := volume) (inter_subset_left : A ∩ Icc c y ⊆ A) hfin
    linarith⟩
  refine ⟨sSup S, ⟨le_csSup hbdd hcS, hc, fun x hx => ?_⟩, fun y hy => le_csSup hbdd hy⟩
  rcases eq_or_lt_of_le hx.2 with hxM | hxM
  · rw [hxM]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨y, hyS, hy⟩ := exists_lt_of_lt_csSup ⟨c, hcS⟩ (show sSup S - ε < sSup S by linarith)
    have hyM : y ≤ sSup S := le_csSup hbdd hyS
    have h1 := hyS.2.2 y ⟨hyS.1, le_rfl⟩
    have h2 := dA_split hA hyS.1 hyM
    have h3 := dA_ge A (a := y) (b := sSup S)
    linarith
  · obtain ⟨y, hyS, hy⟩ := exists_lt_of_lt_csSup ⟨c, hcS⟩ hxM
    exact hyS.2.2 x ⟨hx.1, hy.le⟩

/-- The next left-balanced block starts beyond `c + 2|A ∩ [c, M]|` (proof of FGY Cor. 3.11). -/
lemma gap_next (hA : MeasurableSet A) {c M c' d' : ℝ} (hJ : LeftBal A c M)
    (hmax : ∀ y, LeftBal A c y → y ≤ M) (hc' : M < c') (hJ' : LeftBal A c' d') :
    c + 2 * volume.real (A ∩ Icc c M) < c' := by
  by_contra hcon
  have hcon' : c' ≤ c + 2 * volume.real (A ∩ Icc c M) := not_lt.mp hcon
  have hcM := hJ.1
  have hmid : ∀ x, M ≤ x → x ≤ c' → 0 ≤ dA A c x := fun x h1 h2 => by
    have := measureReal_mono (μ := volume)
      (inter_subset_inter_right A (Icc_subset_Icc le_rfl h1) : A ∩ Icc c M ⊆ A ∩ Icc c x)
      (fin_inter A c x)
    unfold dA; linarith
  have hLB : LeftBal A c d' := ⟨by linarith [hJ'.1], hJ.2.1, fun x hx => by
    rcases le_total x M with h | h
    · exact hJ.2.2 x ⟨hx.1, h⟩
    · rcases le_total x c' with h' | h'
      · exact hmid x h h'
      · rw [dA_split hA (by linarith : c ≤ c') h']
        have := hmid c' hc'.le le_rfl
        have := hJ'.2.2 x ⟨h', hx.2⟩
        linarith⟩
  have := hmax d' hLB
  linarith [hJ'.1]

open Pointwise in
lemma neg_union (s : Finset (ℝ × ℝ)) : (fun y => (0 : ℝ) - y) ⁻¹' (⋃ p ∈ s, Icc p.1 p.2) =
    ⋃ p ∈ s.image (fun p => (-p.2, -p.1)), Icc p.1 p.2 := by
  classical
  ext y
  simp only [mem_preimage, mem_iUnion, mem_Icc, exists_prop, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    exact ⟨(-p.2, -p.1), ⟨p, hp, rfl⟩, by dsimp only; linarith, by dsimp only; linarith⟩
  · rintro ⟨q, ⟨p, hp, rfl⟩, h1, h2⟩
    dsimp only at h1 h2
    exact ⟨p, hp, by linarith, by linarith⟩

open Pointwise in
/-! ### Toward Theorem 3.12 -/

/-- Finite union of closed intervals indexed by `s`. -/
def U (s : Finset (ℝ × ℝ)) : Set ℝ := ⋃ p ∈ s, Icc p.1 p.2

lemma U_compact (s : Finset (ℝ × ℝ)) : IsCompact (U s) :=
  s.isCompact_biUnion fun p _ => isCompact_Icc

/-- The discrepancy `d(X) = sup_{a ≤ b} d_X([a,b])`, written as in the reduction. -/
noncomputable def dsup (X : Set ℝ) : ℝ :=
  sSup {t | ∃ a b : ℝ, a ≤ b ∧ t = 2 * volume.real (X ∩ Icc a b) - (b - a)}

lemma dsup_bdd {X : Set ℝ} (hX : volume X ≠ ⊤) :
    BddAbove {t | ∃ a b : ℝ, a ≤ b ∧ t = 2 * volume.real (X ∩ Icc a b) - (b - a)} :=
  ⟨2 * volume.real X, by
    rintro t ⟨a, b, hab, rfl⟩
    have := measureReal_mono (μ := volume) (inter_subset_left : X ∩ Icc a b ⊆ X) hX
    linarith⟩

lemma dA_le_dsup {X : Set ℝ} (hX : volume X ≠ ⊤) {p q : ℝ} (hpq : p ≤ q) : dA X p q ≤ dsup X :=
  le_csSup (dsup_bdd hX) ⟨p, q, hpq, rfl⟩

lemma dsup_le {X : Set ℝ} {C : ℝ} (h : ∀ p q, p ≤ q → dA X p q ≤ C) : dsup X ≤ C :=
  csSup_le ⟨_, 0, 0, le_rfl, rfl⟩ (by rintro t ⟨a, b, hab, rfl⟩; exact h a b hab)

lemma g_lip {X : Set ℝ} (hX : MeasurableSet X) {x0 a b : ℝ} (ha : x0 ≤ a) (hab : a ≤ b) :
    |dA X x0 b - dA X x0 a| ≤ b - a := by
  rw [dA_split hX ha hab, abs_le]
  have := dA_le_len X hab
  have := dA_ge X (a := a) (b := b)
  constructor <;> linarith

lemma exists_GL {X : Set ℝ} (hX : MeasurableSet X) {x0 M : ℝ} (h : x0 ≤ M) :
    ∃ e ∈ Icc x0 M, ∀ x ∈ Icc x0 M, dA X x0 x ≤ dA X x0 e := by
  have hc : ContinuousOn (fun x => dA X x0 x) (Icc x0 M) := by
    rw [Metric.continuousOn_iff]
    intro b hb ε hε
    refine ⟨ε, hε, fun a ha hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    rcases le_total a b with hab | hab
    · have := g_lip hX ha.1 hab
      rw [abs_sub_comm]
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hd
      linarith
    · have := g_lip hX hb.1 hab
      rw [abs_of_nonneg (by linarith)] at hd
      linarith
  obtain ⟨e, he, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h) hc
  exact ⟨e, he, fun x hx => hmax hx⟩

lemma leftBal_mono {X : Set ℝ} {c M e : ℝ} (h : LeftBal X c M) (hce : c ≤ e) (heM : e ≤ M) :
    LeftBal X c e := ⟨hce, h.2.1, fun x hx => h.2.2 x ⟨hx.1, hx.2.trans heM⟩⟩

lemma maxLB_gap (s : Finset (ℝ × ℝ)) {c M : ℝ} (hJ : LeftBal (U s) c M)
    (hmax : ∀ y, LeftBal (U s) c y → y ≤ M) : ∃ ε > 0, U s ∩ Ioo M (M + ε) = ∅ := by
  have hm : MeasurableSet (U s) := (U_compact s).isClosed.measurableSet
  obtain ⟨ε, hε, hloc⟩ := local_struct s M
  refine ⟨ε, hε, ?_⟩
  rcases hloc with hloc | hloc
  · exfalso
    have hLB : LeftBal (U s) c (M + ε / 2) := ⟨by linarith [hJ.1], hJ.2.1, fun x hx => by
      rcases le_total x M with h | h
      · exact hJ.2.2 x ⟨hx.1, h⟩
      · rw [dA_split hm hJ.1 h]
        have h1 := hJ.2.2 M ⟨hJ.1, le_rfl⟩
        have h2 : x - M ≤ volume.real (U s ∩ Icc M x) := by
          calc x - M = volume.real (Ioo M x) := by
                rw [Real.volume_real_Ioo, max_eq_left (by linarith)]
            _ ≤ _ := by
              refine measureReal_mono ?_ (fin_inter (U s) M x)
              intro t ht
              exact ⟨hloc ⟨ht.1, by linarith [ht.2, hx.2]⟩, ht.1.le, ht.2.le⟩
        unfold dA at h1 ⊢
        linarith⟩
    have := hmax _ hLB
    linarith
  · exact hloc

lemma split_after (s : Finset (ℝ × ℝ)) {c M ε : ℝ} (hε : 0 < ε) (hcM : c ≤ M) (hc : c ∈ U s)
    (hcmin : ∀ t ∈ U s, c ≤ t) (hgap : U s ∩ Ioo M (M + ε) = ∅) :
    U (s.filter (fun p => M < p.1)) ⊆ U s ∧
    (∀ t ∈ U (s.filter (fun p => M < p.1)), M + ε ≤ t) ∧
    U s ⊆ (U s ∩ Icc c M) ∪ U (s.filter (fun p => M < p.1)) ∧
    (s.filter (fun p => M < p.1)).card < s.card := by
  classical
  refine ⟨biUnion_subset_biUnion_left (Finset.coe_subset.mpr (Finset.filter_subset _ _)),
    ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨p, hp, htp⟩ := mem_iUnion₂.mp ht
    obtain ⟨hp, hMp⟩ := Finset.mem_filter.mp hp
    have : M + ε ≤ p.1 := by
      by_contra h
      have hpB : p.1 ∈ U s := mem_biUnion hp ⟨le_rfl, htp.1.trans htp.2⟩
      have : p.1 ∈ U s ∩ Ioo M (M + ε) := ⟨hpB, hMp, not_le.mp h⟩
      rw [hgap] at this; exact this
    linarith [htp.1]
  · intro t ht
    obtain ⟨p, hp, htp⟩ := mem_iUnion₂.mp ht
    by_cases hMp : M < p.1
    · right
      exact mem_biUnion (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp, hMp⟩)) htp
    · left
      refine ⟨ht, hcmin t ht, ?_⟩
      by_contra htM
      have htM' : M < t := not_le.mp htM
      have hu : min t (M + ε / 2) ∈ U s ∩ Ioo M (M + ε) :=
        ⟨mem_biUnion hp ⟨by linarith [not_lt.mp hMp, lt_min htM' (by linarith : M < M + ε / 2)],
          (min_le_left _ _).trans htp.2⟩,
          lt_min htM' (by linarith), by linarith [min_le_right t (M + ε / 2)]⟩
      rw [hgap] at hu; exact hu
  · obtain ⟨p, hp, hcp⟩ := mem_iUnion₂.mp hc
    have hss : s.filter (fun p => M < p.1) ⊂ s := Finset.filter_ssubset.mpr ⟨p, hp,
      fun h => by have h' : M < p.1 := h; linarith [hcp.1]⟩
    exact Finset.card_lt_card hss

open Pointwise in
open Pointwise in
lemma neg_neg_set (X : Set ℝ) : (fun y => (0 : ℝ) - y) ⁻¹' ((fun y => (0 : ℝ) - y) ⁻¹' X) = X := by
  ext y; simp

lemma dsup_neg {X : Set ℝ} (hX : MeasurableSet X) :
    dsup ((fun y => (0 : ℝ) - y) ⁻¹' X) = dsup X := by
  unfold dsup
  congr 1
  ext t
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨0 - b, 0 - a, by linarith, refl_dA hX 0 a b⟩
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨0 - b, 0 - a, by linarith, ?_⟩
    have := refl_dA hX 0 (0 - b) (0 - a)
    rw [sub_sub_cancel, sub_sub_cancel] at this
    exact this.symm

lemma vol_neg {X : Set ℝ} (hX : MeasurableSet X) :
    volume.real ((fun y => (0 : ℝ) - y) ⁻¹' X) = volume.real X :=
  (Measure.measurePreserving_sub_left volume (0 : ℝ)).measureReal_preimage hX.nullMeasurableSet

lemma sInf_neg {X : Set ℝ} (hX : IsCompact X) (hne : X.Nonempty) :
    sInf ((fun y => (0 : ℝ) - y) ⁻¹' X) = -sSup X :=
  IsLeast.csInf_eq ⟨show 0 - -sSup X ∈ X by simpa using hX.sSup_mem hne,
    fun y hy => by have := le_csSup hX.bddAbove (show 0 - y ∈ X from hy); linarith⟩

open Pointwise in
lemma add_neg_set (X Y : Set ℝ) : (fun y => (0 : ℝ) - y) ⁻¹' (X + Y) =
    (fun y => (0 : ℝ) - y) ⁻¹' X + (fun y => (0 : ℝ) - y) ⁻¹' Y := by
  ext y
  simp only [mem_preimage, Set.mem_add]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    exact ⟨0 - u, by simpa using hu, 0 - v, by simpa using hv, by linarith⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    exact ⟨0 - u, hu, 0 - v, hv, by linarith⟩

/-- A left block of the reflected set gives a right block of the set. -/
lemma right_of_refl {X : Set ℝ} (hX : IsCompact X) (hne : X.Nonempty) {e : ℝ}
    (h : LeftBal ((fun y => (0 : ℝ) - y) ⁻¹' X) (sInf ((fun y => (0 : ℝ) - y) ⁻¹' X)) e) :
    RightBal X (0 - e) (sSup X) ∧
    dA X (0 - e) (sSup X) =
      dA ((fun y => (0 : ℝ) - y) ⁻¹' X) (sInf ((fun y => (0 : ℝ) - y) ⁻¹' X)) e := by
  have hm := hX.isClosed.measurableSet
  have hXm : MeasurableSet ((fun y => (0 : ℝ) - y) ⁻¹' X) :=
    measurableSet_preimage (measurable_const.sub measurable_id) hm
  have h1 := leftBal_refl hXm 0 h
  rw [neg_neg_set, sInf_neg hX hne, show (0 : ℝ) - -sSup X = sSup X by ring] at h1
  refine ⟨h1, ?_⟩
  rw [refl_dA hm, sInf_neg hX hne, show (0 : ℝ) - -sSup X = sSup X by ring]

lemma GLdata (s : Finset (ℝ × ℝ)) (hne : (U s).Nonempty) :
    ∃ M e, LeftBal (U s) (sInf (U s)) M ∧ (∀ y, LeftBal (U s) (sInf (U s)) y → y ≤ M) ∧
      e ∈ Icc (sInf (U s)) M ∧
      ∀ x ∈ Icc (sInf (U s)) M, dA (U s) (sInf (U s)) x ≤ dA (U s) (sInf (U s)) e := by
  have hc := U_compact s
  have hm := hc.isClosed.measurableSet
  obtain ⟨M, hJ, hmax⟩ := exists_maxLB hm hc.measure_lt_top.ne (hc.sInf_mem hne)
  obtain ⟨e, he, hg⟩ := exists_GL hm hJ.1
  exact ⟨M, e, hJ, hmax, he, hg⟩

open Pointwise in
open Pointwise in
lemma case2_step (sA sB : Finset (ℝ × ℝ)) (hAne : (U sA).Nonempty) (hBne : (U sB).Nonempty)
    (hδ : dsup (U sA) = dsup (U sB)) {e M g : ℝ}
    (hIA : LeftBal (U sA) (sInf (U sA)) e) (hIAg : g ≤ dA (U sA) (sInf (U sA)) e)
    (hJ : LeftBal (U sB) (sInf (U sB)) M) (hmax : ∀ y, LeftBal (U sB) (sInf (U sB)) y → y ≤ M)
    (hg : ∀ x ∈ Icc (sInf (U sB)) M, dA (U sB) (sInf (U sB)) x ≤ g) (hgδ : g < dsup (U sB)) :
    ∃ u v : Finset (ℝ × ℝ),
      u.card + v.card < sA.card + sB.card ∧ (U u).Nonempty ∧ (U v).Nonempty ∧
      dsup (U u) = dsup (U sA) ∧ dsup (U v) = dsup (U sB) ∧
      U u + U v ⊆ U sA + U sB ∧
      ∃ l r : ℝ, l ≤ r ∧ Icc l r ⊆ U sA + U sB ∧ Disjoint (Icc l r) (U u + U v) ∧
        2 * (volume.real (U sA) + volume.real (U sB) - volume.real (U u) - volume.real (U v)) ≤ r - l := by
  have hAc := U_compact sA
  have hBc := U_compact sB
  have hBm : MeasurableSet (U sB) := hBc.isClosed.measurableSet
  have hBfin : volume (U sB) ≠ ⊤ := hBc.measure_lt_top.ne
  set A := U sA with hAdef
  set B := U sB with hBdef
  set a0 := sInf A with ha0
  set b0 := sInf B with hb0
  have hb0B : b0 ∈ B := hBc.sInf_mem hBne
  have hBmin : ∀ t ∈ B, b0 ≤ t := fun t ht => csInf_le hBc.bddBelow ht
  have hb1B : sSup B ∈ B := hBc.sSup_mem hBne
  have hBmax : ∀ t ∈ B, t ≤ sSup B := fun t ht => le_csSup hBc.bddAbove ht
  have hAmin : ∀ t ∈ A, a0 ≤ t := fun t ht => csInf_le hAc.bddBelow ht
  have hg0 : 0 ≤ g := le_trans (by have := dA_ge B (a := b0) (b := b0); linarith)
    (hg b0 ⟨le_rfl, hJ.1⟩)
  -- discrepancies of `B ∩ J` are at most `g`
  have hdBJ : ∀ p q, p ≤ q → dA (B ∩ Icc b0 M) p q ≤ g := by
    intro p q hpq
    have hset : (B ∩ Icc b0 M) ∩ Icc p q = B ∩ Icc (max b0 p) (min M q) := by
      rw [inter_assoc, Icc_inter_Icc]
    rcases le_or_gt (max b0 p) (min M q) with h | h
    · have s1 := dA_split hBm (a := b0) (b := max b0 p) (c := min M q) (le_max_left _ _) h
      have g1 := hJ.2.2 (max b0 p) ⟨le_max_left _ _, h.trans (min_le_left _ _)⟩
      have g2 := hg (min M q) ⟨(le_max_left _ _).trans h, min_le_left _ _⟩
      have hl : dA (B ∩ Icc b0 M) p q ≤ dA B (max b0 p) (min M q) := by
        unfold dA; rw [hset]; linarith [le_max_right b0 p, min_le_right M q]
      linarith
    · unfold dA
      rw [hset, Icc_eq_empty (not_le.mpr h), inter_empty]
      simp only [measureReal_empty, mul_zero]
      linarith
  have hBJcl : IsClosed (B ∩ Icc b0 M) := hBc.isClosed.inter isClosed_Icc
  have hLBJ : LeftBal (B ∩ Icc b0 M) b0 M := ⟨hJ.1, ⟨hb0B, le_rfl, hJ.1⟩, fun x hx => by
    have h1 : dA (B ∩ Icc b0 M) b0 x = dA B b0 x := by
      unfold dA; rw [inter_assoc, Icc_inter_Icc, max_self, min_eq_right hx.2]
    rw [h1]; exact hJ.2.2 x hx⟩
  have hK := cor_3_9_left hAc.isClosed hBJcl hIA hLBJ hdBJ hIAg
  rw [inter_assoc, inter_self] at hK
  -- `B` is not contained in `J`
  have hMb1 : M < sSup B := by
    by_contra h
    have h' : sSup B ≤ M := not_lt.mp h
    have hBJ : B ∩ Icc b0 M = B :=
      inter_eq_left.mpr fun t ht => ⟨hBmin t ht, (hBmax t ht).trans h'⟩
    have : dsup B ≤ g := dsup_le fun p q hpq => by
      have := hdBJ p q hpq; rwa [hBJ] at this
    linarith
  obtain ⟨ε, hε, hgap⟩ := maxLB_gap sB hJ hmax
  obtain ⟨h2sub, h2far, hsplit, hcard⟩ := split_after sB hε hJ.1 hb0B hBmin hgap
  set s₂ := sB.filter (fun p => M < p.1) with hs₂
  set B₂ := U s₂ with hB₂
  have hB₂c := U_compact s₂
  have hB₂fin : volume B₂ ≠ ⊤ := hB₂c.measure_lt_top.ne
  have hb1B₂ : sSup B ∈ B₂ := by
    rcases hsplit hb1B with h | h
    · linarith [h.2.2]
    · exact h
  have hne₂ : B₂.Nonempty := ⟨_, hb1B₂⟩
  have hc₂B₂ : sInf B₂ ∈ B₂ := hB₂c.sInf_mem hne₂
  set c₂ := sInf B₂ with hc₂
  have hc₂far : M + ε ≤ c₂ := h2far _ hc₂B₂
  have hB₂min : ∀ t ∈ B₂, c₂ ≤ t := fun t ht => csInf_le hB₂c.bddBelow ht
  have hgapn := gap_next hBm hJ hmax (c' := c₂) (d' := c₂) (by linarith)
    ⟨le_rfl, h2sub hc₂B₂, fun x hx => by
      have : x = c₂ := le_antisymm hx.2 hx.1
      rw [this]; have := dA_ge B (a := c₂) (b := c₂); linarith⟩
  have F1 : ∀ t ∈ B, t ≤ M ∨ c₂ ≤ t := fun t ht =>
    (hsplit ht).elim (fun h => Or.inl h.2.2) (fun h => Or.inr (hB₂min t h))
  have F4 : ∀ p q, M < p → B ∩ Icc p q = B₂ ∩ Icc p q := by
    intro p q hMp
    ext t
    constructor
    · rintro ⟨ht, htI⟩
      rcases hsplit ht with h | h
      · linarith [h.2.2, htI.1]
      · exact ⟨h, htI⟩
    · rintro ⟨ht, htI⟩
      exact ⟨h2sub ht, htI⟩
  have F3 : ∀ u v, M ≤ u → v ≤ c₂ → volume.real (B ∩ Icc u v) = 0 := by
    intro u v hu hv
    have hnull : volume.real (Icc M M ∪ Icc c₂ c₂) = 0 := by
      refine le_antisymm ((measureReal_union_le _ _).trans ?_) measureReal_nonneg
      rw [Real.volume_real_Icc, Real.volume_real_Icc]
      simp
    refine measureReal_mono_null ?_ hnull
      (measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne
    intro t ht
    rcases F1 t ht.1 with h | h
    · exact Or.inl ⟨by linarith [ht.2.1], h⟩
    · exact Or.inr ⟨h, by linarith [ht.2.2]⟩
  have hmono : ∀ p q, volume.real (B₂ ∩ Icc p q) ≤ volume.real (B ∩ Icc p q) := fun p q =>
    measureReal_mono (inter_subset_inter_left _ h2sub) (fin_inter B p q)
  -- `d(B₂) = d(B)`
  have hδ₂ : dsup B₂ = dsup B := by
    apply le_antisymm
    · exact dsup_le fun p q hpq => by
        have := dA_le_dsup hBfin hpq; have := hmono p q; unfold dA at *; linarith
    · by_contra hlt
      have hlt' : dsup B₂ < dsup B := not_le.mp hlt
      have hgM : dA B b0 M ≤ g := hg M ⟨hJ.1, le_rfl⟩
      have hgapM : dA B b0 M < c₂ - M := by unfold dA; linarith
      have hmain : ∀ p q, b0 ≤ p → p ≤ q → dA B p q ≤ max g (dsup B₂) := by
        intro p q hp hpq
        have hgm : g ≤ max g (dsup B₂) := le_max_left _ _
        have h2m : dsup B₂ ≤ max g (dsup B₂) := le_max_right _ _
        rcases le_or_gt p M with hpM | hpM
        · have gp := hJ.2.2 p ⟨hp, hpM⟩
          rcases le_or_gt q M with hqM | hqM
          · have s1 := dA_split hBm hp hpq
            have := hg q ⟨hp.trans hpq, hqM⟩
            linarith
          · have s1 := dA_split hBm hp hpM
            have s2 := dA_split hBm hpM hqM.le
            rcases le_or_gt q c₂ with hqc | hqc
            · have h0 := F3 M q le_rfl hqc
              have : dA B M q = -(q - M) := by unfold dA; rw [h0]; ring
              linarith
            · have s3 := dA_split hBm (a := M) (b := c₂) (c := q) (by linarith) hqc.le
              have h0 := F3 M c₂ le_rfl le_rfl
              have hMc : dA B M c₂ = -(c₂ - M) := by unfold dA; rw [h0]; ring
              have hcq : dA B c₂ q = dA B₂ c₂ q := by
                unfold dA; rw [F4 c₂ q (by linarith)]
              have := dA_le_dsup hB₂fin hqc.le
              linarith
        · have : dA B p q = dA B₂ p q := by unfold dA; rw [F4 p q hpM]
          have := dA_le_dsup hB₂fin hpq
          linarith
      have hall : dsup B ≤ max g (dsup B₂) := dsup_le fun p q hpq => by
        rcases le_or_gt b0 p with hp | hp
        · exact hmain p q hp hpq
        · have hnull : volume.real (B ∩ Icc p b0) ≤ 0 := by
            refine le_of_eq (measureReal_mono_null (s₂ := Icc b0 b0) ?_
              (by rw [Real.volume_real_Icc]; simp) measure_Icc_lt_top.ne)
            intro t ht
            exact ⟨hBmin t ht.1, ht.2.2⟩
          have hm0 : 0 ≤ max g (dsup B₂) := hg0.trans (le_max_left _ _)
          rcases le_or_gt b0 q with hq | hq
          · have s1 := dA_split hBm hp.le hq
            have := hmain b0 q le_rfl hq
            have : dA B p b0 ≤ 0 := by unfold dA; linarith
            linarith
          · have : volume.real (B ∩ Icc p q) ≤ 0 :=
              le_trans (measureReal_mono (inter_subset_inter_right _ (Icc_subset_Icc le_rfl hq.le))
                (fin_inter B p b0)) hnull
            unfold dA; linarith
      have := max_lt hgδ hlt'
      linarith
  have hdisjB : Disjoint (B ∩ Icc b0 M) B₂ := Set.disjoint_left.mpr fun t h1 h2 => by
    linarith [h1.2.2, h2far t h2]
  have hBeq : B = (B ∩ Icc b0 M) ∪ B₂ :=
    Subset.antisymm hsplit (union_subset inter_subset_left h2sub)
  have hvolB : volume.real B = volume.real (B ∩ Icc b0 M) + volume.real B₂ := by
    conv_lhs => rw [hBeq]
    exact measureReal_union hdisjB hB₂c.isClosed.measurableSet (fin_inter B b0 M) hB₂fin
  set K := Icc (a0 + b0) (a0 + b0 + 2 * volume.real (B ∩ Icc b0 M)) with hKdef
  have hdisjK : Disjoint K (A + B₂) := Set.disjoint_left.mpr fun t h1 h2 => by
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp h2
    linarith [h1.2, hAmin u hu, hB₂min v hv]
  have hKsub : K ⊆ A + B := hK.trans (Set.add_subset_add inter_subset_left inter_subset_left)
  have hvJ : 0 ≤ volume.real (B ∩ Icc b0 M) := measureReal_nonneg
  refine ⟨sA, s₂, by omega, hAne, hne₂, rfl, hδ₂, Set.add_subset_add_left h2sub,
    a0 + b0, a0 + b0 + 2 * volume.real (B ∩ Icc b0 M), by linarith, hKsub, hdisjK, ?_⟩
  change 2 * (volume.real A + volume.real B - volume.real A - volume.real B₂) ≤ _
  linarith

open Pointwise in
lemma step_h2 : OMA.R_Green3_green_3_R2_H1_R1_H1_R1.H2 := by
  classical
  unfold OMA.R_Green3_green_3_R2_H1_R1_H1_R1.H2
  dsimp only
  intro sA sB hA hB hδ hno
  change (U sA).Nonempty at hA
  change (U sB).Nonempty at hB
  change dsup (U sA) = dsup (U sB) at hδ
  have hAc := U_compact sA
  have hBc := U_compact sB
  have hAm := hAc.isClosed.measurableSet
  have hBm := hBc.isClosed.measurableSet
  set tA := sA.image (fun p => (-p.2, -p.1)) with htA
  set tB := sB.image (fun p => (-p.2, -p.1)) with htB
  have hUA : U tA = (fun y => (0 : ℝ) - y) ⁻¹' U sA := (neg_union sA).symm
  have hUB : U tB = (fun y => (0 : ℝ) - y) ⁻¹' U sB := (neg_union sB).symm
  have hcA : tA.card ≤ sA.card := Finset.card_image_le
  have hcB : tB.card ≤ sB.card := Finset.card_image_le
  have hA' : (U tA).Nonempty := by
    obtain ⟨x, hx⟩ := hA
    exact ⟨0 - x, by rw [hUA]; show 0 - (0 - x) ∈ U sA; simpa using hx⟩
  have hB' : (U tB).Nonempty := by
    obtain ⟨x, hx⟩ := hB
    exact ⟨0 - x, by rw [hUB]; show 0 - (0 - x) ∈ U sB; simpa using hx⟩
  have hdA' : dsup (U tA) = dsup (U sA) := by rw [hUA, dsup_neg hAm]
  have hdB' : dsup (U tB) = dsup (U sB) := by rw [hUB, dsup_neg hBm]
  have hvA' : volume.real (U tA) = volume.real (U sA) := by rw [hUA, vol_neg hAm]
  have hvB' : volume.real (U tB) = volume.real (U sB) := by rw [hUB, vol_neg hBm]
  obtain ⟨MA, eA, hJA, hmaxA, heA, hgA⟩ := GLdata sA hA
  obtain ⟨MB, eB, hJB, hmaxB, heB, hgB⟩ := GLdata sB hB
  obtain ⟨MA', eA', hJA', hmaxA', heA', hgA'⟩ := GLdata tA hA'
  obtain ⟨MB', eB', hJB', hmaxB', heB', hgB'⟩ := GLdata tB hB'
  have hlA := leftBal_mono hJA heA.1 heA.2
  have hlB := leftBal_mono hJB heB.1 heB.2
  have hlA' := leftBal_mono hJA' heA'.1 heA'.2
  have hlB' := leftBal_mono hJB' heB'.1 heB'.2
  have hlB'' : LeftBal ((fun y => (0 : ℝ) - y) ⁻¹' U sB)
      (sInf ((fun y => (0 : ℝ) - y) ⁻¹' U sB)) eB' := by rw [← hUB]; exact hlB'
  obtain ⟨hrB, hrBv⟩ := right_of_refl hBc hB hlB''
  rw [← hUB] at hrBv
  set δ := dsup (U sB) with hδdef
  set gA := dA (U sA) (sInf (U sA)) eA
  set gB := dA (U sB) (sInf (U sB)) eB
  set gA' := dA (U tA) (sInf (U tA)) eA'
  set gB' := dA (U tB) (sInf (U tB)) eB'
  have hnot1a : ¬ (δ ≤ gA ∧ δ ≤ gB') := by
    rintro ⟨h1, h2⟩
    have hgAle : gA ≤ dsup (U sA) := dA_le_dsup hAc.measure_lt_top.ne hlA.1
    have hgB'le : gB' ≤ dsup (U sB) := by
      rw [← hrBv]; exact dA_le_dsup hBc.measure_lt_top.ne hrB.1
    have hgAeq : dA (U sA) (sInf (U sA)) eA = dsup (U sA) := le_antisymm hgAle (by rw [hδ]; exact h1)
    have hgBeq : dA (U sB) (0 - eB') (sSup (U sB)) = dsup (U sB) := by
      rw [hrBv]; exact le_antisymm hgB'le h2
    exact hno ⟨sInf (U sA), eA, 0 - eB', sSup (U sB),
      ⟨hAc.sInf_mem hA, fun t ht => csInf_le hAc.bddBelow ht⟩,
      ⟨hBc.sSup_mem hB, fun t ht => le_csSup hBc.bddAbove ht⟩,
      hlA.1, hrB.1, hgAeq, hgBeq⟩
  have swap_res : ∀ {u v : Finset (ℝ × ℝ)},
      u.card + v.card < sB.card + sA.card ∧ (U u).Nonempty ∧ (U v).Nonempty ∧
      dsup (U u) = dsup (U sB) ∧ dsup (U v) = dsup (U sA) ∧
      U u + U v ⊆ U sB + U sA ∧
      (∃ l r : ℝ, l ≤ r ∧ Icc l r ⊆ U sB + U sA ∧ Disjoint (Icc l r) (U u + U v) ∧
        2 * (volume.real (U sB) + volume.real (U sA) - volume.real (U u) - volume.real (U v)) ≤ r - l) →
      ∃ u' v' : Finset (ℝ × ℝ),
        u'.card + v'.card < sA.card + sB.card ∧ (U u').Nonempty ∧ (U v').Nonempty ∧
        dsup (U u') = dsup (U sA) ∧ dsup (U v') = dsup (U sB) ∧
        U u' + U v' ⊆ U sA + U sB ∧
        ∃ l r : ℝ, l ≤ r ∧ Icc l r ⊆ U sA + U sB ∧ Disjoint (Icc l r) (U u' + U v') ∧
          2 * (volume.real (U sA) + volume.real (U sB) - volume.real (U u') - volume.real (U v')) ≤ r - l := by
    rintro u v ⟨hc, hu, hv, hdu, hdv, hsub, l, r, hlr, hIsub, hIdisj, hvol⟩
    exact ⟨v, u, by omega, hv, hu, hdv, hdu, by simpa [add_comm] using hsub,
      l, r, hlr, by simpa [add_comm] using hIsub, by simpa [add_comm] using hIdisj, by linarith⟩
  have refl_res : ∀ {u' v' : Finset (ℝ × ℝ)},
      u'.card + v'.card < tA.card + tB.card ∧ (U u').Nonempty ∧ (U v').Nonempty ∧
      dsup (U u') = dsup (U tA) ∧ dsup (U v') = dsup (U tB) ∧
      U u' + U v' ⊆ U tA + U tB ∧
      (∃ l r : ℝ, l ≤ r ∧ Icc l r ⊆ U tA + U tB ∧ Disjoint (Icc l r) (U u' + U v') ∧
        2 * (volume.real (U tA) + volume.real (U tB) - volume.real (U u') - volume.real (U v')) ≤ r - l) →
      ∃ u v : Finset (ℝ × ℝ),
        u.card + v.card < sA.card + sB.card ∧ (U u).Nonempty ∧ (U v).Nonempty ∧
        dsup (U u) = dsup (U sA) ∧ dsup (U v) = dsup (U sB) ∧
        U u + U v ⊆ U sA + U sB ∧
        ∃ l r : ℝ, l ≤ r ∧ Icc l r ⊆ U sA + U sB ∧ Disjoint (Icc l r) (U u + U v) ∧
          2 * (volume.real (U sA) + volume.real (U sB) - volume.real (U u) - volume.real (U v)) ≤ r - l := by
    rintro u' v' ⟨hc, hu', hv', hdu', hdv', hsub', l, r, hlr, hIsub', hIdisj', hvol'⟩
    let u := u'.image (fun p => (-p.2, -p.1))
    let v := v'.image (fun p => (-p.2, -p.1))
    have hUu : U u = (fun y => (0 : ℝ) - y) ⁻¹' U u' := (neg_union u').symm
    have hUv : U v = (fun y => (0 : ℝ) - y) ⁻¹' U v' := (neg_union v').symm
    have hcu : u.card ≤ u'.card := Finset.card_image_le
    have hcv : v.card ≤ v'.card := Finset.card_image_le
    have hu_ne : (U u).Nonempty := by
      obtain ⟨x, hx⟩ := hu'; exact ⟨0 - x, by rw [hUu]; show 0 - (0 - x) ∈ U u'; simpa using hx⟩
    have hv_ne : (U v).Nonempty := by
      obtain ⟨x, hx⟩ := hv'; exact ⟨0 - x, by rw [hUv]; show 0 - (0 - x) ∈ U v'; simpa using hx⟩
    have hdu : dsup (U u) = dsup (U sA) := by
      rw [hUu, dsup_neg (U_compact u').isClosed.measurableSet, hdu', hdA']
    have hdv : dsup (U v) = dsup (U sB) := by
      rw [hUv, dsup_neg (U_compact v').isClosed.measurableSet, hdv', hdB']
    have hvu : volume.real (U u) = volume.real (U u') := by
      rw [hUu, vol_neg (U_compact u').isClosed.measurableSet]
    have hvv : volume.real (U v) = volume.real (U v') := by
      rw [hUv, vol_neg (U_compact v').isClosed.measurableSet]
    have hsub : U u + U v ⊆ U sA + U sB := by
      intro x hx
      rw [hUu, hUv, ← add_neg_set] at hx
      have hx' := hsub' hx
      rw [hUA, hUB, ← add_neg_set] at hx'
      obtain ⟨a, ha, b, hb, hab⟩ := hx'
      exact ⟨a, ha, b, hb, by dsimp only at hab ⊢; linarith⟩
    have hIsub : Icc (-r) (-l) ⊆ U sA + U sB := by
      intro x hx
      have hx' : 0 - x ∈ Icc l r := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hx'' := hIsub' hx'
      rw [hUA, hUB, ← add_neg_set] at hx''
      obtain ⟨a, ha, b, hb, hab⟩ := hx''
      exact ⟨a, ha, b, hb, by dsimp only at hab ⊢; linarith⟩
    have hIdisj : Disjoint (Icc (-r) (-l)) (U u + U v) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [hUu, hUv, ← add_neg_set] at hx2
      exact Set.disjoint_left.mp hIdisj' ⟨by linarith [hx1.2], by linarith [hx1.1]⟩ hx2
    exact ⟨u, v, by omega, hu_ne, hv_ne, hdu, hdv, hsub, -r, -l, by linarith, hIsub, hIdisj, by linarith⟩
  have hlt_or : gA < δ ∨ gB' < δ := by
    by_contra h
    push_neg at h
    exact hnot1a h
  rcases hlt_or with hA_lt | hB'_lt
  · rcases le_total gA gB with hab | hab
    · obtain ⟨u, v, h⟩ :=
        case2_step sB sA hB hA hδ.symm hlB hab hJA hmaxA hgA (by rw [hδ]; exact hA_lt)
      exact swap_res h
    · exact case2_step sA sB hA hB hδ hlA hab hJB hmaxB hgB (by linarith)
  · rcases le_total gB' gA' with hab | hab
    · obtain ⟨u', v', h⟩ :=
        case2_step tA tB hA' hB' (by rw [hdA', hdB', hδ]) hlA' hab hJB' hmaxB' hgB'
          (by rw [hdB']; exact hB'_lt)
      exact refl_res h
    · obtain ⟨u', v', hc, hu', hv', hdu', hdv', hsub', l, r, hlr, hIsub', hIdisj', hvol'⟩ :=
        case2_step tB tA hB' hA' (by rw [hdA', hdB', hδ]) hlB' hab hJA' hmaxA' hgA'
          (by rw [hdA', hδ]; linarith)
      exact refl_res ⟨by omega, hv', hu', hdv', hdu', by simpa [add_comm] using hsub',
        l, r, hlr, by simpa [add_comm] using hIsub', by simpa [add_comm] using hIdisj', by linarith⟩

end OMA.Green3Sec3

-- Step extraction from proofs/Green3.green_3.R2.H1.R1.H1.lean (FGY Theorem 3.12 inductive step).
theorem OMA.solution : OMA.R_Green3_green_3_R2_H1_R1_H1_R1.H2 := OMA.Green3Sec3.step_h2
