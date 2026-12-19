import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H2_R1
import Mathlib

/-!
Proof of `Erdos101.erdos_101.R11.H2.R1.H3.R2.H2.R1.H1`:
projective chart injectivity and line-occupancy bounds (`≤ 4` on `line(p, q)` and general
affine chart lines, `≤ 3` on vertical and horizontal chart lines) via normalized complex
coordinates `u = (z - p) / (q - p)`.
-/

-- Credit: @longvvy

namespace Erdos101ChartBoundsProof

open scoped Classical

private noncomputable def normCoord (p q a : ℂ) : ℂ := (a - p) / (q - p)

private noncomputable def chart (a : ℂ) : ℝ × ℝ :=
  (a.re / a.im, (a.re - 1) / a.im)

private lemma area_normCoord (p q : ℂ) (hpq : p ≠ q) (a b t : ℂ) :
    ((b - a) * starRingEnd ℂ (t - a)).im =
      ((normCoord p q b - normCoord p q a) *
        starRingEnd ℂ (normCoord p q t - normCoord p q a)).im * Complex.normSq (q - p) := by
  have diff (x : ℂ) : (normCoord p q x - normCoord p q a) * (q - p) = x - a := by
    unfold normCoord
    rw [← sub_div, div_mul_cancel₀ _ (sub_ne_zero.mpr hpq.symm)]
    ring
  rw [← diff b, ← diff t, map_mul, mul_mul_mul_comm, Complex.mul_conj,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]

private lemma normCoord_p (p q : ℂ) : normCoord p q p = 0 := by
  simp [normCoord]

private lemma normCoord_q (p q : ℂ) (hpq : p ≠ q) : normCoord p q q = 1 :=
  div_self (sub_ne_zero.mpr hpq.symm)

private lemma im_normCoord_eq_zero_iff (p q : ℂ) (hpq : p ≠ q) (z : ℂ) :
    ((p - z) * starRingEnd ℂ (q - z)).im = 0 ↔ (normCoord p q z).im = 0 := by
  rw [area_normCoord p q hpq, normCoord_p, normCoord_q p q hpq]
  have hns : Complex.normSq (q - p) ≠ 0 :=
    mt Complex.normSq_eq_zero.mp (sub_ne_zero.mpr hpq.symm)
  rw [mul_eq_zero, or_iff_left hns]
  simp only [zero_sub, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  constructor <;> intro h <;> linarith

/-- Any set of complex numbers whose normalized coordinates satisfy a nontrivial real linear
equation `A * u.re + B * u.im = C` is collinear. -/
private lemma collinear_of_linear_eq {p q : ℂ} (hpq : p ≠ q) {F : Finset ℂ}
    {A B C : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (hlin : ∀ z ∈ F, A * (normCoord p q z).re + B * (normCoord p q z).im = C) :
    ∀ a ∈ F, ∀ b ∈ F, ∀ t ∈ F, ((b - a) * starRingEnd ℂ (t - a)).im = 0 := by
  intro a ha b hb t ht
  rw [area_normCoord p q hpq]
  suffices h0 : ((normCoord p q b - normCoord p q a) *
      starRingEnd ℂ (normCoord p q t - normCoord p q a)).im = 0 by
    rw [h0, zero_mul]
  have ha' := hlin a ha
  have hb' := hlin b hb
  have ht' := hlin t ht
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im]
  rcases hAB with hA | hB
  · apply mul_left_cancel₀ hA
    linear_combination ((normCoord p q b).im - (normCoord p q a).im) * (ht' - ha')
      - ((normCoord p q t).im - (normCoord p q a).im) * (hb' - ha')
  · apply mul_left_cancel₀ hB
    linear_combination -((normCoord p q b).re - (normCoord p q a).re) * (ht' - ha')
      + ((normCoord p q t).re - (normCoord p q a).re) * (hb' - ha')

end Erdos101ChartBoundsProof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H2_R1.H1 := by
  classical
  open Erdos101ChartBoundsProof in
  intro Z p q hpZ hqZ hpq h5
  let U := Z.filter (fun z => ((p - z) * starRingEnd ℂ (q - z)).im ≠ 0)
  let f := fun z : ℂ =>
    let u := (z - p) / (q - p)
    (u.re / u.im, (u.re - 1) / u.im)
  let P := U.image f
  change Set.InjOn f (↑U : Set ℂ) ∧ Z.card ≤ U.card + 4 ∧
    (∀ x : ℝ, (P.filter (fun v => v.1 = x)).card ≤ 3) ∧
    (∀ y : ℝ, (P.filter (fun v => v.2 = y)).card ≤ 3) ∧
    ∀ m b : ℝ, (P.filter (fun v => v.2 = m * v.1 + b)).card ≤ 4
  have hoff : ∀ z ∈ U, (normCoord p q z).im ≠ 0 := fun z hz =>
    mt (im_normCoord_eq_zero_iff p q hpq z).mpr (Finset.mem_filter.mp hz).2
  have hp_not_U : p ∉ U := by
    intro h; exact (Finset.mem_filter.mp h).2 (by simp)
  have hq_not_U : q ∉ U := by
    intro h; exact (Finset.mem_filter.mp h).2 (by simp)
  -- 1. Injectivity of f on U
  have hinj : Set.InjOn f (↑U : Set ℂ) := by
    intro z₁ hz₁ z₂ hz₂ hfeq
    have h1 : (normCoord p q z₁).im ≠ 0 := hoff z₁ hz₁
    have h2 : (normCoord p q z₂).im ≠ 0 := hoff z₂ hz₂
    have he1 : (normCoord p q z₁).re / (normCoord p q z₁).im =
        (normCoord p q z₂).re / (normCoord p q z₂).im := congrArg Prod.fst hfeq
    have he2 : ((normCoord p q z₁).re - 1) / (normCoord p q z₁).im =
        ((normCoord p q z₂).re - 1) / (normCoord p q z₂).im := congrArg Prod.snd hfeq
    have him : (normCoord p q z₁).im = (normCoord p q z₂).im := by
      have hdiff : (1 : ℝ) / (normCoord p q z₁).im = 1 / (normCoord p q z₂).im := by
        have h1' : (normCoord p q z₁).re / (normCoord p q z₁).im -
            ((normCoord p q z₁).re - 1) / (normCoord p q z₁).im =
            1 / (normCoord p q z₁).im := by field_simp; ring
        have h2' : (normCoord p q z₂).re / (normCoord p q z₂).im -
            ((normCoord p q z₂).re - 1) / (normCoord p q z₂).im =
            1 / (normCoord p q z₂).im := by field_simp; ring
        rw [← h1', ← h2', he1, he2]
      simpa using hdiff
    have hre : (normCoord p q z₁).re = (normCoord p q z₂).re := by
      rw [him] at he1
      exact div_left_inj' h2 |>.mp he1
    have hu : normCoord p q z₁ = normCoord p q z₂ := Complex.ext hre him
    unfold normCoord at hu
    have hsub := div_left_inj' (sub_ne_zero.mpr hpq.symm) |>.mp hu
    exact sub_left_inj.mp hsub
  -- 2. At most 4 points of Z lie on line(p, q)
  have hsize : Z.card ≤ U.card + 4 := by
    let L := Z.filter (fun z => ¬ (((p - z) * starRingEnd ℂ (q - z)).im ≠ 0))
    have hsplit : U.card + L.card = Z.card := Finset.card_filter_add_card_filter_not _
    have hL4 : L.card ≤ 4 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨F, hFL, hF5⟩ := Finset.exists_subset_card_eq (show 5 ≤ L.card by omega)
      have hFZ : F ⊆ Z := hFL.trans (Finset.filter_subset _ _)
      have hcol : ∀ a ∈ F, ∀ b ∈ F, ∀ t ∈ F, ((b - a) * starRingEnd ℂ (t - a)).im = 0 :=
        collinear_of_linear_eq hpq (A := 0) (B := 1) (C := 0) (Or.inr one_ne_zero) fun z hz => by
          have hz0 : ((p - z) * starRingEnd ℂ (q - z)).im = 0 :=
            not_not.mp (Finset.mem_filter.mp (hFL hz)).2
          have him0 := (im_normCoord_eq_zero_iff p q hpq z).mp hz0
          simp [him0]
      exact h5 F hFZ hF5 hcol
    omega
  -- 3. Vertical chart lines contain at most 3 points of P
  have hx : ∀ x : ℝ, (P.filter (fun v => v.1 = x)).card ≤ 3 := by
    intro x
    let S := U.filter (fun z => (f z).1 = x)
    have hcard_le : (P.filter (fun v => v.1 = x)).card ≤ S.card := by
      have hsub : P.filter (fun v => v.1 = x) ⊆ S.image f := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvP, hvx⟩
        rcases Finset.mem_image.mp hvP with ⟨z, hzU, rfl⟩
        exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hzU, hvx⟩)
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    by_contra hgt
    push Not at hgt
    obtain ⟨S₄, hS₄sub, hS₄card⟩ := Finset.exists_subset_card_eq (show 4 ≤ S.card by omega)
    have hp_not_S₄ : p ∉ S₄ := fun hp => hp_not_U (Finset.mem_filter.mp (hS₄sub hp)).1
    let F := insert p S₄
    have hFZ : F ⊆ Z := Finset.insert_subset hpZ
      (hS₄sub.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
    have hF5 : F.card = 5 := by rw [Finset.card_insert_of_notMem hp_not_S₄, hS₄card]
    have hcol : ∀ a ∈ F, ∀ b ∈ F, ∀ t ∈ F, ((b - a) * starRingEnd ℂ (t - a)).im = 0 :=
      collinear_of_linear_eq hpq (A := 1) (B := -x) (C := 0) (Or.inl one_ne_zero) fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · simp [normCoord_p]
        · have hz' := Finset.mem_filter.mp (hS₄sub hzS)
          have him : (normCoord p q z).im ≠ 0 := hoff z hz'.1
          have heq : (normCoord p q z).re / (normCoord p q z).im = x := hz'.2
          have hmul : (normCoord p q z).re = x * (normCoord p q z).im := (div_eq_iff him).mp heq
          linarith
    exact h5 F hFZ hF5 hcol
  -- 4. Horizontal chart lines contain at most 3 points of P
  have hy : ∀ y : ℝ, (P.filter (fun v => v.2 = y)).card ≤ 3 := by
    intro y
    let S := U.filter (fun z => (f z).2 = y)
    have hcard_le : (P.filter (fun v => v.2 = y)).card ≤ S.card := by
      have hsub : P.filter (fun v => v.2 = y) ⊆ S.image f := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvP, hvy⟩
        rcases Finset.mem_image.mp hvP with ⟨z, hzU, rfl⟩
        exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hzU, hvy⟩)
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    by_contra hgt
    push Not at hgt
    obtain ⟨S₄, hS₄sub, hS₄card⟩ := Finset.exists_subset_card_eq (show 4 ≤ S.card by omega)
    have hq_not_S₄ : q ∉ S₄ := fun hq => hq_not_U (Finset.mem_filter.mp (hS₄sub hq)).1
    let F := insert q S₄
    have hFZ : F ⊆ Z := Finset.insert_subset hqZ
      (hS₄sub.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
    have hF5 : F.card = 5 := by rw [Finset.card_insert_of_notMem hq_not_S₄, hS₄card]
    have hcol : ∀ a ∈ F, ∀ b ∈ F, ∀ t ∈ F, ((b - a) * starRingEnd ℂ (t - a)).im = 0 :=
      collinear_of_linear_eq hpq (A := 1) (B := -y) (C := 1) (Or.inl one_ne_zero) fun z hz => by
        rcases Finset.mem_insert.mp hz with hzq | hzS
        · rw [hzq]; simp [normCoord_q p q hpq]
        · have hz' := Finset.mem_filter.mp (hS₄sub hzS)
          have him : (normCoord p q z).im ≠ 0 := hoff z hz'.1
          have heq : ((normCoord p q z).re - 1) / (normCoord p q z).im = y := hz'.2
          have hmul : (normCoord p q z).re - 1 = y * (normCoord p q z).im := (div_eq_iff him).mp heq
          linarith
    exact h5 F hFZ hF5 hcol
  -- 5. General affine chart lines contain at most 4 points of P
  have hg : ∀ m b : ℝ, (P.filter (fun v => v.2 = m * v.1 + b)).card ≤ 4 := by
    intro m b
    let S := U.filter (fun z => (f z).2 = m * (f z).1 + b)
    have hcard_le : (P.filter (fun v => v.2 = m * v.1 + b)).card ≤ S.card := by
      have hsub : P.filter (fun v => v.2 = m * v.1 + b) ⊆ S.image f := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvP, hveq⟩
        rcases Finset.mem_image.mp hvP with ⟨z, hzU, rfl⟩
        exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hzU, hveq⟩)
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    by_contra hgt
    push Not at hgt
    obtain ⟨F, hFS, hF5⟩ := Finset.exists_subset_card_eq (show 5 ≤ S.card by omega)
    have hFZ : F ⊆ Z := hFS.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    have hlin : ∀ z ∈ F, (1 - m) * (normCoord p q z).re + (-b) * (normCoord p q z).im = 1 := by
      intro z hz
      have hz' := Finset.mem_filter.mp (hFS hz)
      have him : (normCoord p q z).im ≠ 0 := hoff z hz'.1
      have heq : ((normCoord p q z).re - 1) / (normCoord p q z).im =
          m * ((normCoord p q z).re / (normCoord p q z).im) + b := hz'.2
      have hcleared : (normCoord p q z).re - 1 =
          m * (normCoord p q z).re + b * (normCoord p q z).im := by
        have := congrArg (· * (normCoord p q z).im) heq
        rw [div_mul_cancel₀ _ him, add_mul, mul_assoc, div_mul_cancel₀ _ him] at this
        exact this
      linarith
    have hAB : 1 - m ≠ 0 ∨ -b ≠ 0 := by
      by_contra hboth
      push Not at hboth
      obtain ⟨z₀, hz₀⟩ : F.Nonempty := Finset.card_pos.mp (by omega)
      have hz0 := hlin z₀ hz₀
      rw [hboth.1, hboth.2] at hz0
      norm_num at hz0
    exact h5 F hFZ hF5 (collinear_of_linear_eq hpq hAB hlin)
  exact ⟨hinj, hsize, hx, hy, hg⟩
