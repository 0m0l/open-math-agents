import OMAStatements.S_arxiv_2001_10447
import Mathlib
open OMA.S_arxiv_2001_10447 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2001_10447.main := by
  intro h H hp Hp hq Ω R hh hH hhp hHp hhq hΩ hdh hdH hpos hhead h0 H0
  have hI : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hhp0 : ∀ p ∈ Set.Icc (0 : ℝ) 1, hp p ≠ 0 := fun p hp' => (hpos p hp').1.ne'
  have hHp0 : ∀ p ∈ Set.Icc (0 : ℝ) 1, Hp p ≠ 0 := fun p hp' => (hpos p hp').2.ne'
  have hheadc : ContinuousOn (fun p => -Ω p + Ω 1 + R) (Set.Icc 0 1) :=
    (hΩ.neg.add continuousOn_const).add continuousOn_const
  have c1 : ContinuousOn (fun p => density (h p) (hp p) (hq p) (-Ω p + Ω 1 + R))
      (Set.Icc 0 1) := by
    unfold density
    exact ((((continuousOn_const.sub (hhq.pow 2)).div (continuousOn_const.mul (hhp.pow 2))
      (fun p hp' => mul_ne_zero two_ne_zero (pow_ne_zero 2 (hhp0 p hp')))).sub hh).add
      hheadc).mul hhp
  have c2 : ContinuousOn (fun p => density (H p) (Hp p) ((0 : ℝ → ℝ) p) (-Ω p + Ω 1 + R))
      (Set.Icc 0 1) := by
    unfold density
    exact ((((continuousOn_const.sub (continuousOn_const.pow 2)).div
      (continuousOn_const.mul (hHp.pow 2))
      (fun p hp' => mul_ne_zero two_ne_zero (pow_ne_zero 2 (hHp0 p hp')))).sub hH).add
      hheadc).mul hHp
  let T : ℝ → ℝ := fun p => (hp p - Hp p) ^ 2 / (hp p * Hp p ^ 2) - hq p ^ 2 / hp p
  let G' : ℝ → ℝ := fun p =>
    -2 * h p * hp p + 2 * H 1 * hp p + 2 * H p * Hp p - 2 * H 1 * Hp p
  let G : ℝ → ℝ := fun p => -h p ^ 2 + 2 * H 1 * h p + H p ^ 2 - 2 * H 1 * H p
  have cT : ContinuousOn T (Set.Icc 0 1) :=
    (((hhp.sub hHp).pow 2).div (hhp.mul (hHp.pow 2))
      (fun p hp' => mul_ne_zero (hhp0 p hp') (pow_ne_zero 2 (hHp0 p hp')))).sub
      ((hhq.pow 2).div hhp hhp0)
  have cG' : ContinuousOn G' (Set.Icc 0 1) := by
    simp only [G']
    fun_prop
  have cG : ContinuousOn G (Set.Icc 0 1) := by
    simp only [G]
    fun_prop
  have hdG : ∀ p ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (G' p) p := by
    intro p hp'
    have a1 := hdh p hp'
    have a2 := hdH p hp'
    have := ((((a1.pow 2).neg).add (a1.const_mul (2 * H 1))).add (a2.pow 2)).sub
      (a2.const_mul (2 * H 1))
    refine this.congr_deriv ?_
    simp only [G']
    push_cast
    ring
  have hpt : Set.EqOn (fun p => 2 * (density (h p) (hp p) (hq p) (-Ω p + Ω 1 + R) -
      density (H p) (Hp p) ((0 : ℝ → ℝ) p) (-Ω p + Ω 1 + R))) (fun p => T p + G' p)
      (Set.uIcc 0 1) := by
    intro p hp'
    rw [hI] at hp'
    have e := hhead p hp'
    have a := hhp0 p hp'
    have b := hHp0 p hp'
    simp only [density, T, G', Pi.zero_apply]
    rw [e]
    field_simp
    ring
  unfold flowForce
  rw [← intervalIntegral.integral_sub (c1.intervalIntegrable_of_Icc zero_le_one)
    (c2.intervalIntegrable_of_Icc zero_le_one), ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_congr hpt,
    intervalIntegral.integral_add (cT.intervalIntegrable_of_Icc zero_le_one)
      (cG'.intervalIntegrable_of_Icc zero_le_one),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one cG hdG
      (cG'.intervalIntegrable_of_Icc zero_le_one)]
  simp only [G, h0, H0]
  ring
