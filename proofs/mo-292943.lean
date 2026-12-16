import OMAStatements.S_mo_292943
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
Proof of the coupled wave-dynamical-BC energy dissipation identity:
1. For each `x ∈ [0, L]`, FTC in `s ∈ [0, t]` gives
   `(1/2)(u_t(t, x)² + u_x(t, x)²) - (1/2)(u_t(0, x)² + u_x(0, x)²) = ∫_0^t (u_t u_tt + u_x u_tx) ds`.
2. Integrating over `x ∈ [0, L]` and swapping integrals via `MeasureTheory.integral_integral_swap`
   gives the bulk energy change as `∫_0^t (∫_0^L (u_t u_xx + u_x u_tx) dx) ds`.
3. For each `s ∈ [0, t]`, `u_t u_xx + u_x u_tx = ∂_x(u_t u_x)`, so FTC in `x ∈ [0, L]` and the
   boundary conditions `u_t(s, 0) = 0`, `u_t(s, L) = w'(s)` evaluate the inner integral to
   `w'(s) u_x(s, L)`.
4. Adding the boundary kinetic energy change `(1/2)(w'(t)² - w'(0)²) = ∫_0^t w'(s) w''(s) ds`
   and using `w''(s) + u_x(s, L) + w'(s) = 0` gives `E(t) - E(0) = -∫_0^t (w'(s))² ds ≤ 0`.
-/

open OMA.S_mo_292943 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_292943.main := by
  intro L t u_t u_tt u_x u_xx u_tx w' w'' hL ht
    hut_s hux_s hut_x hux_x hw'_s hcont_prod hcont_t hcont_0 hw'c hw''c hpde htrace hdyn
  let F : ℝ → ℝ → ℝ := fun s x => u_t s x * u_tt s x + u_x s x * u_tx s x
  have hbulk_x : ∀ x ∈ Set.Icc (0 : ℝ) L,
      (1 / 2 : ℝ) * (u_t t x ^ 2 + u_x t x ^ 2) - (1 / 2 : ℝ) * (u_t 0 x ^ 2 + u_x 0 x ^ 2) =
        ∫ s in (0 : ℝ)..t, F s x := by
    intro x hx
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r => (1 / 2 : ℝ) * (u_t r x ^ 2 + u_x r x ^ 2)) (F s x) s := by
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      have h1 : HasDerivAt (fun r => u_t r x * u_t r x) (u_tt s x * u_t s x + u_t s x * u_tt s x) s :=
        (hut_s s hs x hx).mul (hut_s s hs x hx)
      have h2 : HasDerivAt (fun r => u_x r x * u_x r x) (u_tx s x * u_x s x + u_x s x * u_tx s x) s :=
        (hux_s s hs x hx).mul (hux_s s hs x hx)
      have h3 : HasDerivAt (fun r => (1 / 2 : ℝ) * (u_t r x * u_t r x + u_x r x * u_x r x))
          ((1 / 2 : ℝ) * ((u_tt s x * u_t s x + u_t s x * u_tt s x) +
            (u_tx s x * u_x s x + u_x s x * u_tx s x))) s :=
        (h1.add h2).const_mul (1 / 2 : ℝ)
      have hfun : (fun r => (1 / 2 : ℝ) * (u_t r x * u_t r x + u_x r x * u_x r x)) =
          fun r => (1 / 2 : ℝ) * (u_t r x ^ 2 + u_x r x ^ 2) := by
        ext r; simp only [sq]
      rw [hfun] at h3
      have hval : (1 / 2 : ℝ) * ((u_tt s x * u_t s x + u_t s x * u_tt s x) +
          (u_tx s x * u_x s x + u_x s x * u_tx s x)) = F s x := by
        dsimp only [F]; ring
      rwa [hval] at h3
    have hFx_cont : ContinuousOn (fun s => F s x) (Set.Icc (0 : ℝ) t) :=
      hcont_prod.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
        (fun s hs => Set.mk_mem_prod hs hx)
    have hFx_int : IntervalIntegrable (fun s => F s x) volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      rwa [Set.uIcc_of_le ht]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hFx_int).symm
  have hint_t : IntervalIntegrable (fun x => (1 / 2 : ℝ) * (u_t t x ^ 2 + u_x t x ^ 2)) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hL]
    exact continuousOn_const.mul hcont_t
  have hint_0 : IntervalIntegrable (fun x => (1 / 2 : ℝ) * (u_t 0 x ^ 2 + u_x 0 x ^ 2)) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hL]
    exact continuousOn_const.mul hcont_0
  have hbulk_int : (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, (u_t t x ^ 2 + u_x t x ^ 2)) -
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, (u_t 0 x ^ 2 + u_x 0 x ^ 2)) =
      ∫ x in (0 : ℝ)..L, ∫ s in (0 : ℝ)..t, F s x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hint_t hint_0]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hL] at hx
    exact hbulk_x x hx
  have hint_prod : IntegrableOn (fun z : ℝ × ℝ => F z.1 z.2)
      (Set.Ioc (0 : ℝ) t ×ˢ Set.Ioc (0 : ℝ) L) (volume.prod volume) := by
    have hint_icc : IntegrableOn (fun z : ℝ × ℝ => F z.1 z.2)
        (Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) L) (volume.prod volume) :=
      hcont_prod.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact hint_icc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hswap : (∫ x in (0 : ℝ)..L, ∫ s in (0 : ℝ)..t, F s x) =
      ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, F s x := by
    simp only [intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le ht]
    exact (MeasureTheory.integral_integral_swap
      (by rw [Measure.prod_restrict]; exact hint_prod)).symm
  have hinner : ∀ s ∈ Set.Icc (0 : ℝ) t, (∫ x in (0 : ℝ)..L, F s x) = w' s * u_x s L := by
    intro s hs
    have hderiv_x : ∀ x ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun y => u_t s y * u_x s y) (F s x) x := by
      intro x hx
      rw [Set.uIcc_of_le hL] at hx
      have h1 := (hut_x s hs x hx).mul (hux_x s hs x hx)
      have hval : u_tx s x * u_x s x + u_t s x * u_xx s x = F s x := by
        dsimp only [F]
        rw [hpde s hs x hx]
        ring
      rwa [hval] at h1
    have hFs_cont : ContinuousOn (fun x => F s x) (Set.Icc (0 : ℝ) L) :=
      hcont_prod.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
        (fun x hx => Set.mk_mem_prod hs hx)
    have hFs_int : IntervalIntegrable (fun x => F s x) volume 0 L := by
      apply ContinuousOn.intervalIntegrable
      rwa [Set.uIcc_of_le hL]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_x hFs_int
    rw [(htrace s hs).1, (htrace s hs).2, zero_mul, sub_zero] at hftc
    exact hftc
  have hbulk_final : (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, (u_t t x ^ 2 + u_x t x ^ 2)) -
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, (u_t 0 x ^ 2 + u_x 0 x ^ 2)) =
      ∫ s in (0 : ℝ)..t, w' s * u_x s L := by
    rw [hbulk_int, hswap]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht] at hs
    exact hinner s hs
  have hbdry_kin : (1 / 2 : ℝ) * (w' t) ^ 2 - (1 / 2 : ℝ) * (w' 0) ^ 2 =
      ∫ s in (0 : ℝ)..t, w' s * w'' s := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r => (1 / 2 : ℝ) * (w' r) ^ 2) (w' s * w'' s) s := by
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      have h1 : HasDerivAt (fun r => (1 / 2 : ℝ) * (w' r * w' r))
          ((1 / 2 : ℝ) * (w'' s * w' s + w' s * w'' s)) s :=
        ((hw'_s s hs).mul (hw'_s s hs)).const_mul (1 / 2 : ℝ)
      have hfun : (fun r => (1 / 2 : ℝ) * (w' r * w' r)) = fun r => (1 / 2 : ℝ) * (w' r) ^ 2 := by
        ext r; simp only [sq]
      rw [hfun] at h1
      have hval : (1 / 2 : ℝ) * (w'' s * w' s + w' s * w'' s) = w' s * w'' s := by ring
      rwa [hval] at h1
    have hint : IntervalIntegrable (fun s => w' s * w'' s) volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le ht]
      exact hw'c.mul hw''c
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  have hint_w1 : IntervalIntegrable (fun s => w' s * u_x s L) volume 0 t := by
    have hEq : Set.EqOn (fun s => w' s * u_x s L) (fun s => -(w' s * w'' s + (w' s) ^ 2))
        (Set.Icc (0 : ℝ) t) := by
      intro s hs
      dsimp only
      have hu : u_x s L = -(w'' s + w' s) := by linarith [hdyn s hs]
      rw [hu]; ring
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht]
    exact ((hw'c.mul hw''c).add (hw'c.pow 2)).neg.congr hEq
  have hint_w2 : IntervalIntegrable (fun s => w' s * w'' s) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht]
    exact hw'c.mul hw''c
  have heq : coupledEnergy L u_t u_x w' t - coupledEnergy L u_t u_x w' 0 =
      -(∫ s in (0 : ℝ)..t, (w' s) ^ 2) := by
    have hsplit : coupledEnergy L u_t u_x w' t - coupledEnergy L u_t u_x w' 0 =
        ((1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, (u_t t x ^ 2 + u_x t x ^ 2)) -
         (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, (u_t 0 x ^ 2 + u_x 0 x ^ 2))) +
        ((1 / 2 : ℝ) * (w' t) ^ 2 - (1 / 2 : ℝ) * (w' 0) ^ 2) := by
      unfold coupledEnergy; ring
    rw [hsplit, hbulk_final, hbdry_kin, ← intervalIntegral.integral_add hint_w1 hint_w2,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht] at hs
    have hu : u_x s L = -(w'' s + w' s) := by linarith [hdyn s hs]
    rw [hu]; ring
  refine ⟨heq, ?_⟩
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t, (w' s) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun s _ => sq_nonneg (w' s)
  linarith
