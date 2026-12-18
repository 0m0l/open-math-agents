import OMAStatements.S_mo_357028
import Mathlib

namespace OMA.P357028

open OMA.S_mo_357028
open MeasureTheory (volume)
open Set intervalIntegral
open scoped Real Topology

noncomputable section

/-- Dirichlet inequality with a parameter below the critical one. -/
lemma dirichlet_aux {f f' : ℝ → ℝ} {L lam del : ℝ} (hL : 0 < L) (hlam : 0 < lam)
    (hdel : 0 < del) (hlt : lam * L + del < π)
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : Continuous f') (h0 : f 0 = 0) (h1 : f L = 0) :
    lam ^ 2 * ∫ y in (0 : ℝ)..L, f y ^ 2 ≤ ∫ y in (0 : ℝ)..L, f' y ^ 2 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun y => (hf y).continuousAt
  have hsin : ∀ y ∈ Icc (0 : ℝ) L, 0 < Real.sin (lam * y + del) := by
    intro y hy
    apply Real.sin_pos_of_pos_of_lt_pi
    · have := mul_nonneg hlam.le hy.1; linarith
    · have := mul_le_mul_of_nonneg_left hy.2 hlam.le; linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ,
      c = fun y => lam * Real.cos (lam * y + del) / Real.sin (lam * y + del) := ⟨_, rfl⟩
  have hcOn : ContinuousOn c (Icc (0 : ℝ) L) := by
    rw [hc]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => (hsin y hy).ne'
  have hG : ∀ y ∈ Icc (0 : ℝ) L, HasDerivAt (fun y => c y * f y ^ 2)
      (f' y ^ 2 - lam ^ 2 * f y ^ 2 - (f' y - c y * f y) ^ 2) y := by
    intro y hy
    have hlin : HasDerivAt (fun y : ℝ => lam * y + del) lam y := by
      simpa using ((hasDerivAt_id y).const_mul lam).add_const del
    have hs : HasDerivAt (fun y => Real.sin (lam * y + del))
        (Real.cos (lam * y + del) * lam) y := hlin.sin
    have hco : HasDerivAt (fun y => Real.cos (lam * y + del))
        (-Real.sin (lam * y + del) * lam) y := hlin.cos
    have hne := (hsin y hy).ne'
    rw [hc]
    have key : HasDerivAt
        (fun y => lam * Real.cos (lam * y + del) / Real.sin (lam * y + del) * f y ^ 2) _ y :=
      ((hco.const_mul lam).div hs hne).mul ((hf y).pow 2)
    refine key.congr_deriv ?_
    simp only [Pi.div_apply, Nat.cast_ofNat]
    field_simp
    ring
  have hcG : ContinuousOn (fun y => f' y ^ 2 - lam ^ 2 * f y ^ 2 - (f' y - c y * f y) ^ 2)
      (Icc (0 : ℝ) L) := by fun_prop
  have hGint : IntervalIntegrable
      (fun y => f' y ^ 2 - lam ^ 2 * f y ^ 2 - (f' y - c y * f y) ^ 2) volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hL.le]
  have hzero : ∫ y in (0 : ℝ)..L, (f' y ^ 2 - lam ^ 2 * f y ^ 2 - (f' y - c y * f y) ^ 2) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => c y * f y ^ 2) _ hGint]
    · simp [h0, h1]
    · intro y hy; rw [uIcc_of_le hL.le] at hy; exact hG y hy
  have h2 : IntervalIntegrable (fun y => f' y ^ 2 - lam ^ 2 * f y ^ 2) volume 0 L :=
    (by fun_prop : Continuous fun y => f' y ^ 2 - lam ^ 2 * f y ^ 2).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hL.le hGint h2 (fun y _ => by
    have := sq_nonneg (f' y - c y * f y); linarith)
  rw [hzero, intervalIntegral.integral_sub ((by fun_prop : Continuous fun y => f' y ^ 2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun y => lam ^ 2 * f y ^ 2).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hmono
  linarith

/-- Dirichlet inequality on `[0, L]`. -/
lemma dirichlet {f f' : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : Continuous f') (h0 : f 0 = 0) (h1 : f L = 0) :
    ∫ y in (0 : ℝ)..L, f y ^ 2 ≤ (L / π) ^ 2 * ∫ y in (0 : ℝ)..L, f' y ^ 2 := by
  set F := ∫ y in (0 : ℝ)..L, f y ^ 2
  set D := ∫ y in (0 : ℝ)..L, f' y ^ 2
  have hD : 0 ≤ D := intervalIntegral.integral_nonneg hL.le fun y _ => sq_nonneg _
  have hpi := Real.pi_pos
  have haux : ∀ t : ℝ, 0 < t → t < 1 → t ^ 2 * ((π / L) ^ 2 * F) ≤ D := by
    intro t ht0 ht1
    have := dirichlet_aux (lam := t * π / L) (del := (1 - t) * π / 2) hL (by positivity)
      (by have : 0 < 1 - t := by linarith
          positivity) (by
        have : t * π / L * L = t * π := by field_simp
        rw [this]; nlinarith) hf hf' h0 h1
    calc t ^ 2 * ((π / L) ^ 2 * F) = (t * π / L) ^ 2 * F := by ring
      _ ≤ D := this
  set K := (π / L) ^ 2 * F with hK
  have hKD : K ≤ D := by
    by_contra hlt
    push Not at hlt
    have hKpos : 0 < K := lt_of_le_of_lt hD hlt
    set s := (K - D) / (4 * K) with hs
    have hs0 : 0 < s := by have : 0 < K - D := by linarith
                           positivity
    have hsK : s * K = (K - D) / 4 := by rw [hs]; field_simp
    have hs1 : s < 1 := by
      by_contra h; push Not at h
      have := mul_le_mul_of_nonneg_right h hKpos.le
      linarith
    have := haux (1 - s) (by linarith) (by linarith)
    nlinarith [sq_nonneg s, mul_pos (mul_pos hs0 hs0) hKpos]
  have : F = (L / π) ^ 2 * K := by rw [hK]; field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hKD (by positivity)

/-- Zero mean inequality on `[0, L]`. -/
lemma neumann {g g' : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hg : ∀ y, HasDerivAt g (g' y) y) (hg' : Continuous g')
    (hmean : ∫ y in (0 : ℝ)..L, g y = 0) :
    ∫ y in (0 : ℝ)..L, g y ^ 2 ≤ (L / π) ^ 2 * ∫ y in (0 : ℝ)..L, g' y ^ 2 := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun y => (hg y).continuousAt
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun y => ∫ t in (0 : ℝ)..y, g t := ⟨_, rfl⟩
  have hder : ∀ y, HasDerivAt h (g y) y := by
    intro y; rw [hh]
    exact intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun y => (hder y).continuousAt
  have hh0 : h 0 = 0 := by rw [hh]; simp
  have hhL : h L = 0 := by rw [hh]; exact hmean
  have hdir := dirichlet hL hder hgc hh0 hhL
  set a := (L / π) ^ 2 with ha
  have hapos : 0 < a := by have := Real.pi_pos; positivity
  -- integration by parts
  have hprod : ∀ y ∈ uIcc (0 : ℝ) L, HasDerivAt (fun y => g y * h y)
      (g' y * h y + g y * g y) y := fun y _ => (hg y).mul (hder y)
  have i1 : IntervalIntegrable (fun y => g' y * h y) volume 0 L :=
    (by fun_prop : Continuous fun y => g' y * h y).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun y => g y * g y) volume 0 L :=
    (by fun_prop : Continuous fun y => g y * g y).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun y => g' y ^ 2) volume 0 L :=
    (by fun_prop : Continuous fun y => g' y ^ 2).intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun y => h y ^ 2) volume 0 L :=
    (by fun_prop : Continuous fun y => h y ^ 2).intervalIntegrable _ _
  have hparts : (∫ y in (0 : ℝ)..L, g' y * h y) + ∫ y in (0 : ℝ)..L, g y * g y = 0 := by
    rw [← intervalIntegral.integral_add i1 i2, intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (i1.add i2)]
    simp [hh0, hhL]
  have hsq : ∫ y in (0 : ℝ)..L, g y * g y = ∫ y in (0 : ℝ)..L, g y ^ 2 := by
    congr 1; funext y; ring
  have hmono : ∫ y in (0 : ℝ)..L, -(g' y * h y) ≤
      ∫ y in (0 : ℝ)..L, (a / 2 * g' y ^ 2 + 1 / (2 * a) * h y ^ 2) := by
    apply intervalIntegral.integral_mono_on hL.le i1.neg ((i3.const_mul _).add (i4.const_mul _))
    intro y _
    show -(g' y * h y) ≤ _
    have h1 : 0 ≤ (a * g' y + h y) ^ 2 / (2 * a) := by positivity
    have h2 : (a * g' y + h y) ^ 2 / (2 * a) =
        a / 2 * g' y ^ 2 + 1 / (2 * a) * h y ^ 2 + g' y * h y := by
      field_simp; ring
    linarith
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add (i3.const_mul _) (i4.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  have h3 : 1 / (2 * a) * ∫ y in (0 : ℝ)..L, h y ^ 2 ≤ 1 / 2 * ∫ y in (0 : ℝ)..L, g y ^ 2 := by
    have := mul_le_mul_of_nonneg_left hdir (by positivity : (0 : ℝ) ≤ 1 / (2 * a))
    calc _ ≤ 1 / (2 * a) * (a * ∫ y in (0 : ℝ)..L, g y ^ 2) := this
      _ = _ := by field_simp
  linarith

/-- Splitting an integral over `[0, 1]` at the midpoint and reflecting the second half. -/
lemma half {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ y in (0 : ℝ)..1, φ y = ∫ y in (0 : ℝ)..(1 / 2), (φ y + φ (1 - y)) := by
  rw [intervalIntegral.integral_add (hφ.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun y => φ (1 - y)).intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left (fun y => φ y) 1]
  norm_num
  rw [intervalIntegral.integral_add_adjacent_intervals (hφ.intervalIntegrable _ _) (hφ.intervalIntegrable _ _)]

/-- Zero at both ends and zero mean on `[0, 1]`. -/
lemma dirichlet_mean {m M : ℝ → ℝ} (hm : ∀ y, HasDerivAt m (M y) y) (hM : Continuous M)
    (h0 : m 0 = 0) (h1 : m 1 = 0) (hmean : ∫ y in (0 : ℝ)..1, m y = 0) :
    4 * π ^ 2 * ∫ y in (0 : ℝ)..1, m y ^ 2 ≤ ∫ y in (0 : ℝ)..1, M y ^ 2 := by
  have hmc : Continuous m := continuous_iff_continuousAt.2 fun y => (hm y).continuousAt
  have hrefl : ∀ y, HasDerivAt (fun y => m (1 - y)) (-M (1 - y)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub 1
    have h2 : HasDerivAt (fun y => m (1 - y)) (M (1 - y) * -1) y := (hm (1 - y)).comp y h1
    exact h2.congr_deriv (by ring)
  have he : ∀ y, HasDerivAt (fun y => (m y + m (1 - y)) / 2) ((M y - M (1 - y)) / 2) y := by
    intro y
    have h2 : HasDerivAt (fun y => (m y + m (1 - y)) / 2) ((M y + -M (1 - y)) / 2) y :=
      ((hm y).add (hrefl y)).div_const 2
    exact h2.congr_deriv (by ring)
  have ho : ∀ y, HasDerivAt (fun y => (m y - m (1 - y)) / 2) ((M y + M (1 - y)) / 2) y := by
    intro y
    have h2 : HasDerivAt (fun y => (m y - m (1 - y)) / 2) ((M y - -M (1 - y)) / 2) y :=
      ((hm y).sub (hrefl y)).div_const 2
    exact h2.congr_deriv (by ring)
  have hemean : ∫ y in (0 : ℝ)..(1 / 2), (m y + m (1 - y)) / 2 = 0 := by
    rw [intervalIntegral.integral_div, ← half hmc, hmean]; simp
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have He := neumann hhalf he (by fun_prop) hemean
  have Ho := dirichlet hhalf ho (by fun_prop) (by simp [h0, h1]) (by norm_num)
  have i : ∀ {φ : ℝ → ℝ}, Continuous φ → IntervalIntegrable φ volume 0 (1 / 2) :=
    fun hφ => hφ.intervalIntegrable _ _
  have e1 : ∫ y in (0 : ℝ)..1, m y ^ 2 =
      2 * (∫ y in (0 : ℝ)..(1 / 2), ((m y + m (1 - y)) / 2) ^ 2) +
      2 * ∫ y in (0 : ℝ)..(1 / 2), ((m y - m (1 - y)) / 2) ^ 2 := by
    rw [half (φ := fun y => m y ^ 2) (by fun_prop), ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i (by fun_prop)) (i (by fun_prop))]
    congr 1; funext y; ring
  have e2 : ∫ y in (0 : ℝ)..1, M y ^ 2 =
      2 * (∫ y in (0 : ℝ)..(1 / 2), ((M y - M (1 - y)) / 2) ^ 2) +
      2 * ∫ y in (0 : ℝ)..(1 / 2), ((M y + M (1 - y)) / 2) ^ 2 := by
    rw [half (φ := fun y => M y ^ 2) (by fun_prop), ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i (by fun_prop)) (i (by fun_prop))]
    congr 1; funext y; ring
  rw [e1, e2]
  have hpi := Real.pi_pos
  have hc : (1 / 2 / π) ^ 2 = 1 / (4 * π ^ 2) := by field_simp; ring
  rw [hc] at He Ho
  have hp : 0 < 4 * π ^ 2 := by positivity
  have He' := mul_le_mul_of_nonneg_left He hp.le
  have Ho' := mul_le_mul_of_nonneg_left Ho hp.le
  rw [← mul_assoc, mul_one_div_cancel hp.ne', one_mul] at He' Ho'
  linarith

/-- Double integral over the unit square. -/
def dbl (F : ℝ × ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F (x, y)

lemma cont_inner {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    Continuous fun x => ∫ y in (0 : ℝ)..1, F (x, y) :=
  continuous_parametric_intervalIntegral_of_continuous' (f := fun x y => F (x, y))
    (hF.comp (continuous_fst.prodMk continuous_snd)) 0 1

lemma cont_inner' {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    Continuous fun y => ∫ x in (0 : ℝ)..1, F (x, y) :=
  cont_inner (F := fun p => F (p.2, p.1)) (by fun_prop)

lemma dbl_add {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) :
    dbl (fun p => F p + G p) = dbl F + dbl G := by
  unfold dbl
  rw [← intervalIntegral.integral_add ((cont_inner hF).intervalIntegrable _ _)
    ((cont_inner hG).intervalIntegrable _ _)]
  congr 1; funext x
  exact intervalIntegral.integral_add
    ((by fun_prop : Continuous fun y => F (x, y)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun y => G (x, y)).intervalIntegrable _ _)

lemma dbl_sub {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) :
    dbl (fun p => F p - G p) = dbl F - dbl G := by
  unfold dbl
  rw [← intervalIntegral.integral_sub ((cont_inner hF).intervalIntegrable _ _)
    ((cont_inner hG).intervalIntegrable _ _)]
  congr 1; funext x
  exact intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun y => F (x, y)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun y => G (x, y)).intervalIntegrable _ _)

lemma dbl_const_mul (c : ℝ) (F : ℝ × ℝ → ℝ) : dbl (fun p => c * F p) = c * dbl F := by
  unfold dbl
  simp only [intervalIntegral.integral_const_mul]

lemma dbl_swap {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    dbl F = ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F (x, y) := by
  unfold dbl
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply MeasureTheory.integral_integral_swap (f := fun x y => F (x, y))
  rw [MeasureTheory.Measure.prod_restrict]
  have h : MeasureTheory.IntegrableOn F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      ((volume : MeasureTheory.Measure ℝ).prod (volume : MeasureTheory.Measure ℝ)) :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact h.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

lemma dbl_mono {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∫ y in (0 : ℝ)..1, F (x, y) ≤ ∫ y in (0 : ℝ)..1, G (x, y)) :
    dbl F ≤ dbl G :=
  intervalIntegral.integral_mono_on zero_le_one ((cont_inner hF).intervalIntegrable _ _)
    ((cont_inner hG).intervalIntegrable _ _) h

lemma dbl_mono' {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ y ∈ Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..1, F (x, y) ≤ ∫ x in (0 : ℝ)..1, G (x, y)) :
    dbl F ≤ dbl G := by
  rw [dbl_swap hF, dbl_swap hG]
  exact intervalIntegral.integral_mono_on zero_le_one ((cont_inner' hF).intervalIntegrable _ _)
    ((cont_inner' hG).intervalIntegrable _ _) h

lemma dbl_snd (φ : ℝ → ℝ) : dbl (fun p => φ p.2) = ∫ y in (0 : ℝ)..1, φ y := by
  unfold dbl
  simp

lemma dbl_cross {F : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} (hF : Continuous F) (hφ : Continuous φ) :
    dbl (fun p => F p * φ p.2) = ∫ y in (0 : ℝ)..1, (∫ x in (0 : ℝ)..1, F (x, y)) * φ y := by
  rw [dbl_swap (by fun_prop)]
  congr 1; funext y
  simp only [intervalIntegral.integral_mul_const]

lemma hasDerivAt_fst {u : ℝ × ℝ → ℝ} (hu : Differentiable ℝ u) (x y : ℝ) :
    HasDerivAt (fun s => u (s, y)) (fderiv ℝ u (x, y) (1, 0)) x := by
  have h1 : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact (hu (x, y)).hasFDerivAt.comp_hasDerivAt x h1

lemma hasDerivAt_snd {u : ℝ × ℝ → ℝ} (hu : Differentiable ℝ u) (x y : ℝ) :
    HasDerivAt (fun s => u (x, s)) (fderiv ℝ u (x, y) (0, 1)) y := by
  have h1 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact (hu (x, y)).hasFDerivAt.comp_hasDerivAt y h1

/-- The inequality with the constant `1 / (2 π ^ 2)`. -/
lemma poincare {u : ℝ × ℝ → ℝ} (hu : Admissible u) :
    sqNorm u ≤ 1 / (2 * π ^ 2) * energy u := by
  obtain ⟨hC1, hbd, havg⟩ := hu
  have hdiff : Differentiable ℝ u := hC1.differentiable (by simp)
  have huc : Continuous u := hC1.continuous
  have hfd : Continuous (fderiv ℝ u) := hC1.continuous_fderiv (by simp)
  obtain ⟨ux, hux⟩ : ∃ ux : ℝ × ℝ → ℝ, ux = fun p => fderiv ℝ u p (1, 0) := ⟨_, rfl⟩
  obtain ⟨uy, huy⟩ : ∃ uy : ℝ × ℝ → ℝ, uy = fun p => fderiv ℝ u p (0, 1) := ⟨_, rfl⟩
  have huxc : Continuous ux := by rw [hux]; exact hfd.clm_apply continuous_const
  have huyc : Continuous uy := by rw [huy]; exact hfd.clm_apply continuous_const
  have hdx : ∀ x y, HasDerivAt (fun s => u (s, y)) (ux (x, y)) x := by
    intro x y; rw [hux]; exact hasDerivAt_fst hdiff x y
  have hdy : ∀ x y, HasDerivAt (fun s => u (x, s)) (uy (x, y)) y := by
    intro x y; rw [huy]; exact hasDerivAt_snd hdiff x y
  have hen : energy u = dbl (fun p => ux p ^ 2 + uy p ^ 2) := by rw [hux, huy]; rfl
  have hsq : sqNorm u = dbl (fun p => u p ^ 2) := rfl
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, m = fun y => ∫ x in (0 : ℝ)..1, u (x, y) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ → ℝ, M = fun y => ∫ x in (0 : ℝ)..1, uy (x, y) := ⟨_, rfl⟩
  have hmy : ∀ y, ∫ x in (0 : ℝ)..1, u (x, y) = m y := fun y => by rw [hm]
  have hMy : ∀ y, ∫ x in (0 : ℝ)..1, uy (x, y) = M y := fun y => by rw [hM]
  have hMc : Continuous M := by rw [hM]; exact cont_inner' huyc
  have hmder : ∀ y, HasDerivAt m (M y) y := by
    intro y0
    obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (y0 - 1) (y0 + 1))).exists_bound_of_continuousOn
        huyc.continuousOn
    rw [hm, hM]
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y x => u (x, y)) (F' := fun y x => uy (x, y)) (bound := fun _ => K)
      (s := Ioo (y0 - 1) (y0 + 1))
      (Ioo_mem_nhds (by linarith) (by linarith))
      (Filter.Eventually.of_forall fun y =>
        (by fun_prop : Continuous fun x => u (x, y)).aestronglyMeasurable)
      ((by fun_prop : Continuous fun x => u (x, y0)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x => uy (x, y0)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ht y hy => by
        rw [uIoc_of_le zero_le_one] at ht
        exact hK (t, y) ⟨⟨ht.1.le, ht.2⟩, ⟨hy.1.le, hy.2.le⟩⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun t _ y _ => hdy t y)).2
  have hmc : Continuous m := continuous_iff_continuousAt.2 fun y => (hmder y).continuousAt
  have hm0 : m 0 = 0 := by
    rw [← hmy]
    have h := intervalIntegral.integral_congr (μ := volume) (f := fun x => u (x, 0))
      (g := fun _ => (0 : ℝ)) (a := 0) (b := 1)
      (fun x hx => by rw [uIcc_of_le zero_le_one] at hx; exact (hbd x hx).1)
    simpa using h
  have hm1 : m 1 = 0 := by
    rw [← hmy]
    have h := intervalIntegral.integral_congr (μ := volume) (f := fun x => u (x, 1))
      (g := fun _ => (0 : ℝ)) (a := 0) (b := 1)
      (fun x hx => by rw [uIcc_of_le zero_le_one] at hx; exact (hbd x hx).2)
    simpa using h
  have hmean : ∫ y in (0 : ℝ)..1, m y = 0 := by
    rw [hm, ← dbl_swap huc]; exact havg
  have hC := dirichlet_mean hmder hMc hm0 hm1 hmean
  have hpi := Real.pi_pos
  have epi : (1 / π) ^ 2 = 1 / π ^ 2 := by ring
  have h1 : dbl (fun p => (u p - m p.2) ^ 2) ≤ 1 / π ^ 2 * dbl (fun p => (uy p - M p.2) ^ 2) := by
    rw [← dbl_const_mul]
    apply dbl_mono (by fun_prop) (by fun_prop)
    intro x hx
    have := dirichlet (L := 1) one_pos (f := fun y => u (x, y) - m y)
      (f' := fun y => uy (x, y) - M y) (fun y => (hdy x y).sub (hmder y)) (by fun_prop)
      (by simp [hm0, (hbd x hx).1]) (by simp [hm1, (hbd x hx).2])
    rw [epi] at this
    rw [intervalIntegral.integral_const_mul]
    exact this
  have h2 : dbl (fun p => (u p - m p.2) ^ 2) ≤ 1 / π ^ 2 * dbl (fun p => ux p ^ 2) := by
    rw [← dbl_const_mul]
    apply dbl_mono' (by fun_prop) (by fun_prop)
    intro y hy
    have := neumann (L := 1) one_pos (g := fun x => u (x, y) - m y)
      (g' := fun x => ux (x, y)) (fun x => (hdx x y).sub_const (m y)) (by fun_prop) (by
        rw [intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun x => u (x, y)).intervalIntegrable _ _)
          intervalIntegrable_const, hmy]
        simp)
    rw [epi] at this
    rw [intervalIntegral.integral_const_mul]
    exact this
  have e1 : dbl (fun p => (u p - m p.2) ^ 2) =
      dbl (fun p => u p ^ 2) - ∫ y in (0 : ℝ)..1, m y ^ 2 := by
    have : (fun p : ℝ × ℝ => (u p - m p.2) ^ 2) =
        fun p => (u p ^ 2 - 2 * (u p * m p.2)) + m p.2 ^ 2 := by funext p; ring
    rw [this, dbl_add (by fun_prop) (by fun_prop), dbl_sub (by fun_prop) (by fun_prop),
      dbl_const_mul, dbl_snd (fun y => m y ^ 2), dbl_cross huc hmc]
    simp only [hmy]
    have : ∫ y in (0 : ℝ)..1, m y * m y = ∫ y in (0 : ℝ)..1, m y ^ 2 := by
      congr 1; funext y; ring
    rw [this]; ring
  have e2 : dbl (fun p => (uy p - M p.2) ^ 2) =
      dbl (fun p => uy p ^ 2) - ∫ y in (0 : ℝ)..1, M y ^ 2 := by
    have : (fun p : ℝ × ℝ => (uy p - M p.2) ^ 2) =
        fun p => (uy p ^ 2 - 2 * (uy p * M p.2)) + M p.2 ^ 2 := by funext p; ring
    rw [this, dbl_add (by fun_prop) (by fun_prop), dbl_sub (by fun_prop) (by fun_prop),
      dbl_const_mul, dbl_snd (fun y => M y ^ 2), dbl_cross huyc hMc]
    simp only [hMy]
    have : ∫ y in (0 : ℝ)..1, M y * M y = ∫ y in (0 : ℝ)..1, M y ^ 2 := by
      congr 1; funext y; ring
    rw [this]; ring
  rw [e1] at h1 h2
  rw [e2] at h1
  rw [hsq, hen, dbl_add (by fun_prop) (by fun_prop)]
  have hA : 0 ≤ ∫ y in (0 : ℝ)..1, m y ^ 2 := intervalIntegral.integral_nonneg zero_le_one fun y _ => sq_nonneg _
  generalize dbl (fun p => u p ^ 2) = U at *
  generalize dbl (fun p => ux p ^ 2) = X at *
  generalize dbl (fun p => uy p ^ 2) = Y at *
  generalize (∫ y in (0 : ℝ)..1, m y ^ 2) = A at *
  generalize (∫ y in (0 : ℝ)..1, M y ^ 2) = B at *
  have hp2 : 0 < π ^ 2 := by positivity
  have h1' := mul_le_mul_of_nonneg_left h1 hp2.le
  have h2' := mul_le_mul_of_nonneg_left h2 hp2.le
  rw [← mul_assoc, mul_one_div_cancel hp2.ne', one_mul] at h1' h2'
  have hpA : 0 ≤ π ^ 2 * A := by positivity
  rw [show 1 / (2 * π ^ 2) * (X + Y) = (X + Y) / (2 * π ^ 2) by ring, le_div_iff₀ (by positivity)]
  linarith

lemma int_cos : ∫ x in (0 : ℝ)..1, Real.cos (π * x) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) Real.pi_ne_zero]
  simp

lemma int_sin_sq : ∫ y in (0 : ℝ)..1, Real.sin (π * y) ^ 2 = 1 / 2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.sin t ^ 2) Real.pi_ne_zero,
    integral_sin_sq]
  have := Real.pi_pos
  simp
  field_simp

lemma int_cos_sq : ∫ y in (0 : ℝ)..1, Real.cos (π * y) ^ 2 = 1 / 2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t ^ 2) Real.pi_ne_zero,
    integral_cos_sq]
  have := Real.pi_pos
  simp
  field_simp

lemma ext_admissible : Admissible extremal := by
  refine ⟨?_, ?_, ?_⟩
  · unfold extremal; fun_prop
  · intro x _; simp [extremal]
  · simp only [extremal, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      int_cos]
    simp

lemma ext_sqNorm : sqNorm extremal = 1 / 4 := by
  simp only [sqNorm, extremal, mul_pow, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, int_sin_sq, int_cos_sq]
  norm_num

lemma ext_energy : energy extremal = π ^ 2 / 2 := by
  have hd : Differentiable ℝ extremal := ext_admissible.1.differentiable (by simp)
  have ex : ∀ x y, fderiv ℝ extremal (x, y) (1, 0) =
      -(π * Real.sin (π * x)) * Real.sin (π * y) := by
    intro x y
    have hlin : HasDerivAt (fun s : ℝ => π * s) π x := by
      simpa using (hasDerivAt_id x).const_mul π
    have h0 : HasDerivAt (fun s => Real.cos (π * s) * Real.sin (π * y))
        (-(π * Real.sin (π * x)) * Real.sin (π * y)) x :=
      (hlin.cos.mul_const (Real.sin (π * y))).congr_deriv (by ring)
    have h : HasDerivAt (fun s => extremal (s, y))
        (-(π * Real.sin (π * x)) * Real.sin (π * y)) x := h0
    exact (hasDerivAt_fst hd x y).unique h
  have ey : ∀ x y, fderiv ℝ extremal (x, y) (0, 1) =
      Real.cos (π * x) * (π * Real.cos (π * y)) := by
    intro x y
    have hlin : HasDerivAt (fun s : ℝ => π * s) π y := by
      simpa using (hasDerivAt_id y).const_mul π
    have h0 : HasDerivAt (fun s => Real.cos (π * x) * Real.sin (π * s))
        (Real.cos (π * x) * (π * Real.cos (π * y))) y :=
      (hlin.sin.const_mul (Real.cos (π * x))).congr_deriv (by ring)
    have h : HasDerivAt (fun s => extremal (x, s))
        (Real.cos (π * x) * (π * Real.cos (π * y))) y := h0
    exact (hasDerivAt_snd hd x y).unique h
  have inner : ∀ x : ℝ, ∫ y in (0 : ℝ)..1,
      ((-(π * Real.sin (π * x)) * Real.sin (π * y)) ^ 2 +
        (Real.cos (π * x) * (π * Real.cos (π * y))) ^ 2) = π ^ 2 / 2 := by
    intro x
    have e : ∀ y : ℝ, (-(π * Real.sin (π * x)) * Real.sin (π * y)) ^ 2 +
        (Real.cos (π * x) * (π * Real.cos (π * y))) ^ 2 =
        π ^ 2 * Real.sin (π * x) ^ 2 * Real.sin (π * y) ^ 2 +
        π ^ 2 * Real.cos (π * x) ^ 2 * Real.cos (π * y) ^ 2 := fun y => by ring
    simp only [e]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun y : ℝ =>
        π ^ 2 * Real.sin (π * x) ^ 2 * Real.sin (π * y) ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun y : ℝ =>
        π ^ 2 * Real.cos (π * x) ^ 2 * Real.cos (π * y) ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      int_sin_sq, int_cos_sq]
    linear_combination (π ^ 2 / 2) * Real.sin_sq_add_cos_sq (π * x)
  simp only [energy, ex, ey, inner]
  simp

end

end OMA.P357028

theorem OMA.solution : type_of% @OMA.S_mo_357028.main := by
  have hs := OMA.P357028.ext_sqNorm
  have he := OMA.P357028.ext_energy
  have hpi := Real.pi_pos
  refine ⟨⟨fun u hu => OMA.P357028.poincare hu, fun C hC => ?_⟩,
    OMA.P357028.ext_admissible, ?_⟩
  · have := hC _ OMA.P357028.ext_admissible
    rw [hs, he] at this
    rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [hs, he]
    field_simp
    norm_num
