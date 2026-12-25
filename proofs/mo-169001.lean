import OMAStatements.S_mo_169001
import Mathlib

section
open MeasureTheory

private lemma D (k : ℕ) (f : ℂ → ℂ) (d : ℂ) (x : ℝ) (hf : ∀ z, HasDerivAt f d z) :
    deriv (deriv fun s : ℝ => (f s ^ k).re) x = (k * ((k - 1 : ℕ) * f x ^ (k - 2) * d) * d).re := by
  rw [show deriv (fun s : ℝ => (f s ^ k).re) = _ from
    funext fun s => ((hf s).fun_pow k).real_of_complex.deriv]
  exact ((((hf x).fun_pow _).const_mul _).mul_const d).real_of_complex.deriv

theorem OMA.solution : type_of% @OMA.S_mo_169001.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Trivial monotonicity for α ≤ 0.
    intro E alpha halpha hnn hmono a ha b hb hab
    exact mul_le_mul (Real.rpow_le_rpow (le_of_lt ha) hab (by linarith)) (hmono ha hb hab) (hnn a ha)
      (Real.rpow_nonneg (le_of_lt hb) _)
  · -- 2. Exact differential criterion for r^{-α} ∫_0^r g(s) ds.
    intro g alpha r hg hr
    refine ⟨((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).fun_mul
      (hg.integral_hasStrictDerivAt 0 r).hasDerivAt).congr_deriv ?_, ?_⟩
    · rw [show r ^ (-alpha) = r ^ (-alpha - 1) * r by rw [← Real.rpow_add_one hr.ne', sub_add_cancel]]
      ring
    · rw [mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]
  · -- 3. Symmetric/skew decomposition and Frobenius orthogonality.
    intro n M
    let e := (1 / 2 : ℝ) • (M + M.transpose)
    let w := (1 / 2 : ℝ) • (M - M.transpose)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; simp [add_comm]; ring
    · ext i j; simp; ring
    · ext i j; simp; ring
    · simp; ring
    · have h1 : ∑ i : Fin n, ∑ j : Fin n, M j i ^ 2 = ∑ i : Fin n, ∑ j : Fin n, M i j ^ 2 :=
        Finset.sum_comm
      have h2 : ∑ i : Fin n, ∑ j : Fin n, (e i j ^ 2 + w i j ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n, (M i j ^ 2 / 2 + M j i ^ 2 / 2) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [e, w]; ring
      simp only [Finset.sum_add_distrib, ← Finset.sum_div] at h2
      linarith
    · intro hskew
      ext i j
      have := congrFun₂ hskew i j
      simp at this ⊢
      linarith
  · -- 4. Coercive linear energy positivity on symmetric gradient.
    intro n A lam M hlam hcoerc hzero
    let e := (1 / 2 : ℝ) • (M + M.transpose)
    have hbd := hcoerc e (by ext i j; simp [e, add_comm])
    have hsq_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, e i j ^ 2 := by positivity
    refine ⟨(mul_nonneg hlam.le hsq_nn).trans hbd, fun hz => ?_, fun he0 => by rw [he0]; simp⟩
    have hsum0 : ∑ i : Fin n, ∑ j : Fin n, e i j ^ 2 = 0 := le_antisymm (by nlinarith) hsq_nn
    ext i j
    have h1 := Finset.single_le_sum (fun j _ => sq_nonneg (e i j)) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum
      (fun i _ => Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (e i j)) (Finset.mem_univ i)
    simp only [Matrix.zero_apply]
    nlinarith
  · -- 5. Constant-density ball scaling.
    intro n c alpha r hr
    have hscale : ∀ t : ℝ, 0 < t →
        (∫ _x in Metric.ball (0 : Fin n → ℝ) t, c) =
          t ^ n * ∫ _y in Metric.ball (0 : Fin n → ℝ) 1, c := by
      intro t ht
      rw [setIntegral_const, setIntegral_const, Measure.real, Measure.real,
        Measure.addHaar_ball_of_pos _ _ ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.le _),
        Module.finrank_fin_fun, smul_eq_mul, smul_eq_mul, mul_assoc]
    refine ⟨hscale r hr, fun hc halpha a ha b hb hab => ?_, fun hn hc halpha a ha b hb hab => ?_⟩ <;>
      dsimp only <;>
      rw [hscale a ha, hscale b hb, ← mul_assoc, ← mul_assoc, ← Real.rpow_natCast a n,
        ← Real.rpow_natCast b n, ← Real.rpow_add ha, ← Real.rpow_add hb]
    · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (le_of_lt ha) hab (by linarith))
        (setIntegral_nonneg measurableSet_ball fun _ _ => hc)
    · refine mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_neg ha hab (by linarith)) ?_
      rw [setIntegral_const, smul_eq_mul]
      exact mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
        measure_ball_lt_top.ne) hc
  · -- 6. 1D harmonic function monotonicity.
    intro a b alpha r hr
    have hval : ∀ t : ℝ, 0 < t →
        t ^ (-alpha) * (∫ x in (-t)..t, (deriv (fun s : ℝ => a * s + b) x) ^ 2) =
          2 * a ^ 2 * t ^ (1 - alpha) := by
      intro t ht
      rw [show deriv (fun t : ℝ => a * t + b) = fun _ => a from
        funext fun x => ((hasDerivAt_const_mul a).add_const b).deriv, intervalIntegral.integral_const, smul_eq_mul, sub_eq_neg_add (1 : ℝ),
        Real.rpow_add ht, Real.rpow_one]
      ring
    refine ⟨hval r hr, fun halpha s hs t ht hst => ?_⟩
    dsimp only
    rw [hval s hs, hval t ht]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_of_lt hs) hst (by linarith)) (by positivity)
  · -- 7. 2D harmonic monomials Re((x+iy)^k) and exact polar Dirichlet monotonicity.
    intro k alpha r hk hr
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hval : ∀ t : ℝ, 0 < t →
        t ^ (-alpha) * (∫ s in (0 : ℝ)..t, ∫ _θ in (0 : ℝ)..(2 * Real.pi),
          ((k : ℝ) ^ 2 * s ^ (2 * k - 2)) * s) =
          Real.pi * (k : ℝ) * t ^ (2 * (k : ℝ) - alpha) := by
      intro t ht
      have hinner : ∀ s : ℝ,
          (∫ _θ in (0 : ℝ)..(2 * Real.pi), ((k : ℝ) ^ 2 * s ^ (2 * k - 2)) * s) =
            2 * Real.pi * (k : ℝ) ^ 2 * s ^ (2 * k - 1) := by
        intro s
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_assoc ((k : ℝ) ^ 2), ← pow_succ,
          show 2 * k - 2 + 1 = 2 * k - 1 by omega]
        ring
      simp_rw [hinner, intervalIntegral.integral_const_mul]
      rw [integral_pow]
      rw [show 2 * k - 1 + 1 = 2 * k by omega, zero_pow (by omega), sub_zero,
        show ((2 * k - 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring,
        ← show t ^ (-alpha) * t ^ (2 * k) = t ^ (2 * (k : ℝ) - alpha) by
          rw [← Real.rpow_natCast t (2 * k), ← Real.rpow_add ht]; congr 1; push_cast; ring]
      field_simp [hk_pos.ne']
    refine ⟨fun x y => ?_, hval r hr, fun halpha s hs t ht hst => ?_⟩
    · rw [D k (· + y * Complex.I) 1 x fun z => (hasDerivAt_id' z).add_const _,
        D k (x + · * Complex.I) _ y fun _ => (hasDerivAt_mul_const _).const_add _]
      simp
    · dsimp only
      rw [hval s hs, hval t ht]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt hs) hst (by linarith)) (by positivity)
  · -- 8. Radial power Dirichlet energy scaling.
    intro n gamma alpha r hden hr
    have hval : ∀ t : ℝ, 0 < t →
        t ^ (-alpha) * (∫ s in (0 : ℝ)..t, gamma ^ 2 * s ^ (2 * gamma + (n : ℝ) - 3)) =
          (gamma ^ 2 / (2 * gamma + (n : ℝ) - 2)) * t ^ (2 * gamma + (n : ℝ) - 2 - alpha) := by
      intro t ht
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < 2 * gamma + (n : ℝ) - 3)),
        show 2 * gamma + (n : ℝ) - 3 + 1 = 2 * gamma + n - 2 by ring, Real.zero_rpow hden.ne', sub_zero,
        Real.rpow_sub ht _ alpha, Real.rpow_neg ht.le]
      ring
    refine ⟨hval r hr, fun hgam => ?_⟩
    have hc_pos : 0 < gamma ^ 2 / (2 * gamma + (n : ℝ) - 2) := by positivity
    constructor
    · intro hmono
      by_contra hgt
      have h12 := hmono (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) one_le_two
      dsimp only at h12
      rw [hval 1 one_pos, hval 2 two_pos, Real.one_rpow, mul_one] at h12
      nlinarith [Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
        (by linarith : 2 * gamma + (n : ℝ) - 2 - alpha < 0)]
    · intro hle s hs t ht hst
      dsimp only
      rw [hval s hs, hval t ht]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_of_lt hs) hst (by linarith)) hc_pos.le

end
