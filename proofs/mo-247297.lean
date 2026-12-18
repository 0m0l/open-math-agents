import OMAStatements.S_mo_247297

open Filter OMA.S_mo_247297

namespace OMA.P_mo_247297

/-!
## Disproof for MO 247297

Take `n = 2`, `T = 1`, and the smooth linear 1-form `ω(x_0, x_1) = (-x_1, x_0)` (representing the
Lévy area form `x_0 dx_1 - x_1 dx_0`). Define the lacunary complex curve
`z(t) = ∑' k, 2^{-(k+1)} (exp(i · 2π · 4^{k+1} t) - 1)` and `x(t) = (Re z(t), Im z(t))`.

1. Standard dyadic splitting proves `z` is Hölder-`1/2`, hence `x ∈ ⋂_{α < 1/2} C^α([0, 1], ℝ^2)`.
2. For the uniform partition `τ_m` with `N = 4^{m+1}` steps, every term with `k ≥ m` vanishes at
   every partition point `t_j = j / N`. Using discrete orthogonality of roots of unity on `ℤ / N ℤ`,
   `polygonalIntegral ω (τ_m) x = ∑_{k < m} 4^{m - k} sin(2π / 4^{m - k}) ≥ 4 m → +∞`,
   contradicting convergence of `polygonalIntegral ω (τ_m) x` as `mesh (τ_m) = 4^{-(m+1)} → 0`.
-/

private noncomputable def omega0CLM : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ![-v 1, v 0]
      map_add' := fun u v => by
        ext i; fin_cases i
        · simp [Pi.add_apply]; ring
        · simp [Pi.add_apply]
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp [Pi.smul_apply] }

private noncomputable def omega0 : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v => omega0CLM v

private lemma omega0_contDiff : ContDiff ℝ ⊤ omega0 := omega0CLM.contDiff

private lemma norm_exp_I_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsq_le : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [hsq]
    have h1 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      have := sq_le_sq.mpr hsin
      exact this
    have h2 : |θ| ^ 2 = θ ^ 2 := sq_abs θ
    linarith
  exact le_of_pow_le_pow_left₀ (by decide) (abs_nonneg θ) hsq_le

private lemma norm_exp_I_sub_exp_I (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hfac : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_exp_I_sub_one (a - b)

private noncomputable def zTerm (k : ℕ) (t : ℝ) : ℂ :=
  (((2 : ℝ) ^ (k + 1) : ℝ) : ℂ)⁻¹ *
    (Complex.exp (((2 * Real.pi * (4 : ℝ) ^ (k + 1) * t : ℝ) : ℂ) * Complex.I) - 1)

private noncomputable def zPath (t : ℝ) : ℂ := ∑' k : ℕ, zTerm k t

private lemma norm_zTerm_le (k : ℕ) (t : ℝ) : ‖zTerm k t‖ ≤ ((2 : ℝ) ^ k)⁻¹ := by
  dsimp only [zTerm]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 : ‖Complex.exp (((2 * Real.pi * (4 : ℝ) ^ (k + 1) * t : ℝ) : ℂ) * Complex.I) - 1‖ ≤ 2 := by
    calc ‖Complex.exp (((2 * Real.pi * (4 : ℝ) ^ (k + 1) * t : ℝ) : ℂ) * Complex.I) - 1‖
        ≤ ‖Complex.exp (((2 * Real.pi * (4 : ℝ) ^ (k + 1) * t : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
  calc ((2 : ℝ) ^ (k + 1))⁻¹ *
        ‖Complex.exp (((2 * Real.pi * (4 : ℝ) ^ (k + 1) * t : ℝ) : ℂ) * Complex.I) - 1‖
      ≤ ((2 : ℝ) ^ (k + 1))⁻¹ * 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ((2 : ℝ) ^ k)⁻¹ := by rw [pow_succ]; field_simp

private lemma summable_zTerm (t : ℝ) : Summable (fun k => zTerm k t) :=
  Summable.of_norm_bounded (by simpa [one_div, inv_pow] using summable_geometric_two)
    (fun k => norm_zTerm_le k t)

private lemma norm_zPath_le (t : ℝ) : ‖zPath t‖ ≤ 2 := by
  calc ‖zPath t‖ ≤ ∑' k : ℕ, ‖zTerm k t‖ :=
        norm_tsum_le_tsum_norm (summable_zTerm t).norm
    _ ≤ ∑' k : ℕ, ((2 : ℝ) ^ k)⁻¹ := by
        exact Summable.tsum_le_tsum (fun k => norm_zTerm_le k t) (summable_zTerm t).norm
          (by simpa [one_div, inv_pow] using summable_geometric_two)
    _ = 2 := by simpa [one_div, inv_pow] using tsum_geometric_two

private lemma zPath_holder_half (s t : ℝ) :
    ‖zPath t - zPath s‖ ≤ (4 * Real.pi + 4) * Real.sqrt |t - s| := by
  set d := |t - s|
  by_cases hd0 : d = 0
  · have hts : t = s := by
      have : t - s = 0 := abs_eq_zero.mp hd0
      linarith
    subst hts
    rw [sub_self, norm_zero, hd0, Real.sqrt_zero, mul_zero]
  · have hd_pos : 0 < d := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd0)
    by_cases hd1 : 1 ≤ d
    · have hsq : 1 ≤ Real.sqrt d := by
        simpa using Real.sqrt_le_sqrt hd1
      have htri : ‖zPath t - zPath s‖ ≤ 4 := by
        calc ‖zPath t - zPath s‖ ≤ ‖zPath t‖ + ‖zPath s‖ := norm_sub_le _ _
          _ ≤ 2 + 2 := add_le_add (norm_zPath_le t) (norm_zPath_le s)
          _ = 4 := by norm_num
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith
    · push Not at hd1
      have h1d : 1 < 1 / d := one_lt_one_div hd_pos hd1
      have hex : ∃ m : ℕ, 1 / d < (4 : ℝ) ^ m := by
        have hnat : ∀ k : ℕ, (k : ℝ) ≤ (4 : ℝ) ^ k := by
          intro k
          induction k with
          | zero => norm_num
          | succ k ih =>
            push_cast
            have hk : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            rw [pow_succ]
            linarith
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / d)
        exact ⟨m, lt_of_lt_of_le hm (hnat m)⟩
      classical
      let m := Nat.find hex
      have hm_gt : 1 / d < (4 : ℝ) ^ m := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, pow_zero] at hm_gt
        linarith
      let K := m - 1
      have hK_succ : K + 1 = m := by omega
      have hK_le : (4 : ℝ) ^ K ≤ 1 / d := by
        by_contra hgt
        push Not at hgt
        exact Nat.find_min hex (show K < m by omega) hgt
      have hK_gt : 1 / d < (4 : ℝ) ^ (K + 1) := hK_succ.symm ▸ hm_gt
      have hdiff_eq : zPath t - zPath s = ∑' k : ℕ, (zTerm k t - zTerm k s) :=
        ((summable_zTerm t).tsum_sub (summable_zTerm s)).symm
      have hsum_diff : Summable (fun k => zTerm k t - zTerm k s) :=
        (summable_zTerm t).sub (summable_zTerm s)
      have hsplit := hsum_diff.sum_add_tsum_nat_add K
      rw [hdiff_eq, ← hsplit]
      have hhead_term : ∀ k : ℕ,
          ‖zTerm k t - zTerm k s‖ ≤ 2 * Real.pi * d * (2 : ℝ) ^ (k + 1) := by
        intro k
        have hsub : zTerm k t - zTerm k s =
            (((2 : ℝ) ^ (k + 1) : ℝ) : ℂ)⁻¹ *
              (Complex.exp (((2 * Real.pi * (4 : ℝ) ^ (k + 1) * t : ℝ) : ℂ) * Complex.I) -
               Complex.exp (((2 * Real.pi * (4 : ℝ) ^ (k + 1) * s : ℝ) : ℂ) * Complex.I)) := by
          dsimp only [zTerm]; ring
        rw [hsub, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hlip := norm_exp_I_sub_exp_I (2 * Real.pi * (4 : ℝ) ^ (k + 1) * t)
          (2 * Real.pi * (4 : ℝ) ^ (k + 1) * s)
        have habs : |2 * Real.pi * (4 : ℝ) ^ (k + 1) * t - 2 * Real.pi * (4 : ℝ) ^ (k + 1) * s| =
            2 * Real.pi * (4 : ℝ) ^ (k + 1) * d := by
          rw [show 2 * Real.pi * (4 : ℝ) ^ (k + 1) * t - 2 * Real.pi * (4 : ℝ) ^ (k + 1) * s =
            (2 * Real.pi * (4 : ℝ) ^ (k + 1)) * (t - s) by ring,
            abs_mul, abs_of_pos (by positivity)]
        rw [habs] at hlip
        calc ((2 : ℝ) ^ (k + 1))⁻¹ *
              ‖Complex.exp (((2 * Real.pi * (4 : ℝ) ^ (k + 1) * t : ℝ) : ℂ) * Complex.I) -
               Complex.exp (((2 * Real.pi * (4 : ℝ) ^ (k + 1) * s : ℝ) : ℂ) * Complex.I)‖
            ≤ ((2 : ℝ) ^ (k + 1))⁻¹ * (2 * Real.pi * (4 : ℝ) ^ (k + 1) * d) :=
              mul_le_mul_of_nonneg_left hlip (by positivity)
          _ = 2 * Real.pi * d * (2 : ℝ) ^ (k + 1) := by
              have h42 : (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) := by
                rw [← mul_pow]; norm_num
              rw [h42]; field_simp
      have hhead : ‖∑ k ∈ Finset.range K, (zTerm k t - zTerm k s)‖ ≤ 4 * Real.pi * Real.sqrt d := by
        have hsum2 : ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) ≤ 2 * (2 : ℝ) ^ K := by
          induction K with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, pow_succ (2 : ℝ) n]
            linarith
        have h2K : (2 : ℝ) ^ K * Real.sqrt d ≤ 1 := by
          have hsq : ((2 : ℝ) ^ K * Real.sqrt d) ^ 2 ≤ 1 ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hd_pos.le, ← pow_mul, mul_comm K 2, pow_mul]
            norm_num
            have : (4 : ℝ) ^ K * d ≤ 1 := by rwa [le_div_iff₀ hd_pos] at hK_le
            linarith
          exact le_of_pow_le_pow_left₀ (by decide) zero_le_one hsq
        calc ‖∑ k ∈ Finset.range K, (zTerm k t - zTerm k s)‖
            ≤ ∑ k ∈ Finset.range K, ‖zTerm k t - zTerm k s‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range K, 2 * Real.pi * d * (2 : ℝ) ^ (k + 1) :=
              Finset.sum_le_sum fun k _ => hhead_term k
          _ = 2 * Real.pi * d * ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) := by
              rw [← Finset.mul_sum]
          _ ≤ 2 * Real.pi * d * (2 * (2 : ℝ) ^ K) :=
              mul_le_mul_of_nonneg_left hsum2 (by positivity)
          _ = 4 * Real.pi * Real.sqrt d * ((2 : ℝ) ^ K * Real.sqrt d) := by
              have hdsq : d = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt hd_pos.le).symm
              conv_lhs => rw [hdsq]
              ring
          _ ≤ 4 * Real.pi * Real.sqrt d * 1 :=
              mul_le_mul_of_nonneg_left h2K (by positivity)
          _ = 4 * Real.pi * Real.sqrt d := mul_one _
      have htail_term : ∀ j : ℕ, ‖zTerm (j + K) t - zTerm (j + K) s‖ ≤
          ((2 : ℝ) ^ K)⁻¹ * ((2 : ℝ) ^ j)⁻¹ := by
        intro j
        have hsub : zTerm (j + K) t - zTerm (j + K) s =
            (((2 : ℝ) ^ (j + K + 1) : ℝ) : ℂ)⁻¹ *
              (Complex.exp (((2 * Real.pi * (4 : ℝ) ^ (j + K + 1) * t : ℝ) : ℂ) * Complex.I) -
               Complex.exp (((2 * Real.pi * (4 : ℝ) ^ (j + K + 1) * s : ℝ) : ℂ) * Complex.I)) := by
          dsimp only [zTerm]; ring
        rw [hsub, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have h2 : ‖Complex.exp (((2 * Real.pi * (4 : ℝ) ^ (j + K + 1) * t : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((2 * Real.pi * (4 : ℝ) ^ (j + K + 1) * s : ℝ) : ℂ) * Complex.I)‖ ≤ 2 := by
          calc _ ≤ ‖Complex.exp (((2 * Real.pi * (4 : ℝ) ^ (j + K + 1) * t : ℝ) : ℂ) * Complex.I)‖ +
                  ‖Complex.exp (((2 * Real.pi * (4 : ℝ) ^ (j + K + 1) * s : ℝ) : ℂ) * Complex.I)‖ :=
                norm_sub_le _ _
            _ = 2 := by
                rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
        calc ((2 : ℝ) ^ (j + K + 1))⁻¹ * _
            ≤ ((2 : ℝ) ^ (j + K + 1))⁻¹ * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = ((2 : ℝ) ^ K)⁻¹ * ((2 : ℝ) ^ j)⁻¹ := by
              rw [pow_succ, pow_add]; field_simp
      have htail : ‖∑' j : ℕ, (zTerm (j + K) t - zTerm (j + K) s)‖ ≤ 4 * Real.sqrt d := by
        have hsum_tail : Summable (fun j : ℕ => zTerm (j + K) t - zTerm (j + K) s) :=
          (summable_nat_add_iff K).mpr hsum_diff
        have hsum_bd : Summable (fun j : ℕ => ((2 : ℝ) ^ K)⁻¹ * ((2 : ℝ) ^ j)⁻¹) := by
          have hg : Summable (fun j : ℕ => ((2 : ℝ) ^ j)⁻¹) := by
            simpa [one_div, inv_pow] using summable_geometric_two
          exact hg.mul_left _
        have h2K_lo : 1 ≤ 2 * (2 : ℝ) ^ K * Real.sqrt d := by
          have hsq : (1 : ℝ) ^ 2 ≤ (2 * (2 : ℝ) ^ K * Real.sqrt d) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hd_pos.le, ← pow_mul, mul_comm K 2, pow_mul]
            have h1 : 1 < (4 : ℝ) ^ (K + 1) * d := by rwa [div_lt_iff₀ hd_pos] at hK_gt
            rw [pow_succ] at h1
            norm_num at h1 ⊢
            linarith
          exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hsq
        calc ‖∑' j : ℕ, (zTerm (j + K) t - zTerm (j + K) s)‖
            ≤ ∑' j : ℕ, ‖zTerm (j + K) t - zTerm (j + K) s‖ :=
              norm_tsum_le_tsum_norm hsum_tail.norm
          _ ≤ ∑' j : ℕ, ((2 : ℝ) ^ K)⁻¹ * ((2 : ℝ) ^ j)⁻¹ :=
              Summable.tsum_le_tsum htail_term hsum_tail.norm hsum_bd
          _ = ((2 : ℝ) ^ K)⁻¹ * ∑' j : ℕ, ((2 : ℝ) ^ j)⁻¹ := tsum_mul_left
          _ = ((2 : ℝ) ^ K)⁻¹ * 2 := by
              congr 1; simpa [one_div, inv_pow] using tsum_geometric_two
          _ ≤ 4 * Real.sqrt d := by
              have hpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
              rw [inv_mul_le_iff₀ hpos]
              linarith
      calc ‖(∑ k ∈ Finset.range K, (zTerm k t - zTerm k s)) +
            ∑' j : ℕ, (zTerm (j + K) t - zTerm (j + K) s)‖
          ≤ ‖∑ k ∈ Finset.range K, (zTerm k t - zTerm k s)‖ +
            ‖∑' j : ℕ, (zTerm (j + K) t - zTerm (j + K) s)‖ := norm_add_le _ _
        _ ≤ 4 * Real.pi * Real.sqrt d + 4 * Real.sqrt d := add_le_add hhead htail
        _ = (4 * Real.pi + 4) * Real.sqrt d := by ring

private lemma zPath_continuous : Continuous zPath := by
  rw [Metric.continuous_iff]
  intro t ε hε
  let M : ℝ := 4 * Real.pi + 4
  have hM : 0 < M := by have := Real.pi_pos; positivity
  refine ⟨(ε / (2 * M)) ^ 2, by positivity, fun s hs => ?_⟩
  rw [Real.dist_eq] at hs
  rw [dist_eq_norm]
  calc ‖zPath s - zPath t‖
      ≤ M * Real.sqrt |s - t| := zPath_holder_half t s
    _ < M * (ε / (2 * M)) := by
        refine mul_lt_mul_of_pos_left ?_ hM
        rw [Real.sqrt_lt' (by positivity)]
        exact hs
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

private noncomputable def xPath : C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ) where
  toFun t := ![(zPath t.1).re, (zPath t.1).im]
  continuous_toFun := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact Complex.continuous_re.comp (zPath_continuous.comp continuous_subtype_val)
    · exact Complex.continuous_im.comp (zPath_continuous.comp continuous_subtype_val)

private lemma xPath_holder (α : ℝ) (_ : 0 < α) (hα : α < 1 / 2) :
    ∃ C : ℝ, ∀ s t : Set.Icc (0 : ℝ) 1, ‖xPath t - xPath s‖ ≤ C * |(t : ℝ) - (s : ℝ)| ^ α := by
  refine ⟨4 * Real.pi + 4, fun s t => ?_⟩
  have hnorm : ‖xPath t - xPath s‖ ≤ ‖zPath t.1 - zPath s.1‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    fin_cases i
    · simpa [xPath] using Complex.abs_re_le_norm (zPath t.1 - zPath s.1)
    · simpa [xPath] using Complex.abs_im_le_norm (zPath t.1 - zPath s.1)
  have hd_le : |(t : ℝ) - (s : ℝ)| ≤ 1 := by
    have hs := s.2; have ht := t.2
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hrpow : Real.sqrt |(t : ℝ) - (s : ℝ)| ≤ |(t : ℝ) - (s : ℝ)| ^ α := by
    by_cases hd0 : |(t : ℝ) - (s : ℝ)| = 0
    · rw [hd0, Real.sqrt_zero, Real.zero_rpow (by linarith)]
    · rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd0))
        hd_le hα.le
  calc ‖xPath t - xPath s‖ ≤ ‖zPath t.1 - zPath s.1‖ := hnorm
    _ ≤ (4 * Real.pi + 4) * Real.sqrt |(t : ℝ) - (s : ℝ)| := zPath_holder_half s.1 t.1
    _ ≤ (4 * Real.pi + 4) * |(t : ℝ) - (s : ℝ)| ^ α :=
        mul_le_mul_of_nonneg_left hrpow (by have := Real.pi_pos; positivity)

private noncomputable def dyadicPart (m : ℕ) : Partition (1 : ℝ) where
  N := 4 ^ (m + 1)
  hN := by positivity
  pts := fun j => (j.val : ℝ) / (4 : ℝ) ^ (m + 1)
  start_eq := by simp
  end_eq := by simp
  strictMono := fun a b hab => by
    dsimp only
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)

private lemma dyadicPart_mesh (m : ℕ) : (dyadicPart m).mesh = ((4 : ℝ) ^ (m + 1))⁻¹ := by
  unfold Partition.mesh
  have hconst : ∀ j : Fin (dyadicPart m).N,
      (dyadicPart m).pts j.succ - (dyadicPart m).pts j.castSucc = ((4 : ℝ) ^ (m + 1))⁻¹ := by
    intro j
    change ((j.succ.val : ℝ) / (4 : ℝ) ^ (m + 1)) - ((j.castSucc.val : ℝ) / (4 : ℝ) ^ (m + 1)) = _
    rw [Fin.val_succ, Fin.val_castSucc]
    push_cast
    have hne : ((4 : ℝ) ^ (m + 1)) ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [hconst]
  exact Finset.sup'_const _ _

private lemma dyadicPart_mesh_tendsto :
    Tendsto (fun m => (dyadicPart m).mesh) atTop (nhds 0) := by
  simp_rw [dyadicPart_mesh]
  have h1 : Tendsto (fun m : ℕ => ((1 / 4 : ℝ) ^ m)) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 := h1.comp (tendsto_add_atTop_nat 1)
  exact h2.congr fun m => by simp [one_div, inv_pow]

private lemma exp_two_pi_int_mul_I (z : ℤ) :
    Complex.exp (((2 * Real.pi * (z : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
  have heq : (((2 * Real.pi * (z : ℝ) : ℝ) : ℂ) * Complex.I) =
      (z : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [heq, Complex.exp_int_mul_two_pi_mul_I]

private lemma zPath_at_grid (m j : ℕ) :
    zPath ((j : ℝ) / (4 : ℝ) ^ (m + 1)) =
      ∑ k ∈ Finset.range m, zTerm k ((j : ℝ) / (4 : ℝ) ^ (m + 1)) := by
  refine tsum_eq_sum fun k hk => ?_
  simp only [Finset.mem_range, not_lt] at hk
  dsimp only [zTerm]
  have hint : (4 : ℝ) ^ (k + 1) * ((j : ℝ) / (4 : ℝ) ^ (m + 1)) =
      (((4 ^ (k - m) * j : ℕ) : ℤ) : ℝ) := by
    have hk1 : k + 1 = (k - m) + (m + 1) := by omega
    rw [hk1, pow_add]
    have hne : ((4 : ℝ) ^ (m + 1)) ≠ 0 := by positivity
    push_cast
    field_simp
  have harg : 2 * Real.pi * (4 : ℝ) ^ (k + 1) * ((j : ℝ) / (4 : ℝ) ^ (m + 1)) =
      2 * Real.pi * (((4 ^ (k - m) * j : ℕ) : ℤ) : ℝ) := by
    rw [mul_assoc, hint]
  rw [harg, exp_two_pi_int_mul_I, sub_self, mul_zero]

private lemma root_unity_sum_zero (N : ℕ) (hN : 0 < N) (a : ℤ)
    (ha_ne : a ≠ 0) (ha_lt : |a| < N) :
    ∑ j ∈ Finset.range N,
      Complex.exp (((2 * Real.pi * (a : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) = 0 := by
  let ζ : ℂ := Complex.exp (((2 * Real.pi * (a : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)
  have hpow : ∀ j : ℕ,
      Complex.exp (((2 * Real.pi * (a : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
        ζ ^ j := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hpow]
  have hζN : ζ ^ N = 1 := by
    rw [← Complex.exp_nat_mul]
    have hne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have harg : (N : ℂ) * ((((2 * Real.pi * (a : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) =
        (((2 * Real.pi * (a : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; field_simp
    rw [harg, exp_two_pi_int_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have heqC : ((a : ℝ) / (N : ℝ) : ℂ) = (n : ℂ) := by
      apply mul_right_cancel₀ hpi
      have hlhs : ((a : ℝ) / (N : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
          (((2 * Real.pi * (a : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hlhs, hn]
    have heqR : (a : ℝ) / (N : ℝ) = (n : ℝ) := by exact_mod_cast heqC
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have han : (a : ℝ) = (n : ℝ) * (N : ℝ) := (div_eq_iff hNpos.ne').mp heqR
    have hanZ : a = n * (N : ℤ) := by exact_mod_cast han
    have hltR : |(a : ℤ)| < (N : ℤ) := ha_lt
    have hNposZ : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
    rw [hanZ, abs_mul, abs_of_pos hNposZ] at hltR
    have hlt1 : |n| < 1 := by nlinarith
    have h1 := abs_lt.mp hlt1
    have hn0 : n = 0 := by omega
    rw [hn0, zero_mul] at hanZ
    exact ha_ne hanZ
  have hgeom := mul_geom_sum ζ N
  rw [hζN, sub_self] at hgeom
  have hmul : (ζ - 1) * ∑ j ∈ Finset.range N, ζ ^ j = 0 := by
    simpa [mul_comm] using hgeom
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hζ_ne)

private lemma polygonalIntegral_dyadic_exact (m : ℕ) :
    polygonalIntegral omega0 (dyadicPart m) xPath =
      ∑ k ∈ Finset.range m, (4 : ℝ) ^ (m - k) * Real.sin (2 * Real.pi / (4 : ℝ) ^ (m - k)) := by
  let N : ℕ := 4 ^ (m + 1)
  have hNpos : 0 < N := by positivity
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  -- Step 1: Evaluate each segment integral of `omega0` as `Im(conj(z_j) * z_{j+1})`
  have hseg : polygonalIntegral omega0 (dyadicPart m) xPath =
      ∑ j ∈ Finset.range N,
        (starRingEnd ℂ (zPath ((j : ℝ) / (N : ℝ))) *
          zPath (((j + 1 : ℕ) : ℝ) / (N : ℝ))).im := by
    unfold polygonalIntegral
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    set h := (dyadicPart m).pts j.succ - (dyadicPart m).pts j.castSucc
    have hh_pos : 0 < h := sub_pos.mpr ((dyadicPart m).strictMono j.castSucc_lt_succ)
    have hh_ne : h ≠ 0 := hh_pos.ne'
    let z0 := zPath ((j.val : ℝ) / (N : ℝ))
    let z1 := zPath (((j.val + 1 : ℕ) : ℝ) / (N : ℝ))
    have ha : (dyadicPart m).pts j.castSucc ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(dyadicPart m).start_eq.symm.trans_le ((dyadicPart m).strictMono.monotone (Fin.zero_le _)),
        ((dyadicPart m).strictMono.monotone (Fin.le_last _)).trans_eq (dyadicPart m).end_eq⟩
    have hb : (dyadicPart m).pts j.succ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(dyadicPart m).start_eq.symm.trans_le ((dyadicPart m).strictMono.monotone (Fin.zero_le _)),
        ((dyadicPart m).strictMono.monotone (Fin.le_last _)).trans_eq (dyadicPart m).end_eq⟩
    have hconst_integrand : ∀ t : ℝ,
        ∑ i : Fin 2,
          omega0 (xPath ⟨(dyadicPart m).pts j.castSucc, ha⟩ +
            (t / h) • (xPath ⟨(dyadicPart m).pts j.succ, hb⟩ -
              xPath ⟨(dyadicPart m).pts j.castSucc, ha⟩)) i *
          ((xPath ⟨(dyadicPart m).pts j.succ, hb⟩ i -
            xPath ⟨(dyadicPart m).pts j.castSucc, ha⟩ i) / h) =
        (starRingEnd ℂ z0 * z1).im / h := by
      intro t
      have hpts0 : (dyadicPart m).pts j.castSucc = (j.val : ℝ) / (N : ℝ) := by
        change (j.castSucc.val : ℝ) / (4 : ℝ) ^ (m + 1) = (j.val : ℝ) / (N : ℝ)
        rw [Fin.val_castSucc]
        dsimp only [N]; push_cast; rfl
      have hpts1 : (dyadicPart m).pts j.succ = ((j.val + 1 : ℕ) : ℝ) / (N : ℝ) := by
        change (j.succ.val : ℝ) / (4 : ℝ) ^ (m + 1) = ((j.val + 1 : ℕ) : ℝ) / (N : ℝ)
        rw [Fin.val_succ]
        dsimp only [N]; push_cast; rfl
      rw [Fin.sum_univ_two]
      simp only [omega0, omega0CLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, xPath, ContinuousMap.coe_mk, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, hpts0, hpts1]
      dsimp only [z0, z1]
      field_simp
      ring
    simp_rw [hconst_integrand]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_div_cancel₀ _ hh_ne]
  rw [hseg]
  -- Step 2: Shift out the constant `-1` term via telescoping
  let u : ℕ → ℂ := fun j =>
    ∑ k ∈ Finset.range m, (((2 : ℝ) ^ (k + 1) : ℝ) : ℂ)⁻¹ *
      Complex.exp (((2 * Real.pi * (4 : ℝ) ^ (k + 1) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)
  let c : ℝ := ∑ k ∈ Finset.range m, ((2 : ℝ) ^ (k + 1))⁻¹
  have hz_eq : ∀ j : ℕ, zPath ((j : ℝ) / (N : ℝ)) = u j - (c : ℂ) := by
    intro j
    have hNcast : (N : ℝ) = (4 : ℝ) ^ (m + 1) := by dsimp only [N]; push_cast; rfl
    have hNcastC : (N : ℂ) = (4 : ℂ) ^ (m + 1) := by dsimp only [N]; push_cast; rfl
    rw [hNcast, zPath_at_grid m j]
    dsimp only [zTerm, u, c]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_sub, mul_one, hNcastC]
    congr 2; ring
  have hu_per : u N = u 0 := by
    dsimp only [u]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have harg0 : 2 * Real.pi * (4 : ℝ) ^ (k + 1) * ((0 : ℕ) : ℝ) / (N : ℝ) = 0 := by simp
    have hargN : 2 * Real.pi * (4 : ℝ) ^ (k + 1) * (N : ℝ) / (N : ℝ) =
        2 * Real.pi * (((4 ^ (k + 1) : ℕ) : ℤ) : ℝ) := by
      push_cast; field_simp
    rw [harg0, hargN, exp_two_pi_int_mul_I]
    simp
  have hshift :
      ∑ j ∈ Finset.range N,
        (starRingEnd ℂ (zPath ((j : ℝ) / (N : ℝ))) *
          zPath (((j + 1 : ℕ) : ℝ) / (N : ℝ))).im =
      (∑ j ∈ Finset.range N, starRingEnd ℂ (u j) * u (j + 1)).im := by
    have hterm : ∀ j : ℕ,
        (starRingEnd ℂ (zPath ((j : ℝ) / (N : ℝ))) *
          zPath (((j + 1 : ℕ) : ℝ) / (N : ℝ))).im =
        (starRingEnd ℂ (u j) * u (j + 1)).im + c * ((u j).im - (u (j + 1)).im) := by
      intro j
      rw [hz_eq j, hz_eq (j + 1)]
      simp only [map_sub, Complex.conj_ofReal, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub' (fun j => (u j).im) N,
      hu_per, sub_self, mul_zero, add_zero, Complex.im_sum]
  rw [hshift]
  -- Step 3: Expand double sum over `k₁, k₂ < m` and apply discrete orthogonality
  have hCsum : ∑ j ∈ Finset.range N, starRingEnd ℂ (u j) * u (j + 1) =
      ∑ k ∈ Finset.range m,
        (((4 : ℝ) ^ (m - k) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi / (4 : ℝ) ^ (m - k) : ℝ) : ℂ) * Complex.I) := by
    have hexpand : ∀ j : ℕ, starRingEnd ℂ (u j) * u (j + 1) =
        ∑ k₁ ∈ Finset.range m, ∑ k₂ ∈ Finset.range m,
          ((((2 : ℝ) ^ (k₁ + 1) : ℝ) : ℂ)⁻¹ * (((2 : ℝ) ^ (k₂ + 1) : ℝ) : ℂ)⁻¹ *
            Complex.exp (((2 * Real.pi * (4 : ℝ) ^ (k₂ + 1) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((2 * Real.pi * (((4 ^ (k₂ + 1) : ℤ) - (4 ^ (k₁ + 1) : ℤ) : ℤ) : ℝ) *
            (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
      intro j
      dsimp only [u]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (((2 * Real.pi * (4 : ℝ) ^ (k₁ + 1) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) *
          Complex.I) =
          -(((2 * Real.pi * (4 : ℝ) ^ (k₁ + 1) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [hconj]
      have hexp :
          Complex.exp (-(((2 * Real.pi * (4 : ℝ) ^ (k₁ + 1) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((2 * Real.pi * (4 : ℝ) ^ (k₂ + 1) * ((j + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((2 * Real.pi * (4 : ℝ) ^ (k₂ + 1) / (N : ℝ) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * Real.pi * (((4 ^ (k₂ + 1) : ℤ) - (4 ^ (k₁ + 1) : ℤ) : ℤ) : ℝ) *
            (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      calc (((2 : ℝ) ^ (k₁ + 1) : ℝ) : ℂ)⁻¹ *
            Complex.exp (-(((2 * Real.pi * (4 : ℝ) ^ (k₁ + 1) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) *
            ((((2 : ℝ) ^ (k₂ + 1) : ℝ) : ℂ)⁻¹ *
              Complex.exp (((2 * Real.pi * (4 : ℝ) ^ (k₂ + 1) * ((j + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I))
          = (((2 : ℝ) ^ (k₁ + 1) : ℝ) : ℂ)⁻¹ * (((2 : ℝ) ^ (k₂ + 1) : ℝ) : ℂ)⁻¹ *
            (Complex.exp (-(((2 * Real.pi * (4 : ℝ) ^ (k₁ + 1) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((2 * Real.pi * (4 : ℝ) ^ (k₂ + 1) * ((j + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) := by
            ring
        _ = _ := by rw [hexp]; ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single k₁]
    · rw [← Finset.mul_sum]
      simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.ofReal_zero,
        Complex.exp_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hk1_lt : k₁ < m := Finset.mem_range.mp hk₁
      have hkm : (m - k₁) + (k₁ + 1) = m + 1 := by omega
      have hratio : (4 : ℝ) ^ (k₁ + 1) / (N : ℝ) = ((4 : ℝ) ^ (m - k₁))⁻¹ := by
        have hNcast : (N : ℝ) = (4 : ℝ) ^ (m - k₁) * (4 : ℝ) ^ (k₁ + 1) := by
          dsimp only [N]; rw [← hkm, pow_add]; push_cast; rfl
        rw [hNcast]
        have hne1 : ((4 : ℝ) ^ (k₁ + 1)) ≠ 0 := by positivity
        have hne2 : ((4 : ℝ) ^ (m - k₁)) ≠ 0 := by positivity
        field_simp
      have hamp : (((2 : ℝ) ^ (k₁ + 1) : ℝ) : ℂ)⁻¹ * (((2 : ℝ) ^ (k₁ + 1) : ℝ) : ℂ)⁻¹ * (N : ℂ) =
          (((4 : ℝ) ^ (m - k₁) : ℝ) : ℂ) := by
        have hNcast : (N : ℂ) = (((4 : ℝ) ^ (m - k₁) : ℝ) : ℂ) *
            (((2 : ℝ) ^ (k₁ + 1) : ℝ) : ℂ) * (((2 : ℝ) ^ (k₁ + 1) : ℝ) : ℂ) := by
          have h42 : (4 : ℕ) ^ (m + 1) = 4 ^ (m - k₁) * 2 ^ (k₁ + 1) * 2 ^ (k₁ + 1) := by
            rw [← hkm, pow_add, mul_assoc, ← mul_pow]; norm_num
          dsimp only [N]; exact_mod_cast h42
        rw [hNcast]
        have hne : (((2 : ℝ) ^ (k₁ + 1) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by positivity)
        field_simp
      have hphase : 2 * Real.pi * (4 : ℝ) ^ (k₁ + 1) / (N : ℝ) =
          2 * Real.pi / (4 : ℝ) ^ (m - k₁) := by
        rw [mul_div_assoc, hratio, div_eq_mul_inv]
      rw [hphase]
      calc (((2 : ℝ) ^ (k₁ + 1) : ℝ) : ℂ)⁻¹ * (((2 : ℝ) ^ (k₁ + 1) : ℝ) : ℂ)⁻¹ *
            Complex.exp (((2 * Real.pi / (4 : ℝ) ^ (m - k₁) : ℝ) : ℂ) * Complex.I) * (N : ℂ)
          = ((((2 : ℝ) ^ (k₁ + 1) : ℝ) : ℂ)⁻¹ * (((2 : ℝ) ^ (k₁ + 1) : ℝ) : ℂ)⁻¹ * (N : ℂ)) *
            Complex.exp (((2 * Real.pi / (4 : ℝ) ^ (m - k₁) : ℝ) : ℂ) * Complex.I) := by ring
        _ = _ := by rw [hamp]
    · intro k₂ hk₂ hne
      rw [← Finset.mul_sum]
      have hk1_lt : k₁ < m := Finset.mem_range.mp hk₁
      have hk2_lt : k₂ < m := Finset.mem_range.mp hk₂
      have ha_ne : (4 : ℤ) ^ (k₂ + 1) - (4 : ℤ) ^ (k₁ + 1) ≠ 0 := by
        intro h0
        have heq : (4 : ℕ) ^ (k₂ + 1) = (4 : ℕ) ^ (k₁ + 1) := by exact_mod_cast sub_eq_zero.mp h0
        have hk_eq : k₂ + 1 = k₁ + 1 := Nat.pow_right_injective (by decide : 2 ≤ 4) heq
        exact hne (by omega)
      have ha_lt : |(4 : ℤ) ^ (k₂ + 1) - (4 : ℤ) ^ (k₁ + 1)| < (N : ℤ) := by
        have h1 : (4 : ℤ) ^ (k₁ + 1) < (4 : ℤ) ^ (m + 1) :=
          pow_lt_pow_right₀ (by norm_num) (by omega)
        have h2 : (4 : ℤ) ^ (k₂ + 1) < (4 : ℤ) ^ (m + 1) :=
          pow_lt_pow_right₀ (by norm_num) (by omega)
        have h1p : (0 : ℤ) ≤ (4 : ℤ) ^ (k₁ + 1) := by positivity
        have h2p : (0 : ℤ) ≤ (4 : ℤ) ^ (k₂ + 1) := by positivity
        have hN_eq : (N : ℤ) = (4 : ℤ) ^ (m + 1) := by dsimp only [N]; push_cast; rfl
        rw [hN_eq, abs_lt]
        constructor <;> linarith
      rw [root_unity_sum_zero N hNpos ((4 : ℤ) ^ (k₂ + 1) - (4 : ℤ) ^ (k₁ + 1)) ha_ne ha_lt,
        mul_zero]
    · intro h; exact absurd hk₁ h
  rw [hCsum, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im]
  ring

private lemma polygonalIntegral_dyadic_ge (m : ℕ) :
    (4 : ℝ) * (m : ℝ) ≤ polygonalIntegral omega0 (dyadicPart m) xPath := by
  rw [polygonalIntegral_dyadic_exact m]
  have hterm : ∀ k ∈ Finset.range m,
      (4 : ℝ) ≤ (4 : ℝ) ^ (m - k) * Real.sin (2 * Real.pi / (4 : ℝ) ^ (m - k)) := by
    intro k hk
    have hkm : 1 ≤ m - k := by have := Finset.mem_range.mp hk; omega
    have h4ge : (4 : ℝ) ≤ (4 : ℝ) ^ (m - k) := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hkm)
    have hθ0 : 0 ≤ 2 * Real.pi / (4 : ℝ) ^ (m - k) := by have := Real.pi_pos; positivity
    have hθle : 2 * Real.pi / (4 : ℝ) ^ (m - k) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := Real.pi_pos
      nlinarith
    have hsin := Real.mul_le_sin hθ0 hθle
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have h4ne : (4 : ℝ) ^ (m - k) ≠ 0 := by positivity
    calc (4 : ℝ) = (4 : ℝ) ^ (m - k) * (2 / Real.pi * (2 * Real.pi / (4 : ℝ) ^ (m - k))) := by
          field_simp; ring
      _ ≤ (4 : ℝ) ^ (m - k) * Real.sin (2 * Real.pi / (4 : ℝ) ^ (m - k)) :=
          mul_le_mul_of_nonneg_left hsin (by positivity)
  calc (4 : ℝ) * (m : ℝ) = ∑ _k ∈ Finset.range m, (4 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum hterm

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_247297.main) := by
  intro hmain
  obtain ⟨W', _, S, hW'_mem, _, hconv⟩ := hmain 2 le_rfl 1 zero_lt_one omega0 omega0_contDiff
  have hx_mem : xPath ∈ W' := hW'_mem xPath xPath_holder
  have hlim := hconv ⟨xPath, hx_mem⟩ dyadicPart dyadicPart_mesh_tendsto
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let m : ℕ := max M (Nat.ceil (|S ⟨xPath, hx_mem⟩| + 2))
  have hm_ge : M ≤ m := le_max_left _ _
  have hdist := hM m hm_ge
  rw [Real.dist_eq] at hdist
  have hlow := polygonalIntegral_dyadic_ge m
  have hm_big : |S ⟨xPath, hx_mem⟩| + 2 ≤ (m : ℝ) := by
    calc |S ⟨xPath, hx_mem⟩| + 2
        ≤ (Nat.ceil (|S ⟨xPath, hx_mem⟩| + 2) : ℝ) := Nat.le_ceil _
      _ ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hS_le : S ⟨xPath, hx_mem⟩ ≤ |S ⟨xPath, hx_mem⟩| := le_abs_self _
  have habs := lt_of_le_of_lt (le_abs_self _) hdist
  linarith

end OMA.P_mo_247297

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247297.main) :=
  OMA.P_mo_247297.disproof_aux
