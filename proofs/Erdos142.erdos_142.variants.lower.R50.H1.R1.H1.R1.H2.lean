import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R1

open Filter
open scoped Topology

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R1.H2 := by
  intro C p t
  have hlim : Tendsto (fun u : ℕ => ((p * (u + 2) + t : ℕ) : ℝ) ^ C / (2 : ℝ) ^ u) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero C
    have h2 := h1.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
    have hpow : Tendsto (fun u : ℕ => (u : ℝ) ^ C / (2 : ℝ) ^ u) atTop (𝓝 0) := by
      have h3 : Tendsto (fun u : ℕ => (Real.log 2) ^ C * ((u : ℝ) ^ C / (2 : ℝ) ^ u)) atTop (𝓝 0) := by
        refine h2.congr fun u => ?_
        dsimp only [Function.comp_apply]
        rw [mul_pow, Real.exp_neg, ← div_eq_mul_inv, mul_div_assoc]
        congr 2
        rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      have hlog_ne : (Real.log 2) ^ C ≠ 0 := pow_ne_zero C (Real.log_pos (by norm_num)).ne'
      simpa [hlog_ne] using h3.const_mul ((Real.log 2) ^ C)⁻¹
    have hdom : ∀ᶠ u : ℕ in atTop,
        ((p * (u + 2) + t : ℕ) : ℝ) ^ C / (2 : ℝ) ^ u ≤
          (((3 * p + t : ℕ) : ℝ) ^ C) * ((u : ℝ) ^ C / (2 : ℝ) ^ u) := by
      refine eventually_atTop.mpr ⟨1, fun u hu => ?_⟩
      rw [← mul_div_assoc, ← mul_pow]
      refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ C) (by positivity)
      have hnat : p * (u + 2) + t ≤ (3 * p + t) * u := by
        have h1 : 2 ≤ 2 * u := by omega
        have h2 : p * (u + 2) ≤ p * (3 * u) := Nat.mul_le_mul_left p (by omega)
        have h3 : t ≤ t * u := Nat.le_mul_of_pos_right t (by omega)
        nlinarith
      exact_mod_cast hnat
    exact squeeze_zero' (Eventually.of_forall fun _ => by positivity) hdom
      (by simpa using hpow.const_mul (((3 * p + t : ℕ) : ℝ) ^ C))
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine eventually_atTop.mpr ⟨2 ^ max u₀ 1, fun m hm => ?_⟩
  set u : ℕ := Nat.log 2 m
  have hu_ge : max u₀ 1 ≤ u := (Nat.le_log_iff_pow_le (by norm_num) (by have : 0 < 2 ^ max u₀ 1 := Nat.pow_pos (by norm_num); omega)).mpr hm
  have hu_u0 : u₀ ≤ u := le_trans (le_max_left _ _) hu_ge
  set s : ℕ := p * (u + 2) + t
  refine ⟨s, by omega, ?_, ?_⟩
  · have hlt : m + 1 ≤ 2 ^ (u + 2) := by
      have h1 : m < 2 ^ (u + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
      have h2 : 2 ^ (u + 1) ≤ 2 ^ (u + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hpow : (m + 1) ^ p ≤ (2 ^ (u + 2)) ^ p := Nat.pow_le_pow_left hlt p
    rw [← pow_mul, mul_comm] at hpow
    exact le_trans hpow (Nat.pow_le_pow_right (by norm_num) (by omega))
  · have h1 : ((s : ℕ) : ℝ) ^ C / (2 : ℝ) ^ u < 1 := hu₀ u hu_u0
    have h2 : (s : ℝ) ^ C ≤ (2 : ℝ) ^ u := by
      have := (div_lt_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ u)).mp h1
      linarith
    have h3 : s ^ C ≤ 2 ^ u := by exact_mod_cast h2
    exact le_trans h3 (Nat.pow_log_le_self 2 (by have : 0 < 2 ^ max u₀ 1 := Nat.pow_pos (by norm_num); omega))
