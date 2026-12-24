import OMAStatements.S_mo_230346

-- Problem: Pairing for non-uniformizable Anderson T-motives
-- Upstream: formal-conjectures statements/mo-230346.lean:0 (declaration OMA.S_mo_230346.main)

namespace OMA.P_mo_230346

open Matrix Filter OMA.S_mo_230346

section Helpers

variable {K : Type} [NormedField K] [CharP K 2] [IsUltrametricDist K]

private lemma two_eq_zero_K : (2 : K) = 0 := CharP.cast_eq_zero K 2

private lemma add_self_K (x : K) : x + x = 0 := by
  have h2 : (2 : K) = 0 := two_eq_zero_K
  rw [← two_mul, h2, zero_mul]

private lemma neg_eq_self_K (x : K) : -x = x := by
  calc -x = -x + (x + x) := by rw [add_self_K, add_zero]
    _ = (-x + x) + x := by ring
    _ = x := by simp

private lemma sub_eq_add_K (x y : K) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self_K]

private lemma add_sq_K (x y : K) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h : x * y + x * y = 0 := add_self_K (x * y)
  calc (x + y) ^ 2 = x ^ 2 + y ^ 2 + (x * y + x * y) := by ring
    _ = x ^ 2 + y ^ 2 := by rw [h, add_zero]

private lemma add_pow4_K (x y : K) : (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
  calc (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
    _ = (x ^ 2 + y ^ 2) ^ 2 := by rw [add_sq_K]
    _ = (x ^ 2) ^ 2 + (y ^ 2) ^ 2 := add_sq_K _ _
    _ = x ^ 4 + y ^ 4 := by ring

private lemma norm_add_le_max_K (x y : K) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  have h := IsUltrametricDist.dist_triangle_max (x + y) x 0
  simp only [dist_eq_norm, add_sub_cancel_left, sub_zero] at h
  simpa [max_comm] using h

private lemma norm_sub_le_max_K (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_K]
  exact norm_add_le_max_K x y

private lemma norm_add_eq_left_K {x y : K} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  apply le_antisymm
  · exact (norm_add_le_max_K x y).trans (max_le le_rfl h.le)
  · have hx : x = (x + y) + y := by rw [add_assoc, add_self_K, add_zero]
    have hle : ‖x‖ ≤ max ‖x + y‖ ‖y‖ := by
      conv_lhs => rw [hx]
      exact norm_add_le_max_K (x + y) y
    rcases le_max_iff.mp hle with h1 | h2
    · exact h1
    · exfalso; exact not_lt.mpr h2 h

private lemma norm_eq_zero_false {x y : K} (hsum : x + y = 0) (h : ‖y‖ < ‖x‖) : False := by
  have h1 : ‖x + y‖ = ‖x‖ := norm_add_eq_left_K h
  rw [hsum, norm_zero] at h1
  have h0 : 0 ≤ ‖y‖ := norm_nonneg y
  linarith

private lemma norm_pow_sub_pow_le {x y : K} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ∀ k : ℕ, ‖x ^ (k + 1) - y ^ (k + 1)‖ ≤ r ^ k * ‖x - y‖
  | 0 => by simp
  | k + 1 => by
    have hr : 0 ≤ r := le_trans (norm_nonneg x) hx
    have hsplit : x ^ (k + 2) - y ^ (k + 2) =
        x * (x ^ (k + 1) - y ^ (k + 1)) + (x - y) * y ^ (k + 1) := by ring
    rw [hsplit]
    refine (norm_add_le_max_K _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖x‖ * ‖x ^ (k + 1) - y ^ (k + 1)‖
          ≤ r * (r ^ k * ‖x - y‖) :=
            mul_le_mul hx (norm_pow_sub_pow_le hx hy k) (norm_nonneg _) hr
        _ = r ^ (k + 1) * ‖x - y‖ := by ring
    · rw [norm_mul, norm_pow]
      have hpow : ‖y‖ ^ (k + 1) ≤ r ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg y) hy (k + 1)
      calc ‖x - y‖ * ‖y‖ ^ (k + 1)
          ≤ ‖x - y‖ * r ^ (k + 1) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ = r ^ (k + 1) * ‖x - y‖ := by ring

private lemma norm_theta {K : Type} [NormedField K] [Algebra Base K]
    (hcomp : completionData K) :
    ‖algebraMap Base K (HahnSeries.single (-1 : ℤ) (1 : ZMod 2))‖ = 2 := by
  have h1 : (1 : ZMod 2) ≠ 0 := one_ne_zero
  have hne : HahnSeries.single (-1 : ℤ) (1 : ZMod 2) ≠ 0 := HahnSeries.single_ne_zero h1
  have hord : (HahnSeries.single (-1 : ℤ) (1 : ZMod 2)).order = (-1 : ℤ) :=
    HahnSeries.order_single h1
  rw [hcomp.1 _ hne, hord]
  norm_num

private lemma banach_closed_ball {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : E → E) (r : ℝ) (hr : 0 ≤ r)
    (hmaps : ∀ x, ‖x‖ ≤ r → ‖f x‖ ≤ r)
    (hcontr : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖f x - f y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) :
    ∃ x : E, ‖x‖ ≤ r ∧ f x = x := by
  let u : ℕ → E := fun n => f^[n] 0
  have hu_mem : ∀ n, ‖u n‖ ≤ r := by
    intro n
    induction n with
    | zero => simpa [u] using hr
    | succ n ih =>
      rw [show u (n + 1) = f (u n) from Function.iterate_succ_apply' f n 0]
      exact hmaps (u n) ih
  have hu_step : ∀ n, dist (u n) (u (n + 1)) ≤ r * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      simp only [u, Function.iterate_zero, id_eq, Function.iterate_one, pow_zero, mul_one,
        dist_eq_norm, zero_sub, norm_neg]
      exact hmaps 0 (by simpa using hr)
    | succ n ih =>
      have h1 : u (n + 1) = f (u n) := Function.iterate_succ_apply' f n 0
      have h2 : u (n + 2) = f (u (n + 1)) := Function.iterate_succ_apply' f (n + 1) 0
      rw [h1, h2, dist_eq_norm]
      calc ‖f (u n) - f (u (n + 1))‖
          ≤ (1 / 2 : ℝ) * ‖u n - u (n + 1)‖ := hcontr _ _ (hu_mem n) (hu_mem (n + 1))
        _ = (1 / 2 : ℝ) * dist (u n) (u (n + 1)) := by rw [dist_eq_norm]
        _ ≤ (1 / 2 : ℝ) * (r * (1 / 2 : ℝ) ^ n) := by linarith
        _ = r * (1 / 2 : ℝ) ^ (n + 1) := by ring
  have hcauchy : CauchySeq u :=
    cauchySeq_of_le_geometric (1 / 2 : ℝ) r (by norm_num) hu_step
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx_le : ‖x‖ ≤ r := le_of_tendsto hx.norm (Eventually.of_forall hu_mem)
  have hfx_lim : Tendsto (fun n => f (u n)) atTop (nhds (f x)) := by
    rw [Metric.tendsto_atTop] at hx ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hx ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    calc ‖f (u n) - f x‖ ≤ (1 / 2 : ℝ) * ‖u n - x‖ := hcontr _ _ (hu_mem n) hx_le
      _ = (1 / 2 : ℝ) * dist (u n) x := by rw [dist_eq_norm]
      _ < (1 / 2 : ℝ) * ε := by linarith [hN n hn]
      _ < ε := by linarith
  have hshift : Tendsto (fun n => f (u n)) atTop (nhds x) := by
    have heq : (fun n => f (u n)) = fun n => u (n + 1) := by
      funext n; exact (Function.iterate_succ_apply' f n 0).symm
    rw [heq]
    exact hx.comp (tendsto_add_atTop_nat 1)
  exact ⟨x, hx_le, tendsto_nhds_unique hfx_lim hshift⟩

private lemma tendsto_zero_of_norm_le_half_pow {E : Type*} [SeminormedAddCommGroup E]
    (u : ℕ → E) (C : ℝ) (hC : ∀ n, ‖u n‖ ≤ C * (1 / 2 : ℝ) ^ n) :
    Tendsto u atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg (u n)) hC ?_
  have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using h1.const_mul C

end Helpers

section Part1_RowSolA

variable {K : Type} [NormedField K] [CharP K 2] [IsUltrametricDist K]

private lemma rowSol_A_eqs (θ : K) (hθ : ‖θ‖ = 2)
    (y : ℕ → Ix → K) (hy : rowSol θ !![θ, θ ^ 6; (θ ^ 2)⁻¹, 0] y) :
    (∀ n, y n (Sum.inl 0) = θ * (y n (Sum.inr 0)) ^ 2 + (prev y n (Sum.inr 0)) ^ 2) ∧
    (∀ n, y n (Sum.inl 1) = θ * (y n (Sum.inr 1)) ^ 2 + (prev y n (Sum.inr 1)) ^ 2) ∧
    (∀ n, y n (Sum.inr 0) + θ * (y n (Sum.inr 0)) ^ 2 + θ ^ 2 * (y n (Sum.inr 0)) ^ 4 +
      (θ ^ 2)⁻¹ * (y n (Sum.inr 1)) ^ 2 = (prev y n (Sum.inr 0)) ^ 4) ∧
    (∀ n, y n (Sum.inr 1) + θ ^ 2 * (y n (Sum.inr 1)) ^ 4 +
      θ ^ 6 * (y n (Sum.inr 0)) ^ 2 = (prev y n (Sum.inr 1)) ^ 4) ∧
    (∀ n, y n (Sum.inr 1) + θ ^ 8 * (y n (Sum.inr 0)) ^ 4 + θ ^ 10 * (y n (Sum.inr 0)) ^ 8 =
      (prev y n (Sum.inr 1)) ^ 4 + θ ^ 6 * (prev y n (Sum.inr 0)) ^ 8) := by
  have hθ0 : θ ≠ 0 := by intro h; rw [h, norm_zero] at hθ; norm_num at hθ
  have hu0 : ∀ n, y n (Sum.inl 0) = θ * (y n (Sum.inr 0)) ^ 2 + (prev y n (Sum.inr 0)) ^ 2 := by
    intro n
    have h := congr_fun (hy.2 n) (Sum.inl 0)
    simp [vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      Qzero, Qone, fr, neg_eq_self_K] at h
    linear_combination -h
  have hu1 : ∀ n, y n (Sum.inl 1) = θ * (y n (Sum.inr 1)) ^ 2 + (prev y n (Sum.inr 1)) ^ 2 := by
    intro n
    have h := congr_fun (hy.2 n) (Sum.inl 1)
    simp [vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      Qzero, Qone, fr, neg_eq_self_K] at h
    linear_combination -h
  have hw0 : ∀ n, (y n (Sum.inl 0)) ^ 2 + θ * (y n (Sum.inr 0)) ^ 2 +
      (θ ^ 2)⁻¹ * (y n (Sum.inr 1)) ^ 2 = y n (Sum.inr 0) := by
    intro n
    have h := congr_fun (hy.2 n) (Sum.inr 0)
    simp [vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      Qzero, Qone, fr, neg_eq_self_K] at h
    linear_combination h
  have hw1 : ∀ n, (y n (Sum.inl 1)) ^ 2 + θ ^ 6 * (y n (Sum.inr 0)) ^ 2 = y n (Sum.inr 1) := by
    intro n
    have h := congr_fun (hy.2 n) (Sum.inr 1)
    simp [vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      Qzero, Qone, fr, neg_eq_self_K] at h
    linear_combination h
  have hE1 : ∀ n, y n (Sum.inr 0) + θ * (y n (Sum.inr 0)) ^ 2 + θ ^ 2 * (y n (Sum.inr 0)) ^ 4 +
      (θ ^ 2)⁻¹ * (y n (Sum.inr 1)) ^ 2 = (prev y n (Sum.inr 0)) ^ 4 := by
    intro n
    have h1 := hw0 n
    rw [hu0 n, add_sq_K] at h1
    have hsq : (θ * (y n (Sum.inr 0)) ^ 2) ^ 2 = θ ^ 2 * (y n (Sum.inr 0)) ^ 4 := by ring
    have hsq2 : ((prev y n (Sum.inr 0)) ^ 2) ^ 2 = (prev y n (Sum.inr 0)) ^ 4 := by ring
    rw [hsq, hsq2] at h1
    have hs1 := add_self_K ((prev y n (Sum.inr 0)) ^ 4)
    have hs2 := add_self_K (y n (Sum.inr 0))
    linear_combination h1 - hs1 + hs2
  have hE2 : ∀ n, y n (Sum.inr 1) + θ ^ 2 * (y n (Sum.inr 1)) ^ 4 +
      θ ^ 6 * (y n (Sum.inr 0)) ^ 2 = (prev y n (Sum.inr 1)) ^ 4 := by
    intro n
    have h1 := hw1 n
    rw [hu1 n, add_sq_K] at h1
    have hsq : (θ * (y n (Sum.inr 1)) ^ 2) ^ 2 = θ ^ 2 * (y n (Sum.inr 1)) ^ 4 := by ring
    have hsq2 : ((prev y n (Sum.inr 1)) ^ 2) ^ 2 = (prev y n (Sum.inr 1)) ^ 4 := by ring
    rw [hsq, hsq2] at h1
    have hs1 := add_self_K ((prev y n (Sum.inr 1)) ^ 4)
    have hs2 := add_self_K (y n (Sum.inr 1))
    linear_combination h1 - hs1 + hs2
  have hE3 : ∀ n, y n (Sum.inr 1) + θ ^ 8 * (y n (Sum.inr 0)) ^ 4 +
      θ ^ 10 * (y n (Sum.inr 0)) ^ 8 = (prev y n (Sum.inr 1)) ^ 4 +
      θ ^ 6 * (prev y n (Sum.inr 0)) ^ 8 := by
    intro n
    have he1 := congrArg (fun t => θ ^ 6 * t ^ 2) (hE1 n)
    simp only [add_sq_K] at he1
    have hinv : θ ^ 6 * ((θ ^ 2)⁻¹ * (y n (Sum.inr 1)) ^ 2) ^ 2 =
        θ ^ 2 * (y n (Sum.inr 1)) ^ 4 := by
      have hθ2 : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ0
      field_simp [hθ2]
      try ring
    have he1' : θ ^ 6 * (y n (Sum.inr 0)) ^ 2 + θ ^ 8 * (y n (Sum.inr 0)) ^ 4 +
        θ ^ 10 * (y n (Sum.inr 0)) ^ 8 + θ ^ 2 * (y n (Sum.inr 1)) ^ 4 =
        θ ^ 6 * (prev y n (Sum.inr 0)) ^ 8 := by
      calc θ ^ 6 * (y n (Sum.inr 0)) ^ 2 + θ ^ 8 * (y n (Sum.inr 0)) ^ 4 +
          θ ^ 10 * (y n (Sum.inr 0)) ^ 8 + θ ^ 2 * (y n (Sum.inr 1)) ^ 4
          = θ ^ 6 * (((y n (Sum.inr 0)) ^ 2 + (θ * (y n (Sum.inr 0)) ^ 2) ^ 2 +
              (θ ^ 2 * (y n (Sum.inr 0)) ^ 4) ^ 2) +
              ((θ ^ 2)⁻¹ * (y n (Sum.inr 1)) ^ 2) ^ 2) := by
            rw [mul_add, mul_add, mul_add, hinv]; ring
        _ = θ ^ 6 * ((prev y n (Sum.inr 0)) ^ 4) ^ 2 := he1
        _ = θ ^ 6 * (prev y n (Sum.inr 0)) ^ 8 := by ring
    have he2 := hE2 n
    have hc1 := add_self_K (θ ^ 2 * (y n (Sum.inr 1)) ^ 4)
    have hc2 := add_self_K (θ ^ 6 * (y n (Sum.inr 0)) ^ 2)
    linear_combination he1' + he2 - hc1 - hc2
  exact ⟨hu0, hu1, hE1, hE2, hE3⟩

private lemma rowSol_A_base (θ c d : K) (hθ : ‖θ‖ = 2)
    (hne : c ≠ 0 ∨ d ≠ 0)
    (hE1 : c + θ * c ^ 2 + θ ^ 2 * c ^ 4 + (θ ^ 2)⁻¹ * d ^ 2 = 0)
    (hE2 : d + θ ^ 2 * d ^ 4 + θ ^ 6 * c ^ 2 = 0)
    (hE3 : d + θ ^ 8 * c ^ 4 + θ ^ 10 * c ^ 8 = 0) :
    1 ≤ ‖d‖ ∧ ‖d‖ ^ 4 ≤ 8 ∧ 8 * ‖c‖ ^ 4 < ‖d‖ ^ 2 := by
  have hθ0 : θ ≠ 0 := by intro h; rw [h, norm_zero] at hθ; norm_num at hθ
  have hC0 : 0 ≤ ‖c‖ := norm_nonneg c
  have hD0 : 0 ≤ ‖d‖ := norm_nonneg d
  have hCpos : 0 < ‖c‖ := by
    rcases hne with hc | hd
    · exact norm_pos_iff.mpr hc
    · by_contra h
      have hc0 : c = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h) hC0)
      rw [hc0] at hE3
      simp at hE3
      exact hd hE3
  have hd_eq : d = θ ^ 8 * c ^ 4 + θ ^ 10 * c ^ 8 := by
    have hs := add_self_K (θ ^ 8 * c ^ 4 + θ ^ 10 * c ^ 8)
    linear_combination hE3 - hs
  have hpoly : c + θ * c ^ 2 + θ ^ 2 * c ^ 4 + θ ^ 14 * c ^ 8 + θ ^ 18 * c ^ 16 = 0 := by
    have hdsq : (θ ^ 2)⁻¹ * d ^ 2 = θ ^ 14 * c ^ 8 + θ ^ 18 * c ^ 16 := by
      rw [hd_eq, add_sq_K]
      have hθ2 : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ0
      field_simp [hθ2]
      try ring
    rw [hdsq] at hE1
    linear_combination hE1
  have hC_ge : (1 / 4 : ℝ) ≤ ‖c‖ := by
    by_contra hlt
    push_neg at hlt
    have hsum : c + (θ * c ^ 2 + θ ^ 2 * c ^ 4 + θ ^ 14 * c ^ 8 + θ ^ 18 * c ^ 16) = 0 := by
      linear_combination hpoly
    apply norm_eq_zero_false hsum
    have h1 : ‖θ * c ^ 2‖ < ‖c‖ := by
      rw [norm_mul, norm_pow, hθ]; nlinarith
    have h2 : ‖θ ^ 2 * c ^ 4‖ < ‖c‖ := by
      rw [norm_mul, norm_pow, norm_pow, hθ]
      have h3' : ‖c‖ ^ 3 < (1 / 4 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt hC0 (by norm_num)
      norm_num at h3' ⊢; nlinarith
    have h3 : ‖θ ^ 14 * c ^ 8‖ < ‖c‖ := by
      rw [norm_mul, norm_pow, norm_pow, hθ]
      have h7 : ‖c‖ ^ 7 < (1 / 4 : ℝ) ^ 7 := pow_lt_pow_left₀ hlt hC0 (by norm_num)
      norm_num at h7 ⊢; nlinarith
    have h4 : ‖θ ^ 18 * c ^ 16‖ < ‖c‖ := by
      rw [norm_mul, norm_pow, norm_pow, hθ]
      have h15 : ‖c‖ ^ 15 < (1 / 4 : ℝ) ^ 15 := pow_lt_pow_left₀ hlt hC0 (by norm_num)
      norm_num at h15 ⊢; nlinarith
    refine lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt ?_ h4)
    refine lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt ?_ h3)
    exact lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt h1 h2)
  have hC_le : ‖c‖ ^ 2 ≤ 1 / 2 := by
    by_contra hgt
    push_neg at hgt
    have hsum : θ ^ 18 * c ^ 16 + (c + θ * c ^ 2 + θ ^ 2 * c ^ 4 + θ ^ 14 * c ^ 8) = 0 := by
      linear_combination hpoly
    apply norm_eq_zero_false hsum
    have hlead : ‖θ ^ 18 * c ^ 16‖ = 2 ^ 18 * ‖c‖ ^ 16 := by rw [norm_mul, norm_pow, norm_pow, hθ]
    have hC4 : (1 / 4 : ℝ) < ‖c‖ ^ 4 := by nlinarith
    have hC8 : (1 / 16 : ℝ) < ‖c‖ ^ 8 := by nlinarith
    have hC16 : (1 / 256 : ℝ) < ‖c‖ ^ 16 := by nlinarith
    have hchain1 : ‖c‖ < 2 * ‖c‖ ^ 2 := by nlinarith
    have hchain2 : ‖c‖ ^ 2 < 2 * ‖c‖ ^ 4 := by nlinarith
    have hchain3 : ‖c‖ ^ 4 < 4 * ‖c‖ ^ 8 := by nlinarith
    have hchain4 : ‖c‖ ^ 8 < 16 * ‖c‖ ^ 16 := by nlinarith
    have hC1 : ‖c‖ < ‖θ ^ 18 * c ^ 16‖ := by rw [hlead]; linarith
    have h1 : ‖θ * c ^ 2‖ < ‖θ ^ 18 * c ^ 16‖ := by
      rw [hlead, norm_mul, norm_pow, hθ]; linarith
    have h2 : ‖θ ^ 2 * c ^ 4‖ < ‖θ ^ 18 * c ^ 16‖ := by
      rw [hlead, norm_mul, norm_pow, norm_pow, hθ]; linarith
    have h3 : ‖θ ^ 14 * c ^ 8‖ < ‖θ ^ 18 * c ^ 16‖ := by
      rw [hlead, norm_mul, norm_pow, norm_pow, hθ]; linarith
    refine lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt ?_ h3)
    refine lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt ?_ h2)
    exact lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt hC1 h1)
  have hD_ge : 1 ≤ ‖d‖ := by
    by_contra hlt
    push_neg at hlt
    have hsum : θ ^ 6 * c ^ 2 + (d + θ ^ 2 * d ^ 4) = 0 := by linear_combination hE2
    apply norm_eq_zero_false hsum
    have hl : 4 ≤ ‖θ ^ 6 * c ^ 2‖ := by
      rw [norm_mul, norm_pow, norm_pow, hθ]; nlinarith
    have h1 : ‖d‖ < 4 := by linarith
    have h2 : ‖θ ^ 2 * d ^ 4‖ < 4 := by
      rw [norm_mul, norm_pow, norm_pow, hθ]
      have : ‖d‖ ^ 4 < 1 ^ 4 := pow_lt_pow_left₀ hlt hD0 (by norm_num)
      norm_num at this ⊢; linarith
    exact lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt (lt_of_lt_of_le h1 hl) (lt_of_lt_of_le h2 hl))
  have hD_le : ‖d‖ ^ 4 ≤ 8 := by
    by_contra hgt
    push_neg at hgt
    have hsum : θ ^ 2 * d ^ 4 + (d + θ ^ 6 * c ^ 2) = 0 := by linear_combination hE2
    apply norm_eq_zero_false hsum
    have hl : ‖θ ^ 2 * d ^ 4‖ = 4 * ‖d‖ ^ 4 := by
      rw [norm_mul, norm_pow, norm_pow, hθ]; norm_num
    have h1 : ‖d‖ < ‖θ ^ 2 * d ^ 4‖ := by
      rw [hl]
      have hD2 : 1 ≤ ‖d‖ ^ 2 := by nlinarith
      have hD3 : 1 ≤ ‖d‖ ^ 3 := by nlinarith
      nlinarith
    have h2 : ‖θ ^ 6 * c ^ 2‖ < ‖θ ^ 2 * d ^ 4‖ := by
      rw [hl, norm_mul, norm_pow, norm_pow, hθ]; nlinarith
    exact lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt h1 h2)
  have hCD : 8 * ‖c‖ ^ 4 < ‖d‖ ^ 2 := by
    by_contra hge
    push_neg at hge
    have hsum : θ ^ 6 * c ^ 2 + (d + θ ^ 2 * d ^ 4) = 0 := by linear_combination hE2
    apply norm_eq_zero_false hsum
    have h64sq : 512 * ‖d‖ ^ 2 ≤ (64 * ‖c‖ ^ 2) ^ 2 := by nlinarith
    have hD6 : ‖d‖ ^ 6 < 32 := by
      have h12 : (‖d‖ ^ 6) ^ 2 = (‖d‖ ^ 4) ^ 3 := by ring
      have h512 : (‖d‖ ^ 4) ^ 3 ≤ 8 ^ 3 := pow_le_pow_left₀ (by positivity) hD_le 3
      norm_num at h512
      nlinarith only [h12, h512, show (0 : ℝ) ≤ ‖d‖ ^ 6 by positivity]
    have h1 : ‖d‖ < ‖θ ^ 6 * c ^ 2‖ := by
      rw [norm_mul, norm_pow, norm_pow, hθ]
      have : ‖d‖ ^ 2 < (64 * ‖c‖ ^ 2) ^ 2 := by nlinarith only [h64sq, hD_ge]
      norm_num; nlinarith only [this, hD0, show (0 : ℝ) ≤ ‖c‖ ^ 2 by positivity]
    have h2 : ‖θ ^ 2 * d ^ 4‖ < ‖θ ^ 6 * c ^ 2‖ := by
      rw [norm_mul, norm_pow, norm_pow, norm_mul, norm_pow, norm_pow, hθ]
      have h8eq : ‖d‖ ^ 8 = ‖d‖ ^ 6 * ‖d‖ ^ 2 := by ring
      have hD2pos : 0 < ‖d‖ ^ 2 := by nlinarith only [hD_ge]
      have hmul : 16 * ‖d‖ ^ 8 < 512 * ‖d‖ ^ 2 := by
        nlinarith only [h8eq, hD6, hD2pos]
      have : (4 * ‖d‖ ^ 4) ^ 2 < (64 * ‖c‖ ^ 2) ^ 2 := by nlinarith only [hmul, h64sq]
      norm_num; nlinarith only [this, show (0 : ℝ) ≤ ‖d‖ ^ 4 by positivity, show (0 : ℝ) ≤ ‖c‖ ^ 2 by positivity]
    exact lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt h1 h2)
  exact ⟨hD_ge, hD_le, hCD⟩

private lemma rowSol_A_step (θ c d c' d' : K) (hθ : ‖θ‖ = 2)
    (hD_ge : 1 ≤ ‖d‖) (hD_le : ‖d‖ ^ 4 ≤ 8) (hCD : 8 * ‖c‖ ^ 4 < ‖d‖ ^ 2)
    (hE2 : d' + θ ^ 2 * d' ^ 4 + θ ^ 6 * c' ^ 2 = d ^ 4)
    (hE3 : d' + θ ^ 8 * c' ^ 4 + θ ^ 10 * c' ^ 8 = d ^ 4 + θ ^ 6 * c ^ 8) :
    1 ≤ ‖d'‖ ∧ ‖d'‖ ^ 4 ≤ 8 ∧ 8 * ‖c'‖ ^ 4 < ‖d'‖ ^ 2 := by
  have hC0 : 0 ≤ ‖c‖ := norm_nonneg c
  have hD0 : 0 ≤ ‖d‖ := norm_nonneg d
  have hC'0 : 0 ≤ ‖c'‖ := norm_nonneg c'
  have hD'0 : 0 ≤ ‖d'‖ := norm_nonneg d'
  have hD4_ge : 1 ≤ ‖d‖ ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hD_ge 4
    norm_num at this; exact this
  have hrhs : ‖d ^ 4 + θ ^ 6 * c ^ 8‖ = ‖d‖ ^ 4 := by
    have hlt : ‖θ ^ 6 * c ^ 8‖ < ‖d ^ 4‖ := by
      rw [norm_mul, norm_pow, norm_pow, norm_pow, hθ]
      have hsq : (8 * ‖c‖ ^ 4) ^ 2 < (‖d‖ ^ 2) ^ 2 :=
        pow_lt_pow_left₀ hCD (by positivity) (by norm_num)
      have heq1 : (8 * ‖c‖ ^ 4) ^ 2 = 2 ^ 6 * ‖c‖ ^ 8 := by ring
      have heq2 : (‖d‖ ^ 2) ^ 2 = ‖d‖ ^ 4 := by ring
      linarith
    rw [norm_add_eq_left_K hlt, norm_pow]
  have hD'_ge : 1 ≤ ‖d'‖ := by
    by_contra hlt
    push_neg at hlt
    have hmax3 : ‖d‖ ^ 4 ≤ max ‖d'‖ (max (256 * ‖c'‖ ^ 4) (1024 * ‖c'‖ ^ 8)) := by
      rw [← hrhs, ← hE3]
      refine (norm_add_le_max_K _ _).trans ?_
      have hle2 := norm_add_le_max_K d' (θ ^ 8 * c' ^ 4)
      have hn1 : ‖θ ^ 8 * c' ^ 4‖ = 256 * ‖c'‖ ^ 4 := by
        rw [norm_mul, norm_pow, norm_pow, hθ]; norm_num
      have hn2 : ‖θ ^ 10 * c' ^ 8‖ = 1024 * ‖c'‖ ^ 8 := by
        rw [norm_mul, norm_pow, norm_pow, hθ]; norm_num
      rw [hn1] at hle2
      rw [hn2]
      exact max_le (hle2.trans (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))))
        ((le_max_right _ _).trans (le_max_right _ _))
    have hC'big : ‖d‖ ^ 4 ≤ max (256 * ‖c'‖ ^ 4) (1024 * ‖c'‖ ^ 8) := by
      rcases le_max_iff.mp hmax3 with h1 | h2
      · exfalso; linarith
      · exact h2
    have hC'_ge : 1 / 16 ≤ ‖c'‖ ^ 2 := by
      by_contra hsm
      push_neg at hsm
      have h1 : 256 * ‖c'‖ ^ 4 < 1 := by
        have h4 : (‖c'‖ ^ 2) ^ 2 < (1 / 16 : ℝ) ^ 2 := pow_lt_pow_left₀ hsm (by positivity) (by norm_num)
        have heq : (‖c'‖ ^ 2) ^ 2 = ‖c'‖ ^ 4 := by ring
        norm_num at h4; linarith
      have h2 : 1024 * ‖c'‖ ^ 8 < 1 := by
        have h4 : ‖c'‖ ^ 4 < 1 / 256 := by linarith
        have h8 : (‖c'‖ ^ 4) ^ 2 < (1 / 256 : ℝ) ^ 2 := pow_lt_pow_left₀ h4 (by positivity) (by norm_num)
        have heq : (‖c'‖ ^ 4) ^ 2 = ‖c'‖ ^ 8 := by ring
        norm_num at h8; linarith
      have : max (256 * ‖c'‖ ^ 4) (1024 * ‖c'‖ ^ 8) < 1 := max_lt h1 h2
      linarith
    have hD'4lt : 4 * ‖d'‖ ^ 4 < 4 := by
      have : ‖d'‖ ^ 4 < 1 ^ 4 := pow_lt_pow_left₀ hlt hD'0 (by norm_num)
      norm_num at this; linarith
    rcases lt_trichotomy (64 * ‖c'‖ ^ 2) (‖d‖ ^ 4) with hlt2 | heq2 | hgt2
    · have hsum : d ^ 4 + (d' + θ ^ 2 * d' ^ 4 + θ ^ 6 * c' ^ 2) = 0 := by
        rw [hE2, add_self_K]
      apply norm_eq_zero_false hsum
      rw [norm_pow]
      have h1 : ‖d'‖ < ‖d‖ ^ 4 := by linarith
      have h2 : ‖θ ^ 2 * d' ^ 4‖ < ‖d‖ ^ 4 := by
        rw [norm_mul, norm_pow, norm_pow, hθ]
        have : (4 : ℝ) < ‖d‖ ^ 4 := by linarith
        norm_num; linarith
      have h3 : ‖θ ^ 6 * c' ^ 2‖ < ‖d‖ ^ 4 := by
        rw [norm_mul, norm_pow, norm_pow, hθ]; norm_num; linarith
      exact lt_of_le_of_lt (norm_add_le_max_K _ _)
        (max_lt (lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt h1 h2)) h3)
    · have hC'4 : 256 * ‖c'‖ ^ 4 < ‖d‖ ^ 4 := by
        have hsq : (64 * ‖c'‖ ^ 2) ^ 2 = (‖d‖ ^ 4) ^ 2 := by rw [heq2]
        have heq : 16 * (256 * ‖c'‖ ^ 4) = (64 * ‖c'‖ ^ 2) ^ 2 := by ring
        nlinarith only [hsq, heq, hD_le, hD4_ge]
      have hC'8 : 1024 * ‖c'‖ ^ 8 < ‖d‖ ^ 4 := by
        have h1 : 4096 * ‖c'‖ ^ 4 = (‖d‖ ^ 4) ^ 2 := by
          have : (64 * ‖c'‖ ^ 2) ^ 2 = 4096 * ‖c'‖ ^ 4 := by ring
          rw [← this, heq2]
        have h2 : 4096 ^ 2 * ‖c'‖ ^ 8 = (‖d‖ ^ 4) ^ 4 := by
          have : (4096 * ‖c'‖ ^ 4) ^ 2 = 4096 ^ 2 * ‖c'‖ ^ 8 := by ring
          rw [← this, h1]; ring
        have h3 : (‖d‖ ^ 4) ^ 3 ≤ 8 ^ 3 := pow_le_pow_left₀ (by positivity) hD_le 3
        have h4 : (‖d‖ ^ 4) ^ 4 = (‖d‖ ^ 4) ^ 3 * ‖d‖ ^ 4 := by ring
        norm_num at h3
        nlinarith only [h2, h3, h4, hD4_ge]
      have : max (256 * ‖c'‖ ^ 4) (1024 * ‖c'‖ ^ 8) < ‖d‖ ^ 4 := max_lt hC'4 hC'8
      linarith
    · have hsum : θ ^ 6 * c' ^ 2 + (d' + θ ^ 2 * d' ^ 4 + d ^ 4) = 0 := by
        have hs := add_self_K (d ^ 4)
        linear_combination hE2 + hs
      apply norm_eq_zero_false hsum
      have hl : ‖θ ^ 6 * c' ^ 2‖ = 64 * ‖c'‖ ^ 2 := by
        rw [norm_mul, norm_pow, norm_pow, hθ]; norm_num
      rw [hl]
      have h1 : ‖d'‖ < 64 * ‖c'‖ ^ 2 := by linarith
      have h2 : ‖θ ^ 2 * d' ^ 4‖ < 64 * ‖c'‖ ^ 2 := by
        rw [norm_mul, norm_pow, norm_pow, hθ]; norm_num; linarith
      have h3 : ‖d ^ 4‖ < 64 * ‖c'‖ ^ 2 := by rw [norm_pow]; exact hgt2
      exact lt_of_le_of_lt (norm_add_le_max_K _ _)
        (max_lt (lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt h1 h2)) h3)
  have hD'_le : ‖d'‖ ^ 4 ≤ 8 := by
    by_contra hgt
    push_neg at hgt
    have h64ge : 4 * ‖d'‖ ^ 4 ≤ 64 * ‖c'‖ ^ 2 := by
      by_contra hlt2
      push_neg at hlt2
      have hsum : θ ^ 2 * d' ^ 4 + (d' + θ ^ 6 * c' ^ 2 + d ^ 4) = 0 := by
        have hs := add_self_K (d ^ 4)
        linear_combination hE2 + hs
      apply norm_eq_zero_false hsum
      have hl : ‖θ ^ 2 * d' ^ 4‖ = 4 * ‖d'‖ ^ 4 := by
        rw [norm_mul, norm_pow, norm_pow, hθ]; norm_num
      rw [hl]
      have h1 : ‖d'‖ < 4 * ‖d'‖ ^ 4 := by
        have h3 : 1 ≤ ‖d'‖ ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hD'_ge 3
          norm_num at this; exact this
        have h4 : ‖d'‖ ^ 4 = ‖d'‖ ^ 3 * ‖d'‖ := by ring
        nlinarith only [h3, h4, hD'_ge]
      have h2 : ‖θ ^ 6 * c' ^ 2‖ < 4 * ‖d'‖ ^ 4 := by
        rw [norm_mul, norm_pow, norm_pow, hθ]; norm_num; linarith
      have h3 : ‖d ^ 4‖ < 4 * ‖d'‖ ^ 4 := by rw [norm_pow]; linarith
      exact lt_of_le_of_lt (norm_add_le_max_K _ _)
        (max_lt (lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt h1 h2)) h3)
    have hsum : θ ^ 10 * c' ^ 8 + (d' + θ ^ 8 * c' ^ 4 + (d ^ 4 + θ ^ 6 * c ^ 8)) = 0 := by
      have hs := add_self_K (d ^ 4 + θ ^ 6 * c ^ 8)
      linear_combination hE3 + hs
    apply norm_eq_zero_false hsum
    have hl : ‖θ ^ 10 * c' ^ 8‖ = 1024 * ‖c'‖ ^ 8 := by
      rw [norm_mul, norm_pow, norm_pow, hθ]; norm_num
    rw [hl]
    have hC'2 : (1 / 2 : ℝ) < ‖c'‖ ^ 2 := by linarith
    have hC'4 : (1 / 4 : ℝ) < ‖c'‖ ^ 4 := by
      have h := pow_lt_pow_left₀ hC'2 (by norm_num) (by norm_num : 2 ≠ 0)
      have heq : (‖c'‖ ^ 2) ^ 2 = ‖c'‖ ^ 4 := by ring
      norm_num at h; linarith
    have hC'8 : (1 / 16 : ℝ) < ‖c'‖ ^ 8 := by
      have h := pow_lt_pow_left₀ hC'4 (by norm_num) (by norm_num : 2 ≠ 0)
      have heq : (‖c'‖ ^ 4) ^ 2 = ‖c'‖ ^ 8 := by ring
      norm_num at h; linarith
    have h1 : ‖d'‖ < 1024 * ‖c'‖ ^ 8 := by
      have hsq : ‖d'‖ ^ 4 ≤ 16 * ‖c'‖ ^ 2 := by linarith
      have h16 : (‖d'‖ ^ 4) ^ 4 ≤ (16 * ‖c'‖ ^ 2) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hsq 4
      have h16eq1 : (‖d'‖ ^ 4) ^ 4 = ‖d'‖ ^ 16 := by ring
      have h16eq2 : (16 * ‖c'‖ ^ 2) ^ 4 = 65536 * ‖c'‖ ^ 8 := by ring
      have h16' : ‖d'‖ ^ 16 ≤ 65536 * ‖c'‖ ^ 8 := by linarith
      have hbig : 64 * ‖d'‖ < ‖d'‖ ^ 16 := by
        have h12 : 512 < ‖d'‖ ^ 12 := by
          have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 3 ≠ 0)
          have heq : (‖d'‖ ^ 4) ^ 3 = ‖d'‖ ^ 12 := by ring
          norm_num at this; linarith
        have h3 : 1 ≤ ‖d'‖ ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hD'_ge 3
          norm_num at this; exact this
        have h15 : 512 < ‖d'‖ ^ 15 := by
          have heq : ‖d'‖ ^ 15 = ‖d'‖ ^ 12 * ‖d'‖ ^ 3 := by ring
          nlinarith only [h12, h3, heq]
        have h16f : ‖d'‖ ^ 16 = ‖d'‖ ^ 15 * ‖d'‖ := by ring
        nlinarith only [h15, h16f, hD'_ge]
      linarith
    have h2 : ‖θ ^ 8 * c' ^ 4‖ < 1024 * ‖c'‖ ^ 8 := by
      rw [norm_mul, norm_pow, norm_pow, hθ]
      have heq : ‖c'‖ ^ 8 = ‖c'‖ ^ 4 * ‖c'‖ ^ 4 := by ring
      norm_num; nlinarith only [heq, hC'4]
    have h3 : ‖d ^ 4 + θ ^ 6 * c ^ 8‖ < 1024 * ‖c'‖ ^ 8 := by
      rw [hrhs]; linarith
    exact lt_of_le_of_lt (norm_add_le_max_K _ _)
      (max_lt (lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt h1 h2)) h3)
  have hCD' : 8 * ‖c'‖ ^ 4 < ‖d'‖ ^ 2 := by
    by_contra hge
    push_neg at hge
    have hsum : θ ^ 6 * c' ^ 2 + (d' + θ ^ 2 * d' ^ 4 + d ^ 4) = 0 := by
      have hs := add_self_K (d ^ 4)
      linear_combination hE2 + hs
    apply norm_eq_zero_false hsum
    have hl : ‖θ ^ 6 * c' ^ 2‖ = 64 * ‖c'‖ ^ 2 := by
      rw [norm_mul, norm_pow, norm_pow, hθ]; norm_num
    rw [hl]
    have h64sq : 512 * ‖d'‖ ^ 2 ≤ (64 * ‖c'‖ ^ 2) ^ 2 := by
      have heq : (64 * ‖c'‖ ^ 2) ^ 2 = 4096 * ‖c'‖ ^ 4 := by ring
      linarith
    have hD'6 : ‖d'‖ ^ 6 < 32 := by
      have h12 : (‖d'‖ ^ 6) ^ 2 = (‖d'‖ ^ 4) ^ 3 := by ring
      have h512 : (‖d'‖ ^ 4) ^ 3 ≤ 8 ^ 3 := pow_le_pow_left₀ (by positivity) hD'_le 3
      norm_num at h512
      nlinarith only [h12, h512, show (0 : ℝ) ≤ ‖d'‖ ^ 6 by positivity]
    have h1 : ‖d'‖ < 64 * ‖c'‖ ^ 2 := by
      have : ‖d'‖ ^ 2 < (64 * ‖c'‖ ^ 2) ^ 2 := by nlinarith only [h64sq, hD'_ge]
      nlinarith only [this, hD'0, show (0 : ℝ) ≤ ‖c'‖ ^ 2 by positivity]
    have h2 : ‖θ ^ 2 * d' ^ 4‖ < 64 * ‖c'‖ ^ 2 := by
      rw [norm_mul, norm_pow, norm_pow, hθ]
      have h8eq : ‖d'‖ ^ 8 = ‖d'‖ ^ 6 * ‖d'‖ ^ 2 := by ring
      have hD'2pos : 0 < ‖d'‖ ^ 2 := by nlinarith only [hD'_ge]
      have hmul : 16 * ‖d'‖ ^ 8 < 512 * ‖d'‖ ^ 2 := by nlinarith only [h8eq, hD'6, hD'2pos]
      have : (4 * ‖d'‖ ^ 4) ^ 2 < (64 * ‖c'‖ ^ 2) ^ 2 := by nlinarith only [hmul, h64sq]
      norm_num; nlinarith only [this, show (0 : ℝ) ≤ ‖d'‖ ^ 4 by positivity, show (0 : ℝ) ≤ ‖c'‖ ^ 2 by positivity]
    have h3 : ‖d ^ 4‖ < 64 * ‖c'‖ ^ 2 := by
      rw [norm_pow]
      have hD'2ge : 1 ≤ ‖d'‖ ^ 2 := by nlinarith only [hD'_ge]
      have : (‖d‖ ^ 4) ^ 2 < (64 * ‖c'‖ ^ 2) ^ 2 := by nlinarith only [hD_le, hD4_ge, h64sq, hD'2ge]
      nlinarith only [this, hD4_ge, show (0 : ℝ) ≤ ‖c'‖ ^ 2 by positivity]
    exact lt_of_le_of_lt (norm_add_le_max_K _ _)
      (max_lt (lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt h1 h2)) h3)
  exact ⟨hD'_ge, hD'_le, hCD'⟩

private lemma part1_rowSol_A_zero (θ : K) (hθ : ‖θ‖ = 2)
    (y : ℕ → Ix → K) (hy : rowSol θ !![θ, θ ^ 6; (θ ^ 2)⁻¹, 0] y) : y = 0 := by
  obtain ⟨hu0, hu1, hE1, hE2, hE3⟩ := rowSol_A_eqs θ hθ y hy
  by_contra hne
  have hex : ∃ n, y n (Sum.inr 0) ≠ 0 ∨ y n (Sum.inr 1) ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hne
    funext n i
    rcases i with i | i
    · fin_cases i
      · change y n (Sum.inl 0) = 0
        rw [hu0 n, (hall n).1]
        cases n with
        | zero => simp [prev]
        | succ m => rw [prev, (hall m).1]; simp
      · change y n (Sum.inl 1) = 0
        rw [hu1 n, (hall n).2]
        cases n with
        | zero => simp [prev]
        | succ m => rw [prev, (hall m).2]; simp
    · fin_cases i
      · exact (hall n).1
      · exact (hall n).2
  classical
  let k := Nat.find hex
  have hk_ne : y k (Sum.inr 0) ≠ 0 ∨ y k (Sum.inr 1) ≠ 0 := Nat.find_spec hex
  have hprev0 : prev y k (Sum.inr 0) = 0 ∧ prev y k (Sum.inr 1) = 0 := by
    cases hk : k with
    | zero => simp [prev]
    | succ m =>
      have hm := Nat.find_min hex (show m < k by omega)
      push_neg at hm
      exact hm
  have hbase : 1 ≤ ‖y k (Sum.inr 1)‖ ∧ ‖y k (Sum.inr 1)‖ ^ 4 ≤ 8 ∧
      8 * ‖y k (Sum.inr 0)‖ ^ 4 < ‖y k (Sum.inr 1)‖ ^ 2 := by
    have e1 := hE1 k
    have e2 := hE2 k
    have e3 := hE3 k
    rw [hprev0.1] at e1
    rw [hprev0.2] at e2
    rw [hprev0.1, hprev0.2] at e3
    simp only [zero_pow (by norm_num : 4 ≠ 0), zero_pow (by norm_num : 8 ≠ 0), mul_zero,
      add_zero] at e1 e2 e3
    exact rowSol_A_base θ _ _ hθ hk_ne e1 e2 e3
  have hinv : ∀ m, 1 ≤ ‖y (k + m) (Sum.inr 1)‖ ∧ ‖y (k + m) (Sum.inr 1)‖ ^ 4 ≤ 8 ∧
      8 * ‖y (k + m) (Sum.inr 0)‖ ^ 4 < ‖y (k + m) (Sum.inr 1)‖ ^ 2 := by
    intro m
    induction m with
    | zero => simpa using hbase
    | succ m ih =>
      exact rowSol_A_step θ _ _ _ _ hθ ih.1 ih.2.1 ih.2.2 (hE2 (k + m + 1)) (hE3 (k + m + 1))
  have htend : Tendsto (fun n => ‖y n (Sum.inr 1)‖) atTop (nhds 0) := by
    simpa using (hy.1 (Sum.inr 1)).norm
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (1 / 2) (by norm_num)
  have hlt := hN (k + N) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
  linarith [(hinv N).1]

end Part1_RowSolA

section Part4_ColSolAT

variable {K : Type} [NormedField K] [CharP K 2] [IsUltrametricDist K]

private lemma colSol_AT_eqs (θ : K) (hθ : ‖θ‖ = 2)
    (x : ℕ → Ix → K) (hx : colSol θ !![θ, θ ^ 6; (θ ^ 2)⁻¹, 0].transpose x) :
    (∀ n, x n (Sum.inr 0) = (x n (Sum.inl 0)) ^ 2) ∧
    (∀ n, x n (Sum.inr 1) = (x n (Sum.inl 1)) ^ 2) ∧
    (∀ n, (x n (Sum.inl 0)) ^ 4 + θ * (x n (Sum.inl 0)) ^ 2 +
      (θ ^ 2)⁻¹ * (x n (Sum.inl 1)) ^ 2 + θ * x n (Sum.inl 0) = prev x n (Sum.inl 0)) ∧
    (∀ n, (x n (Sum.inl 1)) ^ 4 + θ ^ 6 * (x n (Sum.inl 0)) ^ 2 +
      θ * x n (Sum.inl 1) = prev x n (Sum.inl 1)) ∧
    (∀ n, θ * x n (Sum.inl 1) + θ ^ 4 * (x n (Sum.inl 0)) ^ 8 +
      θ ^ 6 * (x n (Sum.inl 0)) ^ 4 = prev x n (Sum.inl 1) +
      θ ^ 4 * (prev x n (Sum.inl 0)) ^ 2) := by
  have hθ0 : θ ≠ 0 := by intro h; rw [h, norm_zero] at hθ; norm_num at hθ
  have hw0 : ∀ n, x n (Sum.inr 0) = (x n (Sum.inl 0)) ^ 2 := by
    intro n
    have h := congr_fun (hx.2 n) (Sum.inl 0)
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Qzero, Qone, fr] at h
    exact h
  have hw1 : ∀ n, x n (Sum.inr 1) = (x n (Sum.inl 1)) ^ 2 := by
    intro n
    have h := congr_fun (hx.2 n) (Sum.inl 1)
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Qzero, Qone, fr] at h
    exact h
  have hF1 : ∀ n, (x n (Sum.inl 0)) ^ 4 + θ * (x n (Sum.inl 0)) ^ 2 +
      (θ ^ 2)⁻¹ * (x n (Sum.inl 1)) ^ 2 + θ * x n (Sum.inl 0) = prev x n (Sum.inl 0) := by
    intro n
    have h := congr_fun (hx.2 n) (Sum.inr 0)
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      Qzero, Qone, fr, neg_eq_self_K] at h
    rw [hw0 n, hw1 n] at h
    have hp4 : ((x n (Sum.inl 0)) ^ 2) ^ 2 = (x n (Sum.inl 0)) ^ 4 := by ring
    rw [hp4] at h
    have hs1 := add_self_K ((x n (Sum.inl 0)) ^ 4)
    have hs2 := add_self_K (prev x n (Sum.inl 0))
    linear_combination h + hs1 - hs2
  have hF2 : ∀ n, (x n (Sum.inl 1)) ^ 4 + θ ^ 6 * (x n (Sum.inl 0)) ^ 2 +
      θ * x n (Sum.inl 1) = prev x n (Sum.inl 1) := by
    intro n
    have h := congr_fun (hx.2 n) (Sum.inr 1)
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      Qzero, Qone, fr, neg_eq_self_K] at h
    rw [hw0 n, hw1 n] at h
    have hp4 : ((x n (Sum.inl 1)) ^ 2) ^ 2 = (x n (Sum.inl 1)) ^ 4 := by ring
    rw [hp4] at h
    have hs1 := add_self_K ((x n (Sum.inl 1)) ^ 4)
    have hs2 := add_self_K (prev x n (Sum.inl 1))
    linear_combination h + hs1 - hs2
  have hF3 : ∀ n, θ * x n (Sum.inl 1) + θ ^ 4 * (x n (Sum.inl 0)) ^ 8 +
      θ ^ 6 * (x n (Sum.inl 0)) ^ 4 = prev x n (Sum.inl 1) +
      θ ^ 4 * (prev x n (Sum.inl 0)) ^ 2 := by
    intro n
    have hf1 := congrArg (fun t => θ ^ 4 * t ^ 2) (hF1 n)
    simp only [add_sq_K] at hf1
    have hinv : θ ^ 4 * ((θ ^ 2)⁻¹ * (x n (Sum.inl 1)) ^ 2) ^ 2 =
        (x n (Sum.inl 1)) ^ 4 := by
      have hθ2 : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ0
      field_simp [hθ2]
    have hf1' : θ ^ 4 * (x n (Sum.inl 0)) ^ 8 + θ ^ 6 * (x n (Sum.inl 0)) ^ 4 +
        (x n (Sum.inl 1)) ^ 4 + θ ^ 6 * (x n (Sum.inl 0)) ^ 2 =
        θ ^ 4 * (prev x n (Sum.inl 0)) ^ 2 := by
      calc θ ^ 4 * (x n (Sum.inl 0)) ^ 8 + θ ^ 6 * (x n (Sum.inl 0)) ^ 4 +
          (x n (Sum.inl 1)) ^ 4 + θ ^ 6 * (x n (Sum.inl 0)) ^ 2
          = θ ^ 4 * ((((x n (Sum.inl 0)) ^ 4) ^ 2 + (θ * (x n (Sum.inl 0)) ^ 2) ^ 2 +
              ((θ ^ 2)⁻¹ * (x n (Sum.inl 1)) ^ 2) ^ 2) +
              (θ * x n (Sum.inl 0)) ^ 2) := by
            rw [mul_add, mul_add, mul_add, hinv]; ring
        _ = θ ^ 4 * (prev x n (Sum.inl 0)) ^ 2 := hf1
    have hf2 := hF2 n
    have hc1 := add_self_K ((x n (Sum.inl 1)) ^ 4)
    have hc2 := add_self_K (θ ^ 6 * (x n (Sum.inl 0)) ^ 2)
    linear_combination hf1' + hf2 - hc1 - hc2
  exact ⟨hw0, hw1, hF1, hF2, hF3⟩

private lemma colSol_AT_base (θ a b : K) (hθ : ‖θ‖ = 2)
    (hne : a ≠ 0 ∨ b ≠ 0)
    (hF1 : a ^ 4 + θ * a ^ 2 + (θ ^ 2)⁻¹ * b ^ 2 + θ * a = 0)
    (hF2 : b ^ 4 + θ ^ 6 * a ^ 2 + θ * b = 0)
    (hF3 : θ * b + θ ^ 4 * a ^ 8 + θ ^ 6 * a ^ 4 = 0) :
    (1 / 2 : ℝ) ≤ ‖a‖ ∧ ‖a‖ ^ 2 ≤ 2 ∧ ‖b‖ ^ 4 ≤ 128 := by
  have hθ0 : θ ≠ 0 := by intro h; rw [h, norm_zero] at hθ; norm_num at hθ
  have hA0 : 0 ≤ ‖a‖ := norm_nonneg a
  have hB0 : 0 ≤ ‖b‖ := norm_nonneg b
  have hApos : 0 < ‖a‖ := by
    rcases hne with ha | hb
    · exact norm_pos_iff.mpr ha
    · by_contra h
      have ha0 : a = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h) hA0)
      rw [ha0] at hF3
      simp only [zero_pow (by norm_num : 8 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
        mul_zero, add_zero] at hF3
      exact hb ((mul_eq_zero.mp hF3).resolve_left hθ0)
  have hb_eq : b = θ ^ 3 * a ^ 8 + θ ^ 5 * a ^ 4 := by
    have hmul : θ * b = θ * (θ ^ 3 * a ^ 8 + θ ^ 5 * a ^ 4) := by
      have hs := add_self_K (θ ^ 4 * a ^ 8 + θ ^ 6 * a ^ 4)
      linear_combination hF3 - hs
    exact mul_left_cancel₀ hθ0 hmul
  have hpoly : θ * a + θ * a ^ 2 + a ^ 4 + θ ^ 8 * a ^ 8 + θ ^ 4 * a ^ 16 = 0 := by
    have hbsq : (θ ^ 2)⁻¹ * b ^ 2 = θ ^ 4 * a ^ 16 + θ ^ 8 * a ^ 8 := by
      rw [hb_eq, add_sq_K]
      have hθ2 : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ0
      field_simp [hθ2]
      try ring
    rw [hbsq] at hF1
    linear_combination hF1
  have hA_ge : (1 / 2 : ℝ) ≤ ‖a‖ := by
    by_contra hlt
    push_neg at hlt
    have hsum : θ * a + (θ * a ^ 2 + a ^ 4 + θ ^ 8 * a ^ 8 + θ ^ 4 * a ^ 16) = 0 := by
      linear_combination hpoly
    apply norm_eq_zero_false hsum
    have hl : ‖θ * a‖ = 2 * ‖a‖ := by rw [norm_mul, hθ]
    rw [hl]
    have h1 : ‖θ * a ^ 2‖ < 2 * ‖a‖ := by rw [norm_mul, norm_pow, hθ]; nlinarith
    have h2 : ‖a ^ 4‖ < 2 * ‖a‖ := by
      rw [norm_pow]
      have h3' : ‖a‖ ^ 3 < (1 / 2 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt hA0 (by norm_num)
      norm_num at h3'; nlinarith
    have h3 : ‖θ ^ 8 * a ^ 8‖ < 2 * ‖a‖ := by
      rw [norm_mul, norm_pow, norm_pow, hθ]
      have h7 : ‖a‖ ^ 7 < (1 / 2 : ℝ) ^ 7 := pow_lt_pow_left₀ hlt hA0 (by norm_num)
      norm_num at h7 ⊢; nlinarith
    have h4 : ‖θ ^ 4 * a ^ 16‖ < 2 * ‖a‖ := by
      rw [norm_mul, norm_pow, norm_pow, hθ]
      have h15 : ‖a‖ ^ 15 < (1 / 2 : ℝ) ^ 15 := pow_lt_pow_left₀ hlt hA0 (by norm_num)
      norm_num at h15 ⊢; nlinarith
    refine lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt ?_ h4)
    refine lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt ?_ h3)
    exact lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt h1 h2)
  have hA_le : ‖a‖ ^ 2 ≤ 2 := by
    by_contra hgt
    push_neg at hgt
    have hsum : θ ^ 4 * a ^ 16 + (θ * a + θ * a ^ 2 + a ^ 4 + θ ^ 8 * a ^ 8) = 0 := by
      linear_combination hpoly
    apply norm_eq_zero_false hsum
    have hl : ‖θ ^ 4 * a ^ 16‖ = 16 * ‖a‖ ^ 16 := by
      rw [norm_mul, norm_pow, norm_pow, hθ]; norm_num
    rw [hl]
    have hA4 : (4 : ℝ) < ‖a‖ ^ 4 := by nlinarith
    have hA8 : (16 : ℝ) < ‖a‖ ^ 8 := by nlinarith
    have hA16 : (256 : ℝ) < ‖a‖ ^ 16 := by nlinarith
    have hchain1 : ‖a‖ < ‖a‖ ^ 2 := by nlinarith
    have hchain2 : ‖a‖ ^ 2 < ‖a‖ ^ 4 := by nlinarith
    have hchain3 : ‖a‖ ^ 4 < ‖a‖ ^ 8 := by nlinarith
    have hchain4 : 16 * ‖a‖ ^ 8 < ‖a‖ ^ 16 := by nlinarith
    have h1 : ‖θ * a‖ < 16 * ‖a‖ ^ 16 := by
      rw [norm_mul, hθ]; linarith
    have h2 : ‖θ * a ^ 2‖ < 16 * ‖a‖ ^ 16 := by
      rw [norm_mul, norm_pow, hθ]; linarith
    have h3 : ‖a ^ 4‖ < 16 * ‖a‖ ^ 16 := by rw [norm_pow]; linarith
    have h4 : ‖θ ^ 8 * a ^ 8‖ < 16 * ‖a‖ ^ 16 := by
      rw [norm_mul, norm_pow, norm_pow, hθ]; linarith
    refine lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt ?_ h4)
    refine lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt ?_ h3)
    exact lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt h1 h2)
  have hB_le : ‖b‖ ^ 4 ≤ 128 := by
    by_contra hgt
    push_neg at hgt
    have hsum : b ^ 4 + (θ ^ 6 * a ^ 2 + θ * b) = 0 := by linear_combination hF2
    apply norm_eq_zero_false hsum
    rw [norm_pow]
    have h1 : ‖θ ^ 6 * a ^ 2‖ < ‖b‖ ^ 4 := by
      rw [norm_mul, norm_pow, norm_pow, hθ]; nlinarith
    have h2 : ‖θ * b‖ < ‖b‖ ^ 4 := by
      rw [norm_mul, hθ]
      have hB2 : 4 < ‖b‖ ^ 2 := by nlinarith
      have hB1 : 2 < ‖b‖ := by nlinarith
      nlinarith
    exact lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt h1 h2)
  exact ⟨hA_ge, hA_le, hB_le⟩

private lemma colSol_AT_step (θ a b a' b' : K) (hθ : ‖θ‖ = 2)
    (hA_ge : (1 / 2 : ℝ) ≤ ‖a‖) (hA_le : ‖a‖ ^ 2 ≤ 2) (hB_le : ‖b‖ ^ 4 ≤ 128)
    (hF2 : b' ^ 4 + θ ^ 6 * a' ^ 2 + θ * b' = b)
    (hF3 : θ * b' + θ ^ 4 * a' ^ 8 + θ ^ 6 * a' ^ 4 = b + θ ^ 4 * a ^ 2) :
    (1 / 2 : ℝ) ≤ ‖a'‖ ∧ ‖a'‖ ^ 2 ≤ 2 ∧ ‖b'‖ ^ 4 ≤ 128 := by
  have hA0 : 0 ≤ ‖a‖ := norm_nonneg a
  have hB0 : 0 ≤ ‖b‖ := norm_nonneg b
  have hA'0 : 0 ≤ ‖a'‖ := norm_nonneg a'
  have hB'0 : 0 ≤ ‖b'‖ := norm_nonneg b'
  have hB_lt4 : ‖b‖ < 4 := by
    by_contra hge
    push_neg at hge
    have : (4 : ℝ) ^ 4 ≤ ‖b‖ ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
    norm_num at this; linarith
  have hrhs : ‖b + θ ^ 4 * a ^ 2‖ = 16 * ‖a‖ ^ 2 := by
    have hlt : ‖b‖ < ‖θ ^ 4 * a ^ 2‖ := by
      rw [norm_mul, norm_pow, norm_pow, hθ]; norm_num; nlinarith only [hB_lt4, hA_ge]
    rw [add_comm, norm_add_eq_left_K hlt, norm_mul, norm_pow, norm_pow, hθ]
    norm_num
  have hA'_le : ‖a'‖ ^ 2 ≤ 2 := by
    by_contra hgt
    push_neg at hgt
    have hA'4 : (4 : ℝ) < ‖a'‖ ^ 4 := by
      have h := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 2 ≠ 0)
      have heq : (‖a'‖ ^ 2) ^ 2 = ‖a'‖ ^ 4 := by ring
      norm_num at h; linarith
    have hA'8 : (16 : ℝ) < ‖a'‖ ^ 8 := by
      have h := pow_lt_pow_left₀ hA'4 (by norm_num) (by norm_num : 2 ≠ 0)
      have heq : (‖a'‖ ^ 4) ^ 2 = ‖a'‖ ^ 8 := by ring
      norm_num at h; linarith
    have hB'big : 16 * ‖a'‖ ^ 8 ≤ 2 * ‖b'‖ := by
      by_contra hlt2
      push_neg at hlt2
      have hsum : θ ^ 4 * a' ^ 8 + (θ * b' + θ ^ 6 * a' ^ 4 + (b + θ ^ 4 * a ^ 2)) = 0 := by
        have hs := add_self_K (b + θ ^ 4 * a ^ 2)
        linear_combination hF3 + hs
      apply norm_eq_zero_false hsum
      have hl : ‖θ ^ 4 * a' ^ 8‖ = 16 * ‖a'‖ ^ 8 := by
        rw [norm_mul, norm_pow, norm_pow, hθ]; norm_num
      rw [hl]
      have h1 : ‖θ * b'‖ < 16 * ‖a'‖ ^ 8 := by rw [norm_mul, hθ]; exact hlt2
      have h2 : ‖θ ^ 6 * a' ^ 4‖ < 16 * ‖a'‖ ^ 8 := by
        rw [norm_mul, norm_pow, norm_pow, hθ]
        have heq : ‖a'‖ ^ 8 = ‖a'‖ ^ 4 * ‖a'‖ ^ 4 := by ring
        norm_num; nlinarith only [heq, hA'4]
      have h3 : ‖b + θ ^ 4 * a ^ 2‖ < 16 * ‖a'‖ ^ 8 := by
        rw [hrhs]; linarith
      exact lt_of_le_of_lt (norm_add_le_max_K _ _)
        (max_lt (lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt h1 h2)) h3)
    have hsum : b' ^ 4 + (θ ^ 6 * a' ^ 2 + θ * b' + b) = 0 := by
      have hs := add_self_K b
      linear_combination hF2 + hs
    apply norm_eq_zero_false hsum
    rw [norm_pow]
    have hB'ge128 : 128 < ‖b'‖ := by linarith
    have hB'4big : ‖b'‖ < ‖b'‖ ^ 4 := by
      have h2 : 128 ^ 2 < ‖b'‖ ^ 2 := pow_lt_pow_left₀ hB'ge128 (by norm_num) (by norm_num)
      have h3 : 128 ^ 3 < ‖b'‖ ^ 3 := pow_lt_pow_left₀ hB'ge128 (by norm_num) (by norm_num)
      have h4 : ‖b'‖ ^ 4 = ‖b'‖ ^ 3 * ‖b'‖ := by ring
      norm_num at h3; nlinarith only [h3, h4, hB'ge128]
    have h1 : ‖θ ^ 6 * a' ^ 2‖ < ‖b'‖ ^ 4 := by
      rw [norm_mul, norm_pow, norm_pow, hθ]
      have hB'ge : 8 * ‖a'‖ ^ 8 ≤ ‖b'‖ := by linarith
      have hchain : 64 * ‖a'‖ ^ 2 < 8 * ‖a'‖ ^ 8 := by
        have h1 : ‖a'‖ ^ 4 = ‖a'‖ ^ 2 * ‖a'‖ ^ 2 := by ring
        have h2 : ‖a'‖ ^ 8 = ‖a'‖ ^ 4 * ‖a'‖ ^ 4 := by ring
        nlinarith only [hgt, hA'4, hA'8, h1, h2]
      norm_num; linarith
    have h2 : ‖θ * b'‖ < ‖b'‖ ^ 4 := by
      rw [norm_mul, hθ]
      have h3 : 128 ^ 3 < ‖b'‖ ^ 3 := pow_lt_pow_left₀ hB'ge128 (by norm_num) (by norm_num)
      have h4 : ‖b'‖ ^ 4 = ‖b'‖ ^ 3 * ‖b'‖ := by ring
      norm_num at h3; nlinarith only [h3, h4, hB'ge128]
    have h3 : ‖b‖ < ‖b'‖ ^ 4 := by linarith
    exact lt_of_le_of_lt (norm_add_le_max_K _ _)
      (max_lt (lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt h1 h2)) h3)
  have hB'_le : ‖b'‖ ^ 4 ≤ 128 := by
    by_contra hgt
    push_neg at hgt
    have hsum : b' ^ 4 + (θ ^ 6 * a' ^ 2 + θ * b' + b) = 0 := by
      have hs := add_self_K b
      linear_combination hF2 + hs
    apply norm_eq_zero_false hsum
    rw [norm_pow]
    have h1 : ‖θ ^ 6 * a' ^ 2‖ < ‖b'‖ ^ 4 := by
      rw [norm_mul, norm_pow, norm_pow, hθ]; norm_num; linarith
    have h2 : ‖θ * b'‖ < ‖b'‖ ^ 4 := by
      rw [norm_mul, hθ]
      have hB'2 : (4 : ℝ) < ‖b'‖ ^ 2 := by
        by_contra hle; push_neg at hle
        have := pow_le_pow_left₀ (by positivity) hle 2
        have heq : (‖b'‖ ^ 2) ^ 2 = ‖b'‖ ^ 4 := by ring
        norm_num at this; linarith
      have hB'1 : (2 : ℝ) < ‖b'‖ := by nlinarith only [hB'2, hB'0]
      have hB'3 : (8 : ℝ) < ‖b'‖ ^ 3 := by
        have := pow_lt_pow_left₀ hB'1 (by norm_num) (by norm_num : 3 ≠ 0)
        norm_num at this; exact this
      have h4 : ‖b'‖ ^ 4 = ‖b'‖ ^ 3 * ‖b'‖ := by ring
      nlinarith only [hB'3, h4, hB'1]
    have h3 : ‖b‖ < ‖b'‖ ^ 4 := by linarith
    exact lt_of_le_of_lt (norm_add_le_max_K _ _)
      (max_lt (lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt h1 h2)) h3)
  have hA'_ge : (1 / 2 : ℝ) ≤ ‖a'‖ := by
    by_contra hlt
    push_neg at hlt
    have hB'ge2 : 2 ≤ ‖b'‖ := by
      by_contra hB'lt2
      push_neg at hB'lt2
      have hsum : (b + θ ^ 4 * a ^ 2) + (θ * b' + θ ^ 4 * a' ^ 8 + θ ^ 6 * a' ^ 4) = 0 := by
        rw [hF3, add_self_K]
      apply norm_eq_zero_false hsum
      rw [hrhs]
      have hge4 : 4 ≤ 16 * ‖a‖ ^ 2 := by nlinarith only [hA_ge]
      have h1 : ‖θ * b'‖ < 16 * ‖a‖ ^ 2 := by rw [norm_mul, hθ]; linarith
      have h2 : ‖θ ^ 4 * a' ^ 8‖ < 16 * ‖a‖ ^ 2 := by
        rw [norm_mul, norm_pow, norm_pow, hθ]
        have h8 : ‖a'‖ ^ 8 < (1 / 2 : ℝ) ^ 8 := pow_lt_pow_left₀ hlt hA'0 (by norm_num)
        norm_num at h8 ⊢; linarith
      have h3 : ‖θ ^ 6 * a' ^ 4‖ < 16 * ‖a‖ ^ 2 := by
        rw [norm_mul, norm_pow, norm_pow, hθ]
        have h4 : ‖a'‖ ^ 4 < (1 / 2 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt hA'0 (by norm_num)
        norm_num at h4 ⊢; linarith
      exact lt_of_le_of_lt (norm_add_le_max_K _ _)
        (max_lt (lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt h1 h2)) h3)
    have hsum : b' ^ 4 + (θ ^ 6 * a' ^ 2 + θ * b' + b) = 0 := by
      have hs := add_self_K b
      linear_combination hF2 + hs
    apply norm_eq_zero_false hsum
    rw [norm_pow]
    have hB'4ge : 16 ≤ ‖b'‖ ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB'ge2 4
      norm_num at this; exact this
    have h1 : ‖θ ^ 6 * a' ^ 2‖ < ‖b'‖ ^ 4 := by
      rw [norm_mul, norm_pow, norm_pow, hθ]; norm_num; nlinarith only [hlt, hA'0, hB'4ge]
    have h2 : ‖θ * b'‖ < ‖b'‖ ^ 4 := by
      rw [norm_mul, hθ]
      have h3 : 8 ≤ ‖b'‖ ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB'ge2 3
        norm_num at this; exact this
      have h4 : ‖b'‖ ^ 4 = ‖b'‖ ^ 3 * ‖b'‖ := by ring
      nlinarith only [h3, h4, hB'ge2]
    have h3 : ‖b‖ < ‖b'‖ ^ 4 := by linarith
    exact lt_of_le_of_lt (norm_add_le_max_K _ _)
      (max_lt (lt_of_le_of_lt (norm_add_le_max_K _ _) (max_lt h1 h2)) h3)
  exact ⟨hA'_ge, hA'_le, hB'_le⟩

private lemma part4_colSol_AT_zero (θ : K) (hθ : ‖θ‖ = 2)
    (x : ℕ → Ix → K) (hx : colSol θ !![θ, θ ^ 6; (θ ^ 2)⁻¹, 0].transpose x) : x = 0 := by
  obtain ⟨hw0, hw1, hF1, hF2, hF3⟩ := colSol_AT_eqs θ hθ x hx
  by_contra hne
  have hex : ∃ n, x n (Sum.inl 0) ≠ 0 ∨ x n (Sum.inl 1) ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hne
    funext n i
    rcases i with i | i
    · fin_cases i
      · exact (hall n).1
      · exact (hall n).2
    · fin_cases i
      · change x n (Sum.inr 0) = 0
        rw [hw0 n, (hall n).1]; simp
      · change x n (Sum.inr 1) = 0
        rw [hw1 n, (hall n).2]; simp
  classical
  let k := Nat.find hex
  have hk_ne : x k (Sum.inl 0) ≠ 0 ∨ x k (Sum.inl 1) ≠ 0 := Nat.find_spec hex
  have hprev0 : prev x k (Sum.inl 0) = 0 ∧ prev x k (Sum.inl 1) = 0 := by
    cases hk : k with
    | zero => simp [prev]
    | succ m =>
      have hm := Nat.find_min hex (show m < k by omega)
      push_neg at hm
      exact hm
  have hbase : (1 / 2 : ℝ) ≤ ‖x k (Sum.inl 0)‖ ∧ ‖x k (Sum.inl 0)‖ ^ 2 ≤ 2 ∧
      ‖x k (Sum.inl 1)‖ ^ 4 ≤ 128 := by
    have f1 := hF1 k
    have f2 := hF2 k
    have f3 := hF3 k
    rw [hprev0.1] at f1
    rw [hprev0.2] at f2
    rw [hprev0.1, hprev0.2] at f3
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at f3
    exact colSol_AT_base θ _ _ hθ hk_ne f1 f2 f3
  have hinv : ∀ m, (1 / 2 : ℝ) ≤ ‖x (k + m) (Sum.inl 0)‖ ∧
      ‖x (k + m) (Sum.inl 0)‖ ^ 2 ≤ 2 ∧ ‖x (k + m) (Sum.inl 1)‖ ^ 4 ≤ 128 := by
    intro m
    induction m with
    | zero => simpa using hbase
    | succ m ih =>
      exact colSol_AT_step θ _ _ _ _ hθ ih.1 ih.2.1 ih.2.2 (hF2 (k + m + 1)) (hF3 (k + m + 1))
  have htend : Tendsto (fun n => ‖x n (Sum.inl 0)‖) atTop (nhds 0) := by
    simpa using (hx.1 (Sum.inl 0)).norm
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (1 / 4) (by norm_num)
  have hlt := hN (k + N) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
  linarith [(hinv N).1]

end Part4_ColSolAT

section Part2_ColSolA

variable {K : Type} [NormedField K] [CompleteSpace K] [CharP K 2] [IsUltrametricDist K]

private lemma colSol_A_n0 (θ : K) (hθ : ‖θ‖ = 2) :
    ∃ a₀ b₀ : K, ‖a₀‖ ≤ 1 ∧ ‖b₀‖ ≤ 1 / 8 ∧ b₀ ≠ 0 ∧
      a₀ ^ 4 + θ * a₀ ^ 2 + θ ^ 6 * b₀ ^ 2 + θ * a₀ = 0 ∧
      b₀ ^ 4 + (θ ^ 2)⁻¹ * a₀ ^ 2 + θ * b₀ = 0 := by
  have hθ0 : θ ≠ 0 := by intro h; rw [h, norm_zero] at hθ; norm_num at hθ
  let T : K → K := fun b => (θ ^ 3)⁻¹ + (θ ^ 4)⁻¹ * b ^ 3 + (θ ^ 2)⁻¹ * b ^ 7 + b ^ 15
  have hmaps : ∀ b, ‖b‖ ≤ (1 / 8 : ℝ) → ‖T b‖ ≤ (1 / 8 : ℝ) := by
    intro b hb
    have hb0 := norm_nonneg b
    have h1 : ‖(θ ^ 3)⁻¹‖ ≤ 1 / 8 := by rw [norm_inv, norm_pow, hθ]; norm_num
    have h2 : ‖(θ ^ 4)⁻¹ * b ^ 3‖ ≤ 1 / 8 := by
      rw [norm_mul, norm_inv, norm_pow, norm_pow, hθ]
      have : ‖b‖ ^ 3 ≤ (1 / 8 : ℝ) ^ 3 := pow_le_pow_left₀ hb0 hb 3
      norm_num at this ⊢; linarith
    have h3 : ‖(θ ^ 2)⁻¹ * b ^ 7‖ ≤ 1 / 8 := by
      rw [norm_mul, norm_inv, norm_pow, norm_pow, hθ]
      have : ‖b‖ ^ 7 ≤ (1 / 8 : ℝ) ^ 7 := pow_le_pow_left₀ hb0 hb 7
      norm_num at this ⊢; linarith
    have h4 : ‖b ^ 15‖ ≤ 1 / 8 := by
      rw [norm_pow]
      have : ‖b‖ ^ 15 ≤ (1 / 8 : ℝ) ^ 15 := pow_le_pow_left₀ hb0 hb 15
      norm_num at this ⊢; linarith
    refine (norm_add_le_max_K _ _).trans (max_le ?_ h4)
    refine (norm_add_le_max_K _ _).trans (max_le ?_ h3)
    exact (norm_add_le_max_K _ _).trans (max_le h1 h2)
  have hcontr : ∀ x y, ‖x‖ ≤ (1 / 8 : ℝ) → ‖y‖ ≤ (1 / 8 : ℝ) →
      ‖T x - T y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    have hdiff : T x - T y = (θ ^ 4)⁻¹ * (x ^ 3 - y ^ 3) +
        (θ ^ 2)⁻¹ * (x ^ 7 - y ^ 7) + (x ^ 15 - y ^ 15) := by
      simp only [T]; ring
    rw [hdiff]
    have h1 : ‖(θ ^ 4)⁻¹ * (x ^ 3 - y ^ 3)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      rw [norm_mul, norm_inv, norm_pow, hθ]
      have := norm_pow_sub_pow_le hx hy 2
      norm_num at this ⊢; nlinarith [norm_nonneg (x - y)]
    have h2 : ‖(θ ^ 2)⁻¹ * (x ^ 7 - y ^ 7)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      rw [norm_mul, norm_inv, norm_pow, hθ]
      have := norm_pow_sub_pow_le hx hy 6
      norm_num at this ⊢; nlinarith [norm_nonneg (x - y)]
    have h3 : ‖x ^ 15 - y ^ 15‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      have := norm_pow_sub_pow_le hx hy 14
      norm_num at this ⊢; nlinarith [norm_nonneg (x - y)]
    exact (norm_add_le_max_K _ _).trans (max_le ((norm_add_le_max_K _ _).trans (max_le h1 h2)) h3)
  obtain ⟨b₀, hb₀_le, hb₀_fix⟩ := banach_closed_ball T (1 / 8) (by norm_num) hmaps hcontr
  have hb₀_ne : b₀ ≠ 0 := by
    intro h0
    have hfix := hb₀_fix
    rw [h0] at hfix
    simp only [T, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 7 ≠ 0),
      zero_pow (by norm_num : 15 ≠ 0), mul_zero, add_zero] at hfix
    exact inv_ne_zero (pow_ne_zero 3 hθ0) hfix
  let a₀ : K := θ ^ 3 * b₀ ^ 8 + θ ^ 2 * b₀ ^ 4 + θ ^ 3 * b₀
  have ha₀_le : ‖a₀‖ ≤ 1 := by
    have hb0 := norm_nonneg b₀
    have h1 : ‖θ ^ 3 * b₀ ^ 8‖ ≤ 1 := by
      rw [norm_mul, norm_pow, norm_pow, hθ]
      have : ‖b₀‖ ^ 8 ≤ (1 / 8 : ℝ) ^ 8 := pow_le_pow_left₀ hb0 hb₀_le 8
      norm_num at this ⊢; linarith
    have h2 : ‖θ ^ 2 * b₀ ^ 4‖ ≤ 1 := by
      rw [norm_mul, norm_pow, norm_pow, hθ]
      have : ‖b₀‖ ^ 4 ≤ (1 / 8 : ℝ) ^ 4 := pow_le_pow_left₀ hb0 hb₀_le 4
      norm_num at this ⊢; linarith
    have h3 : ‖θ ^ 3 * b₀‖ ≤ 1 := by
      rw [norm_mul, norm_pow, hθ]; norm_num; linarith
    exact (norm_add_le_max_K _ _).trans (max_le ((norm_add_le_max_K _ _).trans (max_le h1 h2)) h3)
  have hpoly : θ ^ 4 * b₀ ^ 2 = θ * b₀ + b₀ ^ 4 + θ ^ 2 * b₀ ^ 8 + θ ^ 4 * b₀ ^ 16 := by
    have h := congrArg (fun t => θ ^ 4 * b₀ * t) hb₀_fix
    dsimp only [T] at h
    have hθ2 : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ0
    have hθ3 : θ ^ 3 ≠ 0 := pow_ne_zero 3 hθ0
    have hθ4 : θ ^ 4 ≠ 0 := pow_ne_zero 4 hθ0
    have hlhs : θ ^ 4 * b₀ * ((θ ^ 3)⁻¹ + (θ ^ 4)⁻¹ * b₀ ^ 3 + (θ ^ 2)⁻¹ * b₀ ^ 7 + b₀ ^ 15) =
        θ * b₀ + b₀ ^ 4 + θ ^ 2 * b₀ ^ 8 + θ ^ 4 * b₀ ^ 16 := by
      field_simp [hθ0, hθ2, hθ3, hθ4]; try ring
    rw [hlhs] at h
    linear_combination -h
  have hC2 : b₀ ^ 4 + (θ ^ 2)⁻¹ * a₀ ^ 2 + θ * b₀ = 0 := by
    have ha0sq : a₀ ^ 2 = θ ^ 6 * b₀ ^ 16 + θ ^ 4 * b₀ ^ 8 + θ ^ 6 * b₀ ^ 2 := by
      dsimp only [a₀]
      rw [add_sq_K, add_sq_K]; ring
    have hmul : (θ ^ 2)⁻¹ * a₀ ^ 2 = θ ^ 4 * b₀ ^ 16 + θ ^ 2 * b₀ ^ 8 + θ ^ 4 * b₀ ^ 2 := by
      rw [ha0sq]
      have hθ2 : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ0
      field_simp [hθ2]; try ring
    rw [hmul, hpoly]
    have hs1 := add_self_K (θ * b₀)
    have hs2 := add_self_K (b₀ ^ 4)
    have hs3 := add_self_K (θ ^ 2 * b₀ ^ 8)
    have hs4 := add_self_K (θ ^ 4 * b₀ ^ 16)
    linear_combination hs1 + hs2 + hs3 + hs4
  have hC1 : a₀ ^ 4 + θ * a₀ ^ 2 + θ ^ 6 * b₀ ^ 2 + θ * a₀ = 0 := by
    have ha0sq2 : a₀ ^ 2 = θ ^ 2 * b₀ ^ 4 + θ ^ 3 * b₀ := by
      have h := congrArg (fun t => θ ^ 2 * t) hC2
      have hθ2 : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ0
      have hl : θ ^ 2 * (b₀ ^ 4 + (θ ^ 2)⁻¹ * a₀ ^ 2 + θ * b₀) =
          θ ^ 2 * b₀ ^ 4 + a₀ ^ 2 + θ ^ 3 * b₀ := by
        field_simp [hθ2]; try ring
      rw [hl, mul_zero] at h
      have hs := add_self_K (θ ^ 2 * b₀ ^ 4 + θ ^ 3 * b₀)
      linear_combination h - hs
    have ha0p4 : a₀ ^ 4 = θ ^ 4 * b₀ ^ 8 + θ ^ 6 * b₀ ^ 2 := by
      calc a₀ ^ 4 = (a₀ ^ 2) ^ 2 := by ring
        _ = (θ ^ 2 * b₀ ^ 4 + θ ^ 3 * b₀) ^ 2 := by rw [ha0sq2]
        _ = (θ ^ 2 * b₀ ^ 4) ^ 2 + (θ ^ 3 * b₀) ^ 2 := add_sq_K _ _
        _ = θ ^ 4 * b₀ ^ 8 + θ ^ 6 * b₀ ^ 2 := by ring
    rw [ha0p4, ha0sq2]
    dsimp only [a₀]
    have hs1 := add_self_K (θ ^ 4 * b₀ ^ 8)
    have hs2 := add_self_K (θ ^ 6 * b₀ ^ 2)
    have hs3 := add_self_K (θ ^ 3 * b₀ ^ 4)
    have hs4 := add_self_K (θ ^ 4 * b₀)
    linear_combination hs1 + hs2 + hs3 + hs4
  exact ⟨a₀, b₀, ha₀_le, hb₀_le, hb₀_ne, hC1, hC2⟩

private lemma colSol_A_step (θ : K) (hθ : ‖θ‖ = 2) (n : ℕ) (ap bp : K)
    (hap : ‖ap‖ ≤ (1 / 2 : ℝ) ^ n) (hbp : ‖bp‖ ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ n) :
    ∃ a b : K, ‖a‖ ≤ (1 / 2 : ℝ) ^ (n + 1) ∧ ‖b‖ ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) ∧
      a ^ 4 + θ * a ^ 2 + θ ^ 6 * b ^ 2 + θ * a = ap ∧
      b ^ 4 + (θ ^ 2)⁻¹ * a ^ 2 + θ * b = bp := by
  have hθ0 : θ ≠ 0 := by intro h; rw [h, norm_zero] at hθ; norm_num at hθ
  let r : ℝ := (1 / 2 : ℝ) ^ (n + 1)
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 / 2 := by
    have : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    simpa [r] using this
  have hr2 : r ^ 2 ≤ r / 2 := by nlinarith
  have hr3 : r ^ 3 ≤ r / 4 := by nlinarith
  have hr4 : r ^ 4 ≤ r / 8 := by nlinarith
  let F : K × K → K × K := fun p =>
    (θ⁻¹ * ap + θ⁻¹ * p.1 ^ 4 + p.1 ^ 2 + θ⁻¹ * p.2 ^ 2,
     θ⁻¹ * (θ ^ 3 * bp) + (θ ^ 10)⁻¹ * p.2 ^ 4 + p.1 ^ 2)
  have hmaps : ∀ p : K × K, ‖p‖ ≤ r → ‖F p‖ ≤ r := by
    intro p hp
    have hp1 : ‖p.1‖ ≤ r := (le_max_left _ _).trans (by simpa [Prod.norm_def] using hp)
    have hp2 : ‖p.2‖ ≤ r := (le_max_right _ _).trans (by simpa [Prod.norm_def] using hp)
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have h1 : ‖θ⁻¹ * ap‖ ≤ r := by
        rw [norm_mul, norm_inv, hθ]
        calc 2⁻¹ * ‖ap‖ ≤ 2⁻¹ * (1 / 2 : ℝ) ^ n := by linarith
          _ = r := by dsimp [r]; ring
      have h2 : ‖θ⁻¹ * p.1 ^ 4‖ ≤ r := by
        rw [norm_mul, norm_inv, norm_pow, hθ]
        have h4 : ‖p.1‖ ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hp1 4
        linarith
      have h3 : ‖p.1 ^ 2‖ ≤ r := by
        rw [norm_pow]
        have : ‖p.1‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp1 2
        nlinarith
      have h4 : ‖θ⁻¹ * p.2 ^ 2‖ ≤ r := by
        rw [norm_mul, norm_inv, norm_pow, hθ]
        have : ‖p.2‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp2 2
        nlinarith
      refine (norm_add_le_max_K _ _).trans (max_le ?_ h4)
      refine (norm_add_le_max_K _ _).trans (max_le ?_ h3)
      exact (norm_add_le_max_K _ _).trans (max_le h1 h2)
    · have h1 : ‖θ⁻¹ * (θ ^ 3 * bp)‖ ≤ r := by
        rw [norm_mul, norm_inv, norm_mul, norm_pow, hθ]
        have h8 : 2⁻¹ * (2 ^ 3 * ‖bp‖) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
          norm_num; linarith
        have hr_eq : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n = r := by dsimp [r]; ring
        linarith
      have h2 : ‖(θ ^ 10)⁻¹ * p.2 ^ 4‖ ≤ r := by
        rw [norm_mul, norm_inv, norm_pow, norm_pow, hθ]
        have h4 : ‖p.2‖ ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hp2 4
        norm_num; linarith
      have h3 : ‖p.1 ^ 2‖ ≤ r := by
        rw [norm_pow]
        have : ‖p.1‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp1 2
        nlinarith
      exact (norm_add_le_max_K _ _).trans (max_le ((norm_add_le_max_K _ _).trans (max_le h1 h2)) h3)
  have hcontr : ∀ p q : K × K, ‖p‖ ≤ r → ‖q‖ ≤ r → ‖F p - F q‖ ≤ (1 / 2 : ℝ) * ‖p - q‖ := by
    intro p q hp hq
    have hp1 : ‖p.1‖ ≤ r := (le_max_left _ _).trans (by simpa [Prod.norm_def] using hp)
    have hp2 : ‖p.2‖ ≤ r := (le_max_right _ _).trans (by simpa [Prod.norm_def] using hp)
    have hq1 : ‖q.1‖ ≤ r := (le_max_left _ _).trans (by simpa [Prod.norm_def] using hq)
    have hq2 : ‖q.2‖ ≤ r := (le_max_right _ _).trans (by simpa [Prod.norm_def] using hq)
    have hd1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := le_max_left _ _
    have hd2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := le_max_right _ _
    have hd1r : ‖p.1 - q.1‖ ≤ r := (norm_sub_le_max_K _ _).trans (max_le hp1 hq1)
    have hd2r : ‖p.2 - q.2‖ ≤ r := (norm_sub_le_max_K _ _).trans (max_le hp2 hq2)
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have hsub1 : (F p - F q).1 = θ⁻¹ * (p.1 - q.1) ^ 4 + (p.1 - q.1) ^ 2 +
          θ⁻¹ * (p.2 - q.2) ^ 2 := by
        show (F p).1 - (F q).1 = _
        dsimp only [F]
        have hsq1 : (p.1 - q.1) ^ 2 = p.1 ^ 2 - q.1 ^ 2 := by
          rw [sub_eq_add_K, sub_eq_add_K, add_sq_K]
        have hsq2 : (p.2 - q.2) ^ 2 = p.2 ^ 2 - q.2 ^ 2 := by
          rw [sub_eq_add_K, sub_eq_add_K, add_sq_K]
        have hp4 : (p.1 - q.1) ^ 4 = p.1 ^ 4 - q.1 ^ 4 := by
          rw [sub_eq_add_K, sub_eq_add_K, add_pow4_K]
        rw [hsq1, hsq2, hp4]; ring
      rw [hsub1]
      have h1 : ‖θ⁻¹ * (p.1 - q.1) ^ 4‖ ≤ (1 / 2 : ℝ) * ‖p - q‖ := by
        rw [norm_mul, norm_inv, norm_pow, hθ]
        have h3 : ‖p.1 - q.1‖ ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hd1r 3
        have h4 : ‖p.1 - q.1‖ ^ 4 ≤ ‖p.1 - q.1‖ := by
          have : ‖p.1 - q.1‖ ^ 4 = ‖p.1 - q.1‖ ^ 3 * ‖p.1 - q.1‖ := by ring
          nlinarith [norm_nonneg (p.1 - q.1)]
        linarith
      have h2 : ‖(p.1 - q.1) ^ 2‖ ≤ (1 / 2 : ℝ) * ‖p - q‖ := by
        rw [norm_pow]; nlinarith [norm_nonneg (p.1 - q.1)]
      have h3 : ‖θ⁻¹ * (p.2 - q.2) ^ 2‖ ≤ (1 / 2 : ℝ) * ‖p - q‖ := by
        rw [norm_mul, norm_inv, norm_pow, hθ]; nlinarith [norm_nonneg (p.2 - q.2)]
      exact (norm_add_le_max_K _ _).trans (max_le ((norm_add_le_max_K _ _).trans (max_le h1 h2)) h3)
    · have hsub2 : (F p - F q).2 = (θ ^ 10)⁻¹ * (p.2 - q.2) ^ 4 + (p.1 - q.1) ^ 2 := by
        show (F p).2 - (F q).2 = _
        dsimp only [F]
        have hsq1 : (p.1 - q.1) ^ 2 = p.1 ^ 2 - q.1 ^ 2 := by
          rw [sub_eq_add_K, sub_eq_add_K, add_sq_K]
        have hp4 : (p.2 - q.2) ^ 4 = p.2 ^ 4 - q.2 ^ 4 := by
          rw [sub_eq_add_K, sub_eq_add_K, add_pow4_K]
        rw [hsq1, hp4]; ring
      rw [hsub2]
      have h1 : ‖(θ ^ 10)⁻¹ * (p.2 - q.2) ^ 4‖ ≤ (1 / 2 : ℝ) * ‖p - q‖ := by
        rw [norm_mul, norm_inv, norm_pow, norm_pow, hθ]
        have h3 : ‖p.2 - q.2‖ ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hd2r 3
        have h4 : ‖p.2 - q.2‖ ^ 4 ≤ ‖p.2 - q.2‖ := by
          have : ‖p.2 - q.2‖ ^ 4 = ‖p.2 - q.2‖ ^ 3 * ‖p.2 - q.2‖ := by ring
          nlinarith [norm_nonneg (p.2 - q.2)]
        norm_num; linarith [norm_nonneg (p - q)]
      have h2 : ‖(p.1 - q.1) ^ 2‖ ≤ (1 / 2 : ℝ) * ‖p - q‖ := by
        rw [norm_pow]; nlinarith [norm_nonneg (p.1 - q.1)]
      exact (norm_add_le_max_K _ _).trans (max_le h1 h2)
  obtain ⟨⟨a, bt⟩, hle, hfix⟩ := banach_closed_ball F r hr_pos.le hmaps hcontr
  have ha_le : ‖a‖ ≤ r := (le_max_left _ _).trans (by simpa [Prod.norm_def] using hle)
  have hbt_le : ‖bt‖ ≤ r := (le_max_right _ _).trans (by simpa [Prod.norm_def] using hle)
  let b : K := (θ ^ 3)⁻¹ * bt
  have hb_le : ‖b‖ ≤ (1 / 8 : ℝ) * r := by
    rw [norm_mul, norm_inv, norm_pow, hθ]; norm_num; linarith
  have hfix1 : θ⁻¹ * ap + θ⁻¹ * a ^ 4 + a ^ 2 + θ⁻¹ * bt ^ 2 = a := congrArg Prod.fst hfix
  have hfix2 : θ⁻¹ * (θ ^ 3 * bp) + (θ ^ 10)⁻¹ * bt ^ 4 + a ^ 2 = bt := congrArg Prod.snd hfix
  have hC1 : a ^ 4 + θ * a ^ 2 + θ ^ 6 * b ^ 2 + θ * a = ap := by
    have h := congrArg (fun t => θ * t) hfix1
    have hθ3 : θ ^ 3 ≠ 0 := pow_ne_zero 3 hθ0
    have hl : θ * (θ⁻¹ * ap + θ⁻¹ * a ^ 4 + a ^ 2 + θ⁻¹ * bt ^ 2) =
        ap + a ^ 4 + θ * a ^ 2 + θ ^ 6 * b ^ 2 := by
      dsimp only [b]; field_simp [hθ0, hθ3]; try ring
    rw [hl] at h
    have hs1 := add_self_K ap
    have hs2 := add_self_K (θ * a)
    linear_combination h - hs1 + hs2
  have hC2 : b ^ 4 + (θ ^ 2)⁻¹ * a ^ 2 + θ * b = bp := by
    have h := congrArg (fun t => (θ ^ 2)⁻¹ * t) hfix2
    have hθ2 : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ0
    have hθ3 : θ ^ 3 ≠ 0 := pow_ne_zero 3 hθ0
    have hθ10 : θ ^ 10 ≠ 0 := pow_ne_zero 10 hθ0
    have hl : (θ ^ 2)⁻¹ * (θ⁻¹ * (θ ^ 3 * bp) + (θ ^ 10)⁻¹ * bt ^ 4 + a ^ 2) =
        bp + b ^ 4 + (θ ^ 2)⁻¹ * a ^ 2 := by
      dsimp only [b]; field_simp [hθ0, hθ2, hθ3, hθ10]; try ring
    have hr' : (θ ^ 2)⁻¹ * bt = θ * b := by
      dsimp only [b]; field_simp [hθ0, hθ2, hθ3]
    rw [hl, hr'] at h
    have hs1 := add_self_K bp
    have hs2 := add_self_K (θ * b)
    linear_combination h - hs1 + hs2
  exact ⟨a, b, ha_le, hb_le, hC1, hC2⟩

private lemma part2_colSol_A_exists (θ : K) (hθ : ‖θ‖ = 2) :
    ∃ x : ℕ → Ix → K, colSol θ !![θ, θ ^ 6; (θ ^ 2)⁻¹, 0] x ∧ x ≠ 0 := by
  classical
  let P : ℕ → Type := fun n =>
    {p : K × K // ‖p.1‖ ≤ (1 / 2 : ℝ) ^ n ∧ ‖p.2‖ ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ n}
  obtain ⟨a₀, b₀, ha₀_le, hb₀_le, hb₀_ne, hC1_0, hC2_0⟩ := colSol_A_n0 θ hθ
  let seq : ∀ n, P n := Nat.rec
    ⟨(a₀, b₀), by simpa using ha₀_le, by simpa using hb₀_le⟩
    (fun n p =>
      let hs := colSol_A_step θ hθ n p.1.1 p.1.2 p.2.1 p.2.2
      ⟨(hs.choose, hs.choose_spec.choose),
       hs.choose_spec.choose_spec.1, hs.choose_spec.choose_spec.2.1⟩)
  let a : ℕ → K := fun n => (seq n).1.1
  let b : ℕ → K := fun n => (seq n).1.2
  have ha_le : ∀ n, ‖a n‖ ≤ (1 / 2 : ℝ) ^ n := fun n => (seq n).2.1
  have hb_le : ∀ n, ‖b n‖ ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ n := fun n => (seq n).2.2
  let x : ℕ → Ix → K := fun n i =>
    match i with
    | Sum.inl 0 => a n
    | Sum.inl 1 => b n
    | Sum.inr 0 => (a n) ^ 2
    | Sum.inr 1 => (b n) ^ 2
  have hC1 : ∀ n, (a n) ^ 4 + θ * (a n) ^ 2 + θ ^ 6 * (b n) ^ 2 + θ * a n =
      prev x n (Sum.inl 0) := by
    intro n
    cases n with
    | zero => exact hC1_0
    | succ n =>
      exact (colSol_A_step θ hθ n (seq n).1.1 (seq n).1.2 (seq n).2.1 (seq n).2.2).choose_spec.choose_spec.2.2.1
  have hC2 : ∀ n, (b n) ^ 4 + (θ ^ 2)⁻¹ * (a n) ^ 2 + θ * b n =
      prev x n (Sum.inl 1) := by
    intro n
    cases n with
    | zero => exact hC2_0
    | succ n =>
      exact (colSol_A_step θ hθ n (seq n).1.1 (seq n).1.2 (seq n).2.1 (seq n).2.2).choose_spec.choose_spec.2.2.2
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · intro i
    rcases i with i | i
    · fin_cases i
      · exact tendsto_zero_of_norm_le_half_pow a 1 (fun n => by simpa using ha_le n)
      · exact tendsto_zero_of_norm_le_half_pow b (1 / 8) hb_le
    · fin_cases i
      · exact tendsto_zero_of_norm_le_half_pow (fun n => (a n) ^ 2) 1 (fun n => by
          rw [norm_pow, one_mul]
          have h1 : ‖a n‖ ≤ (1 / 2 : ℝ) ^ n := ha_le n
          have h2 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith [norm_nonneg (a n)])
      · exact tendsto_zero_of_norm_le_half_pow (fun n => (b n) ^ 2) 1 (fun n => by
          rw [norm_pow, one_mul]
          have h1 : ‖b n‖ ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ n := hb_le n
          have h2 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith [norm_nonneg (b n)])
  · intro n
    funext i
    rcases i with i | i
    · fin_cases i
      · simp [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          Qzero, Qone, fr, x]
      · simp [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          Qzero, Qone, fr, x]
    · fin_cases i
      · simp [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          Qzero, Qone, fr, neg_eq_self_K, x]
        have hs := add_self_K ((a n) ^ 4)
        have hp := add_self_K (prev x n (Sum.inl 0))
        linear_combination hC1 n - hs + hp
      · simp [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          Qzero, Qone, fr, neg_eq_self_K, x]
        have hs := add_self_K ((b n) ^ 4)
        have hp := add_self_K (prev x n (Sum.inl 1))
        linear_combination hC2 n - hs + hp
  · intro hx0
    have h0' : x 0 (Sum.inl 1) = 0 := congrFun (congrFun hx0 0) (Sum.inl 1)
    exact hb₀_ne h0'

end Part2_ColSolA

section Part3_RowSolAT

variable {K : Type} [NormedField K] [CompleteSpace K] [CharP K 2] [IsUltrametricDist K]

private lemma rowSol_AT_n0 (θ : K) (hθ : ‖θ‖ = 2) :
    ∃ c₀ d₀ : K, ‖c₀‖ ≤ 1 / 2 ∧ ‖d₀‖ ≤ 1 / 16 ∧ d₀ ≠ 0 ∧
      θ ^ 2 * c₀ ^ 4 + θ * c₀ ^ 2 + θ ^ 6 * d₀ ^ 2 + c₀ = 0 ∧
      θ ^ 2 * d₀ ^ 4 + (θ ^ 2)⁻¹ * c₀ ^ 2 + d₀ = 0 := by
  have hθ0 : θ ≠ 0 := by intro h; rw [h, norm_zero] at hθ; norm_num at hθ
  let T : K → K := fun d => (θ ^ 4)⁻¹ + (θ ^ 2)⁻¹ * d ^ 3 + θ ^ 4 * d ^ 7 + θ ^ 14 * d ^ 15
  have hmaps : ∀ d, ‖d‖ ≤ (1 / 16 : ℝ) → ‖T d‖ ≤ (1 / 16 : ℝ) := by
    intro d hd
    have hd0 := norm_nonneg d
    have h1 : ‖(θ ^ 4)⁻¹‖ ≤ 1 / 16 := by rw [norm_inv, norm_pow, hθ]; norm_num
    have h2 : ‖(θ ^ 2)⁻¹ * d ^ 3‖ ≤ 1 / 16 := by
      rw [norm_mul, norm_inv, norm_pow, norm_pow, hθ]
      have : ‖d‖ ^ 3 ≤ (1 / 16 : ℝ) ^ 3 := pow_le_pow_left₀ hd0 hd 3
      norm_num at this ⊢; linarith
    have h3 : ‖θ ^ 4 * d ^ 7‖ ≤ 1 / 16 := by
      rw [norm_mul, norm_pow, norm_pow, hθ]
      have : ‖d‖ ^ 7 ≤ (1 / 16 : ℝ) ^ 7 := pow_le_pow_left₀ hd0 hd 7
      norm_num at this ⊢; linarith
    have h4 : ‖θ ^ 14 * d ^ 15‖ ≤ 1 / 16 := by
      rw [norm_mul, norm_pow, norm_pow, hθ]
      have : ‖d‖ ^ 15 ≤ (1 / 16 : ℝ) ^ 15 := pow_le_pow_left₀ hd0 hd 15
      norm_num at this ⊢; linarith
    refine (norm_add_le_max_K _ _).trans (max_le ?_ h4)
    refine (norm_add_le_max_K _ _).trans (max_le ?_ h3)
    exact (norm_add_le_max_K _ _).trans (max_le h1 h2)
  have hcontr : ∀ x y, ‖x‖ ≤ (1 / 16 : ℝ) → ‖y‖ ≤ (1 / 16 : ℝ) →
      ‖T x - T y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    have hdiff : T x - T y = (θ ^ 2)⁻¹ * (x ^ 3 - y ^ 3) +
        θ ^ 4 * (x ^ 7 - y ^ 7) + θ ^ 14 * (x ^ 15 - y ^ 15) := by
      simp only [T]; ring
    rw [hdiff]
    have h1 : ‖(θ ^ 2)⁻¹ * (x ^ 3 - y ^ 3)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      rw [norm_mul, norm_inv, norm_pow, hθ]
      have := norm_pow_sub_pow_le hx hy 2
      norm_num at this ⊢; nlinarith [norm_nonneg (x - y)]
    have h2 : ‖θ ^ 4 * (x ^ 7 - y ^ 7)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      rw [norm_mul, norm_pow, hθ]
      have := norm_pow_sub_pow_le hx hy 6
      norm_num at this ⊢; nlinarith [norm_nonneg (x - y)]
    have h3 : ‖θ ^ 14 * (x ^ 15 - y ^ 15)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      rw [norm_mul, norm_pow, hθ]
      have := norm_pow_sub_pow_le hx hy 14
      norm_num at this ⊢; nlinarith [norm_nonneg (x - y)]
    exact (norm_add_le_max_K _ _).trans (max_le ((norm_add_le_max_K _ _).trans (max_le h1 h2)) h3)
  obtain ⟨d₀, hd₀_le, hd₀_fix⟩ := banach_closed_ball T (1 / 16) (by norm_num) hmaps hcontr
  have hd₀_ne : d₀ ≠ 0 := by
    intro h0
    have hfix := hd₀_fix
    rw [h0] at hfix
    simp only [T, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 7 ≠ 0),
      zero_pow (by norm_num : 15 ≠ 0), mul_zero, add_zero] at hfix
    exact inv_ne_zero (pow_ne_zero 4 hθ0) hfix
  let c₀ : K := θ ^ 10 * d₀ ^ 8 + θ ^ 5 * d₀ ^ 4 + θ ^ 3 * d₀
  have hc₀_le : ‖c₀‖ ≤ 1 / 2 := by
    have hd0 := norm_nonneg d₀
    have h1 : ‖θ ^ 10 * d₀ ^ 8‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_pow, norm_pow, hθ]
      have : ‖d₀‖ ^ 8 ≤ (1 / 16 : ℝ) ^ 8 := pow_le_pow_left₀ hd0 hd₀_le 8
      norm_num at this ⊢; linarith
    have h2 : ‖θ ^ 5 * d₀ ^ 4‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_pow, norm_pow, hθ]
      have : ‖d₀‖ ^ 4 ≤ (1 / 16 : ℝ) ^ 4 := pow_le_pow_left₀ hd0 hd₀_le 4
      norm_num at this ⊢; linarith
    have h3 : ‖θ ^ 3 * d₀‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_pow, hθ]; norm_num; linarith
    exact (norm_add_le_max_K _ _).trans (max_le ((norm_add_le_max_K _ _).trans (max_le h1 h2)) h3)
  have hpoly : θ ^ 4 * d₀ ^ 2 = d₀ + θ ^ 2 * d₀ ^ 4 + θ ^ 8 * d₀ ^ 8 + θ ^ 18 * d₀ ^ 16 := by
    have h := congrArg (fun t => θ ^ 4 * d₀ * t) hd₀_fix
    dsimp only [T] at h
    have hθ2 : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ0
    have hθ4 : θ ^ 4 ≠ 0 := pow_ne_zero 4 hθ0
    have hlhs : θ ^ 4 * d₀ * ((θ ^ 4)⁻¹ + (θ ^ 2)⁻¹ * d₀ ^ 3 + θ ^ 4 * d₀ ^ 7 + θ ^ 14 * d₀ ^ 15) =
        d₀ + θ ^ 2 * d₀ ^ 4 + θ ^ 8 * d₀ ^ 8 + θ ^ 18 * d₀ ^ 16 := by
      field_simp [hθ0, hθ2, hθ4]; try ring
    rw [hlhs] at h
    linear_combination -h
  have hR2 : θ ^ 2 * d₀ ^ 4 + (θ ^ 2)⁻¹ * c₀ ^ 2 + d₀ = 0 := by
    have hc0sq : c₀ ^ 2 = θ ^ 20 * d₀ ^ 16 + θ ^ 10 * d₀ ^ 8 + θ ^ 6 * d₀ ^ 2 := by
      dsimp only [c₀]
      rw [add_sq_K, add_sq_K]; ring
    have hmul : (θ ^ 2)⁻¹ * c₀ ^ 2 = θ ^ 18 * d₀ ^ 16 + θ ^ 8 * d₀ ^ 8 + θ ^ 4 * d₀ ^ 2 := by
      rw [hc0sq]
      have hθ2 : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ0
      field_simp [hθ2]; try ring
    rw [hmul, hpoly]
    have hs1 := add_self_K d₀
    have hs2 := add_self_K (θ ^ 2 * d₀ ^ 4)
    have hs3 := add_self_K (θ ^ 8 * d₀ ^ 8)
    have hs4 := add_self_K (θ ^ 18 * d₀ ^ 16)
    linear_combination hs1 + hs2 + hs3 + hs4
  have hR1 : θ ^ 2 * c₀ ^ 4 + θ * c₀ ^ 2 + θ ^ 6 * d₀ ^ 2 + c₀ = 0 := by
    have hc0sq2 : c₀ ^ 2 = θ ^ 4 * d₀ ^ 4 + θ ^ 2 * d₀ := by
      have h := congrArg (fun t => θ ^ 2 * t) hR2
      have hθ2 : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ0
      have hl : θ ^ 2 * (θ ^ 2 * d₀ ^ 4 + (θ ^ 2)⁻¹ * c₀ ^ 2 + d₀) =
          θ ^ 4 * d₀ ^ 4 + c₀ ^ 2 + θ ^ 2 * d₀ := by
        field_simp [hθ2]; try ring
      rw [hl, mul_zero] at h
      have hs := add_self_K (θ ^ 4 * d₀ ^ 4 + θ ^ 2 * d₀)
      linear_combination h - hs
    have hc0p4 : c₀ ^ 4 = θ ^ 8 * d₀ ^ 8 + θ ^ 4 * d₀ ^ 2 := by
      calc c₀ ^ 4 = (c₀ ^ 2) ^ 2 := by ring
        _ = (θ ^ 4 * d₀ ^ 4 + θ ^ 2 * d₀) ^ 2 := by rw [hc0sq2]
        _ = (θ ^ 4 * d₀ ^ 4) ^ 2 + (θ ^ 2 * d₀) ^ 2 := add_sq_K _ _
        _ = θ ^ 8 * d₀ ^ 8 + θ ^ 4 * d₀ ^ 2 := by ring
    rw [hc0p4, hc0sq2]
    dsimp only [c₀]
    have hs1 := add_self_K (θ ^ 10 * d₀ ^ 8)
    have hs2 := add_self_K (θ ^ 6 * d₀ ^ 2)
    have hs3 := add_self_K (θ ^ 5 * d₀ ^ 4)
    have hs4 := add_self_K (θ ^ 3 * d₀)
    linear_combination hs1 + hs2 + hs3 + hs4
  exact ⟨c₀, d₀, hc₀_le, hd₀_le, hd₀_ne, hR1, hR2⟩

private lemma rowSol_AT_step (θ : K) (hθ : ‖θ‖ = 2) (n : ℕ) (cp dp : K)
    (hcp : ‖cp‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) (hdp : ‖dp‖ ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ n) :
    ∃ c d : K, ‖c‖ ≤ (1 / 2 : ℝ) ^ (n + 2) ∧ ‖d‖ ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) ∧
      θ ^ 2 * c ^ 4 + θ * c ^ 2 + θ ^ 6 * d ^ 2 + c = cp ^ 4 ∧
      θ ^ 2 * d ^ 4 + (θ ^ 2)⁻¹ * c ^ 2 + d = dp ^ 4 := by
  have hθ0 : θ ≠ 0 := by intro h; rw [h, norm_zero] at hθ; norm_num at hθ
  let r : ℝ := (1 / 2 : ℝ) ^ (n + 2)
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 / 4 := by
    have : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    norm_num at this
    exact this
  have hr2 : r ^ 2 ≤ r / 4 := by nlinarith
  have hr3 : r ^ 3 ≤ r / 16 := by nlinarith
  have hr4 : r ^ 4 ≤ r / 64 := by nlinarith
  let F : K × K → K × K := fun p =>
    (cp ^ 4 + θ ^ 2 * p.1 ^ 4 + θ * p.1 ^ 2 + p.2 ^ 2,
     θ ^ 3 * dp ^ 4 + (θ ^ 7)⁻¹ * p.2 ^ 4 + θ * p.1 ^ 2)
  have hmaps : ∀ p : K × K, ‖p‖ ≤ r → ‖F p‖ ≤ r := by
    intro p hp
    have hp1 : ‖p.1‖ ≤ r := (le_max_left _ _).trans (by simpa [Prod.norm_def] using hp)
    have hp2 : ‖p.2‖ ≤ r := (le_max_right _ _).trans (by simpa [Prod.norm_def] using hp)
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have h1 : ‖cp ^ 4‖ ≤ r := by
        rw [norm_pow]
        have hcp2 : ‖cp‖ ≤ 2 * r := by
          have : (1 / 2 : ℝ) ^ (n + 1) = 2 * r := by dsimp [r]; ring
          linarith
        have h4 : ‖cp‖ ^ 4 ≤ (2 * r) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hcp2 4
        have : (2 * r) ^ 4 = 16 * r ^ 4 := by ring
        linarith
      have h2 : ‖θ ^ 2 * p.1 ^ 4‖ ≤ r := by
        rw [norm_mul, norm_pow, norm_pow, hθ]
        have h4 : ‖p.1‖ ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hp1 4
        norm_num; linarith
      have h3 : ‖θ * p.1 ^ 2‖ ≤ r := by
        rw [norm_mul, norm_pow, hθ]
        have : ‖p.1‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp1 2
        nlinarith
      have h4 : ‖p.2 ^ 2‖ ≤ r := by
        rw [norm_pow]
        have : ‖p.2‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp2 2
        nlinarith
      refine (norm_add_le_max_K _ _).trans (max_le ?_ h4)
      refine (norm_add_le_max_K _ _).trans (max_le ?_ h3)
      exact (norm_add_le_max_K _ _).trans (max_le h1 h2)
    · have h1 : ‖θ ^ 3 * dp ^ 4‖ ≤ r := by
        rw [norm_mul, norm_pow, norm_pow, hθ]
        have hdp2 : ‖dp‖ ≤ r := by
          have : (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ n = (1 / 4 : ℝ) * r := by dsimp [r]; ring
          linarith
        have h4 : ‖dp‖ ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hdp2 4
        norm_num; linarith
      have h2 : ‖(θ ^ 7)⁻¹ * p.2 ^ 4‖ ≤ r := by
        rw [norm_mul, norm_inv, norm_pow, norm_pow, hθ]
        have h4 : ‖p.2‖ ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hp2 4
        norm_num; linarith
      have h3 : ‖θ * p.1 ^ 2‖ ≤ r := by
        rw [norm_mul, norm_pow, hθ]
        have : ‖p.1‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp1 2
        nlinarith
      exact (norm_add_le_max_K _ _).trans (max_le ((norm_add_le_max_K _ _).trans (max_le h1 h2)) h3)
  have hcontr : ∀ p q : K × K, ‖p‖ ≤ r → ‖q‖ ≤ r → ‖F p - F q‖ ≤ (1 / 2 : ℝ) * ‖p - q‖ := by
    intro p q hp hq
    have hp1 : ‖p.1‖ ≤ r := (le_max_left _ _).trans (by simpa [Prod.norm_def] using hp)
    have hp2 : ‖p.2‖ ≤ r := (le_max_right _ _).trans (by simpa [Prod.norm_def] using hp)
    have hq1 : ‖q.1‖ ≤ r := (le_max_left _ _).trans (by simpa [Prod.norm_def] using hq)
    have hq2 : ‖q.2‖ ≤ r := (le_max_right _ _).trans (by simpa [Prod.norm_def] using hq)
    have hd1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := le_max_left _ _
    have hd2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := le_max_right _ _
    have hd1r : ‖p.1 - q.1‖ ≤ r := (norm_sub_le_max_K _ _).trans (max_le hp1 hq1)
    have hd2r : ‖p.2 - q.2‖ ≤ r := (norm_sub_le_max_K _ _).trans (max_le hp2 hq2)
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have hsub1 : (F p - F q).1 = θ ^ 2 * (p.1 - q.1) ^ 4 + θ * (p.1 - q.1) ^ 2 +
          (p.2 - q.2) ^ 2 := by
        show (F p).1 - (F q).1 = _
        dsimp only [F]
        have hsq1 : (p.1 - q.1) ^ 2 = p.1 ^ 2 - q.1 ^ 2 := by
          rw [sub_eq_add_K, sub_eq_add_K, add_sq_K]
        have hsq2 : (p.2 - q.2) ^ 2 = p.2 ^ 2 - q.2 ^ 2 := by
          rw [sub_eq_add_K, sub_eq_add_K, add_sq_K]
        have hp4 : (p.1 - q.1) ^ 4 = p.1 ^ 4 - q.1 ^ 4 := by
          rw [sub_eq_add_K, sub_eq_add_K, add_pow4_K]
        rw [hsq1, hsq2, hp4]; ring
      rw [hsub1]
      have h1 : ‖θ ^ 2 * (p.1 - q.1) ^ 4‖ ≤ (1 / 2 : ℝ) * ‖p - q‖ := by
        rw [norm_mul, norm_pow, norm_pow, hθ]
        have h3 : ‖p.1 - q.1‖ ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hd1r 3
        have h4 : 4 * ‖p.1 - q.1‖ ^ 4 ≤ (1 / 2 : ℝ) * ‖p.1 - q.1‖ := by
          have : ‖p.1 - q.1‖ ^ 4 = ‖p.1 - q.1‖ ^ 3 * ‖p.1 - q.1‖ := by ring
          nlinarith [norm_nonneg (p.1 - q.1)]
        norm_num; linarith
      have h2 : ‖θ * (p.1 - q.1) ^ 2‖ ≤ (1 / 2 : ℝ) * ‖p - q‖ := by
        rw [norm_mul, norm_pow, hθ]; nlinarith [norm_nonneg (p.1 - q.1)]
      have h3 : ‖(p.2 - q.2) ^ 2‖ ≤ (1 / 2 : ℝ) * ‖p - q‖ := by
        rw [norm_pow]; nlinarith [norm_nonneg (p.2 - q.2)]
      exact (norm_add_le_max_K _ _).trans (max_le ((norm_add_le_max_K _ _).trans (max_le h1 h2)) h3)
    · have hsub2 : (F p - F q).2 = (θ ^ 7)⁻¹ * (p.2 - q.2) ^ 4 + θ * (p.1 - q.1) ^ 2 := by
        show (F p).2 - (F q).2 = _
        dsimp only [F]
        have hsq1 : (p.1 - q.1) ^ 2 = p.1 ^ 2 - q.1 ^ 2 := by
          rw [sub_eq_add_K, sub_eq_add_K, add_sq_K]
        have hp4 : (p.2 - q.2) ^ 4 = p.2 ^ 4 - q.2 ^ 4 := by
          rw [sub_eq_add_K, sub_eq_add_K, add_pow4_K]
        rw [hsq1, hp4]; ring
      rw [hsub2]
      have h1 : ‖(θ ^ 7)⁻¹ * (p.2 - q.2) ^ 4‖ ≤ (1 / 2 : ℝ) * ‖p - q‖ := by
        rw [norm_mul, norm_inv, norm_pow, norm_pow, hθ]
        have h3 : ‖p.2 - q.2‖ ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hd2r 3
        have h4 : ‖p.2 - q.2‖ ^ 4 ≤ ‖p.2 - q.2‖ := by
          have : ‖p.2 - q.2‖ ^ 4 = ‖p.2 - q.2‖ ^ 3 * ‖p.2 - q.2‖ := by ring
          nlinarith [norm_nonneg (p.2 - q.2)]
        norm_num; linarith [norm_nonneg (p - q)]
      have h2 : ‖θ * (p.1 - q.1) ^ 2‖ ≤ (1 / 2 : ℝ) * ‖p - q‖ := by
        rw [norm_mul, norm_pow, hθ]; nlinarith [norm_nonneg (p.1 - q.1)]
      exact (norm_add_le_max_K _ _).trans (max_le h1 h2)
  obtain ⟨⟨c, dt⟩, hle, hfix⟩ := banach_closed_ball F r hr_pos.le hmaps hcontr
  have hc_le : ‖c‖ ≤ r := (le_max_left _ _).trans (by simpa [Prod.norm_def] using hle)
  have hdt_le : ‖dt‖ ≤ r := (le_max_right _ _).trans (by simpa [Prod.norm_def] using hle)
  let d : K := (θ ^ 3)⁻¹ * dt
  have hd_le : ‖d‖ ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
    rw [norm_mul, norm_inv, norm_pow, hθ]
    have hr' : (1 / 8 : ℝ) * r = (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by dsimp [r]; ring
    norm_num; linarith
  have hfix1 : cp ^ 4 + θ ^ 2 * c ^ 4 + θ * c ^ 2 + dt ^ 2 = c := congrArg Prod.fst hfix
  have hfix2 : θ ^ 3 * dp ^ 4 + (θ ^ 7)⁻¹ * dt ^ 4 + θ * c ^ 2 = dt := congrArg Prod.snd hfix
  have hR1 : θ ^ 2 * c ^ 4 + θ * c ^ 2 + θ ^ 6 * d ^ 2 + c = cp ^ 4 := by
    have hθ3 : θ ^ 3 ≠ 0 := pow_ne_zero 3 hθ0
    have hdt2 : dt ^ 2 = θ ^ 6 * d ^ 2 := by
      dsimp only [d]; field_simp [hθ3]; try ring
    rw [hdt2] at hfix1
    have hs1 := add_self_K (cp ^ 4)
    have hs2 := add_self_K c
    linear_combination hfix1 - hs1 + hs2
  have hR2 : θ ^ 2 * d ^ 4 + (θ ^ 2)⁻¹ * c ^ 2 + d = dp ^ 4 := by
    have h := congrArg (fun t => (θ ^ 3)⁻¹ * t) hfix2
    have hθ2 : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ0
    have hθ3 : θ ^ 3 ≠ 0 := pow_ne_zero 3 hθ0
    have hθ7 : θ ^ 7 ≠ 0 := pow_ne_zero 7 hθ0
    have hl : (θ ^ 3)⁻¹ * (θ ^ 3 * dp ^ 4 + (θ ^ 7)⁻¹ * dt ^ 4 + θ * c ^ 2) =
        dp ^ 4 + θ ^ 2 * d ^ 4 + (θ ^ 2)⁻¹ * c ^ 2 := by
      dsimp only [d]; field_simp [hθ0, hθ2, hθ3, hθ7]; try ring
    rw [hl] at h
    have hs1 := add_self_K (dp ^ 4)
    have hs2 := add_self_K d
    linear_combination h - hs1 + hs2
  exact ⟨c, d, hc_le, hd_le, hR1, hR2⟩

private lemma part3_rowSol_AT_exists (θ : K) (hθ : ‖θ‖ = 2) :
    ∃ y : ℕ → Ix → K, rowSol θ !![θ, θ ^ 6; (θ ^ 2)⁻¹, 0].transpose y ∧ y ≠ 0 := by
  classical
  let P : ℕ → Type := fun n =>
    {p : K × K // ‖p.1‖ ≤ (1 / 2 : ℝ) ^ (n + 1) ∧ ‖p.2‖ ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ n}
  obtain ⟨c₀, d₀, hc₀_le, hd₀_le, hd₀_ne, hR1_0, hR2_0⟩ := rowSol_AT_n0 θ hθ
  let seq : ∀ n, P n := Nat.rec
    ⟨(c₀, d₀), by simpa using hc₀_le, by simpa using hd₀_le⟩
    (fun n p =>
      let hs := rowSol_AT_step θ hθ n p.1.1 p.1.2 p.2.1 p.2.2
      ⟨(hs.choose, hs.choose_spec.choose),
       hs.choose_spec.choose_spec.1, hs.choose_spec.choose_spec.2.1⟩)
  let c : ℕ → K := fun n => (seq n).1.1
  let d : ℕ → K := fun n => (seq n).1.2
  let pc : ℕ → K := fun n => match n with | 0 => 0 | k + 1 => c k
  let pd : ℕ → K := fun n => match n with | 0 => 0 | k + 1 => d k
  have hc_le : ∀ n, ‖c n‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n => (seq n).2.1
  have hd_le : ∀ n, ‖d n‖ ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ n := fun n => (seq n).2.2
  let y : ℕ → Ix → K := fun n i =>
    match i with
    | Sum.inl 0 => θ * (c n) ^ 2 + (pc n) ^ 2
    | Sum.inl 1 => θ * (d n) ^ 2 + (pd n) ^ 2
    | Sum.inr 0 => c n
    | Sum.inr 1 => d n
  have hpc_eq : ∀ n, prev y n (Sum.inr 0) = pc n := by
    intro n; cases n <;> rfl
  have hpd_eq : ∀ n, prev y n (Sum.inr 1) = pd n := by
    intro n; cases n <;> rfl
  have hR1 : ∀ n, θ ^ 2 * (c n) ^ 4 + θ * (c n) ^ 2 + θ ^ 6 * (d n) ^ 2 + c n = (pc n) ^ 4 := by
    intro n
    cases n with
    | zero =>
      dsimp only [c, d, pc, seq]
      simpa using hR1_0
    | succ n =>
      exact (rowSol_AT_step θ hθ n (seq n).1.1 (seq n).1.2 (seq n).2.1 (seq n).2.2).choose_spec.choose_spec.2.2.1
  have hR2 : ∀ n, θ ^ 2 * (d n) ^ 4 + (θ ^ 2)⁻¹ * (c n) ^ 2 + d n = (pd n) ^ 4 := by
    intro n
    cases n with
    | zero =>
      dsimp only [c, d, pd, seq]
      simpa using hR2_0
    | succ n =>
      exact (rowSol_AT_step θ hθ n (seq n).1.1 (seq n).1.2 (seq n).2.1 (seq n).2.2).choose_spec.choose_spec.2.2.2
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · intro i
    rcases i with i | i
    · fin_cases i
      · exact tendsto_zero_of_norm_le_half_pow (fun n => y n (Sum.inl 0)) 1 (fun n => by
          dsimp only [y]
          rw [one_mul]
          refine (norm_add_le_max_K _ _).trans (max_le ?_ ?_)
          · rw [norm_mul, norm_pow, hθ]
            have h1 := hc_le n
            have h2 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 :=
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ n + 1)).trans_eq
                (pow_one _)
            have hsq : ‖c n‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
            have hpow : 2 * ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 ≤ (1 / 2 : ℝ) ^ n := by
              have h3 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              nlinarith [show ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 by ring,
                pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
            linarith
          · cases n with
            | zero => simp [pc]
            | succ k =>
              dsimp only [pc]
              rw [norm_pow]
              have h1 := hc_le k
              have hsq : ‖c k‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h1 2
              have h3 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)])
      · exact tendsto_zero_of_norm_le_half_pow (fun n => y n (Sum.inl 1)) 1 (fun n => by
          dsimp only [y]
          rw [one_mul]
          refine (norm_add_le_max_K _ _).trans (max_le ?_ ?_)
          · rw [norm_mul, norm_pow, hθ]
            have h1 := hd_le n
            have h3 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            nlinarith [norm_nonneg (d n)]
          · cases n with
            | zero => simp [pd]
            | succ k =>
              dsimp only [pd]
              rw [norm_pow]
              have h1 := hd_le k
              have h3 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              have h4 : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
              nlinarith [norm_nonneg (d k)])
    · fin_cases i
      · exact tendsto_zero_of_norm_le_half_pow c (1 / 2) (fun n => by
          have := hc_le n; ring_nf at this ⊢; linarith)
      · exact tendsto_zero_of_norm_le_half_pow d (1 / 16) hd_le
  · intro n
    funext i
    rcases i with i | i
    · fin_cases i
      · simp [vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          Qzero, Qone, fr, neg_eq_self_K, hpc_eq, y]
        ring
      · simp [vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          Qzero, Qone, fr, neg_eq_self_K, hpd_eq, y]
        ring
    · fin_cases i
      · simp [vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          Qzero, Qone, fr, neg_eq_self_K, y]
        rw [add_sq_K]
        have hs1 := add_self_K ((pc n) ^ 4)
        have hs2 := add_self_K (c n)
        linear_combination hR1 n + hs1 - hs2
      · simp [vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          Qzero, Qone, fr, neg_eq_self_K, y]
        rw [add_sq_K]
        have hs1 := add_self_K ((pd n) ^ 4)
        have hs2 := add_self_K (d n)
        linear_combination hR2 n + hs1 - hs2
  · intro hy0
    have h0' : y 0 (Sum.inr 1) = 0 := congrFun (congrFun hy0 0) (Sum.inr 1)
    exact hd₀_ne h0'

end Part3_RowSolAT

end OMA.P_mo_230346

theorem OMA.solution : type_of% @OMA.S_mo_230346.main := by
  intro K _ _ _ _ _ _ hcomp
  have hθ : ‖algebraMap OMA.S_mo_230346.Base K (HahnSeries.single (-1 : ℤ) (1 : ZMod 2))‖ = 2 :=
    OMA.P_mo_230346.norm_theta hcomp
  exact ⟨OMA.P_mo_230346.part1_rowSol_A_zero _ hθ,
    OMA.P_mo_230346.part2_colSol_A_exists _ hθ,
    OMA.P_mo_230346.part3_rowSol_AT_exists _ hθ,
    OMA.P_mo_230346.part4_colSol_AT_zero _ hθ⟩
