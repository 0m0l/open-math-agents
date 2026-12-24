import OMAStatements.S_mo_416308
import Mathlib

open OMA.S_mo_416308

private lemma int_cos_nat_mul_pi (n : ℕ) (hn : n ≠ 0) :
    ∫ t in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * t) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.sin ((n : ℝ) * s) / (n : ℝ))
      (Real.cos ((n : ℝ) * t)) t := fun t => by
    have h := (((hasDerivAt_id' t).const_mul (n : ℝ)).sin).div_const (n : ℝ)
    have hval : Real.cos ((n : ℝ) * t) * ((n : ℝ) * 1) / (n : ℝ) = Real.cos ((n : ℝ) * t) := by
      field_simp [hn']
    rwa [hval] at h
  have hcont : Continuous (fun t : ℝ => Real.cos ((n : ℝ) * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hcont.intervalIntegrable 0 Real.pi)]
  simp [Real.sin_nat_mul_pi]

theorem OMA.solution : type_of% @OMA.S_mo_416308.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Weighted symmetric elliptic eigenvalue problem
    intro m L ρ φ ψ lam₁ lam₂ hL hpsd hρ hne hφ hψ
    have hpos : 0 < wInner m ρ φ φ := by
      unfold wInner
      have hex : ∃ i : Fin m, φ i ≠ 0 := by
        by_contra h; push Not at h; apply hne; ext i; exact h i
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.sum_pos' (fun i _ => by nlinarith [hρ i, sq_nonneg (φ i)])
        ⟨i₀, Finset.mem_univ i₀, by nlinarith [hρ i₀, sq_pos_of_ne_zero hi₀]⟩
    have hray_num : dotProduct φ (L.mulVec φ) = lam₁ * wInner m ρ φ φ := by
      rw [hφ]; unfold dotProduct wInner
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hnn : 0 ≤ lam₁ := by
      have := hpsd φ; rw [hray_num] at this; nlinarith
    have hray : lam₁ = wRayleigh m L ρ φ := by
      unfold wRayleigh; rw [hray_num, mul_div_cancel_right₀ _ hpos.ne']
    have hzero : lam₁ = 0 ↔ dotProduct φ (L.mulVec φ) = 0 := by
      rw [hray_num]; exact ⟨fun h => by rw [h, zero_mul], fun h => (mul_eq_zero.mp h).resolve_right hpos.ne'⟩
    have horth : lam₁ ≠ lam₂ → wInner m ρ φ ψ = 0 := fun hlam => by
      have hsym : dotProduct φ (L.mulVec ψ) = dotProduct ψ (L.mulVec φ) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hL]
        unfold dotProduct
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hlhs : dotProduct φ (L.mulVec ψ) = lam₂ * wInner m ρ φ ψ := by
        rw [hψ]; unfold dotProduct wInner; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hrhs : dotProduct ψ (L.mulVec φ) = lam₁ * wInner m ρ φ ψ := by
        rw [hφ]; unfold dotProduct wInner; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      have : (lam₁ - lam₂) * wInner m ρ φ ψ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hlam)
    exact ⟨hpos, hnn, hray, hzero, horth⟩
  · -- (2) Pointwise weight monotonicity of Rayleigh quotient
    intro m L ρ₁ ρ₂ u hpsd hρ₁ hle hu
    unfold wRayleigh
    have hex : ∃ i : Fin m, u i ≠ 0 := by
      by_contra h; push Not at h; apply hu; ext i; exact h i
    obtain ⟨i₀, hi₀⟩ := hex
    have hp1 : 0 < wInner m ρ₁ u u := by
      unfold wInner
      exact Finset.sum_pos' (fun i _ => by nlinarith [hρ₁ i, sq_nonneg (u i)])
        ⟨i₀, Finset.mem_univ i₀, by nlinarith [hρ₁ i₀, sq_pos_of_ne_zero hi₀]⟩
    have h12 : wInner m ρ₁ u u ≤ wInner m ρ₂ u u := by
      unfold wInner
      exact Finset.sum_le_sum fun i _ => by nlinarith [hle i, sq_nonneg (u i)]
    exact div_le_div_of_nonneg_left (hpsd u) hp1 h12
  · -- (3) 1D weighted Sturm-Liouville Dirichlet model & Weyl ratio
    intro c j k x hc hk
    have hk0 : dirEig k 0 = 0 := by simp [dirEig]
    have hkpi : dirEig k Real.pi = 0 := by simp [dirEig, Real.sin_nat_mul_pi]
    have hd1 : ∀ s : ℝ, HasDerivAt (dirEig k) ((k : ℝ) * Real.cos ((k : ℝ) * s)) s := fun s => by
      unfold dirEig
      have h := ((hasDerivAt_id' s).const_mul (k : ℝ)).sin
      have hval : Real.cos ((k : ℝ) * s) * ((k : ℝ) * 1) = (k : ℝ) * Real.cos ((k : ℝ) * s) := by ring
      rwa [hval] at h
    have hd1_eq : deriv (dirEig k) = fun s => (k : ℝ) * Real.cos ((k : ℝ) * s) :=
      funext fun s => (hd1 s).deriv
    have hd2 : HasDerivAt (deriv (dirEig k)) (-((k : ℝ) ^ 2) * Real.sin ((k : ℝ) * x)) x := by
      rw [hd1_eq]
      have h := (((hasDerivAt_id' x).const_mul (k : ℝ)).cos).const_mul (k : ℝ)
      have hval : (k : ℝ) * (-Real.sin ((k : ℝ) * x) * ((k : ℝ) * 1)) =
          -((k : ℝ) ^ 2) * Real.sin ((k : ℝ) * x) := by ring
      rwa [hval] at h
    have hpde : -(deriv (deriv (dirEig k)) x) = ((k : ℝ) ^ 2 / c) * (c * dirEig k x) := by
      rw [hd2.deriv]; unfold dirEig; field_simp [hc.ne']
    have hweyl : ((k : ℝ) ^ 2 / c) / (k : ℝ) ^ 2 = 1 / c := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      field_simp [hc.ne', hkpos.ne']
    have horth : j ≠ k → (∫ t in (0 : ℝ)..Real.pi, c * dirEig j t * dirEig k t) = 0 := fun hjk => by
      have hprod : (fun t : ℝ => c * dirEig j t * dirEig k t) =
          fun t : ℝ => (c / 2) * (Real.cos (((j : ℝ) - (k : ℝ)) * t) - Real.cos (((j : ℝ) + (k : ℝ)) * t)) := by
        ext t; unfold dirEig
        rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
      rw [hprod, intervalIntegral.integral_const_mul]
      have hcont1 : Continuous (fun t : ℝ => Real.cos (((j : ℝ) - (k : ℝ)) * t)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      have hcont2 : Continuous (fun t : ℝ => Real.cos (((j : ℝ) + (k : ℝ)) * t)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 Real.pi) (hcont2.intervalIntegrable 0 Real.pi)]
      have hsum_ne : j + k ≠ 0 := by omega
      have h2 : (∫ t in (0 : ℝ)..Real.pi, Real.cos (((j : ℝ) + (k : ℝ)) * t)) = 0 := by
        have hcast : ((j + k : ℕ) : ℝ) = (j : ℝ) + (k : ℝ) := by push_cast; ring
        rw [← hcast]; exact int_cos_nat_mul_pi (j + k) hsum_ne
      have h1 : (∫ t in (0 : ℝ)..Real.pi, Real.cos (((j : ℝ) - (k : ℝ)) * t)) = 0 := by
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have hfn : (fun t : ℝ => Real.cos (((j : ℝ) - (k : ℝ)) * t)) =
              fun t : ℝ => Real.cos (((k - j : ℕ) : ℝ) * t) := funext fun t => by
            rw [Nat.cast_sub hlt.le, show ((j : ℝ) - (k : ℝ)) * t = -(((k : ℝ) - (j : ℝ)) * t) by ring,
              Real.cos_neg]
          rw [hfn]; exact int_cos_nat_mul_pi (k - j) (by omega)
        · have hfn : (fun t : ℝ => Real.cos (((j : ℝ) - (k : ℝ)) * t)) =
              fun t : ℝ => Real.cos (((j - k : ℕ) : ℝ) * t) := funext fun t => by
            rw [Nat.cast_sub hgt.le]
          rw [hfn]; exact int_cos_nat_mul_pi (j - k) (by omega)
      rw [h1, h2, sub_self, mul_zero]
    have hnorm : (∫ t in (0 : ℝ)..Real.pi, c * (dirEig k t) ^ 2) = c * Real.pi / 2 := by
      have hfn : (fun t : ℝ => c * (dirEig k t) ^ 2) =
          fun t : ℝ => (c / 2) * (1 - Real.cos (((2 * k : ℕ) : ℝ) * t)) := funext fun t => by
        unfold dirEig
        have h := Real.cos_two_mul ((k : ℝ) * t)
        have hcs := Real.cos_sq_add_sin_sq ((k : ℝ) * t)
        push_cast
        rw [show 2 * (k : ℝ) * t = 2 * ((k : ℝ) * t) by ring, h]
        nlinarith
      rw [hfn, intervalIntegral.integral_const_mul]
      have hcont : Continuous (fun t : ℝ => Real.cos (((2 * k : ℕ) : ℝ) * t)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 Real.pi)
        (hcont.intervalIntegrable 0 Real.pi)]
      rw [int_cos_nat_mul_pi (2 * k) (by omega), intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hsup : |Real.sqrt (2 / (c * Real.pi)) * dirEig k x| ≤ Real.sqrt (2 / (c * Real.pi)) := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsin : |dirEig k x| ≤ 1 := Real.abs_sin_le_one _
      nlinarith [Real.sqrt_nonneg (2 / (c * Real.pi))]
    exact ⟨hk0, hkpi, hpde, hweyl, horth, hnorm, hsup⟩
