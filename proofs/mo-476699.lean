import OMAStatements.S_mo_476699
import Mathlib

namespace OMA.Aux476699

open Filter Asymptotics

theorem abel (a : ℕ → ℂ) (c : ℕ → ℝ) (hc : ∀ n, 1 ≤ n → c n ≠ 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, a n =
      (∑ n ∈ Finset.Icc 1 N, a n / ((c n : ℝ) : ℂ)) * ((c N : ℝ) : ℂ)
        - ∑ k ∈ Finset.range N, (∑ n ∈ Finset.Icc 1 k, a n / ((c n : ℝ) : ℂ)) *
            (((c (k + 1) : ℝ) : ℂ) - ((c k : ℝ) : ℂ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ,
      Finset.sum_Icc_succ_top (by omega), ih]
    have h := hc (N + 1) (by omega)
    have h' : ((c (N + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
    field_simp
    ring

theorem diff_bound (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ ((k + 1 : ℕ) : ℝ) ^ ρ - (k : ℝ) ^ ρ ∧
      ((k + 1 : ℕ) : ℝ) ^ ρ - (k : ℝ) ^ ρ ≤ (k : ℝ) ^ (ρ - 1) := by
  have hx : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  push_cast
  constructor
  · have := Real.rpow_le_rpow hx.le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1) hρ0.le
    linarith
  · have h1 : ((k : ℝ) + 1) = (k : ℝ) * (1 + 1 / (k : ℝ)) := by field_simp
    have h0 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    have h2 : (1 + 1 / (k : ℝ)) ^ ρ ≤ 1 + ρ * (1 / (k : ℝ)) :=
      rpow_one_add_le_one_add_mul_self (by linarith) hρ0.le hρ1.le
    have h3 : (0 : ℝ) ≤ (k : ℝ) ^ ρ := Real.rpow_nonneg hx.le _
    have h4 : (k : ℝ) ^ (ρ - 1) = (k : ℝ) ^ ρ / (k : ℝ) := Real.rpow_sub_one hx.ne' ρ
    have h5 : (0 : ℝ) ≤ (k : ℝ) ^ ρ / (k : ℝ) := by positivity
    rw [h1, Real.mul_rpow hx.le (by positivity), h4]
    have h6 : (k : ℝ) ^ ρ * (1 + 1 / (k : ℝ)) ^ ρ ≤ (k : ℝ) ^ ρ * (1 + ρ * (1 / (k : ℝ))) :=
      mul_le_mul_of_nonneg_left h2 h3
    have h7 : (k : ℝ) ^ ρ * (1 + ρ * (1 / (k : ℝ))) = (k : ℝ) ^ ρ + ρ * ((k : ℝ) ^ ρ / (k : ℝ)) := by
      field_simp
    have h8 : ρ * ((k : ℝ) ^ ρ / (k : ℝ)) ≤ (k : ℝ) ^ ρ / (k : ℝ) := by nlinarith
    linarith

end OMA.Aux476699

open Filter Asymptotics in
theorem OMA.solution : type_of% @OMA.S_mo_476699.main := by
  intro a ρ hρ0 hρ1 hB
  have hcne : ∀ n : ℕ, 1 ≤ n → (fun n : ℕ => (n : ℝ) ^ ρ) n ≠ 0 := by
    intro n hn
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact (Real.rpow_pos_of_pos this ρ).ne'
  have key := OMA.Aux476699.abel a (fun n : ℕ => (n : ℝ) ^ ρ) hcne
  have key2 : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n) = fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, a n / (((n : ℝ) ^ ρ : ℝ) : ℂ)) * (((N : ℝ) ^ ρ : ℝ) : ℂ)
        - ∑ k ∈ Finset.range N, (∑ n ∈ Finset.Icc 1 k, a n / (((n : ℝ) ^ ρ : ℝ) : ℂ)) *
            (((((k + 1 : ℕ) : ℝ) ^ ρ : ℝ) : ℂ) - (((k : ℝ) ^ ρ : ℝ) : ℂ)) := funext key
  rw [key2]
  apply IsLittleO.sub
  · have hO : (fun N : ℕ => (((N : ℝ) ^ ρ : ℝ) : ℂ)) =O[atTop] (fun N : ℕ => (N : ℝ) ^ ρ) :=
      isBigO_of_le _ (fun N => by rw [Complex.norm_real])
    have h1 := hB.mul_isBigO hO
    refine h1.congr_right (fun N => ?_)
    show (N : ℝ) ^ (1 - ρ) * (N : ℝ) ^ ρ = (N : ℝ)
    rw [← Real.rpow_add' (Nat.cast_nonneg N) (by norm_num)]
    simp
  · have hO : (fun k : ℕ => (((((k + 1 : ℕ) : ℝ) ^ ρ : ℝ) : ℂ) - (((k : ℝ) ^ ρ : ℝ) : ℂ)))
        =O[atTop] (fun k : ℕ => (k : ℝ) ^ (ρ - 1)) := by
      refine IsBigO.of_bound 1 (eventually_atTop.2 ⟨1, fun k hk => ?_⟩)
      obtain ⟨h1, h2⟩ := OMA.Aux476699.diff_bound ρ hρ0 hρ1 k hk
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1, one_mul,
        Real.norm_eq_abs]
      exact h2.trans (le_abs_self _)
    have h1 := hB.mul_isBigO hO
    have h2 : (fun k : ℕ => (∑ n ∈ Finset.Icc 1 k, a n / (((n : ℝ) ^ ρ : ℝ) : ℂ)) *
            (((((k + 1 : ℕ) : ℝ) ^ ρ : ℝ) : ℂ) - (((k : ℝ) ^ ρ : ℝ) : ℂ)))
        =o[atTop] (fun _ : ℕ => (1 : ℝ)) := by
      refine h1.congr' (Eventually.of_forall fun _ => rfl) (eventually_atTop.2 ⟨1, fun k hk => ?_⟩)
      have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      show (k : ℝ) ^ (1 - ρ) * (k : ℝ) ^ (ρ - 1) = 1
      rw [← Real.rpow_add hk']
      simp
    have h3 := h2.sum_range (fun _ => zero_le_one) (by
      simpa using tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using h3
