import OMAStatements.S_mo_180445
import Mathlib

open MeasureTheory Filter

namespace OMA.D180445

noncomputable def M (n : ℕ) : ℕ := 2 ^ (Nat.sqrt (Nat.log 2 n))

theorem M_le (n : ℕ) (hn : 0 < n) : M n ≤ n := by
  unfold M
  calc 2 ^ Nat.sqrt (Nat.log 2 n) ≤ 2 ^ Nat.log 2 n :=
        Nat.pow_le_pow_right (by norm_num) (Nat.sqrt_le_self _)
    _ ≤ n := Nat.pow_log_le_self 2 hn.ne'

theorem M_pos (n : ℕ) : 0 < M n := by unfold M; positivity

noncomputable def x (n : ℕ) (k : Fin n) : ℂ :=
  if (k : ℕ) < M n then (((Real.sqrt (M n))⁻¹ : ℝ) : ℂ) else 0

theorem sum_fin_ite {n m : ℕ} (h : m ≤ n) (f : ℕ → ℝ) :
    ∑ k : Fin n, (if (k : ℕ) < m then f k else 0) = ∑ k ∈ Finset.range m, f k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < m then f k else 0) n, ← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem hx : ∀ n, 0 < n → ∑ k : Fin n, ‖x n k‖ ^ 2 = 1 := by
  intro n hn
  have hMpos : (0:ℝ) < M n := by exact_mod_cast M_pos n
  have h1 : ∀ k : Fin n, ‖x n k‖ ^ 2 = if (k : ℕ) < M n then ((M n : ℝ))⁻¹ else 0 := by
    intro k
    unfold x
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hMpos.le]
    · simp
  simp_rw [h1]
  rw [sum_fin_ite (M_le n hn) (fun _ => ((M n : ℝ))⁻¹)]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

theorem chirp_lower (n : ℕ) (hn : 0 < n) (u : ℝ) (hu0 : 0 ≤ u)
    (hu : u ≤ 1 / (10 * (M n : ℝ) ^ 2)) :
    0.8 * Real.sqrt (M n) ≤ ‖OMA.S_mo_180445.chirp (x n) u‖ := by
  have hMpos : (0:ℝ) < M n := by exact_mod_cast M_pos n
  refine le_trans ?_ (Complex.re_le_norm _)
  unfold OMA.S_mo_180445.chirp
  rw [Complex.re_sum]
  have h1 : ∀ k : Fin n, (x n k * Complex.exp
      (((2 * Real.pi * u * ((k : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I)).re
      = if (k : ℕ) < M n then
          (Real.sqrt (M n))⁻¹ * Real.cos (2 * Real.pi * u * ((k : ℕ) : ℝ) ^ 2) else 0 := by
    intro k
    unfold x
    split_ifs
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    · simp
  simp_rw [h1]
  rw [sum_fin_ite (M_le n hn)
    (fun k => (Real.sqrt (M n))⁻¹ * Real.cos (2 * Real.pi * u * (k : ℝ) ^ 2))]
  have h2 : ∀ k ∈ Finset.range (M n), (Real.sqrt (M n))⁻¹ * 0.8 ≤
      (Real.sqrt (M n))⁻¹ * Real.cos (2 * Real.pi * u * (k : ℝ) ^ 2) := by
    intro k hk
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hk' : (k : ℝ) < M n := by exact_mod_cast Finset.mem_range.mp hk
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have hk2 : (k:ℝ)^2 ≤ (M n : ℝ)^2 := by nlinarith
    have hu2 : u * (k:ℝ)^2 ≤ 1/10 := by
      calc u * (k:ℝ)^2 ≤ (1 / (10 * (M n : ℝ) ^ 2)) * (M n : ℝ)^2 :=
            mul_le_mul hu hk2 (by positivity) (by positivity)
        _ = 1/10 := by field_simp
    have hpi := Real.pi_pos
    have hpi4 := Real.pi_lt_d2
    have hθ0 : 0 ≤ 2 * Real.pi * u * (k : ℝ) ^ 2 := by positivity
    have hθ : 2 * Real.pi * u * (k : ℝ) ^ 2 ≤ 0.63 := by nlinarith
    have hθ2 : (2 * Real.pi * u * (k : ℝ) ^ 2) ^ 2 ≤ 0.4 := by nlinarith
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * u * (k : ℝ) ^ 2)
    linarith
  have hs : Real.sqrt (M n) ^ 2 = M n := Real.sq_sqrt hMpos.le
  have hs0 : 0 < Real.sqrt (M n) := Real.sqrt_pos.mpr hMpos
  calc 0.8 * Real.sqrt (M n) = ∑ k ∈ Finset.range (M n), (Real.sqrt (M n))⁻¹ * 0.8 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        generalize hS : Real.sqrt (M n : ℝ) = S at hs hs0
        rw [← hs]
        field_simp
    _ ≤ _ := Finset.sum_le_sum h2

theorem evA (α : ℝ) (hα : 0 < α) :
    ∀ᶠ t : ℕ in atTop, (4 * (t:ℝ)^2) ^ α ≤ 0.8 * 2 ^ t := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop (2 * α) (Real.log_pos one_lt_two)).bound
    (c := 0.8 / 4 ^ α) (by positivity)
  have h2 := tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [h2] with t ht
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at ht
  have e1 : (4 * (t:ℝ)^2) ^ α = 4 ^ α * (t:ℝ) ^ (2 * α) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have e2 : Real.exp (Real.log 2 * t) = 2 ^ t := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos]
  rw [e1]
  rw [e2] at ht
  calc 4 ^ α * (t:ℝ) ^ (2 * α) ≤ 4 ^ α * (0.8 / 4 ^ α * 2 ^ t) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
    _ = 0.8 * 2 ^ t := by field_simp

theorem evB (β : ℝ) (hβ : 0 < β) :
    ∀ᶠ t : ℕ in atTop, 10 * (16:ℝ) ^ t < (((2 ^ (4 * t ^ 2) : ℕ) : ℝ)) ^ β := by
  filter_upwards [eventually_ge_atTop (⌈2 / β⌉₊ + 2)] with t ht
  have ht2 : (2:ℝ) ≤ t := by
    have : (2:ℕ) ≤ t := by omega
    exact_mod_cast this
  have htb : 2 ≤ (t:ℝ) * β := by
    have h1 : 2 / β ≤ (⌈2 / β⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 / β⌉₊ : ℝ) ≤ t := by
      have : ⌈2 / β⌉₊ ≤ t := by omega
      exact_mod_cast this
    have := (div_le_iff₀ hβ).mp (h1.trans h2)
    linarith
  have e1 : (((2 ^ (4 * t ^ 2) : ℕ) : ℝ)) ^ β = (2:ℝ) ^ (((4 * t ^ 2 : ℕ) : ℝ) * β) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    push_cast
    ring_nf
  rw [e1]
  have e2 : 10 * (16:ℝ) ^ t < (2:ℝ) ^ (((4 * t + 4 : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast, pow_add, pow_mul]
    norm_num
    have : (1:ℝ) ≤ 16 ^ t := one_le_pow₀ (by norm_num)
    linarith
  refine e2.trans ?_
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  push_cast
  nlinarith

end OMA.D180445

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180445.main) := by
  intro h
  obtain ⟨α, β, hα, hβ, N, hN⟩ := h OMA.D180445.x OMA.D180445.hx
  obtain ⟨t, hA, hB, ht⟩ := ((OMA.D180445.evA α hα).and ((OMA.D180445.evB β hβ).and
    (eventually_ge_atTop (N + 1)))).exists
  set n : ℕ := 2 ^ (4 * t ^ 2) with hn_def
  have hnN : N ≤ n := by
    have : 4 * t ^ 2 < 2 ^ (4 * t ^ 2) := Nat.lt_two_pow_self
    nlinarith
  have hn0 : 0 < n := by positivity
  have hMn : OMA.D180445.M n = 2 ^ (2 * t) := by
    unfold OMA.D180445.M
    rw [hn_def, Nat.log_pow (by norm_num)]
    congr 1
    rw [show 4 * t ^ 2 = (2 * t) ^ 2 by ring, Nat.sqrt_eq']
  have hsq : Real.sqrt (OMA.D180445.M n) = 2 ^ t := by
    rw [hMn]
    push_cast
    rw [pow_mul, show ((2:ℝ) ^ 2) ^ t = ((2:ℝ) ^ t) ^ 2 by rw [← pow_mul, ← pow_mul, mul_comm]]
    exact Real.sqrt_sq (by positivity)
  have hlog : Real.log n ≤ 4 * (t:ℝ) ^ 2 := by
    rw [hn_def]
    push_cast
    rw [Real.log_pow]
    have := Real.log_two_lt_d9
    have h0 : (0:ℝ) ≤ 4 * (t:ℝ) ^ 2 := by positivity
    push_cast
    nlinarith
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn0)
  set δ : ℝ := 1 / (10 * (OMA.D180445.M n : ℝ) ^ 2) with hδ
  have hδ0 : 0 < δ := by
    have : (0:ℝ) < OMA.D180445.M n := by exact_mod_cast OMA.D180445.M_pos n
    positivity
  have hδ1 : δ ≤ 1 := by
    have : (1:ℝ) ≤ OMA.D180445.M n := by exact_mod_cast OMA.D180445.M_pos n
    rw [hδ, div_le_one (by positivity)]
    nlinarith
  have hsub : Set.Icc 0 δ ⊆ {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧
      (Real.log (n : ℝ)) ^ α ≤ ‖OMA.S_mo_180445.chirp (OMA.D180445.x n) u‖} := by
    intro u hu
    refine ⟨⟨hu.1, hu.2.trans hδ1⟩, ?_⟩
    have hc := OMA.D180445.chirp_lower n hn0 u hu.1 hu.2
    rw [hsq] at hc
    calc (Real.log (n : ℝ)) ^ α ≤ (4 * (t:ℝ)^2) ^ α :=
          Real.rpow_le_rpow hlog0 hlog hα.le
      _ ≤ 0.8 * 2 ^ t := hA
      _ ≤ _ := hc
  have hvol := (measure_mono hsub).trans (hN n hnN)
  rw [Real.volume_Icc, sub_zero] at hvol
  have hlt : ((n : ℝ) ^ β)⁻¹ < δ := by
    have hM : (OMA.D180445.M n : ℝ) ^ 2 = 16 ^ t := by
      rw [hMn]; push_cast; rw [← pow_mul, show 2 * t * 2 = 4 * t by ring, pow_mul]; norm_num
    rw [hδ, hM, one_div]
    have hpos : (0:ℝ) < 10 * 16 ^ t := by positivity
    exact (inv_lt_inv₀ (lt_trans hpos hB) hpos).mpr hB
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol
  linarith
