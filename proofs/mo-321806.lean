import OMAStatements.S_mo_321806
import Mathlib

open Filter Topology
open OMA.S_mo_321806

theorem OMA.solution : type_of% @OMA.S_mo_321806.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. First and second finite differences
    intro p μ lam ν n₀ n a ha hn
    have h1 : a n = iwasawaFn p μ lam ν n := ha n hn
    have h2 : a (n + 1) = iwasawaFn p μ lam ν (n + 1) := ha (n + 1) (by omega)
    have h3 : a (n + 2) = iwasawaFn p μ lam ν (n + 2) := ha (n + 2) (by omega)
    constructor
    · unfold OMA.S_mo_321806.fwdDiff; rw [h1, h2]; unfold iwasawaFn; rw [pow_succ]; push_cast; ring
    · unfold OMA.S_mo_321806.fwdDiff; rw [h1, h2, h3]; unfold iwasawaFn; rw [pow_succ, pow_succ]; push_cast; ring
  · -- 2. Finite-step recovery from 3 consecutive layers
    intro p μ lam ν n₀ n a hp ha hn
    have h1 : a n = iwasawaFn p μ lam ν n := ha n hn
    have h2 : a (n + 1) = iwasawaFn p μ lam ν (n + 1) := ha (n + 1) (by omega)
    have h3 : a (n + 2) = iwasawaFn p μ lam ν (n + 2) := ha (n + 2) (by omega)
    have hdiff2 : a (n + 2) - 2 * a (n + 1) + a n =
        μ * ((p : ℤ) ^ n * ((p : ℤ) - 1) ^ 2) := by
      rw [h1, h2, h3]; unfold iwasawaFn; rw [pow_succ, pow_succ]; push_cast; ring
    have hd_pos : (0 : ℤ) < (p : ℤ) ^ n * ((p : ℤ) - 1) ^ 2 := by
      have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by omega
      have hpn : (0 : ℤ) < (p : ℤ) ^ n := pow_pos (by omega) n
      exact mul_pos hpn (pow_pos hp1 2)
    refine ⟨⟨μ, by rw [hdiff2, mul_comm]⟩, ?_, ?_, ?_⟩
    · rw [hdiff2, Int.mul_ediv_cancel _ hd_pos.ne']
    · rw [h1, h2]; unfold iwasawaFn; rw [pow_succ]; push_cast; ring
    · rw [h1]; unfold iwasawaFn; ring
  · -- 3. Uniqueness of (μ, λ, ν)
    intro p μ₁ lam₁ ν₁ μ₂ lam₂ ν₂ n₁ n₂ hp hag
    let N := max n₁ n₂
    have hd_pos : (0 : ℤ) < (p : ℤ) ^ N * ((p : ℤ) - 1) ^ 2 :=
      mul_pos (pow_pos (by omega) N) (pow_pos (by omega) 2)
    have h0 := hag N (le_refl N)
    have h1 := hag (N + 1) (by omega)
    have h2 := hag (N + 2) (by omega)
    have hmu_eq : (μ₁ - μ₂) * ((p : ℤ) ^ N * ((p : ℤ) - 1) ^ 2) = 0 := by
      unfold iwasawaFn at h0 h1 h2
      rw [pow_succ, pow_succ] at h2; rw [pow_succ] at h1
      push_cast at h0 h1 h2; linarith
    have hmu : μ₁ = μ₂ := sub_eq_zero.mp ((mul_eq_zero.mp hmu_eq).resolve_right hd_pos.ne')
    subst hmu
    have hlam : lam₁ = lam₂ := by
      unfold iwasawaFn at h0 h1; push_cast at h0 h1; linarith
    subst hlam
    have hnu : ν₁ = ν₂ := by
      unfold iwasawaFn at h0; linarith
    exact ⟨rfl, rfl, hnu⟩
  · -- 4. Unique minimal stabilization layer
    intro p μ lam ν a hex
    classical
    let n_min := Nat.find hex
    refine ⟨n_min, ⟨Nat.find_spec hex, fun m hm ↦ Nat.find_min' hex hm⟩, fun m ⟨hm, hle⟩ ↦ ?_⟩
    exact le_antisymm (hle n_min (Nat.find_spec hex)) (Nat.find_min' hex hm)
  · -- 5. Asymptotic dichotomy
    intro p μ lam ν n₀ a hp ha
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
    refine ⟨?_, ?_, ?_⟩
    · -- a n / p^n → μ
      have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((p : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
        tendsto_self_mul_const_pow_of_lt_one (by positivity) hinv_lt1
      have hconst : Tendsto (fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt1
      have hlim : Tendsto (fun n : ℕ ↦ (μ : ℝ) + (lam : ℝ) * ((n : ℝ) * ((p : ℝ)⁻¹) ^ n) +
          (ν : ℝ) * ((p : ℝ)⁻¹) ^ n) atTop (𝓝 (μ : ℝ)) := by
        simpa using (tendsto_const_nhds.add (hlin.const_mul (lam : ℝ))).add (hconst.const_mul (ν : ℝ))
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop n₀] with n hn
      rw [ha n hn]; unfold iwasawaFn
      have hpn_ne : (p : ℝ) ^ n ≠ 0 := pow_ne_zero n hp_pos.ne'
      push_cast; rw [inv_pow]; field_simp [hpn_ne]
    · -- μ = 0 ⇒ a n / n → λ
      intro hmu
      have hconst : Tendsto (fun n : ℕ ↦ (ν : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hlim : Tendsto (fun n : ℕ ↦ (lam : ℝ) + (ν : ℝ) / (n : ℝ)) atTop (𝓝 (lam : ℝ)) := by
        simpa using tendsto_const_nhds.add hconst
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop (max n₀ 1)] with n hn
      rw [ha n (le_of_max_le_left hn)]; unfold iwasawaFn; rw [hmu]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hn_ne]; ring
    · -- μ = 0 ∧ λ = 0 ⇒ eventually constant ν
      intro hmu hlam n hn
      rw [ha n hn]; unfold iwasawaFn; rw [hmu, hlam]; ring
  · -- 6. Delayed stabilization witness
    intro p μ lam ν r
    refine ⟨fun n ↦ if r ≤ n then iwasawaFn p μ lam ν n else iwasawaFn p μ lam ν n + 1,
      fun n hn ↦ if_pos hn, fun hr ↦ ?_⟩
    dsimp only; rw [if_neg (by omega)]; omega
