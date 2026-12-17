import OMAStatements.S_mo_198141
import Mathlib

open Polynomial in
theorem OMA.S_mo_198141.blk_mul (q : ℂ[X]) (m : ℕ) :
    OMA.S_mo_198141.block q m * (q - 1) = q ^ m - 1 := by
  unfold OMA.S_mo_198141.block
  exact geom_sum_mul q m

open Polynomial in
theorem OMA.S_mo_198141.part1 : ∀ s N : ℕ, 0 < s → s ≤ N → ∀ W : ℂ[X],
      W * OMA.S_mo_198141.block X s = C ((s : ℂ)/N) * OMA.S_mo_198141.block X N ↔
        s ∣ N ∧ W = C ((s : ℂ)/N) * OMA.S_mo_198141.block (X^s) (N/s) := by
  intro s N hs hsN W
  have hX1 : (X - 1 : ℂ[X]) ≠ 0 := X_sub_C_ne_zero 1
  have hBs : OMA.S_mo_198141.block (X : ℂ[X]) s ≠ 0 := by
    intro h
    have := OMA.S_mo_198141.blk_mul (X : ℂ[X]) s
    rw [h, zero_mul] at this
    have h2 := congrArg (eval 2) this
    simp at h2
    have : (2:ℂ) ^ s = 1 := by linear_combination -h2
    have h3 : (1:ℝ) < 2 ^ s := one_lt_pow₀ (by norm_num) hs.ne'
    have h4 := congrArg Complex.re this
    norm_cast at h4
    simp at h4
    omega
  have key : ∀ d : ℕ, s ∣ N → N = s * d →
      OMA.S_mo_198141.block (X : ℂ[X]) s * OMA.S_mo_198141.block (X ^ s) d =
        OMA.S_mo_198141.block X N := by
    intro d _ hd
    apply mul_right_cancel₀ hX1
    have e1 := OMA.S_mo_198141.blk_mul (X : ℂ[X]) N
    have e2 := OMA.S_mo_198141.blk_mul (X : ℂ[X]) s
    have e3 := OMA.S_mo_198141.blk_mul ((X : ℂ[X]) ^ s) d
    have e4 : (X : ℂ[X]) ^ N = (X ^ s) ^ d := by rw [← pow_mul, hd]
    linear_combination (OMA.S_mo_198141.block ((X : ℂ[X]) ^ s) d) * e2 + e3 - e1 - e4
  constructor
  · intro h
    have hdvd : s ∣ N := by
      have h2 := congrArg (· * (X - 1 : ℂ[X])) h
      simp only [mul_assoc, OMA.S_mo_198141.blk_mul] at h2
      have hz := Complex.isPrimitiveRoot_exp s hs.ne'
      set z := Complex.exp (2 * Real.pi * Complex.I / s)
      have h3 := congrArg (eval z) h2
      simp [hz.pow_eq_one] at h3
      have hc : (s : ℂ) / N ≠ 0 := by
        have : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
        have : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
        positivity
      rcases h3 with h3 | h3
      · omega
      · exact hz.dvd_of_pow_eq_one N (by linear_combination h3)
    refine ⟨hdvd, ?_⟩
    apply mul_right_cancel₀ hBs
    rw [h, mul_assoc, mul_comm _ (OMA.S_mo_198141.block (X : ℂ[X]) s),
      key (N / s) hdvd (Nat.mul_div_cancel' hdvd).symm]
  · rintro ⟨hdvd, rfl⟩
    rw [mul_assoc, mul_comm _ (OMA.S_mo_198141.block (X : ℂ[X]) s),
      key (N / s) hdvd (Nat.mul_div_cancel' hdvd).symm]

theorem OMA.S_mo_198141.part3 : ¬ OMA.S_mo_198141.fairOrder := by
  rintro ⟨w, _, _, h⟩
  have := h 2 1
  simp [Fin.sum_univ_succ, OMA.S_mo_198141.starts, OMA.S_mo_198141.sizes] at this

theorem OMA.S_mo_198141.part2 : OMA.S_mo_198141.exactFair := by
  refine ⟨fun S => (if S = {0} then 1/2 else 0) + (if S = {1, 2} then 1/2 else 0), ?_, ?_, ?_, ?_⟩
  · intro S; dsimp only; split_ifs <;> norm_num
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; norm_num
  · intro S hS
    by_cases h0 : S = {0}
    · subst h0; simp [OMA.S_mo_198141.sizes]
    by_cases h1 : S = {1, 2}
    · subst h1; simp [OMA.S_mo_198141.sizes]
    simp [h0, h1] at hS
  · intro i
    have h01 : ({0} : Finset (Fin 3)) ≠ {1, 2} := by decide
    have e : ∀ S : Finset (Fin 3), (if i ∈ S then (if S = {0} then (1:ℝ)/2 else 0) +
        (if S = {1, 2} then 1/2 else 0) else 0) =
        (if S = {0} then (if i ∈ ({0} : Finset (Fin 3)) then 1/2 else 0) else 0) +
        (if S = {1, 2} then (if i ∈ ({1, 2} : Finset (Fin 3)) then 1/2 else 0) else 0) := by
      intro S
      by_cases h0 : S = {0}
      · subst h0; by_cases hi : i ∈ ({0} : Finset (Fin 3)) <;> simp [hi, h01]
      by_cases h1 : S = {1, 2}
      · subst h1; by_cases hi : i ∈ ({1, 2} : Finset (Fin 3)) <;> simp [hi, h01.symm]
      simp [h0, h1]
    simp only [e]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    fin_cases i <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_198141.main :=
  ⟨OMA.S_mo_198141.part1, OMA.S_mo_198141.part2, OMA.S_mo_198141.part3⟩
