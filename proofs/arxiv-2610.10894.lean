import OMAStatements.S_arxiv_2610_10894
import Mathlib

lemma OMA.three_adic (a : ℚ_[3]) (c : ℚ_[3]) (hc : c = 1 ∨ c = -1) : 3 * a^2 ≠ c := by
  intro h
  have hn : ‖(3:ℚ_[3])‖ * ‖a‖^2 = 1 := by
    rw [← norm_pow, ← norm_mul, h]; rcases hc with rfl | rfl <;> simp
  have h3 : ‖(3:ℚ_[3])‖ = 3⁻¹ := by
    have := @Padic.norm_p 3 ⟨by norm_num⟩; exact_mod_cast this
  have ha : a ≠ 0 := by rintro rfl; simp at hn
  rw [h3, Padic.norm_eq_zpow_neg_valuation ha, ← zpow_natCast, ← zpow_mul] at hn
  have : ((3:ℝ)) ^ (-a.valuation * ((2:ℕ):ℤ)) = (3:ℝ) ^ (1:ℤ) := by
    field_simp at hn; simpa using hn
  have := zpow_right_injective₀ (by norm_num : (0:ℝ) < 3) (by norm_num) this
  omega

lemma OMA.two_adic (a : ℚ_[2]) (c : ℤ) (hc : c = 1 ∨ c = -1) : 3 * a^2 ≠ c := by
  intro h
  have h3 : ‖(3:ℚ_[2])‖ = 1 := by
    have := Padic.norm_intCast_lt_one_iff (p := 2) (k := 3)
    have h1 := Padic.norm_int_le_one (p := 2) 3
    push_cast at this h1
    exact le_antisymm h1 (not_lt.mp (fun hh => by have := this.mp hh; norm_num at this))
  have hn : ‖a‖ ≤ 1 := by
    have : ‖(3:ℚ_[2])‖ * ‖a‖^2 = 1 := by
      rw [← norm_pow, ← norm_mul, h]; rcases hc with rfl | rfl <;> simp
    rw [h3] at this; nlinarith [norm_nonneg a]
  set x : ℤ_[2] := ⟨a, hn⟩
  have hx : 3 * x^2 = (c : ℤ_[2]) := by
    apply Subtype.ext; push_cast; exact h
  have := congrArg (PadicInt.toZModPow (p := 2) 3) hx
  simp only [map_mul, map_pow, map_ofNat, map_intCast] at this
  generalize PadicInt.toZModPow 3 x = y at this
  rcases hc with rfl | rfl
  · revert y; decide
  · revert y; decide

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_10894.main := by
  constructor
  · intro z h
    have hre := congrArg QuadraticAlgebra.re h
    have him := congrArg QuadraticAlgebra.im h
    simp [pow_two] at hre him
    have hm : z.re * z.im = 0 := by linear_combination him / 2
    rcases mul_eq_zero.mp hm with h0 | h0
    · rw [h0] at hre; apply OMA.two_adic z.im 1 (Or.inl rfl); push_cast; field_simp at hre ⊢; linear_combination -hre
    · rw [h0] at hre; apply OMA.two_adic z.re (-1) (Or.inr rfl); push_cast; field_simp at hre ⊢; linear_combination hre
  · intro z h
    have hre := congrArg QuadraticAlgebra.re h
    have him := congrArg QuadraticAlgebra.im h
    simp [pow_two] at hre him
    have hm : z.re * z.im = 0 := by linear_combination him / 2
    rcases mul_eq_zero.mp hm with h0 | h0
    · rw [h0] at hre; apply OMA.three_adic z.im 1 (Or.inl rfl); field_simp at hre ⊢; linear_combination -hre
    · rw [h0] at hre; apply OMA.three_adic z.re (-1) (Or.inr rfl); field_simp at hre ⊢; linear_combination hre
