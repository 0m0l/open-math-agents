import OMAStatements.S_mo_321806
import Mathlib

namespace OMA_H_S
open OMA.S_mo_321806 Filter

lemma d1 (p : ℕ) (μ lam ν : ℤ) (n₀ n : ℕ) (a : ℕ → ℤ)
    (h : ∀ m, n₀ ≤ m → a m = iwasawaFn p μ lam ν m) (hn : n₀ ≤ n) :
    a (n+1) - a n = μ * (p:ℤ)^n * ((p:ℤ)-1) + lam := by
  rw [h n hn, h (n+1) (by omega)]; simp only [iwasawaFn]; push_cast; ring

lemma d2 (p : ℕ) (μ lam ν : ℤ) (n₀ n : ℕ) (a : ℕ → ℤ)
    (h : ∀ m, n₀ ≤ m → a m = iwasawaFn p μ lam ν m) (hn : n₀ ≤ n) :
    a (n+2) - 2 * a (n+1) + a n = μ * ((p:ℤ)^n * ((p:ℤ)-1)^2) := by
  rw [h n hn, h (n+1) (by omega), h (n+2) (by omega)]; simp only [iwasawaFn]; push_cast; ring

lemma ne0 (p n : ℕ) (hp : 2 ≤ p) : (p:ℤ)^n * ((p:ℤ)-1)^2 ≠ 0 := by
  have h1 : (p:ℤ) ≠ 0 := by omega
  have h2 : (p:ℤ) - 1 ≠ 0 := by omega
  exact mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)

end OMA_H_S

open OMA.S_mo_321806 OMA_H_S Filter in
theorem OMA.solution : type_of% @OMA.S_mo_321806.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p μ lam ν n₀ n a h hn
    refine ⟨d1 p μ lam ν n₀ n a h hn, ?_⟩
    have e1 := d1 p μ lam ν n₀ n a h hn
    have e2 := d1 p μ lam ν n₀ (n+1) a h (by omega)
    simp only [OMA.S_mo_321806.fwdDiff]
    rw [e1, e2]; ring
  · intro p μ lam ν n₀ n a hp h hn
    have e := d2 p μ lam ν n₀ n a h hn
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e]; exact dvd_mul_left _ _
    · rw [e]; exact Int.mul_ediv_cancel _ (ne0 p n hp)
    · rw [d1 p μ lam ν n₀ n a h hn]; ring
    · rw [h n hn]; simp only [iwasawaFn]; ring
  · intro p μ₁ l1 ν₁ μ₂ l2 ν₂ n₁ n₂ hp h
    let N := max n₁ n₂
    let a := iwasawaFn p μ₁ l1 ν₁
    have h1 : ∀ m, N ≤ m → a m = iwasawaFn p μ₁ l1 ν₁ m := fun _ _ => rfl
    have h2 : ∀ m, N ≤ m → a m = iwasawaFn p μ₂ l2 ν₂ m := h
    have hm : μ₁ = μ₂ := by
      have := (d2 p μ₁ l1 ν₁ N N a h1 le_rfl).symm.trans (d2 p μ₂ l2 ν₂ N N a h2 le_rfl)
      exact mul_right_cancel₀ (ne0 p N hp) this
    have hl : l1 = l2 := by
      have := (d1 p μ₁ l1 ν₁ N N a h1 le_rfl).symm.trans (d1 p μ₂ l2 ν₂ N N a h2 le_rfl)
      rw [hm] at this; exact add_left_cancel this
    refine ⟨hm, hl, ?_⟩
    have := h N le_rfl
    simp only [iwasawaFn, hm, hl] at this
    exact add_left_cancel this
  · intro p μ lam ν a h
    classical
    refine ⟨Nat.find h, ⟨Nat.find_spec h, fun m hm => Nat.find_min' h hm⟩, ?_⟩
    rintro y ⟨hy, hmin⟩
    exact le_antisymm (hmin _ (Nat.find_spec h)) (Nat.find_min' h hy)
  · intro p μ lam ν n₀ a hp h
    have hp1 : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    refine ⟨?_, ?_, ?_⟩
    · have t1 : Tendsto (fun n : ℕ => (n:ℝ) / (p:ℝ)^n) atTop (nhds 0) := by
        simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hp1
      have t0 : Tendsto (fun n : ℕ => (1:ℝ) / (p:ℝ)^n) atTop (nhds 0) := by
        simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 hp1
      have T := ((t1.const_mul (lam:ℝ)).add (t0.const_mul (ν:ℝ))).const_add (μ:ℝ)
      simp only [mul_zero, add_zero] at T
      refine T.congr' ?_
      filter_upwards [eventually_ge_atTop n₀] with n hn
      have : (p:ℝ)^n ≠ 0 := pow_ne_zero _ (by positivity)
      rw [h n hn]; simp only [iwasawaFn]; push_cast; field_simp; ring
    · intro hμ
      have T := (tendsto_const_div_atTop_nhds_zero_nat (ν:ℝ)).const_add (lam:ℝ)
      simp only [add_zero] at T
      refine T.congr' ?_
      filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop 1] with n hn h1
      have : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      rw [h n hn]; simp only [iwasawaFn, hμ]; push_cast; field_simp; ring
    · intro hμ hl n hn
      rw [h n hn]; simp [iwasawaFn, hμ, hl]
  · intro p μ lam ν r
    refine ⟨fun n => if r ≤ n then iwasawaFn p μ lam ν n else iwasawaFn p μ lam ν n + 1, ?_, ?_⟩
    · intro n hn; simp [hn]
    · intro hr
      have : ¬ r ≤ r - 1 := by omega
      simp [this]
