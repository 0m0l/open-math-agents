import OMAReductions.R_OeisA232174_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-! Agent: codex
Model: gpt-6.2-astra
-/

private theorem fieldLemma {K : Type*} [Field K] (x y : K)
    (h : x - y + x*y ≠ 0) :
    ((x-y)^2 + x*y^2 = 0) ↔
      (x*(x+1) ≠ 0 ∧ ∃ z : K, z^2 = -x ∧ y*(1+z) = x) := by
  constructor
  · intro hb
    have hx : x ≠ 0 := by
      intro hx
      subst x
      have hy : y = 0 := by
        have hy2 : y^2 = 0 := by simpa using hb
        exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hy2
      exact h (by simp [hy])
    have hx1 : x+1 ≠ 0 := by
      intro hx1
      apply h
      have he : (x-y)^2 + x*y^2 + (x-y+x*y) = (x+1)*(x-y+y^2) := by ring
      rw [hb, hx1, zero_mul, zero_add] at he
      exact he
    have hy : y ≠ 0 := by
      intro hy
      subst y
      have hx2 : x^2 = 0 := by simpa using hb
      exact hx ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hx2)
    refine ⟨mul_ne_zero hx hx1, (x-y)/y, ?_, ?_⟩
    · rw [div_pow]
      apply (div_eq_iff (pow_ne_zero _ hy)).2
      linear_combination hb
    · field_simp
      ring
  · rintro ⟨_, z, hz, he⟩
    have hxy : x-y = y*z := by linear_combination -he
    rw [hxy, mul_pow, hz]
    ring

private theorem modular (n y p : ℕ) (hy : y ≤ n) (hp : p.Prime)
    (h : ¬p ∣ n-y+n*y) :
    p ∣ (n-y)^2+n*y^2 ↔ ¬p ∣ n*(n+1) ∧
      ∃ z : ZMod p, z^2 = -(n : ZMod p) ∧ (y : ZMod p)*(1+z) = n := by
  letI : Fact p.Prime := ⟨hp⟩
  have h0 : (n : ZMod p) - y + n*y ≠ 0 := by
    rw [← Nat.cast_sub hy, ← Nat.cast_mul, ← Nat.cast_add,
      ne_eq, ZMod.natCast_eq_zero_iff]
    exact h
  have he := fieldLemma (n : ZMod p) (y : ZMod p) h0
  rw [← Nat.cast_sub hy, ← Nat.cast_pow, ← Nat.cast_pow,
    ← Nat.cast_mul, ← Nat.cast_add, ZMod.natCast_eq_zero_iff] at he
  simpa only [← Nat.cast_add_one, ← Nat.cast_mul, ne_eq,
    ZMod.natCast_eq_zero_iff] using he



theorem OMA.solution : OMA.R_OeisA232174_conjecture_R1_H2_R1_H1_R1.H1 :=
  fun n y p hy hp h => modular n y p hy hp h
