import OMAStatements.S_mo_105478
import Mathlib

/-- `(a, b) * (c, d) = conj (a + b i) * conj (c + d i)`: commutative, no zero divisors,
but not associative. -/
noncomputable def cmul_aux : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => ![x 0 * y 0 - x 1 * y 1, -(x 0 * y 1 + x 1 * y 0)])
    (by intro x x' y; funext i; fin_cases i <;> simp <;> ring)
    (by intro c x y; funext i; fin_cases i <;> simp <;> ring)
    (by intro x y y'; funext i; fin_cases i <;> simp <;> ring)
    (by intro c x y; funext i; fin_cases i <;> simp <;> ring)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_105478.main) := by
  intro h
  have hc : ∀ x y, cmul_aux x y = cmul_aux y x := by
    intro x y; funext i; fin_cases i <;> simp [cmul_aux] <;> ring
  have hz : ∀ x y, cmul_aux x y = 0 → x = 0 ∨ y = 0 := by
    intro x y hxy
    have e0 := congrFun hxy 0
    have e1 := congrFun hxy 1
    simp [cmul_aux] at e0 e1
    have hprod : (x 0 ^ 2 + x 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) = 0 := by
      have : (x 0 ^ 2 + x 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) =
          (x 0 * y 0 - x 1 * y 1) ^ 2 + (x 0 * y 1 + x 1 * y 0) ^ 2 := by ring
      rw [this]
      have e1' : x 0 * y 1 + x 1 * y 0 = 0 := by linarith
      rw [e0, e1']; ring
    rcases mul_eq_zero.1 hprod with h1 | h1
    · left
      have a0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have a1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      funext i; fin_cases i <;> simp [a0, a1]
    · right
      have a0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      have a1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      funext i; fin_cases i <;> simp [a0, a1]
  have hassoc := (h 2 cmul_aux hc hz).1 ![0, 1] ![1, 0] ![1, 0]
  have := congrFun hassoc 1
  simp [cmul_aux] at this
  norm_num at this
