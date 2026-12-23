import OMAStatements.S_mo_427994
import Mathlib

open OMA.S_mo_427994 MvPolynomial

private lemma d0 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℂ) = 1 := pderiv_X_self 0
private lemma d1 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) ℂ) = 1 := pderiv_X_self 1
private lemma d01 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) ℂ) = 0 :=
  pderiv_X_of_ne (by decide)
private lemma d10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℂ) = 0 :=
  pderiv_X_of_ne (by decide)

private lemma key (a b c : ℂ) : act a b c f =
    C a * (5 * X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2) + C b * (2 * X 0 ^ 4 * X 1) +
      C c * (5 * X 0 ^ 4 * X 1 + 3 * X 0 ^ 2 * X 1 ^ 3) := by
  simp only [act, f, map_add, Derivation.leibniz, Derivation.leibniz_pow, d0, d1, d01, d10,
    smul_eq_mul, MvPolynomial.smul_eq_C_mul, nsmul_eq_mul]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_mo_427994.main := by
  show
    (f = X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2 ∧
      act 1 0 0 (X 0 ^ 5) = (5 : ℂ) • X 0 ^ 5 ∧
      act 1 0 0 (X 0 ^ 3 * X 1 ^ 2) = (1 : ℂ) • (X 0 ^ 3 * X 1 ^ 2)) ∧
    ∀ a b c l : ℂ, act a b c f = l • f → a = 0 ∧ b = 0 ∧ c = 0
  refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
  · simp only [act, map_add, Derivation.leibniz, Derivation.leibniz_pow, d0, d1, d01, d10,
      smul_eq_mul, MvPolynomial.smul_eq_C_mul, nsmul_eq_mul]
    push_cast
    simp only [map_one, map_zero, map_ofNat]
    ring
  · simp only [act, map_add, Derivation.leibniz, Derivation.leibniz_pow, d0, d1, d01, d10,
      smul_eq_mul, MvPolynomial.smul_eq_C_mul, nsmul_eq_mul]
    push_cast
    simp only [map_one, map_zero, map_ofNat]
    ring
  · intro a b c l h
    rw [key, f, MvPolynomial.smul_eq_C_mul] at h
    have e : ∀ y : ℂ, a * (5 + y ^ 2) + b * (2 * y) + c * (5 * y + 3 * y ^ 3) =
        l * (1 + y ^ 2) := by
      intro y
      have := congrArg (MvPolynomial.eval ![1, y]) h
      simpa using this
    have e0 := e 0
    have e1 := e 1
    have e2 := e (-1)
    have e3 := e 2
    have hc : c = 0 := by linear_combination (e3 - 3 * e1 - e2 + 3 * e0) / 18
    have hb : b = 0 := by linear_combination (e1 - e2) / 4 - 4 * hc
    have ha : a = 0 := by linear_combination -(e1 + e2 - 4 * e0) / 8
    exact ⟨ha, hb, hc⟩
