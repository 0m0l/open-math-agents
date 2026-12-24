import OMAStatements.S_mo_483516
import Mathlib
-- Credit: @pankajarm

open MvPolynomial

theorem OMA.pcomm483516 (f : MvPolynomial (Fin 2) ℂ) :
    pderiv (0 : Fin 2) (pderiv (1 : Fin 2) f) = pderiv (1 : Fin 2) (pderiv (0 : Fin 2) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k ih =>
    simp only [pderiv_mul]
    fin_cases k
    · simp [ih]; ring
    · simp [ih]; ring

theorem OMA.solution : type_of% @OMA.S_mo_483516.main := by
  have hc := OMA.pcomm483516
  have hdiv : ∀ f : MvPolynomial (Fin 2) ℂ,
      OMA.S_mo_483516.holoDiv (OMA.S_mo_483516.hamField f) = 0 := by
    intro f
    simp [OMA.S_mo_483516.holoDiv, OMA.S_mo_483516.hamField, hc]
  refine ⟨?_, ?_, ?_, ?_, hdiv, ?_⟩
  · intro f g
    simp only [OMA.S_mo_483516.poissonBracket]
    ring
  · intro f g h
    simp only [OMA.S_mo_483516.poissonBracket, pderiv_mul]
    ring
  · intro f g h
    simp only [OMA.S_mo_483516.poissonBracket, pderiv_mul, map_sub, hc]
    ring
  · intro f g
    simp only [OMA.S_mo_483516.lieBracket, OMA.S_mo_483516.hamField,
      OMA.S_mo_483516.poissonBracket, pderiv_mul, map_sub, map_neg, hc]
    ext1
    · ring
    · ring
  · refine ⟨(X 0, 0), ?_, ?_⟩
    · simp [OMA.S_mo_483516.holoDiv]
    · intro f hf
      have h1 := hdiv f
      rw [hf] at h1
      simp [OMA.S_mo_483516.holoDiv] at h1
