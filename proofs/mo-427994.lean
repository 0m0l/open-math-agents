import OMAStatements.S_mo_427994
import Mathlib.Tactic

open OMA.S_mo_427994 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_427994.main := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
  · simp [act, pderiv_pow, h01, Algebra.smul_def, map_ofNat] <;> ring
  · simp [act, pderiv_mul, pderiv_pow, h01, h10, Algebra.smul_def] <;> ring
  · intro a b c l h
    have he (t : ℂ) : 5*a + a*t^2 + 2*b*t + c*(5*t + 3*t^3) = l*(1+t^2) := by
      let v : Fin 2 → ℂ := fun i => if i = 0 then 1 else t
      have hh := congrArg (eval v) h
      simp [act, f, pderiv_pow, pderiv_mul, h01, h10, Algebra.smul_def, v] at hh
      linear_combination hh
    have e0 := he 0
    have e1 := he 1
    have en := he (-1)
    have e2 := he 2
    norm_num at e0 e1 en e2
    have ha : a = 0 := by linear_combination (1/2 : ℂ)*e0 - (1/8 : ℂ)*e1 - (1/8 : ℂ)*en
    have hl : l = 0 := by linear_combination 5*ha - e0
    have hb : b = 0 := by
      linear_combination (17/36 : ℂ)*e1 - (17/36 : ℂ)*en - (2/9 : ℂ)*e2 + 2*ha - (10/9 : ℂ)*hl
    have hc : c = 0 := by linear_combination (1/16 : ℂ)*e1 - (1/16 : ℂ)*en - (1/4 : ℂ)*hb
    exact ⟨ha, hb, hc⟩
