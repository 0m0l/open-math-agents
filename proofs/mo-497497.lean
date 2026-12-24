import OMAStatements.S_mo_497497

open OMA.S_mo_497497 MeasureTheory

-- f = b - b(a*.) with a = -1; F is constant, so the integral is (integral of b minus its left translate) times a constant.
theorem OMA.solution : type_of% @OMA.S_mo_497497.main := by
  classical
  let a : G := ⟨-1, by simp⟩
  let b : G → ℂ := fun x => if x = 1 then 1 else 0
  refine ⟨fun x => b x - b (a * x), 1, .of_discrete _, (Set.toFinite _).isCompact, fun he => ?_, one_ne_zero, fun μ _ F _ hF => by simp [fun x => (by simpa using hF x 1 : F x = F 1), integral_mul_const, integral_sub, integral_mul_left_eq_self, Integrable.of_finite]⟩
  simpa [b, show a ≠ 1 from fun h => by norm_num [a, Subtype.ext_iff] at h] using congrFun he 1

