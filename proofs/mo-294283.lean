import OMAStatements.S_mo_294283

/-!
Source: https://mathoverflow.net/questions/294283
Credit: @Kay0k1

Explicit nonabelian BG nerve coordinates: homogeneous simplices modulo simultaneous left translation correspond bijectively to normalized tuples via a chosen vertex. No stack realization theorem.
-/

open OMA.S_mo_294283

theorem OMA.solution : type_of% @OMA.S_mo_294283.main := by
  intro G inst n q
  constructor
  · intro a
    refine ⟨fun i => Option.elim i 1 a, ?_⟩
    funext i; change (1 : G)⁻¹ * a i = a i; simp
  · intro x y
    constructor
    · intro h
      refine ⟨y none * (x none)⁻¹, ?_⟩
      intro i; cases i with
      | none => simp [mul_assoc]
      | some i =>
        rw [mul_assoc, show (x none)⁻¹ * x (some i) = (y none)⁻¹ * y (some i) from congrFun h i]
        simp
    · rintro ⟨g,h⟩; funext i; simp [q,h,mul_assoc]
