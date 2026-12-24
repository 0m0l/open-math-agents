import OMAStatements.S_mo_19408
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_19408

theorem OMA.solution : type_of% @OMA.S_mo_19408.main := by
  intro R _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M hL hR hAddL hAddR
    have basis (x : R × R) : combination x.1 x.2 (1, 0) (0, 1) = x := by
      ext <;> simp [combination]
    refine ⟨M (0, 1) (0, 1), ?_, ?_⟩
    · intro u v
      calc
        M u v = combination u.1 u.2 (M (1, 0) v) (M (0, 1) v) := by
          rw [← hAddL, basis]
        _ = prod (M (0, 1) (0, 1)).1 (M (0, 1) (0, 1)).2 u v := by
          have hv : M (0, 1) v = combination v.1 v.2 (0, 1) (M (0, 1) (0, 1)) := by
            calc
              M (0, 1) v = M (0, 1) (combination v.1 v.2 (1, 0) (0, 1)) :=
                congrArg (M (0, 1)) (basis v).symm
              _ = _ := by rw [hAddR, hR]
          rw [hL, hv]
          ext <;> simp [combination, prod] <;> ring
    · intro w hw
      simpa [prod] using (hw (0, 1) (0, 1)).symm
  · intro a b u v w
    ext <;> simp only [prod] <;> ring
  · intro a b m n c d
    change (0*m + a*1*n, 0*n + 1*m + b*1*n) =
      (c*c + a*d*d, c*d + d*c + b*d*d) ↔ _
    rw [Prod.mk.injEq]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor
    · linear_combination h₁
    · linear_combination h₂
    · linear_combination h₁
    · linear_combination h₂
  · intro a b m n c d
    change (c*m + a*d*n, c*n + d*m + b*d*n) =
      (0*0 + a*1*1, 0*1 + 1*0 + b*1*1) ↔ _
    rw [Prod.mk.injEq]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor
    · linear_combination h₁
    · linear_combination h₂
    · linear_combination h₁
    · linear_combination h₂
