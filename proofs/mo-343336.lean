import OMAStatements.S_mo_343336
import Mathlib.FieldTheory.RatFunc.Degree

open OMA.S_mo_343336

theorem OMA.solution : type_of% @OMA.S_mo_343336.main := by
  intro k _
  classical
  refine ⟨fun f => if f = 0 then ⊤ else ((-RatFunc.intDegree f : ℤ) : WithTop ℤ), ?_, ?_, ?_, ?_⟩
  · intro f
    by_cases hf : f = 0
    · simp [hf]
    · simp [hf]
  · intro f g
    by_cases hf : f = 0
    · simp [hf]
    · by_cases hg : g = 0
      · simp [hg]
      · have hfg : f * g ≠ 0 := mul_ne_zero hf hg
        simp only [hf, hg, hfg, ↓reduceIte, ← WithTop.coe_add]
        congr 1
        rw [RatFunc.intDegree_mul hf hg]
        ring
  · intro f g
    by_cases hfg : f + g = 0
    · simp [hfg]
    · by_cases hf : f = 0
      · simp [hf, hfg]
      · by_cases hg : g = 0
        · simp [hg, hfg]
        · simp only [hf, hg, hfg, ↓reduceIte, ← WithTop.coe_min, WithTop.coe_le_coe]
          have hle := RatFunc.intDegree_add_le hg hfg
          omega
  · intro u w hu hw
    have hu' : algebraMap (Polynomial k) (RatFunc k) u ≠ 0 := by
      simpa using (RatFunc.algebraMap_injective k).ne hu
    have hw' : algebraMap (Polynomial k) (RatFunc k) w ≠ 0 := by
      simpa using (RatFunc.algebraMap_injective k).ne hw
    have hdiv : algebraMap (Polynomial k) (RatFunc k) u /
        algebraMap (Polynomial k) (RatFunc k) w ≠ 0 := div_ne_zero hu' hw'
    simp only [hdiv, ↓reduceIte]
    congr 1
    rw [RatFunc.intDegree_div hu' hw', RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    ring
