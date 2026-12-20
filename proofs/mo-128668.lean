import OMAStatements.S_mo_128668
import Mathlib
/-- Forward: a·(kx+dbj)+b·(ky−daj)=k(ax+by); backward: take k=abd, j=by. The rest is ring arithmetic using ap+bq=1. -/
theorem OMA.solution : type_of% @OMA.S_mo_128668.main := by
  intro a b d p q ha hb hd hpq
  refine ⟨fun x y => ⟨?_, ?_⟩, fun x y => ⟨?_, ?_⟩, fun u v => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨k, hk, j, h1, h2⟩
    have e : a * (k * x + d * b * j) + b * (k * y - d * a * j) = k * (a * x + b * y) := by ring
    have h3 : 0 ≤ a * (k * x + d * b * j) + b * (k * y - d * a * j) := by positivity
    rw [e] at h3
    exact nonneg_of_mul_nonneg_right (by linarith) hk
  · intro h
    refine ⟨a * b * d, by positivity, b * y, ?_, ?_⟩
    · have e : a * b * d * x + d * b * (b * y) = (b * d) * (a * x + b * y) := by ring
      rw [e]; positivity
    · have e : a * b * d * y - d * a * (b * y) = 0 := by ring
      rw [e]
  · linear_combination x * hpq
  · linear_combination y * hpq
  · linear_combination u * hpq
  · linear_combination v * hpq
  · ring
  · linear_combination d * hpq
