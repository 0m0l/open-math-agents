import OMAStatements.S_mo_402282
import Mathlib

-- Problem: Algebraic curve with an elementary argument for finiteness of $\mathbb{Q}$-points
-- Upstream: formal-conjectures statements/mo-402282.lean:0 (declaration OMA.S_mo_402282.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_402282 in
theorem OMA.solution : type_of% @OMA.S_mo_402282.main := by
  intro n hn h4 x y
  obtain ⟨k, rfl⟩ := h4
  have hn0 : 4 * k ≠ 0 := by omega
  have flt := fermatLastTheoremFor_iff_rat.mp fermatLastTheoremFour
  have unit : ∀ z : ℚ, z ^ (4 * k) = 1 → z = 1 ∨ z = -1 := by
    intro z hz
    have : |z| = 1 := (abs_pow_eq_one z hn0).mp (by rw [hz, abs_one])
    exact (abs_eq zero_le_one).mp this
  constructor
  · intro h
    by_cases hx : x = 0
    · left
      refine ⟨hx, unit y ?_⟩
      rw [hx, zero_pow hn0, zero_add] at h
      exact h
    by_cases hy : y = 0
    · right
      refine ⟨hy, unit x ?_⟩
      rw [hy, zero_pow hn0, add_zero] at h
      exact h
    exfalso
    apply flt (x ^ k) (y ^ k) 1 (pow_ne_zero _ hx) (pow_ne_zero _ hy) one_ne_zero
    rw [← pow_mul, ← pow_mul, one_pow, mul_comm k 4]
    exact h
  · have e : ((-1 : ℚ)) ^ (4 * k) = 1 := by rw [pow_mul]; norm_num
    rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;> simp [zero_pow hn0, e]
