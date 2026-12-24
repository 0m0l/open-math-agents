import OMAStatements.S_unnormalized_sum_difference_exponent
import Mathlib

-- Problem: unnormalized-sum-difference-exponent
-- Upstream: 
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_unnormalized_sum_difference_exponent
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_unnormalized_sum_difference_exponent.main := by
  have upper : Admissible (4 / 3) := by
    intro A _ _
    have hs : sumset A = A + A := by
      ext x
      simp only [sumset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_add]
    have hd : diffset A = A - A := by
      ext x
      simp only [diffset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sub]
    rw [hs, hd]
    have h : (A - A).card ^ 3 ≤ (A + A).card ^ 4 := by
      calc
        _ = (A - A).card ^ 2 * (A - A).card := by ring
        _ ≤ (A - A).card ^ 2 * (A.card * A.card) :=
          Nat.mul_le_mul_left _ Finset.card_sub_le
        _ = ((A - A).card * A.card) ^ 2 := by ring
        _ ≤ ((A + A).card * (A + A).card) ^ 2 :=
          Nat.pow_le_pow_left (Finset.ruzsa_triangle_inequality_sub_add_add A A A) _
        _ = _ := by ring
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity), show (4 : ℝ) / 3 * (↑(3 : ℕ) : ℝ) = ↑(4 : ℕ) by norm_num,
      Real.rpow_natCast]
    exact_mod_cast h
  have lower : ∀ c ∈ {c : ℝ | Admissible c}, (1 : ℝ) ≤ c := by
    intro c hc
    let A : Finset ℤ := {0, 1}
    have hs : (sumset A).card = 3 := by decide
    have hd : (diffset A).card = 3 := by decide
    have h := (show Admissible c from hc) A (by decide) (by omega)
    rw [hs, hd] at h
    by_contra! hlt
    have ht := Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < ↑(3 : ℕ) by norm_num) hlt
    rw [Real.rpow_one] at ht
    exact ht.not_ge h
  exact ⟨lt_of_lt_of_le (by norm_num : (27255802 : ℝ) / 100000000 < 1)
    (le_csInf ⟨_, upper⟩ lower), csInf_le ⟨1, lower⟩ upper⟩
