import OMAStatements.S_mo_312422
import Mathlib

-- Problem: mo-312422
-- Upstream: https://mathoverflow.net/questions/312422
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_312422

theorem OMA.solution : type_of% @OMA.S_mo_312422.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro A E G _ _ _ ι π s inj central ker sec
    have lift (x : E) (g : G) (h : π x = g) : ∃ a, x = ι a * s g := by
      obtain ⟨a, ha⟩ := (ker (x * (s g)⁻¹)).mp (by simp [sec, h])
      exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩
    choose β hb using fun x => lift x (π x) rfl
    choose ω hw using fun g h => lift (s g * s h) (g * h) (by simp [sec])
    refine ⟨ω, β, hw, ?_, hb, ?_⟩
    · intro x y z
      apply inj
      apply mul_right_cancel (b := s (x * y * z))
      rw [mul_comm (ω (x * y) z), map_mul, map_mul,
        mul_assoc (ι (ω x y)), ← hw, ← mul_assoc (ι (ω x y)), ← hw,
        mul_assoc x, mul_assoc (ι (ω y z)), ← hw, ← mul_assoc (ι (ω y z)),
        central (ω y z), mul_assoc, ← hw, mul_assoc]
    · intro x y
      have eq : β (x * y) = β x * β y * ω (π x) (π y) := by
        apply inj
        apply mul_right_cancel (b := s (π (x * y)))
        rw [← hb, map_mul π, map_mul, map_mul, mul_assoc, ← hw,
          mul_assoc, ← mul_assoc (ι (β y)), central (β y) (s (π x)),
          mul_assoc (s (π x)), ← hb, ← mul_assoc, ← hb]
      unfold twoCoboundary
      rw [eq]
      rw [mul_comm (β x) (β y), mul_comm (β y * β x), ← mul_assoc _ (β y) (β x),
        mul_inv_cancel_right, mul_inv_cancel_right]
  · decide
  · rintro ⟨β, h⟩
    have a := h 0 0
    have b := h 1 1
    rw [show (1 : ZMod 2) + 1 = 0 by decide] at b
    exact (by decide : ∀ u v : ZMod 2, zmod2Cocycle 0 0 = u - u - u →
      zmod2Cocycle 1 1 = u - v - v → False) (β 0) (β 1) a b
  · refine ⟨fun x => ((x.val / 2 : ℕ) : ZMod 2), ?_⟩
    decide
  · have a : wuSq 1 2 = swClass 3 := by
      norm_num [wuSq, Finset.sum_range_succ, Nat.choose, swClass]
    have b : wuSq 2 3 = swClass 2 * swClass 3 + swClass 5 := by
      norm_num [wuSq, Finset.sum_range_succ, Nat.choose, swClass]
    have c : wuSq 4 5 = swClass 4 * swClass 5 + swClass 3 * swClass 6 +
        swClass 2 * swClass 7 + swClass 9 := by
      norm_num [wuSq, Finset.sum_range_succ, Nat.choose, swClass]
    refine ⟨⟨a,b,c⟩, ?_⟩
    intro S _ φ h f
    have h3 := f 1 2 h
    rw [a] at h3
    have h5 := f 2 3 h3
    simp only [b, map_add, map_mul, h, zero_mul, zero_add] at h5
    exact ⟨h, h3, h5, by simpa [c, h, h3, h5] using f 4 5 h5⟩
  · have res (j : ℕ) (hj : 2 ≤ j) (hn : ∀ m : ℕ, j ≠ 2 ^ m + 1) :
        Ideal.Quotient.mk quillenSpinIdeal (swClass j) ≠ 0 := by
      let f := MvPolynomial.eval (fun k : ℕ => if j = k then (1 : ZMod 2) else 0)
      have ev (k : ℕ) (hk : 2 ≤ k) : f (swClass k) = if j = k then 1 else 0 := by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [Nat.add_comm]
        simp [f, swClass]
      have sub : quillenSpinIdeal ≤ RingHom.ker f := by
        apply Ideal.span_le.mpr
        rintro p ⟨m, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, ev _ (by have := Nat.two_pow_pos m; omega),
          if_neg (hn m)]
      intro he
      have hz := RingHom.mem_ker.mp (sub (Ideal.Quotient.eq_zero_iff_mem.mp he))
      simp [ev j hj] at hz
    refine ⟨res, res 4 (by decide) ?_, res 6 (by decide) ?_,
      res 7 (by decide) ?_, res 8 (by decide) ?_⟩
    all_goals
      intro m
      by_cases hm : m < 3
      · interval_cases m <;> decide
      · have : 2 ^ 3 ≤ (2 : ℕ) ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        omega
