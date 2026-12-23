import OMAStatements.S_oeis_a121085

/-!
Use coordinates A = c-a, u = a+b-c. Counting the corresponding roots
of a quadratic congruence in a curved region leaves an equidistribution
problem. The integral of the height function is pi over eight.
-/

namespace OMA.R_oeis_a121085_R1

open Filter Real Finset OMA.S_oeis_a121085
open scoped Topology

def H1 : Prop :=
  ∀ n : ℕ, a n =
    ((Icc 1 (10^n) ×ˢ range (2*10^n)).filter (fun z : ℕ × ℕ =>
      3 ≤ 2*z.1 ∧ 2*z.1 ∣ z.2^2 + 3 ∧ z.2 < 2*z.1 ∧
      (z.2:ℝ) / (2*z.1) < √2 / 2 ∧
      (z.1:ℝ) < ((10^n : ℕ):ℝ) * (2 / (1 + (2*((z.2:ℝ)/(2*z.1))+1)^2)))).card

def H2 : Prop :=
  ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ f : ℝ → ℝ, Continuous f →
    (∀ y ∈ Set.Icc 0 b, 0 < f y ∧ f y ≤ 1) →
    Tendsto (fun X : ℕ =>
      (((Icc 1 X ×ˢ range (2*X)).filter (fun z : ℕ × ℕ =>
        3 ≤ 2*z.1 ∧ 2*z.1 ∣ z.2^2 + 3 ∧ z.2 < 2*z.1 ∧
        (z.2:ℝ) / (2*z.1) < b ∧
        (z.1:ℝ) < X * f ((z.2:ℝ)/(2*z.1)))).card : ℝ) / X)
        atTop (𝓝 ((4 / (π * √3)) * ∫ y in (0:ℝ)..b, f y))

private theorem sector :
    (∫ y in (0:ℝ)..√2/2, 2 / (1 + (2*y+1)^2)) = π/8 := by
  have der (y : ℝ) : HasDerivAt (fun t => arctan (2*t+1))
      (2 / (1 + (2*y+1)^2)) y := by
    have d : HasDerivAt (fun t : ℝ => 2*t+1) 2 y := by
      simpa using ((hasDerivAt_id' y).const_mul 2).add_const 1
    simpa only [Function.comp_def, div_eq_mul_inv, one_mul, mul_comm] using
      (hasDerivAt_arctan (2*y+1)).comp y d
  have cont : Continuous (fun y : ℝ => 2 / (1 + (2*y+1)^2)) := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => der y)
    (cont.intervalIntegrable _ _)]
  rw [show (2:ℝ)*(√2/2)+1 = √2+1 by ring, mul_zero, zero_add, arctan_one]
  have sq := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have lo : 1 < √2 := by norm_num [lt_sqrt (by norm_num : (0:ℝ) ≤ 1)]
  have sum := arctan_add (show (√2-1)*(√2-1) < 1 by nlinarith)
  rw [show (√2-1+(√2-1))/(1-(√2-1)*(√2-1)) = 1 by
    apply (div_eq_iff (by nlinarith : 1-(√2-1)*(√2-1) ≠ 0)).2
    nlinarith, arctan_one] at sum
  have inv := arctan_inv_of_pos (sub_pos.mpr lo)
  rw [show (√2-1)⁻¹ = √2+1 by
    apply inv_eq_of_mul_eq_one_right
    nlinarith] at inv
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a121085.main := by
  intro bij dist
  let f := fun y : ℝ => 2 / (1 + (2*y+1)^2)
  have cont : Continuous f := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x
    positivity
  have sq := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hf (y : ℝ) (hy : y ∈ Set.Icc 0 (√2/2)) : 0 < f y ∧ f y ≤ 1 := by
    unfold f
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩
    nlinarith [hy.1]
  have h := (dist (√2/2) (by positivity) (by nlinarith) f cont hf).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 10))
  have mass : (4 / (π * √3)) * (∫ y in (0:ℝ)..√2/2, f y) = 1 / (2 * √3) := by
    unfold f
    rw [sector]
    field_simp [Real.pi_pos]
    ring
  rw [mass] at h
  apply h.congr'
  filter_upwards with n
  simp only [Function.comp_apply, bij n, Nat.cast_pow, Nat.cast_ofNat, f]

end OMA.R_oeis_a121085_R1
