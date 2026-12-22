import OMAStatements.S_oeis_a116387
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a116387.main := by
  intro S M G h1 _ h2 h3 n hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := (d⁄dX ℚ).map_natCast k
  have u (p q r : ℚ⟦X⟧) (e : p * q = p * r) (h : constantCoeff p ≠ 0 := by simp) : q = r :=
    mul_left_cancel₀ (fun e' => h (by simp [e'])) e
  have hF : (8*X^2+2*X-2)*S = (2-4*X-6*X^2)*(1-2*(1-2*X-4*X^2)*G) :=
    mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) (by linear_combination (1-2*X-3*X^2-(4*X^2+X-1)*S)*(2*X^2*h3+G*S*h2-G*h1)+G*(4*X^2+X-1)^2*h1)
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hF
  simp [z] at e1 e2
  have h : (4-8*X-12*X^2)*(4*X^2+X-1)*((1-2*X-4*X^2)*d⁄dX ℚ G-(2+8*X)*G) = 8*X*(1-3*X-3*X^2)*(2*(1-2*X-4*X^2)*G-1) :=
    u (1-2*X-3*X^2) _ _ (by linear_combination (1-2*X-3*X^2)*(4*X^2+X-1)*e2-(2+8*X-26*X^2-36*X^3)*hF-(4*X^2+X-1)^2*(S*e1-2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  simp [z] at d1
  have h : d⁄dX ℚ (d⁄dX ℚ G) * (68*X+68*X^2-1564*X^3-68*X^4+5576*X^5+4080*X^6) + d⁄dX ℚ G * (-500+584*X+2132*X^2-2888*X^3+11712*X^4+17280*X^5) + G * (1000+2016*X-280*X^2+9120*X^4) = -864*X+120*X^2 :=
    u (4*X^2+X-1) _ _ (by linear_combination (17*X+85*X^2)*d1-(125+235*X)*h)
  have h := congrArg (coeff (n-1)) h
  rcases n with _|_|_|_|_|_|_|n <;> simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at hn h ⊢ <;> linarith
