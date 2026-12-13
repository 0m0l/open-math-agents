import OMAReductions.R_mo_119134_R1

/-! Apply E-function lifting at the ordinary point 1 and separate the lifted
polynomial coefficients using two oscillatory phases on the imaginary axis.

Mathematical proof of the two analytic inputs.

Write E(z)=exp(z), U(z)=I₀(z), and V(z)=I₁(z), with the series used below.
All three are E-functions. In the exponential generating series for U and V,
the coefficient of zⁿ/n! is zero in the wrong parity and is otherwise
binom(n,⌊n/2⌋)/2ⁿ. These rational coefficients have absolute value at most one
and 2ⁿ clears every denominator through degree n. Termwise differentiation gives
E'=E, U'=V, and V'=U−V/z. The only finite pole of this system is 0.

For H1 apply F. Beukers, “A refined version of the Siegel–Shidlovskii theorem,”
Theorem 1.3, at the ordinary algebraic point 1. A nontrivial homogeneous linear
relation between E(1), U(1), V(1) lifts to a nontrivial polynomial-coefficient
linear relation between the functions. Substitute 1/z for the argument and
multiply by z to the maximum polynomial degree. The three resulting polynomial
coefficients have at least one nonzero constant term, as required.
https://annals.math.princeton.edu/2006/163-1/p08

For H2 take tₙ=2πn+θ and xₙ=exp(−iπ/4)/√tₙ. Then 1/xₙ²=i tₙ
and E(i tₙ)=exp(iθ). The defining series give U(it)=J₀(t) and V(it)=i J₁(t).
The leading Hankel terms of J₀ and J₁ are √(2/(πt)) times cos(t−π/4) and
sin(t−π/4), respectively, with additive errors O(t⁻³ᐟ²).
At θ=π/4 the limits of U(i tₙ)/xₙ and V(i tₙ)/xₙ are
√(2/π) exp(iπ/4) and zero. At θ=3π/4 the first limit is zero and the
second is i √(2/π) exp(iπ/4). Both choices give xₙ≠0 and xₙ→0.
https://dlmf.nist.gov/10.17.E3

The verified argument below first isolates the constant coefficient of E.
It then divides by xₙ. The polynomial multiplying E has a factor xₙ²,
so its contribution vanishes, and the two phases isolate U and V separately. -/
namespace OMA.R_mo_119134_R1_H2_R1
open Filter Topology Polynomial

/-- Degree-one Beukers lifting for the system (exp,I₀,I₁). The polynomial
coefficients are written in the reciprocal variable and normalized so they do
not all vanish at its origin, by clearing powers of that variable. -/
def H1 : Prop :=
  let F (s : ℕ) (z : ℂ) := ∑' k : ℕ, z^(2*k+s) /
    ((2:ℂ)^(2*k+s) * k.factorial * (k+s).factorial)
  ∀ (a b : ℤ) (q : ℚ), (a ≠ 0 ∨ b ≠ 0) →
    (a:ℂ)*F 0 1+(b:ℂ)*F 1 1 = (q:ℂ)*Complex.exp 1 →
    ∃ P Q R : Polynomial ℂ,
      (P.eval 0 ≠ 0 ∨ Q.eval 0 ≠ 0 ∨ R.eval 0 ≠ 0) ∧
      ∀ z : ℂ, z ≠ 0 → P.eval z * Complex.exp z⁻¹ +
        Q.eval z * F 0 z⁻¹ + R.eval z * F 1 z⁻¹ = 0

/-- Two phases of the leading Hankel expansion. For z=it and x²=1/z,
I₀(it)=J₀(t) and I₁(it)=i J₁(t). The phases π/4 and 3π/4 alternately
annihilate their leading coefficients, while exp(it) tends to a nonzero limit. -/
def H2 : Prop :=
  let F (s : ℕ) (z : ℂ) := ∑' k : ℕ, z^(2*k+s) /
    ((2:ℂ)^(2*k+s) * k.factorial * (k+s).factorial)
  ∀ j : Bool, ∃ (x : ℕ → ℂ) (e c : ℂ), e ≠ 0 ∧ c ≠ 0 ∧
    (∀ n, x n ≠ 0) ∧ Tendsto x atTop (𝓝 0) ∧
    Tendsto (fun n => Complex.exp ((x n)^2)⁻¹) atTop (𝓝 e) ∧
    Tendsto (fun n => F 0 ((x n)^2)⁻¹ / x n) atTop (𝓝 (if j then 0 else c)) ∧
    Tendsto (fun n => F 1 ((x n)^2)⁻¹ / x n) atTop (𝓝 (if j then c else 0))

lemma separate_phase (P Q R : Polynomial ℂ) (x E U V : ℕ → ℂ) (e u v : ℂ)
    (hne : ∀ n, x n ≠ 0) (hx : Tendsto x atTop (𝓝 0)) (he : e ≠ 0)
    (hE : Tendsto E atTop (𝓝 e))
    (hU : Tendsto (fun n => U n / x n) atTop (𝓝 u))
    (hV : Tendsto (fun n => V n / x n) atTop (𝓝 v))
    (rel : ∀ n, P.eval (x n^2)*E n + Q.eval (x n^2)*U n + R.eval (x n^2)*V n = 0) :
    P.eval 0 = 0 ∧ Q.eval 0*u+R.eval 0*v = 0 := by
  have pc (S : Polynomial ℂ) : Tendsto (fun n => S.eval (x n^2)) atTop (𝓝 (S.eval 0)) := by
    have h := S.continuous.continuousAt (x := (0 : ℂ))
    exact h.tendsto.comp (by simpa using hx.pow 2)
  have vanish (Y : ℕ → ℂ) (y : ℂ) (hY : Tendsto (fun n => Y n / x n) atTop (𝓝 y)) :
      Tendsto Y atTop (𝓝 0) := by
    have h := hY.mul hx
    simpa [Pi.mul_def,hne] using h
  have h := (((pc P).mul hE).add ((pc Q).mul (vanish U u hU))).add ((pc R).mul (vanish V v hV))
  have h0 : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 (P.eval 0*e)) := by
    simpa only [Pi.add_def,Pi.mul_def,rel,mul_zero,add_zero] using h
  have pz := (mul_eq_zero.mp (tendsto_nhds_unique h0 tendsto_const_nhds)).resolve_right he
  have coeff0 : P.coeff 0 = 0 := by rwa [coeff_zero_eq_eval_zero]
  have dec : P = X * P.divX := by
    simpa [coeff0] using (X_mul_divX_add P).symm
  have lead : Tendsto (fun n => x n * P.divX.eval (x n^2) * E n) atTop (𝓝 0) := by
    simpa only [zero_mul,Pi.mul_def] using (hx.mul (pc P.divX)).mul hE
  have rel' (n) : x n * P.divX.eval (x n^2) * E n +
      Q.eval (x n^2)*(U n / x n) + R.eval (x n^2)*(V n / x n) = 0 := by
    have h := rel n
    conv at h => lhs; enter [1,1,1]; rw [dec,eval_mul,eval_X]
    field_simp [hne]
    linear_combination h
  have endlim := (lead.add ((pc Q).mul hU)).add ((pc R).mul hV)
  have h1 : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 (Q.eval 0*u+R.eval 0*v)) := by
    simpa only [Pi.add_def,Pi.mul_def,rel',zero_add] using endlim
  exact ⟨pz,tendsto_nhds_unique h1 tendsto_const_nhds⟩

theorem main : H1 → H2 → OMA.R_mo_119134_R1.H2 := by
  intro lift phases a b ab
  rintro ⟨q,hq⟩
  let T (s : ℕ) := ∑' k : ℕ, 1 / ((2:ℝ)^(2*k+s) * k.factorial * (k+s).factorial)
  let F (s : ℕ) (z : ℂ) := ∑' k : ℕ, z^(2*k+s) /
    ((2:ℂ)^(2*k+s) * k.factorial * (k+s).factorial)
  have arg (s : ℕ) : F s 1 = (T s : ℂ) := by
    simp [T,F,Complex.ofReal_tsum]
  change (q:ℝ) = (a:ℝ)*(Real.exp (-1)*T 0)+(b:ℝ)*(Real.exp (-1)*T 1) at hq
  have realRel : (a:ℝ)*T 0+(b:ℝ)*T 1 = (q:ℝ)*Real.exp 1 := by
    rw [hq,Real.exp_neg]
    field_simp
  have complexRel : (a:ℂ)*F 0 1+(b:ℂ)*F 1 1 = (q:ℂ)*Complex.exp 1 := by
    rw [arg,arg]
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_ratCast, Complex.ofReal_exp, Complex.ofReal_one] using congrArg Complex.ofReal realRel
  obtain ⟨P,Q,R,hNZ,hrel⟩ := lift a b q ab complexRel
  have get (j : Bool) : ∃ c : ℂ, c ≠ 0 ∧ P.eval 0 = 0 ∧
      Q.eval 0*(if j then 0 else c) + R.eval 0*(if j then c else 0) = 0 := by
    obtain ⟨x,e,c,he,hc,hn,hx,hE,hU,hV⟩ := phases j
    refine ⟨c,hc,separate_phase P Q R x _ _ _ e _ _ hn hx he hE hU hV ?_⟩
    intro n
    exact hrel _ (pow_ne_zero 2 (hn n))
  obtain ⟨c,hc,hp,hq⟩ := get false
  obtain ⟨b',hb',_,hr⟩ := get true
  simp only [Bool.false_eq_true,ite_false,ite_true,mul_zero,add_zero,zero_add] at hq hr
  exact hNZ.elim (· hp) (fun h => h.elim (· ((mul_eq_zero.mp hq).resolve_right hc))
    (· ((mul_eq_zero.mp hr).resolve_right hb')))
end OMA.R_mo_119134_R1_H2_R1
