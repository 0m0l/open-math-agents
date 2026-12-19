import OMAStatements.S_oeis_a243366

-- Credit: @nixhound
namespace OMA.R_oeis_a243366_R2
open OMA.S_oeis_a243366 MvPolynomial Filter
open scoped Topology

/-- The suffix automaton for UDUUDU, with the match recorded on the last up-step. -/
theorem word_determinant {R : Type*} [CommRing R] (p q u : R) :
    Matrix.det !![1-q, -p, 0, 0, 0, 0;
      0, 1-p, -q, 0, 0, 0;
      -q, 0, 1, -p, 0, 0;
      0, 0, -q, 1, -p, 0;
      0, -p, 0, 0, 1, -q;
      -q, 0, 0, -(p*u), 0, 1] =
      1-p-q+(1-u)*((1-p-q)*(p^2*q+p^3*q^2)+p^4*q^2) := by
  eval_det
  ring

/-- Strict monotonicity identifies any positive balanced critical value, without
a numerical enclosure for the matrix tilt. -/
lemma octic_increasing : StrictMonoOn
    (fun x : ℝ => 3*x^8+8*x^7+5*x^6+2*x^5+5*x^4-12*x^3+10*x^2+2*x-1)
    (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · fun_prop
  · intro x hx
    have hx0 : 0 ≤ x := interior_subset hx
    have h : HasDerivAt (fun x : ℝ =>
        3*x^8+8*x^7+5*x^6+2*x^5+5*x^4-12*x^3+10*x^2+2*x-1)
        (24*x^7+56*x^6+30*x^5+10*x^4+4*x*(5*x^2-9*x+5)+2) x := by
      convert (show HasDerivAt (fun x : ℝ =>
        3*x^8+8*x^7+5*x^6+2*x^5+5*x^4-12*x^3+10*x^2+2*x-1) _ x from by
        repeat' first | apply HasDerivAt.add | apply HasDerivAt.sub |
          apply HasDerivAt.neg | apply HasDerivAt.pow | apply HasDerivAt.mul | apply hasDerivAt_id |
          apply hasDerivAt_const) using 1
      norm_num [npowRec]
      ring
    rw [h.deriv]
    have hq : 0 < 5*x^2-9*x+5 := by nlinarith [sq_nonneg (10*x-9)]
    positivity

/-- The circular determinant in product and height coordinates is cubic. -/
lemma balance_substitution (x h : ℝ) (hh : h ≠ 0) :
    let p := x*h
    let q := 1/h
    h*(1-p-q+((1-p-q)*(p^2*q+p^3*q^2)+p^4*q^2)) =
      -x^3*h^3+(-x+x^2+x^3)*h^2+(1-x^2-x^3)*h-1 := by
  dsimp
  field_simp
  ring

/-- A double root forces the cubic discriminant to vanish. -/
lemma double_root_discriminant (a b c e h : ℝ)
    (value : a*h^3+b*h^2+c*h+e=0) (slope : 3*a*h^2+2*b*h+c=0) :
    b^2*c^2 - 4*a*c^3 - 4*b^3*e - 27*a^2*e^2 + 18*a*b*c*e = 0 := by
  have hc : c = -3*a*h^2-2*b*h := by linarith
  have he : e = 2*a*h^3+b*h^2 := by rw [hc] at value; linear_combination value
  rw [hc, he]
  ring

/-- The critical product of up- and down-step weights satisfies the stated octic. -/
lemma critical_product (x h : ℝ) (hx : 0 < x)
    (value : -x^3*h^3+(-x+x^2+x^3)*h^2+(1-x^2-x^3)*h-1=0)
    (slope : 3*(-x^3)*h^2+2*(-x+x^2+x^3)*h+(1-x^2-x^3)=0) :
    3*x^8+8*x^7+5*x^6+2*x^5+5*x^4-12*x^3+10*x^2+2*x-1=0 := by
  have hz := double_root_discriminant (-x^3) (-x+x^2+x^3) (1-x^2-x^3) (-1) h
    (by linarith only [value]) slope
  have he : (x^2*(1+x^2)) * (3*x^8+8*x^7+5*x^6+2*x^5+5*x^4-12*x^3+10*x^2+2*x-1)=0 := by
    linear_combination -hz
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

/-- Append a down-step and take cyclic rotations. The unique Dyck representative
has no pattern crossing its cut since UDUUDU is a nonnegative prefix path.
The logarithm of the inverse word-automaton determinant counts these orbits.
Every term of S has positive total degree in the two step variables. -/
def H1 : Prop :=
  let p : MvPolynomial (Fin 3) ℝ := X 0
  let q : MvPolynomial (Fin 3) ℝ := X 1
  let u : MvPolynomial (Fin 3) ℝ := X 2
  let S := p+q-(1-u)*((1-p-q)*(p^2*q+p^3*q^2)+p^4*q^2)
  ∀ n k : ℕ, coeff ((Finsupp.single (0 : Fin 3) n + Finsupp.single 1 n + Finsupp.single 2 k) + Finsupp.single 1 1)
    (∑ j ∈ Finset.range (2*n+1), C ((j+1 : ℝ)⁻¹) * S^(j+1)) = (T n k : ℝ)

/-- The balanced diagonal of the rational logarithmic derivative. The finite
geometric series gives its exact coefficient. This step only concerns the
explicit polynomial, so a saddle estimate can be used independently. -/
def H2 : Prop :=
  let p : MvPolynomial (Fin 3) ℝ := X 0
  let q : MvPolynomial (Fin 3) ℝ := X 1
  let u : MvPolynomial (Fin 3) ℝ := X 2
  let S := p+q-(1-u)*((1-p-q)*(p^2*q+p^3*q^2)+p^4*q^2)
  ∀ d : ℝ, 3.88215 ≤ d → d ≤ 3.88217 → d^8-2*d^7-10*d^6+12*d^5-5*d^4-2*d^3-5*d^2-8*d-3=0 →
    ∀ k : ℕ, ∃ c : ℝ, 0<c ∧ Tendsto
      (fun n : ℕ => (coeff (Finsupp.single (0 : Fin 3) n + Finsupp.single 1 n + Finsupp.single 2 k)
        ((∑ j ∈ Finset.range (2*n+1), S^j) * pderiv 1 S) / (n+1 : ℝ)) /
        (c*d^n*(n:ℝ)^((k:ℝ)-3/2))) atTop (𝓝 1)

lemma log_derivative (S : MvPolynomial (Fin 3) ℝ) (L : ℕ) :
    pderiv 1 (∑ j ∈ Finset.range L, C ((j+1 : ℝ)⁻¹) * S^(j+1)) =
      (∑ j ∈ Finset.range L, S^j) * pderiv 1 S := by
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pderiv_C_mul, pderiv_pow]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [← mul_assoc, ← mul_assoc, ← map_one (C : ℝ →+* MvPolynomial (Fin 3) ℝ),
    ← map_natCast (C : ℝ →+* MvPolynomial (Fin 3) ℝ) j, ← map_add, ← map_mul]
  simp [show (j:ℝ)+1 ≠ 0 by positivity]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a243366.main := by
  intro count asymp
  let f := fun d : ℝ => d^8-2*d^7-10*d^6+12*d^5-5*d^4-2*d^3-5*d^2-8*d-3
  have hc : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨d,hd,root⟩ := intermediate_value_Icc (f:=f)
    (by norm_num : (3.88215:ℝ) ≤ 3.88217) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 3.88215) (f 3.88217) by constructor <;> norm_num [f])
  refine ⟨d, by linarith [hd.1], by linarith [hd.2], root, ?_⟩
  intro k
  obtain ⟨c,hc,lim⟩ := asymp d hd.1 hd.2 root k
  refine ⟨c,hc,?_⟩
  convert lim using 2 with n
  rw [← log_derivative, coeff_pderiv, count n k]
  simp [Finsupp.single_apply, show (0 : Fin 3) ≠ 1 by decide,
    show (2 : Fin 3) ≠ 1 by decide, show (n:ℝ)+1 ≠ 0 by positivity]

end OMA.R_oeis_a243366_R2
