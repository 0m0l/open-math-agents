import OMAReductions.R_mo_302576_R1
import Mathlib

/-!
# Step mo-302576.R1.H2 (vendored root)

H2 of reduction mo-302576.R1 is the root statement with one extra, unused hypothesis
(every factor avoids the affine-in-X0 shape). The root `mo-302576` is proved in
`proofs/mo-302576.lean` (credit @mattdax); its proof is vendored verbatim below under the
name `root_mo_302576_solution`, and the step is the root applied to the first seven arguments.
-/

/-!
# A Jacobian pair with total-degree gcd twice a prime

Credit: @mattdax
SPDX-License-Identifier: Apache-2.0

This is a formalization of the twice-prime criterion, case (3)'' of
https://mathoverflow.net/questions/302576. The questioner's edit points
to the first two papers below. No claim of mathematical priority is made.

* H. Żołądek, An application of Newton–Puiseux charts to the Jacobian
  problem, Topology 47 (2008), 431–469.
  https://doi.org/10.1016/j.top.2008.04.001
* C. Valqui, J. A. Guccione and J. J. Guccione, On the shape of possible
  counterexamples to the Jacobian Conjecture, J. Algebra 471 (2017),
  13–74. https://doi.org/10.1016/j.jalgebra.2016.08.039
  See also https://arxiv.org/abs/1401.1784v3, especially §§2, 5–7.
* V. Moskowicz, A variation on Magnus' theorem and its generalizations,
  Theorem 1.1, fourth case. https://arxiv.org/abs/1810.08202v2

The argument uses the weighted leading forms and corner restrictions
of Valqui and the Gucciones. Their published Corollary 7.7 (Corollary
7.9 of arXiv v3) states the exclusion for the minimum B in §4. Here we
keep track of the total degrees of the given pair throughout descent.
We use no inference about an arbitrary gcd from the minimum alone.

The main steps for a hypothetical noninvertible pair are as follows.

* A linear change of variables realizes both total degrees as outer
  degrees. Descent gives degrees a*u and b*u with a,b positive and u
  the normalized axial degree (JacobianPlane.total_factors).
* A supporting-line argument, using iterated Jacobian brackets, gives
  u = i*j with i,j at least three (JacobianPlane.PlaneFaces.axial_factors).
* Thus the gcd factors as (gcd(a,b)*i)*j. If a prime Q divides this
  product, the quotient is at least three, excluding a gcd of 2*Q.
  Evaluating the inverse polynomials recovers both coordinate variables.

The linear-coordinate arguments adapt @pRizz's contribution at
https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R3.lean#L6-L538
The signed-face and partial-degree arguments build on the work in
https://github.com/lefttosolve2/open-math-agents/pull/261795 and
https://github.com/lefttosolve2/open-math-agents/pull/261970.
The relevant lemmas are included below.
-/

-- Adapted excerpt with the four definitions used here.
-- https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Algebra/MvPolynomial/RegularFunction.lean
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
namespace MvPolynomial

variable {k : Type*} [CommRing k]
variable {σ τ ι : Type*}

variable (k σ τ) in
/-- The type of regular functions from $k^σ$ to $k^τ$. -/
abbrev RegularFunction := τ → MvPolynomial σ k

namespace RegularFunction

/-- The Jacobian of a vector valued polynomial function, viewed as a polynomial. -/
noncomputable def Jacobian (F : RegularFunction k σ τ) :
    Matrix σ τ (MvPolynomial σ k) :=
  Matrix.of fun i j => MvPolynomial.pderiv i (F j)

/-- The composition of two vector valued polynomial functions. -/
noncomputable def comp
    (F : RegularFunction k σ τ) (G : RegularFunction k τ ι) :
    RegularFunction k σ ι :=
  fun (i : ι) ↦ MvPolynomial.bind₁ F (G i)

variable (k σ) in
noncomputable def id : RegularFunction k σ σ := MvPolynomial.X

end RegularFunction
end MvPolynomial

-- JacobianPlaneBound
section
namespace JacobianPlane

namespace LinearCoordinate
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

private abbrev Twice (K : Type*) [Semiring K] := Polynomial (Polynomial K)

private def dx : Derivation K (Twice K) (Twice K) :=
  PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs

private theorem dx_coeff (q : Twice K) (n : ℕ) :
    (dx q).coeff n = (q.coeff n).derivative := rfl

private theorem dx_C (p : Polynomial K) : dx (C p) = C p.derivative := by
  ext n
  simp only [dx_coeff, coeff_C]
  split_ifs <;> simp

private theorem dx_X : dx (X : Twice K) = 0 := by
  ext n
  simp only [dx_coeff, coeff_X, coeff_zero]
  split_ifs <;> simp

private theorem dx_mul (p q : Twice K) :
    dx (p*q) = dx p*q+p*dx q := by
  calc
    _ = p*dx q+q*dx p := (dx : Derivation K (Twice K) (Twice K)).leibniz p q
    _ = _ := by ring

private theorem dx_pow (p : Twice K) (n : ℕ) :
    dx (p^n) = (n : Twice K)*p^(n-1)*dx p := by
  simpa only [nsmul_eq_mul, smul_eq_mul, mul_assoc] using (dx : Derivation K (Twice K) (Twice K)).leibniz_pow p n

private def first (a b : Polynomial K) : Twice K := C a*X+C b

private def jac (p q : Twice K) : Twice K := dx p*q.derivative-p.derivative*dx q

private theorem jacCoeff (a b : Polynomial K) (q : Twice K) (n : ℕ) :
    (jac (first a b) q).coeff n =
      a.derivative*(n : Polynomial K)*q.coeff n +
      b.derivative*((n+1 : ℕ) : Polynomial K)*q.coeff (n+1)-a*(q.coeff n).derivative := by
  have hp : dx (first a b) = C a.derivative*X + C b.derivative := by
    simp [first, dx_C, dx_X]
  have hq : (first a b).derivative = C a := by simp [first]
  have hx : (X*q.derivative).coeff n = (n : Polynomial K)*q.coeff n := by
    cases n with
    | zero => simp
    | succ n => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  simp only [jac, hp, hq, add_mul, coeff_sub, coeff_add, mul_assoc, coeff_C_mul,
    hx, dx_coeff, coeff_derivative]
  push_cast
  ring
variable [CharZero K]

private theorem degrees_of_wronskian_zero {u v : Polynomial K} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u.derivative*v=u*v.derivative) : u.natDegree = v.natDegree := by
  have hc := congrArg leadingCoeff h
  simp only [leadingCoeff_mul, leadingCoeff_derivative] at hc
  apply Nat.cast_injective (R := K)
  apply mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hu) (leadingCoeff_ne_zero.mpr hv))
  linear_combination hc

/-- A rational function with zero derivative in characteristic zero is constant:
a polynomial cross-multiplication form. -/
private theorem proportional {u v : Polynomial K} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u.derivative*v=u*v.derivative) : ∃ c : K, u = C c*v := by
  have hd := degrees_of_wronskian_zero hu hv h
  let c := u.leadingCoeff/v.leadingCoeff
  refine ⟨c, sub_eq_zero.mp ?_⟩
  by_contra hne
  let w := u-C c*v
  change w ≠ 0 at hne
  have hw : w.derivative*v=w*v.derivative := by
    simp only [w, derivative_sub, derivative_C_mul]
    linear_combination h
  have hwd := degrees_of_wronskian_zero hne hv hw
  have hz : w.leadingCoeff = 0 := by
    have hwd' := hwd.trans hd.symm
    have hcv : c*v.leadingCoeff = u.leadingCoeff := div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hv)
    rw [leadingCoeff, hwd', show w = u-C c*v by rfl, coeff_sub, coeff_C_mul, coeff_natDegree,
      hd, coeff_natDegree, hcv, sub_self]
  exact hne (leadingCoeff_eq_zero.mp hz)
omit [CharZero K] in
private theorem jac_sub_power (p q : Twice K) (s : K) (n : ℕ) :
    jac p (q-C (C s)*p^n) = jac p q := by
  have hd : dx (C (C s)*p^n) = C (C s)*((n : Twice K)*p^(n-1)*dx p) := by
    rw [dx_mul, dx_C, derivative_C, map_zero, zero_mul, zero_add, dx_pow]
  unfold jac
  rw [derivative_sub, derivative_C_mul, derivative_pow, Polynomial.C_eq_natCast, map_sub, hd]
  ring

private def evalInner (p : Twice K) : Polynomial K →+* Twice K :=
  eval₂RingHom (C.comp C) p

/-- Peel off powers of the first coordinate. The remainder has no Y terms. -/
theorem factor (a b : Polynomial K) (ha : a ≠ 0) (c : K) (q : Twice K)
    (h : jac (first a b) q = C (C c)) :
    ∃ H r : Polynomial K,
      q = evalInner (first a b) H + C r ∧ -a*r.derivative = C c := by
  let p := first a b
  have hdeg : p.natDegree=1 := natDegree_linear ha
  have hpLC : p.leadingCoeff=a := by rw [leadingCoeff,hdeg]; simp [p, first]
  generalize hn : q.natDegree = n
  induction n using Nat.strong_induction_on generalizing q with
  | h n ih =>
    by_cases hn0 : n=0
    · obtain ⟨r,hr⟩ : ∃ r : Polynomial K, q=C r :=
        ⟨q.coeff 0, eq_C_of_natDegree_eq_zero (hn.trans hn0)⟩
      refine ⟨0,r,by simp [hr],?_⟩
      have he := congrArg (fun x : Twice K => x.coeff 0) h
      rw [jacCoeff, hr] at he
      simpa using he
    have hnpos : 0 < n := by omega
    have hqn : q.coeff n ≠ 0 := by
      rw [← hn, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (fun hq => hn0 (by simp [← hn,hq]))
    have hcoeff := congrArg (fun x : Twice K => x.coeff n) h
    rw [jacCoeff, coeff_C, if_neg hn0] at hcoeff
    rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n+1), mul_zero, add_zero] at hcoeff
    have hW : (q.coeff n).derivative*a^n = q.coeff n*(a^n).derivative := by
      rw [derivative_pow, Polynomial.C_eq_natCast]
      nth_rw 2 [show n = n-1+1 by omega]
      rw [pow_succ]
      linear_combination -a^(n-1)*hcoeff
    obtain ⟨s, hs⟩ := proportional hqn (pow_ne_zero n ha) hW
    let part : Twice K := C (C s)*p^n
    let rest : Twice K := q-part
    have hpartDeg : part.natDegree ≤ n := by
      apply (natDegree_C_mul_le (C s) (p^n)).trans
      simp [hdeg]
    have hpartCoef : part.coeff n = C s*a^n := by
      rw [show part = C (C s)*p^n by rfl, coeff_C_mul]
      have hh : (p^n).natDegree=n := by simp [hdeg]
      have hlead : (p^n).coeff n = (p^n).leadingCoeff := by
        rw [← coeff_natDegree, hh]
      rw [hlead, leadingCoeff_pow, hpLC]
    have hrest : rest.natDegree < n := by
      have hle : rest.natDegree ≤ n := by simpa using natDegree_sub_le_of_le hn.le hpartDeg
      by_contra! hbad
      have he : rest.natDegree=n := le_antisymm hle hbad
      have hz : rest.leadingCoeff=0 := by rw [leadingCoeff, he, show rest=q-part by rfl,
        coeff_sub, hpartCoef, hs, sub_self]
      have h0 := leadingCoeff_eq_zero.mp hz
      exact hn0 (by simpa [h0] using he.symm)
    obtain ⟨H,r,hr,hd⟩ := ih rest.natDegree hrest rest
      (by simpa only [rest,part,p,jac_sub_power] using h) rfl
    have hEval : evalInner (first a b) (C s*X^n) = part := by
      change eval₂ (C.comp C) p (C s*X^n) = _
      rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
      rfl
    refine ⟨H+C s*X^n,r,?_ ,hd⟩
    calc
      q = rest+part := (sub_add_cancel q part).symm
      _ = evalInner (first a b) H + C r + part := by rw [hr]
      _ = _ := by rw [map_add, hEval]; ring

/-- The coefficients of Y in the first coordinate and X in the final remainder
are nonzero field constants. -/
theorem triangular_form (a b : Polynomial K) (ha : a ≠ 0) (c : K) (hc : c ≠ 0)
    (q : Twice K) (h : jac (first a b) q = C (C c)) :
    ∃ a₀ s t : K, a₀ ≠ 0 ∧ s ≠ 0 ∧ a = C a₀ ∧ s = -c/a₀ ∧
      ∃ H : Polynomial K,
        q = evalInner (first a b) H + C (C s*X+C t) := by
  obtain ⟨H,r,hq,hr⟩ := factor a b ha c q h
  have hd : a*r.derivative = C (-c) := by
    rw [map_neg]
    linear_combination -hr
  have hdr : r.derivative ≠ 0 := by
    intro hzero
    apply hc
    have hz : C (-c) = 0 := by simpa [hzero] using hd.symm
    simpa using hz
  have hnat := congrArg natDegree hd
  rw [natDegree_mul ha hdr, natDegree_C] at hnat
  let a₀ := a.coeff 0
  have hA : a = C a₀ := eq_C_of_natDegree_eq_zero (by omega)
  have ha0 : a₀ ≠ 0 := by intro hz; exact ha (by simp [hA, hz])
  let s := -c/a₀
  have hs : s ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) ha0
  have hsa : C a₀ * C s = C (-c) := by
    rw [← map_mul]
    congr 1
    dsimp [s]
    rw [mul_comm, div_mul_cancel₀ _ ha0]
  rw [hA, ← hsa] at hd
  have hrd : r.derivative = C s := mul_left_cancel₀ (C_ne_zero.mpr ha0) hd
  have hconst : (r-C s*X).derivative=0 := by simp [hrd]
  have hrform := eq_C_of_derivative_eq_zero hconst
  let t := (r-C s*X).coeff 0
  have hR : r=C s*X+C t := by
    change r-C s*X = C t at hrform
    linear_combination hrform
  exact ⟨a₀,s,t,ha0,hs,hA,rfl,H,by rwa [hR] at hq⟩
section Evaluation
omit [CharZero K]
variable {S : Type*} [CommRing S] [Algebra K S]

private def forward (a s t : K) (b H : Polynomial K) (p : S × S) : S × S :=
  let P := algebraMap K S a * p.2 + aeval p.1 b
  (P, algebraMap K S s*p.1+algebraMap K S t+aeval P H)

private def inverse (a s t : K) (b H : Polynomial K) (p : S × S) : S × S :=
  let x := algebraMap K S s⁻¹*(p.2-algebraMap K S t-aeval p.1 H)
  (x, algebraMap K S a⁻¹*(p.1-aeval x b))

private theorem inverse_mul_coeff {a : K} (h : a ≠ 0) :
    algebraMap K S a⁻¹ * algebraMap K S a = 1 := by
  rw [← map_mul, inv_mul_cancel₀ h, map_one]

/-- The inverse identities hold in every commutative algebra over the field,
in particular when the inputs are the two formal polynomial variables. -/
theorem triangular_two_sided (a s t : K) (b H : Polynomial K) (ha : a ≠ 0) (hs : s ≠ 0) :
    Function.LeftInverse (inverse (S := S) a s t b H) (forward a s t b H) ∧
    Function.RightInverse (inverse (S := S) a s t b H) (forward a s t b H) := by
  have ha' := inverse_mul_coeff (S := S) ha
  have hs' := inverse_mul_coeff (S := S) hs
  constructor
  · rintro ⟨u,v⟩
    let P := algebraMap K S a * v + aeval u b
    have hr : algebraMap K S s⁻¹ *
        (algebraMap K S s*u+algebraMap K S t+aeval P H-algebraMap K S t-aeval P H) = u := by
      calc
        _ = (algebraMap K S s⁻¹*algebraMap K S s)*u := by ring
        _ = _ := by rw [hs', one_mul]
    change (algebraMap K S s⁻¹ *
      (algebraMap K S s*u+algebraMap K S t+aeval P H-algebraMap K S t-aeval P H),
      algebraMap K S a⁻¹ * (P-aeval (algebraMap K S s⁻¹ *
        (algebraMap K S s*u+algebraMap K S t+aeval P H-algebraMap K S t-aeval P H)) b)) = (u,v)
    rw [hr]
    congr 1
    calc
      _ = (algebraMap K S a⁻¹ * algebraMap K S a)*v := by dsimp [P]; ring
      _ = _ := by rw [ha', one_mul]
  · rintro ⟨P,Q⟩
    let u := algebraMap K S s⁻¹*(Q-algebraMap K S t-aeval P H)
    have hp : algebraMap K S a * (algebraMap K S a⁻¹*(P-aeval u b)) + aeval u b = P := by
      rw [← mul_assoc, mul_comm (algebraMap K S a), ha', one_mul, sub_add_cancel]
    change (algebraMap K S a * (algebraMap K S a⁻¹*(P-aeval u b)) + aeval u b,
      algebraMap K S s*u+algebraMap K S t+
        aeval (algebraMap K S a * (algebraMap K S a⁻¹*(P-aeval u b)) + aeval u b) H) = (P,Q)
    rw [hp]
    congr 1
    dsimp [u]
    rw [← mul_assoc, mul_comm (algebraMap K S s), hs', one_mul]
    ring
end Evaluation
section Transport
omit [CharZero K]

private def nested : MvPolynomial (Fin 2) K ≃ₐ[K] Twice K :=
  (MvPolynomial.finSuccEquiv K 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)))

private theorem nested_C (a : K) : nested (K := K) (MvPolynomial.C a) = C (C a) :=
  (nested (K := K)).commutes a

private theorem nested_Y : nested (K := K) (MvPolynomial.X 0) = X := by
  simp [nested, MvPolynomial.finSuccEquiv_X_zero]

private theorem nested_X : nested (K := K) (MvPolynomial.X 1) = C X := by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X (0 : Fin 1).succ)) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  change C (MvPolynomial.eval₂ C (fun _ : Fin 1 => X) (MvPolynomial.X 0)) = _
  rw [MvPolynomial.eval₂_X]

private theorem nested_deriv_inner (f : MvPolynomial (Fin 2) K) :
    nested (MvPolynomial.pderiv 1 f) = dx (nested f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [nested_C, dx_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hf, map_mul, dx_mul]
    fin_cases i <;> simp [nested_X, nested_Y, dx_X, dx_C]

private theorem nested_deriv_outer (f : MvPolynomial (Fin 2) K) :
    nested (MvPolynomial.pderiv 0 f) = (nested f).derivative := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [nested_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hf, map_mul, derivative_mul]
    fin_cases i <;> simp [nested_X, nested_Y]

/-- The two partial derivatives match the exact Jacobian used in the problem. -/
theorem nested_jacobian (F : MvPolynomial.RegularFunction K (Fin 2) (Fin 2)) :
    nested F.Jacobian.det = -jac (nested (F 0)) (nested (F 1)) := by
  rw [Matrix.det_fin_two]
  change nested (MvPolynomial.pderiv 0 (F 0) * MvPolynomial.pderiv 1 (F 1) -
    MvPolynomial.pderiv 0 (F 1) * MvPolynomial.pderiv 1 (F 0)) = _
  simp only [map_sub, map_mul, nested_deriv_inner, nested_deriv_outer, jac]
  ring
end Transport
omit [CharZero K] in
private theorem map_forward {S T : Type*} [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
    (f : S →ₐ[K] T) (a s t : K) (b H : Polynomial K) (p : S × S) :
    Prod.map f f (forward a s t b H p) = forward a s t b H (Prod.map f f p) := by
  simp only [forward, Prod.map, map_add, map_mul, AlgHom.commutes, ← aeval_algHom_apply]
omit [CharZero K] in
private theorem map_inverse {S T : Type*} [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
    (f : S →ₐ[K] T) (a s t : K) (b H : Polynomial K) (p : S × S) :
    Prod.map f f (inverse a s t b H p) = inverse a s t b H (Prod.map f f p) := by
  simp only [inverse, Prod.map, map_sub, map_mul, AlgHom.commutes, ← aeval_algHom_apply]
omit [CharZero K] in
private theorem aeval_inner (b : Polynomial K) : aeval (C X : Twice K) b = C b := by
  induction b using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | monomial n c =>
    rw [aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    rfl

/-- The exact two-sided polynomial inverse statement under the shape hypothesis on F₀.
The outer variable of nested polynomials is original coordinate 0. -/
theorem invert_of_linear_coordinate (F : MvPolynomial.RegularFunction K (Fin 2) (Fin 2))
    (a b : Polynomial K) (ha : a ≠ 0) (hshape : nested (F 0) = C a*X+C b)
    (c : K) (hc : c ≠ 0) (hJac : F.Jacobian.det = MvPolynomial.C c) :
    ∃ G : MvPolynomial.RegularFunction K (Fin 2) (Fin 2),
      G.comp F = MvPolynomial.RegularFunction.id K (Fin 2) ∧
      F.comp G = MvPolynomial.RegularFunction.id K (Fin 2) := by
  let B := MvPolynomial (Fin 2) K
  let Y : B := MvPolynomial.X 0
  let Z : B := MvPolynomial.X 1
  have h := nested_jacobian F
  rw [hJac, nested_C, hshape] at h
  have hneg : jac (first a b) (nested (F 1)) = C (C (-c)) := by
    change jac (C a*X+C b) (nested (F 1)) = _
    rw [map_neg, map_neg]
    linear_combination h
  obtain ⟨a₀,s,t,ha₀,hs,haeq,_,H,hF1⟩ :=
    triangular_form a b ha (-c) (neg_ne_zero.mpr hc) (nested (F 1)) hneg
  have h0 : nested (forward a₀ s t b H (Z,Y)).1 = first a b := by
    change nested (MvPolynomial.C a₀*MvPolynomial.X 0+aeval (MvPolynomial.X (1 : Fin 2) : B) b) = _
    rw [map_add, map_mul, nested_C, nested_Y, ← aeval_algHom_apply, nested_X, aeval_inner, first, haeq]
  have h1 : nested (forward a₀ s t b H (Z,Y)).2 = nested (F 1) := by
    change nested (MvPolynomial.C s*MvPolynomial.X 1+MvPolynomial.C t+
      aeval (forward a₀ s t b H (Z,Y)).1 H) = _
    rw [map_add, map_add, map_mul, nested_C, nested_X, nested_C, ← aeval_algHom_apply, h0, hF1]
    change C (C s)*C X+C (C t)+evalInner (first a b) H = _
    rw [map_add, map_mul]
    ring
  have hf : (F 0,F 1) = forward a₀ s t b H (Z,Y) :=
    Prod.ext (nested.injective (hshape.trans h0.symm)) (nested.injective h1.symm)
  let V := inverse a₀ s t b H (Y,Z)
  let G : MvPolynomial.RegularFunction K (Fin 2) (Fin 2) := ![V.2,V.1]
  have ⟨hLeft,hRight⟩ := triangular_two_sided (S := B) a₀ s t b H ha₀ hs
  refine ⟨G, ?_, ?_⟩
  · have hm := map_forward (MvPolynomial.bind₁ G) a₀ s t b H (Z,Y)
    rw [← hf] at hm
    simp only [Prod.map, Z, Y, MvPolynomial.bind₁_X_right] at hm
    change ((MvPolynomial.bind₁ G) (F 0),(MvPolynomial.bind₁ G) (F 1)) =
      forward a₀ s t b H (inverse a₀ s t b H (Y,Z)) at hm
    rw [hRight (Y,Z)] at hm
    funext i
    fin_cases i
    · exact congrArg Prod.fst hm
    · exact congrArg Prod.snd hm
  · have hm := map_inverse (MvPolynomial.bind₁ F) a₀ s t b H (Y,Z)
    simp only [Prod.map, Y, Z, MvPolynomial.bind₁_X_right] at hm
    rw [hf, hLeft (Z,Y)] at hm
    funext i
    fin_cases i
    · exact congrArg Prod.snd hm
    · exact congrArg Prod.fst hm
section DegreeBound

private abbrev Plane (K : Type*) [CommRing K] := MvPolynomial.RegularFunction K (Fin 2) (Fin 2)
omit [CharZero K] in
private theorem comp_assoc (F G H : Plane K) : (F.comp G).comp H = F.comp (G.comp H) := by
  funext i
  exact (MvPolynomial.bind₁_bind₁ G F (H i)).symm
omit [CharZero K] in
private theorem comp_id (F : Plane K) : F.comp (MvPolynomial.RegularFunction.id K (Fin 2)) = F := by
  funext i
  exact MvPolynomial.bind₁_X_right F i
omit [CharZero K] in
private theorem id_comp (F : Plane K) : (MvPolynomial.RegularFunction.id K (Fin 2)).comp F = F := by
  funext i
  change MvPolynomial.bind₁ MvPolynomial.X (F i) = F i
  rw [MvPolynomial.bind₁_X_left, AlgHom.id_apply]

/-- The result includes the degree-zero case: then the other component is linear
in the outer variable and the exact degree-one theorem applies after swapping outputs. -/
theorem invert_of_outer_degree_le_one (F : Plane K) (hdeg : (nested (F 0)).natDegree ≤ 1)
    (c : K) (hc : c ≠ 0) (hJac : F.Jacobian.det = MvPolynomial.C c) :
    ∃ G : Plane K, G.comp F = MvPolynomial.RegularFunction.id K (Fin 2) ∧
      F.comp G = MvPolynomial.RegularFunction.id K (Fin 2) := by
  obtain ⟨a,b,hform⟩ := exists_eq_X_add_C_of_natDegree_le_one hdeg
  by_cases ha : a = 0
  swap
  · exact invert_of_linear_coordinate F a b ha hform c hc hJac
  have hP : nested (F 0) = C b := by simpa [ha] using hform
  have h := nested_jacobian F
  rw [hJac,nested_C,hP] at h
  have hprod : C b.derivative * (nested (F 1)).derivative = C (C (-c)) := by
    simp only [jac, dx_C, derivative_C, zero_mul, sub_zero, map_neg] at h ⊢
    linear_combination h
  have hC : C (C (-c)) ≠ (0 : Twice K) := by simpa [C_eq_zero] using hc
  have hmul : C b.derivative * (nested (F 1)).derivative ≠ 0 := hprod.trans_ne hC
  have hd := congrArg natDegree hprod
  rw [natDegree_mul (left_ne_zero_of_mul hmul) (right_ne_zero_of_mul hmul), natDegree_C,
    natDegree_C, natDegree_derivative] at hd
  have hdeg' : (nested (F 1)).natDegree ≤ 1 := by omega
  obtain ⟨a',b',hform'⟩ := exists_eq_X_add_C_of_natDegree_le_one hdeg'
  have ha' : a' ≠ 0 := by
    intro hz
    have hzero : (nested (F 1)).derivative = 0 := by simp [hform', hz]
    exact hmul (by rw [hzero, mul_zero])
  let W : Plane K := ![MvPolynomial.X 1, MvPolynomial.X 0]
  let F' := F.comp W
  have h0 : F' 0 = F 1 := MvPolynomial.bind₁_X_right F 1
  have h1 : F' 1 = F 0 := MvPolynomial.bind₁_X_right F 0
  have hJac' : F'.Jacobian.det = MvPolynomial.C (-c) := by
    rw [map_neg, ← hJac, Matrix.det_fin_two, Matrix.det_fin_two]
    change MvPolynomial.pderiv 0 (F' 0) * MvPolynomial.pderiv 1 (F' 1) -
      MvPolynomial.pderiv 0 (F' 1) * MvPolynomial.pderiv 1 (F' 0) = _
    rw [h0,h1]
    change _ = -(MvPolynomial.pderiv 0 (F 0) * MvPolynomial.pderiv 1 (F 1) -
      MvPolynomial.pderiv 0 (F 1) * MvPolynomial.pderiv 1 (F 0))
    ring
  obtain ⟨G',hGL,hGR⟩ := invert_of_linear_coordinate F' a' b' ha' (by rwa [h0])
    (-c) (neg_ne_zero.mpr hc) hJac'
  let I := MvPolynomial.RegularFunction.id K (Fin 2)
  have hWW : W.comp W = I := by
    funext i
    fin_cases i
    · exact MvPolynomial.bind₁_X_right W 1
    · exact MvPolynomial.bind₁_X_right W 0
  have hG'F : G'.comp F = W := by
    calc
      _ = (G'.comp F).comp I := (comp_id _).symm
      _ = ((G'.comp F).comp W).comp W := by
        rw [← hWW]
        exact (comp_assoc (G'.comp F) W W).symm
      _ = (G'.comp F').comp W := congrArg (fun A => A.comp W) (comp_assoc G' F W)
      _ = I.comp W := by rw [hGL]
      _ = _ := id_comp _
  refine ⟨W.comp G', ?_, ?_⟩
  · rw [comp_assoc, hG'F, hWW]
  · rw [← comp_assoc]
    exact hGR
end DegreeBound

/-- The highest outer-degree coefficient of a constant Jacobian gives
a weighted derivative identity for the two leading coefficients. -/
theorem leading_relation (p q : Twice K) (c : K)
    (hp : 0 < p.natDegree) (hq : 0 < q.natDegree) (hj : jac p q = C (C c)) :
    (q.natDegree : Polynomial K)*p.leadingCoeff.derivative*q.leadingCoeff =
      (p.natDegree : Polynomial K)*p.leadingCoeff*q.leadingCoeff.derivative := by
  have dx_bound (r : Twice K) : (dx r).natDegree ≤ r.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [dx_coeff, coeff_eq_zero_of_natDegree_lt hj, derivative_zero]
  have he := congrArg (fun r : Twice K => r.coeff (p.natDegree+q.natDegree-1)) hj
  have heq₁ : p.natDegree+q.natDegree-1 = p.natDegree+(q.natDegree-1) := by omega
  have heq₂ : p.natDegree+q.natDegree-1 = (p.natDegree-1)+q.natDegree := by omega
  have h₁ := coeff_mul_add_eq_of_natDegree_le (dx_bound p) (natDegree_derivative_le q)
  have h₂ := coeff_mul_add_eq_of_natDegree_le (natDegree_derivative_le p) (dx_bound q)
  rw [jac, coeff_sub, coeff_C, if_neg (by omega)] at he
  rw [heq₁, h₁, ← heq₁, heq₂, h₂] at he
  simp only [dx_coeff, coeff_derivative, Nat.sub_add_cancel hp, Nat.sub_add_cancel hq,
    coeff_natDegree] at he
  have ep : ((p.natDegree-1 : ℕ) : Polynomial K)+1 = (p.natDegree : Polynomial K) := by
    exact_mod_cast Nat.sub_add_cancel hp
  have eq : ((q.natDegree-1 : ℕ) : Polynomial K)+1 = (q.natDegree : Polynomial K) := by
    exact_mod_cast Nat.sub_add_cancel hq
  rw [ep,eq] at he
  linear_combination he

/-- If one positive outer degree divides the other, subtracting a scalar power
strictly lowers the latter degree while retaining the constant Jacobian. -/
theorem cancel_divisible_outer_degree (p q : Twice K) (c : K)
    (hp : 0 < p.natDegree) (hq : 0 < q.natDegree) (d : ℕ)
    (hd : q.natDegree = p.natDegree*d) (hj : jac p q = C (C c)) :
    ∃ s : K, (q-C (C s)*p^d).natDegree < q.natDegree ∧
      jac p (q-C (C s)*p^d) = C (C c) := by
  have hdpos : 0 < d := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hd; omega)
  let a := p.leadingCoeff
  let b := q.leadingCoeff
  have hrel := leading_relation p q c hp hq hj
  change (q.natDegree : Polynomial K)*a.derivative*b =
    (p.natDegree : Polynomial K)*a*b.derivative at hrel
  rw [hd, Nat.cast_mul] at hrel
  have hc : (p.natDegree : Polynomial K) ≠ 0 := by
    exact_mod_cast hp.ne'
  have hdiff : b.derivative*a = (d : Polynomial K)*a.derivative*b := by
    apply mul_left_cancel₀ hc
    linear_combination -hrel
  have hW : b.derivative*a^d = b*(a^d).derivative := by
    rw [derivative_pow, C_eq_natCast]
    have haPow : a^d = a^(d-1)*a := by
      conv_lhs => rw [show d=d-1+1 by omega]
      rw [pow_succ]
    rw [haPow]
    linear_combination a^(d-1)*hdiff
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hp)
  have hb : b ≠ 0 := leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hq)
  obtain ⟨s,hs⟩ := proportional hb (pow_ne_zero d ha) hW
  refine ⟨s,?_,by rw [jac_sub_power, hj]⟩
  let part : Twice K := C (C s)*p^d
  let rest : Twice K := q-part
  change rest.natDegree < q.natDegree
  have hdeg : (p^d).natDegree=q.natDegree := by rw [natDegree_pow, hd, mul_comm]
  have hpart : part.natDegree ≤ q.natDegree := (natDegree_C_mul_le _ _).trans hdeg.le
  have hbound : rest.natDegree ≤ q.natDegree :=
    (natDegree_sub_le q part).trans (max_le le_rfl hpart)
  by_contra! hbad
  have heq := le_antisymm hbound hbad
  have hzero : rest.leadingCoeff = 0 := by
    rw [leadingCoeff, heq, show rest = q-part by rfl, show part = C (C s)*p^d by rfl,
      coeff_sub, coeff_natDegree, coeff_C_mul, ← hdeg, coeff_natDegree, leadingCoeff_pow]
    exact sub_eq_zero.mpr hs
  have hz := leadingCoeff_eq_zero.mp hzero
  simpa [hz, hq.ne'] using heq.symm
end
end LinearCoordinate
open Polynomial
noncomputable section
universe w

/-- Split off the common factor. Neither primitive coordinate can be one. -/
lemma split_degrees {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h : ¬ n ∣ m) (h' : ¬ m ∣ n) :
    ∃ r s t : ℕ, 1 < r ∧ 1 < s ∧ Nat.Coprime r s ∧ 0 < t ∧ n = r*t ∧ m = s*t := by
  let t := Nat.gcd n m
  have ht : 0 < t := Nat.gcd_pos_of_pos_left m hn
  have hn' : n = n/t*t := (Nat.div_mul_cancel (Nat.gcd_dvd_left n m)).symm
  have hm' : m = m/t*t := (Nat.div_mul_cancel (Nat.gcd_dvd_right n m)).symm
  have aux {a b u : ℕ} (ha : 0 < a) (e : a = u*t) (htb : t ∣ b)
      (hab : ¬ a ∣ b) : 1 < u := by
    by_contra! hu
    rcases (show u = 0 ∨ u = 1 by omega) with hu|hu
    · rw [hu,zero_mul] at e
      omega
    rw [hu,one_mul] at e
    exact hab (e.symm ▸ htb)
  exact ⟨n/t,m/t,t,aux hn hn' (Nat.gcd_dvd_right n m) h,
    aux hm hm' (Nat.gcd_dvd_left n m) h',Nat.coprime_div_gcd_div_gcd ht,ht,hn',hm'⟩
section
variable {K : Type*} [Field K] [CharZero K]

/-- Read the highest coefficient of the logarithmic derivative identity. -/
lemma degree_relation {p q : K[X]} {n m : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : (m : K[X])*p.derivative*q = (n : K[X])*p*q.derivative) :
    m*p.natDegree = n*q.natDegree := by
  have he (u : K[X]) (i : ℕ) : (X*u.derivative).coeff i = u.coeff i * i := by
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul,coeff_derivative]; push_cast; ring
  have hl (u : K[X]) : (X*u.derivative).natDegree ≤ u.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [he,coeff_eq_zero_of_natDegree_lt hi,zero_mul]
  have hs : C (m : K) * (X*p.derivative*q) = C (n : K) * (p*(X*q.derivative)) := by
    rw [C_eq_natCast,C_eq_natCast]
    linear_combination X * h
  have ht := congrArg (fun u : K[X] => u.coeff (p.natDegree+q.natDegree)) hs
  rw [coeff_C_mul,coeff_C_mul,coeff_mul_add_eq_of_natDegree_le (hl p) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (hl q),he,he,coeff_natDegree,coeff_natDegree] at ht
  suffices (m : K)*p.natDegree = (n : K)*q.natDegree by exact_mod_cast this
  apply mul_right_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hp)
                                      (leadingCoeff_ne_zero.mpr hq))
  linear_combination ht
end

namespace PlaneFaces
open Polynomial
noncomputable section

abbrev Plane (K : Type*) [Field K] := Polynomial (Polynomial K)
variable {K : Type*} [Field K]

/-- The coefficient at the first possible nonzero place in a product. -/
lemma first_term {a b : K[X]} {i j : ℕ} (ha : ∀ k < i, a.coeff k = 0)
    (hb : ∀ k < j, b.coeff k = 0) :
    (a*b).coeff (i+j) = a.coeff i * b.coeff j := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (i,j) (by simp)]
  rintro ⟨k,l⟩ hk hne
  have hkl : k+l = i+j := by simpa using hk
  change a.coeff k * b.coeff l = 0
  by_cases h : k < i
  · rw [ha k h,zero_mul]
  have h' : l < j := by
    by_contra! hh
    exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
  rw [hb l h',mul_zero]

lemma euler_coeff (f : K[X]) (i : ℕ) :
    (X*f.derivative).coeff i = f.coeff i * (i : K) := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

/-- Logarithmic derivative equality detects orders of vanishing even
when the two polynomials have very different degrees. -/
theorem order_ratio [CharZero K] {f g : K[X]} {n m : ℕ} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : (m : K[X]) * f.derivative * g = (n : K[X]) * f * g.derivative) :
    m * f.natTrailingDegree = n * g.natTrailingDegree := by
  have e : C (m : K) * (X*f.derivative*g) = C (n : K) * (f*(X*g.derivative)) := by
    rw [C_eq_natCast,C_eq_natCast]
    linear_combination X*h
  have hf' (i) (hi : i < f.natTrailingDegree) : (X*f.derivative).coeff i = 0 := by
    rw [euler_coeff,coeff_eq_zero_of_lt_natTrailingDegree hi,zero_mul]
  have hg' (i) (hi : i < g.natTrailingDegree) : (X*g.derivative).coeff i = 0 := by
    rw [euler_coeff,coeff_eq_zero_of_lt_natTrailingDegree hi,zero_mul]
  have t := congrArg (fun r : K[X] => r.coeff (f.natTrailingDegree + g.natTrailingDegree)) e
  rw [coeff_C_mul,coeff_C_mul,
    first_term hf' (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h),
    first_term (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h) hg',
    euler_coeff, euler_coeff] at t
  have z : f.coeff f.natTrailingDegree * g.coeff g.natTrailingDegree ≠ 0 :=
    mul_ne_zero (coeff_natTrailingDegree_ne_zero.mpr hf)
      (coeff_natTrailingDegree_ne_zero.mpr hg)
  suffices (m : K) * f.natTrailingDegree = (n : K) * g.natTrailingDegree by
    exact_mod_cast this
  apply mul_right_cancel₀ z
  linear_combination t

lemma next_taylor {R : Type*} [CommRing R] {f : R[X]} {n : ℕ}
    (hn : 0 < n) (hd : f.natDegree = n) (a : R) :
    (taylor a f).coeff (n-1) = f.coeff (n-1) + n * f.leadingCoeff * a := by
  have hh : hasseDeriv (n-1) f =
      C (f.coeff (n-1)) + C (n * f.leadingCoeff) * X := by
    ext i
    rw [hasseDeriv_coeff, coeff_add]
    rcases i with _|_|i
    · simp
    · rw [show 1+(n-1) = n by omega, ← Nat.choose_symm (by omega : n-1 ≤ n),
        show n-(n-1) = 1 by omega, ← hd]
      simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i+2+(n-1))]
      simp
  rw [taylor_coeff,hh,eval_add,eval_C,eval_mul,eval_C,eval_X]

lemma deriv_taylor {R : Type*} [CommRing R] (a : R) (p : R[X]) :
    (taylor a p).derivative = taylor a p.derivative := by
  simp [taylor_apply,derivative_comp]

def cell (i j : ℕ) (c : K) : Plane K := monomial i (monomial j c)

def wt (a b : ℚ) (i j : ℕ) : ℚ := a * i + b * j

def Below (a b d : ℚ) (f : Plane K) : Prop :=
  ∀ i j : ℕ, (f.coeff i).coeff j ≠ 0 → wt a b i j ≤ d
variable {a b d e : ℚ} {f g : Plane K}

lemma Below.zero (a b d : ℚ) : Below a b d (0 : Plane K) := by
  intro i j h
  simp at h

lemma Below.add (hf : Below a b d f) (hg : Below a b d g) : Below a b d (f+g) := by
  intro i j h
  rw [coeff_add,coeff_add] at h
  by_cases he : (f.coeff i).coeff j = 0
  · rw [he,zero_add] at h
    exact hg i j h
  exact hf i j he

lemma Below.atom (i j : ℕ) (c : K) (hw : wt a b i j ≤ d) :
    Below a b d (PlaneFaces.cell i j c) := by
  intro k l h
  rw [PlaneFaces.cell,coeff_monomial] at h
  split_ifs at h with e
  · subst k
    rw [coeff_monomial] at h
    split_ifs at h with e'
    · subst l
      exact hw
    exact (h rfl).elim
  simp at h

lemma Below.induction {P : Plane K → Prop} (hf : Below a b d f)
    (zero : P 0) (add : ∀ p q, Below a b d p → Below a b d q → P p → P q → P (p+q))
    (term : ∀ i j c, wt a b i j ≤ d → P (cell i j c)) : P f := by
  have sums {I : Type} (s : Finset I) (g : I → Plane K)
      (h : ∀ i ∈ s, Below a b d (g i) ∧ P (g i)) :
      Below a b d (∑ i ∈ s, g i) ∧ P (∑ i ∈ s, g i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using And.intro (Below.zero a b d) zero
    | insert i s hn ih =>
      obtain ⟨hi,pi⟩ := h i (Finset.mem_insert_self _ _)
      obtain ⟨hs,ps⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
      rw [Finset.sum_insert hn]
      exact ⟨hi.add hs,add _ _ hi hs pi ps⟩
  have hsum : ∑ i ∈ f.support, monomial i (f.coeff i) = f := sum_monomial_eq _
  rw [← hsum]
  refine (sums _ _ ?_).2
  intro i _
  have hrow : ∑ j ∈ (f.coeff i).support, cell i j ((f.coeff i).coeff j) =
      monomial i (f.coeff i) := by
    unfold cell
    rw [← map_sum]
    exact congrArg (monomial i) (sum_monomial_eq (f.coeff i))
  rw [← hrow]
  apply sums
  intro j hj
  have hb := hf i j (mem_support_iff.mp hj)
  exact ⟨Below.atom i j _ hb,term i j _ hb⟩

def face (a b d : ℚ) (f : Plane K) : K[X] :=
  f.sum fun i r => r.sum fun j v => if wt a b i j = d then monomial i v else 0

lemma face_zero (a b d : ℚ) : face a b d (0 : Plane K) = 0 := by simp [face]

lemma face_add (f g : Plane K) : face a b d (f+g) = face a b d f + face a b d g := by
  unfold face
  refine sum_add_index _ _ _ (by simp) ?_
  intro i r s
  refine sum_add_index _ _ _ (by simp) ?_
  intro j u v
  split <;> simp

lemma face_cell (i j : ℕ) (c : K) :
    face a b d (cell i j c) = if wt a b i j = d then monomial i c else 0 := by
  simp [face,cell]

lemma cell_mul (i j k l : ℕ) (c h : K) :
    cell i j c * cell k l h = cell (i+k) (j+l) (c*h) := by
  simp only [cell,monomial_mul_monomial]

lemma Below.mul_face (hf : Below a b d f) (hg : Below a b e g) :
    face a b (d+e) (f*g) = face a b d f * face a b e g := by
  refine hf.induction (P := fun p =>
    face a b (d+e) (p*g) = face a b d p * face a b e g) ?_ ?_ ?_
  · simp [face_zero]
  · intro p q _ _ hp hq
    rw [add_mul,face_add,face_add,add_mul,hp,hq]
  · intro i j c hc
    refine hg.induction (P := fun p =>
      face a b (d+e) (cell i j c*p) = face a b d (cell i j c) * face a b e p) ?_ ?_ ?_
    · simp [face_zero]
    · intro p q _ _ hp hq
      rw [mul_add,face_add,face_add,mul_add,hp,hq]
    · intro k l u hu
      rw [cell_mul,face_cell,face_cell,face_cell]
      have hwt : wt a b (i+k) (j+l) = wt a b i j + wt a b k l := by
        unfold wt
        push_cast
        ring
      simp only [hwt, show wt a b i j + wt a b k l = d+e ↔
          wt a b i j = d ∧ wt a b k l = e from
        ⟨fun hh => ⟨by linarith,by linarith⟩,fun ⟨h,h'⟩ => by rw [h,h']⟩]
      by_cases h : wt a b i j = d <;> by_cases h' : wt a b k l = e <;>
        simp [h,h',monomial_mul_monomial]

lemma face_sub (f g : Plane K) :
    face a b d (f-g) = face a b d f - face a b d g := by
  rw [eq_sub_iff_add_eq,← face_add,sub_add_cancel]

lemma face_constant (c : K) (h : 0 < d) : face a b d (C (C c)) = 0 := by
  simp [face,wt,h.ne]

lemma Below.dx (hf : Below a b d f) : Below a b (d-a) f.derivative := by
  intro i j h
  rw [coeff_derivative,← Nat.cast_succ,← C_eq_natCast,coeff_mul_C] at h
  have hi := hf (i+1) j (left_ne_zero_of_mul h)
  unfold wt at *
  push_cast at hi
  linarith

def dy : Derivation K (Plane K) (Plane K) :=
  PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs

lemma dy_coeff (f : Plane K) (i : ℕ) :
    (dy f).coeff i = (f.coeff i).derivative := rfl

lemma Below.dy_bound (hf : Below a b d f) : Below a b (d-b) (dy f) := by
  intro i j h
  rw [dy_coeff,coeff_derivative] at h
  have hi := hf i (j+1) (left_ne_zero_of_mul h)
  unfold wt at *
  push_cast at hi
  linarith

lemma cell_dx (i j : ℕ) (v : K) :
    (cell i j v).derivative = cell (i-1) j (v*i) := by
  rw [cell,derivative_monomial,← C_eq_natCast,monomial_mul_C]
  rfl

lemma cell_dy (i j : ℕ) (v : K) :
    dy (cell i j v) = cell i (j-1) (v*j) := by
  ext k : 1
  rw [dy_coeff,cell,cell,coeff_monomial,coeff_monomial]
  split <;> simp [derivative_monomial]

lemma Below.face_dx (hf : Below a b d f) :
    face a b (d-a) f.derivative = (face a b d f).derivative := by
  refine hf.induction (P := fun p =>
    face a b (d-a) p.derivative = (face a b d p).derivative) ?_ ?_ ?_
  · simp [face_zero]
  · intro p q _ _ hp hq
    rw [map_add,face_add,face_add,map_add,hp,hq]
  intro i j v _
  rw [cell_dx,face_cell,face_cell]
  cases i with
  | zero => split_ifs <;> simp
  | succ i =>
    have he : wt a b (i.succ-1) j = d-a ↔ wt a b (i+1) j = d := by
      simp only [wt,Nat.succ_sub_one,Nat.cast_succ]
      constructor <;> intro h <;> linarith
    simp only [he]
    split <;> simp

lemma Below.euler [CharZero K] (hf : Below a b d f) :
    C (b : K) * face a b (d-b) (dy f) =
      C (d : K) * face a b d f - C (a : K)*X*(face a b d f).derivative := by
  refine hf.induction (P := fun p => C (b : K) * face a b (d-b) (dy p) =
    C (d : K) * face a b d p - C (a : K)*X*(face a b d p).derivative) ?_ ?_ ?_
  · simp [face_zero]
  · intro p q _ _ hp hq
    rw [map_add,face_add,face_add,map_add,mul_add,hp,hq]
    ring
  intro i j v hj
  rw [cell_dy,face_cell,face_cell]
  have hh : monomial i (v*j) = (j : K[X])*monomial i v := by
    rw [← C_eq_natCast,C_mul_monomial,mul_comm]
  have h₀ : X * (monomial i v).derivative = (i : K[X]) * monomial i v := by
    ext k
    rw [euler_coeff,← C_eq_natCast,coeff_C_mul,coeff_monomial]
    split_ifs with he
    · subst k
      ring
    simp
  rw [hh]
  by_cases h : wt a b i j = d
  · have hcast : C (d : K) = C (a : K)*i + C (b : K)*j := by
      rw [← h,wt]
      push_cast
      simp
    simp only [if_pos h,mul_assoc (C (a : K)) X,h₀]
    cases j with
    | zero => simp [hcast,mul_assoc]
    | succ j =>
      have hj' : wt a b i (j.succ-1) = d-b := by
        simp only [wt,Nat.succ_sub_one,Nat.cast_succ] at h ⊢
        linarith
      rw [if_pos hj',hcast]
      ring
  simp only [if_neg h,map_zero,mul_zero,sub_zero]
  cases j with
  | zero => simp
  | succ j =>
    have hj' : wt a b i (j.succ-1) ≠ d-b := by
      simp only [wt,Nat.succ_sub_one,Nat.cast_succ] at hj h ⊢
      intro he
      apply h
      linarith
    rw [if_neg hj',mul_zero]

/-- Sign convention of the reduction, with the outer variable written first. -/
def jac (f g : Plane K) := dy f*g.derivative - f.derivative*dy g

lemma face_relation [CharZero K] {c : K} {u : ℚ} {n m : ℕ}
    (hu : 0 < u) (hd : a+b < (n : ℚ)*u + m*u)
    (hf : Below a b ((n : ℚ)*u) f) (hg : Below a b ((m : ℚ)*u) g)
    (h : jac f g = C (C c)) :
    (m : K[X]) * (face a b (n*u) f).derivative * face a b (m*u) g =
      (n : K[X]) * face a b (n*u) f * (face a b (m*u) g).derivative := by
  have hz : face a b ((n*u-b)+(m*u-a)) (jac f g) = 0 := by
    rw [h,face_constant _ (by linarith)]
  rw [jac,face_sub,hf.dy_bound.mul_face hg.dx,
    show (n*u-b)+(m*u-a) = (n*u-a)+(m*u-b) by ring,
    hf.dx.mul_face hg.dy_bound,hf.face_dx,hg.face_dx] at hz
  have hn := hf.euler
  have hm := hg.euler
  have cast (j : ℕ) : C ((↑((j : ℚ)*u)) : K) = j * C (u : K) := by
    simp
  rw [cast] at hn hm
  have hu' : C (u : K) ≠ 0 := C_ne_zero.mpr (by exact_mod_cast hu.ne')
  apply mul_left_cancel₀ hu'
  linear_combination (face a b (m*u) g).derivative * hn -
    (face a b (n*u) f).derivative * hm - C (b : K) * hz

lemma Below.face_coeff (hf : Below a b d f) (hb : b ≠ 0) {i j : ℕ}
    (h : wt a b i j = d) : (face a b d f).coeff i = (f.coeff i).coeff j := by
  refine hf.induction (P := fun p =>
    (face a b d p).coeff i = (p.coeff i).coeff j) ?_ ?_ ?_
  · simp [face_zero]
  · intro p q _ _ hp hq
    rw [face_add,coeff_add,coeff_add,coeff_add,hp,hq]
  intro k l v _
  rw [face_cell, cell, coeff_monomial]
  by_cases e : k = i
  · subst k
    have he : wt a b i l = d ↔ l = j := by
      rw [← h,wt,wt,add_right_inj,mul_right_inj' hb,Nat.cast_inj]
    simp only [he,if_true,coeff_monomial]
    split <;> simp
  split <;> simp [coeff_monomial,e]

lemma Below.of_face_coeff (hf : Below a b d f) (hb : b ≠ 0) {i : ℕ}
    (h : (face a b d f).coeff i ≠ 0) :
    ∃ j, wt a b i j = d ∧ (f.coeff i).coeff j ≠ 0 := by
  suffices hw : ∃ j, wt a b i j = d by
    obtain ⟨j, hj⟩ := hw
    exact ⟨j,hj,by rwa [hf.face_coeff hb hj] at h⟩
  by_contra! he
  apply h
  refine hf.induction (P := fun p => (face a b d p).coeff i = 0) ?_ ?_ ?_
  · simp [face_zero]
  · intro p q _ _ hp hq
    rw [face_add,coeff_add,hp,hq,add_zero]
  intro k l v _
  rw [face_cell]
  by_cases h' : k = i
  · subst k
    rw [if_neg (he l),coeff_zero]
  split <;> simp [coeff_monomial,h']

lemma positive_order {p : K[X]} (hp : p ≠ 0) (h : p.coeff 0 = 0) :
    0 < p.natTrailingDegree := by
  by_contra! h'
  apply coeff_natTrailingDegree_ne_zero.mpr hp
  rwa [Nat.eq_zero_of_le_zero h']

lemma origin {c : K} (hc : c ≠ 0) (h : jac f g = C (C c)) :
    ((f.coeff 1).coeff 0 ≠ 0 ∨ (g.coeff 1).coeff 0 ≠ 0) ∧
    ((f.coeff 0).coeff 1 ≠ 0 ∨ (g.coeff 0).coeff 1 ≠ 0) := by
  have he := congrArg (fun p : Plane K => (p.coeff 0).coeff 0) h
  simp [jac,dy_coeff,coeff_derivative] at he
  constructor <;> by_contra! hh <;> apply hc <;> rw [← he,hh.1,hh.2] <;> ring

def sites (f : Plane K) : Finset (ℕ × ℕ) :=
  f.support.biUnion fun i => (f.coeff i).support.image (fun j => (i,j))

lemma mem_sites {i j : ℕ} : (i,j) ∈ sites f ↔ (f.coeff i).coeff j ≠ 0 := by
  simp only [sites,Finset.mem_biUnion,Finset.mem_image,Prod.mk.injEq,mem_support_iff]
  constructor
  · rintro ⟨k,_,l,h,rfl,rfl⟩
    exact h
  · intro h
    have hi : f.coeff i ≠ 0 := by
      intro he
      simp [he] at h
    exact ⟨i,hi,j,h,rfl,rfl⟩

lemma Below.mono (hf : Below a b d f) (h : d ≤ e) : Below a b e f :=
  fun i j hij => (hf i j hij).trans h

lemma Below.sub (hf : Below a b d f) (hg : Below a b d g) : Below a b d (f-g) := by
  intro i j h
  rw [coeff_sub,coeff_sub] at h
  by_cases he : (f.coeff i).coeff j = 0
  · rw [he,zero_sub,neg_ne_zero] at h
    exact hg i j h
  exact hf i j he

lemma Below.mul (hf : Below a b d f) (hg : Below a b e g) : Below a b (d+e) (f*g) := by
  refine hf.induction (P := fun p => Below a b (d+e) (p*g)) ?_ ?_ ?_
  · rw [zero_mul]; exact Below.zero _ _ _
  · intro p q _ _ hp hq
    rw [add_mul]
    exact hp.add hq
  intro i j c hc
  refine hg.induction (P := fun p => Below a b (d+e) (cell i j c*p)) ?_ ?_ ?_
  · rw [mul_zero]; exact Below.zero _ _ _
  · intro p q _ _ hp hq
    rw [mul_add]
    exact hp.add hq
  intro k l v hv
  rw [cell_mul]
  apply Below.atom
  unfold wt at *
  push_cast
  linarith

lemma Below.scalar (a b : ℚ) (v : K) : Below a b 0 (C (C v)) := by
  simpa [cell] using Below.atom (a := a) (b := b) (d := 0) 0 0 v (by simp [wt])

lemma Below.pow (hf : Below a b d f) (n : ℕ) : Below a b (n*d) (f^n) := by
  induction n with
  | zero => simpa using Below.scalar a b (1 : K)
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hf

lemma Below.bracket (hf : Below a b d f) (hg : Below a b e g) :
    Below a b (d+e-(a+b)) (jac f g) := by
  exact ((hf.dy_bound.mul hg.dx).mono (by linarith)).sub
    ((hf.dx.mul hg.dy_bound).mono (by linarith))

lemma top_exists (a b : ℚ) (f : Plane K) (hf : f ≠ 0) :
    ∃ d : ℚ, Below a b d f ∧ ∃ i j : ℕ, wt a b i j = d ∧ (f.coeff i).coeff j ≠ 0 := by
  have hs : (sites f).Nonempty := by
    obtain ⟨i,hi⟩ := (support_nonempty.mpr hf)
    obtain ⟨j,hj⟩ := support_nonempty.mpr (mem_support_iff.mp hi)
    exact ⟨(i,j),mem_sites.mpr (mem_support_iff.mp hj)⟩
  obtain ⟨⟨i,j⟩,h,hmax⟩ := (sites f).exists_max_image (fun p => wt a b p.1 p.2) hs
  exact ⟨wt a b i j,fun k l hkl => hmax (k,l) (mem_sites.mpr hkl),i,j,rfl,mem_sites.mp h⟩

structure Lead (a b d : ℚ) (f : Plane K) : Prop where
  bound : Below a b d f
  nz : face a b d f ≠ 0

lemma Below.lead (hf : Below a b d f) (hb : b ≠ 0)
    {i j : ℕ} (hw : wt a b i j = d) (h : (f.coeff i).coeff j ≠ 0) :
    Lead a b d f := by
  refine ⟨hf,fun he => h ?_⟩
  rw [← hf.face_coeff hb hw,he,coeff_zero]

lemma lead_exists (a : ℚ) (hb : b ≠ 0) (hf : f ≠ 0) : ∃ d, Lead a b d f := by
  obtain ⟨d,hd,i,j,hw,h⟩ := top_exists a b f hf
  exact ⟨d,hd.lead hb hw h⟩

lemma Lead.upper (hf : Lead a b d f) (hb : b ≠ 0) :
    ∃ j : ℕ, wt a b (face a b d f).natDegree j = d ∧
      (f.coeff (face a b d f).natDegree).coeff j ≠ 0 := by
  apply hf.bound.of_face_coeff hb
  rw [coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hf.nz

lemma Lead.lower (hf : Lead a b d f) (hb : b ≠ 0) :
    ∃ j : ℕ, wt a b (face a b d f).natTrailingDegree j = d ∧
      (f.coeff (face a b d f).natTrailingDegree).coeff j ≠ 0 :=
  hf.bound.of_face_coeff hb (coeff_natTrailingDegree_ne_zero.mpr hf.nz)

lemma Lead.ne (hf : Lead a b d f) : f ≠ 0 := by
  rintro rfl
  exact hf.nz (face_zero _ _ _)
variable [CharZero K]

def bracketForm (d e : ℚ) (p q : K[X]) : K[X] :=
  C (d : K)*p*q.derivative - C (e : K)*p.derivative*q

lemma face_jac (hf : Below a b d f) (hg : Below a b e g) :
    C (b : K)*face a b (d+e-(a+b)) (jac f g) =
    bracketForm d e (face a b d f) (face a b e g) := by
  rw [jac,face_sub,show d+e-(a+b) = (d-b)+(e-a) by ring,
    hf.dy_bound.mul_face hg.dx,show (d-b)+(e-a) = (d-a)+(e-b) by ring,
    hf.dx.mul_face hg.dy_bound,hf.face_dx,hg.face_dx,bracketForm]
  linear_combination (face a b e g).derivative * hf.euler -
    (face a b d f).derivative * hg.euler

lemma jac_lead (hf : Lead a b d f) (hg : Lead a b e g)
    (hn : bracketForm d e (face a b d f) (face a b e g) ≠ 0) :
    Lead a b (d+e-(a+b)) (jac f g) := by
  refine ⟨hf.bound.bracket hg.bound, ?_⟩
  rw [← face_jac hf.bound hg.bound] at hn
  exact right_ne_zero_of_mul hn
omit [CharZero K] in
lemma degree_bracket (d e : ℚ) (p q : K[X]) :
    (X * bracketForm d e p q).natDegree ≤ p.natDegree + q.natDegree ∧
    (X * bracketForm d e p q).coeff (p.natDegree + q.natDegree) =
      ((d : K)*q.natDegree - (e : K)*p.natDegree) * p.leadingCoeff * q.leadingCoeff := by
  have hX (u : K[X]) : (X*u.derivative).natDegree ≤ u.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [euler_coeff,coeff_eq_zero_of_natDegree_lt hi,zero_mul]
  have he : X * bracketForm d e p q = C (d : K)*(p*(X*q.derivative)) -
      C (e : K)*(X*p.derivative*q) := by unfold bracketForm; ring
  rw [he]
  constructor
  · apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_mul_le.trans (Nat.add_le_add_left (hX q) _)))
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_mul_le.trans (Nat.add_le_add_right (hX p) _)))
  rw [coeff_sub,coeff_C_mul,coeff_C_mul,
    coeff_mul_add_eq_of_natDegree_le le_rfl (hX q),
    coeff_mul_add_eq_of_natDegree_le (hX p) le_rfl,euler_coeff,euler_coeff,
    coeff_natDegree,coeff_natDegree]
  ring

lemma leading_align {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : (X * bracketForm d e p q).coeff (p.natDegree + q.natDegree) = 0) :
    d*q.natDegree = e*p.natDegree := by
  rw [(degree_bracket d e p q).2] at h
  have h' := (mul_eq_zero.mp h).resolve_right (leadingCoeff_ne_zero.mpr hq)
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right (leadingCoeff_ne_zero.mpr hp))
  exact_mod_cast he

lemma align {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) (h : bracketForm d e p q = 0) :
    d*q.natDegree = e*p.natDegree :=
  leading_align hp hq (by rw [h,mul_zero,coeff_zero])
section Operators
omit [CharZero K]

def ham (f : Plane K) : Module.End K (Plane K) where
  toFun := jac f
  map_add' := by
    intro p q
    simp only [jac,map_add]
    ring
  map_smul' := by
    intro r p
    have h : dy (r • p) = r • dy p := by
      ext i : 1
      rw [dy_coeff,coeff_smul,derivative_smul,coeff_smul,dy_coeff]
    simp only [jac,RingHom.id_apply,derivative_smul,h,mul_smul_comm,smul_sub]

lemma ham_apply (f g : Plane K) : ham f g = jac f g := rfl

lemma ham_mul (f g p : Plane K) : ham f (g*p) = ham f g*p + g*ham f p := by
  simp only [ham_apply,jac,derivative_mul,Derivation.leibniz,smul_eq_mul]
  ring

lemma ham_pow (f g : Plane K) (j : ℕ) :
    ham f (g^j) = j*g^(j-1)*ham f g := by
  simp only [ham_apply,jac,derivative_pow,Derivation.leibniz_pow,C_eq_natCast,
    nsmul_eq_mul,smul_eq_mul]
  ring

lemma ham_self (f : Plane K) : ham f f = 0 := by rw [ham_apply,jac]; ring

lemma scalar_mul (v : K) (p : Plane K) : C (C v)*p = v • p := by
  ext i j
  rw [coeff_C_mul,coeff_C_mul,coeff_smul,coeff_smul,smul_eq_mul]

lemma ham_monomial {c : K} (h : jac f g = C (C c)) (i j : ℕ) :
    ham f (f^i*g^(j+1)) = (((j+1 : ℕ) : K)*c) • (f^i*g^j) := by
  rw [ham_mul,ham_pow,ham_pow,ham_self,ham_apply,h,Nat.add_sub_cancel,← scalar_mul]
  simp only [map_mul,C_eq_natCast]
  ring

lemma ham_iter_eq {c : K} (h : jac f g = C (C c)) (i j : ℕ) :
    (ham f ^ j) (f^i*g^j) = ((j.factorial : K)*c^j) • f^i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ (ham f),Module.End.mul_apply,ham_monomial h,map_smul,ih,
      ← mul_smul,Nat.factorial_succ,pow_succ]
    push_cast
    congr 1
    ring

lemma ham_iter_zero {c : K} (h : jac f g = C (C c)) (i j t : ℕ) (ht : j < t) :
    (ham f ^ t) (f^i*g^j) = 0 := by
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le ht
  rw [hs,Nat.add_comm,pow_add,Module.End.mul_apply,pow_succ' (ham f),Module.End.mul_apply,
    ham_iter_eq h,map_smul,ham_pow,ham_self]
  simp
end Operators

abbrev Box (N : ℕ) := Fin (N+1) × Fin (N+1)

def mix {N : ℕ} (f g : Plane K) : (Box N → K) →ₗ[K] Plane K where
  toFun A := ∑ p : Box N, A p • (f ^ (p.1 : ℕ) * g ^ (p.2 : ℕ))
  map_add' := by intro A B; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro r A; simp [Finset.smul_sum,mul_smul]
omit [CharZero K] in
lemma mix_apply {N : ℕ} (f g : Plane K) (A : Box N → K) :
    mix f g A = ∑ p : Box N, A p • (f ^ (p.1 : ℕ) * g ^ (p.2 : ℕ)) := rfl
omit [CharZero K] in
lemma jac_flip {c : K} (h : jac f g = C (C c)) : jac g f = C (C (-c)) := by
  rw [map_neg,map_neg,← h,jac,jac]
  ring

lemma mix_ne {c : K} {N : ℕ} (hc : c ≠ 0) (h : jac f g = C (C c))
    {A : Box N → K} (hA : A ≠ 0) : mix f g A ≠ 0 := by
  classical
  let S := Finset.univ.filter fun p : Box N => A p ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨v,hv⟩ := Function.ne_iff.mp hA
    exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  obtain ⟨v,hv,hvmax⟩ := S.exists_max_image (fun p => p.2) hS
  let T := S.filter fun p => p.2 = v.2
  have hv' : v ∈ T := Finset.mem_filter.mpr ⟨hv,rfl⟩
  obtain ⟨z,hz,hzmax⟩ := T.exists_max_image (fun p => p.1) ⟨v,hv'⟩
  obtain ⟨hzS,hzv⟩ := Finset.mem_filter.mp hz
  have hAz : A z ≠ 0 := (Finset.mem_filter.mp hzS).2
  have hh (p : Box N) (_ : p ∈ Finset.univ) (hne : p ≠ z) :
      A p • ((ham g ^ (z.1 : ℕ)) ((ham f ^ (z.2 : ℕ))
        (f^(p.1 : ℕ) * g^(p.2 : ℕ)))) = 0 := by
    by_cases hp : A p = 0
    · simp [hp]
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
    have hj : p.2 ≤ z.2 := hzv.symm ▸ hvmax p hpS
    rcases hj.eq_or_lt with e|lt
    · have hpT : p ∈ T := Finset.mem_filter.mpr ⟨hpS,e.trans hzv⟩
      have hi : p.1 < z.1 := lt_of_le_of_ne (hzmax p hpT)
        (fun he => hne (Prod.ext he e))
      have hu := ham_iter_zero (jac_flip h) 0 p.1 z.1 hi
      simp only [pow_zero,one_mul] at hu
      rw [e,ham_iter_eq h,map_smul,hu,smul_zero,smul_zero]
    rw [ham_iter_zero h _ _ _ lt,map_zero,smul_zero]
  intro he
  have hz' := congrArg (fun r => (ham g ^ (z.1 : ℕ)) ((ham f ^ (z.2 : ℕ)) r)) he
  simp only [mix_apply,map_sum,map_smul,map_zero] at hz'
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _) hh,ham_iter_eq h,map_smul] at hz'
  have hu := ham_iter_eq (jac_flip h) 0 z.1
  simp only [pow_zero,one_mul] at hu
  rw [hu] at hz'
  have hn (j : ℕ) : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact (smul_ne_zero hAz (smul_ne_zero (mul_ne_zero (hn _) (pow_ne_zero _ hc))
    (smul_ne_zero (mul_ne_zero (hn _) (pow_ne_zero _ (neg_ne_zero.mpr hc)))
      (one_ne_zero : (1 : Plane K) ≠ 0)))) hz'
omit [CharZero K] in
lemma mix_killed {c : K} {N : ℕ} (h : jac f g = C (C c)) (A : Box N → K) :
    (ham f ^ (N+1)) (mix f g A) = 0 := by
  rw [mix_apply,map_sum]
  apply Finset.sum_eq_zero
  intro p _
  rw [map_smul,ham_iter_zero h _ _ _ p.2.isLt,smul_zero]
omit [CharZero K] in
lemma mix_size {N : ℕ} (A : Box N → K) (hf : Below 1 1 d f) (hg : Below 1 1 e g)
    (hd : 0 ≤ d) (he : 0 ≤ e) : Below 1 1 ((N : ℚ)*(d+e)) (mix f g A) := by
  rw [mix_apply]
  suffices aux : ∀ S : Finset (Box N),
      Below 1 1 ((N : ℚ)*(d+e)) (∑ p ∈ S, A p • (f ^ (p.1 : ℕ) * g ^ (p.2 : ℕ))) from
    aux _
  intro S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Below.zero _ _ _
  | insert p S hp ih =>
    rw [Finset.sum_insert hp,← scalar_mul]
    refine Below.add (Below.mono ((Below.scalar 1 1 _).mul ((hf.pow _).mul (hg.pow _))) ?_) ih
    rw [zero_add,mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ p.1.isLt)) hd)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ p.2.isLt)) he)
omit [CharZero K] in
lemma total_bound (f : Plane K) : ∃ N : ℕ, Below 1 1 N f := by
  by_cases h : f = 0
  · subst f
    exact ⟨0,Below.zero _ _ _⟩
  obtain ⟨d,hf,i,j,hij,_⟩ := top_exists 1 1 f h
  exact ⟨i+j,by simpa [← hij,wt] using hf⟩

/-- Coefficient projection on the ray of the upper endpoint, indexed
by ordinary total degree. -/
def ray (K : Type*) [Field K] (u v N : ℕ) : Plane K →ₗ[K] (Fin N → K) where
  toFun p k := (p.coeff (k.val*u/(u+v))).coeff (k.val*v/(u+v))
  map_add' := by intro p q; ext k; simp
  map_smul' := by intro r p; ext k; simp [coeff_smul]

lemma off_ray {c : K} (hc : c ≠ 0) (h : jac f g = C (C c)) {u v : ℕ}
    (huv : 0 < u+v) : ∃ (H : Plane K) (t : ℕ), H ≠ 0 ∧ (ham f ^ t) H = 0 ∧
      ∀ i j : ℕ, v*i = u*j → (H.coeff i).coeff j = 0 := by
  obtain ⟨B,hB⟩ := total_bound f
  obtain ⟨D,hD⟩ := total_bound g
  let N := B+D+1
  let T := N*(B+D)+1
  let L : (Box N → K) →ₗ[K] (Fin T → K) := (ray K u v T).comp (mix f g)
  have hd : Module.finrank K (Fin T → K) < Module.finrank K (Box N → K) := by
    simp only [Module.finrank_pi,Fintype.card_fin,Box,Fintype.card_prod]
    dsimp [T,N]
    nlinarith
  obtain ⟨A,hA,hA'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
    (f := L) hd)
  have hz : ray K u v T (mix f g A) = 0 := hA
  refine ⟨mix f g A,N+1,mix_ne hc h hA',mix_killed h A,?_⟩
  intro i j he
  by_contra hn
  have hm := mix_size A hB hD (Nat.cast_nonneg B) (Nat.cast_nonneg D) i j hn
  have hle : i+j ≤ N*(B+D) := by
    simp only [wt,one_mul] at hm
    exact_mod_cast hm
  let k : Fin T := ⟨i+j,Nat.lt_succ_of_le hle⟩
  have hi : k.val*u/(u+v) = i := by
    have heq : k.val*u = i*(u+v) := by
      change (i+j)*u = _
      nlinarith
    rw [heq,Nat.mul_div_cancel _ huv]
  have hj : k.val*v/(u+v) = j := by
    have heq : k.val*v = j*(u+v) := by
      change (i+j)*v = _
      nlinarith
    rw [heq,Nat.mul_div_cancel _ huv]
  have h0 := congrFun hz k
  change ((mix f g A).coeff (k.val*u/(u+v))).coeff (k.val*v/(u+v)) = 0 at h0
  rw [hi,hj] at h0
  exact hn h0

lemma not_aligned (hf : Lead a b d f) (hg : Lead a b e g) (hb : b ≠ 0)
    {u v : ℕ} (hu : (face a b d f).natDegree = u) (hv : wt a b u v = d)
    (h : ∀ i j : ℕ, v*i = u*j → (g.coeff i).coeff j = 0) :
    bracketForm d e (face a b d f) (face a b e g) ≠ 0 := by
  intro hz
  obtain ⟨j,hj,hc⟩ := hg.upper hb
  have he := align hf.nz hg.nz hz
  generalize (face a b e g).natDegree = i at hj hc he
  rw [hu,← hv,← hj] at he
  apply hc
  apply h
  unfold wt at he
  suffices hv' : (v : ℚ)*i = u*(j : ℚ) by exact_mod_cast hv'
  apply mul_left_cancel₀ hb
  linarith

lemma last_bracket (hf : Lead a b d f) (hg : Lead a b e g)
    (hne : bracketForm d e (face a b d f) (face a b e g) ≠ 0)
    {t : ℕ} (hkill : (ham f ^ t) g = 0) :
    ∃ (H : Plane K) (h : ℚ), Lead a b h H ∧ Lead a b (d+h-(a+b)) (jac f H) ∧
      bracketForm d (d+h-(a+b)) (face a b d f)
        (face a b (d+h-(a+b)) (jac f H)) = 0 := by
  induction t generalizing g e with
  | zero =>
    rw [pow_zero] at hkill
    exact (hg.ne hkill).elim
  | succ t ih =>
    have hj := jac_lead hf hg hne
    by_cases hz : bracketForm d (d+e-(a+b)) (face a b d f)
        (face a b (d+e-(a+b)) (jac f g)) = 0
    · exact ⟨g,e,hg,hj,hz⟩
    rw [pow_succ,Module.End.mul_apply,ham_apply] at hkill
    exact ih hj hz hkill

theorem witness {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Lead a b d f) (hd : 0 < d) (hb : b ≠ 0) :
    ∃ (H : Plane K) (h : ℚ), Lead a b h H ∧ Lead a b (d+h-(a+b)) (jac f H) ∧
      bracketForm d (d+h-(a+b)) (face a b d f)
        (face a b (d+h-(a+b)) (jac f H)) = 0 := by
  obtain ⟨v,hv,_⟩ := hf.upper hb
  have hp : 0 < (face a b d f).natDegree + v := by
    by_contra! h
    have he : (face a b d f).natDegree = 0 := by omega
    have he' : v = 0 := by omega
    simp [wt,he,he',hd.ne] at hv
  obtain ⟨H,t,hn,hk,hr⟩ := off_ray hc hj hp
  obtain ⟨e,hH⟩ := lead_exists a hb hn
  exact last_bracket hf hH (not_aligned hf hH hb rfl hv hr) hk
variable {p q v : K[X]}

lemma trailing_align (hp : p ≠ 0) (hq : q ≠ 0)
    (h : (X * bracketForm d e p q).coeff (p.natTrailingDegree + q.natTrailingDegree) = 0) :
    d*q.natTrailingDegree = e*p.natTrailingDegree := by
  have he : X * bracketForm d e p q = C (d : K)*(p*(X*q.derivative)) -
      C (e : K)*(X*p.derivative*q) := by unfold bracketForm; ring
  have hX (u : K[X]) (i : ℕ) (hi : i < u.natTrailingDegree) :
      (X*u.derivative).coeff i = 0 := by
    rw [euler_coeff,coeff_eq_zero_of_lt_natTrailingDegree hi,zero_mul]
  rw [he,coeff_sub,coeff_C_mul,coeff_C_mul,
    first_term (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h) (hX q),
    first_term (hX p) (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h),
    euler_coeff,euler_coeff] at h
  suffices (d : K)*q.natTrailingDegree = (e : K)*p.natTrailingDegree by exact_mod_cast this
  apply mul_right_cancel₀ (mul_ne_zero (coeff_natTrailingDegree_ne_zero.mpr hp)
    (coeff_natTrailingDegree_ne_zero.mpr hq))
  linear_combination h

lemma align_trailing (hp : p ≠ 0) (hq : q ≠ 0) (h : bracketForm d e p q = 0) :
    d*q.natTrailingDegree = e*p.natTrailingDegree :=
  trailing_align hp hq (by rw [h,mul_zero,coeff_zero])
omit [CharZero K] in
lemma taylor_bracket (d e : ℚ) (p q : K[X]) (r : K) :
    taylor r (bracketForm d e p q) = bracketForm d e (taylor r p) (taylor r q) := by
  simp only [bracketForm,map_sub,taylor_mul,taylor_C,deriv_taylor]

lemma at_zero {σ : ℚ} {c : K} (hd : 0 < d) (hs : 0 < σ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hv : v ≠ 0)
    (he : bracketForm d e p q = C c * v)
    (hw : bracketForm d (d+e-σ) p v = 0) :
    v.natTrailingDegree + (if 0 < p.natTrailingDegree then 1 else 0) ≤
      p.natTrailingDegree + q.natTrailingDegree := by
  have h := align_trailing hp hv hw
  split_ifs with ht
  · by_contra! hlt
    have hl : p.natTrailingDegree + q.natTrailingDegree ≤ v.natTrailingDegree := by omega
    have hi : (X * bracketForm d e p q).coeff
        (p.natTrailingDegree + q.natTrailingDegree) = 0 := by
      rw [he,mul_left_comm,coeff_C_mul]
      generalize p.natTrailingDegree + q.natTrailingDegree = i at hl ⊢
      cases i with
      | zero => simp
      | succ i =>
        rw [coeff_X_mul,coeff_eq_zero_of_lt_natTrailingDegree hl,mul_zero]
    have he' := trailing_align hp hq hi
    have ht' : 0 < (p.natTrailingDegree : ℚ) := by exact_mod_cast ht
    have hl' : (p.natTrailingDegree : ℚ) + q.natTrailingDegree ≤ v.natTrailingDegree :=
      by exact_mod_cast hl
    linarith [mul_pos hs ht',mul_le_mul_of_nonneg_left hl' hd.le]
  have ht' : p.natTrailingDegree = 0 := by omega
  rw [ht',Nat.cast_zero,mul_zero] at h
  have : v.natTrailingDegree = 0 := by exact_mod_cast (mul_eq_zero.mp h).resolve_left hd.ne'
  omega

lemma count_bound [IsAlgClosed K] [DecidableEq K] {σ : ℚ} {c : K}
    (hd : 0 < d) (hs : 0 < σ) (hp : p ≠ 0) (hq : q ≠ 0) (hv : v ≠ 0)
    (he : bracketForm d e p q = C c * v) (hw : bracketForm d (d+e-σ) p v = 0) :
    v.natDegree + p.roots.toFinset.card ≤ p.natDegree + q.natDegree := by
  have hle : v.roots + p.roots.dedup ≤ p.roots + q.roots := by
    apply Multiset.le_iff_count.mpr
    intro r
    rw [Multiset.count_add,Multiset.count_add,Multiset.count_dedup]
    simp only [← Multiset.count_pos,count_roots,rootMultiplicity_eq_natTrailingDegree,← taylor_apply]
    have hz := congrArg (taylor r) he
    rw [taylor_bracket,taylor_mul,taylor_C] at hz
    have hz' := congrArg (taylor r) hw
    rw [taylor_bracket,map_zero] at hz'
    exact at_zero hd hs (mt (taylor_eq_zero r p).mp hp)
      (mt (taylor_eq_zero r q).mp hq) (mt (taylor_eq_zero r v).mp hv) hz hz'
  have h := Multiset.card_le_card hle
  rw [Multiset.card_add,Multiset.card_add] at h
  rw [(IsAlgClosed.splits v).natDegree_eq_card_roots,
    (IsAlgClosed.splits p).natDegree_eq_card_roots,
    (IsAlgClosed.splits q).natDegree_eq_card_roots]
  exact h
omit [CharZero K] in
lemma large_root [IsAlgClosed K] [DecidableEq K] (hp : 0 < p.natDegree)
    {k : ℕ} (hk : p.roots.toFinset.card ≤ k) :
    ∃ r : K, p.natDegree ≤ k*(taylor r p).natTrailingDegree := by
  have he := (IsAlgClosed.splits p).natDegree_eq_card_roots
  have hs : p.roots.toFinset.Nonempty := by
    rw [he] at hp
    obtain ⟨r,hr⟩ := Multiset.card_pos_iff_exists_mem.mp hp
    exact ⟨r,Multiset.mem_toFinset.mpr hr⟩
  obtain ⟨r,_,hr⟩ := p.roots.toFinset.exists_max_image (fun x => p.roots.count x) hs
  refine ⟨r,?_⟩
  calc
    p.natDegree = ∑ s ∈ p.roots.toFinset, p.roots.count s :=
      he.trans p.roots.toFinset_sum_count_eq.symm
    _ ≤ ∑ _s ∈ p.roots.toFinset, p.roots.count r := Finset.sum_le_sum hr
    _ = p.roots.toFinset.card * (taylor r p).natTrailingDegree := by
      rw [Finset.sum_const,smul_eq_mul,count_roots,rootMultiplicity_eq_natTrailingDegree,
        taylor_apply]
    _ ≤ _ := Nat.mul_le_mul_right _ hk

lemma align_y {i j u v : ℕ} (hb : b ≠ 0)
    (hf : wt a b i j = d) (hg : wt a b u v = e)
    (h : d*u = e*i) : d*v = e*j := by
  apply mul_left_cancel₀ hb
  unfold wt at hf hg
  linear_combination d*hg - e*hf - a*h

lemma lower_degree_align {c : K} (hc : c ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hv : v ≠ 0)
    (he : bracketForm d e p q = C c * v)
    (h : v.natDegree + 1 < p.natDegree + q.natDegree) :
    d*q.natDegree = e*p.natDegree := by
  refine leading_align hp hq ?_
  apply coeff_eq_zero_of_natDegree_lt
  rwa [he,natDegree_X_mul (mul_ne_zero (C_ne_zero.mpr hc) hv),natDegree_C_mul hc]

lemma difference_scale {σ : ℚ} {u v w : ℕ} (hd : 0 < d) (hs : 0 < σ)
    (hf : d*v = e*u) (hg : d*w = (d+e-σ)*u) :
    d*(↑(u+v-w : ℕ) : ℚ) = σ*u := by
  have hle : (w : ℚ) ≤ u+v := by
    apply le_of_mul_le_mul_left _ hd
    linarith [mul_nonneg hs.le (Nat.cast_nonneg (α := ℚ) u)]
  have hle' : w ≤ u+v := by exact_mod_cast hle
  rw [Nat.cast_sub hle',Nat.cast_add]
  linarith

/-- The projected upper face either has just one distinct root, or
the ray through its upper endpoint meets a second lattice point
on the line of weight a+b. -/
theorem face_size [IsAlgClosed K] [DecidableEq K] {c : K} (hc : c ≠ 0)
    (hj : jac f g = C (C c)) (hf : Lead a b d f)
    (hd : 0 < d) (hb : b ≠ 0) (hs : 0 < a+b)
    {i j : ℕ} (hi : (face a b d f).natDegree = i) (hw : wt a b i j = d) :
    ∃ k : ℕ, (face a b d f).roots.toFinset.card ≤ k ∧
      (k = 1 ∨ (2 ≤ k ∧ d*k = (a+b)*i ∧ ∃ l : ℕ, d*l = (a+b)*j)) := by
  obtain ⟨H,h,hh,hv,hz⟩ := witness hc hj hf hd hb
  let p := face a b d f
  let q := face a b h H
  let v := face a b (d+h-(a+b)) (jac f H)
  have he : bracketForm d h p q = C (b : K)*v := (face_jac hf.bound hh.bound).symm
  have hv' : v ≠ 0 := hv.nz
  have hb' : (b : K) ≠ 0 := by exact_mod_cast hb
  have hcnt : v.natDegree + p.roots.toFinset.card ≤ p.natDegree + q.natDegree :=
    count_bound hd hs hf.nz hh.nz hv' he hz
  by_cases h1 : p.roots.toFinset.card ≤ 1
  · exact ⟨1,h1,.inl rfl⟩
  have hlt : v.natDegree + 1 < p.natDegree + q.natDegree := by omega
  have ht := lower_degree_align hb' hf.nz hh.nz hv' he hlt
  have ht' := align hf.nz hv' hz
  obtain ⟨l,hl,_⟩ := hh.upper hb
  obtain ⟨m,hm,_⟩ := hv.upper hb
  rw [← hi] at hw
  have h₁ := align_y hb hw hl ht
  have h₂ := align_y hb hw hm ht'
  refine ⟨p.natDegree+q.natDegree-v.natDegree,?_,.inr ⟨?_,?_,
    ⟨j+l-m,difference_scale hd hs h₁ h₂⟩⟩⟩
  · change p.roots.toFinset.card ≤ _
    omega
  · omega
  rw [← hi]
  exact difference_scale hd hs ht ht'
variable {A : ℚ} {z r s u v i j : ℕ}
section Support
omit [CharZero K]

lemma wt_scale (a b : ℚ) (z u v : ℕ) :
    wt a b (z*u) (z*v) = z * wt a b u v := by
  unfold wt
  push_cast
  ring

structure Anchor (A b : ℚ) (z u v : ℕ) (f : Plane K) : Prop where
  bound : Below A b (z*wt A b u v) f
  site : (f.coeff (z*u)).coeff (z*v) ≠ 0
  lower : ∀ i j : ℕ, i < z*u → (f.coeff i).coeff j ≠ 0 →
    wt A b i j < z*wt A b u v

structure Crest (a b : ℚ) (z u v : ℕ) (f : Plane K) : Prop where
  bound : Below a b (z*wt a b u v) f
  site : (f.coeff (z*u)).coeff (z*v) ≠ 0
  degree : (face a b (z*wt a b u v) f).natDegree = z*u

lemma Crest.lead (h : Crest a b z u v f) (hb : b ≠ 0) :
    Lead a b (z*wt a b u v) f :=
  h.bound.lead hb (wt_scale a b z u v) h.site

def tilt (b : ℚ) (n l i j : ℕ) : ℚ := b*(j-(l : ℚ))/(n-(i : ℚ))

lemma tilt_le {n l i j : ℕ} (hi : i < n) :
    tilt b n l i j ≤ a ↔ wt a b i j ≤ wt a b n l := by
  have h : (i : ℚ) < n := by exact_mod_cast hi
  rw [tilt,div_le_iff₀ (sub_pos.mpr h),wt,wt]
  constructor <;> intro h' <;> linarith

lemma tilt_lt {n l i j : ℕ} (hi : i < n) :
    tilt b n l i j < a ↔ wt a b i j < wt a b n l := by
  have h : (i : ℚ) < n := by exact_mod_cast hi
  rw [tilt,div_lt_iff₀ (sub_pos.mpr h),wt,wt]
  constructor <;> intro h' <;> linarith

def choices (f : Plane K) (b : ℚ) (n l : ℕ) : Finset ℚ :=
  ((sites f).filter fun p => p.1 < n).image fun p => tilt b n l p.1 p.2

lemma mem_choices {n l : ℕ} :
    a ∈ choices f b n l ↔
      ∃ i j : ℕ, i < n ∧ (f.coeff i).coeff j ≠ 0 ∧ tilt b n l i j = a := by
  simp only [choices,Finset.mem_image,Finset.mem_filter,Prod.exists,mem_sites]
  exact ⟨fun ⟨i,j,⟨h,h'⟩,e⟩ => ⟨i,j,h',h,e⟩,fun ⟨i,j,h,h',e⟩ => ⟨i,j,⟨h',h⟩,e⟩⟩

lemma Anchor.smaller (h : Anchor A b z u v f) (ha : a ∈ choices f b (z*u) (z*v)) :
    a < A := by
  obtain ⟨i,j,hi,hc,he⟩ := mem_choices.mp ha
  rw [← he,tilt_lt hi,wt_scale]
  exact h.lower i j hi hc

lemma Anchor.bound_right (h : Anchor A b z u v f) (ha : a < A)
    {i j : ℕ} (hi : z*u < i) (hc : (f.coeff i).coeff j ≠ 0) :
    wt a b i j < z*wt a b u v := by
  have he := h.bound i j hc
  rw [← wt_scale] at he ⊢
  have h' : ((z*u : ℕ) : ℚ) < i := by exact_mod_cast hi
  unfold wt at he ⊢
  linarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr h')]

lemma Anchor.move (h : Anchor A b z u v f) (ha : a < A) (hb : b ≠ 0)
    (ht : ∀ t ∈ choices f b (z*u) (z*v), t ≤ a) : Crest a b z u v f := by
  have hp : Below a b (z*wt a b u v) f := by
    intro i j hc
    rcases lt_trichotomy i (z*u) with hi|hi|hi
    · rw [← wt_scale,← tilt_le hi]
      exact ht _ (mem_choices.mpr ⟨i,j,hi,hc,rfl⟩)
    · subst i
      have he := h.bound _ _ hc
      rw [← wt_scale] at he ⊢
      unfold wt at he ⊢
      linarith
    exact (h.bound_right ha hi hc).le
  refine ⟨hp,h.site, natDegree_eq_of_le_of_coeff_ne_zero ?_
    (by rw [hp.face_coeff hb (wt_scale a b z u v)]; exact h.site)⟩
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro i hi
  by_contra he
  obtain ⟨j,hw,hc⟩ := hp.of_face_coeff hb he
  exact (h.bound_right ha hi hc).ne hw

lemma Crest.tie (h : Crest a b z u v f) (hb : b ≠ 0)
    (ha : a ∈ choices f b (z*u) (z*v)) :
    (face a b (z*wt a b u v) f).natTrailingDegree < z*u := by
  obtain ⟨i,j,hi,hc,he⟩ := mem_choices.mp ha
  have hw : wt a b i j = z*wt a b u v := by
    rw [← wt_scale]
    exact le_antisymm ((tilt_le hi).mp he.le) (not_lt.mp (mt (tilt_lt hi).mpr he.not_lt))
  rw [← h.bound.face_coeff hb hw] at hc
  exact lt_of_le_of_lt (natTrailingDegree_le_of_ne_zero hc) hi

lemma next_line {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hu : 0 < u) (hb : b ≠ 0)
    (hf : Anchor A b r u v f) (hg : Anchor A b s u v g) :
    ∃ a : ℚ, a < A ∧ Crest a b r u v f ∧ Crest a b s u v g ∧
      ((face a b (r*wt a b u v) f).natTrailingDegree < r*u ∨
       (face a b (s*wt a b u v) g).natTrailingDegree < s*u) := by
  let S := choices f b (r*u) (r*v) ∪ choices g b (s*u) (s*v)
  have hS : S.Nonempty := by
    rcases (origin hc hj).1 with h|h
    · exact ⟨_,Finset.mem_union_left _ (mem_choices.mpr
        ⟨1,0,lt_of_lt_of_le hr (Nat.le_mul_of_pos_right _ hu),h,rfl⟩)⟩
    exact ⟨_,Finset.mem_union_right _ (mem_choices.mpr
      ⟨1,0,lt_of_lt_of_le hs (Nat.le_mul_of_pos_right _ hu),h,rfl⟩)⟩
  let a := S.max' hS
  have hsel := Finset.mem_union.mp (S.max'_mem hS)
  have ha : a < A := hsel.elim hf.smaller hg.smaller
  have hp := hf.move ha hb (fun _ h => Finset.le_max' S _ (Finset.mem_union_left _ h))
  have hq := hg.move ha hb (fun _ h => Finset.le_max' S _ (Finset.mem_union_right _ h))
  exact ⟨a,ha,hp,hq,hsel.imp (hp.tie hb) (hq.tie hb)⟩
end Support
omit [CharZero K] in
lemma split_ratio (hr : 0 < r) (hcop : Nat.Coprime r s) {x y : ℕ}
    (he : s*x = r*y) : ∃ i : ℕ, x = r*i ∧ y = s*i := by
  have hd : r ∣ x := hcop.dvd_of_dvd_mul_left ⟨_,he⟩
  obtain ⟨i,hi⟩ := hd
  rw [hi,mul_left_comm] at he
  exact ⟨i,hi,(Nat.eq_of_mul_eq_mul_left hr he).symm⟩
omit [CharZero K] in
lemma Crest.bottom (h : Crest a b z u v f) (hb : b ≠ 0)
    (hi : (face a b (z*wt a b u v) f).natTrailingDegree = z*i)
    (hc : (f.coeff (z*i)).coeff (z*j) ≠ 0) (he : wt a b i j = wt a b u v) :
    Anchor a b z i j f := by
  have h' := h.bound
  refine ⟨by rwa [he],hc,?_⟩
  intro k l hk hkl
  rw [he]
  refine lt_of_le_of_ne (h' k l hkl) ?_
  intro hw
  rw [← h'.face_coeff hb hw] at hkl
  exact hkl (coeff_eq_zero_of_lt_natTrailingDegree (by omega))

lemma next_anchor {c : K} (hj : jac f g = C (C c))
    (hr : 0 < r) (hcop : Nat.Coprime r s) (hb : b ≠ 0)
    (hf : Crest a b r u v f) (hg : Crest a b s u v g)
    (ht : (face a b (r*wt a b u v) f).natTrailingDegree < r*u ∨
          (face a b (s*wt a b u v) g).natTrailingDegree < s*u)
    (hp : 0 < wt a b u v) (hd : a+b < (r : ℚ)*wt a b u v + s*wt a b u v) :
    ∃ i j : ℕ, i < u ∧ wt a b i j = wt a b u v ∧
      (face a b (r*wt a b u v) f).natTrailingDegree = r*i ∧
      (face a b (s*wt a b u v) g).natTrailingDegree = s*i ∧
      Anchor a b r i j f ∧ Anchor a b s i j g := by
  have lf := hf.lead hb
  have lg := hg.lead hb
  have he := order_ratio lf.nz lg.nz (face_relation hp hd hf.bound hg.bound hj)
  obtain ⟨i,hpi,hqi⟩ := split_ratio hr hcop he
  obtain ⟨y₁,hw₁,hc₁⟩ := lf.lower hb
  obtain ⟨y₂,hw₂,hc₂⟩ := lg.lower hb
  rw [hpi] at hw₁ hc₁ ht
  rw [hqi] at hw₂ hc₂ ht
  have hi := ht.elim (fun h => Nat.lt_of_mul_lt_mul_left h)
    (fun h => Nat.lt_of_mul_lt_mul_left h)
  have hy : s*y₁ = r*y₂ := by
    unfold wt at hw₁ hw₂
    push_cast at hw₁ hw₂
    suffices (s : ℚ)*y₁ = r*(y₂ : ℚ) by exact_mod_cast this
    apply mul_left_cancel₀ hb
    linear_combination s*hw₁ - r*hw₂
  obtain ⟨j,hy₁,hy₂⟩ := split_ratio hr hcop hy
  rw [hy₁,wt_scale] at hw₁
  have hw := mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r : ℚ) ≠ 0) hw₁
  rw [hy₁] at hc₁
  rw [hy₂] at hc₂
  exact ⟨i,j,hi,hw,hpi,hqi,hf.bottom hb hpi hc₁ hw,hg.bottom hb hqi hc₂ hw⟩
omit [CharZero K] in
lemma jac_map {L : Type*} [Field L] (σ : K[X] →+* L[X])
    (hσ : ∀ p : K[X], (σ p).derivative = σ p.derivative) (f g : Plane K) :
    jac (f.map σ) (g.map σ) = (jac f g).map σ := by
  have hdy (p : Plane K) : dy (p.map σ) = (dy p).map σ := by
    ext i : 1
    rw [dy_coeff,coeff_map,hσ,coeff_map,dy_coeff]
  rw [jac,jac,hdy,hdy,derivative_map,derivative_map,Polynomial.map_sub,
    Polynomial.map_mul,Polynomial.map_mul]
section Shear
omit [CharZero K]

lemma dy_C (p : K[X]) : dy (C p) = C p.derivative := by
  ext n
  simp only [dy_coeff, coeff_C]
  split_ifs <;> simp

lemma dy_X : dy (X : Plane K) = 0 := by
  ext n
  simp only [dy_coeff, coeff_X, coeff_zero]
  split_ifs <;> simp

lemma dy_mul (p q : Plane K) : dy (p*q) = dy p*q+p*dy q := by
  calc
    _ = p*dy q+q*dy p := (dy : Derivation K (Plane K) (Plane K)).leibniz p q
    _ = _ := by ring

lemma dy_shift (r : K[X]) (p : Plane K) :
    dy (taylor r p) = taylor r (dy p) + C r.derivative * taylor r p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq,map_add,map_add,map_add,map_add]
    ring
  | monomial n v =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero => simp [dy_C]
    | succ n ih =>
      rw [pow_succ,← mul_assoc,taylor_mul,dy_mul,ih,dy_mul (C v * X^n) X,
        derivative_mul (f := C v * X^n) (g := X)]
      simp only [dy_X,derivative_X,taylor_X,map_add,taylor_mul,
        dy_C,add_zero,mul_zero,mul_one,zero_add]
      ring

lemma jac_shift (r : K[X]) (p q : Plane K) :
    jac (taylor r p) (taylor r q) = taylor r (jac p q) := by
  rw [jac,jac,dy_shift,dy_shift,deriv_taylor,deriv_taylor,map_sub,taylor_mul,taylor_mul]
  ring
end Shear
section Swap
omit [CharZero K]

def transpose (f : Plane K) : Plane K :=
  f.sum fun i r => r.sum fun j c => cell j i c

lemma transpose_zero : transpose (0 : Plane K) = 0 := by simp [transpose]

lemma transpose_add (f g : Plane K) :
    transpose (f+g) = transpose f + transpose g := by
  unfold transpose
  refine sum_add_index _ _ _ (by simp) ?_
  intro i p q
  refine sum_add_index _ _ _ (by simp [cell]) ?_
  intro j u v
  simp [cell]

lemma transpose_cell (i j : ℕ) (v : K) : transpose (cell i j v) = cell j i v := by
  simp [transpose,cell]

lemma transpose_coeff (f : Plane K) (i j : ℕ) :
    ((transpose f).coeff j).coeff i = (f.coeff i).coeff j := by
  obtain ⟨_,hf⟩ := total_bound f
  refine hf.induction (P := fun p =>
    ((transpose p).coeff j).coeff i = (p.coeff i).coeff j) ?_ ?_ ?_
  · simp [transpose_zero]
  · intro p q _ _ hp hq
    rw [transpose_add,coeff_add,coeff_add,coeff_add,coeff_add,hp,hq]
  intro k l v _
  rw [transpose_cell,cell,cell,coeff_monomial,coeff_monomial]
  split_ifs <;> simp_all [coeff_monomial]

lemma transpose_mul (f g : Plane K) :
    transpose (f*g) = transpose f*transpose g := by
  obtain ⟨_,hf⟩ := total_bound f
  obtain ⟨_,hg⟩ := total_bound g
  refine hf.induction (P := fun p =>
    transpose (p*g) = transpose p*transpose g) ?_ ?_ ?_
  · simp [transpose_zero]
  · intro p q _ _ hp hq
    rw [add_mul,transpose_add,transpose_add,add_mul,hp,hq]
  intro i j u _
  refine hg.induction (P := fun p =>
    transpose (cell i j u*p) = transpose (cell i j u)*transpose p) ?_ ?_ ?_
  · simp [transpose_zero]
  · intro p q _ _ hp hq
    rw [mul_add,transpose_add,transpose_add,mul_add,hp,hq]
  intro k l v _
  rw [cell_mul,transpose_cell,transpose_cell,transpose_cell,cell_mul]

lemma transpose_sq (f : Plane K) : transpose (transpose f) = f := by
  ext i j
  rw [transpose_coeff,transpose_coeff]

lemma transpose_dy (f : Plane K) : transpose (dy f) = (transpose f).derivative := by
  ext i j
  rw [transpose_coeff,dy_coeff,coeff_derivative,coeff_derivative,← Nat.cast_succ,
    ← Nat.cast_succ,← C_eq_natCast,coeff_mul_C,transpose_coeff]

lemma transpose_dx (f : Plane K) : transpose f.derivative = dy (transpose f) := by
  rw [← transpose_sq (dy (transpose f)),transpose_dy,transpose_sq]

lemma transpose_jac {c : K} (h : jac f g = C (C c)) :
    jac (transpose f) (transpose g) = C (C (-c)) := by
  have ht := congrArg transpose h
  have hC : transpose (C (C c)) = C (C c) := by
    simpa [cell] using transpose_cell 0 0 c
  have hsub (p q : Plane K) : transpose (p-q) = transpose p - transpose q := by
    rw [eq_sub_iff_add_eq,← transpose_add,sub_add_cancel]
  rw [jac,hsub,transpose_mul,transpose_mul,transpose_dy,transpose_dy,
    transpose_dx,transpose_dx,hC] at ht
  rw [jac,map_neg,map_neg,← ht]
  ring

lemma row_le {n : ℕ} :
    f.natDegree ≤ n ↔ ∀ i j : ℕ, (f.coeff i).coeff j ≠ 0 → i ≤ n := by
  constructor
  · intro h i j hc
    have hi : f.coeff i ≠ 0 := by
      intro he
      simp [he] at hc
    exact (le_natDegree_of_ne_zero hi).trans h
  intro h
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro i hi
  ext j
  rw [coeff_zero]
  by_contra hn
  exact (not_le.mpr hi) (h i j hn)

lemma column_le {n : ℕ} :
    (transpose f).natDegree ≤ n ↔ ∀ i : ℕ, (f.coeff i).natDegree ≤ n := by
  rw [row_le]
  simp only [transpose_coeff]
  constructor
  · intro h i
    refine natDegree_le_iff_coeff_eq_zero.mpr ?_
    exact fun j hj => by_contra fun hn => (not_le.mpr hj) (h j i hn)
  intro h i j hc
  exact (le_natDegree_of_ne_zero hc).trans (h j)

lemma transpose_at {n m : ℕ} (h : ∀ i, (f.coeff i).natDegree ≤ m)
    (hc : (f.coeff n).coeff m ≠ 0) (he : ∀ i, (f.coeff i).coeff m ≠ 0 → i ≤ n) :
    (transpose f).natDegree = m ∧ (transpose f).leadingCoeff.natDegree = n := by
  have hc' : ((transpose f).coeff m).coeff n ≠ 0 := by rwa [transpose_coeff]
  have ht : (transpose f).natDegree = m := by
    refine natDegree_eq_of_le_of_coeff_ne_zero (column_le.mpr h) ?_
    intro he'
    simp [he'] at hc'
  refine ⟨ht,?_⟩
  rw [leadingCoeff,ht]
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_) hc'
  intro i hi
  rw [transpose_coeff]
  by_contra hn
  exact (not_le.mpr hi) (he i hn)

lemma face_leading (f : Plane K) :
    face 0 1 f.natDegree (transpose f) = f.leadingCoeff := by
  have hf : Below 0 1 f.natDegree (transpose f) := by
    intro i j h
    rw [transpose_coeff] at h
    simpa [wt] using (show (j : ℚ) ≤ f.natDegree by
      exact_mod_cast (row_le.mp le_rfl j i h))
  ext i
  rw [hf.face_coeff one_ne_zero (show wt 0 1 i f.natDegree = f.natDegree by simp [wt]),
    transpose_coeff,coeff_natDegree]
end Swap

lemma high_root [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hn : 0 < f.natDegree) (hm : f.natDegree ≤ f.leadingCoeff.natDegree) :
    ∃ r : K, f.natDegree ≤ (taylor r f.leadingCoeff).natTrailingDegree := by
  classical
  have hf : Lead 0 1 f.natDegree (transpose f) := by
    constructor
    · intro i j h
      rw [transpose_coeff] at h
      simpa [wt] using (show (j : ℚ) ≤ f.natDegree by
        exact_mod_cast (row_le.mp le_rfl j i h))
    rw [face_leading]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn)
  obtain ⟨k,hk,he⟩ := face_size (neg_ne_zero.mpr hc) (transpose_jac hj) hf
    (by exact_mod_cast hn) one_ne_zero (by norm_num)
    (show (face 0 1 f.natDegree (transpose f)).natDegree = f.leadingCoeff.natDegree by
      rw [face_leading])
    (show wt 0 1 f.leadingCoeff.natDegree f.natDegree = f.natDegree by simp [wt])
  rw [face_leading] at hk
  obtain ⟨r,hr⟩ := large_root (hn.trans_le hm) hk
  refine ⟨r,?_⟩
  rcases he with he|⟨hk',he,_⟩
  · rw [he,one_mul] at hr
    exact hm.trans hr
  simp only [zero_add,one_mul] at he
  have h : f.natDegree*k = f.leadingCoeff.natDegree := by exact_mod_cast he
  rw [← h,mul_comm f.natDegree] at hr
  exact Nat.le_of_mul_le_mul_left hr (by omega)

def Rectangle (f : Plane K) : Prop :=
  ∀ i, (f.coeff i).natDegree ≤ f.leadingCoeff.natDegree
variable {B : ℕ}
omit [CharZero K] in
lemma transpose_rectangle (hf : Rectangle f) (h : f ≠ 0) :
    (transpose f).natDegree = f.leadingCoeff.natDegree ∧
    (transpose f).leadingCoeff.natDegree = f.natDegree ∧ Rectangle (transpose f) := by
  have hc : (f.coeff f.natDegree).coeff f.leadingCoeff.natDegree ≠ 0 := by
    rw [coeff_natDegree,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr h)
  obtain ⟨hn,hm⟩ := transpose_at hf hc (fun i hi => row_le.mp le_rfl i _ hi)
  refine ⟨hn,hm,?_⟩
  rw [Rectangle,← column_le,transpose_sq,hm]

lemma center {n : ℕ} (hn : 0 < n) (h : f.natDegree = n) :
    ∃ r : K[X], ((taylor r f).coeff (n-1)).natDegree ≤ f.leadingCoeff.natDegree := by
  let b := f.coeff (n-1)
  let a := (n : K[X])*f.leadingCoeff
  have hn' : (n : K[X]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hf := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree))
  have ha : a ≠ 0 := mul_ne_zero hn' hf
  have hdeg : a.natDegree = f.leadingCoeff.natDegree := by
    unfold a
    rw [natDegree_mul hn' hf,natDegree_natCast,zero_add]
  refine ⟨-(b/a),?_⟩
  rw [next_taylor hn h,mul_neg,← sub_eq_add_neg]
  change (b-a*(b/a)).natDegree ≤ _
  rw [← EuclideanDomain.mod_eq_sub_mul_div]
  apply natDegree_le_of_degree_le
  rw [← hdeg,← degree_eq_natDegree ha]
  exact (degree_mod_lt b ha).le

lemma centered_many [IsAlgClosed K] [DecidableEq K] (hn : 0 < p.natDegree)
    (ht : p.natTrailingDegree < p.natDegree) (hc : p.coeff (p.natDegree-1) = 0) :
    1 < p.roots.toFinset.card := by
  by_contra! h
  obtain ⟨r,hr⟩ := large_root hn h
  rw [one_mul] at hr
  have he : (taylor r p).coeff (p.natDegree-1) = 0 :=
    coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  rw [next_taylor hn rfl,hc,zero_add] at he
  have hl : (p.natDegree : K)*p.leadingCoeff ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn))
  have hz := (mul_eq_zero.mp he).resolve_left hl
  rw [hz,taylor_zero] at hr
  exact ht.not_ge hr

lemma positive_restriction [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Lead a 1 d f) (hd : 0 < d) (ha : 0 < a)
    (hw : wt a 1 (face a 1 d f).natDegree j = d)
    (ht : (face a 1 d f).natTrailingDegree < (face a 1 d f).natDegree)
    (hnext : (face a 1 d f).coeff ((face a 1 d f).natDegree-1) = 0) :
    j = 0 ∧ a ≤ 1 := by
  classical
  let n := (face a 1 d f).natDegree
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) ht
  have hmany := centered_many hn ht hnext
  obtain ⟨k,hk,hcase⟩ := face_size hc hj hf hd one_ne_zero (by linarith) rfl hw
  obtain ⟨hk',hnk,l,hl⟩ := hcase.resolve_left (by omega)
  have hkq : (2 : ℚ) ≤ k := by exact_mod_cast hk'
  have hdir : a*(k : ℚ)+l = a+1 := by
    apply mul_left_cancel₀ hd.ne'
    unfold wt at hw
    linear_combination a * hnk + hl + (a+1)*hw
  have hl' : (l : ℚ) < 1 := by linarith [mul_le_mul_of_nonneg_left hkq ha.le]
  have hl0 : l = 0 := by
    have : l < 1 := by exact_mod_cast hl'
    omega
  rw [hl0,Nat.cast_zero,mul_zero] at hl
  have hj0 : (j : ℚ) = 0 := (mul_eq_zero.mp hl.symm).resolve_left (by linarith)
  refine ⟨by exact_mod_cast hj0,?_⟩
  linarith [Nat.cast_nonneg (α := ℚ) l,mul_le_mul_of_nonneg_left hkq ha.le]
omit [CharZero K] in
lemma anchor_positive (hn : 0 < z*u) (h : f.natDegree = z*u)
    (h' : f.leadingCoeff.natDegree = z*v) (ht : Below 1 1 d f) (ha : d < A)
    (ha' : 0 < A) : Anchor A 1 z u v f := by
  have hl (i j : ℕ) (hi : i < z*u) (hc : (f.coeff i).coeff j ≠ 0) :
      wt A 1 i j < z*wt A 1 u v := by
    have hi' : (i : ℚ)+1 ≤ z*u := by exact_mod_cast hi
    have he := ht _ _ hc
    unfold wt at he ⊢
    linarith [mul_le_mul_of_nonneg_left hi' ha'.le,Nat.cast_nonneg (α := ℚ) i,
      mul_nonneg (Nat.cast_nonneg (α := ℚ) z) (Nat.cast_nonneg (α := ℚ) v)]
  have he : f.coeff (z*u) = f.leadingCoeff := by rw [← h,coeff_natDegree]
  refine ⟨?_,?_,hl⟩
  · intro i j hc
    rcases lt_trichotomy i (z*u) with hi|hi|hi
    · exact (hl i j hi hc).le
    · subst i
      rw [he] at hc
      have hh := le_natDegree_of_ne_zero hc
      rw [h'] at hh
      rw [← wt_scale]
      unfold wt
      have : (j : ℚ) ≤ ↑(z*v : ℕ) := by exact_mod_cast hh
      linarith
    rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i),coeff_zero] at hc
    exact (hc rfl).elim
  rw [he,← h',coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree)))

lemma positive_step {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s) (hu : 0 < u) (ha : 0 < a)
    (hf : Crest a 1 r u v f) (hg : Crest a 1 s u v g)
    (ht : (face a 1 (r*wt a 1 u v) f).natTrailingDegree < r*u ∨
          (face a 1 (s*wt a 1 u v) g).natTrailingDegree < s*u) :
    ∃ i j : ℕ, i < u ∧ v < j ∧ wt a 1 i j = wt a 1 u v ∧
      (face a 1 (r*wt a 1 u v) f).natTrailingDegree = r*i ∧
      Anchor a 1 r i j f ∧ Anchor a 1 s i j g := by
  have hu' : (1 : ℚ) ≤ u := by exact_mod_cast hu
  have hwt : a ≤ wt a 1 u v := by
    unfold wt
    linarith [mul_le_mul_of_nonneg_left hu' ha.le,Nat.cast_nonneg (α := ℚ) v]
  have hpos := ha.trans_le hwt
  have hr' : a < r*wt a 1 u v :=
    lt_of_le_of_lt hwt (lt_mul_of_one_lt_left hpos (by exact_mod_cast hr))
  have hs' : a < s*wt a 1 u v :=
    lt_of_le_of_lt hwt (lt_mul_of_one_lt_left hpos (by exact_mod_cast hs))
  have hd : a + 1 < r * wt a 1 u v + s * wt a 1 u v := by
    rcases (origin hc hj).2 with h|h
    · have he : 1 ≤ r * wt a 1 u v := by simpa [wt] using hf.bound 0 1 h
      linarith
    have he : 1 ≤ s * wt a 1 u v := by simpa [wt] using hg.bound 0 1 h
    linarith
  obtain ⟨i,j,hi,he,hpi,_,hp,hq⟩ :=
    next_anchor hj (by omega) hcop one_ne_zero hf hg ht hpos hd
  refine ⟨i,j,hi,?_,he,hpi,hp,hq⟩
  have hi' : (i : ℚ) < u := by exact_mod_cast hi
  suffices (v : ℚ) < j by exact_mod_cast this
  unfold wt at he
  linarith [mul_lt_mul_of_pos_left hi' ha]
omit [CharZero K] in
lemma top_row (hA : 0 < A) (ha : a ≤ 0)
    (hf : Anchor A 1 z u v f) (hp : Crest a 1 z u v f) :
    (∀ i, (f.coeff i).natDegree ≤ z*v) ∧
    (transpose f).natDegree = z*v ∧ (transpose f).leadingCoeff.natDegree = z*u := by
  have right (i j : ℕ) (hi : z*u < i) (h : (f.coeff i).coeff j ≠ 0) : j < z*v := by
    have he := hf.bound _ _ h
    rw [← wt_scale] at he
    unfold wt at he
    have h' : (↑(z*u : ℕ) : ℚ) < i := by exact_mod_cast hi
    have : (j : ℚ) < ↑(z*v : ℕ) := by linarith [mul_lt_mul_of_pos_left h' hA]
    exact_mod_cast this
  have hrow (i : ℕ) : (f.coeff i).natDegree ≤ z*v := by
    refine natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro j hj
    by_contra h
    rcases lt_or_ge (z*u) i with hi|hi
    · exact hj.not_ge (right i j hi h).le
    have he := hp.bound _ _ h
    rw [← wt_scale] at he
    unfold wt at he
    have hi' : (i : ℚ) ≤ ↑(z*u : ℕ) := by exact_mod_cast hi
    have hj' : (↑(z*v : ℕ) : ℚ) < j := by exact_mod_cast hj
    linarith [mul_le_mul_of_nonpos_left hi' ha]
  refine ⟨hrow,transpose_at hrow hf.site ?_⟩
  intro i hi
  exact le_of_not_gt fun h => (lt_irrefl _) (right _ _ h hi)
omit [CharZero K] in
lemma crest_predecessor (hf : Crest a 1 z u v f) (hn : 0 < z*u)
    (he : (face a 1 (z*wt a 1 u v) f).coeff (z*u-1) ≠ 0) :
    ∃ j : ℕ, (j : ℚ) = ↑(z*v : ℕ) + a ∧ (f.coeff (z*u-1)).coeff j ≠ 0 := by
  obtain ⟨j,hj,hc⟩ := hf.bound.of_face_coeff one_ne_zero he
  rw [← wt_scale,wt,wt,Nat.cast_sub hn,Nat.cast_one] at hj
  exact ⟨j,by linarith,hc⟩

lemma crest_restriction [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (ha : 0 < a) (hr : 0 < r) (hu : 0 < u) (hf : Crest a 1 r u v f)
    (hi : i < u) (ho : (face a 1 (r*wt a 1 u v) f).natTrailingDegree = r*i)
    (hn : (face a 1 (r*wt a 1 u v) f).coeff (r*u-1) = 0) :
    v = 0 ∧ a ≤ 1 := by
  have hd : 0 < r*wt a 1 u v := by unfold wt; positivity
  obtain ⟨he,h⟩ := positive_restriction hc hj (hf.lead one_ne_zero) hd ha
    (j := r*v) (by rw [hf.degree,wt_scale])
    (by rw [hf.degree,ho]; exact Nat.mul_lt_mul_of_pos_left hi hr)
    (by rw [hf.degree]; exact hn)
  exact ⟨(mul_eq_zero.mp he).resolve_left hr.ne',h⟩

def UpperEdge (K : Type*) [Field K] (c : K) (r s u : ℕ) : Prop :=
  ∃ (p q : Plane K) (a : ℚ) (i j : ℕ), jac p q = C (C c) ∧
    0 < a ∧ a ≤ 1 ∧ Crest a 1 r u 0 p ∧ Crest a 1 s u 0 q ∧
    (face a 1 (r*wt a 1 u 0) p).coeff (r*u-1) = 0 ∧
    i < u ∧ 0 < j ∧ wt a 1 i j = wt a 1 u 0 ∧
    (face a 1 (r*wt a 1 u 0) p).natTrailingDegree = r*i ∧
    Anchor a 1 r i j p ∧ Anchor a 1 s i j q
omit [CharZero K] in
lemma axis_anchor (ha : 0 < a) (hf : Anchor a 1 z 0 v f) :
    (transpose f).natDegree = z*v ∧ (transpose f).leadingCoeff.natDegree = z*0 := by
  have hx (i j : ℕ) (h : (f.coeff i).coeff j ≠ 0) :
      a*(i : ℚ)+j ≤ ↑(z*v : ℕ) := by
    have he := hf.bound _ _ h
    rw [← wt_scale,mul_zero] at he
    simpa [wt] using he
  refine transpose_at ?_ hf.site ?_
  · intro i
    refine natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro j hj
    by_contra h
    have hj' : (↑(z*v : ℕ) : ℚ) < j := by exact_mod_cast hj
    linarith [hx i j h,mul_nonneg ha.le (Nat.cast_nonneg (α := ℚ) i)]
  intro i h
  by_contra! hi
  have h' : 0 < i := by omega
  have hi' : 0 < (i : ℚ) := by exact_mod_cast h'
  linarith [hx _ _ h,mul_pos ha hi']
section Linear
omit [CharZero K]

lemma Below.pow_face (hf : Below a b d f) (n : ℕ) :
    face a b (n*d) (f^n) = (face a b d f)^n := by
  induction n with
  | zero =>
    have h : (1 : Plane K) = cell 0 0 1 := by simp [cell]
    simp [h,face_cell,wt]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,pow_succ,(hf.pow n).mul_face hf,ih]

lemma shear_X (t : K) :
    Below 1 1 1 (X + C (C t * X)) ∧ face 1 1 1 (X + C (C t * X)) = X + C t := by
  have he : X + C (C t * X) = cell 1 0 1 + cell 0 1 t := by
    simp [cell,← C_mul_X_pow_eq_monomial]
  rw [he,face_add,face_cell,face_cell]
  refine ⟨(Below.atom _ _ _ (by simp [wt])).add (Below.atom _ _ _ (by simp [wt])),?_⟩
  simp [wt,← C_mul_X_pow_eq_monomial]

lemma linear_shear (hf : Below 1 1 d f) (t : K) :
    Below 1 1 d (taylor (C t * X) f) ∧
    face 1 1 d (taylor (C t * X) f) = taylor t (face 1 1 d f) := by
  refine hf.induction (P := fun p => Below 1 1 d (taylor (C t * X) p) ∧
    face 1 1 d (taylor (C t * X) p) = taylor t (face 1 1 d p)) ?_ ?_ ?_
  · rw [map_zero,face_zero,map_zero]
    exact ⟨Below.zero _ _ _,rfl⟩
  · intro p q _ _ hp hq
    rw [map_add,face_add,face_add,map_add,hp.2,hq.2]
    exact ⟨hp.1.add hq.1,rfl⟩
  intro i j c hw
  have h : taylor (C t * X) (cell i j c) = cell 0 j c * (X + C (C t*X))^i := by
    rw [cell,← C_mul_X_pow_eq_monomial,taylor_mul,taylor_C,taylor_pow,taylor_X]
    simp [cell]
  have hb : Below 1 1 (d-i) (cell 0 j c) :=
    Below.atom _ _ _ (by norm_num [wt] at hw ⊢; linarith)
  obtain ⟨hX,hX'⟩ := shear_X t
  have he : d - i + (i : ℚ)*1 = d := by ring
  rw [h,face_cell i j c]
  refine ⟨by simpa only [he] using hb.mul (hX.pow i),?_⟩
  have hf' := hb.mul_face (hX.pow i)
  rw [he,hX.pow_face,hX',face_cell] at hf'
  rw [hf']
  split_ifs with h₁ h₂ h₂
  · simp [← C_mul_X_pow_eq_monomial,taylor_mul,taylor_pow]
  · norm_num [wt] at h₁ h₂
    exfalso; apply h₂; linarith
  · norm_num [wt] at h₁ h₂
    exfalso; apply h₁; linarith
  simp
end Linear
omit [CharZero K] in
lemma Crest.shear (hf : Crest 1 1 z u 0 f) (t : K) (hn : 0 < z*u) :
    Crest 1 1 z u 0 (taylor (C t * X) f) := by
  obtain ⟨hb,he⟩ := linear_shear hf.bound t
  have hd : (face 1 1 (z*wt 1 1 u 0) (taylor (C t*X) f)).natDegree = z*u := by
    rw [he,natDegree_taylor,hf.degree]
  refine ⟨hb,?_,hd⟩
  rw [← hb.face_coeff one_ne_zero (wt_scale _ _ _ _ _),← hd,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (hd.symm ▸ hn))

lemma shift_root [IsAlgClosed K] {n : ℕ} (hn : 0 < n) (hd : p.natDegree = n)
    (ht : p.natTrailingDegree < n) (hp : p.coeff (n-1) = 0) :
    ∃ t : K, 0 < (taylor t p).natTrailingDegree ∧ (taylor t p).natTrailingDegree < n := by
  have hp' : 0 < p.natDegree := hd.symm ▸ hn
  obtain ⟨t,ht'⟩ := IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.mp hp').ne'
  have hpos : 0 < (taylor t p).natDegree := by rwa [natDegree_taylor]
  have hz : (taylor t p).coeff 0 = 0 := by rw [taylor_coeff_zero]; exact ht'
  refine ⟨t,positive_order (ne_zero_of_natDegree_gt hpos) hz,?_⟩
  by_contra! h
  have he : (taylor t p).coeff (n-1) = 0 :=
    coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  rw [next_taylor hn hd,hp,zero_add] at he
  have hl : (n : K)*p.leadingCoeff ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp'))
  have hzero := (mul_eq_zero.mp he).resolve_left hl
  rw [hzero,taylor_zero] at h
  exact ht.not_ge h
omit [CharZero K] in
lemma at_least_two [IsAlgClosed K] [DecidableEq K]
    (h₀ : 0 < p.natTrailingDegree) (h : p.natTrailingDegree < p.natDegree) :
    1 < p.roots.toFinset.card := by
  by_contra! hh
  have hm : 0 ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset,← Multiset.count_pos,count_roots,
      rootMultiplicity_eq_natTrailingDegree']
    exact h₀
  have hs : p.roots.toFinset = {0} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hm,fun x hx => Finset.card_le_one.mp hh x hx 0 hm⟩
  have hc := p.roots.toFinset_sum_count_eq
  rw [hs,Finset.sum_singleton,count_roots,rootMultiplicity_eq_natTrailingDegree',
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots] at hc
  exact h.ne hc
omit [CharZero K] in
lemma anchor_negative (hu : 0 < z*u) (h : f.natDegree = z*u)
    (h' : f.leadingCoeff.natTrailingDegree = z*v) (ha : ((z*v : ℕ) : ℚ) < A) :
    Anchor A (-1) z u v f := by
  have hl (i j : ℕ) (hi : i < z*u) : wt A (-1) i j < z*wt A (-1) u v := by
    have hi' : (i : ℚ)+1 ≤ z*u := by exact_mod_cast hi
    have hA : 0 < A := lt_of_le_of_lt (Nat.cast_nonneg _) ha
    unfold wt
    push_cast at ha
    linarith [mul_le_mul_of_nonneg_left hi' hA.le,Nat.cast_nonneg (α := ℚ) j]
  have ht : f.coeff (z*u) = f.leadingCoeff := by rw [← h,coeff_natDegree]
  refine ⟨?_,?_,fun i j hi _ => hl i j hi⟩
  · intro i j hc
    rcases lt_trichotomy i (z*u) with hi|hi|hi
    · exact (hl i j hi).le
    · subst i
      rw [ht] at hc
      have hh := natTrailingDegree_le_of_ne_zero hc
      rw [h'] at hh
      rw [← wt_scale]
      unfold wt
      have : ((z*v : ℕ) : ℚ) ≤ j := by exact_mod_cast hh
      linarith
    rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i),coeff_zero] at hc
    exact (hc rfl).elim
  rw [ht,← h']
  exact coeff_natTrailingDegree_ne_zero.mpr
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree)))
omit [CharZero K] in
lemma negative_height (hz : 1 < z) (hu : 0 < u) (hv : u ≤ v)
    (h : a ≤ z * wt a (-1) u v) : 1 < a := by
  have hz' : (1 : ℚ) < z := by exact_mod_cast hz
  have hu' : (1 : ℚ) ≤ u := by exact_mod_cast hu
  have hv' : (u : ℚ) ≤ v := by exact_mod_cast hv
  by_contra! ha
  have hzu : (1 : ℚ) < z*(u : ℚ) := by nlinarith
  unfold wt at h
  linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_pos.mpr hzu).le,
    mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg (α := ℚ) z)]

lemma negative_step [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (hu : 0 < u) (hv : u ≤ v)
    (hf : Anchor A (-1) r u v f) (hg : Anchor A (-1) s u v g) :
    ∃ (a : ℚ) (i j k l : ℕ), 1 < a ∧ i < u ∧ 0 < i ∧ j < v ∧
      wt a (-1) i j = wt a (-1) u v ∧
      2 ≤ k ∧ wt a (-1) u v * k = (a-1)*u ∧ wt a (-1) u v * l = (a-1)*v ∧
      Anchor a (-1) r i j f ∧ Anchor a (-1) s i j g := by
  classical
  have hb : (-1 : ℚ) ≠ 0 := by norm_num
  obtain ⟨a,_,h₁,h₂,ht⟩ := next_line hc hj hr hs hu hb hf hg
  have hr' : (1 : ℚ) < r := by exact_mod_cast hr
  have hs' : (1 : ℚ) < s := by exact_mod_cast hs
  have hx : a ≤ r*wt a (-1) u v ∨ a ≤ s*wt a (-1) u v := by
    rcases (origin hc hj).1 with h|h
    · left; simpa [wt] using h₁.bound 1 0 h
    right; simpa [wt] using h₂.bound 1 0 h
  have ha := hx.elim (negative_height hr hu hv) (negative_height hs hu hv)
  have hp : 0 < wt a (-1) u v := by
    rcases hx with hx|hx
    · exact pos_of_mul_pos_right (by linarith : 0 < r*wt a (-1) u v) (by linarith : (0:ℚ) ≤ r)
    exact pos_of_mul_pos_right (by linarith : 0 < s*wt a (-1) u v) (by linarith : (0:ℚ) ≤ s)
  have hd : a + (-1) < r*wt a (-1) u v + s*wt a (-1) u v := by
    rcases hx with hx|hx <;>
      linarith [mul_pos (zero_lt_one.trans hr') hp,mul_pos (zero_lt_one.trans hs') hp]
  obtain ⟨i,j,hi,he,hpi,_,hp',hq'⟩ :=
    next_anchor hj (by omega) hcop hb h₁ h₂ ht hp hd
  have hi' : 0 < i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at he
    simp only [wt,Nat.cast_zero,mul_zero,zero_add] at he hp
    linarith [Nat.cast_nonneg (α := ℚ) j]
  have hj' : j < v := by
    have hiq : (i : ℚ) < u := by exact_mod_cast hi
    suffices (j : ℚ) < v by exact_mod_cast this
    unfold wt at he
    linarith [mul_pos (zero_lt_one.trans ha) (sub_pos.mpr hiq)]
  obtain ⟨k,hk,hk'⟩ := face_size hc hj (h₁.lead hb)
    (mul_pos (zero_lt_one.trans hr') hp) hb (by linarith) h₁.degree (wt_scale a (-1) r u v)
  have hm := at_least_two
    (show 0 < (face a (-1) (r*wt a (-1) u v) f).natTrailingDegree by
      rw [hpi]; exact Nat.mul_pos (by omega) hi')
    (by rw [hpi,h₁.degree]; exact Nat.mul_lt_mul_of_pos_left hi (by omega))
  obtain ⟨hk₀,hku,l,hlv⟩ := hk'.resolve_left (by omega)
  refine ⟨a,i,j,k,l,ha,hi,hi',hj',he,hk₀,?_,?_,hp',hq'⟩
  · push_cast at hku
    apply mul_left_cancel₀ (zero_lt_one.trans hr').ne'
    linarith
  push_cast at hlv
  apply mul_left_cancel₀ (zero_lt_one.trans hr').ne'
  linarith

lemma crossing_arithmetic {k l : ℕ} (ha : 1 < a) (hi : i < u) (hj : j < v)
    (hij : j < i) (hw : wt a (-1) i j = wt a (-1) u v) (hk : 2 ≤ k)
    (hku : wt a (-1) u v * k = (a-1)*u) (hlv : wt a (-1) u v * l = (a-1)*v) :
    u < v ∧ k*i < u ∧ k*v = l*u ∧ (k-1)*(v-j) = (l-1)*(u-i) := by
  have hk' : (1 : ℚ) < k := by exact_mod_cast (show 1 < k by omega)
  have hij' : (j : ℚ) < i := by exact_mod_cast hij
  have hpos : 0 < wt a (-1) u v := by
    rw [← hw,wt]
    linarith [mul_nonneg (sub_pos.mpr ha).le (Nat.cast_nonneg (α := ℚ) i)]
  have h₁ : (u : ℚ) < v := by
    have h := mul_lt_mul_of_pos_left hk' hpos
    rw [hku] at h
    unfold wt at h
    linarith
  have h₂ : (k : ℚ)*i < u := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr ha).le
    rw [← hku,← hw,wt]
    linarith [mul_pos (zero_lt_one.trans hk') (sub_pos.mpr hij')]
  have h₃ : (k : ℚ)*v = l*(u : ℚ) := by
    apply mul_left_cancel₀ hpos.ne'
    linear_combination (v : ℚ) * hku - (u : ℚ) * hlv
  have hl : (1 : ℚ) < l := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℚ) u)
    linarith [mul_pos (sub_pos.mpr hk') (Nat.cast_pos.mpr (show 0 < v by omega) : 0 < (v : ℚ))]
  have h₄ : a*((k:ℚ)-1) = (l : ℚ)-1 := by
    apply mul_left_cancel₀ hpos.ne'
    unfold wt at *
    linear_combination a*hku - hlv
  have h₅ : a*((u:ℚ)-i) = (v:ℚ)-j := by unfold wt at hw; linarith
  refine ⟨by exact_mod_cast h₁,by exact_mod_cast h₂,by exact_mod_cast h₃,?_⟩
  have hl' : 1 ≤ l := by exact_mod_cast hl.le
  suffices h : (((k-1)*(v-j) : ℕ) : ℚ) = (((l-1)*(u-i) : ℕ) : ℚ) by
    exact_mod_cast h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_sub hj.le,
    Nat.cast_sub hl',Nat.cast_sub hi.le,Nat.cast_one,← h₄,← h₅]
  ring
omit [CharZero K] in
lemma crossing_bound (hi : i < u) (hj : j < v)
    (hw : wt a (-1) i j = wt a (-1) u v) (h : Anchor a (-1) z i j f)
    (x y : ℕ) (hc : (f.coeff x).coeff y ≠ 0) :
    (v-j)*x+(u-i)*(z*v) ≤ (v-j)*(z*u)+(u-i)*y := by
  have h' := h.bound _ _ hc
  rw [hw] at h'
  unfold wt at h' hw
  have ht : a*((u:ℚ)-i) = (v:ℚ)-j := by linarith
  have hi' : (i : ℚ) < u := by exact_mod_cast hi
  suffices (((v-j)*x+(u-i)*(z*v) : ℕ) : ℚ) ≤ (((v-j)*(z*u)+(u-i)*y : ℕ) : ℚ) by
    exact_mod_cast this
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hj.le,Nat.cast_sub hi.le,← ht]
  linarith [mul_le_mul_of_nonneg_left h' (sub_pos.mpr hi').le]

def Crossing (f g : Plane K) (r s t M : ℕ) : Prop :=
  ∃ u v i j k l : ℕ, u < v ∧ j < i ∧ 2 ≤ k ∧ k*i < u ∧
    k*v = l*u ∧ (k-1)*(v-j) = (l-1)*(u-i) ∧
    u ≤ t ∧ r*v ≤ M ∧
    ∀ (P : Plane K) (z : ℕ), (P = f ∧ z = r) ∨ (P = g ∧ z = s) →
      (P.coeff (z*u)).coeff (z*v) ≠ 0 ∧ (P.coeff (z*i)).coeff (z*j) ≠ 0 ∧
      ∀ x y : ℕ, (P.coeff x).coeff y ≠ 0 →
        (v-j)*x + (u-i)*(z*v) ≤ (v-j)*(z*u) + (u-i)*y

/-- Follow the lower support until the two exponents exchange order.
The x index decreases strictly and stays positive. -/
theorem find_crossing [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (hu : 0 < u) (hv : u ≤ v)
    (hf : Anchor A (-1) r u v f) (hg : Anchor A (-1) s u v g) :
    Crossing f g r s u (r*v) := by
  induction u using Nat.strong_induction_on generalizing A v with
  | h u ih =>
    obtain ⟨a,i,j,k,l,ha,hi,hi',hj',he,hk,hku,hlv,hf',hg'⟩ :=
      negative_step hc hj hr hs hcop hu hv hf hg
    by_cases h : j < i
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := crossing_arithmetic ha hi hj' h he hk hku hlv
      refine ⟨u,v,i,j,k,l,h₁,h,hk,h₂,h₃,h₄,le_rfl,le_rfl,?_⟩
      rintro P z (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨hf.site,hf'.site,crossing_bound hi hj' he hf'⟩
      exact ⟨hg.site,hg'.site,crossing_bound hi hj' he hg'⟩
    obtain ⟨u',v',i',j',k',l',h₁,h₂,h₃,h₄,h₅,h₆,hu',hv',hw⟩ :=
      ih i hi hi' (le_of_not_gt h) hf' hg'
    exact ⟨u',v',i',j',k',l',h₁,h₂,h₃,h₄,h₅,h₆,hu'.trans hi.le,
      hv'.trans (Nat.mul_le_mul_left _ hj'.le),hw⟩

theorem crossing [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    {t : ℕ} (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s) (ht : 0 < t)
    (hp : f.natDegree = r*t) (hq : g.natDegree = s*t)
    (h : f.natDegree ≤ f.leadingCoeff.natTrailingDegree) :
    Crossing f g r s t f.leadingCoeff.natTrailingDegree := by
  have hp' : 0 < f.natDegree := hp.symm ▸ Nat.mul_pos (by omega) ht
  have hq' : 0 < g.natDegree := hq.symm ▸ Nat.mul_pos (by omega) ht
  have he := order_ratio (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp'))
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hq'))
    (LinearCoordinate.leading_relation f g c hp' hq' hj)
  rw [hp,hq,mul_comm s,mul_comm r,mul_assoc,mul_assoc] at he
  obtain ⟨v,hv,hv'⟩ := split_ratio (by omega : 0 < r) hcop
    (Nat.eq_of_mul_eq_mul_left ht he)
  rw [hp,hv] at h
  let A := ((r*v : ℕ) : ℚ) + ((s*v : ℕ) : ℚ) + 1
  have hr' : ((r*v : ℕ) : ℚ) < A := by
    dsimp [A]
    linarith [Nat.cast_nonneg (α := ℚ) (s*v)]
  have hs' : ((s*v : ℕ) : ℚ) < A := by
    dsimp [A]
    linarith [Nat.cast_nonneg (α := ℚ) (r*v)]
  rw [hv]
  exact find_crossing hc hj hr hs hcop ht (Nat.le_of_mul_le_mul_left h (by omega))
    (anchor_negative (by omega) hp hv hr') (anchor_negative (by omega) hq hv' hs')
end
end PlaneFaces
variable {K : Type w} [Field K] [CharZero K]
section Coordinates
open MvPolynomial (RegularFunction)
variable (E : MvPolynomial (Fin 2) K ≃ₐ[K] K[X][X])
  (hE : E = (MvPolynomial.finSuccEquiv K 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1))))
omit [CharZero K] in
lemma inner_degree_le (p : MvPolynomial (Fin 1) K) :
    (MvPolynomial.uniqueAlgEquiv K (Fin 1) p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum,map_sum]
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro v hv
  rw [MvPolynomial.uniqueAlgEquiv_apply,MvPolynomial.eval₂_monomial]
  apply (natDegree_C_mul_le _ _).trans
  rw [Finsupp.prod,Finset.prod_pow_eq_pow_sum,natDegree_X_pow]
  exact MvPolynomial.le_totalDegree hv
include hE
omit [CharZero K] in
lemma corner_le_total (p : MvPolynomial (Fin 2) K) :
    (E p).natDegree + (E p).leadingCoeff.natDegree ≤ p.totalDegree := by
  subst E
  let f := MvPolynomial.finSuccEquiv K 1 p
  let e := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  change (f.map e.toRingHom).natDegree + (f.map e.toRingHom).leadingCoeff.natDegree ≤ _
  rw [natDegree_map_eq_of_injective e.injective,leadingCoeff_map_of_injective e.injective]
  by_cases hf : f = 0
  · simp [hf]
  have hh : f.coeff f.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hf
  have ht := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le p f.natDegree hh
  rw [add_comm]
  exact (Nat.add_le_add_right (inner_degree_le f.leadingCoeff) _).trans ht
omit [CharZero K] in
lemma transport (F : RegularFunction K (Fin 2) (Fin 2)) :
    E F.Jacobian.det = -(
      let D : Derivation K K[X][X] K[X][X] :=
        PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
      D (E (F 0))*(E (F 1)).derivative - (E (F 0)).derivative*D (E (F 1))) := by
  subst E
  exact LinearCoordinate.nested_jacobian F
omit [CharZero K] hE in
lemma transport_C (c : K) : E (MvPolynomial.C c) = C (C c) := E.commutes c
omit [CharZero K] in
lemma nested_jac (F : RegularFunction K (Fin 2) (Fin 2)) (c : K)
    (h : F.Jacobian.det = MvPolynomial.C c) :
    let D : Derivation K K[X][X] K[X][X] :=
      PolynomialModule.equivPolynomialSelf.compDer (@Polynomial.derivative' K _).mapCoeffs
    D (E (F 0))*(E (F 1)).derivative - (E (F 0)).derivative*D (E (F 1)) =
      C (C (-c)) := by
  have he := transport E hE F
  rw [h,transport_C E c] at he
  rw [map_neg,map_neg,he,neg_neg]
omit hE
omit [CharZero K] in
lemma comp_assoc (F G H : RegularFunction K (Fin 2) (Fin 2)) : (F.comp G).comp H = F.comp (G.comp H) := by
  funext i
  exact (MvPolynomial.bind₁_bind₁ G F (H i)).symm
omit [CharZero K] in
lemma comp_id (F : RegularFunction K (Fin 2) (Fin 2)) : F.comp (MvPolynomial.RegularFunction.id K (Fin 2)) = F := by
  funext i
  exact MvPolynomial.bind₁_X_right F i
omit [CharZero K] in
lemma id_comp (F : RegularFunction K (Fin 2) (Fin 2)) : (MvPolynomial.RegularFunction.id K (Fin 2)).comp F = F := by
  funext i
  change MvPolynomial.bind₁ MvPolynomial.X (F i) = F i
  rw [MvPolynomial.bind₁_X_left, AlgHom.id_apply]
omit [CharZero K] in
lemma cancel_output_change {F T U : RegularFunction K (Fin 2) (Fin 2)}
    (hTU : T.comp U = MvPolynomial.RegularFunction.id K (Fin 2))
    (h : (∃ G : RegularFunction K (Fin 2) (Fin 2),
      G.comp (F.comp T) = RegularFunction.id K (Fin 2) ∧ (F.comp T).comp G = RegularFunction.id K (Fin 2))) : (∃ G : RegularFunction K (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id K (Fin 2) ∧ F.comp G = RegularFunction.id K (Fin 2)) := by
  obtain ⟨G,hG₁,hG₂⟩ := h
  have he : G.comp F = U := by
    calc
      _ = (G.comp F).comp (MvPolynomial.RegularFunction.id K (Fin 2)) := (comp_id _).symm
      _ = ((G.comp F).comp T).comp U := by rw [comp_assoc (G.comp F) T U, hTU]
      _ = (G.comp (F.comp T)).comp U := congrArg (fun A => A.comp U) (comp_assoc G F T)
      _ = _ := by rw [hG₁, id_comp]
  exact ⟨T.comp G, by rw [comp_assoc, he, hTU], by rw [← comp_assoc, hG₂]⟩
omit [CharZero K] in
lemma exchange (F : RegularFunction K (Fin 2) (Fin 2)) :
    ∃ S : RegularFunction K (Fin 2) (Fin 2), S 0 = F 1 ∧ S 1 = F 0 ∧
      S.Jacobian.det = -F.Jacobian.det ∧
      ((∃ G : RegularFunction K (Fin 2) (Fin 2),
      G.comp S = RegularFunction.id K (Fin 2) ∧ S.comp G = RegularFunction.id K (Fin 2)) → (∃ G : RegularFunction K (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id K (Fin 2) ∧ F.comp G = RegularFunction.id K (Fin 2))) := by
  let T : RegularFunction K (Fin 2) (Fin 2) := ![MvPolynomial.X 1, MvPolynomial.X 0]
  have h0 : F.comp T 0 = F 1 := MvPolynomial.bind₁_X_right F 1
  have h1 : F.comp T 1 = F 0 := MvPolynomial.bind₁_X_right F 0
  refine ⟨F.comp T,h0,h1,?_,cancel_output_change (U := T) ?_⟩
  · rw [Matrix.det_fin_two,Matrix.det_fin_two]
    change MvPolynomial.pderiv 0 (F.comp T 0) * MvPolynomial.pderiv 1 (F.comp T 1) -
      MvPolynomial.pderiv 0 (F.comp T 1) * MvPolynomial.pderiv 1 (F.comp T 0) =
      -(MvPolynomial.pderiv 0 (F 0) * MvPolynomial.pderiv 1 (F 1) -
        MvPolynomial.pderiv 0 (F 1) * MvPolynomial.pderiv 1 (F 0))
    rw [h0,h1]
    ring
  funext i
  fin_cases i
  · exact MvPolynomial.bind₁_X_right T 1
  · exact MvPolynomial.bind₁_X_right T 0
include hE

lemma lower_second (F : RegularFunction K (Fin 2) (Fin 2)) (c : K)
    (h : F.Jacobian.det = MvPolynomial.C c)
    (hp : 0 < (E (F 0)).natDegree) (hq : 0 < (E (F 1)).natDegree)
    (hd : (E (F 0)).natDegree ∣ (E (F 1)).natDegree) :
    ∃ F' : RegularFunction K (Fin 2) (Fin 2), F' 0 = F 0 ∧
      (E (F' 1)).natDegree < (E (F 1)).natDegree ∧
      F'.Jacobian.det = MvPolynomial.C c ∧ ((∃ G : RegularFunction K (Fin 2) (Fin 2),
      G.comp F' = RegularFunction.id K (Fin 2) ∧ F'.comp G = RegularFunction.id K (Fin 2)) → (∃ G : RegularFunction K (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id K (Fin 2) ∧ F.comp G = RegularFunction.id K (Fin 2))) := by
  obtain ⟨d,hd⟩ := hd
  have hc := nested_jac E hE F c h
  obtain ⟨s,hs,hnew⟩ := LinearCoordinate.cancel_divisible_outer_degree _ _ (-c) hp hq d hd hc
  let T : RegularFunction K (Fin 2) (Fin 2) := ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.C s*(MvPolynomial.X 0)^d]
  let U : RegularFunction K (Fin 2) (Fin 2) := ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.C s*(MvPolynomial.X 0)^d]
  let F' := F.comp T
  have h0 : F' 0 = F 0 := MvPolynomial.bind₁_X_right F 0
  have h1 : F' 1 = F 1 - MvPolynomial.C s*(F 0)^d := by
    change MvPolynomial.bind₁ F (MvPolynomial.X 1 - MvPolynomial.C s*(MvPolynomial.X 0)^d) = _
    simp
  have h1n : E (F' 1) = E (F 1)-C (C s)*(E (F 0))^d := by
    rw [h1, map_sub, map_mul, transport_C E, map_pow]
  have hTU : T.comp U = MvPolynomial.RegularFunction.id K (Fin 2) := by
    funext i
    fin_cases i
    · exact MvPolynomial.bind₁_X_right T 0
    · change MvPolynomial.bind₁ T (MvPolynomial.X 1 + MvPolynomial.C s*(MvPolynomial.X 0)^d) =
        MvPolynomial.X 1
      rw [map_add,map_mul,map_pow,MvPolynomial.bind₁_X_right,MvPolynomial.bind₁_X_right]
      simp [T]

  refine ⟨F',h0,?_,?_,cancel_output_change hTU⟩
  · rwa [h1n]
  · apply E.injective
    rw [transport E hE,h0,h1n,transport_C E]
    exact (congrArg Neg.neg hnew).trans (by rw [map_neg,map_neg,neg_neg])

lemma outer_small (F : RegularFunction K (Fin 2) (Fin 2)) (c : K) (hc : c ≠ 0)
    (h : F.Jacobian.det = MvPolynomial.C c) (hd : (E (F 0)).natDegree ≤ 1) :
    ∃ G : RegularFunction K (Fin 2) (Fin 2),
      G.comp F = RegularFunction.id K (Fin 2) ∧ F.comp G = RegularFunction.id K (Fin 2) := by
  subst E
  exact LinearCoordinate.invert_of_outer_degree_le_one F hd c hc h
end Coordinates
open MvPolynomial (RegularFunction)
end
open MvPolynomial (RegularFunction)
variable {K : Type*} [Field K] [CharZero K]
variable {S : Type*} [CommRing S] [Algebra K S]
end JacobianPlane
end

-- JacobianPlaneChart
section
namespace JacobianPlane.PlaneFaces
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {a b d e h σ : ℚ} {f g F G : Plane K} {p q v z : K[X]}
variable {r s u i j k l n m N R S A B D γ : ℕ}

lemma bracket_product (d e h : ℚ) (p q z : K[X]) :
    bracketForm d (e+h) p (q*z) =
      bracketForm d e p q * z + q * bracketForm d h p z := by
  simp only [bracketForm,derivative_mul,Rat.cast_add,map_add]
  ring

lemma commuting_pow (h : bracketForm d e p q = 0) (i : ℕ) :
    bracketForm d (i*e) p (q^i) = 0 := by
  induction i with
  | zero => simp [bracketForm]
  | succ i ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,bracket_product,ih,h]
    ring
omit [CharZero K] in
lemma bracket_sub (d e : ℚ) (p q z : K[X]) (c : K) :
    bracketForm d e p (q-C c*z) =
      bracketForm d e p q - C c * bracketForm d e p z := by
  simp only [bracketForm,map_sub,derivative_C_mul]
  ring

lemma aligned_degree [IsAlgClosed K] [DecidableEq K] {c : K}
    (hc : c ≠ 0) (hd : 0 < d) (hs : 0 < σ)
    (hp : p ≠ 0) (hv : v ≠ 0)
    (he : bracketForm d e p q = C c * v)
    (hw : bracketForm d (d+e-σ) p v = 0)
    (ht : 1 < p.roots.toFinset.card) :
    d*q.natDegree = e*p.natDegree := by
  have hq : q ≠ 0 := by
    rintro rfl
    have hh := mul_ne_zero (C_ne_zero.mpr hc) hv
    apply hh
    rw [← he]
    simp [bracketForm]
  have hle := count_bound hd hs hp hq hv he hw
  exact lower_degree_align hc hp hq hv he (by omega)

lemma no_commuting_peer [IsAlgClosed K] [DecidableEq K] {c : K}
    (hc : c ≠ 0) (hd : 0 < d) (hs : 0 < σ)
    (hp : p ≠ 0) (hv : v ≠ 0)
    (he : bracketForm d e p q = C c * v)
    (hw : bracketForm d (d+e-σ) p v = 0)
    (ht : 1 < p.roots.toFinset.card)
    (hz : z ≠ 0) (hz' : bracketForm d e p z = 0) : False := by
  let l := q.leadingCoeff/z.leadingCoeff
  have hq : bracketForm d e p (q-C l*z) = C c*v := by
    rw [bracket_sub,he,hz',mul_zero,sub_zero]
  have hn : q-C l*z ≠ 0 := by
    intro h
    apply mul_ne_zero (C_ne_zero.mpr hc) hv
    rw [← hq,h]
    simp [bracketForm]
  have h₁ := aligned_degree hc hd hs hp hv he hw ht
  have h₂ := aligned_degree hc hd hs hp hv hq hw ht
  have h₃ := align hp hz hz'
  have hd₁ : (q-C l*z).natDegree = q.natDegree := by
    exact_mod_cast mul_left_cancel₀ hd.ne' (h₂.trans h₁.symm)
  have hd₂ : q.natDegree = z.natDegree := by
    exact_mod_cast mul_left_cancel₀ hd.ne' (h₁.trans h₃.symm)
  apply leadingCoeff_ne_zero.mpr hn
  rw [leadingCoeff,hd₁,coeff_sub,coeff_C_mul,coeff_natDegree,hd₂,coeff_natDegree]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hz)).symm

lemma common_increment (hr : 1 < r) (hcop : Nat.Coprime r s) (n : ℕ) :
    ∃ i j : ℕ, n+i*r = j*s := by
  obtain ⟨b,_,hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop.symm hr
  have h := Nat.mod_add_div (s*b) r
  rw [hb] at h
  refine ⟨n*(s*b/r),n*b,?_⟩
  linear_combination n*h

lemma forbidden_degree [IsAlgClosed K] [DecidableEq K] {c : K}
    (hc : c ≠ 0) (hd : 0 < d) (hσ : 0 < σ)
    (hp : p ≠ 0) (hv : v ≠ 0) (hz : z ≠ 0)
    (hr : 1 < r) (hcop : Nat.Coprime r s)
    (he : bracketForm (r*d) (n*d) p q = C c * v)
    (hw : bracketForm (r*d) (r*d+n*d-σ) p v = 0)
    (hz' : bracketForm (r*d) (s*d) p z = 0)
    (ht : 1 < p.roots.toFinset.card) : False := by
  obtain ⟨i,j,hij⟩ := common_increment hr hcop n
  have hi : bracketForm (r*d) (i*(r*d)) p (p^i) = 0 :=
    commuting_pow (by unfold bracketForm; ring) _
  have h : bracketForm (r*d) (n*d+i*(r*d)) p (q*p^i) = C c * (v*p^i) := by
    rw [bracket_product,hi,he]
    ring
  have h' : bracketForm (r*d) (r*d+(n*d+i*(r*d))-σ) p (v*p^i) = 0 := by
    rw [show r*d+(n*d+i*(r*d))-σ = (r*d+n*d-σ)+i*(r*d) by ring,
      bracket_product,hw,hi]
    ring
  have hr' : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
  refine no_commuting_peer hc (mul_pos hr' hd) hσ hp
    (mul_ne_zero hv (pow_ne_zero i hp)) h h' ht (pow_ne_zero j hz) ?_
  have hij' : (n : ℚ)+i*r = j*s := by exact_mod_cast hij
  rw [show n*d+i*(r*d) = j*(s*d) by linear_combination d*hij']
  exact commuting_pow hz' j
section Chart
omit [CharZero K]

def raw (A B R : ℕ) (f : Plane K) : Plane K :=
  f.sum fun i p => p.sum fun j c => cell i (R+B*j-A*i) c

lemma raw_zero (A B R : ℕ) : raw A B R (0 : Plane K) = 0 := by simp [raw]

lemma raw_add (A B R : ℕ) (f g : Plane K) :
    raw A B R (f+g) = raw A B R f + raw A B R g := by
  unfold raw
  refine sum_add_index _ _ _ (by simp) ?_
  intro i p q
  refine sum_add_index _ _ _ (by simp [cell]) ?_
  intro j u v
  simp [cell]

lemma raw_cell (A B R i j : ℕ) (c : K) :
    raw A B R (cell i j c) = cell i (R+B*j-A*i) c := by
  simp [raw,cell]

lemma raw_smul (A B R : ℕ) (v : K) (f : Plane K) :
    raw A B R (v • f) = v • raw A B R f := by
  obtain ⟨_,hf⟩ := total_bound f
  refine hf.induction (P := fun p => raw A B R (v • p) = v • raw A B R p) ?_ ?_ ?_
  · simp [raw_zero]
  · intro p q _ _ hp hq
    rw [smul_add,raw_add,raw_add,hp,hq,smul_add]
  intro i j c _
  have he (l : ℕ) : v • cell i l c = cell i l (v*c) := by
    rw [← scalar_mul,show C (C v) = cell 0 0 v by simp [cell],cell_mul,zero_add,zero_add]
  rw [he,raw_cell,raw_cell,he]

def chart (A B R : ℕ) (t : K[X]) : Plane K →ₗ[K] Plane K where
  toFun p := taylor t (raw A B R p)
  map_add' := by intro p q; rw [raw_add,map_add]
  map_smul' := by
    intro v p
    rw [RingHom.id_apply,raw_smul,← scalar_mul,← scalar_mul,taylor_mul,taylor_C]

lemma chart_def (A B R : ℕ) (t : K[X]) (f : Plane K) :
    chart A B R t f = taylor t (raw A B R f) := rfl

lemma index_le (h : wt A (-(B : ℚ)) i j ≤ R) : A*i ≤ R+B*j := by
  unfold wt at h
  have : (A : ℚ)*i ≤ R+(B : ℚ)*j := by linarith
  exact_mod_cast this

lemma raw_coeff (hf : Below A (-(B : ℚ)) R f) (hB : 0 < B)
    (hij : A*i ≤ R+B*j) :
    ((raw A B R f).coeff i).coeff (R+B*j-A*i) = (f.coeff i).coeff j := by
  refine hf.induction (P := fun p =>
    ((raw A B R p).coeff i).coeff (R+B*j-A*i) = (p.coeff i).coeff j) ?_ ?_ ?_
  · simp [raw_zero]
  · intro p q _ _ hp hq
    rw [raw_add,coeff_add,coeff_add,coeff_add,coeff_add,hp,hq]
  intro k l v h
  rw [raw_cell,cell,cell,coeff_monomial,coeff_monomial]
  by_cases hk : k = i
  · subst k
    have hkl := index_le h
    have he : R+B*l-A*i = R+B*j-A*i ↔ l = j := by
      constructor
      · intro e
        exact Nat.eq_of_mul_eq_mul_left hB (by omega)
      rintro rfl
      rfl
    simp [coeff_monomial,he]
  simp [hk]

lemma chart_ne (hf : Below A (-(B : ℚ)) R f) (hB : 0 < B)
    (h : f ≠ 0) (t : K[X]) : chart A B R t f ≠ 0 := by
  obtain ⟨i,hi⟩ := support_nonempty.mpr h
  obtain ⟨j,hj⟩ := support_nonempty.mpr (mem_support_iff.mp hi)
  have hh := mem_support_iff.mp hj
  rw [chart_def,Ne,taylor_eq_zero]
  intro hz
  apply hh
  rw [← raw_coeff hf hB (index_le (hf i j hh)),hz,coeff_zero,coeff_zero]
end Chart

/-- Clearing a monomial denominator changes the ordinary bracket by
two weighted Euler terms. -/
def scaledBracket (R S : ℕ) (f g : Plane K) : Plane K :=
  C X * jac f g - (R : Plane K)*f*g.derivative + (S : Plane K)*f.derivative*g
section Transform
omit [CharZero K]

lemma jac_add_left (p q g : Plane K) : jac (p+q) g = jac p g + jac q g := by
  simp only [jac,map_add]
  ring

lemma jac_add_right (f p q : Plane K) : jac f (p+q) = jac f p + jac f q := by
  simp only [jac,map_add]
  ring

lemma scaled_add_left (R S : ℕ) (p q g : Plane K) :
    scaledBracket R S (p+q) g = scaledBracket R S p g + scaledBracket R S q g := by
  simp only [scaledBracket,jac_add_left,map_add]
  ring

lemma scaled_add_right (R S : ℕ) (f p q : Plane K) :
    scaledBracket R S f (p+q) = scaledBracket R S f p + scaledBracket R S f q := by
  simp only [scaledBracket,jac_add_right,map_add]
  ring

lemma scaled_taylor (R S : ℕ) (t : K[X]) (f g : Plane K) :
    scaledBracket R S (taylor t f) (taylor t g) =
      taylor t (scaledBracket R S f g) := by
  have hn (i : ℕ) : taylor t (i : Plane K) = i := by rw [← C_eq_natCast,taylor_C]
  rw [scaledBracket,scaledBracket,jac_shift,deriv_taylor,deriv_taylor]
  simp only [map_add,map_sub,taylor_mul,taylor_C,hn]

lemma cell_scale (i j : ℕ) (v : K) (n : ℕ) :
    (n : Plane K)*cell i j v = cell i j (n*v) := by
  rw [← C_eq_natCast,← C_eq_natCast]
  rw [show C (C (n : K)) = cell 0 0 (n : K) by simp [cell],cell_mul,zero_add,zero_add]

lemma cell_diff (i j : ℕ) (v z : K) :
    cell i j v - cell i j z = cell i j (v-z) := by simp [cell]

lemma jac_cell (i j k l : ℕ) (v z : K) :
    jac (cell i j v) (cell k l z) =
      cell (i+k-1) (j+l-1) (v*z*((j : K)*k-i*l)) := by
  have aux (i j k l : ℕ) (v z : K) :
      dy (cell i j v) * (cell k l z).derivative =
        cell (i+k-1) (j+l-1) (v*z*((j : K)*k)) := by
    rw [cell_dy,cell_dx,cell_mul]
    rcases j with _|j
    · simp [cell]
    rcases k with _|k
    · simp [cell]
    rw [show i+k.succ-1 = i+k by omega,show j.succ+l-1 = j+l by omega,
      Nat.succ_sub_one,Nat.succ_sub_one]
    congr 1
    ring
  rw [jac,mul_comm (cell i j v).derivative,aux,aux,add_comm k,add_comm l,cell_diff]
  congr 1
  ring

lemma column_cell (i j : ℕ) (v : K) :
    C X * dy (cell i j v) = cell i j (j*v) := by
  rw [cell_dy,show (C X : Plane K) = cell 0 1 1 by simp [cell,← C_mul_X_pow_eq_monomial],cell_mul]
  rcases j with _|j
  · simp [cell]
  rw [zero_add,Nat.succ_sub_one,Nat.add_comm 1,one_mul,mul_comm]
end Transform
section Monomials
omit [CharZero K]

lemma scaled_cell (R S i j k l : ℕ) (v z : K) :
    scaledBracket R S (cell i j v) (cell k l z) =
      cell (i+k-1) (j+l) (v*z*(((j : K)-R)*k-i*(l-S))) := by
  have aux (R i j k l : ℕ) (v z : K) :
      (C X * dy (cell i j v) - (R : Plane K)*cell i j v) * (cell k l z).derivative =
        cell (i+k-1) (j+l) (v*z*(((j : K)-R)*k)) := by
    rw [column_cell,cell_scale,cell_diff,cell_dx,cell_mul]
    rcases k with _|k
    · simp [cell]
    rw [show i+k.succ-1 = i+k by omega,Nat.succ_sub_one]
    congr 1
    ring
  have he (p q : Plane K) :
      scaledBracket R S p q =
      (C X * dy p - (R : Plane K)*p) * q.derivative -
      (C X * dy q - (S : Plane K)*q) * p.derivative := by
    unfold scaledBracket jac
    ring
  rw [he,aux,aux,add_comm k,add_comm l,cell_diff]
  congr 1
  ring

lemma raw_jac_cell {T : ℕ} (h : A+T = R+S+B)
    (i j k l : ℕ) (v z : K) (h₁ : A*i ≤ R+B*j) (h₂ : A*k ≤ S+B*l) :
    scaledBracket R S (raw A B R (cell i j v)) (raw A B S (cell k l z)) =
      (B : Plane K) * raw A B T (jac (cell i j v) (cell k l z)) := by
  rw [raw_cell,raw_cell,scaled_cell,jac_cell,raw_cell,cell_scale]
  have hx : (↑(R+B*j-A*i : ℕ) : K) = R+(B : K)*j-A*i := by
    rw [Nat.cast_sub h₁]; push_cast; rfl
  have hy : (↑(S+B*l-A*k : ℕ) : K) = S+(B : K)*l-A*k := by
    rw [Nat.cast_sub h₂]; push_cast; rfl
  rw [hx,hy,show v*z*(((R+(B : K)*j-A*i)-R)*k-i*(S+(B : K)*l-A*k-S)) =
    (B : K)*(v*z*((j : K)*k-i*l)) by ring]
  by_cases hx' : i+k = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hx'
    simp [cell]
  by_cases hy' : j+l = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hy'
    simp [cell]
  have h₃ : A*(i+k-1)+A = A*i+A*k := by
    rw [← Nat.mul_succ,show (i+k-1).succ = i+k by omega,Nat.mul_add]
  have h₄ : B*(j+l-1)+B = B*j+B*l := by
    rw [← Nat.mul_succ,show (j+l-1).succ = j+l by omega,Nat.mul_add]
  congr 1
  omega
end Monomials
section Identities
omit [CharZero K]

lemma raw_jac {T : ℕ} (h : A+T = R+S+B)
    (hf : Below A (-(B : ℚ)) R f) (hg : Below A (-(B : ℚ)) S g) :
    scaledBracket R S (raw A B R f) (raw A B S g) =
      (B : Plane K)*raw A B T (jac f g) := by
  refine hf.induction (P := fun p => scaledBracket R S (raw A B R p) (raw A B S g) =
    (B : Plane K)*raw A B T (jac p g)) ?_ ?_ ?_
  · simp [scaledBracket,jac,raw_zero]
  · intro p q _ _ hp hq
    rw [raw_add,scaled_add_left,jac_add_left,raw_add,mul_add,hp,hq]
  intro i j v h₁
  refine hg.induction (P := fun q =>
    scaledBracket R S (raw A B R (cell i j v)) (raw A B S q) =
      (B : Plane K)*raw A B T (jac (cell i j v) q)) ?_ ?_ ?_
  · simp [scaledBracket,jac,raw_zero]
  · intro p q _ _ hp hq
    rw [raw_add,scaled_add_right,jac_add_right,raw_add,mul_add,hp,hq]
  intro k l z h₂
  exact raw_jac_cell h i j k l v z (index_le h₁) (index_le h₂)

theorem chart_jac {T : ℕ} (h : A+T = R+S+B)
    (hf : Below A (-(B : ℚ)) R f) (hg : Below A (-(B : ℚ)) S g) (t : K[X]) :
    scaledBracket R S (chart A B R t f) (chart A B S t g) =
      (B : Plane K)*chart A B T t (jac f g) := by
  have hb : taylor t (B : Plane K) = B := by rw [← C_eq_natCast,taylor_C]
  rw [chart_def,chart_def,chart_def,scaled_taylor,raw_jac h hf hg,taylor_mul,hb]

lemma chart_scalar (A B T : ℕ) (t : K[X]) (c : K) :
    chart A B T t (C (C c)) = cell 0 T c := by
  rw [chart_def,show C (C c) = cell 0 0 c by simp [cell],raw_cell]
  simp [cell,taylor_C]

lemma chart_pair {T : ℕ} (h : A+T = R+S+B)
    (hf : Below A (-(B : ℚ)) R f) (hg : Below A (-(B : ℚ)) S g) (t : K[X])
    {c : K} (hj : jac f g = C (C c)) :
    scaledBracket R S (chart A B R t f) (chart A B S t g) = cell 0 T (B*c) := by
  rw [chart_jac h hf hg,hj,chart_scalar,cell_scale]

lemma Below.nat_mul (n : ℕ) (hf : Below a b d f) :
    Below a b d ((n : Plane K)*f) := by
  have he : (n : Plane K) = C (C (n : K)) := by simp
  rw [he]
  exact ((Below.scalar _ _ _).mul hf).mono (by simp)

lemma Below.nat_mul_face (n : ℕ) (hf : Below a b d f) :
    face a b d ((n : Plane K)*f) = n * face a b d f := by
  have he : (n : Plane K) = C (C (n : K)) := by simp
  have h := (Below.scalar a b (n : K)).mul_face hf
  have hc : face a b 0 (C (C (n : K))) = n := by
    rw [show C (C (n : K)) = cell 0 0 (n : K) by simp [cell],face_cell]
    simp [wt]
  rw [he,← hc,← h,zero_add]
end Identities
omit [CharZero K] in
lemma column (a : ℚ) :
    Below a (-1) (-1) (C X : Plane K) ∧ face a (-1) (-1) (C X : Plane K) = 1 := by
  rw [show (C X : Plane K) = cell 0 1 1 by simp [cell,← C_mul_X_pow_eq_monomial]]
  refine ⟨Below.atom _ _ _ (by simp [wt]),?_⟩
  rw [face_cell]
  simp [wt]
omit [CharZero K] in
lemma Below.scaled (R S : ℕ) (hf : Below a (-1) d f) (hg : Below a (-1) e g) :
    Below a (-1) (d+e-a) (scaledBracket R S f g) := by
  have hc := (column (K := K) a).1
  unfold scaledBracket
  exact (((hc.mul (hf.bracket hg)).mono (by linarith)).sub
    (((hf.nat_mul R).mul hg.dx).mono (by linarith))).add
    (((hf.dx.nat_mul S).mul hg).mono (by linarith))

lemma Below.scaled_face (R S : ℕ) (hf : Below a (-1) d f) (hg : Below a (-1) e g) :
    face a (-1) (d+e-a) (scaledBracket R S f g) =
      -bracketForm (R+d) (S+e) (face a (-1) d f) (face a (-1) e g) := by
  obtain ⟨hc,hc'⟩ := column (K := K) a
  have h₁ := hc.mul_face (hf.bracket hg)
  rw [hc',one_mul,show -1+(d+e-(a+-1)) = d+e-a by ring] at h₁
  have h₂ := (hf.nat_mul R).mul_face hg.dx
  rw [hf.nat_mul_face,hg.face_dx,show d+(e-a) = d+e-a by ring] at h₂
  have h₃ := (hf.dx.nat_mul S).mul_face hg
  rw [hf.dx.nat_mul_face,hf.face_dx,show d-a+e = d+e-a by ring] at h₃
  rw [scaledBracket,face_add,face_sub,h₁,h₂,h₃]
  have hj := face_jac hf hg
  simp only [bracketForm,Rat.cast_neg,Rat.cast_one,map_neg,map_one,Rat.cast_add,
    Rat.cast_natCast,map_add,C_eq_natCast] at hj ⊢
  linear_combination -hj
omit [CharZero K] in
lemma mix_weight {N : ℕ} (A : Box N → K) (hf : Below a b d f) (hg : Below a b e g)
    (hd : 0 ≤ d) (he : 0 ≤ e) : Below a b ((N : ℚ)*(d+e)) (mix f g A) := by
  rw [mix_apply]
  suffices aux : ∀ S : Finset (Box N),
      Below a b ((N : ℚ)*(d+e)) (∑ p ∈ S, A p • (f ^ (p.1 : ℕ) * g ^ (p.2 : ℕ))) from
    aux _
  intro S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Below.zero _ _ _
  | insert p S hp ih =>
    rw [Finset.sum_insert hp,← scalar_mul]
    refine Below.add (Below.mono ((Below.scalar a b _).mul ((hf.pow _).mul (hg.pow _))) ?_) ih
    rw [zero_add,mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ p.1.isLt)) hd)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ p.2.isLt)) he)
section Dimension
omit [CharZero K]

lemma x_bound (f : Plane K) : Below 1 0 f.natDegree f := by
  intro i j h
  have he := row_le.mp le_rfl i j h
  simpa [wt] using (show (i : ℚ) ≤ f.natDegree by exact_mod_cast he)

lemma raw_x_bound (A B R : ℕ) (hf : Below 1 0 d f) : Below 1 0 d (raw A B R f) := by
  refine hf.induction (P := fun p => Below 1 0 d (raw A B R p)) ?_ ?_ ?_
  · rw [raw_zero]; exact Below.zero _ _ _
  · intro p q _ _ hp hq
    rw [raw_add]; exact hp.add hq
  intro i j c h
  rw [raw_cell]
  apply Below.atom
  simpa [wt] using h

lemma x_bound_nat (hf : Below 1 0 (N : ℚ) f) : f.natDegree ≤ N := by
  refine row_le.mpr ?_
  intro i j h
  have he := hf _ _ h
  simp [wt] at he
  exact_mod_cast he

def lineMap (K : Type*) [Field K] (D γ S T : ℕ) : Plane K →ₗ[K] (Fin T → K) where
  toFun p i := (p.coeff i.val).coeff (S-D*i.val/γ)
  map_add' := by intro p q; ext i; simp
  map_smul' := by intro r p; ext i; simp [coeff_smul]

lemma lineMap_zero {T : ℕ} (hγ : 0 < γ) (h : lineMap K D γ S T f = 0)
    (hf : f.natDegree < T) {i j : ℕ} (he : D*i+γ*j = S*γ) :
    (f.coeff i).coeff j = 0 := by
  by_cases hi : i < T
  · have hle : j ≤ S := by
      apply Nat.le_of_mul_le_mul_left _ hγ
      rw [Nat.mul_comm γ S]; omega
    have he' : D*i = (S-j)*γ := by
      rw [Nat.sub_mul,Nat.mul_comm j]; omega
    have h0 := congrFun h ⟨i,hi⟩
    change (f.coeff i).coeff (S-D*i/γ) = 0 at h0
    rwa [he',Nat.mul_div_cancel _ hγ,Nat.sub_sub_self hle] at h0
  rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i),coeff_zero]
end Dimension

lemma chart_off_ray {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hB : 0 < B) (hf : Below A (-(B : ℚ)) R f) (hg : Below A (-(B : ℚ)) S g)
    (D : ℕ) (hγ : 0 < γ) (z : K[X]) :
    ∃ (H : Plane K) (T t : ℕ), Below A (-(B : ℚ)) T H ∧ chart A B T z H ≠ 0 ∧
      (ham f ^ t) H = 0 ∧
      ∀ i j : ℕ, D*i+γ*j = T*γ → ((chart A B T z H).coeff i).coeff j = 0 := by
  let M := f.natDegree+g.natDegree
  let N := M+1
  let T := N*(R+S)
  let L : (Box N → K) →ₗ[K] (Fin (N*M+1) → K) :=
    (lineMap K D γ T _).comp ((chart A B T z).comp (mix f g))
  have hd : Module.finrank K (Fin (N*M+1) → K) < Module.finrank K (Box N → K) := by
    simp only [Module.finrank_pi,Fintype.card_fin,Box,Fintype.card_prod]
    dsimp [N]
    nlinarith
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
    (f := L) hd)
  have hz : lineMap K D γ T (N*M+1) (chart A B T z (mix f g v)) = 0 := hv
  have h0 : Below A (-(B : ℚ)) T (mix f g v) := by
    simpa [T] using mix_weight v hf hg (Nat.cast_nonneg R) (Nat.cast_nonneg S)
  refine ⟨mix f g v,T,N+1,h0,chart_ne h0 hB (mix_ne hc hj hv') _,mix_killed hj v,?_⟩
  have hb : Below 1 0 (↑(N*M : ℕ) : ℚ) (mix f g v) := by
    simpa [M] using mix_weight v (x_bound f) (x_bound g)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hx : (chart A B T z (mix f g v)).natDegree < N*M+1 := by
    rw [chart_def,natDegree_taylor]
    exact Nat.lt_succ_of_le (x_bound_nat (raw_x_bound _ _ _ hb))
  exact fun _ _ h => lineMap_zero hγ hz hx h
omit [CharZero K] in
lemma Below.unscale (hB : (B : K) ≠ 0) (h : Below a b d ((B : Plane K)*f)) :
    Below a b d f := by
  intro i j hij
  apply h
  have he : (B : Plane K) = C (C (B : K)) := by simp
  rw [he,coeff_C_mul,coeff_C_mul]
  exact mul_ne_zero hB hij

/-- An exact identity of the projected brackets in the new chart.
The effective weights are R+d and S+e. -/
lemma chart_bracket {T : ℕ} (h : A+T = R+S+B)
    (hf : Below A (-(B : ℚ)) R f) (hg : Below A (-(B : ℚ)) S g)
    (hF : Below a (-1) d (chart A B R z f)) (hG : Below a (-1) e (chart A B S z g)) :
    bracketForm (R+d) (S+e) (face a (-1) d (chart A B R z f))
        (face a (-1) e (chart A B S z g)) =
      C (-(B : K)) * face a (-1) (d+e-a) (chart A B T z (jac f g)) := by
  have h₁ := hF.scaled R S hG
  have h₂ := hF.scaled_face R S hG
  rw [chart_jac h hf hg] at h₁ h₂
  have he : face a (-1) (d+e-a) ((B : Plane K)*chart A B T z (jac f g)) =
      (B : K[X])*face a (-1) (d+e-a) (chart A B T z (jac f g)) := by
    by_cases hb : B = 0
    · simp [hb,face_zero]
    exact (Below.unscale (Nat.cast_ne_zero.mpr hb) h₁).nat_mul_face B
  rw [he] at h₂
  rw [map_neg,C_eq_natCast,neg_mul,h₂,neg_neg]

lemma chart_last {t : ℕ} (hR : A ≤ R+B) (hB : 0 < B)
    (hf : Below A (-(B : ℚ)) R f) (hg : Below A (-(B : ℚ)) S g)
    (hF : Lead a (-1) d (chart A B R z f)) (hG : Lead a (-1) e (chart A B S z g))
    (hp : face a (-1) d (chart A B R z f) = p)
    (hnz : bracketForm (R+d) (S+e) p (face a (-1) e (chart A B S z g)) ≠ 0)
    (hkill : (ham f ^ t) g = 0) :
    ∃ (q v : K[X]) (h : ℚ) (T j : ℕ), v ≠ 0 ∧
      T+a*q.natDegree = h+j ∧ bracketForm (R+d) h p q = C (-(B : K))*v ∧
      bracketForm (R+d) (R+d+h-((A : ℚ)-B+a)) p v = 0 := by
  induction t generalizing g S e with
  | zero =>
    rw [pow_zero] at hkill
    change g = 0 at hkill
    exact (hG.ne (by rw [hkill,map_zero])).elim
  | succ t ih =>
    let T := R+S+B-A
    have he : A+T = R+S+B := by unfold T; omega
    have hb : Below A (-(B : ℚ)) T (jac f g) := by
      have he' : (A : ℚ)+T = R+S+(B : ℚ) := by exact_mod_cast he
      exact (hf.bracket hg).mono (by linarith)
    have hv := chart_bracket he hf hg hF.bound hG.bound
    rw [hp] at hv
    have hl : Lead a (-1) (d+e-a) (chart A B T z (jac f g)) := by
      have hl := hF.bound.scaled R S hG.bound
      rw [chart_jac he hf hg] at hl
      refine ⟨Below.unscale (Nat.cast_ne_zero.mpr hB.ne') hl,?_⟩
      exact fun h => hnz (by rw [hv,h,mul_zero])
    by_cases hz : bracketForm (R+d) (T+(d+e-a)) p
        (face a (-1) (d+e-a) (chart A B T z (jac f g))) = 0
    · obtain ⟨j,hj,_⟩ := hG.upper (by norm_num)
      refine ⟨_,_,S+e,S,j,hl.nz,?_,hv,?_⟩
      · unfold wt at hj
        linarith
      have he' : (A : ℚ)+T = R+S+(B : ℚ) := by exact_mod_cast he
      rwa [show R+d+(S+e)-((A : ℚ)-B+a) = T+(d+e-a) by linarith]
    rw [pow_succ,Module.End.mul_apply,ham_apply] at hkill
    exact ih hb hl hz hkill
omit [CharZero K] in
lemma shift_line {T j : ℕ} (hr : 0 < r)
    (hw : (T : ℚ)+a*i = h+j)
    (hal : (r*((D : ℚ)+a*γ))*i = h*↑(r*γ : ℕ)) :
    D*i+γ*j = T*γ := by
  have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  push_cast at hal
  have he : (D : ℚ)*i+γ*j = T*(γ : ℚ) := by
    apply mul_left_cancel₀ hr'
    linear_combination hal - r*γ*hw
  exact_mod_cast he
omit [CharZero K] in
lemma effective_degree {T j : ℕ} (hr : 0 < r) (hγ : 0 < γ)
    (hc : Nat.Coprime D γ) (hw : (T : ℚ)+a*i = h+j)
    (hal : (r*((D : ℚ)+a*γ))*i = h*↑(r*γ : ℕ)) :
    ∃ n : ℕ, h = n*((D : ℚ)+a*γ) := by
  have he := shift_line hr hw hal
  have hdiv : γ ∣ D*i := by
    apply (Nat.dvd_add_right (dvd_mul_right γ j)).mp
    rw [add_comm,he]
    exact dvd_mul_left _ _
  obtain ⟨n,hn⟩ := hc.symm.dvd_of_dvd_mul_left hdiv
  refine ⟨n,?_⟩
  rw [hn] at hal
  push_cast at hal
  apply mul_right_cancel₀ (show (r : ℚ)*γ ≠ 0 by positivity)
  linear_combination -hal

lemma shifted_witness (hr : 1 < r) (hγ : 0 < γ)
    (hR : A ≤ R+B) (hB : 0 < B)
    {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Below A (-(B : ℚ)) R f) (hg : Below A (-(B : ℚ)) S g)
    (hF : Lead a (-1) d (chart A B R z f))
    (hp : face a (-1) d (chart A B R z f) = p)
    (hD : R+d = r*((D : ℚ)+a*γ)) (hN : p.natDegree = r*γ) :
    ∃ (q v : K[X]) (h : ℚ) (T j : ℕ), v ≠ 0 ∧
      T+a*q.natDegree = h+j ∧ bracketForm (R+d) h p q = C (-(B : K))*v ∧
      bracketForm (R+d) (R+d+h-((A : ℚ)-B+a)) p v = 0 := by
  obtain ⟨H,T,t,hH,hne,hzero,hray⟩ := chart_off_ray hc hj hB hf hg D hγ z
  obtain ⟨e,he⟩ := lead_exists a (by norm_num : (-1:ℚ) ≠ 0) hne
  refine chart_last hR hB hf hH hF he hp ?_ hzero
  intro hz
  have h := align (hp ▸ hF.nz) he.nz hz
  rw [hD,hN] at h
  obtain ⟨j,hj',hh⟩ := he.upper (by norm_num)
  unfold wt at hj'
  exact hh (hray _ _ (shift_line (by omega : 0 < r) (by linarith) h))

lemma one_root [IsAlgClosed K] [DecidableEq K] (hr : 1 < r) (hcop : Nat.Coprime r s)
    (hγ : 0 < γ) (hprime : Nat.Coprime D γ) (hR : A ≤ R+B) (hB : 0 < B)
    {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Below A (-(B : ℚ)) R f) (hg : Below A (-(B : ℚ)) S g)
    (hF : Lead a (-1) d (chart A B R z f))
    (hp : face a (-1) d (chart A B R z f) = p)
    (hD : R+d = r*((D : ℚ)+a*γ)) (hN : p.natDegree = r*γ)
    (hd : 0 < (D : ℚ)+a*γ) (hσ : 0 < (A : ℚ)-B+a)
    (hq : q ≠ 0) (he : bracketForm (R+d) (s*((D : ℚ)+a*γ)) p q = 0) :
    p.roots.toFinset.card ≤ 1 := by
  by_contra! ht
  obtain ⟨U,V,h,T,j,hv,hw,h₁,h₂⟩ :=
    shifted_witness hr hγ hR hB hc hj hf hg hF hp hD hN
  have hc' : -(B : K) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hB.ne')
  have hpos : 0 < R+d := by
    rw [hD]
    exact mul_pos (by exact_mod_cast (by omega : 0 < r)) hd
  have hp' : p ≠ 0 := hp ▸ hF.nz
  have hal := aligned_degree hc' hpos hσ hp' hv h₁ h₂ ht
  rw [hD,hN] at hal
  obtain ⟨n,rfl⟩ := effective_degree (by omega : 0 < r) hγ hprime hw hal
  rw [hD] at h₁ h₂ he
  exact forbidden_degree hc' hd hσ hp' hv hq hr hcop h₁ h₂ he ht
section CriticalArithmetic
variable {m D γ r s : ℕ}

/-- At an actual tie the effective degree and the bracket weight
are both strictly positive. -/
lemma positive_effective (hr : 1 < r) (hγ : 0 < γ) (hD : D < m*γ)
    (h : (m : ℚ)+a ≤ (r+s : ℚ)*(D+a*γ)) :
    0 < (m : ℚ)+a ∧ 0 < (D : ℚ)+a*γ := by
  have hd : (D : ℚ) < m*(γ : ℚ) := by exact_mod_cast hD
  have hr' : (0 : ℚ) < r+s := by exact_mod_cast (by omega : 0 < r+s)
  have hx : (1 : ℚ) ≤ (r+s : ℚ)*γ := by
    exact_mod_cast Nat.mul_pos (by omega : 0 < r+s) hγ
  have hm : 0 < (m : ℚ)+a := by
    by_contra! hn
    linarith [mul_lt_mul_of_pos_left hd hr',mul_le_mul_of_nonpos_right hx hn]
  exact ⟨hm,pos_of_mul_pos_right (hm.trans_le h) hr'.le⟩

lemma critical_gap (hs : 1 < s) (hγ : 0 < γ)
    (hD : m*γ ≤ D+γ) (hd : 0 < (D : ℚ)+a*γ)
    (he : (m : ℚ)+a = (r+s : ℚ)*(D+a*γ)) :
    (r : ℚ)*(D+a*γ) < 1 := by
  have h₁ : (m : ℚ)*(γ : ℚ) ≤ D+(γ : ℚ) := by exact_mod_cast hD
  have h₂ : (1 : ℚ) < (s : ℚ)*γ := by
    exact_mod_cast lt_of_lt_of_le hs (Nat.le_mul_of_pos_right s hγ)
  have h₃ : (0 : ℚ) < γ := by exact_mod_cast hγ
  apply lt_of_mul_lt_mul_right _ h₃.le
  linarith [mul_lt_mul_of_pos_right h₂ hd,congrArg (fun t => t*(γ : ℚ)) he]
omit [CharZero K] in
lemma critical_zero (hr : 1 < r) (hs : 1 < s) (hγ : 0 < γ)
    (hD : m*γ ≤ D+γ) (hd : 0 < (D : ℚ)+a*γ)
    (he : (m : ℚ)+a = (r+s : ℚ)*(D+a*γ))
    (hf : Below a (-1) (r*wt a (-1) γ 0) f) :
    (face a (-1) (r*wt a (-1) γ 0) f).coeff 0 = 0 := by
  by_contra hx
  obtain ⟨j,hj,_⟩ := hf.of_face_coeff (by norm_num) hx
  simp [wt] at hj
  have hl := critical_gap hs hγ hD hd he
  have hr' : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
  have hlt : (j : ℚ) < r*(D : ℚ) := by linarith [mul_pos hr' hd]
  have hlt' : j < r*D := by exact_mod_cast hlt
  have hle : (j : ℚ)+1 ≤ r*(D : ℚ) := by exact_mod_cast hlt'
  linarith
end CriticalArithmetic
omit [CharZero K] in
lemma scaled_support {T : ℕ} {c : K} (hc : c ≠ 0)
    (hs : scaledBracket R S F G = cell 0 T c) :
    (∃ j : ℕ, (F.coeff 0).coeff j ≠ 0) ∨ (∃ j : ℕ, (G.coeff 0).coeff j ≠ 0) := by
  by_contra! h
  have hf : F.coeff 0 = 0 := by ext i; exact h.1 i
  have hg : G.coeff 0 = 0 := by ext i; exact h.2 i
  have he := congrArg (fun p : Plane K => p.coeff 0) hs
  simp [scaledBracket,jac,dy_coeff,hf,hg,cell] at he
  exact hc (by simpa using congrArg (fun p : K[X] => p.coeff T) he.symm)
omit [CharZero K] in
lemma scaled_line {T : ℕ} {c : K} (hc : c ≠ 0)
    (hs : scaledBracket R S F G = cell 0 T c)
    (hr : 1 < r) (hs' : 1 < s) (hγ : 0 < γ)
    (hf : Anchor b (-1) r γ 0 F) (hg : Anchor b (-1) s γ 0 G) :
    ∃ a : ℚ, a < b ∧ Crest a (-1) r γ 0 F ∧ Crest a (-1) s γ 0 G ∧
      ((face a (-1) (r*wt a (-1) γ 0) F).natTrailingDegree < r*γ ∨
       (face a (-1) (s*wt a (-1) γ 0) G).natTrailingDegree < s*γ) := by
  let U := choices F (-1) (r*γ) (r*0) ∪ choices G (-1) (s*γ) (s*0)
  have hU : U.Nonempty := by
    rcases scaled_support hc hs with ⟨j,h⟩|⟨j,h⟩
    · exact ⟨_,Finset.mem_union_left _ (mem_choices.mpr
        ⟨0,j,Nat.mul_pos (by omega) hγ,h,rfl⟩)⟩
    exact ⟨_,Finset.mem_union_right _ (mem_choices.mpr
      ⟨0,j,Nat.mul_pos (by omega) hγ,h,rfl⟩)⟩
  let a := U.max' hU
  have hsel := Finset.mem_union.mp (U.max'_mem hU)
  have ha : a < b := hsel.elim hf.smaller hg.smaller
  have hb : (-1 : ℚ) ≠ 0 := by norm_num
  have hp := hf.move ha hb (fun _ h => Finset.le_max' U _ (Finset.mem_union_left _ h))
  have hq := hg.move ha hb (fun _ h => Finset.le_max' U _ (Finset.mem_union_right _ h))
  exact ⟨a,ha,hp,hq,hsel.imp (hp.tie hb) (hq.tie hb)⟩

lemma effective_eq (r D γ : ℕ) (a : ℚ) :
    (↑(r*D : ℕ) : ℚ) + r*wt a (-1) γ 0 = r*((D : ℚ)+a*γ) := by
  simp [wt]
  ring

lemma scaled_leading {T : ℕ} {c : K} (hc : c ≠ 0)
    (hscl : scaledBracket (r*D) (s*D) F G = cell 0 T c)
    (hT : T+m = r*D+s*D) (hr : 1 < r) (hs : 1 < s) (hγ : 0 < γ)
    (hD : D < m*γ) (hD' : m*γ ≤ D+γ)
    (hf : Crest a (-1) r γ 0 F) (hg : Crest a (-1) s γ 0 G) :
    0 < (m : ℚ)+a ∧ 0 < (D : ℚ)+a*γ ∧
    bracketForm (↑(r*D : ℕ)+r*wt a (-1) γ 0) (s*((D : ℚ)+a*γ))
        (face a (-1) (r*wt a (-1) γ 0) F) (face a (-1) (s*wt a (-1) γ 0) G) = 0 := by
  have hbound := hf.bound.scaled (r*D) (s*D) hg.bound
  have he := hf.bound.scaled_face (r*D) (s*D) hg.bound
  rw [hscl] at hbound
  rw [hscl,face_cell,effective_eq s] at he
  have hh := hbound 0 T (by simpa [cell])
  have hT' : (T : ℚ)+m = r*(D : ℚ)+s*(D : ℚ) := by exact_mod_cast hT
  have h : (m : ℚ)+a ≤ (r+s : ℚ)*(D+a*γ) := by
    simp only [wt,Nat.cast_zero,mul_zero,add_zero] at hh
    linarith
  obtain ⟨hm,hd⟩ := positive_effective hr hγ hD h
  refine ⟨hm,hd,?_⟩
  split_ifs at he with ht
  · have heq : (m : ℚ)+a = (r+s : ℚ)*(D+a*γ) := by
      simp only [wt,Nat.cast_zero,mul_zero,add_zero] at ht
      linarith
    have hp := critical_zero hr hs hγ hD' hd heq hf.bound
    have hq := critical_zero hs hr hγ hD' hd (by rwa [add_comm (s : ℚ)]) hg.bound
    have h₀ := congrArg (fun p : K[X] => p.coeff 0) he
    simp [bracketForm,hp,hq,hc] at h₀
  exact neg_eq_zero.mp he.symm

lemma full_translation [IsAlgClosed K] [DecidableEq K] (hr : 1 < r) (hs : 1 < s)
    (hγ : 0 < γ) (hd : 0 < d)
    (hp : p.natDegree = r*γ) (hq : q.natDegree = s*γ)
    (he : bracketForm (r*d) (s*d) p q = 0)
    (ht : p.natTrailingDegree < r*γ ∨ q.natTrailingDegree < s*γ)
    (hm : p.roots.toFinset.card ≤ 1) :
    p.coeff (r*γ-1) ≠ 0 ∧
    ∃ x : K, r*γ ≤ (taylor x p).natTrailingDegree ∧ s*γ ≤ (taylor x q).natTrailingDegree := by
  have h₁ : 0 < r*γ := Nat.mul_pos (by omega) hγ
  have h₂ : 0 < s*γ := Nat.mul_pos (by omega) hγ
  obtain ⟨x,hx⟩ := large_root (by omega : 0 < p.natDegree) hm
  rw [hp,one_mul] at hx
  have hp' := ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree)
  have hq' := ne_zero_of_natDegree_gt (by omega : 0 < q.natDegree)
  have he' := congrArg (taylor x) he
  rw [taylor_bracket,map_zero] at he'
  have hal := align_trailing (mt (taylor_eq_zero x p).mp hp')
    (mt (taylor_eq_zero x q).mp hq') he'
  have hy : s*γ ≤ (taylor x q).natTrailingDegree := by
    have hr' : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
    have hx' : (r : ℚ)*γ ≤ (taylor x p).natTrailingDegree := by exact_mod_cast hx
    have : (s : ℚ)*γ ≤ (taylor x q).natTrailingDegree := by
      apply le_of_mul_le_mul_left _ (mul_pos hr' hd)
      linarith [mul_le_mul_of_nonneg_left hx' (show 0 ≤ s*d by positivity)]
    exact_mod_cast this
  have hne : x ≠ 0 := by
    rintro rfl
    rw [taylor_zero] at hx hy
    exact ht.elim (not_lt.mpr hx) (not_lt.mpr hy)
  refine ⟨?_,x,hx,hy⟩
  intro h
  have hz : (taylor x p).coeff (r*γ-1) = 0 :=
    coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  rw [next_taylor h₁ hp,h,zero_add] at hz
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr h₁.ne')
    (leadingCoeff_ne_zero.mpr hp')) hne hz
omit [CharZero K] in
lemma integral_slope (hr : 1 < r) (hγ : 0 < γ)
    (hf : Crest a (-1) r γ 0 f)
    (h : (face a (-1) (r*wt a (-1) γ 0) f).coeff (r*γ-1) ≠ 0) :
    ∃ n : ℕ, a = -(n : ℚ) := by
  obtain ⟨n,hn,_⟩ := hf.bound.of_face_coeff (by norm_num) h
  have hr' : 1 ≤ r*γ := Nat.mul_pos (by omega) hγ
  rw [wt,wt,Nat.cast_sub hr',Nat.cast_mul,Nat.cast_one,Nat.cast_zero] at hn
  exact ⟨n,by linarith⟩
section WeightedTranslation
omit [CharZero K]

lemma translate_X (n : ℕ) (x : K) :
    Below (-(n : ℚ)) (-1) (-n : ℚ) (X + C (monomial n x)) ∧
    face (-(n : ℚ)) (-1) (-n : ℚ) (X + C (monomial n x)) = X + C x := by
  have he : X + C (monomial n x) = cell 1 0 1 + cell 0 n x := by
    simp [cell,← C_mul_X_pow_eq_monomial]
  rw [he,face_add,face_cell,face_cell]
  refine ⟨(Below.atom _ _ _ (by simp [wt])).add (Below.atom _ _ _ (by simp [wt])),?_⟩
  simp [wt,← C_mul_X_pow_eq_monomial]

lemma weighted_translation (hf : Below (-(n : ℚ)) (-1) d f) (t : K) :
    Below (-(n : ℚ)) (-1) d (taylor (monomial n t) f) ∧
    face (-(n : ℚ)) (-1) d (taylor (monomial n t) f) =
      taylor t (face (-(n : ℚ)) (-1) d f) := by
  refine hf.induction (P := fun p => Below (-(n : ℚ)) (-1) d (taylor (monomial n t) p) ∧
    face (-(n : ℚ)) (-1) d (taylor (monomial n t) p) =
      taylor t (face (-(n : ℚ)) (-1) d p)) ?_ ?_ ?_
  · rw [map_zero,face_zero,map_zero]
    exact ⟨Below.zero _ _ _,rfl⟩
  · intro p q _ _ hp hq
    rw [map_add,face_add,face_add,map_add,hp.2,hq.2]
    exact ⟨hp.1.add hq.1,rfl⟩
  intro i j c hw
  have h : taylor (monomial n t) (cell i j c) =
      cell 0 j c * (X + C (monomial n t))^i := by
    simp [cell,← C_mul_X_pow_eq_monomial,taylor_mul,taylor_pow]
  have hb : Below (-(n : ℚ)) (-1) (d-i*(-(n : ℚ))) (cell 0 j c) :=
    Below.atom _ _ _ (by norm_num [wt] at hw ⊢; linarith)
  obtain ⟨hX,hX'⟩ := translate_X n t
  have he : d - i*(-(n : ℚ)) + i*(-(n : ℚ)) = d := by ring
  rw [h,face_cell i j c]
  refine ⟨by simpa only [he] using hb.mul (hX.pow i),?_⟩
  have hf' := hb.mul_face (hX.pow i)
  rw [he,hX.pow_face,hX',face_cell] at hf'
  rw [hf']
  split_ifs with h₁ h₂ h₂
  · simp [← C_mul_X_pow_eq_monomial,taylor_mul,taylor_pow]
  · norm_num [wt] at h₁ h₂
    exfalso; apply h₂; linarith
  · norm_num [wt] at h₁ h₂
    exfalso; apply h₁; linarith
  simp
end WeightedTranslation
omit [CharZero K] in
lemma Crest.translate (hf : Crest (-(n : ℚ)) (-1) r γ 0 (chart A B R z f))
    {x : K} (ht : r*γ ≤ (taylor x (face (-(n : ℚ)) (-1)
      (r*wt (-(n : ℚ)) (-1) γ 0) (chart A B R z f))).natTrailingDegree)
    (h : 0 < r*γ) :
    Anchor (-(n : ℚ)) (-1) r γ 0 (chart A B R (monomial n x+z) f) := by
  obtain ⟨hb,he⟩ := weighted_translation hf.bound x
  have htay : chart A B R (monomial n x+z) f = taylor (monomial n x) (chart A B R z f) := by
    rw [chart_def,chart_def,taylor_taylor]
  rw [htay]
  have hb' : (-(1:ℚ)) ≠ 0 := by norm_num
  have hd : (taylor x (face (-(n : ℚ)) (-1) (r*wt (-(n : ℚ)) (-1) γ 0)
      (chart A B R z f))).natDegree = r*γ := by rw [natDegree_taylor,hf.degree]
  refine ⟨hb,?_,?_⟩
  · rw [← hb.face_coeff hb' (wt_scale _ _ r γ 0),he,← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (hd.symm ▸ h))
  intro i j hi hij
  refine lt_of_le_of_ne (hb i j hij) ?_
  intro hw
  rw [← hb.face_coeff hb' hw,he] at hij
  exact hij (coeff_eq_zero_of_lt_natTrailingDegree (hi.trans_le ht))

/-- In the absence of a gap or a common factor the next tie can always
be removed, and must have a strictly larger integral cost less than m. -/
lemma advance [IsAlgClosed K] (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (hγ : 0 < γ) (hprime : Nat.Coprime D γ) (hB : 0 < B) (hA : m+B = A)
    (hm : m ≤ D) (hD : D < m*γ) (hD' : m*γ ≤ D+γ)
    {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Below A (-(B : ℚ)) ↑(r*D : ℕ) f) (hg : Below A (-(B : ℚ)) ↑(s*D : ℕ) g)
    (hF : Anchor (-(n : ℚ)) (-1) r γ 0 (chart A B (r*D) z f))
    (hG : Anchor (-(n : ℚ)) (-1) s γ 0 (chart A B (s*D) z g)) :
    ∃ (n' : ℕ) (z' : K[X]), n < n' ∧ n' < m ∧
      Anchor (-(n' : ℚ)) (-1) r γ 0 (chart A B (r*D) z' f) ∧
      Anchor (-(n' : ℚ)) (-1) s γ 0 (chart A B (s*D) z' g) := by
  classical
  have hR : m ≤ r*D := hm.trans (Nat.le_mul_of_pos_left _ (by omega))
  let T := r*D+s*D-m
  have hT : T+m = r*D+s*D := by unfold T; omega
  have hscl := chart_pair (by omega : A+T = r*D+s*D+B) hf hg z hj
  have hc' : (B : K)*c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hB.ne') hc
  obtain ⟨a,ha,hp,hq,ht⟩ := scaled_line hc' hscl hr hs hγ hF hG
  obtain ⟨hm',hd,he⟩ := scaled_leading hc' hscl hT hr hs hγ hD hD' hp hq
  have hσ : 0 < (A : ℚ)-B+a := by rw [← hA,Nat.cast_add,add_sub_cancel_right]; exact hm'
  have hb : (-1 : ℚ) ≠ 0 := by norm_num
  have hcard := one_root hr hcop hγ hprime (by omega) hB hc hj hf hg (hp.lead hb)
    rfl (effective_eq _ _ _ _) hp.degree hd hσ (hq.lead hb).nz he
  rw [effective_eq] at he
  obtain ⟨hprev,x,hx,hy⟩ := full_translation hr hs hγ hd hp.degree hq.degree he ht hcard
  obtain ⟨n',rfl⟩ := integral_slope hr hγ hp hprev
  refine ⟨n',monomial n' x + z,?_,?_,hp.translate hx (Nat.mul_pos (by omega) hγ),
    hq.translate hy (Nat.mul_pos (by omega) hγ)⟩
  · exact_mod_cast (neg_lt_neg_iff.mp ha)
  have h : (n' : ℚ) < m := by linarith
  exact_mod_cast h

lemma chart_obstruction [IsAlgClosed K] (hr : 1 < r) (hs : 1 < s)
    (hcop : Nat.Coprime r s) (hγ : 0 < γ) (hB : 0 < B) (hA : m+B = A)
    (hm : m ≤ D) (hD : D < m*γ)
    {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Below A (-(B : ℚ)) ↑(r*D : ℕ) f) (hg : Below A (-(B : ℚ)) ↑(s*D : ℕ) g)
    (hF : Anchor (-(n : ℚ)) (-1) r γ 0 (chart A B (r*D) z f))
    (hG : Anchor (-(n : ℚ)) (-1) s γ 0 (chart A B (s*D) z g)) :
    ¬ Nat.Coprime D γ ∨ D+γ < m*γ := by
  by_contra! h
  obtain ⟨hprime,hD'⟩ := h
  generalize hj' : m-n = j
  induction j using Nat.strong_induction_on generalizing n z with
  | h j ih =>
    obtain ⟨n',z',hn',hn'',hf',hg'⟩ :=
      advance hr hs hcop hγ hprime hB hA hm hD hD' hc hj hf hg hF hG
    exact ih (m-n') (by omega) hf' hg' rfl
section Initial
omit [CharZero K]

lemma raw_first (hf : Below A (-(B : ℚ)) R f) :
    face 0 (-1) 0 (raw A B R f) = face A (-(B : ℚ)) R f := by
  refine hf.induction (P := fun p => face 0 (-1) 0 (raw A B R p) =
    face A (-(B : ℚ)) R p) ?_ ?_ ?_
  · simp [raw_zero,face_zero]
  · intro p q _ _ hp hq
    rw [raw_add,face_add,face_add,hp,hq]
  intro i j c h
  rw [raw_cell,face_cell,face_cell]
  have he : wt 0 (-1) i (R+B*j-A*i) = 0 ↔ wt A (-(B : ℚ)) i j = R := by
    have hh := index_le h
    rw [wt,wt,Nat.cast_sub hh]
    push_cast
    constructor <;> intro h₁ <;> linarith
  simp only [he]

lemma first_bound (f : Plane K) : Below 0 (-1) 0 f := by
  intro i j _
  simp [wt]

lemma chart_first (hf : Below A (-(B : ℚ)) R f) (x : K) :
    face 0 (-1) 0 (chart A B R (C x) f) = taylor x (face A (-(B : ℚ)) R f) := by
  have h : Below (-(↑(0 : ℕ) : ℚ)) (-1) 0 (raw A B R f) := by
    simpa using first_bound (raw A B R f)
  simpa [chart_def,raw_first hf] using (weighted_translation h x).2

lemma chart_initial (hf : Lead A (-(B : ℚ)) R f) {x : K}
    (ht : (taylor x (face A (-(B : ℚ)) R f)).natTrailingDegree = r*γ) :
    Anchor (-(↑(0 : ℕ) : ℚ)) (-1) r γ 0 (chart A B R (C x) f) := by
  simp only [Nat.cast_zero,neg_zero]
  have hb := first_bound (chart A B R (C x) f)
  have he := chart_first hf.bound x
  have hzero : r*wt 0 (-1) γ 0 = 0 := by simp [wt]
  refine ⟨by rwa [hzero],?_,?_⟩
  · rw [← hb.face_coeff (by norm_num) (show wt 0 (-1) (r*γ) (r*0) = 0 by simp [wt]),
      he,← ht]
    exact coeff_natTrailingDegree_ne_zero.mpr (mt (taylor_eq_zero x _).mp hf.nz)
  intro i j hi h
  rw [hzero]
  refine lt_of_le_of_ne (hb _ _ h) ?_
  intro hw
  rw [← hb.face_coeff (by norm_num) hw,he] at h
  exact h (coeff_eq_zero_of_lt_natTrailingDegree (by omega))
end Initial

/-- A necessary condition at every nonzero root of large multiplicity.
The same condition also holds at zero when its order is large enough. -/
theorem root_obstruction [IsAlgClosed K] (hr : 1 < r) (hs : 1 < s)
    (hcop : Nat.Coprime r s) (hγ : 0 < γ) (hB : 0 < B) (hA : m+B = A)
    (hm : m ≤ D) (hD : D < m*γ)
    {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Lead A (-(B : ℚ)) ↑(r*D : ℕ) f) (hg : Lead A (-(B : ℚ)) ↑(s*D : ℕ) g)
    {x : K}
    (hx : (taylor x (face A (-(B : ℚ)) ↑(r*D : ℕ) f)).natTrailingDegree = r*γ)
    (hy : (taylor x (face A (-(B : ℚ)) ↑(s*D : ℕ) g)).natTrailingDegree = s*γ) :
    ¬ Nat.Coprime D γ ∨ D+γ < m*γ :=
  chart_obstruction hr hs hcop hγ hB hA hm hD hc hj hf.bound hg.bound
    (chart_initial hf hx) (chart_initial hg hy)

def killLow (p : K[X]) : K[X] :=
  X*p.derivative-C (p.natTrailingDegree : K)*p
omit [CharZero K] in
lemma killLow_coeff (p : K[X]) (i : ℕ) :
    (killLow p).coeff i = p.coeff i * ((i : K)-p.natTrailingDegree) := by
  rw [killLow,coeff_sub,euler_coeff,coeff_C_mul]
  ring

lemma killLow_order {x : K} (hx : x ≠ 0) (hp : p ≠ 0)
    (h : (taylor x p).natTrailingDegree = n+1) :
    killLow p ≠ 0 ∧ (taylor x (killLow p)).natTrailingDegree = n := by
  have he : taylor x (killLow p) =
      X*(taylor x p).derivative + C x*(taylor x p).derivative -
        C (p.natTrailingDegree : K)*taylor x p := by
    rw [killLow,map_sub,taylor_mul,taylor_mul,taylor_C,taylor_X,deriv_taylor,add_mul]
  have aux (j : ℕ) (hj : j ≤ n) :
      (taylor x (killLow p)).coeff j = x*((taylor x p).coeff (j+1)*(j+1 : ℕ)) := by
    rw [he,coeff_sub,coeff_add,euler_coeff,coeff_C_mul,coeff_C_mul,coeff_derivative,
      coeff_eq_zero_of_lt_natTrailingDegree (by omega : j < (taylor x p).natTrailingDegree)]
    simp
  have hn : (taylor x (killLow p)).coeff n ≠ 0 := by
    rw [aux n le_rfl]
    refine mul_ne_zero hx (mul_ne_zero ?_ (Nat.cast_ne_zero.mpr (by omega)))
    rw [← h]
    exact coeff_natTrailingDegree_ne_zero.mpr (mt (taylor_eq_zero x _).mp hp)
  have hq : killLow p ≠ 0 := by intro hz; simp [hz] at hn
  refine ⟨hq,le_antisymm (natTrailingDegree_le_of_ne_zero hn) ?_⟩
  by_contra! ht
  apply coeff_natTrailingDegree_ne_zero.mpr (mt (taylor_eq_zero x _).mp hq)
  rw [aux _ ht.le,coeff_eq_zero_of_lt_natTrailingDegree (by omega :
    (taylor x (killLow p)).natTrailingDegree+1 < (taylor x p).natTrailingDegree)]
  simp

lemma gap_order {x : K} (hx : x ≠ 0) (hp : p ≠ 0)
    (hg : ∀ i j : ℕ, p.coeff i ≠ 0 → p.coeff j ≠ 0 → i < j → i+B ≤ j) :
    p.natTrailingDegree+B*(taylor x p).natTrailingDegree ≤ p.natDegree := by
  generalize h : (taylor x p).natTrailingDegree = n
  induction n generalizing p with
  | zero => simpa using natTrailingDegree_le_natDegree p
  | succ n ih =>
    obtain ⟨hq,ho⟩ := killLow_order hx hp h
    have sub (i : ℕ) (hi : (killLow p).coeff i ≠ 0) :
        p.coeff i ≠ 0 ∧ p.natTrailingDegree < i := by
      rw [killLow_coeff] at hi
      have h₁ := left_ne_zero_of_mul hi
      refine ⟨h₁,lt_of_le_of_ne (natTrailingDegree_le_of_ne_zero h₁) ?_⟩
      rintro rfl
      simp at hi
    have h₁ := sub _ (coeff_natTrailingDegree_ne_zero.mpr hq)
    have h₂ := sub _ (show (killLow p).coeff (killLow p).natDegree ≠ 0 by
      rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hq)
    have hmin := hg _ _ (coeff_natTrailingDegree_ne_zero.mpr hp) h₁.1 h₁.2
    have hmax := le_natDegree_of_ne_zero h₂.1
    have hh := ih hq (fun i j h₁ h₂ => hg i j (sub i h₁).1 (sub j h₂).1) ho
    rw [Nat.mul_succ]
    omega
omit [CharZero K] in
lemma root_over_average [IsAlgClosed K] [DecidableEq K]
    (h₀ : 0 < p.natTrailingDegree) (h₁ : m*p.natTrailingDegree < R)
    (h₂ : R*k = m*p.natDegree) (h₃ : p.roots.toFinset.card ≤ k) :
    ∃ x : K, x ≠ 0 ∧ R < m*(taylor x p).natTrailingDegree := by
  have hdr (x : K) : p.roots.count x = (taylor x p).natTrailingDegree := by
    rw [count_roots,rootMultiplicity_eq_natTrailingDegree,taylor_apply]
  by_contra! hx
  have hz : 0 ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset,← Multiset.count_pos,hdr,taylor_zero]
    exact h₀
  have hlt : ∑ x ∈ p.roots.toFinset, m*p.roots.count x <
      ∑ _x ∈ p.roots.toFinset, R := by
    refine Finset.sum_lt_sum ?_ ⟨0,hz,?_⟩
    · intro x _
      rw [hdr]
      by_cases h : x = 0
      · rw [h,taylor_zero]; exact h₁.le
      exact hx x h
    rwa [hdr,taylor_zero]
  rw [← Finset.mul_sum,p.roots.toFinset_sum_count_eq,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots,Finset.sum_const,smul_eq_mul,
    ← h₂,Nat.mul_comm R] at hlt
  exact hlt.not_ge (Nat.mul_le_mul_right R h₃)
omit [CharZero K] in
lemma old_site (hf : Below A (-(B : ℚ)) R f)
    (hB : 0 < B) (h : (face A (-(B : ℚ)) R f).coeff i ≠ 0) :
    ∃ j : ℕ, A*i = R+B*j ∧ (f.coeff i).coeff j ≠ 0 := by
  obtain ⟨j,hj,hc⟩ := hf.of_face_coeff
    (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hB.ne')) h
  unfold wt at hj
  have h' : (A : ℚ)*i = R+(B : ℚ)*j := by linarith
  exact ⟨j,by exact_mod_cast h',hc⟩

lemma old_span (hf : Lead A (-(B : ℚ)) R f) (hB : 0 < B)
    (hab : Nat.Coprime A B) {x : K} (hx : x ≠ 0) :
    R + A*(B*(taylor x (face A (-(B : ℚ)) R f)).natTrailingDegree) ≤
      A*(face A (-(B : ℚ)) R f).natDegree := by
  let p := face A (-(B : ℚ)) R f
  have hh (i j : ℕ) (hi : p.coeff i ≠ 0) (hj : p.coeff j ≠ 0) (hij : i < j) :
      i+B ≤ j := by
    obtain ⟨y,hy,_⟩ := old_site hf.bound hB hi
    obtain ⟨z,hz,_⟩ := old_site hf.bound hB hj
    have hd : B ∣ A*(j-i) := by
      refine ⟨z-y,?_⟩
      rw [Nat.mul_sub,Nat.mul_sub,hy,hz]
      omega
    have hdiv := hab.symm.dvd_of_dvd_mul_left hd
    have := Nat.le_of_dvd (show 0 < j-i by omega) hdiv
    omega
  have h₁ := gap_order hx hf.nz hh
  obtain ⟨_,he,_⟩ := old_site hf.bound hB (coeff_natTrailingDegree_ne_zero.mpr hf.nz)
  have h₂ := Nat.mul_le_mul_left A h₁
  rw [Nat.mul_add,he] at h₂
  omega

lemma root_orders (hr : 1 < r) (hs : 1 < s)
    (hA : m+B = A) (hm : 0 < m) (hD : m ≤ D)
    {c : K} (hj : jac f g = C (C c))
    (hf : Lead A (-(B : ℚ)) ↑(r*D : ℕ) f) (hg : Lead A (-(B : ℚ)) ↑(s*D : ℕ) g) :
    s*(face A (-(B : ℚ)) ↑(r*D : ℕ) f).natDegree =
      r*(face A (-(B : ℚ)) ↑(s*D : ℕ) g).natDegree ∧
    ∀ x : K, s*(taylor x (face A (-(B : ℚ)) ↑(r*D : ℕ) f)).natTrailingDegree =
      r*(taylor x (face A (-(B : ℚ)) ↑(s*D : ℕ) g)).natTrailingDegree := by
  have hpos : (0 : ℚ) < D := by exact_mod_cast (by omega : 0 < D)
  have hd : (A : ℚ) + -(B : ℚ) < r*(D : ℚ)+s*(D : ℚ) := by
    have hx : m < r*D + s*D :=
      lt_of_le_of_lt (hD.trans (Nat.le_mul_of_pos_left _ (by omega)))
        (Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) (by omega)))
    rw [← hA,Nat.cast_add,add_neg_cancel_right]
    exact_mod_cast hx
  simp only [Nat.cast_mul] at hf hg ⊢
  have he := face_relation hpos hd hf.bound hg.bound hj
  refine ⟨degree_relation hf.nz hg.nz he,?_⟩
  intro x
  have hconst (n : ℕ) : taylor x (n : K[X]) = n := by rw [← C_eq_natCast,taylor_C]
  have h := congrArg (taylor x) he
  simp only [taylor_mul,hconst,← deriv_taylor] at h
  exact order_ratio (mt (taylor_eq_zero x _).mp hf.nz)
    (mt (taylor_eq_zero x _).mp hg.nz) h

theorem necessary_root [IsAlgClosed K] (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (hA : m+B = A) (hm : 0 < m) (hB : 0 < B) (hab : Nat.Coprime A B) (hD : A ≤ D)
    {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Lead A (-(B : ℚ)) ↑(r*D : ℕ) f) (hg : Lead A (-(B : ℚ)) ↑(s*D : ℕ) g)
    (hlo : m*(face A (-(B : ℚ)) ↑(r*D : ℕ) f).natTrailingDegree < r*D)
    (hhi : r*D < m*(face A (-(B : ℚ)) ↑(r*D : ℕ) f).natDegree) :
    ∃ u k γ : ℕ, (face A (-(B : ℚ)) ↑(r*D : ℕ) f).natDegree = r*u ∧ 2 ≤ k ∧
      D*k = m*u ∧ D < m*γ ∧ D + A*(B*γ) ≤ A*u ∧
      ∃ x : K, x ≠ 0 ∧
        (taylor x (face A (-(B : ℚ)) ↑(r*D : ℕ) f)).natTrailingDegree = r*γ ∧
        (taylor x (face A (-(B : ℚ)) ↑(s*D : ℕ) g)).natTrailingDegree = s*γ := by
  classical
  have hr' : 0 < r := by omega
  have hrD : 0 < r*D := Nat.mul_pos hr' (by omega)
  have hb : -(B : ℚ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hB.ne')
  let p := face A (-(B : ℚ)) ↑(r*D : ℕ) f
  obtain ⟨_,h0,_⟩ := old_site hf.bound hB (coeff_natTrailingDegree_ne_zero.mpr hf.nz)
  have h₀ : 0 < p.natTrailingDegree := by
    have h : 0 < A*p.natTrailingDegree := by rw [h0]; omega
    exact Nat.pos_of_mul_pos_left h
  have hmany := at_least_two h₀ (Nat.lt_of_mul_lt_mul_left (hlo.trans hhi))
  obtain ⟨v,hv,_⟩ := hf.upper hb
  have hm' : (A : ℚ)+ -(B : ℚ) = m := by rw [← hA,Nat.cast_add,add_neg_cancel_right]
  obtain ⟨k,hk,hd⟩ := face_size hc hj hf (by exact_mod_cast hrD) hb
    (by rw [hm']; exact_mod_cast hm) rfl hv
  obtain ⟨hk',he,_⟩ := hd.resolve_left (by intro h; rw [h] at hk; exact hmany.not_ge hk)
  rw [hm'] at he
  have he' : r*D*k = m*p.natDegree := by exact_mod_cast he
  obtain ⟨hdeg,hord⟩ := root_orders hr hs hA hm (by omega) hj hf hg
  obtain ⟨u,hu,_⟩ := split_ratio hr' hcop hdeg
  obtain ⟨x,hx,hx'⟩ := root_over_average h₀ hlo he' hk
  obtain ⟨γ,hγ,hγ'⟩ := split_ratio hr' hcop (hord x)
  have hspan := old_span hf hB hab hx
  change p.natDegree = r*u at hu
  change (taylor x p).natTrailingDegree = r*γ at hγ
  rw [hγ] at hx'
  rw [hu] at he'
  refine ⟨u,k,γ,hu,hk',?_,?_,?_,x,hx,hγ,hγ'⟩
  · rw [Nat.mul_assoc,Nat.mul_left_comm m] at he'
    exact Nat.eq_of_mul_eq_mul_left hr' he'
  · rw [Nat.mul_left_comm m] at hx'
    exact Nat.lt_of_mul_lt_mul_left hx'
  change r*D + A*(B*(taylor x p).natTrailingDegree) ≤ A*p.natDegree at hspan
  rw [hγ,hu,Nat.mul_left_comm B,Nat.mul_left_comm A,Nat.mul_left_comm A r u,
    ← Nat.mul_add] at hspan
  exact Nat.le_of_mul_le_mul_left hspan hr'

lemma corner_arithmetic (hA : m+B = A) (hm : 0 < m) (hB : 0 < B)
    (hD : A ≤ D) (hk : 2 ≤ k) (he : D*k = m*u)
    (hg : D < m*γ) (hw : D + A*(B*γ) ≤ A*u)
    (ht : ¬ Nat.Coprime D γ ∨ D+γ < m*γ) :
    4 ≤ u ∧ 16*B+D ≤ (A+B)*u := by
  have hgp : 2 ≤ γ := by
    by_contra! h
    have := Nat.mul_le_mul_left m (show γ ≤ 1 by omega)
    omega
  have hku : k < u := by
    apply Nat.lt_of_mul_lt_mul_left (a := m)
    rw [← he]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hdu : D < m*u := by
    rw [← he]
    exact lt_mul_of_one_lt_right (by omega) (by omega)
  have hgu : B*γ < u :=
    Nat.lt_of_mul_lt_mul_left (show A*(B*γ) < A*u by omega)
  have hgu' := (Nat.le_mul_of_pos_left γ hB).trans_lt hgu
  have hu : 4 ≤ u := by
    by_contra! h
    obtain ⟨rfl,rfl,rfl⟩ : u = 3 ∧ k = 2 ∧ γ = 2 := by omega
    have hB' : B = 1 := by omega
    subst B
    rw [one_mul] at hw
    have hD' : D = 3 := by omega
    subst D
    exact ht.elim (fun hc => hc (by decide)) (by omega)
  refine ⟨hu,?_⟩
  by_contra! h
  have hu' : u ≤ 7 := by
    have h' : B*(2*u) < B*16 := by
      rw [← hA] at h
      nlinarith
    have := Nat.lt_of_mul_lt_mul_left h'
    omega
  have hs : u + A*γ < 16 := by
    apply Nat.lt_of_mul_lt_mul_left (a := B)
    nlinarith
  have ha₂ : 2 ≤ A := by omega
  have ha₅ : A ≤ 5 := by
    have := Nat.mul_le_mul_left A hgp
    omega
  have hg₅ : γ ≤ 5 := by
    have := Nat.mul_le_mul_right γ ha₂
    omega
  have hb₃ : B ≤ 3 := by
    have := Nat.mul_le_mul_left B hgp
    omega
  have hm₄ : m ≤ 4 := by omega
  have hk₆ : k ≤ 6 := by omega
  interval_cases A <;> interval_cases γ <;> try omega
  all_goals interval_cases B <;> try omega
  all_goals interval_cases m <;> try omega
  all_goals interval_cases k <;> try omega
  all_goals interval_cases D <;> first | omega | exact ht.elim (fun hc => hc (by decide)) (by omega)

lemma primitive_chart {u v i j : ℕ} (hu : u < v) (hi : i < u) (hj : j < i) :
    ∃ A B m D t : ℕ, m+B = A ∧ 0 < m ∧ 0 < B ∧ Nat.Coprime A B ∧
      A ≤ D ∧ 0 < t ∧ v-j = t*A ∧ u-i = t*B ∧ A*i = D+B*j ∧
      A*u = D+B*v ∧ m*i < D ∧ D < m*u := by
  let t := Nat.gcd (v-j) (u-i)
  have ht : 0 < t := Nat.gcd_pos_of_pos_left _ (by omega)
  let A := (v-j)/t
  let B := (u-i)/t
  have hA : v-j = t*A := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hB : u-i = t*B := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hB' : 0 < B := Nat.pos_of_mul_pos_left (show 0 < t*B by omega)
  have hlt : B < A := Nat.lt_of_mul_lt_mul_left (show t*B < t*A by omega)
  have hA' : 0 < A := by omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hlt.le
  rw [add_comm] at hm
  have h₁ : B*j + A ≤ A*i := by
    have h := Nat.mul_le_mul_left A hj
    rw [Nat.mul_succ] at h
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right j hlt.le) A) h
  let D := A*i-B*j
  have hd : A*i = D+B*j := by unfold D; omega
  have hu' : A*u = D+B*v := by
    have h₁ : v = t*A+j := by omega
    have h₂ : u = t*B+i := by omega
    rw [h₁,h₂]
    nlinarith
  refine ⟨A,B,m,D,t,hm.symm,by omega,hB',Nat.coprime_div_gcd_div_gcd ht,
    by omega,ht,hA,hB,hd,hu',?_,?_⟩
  · rw [hm,Nat.add_mul] at hd
    have := Nat.mul_lt_mul_of_pos_left hj hB'
    omega
  rw [hm,Nat.add_mul] at hu'
  have := Nat.mul_lt_mul_of_pos_left hu hB'
  omega

lemma index_wt (h : A*i ≤ R+B*j) : wt A (-(B : ℚ)) i j ≤ R := by
  have h' : (A : ℚ)*i ≤ R+(B : ℚ)*j := by exact_mod_cast h
  unfold wt
  linarith

lemma index_wt_eq (h : A*i = D+B*j) (r : ℕ) :
    wt A (-(B : ℚ)) (r*i) (r*j) = ↑(r*D : ℕ) := by
  have h' : (A : ℚ)*i = D+(B : ℚ)*j := by exact_mod_cast h
  rw [wt_scale,wt,Nat.cast_mul]
  linear_combination r*h'
omit [CharZero K] in
lemma edge_facts {u v i j t : ℕ} (hB : 0 < B) (ht : 0 < t)
    (h₁ : v-j = t*A) (h₂ : u-i = t*B) (h₃ : A*i = D+B*j) (h₄ : A*u = D+B*v)
    (hw : (f.coeff (r*u)).coeff (r*v) ≠ 0 ∧ (f.coeff (r*i)).coeff (r*j) ≠ 0 ∧
      ∀ x y : ℕ, (f.coeff x).coeff y ≠ 0 →
        (v-j)*x+(u-i)*(r*v) ≤ (v-j)*(r*u)+(u-i)*y) :
    Lead A (-(B : ℚ)) ↑(r*D : ℕ) f ∧
      (face A (-(B : ℚ)) ↑(r*D : ℕ) f).natTrailingDegree ≤ r*i ∧
      r*u ≤ (face A (-(B : ℚ)) ↑(r*D : ℕ) f).natDegree := by
  have hb : -(B : ℚ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hB.ne')
  obtain ⟨hc,hd,h⟩ := hw
  have hf : Below A (-(B : ℚ)) ↑(r*D : ℕ) f := by
    intro x y hxy
    have hh := h x y hxy
    rw [h₁,h₂,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,
      ← Nat.mul_add,← Nat.mul_add] at hh
    have he := Nat.le_of_mul_le_mul_left hh ht
    rw [Nat.mul_left_comm A r,h₄,Nat.mul_add,Nat.mul_left_comm r B] at he
    exact index_wt (by omega)
  exact ⟨hf.lead hb (index_wt_eq h₄ r) hc,
    natTrailingDegree_le_of_ne_zero (by rwa [hf.face_coeff hb (index_wt_eq h₃ r)]),
    le_natDegree_of_ne_zero (by rwa [hf.face_coeff hb (index_wt_eq h₄ r)])⟩
omit [CharZero K] in
lemma expose_line {t M : ℕ} (hr : 1 < r) (h : Crossing f g r s t M) :
    ∃ A B m D : ℕ, m+B = A ∧ 0 < m ∧ 0 < B ∧ Nat.Coprime A B ∧ A ≤ D ∧
      Lead A (-(B : ℚ)) ↑(r*D : ℕ) f ∧ Lead A (-(B : ℚ)) ↑(s*D : ℕ) g ∧
      m*(face A (-(B : ℚ)) ↑(r*D : ℕ) f).natTrailingDegree < r*D ∧
      r*D < m*(face A (-(B : ℚ)) ↑(r*D : ℕ) f).natDegree := by
  obtain ⟨u,v,i,j,k,l,hu,hj,hk,hki,_,_,_,_,hw⟩ := h
  have hi : i < u := (Nat.le_mul_of_pos_left _ (by omega : 0 < k)).trans_lt hki
  obtain ⟨A,B,m,D,t',ha,hm,hb,hab,hD,ht,h₁,h₂,h₃,h₄,h₅,h₆⟩ := primitive_chart hu hi hj
  obtain ⟨hf,hlo,hhi⟩ := edge_facts hb ht h₁ h₂ h₃ h₄ (hw f r (.inl ⟨rfl,rfl⟩))
  have hg := (edge_facts hb ht h₁ h₂ h₃ h₄ (hw g s (.inr ⟨rfl,rfl⟩))).1
  refine ⟨A,B,m,D,ha,hm,hb,hab,hD,hf,hg,?_,?_⟩
  · refine lt_of_le_of_lt (Nat.mul_le_mul_left m hlo) ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left h₅ (by omega)
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left m hhi)
  rw [Nat.mul_left_comm m]
  exact Nat.mul_lt_mul_of_pos_left h₆ (by omega)
omit [CharZero K] in
lemma corner_fits (hB : 0 < B) (hf : Lead A (-(B : ℚ)) ↑(r*D : ℕ) f)
    (hu : (face A (-(B : ℚ)) ↑(r*D : ℕ) f).natDegree = r*u)
    (hu' : 4 ≤ u) (hsize : 16*B+D ≤ (A+B)*u) :
    r*4 ≤ f.natDegree ∧ r*16 ≤ f.natDegree+f.leadingCoeff.natTrailingDegree := by
  obtain ⟨j,hj,hc⟩ := old_site hf.bound hB
    (show (face A (-(B : ℚ)) ↑(r*D : ℕ) f).coeff (r*u) ≠ 0 by
      rw [← hu,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hf.nz)
  have hn := row_le.mp le_rfl _ _ hc
  have hlc : (f.coeff f.natDegree).coeff f.leadingCoeff.natTrailingDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact coeff_natTrailingDegree_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf.ne)
  have he := index_le (hf.bound _ _ hlc)
  have h₁ := Nat.mul_le_mul_left A hn
  have h₂ : j ≤ f.leadingCoeff.natTrailingDegree := by
    apply Nat.le_of_mul_le_mul_left _ hB
    omega
  have h₃ : r*16 ≤ r*u+j := by
    apply Nat.le_of_mul_le_mul_left _ hB
    have h := Nat.mul_le_mul_left r hsize
    nlinarith
  exact ⟨(Nat.mul_le_mul_left r hu').trans hn,h₃.trans (Nat.add_le_add hn h₂)⟩

/-- The second chart raises the lower bound on normalized corner size
from nine to sixteen. -/
theorem strong_crossing [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    {t M : ℕ} (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (h : Crossing f g r s t M) :
    r*4 ≤ f.natDegree ∧ r*16 ≤ f.natDegree+f.leadingCoeff.natTrailingDegree := by
  obtain ⟨A,B,m,D,ha,hm,hb,hab,hD,hf,hg,hlo,hhi⟩ := expose_line hr h
  obtain ⟨u,k,γ,hu,hk,he,hγ,hspan,x,_,hx,hy⟩ :=
    necessary_root hr hs hcop ha hm hb hab hD hc hj hf hg hlo hhi
  have hγ' : 0 < γ := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hγ)
  have ht := root_obstruction hr hs hcop hγ' hb ha (by omega) hγ hc hj hf hg hx hy
  obtain ⟨hu',hsize⟩ := corner_arithmetic ha hm hb hD hk he hγ hspan ht
  exact corner_fits hb hf hu hu' hsize

/-- If the last outer coefficient has degree at least the outer
degree, there is a root deep enough to start the lower-edge argument. -/
theorem high_degree [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (hu : 0 < u) (hn : f.natDegree = r*u) (hm : g.natDegree = s*u)
    {v : ℕ} (hl : f.leadingCoeff.natDegree = r*v) (huv : u ≤ v) :
    4 ≤ u ∧ 16 ≤ u+v := by
  have hr' : 0 < r := by omega
  have hpos : 0 < f.natDegree := by rw [hn]; exact Nat.mul_pos hr' hu
  obtain ⟨x,hx⟩ := high_root hc hj hpos (by rw [hn,hl]; exact Nat.mul_le_mul_left _ huv)
  let σ : K[X] →+* K[X] := (taylorAlgHom x).toRingHom
  have hi : Function.Injective σ := taylor_injective x
  have hσ : ∀ p : K[X], (σ p).derivative = σ p.derivative := deriv_taylor x
  have hj' : jac (f.map σ) (g.map σ) = C (C c) := by
    rw [jac_map σ hσ,hj,map_C]
    exact congrArg C (taylor_C x c)
  have hn' := (natDegree_map_eq_of_injective hi f).trans hn
  have hm' := (natDegree_map_eq_of_injective hi g).trans hm
  have hv : (f.map σ).natDegree ≤ (f.map σ).leadingCoeff.natTrailingDegree := by
    rw [natDegree_map_eq_of_injective hi,leadingCoeff_map_of_injective hi]
    exact hx
  have h := crossing hc hj' hr hs hcop hu hn' hm' hv
  obtain ⟨h₁,h₂⟩ := strong_crossing hc hj' hr hs hcop h
  have h₃ := h₂.trans (Nat.add_le_add_left
    (natTrailingDegree_le_natDegree (f.map σ).leadingCoeff) _)
  rw [hn'] at h₁ h₃
  rw [leadingCoeff_map_of_injective hi,show (σ f.leadingCoeff).natDegree =
    f.leadingCoeff.natDegree from natDegree_taylor _ _,hl,← Nat.mul_add] at h₃
  exact ⟨Nat.le_of_mul_le_mul_left h₁ hr',Nat.le_of_mul_le_mul_left h₃ hr'⟩
section Rectangles
variable {L W u v : ℕ} {A : ℚ}

def Reaches (K : Type*) [Field K] (r s L W : ℕ) : Prop :=
  ∃ (p q : Plane K) (c : K) (x y : ℕ), c ≠ 0 ∧ jac p q = C (C c) ∧
    0 < x ∧ x ≤ y ∧ x ≤ L ∧ x+y ≤ W ∧ p.natDegree = r*x ∧ q.natDegree = s*x ∧
    p.leadingCoeff.natDegree = r*y ∧ q.leadingCoeff.natDegree = s*y ∧ Rectangle p ∧ Rectangle q

lemma Reaches.minimum [IsAlgClosed K] (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (h : Reaches K r s L W) : 4 ≤ L ∧ 16 ≤ W := by
  obtain ⟨p,q,c,x,y,hc,hj,hx,hxy,hL,hW,hp,hq,hl,_⟩ := h
  obtain ⟨h₁,h₂⟩ := high_degree hc hj hr hs hcop hx hp hq hl hxy
  exact ⟨h₁.trans hL,h₂.trans hW⟩
omit [CharZero K] in
lemma reach_rectangle {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hu : 0 < u) (hv : 0 < v)
    (hf : Rectangle f) (hg : Rectangle g)
    (hn : f.natDegree = r*u) (hm : g.natDegree = s*u)
    (hl : f.leadingCoeff.natDegree = r*v) (hk : g.leadingCoeff.natDegree = s*v)
    (hL : u ≤ L) (hW : u+v ≤ W) : Reaches K r s L W := by
  rcases le_total u v with huv|hvu
  · exact ⟨f,g,c,u,v,hc,hj,hu,huv,hL,hW,hn,hm,hl,hk,hf,hg⟩
  obtain ⟨hp,hp',hpR⟩ :=
    transpose_rectangle hf (ne_zero_of_natDegree_gt
      (by rw [hn]; exact Nat.mul_pos (by omega) hu : 0 < f.natDegree))
  obtain ⟨hq,hq',hqR⟩ :=
    transpose_rectangle hg (ne_zero_of_natDegree_gt
      (by rw [hm]; exact Nat.mul_pos (by omega) hu : 0 < g.natDegree))
  exact ⟨transpose f,transpose g,-c,v,u,neg_ne_zero.mpr hc,transpose_jac hj,hv,hvu,
    hvu.trans hL,by omega,hp.trans hl,hq.trans hk,hp'.trans hn,hq'.trans hm,hpR,hqR⟩

lemma reach_centered [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s) (hu : 0 < u)
    (hn : f.natDegree = r*u) (hm : g.natDegree = s*u)
    (hl : f.leadingCoeff.natDegree = r*v) (hk : g.leadingCoeff.natDegree = s*v)
    (hL : u ≤ L) (hW : u+v ≤ W) (hnext : (f.coeff (r*u-1)).natDegree ≤ r*v) :
    Reaches K r s L W ∨ v = 0 ∧ UpperEdge K c r s u := by
  obtain ⟨n,hf⟩ := total_bound f
  obtain ⟨m,hg⟩ := total_bound g
  let A : ℚ := n + (m : ℚ) + 1
  have hA : 0 < A := by unfold A; positivity
  have h₁ := anchor_positive (Nat.mul_pos (by omega) hu) hn hl hf
    (show (n : ℚ) < A by unfold A; linarith [Nat.cast_nonneg (α := ℚ) m]) hA
  have h₂ := anchor_positive (Nat.mul_pos (by omega) hu) hm hk hg
    (show (m : ℚ) < A by unfold A; linarith [Nat.cast_nonneg (α := ℚ) n]) hA
  obtain ⟨a,_,hp,hq,ht⟩ := next_line hc hj hr hs hu one_ne_zero h₁ h₂
  rcases le_or_gt a 0 with ha|ha
  · have hr₁ := (top_row hA ha h₁ hp).1
    have hr₂ := (top_row hA ha h₂ hq).1
    have hv : 0 < v := by
      by_contra! h
      have h' : v = 0 := by omega
      rw [h',mul_zero] at hr₁ hr₂
      rcases (origin hc hj).2 with h|h
      · exact Nat.not_succ_le_zero 0 ((le_natDegree_of_ne_zero h).trans (hr₁ 0))
      exact Nat.not_succ_le_zero 0 ((le_natDegree_of_ne_zero h).trans (hr₂ 0))
    rw [← hl] at hr₁
    rw [← hk] at hr₂
    exact .inl (reach_rectangle hc hj hr hs hu hv hr₁ hr₂ hn hm hl hk hL hW)
  obtain ⟨i,j,hi,hj',he,ho,hp',hq'⟩ := positive_step hc hj hr hs hcop hu ha hp hq ht
  have h₃ : (face a 1 (r*wt a 1 u v) f).coeff (r*u-1) = 0 := by
    by_contra h
    obtain ⟨l,hl',hc'⟩ := crest_predecessor hp (Nat.mul_pos (by omega) hu) h
    have hle := (le_natDegree_of_ne_zero hc').trans hnext
    have : (l : ℚ) ≤ ↑(r*v : ℕ) := by exact_mod_cast hle
    linarith
  obtain ⟨rfl,ha'⟩ := crest_restriction hc hj ha (by omega) hu hp hi ho h₃
  exact .inr ⟨rfl,f,g,a,i,j,hj,ha,ha',hp,hq,h₃,hi,hj',he,ho,hp',hq'⟩

lemma reach_first [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s) (hu : 0 < u)
    (hn : f.natDegree = r*u) (hm : g.natDegree = s*u)
    (hl : f.leadingCoeff.natDegree = r*v) (hk : g.leadingCoeff.natDegree = s*v)
    (hL : u ≤ L) (hW : u+v ≤ W) : Reaches K r s L W ∨ v = 0 ∧ UpperEdge K c r s u := by
  obtain ⟨t,ht⟩ := center (Nat.mul_pos (by omega) hu) hn
  rw [hl] at ht
  have hj' : jac (taylor t f) (taylor t g) = C (C c) := by rw [jac_shift,hj,taylor_C]
  exact reach_centered hc hj' hr hs hcop hu ((natDegree_taylor _ _).trans hn)
    ((natDegree_taylor _ _).trans hm) (by rwa [leadingCoeff_taylor])
    (by rwa [leadingCoeff_taylor]) hL hW ht

lemma reach_last [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s) (hu : 0 < u) (hv : 0 < v)
    (hA : 0 < A) (hA' : A ≤ 1) (hf : Anchor A 1 r u v f) (hg : Anchor A 1 s u v g)
    (hL : u+v ≤ L) (hW : u+v ≤ W) : Reaches K r s L W := by
  obtain ⟨a,ha',hp,hq,ht⟩ := next_line hc hj hr hs hu one_ne_zero hf hg
  rcases le_or_gt a 0 with ha|ha
  · obtain ⟨hn,hl⟩ := (top_row hA ha hf hp).2
    obtain ⟨hm,hk⟩ := (top_row hA ha hg hq).2
    exact (reach_first (neg_ne_zero.mpr hc) (transpose_jac hj)
      hr hs hcop hv hn hm hl hk (by omega) (by omega)).resolve_right (fun h => hu.ne' h.1)
  obtain ⟨i,_,hi,_,_,ho,_⟩ := positive_step hc hj hr hs hcop hu ha hp hq ht
  have h₃ : (face a 1 (r*wt a 1 u v) f).coeff (r*u-1) = 0 := by
    by_contra h
    obtain ⟨l,hl,_⟩ := crest_predecessor hp (Nat.mul_pos (by omega) hu) h
    have hlt : (↑(r*v : ℕ) : ℚ) < l := by linarith
    have hlt' : r*v < l := by exact_mod_cast hlt
    have : (↑(r*v : ℕ) : ℚ)+1 ≤ l := by exact_mod_cast hlt'
    linarith
  exact (hv.ne' (crest_restriction hc hj ha (by omega) hu hp hi ho h₃).1).elim

lemma reach_linear [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s) (hu : 0 < u)
    (hf : Crest 1 1 r u 0 f) (hg : Crest 1 1 s u 0 g)
    (hnext : (face 1 1 (r*wt 1 1 u 0) f).coeff (r*u-1) = 0)
    (ht : (face 1 1 (r*wt 1 1 u 0) f).natTrailingDegree < r*u)
    (hL : u ≤ L) (hW : u ≤ W) : Reaches K r s L W := by
  have hn : 0 < r*u := Nat.mul_pos (by omega) hu
  have hm : 0 < s*u := Nat.mul_pos (by omega) hu
  obtain ⟨t,ht₁,ht₂⟩ := shift_root hn hf.degree ht hnext
  have hj' : jac (taylor (C t*X) f) (taylor (C t*X) g) = C (C c) := by
    rw [jac_shift,hj,taylor_C]
  rw [← (linear_shear hf.bound t).2] at ht₁ ht₂
  obtain ⟨i,j,_,hj'',he,ho,hp,hq⟩ := positive_step hc hj' hr hs hcop hu
    zero_lt_one (hf.shear t hn) (hg.shear t hm) (.inl ht₂)
  rw [ho] at ht₁
  have hi : 0 < i := Nat.pos_of_mul_pos_left ht₁
  have h : i+j = u := by
    simp [wt] at he
    exact_mod_cast he
  exact reach_last hc hj' hr hs hcop hi hj'' zero_lt_one le_rfl hp hq (by omega) (by omega)

/-- Descend in the common outer degree. A pure axis endpoint reduces
this degree after interchanging x and y, unless the weight is (1,1).
In that case a linear shear first moves the endpoint off the axis. -/
theorem reach [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s) (hu : 0 < u)
    (hn : f.natDegree = r*u) (hm : g.natDegree = s*u)
    (hl : f.leadingCoeff.natDegree = r*v) (hk : g.leadingCoeff.natDegree = s*v)
    (hL : u ≤ L) (hW : u+v ≤ W) : Reaches K r s L W := by
  induction u using Nat.strong_induction_on generalizing f g c v with
  | h u ih =>
    rcases reach_first hc hj hr hs hcop hu hn hm hl hk hL hW with h|⟨rfl,h⟩
    · exact h
    obtain ⟨p,q,a,i,j,hj',ha,ha',hp,hq,hnext,hi,hj'',he,ho,hp',hq'⟩ := h
    rw [Nat.add_zero] at hW
    rcases ha'.eq_or_lt with rfl|ha''
    · exact reach_linear hc hj' hr hs hcop hu hp hq hnext
        (by rw [ho]; exact Nat.mul_lt_mul_of_pos_left hi (by omega)) hL hW
    have hlt : i+j < u := by
      have hi' : (i : ℚ) < u := by exact_mod_cast hi
      have h : (i : ℚ)+j < u := by
        simp only [wt,Nat.cast_zero,one_mul,add_zero] at he
        linarith [mul_lt_mul_of_pos_right ha'' (sub_pos.mpr hi')]
      exact_mod_cast h
    rcases Nat.eq_zero_or_pos i with he'|hi'
    · subst i
      obtain ⟨hn',hl'⟩ := axis_anchor ha hp'
      obtain ⟨hm',hk'⟩ := axis_anchor ha hq'
      rw [zero_add] at hlt
      exact ih j hlt (neg_ne_zero.mpr hc) (transpose_jac hj') hj'' hn' hm' hl' hk'
        (by omega) (by omega)
    exact reach_last hc hj' hr hs hcop hi' hj'' ha ha' hp' hq' (by omega) (by omega)
end Rectangles
section Extension
variable {v : ℕ}

/-- Keep the common factors as well as both corner-size bounds after
the scalar extension. -/
theorem reach_closure {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s) (hu : 0 < u)
    (hn : f.natDegree = r*u) (hm : g.natDegree = s*u)
    (hl : f.leadingCoeff.natDegree = r*v) (hk : g.leadingCoeff.natDegree = s*v) :
    Reaches (AlgebraicClosure K) r s u (u+v) := by
  let L := AlgebraicClosure K
  let ι := algebraMap K L
  let σ := Polynomial.mapRingHom ι
  have hi : Function.Injective σ := Polynomial.map_injective ι ι.injective
  have hσ (p : K[X]) : (σ p).derivative = σ p.derivative := derivative_map _ ι
  have he : jac (f.map σ) (g.map σ) = C (C (ι c)) := by
    rw [jac_map σ hσ,hj,map_C]
    exact congrArg C (Polynomial.map_C ι)
  have hd (p : Plane K) :
      (p.map σ).leadingCoeff.natDegree = p.leadingCoeff.natDegree := by
    rw [leadingCoeff_map_of_injective hi]
    exact natDegree_map_eq_of_injective ι.injective p.leadingCoeff
  exact reach ((map_ne_zero_iff ι ι.injective).mpr hc) he hr hs hcop hu
    ((natDegree_map_eq_of_injective hi _).trans hn)
    ((natDegree_map_eq_of_injective hi _).trans hm)
    ((hd _).trans hl) ((hd _).trans hk) le_rfl le_rfl

lemma degree_corners {c : K} (hj : jac f g = C (C c))
    (hn : 0 < f.natDegree) (hm : 0 < g.natDegree) :
    g.natDegree*f.leadingCoeff.natDegree = f.natDegree*g.leadingCoeff.natDegree :=
  degree_relation (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn))
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hm))
    (LinearCoordinate.leading_relation f g c hn hm hj)

theorem primitive_size {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hn : 0 < f.natDegree) (hm : 0 < g.natDegree)
    (h : ¬ f.natDegree ∣ g.natDegree) (h' : ¬ g.natDegree ∣ f.natDegree) :
    ∃ r s u v : ℕ, 1 < r ∧ 1 < s ∧ Nat.Coprime r s ∧
      f.natDegree = r*u ∧ g.natDegree = s*u ∧
      f.leadingCoeff.natDegree = r*v ∧ g.leadingCoeff.natDegree = s*v ∧
      4 ≤ u ∧ 16 ≤ u+v := by
  obtain ⟨r,s,u,hr,hs,hcop,hu,hp,hq⟩ := split_degrees hn hm h h'
  have he := degree_corners hj hn hm
  rw [hp,hq,mul_comm s,mul_comm r,mul_assoc,mul_assoc] at he
  obtain ⟨v,hl,hk⟩ := split_ratio (by omega : 0 < r) hcop
    (Nat.eq_of_mul_eq_mul_left hu he)
  have hw := reach_closure hc hj hr hs hcop hu hp hq hl hk
  exact ⟨r,s,u,v,hr,hs,hcop,hp,hq,hl,hk,hw.minimum hr hs hcop⟩

lemma corner_shrink {c : K} (hj : jac f g = C (C c)) (hj' : jac f G = C (C c))
    (hn : 0 < f.natDegree) (hm : 0 < G.natDegree) (hlt : G.natDegree < g.natDegree) :
    G.natDegree+G.leadingCoeff.natDegree < g.natDegree+g.leadingCoeff.natDegree := by
  have h := degree_corners hj hn (hm.trans hlt)
  have h' := degree_corners hj' hn hm
  have he : G.leadingCoeff.natDegree ≤ g.leadingCoeff.natDegree := by
    apply Nat.le_of_mul_le_mul_left _ hn
    rw [← h',← h]
    exact Nat.mul_le_mul_right _ hlt.le
  exact Nat.add_lt_add_of_lt_of_le hlt he
end Extension
end
end JacobianPlane.PlaneFaces

namespace JacobianPlane
open Polynomial
open MvPolynomial (RegularFunction degreeOf)
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

abbrev InvertiblePair (F : RegularFunction K (Fin 2) (Fin 2)) : Prop :=
  ∃ G : RegularFunction K (Fin 2) (Fin 2),
    G.comp F = RegularFunction.id K (Fin 2) ∧ F.comp G = RegularFunction.id K (Fin 2)

/-- Degree constraints on a possible obstruction. The first two entries
are partial degrees in the same variable, and the last two are upper
bounds for the corner sizes of the corresponding polynomials. -/
def Fits (i j p q : ℕ) : Prop :=
  ∃ r s : ℕ, 1 < r ∧ 1 < s ∧ Nat.Coprime r s ∧
    4*r ≤ i ∧ 4*s ≤ j ∧ 16*r ≤ p ∧ 16*s ≤ q

lemma Fits.swap {i j p q : ℕ} (h : Fits i j p q) : Fits j i q p := by
  obtain ⟨r,s,hr,hs,hc,hi,hj,hp,hq⟩ := h
  exact ⟨s,r,hs,hr,hc.symm,hj,hi,hq,hp⟩

def boundsFor (p q : K[X][X]) : Prop :=
  Fits p.natDegree q.natDegree (p.natDegree+p.leadingCoeff.natDegree)
    (q.natDegree+q.leadingCoeff.natDegree)
omit [CharZero K] in
lemma boundsFor.swap {p q : K[X][X]} (h : boundsFor p q) : boundsFor q p := Fits.swap h

lemma boundsFor.lift {p q z : K[X][X]} {c : K} (h : boundsFor p z)
    (h₁ : PlaneFaces.jac p q = C (C c)) (h₂ : PlaneFaces.jac p z = C (C c))
    (hlt : z.natDegree < q.natDegree) : boundsFor p q := by
  obtain ⟨r,s,hr,hs,hc,hi,hj,hp,hq⟩ := h
  have ht := PlaneFaces.corner_shrink h₁ h₂ (by omega) (by omega) hlt
  exact ⟨r,s,hr,hs,hc,hi,hj.trans hlt.le,hp,hq.trans ht.le⟩
section Descent
variable (E : MvPolynomial (Fin 2) K ≃ₐ[K] K[X][X])
  (hE : E = (MvPolynomial.finSuccEquiv K 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1))))
include hE
set_option maxHeartbeats 800000 in
theorem obstruction (F : RegularFunction K (Fin 2) (Fin 2))
    (c : K) (hc : c ≠ 0) (h : F.Jacobian.det = MvPolynomial.C c)
    (hbad : ¬ InvertiblePair F) : boundsFor (E (F 0)) (E (F 1)) := by
  generalize hn : (E (F 0)).natDegree + (E (F 1)).natDegree = n
  induction n using Nat.strong_induction_on generalizing F c with
  | h n ih =>
    obtain ⟨S,h0,h1,hj,hs⟩ := exchange F
    have hJ : S.Jacobian.det = MvPolynomial.C (-c) := by rw [hj,h,map_neg]
    by_cases hp : (E (F 0)).natDegree ≤ 1
    · exact (hbad (outer_small E hE F c hc h hp)).elim
    by_cases hq : (E (F 1)).natDegree ≤ 1
    · exact (hbad (hs (outer_small E hE S (-c) (neg_ne_zero.mpr hc) hJ (by rwa [h0])))).elim
    have hp' : 0 < (E (F 0)).natDegree := by omega
    have hq' : 0 < (E (F 1)).natDegree := by omega
    have h₀ : PlaneFaces.jac (E (F 0)) (E (F 1)) = C (C (-c)) := nested_jac E hE F c h
    by_cases hd : (E (F 0)).natDegree ∣ (E (F 1)).natDegree
    · obtain ⟨R,hr,hl,he,hi⟩ := lower_second E hE F c h hp' hq' hd
      have hh := ih _ (by rw [hr]; omega) R c hc he (fun h => hbad (hi h)) rfl
      have h₁ : PlaneFaces.jac (E (R 0)) (E (R 1)) = C (C (-c)) := nested_jac E hE R c he
      rw [hr] at hh h₁
      exact hh.lift h₀ h₁ hl
    by_cases hd' : (E (F 1)).natDegree ∣ (E (F 0)).natDegree
    · obtain ⟨R,hr,hl,he,hi⟩ := lower_second E hE S (-c) hJ (by rwa [h0]) (by rwa [h1])
        (by rwa [h0,h1])
      have h₁ : PlaneFaces.jac (E (S 0)) (E (S 1)) = C (C (-(-c))) := nested_jac E hE S _ hJ
      have h₂ : PlaneFaces.jac (E (R 0)) (E (R 1)) = C (C (-(-c))) := nested_jac E hE R _ he
      rw [h1] at hl
      have hh := ih _ (by rw [hr,h0]; omega) R (-c) (neg_ne_zero.mpr hc) he
        (fun h => hbad (hs (hi h))) rfl
      rw [hr,h0] at hh h₂
      rw [h0,h1] at h₁
      exact (hh.lift h₁ h₂ hl).swap
    obtain ⟨r,s,u,v,hr,hs,hcop,hi,hj,hp,hq,hu,hv⟩ :=
      PlaneFaces.primitive_size (neg_ne_zero.mpr hc) h₀ hp' hq' hd hd'
    unfold boundsFor
    rw [hi,hj,hp,hq,← Nat.mul_add,← Nat.mul_add]
    exact ⟨r,s,hr,hs,hcop,by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩
end Descent

def nested : MvPolynomial (Fin 2) K ≃ₐ[K] K[X][X] :=
  (MvPolynomial.finSuccEquiv K 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)))
omit [CharZero K] in
lemma nested_degree (p : MvPolynomial (Fin 2) K) :
    (nested p).natDegree = degreeOf 0 p := by
  change (Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingHom
    (MvPolynomial.finSuccEquiv K 1 p)).natDegree = _
  rw [Polynomial.natDegree_map_eq_of_injective (MvPolynomial.uniqueAlgEquiv K (Fin 1)).injective,
    MvPolynomial.natDegree_finSuccEquiv]

/-- Simultaneous necessary conditions on the partial and total degrees
of a plane counterexample, without any hypothesis on divisibility. -/
theorem degree_obstruction (F : RegularFunction K (Fin 2) (Fin 2))
    (h : ∃ c : K, c ≠ 0 ∧ F.Jacobian.det = MvPolynomial.C c)
    (hbad : ¬ InvertiblePair F) :
    Fits (degreeOf 0 (F 0)) (degreeOf 0 (F 1)) (F 0).totalDegree (F 1).totalDegree := by
  obtain ⟨c,hc,hj⟩ := h
  obtain ⟨r,s,hr,hs,hcop,hi,hj,hp,hq⟩ := obstruction nested rfl F c hc hj hbad
  rw [nested_degree] at hi hj
  exact ⟨r,s,hr,hs,hcop,hi,hj,hp.trans (corner_le_total nested rfl _),
    hq.trans (corner_le_total nested rfl _)⟩

lemma Fits.arithmetic {i j p q : ℕ} (h : Fits i j p q) :
    8 ≤ i ∧ 8 ≤ j ∧ 32 ≤ p ∧ 32 ≤ q ∧ 20 ≤ i+j ∧ 80 ≤ p+q ∧
      96 ≤ i*j ∧ 1536 ≤ p*q ∧ 384 ≤ i*q ∧ 384 ≤ j*p := by
  obtain ⟨r,s,hr,hs,hcop,hi,hj,hp,hq⟩ := h
  have hsum : 5 ≤ r+s := by
    by_contra! h
    have h₁ : r = 2 := by omega
    have h₂ : s = 2 := by omega
    subst r s
    exact (by decide : ¬ Nat.Coprime 2 2) hcop
  have hprod : 6 ≤ r*s := by nlinarith
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    by nlinarith [Nat.mul_le_mul hi hj],by nlinarith [Nat.mul_le_mul hp hq],
    by nlinarith [Nat.mul_le_mul hi hq],by nlinarith [Nat.mul_le_mul hj hp]⟩
variable {S : Type*} [CommRing S] [Algebra K S]
end
end JacobianPlane
end

-- JacobianPlaneDegrees
section
namespace JacobianPlane.PlaneFaces
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {a b d e h σ : ℚ} {f g F G : Plane K} {p q v z : K[X]}
variable {r s u i j k l n m N R S A B D γ : ℕ}
omit [CharZero K]

lemma nested_below (P : MvPolynomial (Fin 2) K) :
    Below 1 1 P.totalDegree (nested P) := by
  intro i j hij
  let E := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  let Q := MvPolynomial.finSuccEquiv K 1 P
  change (((Q.map E.toRingHom).coeff i).coeff j) ≠ 0 at hij
  rw [coeff_map] at hij
  have hz : Q.coeff i ≠ 0 := by
    intro hz
    simp [hz] at hij
  have h₁ := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P i hz
  have h₂ := (le_natDegree_of_ne_zero hij).trans (inner_degree_le (Q.coeff i))
  have h₃ : i+j ≤ P.totalDegree := (add_comm i j) ▸ (Nat.add_le_add_right h₂ i).trans h₁
  simpa [wt] using (Nat.cast_le.mpr h₃ : ((i+j : ℕ) : ℚ) ≤ _)

lemma nested_cell (i j : ℕ) (c : K) :
    nested.symm (cell i j c) =
      MvPolynomial.C c * MvPolynomial.X 1 ^ j * MvPolynomial.X 0 ^ i := by
  have h₀ : nested (K := K) (MvPolynomial.X 0) = X := by
    simp [nested, MvPolynomial.finSuccEquiv_X_zero]
  have h₁ : nested (K := K) (MvPolynomial.X 1) = C X := by
    change Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingHom
      (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X (0 : Fin 1).succ)) = _
    rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
    change C (MvPolynomial.eval₂ C (fun _ : Fin 1 => X) (MvPolynomial.X 0)) = _
    rw [MvPolynomial.eval₂_X]
  apply nested.injective
  rw [AlgEquiv.apply_symm_apply,map_mul,map_mul,map_pow,map_pow,h₀,h₁,
    show nested (MvPolynomial.C c) = C (C c) from nested.commutes c]
  simp only [cell,← C_mul_X_pow_eq_monomial,map_mul,map_pow]

lemma Below.nested_total (h : Below 1 1 (N : ℚ) f) :
    (nested.symm f).totalDegree ≤ N := by
  refine h.induction (P := fun p => (nested.symm p).totalDegree ≤ N) ?_ ?_ ?_
  · simp
  · intro p q _ _ hp hq
    rw [map_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le hp hq)
  intro i j c hw
  rw [nested_cell]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  apply (Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add_left (MvPolynomial.totalDegree_pow _ _) _))
    (MvPolynomial.totalDegree_pow _ _)).trans
  simp only [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X,Nat.zero_add,mul_one,add_comm j]
  simp [wt] at hw
  exact_mod_cast hw

lemma nested_lead {P : MvPolynomial (Fin 2) K} (hp : P ≠ 0) :
    Lead 1 1 P.totalDegree (nested P) := by
  have h : nested P ≠ 0 := (map_ne_zero_iff _ nested.injective).mpr hp
  obtain ⟨d,hb,i,j,rfl,hi⟩ := top_exists 1 1 _ h
  have h' : Below 1 1 ((i+j : ℕ) : ℚ) (nested P) := by simpa [wt] using hb
  have hl := h'.nested_total
  rw [AlgEquiv.symm_apply_apply] at hl
  refine (nested_below P).lead one_ne_zero (le_antisymm (nested_below P i j hi) ?_) hi
  simpa [wt] using (Nat.cast_le.mpr hl : (P.totalDegree : ℚ) ≤ _)

def generic (t : K) (f : Plane K) : Plane K := transpose (taylor (C t*X) f)

lemma generic_jac {c : K} (h : jac f g = C (C c)) (t : K) :
    jac (generic t f) (generic t g) = C (C (-c)) := by
  apply transpose_jac
  rw [jac_shift,h,taylor_C]

lemma generic_degree (hf : Lead 1 1 (N : ℚ) f) {t : K}
    (he : (face 1 1 N f).eval t ≠ 0) :
    (generic t f).natDegree = N ∧ (generic t f).leadingCoeff.natDegree = 0 := by
  obtain ⟨hb,hh⟩ := linear_shear hf.bound t
  have hi : ((generic t f).coeff N).coeff 0 ≠ 0 := by
    rw [generic,transpose_coeff,← hb.face_coeff one_ne_zero (by simp [wt]),hh,taylor_coeff_zero]
    exact he
  have hs (i j : ℕ) (h : ((generic t f).coeff i).coeff j ≠ 0) : i+j ≤ N := by
    rw [generic,transpose_coeff] at h
    have := hb j i h
    simp [wt] at this
    rw [add_comm]
    exact_mod_cast this
  have hd : (generic t f).natDegree = N := by
    have h : (generic t f).coeff N ≠ 0 := by
      intro hz
      simp [hz] at hi
    exact le_antisymm (row_le.mpr fun i j h => (Nat.le_add_right i j).trans (hs i j h))
      (le_natDegree_of_ne_zero h)
  refine ⟨hd,Nat.eq_zero_of_le_zero ?_⟩
  rw [← coeff_natDegree,hd]
  refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  by_contra hn
  have := hs N j hn
  omega
section
variable [Infinite K]

lemma simultaneous_degrees {P Q : MvPolynomial (Fin 2) K} (hp : 0 < P.totalDegree)
    (hq : 0 < Q.totalDegree) :
    ∃ t : K, (generic t (nested P)).natDegree = P.totalDegree ∧
      (generic t (nested Q)).natDegree = Q.totalDegree ∧
      (generic t (nested P)).leadingCoeff.natDegree = 0 ∧
      (generic t (nested Q)).leadingCoeff.natDegree = 0 := by
  have hP := nested_lead (P := P) (fun h => by simp [h] at hp)
  have hQ := nested_lead (P := Q) (fun h => by simp [h] at hq)
  have hne := mul_ne_zero hP.nz hQ.nz
  obtain ⟨t,ht⟩ := not_forall.mp (mt Polynomial.funext hne)
  rw [eval_mul,eval_zero] at ht
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ht
  obtain ⟨a,b⟩ := generic_degree hP h₁
  obtain ⟨c,d⟩ := generic_degree hQ h₂
  exact ⟨t,a,c,b,d⟩
end
end
end JacobianPlane.PlaneFaces

namespace JacobianPlane
open PlaneFaces Polynomial
open MvPolynomial (RegularFunction degreeOf bind₁)
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {F : RegularFunction K (Fin 2) (Fin 2)}

def shearSwap (t : K) : RegularFunction K (Fin 2) (Fin 2) :=
  ![MvPolynomial.X 1 + MvPolynomial.C t * MvPolynomial.X 0, MvPolynomial.X 0]
omit [CharZero K] in
lemma nested_change (t : K) (P : MvPolynomial (Fin 2) K) :
    nested (bind₁ (shearSwap t) P) = generic t (nested P) := by
  have h₀ : nested (K := K) (MvPolynomial.X 0) = X := by
    apply (nested.symm).injective
    simpa [cell,← C_mul_X_pow_eq_monomial] using (nested_cell 1 0 (1 : K)).symm
  have h₁ : nested (K := K) (MvPolynomial.X 1) = C X := by
    apply (nested.symm).injective
    simpa [cell,← C_mul_X_pow_eq_monomial] using (nested_cell 0 1 (1 : K)).symm
  have hC (c : K) : nested (MvPolynomial.C c) = C (C c) := nested.commutes c
  have hc (c : K) : transpose (C (C c)) = C (C c) := by
    simpa [cell] using transpose_cell 0 0 c
  have hx : transpose (K := K) X = C X := by
    simpa [cell,← C_mul_X_pow_eq_monomial] using transpose_cell 1 0 (1 : K)
  have hy : transpose (K := K) (C X) = X := by
    simpa [cell,← C_mul_X_pow_eq_monomial] using transpose_cell 0 1 (1 : K)
  unfold generic
  induction P using MvPolynomial.induction_on with
  | C c => simp [hC,hc]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add,transpose_add]
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,MvPolynomial.bind₁_X_right,map_mul,taylor_mul,transpose_mul]
    refine congrArg (fun z => transpose (taylor (C t*X) (nested f)) * z) ?_
    fin_cases i
    · change nested (MvPolynomial.X 1 + MvPolynomial.C t * MvPolynomial.X 0) =
        transpose (taylor (C t*X) (nested (MvPolynomial.X 0)))
      rw [map_add,map_mul,hC,h₁,h₀,taylor_X,transpose_add,hx,map_mul,transpose_mul,hc,hy]
    change nested (MvPolynomial.X 0) = transpose (taylor (C t*X) (nested (MvPolynomial.X 1)))
    rw [h₀,h₁,taylor_C,hy]
omit [CharZero K] in
lemma change_jac (t : K) (c : K) (h : F.Jacobian.det = MvPolynomial.C c) :
    ((shearSwap t).comp F).Jacobian.det = MvPolynomial.C (-c) := by
  apply nested.injective
  rw [transport nested rfl,transport_C,neg_eq_iff_eq_neg,map_neg,map_neg,neg_neg]
  change jac (nested (bind₁ (shearSwap t) (F 0))) (nested (bind₁ (shearSwap t) (F 1))) = C (C c)
  rw [nested_change,nested_change]
  simpa only [neg_neg] using generic_jac (nested_jac nested rfl F c h) t
omit [CharZero K] in
lemma cancel_input_change {T U : RegularFunction K (Fin 2) (Fin 2)}
    (hUT : U.comp T = RegularFunction.id K (Fin 2))
    (h : InvertiblePair (T.comp F)) : InvertiblePair F := by
  obtain ⟨G,h₁,h₂⟩ := h
  have he : F.comp G = U := by
    calc
      _ = (RegularFunction.id K (Fin 2)).comp (F.comp G) := (id_comp _).symm
      _ = (U.comp T).comp (F.comp G) := by rw [hUT]
      _ = U.comp ((T.comp F).comp G) := by rw [comp_assoc U T,comp_assoc T F]
      _ = _ := by rw [h₂,comp_id]
  exact ⟨G.comp T, by rw [comp_assoc,h₁],by rw [← comp_assoc,he,hUT]⟩
omit [CharZero K] in
lemma shearSwap_cancel {t : K} (h : InvertiblePair ((shearSwap t).comp F)) :
    InvertiblePair F := by
  let U : RegularFunction K (Fin 2) (Fin 2) :=
    ![MvPolynomial.X 1,MvPolynomial.X 0 - MvPolynomial.C t * MvPolynomial.X 1]
  refine cancel_input_change (U := U) ?_ h
  funext i
  fin_cases i
  · change bind₁ U (MvPolynomial.X 1 + MvPolynomial.C t * MvPolynomial.X 0) =
      MvPolynomial.X 0
    simp [U]
  exact MvPolynomial.bind₁_X_right U 0
variable {a b r s u v n m l k : ℕ}

/-- Data at the end of a descent by triangular changes of the two
outputs. The witnesses are ordinary polynomials over the original field. -/
def Terminal (K : Type*) [Field K] (r s u v : ℕ) : Prop :=
  1 < r ∧ 1 < s ∧ Nat.Coprime r s ∧ 0 < u ∧
  ∃ (p q : Plane K) (c : K), c ≠ 0 ∧ jac p q = C (C c) ∧
    p.natDegree = r*u ∧ q.natDegree = s*u ∧
    p.leadingCoeff.natDegree = r*v ∧ q.leadingCoeff.natDegree = s*v
omit [CharZero K] in
lemma Terminal.swap (h : Terminal K r s u v) : Terminal K s r u v := by
  obtain ⟨hr,hs,hcop,hu,p,q,c,hc,hj,hn,hm,hl,hk⟩ := h
  exact ⟨hs,hr,hcop.symm,hu,q,p,-c,neg_ne_zero.mpr hc,jac_flip hj,hm,hn,hk,hl⟩

/-- After undoing the descent, both original columns are multiples
of the same pair (u,v). Unless unchanged, both multipliers have one of
the original terminal factors in common. -/
def Multipliers (r s a b : ℕ) : Prop :=
  r ≤ a ∧ s ≤ b ∧ ((a = r ∧ b = s) ∨ (r ∣ a ∧ r ∣ b) ∨ (s ∣ a ∧ s ∣ b))

lemma Multipliers.swap (h : Multipliers r s a b) : Multipliers s r b a := by
  refine ⟨h.2.1,h.1,?_⟩
  rcases h.2.2 with h|h|h
  · exact .inl h.symm
  · exact .inr (.inr h.symm)
  exact .inr (.inl h.symm)

lemma Multipliers.increase {b' : ℕ} (h : Multipliers r s a b)
    (hlt : b < b') (hd : a ∣ b') : Multipliers r s a b' := by
  refine ⟨h.1,h.2.1.trans hlt.le,.inr ?_⟩
  rcases h.2.2 with h|h|h
  · exact .inl (by rw [← h.1]; exact ⟨dvd_refl _,hd⟩)
  · exact .inl ⟨h.1,h.1.trans hd⟩
  exact .inr ⟨h.1,h.1.trans hd⟩

def Factors (K : Type*) [Field K] (n m l k : ℕ) : Prop :=
  ∃ r s u v a b : ℕ, Terminal K r s u v ∧ Multipliers r s a b ∧
    n = a*u ∧ m = b*u ∧ l = a*v ∧ k = b*v
omit [CharZero K] in
lemma Factors.swap (h : Factors K n m l k) : Factors K m n k l := by
  obtain ⟨r,s,u,v,a,b,ht,ha,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨s,r,u,v,b,a,ht.swap,ha.swap,h₂,h₁,h₄,h₃⟩

abbrev FactorsFor (f g : Plane K) :=
  Factors K f.natDegree g.natDegree f.leadingCoeff.natDegree g.leadingCoeff.natDegree

lemma FactorsFor.increase {f g z : Plane K} {c : K} (h : FactorsFor f z)
    (hj : jac f g = C (C c)) (hd : f.natDegree ∣ g.natDegree)
    (hlt : z.natDegree < g.natDegree) : FactorsFor f g := by
  obtain ⟨r,s,u,v,a,b,ht,ha,hn,hm,hl,_⟩ := h
  obtain ⟨d,he⟩ := hd
  have hp : 0 < f.natDegree := by
    rw [hn]
    exact Nat.mul_pos (by have := ha.1; have := ht.1; omega) ht.2.2.2.1
  have hg : g.natDegree = (a*d)*u := by rw [he,hn]; ring
  have hb : b < a*d := Nat.lt_of_mul_lt_mul_right (by rwa [← hm,← hg])
  refine ⟨r,s,u,v,a,a*d,ht,ha.increase hb (dvd_mul_right _ _),hn,hg,hl,?_⟩
  have h := degree_corners hj hp (Nat.zero_le _ |>.trans_lt hlt)
  apply Nat.mul_left_cancel hp
  rw [← h,he,hl]
  ring
section Descent
variable (E : MvPolynomial (Fin 2) K ≃ₐ[K] K[X][X])
  (hE : E = (MvPolynomial.finSuccEquiv K 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1))))
include hE
set_option maxHeartbeats 800000 in
theorem factors (F : RegularFunction K (Fin 2) (Fin 2))
    (c : K) (hc : c ≠ 0) (h : F.Jacobian.det = MvPolynomial.C c)
    (hbad : ¬ InvertiblePair F) : FactorsFor (E (F 0)) (E (F 1)) := by
  generalize hn : (E (F 0)).natDegree + (E (F 1)).natDegree = n
  induction n using Nat.strong_induction_on generalizing F c with
  | h n ih =>
    obtain ⟨S,h0,h1,hj,hs⟩ := exchange F
    have hJ : S.Jacobian.det = MvPolynomial.C (-c) := by rw [hj,h,map_neg]
    by_cases hp : (E (F 0)).natDegree ≤ 1
    · exact (hbad (outer_small E hE F c hc h hp)).elim
    by_cases hq : (E (F 1)).natDegree ≤ 1
    · exact (hbad (hs (outer_small E hE S (-c) (neg_ne_zero.mpr hc) hJ (by rwa [h0])))).elim
    have hp' : 0 < (E (F 0)).natDegree := by omega
    have hq' : 0 < (E (F 1)).natDegree := by omega
    have h₀ : PlaneFaces.jac (E (F 0)) (E (F 1)) = C (C (-c)) := nested_jac E hE F c h
    by_cases hd : (E (F 0)).natDegree ∣ (E (F 1)).natDegree
    · obtain ⟨R,hr,hl,he,hi⟩ := lower_second E hE F c h hp' hq' hd
      have hh := ih _ (by rw [hr]; omega) R c hc he (fun h => hbad (hi h)) rfl
      rw [hr] at hh
      exact FactorsFor.increase hh h₀ hd hl
    by_cases hd' : (E (F 1)).natDegree ∣ (E (F 0)).natDegree
    · obtain ⟨R,hr,hl,he,hi⟩ := lower_second E hE S (-c) hJ (by rwa [h0]) (by rwa [h1])
        (by rwa [h0,h1])
      have h₁ : PlaneFaces.jac (E (S 0)) (E (S 1)) = C (C (-(-c))) := nested_jac E hE S _ hJ
      rw [h1] at hl
      have hh := ih _ (by rw [hr,h0]; omega) R (-c) (neg_ne_zero.mpr hc) he
        (fun h => hbad (hs (hi h))) rfl
      rw [hr,h0] at hh
      rw [h0,h1] at h₁
      exact Factors.swap (FactorsFor.increase hh h₁ hd' hl)
    obtain ⟨r,s,u,v,hr,hs,hcop,hi,hj,hp,hq,hu,_⟩ :=
      PlaneFaces.primitive_size (neg_ne_zero.mpr hc) h₀ hp' hq' hd hd'
    refine ⟨r,s,u,v,r,s,?_,⟨le_rfl,le_rfl,.inl ⟨rfl,rfl⟩⟩,hi,hj,hp,hq⟩
    exact ⟨hr,hs,hcop,by omega,_,_,-c,neg_ne_zero.mpr hc,h₀,hi,hj,hp,hq⟩
end Descent

theorem total_factors (h : ∃ c : K, c ≠ 0 ∧ F.Jacobian.det = MvPolynomial.C c)
    (hbad : ¬ InvertiblePair F) :
    ∃ r s u a b : ℕ, Terminal K r s u 0 ∧ Multipliers r s a b ∧
      (F 0).totalDegree = a*u ∧ (F 1).totalDegree = b*u := by
  obtain ⟨_,_,hi,hj,_⟩ := (degree_obstruction F h hbad).arithmetic
  obtain ⟨t,hd,he,hf,_⟩ := simultaneous_degrees (P := F 0) (Q := F 1) (by omega) (by omega)
  obtain ⟨c,hc,h⟩ := h
  have hs := factors nested rfl ((shearSwap t).comp F) (-c) (neg_ne_zero.mpr hc)
    (change_jac t c h) (fun hi => hbad (shearSwap_cancel hi))
  change FactorsFor (nested (bind₁ (shearSwap t) (F 0))) (nested (bind₁ (shearSwap t) (F 1))) at hs
  rw [nested_change,nested_change] at hs
  obtain ⟨r,s,u,v,a,b,ht,ha,hn,hm,hl,_⟩ := hs
  have hv := (Nat.mul_eq_zero.mp (hl.symm.trans hf)).resolve_left
    (by have := ht.1; have := ha.1; omega)
  subst v
  exact ⟨r,s,u,a,b,ht,ha,hd.symm.trans hn,he.symm.trans hm⟩
end
end JacobianPlane
end

-- JacobianPlaneCorners
section
namespace JacobianPlane.PlaneFaces
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {a b d e h σ : ℚ} {f g F G : Plane K} {p q v z : K[X]}
variable {r s u i j k l n m N R S A B D γ : ℕ}
variable {J W : ℕ}

lemma aligned_orders (hd : 0 < d) (hp : p ≠ 0) (hq : q ≠ 0)
    (he : bracketForm (r*d) (s*d) p q = 0) :
    s*p.natTrailingDegree = r*q.natTrailingDegree := by
  have h := align_trailing hp hq he
  suffices (s : ℚ)*p.natTrailingDegree = r*(q.natTrailingDegree : ℚ) by exact_mod_cast this
  apply mul_left_cancel₀ hd.ne'
  linear_combination -h

lemma chart_bottom {v : ℕ} (hr : 0 < r) (hcop : Nat.Coprime r s) (hb : b ≠ 0)
    (hf : Crest a b r u v f) (hg : Crest a b s u v g)
    (ht : (face a b (r*wt a b u v) f).natTrailingDegree < r*u ∨
          (face a b (s*wt a b u v) g).natTrailingDegree < s*u)
    (hd : 0 < d)
    (hzero : bracketForm (r*d) (s*d) (face a b (r*wt a b u v) f)
      (face a b (s*wt a b u v) g) = 0) :
    ∃ i j : ℕ, i < u ∧ wt a b i j = wt a b u v ∧
      (face a b (r*wt a b u v) f).natTrailingDegree = r*i ∧
      (face a b (s*wt a b u v) g).natTrailingDegree = s*i ∧
      Anchor a b r i j f ∧ Anchor a b s i j g := by
  have lf := hf.lead hb
  have lg := hg.lead hb
  have he := aligned_orders hd lf.nz lg.nz hzero
  obtain ⟨i,hpi,hqi⟩ := split_ratio hr hcop he
  obtain ⟨y₁,hw₁,hc₁⟩ := lf.lower hb
  obtain ⟨y₂,hw₂,hc₂⟩ := lg.lower hb
  rw [hpi] at hw₁ hc₁ ht
  rw [hqi] at hw₂ hc₂ ht
  have hi := ht.elim (fun h => Nat.lt_of_mul_lt_mul_left h)
    (fun h => Nat.lt_of_mul_lt_mul_left h)
  have hy : s*y₁ = r*y₂ := by
    unfold wt at hw₁ hw₂
    push_cast at hw₁ hw₂
    suffices (s : ℚ)*y₁ = r*(y₂ : ℚ) by exact_mod_cast this
    apply mul_left_cancel₀ hb
    linear_combination s*hw₁ - r*hw₂
  obtain ⟨j,hy₁,hy₂⟩ := split_ratio hr hcop hy
  rw [hy₁,wt_scale] at hw₁
  have hw := mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r : ℚ) ≠ 0) hw₁
  rw [hy₁] at hc₁
  rw [hy₂] at hc₂
  exact ⟨i,j,hi,hw,hpi,hqi,hf.bottom hb hpi hc₁ hw,hg.bottom hb hqi hc₂ hw⟩
omit [CharZero K] in
lemma chart_line {T : ℕ} {c : K} (hc : c ≠ 0)
    (hs : scaledBracket R S F G = cell 0 T c)
    (hr : 1 < r) (hs' : 1 < s) (hγ : 0 < γ)
    (hf : Anchor b (-1) r γ J F) (hg : Anchor b (-1) s γ J G) :
    ∃ a : ℚ, a < b ∧ Crest a (-1) r γ J F ∧ Crest a (-1) s γ J G ∧
      ((face a (-1) (r*wt a (-1) γ J) F).natTrailingDegree < r*γ ∨
       (face a (-1) (s*wt a (-1) γ J) G).natTrailingDegree < s*γ) := by
  let U := choices F (-1) (r*γ) (r*J) ∪ choices G (-1) (s*γ) (s*J)
  have hU : U.Nonempty := by
    rcases scaled_support hc hs with ⟨j,h⟩|⟨j,h⟩
    · exact ⟨_,Finset.mem_union_left _ (mem_choices.mpr
        ⟨0,j,Nat.mul_pos (by omega) hγ,h,rfl⟩)⟩
    exact ⟨_,Finset.mem_union_right _ (mem_choices.mpr
      ⟨0,j,Nat.mul_pos (by omega) hγ,h,rfl⟩)⟩
  let a := U.max' hU
  have hsel := Finset.mem_union.mp (U.max'_mem hU)
  have ha : a < b := hsel.elim hf.smaller hg.smaller
  have hb : (-1 : ℚ) ≠ 0 := by norm_num
  have hp := hf.move ha hb (fun _ h => Finset.le_max' U _ (Finset.mem_union_left _ h))
  have hq := hg.move ha hb (fun _ h => Finset.le_max' U _ (Finset.mem_union_right _ h))
  exact ⟨a,ha,hp,hq,hsel.imp (hp.tie hb) (hq.tie hb)⟩
omit [CharZero K] in
lemma chart_critical_zero (hr : 1 < r) (hs : 1 < s) (hγ : 0 < γ)
    (hD : m*γ ≤ D+γ) (hd : 0 < (D : ℚ)+a*γ)
    (he : (m : ℚ)+a = (r+s : ℚ)*(D+a*γ))
    (heD : D+J = N) (hf : Below a (-1) (r*wt a (-1) γ J) f) :
    (face a (-1) (r*wt a (-1) γ J) f).coeff 0 = 0 := by
  by_contra hx
  obtain ⟨j,hj,_⟩ := hf.of_face_coeff (by norm_num) hx
  simp [wt] at hj
  have hl := critical_gap hs hγ hD hd he
  have hr' : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
  have hD₀ : (D : ℚ)+J = N := by exact_mod_cast heD
  have hlt : (j : ℚ) < r*(N : ℚ) := by
    linarith [mul_pos hr' hd,congrArg (fun x => (r : ℚ)*x) hD₀]
  have hlt' : j < r*N := by exact_mod_cast hlt
  have hle : (j : ℚ)+1 ≤ r*(N : ℚ) := by exact_mod_cast hlt'
  linarith [congrArg (fun x => (r : ℚ)*x) hD₀]

lemma chart_weight (r γ : ℕ) (a : ℚ) (heD : D+J = N) :
    (↑(r*N : ℕ) : ℚ) + r*wt a (-1) γ J = r*((D : ℚ)+a*γ) := by
  rw [← heD,wt]
  push_cast
  ring

lemma effective_or_zero (hr : 1 < r) (hγ : 0 < γ) (hD : D ≤ m*γ)
    (h : (m : ℚ)+a ≤ (r+s : ℚ)*(D+a*γ)) :
    (0 < (m : ℚ)+a ∧ 0 < (D : ℚ)+a*γ) ∨
    ((m : ℚ)+a = 0 ∧ (D : ℚ)+a*γ = 0) := by
  rcases hD.eq_or_lt with he|hlt
  · have hd : (D : ℚ)+a*γ = ((m : ℚ)+a)*γ := by rw [he,Nat.cast_mul,add_mul]
    have h₁ : (1 : ℚ) < (r+s : ℚ)*γ := by
      exact_mod_cast lt_of_lt_of_le (by omega : 1 < r+s) (Nat.le_mul_of_pos_right _ hγ)
    rw [hd] at h ⊢
    rcases lt_trichotomy 0 ((m : ℚ)+a) with hm|hm|hm
    · exact .inl ⟨hm,mul_pos hm (by exact_mod_cast hγ)⟩
    · exact .inr ⟨hm.symm,by rw [← hm,zero_mul]⟩
    linarith [mul_lt_mul_of_neg_left h₁ hm]
  exact .inl (positive_effective hr hγ hlt h)

lemma chart_leading {T : ℕ} {c : K} (hc : c ≠ 0)
    (hscl : scaledBracket (r*N) (s*N) F G = cell 0 T c)
    (hT : T+m = r*N+s*N) (hr : 1 < r) (hs : 1 < s) (hγ : 0 < γ)
    (hD : D ≤ m*γ) (hD' : m*γ ≤ D+γ) (heD : D+J = N)
    (hf : Crest a (-1) r γ J F) (hg : Crest a (-1) s γ J G) :
    0 < (m : ℚ)+a ∧ 0 < (D : ℚ)+a*γ ∧
    bracketForm (r*((D : ℚ)+a*γ)) (s*((D : ℚ)+a*γ))
        (face a (-1) (r*wt a (-1) γ J) F) (face a (-1) (s*wt a (-1) γ J) G) = 0 := by
  have hbound := hf.bound.scaled (r*N) (s*N) hg.bound
  have he := hf.bound.scaled_face (r*N) (s*N) hg.bound
  rw [hscl] at hbound
  rw [hscl,face_cell,chart_weight r γ a heD,chart_weight s γ a heD] at he
  have hh := hbound 0 T (by simpa [cell])
  have hT' : (T : ℚ)+m = r*((D : ℚ)+J)+s*(D+J : ℚ) := by
    rw [← heD] at hT
    exact_mod_cast hT
  have h : (m : ℚ)+a ≤ (r+s : ℚ)*(D+a*γ) := by
    unfold wt at hh
    push_cast at hh
    linarith
  have iff : wt a (-1) 0 T = r * wt a (-1) γ J + s * wt a (-1) γ J - a ↔
      (m : ℚ)+a = (r+s : ℚ)*(D+a*γ) := by
    unfold wt
    push_cast
    constructor <;> intro hx <;> linarith
  rw [if_congr iff rfl rfl] at he
  rcases effective_or_zero hr hγ hD h with ⟨hm,hd⟩|⟨hm,hd⟩
  · refine ⟨hm,hd,?_⟩
    split_ifs at he with ht
    · have hp := chart_critical_zero hr hs hγ hD' hd ht heD hf.bound
      have hq := chart_critical_zero hs hr hγ hD' hd (by rwa [add_comm (s : ℚ)]) heD hg.bound
      have h₀ := congrArg (fun p : K[X] => p.coeff 0) he
      simp [bracketForm,hp,hq,hc] at h₀
    exact neg_eq_zero.mp he.symm
  simp [hm,hd,bracketForm,hc] at he

lemma next_chart {T : ℕ} {c : K} (hc : c ≠ 0)
    (hscl : scaledBracket (r*N) (s*N) F G = cell 0 T c)
    (hT : T+1 = r*N+s*N) (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (hD : 0 < D) (hD' : D ≤ γ) (heD : D+J = N) (hb : b ≤ 0)
    (hF : Anchor b (-1) r γ J F) (hG : Anchor b (-1) s γ J G) :
    ∃ (a : ℚ) (i j : ℕ), a < b ∧ 0 < 1+a ∧ 0 < (D : ℚ)+a*γ ∧
      i < γ ∧ J < j ∧ j < N ∧ wt a (-1) i j = wt a (-1) γ J ∧
      Crest a (-1) r γ J F ∧ Crest a (-1) s γ J G ∧
      bracketForm (r*((D : ℚ)+a*γ)) (s*((D : ℚ)+a*γ))
        (face a (-1) (r*wt a (-1) γ J) F) (face a (-1) (s*wt a (-1) γ J) G) = 0 ∧
      (face a (-1) (r*wt a (-1) γ J) F).natTrailingDegree = r*i ∧
      (face a (-1) (s*wt a (-1) γ J) G).natTrailingDegree = s*i ∧
      Anchor a (-1) r i j F ∧ Anchor a (-1) s i j G := by
  have hγ : 0 < γ := by omega
  obtain ⟨a,ha,hf,hg,ht⟩ := chart_line hc hscl hr hs hγ hF hG
  obtain ⟨hm,hd,he⟩ := chart_leading hc hscl hT hr hs hγ
    (by simpa using hD') (by simp) heD hf hg
  obtain ⟨i,j,hi,hw,hp,hq,hF',hG'⟩ :=
    chart_bottom (by omega) hcop (by norm_num) hf hg ht hd he
  have ha' := ha.trans_le hb
  have hi' : (i : ℚ) < γ := by exact_mod_cast hi
  have hj : J < j := by
    suffices (J : ℚ) < j by exact_mod_cast this
    unfold wt at hw
    linarith [mul_neg_of_neg_of_pos ha' (sub_pos.mpr hi')]
  have hj' : j < N := by
    suffices (j : ℚ) < N by exact_mod_cast this
    have hN : (D : ℚ)+J = N := by exact_mod_cast heD
    unfold wt at hw
    linarith [mul_nonpos_of_nonpos_of_nonneg ha'.le (Nat.cast_nonneg (α := ℚ) i)]
  exact ⟨a,i,j,ha,by simpa using hm,hd,hi,hj,hj',hw,hf,hg,he,hp,hq,hF',hG'⟩

lemma chart_depth {T : ℕ} {c : K} (hc : c ≠ 0)
    (hscl : scaledBracket (r*N) (s*N) F G = cell 0 T c)
    (hT : T+1 = r*N+s*N) (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (heD : J+1 = N) (hγ : 0 < γ) (hb : b ≤ 0)
    (hF : Anchor b (-1) r γ J F) (hG : Anchor b (-1) s γ J G) : False := by
  obtain ⟨_,_,_,_,_,_,_,h₁,h₂,_⟩ :=
    next_chart hc hscl hT hr hs hcop one_pos hγ (by omega) hb hF hG
  omega

lemma normalized_count [IsAlgClosed K] [DecidableEq K] {c : K}
    (hc : c ≠ 0) (hr : 0 < r) (hd : 0 < d) (hσ : 0 < σ)
    (hp : p ≠ 0) (hv : v ≠ 0)
    (he : bracketForm (r*d) h p q = C c * v)
    (hw : bracketForm (r*d) (r*d+h-σ) p v = 0)
    (hn : p.natDegree = r*γ) (ht : 1 < p.roots.toFinset.card) :
    d*p.roots.toFinset.card ≤ σ*γ := by
  have hq : q ≠ 0 := by
    rintro rfl
    apply mul_ne_zero (C_ne_zero.mpr hc) hv
    rw [← he]
    simp [bracketForm]
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  have hrd := mul_pos hr' hd
  have hal := aligned_degree hc hrd hσ hp hv he hw ht
  have ha := align hp hv hw
  have hle := count_bound hrd hσ hp hq hv he hw
  rw [hn] at hal ha hle
  push_cast at hal ha
  have hl : (v.natDegree : ℚ)+p.roots.toFinset.card ≤ r*(γ : ℚ)+q.natDegree := by
    exact_mod_cast hle
  apply le_of_mul_le_mul_left _ hr'
  linarith [mul_le_mul_of_nonneg_left hl hrd.le]

lemma chart_count [IsAlgClosed K] [DecidableEq K]
    (hr : 1 < r) (hγ : 0 < γ) (hR : A ≤ R+B) (hB : 0 < B)
    {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Below A (-(B : ℚ)) R f) (hg : Below A (-(B : ℚ)) S g)
    (hF : Lead a (-1) d (chart A B R z f))
    (hp : face a (-1) d (chart A B R z f) = p)
    (hD : R+d = r*((D : ℚ)+a*γ)) (hN : p.natDegree = r*γ)
    (hd : 0 < (D : ℚ)+a*γ) (hσ : 0 < (A : ℚ)-B+a)
    (ht : 1 < p.roots.toFinset.card) :
    ((D : ℚ)+a*γ)*p.roots.toFinset.card ≤ (A-B+a : ℚ)*γ := by
  obtain ⟨q,v,h,T,j,hv,_,he,hw⟩ := shifted_witness hr hγ hR hB hc hj hf hg hF hp hD hN
  have hc' : -(B : K) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hB.ne')
  rw [hD] at he hw
  exact normalized_count hc' (by omega) hd hσ (hp ▸ hF.nz) hv he hw hN ht
omit [CharZero K] in
lemma reciprocal_spacing (hF : Below a (-1) d F) (he : a*γ = -(1 : ℚ))
    (hp : face a (-1) d F = p) :
    ∀ i j : ℕ, p.coeff i ≠ 0 → p.coeff j ≠ 0 → i < j → i+γ ≤ j := by
  intro i j hi hj hij
  subst p
  obtain ⟨k,hk,_⟩ := hF.of_face_coeff (by norm_num) hi
  obtain ⟨l,hl,_⟩ := hF.of_face_coeff (by norm_num) hj
  have h : (j : ℚ)+γ*l = i+γ*k := by
    unfold wt at hk hl
    linear_combination γ*hk - γ*hl + (j-i)*he
  have h' : j+γ*l = i+γ*k := by exact_mod_cast h
  have hlk : l < k := Nat.lt_of_mul_lt_mul_left (by omega : γ*l < γ*k)
  have := Nat.mul_le_mul_left γ hlk
  rw [Nat.mul_succ] at this
  omega

lemma many_roots [IsAlgClosed K] [DecidableEq K]
    (hr : 0 < r) (hγ : 0 < γ)
    (hn : p.natDegree = r*γ) (ht : p.natTrailingDegree = 0)
    (hs : ∀ i j : ℕ, p.coeff i ≠ 0 → p.coeff j ≠ 0 → i < j → i+γ ≤ j) :
    γ ≤ p.roots.toFinset.card := by
  have h₀ : 0 < p.natDegree := by rw [hn]; exact Nat.mul_pos hr hγ
  obtain ⟨x,hx⟩ := large_root h₀ (le_refl _)
  have hx' : x ≠ 0 := by rintro rfl; rw [taylor_zero,ht,mul_zero] at hx; omega
  have h₁ := gap_order hx' (ne_zero_of_natDegree_gt h₀) hs
  have hp : 0 < (taylor x p).natTrailingDegree := Nat.pos_of_mul_pos_left (h₀.trans_le hx)
  exact Nat.le_of_mul_le_mul_right (by omega) hp

/-- With cap twice the degree factor and a unit discrepancy, a root
of normalized order at least two cannot serve as a starting anchor. -/
lemma no_depth_two [IsAlgClosed K] (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (hγ : 2 ≤ γ) (hA : 1+B = A) (hB : 0 < B)
    {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Below A (-(B : ℚ)) ↑(r*2 : ℕ) f) (hg : Below A (-(B : ℚ)) ↑(s*2 : ℕ) g)
    (hF : Anchor 0 (-1) r γ 0 (chart A B (r*2) z f))
    (hG : Anchor 0 (-1) s γ 0 (chart A B (s*2) z g)) : False := by
  classical
  let T := r*2+s*2-1
  have hT : T+1 = r*2+s*2 := by unfold T; omega
  have hscl := chart_pair (by omega : A+T = r*2+s*2+B) hf hg z hj
  have hc' : (B : K)*c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hB.ne') hc
  obtain ⟨a,i,j,ha,hσ,hd,_,hj₁,hj₂,hw,hp,hq,_,ht,_,hF',hG'⟩ :=
    next_chart hc' hscl hT hr hs hcop (by decide) hγ rfl le_rfl hF hG
  have hj' : j = 1 := by omega
  subst j
  have hi : i = 0 := by
    by_contra! h
    exact chart_depth hc' hscl hT hr hs hcop rfl (by omega) ha.le hF' hG'
  subst i
  have he : a*γ = -(1 : ℚ) := by simpa [wt,eq_comm] using hw
  have hlead := hp.lead (by norm_num)
  rw [mul_zero] at ht
  have hm := many_roots (by omega) (by omega) hp.degree ht
    (reciprocal_spacing hp.bound he rfl)
  have h₁ : (A : ℚ)-B = 1 := by rw [← hA,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  have h₂ : 0 < (A : ℚ)-B+a := by rwa [h₁]
  have h₃ := chart_count hr (by omega) (by omega) hB hc hj hf hg hlead rfl
    (effective_eq r 2 γ a) hp.degree hd h₂ (by omega)
  rw [h₁] at h₃
  have h₄ := le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℚ) |>.mpr hm) hd.le) h₃
  norm_num [he] at h₄
  linarith

/-- At a crossing the ratio (A−B)/D cannot be one half. -/
theorem no_half [IsAlgClosed K]
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (hA : m+B = A) (hm : 0 < m) (hB : 0 < B) (hab : Nat.Coprime A B) (hD : A ≤ D)
    {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Lead A (-(B : ℚ)) ↑(r*D : ℕ) f) (hg : Lead A (-(B : ℚ)) ↑(s*D : ℕ) g)
    (hlo : m*(face A (-(B : ℚ)) ↑(r*D : ℕ) f).natTrailingDegree < r*D)
    (hhi : r*D < m*(face A (-(B : ℚ)) ↑(r*D : ℕ) f).natDegree) :
    D ≠ 2*m := by
  intro he
  obtain ⟨_,_,γ,_,_,_,hγ,_,x,_,hx,hy⟩ :=
    necessary_root hr hs hcop hA hm hB hab hD hc hj hf hg hlo hhi
  have h := (root_orders hr hs hA hm (by omega) hj hf hg).2 0
  rw [taylor_zero,taylor_zero] at h
  obtain ⟨i,hi,_⟩ := split_ratio (by omega) hcop h
  rw [hi,mul_left_comm] at hlo
  have h₁ := Nat.lt_of_mul_lt_mul_left hlo
  have h₂ : i < 2 := Nat.lt_of_mul_lt_mul_left (by rwa [mul_comm m 2,← he])
  obtain ⟨j,hj',_⟩ := old_site hf.bound hB
    (coeff_natTrailingDegree_ne_zero.mpr hf.nz)
  have h₃ : A*(r*i) ≤ A*r := by
    apply Nat.mul_le_mul_left
    simpa using Nat.mul_le_mul_left r (show i ≤ 1 by omega)
  rw [hi] at hj'
  have h₄ : D ≤ A := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < r)
    rw [Nat.mul_comm r A]
    omega
  have he' : m = B := by omega
  have hd : B ∣ A := ⟨2,by omega⟩
  have hb := hab.gcd_eq_one
  rw [Nat.gcd_eq_right hd] at hb
  have h' : m = 1 := by omega
  have hD' : D = 2 := by omega
  subst h' hD'
  exact no_depth_two (γ := γ) (z := C x) hr hs hcop (by omega) hA hB hc hj hf.bound hg.bound
    (by simpa using chart_initial hf hx) (by simpa using chart_initial hg hy)
section Transfer
variable {H U : Plane K} {t t' d' e' : ℚ} {x y x' : ℕ}

/-- The upper endpoint of the leading form of H is the t-multiple
of the point with first coordinate x and weight d. -/
structure OnRay (a d : ℚ) (x : ℕ) (H : Plane K) (t : ℚ) : Prop where
  lead : Lead a (-1) (t*d) H
  aligned : ((face a (-1) (t*d) H).natDegree : ℚ) = t*x
omit [CharZero K] in
lemma OnRay.has_point (h : OnRay a d x H t) (hw : wt a (-1) x y = d) :
    ∃ i j : ℕ, (H.coeff i).coeff j ≠ 0 ∧ (i : ℚ) = t*x ∧ (j : ℚ) = t*y := by
  obtain ⟨j,hj,hc⟩ := h.lead.upper (by norm_num)
  refine ⟨_,j,hc,h.aligned,?_⟩
  rw [wt,h.aligned,← hw,wt] at hj
  linarith
omit [CharZero K] in
lemma OnRay.lower_bound (h : OnRay a d x H t) (hw : wt a (-1) x y = d)
    (hw' : wt b (-1) x y = d') (hb : Below b (-1) e' H) : t*d' ≤ e' := by
  obtain ⟨i,j,hc,hi,hj⟩ := h.has_point hw
  have hle := hb i j hc
  rw [wt,hi,hj] at hle
  rw [← hw',wt]
  linarith
omit [CharZero K] in
lemma Lead.minimal (h : Lead a (-1) d H) (hb : Below a (-1) e H) : d ≤ e := by
  obtain ⟨j,hj,hc⟩ := h.upper (by norm_num)
  exact hj ▸ hb _ _ hc

lemma OnRay.transfer (h : OnRay a d x H t)
    (hd : 0 < d) (hd' : 0 < d') (hw : wt a (-1) x y = d) (hw' : wt b (-1) x y = d')
    (hf : Lead b (-1) d' f) (hlo : (face b (-1) d' f).natTrailingDegree = x)
    (hhi : (face b (-1) d' f).natDegree = x')
    (hj : ∃ z : ℚ, Below b (-1) z (jac f H) ∧ z < d'+t*d'-(b+(-1))) :
    OnRay b d' x' H t := by
  obtain ⟨e,he⟩ := lead_exists b (by norm_num : (-1 : ℚ) ≠ 0) h.lead.ne
  have hle := h.lower_bound hw hw' he.bound
  have hz : bracketForm d' e (face b (-1) d' f) (face b (-1) e H) = 0 := by
    by_contra hn
    obtain ⟨z,hz,hlt⟩ := hj
    have := (jac_lead hf he hn).minimal hz
    linarith
  have ht := align_trailing hf.nz he.nz hz
  rw [hlo] at ht
  obtain ⟨j,hwj,hc⟩ := he.lower (by norm_num)
  have ha := h.lead.bound _ _ hc
  have heq : e = t*d' := by
    apply le_antisymm _ hle
    apply le_of_mul_le_mul_left _ hd
    have h₁ := mul_le_mul_of_nonneg_left ha hd'.le
    unfold wt at h₁ hw hw' hwj
    linear_combination h₁ - d'*hwj - (a-b)*ht - e*hw + e*hw'
  subst e
  have hi := align hf.nz he.nz hz
  rw [hhi] at hi
  exact ⟨he,mul_left_cancel₀ hd'.ne' (by linarith : d'*_ = d'*(t*x'))⟩
omit [CharZero K] in
lemma discrepancy_strict (hd : 0 < d) (hd' : 0 < d')
    (hw : wt a (-1) x y = d) (hw' : wt b (-1) x y = d')
    (hab : a < b) (hxy : x < y) (h : t'*d ≤ d+t*d-(a+(-1))) :
    t'*d' < d'+t*d'-(b+(-1)) := by
  have hxy' : (x : ℚ) < y := by exact_mod_cast hxy
  have hm : (b+(-1))*d < (a+(-1))*d' := by
    rw [← hw,← hw',wt,wt]
    linarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hxy')]
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith [mul_le_mul_of_nonneg_right h hd'.le]

/-- An aligned upper endpoint for every nonzero iterate. -/
def AllRays (a d : ℚ) (x : ℕ) (f H : Plane K) : Prop :=
  ∀ n : ℕ, (ham f ^ n) H ≠ 0 → ∃ t : ℚ, OnRay a d x ((ham f ^ n) H) t
omit [CharZero K] in
lemma AllRays.later (h : AllRays a d x f H) (n : ℕ) :
    AllRays a d x f ((ham f ^ n) H) := by
  intro m
  simpa only [pow_add,Module.End.mul_apply] using h (m+n)
omit [CharZero K] in
lemma AllRays.now (h : AllRays a d x f H) (hn : H ≠ 0) :
    ∃ t : ℚ, OnRay a d x H t := by
  simpa only [pow_zero,Module.End.one_apply] using h 0 (by simpa using hn)
omit [CharZero K] in
lemma killed_later (h : (ham f ^ n) H = 0) (i : ℕ) :
    (ham f ^ n) ((ham f ^ i) H) = 0 := by
  rw [← Module.End.mul_apply,← pow_add,Nat.add_comm,pow_add,Module.End.mul_apply,h,map_zero]

structure JoinEdge (f : Plane K) (a b d d' : ℚ) (x y x' : ℕ) : Prop where
  src : Lead a (-1) d f
  dst : Lead b (-1) d' f
  pos : 0 < d
  pos' : 0 < d'
  point : wt a (-1) x y = d
  point' : wt b (-1) x y = d'
  slope : a < b
  above : x < y
  bottom : (face b (-1) d' f).natTrailingDegree = x
  top : (face b (-1) d' f).natDegree = x'

lemma JoinEdge.propagate (he : JoinEdge f a b d d' x y x')
    (hkill : (ham f ^ n) H = 0) (hr : AllRays a d x f H) (h : OnRay a d x H t) :
    OnRay b d' x' H t := by
  induction n generalizing H t with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at hkill
    exact (h.lead.ne hkill).elim
  | succ n ih =>
    apply h.transfer he.pos he.pos' he.point he.point' he.dst he.bottom he.top
    by_cases hz : jac f H = 0
    · exact ⟨d'+t*d'-(b+(-1))-1,by rw [hz]; exact Below.zero _ _ _,by linarith⟩
    have hr' : AllRays a d x f (jac f H) := by
      simpa only [pow_one,ham_apply] using hr.later 1
    obtain ⟨z,hz'⟩ := hr'.now hz
    rw [pow_succ,Module.End.mul_apply,ham_apply] at hkill
    have hl := (ih hkill hr' hz').lead.bound
    have hle := hz'.lead.minimal (he.src.bound.bracket h.lead.bound)
    exact ⟨_,hl,discrepancy_strict he.pos he.pos' he.point he.point' he.slope he.above hle⟩

lemma JoinEdge.all (he : JoinEdge f a b d d' x y x')
    (hkill : (ham f ^ n) H = 0) (hr : AllRays a d x f H) :
    AllRays b d' x' f H := by
  intro j hj
  obtain ⟨t,ht⟩ := hr j hj
  exact ⟨t,he.propagate (killed_later hkill j) (hr.later j) ht⟩

/-- Every aligned chain gives integer multiples of the original high
corner, even when the chain was constructed at a different edge. -/
def Carries (f : Plane K) (a d : ℚ) (x X Y : ℕ) : Prop :=
  ∀ (H : Plane K) (n : ℕ) (t : ℚ), (ham f ^ n) H = 0 → AllRays a d x f H →
    OnRay a d x H t → ∃ i j : ℕ, (i : ℚ) = t*X ∧ (j : ℚ) = t*Y
omit [CharZero K] in
lemma carries_first (f : Plane K) (hw : wt a (-1) x y = d) : Carries f a d x x y := by
  intro H n t _ _ h
  obtain ⟨i,j,_,hi,hj⟩ := h.has_point hw
  exact ⟨i,j,hi,hj⟩

lemma JoinEdge.carries {X Y : ℕ} (he : JoinEdge f a b d d' x y x')
    (h : Carries f b d' x' X Y) : Carries f a d x X Y := by
  intro H n t hk hr ht
  exact h H n t hk (he.all hk hr) (he.propagate hk hr ht)

def Quiet (a d : ℚ) (f H : Plane K) : Prop :=
  ∀ (n : ℕ) (e : ℚ), Lead a (-1) e ((ham f ^ n) H) →
    bracketForm d e (face a (-1) d f) (face a (-1) e ((ham f ^ n) H)) = 0
omit [CharZero K] in
lemma Quiet.now (h : Quiet a d f H) (hh : Lead a (-1) e H) :
    bracketForm d e (face a (-1) d f) (face a (-1) e H) = 0 := by
  simpa only [pow_zero,Module.End.one_apply] using h 0 e (by simpa using hh)

lemma Quiet.rays (h : Quiet a d f H) (hf : Lead a (-1) d f) (hd : 0 < d) :
    AllRays a d (face a (-1) d f).natDegree f H := by
  intro n hn
  obtain ⟨z,hz⟩ := lead_exists a (by norm_num : (-1 : ℚ) ≠ 0) hn
  have hal := align hf.nz hz.nz (h n z hz)
  refine ⟨z/d,?_,?_⟩
  · rwa [div_mul_cancel₀ _ hd.ne']
  rw [div_mul_cancel₀ _ hd.ne']
  field_simp
  linarith
omit [CharZero K] in
lemma last_noisy (hk : (ham f ^ n) H = 0) (h : ¬ Quiet a d f H) :
    ∃ (Z : Plane K) (e : ℚ) (k : ℕ),
      (ham f ^ k) Z = 0 ∧ Lead a (-1) e Z ∧
      bracketForm d e (face a (-1) d f) (face a (-1) e Z) ≠ 0 ∧
      Quiet a d f (jac f Z) := by
  induction n generalizing H with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at hk
    exfalso
    apply h
    intro n e hn
    exact (hn.ne (by rw [hk,map_zero])).elim
  | succ n ih =>
    by_cases hq : Quiet a d f (jac f H)
    · unfold Quiet at h
      push Not at h
      obtain ⟨k,e,he,hne⟩ := h
      cases k with
      | zero =>
        rw [pow_zero,Module.End.one_apply] at he hne
        exact ⟨H,e,n+1,hk,he,hne,hq⟩
      | succ k =>
        rw [pow_succ,Module.End.mul_apply,ham_apply] at he hne
        exact (hne (hq k e he)).elim
    rw [pow_succ,Module.End.mul_apply,ham_apply] at hk
    exact ih hk hq
omit [CharZero K] in
lemma allRays_start (hr : AllRays a d x f (jac f H)) (ht : OnRay a d x H t) :
    AllRays a d x f H := by
  intro k h
  cases k with
  | zero =>
    rw [pow_zero,Module.End.one_apply]
    exact ⟨t,ht⟩
  | succ k =>
    rw [pow_succ,Module.End.mul_apply,ham_apply] at h ⊢
    exact hr k h
omit [CharZero K] in
lemma ray_from_alignment (hd : 0 < d) (hh : Lead a (-1) e H)
    (hal : d*(face a (-1) e H).natDegree = e*x) :
    OnRay a d x H (e/d) := by
  constructor
  · rwa [div_mul_cancel₀ _ hd.ne']
  rw [div_mul_cancel₀ _ hd.ne']
  field_simp
  linarith

lemma global_weight [IsAlgClosed K] [DecidableEq K] {c : K} {X Y : ℕ}
    (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hf : Lead a (-1) d f) (hd : 0 < d) (ha : 1 < a)
    (hm : 1 < (face a (-1) d f).roots.toFinset.card)
    (hr : Carries f a d (face a (-1) d f).natDegree X Y) :
    ∃ i j : ℕ, d*i = (a-1)*X ∧ d*j = (a-1)*Y := by
  have hb : (-1 : ℚ) ≠ 0 := by norm_num
  obtain ⟨v,hv,_⟩ := hf.upper hb
  have hp : 0 < (face a (-1) d f).natDegree + v := by
    by_contra! h
    have he : (face a (-1) d f).natDegree = 0 := by omega
    have he' : v = 0 := by omega
    simp [wt,he,he',hd.ne] at hv
  obtain ⟨H,n,hn,hk,hH⟩ := off_ray hc hj hp
  obtain ⟨e,he⟩ := lead_exists a hb hn
  have hq : ¬ Quiet a d f H := fun h => not_aligned hf he hb rfl hv hH (h.now he)
  obtain ⟨Z,h,k,hk',hz,hnz,hquiet⟩ := last_noisy hk hq
  have hv' := jac_lead hf hz hnz
  have hV := hquiet.now hv'
  have h₁ := aligned_degree (show ((-1 : ℚ) : K) ≠ 0 by norm_num) hd
    (show 0 < a+(-1) by linarith) hf.nz hv'.nz (face_jac hf.bound hz.bound).symm hV hm
  have h₂ := align hf.nz hv'.nz hV
  have ht := ray_from_alignment hd hz h₁
  have hu := ray_from_alignment hd hv' h₂
  have hrv := hquiet.rays hf hd
  have hkill : (ham f ^ k) (jac f Z) = 0 := by
    simpa only [pow_one,ham_apply] using killed_later hk' 1
  obtain ⟨i,j,hi,hj⟩ := hr _ _ _ hk' (allRays_start hrv ht) ht
  obtain ⟨i',j',hi',hj'⟩ := hr _ _ _ hkill hrv hu
  have calc' {i m : ℕ} {t : ℚ} (hi : (i : ℚ) = t/d*m) :
      d*i = t*m := by rw [hi]; field_simp
  rw [sub_eq_add_neg a]
  exact ⟨X+i-i',Y+j-j',difference_scale hd (by linarith) (calc' hi) (calc' hi'),
    difference_scale hd (by linarith) (calc' hj) (calc' hj')⟩
end Transfer
section High
variable {v x y i j : ℕ}

lemma two_or_large (hx : 0 < x) (h₁ : 0 < a) (h₂ : a < d)
    (hi : d*i = a*x) (hj : d*j = a*y) : d = 2*a ∨ 3 ≤ Nat.gcd x y := by
  let g := Nat.gcd x y
  let w : ℤ := i*Nat.gcdA x y + j*Nat.gcdB x y
  have he : d*(w : ℚ) = a*g := by
    have h : (g : ℚ) = x*(Nat.gcdA x y : ℚ) + y*(Nat.gcdB x y : ℚ) := by
      exact_mod_cast Nat.gcd_eq_gcd_ab x y
    unfold w
    push_cast
    linear_combination (Nat.gcdA x y : ℚ)*hi + (Nat.gcdB x y : ℚ)*hj - a*h
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hg' : (0 : ℚ) < g := by exact_mod_cast hg
  have hd := h₁.trans h₂
  have hw : 0 < w := by
    suffices (0 : ℚ) < w by exact_mod_cast this
    exact pos_of_mul_pos_right (he.symm ▸ mul_pos h₁ hg') hd.le
  have hlt : w < (g : ℤ) := by
    suffices (w : ℚ) < g by exact_mod_cast this
    exact lt_of_mul_lt_mul_left (he.trans_lt (mul_lt_mul_of_pos_right h₂ hg')) hd.le
  by_cases h : 3 ≤ g
  · exact .inr h
  have hw₁ : w = 1 := by omega
  have hg₂ : g = 2 := by omega
  rw [hw₁,hg₂] at he
  norm_num at he
  exact .inl (by linarith)

lemma not_half_edge [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (ha : 1 < a) (huv : u < v) (hij : j < i) (hi : i < u)
    (he : wt a (-1) i j = wt a (-1) u v)
    (hf : Crest a (-1) r u v f) (hg : Crest a (-1) s u v g)
    (hl : (face a (-1) (r*wt a (-1) u v) f).natTrailingDegree = r*i) :
    wt a (-1) u v ≠ 2*(a-1) := by
  intro hw
  have h : (i : ℚ)*(a-1) < wt a (-1) u v := by
    rw [← he,wt]
    linarith [show (j : ℚ) < i by exact_mod_cast hij]
  have hi' : i < 2 := by
    rw [hw] at h
    exact_mod_cast lt_of_mul_lt_mul_right h (by linarith : 0 ≤ a-1)
  obtain ⟨rfl,rfl⟩ : i = 1 ∧ j = 0 := by omega
  rw [hw] at he
  norm_num [wt] at he
  have ha' : a = 2 := by linarith
  subst a
  norm_num at hw
  have hf' := hf.lead (by norm_num)
  have hg' := hg.lead (by norm_num)
  have hh := hf.degree
  rw [hw] at hh hl hf' hg'
  norm_num at hl
  have hu : 2 < u := by
    have hu : 2 ≤ u := by omega
    by_contra! h
    have : u = 2 := by omega
    subst u
    norm_num [wt] at hw
    have hv : v = 2 := by exact_mod_cast (show (v : ℚ) = 2 by linarith)
    omega
  apply no_half hr hs hcop (by decide : 1+1 = 2) one_pos one_pos (by decide)
    (by decide : 2 ≤ 2) hc hj (by simpa using hf') (by simpa using hg') _ _ rfl
  · norm_num
    simpa using (show (face 2 (-1) (r*2) f).natTrailingDegree < r*2 by rw [hl]; omega)
  norm_num
  simpa using (show r*2 < (face 2 (-1) (r*2) f).natDegree by
    rw [hh]; exact Nat.mul_lt_mul_of_pos_left hu (by omega))

lemma strict_corner [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (hu : 0 < u) (hv : u ≤ v)
    (hf : Anchor b (-1) r u v f) (hg : Anchor b (-1) s u v g) : u < v := by
  obtain ⟨a,_,_,k,_,ha,_,_,_,_,hk,he,_⟩ :=
    negative_step hc hj hr hs hcop hu hv hf hg
  have hu' : (0 : ℚ) < u := by exact_mod_cast hu
  have hk' : (1 : ℚ) < k := by exact_mod_cast (by omega : 1 < k)
  have hw : 0 < wt a (-1) u v :=
    pos_of_mul_pos_left (he.symm ▸ mul_pos (sub_pos.mpr ha) hu') (Nat.cast_nonneg _)
  have h := mul_lt_mul_of_pos_left hk' hw
  rw [he] at h
  unfold wt at h
  exact_mod_cast (show (u : ℚ) < v by linarith)

/-- The lower endpoint on one edge is the upper endpoint for the
next. The auxiliary chain may begin arbitrarily far down the walk. -/
def Tracked (f : Plane K) (b : ℚ) (r u v x y : ℕ) : Prop :=
  ∀ a : ℚ, a < b → 0 < wt a (-1) u v → Crest a (-1) r u v f →
    Carries f a (r*wt a (-1) u v) (r*u) (r*x) (r*y)
omit [CharZero K] in
lemma start_tracking (f : Plane K) (b : ℚ) (r u v : ℕ) : Tracked f b r u v u v :=
  fun a _ _ _ => carries_first f (wt_scale a (-1) r u v)

lemma Tracked.continue_down (h : Tracked f b r u v x y) (hr : 1 < r)
    (ha : a < b) (hd : 0 < wt a (-1) u v) (hij : i < j)
    (hf : Crest a (-1) r u v f) (he : wt a (-1) i j = wt a (-1) u v)
    (hl : (face a (-1) (r*wt a (-1) u v) f).natTrailingDegree = r*i) :
    Tracked f a r i j x y := by
  intro z hz hd' hp
  have hr' : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
  have hm : JoinEdge f z a (r*wt z (-1) i j) (r*wt a (-1) u v) (r*i) (r*j) (r*u) :=
    ⟨hp.lead (by norm_num), hf.lead (by norm_num), mul_pos hr' hd', mul_pos hr' hd,
      wt_scale _ _ _ _ _,by rw [wt_scale,he],hz,Nat.mul_lt_mul_of_pos_left hij (by omega),
      hl,hf.degree⟩
  exact hm.carries (h a ha hd hf)

lemma Tracked.finish [IsAlgClosed K] {c : K}
    (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (hx : 0 < x) (h : Tracked f b r u v x y)
    (ha : 1 < a) (hab : a < b) (hd : 0 < wt a (-1) u v)
    (huv : u < v) (hij : j < i) (hi : i < u)
    (he : wt a (-1) i j = wt a (-1) u v)
    (hf : Crest a (-1) r u v f) (hg : Crest a (-1) s u v g)
    (hl : (face a (-1) (r*wt a (-1) u v) f).natTrailingDegree = r*i) :
    3 ≤ Nat.gcd x y := by
  classical
  have hr' : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
  have hm := at_least_two
    (show 0 < (face a (-1) (r*wt a (-1) u v) f).natTrailingDegree by
      rw [hl]; exact Nat.mul_pos (by omega) (by omega))
    (by rw [hl,hf.degree]; exact Nat.mul_lt_mul_of_pos_left hi (by omega))
  have hcar := h a hab hd hf
  rw [← hf.degree] at hcar
  obtain ⟨k,l,hk,hl'⟩ := global_weight hc hj (hf.lead (by norm_num)) (mul_pos hr' hd) ha hm hcar
  push_cast at hk hl'
  have hlo : a-1 < wt a (-1) u v := by
    rw [← he,wt]
    have h₁ : (j : ℚ)+1 ≤ i := by exact_mod_cast hij
    linarith [mul_le_mul_of_nonneg_left h₁ (zero_lt_one.trans ha).le,
      mul_nonneg (sub_pos.mpr ha).le (Nat.cast_nonneg (α := ℚ) j)]
  have hk' : wt a (-1) u v*k = (a-1)*x := by
    apply mul_left_cancel₀ hr'.ne'
    linarith
  have hl'' : wt a (-1) u v*l = (a-1)*y := by
    apply mul_left_cancel₀ hr'.ne'
    linarith
  exact (two_or_large hx (sub_pos.mpr ha) hlo hk' hl'').resolve_left
    (not_half_edge hc hj hr hs hcop ha huv hij hi he hf hg hl)

theorem track_crossing [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (hx₀ : 0 < x) (h : Tracked f b r u v x y) (hu : 0 < u) (hv : u ≤ v)
    (hf : Anchor b (-1) r u v f) (hg : Anchor b (-1) s u v g) :
    3 ≤ Nat.gcd x y := by
  induction u using Nat.strong_induction_on generalizing b v with
  | h u ih =>
    have huv := strict_corner hc hj hr hs hcop hu hv hf hg
    have hb : (-1 : ℚ) ≠ 0 := by norm_num
    obtain ⟨a,hab,h₁,h₂,ht⟩ := next_line hc hj hr hs hu hb hf hg
    have hr' : (1 : ℚ) < r := by exact_mod_cast hr
    have hs' : (1 : ℚ) < s := by exact_mod_cast hs
    have hx : a ≤ r*wt a (-1) u v ∨ a ≤ s*wt a (-1) u v := by
      rcases (origin hc hj).1 with h|h
      · left; simpa [wt] using h₁.bound 1 0 h
      right; simpa [wt] using h₂.bound 1 0 h
    have ha := hx.elim (negative_height hr hu hv) (negative_height hs hu hv)
    have hp : 0 < wt a (-1) u v := by
      rcases hx with hx|hx
      · exact pos_of_mul_pos_right (by linarith : 0 < r*wt a (-1) u v) (by linarith : (0:ℚ) ≤ r)
      exact pos_of_mul_pos_right (by linarith : 0 < s*wt a (-1) u v) (by linarith : (0:ℚ) ≤ s)
    have hd : a + (-1) < r*wt a (-1) u v + s*wt a (-1) u v := by
      rcases hx with hx|hx <;>
        linarith [mul_pos (zero_lt_one.trans hr') hp,mul_pos (zero_lt_one.trans hs') hp]
    obtain ⟨i,j,hi,he,hpi,_,hp',hq'⟩ :=
      next_anchor hj (by omega) hcop hb h₁ h₂ ht hp hd
    have hi' : 0 < i := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at he
      simp only [wt,Nat.cast_zero,mul_zero,zero_add] at he hp
      linarith [Nat.cast_nonneg (α := ℚ) j]
    rcases lt_or_ge j i with hij|hij
    · exact h.finish hc hj hr hs hcop hx₀ ha hab hp huv hij hi he h₁ h₂ hpi
    have hij' := strict_corner hc hj hr hs hcop hi' hij hp' hq'
    exact ih i hi (h.continue_down hr hab hp hij' h₁ he hpi) hi' hij hp' hq'

lemma single_high [IsAlgClosed K] {c : K} (hc : c ≠ 0)
    (hj : jac f g = C (C c)) (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (hu : 0 < u) (hv : u ≤ v) (hf : f.natDegree = r*u) (hg : g.natDegree = s*u)
    (hl : f.leadingCoeff.natTrailingDegree = r*v) :
    u < v ∧ 3 ≤ Nat.gcd u v := by
  have hp : 0 < f.natDegree := hf.symm ▸ Nat.mul_pos (by omega) hu
  have hq : 0 < g.natDegree := hg.symm ▸ Nat.mul_pos (by omega) hu
  have he := order_ratio (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp))
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hq))
    (LinearCoordinate.leading_relation f g c hp hq hj)
  rw [hf,hg,hl] at he
  have hk : g.leadingCoeff.natTrailingDegree = s*v := by
    apply Nat.mul_left_cancel hp
    rw [hf,← he]
    ring
  let A := ((r*v : ℕ) : ℚ) + ((s*v : ℕ) : ℚ) + 1
  have hr' : ((r*v : ℕ) : ℚ) < A := by
    dsimp [A]
    linarith [Nat.cast_nonneg (α := ℚ) (s*v)]
  have hs' : ((s*v : ℕ) : ℚ) < A := by
    dsimp [A]
    linarith [Nat.cast_nonneg (α := ℚ) (r*v)]
  have h₁ := anchor_negative (by omega) hf hl hr'
  have h₂ := anchor_negative (by omega) hg hk hs'
  exact ⟨strict_corner hc hj hr hs hcop hu hv h₁ h₂,
    track_crossing hc hj hr hs hcop hu (start_tracking f _ _ _ _) hu hv h₁ h₂⟩

/-- The high corner has a common divisor greater than two. The
coordinates are divided by the relatively prime degree factors r,s. -/
theorem high_corner [IsAlgClosed K] {c : K} (hc : c ≠ 0)
    (hj : jac f g = C (C c)) (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (hu : 0 < u) (hv : u ≤ v) (hf : f.natDegree = r*u) (hg : g.natDegree = s*u)
    (hl : f.leadingCoeff.natDegree = r*v) :
    u < v ∧ 3 ≤ Nat.gcd u v := by
  classical
  have hn : 0 < f.natDegree := hf.symm ▸ Nat.mul_pos (by omega) hu
  have hlead : Lead 0 1 f.natDegree (transpose f) := by
    constructor
    · intro i j h
      rw [transpose_coeff] at h
      simpa [wt] using (show (j : ℚ) ≤ f.natDegree by
        exact_mod_cast (row_le.mp le_rfl j i h))
    rw [face_leading]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn)
  obtain ⟨k,hk,he⟩ := face_size (neg_ne_zero.mpr hc) (transpose_jac hj) hlead
    (by exact_mod_cast hn) one_ne_zero (by norm_num)
    (show (face 0 1 f.natDegree (transpose f)).natDegree = f.leadingCoeff.natDegree by
      rw [face_leading])
    (show wt 0 1 f.leadingCoeff.natDegree f.natDegree = f.natDegree by simp [wt])
  rcases he with he|⟨hk',he,_⟩
  · rw [face_leading,he] at hk
    obtain ⟨z,hz⟩ := large_root (by rw [hl]; exact Nat.mul_pos (by omega) (by omega)) hk
    rw [one_mul] at hz
    let σ : K[X] →+* K[X] := (taylorAlgHom z).toRingHom
    have hi : Function.Injective σ := taylor_injective z
    have hσ : ∀ p : K[X], (σ p).derivative = σ p.derivative := deriv_taylor z
    have hj' : jac (f.map σ) (g.map σ) = C (C c) := by
      rw [jac_map σ hσ,hj,map_C]
      exact congrArg C (taylor_C z c)
    apply single_high hc hj' hr hs hcop hu hv
      (by rwa [natDegree_map_eq_of_injective hi]) (by rwa [natDegree_map_eq_of_injective hi])
    rw [leadingCoeff_map_of_injective hi,← hl]
    exact le_antisymm ((natTrailingDegree_le_natDegree _).trans_eq (natDegree_taylor _ _)) hz
  simp only [zero_add,one_mul] at he
  have h : f.natDegree*k = f.leadingCoeff.natDegree := by exact_mod_cast he
  rw [hf,hl,Nat.mul_assoc] at h
  have h' := Nat.mul_left_cancel (by omega : 0 < r) h
  have hu' := (high_degree hc hj hr hs hcop hu hf hg hl hv).1
  rw [← h',Nat.gcd_eq_left (dvd_mul_right _ _)]
  exact ⟨lt_mul_of_one_lt_right hu (by omega),by omega⟩
end High
section Source
variable {v : ℕ}

/-- An actual rectangular pair with the specified normalized exponents.
We keep the order of the two axes here. -/
def BoxCorner (K : Type*) [Field K] (r s u v : ℕ) : Prop :=
  0 < u ∧ 0 < v ∧ ∃ (f g : Plane K) (c : K), c ≠ 0 ∧ jac f g = C (C c) ∧
    f.natDegree = r*u ∧ g.natDegree = s*u ∧
    f.leadingCoeff.natDegree = r*v ∧ g.leadingCoeff.natDegree = s*v ∧
    Rectangle f ∧ Rectangle g

/-- A rectangular source for a normalized axial degree. -/
def HasSource (K : Type*) [Field K] (r s n : ℕ) : Prop :=
  ∃ i j t k : ℕ, BoxCorner K r s i j ∧ 0 < t ∧ 0 < k ∧ n = t*(i+k*j)
omit [CharZero K] in
lemma BoxCorner.turn (hr : 1 < r) (hs : 1 < s) (h : BoxCorner K r s u v) :
    BoxCorner K r s v u := by
  obtain ⟨hu,hv,f,g,c,hc,hj,hn,hm,hl,hk,hf,hg⟩ := h
  obtain ⟨hp,hp',hpR⟩ :=
    transpose_rectangle hf (ne_zero_of_natDegree_gt
      (by rw [hn]; exact Nat.mul_pos (by omega) hu : 0 < f.natDegree))
  obtain ⟨hq,hq',hqR⟩ :=
    transpose_rectangle hg (ne_zero_of_natDegree_gt
      (by rw [hm]; exact Nat.mul_pos (by omega) hu : 0 < g.natDegree))
  exact ⟨hv,hu,transpose f,transpose g,-c,neg_ne_zero.mpr hc,transpose_jac hj,
    hp.trans hl,hq.trans hk,hp'.trans hn,hq'.trans hm,hpR,hqR⟩

lemma BoxCorner.high [IsAlgClosed K] (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s)
    (h : BoxCorner K r s u v) (hle : u ≤ v) :
    u < v ∧ 3 ≤ Nat.gcd u v ∧ 4 ≤ u ∧ 16 ≤ u+v := by
  obtain ⟨hu,_,f,g,c,hc,hj,hn,hm,hl,_⟩ := h
  obtain ⟨hlt,hg⟩ := high_corner hc hj hr hs hcop hu hle hn hm hl
  exact ⟨hlt,hg,high_degree hc hj hr hs hcop hu hn hm hl hle⟩

lemma BoxCorner.constraints [IsAlgClosed K] (hr : 1 < r) (hs : 1 < s)
    (hcop : Nat.Coprime r s) (h : BoxCorner K r s u v) :
    u ≠ v ∧ 3 ≤ Nat.gcd u v ∧ 4 ≤ u ∧ 4 ≤ v ∧ 16 ≤ u+v := by
  rcases le_total u v with huv|hvu
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := h.high hr hs hcop huv
    exact ⟨h₁.ne,h₂,h₃,h₃.trans huv,h₄⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (h.turn hr hs).high hr hs hcop hvu
  rw [Nat.gcd_comm]
  exact ⟨h₁.ne',h₂,h₃.trans hvu,h₃,by omega⟩

lemma reciprocal_cost [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (ha : 0 < a) (hf : Crest a 1 r u 0 f)
    (hn : (face a 1 (r*wt a 1 u 0) f).coeff (r*u-1) = 0)
    (hi : i < u) (he : wt a 1 i j = wt a 1 u 0)
    (ho : (face a 1 (r*wt a 1 u 0) f).natTrailingDegree = r*i) :
    ∃ k : ℕ, 0 < k ∧ u = i+k*j := by
  classical
  have hu : 0 < u := by omega
  have hd : 0 < r*wt a 1 u 0 := by unfold wt; positivity
  have hm := centered_many
    (show 0 < (face a 1 (r*wt a 1 u 0) f).natDegree by
      rw [hf.degree]; exact Nat.mul_pos (by omega) hu)
    (by rw [ho,hf.degree]; exact Nat.mul_lt_mul_of_pos_left hi (by omega))
    (by rwa [hf.degree])
  obtain ⟨k,hk,hcase⟩ := face_size hc hj (hf.lead one_ne_zero) hd one_ne_zero
    (by linarith) hf.degree (wt_scale a 1 r u 0)
  obtain ⟨hk',hke,_⟩ := hcase.resolve_left (by omega)
  have h₁ : a*(k : ℚ) = a+1 := by
    apply mul_right_cancel₀ (show (r : ℚ)*u ≠ 0 by positivity)
    unfold wt at hke
    push_cast at hke
    linarith
  refine ⟨k-1,by omega,?_⟩
  suffices (u : ℚ) = i+↑(k-1 : ℕ)*j by exact_mod_cast this
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
  apply mul_left_cancel₀ ha.ne'
  unfold wt at he
  push_cast at he
  linarith [congrArg (fun x => x*(j : ℚ)) h₁]

lemma box_centered [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s) (hu : 0 < u)
    (hn : f.natDegree = r*u) (hm : g.natDegree = s*u)
    (hl : f.leadingCoeff.natDegree = r*v) (hk : g.leadingCoeff.natDegree = s*v)
    (hnext : (f.coeff (r*u-1)).natDegree ≤ r*v) :
    BoxCorner K r s u v ∨ v = 0 ∧ UpperEdge K c r s u := by
  obtain ⟨n,hf⟩ := total_bound f
  obtain ⟨m,hg⟩ := total_bound g
  let A : ℚ := n + (m : ℚ) + 1
  have hA : 0 < A := by unfold A; positivity
  have h₁ := anchor_positive (Nat.mul_pos (by omega) hu) hn hl hf
    (show (n : ℚ) < A by unfold A; linarith [Nat.cast_nonneg (α := ℚ) m]) hA
  have h₂ := anchor_positive (Nat.mul_pos (by omega) hu) hm hk hg
    (show (m : ℚ) < A by unfold A; linarith [Nat.cast_nonneg (α := ℚ) n]) hA
  obtain ⟨a,_,hp,hq,ht⟩ := next_line hc hj hr hs hu one_ne_zero h₁ h₂
  rcases le_or_gt a 0 with ha|ha
  · have hr₁ := (top_row hA ha h₁ hp).1
    have hr₂ := (top_row hA ha h₂ hq).1
    have hv : 0 < v := by
      by_contra! h
      have h' : v = 0 := by omega
      rw [h',mul_zero] at hr₁ hr₂
      rcases (origin hc hj).2 with h|h
      · exact Nat.not_succ_le_zero 0 ((le_natDegree_of_ne_zero h).trans (hr₁ 0))
      exact Nat.not_succ_le_zero 0 ((le_natDegree_of_ne_zero h).trans (hr₂ 0))
    rw [← hl] at hr₁
    rw [← hk] at hr₂
    exact .inl ⟨hu,hv,f,g,c,hc,hj,hn,hm,hl,hk,hr₁,hr₂⟩
  obtain ⟨i,j,hi,hj',he,ho,hp',hq'⟩ := positive_step hc hj hr hs hcop hu ha hp hq ht
  have h₃ : (face a 1 (r*wt a 1 u v) f).coeff (r*u-1) = 0 := by
    by_contra h
    obtain ⟨l,hl',hc'⟩ := crest_predecessor hp (Nat.mul_pos (by omega) hu) h
    have hle := (le_natDegree_of_ne_zero hc').trans hnext
    have : (l : ℚ) ≤ ↑(r*v : ℕ) := by exact_mod_cast hle
    linarith
  obtain ⟨rfl,ha'⟩ := crest_restriction hc hj ha (by omega) hu hp hi ho h₃
  exact .inr ⟨rfl,f,g,a,i,j,hj,ha,ha',hp,hq,h₃,hi,hj',he,ho,hp',hq'⟩

lemma box_first [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s) (hu : 0 < u)
    (hn : f.natDegree = r*u) (hm : g.natDegree = s*u)
    (hl : f.leadingCoeff.natDegree = r*v) (hk : g.leadingCoeff.natDegree = s*v) :
    BoxCorner K r s u v ∨ v = 0 ∧ UpperEdge K c r s u := by
  obtain ⟨t,ht⟩ := center (Nat.mul_pos (by omega) hu) hn
  rw [hl] at ht
  have hj' : jac (taylor t f) (taylor t g) = C (C c) := by rw [jac_shift,hj,taylor_C]
  exact box_centered hc hj' hr hs hcop hu ((natDegree_taylor _ _).trans hn)
    ((natDegree_taylor _ _).trans hm) (by rwa [leadingCoeff_taylor])
    (by rwa [leadingCoeff_taylor]) ht

lemma box_last [IsAlgClosed K] {A : ℚ} {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s) (hu : 0 < u) (hv : 0 < v)
    (hA : 0 < A) (hA' : A ≤ 1) (hf : Anchor A 1 r u v f) (hg : Anchor A 1 s u v g) :
    BoxCorner K r s u v := by
  obtain ⟨a,ha',hp,hq,ht⟩ := next_line hc hj hr hs hu one_ne_zero hf hg
  rcases le_or_gt a 0 with ha|ha
  · obtain ⟨hn,hl⟩ := (top_row hA ha hf hp).2
    obtain ⟨hm,hk⟩ := (top_row hA ha hg hq).2
    exact BoxCorner.turn hr hs ((box_first (neg_ne_zero.mpr hc) (transpose_jac hj)
      hr hs hcop hv hn hm hl hk).resolve_right (fun h => hu.ne' h.1))
  obtain ⟨i,_,hi,_,_,ho,_⟩ := positive_step hc hj hr hs hcop hu ha hp hq ht
  have h₃ : (face a 1 (r*wt a 1 u v) f).coeff (r*u-1) = 0 := by
    by_contra h
    obtain ⟨l,hl,_⟩ := crest_predecessor hp (Nat.mul_pos (by omega) hu) h
    have hlt : (↑(r*v : ℕ) : ℚ) < l := by linarith
    have hlt' : r*v < l := by exact_mod_cast hlt
    have : (↑(r*v : ℕ) : ℚ)+1 ≤ l := by exact_mod_cast hlt'
    linarith
  exact (hv.ne' (crest_restriction hc hj ha (by omega) hu hp hi ho h₃).1).elim

lemma box_linear [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s) (hu : 0 < u)
    (hf : Crest 1 1 r u 0 f) (hg : Crest 1 1 s u 0 g)
    (hnext : (face 1 1 (r*wt 1 1 u 0) f).coeff (r*u-1) = 0)
    (ht : (face 1 1 (r*wt 1 1 u 0) f).natTrailingDegree < r*u) :
    HasSource K r s u := by
  have hn : 0 < r*u := Nat.mul_pos (by omega) hu
  have hm : 0 < s*u := Nat.mul_pos (by omega) hu
  obtain ⟨t,ht₁,ht₂⟩ := shift_root hn hf.degree ht hnext
  have hj' : jac (taylor (C t*X) f) (taylor (C t*X) g) = C (C c) := by
    rw [jac_shift,hj,taylor_C]
  rw [← (linear_shear hf.bound t).2] at ht₁ ht₂
  obtain ⟨i,j,_,hj'',he,ho,hp,hq⟩ := positive_step hc hj' hr hs hcop hu
    zero_lt_one (hf.shear t hn) (hg.shear t hm) (.inl ht₂)
  rw [ho] at ht₁
  have hi : 0 < i := Nat.pos_of_mul_pos_left ht₁
  have h : i+j = u := by
    simp [wt] at he
    exact_mod_cast he
  exact ⟨i,j,1,1,box_last hc hj' hr hs hcop hi hj'' zero_lt_one le_rfl hp hq,
    one_pos,one_pos,by simpa using h.symm⟩

theorem box_axis [IsAlgClosed K] {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s) (hu : 0 < u)
    (hn : f.natDegree = r*u) (hm : g.natDegree = s*u)
    (hl : f.leadingCoeff.natDegree = r*0) (hk : g.leadingCoeff.natDegree = s*0) :
    HasSource K r s u := by
  induction u using Nat.strong_induction_on generalizing f g c with
  | h u ih =>
    rcases box_first hc hj hr hs hcop hu hn hm hl hk with h|⟨_,h⟩
    · exact (lt_irrefl 0 h.2.1).elim
    obtain ⟨p,q,a,i,j,hj',ha,ha',hp,hq,hnext,hi,hj'',he,ho,hp',hq'⟩ := h
    rcases ha'.eq_or_lt with rfl|ha''
    · exact box_linear hc hj' hr hs hcop hu hp hq hnext
        (by rw [ho]; exact Nat.mul_lt_mul_of_pos_left hi (by omega))
    obtain ⟨k,hk',hke⟩ := reciprocal_cost hc hj' hr ha hp hnext hi he ho
    rcases Nat.eq_zero_or_pos i with he'|hi'
    · subst i
      have hlt : j < u := by
        simp only [wt,Nat.cast_zero,mul_zero,one_mul,zero_add,add_zero] at he
        have : (j : ℚ) < u := he.trans_lt (mul_lt_of_lt_one_left (by positivity) ha'')
        exact_mod_cast this
      obtain ⟨hn',hl'⟩ := axis_anchor ha hp'
      obtain ⟨hm',hk'⟩ := axis_anchor ha hq'
      obtain ⟨x,y,t,d,hbox,ht,hd,hj⟩ :=
        ih j hlt (neg_ne_zero.mpr hc) (transpose_jac hj') hj'' hn' hm' hl' hk'
      refine ⟨x,y,k*t,d,hbox,Nat.mul_pos (by omega) ht,hd,?_⟩
      rw [hke,zero_add,hj,mul_assoc]
    exact ⟨i,j,1,k,box_last hc hj' hr hs hcop hi' hj'' ha ha' hp' hq',one_pos,hk',
      by rw [one_mul,hke]⟩

theorem corner_source {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s) (hu : 0 < u)
    (hn : f.natDegree = r*u) (hm : g.natDegree = s*u)
    (hl : f.leadingCoeff.natDegree = r*v) (hk : g.leadingCoeff.natDegree = s*v) :
    (v = 0 ∧ HasSource (AlgebraicClosure K) r s u) ∨
    BoxCorner (AlgebraicClosure K) r s u v := by
  let L := AlgebraicClosure K
  let ι := algebraMap K L
  let σ := Polynomial.mapRingHom ι
  have hi : Function.Injective σ := Polynomial.map_injective ι ι.injective
  have hσ (p : K[X]) : (σ p).derivative = σ p.derivative := derivative_map _ ι
  have he : jac (f.map σ) (g.map σ) = C (C (ι c)) := by
    rw [jac_map σ hσ,hj,map_C]
    exact congrArg C (Polynomial.map_C ι)
  have hd (p : Plane K) :
      (p.map σ).leadingCoeff.natDegree = p.leadingCoeff.natDegree := by
    rw [leadingCoeff_map_of_injective hi]
    exact natDegree_map_eq_of_injective ι.injective p.leadingCoeff
  have hf := (natDegree_map_eq_of_injective hi _).trans hn
  have hg := (natDegree_map_eq_of_injective hi _).trans hm
  have hc' := (map_ne_zero_iff ι ι.injective).mpr hc
  rcases Nat.eq_zero_or_pos v with rfl|hv
  · exact .inl ⟨rfl,box_axis hc' he hr hs hcop hu hf hg ((hd _).trans hl) ((hd _).trans hk)⟩
  exact .inr ((box_first hc' he hr hs hcop hu hf hg ((hd _).trans hl) ((hd _).trans hk)).resolve_right
    (fun h => hv.ne' h.1))

lemma HasSource.split [IsAlgClosed K] (hr : 1 < r) (hs : 1 < s)
    (hcop : Nat.Coprime r s) (h : HasSource K r s n) :
    ∃ p q : ℕ, 3 ≤ p ∧ 3 ≤ q ∧ n = p*q := by
  obtain ⟨i,j,t,k,hij,ht,hk,hn⟩ := h
  obtain ⟨hne,hg,hi,hj,_⟩ := hij.constraints hr hs hcop
  let p := Nat.gcd i j
  obtain ⟨a,ha⟩ := (show p ∣ i from Nat.gcd_dvd_left _ _)
  obtain ⟨b,hb⟩ := (show p ∣ j from Nat.gcd_dvd_right _ _)
  have ha' := Nat.pos_of_mul_pos_left (by omega : 0 < p*a)
  have hb' := Nat.pos_of_mul_pos_left (by omega : 0 < p*b)
  have hne' : a ≠ b := by rintro rfl; omega
  have hk' := Nat.le_mul_of_pos_left b hk
  refine ⟨p,t*(a+k*b),hg,le_trans (by omega : 3 ≤ a+k*b) (Nat.le_mul_of_pos_left _ ht),?_⟩
  rw [hn,ha,hb]
  ring

theorem axial_factors {c : K} (hc : c ≠ 0) (hj : jac f g = C (C c))
    (hr : 1 < r) (hs : 1 < s) (hcop : Nat.Coprime r s) (hu : 0 < u)
    (hn : f.natDegree = r*u) (hm : g.natDegree = s*u)
    (hl : f.leadingCoeff.natDegree = 0) (hk : g.leadingCoeff.natDegree = 0) :
    ∃ p q : ℕ, 3 ≤ p ∧ 3 ≤ q ∧ u = p*q := by
  obtain h|h := corner_source hc hj hr hs hcop hu hn hm
    (show f.leadingCoeff.natDegree = r*0 by simpa) (by simpa)
  · exact h.2.split hr hs hcop
  exact (lt_irrefl 0 h.2.1).elim
end Source
end
end JacobianPlane.PlaneFaces
end

/-! ## The twice-prime criterion -/

private lemma remaining_large {a b p n : ℕ} (hp : Nat.Prime p) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (he : a*b = p*n) : 3 ≤ n := by
  have h := hp.dvd_mul.mp (show p ∣ a*b by rw [he]; exact dvd_mul_right _ _)
  rcases h with ⟨t,ht⟩|⟨t,ht⟩
  · have ht₀ : 0 < t := Nat.pos_of_mul_pos_left (by omega : 0 < p*t)
    rw [ht,mul_assoc] at he
    rw [← Nat.mul_left_cancel hp.pos he]
    exact hb.trans (Nat.le_mul_of_pos_left _ ht₀)
  have ht₀ : 0 < t := Nat.pos_of_mul_pos_left (by omega : 0 < p*t)
  rw [ht,mul_left_comm] at he
  rw [← Nat.mul_left_cancel hp.pos he]
  exact ha.trans (Nat.le_mul_of_pos_right _ ht₀)

theorem root_mo_302576_solution : type_of% @OMA.S_mo_302576.main := by
  intro p q Q hj hQ _hg hd
  let F : MvPolynomial.RegularFunction ℂ (Fin 2) (Fin 2) := ![p, q]
  have hj' : ∃ c : ℂ, c ≠ 0 ∧ F.Jacobian.det = MvPolynomial.C c := by
    obtain ⟨c,hc,h⟩ := hj
    refine ⟨c,hc,?_⟩
    rw [Matrix.det_fin_two]
    change MvPolynomial.pderiv 0 p * MvPolynomial.pderiv 1 q -
      MvPolynomial.pderiv 0 q * MvPolynomial.pderiv 1 p = _
    rw [mul_comm (MvPolynomial.pderiv 0 q)]
    exact h
  have hInv : JacobianPlane.InvertiblePair F := by
    by_contra hbad
    obtain ⟨r,s,u,a,b,ht,ha,hn,hm⟩ := JacobianPlane.total_factors hj' hbad
    obtain ⟨hr,hs,he,hu,f,g,c,hc,hj0,hf,hg,hl,hk⟩ := ht
    rw [mul_zero] at hl hk
    obtain ⟨i,j,hi,hj1,hu'⟩ := JacobianPlane.PlaneFaces.axial_factors hc hj0 hr hs he hu hf hg hl hk
    have hd' : Nat.gcd (F 0).totalDegree (F 1).totalDegree = 2*Q := hd
    rw [hn,hm,Nat.gcd_mul_right,hu',← mul_assoc,mul_comm 2 Q] at hd'
    have ha' : 0 < a := lt_trans Nat.zero_lt_one (hr.trans_le ha.1)
    have hv := hi.trans (Nat.le_mul_of_pos_left i (Nat.gcd_pos_of_pos_left b ha'))
    exact (by decide : ¬ 3 ≤ 2) (remaining_large hQ hv hj1 hd')
  obtain ⟨G,_,hinv⟩ := hInv
  have hr : Set.range F = ({p,q} : Set (MvPolynomial (Fin 2) ℂ)) := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [F]
    · rintro (rfl|hv)
      · exact ⟨0,rfl⟩
      · change v = q at hv
        exact ⟨1,hv.symm⟩
  rw [← hr, Algebra.adjoin_range_eq_range_aeval, MvPolynomial.aeval_eq_bind₁]
  apply top_unique
  rw [← MvPolynomial.adjoin_range_X (R := ℂ) (σ := Fin 2)]
  apply Algebra.adjoin_le
  rintro _ ⟨i,rfl⟩
  exact ⟨G i, congrFun hinv i⟩

theorem OMA.solution : OMA.R_mo_302576_R1.H2 := by
  intro p q Q hj hQ h5 hd _
  exact root_mo_302576_solution p q Q hj hQ h5 hd
