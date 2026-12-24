import OMAStatements.S_mo_405524
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.NumberTheory.FLT.Polynomial
import Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Order.Monoid.Lex
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.SkewMonoidAlgebra.Support
import Mathlib.Data.Finset.Max
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.AlgebraTower
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Ring.Semiconj
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.Algebra.Group.Finsupp
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

-- Counterexample to the unconditional implication in the registered statement.
-- The originating question is by Łukasz Grabowski (MathOverflow 405524).
-- The two biquadratic embeddings lie in the same central division algebra.

section -- EllipticRatFunc

namespace MO405524
open Polynomial

theorem ratSquarePolynomial {F : Type*} [Field F]
    (v : RatFunc F) (c : Polynomial F)
    (h : v ^ 2 = algebraMap (Polynomial F) (RatFunc F) c) :
    ∃ r : Polynomial F, algebraMap (Polynomial F) (RatFunc F) r = v := by
  have hh := RatFunc.num_denom_mul v v
  rw [← pow_two, h, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, mul_one] at hh
  have hdvd : v.denom ∣ v.num * v.num := ⟨c * v.denom, by
    calc
      v.num * v.num = c * (v.denom * v.denom) := hh.symm
      _ = v.denom * (c * v.denom) := by ring ⟩
  have hunit := ((RatFunc.isCoprime_num_denom v).symm.pow_right (n := 2)).isUnit_of_dvd
    (by simpa only [pow_two] using hdvd)
  have hd : v.denom = 1 := (RatFunc.monic_denom v).isUnit_iff.mp hunit
  exact ⟨v.num, by simpa [hd] using RatFunc.num_div_denom v⟩

private theorem squareFactor {F : Type*} [Field F]
    {p q s : Polynomial F} (hp : p ≠ 0) (hq : q ≠ 0)
    (hpq : IsCoprime p q) (h : p * q = s ^ 2) :
    ∃ (c : F) (r : Polynomial F), c ≠ 0 ∧ r ≠ 0 ∧ p = C c * r ^ 2 := by
  have hor : ∀ d : Associates (Polynomial F),
      d ∣ Associates.mk p → d ∣ Associates.mk q → ¬ Prime d := by
    intro d dp dq dprime
    obtain ⟨e, rfl⟩ := Associates.mk_surjective d
    have hc := hpq.isUnit_of_dvd' (Associates.mk_dvd_mk.mp dp) (Associates.mk_dvd_mk.mp dq)
    exact dprime.not_isUnit (Associates.isUnit_mk.mpr hc)
  have heq : Associates.mk p * Associates.mk q = Associates.mk s ^ 2 := by
    simpa only [pow_two, Associates.mk_mul_mk] using
      congrArg Associates.mk h
  obtain ⟨d, hd⟩ := Associates.eq_pow_of_mul_eq_pow
    (Associates.mk_ne_zero.mpr hp) (Associates.mk_ne_zero.mpr hq) hor heq
  obtain ⟨r, rfl⟩ := Associates.mk_surjective d
  have ra : Associates.mk (r ^ 2) = Associates.mk p := by
    simpa only [pow_two, Associates.mk_mul_mk] using hd.symm
  obtain ⟨u, hu⟩ := Associates.mk_eq_mk_iff_associated.mp ra
  have huC : (u : Polynomial F) = C ((u : Polynomial F).coeff 0) :=
    eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit u.isUnit)
  have hcu : (u : Polynomial F).coeff 0 ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at huC
    exact u.ne_zero huC
  have hr : r ≠ 0 := by
    intro hr
    exact hp (by simpa [hr] using hu.symm)
  refine ⟨_, r, hcu, hr, ?_⟩
  calc
    p = r ^ 2 * (u : Polynomial F) := hu.symm
    _ = r ^ 2 * C ((u : Polynomial F).coeff 0) := congrArg (r ^ 2 * ·) huC
    _ = _ := mul_comm _ _

private theorem polynomialDegreesOfElliptic {F : Type*} [Field F] [CharZero F]
    {p q r : Polynomial F} (hp : p ≠ 0) (hq : q ≠ 0)
    (hm : p - q ≠ 0) (hs : p + q ≠ 0)
    (hpq : IsCoprime p q) (h : p * q * ((p - q) * (p + q)) = r ^ 2) :
    p.natDegree = 0 ∧ q.natDegree = 0 := by
  let W := (p - q) * (p + q)
  have hW : W ≠ 0 := mul_ne_zero hm hs
  obtain ⟨a, b, hab⟩ := hpq
  have hpW : IsCoprime p W := by
    refine IsCoprime.mul_right ?_ ?_
    · refine ⟨a + b, -b, ?_⟩
      calc
        (a + b) * p + (-b) * (p - q) = a * p + b * q := by ring
        _ = 1 := hab
    · refine ⟨a - b, b, ?_⟩
      calc
        (a - b) * p + b * (p + q) = a * p + b * q := by ring
        _ = 1 := hab
  have hqW : IsCoprime q W := by
    refine IsCoprime.mul_right ?_ ?_
    · refine ⟨b + a, a, ?_⟩
      calc
        (b + a) * q + a * (p - q) = a * p + b * q := by ring
        _ = 1 := hab
    · refine ⟨b - a, a, ?_⟩
      calc
        (b - a) * q + a * (p + q) = a * p + b * q := by ring
        _ = 1 := hab
  have hpq : IsCoprime p q := ⟨a, b, hab⟩
  obtain ⟨u, P, hu, hP, hp'⟩ := squareFactor hp (mul_ne_zero hq hW)
    (hpq.mul_right hpW) (by rwa [← mul_assoc])
  obtain ⟨v, Q, hv, hQ, hq'⟩ := squareFactor hq (mul_ne_zero hp hW)
    (hpq.symm.mul_right hqW) (by rwa [← mul_assoc, mul_comm q p])
  obtain ⟨w, H, hw, hH, hW'⟩ := squareFactor hW (mul_ne_zero hp hq)
    (hpW.symm.mul_right hqW.symm) (by rwa [mul_comm W])
  have hcop : IsCoprime P Q := hpq.of_isCoprime_of_dvd_left
    ⟨C u * P, by rw [hp']; ring⟩ |>.of_isCoprime_of_dvd_right
    ⟨C v * Q, by rw [hq']; ring⟩
  have hdiff : p ^ 2 - q ^ 2 = W := by dsimp [W]; ring
  rw [hp', hq', hW'] at hdiff
  have hflt : C (u ^ 2) * P ^ 4 + C (-(v ^ 2)) * Q ^ 4 +
      C (-w) * H ^ 2 = 0 := by
    simp only [map_pow, map_neg]
    calc
      _ = (C u * P ^ 2) ^ 2 - (C v * Q ^ 2) ^ 2 - C w * H ^ 2 := by ring
      _ = 0 := by rw [hdiff, sub_self]
  obtain ⟨hPd, hQd, _⟩ := Polynomial.flt_catalan (p := 4) (q := 4) (r := 2)
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hP hQ hH hcop
    (pow_ne_zero _ hu) (neg_ne_zero.mpr (pow_ne_zero _ hv)) (neg_ne_zero.mpr hw) hflt
  constructor
  · rw [hp', natDegree_mul (C_ne_zero.mpr hu) (pow_ne_zero _ hP),
        natDegree_C, natDegree_pow, hPd]
  · rw [hq', natDegree_mul (C_ne_zero.mpr hv) (pow_ne_zero _ hQ),
        natDegree_C, natDegree_pow, hQd]

theorem ellipticRatFuncConst {F : Type*} [Field F] [CharZero F]
    (Z S : RatFunc F) (h : S ^ 2 = Z ^ 3 - Z) :
    ∃ z s : F, algebraMap F (RatFunc F) z = Z ∧ algebraMap F (RatFunc F) s = S := by
  let p := Z.num
  let q := Z.denom
  let P := algebraMap (Polynomial F) (RatFunc F) p
  let Q := algebraMap (Polynomial F) (RatFunc F) q
  have hdiv : P / Q = Z := RatFunc.num_div_denom Z
  have hq : q ≠ 0 := RatFunc.denom_ne_zero Z
  have hQ : Q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have constZ : ∃ z : F, algebraMap F (RatFunc F) z = Z := by
    by_cases hp : p = 0
    · refine ⟨0, ?_⟩
      simpa [P, hp] using hdiv
    by_cases hm : p - q = 0
    · have he := sub_eq_zero.mp hm
      refine ⟨1, ?_⟩
      have hPQ : P = Q := congrArg (algebraMap (Polynomial F) (RatFunc F)) he
      simpa [hPQ, hQ] using hdiv
    by_cases hs : p + q = 0
    · have he := eq_neg_of_add_eq_zero_left hs
      refine ⟨-1, ?_⟩
      have hPQ : P = -Q := by simp [P, Q, he]
      simpa [hPQ, hQ] using hdiv
    have hSq : (S * Q ^ 2) ^ 2 = algebraMap (Polynomial F) (RatFunc F)
        (p * q * ((p - q) * (p + q))) := by
      calc
        (S * Q ^ 2) ^ 2 = S ^ 2 * Q ^ 4 := by ring
        _ = (Z ^ 3 - Z) * Q ^ 4 := by rw [h]
        _ = P * Q * ((P - Q) * (P + Q)) := by
          rw [← hdiv]
          field_simp
          ring
        _ = _ := by simp only [map_mul, map_sub, map_add, P, Q]
    obtain ⟨r, hr⟩ := ratSquarePolynomial _ _ hSq
    have hralg :
        algebraMap (Polynomial F) (RatFunc F) (p * q * ((p - q) * (p + q))) =
        algebraMap (Polynomial F) (RatFunc F) (r ^ 2) := by rw [map_pow, hr, hSq]
    have hpoly := (RatFunc.algebraMap_injective F) hralg
    obtain ⟨hpdeg,hqdeg⟩ := polynomialDegreesOfElliptic hp hq hm hs
      (RatFunc.isCoprime_num_denom Z) hpoly
    obtain ⟨a,ha⟩ := natDegree_eq_zero.mp hpdeg
    obtain ⟨b,hb⟩ := natDegree_eq_zero.mp hqdeg
    refine ⟨a/b, ?_⟩
    calc
      _ = algebraMap F (RatFunc F) a / algebraMap F (RatFunc F) b :=
        _root_.map_div₀ (algebraMap F (RatFunc F)) a b
      _ = P / Q := by
        rw [show P = algebraMap F (RatFunc F) a from
              (congrArg (algebraMap (Polynomial F) (RatFunc F)) ha).symm,
            show Q = algebraMap F (RatFunc F) b from
              (congrArg (algebraMap (Polynomial F) (RatFunc F)) hb).symm]
      _ = Z := hdiv
  obtain ⟨z, hz⟩ := constZ
  have hS : S ^ 2 = algebraMap (Polynomial F) (RatFunc F) (C (z ^ 3 - z)) := by
    exact h.trans (by rw [← hz]; change _ = algebraMap F (RatFunc F) (z ^ 3 - z); rw [map_sub,map_pow])
  obtain ⟨r,hr⟩ := ratSquarePolynomial S _ hS
  have hc : r ^ 2 = C (z ^ 3 - z) :=
    (RatFunc.algebraMap_injective F) (by rw [map_pow,hr,hS])
  have hrd : r.natDegree = 0 := by
    have hh := congrArg natDegree hc
    simp only [natDegree_pow, natDegree_C] at hh
    omega
  obtain ⟨s,hs⟩ := natDegree_eq_zero.mp hrd
  exact ⟨z,s,hz, (congrArg (algebraMap (Polynomial F) (RatFunc F)) hs).trans hr⟩


end MO405524

end

section -- QuadraticCoefficients

namespace MO405524

open QuadraticAlgebra

theorem nestedRootNotSquare {F : Type*} [Field F] [CharZero F] {f g : F}
    (hg : ∀ h : F, h ^ 2 ≠ g) (hfg : ∀ h : F, h ^ 2 ≠ f * g)
    (w : QuadraticAlgebra F f 0) :
    w ^ 2 ≠ algebraMap F (QuadraticAlgebra F f 0) g := by
  intro he
  have hr : w.re ^ 2 + f * w.im ^ 2 = g := by
    have h := congrArg QuadraticAlgebra.re he
    change (w ^ 2).re = g at h
    simp only [pow_two, re_mul, mul_assoc] at h ⊢
    exact h
  have hi : 2 * (w.re * w.im) = 0 := by
    have h := congrArg QuadraticAlgebra.im he
    change (w ^ 2).im = 0 at h
    simp only [pow_two, im_mul, zero_mul, add_zero] at h
    calc
      2 * (w.re * w.im) = w.re * w.im + w.im * w.re := by ring
      _ = 0 := h
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (by norm_num)) with hre | him
  · apply hfg (f * w.im)
    rw [hre, zero_pow (by decide : 2 ≠ 0), zero_add] at hr
    rw [← hr]
    ring
  · apply hg w.re
    simpa [him] using hr

def quadraticSign {R : Type*} [CommRing R] (f : R) :
    QuadraticAlgebra R f 0 ≃+* QuadraticAlgebra R f 0 where
  toFun w := ⟨w.re, -w.im⟩
  invFun w := ⟨w.re, -w.im⟩
  left_inv w := by ext <;> simp
  right_inv w := by ext <;> simp
  map_add' a b := by ext <;> simp [add_comm]
  map_mul' a b := by ext <;> simp [re_mul, im_mul, add_comm]

def quadraticCoeffEquiv {R : Type*} [CommRing R] (φ : R ≃+* R)
    (f : R) (hf : φ f = f) : QuadraticAlgebra R f 0 ≃+* QuadraticAlgebra R f 0 where
  toFun w := ⟨φ w.re, φ w.im⟩
  invFun w := ⟨φ.symm w.re, φ.symm w.im⟩
  left_inv w := by ext <;> simp
  right_inv w := by ext <;> simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp [re_mul, im_mul, hf]

theorem quadraticCoeffSignCommute {R : Type*} [CommRing R] (φ : R ≃+* R)
    (f : R) (hf : φ f = f) :
    Commute (quadraticCoeffEquiv φ f hf) (quadraticSign f) := by
  apply RingEquiv.ext
  intro w
  change quadraticCoeffEquiv φ f hf (quadraticSign f w) =
    quadraticSign f (quadraticCoeffEquiv φ f hf w)
  ext <;> simp [quadraticSign, quadraticCoeffEquiv]

abbrev LexExponents := Multiplicative (Lex (ℕ × ℕ))

def twoAutomorphismAction {R : Type*} [Ring R] (σ τ : R ≃+* R) (h : Commute σ τ) :
    LexExponents →* (R ≃+* R) where
  toFun w := σ ^ (ofLex w.toAdd).1 * τ ^ (ofLex w.toAdd).2
  map_one' := by change σ ^ (0:ℕ) * τ ^ (0:ℕ) = 1; simp
  map_mul' a b := by
    let ai := (ofLex a.toAdd).1
    let aj := (ofLex a.toAdd).2
    let bi := (ofLex b.toAdd).1
    let bj := (ofLex b.toAdd).2
    change σ ^ (ai + bi) * τ ^ (aj + bj) =
      σ ^ ai * τ ^ aj * (σ ^ bi * τ ^ bj)
    have hc : σ ^ bi * τ ^ aj = τ ^ aj * σ ^ bi := (h.pow_pow bi aj).eq
    simp only [pow_add, mul_assoc]
    rw [← mul_assoc (σ ^ bi) (τ ^ aj), hc, mul_assoc]

theorem lexExponentsLeftStrictMono (a : LexExponents) :
    StrictMono (a * ·) := by
  intro x y h
  change x.toAdd < y.toAdd at h
  rw [Prod.Lex.lt_iff] at h
  change a.toAdd + x.toAdd < a.toAdd + y.toAdd
  rw [Prod.Lex.lt_iff]
  rcases h with h | ⟨h1,h2⟩
  · left
    change (ofLex a.toAdd).1 + (ofLex x.toAdd).1 <
      (ofLex a.toAdd).1 + (ofLex y.toAdd).1
    omega
  · right
    constructor
    · change (ofLex a.toAdd).1 + (ofLex x.toAdd).1 =
        (ofLex a.toAdd).1 + (ofLex y.toAdd).1
      omega
    · change (ofLex a.toAdd).2 + (ofLex x.toAdd).2 <
        (ofLex a.toAdd).2 + (ofLex y.toAdd).2
      omega

theorem lexExponentsRightStrictMono (a : LexExponents) :
    StrictMono (· * a) := by
  intro x y h
  change x * a < y * a
  rw [mul_comm x a, mul_comm y a]
  exact lexExponentsLeftStrictMono a h


end MO405524

end

section -- EllipticConstants

namespace MO405524

open Polynomial QuadraticAlgebra
open scoped QuadraticAlgebra

private theorem polynomialOddDegreeNotSquare {F : Type*} [Field F]
    (p : Polynomial F) (hp : ¬ Even p.natDegree) (w : RatFunc F) :
    w ^ 2 ≠ algebraMap (Polynomial F) (RatFunc F) p := by
  intro he
  obtain ⟨r,hr⟩ := ratSquarePolynomial w p he
  have hh : r ^ 2 = p := (RatFunc.algebraMap_injective F) (by rw [map_pow,hr,he])
  apply hp
  refine ⟨r.natDegree, ?_⟩
  rw [← hh, natDegree_pow]
  omega

theorem ratXNotSquare {F : Type*} [Field F] (w : RatFunc F) :
    w ^ 2 ≠ RatFunc.X := by
  rw [← RatFunc.algebraMap_X]
  exact polynomialOddDegreeNotSquare Polynomial.X (by simp) w

theorem ratCubicNotSquare {F : Type*} [Field F] (w : RatFunc F) :
    w ^ 2 ≠ (RatFunc.X ^ 3 - RatFunc.X) := by
  let p : Polynomial F := Polynomial.X ^ 3 - Polynomial.X
  have hd : p.natDegree = 3 := by
    dsimp [p]
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  have ha : algebraMap (Polynomial F) (RatFunc F) p = RatFunc.X ^ 3 - RatFunc.X := by
    simp [p]
  rw [← ha]
  exact polynomialOddDegreeNotSquare p (by rw [hd]; rintro ⟨n,hn⟩; omega) w

theorem ratQuadraticNotSquare {F : Type*} [Field F] [CharZero F] (w : RatFunc F) :
    w ^ 2 ≠ (RatFunc.X ^ 2 - 1) := by
  intro he
  let p : Polynomial F := Polynomial.X ^ 2 - 1
  have hp : algebraMap (Polynomial F) (RatFunc F) p = RatFunc.X ^ 2 - 1 := by simp [p]
  obtain ⟨r,hr⟩ := ratSquarePolynomial w p (he.trans hp.symm)
  have hh : r ^ 2 = p := (RatFunc.algebraMap_injective F) (by rw [map_pow,hr,he,hp])
  have hrzero : r.eval 1 = 0 := by
    have hval := congrArg (fun a : Polynomial F => a.eval 1) hh
    simp [p] at hval
    exact hval
  have hd := congrArg (fun a : Polynomial F => a.derivative.eval 1) hh
  simp [p, derivative_pow, hrzero] at hd

noncomputable abbrev ConstantBase := RatFunc ℂ
noncomputable def z₀ : ConstantBase := RatFunc.X
noncomputable def g₀ : ConstantBase := z₀ ^ 2 - 1
noncomputable def f₀ : ConstantBase := z₀ ^ 3 - z₀

theorem f₀_eq : f₀ = z₀ * g₀ := by unfold f₀ g₀; ring

theorem g₀_ne_zero : g₀ ≠ 0 := by
  intro h
  apply ratQuadraticNotSquare (0 : ConstantBase)
  change (0 : ConstantBase) ^ 2 = g₀
  simp [h]

theorem f₀g₀NotSquare (w : ConstantBase) : w ^ 2 ≠ f₀ * g₀ := by
  intro he
  apply ratXNotSquare (w / g₀)
  change (w / g₀) ^ 2 = z₀
  rw [div_pow, he, f₀_eq]
  field_simp [g₀_ne_zero]

noncomputable abbrev FirstConstantQuadratic := QuadraticAlgebra ConstantBase f₀ 0

noncomputable instance : Field FirstConstantQuadratic := by
  let _ : Fact (∀ w : ConstantBase, w ^ 2 ≠ f₀ + 0 * w) :=
    ⟨fun w => by simpa [f₀,z₀] using ratCubicNotSquare w⟩
  infer_instance

noncomputable abbrev SecondConstantQuadratic :=
  QuadraticAlgebra FirstConstantQuadratic (algebraMap ConstantBase FirstConstantQuadratic g₀) 0

noncomputable instance : Field SecondConstantQuadratic := by
  let _ : Fact (∀ w : FirstConstantQuadratic,
      w ^ 2 ≠ algebraMap ConstantBase FirstConstantQuadratic g₀ + 0 * w) :=
    ⟨fun w => by
      rw [zero_mul, add_zero]
      exact nestedRootNotSquare (fun a => ratQuadraticNotSquare a) f₀g₀NotSquare w⟩
  infer_instance

noncomputable def firstRoot : SecondConstantQuadratic :=
  algebraMap FirstConstantQuadratic SecondConstantQuadratic (ω : FirstConstantQuadratic)

noncomputable def secondRoot : SecondConstantQuadratic := ω

theorem firstRootSquare :
    firstRoot ^ 2 = algebraMap FirstConstantQuadratic SecondConstantQuadratic
      (algebraMap ConstantBase FirstConstantQuadratic f₀) := by
  rw [firstRoot, ← map_pow, pow_two, omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]

theorem secondRootSquare :
    secondRoot ^ 2 = algebraMap FirstConstantQuadratic SecondConstantQuadratic
      (algebraMap ConstantBase FirstConstantQuadratic g₀) := by
  rw [secondRoot, pow_two, omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]


end MO405524

end

section -- SkewLeading

namespace MO405524

open SkewMonoidAlgebra

theorem skewLeadingCoeff
    {F G : Type*} [Semiring F] [Monoid G] [LinearOrder G] [MulSemiringAction G F]
    (leftMono : ∀ a : G, StrictMono (a * ·))
    (rightMono : ∀ a : G, StrictMono (· * a))
    (f g : SkewMonoidAlgebra F G) {a b : G}
    (ha : a ∈ f.support) (hb : b ∈ g.support)
    (haMax : ∀ x ∈ f.support, x ≤ a) (hbMax : ∀ x ∈ g.support, x ≤ b) :
    (f * g).coeff (a * b) = f.coeff a * a • g.coeff b := by
  classical
  have onlyPair {x y : G} (hx : x ∈ f.support) (hy : y ∈ g.support)
      (hxy : x * y = a * b) : x = a ∧ y = b := by
    have hxa := haMax x hx
    have hyb := hbMax y hy
    constructor
    · by_contra h
      have hlt : x * y < a * y := rightMono y (lt_of_le_of_ne hxa h)
      have hle : a * y ≤ a * b := (leftMono a).monotone hyb
      exact (ne_of_lt (hlt.trans_le hle)) hxy
    · by_contra h
      have hlt : a * y < a * b := leftMono a (lt_of_le_of_ne hyb h)
      have hle : x * y ≤ a * y := (rightMono y).monotone hxa
      exact (ne_of_lt (hle.trans_lt hlt)) hxy
  rw [SkewMonoidAlgebra.coeff_mul]
  simp only [SkewMonoidAlgebra.sum_def']
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro y hy hne
      exact if_neg fun h => hne (onlyPair ha hy h).2
    · exact fun h => (h hb).elim
  · intro x hx hne
    apply Finset.sum_eq_zero
    intro y hy
    exact if_neg fun h => hne (onlyPair hx hy h).1
  · exact fun h => (h ha).elim

theorem skewMulNeZero
    {F G : Type*} [Semiring F] [NoZeroDivisors F]
    [Monoid G] [LinearOrder G] [MulSemiringAction G F]
    (leftMono : ∀ a : G, StrictMono (a * ·))
    (rightMono : ∀ a : G, StrictMono (· * a))
    (faithfulAtZero : ∀ a : G, ∀ c : F, a • c = 0 → c = 0)
    (f g : SkewMonoidAlgebra F G) (hf : f ≠ 0) (hg : g ≠ 0) :
    f * g ≠ 0 := by
  classical
  have hfs : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr (fun h => hf (coeff_eq_zero.mp h))
  have hgs : g.support.Nonempty := Finsupp.support_nonempty_iff.mpr (fun h => hg (coeff_eq_zero.mp h))
  let a := f.support.max' hfs
  let b := g.support.max' hgs
  have ha : a ∈ f.support := Finset.max'_mem _ _
  have hb : b ∈ g.support := Finset.max'_mem _ _
  have htop := skewLeadingCoeff leftMono rightMono f g ha hb
    (fun x hx => Finset.le_max' _ x hx) (fun y hy => Finset.le_max' _ y hy)
  intro he
  rw [he, coeff_zero, Finsupp.zero_apply] at htop
  have hfa : f.coeff a ≠ 0 := Finsupp.mem_support_iff.mp ha
  have hgb : g.coeff b ≠ 0 := Finsupp.mem_support_iff.mp hb
  exact (mul_ne_zero hfa (fun h => hgb (faithfulAtZero a (g.coeff b) h))) htop.symm


end MO405524

end

section -- FractionBaseChange

namespace MO405524
open scoped TensorProduct

theorem mul_ne_zero_fractionBaseChange
    {R A K : Type*} [CommRing R] [IsDomain R]
    [Ring A] [IsDomain A] [Algebra R A]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (hinj : Function.Injective (algebraMap R A))
    {x y : K ⊗[R] A} (hx : x ≠ 0) (hy : y ≠ 0) :
    x * y ≠ 0 := by
  let S := nonZeroDivisors R
  let f : A →ₗ[R] K ⊗[R] A := TensorProduct.mk R K A 1
  let _ : IsLocalizedModule S f := IsLocalization.tensorProduct_isLocalizedModule S K
  have hf : Function.Injective f := by
    apply (IsLocalizedModule.injective_iff_isRegular S f).mpr
    intro c a b h
    change (c : R) • a = (c : R) • b at h
    simp only [Algebra.smul_def] at h
    exact (mul_right_inj' (show algebraMap R A (c : R) ≠ 0 by
      exact (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero c.property))).mp h
  have denominator (z : K ⊗[R] A) (hz : z ≠ 0) :
      ∃ (a : A) (c : S), a ≠ 0 ∧ (c : R) • z = f a := by
    obtain ⟨⟨a, c⟩, h⟩ := IsLocalizedModule.surj S f z
    change (c : R) • z = f a at h
    refine ⟨a, c, ?_, h⟩
    intro ha
    rw [ha, map_zero, ← algebraMap_smul K] at h
    exact (smul_ne_zero (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors c.property) hz) h
  obtain ⟨a, c, ha, hxc⟩ := denominator x hx
  obtain ⟨b, d, hb, hyd⟩ := denominator y hy
  intro hxy
  have hf_mul : f (a * b) = f a * f b := by
    change (1 : K) ⊗ₜ[R] (a * b) = (1 ⊗ₜ[R] a) * (1 ⊗ₜ[R] b)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have hab : f (a * b) = f 0 := by
    rw [hf_mul, ← hxc, ← hyd, smul_mul_smul_comm, hxy, smul_zero, map_zero]
  exact (mul_ne_zero ha hb) (hf hab)


end MO405524

end

section -- CentralEven

namespace MO405524

open SkewMonoidAlgebra

variable {F E G : Type*} [CommSemiring F] [CommSemiring E] [CommMonoid G]
  [MulSemiringAction G E]

noncomputable def centralMonomials (i : F →+* E) (d : G →* G)
    (ht : ∀ a : G, ∀ x : E, d a • x = x) :
    MonoidAlgebra F G →+* SkewMonoidAlgebra E G :=
  MonoidAlgebra.liftNCRingHom (singleOneRingHom.comp i) ((of E G).comp d) fun a b => by
    change single 1 (i a) * single (d b) 1 = single (d b) 1 * single 1 (i a)
    simp [single_mul_single, ht]

theorem centralMonomials_single (i : F →+* E) (d : G →* G)
    (ht : ∀ a : G, ∀ x : E, d a • x = x) (a : G) (c : F) :
    centralMonomials i d ht (MonoidAlgebra.single a c) = single (d a) (i c) := by
  classical
  unfold centralMonomials
  rw [MonoidAlgebra.liftNCRingHom_single]
  change single 1 (i c) * single (d a) 1 = _
  simp [single_mul_single]

theorem centralMonomials_coeff (i : F →+* E) (d : G →* G)
    (ht : ∀ a : G, ∀ x : E, d a • x = x) (hinj : Function.Injective d)
    (p : MonoidAlgebra F G) (a : G) :
    (centralMonomials i d ht p).coeff (d a) = i (p.coeff a) := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, hp, hq, map_add]
  | single b c =>
    rw [centralMonomials_single]
    by_cases hab : b = a
    · subst b
      simp
    · have hne : d b ≠ d a := fun he => hab (hinj he)
      simp [hab, hne]

theorem centralMonomials_injective (i : F →+* E) (d : G →* G)
    (ht : ∀ a : G, ∀ x : E, d a • x = x) (hd : Function.Injective d)
    (hi : Function.Injective i) :
    Function.Injective (centralMonomials i d ht) := by
  intro p q h
  apply MonoidAlgebra.coeff_injective
  ext a
  apply hi
  rw [← centralMonomials_coeff i d ht hd, ← centralMonomials_coeff i d ht hd, h]

theorem centralMonomials_commute (i : F →+* E) (d : G →* G)
    (ht : ∀ a : G, ∀ x : E, d a • x = x)
    (hf : ∀ a : G, ∀ c : F, a • i c = i c)
    (p : MonoidAlgebra F G) (q : SkewMonoidAlgebra E G) :
    Commute (centralMonomials i d ht p) q := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p r hp hr => rw [map_add]; exact hp.add_left hr
  | single a c =>
    rw [centralMonomials_single]
    induction q using SkewMonoidAlgebra.induction_on with
    | zero => simp
    | single g e =>
      change single (d a) (i c) * single g e = single g e * single (d a) (i c)
      simp [single_mul_single, ht, hf, mul_comm]
    | add p r hp hr => exact hp.add_right hr


end MO405524

end

section -- ConcreteSkew

namespace MO405524

open SkewMonoidAlgebra
open scoped TensorProduct

noncomputable def baseToConstants : ConstantBase →+* SecondConstantQuadratic :=
  (algebraMap FirstConstantQuadratic SecondConstantQuadratic).comp
    (algebraMap ConstantBase FirstConstantQuadratic)

noncomputable def σ₀ : SecondConstantQuadratic ≃+* SecondConstantQuadratic :=
  quadraticCoeffEquiv (quadraticSign f₀) (algebraMap ConstantBase FirstConstantQuadratic g₀)
    (by ext <;> simp [quadraticSign])

noncomputable def τ₀ : SecondConstantQuadratic ≃+* SecondConstantQuadratic :=
  quadraticSign (algebraMap ConstantBase FirstConstantQuadratic g₀)

theorem coeffFlipsCommute : Commute σ₀ τ₀ :=
  quadraticCoeffSignCommute _ _ _

private theorem coeffSigma_sq : σ₀ ^ 2 = 1 := by
  apply RingEquiv.ext
  intro x
  change σ₀ (σ₀ x) = x
  ext <;> simp [σ₀, quadraticCoeffEquiv, quadraticSign]

private theorem coeffTau_sq : τ₀ ^ 2 = 1 := by
  apply RingEquiv.ext
  intro x
  change τ₀ (τ₀ x) = x
  ext <;> simp [τ₀, quadraticSign]

private theorem coeffSigma_fixes (c : ConstantBase) :
    σ₀ (baseToConstants c) = baseToConstants c := by
  ext <;> simp [σ₀, quadraticCoeffEquiv, quadraticSign, baseToConstants]

private theorem coeffTau_fixes (c : ConstantBase) :
    τ₀ (baseToConstants c) = baseToConstants c := by
  ext <;> simp [τ₀, quadraticSign, baseToConstants]

noncomputable def coeffAction : LexExponents →* (SecondConstantQuadratic ≃+* SecondConstantQuadratic) :=
  twoAutomorphismAction σ₀ τ₀ coeffFlipsCommute

noncomputable instance : MulSemiringAction LexExponents SecondConstantQuadratic :=
  MulSemiringAction.compHom SecondConstantQuadratic coeffAction

noncomputable abbrev IntegralCrossed := SkewMonoidAlgebra SecondConstantQuadratic LexExponents

instance : NoZeroDivisors IntegralCrossed where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    by_contra! hab
    apply skewMulNeZero lexExponentsLeftStrictMono lexExponentsRightStrictMono
      (fun g c hzero => by
        change coeffAction g c = 0 at hzero
        exact (coeffAction g).injective (hzero.trans (map_zero _).symm))
      a b hab.1 hab.2
    exact h

instance : IsDomain IntegralCrossed := NoZeroDivisors.to_isDomain _

def doubleExponents : LexExponents →* LexExponents where
  toFun g := g * g
  map_one' := mul_one _
  map_mul' a b := by ac_rfl

theorem doubleExponents_injective : Function.Injective doubleExponents := by
  intro a b h
  have h1 : (ofLex a.toAdd).1 + (ofLex a.toAdd).1 =
      (ofLex b.toAdd).1 + (ofLex b.toAdd).1 :=
    congrArg (fun w : LexExponents => (ofLex w.toAdd).1) h
  have h2 : (ofLex a.toAdd).2 + (ofLex a.toAdd).2 =
      (ofLex b.toAdd).2 + (ofLex b.toAdd).2 :=
    congrArg (fun w : LexExponents => (ofLex w.toAdd).2) h
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext (by omega) (by omega)

private theorem flipSigma_pow_even (n : ℕ) : σ₀ ^ (n+n) = 1 := by
  rw [← two_mul, pow_mul, coeffSigma_sq, one_pow]

private theorem flipTau_pow_even (n : ℕ) : τ₀ ^ (n+n) = 1 := by
  rw [← two_mul, pow_mul, coeffTau_sq, one_pow]

theorem evenActsTrivially (a : LexExponents) (v : SecondConstantQuadratic) :
    doubleExponents a • v = v := by
  let ai := (ofLex a.toAdd).1
  let aj := (ofLex a.toAdd).2
  change (σ₀ ^ (ai+ai) * τ₀ ^ (aj+aj)) v = v
  rw [flipSigma_pow_even, flipTau_pow_even, one_mul]
  rfl

theorem actionFixesBase (a : LexExponents) (c : ConstantBase) :
    a • baseToConstants c = baseToConstants c := by
  have hσ (n : ℕ) : (σ₀ ^ n) (baseToConstants c) = baseToConstants c := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ]
      change (σ₀ ^ n) (σ₀ (baseToConstants c)) = baseToConstants c
      rw [coeffSigma_fixes, ih]
  have hτ (n : ℕ) : (τ₀ ^ n) (baseToConstants c) = baseToConstants c := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ]
      change (τ₀ ^ n) (τ₀ (baseToConstants c)) = baseToConstants c
      rw [coeffTau_fixes, ih]
  change (σ₀ ^ (ofLex a.toAdd).1) ((τ₀ ^ (ofLex a.toAdd).2) (baseToConstants c)) = _
  rw [hτ,hσ]

noncomputable abbrev IntegralCenter := MonoidAlgebra ConstantBase LexExponents

noncomputable def centralInclusion : IntegralCenter →+* IntegralCrossed :=
  centralMonomials baseToConstants doubleExponents evenActsTrivially

theorem centralInclusion_injective : Function.Injective centralInclusion :=
  centralMonomials_injective _ _ _ doubleExponents_injective baseToConstants.injective

instance : IsDomain IntegralCenter := centralInclusion_injective.isDomain centralInclusion

noncomputable instance : Algebra IntegralCenter IntegralCrossed :=
  centralInclusion.toAlgebra' (centralMonomials_commute _ _ _ actionFixesBase)

noncomputable abbrev CandidateCenterField := FractionRing IntegralCenter
noncomputable abbrev CrossedFractionAlgebra := CandidateCenterField ⊗[IntegralCenter] IntegralCrossed

theorem crossedFractionMulNeZero {a b : CrossedFractionAlgebra} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 := mul_ne_zero_fractionBaseChange centralInclusion_injective ha hb


end MO405524

end

section -- CrossedBasis

namespace MO405524

open SkewMonoidAlgebra
open scoped TensorProduct BigOperators

theorem coefficientAlgebraMap (c : ConstantBase) :
    algebraMap ConstantBase SecondConstantQuadratic c = baseToConstants c := rfl

abbrev CoeffIndices := Fin 2 × Fin 2
abbrev ParityIndices := Fin 2 × Fin 2
abbrev CrossedIndices := ParityIndices × CoeffIndices

noncomputable def coeffBasis :
    Module.Basis CoeffIndices ConstantBase SecondConstantQuadratic :=
  Module.Basis.smulTower (QuadraticAlgebra.basis f₀ 0)
    (QuadraticAlgebra.basis (algebraMap ConstantBase FirstConstantQuadratic g₀) 0)

def lexPair (i j : ℕ) : LexExponents := Multiplicative.ofAdd (toLex (i,j))
def parityPair (v : ParityIndices) : LexExponents := lexPair v.1 v.2
def position (a : LexExponents) (v : ParityIndices) : LexExponents :=
  doubleExponents a * parityPair v

theorem position_unique {a b : LexExponents} {v w : ParityIndices}
    (h : position a v = position b w) : a = b ∧ v = w := by
  have h1 : (ofLex a.toAdd).1 + (ofLex a.toAdd).1 + v.1.val =
      (ofLex b.toAdd).1 + (ofLex b.toAdd).1 + w.1.val :=
    congrArg (fun x : LexExponents => (ofLex x.toAdd).1) h
  have h2 : (ofLex a.toAdd).2 + (ofLex a.toAdd).2 + v.2.val =
      (ofLex b.toAdd).2 + (ofLex b.toAdd).2 + w.2.val :=
    congrArg (fun x : LexExponents => (ofLex x.toAdd).2) h
  have hi := v.1.isLt
  have hj := v.2.isLt
  have hk := w.1.isLt
  have hl := w.2.isLt
  constructor
  · apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext (by omega) (by omega)
  · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem position_surj (a : LexExponents) :
    ∃ (q : LexExponents) (r : ParityIndices), position q r = a := by
  let u := (ofLex a.toAdd).1
  let v := (ofLex a.toAdd).2
  refine ⟨lexPair (u/2) (v/2), (⟨u%2, Nat.mod_lt _ (by decide)⟩, ⟨v%2, Nat.mod_lt _ (by decide)⟩), ?_⟩
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  apply Prod.ext
  · change u/2 + u/2 + u%2 = u
    omega
  · change v/2 + v/2 + v%2 = v
    omega

theorem scalar_single (a : LexExponents) (r : ParityIndices) (c : ConstantBase)
    (e : SecondConstantQuadratic) :
    MonoidAlgebra.single a c • (single (parityPair r) e : IntegralCrossed) =
      single (position a r) (baseToConstants c * e) := by
  rw [Algebra.smul_def]
  change centralInclusion (MonoidAlgebra.single a c) * _ = _
  rw [centralInclusion, centralMonomials_single, single_mul_single, evenActsTrivially]
  rfl

noncomputable def crossedVec (v : CrossedIndices) : IntegralCrossed :=
  single (parityPair v.1) (coeffBasis v.2)

theorem crossedSpan : Submodule.span IntegralCenter (Set.range crossedVec) = ⊤ := by
  classical
  apply le_antisymm le_top
  intro a ha
  clear ha
  let T := Submodule.span IntegralCenter (Set.range crossedVec)
  change a ∈ T
  induction a using SkewMonoidAlgebra.induction_on with
  | zero => exact T.zero_mem
  | add x y hx hy => exact T.add_mem hx hy
  | single a e =>
    obtain ⟨q,r,hqr⟩ := position_surj a
    have hsum : single a e =
        ∑ k : CoeffIndices, MonoidAlgebra.single q (coeffBasis.repr e k) • crossedVec (r,k) := by
      simp only [crossedVec, scalar_single, hqr]
      have hh := _root_.map_sum (singleAddHom a : SecondConstantQuadratic →+ IntegralCrossed)
        (fun k : CoeffIndices => coeffBasis.repr e k • coeffBasis k) Finset.univ
      change single a (∑ k : CoeffIndices, coeffBasis.repr e k • coeffBasis k) = _ at hh
      rw [coeffBasis.sum_repr e] at hh
      simpa only [singleAddHom_apply, Algebra.smul_def, coefficientAlgebraMap] using hh
    rw [hsum]
    exact T.sum_mem (fun k _ => T.smul_mem _ (Submodule.subset_span ⟨(r,k), rfl⟩))

theorem centeredSingleCoeff (p : IntegralCenter) (q : LexExponents)
    (r r' : ParityIndices) (e : SecondConstantQuadratic) :
    (p • (single (parityPair r') e : IntegralCrossed)).coeff (position q r) =
      if r' = r then baseToConstants (p.coeff q) * e else 0 := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero =>
    change ((0 : IntegralCenter) • (single (parityPair r') e : IntegralCrossed)).coeff
      (position q r) = _
    change ((centralInclusion 0) * single (parityPair r') e).coeff (position q r) = _
    simp
  | add p k hp hk =>
    have had : ((p + k : IntegralCenter) • (single (parityPair r') e : IntegralCrossed)) =
        p • single (parityPair r') e + k • single (parityPair r') e := by
      change centralInclusion (p + k) * single (parityPair r') e =
        centralInclusion p * single (parityPair r') e + centralInclusion k * single (parityPair r') e
      rw [map_add, add_mul]
    rw [had, coeff_add, Finsupp.add_apply, hp, hk, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, map_add, add_mul]
    split <;> simp
  | single a c =>
    rw [scalar_single]
    by_cases hr : r' = r
    · subst r'
      by_cases hq : a = q
      · subst q
        simp
      · have hh : position a r ≠ position q r := fun h => hq (position_unique h).1
        simp [hq,hh]
    · have hh : position a r' ≠ position q r := fun h => hr (position_unique h).2
      simp [hr,hh]

theorem crossedIndependent : LinearIndependent IntegralCenter crossedVec := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro l hsum i
  obtain ⟨r,k⟩ := i
  apply MonoidAlgebra.coeff_injective
  ext q
  let ev : IntegralCrossed →+ SecondConstantQuadratic :=
    (Finsupp.applyAddHom (position q r)).comp coeffAddEquiv.toAddMonoidHom
  have h := congrArg ev hsum
  rw [_root_.map_sum, Fintype.sum_prod_type, map_zero] at h
  simp only [ev, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, coeffAddEquiv_apply,
    Finsupp.applyAddHom_apply, crossedVec, centeredSingleCoeff] at h
  have hq : (∑ a : CoeffIndices, (l (r,a)).coeff q • coeffBasis a) = 0 := by
    simp only [Algebra.smul_def]
    change (∑ a : CoeffIndices, baseToConstants ((l (r,a)).coeff q) * coeffBasis a) = 0
    rw [← h]
    symm
    calc
      (∑ x : ParityIndices, ∑ y : CoeffIndices,
          if x = r then baseToConstants ((l (x,y)).coeff q) * coeffBasis y else 0) =
        ∑ y : CoeffIndices, if r = r then
            baseToConstants ((l (r,y)).coeff q) * coeffBasis y else 0 := by
        refine Finset.sum_eq_single r ?_ ?_
        · intro r' _ hn
          simp [hn]
        · intro hn
          exact (hn (Finset.mem_univ r)).elim
      _ = _ := by simp
  rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  exact (Fintype.linearIndependent_iff.mp coeffBasis.linearIndependent
    (fun a : CoeffIndices => (l (r,a)).coeff q) hq k)

noncomputable def integralCrossedBasis : Module.Basis CrossedIndices IntegralCenter IntegralCrossed :=
  Module.Basis.mk crossedIndependent (by rw [crossedSpan])

noncomputable def crossedBasis :
    Module.Basis CrossedIndices CandidateCenterField CrossedFractionAlgebra :=
  integralCrossedBasis.baseChange CandidateCenterField

theorem crossedFinrank : Module.finrank CandidateCenterField CrossedFractionAlgebra = 16 := by
  rw [Module.finrank_eq_card_basis crossedBasis]
  decide

noncomputable instance : FiniteDimensional CandidateCenterField CrossedFractionAlgebra :=
  Module.Finite.of_basis crossedBasis

instance : Nontrivial CrossedFractionAlgebra := crossedBasis.repr.symm.injective.nontrivial

instance : NoZeroDivisors CrossedFractionAlgebra where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    by_contra! hab
    exact crossedFractionMulNeZero hab.1 hab.2 h

instance : IsDomain CrossedFractionAlgebra := NoZeroDivisors.to_isDomain CrossedFractionAlgebra

noncomputable abbrev crossedDivisionRing : DivisionRing CrossedFractionAlgebra :=
  divisionRingOfFiniteDimensional CandidateCenterField CrossedFractionAlgebra


end MO405524

end

section -- CenterCoefficients

namespace MO405524

open SkewMonoidAlgebra QuadraticAlgebra
open scoped QuadraticAlgebra

private theorem characteristicZeroNegFixed {F : Type*} [Field F] [CharZero F] {a : F}
    (ha : -a = a) : a = 0 := by
  have ht : (2 : F) * a = 0 := by linear_combination -ha
  exact (mul_eq_zero.mp ht).resolve_left (by norm_num)

theorem coeffFixedByBoth (c : SecondConstantQuadratic)
    (hσ : σ₀ c = c) (hτ : τ₀ c = c) :
    baseToConstants c.re.re = c := by
  have him : c.im = 0 := by
    apply characteristicZeroNegFixed
    exact congrArg QuadraticAlgebra.im hτ
  have hre : c.re.im = 0 := by
    apply characteristicZeroNegFixed
    exact congrArg (fun e : SecondConstantQuadratic => e.re.im) hσ
  apply QuadraticAlgebra.ext
  · apply QuadraticAlgebra.ext <;> simp [baseToConstants,hre]
  · simp [baseToConstants,him]

def stepX : LexExponents := lexPair 1 0
def stepY : LexExponents := lexPair 0 1

theorem stepX_smul (c : SecondConstantQuadratic) : stepX • c = σ₀ c := by
  change (σ₀ ^ (1:ℕ) * τ₀ ^ (0:ℕ)) c = σ₀ c
  rw [pow_one,pow_zero,mul_one]

theorem stepY_smul (c : SecondConstantQuadratic) : stepY • c = τ₀ c := by
  change (σ₀ ^ (0:ℕ) * τ₀ ^ (1:ℕ)) c = τ₀ c
  rw [pow_one,pow_zero,one_mul]

theorem coefficientsFixedUnderShift (p : IntegralCrossed) (q j : LexExponents)
    (h : Commute p (single j 1)) : j • p.coeff q = p.coeff q := by
  have he := congrArg (fun r : IntegralCrossed => r.coeff (j*q)) h.eq
  have hj : (p * single j 1).coeff (j*q) = p.coeff q * q • (1 : SecondConstantQuadratic) := by
    apply coeff_mul_single_aux
    intro a
    constructor
    · intro h
      exact mul_right_cancel (h.trans (mul_comm j q))
    · rintro rfl
      exact mul_comm _ _
  have hq : (single j 1 * p).coeff (j*q) = (1 : SecondConstantQuadratic) * j • p.coeff q :=
    coeff_single_mul_aux p (fun a => by simp)
  rw [hj,hq, smul_one,mul_one,one_mul] at he
  exact he.symm

theorem centerCoefficientsInBase (p : IntegralCrossed) (q : LexExponents)
    (h : ∀ u : IntegralCrossed, Commute p u) :
    baseToConstants (p.coeff q).re.re = p.coeff q := by
  apply coeffFixedByBoth
  · rw [← stepX_smul]
    exact coefficientsFixedUnderShift p q stepX (h (single stepX 1))
  · rw [← stepY_smul]
    exact coefficientsFixedUnderShift p q stepY (h (single stepY 1))


end MO405524

end

section -- CrossedCenter

namespace MO405524
open SkewMonoidAlgebra QuadraticAlgebra
open scoped TensorProduct

private theorem firstRoot_ne_zero : firstRoot ≠ 0 := by
  intro h
  have h1 : (1 : ConstantBase) = 0 := congrArg (fun c : SecondConstantQuadratic => c.re.im) h
  exact one_ne_zero h1

private theorem secondRoot_ne_zero : secondRoot ≠ 0 := by
  intro h
  have h1 : (1 : ConstantBase) = 0 := congrArg (fun c : SecondConstantQuadratic => c.im.re) h
  exact one_ne_zero h1

@[simp] theorem coeffSigmaFirst : σ₀ firstRoot = -firstRoot := by
  ext <;> simp [σ₀, firstRoot, quadraticCoeffEquiv, quadraticSign]

@[simp] theorem coeffTauFirst : τ₀ firstRoot = firstRoot := by
  ext <;> simp [τ₀, firstRoot, quadraticSign]

@[simp] theorem coeffSigmaSecond : σ₀ secondRoot = secondRoot := by
  ext <;> simp [σ₀, secondRoot, quadraticCoeffEquiv, quadraticSign]

@[simp] theorem coeffTauSecond : τ₀ secondRoot = -secondRoot := by
  ext <;> simp [τ₀, secondRoot, quadraticSign]

private theorem parityFirst (r : ParityIndices) :
    parityPair r • firstRoot = if r.1 = 0 then firstRoot else -firstRoot := by
  obtain ⟨i,j⟩ := r
  change (σ₀ ^ (i.val) * τ₀ ^ (j.val)) firstRoot = _
  fin_cases i <;> fin_cases j <;> simp

private theorem paritySecond (r : ParityIndices) :
    parityPair r • secondRoot = if r.2 = 0 then secondRoot else -secondRoot := by
  obtain ⟨i,j⟩ := r
  change (σ₀ ^ (i.val) * τ₀ ^ (j.val)) secondRoot = _
  fin_cases i <;> fin_cases j <;> simp

private theorem negFixed {a : SecondConstantQuadratic} (ha : -a = a) : a = 0 := by
  have ht : (2 : SecondConstantQuadratic) * a = 0 := by linear_combination -ha
  exact (mul_eq_zero.mp ht).resolve_left (by norm_num)

theorem centerSupportEven (p : IntegralCrossed) (a : LexExponents) (r : ParityIndices)
    (hp : p.coeff (position a r) ≠ 0) (h : ∀ u : IntegralCrossed, Commute p u) :
    r = (0,0) := by
  have hfix (c : SecondConstantQuadratic) :
      position a r • c = c := by
    have he := congrArg (fun v : IntegralCrossed => v.coeff (position a r)) (h (single 1 c)).eq
    rw [coeff_mul_single_one, coeff_single_one_mul, mul_comm c] at he
    exact mul_left_cancel₀ hp he
  have hfix' (c : SecondConstantQuadratic) : parityPair r • c = c := by
    have he := hfix c
    rw [position,mul_smul,evenActsTrivially] at he
    exact he
  apply Prod.ext
  · by_contra hn
    have ht := hfix' firstRoot
    rw [parityFirst, if_neg hn] at ht
    exact firstRoot_ne_zero (negFixed ht)
  · by_contra hn
    have ht := hfix' secondRoot
    rw [paritySecond, if_neg hn] at ht
    exact secondRoot_ne_zero (negFixed ht)

def halfPosition (a : LexExponents) : LexExponents :=
  lexPair ((ofLex a.toAdd).1 / 2) ((ofLex a.toAdd).2 / 2)

private theorem halfPosition_double (a : LexExponents) :
    halfPosition (doubleExponents a) = a := by
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  apply Prod.ext
  · change (((ofLex a.toAdd).1+(ofLex a.toAdd).1)/2) = (ofLex a.toAdd).1
    omega
  · change (((ofLex a.toAdd).2+(ofLex a.toAdd).2)/2) = (ofLex a.toAdd).2
    omega

theorem integralCenterSurjective (p : IntegralCrossed)
    (h : ∀ u : IntegralCrossed, Commute p u) :
    ∃ c : IntegralCenter, centralInclusion c = p := by
  classical
  let q := p.sum fun a e => MonoidAlgebra.single (halfPosition a) e.re.re
  refine ⟨q,?_⟩
  rw [show q = p.sum _ from rfl, SkewMonoidAlgebra.map_sum]
  trans p.sum (fun a e => single a e)
  swap
  · exact p.sum_single
  simp only [sum_def']
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨b,r,hr⟩ := position_surj a
  have hpa : p.coeff a ≠ 0 := Finsupp.mem_support_iff.mp ha
  have hzero : r = (0,0) := centerSupportEven p b r (hr ▸ hpa) h
  have hd : doubleExponents b = a := by
    have h1 : parityPair (0,0) = 1 := rfl
    simpa [hzero,position,h1] using hr
  change centralMonomials baseToConstants doubleExponents evenActsTrivially
    (MonoidAlgebra.single (halfPosition a) (p.coeff a).re.re) = _
  rw [centralMonomials_single, centerCoefficientsInBase p a h, ← hd, halfPosition_double]

private theorem baseChangeRightInjective :
    Function.Injective (Algebra.TensorProduct.includeRight :
      IntegralCrossed →ₐ[IntegralCenter] CrossedFractionAlgebra) := by
  let M := nonZeroDivisors IntegralCenter
  let f : IntegralCrossed →ₗ[IntegralCenter] CrossedFractionAlgebra :=
    TensorProduct.mk IntegralCenter CandidateCenterField IntegralCrossed 1
  let _ : IsLocalizedModule M f :=
    IsLocalization.tensorProduct_isLocalizedModule M CandidateCenterField
  have hf : Function.Injective f := by
    apply (IsLocalizedModule.injective_iff_isRegular M f).mpr
    intro c a b he
    change centralInclusion (c : IntegralCenter) * a =
      centralInclusion (c : IntegralCenter) * b at he
    exact mul_left_cancel₀
      ((map_ne_zero_iff _ centralInclusion_injective).mpr (nonZeroDivisors.ne_zero c.property)) he
  exact hf

theorem crossedCenterIsScalar (z : CrossedFractionAlgebra)
    (hz : ∀ u : CrossedFractionAlgebra, u * z = z * u) :
    ∃ c : CandidateCenterField, c ⊗ₜ[IntegralCenter] (1 : IntegralCrossed) = z := by
  let M := nonZeroDivisors IntegralCenter
  let f : IntegralCrossed →ₐ[IntegralCenter] CrossedFractionAlgebra :=
    Algebra.TensorProduct.includeRight
  let _ : IsLocalizedModule M f.toLinearMap :=
    IsLocalization.tensorProduct_isLocalizedModule M CandidateCenterField
  obtain ⟨⟨p,d⟩, hd⟩ := IsLocalizedModule.surj M f.toLinearMap z
  change (d : IntegralCenter) • z = f p at hd
  have hpc (u : IntegralCrossed) : Commute p u := by
    apply baseChangeRightInjective
    change f (p*u) = f (u*p)
    rw [map_mul,map_mul,← hd,smul_mul_assoc,mul_smul_comm,hz]
  obtain ⟨s,hs⟩ := integralCenterSurjective p hpc
  let D := algebraMap IntegralCenter CandidateCenterField (d : IntegralCenter)
  have hnD : D ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.property
  refine ⟨algebraMap IntegralCenter CandidateCenterField s / D, ?_⟩
  apply (smul_right_injective CrossedFractionAlgebra hnD)
  rw [← algebraMap_smul CandidateCenterField] at hd
  change D • (_ ⊗ₜ[IntegralCenter] (1 : IntegralCrossed)) = D • z
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm D, div_mul_cancel₀ _ hnD, hd,← hs]
  change _ = (1 : CandidateCenterField) ⊗ₜ[IntegralCenter] (algebraMap IntegralCenter IntegralCrossed s)
  calc
    _ = (s • (1 : CandidateCenterField)) ⊗ₜ[IntegralCenter] (1 : IntegralCrossed) :=
      congrArg (fun x => x ⊗ₜ[IntegralCenter] (1 : IntegralCrossed))
        (Algebra.algebraMap_eq_smul_one s)
    _ = (1 : CandidateCenterField) ⊗ₜ[IntegralCenter] (s • (1 : IntegralCrossed)) :=
      TensorProduct.smul_tmul (R := IntegralCenter) (R' := IntegralCenter)
        s (1 : CandidateCenterField) (1 : IntegralCrossed)
    _ = _ := congrArg (fun x => (1 : CandidateCenterField) ⊗ₜ[IntegralCenter] x)
        (Algebra.algebraMap_eq_smul_one s).symm


end MO405524

end

section -- CrossedGenerators

namespace MO405524
open SkewMonoidAlgebra
open scoped TensorProduct

noncomputable def fromIntegral :
    IntegralCrossed →ₐ[IntegralCenter] CrossedFractionAlgebra :=
  Algebra.TensorProduct.includeRight

noncomputable def scalarInFraction (c : CandidateCenterField) : CrossedFractionAlgebra :=
  c ⊗ₜ[IntegralCenter] (1 : IntegralCrossed)

noncomputable def x₁ : CandidateCenterField :=
  algebraMap IntegralCenter CandidateCenterField (MonoidAlgebra.single stepX 1)

noncomputable def y₁ : CandidateCenterField :=
  algebraMap IntegralCenter CandidateCenterField (MonoidAlgebra.single stepY 1)

noncomputable def constInCenter (c : ConstantBase) : CandidateCenterField :=
  algebraMap IntegralCenter CandidateCenterField (MonoidAlgebra.single 1 c)

noncomputable def J₁ : CrossedFractionAlgebra := fromIntegral (single stepX 1)
noncomputable def J₂ : CrossedFractionAlgebra := fromIntegral (single stepY 1)
noncomputable def I₁ : CrossedFractionAlgebra := fromIntegral (single 1 firstRoot)
noncomputable def I₂ : CrossedFractionAlgebra := fromIntegral (single 1 secondRoot)

private theorem scalarBalance (c : IntegralCenter) :
    fromIntegral (centralInclusion c) =
      scalarInFraction (algebraMap IntegralCenter CandidateCenterField c) := by
  change (1 : CandidateCenterField) ⊗ₜ[IntegralCenter] (algebraMap IntegralCenter IntegralCrossed c) =
    (algebraMap IntegralCenter CandidateCenterField c) ⊗ₜ[IntegralCenter] (1 : IntegralCrossed)
  calc
    _ = (1 : CandidateCenterField) ⊗ₜ[IntegralCenter] (c • (1 : IntegralCrossed)) :=
      congrArg (fun x => (1 : CandidateCenterField) ⊗ₜ[IntegralCenter] x)
        (Algebra.algebraMap_eq_smul_one c)
    _ = (c • (1 : CandidateCenterField)) ⊗ₜ[IntegralCenter] (1 : IntegralCrossed) :=
      (TensorProduct.smul_tmul (R := IntegralCenter) (R' := IntegralCenter)
        c (1 : CandidateCenterField) (1 : IntegralCrossed)).symm
    _ = _ := congrArg (fun x => x ⊗ₜ[IntegralCenter] (1 : IntegralCrossed))
        (Algebra.algebraMap_eq_smul_one c).symm

private theorem stepSquare (a : LexExponents) :
    (fromIntegral (single a 1)) ^ 2 =
      scalarInFraction (algebraMap IntegralCenter CandidateCenterField (MonoidAlgebra.single a 1)) := by
  rw [pow_two, ← map_mul, single_mul_single, smul_one, mul_one, ← scalarBalance]
  congr 1
  unfold centralInclusion
  rw [centralMonomials_single, map_one]
  rfl

theorem J₁_square : J₁ ^ 2 = scalarInFraction x₁ := stepSquare stepX
theorem J₂_square : J₂ ^ 2 = scalarInFraction y₁ := stepSquare stepY

private theorem constantSquare (a : SecondConstantQuadratic) (c : ConstantBase)
    (h : a ^ 2 = baseToConstants c) :
    (fromIntegral (single 1 a)) ^ 2 = scalarInFraction (constInCenter c) := by
  rw [pow_two, ← map_mul, single_mul_single, one_mul, one_smul, ← pow_two, h]
  unfold constInCenter
  rw [← scalarBalance]
  congr 1
  unfold centralInclusion
  rw [centralMonomials_single, map_one]

theorem I₁_square : I₁ ^ 2 = scalarInFraction (constInCenter f₀) :=
  constantSquare _ _ firstRootSquare

theorem I₂_square : I₂ ^ 2 = scalarInFraction (constInCenter g₀) :=
  constantSquare _ _ secondRootSquare

theorem J₁_J₂_commute : Commute J₁ J₂ := by
  change fromIntegral _ * fromIntegral _ = fromIntegral _ * fromIntegral _
  rw [← map_mul, ← map_mul]
  congr 1
  simp [single_mul_single, mul_comm]

theorem I₁_I₂_commute : Commute I₁ I₂ := by
  change fromIntegral _ * fromIntegral _ = fromIntegral _ * fromIntegral _
  rw [← map_mul, ← map_mul]
  congr 1
  simp [single_mul_single, mul_comm]

theorem I₁_J₂_commute : Commute I₁ J₂ := by
  change fromIntegral _ * fromIntegral _ = fromIntegral _ * fromIntegral _
  rw [← map_mul, ← map_mul]
  congr 1
  simp [single_mul_single, stepY_smul]

theorem I₂_J₁_commute : Commute I₂ J₁ := by
  change fromIntegral _ * fromIntegral _ = fromIntegral _ * fromIntegral _
  rw [← map_mul, ← map_mul]
  congr 1
  simp [single_mul_single, stepX_smul]

theorem I₁_J₁_anticommute : J₁ * I₁ = -(I₁ * J₁) := by
  unfold J₁ I₁
  rw [← map_mul, ← map_mul, ← map_neg]
  congr 1
  simp [single_mul_single, stepX_smul]

theorem I₂_J₂_anticommute : J₂ * I₂ = -(I₂ * J₂) := by
  unfold J₂ I₂
  rw [← map_mul, ← map_mul, ← map_neg]
  congr 1
  simp [single_mul_single, stepY_smul]


end MO405524

end

section -- TwoSquareGalois

namespace MO405524
open Polynomial

private theorem squarePolynomialSplits {K L : Type*} [Field K] [Field L] [Algebra K L]
    (a : K) (x : L) (hx : x ^ 2 = algebraMap K L a) :
    (((X : Polynomial K) ^ 2 - C a).map (algebraMap K L)).Splits := by
  have hfactor : (((X : Polynomial K) ^ 2 - C a).map (algebraMap K L)) =
      (X - C x) * (X + C x) := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, ← hx]
    rw [map_pow]
    ring
  rw [hfactor]
  exact (Splits.X_sub_C x).mul (Splits.X_add_C x)

theorem isGalois_of_two_squares
    {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (x y : L) (a b : K) (hx : x ^ 2 = algebraMap K L a) (hy : y ^ 2 = algebraMap K L b)
    (hgen : Algebra.adjoin K ({x,y} : Set L) = ⊤) :
    IsGalois K L := by
  let p := ((X : Polynomial K) ^ 2 - C a) * (X ^ 2 - C b)
  have hp0 : p ≠ 0 := by
    have hm (c : K) : ((X : Polynomial K) ^ 2 - C c).Monic :=
      monic_X_pow_sub_C c (by decide)
    exact (hm a).mul (hm b) |>.ne_zero
  let _ : p.IsSplittingField K L := by
    constructor
    · rw [show p = _ from rfl, Polynomial.map_mul]
      exact (squarePolynomialSplits a x hx).mul (squarePolynomialSplits b y hy)
    · apply top_unique
      rw [← hgen]
      apply Algebra.adjoin_mono
      intro z hz
      rcases hz with rfl | hz
      · apply (mem_rootSet_of_ne hp0).mpr
        simp [p, hx]
      · rw [Set.mem_singleton_iff] at hz
        subst z
        apply (mem_rootSet_of_ne hp0).mpr
        simp [p, hy]
  exact { to_isSeparable := inferInstance, to_normal := Normal.of_isSplittingField p }

theorem automorphism_square_of_two_squares
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (x y : L) (a b : K) (hx : x ^ 2 = algebraMap K L a) (hy : y ^ 2 = algebraMap K L b)
    (hgen : Algebra.adjoin K ({x,y} : Set L) = ⊤) (σ : L ≃ₐ[K] L) :
    σ * σ = 1 := by
  have fix (t : L) (d : K) (h : t ^ 2 = algebraMap K L d) : σ (σ t) = t := by
    have hs : (σ t) ^ 2 = t ^ 2 := by rw [← map_pow, h, σ.commutes]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with hp | hn
    · rw [hp, hp]
    · calc
        σ (σ t) = σ (-t) := congrArg σ hn
        _ = t := by rw [map_neg, hn, neg_neg]
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top hgen
  intro z hz
  rcases Set.mem_insert_iff.mp hz with hzx | hzy
  · subst z
    exact fix x a hx
  · rw [Set.mem_singleton_iff] at hzy
    subst z
    exact fix y b hy


end MO405524

end

section -- QuadraticPair

namespace MO405524

open scoped TensorProduct QuadraticAlgebra
open QuadraticAlgebra

abbrev QPair {K : Type*} [Field K] (a b : K) :=
  QuadraticAlgebra K a 0 ⊗[K] QuadraticAlgebra K b 0

noncomputable def qpairBasis {K : Type*} [Field K] (a b : K) :
    Module.Basis (Fin 2 × Fin 2) K (QPair a b) :=
  (QuadraticAlgebra.basis a 0).tensorProduct (QuadraticAlgebra.basis b 0)

noncomputable def qroot₁ {K : Type*} [Field K] (a b : K) : QPair a b :=
  (ω : QuadraticAlgebra K a 0) ⊗ₜ[K] (1 : QuadraticAlgebra K b 0)

noncomputable def qroot₂ {K : Type*} [Field K] (a b : K) : QPair a b :=
  (1 : QuadraticAlgebra K a 0) ⊗ₜ[K] (ω : QuadraticAlgebra K b 0)

theorem qpow {K : Type*} [Field K] (a : K) (i : Fin 2) :
    (QuadraticAlgebra.basis a 0) i = (ω : QuadraticAlgebra K a 0) ^ i.val := by
  rw [Module.Basis.apply_eq_iff]
  ext j
  fin_cases i <;> fin_cases j <;> simp [QuadraticAlgebra.basis_repr_apply]

theorem qpairBasis_eq_pow {K : Type*} [Field K] (a b : K) (i j : Fin 2) :
    qpairBasis a b (i,j) = qroot₁ a b ^ i.val * qroot₂ a b ^ j.val := by
  unfold qpairBasis qroot₁ qroot₂
  rw [Module.Basis.tensorProduct_apply, qpow, qpow, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_pow, one_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]

theorem qroot₁_sq {K : Type*} [Field K] (a b : K) :
    qroot₁ a b ^ 2 = algebraMap K (QPair a b) a := by
  let f : QuadraticAlgebra K a 0 →ₐ[K] QPair a b := Algebra.TensorProduct.includeLeft
  change f (ω : QuadraticAlgebra K a 0) ^ 2 = _
  rw [pow_two, ← map_mul, omega_mul_omega_eq_algebraMap,
      map_zero, zero_mul, add_zero, f.commutes]

theorem qroot₂_sq {K : Type*} [Field K] (a b : K) :
    qroot₂ a b ^ 2 = algebraMap K (QPair a b) b := by
  let f : QuadraticAlgebra K b 0 →ₐ[K] QPair a b := Algebra.TensorProduct.includeRight
  change f (ω : QuadraticAlgebra K b 0) ^ 2 = _
  rw [pow_two, ← map_mul, omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero, f.commutes]

theorem qpair_algebra_gen {K : Type*} [Field K] (a b : K) :
    Algebra.adjoin K ({qroot₁ a b,qroot₂ a b} : Set (QPair a b)) = ⊤ := by
  let E := Algebra.adjoin K ({qroot₁ a b,qroot₂ a b} : Set (QPair a b))
  change E = ⊤
  apply top_unique
  intro z _
  rw [← (qpairBasis a b).sum_repr z]
  apply E.sum_mem
  intro ⟨i,j⟩ _
  rw [qpairBasis_eq_pow]
  apply E.smul_mem
  exact E.mul_mem (E.pow_mem (Algebra.subset_adjoin (by simp)) _)
    (E.pow_mem (Algebra.subset_adjoin (by simp)) _)

noncomputable def quadAssign {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (a : K) (x : A) (hx : x ^ 2 = algebraMap K A a) :
    QuadraticAlgebra K a 0 →ₐ[K] A :=
  QuadraticAlgebra.lift ⟨x, by simpa [pow_two, Algebra.algebraMap_eq_smul_one] using hx⟩

theorem quadAssign_omega {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (a : K) (x : A) (hx : x ^ 2 = algebraMap K A a) :
    quadAssign a x hx (ω : QuadraticAlgebra K a 0) = x := by
  simp [quadAssign, QuadraticAlgebra.lift]

private theorem pairCommute {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {a b : K} {x y : A} {hx : x ^ 2 = algebraMap K A a} {hy : y ^ 2 = algebraMap K A b}
    (hxy : Commute x y) (v : QuadraticAlgebra K a 0) (w : QuadraticAlgebra K b 0) :
    Commute (quadAssign a x hx v) (quadAssign b y hy w) := by
  change Commute (v.re • (1 : A) + v.im • x) (w.re • (1 : A) + w.im • y)
  simp only [Algebra.smul_def, mul_one]
  have central (c : K) (d : A) : Commute (algebraMap K A c) d := Algebra.commutes c d
  have hwy : Commute x (algebraMap K A w.im * y) :=
    (central w.im x).symm.mul_right hxy
  exact (central v.re _).add_left
    ((central v.im _).mul_left ((central w.re x).symm.add_right hwy))

noncomputable def qpairMap {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (a b : K) (x y : A) (hx : x ^ 2 = algebraMap K A a) (hy : y ^ 2 = algebraMap K A b)
    (hxy : Commute x y) : QPair a b →ₐ[K] A :=
  Algebra.TensorProduct.lift (quadAssign a x hx) (quadAssign b y hy) (pairCommute hxy)

theorem qpairMap_root₁ {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (a b : K) (x y : A) (hx : x ^ 2 = algebraMap K A a) (hy : y ^ 2 = algebraMap K A b)
    (hxy : Commute x y) : qpairMap a b x y hx hy hxy (qroot₁ a b) = x := by
  simp [qpairMap,qroot₁,Algebra.TensorProduct.lift_tmul,quadAssign_omega]

theorem qpairMap_root₂ {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (a b : K) (x y : A) (hx : x ^ 2 = algebraMap K A a) (hy : y ^ 2 = algebraMap K A b)
    (hxy : Commute x y) : qpairMap a b x y hx hy hxy (qroot₂ a b) = y := by
  simp [qpairMap,qroot₂,Algebra.TensorProduct.lift_tmul,quadAssign_omega]

theorem qpairMap_injective {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (a b : K) (x y : A) (hx : x ^ 2 = algebraMap K A a) (hy : y ^ 2 = algebraMap K A b)
    (hxy : Commute x y) (h : LinearIndependent K fun ij : Fin 2 × Fin 2 => x^ij.1.val * y^ij.2.val) :
    Function.Injective (qpairMap a b x y hx hy hxy) := by
  let f := qpairMap a b x y hx hy hxy
  have hz (v : QPair a b) (hv : f v = 0) : v = 0 := by
    have hv' := congrArg f ((qpairBasis a b).sum_repr v)
    rw [hv, map_sum] at hv'
    have hsum : ∑ i : Fin 2 × Fin 2, (qpairBasis a b).repr v i • (x^i.1.val * y^i.2.val) = 0 := by
      calc
        _ = ∑ i, f ((qpairBasis a b).repr v i • qpairBasis a b i) := by
          apply Finset.sum_congr rfl
          intro ⟨i,j⟩ _
          simp [f, qpairBasis_eq_pow, qpairMap_root₁, qpairMap_root₂]
        _ = 0 := hv'
    apply (qpairBasis a b).repr.injective
    ext i
    simp only [map_zero, Finsupp.zero_apply]
    exact Fintype.linearIndependent_iff.mp h _ hsum i
  intro v w hvw
  apply sub_eq_zero.mp
  exact hz (v-w) (by rw [map_sub, hvw, sub_self])


end MO405524

end

section -- Subfields

namespace MO405524

open scoped TensorProduct QuadraticAlgebra
open SkewMonoidAlgebra OMA.S_mo_405524

abbrev CK := CandidateCenterField
abbrev CD := CrossedFractionAlgebra

noncomputable instance actualCenterAlgebra : Algebra CK CD :=
  Algebra.TensorProduct.leftAlgebra (R := IntegralCenter) (A := CK)
    (B := IntegralCrossed) (S := CK)

theorem scalarInFraction_eq (c : CK) : scalarInFraction c = @algebraMap CK CD _ _ actualCenterAlgebra c := rfl

theorem crossedAt (r : ParityIndices) (k : CoeffIndices) :
    crossedBasis (r,k) = fromIntegral (single (parityPair r) (coeffBasis k)) := by
  simp [crossedBasis, Module.Basis.baseChange_apply, integralCrossedBasis, crossedVec, fromIntegral]

theorem coeffBasis_eq_pow (i j : Fin 2) :
    coeffBasis (i,j) = firstRoot ^ i.val * secondRoot ^ j.val := by
  rw [coeffBasis, Module.Basis.smulTower_apply, qpow, qpow, Algebra.smul_def, map_pow]
  rfl

theorem JMonomial (i j : Fin 2) :
    J₁ ^ i.val * J₂ ^ j.val = fromIntegral (single (parityPair (i,j)) 1) := by
  fin_cases i <;> fin_cases j
  · simp only [pow_zero, one_mul]
    change 1 = fromIntegral 1
    exact fromIntegral.toRingHom.map_one.symm
  · simp
    rfl
  · simp
    rfl
  · simp only [pow_one]
    rw [J₁,J₂,← map_mul, single_mul_single, smul_one, mul_one]
    rfl

noncomputable def constInCrossed : SecondConstantQuadratic →+* CD :=
  fromIntegral.toRingHom.comp singleOneRingHom

theorem IMonomial (i j : Fin 2) :
    I₁ ^ i.val * I₂ ^ j.val = fromIntegral (single 1 (firstRoot ^ i.val * secondRoot ^ j.val)) := by
  change (constInCrossed firstRoot)^i.val * (constInCrossed secondRoot)^j.val =
    constInCrossed (firstRoot^i.val * secondRoot^j.val)
  rw [map_mul, map_pow, map_pow]

theorem JLinearIndependent :
    LinearIndependent CK fun i : Fin 2 × Fin 2 => J₁ ^ i.1.val * J₂ ^ i.2.val := by
  have hb := crossedBasis.linearIndependent.comp (fun i : Fin 2 × Fin 2 => (i,(0,0)))
    (fun _ _ h => congrArg Prod.fst h)
  convert hb using 1
  ext ⟨i,j⟩
  change _ = crossedBasis ((i,j),(0,0))
  rw [crossedAt, JMonomial, coeffBasis_eq_pow]
  simp

theorem ILinearIndependent :
    LinearIndependent CK fun i : Fin 2 × Fin 2 => I₁ ^ i.1.val * I₂ ^ i.2.val := by
  have hb := crossedBasis.linearIndependent.comp (fun i : Fin 2 × Fin 2 => ((0,0),i))
    (fun _ _ h => congrArg Prod.snd h)
  convert hb using 1
  ext ⟨i,j⟩
  change _ = crossedBasis ((0,0),(i,j))
  rw [crossedAt, IMonomial, coeffBasis_eq_pow]
  rfl

abbrev L₁ := QPair x₁ y₁
abbrev L₂ := QPair (constInCenter f₀) (constInCenter g₀)

noncomputable def firstEmbedding : L₁ →ₐ[CK] CD :=
  qpairMap x₁ y₁ J₁ J₂
    (J₁_square.trans (scalarInFraction_eq _)) (J₂_square.trans (scalarInFraction_eq _))
    J₁_J₂_commute

noncomputable def secondEmbedding : L₂ →ₐ[CK] CD :=
  qpairMap (constInCenter f₀) (constInCenter g₀) I₁ I₂
    (I₁_square.trans (scalarInFraction_eq _)) (I₂_square.trans (scalarInFraction_eq _))
    I₁_I₂_commute

theorem firstEmbedding_injective : Function.Injective firstEmbedding :=
  qpairMap_injective _ _ _ _ _ _ _ JLinearIndependent

theorem secondEmbedding_injective : Function.Injective secondEmbedding :=
  qpairMap_injective _ _ _ _ _ _ _ ILinearIndependent

noncomputable instance : FiniteDimensional CK L₁ := Module.Finite.of_basis (qpairBasis x₁ y₁)
noncomputable instance : FiniteDimensional CK L₂ :=
  Module.Finite.of_basis (qpairBasis (constInCenter f₀) (constInCenter g₀))

instance : IsDomain L₁ := firstEmbedding_injective.isDomain firstEmbedding.toRingHom
instance : IsDomain L₂ := secondEmbedding_injective.isDomain secondEmbedding.toRingHom

noncomputable instance : Field L₁ := fieldOfFiniteDimensional CK L₁
noncomputable instance : Field L₂ := fieldOfFiniteDimensional CK L₂

noncomputable abbrev X₁ : L₁ := qroot₁ _ _
noncomputable abbrev Y₁ : L₁ := qroot₂ _ _
noncomputable abbrev X₂ : L₂ := qroot₁ _ _
noncomputable abbrev Y₂ : L₂ := qroot₂ _ _

@[simp] theorem firstEmbedding_X : firstEmbedding X₁ = J₁ := qpairMap_root₁ _ _ _ _ _ _ _
@[simp] theorem firstEmbedding_Y : firstEmbedding Y₁ = J₂ := qpairMap_root₂ _ _ _ _ _ _ _
@[simp] theorem secondEmbedding_X : secondEmbedding X₂ = I₁ := qpairMap_root₁ _ _ _ _ _ _ _
@[simp] theorem secondEmbedding_Y : secondEmbedding Y₂ = I₂ := qpairMap_root₂ _ _ _ _ _ _ _

instance : CharZero CK where
  cast_injective m n h := by
    apply @Nat.cast_injective ℂ _ _
    apply (algebraMap ℂ CK).injective
    simpa only [map_natCast] using h

theorem firstBiquadratic : IsBiquadratic CK L₁ := by
  refine ⟨isGalois_of_two_squares X₁ Y₁ _ _ (qroot₁_sq _ _) (qroot₂_sq _ _)
    (qpair_algebra_gen _ _), ?_,
    automorphism_square_of_two_squares X₁ Y₁ _ _ (qroot₁_sq _ _) (qroot₂_sq _ _)
    (qpair_algebra_gen _ _)⟩
  rw [Module.finrank_eq_card_basis (qpairBasis x₁ y₁)]
  decide

theorem secondBiquadratic : IsBiquadratic CK L₂ := by
  refine ⟨isGalois_of_two_squares X₂ Y₂ _ _ (qroot₁_sq _ _) (qroot₂_sq _ _)
    (qpair_algebra_gen _ _), ?_,
    automorphism_square_of_two_squares X₂ Y₂ _ _ (qroot₁_sq _ _) (qroot₂_sq _ _)
    (qpair_algebra_gen _ _)⟩
  rw [Module.finrank_eq_card_basis (qpairBasis (constInCenter f₀) (constInCenter g₀))]
  decide


end MO405524

end

section -- GeneratingCenter

namespace MO405524

noncomputable abbrev z₁ := constInCenter z₀

theorem constInCenter_eq (c : ConstantBase) :
    constInCenter c = algebraMap ConstantBase CandidateCenterField c := rfl

private theorem stepX_powers (n : ℕ) : stepX ^ n = lexPair n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih]; rfl

private theorem stepY_powers (n : ℕ) : stepY ^ n = lexPair 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih]; rfl

theorem exponent_steps (a : LexExponents) :
    stepX ^ (ofLex a.toAdd).1 * stepY ^ (ofLex a.toAdd).2 = a := by
  rw [stepX_powers, stepY_powers]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  apply Prod.ext
  · exact Nat.add_zero _
  · exact Nat.zero_add _

theorem center_field_generated :
    IntermediateField.adjoin ℂ ({z₁,x₁,y₁} : Set CandidateCenterField) = ⊤ := by
  classical
  let H := IntermediateField.adjoin ℂ ({z₁,x₁,y₁} : Set CandidateCenterField)
  have hz : z₁ ∈ H := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hx : x₁ ∈ H := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hy : y₁ ∈ H := IntermediateField.subset_adjoin ℂ _ (by simp)
  let cMap : ConstantBase →ₐ[ℂ] CandidateCenterField :=
    IsScalarTower.toAlgHom ℂ ConstantBase CandidateCenterField
  have hconst : ∀ c : ConstantBase, constInCenter c ∈ H := by
    have hi : (IntermediateField.adjoin ℂ ({z₀} : Set ConstantBase)).map cMap ≤ H := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hz)
    intro c
    apply hi
    refine ⟨c, ?_, (constInCenter_eq c).symm⟩
    rw [show z₀ = RatFunc.X from rfl, RatFunc.adjoin_X]
    trivial
  let into : IntegralCenter →+* CandidateCenterField := algebraMap _ _
  have hp : ∀ p : IntegralCenter, into p ∈ H := by
    intro p
    induction p using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simpa only [map_add] using H.add_mem hp hq
    | single a c =>
      have he : MonoidAlgebra.single a c =
          MonoidAlgebra.single 1 c * (MonoidAlgebra.single stepX 1) ^ (ofLex a.toAdd).1 *
            (MonoidAlgebra.single stepY 1) ^ (ofLex a.toAdd).2 := by
        let f : LexExponents →* IntegralCenter := MonoidAlgebra.of ConstantBase LexExponents
        change _ = MonoidAlgebra.single 1 c * (f stepX)^_ * (f stepY)^_
        rw [mul_assoc, ← map_pow, ← map_pow, ← map_mul, exponent_steps]
        change _ = MonoidAlgebra.single 1 c * MonoidAlgebra.single a 1
        simp [MonoidAlgebra.single_mul_single]
      rw [he, map_mul, map_mul, map_pow, map_pow]
      change constInCenter c * x₁ ^ (ofLex a.toAdd).1 * y₁ ^ (ofLex a.toAdd).2 ∈ H
      exact H.mul_mem (H.mul_mem (hconst c) (H.pow_mem hx (ofLex a.toAdd).1))
        (H.pow_mem hy (ofLex a.toAdd).2)
  change H = ⊤
  apply top_unique
  intro z _
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective IntegralCenter z
  exact H.div_mem (hp p) (hp q)

theorem centered_const_injective : Function.Injective constInCenter := by
  rw [show constInCenter = algebraMap ConstantBase CandidateCenterField from funext constInCenter_eq]
  exact (algebraMap ConstantBase CandidateCenterField).injective


end MO405524

end

section -- FirstGeneration

namespace MO405524

noncomputable abbrev firstConst (c : ConstantBase) : L₁ := algebraMap CK L₁ (constInCenter c)
noncomputable abbrev secondConst (c : ConstantBase) : L₂ := algebraMap CK L₂ (constInCenter c)

instance : CharZero L₁ where
  cast_injective := by
    intro a b h
    apply Nat.cast_injective (R := ℂ)
    apply (algebraMap ℂ L₁).injective
    simpa only [map_natCast] using h

noncomputable def liftP : L₁ :=
  firstConst f₀ * ((1 + Y₁)^2 - X₁^2)
noncomputable def liftQ : L₁ :=
  firstConst g₀ * ((1 + X₁)^2 - Y₁^2)
noncomputable def liftR : L₁ := firstConst z₀

theorem firstConst_ne_zero {c : ConstantBase} (h : c ≠ 0) : firstConst c ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap CK L₁).injective).mpr
    (by
      intro he
      exact h (centered_const_injective (he.trans (constInCenter_eq 0 ▸ (map_zero _).symm))))

theorem f₀_ne_zero : f₀ ≠ 0 := by
  intro h
  apply ratCubicNotSquare (0 : ConstantBase)
  show (0 : ConstantBase)^2 = f₀
  simp [h]

theorem firstSum_ne_zero : 1 + X₁ + Y₁ ≠ 0 := by
  intro h
  let B := qpairBasis x₁ y₁
  have B00 : B (0,0) = 1 := by
    change qpairBasis _ _ (0,0) = _
    rw [qpairBasis_eq_pow]
    simp
  have B10 : B (1,0) = X₁ := by
    change qpairBasis _ _ (1,0) = _
    rw [qpairBasis_eq_pow]
    simp
  have B01 : B (0,1) = Y₁ := by
    change qpairBasis _ _ (0,1) = _
    rw [qpairBasis_eq_pow]
    simp
  have he := congrArg (fun x : L₁ => B.repr x (0,0)) h
  rw [← B00, ← B10, ← B01, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply,
    Module.Basis.repr_self, Module.Basis.repr_self, Module.Basis.repr_self, map_zero] at he
  simp at he

theorem firstSquaresField : IntermediateField.adjoin ℂ ({liftP,liftQ,liftR} : Set L₁) = ⊤ := by
  classical
  let H := IntermediateField.adjoin ℂ ({liftP,liftQ,liftR} : Set L₁)
  have hP : liftP ∈ H := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hQ : liftQ ∈ H := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hR : liftR ∈ H := IntermediateField.subset_adjoin ℂ _ (by simp)
  let cL := (IsScalarTower.toAlgHom ℂ CK L₁).comp (IsScalarTower.toAlgHom ℂ ConstantBase CK)
  have hC (c : ConstantBase) : firstConst c ∈ H := by
    have hle : (IntermediateField.adjoin ℂ ({z₀} : Set ConstantBase)).map cL ≤ H := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      apply IntermediateField.adjoin_le_iff.mpr
      rw [Set.singleton_subset_iff]
      change algebraMap CK L₁ (algebraMap ConstantBase CK z₀) ∈ H
      rw [← constInCenter_eq]
      exact hR
    apply hle
    refine ⟨c, ?_, ?_⟩
    · rw [show z₀ = RatFunc.X from rfl, RatFunc.adjoin_X]
      trivial
    · change algebraMap CK L₁ (algebraMap ConstantBase CK c) = firstConst c
      rw [← constInCenter_eq]
  let A := liftP / firstConst f₀
  let B := liftQ / firstConst g₀
  have hAm : A ∈ H := H.div_mem hP (hC _)
  have hBm : B ∈ H := H.div_mem hQ (hC _)
  have hA : A = (1+Y₁)^2-X₁^2 := by
    change (firstConst f₀ * _) / firstConst f₀ = _
    exact mul_div_cancel_left₀ _ (firstConst_ne_zero f₀_ne_zero)
  have hB : B = (1+X₁)^2-Y₁^2 := by
    change (firstConst g₀ * _) / firstConst g₀ = _
    exact mul_div_cancel_left₀ _ (firstConst_ne_zero g₀_ne_zero)
  have hAB : A+B = 2*(1+X₁+Y₁) := by rw [hA,hB]; ring
  have hnAB : A+B ≠ 0 := by rw [hAB]; exact mul_ne_zero (by norm_num) firstSum_ne_zero
  let S := (A+B)/2-1
  let T := (B-A)/(A+B)
  have hS : S = X₁+Y₁ := by dsimp [S]; rw [hAB]; ring
  have hT : T = X₁-Y₁ := by
    apply (div_eq_iff hnAB).mpr
    rw [hAB,hA,hB]
    ring
  have hSm : S ∈ H := H.sub_mem (H.div_mem (H.add_mem hAm hBm) (H.natCast_mem 2)) H.one_mem
  have hTm : T ∈ H := H.div_mem (H.sub_mem hBm hAm) (H.add_mem hAm hBm)
  have hX : X₁ ∈ H := by
    have he : (S+T)/2 = X₁ := by rw [hS,hT]; ring
    rw [← he]
    exact H.div_mem (H.add_mem hSm hTm) (H.natCast_mem 2)
  have hY : Y₁ ∈ H := by
    have he : (S-T)/2 = Y₁ := by rw [hS,hT]; ring
    rw [← he]
    exact H.div_mem (H.sub_mem hSm hTm) (H.natCast_mem 2)
  let f := IsScalarTower.toAlgHom ℂ CK L₁
  have hI : ∀ c : CK, algebraMap CK L₁ c ∈ H := by
    have hi : (IntermediateField.adjoin ℂ ({z₁,x₁,y₁} : Set CK)).map f ≤ H := by
      rw [IntermediateField.adjoin_map]
      apply IntermediateField.adjoin_le_iff.mpr
      rintro w ⟨r,hr,rfl⟩
      rcases Set.mem_insert_iff.mp hr with hr | hr
      · subst r
        exact hR
      · rcases Set.mem_insert_iff.mp hr with hr | hr
        · subst r
          change algebraMap CK L₁ x₁ ∈ H
          rw [← qroot₁_sq x₁ y₁]
          exact H.pow_mem hX 2
        · rw [Set.mem_singleton_iff] at hr
          subst r
          change algebraMap CK L₁ y₁ ∈ H
          rw [← qroot₂_sq x₁ y₁]
          exact H.pow_mem hY 2
    intro c
    apply hi
    exact ⟨c, by rw [center_field_generated]; trivial,rfl⟩
  change H = ⊤
  apply top_unique
  intro v _
  rw [← (qpairBasis x₁ y₁).sum_repr v]
  apply H.sum_mem
  intro ⟨i,j⟩ _
  rw [qpairBasis_eq_pow, Algebra.smul_def]
  change algebraMap CK L₁ _ * (X₁ ^ i.val * Y₁ ^ j.val) ∈ H
  exact H.mul_mem (hI _) (H.mul_mem (H.pow_mem hX i.val) (H.pow_mem hY j.val))


end MO405524

end

section -- SignedLifts

namespace MO405524
open OMA.S_mo_405524

private theorem semiconjOnGeneration
    {K L D : Type*} [Field K] [Field L] [Ring D] [Algebra K L] [Algebra K D]
    (ι : L →ₐ[K] D) (σ : L ≃ₐ[K] L) (X Y : L) (u : D)
    (hGen : Algebra.adjoin K ({X,Y} : Set L) = ⊤)
    (hx : SemiconjBy u (ι X) (ι (σ X))) (hy : SemiconjBy u (ι Y) (ι (σ Y))) :
    ∀ v : L, SemiconjBy u (ι v) (ι (σ v)) := by
  let S : Subalgebra K L :=
    { carrier := {v | SemiconjBy u (ι v) (ι (σ v))}
      add_mem' := by
        intro a b ha hb
        change SemiconjBy u (ι (a+b)) (ι (σ (a+b)))
        rw [map_add, map_add, map_add]
        exact ha.add_right hb
      mul_mem' := by
        intro a b ha hb
        change SemiconjBy u (ι (a*b)) (ι (σ (a*b)))
        rw [map_mul, map_mul, map_mul]
        exact ha.mul_right hb
      algebraMap_mem' := by
        intro c
        change SemiconjBy u (ι (algebraMap K L c)) (ι (σ (algebraMap K L c)))
        rw [σ.commutes, ι.commutes]
        exact (show Commute (algebraMap K D c) u from Algebra.commutes c u).symm }
  have htop : (⊤ : Subalgebra K L) ≤ S := by
    rw [← hGen]
    apply Algebra.adjoin_le
    intro v hv
    rcases Set.mem_insert_iff.mp hv with h | h
    · subst v
      exact hx
    · rw [Set.mem_singleton_iff] at h
      subst v
      exact hy
  exact fun v => htop (show v ∈ (⊤ : Subalgebra K L) from trivial)

theorem hasGeneratingSquares_of_table
    {K L D : Type} [Field K] [Field L] [DivisionRing D]
    [Algebra K L] [Algebra K D] [Algebra ℂ L]
    (ι : L →ₐ[K] D) (X Y : L) (a b : K)
    (hX : X ^ 2 = algebraMap K L a) (hY : Y ^ 2 = algebraMap K L b)
    (hGen : Algebra.adjoin K ({X,Y} : Set L) = ⊤)
    (hBi : IsBiquadratic K L)
    (lift : Bool × Bool → Dˣ) (sq : Bool × Bool → L)
    (hOne : lift (true,true) = 1)
    (hLX : ∀ p, SemiconjBy (lift p : D) (ι X) (ι (if p.1 then X else -X)))
    (hLY : ∀ p, SemiconjBy (lift p : D) (ι Y) (ι (if p.2 then Y else -Y)))
    (hSq : ∀ p, (lift p : D) ^ 2 = ι (sq p))
    (hField : IntermediateField.adjoin ℂ (Set.range sq) = ⊤) :
    HasGeneratingSquares ι := by
  classical
  let _ : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by rw [hBi.2.1]; decide)
  let _ : IsGalois K L := hBi.1
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  let sign : (L ≃ₐ[K] L) → Bool × Bool :=
    fun σ => (decide (σ X = X), decide (σ Y = Y))
  have signOf (σ : L ≃ₐ[K] L) (v : L) (c : K) (hv : v^2 = algebraMap K L c) :
      σ v = if decide (σ v = v) then v else -v := by
    have hh : (σ v)^2 = v^2 := by rw [← map_pow, hv, σ.commutes]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hh with he | hn
    · simp [he]
    · by_cases he : σ v = v
      · simp [he]
      · simp [hn]
  have hsignX (σ : L ≃ₐ[K] L) : σ X = if (sign σ).1 then X else -X := signOf σ X a hX
  have hsignY (σ : L ≃ₐ[K] L) : σ Y = if (sign σ).2 then Y else -Y := signOf σ Y b hY
  have sInj : Function.Injective sign := by
    intro σ τ h
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top hGen
    intro v hv
    rcases Set.mem_insert_iff.mp hv with hv | hv
    · subst v
      change σ X = τ X
      rw [hsignX σ, hsignX τ, h]
    · rw [Set.mem_singleton_iff] at hv
      subst v
      change σ Y = τ Y
      rw [hsignY σ, hsignY τ, h]
  have hCard : Fintype.card (L ≃ₐ[K] L) = Fintype.card (Bool × Bool) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hBi.2.1]
    decide
  have sSurj := ((Fintype.bijective_iff_injective_and_card sign).mpr ⟨sInj,hCard⟩).2
  refine ⟨lift ∘ sign, sq ∘ sign, ?_, ?_, ?_, ?_⟩
  · simpa [sign] using hOne
  · intro σ v
    apply semiconjOnGeneration ι σ X Y _ hGen
    · rw [hsignX σ]
      exact hLX (sign σ)
    · rw [hsignY σ]
      exact hLY (sign σ)
  · intro σ
    exact hSq (sign σ)
  · rwa [Set.range_comp, Set.range_eq_univ.mpr sSurj, Set.image_univ]


end MO405524

end

section -- FirstLifts

namespace MO405524
open OMA.S_mo_405524

private noncomputable def firstM : CD := 1 + J₁ + J₂
private noncomputable def firstU : CD := firstM * I₁
private noncomputable def firstV : CD := firstM * I₂
private noncomputable def firstC : CD := @algebraMap CK CD _ _ actualCenterAlgebra ((constInCenter g₀)⁻¹)
private noncomputable def firstW : CD := firstC * (I₁ * I₂)

private theorem negI₁J₁ : SemiconjBy I₁ J₁ (-J₁) := by
  change I₁ * J₁ = (-J₁) * I₁
  calc
    _ = -(J₁ * I₁) := by rw [I₁_J₁_anticommute, neg_neg]
    _ = _ := (neg_mul J₁ I₁).symm

private theorem negI₂J₂ : SemiconjBy I₂ J₂ (-J₂) := by
  change I₂ * J₂ = (-J₂) * I₂
  calc
    _ = -(J₂ * I₂) := by rw [I₂_J₂_anticommute, neg_neg]
    _ = _ := (neg_mul J₂ I₂).symm

private theorem firstMJ₁ : Commute firstM J₁ :=
  ((Commute.one_left J₁).add_left (Commute.refl J₁)).add_left J₁_J₂_commute.symm

private theorem firstMJ₂ : Commute firstM J₂ :=
  ((Commute.one_left J₂).add_left J₁_J₂_commute).add_left (Commute.refl J₂)

private theorem firstUJ₁ : SemiconjBy firstU J₁ (-J₁) :=
  SemiconjBy.mul_left firstMJ₁.neg_right negI₁J₁
private theorem firstUJ₂ : Commute firstU J₂ := firstMJ₂.mul_left I₁_J₂_commute
private theorem firstVJ₁ : Commute firstV J₁ := firstMJ₁.mul_left I₂_J₁_commute
private theorem firstVJ₂ : SemiconjBy firstV J₂ (-J₂) :=
  SemiconjBy.mul_left firstMJ₂.neg_right negI₂J₂

private theorem firstC_commutes (a : CD) : Commute firstC a := by
  change Commute (@algebraMap CK CD _ _ actualCenterAlgebra ((constInCenter g₀)⁻¹)) a
  exact Algebra.commutes ((constInCenter g₀)⁻¹) a

private theorem firstWJ₁ : SemiconjBy firstW J₁ (-J₁) :=
  SemiconjBy.mul_left (firstC_commutes (-J₁)) (negI₁J₁.mul_left I₂_J₁_commute)

private theorem firstWJ₂ : SemiconjBy firstW J₂ (-J₂) :=
  SemiconjBy.mul_left (firstC_commutes (-J₂))
    (SemiconjBy.mul_left I₁_J₂_commute.neg_right negI₂J₂)

private theorem firstEmbedding_one : firstEmbedding (1 : L₁) = (1 : CD) :=
  firstEmbedding.toRingHom.map_one

private theorem firstM_eq : firstM = firstEmbedding (1 + X₁ + Y₁) := by
  simp only [firstM, map_add, firstEmbedding_one, firstEmbedding_X, firstEmbedding_Y]

private theorem firstU_sq : firstU ^ 2 = firstEmbedding liftP := by
  have h : I₁ * firstM = firstEmbedding (1 - X₁ + Y₁) * I₁ := by
    have hc := ((SemiconjBy.one_right I₁).add_right negI₁J₁).add_right I₁_J₂_commute
    simpa only [firstM, sub_eq_add_neg, map_add, map_neg, firstEmbedding_one, firstEmbedding_X,
      firstEmbedding_Y] using hc.eq
  calc
    firstU ^ 2 = firstM * (I₁ * firstM) * I₁ := by simp only [firstU, pow_two, mul_assoc]
    _ = firstM * firstEmbedding (1 - X₁ + Y₁) * (I₁ ^ 2) := by rw [h]; simp only [pow_two, mul_assoc]
    _ = firstEmbedding liftP := by
      rw [firstM_eq, I₁_square, scalarInFraction_eq, ← firstEmbedding.commutes, ← map_mul, ← map_mul]
      congr 1
      unfold liftP
      ring

private theorem firstV_sq : firstV ^ 2 = firstEmbedding liftQ := by
  have h : I₂ * firstM = firstEmbedding (1 + X₁ - Y₁) * I₂ := by
    have hc := ((SemiconjBy.one_right I₂).add_right I₂_J₁_commute).add_right negI₂J₂
    simpa only [firstM, sub_eq_add_neg, map_add, map_neg, firstEmbedding_one, firstEmbedding_X,
      firstEmbedding_Y] using hc.eq
  calc
    firstV ^ 2 = firstM * (I₂ * firstM) * I₂ := by simp only [firstV, pow_two, mul_assoc]
    _ = firstM * firstEmbedding (1 + X₁ - Y₁) * (I₂ ^ 2) := by rw [h]; simp only [pow_two, mul_assoc]
    _ = firstEmbedding liftQ := by
      rw [firstM_eq, I₂_square, scalarInFraction_eq, ← firstEmbedding.commutes, ← map_mul, ← map_mul]
      congr 1
      unfold liftQ
      ring

private theorem firstW_sq : firstW ^ 2 = firstEmbedding liftR := by
  change (firstC * (I₁ * I₂)) ^ 2 = firstEmbedding (algebraMap CK L₁ (constInCenter z₀))
  calc
    _ = firstC ^ 2 * (I₁ * I₂) ^ 2 := (firstC_commutes (I₁ * I₂)).mul_pow 2
    _ = firstC ^ 2 * (I₁ ^ 2 * I₂ ^ 2) := by
      have hi : (I₁ * I₂) ^ 2 = I₁ ^ 2 * I₂ ^ 2 := by
        simp only [pow_two]
        calc
          _ = I₁ * (I₂ * I₁) * I₂ := by simp only [mul_assoc]
          _ = I₁ * (I₁ * I₂) * I₂ :=
            congrArg (fun a : CD => I₁ * a * I₂) I₁_I₂_commute.eq.symm
          _ = _ := by simp only [mul_assoc]
      exact congrArg (fun a : CD => firstC ^ 2 * a) hi
    _ = _ := ?_
  rw [I₁_square, I₂_square, scalarInFraction_eq, scalarInFraction_eq, firstEmbedding.commutes]
  unfold firstC
  rw [← map_mul, ← map_pow, ← map_mul]
  apply congrArg (algebraMap CK CD)
  simp only [constInCenter_eq]
  rw [f₀_eq, map_mul]
  have hg := (algebraMap ConstantBase CK).injective.ne g₀_ne_zero
  rw [map_zero] at hg
  field_simp

private theorem firstM_ne_zero : firstM ≠ 0 := by
  rw [firstM_eq, map_ne_zero_iff _ firstEmbedding_injective]
  exact firstSum_ne_zero

private theorem firstU_ne_zero : firstU ≠ 0 := by
  apply mul_ne_zero firstM_ne_zero
  intro h
  have hh := I₁_square
  rw [h, pow_two, zero_mul, scalarInFraction_eq, eq_comm] at hh
  have hz : constInCenter f₀ = 0 := (algebraMap CK CD).injective (hh.trans (map_zero (algebraMap CK CD)).symm)
  exact firstConst_ne_zero f₀_ne_zero (by
    change algebraMap CK L₁ (constInCenter f₀) = 0
    rw [hz, map_zero])

private theorem firstV_ne_zero : firstV ≠ 0 := by
  apply mul_ne_zero firstM_ne_zero
  intro h
  have hh := I₂_square
  rw [h, pow_two, zero_mul, scalarInFraction_eq, eq_comm] at hh
  have hz : constInCenter g₀ = 0 := (algebraMap CK CD).injective (hh.trans (map_zero (algebraMap CK CD)).symm)
  exact firstConst_ne_zero g₀_ne_zero (by
    change algebraMap CK L₁ (constInCenter g₀) = 0
    rw [hz, map_zero])

private theorem firstW_ne_zero : firstW ≠ 0 := by
  intro h
  have hh := firstW_sq
  rw [h, pow_two, zero_mul, eq_comm] at hh
  exact firstConst_ne_zero RatFunc.X_ne_zero
    (firstEmbedding_injective (hh.trans firstEmbedding.toRingHom.map_zero.symm))

noncomputable local instance : DivisionRing CD := crossedDivisionRing

private noncomputable def firstUnits : Bool × Bool → CDˣ
  | (true,true) => 1
  | (false,true) => Units.mk0 firstU firstU_ne_zero
  | (true,false) => Units.mk0 firstV firstV_ne_zero
  | (false,false) => Units.mk0 firstW firstW_ne_zero

private noncomputable def firstValues : Bool × Bool → L₁
  | (true,true) => 1
  | (false,true) => liftP
  | (true,false) => liftQ
  | (false,false) => liftR

theorem firstHasSquares : HasGeneratingSquares firstEmbedding := by
  apply hasGeneratingSquares_of_table firstEmbedding X₁ Y₁ x₁ y₁
    (qroot₁_sq _ _) (qroot₂_sq _ _) (qpair_algebra_gen _ _) firstBiquadratic
    firstUnits firstValues rfl
  · intro ⟨a,b⟩
    cases a <;> cases b
    · simpa only [firstUnits, Units.val_mk0, Bool.false_eq_true, if_false, map_neg,
        firstEmbedding_X] using firstWJ₁
    · simpa only [firstUnits, Units.val_mk0, Bool.false_eq_true, if_false, map_neg,
        firstEmbedding_X] using firstUJ₁
    · simpa only [firstUnits, Units.val_mk0, if_true, firstEmbedding_X] using (show SemiconjBy firstV J₁ J₁ from firstVJ₁)
    · simpa only [firstUnits, Units.val_one, if_true, firstEmbedding_X] using
        (SemiconjBy.one_left J₁)
  · intro ⟨a,b⟩
    cases a <;> cases b
    · simpa only [firstUnits, Units.val_mk0, Bool.false_eq_true, if_false, map_neg,
        firstEmbedding_Y] using firstWJ₂
    · simpa only [firstUnits, Units.val_mk0, if_true, firstEmbedding_Y] using (show SemiconjBy firstU J₂ J₂ from firstUJ₂)
    · simpa only [firstUnits, Units.val_mk0, Bool.false_eq_true, if_false, map_neg,
        firstEmbedding_Y] using firstVJ₂
    · simpa only [firstUnits, Units.val_one, if_true, firstEmbedding_Y] using
        (SemiconjBy.one_left J₂)
  · intro ⟨a,b⟩
    cases a <;> cases b
    · exact firstW_sq
    · exact firstU_sq
    · exact firstV_sq
    · simp only [firstUnits, firstValues, Units.val_one, one_pow, firstEmbedding_one]
  · apply top_unique
    rw [← firstSquaresField]
    apply IntermediateField.adjoin_le_iff.mpr
    intro v hv
    apply IntermediateField.subset_adjoin
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨(false,true), rfl⟩
    · exact ⟨(true,false), rfl⟩
    · exact ⟨(false,false), rfl⟩

end MO405524

end

section -- EllipticTranscendental

namespace MO405524
open scoped IntermediateField.algebraAdjoinAdjoin

theorem ellipticConstInSimpleAdjoin
    {F L : Type*} [Field F] [CharZero F] [Field L] [Algebra F L]
    (t : L) (ht : Transcendental F t)
    (z s : IntermediateField.adjoin F ({t} : Set L))
    (he : s ^ 2 = z ^ 3 - z) :
    ∃ a b : F, algebraMap F _ a = z ∧ algebraMap F _ b = s := by
  let e := RatFunc.algEquivOfTranscendental t ht
  have he' : e.symm s ^ 2 = e.symm z ^ 3 - e.symm z := by
    rw [← map_pow, ← map_pow, ← map_sub, he]
  obtain ⟨a,b,ha,hb⟩ := ellipticRatFuncConst _ _ he'
  refine ⟨a,b,e.symm.injective ?_,e.symm.injective ?_⟩
  · rw [e.symm.commutes]
    exact ha
  · rw [e.symm.commutes]
    exact hb

theorem ellipticConstInFiniteAdjoin
    {F L ι : Type*} [Field F] [CharZero F] [Field L] [Algebra F L]
    (x : ι → L) (hx : AlgebraicIndependent F x) (I : Finset ι)
    (z s : L)
    (hz : z ∈ IntermediateField.adjoin F (x '' (↑I : Set ι)))
    (hs : s ∈ IntermediateField.adjoin F (x '' (↑I : Set ι)))
    (he : s ^ 2 = z ^ 3 - z) :
    ∃ a b : F, algebraMap F L a = z ∧ algebraMap F L b = s := by
  classical
  induction I using Finset.induction_on generalizing z s with
  | empty =>
    simp only [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty] at hz hs
    obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp hz
    obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp hs
    exact ⟨a,b,ha,hb⟩
  | insert i I hi ih =>
    let B := IntermediateField.adjoin F (x '' (↑I : Set ι))
    let C := IntermediateField.adjoin B ({x i} : Set L)
    have hC : C.restrictScalars F = IntermediateField.adjoin F (x '' (↑(insert i I) : Set ι)) := by
      dsimp [B,C]
      rw [IntermediateField.adjoin_adjoin_left, Finset.coe_insert, Set.image_insert_eq,
        Set.union_comm, Set.singleton_union]
    have hz' : z ∈ C := by rw [← hC] at hz; exact hz
    have hs' : s ∈ C := by rw [← hC] at hs; exact hs
    let zz : C := ⟨z,hz'⟩
    let ss : C := ⟨s,hs'⟩
    have he' : ss ^ 2 = zz ^ 3 - zz := Subtype.ext he
    have hti : Transcendental B (x i) :=
      (hx.transcendental_adjoin (show i ∉ (↑I : Set ι) from hi)).extendScalars B
    obtain ⟨a,b,ha,hb⟩ := ellipticConstInSimpleAdjoin (x i) hti zz ss he'
    have za : (a : L) = z := congrArg (fun r : C => (r : L)) ha
    have sb : (b : L) = s := congrArg (fun r : C => (r : L)) hb
    exact ih z s (za ▸ a.property) (sb ▸ b.property) he

theorem ellipticConstInMvFraction
    {F ι : Type*} [Field F] [CharZero F] [Fintype ι]
    (z s : FractionRing (MvPolynomial ι F)) (he : s ^ 2 = z ^ 3 - z) :
    ∃ a b : F, algebraMap F _ a = z ∧ algebraMap F _ b = s := by
  classical
  let P := MvPolynomial ι F
  let L := FractionRing P
  let x : ι → L := fun i => algebraMap P L (MvPolynomial.X i)
  have hind : AlgebraicIndependent F x :=
    (MvPolynomial.algebraicIndependent_X ι F).map'
      (f := IsScalarTower.toAlgHom F P L) (IsFractionRing.injective P L)
  let E := IntermediateField.adjoin F (x '' (↑(Finset.univ : Finset ι) : Set ι))
  have hxmem (i : ι) : x i ∈ E :=
    IntermediateField.subset_adjoin F _ ⟨i, Finset.mem_univ i, rfl⟩
  have hp (p : P) : algebraMap P L p ∈ E := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      change algebraMap P L (algebraMap F P c) ∈ E
      rw [← IsScalarTower.algebraMap_apply F P L]
      exact E.algebraMap_mem c
    | add p q hp hq =>
      rw [map_add]
      exact E.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact E.mul_mem hp (hxmem i)
  have helem (w : L) : w ∈ E := by
    obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective P w
    exact E.div_mem (hp p) (hp q)
  exact ellipticConstInFiniteAdjoin x hind Finset.univ z s (helem z) (helem s) he

theorem notMvRationalOfElliptic
    {F L ι : Type*} [Field F] [CharZero F] [Fintype ι] [Field L] [Algebra F L]
    (z s : L) (hz : Transcendental F z) (he : s ^ 2 = z ^ 3 - z) :
    ¬ Nonempty (FractionRing (MvPolynomial ι F) ≃ₐ[F] L) := by
  rintro ⟨e⟩
  have h' : e.symm s ^ 2 = e.symm z ^ 3 - e.symm z := by
    rw [← map_pow, ← map_pow, ← map_sub, he]
  obtain ⟨a,_,ha,_⟩ := ellipticConstInMvFraction _ _ h'
  have ha' : algebraMap F L a = z := by
    apply e.symm.injective
    rw [e.symm.commutes]
    exact ha
  rw [← ha'] at hz
  exact hz (isAlgebraic_algebraMap a)


end MO405524

end

section -- EllipticObstruction

namespace MO405524

theorem constantsZ_transcendental : Transcendental ℂ (baseToConstants z₀) := by
  change Transcendental ℂ (algebraMap ConstantBase SecondConstantQuadratic z₀)
  apply (transcendental_algebraMap_iff (R := ℂ) baseToConstants.injective).mpr
  exact RatFunc.transcendental_X

theorem constantsEllipticEquation :
    firstRoot ^ 2 = (baseToConstants z₀) ^ 3 - baseToConstants z₀ := by
  calc
    _ = baseToConstants f₀ := firstRootSquare
    _ = baseToConstants (z₀ ^ 3 - z₀) := rfl
    _ = _ := by rw [map_sub, map_pow]

theorem notRationalWhenContainsConstants {L : Type*} [Field L] [Algebra ℂ L]
    (ι : SecondConstantQuadratic →ₐ[ℂ] L) :
    ¬ Nonempty (FractionRing (MvPolynomial (Fin 3) ℂ) ≃ₐ[ℂ] L) := by
  let z := baseToConstants z₀
  have ht : Transcendental ℂ (ι z) :=
    fun h => constantsZ_transcendental ((isAlgebraic_algHom_iff ι ι.injective).mp h)
  have he := congrArg ι constantsEllipticEquation
  exact notMvRationalOfElliptic (ι z) (ι firstRoot) ht (by simpa only [map_sub, map_pow] using he)


end MO405524

end

section -- SecondObstruction

namespace MO405524
open OMA.S_mo_405524
open scoped QuadraticAlgebra

noncomputable def secondConstFirst :
    FirstConstantQuadratic →ₐ[ConstantBase] L₂ :=
  QuadraticAlgebra.lift ⟨X₂, by
    rw [zero_smul, add_zero, ← pow_two, qroot₁_sq]
    change algebraMap CK L₂ (constInCenter f₀) = f₀ • (1 : L₂)
    calc
      _ = algebraMap CK L₂ (algebraMap ConstantBase CK f₀) :=
        congrArg (algebraMap CK L₂) (constInCenter_eq f₀)
      _ = _ := by rw [← IsScalarTower.algebraMap_apply ConstantBase CK,
        Algebra.algebraMap_eq_smul_one]⟩

noncomputable instance : Algebra FirstConstantQuadratic L₂ := secondConstFirst.toRingHom.toAlgebra

instance : IsScalarTower ConstantBase FirstConstantQuadratic L₂ :=
  IsScalarTower.of_algebraMap_eq (R := ConstantBase) (S := FirstConstantQuadratic) (A := L₂)
    (fun a => (secondConstFirst.commutes a).symm)

instance : IsScalarTower ℂ FirstConstantQuadratic L₂ :=
  IsScalarTower.of_algebraMap_eq (R := ℂ) (S := FirstConstantQuadratic) (A := L₂) (fun a => by
    rw [IsScalarTower.algebraMap_apply ℂ ConstantBase FirstConstantQuadratic,
      ← IsScalarTower.algebraMap_apply ConstantBase FirstConstantQuadratic L₂,
      ← IsScalarTower.algebraMap_apply ℂ ConstantBase L₂])

noncomputable def secondConstants : SecondConstantQuadratic →ₐ[ℂ] L₂ :=
  let f : SecondConstantQuadratic →ₐ[FirstConstantQuadratic] L₂ :=
    QuadraticAlgebra.lift ⟨Y₂, by
      rw [zero_smul, add_zero, ← pow_two, qroot₂_sq]
      change algebraMap CK L₂ (constInCenter g₀) =
        (algebraMap ConstantBase FirstConstantQuadratic g₀) • (1 : L₂)
      calc
        _ = algebraMap CK L₂ (algebraMap ConstantBase CK g₀) :=
          congrArg (algebraMap CK L₂) (constInCenter_eq g₀)
        _ = _ := by rw [← IsScalarTower.algebraMap_apply ConstantBase CK,
          IsScalarTower.algebraMap_apply ConstantBase FirstConstantQuadratic L₂,
          Algebra.algebraMap_eq_smul_one]⟩
  f.restrictScalars ℂ

theorem secondNonrational : ¬ Nonempty (RationalFunctionField3 ≃ₐ[ℂ] L₂) :=
  notRationalWhenContainsConstants secondConstants


end MO405524

end

section -- RationalCenter

namespace MO405524

theorem fractionRing_of_localizedDomain
    {R A K : Type*} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    [Field K] (S : Submonoid R) (hS : S ≤ nonZeroDivisors R)
    [Algebra R A] [IsLocalization S A] [Algebra A K] [IsFractionRing A K]
    [Algebra R K] [IsScalarTower R A K] :
    IsFractionRing R K := by
  have injA : Function.Injective (algebraMap R A) := IsLocalization.injective A hS
  have injKA := IsFractionRing.injective A K
  have injK : Function.Injective (algebraMap R K) := by
    simpa only [IsScalarTower.algebraMap_eq R A K, RingHom.coe_comp] using injKA.comp injA
  let _ : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr injK
  have writeFraction (a : A) :
      ∃ p q : R, algebraMap A K a = algebraMap R K p / algebraMap R K q := by
    obtain ⟨p,q,rfl⟩ := IsLocalization.exists_mk'_eq S a
    have hq : (algebraMap R K) (q:R) ≠ 0 :=
      (map_ne_zero_iff _ injK).mpr (nonZeroDivisors.ne_zero (hS q.property))
    refine ⟨p,q,(eq_div_iff hq).mpr ?_⟩
    rw [IsScalarTower.algebraMap_apply R A K, ← map_mul, IsLocalization.mk'_spec,
      ← IsScalarTower.algebraMap_apply R A K]
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A z
  obtain ⟨p,q,ha⟩ := writeFraction a
  obtain ⟨r,s,hb⟩ := writeFraction b
  exact ⟨p*s,q*r, by rw [ha,hb,map_mul,map_mul,div_div_div_eq]⟩

private noncomputable def finTwoExponentEquiv : (Fin 2 →₀ ℕ) ≃+ Lex (ℕ × ℕ) where
  toFun a := toLex (a 0,a 1)
  invFun a := Finsupp.equivFunOnFinite.symm ![(ofLex a).1,(ofLex a).2]
  left_inv a := by
    ext i
    fin_cases i <;> rfl
  right_inv a := by rfl
  map_add' _ _ := rfl

noncomputable def centerPolynomialEquiv :
    MvPolynomial (Fin 2) ConstantBase ≃ₐ[ConstantBase] IntegralCenter :=
  (AddMonoidAlgebra.toMultiplicativeAlgEquiv ConstantBase ConstantBase (Fin 2 →₀ ℕ)).trans
    (MonoidAlgebra.domCongr ConstantBase ConstantBase finTwoExponentEquiv.toMultiplicative)

abbrev SmallPolynomial := MvPolynomial (Fin 2) (Polynomial ℂ)
abbrev EnlargedPolynomial := MvPolynomial (Fin 2) ConstantBase

noncomputable def smallPolynomialEquiv :
    MvPolynomial (Fin 3) ℂ ≃ₐ[ℂ] SmallPolynomial :=
  (MvPolynomial.renameEquiv ℂ (@finSumFinEquiv 2 1).symm).trans
    ((MvPolynomial.sumAlgEquiv ℂ (Fin 2) (Fin 1)).trans
      (MvPolynomial.mapAlgEquiv (Fin 2) (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1))))

noncomputable instance : Algebra SmallPolynomial EnlargedPolynomial :=
  MvPolynomial.algebraMvPolynomial

instance : IsScalarTower ℂ SmallPolynomial EnlargedPolynomial := by
  apply IsScalarTower.of_algebraMap_eq (R := ℂ) (S := SmallPolynomial) (A := EnlargedPolynomial)
  intro c
  change _ = MvPolynomial.map (algebraMap (Polynomial ℂ) ConstantBase)
    (MvPolynomial.C (algebraMap ℂ (Polynomial ℂ) c))
  rw [MvPolynomial.map_C]
  rfl


instance : IsFractionRing SmallPolynomial (FractionRing EnlargedPolynomial) := by
  let S := (nonZeroDivisors (Polynomial ℂ)).map (MvPolynomial.C (σ := Fin 2))
  have hS : S ≤ nonZeroDivisors SmallPolynomial := by
    rintro _ ⟨p,hp,rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (MvPolynomial.C_ne_zero.mpr (nonZeroDivisors.ne_zero hp))
  exact fractionRing_of_localizedDomain (A := EnlargedPolynomial) S hS

noncomputable def candidateCenterEquiv :
    FractionRing (MvPolynomial (Fin 3) ℂ) ≃ₐ[ℂ] CandidateCenterField :=
  (IsFractionRing.algEquivOfAlgEquiv smallPolynomialEquiv).trans <|
    ((IsLocalization.algEquiv (nonZeroDivisors SmallPolynomial)
      (FractionRing SmallPolynomial) (FractionRing EnlargedPolynomial)).restrictScalars ℂ).trans <|
    (IsFractionRing.algEquivOfAlgEquiv centerPolynomialEquiv).restrictScalars ℂ



end MO405524

end

section -- GeneratingSquares

open OMA.S_mo_405524

theorem threeSquareGenerators
    {K L D : Type} [Field K] [Field L] [DivisionRing D]
    [Algebra K L] [Algebra K D] [Algebra ℂ L] (ι : L →ₐ[K] D)
    (hbi : IsBiquadratic K L) (h : HasGeneratingSquares ι) :
    ∃ a : Fin 3 → L, IntermediateField.adjoin ℂ (Set.range a) = ⊤ := by
  classical
  let : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by rw [hbi.2.1]; decide)
  let : IsGalois K L := hbi.1
  let : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  have hcard : Fintype.card (L ≃ₐ[K] L) = 4 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hbi.2.1]
  rcases h with ⟨u, b, hu, _, hs, hb⟩
  have hbOne : b 1 = 1 := ι.injective (by simpa [hu] using (hs 1).symm)
  let nontrivial := (Finset.univ : Finset (L ≃ₐ[K] L)).erase 1
  have hn : nontrivial.card = 3 := by
    simp [nontrivial, hcard]
  let e : (↥nontrivial) ≃ Fin 3 := Fintype.equivFinOfCardEq (by simpa using hn)
  let a : Fin 3 → L := fun i => b (e.symm i : ↥nontrivial)
  refine ⟨a, top_unique ?_⟩
  rw [← hb, IntermediateField.adjoin_le_iff]
  rintro _ ⟨g, rfl⟩
  by_cases hg : g = 1
  · change b g ∈ IntermediateField.adjoin ℂ (Set.range a)
    rw [hg, hbOne]
    exact (IntermediateField.adjoin ℂ (Set.range a)).one_mem
  · have hm : g ∈ nontrivial := by simp [nontrivial, hg]
    apply IntermediateField.subset_adjoin ℂ
    exact ⟨e ⟨g, hm⟩, by simp [a]⟩


/-- A generating system of squares forces the maximal field to be rational over the
constant field, under the registered transcendence-degree-three hypotheses. -/
theorem rational_of_generatingSquares
    {K L D : Type} [Field K] [Field L] [DivisionRing D]
    [Algebra ℂ K] [Algebra RationalFunctionField3 K]
    [IsScalarTower ℂ RationalFunctionField3 K]
    [FiniteDimensional RationalFunctionField3 K]
    [Algebra K L] [Algebra K D] [Algebra ℂ L] [IsScalarTower ℂ K L]
    (ι : L →ₐ[K] D)
    (hbi : IsBiquadratic K L) (h : HasGeneratingSquares ι) :
    Nonempty (RationalFunctionField3 ≃ₐ[ℂ] L) := by
  classical
  let : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by rw [hbi.2.1]; decide)
  have hf : Algebra.trdeg ℂ RationalFunctionField3 = 3 := by
    let P := MvPolynomial (Fin 3) ℂ
    have halg : Algebra.IsAlgebraic P RationalFunctionField3 :=
      IsLocalization.isAlgebraic RationalFunctionField3 (nonZeroDivisors P)
    rw [← trdeg_add_eq (A := RationalFunctionField3) ℂ P, trdeg_eq_zero_iff.2 halg, add_zero]
    simp [P, MvPolynomial.trdeg_of_isDomain]
  have hK : Algebra.trdeg RationalFunctionField3 K = 0 :=
    trdeg_eq_zero_iff.2 (by infer_instance)
  have hL : Algebra.trdeg K L = 0 :=
    trdeg_eq_zero_iff.2 (by infer_instance)
  have hk : Algebra.trdeg ℂ K = 3 := by
    rwa [← trdeg_add_eq (A := K) ℂ RationalFunctionField3, hK, add_zero]
  have hl : Algebra.trdeg ℂ L = 3 := by
    rwa [← trdeg_add_eq (A := L) ℂ K, hL, add_zero]
  obtain ⟨a, ha⟩ := threeSquareGenerators ι hbi h
  let : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range a)) L :=
    (IntermediateField.isAlgebraic_adjoin_iff_top (S := L)).1 (ha ▸ inferInstance)
  have hbase : IsTranscendenceBasis ℂ a :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ a (by simp [hl])
  exact ⟨hbase.1.aevalEquivField.trans ((IntermediateField.equivOfEq ha).trans IntermediateField.topEquiv)⟩


/-- A central division algebra with both a generating presentation and a nonrational
biquadratic maximal subfield would refute the exact registered assertion. -/
theorem registered_disproof_of_nonrational_target
    {K L L₀ D : Type} [Field K] [Field L] [Field L₀] [DivisionRing D]
    [Algebra ℂ K] [Algebra RationalFunctionField3 K]
    [IsScalarTower ℂ RationalFunctionField3 K]
    [FiniteDimensional RationalFunctionField3 K]
    [Algebra K L] [Algebra K L₀] [Algebra K D] [Algebra ℂ L] [Algebra ℂ L₀]
    [IsScalarTower ℂ K L] [IsScalarTower ℂ K L₀]
    (ι : L →ₐ[K] D) (ι₀ : L₀ →ₐ[K] D)
    (hsize : Module.finrank K D = 16)
    (hcenter : ∀ x : D, (∀ y : D, x * y = y * x) → ∃ k : K, algebraMap K D k = x)
    (hbi : IsBiquadratic K L) (hbi₀ : IsBiquadratic K L₀)
    (hs : HasGeneratingSquares ι)
    (hnon : ¬ Nonempty (RationalFunctionField3 ≃ₐ[ℂ] L₀)) :
    ¬ (type_of% @OMA.S_mo_405524.main) := by
  intro hmain
  exact hnon (rational_of_generatingSquares ι₀ hbi₀
    (hmain K L L₀ D ι ι₀ hsize hcenter hbi hbi₀ hs))

end

section -- ExactRootTail

namespace MO405524
open OMA.S_mo_405524

noncomputable local instance : DivisionRing CD := crossedDivisionRing

theorem registeredRootDisproof : ¬ (type_of% @OMA.S_mo_405524.main) := by
  let e := candidateCenterEquiv
  let _ : Algebra RationalFunctionField3 CK := e.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ RationalFunctionField3 CK :=
    IsScalarTower.of_algebraMap_eq (fun c => (e.commutes c).symm)
  let _ : FiniteDimensional RationalFunctionField3 CK :=
    Module.Finite.of_surjective (Algebra.ofId RationalFunctionField3 CK).toLinearMap e.surjective
  have center : ∀ x : CD, (∀ y : CD, x * y = y * x) → ∃ c : CK, algebraMap CK CD c = x := by
    intro x h
    obtain ⟨c,hc⟩ := crossedCenterIsScalar x (fun y => (h y).symm)
    exact ⟨c,(scalarInFraction_eq c).symm.trans hc⟩
  exact registered_disproof_of_nonrational_target firstEmbedding secondEmbedding
    crossedFinrank center firstBiquadratic secondBiquadratic firstHasSquares secondNonrational

end MO405524

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405524.main) :=
  MO405524.registeredRootDisproof

end
