import Mathlib

/-!
# On Stickelberger's Theorem over function fields

Source: https://mathoverflow.net/questions/101106

Let `K = F_q(t)` and `M = K(u)` with `u^m = f(t)`, where `f in F_q[t]` is square-free,
`(m, q) = 1`, and `m | (q - 1)` so that `F_q` contains the `m`-th roots of unity and
`M / K` is Galois. Let `J` be the Jacobian of the smooth projective curve `C : u^m = f(t)`
and `Fr` its `q`-Frobenius endomorphism.

The question asks whether one can define an explicit ideal `I` in `Z[Gal(M/K)]` such that
`1 - Fr` lies in the image of `I` in `End(J)`.

We prove that this is impossible in general: for every finite field `F` of odd cardinality `q`
(taking `m = 2`, so `gcd(2, q) = 1` and `2 | q - 1`), choosing any non-square `a in F` gives a
square-free cubic `f(t) = t^3 - a t` with `gcd(2, deg f) = 1` such that `E : u^2 = t^3 - a t`
is an elliptic curve (equal to its own Jacobian `J`), `M = F(E)` is a degree-2 Galois extension
of `K = F(t)` with `u^2 = f(t)`, `1 - Fr` annihilates `J(F)`, and `1 - Fr` does not lie in the
image of `Z[Gal(M/K)]` (hence of any ideal `I` of `Z[Gal(M/K)]`) inside `End(J(Fbar))`.
-/

namespace OMA.S_mo_101106

open scoped Polynomial

/-- The defining cubic polynomial `f(t) = t^3 - a * t` over `F`. -/
noncomputable def curvePoly {F : Type} [Field F] (a : F) : Polynomial F :=
  Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X

/-- The elliptic curve `u^2 = t^3 - a * t` in Weierstrass form over `F`. -/
noncomputable def curve {F : Type} [Field F] (a : F) : WeierstrassCurve F :=
  ⟨0, 0, 0, -a, 0⟩

/-- Canonical embedding of `K = F(t)` into the function field `M` of `u^2 = t^3 - a * t`. -/
noncomputable def ratFuncToFunctionField {F : Type} [Field F] (a : F) :
    RatFunc F →+* (curve a).toAffine.FunctionField :=
  IsFractionRing.lift (A := Polynomial F) (K := RatFunc F)
    (g := (algebraMap (curve a).toAffine.CoordinateRing (curve a).toAffine.FunctionField).comp
      (algebraMap (Polynomial F) (curve a).toAffine.CoordinateRing))
    ((IsFractionRing.injective (curve a).toAffine.CoordinateRing
      (curve a).toAffine.FunctionField).comp fun p q hpq => by
      have hpq' : algebraMap (Polynomial F) (curve a).toAffine.CoordinateRing p =
          algebraMap (Polynomial F) (curve a).toAffine.CoordinateRing q := hpq
      have h0 : (p - q) • (1 : (curve a).toAffine.CoordinateRing) +
          (0 : Polynomial F) • WeierstrassCurve.Affine.CoordinateRing.mk (curve a).toAffine
            (Polynomial.X : Polynomial (Polynomial F)) = 0 := by
        rw [zero_smul, add_zero, sub_smul, Algebra.smul_def, Algebra.smul_def, mul_one, mul_one,
          hpq', sub_self]
      exact sub_eq_zero.mp (WeierstrassCurve.Affine.CoordinateRing.smul_basis_eq_zero h0).1)

/-- The `RatFunc F`-algebra structure on the function field `M` of `u^2 = t^3 - a * t`. -/
noncomputable instance ratFuncAlgebra {F : Type} [Field F] (a : F) :
    Algebra (RatFunc F) (curve a).toAffine.FunctionField :=
  (ratFuncToFunctionField a).toAlgebra

/-- The coordinate function `u` in `M = K(u)` satisfying `u^2 = f(t)`. -/
noncomputable def coordU {F : Type} [Field F] (a : F) : (curve a).toAffine.FunctionField :=
  algebraMap (curve a).toAffine.CoordinateRing (curve a).toAffine.FunctionField
    (WeierstrassCurve.Affine.CoordinateRing.mk (curve a).toAffine
      (Polynomial.X : Polynomial (Polynomial F)))

/-- The sign character `Gal(M/K) ->* Z` recording `g(u) = ± u`. -/
noncomputable def galoisSignHom (F : Type) [Field F] [Fintype F] (a : F)
    (hodd : Nat.Coprime 2 (Fintype.card F)) :
    ((curve a).toAffine.FunctionField ≃ₐ[RatFunc F] (curve a).toAffine.FunctionField) →* ℤ where
  toFun g := if g (coordU a) = coordU a then 1 else -1
  map_one' := by simp
  map_mul' g₁ g₂ := by
    have h2F : (2 : F) ≠ 0 := by
      intro h2
      rcases FiniteField.card' (K := F) with ⟨p, hpchar, n, hpprime, hcard⟩
      have hpdvd2 : p ∣ 2 := by
        have hcast : ((2 : ℕ) : F) = 0 := by simpa using h2
        exact (CharP.cast_eq_zero_iff F p 2).mp hcast
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hpprime Nat.prime_two).mp hpdvd2
      have h2dvd : 2 ∣ Fintype.card F := by
        rw [hcard, hp2]
        exact dvd_pow_self 2 (Nat.pos_iff_ne_zero.mp n.pos)
      have h2dvd1 : 2 ∣ 1 := by
        have h := Nat.dvd_gcd (dvd_refl 2) h2dvd
        rw [hodd.gcd_eq_one] at h
        exact h
      omega
    have h2M : (2 : (curve a).toAffine.FunctionField) ≠ 0 := by
      intro h2
      have h2eq : algebraMap F (curve a).toAffine.FunctionField 2 =
          algebraMap F (curve a).toAffine.FunctionField 0 := by
        rw [map_ofNat, map_zero, h2]
      exact h2F ((algebraMap F (curve a).toAffine.FunctionField).injective h2eq)
    have hu_ne : coordU a ≠ 0 := by
      intro h
      have hmk : WeierstrassCurve.Affine.CoordinateRing.mk (curve a).toAffine
          (Polynomial.X : Polynomial (Polynomial F)) = 0 :=
        IsFractionRing.injective (curve a).toAffine.CoordinateRing (curve a).toAffine.FunctionField
          (by simpa [coordU] using h)
      have h0 : (0 : Polynomial F) • (1 : (curve a).toAffine.CoordinateRing) +
          (1 : Polynomial F) • WeierstrassCurve.Affine.CoordinateRing.mk (curve a).toAffine
            (Polynomial.X : Polynomial (Polynomial F)) = 0 := by
        rw [zero_smul, zero_add, one_smul, hmk]
      exact one_ne_zero (WeierstrassCurve.Affine.CoordinateRing.smul_basis_eq_zero h0).2
    have hu_sq : coordU a ^ 2 = algebraMap (RatFunc F) (curve a).toAffine.FunctionField
        (algebraMap (Polynomial F) (RatFunc F) (curvePoly a)) := by
      have hmul := WeierstrassCurve.Affine.CoordinateRing.smul_basis_mul_Y
        (W' := (curve a).toAffine) (0 : Polynomial F) 1
      change (0 • 1 + 1 • WeierstrassCurve.Affine.CoordinateRing.mk (curve a).toAffine
            (Polynomial.X : Polynomial (Polynomial F))) *
          WeierstrassCurve.Affine.CoordinateRing.mk (curve a).toAffine
            (Polynomial.X : Polynomial (Polynomial F)) =
          (1 * (Polynomial.X ^ 3 + Polynomial.C 0 * Polynomial.X ^ 2 +
            Polynomial.C (-a) * Polynomial.X + Polynomial.C 0)) •
              (1 : (curve a).toAffine.CoordinateRing) +
          (0 - 1 * (Polynomial.C 0 * Polynomial.X + Polynomial.C 0)) •
            WeierstrassCurve.Affine.CoordinateRing.mk (curve a).toAffine
              (Polynomial.X : Polynomial (Polynomial F)) at hmul
      simp only [zero_smul, zero_add, one_smul, one_mul, map_zero, zero_mul, add_zero, sub_zero,
        map_neg, neg_mul] at hmul
      have hsq : (WeierstrassCurve.Affine.CoordinateRing.mk (curve a).toAffine
          (Polynomial.X : Polynomial (Polynomial F))) ^ 2 =
          algebraMap (Polynomial F) (curve a).toAffine.CoordinateRing (curvePoly a) := by
        rw [sq, hmul, Algebra.smul_def, mul_one, curvePoly, sub_eq_add_neg]
      change (algebraMap (curve a).toAffine.CoordinateRing
        (curve a).toAffine.FunctionField _) ^ 2 = _
      rw [← map_pow, hsq]
      have hinj : Function.Injective
          ((algebraMap (curve a).toAffine.CoordinateRing
            (curve a).toAffine.FunctionField).comp
            (algebraMap (Polynomial F) (curve a).toAffine.CoordinateRing)) :=
        (IsFractionRing.injective (curve a).toAffine.CoordinateRing
          (curve a).toAffine.FunctionField).comp fun p q hpq => by
          have hpq' : algebraMap (Polynomial F) (curve a).toAffine.CoordinateRing p =
              algebraMap (Polynomial F) (curve a).toAffine.CoordinateRing q := hpq
          have h0 : (p - q) • (1 : (curve a).toAffine.CoordinateRing) +
              (0 : Polynomial F) • WeierstrassCurve.Affine.CoordinateRing.mk (curve a).toAffine
                (Polynomial.X : Polynomial (Polynomial F)) = 0 := by
            rw [zero_smul, add_zero, sub_smul, Algebra.smul_def, Algebra.smul_def, mul_one, mul_one,
              hpq', sub_self]
          exact sub_eq_zero.mp (WeierstrassCurve.Affine.CoordinateRing.smul_basis_eq_zero h0).1
      exact (IsFractionRing.lift_algebraMap (A := Polynomial F) (K := RatFunc F)
        (g := (algebraMap (curve a).toAffine.CoordinateRing
          (curve a).toAffine.FunctionField).comp
          (algebraMap (Polynomial F) (curve a).toAffine.CoordinateRing))
        hinj (curvePoly a)).symm
    have hpm : ∀ g : (curve a).toAffine.FunctionField ≃ₐ[RatFunc F]
        (curve a).toAffine.FunctionField, g (coordU a) = coordU a ∨ g (coordU a) = -coordU a := by
      intro g
      have hsq : g (coordU a) ^ 2 = coordU a ^ 2 := by
        rw [← map_pow, hu_sq, AlgEquiv.commutes]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    have hne : -coordU a ≠ coordU a := by
      intro h
      have h2u : (2 : (curve a).toAffine.FunctionField) * coordU a = 0 := by
        rw [two_mul]
        calc coordU a + coordU a = coordU a + (-coordU a) := by rw [h]
          _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp h2u).elim h2M hu_ne
    rcases hpm g₁ with h₁ | h₁ <;> rcases hpm g₂ with h₂ | h₂
    · have h12 : (g₁ * g₂) (coordU a) = coordU a := by simp [AlgEquiv.mul_apply, h₁, h₂]
      simp [h₁, h₂, h12]
    · have h12 : (g₁ * g₂) (coordU a) = -coordU a := by simp [AlgEquiv.mul_apply, h₁, h₂]
      simp [h₁, h₂, h12, hne]
    · have h12 : (g₁ * g₂) (coordU a) = -coordU a := by simp [AlgEquiv.mul_apply, h₁, h₂]
      simp [h₁, h₂, h12, hne]
    · have h12 : (g₁ * g₂) (coordU a) = coordU a := by simp [AlgEquiv.mul_apply, h₁, h₂]
      simp [h₁, h₂, h12, hne]

open Classical in
/-- The action of `Gal(M/K)` on the geometric Jacobian `J(Fbar) = E(Fbar)`, where `g` with
`g(u) = ± u` acts by `(x, y) |-> (x, ± y)`, i.e. `± id`. -/
noncomputable def galoisMonoidHom (F : Type) [Field F] [Fintype F] (a : F)
    (hodd : Nat.Coprime 2 (Fintype.card F)) :
    ((curve a).toAffine.FunctionField ≃ₐ[RatFunc F] (curve a).toAffine.FunctionField) →*
      Module.End ℤ ((curve a).toAffine.baseChange (AlgebraicClosure F)).Point :=
  (algebraMap ℤ (Module.End ℤ
    ((curve a).toAffine.baseChange (AlgebraicClosure F)).Point)).toMonoidHom.comp
      (galoisSignHom F a hodd)

open Classical in
/-- The induced ring homomorphism `Z[Gal(M/K)] -> End(J(Fbar))`. -/
noncomputable def galoisRingHom (F : Type) [Field F] [Fintype F] (a : F)
    (hodd : Nat.Coprime 2 (Fintype.card F)) :
    MonoidAlgebra ℤ
        ((curve a).toAffine.FunctionField ≃ₐ[RatFunc F] (curve a).toAffine.FunctionField) →ₐ[ℤ]
      Module.End ℤ ((curve a).toAffine.baseChange (AlgebraicClosure F)).Point :=
  MonoidAlgebra.lift ℤ _ _ (galoisMonoidHom F a hodd)

/-- The `q`-power Frobenius `F`-algebra endomorphism `x |-> x^q` on `AlgebraicClosure F`. -/
noncomputable def qFrobenius (F : Type) [Field F] [Fintype F] :
    AlgebraicClosure F →ₐ[F] AlgebraicClosure F where
  toFun x := x ^ Fintype.card F
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow Fintype.card_ne_zero
  map_add' x y := by
    rcases FiniteField.card' (K := F) with ⟨p, hpchar, n, hpprime, hcard⟩
    have : Fact p.Prime := ⟨hpprime⟩
    have : CharP (AlgebraicClosure F) p :=
      (RingHom.charP_iff_charP (algebraMap F (AlgebraicClosure F)) p).mp hpchar
    rw [hcard]
    change iterateFrobenius (AlgebraicClosure F) p (n : ℕ) (x + y) =
      iterateFrobenius (AlgebraicClosure F) p (n : ℕ) x +
        iterateFrobenius (AlgebraicClosure F) p (n : ℕ) y
    exact map_add (iterateFrobenius (AlgebraicClosure F) p (n : ℕ)) x y
  commutes' c := by
    rw [← map_pow, FiniteField.pow_card]

open Classical in
/-- The `q`-Frobenius endomorphism `Fr` of `J(Fbar) = E(Fbar)`. -/
noncomputable def frobEnd (F : Type) [Field F] [Fintype F] (a : F) :
    Module.End ℤ ((curve a).toAffine.baseChange (AlgebraicClosure F)).Point :=
  (WeierstrassCurve.Affine.Point.map (W' := (curve a).toAffine) (qFrobenius F)).toIntLinearMap

open Classical in
theorem main :
    ∀ (F : Type) [Field F] [Fintype F] (hodd : Nat.Coprime 2 (Fintype.card F)),
      ∃ a : F,
        2 ∣ Fintype.card F - 1 ∧
        Squarefree (curvePoly a) ∧
        (curvePoly a).natDegree = 3 ∧
        Nat.Coprime 2 (curvePoly a).natDegree ∧
        (curve a).IsElliptic ∧
        coordU a ^ 2 = algebraMap (RatFunc F) (curve a).toAffine.FunctionField
          (algebraMap (Polynomial F) (RatFunc F) (curvePoly a)) ∧
        Module.finrank (RatFunc F) (curve a).toAffine.FunctionField = 2 ∧
        IsGalois (RatFunc F) (curve a).toAffine.FunctionField ∧
        Nat.card ((curve a).toAffine.FunctionField ≃ₐ[RatFunc F]
          (curve a).toAffine.FunctionField) = 2 ∧
        (∀ P : (curve a).toAffine.Point,
          (1 - frobEnd F a)
            (WeierstrassCurve.Affine.Point.baseChange F (AlgebraicClosure F) P) = 0) ∧
        (∀ g : (curve a).toAffine.FunctionField ≃ₐ[RatFunc F] (curve a).toAffine.FunctionField,
          ∀ (x y : AlgebraicClosure F)
            (h : ((curve a).toAffine.baseChange (AlgebraicClosure F)).Nonsingular x y),
            galoisMonoidHom F a hodd g (WeierstrassCurve.Affine.Point.some x y h) =
              if g (coordU a) = coordU a then
                WeierstrassCurve.Affine.Point.some x y h
              else
                -WeierstrassCurve.Affine.Point.some x y h) ∧
        ¬ ∃ I : Ideal (MonoidAlgebra ℤ
            ((curve a).toAffine.FunctionField ≃ₐ[RatFunc F]
              (curve a).toAffine.FunctionField)),
          ∃ r ∈ I, galoisRingHom F a hodd r = 1 - frobEnd F a := by
  sorry

end OMA.S_mo_101106
