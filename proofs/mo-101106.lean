import OMAStatements.S_mo_101106
import Mathlib

-- The quadratic function field and its Galois group. The coordinate relation
-- follows from the same coordinate-ring basis calculation as in the supplied statement.
open OMA.S_mo_101106
open scoped Polynomial
noncomputable section
namespace ST
variable {F : Type} [Field F] [Fintype F]

open WeierstrassCurve Polynomial
theorem neTwo (hodd : Nat.Coprime 2 (Fintype.card F)) : (2 : F) ≠ 0 := by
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

theorem fieldSq (a : F) : coordU a ^ 2 = algebraMap (RatFunc F) (curve a).toAffine.FunctionField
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

theorem deg (a : F) : Module.finrank (RatFunc F) (curve a).toAffine.FunctionField = 2 := by
  let A := (curve a).toAffine.CoordinateRing
  let M := (curve a).toAffine.FunctionField
  haveI : IsScalarTower F[X] (RatFunc F) M := by
    apply IsScalarTower.of_algebraMap_eq
    intro q
    change _ = ratFuncToFunctionField a _
    unfold ratFuncToFunctionField
    rw [IsFractionRing.lift_algebraMap];rfl
  rw [IsFractionRing.finrank_eq F[X] (RatFunc F) A M,
    Module.finrank_eq_card_basis (Affine.CoordinateRing.basis (curve a).toAffine)]
  simp

theorem galois (a : F) (h2 : (2:F) ≠ 0) :
    IsGalois (RatFunc F) (curve a).toAffine.FunctionField := by
  let M := (curve a).toAffine.FunctionField
  haveI : Algebra.IsQuadraticExtension (RatFunc F) M := ⟨deg a⟩
  haveI : Algebra.IsSeparable (RatFunc F) M := by
    constructor
    intro x
    have hx := IsIntegral.of_finite (RatFunc F) x
    apply (separable_iff_derivative_ne_zero (minpoly.irreducible hx)).mpr
    have hn : (minpoly (RatFunc F) x).natDegree ≤ 2 :=
      (minpoly.natDegree_le (A:=RatFunc F) x).trans_eq (deg a)
    have hp := minpoly.natDegree_pos hx
    have h2' : (2:RatFunc F) ≠ 0 := by
      intro hh;apply h2;apply (algebraMap F (RatFunc F)).injective;rw [map_ofNat,map_zero,hh]
    intro h
    have h1 := congrArg (fun y : (RatFunc F)[X] => y.coeff ((minpoly (RatFunc F) x).natDegree - 1)) h
    rw [coeff_derivative,Nat.sub_add_cancel hp,coeff_zero,(minpoly.monic hx).coeff_natDegree] at h1
    rcases show (minpoly (RatFunc F) x).natDegree = 1 ∨ (minpoly (RatFunc F) x).natDegree = 2 by omega with he|he <;> simp [he,one_add_one_eq_two,h2'] at h1
  infer_instance
end ST
end

open OMA.S_mo_101106
open scoped Polynomial
noncomputable section
namespace ST
variable {F : Type} [Field F] [Fintype F]

open WeierstrassCurve Polynomial
theorem sf {a : F} (ha : a ≠ 0) (h2 : (2:F) ≠ 0) : Squarefree (curvePoly a) := by
  rw [show curvePoly a = X * (X ^ 2 - C a) by unfold curvePoly;ring]
  refine (separable_X.mul ((X_pow_sub_C_separable_iff (n:=2) (by decide) ha).mpr (by simpa using h2)) ?_).squarefree
  refine ⟨C a⁻¹ * X,-C a⁻¹,?_⟩
  calc
    _ = C a⁻¹ * C a := by ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ ha,map_one]

theorem degree3 (a : F) : (curvePoly a).natDegree = 3 := by
  unfold curvePoly
  rw [natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
  exact (natDegree_mul_le.trans_lt (by simp))

theorem elliptic {a : F} (ha : a ≠ 0) (h2 : (2:F) ≠ 0) : (curve a).IsElliptic := by
  rw [isElliptic_iff,isUnit_iff_ne_zero]
  have e : (curve a).Δ = (2:F)^6 * a^3 := by
    simp [WeierstrassCurve.Δ,b₂,b₄,b₆,b₈,curve];ring
  rw [e];exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ ha)

open Classical in
theorem fix (a : F) (P : (curve a).toAffine.Point) :
    (1 - frobEnd F a) (Affine.Point.baseChange F (AlgebraicClosure F) P) = 0 := by
  rw [LinearMap.sub_apply,Module.End.one_apply]
  rw [sub_eq_zero]
  exact (Affine.Point.map_baseChange (W':=(curve a).toAffine) (qFrobenius F) P).symm

open Classical in
theorem signAct (a : F) (hodd : Nat.Coprime 2 (Fintype.card F))
    (g : (curve a).toAffine.FunctionField ≃ₐ[RatFunc F] (curve a).toAffine.FunctionField)
    (P : ((curve a).toAffine.baseChange (AlgebraicClosure F)).Point) :
    galoisMonoidHom F a hodd g P = if g (coordU a) = coordU a then P else -P := by
  change (if g (coordU a) = coordU a then (1:ℤ) else -1) • P = _
  split <;> simp


end ST
end

-- The group ring acts by scalars. A geometric point of order two is moved by Frobenius.
open OMA.S_mo_101106
open scoped Polynomial
noncomputable section
namespace ST
variable {F : Type} [Field F] [Fintype F]

open WeierstrassCurve WeierstrassCurve.Affine
open Classical

theorem scalar (a : F) (hodd : Nat.Coprime 2 (Fintype.card F))
    (P : ((curve a).toAffine.baseChange (AlgebraicClosure F)).Point)
    (r : MonoidAlgebra ℤ ((curve a).toAffine.FunctionField ≃ₐ[RatFunc F] (curve a).toAffine.FunctionField)) :
    ∃ z : ℤ, galoisRingHom F a hodd r P = z • P := by
  induction r using MonoidAlgebra.induction_on with
  | of g =>
    rw [galoisRingHom, MonoidAlgebra.lift_of]
    exact ⟨galoisSignHom F a hodd g,rfl⟩
  | add x y hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨u+v,by rw [map_add,LinearMap.add_apply,hu,hv,add_zsmul]⟩
  | smul c x hx =>
    obtain ⟨u,hu⟩ := hx
    exact ⟨c*u,by rw [map_smul,LinearMap.smul_apply,hu,mul_smul]⟩

theorem moved {a : F} (ha : ¬IsSquare a) (hchar : ringChar F ≠ 2)
    (hodd : Nat.Coprime 2 (Fintype.card F))
    {x : AlgebraicClosure F} (hx : x^2 = algebraMap F (AlgebraicClosure F) a) :
    qFrobenius F x ≠ x := by
  have hne : a ≠ 0 := by rintro rfl;exact ha ⟨0,by simp⟩
  have h0 : x ≠ 0 := by
    rintro rfl;apply hne;apply (algebraMap F (AlgebraicClosure F)).injective;rw [←hx,map_zero,zero_pow (by decide : 2 ≠ 0)]
  intro hf
  change x ^ Fintype.card F = x at hf
  have hq := Nat.odd_iff.mp hodd.odd_of_left
  have e : Fintype.card F = 2 * (Fintype.card F / 2) + 1 := by omega
  rw [e,pow_succ,pow_mul,hx,← map_pow] at hf
  apply ha
  apply (FiniteField.isSquare_iff hchar hne).mpr
  apply (algebraMap F (AlgebraicClosure F)).injective
  rw [map_one]
  exact mul_right_cancel₀ h0 (hf.trans (one_mul x).symm)

set_option maxHeartbeats 650000 in
theorem noideal {a : F} (ha : ¬IsSquare a) (hchar : ringChar F ≠ 2)
    (hodd : Nat.Coprime 2 (Fintype.card F)) (he : (curve a).IsElliptic) :
    ¬ ∃ I : Ideal (MonoidAlgebra ℤ
            ((curve a).toAffine.FunctionField ≃ₐ[RatFunc F]
              (curve a).toAffine.FunctionField)),
          ∃ r ∈ I, galoisRingHom F a hodd r = 1 - frobEnd F a := by
  rintro ⟨_,r,_,hr⟩
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) a) (n:=2) (by decide)
  have hm := moved ha hchar hodd hx
  have h : ((curve a).toAffine.baseChange (AlgebraicClosure F)).Nonsingular x 0 := by
    haveI : ((curve a).toAffine.baseChange (AlgebraicClosure F)).IsElliptic := by
      change ((curve a).map (algebraMap F (AlgebraicClosure F))).IsElliptic
      infer_instance
    apply (equation_iff_nonsingular).mp
    rw [equation_iff]
    simp [curve,WeierstrassCurve.baseChange,WeierstrassCurve.map,pow_succ x 2,hx]
  let P := Point.some x 0 h
  have hn : -P = P := by
    unfold P
    rw [Point.neg_some]
    have hh : ((curve a).toAffine.baseChange (AlgebraicClosure F)).negY x 0 = 0 := by
      simp [negY,curve,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    simp only [hh]
  have h2 : (2:ℤ) • P = 0 := by rw [two_zsmul];exact neg_eq_iff_add_eq_zero.mp hn
  obtain ⟨z,hz⟩ := scalar a hodd P r
  rw [hr,LinearMap.sub_apply,Module.End.one_apply] at hz
  have heq : frobEnd F a P = (1-z) • P := by rw [sub_smul,one_zsmul,←hz,sub_sub_cancel]
  obtain ⟨k,hk|hk⟩ := Int.even_or_odd' (1-z)
  · rw [hk,mul_comm,mul_smul,h2,zsmul_zero] at heq
    exact Point.some_ne_zero _ heq
  · rw [hk,add_zsmul,mul_comm,mul_smul,h2,zsmul_zero,zero_add,one_zsmul] at heq
    exact hm (Point.some.inj heq).1

end ST
end

open OMA.S_mo_101106 ST
open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_101106.main := by
  intro F inst hF hodd
  have h2 := neTwo hodd
  have hchar : ringChar F ≠ 2 := by
    intro eq
    have hh := CharP.cast_eq_zero F (ringChar F)
    rw [eq] at hh
    exact h2 (by simpa using hh)
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare hchar
  have hne : a ≠ 0 := by rintro rfl;exact ha ⟨0,by simp⟩
  have he := elliptic hne h2
  have hg := galois a h2
  have hq := Nat.odd_iff.mp hodd.odd_of_left
  have hr := deg a
  have hquad : Algebra.IsQuadraticExtension (RatFunc F) (curve a).toAffine.FunctionField := ⟨hr⟩
  refine ⟨a, by omega, sf hne h2, degree3 a, ?_, he, fieldSq a, hr, hg, ?_, ST.fix a,
    fun g x y h => signAct a hodd g _, noideal ha hchar hodd he⟩
  · rw [degree3];decide
  · exact (IsGalois.card_aut_eq_finrank _ _).trans hr
