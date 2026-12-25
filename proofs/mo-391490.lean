import OMAStatements.S_mo_391490
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Algebra

-- Problem: mo-391490
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- The family is the one specified in the formal statement of https://mathoverflow.net/q/391490.

open OMA.S_mo_391490 WeierstrassCurve
open scoped Polynomial

namespace FrobeniusFamily

open Polynomial (X X_ne_zero X_sub_C_ne_zero natDegree natDegree_X natDegree_X_pow natDegree_C)

lemma smoothBase (p : ℕ) [Fact p.Prime] : Algebra.Smooth (ZMod p) (BaseRing p) := by
  haveI : Algebra.Smooth (ZMod p)[X] (BaseRing p) :=
    Algebra.Smooth.of_isLocalization_Away (X * (X - 1728) : (ZMod p)[X])
  haveI : Algebra.Smooth (ZMod p) (ZMod p)[X] := {}
  exact Algebra.Smooth.comp (ZMod p) (ZMod p)[X] (BaseRing p)

lemma baseInj (p : ℕ) [Fact p.Prime] :
    Function.Injective (algebraMap (ZMod p)[X] (BaseRing p)) := by
  have hn : (X - 1728 : (ZMod p)[X]) ≠ 0 := by
    simpa only [map_ofNat] using X_sub_C_ne_zero (1728 : ZMod p)
  exact IsLocalization.injective (BaseRing p)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero X_ne_zero hn))

lemma unitParams (p : ℕ) [Fact p.Prime] :
    IsUnit (jParam p) ∧ IsUnit (jParam p - 1728) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := BaseRing p)
    (Polynomial.X * (Polynomial.X - 1728) : (ZMod p)[X])
  rw [map_mul, map_sub, map_ofNat, IsUnit.mul_iff] at h
  exact h

lemma charBase (p : ℕ) [Fact p.Prime] : CharP (BaseRing p) p :=
  charP_of_injective_ringHom (baseInj p) p

lemma charField (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (f : BaseRing p →+* K) :
    CharP K p :=
  charP_of_injective_ringHom (f.comp (algebraMap (ZMod p) (BaseRing p))).injective p

lemma distinctParams (p : ℕ) [hp : Fact p.Prime] : jParam p ≠ jParam p ^ p := by
  unfold jParam
  rw [← map_pow]
  intro h
  have hd := congrArg natDegree (baseInj p h)
  rw [natDegree_X, natDegree_X_pow] at hd
  exact hp.out.one_lt.ne hd

lemma nonconstantParam (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (a : ZMod p) :
    jParam p ^ n ≠ algebraMap (ZMod p) (BaseRing p) a := by
  unfold jParam
  rw [← map_pow, IsScalarTower.algebraMap_apply (ZMod p) (ZMod p)[X] (BaseRing p),
    Polynomial.algebraMap_eq]
  intro h
  have hd := congrArg natDegree (baseInj p h)
  rw [natDegree_X_pow, natDegree_C] at hd
  exact hn.ne' hd

lemma isoJ {R : Type} [CommRing R] {E F : WeierstrassCurve R}
    [E.IsElliptic] [F.IsElliptic] (h : IsEllipticCurveIsom E F) : E.j = F.j := by
  obtain ⟨C, rfl⟩ := h
  exact (E.variableChange_j C).symm

lemma nonconstantAfter {k R S : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R]
    {E : WeierstrassCurve R} [E.IsElliptic] {f : R →+* S} (hf : Function.Injective f)
    (h : ∀ a : k, E.j ≠ algebraMap k R a) : ¬ IsConstantAfter (k := k) f E := by
  rintro ⟨E₀, h₀, he⟩
  have hj := isoJ he
  rw [map_j, map_j, RingHom.comp_apply] at hj
  exact h E₀.j (hf hj)

-- Work over two abstract fields so that even an endomorphism can be used
-- as the algebra structure from the source field to the target field.
lemma fieldPoints {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    (E : WeierstrassCurve K) (g : K →+* L) :
    ∃ φ : E.toAffine.Point →+ (E.map g).toAffine.Point,
      Function.Injective φ ∧
      (∀ (x y : K) (h : E.toAffine.Nonsingular x y),
        ∃ h', φ (Affine.Point.some x y h) = Affine.Point.some (g x) (g y) h') ∧
      (Function.Surjective g → Function.Surjective φ) := by
  letI : Algebra K L := g.toAlgebra
  refine ⟨Affine.Point.baseChange K L (W' := E.toAffine),
    Affine.Point.map_injective (W' := E.toAffine) (Algebra.ofId K L), ?_, ?_⟩
  · intro x y h
    exact ⟨(E.toAffine.map_nonsingular g.injective x y).mpr h, rfl⟩
  · intro hg P
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y h =>
      obtain ⟨a, rfl⟩ := hg x
      obtain ⟨b, rfl⟩ := hg y
      exact ⟨Affine.Point.some a b ((E.toAffine.map_nonsingular g.injective a b).mp h), rfl⟩

lemma frobeniusPoints {R K : Type} [CommRing R] [Field K] [DecidableEq K]
    (p : ℕ) [hp : Fact p.Prime] [CharP R p] [CharP K p]
    (E : WeierstrassCurve R) (f : R →+* K) :
    ∃ φ : (E.map f).toAffine.Point →+ ((E.map (frobenius R p)).map f).toAffine.Point,
      Function.Injective φ ∧
      (∀ (x y : K) (h : (E.map f).toAffine.Nonsingular x y),
        ∃ h', φ (Affine.Point.some x y h) = Affine.Point.some (x ^ p) (y ^ p) h') ∧
      (IsAlgClosed K → Function.Surjective φ) := by
  have he : (E.map (frobenius R p)).map f = (E.map f).map (frobenius K p) := by
    rw [map_map, map_map]
    exact congrArg E.map (RingHom.ext fun x => f.map_frobenius p x)
  rw [he]
  obtain ⟨φ, hi, hc, hs⟩ := fieldPoints (E.map f) (frobenius K p)
  refine ⟨φ, hi, hc, fun hK => hs ?_⟩
  exact fun x => IsAlgClosed.exists_pow_nat_eq x hp.out.pos

end FrobeniusFamily

open FrobeniusFamily

theorem OMA.solution : type_of% @OMA.S_mo_391490.main := by
  intro p hp
  haveI : CharP (BaseRing p) p := charBase p
  haveI : Fact (IsUnit (jParam p)) := ⟨(unitParams p).1⟩
  haveI : Fact (IsUnit (jParam p - 1728)) := ⟨(unitParams p).2⟩
  let E := ofJNe0Or1728 (jParam p)
  let E' := E.map (frobenius (BaseRing p) p)
  have hj : E.j = jParam p := ofJNe0Or1728_j _
  have hj' : E'.j = jParam p ^ p := by
    dsimp only [E']
    rw [map_j, hj, frobenius_def]
  refine ⟨smoothBase p, E, E', inferInstance, inferInstance, hj, hj', rfl, ?_, ?_⟩
  · intro K _ _ _
    haveI : CharP K p := charField p K (algebraMap (BaseRing p) K)
    exact frobeniusPoints p E (algebraMap (BaseRing p) K)
  · intro S _ f hf
    refine ⟨?_, nonconstantAfter hf ?_, nonconstantAfter hf ?_⟩
    · intro he
      have heq := isoJ he
      rw [map_j, map_j, hj, hj'] at heq
      exact distinctParams p (hf heq)
    · intro a
      rw [hj]
      simpa only [pow_one] using nonconstantParam p 1 Nat.one_pos a
    · intro a
      rw [hj']
      exact nonconstantParam p p hp.out.pos a
