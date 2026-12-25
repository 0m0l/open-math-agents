import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib
-- Adapted from @drdedge, lefttosolve2/open-math-agents #355704 (Apache-2.0).
-- The sibling R2.H2 has exactly the same residual representation statement.

/-!
# The continuous residual representation and its good-prime characteristic polynomial

This proof adapts the integral approximation, smooth specialization, formal
division, multiplication degree and Frobenius arguments of the local comparison
subtree. At good primes equal torsion cardinalities make the lift bijective,
so we need neither component bounds nor a lower bound on the auxiliary prime.

To identify the characteristic polynomial even in the scalar case, a simple
scalar root would lift to all prime powers. Center the scalar representative
and use the degree of the multiplication map on the x-line to rule this out.
-/

section LiftData
namespace SmoothLift

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum
open OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
    (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
    Q.IsPrime → Q.LiesOver (Ideal.span {((primesEquiv v).val : ℤ)}) →
    (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), σ x.val = y.val → y - x ^ (primesEquiv v).val ∈ Q) →
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    let D := ((E.baseChange (v.adicCompletion ℚ)).minimal R).reduction R
    let X := (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point
    let Y := (D.toAffine.baseChange (AlgebraicClosure k)).Point
    let fixed := fun P : X => ∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
      Affine.Point.map (W' := E.toAffine) τ.toAlgHom P = P
    ∃ (U : AddSubgroup X) (red : U →+ Y),
      Function.Surjective red ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ (primesEquiv v).val →
        Function.Bijective (fun P : red.ker => ℓ • P)) ∧
      (∀ P : U, fixed P.val) ∧
      (∀ P : U, ∃ P' : U, P'.val = Affine.Point.map (W' := E.toAffine) σ.toAlgHom P.val ∧
        red P' = Affine.Point.map (W' := D.toAffine)
          (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)) (red P))

/-- Prime-to-characteristic geometric torsion on a smooth fiber. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (D : WeierstrassCurve k), D.IsElliptic →
    ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ Nat.card k →
    Nat.card (AddSubgroup.torsionBy (D.toAffine.baseChange (AlgebraicClosure k)).Point (ℓ : ℤ)) = ℓ ^ 2

/-- The Frobenius endomorphism equation on a smooth fiber. -/
def H3 : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (D : WeierstrassCurve k), D.IsElliptic →
    let F := Affine.Point.map (W' := D.toAffine)
      (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))
    ∀ P, F (F P) + (Nat.card k : ℤ) • P =
      ((Nat.card k : ℤ) + 1 - Nat.card D.toAffine.Point) • F P
/-- A surjection with uniquely ℓ-divisible kernel has a unique torsion lift. -/
lemma liftTorsion {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (red : X →+ Y) (onto : Function.Surjective red) (ℓ : ℕ)
    (div : Function.Bijective (fun P : red.ker => ℓ • P)) :
    ∃ s : AddSubgroup.torsionBy Y (ℓ : ℤ) →+ X,
      (∀ P, red (s P) = P.val) ∧ (∀ P, ℓ • s P = 0) ∧
      (∀ x y : X, ℓ • x = 0 → ℓ • y = 0 → red x = red y → x = y) := by
  have unique (x y : X) (hx : ℓ • x = 0) (hy : ℓ • y = 0) (he : red x = red y) : x = y := by
    let z : red.ker := ⟨x-y, by rw [AddMonoidHom.mem_ker, map_sub, he, sub_self]⟩
    have hz : ℓ • z = ℓ • (0 : red.ker) := by
      apply Subtype.ext
      change ℓ • (x-y) = ℓ • (0 : X)
      rw [smul_sub, hx, hy, sub_zero, smul_zero]
    exact sub_eq_zero.mp (congrArg Subtype.val (div.1 hz))
  have lift (P : AddSubgroup.torsionBy Y (ℓ : ℤ)) : ∃ x, red x = P.val ∧ ℓ • x = 0 := by
    obtain ⟨x, hx⟩ := onto P.val
    let z : red.ker := ⟨ℓ • x, by
      rw [AddMonoidHom.mem_ker, map_nsmul, hx]
      exact AddSubgroup.torsionBy.nsmul_iff.mp P.property⟩
    obtain ⟨y, hy⟩ := div.2 z
    have hy' : ℓ • y.val = ℓ • x := congrArg Subtype.val hy
    exact ⟨x-y.val, by rw [map_sub, hx, AddMonoidHom.mem_ker.mp y.property, sub_zero],
      by rw [smul_sub, hy', sub_self]⟩
  choose s hs ht using lift
  exact ⟨{ toFun := s
           map_zero' := unique _ _ (ht _) (smul_zero _) (by rw [hs, map_zero]; rfl)
           map_add' := fun x y => unique _ _ (ht _) (by rw [smul_add, ht, ht, add_zero])
             (by rw [hs, map_add, hs, hs]; rfl) }, hs, ht, unique⟩

lemma torsionAction {Y : Type} [AddCommGroup Y] (u : Y →+ Y)
    (hu : Function.Bijective u) (ℓ : ℕ) :
    ∃ F : AddSubgroup.torsionBy Y (ℓ : ℤ) ≃+ AddSubgroup.torsionBy Y (ℓ : ℤ),
      ∀ P, (F P).val = u P.val := by
  let T := AddSubgroup.torsionBy Y (ℓ : ℤ)
  let m := (u.comp T.subtype).codRestrict T (fun P =>
    AddSubgroup.torsionBy.nsmul_iff.mpr (by
      change ℓ • u P.val = 0
      rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.property, map_zero]))
  have hm : Function.Bijective m := by
    refine ⟨fun _ _ h => Subtype.ext (hu.1 (congrArg Subtype.val h)), ?_⟩
    intro Q
    obtain ⟨x, hx⟩ := hu.2 Q.val
    have ht : x ∈ T := AddSubgroup.torsionBy.nsmul_iff.mpr (hu.1 (by
      rw [map_nsmul, hx, map_zero]; exact AddSubgroup.torsionBy.nsmul_iff.mp Q.property))
    exact ⟨⟨x, ht⟩, Subtype.ext hx⟩
  exact ⟨AddEquiv.ofBijective m hm, fun _ => rfl⟩

lemma frobBij (k : Type) [Field k] [Fintype k] (D : WeierstrassCurve k) :
    Function.Bijective (Affine.Point.map (W' := D.toAffine)
      (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))) := by
  let f := FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)
  refine ⟨Affine.Point.map_injective _, fun P => ⟨Affine.Point.map f.symm.toAlgHom P, ?_⟩⟩
  rw [Affine.Point.map_map]
  have he : (FiniteField.frobeniusAlgHom k (AlgebraicClosure k)).comp f.symm.toAlgHom =
      AlgHom.id k (AlgebraicClosure k) := by
    ext x
    exact f.apply_symm_apply x
  rw [he]
  cases P <;> rfl

lemma detect {T : Type} [AddCommGroup T] {ℓ : ℕ} (hp : ℓ.Prime)
    (ht : ∀ P : T, ℓ • P = 0) (hn : Nat.card T ≠ 1)
    {a b : ℤ} (h : ∀ P : T, a • P = b • P) : (ℓ : ℤ) ∣ a - b := by
  have hnt : Nontrivial T := not_subsingleton_iff_nontrivial.mp
    (fun hs => hn (Nat.card_eq_one_iff_unique.mpr ⟨hs, inferInstance⟩))
  obtain ⟨P, hP⟩ := exists_ne (0 : T)
  let fact : Fact ℓ.Prime := ⟨hp⟩
  rw [← addOrderOf_eq_prime (ht P) hP, addOrderOf_dvd_iff_zsmul_eq_zero, sub_smul, h, sub_self]
open OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2

open Polynomial in
lemma readFactor (v : HeightOneSpectrum (𝓞 ℚ)) (E : WeierstrassCurve ℚ)
    (a d : ℤ)
    (h : (E.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
      1 - C a * X + C d * X ^ 2) :
    let p := (primesEquiv v).val
    E.LFunction p = a ∧ E.LFunction (p^2) = a*a - d := by
  let R := v.adicCompletionIntegers ℚ
  let W := E.baseChange (v.adicCompletion ℚ)
  have hc : (W.localPolynomial R : PowerSeries ℤ).constantCoeff = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
  have hi : W.localPowerSeries R * (W.localPolynomial R : PowerSeries ℤ) = 1 :=
    PowerSeries.invOfUnit_mul _ 1 hc
  change W.localPolynomial R = _ at h
  rw [h] at hi
  obtain ⟨h1, hr⟩ := inverseRec a d (W.localPowerSeries R)
    (by simpa only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using hi)
    (localPowerSeries_constantCoeff W)
  have h0 : PowerSeries.coeff 0 (W.localPowerSeries R) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, localPowerSeries_constantCoeff]
  have hfirst := localCoeff E v 1
  rw [pow_one] at hfirst
  exact ⟨hfirst.trans h1, (localCoeff E v 2).trans
    (by simpa only [h1, h0, mul_one] using hr 0)⟩

end SmoothLift
end LiftData

section Lifting
namespace UnramifiedLift
open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum
open OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1


/-- Approximate the local minimal change of variables over the rationals,
clearing denominators away from p with scale congruent to one. -/
def H1 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))],
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∃ W : WeierstrassCurve ℤ,
      (W.baseChange ℚ).IsElliptic ∧
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal R ∧
      W.baseChange k = ((E.baseChange (v.adicCompletion ℚ)).minimal R).reduction R ∧
      ∃ e : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point ≃+
          ((W.baseChange ℚ).toAffine.baseChange (AlgebraicClosure ℚ)).Point,
        ∀ (τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) P,
          e (Affine.Point.map (W' := E.toAffine) τ.toAlgHom P) =
            Affine.Point.map (W' := (W.baseChange ℚ).toAffine) τ.toAlgHom (e P)

/-- The smooth specialization graph respects subtraction over the geometric field. -/
def H2 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))],
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    ∀ (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
      (ρ : integralClosure ℤ (AlgebraicClosure ℚ) →+* AlgebraicClosure k),
    Q.IsPrime → Q.LiesOver (Ideal.span {((primesEquiv v).val : ℤ)}) → RingHom.ker ρ = Q →
    ∀ W : WeierstrassCurve ℤ, (W.baseChange ℚ).IsElliptic →
    ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal R →
    let X := ((W.baseChange ℚ).toAffine.baseChange (AlgebraicClosure ℚ)).Point
    let Y := ((W.baseChange k).toAffine.baseChange (AlgebraicClosure k)).Point
    let sp := fun (x : AlgebraicClosure ℚ) (a : AlgebraicClosure k) =>
      ∃ b c : integralClosure ℤ (AlgebraicClosure ℚ),
        ρ c ≠ 0 ∧ x * c.val = b.val ∧ a * ρ c = ρ b
    let near := fun P : X => P = 0 ∨ ∃ x y h, P = .some x y h ∧
      y ≠ 0 ∧ sp (x/y) 0 ∧ sp (1/y) 0
    let lifts := fun (P : X) (S : Y) => ∃ x y h a b g,
      P = .some x y h ∧ S = .some a b g ∧ sp x a ∧ sp y b
    let G := fun P S => (near P ∧ S = 0) ∨ lifts P S
    ∀ P S T V, G P S → G T V → G (P-T) (S-V)

/-- The formal group at infinity has invertible multiplication by every
prime different from the residue characteristic. -/
def H4 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))],
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    ∀ (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
      (ρ : integralClosure ℤ (AlgebraicClosure ℚ) →+* AlgebraicClosure k),
    Q.IsPrime → Q.LiesOver (Ideal.span {((primesEquiv v).val : ℤ)}) → RingHom.ker ρ = Q →
    ∀ W : WeierstrassCurve ℤ, (W.baseChange ℚ).IsElliptic →
    ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal R →
    let X := ((W.baseChange ℚ).toAffine.baseChange (AlgebraicClosure ℚ)).Point
    let sp := fun (x : AlgebraicClosure ℚ) (a : AlgebraicClosure k) =>
      ∃ b c : integralClosure ℤ (AlgebraicClosure ℚ),
        ρ c ≠ 0 ∧ x * c.val = b.val ∧ a * ρ c = ρ b
    let near := fun P : X => P = 0 ∨ ∃ x y h, P = .some x y h ∧
      y ≠ 0 ∧ sp (x/y) 0 ∧ sp (1/y) 0
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ (primesEquiv v).val →
    ∀ P, near P → ∃! T, near T ∧ ℓ • T = P

lemma embed (F L K : Type) [Field F] [Field L] [Field K] [Algebra F L] [Algebra F K]
    [Algebra.IsIntegral F L] [IsAlgClosed K] : Nonempty (L →ₐ[F] K) := ⟨IsAlgClosed.lift⟩


lemma residueMap (v : HeightOneSpectrum (𝓞 ℚ))
    (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (hq : Q.IsPrime)
    (ho : Q.LiesOver (Ideal.span {((primesEquiv v).val : ℤ)})) :
    ∃ ρ : integralClosure ℤ (AlgebraicClosure ℚ) →+*
      AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)), RingHom.ker ρ = Q := by
  let p := primesEquiv v
  let B := integralClosure ℤ (AlgebraicClosure ℚ)
  let P := Ideal.span {(p.val : ℤ)}
  let hp : Fact p.val.Prime := ⟨p.property⟩
  let hP : P.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp p.property).irreducible
  let hQ : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q P
  let fP := Ideal.Quotient.field P
  let fQ := Ideal.Quotient.field Q
  let k := IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)
  let e := IsLocalRing.ResidueField.mapAlgEquiv (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv
  let i := (Int.quotientSpanNatEquivZMod p.val).trans
    (e.toRingEquiv.trans (PadicInt.residueField (p := p.val))).symm
  let alg := ((algebraMap k (AlgebraicClosure k)).comp i.toRingHom).toAlgebra
  obtain ⟨j⟩ := embed (ℤ ⧸ P) (B ⧸ Q) (AlgebraicClosure k)
  refine ⟨j.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext x
  exact (map_eq_zero_iff j j.injective).trans Ideal.Quotient.eq_zero_iff_mem

section Lifting
open Polynomial

lemma splitIntegral (p : (integralClosure ℤ (AlgebraicClosure ℚ))[X]) (hm : p.Monic) :
    p.Splits := by
  let L := AlgebraicClosure ℚ
  let B := integralClosure ℤ L
  let i := algebraMap B L
  apply Splits.of_splits_map_of_injective (i := i) (fun _ _ h => Subtype.ext h)
    (IsAlgClosed.splits _)
  intro x hx
  have h : IsIntegral B x := ⟨p,hm,by
    rw [← eval_map]
    exact isRoot_of_mem_roots hx⟩
  exact ⟨⟨x,isIntegral_trans x h⟩,rfl⟩

lemma simpleLift {B K : Type} [CommRing B] [IsDomain B] [Field K]
    (ρ : B →+* K) (p : B[X]) (hm : p.Monic) (hs : p.Splits)
    (a : K) (ha : (p.map ρ).eval a = 0) (hd : (p.map ρ).derivative.eval a ≠ 0) :
    ∃ x, ρ x = a ∧ p.eval x = 0 ∧
      ∀ τ : B →+* B, (∀ b, ρ (τ b) = ρ b) → p.map τ = p → τ x = x := by
  have ne := (hm.map ρ).ne_zero
  have mem := (mem_roots ne).mpr ha
  rw [hs.roots_map_of_ne_zero ne,Multiset.mem_map] at mem
  obtain ⟨x,hx,rfl⟩ := mem
  have he := isRoot_of_mem_roots hx
  refine ⟨x,rfl,he,?_⟩
  intro τ ht hp
  have hy : p.eval (τ x) = 0 := by
    rw [← hp,eval_map,eval₂_at_apply,show p.eval x = 0 from he,map_zero]
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr he
  rw [hq] at hy hd
  simp only [Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,derivative_mul,derivative_sub,
    derivative_X,derivative_C,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,
    zero_mul,add_zero,sub_zero,one_mul] at hd
  rw [eval_mul,eval_sub,eval_X,eval_C] at hy
  refine sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right ?_)
  intro h
  apply hd
  rw [← ht x,eval_map,eval₂_at_apply,h,map_zero]

lemma powerOrder {k : Type} [Field k] [Fintype k] (a : AlgebraicClosure k) :
    ∃ n : ℕ, 1 < n ∧ (n : AlgebraicClosure k) = 0 ∧ a^n = a := by
  let T := IntermediateField.adjoin k ({a} : Set (AlgebraicClosure k))
  let t : T := ⟨a,IntermediateField.mem_adjoin_simple_self k a⟩
  let fd : FiniteDimensional k T :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  have : Finite T := Module.finite_of_finite k
  let ft : Fintype T := Fintype.ofFinite _
  refine ⟨Fintype.card T,Fintype.one_lt_card,?_,?_⟩
  · simpa only [map_natCast,map_zero] using congrArg T.val (FiniteField.cast_card_eq_zero T)
  · exact congrArg Subtype.val (FiniteField.pow_card t)

lemma liftScalar {B k : Type} [CommRing B] [IsDomain B] [Field k] [Fintype k]
    (ρ : B →+* AlgebraicClosure k) (hs : ∀ p : B[X], p.Monic → p.Splits)
    (a : AlgebraicClosure k) : ∃ x, ρ x = a ∧
      ∀ τ : B →+* B, (∀ b, ρ (τ b) = ρ b) → τ x = x := by
  obtain ⟨n,hn,hc,ha⟩ := powerOrder a
  have hm : (X^n-X : B[X]).Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hn)
  obtain ⟨x,hx,_,fix⟩ := simpleLift ρ _ hm (hs _ hm) a
    (by simp [ha]) (by simp [derivative_X_pow,hc])
  exact ⟨x,hx,fun τ ht => fix τ ht (by simp)⟩

set_option maxHeartbeats 700000 in
lemma liftPair {B k : Type} [CommRing B] [IsDomain B] [Field k] [Fintype k]
    (ρ : B →+* AlgebraicClosure k) (hs : ∀ p : B[X], p.Monic → p.Splits)
    (W : WeierstrassCurve ℤ) (a b : AlgebraicClosure k)
    (h : ((W.baseChange k).toAffine.baseChange (AlgebraicClosure k)).Nonsingular a b) :
    ∃ x y : B, ρ x = a ∧ ρ y = b ∧
      y^2+W.a₁*x*y+W.a₃*y = x^3+W.a₂*x^2+W.a₄*x+W.a₆ ∧
      ∀ τ : B →+* B, (∀ z, ρ (τ z) = ρ z) → τ x = x ∧ τ y = y := by
  rw [Affine.nonsingular_iff',Affine.equation_iff] at h
  simp [toAffine,baseChange] at h
  obtain ⟨eq,hx|hy⟩ := h
  · obtain ⟨y,rfl,fy⟩ := liftScalar ρ hs b
    let p : B[X] := X^3 - (C (y^2+W.a₃*y-W.a₆) + C (W.a₁*y-W.a₄)*X - C (W.a₂:B)*X^2)
    have hm : p.Monic := monic_X_pow_sub (by compute_degree!)
    have he : (p.map ρ).eval a = 0 := by
      simp [p]
      linear_combination -eq
    have hd : (p.map ρ).derivative.eval a ≠ 0 := by
      simp [p,derivative_pow]
      intro t
      apply hx
      linear_combination -t
    obtain ⟨x,rfl,ex,fx⟩ := simpleLift ρ p hm (hs p hm) a he hd
    refine ⟨x,y,rfl,rfl,?_,fun τ ht => ⟨fx τ ht (by simp [p,fy τ ht]),fy τ ht⟩⟩
    simp [p] at ex
    linear_combination -ex
  · obtain ⟨x,rfl,fx⟩ := liftScalar ρ hs a
    let p : B[X] := X^2 - (C (x^3+W.a₂*x^2+W.a₄*x+W.a₆) - C (W.a₁*x+W.a₃)*X)
    have hm : p.Monic := monic_X_pow_sub (by compute_degree!)
    have he : (p.map ρ).eval b = 0 := by
      simp [p]
      linear_combination eq
    have hd : (p.map ρ).derivative.eval b ≠ 0 := by
      simp [p,derivative_pow]
      intro t
      apply hy
      linear_combination t
    obtain ⟨y,rfl,ey,fy⟩ := simpleLift ρ p hm (hs p hm) b he hd
    refine ⟨x,y,rfl,rfl,?_,fun τ ht => ⟨fx τ ht,fy τ ht (by simp [p,fx τ ht])⟩⟩
    simp [p] at ey
    linear_combination ey

end Lifting
/-- Smooth affine lifting in the strict henselization. -/
lemma smoothLift :
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))],
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    ∀ (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
      (ρ : integralClosure ℤ (AlgebraicClosure ℚ) →+* AlgebraicClosure k),
    Q.IsPrime → Q.LiesOver (Ideal.span {((primesEquiv v).val : ℤ)}) → RingHom.ker ρ = Q →
    ∀ W : WeierstrassCurve ℤ, (W.baseChange ℚ).IsElliptic →
    ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal R →
    let X := ((W.baseChange ℚ).toAffine.baseChange (AlgebraicClosure ℚ)).Point
    let Y := ((W.baseChange k).toAffine.baseChange (AlgebraicClosure k)).Point
    let sp := fun (x : AlgebraicClosure ℚ) (a : AlgebraicClosure k) =>
      ∃ b c : integralClosure ℤ (AlgebraicClosure ℚ),
        ρ c ≠ 0 ∧ x * c.val = b.val ∧ a * ρ c = ρ b
    let fixed := fun P : X => ∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
      Affine.Point.map (W' := (W.baseChange ℚ).toAffine) τ.toAlgHom P = P
    let lifts := fun (P : X) (S : Y) => ∃ x y h a b g,
      P = .some x y h ∧ S = .some a b g ∧ sp x a ∧ sp y b
    ∀ S : Y, S ≠ 0 → ∃ P, fixed P ∧ lifts P S := by

  intro v inst R k Q ρ _ _ hr W hw _ X Y sp fixed lifts S hS
  cases S with
  | zero => exact (hS rfl).elim
  | some a b g =>
    let L := AlgebraicClosure ℚ
    let B := integralClosure ℤ L
    obtain ⟨x,y,ha,hb,eq,fix⟩ := liftPair ρ splitIntegral W a b g
    have h : ((W.baseChange ℚ).toAffine.baseChange L).Nonsingular x.val y.val := by
      have d : (W.baseChange ℚ).Δ ≠ 0 := isUnit_iff_ne_zero.mp ((W.baseChange ℚ).isElliptic_iff.mp hw)
      have d' : ((W.baseChange ℚ).toAffine.baseChange L).Δ ≠ 0 := by
        change ((W.baseChange ℚ).map (algebraMap ℚ L)).Δ ≠ 0
        rw [map_Δ]; exact (map_ne_zero_iff _ (algebraMap ℚ L).injective).mpr d
      rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero d',Affine.equation_iff]
      simpa [toAffine,baseChange,L] using congrArg (algebraMap B L) eq
    refine ⟨.some x.val y.val h,?_,x.val,y.val,h,a,b,g,rfl,rfl,?_,?_⟩
    · intro τ ht
      let j := MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) B τ
      have hj (z : B) : ρ (j z) = ρ z := by
        have t := ht z (j z) rfl
        rw [← hr,RingHom.mem_ker,map_sub,sub_eq_zero] at t
        exact t
      obtain ⟨fx,fy⟩ := fix j hj
      rw [Affine.Point.map_some]
      congr 1
      · exact congrArg Subtype.val fx
      · exact congrArg Subtype.val fy
    · exact ⟨x,1,by simp,by simp,by simp [ha]⟩
    · exact ⟨y,1,by simp,by simp,by simp [hb]⟩

lemma inertConj (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (k : Type) [Field k] (ρ : integralClosure ℤ (AlgebraicClosure ℚ) →+* k)
    (hr : RingHom.ker ρ = Q)
    (σ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (F : k →+* k)
    (hs : ∀ x : integralClosure ℤ (AlgebraicClosure ℚ), ρ (σ • x) = F (ρ x))
    (ht : ∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y-x ∈ Q)
    (x y : integralClosure ℤ (AlgebraicClosure ℚ))
    (h : σ.symm (τ (σ x.val)) = y.val) : y-x ∈ Q := by
  have a : τ (σ • x).val = (σ • y).val := by
    change τ (σ x.val) = σ y.val
    rw [← h,σ.apply_symm_apply]
  have b := ht _ _ a
  rw [← hr,RingHom.mem_ker,map_sub,sub_eq_zero,hs,hs] at b
  rw [← hr,RingHom.mem_ker,map_sub,sub_eq_zero]
  exact F.injective b

lemma spMap {k : Type} [Field k] (ρ : integralClosure ℤ (AlgebraicClosure ℚ) →+* k)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (F : k →+* k)
    (hs : ∀ x : integralClosure ℤ (AlgebraicClosure ℚ), ρ (σ • x) = F (ρ x))
    {x : AlgebraicClosure ℚ} {a : k}
    (h : ∃ b c : integralClosure ℤ (AlgebraicClosure ℚ),
      ρ c ≠ 0 ∧ x*c.val = b.val ∧ a*ρ c = ρ b) :
    ∃ b c : integralClosure ℤ (AlgebraicClosure ℚ),
      ρ c ≠ 0 ∧ σ x*c.val = b.val ∧ F a*ρ c = ρ b := by
  obtain ⟨b,c,hc,hx,ha⟩ := h
  refine ⟨σ • b,σ • c,?_,?_,?_⟩
  · rw [hs]; exact (map_ne_zero_iff F F.injective).mpr hc
  · exact (map_mul σ x c.val).symm.trans (congrArg σ hx)
  · rw [hs,hs,← map_mul,ha]

/-- Restrict the geometric graph to inertia invariants. Single-valuedness
follows by subtraction, and division descends by uniqueness. -/
lemma restrictGraph {X Y I : Type} [AddCommGroup X] [AddCommGroup Y]
    (A : I → X →+ X) (B : X →+ X) (F : Y →+ Y) (p : ℕ)
    (G : X → Y → Prop)
    (zero : ∀ s, G 0 s ↔ s = 0)
    (sub : ∀ x s y t, G x s → G y t → G (x-y) (s-t))
    (stable : ∀ i x, G x 0 → G (A i x) 0)
    (compat : ∀ x s, G x s → G (B x) (F s))
    (norm : ∀ x, (∀ i, A i x = x) → ∀ i, A i (B x) = B x)
    (lift : ∀ s, s ≠ 0 → ∃ x, (∀ i, A i x = x) ∧ G x s)
    (div : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x, G x 0 → ∃! y, G y 0 ∧ l • y = x) :
    ∃ (U : AddSubgroup X) (r : U →+ Y), Function.Surjective r ∧
      (∀ l : ℕ, l.Prime → l ≠ p → Function.Bijective (fun x : r.ker => l • x)) ∧
      (∀ x : U, ∀ i, A i x.val = x.val) ∧
      (∀ x : U, ∃ z : U, z.val = B x.val ∧ r z = F (r x)) := by
  have uniq {x s t} (hs : G x s) (ht : G x t) : s = t := by
    have e := sub _ _ _ _ hs ht
    rw [sub_self,zero,sub_eq_zero] at e
    exact e
  let U : AddSubgroup X := AddSubgroup.ofSub
    {x | (∀ i, A i x = x) ∧ ∃ s, G x s}
    ⟨0,fun i => map_zero _,0,(zero 0).mpr rfl⟩ (by
      rintro x ⟨hx,s,hs⟩ y ⟨hy,t,ht⟩
      exact ⟨fun i => by rw [map_add,map_neg,hx,hy],s-t,by simpa [sub_eq_add_neg] using sub x s y t hs ht⟩)
  have hx (x : U) : (∀ i, A i x.val = x.val) ∧ ∃ s, G x.val s := x.property
  choose f hf using fun x : U => (hx x).2
  let r : U →+ Y := AddMonoidHom.mk' f (by
    intro x y
    exact sub_eq_iff_eq_add.mp (uniq
      (show G x.val (f (x+y)-f y) from by
        simpa using sub _ _ _ _ (hf (x+y)) (hf y)) (hf x)))
  have gr (x : U) : G x.val (r x) := hf x
  have ker (x : r.ker) : G x.val.val 0 := (show r x.val = 0 from x.property) ▸ gr x.val
  refine ⟨U,r,?_,?_,fun x => (hx x).1,?_⟩
  · intro s
    by_cases h : s = 0
    · exact ⟨0,(map_zero r).trans h.symm⟩
    obtain ⟨x,hx',hs⟩ := lift s h
    let u : U := ⟨x,hx',s,hs⟩
    exact ⟨u,uniq (gr u) hs⟩
  · intro l hl ne
    constructor
    · intro x y h
      apply Subtype.ext
      apply Subtype.ext
      exact (div l hl ne _ (ker (l • y))).unique
        ⟨ker x,congrArg (fun z : r.ker => z.val.val) h⟩ ⟨ker y,rfl⟩
    · intro x
      obtain ⟨y,⟨hy,e⟩,un⟩ := div l hl ne _ (ker x)
      have fy (i : I) : A i y = y := un _ ⟨stable i y hy,by rw [← map_nsmul,e,(hx x.val).1]⟩
      let u : U := ⟨y,fy,0,hy⟩
      exact ⟨⟨u,uniq (gr u) hy⟩,Subtype.ext (Subtype.ext e)⟩
  · intro x
    have g := compat _ _ (gr x)
    let z : U := ⟨_,norm _ (hx x).1,_,g⟩
    exact ⟨z,rfl,uniq (gr z) g⟩

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → H4 →
    SmoothLift.H1 := by
  intro model group formal v inst Q σ hq ho hs E hE R k
  obtain ⟨W,hw,hm,hd,e,he⟩ := model v E hE
  obtain ⟨ρ,hr⟩ := residueMap v Q hq ho
  have sub := group v Q ρ hq ho hr W hw hm
  have sur := smoothLift v Q ρ hq ho hr W hw hm
  have div := formal v Q ρ hq ho hr W hw hm
  let L := AlgebraicClosure ℚ
  let K := AlgebraicClosure k
  let Z := (E.toAffine.baseChange L).Point
  let I := {τ : L ≃ₐ[ℚ] L // ∀ x y : integralClosure ℤ L,
    τ x.val = y.val → y - x ∈ Q}
  let A := fun τ : I => Affine.Point.map (W' := E.toAffine) τ.val.toAlgHom
  let B := Affine.Point.map (W' := E.toAffine) σ.toAlgHom
  let φ := FiniteField.frobeniusAlgHom k K
  let F := Affine.Point.map (W' := (W.baseChange k).toAffine) φ
  let X := ((W.baseChange ℚ).toAffine.baseChange (AlgebraicClosure ℚ)).Point
  let Y := ((W.baseChange k).toAffine.baseChange (AlgebraicClosure k)).Point
  let sp := fun (x : AlgebraicClosure ℚ) (a : AlgebraicClosure k) =>
    ∃ b c : integralClosure ℤ (AlgebraicClosure ℚ),
      ρ c ≠ 0 ∧ x * c.val = b.val ∧ a * ρ c = ρ b
  let fixed := fun P : X => ∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
    (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
    Affine.Point.map (W' := (W.baseChange ℚ).toAffine) τ.toAlgHom P = P
  let near := fun P : X => P = 0 ∨ ∃ x y h, P = .some x y h ∧
    y ≠ 0 ∧ sp (x/y) 0 ∧ sp (1/y) 0
  let lifts := fun (P : X) (S : Y) => ∃ x y h a b g,
    P = .some x y h ∧ S = .some a b g ∧ sp x a ∧ sp y b
  let G := fun P S => (near P ∧ S = 0) ∨ lifts P S
  let H := fun (x : Z) (s : Y) => G (e x) s
  have fσ (x : integralClosure ℤ L) : ρ (σ • x) = φ (ρ x) := by
    have t := hs x (σ • x) rfl
    rw [← hr,RingHom.mem_ker,map_sub,sub_eq_zero,map_pow] at t
    change _ = ρ x ^ Fintype.card k
    rwa [← Nat.card_eq_fintype_card,show Nat.card k = _ from residueSize v]
  have fi (τ : I) (x : integralClosure ℤ L) : ρ (τ.val • x) = ρ x := by
    have t := τ.property x (τ.val • x) rfl
    have u : τ.val • x - x ∈ RingHom.ker ρ := SetLike.le_def.mp (le_of_eq hr.symm) t
    rwa [RingHom.mem_ker,map_sub,sub_eq_zero] at u
  have eq0 (x : X) : G x 0 ↔ near x := by
    refine ⟨?_,fun h => Or.inl ⟨h,rfl⟩⟩
    rintro (⟨h,_⟩|⟨_,_,_,_,_,_,_,h,_⟩)
    · exact h
    · cases h
  have transport (τ : L ≃ₐ[ℚ] L) (j : K →+* K)
      (hj : ∀ x : integralClosure ℤ L, ρ (τ • x) = j (ρ x))
      (P : X) (hP : near P) :
      near (Affine.Point.map (W' := (W.baseChange ℚ).toAffine) τ.toAlgHom P) := by
    rcases hP with rfl|⟨x,y,h,rfl,hy,ha,hb⟩
    · exact Or.inl rfl
    rw [Affine.Point.map_some]
    refine Or.inr ⟨_,_,_,rfl,(map_ne_zero_iff τ τ.injective).mpr hy,?_,?_⟩
    · simpa only [map_div₀,map_zero,AlgEquiv.coe_toAlgHom] using spMap ρ τ j hj ha
    · simpa only [map_div₀,map_one,map_zero,AlgEquiv.coe_toAlgHom] using spMap ρ τ j hj hb
  have iffFixed (x : Z) : (∀ i, A i x = x) ↔ fixed (e x) := by
    constructor
    · intro h τ ht
      rw [← he]
      exact congrArg e (h ⟨τ,ht⟩)
    · intro h i
      apply e.injective
      exact (he i.val x).trans (h _ i.property)
  have zero (s : Y) : H 0 s ↔ s = 0 := by
    unfold H
    rw [map_zero]
    refine ⟨?_,fun h => Or.inl ⟨Or.inl rfl,h⟩⟩
    rintro (⟨_,h⟩|⟨_,_,_,_,_,_,h,_⟩)
    · exact h
    · cases h
  have stab (i : I) (x : Z) (h : H x 0) : H (A i x) 0 := by
    unfold H A
    rw [he,eq0]
    exact transport i.val (RingHom.id K) (fi i) _ ((eq0 _).mp h)
  have compat (x : Z) (s : Y) (h : H x s) : H (B x) (F s) := by
    unfold H B
    rw [he]
    rcases h with ⟨a,rfl⟩|⟨u,w,h,a,b,g,hx,rfl,hu,hw'⟩
    · exact Or.inl ⟨transport σ φ.toRingHom fσ _ a,rfl⟩
    rw [hx,Affine.Point.map_some]
    exact Or.inr ⟨_,_,_,φ a,φ b,_,rfl,rfl,spMap ρ σ φ.toRingHom fσ hu,spMap ρ σ φ.toRingHom fσ hw'⟩
  have norm (x : Z) (h : ∀ i, A i x = x) (i : I) : A i (B x) = B x := by
    let τ := (σ.trans i.val).trans σ.symm
    let j : I := ⟨τ,inertConj Q K ρ hr σ i.val φ.toRingHom fσ i.property⟩
    refine Eq.trans ?_ (congrArg B (h j))
    cases x with
    | zero => rfl
    | some a b g =>
      simp only [A,B,Affine.Point.map_some]
      congr 1 <;> exact (σ.apply_symm_apply _).symm
  have diff (x : Z) (s : Y) (y : Z) (t : Y) (h : H x s) (g : H y t) : H (x-y) (s-t) := by
    unfold H
    rw [map_sub]
    exact sub _ _ _ _ h g
  have lift (s : Y) (h : s ≠ 0) : ∃ x, (∀ i, A i x = x) ∧ H x s := by
    obtain ⟨u,hu,gu⟩ := sur s h
    obtain ⟨x,rfl⟩ := e.surjective u
    exact ⟨x,(iffFixed x).mpr hu,Or.inr gu⟩
  have divide (l : ℕ) (hl : l.Prime) (ne : l ≠ (primesEquiv v).val) (x : Z) (h : H x 0) :
      ∃! y, H y 0 ∧ l • y = x := by
    obtain ⟨u,⟨hu,eu⟩,un⟩ := div l hl ne (e x) ((eq0 _).mp h)
    obtain ⟨y,rfl⟩ := e.surjective u
    refine ⟨y,⟨(eq0 _).mpr hu,e.injective (by rwa [map_nsmul])⟩,?_⟩
    rintro z ⟨hz,ez⟩
    exact e.injective (un (e z) ⟨(eq0 _).mp hz,by rw [← map_nsmul,ez]⟩)
  obtain ⟨U,r,onto,bij,fixU,fr⟩ :=
    restrictGraph A B F _ H zero diff stab compat norm lift divide
  dsimp only
  rw [← hd]
  exact ⟨U,r,onto,bij,fun x τ ht => fixU x ⟨τ,ht⟩,fr⟩
end UnramifiedLift
end Lifting

section ProofInnerH1
/-
# Rational approximation of a local minimal equation

The nonsingularity calculation and valuation comparison follow
proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H1.lean.
-/
noncomputable section
namespace RationalModel
open WeierstrassCurve IsDedekindDomain NumberField
open scoped Classical Topology
section Points

variable {F : Type*} [Field F]

private lemma origin_iff (W : WeierstrassCurve F) (C : VariableChange F) :
    ((VariableChange.mk C.u 0 C.s 0) • W).toAffine.Nonsingular 0 0 ↔ W.toAffine.Nonsingular 0 0 := by
  rw [Affine.nonsingular_zero, Affine.nonsingular_zero]
  by_cases h : W.a₃ = 0 <;>
    simp [variableChange_a₆, variableChange_a₄, variableChange_a₃, h]

/-- This change preserves nonsingularity even on a singular special fiber. -/
private lemma nonsingular_coord (W : WeierstrassCurve F) (C : VariableChange F) (p : F × F) :
    (C • W).toAffine.Nonsingular p.1 p.2 ↔
      W.toAffine.Nonsingular (C.u ^ 2 * p.1 + C.r)
        (C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t) := by
  have h : VariableChange.mk 1 p.1 0 p.2 * C =
      VariableChange.mk C.u 0 C.s 0 *
        VariableChange.mk 1 (C.u ^ 2 * p.1 + C.r) 0
          (C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t) := by
    ext <;> simp [VariableChange.mul_def] <;> ring
  rw [Affine.nonsingular_iff_variableChange, ← mul_smul, h, mul_smul, origin_iff,
    ← Affine.nonsingular_iff_variableChange]

variable (W : WeierstrassCurve F) (C : VariableChange F)

abbrev X (x : F) := (C.u:F)^2*x+C.r
abbrev Y (x y : F) := (C.u:F)^3*y+C.s*((C.u:F)^2*x)+C.t

lemma xin {x z : F} : X C x = X C z ↔ x = z := by simp [X]
lemma yin (x : F) {y w : F} : Y C x y = Y C x w ↔ y = w := by simp [Y]

lemma neg (x y : F) : W.toAffine.negY (X C x) (Y C x y) =
    Y C x ((C • W).toAffine.negY x y) := by
  simp only [Affine.negY,toAffine,variableChange_a₁,variableChange_a₃,X,Y,Units.val_inv_eq_inv_val]
  field_simp
  ring

lemma slope {x z y w : F} (h : (C • W).toAffine.Nonsingular x y)
    (g : (C • W).toAffine.Nonsingular z w)
    (ne : ¬(x = z ∧ y = (C • W).toAffine.negY z w)) :
    W.toAffine.slope (X C x) (X C z) (Y C x y) (Y C z w) =
      C.u*(C • W).toAffine.slope x z y w+C.s := by
  by_cases hx : x = z
  · subst z
    have hy := fun h' => ne ⟨rfl,h'⟩
    have he := Affine.Y_eq_of_Y_ne h.1 g.1 rfl hy
    subst w
    have hn : Y C x y ≠ W.toAffine.negY (X C x) (Y C x y) := by rwa [neg,ne_eq,yin]
    rw [Affine.slope_of_Y_ne rfl hn,Affine.slope_of_Y_ne rfl hy,neg]
    have nz := sub_ne_zero.mpr hy
    have eq : Y C x y - Y C x ((C • W).toAffine.negY x y) =
        (C.u:F)^3*(y-(C • W).toAffine.negY x y) := by unfold Y; ring
    rw [eq]
    field_simp
    simp only [Affine.negY,toAffine,variableChange_a₁,variableChange_a₂,variableChange_a₃,
      variableChange_a₄,Units.val_inv_eq_inv_val]
    field_simp
    ring
  · rw [Affine.slope_of_X_ne (mt (xin C).mp hx),Affine.slope_of_X_ne hx]
    rw [show X C x - X C z = (C.u:F)^2*(x-z) by unfold X; ring]
    have := sub_ne_zero.mpr hx
    unfold Y
    field_simp
    ring

lemma ax (x z l : F) :
    W.toAffine.addX (X C x) (X C z) (C.u*l+C.s) =
      X C ((C • W).toAffine.addX x z l) := by
  simp only [Affine.addX,toAffine,variableChange_a₁,variableChange_a₂,X,Units.val_inv_eq_inv_val]
  field_simp
  ring

lemma ay (x z y l : F) :
    W.toAffine.addY (X C x) (X C z) (Y C x y) (C.u*l+C.s) =
      Y C ((C • W).toAffine.addX x z l) ((C • W).toAffine.addY x z y l) := by
  unfold Affine.addY Affine.negAddY
  rw [ax,← neg]
  congr 1
  unfold X Y
  ring

def pt : (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some (X C x) (Y C x y) ((nonsingular_coord W C (x,y)).mp h)

lemma ptAdd (P Q : (C • W).toAffine.Point) :
    pt W C (P+Q) = pt W C P + pt W C Q := by
  cases P with
  | zero => rfl
  | some x y h =>
    cases Q with
    | zero => rfl
    | some z w g =>
      by_cases e : x = z ∧ y = (C • W).toAffine.negY z w
      · obtain ⟨rfl, rfl⟩ := e
        erw [Affine.Point.add_of_Y_eq rfl rfl,pt,pt,Affine.Point.add_of_Y_eq rfl (neg W C _ _).symm]
        rfl
      have ne : ¬(X C x = X C z ∧ Y C x y = W.toAffine.negY (X C z) (Y C z w)) := by
        rintro ⟨a,b⟩
        obtain rfl := (xin C).mp a
        rw [neg,yin] at b
        exact e ⟨rfl,b⟩
      erw [Affine.Point.add_some e,pt,pt,pt,Affine.Point.add_some ne]
      congr 1 <;> rw [slope W C h g e] <;> first | rw [ax] | rw [ay]

def iso : (C • W).toAffine.Point ≃+ W.toAffine.Point where
  toEquiv := Equiv.ofBijective (pt W C) (by
    constructor
    · rintro (_|⟨x,y,h⟩) (_|⟨z,w,g⟩) e <;> simp only [pt] at e
      · rfl
      · cases e
      · cases e
      obtain ⟨a,b⟩ := Affine.Point.some.inj e
      obtain rfl := (xin C).mp a
      obtain rfl := (yin C _).mp b
      rfl
    · rintro (_|⟨x,y,h⟩)
      · exact ⟨0,rfl⟩
      obtain ⟨z,rfl⟩ : ∃ z, x = X C z := ⟨(x-C.r)/C.u^2,by unfold X; field_simp; ring⟩
      obtain ⟨w,rfl⟩ : ∃ w, y = Y C z w :=
        ⟨(y-C.t-C.s*(C.u^2*z))/C.u^3,by unfold Y; field_simp; ring⟩
      exact ⟨.some z w ((nonsingular_coord W C (z,w)).mpr h),rfl⟩)
  map_add' := ptAdd W C

end Points

def via {F : Type} [Field F] (V W : WeierstrassCurve F) (C : VariableChange F)
    (h : V = C • W) : V.toAffine.Point ≃+ W.toAffine.Point := by
  subst V
  exact iso W C

lemma via_some {F : Type} [Field F] (V W : WeierstrassCurve F) (C : VariableChange F)
    (h : V = C • W) (x y : F) (g : V.toAffine.Nonsingular x y) :
    ∃ h', via V W C h (.some x y g) = .some (X C x) (Y C x y) h' := by
  subst V
  exact ⟨_,rfl⟩

lemma rationalIso (V E : WeierstrassCurve ℚ) (C : VariableChange ℚ) (h : V = C • E) :
    ∃ e : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point ≃+
          (V.toAffine.baseChange (AlgebraicClosure ℚ)).Point,
        ∀ (τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) P,
          e (Affine.Point.map (W' := E.toAffine) τ.toAlgHom P) =
            Affine.Point.map (W' := V.toAffine) τ.toAlgHom (e P) := by
  let L := AlgebraicClosure ℚ
  let D := C.map (algebraMap ℚ L)
  have eq : V.baseChange L = D • E.baseChange L := by
    rw [h]; exact (map_variableChange E C _).symm
  let i := via _ _ D eq
  refine ⟨i.symm,fun τ P => ?_⟩
  obtain ⟨Q,rfl⟩ := i.surjective P
  rw [i.symm_apply_apply,AddEquiv.symm_apply_eq]
  cases Q with
  | zero => simp [show Affine.Point.zero = (0 : (V.baseChange L).toAffine.Point) from rfl]
  | some x y g =>
    obtain ⟨u,hu⟩ := via_some _ _ D eq x y g
    change i (.some x y g) = _ at hu
    erw [hu,Affine.Point.map_some,Affine.Point.map_some]
    obtain ⟨v,hv⟩ := via_some _ _ D eq (τ x) (τ y)
      (((V.toAffine.baseChange_nonsingular τ.toAlgHom.injective ..)).mpr g)
    refine Eq.trans ?_ hv.symm
    congr 1 <;> simp [X,Y,D,VariableChange.map]

open IsLocalRing
section Approx
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [Valued K Γ]

lemma small (x : K) (hx : Valued.v x < 1) :
    ∃ y : (Valued.v (R := K)).valuationSubring, (y : K) = x ∧
      residue _ y = 0 := by
  let y : (Valued.v (R := K)).valuationSubring := ⟨x,hx.le⟩
  exact ⟨y,rfl,(residue_eq_zero_iff _).mpr ((Valuation.mem_maximalIdeal_iff _ _).mpr hx)⟩

/-- Approximate all four parameters together. Requiring the relative change
to be the identity modulo the maximal ideal is an open condition. -/
lemma approximate [Algebra ℚ K] (dense : DenseRange (algebraMap ℚ K)) (C : VariableChange K) :
    let R := (Valued.v (R := K)).valuationSubring
    ∃ (A : VariableChange ℚ) (B : VariableChange R),
      B.map (residue R) = 1 ∧ A.map (algebraMap ℚ K) = B.map (algebraMap R K) * C := by
  intro R
  let D := C⁻¹
  let f : K × K × K × K → K × K × K × K := fun p =>
    (p.1*D.u-1,p.2.1*D.u^2+D.r,D.u*p.2.2.1+D.s,
      p.2.2.2*D.u^3+p.2.1*D.s*D.u^2+D.t)
  have hf : Continuous f := by unfold f; fun_prop
  let S := {x : K | Valued.v x < 1}
  have op : IsOpen S := by
    simpa only [S,Valuation.restrict_lt_one_iff] using Valued.isOpen_ball K 1
  have ho := (op.prod (op.prod (op.prod op))).preimage hf
  have hn : (f ⁻¹' (S ×ˢ S ×ˢ S ×ˢ S)).Nonempty := by
    refine ⟨(C.u,C.r,C.s,C.t),?_⟩
    have e : f (C.u,C.r,C.s,C.t) = (0,0,0,0) := by
      unfold f D
      simp only [VariableChange.inv_def,Units.val_inv_eq_inv_val]
      ext <;> field_simp <;> ring
    rw [Set.mem_preimage,e]
    simp [S]
  obtain ⟨⟨u,r,s,t⟩,hu,hr,hs,ht⟩ :=
    (dense.prodMap (dense.prodMap (dense.prodMap dense))).exists_mem_open ho hn
  let i := algebraMap ℚ K
  obtain ⟨a,ha,ea⟩ := small (i u*D.u-1) hu
  obtain ⟨b,hb,eb⟩ := small (i r*D.u^2+D.r) hr
  obtain ⟨c,hc,ec⟩ := small (D.u*i s+D.s) hs
  obtain ⟨d,hd,ed⟩ := small (i t*D.u^3+i r*D.s*D.u^2+D.t) ht
  have h1 : residue R (a+1) = 1 := by rw [map_add,ea,map_one,zero_add]
  have unit := (residue_ne_zero_iff_isUnit (a+1)).mp (by rw [h1]; exact one_ne_zero)
  have au : algebraMap R K (a+1) = i u*D.u := by
    rw [map_add,map_one,show algebraMap R K a = _ from ha,sub_add_cancel]
  have nz : u ≠ 0 := by
    intro h
    exact (unit.map (algebraMap R K)).ne_zero (by rw [au,h,map_zero,zero_mul])
  refine ⟨⟨Units.mk0 u nz,r,s,t⟩,⟨unit.unit,b,c,d⟩,?_,?_⟩
  · ext; exact h1; exact eb; exact ec; exact ed
  · apply mul_inv_eq_iff_eq_mul.mp
    ext
    · exact au.symm
    · exact hb.symm
    · exact hc.symm
    · exact hd.symm

end Approx

section Clear
variable {R K : Type} [CommRing R] [IsLocalRing R] [Field K] [CharZero K] [Algebra ℚ K]
  [Algebra R K] [IsFractionRing R K]

lemma denUnit (x : ℚ) (a : R) (h : algebraMap R K a = algebraMap ℚ K x) :
    (x.den : ResidueField R) ≠ 0 := by
  have e : a*x.den = (x.num:R) := by
    apply IsFractionRing.injective R K
    rw [map_mul,map_natCast,map_intCast,h]
    simp [Rat.cast_def, x.den_ne_zero]
  obtain ⟨u,w,eq⟩ := Rat.isCoprime_num_den x
  intro hz
  have hn := congrArg (residue R) e
  simp only [map_mul,map_natCast,map_intCast,hz,mul_zero] at hn
  have ht := congrArg (Int.castRingHom (ResidueField R)) eq
  simp [← hn,hz] at ht

lemma clearOne (x : ℚ) (d : ℕ) (hd : x.den ∣ d) (n : ℕ) :
    ∃ a : ℤ, (a:ℚ) = (d:ℚ)^(n+1)*x := by
  obtain ⟨k,rfl⟩ := hd
  refine ⟨(↑(x.den*k):ℤ)^n*k*x.num,?_⟩
  push_cast
  rw [pow_succ]
  conv_rhs => arg 2; rw [← Rat.num_div_den x]
  field_simp [x.den_ne_zero]

/-- A positive power of the common denominator has residue one. -/
lemma clearScale [Fintype (ResidueField R)] (V : WeierstrassCurve ℚ)
    (T : WeierstrassCurve R) (h : T.baseChange K = V.baseChange K) :
    ∃ d : ℕ, (d : ResidueField R) = 1 ∧ V.a₁.den ∣ d ∧ V.a₂.den ∣ d ∧
      V.a₃.den ∣ d ∧ V.a₄.den ∣ d ∧ V.a₆.den ∣ d := by
  let m := V.a₁.den * V.a₂.den * V.a₃.den * V.a₄.den * V.a₆.den
  have hm : (m : ResidueField R) ≠ 0 := by
    unfold m
    push_cast
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (denUnit V.a₁ T.a₁ (K := K) (congrArg WeierstrassCurve.a₁ h))
      (denUnit V.a₂ T.a₂ (K := K) (congrArg WeierstrassCurve.a₂ h)))
      (denUnit V.a₃ T.a₃ (K := K) (congrArg WeierstrassCurve.a₃ h)))
      (denUnit V.a₄ T.a₄ (K := K) (congrArg WeierstrassCurve.a₄ h)))
      (denUnit V.a₆ T.a₆ (K := K) (congrArg WeierstrassCurve.a₆ h))
  let n := Fintype.card (ResidueField R) - 1
  have hn : 0 < n := Nat.sub_pos_of_lt Fintype.one_lt_card
  refine ⟨m^n,by rw [Nat.cast_pow]; exact FiniteField.pow_card_sub_one_eq_one _ hm,?_⟩
  have hd := dvd_pow_self m hn.ne'
  unfold m at hd
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply dvd_trans _ hd
  all_goals repeat' first | exact dvd_mul_left _ _ | exact dvd_mul_right _ _ | apply dvd_mul_of_dvd_left

lemma scaled (V : WeierstrassCurve ℚ) (d : ℕ) (hd : d ≠ 0)
    (h : V.a₁.den ∣ d ∧ V.a₂.den ∣ d ∧ V.a₃.den ∣ d ∧ V.a₄.den ∣ d ∧ V.a₆.den ∣ d) :
    ∃ W : WeierstrassCurve ℤ, W.baseChange ℚ =
      (VariableChange.mk (Units.mk0 (d:ℚ) (by exact_mod_cast hd))⁻¹ 0 0 0) • V := by
  obtain ⟨a,ha⟩ := clearOne V.a₁ d h.1 0
  obtain ⟨b,hb⟩ := clearOne V.a₂ d h.2.1 1
  obtain ⟨c,hc⟩ := clearOne V.a₃ d h.2.2.1 2
  obtain ⟨e,he⟩ := clearOne V.a₄ d h.2.2.2.1 3
  obtain ⟨f,hf⟩ := clearOne V.a₆ d h.2.2.2.2 5
  refine ⟨⟨a,b,c,e,f⟩,?_⟩
  ext <;> simp [baseChange,variableChange_a₁,variableChange_a₂,variableChange_a₃,
    variableChange_a₄,variableChange_a₆,ha,hb,hc,he,hf]

end Clear

section Local
open IsDedekindDomain.HeightOneSpectrum
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma val_lt_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) < 1 ↔ residue R a = 0 :=
  (valuation_lt_one_iff_mem _ _).trans (residue_eq_zero_iff a).symm

private lemma val_one_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) = 1 ↔ residue R a ≠ 0 :=
  (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) a).ge_iff_eq.symm.trans <|
    not_lt.symm.trans (not_congr (val_lt_iff R a))
private lemma val_le_minimal (U : WeierstrassCurve K) [IsMinimal R U]
    (J : VariableChange K) [IsIntegral R (J • U)] :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (J • U).Δ ≤
      valuation K (IsDiscreteValuationRing.maximalIdeal R) U.Δ := by
  have hm := IsMinimal.val_Δ_maximal (R := R) (W := U)
  have hle : valuation_Δ_aux R (J • U) ≤ valuation_Δ_aux R ((1 : VariableChange K) • U) :=
    le_of_not_gt (fun h ↦ (maximalFor_iff_forall_gt.mp hm).2 h inferInstance)
  rw [one_smul] at hle
  change (valuation_Δ_aux R (J • U)).val ≤ (valuation_Δ_aux R U).val at hle
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hle


/-- Integral coordinate changes with unit scale preserve the discriminant valuation. -/
lemma preserve (M : WeierstrassCurve K) [M.IsMinimal R] (B : VariableChange R) :
    (B.map (algebraMap R K) • M).IsMinimal R := by
  let J := B.map (algebraMap R K)
  have hi : WeierstrassCurve.IsIntegral R (J • M) := by
    refine ⟨B • M.integralModel R,?_⟩
    rw [baseChange,← map_variableChange]
    exact congrArg (fun U => J • U) (baseChange_integralModel_eq R M).symm
  have hv : valuation K (IsDiscreteValuationRing.maximalIdeal R) (↑J.u⁻¹ : K) = 1 := by
    change valuation K _ (algebraMap R K (↑B.u⁻¹ : R)) = 1
    rw [val_one_iff,residue_ne_zero_iff_isUnit]
    exact (B.u⁻¹).isUnit
  refine ⟨(maximalFor_iff_forall_gt).mpr ⟨by rw [one_smul]; exact hi,?_⟩⟩
  intro L h hL
  rw [one_smul,← mul_smul] at h
  rw [← mul_smul] at hL
  apply not_lt_of_ge _ h
  change (valuation_Δ_aux R ((L*J) • M)).val ≤ (valuation_Δ_aux R (J • M)).val
  rw [valuation_Δ_aux_eq_of_isIntegral,valuation_Δ_aux_eq_of_isIntegral,
    variableChange_Δ M J,map_mul,map_pow,hv,one_pow,one_mul]
  exact val_le_minimal R M (L*J)

end Local

section Combine
variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type} [Field K] [Algebra ℚ K] [Algebra R K] [IsFractionRing R K]

lemma finishScale [Fintype (ResidueField R)] (V : WeierstrassCurve ℚ)
    (T : WeierstrassCurve R) (h : T.baseChange K = V.baseChange K)
    (hm : (V.baseChange K).IsMinimal R) :
    ∃ (W : WeierstrassCurve ℤ) (D : VariableChange ℚ),
      W.baseChange ℚ = D • V ∧ ((W.baseChange ℚ).baseChange K).IsMinimal R ∧
      W.baseChange (ResidueField R) = T.map (residue R) := by
  have cz : CharZero K := ⟨fun m n hmn => Nat.cast_injective (R := ℚ)
    ((algebraMap ℚ K).injective (by simpa only [map_natCast] using hmn))⟩
  obtain ⟨d,hd,dvd⟩ := clearScale V T h
  have nz : d ≠ 0 := by intro e; simp [e] at hd
  let D := VariableChange.mk (Units.mk0 (d:ℚ) (by exact_mod_cast nz))⁻¹ 0 0 0
  obtain ⟨W,hw⟩ := scaled V d nz dvd
  change W.baseChange ℚ = D • V at hw
  have u : IsUnit (d:R) := (residue_ne_zero_iff_isUnit _).mp (by rw [map_natCast,hd]; exact one_ne_zero)
  let U := VariableChange.mk u.unit⁻¹ 0 0 0
  have e : D.map (algebraMap ℚ K) = U.map (algebraMap R K) := by
    ext <;> simp [U,D,VariableChange.map]
  have eq : (W.baseChange ℚ).baseChange K = U.map (algebraMap R K) • V.baseChange K := by
    rw [hw,baseChange,← map_variableChange,e]; rfl
  refine ⟨W,D,hw,by rw [eq]; exact preserve R _ U,?_⟩
  have et : W.baseChange R = U • T := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    dsimp only
    rw [← map_variableChange]
    change (W.baseChange R).baseChange K = _ • T.baseChange K
    rw [h,← eq]
    ext <;> simp [baseChange]
  have red : U.map (residue R) = 1 := by
    ext <;> simp [U,VariableChange.map,VariableChange.one_def,hd]
  have hred := congrArg (fun A : WeierstrassCurve R => A.map (residue R)) et
  rw [← map_variableChange,red,one_smul] at hred
  rw [← hred]
  ext <;> simp [baseChange]

end Combine

end RationalModel
open RationalModel WeierstrassCurve IsDedekindDomain NumberField IsLocalRing

set_option maxHeartbeats 900000 in
theorem FiberProof.solutionInnerH1 : UnramifiedLift.H1 := by
  intro v inst R k E hE
  let K := v.adicCompletion ℚ
  let M := (E.baseChange K).minimal R
  let C := ((E.baseChange K).exists_isMinimal R).choose
  obtain ⟨A,B',hb,ha⟩ := approximate (v.denseRange_algebraMap ℚ) C
  let B : VariableChange R := B'
  change B.map (residue R) = 1 at hb
  change A.map (algebraMap ℚ K) = B.map (algebraMap R K) * C at ha
  let V := A • E
  let T := B • M.integralModel R
  have eq : V.baseChange K = B.map (algebraMap R K) • M := by
    unfold V
    rw [baseChange,← map_variableChange,ha,mul_smul]
    rfl
  have hm : (V.baseChange K).IsMinimal R := by
    rw [eq]
    exact preserve R M B
  have ht : T.baseChange K = V.baseChange K := by
    rw [eq]
    unfold T
    rw [baseChange,← map_variableChange]
    exact congrArg (fun U => B.map (algebraMap R K) • U) (baseChange_integralModel_eq R M)
  obtain ⟨W,D,hw,hmin,hred⟩ := finishScale R (K := K) V T ht hm
  refine ⟨W,by rw [hw]; infer_instance,hmin,?_,rationalIso _ _ (D*A) (by rw [mul_smul]; exact hw)⟩
  rw [hred]
  unfold T
  rw [← map_variableChange,hb,one_smul]
  rfl

end
end ProofInnerH1

section ProofInnerH2
/-
# Smooth specialization commutes with subtraction

The proof works with fractions whose denominators survive in the residue
field. We use both slope equations, which allows chords to specialize to
tangents. For vertical limits we work with the reciprocal slope. Translation
by an affine point handles the chart at infinity. All formulas work in
characteristics two and three as well.
-/

namespace SmoothSpecialization
open WeierstrassCurve
open scoped Classical
noncomputable section

structure Place (B L K : Type) [CommRing B] [Field L] [Field K] where
  j : B →+* L
  ρ : B →+* K
  inj : Function.Injective j

variable {B L K : Type} [CommRing B] [Field L] [Field K]

def Place.sp (π : Place B L K) (x : L) (a : K) : Prop :=
  ∃ b c : B, π.ρ c ≠ 0 ∧ x * π.j c = π.j b ∧ a * π.ρ c = π.ρ b

variable {π : Place B L K} {x y z w : L} {a b c d : K}

lemma Place.const (π : Place B L K) (u : B) : π.sp (π.j u) (π.ρ u) :=
  ⟨u,1,by simp,by simp,by simp⟩

lemma Place.zero (π : Place B L K) : π.sp 0 0 := by simpa using π.const 0
lemma Place.one (π : Place B L K) : π.sp 1 1 := by simpa using π.const 1
lemma Place.two (π : Place B L K) : π.sp 2 2 := by simpa [map_ofNat] using π.const 2
lemma Place.three (π : Place B L K) : π.sp 3 3 := by simpa [map_ofNat] using π.const 3
lemma Place.int (π : Place B L K) (n : ℤ) : π.sp n n := by simpa using π.const n

namespace Place.sp

lemma neg (hx : π.sp x a) : π.sp (-x) (-a) := by
  obtain ⟨u,v,hv,ex,ea⟩ := hx
  exact ⟨-u,v,hv,by rw [neg_mul,ex,map_neg],by rw [neg_mul,ea,map_neg]⟩

lemma mul (hx : π.sp x a) (hy : π.sp y b) : π.sp (x*y) (a*b) := by
  obtain ⟨u,v,hv,ex,ea⟩ := hx
  obtain ⟨s,t,ht,ey,eb⟩ := hy
  exact ⟨u*s,v*t,by rw [map_mul]; exact mul_ne_zero hv ht,
    by rw [map_mul,mul_mul_mul_comm,ex,ey,map_mul],
    by rw [map_mul,mul_mul_mul_comm,ea,eb,map_mul]⟩

lemma add (hx : π.sp x a) (hy : π.sp y b) : π.sp (x+y) (a+b) := by
  obtain ⟨u,v,hv,ex,ea⟩ := hx
  obtain ⟨s,t,ht,ey,eb⟩ := hy
  refine ⟨u*t+s*v,v*t,by rw [map_mul]; exact mul_ne_zero hv ht,?_,?_⟩
  · simp only [map_add,map_mul]
    linear_combination π.j t * ex + π.j v * ey
  · simp only [map_add,map_mul]
    linear_combination π.ρ t * ea + π.ρ v * eb

lemma sub (hx : π.sp x a) (hy : π.sp y b) : π.sp (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma pow (hx : π.sp x a) (n : ℕ) : π.sp (x^n) (a^n) := by
  induction n with
  | zero => simpa using π.one
  | succ n ih => simpa only [pow_succ] using ih.mul hx

lemma eq_zero (hx : π.sp 0 a) : a = 0 := by
  obtain ⟨u,v,hv,ex,ea⟩ := hx
  have hu : u = 0 := π.inj (by rw [← ex,zero_mul,map_zero])
  exact (mul_eq_zero.mp (by rw [ea,hu,map_zero] : a * π.ρ v = 0)).resolve_right hv

lemma ne_zero (hx : π.sp x a) (ha : a ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact ha hx.eq_zero

lemma unique (hx : π.sp x a) (hy : π.sp x b) : a = b := by
  have h := hx.sub hy
  rw [sub_self] at h
  exact sub_eq_zero.mp h.eq_zero

lemma ne (hx : π.sp x a) (hy : π.sp y b) (h : a ≠ b) : x ≠ y := by
  rintro rfl
  exact h (hx.unique hy)

lemma div (hx : π.sp x a) (hy : π.sp y b) (hb : b ≠ 0) :
    π.sp (x/y) (a/b) := by
  have hn := hy.ne_zero hb
  obtain ⟨u,v,hv,ex,ea⟩ := hx
  obtain ⟨s,t,ht,ey,eb⟩ := hy
  refine ⟨u*t,v*s,by rw [map_mul,← eb]; exact mul_ne_zero hv (mul_ne_zero hb ht),?_,?_⟩
  · rw [map_mul,map_mul,← ey,← ex]
    field_simp
  · rw [map_mul,map_mul,← eb,← ea]
    field_simp

end Place.sp

variable {E : Affine L} {D : Affine K}

structure Pair (π : Place B L K) (E : Affine L) (D : Affine K) : Prop where
  a₁ : π.sp E.a₁ D.a₁
  a₂ : π.sp E.a₂ D.a₂
  a₃ : π.sp E.a₃ D.a₃
  a₄ : π.sp E.a₄ D.a₄

variable (H : Pair π E D)

include H in
lemma Pair.negY (hx : π.sp x a) (hy : π.sp y b) :
    π.sp (E.negY x y) (D.negY a b) :=
  (hy.neg.sub (H.a₁.mul hx)).sub H.a₃

include H in
lemma Pair.addX {l : L} {m : K} (hx : π.sp x a) (hz : π.sp z c) (hl : π.sp l m) :
    π.sp (E.addX x z l) (D.addX a c m) :=
  ((((hl.pow 2).add (H.a₁.mul hl)).sub H.a₂).sub hx).sub hz

include H in
lemma Pair.addY {l : L} {m : K} (hx : π.sp x a) (hz : π.sp z c) (hy : π.sp y b)
    (hl : π.sp l m) : π.sp (E.addY x z y l) (D.addY a c b m) :=
  H.negY (H.addX hx hz hl) ((hl.mul ((H.addX hx hz hl).sub hx)).add hy)

def chordX (E : Affine L) (x z y : L) :=
  x^2+x*z+z^2+E.a₂*(x+z)+E.a₄-E.a₁*y

include H in
lemma Pair.chord (hx : π.sp x a) (hz : π.sp z c) (hy : π.sp y b) :
    π.sp (chordX E x z y) (chordX D a c b) :=
  (((((hx.pow 2).add (hx.mul hz)).add (hz.pow 2)).add
    (H.a₂.mul (hx.add hz))).add H.a₄).sub (H.a₁.mul hy)

variable [DecidableEq L] [DecidableEq K]

lemma slopeX (hx : E.Equation x y) (hz : E.Equation z w)
    (h : ¬(x = z ∧ y = E.negY z w)) : E.slope x z y w * (x-z) = y-w := by
  by_cases e : x = z
  · rw [Affine.Y_eq_of_Y_ne hx hz e (fun f => h ⟨e,f⟩),e,sub_self,mul_zero,sub_self]
  rw [Affine.slope_of_X_ne e,div_mul_cancel₀ _ (sub_ne_zero.mpr e)]

lemma slopeY (hx : E.Equation x y) (hz : E.Equation z w)
    (h : ¬(x = z ∧ y = E.negY z w)) :
    E.slope x z y w * (y-E.negY z w) = chordX E x z y := by
  by_cases e : x = z
  · have f : y ≠ E.negY z w := fun a => h ⟨e,a⟩
    obtain rfl := e
    obtain rfl := Affine.Y_eq_of_Y_ne hx hz rfl f
    rw [Affine.slope_of_Y_ne rfl f,div_mul_cancel₀ _ (sub_ne_zero.mpr f)]
    unfold chordX
    ring
  rw [Affine.slope_of_X_ne e,div_mul_eq_mul_div,(div_eq_iff (sub_ne_zero.mpr e))]
  rw [Affine.equation_iff] at hx hz
  unfold chordX Affine.negY
  linear_combination hx - hz

omit [DecidableEq L] [DecidableEq K] in
lemma Place.sp.transport {l : L} {m : K}
    (hx : π.sp x a) (hy : π.sp y b) (ha : a ≠ 0) (e : l*x = y) (f : m*a = b) :
    π.sp l m := by
  rw [(eq_div_iff (hx.ne_zero ha)).mpr e,(eq_div_iff ha).mpr f]
  exact hy.div hx ha

omit [DecidableEq L] [DecidableEq K] in
lemma Place.sp.reciprocal {l : L}
    (hx : π.sp x 0) (hy : π.sp y b) (hb : b ≠ 0) (e : l*x = y) :
    l ≠ 0 ∧ π.sp (1/l) 0 := by
  have ne := hy.ne_zero hb
  have hl : l ≠ 0 := by intro h; apply ne; rw [← e,h,zero_mul]
  have r : 1/l = x/y := by
    rw [div_eq_div_iff hl ne,one_mul,← e,mul_comm]
  exact ⟨hl,by simpa only [r,zero_div] using hx.div hy hb⟩

include H in
lemma Pair.ordinary (hx : π.sp x a) (hy : π.sp y b) (hz : π.sp z c) (hw : π.sp w d)
    (p : E.Equation x y) (q : E.Equation z w)
    (u : D.Equation a b) (v : D.Equation c d)
    (h : ¬(x = z ∧ y = E.negY z w)) (g : ¬(a = c ∧ b = D.negY c d)) :
    π.sp (E.slope x z y w) (D.slope a c b d) := by
  by_cases e : a = c
  · exact (hy.sub (H.negY hz hw)).transport (H.chord hx hz hy)
      (sub_ne_zero.mpr fun f => g ⟨e,f⟩) (slopeY p q h) (slopeY u v g)
  · exact (hx.sub hz).transport (hy.sub hw) (sub_ne_zero.mpr e) (slopeX p q h) (slopeX u v g)

include H in
omit [DecidableEq K] in
lemma Pair.vertical (hx : π.sp x a) (hy : π.sp y b) (hz : π.sp z c) (hw : π.sp w d)
    (p : E.Equation x y) (q : E.Equation z w)
    (u : D.Nonsingular a b)
    (h : ¬(x = z ∧ y = E.negY z w)) (g : a = c ∧ b = D.negY c d) :
    E.slope x z y w ≠ 0 ∧ π.sp (1 / E.slope x z y w) 0 := by
  obtain ⟨rfl,f⟩ := g
  by_cases e : b = d
  · subst d
    have m := hy.sub (H.negY hz hw)
    rw [sub_eq_zero.mpr f] at m
    have n : chordX D a a b ≠ 0 := by
      have ne := ((Affine.nonsingular_iff ..).mp u).2.resolve_right (not_not.mpr f)
      intro z'
      apply ne
      unfold chordX at z'
      linear_combination -z'
    exact m.reciprocal (H.chord hx hz hy) n (slopeY p q h)
  have m := hx.sub hz
  rw [sub_self] at m
  exact m.reciprocal (hy.sub hw) (sub_ne_zero.mpr e) (slopeX p q h)

def Near (π : Place B L K) (P : E.Point) : Prop :=
  P = 0 ∨ ∃ x y h, P = .some x y h ∧ y ≠ 0 ∧ π.sp (x/y) 0 ∧ π.sp (1/y) 0

def Lifts (π : Place B L K) (P : E.Point) (S : D.Point) : Prop :=
  ∃ x y h a b g, P = .some x y h ∧ S = .some a b g ∧ π.sp x a ∧ π.sp y b

def Graph (π : Place B L K) (P : E.Point) (S : D.Point) : Prop :=
  (Near π P ∧ S = 0) ∨ Lifts π P S

omit [DecidableEq L] [DecidableEq K] in
lemma nearRatio {t : L} (ht : t ≠ 0)
    (hx : π.sp (x*t^2) 1) (hy : π.sp (y*t^3) (-1)) (p : E.Nonsingular x y) :
    π.sp t 0 → Near π (.some x y p) := by
  intro m
  have ny := hy.ne_zero (neg_ne_zero.mpr one_ne_zero)
  have e := (mul_ne_zero_iff.mp ny).1
  refine Or.inr ⟨x,y,p,rfl,e,?_,?_⟩
  · have a := (hx.mul m).div hy (neg_ne_zero.mpr one_ne_zero)
    rw [mul_zero,zero_div,show x * t^2 * t / (y*t^3) = x/y by field_simp] at a
    exact a
  · have a := (m.pow 3).div hy (neg_ne_zero.mpr one_ne_zero)
    rw [zero_pow (by decide : 3 ≠ 0),zero_div,show t^3 / (y*t^3) = 1/y by field_simp] at a
    exact a

omit [DecidableEq L] [DecidableEq K] in
include H in
lemma Pair.nearOfVertical {l : L} (hl : l ≠ 0) (m : π.sp (1/l) 0)
    (hx : π.sp x a) (hy : π.sp y b) (hz : π.sp z c)
    (p : E.Nonsingular (E.addX x z l) (E.addY x z y l)) :
    Near π (.some _ _ p) := by
  let t := 1/l
  change π.sp t 0 at m
  have et : l*t = 1 := mul_one_div_cancel hl
  have nt : t ≠ 0 := one_div_ne_zero hl
  have ax : π.sp (E.addX x z l*t^2) 1 := by
    have e : E.addX x z l*t^2 = 1 + E.a₁*t - (E.a₂+x+z)*t^2 := by
      unfold Affine.addX
      linear_combination (l*t+1+E.a₁*t)*et
    rw [e]
    simpa using (π.one.add (H.a₁.mul m)).sub (((H.a₂.add hx).add hz).mul (m.pow 2))
  have ay : π.sp (E.addY x z y l*t^3) (-1) := by
    have e : E.addY x z y l*t^3 =
        -(E.addX x z l*t^2 - x*t^2 + y*t^3) - E.a₁*t*(E.addX x z l*t^2) - E.a₃*t^3 := by
      unfold Affine.addY Affine.negY Affine.negAddY
      linear_combination -((E.addX x z l-x)*t^2)*et
    rw [e]
    simpa using ((((ax.sub (hx.mul (m.pow 2))).add (hy.mul (m.pow 3))).neg.sub
      ((H.a₁.mul m).mul ax)).sub (H.a₃.mul (m.pow 3)))
  exact nearRatio nt ax ay p m

include H in
lemma Pair.affine {P Q : E.Point} {S T : D.Point}
    (p : Lifts π P S) (q : Lifts π Q T) : Graph π (P+Q) (S+T) := by
  obtain ⟨x,y,h,a,b,g,rfl,rfl,hx,hy⟩ := p
  obtain ⟨z,w,j,c,d,k,rfl,rfl,hz,hw⟩ := q
  by_cases e : x = z ∧ y = E.negY z w
  · obtain ⟨rfl,rfl⟩ := e
    obtain rfl := hx.unique hz
    have f := hy.unique (H.negY hz hw)
    rw [Affine.Point.add_of_Y_eq rfl rfl,Affine.Point.add_of_Y_eq rfl f]
    exact Or.inl ⟨Or.inl rfl,rfl⟩
  rw [Affine.Point.add_some e]
  by_cases f : a = c ∧ b = D.negY c d
  · obtain ⟨ne,m⟩ := H.vertical hx hy hz hw h.1 j.1 g e f
    exact Or.inl ⟨H.nearOfVertical ne m hx hy hz _,Affine.Point.add_of_Y_eq f.1 f.2⟩
  rw [Affine.Point.add_some f]
  have m := H.ordinary hx hy hz hw h.1 j.1 g.1 k.1 e f
  exact Or.inr ⟨_,_,_,_,_,_,rfl,rfl,H.addX hx hz m,H.addY hx hz hy m⟩

section Translation
omit [DecidableEq L] [DecidableEq K]

def A (E : Affine L) (x y : L) := 2*y + E.a₁*x + E.a₃
def C (E : Affine L) (x : L) := 3*x + E.a₂
def J (E : Affine L) (x y : L) := 3*x^2 + 2*E.a₂*x + E.a₄ - E.a₁*y

lemma translated (p : E.Equation x y) (q : E.Equation (x+z) (y+w)) :
    w^2 + E.a₁*z*w + A E x y*w = z^3 + C E x*z^2 + J E x y*z := by
  rw [Affine.equation_iff] at p q
  unfold A C J
  linear_combination q - p

lemma translateNear (hx : π.sp x a) (hy : π.sp y b) (nw : w ≠ 0)
    (h : π.sp (z/w) 0) (g : π.sp (1/w) 0) :
    w-y ≠ 0 ∧ π.sp ((z-x)/(w-y)) 0 ∧ π.sp (1/(w-y)) 0 := by
  have m : π.sp ((w-y)/w) 1 := by
    rw [sub_div,div_self nw]
    simpa [div_eq_mul_inv] using π.one.sub (hy.mul g)
  have ne : w-y ≠ 0 := (div_ne_zero_iff.mp (m.ne_zero one_ne_zero)).1
  have l : π.sp ((z-x)/w) 0 := by
    rw [sub_div]
    simpa [div_eq_mul_inv] using h.sub (hx.mul g)
  refine ⟨ne,?_,?_⟩
  · have t := l.div m one_ne_zero
    rw [div_one,show (z-x)/w/((w-y)/w) = (z-x)/(w-y) by field_simp] at t
    exact t
  · have t := g.div m one_ne_zero
    rw [div_one,show 1/w/((w-y)/w) = 1/(w-y) by field_simp] at t
    exact t

/- The translated equation after division by the square of the vertical
coordinate. The ratio z³/w² is a unit even though z and w may have poles. -/
include H in
lemma Pair.leading (hx : π.sp x a) (hy : π.sp y b) (nw : w ≠ 0)
    (h : π.sp (z/w) 0) (g : π.sp (1/w) 0)
    (p : E.Equation x y) (q : E.Equation (x+z) (y+w)) :
    π.sp (z*(z/w)^2) 1 := by
  have hA : π.sp (A E x y) (A D a b) := ((π.two.mul hy).add (H.a₁.mul hx)).add H.a₃
  have hC : π.sp (C E x) (C D a) := (π.three.mul hx).add H.a₂
  have hJ : π.sp (J E x y) (J D a b) :=
    (((π.three.mul (hx.pow 2)).add ((π.two.mul H.a₂).mul hx)).add H.a₄).sub (H.a₁.mul hy)
  have e : z*(z/w)^2 = 1 + E.a₁*(z/w) + A E x y*(1/w) -
      C E x*(z/w)^2 - J E x y*(z/w)*(1/w) := by
    field_simp
    linear_combination -translated p q
  rw [e]
  simpa using ((((π.one.add (H.a₁.mul h)).add (hA.mul g)).sub (hC.mul (h.pow 2))).sub
    ((hJ.mul h).mul g))

include H in
lemma Pair.translate (hx : π.sp x a) (hy : π.sp y b) (nw : w ≠ 0)
    (h : π.sp (z/w) 0) (g : π.sp (1/w) 0)
    (p : E.Equation x y) (q : E.Equation (x+z) (y+w)) :
    z ≠ 0 ∧ π.sp (E.addX x (x+z) (w/z)) a ∧ π.sp (E.addY x (x+z) y (w/z)) b := by
  have unit := H.leading hx hy nw h g p q
  have nz : z ≠ 0 := (mul_ne_zero_iff.mp (unit.ne_zero one_ne_zero)).1
  have hA : π.sp (A E x y) (A D a b) := ((π.two.mul hy).add (H.a₁.mul hx)).add H.a₃
  have hJ : π.sp (J E x y) (J D a b) :=
    (((π.three.mul (hx.pow 2)).add ((π.two.mul H.a₂).mul hx)).add H.a₄).sub (H.a₁.mul hy)
  let r := E.addX x (x+z) (w/z)
  have ratio : (w/z)*(r-x) = (J E x y*(z/w)-A E x y)/(z*(z/w)^2) := by
    unfold r Affine.addX
    field_simp
    have t := translated p q
    unfold C at t
    linear_combination t
  have mul : π.sp ((w/z)*(r-x)) (-(A D a b)) := by
    rw [ratio]
    simpa using ((hJ.mul h).sub hA).div unit one_ne_zero
  have hr : π.sp r a := by
    have m := (h.mul mul).add hx
    rw [show z/w*(w/z*(r-x))+x = r by field_simp; ring,zero_mul,zero_add] at m
    exact m
  refine ⟨nz,hr,?_⟩
  have ay := H.negY hr (mul.add hy)
  rw [show D.negY a (-(A D a b)+b) = b by unfold Affine.negY A; ring] at ay
  exact ay

end Translation

include H in
omit [DecidableEq K] in
lemma Pair.mixed {P Q : E.Point} {S : D.Point}
    (p : Lifts π P S) (q : Near π Q) : Lifts π (P+Q) S := by
  rcases q with rfl|⟨z,w,j,rfl,nw,h,g⟩
  · rwa [add_zero]
  obtain ⟨x,y,i,a,b,k,rfl,rfl,hx,hy⟩ := p
  obtain ⟨nw',h',g'⟩ := translateNear hx hy nw h g
  have t : E.Equation (x+(z-x)) (y+(w-y)) := by simpa using j.1
  obtain ⟨nz,ax,ay⟩ := H.translate hx hy nw' h' g' i.1 t
  rw [add_sub_cancel] at ax ay
  have ne := (sub_ne_zero.mp nz).symm
  rw [Affine.Point.add_of_X_ne ne]
  have sl : E.slope x z y w = (w-y)/(z-x) := by
    rw [Affine.slope_of_X_ne ne,← neg_div_neg_eq,neg_sub,neg_sub]
  rw [← sl] at ax ay
  exact ⟨_,_,_,_,_,_,rfl,rfl,ax,ay⟩

omit [DecidableEq L] [DecidableEq K] in
include H in
lemma Pair.neg {P : E.Point} {S : D.Point} (p : Graph π P S) : Graph π (-P) (-S) := by
  rcases p with ⟨p,rfl⟩|⟨x,y,i,a,b,j,rfl,rfl,hx,hy⟩
  · refine Or.inl ⟨?_,rfl⟩
    rcases p with rfl|⟨x,y,i,rfl,ny,hx,hy⟩
    · exact Or.inl rfl
    have t : π.sp (E.negY x y/y) (-1) := by
      unfold Affine.negY
      rw [sub_div,sub_div,neg_div,div_self ny,mul_div_assoc]
      simpa [div_eq_mul_inv] using (π.one.neg.sub (H.a₁.mul hx)).sub (H.a₃.mul hy)
    have nz : E.negY x y ≠ 0 :=
      (div_ne_zero_iff.mp (t.ne_zero (neg_ne_zero.mpr one_ne_zero))).1
    rw [Affine.Point.neg_some]
    refine Or.inr ⟨_,_,_,rfl,nz,?_,?_⟩
    · have m := hx.div t (neg_ne_zero.mpr one_ne_zero)
      rw [zero_div,show x/y/(E.negY x y/y) = x/E.negY x y by field_simp] at m
      exact m
    · have m := hy.div t (neg_ne_zero.mpr one_ne_zero)
      rw [zero_div,show 1/y/(E.negY x y/y) = 1/E.negY x y by field_simp] at m
      exact m
  · rw [Affine.Point.neg_some,Affine.Point.neg_some]
    exact Or.inr ⟨_,_,_,_,_,_,rfl,rfl,hx,H.negY hx hy⟩

omit [DecidableEq L] [DecidableEq K] in
include H in
lemma Pair.negLift {P : E.Point} {S : D.Point} (p : Lifts π P S) :
    Lifts π (-P) (-S) := by
  obtain ⟨x,y,i,a,b,j,rfl,rfl,hx,hy⟩ := p
  rw [Affine.Point.neg_some,Affine.Point.neg_some]
  exact ⟨_,_,_,_,_,_,rfl,rfl,hx,H.negY hx hy⟩

include H in
lemma Pair.add (aux : ∃ (U : E.Point) (V : D.Point), Lifts π U V)
    {P Q : E.Point} {S T : D.Point} (p : Graph π P S) (q : Graph π Q T) :
    Graph π (P+Q) (S+T) := by
  rcases p with ⟨p,rfl⟩|p <;> rcases q with ⟨q,rfl⟩|q
  · obtain ⟨U,V,h⟩ := aux
    have t := H.affine (H.mixed h p) (H.mixed (H.negLift h) q)
    rw [show U+P+(-U+Q) = P+Q by abel,add_neg_cancel] at t
    rwa [zero_add]
  · rw [add_comm P,zero_add]
    exact Or.inr (H.mixed q p)
  · rw [add_zero]
    exact Or.inr (H.mixed p q)
  · exact H.affine p q

section Existence
omit [DecidableEq L] [DecidableEq K]

open Polynomial
lemma atX [IsAlgClosed K] (D : Affine K) (x : K) : ∃ y, D.Equation x y := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root
    (X^2 + Polynomial.C (D.a₁*x+D.a₃)*X - Polynomial.C (x^3+D.a₂*x^2+D.a₄*x+D.a₆))
    (by apply ne_of_eq_of_ne (b := (2 : WithBot ℕ)) <;> first | norm_num1; done | compute_degree!)
  refine ⟨y,?_⟩
  rw [Affine.equation_iff]
  simp only [IsRoot.def,eval_sub,eval_add,eval_pow,eval_mul,eval_X,eval_C] at hy
  linear_combination hy

/-- The fibers at 0 and 1 cannot both consist of singular points. -/
lemma affinePoint [IsAlgClosed K] (D : Affine K) : ∃ S : D.Point, S ≠ 0 := by
  obtain ⟨y,p⟩ := atX D 0
  obtain ⟨w,q⟩ := atX D 1
  by_cases h : D.Nonsingular 0 y
  · exact ⟨.some _ _ h,Affine.Point.some_ne_zero h⟩
  by_cases g : D.Nonsingular 1 w
  · exact ⟨.some _ _ g,Affine.Point.some_ne_zero g⟩
  rw [Affine.nonsingular_iff',and_iff_right p] at h
  rw [Affine.nonsingular_iff',and_iff_right q] at g
  push Not at h g
  rw [Affine.equation_iff] at p q
  exfalso
  apply one_ne_zero (α := K)
  linear_combination 2*q - 2*p - (w-y)*(h.2+g.2) - h.1 - g.1

end Existence

end
end SmoothSpecialization

open SmoothSpecialization WeierstrassCurve
open UnramifiedLift
open scoped Classical

theorem FiberProof.solutionInnerH2 : UnramifiedLift.H2 := by
  intro v inst R k Q ρ hq ho hr W hw hm X Y sp near lifts G P S T V p q
  let L := AlgebraicClosure ℚ
  let K := AlgebraicClosure k
  let B := integralClosure ℤ L
  let π : Place B L K := ⟨algebraMap B L,ρ,fun _ _ h => Subtype.ext h⟩
  let E := (W.baseChange ℚ).toAffine.baseChange L
  let D := (W.baseChange k).toAffine.baseChange K
  have H : Pair π E D := by
    constructor
    · simpa [E,D,toAffine,baseChange] using π.int W.a₁
    · simpa [E,D,toAffine,baseChange] using π.int W.a₂
    · simpa [E,D,toAffine,baseChange] using π.int W.a₃
    · simpa [E,D,toAffine,baseChange] using π.int W.a₄
  obtain ⟨U,hu⟩ := affinePoint D
  obtain ⟨A,_,ha⟩ := smoothLift v Q ρ hq ho hr W hw hm U hu
  have aux : ∃ (A : E.Point) (U : D.Point), Lifts π A U := ⟨A,U,ha⟩
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact H.add aux p (H.neg q)
end ProofInnerH2

section ProofInnerH4
/-
# Division in the kernel of specialization

Use the quotient by negation with parameter z = 1/x at infinity. The symmetric
addition formula gives the linear term n² for multiplication by n on this quotient.
Simple roots lift in the localization of the algebraic integers, and the two signs
are handled separately, including the case of a target of order two.
-/
noncomputable section
namespace FormalDivision
open WeierstrassCurve
open scoped Classical

section Duplication
variable {F : Type} [Field F] (W : WeierstrassCurve F)

lemma twiceDen {x y : F} (h : W.toAffine.Equation x y) :
    (y - W.toAffine.negY x y)^2 =
      4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆ := by
  rw [Affine.equation_iff] at h
  simp only [Affine.negY,toAffine,b₂,b₄,b₆] at *
  linear_combination 4 * h

lemma twiceX {x y : F} (h : W.toAffine.Equation x y) (hy : y ≠ W.toAffine.negY x y) :
    (y - W.toAffine.negY x y)^2 * W.toAffine.addX x x (W.toAffine.slope x x y y) =
      x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈ := by
  rw [Affine.equation_iff] at h
  rw [Affine.slope_of_Y_ne rfl hy, Affine.addX]
  have nz := sub_ne_zero.mpr hy
  field_simp
  simp only [Affine.negY,toAffine,b₄,b₆,b₈] at *
  linear_combination -(W.a₁^2+4*W.a₂+8*x)*h

end Duplication

section Distinct
variable {F : Type} [Field F] (W : WeierstrassCurve F)

def k (x : F) := W.a₁*x+W.a₃
def cubic (x : F) := x^3+W.a₂*x^2+W.a₄*x+W.a₆
def cross (x z : F) := cubic W x+cubic W z-(W.a₂+x+z)*(x-z)^2

lemma chord {x z y w : F} (h : W.toAffine.Equation x y) (g : W.toAffine.Equation z w)
    (hx : x ≠ z) :
    (x-z)^2 * W.toAffine.addX x z (W.toAffine.slope x z y w) =
      cross W x z - y*k W z - (k W x+2*y)*w := by
  rw [Affine.equation_iff] at h g
  rw [Affine.slope_of_X_ne hx,Affine.addX]
  have nz := sub_ne_zero.mpr hx
  field_simp
  simp only [toAffine,cross,cubic,k] at *
  linear_combination h+g

lemma distinct {x z y w : F} (h : W.toAffine.Equation x y) (g : W.toAffine.Equation z w)
    (hx : x ≠ z) :
    let a := W.toAffine.addX x z (W.toAffine.slope x z y w)
    let b := W.toAffine.addX x z (W.toAffine.slope x z y (W.toAffine.negY z w))
    (x-z)^2 * (a*b) = (x*z)^2 - W.b₄*(x*z) - W.b₆*(x+z) - W.b₈ ∧
    (x-z)^2 * (a+b) = 2*(x+z)*(x*z)+W.b₂*(x*z)+W.b₄*(x+z)+W.b₆ := by
  intro a b
  have ha : (x-z)^2*a = _ := chord W h g hx
  have hb : (x-z)^2*b = _ := chord W h ((Affine.equation_neg _ _).mpr g) hx
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hx))
    rw [show (x-z)^2*((x-z)^2*(a*b)) = ((x-z)^2*a)*((x-z)^2*b) by ring,ha,hb]
    have h' : y^2+k W x*y=cubic W x := by
      rw [Affine.equation_iff] at h
      simp only [k,cubic,toAffine] at *
      linear_combination h
    have g' : w^2+k W z*w=cubic W z := by
      rw [Affine.equation_iff] at g
      simp only [k,cubic,toAffine] at *
      linear_combination g
    rw [show W.toAffine.negY z w = -(w+k W z) by simp [Affine.negY,k,toAffine]; ring]
    calc
      _ = cross W x z ^ 2 + cross W x z*k W x*k W z - cubic W x*k W z ^ 2 -
          (k W x ^ 2 + 4*cubic W x)*cubic W z := by
        linear_combination -(k W z ^ 2+4*cubic W z)*h' - (k W x + 2*y)^2*g'
      _ = _ := by unfold cross cubic k b₄ b₆ b₈; ring
  · rw [mul_add,ha,hb]
    simp only [cross,cubic,k,Affine.negY,toAffine,b₂,b₄,b₆]
    ring

end Distinct

section Coordinate
variable {F : Type} [Field F] {W : WeierstrassCurve F}

def zed : W.toAffine.Point → F
  | .zero => 0
  | .some x _ _ => x⁻¹

def good : W.toAffine.Point → Prop
  | .zero => True
  | .some x _ _ => x ≠ 0

lemma zed_neg (P : W.toAffine.Point) : zed (-P) = zed P := by
  cases P <;> rfl

lemma good_neg (P : W.toAffine.Point) : good (-P) ↔ good P := by
  cases P <;> rfl

lemma zed_eq {P Q : W.toAffine.Point} (hp : good P) (hq : good Q) (h : zed P = zed Q) :
    P = Q ∨ P = -Q := by
  rcases P with _|⟨x,y,hx⟩ <;> rcases Q with _|⟨a,b,ha⟩
  · exact Or.inl rfl
  · exact (inv_ne_zero (show a ≠ 0 from hq) h.symm).elim
  · exact (inv_ne_zero (show x ≠ 0 from hp) h).elim
  obtain rfl : x = a := inv_injective h
  rcases Affine.Y_eq_of_X_eq hx.1 ha.1 rfl with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zed_surj [IsAlgClosed F] [W.IsElliptic] (u : F) :
    ∃ P : W.toAffine.Point, good P ∧ zed P = u := by
  by_cases hu : u = 0
  · exact ⟨0,True.intro,hu.symm⟩
  let x := u⁻¹
  open Polynomial in
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_root
      (X^2 + C (W.a₁*x+W.a₃)*X - C (x^3+W.a₂*x^2+W.a₄*x+W.a₆))
      (by apply ne_of_eq_of_ne (b := (2:WithBot ℕ)) <;> first | norm_num1; done | compute_degree!)
  have ns : W.toAffine.Nonsingular x y := by
    rw [← Affine.equation_iff_nonsingular, Affine.equation_iff]
    simp [Polynomial.IsRoot.def] at hy
    simp only [toAffine]
    linear_combination hy
  exact ⟨.some x y ns, inv_ne_zero hu, inv_inv u⟩

def sd (W : WeierstrassCurve F) (a b : F) :=
  1 - W.b₄*(a*b) - W.b₆*((a+b)*(a*b)) - W.b₈*(a*b)^2

def sn (W : WeierstrassCurve F) (a b : F) :=
  2*(a+b) + W.b₂*(a*b) + W.b₄*((a+b)*(a*b)) + W.b₆*(a*b)^2

lemma zed_double (P : W.toAffine.Point) (hp : good P)
    (hs : sd W (zed P) (zed P) ≠ 0) :
    good (P+P) ∧ sd W (zed P) (zed P) * zed (P+P) = sn W (zed P) (zed P) := by
  rcases P with _|⟨x,y,h⟩
  · simp [show Affine.Point.zero = (0 : W.toAffine.Point) from rfl]
    exact ⟨True.intro, by change sd W 0 0 * 0 = sn W 0 0; simp [sn]⟩
  have hx : x ≠ 0 := hp
  have den : x^4 * sn W x⁻¹ x⁻¹ = (y-W.toAffine.negY x y)^2 := by
    rw [twiceDen W h.1]
    unfold sn
    field_simp
    ring
  by_cases hy : y = W.toAffine.negY x y
  · rw [Affine.Point.add_of_Y_eq rfl hy]
    refine ⟨True.intro,?_⟩
    change sd W x⁻¹ x⁻¹ * 0 = sn W x⁻¹ x⁻¹
    apply mul_left_cancel₀ (pow_ne_zero 4 hx)
    rw [den,sub_eq_zero.mpr hy]
    ring
  rw [Affine.Point.add_of_Y_ne hy]
  let a := W.toAffine.addX x x (W.toAffine.slope x x y y)
  have eq : sd W x⁻¹ x⁻¹ = sn W x⁻¹ x⁻¹ * a := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hx)
    rw [← mul_assoc (x^4) (sn _ _ _) a,den]
    unfold a
    rw [twiceX W h.1 hy]
    unfold sd
    field_simp
    ring
  have ha : a ≠ 0 := by
    intro hz
    exact hs (eq.trans (by rw [hz,mul_zero]))
  refine ⟨ha,?_⟩
  change sd W x⁻¹ x⁻¹ * a⁻¹ = sn W x⁻¹ x⁻¹
  rw [eq,mul_inv_cancel_right₀ ha]

lemma zed_distinct {x z y w : F} (h : W.toAffine.Nonsingular x y)
    (g : W.toAffine.Nonsingular z w) (hx : x ≠ 0) (hz : z ≠ 0) (ne : x ≠ z)
    (hs : sd W x⁻¹ z⁻¹ ≠ 0) :
    let P : W.toAffine.Point := .some x y h
    let Q : W.toAffine.Point := .some z w g
    good (P+Q) ∧ good (P-Q) ∧
    sd W x⁻¹ z⁻¹ * (zed (P+Q)+zed (P-Q)) = sn W x⁻¹ z⁻¹ := by
  dsimp only
  rw [sub_eq_add_neg,Affine.Point.neg_some,Affine.Point.add_of_X_ne ne,Affine.Point.add_of_X_ne ne]
  let a := W.toAffine.addX x z (W.toAffine.slope x z y w)
  let b := W.toAffine.addX x z (W.toAffine.slope x z y (W.toAffine.negY z w))
  obtain ⟨hab,hsum⟩ := distinct W h.1 g.1 ne
  have hp : (x*z)^2*sd W x⁻¹ z⁻¹ = (x-z)^2*(a*b) := by
    rw [hab]
    unfold sd
    field_simp
    ring
  have ht : (x*z)^2*sn W x⁻¹ z⁻¹ = (x-z)^2*(a+b) := by
    rw [hsum]
    unfold sn
    field_simp
    ring
  have h1 := pow_ne_zero 2 (mul_ne_zero hx hz)
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
    (show (x-z)^2*(a*b) ≠ 0 by rw [← hp]; exact mul_ne_zero h1 hs)).2
  refine ⟨ha,hb,?_⟩
  change sd W x⁻¹ z⁻¹ * (a⁻¹+b⁻¹) = _
  apply mul_left_cancel₀ h1
  rw [← mul_assoc,hp,ht]
  field_simp
  ring

lemma zed_sym (P Q : W.toAffine.Point) (hp : good P) (hq : good Q)
    (hs : sd W (zed P) (zed Q) ≠ 0) :
    good (P+Q) ∧ good (P-Q) ∧
    sd W (zed P) (zed Q) * (zed (P+Q)+zed (P-Q)) = sn W (zed P) (zed Q) := by
  by_cases eq : zed P = zed Q
  · rcases zed_eq hp hq eq with e|e
    · subst Q
      obtain ⟨h,g⟩ := zed_double P hp hs
      refine ⟨h,by rw [sub_self]; exact True.intro,?_⟩
      rw [sub_self,show zed (0 : W.toAffine.Point) = 0 from rfl,add_zero,g]
    · subst P
      rw [zed_neg] at hs
      obtain ⟨h,g⟩ := zed_double Q hq hs
      rw [zed_neg,neg_add_cancel,show -Q-Q = -(Q+Q) by abel,good_neg,zed_neg]
      refine ⟨True.intro,h,?_⟩
      rw [show zed (0 : W.toAffine.Point) = 0 from rfl,zero_add,g]
  by_cases a : P = 0
  · subst P
    rw [zero_add,zero_sub,good_neg,zed_neg,show zed (0 : W.toAffine.Point) = 0 from rfl]
    exact ⟨hq,hq,by unfold sn sd; ring⟩
  by_cases b : Q = 0
  · subst Q
    rw [add_zero,sub_zero,show zed (0 : W.toAffine.Point) = 0 from rfl]
    exact ⟨hp,hp,by unfold sn sd; ring⟩
  rcases P with _|⟨x,y,h⟩
  · exact (a rfl).elim
  rcases Q with _|⟨z,w,g⟩
  · exact (b rfl).elim
  exact zed_distinct h g hp hq (fun e => eq (congrArg Inv.inv e)) hs

end Coordinate

open Polynomial

structure Place (A F k : Type) [CommRing A] [IsDomain A] [Field F] [Field k] where
  i : A →+* F
  r : A →+* k
  inj : Function.Injective i
  splits : ∀ p : A[X], p.Monic → p.Splits

namespace Place
variable {A F k : Type} [CommRing A] [IsDomain A] [Field F] [Field k]
  (D : Place A F k)

/-- Value of a fraction after reduction at the chosen prime. -/
def spec (x : F) (a : k) : Prop :=
  ∃ b c : A, D.r c ≠ 0 ∧ x*D.i c = D.i b ∧ a*D.r c = D.r b

lemma ne {x : A} (h : D.r x ≠ 0) : D.i x ≠ 0 :=
  (map_ne_zero_iff _ D.inj).mpr (fun e => h (e ▸ map_zero _))

lemma integral (b : A) : D.spec (D.i b) (D.r b) :=
  ⟨b,1,by simp,by simp,by simp⟩

lemma zero : D.spec 0 0 := by simpa using D.integral 0
lemma one : D.spec 1 1 := by simpa using D.integral 1
lemma nat (n : ℕ) : D.spec n n := by simpa using D.integral n

lemma liftMonic {p : A[X]} (hm : p.Monic) (x : k) (hx : p.eval₂ D.r x = 0) :
    ∃ y, D.r y = x ∧ p.eval y = 0 := by
  have ne := (hm.map D.r).ne_zero
  have mem := (mem_roots ne).mpr (show (p.map D.r).IsRoot x from (eval_map _ _).trans hx)
  rw [(D.splits _ hm).roots_map_of_ne_zero ne,Multiset.mem_map] at mem
  obtain ⟨y,hy,e⟩ := mem
  exact ⟨y,e,isRoot_of_mem_roots hy⟩

lemma rootIntegral {p : A[X]} (hm : p.Monic) (x : F) (hx : p.eval₂ D.i x = 0) :
    ∃ y, D.i y = x := by
  have ne := (hm.map D.i).ne_zero
  have mem := (mem_roots ne).mpr (show (p.map D.i).IsRoot x from (eval_map _ _).trans hx)
  rw [(D.splits _ hm).roots_map_of_ne_zero ne,Multiset.mem_map] at mem
  obtain ⟨y,_,e⟩ := mem
  exact ⟨y,e⟩

namespace spec
variable {D} {x y : F} {a b : k}

lemma nonzero (h : D.spec x a) (ha : a ≠ 0) : x ≠ 0 := by
  obtain ⟨u,v,hv,hx,hu⟩ := h
  intro e
  exact D.ne (show D.r u ≠ 0 by rw [← hu]; exact mul_ne_zero ha hv)
    (by rw [← hx,e,zero_mul])

lemma add (h : D.spec x a) (g : D.spec y b) : D.spec (x+y) (a+b) := by
  obtain ⟨u,v,hv,hx,ha⟩ := h
  obtain ⟨s,t,ht,hy,hb⟩ := g
  refine ⟨u*t+s*v,v*t,by rw [map_mul]; exact mul_ne_zero hv ht,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,← hx,← hy]; ring
  · rw [map_add,map_mul,map_mul,map_mul,← ha,← hb]; ring

lemma neg (h : D.spec x a) : D.spec (-x) (-a) := by
  obtain ⟨u,v,hv,hx,ha⟩ := h
  exact ⟨-u,v,hv,by rw [neg_mul,hx,map_neg],by rw [neg_mul,ha,map_neg]⟩

lemma sub (h : D.spec x a) (g : D.spec y b) : D.spec (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma mul (h : D.spec x a) (g : D.spec y b) : D.spec (x*y) (a*b) := by
  obtain ⟨u,v,hv,hx,ha⟩ := h
  obtain ⟨s,t,ht,hy,hb⟩ := g
  refine ⟨u*s,v*t,by rw [map_mul]; exact mul_ne_zero hv ht,?_,?_⟩
  · rw [map_mul,map_mul,← hx,← hy]; ring
  · rw [map_mul,map_mul,← ha,← hb]; ring

lemma inv (h : D.spec x a) (ha : a ≠ 0) : D.spec x⁻¹ a⁻¹ := by
  have hx := h.nonzero ha
  obtain ⟨u,v,hv,e,f⟩ := h
  exact ⟨v,u,by rw [← f]; exact mul_ne_zero ha hv,by rw [← e,inv_mul_cancel_left₀ hx],
    by rw [← f,inv_mul_cancel_left₀ ha]⟩

lemma div (h : D.spec x a) (g : D.spec y b) (hb : b ≠ 0) : D.spec (x/y) (a/b) :=
  by simpa only [div_eq_mul_inv] using h.mul (g.inv hb)

lemma pow (h : D.spec x a) (n : ℕ) : D.spec (x^n) (a^n) := by
  induction n with
  | zero => simpa using D.one
  | succ n ih => simpa only [pow_succ] using ih.mul h

lemma eval (h : D.spec x a) (p : A[X]) : D.spec (p.eval₂ D.i x) (p.eval₂ D.r a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval₂_add] using hp.add hq
  | monomial n c => simpa only [eval₂_monomial] using (D.integral c).mul (h.pow n)

/-- A divided difference through two small arguments specializes to the derivative at zero. -/
lemma diff (h : D.spec x 0) (g : D.spec y 0) (p : A[X]) :
    ∃ s, D.spec s (p.derivative.eval₂ D.r 0) ∧
      p.eval₂ D.i x - p.eval₂ D.i y = (x-y)*s := by
  induction p using Polynomial.induction_on with
  | C c => exact ⟨0,by simpa using D.zero,by simp⟩
  | add p q hp hq =>
    obtain ⟨s,hs,e⟩ := hp
    obtain ⟨t,ht,f⟩ := hq
    exact ⟨s+t,by simpa using hs.add ht,by rw [eval₂_add,eval₂_add]; linear_combination e+f⟩
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc]
    obtain ⟨s,hs,e⟩ := ih
    let q := C c * X^n
    refine ⟨q.eval₂ D.i x + s*y,?_,?_⟩
    · simpa [q,derivative_mul] using (h.eval q).add (hs.mul g)
    · unfold q
      simp only [eval₂_mul,eval₂_X] at e ⊢
      linear_combination y*e

end spec

omit [IsDomain A] in
lemma reflectEval {L : Type} [Field L] (j : A →+* L) (p : A[X]) (a : L) (ha : a ≠ 0) :
    (X^(p.natDegree+1)+reflect p.natDegree p).eval₂ j a =
      a^p.natDegree*(a+p.eval₂ j a⁻¹) := by
  let inv := invertibleOfNonzero (inv_ne_zero ha)
  have e := eval₂_reflect_mul_pow j a⁻¹ p.natDegree p le_rfl
  rw [invOf_eq_inv,inv_inv,inv_pow] at e
  rw [eval₂_add,eval₂_pow,eval₂_X,← e]
  have nz := pow_ne_zero p.natDegree ha
  rw [pow_succ,mul_add,← mul_assoc, mul_comm (a^p.natDegree) ((reflect p.natDegree p).eval₂ j a),
    mul_assoc,mul_inv_cancel₀ nz,mul_one]

lemma simple (p : A[X]) (h : p.eval₂ D.r 0 = 0)
    (g : p.derivative.eval₂ D.r 0 ≠ 0) :
    ∃! x, D.spec x 0 ∧ p.eval₂ D.i x = 0 := by
  let c := p.coeff 0
  let q := p.divX
  have dec : p = X*q+C c := (X_mul_divX_add p).symm
  have hc : D.r c = 0 := by rw [dec] at h; simpa using h
  have hq : q.eval₂ D.r 0 ≠ 0 := by rw [dec] at g; simpa [derivative_mul] using g
  let f := q.comp (C c * X)
  let G := X^(f.natDegree+1)+reflect f.natDegree f
  have hm : G.Monic := by
    apply monic_X_pow_add
    apply degree_le_natDegree.trans_lt
    have t : (reflect f.natDegree f).natDegree ≤ f.natDegree := by
      simpa using (natDegree_reflect_le (N := f.natDegree) (p := f))
    exact_mod_cast Nat.lt_succ_of_le t
  have hG : G.eval₂ D.r (-(q.eval₂ D.r 0)) = 0 := by
    rw [reflectEval D.r f _ (neg_ne_zero.mpr hq)]
    simp only [f,eval₂_comp,eval₂_mul,eval₂_C,hc,zero_mul,neg_add_cancel,mul_zero]
  obtain ⟨b,hb,eb⟩ := D.liftMonic hm _ hG
  have hr : D.r b ≠ 0 := by rw [hb]; exact neg_ne_zero.mpr hq
  have hi := D.ne hr
  have gx : G.eval₂ D.i (D.i b) = 0 := by rw [eval₂_at_apply,eb,map_zero]
  rw [reflectEval D.i f _ hi] at gx
  have e := (mul_eq_zero.mp gx).resolve_left (pow_ne_zero _ hi)
  rw [show f = _ from (rfl : f = q.comp (C c * X)),eval₂_comp,eval₂_mul,eval₂_C,eval₂_X,← div_eq_mul_inv] at e
  let x := D.i c / D.i b
  have sx : D.spec x 0 := by simpa [x,hc] using (D.integral c).div (D.integral b) hr
  have ex : p.eval₂ D.i x = 0 := by
    rw [dec,eval₂_add,eval₂_mul,eval₂_X,eval₂_C]
    change x*q.eval₂ D.i x + D.i c = 0
    have hxb : x*D.i b = D.i c := div_mul_cancel₀ _ hi
    change D.i b+q.eval₂ D.i x = 0 at e
    linear_combination x*e-hxb
  refine ⟨x,⟨sx,ex⟩,?_⟩
  rintro y ⟨sy,ey⟩
  obtain ⟨s,hs,t⟩ := sy.diff sx p
  rw [ex,ey,sub_zero] at t
  exact sub_eq_zero.mp ((mul_eq_zero.mp t.symm).resolve_right (hs.nonzero g))

lemma smallQuad {x s t : F} (hs : D.spec s 0) (ht : D.spec t 0)
    (h : x^2 = s*x+t) : D.spec x 0 := by
  obtain ⟨a,b,hb,es,ea⟩ := hs
  obtain ⟨c,d,hd,et,ec⟩ := ht
  let p := X^2 - (C (a*d)*X+C (c*d*b^2))
  have hm : p.Monic := monic_X_pow_sub (by compute_degree!)
  obtain ⟨y,hy⟩ := D.rootIntegral hm (x*D.i (b*d)) (by
    simp only [p,eval₂_sub,eval₂_pow,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,
      map_mul,map_pow,← es,← et]
    linear_combination (D.i b * D.i d)^2*h)
  have eq : y^2 = a*d*y+c*d*b^2 := by
    apply D.inj
    rw [map_pow,map_add,map_mul,map_mul,map_mul,map_mul,map_pow,hy,map_mul,← es,← et]
    linear_combination (D.i b * D.i d)^2*h
  have hz : D.r y = 0 := by
    have e := congrArg D.r eq
    simp [← ea,← ec] at e
    exact e
  exact ⟨y,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,hy.symm,by simp [hz]⟩

end Place

section Near
variable {A F k : Type} [CommRing A] [IsDomain A] [Field F] [Field k]
  (D : Place A F k) (W : WeierstrassCurve A)

def near (P : (W.map D.i).toAffine.Point) : Prop :=
  P = 0 ∨ ∃ x y h, P = .some x y h ∧ y ≠ 0 ∧ D.spec (x/y) 0 ∧ D.spec (1/y) 0

lemma inverseX {x y : F} (h : (W.map D.i).toAffine.Equation x y)
    (hy : y ≠ 0) (hx : D.spec (x/y) 0) (hw : D.spec (1/y) 0) :
    x ≠ 0 ∧ D.spec x⁻¹ 0 := by
  let t := x/y
  let w := 1/y
  let u := 1 + D.i W.a₁*t + D.i W.a₃*w - D.i W.a₂*t^2 - D.i W.a₄*t*w - D.i W.a₆*w^2
  have su : D.spec u 1 := by
    simpa [u,t,w] using
      (((((D.one.add ((D.integral W.a₁).mul hx)).add ((D.integral W.a₃).mul hw)).sub
        ((D.integral W.a₂).mul (hx.pow 2))).sub (((D.integral W.a₄).mul hx).mul hw)).sub
        ((D.integral W.a₆).mul (hw.pow 2)))
  have hu := su.nonzero one_ne_zero
  have eq : w*u = t^3 := by
    rw [Affine.equation_iff] at h
    simp only [toAffine,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆] at h
    unfold u t w
    field_simp
    linear_combination h
  have nz : x ≠ 0 := by
    intro ex
    exact mul_ne_zero (one_div_ne_zero hy) hu (by rw [eq]; simp [t,ex])
  refine ⟨nz,?_⟩
  have eu : x⁻¹ = t^2/u := by
    rw [eq_div_iff hu]
    apply mul_left_cancel₀ (one_div_ne_zero hy)
    change w*(x⁻¹*u) = w*t^2
    rw [← mul_assoc,mul_comm w _,mul_assoc,eq]
    unfold t w
    field_simp
  rw [eu]
  simpa [t] using (hx.pow 2).div su one_ne_zero

lemma fromInverseX {x y : F} (h : (W.map D.i).toAffine.Equation x y)
    (hx : x ≠ 0) (hz : D.spec x⁻¹ 0) :
    y ≠ 0 ∧ D.spec (x/y) 0 ∧ D.spec (1/y) 0 := by
  let u := 1+D.i W.a₂*x⁻¹+D.i W.a₄*(x⁻¹)^2+D.i W.a₆*(x⁻¹)^3
  let v := D.i W.a₁+D.i W.a₃*x⁻¹
  have su : D.spec u 1 := by
    simpa [u] using
      (((D.one.add ((D.integral W.a₂).mul hz)).add
        ((D.integral W.a₄).mul (hz.pow 2))).add ((D.integral W.a₆).mul (hz.pow 3)))
  have hu := su.nonzero one_ne_zero
  have eq : y^2 + v*x*y = x^3*u := by
    rw [Affine.equation_iff] at h
    simp only [toAffine,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆] at h
    unfold v u
    field_simp
    linear_combination h
  have hy : y ≠ 0 := by
    intro e
    exact mul_ne_zero (pow_ne_zero 3 hx) hu (by rw [← eq,e]; ring)
  have hs : D.spec (v*x⁻¹/u) 0 := by
    simpa [v] using (((D.integral W.a₁).add ((D.integral W.a₃).mul hz)).mul hz).div su one_ne_zero
  have ht : D.spec (x⁻¹/u) 0 := by simpa using hz.div su one_ne_zero
  have t : D.spec (x/y) 0 := D.smallQuad hs ht (by
    field_simp
    linear_combination -eq)
  exact ⟨hy,t,by simpa [div_eq_mul_inv,hx,mul_assoc,← mul_assoc] using hz.mul t⟩

lemma near_iff (P : (W.map D.i).toAffine.Point) :
    near D W P ↔ good P ∧ D.spec (zed P) 0 := by
  constructor
  · rintro (rfl|⟨x,y,h,rfl,hy,hx,hw⟩)
    · exact ⟨True.intro,D.zero⟩
    · exact inverseX D W h.1 hy hx hw
  · rcases P with _|⟨x,y,h⟩
    · exact fun _ => Or.inl rfl
    · rintro ⟨hx,hz⟩
      exact Or.inr ⟨x,y,h,rfl,fromInverseX D W h.1 hx hz⟩

end Near

section Recurrence
variable {A F k : Type} [CommRing A] [IsDomain A] [Field F] [Field k]
  (D : Place A F k) (W : WeierstrassCurve A)

def den (p q : A[X]) :=
  q^2 - C W.b₄*(p*X)*q - C W.b₆*((p+q*X)*(p*X)) - C W.b₈*(p*X)^2

def num (p q : A[X]) :=
  C 2*(p+q*X)*q + C W.b₂*(p*X)*q + C W.b₄*((p+q*X)*(p*X)) + C W.b₆*(p*X)^2

lemma denEval (p q : A[X]) (t : F) (hq : q.eval₂ D.i t ≠ 0) :
    (den W p q).eval₂ D.i t =
      (q.eval₂ D.i t)^2 * sd (W.map D.i) (p.eval₂ D.i t / q.eval₂ D.i t) t := by
  simp only [den,eval₂_pow,eval₂_sub,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,
    sd,map_b₄,map_b₆,map_b₈]
  field_simp

lemma numEval (p q : A[X]) (t : F) (hq : q.eval₂ D.i t ≠ 0) :
    (num W p q).eval₂ D.i t =
      (q.eval₂ D.i t)^2 * sn (W.map D.i) (p.eval₂ D.i t / q.eval₂ D.i t) t := by
  simp only [num,eval₂_pow,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,
    sn,map_b₂,map_b₄,map_b₆]
  rw [map_ofNat]
  field_simp

lemma residueEval {p : A[X]} (h : p.eval 0 = 1) {x : F} (hx : D.spec x 0) :
    p.eval₂ D.i x ≠ 0 := by
  apply (hx.eval p).nonzero
  rw [← map_zero D.r,eval₂_at_apply,h,map_one,map_zero]
  exact one_ne_zero

structure Represents (n : ℕ) (p q : A[X]) : Prop where
  p0 : p.eval 0 = 0
  dp : p.derivative.eval 0 = (n:A)^2
  q0 : q.eval 0 = 1
  value : ∀ P : (W.map D.i).toAffine.Point, good P → D.spec (zed P) 0 →
    good (n • P) ∧ zed (n • P) = p.eval₂ D.i (zed P) / q.eval₂ D.i (zed P)

lemma nextCoord {n : ℕ} {p q u v : A[X]}
    (h : Represents D W n u v) (g : Represents D W (n+1) p q) :
    Represents D W (n+2) (num W p q*v-u*den W p q) (v*den W p q) := by
  have d0 : (den W p q).eval 0 = 1 := by simp [den,g.q0]
  have n0 : (num W p q).eval 0 = 0 := by simp [num,g.p0]
  have dn : (num W p q).derivative.eval 0 = 2*((n+1:A)^2+1) := by
    simp [num,derivative_mul,derivative_pow,g.q0,g.p0,g.dp]
  refine ⟨by simp [h.p0,n0],?_,by simp [d0,h.q0],?_⟩
  · simp [derivative_mul,h.p0,h.q0,h.dp,n0,d0,dn]
    ring
  intro P hp hx
  obtain ⟨hg,eg⟩ := g.value P hp hx
  obtain ⟨_,eh⟩ := h.value P hp hx
  have qne := residueEval D g.q0 hx
  have vne := residueEval D h.q0 hx
  have dne := residueEval D d0 hx
  have ed := denEval D W p q _ qne
  have en := numEval D W p q _ qne
  rw [← eg] at ed en
  rw [ed] at dne
  have sne := (mul_ne_zero_iff.mp dne).2
  obtain ⟨ok,_,eq⟩ := zed_sym _ _ hg hp sne
  rw [show (n+2) • P = (n+1) • P + P from succ_nsmul _ _]
  refine ⟨ok,?_⟩
  rw [show (n+1) • P-P = n • P by rw [succ_nsmul,add_sub_cancel_right],eh] at eq
  rw [eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,en,ed]
  field_simp
  field_simp at eq
  linear_combination eq

lemma represents (n : ℕ) : ∃ p q, Represents D W n p q := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨0,1,by simp,by simp,by simp,?_⟩
    intro P _ _
    rw [zero_smul]
    exact ⟨True.intro,by change (0:F) = _; simp⟩
  | one =>
    refine ⟨X,1,by simp,by simp,by simp,?_⟩
    intro P hp _
    simpa using hp
  | more n hu hp =>
    obtain ⟨u,v,h⟩ := hu
    obtain ⟨p,q,g⟩ := hp
    exact ⟨_,_,nextCoord D W h g⟩

end Recurrence

section Division
variable {A F k : Type} [CommRing A] [IsDomain A] [Field F] [Field k]
    (D : Place A F k) (W : WeierstrassCurve A)

lemma ratioRoot {n : ℕ} (hn : (n:k) ≠ 0) {p q : A[X]}
    (rep : Represents D W n p q) {t : F} (ht : D.spec t 0) :
    ∃! x, D.spec x 0 ∧ p.eval₂ D.i x / q.eval₂ D.i x = t := by
  obtain ⟨b,c,hc,hb,e⟩ := ht
  let f := C c*p-C b*q
  have hv : f.eval₂ D.r 0 = 0 := by
    rw [← map_zero D.r,eval₂_at_apply]
    simp [f,rep.p0,← e]
  have hd : f.derivative.eval₂ D.r 0 ≠ 0 := by
    rw [← map_zero D.r,eval₂_at_apply]
    simp [f,derivative_mul,rep.dp,← e,hc,hn]
  have iff (x : F) (h : D.spec x 0) :
      f.eval₂ D.i x = 0 ↔ p.eval₂ D.i x / q.eval₂ D.i x = t := by
    have qne := residueEval D rep.q0 h
    unfold f
    rw [eval₂_sub,eval₂_mul,eval₂_mul,eval₂_C,eval₂_C,← hb,sub_eq_zero,div_eq_iff qne]
    rw [show t * D.i c * q.eval₂ D.i x = D.i c * (t*q.eval₂ D.i x) by ring]
    exact mul_right_inj' (D.ne hc)
  obtain ⟨x,⟨hx,hf⟩,unique⟩ := D.simple f hv hd
  refine ⟨x,⟨hx,(iff x hx).mp hf⟩,?_⟩
  rintro y ⟨hy,hg⟩
  exact unique y ⟨hy,(iff y hy).mpr hg⟩

lemma signs {n : ℕ} (hn : (n:k) ≠ 0)
    {P T S : (W.map D.i).toAffine.Point} (hP : near D W P)
    (hT : near D W T) (hS : near D W S)
    (e : n • T = P) (f : n • S = P) : T = S ∨ T = -S := by
  rw [near_iff] at hP hT hS
  obtain ⟨p,q,rep⟩ := represents D W n
  obtain ⟨_,et⟩ := rep.value T hT.1 hT.2
  obtain ⟨_,es⟩ := rep.value S hS.1 hS.2
  rw [e] at et
  rw [f] at es
  apply zed_eq hT.1 hS.1
  exact (ratioRoot D W hn rep hP.2).unique ⟨hT.2,et.symm⟩ ⟨hS.2,es.symm⟩

lemma signSelf {G : Type} [AddCommGroup G] (P : G) (h : P = -P) (n : ℕ) :
    n • P = 0 ∨ n • P = P := by
  induction n with
  | zero => exact Or.inl (zero_smul _ _)
  | succ n ih =>
    rw [succ_nsmul]
    rcases ih with e|e
    · exact Or.inr (by rw [e,zero_add])
    · exact Or.inl (by rw [e]; exact eq_neg_iff_add_eq_zero.mp h)

lemma uniqueDivision {n : ℕ} (hn : (n:k) ≠ 0)
    {P T S : (W.map D.i).toAffine.Point} (hP : near D W P)
    (hT : near D W T) (hS : near D W S)
    (e : n • T = P) (f : n • S = P) : T = S := by
  rcases signs D W hn hP hT hS e f with eq|eq
  · exact eq
  have self : P = -P := e.symm.trans (by rw [eq,smul_neg,f])
  have same (h : n • P = P) (X : (W.map D.i).toAffine.Point)
      (hx : near D W X) (ex : n • X = P) : X = P := by
    rcases signs D W hn hP hx hP ex h with a|a
    · exact a
    · exact a.trans self.symm
  have hfix : n • P = P := by
    rcases signSelf P self n with a|a
    · have h0 : near D W 0 := Or.inl rfl
      have he : P = 0 := by
        simpa using signs D W hn h0 hP h0 a (smul_zero n)
      rw [he,smul_zero]
    · exact a
  exact (same hfix T hT e).trans (same hfix S hS f).symm

lemma division [IsAlgClosed F] [(W.map D.i).IsElliptic] {n : ℕ} (hn : (n:k) ≠ 0)
    {P : (W.map D.i).toAffine.Point} (hP : near D W P) :
    ∃! T, near D W T ∧ n • T = P := by
  have hp := (near_iff D W P).mp hP
  obtain ⟨p,q,rep⟩ := represents D W n
  obtain ⟨t,⟨ht,hz⟩,_⟩ := ratioRoot D W hn rep hp.2
  obtain ⟨T,gt,rfl⟩ := zed_surj (W := W.map D.i) t
  have hT := (near_iff D W T).mpr ⟨gt,ht⟩
  obtain ⟨g,e⟩ := rep.value T gt ht
  obtain ⟨U,hu,eu⟩ : ∃ U, near D W U ∧ n • U = P := by
    rcases zed_eq g hp.1 (e.trans hz) with a|a
    · exact ⟨T,hT,a⟩
    · exact ⟨-T,(near_iff D W _).mpr ⟨(good_neg T).mpr gt,by rw [zed_neg]; exact ht⟩,
        by rw [smul_neg,a,neg_neg]⟩
  exact ⟨U,⟨hu,eu⟩,fun S hs => uniqueDivision D W hn hP hs.1 hu hs.2 eu⟩

end Division
lemma splitIntegral (p : (integralClosure ℤ (AlgebraicClosure ℚ))[X]) (hm : p.Monic) :
    p.Splits := by
  let L := AlgebraicClosure ℚ
  let B := integralClosure ℤ L
  let i := algebraMap B L
  apply Splits.of_splits_map_of_injective (i := i) (fun _ _ h => Subtype.ext h)
    (IsAlgClosed.splits _)
  intro x hx
  have h : IsIntegral B x := ⟨p,hm,by
    rw [← eval_map]
    exact isRoot_of_mem_roots hx⟩
  exact ⟨⟨x,isIntegral_trans x h⟩,rfl⟩


lemma notZero {A k : Type} [CommRing A] [Field k]
    (Q : Ideal A) (ρ : A →+* k) (hr : RingHom.ker ρ = Q) (p : ℕ) (hp : p.Prime)
    (ho : Q.LiesOver (Ideal.span {(p : ℤ)})) (ℓ : ℕ) (hl : ℓ.Prime) (ne : ℓ ≠ p) :
    (ℓ:k) ≠ 0 := by
  intro h
  have e : (ℓ:ℤ) ∈ Ideal.span {(p:ℤ)} := by
    rw [ho.over]
    change algebraMap ℤ A (ℓ : ℤ) ∈ Q
    rw [← hr,RingHom.mem_ker]
    simpa using h
  rw [Ideal.mem_span_singleton] at e
  exact ne ((Nat.prime_dvd_prime_iff_eq hp hl).mp (by exact_mod_cast e)).symm

end FormalDivision
open FormalDivision WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum
open scoped Classical

theorem FiberProof.solutionInnerH4 : UnramifiedLift.H4 := by
  intro v inst R k Q ρ _ ho hr W hw _
  let L := AlgebraicClosure ℚ
  let A := integralClosure ℤ L
  let D : Place A L (AlgebraicClosure k) :=
    ⟨algebraMap A L,ρ,fun _ _ e => Subtype.ext e,splitIntegral⟩
  let V := W.baseChange A
  have eq : (W.baseChange ℚ).toAffine.baseChange L = V.map D.i := by
    ext <;> simp [V,toAffine,baseChange]
  have he : ((W.baseChange ℚ).toAffine.baseChange L).IsElliptic := by
    change ((W.baseChange ℚ).map (algebraMap ℚ L)).IsElliptic
    infer_instance
  rw [eq] at he
  dsimp only
  rw [eq]
  intro ℓ hl ne P hP
  have hn := notZero Q ρ hr (primesEquiv v).val (primesEquiv v).property ho ℓ hl ne
  exact division D V hn hP

end
end ProofInnerH4

section ProofOuterH2
/-
# Cardinality of prime-to-characteristic torsion

The symmetric addition formula gives coprime polynomials representing
x(nP), of degrees n² and at most n²-1. Away from the characteristic the
Wronskian is nonzero, so the generic finite fiber has n² distinct roots.
Pick the target away from the two-torsion and translate back to the kernel.
-/
noncomputable section
namespace TorsionDegree
open WeierstrassCurve
open scoped Classical

section Duplication
variable {F : Type} [Field F] (W : WeierstrassCurve F)

lemma twiceDen {x y : F} (h : W.toAffine.Equation x y) :
    (y - W.toAffine.negY x y)^2 =
      4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆ := by
  rw [Affine.equation_iff] at h
  simp only [Affine.negY,toAffine,b₂,b₄,b₆] at *
  linear_combination 4 * h

lemma twiceX [DecidableEq F] {x y : F} (h : W.toAffine.Equation x y) (hy : y ≠ W.toAffine.negY x y) :
    (y - W.toAffine.negY x y)^2 * W.toAffine.addX x x (W.toAffine.slope x x y y) =
      x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈ := by
  rw [Affine.equation_iff] at h
  rw [Affine.slope_of_Y_ne rfl hy, Affine.addX]
  have nz := sub_ne_zero.mpr hy
  field_simp
  simp only [Affine.negY,toAffine,b₄,b₆,b₈] at *
  linear_combination -(W.a₁^2+4*W.a₂+8*x)*h

end Duplication

section Distinct
variable {F : Type} [Field F] (W : WeierstrassCurve F)

def k (x : F) := W.a₁*x+W.a₃
def cubic (x : F) := x^3+W.a₂*x^2+W.a₄*x+W.a₆
def cross (x z : F) := cubic W x+cubic W z-(W.a₂+x+z)*(x-z)^2

lemma chord [DecidableEq F] {x z y w : F} (h : W.toAffine.Equation x y) (g : W.toAffine.Equation z w)
    (hx : x ≠ z) :
    (x-z)^2 * W.toAffine.addX x z (W.toAffine.slope x z y w) =
      cross W x z - y*k W z - (k W x+2*y)*w := by
  rw [Affine.equation_iff] at h g
  rw [Affine.slope_of_X_ne hx,Affine.addX]
  have nz := sub_ne_zero.mpr hx
  field_simp
  simp only [toAffine,cross,cubic,k] at *
  linear_combination h+g

lemma distinct [DecidableEq F] {x z y w : F} (h : W.toAffine.Equation x y) (g : W.toAffine.Equation z w)
    (hx : x ≠ z) :
    let a := W.toAffine.addX x z (W.toAffine.slope x z y w)
    let b := W.toAffine.addX x z (W.toAffine.slope x z y (W.toAffine.negY z w))
    (x-z)^2 * (a*b) = (x*z)^2 - W.b₄*(x*z) - W.b₆*(x+z) - W.b₈ ∧
    (x-z)^2 * (a+b) = 2*(x+z)*(x*z)+W.b₂*(x*z)+W.b₄*(x+z)+W.b₆ := by
  intro a b
  have ha : (x-z)^2*a = _ := chord W h g hx
  have hb : (x-z)^2*b = _ := chord W h ((Affine.equation_neg _ _).mpr g) hx
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hx))
    rw [show (x-z)^2*((x-z)^2*(a*b)) = ((x-z)^2*a)*((x-z)^2*b) by ring,ha,hb]
    have h' : y^2+k W x*y=cubic W x := by
      rw [Affine.equation_iff] at h
      simp only [k,cubic,toAffine] at *
      linear_combination h
    have g' : w^2+k W z*w=cubic W z := by
      rw [Affine.equation_iff] at g
      simp only [k,cubic,toAffine] at *
      linear_combination g
    rw [show W.toAffine.negY z w = -(w+k W z) by simp [Affine.negY,k,toAffine]; ring]
    calc
      _ = cross W x z ^ 2 + cross W x z*k W x*k W z - cubic W x*k W z ^ 2 -
          (k W x ^ 2 + 4*cubic W x)*cubic W z := by
        linear_combination -(k W z ^ 2+4*cubic W z)*h' - (k W x + 2*y)^2*g'
      _ = _ := by unfold cross cubic k b₄ b₆ b₈; ring
  · rw [mul_add,ha,hb]
    simp only [cross,cubic,k,Affine.negY,toAffine,b₂,b₄,b₆]
    ring

end Distinct

section Coordinates
variable {F : Type} [Field F] {W : WeierstrassCurve F}

/-- The canonical representatives of the x-coordinate, with [1:0] at infinity. -/
def num : W.toAffine.Point → F
  | .zero => 1
  | .some x _ _ => x

def den : W.toAffine.Point → F
  | .zero => 0
  | .some _ _ _ => 1

lemma num_neg (P : W.toAffine.Point) : num (-P) = num P := by cases P <;> rfl
lemma den_neg (P : W.toAffine.Point) : den (-P) = den P := by cases P <;> rfl

def Rep (P : W.toAffine.Point) (a b : F) := ∃ t : F, t ≠ 0 ∧ a = t*num P ∧ b = t*den P

def Sym (P Q : W.toAffine.Point) (a b c : F) :=
  ∃ t : F, t ≠ 0 ∧ a = t*(num P*num Q) ∧
    b = t*(num P*den Q+den P*num Q) ∧ c = t*(den P*den Q)

lemma Sym.swapNeg {P Q : W.toAffine.Point} {a b c : F} (h : Sym P Q a b c) :
    Sym (-Q) (-P) a b c := by
  obtain ⟨t,ht,ha,hb,hc⟩ := h
  refine ⟨t,ht,?_,?_,?_⟩ <;> simp only [ha,hb,hc,num_neg,den_neg] <;> ring

lemma doubleRoot {x y : F} (h : W.toAffine.Nonsingular x y) (hy : y = W.toAffine.negY x y) :
    x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈ ≠ 0 := by
  have e := h.1
  rw [Affine.equation_iff] at e
  have a : W.a₁*y ≠ 3*x^2+2*W.a₂*x+W.a₄ :=
    ((Affine.nonsingular_iff ..).mp h).2.resolve_right (not_not.mpr hy)
  let m := 3*x^2+2*W.a₂*x+W.a₄-W.a₁*y
  let n := y-W.toAffine.negY x y
  have f : m^2+W.a₁*m*n-(W.a₂+2*x)*n^2 =
      x^4-W.b₄*x^2-2*W.b₆*x-W.b₈ := by
    simp only [m,n,Affine.negY,toAffine,b₄,b₆,b₈] at *
    linear_combination -(W.a₁^2+4*W.a₂+8*x)*e
  have hn : n = 0 := sub_eq_zero.mpr hy
  rw [← f,hn,mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,sub_zero]
  exact pow_ne_zero _ (sub_ne_zero.mpr a.symm)

variable [DecidableEq F]

lemma diagonal {x y : F} (h : W.toAffine.Nonsingular x y) :
    let P : W.toAffine.Point := .some x y h
    Sym (P+P) (P-P) (x^4-W.b₄*x^2-2*W.b₆*x-W.b₈)
      (4*x^3+W.b₂*x^2+2*W.b₄*x+W.b₆) 0 := by
  intro P
  rw [sub_self,← twiceDen W h.1]
  unfold P
  by_cases e : y = W.toAffine.negY x y
  · rw [Affine.Point.add_self_of_Y_eq e,sub_eq_zero.mpr e]
    refine ⟨_,doubleRoot h e,?_,?_,?_⟩ <;>
      simp [num,den]
  rw [Affine.Point.add_self_of_Y_ne e]
  refine ⟨_,pow_ne_zero 2 (sub_ne_zero.mpr e),?_,?_,?_⟩
  · simpa [num] using (twiceX W h.1 e).symm
  · simp [num,den]
  · simp [den]

lemma step0 (P : W.toAffine.Point) {x y : F} (h : W.toAffine.Nonsingular x y) :
    let Q : W.toAffine.Point := .some x y h
    let a := num P
    let b := den P
    Sym (P+Q) (P-Q)
      ((a*x)^2 - W.b₄*(a*x)*b - W.b₆*(a+x*b)*b - W.b₈*b^2)
      (2*(a*x)*(a+x*b)+W.b₂*(a*x)*b+W.b₄*(a+x*b)*b+W.b₆*b^2)
      ((a-x*b)^2) := by
  intro Q
  cases P with
  | zero =>
    rw [← Affine.Point.zero_def,zero_add,zero_sub]
    exact ⟨1,one_ne_zero,by simp [Q,num,den,pow_two],
      by simp [Q,num,den]; ring,by simp [Q,num,den]⟩
  | some z w g =>
    dsimp only [num,den]
    by_cases e : z = x
    · subst z
      have t : Sym (Q+Q) (Q-Q)
          ((x*x)^2 - W.b₄*(x*x)*1 - W.b₆*(x+x*1)*1 - W.b₈*1^2)
          (2*(x*x)*(x+x*1)+W.b₂*(x*x)*1+W.b₄*(x+x*1)*1+W.b₆*1^2)
          ((x-x*1)^2) := by
        convert diagonal h using 1 <;> ring
      rcases Affine.Y_eq_of_X_eq g.1 h.1 rfl with rfl|rfl
      · exact t
      have r := t.swapNeg
      rw [show -(Q-Q) = -Q+Q by abel,show -(Q+Q) = -Q-Q by abel] at r
      exact r
    unfold Q
    rw [Affine.Point.add_of_X_ne e,sub_eq_add_neg,Affine.Point.neg_some,
      Affine.Point.add_of_X_ne e]
    obtain ⟨u,v⟩ := distinct W g.1 h.1 e
    refine ⟨_,pow_ne_zero 2 (sub_ne_zero.mpr e),?_,?_,?_⟩ <;> simp only [num,den]
    · linear_combination -u
    · linear_combination -v
    · ring

lemma step {P : W.toAffine.Point} {x y a b : F} (h : W.toAffine.Nonsingular x y)
    (r : Rep P a b) :
    let Q : W.toAffine.Point := .some x y h
    Sym (P+Q) (P-Q)
      ((a*x)^2 - W.b₄*(a*x)*b - W.b₆*(a+x*b)*b - W.b₈*b^2)
      (2*(a*x)*(a+x*b)+W.b₂*(a*x)*b+W.b₄*(a+x*b)*b+W.b₆*b^2)
      ((a-x*b)^2) := by
  intro Q
  obtain ⟨k,hk,rfl,rfl⟩ := r
  obtain ⟨t,ht,u,v,w⟩ := step0 P h
  refine ⟨k^2*t,mul_ne_zero (pow_ne_zero _ hk) ht,?_,?_,?_⟩ <;> unfold Q
  · linear_combination k^2*u
  · linear_combination k^2*v
  · linear_combination k^2*w

end Coordinates

section Extraction
variable {F : Type} [Field F] {W : WeierstrassCurve F}

def left (a b c u v r s : F) := r*(1+s*v)*a + s^2*(b*v-c*u)
def right (a b c u v r s : F) := s*(1+r*u)*c + r^2*(b*u-a*v)

/-- Given a symmetric pair of projective points and a primitive representative
[u:v] of the second, extract a representative of the first without division. -/
lemma extract {P Q : W.toAffine.Point} {a b c u v r s : F}
    (h : Sym P Q a b c) (g : Rep Q u v) (e : r*u+s*v = 1) :
    Rep P (left a b c u v r s) (right a b c u v r s) ∧
      left a b c u v r s * u = a ∧
      left a b c u v r s * v + right a b c u v r s * u = b := by
  obtain ⟨t,ht,rfl,rfl,rfl⟩ := h
  obtain ⟨k,hk,rfl,rfl⟩ := g
  have X : left (t*(num P*num Q)) (t*(num P*den Q+den P*num Q)) (t*(den P*den Q))
      (k*num Q) (k*den Q) r s = t/k * num P := by
    apply mul_right_cancel₀ hk
    rw [mul_right_comm (t/k),div_mul_cancel₀ _ hk]
    unfold left
    linear_combination t*num P*(1+s*(k*den Q))*e
  have Y : right (t*(num P*num Q)) (t*(num P*den Q+den P*num Q)) (t*(den P*den Q))
      (k*num Q) (k*den Q) r s = t/k * den P := by
    apply mul_right_cancel₀ hk
    rw [mul_right_comm (t/k),div_mul_cancel₀ _ hk]
    unfold right
    linear_combination t*den P*(1+r*(k*num Q))*e
  rw [X,Y]
  exact ⟨⟨_,div_ne_zero ht hk,rfl,rfl⟩,by field_simp,by field_simp⟩

end Extraction

open Polynomial
variable {F : Type} [Field F] {W : WeierstrassCurve F}

lemma ordinate [IsAlgClosed F] [W.IsElliptic] (x : F) :
    ∃ y, W.toAffine.Nonsingular x y := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root
    (X^2 + C (W.a₁*x+W.a₃)*X - C (x^3+W.a₂*x^2+W.a₄*x+W.a₆))
    (by apply ne_of_eq_of_ne (b := (2:WithBot ℕ)) <;> first | norm_num1; done | compute_degree!)
  refine ⟨y,?_⟩
  rw [← Affine.equation_iff_nonsingular,Affine.equation_iff]
  simp [Polynomial.IsRoot.def] at hy
  simp only [toAffine]
  linear_combination hy

def prod (W : WeierstrassCurve F) (N D : F[X]) :=
  (N*X)^2 - C W.b₄*(N*X)*D - C W.b₆*(N+X*D)*D - C W.b₈*D^2

def sum (W : WeierstrassCurve F) (N D : F[X]) :=
  2*(N*X)*(N+X*D)+C W.b₂*N*(X*D)+C W.b₄*(N+X*D)*D+C W.b₆*D^2

def discr (N D : F[X]) := (N-X*D)^2

section Polynomials
variable [DecidableEq F] {N D U V : F[X]} {n : ℕ}

def HasX (W : WeierstrassCurve F) (n : ℕ) (N D : F[X]) : Prop :=
  ∀ x y (h : W.toAffine.Nonsingular x y),
    Rep (n • (Affine.Point.some x y h)) (N.eval x) (D.eval x)

lemma HasX.coprime [W.IsElliptic] [IsAlgClosed F]
    (h : HasX W n N D) : IsCoprime N D := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F N D).mpr
  intro x
  obtain ⟨y,g⟩ := ordinate (W := W) x
  obtain ⟨t,ht,e,f⟩ := h x y g
  simp only [coe_aeval_eq_eval,e,f]
  cases n • Affine.Point.some x y g <;> simp [num,den,ht]

lemma HasX.next [W.IsElliptic] [IsAlgClosed F]
    (h : HasX W n U V) (g : HasX W (n+1) N D) :
    ∃ A B : F[X], HasX W (n+2) A B ∧
      A*U = prod W N D ∧ A*V+B*U = sum W N D := by
  obtain ⟨r,s,e⟩ := h.coprime
  let a := prod W N D
  let b := sum W N D
  let c := discr N D
  let A := r*(1+s*V)*a + s^2*(b*V-c*U)
  let B := s*(1+r*U)*c + r^2*(b*U-a*V)
  have point (x y : F) (p : W.toAffine.Nonsingular x y) :
      Rep ((n+2) • Affine.Point.some x y p) (A.eval x) (B.eval x) ∧
        (A*U).eval x = a.eval x ∧ (A*V+B*U).eval x = b.eval x := by
    let P := Affine.Point.some x y p
    have symm : Sym ((n+2) • P) (n • P) (a.eval x) (b.eval x) (c.eval x) := by
      have t := step p (g x y p)
      change Sym ((n+1) • P + P) ((n+1) • P - P) _ _ _ at t
      rw [← succ_nsmul,show (n+1) • P - P = n • P by rw [succ_nsmul,add_sub_cancel_right]] at t
      simpa [a,b,c,prod,sum,discr,mul_assoc] using t
    have ee := congrArg (eval x) e
    simp only [eval_add,eval_mul,eval_one] at ee
    simpa only [A,B,eval_mul,eval_add,eval_one,eval_pow,eval_sub,left,right,P] using
      extract symm (h x y p) ee
  refine ⟨A,B,fun x y p => (point x y p).1,Polynomial.funext ?_,Polynomial.funext ?_⟩
  · intro x
    obtain ⟨y,p⟩ := ordinate (W := W) x
    exact (point x y p).2.1
  · intro x
    obtain ⟨y,p⟩ := ordinate (W := W) x
    exact (point x y p).2.2

end Polynomials

section Degrees

/-- The coefficient at the indicated bound may vanish when the characteristic
divides a multiplication index. -/
def Top (f : F[X]) (d : ℕ) (c : F) := f.natDegree ≤ d ∧ f.coeff d = c

namespace Top

variable {f g : F[X]} {m n : ℕ} {a b : F}

lemma loose (h : f.natDegree < n) : Top f n 0 :=
  ⟨h.le,coeff_eq_zero_of_natDegree_lt h⟩

lemma raise (h : Top f n a) (hn : n < m) : Top f m 0 :=
  loose (h.1.trans_lt hn)

lemma degree (h : Top f n a) (ha : a ≠ 0) : f.natDegree = n :=
  le_antisymm h.1 (le_natDegree_of_ne_zero (h.2 ▸ ha : f.coeff n ≠ 0))

lemma ne (h : Top f n a) (ha : a ≠ 0) : f ≠ 0 := by
  intro e; exact ha (by rw [← h.2,e,coeff_zero])

lemma cst (a : F) : Top (C a) 0 a := by simp [Top]
lemma var : Top (X : F[X]) 1 1 := by simp [Top]

lemma mul (h : Top f n a) (j : Top g m b) : Top (f*g) (n+m) (a*b) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 j.1),
    by rw [coeff_mul_add_eq_of_natDegree_le h.1 j.1,h.2,j.2]⟩

lemma add (h : Top f n a) (j : Top g n b) : Top (f+g) n (a+b) :=
  ⟨(natDegree_add_le _ _).trans (max_le h.1 j.1),by rw [coeff_add,h.2,j.2]⟩

lemma sub (h : Top f n a) (j : Top g n b) : Top (f-g) n (a-b) :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.1 j.1),by rw [coeff_sub,h.2,j.2]⟩

lemma scale (h : Top f n a) (b : F) : Top (C b*f) n (b*a) := by
  simpa only [zero_add] using (cst b).mul h

lemma square (h : Top f n a) : Top (f^2) (n+n) (a^2) := by
  simpa only [pow_two] using h.mul h

lemma cancel (h : Top (f*g) (n+m) a) (j : Top g m 1) : Top f n a := by
  have u : f.natDegree ≤ n := by
    by_cases e : f = 0
    · simp [e]
    have v := h.1
    rw [natDegree_mul e (j.ne one_ne_zero),j.degree one_ne_zero] at v
    exact Nat.le_of_add_le_add_right v
  have v := h.2
  rw [coeff_mul_add_eq_of_natDegree_le u j.1,j.2,mul_one] at v
  exact ⟨u,v⟩

lemma strip (h : Top (X*f) n a) (hn : 0 < n) : Top f n 0 := by
  apply loose
  by_cases e : f = 0
  · simpa [e] using hn
  have v := h.1
  rw [natDegree_mul X_ne_zero e,natDegree_X] at v
  omega

lemma derivativeX (h : Top f n a) : Top (X*derivative f) n (a*n) := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    rintro (_|k) hk
    · omega
    rw [coeff_X_mul,coeff_derivative,coeff_eq_zero_of_natDegree_lt (h.1.trans_lt hk),zero_mul]
  · cases n with
    | zero => simp
    | succ n => rw [coeff_X_mul,coeff_derivative,h.2,Nat.cast_succ]

end Top

variable {N D U V A B : F[X]} {d n : ℕ} {t : F}

lemma prodTop (W : WeierstrassCurve F) (hn : Top N d 1) (hd : Top (X*D) d t) (p : 0 < d) :
    Top (prod W N D) (d+1+(d+1)) 1 := by
  have u := hd.strip p
  have hx := hn.mul Top.var
  have y := hn.add hd
  have a := (hx.scale W.b₄).mul u
  have b := (y.scale W.b₆).mul u
  have c := u.square.scale W.b₈
  have e := ((hx.square.sub (a.raise (by omega : d+1+d < d+1+(d+1)))).sub
    (b.raise (by omega))).sub (c.raise (by omega))
  simpa only [prod,mul_one,one_pow,sub_zero] using e

lemma sumTop (W : WeierstrassCurve F) (hn : Top N d 1) (hd : Top (X*D) d t) (p : 0 < d) :
    Top (X*sum W N D) (d+1+(d+1)) (2*(1+t)) := by
  have u := hd.strip p
  have hx := hn.mul Top.var
  have y := hn.add hd
  have a := (hn.scale W.b₂).mul hd
  have b := (y.scale W.b₄).mul u
  have c := u.square.scale W.b₆
  have e := ((((hx.scale 2).mul y).add (a.raise (by omega))).add (b.raise (by omega))).add
    (c.raise (by omega))
  have z := Top.var.mul e
  rw [show 1+(d+1+d) = d+1+(d+1) by omega] at z
  simpa only [sum,map_ofNat,mul_one,one_mul,add_zero] using z

end Degrees

section Multiplication

lemma degreeStep {U V N D A B : F[X]} {n : ℕ}
    (hu : Top U (n^2) 1) (hv : Top (X*V) (n^2) ((n:F)^2))
    (hn : Top N ((n+1)^2) 1) (hd : Top (X*D) ((n+1)^2) (((n+1:ℕ):F)^2))
    (a : A*U = prod W N D) (b : A*V+B*U = sum W N D) :
    Top A ((n+2)^2) 1 ∧ Top (X*B) ((n+2)^2) (((n+2:ℕ):F)^2) := by
  have h1 := prodTop W hn hd (by positivity)
  have h2 := sumTop W hn hd (by positivity)
  have idx : (n+1)^2+1+((n+1)^2+1) = (n+2)^2+n^2 := by ring
  rw [← a,idx] at h1
  rw [← b,idx] at h2
  have ha : Top A ((n+2)^2) 1 := h1.cancel hu
  have hb := h2.sub (ha.mul hv)
  rw [show X*(A*V+B*U)-A*(X*V) = X*B*U by ring,
      show (2:F)*(1+((n+1:ℕ):F)^2)-1*(n:F)^2 = ((n+2:ℕ):F)^2 by push_cast; ring] at hb
  exact ⟨ha,hb.cancel hu⟩

lemma multiply [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F) [W.IsElliptic]
    (n : ℕ) : ∃ N D : F[X], HasX W n N D ∧ Top N (n^2) 1 ∧ Top (X*D) (n^2) ((n:F)^2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨1,0,?_,by simp [Top],by simp [Top]⟩
    intro x y h
    rw [zero_smul]
    exact ⟨1,one_ne_zero,by simp [num],by simp [den]⟩
  | one =>
    refine ⟨X,1,?_,by simp [Top],by simp [Top]⟩
    intro x y h
    rw [one_smul]
    exact ⟨1,one_ne_zero,by simp [num],by simp [den]⟩
  | more n p q =>
    obtain ⟨U,V,h,hu,hv⟩ := p
    obtain ⟨N,D,g,hn,hd⟩ := q
    obtain ⟨A,B,f,a,b⟩ := h.next g
    exact ⟨A,B,f,degreeStep hu hv hn hd a b⟩

end Multiplication

section GenericFiber
variable {N D : F[X]} {d : ℕ}

def wr (N D : F[X]) : F[X] := derivative N * D - N * derivative D

lemma wr_ne (hn : Top N d 1) (hd : Top (X*D) d (d:F)) (p : (d:F) ≠ 0) :
    wr N D ≠ 0 := by
  have e := (hn.derivativeX.mul hd).sub (hn.mul (hd.derivativeX.sub hd))
  rw [show X*derivative N*(X*D)-N*(X*derivative (X*D)-X*D) = X^2*wr N D by
    rw [derivative_mul,derivative_X]; unfold wr; ring,
    show (1:F)*d*d - 1*(d*d-(d:F)) = d by ring] at e
  exact (mul_ne_zero_iff.mp (e.ne p)).2

lemma twoPoly [W.IsElliptic] : W.twoTorsionPolynomial.toPoly ≠ 0 := by
  intro e
  have a := W.twoTorsionPolynomial.coeff_eq_a
  have b := W.twoTorsionPolynomial.coeff_eq_b
  have c := W.twoTorsionPolynomial.coeff_eq_d
  rw [e,coeff_zero] at a b c
  change (0:F) = 4 at a
  change (0:F) = W.b₂ at b
  change (0:F) = W.b₆ at c
  have h : (2:F) = 0 := eq_zero_of_pow_eq_zero
    (show (2:F)^2 = 0 by rw [show (2:F)^2 = 4 by ring,a.symm])
  have : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h)
  have h1 : W.a₁ = 0 := by simpa [b₂,← a] using b.symm
  have h3 : W.a₃ = 0 := by simpa [b₆,← a] using c.symm
  exact W.isUnit_Δ.ne_zero (by simp [Δ_of_char_two,h1,h3])

lemma fiberSep [IsAlgClosed F] (h : IsCoprime N D) (a : F)
    (avoid : ∀ x, (wr N D).eval x = 0 → N.eval x / D.eval x ≠ a) :
    (N-C a*D).Separable := by
  rw [separable_def,Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F]
  intro x
  simp only [coe_aeval_eq_eval,eval_sub,eval_mul,eval_C,derivative_sub,
    derivative_mul,derivative_C,zero_mul,zero_add]
  by_cases u : N.eval x - a*D.eval x = 0
  · right
    intro v
    have m : D.eval x ≠ 0 := by
      have t := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F N D).mp h x
      simp only [coe_aeval_eq_eval] at t
      intro f
      rw [f,mul_zero,sub_zero] at u
      exact t.elim (fun i => i u) (fun i => i f)
    have j : (wr N D).eval x = 0 := by
      rw [wr,eval_sub,eval_mul,eval_mul]
      linear_combination D.eval x*v - (derivative D).eval x*u
    exact avoid x j ((div_eq_iff m).mpr (sub_eq_zero.mp u))
  exact Or.inl u

lemma generic [IsAlgClosed F] (W : WeierstrassCurve F) [W.IsElliptic]
    (h : IsCoprime N D) (e : wr N D ≠ 0) :
    ∃ (a b : F) (g : W.toAffine.Nonsingular a b),
      (Affine.Point.some a b g) ≠ -(Affine.Point.some a b g) ∧ (N-C a*D).Separable := by
  let bad := (wr N D).roots.toFinset.image (fun x => N.eval x/D.eval x)
  obtain ⟨a,ha⟩ := Finset.exists_notMem (bad ∪ W.twoTorsionPolynomial.toPoly.roots.toFinset)
  obtain ⟨b,hb⟩ := ordinate (W := W) a
  refine ⟨a,b,hb,?_,fiberSep h a ?_⟩
  · intro eq
    rw [Affine.Point.neg_some] at eq
    have f := (Affine.Point.some.inj eq).2
    apply ha
    apply Finset.mem_union_right
    rw [Multiset.mem_toFinset,mem_roots twoPoly]
    have t := twiceDen W hb.1
    rw [sub_eq_zero.mpr f,zero_pow (by decide : 2 ≠ 0)] at t
    simpa [IsRoot.def,twoTorsionPolynomial,Cubic.toPoly,mul_assoc] using t.symm
  · intro x hx eq
    apply ha
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨x,Multiset.mem_toFinset.mpr ((mem_roots e).mpr hx),eq⟩)

lemma countRoots [IsAlgClosed F] {p : F[X]} (hp : p.Separable) (h : p ≠ 0) :
    Nat.card {x : F // p.eval x = 0} = p.natDegree := by
  let s := p.roots.toFinset
  have eq : ∀ x : F, p.eval x = 0 ↔ x ∈ s := by
    intro x
    unfold s
    rw [Multiset.mem_toFinset,mem_roots h]
    rfl
  let e : {x : F // p.eval x = 0} ≃ ↥s :=
    Equiv.subtypeEquiv (Equiv.refl F) eq
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,
    Multiset.toFinset_card_of_nodup (nodup_roots hp),(IsAlgClosed.splits p).natDegree_eq_card_roots]

end GenericFiber

section Counting
variable [DecidableEq F] {N D : F[X]} {n : ℕ}

lemma criterion (h : HasX W n N D) {a b x y : F}
    (g : W.toAffine.Nonsingular a b) (p : W.toAffine.Nonsingular x y) :
    (N-C a*D).eval x = 0 ↔
      n • Affine.Point.some x y p = Affine.Point.some a b g ∨
      n • Affine.Point.some x y p = -Affine.Point.some a b g := by
  obtain ⟨t,ht,u,v⟩ := h x y p
  rw [eval_sub,eval_mul,eval_C,u,v]
  cases n • Affine.Point.some x y p with
  | zero => simp [num,den,ht]
  | some z w e =>
    rw [← Affine.Point.X_eq_iff]
    change t*z - a*(t*1) = 0 ↔ z = a
    rw [mul_one,mul_comm a,← mul_sub,mul_eq_zero,or_iff_right ht,sub_eq_zero]

lemma fiberCount [IsAlgClosed F] [W.IsElliptic] (h : HasX W n N D) {a b : F}
    (g : W.toAffine.Nonsingular a b)
    (ng : Affine.Point.some a b g ≠ -Affine.Point.some a b g) :
    Nat.card {P : W.toAffine.Point // n • P = Affine.Point.some a b g} =
      Nat.card {x : F // (N-C a*D).eval x = 0} := by
  let R := Affine.Point.some a b g
  let T := {P : W.toAffine.Point // n • P = R}
  have nz (P : T) : P.val ≠ 0 := by
    intro e
    exact Affine.Point.some_ne_zero g (P.property.symm.trans (by rw [e,smul_zero]))
  have ok (P : T) : (N-C a*D).eval (num P.val) = 0 := by
    rcases P with ⟨_|⟨x,y,p⟩,e⟩
    · exact (nz ⟨_,e⟩ rfl).elim
    · exact (criterion h g p).mpr (Or.inl e)
  let f : T → {x : F // (N-C a*D).eval x = 0} := fun P => ⟨_,ok P⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro P Q eq
    have rel : P.val = Q.val ∨ P.val = -Q.val := by
      have z : num P.val = num Q.val := congrArg Subtype.val eq
      have p := nz P
      have q := nz Q
      cases ep : P.val with
      | zero => exact (p ep).elim
      | some x y hx =>
        cases eq' : Q.val with
        | zero => exact (q eq').elim
        | some u v hu =>
          rw [ep,eq'] at z
          exact Affine.Point.X_eq_iff.mp z
    refine Subtype.ext (rel.resolve_right fun e => ng ?_)
    exact P.property.symm.trans (by rw [e,smul_neg,Q.property])
  · rintro ⟨x,e⟩
    obtain ⟨y,p⟩ := ordinate (W := W) x
    rcases (criterion h g p).mp e with u|u
    · exact ⟨⟨_,u⟩,rfl⟩
    · exact ⟨⟨-Affine.Point.some x y p,by rw [smul_neg,u,neg_neg]⟩,rfl⟩

end Counting

lemma kernelCount {A : Type} [AddCommGroup A] (n : ℕ) (R : A)
    (h : Nat.card {P : A // n • P = R} = n^2) (hn : 0 < n) :
    Nat.card (AddSubgroup.torsionBy A (n:ℤ)) = n^2 := by
  obtain ⟨⟨P,p⟩⟩ := (Nat.card_pos_iff.mp
    (show 0 < Nat.card {P : A // n • P = R} by rw [h]; positivity)).1
  let e : AddSubgroup.torsionBy A (n:ℤ) ≃ {P : A // n • P = R} := {
    toFun Q := ⟨Q.val+P,by
      rw [smul_add,AddSubgroup.torsionBy.nsmul_iff.mp Q.property,p,zero_add]⟩
    invFun Q := ⟨Q.val-P,AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [smul_sub,Q.property,p,sub_self])⟩
    left_inv Q := Subtype.ext (add_sub_cancel_right _ _)
    right_inv Q := Subtype.ext (sub_add_cancel _ _) }
  exact (Nat.card_congr e).trans h

lemma primeToChar [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F) [W.IsElliptic]
    (n : ℕ) (e : (n:F) ≠ 0) :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (n:ℤ)) = n^2 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at e)
  obtain ⟨N,D,h,u,v⟩ := multiply W n
  have d : 0 < n^2 := by positivity
  have w := wr_ne u (by simpa only [Nat.cast_pow] using v : Top (X*D) (n^2) ((n^2:ℕ):F))
    (by rw [Nat.cast_pow]; exact pow_ne_zero _ e)
  obtain ⟨a,b,g,ng,s⟩ := generic W h.coprime w
  have t : Top (N-C a*D) (n^2) 1 := by
    simpa only [mul_zero,sub_zero] using u.sub ((v.strip d).scale a)
  apply kernelCount n (Affine.Point.some a b g) _ hn
  rw [fiberCount h g ng,countRoots s (t.ne one_ne_zero),t.degree one_ne_zero]

end TorsionDegree

open TorsionDegree WeierstrassCurve

theorem FiberProof.solutionOuterH2 : SmoothLift.H2 := by
  classical
  intro k inst ft D hD ℓ hl hn
  have he : (ℓ : AlgebraicClosure k) ≠ 0 := by
    intro z
    have ch : CharP k ℓ := (Algebra.charP_iff k (AlgebraicClosure k) ℓ).mpr
      ((CharP.charP_iff_prime_eq_zero hl).mpr z)
    apply hn
    rw [Nat.card_eq_fintype_card,← CharP.cast_eq_zero_iff k ℓ]
    exact FiniteField.cast_card_eq_zero k
  let W := D.toAffine.baseChange (AlgebraicClosure k)
  have h : W.IsElliptic := by
    rw [isElliptic_iff,show W = D.map (algebraMap k (AlgebraicClosure k)) from rfl,map_Δ]
    exact D.isUnit_Δ.map _
  exact primeToChar W ℓ he

end
end ProofOuterH2

section ProofOuterH3
/-
# The Frobenius equation via translated fibers

Compare x(F(P)) and x(P+A) for A not equal to its inverse. The two
translated fibers of F−1 and F+1 have 2q+2 distinct points between them.
A polynomial graph through them meets the curve additionally at A twice.
The ideal class of this intersection gives a sum identity, including when
A itself occurs in one of the fibers. Applying it to A = F²(T)−T yields
the trace formula by surjectivity of doubling, also in characteristic two.
-/
noncomputable section
namespace TraceEq
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing Polynomial
open scoped Classical nonZeroDivisors
section
variable {K : Type} [Field K] (W : Affine K)

open Ideal
lemma pairMul {R : Type} [CommRing R] (a b y r : R)
    (hc : IsCoprime a r) (h : r*y ∈ Ideal.span {a,y} * Ideal.span {b,y}) :
    Ideal.span {a,y} * Ideal.span {b,y} = Ideal.span {a*b,y} := by
  have ay : a*y ∈ Ideal.span {a,y} * Ideal.span {b,y} :=
    Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  obtain ⟨s,t,st⟩ := hc
  have hy : y ∈ Ideal.span {a,y} * Ideal.span {b,y} := by
    have e : y = s*(a*y)+t*(r*y) := by rw [← mul_assoc,← mul_assoc,← add_mul,st,one_mul]
    have m := Ideal.add_mem _ (Ideal.mul_mem_left _ s ay) (Ideal.mul_mem_left _ t h)
    rwa [← e] at m
  refine le_antisymm ?_ ?_
  · rw [span_pair_mul_span_pair]
    have hy' : y ∈ Ideal.span {a*b,y} := Ideal.subset_span (by simp)
    rw [span_le]
    rintro x (rfl|rfl|rfl|h)
    · exact subset_span (by simp)
    · exact Ideal.mul_mem_left _ _ hy'
    · exact Ideal.mul_mem_right _ _ hy'
    · have : x = y*y := h
      rw [this]; exact Ideal.mul_mem_left _ _ hy'
  · rw [span_insert, sup_le_iff, span_singleton_le_iff_mem, span_singleton_le_iff_mem]
    exact ⟨Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)),hy⟩

def ev : K[X] →+* W.CoordinateRing := (CoordinateRing.mk W).comp Polynomial.C

def sectionIdeal (f p : K[X]) := Ideal.span {ev W p, YClass W f}

lemma eqJoint (f : K[X]) (a : K) :
    XYIdeal W a (C (f.eval a)) = sectionIdeal W f (X-C a) := by
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p := f) (a := a)
  have e : YClass W (C (f.eval a)) = YClass W f + ev W (X-C a) * ev W q := by
    rw [← map_mul,← hq]
    simp only [YClass,ev,RingHom.comp_apply,map_sub]
    ring
  rw [XYIdeal,e]
  exact Ideal.span_pair_add_left_mul _ _ _

def inter (f : K[X]) := f^2 + (C W.a₁ * X+C W.a₃)*f -
  (X^3+C W.a₂*X^2+C W.a₄*X+C W.a₆)

def tangent (f : K[X]) := 2*f+(C W.a₁ * X+C W.a₃)

lemma curveEq (f : K[X]) :
    ev W (inter W f) = -(YClass W f + ev W (tangent W f))*YClass W f := by
  have e : CoordinateRing.mk W W.polynomial = 0 := AdjoinRoot.mk_self
  simp only [Affine.polynomial,ev,inter,YClass,tangent,RingHom.comp_apply,map_sub,map_add,map_mul,map_pow,map_ofNat] at *
  linear_combination e

lemma copEv (p : K[X]) (a : K) (ha : p.eval a ≠ 0) :
    IsCoprime (ev W (X-C a)) (ev W p) := by
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := a)
  apply IsCoprime.map _ (ev W)
  refine ⟨-q*C (p.eval a)⁻¹,C (p.eval a)⁻¹,?_⟩
  calc
    _ = C (p.eval a)⁻¹ * (p-(X-C a)*q) := by ring
    _ = 1 := by rw [← hq,sub_sub_cancel,← map_mul,inv_mul_cancel₀ ha,map_one]

lemma prodJoint (f p : K[X]) (a : K)
    (dv : (X-C a)*p ∣ inter W f)
    (n : p.eval a ≠ 0 ∨ (tangent W f).eval a ≠ 0) :
    sectionIdeal W f (X-C a) * sectionIdeal W f p = sectionIdeal W f ((X-C a)*p) := by
  unfold sectionIdeal
  rw [map_mul]
  rcases n with n|n
  · apply pairMul _ _ _ _ (copEv W p a n)
    rw [mul_comm]
    exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  apply pairMul _ _ _ _ (copEv W _ _ n)
  obtain ⟨c,hc⟩ := dv
  have e := curveEq W f
  rw [hc,map_mul,map_mul] at e
  rw [show ev W (tangent W f) * YClass W f =
      -((ev W (X-C a)*ev W p)*ev W c) - YClass W f*YClass W f by linear_combination e]
  exact Ideal.sub_mem _ (neg_mem (Ideal.mul_mem_right _ _
    (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))))
    (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))

lemma principal (f p : K[X]) (c : K) (hc : c ≠ 0) (h : inter W f = C c * p) :
    sectionIdeal W f p = YIdeal W f := by
  have e := curveEq W f
  rw [h,map_mul] at e
  have u : IsUnit (ev W (C c)) := (isUnit_iff_ne_zero.mpr hc).map ((ev W).comp C)
  have d : YClass W f ∣ ev W (C c) * ev W p := ⟨_, e.trans (mul_comm ..)⟩
  rw [u.dvd_mul_left] at d
  rw [sectionIdeal,YIdeal,span_insert,sup_eq_right,span_singleton_le_iff_mem,Ideal.mem_span_singleton]
  exact d

variable {ι : Type} [Fintype ι]
def fac (x : ι → K) (s : Finset ι) := ∏ i ∈ s, (X - C (x i))

lemma facDvd (x : ι → K) (hx : Function.Injective x) (p : K[X]) (h : ∀ i, p.eval (x i) = 0) :
    fac x Finset.univ ∣ p := by
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hx.ne hij)))
  · intro i _
    exact dvd_iff_isRoot.mpr (h i)

lemma facEq (x : ι → K) (hx : Function.Injective x) (p : K[X])
    (h : ∀ i, p.eval (x i) = 0) (d : p.natDegree = Fintype.card ι) (hp : p ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ p = C c * fac x Finset.univ := by
  obtain ⟨r,e⟩ := facDvd x hx p h
  have a := (mul_ne_zero_iff.mp (e ▸ hp : fac x Finset.univ*r ≠ 0))
  rw [e,natDegree_mul a.1 a.2] at d
  have df : (fac x Finset.univ).natDegree = Fintype.card ι := by
    unfold fac
    rw [natDegree_prod _ _ (by intros; exact X_sub_C_ne_zero _)]
    simp
  have dr := eq_C_of_natDegree_eq_zero (p := r) (by omega)
  refine ⟨r.coeff 0,fun h => a.2 (by rw [dr,h,map_zero]),?_⟩
  rw [← dr,mul_comm,e]

lemma jointAll (x : ι → K) (hx : Function.Injective x) (f : K[X]) (a : K)
    (ha : (tangent W f).eval a ≠ 0)
    (dvd : fac x Finset.univ * (X-C a)^2 ∣ inter W f)
    (s : Finset ι) :
    (∏ i ∈ s, XYIdeal W (x i) (C (f.eval (x i)))) * (XYIdeal W a (C (f.eval a)))^2 =
      sectionIdeal W f (fac x s * (X-C a)^2) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,fac,one_mul,eqJoint,pow_two]
    apply prodJoint W f (X-C a) a _ (Or.inr ha)
    rw [← pow_two]
    exact dvd_trans (dvd_mul_left _ _) dvd
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,mul_assoc,ih,eqJoint,show fac x (insert i s) =
      (X-C (x i))*fac x s by simp [fac,hi],mul_assoc]
    apply prodJoint
    · rw [← mul_assoc]
      have dh : fac x (insert i s) ∣ fac x Finset.univ := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
      rw [show fac x (insert i s) = (X-C (x i))*fac x s by simp [fac,hi]] at dh
      exact dvd_trans (mul_dvd_mul dh (dvd_refl _)) dvd
    by_cases e : x i = a
    · right; rwa [e]
    left
    rw [eval_mul,eval_pow,eval_sub,eval_X,eval_C]
    apply mul_ne_zero _ (pow_ne_zero _ (sub_ne_zero.mpr e))
    rw [fac,eval_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun j hj => by
      rw [eval_sub,eval_X,eval_C]; exact sub_ne_zero.mpr (hx.ne (by rintro rfl; contradiction)))

open FractionalIdeal
lemma idealSum (P : ι → W.Point) (A : W.Point)
    (I : ι → Ideal W.CoordinateRing) (J : Ideal W.CoordinateRing)
    (U : ι → (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ)
    (V : (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ)
    (u : ∀ i, (U i).val = I i) (v : V.val = J)
    (p : ∀ i, (Point.toClass (P i)).toMul = ClassGroup.mk W.FunctionField (U i))
    (a : (Point.toClass A).toMul = ClassGroup.mk W.FunctionField V)
    (y : W.CoordinateRing) (hy : y ≠ 0) (e : (∏ i, I i) * J^2 = Ideal.span {y}) :
    (∑ i, P i) + (A+A) = 0 := by
  have coe : ((∏ i, U i)*V^2).val = ((∏ i, I i)*J^2 : Ideal W.CoordinateRing) := by
    rw [Units.val_mul,Units.val_pow_eq_pow_val,v,coeIdeal_mul,← coeIdeal_pow]
    congr 1
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi,Units.val_mul,ih,u,coeIdeal_mul]
  apply (Point.toClass_eq_zero _).mp
  rw [map_add,map_add,map_sum]
  apply Additive.toMul.injective
  rw [toMul_add,toMul_add,toMul_sum,toMul_zero]
  simp only [p,a,← map_prod,← map_pow,← map_mul,← pow_two]
  exact (ClassGroup.mk_eq_one_of_coe_ideal coe).mpr ⟨y,hy,e⟩

lemma abel (P : ι → W.Point) (A : W.Point)
    (f : K[X]) (a : K) (x : ι → K) (hx : Function.Injective x)
    (ha : (tangent W f).eval a ≠ 0)
    (aP : ∃ h, A = .some a (f.eval a) h)
    (pt : ∀ i, ∃ h, P i = .some (x i) (f.eval (x i)) h)
    (c : K) (hc : c ≠ 0) (e : inter W f = C c * (fac x Finset.univ * (X-C a)^2)) :
    (∑ i, P i) + (A+A) = 0 := by
  obtain ⟨g,rfl⟩ := aP
  choose h ph using pt
  have dv : fac x Finset.univ * (X-C a)^2 ∣ inter W f := by rw [e]; exact dvd_mul_left _ _
  refine idealSum W P _ _ _ (fun i => XYIdeal' (W := W) (h i)) (XYIdeal' (W := W) g)
    (fun i => XYIdeal'_eq (h i)) (XYIdeal'_eq g) ?_ rfl _ (YClass_ne_zero (W' := W) f) ?_
  · intro i
    rw [ph i]
    rfl
  · exact (jointAll W x hx f a ha dv Finset.univ).trans (principal W f _ c hc e)
end
section
variable {K : Type} [Field K] (W : Affine K)

def c (a b : K) := b - W.negY a b
def L (a b : K) := 3*a^2 + 2*W.a₂*a + W.a₄ - W.a₁*b
def M (a b : K) (q : ℕ) : K[X] :=
  C (c W a b)⁻¹ * (C (L W a b) - (X^q - C a)*(X-C a))
def Fline (a b : K) (q : ℕ) := C b + (X-C a)*M W a b q
def fiber (a b : K) (q : ℕ) := M W a b q ^ 2 + C W.a₁ * M W a b q -
  C W.a₂ - X - C a - X^q

lemma fiberDegree (a b : K) (hc : c W a b ≠ 0) (q : ℕ) (hq : 1 < q) :
    (fiber W a b q).natDegree = 2*q+2 := by
  have dm : (M W a b q).natDegree = q+1 := by
    rw [M,natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (inv_ne_zero hc)),
      ← natDegree_neg,neg_sub]
    have nx : (X^q - C a) ≠ 0 := by
      intro e
      have v := natDegree_X_pow_sub_C (n := q) (r := a)
      rw [e,natDegree_zero] at v
      omega
    have deg := natDegree_mul nx (X_sub_C_ne_zero a)
    rw [natDegree_X_pow_sub_C,natDegree_X_sub_C] at deg
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [deg,natDegree_C]; omega),deg]
  have d₁ := natDegree_C_mul_le W.a₁ (M W a b q)
  have d₂ := natDegree_pow (M W a b q) 2
  have d₃ := natDegree_add_eq_left_of_natDegree_lt (show
    (C W.a₁*M W a b q).natDegree < (M W a b q^2).natDegree by omega)
  rw [fiber,natDegree_sub_eq_left_of_natDegree_lt,natDegree_sub_eq_left_of_natDegree_lt,
    natDegree_sub_eq_left_of_natDegree_lt,natDegree_sub_eq_left_of_natDegree_lt,d₃,d₂,dm]
  all_goals repeat' rw [natDegree_sub_eq_left_of_natDegree_lt]
  all_goals first | omega | simp only [natDegree_X_pow,natDegree_X,natDegree_C,d₃,d₂,dm]; omega

lemma fiberInter (a b : K) (hab : W.Equation a b) (hc : c W a b ≠ 0) (q : ℕ) :
    inter W (Fline W a b q) = fiber W a b q * (X-C a)^2 := by
  have cm : C (c W a b) * M W a b q = C (L W a b) - (X^q-C a)*(X-C a) := by
    rw [M,← mul_assoc,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  have eb := congrArg C ((equation_iff ..).mp hab)
  simp only [c,L,negY,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat] at cm eb
  rw [inter,Fline,fiber]
  linear_combination eb + (X-C a)*cm

lemma lineSlope {a b x y : K} (hab : W.Equation a b) (hc : c W a b ≠ 0)
    (hxy : W.Equation x y) (ne : ¬ (x=a ∧ y = W.negY a b)) (q : ℕ)
    (e : W.addX x a (W.slope x a y b) = x^q) :
    (M W a b q).eval x = W.slope x a y b ∧ (Fline W a b q).eval x = y ∧
      (fiber W a b q).eval x = 0 := by
  have es : y = b+(x-a)*W.slope x a y b := by
    by_cases h : x = a
    · simpa [h] using Y_eq_of_Y_ne hxy hab h (fun g => ne ⟨h,g⟩)
    · rw [slope_of_X_ne h,mul_div_cancel₀ _ (sub_ne_zero.mpr h)]; ring
  have em : (M W a b q).eval x = W.slope x a y b := by
    simp only [M,eval_mul,eval_sub,eval_pow,eval_X,eval_C]
    by_cases h : x = a
    · have t := Y_eq_of_Y_ne hxy hab h (fun g => ne ⟨h,g⟩)
      subst x y
      rw [slope_of_Y_ne rfl (fun g => ne ⟨rfl,g⟩),sub_self,mul_zero,sub_zero]
      exact (div_eq_inv_mul ..).symm
    apply (inv_mul_eq_iff_eq_mul₀ hc).mpr
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    rw [equation_iff] at hab hxy
    rw [es] at hxy
    rw [addX] at e
    unfold c negY L
    linear_combination hab - hxy + (x-a)^2*e
  refine ⟨em,?_,?_⟩
  · simpa only [Fline,eval_add,eval_mul,eval_sub,eval_C,eval_X,em] using es.symm
  · simp only [fiber,eval_add,eval_mul,eval_sub,eval_C,eval_X,eval_pow,em]
    exact sub_eq_zero.mpr e
end
section
variable {K : Type} [Field K] (W : Affine K)

variable {W} {q : ℕ} {F : W.Point →+ W.Point}

def PowX (W : Affine K) (q : ℕ) (F : W.Point →+ W.Point) :=
  ∀ x y (h : W.Nonsingular x y), ∃ y' h', F (.some x y h) = .some (x^q) y' h'

lemma onFiber (powX : PowX W q F) {a b : K} (g : W.Nonsingular a b)
    (hc : c W a b ≠ 0) (P : W.Point)
    (hp : P + .some a b g = F P ∨ P + .some a b g = -F P) :
    ∃ x, (fiber W a b q).eval x = 0 ∧ ∃ h, P = .some x ((Fline W a b q).eval x) h := by
  cases P with
  | zero =>
    change (0:W.Point) + _ = F 0 ∨ (0:W.Point) + _ = -F 0 at hp
    simp [Point.some_ne_zero] at hp
  | some x y h =>
    obtain ⟨z,hz,ez⟩ := powX x y h
    rw [ez,Point.neg_some] at hp
    have ne : ¬(x=a ∧ y=W.negY a b) := by
      rintro ⟨e,t⟩
      rw [Point.add_of_Y_eq e t] at hp
      rcases hp with k|k <;> cases k
    rw [Point.add_some ne] at hp
    have e : W.addX x a (W.slope x a y b) = x^q := by
      rcases hp with k|k <;> exact (Point.some.inj k).1
    obtain ⟨_,ey,hf⟩ := lineSlope W g.1 hc h.1 ne q e
    refine ⟨x,hf,?_⟩
    rw [ey]
    exact ⟨h,rfl⟩

/-- Compare the x-coordinates of F(P) and P+A. Clearing the pole
contributes A twice. The computation allows A to be in a fiber too. -/
lemma intersection {ι : Type} [Fintype ι] (powX : PowX W q F)
    (hq : 1 < q) (P : ι → W.Point) (inj : Function.Injective P) (A : W.Point)
    (na : A ≠ -A) (count : Fintype.card ι = 2*q+2)
    (hp : ∀ i, P i + A = F (P i) ∨ P i + A = -F (P i)) :
    (∑ i, P i) + (A+A) = 0 := by
  cases A with
  | zero => exact (na (neg_zero.symm)).elim
  | some a b g =>
    have hc : c W a b ≠ 0 := by
      intro h
      have ne := sub_eq_zero.mp h
      apply na
      rw [Point.neg_some]
      congr 1
    choose x hx pt using fun i => onFiber powX g hc (P i) (hp i)
    have ix : Function.Injective x := by
      intro i j e
      apply inj
      obtain ⟨hi,pi⟩ := pt i
      obtain ⟨hj,pj⟩ := pt j
      rw [pi,pj]
      congr 1
      · rw [e]
    have deg := fiberDegree W a b hc q hq
    have hn : fiber W a b q ≠ 0 := by
      intro he
      rw [he,natDegree_zero] at deg
      omega
    obtain ⟨u,hu,he⟩ := facEq x ix _ hx (deg.trans count.symm) hn
    have ea : (Fline W a b q).eval a = b := by simp [Fline]
    refine abel W P _ (Fline W a b q) a x ix ?_ ?_ pt u hu ?_
    · rw [tangent,eval_add,eval_mul,eval_ofNat,ea,eval_add,eval_mul,eval_C,eval_X,eval_C]
      convert hc using 1
      unfold c negY
      ring
    · rw [ea]
      exact ⟨g,rfl⟩
    · rw [fiberInter W a b g.1 hc,he,mul_assoc]
end
section
variable {K : Type} [Field K] (W : Affine K)

variable [W.IsElliptic] [IsAlgClosed K]

lemma existsOrdinate (x : K) : ∃ y, W.Nonsingular x y := by
  let p : K[X] := X^2+C (W.a₁*x+W.a₃)*X-C (x^3+W.a₂*x^2+W.a₄*x+W.a₆)
  have dp : p.degree = 2 := by unfold p; compute_degree!
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root p (by rw [dp]; norm_num)
  refine ⟨y,(equation_iff_nonsingular ..).mp ?_⟩
  simp [p,IsRoot.def] at hy
  rw [equation_iff']
  linear_combination hy

omit [IsAlgClosed K] [W.IsElliptic] in
lemma doubleEq {x y : K} (h : W.Equation x y) (a : K) :
    (L W x y)^2 + W.a₁*(L W x y)*c W x y - (W.a₂+2*x+a)*(c W x y)^2 =
      x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈ - a*(4*x^3+W.b₂*x^2+2*W.b₄*x+W.b₆) := by
  rw [equation_iff] at h
  simp only [L,c,negY,b₂,b₄,b₆,b₈]
  linear_combination -(W.a₁^2+4*W.a₂+8*x+4*a)*h

lemma doublePreimage (P : W.Point) : ∃ Q, Q+Q = P := by
  cases P with
  | zero => exact ⟨0,zero_add _⟩
  | some a b g =>
    let p : K[X] := X^4-C W.b₄*X^2-2*C W.b₆*X-C W.b₈-
      C a*(4*X^3+C W.b₂*X^2+2*C W.b₄*X+C W.b₆)
    have dp : p.degree = 4 := by unfold p; compute_degree!
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p (by rw [dp]; norm_num)
    obtain ⟨y,h⟩ := existsOrdinate W x
    have e := doubleEq W h.1 a
    simp only [p,IsRoot.def,eval_sub,eval_mul,eval_X,eval_C,eval_pow,eval_add,eval_ofNat] at hx
    rw [hx] at e
    have hn : c W x y ≠ 0 := by
      intro he
      rw [he] at e
      have nz : L W x y = 0 := by simpa using e
      rcases ((nonsingular_iff ..).mp h).2 with bad|bad
      · apply bad
        unfold L at nz
        linear_combination -nz
      · exact bad (sub_eq_zero.mp he)
    have ne : y ≠ W.negY x y := sub_ne_zero.mp hn
    have ex : W.addX x x (W.slope x x y y) = a := by
      rw [slope_of_Y_ne rfl ne,addX]
      change (L W x y/c W x y)^2 + W.a₁*(L W x y/c W x y)-W.a₂-x-x = a
      field_simp
      linear_combination e
    let Q : W.Point := .some x y h
    have ht : Q+Q = .some a b g ∨ Q+Q = -(.some a b g : W.Point) := by
      unfold Q
      rw [Point.add_some (fun t => ne t.2)]
      exact Point.X_eq_iff.mp ex
    rcases ht with t|t
    · exact ⟨Q,t⟩
    · exact ⟨-Q,by rw [← neg_add,t,neg_neg]⟩

lemma nonPeriodic {q : ℕ} {F : W.Point →+ W.Point} (powX : PowX W q F) (hq : 1 < q) :
    ∃ P, F (F P) ≠ P := by
  have nq : 1 < q*q := by nlinarith
  have inf : Infinite K := inferInstance
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset
    (X^(q*q)-X : K[X]).roots.toFinset
  obtain ⟨y,h⟩ := existsOrdinate W x
  refine ⟨.some x y h,?_⟩
  obtain ⟨z,g,e⟩ := powX x y h
  obtain ⟨w,t,d⟩ := powX _ _ g
  rw [e,d]
  intro he
  apply hx
  rw [Multiset.mem_toFinset,mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K nq)]
  simp only [IsRoot.def,eval_sub,eval_X,eval_pow,sub_eq_zero,pow_mul]
  exact (Point.some.inj he).1
end
section
variable {K : Type} [Field K] (W : Affine K)

section Groups
variable {G : Type} [AddCommGroup G]

/-- On a 2-divisible group it suffices to compare doubled values away from
the kernel of a nonzero homomorphism. -/
lemma extend (A E : G →+ G) (half : ∀ x : G, ∃ y, y+y=x) (hn : ∃ x, A x ≠ 0)
    (B : G) (h : ∀ x, A x ≠ -A x → B + (E x+E x) = 0) : ∀ x, E x = 0 := by
  let D := A+A
  have test (x) (hx : D x ≠ 0) : B + (E x + E x) = 0 := by
    apply h
    intro eq
    apply hx
    change A x + A x = 0
    exact eq_neg_iff_add_eq_zero.mp eq
  have find (x) : ∃ t, D t ≠ 0 ∧ D (t+x) ≠ 0 := by
    by_cases hx : D x = 0
    · obtain ⟨z,hz⟩ := hn
      obtain ⟨u,rfl⟩ := half z
      rw [map_add] at hz
      refine ⟨u,hz,?_⟩
      rw [map_add,hx,add_zero]
      exact hz
    by_cases hh : D (x+x) = 0
    · obtain ⟨u,hu⟩ := half x
      refine ⟨u,?_,?_⟩
      · intro e
        exact hx (by rw [← hu,map_add,e,zero_add])
      · intro e
        have h' : D ((u+x)+(u+x)) = 0 := by rw [map_add,e,zero_add]
        rw [show (u+x)+(u+x) = (u+u)+(x+x) by abel,hu,map_add,hh,add_zero] at h'
        exact hx h'
    exact ⟨x,hx,hh⟩
  intro x
  obtain ⟨u,rfl⟩ := half x
  obtain ⟨t,ht,htu⟩ := find u
  have e := add_left_cancel ((test _ htu).trans (test _ ht).symm)
  rw [map_add,add_add_add_comm] at e
  rw [map_add]
  exact add_left_cancel (e.trans (add_zero _).symm)

abbrev Plus (F : G →+ G) := {P // F P = P}
abbrev Minus (F : G →+ G) := {P // F P = -P}

def shifted (F : G →+ G) (P : G) : Plus F ⊕ Minus F → G
  | .inl x => x.val + (F P + P)
  | .inr x => x.val + (P - F P)

lemma leftShift (F : G →+ G) (P : G) (x : Plus F) :
    shifted F P (.inl x) + (F (F P) - P) = F (shifted F P (.inl x)) := by
  simp only [shifted,map_add,x.property]
  abel

lemma rightShift (F : G →+ G) (P : G) (x : Minus F) :
    shifted F P (.inr x) + (F (F P) - P) = -F (shifted F P (.inr x)) := by
  simp only [shifted,map_add,map_sub,x.property]
  abel

lemma injShift (F : G →+ G) (inj : Function.Injective F) (P : G)
    (h : F (F P)-P ≠ -(F (F P)-P)) : Function.Injective (shifted F P) := by
  have cross (x : Plus F) (y : Minus F) : shifted F P (.inl x) ≠ shifted F P (.inr y) := by
    intro e
    have a := leftShift F P x
    rw [e] at a
    have b := a.symm.trans (rightShift F P y)
    have d := inj (b.trans (map_neg F _).symm)
    apply h
    apply add_left_cancel (a := shifted F P (.inr y))
    nth_rw 2 [d]
    rw [← neg_add,a,b.symm]
  rintro (x|x) (y|y) e
  · exact congrArg Sum.inl (Subtype.ext (add_right_cancel e))
  · exact (cross _ _ e).elim
  · exact (cross _ _ e.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (add_right_cancel e))

lemma traceCalc (x y z B : G) (q n m : ℕ) (ct : n+m = 2*q+2)
    (h : B + (n • (y+x) + m • (x-y)) + ((z-x)+(z-x)) = 0) :
    B + ((z+(q:ℤ) • x - ((q:ℤ)+1-n) • y) + (z+(q:ℤ) • x - ((q:ℤ)+1-n) • y)) = 0 := by
  have em : (m:ℤ) = 2*(q:ℤ)+2-n := by omega
  rw [← Nat.cast_smul_eq_nsmul ℤ,← Nat.cast_smul_eq_nsmul ℤ m,em] at h
  rw [← h]
  simp only [add_smul,sub_smul,mul_smul,one_smul,two_smul,smul_add,smul_sub]
  abel

end Groups

lemma relation [W.IsElliptic] [IsAlgClosed K] (F : W.Point →+ W.Point) (q : ℕ)
    (hq : 1 < q) (powX : PowX W q F) (inj : Function.Injective F)
    [Fintype (Plus F)] [Fintype (Minus F)]
    (ct : Fintype.card (Plus F)+Fintype.card (Minus F) = 2*q+2) (P : W.Point) :
    F (F P) + (q:ℤ) • P = ((q:ℤ)+1-Fintype.card (Plus F)) • F P := by
  let A := F.comp F - AddMonoidHom.id _
  let E := F.comp F + (q:ℤ) • AddMonoidHom.id _ - ((q:ℤ)+1-Fintype.card (Plus F)) • F
  let B := (∑ i : Plus F, i.val) + ∑ i : Minus F, i.val
  have hn : ∃ x, A x ≠ 0 := by
    obtain ⟨x,hx⟩ := nonPeriodic W powX hq
    exact ⟨x,sub_ne_zero.mpr hx⟩
  apply sub_eq_zero.mp
  refine extend A E (doublePreimage W) hn B ?_ P
  intro x hx
  have t := intersection powX hq (shifted F x) (injShift F inj x hx)
    (F (F x)-x) hx (by rwa [Fintype.card_sum])
    (by rintro (i|i); exact Or.inl (leftShift _ _ _); exact Or.inr (rightShift _ _ _))
  rw [Fintype.sum_sum_type] at t
  simp only [shifted] at t
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Finset.card_univ] at t
  conv at t => lhs; lhs; rw [add_add_add_comm]
  exact traceCalc x (F x) (F (F x)) B _ _ _ ct t
end
section
variable {K : Type} [Field K] (W : Affine K)

section Counts
variable {G β : Type} [AddCommGroup G] (F : G →+ G)

def unpack : Plus F ⊕ Minus F → G
  | .inl p => p.val
  | .inr p => p.val

lemma countTwo (π : Plus F ⊕ Minus F → β) (b : β) (P : G)
    (hp : F P = P ∨ F P = -P)
    (hπ : ∀ i, π i = b ↔ unpack F i = P ∨ unpack F i = -P) :
    Nat.card {i // π i = b} = 2 := by
  have pair (x y : Plus F ⊕ Minus F) (ne : x ≠ y) (hx : unpack F x = P)
      (hy : unpack F y = -P)
      (cover : ∀ i, π i = b → i = x ∨ i = y) : Nat.card {i // π i = b} = 2 := by
    refine Nat.card_eq_two_iff.mpr ⟨⟨x,(hπ x).mpr (Or.inl hx)⟩,⟨y,(hπ y).mpr (Or.inr hy)⟩,
      fun e => ne (congrArg Subtype.val e),?_⟩
    ext i
    simpa [Subtype.ext_iff] using cover i.val i.property
  by_cases t : P = -P
  · have a : F P = P := hp.elim id (fun e => e.trans t.symm)
    apply pair (.inl ⟨P,a⟩) (.inr ⟨P,a.trans t⟩) (by simp) rfl t
    intro i h
    have e := ((hπ i).mp h).elim id (fun u => u.trans t.symm)
    cases i with
    | inl j => exact Or.inl (congrArg Sum.inl (Subtype.ext e))
    | inr j => exact Or.inr (congrArg Sum.inr (Subtype.ext e))
  rcases hp with a|a
  · apply pair (.inl ⟨P,a⟩) (.inl ⟨-P,by rw [map_neg,a]⟩)
      (fun e => t (congrArg Subtype.val (Sum.inl.inj e))) rfl rfl
    intro i h
    have e := (hπ i).mp h
    cases i with
    | inl j => exact e.imp (fun w => congrArg Sum.inl (Subtype.ext w)) (fun w => congrArg Sum.inl (Subtype.ext w))
    | inr j =>
      have d := j.property
      change j.val = P ∨ j.val = -P at e
      rcases e with u|u
      · rw [u,a] at d; contradiction
      · rw [u,map_neg,a,neg_neg] at d; exact (t d.symm).elim
  · apply pair (.inr ⟨P,a⟩) (.inr ⟨-P,by rw [map_neg,a]⟩)
      (fun e => t (congrArg Subtype.val (Sum.inr.inj e))) rfl rfl
    intro i h
    have e := (hπ i).mp h
    cases i with
    | inr j => exact e.imp (fun w => congrArg Sum.inr (Subtype.ext w)) (fun w => congrArg Sum.inr (Subtype.ext w))
    | inl j =>
      have d := j.property
      change j.val = P ∨ j.val = -P at e
      rcases e with u|u
      · rw [u,a] at d; exact (t d.symm).elim
      · rw [u,map_neg,a,neg_neg] at d; contradiction

lemma countAll [Fintype β] (π : Plus F ⊕ Minus F → β)
    (h : ∀ b, Nat.card {i // π i = b} = 2) :
    Nat.card (Plus F ⊕ Minus F) = 2*Fintype.card β := by
  have fin (b : β) : Finite {i // π i = b} := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π),Nat.card_sigma]
  simp [h,mul_comm]

end Counts

variable {W}
def abscissa : W.Point → Option K
  | .zero => none
  | .some x _ _ => some x

lemma projEq (P Q : W.Point) : abscissa P = abscissa Q ↔ P = Q ∨ P = -Q := by
  cases P <;> cases Q
  · simp [abscissa]
  · simp [abscissa,Point.neg_some]
  · change _ ↔ _ = (0:W.Point) ∨ _ = -(0:W.Point)
    simp [abscissa,Point.some_ne_zero]
  · exact Option.some.injEq .. |>.to_iff.trans Point.X_eq_iff

variable {k : Type} [Field k] [Fintype k] [Algebra k K]

lemma ratPow (x : K) (h : x^Fintype.card k = x) : ∃ z : k, algebraMap k K z = x := by
  let p : k[X] := X ^ Fintype.card k - X
  have hq : 1 < Fintype.card k := Fintype.one_lt_card
  have sp : p.Splits := by
    rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq k hq,← Finset.card_def,Finset.card_univ]
  have mem : x ∈ (p.map (algebraMap k K)).roots := by
    rw [show p.map (algebraMap k K) = X^Fintype.card k-X by simp [p],
      mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K hq)]
    simp [IsRoot.def,h]
  rw [sp.roots_map,Multiset.mem_map] at mem
  obtain ⟨z,_,e⟩ := mem
  exact ⟨z,e⟩
end
variable {K : Type} [Field K] (W : Affine K)

variable {k : Type} [Field k] [Fintype k] [Algebra k K]
variable {W}

lemma signedCount [W.IsElliptic] [IsAlgClosed K] (F : W.Point →+ W.Point)
    (h : PowX W (Fintype.card k) F) :
    Nat.card (Plus F ⊕ Minus F) = 2 * (Fintype.card k+1) := by
  let i := algebraMap k K
  have hi : Function.Injective (Option.map i) := by
    rintro (_|x) (_|y) e <;> simp [i] at *
    exact e
  have aux (j : Plus F ⊕ Minus F) :
      ∃ z : Option k, Option.map i z = abscissa (unpack F j) := by
    have hj : F (unpack F j) = unpack F j ∨ F (unpack F j) = -unpack F j := by
      cases j with
      | inl p => exact Or.inl p.property
      | inr p => exact Or.inr p.property
    generalize unpack F j = p at *
    cases p with
    | zero => exact ⟨none,rfl⟩
    | some x y g =>
      obtain ⟨b,g',e⟩ := h x y g
      rw [e,Point.neg_some] at hj
      have t : x^Fintype.card k = x := by rcases hj with u|u <;> exact (Point.some.inj u).1
      obtain ⟨z,hz⟩ := ratPow x t
      exact ⟨some z,congrArg some hz⟩
  choose π hp using aux
  rw [← Fintype.card_option]
  apply countAll F π
  intro z
  have mk : ∃ P : W.Point, abscissa P = Option.map i z ∧ abscissa (F P) = abscissa P := by
    cases z with
    | none => exact ⟨0,rfl,by rw [map_zero]⟩
    | some a =>
      obtain ⟨b,g⟩ := existsOrdinate W (i a)
      obtain ⟨b',g',e⟩ := h (i a) b g
      refine ⟨.some (i a) b g,rfl,?_⟩
      rw [e]
      exact congrArg some (by rw [← map_pow,FiniteField.pow_card])
  obtain ⟨P,hP,e⟩ := mk
  apply countTwo F π z P ((projEq ..).mp e)
  intro j
  rw [← projEq,hP,← hp,hi.eq_iff]

def inc (D : Affine k) : D.Point → (D.baseChange K).Point
  | .zero => .zero
  | .some x y g => .some _ _ ((D.map_nonsingular (algebraMap k K).injective x y).mpr g)

lemma fixedCard (D : Affine k) :
    let F := Point.map (W' := D) (FiniteField.frobeniusAlgHom k K)
    Nat.card (Plus F) = Nat.card D.Point := by
  intro F
  have hf (P : D.Point) : F (inc (K := K) D P) = inc D P := by
    cases P with
    | zero => rfl
    | some x y g =>
      erw [inc,Point.map_some]
      congr 1 <;> exact AlgHom.commutes _ _
  let j : D.Point → Plus F := fun P => ⟨_,hf P⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective j ?_)
  constructor
  · intro P Q h
    have e : inc (K := K) D P = inc D Q := congrArg Subtype.val h
    cases P <;> cases Q <;> simp [inc] at e ⊢
    simpa using Point.some.inj e
  · rintro ⟨P,h⟩
    cases P with
    | zero => exact ⟨0,rfl⟩
    | some x y g =>
      have e := Point.some.inj (show Point.some _ _ _ = Point.some x y g from h)
      obtain ⟨a,rfl⟩ := ratPow (k := k) x e.1
      obtain ⟨b,rfl⟩ := ratPow (k := k) y e.2
      exact ⟨.some a b ((D.map_nonsingular (algebraMap k K).injective a b).mp g),rfl⟩

end TraceEq
open TraceEq WeierstrassCurve
open scoped Classical

theorem FiberProof.solutionOuterH3 : SmoothLift.H3 := by
  intro k inst fin D hD F P
  let K := AlgebraicClosure k
  let W := D.toAffine.baseChange K
  have hW : W.IsElliptic := by
    change (D.map (algebraMap k K)).IsElliptic
    infer_instance
  have hx : PowX W (Fintype.card k) F := fun _ _ _ => ⟨_,_,rfl⟩
  have ct := signedCount (k := k) F hx
  have hs : Finite (Plus (G := W.Point) F ⊕ Minus (G := W.Point) F) := Nat.finite_of_card_ne_zero (by rw [ct]; omega)
  have fp : Finite (Plus (G := W.Point) F) := Finite.of_injective
    (Sum.inl : Plus (G := W.Point) F → _ ⊕ Minus (G := W.Point) F) Sum.inl_injective
  have fm : Finite (Minus (G := W.Point) F) := Finite.of_injective
    (Sum.inr : Minus (G := W.Point) F → Plus (G := W.Point) F ⊕ _) Sum.inr_injective
  let plusType : Fintype (Plus (G := W.Point) F) := Fintype.ofFinite _
  let minusType : Fintype (Minus (G := W.Point) F) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_sum] at ct
  have hp : Fintype.card (Plus (G := W.Point) F) = Nat.card D.toAffine.Point := by
    rw [← Nat.card_eq_fintype_card]
    exact fixedCard (K := K) D.toAffine
  rw [Nat.card_eq_fintype_card,← hp]
  exact relation W F _ Fintype.one_lt_card hx (Affine.Point.map_injective _) (by omega) P

end
end ProofOuterH3

lemma LocalCheck.specialize : SmoothLift.H1 :=
  UnramifiedLift.main FiberProof.solutionInnerH1 FiberProof.solutionInnerH2 FiberProof.solutionInnerH4

section PartGood
/- # Good reduction for every auxiliary prime away from the residue characteristic -/
namespace GoodReduction
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum
open OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1
open SmoothLift
open scoped Classical

lemma fullLift {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (U : AddSubgroup X) (red : U →+ Y) (u : X →+ X) (w : Y →+ Y)
    (fixed : X → Prop) (ℓ : ℕ)
    (onto : Function.Surjective red) (div : Function.Bijective (fun P : red.ker => ℓ • P))
    (inside : ∀ P : U, fixed P.val)
    (act : ∀ P : U, ∃ Q : U, Q.val = u P.val ∧ red Q = w (red P))
    (hw : Function.Bijective w)
    (same : Nat.card (AddSubgroup.torsionBy Y (ℓ : ℤ)) =
      Nat.card (AddSubgroup.torsionBy X (ℓ : ℤ)))
    (pos : Nat.card (AddSubgroup.torsionBy X (ℓ : ℤ)) ≠ 0) :
    let T := AddSubgroup.torsionBy Y (ℓ : ℤ)
    ∃ (F : T ≃+ T) (j : T ≃+ AddSubgroup.torsionBy X (ℓ : ℤ)),
      (∀ P, fixed (j P).val) ∧ (∀ P, (F P).val = w P.val) ∧
      (∀ P, (j (F P)).val = u (j P).val) := by
  obtain ⟨s, hs, ht, unique⟩ := liftTorsion red onto ℓ div
  obtain ⟨F, hF⟩ := torsionAction w hw ℓ
  let j := (U.subtype.comp s).codRestrict (AddSubgroup.torsionBy X (ℓ : ℤ))
    (fun P => AddSubgroup.torsionBy.nsmul_iff.mpr (congrArg Subtype.val (ht P)))
  have inj : Function.Injective j := by
    intro P Q h
    have he : s P = s Q := Subtype.ext (congrArg (fun z : AddSubgroup.torsionBy X (ℓ : ℤ) => z.val) h)
    exact Subtype.ext ((hs P).symm.trans ((congrArg red he).trans (hs Q)))
  have : Finite (AddSubgroup.torsionBy X (ℓ : ℤ)) := Nat.finite_of_card_ne_zero pos
  have bij := (Nat.bijective_iff_injective_and_card j).mpr ⟨inj,same⟩
  refine ⟨F, AddEquiv.ofBijective j bij, fun P => inside (s P), hF, ?_⟩
  intro P
  obtain ⟨Q, hQ, hr⟩ := act (s P)
  have htQ : ℓ • Q = 0 := by
    apply Subtype.ext
    change ℓ • Q.val = (0 : X)
    rw [hQ, ← map_nsmul, show ℓ • (s P).val = 0 from congrArg Subtype.val (ht P), map_zero]
  have eq := unique (s (F P)) Q (ht _) htQ (by rw [hs, hF, hr, hs])
  exact (congrArg Subtype.val eq).trans hQ

lemma geometricCard (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) (ℓ : ℕ) (hl : ℓ.Prime) :
    Nat.card (AddSubgroup.torsionBy (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point
      (ℓ : ℤ)) = ℓ^2 := by
  let W := E.toAffine.baseChange (AlgebraicClosure ℚ)
  have h : W.IsElliptic := by
    rw [isElliptic_iff,show W = E.map (algebraMap ℚ (AlgebraicClosure ℚ)) from rfl,map_Δ]
    exact E.isUnit_Δ.map _
  exact TorsionDegree.primeToChar W ℓ (Nat.cast_ne_zero.mpr hl.ne_zero)

end GoodReduction
end PartGood

section PartNoScalar
/- # A Frobenius cannot be scalar at arbitrarily high torsion levels -/
namespace FrobeniusTrace
open WeierstrassCurve Polynomial TorsionDegree
open scoped Classical

variable {K : Type} [Field K] [IsAlgClosed K]
variable (W : WeierstrassCurve K) [W.IsElliptic]

lemma rootBound (g : K[X]) (hg : g ≠ 0) (m : ℕ)
    (roots : ∀ x y (h : W.toAffine.Nonsingular x y),
      m • Affine.Point.some x y h = 0 → g.eval x = 0) :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (m:ℤ)) ≤ 1 + 2 * g.natDegree := by
  choose y h using fun x => ordinate (W := W) x
  let P := fun x => Affine.Point.some x (y x) (h x)
  let s := g.roots.toFinset
  let t := fun x => ({P x, -P x} : Finset W.toAffine.Point)
  let U := insert (0 : W.toAffine.Point) (s.biUnion t)
  have mem (a : W.toAffine.Point) (ha : m • a = 0) : a ∈ U := by
    cases a with
    | zero => exact Finset.mem_insert_self ..
    | some x z hz =>
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x,?_,?_⟩)
      · exact Multiset.mem_toFinset.mpr ((mem_roots hg).mpr (roots x z hz ha))
      · simp only [t,Finset.mem_insert,Finset.mem_singleton]
        exact Affine.Point.X_eq_iff.mp rfl
  let f : AddSubgroup.torsionBy W.toAffine.Point (m:ℤ) → ↥U :=
    fun a => ⟨a.val,mem _ (AddSubgroup.torsionBy.nsmul_iff.mp a.property)⟩
  have inj : Function.Injective f := fun a b e => Subtype.ext (congrArg (fun z : ↥U => z.val) e)
  refine (Nat.card_le_card_of_injective f inj).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hcard : (s.biUnion t).card ≤ s.card * 2 := by
    refine Finset.card_biUnion_le.trans ?_
    simpa using (Finset.sum_le_sum (s := s) (f := fun x => (t x).card) (g := fun _ => 2)
      (fun x _ => Finset.card_le_two))
  have hs : s.card ≤ g.natDegree := (Multiset.toFinset_card_le _).trans (card_roots' g)
  exact (Finset.card_insert_le _ _).trans (by omega)

lemma scalarBound (p : ℕ) (hp : p.Prime) (F : W.toAffine.Point →+ W.toAffine.Point)
    (hx : TraceEq.PowX W.toAffine p F) (m n : ℕ) (hm : (m:K) ≠ 0)
    (scalar : ∀ P, m • P = 0 → n • P = F P ∨ n • P = -F P) :
    m^2 ≤ 1 + 2 * (p + n^2) := by
  obtain ⟨N,D,h,hn,hd⟩ := multiply W n
  let g := N - X^p * D
  have hg : g ≠ 0 := by
    intro e
    have eq := sub_eq_zero.mp e
    have unit := h.coprime.symm.isUnit_of_dvd (show D ∣ N by rw [eq]; exact dvd_mul_left _ _)
    have deg := hn.degree one_ne_zero
    rw [eq, natDegree_mul (pow_ne_zero _ X_ne_zero) unit.ne_zero,
      natDegree_X_pow, natDegree_eq_zero_of_isUnit unit, add_zero] at deg
    rw [deg, pow_two, Nat.prime_mul_iff] at hp
    rcases hp with ⟨a,b⟩ | ⟨a,b⟩
    · exact a.ne_one b
    · exact a.ne_one b
  have hd' : D.natDegree ≤ n^2 := by
    by_cases z : D = 0
    · simp [z]
    have d := hd.1
    rw [natDegree_mul X_ne_zero z] at d
    omega
  have dg : g.natDegree ≤ p + n^2 :=
    (natDegree_sub_le _ _).trans (max_le (hn.1.trans (Nat.le_add_left ..))
      (natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)))
  rw [← primeToChar W m hm]
  refine (rootBound W g hg m ?_).trans (by omega)
  intro x y hy ht
  obtain ⟨z,hz,he⟩ := hx x y hy
  have rel := scalar _ ht
  rw [he] at rel
  have e := (criterion h hz hy).mpr rel
  simpa [g] using e

end FrobeniusTrace
end PartNoScalar

section PartTower
/- # Lifting a simple scalar root along a torsion tower -/
namespace FrobeniusTrace
variable {G : Type} [AddCommGroup G]

lemma tower (F : G →+ G) (a p r : ℤ) (ℓ : ℕ) (hl : ℓ.Prime)
    (eq : ∀ P, F (F P) + p • P = a • F P)
    (scalar : ∀ P, ℓ • P = 0 → F P = r • P)
    (simple : ¬ (ℓ:ℤ) ∣ a - 2*r)
    (detect : ∀ b : ℤ, (∀ P : G, ℓ • P = 0 → b • P = 0) → (ℓ:ℤ) ∣ b)
    (n : ℕ) : ∃ b : ℤ, (ℓ:ℤ) ∣ b - r ∧ ∀ P, ℓ^n • P = 0 → F P = b • P := by
  induction n with
  | zero =>
    refine ⟨r,by simp,?_⟩
    simp
  | succ n ih =>
    obtain ⟨b,hb,act⟩ := ih
    have hc : IsCoprime ((ℓ:ℤ)^(n+1)) (a-2*b) := by
      apply IsCoprime.pow_left
      apply (Nat.prime_iff_prime_int.mp hl).coprime_iff_not_dvd.mpr
      intro h
      apply simple
      rw [show a-2*r = (a-2*b)+2*(b-r) by ring]
      exact dvd_add h (dvd_mul_of_dvd_right hb _)
    obtain ⟨u,v,hv⟩ := hc
    have step (P : G) (ht : ℓ^(n+1) • P = 0) : F P = (v*(p-b*b)) • P := by
      have z : ℓ • (F P - b • P) = 0 := by
        rw [smul_sub,← map_nsmul,smul_comm ℓ b,act,sub_self]
        rw [← mul_smul,← pow_succ]
        exact ht
      have d := scalar _ z
      have e : (b-r) • (F P - b • P) = 0 := by
        obtain ⟨k,hk⟩ := hb
        rw [hk,mul_comm,mul_smul,Nat.cast_smul_eq_nsmul,z,smul_zero]
      have ee : (a-2*b) • F P = (p-b*b) • P := by
        rw [map_sub,map_zsmul,eq_sub_of_add_eq (eq P)] at d
        calc
          _ = (p-b*b) • P +
              ((a • F P - p • P - b • F P) - r • (F P - b • P)) -
              (b-r) • (F P - b • P) := by module
          _ = _ := by rw [d,e,sub_self,add_zero,sub_zero]
      have htz : ((ℓ : ℤ)^(n+1)) • F P = 0 := by
        rw [← Nat.cast_pow,Nat.cast_smul_eq_nsmul,← map_nsmul,ht,map_zero]
      calc
        F P = (u*(ℓ:ℤ)^(n+1)+v*(a-2*b)) • F P := by rw [hv,one_smul]
        _ = _ := by rw [add_smul,mul_smul,htz,smul_zero,zero_add,mul_smul,ee,mul_smul]
    refine ⟨_,detect _ ?_,step⟩
    intro P hP
    have t : ℓ^(n+1) • P = 0 := by rw [pow_succ,mul_smul,hP,smul_zero]
    rw [sub_smul,← step _ t,scalar _ hP,sub_self]

lemma centered (m : ℕ) (hm : 0 < m) (b : ℤ) :
    ∃ n : ℕ, 2*n ≤ m ∧ ∀ x : G, m • x = 0 → n • x = b • x ∨ n • x = -(b • x) := by
  let r := b % (m:ℤ)
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hlt : r < m := Int.emod_lt_of_pos _ (by omega)
  have eq (x : G) (h : m • x = 0) : r • x = b • x := by
    calc
      _ = (r + m*(b/m:ℤ)) • x := by
        rw [add_smul,mul_comm (m:ℤ),mul_smul,Nat.cast_smul_eq_nsmul,h,smul_zero,add_zero]
      _ = _ := by rw [Int.emod_add_mul_ediv]
  by_cases small : 2*r ≤ m
  · refine ⟨r.toNat,by omega, fun x hx => Or.inl ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℤ, Int.toNat_of_nonneg hr, eq x hx]
  · refine ⟨((m:ℤ)-r).toNat,by omega,fun x hx => Or.inr ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℤ,Int.toNat_of_nonneg (by omega),sub_smul,
      Nat.cast_smul_eq_nsmul,hx,zero_sub,eq x hx]

end FrobeniusTrace
end PartTower

section PartDoubleRoot
/- # A scalar Frobenius gives a double root -/
namespace FrobeniusTrace
open WeierstrassCurve TorsionDegree
open SmoothLift
open scoped Classical

theorem repeated {K : Type} [Field K] [IsAlgClosed K]
    (W : WeierstrassCurve K) [W.IsElliptic] (p : ℕ) (hp : p.Prime)
    (F : W.toAffine.Point →+ W.toAffine.Point)
    (hx : TraceEq.PowX W.toAffine p F)
    (a r : ℤ) (ℓ : ℕ) (hl : ℓ.Prime) (hchar : (ℓ : K) ≠ 0)
    (eq : ∀ P, F (F P) + (p:ℤ) • P = a • F P)
    (scalar : ∀ P, ℓ • P = 0 → F P = r • P) :
    (ℓ:ℤ) ∣ a - 2*r := by
  by_contra simple
  let T := AddSubgroup.torsionBy W.toAffine.Point (ℓ:ℤ)
  have faithful (b : ℤ) (act : ∀ P : W.toAffine.Point, ℓ • P = 0 → b • P = 0) :
      (ℓ:ℤ) ∣ b := by
    have hc : Nat.card T ≠ 1 := by
      rw [primeToChar W ℓ hchar]
      nlinarith [hl.one_lt]
    have e (x : T) : b • x = (0:ℤ) • x := by
      rw [zero_smul]
      exact Subtype.ext (act x.val (AddSubgroup.torsionBy.nsmul_iff.mp x.property))
    simpa using detect hl (fun x : T => AddSubgroup.torsionBy.nsmul x) hc e
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (4*p+2) hl.one_lt
  obtain ⟨b,_,hb⟩ := tower F a p r ℓ hl eq scalar simple faithful n
  obtain ⟨m,hm,hm'⟩ := centered (G := W.toAffine.Point) (ℓ^n) (by omega) b
  have hc : ((ℓ^n:ℕ):K) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hchar
  have bad := scalarBound W p hp F hx (ℓ^n) m hc (fun x h => by rw [hb x h]; exact hm' x h)
  nlinarith [Nat.pow_le_pow_left hm 2, Nat.le_self_pow (by decide : 2 ≠ 0) (ℓ^n)]

end FrobeniusTrace
end PartDoubleRoot

section PartMatTrace
/- # Recovering trace and determinant without assuming nonscalar Frobenius -/
namespace FrobeniusTrace
open Matrix
open scoped Classical

lemma twoBasis (k : Type) [Field k] (T : Type) [AddCommGroup T] [Module k T] [Finite T]
    (h : Module.finrank k T = 2) : Nonempty (T ≃+ (Fin 2 → k)) := by
  have : Module.Finite k T := Module.Finite.of_finite
  exact ⟨(Module.finBasisOfFinrankEq k T h).equivFun.toAddEquiv⟩

lemma coords {T : Type} [AddCommGroup T] {ℓ : ℕ} (hl : ℓ.Prime)
    (size : Nat.card T = ℓ^2) (kill : ∀ x : T, ℓ • x = 0) :
    Nonempty (T ≃+ (Fin 2 → ZMod ℓ)) := by
  let instℓ : Fact ℓ.Prime := ⟨hl⟩
  let instT : Module (ZMod ℓ) T := AddCommGroup.zmodModule kill
  have : Finite T := Nat.finite_of_card_ne_zero (size.trans_ne (pow_ne_zero _ hl.ne_zero))
  let instF : Fintype T := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod ℓ),ZMod.card] at size
  exact twoBasis (ZMod ℓ) T (Nat.pow_right_injective hl.two_le size)

lemma invariants {k : Type} [Field k] (M : Matrix (Fin 2) (Fin 2) k) (a p : k)
    (quad : M*M + p • (1 : Matrix (Fin 2) (Fin 2) k) = a • M)
    (scalar : ∀ c : k, M = c • (1 : Matrix (Fin 2) (Fin 2) k) → a = 2*c) :
    M.trace = a ∧ M.det = p := by
  have q (i j : Fin 2) := congrArg (fun B : Matrix (Fin 2) (Fin 2) k => B i j) quad
  have x := q 0 0
  have y := q 1 1
  have z := q 0 1
  have w := q 1 0
  simp [Matrix.mul_apply,Fin.sum_univ_two] at x y z w
  have ht : M 0 0 + M 1 1 = a := by
    by_contra h
    have cancel (u : k) (hu : (M 0 0 + M 1 1 - a)*u = 0) := (mul_eq_zero.mp hu).resolve_left
      (sub_ne_zero.mpr h)
    have hz := cancel (M 0 1) (by linear_combination z)
    have hw := cancel (M 1 0) (by linear_combination w)
    have hd := sub_eq_zero.mp (cancel (M 0 0 - M 1 1) (by linear_combination x-y))
    have he : M = M 0 0 • (1 : Matrix (Fin 2) (Fin 2) k) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hz,hw,hd]
    exact h (by rw [scalar _ he,← hd,two_mul])
  refine ⟨(trace_fin_two M).trans ht,?_⟩
  rw [det_fin_two]
  linear_combination M 0 0 * ht - x

lemma matrixData {T : Type} [AddCommGroup T] {ℓ : ℕ} (hl : ℓ.Prime)
    (F : T ≃+ T) (a p : ℤ)
    (quad : ∀ x, F (F x) + p • x = a • F x)
    (scalar : ∀ r : ℤ, (∀ x : T, F x = r • x) → (ℓ:ℤ) ∣ a-2*r)
    (e : T ≃+ (Fin 2 → ZMod ℓ)) (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ))
    (act : ∀ x, M *ᵥ e x = e (F x)) : M.trace = a ∧ M.det = p := by
  let instℓ : Fact ℓ.Prime := ⟨hl⟩
  apply invariants
  · apply Matrix.mulVec_injective
    funext v
    obtain ⟨x,rfl⟩ := e.surjective v
    rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      Matrix.smul_mulVec,act,act,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul,
      ← map_zsmul,← map_zsmul,← map_add,quad]
  · intro c hc
    let r := (c.cast:ℤ)
    have hr : (r:ZMod ℓ) = c := ZMod.intCast_zmod_cast c
    have he (x : T) : F x = r • x := by
      apply e.injective
      rw [← act,hc,Matrix.smul_mulVec,Matrix.one_mulVec,← hr,Int.cast_smul_eq_zsmul,map_zsmul]
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (scalar r he)
    rw [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,hr] at h
    exact sub_eq_zero.mp h

end FrobeniusTrace
end PartMatTrace

section PartGoodData
/- # Good reduction for every auxiliary prime away from the residue characteristic -/
namespace GoodReduction
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum
open OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1
open SmoothLift
open scoped Classical

open FrobeniusTrace Matrix

lemma repeatedOnFiber (k : Type) [Field k] [Fintype k] (D : WeierstrassCurve k)
    (hd : D.IsElliptic) (p : ℕ) (hp : p.Prime) (hq : Nat.card k = p)
    (ℓ : ℕ) (hl : ℓ.Prime) (hn : ¬ ℓ ∣ Nat.card k)
    (r : ℤ)
    (hr : ∀ P : AddSubgroup.torsionBy
      (D.toAffine.baseChange (AlgebraicClosure k)).Point (ℓ:ℤ),
      Affine.Point.map (W' := D.toAffine) (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))
        P.val = r • P.val) :
    (ℓ:ℤ) ∣ (Nat.card k : ℤ) + 1 - Nat.card D.toAffine.Point - 2*r := by
  let K := AlgebraicClosure k
  let W := D.toAffine.baseChange K
  have hW : W.IsElliptic := by
    change (D.map (algebraMap k K)).IsElliptic
    infer_instance
  let G := Affine.Point.map (W' := D.toAffine) (FiniteField.frobeniusAlgHom k K)
  have hx : TraceEq.PowX W p G := by
    rw [← hq,Nat.card_eq_fintype_card]
    exact fun _ _ _ => ⟨_,_,rfl⟩
  have he : (ℓ : AlgebraicClosure k) ≠ 0 := by
    intro z
    have ch : CharP k ℓ := (Algebra.charP_iff k (AlgebraicClosure k) ℓ).mpr
      ((CharP.charP_iff_prime_eq_zero hl).mpr z)
    apply hn
    rw [Nat.card_eq_fintype_card,← CharP.cast_eq_zero_iff k ℓ]
    exact FiniteField.cast_card_eq_zero k
  apply repeated W p hp G hx _ _ ℓ hl he
  · intro P
    rw [← hq]
    exact FiberProof.solutionOuterH3 k D hd P
  · exact fun P h => hr ⟨P,AddSubgroup.torsionBy.nsmul_iff.mpr h⟩

set_option maxHeartbeats 1600000 in
/-- The trace and determinant in every choice of torsion coordinates. -/
theorem goodData
    (v : HeightOneSpectrum (𝓞 ℚ))
    (Q : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hQ : Q.IsPrime) (hOver : Q.LiesOver (Ideal.span {((primesEquiv v).val : ℤ)}))
    (hσ : ∀ x y : integralClosure ℤ (AlgebraicClosure ℚ),
      σ x.val = y.val → y - x ^ (primesEquiv v).val ∈ Q)
    (E : WeierstrassCurve ℚ) (hE : E.IsElliptic)
    (hg : ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ))
    (ℓ : ℕ) (hl : ℓ.Prime) (hne : ℓ ≠ (primesEquiv v).val)
    (e : AddSubgroup.torsionBy (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point (ℓ:ℤ) ≃+
      (Fin 2 → ZMod ℓ)) (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ))
    (actM : ∀ P Q, Affine.Point.map (W' := E.toAffine) σ.toAlgHom P.val = Q.val →
      M *ᵥ e P = e Q) :
    M.trace = E.LFunction (primesEquiv v).val ∧ M.det = (primesEquiv v).val := by
  let p := (primesEquiv v).val
  let R := v.adicCompletionIntegers ℚ
  let k := IsLocalRing.ResidueField R
  let D := ((E.baseChange (v.adicCompletion ℚ)).minimal R).reduction R
  let T := AddSubgroup.torsionBy (D.toAffine.baseChange (AlgebraicClosure k)).Point (ℓ : ℤ)
  have hp := (primesEquiv v).property
  have hq : Nat.card k = p := residueSize v
  have : Finite k := Nat.finite_of_card_ne_zero (hq.trans_ne hp.ne_zero)
  let inst : Fintype k := Fintype.ofFinite k
  have hn : ¬ ℓ ∣ Nat.card k := by
    rw [hq]
    exact fun h => hne ((Nat.prime_dvd_prime_iff_eq hl hp).mp h)
  have hd : D.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
  have size : Nat.card T = ℓ^2 := FiberProof.solutionOuterH2 k D hd ℓ hl hn
  have gsize := geometricCard E hE ℓ hl
  obtain ⟨U, red, onto, div, inside, act⟩ :=
    LocalCheck.specialize v Q σ hQ hOver hσ E hE
  obtain ⟨F, j, fixed, hF, jf⟩ := fullLift U red _ _ (fun Z => ∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ x.val = y.val → y - x ∈ Q) →
      Affine.Point.map (W' := E.toAffine) τ.toAlgHom Z = Z) ℓ onto (div ℓ hl hne)
    inside act (frobBij k D) (size.trans gsize.symm) (gsize.trans_ne (pow_ne_zero _ hl.ne_zero))

  have equation (x : T) : F (F x) + (p:ℤ) • x = E.LFunction p • F x := by
    let t := (Nat.card k : ℤ) + 1 - Nat.card D.toAffine.Point
    have ha : E.LFunction p = t := (readFactor v E t (Nat.card k) (by
      unfold localPolynomial
      exact if_pos hg)).1
    rw [ha,← hq]
    apply Subtype.ext
    change (F (F x)).val + (Nat.card k : ℤ) • x.val = t • (F x).val
    rw [hF,hF]
    exact FiberProof.solutionOuterH3 k D hd x.val
  have act' (x : T) : M *ᵥ (j.trans e) x = (j.trans e) (F x) :=
    actM (j x) (j (F x)) (jf x).symm
  have repeated' (r : ℤ) (h : ∀ x : T, F x = r • x) :
      (ℓ:ℤ) ∣ E.LFunction p - 2*r := by
    let t := (Nat.card k : ℤ) + 1 - Nat.card D.toAffine.Point
    have factor := readFactor v E t (Nat.card k) (by
      unfold localPolynomial
      exact if_pos hg)
    have ha : E.LFunction p = t := factor.1
    rw [ha]
    apply repeatedOnFiber k D hd p hp hq ℓ hl hn r
    intro P
    rw [← hF,h]
    rfl
  have res := matrixData hl F _ _ equation repeated' (j.trans e) M act'
  exact ⟨res.1, res.2.trans (by simp [p])⟩

end GoodReduction
end PartGoodData

section PartResidual
/- # Continuous residual Galois representations -/
namespace GoodReduction
open WeierstrassCurve Matrix Topology Filter
open scoped Classical


lemma evalLocallyConstant (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) (x : (AlgebraicClosure ℚ)) :
    ∀ᶠ τ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) in 𝓝 σ, τ x = σ x := by
  have cont : Continuous (fun τ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) => σ⁻¹ * τ) := continuous_const.mul continuous_id
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
    have alg (k : Type) [Field k] : Algebra.IsAlgebraic k (AlgebraicClosure k) := inferInstance
    convert alg ℚ using 1 <;> rfl
  have : Algebra.IsIntegral ℚ (AlgebraicClosure ℚ) := ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩
  have ho := (stabilizer_isOpen_of_isIntegral (K := ℚ) x).preimage cont
  have mem : σ ∈ (fun τ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) => σ⁻¹ * τ) ⁻¹' (MulAction.stabilizer (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) x : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) := by simp
  filter_upwards [ho.eventually_mem mem] with τ ht
  change σ.symm (τ x) = x at ht
  exact σ.symm_apply_eq.mp ht

lemma pointLocallyConstant (E : WeierstrassCurve ℚ) (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))
    (P : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point) :
    ∀ᶠ τ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) in 𝓝 σ, Affine.Point.map (W' := E.toAffine) τ.toAlgHom P =
      Affine.Point.map (W' := E.toAffine) σ.toAlgHom P := by
  cases P with
  | zero => exact Eventually.of_forall fun _ => rfl
  | some x y h =>
    filter_upwards [evalLocallyConstant σ x,evalLocallyConstant σ y] with τ hx hy
    rw [Affine.Point.map_some,Affine.Point.map_some]
    simp [hx,hy]

set_option maxHeartbeats 800000 in
theorem residual (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) (ℓ : ℕ) (hl : ℓ.Prime) :
    let T := AddSubgroup.torsionBy (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point (ℓ:ℤ)
    ∃ (e : T ≃+ (Fin 2 → ZMod ℓ)) (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* Matrix (Fin 2) (Fin 2) (ZMod ℓ)),
      Continuous ρ ∧ ∀ (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) (P Q : T),
        Affine.Point.map (W' := E.toAffine) σ.toAlgHom P.val = Q.val →
        (ρ σ) *ᵥ e P = e Q := by
  intro T
  have size : Nat.card T = ℓ^2 := geometricCard E hE ℓ hl
  have : Finite T := Nat.finite_of_card_ne_zero (size.trans_ne (pow_ne_zero _ hl.ne_zero))
  obtain ⟨e⟩ := FrobeniusTrace.coords hl size (fun x : T => AddSubgroup.torsionBy.nsmul x)
  let f (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) := Affine.Point.map (W' := E.toAffine) σ.toAlgHom
  let g (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) : T →+ T := ((f σ).comp T.subtype).codRestrict T (fun P =>
    AddSubgroup.torsionBy.nsmul_iff.mpr (by
      change ℓ • f σ P.val = 0
      rw [← map_nsmul,AddSubgroup.torsionBy.nsmul_iff.mp P.property,map_zero]))
  let M (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) := LinearMap.toMatrix'
    ((e.toAddMonoidHom.comp ((g σ).comp e.symm.toAddMonoidHom)).toZModLinearMap ℓ)
  have act (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) (P : T) : M σ *ᵥ e P = e (g σ P) := by
    rw [show M σ = _ from rfl,LinearMap.toMatrix'_mulVec]
    change e (g σ (e.symm (e P))) = _
    rw [e.symm_apply_apply]
  have one : M 1 = 1 := by
    apply Matrix.mulVec_injective
    funext v
    obtain ⟨P,rfl⟩ := e.surjective v
    rw [act,Matrix.one_mulVec]
    apply congrArg e
    apply Subtype.ext
    exact Affine.Point.map_id (W' := E.toAffine) P.val
  have mult (σ τ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) : M (σ*τ) = M σ * M τ := by
    apply Matrix.mulVec_injective
    funext v
    obtain ⟨P,rfl⟩ := e.surjective v
    rw [← Matrix.mulVec_mulVec,act,act,act]
    apply congrArg e
    apply Subtype.ext
    exact (Affine.Point.map_map (W' := E.toAffine) τ.toAlgHom σ.toAlgHom P.val).symm
  let ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* Matrix (Fin 2) (Fin 2) (ZMod ℓ) := ⟨⟨M,one⟩,mult⟩
  refine ⟨e,ρ,?_,?_⟩
  · change Continuous M
    apply continuous_iff_continuousAt.mpr
    intro σ
    have he : ∀ᶠ τ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) in 𝓝 σ, ∀ P : T, f τ P.val = f σ P.val :=
      eventually_all.mpr (fun P => pointLocallyConstant E σ P.val)
    apply EventuallyEq.continuousAt (y := M σ)
    filter_upwards [he] with τ ht
    apply Matrix.mulVec_injective
    funext v
    obtain ⟨P,rfl⟩ := e.surjective v
    rw [act,act]
    exact congrArg e (Subtype.ext (ht P))
  · intro σ P Q h
    exact (act σ P).trans (congrArg e (Subtype.ext h))

end GoodReduction
end PartResidual

section PartAway
/- # An integral discriminant containing the bad primes -/
namespace GoodReduction
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum IsLocalRing
open scoped Classical
section Local
open IsDedekindDomain.HeightOneSpectrum
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma val_lt_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) < 1 ↔ residue R a = 0 :=
  (valuation_lt_one_iff_mem _ _).trans (residue_eq_zero_iff a).symm

private lemma val_one_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) = 1 ↔ residue R a ≠ 0 :=
  (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) a).ge_iff_eq.symm.trans <|
    not_lt.symm.trans (not_congr (val_lt_iff R a))
private lemma val_le_minimal (U : WeierstrassCurve K) [IsMinimal R U]
    (J : VariableChange K) [IsIntegral R (J • U)] :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (J • U).Δ ≤
      valuation K (IsDiscreteValuationRing.maximalIdeal R) U.Δ := by
  have hm := IsMinimal.val_Δ_maximal (R := R) (W := U)
  have hle : valuation_Δ_aux R (J • U) ≤ valuation_Δ_aux R ((1 : VariableChange K) • U) :=
    le_of_not_gt (fun h ↦ (maximalFor_iff_forall_gt.mp hm).2 h inferInstance)
  rw [one_smul] at hle
  change (valuation_Δ_aux R (J • U)).val ≤ (valuation_Δ_aux R U).val at hle
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hle

lemma unitModel (W : WeierstrassCurve K) (B : WeierstrassCurve R)
    (C : VariableChange K) (h : B.baseChange K = C • W)
    (hd : residue R B.Δ ≠ 0) : (W.minimal R).HasGoodReduction R := by
  let U := (W.exists_isMinimal R).choose
  let M := W.minimal R
  let J := C * U⁻¹
  have hj : J • M = B.baseChange K := by
    change (C * U⁻¹) • (U • W) = _
    rw [mul_smul,inv_smul_smul,h]
  have : WeierstrassCurve.IsIntegral R (J • M) := ⟨B,hj⟩
  have low := val_le_minimal R M J
  rw [hj,baseChange,map_Δ,(val_one_iff R _).mpr hd] at low
  refine ⟨le_antisymm ?_ low⟩
  obtain ⟨r,hr⟩ := Δ_integral_of_isIntegral R M
  change valuation K _ M.Δ ≤ 1
  rw [← hr]
  exact valuation_le_one _ r
end Local

theorem awayGood (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) :
    ∃ N : ℕ, 0 < N ∧ ∀ v : HeightOneSpectrum (𝓞 ℚ), ¬ (primesEquiv v).val ∣ N →
      ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
        (v.adicCompletionIntegers ℚ) := by
  let d := E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den
  have hd : d ≠ 0 := by unfold d; positivity
  obtain ⟨B,hB⟩ := RationalModel.scaled E d hd (by
    unfold d
    refine ⟨?_,?_,?_,?_,?_⟩ <;> repeat' first | exact dvd_refl _ | exact dvd_mul_left _ _ | apply dvd_mul_of_dvd_left)
  let C := VariableChange.mk (Units.mk0 (d:ℚ) (by exact_mod_cast hd))⁻¹ 0 0 0
  change B.baseChange ℚ = C • E at hB
  have hΔ : B.Δ ≠ 0 := by
    have : (B.baseChange ℚ).IsElliptic := hB.symm ▸ (inferInstance : (C • E).IsElliptic)
    intro h
    exact (B.baseChange ℚ).isUnit_Δ.ne_zero (by simp [baseChange,map_Δ,h])
  refine ⟨B.Δ.natAbs,Int.natAbs_pos.mpr hΔ,?_⟩
  intro v hv
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let hp : Fact (primesEquiv v).val.Prime := ⟨(primesEquiv v).property⟩
  let e : ResidueField R ≃+* ZMod (primesEquiv v).val :=
    (IsLocalRing.ResidueField.mapAlgEquiv
      (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv).toRingEquiv.trans PadicInt.residueField
  refine unitModel R _ (B.baseChange R) (C.map (algebraMap ℚ K)) ?_ ?_
  · have h : (B.baseChange R).baseChange K = (B.baseChange ℚ).baseChange K := by
      simp only [baseChange,WeierstrassCurve.map_map]
      congr 1
      exact Subsingleton.elim _ _
    rw [h,hB,baseChange,← map_variableChange]
    rfl
  · rw [baseChange,map_Δ,ne_eq,← e.injective.eq_iff,map_zero]
    simp [ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    exact hv (by simpa using Int.natAbs_dvd_natAbs.mpr h)
end GoodReduction
end PartAway

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H2_R1.H3 := by
  intro E hE
  obtain ⟨N,hN,hg⟩ := GoodReduction.awayGood E hE
  refine ⟨N,hN,?_⟩
  intro ℓ hl T
  obtain ⟨e,ρ,hc,ha⟩ := GoodReduction.residual E hE ℓ hl
  refine ⟨e,ρ,hc,ha,?_⟩
  intro v Q σ hv hne hQ ho hs
  exact GoodReduction.goodData v Q σ hQ ho hs E hE (hg v hv) ℓ hl hne e (ρ σ) (ha σ)
