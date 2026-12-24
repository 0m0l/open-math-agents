import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split of the one root case of `Pic(O)[2]` finite (`d = 1`).
Here `g = X³ + A X + B` has exactly one root `e` in `K = ℚ(T)`, so `g = (X - e) q`
with `q` an irreducible quadratic and `L = K[θ]/(g) ≅ K × K[X]/(q)`.
The integral closure `O` of `ℚ[T]` in `L` is `ℚ[T] × O₂`, with `O₂` the integral
closure of `ℚ[T]` in the quadratic field `K[X]/(q)`, and `Pic(ℚ[T])` is trivial.
H1 (complete curve): for a quadratic function field, finite two-torsion of the class
group of the complete curve (affine chart and chart at infinity), as in the cubic sibling.
H2 (group theory): a quotient by a finitely generated subgroup keeps finite two-torsion.
H3 (transport): finite two-torsion of `ClassGroup O₂` for every quadratic function field
gives the one root case, through `O ≅ ℚ[T] × O₂`.
H1 and H2 give finite two-torsion of the affine class group of every quadratic function
field (proved here, by the argument of the cubic sibling); H3 finishes.
-/

open Polynomial
open scoped Classical nonZeroDivisors

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

noncomputable section

/-- Finiteness of two-torsion for the complete curve of a quadratic function field.
Use the integral closure of the affine coordinate ring for the finite places.
Use the integral closure of the valuation ring at infinity for the remaining places.
The geometric input is the Picard torsion theorem for smooth projective curves.
See Stacks Project tags 0BY1, 0CC5 and 0C1Z. -/
def H1 : Prop :=
  ∀ (L : Type) [Field L] [Algebra (RatFunc ℚ) L] [Algebra ℚ[X] L]
    [IsScalarTower ℚ[X] (RatFunc ℚ) L],
    let V := (RatFunc.inftyValuation ℚ).valuationSubring
    ∀ [Algebra V L] [IsScalarTower V (RatFunc ℚ) L],
      let R := integralClosure ℚ[X] L
      let S := integralClosure V L
      ∀ [IsFractionRing R L] [IsFractionRing S L],
        let f := (toPrincipalIdeal R L).prod (toPrincipalIdeal S L)
        Module.finrank (RatFunc ℚ) L = 2 →
          Set.Finite {c : _ ⧸ f.range | c ^ 2 = 1}

/-- Quotienting by a finitely generated subgroup preserves finite two-torsion. -/
def H2 : Prop :=
  ∀ (G H : Type) [CommGroup G] [CommGroup H] (f : G →* H),
    Function.Surjective f → f.ker.FG →
    Set.Finite {g : G | g ^ 2 = 1} → Set.Finite {h : H | h ^ 2 = 1}

/-- Transport: finite two-torsion of the affine class group of every quadratic function
field gives the one root case, through `O ≅ ℚ[T] × O₂`. -/
def H3 : Prop :=
  (∀ (L : Type) [Field L] [Algebra (RatFunc ℚ) L] [Algebra ℚ[X] L]
    [IsScalarTower ℚ[X] (RatFunc ℚ) L] [FiniteDimensional (RatFunc ℚ) L],
    Module.finrank (RatFunc ℚ) L = 2 →
      Set.Finite {c : ClassGroup (integralClosure ℚ[X] L) | c ^ 2 = 1}) →
  ∀ P : OMA.S_arxiv_2009_08622.Model, (OMA.S_arxiv_2009_08622.genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (OMA.S_arxiv_2009_08622.genericCurve P).a₄ * X +
        C (OMA.S_arxiv_2009_08622.genericCurve P).a₆
    Multiset.card g.roots = 1 →
    ∃ S : Finset (Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
      ∀ (z : integralClosure ℚ[X] (AdjoinRoot g)) (a : Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
        IsUnit (z : AdjoinRoot g) → a ^ 2 = Ideal.span {z} →
        ∃ b ∈ S, ∃ f h : integralClosure ℚ[X] (AdjoinRoot g),
          IsUnit (f : AdjoinRoot g) ∧ IsUnit (h : AdjoinRoot g) ∧
          Ideal.span {f} * a = Ideal.span {h} * b

section

private theorem finite_infinity_primes (V S : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [CommRing S] [IsDedekindDomain S]
    [Algebra V S] [Algebra.IsIntegral V S] [Module.IsTorsionFree V S] :
    Finite (IsDedekindDomain.HeightOneSpectrum S) := by
  let p := IsLocalRing.maximalIdeal V
  have hOver (v : IsDedekindDomain.HeightOneSpectrum S) : v.asIdeal ∈ p.primesOver S := by
    have hc := (v.isPrime.comap (algebraMap V S)).isMaximal
      (Ideal.IsIntegral.comap_ne_bot V v.ne_bot)
    exact ⟨v.isPrime, ⟨(IsLocalRing.eq_maximalIdeal hc).symm⟩⟩
  have := (IsDedekindDomain.primesOver_finite p S).to_subtype
  exact Finite.of_injective (fun v => (⟨v.asIdeal, hOver v⟩ : p.primesOver S))
    (fun _ _ h => IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h))

private theorem fg_fractional_ideals (S L : Type) [CommRing S] [IsDedekindDomain S]
    [Field L] [Algebra S L] [IsFractionRing S L]
    [Finite (IsDedekindDomain.HeightOneSpectrum S)] :
    Group.FG (FractionalIdeal S⁰ L)ˣ := by
  let φ : Additive (FractionalIdeal S⁰ L)ˣ →+ (IsDedekindDomain.HeightOneSpectrum S → ℤ) :=
    { toFun := fun I v => FractionalIdeal.count L v I.toMul.val
      map_zero' := funext fun v => FractionalIdeal.count_one L v
      map_add' := fun I J => funext fun v =>
        FractionalIdeal.count_mul L v I.toMul.ne_zero J.toMul.ne_zero }
  have hi : Function.Injective φ := by
    intro I J h
    change (fun v => FractionalIdeal.count L v I.toMul.val) =
      (fun v => FractionalIdeal.count L v J.toMul.val) at h
    apply (Additive.toMul.injective)
    apply Units.ext
    rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' L I.toMul.ne_zero,
      ← FractionalIdeal.finprod_heightOneSpectrum_factorization' L J.toMul.ne_zero]
    exact finprod_congr (fun v => congrArg (fun n : ℤ => (v.asIdeal : FractionalIdeal S⁰ L) ^ n)
      (congrFun h v))
  exact GroupFG.iff_add_fg.mpr
    (Module.Finite.iff_addGroup_fg.mp (Module.Finite.of_injective φ.toIntLinearMap hi))

private theorem discard_component (transfer : H2) (F G B : Type)
    [CommGroup F] [CommGroup G] [CommGroup B] [Group.FG B]
    (p : F →* G) (q : F →* B)
    (ht : Set.Finite {c : (G × B) ⧸ (p.prod q).range | c ^ 2 = 1}) :
    Set.Finite {c : G ⧸ p.range | c ^ 2 = 1} := by
  let N := (p.prod q).range
  let π : G × B →* (G × B) ⧸ N := QuotientGroup.mk' N
  let f : (G × B) ⧸ N →* G ⧸ p.range :=
    QuotientGroup.lift N ((QuotientGroup.mk' p.range).comp (MonoidHom.fst G B)) (by
      rintro _ ⟨x, rfl⟩
      exact (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective p.range y
    exact ⟨π (g, 1), rfl⟩
  let ι : B →* (G × B) ⧸ N := π.comp (MonoidHom.inr G B)
  have hk : f.ker = ι.range := by
    ext y
    constructor
    · intro hy
      obtain ⟨⟨g, b⟩, rfl⟩ := QuotientGroup.mk'_surjective N y
      have hg : QuotientGroup.mk' p.range g = 1 := hy
      obtain ⟨x, hx⟩ := (QuotientGroup.eq_one_iff _).mp hg
      refine ⟨b / q x, ?_⟩
      change π (1, b / q x) = π (g, b)
      have hm : (p.prod q) x * (1, b / q x) = (g, b) := by
        apply Prod.ext
        · simpa only [MonoidHom.prod_apply, Prod.fst_mul, mul_one] using hx
        · change q x * (b / q x) = b
          rw [mul_comm, div_mul_cancel]
      have hunit : π ((p.prod q) x) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩
      rw [← hm, map_mul, hunit, one_mul]
    · rintro ⟨b, rfl⟩
      exact (QuotientGroup.mk' p.range).map_one
  have hfg : f.ker.FG := by
    rw [hk, ← Group.fg_iff_subgroup_fg]
    infer_instance
  exact transfer _ _ f hs hfg ht

private theorem finite_affine_classes (h1 : H1) (h2 : H2)
    (L : Type) [Field L] [Algebra (RatFunc ℚ) L] [Algebra ℚ[X] L]
    [IsScalarTower ℚ[X] (RatFunc ℚ) L] [FiniteDimensional (RatFunc ℚ) L]
    (hd : Module.finrank (RatFunc ℚ) L = 2) :
    Set.Finite {c : ClassGroup (integralClosure ℚ[X] L) | c ^ 2 = 1} := by
  let K := RatFunc ℚ
  let V := (RatFunc.inftyValuation ℚ).valuationSubring
  let R := integralClosure ℚ[X] L
  have : IsFractionRing V K :=
    (Valuation.valuationSubring.integers (RatFunc.inftyValuation ℚ)).isFractionRing
  have : IsDiscreteValuationRing V := Valuation.valuationSubring_isDiscreteValuationRing _
  let : Algebra V L := ((algebraMap K L).comp (algebraMap V K)).toAlgebra
  have : IsScalarTower V K L := IsScalarTower.of_algebraMap_eq' rfl
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let S := integralClosure V L
  have : IsDedekindDomain S := integralClosure.isDedekindDomain V K L
  have : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension V K L S
  have : IsFractionRing R L := IsIntegralClosure.isFractionRing_of_finite_extension ℚ[X] K L R
  have : Module.IsTorsionFree V S := by
    apply Module.isTorsionFree_iff_algebraMap_injective.mpr
    intro x y hxy
    apply IsFractionRing.injective V K
    apply (algebraMap K L).injective
    simpa only [← IsScalarTower.algebraMap_apply] using congrArg (algebraMap S L) hxy
  have : Finite (IsDedekindDomain.HeightOneSpectrum S) := finite_infinity_primes V S
  have : Group.FG (FractionalIdeal S⁰ L)ˣ := fg_fractional_ideals S L
  let p := toPrincipalIdeal R L
  let q := toPrincipalIdeal S L
  have hc : Set.Finite {c : ((FractionalIdeal R⁰ L)ˣ × (FractionalIdeal S⁰ L)ˣ) ⧸
      (p.prod q).range | c ^ 2 = 1} := h1 L hd
  have ha := discard_component h2 _ _ _ p q hc
  let e : ClassGroup R ≃* (FractionalIdeal R⁰ L)ˣ ⧸ p.range := ClassGroup.equiv L
  apply (ha.image e.symm).subset
  intro c hc
  have hc' : c ^ 2 = 1 := hc
  have he : e c ^ 2 = 1 := by rw [← map_pow e, hc', map_one]
  exact ⟨e c, he, e.symm_apply_apply c⟩

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3
  exact h3 (fun L _ _ _ _ _ hd => finite_affine_classes h1 h2 L hd)

end

end

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
