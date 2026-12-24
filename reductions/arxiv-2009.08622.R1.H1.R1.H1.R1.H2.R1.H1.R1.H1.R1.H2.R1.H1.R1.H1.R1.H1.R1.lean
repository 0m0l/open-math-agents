import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial
open scoped Classical nonZeroDivisors

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

noncomputable section

/-- Finiteness of two-torsion for the complete curve of a cubic function field.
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
        Module.finrank (RatFunc ℚ) L = 3 →
          Set.Finite {c : _ ⧸ f.range | c ^ 2 = 1}

/-- Quotienting by a finitely generated subgroup preserves finite two-torsion. -/
def H2 : Prop :=
  ∀ (G H : Type) [CommGroup G] [CommGroup H] (f : G →* H),
    Function.Surjective f → f.ker.FG →
    Set.Finite {g : G | g ^ 2 = 1} → Set.Finite {h : H | h ^ 2 = 1}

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
    (hd : Module.finrank (RatFunc ℚ) L = 3) :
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

theorem ideal_reps (R L : Type) [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]
    (ht : Set.Finite {x : ClassGroup R | x ^ 2 = 1}) :
    ∃ S : Finset (Ideal R), ∀ (z : R) (a : Ideal R),
      IsUnit (algebraMap R L z) → a ^ 2 = Ideal.span {z} →
      ∃ b ∈ S, ∃ f h : R,
        IsUnit (algebraMap R L f) ∧ IsUnit (algebraMap R L h) ∧
        Ideal.span {f} * a = Ideal.span {h} * b := by
  let rep (c : ClassGroup R) := (ClassGroup.mk0_surjective c).choose
  let S := ht.toFinset.image (fun c => (rep c : Ideal R))
  refine ⟨S, ?_⟩
  intro z a hz ha
  have hz0 : z ≠ 0 := fun h => hz.ne_zero (by simp [h])
  have ha0 : a ≠ 0 := by
    intro h
    apply hz0
    apply Ideal.span_singleton_eq_bot.mp
    rw [← ha, h, zero_pow (by decide : (2 : ℕ) ≠ 0), Ideal.zero_eq_bot]
  let a' : (Ideal R)⁰ := ⟨a, mem_nonZeroDivisors_of_ne_zero ha0⟩
  let c := ClassGroup.mk0 a'
  have hc : c ∈ {x : ClassGroup R | x ^ 2 = 1} := by
    change ClassGroup.mk0 a' ^ 2 = 1
    rw [← map_pow, ClassGroup.mk0_eq_one_iff]
    change (a ^ 2).IsPrincipal
    rw [ha]
    infer_instance
  have hclass : ClassGroup.mk0 a' = ClassGroup.mk0 (rep c) :=
    (ClassGroup.mk0_surjective c).choose_spec.symm
  obtain ⟨f, h, hf, hh, heq⟩ := ClassGroup.mk0_eq_mk0_iff.mp hclass
  have inj := IsFractionRing.injective R L
  refine ⟨rep c, Finset.mem_image.mpr ⟨c, ht.mem_toFinset.mpr hc, rfl⟩, f, h,
    isUnit_iff_ne_zero.mpr (fun e => hf (inj (e.trans (map_zero _).symm))),
    isUnit_iff_ne_zero.mpr (fun e => hh (inj (e.trans (map_zero _).symm))), heq⟩


private theorem monic_and_natDegree (a b : (RatFunc ℚ)) :
    let g : (RatFunc ℚ)[X] := X ^ 3 + C a * X + C b
    g.Monic ∧ g.natDegree = 3 := by
  dsimp
  rw [add_assoc]
  have h : (C a * X + C b).degree < (3 : WithBot ℕ) := by compute_degree!
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  compute_degree!

private theorem bridge : H1 → H2 → ∀ (a b : RatFunc ℚ),
    let g : (RatFunc ℚ)[X] := X ^ 3 + C a * X + C b
    g.roots = 0 →
    ∃ S : Finset (Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
      ∀ (z : integralClosure ℚ[X] (AdjoinRoot g))
        (I : Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
        IsUnit (z : AdjoinRoot g) → I ^ 2 = Ideal.span {z} →
        ∃ J ∈ S, ∃ f h : integralClosure ℚ[X] (AdjoinRoot g),
          IsUnit (f : AdjoinRoot g) ∧ IsUnit (h : AdjoinRoot g) ∧
          Ideal.span {f} * I = Ideal.span {h} * J := by
  intro h1 h2 a b g hroots
  obtain ⟨hmonic, hdegree⟩ := monic_and_natDegree a b
  have hirr : Irreducible g :=
    (irreducible_iff_roots_eq_zero_of_degree_le_three
      (by rw [show g.natDegree = 3 from hdegree]; decide)
      (le_of_eq hdegree)).mpr hroots
  let : Fact (Irreducible g) := ⟨hirr⟩
  let : FiniteDimensional (RatFunc ℚ) (AdjoinRoot g) := hmonic.finite_adjoinRoot
  have hrank : Module.finrank (RatFunc ℚ) (AdjoinRoot g) = 3 :=
    finrank_quotient_span_eq_natDegree.trans hdegree
  let L := AdjoinRoot g
  let R := integralClosure ℚ[X] L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap (RatFunc ℚ) L).injective
  have : IsDedekindDomain R := integralClosure.isDedekindDomain ℚ[X] (RatFunc ℚ) L
  have : IsFractionRing R L := IsIntegralClosure.isFractionRing_of_finite_extension ℚ[X] (RatFunc ℚ) L R
  exact ideal_reps R L (finite_affine_classes h1 h2 L hrank)

theorem main : H1 → H2 → OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 P _ g hg
  exact bridge h1 h2 (OMA.S_arxiv_2009_08622.genericCurve P).a₄
    (OMA.S_arxiv_2009_08622.genericCurve P).a₆ hg

end

end

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
