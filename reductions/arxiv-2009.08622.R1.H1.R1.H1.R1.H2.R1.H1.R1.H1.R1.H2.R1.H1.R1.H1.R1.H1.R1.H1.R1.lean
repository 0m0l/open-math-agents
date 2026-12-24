import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

-- Credit: @bigdegenenergy

open Polynomial
open scoped Classical nonZeroDivisors

noncomputable section

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

private theorem square_injective (R L : Type) [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L] :
    Function.Injective (fun I : (FractionalIdeal R⁰ L)ˣ => I ^ 2) := by
  intro I J hij
  have hval : (I.val : FractionalIdeal R⁰ L) ^ 2 = J.val ^ 2 := by
    simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val hij
  apply Units.ext
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' L I.ne_zero,
      ← FractionalIdeal.finprod_heightOneSpectrum_factorization' L J.ne_zero]
  apply finprod_congr
  intro v
  have hc := congrArg (FractionalIdeal.count L v) hval
  simp only [FractionalIdeal.count_pow, Nat.cast_ofNat] at hc
  have he : FractionalIdeal.count L v I.val = FractionalIdeal.count L v J.val := by omega
  rw [he]

-- Choose one half divisor for each representative in the finite set.
private theorem finite_torsion_of_reps {U D : Type} [CommGroup U] [CommGroup D]
    (f : U →* D) (hinj : Function.Injective (fun d : D => d ^ 2))
    (F : Finset U)
    (hF : ∀ x, IsSquare (f x) → ∃ y ∈ F, ∃ z, f (x / y) = f z ^ 2) :
    Set.Finite {c : D ⧸ f.range | c ^ 2 = 1} := by
  classical
  let π := QuotientGroup.mk' f.range
  let half (x : U) : D :=
    if h : IsSquare (f x) then h.exists_sq.choose else 1
  apply (F.finite_toSet.image (fun y => π (half y))).subset
  intro c hc
  change c ^ 2 = 1 at hc
  obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective f.range c
  have hd : π (d ^ 2) = 1 := by rw [map_pow]; exact hc
  obtain ⟨x, hx⟩ := (QuotientGroup.eq_one_iff (d ^ 2)).mp hd
  obtain ⟨y, hy, z, hxy⟩ := hF x ⟨d, hx.trans (pow_two _)⟩
  rw [_root_.map_div, hx, div_eq_iff_eq_mul] at hxy
  have hhalf : (d / f z) ^ 2 = f y := by
    rw [div_pow, div_eq_iff_eq_mul, mul_comm]
    exact hxy
  have hySq : IsSquare (f y) := (isSquare_iff_exists_sq _).mpr ⟨d / f z, hhalf.symm⟩
  have hroot : f y = half y ^ 2 := by
    rw [show half y = hySq.exists_sq.choose from dif_pos hySq]
    exact hySq.exists_sq.choose_spec
  have he := hinj (hhalf.trans hroot)
  refine ⟨y, hy, ?_⟩
  change π (half y) = π d
  have hz : π (f z) = 1 := (QuotientGroup.eq_one_iff (N := f.range) (f z)).mpr ⟨z, rfl⟩
  rw [← he, _root_.map_div, hz, div_one]

/-- A single finite Galois extension of the geometric function field contains square roots
of all functions whose divisors are even at the finite places and at infinity.
These square roots define unramified quadratic covers of the smooth complete curve.
Geometric Picard two-torsion is finite by Stacks Project, Tag 0C1Z.
The square-class interpretation uses that every nonzero geometric constant is a square. -/
def H1 : Prop :=
  ∀ (L : Type) [Field L] [Algebra (RatFunc ℚ) L] [Algebra ℚ[X] L]
    [IsScalarTower ℚ[X] (RatFunc ℚ) L]
    [CharZero L],
    let V := (RatFunc.inftyValuation ℚ).valuationSubring
    let M := IntermediateField.adjoin L
      (algebraicClosure ℚ (AlgebraicClosure L) : Set (AlgebraicClosure L))
    ∀ [Algebra V L] [IsScalarTower V (RatFunc ℚ) L],
      let R := integralClosure ℚ[X] L
      let S := integralClosure V L
      ∀ [IsFractionRing R L] [IsFractionRing S L],
        let f := (toPrincipalIdeal R L).prod (toPrincipalIdeal S L)
        Module.finrank (RatFunc ℚ) L = 3 →
          ∃ (E : Type) (_ : Field E) (_ : Algebra M E),
            FiniteDimensional M E ∧ IsGalois M E ∧
            ∀ x : Lˣ, IsSquare (f x) →
              IsSquare (Units.map (algebraMap M E).toMonoidHom
                (Units.map (algebraMap L M).toMonoidHom x))

/-- A finite Galois extension splits only finitely many square classes of its base field. -/
def H2 : Prop :=
  ∀ (K E U : Type) [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E] (g : U → Kˣ) (P : U → Prop),
    (∀ x, P x → IsSquare (Units.map (algebraMap K E).toMonoidHom (g x))) →
    ∃ F : Finset U, ∀ x, P x → ∃ y ∈ F, IsSquare (g x / g y)

/-- A function which becomes a square after extending the constants is a square
times an algebraic constant before that extension. -/
def H3 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (x : Lˣ),
    let M := IntermediateField.adjoin L
      (algebraicClosure ℚ (AlgebraicClosure L) : Set (AlgebraicClosure L))
    IsSquare (Units.map (algebraMap L M).toMonoidHom x) →
    ∃ c z : Lˣ, IsIntegral ℚ (c : L) ∧ x = c * z ^ 2

/-- An algebraic constant generates the unit ideal in each chart. -/
def H4 : Prop :=
  ∀ (A L : Type) [CommRing A] [Field L] [CharZero L]
    [Algebra ℚ A] [Algebra A L] [IsScalarTower ℚ A L],
    let R := integralClosure A L
    ∀ [IsFractionRing R L] (c : Lˣ), IsIntegral ℚ (c : L) →
      toPrincipalIdeal R L c = 1

section

set_option maxHeartbeats 800000 in
theorem bridge : H1 → H2 → H3 → H4 →
    ∀ (L : Type) [Field L] [Algebra (RatFunc ℚ) L] [Algebra ℚ[X] L]
      [IsScalarTower ℚ[X] (RatFunc ℚ) L],
      let V := (RatFunc.inftyValuation ℚ).valuationSubring
      ∀ [Algebra V L] [IsScalarTower V (RatFunc ℚ) L],
        let R := integralClosure ℚ[X] L
        let S := integralClosure V L
        ∀ [IsFractionRing R L] [IsFractionRing S L],
          let f := (toPrincipalIdeal R L).prod (toPrincipalIdeal S L)
          Module.finrank (RatFunc ℚ) L = 3 →
            Set.Finite {c : _ ⧸ f.range | c ^ 2 = 1} := by
  intro hgeom hfinite hdesc hconst L _ _ _ _ V _ _ R S _ _ f hd
  let K := RatFunc ℚ
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : FiniteDimensional K L :=
    Module.finite_of_finrank_pos (by rw [hd]; decide)
  have : IsFractionRing V K :=
    (Valuation.valuationSubring.integers (RatFunc.inftyValuation ℚ)).isFractionRing
  have : IsDiscreteValuationRing V := Valuation.valuationSubring_isDiscreteValuationRing _
  have : IsDedekindDomain R := integralClosure.isDedekindDomain ℚ[X] K L
  have : IsDedekindDomain S := integralClosure.isDedekindDomain V K L
  have : IsScalarTower ℚ ℚ[X] L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let ratInV : ℚ →+* V := (algebraMap ℚ K).codRestrict V.toSubring
    (fun x => by
      change RatFunc.inftyValuation ℚ ((algebraMap ℚ (RatFunc ℚ)) x) ≤ 1
      rw [show algebraMap ℚ (RatFunc ℚ) = RatFunc.C from Subsingleton.elim _ _]
      by_cases hx : x = 0
      · simp [hx]
      · rw [RatFunc.inftyValuation.C ℚ hx])
  let : Algebra ℚ V := ratInV.toAlgebra
  have : IsScalarTower ℚ V L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  obtain ⟨E, _, _, _, _, hE⟩ := hgeom L hd
  let M := IntermediateField.adjoin L
    (algebraicClosure ℚ (AlgebraicClosure L) : Set (AlgebraicClosure L))
  let g := Units.map (algebraMap L M).toMonoidHom
  obtain ⟨F, hF⟩ := hfinite M E Lˣ g (fun x => IsSquare (f x)) hE
  refine finite_torsion_of_reps f ?_ F ?_
  · intro d e h
    apply Prod.ext
    · exact square_injective R L (congrArg Prod.fst h)
    · exact square_injective S L (congrArg Prod.snd h)
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hF x hx
    have hs : IsSquare (g (x / y)) := by rw [_root_.map_div]; exact hxy
    obtain ⟨c, z, hc, hz⟩ := hdesc L (x / y) hs
    have hc' : f c = 1 := Prod.ext (hconst ℚ[X] L c hc) (hconst V L c hc)
    exact ⟨y, hy, z, by rw [hz, map_mul, hc', one_mul, map_pow]⟩

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := bridge

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
