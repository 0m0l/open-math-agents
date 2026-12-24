import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H2.R1.H2.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H2.R1.H2
-- Credit: @drdedge

/-!
# Geometric Hecke quotients at good and multiplicative primes

Only an unbounded projected image is needed. The good point count and the
sign of the split torus follow from the action on geometric points.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1_H2_R1

open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum
open scoped Classical

/-- A quotient with Eichler–Shimura operators and conductor support. -/
def H1 : Prop :=
  ∀ N : ℕ, 0 < N →
    ∀ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n
    (a 1 = 1 ∧ ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      a (p*n) + (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * a (n/p) else 0) = a p * a n) →
    (∀ D : ℕ, 0 < D → D ∣ N → D < N →
      ∀ g : CuspForm ((CongruenceSubgroup.Gamma0 D).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      let b := fun n : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff n
      (b 1 = 1 ∧ ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
        b (p*n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ) * b (n/p) else 0) = b p * b n) →
      ¬ (∀ p : ℕ, p.Prime → ¬ p ∣ N → b p = a p)) →
    (∀ n : ℕ, ∃ z : ℤ, a n = (z : ℂ)) →
    ∃ A : WeierstrassCurve ℚ, A.IsElliptic ∧
      ∀ v : HeightOneSpectrum (𝓞 ℚ), [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))] →
      let p := (primesEquiv v).val
      let R := v.adicCompletionIntegers ℚ
      let M := (A.baseChange (v.adicCompletion ℚ)).minimal R
      let k := IsLocalRing.ResidueField R
      let D := M.reduction R
      let F := Affine.Point.map (W' := D.toAffine) (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))
      (M.HasGoodReduction R ↔ ¬ p ∣ N) ∧
      (p^2 ∣ N → ¬ M.HasMultiplicativeReduction R) ∧
      (¬ p^2 ∣ N → ∀ z : ℤ, a p = (z : ℂ) →
        ∃ (J : Type) (_ : AddCommGroup J) (π : J →+ (D.toAffine.baseChange (AlgebraicClosure k)).Point)
          (φ T V : J →+ J),
          (∀ m : ℤ, (∀ x, m • π x = 0) → m = 0) ∧
          (∀ x, π (φ x) = F (π x)) ∧ (∀ x, π (T x) = z • π x) ∧
          if p ∣ N then ∀ x, π (φ x) = (p : ℤ) • π (T x)
          else (∀ x, V (φ x) = (p : ℤ) • x) ∧ ∀ x, T x = φ x + V x)

/-- At a smooth fibre the Frobenius–Verschiebung relation determines the
eigenvalue of the projected Hecke operator from the rational point count. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (D : WeierstrassCurve k), D.IsElliptic →
    let Y := (D.toAffine.baseChange (AlgebraicClosure k)).Point
    let F := Affine.Point.map (W' := D.toAffine)
      (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))
    ∀ (z : ℤ) (J : Type) [AddCommGroup J] (π : J →+ Y) (φ T V : J →+ J),
      (∀ m : ℤ, (∀ x, m • π x = 0) → m = 0) →
      (∀ x, π (φ x) = F (π x)) → (∀ x, π (T x) = z • π x) →
      (∀ x, V (φ x) = (Nat.card k : ℤ) • x) → (∀ x, T x = φ x + V x) →
      z = (Nat.card k : ℤ) + 1 - Nat.card D.toAffine.Point

/-- At a singular fibre an unbounded projected image rules out the additive
group. The toric operator identifies the split sign. -/
def H3 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
    (M : WeierstrassCurve (v.adicCompletion ℚ)) [M.IsMinimal (v.adicCompletionIntegers ℚ)],
    let R := v.adicCompletionIntegers ℚ
    let k := IsLocalRing.ResidueField R
    let D := M.reduction R
    let Y := (D.toAffine.baseChange (AlgebraicClosure k)).Point
    let F := Affine.Point.map (W' := D.toAffine)
      (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))
    ¬ M.HasGoodReduction R →
    ∀ (z : ℤ) (J : Type) [AddCommGroup J] (π : J →+ Y) (φ T : J →+ J),
      (∀ m : ℤ, (∀ x, m • π x = 0) → m = 0) →
      (∀ x, π (φ x) = F (π x)) → (∀ x, π (T x) = z • π x) →
      (∀ x, π (φ x) = (Nat.card k : ℤ) • π (T x)) →
      M.HasMultiplicativeReduction R ∧ (M.HasSplitMultiplicativeReduction R ↔ z = 1)

theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1.H2 := by
  intro geometry smooth singular N hN f a eig prim integral
  obtain ⟨A, hA, packet⟩ := geometry N hN f eig prim integral
  refine ⟨A, hA, ?_⟩
  intro v p R M
  let k := IsLocalRing.ResidueField R
  let D := M.reduction R
  have size : Nat.card k = p :=
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1.residueSize v
  let : Finite k := Nat.finite_of_card_ne_zero (size.symm ▸ (primesEquiv v).property.ne_zero)
  let : Fintype k := Fintype.ofFinite _
  obtain ⟨good, repeated, action⟩ := packet v
  obtain ⟨z, hz⟩ := integral p
  have torus (dvd : p ∣ N) (simple : ¬ p^2 ∣ N) :
      M.HasMultiplicativeReduction R ∧ (M.HasSplitMultiplicativeReduction R ↔ z = 1) := by
    obtain ⟨J, _, π, φ, T, _, faith, equiv, scalar, rel⟩ := action simple z hz
    rw [if_pos dvd] at rel
    apply singular v M (fun h => good.mp h dvd) z J π φ T faith equiv scalar
    intro x
    change π (φ x) = (Nat.card k : ℤ) • π (T x)
    rw [size]
    exact rel x
  refine ⟨good, ?_, ?_, ?_⟩
  · intro away
    have ns : ¬ p^2 ∣ N := fun h => away ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h)
    obtain ⟨J, _, π, φ, T, V, faith, equiv, scalar, rel⟩ := action ns z hz
    rw [if_neg away] at rel
    have he : D.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp (good.mpr away)
    have t := smooth k D he z J π φ T V faith equiv scalar
      (fun x => by rw [size]; exact rel.1 x) rel.2
    rw [hz, t, size]
    push_cast
    rfl
  · exact ⟨fun h => ⟨by
      by_contra away
      exact h.not_hasGoodReduction R (good.mpr away),
      fun sq => repeated sq h⟩, fun h => (torus h.1 h.2).1⟩
  · intro dvd simple
    rw [hz, (torus dvd simple).2]
    norm_cast

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1_H2_R1
