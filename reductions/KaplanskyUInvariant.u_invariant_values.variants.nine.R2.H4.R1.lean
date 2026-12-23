import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2
import Mathlib

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

/-!
# A matrix obstruction for the even Clifford algebra of a 9-form

If the even Clifford algebra were an 8-by-8 quaternion matrix algebra, its
action on eight quaternionic coordinates would give a scalar representation
of dimension 32. The eight bivectors formed with the last basis vector would
then solve a system of matrix equations over the quadric function field.
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2_H4_R1

/-- The scalar representation obtained from eight quaternionic coordinates. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] (p q : R),
    Nonempty (Matrix (Fin 8) (Fin 8) (QuaternionAlgebra R p 0 q) →ₐ[R]
      Matrix (Fin 8 × Fin 4) (Fin 8 × Fin 4) R)

/-- Every diagonal 9-form supplies the eight bivectors in its even Clifford algebra. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] (a : Fin 9 → R),
    let C := CliffordAlgebra.even (QuadraticMap.weightedSumSquares R a)
    ∃ g : Fin 8 → C,
      (∀ i, g i * g i = algebraMap R C (-(a i.castSucc * a (Fin.last 8)))) ∧
      ∀ i j, i ≠ j → g i * g j = -(g j * g i)

/-- Over the affine quadric function field, the eight relations have no
32-by-32 scalar matrix solution for an essential 9-form. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K),
    (∀ i, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i, a i * x i ^ 2) = 0 → x = 0) →
    (∀ c : K, c ≠ 0 → ∀ u : Fin 4 → K, (∀ j, u j ≠ 0) →
      ∀ T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ b : Fin 10 → K, (∀ y : Fin 10 → K, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
      let P := MvPolynomial (Fin 8) K
      let L := FractionRing P
      let δ := -algebraMap K L (b 8)⁻¹ * (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap P L (MvPolynomial.X k)) ^ 2)
      let Q := QuadraticAlgebra L δ 0
      let M := Matrix (Fin 8 × Fin 4) (Fin 8 × Fin 4) Q
      let d := fun i => algebraMap K Q (a i)
      ¬ ∃ g : Fin 8 → M,
        (∀ i, g i * g i = algebraMap Q M (-(d i.castSucc * d (Fin.last 8)))) ∧
        ∀ i j, i ≠ j → g i * g j = -(g j * g i)

theorem main : H1 → H2 → H3 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2.H4 := by
  intro act bivectors obstruct K _ _ a ha anis nonPfister nonsplit b hb P L δ Q p q _ _
  refine ⟨fun e => ?_⟩
  let aQ : Fin 9 → Q := fun i => algebraMap K Q (a i)
  obtain ⟨ρ⟩ := act Q p q
  let φ := ρ.comp e.toAlgHom
  obtain ⟨g, square, swap⟩ := bivectors Q aQ
  apply obstruct K a ha anis nonPfister nonsplit b hb
  refine ⟨fun i => φ (g i), ?_, ?_⟩
  · intro i
    rw [← map_mul, square, φ.commutes]
  · intro i j hij
    rw [← map_mul, swap i j hij, map_neg, map_mul]

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2_H4_R1
