import Mathlib

/-!
# Extensions of completely positive mappings

Source: https://mathoverflow.net/questions/104373

A single counterexample answers Question 1, its monotone-complete variant, and
Question 2 in the negative. The example has commutative A. Both prescriptions
send the strong limit x to zero, and the common extension sends the positive
operator x − 1 to −1. Positivity is necessary for 2-positivity, as one sees
by applying the matrix amplification to the diagonal matrix with entries v and 0
for a positive v.

The closed unital star subalgebras of bounded operators represent the two
C*-algebras. The equation on the inclusion makes φ an onto retraction and
gives its idempotence under that inclusion. The annihilator clause is the AW*
axiom: p is a projection and pa = a means a belongs to the right ideal pA.
The next clause is monotone completeness, expressed as existence of a least
upper bound in A for every nonempty, upward directed, upper-bounded family
of self-adjoint elements of A. The inequalities use Mathlib's Loewner order.

The pointwise-convergence topology on bounded operators is the strong operator
topology. Finite subsets ordered by inclusion index the net. Its images under
φ are all zero, which is permitted for a retraction with a kernel. The original
net still satisfies all the convergence, boundedness, commutation and
self-adjointness hypotheses, including x lying outside B.

The upper-bound and leastness clauses for zero give the prescription in
Question 1, both with the AW* hypothesis and with monotone completeness.
Since A is abelian, A itself is its maximal abelian subalgebra. The separate
strong convergence clause for the images gives the prescription in Question 2.
That question's target span of A and z equals A here, since z = 0. The domain
of the extension is the complex linear span of B and x.

No answer was found on the MathOverflow page or in the literature.
-/

namespace OMA.S_mo_104373

open Set Filter
open scoped Topology

abbrev Op (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H

noncomputable abbrev sot {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Op H) : H →Lₚₜ[ℂ] H :=
  ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℂ) H
    {s : Set H | s.Finite} T

theorem main :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (K : Type) (A B : StarSubalgebra ℂ (Op H))
      (hAB : A ≤ B) (φ : B →⋆ₐ[ℂ] A) (u : Finset K → B) (x : Op H),
      IsClosed (A : Set (Op H)) ∧ IsClosed (B : Set (Op H)) ∧
      (∀ b ∈ B, sot b ∈ closure (sot '' (A : Set (Op H)))) ∧
      (∀ a : A, φ (StarSubalgebra.inclusion hAB a) = a) ∧
      (∀ a b : A, Commute a b) ∧
      (∀ S : Set A, ∃ p : A, IsStarProjection p ∧
        ∀ a : A, (∀ b ∈ S, b * a = 0) ↔ p * a = a) ∧
      (∀ S : Set (Op H), S.Nonempty → S ⊆ (A : Set (Op H)) →
        (∀ a ∈ S, IsSelfAdjoint a) → DirectedOn (· ≤ ·) S →
        (∃ z ∈ A, IsSelfAdjoint z ∧ ∀ a ∈ S, a ≤ z) →
        ∃ y ∈ A, IsSelfAdjoint y ∧ (∀ a ∈ S, a ≤ y) ∧
          ∀ z ∈ A, IsSelfAdjoint z → (∀ a ∈ S, a ≤ z) → y ≤ z) ∧
      Monotone (fun s => (u s : Op H)) ∧
      (∀ s, IsSelfAdjoint (u s : Op H)) ∧
      (∀ s t, Commute (u s : Op H) (u t : Op H)) ∧
      (∀ s, ‖(u s : Op H)‖ ≤ 2) ∧
      Tendsto (fun s => sot (u s : Op H)) atTop (𝓝 (sot x)) ∧
      sot x ∈ closure (sot '' (A : Set (Op H))) ∧ x ∉ B ∧
      (∀ s, φ (u s) = 0) ∧
      ((∀ s, (φ (u s) : Op H) ≤ 0) ∧
        ∀ a : A, IsSelfAdjoint (a : Op H) →
          (∀ s, (φ (u s) : Op H) ≤ a) → (0 : Op H) ≤ a) ∧
      Tendsto (fun s => sot (φ (u s) : Op H)) atTop (𝓝 (sot 0)) ∧
      (let U := Submodule.span ℂ ((B : Set (Op H)) ∪ {x})
       ∃ (ψ : U →ₗ[ℂ] A) (v : U),
         (∀ (b : B) (h : (b : Op H) ∈ U), ψ ⟨b, h⟩ = φ b) ∧
         (∀ h : x ∈ U, ψ ⟨x, h⟩ = 0) ∧
         (v : Op H).IsPositive ∧ ¬ (ψ v : Op H).IsPositive) := by
  sorry

end OMA.S_mo_104373
