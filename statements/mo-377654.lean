import Mathlib

/-!
# Do Frobenius algebras have a lattice basis?

Source: https://mathoverflow.net/questions/377654
Credit: @mjsechrest2

Let `K` be the field with two or three elements, `n ≥ 1`, `J = ⟨x₁, …, xₙ⟩ ⊆ K[x₁, …, xₙ]`,
and `I ⊆ J²` an ideal such that `A = K[x₁, …, xₙ] / I` is a finite-dimensional commutative
Frobenius `K`-algebra, meaning its socle `{a ∈ A | ∀ i, xᵢ · a = 0}` is `1`-dimensional over `K`.

Question 1 asks whether `A` always has a `K`-basis of monomials containing `1, x₁, …, xₙ` that
forms a lattice under the canonical (divisibility / componentwise) partial order on monomials.

Conventions:
* `K` is `ZMod p` for `p ∈ {2, 3}`.
* Monomials in `n` variables are indexed by exponent vectors `Fin n →₀ ℕ` with the standard
  componentwise partial order `≤` (which coincides with monomial divisibility).
* `socle I` is the `ZMod p`-submodule `{a : R ⧸ I | ∀ i, mk I (X i) * a = 0}`.
* `IsSubLattice S` asserts that every pair `u, v ∈ S` has both a least upper bound (join) and a
  greatest lower bound (meet) inside `S` with respect to `≤`.
* `main` states Question 1 in the affirmative.
-/

namespace OMA.S_mo_377654

open MvPolynomial

/-- The maximal ideal `⟨X 0, …, X (n-1)⟩` of `MvPolynomial (Fin n) K`. -/
noncomputable def varIdeal (K : Type) [CommRing K] (n : ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) K))

/-- The socle of `R ⧸ I` with respect to the variables `X i`, as a `K`-submodule. -/
noncomputable def socle {K : Type} [Field K] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) :
    Submodule K (MvPolynomial (Fin n) K ⧸ I) where
  carrier := {a | ∀ i : Fin n, Ideal.Quotient.mk I (X i) * a = 0}
  add_mem' ha hb i := by rw [mul_add, ha i, hb i, add_zero]
  zero_mem' i := mul_zero _
  smul_mem' c a ha i := by rw [mul_smul_comm, ha i, smul_zero]

/-- A set of exponent vectors `S ⊆ (Fin n →₀ ℕ)` forms a lattice under the componentwise order
if every pair of elements in `S` has a least upper bound and a greatest lower bound in `S`. -/
def IsMonomialLattice {n : ℕ} (S : Set (Fin n →₀ ℕ)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S,
    (∃ w ∈ S, u ≤ w ∧ v ≤ w ∧ ∀ t ∈ S, u ≤ t → v ≤ t → w ≤ t) ∧
    (∃ z ∈ S, z ≤ u ∧ z ≤ v ∧ ∀ t ∈ S, t ≤ u → t ≤ v → t ≤ z)

/-- Question 1 of MathOverflow 377654: does every finite-dimensional commutative Frobenius
`K`-algebra `K[x₁, …, xₙ] / I` (with `K = 𝔽₂` or `𝔽₃`, `n ≥ 1`, `I ≤ J²`, 1-dimensional socle)
admit a `K`-basis of monomials containing `1, x₁, …, xₙ` that forms a lattice? -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime], (p = 2 ∨ p = 3) →
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (I : Ideal (MvPolynomial (Fin n) (ZMod p))),
          I ≤ (varIdeal (ZMod p) n) ^ 2 →
          FiniteDimensional (ZMod p) (MvPolynomial (Fin n) (ZMod p) ⧸ I) →
          Module.finrank (ZMod p) (socle I) = 1 →
          ∃ S : Set (Fin n →₀ ℕ),
            (0 : Fin n →₀ ℕ) ∈ S ∧
            (∀ i : Fin n, Finsupp.single i 1 ∈ S) ∧
            IsMonomialLattice S ∧
            LinearIndependent (ZMod p)
              (fun m : S => Ideal.Quotient.mk I (monomial m.1 (1 : ZMod p))) ∧
            Submodule.span (ZMod p)
              (Set.range (fun m : S => Ideal.Quotient.mk I (monomial m.1 (1 : ZMod p)))) = ⊤ := by
  sorry

end OMA.S_mo_377654
