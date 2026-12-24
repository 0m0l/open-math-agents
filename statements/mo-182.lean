import Mathlib

/-!
# Is there a finite-index finite-depth II_1 subfactor which is more than 7-super-transitive?

Source: https://mathoverflow.net/questions/182/is-there-a-finite-index-finite-depth-ii-1-subfactor-which-is-more-than-7-sup
Posed by Kim Morrison (2009-10-07).
Credit: @chenyangsu

Question: Excluding the A_n and D_n families below index 4 (which are arbitrarily
super-transitive), does there exist a finite-index (index > 4), finite-depth II_1
subfactor that is more than 7-super-transitive (i.e. at least 8-super-transitive)?

Formalization conventions:
- A II_1 factor M on a Hilbert space H with faithful normal tracial state
  tau(x) = inner Omega (x Omega) is a concrete von Neumann algebra M : VonNeumannAlgebra H
  that is a factor (trivial center M ∩ M' = C * 1), infinite-dimensional over C, and admits
  a tracial separating unit vector Omega : H.
- A finite-index II_1 subfactor M 0 <= M 1 with Jones index idx = [M 1 : M 0] is represented
  together with its Jones basic construction tower M : N -> VonNeumannAlgebra H and Jones
  projections e : N -> (H ->L[C] H) acting on a common Hilbert space H (for instance the GNS
  space L^2(M_infty, tau_infty)) with tracial separating unit vector Omega : H. By the
  Pimsner-Popa / Jones characterization of the basic construction, the axioms in IsJonesTower
  uniquely determine the Jones tower M (k + 2) = <M (k + 1), e k> up to normal *-isomorphism
  fixing M (k + 1) and force [M 1 : M 0] = idx.
- Higher relative commutants are A_k = (M 0)' ∩ M k (so A_0 = N' ∩ N, A_1 = N' ∩ M,
  A_2 = N' ∩ M_1, ..., A_k = N' ∩ M_{k-1} in the standard M_{-1} = N, M_0 = M indexing).
- Finite depth holds iff the dimensions of the centers Z((M 0)' ∩ M k) are uniformly bounded
  in k (equivalently, the principal graph has finitely many vertices).
- n-super-transitivity (for index > 4) holds iff for every k <= n, the complex dimension of
  (M 0)' ∩ M k equals the k-th Catalan number catalan k (equivalently, the principal graph
  starts with the linear segment A_{n+1} of n edges before the first branch point: Haagerup
  and S_4 < S_5 are 3-ST, Asaeda-Haagerup is 5-ST, extended Haagerup is 7-ST). Being more
  than 7-super-transitive is therefore 8-super-transitivity (IsSuperTransitive M 8).
-/

namespace OMA.S_mo_182

open scoped InnerProductSpace

/-- A von Neumann algebra `M` on a complex Hilbert space `H` is a factor if its center
`M ∩ M'` consists solely of scalar multiples of the identity. -/
def IsFactor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) : Prop :=
  ∀ x : H →L[ℂ] H, x ∈ M → x ∈ M.commutant → ∃ c : ℂ, x = c • (1 : H →L[ℂ] H)

/-- A unit vector `Ω : H` defines a faithful normal tracial state `x ↦ ⟪Ω, x Ω⟫_ℂ` on `M`
when it is tracial and separating for `M`. -/
def IsTracialSeparatingVector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (Ω : H) : Prop :=
  ‖Ω‖ = 1 ∧
  (∀ x ∈ M, ∀ y ∈ M, ⟪Ω, (x * y) Ω⟫_ℂ = ⟪Ω, (y * x) Ω⟫_ℂ) ∧
  (∀ x ∈ M, x Ω = 0 → x = 0)

/-- A von Neumann algebra `M` on `H` is a type II₁ factor with faithful normal tracial state
given by `Ω` if it is an infinite-dimensional factor for which `Ω` is a tracial separating
unit vector. -/
def IsTypeII1Factor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (Ω : H) : Prop :=
  IsFactor M ∧
  ¬ FiniteDimensional ℂ M.toStarSubalgebra ∧
  IsTracialSeparatingVector M Ω

/-- The relative commutant `N' ∩ P` of two von Neumann algebras on `H`,
as a ⋆-subalgebra of `H →L[ℂ] H`. -/
noncomputable def relativeCommutant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N P : VonNeumannAlgebra H) : StarSubalgebra ℂ (H →L[ℂ] H) :=
  N.commutant.toStarSubalgebra ⊓ P.toStarSubalgebra

/-- A tower `M : ℕ → VonNeumannAlgebra H` with Jones projections `e : ℕ → (H →L[ℂ] H)`,
common tracial separating unit vector `Ω : H`, and index `idx : ℝ` is a Jones basic
construction tower for the finite-index II₁ subfactor `M 0 ≤ M 1` if:
- every `M k` is a type II₁ factor with trace `x ↦ ⟪Ω, x Ω⟫_ℂ`;
- `M k ≤ M (k + 1)` for all `k`;
- each `e k ∈ M (k + 2)` is a star projection commuting with `M k`;
- `e k` implements the trace-preserving conditional expectation `M (k + 1) → M k`;
- the Markov trace property `(idx : ℂ) * ⟪Ω, (b * e k) Ω⟫_ℂ = ⟪Ω, b Ω⟫_ℂ` holds for all
  `b ∈ M (k + 1)`;
- `M (k + 2)` is generated as a von Neumann algebra by `M (k + 1)` and `e k`. -/
def IsJonesTower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : ℕ → VonNeumannAlgebra H) (e : ℕ → (H →L[ℂ] H)) (Ω : H) (idx : ℝ) : Prop :=
  0 < idx ∧
  (∀ k : ℕ, IsTypeII1Factor (M k) Ω) ∧
  (∀ k : ℕ, M k ≤ M (k + 1)) ∧
  (∀ k : ℕ, e k ∈ M (k + 2)) ∧
  (∀ k : ℕ, IsStarProjection (e k)) ∧
  (∀ k : ℕ, e k ∈ (M k).commutant) ∧
  (∀ k : ℕ, ∀ b ∈ M (k + 1), ∃ a ∈ M k,
    e k * b * e k = a * e k ∧
    ∀ x ∈ M k, ⟪Ω, (b * x) Ω⟫_ℂ = ⟪Ω, (a * x) Ω⟫_ℂ) ∧
  (∀ k : ℕ, ∀ b ∈ M (k + 1), (idx : ℂ) * ⟪Ω, (b * e k) Ω⟫_ℂ = ⟪Ω, b Ω⟫_ℂ) ∧
  (∀ k : ℕ, Set.centralizer (Set.centralizer ((M (k + 1) : Set (H →L[ℂ] H)) ∪ {e k})) =
    (M (k + 2) : Set (H →L[ℂ] H)))

/-- A Jones tower `M` has finite depth if the complex dimensions of the centers of the higher
relative commutants `(M 0)' ∩ M k` are uniformly bounded in `k` (equivalently, the principal
graph has finitely many vertices). -/
def IsFiniteDepth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : ℕ → VonNeumannAlgebra H) : Prop :=
  ∃ C : ℕ, ∀ k : ℕ,
    Module.rank ℂ (Subalgebra.center ℂ (relativeCommutant (M 0) (M k))) ≤ (C : Cardinal)

/-- A Jones tower `M` is `n`-super-transitive if for every `k ≤ n`, the relative commutant
`(M 0)' ∩ M k` has complex dimension equal to the `k`-th Catalan number `catalan k`. -/
def IsSuperTransitive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : ℕ → VonNeumannAlgebra H) (n : ℕ) : Prop :=
  ∀ k : ℕ, k ≤ n →
    Module.rank ℂ (relativeCommutant (M 0) (M k)) = (catalan k : Cardinal)

/-- Existence of a finite-index (index > 4), finite-depth II₁ subfactor that is more than
7-super-transitive (i.e. 8-super-transitive). -/
theorem main :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (M : ℕ → VonNeumannAlgebra H) (e : ℕ → (H →L[ℂ] H)) (Ω : H) (idx : ℝ),
      IsJonesTower M e Ω idx ∧
      4 < idx ∧
      IsFiniteDepth M ∧
      IsSuperTransitive M 8 := by
  sorry

end OMA.S_mo_182
