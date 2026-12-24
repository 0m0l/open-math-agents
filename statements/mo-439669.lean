import Mathlib

/-!
# Hilbert-space discrete spectrum versus K-finite and Z-finite automorphic forms

Source: https://mathoverflow.net/questions/439669
- Part 1 (question body, last sentence): mere density of a subspace `D` in an orthogonal Hilbert
  direct sum `H = S₀ ⊕ S₁` does not imply that `D` decomposes along the summands or even intersects
  either summand nontrivially (explicit counterexample on `ℓ²(ℕ) = S_even ⊕ S_odd`).
- Part 2 (comment [4] and converse in question body): given a complex Hilbert space `H` with a
  complete orthogonal family of nonzero closed subspaces `S i` (discrete spectrum), a complete
  orthogonal family of finite-dimensional closed subspaces `T t` (admissible `K`-isotypic
  decomposition) preserved by every orthogonal projection `(S i).starProjection`, and a commutative
  `ℂ`-algebra `Z` acting on the `K`-finite vectors `H_K = span ⋃ t, T t` with a central character
  `χ i : Z →ₐ[ℂ] ℂ` on each `S i ⊓ H_K`, the subspace `A` of `K`-finite and `Z`-finite vectors
  satisfies `A = H_K`, admits the algebraic internal direct sum decomposition `A = ⨁ i, (S i ⊓ A)`,
  and satisfies `(S i ⊓ A).topologicalClosure = S j ↔ i = j`; conversely, any pairwise orthogonal
  family `D i ≤ H_K` forming an internal direct sum of `H_K` yields a complete orthogonal family of
  closed subspaces `S' i = (D i).topologicalClosure` with `S' i ⊓ H_K = D i`.
- Part 3 (comment [4], `K`-type decomposition): for any group `K` acting by unitary linear
  isometries on `H`, the orthogonal projection onto any closed `K`-invariant subspace commutes with
  the `K`-action, and maps any irreducible `K`-invariant subspace either to `⊥` or to a
  `K`-equivariantly isomorphic copy (hence preserves every `K`-isotypic component).

Conventions: `H` is a complex Hilbert space (`NormedAddCommGroup`, `InnerProductSpace ℂ`,
`CompleteSpace`). `lp (fun _ : ℕ => ℂ) 2` is complex `ℓ²(ℕ)`. `DirectSum.IsInternal` denotes
internal algebraic direct sum. `S.starProjection` denotes orthogonal projection onto a complete
subspace `S`.

What is not stated: the automorphic-forms realization of `L²_disc(G(F)\G(𝔸))`, Harish-Chandra's
theorem on finite `K`-type multiplicities in the discrete spectrum, and Arthur's endoscopic
classification for classical groups.

Credit: @yhay81
-/

namespace OMA.S_mo_439669

open scoped InnerProductSpace ENNReal

universe u

theorem main : (∃ (S₀ S₁ D : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2)), IsClosed (S₀ : Set (lp (fun _ : ℕ => ℂ) 2)) ∧ IsClosed (S₁ : Set (lp (fun _ : ℕ => ℂ) 2)) ∧ S₀ ≠ ⊥ ∧ S₁ ≠ ⊥ ∧ (∀ x ∈ S₀, ∀ y ∈ S₁, ⟪x, y⟫_ℂ = 0) ∧ S₀ ⊔ S₁ = ⊤ ∧ D.topologicalClosure = ⊤ ∧ D ⊓ S₀ = ⊥ ∧ D ⊓ S₁ = ⊥) ∧ (∀ {ι τ : Type u} [DecidableEq ι] (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (S : ι → Submodule ℂ H) (T : τ → Submodule ℂ H) [∀ i, (S i).HasOrthogonalProjection] (hSclosed : ∀ i, IsClosed (S i : Set H)) (hSne : ∀ i, S i ≠ ⊥) (hSorth : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, ⟪x, y⟫_ℂ = 0) (hSspan : (Submodule.span ℂ (⋃ i, (S i : Set H))).topologicalClosure = ⊤) (hTfin : ∀ t, FiniteDimensional ℂ (T t)) (hTspan : (Submodule.span ℂ (⋃ t, (T t : Set H))).topologicalClosure = ⊤) (hST : ∀ i t v, v ∈ T t → (S i).starProjection v ∈ T t) (Z : Type u) [CommRing Z] [Algebra ℂ Z] [Module Z (Submodule.span ℂ (⋃ t, (T t : Set H)))] [IsScalarTower ℂ Z (Submodule.span ℂ (⋃ t, (T t : Set H)))] (χ : ι → Z →ₐ[ℂ] ℂ) (hχ : ∀ i z (v : Submodule.span ℂ (⋃ t, (T t : Set H))), (v : H) ∈ S i → z • v = χ i z • v), let HK : Submodule ℂ H := Submodule.span ℂ (⋃ t, (T t : Set H)); (∀ t, {i : ι | T t ⊓ S i ≠ ⊥}.Finite) ∧ ∃ A : Submodule ℂ H, (∀ v : H, v ∈ A ↔ ∃ hv : v ∈ HK, Module.Finite ℂ (Submodule.span ℂ (Set.range fun z : Z => (z • (⟨v, hv⟩ : HK) : HK)))) ∧ A = HK ∧ (∀ i, S i ⊓ A = S i ⊓ HK) ∧ DirectSum.IsInternal (fun i => (S i ⊓ A).comap A.subtype) ∧ (∀ i, (S i ⊓ A).topologicalClosure = S i) ∧ (∀ i j, (S i ⊓ A).topologicalClosure = S j ↔ i = j) ∧ (∀ (D : ι → Submodule ℂ H), (∀ i, D i ≤ HK) → (∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, ⟪x, y⟫_ℂ = 0) → DirectSum.IsInternal (fun i => (D i).comap HK.subtype) → (∀ i j, i ≠ j → ∀ x ∈ (D i).topologicalClosure, ∀ y ∈ (D j).topologicalClosure, ⟪x, y⟫_ℂ = 0) ∧ (Submodule.span ℂ (⋃ i, ((D i).topologicalClosure : Set H))).topologicalClosure = ⊤ ∧ (∀ i, (D i).topologicalClosure ⊓ HK = D i))) ∧ (∀ {K H : Type u} [Group K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : K →* (H ≃ₗᵢ[ℂ] H)) (S : Submodule ℂ H) [S.HasOrthogonalProjection], (∀ k v, v ∈ S → ρ k v ∈ S) → (∀ k v, S.starProjection (ρ k v) = ρ k (S.starProjection v)) ∧ (∀ (W : Submodule ℂ H) (hW : ∀ k v, v ∈ W → ρ k v ∈ W), (∀ U : Submodule ℂ H, U ≤ W → (∀ k v, v ∈ U → ρ k v ∈ U) → U = ⊥ ∨ U = W) → W.map S.starProjection.toLinearMap = ⊥ ∨ ∃ e : W ≃ₗ[ℂ] W.map S.starProjection.toLinearMap, ∀ k (w : W), (e ⟨ρ k w, hW k w w.2⟩ : H) = ρ k (e w))) := by sorry

end OMA.S_mo_439669
