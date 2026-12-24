import Mathlib

/-!
# Torsion of continuous profinite and Galois cohomology in all positive degrees

Source: https://mathoverflow.net/q/319134 (question body).

In the question body, the author asks whether the étale cohomology groups `H^q_{et}(ℙ_K^d, 𝔾_m)` in
degrees `q ≥ 2` over a non-archimedean field `K` (including the case `K` algebraically closed) are
torsion, recalling Grothendieck's classical result that `H^q_{et}(X, 𝔾_m)` is torsion for `q ≥ 2`
for broad classes of algebraic spaces/schemes (via reduction to Galois cohomology
`H^q_{et}(Spec K, 𝔾_m) ≅ H^q_{cont}(Gal(K^s/K), (K^s)^×)`).

We formalize the general continuous profinite group cohomology torsion theorem (in homogeneous
cochains, with discrete topology on the coefficient module `M`) and its specialization to Galois
cohomology `H^n_{cont}(Gal(K^s/K), (K^s)^×)` for any field `K` (including `n ≥ 2` and the
vanishing when `K` is algebraically closed):

For a compact topological group `G` admitting a neighborhood basis of open normal subgroups at `1`,
an additive abelian group `M` with a `DistribMulAction G M`, and any degree `n ≥ 1`:
- a continuous (i.e. locally constant, equipping `M` with the discrete topology) homogeneous
  `n`-cochain is a `G`-equivariant locally constant map `f : (Fin (n + 1) → G) → M`;
- the homogeneous differential is `(δ f)(h) = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • f (i.removeNth h)`;
- every continuous homogeneous `n`-cocycle `f` (satisfying `δ f = 0`) is torsion in cohomology:
  there exists a positive integer `k > 0` and a continuous homogeneous `(n - 1)`-cochain `b` with
  `δ b = k • f`.

We then specialize to:
1. `G = Gal(SeparableClosure K / K)` (equipped with the Krull topology) acting on
   `M = Additive (SeparableClosure K)ˣ` for any field `K`: every cohomology class in
   `H^n_{cont}(Gal(K^s/K), (K^s)^×)` (`n ≥ 1`, hence in particular all `n ≥ 2`) is torsion.
2. When `IsAlgClosed K`, `H^n_{cont}(Gal(K^s/K), (K^s)^×)` vanishes identically (`k = 1`).
3. When `M` is uniquely divisible (`∀ k > 0, ∀ m, ∃! m', k • m' = m`), `H^n_{cont}(G, M) = 0` for
   all `n ≥ 1`.

We do not formalize rigid analytic projective spaces `ℙ_K^d`, tubular neighborhoods of hyperplanes,
or étale cohomology of general rigid analytic spaces.

Credit: @yhay81
-/

namespace OMA.S_mo_319134

open scoped Topology

universe u v

theorem main : ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G], (∀ s ∈ 𝓝 (1 : G), ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ (N : Set G) ⊆ s) → ∀ {M : Type v} [AddCommGroup M] [DistribMulAction G M], let isCocycle (n : ℕ) (f : (Fin (n + 1) → G) → M) : Prop := (∀ g h, f (fun i => g * h i) = g • f h) ∧ (∀ h : Fin (n + 1) → G, ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ ∀ u : Fin (n + 1) → G, (∀ i, u i ∈ N) → f (fun i => h i * u i) = f h) ∧ (∀ h : Fin (n + 2) → G, ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • f (i.removeNth h) = 0); let isCochain (n : ℕ) (b : (Fin (n + 1) → G) → M) : Prop := (∀ g h, b (fun i => g * h i) = g • b h) ∧ (∀ h : Fin (n + 1) → G, ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ ∀ u : Fin (n + 1) → G, (∀ i, u i ∈ N) → b (fun i => h i * u i) = b h); (∀ (n : ℕ) (f : (Fin (n + 2) → G) → M), isCocycle (n + 1) f → ∃ (k : ℕ) (b : (Fin (n + 1) → G) → M), 0 < k ∧ isCochain n b ∧ ∀ h : Fin (n + 2) → G, ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • b (i.removeNth h) = k • f h) ∧ ((∀ (k : ℕ), 0 < k → ∀ m : M, ∃! m' : M, k • m' = m) → ∀ (n : ℕ) (f : (Fin (n + 2) → G) → M), isCocycle (n + 1) f → ∃ b : (Fin (n + 1) → G) → M, isCochain n b ∧ ∀ h : Fin (n + 2) → G, ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • b (i.removeNth h) = f h) ∧ (∀ (K : Type u) [Field K] (n : ℕ) (f : (Fin (n + 2) → (SeparableClosure K ≃ₐ[K] SeparableClosure K)) → Additive (SeparableClosure K)ˣ), (∀ g h, f (fun i => g * h i) = Additive.ofMul (Units.map g.toRingEquiv.toRingHom.toMonoidHom (Additive.toMul (f h)))) → (∀ h, ∃ L : FiniteGaloisIntermediateField K (SeparableClosure K), ∀ u : Fin (n + 2) → (SeparableClosure K ≃ₐ[K] SeparableClosure K), (∀ i, u i ∈ L.fixingSubgroup) → f (fun i => h i * u i) = f h) → (∀ h : Fin (n + 3) → (SeparableClosure K ≃ₐ[K] SeparableClosure K), ∑ i : Fin (n + 3), (-1 : ℤ) ^ i.val • f (i.removeNth h) = 0) → ∃ (k : ℕ) (b : (Fin (n + 1) → (SeparableClosure K ≃ₐ[K] SeparableClosure K)) → Additive (SeparableClosure K)ˣ), 0 < k ∧ (∀ g h, b (fun i => g * h i) = Additive.ofMul (Units.map g.toRingEquiv.toRingHom.toMonoidHom (Additive.toMul (b h)))) ∧ (∀ h, ∃ L : FiniteGaloisIntermediateField K (SeparableClosure K), ∀ u : Fin (n + 1) → (SeparableClosure K ≃ₐ[K] SeparableClosure K), (∀ i, u i ∈ L.fixingSubgroup) → b (fun i => h i * u i) = b h) ∧ (∀ h, ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • b (i.removeNth h) = k • f h) ∧ (IsAlgClosed K → k = 1)) := by sorry

end OMA.S_mo_319134
