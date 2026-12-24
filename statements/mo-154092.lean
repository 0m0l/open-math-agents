import Mathlib

/-!
# Hilbert's syzygy theorem: d-th syzygy freeness over local rings and singular counterexample

Source: https://mathoverflow.net/questions/154092
(question body asking about Hilbert's syzygy theorem in the analytic setting: finite global
resolution of coherent sheaves on a smooth projective variety by locally free modules;
comment [4] explaining that on a closed complex-analytic subspace `X` of `CP^n`, a resolution
by vector bundles has vector bundle kernel at the `(dim X)`-th step when `X` is smooth, by
Serre's theorem on finiteness of global dimension of regular local rings applied to stalks;
comment [0] noting that the hypothesis "smooth" is necessary in the first sentence.)

Formalization conventions:
- A length-`d` projective syzygy chain from `M₀` to `K` over a commutative ring `R` is a
  sequence of `R`-modules `M : Fin (d + 1) → Type` and projective `R`-modules `P : Fin d → Type`
  with surjective `R`-linear maps `f i : P i →ₗ[R] M i.castSucc` such that `M 0 ≃ₗ[R] M₀`,
  `M (Fin.last d) ≃ₗ[R] K`, and `LinearMap.ker (f i) ≃ₗ[R] M i.succ` for all `i : Fin d`
  (i.e. an exact sequence `0 → K → P_{d-1} → ... → P_0 → M₀ → 0`).
- Part 1 (generalized Schanuel's lemma and syzygy projectivity):
  For any commutative ring `R`, `d : ℕ`, and `R`-modules `M₀ K₁ K₂`, if `M₀` admits a
  length-`d` projective syzygy chain ending in `K₁` and another ending in a projective module
  `K₂` (i.e. `pd_R(M₀) <= d`), then `Module.Projective R K₁`.
- Part 2 (local Noetherian / smooth stalk version, comment [4]):
  If moreover `[IsLocalRing R]`, `[IsNoetherianRing R]`, `Module.Finite R M₀`, and every
  `P i` in the first chain satisfies `Module.Finite R (P i)` (modelling stalks of vector
  bundles), then `Module.Free R K₁ ∧ Module.Finite R K₁` (i.e. the `d`-th syzygy kernel is
  finite free, matching a holomorphic vector bundle stalk at the `(dim X)`-th step).
- Part 3 (necessity of "smooth", comment [0]):
  For every field `k`, over the singular local Artinian ring `R := DualNumber k` (`k[x]/(x^2)`),
  equipping `k` with the residue `R`-module structure via `TrivSqZeroExt.fstHom`, `k` admits a
  length-`d` finite free syzygy chain ending in `k` for every `d : ℕ`, yet `k` is not projective
  over `R` and admits no length-`d` projective syzygy chain ending in a projective module `K`
  for any `d : ℕ`.

What is not formalized:
- We do not formalize coherent analytic sheaves on complex manifolds, the analytic ampleness
  of `O(1)`, or Serre's theorem that regular local rings of Krull dimension `d` have global
  dimension `d`; we formalize the exact algebraic syzygy-kernel implication (via generalized
  Schanuel's lemma and `Module.free_of_flat_of_isLocalRing`) and prove the necessity of
  smoothness via the explicit singular local ring `DualNumber k`.

Credit: @yhay81
-/

namespace OMA.S_mo_154092

theorem main : (∀ (R : Type) [CommRing R] (d : ℕ) (M₀ K₁ K₂ : Type) [AddCommGroup M₀] [Module R M₀] [AddCommGroup K₁] [Module R K₁] [AddCommGroup K₂] [Module R K₂], (∃ (M : Fin (d + 1) → Type) (_ : ∀ i, AddCommGroup (M i)) (_ : ∀ i, Module R (M i)) (P : Fin d → Type) (_ : ∀ i, AddCommGroup (P i)) (_ : ∀ i, Module R (P i)) (_ : ∀ i, Module.Projective R (P i)) (f : ∀ i : Fin d, P i →ₗ[R] M i.castSucc), Nonempty (M 0 ≃ₗ[R] M₀) ∧ Nonempty (M (Fin.last d) ≃ₗ[R] K₁) ∧ ∀ i : Fin d, Function.Surjective (f i) ∧ Nonempty (LinearMap.ker (f i) ≃ₗ[R] M i.succ)) → (∃ (M : Fin (d + 1) → Type) (_ : ∀ i, AddCommGroup (M i)) (_ : ∀ i, Module R (M i)) (P : Fin d → Type) (_ : ∀ i, AddCommGroup (P i)) (_ : ∀ i, Module R (P i)) (_ : ∀ i, Module.Projective R (P i)) (f : ∀ i : Fin d, P i →ₗ[R] M i.castSucc), Nonempty (M 0 ≃ₗ[R] M₀) ∧ Nonempty (M (Fin.last d) ≃ₗ[R] K₂) ∧ ∀ i : Fin d, Function.Surjective (f i) ∧ Nonempty (LinearMap.ker (f i) ≃ₗ[R] M i.succ)) → Module.Projective R K₂ → Module.Projective R K₁) ∧ (∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (d : ℕ) (M₀ K₁ K₂ : Type) [AddCommGroup M₀] [Module R M₀] [Module.Finite R M₀] [AddCommGroup K₁] [Module R K₁] [AddCommGroup K₂] [Module R K₂], (∃ (M : Fin (d + 1) → Type) (_ : ∀ i, AddCommGroup (M i)) (_ : ∀ i, Module R (M i)) (P : Fin d → Type) (_ : ∀ i, AddCommGroup (P i)) (_ : ∀ i, Module R (P i)) (_ : ∀ i, Module.Projective R (P i)) (_ : ∀ i, Module.Finite R (P i)) (f : ∀ i : Fin d, P i →ₗ[R] M i.castSucc), Nonempty (M 0 ≃ₗ[R] M₀) ∧ Nonempty (M (Fin.last d) ≃ₗ[R] K₁) ∧ ∀ i : Fin d, Function.Surjective (f i) ∧ Nonempty (LinearMap.ker (f i) ≃ₗ[R] M i.succ)) → (∃ (M : Fin (d + 1) → Type) (_ : ∀ i, AddCommGroup (M i)) (_ : ∀ i, Module R (M i)) (P : Fin d → Type) (_ : ∀ i, AddCommGroup (P i)) (_ : ∀ i, Module R (P i)) (_ : ∀ i, Module.Projective R (P i)) (f : ∀ i : Fin d, P i →ₗ[R] M i.castSucc), Nonempty (M 0 ≃ₗ[R] M₀) ∧ Nonempty (M (Fin.last d) ≃ₗ[R] K₂) ∧ ∀ i : Fin d, Function.Surjective (f i) ∧ Nonempty (LinearMap.ker (f i) ≃ₗ[R] M i.succ)) → Module.Projective R K₂ → Module.Free R K₁ ∧ Module.Finite R K₁) ∧ (∀ (k : Type) [Field k], letI : Algebra (DualNumber k) k := (TrivSqZeroExt.fstHom k k k).toRingHom.toAlgebra; (∀ d : ℕ, ∃ (M : Fin (d + 1) → Type) (_ : ∀ i, AddCommGroup (M i)) (_ : ∀ i, Module (DualNumber k) (M i)) (P : Fin d → Type) (_ : ∀ i, AddCommGroup (P i)) (_ : ∀ i, Module (DualNumber k) (P i)) (_ : ∀ i, Module.Free (DualNumber k) (P i)) (_ : ∀ i, Module.Finite (DualNumber k) (P i)) (f : ∀ i : Fin d, P i →ₗ[DualNumber k] M i.castSucc), Nonempty (M 0 ≃ₗ[DualNumber k] k) ∧ Nonempty (M (Fin.last d) ≃ₗ[DualNumber k] k) ∧ ∀ i : Fin d, Function.Surjective (f i) ∧ Nonempty (LinearMap.ker (f i) ≃ₗ[DualNumber k] M i.succ)) ∧ ¬ Module.Projective (DualNumber k) k ∧ ¬ ∃ (d : ℕ) (K : Type) (_ : AddCommGroup K) (_ : Module (DualNumber k) K) (_ : Module.Projective (DualNumber k) K), ∃ (M : Fin (d + 1) → Type) (_ : ∀ i, AddCommGroup (M i)) (_ : ∀ i, Module (DualNumber k) (M i)) (P : Fin d → Type) (_ : ∀ i, AddCommGroup (P i)) (_ : ∀ i, Module (DualNumber k) (P i)) (_ : ∀ i, Module.Projective (DualNumber k) (P i)) (f : ∀ i : Fin d, P i →ₗ[DualNumber k] M i.castSucc), Nonempty (M 0 ≃ₗ[DualNumber k] k) ∧ Nonempty (M (Fin.last d) ≃ₗ[DualNumber k] K) ∧ ∀ i : Fin d, Function.Surjective (f i) ∧ Nonempty (LinearMap.ker (f i) ≃ₗ[DualNumber k] M i.succ)) := by sorry

end OMA.S_mo_154092
