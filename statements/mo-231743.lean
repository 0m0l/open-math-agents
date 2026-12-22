import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Centralizer of a wreath product action consists of scalar multiples of the identity

Source: https://mathoverflow.net/questions/231743 (comment 1 on the question).
In discussing the normalizer of the image of an induced representation inside a wreath product,
comment 1 states that if the base group representation is absolutely irreducible (so its
centralizer consists only of scalar matrices and it has no nonzero fixed vectors), then the
centralizer of the full wreath product `G ≀ S_m` consists solely of scalar matrices. We formalize
this for any commutative ring `k` (`CommRing k`), `k`-module `V`, group `G` acting `k`-linearly
on `V` via `ρ : G → (V →ₗ[k] V)` with `ρ 1 = id`, scalar centralizer, and no nonzero `G`-fixed
vectors: every `k`-linear endomorphism `T : (Fin m → V) →ₗ[k] (Fin m → V)` commuting with the
componentwise `G^m`-action and the coordinate permutation `S_m`-action is a scalar multiple of
the identity (`∃ c : k, T = c • LinearMap.id`).
Credit: @yhay81

Not stated here: computing the normalizer of the image of a specific induced representation
`GL_2(ℤ_p) → GL_n(ℤ̄_p)` or of proper subgroups of the wreath product.
-/

namespace OMA.S_mo_231743

theorem main :
    ∀ (k V G : Type) [CommRing k] [AddCommGroup V] [Module k V] [Group G]
      (ρ : G → (V →ₗ[k] V)),
      (∀ v : V, ρ 1 v = v) →
      (∀ (S : V →ₗ[k] V), (∀ g : G, S.comp (ρ g) = (ρ g).comp S) →
        ∃ c : k, S = c • LinearMap.id) →
      (∀ v : V, (∀ g : G, ρ g v = v) → v = 0) →
      ∀ (m : ℕ) (T : (Fin m → V) →ₗ[k] (Fin m → V)),
        (∀ (g : Fin m → G) (x : Fin m → V) (i : Fin m),
          T (fun j => ρ (g j) (x j)) i = ρ (g i) (T x i)) →
        (∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → V) (i : Fin m),
          T (fun j => x (σ j)) i = T x (σ i)) →
        ∃ c : k, T = c • LinearMap.id := by
  sorry

end OMA.S_mo_231743
