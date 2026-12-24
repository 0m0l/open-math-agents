import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.BigOperators

/-!
Source: https://mathoverflow.net/questions/311178
Credit: @Kay0k1

Algebraic coinduction with K-finite test modules, without a Levi hypothesis.
Take R to S to be the map of associative action algebras (for example,
enveloping algebras with group operators adjoined). The produced module
consists of R-equivariant linear functions on S with right translation.
Evaluation at one gives the universal lift; it preserves finite spanning
witnesses for K-orbits. No integration of the compact Lie algebra action,
unitarity, admissibility or nonvanishing of a derived functor is asserted.
-/

namespace OMA.S_mo_311178

def produced {k R S V : Type} [Field k] [Ring R] [Ring S] [Algebra k S]
    [AddCommGroup V] [Module k V] [Module R V] (i : R →+* S)
    (f : S →ₗ[k] V) : Prop := ∀ r s, f (i r * s) = r • f s

theorem main :
    ∀ (k R S V W K : Type) [Field k] [Ring R] [Ring S] [Algebra k S]
      [AddCommGroup V] [Module k V] [Module R V] [AddCommGroup W]
      [Module k W] [Module S W] [IsScalarTower k S W] [SMulCommClass S k W]
      [Group K] (i : R →+* S) (κ : K →* S) (a : W →ₗ[k] V),
      (∀ r w, a (i r • w) = r • a w) →
      (∃! F : W →ₗ[k] S →ₗ[k] V, (∀ w, produced i (F w)) ∧
        (∀ w, F w 1 = a w) ∧ (∀ t w s, F (t • w) s = F w (s*t))) ∧
      (∀ (w : W) (n : ℕ) (b : Fin n → W) (c : K → Fin n → k),
        (∀ g, κ g • w = ∑ j, c g j • b j) →
        ∀ g s, a ((s * κ g) • w) = ∑ j, c g j • a (s • b j)) := by
  sorry

end OMA.S_mo_311178
