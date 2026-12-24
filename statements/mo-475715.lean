import Mathlib

/-!
# Link invariants on a thickened surface (MathOverflow 475715)

Source: https://mathoverflow.net/questions/475715

Let `Σ` be a surface (or more generally any topological space). We consider links as subsets of
the thickened space `Σ × I` (with `I = unitInterval = [0, 1]`), up to ambient homeomorphism.
This formalization constructs an explicit, nontrivial family of link invariants based on
existence of continuous `m`-th roots of circle-valued functions:

1. **Root-based invariant and invariance**: Define `rootInvariant X L` as the set of positive
   integers `m` such that every continuous map `f : C(X, Circle)` admits a continuous `m`-th root
   on `L` (`g : C(L, Circle)` with `∀ x : L, g x ^ m = f x.1`). This set is invariant under any
   ambient homeomorphism `h : X ≃ₜ Y` taking `L` onto `L'`.
2. **Thickened open annulus**: On `ThickenedAnnulus = (Circle × (0, 1)) × unitInterval`, a positive
   integer `m` belongs to `rootInvariant ThickenedAnnulus L` if and only if the single angular
   coordinate map `angularCoord : C(ThickenedAnnulus, Circle)` admits a continuous `m`-th root on
   `L`.
3. **Embedded links with prescribed windings**: For any `k : ℕ` and any tuple of nonnegative
   integers `w : Fin k → ℕ`, there exists a topological embedding
   `e : Fin k × Circle → ThickenedAnnulus` whose `i`-th component has angular map `t ↦ t ^ w i`.
4. **Computation of the invariant**: For that embedded link `L = Set.range e`,
   `rootInvariant ThickenedAnnulus L = {m : ℕ | 0 < m ∧ ∀ i : Fin k, m ∣ w i}`,
   i.e., the set of common positive divisors of the windings `w i`.
-/

namespace OMA.S_mo_475715

/-- The set of positive integers `m` such that every continuous circle-valued map on `X`
admits a continuous `m`-th root when restricted to the subspace `L ⊆ X`. -/
def rootInvariant (X : Type*) [TopologicalSpace X] (L : Set X) : Set ℕ :=
  {m : ℕ | 0 < m ∧ ∀ f : C(X, Circle), ∃ g : C(L, Circle), ∀ x : L, g x ^ m = f x.1}

/-- The open annulus `S¹ × (0, 1)`. -/
abbrev OpenAnnulus : Type := Circle × Set.Ioo (0 : ℝ) 1

/-- The thickened open annulus `(S¹ × (0, 1)) × [0, 1]`. -/
abbrev ThickenedAnnulus : Type := OpenAnnulus × unitInterval

/-- The angular projection from the thickened open annulus to `Circle`. -/
def angularCoord : C(ThickenedAnnulus, Circle) :=
  ⟨fun p => p.1.1, continuous_fst.comp continuous_fst⟩

/-- Existence and invariance of the root-based link invariant, its reduction to the angular
coordinate on the thickened open annulus, and its exact computation on embedded links with
arbitrary prescribed nonnegative windings. -/
theorem main :
    (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
        (L : Set X) (L' : Set Y) (h : X ≃ₜ Y),
        h '' L = L' → rootInvariant X L = rootInvariant Y L') ∧
    (∀ (L : Set ThickenedAnnulus) (m : ℕ),
        m ∈ rootInvariant ThickenedAnnulus L ↔
          0 < m ∧ ∃ g : C(L, Circle), ∀ x : L, g x ^ m = angularCoord x.1) ∧
    (∀ (k : ℕ) (w : Fin k → ℕ),
        ∃ e : Fin k × Circle → ThickenedAnnulus,
          Topology.IsEmbedding e ∧
          (∀ (i : Fin k) (t : Circle), (e (i, t)).1.1 = t ^ w i) ∧
          rootInvariant ThickenedAnnulus (Set.range e) =
            {m : ℕ | 0 < m ∧ ∀ i : Fin k, m ∣ w i}) := by
  sorry

end OMA.S_mo_475715
