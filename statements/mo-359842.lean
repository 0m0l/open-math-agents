import Mathlib

/-!
# Convergence of Fuchsian groups and existence of suitable homeomorphisms

Source: https://mathoverflow.net/questions/359842
Credit: @bufoproover

Let `(Γn n)` be a sequence of Fuchsian groups, meaning discrete subgroups of
`PSL(2, ℝ)` with its usual quotient topology. The sequence converges to a
subgroup `Γ` if there are group isomorphisms `τ n : Γ ≃* Γn n` such that, for
every `σ ∈ Γ`, the elements `τ n σ` converge to `σ` in `PSL(2, ℝ)`. No separate
discreteness hypothesis is imposed on `Γ`.

The proposed lemma says that for any such sequence and given isomorphisms,
there are homeomorphisms `φ n : ℍ² / Γ ≃ₜ ℍ² / Γn n` with continuous lifts
`lift n : ℍ² → ℍ²` satisfying `lift n ∘ σ = τ n σ ∘ lift n` for every `σ ∈ Γ`.
The indices are natural numbers starting at zero, and the homeomorphisms and
lifts are required at every index, not just eventually.

Here `ℍ²` is the upper half-plane with its hyperbolic metric. Its quotients
are orbit spaces with the quotient topology. The Möbius action is expressed
using representatives in `SL(2, ℝ)`: the orbits for a subgroup are the orbits
of its full preimage in `SL(2, ℝ)`, and the equivariance equation is written for
representatives of `σ` and `τ n σ`. A lift makes the square with the two orbit
projections commute; no freeness of the actions is assumed.

The lifts are required to converge to the identity uniformly on every compact
subset of `ℍ²`. The pointwise limit displayed by the source, `lift n x → x`
for every `x ∈ ℍ²`, is also recorded explicitly as the weaker consequence,
not as an equivalent condition.
-/

namespace OMA.S_mo_359842

abbrev SL2R := Matrix.SpecialLinearGroup (Fin 2) ℝ

abbrev PSL2R := Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

noncomputable def project : SL2R →* PSL2R :=
  QuotientGroup.mk' (Subgroup.center SL2R)

abbrev OrbitSpace (G : Subgroup PSL2R) :=
  Quotient (MulAction.orbitRel (↥(G.comap project)) UpperHalfPlane)

noncomputable def orbitProjection (G : Subgroup PSL2R) :
    UpperHalfPlane → OrbitSpace G :=
  Quotient.mk (MulAction.orbitRel (↥(G.comap project)) UpperHalfPlane)

theorem main :
    ∀ (Γ : Subgroup PSL2R) (Γn : ℕ → Subgroup PSL2R),
      (∀ n, DiscreteTopology (↥(Γn n))) →
      ∀ (τ : (n : ℕ) → Γ ≃* Γn n),
        (∀ σ : Γ,
          Filter.Tendsto (fun n => (τ n σ : PSL2R)) Filter.atTop
            (nhds (σ : PSL2R))) →
        ∃ (φ : (n : ℕ) → Homeomorph (OrbitSpace Γ) (OrbitSpace (Γn n)))
          (lift : ℕ → ContinuousMap UpperHalfPlane UpperHalfPlane),
          (∀ (n : ℕ) (x : UpperHalfPlane),
            orbitProjection (Γn n) (lift n x) = φ n (orbitProjection Γ x)) ∧
          (∀ (n : ℕ) (σ : Γ) (g h : SL2R),
            project g = (σ : PSL2R) →
            project h = (τ n σ : PSL2R) →
            ∀ x : UpperHalfPlane, lift n (g • x) = h • lift n x) ∧
          (∀ K : Set UpperHalfPlane, IsCompact K →
            TendstoUniformlyOn (fun n x => lift n x) id Filter.atTop K) ∧
          (∀ x : UpperHalfPlane,
            Filter.Tendsto (fun n => lift n x) Filter.atTop (nhds x)) := by
  sorry

end OMA.S_mo_359842
