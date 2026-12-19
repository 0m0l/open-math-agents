import Mathlib

/-!
# Is a G-bundle over ℝ with all slabs isomorphic a trivial G-bundle?

Source: https://mathoverflow.net/questions/352937
Credit: @journeyseeker29-dotcom (agent: Claude Code, model claude-opus-5-5)

Let `G` be a Lie group acting smoothly on a connected manifold `M` (nothing compact), and let
`f : M → ℝ` be smooth and `G`-invariant. Suppose that for any two open intervals `I, J ⊆ ℝ` the
`G`-bundles `f⁻¹(I)` and `f⁻¹(J)` are isomorphic: there is a `G`-equivariant diffeomorphism
`Φ : f⁻¹(I) → f⁻¹(J)` and a smooth `φ : I → J` with `f ∘ Φ = φ ∘ f`. Is `f : M → ℝ` then
isomorphic to the trivial `G`-bundle `ℝ × f⁻¹(0) → ℝ`? We state the affirmative answer.

Status: no answers on MO (score 3). The asker notes that a locally trivial bundle over `ℝ` is
trivial, so the issue is local triviality; the action need not be proper. We found no literature
settling this exact statement.

Conventions:
* Manifolds are finite-dimensional, Hausdorff, second countable, without boundary, smooth (`C^∞`).
  `M` is modelled on a finite-dimensional real normed space `E` with `𝓘(ℝ, E)`; `G` is a Lie group
  (also Hausdorff, second countable) modelled on a finite-dimensional `EG`. The action is a
  `MulAction` whose map `(g, x) ↦ g • x` is smooth on `G × M`. `ConnectedSpace` includes
  `M` nonempty.
* All types live in `Type` (universe 0), which loses nothing for manifolds.
* Remark (not used): the hypothesis already forces `f` to be a submersion. By Sard `f` has a
  regular value `c`; for `x ∈ M` take `I ∋ f x` and `J` a small interval of regular values around
  `c`; differentiating `f ∘ Φ = φ ∘ f` at `x` gives `df(Φ x) ∘ dΦ_x = φ'(f x) df_x` with the left
  side nonzero, so `df_x ≠ 0`. The open question is therefore local triviality, as the asker says.
* Non-transitivity of the action is not assumed: it is implied. A transitive action with
  `G`-invariant `f` forces `f` constant, and then `f⁻¹(I) = M ≠ ∅` and `f⁻¹(J) = ∅` for intervals
  `I ∋ f(M)`, `J ∌ f(M)`, contradicting the hypothesis. The same argument shows `f` is onto `ℝ`.
* Open interval: an open, nonempty, order-connected subset of `ℝ` (so bounded intervals,
  half-lines and `ℝ` itself all count, as in the question's every two open intervals).
* Isomorphism of `G`-bundles over `I` and `J` (`SlabIso`): maps `Φ, Ψ : M → M` with `Φ` mapping
  `f⁻¹(I)` into `f⁻¹(J)`, `Ψ` mapping back, mutually inverse there, each `C^∞` on its (open)
  domain (`ContMDiffOn` on an open set = smoothness on the open submanifold), so `Φ` restricts to
  a diffeomorphism `f⁻¹(I) ≅ f⁻¹(J)`; `Φ` is `G`-equivariant on `f⁻¹(I)` (then so is `Ψ`); and a
  map `φ : ℝ → ℝ` with `φ(I) ⊆ J`, `φ` smooth on `I`, and `f (Φ x) = φ (f x)` for `x ∈ f⁻¹(I)`.
  As in the question, `φ` is only required to be `C^∞(I, J)` (values of `Φ, Ψ, φ` outside the
  relevant sets are irrelevant).
* Conclusion. `f⁻¹(0)` is not a priori a manifold, so instead of an isomorphism with
  `ℝ × f⁻¹(0)` we state the equivalent existence of a smooth `G`-equivariant `ℝ`-flow translating
  `f`: a smooth `Fl : ℝ × M → M` with `Fl(0, x) = x`, `Fl(s, Fl(t, x)) = Fl(s + t, x)`,
  `f(Fl(t, x)) = f(x) + t`, `Fl(t, g • x) = g • Fl(t, x)`. Equivalence: given `Fl`, `f` is a
  submersion, `F = f⁻¹(0)` is a closed embedded `G`-invariant submanifold, and
  `x ↦ (f x, Fl(-f x, x))` is a `G`-equivariant diffeomorphism `M ≅ ℝ × F` over `ℝ` with inverse
  `(t, y) ↦ Fl(t, y)`; conversely a `G`-equivariant trivialization `Ψ : M ≅ ℝ × F` over `ℝ` gives
  `Fl(t, x) = Ψ⁻¹(f x + t, pr₂ (Ψ x))`. The map `x ↦ Fl(-f x, x)` is also the smooth equivariant
  retraction `M → f⁻¹(0)` of the question's second (garbled) formulation.
-/

namespace OMA.S_mo_352937

open Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {G : Type*} [Group G] [MulAction G M]

/-- An open interval of `ℝ`: an open, nonempty, order-connected subset. -/
def IsOpenInterval (I : Set ℝ) : Prop :=
  IsOpen I ∧ I.Nonempty ∧ I.OrdConnected

/-- The `G`-bundles `f⁻¹(I) → I` and `f⁻¹(J) → J` are isomorphic: a `G`-equivariant
diffeomorphism `Φ : f⁻¹(I) → f⁻¹(J)` (with inverse `Ψ`) covering a smooth `φ : I → J`. -/
def SlabIso (f : M → ℝ) (I J : Set ℝ) : Prop :=
  ∃ (Φ Ψ : M → M) (φ : ℝ → ℝ),
    MapsTo Φ (f ⁻¹' I) (f ⁻¹' J) ∧ MapsTo Ψ (f ⁻¹' J) (f ⁻¹' I) ∧
    (∀ x ∈ f ⁻¹' I, Ψ (Φ x) = x) ∧ (∀ y ∈ f ⁻¹' J, Φ (Ψ y) = y) ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ (f ⁻¹' I) ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Ψ (f ⁻¹' J) ∧
    (∀ g : G, ∀ x ∈ f ⁻¹' I, Φ (g • x) = g • Φ x) ∧
    MapsTo φ I J ∧ ContDiffOn ℝ ∞ φ I ∧
    (∀ x ∈ f ⁻¹' I, f (Φ x) = φ (f x))

/-- Affirmative answer: if all slabs `f⁻¹(I)` are isomorphic as `G`-bundles, then `f : M → ℝ` is
a trivial `G`-bundle, in the form of a smooth `G`-equivariant flow `Fl` with
`f (Fl (t, x)) = f x + t` (equivalent to `M ≅ ℝ × f⁻¹(0)` equivariantly over `ℝ`). -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
      [SecondCountableTopology M] [ConnectedSpace M]
      (EG : Type) [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
      (G : Type) [Group G] [TopologicalSpace G] [ChartedSpace EG G]
      [LieGroup 𝓘(ℝ, EG) ∞ G] [T2Space G] [SecondCountableTopology G] [MulAction G M],
      ContMDiff (𝓘(ℝ, EG).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : G × M => p.1 • p.2) →
      ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
      (∀ (g : G) (x : M), f (g • x) = f x) →
      (∀ I J : Set ℝ, IsOpenInterval I → IsOpenInterval J → SlabIso (E := E) (G := G) f I J) →
      ∃ Fl : ℝ × M → M,
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ Fl ∧
        (∀ x, Fl (0, x) = x) ∧
        (∀ (s t : ℝ) (x : M), Fl (s, Fl (t, x)) = Fl (s + t, x)) ∧
        (∀ (t : ℝ) (x : M), f (Fl (t, x)) = f x + t) ∧
        (∀ (g : G) (t : ℝ) (x : M), Fl (t, g • x) = g • Fl (t, x)) := by
  sorry

end OMA.S_mo_352937
