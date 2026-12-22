import Mathlib

/-!
Source: https://mathoverflow.net/questions/146752

Does a Banach space of test functions have a continuous dual that is a space of
distributions strictly containing all tempered distributions on Euclidean space?

We use real-valued distributions in every positive dimension. The comparison is by
restriction to the same smooth compactly supported test functions. The Banach
test space contains those functions by an injective linear map with dense range.
Each Banach functional must restrict to an ordinary distribution. Every tempered
distribution must be represented in the Banach dual on the compactly supported
tests. Strict containment also requires a Banach functional that is not represented
by any tempered distribution. The example of an exponential weight in the question
does not restrict the choice of Banach space.
-/

namespace OMA.S_mo_146752

abbrev Ambient (d : ℕ) := Fin d → ℝ

abbrev Test (d : ℕ) :=
  TestFunction (⊤ : TopologicalSpace.Opens (Ambient d)) ℝ ⊤

abbrev Schwartz (d : ℕ) := SchwartzMap (Ambient d) ℝ

noncomputable def asSchwartz {d : ℕ} (f : Test d) : Schwartz d :=
  f.hasCompactSupport.toSchwartzMap f.contDiff

structure BanachTests (d : ℕ) where
  space : Type
  [normed : NormedAddCommGroup space]
  [scalars : NormedSpace ℝ space]
  [complete : CompleteSpace space]
  includeTest : Test d →ₗ[ℝ] space
  injective : Function.Injective includeTest
  dense : DenseRange includeTest

def StrictlyContainsTempered {d : ℕ} (B : BanachTests d) : Prop :=
  letI := B.normed
  letI := B.scalars
  (∀ T : B.space →L[ℝ] ℝ, Continuous (fun f : Test d => T (B.includeTest f))) ∧
  (∀ S : Schwartz d →L[ℝ] ℝ, ∃ T : B.space →L[ℝ] ℝ,
    ∀ f : Test d, T (B.includeTest f) = S (asSchwartz f)) ∧
  (∃ T : B.space →L[ℝ] ℝ, ∀ S : Schwartz d →L[ℝ] ℝ,
    ∃ f : Test d, T (B.includeTest f) ≠ S (asSchwartz f))

theorem main :
    ∃ d : ℕ, 0 < d ∧ ∃ B : BanachTests d, StrictlyContainsTempered B := by
  sorry

end OMA.S_mo_146752
