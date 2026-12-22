import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- MathOverflow 71614, geometric question. Use weak typicality
for an i.i.d. source, with h the entropy (differential entropy
for a density). The identities hold for every centre h, so no
integration or normalization hypotheses are necessary.

First, the exact slab test for every alphabet on positive support.
Second, on the real line, characterize when there is one increasing
coordinate homeomorphism, valid in every dimension and at every
tolerance and centre, taking the likelihood bands to Euclidean
shells. The criterion says that the excess information over the
mode is strictly monotone and covers [0,∞) on each side. This
includes asymmetric profiles. No multiuser capacity claim. -/
namespace OMA.S_mo_71614
open Real

def band {α : Type} (p : α → ℝ) {n : ℕ} (x : Fin n → α) (h ε : ℝ) : Prop :=
  (∀ i, 0 < p (x i)) ∧ |-log (∏ i, p (x i)) - n*h| ≤ n*ε

noncomputable def excess (p : ℝ → ℝ) (m x : ℝ) := log (p m) - log (p x)

def profile (p : ℝ → ℝ) (m : ℝ) : Prop :=
  StrictAntiOn (excess p m) (Set.Iic m) ∧ StrictMonoOn (excess p m) (Set.Ici m) ∧
  ∀ r : ℝ, 0 ≤ r → (∃ x ≤ m, excess p m x = r) ∧ (∃ x ≥ m, excess p m x = r)

def shells (p : ℝ → ℝ) (m : ℝ) (e : ℝ ≃o ℝ) : Prop :=
  e m = 0 ∧ ∀ n : ℕ, ∃ E : (Fin n → ℝ) ≃ₜ (Fin n → ℝ),
    (∀ x i, E x i = e (x i)) ∧ ∀ x h ε, band p x h ε ↔
      |(∑ i, (E x i)^2) - n*(h + log (p m))| ≤ n*ε

theorem main :
    (∀ {α : Type} (p : α → ℝ) {n : ℕ} (x : Fin n → α) (h ε : ℝ),
      band p x h ε ↔ (∀ i, 0 < p (x i)) ∧ |(∑ i, -log (p (x i))) - n*h| ≤ n*ε) ∧
    ∀ (p : ℝ → ℝ) (m : ℝ), (∀ x, 0 < p x) →
      (profile p m ↔ ∃! e : ℝ ≃o ℝ, shells p m e) ∧
      (∀ e, shells p m e → profile p m) := by
  sorry

end OMA.S_mo_71614
