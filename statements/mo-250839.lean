import Mathlib

/-!
# Is the extension of flows from the product of a system with a K system to itself relatively K?

Source — https://mathoverflow.net/questions/250839
Asked by Siming Tu.
Credit — @evnsnclr

For a K-system and an arbitrary probability-preserving system, the question asks whether every
intermediate factor of the product projection has strictly greater entropy than the base
whenever its map to the base is a non-isomorphism.

The opening sentence specifies a system by one probability-preserving transformation `T`.
We use discrete iterates of that transformation, with no invertibility requirement. In the
definition using positive entropy of non-trivial factors, a factor is non-trivial if it has
a measurable event of probability strictly between zero and one. The definition via
intermediate factor maps is read modulo null sets. An isomorphism here induces an isomorphism
on the algebras of measurable sets modulo null sets. The definition of relative K is for
a non-trivial extension, so the product projection is assumed to be a non-isomorphism.

The strict entropy comparison in the first paragraph uses absolute Kolmogorov–Sinai entropy,
in nats. A measurable finite labelling represents a finite partition. Its entropy rate is
the infimum of normalized positive-length block entropies, which equals the limit by
subadditivity. The arbitrary base in the second paragraph permits infinite entropy.

Numerical controls enumerated words of lengths 1 through 4. For independent uniform labels
on 1, 2, 4 and 8 symbols, the normalized block sums matched the log of the alphabet size.
For a two-point identity with masses 1/4 and 3/4, they matched the single-label Shannon
entropy divided by the block length. Both comparisons used absolute tolerance 10⁻¹².
-/

namespace OMA.S_mo_250839

open MeasureTheory
open scoped ENNReal

universe u v w z

structure System (α : Type u) [MeasurableSpace α] where
  μ : Measure α
  probability : IsProbabilityMeasure μ
  T : α → α
  preserving : MeasurePreserving T μ μ

variable {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]

noncomputable def System.prod (X : System α) (Y : System β) : System (α × β) := by
  letI := X.probability
  letI := Y.probability
  exact ⟨X.μ.prod Y.μ, inferInstance, Prod.map X.T Y.T, X.preserving.prod Y.preserving⟩

def IsFactorMap (X : System α) (Y : System β) (f : α → β) : Prop :=
  MeasurePreserving f X.μ Y.μ ∧ f ∘ X.T =ᵐ[X.μ] Y.T ∘ f

def IsFactorIsomorphism (X : System α) (Y : System β) (f : α → β) : Prop :=
  IsFactorMap X Y f ∧
    ∀ s : Set α, MeasurableSet s →
      ∃ t : Set β, MeasurableSet t ∧ s =ᵐ[X.μ] f ⁻¹' t

def System.Nontrivial (X : System α) : Prop :=
  ∃ s : Set α, MeasurableSet s ∧ 0 < X.μ s ∧ X.μ s < 1

noncomputable def blockEntropy (X : System α) {k : ℕ} (p : α → Fin k) (n : ℕ) : ℝ :=
  ∑ word : Fin n → Fin k,
    Real.negMulLog (X.μ.real {x | ∀ i : Fin n, p ((X.T^[i.val]) x) = word i})

noncomputable def entropy (X : System α) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (p : {p : α → Fin k // Measurable p}),
    ⨅ n : ℕ, ENNReal.ofReal (blockEntropy X p.val (n + 1) / (n + 1 : ℕ))

def IsK (X : System α) : Prop :=
  ∀ {δ : Type z} [MeasurableSpace δ] (W : System δ) (f : α → δ),
    IsFactorMap X W f → W.Nontrivial → 0 < entropy W

def IsRelativelyK (X : System α) (Y : System β) (π : α → β) : Prop :=
  IsFactorMap X Y π ∧
    ∀ {γ : Type w} [MeasurableSpace γ] (Z : System γ) (f : α → γ) (g : γ → β),
      IsFactorMap X Z f → IsFactorMap Z Y g → g ∘ f =ᵐ[X.μ] π →
      ¬ IsFactorIsomorphism Z Y g → entropy Y < entropy Z

theorem main : ∀ (X : System α) (Y : System β),
    IsK.{u, z} X → ¬ IsFactorIsomorphism (X.prod Y) Y Prod.snd →
      IsRelativelyK.{max u v, v, w} (X.prod Y) Y Prod.snd := by
  sorry

end OMA.S_mo_250839
