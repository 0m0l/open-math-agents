import Mathlib

/-!
Source: https://mathoverflow.net/questions/179803

Ferenczi's Corollary 3: a minimal, uniquely ergodic, two-sided subshift on a
finite alphabet with sub-affine word complexity is not strongly mixing.
The invariant probability is nonatomic, as in the paper's definition of
strong mixing. Sub-affine complexity means that the number of length-`n`
words is bounded by `C * n` for all positive `n`. Minimality is expressed
by the equivalent uniform occurrence of each language word in every point.
For the invertible shift, the mixing limit for images is equivalently the
limit for preimages with the two measurable sets exchanged.
-/

open MeasureTheory Filter
open scoped Topology

namespace OMA.S_mo_179803

abbrev Sequence (a : ℕ) := ℤ → Fin a

def translate {a : ℕ} (k : ℤ) (x : Sequence a) : Sequence a :=
  fun j => x (k + j)

def shift {a : ℕ} {X : Set (Sequence a)}
    (hX : ∀ k x, x ∈ X → translate k x ∈ X) (k : ℤ) (x : X) : X :=
  ⟨translate k x, hX k x x.property⟩

def block {a : ℕ} (n : ℕ) (x : Sequence a) (t : ℤ) : Fin n → Fin a :=
  fun j => x (t + (j.val : ℤ))

noncomputable def language {a : ℕ} (X : Set (Sequence a)) (n : ℕ) :
    Finset (Fin n → Fin a) :=
  (Set.range fun x : X => block n x.val 0).toFinite.toFinset

def Minimal {a : ℕ} (X : Set (Sequence a)) : Prop :=
  ∀ (n : ℕ) (y : X), ∃ M : ℕ, ∀ x : X, ∃ t : ℕ,
    t ≤ M ∧ block n x.val t = block n y.val 0

def StronglyMixing {a : ℕ} {X : Set (Sequence a)}
    (hX : ∀ k x, x ∈ X → translate k x ∈ X) (μ : Measure X) : Prop :=
  ∀ (A B : Set X), MeasurableSet A → MeasurableSet B →
    Tendsto (fun n : ℕ => μ (A ∩ (shift hX n) ⁻¹' B)) atTop (𝓝 (μ A * μ B))

theorem main : ∀ {a : ℕ} (X : Set (Sequence a)) (hclosed : IsClosed X)
    (hX : ∀ k x, x ∈ X → translate k x ∈ X) (hmin : Minimal X)
    (μ : Measure X) (hprob : IsProbabilityMeasure μ) (hatoms : NullSingletonClass μ)
    (hpres : MeasurePreserving (shift hX 1) μ μ)
    (huniq : ∀ ν : Measure X, IsProbabilityMeasure ν →
      MeasurePreserving (shift hX 1) ν ν → ν = μ)
    (hcomplex : ∃ C : ℕ, ∀ n : ℕ, 0 < n → (language X n).card ≤ C * n),
    ¬ StronglyMixing hX μ := by
  sorry

end OMA.S_mo_179803
