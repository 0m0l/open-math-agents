import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Synthetic Differential Geometry and Machine Precision

Source: https://mathoverflow.net/questions/494957 (Guillaume Couffignal)
Credit: @PianothShaveck (astra63-campaign5-A, gpt-6.3-astra)

The question asks for a conceptual bridge, obstructions and the effect on
Fisher geometry. Use the classical functor-of-points model of infinitesimals.
Over every base ring R we test Kock--Lawvere on natural maps on all
commutative R-algebras. Thus dual numbers retain slopes, as in forward
automatic differentiation (suggested by Andrej Bauer in the comments).
Contrast the same axiom with unrestricted set maps.

Attach finite readouts at real points. We include all nearest rounding
rules on arbitrary finite sets of real codes, with arbitrary tie-breaking,
so no uniform spacing is assumed. At representable interior probability
vectors we compare exact synthetic displacements and real displacements
in the very same Fisher-positive direction. We model observation, without
assuming floating-point arithmetic is a ring or building a full smooth topos.
-/

open Filter Topology
noncomputable section
namespace OMA.S_mo_494957

def setKL (R : Type) [CommRing R] : Prop :=
  ∀ f : {x : R // x ^ 2 = 0} → R,
    ∃! c : R × R, ∀ x, f x = c.1 + c.2 * x.val

def jet {R : Type} [CommRing R] (a b : R) (A : CommAlgCat.{0} R) (x : A) : A :=
  algebraMap R A a + algebraMap R A b * x

def naturalKL (R : Type) [CommRing R] : Prop :=
  ∀ f : (A : CommAlgCat.{0} R) → {x : A // x ^ 2 = 0} → A,
    (∀ (A B : CommAlgCat.{0} R) (g : A →ₐ[R] B) x,
      g (f A x) = f B ⟨g x.val, by rw [← map_pow, x.property, map_zero]⟩) →
    ∃! c : R × R, ∀ A x, f A x = jet c.1 c.2 A x.val

def rounds (S : Finset ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ x, q x ∈ S ∧ ∀ y ∈ S, |x - q x| ≤ |x - y|

def interiorLaw {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ ∑ i, p i = 1

theorem main : (∀ (R : Type) [CommRing R], naturalKL R) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R], ¬ setKL R) ∧
    ∀ (S : Finset ℝ) (q : ℝ → ℝ), rounds S q →
    ∀ (n : ℕ) (p v : Fin n → ℝ), interiorLaw p → (∀ i, p i ∈ S) →
      ∑ i, v i = 0 → v ≠ 0 →
      0 < ∑ i, v i ^ 2 / p i ∧
      (∀ᶠ t : ℝ in 𝓝 0, interiorLaw (fun i => p i + t * v i) ∧
        ∀ i, q (p i + t * v i) = p i) ∧
      (∀ (A : CommAlgCat.{0} ℝ) (x : A), x ^ 2 = 0 →
        ∀ (φ : A →ₐ[ℝ] ℝ) i, q (φ (jet (p i) (v i) A x)) = p i) ∧
      (∀ w : Fin n → ℝ, (∀ (A : CommAlgCat.{0} ℝ) (x : A), x ^ 2 = 0 →
        ∀ i, jet (p i) (v i) A x = jet (p i) (w i) A x) → v = w) := by
  sorry

end OMA.S_mo_494957
