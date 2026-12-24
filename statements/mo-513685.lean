import Mathlib

/-!
Source: https://mathoverflow.net/questions/513685

For a smooth Morse function on a closed Riemannian manifold, the Cohen–Jones–Segal
flow category is defined without Morse–Smale transversality. Its objects are critical
points. Its morphisms from a to b are continuous curves on [f b, f a], with the
specified endpoints, parametrized by f and following the gradient trajectories
on their regular parts. The hom spaces have the compact-open subspace topology.
Composition is continuous concatenation and the identities are constant curves.
This is the construction on pages 3–4 of Morse Theory and Classifying Spaces.

The increasing height coordinate reverses the downward flow orientation of its
parameter; the velocity in the height coordinate is grad f divided by its squared
length. The direction of the morphism is still from the upper endpoint to the lower.
-/

namespace OMA.S_mo_513685

open Set Manifold Bundle Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

noncomputable abbrev Model (n : ℕ) := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

abbrev Critical (f : M → ℝ) := {x : M // mfderiv (Model n) 𝓘(ℝ, ℝ) f x = 0}

def Nondegenerate (f : M → ℝ) (x : M) : Prop :=
  let e := extChartAt (Model n) x
  Function.Injective (fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e x))

variable [IsManifold (Model n) ∞ M]

abbrev Metric := ContMDiffRiemannianMetric (Model n) ∞ (EuclideanSpace ℝ (Fin n)) (TangentSpace (Model n) : M → Type)

def RegularGerm (f : M → ℝ) (g : Metric (n := n) (M := M)) {l u : ℝ}
    (γ : C(Icc l u, M)) (t : Icc l u) : Prop :=
  ∃ η : ℝ → M, ∃ v : TangentSpace (Model n) (η t),
    η t = γ t ∧
    (∀ᶠ s : ℝ in 𝓝 (t : ℝ), ∀ hs : s ∈ Icc l u, η s = γ ⟨s, hs⟩) ∧
    ContMDiffAt 𝓘(ℝ, ℝ) (Model n) ∞ η t ∧
    (∀ w, g.inner (η t) v w = mfderiv (Model n) 𝓘(ℝ, ℝ) f (η t) w) ∧
    HasMFDerivAt 𝓘(ℝ, ℝ) (Model n) η t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight ((g.inner (η t) v v)⁻¹ • v))

def IsFlowCurve (f : M → ℝ) (g : Metric (n := n) (M := M)) (a b : Critical (n := n) f)
    (γ : C(Icc (f b) (f a), M)) : Prop :=
  f b ≤ f a ∧
  (∀ t : Icc (f b) (f a), (t : ℝ) = f a → γ t = a) ∧
  (∀ t : Icc (f b) (f a), (t : ℝ) = f b → γ t = b) ∧
  (∀ t, f (γ t) = t) ∧
  (∀ t, mfderiv (Model n) 𝓘(ℝ, ℝ) f (γ t) ≠ 0 → RegularGerm f g γ t)

abbrev Hom (f : M → ℝ) (g : Metric (n := n) (M := M)) (a b : Critical (n := n) f) :=
  {γ : C(Icc (f b) (f a), M) // IsFlowCurve f g a b γ}

structure FlowCategory (f : M → ℝ) (g : Metric (n := n) (M := M)) where
  id : ∀ a, Hom f g a a
  comp : ∀ {a b c}, Hom f g a b → Hom f g b c → Hom f g a c
  id_apply : ∀ a t, (id a).val t = (a : M)
  comp_upper : ∀ {a b c} (x : Hom f g a b) (y : Hom f g b c)
    (t : Icc (f c) (f a)) (ht : f b ≤ t), (comp x y).val t = x.val ⟨t, ht, t.2.2⟩
  comp_lower : ∀ {a b c} (x : Hom f g a b) (y : Hom f g b c)
    (t : Icc (f c) (f a)) (ht : (t : ℝ) ≤ f b), (comp x y).val t = y.val ⟨t, t.2.1, ht⟩
  id_comp : ∀ {a b} (x : Hom f g a b), comp (id a) x = x
  comp_id : ∀ {a b} (x : Hom f g a b), comp x (id b) = x
  assoc : ∀ {a b c d} (x : Hom f g a b) (y : Hom f g b c) (z : Hom f g c d),
    comp (comp x y) z = comp x (comp y z)
  continuous_comp : ∀ a b c, Continuous (fun p : Hom f g a b × Hom f g b c => comp p.1 p.2)

theorem main : ∀ [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    (f : M → ℝ) (g : Metric (n := n) (M := M)),
    ContMDiff (Model n) 𝓘(ℝ, ℝ) ∞ f →
    (∀ x : Critical (n := n) f, Nondegenerate (n := n) f x) →
    Nonempty (FlowCategory f g) := by sorry

end OMA.S_mo_513685
