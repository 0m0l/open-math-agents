import Mathlib.LinearAlgebra.Complex.Module

/-!
An explanation via the archimedean part of the Artin–Verdier site.
See Ahlqvist and Carlson, The étale cohomology ring of the ring of
integers of a number field, Definition 2.1. Archimedean points are
conjugation orbits on complex points. The unramified condition at
infinity excludes a nonreal pair above a real point.

Here is a geometric reason for this rule. On taking conjugation orbits
we want the ordinary base change of points to agree with the points
of the base change. We show that the orbit comparison for every
pullback is bijective exactly under this fixed-point condition.
Already the self-pullback detects failure. For C over R there are two
distinct points in the self-pullback after taking orbits, with the
same image. The embeddings used here are actual real algebra maps.
This explains the convention in this compactification; no assertion
is made that every normalization of infinite primes must use it.
-/

namespace OMA.S_mo_515535

def same {X : Type} (c : X → X) (x y : X) : Prop := y = x ∨ y = c x

/-- Injectivity on orbits: separate orbit equalities must be realizable
by one simultaneous action on a pair in the fiber product. -/
def separates {X Y Z : Type} (b : Y → Y) (d : Z → Z) (f : Y → X) (g : Z → X) : Prop :=
  ∀ y z y' z', f y = g z → f y' = g z' → same b y y' → same d z z' →
    (y' = y ∧ z' = z) ∨ (y' = b y ∧ z' = d z)

/-- Surjectivity on orbits: if the images agree up to conjugation,
the two orbits admit compatible representatives. -/
def covers {X Y Z : Type} (a : X → X) (b : Y → Y) (d : Z → Z)
    (f : Y → X) (g : Z → X) : Prop :=
  ∀ y z, same a (f y) (g z) → ∃ u v, same b y u ∧ same d z v ∧ f u = g v

noncomputable def bar {K : Type} [CommRing K] [Algebra ℝ K]
    (u : K →ₐ[ℝ] ℂ) : K →ₐ[ℝ] ℂ := Complex.conjAe.toAlgHom.comp u

noncomputable def restrictReal (u : ℂ →ₐ[ℝ] ℂ) : ℝ →ₐ[ℝ] ℂ :=
  u.comp (Algebra.ofId ℝ ℂ)

theorem main :
    (∀ {X Y : Type} (a : X → X) (b : Y → Y) (f : Y → X),
      Function.Involutive a → Function.Involutive b → (∀ y, f (b y) = a (f y)) →
      ((∀ y, a (f y) = f y → b y = y) ↔
        ∀ {Z : Type} (d : Z → Z) (g : Z → X), Function.Involutive d →
          (∀ z, g (d z) = a (g z)) → covers a b d f g ∧ separates b d f g)) ∧
    Function.Involutive (@bar ℂ _ _) ∧
    (∀ u, restrictReal (bar u) = bar (restrictReal u)) ∧
    ¬ separates bar bar restrictReal restrictReal := by
  sorry

end OMA.S_mo_515535
