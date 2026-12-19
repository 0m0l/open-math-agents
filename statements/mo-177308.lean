import Mathlib

/-!
# Connection between framed cobordisms and zero sets

Source: https://mathoverflow.net/questions/177308

Let W be a framed cobordism in M × [0,1], where M is compact, w = dim W,
m = dim M and 2w < m − 1. If the bottom slice is the regular zero set of a
smooth map M → ℝ^(m−w), must the top slice be the regular zero set of such
a map? When M has boundary, take W disjoint from its side boundary.

We keep the printed exponent m−w. Since the time interval adds one ambient
dimension, the normal framing of W has rank m+1−w. A framing is encoded by
smooth defining equations on an open neighborhood in M × ℝ. Their
differential identifies the normal quotient with ℝ^(m+1−w). Conversely,
a framed tubular neighborhood gives such equations by projection onto the
normal coordinates. Surjectivity on the end slices expresses neatness.
The bottom slice hypothesis specifies the zero set and does not prescribe
the framing induced by its defining map.
-/

open Set
open scoped Manifold ContDiff

namespace OMA.S_mo_177308

abbrev Model (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Target (n : ℕ) := Fin n → ℝ

variable {m : ℕ} {H M : Type} [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (Model m) H)

def slice (W : Set (M × ℝ)) (t : ℝ) : Set M := {x | (x, t) ∈ W}

def FramedCobordism (w : ℕ) (W : Set (M × ℝ)) : Prop :=
  IsCompact W ∧
  W ⊆ I.interior M ×ˢ Icc 0 1 ∧
  ∃ (U : Set (M × ℝ)) (F : M × ℝ → Target (m + 1 - w)),
    IsOpen U ∧ ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ, Target (m + 1 - w)) ∞ F U ∧
    W = {p ∈ U | p.2 ∈ Icc (0 : ℝ) 1 ∧ F p = 0} ∧
    (∀ p ∈ W, Function.Surjective
      (mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ, Target (m + 1 - w)) F p)) ∧
    (∀ (t : ℝ) (x : M), x ∈ slice W t → (t = 0 ∨ t = 1) →
      Function.Surjective (mfderiv I 𝓘(ℝ, Target (m + 1 - w)) (fun y => F (y, t)) x))

def IsRegularZeroSet (n : ℕ) (A : Set M) : Prop :=
  ∃ f : M → Target n, ContMDiff I 𝓘(ℝ, Target n) ∞ f ∧
    A = f ⁻¹' {0} ∧
    ∀ x ∈ A, Function.Surjective (mfderiv I 𝓘(ℝ, Target n) f x)

theorem main :
    ∀ (m w : ℕ) (H M : Type) [TopologicalSpace H] [TopologicalSpace M]
      [ChartedSpace H M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
      (I : ModelWithCorners ℝ (Model m) H) [IsManifold I ∞ M],
      2 * w < m - 1 → ∀ W : Set (M × ℝ), FramedCobordism I w W →
      IsRegularZeroSet I (m - w) (slice W 0) → IsRegularZeroSet I (m - w) (slice W 1) := by
  sorry

end OMA.S_mo_177308
