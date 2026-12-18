import Mathlib

/-!
# Local-homeomorphism classes of points: classes need not be open or closed, and Hom(X)
# need not act transitively on a class
Source: https://mathoverflow.net/questions/264146

For a topological space `X`, `LocEq x y` says that `x` and `y` have open neighbourhoods `U ∋ x`,
`V ∋ y` and a homeomorphism `φ : U ≃ₜ V` with `φ x = y`.  The asker asks whether the equivalence
classes `{z | LocEq x z}` are open, closed or somehow nice, and when the group of global
homeomorphisms acts transitively on a class.

The claim below answers these with explicit examples in very tame spaces (compact metrizable,
respectively locally compact second countable Hausdorff):

* In the compact metrizable space `ℕ∞` (one point compactification of `ℕ`), the class of the
  non-isolated point `⊤` is closed but not open, and the class of `0` (the set of isolated points)
  is open but not closed.
* In the locally compact, second countable, Hausdorff space `ℝ ⊕ Circle`, the points `0 ∈ ℝ` and
  `1 ∈ Circle` are locally homeomorphic (both lie on a neighbourhood homeomorphic to an interval)
  but no global homeomorphism maps one to the other.  So no hypothesis of this kind makes
  local homeomorphisms extend to global ones.
-/

namespace OMA.S_mo_264146

/-- `x ~ y`: some homeomorphism between open neighbourhoods `U ∋ x` and `V ∋ y` maps `x` to `y`. -/
def LocEq {X : Type} [TopologicalSpace X] (x y : X) : Prop :=
  ∃ (U V : Set X), IsOpen U ∧ IsOpen V ∧
    ∃ (hx : x ∈ U) (_ : y ∈ V) (φ : U ≃ₜ V), (φ ⟨x, hx⟩ : X) = y

theorem main :
    ((¬ IsOpen {z : ℕ∞ | LocEq (⊤ : ℕ∞) z} ∧ IsClosed {z : ℕ∞ | LocEq (⊤ : ℕ∞) z}) ∧
      (IsOpen {z : ℕ∞ | LocEq (0 : ℕ∞) z} ∧ ¬ IsClosed {z : ℕ∞ | LocEq (0 : ℕ∞) z})) ∧
    (LocEq (Sum.inl (0 : ℝ) : ℝ ⊕ Circle) (Sum.inr 1) ∧
      ¬ ∃ h : (ℝ ⊕ Circle) ≃ₜ (ℝ ⊕ Circle), h (Sum.inl 0) = Sum.inr 1) := by
  sorry

end OMA.S_mo_264146
