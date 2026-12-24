import Mathlib

/-!
# Reachability for one-dimensional piecewise affine maps

Source: https://www.computer.org/csdl/proceedings-article/lics/2023/10175723/1OM4VDChSRq
Credit: @nlhoahiep

Question, as the problem states it: "A one-dimensional piecewise affine map (PAM) f : [0,1] → [0,1]
is given by finitely many intervals with rational endpoints covering [0,1] and, on each, an affine
map x ↦ a x + b with rational a, b. Given f and rational points s, t in [0,1], is it decidable
whether t = fⁿ(s) for some n ≥ 0? Open even for two intervals."

Conventions:
* A PAM is given by a finite list of pieces `(l, r, a, b)` of rationals: on `[l, r]` the map is
  `x ↦ a x + b`. `IsPAM` asks that the pieces cover `[0, 1]`, that the map takes `[0, 1]` into
  `[0, 1]`, and that the pieces agree where they overlap (so the map is well defined), which is how
  "a map `f : [0,1] → [0,1]` given by the pieces" is read.
* `Orbit p s t`: `t = fⁿ(s)` for some `n ≥ 0`, written as the reflexive-transitive closure of one
  step `x ↦ a x + b` along a piece containing `x`.
* "Is it decidable" is: some computable function of the pieces and the two rational points decides
  the question. Rationals, pairs and lists are `Primcodable` (`ℚ` is denumerable), so `Computable`
  applies to the triple `(pieces, s, t)`.

`main` states the positive answer. Its negation (no such algorithm) is the negative answer.
-/

namespace OMA.S_pam_1d_reachability

/-- A piece `(l, r, a, b)`: on `[l, r]` the map is `x ↦ a x + b`. -/
abbrev Piece := ℚ × ℚ × ℚ × ℚ

/-- `x` lies in the piece `p`. -/
def inPiece (p : Piece) (x : ℚ) : Prop := p.1 ≤ x ∧ x ≤ p.2.1

/-- The value of the piece `p` at `x`. -/
def pieceVal (p : Piece) (x : ℚ) : ℚ := p.2.2.1 * x + p.2.2.2

/-- The pieces define a piecewise affine map of `[0, 1]` into itself. -/
def IsPAM (ps : List Piece) : Prop :=
  (∀ x : ℚ, 0 ≤ x → x ≤ 1 → ∃ p ∈ ps, inPiece p x) ∧
  (∀ p ∈ ps, ∀ x : ℚ, 0 ≤ x → x ≤ 1 → inPiece p x → 0 ≤ pieceVal p x ∧ pieceVal p x ≤ 1) ∧
  ∀ p ∈ ps, ∀ q ∈ ps, ∀ x : ℚ, inPiece p x → inPiece q x → pieceVal p x = pieceVal q x

/-- One step of the map. -/
def Step (ps : List Piece) (x y : ℚ) : Prop := ∃ p ∈ ps, inPiece p x ∧ y = pieceVal p x

/-- `t = fⁿ(s)` for some `n ≥ 0`. -/
def Reaches (ps : List Piece) (s t : ℚ) : Prop := Relation.ReflTransGen (Step ps) s t

/-- Reachability for one-dimensional PAMs is decidable. -/
theorem main : ∃ d : List Piece × ℚ × ℚ → Bool, Computable d ∧
    ∀ (ps : List Piece) (s t : ℚ), IsPAM ps → 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      (d (ps, s, t) = true ↔ Reaches ps s t) := by
  sorry

end OMA.S_pam_1d_reachability
