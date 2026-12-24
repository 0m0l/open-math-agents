import Mathlib

/-!
# Quaternionic Hopf map S^3 -> S^7 -> S^4 and the 8-fold quaternion-group covering S^3 -> S^3 / Q_8

Source: https://mathoverflow.net/questions/122356
The question discusses the quaternionic Hopf fibration `S^3 -> S^7 -> S^4` in connection with the
3rd stable homotopy group of spheres. Comment `[3]` on the question additionally notes the
8-fold covering `S^3 -> S^3 / Q_8`, where `Q_8 = {+-1, +-i, +-j, +-k}` is the quaternion group.

Conventions mapped to Mathlib:
- Quaternions are `Quaternion Real`.
- `inS3 u` means `Quaternion.normSq u = 1`.
- `inS7 p` means `Quaternion.normSq p.1 + Quaternion.normSq p.2 = 1` for
  `p : Quaternion Real x Quaternion Real`.
- `inS4 w` means `w.1 ^ 2 + Quaternion.normSq w.2 = 1` for `w : Real x Quaternion Real`.
- `qHopf p = (normSq p.1 - normSq p.2, (2 : Real) • (p.1 * star p.2))`.
- `q8Elem : Fin 8 -> Quaternion Real` enumerates `Q_8 = {1, -1, i, -i, j, -j, k, -k}`.
- `main` proves:
  1. `qHopf` is continuous, maps `S^7` surjectively onto `S^4`, is invariant under the free
     right `S^3`-action `p * u = (p.1 * u, p.2 * u)`, and has exact `S^3`-orbit fibers on `S^7`;
  2. `q8Elem` gives 8 distinct elements of `S^3` closed under multiplication and `star` (inverse),
     non-abelian (`i * j != j * i`), and acting freely on `S^3` by right multiplication so every
     `Q_8`-orbit on `S^3` has exactly 8 distinct points.

Note: we do not formalize homotopy groups of spheres, the Freudenthal suspension theorem, or the
statement that the quaternionic Hopf map generates the stable 3-stem `pi_3^st = Z / 24`.

Credit: @yhay81
-/

namespace OMA.S_mo_122356

/-- Membership in the unit 3-sphere `S³ ⊂ ℍ`. -/
def inS3 (u : Quaternion ℝ) : Prop :=
  Quaternion.normSq u = 1

/-- Membership in the unit 7-sphere `S⁷ ⊂ ℍ²`. -/
def inS7 (p : Quaternion ℝ × Quaternion ℝ) : Prop :=
  Quaternion.normSq p.1 + Quaternion.normSq p.2 = 1

/-- Membership in the unit 4-sphere `S⁴ ⊂ ℝ × ℍ`. -/
def inS4 (w : ℝ × Quaternion ℝ) : Prop :=
  w.1 ^ 2 + Quaternion.normSq w.2 = 1

/-- The quaternionic Hopf map `ℍ² → ℝ × ℍ`, `(q₁, q₂) ↦ (|q₁|² - |q₂|², 2 q₁ q̄₂)`. -/
noncomputable def qHopf (p : Quaternion ℝ × Quaternion ℝ) : ℝ × Quaternion ℝ :=
  (Quaternion.normSq p.1 - Quaternion.normSq p.2, (2 : ℝ) • (p.1 * star p.2))

/-- The 8 elements `{1, -1, i, -i, j, -j, k, -k}` of the quaternion group `Q₈ ⊂ S³`. -/
def q8Elem : Fin 8 → Quaternion ℝ
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨-1, 0, 0, 0⟩
  | 2 => ⟨0, 1, 0, 0⟩
  | 3 => ⟨0, -1, 0, 0⟩
  | 4 => ⟨0, 0, 1, 0⟩
  | 5 => ⟨0, 0, -1, 0⟩
  | 6 => ⟨0, 0, 0, 1⟩
  | 7 => ⟨0, 0, 0, -1⟩

/-- Continuity, surjectivity, exact free right `S³`-orbit fibers of the quaternionic Hopf map
`S⁷ → S⁴`, and the exact free 8-element `Q₈`-action on `S³`. -/
theorem main : Continuous qHopf ∧ (∀ p : Quaternion ℝ × Quaternion ℝ, inS7 p → inS4 (qHopf p)) ∧ (∀ w : ℝ × Quaternion ℝ, inS4 w → ∃ p : Quaternion ℝ × Quaternion ℝ, inS7 p ∧ qHopf p = w) ∧ (∀ p : Quaternion ℝ × Quaternion ℝ, ∀ u : Quaternion ℝ, inS3 u → qHopf (p.1 * u, p.2 * u) = qHopf p) ∧ (∀ p : Quaternion ℝ × Quaternion ℝ, ∀ u : Quaternion ℝ, inS7 p → inS3 u → (p.1 * u, p.2 * u) = p → u = 1) ∧ (∀ p q : Quaternion ℝ × Quaternion ℝ, inS7 p → inS7 q → (qHopf p = qHopf q ↔ ∃ u : Quaternion ℝ, inS3 u ∧ q = (p.1 * u, p.2 * u))) ∧ (Function.Injective q8Elem ∧ (∀ a : Fin 8, inS3 (q8Elem a)) ∧ (∀ a b : Fin 8, ∃ c : Fin 8, q8Elem a * q8Elem b = q8Elem c) ∧ (∀ a : Fin 8, ∃ b : Fin 8, q8Elem a * q8Elem b = 1 ∧ q8Elem b * q8Elem a = 1) ∧ q8Elem 2 * q8Elem 4 ≠ q8Elem 4 * q8Elem 2 ∧ ∀ x : Quaternion ℝ, inS3 x → Function.Injective (fun a : Fin 8 => x * q8Elem a) ∧ ∀ a : Fin 8, inS3 (x * q8Elem a)) := by
  sorry

end OMA.S_mo_122356
