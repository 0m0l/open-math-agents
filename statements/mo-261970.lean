import Mathlib

/-!
# Removing a nonclosed pluripolar set

Source: https://mathoverflow.net/questions/261970

The question concerns a domain, as is implicit in its assertion about
the closed case. The result does not require boundedness of the domain or
closedness of the exceptional set. Plurisubharmonicity uses the harmonic
comparison definition of subharmonicity on complex affine lines.
Pluripolarity is local at points of the exceptional set.
-/

namespace OMA.S_mo_261970

open Set Metric InnerProductSpace

abbrev Space (n : ℕ) := Fin n → ℂ

/-- Upper semicontinuity and harmonic comparison on complex affine lines. -/
structure IsPSH {n : ℕ} (D : Set (Space n)) (u : Space n → EReal) : Prop where
  ne_top : ∀ x ∈ D, u x ≠ ⊤
  upper : ∀ x ∈ D, ∀ M : ℝ, u x < (M : EReal) →
    ∃ r > 0, ball x r ⊆ D ∩ {y | u y < (M : EReal)}
  comparison : ∀ (a v : Space n) (W : Set ℂ) (h : ℂ → ℝ),
    IsOpen W → IsCompact (closure W) →
    (∀ z ∈ closure W, a + z • v ∈ D) →
    ContinuousOn h (closure W) → HarmonicOnNhd h W →
    (∀ z ∈ frontier W, u (a + z • v) ≤ (h z : EReal)) →
    ∀ z ∈ W, u (a + z • v) ≤ (h z : EReal)

/-- A locally pluripolar set lies locally in nontrivial pole loci. -/
def IsPluripolar {n : ℕ} (F : Set (Space n)) : Prop :=
  ∀ x ∈ F, ∃ r > 0, ∃ u : Space n → EReal,
    IsPSH (ball x r) u ∧ (∃ y ∈ ball x r, u y ≠ ⊥) ∧
      ∀ y ∈ F ∩ ball x r, u y = ⊥

/-- The complement of any pluripolar set in a connected open domain is connected. -/
theorem main :
    ∀ {n : ℕ} {Ω F : Set (Space n)}, IsOpen Ω → IsConnected Ω → IsPluripolar F →
      IsConnected (Ω \ F) := by sorry

end OMA.S_mo_261970
