import Mathlib

/-!
# Unirationality over $\mathbb{Q}$

Source: https://mathoverflow.net/questions/211566
Credit: @qadmium
Question: does a single dimension threshold work over ℚ? Here n is the hypersurface dimension. Smoothness is geometric. A rational map from projective n-space may have base points. Dominance means that every homogeneous relation on its coordinates is a multiple of the quartic. See Massarenti, arXiv:2212.14626, p. 1 for the unirationality convention.
-/

namespace OMA.S_mo_211566

open MvPolynomial

abbrev Form (n : ℕ) := MvPolynomial (Fin (n + 1)) ℚ

def SmoothQuartic {n : ℕ} (F : Form n) : Prop :=
  F ≠ 0 ∧ F.IsHomogeneous 4 ∧
    ∀ x : Fin (n + 1) → AlgebraicClosure ℚ, x ≠ 0 → aeval x F = 0 →
      ∃ i, aeval x (pderiv i F) ≠ 0

def HasRationalPoint {n : ℕ} (F : Form n) : Prop :=
  ∃ x : Fin (n + 1) → ℚ, x ≠ 0 ∧ eval x F = 0

def UnirationalOverQ {n : ℕ} (F : Form (n + 1)) : Prop :=
  ∃ (m : ℕ) (f : Fin (n + 2) → Form n),
    0 < m ∧ f ≠ 0 ∧ (∀ i, (f i).IsHomogeneous m) ∧ bind₁ f F = 0 ∧
      ∀ (d : ℕ) (G : Form (n + 1)), G.IsHomogeneous d → bind₁ f G = 0 → F ∣ G

theorem main :
    ∃ N : ℕ, ∀ n ≥ N, ∀ F : Form (n + 1),
      SmoothQuartic F → HasRationalPoint F → UnirationalOverQ F := by
  sorry

end OMA.S_mo_211566
