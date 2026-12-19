import Mathlib

/-!
# Algebraic solutions of polynomial ODEs

Source: https://mathoverflow.net/questions/448716 (NicAG, third question)
Credit: @samuelkahessay

Which polynomial vector fields admit an algebraic solution? The proposed general
form is a finite system of polynomial identities D_F Q = A Q, where the Q's
have a common real zero and are not all zero. Here D_F is the derivation
sending the coordinate Xᵢ to Fᵢ. We characterize the possible initial points
as well. Time translation lets us center the local solution interval at zero.
-/

open MvPolynomial

namespace OMA.S_mo_448716

noncomputable def fieldValue {n : ℕ} (F : Fin n → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin n) : ℝ := eval x (F i)

theorem main : ∀ (n : ℕ) (F : Fin n → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ),
    (∃ (γ : ℝ → Fin n → ℝ) (ε : ℝ) (G : MvPolynomial (Fin n) ℝ),
      0 < ε ∧ G ≠ 0 ∧ γ 0 = x ∧
      ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt γ (fieldValue F (γ t)) t ∧ eval (γ t) G = 0) ↔
    ∃ (m : ℕ) (Q : Fin m → MvPolynomial (Fin n) ℝ)
      (A : Fin m → Fin m → MvPolynomial (Fin n) ℝ),
      (∃ i, Q i ≠ 0) ∧ (∀ i, eval x (Q i) = 0) ∧
      ∀ i, mkDerivation ℝ F (Q i) = ∑ j, A i j * Q j := by
  sorry

end OMA.S_mo_448716
