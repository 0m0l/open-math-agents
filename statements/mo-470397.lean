import Mathlib

/- Source: https://mathoverflow.net/questions/470397
   Use the convention ∇_u v = D_u v + Γ(u,v). The endpoint of the
   development of a scaled based loop is, to second order, the torsion
   tensor at the base applied to the oriented area of the loop.
   The coefficient below evaluates that tensor in tangent vectors,
   without choosing their components. -/

namespace OMA.S_mo_470397

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev End (n : ℕ) := E n →L[ℝ] E n
abbrev Connection (n : ℕ) := E n → E n →L[ℝ] End n

noncomputable def torsion {n : ℕ} (Γ : Connection n) (p u v : E n) : E n :=
  Γ p u v - Γ p v u

def inverseTransport {n : ℕ} (Γ : Connection n) (p : E n)
    (γ : ℝ → E n) (s : ℝ) (Q : ℝ → End n) : Prop :=
  Q 0 = ContinuousLinearMap.id ℝ (E n) ∧
    ∀ t : ℝ, HasDerivAt Q
      ((Q t).comp (Γ (p + s • γ t) (s • deriv γ t))) t

noncomputable def development {n : ℕ} (γ : ℝ → E n) (s : ℝ) (Q : ℝ → End n) : E n :=
  ∫ t in (0 : ℝ)..1, Q t (s • deriv γ t)

theorem main :
    ∀ (n : ℕ) (Γ : Connection n) (p : E n) (γ : ℝ → E n),
      ContDiff ℝ 1 Γ → ContDiff ℝ 2 γ → γ 0 = 0 → γ 1 = 0 →
      (∀ s : ℝ, ∃ Q : ℝ → End n, inverseTransport Γ p γ s Q) ∧
      (∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
        ∀ (s : ℝ) (Q : ℝ → End n), |s| < δ → inverseTransport Γ p γ s Q →
          ‖development γ s Q -
            (s^2/2) • (∫ t in (0 : ℝ)..1, torsion Γ p (γ t) (deriv γ t))‖
            ≤ C * |s|^3) := by
  sorry

end OMA.S_mo_470397
