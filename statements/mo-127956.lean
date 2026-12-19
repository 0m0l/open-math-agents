import Mathlib

/-!
# Non-closed projective orbit in a separable irreducible unitary representation of U(H)

Source: https://mathoverflow.net/questions/127956
Credit: @agi2029

Answers the primary question of MathOverflow 127956 in the negative: for the
separable infinite-dimensional complex Hilbert space H = l^2(N, C), there exists
a strongly continuous, topologically irreducible unitary representation pi of the
unitary group U(H) on a separable complex Hilbert space V (realized on H itself
via V = Sym^2(H) ~= H) and a nonzero vector v whose projective orbit U(H).[v] is
not closed in P(V): there is a nonzero vector w in the norm closure of U(H).v
that does not lie in C * (U(H).v).
-/

namespace OMA.S_mo_127956

noncomputable abbrev SepHilb := lp (fun _ : ℕ => ℂ) 2

theorem main :
    ∃ π : (SepHilb ≃ₗᵢ[ℂ] SepHilb) → (SepHilb ≃ₗᵢ[ℂ] SepHilb),
      π (LinearIsometryEquiv.refl ℂ SepHilb) = LinearIsometryEquiv.refl ℂ SepHilb ∧
      (∀ U₁ U₂ : SepHilb ≃ₗᵢ[ℂ] SepHilb, π (U₁.trans U₂) = (π U₁).trans (π U₂)) ∧
      (∀ (U₀ : SepHilb ≃ₗᵢ[ℂ] SepHilb) (v : SepHilb) (ε : ℝ), 0 < ε →
        ∃ (F : Finset SepHilb) (δ : ℝ), 0 < δ ∧
          ∀ U : SepHilb ≃ₗᵢ[ℂ] SepHilb,
            (∀ x ∈ F, ‖U x - U₀ x‖ < δ) → ‖π U v - π U₀ v‖ < ε) ∧
      (∀ W : Submodule ℂ SepHilb, IsClosed (W : Set SepHilb) →
        (∀ (U : SepHilb ≃ₗᵢ[ℂ] SepHilb) (x : SepHilb), x ∈ W → π U x ∈ W) →
        W = ⊥ ∨ W = ⊤) ∧
      (∃ (v w : SepHilb), v ≠ 0 ∧ w ≠ 0 ∧
        (∀ ε : ℝ, 0 < ε → ∃ U : SepHilb ≃ₗᵢ[ℂ] SepHilb, ‖π U v - w‖ < ε) ∧
        (∀ (c : ℂ) (U : SepHilb ≃ₗᵢ[ℂ] SepHilb), c • π U v ≠ w)) := by
  sorry

end OMA.S_mo_127956
