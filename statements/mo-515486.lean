import Mathlib

/-!
# A uniform derivative modulus for a reflected hyperbolic Picard scheme

Source: https://mathoverflow.net/questions/515486 (CC BY-SA 4.0)
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The question asks for the proposed oscillation recurrence across the switching
curves of a short-time one-dimensional Picard scheme. We use pointwise
coefficients depending on time, position, and the frozen state, with a
C¹ frame for the three stationary and two acoustic modes. The boundary
conditions are fixed affine rows. Derivatives on the closed cylinder
are taken within it. The recurrence concerns spatial derivatives on
the entire cylinder, including pairs on opposite sides of a switching curve.
-/

namespace OMA.S_mo_515486

open Set

abbrev State := Fin 5 → ℝ
abbrev Point := ℝ × ℝ
abbrev Operator := State →L[ℝ] State
abbrev Row := State →L[ℝ] ℝ

/-- The spatial derivative on the closed spacetime cylinder. -/
noncomputable def spatial (Q : Set Point) (Z : Point → State) (p : Point) : State :=
  fderivWithin ℝ Z Q p (0, 1)

/-- The time derivative on the closed spacetime cylinder. -/
noncomputable def temporal (Q : Set Point) (Z : Point → State) (p : Point) : State :=
  fderivWithin ℝ Z Q p (1, 0)

/-- The standard coordinate vector for a characteristic mode. -/
noncomputable def mode (i : Fin 5) : State := Pi.single i 1

/-- The uniform distance between two frozen states on the cylinder. -/
noncomputable def supDistance (Q : Set Point) (f g : Point → State) : ℝ :=
  ⨆ p : Q, ‖f p - g p‖

/-- The largest oscillation of g at pairs of points at distance at most h. -/
noncomputable def oscillation (Q : Set Point) (g : Point → State) (h : ℝ) : ℝ :=
  sSup ({0} ∪ {v | ∃ p ∈ Q, ∃ q ∈ Q, dist p q ≤ h ∧ v = ‖g p - g q‖})

/-- The coefficient of the outgoing derivative after solving the boundary row
for its incoming derivative. Both coefficients are evaluated in the given frame. -/
noncomputable def reflection (L : Row) (A R : Operator) (incoming outgoing : Fin 5) : ℝ :=
  -L (A (R (mode outgoing))) / L (A (R (mode incoming)))

/-- The oscillation recurrence for a short-time scheme with one possible reflection. -/
theorem main :
    ∀ (T a b ω₀ ω₁ r₀ : ℝ),
      0 < T → a < b → 0 < ω₀ → ω₀ ≤ ω₁ → T * (2 * ω₁) < b - a →
      0 ≤ r₀ → r₀ < 1 →
      let I := Icc a b
      let Q := Icc 0 T ×ˢ I
      let D := Q ×ˢ (univ : Set State)
      ∀ (B R : Point × State → Operator) (F : Point × State → State)
        (ω : Point × State → ℝ) (Lₐ Lᵦ : Row) (hₐ hᵦ : ℝ)
        (z₀ : ℝ → State) (Z : ℕ → Point → State),
        ContDiffOn ℝ 1 B D → ContDiffOn ℝ 1 R D →
        ContDiffOn ℝ 1 F D → ContDiffOn ℝ 1 ω D →
        ContDiffOn ℝ 1 z₀ I → (∀ n, ContDiffOn ℝ 1 (Z n) Q) →
        (∀ x ∈ I, ∀ n, Z n (0, x) = z₀ x) →
        (∀ t ∈ Icc 0 T, ∀ n, Lₐ (Z n (t, a)) = hₐ ∧ Lᵦ (Z n (t, b)) = hᵦ) →
        Lₐ (z₀ a) = hₐ → Lᵦ (z₀ b) = hᵦ →
        Lₐ (F ((0, a), z₀ a) - B ((0, a), z₀ a) (derivWithin z₀ I a)) = 0 →
        Lᵦ (F ((0, b), z₀ b) - B ((0, b), z₀ b) (derivWithin z₀ I b)) = 0 →
        (∀ n, ∀ p ∈ Q,
          let v := (p, Z n p)
          Function.Bijective (R v) ∧ ω₀ ≤ ω v ∧ ω v ≤ ω₁ ∧
          (∀ i : Fin 5, i.val < 3 → B v (R v (mode i)) = 0) ∧
          B v (R v (mode 3)) = ω v • R v (mode 3) ∧
          B v (R v (mode 4)) = (-ω v) • R v (mode 4) ∧
          temporal Q (Z (n + 1)) p + B v (spatial Q (Z (n + 1)) p) = F v) →
        (∀ n, ∀ t ∈ Icc 0 T,
          let vₐ := ((t, a), Z n (t, a))
          let vᵦ := ((t, b), Z n (t, b))
          Lₐ (B vₐ (R vₐ (mode 3))) ≠ 0 ∧
          Lᵦ (B vᵦ (R vᵦ (mode 4))) ≠ 0 ∧
          |reflection Lₐ (B vₐ) (R vₐ) 3 4| ≤ r₀ ∧
          |reflection Lᵦ (B vᵦ) (R vᵦ) 4 3| = 1) →
        (∃ M : ℝ, ∀ n, ∀ p ∈ Q,
          ‖Z n p‖ + ‖fderivWithin ℝ (Z n) Q p‖ ≤ M) →
        (∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧ ∀ n : ℕ,
          supDistance Q (Z (n + 2)) (Z (n + 1)) ≤
            κ * supDistance Q (Z (n + 1)) (Z n)) →
        ∃ (C θ : ℝ) (η : ℝ → ℝ),
          1 ≤ C ∧ 0 < θ ∧ θ < 1 ∧ Monotone η ∧ η 0 = 0 ∧ ContinuousAt η 0 ∧
          (∃ M : ℝ, ∀ h ≥ 0, η h ≤ M) ∧
          ∀ (n : ℕ) (h : ℝ), 0 ≤ h →
            oscillation Q (spatial Q (Z (n + 1))) h ≤
              η (C * h) + θ * oscillation Q (spatial Q (Z n)) (C * h) := by
  sorry

end OMA.S_mo_515486
