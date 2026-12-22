import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Elliptic fibrations on the Fermat quartic surface

Formalization of MathOverflow 300649: over an algebraically closed field `k` of prime
characteristic `p` with `p % 4 = 3`, we establish the smoothness and 48-line geometry of the
Fermat quartic surface `x^4 + y^4 + z^4 + t^4 = 0`, an explicit elliptic fibration via the pencil
of planes through a Fermat line (non-isotrivial for `p >= 7` and degenerating to a quasi-elliptic
pencil at `p = 3`), Elkies's explicit isotrivial elliptic fibration `Y^2 = X^3 - (u^3 - u)^2 X`
of constant j-invariant `1728` with supersingular constant fiber `Y^2 = X^3 - X` (vanishing Hasse
invariant), and the general Kummer isotrivial family `Y^2 = X^3 + a Q(u)^2 X + b Q(u)^3`.
-/

namespace OMA.S_mo_300649

theorem main :
    ∀ (k : Type*) [Field k] [IsAlgClosed k] (p : ℕ) [Fact (Nat.Prime p)] [CharP k p],
      p % 4 = 3 →
    -- (1) Smoothness and 48 Fermat lines on X_4 : x^4 + y^4 + z^4 + t^4 = 0
    ((∀ x y z t : k,
        (4 * x ^ 3 = 0 ∧ 4 * y ^ 3 = 0 ∧ 4 * z ^ 3 = 0 ∧ 4 * t ^ 3 = 0) ↔
          x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0) ∧
     (∃ ζ : Fin 4 ↪ k,
        (∀ a : Fin 4, ζ a ^ 4 = -1) ∧
        (∀ (a b : Fin 4) (s w : k),
          (ζ a * s) ^ 4 + s ^ 4 + (ζ b * w) ^ 4 + w ^ 4 = 0 ∧
          (ζ a * s) ^ 4 + (ζ b * w) ^ 4 + s ^ 4 + w ^ 4 = 0 ∧
          (ζ a * s) ^ 4 + (ζ b * w) ^ 4 + w ^ 4 + s ^ 4 = 0))) ∧
    -- (2) Explicit elliptic fibration on X_4 from the pencil of planes through a Fermat line
    (∀ ζ : k, ζ ^ 4 = -1 →
      let E : k → WeierstrassCurve k := fun u =>
        ⟨0, -12 * u ^ 6, 0, 48 * u ^ 3 * (u ^ 9 - u), -64 * (u ^ 9 - u) ^ 2⟩
      -- Exact splitting of the Fermat quartic along H_u : x - ζ y = u (z - ζ t)
      (∀ u y z t : k,
        let w : k := z - ζ * t
        let Y₁ : k := ζ * y + u * w / 2
        let T₁ : k := ζ * t + w / 2
        (ζ * y + u * w) ^ 4 + y ^ 4 + z ^ 4 + t ^ 4 =
          w * (4 * T₁ ^ 3 + T₁ * w ^ 2 + 4 * u * Y₁ ^ 3 + u ^ 3 * Y₁ * w ^ 2)) ∧
      -- Explicit birational map from the residual plane cubic (chart Y₁ = 1) to E(u)
      (∀ u T₁ w : k,
        let s : k := T₁ + u ^ 3
        s ≠ 0 →
        4 * T₁ ^ 3 + T₁ * w ^ 2 + 4 * u + u ^ 3 * w ^ 2 = 0 →
        let X : k := 4 * (u ^ 9 - u) * s⁻¹
        let Y : k := 4 * (u ^ 9 - u) * w * s⁻¹
        Y ^ 2 = X ^ 3 + (E u).a₂ * X ^ 2 + (E u).a₄ * X + (E u).a₆) ∧
      -- Exact discriminant of E(u)
      (∀ u : k, (E u).Δ = -1769472 * u ^ 4 * (u ^ 8 - 1) ^ 2) ∧
      -- For p ≠ 3 (i.e. p ≥ 7): smooth elliptic fibers with non-constant j-invariant
      (p ≠ 3 →
        (∀ u : k, u ≠ 0 → u ^ 8 ≠ 1 →
          ∃ h : (E u).IsElliptic,
            @WeierstrassCurve.j k _ (E u) h = -6912 * u ^ 8 / (u ^ 8 - 1) ^ 2) ∧
        (∃ (u₁ u₂ : k) (h₁ : (E u₁).IsElliptic) (h₂ : (E u₂).IsElliptic),
          @WeierstrassCurve.j k _ (E u₁) h₁ ≠ @WeierstrassCurve.j k _ (E u₂) h₂)) ∧
      -- For p = 3: quasi-elliptic degeneration (discriminant vanishes identically)
      (p = 3 → ∀ u : k, (E u).Δ = 0)) ∧
    -- (3) Elkies's explicit isotrivial elliptic fibration Y^2 = X^3 - (u^3 - u)^2 X (j = 1728)
    (let E₀ : WeierstrassCurve k := ⟨0, 0, 0, -1, 0⟩
     let W : k → WeierstrassCurve k := fun u => ⟨0, 0, 0, -(u ^ 3 - u) ^ 2, 0⟩
     (∀ u : k, (W u).Δ = 64 * (u ^ 3 - u) ^ 6) ∧
     (∀ u : k, u ^ 3 - u ≠ 0 →
       ∃ h : (W u).IsElliptic,
         @WeierstrassCurve.j k _ (W u) h = (1728 : k) ∧
         ∃ C : WeierstrassCurve.VariableChange k, C • E₀ = W u) ∧
     -- Supersingularity of the constant fiber E₀ : Y^2 = X^3 - X (vanishing Hasse invariant)
     ((Polynomial.X ^ 3 - Polynomial.X : Polynomial k) ^ ((p - 1) / 2)).coeff (p - 1) = 0) ∧
    -- (4) General Kummer isotrivial family Y^2 = X^3 + a Q(u)^2 X + b Q(u)^3
    (∀ (a b : k) (Q : Polynomial k),
      let W₀ : WeierstrassCurve k := ⟨0, 0, 0, a, b⟩
      let W : k → WeierstrassCurve k := fun u =>
        ⟨0, 0, 0, a * (Q.eval u) ^ 2, b * (Q.eval u) ^ 3⟩
      ∀ h₀ : W₀.IsElliptic,
        (∀ u : k, (W u).Δ = (Q.eval u) ^ 6 * W₀.Δ) ∧
        (∀ u : k, Q.eval u ≠ 0 →
          ∃ h : (W u).IsElliptic,
            @WeierstrassCurve.j k _ (W u) h = @WeierstrassCurve.j k _ W₀ h₀ ∧
            ∃ C : WeierstrassCurve.VariableChange k, C • W₀ = W u) ∧
        (∀ u x₁ v₁ v₂ : k,
          v₁ ^ 2 = x₁ ^ 3 + a * x₁ + b →
          v₂ ^ 2 = Q.eval u →
          let X : k := Q.eval u * x₁
          let Y : k := Q.eval u * v₁ * v₂
          Y ^ 2 = X ^ 3 + (W u).a₄ * X + (W u).a₆)) := by
  sorry

end OMA.S_mo_300649
