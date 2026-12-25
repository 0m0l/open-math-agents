import Mathlib

/-!
# Local Splitting of `2`-Dimensional Galois Representations and Ordinary Eigenforms

Source: https://mathoverflow.net/questions/88468 (question body asking
whether `ρ_{f,q}|_{G_q}` splits iff `ρ_{f,p}|_{G_p}` splits for an eigenform
`f` of weight `≥ 2` ordinary at `p, q`; comment `[0]` linking this to the
"splitting implies CM" conjecture).

This statement formalizes four exact linear-algebraic/`p`-adic pillars directly
from the question:

1. **Simultaneously diagonalizable `2`-dim representations have abelian image:**
   for any field `K`, any group `G`, and any `ρ : G →* GL (Fin 2) K`, if there
   exists `P : GL (Fin 2) K` such that `P⁻¹ * ρ g * P` is diagonal for every `g : G`,
   then `∀ g h : G, ρ g * ρ h = ρ h * ρ g`!
2. **Commutant rigidity for a split matrix with distinct eigenvalues:**
   if `A = Matrix.diagonal ![α, β]` with `α ≠ β`, then ANY matrix `B : Matrix (Fin 2) (Fin 2) K`
   commuting with `A` is automatically diagonal (`B 0 1 = 0 ∧ B 1 0 = 0`)!
3. **CM inert-prime Frobenius splitting (`a_p = 0, det = ±p^{k-1}`):**
   for any odd weight `k = 2 * m + 1`, the inert-prime CM characteristic
   polynomial `X ^ 2 - p ^ (2 * m)` factors completely over `ℤ` as
   `(X - p ^ m) * (X + p ^ m)` with distinct roots `±p ^ m` (when `p ≥ 1`)!
4. **Ordinary `p`-adic Newton-polygon slope separation (`v_p(a_p) = 0, v_p(det) = k - 1`):**
   for any prime `p`, any weight `k ≥ 2`, and any two roots `α, β : ℚ_[p]` of
   `X ^ 2 - a * X + d` with `‖a‖ = 1` and `‖d‖ = (p : ℝ) ^ (-(k - 1 : ℤ))`,
   the ultrametric triangle inequality forces **`{‖α‖, ‖β‖} = {1, (p : ℝ) ^ (-(k - 1 : ℤ))}`**
   (strictly separated slopes `0` and `k - 1` — the exact definition of ordinarity!)!

What is not formalized: the "splitting implies CM" conjecture or Hida families
of ordinary modular forms.

Credit: @yhay81
-/

namespace OMA.S_mo_88468

theorem main :
    (∀ (K G : Type) [Field K] [Group G] (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) K),
      (∃ P : Matrix.GeneralLinearGroup (Fin 2) K,
        ∀ g : G, ((P⁻¹ * ρ g * P : Matrix.GeneralLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 ∧
                 ((P⁻¹ * ρ g * P : Matrix.GeneralLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 0 = 0) →
      ∀ g h : G, ρ g * ρ h = ρ h * ρ g) ∧
    (∀ (K : Type) [Field K] (α β : K), α ≠ β →
      ∀ B : Matrix (Fin 2) (Fin 2) K,
        B * Matrix.diagonal ![α, β] = Matrix.diagonal ![α, β] * B →
        B 0 1 = 0 ∧ B 1 0 = 0) ∧
    (∀ (p m : ℕ), 1 ≤ p →
      (∀ X : ℤ, X ^ 2 - (p : ℤ) ^ (2 * m) = (X - (p : ℤ) ^ m) * (X + (p : ℤ) ^ m)) ∧
      (p : ℤ) ^ m ≠ -(p : ℤ) ^ m) ∧
    (∀ (p k : ℕ) [Fact p.Prime], 2 ≤ k →
      ∀ (a d α β : ℚ_[p]), α + β = a → α * β = d →
      ‖a‖ = 1 → ‖d‖ = (p : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) →
      (‖α‖ = 1 ∧ ‖β‖ = (p : ℝ) ^ (-((k - 1 : ℕ) : ℤ))) ∨
      (‖β‖ = 1 ∧ ‖α‖ = (p : ℝ) ^ (-((k - 1 : ℕ) : ℤ)))) := by
  sorry

end OMA.S_mo_88468
