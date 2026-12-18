import OMAStatements.S_mo_130208

/-!
# Conjunction split of `mo-130208`

The target `main` is a conjunction of 2 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_mo_130208_R1

open OMA.S_mo_130208

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ (N n : ℕ), 0 < N → ∀ (ε : ℝ), 0 ≤ ε → ε < 1 →
      ∀ (f : (Fin N → ZMod 2) → (Fin n → ZMod 2)) (c : ℝ),
        PreservesChain N n ε f c → (1 - ε) * (N : ℝ) ≤ (1 + ε) * (n : ℝ))

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ C : ℝ, 0 < C → ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, (n : ℝ) ≤ C * Real.log ((N : ℝ) + 1) →
        ¬ ∃ (f : (Fin N → ZMod 2) → (Fin n → ZMod 2)) (c : ℝ),
          PreservesChain N n (1 / 2) f c)

theorem main : H1 → H2 → type_of% @OMA.S_mo_130208.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_130208_R1
