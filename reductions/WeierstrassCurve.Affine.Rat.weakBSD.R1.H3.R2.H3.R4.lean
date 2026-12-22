import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2

/-!
# Splitting the corrected-rank comparison by corrected rank

The step asks, for every elliptic curve over `Q`, for a meromorphic continuation whose
order at `1` is the corrected rank `finrank E.Point + log2 |V|`, where `V` is the
infinitely two-divisible part of the two-torsion of the Tate-Shafarevich group.

This file splits it into the three ranges of the corrected rank. The zero and one
cases are the classical low-rank statements of Gross-Zagier and Kolyvagin; the range
at least two is the part that is open in general. The assembly is only the case
distinction; the continuation and the order comparison stay in the hypotheses.

Credit: @hafidh561
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R4

/-- The corrected rank is zero: the L-series has a meromorphic continuation whose order
at `1` is zero. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) = 0 →
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
        meromorphicOrderAt L 1 = ((0 : ℕ) : WithTop ℤ)

/-- The corrected rank is one: the L-series has a meromorphic continuation whose order
at `1` is one. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) = 1 →
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
        meromorphicOrderAt L 1 = ((1 : ℕ) : WithTop ℤ)

/-- The corrected rank is at least two, the open range: the L-series has a meromorphic
continuation whose order at `1` is the corrected rank. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    2 ≤ Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) →
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
        meromorphicOrderAt L 1 =
          ((Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) : ℕ) : WithTop ℤ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2.H3 := by
  intro h1 h2 h3 E hE
  dsimp only
  by_cases h0 : Module.finrank ℤ E.Point + Nat.log 2 (Nat.card {x : E.tateShafarevich //
      (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}) = 0
  · obtain ⟨L, hL, ho⟩ := h1 E h0
    exact ⟨L, hL, by rw [h0]; exact ho⟩
  · by_cases h1e : Module.finrank ℤ E.Point + Nat.log 2 (Nat.card {x : E.tateShafarevich //
        (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}) = 1
    · obtain ⟨L, hL, ho⟩ := h2 E h1e
      exact ⟨L, hL, by rw [h1e]; exact ho⟩
    · have hge : 2 ≤ Module.finrank ℤ E.Point + Nat.log 2 (Nat.card {x : E.tateShafarevich //
          (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}) := by omega
      exact h3 E hge

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R4
