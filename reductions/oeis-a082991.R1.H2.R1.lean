import OMAReductions.R_oeis_a082991_R1

/-!
# Reduction of OEIS A082991.R1.H2

Splits `R1.H2` (every positive even `m` is the least ultimate period of some `u_n` with `n ≥ 1`)
into:
1. `H1` (provable): if `x > 1` has `minimalPeriod (fun y => (ArithmeticFunction.sigma 1 y).totient) x = L > 0`,
   then `IsLeast {p : ℕ | IsUltimatePeriod x p} (2 * L)`.
2. `H2` (open arithmetic core): every `L > 0` is the minimal period of `φ ∘ σ` at some `x > 1`.
-/

namespace OMA.R_oeis_a082991_R1_H2_R1

open OMA.S_oeis_a082991

/-- Bridge from minimal period `L` of `φ ∘ σ` at `x > 1` to least ultimate period `2 * L` of `u x`. -/
def H1 : Prop :=
  ∀ L : ℕ, 0 < L → ∀ x : ℕ, 1 < x →
    Function.minimalPeriod (fun y => (ArithmeticFunction.sigma 1 y).totient) x = L →
    IsLeast {p : ℕ | IsUltimatePeriod x p} (2 * L)

/-- Every positive integer `L` is the minimal period of `φ ∘ σ` at some `x > 1`. -/
def H2 : Prop :=
  ∀ L : ℕ, 0 < L →
    ∃ x : ℕ, 1 < x ∧ Function.minimalPeriod (fun y => (ArithmeticFunction.sigma 1 y).totient) x = L

theorem main : H1 → H2 → OMA.R_oeis_a082991_R1.H2 := by
  intro h1 h2 m hm_pos hm_even
  rcases hm_even with ⟨L, rfl⟩
  have hL : 0 < L := by omega
  obtain ⟨x, hx, hper⟩ := h2 L hL
  refine ⟨x, by omega, ?_⟩
  have hleast := h1 L hL x hx hper
  rwa [two_mul] at hleast

end OMA.R_oeis_a082991_R1_H2_R1
