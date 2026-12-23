import OMAReductions.R_Erdos32_erdos_32_R2_H2_R1

/-
# Vu's order-two conjecture implies the sparse dyadic shell target

This reduces the open leaf `Erdos32.erdos_32.R2.H2.R1.H2` to two independent
pieces of the conditional proof of Erdős Problem 32 from Vu's order-two
conjecture.

* `H1`: Vu's order-two conjecture: a set of positive integers `B` with
  `B(x) ≪_ε (log x)^(1/2+ε)` for every `ε > 0`, such that every sufficiently
  large `n` is `p + b₁ + b₂` with `p` prime and `b₁, b₂ ∈ B`.
* `H2`: the dyadic shell extraction for the sumset `B + B` from the single
  upper bound `B(x) ≪_ε (log x)^(1/2+ε)`. This is a purely quantitative
  statement, with no prime representations in it.
-/

open Filter Finset
open scoped Classical

namespace OMA.R_Erdos32_erdos_32_R2_H2_R1_H2_R1

/-- Vu's order-two conjecture, with its counting hypothesis. -/
def H1 : Prop :=
  ∃ B : Set ℕ,
    (∀ b ∈ B, 1 ≤ b) ∧
    (∀ᶠ n : ℕ in atTop,
      ∃ p : ℕ, p.Prime ∧ ∃ b₁ ∈ B, ∃ b₂ ∈ B, n = p + b₁ + b₂) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter (· ∈ B)).card : ℝ) ≤
        C * (Real.log N) ^ (1 / 2 + ε))

/-- Dyadic shell extraction for `B + B` from the Vu upper bound. -/
def H2 : Prop :=
  ∀ B : Set ℕ,
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter (· ∈ B)).card : ℝ) ≤
        C * (Real.log N) ^ (1 / 2 + ε)) →
    ∃ S : ℕ → Finset ℕ,
      (∀ k : ℕ, ∀ a ∈ S k, 2 ^ k ≤ a ∧ a < 2 ^ (k + 1)) ∧
      (∀ a : ℕ, (∃ b₁ ∈ B, ∃ b₂ ∈ B, a = b₁ + b₂) → ∃ j : ℕ, a ∈ S j) ∧
      (∀ M : ℕ, 1 ≤ M → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        M * (∑ j ∈ Finset.range (k + 1), (S j).card) ≤ k ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos32_erdos_32_R2_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨B₀, hpos, hrep, hbound⟩ := h1
  obtain ⟨S, hSshell, hScover, hScount⟩ := h2 B₀ hbound
  refine ⟨S, ?_, ?_, ?_⟩
  · intro k a ha
    exact hSshell k a ha
  · obtain ⟨Krep, hKrep⟩ := eventually_atTop.mp hrep
    refine ⟨Krep, fun k hk n hklo hkhi hnp => ?_⟩
    have hnK : Krep ≤ n := by
      have hkpow : k ≤ 2 ^ k := le_of_lt (show k < 2 ^ k from Nat.lt_two_pow_self)
      exact le_trans hk (le_trans hkpow hklo)
    obtain ⟨p, hp, b₁, hb₁, b₂, hb₂, hsum⟩ := hKrep n hnK
    have hp2 : 2 ≤ p := hp.two_le
    have hb₁pos : 1 ≤ b₁ := hpos b₁ hb₁
    have hb₂pos : 1 ≤ b₂ := hpos b₂ hb₂
    have hlt : b₁ + b₂ < 2 ^ (k + 1) := by omega
    have hA : ∃ b₁' ∈ B₀, ∃ b₂' ∈ B₀, b₁ + b₂ = b₁' + b₂' :=
      ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    obtain ⟨j, hj⟩ := hScover (b₁ + b₂) hA
    have hjle : j ≤ k := by
      have hshellj := hSshell j (b₁ + b₂) hj
      by_contra hgt
      have hjk : k + 1 ≤ j := by omega
      have hpow : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hjk
      omega
    have hsum' : n = p + (b₁ + b₂) := by omega
    exact ⟨p, hp, j, hjle, b₁ + b₂, hj, hsum'⟩
  · intro M hM
    exact hScount M hM

end OMA.R_Erdos32_erdos_32_R2_H2_R1_H2_R1
