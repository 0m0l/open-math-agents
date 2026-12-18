-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_Erdos1135_erdos_1135_R2

/-! Eliminate 51 consecutive cycle odd-step counts 136..187 excluding 147 for Erdos 1135. -/

namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R3

open Finset

def H1 : Prop :=
  ∀ (k n : ℕ) (S : Finset ℕ), 2048 < n → S ⊆ range k → 136 ≤ S.card → S.card ≤ 187 →
    S.card ≠ 147 → 3 ^ S.card < 2 ^ k → 2 ^ k * 2048 ^ S.card ≤ 6145 ^ S.card →
    2 ^ k * n ≠ 3 ^ S.card * n + ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card

def H2 : Prop :=
  ∀ (k n : ℕ) (S : Finset ℕ), 2048 < n → S ⊆ range k →
    ((94 ≤ S.card ∧ S.card ≤ 135) ∨ S.card = 147 ∨ 188 ≤ S.card) →
    3 ^ S.card < 2 ^ k → 2 ^ k * 2048 ^ S.card ≤ 6145 ^ S.card →
    2 ^ k * n ≠ 3 ^ S.card * n + ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2.H2 := by
  intro h1 h2 k n S hn hS h94 hlt hle
  by_cases hmid : 136 ≤ S.card ∧ S.card ≤ 187 ∧ S.card ≠ 147
  · exact h1 k n S hn hS hmid.1 hmid.2.1 hmid.2.2 hlt hle
  · exact h2 k n S hn hS (by omega) hlt hle

end OMA.R_Erdos1135_erdos_1135_R2_H2_R3
