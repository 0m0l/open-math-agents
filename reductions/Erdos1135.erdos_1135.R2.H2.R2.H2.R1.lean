-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R2

/-! Isolate the impossible odd counts through 305 and eliminate the cycle minimum. -/

namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R2_H2_R1

def H1 : Prop :=
  ∀ (k s : ℕ), 135 ≤ s → s ≤ 305 →
    s ∉ ([135, 147, 188, 200, 229, 241, 253, 270, 282, 294] : List ℕ) →
    3 ^ s < 2 ^ k → 2 ^ k * 2048 ^ s ≤ 6145 ^ s → False

def H2 : Prop :=
  ∀ (k : ℕ) (S : Finset ℕ), S ⊆ Finset.range k →
    (S.card ∈ ([94, 135, 147, 188, 200, 229, 241, 253, 270, 282, 294] : List ℕ) ∨
      306 ≤ S.card) →
    3 ^ S.card < 2 ^ k → 2 ^ k * 2048 ^ S.card ≤ 6145 ^ S.card →
    let C := ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card
    ¬ ((2 ^ k - 3 ^ S.card) ∣ C ∧ 2048 * (2 ^ k - 3 ^ S.card) < C)

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H2_R2.H2 := by
  intro h1 h2 k n S hn hS hcard hlt hle heq
  have hkeep : S.card ∈ ([94, 135, 147, 188, 200, 229, 241, 253, 270, 282, 294] : List ℕ) ∨
      306 ≤ S.card := by
    by_contra h
    obtain ⟨hlist, hsmall⟩ := not_or.mp h
    rw [List.mem_cons] at hlist
    exact h1 k S.card (by rcases hcard with h94 | hmin
                          · exact (hlist (Or.inl h94)).elim
                          · exact hmin) (by omega) (fun hm => hlist (Or.inr hm)) hlt hle
  apply h2 k S hS hkeep hlt hle
  have hprod : (2 ^ k - 3 ^ S.card) * n =
      ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card := by
    rw [Nat.sub_mul, heq, Nat.add_sub_cancel_left]
  constructor
  · exact ⟨n, hprod.symm⟩
  · rw [← hprod, Nat.mul_comm 2048]
    exact Nat.mul_lt_mul_of_pos_left hn (Nat.sub_pos_of_lt hlt)

end OMA.R_Erdos1135_erdos_1135_R2_H2_R2_H2_R1
