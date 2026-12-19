import OMAReductions.R_oeis_a287299_R1_H2_R1

namespace OMA.R_oeis_a287299_R1_H2_R1_H2_R1

def H1 : Prop := by
  classical
  exact ∀ n : ℕ, 5000 < n → n % 4 = 1 → n ≤ 4096000768000048000003 →
    let B := (Finset.range n).filter fun p => p.Prime ∧ p % 4 = 3 ∧ p^3 + 2 < n
    let C := B.filter fun p =>
      ∀ q ∈ Finset.range n, q.Prime → (q ≤ 1009 ∨ q^6 ≤ n) → ¬ q^2 ∣ (n - p^3) / 2
    let K := if n ≤ 2000000 then 0 else 1 + B.card / Nat.log 2 n
    K < C.card

def H2 : Prop := by
  classical
  exact ∀ n : ℕ, n % 4 = 1 → 4096000768000048000003 < n → n ≤ 71680001^3 + 2 →
    let B := (Finset.range n).filter fun p => p.Prime ∧ p % 4 = 3 ∧ p^3 + 2 < n
    let C := B.filter fun p =>
      ∀ q ∈ Finset.range n, q.Prime → (q ≤ 1009 ∨ q^6 ≤ n) → ¬ q^2 ∣ (n - p^3) / 2
    1 + B.card / Nat.log 2 n < C.card

def H3 : Prop := by
  classical
  exact ∀ n : ℕ, n % 4 = 1 → 71680001^3 + 2 < n → n % 9 ≠ 1 →
    let B := (Finset.range n).filter fun p => p.Prime ∧ p % 4 = 3 ∧ p^3 + 2 < n
    let C := B.filter fun p => p % 12 = 7 ∧
      ∀ q ∈ Finset.range n, q.Prime → (q ≤ 1009 ∨ q^6 ≤ n) → ¬ q^2 ∣ (n - p^3) / 2
    1 + B.card / Nat.log 2 n < C.card

def H4 : Prop := by
  classical
  exact ∀ n : ℕ, n % 4 = 1 → 71680001^3 + 2 < n → n % 9 = 1 →
    let B := (Finset.range n).filter fun p => p.Prime ∧ p % 4 = 3 ∧ p^3 + 2 < n
    let C := B.filter fun p => p % 12 = 11 ∧
      ∀ q ∈ Finset.range n, q.Prime → (q ≤ 1009 ∨ q^6 ≤ n) → ¬ q^2 ∣ (n - p^3) / 2
    1 + B.card / Nat.log 2 n < C.card

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a287299_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3 h4 n hn hm
  by_cases hA : n ≤ 4096000768000048000003
  · exact h1 n hn hm hA
  let B := (Finset.range n).filter fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧ p^3 + 2 < n
  let good := fun p : ℕ =>
    ∀ q ∈ Finset.range n, q.Prime → (q ≤ 1009 ∨ q^6 ≤ n) → ¬ q^2 ∣ (n - p^3) / 2
  have K : ¬ n ≤ 2000000 := not_le_of_gt ((by decide : 2000000 ≤ 4096000768000048000003).trans_lt (lt_of_not_ge hA))
  change (if n ≤ 2000000 then 0 else 1 + B.card / Nat.log 2 n) < (B.filter good).card
  rw [if_neg K]
  by_cases hB : n ≤ 71680001^3 + 2
  · exact h2 n hm (lt_of_not_ge hA) hB
  have liftTag (a : ℕ) :
      1 + B.card / Nat.log 2 n < (B.filter fun p => p % 12 = a ∧ good p).card →
        1 + B.card / Nat.log 2 n < (B.filter good).card := by
    intro h
    apply h.trans_le
    exact Finset.card_le_card fun p hp =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2.2⟩
  by_cases hr : n % 9 = 1
  · exact liftTag 11 (h4 n hm (lt_of_not_ge hB) hr)
  · exact liftTag 7 (h3 n hm (lt_of_not_ge hB) hr)

end OMA.R_oeis_a287299_R1_H2_R1_H2_R1
