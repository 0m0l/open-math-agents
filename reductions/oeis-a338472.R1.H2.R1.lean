import OMAReductions.R_oeis_a338472_R1

import Mathlib

-- Reduction oeis-a338472.R1.H2.R1 of step oeis-a338472.R1.H2
-- Credit: @tylerdegroff

namespace OMA.R_oeis_a338472_R1_H2_R1

/-! Pair each odd residue with its even negative. The remaining questions are
the ordinary Giuga congruence for multiples of three and for numbers coprime to three. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → 3 ∣ n →
    n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i^(n-1) → n.Prime

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → ¬ 3 ∣ n →
    n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i^(n-1) → n.Prime

section Proof


open Finset

lemma pairBlocks {A : Type*} [AddCommMonoid A] (f : ℕ → A) (m : ℕ) :
    ∑ i ∈ range (2*m), f (i+1) =
      (∑ j ∈ range m, f (2*j+1)) + ∑ j ∈ range m, f (2*j+2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    rw [show 2*m+1+1 = 2*m+2 by omega]
    ac_rfl

lemma reflectOdd (m : ℕ) (n : ℕ) (hn : n = 2*m+1) :
    ∑ j ∈ range m, ((2*j+1 : ℕ) : ZMod n)^(2*m) =
    ∑ j ∈ range m, ((2*j+2 : ℕ) : ZMod n)^(2*m) := by
  rw [← sum_range_reflect (fun j => ((2*j+2 : ℕ) : ZMod n)^(2*m)) m]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  have he : 2*j+1 + (2*(m-1-j)+2) = n := by omega
  have hz : ((2*j+1 : ℕ) : ZMod n) + ((2*(m-1-j)+2 : ℕ) : ZMod n) = 0 := by
    rw [← Nat.cast_add, he, ZMod.natCast_self]
  rw [eq_neg_of_add_eq_zero_left hz, pow_mul, neg_sq, ← pow_mul]

lemma wholeSum (n m : ℕ) (hn : n = 2*m+1) :
    (∑ i ∈ Ioo 0 n, (i : ZMod n)^(n-1)) =
    ∑ j ∈ Icc 1 ((n-1)/2), (2 : ZMod n) * (2*(j : ZMod n))^(n-1) := by
  have ha : Ioo 0 n = Ico 1 n := by ext i; simp; omega
  have hb : Icc 1 ((n-1)/2) = Ico 1 (m+1) := by ext i; simp; omega
  rw [ha, hb, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range,
    show n-1 = 2*m by omega, show m+1-1 = m by omega]
  simp only [Nat.add_comm 1]
  rw [pairBlocks (fun i : ℕ => (i : ZMod n)^(2*m)) m, reflectOdd m n hn, ← two_mul, mul_sum]
  apply sum_congr rfl
  intro j hj
  push_cast
  ring_nf

theorem main : H1 → H2 → OMA.R_oeis_a338472_R1.H2 := by
  intro h1 h2 n hn ho hd
  suffices full : n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i^(n-1) by
    by_cases h : 3 ∣ n
    · exact h1 n hn ho h full
    · exact h2 n hn ho h full
  obtain ⟨m, hm⟩ := ho
  rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
  push_cast at hd ⊢
  rw [wholeSum n m (by omega)]
  exact hd

end Proof

end OMA.R_oeis_a338472_R1_H2_R1
