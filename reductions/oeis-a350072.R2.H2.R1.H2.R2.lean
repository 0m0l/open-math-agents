import OMAReductions.R_oeis_a350072_R2_H2_R1

/-!
# Reduction oeis-a350072.R2.H2.R1.H2.R2

Splits `OMA.R_oeis_a350072_R2_H2_R1.H2` (`|S| >= 3` or `|S| = 2` with some `e p >= 2`)
by ordering any pair `S = {p1, p2}` with `p1 < p2` and isolating:
- `H1`: ordered pairs in Case A (`2 * e2 + 1 = nextPrime p1`)
- `H2`: ordered pairs outside Case A (`2 * e2 + 1 != nextPrime p1`, B13 residual)
- `H3`: multi-prime configurations (`3 <= S.card`)
-/

namespace OMA.R_oeis_a350072_R2_H2_R1_H2_R2

open Finset OMA.S_oeis_a350072

/-- Ordered pairs (`p1 < p2`, not both exponents 1) in Case A (`2 * e2 + 1 = nextPrime p1`). -/
def H1 : Prop :=
  ∀ p1 p2 e1 e2 : ℕ, p1.Prime → p2.Prime → p1 < p2 → 0 < e1 → 0 < e2 →
    ¬ (e1 = 1 ∧ e2 = 1) → 2 * e2 + 1 = OMA.S_oeis_a350072.nextPrime p1 →
    (∀ r : ℕ, 1 < r → r ∣ 2 * e1 + 1 →
      ∃ u ∈ ({p1, p2} : Finset ℕ), OMA.S_oeis_a350072.nextPrime u ∣ (∑ j ∈ Finset.range (2 * e1 + 1), p1 ^ j) ∧
        orderOf (p1 : ZMod (OMA.S_oeis_a350072.nextPrime u)) = r ∧ r ∣ OMA.S_oeis_a350072.nextPrime u - 1) →
    (∀ r : ℕ, 1 < r → r ∣ 2 * e2 + 1 →
      ∃ u ∈ ({p1, p2} : Finset ℕ), OMA.S_oeis_a350072.nextPrime u ∣ (∑ j ∈ Finset.range (2 * e2 + 1), p2 ^ j) ∧
        orderOf (p2 : ZMod (OMA.S_oeis_a350072.nextPrime u)) = r ∧ r ∣ OMA.S_oeis_a350072.nextPrime u - 1) →
    ∃ q : ℕ, q.Prime ∧
      (OMA.S_oeis_a350072.nextPrime p1 ^ (2 * e1)).factorization q +
        (OMA.S_oeis_a350072.nextPrime p2 ^ (2 * e2)).factorization q <
        (∑ j ∈ Finset.range (2 * e1 + 1), p1 ^ j).factorization q +
          (∑ j ∈ Finset.range (2 * e2 + 1), p2 ^ j).factorization q

/-- Ordered pairs (`p1 < p2`, not both exponents 1) outside Case A (`2 * e2 + 1 != nextPrime p1`). -/
def H2 : Prop :=
  ∀ p1 p2 e1 e2 : ℕ, p1.Prime → p2.Prime → p1 < p2 → 0 < e1 → 0 < e2 →
    ¬ (e1 = 1 ∧ e2 = 1) → 2 * e2 + 1 ≠ OMA.S_oeis_a350072.nextPrime p1 →
    (∀ r : ℕ, 1 < r → r ∣ 2 * e1 + 1 →
      ∃ u ∈ ({p1, p2} : Finset ℕ), OMA.S_oeis_a350072.nextPrime u ∣ (∑ j ∈ Finset.range (2 * e1 + 1), p1 ^ j) ∧
        orderOf (p1 : ZMod (OMA.S_oeis_a350072.nextPrime u)) = r ∧ r ∣ OMA.S_oeis_a350072.nextPrime u - 1) →
    (∀ r : ℕ, 1 < r → r ∣ 2 * e2 + 1 →
      ∃ u ∈ ({p1, p2} : Finset ℕ), OMA.S_oeis_a350072.nextPrime u ∣ (∑ j ∈ Finset.range (2 * e2 + 1), p2 ^ j) ∧
        orderOf (p2 : ZMod (OMA.S_oeis_a350072.nextPrime u)) = r ∧ r ∣ OMA.S_oeis_a350072.nextPrime u - 1) →
    ∃ q : ℕ, q.Prime ∧
      (OMA.S_oeis_a350072.nextPrime p1 ^ (2 * e1)).factorization q +
        (OMA.S_oeis_a350072.nextPrime p2 ^ (2 * e2)).factorization q <
        (∑ j ∈ Finset.range (2 * e1 + 1), p1 ^ j).factorization q +
          (∑ j ∈ Finset.range (2 * e2 + 1), p2 ^ j).factorization q

/-- Multi-prime configurations with `3 <= S.card`. -/
def H3 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ), 3 ≤ S.card →
    (∀ p ∈ S, p.Prime ∧ 0 < e p) →
    (∀ p ∈ S, ∀ r : ℕ, 1 < r → r ∣ 2 * e p + 1 →
      ∃ u ∈ S, OMA.S_oeis_a350072.nextPrime u ∣ (∑ j ∈ Finset.range (2 * e p + 1), p ^ j) ∧
        orderOf (p : ZMod (OMA.S_oeis_a350072.nextPrime u)) = r ∧ r ∣ OMA.S_oeis_a350072.nextPrime u - 1) →
    ∃ q : ℕ, q.Prime ∧
      (∑ u ∈ S, (OMA.S_oeis_a350072.nextPrime u ^ (2 * e u)).factorization q) <
        ∑ p ∈ S, (∑ j ∈ Finset.range (2 * e p + 1), p ^ j).factorization q

theorem main : H1 → H2 → H3 → OMA.R_oeis_a350072_R2_H2_R1.H2 := by
  intro h1 h2 h3 S e hcard2 hnot_e1 hS G hOrders
  rcases Nat.eq_or_lt_of_le hcard2 with hcard_eq2 | hcard_ge3
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard_eq2.symm
    have hpa := hS a (by simp)
    have hpb := hS b (by simp)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hne1 : ¬ (e a = 1 ∧ e b = 1) := by
        intro ⟨ha1, hb1⟩
        apply hnot_e1
        refine ⟨Finset.card_pair hab, fun p hp => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      have ho_a : ∀ r : ℕ, 1 < r → r ∣ 2 * e a + 1 →
          ∃ u ∈ ({a, b} : Finset ℕ), nextPrime u ∣ (∑ j ∈ range (2 * e a + 1), a ^ j) ∧
            orderOf (a : ZMod (nextPrime u)) = r ∧ r ∣ nextPrime u - 1 :=
        fun r hr hrd => hOrders a (by simp) r hr hrd
      have ho_b : ∀ r : ℕ, 1 < r → r ∣ 2 * e b + 1 →
          ∃ u ∈ ({a, b} : Finset ℕ), nextPrime u ∣ (∑ j ∈ range (2 * e b + 1), b ^ j) ∧
            orderOf (b : ZMod (nextPrime u)) = r ∧ r ∣ nextPrime u - 1 :=
        fun r hr hrd => hOrders b (by simp) r hr hrd
      obtain ⟨q, hq, hltq⟩ : ∃ q : ℕ, q.Prime ∧
          (nextPrime a ^ (2 * e a)).factorization q +
            (nextPrime b ^ (2 * e b)).factorization q <
            (∑ j ∈ range (2 * e a + 1), a ^ j).factorization q +
              (∑ j ∈ range (2 * e b + 1), b ^ j).factorization q := by
        by_cases hA : 2 * e b + 1 = nextPrime a
        · exact h1 a b (e a) (e b) hpa.1 hpb.1 hlt hpa.2 hpb.2 hne1 hA ho_a ho_b
        · exact h2 a b (e a) (e b) hpa.1 hpb.1 hlt hpa.2 hpb.2 hne1 hA ho_a ho_b
      refine ⟨q, hq, ?_⟩
      dsimp only [G]
      simpa [Finset.sum_pair hab] using hltq
    · have hba : b < a := hgt
      have hne1 : ¬ (e b = 1 ∧ e a = 1) := by
        intro ⟨hb1, ha1⟩
        apply hnot_e1
        refine ⟨Finset.card_pair hab, fun p hp => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      have ho_b : ∀ r : ℕ, 1 < r → r ∣ 2 * e b + 1 →
          ∃ u ∈ ({b, a} : Finset ℕ), nextPrime u ∣ (∑ j ∈ range (2 * e b + 1), b ^ j) ∧
            orderOf (b : ZMod (nextPrime u)) = r ∧ r ∣ nextPrime u - 1 := by
        intro r hr hrd
        obtain ⟨u, hu, hrest⟩ := hOrders b (by simp) r hr hrd
        exact ⟨u, by simpa [Finset.pair_comm] using hu, hrest⟩
      have ho_a : ∀ r : ℕ, 1 < r → r ∣ 2 * e a + 1 →
          ∃ u ∈ ({b, a} : Finset ℕ), nextPrime u ∣ (∑ j ∈ range (2 * e a + 1), a ^ j) ∧
            orderOf (a : ZMod (nextPrime u)) = r ∧ r ∣ nextPrime u - 1 := by
        intro r hr hrd
        obtain ⟨u, hu, hrest⟩ := hOrders a (by simp) r hr hrd
        exact ⟨u, by simpa [Finset.pair_comm] using hu, hrest⟩
      obtain ⟨q, hq, hltq⟩ : ∃ q : ℕ, q.Prime ∧
          (nextPrime b ^ (2 * e b)).factorization q +
            (nextPrime a ^ (2 * e a)).factorization q <
            (∑ j ∈ range (2 * e b + 1), b ^ j).factorization q +
              (∑ j ∈ range (2 * e a + 1), a ^ j).factorization q := by
        by_cases hA : 2 * e a + 1 = nextPrime b
        · exact h1 b a (e b) (e a) hpb.1 hpa.1 hba hpb.2 hpa.2 hne1 hA ho_b ho_a
        · exact h2 b a (e b) (e a) hpb.1 hpa.1 hba hpb.2 hpa.2 hne1 hA ho_b ho_a
      refine ⟨q, hq, ?_⟩
      dsimp only [G]
      simpa [Finset.sum_pair hab, add_comm] using hltq
  · exact h3 S e hcard_ge3 hS hOrders

end OMA.R_oeis_a350072_R2_H2_R1_H2_R2
