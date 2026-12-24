import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Offsets `k` that are large compared with the prime-factor count of `F (n + k)` are closed by
the bound `a ≤ (ω(a) + 1) * φ(a)` and Fibonacci doubling `2 ^ j * F n ≤ F (n + 2 * j)`.
What is left: the offset `k = 1`, and the offsets `2 ≤ k < n` with `2 ^ (k / 2) < ω(F (n + k)) + 1`.
-/

namespace OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2

theorem product_bound (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, p) ≤ (s.card + 1) * ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have hnot : a ∉ s := fun ha => (lt_irrefl a) (hmax a ha)
    have hs' : ∀ p ∈ s, 2 ≤ p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have ha : 2 ≤ a := hs a (Finset.mem_insert_self _ _)
    have hsub : s ⊆ Finset.Ico 2 a := fun p hp => Finset.mem_Ico.mpr ⟨hs' p hp, hmax p hp⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    have hcoef : a * (s.card + 1) ≤ (s.card + 1 + 1) * (a - 1) := by
      calc
        a * (s.card + 1) = (a - 1) * (s.card + 1) + (s.card + 1) := by
          calc
            _ = ((a - 1) + 1) * (s.card + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ a)]
            _ = _ := by ring
        _ ≤ (a - 1) * (s.card + 1) + (a - 1) := Nat.add_le_add_left (by omega) _
        _ = (s.card + 1 + 1) * (a - 1) := by ring
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot, Finset.card_insert_of_notMem hnot]
    calc
      _ ≤ a * ((s.card + 1) * ∏ p ∈ s, (p - 1)) := Nat.mul_le_mul_left _ (ih hs')
      _ = (a * (s.card + 1)) * ∏ p ∈ s, (p - 1) := by ring
      _ ≤ ((s.card + 1 + 1) * (a - 1)) * ∏ p ∈ s, (p - 1) := Nat.mul_le_mul_right _ hcoef
      _ = _ := by ring

theorem totient_card_bound (a : ℕ) : a ≤ (a.primeFactors.card + 1) * a.totient := by
  have hp (p : ℕ) (h : p ∈ a.primeFactors) : 2 ≤ p := (Nat.prime_of_mem_primeFactors h).two_le
  have hpos : 0 < ∏ p ∈ a.primeFactors, (p - 1) :=
    Finset.prod_pos fun p h => by have := hp p h; omega
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [← Nat.totient_mul_prod_primeFactors]
  calc
    _ ≤ a.totient * ((a.primeFactors.card + 1) * ∏ p ∈ a.primeFactors, (p - 1)) :=
      Nat.mul_le_mul_left _ (product_bound _ hp)
    _ = _ := by ring

theorem fib_growth (n k : ℕ) : 2 ^ k * Nat.fib n ≤ Nat.fib (n + 2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : 2 * Nat.fib (n + 2*k) ≤ Nat.fib (n + 2*k + 2) := by
      rw [Nat.fib_add_two]
      have := Nat.fib_le_fib_succ (n := n + 2*k)
      omega
    calc
      2 ^ (k + 1) * Nat.fib n = 2 * (2^k * Nat.fib n) := by rw [pow_succ]; ring
      _ ≤ 2 * Nat.fib (n + 2*k) := Nat.mul_le_mul_left _ ih
      _ ≤ Nat.fib (n + 2*k + 2) := hstep
      _ = Nat.fib (n + 2*(k + 1)) := by congr 1

theorem separated_offset {n k : ℕ} (hn : 8 < n)
    (hgap : (Nat.fib (n + k)).primeFactors.card + 1 ≤ 2 ^ (k / 2)) :
    (Nat.fib n).totient < (Nat.fib (n + k)).totient := by
  have hindex : n + 2*(k / 2) ≤ n + k := by omega
  have hleft : ((Nat.fib (n + k)).primeFactors.card + 1) * Nat.fib n ≤ Nat.fib (n + k) :=
    (Nat.mul_le_mul_right _ hgap).trans ((fib_growth n _).trans (Nat.fib_mono hindex))
  have hright := totient_card_bound (Nat.fib (n + k))
  have hle : Nat.fib n ≤ (Nat.fib (n + k)).totient :=
    Nat.le_of_mul_le_mul_left (hleft.trans hright) (by omega)
  have hlarge : 1 < Nat.fib n := (by decide : 1 < Nat.fib 3).trans_le (Nat.fib_mono (by omega))
  exact (Nat.totient_lt _ hlarge).trans_le hle

/-- The offset `k = 1` (consecutive indices). -/
def H1 : Prop := ∀ n : ℕ, 8 < n →
  (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient

/-- The offsets `2 ≤ k < n` that the prime-factor bound does not separate. -/
def H2 : Prop := ∀ n k : ℕ, 8 < n → 2 ≤ k → k < n →
  2 ^ (k / 2) < (Nat.fib (n + k)).primeFactors.card + 1 →
  (Nat.fib n).totient ≠ (Nat.fib (n + k)).totient

theorem main : H1 → H2 → OMA.R_mse_1595838_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n k hn hk hkn
  by_cases he : k = 1
  · subst he
    exact h1 n hn
  by_cases hgap : (Nat.fib (n + k)).primeFactors.card + 1 ≤ 2 ^ (k / 2)
  · exact (separated_offset hn hgap).ne
  exact h2 n k hn (by omega) hkn (by omega)

end OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R2
