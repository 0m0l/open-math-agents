import OMAReductions.R_mse_1595838_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Combined size reduction for the non-divisor case of `mse-1595838`.
Two proved size bounds remove most pairs:
* `n ≤ 2 * φ(n)^2` and Fibonacci doubling remove every pair with `2n < m`;
* `a ≤ (ω(a)+1) φ(a)` and `2^k F_n ≤ F_(n+2k)` remove every pair in the strip
  whose gap is large compared with the prime-factor count of `F_m`.
What is left is the consecutive case and the small-gap strip case. -/

namespace OMA.R_mse_1595838_R1_H2_R3

private theorem totBound (n : ℕ) : n ≤ 2*n.totient^2 ∧ (¬2 ∣ n → n ≤ n.totient^2) := by
  induction n using Nat.recOnPrimePow with
  | zero => simp
  | one => simp
  | prime_pow_mul a p k hp hpa hk ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hpa).pow_left _), Nat.totient_prime_pow_succ hp, pow_succ p k]
    have hpos : 1 ≤ p^k := Nat.one_le_pow _ _ hp.pos
    by_cases he : p = 2
    · subst p
      have ha := ih.2 hpa
      constructor
      · simp only [Nat.reduceSub, mul_one, mul_pow]
        have hs : 2^k * 2 ≤ 2*(2^k)^2 := by nlinarith [Nat.mul_self_le_mul_self hpos, Nat.mul_le_mul_left (2^k) hpos]
        calc
          _ ≤ (2*(2^k)^2)*a.totient^2 := Nat.mul_le_mul hs ha
          _ = _ := by ring
      · intro h
        exact False.elim (h (dvd_mul_of_dvd_left (dvd_mul_left 2 (2^k)) a))
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hsub : p - 1 + 1 = p := by omega
      have hbase : p ≤ (p-1)^2 := by nlinarith [Nat.mul_self_le_mul_self (show 2 ≤ p-1 by omega), Nat.mul_le_mul_left (p-1) (show 2 ≤ p-1 by omega)]
      have hs : p^k*p ≤ (p^k*(p-1))^2 := by
        rw [mul_pow]; apply Nat.mul_le_mul _ hbase
        simpa [pow_two] using Nat.mul_le_mul_left (p^k) hpos
      constructor
      · calc
          _ ≤ (p^k*(p-1))^2 * (2*a.totient^2) := Nat.mul_le_mul hs ih.1
          _ = _ := by ring
      · intro h
        have ha := ih.2 (fun hd => h (dvd_mul_of_dvd_right hd _))
        simpa only [mul_pow] using Nat.mul_le_mul hs ha

private theorem far_pairs (n m : ℕ) (hn : 8 < n) (hm : 2*n < m) :
    (Nat.fib n).totient < (Nat.fib m).totient := by
  have hm' := Nat.fib_mono (show 2*n+1 ≤ m by omega)
  rw [Nat.fib_two_mul_add_one] at hm'
  have hn' : Nat.fib n < Nat.fib (n+1) := Nat.fib_lt_fib_succ (by omega)
  by_contra! h
  have hsq := Nat.pow_le_pow_left (h.trans (Nat.totient_le _)) 2
  have hsq' := Nat.pow_lt_pow_left hn' (by decide : (2 : ℕ) ≠ 0)
  have hB := (totBound (Nat.fib m)).1
  omega

private theorem product_bound (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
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

private theorem totient_card_bound (a : ℕ) : a ≤ (a.primeFactors.card + 1) * a.totient := by
  have hp (p : ℕ) (h : p ∈ a.primeFactors) : 2 ≤ p := (Nat.prime_of_mem_primeFactors h).two_le
  have hpos : 0 < ∏ p ∈ a.primeFactors, (p - 1) := Finset.prod_pos fun p h => by have := hp p h; omega
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [← Nat.totient_mul_prod_primeFactors]
  calc
    _ ≤ a.totient * ((a.primeFactors.card + 1) * ∏ p ∈ a.primeFactors, (p - 1)) :=
      Nat.mul_le_mul_left _ (product_bound _ hp)
    _ = _ := by ring

private theorem fib_growth (n k : ℕ) : 2 ^ k * Nat.fib n ≤ Nat.fib (n + 2*k) := by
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

private theorem separated_indices {n m : ℕ} (hn : 8 < n) (hnm : n < m)
    (hgap : (Nat.fib m).primeFactors.card + 1 ≤ 2 ^ ((m - n) / 2)) :
    (Nat.fib n).totient < (Nat.fib m).totient := by
  have hindex : n + 2*((m - n) / 2) ≤ m := by omega
  have hleft : ((Nat.fib m).primeFactors.card + 1) * Nat.fib n ≤ Nat.fib m :=
    (Nat.mul_le_mul_right _ hgap).trans ((fib_growth n _).trans (Nat.fib_mono hindex))
  have hright := totient_card_bound (Nat.fib m)
  have hle : Nat.fib n ≤ (Nat.fib m).totient :=
    Nat.le_of_mul_le_mul_left (hleft.trans hright) (by omega)
  have hlarge : 1 < Nat.fib n := (by decide : 1 < Nat.fib 3).trans_le (Nat.fib_mono (by omega))
  exact (Nat.totient_lt _ hlarge).trans_le hle

/-- Consecutive indices. -/
def H1 : Prop := ∀ n : ℕ, 8 < n →
  (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient

/-- Strip pairs `n + 1 < m ≤ 2n`, `n ∤ m`, whose gap is small against `ω(F_m)`. -/
def H2 : Prop := ∀ n m : ℕ, 8 < n → n + 1 < m → m ≤ 2 * n → ¬ n ∣ m →
  2 ^ ((m - n) / 2) < (Nat.fib m).primeFactors.card + 1 →
  (Nat.fib n).totient ≠ (Nat.fib m).totient

theorem main : H1 → H2 → OMA.R_mse_1595838_R1.H2 := by
  intro h1 h2 n m hn hnm hdiv
  by_cases hfar : 2 * n < m
  · exact (far_pairs n m hn hfar).ne
  by_cases he : m = n + 1
  · subst he; exact h1 n hn
  by_cases hgap : (Nat.fib m).primeFactors.card + 1 ≤ 2 ^ ((m - n) / 2)
  · exact (separated_indices hn hnm hgap).ne
  exact h2 n m hn (by omega) (by omega) hdiv (by omega)

end OMA.R_mse_1595838_R1_H2_R3
