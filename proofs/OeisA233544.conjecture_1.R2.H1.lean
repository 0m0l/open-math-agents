import OMAReductions.R_OeisA233544_conjecture_1_R2
import Mathlib

-- Reused in part from the merged proof file proofs/OeisA233544.conjecture_2.R1.H1.lean of this
-- repository (Apache 2.0): the kernel primality checker noDiv, primeB and the witness-table
-- pattern, adapted to this step with a new witness table.

/-!
For each n in 2..256 a witness k (listed in `W`) with 2 k^2 ≤ n and sigma(k^2) + phi(n - k^2)
prime is checked by the kernel; the corresponding summand of `a n` is then 1.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OMA.A233544c1W

def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, f + 1 => decide (n < d * d) || (decide (n % d ≠ 0) && noDiv n (d + 1) f)

lemma noDiv_sound (n : ℕ) : ∀ f d, noDiv n d f = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n
  | 0, d, h => by simp [noDiv] at h
  | f + 1, d, h => by
    intro m hdm hmm hdiv
    simp only [noDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact noDiv_sound n f (d + 1) h2 m hlt hmm hdiv

def primeB (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n 2 n

lemma primeB_sound {n : ℕ} (h : primeB n = true) : n.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hnp
  have hn1 : n ≠ 1 := by omega
  have hmp := Nat.minFac_prime hn1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  exact noDiv_sound n n 2 h n.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd n)

def W : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 2, 1, 1, 1, 2, 2, 1, 1, 1, 1, 3, 1, 1, 4, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 4, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 3, 3, 2, 1, 4, 1, 1, 1, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2, 1, 2, 1, 1, 3, 1, 3, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 3, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 1, 2, 4, 1, 3, 1, 1, 1, 1, 2, 2, 3, 1, 1, 1, 1, 1, 5, 1, 2, 1, 3, 4, 1, 5, 6, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 3, 2, 3, 3, 1, 2, 2, 1, 1, 4, 1, 2, 1, 2, 1, 5, 3, 2, 5, 1, 1, 3, 1, 1, 4, 1, 2, 1, 3, 2, 1, 1, 1, 3, 1, 1, 1, 2, 1, 1, 1, 8, 2, 1, 3, 2, 2, 1, 2, 1, 1, 2, 1, 4, 3, 1, 6, 1, 1, 1, 2, 4, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 3, 2, 1, 1, 1, 2, 1, 4, 1, 6, 5, 3, 2, 4, 4, 1, 1, 1, 2, 1, 2]

def ok (n : ℕ) : Bool :=
  decide (1 ≤ W.getD (n - 2) 0) && decide (2 * W.getD (n - 2) 0 ^ 2 ≤ n) &&
    (let k := W.getD (n - 2) 0; primeB (σ 1 (k ^ 2) + (n - k ^ 2).totient))

theorem allOk : (List.range' 2 255).all ok = true := by decide +kernel

theorem h1 : ∀ n : ℕ, 1 < n → n ≤ 256 → 0 < OeisA233544.a n := by
  intro n hn1 hn2
  have hmem : n ∈ List.range' 2 255 := by
    rw [List.mem_range'_1]
    omega
  have hok := List.all_eq_true.mp allOk n hmem
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hk1, hk2⟩, hp⟩ := hok
  set k := W.getD (n - 2) 0 with hk
  unfold OeisA233544.a
  have hkn : k ≤ n := by nlinarith
  have hmemk : k ∈ (Finset.Icc 1 n).filter (fun k => 2 * k ^ 2 ≤ n) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hk1, hkn⟩, hk2⟩
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmemk)
  show 0 < (if Nat.Prime (σ 1 (k ^ 2) + (n - k ^ 2).totient) then 1 else 0)
  rw [if_pos (primeB_sound hp)]
  exact Nat.one_pos

end OMA.A233544c1W

theorem OMA.solution : OMA.R_OeisA233544_conjecture_1_R2.H1 := OMA.A233544c1W.h1
