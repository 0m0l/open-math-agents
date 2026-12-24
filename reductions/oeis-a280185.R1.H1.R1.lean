import OMAReductions.R_oeis_a280185_R1
import Mathlib

/-!
Credit: @Zihanbubu
Source: OEIS A280185
Pair each digit with its nines complement. The combined frequency of
each pair can be arbitrary. Adapt the Fibonacci growth argument from
my earlier work on the minimum (#311739), here with a shorter block.
-/
namespace OMA.R_oeis_a280185_R1_H1_R1
open OMA.S_oeis_a280185 Filter

def H1 : Prop := ∀ᶠ n : ℕ in atTop,
    let l := Nat.digits 10 (Nat.fib n)
    ∀ d : ℕ, d < 5 → 100*l.count (9-d) ≤ 100*l.count d + l.length

def H2 : Prop := ∀ n : ℕ, (Nat.digits 10 (Nat.fib n)).length ≤ 3*n/14+1

lemma growth (n : ℕ) : Nat.fib n < 10^(3*n/14+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 14
    · have b : ∀ i : Fin 15, Nat.fib i.val < 10^(3*i.val/14+1) := by decide +kernel
      exact b ⟨n,by omega⟩
    obtain ⟨k,rfl⟩ : ∃ k, n = k+15 := ⟨n-15,by omega⟩
    have r := ih (k+1) (by omega)
    rw [show 3*(k+15)/14+1 = 3*(k+1)/14+1+3 by omega,pow_add]
    have s : Nat.fib 14 + Nat.fib 15 ≤ 10^3 := by decide +kernel
    calc
      _ = Nat.fib k * Nat.fib 14 + Nat.fib (k+1) * Nat.fib 15 := Nat.fib_add k 14
      _ ≤ Nat.fib (k+1) * Nat.fib 14 + Nat.fib (k+1) * Nat.fib 15 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ Nat.fib_le_fib_succ) _
      _ = Nat.fib (k+1) * (Nat.fib 14 + Nat.fib 15) := (Nat.mul_add _ _ _).symm
      _ ≤ Nat.fib (k+1) * 10^3 := Nat.mul_le_mul_left _ s
      _ < _ := Nat.mul_lt_mul_of_pos_right r (by positivity)

lemma window_length : H2 := by
  intro n
  by_cases z : Nat.fib n = 0
  · simp [z]
  have h := Nat.base_pow_length_digits_le 10 (Nat.fib n) (by decide) z
  have j := h.trans_lt (Nat.mul_lt_mul_of_pos_left (growth n) (by decide : 0 < 10))
  rw [← pow_succ'] at j
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp j)

lemma pairs (l : List ℕ) (valid : ∀ x ∈ l, x < 10) :
    2*(l.sum:ℤ) - 9*l.length =
        (9:ℤ) * ((l.count 9:ℤ) - l.count 0) +
        (7:ℤ) * ((l.count 8:ℤ) - l.count 1) +
        (5:ℤ) * ((l.count 7:ℤ) - l.count 2) +
        (3:ℤ) * ((l.count 6:ℤ) - l.count 3) +
        (1:ℤ) * ((l.count 5:ℤ) - l.count 4) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := valid x (by simp)
    have it := ih (fun d hd => valid d (by simp [hd]))
    interval_cases x <;> simp at it ⊢ <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a280185_R1.H1 := by
  intro h len
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [h,eventually_ge_atTop (112*B.toNat+600)] with n hn nb
  have id := pairs (Nat.digits 10 (Nat.fib n)) (fun x hx => Nat.digits_lt_base (by decide : 1 < 10) hx)
  have l := len n
  have h0 := hn 0 (by decide)
  have h1 := hn 1 (by decide)
  have h2 := hn 2 (by decide)
  have h3 := hn 3 (by decide)
  have h4 := hn 4 (by decide)
  unfold a
  norm_num only [Nat.reduceSub] at h0 h1 h2 h3 h4
  omega

end OMA.R_oeis_a280185_R1_H1_R1
