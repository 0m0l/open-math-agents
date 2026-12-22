import OMAStatements.S_oeis_a205510
import Mathlib

/-!
# Reduction oeis-a205510.R3 of A205510

Generalizes R1 and R2 from `k = 1` (twin primes `p, p + 2` with `p ≡ 1 (mod 4)`)
to arbitrary single-bit flips `2^k`: it suffices that for *some* `k ≥ 1`, there
are infinitely many consecutive primes `(p, p + 2^k)` with bit `k` of `p` equal
to `0` (`(p / 2^k) % 2 = 0`).
-/

namespace OMA.R_oeis_a205510_R3

open OMA.S_oeis_a205510

/-- Existence of a bit position `k ≥ 1` with infinitely many consecutive
prime pairs `(p, p + 2^k)` where bit `k` of `p` is `0`. -/
def H1 : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧
    {p : ℕ | p.Prime ∧ (p / 2 ^ k) % 2 = 0 ∧ (p + 2 ^ k).Prime ∧
      ∀ d : ℕ, 0 < d → d < 2 ^ k → ¬ (p + d).Prime}.Infinite

/-- Binary Hamming distance bridge: if bit `k` of `p` is `0`, then `p` and
`p + 2^k` have binary Hamming distance `1`. -/
def H2 : Prop :=
  ∀ p k : ℕ, (p / 2 ^ k) % 2 = 0 → binaryHammingDistance p (p + 2 ^ k) = 1

lemma count_add_eq_succ_of_no_primes {p m : ℕ} (hm : 1 ≤ m)
    (hp : p.Prime) (hno : ∀ d : ℕ, 0 < d → d < m → ¬ (p + d).Prime) :
    Nat.count Nat.Prime (p + m) = Nat.count Nat.Prime p + 1 := by
  have haux : ∀ d : ℕ, 1 ≤ d → d ≤ m →
      Nat.count Nat.Prime (p + d) = Nat.count Nat.Prime p + 1 := by
    intro d hd hdm
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases hd0 : d = 0
      · subst hd0
        rw [Nat.zero_add, Nat.count_succ, if_pos hp]
      · have h1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
        have hlt : d < m := by omega
        have hnp : ¬ (p + d).Prime := hno d h1 hlt
        rw [show p + (d + 1) = (p + d) + 1 by omega, Nat.count_succ, if_neg hnp]
        exact ih h1 (by omega)
  exact haux m hm le_rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a205510.main := by
  intro h1 h2
  obtain ⟨k, hk, hinf⟩ := h1
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p, ⟨hp, hbit, hpk, hno⟩, hpB⟩ := hinf.exists_gt (Nat.nth Nat.Prime B)
  set n : ℕ := Nat.count Nat.Prime p with hn
  refine ⟨n, ?_, ?_⟩
  · have hnth1 : Nat.nth Nat.Prime n = p := by
      rw [hn]
      exact Nat.nth_count hp
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hcnt : Nat.count Nat.Prime (p + 2 ^ k) = n + 1 := by
      rw [hn]
      exact count_add_eq_succ_of_no_primes hpow hp hno
    have hnth2 : Nat.nth Nat.Prime (n + 1) = p + 2 ^ k := by
      rw [← hcnt]
      exact Nat.nth_count hpk
    simp only [Set.mem_ofPred_eq]
    rw [hnth1, hnth2]
    exact h2 p k hbit
  · have hstep : Nat.count Nat.Prime (Nat.nth Nat.Prime B + 1) = B + 1 :=
      Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime B
    have hle : Nat.nth Nat.Prime B + 1 ≤ p := by omega
    have hmono : Nat.count Nat.Prime (Nat.nth Nat.Prime B + 1) ≤
        Nat.count Nat.Prime p := Nat.count_monotone (p := Nat.Prime) hle
    rw [← hn] at hmono
    omega

end OMA.R_oeis_a205510_R3
