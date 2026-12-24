import OMAReductions.R_oeis_a387731_R1
import Mathlib

/-!
# Step oeis-a387731.R1.H1: every term is positive

Invariant: the history always starts with two coprime terms p, q >= 2. Then the next term is
admissible: either the maximum of a nonempty admissible set below p, or the least admissible
k > p, which exists because q * r works for a prime r larger than p and than every earlier term.
An admissible k has gcd(k, q) > 1, so k >= 2, and gcd(k, p) = 1, which restores the invariant.
-/

namespace OMA.A387731Step

open OMA.S_oeis_a387731
open Classical

theorem next_ok (p q : ℕ) (rest : List ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.gcd p q = 1) :
    ok (p :: q :: rest) p q (next (p :: q :: rest)) := by
  unfold next
  simp only
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
  · have hne : {k | p < k ∧ ok (p :: q :: rest) p q k}.Nonempty := by
      obtain ⟨r, hr1, hr2⟩ := Nat.exists_infinite_primes (p + (p :: q :: rest).sum + 1)
      have hle : r ≤ q * r := Nat.le_mul_of_pos_left r (by omega)
      have hpr : p < r := by simp only [List.sum_cons] at hr1; omega
      refine ⟨q * r, by omega, Nat.mul_pos (by omega) hr2.pos, ?_, ?_, ?_⟩
      · intro hmem
        have := List.le_sum_of_mem hmem
        omega
      · have hrp : Nat.Coprime r p := (Nat.coprime_or_dvd_of_prime hr2 p).resolve_right
          (fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega))
        exact Nat.Coprime.mul (by rw [Nat.Coprime, Nat.gcd_comm]; exact hpq) hrp
      · rw [Nat.gcd_mul_right_left]; omega
    exact (Nat.sInf_mem hne).2

theorem inv : ∀ m : ℕ, ∃ p q rest, hist m = p :: q :: rest ∧ 2 ≤ p ∧ 2 ≤ q ∧ Nat.gcd p q = 1
  | 0 => ⟨3, 2, [1], rfl, by norm_num, by norm_num, by norm_num⟩
  | m + 1 => by
    obtain ⟨p, q, rest, h, hp, hq, hpq⟩ := inv m
    have hok := next_ok p q rest hp hq hpq
    rw [← h] at hok
    obtain ⟨h0, -, hg1, hg2⟩ := hok
    refine ⟨next (hist m), p, q :: rest, by rw [hist, h], ?_, hp, hg1⟩
    by_contra hlt
    have : next (hist m) = 1 := by omega
    rw [this, Nat.gcd_one_left] at hg2
    exact lt_irrefl _ hg2

end OMA.A387731Step

open OMA.A387731Step in
theorem OMA.solution : OMA.R_oeis_a387731_R1.H1 := by
  intro n hn
  unfold OMA.S_oeis_a387731.a
  split_ifs with h
  · exact hn
  · obtain ⟨p, q, rest, hh, hp, -, -⟩ := inv (n - 3)
    rw [hh]
    simp only [List.headD_cons]
    omega
