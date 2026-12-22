import OMAReductions.R_wpc_evasiveness_conjecture_R1
import Mathlib

/-!
Reduction of `wpc-evasiveness-conjecture.R1.H2` (Aanderaa–Karp–Rosenberg evasiveness conjecture
for odd non-prime-power vertex counts `n`) by unconditionally discharging all odd `n ≤ 20` other
than `15` (since `3, 5, 7, 9 = 3^2, 11, 13, 17, 19` are all prime powers) and proving that every
remaining `n` has at least two distinct odd prime divisors, then splitting the smallest open odd
order `n = 15` (`H1`) from `21 ≤ n` (`H2`).
-/

namespace OMA.R_wpc_evasiveness_conjecture_R1_H2_R2

open OMA.S_wpc_evasiveness_conjecture

private lemma fifteen_or_ge_twentyone {n : ℕ} (hn2 : 2 ≤ n) (hodd : Odd n)
    (hnp : ¬ IsPrimePow n) : n = 15 ∨ 21 ≤ n := by
  by_contra h
  push Not at h
  have h20 : n ≤ 20 := by omega
  interval_cases n
  · exact (by decide : ¬ Odd 2) hodd
  · exact hnp (by decide : Nat.Prime 3).isPrimePow
  · exact (by decide : ¬ Odd 4) hodd
  · exact hnp (by decide : Nat.Prime 5).isPrimePow
  · exact (by decide : ¬ Odd 6) hodd
  · exact hnp (by decide : Nat.Prime 7).isPrimePow
  · exact (by decide : ¬ Odd 8) hodd
  · exact hnp ⟨3, 2, (by decide : Nat.Prime 3).prime, by decide, by decide⟩
  · exact (by decide : ¬ Odd 10) hodd
  · exact hnp (by decide : Nat.Prime 11).isPrimePow
  · exact (by decide : ¬ Odd 12) hodd
  · exact hnp (by decide : Nat.Prime 13).isPrimePow
  · exact (by decide : ¬ Odd 14) hodd
  · exact h.1 rfl
  · exact (by decide : ¬ Odd 16) hodd
  · exact hnp (by decide : Nat.Prime 17).isPrimePow
  · exact (by decide : ¬ Odd 18) hodd
  · exact hnp (by decide : Nat.Prime 19).isPrimePow
  · exact (by decide : ¬ Odd 20) hodd

private lemma exists_two_distinct_odd_prime_factors {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    (hnp : ¬ IsPrimePow n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hno2 : ¬ 2 ∣ n := by
    intro h2
    obtain ⟨k, hk⟩ := h2
    obtain ⟨m, hm⟩ := hodd
    omega
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn1
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hp3 : 3 ≤ p := by
    have hp2 := hp.two_le
    have hpne2 : p ≠ 2 := fun hEq => hno2 (hEq ▸ hpn)
    omega
  set k := n.factorization p
  have hk_pos : 0 < k := hp.factorization_pos_of_dvd hn0 hpn
  set m := n / p ^ k
  have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
  have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
  have hnot_dvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
  have hm_ne_one : m ≠ 1 := by
    intro hm1
    rw [hm1, mul_one] at hmul
    exact hnp ⟨p, k, hp.prime, hk_pos, hmul⟩
  set q := m.minFac
  have hq : q.Prime := Nat.minFac_prime hm_ne_one
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hqn : q ∣ n := dvd_trans hqm (by rw [← hmul]; exact dvd_mul_left m (p ^ k))
  have hq3 : 3 ≤ q := by
    have hq2 := hq.two_le
    have hqne2 : q ≠ 2 := fun hEq => hno2 (hEq ▸ hqn)
    omega
  have hpq : p ≠ q := fun hEq => hnot_dvd (hEq ▸ hqm)
  exact ⟨p, q, hp, hq, hp3, hq3, hpq, hpn, hqn⟩

/-- Smallest open odd vertex count `n = 15 = 3 * 5`: every nontrivial monotone property of
`15`-vertex graphs requires depth at least `105 = Nat.choose 15 2`. -/
def H1 : Prop :=
  ∀ P : SimpleGraph (Fin 15) → Prop, NontrivialMonotoneProperty 15 P →
    ∀ t : DTree 15, (∀ G, t.eval G = true ↔ P G) → 105 ≤ t.depth

/-- Higher odd non-prime-power vertex counts `21 ≤ n` (each divisible by at least two distinct
odd primes `3 ≤ p, q`). -/
def H2 : Prop :=
  ∀ n : ℕ, 21 ≤ n → Odd n → ¬ IsPrimePow n →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n) →
    ∀ P : SimpleGraph (Fin n) → Prop, NontrivialMonotoneProperty n P →
      ∀ t : DTree n, (∀ G, t.eval G = true ↔ P G) → n.choose 2 ≤ t.depth

theorem main : H1 → H2 → OMA.R_wpc_evasiveness_conjecture_R1.H2 := by
  intro h1 h2 n hn2 hodd hnp P hP t ht
  rcases fifteen_or_ge_twentyone hn2 hodd hnp with rfl | hn21
  · exact h1 P hP t ht
  · exact h2 n hn21 hodd hnp (exists_two_distinct_odd_prime_factors hn2 hodd hnp) P hP t ht

end OMA.R_wpc_evasiveness_conjecture_R1_H2_R2
