import OMAReductions.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H2

open Finset

lemma no_two_powers_in_sqrt_window (x p q k : ℕ) (hk : 2 ≤ k) (hpq : p < q)
    (h1 : x < p ^ k) (h2 : q ^ k ≤ x + x.sqrt) : False := by
  have hp1 : 1 ≤ p := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [Nat.zero_pow (by omega)] at h1
      omega
    · exact hp
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 2 := ⟨k - 2, by omega⟩
  have hsqrt_lt : x.sqrt < p ^ (j + 1) := by
    have hpow_le : p ^ (j + 2) ≤ (p ^ (j + 1)) ^ 2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hp1 (by omega)
    have hx_sq : x.sqrt ^ 2 ≤ x := by
      rw [pow_two]
      exact Nat.sqrt_le x
    by_contra hnot
    have hge : p ^ (j + 1) ≤ x.sqrt := by omega
    have hsq_ge : (p ^ (j + 1)) ^ 2 ≤ x.sqrt ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  have hstep : p ^ (j + 2) + p ^ (j + 1) ≤ (p + 1) ^ (j + 2) := by
    have hexp : (p + 1) ^ (j + 2) = (p + 1) ^ (j + 1) * p + (p + 1) ^ (j + 1) := by
      calc (p + 1) ^ (j + 2)
          = (p + 1) ^ ((j + 1) + 1) := rfl
        _ = (p + 1) ^ (j + 1) * (p + 1) ^ 1 := pow_add (p + 1) (j + 1) 1
        _ = (p + 1) ^ (j + 1) * p + (p + 1) ^ (j + 1) := by
            rw [pow_one]
            ring
    have hmono : p ^ (j + 1) ≤ (p + 1) ^ (j + 1) :=
      Nat.pow_le_pow_left (Nat.le_succ p) (j + 1)
    have hmul : p ^ (j + 2) ≤ (p + 1) ^ (j + 1) * p := by
      calc p ^ (j + 2)
          = p ^ ((j + 1) + 1) := rfl
        _ = p ^ (j + 1) * p ^ 1 := pow_add p (j + 1) 1
        _ = p ^ (j + 1) * p := by rw [pow_one]
        _ ≤ (p + 1) ^ (j + 1) * p := Nat.mul_le_mul_right p hmono
    omega
  have hq_ge : (p + 1) ^ (j + 2) ≤ q ^ (j + 2) :=
    Nat.pow_le_pow_left hpq (j + 2)
  omega

lemma fval {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (p ^ k).factorization (p ^ k).minFac = k := by
  rw [Nat.pow_minFac hk, hp.minFac_eq, hp.factorization_pow]
  simp

theorem main_bound (x : ℕ) :
    ((Ioc x (x + x.sqrt)).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime)).card ≤
      Nat.log 2 (x + x.sqrt) := by
  have dest : ∀ m ∈ (Ioc x (x + x.sqrt)).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime),
      ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = m ∧ x < m ∧ m ≤ x + x.sqrt := by
    intro m hm
    simp only [mem_filter, mem_Ioc] at hm
    obtain ⟨⟨hlo, hhi⟩, hpp, hnp⟩ := hm
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    refine ⟨p, k, hp, ?_, rfl, hlo, hhi⟩
    by_contra hlt
    obtain rfl : k = 1 := by omega
    exact hnp (by simpa using hp)
  calc ((Ioc x (x + x.sqrt)).filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime)).card
      ≤ (Icc 2 (Nat.log 2 (x + x.sqrt))).card := by
        apply Finset.card_le_card_of_injOn (fun m : ℕ => m.factorization m.minFac)
        · intro m hm
          obtain ⟨p, k, hp, hk, rfl, _, hhi⟩ := dest m hm
          show (p ^ k).factorization (p ^ k).minFac ∈ Icc 2 (Nat.log 2 (x + x.sqrt))
          rw [Finset.mem_Icc, fval hp (by omega)]
          refine ⟨hk, Nat.le_log_of_pow_le (by norm_num) ?_⟩
          calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
            _ ≤ x + x.sqrt := hhi
        · intro m1 hm1 m2 hm2 heq
          obtain ⟨p, k, hp, hk, rfl, h1, h2⟩ := dest m1 hm1
          obtain ⟨q, l, hq, hl, rfl, h3, h4⟩ := dest m2 hm2
          simp only at heq
          rw [fval hp (by omega), fval hq (by omega)] at heq
          subst heq
          rcases lt_trichotomy p q with hpq | rfl | hqp
          · exact (no_two_powers_in_sqrt_window x p q k hk hpq h1 h4).elim
          · rfl
          · exact (no_two_powers_in_sqrt_window x q p k hk hqp h3 h2).elim
    _ ≤ Nat.log 2 (x + x.sqrt) := by simp

end OMA.P_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1.H2 :=
  OMA.P_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H2.main_bound
