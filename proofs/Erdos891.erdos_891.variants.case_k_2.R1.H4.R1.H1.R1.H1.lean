import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H1_R1.H1
  intro u d hu hue hd hdo
  have hu1 : u + 1 ≠ 1 := by omega
  obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd hu1
  have hdvd : u + 1 ∣ u ^ d + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow u 1 hdo
    simpa using this
  have hpN : p ∣ u ^ d + 1 := hpu.trans hdvd
  by_contra hcon
  have hall : ∀ q : ℕ, q.Prime → q ∣ u ^ d + 1 → q = p := by
    intro q hq hqN
    by_contra hne
    exact hcon ⟨p, q, hp, hq, fun h => hne h.symm, hpN, hqN⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hpodd : Odd p := by
    rcases hp.eq_two_or_odd' with h2 | ho
    · exfalso
      subst h2
      obtain ⟨k, hk⟩ := hue
      omega
    · exact ho
  have hpnu : ¬ p ∣ u := by
    intro h
    have h1 : p ∣ 1 := (Nat.dvd_add_right h).mp hpu
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  obtain ⟨k, hk⟩ : ∃ k, u ^ d + 1 = p ^ k :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun {q} hq hqd => hall q hq hqd)⟩
  obtain ⟨j, hj⟩ : ∃ j, u + 1 = p ^ j :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun {q} hq hqd => hall q hq (hqd.trans hdvd))⟩
  have hvk : padicValNat p (u ^ d + 1) = k := by rw [hk, padicValNat.prime_pow]
  have hvj : padicValNat p (u + 1) = j := by rw [hj, padicValNat.prime_pow]
  have hl := padicValNat.pow_add_pow hpodd (x := u) (y := 1) (by simpa using hpu) hpnu hdo
  rw [one_pow, hvk, hvj] at hl
  have htd : p ^ padicValNat p d ≤ d := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have hN : u ^ d + 1 = (u + 1) * p ^ padicValNat p d := by rw [hk, hl, pow_add, ← hj]
  have key : ∀ m : ℕ, 2 * (m + 3) ≤ 4 ^ (m + 2) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih => rw [pow_succ]; omega
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
  have hpow : 4 ^ (m + 2) ≤ u ^ (m + 2) := Nat.pow_le_pow_left hu _
  have hud : u ^ (m + 3) = u ^ (m + 2) * u := pow_succ u (m + 2)
  have h1 := Nat.mul_le_mul_right u ((key m).trans hpow)
  have h2 := Nat.mul_le_mul_left (u + 1) htd
  have h3 := Nat.mul_le_mul_left (m + 3) hu
  nlinarith [h1, h2, h3, hud, hN]
