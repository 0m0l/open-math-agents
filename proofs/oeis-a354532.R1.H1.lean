import OMAReductions.R_oeis_a354532_R1

namespace OMA.P_oeis_a354532_R1_H1

private def powMod (a e m : ℕ) : ℕ :=
  match e with
  | 0 => 1 % m
  | e + 1 => (a * powMod a e m) % m

private lemma powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  induction e with
  | zero => simp [powMod]
  | succ e ih =>
    rw [powMod, ih, pow_succ', Nat.mul_mod, Nat.mod_mod_of_dvd _ (dvd_refl m), ← Nat.mul_mod]

private lemma pow_mod_one (a m : ℕ) (hm : 1 < m) (h : a % m = 1) (q : ℕ) : a ^ q % m = 1 := by
  induction q with
  | zero => exact Nat.mod_eq_of_lt hm
  | succ q ih =>
    rw [pow_succ, Nat.mul_mod, ih, h]
    simpa using Nat.mod_eq_of_lt hm

private lemma pow_eq_seven_pow {M : ℕ} (hM : 0 < M)
    (hp : ∀ q : ℕ, q.Prime → q ∣ M → q = 7) : ∃ b : ℕ, M = 7 ^ b := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases h1 : M = 1
    · exact ⟨0, h1⟩
    · have hmin_prime : M.minFac.Prime := Nat.minFac_prime h1
      have hmin_dvd : M.minFac ∣ M := Nat.minFac_dvd M
      have h7 : M.minFac = 7 := hp M.minFac hmin_prime hmin_dvd
      have h7dvd : 7 ∣ M := h7 ▸ hmin_dvd
      have hlt : M / 7 < M := Nat.div_lt_self hM (by decide)
      have hpos : 0 < M / 7 := Nat.div_pos (Nat.le_of_dvd hM h7dvd) (by decide)
      obtain ⟨b, hb⟩ := ih (M / 7) hlt hpos (fun q hq hqd =>
        hp q hq (dvd_trans hqd (Nat.div_dvd_of_dvd h7dvd)))
      refine ⟨b + 1, ?_⟩
      rw [pow_succ', ← hb, Nat.mul_div_cancel' h7dvd]

private lemma rem2048_unique_aux :
    ∀ r : Fin 256, (3 * powMod 7 r.val 2048) % 2048 = 5 → r.val = 131 := by
  decide +kernel

private lemma rem2048_unique (r : ℕ) (hr : r < 256) (h : (3 * 7 ^ r) % 2048 = 5) : r = 131 := by
  apply rem2048_unique_aux ⟨r, hr⟩
  rw [powMod_eq]
  simpa [Nat.mul_mod] using h

private lemma rem257_ne : ∀ v : Fin 16, (2 ^ v.val + 5) % 257 ≠ 256 := by
  decide +kernel

private lemma seven_pow_256_mod_2048_base : 7 ^ 256 % 2048 = 1 := by
  rw [← powMod_eq]; decide +kernel

private lemma seven_pow_256_mod_257_base : 7 ^ 256 % 257 = 1 := by
  rw [← powMod_eq]; decide +kernel

private lemma seven_pow_131_mod_257 : (3 * 7 ^ 131) % 257 = 256 := by
  rw [Nat.mul_mod, ← powMod_eq]; decide +kernel

private lemma two_pow_six_mod_nine (t : ℕ) : (2 ^ 6) ^ t % 9 = 1 :=
  pow_mod_one (2 ^ 6) 9 (by decide) (by decide) t

private lemma seven_pow_256_mod_2048 (q : ℕ) : (7 ^ 256) ^ q % 2048 = 1 :=
  pow_mod_one (7 ^ 256) 2048 (by decide) seven_pow_256_mod_2048_base q

private lemma seven_pow_256_mod_257 (q : ℕ) : (7 ^ 256) ^ q % 257 = 1 :=
  pow_mod_one (7 ^ 256) 257 (by decide) seven_pow_256_mod_257_base q

private lemma two_pow_16_mod_257 (u : ℕ) : (2 ^ 16) ^ u % 257 = 1 :=
  pow_mod_one (2 ^ 16) 257 (by decide) (by decide) u

end OMA.P_oeis_a354532_R1_H1

open OMA.P_oeis_a354532_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a354532_R1.H1 := by
  intro k hk_odd h3k hs
  obtain ⟨a, ha⟩ := hk_odd
  obtain ⟨c, hc⟩ := h3k
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = 6 * t + 3 := ⟨(k - 3) / 6, by omega⟩
  have hmod9 : (2 ^ (6 * t + 3 + 1) + 5) % 9 = 3 := by
    have hpow : 2 ^ (6 * t + 3 + 1) = (2 ^ 6) ^ t * 16 := by
      rw [← pow_mul, show 6 * t + 3 + 1 = 6 * t + 4 by omega, pow_add]; norm_num
    rw [hpow, Nat.add_mod, Nat.mul_mod, two_pow_six_mod_nine t]
  have h3dvd : 3 ∣ 2 ^ (6 * t + 3 + 1) + 5 := by omega
  have h9ndvd : ¬ 9 ∣ 2 ^ (6 * t + 3 + 1) + 5 := by omega
  have h2ndvd : ¬ 2 ∣ 2 ^ (6 * t + 3 + 1) + 5 := by
    have hpow : 2 ∣ 2 ^ (6 * t + 3 + 1) := dvd_pow_self 2 (by omega)
    omega
  have h5ndvd : ¬ 5 ∣ 2 ^ (6 * t + 3 + 1) + 5 := by
    intro h5
    have h5p : 5 ∣ 2 ^ (6 * t + 3 + 1) := (Nat.dvd_add_left (dvd_refl 5)).mp h5
    have h52 : 5 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h5p
    omega
  set M := (2 ^ (6 * t + 3 + 1) + 5) / 3
  have hN_eq : 2 ^ (6 * t + 3 + 1) + 5 = 3 * M := (Nat.mul_div_cancel' h3dvd).symm
  have hMpos : 0 < M := by omega
  have hM7 : ∀ q : ℕ, q.Prime → q ∣ M → q = 7 := by
    intro q hq hqd
    have hqN : q ∣ 2 ^ (6 * t + 3 + 1) + 5 := by
      rw [hN_eq]; exact dvd_mul_of_dvd_right hqd 3
    have hqle : q ≤ 7 := hs q hq hqN
    have hq2 : 2 ≤ q := hq.two_le
    interval_cases q
    · exact absurd hqN h2ndvd
    · exfalso; apply h9ndvd; rw [hN_eq]; exact mul_dvd_mul_left 3 hqd
    · exact absurd hq (by decide)
    · exact absurd hqN h5ndvd
    · exact absurd hq (by decide)
    · rfl
  obtain ⟨b, hb⟩ := pow_eq_seven_pow hMpos hM7
  rw [hb] at hN_eq
  rcases t with _ | _ | t
  · left; rfl
  · right; rfl
  · exfalso
    have h2048 : 2048 ∣ 2 ^ (6 * (t + 2) + 3 + 1) := by
      have hexp : 2 ^ (6 * (t + 2) + 3 + 1) = 2048 * 2 ^ (6 * t + 5) := by
        rw [show 6 * (t + 2) + 3 + 1 = 11 + (6 * t + 5) by omega, pow_add]; norm_num
      rw [hexp]; exact dvd_mul_right _ _
    have hmod2048 : (3 * 7 ^ b) % 2048 = 5 := by
      rw [← hN_eq]
      obtain ⟨w, hw⟩ := h2048
      rw [hw]; omega
    have hb_div : b = 256 * (b / 256) + b % 256 := (Nat.div_add_mod b 256).symm
    have hmod2048_r : (3 * 7 ^ (b % 256)) % 2048 = 5 := by
      have h1 : 3 * 7 ^ b = (7 ^ 256) ^ (b / 256) * (3 * 7 ^ (b % 256)) := by
        rw [← pow_mul, mul_left_comm, ← pow_add, ← hb_div]
      rw [h1, Nat.mul_mod, seven_pow_256_mod_2048 (b / 256)] at hmod2048
      simpa [Nat.mod_mod] using hmod2048
    have hr131 : b % 256 = 131 :=
      rem2048_unique (b % 256) (Nat.mod_lt b (by decide)) hmod2048_r
    have hmod257_rhs : (3 * 7 ^ b) % 257 = 256 := by
      have h1 : 3 * 7 ^ b = (7 ^ 256) ^ (b / 256) * (3 * 7 ^ 131) := by
        rw [← pow_mul, mul_left_comm, ← pow_add, ← hr131, ← hb_div]
      rw [h1, Nat.mul_mod, seven_pow_256_mod_257 (b / 256), seven_pow_131_mod_257]
    have hmod257_lhs : (2 ^ (6 * (t + 2) + 3 + 1) + 5) % 257 = 256 := by
      rw [hN_eq]; exact hmod257_rhs
    set n := 6 * (t + 2) + 3 + 1
    have hn_div : n = 16 * (n / 16) + n % 16 := (Nat.div_add_mod n 16).symm
    have hmod257_v : (2 ^ (n % 16) + 5) % 257 = 256 := by
      have h1 : 2 ^ n = (2 ^ 16) ^ (n / 16) * 2 ^ (n % 16) := by
        rw [← pow_mul, ← pow_add, ← hn_div]
      rw [h1, Nat.add_mod, Nat.mul_mod, two_pow_16_mod_257 (n / 16)] at hmod257_lhs
      simpa [Nat.add_mod] using hmod257_lhs
    exact rem257_ne ⟨n % 16, Nat.mod_lt n (by decide)⟩ hmod257_v
