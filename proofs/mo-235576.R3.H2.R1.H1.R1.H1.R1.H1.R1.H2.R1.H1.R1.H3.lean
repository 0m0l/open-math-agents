import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open ArithmeticFunction

private def sigVal (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => sigVal p k * p ^ 2 + p + 1

private lemma self_le_sigma_one_h3 {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma mul_sub_one_sigma_prime_pow_h3 (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) = p ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp1 : 1 ≤ p := hp.one_le
    have hpk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hpk2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hpk, hpk2]
    ring

private lemma mul_sub_one_sigVal (p : ℕ) (hp : 1 ≤ p) :
    ∀ k : ℕ, (p - 1) * sigVal p k = p ^ (2 * k + 1) - 1
  | 0 => by simp [sigVal]
  | k + 1 => by
    have ih := mul_sub_one_sigVal p hp k
    have h1 : 1 ≤ p ^ (2 * k + 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ p ^ (2 * (k + 1) + 1) := Nat.one_le_pow _ _ (by omega)
    simp only [sigVal]
    zify [hp, h1, h2] at ih ⊢
    calc ((p : ℤ) - 1) * (sigVal p k * p ^ 2 + p + 1)
        = (((p : ℤ) - 1) * sigVal p k) * p ^ 2 + ((p : ℤ) - 1) * (p + 1) := by ring
      _ = ((p : ℤ) ^ (2 * k + 1) - 1) * p ^ 2 + ((p : ℤ) - 1) * (p + 1) := by rw [ih]
      _ = (p : ℤ) ^ (2 * (k + 1) + 1) - 1 := by ring

private lemma sigma_prime_pow_eq_sigVal {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma 1 (p ^ (2 * k)) = sigVal p k := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  exact Nat.eq_of_mul_eq_mul_left hpos
    ((mul_sub_one_sigma_prime_pow_h3 p (2 * k) hp).trans (mul_sub_one_sigVal p hp.one_le k).symm)

private lemma sigma_pow_mono_h3 {p a e : ℕ} (hp : p.Prime) (hae : a ≤ e) :
    sigVal p a * p ^ (2 * e) ≤ p ^ (2 * a) * sigma 1 (p ^ (2 * e)) := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  have ha := mul_sub_one_sigVal p hp.one_le a
  have he := mul_sub_one_sigma_prime_pow_h3 p (2 * e) hp
  have hpow : p ^ (2 * a) ≤ p ^ (2 * e) := Nat.pow_le_pow_right hp.pos (by omega)
  have h1a : 1 ≤ p ^ (2 * a + 1) := Nat.one_le_pow _ _ hp.pos
  have h1e : 1 ≤ p ^ (2 * e + 1) := Nat.one_le_pow _ _ hp.pos
  calc (p - 1) * (sigVal p a * p ^ (2 * e))
      = ((p - 1) * sigVal p a) * p ^ (2 * e) := by ring
    _ = (p ^ (2 * a + 1) - 1) * p ^ (2 * e) := by rw [ha]
    _ ≤ (p ^ (2 * e + 1) - 1) * p ^ (2 * a) := by
        zify [h1a, h1e]
        have hpow_z : (p : ℤ) ^ (2 * a) ≤ (p : ℤ) ^ (2 * e) := by exact_mod_cast hpow
        have hring : (p : ℤ) ^ (2 * a + 1) * (p : ℤ) ^ (2 * e) =
            (p : ℤ) ^ (2 * e + 1) * (p : ℤ) ^ (2 * a) := by ring
        nlinarith
    _ = ((p - 1) * sigma 1 (p ^ (2 * e))) * p ^ (2 * a) := by rw [he]
    _ = (p - 1) * (p ^ (2 * a) * sigma 1 (p ^ (2 * e))) := by ring

private lemma sigma_pow_upper_h3 {p e : ℕ} (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ (2 * e)) ≤ p * p ^ (2 * e) := by
  rw [mul_sub_one_sigma_prime_pow_h3 p (2 * e) hp, pow_succ']
  exact Nat.sub_le _ _

private lemma sigma_pow_upper_of_ge {p K e : ℕ} (hp : p.Prime) (hK : 2 ≤ K) (hKp : K ≤ p) :
    (K - 1) * sigma 1 (p ^ (2 * e)) ≤ K * p ^ (2 * e) := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  have h1 : (K - 1) * p ≤ K * (p - 1) := by zify [hp.one_le, (by omega : 1 ≤ K)]; nlinarith
  calc (p - 1) * ((K - 1) * sigma 1 (p ^ (2 * e)))
      = (K - 1) * ((p - 1) * sigma 1 (p ^ (2 * e))) := by ring
    _ ≤ (K - 1) * (p * p ^ (2 * e)) := Nat.mul_le_mul_left _ (sigma_pow_upper_h3 hp)
    _ = ((K - 1) * p) * p ^ (2 * e) := by ring
    _ ≤ (K * (p - 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ h1
    _ = (p - 1) * (K * p ^ (2 * e)) := by ring

private lemma sigma_pow_lower1_of_le {p K e : ℕ} (hp : p.Prime) (hpK : p ≤ K) (he : 1 ≤ e) :
    (K ^ 2 + K + 1) * p ^ (2 * e) ≤ K ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have hbase : (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
    have h := sigma_pow_mono_h3 hp he
    simpa [sigVal] using h
  have hmono : (K ^ 2 + K + 1) * p ^ 2 ≤ K ^ 2 * (p ^ 2 + p + 1) := by
    have h1 : K * p ^ 2 ≤ K ^ 2 * p := by
      calc K * p ^ 2 = (K * p) * p := by ring
        _ ≤ (K * p) * K := Nat.mul_le_mul_left _ hpK
        _ = K ^ 2 * p := by ring
    have h0 : p ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hpK 2
    linarith only [h1, h0]
  have hmul : (K ^ 2 + K + 1) * p ^ (2 * e) * p ^ 2 ≤ (K ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by
    calc (K ^ 2 + K + 1) * p ^ (2 * e) * p ^ 2
        = ((K ^ 2 + K + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ (K ^ 2 * (p ^ 2 + p + 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hmono
      _ = K ^ 2 * ((p ^ 2 + p + 1) * p ^ (2 * e)) := by ring
      _ ≤ K ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) := Nat.mul_le_mul_left _ hbase
      _ = (K ^ 2 * sigma 1 (p ^ (2 * e))) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 2)

private lemma sigma_pow_lower2_of_le {p K e : ℕ} (hp : p.Prime) (hpK : p ≤ K) (he : 2 ≤ e) :
    (K ^ 4 + K ^ 3 + K ^ 2 + K + 1) * p ^ (2 * e) ≤ K ^ 4 * sigma 1 (p ^ (2 * e)) := by
  have hbase : (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
    have h := sigma_pow_mono_h3 hp he
    have hv : sigVal p 2 = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by simp [sigVal]; ring
    rw [hv] at h; exact h
  have h3 : K ^ 3 * p ^ 4 ≤ K ^ 4 * p ^ 3 := by
    calc K ^ 3 * p ^ 4 = (K ^ 3 * p ^ 3) * p := by ring
      _ ≤ (K ^ 3 * p ^ 3) * K := Nat.mul_le_mul_left _ hpK
      _ = K ^ 4 * p ^ 3 := by ring
  have h2 : K ^ 2 * p ^ 4 ≤ K ^ 4 * p ^ 2 := by
    calc K ^ 2 * p ^ 4 = (K ^ 2 * p ^ 2) * p ^ 2 := by ring
      _ ≤ (K ^ 2 * p ^ 2) * K ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpK 2)
      _ = K ^ 4 * p ^ 2 := by ring
  have h1 : K * p ^ 4 ≤ K ^ 4 * p := by
    calc K * p ^ 4 = (K * p) * p ^ 3 := by ring
      _ ≤ (K * p) * K ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpK 3)
      _ = K ^ 4 * p := by ring
  have h0 : p ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left hpK 4
  have hmono : (K ^ 4 + K ^ 3 + K ^ 2 + K + 1) * p ^ 4 ≤
      K ^ 4 * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) := by linarith only [h3, h2, h1, h0]
  have hmul : (K ^ 4 + K ^ 3 + K ^ 2 + K + 1) * p ^ (2 * e) * p ^ 4 ≤
      (K ^ 4 * sigma 1 (p ^ (2 * e))) * p ^ 4 := by
    calc (K ^ 4 + K ^ 3 + K ^ 2 + K + 1) * p ^ (2 * e) * p ^ 4
        = ((K ^ 4 + K ^ 3 + K ^ 2 + K + 1) * p ^ 4) * p ^ (2 * e) := by ring
      _ ≤ (K ^ 4 * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hmono
      _ = K ^ 4 * ((p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e)) := by ring
      _ ≤ K ^ 4 * (p ^ 4 * sigma 1 (p ^ (2 * e))) := Nat.mul_le_mul_left _ hbase
      _ = (K ^ 4 * sigma 1 (p ^ (2 * e))) * p ^ 4 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 4)

private lemma elim_lb_h3 {b N D : ℕ} (hb0 : b ≠ 0)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hD : 0 < D)
    (hL : N * b ^ 2 ≤ D * sigma 1 (b ^ 2)) (hbig : 3 * D ≤ 2 * N) : False := by
  have h3b1 : 1 ≤ 3 * b ^ 2 := by
    have := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0); omega
  have h2s : 2 * sigma 1 (b ^ 2) + 1 = 3 * b ^ 2 := by omega
  nlinarith

private lemma elim_ub_h3 {b N D : ℕ} (hb0 : b ≠ 0)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hDb : D < b ^ 2)
    (hU : D * sigma 1 (b ^ 2) ≤ N * b ^ 2) (hgap : 2 * N < 3 * D) : False := by
  have h3b1 : 1 ≤ 3 * b ^ 2 := by
    have := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0); omega
  have h2s : 2 * sigma 1 (b ^ 2) + 1 = 3 * b ^ 2 := by omega
  nlinarith

private lemma mul_bound_step {N0 D0 B0 S0 N1 D1 B1 S1 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : N1 * B1 ≤ D1 * S1) :
    (N0 * N1) * (B0 * B1) ≤ (D0 * D1) * (S0 * S1) := by
  calc (N0 * N1) * (B0 * B1) = (N0 * B0) * (N1 * B1) := by ring
    _ ≤ (D0 * S0) * (D1 * S1) := Nat.mul_le_mul h0 h1
    _ = (D0 * D1) * (S0 * S1) := by ring

private lemma not_dvd_sigma_of_mod12 {b q : ℕ} (hb0 : b ≠ 0)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hq : q.Prime)
    (hm : q % 12 = 5 ∨ q % 12 = 7) : ¬ q ∣ sigma 1 (b ^ 2) := by
  intro ⟨k, hk⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hq2 : q ≠ 2 := by omega
  have hq3 : q ≠ 3 := by omega
  have h3b1 : 1 ≤ 3 * b ^ 2 := by
    have := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0); omega
  have hnat : 3 * b ^ 2 = 1 + q * (2 * k) := by
    rw [hk] at heq; zify [h3b1] at heq ⊢; linarith only [heq]
  have h3b : (3 : ZMod q) * (b : ZMod q) ^ 2 = 1 := by
    have hz := congrArg (Nat.cast : ℕ → ZMod q) hnat
    push_cast at hz
    simpa using hz
  have hbz : (b : ZMod q) ≠ 0 := fun hb => by rw [hb] at h3b; simp at h3b
  have hsq : IsSquare (3 : ZMod q) := by
    refine ⟨(b : ZMod q)⁻¹, ?_⟩
    have hmul : (3 : ZMod q) * (b : ZMod q) ^ 2 * ((b : ZMod q)⁻¹) ^ 2 =
        ((b : ZMod q)⁻¹) ^ 2 := by rw [h3b, one_mul]
    have hinv : (b : ZMod q) ^ 2 * ((b : ZMod q)⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hbz, one_pow]
    rw [mul_assoc, hinv, mul_one] at hmul
    simpa [sq] using hmul
  have h3ne : ((3 : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hd
    omega
  have hleg1 : legendreSym q 3 = 1 := (legendreSym.eq_one_iff q h3ne).mpr (by simpa using hsq)
  have hrec := legendreSym.quadratic_reciprocity' (p := 3) (q := q) (by decide) hq2
  simp only [Nat.cast_ofNat] at hrec
  have hleg_neg : legendreSym q 3 = -1 := by
    rw [hrec]
    rcases hm with h5 | h7
    · have heven : Even (3 / 2 * (q / 2)) := ⟨(q / 12) * 3 + 1, by omega⟩
      have hpow : (-1 : ℤ) ^ (3 / 2 * (q / 2)) = 1 := heven.neg_one_pow
      have hl3 : legendreSym 3 q = -1 := by
        rw [legendreSym.mod 3 q]
        simp only [Nat.cast_ofNat]
        have hqm : (q : ℤ) % 3 = 2 := by omega
        rw [hqm, legendreSym.at_two (by decide)]
        norm_num
      rw [hpow, hl3]; norm_num
    · have hodd : Odd (3 / 2 * (q / 2)) := ⟨(q / 12) * 3 + 1, by omega⟩
      have hpow : (-1 : ℤ) ^ (3 / 2 * (q / 2)) = -1 := hodd.neg_one_pow
      have hl3 : legendreSym 3 q = 1 := by
        rw [legendreSym.mod 3 q]
        simp only [Nat.cast_ofNat]
        have hqm : (q : ℤ) % 3 = 1 := by omega
        rw [hqm]
        exact legendreSym.at_one 3
      rw [hpow, hl3]; norm_num
  omega

private lemma dvd_sigma_mod12 {b : ℕ} (hb0 : b ≠ 0) (hodd : Odd b)
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) :
    ∀ m : ℕ, m ∣ sigma 1 (b ^ 2) → m % 12 = 1 ∨ m % 12 = 11 := by
  have hsig_odd : sigma 1 (b ^ 2) % 2 = 1 := by
    rcases hodd with ⟨k, rfl⟩
    have h1 : 1 ≤ 3 * (2 * k + 1) ^ 2 := by
      have : 1 ≤ (2 * k + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      omega
    have h2 : 2 * sigma 1 ((2 * k + 1) ^ 2) = 2 * (6 * k ^ 2 + 6 * k + 1) := by
      zify [h1] at heq ⊢; linarith only [heq]
    omega
  have hsig0 : sigma 1 (b ^ 2) ≠ 0 := by omega
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    have hm0 : m ≠ 0 := fun h => hsig0 (by rw [h] at hm; exact zero_dvd_iff.mp hm)
    by_cases hm1 : m = 1
    · subst hm1; left; decide
    · have hgt : 1 < m := by omega
      let q := m.minFac
      have hqp : q.Prime := Nat.minFac_prime hgt.ne'
      have hqd : q ∣ m := Nat.minFac_dvd m
      have hqs : q ∣ sigma 1 (b ^ 2) := dvd_trans hqd hm
      have hq2 : q ≠ 2 := by
        intro h2; rw [h2] at hqs; omega
      have hq3 : q ≠ 3 := by
        intro h3; rw [h3] at hqs; exact hs3 hqs
      have hq_mod : q % 12 = 1 ∨ q % 12 = 11 := by
        have hq_ne0 : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left hq2
        have hq_n3 : q % 3 ≠ 0 := fun h0 => hq3 ((Nat.prime_dvd_prime_iff_eq (by decide) hqp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
        by_contra hbad
        have h57 : q % 12 = 5 ∨ q % 12 = 7 := by omega
        exact not_dvd_sigma_of_mod12 hb0 heq hqp h57 hqs
      have hlt : m / q < m := Nat.div_lt_self (by omega) hqp.one_lt
      have hrest : m / q ∣ sigma 1 (b ^ 2) := dvd_trans (Nat.div_dvd_of_dvd hqd) hm
      have hrm := ih (m / q) hlt hrest
      have hmul : m = q * (m / q) := (Nat.mul_div_cancel' hqd).symm
      rw [hmul, Nat.mul_mod]
      rcases hq_mod with h | h <;> rcases hrm with r | r <;> rw [h, r] <;> decide

private lemma sigVal_mod12 {p : ℕ} (hp : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) :
    ∀ e : ℕ, sigVal p e % 12 = (1 + e * (p % 12 + 1)) % 12
  | 0 => by simp [sigVal]
  | e + 1 => by
    have ih := sigVal_mod12 hp e
    have hp2 : p ^ 2 % 12 = 1 := by
      rw [Nat.pow_mod]
      rcases hp with h | h | h | h <;> rw [h]
    simp only [sigVal]
    have hstep : (sigVal p e * p ^ 2 + p + 1) % 12 =
        ((sigVal p e % 12) * (p ^ 2 % 12) + p % 12 + 1) % 12 := by
      rw [Nat.add_mod, Nat.add_mod (sigVal p e * p ^ 2), Nat.mul_mod]
      simp [Nat.add_mod]
    rw [hstep, ih, hp2]
    rcases hp with h | h | h | h <;> rw [h] <;> omega

private lemma dvd_sigma_pow_of_prime {b p : ℕ} (hb0 : b ≠ 0) (hp : p.Prime) :
    sigVal p (b.factorization p) ∣ sigma 1 (b ^ 2) := by
  let a := b.factorization p
  let m := b / p ^ a
  have hbm : b = p ^ a * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd b p)).symm
  have hpnd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hb0
  have hcop2 : Nat.Coprime (p ^ (2 * a)) (m ^ 2) := by
    convert (Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hpnd)).pow 2 2 using 1; ring
  have hbsq : b ^ 2 = p ^ (2 * a) * m ^ 2 := by rw [hbm]; ring
  rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop2, sigma_prime_pow_eq_sigVal hp]
  exact dvd_mul_right _ _

private lemma exp_mod12_rules {b p : ℕ} (hb0 : b ≠ 0) (hodd : Odd b) (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2))
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hp : p.Prime) (hp5 : 5 ≤ p) (hpd : p ∣ b) :
    (p % 12 = 1 → 5 ≤ b.factorization p) ∧
    (p % 12 = 5 → b.factorization p % 2 = 0 ∧ 2 ≤ b.factorization p) ∧
    (p % 12 = 7 → b.factorization p % 3 = 0 ∧ 3 ≤ b.factorization p) := by
  have he1 : 1 ≤ b.factorization p := (hp.dvd_iff_one_le_factorization hb0).mp hpd
  have hmod_p : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
    have ho : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have hn3 : p % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hd
      omega
    omega
  have hsd := dvd_sigma_mod12 hb0 hodd hs3 heq (sigVal p (b.factorization p))
    (dvd_sigma_pow_of_prime hb0 hp)
  rw [sigVal_mod12 hmod_p] at hsd
  refine ⟨?_, ?_, ?_⟩
  · intro h1; rw [h1] at hsd; omega
  · intro h5; rw [h5] at hsd; omega
  · intro h7; rw [h7] at hsd; omega

private def isComp235 (n : ℕ) : Bool :=
  (2 < n && n % 2 == 0) || (3 < n && n % 3 == 0) || (5 < n && n % 5 == 0)

private lemma isComp235_sound {n : ℕ} (h : isComp235 n = true) : ¬ n.Prime := by
  intro hp
  simp only [isComp235, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with (⟨h2, hm2⟩ | ⟨h3, hm3⟩) | ⟨h5, hm5⟩
  · have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero hm2); omega
  · have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero hm3); omega
  · have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero hm5); omega

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

private def isCompSmall (n : ℕ) : Bool :=
  smallPrimes.any (fun d => d < n && n % d == 0)

private lemma isCompSmall_sound {n : ℕ} (h : isCompSmall n = true) : ¬ n.Prime := by
  intro hp
  simp only [isCompSmall, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨d, hd_mem, hlt, hm⟩ := h
  have hd_gt1 : 1 < d := by
    simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hd_mem
    rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hm
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

private def checkGap : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => decide (hi ≤ lo)
  | f + 1, lo, hi => if hi ≤ lo then true else isComp235 lo && checkGap f (lo + 1) hi

private lemma checkGap_sound : ∀ f lo hi : ℕ, checkGap f lo hi = true →
    ∀ n : ℕ, lo ≤ n → n < hi → ¬ n.Prime
  | 0, lo, hi, h, n, h1, h2 => by
    simp only [checkGap, decide_eq_true_eq] at h; omega
  | f + 1, lo, hi, h, n, h1, h2 => by
    simp only [checkGap] at h
    split at h
    · omega
    · simp only [Bool.and_eq_true] at h
      by_cases hne : n = lo
      · subst hne; exact isComp235_sound h.1
      · exact checkGap_sound f (lo + 1) hi h.2 n (by omega) h2

private def checkTreeRange (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => decide (hi ≤ lo) || f lo
  | d + 1, lo, hi =>
    if hi ≤ lo then true
    else checkTreeRange f d lo hi && checkTreeRange f d (lo + 2 ^ d) hi

private lemma checkTreeRange_sound (f : ℕ → Bool) :
    ∀ d lo hi : ℕ, checkTreeRange f d lo hi = true →
    ∀ n : ℕ, lo ≤ n → n < lo + 2 ^ d → n < hi → f n = true
  | 0, lo, hi, h, n, h1, h2, h3 => by
    have hn : n = lo := by omega
    subst hn
    simp only [checkTreeRange, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hle | hf
    · omega
    · exact hf
  | d + 1, lo, hi, h, n, h1, h2, h3 => by
    simp only [checkTreeRange] at h
    split at h
    · omega
    · simp only [Bool.and_eq_true] at h
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      by_cases hmid : n < lo + 2 ^ d
      · exact checkTreeRange_sound f d lo hi h.1 n h1 hmid h3
      · exact checkTreeRange_sound f d (lo + 2 ^ d) hi h.2 n (by omega) (by omega) h3

private def checkP4Range (Nl Dl Nh Dh p3 : ℕ) : Bool :=
  if 3 * Dl ≤ 2 * Nl then true
  else if 2 * Nh * (p3 + 2) < 3 * Dh * (p3 + 1) then true
  else if 3 * Dh ≤ 2 * Nh then false
  else
    let diffLo := 3 * Dl - 2 * Nl
    let k0 := (2 * Nl) / diffLo
    let kLo := if 3 * Dl * (k0 + 1) ^ 2 ≤ 2 * Nl * ((k0 + 1) ^ 2 + (k0 + 1) + 1) then k0 + 1 else k0
    let diffHi := 3 * Dh - 2 * Nh
    let kHi := (3 * Dh) / diffHi + 1
    decide (1 ≤ kLo) &&
    decide (3 * Dl * kLo ^ 2 ≤ 2 * Nl * (kLo ^ 2 + kLo + 1)) &&
    decide (2 ≤ kHi) &&
    decide (2 * Nh * kHi < 3 * Dh * (kHi - 1)) &&
    checkGap 20 (max (p3 + 1) (kLo + 1)) kHi

private lemma checkP4Range_sound {b B3 S3 p3 p4 e4 Nl Dl Nh Dh : ℕ}
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hB3_pos : 0 < B3) (hb2 : b ^ 2 = B3 * p4 ^ (2 * e4))
    (hsig : sigma 1 (b ^ 2) = S3 * sigma 1 (p4 ^ (2 * e4)))
    (hp4 : p4.Prime) (h34 : p3 < p4) (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1)
    (he4 : 1 ≤ e4) (hDl : 0 < Dl)
    (hL3 : Nl * B3 ≤ Dl * S3) (hU3 : Dh * S3 ≤ Nh * B3) (hDh : Dh ≤ B3)
    (hchk : checkP4Range Nl Dl Nh Dh p3 = true) : False := by
  have hp4_lt_pow : p4 < p4 ^ (2 * e4) := by
    have h2 : p4 < p4 ^ 2 := by nlinarith [hp4.two_le]
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right hp4.pos (by omega))
  have htriv4 : 1 * p4 ^ (2 * e4) ≤ 1 * sigma 1 (p4 ^ (2 * e4)) := by
    simpa only [one_mul] using self_le_sigma_one_h3 (pow_ne_zero _ hp4.ne_zero)
  unfold checkP4Range at hchk
  split at hchk
  · rename_i hbig
    have hL := mul_bound_step hL3 htriv4
    rw [mul_one, mul_one, ← hb2, ← hsig] at hL
    exact elim_lb_h3 hb0 heq hDl hL hbig
  · split at hchk
    · rename_i hgap
      have hp4_ge : p3 + 2 ≤ p4 := by omega
      have hU4 := sigma_pow_upper_of_ge (e := e4) hp4 (by omega : 2 ≤ p3 + 2) hp4_ge
      have hU := mul_bound_step hU3 hU4
      rw [← hb2, ← hsig] at hU
      have hDb : Dh * (p3 + 2 - 1) < b ^ 2 := by
        rw [hb2]
        have hlt4 : p3 + 2 - 1 < p4 ^ (2 * e4) := by omega
        exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hDh) (Nat.mul_lt_mul_of_pos_left hlt4 hB3_pos)
      rw [show p3 + 2 - 1 = p3 + 1 by omega] at hU hDb
      exact elim_ub_h3 hb0 heq hDb hU (by linarith only [hgap])
    · split at hchk
      · simp at hchk
      · dsimp only at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        obtain ⟨⟨⟨⟨_, hlo_ineq⟩, hkHi2⟩, hhi_ineq⟩, hgap_ok⟩ := hchk
        set diffLo := 3 * Dl - 2 * Nl
        set k0 := (2 * Nl) / diffLo
        set kLo := if 3 * Dl * (k0 + 1) ^ 2 ≤ 2 * Nl * ((k0 + 1) ^ 2 + (k0 + 1) + 1) then k0 + 1 else k0
        set diffHi := 3 * Dh - 2 * Nh
        set kHi := (3 * Dh) / diffHi + 1
        by_cases hle : p4 ≤ kLo
        · have hL4 := sigma_pow_lower1_of_le hp4 hle he4
          have hL := mul_bound_step hL3 hL4
          rw [← hb2, ← hsig] at hL
          have hDpos : 0 < Dl * kLo ^ 2 := Nat.mul_pos hDl (by positivity)
          exact elim_lb_h3 hb0 heq hDpos hL (by linarith only [hlo_ineq])
        · by_cases hge : kHi ≤ p4
          · have hU4 := sigma_pow_upper_of_ge (e := e4) hp4 hkHi2 hge
            have hU := mul_bound_step hU3 hU4
            rw [← hb2, ← hsig] at hU
            have hDb : Dh * (kHi - 1) < b ^ 2 := by
              rw [hb2]
              have hlt4 : kHi - 1 < p4 ^ (2 * e4) := by omega
              exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hDh)
                (Nat.mul_lt_mul_of_pos_left hlt4 hB3_pos)
            exact elim_ub_h3 hb0 heq hDb hU (by linarith only [hhi_ineq])
          · exact checkGap_sound 20 (max (p3 + 1) (kLo + 1)) kHi hgap_ok p4 (by omega) (by omega) hp4

private def checkP3Single (Lb2n Lb2d Ub2n Ub2d p2 p3 : ℕ) : Bool :=
  if p3 ≤ p2 then true
  else if isCompSmall p3 then true
  else
    let s2 := sigVal p3 1
    let d2 := p3 ^ 2
    let s4 := sigVal p3 2
    let d4 := p3 ^ 4
    if p3 % 12 == 1 || p3 % 12 == 5 || p3 % 12 == 7 || p3 % 7 == 2 || p3 % 7 == 4 then
      checkP4Range (Lb2n * s4) (Lb2d * d4) (Ub2n * p3) (Ub2d * (p3 - 1)) p3
    else
      checkP4Range (Lb2n * s2) (Lb2d * d2) (Ub2n * s2) (Ub2d * d2) p3 &&
      checkP4Range (Lb2n * s4) (Lb2d * d4) (Ub2n * p3) (Ub2d * (p3 - 1)) p3

private lemma checkP3Single_sound {b B2 S2 p2 p3 p4 e3 e4 Lb2n Lb2d Ub2n Ub2d : ℕ}
    (hb0 : b ≠ 0) (hodd : Odd b) (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2))
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hB2_pos : 0 < B2)
    (hb2 : b ^ 2 = B2 * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (b ^ 2) = S2 * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp2_37 : 37 ≤ p2)
    (h23 : p2 < p3) (h34 : p3 < p4) (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1)
    (h3d : p3 ∣ b) (he3_eq : e3 = b.factorization p3) (he4 : 1 ≤ e4)
    (hsq_uni : ∀ p : ℕ, p.Prime → p ∣ b → (p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ b)
    (hLb2d : 0 < Lb2d)
    (hL2 : Lb2n * B2 ≤ Lb2d * S2) (hU2 : Ub2d * S2 ≤ Ub2n * B2) (hUb2d : Ub2d ≤ B2)
    (hchk : checkP3Single Lb2n Lb2d Ub2n Ub2d p2 p3 = true) : False := by
  have he3_1 : 1 ≤ e3 := by rw [he3_eq]; exact (hp3.dvd_iff_one_le_factorization hb0).mp h3d
  have hB3_pos : 0 < B2 * p3 ^ (2 * e3) := Nat.mul_pos hB2_pos (pow_pos hp3.pos _)
  have hp3_le_pow : p3 - 1 ≤ p3 ^ (2 * e3) := by
    have : p3 ≤ p3 ^ (2 * e3) := by
      simpa only [pow_one] using Nat.pow_le_pow_right hp3.pos (by omega : 1 ≤ 2 * e3)
    omega
  unfold checkP3Single at hchk
  split at hchk
  · omega
  · split at hchk
    · rename_i hc; exact isCompSmall_sound hc hp3
    · dsimp only at hchk
      split at hchk
      · rename_i hmod
        have he3_2 : 2 ≤ e3 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hmod
          have hrules := exp_mod12_rules hb0 hodd hs3 heq hp3 (by omega) h3d
          rw [he3_eq]
          rcases hmod with (((h1 | h5) | h7) | h72) | h74
          · exact le_trans (by decide) (hrules.1 h1)
          · exact (hrules.2.1 h5).2
          · exact le_trans (by decide) (hrules.2.2 h7).2
          · exact (hp3.pow_dvd_iff_le_factorization hb0).mp (hsq_uni p3 hp3 h3d (Or.inr (Or.inl h72)))
          · exact (hp3.pow_dvd_iff_le_factorization hb0).mp (hsq_uni p3 hp3 h3d (Or.inr (Or.inr h74)))
        have hL3 := mul_bound_step hL2 (sigma_pow_mono_h3 hp3 he3_2)
        have hU3 := mul_bound_step hU2 (sigma_pow_upper_h3 (e := e3) hp3)
        have hD3 : Ub2d * (p3 - 1) ≤ B2 * p3 ^ (2 * e3) := Nat.mul_le_mul hUb2d hp3_le_pow
        exact checkP4Range_sound hb0 heq hB3_pos hb2 hsig hp4 h34 hp3_odd hp4_odd he4
          (Nat.mul_pos hLb2d (pow_pos hp3.pos 4)) hL3 hU3 hD3 hchk
      · simp only [Bool.and_eq_true] at hchk
        by_cases he3_one : e3 = 1
        · have hL3_1 : sigVal p3 1 * p3 ^ (2 * e3) ≤ p3 ^ 2 * sigma 1 (p3 ^ (2 * e3)) := by
            rw [he3_one, sigma_prime_pow_eq_sigVal hp3]; simp [mul_comm]
          have hU3_1 : p3 ^ 2 * sigma 1 (p3 ^ (2 * e3)) ≤ sigVal p3 1 * p3 ^ (2 * e3) := by
            rw [he3_one, sigma_prime_pow_eq_sigVal hp3]; simp [mul_comm]
          have hD3 : Ub2d * p3 ^ 2 ≤ B2 * p3 ^ (2 * e3) := by
            rw [he3_one]; exact Nat.mul_le_mul_right _ hUb2d
          exact checkP4Range_sound hb0 heq hB3_pos hb2 hsig hp4 h34 hp3_odd hp4_odd he4
            (Nat.mul_pos hLb2d (pow_pos hp3.pos 2)) (mul_bound_step hL2 hL3_1)
            (mul_bound_step hU2 hU3_1) hD3 hchk.1
        · have he3_2 : 2 ≤ e3 := by omega
          have hL3 := mul_bound_step hL2 (sigma_pow_mono_h3 hp3 he3_2)
          have hU3 := mul_bound_step hU2 (sigma_pow_upper_h3 (e := e3) hp3)
          have hD3 : Ub2d * (p3 - 1) ≤ B2 * p3 ^ (2 * e3) := Nat.mul_le_mul hUb2d hp3_le_pow
          exact checkP4Range_sound hb0 heq hB3_pos hb2 hsig hp4 h34 hp3_odd hp4_odd he4
            (Nat.mul_pos hLb2d (pow_pos hp3.pos 4)) hL3 hU3 hD3 hchk.2

private def checkP2Mode (Lb2n Lb2d Ub2n Ub2d p2 : ℕ) : Bool :=
  if 3 * Lb2d ≤ 2 * Lb2n then true
  else if 3 * Ub2d ≤ 2 * Ub2n then false
  else
    let diffLo := 3 * Lb2d - 2 * Lb2n
    let k0 := (2 * Lb2n) / diffLo
    let p3Lo := if 3 * Lb2d * (k0 + 1) ^ 2 ≤ 2 * Lb2n * ((k0 + 1) ^ 2 + (k0 + 1) + 1) then k0 + 1 else k0
    let diffHi := 3 * Ub2d - 2 * Ub2n
    let p3Hi := (4 * Ub2n) / diffHi + 4
    let lo := max (p2 + 1) (p3Lo + 1)
    decide (1 ≤ p3Lo) &&
    decide (3 * Lb2d * p3Lo ^ 2 ≤ 2 * Lb2n * (p3Lo ^ 2 + p3Lo + 1)) &&
    decide (2 ≤ p3Hi) &&
    decide (2 * Ub2n * p3Hi * (p3Hi + 2) < 3 * Ub2d * (p3Hi - 1) * (p3Hi + 1)) &&
    decide (p3Hi ≤ lo + 2 ^ 11) &&
    checkTreeRange (checkP3Single Lb2n Lb2d Ub2n Ub2d p2) 11 lo p3Hi

private lemma checkP2Mode_sound {b B2 S2 p2 p3 p4 e3 e4 Lb2n Lb2d Ub2n Ub2d : ℕ}
    (hb0 : b ≠ 0) (hodd : Odd b) (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2))
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hB2_pos : 0 < B2)
    (hb2 : b ^ 2 = B2 * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (b ^ 2) = S2 * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp2_37 : 37 ≤ p2)
    (h23 : p2 < p3) (h34 : p3 < p4) (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1)
    (h3d : p3 ∣ b) (he3_eq : e3 = b.factorization p3) (he4 : 1 ≤ e4)
    (hsq_uni : ∀ p : ℕ, p.Prime → p ∣ b → (p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ b)
    (hLb2d : 0 < Lb2d)
    (hL2 : Lb2n * B2 ≤ Lb2d * S2) (hU2 : Ub2d * S2 ≤ Ub2n * B2) (hUb2d : Ub2d ≤ B2)
    (hchk : checkP2Mode Lb2n Lb2d Ub2n Ub2d p2 = true) : False := by
  have he3_1 : 1 ≤ e3 := by rw [he3_eq]; exact (hp3.dvd_iff_one_le_factorization hb0).mp h3d
  have htriv3 : 1 * p3 ^ (2 * e3) ≤ 1 * sigma 1 (p3 ^ (2 * e3)) := by
    simpa only [one_mul] using self_le_sigma_one_h3 (pow_ne_zero _ hp3.ne_zero)
  have htriv4 : 1 * p4 ^ (2 * e4) ≤ 1 * sigma 1 (p4 ^ (2 * e4)) := by
    simpa only [one_mul] using self_le_sigma_one_h3 (pow_ne_zero _ hp4.ne_zero)
  unfold checkP2Mode at hchk
  split at hchk
  · rename_i hbig
    have hL := mul_bound_step (mul_bound_step hL2 htriv3) htriv4
    rw [mul_one, mul_one, mul_one, mul_one, ← hb2, ← hsig] at hL
    exact elim_lb_h3 hb0 heq hLb2d hL hbig
  · split at hchk
    · simp at hchk
    · dsimp only at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨⟨_, hlo_ineq⟩, hp3Hi2⟩, hhi_ineq⟩, hspan⟩, htree⟩ := hchk
      set diffLo := 3 * Lb2d - 2 * Lb2n
      set k0 := (2 * Lb2n) / diffLo
      set p3Lo := if 3 * Lb2d * (k0 + 1) ^ 2 ≤ 2 * Lb2n * ((k0 + 1) ^ 2 + (k0 + 1) + 1) then k0 + 1 else k0
      set diffHi := 3 * Ub2d - 2 * Ub2n
      set p3Hi := (4 * Ub2n) / diffHi + 4
      set lo := max (p2 + 1) (p3Lo + 1)
      by_cases hle : p3 ≤ p3Lo
      · have hL3 := sigma_pow_lower1_of_le hp3 hle he3_1
        have hL := mul_bound_step (mul_bound_step hL2 hL3) htriv4
        rw [mul_one, mul_one, ← hb2, ← hsig] at hL
        have hDpos : 0 < Lb2d * p3Lo ^ 2 := Nat.mul_pos hLb2d (by positivity)
        exact elim_lb_h3 hb0 heq hDpos hL (by linarith only [hlo_ineq])
      · by_cases hge : p3Hi ≤ p3
        · have hp4_ge : p3Hi + 2 ≤ p4 := by omega
          have hU3 := sigma_pow_upper_of_ge (e := e3) hp3 hp3Hi2 hge
          have hU4 := sigma_pow_upper_of_ge (e := e4) hp4 (by omega : 2 ≤ p3Hi + 2) hp4_ge
          have hU := mul_bound_step (mul_bound_step hU2 hU3) hU4
          rw [← hb2, ← hsig] at hU
          have hDb : Ub2d * (p3Hi - 1) * (p3Hi + 2 - 1) < b ^ 2 := by
            rw [hb2]
            have hle3 : p3Hi - 1 ≤ p3 ^ (2 * e3) := by
              have : p3 ≤ p3 ^ (2 * e3) := by
                simpa only [pow_one] using Nat.pow_le_pow_right hp3.pos (by omega : 1 ≤ 2 * e3)
              omega
            have hlt4 : p3Hi + 2 - 1 < p4 ^ (2 * e4) := by
              have h4sq : p4 < p4 ^ 2 := by nlinarith [hp4.two_le]
              have : p4 < p4 ^ (2 * e4) := lt_of_lt_of_le h4sq
                (Nat.pow_le_pow_right hp4.pos (by omega : 2 ≤ 2 * e4))
              omega
            have h12 : Ub2d * (p3Hi - 1) ≤ B2 * p3 ^ (2 * e3) := Nat.mul_le_mul hUb2d hle3
            have hB3_pos : 0 < B2 * p3 ^ (2 * e3) := Nat.mul_pos hB2_pos (pow_pos hp3.pos _)
            exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h12) (Nat.mul_lt_mul_of_pos_left hlt4 hB3_pos)
          rw [show p3Hi + 2 - 1 = p3Hi + 1 by omega] at hU hDb
          exact elim_ub_h3 hb0 heq hDb hU (by linarith only [hhi_ineq])
        · have hp3_ok := checkTreeRange_sound (checkP3Single Lb2n Lb2d Ub2n Ub2d p2) 11 lo p3Hi htree
            p3 (by omega) (by omega) (by omega)
          exact checkP3Single_sound hb0 hodd hs3 heq hB2_pos hb2 hsig hp3 hp4 hp2_37 h23 h34
            hp3_odd hp4_odd h3d he3_eq he4 hsq_uni hLb2d hL2 hU2 hUb2d hp3_ok

private def checkP2Single (Lb1n Lb1d Ub1n Ub1d p2 : ℕ) : Bool :=
  if isCompSmall p2 then true
  else if p2 % 12 == 1 then
    checkP2Mode (Lb1n * sigVal p2 4) (Lb1d * p2 ^ 8) (Ub1n * p2) (Ub1d * (p2 - 1)) p2
  else if p2 % 12 == 7 then
    checkP2Mode (Lb1n * sigVal p2 3) (Lb1d * p2 ^ 6) (Ub1n * p2) (Ub1d * (p2 - 1)) p2
  else if p2 % 12 == 5 then
    checkP2Mode (Lb1n * sigVal p2 2) (Lb1d * p2 ^ 4) (Ub1n * sigVal p2 2) (Ub1d * p2 ^ 4) p2 &&
    checkP2Mode (Lb1n * sigVal p2 4) (Lb1d * p2 ^ 8) (Ub1n * p2) (Ub1d * (p2 - 1)) p2
  else
    checkP2Mode (Lb1n * sigVal p2 1) (Lb1d * p2 ^ 2) (Ub1n * sigVal p2 1) (Ub1d * p2 ^ 2) p2 &&
    checkP2Mode (Lb1n * sigVal p2 2) (Lb1d * p2 ^ 4) (Ub1n * sigVal p2 2) (Ub1d * p2 ^ 4) p2 &&
    checkP2Mode (Lb1n * sigVal p2 3) (Lb1d * p2 ^ 6) (Ub1n * p2) (Ub1d * (p2 - 1)) p2

private def checkBranch (N5l D5l N5h D5h N7l D7l N7h D7h : ℕ) : Bool :=
  checkTreeRange (checkP2Single (N5l * N7l) (D5l * D7l) (N5h * N7h) (D5h * D7h)) 7 37 104

private lemma checkP2Single_sound {b B1 S1 p2 p3 p4 e2 e3 e4 Lb1n Lb1d Ub1n Ub1d : ℕ}
    (hb0 : b ≠ 0) (hodd : Odd b) (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2))
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hB1_pos : 0 < B1)
    (hb2 : b ^ 2 = B1 * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (b ^ 2) = S1 * sigma 1 (p2 ^ (2 * e2)) * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp2_37 : 37 ≤ p2)
    (h23 : p2 < p3) (h34 : p3 < p4) (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1)
    (h2d : p2 ∣ b) (h3d : p3 ∣ b)
    (he2_eq : e2 = b.factorization p2) (he3_eq : e3 = b.factorization p3) (he4 : 1 ≤ e4)
    (hsq_uni : ∀ p : ℕ, p.Prime → p ∣ b → (p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ b)
    (hLb1d : 0 < Lb1d)
    (hL1 : Lb1n * B1 ≤ Lb1d * S1) (hU1 : Ub1d * S1 ≤ Ub1n * B1) (hUb1d : Ub1d ≤ B1)
    (hchk : checkP2Single Lb1n Lb1d Ub1n Ub1d p2 = true) : False := by
  have he2_1 : 1 ≤ e2 := by rw [he2_eq]; exact (hp2.dvd_iff_one_le_factorization hb0).mp h2d
  have hB2_pos : 0 < B1 * p2 ^ (2 * e2) := Nat.mul_pos hB1_pos (pow_pos hp2.pos _)
  have hp2_le_pow : p2 - 1 ≤ p2 ^ (2 * e2) := by
    have : p2 ≤ p2 ^ (2 * e2) := by
      simpa only [pow_one] using Nat.pow_le_pow_right hp2.pos (by omega : 1 ≤ 2 * e2)
    omega
  have hrules := exp_mod12_rules hb0 hodd hs3 heq hp2 (by omega) h2d
  unfold checkP2Single at hchk
  split at hchk
  · rename_i hc; exact isCompSmall_sound hc hp2
  · split at hchk
    · rename_i hm1
      have h1 : p2 % 12 = 1 := by simpa using hm1
      have he2_4 : 4 ≤ e2 := by rw [he2_eq]; have := hrules.1 h1; omega
      exact checkP2Mode_sound hb0 hodd hs3 heq hB2_pos hb2 hsig hp3 hp4 hp2_37 h23 h34
        hp3_odd hp4_odd h3d he3_eq he4 hsq_uni (Nat.mul_pos hLb1d (pow_pos hp2.pos 8))
        (mul_bound_step hL1 (sigma_pow_mono_h3 hp2 he2_4))
        (mul_bound_step hU1 (sigma_pow_upper_h3 (e := e2) hp2))
        (Nat.mul_le_mul hUb1d hp2_le_pow) hchk
    · split at hchk
      · rename_i hm7
        have h7 : p2 % 12 = 7 := by simpa using hm7
        have he2_3 : 3 ≤ e2 := by rw [he2_eq]; exact (hrules.2.2 h7).2
        exact checkP2Mode_sound hb0 hodd hs3 heq hB2_pos hb2 hsig hp3 hp4 hp2_37 h23 h34
          hp3_odd hp4_odd h3d he3_eq he4 hsq_uni (Nat.mul_pos hLb1d (pow_pos hp2.pos 6))
          (mul_bound_step hL1 (sigma_pow_mono_h3 hp2 he2_3))
          (mul_bound_step hU1 (sigma_pow_upper_h3 (e := e2) hp2))
          (Nat.mul_le_mul hUb1d hp2_le_pow) hchk
      · split at hchk
        · rename_i hm5
          have h5 : p2 % 12 = 5 := by simpa using hm5
          have he2_even : e2 % 2 = 0 ∧ 2 ≤ e2 := by rw [he2_eq]; exact hrules.2.1 h5
          simp only [Bool.and_eq_true] at hchk
          by_cases he2_2 : e2 = 2
          · have hL2' : sigVal p2 2 * p2 ^ (2 * e2) ≤ p2 ^ 4 * sigma 1 (p2 ^ (2 * e2)) := by
              rw [he2_2, sigma_prime_pow_eq_sigVal hp2]; simp [mul_comm]
            have hU2' : p2 ^ 4 * sigma 1 (p2 ^ (2 * e2)) ≤ sigVal p2 2 * p2 ^ (2 * e2) := by
              rw [he2_2, sigma_prime_pow_eq_sigVal hp2]; simp [mul_comm]
            have hD2 : Ub1d * p2 ^ 4 ≤ B1 * p2 ^ (2 * e2) := by
              rw [he2_2]; exact Nat.mul_le_mul_right _ hUb1d
            exact checkP2Mode_sound hb0 hodd hs3 heq hB2_pos hb2 hsig hp3 hp4 hp2_37 h23 h34
              hp3_odd hp4_odd h3d he3_eq he4 hsq_uni (Nat.mul_pos hLb1d (pow_pos hp2.pos 4))
              (mul_bound_step hL1 hL2') (mul_bound_step hU1 hU2') hD2 hchk.1
          · have he2_4 : 4 ≤ e2 := by omega
            exact checkP2Mode_sound hb0 hodd hs3 heq hB2_pos hb2 hsig hp3 hp4 hp2_37 h23 h34
              hp3_odd hp4_odd h3d he3_eq he4 hsq_uni (Nat.mul_pos hLb1d (pow_pos hp2.pos 8))
              (mul_bound_step hL1 (sigma_pow_mono_h3 hp2 he2_4))
              (mul_bound_step hU1 (sigma_pow_upper_h3 (e := e2) hp2))
              (Nat.mul_le_mul hUb1d hp2_le_pow) hchk.2
        · simp only [Bool.and_eq_true] at hchk
          by_cases he2_one : e2 = 1
          · have hL2' : sigVal p2 1 * p2 ^ (2 * e2) ≤ p2 ^ 2 * sigma 1 (p2 ^ (2 * e2)) := by
              rw [he2_one, sigma_prime_pow_eq_sigVal hp2]; simp [mul_comm]
            have hU2' : p2 ^ 2 * sigma 1 (p2 ^ (2 * e2)) ≤ sigVal p2 1 * p2 ^ (2 * e2) := by
              rw [he2_one, sigma_prime_pow_eq_sigVal hp2]; simp [mul_comm]
            have hD2 : Ub1d * p2 ^ 2 ≤ B1 * p2 ^ (2 * e2) := by
              rw [he2_one]; exact Nat.mul_le_mul_right _ hUb1d
            exact checkP2Mode_sound hb0 hodd hs3 heq hB2_pos hb2 hsig hp3 hp4 hp2_37 h23 h34
              hp3_odd hp4_odd h3d he3_eq he4 hsq_uni (Nat.mul_pos hLb1d (pow_pos hp2.pos 2))
              (mul_bound_step hL1 hL2') (mul_bound_step hU1 hU2') hD2 hchk.1.1
          · by_cases he2_2 : e2 = 2
            · have hL2' : sigVal p2 2 * p2 ^ (2 * e2) ≤ p2 ^ 4 * sigma 1 (p2 ^ (2 * e2)) := by
                rw [he2_2, sigma_prime_pow_eq_sigVal hp2]; simp [mul_comm]
              have hU2' : p2 ^ 4 * sigma 1 (p2 ^ (2 * e2)) ≤ sigVal p2 2 * p2 ^ (2 * e2) := by
                rw [he2_2, sigma_prime_pow_eq_sigVal hp2]; simp [mul_comm]
              have hD2 : Ub1d * p2 ^ 4 ≤ B1 * p2 ^ (2 * e2) := by
                rw [he2_2]; exact Nat.mul_le_mul_right _ hUb1d
              exact checkP2Mode_sound hb0 hodd hs3 heq hB2_pos hb2 hsig hp3 hp4 hp2_37 h23 h34
                hp3_odd hp4_odd h3d he3_eq he4 hsq_uni (Nat.mul_pos hLb1d (pow_pos hp2.pos 4))
                (mul_bound_step hL1 hL2') (mul_bound_step hU1 hU2') hD2 hchk.1.2
            · have he2_3 : 3 ≤ e2 := by omega
              exact checkP2Mode_sound hb0 hodd hs3 heq hB2_pos hb2 hsig hp3 hp4 hp2_37 h23 h34
                hp3_odd hp4_odd h3d he3_eq he4 hsq_uni (Nat.mul_pos hLb1d (pow_pos hp2.pos 6))
                (mul_bound_step hL1 (sigma_pow_mono_h3 hp2 he2_3))
                (mul_bound_step hU1 (sigma_pow_upper_h3 (e := e2) hp2))
                (Nat.mul_le_mul hUb1d hp2_le_pow) hchk.2

private lemma checkBranch_sound {b p2 p3 p4 e5 e7 e2 e3 e4 N5l D5l N5h D5h N7l D7l N7h D7h : ℕ}
    (hb0 : b ≠ 0) (hodd : Odd b) (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2))
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb2 : b ^ 2 = 5 ^ (2 * e5) * 7 ^ (2 * e7) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4))
    (hsig : sigma 1 (b ^ 2) = sigma 1 (5 ^ (2 * e5)) * sigma 1 (7 ^ (2 * e7)) *
      sigma 1 (p2 ^ (2 * e2)) * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)))
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp2_lo : 37 ≤ p2) (hp2_hi : p2 ≤ 103)
    (h23 : p2 < p3) (h34 : p3 < p4) (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1)
    (h2d : p2 ∣ b) (h3d : p3 ∣ b)
    (he2_eq : e2 = b.factorization p2) (he3_eq : e3 = b.factorization p3) (he4 : 1 ≤ e4)
    (hsq_uni : ∀ p : ℕ, p.Prime → p ∣ b → (p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ b)
    (hD5l : 0 < D5l) (hD7l : 0 < D7l)
    (hL5 : N5l * 5 ^ (2 * e5) ≤ D5l * sigma 1 (5 ^ (2 * e5)))
    (hU5 : D5h * sigma 1 (5 ^ (2 * e5)) ≤ N5h * 5 ^ (2 * e5)) (hD5h : D5h ≤ 5 ^ (2 * e5))
    (hL7 : N7l * 7 ^ (2 * e7) ≤ D7l * sigma 1 (7 ^ (2 * e7)))
    (hU7 : D7h * sigma 1 (7 ^ (2 * e7)) ≤ N7h * 7 ^ (2 * e7)) (hD7h : D7h ≤ 7 ^ (2 * e7))
    (hbr : checkBranch N5l D5l N5h D5h N7l D7l N7h D7h = true) : False := by
  have hp2_ok := checkTreeRange_sound
    (checkP2Single (N5l * N7l) (D5l * D7l) (N5h * N7h) (D5h * D7h)) 7 37 104 hbr
    p2 hp2_lo (by omega) (by omega)
  exact checkP2Single_sound hb0 hodd hs3 heq (by positivity) hb2 hsig hp2 hp3 hp4 hp2_lo
    h23 h34 hp3_odd hp4_odd h2d h3d he2_eq he3_eq he4 hsq_uni (Nat.mul_pos hD5l hD7l)
    (mul_bound_step hL5 hL7) (mul_bound_step hU5 hU7) (Nat.mul_le_mul hD5h hD7h) hp2_ok

private lemma br_e5_2 :
    checkBranch (sigVal 5 2) (5 ^ 4) (sigVal 5 2) (5 ^ 4) (sigVal 7 6) (7 ^ 12) 7 6 = true := by
  decide

private lemma br_e5_6_e7_6 :
    checkBranch (sigVal 5 6) (5 ^ 12) (sigVal 5 6) (5 ^ 12)
      (sigVal 7 6) (7 ^ 12) (sigVal 7 6) (7 ^ 12) = true := by
  decide

private lemma br_e5_6_e7_9 :
    checkBranch (sigVal 5 6) (5 ^ 12) (sigVal 5 6) (5 ^ 12)
      (sigVal 7 9) (7 ^ 18) 7 6 = true := by
  decide

private lemma br_e5_8_e7_6 :
    checkBranch (sigVal 5 8) (5 ^ 16) 5 4 (sigVal 7 6) (7 ^ 12) (sigVal 7 6) (7 ^ 12) = true := by
  decide

private lemma br_e5_8_e7_9 :
    checkBranch (sigVal 5 8) (5 ^ 16) 5 4 (sigVal 7 9) (7 ^ 18) 7 6 = true := by
  decide

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro b hodd hb3 h25 h49 h11 hc5 ⟨p_bd, hp_bd, hpd_bd, hbd_lo, hbd_hi⟩ hsq_uni
    _ _ hs3 _ hs7 hs19 _ hs67 hs307 _ heq_raw
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb5 : 5 ∣ b := dvd_trans (by decide) h25
  have hb7 : 7 ∣ b := dvd_trans (by decide) h49
  have h2sig : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 := by
    have hge := self_le_sigma_one_h3 (pow_ne_zero 2 hb0)
    have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb_pos
    omega
  set L := b.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 5 := by rw [Finset.length_sort, hc5]
  have hnd : L.Nodup := b.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := b.primeFactors.pairwise_sort (· ≤ ·)
  have hmem : ∀ x ∈ L, x.Prime ∧ 5 ≤ x ∧ x % 2 = 1 ∧ x ∣ b := fun x hx => by
    have hx' : x ∈ b.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp hx
    have hpx := Nat.prime_of_mem_primeFactors hx'
    have hdx := Nat.dvd_of_mem_primeFactors hx'
    have hxo : x % 2 = 1 := by
      rcases hpx.eq_two_or_odd with rfl | ho
      · exact absurd hdx (fun h2 => Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2))
      · exact ho
    have h5x : 5 ≤ x := by
      have := hpx.two_le
      by_contra hlt5
      have hx3 : x = 3 := by omega
      rw [hx3] at hdx
      exact hb3 hdx
    exact ⟨hpx, h5x, hxo, hdx⟩
  rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd hsorted hmem <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  obtain ⟨hp0, h0_5, _, _⟩ := hmem p0 (by simp)
  obtain ⟨hp1, _, h1o, _⟩ := hmem p1 (by simp)
  obtain ⟨hp2, _, h2o, h2d⟩ := hmem p2 (by simp)
  obtain ⟨hp3, _, h3o, h3d⟩ := hmem p3 (by simp)
  obtain ⟨hp4, _, h4o, h4d⟩ := hmem p4 (by simp)
  have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
    (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
  have h12 : p1 < p2 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp hsorted).2).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
      (List.nodup_cons.mp hnd).2).2).2).1 (by simp [h]))
  have hpf : b.primeFactors = {p0, p1, p2, p3, p4} := by
    rw [← b.primeFactors.sort_toFinset (· ≤ ·)]; change L.toFinset = _; rw [hL]; ext x; simp
  have hp0_eq : p0 = 5 := by
    have hm : 5 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hb5, hb0⟩
    rw [hpf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h | h <;> omega
  subst hp0_eq
  have hp1_eq : p1 = 7 := by
    have hm : 7 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hb7, hb0⟩
    rw [hpf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h | h <;> omega
  subst hp1_eq
  set e5 := b.factorization 5
  set e7 := b.factorization 7
  set e2 := b.factorization p2
  set e3 := b.factorization p3
  set e4 := b.factorization p4
  have he5_2 : 2 ≤ e5 := (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h25
  have he7_2 : 2 ≤ e7 := (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hb0).mp h49
  have he2_1 : 1 ≤ e2 := (hp2.dvd_iff_one_le_factorization hb0).mp h2d
  have he3_1 : 1 ≤ e3 := (hp3.dvd_iff_one_le_factorization hb0).mp h3d
  have he4_1 : 1 ≤ e4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have hb_eq : b = 5 ^ e5 * 7 ^ e7 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
    have hfac := Nat.prod_factorization_pow_eq_self hb0
    have hprod : b.factorization.prod (fun x k => x ^ k) =
        5 ^ e5 * 7 ^ e7 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      rw [Finsupp.prod, Nat.support_factorization, hpf,
        Finset.prod_insert (by simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne,
          (h01.trans (h12.trans (h23.trans h34))).ne]),
        Finset.prod_insert (by simp [h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne]),
        Finset.prod_insert (by simp [h23.ne, (h23.trans h34).ne]),
        Finset.prod_insert (by simp [h34.ne]), Finset.prod_singleton]
      ring
    exact hfac.symm.trans hprod
  have hb2 : b ^ 2 = 5 ^ (2 * e5) * 7 ^ (2 * e7) * p2 ^ (2 * e2) * p3 ^ (2 * e3) * p4 ^ (2 * e4) := by
    rw [hb_eq]; ring
  have hcop : ∀ {a c : ℕ}, a.Prime → c.Prime → a < c → ∀ x y, Nat.Coprime (a ^ x) (c ^ y) :=
    fun ha hc hlt x y => ((Nat.coprime_primes ha hc).mpr hlt.ne).pow x y
  have hsig : sigma 1 (b ^ 2) =
      sigma 1 (5 ^ (2 * e5)) * sigma 1 (7 ^ (2 * e7)) *
      sigma 1 (p2 ^ (2 * e2)) * sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)) := by
    have c1 : Nat.Coprime (5 ^ (2 * e5)) (7 ^ (2 * e7)) := hcop hp0 hp1 h01 _ _
    have c2 : Nat.Coprime (5 ^ (2 * e5) * 7 ^ (2 * e7)) (p2 ^ (2 * e2)) :=
      Nat.Coprime.mul_left (hcop hp0 hp2 (h01.trans h12) _ _) (hcop hp1 hp2 h12 _ _)
    have c3 : Nat.Coprime (5 ^ (2 * e5) * 7 ^ (2 * e7) * p2 ^ (2 * e2)) (p3 ^ (2 * e3)) :=
      Nat.Coprime.mul_left
        (Nat.Coprime.mul_left (hcop hp0 hp3 (h01.trans (h12.trans h23)) _ _)
          (hcop hp1 hp3 (h12.trans h23) _ _))
        (hcop hp2 hp3 h23 _ _)
    have c4 : Nat.Coprime (5 ^ (2 * e5) * 7 ^ (2 * e7) * p2 ^ (2 * e2) * p3 ^ (2 * e3))
        (p4 ^ (2 * e4)) :=
      Nat.Coprime.mul_left
        (Nat.Coprime.mul_left
          (Nat.Coprime.mul_left (hcop hp0 hp4 (h01.trans (h12.trans (h23.trans h34))) _ _)
            (hcop hp1 hp4 (h12.trans (h23.trans h34)) _ _))
          (hcop hp2 hp4 (h23.trans h34) _ _))
        (hcop hp3 hp4 h34 _ _)
    rw [hb2, isMultiplicative_sigma.map_mul_of_coprime c4,
      isMultiplicative_sigma.map_mul_of_coprime c3,
      isMultiplicative_sigma.map_mul_of_coprime c2,
      isMultiplicative_sigma.map_mul_of_coprime c1]
  have hp2_hi : p2 ≤ 103 := by
    have hm := Nat.mem_primeFactors.mpr ⟨hp_bd, hpd_bd, hb0⟩
    rw [hpf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> omega
  have hp2_lo : 37 ≤ p2 := by
    by_contra hlt37
    have hp2_ne11 : p2 ≠ 11 := by rintro rfl; exact h11 h2d
    have hp2_le31 : p2 ≤ 31 := by
      by_contra hgt31
      have : p2 = 33 ∨ p2 = 35 := by omega
      rcases this with rfl | rfl <;> norm_num at hp2
    have he2_2 : 2 ≤ e2 := by
      have hp2_cases : p2 = 13 ∨ p2 = 17 ∨ p2 = 19 ∨ p2 = 23 ∨ p2 = 29 ∨ p2 = 31 := by
        by_contra hbad
        have : p2 = 9 ∨ p2 = 15 ∨ p2 = 21 ∨ p2 = 25 ∨ p2 = 27 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp2
      have hrules := exp_mod12_rules hb0 hodd hs3 h2sig hp2 (by omega) h2d
      rcases hp2_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact le_trans (by decide) (hrules.1 (by decide))
      · exact (hrules.2.1 (by decide)).2
      · exact le_trans (by decide) (hrules.2.2 (by decide)).2
      · exact (hp2.pow_dvd_iff_le_factorization hb0).mp (hsq_uni 23 hp2 h2d (Or.inr (Or.inl (by decide))))
      · exact (hrules.2.1 (by decide)).2
      · exact le_trans (by decide) (hrules.2.2 (by decide)).2
    have hL5 := sigma_pow_mono_h3 hp0 he5_2
    have hL7 := sigma_pow_mono_h3 hp1 he7_2
    have hL2 := sigma_pow_lower2_of_le hp2 hp2_le31 he2_2
    have hL3 : 1 * p3 ^ (2 * e3) ≤ 1 * sigma 1 (p3 ^ (2 * e3)) := by
      simpa only [one_mul] using self_le_sigma_one_h3 (pow_ne_zero _ hp3.ne_zero)
    have hL4 : 1 * p4 ^ (2 * e4) ≤ 1 * sigma 1 (p4 ^ (2 * e4)) := by
      simpa only [one_mul] using self_le_sigma_one_h3 (pow_ne_zero _ hp4.ne_zero)
    have hL := mul_bound_step (mul_bound_step (mul_bound_step (mul_bound_step hL5 hL7) hL2) hL3) hL4
    rw [← hb2, ← hsig] at hL
    exact elim_lb_h3 hb0 h2sig (by decide) hL (by decide)
  have he5_even : e5 % 2 = 0 := ((exp_mod12_rules hb0 hodd hs3 h2sig hp0 (by decide) hb5).2.1 (by decide)).1
  have he5_ne4 : e5 ≠ 4 := by
    intro h4
    have hd : sigVal 5 4 ∣ sigma 1 (b ^ 2) := by rw [← h4]; exact dvd_sigma_pow_of_prime hb0 hp0
    exact hs19 (dvd_trans (by decide : 19 ∣ sigVal 5 4) hd)
  have he7_div3 : e7 % 3 = 0 := ((exp_mod12_rules hb0 hodd hs3 h2sig hp1 (by decide) hb7).2.2 (by decide)).1
  have he7_ne3 : e7 ≠ 3 := by
    intro h3
    have hd : sigVal 7 3 ∣ sigma 1 (b ^ 2) := by rw [← h3]; exact dvd_sigma_pow_of_prime hb0 hp1
    have hs29 := not_dvd_sigma_of_mod12 hb0 h2sig (by decide : Nat.Prime 29) (Or.inl (by decide))
    exact hs29 (dvd_trans (by decide : 29 ∣ sigVal 7 3) hd)
  have he5_cases : e5 = 2 ∨ e5 = 6 ∨ 8 ≤ e5 := by omega
  have he7_cases : e7 = 6 ∨ 9 ≤ e7 := by omega
  have h5_le_pow : 4 ≤ 5 ^ (2 * e5) := by
    have : 5 ^ 4 ≤ 5 ^ (2 * e5) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h7_le_pow : 6 ≤ 7 ^ (2 * e7) := by
    have : 7 ^ 4 ≤ 7 ^ (2 * e7) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rcases he5_cases with he5_eq2 | he5_eq6 | he5_ge8
  · have he7_6 : 6 ≤ e7 := by omega
    have hL5 : sigVal 5 2 * 5 ^ (2 * e5) ≤ 5 ^ 4 * sigma 1 (5 ^ (2 * e5)) := by
      rw [he5_eq2, sigma_prime_pow_eq_sigVal hp0]; simp [mul_comm]
    have hU5 : 5 ^ 4 * sigma 1 (5 ^ (2 * e5)) ≤ sigVal 5 2 * 5 ^ (2 * e5) := by
      rw [he5_eq2, sigma_prime_pow_eq_sigVal hp0]; simp [mul_comm]
    have hD5 : 5 ^ 4 ≤ 5 ^ (2 * e5) := by rw [he5_eq2]
    exact checkBranch_sound hb0 hodd hs3 h2sig hb2 hsig hp2 hp3 hp4 hp2_lo hp2_hi h23 h34
      h3o h4o h2d h3d rfl rfl he4_1 hsq_uni (by decide) (by decide)
      hL5 hU5 hD5 (sigma_pow_mono_h3 hp1 he7_6) (sigma_pow_upper_h3 hp1) h7_le_pow br_e5_2
  · have hL5 : sigVal 5 6 * 5 ^ (2 * e5) ≤ 5 ^ 12 * sigma 1 (5 ^ (2 * e5)) := by
      rw [he5_eq6, sigma_prime_pow_eq_sigVal hp0]; simp [mul_comm]
    have hU5 : 5 ^ 12 * sigma 1 (5 ^ (2 * e5)) ≤ sigVal 5 6 * 5 ^ (2 * e5) := by
      rw [he5_eq6, sigma_prime_pow_eq_sigVal hp0]; simp [mul_comm]
    have hD5 : 5 ^ 12 ≤ 5 ^ (2 * e5) := by rw [he5_eq6]
    rcases he7_cases with he7_eq6 | he7_ge9
    · have hL7 : sigVal 7 6 * 7 ^ (2 * e7) ≤ 7 ^ 12 * sigma 1 (7 ^ (2 * e7)) := by
        rw [he7_eq6, sigma_prime_pow_eq_sigVal hp1]; simp [mul_comm]
      have hU7 : 7 ^ 12 * sigma 1 (7 ^ (2 * e7)) ≤ sigVal 7 6 * 7 ^ (2 * e7) := by
        rw [he7_eq6, sigma_prime_pow_eq_sigVal hp1]; simp [mul_comm]
      have hD7 : 7 ^ 12 ≤ 7 ^ (2 * e7) := by rw [he7_eq6]
      exact checkBranch_sound hb0 hodd hs3 h2sig hb2 hsig hp2 hp3 hp4 hp2_lo hp2_hi h23 h34
        h3o h4o h2d h3d rfl rfl he4_1 hsq_uni (by decide) (by decide)
        hL5 hU5 hD5 hL7 hU7 hD7 br_e5_6_e7_6
    · exact checkBranch_sound hb0 hodd hs3 h2sig hb2 hsig hp2 hp3 hp4 hp2_lo hp2_hi h23 h34
        h3o h4o h2d h3d rfl rfl he4_1 hsq_uni (by decide) (by decide)
        hL5 hU5 hD5 (sigma_pow_mono_h3 hp1 he7_ge9) (sigma_pow_upper_h3 hp1) h7_le_pow br_e5_6_e7_9
  · rcases he7_cases with he7_eq6 | he7_ge9
    · have hL7 : sigVal 7 6 * 7 ^ (2 * e7) ≤ 7 ^ 12 * sigma 1 (7 ^ (2 * e7)) := by
        rw [he7_eq6, sigma_prime_pow_eq_sigVal hp1]; simp [mul_comm]
      have hU7 : 7 ^ 12 * sigma 1 (7 ^ (2 * e7)) ≤ sigVal 7 6 * 7 ^ (2 * e7) := by
        rw [he7_eq6, sigma_prime_pow_eq_sigVal hp1]; simp [mul_comm]
      have hD7 : 7 ^ 12 ≤ 7 ^ (2 * e7) := by rw [he7_eq6]
      exact checkBranch_sound hb0 hodd hs3 h2sig hb2 hsig hp2 hp3 hp4 hp2_lo hp2_hi h23 h34
        h3o h4o h2d h3d rfl rfl he4_1 hsq_uni (by decide) (by decide)
        (sigma_pow_mono_h3 hp0 he5_ge8) (sigma_pow_upper_h3 hp0) h5_le_pow
        hL7 hU7 hD7 br_e5_8_e7_6
    · exact checkBranch_sound hb0 hodd hs3 h2sig hb2 hsig hp2 hp3 hp4 hp2_lo hp2_hi h23 h34
        h3o h4o h2d h3d rfl rfl he4_1 hsq_uni (by decide) (by decide)
        (sigma_pow_mono_h3 hp0 he5_ge8) (sigma_pow_upper_h3 hp0) h5_le_pow
        (sigma_pow_mono_h3 hp1 he7_ge9) (sigma_pow_upper_h3 hp1) h7_le_pow br_e5_8_e7_9
