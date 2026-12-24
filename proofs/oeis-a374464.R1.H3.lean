import OMAReductions.R_oeis_a374464_R1

open Polynomial
open scoped ArithmeticFunction.sigma

namespace OMA.A374464H3

private lemma self_le_two_pow_pred : ∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ (n - 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · norm_num
    · have ih' := ih (by omega)
      have hle : n + 1 ≤ 2 * n := by omega
      have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        simp [pow_succ, mul_comm]
      calc
        n + 1 ≤ 2 * n := hle
        _ ≤ 2 * 2 ^ (n - 1) := Nat.mul_le_mul_left 2 ih'
        _ = 2 ^ n := hpow

private lemma le_two_pow_sub_two : ∀ n : ℕ, 5 ≤ n → n ≤ 2 ^ (n - 2) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hpow : 2 ^ (n + 1 - 2) = 2 * 2 ^ (n - 2) := by
      have he : n + 1 - 2 = (n - 2) + 1 := by omega
      rw [he, pow_succ]
      ring
    rw [hpow]
    calc
      n + 1 ≤ 2 * n := by omega
      _ ≤ 2 * 2 ^ (n - 2) := Nat.mul_le_mul_left 2 ih

private lemma add_two_le_two_pow : ∀ n : ℕ, 2 ≤ n → n + 2 ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by
      rw [pow_succ]
      ring
    rw [hpow]
    calc
      n + 1 + 2 ≤ 2 * (n + 2) := by omega
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih

private lemma prime_pow_le_two_pow_totient {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    p ^ k ≤ 2 ^ Nat.totient (p ^ k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [pow_one, Nat.totient_prime hp]
      exact self_le_two_pow_pred p hp.pos
    · have ih' := ih hkpos
      have hphi : Nat.totient (p ^ (k + 1)) = p * Nat.totient (p ^ k) := by
        have h1 := Nat.totient_prime_pow_succ hp k
        have h2 := Nat.totient_prime_pow hp hkpos
        have hpow : p ^ k = p * p ^ (k - 1) := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          simp [pow_succ, mul_comm]
        rw [h1, h2, hpow]
        ring
      have hphi_pos : 1 ≤ Nat.totient (p ^ k) :=
        Nat.totient_pos.mpr (pow_pos hp.pos k)
      calc
        p ^ (k + 1) = p * p ^ k := by rw [pow_succ']
        _ ≤ p * 2 ^ Nat.totient (p ^ k) := Nat.mul_le_mul_left p ih'
        _ ≤ 2 ^ (p - 1) * 2 ^ Nat.totient (p ^ k) :=
          Nat.mul_le_mul_right _ (self_le_two_pow_pred p hp.pos)
        _ ≤ 2 ^ ((p - 1) * Nat.totient (p ^ k)) * 2 ^ Nat.totient (p ^ k) := by
          apply Nat.mul_le_mul_right
          apply Nat.pow_le_pow_right (by norm_num)
          simpa using Nat.mul_le_mul_left (p - 1) hphi_pos
        _ = 2 ^ (p * Nat.totient (p ^ k)) := by
          rw [← pow_add]
          congr 1
          let T := Nat.totient (p ^ k)
          have hp1 : p = (p - 1) + 1 := by
            have := hp.pos
            omega
          change (p - 1) * T + T = p * T
          calc
            (p - 1) * T + T = (p - 1) * T + 1 * T := by rw [one_mul]
            _ = ((p - 1) + 1) * T := by rw [Nat.add_mul, one_mul]
            _ = p * T := congrArg (fun z => z * T) hp1.symm
        _ = 2 ^ Nat.totient (p ^ (k + 1)) := by rw [hphi]

private lemma odd_prime_pow_le_two_pow_totient_pred {p e : ℕ} (hp : p.Prime)
    (hpodd : Odd p) (he : 1 ≤ e) (hne3 : p ^ e ≠ 3) :
    p ^ e ≤ 2 ^ (Nat.totient (p ^ e) - 1) := by
  have hp3 : 3 ≤ p := by
    have hp2 := hp.two_le
    have hpne2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpodd
      exact (by decide : ¬ Odd 2) hpodd
    have hp2 := hp.two_le
    omega
  rcases (by omega : e = 1 ∨ 2 ≤ e) with rfl | he2
  · simp only [pow_one] at hne3 ⊢
    have hp5 : 5 ≤ p := by
      have hpne2 : p ≠ 2 := by
        intro h2
        rw [h2] at hpodd
        exact (by decide : ¬ Odd 2) hpodd
      have hpne4 : p ≠ 4 := by
        intro h4
        rw [h4] at hp
        have h24 : 2 ∣ 4 := by norm_num
        have heq : 4 = 2 := (hp.dvd_iff_eq (by norm_num : (2 : ℕ) ≠ 1)).1 h24
        norm_num at heq
      have hp2 := hp.two_le
      omega
    have hle := le_two_pow_sub_two p hp5
    have hphi : Nat.totient p = p - 1 := Nat.totient_prime hp
    rw [hphi]
    have hsub : p - 1 - 1 = p - 2 := by omega
    rw [hsub]
    exact hle
  · induction e, he2 using Nat.le_induction with
    | base =>
      have hphi : Nat.totient (p ^ 2) = p * (p - 1) := by
        simpa using Nat.totient_prime_pow_succ hp 1
      rw [hphi]
      by_cases hp3eq : p = 3
      · subst p
        norm_num
      · have hp5 : 5 ≤ p := by
          have hpne2 : p ≠ 2 := by
            intro h2
            rw [h2] at hpodd
            exact (by decide : ¬ Odd 2) hpodd
          have hpne4 : p ≠ 4 := by
            intro h4
            rw [h4] at hp
            have h24 : 2 ∣ 4 := by norm_num
            have heq : 4 = 2 := (hp.dvd_iff_eq (by norm_num : (2 : ℕ) ≠ 1)).1 h24
            norm_num at heq
          have hp2 := hp.two_le
          omega
        have hle := le_two_pow_sub_two p hp5
        calc
          p ^ 2 = p * p := by ring
          _ ≤ 2 ^ (p - 2) * 2 ^ (p - 2) := Nat.mul_le_mul hle hle
          _ = 2 ^ (2 * (p - 2)) := by
            rw [← pow_add]
            congr 1
            omega
          _ ≤ 2 ^ (p * (p - 1) - 1) := by
            apply Nat.pow_le_pow_right (by norm_num)
            have hprod : 4 * p ≤ p * (p - 1) := by
              calc
                4 * p = p * 4 := by ring
                _ ≤ p * (p - 1) := Nat.mul_le_mul_left p (by omega)
            omega
    | succ e he2 ih =>
      have hphi : Nat.totient (p ^ (e + 1)) = p * Nat.totient (p ^ e) := by
        have h1 := Nat.totient_prime_pow_succ hp e
        have h2 := Nat.totient_prime_pow hp (by omega : 0 < e)
        have hpow : p ^ e = p * p ^ (e - 1) := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
          simp [pow_succ, mul_comm]
        rw [h1, h2, hpow]
        ring
      have hphi_pos : 1 ≤ Nat.totient (p ^ e) :=
        Nat.totient_pos.mpr (pow_pos hp.pos e)
      have hp_le_exp : p ≤ 2 ^ ((p - 1) * Nat.totient (p ^ e)) := by
        calc
          p ≤ 2 ^ (p - 1) := self_le_two_pow_pred p hp.pos
          _ ≤ 2 ^ ((p - 1) * Nat.totient (p ^ e)) := by
            apply Nat.pow_le_pow_right (by norm_num)
            simpa using Nat.mul_le_mul_left (p - 1) hphi_pos
      have hne_e : p ^ e ≠ 3 := by
        have hp3 : 3 ≤ p := by
          have hpne2 : p ≠ 2 := by
            intro h2
            rw [h2] at hpodd
            exact (by decide : ¬ Odd 2) hpodd
          have hp2 := hp.two_le
          omega
        have h9 : 9 ≤ p ^ e := by
          calc
            9 = 3 ^ 2 := by norm_num
            _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
            _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he2
        omega
      calc
        p ^ (e + 1) = p * p ^ e := by rw [pow_succ']
        _ ≤ p * 2 ^ (Nat.totient (p ^ e) - 1) :=
          Nat.mul_le_mul_left p (ih (by omega) hne_e)
        _ ≤ 2 ^ ((p - 1) * Nat.totient (p ^ e)) *
              2 ^ (Nat.totient (p ^ e) - 1) :=
          Nat.mul_le_mul_right _ hp_le_exp
        _ = 2 ^ (((p - 1) * Nat.totient (p ^ e)) +
              (Nat.totient (p ^ e) - 1)) := by rw [← pow_add]
        _ = 2 ^ (p * Nat.totient (p ^ e) - 1) := by
          congr 1
          let t := Nat.totient (p ^ e)
          have ht1 : 1 ≤ t := hphi_pos
          have hsucc : (p - 1) * t + (t - 1) + 1 = p * t := by
            have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
            have ht1' : t = (t - 1) + 1 := (Nat.sub_add_cancel ht1).symm
            calc
              (p - 1) * t + (t - 1) + 1 = (p - 1) * t + t := by omega
              _ = ((p - 1) + 1) * t := by rw [Nat.add_mul, one_mul]
              _ = p * t := by rw [← hp1]
          have hpt : 0 < p * t :=
            Nat.mul_pos hp.pos (Nat.totient_pos.mpr (pow_pos hp.pos e))
          have hsub : (p * t - 1) + 1 = p * t :=
            Nat.sub_add_cancel (Nat.succ_le_of_lt hpt)
          exact Nat.succ.inj (hsucc.trans hsub.symm)
        _ = 2 ^ (Nat.totient (p ^ (e + 1)) - 1) := by rw [hphi]

private lemma odd_le_two_pow_totient_pred : ∀ n : ℕ, Odd n → 5 ≤ n →
    n ≤ 2 ^ (Nat.totient n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnodd hn5
    have hnd : ¬ 2 ∣ n := by
      have hne : ¬ Even n := (Nat.not_even_iff_odd).2 hnodd
      simpa [even_iff_two_dvd] using hne
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    obtain ⟨e, m, hpm, hnm⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.one_lt.ne'
    have hpodd : Odd p := by
      apply hp.odd_of_ne_two
      intro h2
      subst p
      exact hnd hpn
    have he : 1 ≤ e := by
      by_contra h
      have he0 : e = 0 := by omega
      rw [he0, pow_zero, one_mul] at hnm
      exact hpm (hnm ▸ hpn)
    have hmpos : 0 < m := by
      by_contra h
      have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hnm
      omega
    have hmd : m ∣ n := ⟨p ^ e, by rw [hnm, mul_comm]⟩
    have hm_not_even : ¬ Even m := by
      intro hev
      have h2m : 2 ∣ m := even_iff_two_dvd.1 hev
      exact hnd (h2m.trans hmd)
    have hmodd : Odd m := (Nat.not_even_iff_odd).1 hm_not_even
    have hcop : Nat.Coprime (p ^ e) m :=
      (hp.coprime_pow_of_not_dvd hpm).symm
    have hphi_n : Nat.totient n = Nat.totient (p ^ e) * Nat.totient m := by
      rw [hnm, Nat.totient_mul hcop]
    have hpe_ge2 : 2 ≤ p ^ e :=
      le_trans hp.two_le (Nat.le_self_pow (by omega : e ≠ 0) p)
    have hmlt : m < n := by
      calc
        m = 1 * m := by rw [one_mul]
        _ < p ^ e * m := Nat.mul_lt_mul_of_pos_right (by omega) hmpos
        _ = n := by rw [hnm]
    have hpe_odd : Odd (p ^ e) := hpodd.pow
    by_cases hm1 : m = 1
    · have hn_eq : n = p ^ e := by rw [hnm, hm1, mul_one]
      have hne3 : p ^ e ≠ 3 := by
        rw [← hn_eq]
        omega
      have hbound := odd_prime_pow_le_two_pow_totient_pred hp hpodd he hne3
      have hphi_eq : Nat.totient n = Nat.totient (p ^ e) := by
        rw [hphi_n, hm1, Nat.totient_one, mul_one]
      simpa [hn_eq, hphi_eq] using hbound
    · by_cases hm3 : m = 3
      · have hp_ne3 : p ≠ 3 := by
          intro h3
          subst p
          exact hpm (by rw [hm3])
        have hp5 : 5 ≤ p := by
          have hpne2 : p ≠ 2 := by
            intro h2
            subst p
            exact (Nat.not_odd_iff_even.mpr (by decide : Even 2)) hpodd
          have hpne4 : p ≠ 4 := by
            intro h4
            rw [h4] at hp
            have h24 : 2 ∣ 4 := by norm_num
            have heq : 4 = 2 := (hp.dvd_iff_eq (by norm_num : (2 : ℕ) ≠ 1)).1 h24
            norm_num at heq
          have hp2 := hp.two_le
          omega
        have hpe_ne3 : p ^ e ≠ 3 := by
          intro h3
          have hpd : p ∣ p ^ e := by
            have he' : e = (e - 1) + 1 := by omega
            rw [he', pow_succ]
            simpa [mul_comm] using dvd_mul_left p (p ^ (e - 1))
          have hpd3 : p ∣ 3 := h3 ▸ hpd
          exact hp_ne3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 hpd3)
        have hpe_bound :=
          odd_prime_pow_le_two_pow_totient_pred hp hpodd he hpe_ne3
        have hphi_pe : Nat.totient (p ^ e) = p ^ (e - 1) * (p - 1) :=
          Nat.totient_prime_pow hp he
        have ha4 : 4 ≤ Nat.totient (p ^ e) := by
          rw [hphi_pe]
          have hpow1 : 1 ≤ p ^ (e - 1) := Nat.one_le_pow _ _ hp.pos
          calc
            4 ≤ p - 1 := by omega
            _ = 1 * (p - 1) := by ring
            _ ≤ p ^ (e - 1) * (p - 1) := Nat.mul_le_mul_right _ hpow1
        have h3le : 3 ≤ 2 ^ (Nat.totient (p ^ e) - 1) := by
          calc
            3 ≤ 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (Nat.totient (p ^ e) - 1) := by
              apply Nat.pow_le_pow_right (by norm_num)
              omega
        have hn_bound : n ≤ 2 ^ (2 * Nat.totient (p ^ e) - 1) := by
          rw [hnm, hm3]
          calc
            p ^ e * 3 = 3 * p ^ e := by ring
            _ ≤ 2 ^ (Nat.totient (p ^ e) - 1) *
                  2 ^ (Nat.totient (p ^ e) - 1) :=
              Nat.mul_le_mul h3le hpe_bound
            _ = 2 ^ (2 * (Nat.totient (p ^ e) - 1)) := by
              rw [← pow_add]
              congr 1
              omega
            _ ≤ 2 ^ (2 * Nat.totient (p ^ e) - 1) := by
              apply Nat.pow_le_pow_right (by norm_num)
              omega
        have hphi_eq : Nat.totient n = 2 * Nat.totient (p ^ e) := by
          rw [hphi_n, hm3, Nat.totient_prime Nat.prime_three]
          ring
        rw [hphi_eq]
        exact hn_bound
      · have hm5 : 5 ≤ m := by
          have hmod := Nat.odd_iff.mp hmodd
          omega
        have hm_bound := ih m hmlt hmodd hm5
        have hb2 : 2 ≤ Nat.totient m := by
          have hev := Nat.totient_even (by omega : 2 < m)
          have hpos := Nat.totient_pos.mpr hmpos
          rcases hev with ⟨t, ht⟩
          omega
        have h3le : 3 ≤ 2 ^ Nat.totient m := by
          calc
            3 ≤ 2 ^ 2 := by norm_num
            _ ≤ 2 ^ Nat.totient m := Nat.pow_le_pow_right (by norm_num) hb2
        by_cases hpe3 : p ^ e = 3
        · have hphi_eq : Nat.totient n = 2 * Nat.totient m := by
            rw [hphi_n, hpe3, Nat.totient_prime Nat.prime_three]
          rw [hphi_eq, hnm, hpe3]
          calc
            3 * m = m * 3 := by ring
            _ ≤ 2 ^ (Nat.totient m - 1) * 2 ^ Nat.totient m :=
              Nat.mul_le_mul hm_bound h3le
            _ = 2 ^ (2 * Nat.totient m - 1) := by
              rw [← pow_add]
              congr 1
              omega
        · have hpe_bound :=
            odd_prime_pow_le_two_pow_totient_pred hp hpodd he hpe3
          have ha2 : 2 ≤ Nat.totient (p ^ e) := by
            have hgt2 : 2 < p ^ e := by
              have hne2 : p ^ e ≠ 2 := by
                intro h2
                rw [h2] at hpe_odd
                exact (by decide : ¬ Odd 2) hpe_odd
              omega
            obtain ⟨t, ht⟩ := Nat.totient_even hgt2
            have hpos := Nat.totient_pos.mpr (pow_pos hp.pos e)
            omega
          have hbound : p ^ e * m ≤
              2 ^ (Nat.totient (p ^ e) * Nat.totient m - 1) := by
            calc
              p ^ e * m ≤ 2 ^ (Nat.totient (p ^ e) - 1) *
                    2 ^ (Nat.totient m - 1) :=
                Nat.mul_le_mul hpe_bound hm_bound
              _ = 2 ^ ((Nat.totient (p ^ e) - 1) +
                    (Nat.totient m - 1)) := by rw [← pow_add]
              _ ≤ 2 ^ (Nat.totient (p ^ e) * Nat.totient m - 1) := by
                apply Nat.pow_le_pow_right (by norm_num)
                have hab : Nat.totient (p ^ e) + Nat.totient m ≤
                    Nat.totient (p ^ e) * Nat.totient m := by
                  nlinarith
                omega
          rw [hphi_n, hnm]
          exact hbound

private lemma even_le_two_pow_totient {n : ℕ} (hn2 : 2 ∣ n) (hn4 : 4 ≤ n)
    (hn6 : n ≠ 6) : n ≤ 2 ^ Nat.totient n := by
  obtain ⟨e, m, h2m, hnm⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 2 (by norm_num)
  have he : 1 ≤ e := by
    by_contra h
    have he0 : e = 0 := by omega
    rw [he0, pow_zero, one_mul] at hnm
    exact h2m (hnm ▸ hn2)
  have hmpos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hnm
    omega
  have hmodd : Odd m := by
    have hne : ¬ Even m := by
      intro hev
      exact h2m (even_iff_two_dvd.1 hev)
    exact (Nat.not_even_iff_odd).1 hne
  have hcop : Nat.Coprime (2 ^ e) m :=
    (Nat.prime_two.coprime_pow_of_not_dvd h2m).symm
  have hphi_n : Nat.totient n = Nat.totient (2 ^ e) * Nat.totient m := by
    rw [hnm, Nat.totient_mul hcop]
  have hphi2 : Nat.totient (2 ^ e) = 2 ^ (e - 1) := by
    have h := Nat.totient_prime_pow Nat.prime_two he
    simpa using h
  by_cases hm1 : m = 1
  · have hn_eq : n = 2 ^ e := by rw [hnm, hm1, mul_one]
    have he2 : 2 ≤ e := by
      rw [hn_eq] at hn4
      by_contra h
      have he01 : e = 0 ∨ e = 1 := by omega
      rcases he01 with rfl | rfl <;> norm_num at hn4
    have hphi_eq : Nat.totient n = 2 ^ (e - 1) := by
      rw [hphi_n, hm1, Nat.totient_one, mul_one, hphi2]
    rw [hphi_eq, hn_eq]
    have hle : e ≤ 2 ^ (e - 1) := self_le_two_pow_pred e (by omega)
    exact Nat.pow_le_pow_right (by norm_num) hle
  · by_cases hm3 : m = 3
    · have hn_eq : n = 2 ^ e * 3 := by rw [hnm, hm3]
      have he2 : 2 ≤ e := by
        by_contra h
        have he01 : e = 0 ∨ e = 1 := by omega
        rcases he01 with rfl | rfl
        · norm_num [hn_eq] at hn4
        · apply hn6
          rw [hn_eq]
          norm_num
      have hphi_eq : Nat.totient n = 2 ^ e := by
        rw [hphi_n, hm3, hphi2, Nat.totient_prime Nat.prime_three]
        conv_rhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
      rw [hphi_eq, hn_eq]
      have hle : e + 2 ≤ 2 ^ e := add_two_le_two_pow e he2
      have hpow : 2 ^ (e + 2) = 4 * 2 ^ e := by
        rw [pow_add]
        norm_num
        ring
      calc
        2 ^ e * 3 = 3 * 2 ^ e := by ring
        _ ≤ 4 * 2 ^ e := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 ^ (e + 2) := hpow.symm
        _ ≤ 2 ^ (2 ^ e) := Nat.pow_le_pow_right (by norm_num) hle
    · have hm5 : 5 ≤ m := by
        have hmod := Nat.odd_iff.mp hmodd
        omega
      have hm_bound := odd_le_two_pow_totient_pred m hmodd hm5
      have hb2 : 2 ≤ Nat.totient m := by
        have hev := Nat.totient_even (by omega : 2 < m)
        have hpos := Nat.totient_pos.mpr hmpos
        rcases hev with ⟨t, ht⟩
        omega
      by_cases he1 : e = 1
      · have hphi_eq : Nat.totient n = Nat.totient m := by
          rw [hphi_n, hphi2, he1]
          norm_num
        rw [hphi_eq, hnm, he1]
        norm_num
        calc
          2 * m ≤ 2 * 2 ^ (Nat.totient m - 1) := Nat.mul_le_mul_left 2 hm_bound
          _ = 2 ^ Nat.totient m := by
            have hb : Nat.totient m = (Nat.totient m - 1) + 1 := by omega
            conv_rhs => rw [hb, pow_succ]
            ring
      · have he2 : 2 ≤ e := by omega
        have ha2 : 2 ≤ Nat.totient (2 ^ e) := by
          rw [hphi2]
          calc
            2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2e_le : 2 ^ e ≤ 2 ^ Nat.totient (2 ^ e) := by
          rw [hphi2]
          have hle : e ≤ 2 ^ (e - 1) := self_le_two_pow_pred e (by omega)
          exact Nat.pow_le_pow_right (by norm_num) hle
        have hbound : 2 ^ e * m ≤
            2 ^ (Nat.totient (2 ^ e) * Nat.totient m) := by
          calc
            2 ^ e * m ≤ 2 ^ Nat.totient (2 ^ e) *
                  2 ^ (Nat.totient m - 1) :=
              Nat.mul_le_mul h2e_le hm_bound
            _ = 2 ^ (Nat.totient (2 ^ e) + (Nat.totient m - 1)) := by
              rw [← pow_add]
            _ ≤ 2 ^ (Nat.totient (2 ^ e) * Nat.totient m) := by
              apply Nat.pow_le_pow_right (by norm_num)
              have hab : Nat.totient (2 ^ e) + Nat.totient m ≤
                  Nat.totient (2 ^ e) * Nat.totient m := by
                nlinarith
              omega
        rw [hphi_n, hnm]
        exact hbound

private lemma nat_le_two_pow_totient {n : ℕ} (hn : 3 ≤ n) (hn6 : n ≠ 6) :
    n ≤ 2 ^ Nat.totient n := by
  by_cases hodd : Odd n
  · by_cases hn3 : n = 3
    · subst n
      rw [Nat.totient_prime Nat.prime_three]
      norm_num
    · have hn5 : 5 ≤ n := by
        have hmod := Nat.odd_iff.mp hodd
        omega
      have h := odd_le_two_pow_totient_pred n hodd hn5
      have hpos : 0 < Nat.totient n := Nat.totient_pos.mpr (by omega)
      calc
        n ≤ 2 ^ (Nat.totient n - 1) := h
        _ ≤ 2 ^ Nat.totient n := Nat.pow_le_pow_right (by norm_num) (by omega)
  · have heven : Even n := (Nat.not_odd_iff_even).1 hodd
    have hn2 : 2 ∣ n := even_iff_two_dvd.1 heven
    have hn4 : 4 ≤ n := by
      rcases heven with ⟨t, ht⟩
      omega
    exact even_le_two_pow_totient hn2 hn4 hn6

private lemma P_lemma (a : ℤ) (ha : 2 ≤ |a|) (m q : ℕ) (hm : 0 < m) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqm : q ∣ m) (hqd : (q : ℤ) ∣ eval a (cyclotomic m ℤ)) :
    (∀ t, t.Prime → t ∣ m → t ≤ q) ∧ ¬ ((q : ℤ) ^ 2 ∣ eval a (cyclotomic m ℤ)) := by
  haveI := Fact.mk hq
  obtain ⟨s, m', hm'q, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.one_lt.ne'
  have hm'0 : m' ≠ 0 := by grind
  haveI : NeZero (m' : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm'q⟩
  have hroot : IsRoot (cyclotomic (q ^ s * m') (ZMod q)) (a : ZMod q) := by
    rw [IsRoot.def, ← hmeq]
    have := cyclotomic.eval_apply a m (Int.castRingHom (ZMod q))
    simp only [eq_intCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
  have hprim : IsPrimitiveRoot (a : ZMod q) m' :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have ha0 : (a : ZMod q) ≠ 0 := hprim.ne_zero hm'0
  have hdvd : m' ∣ q - 1 := by grind [hprim.eq_orderOf, ZMod.orderOf_dvd_card_sub_one]
  have hm'le : m' ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  refine ⟨fun t ht htm => ?_, ?_⟩
  · rw [hmeq] at htm
    rcases (Nat.Prime.dvd_mul ht).1 htm with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h; omega
  · have hs : s ≠ 0 := by
      rintro rfl; simp at hmeq; exact hm'q (hmeq ▸ hqm)
    have hmd : m = (q ^ (s - 1) * m') * q := by
      rw [hmeq]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [pow_succ]; ring
    have hdpos : 0 < q ^ (s - 1) * m' := by
      have := hq.pos; positivity
    have hb1 : (q : ℤ) ∣ a ^ (q ^ (s - 1) * m') - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    obtain ⟨c, hc⟩ := hb1
    have hbne : a ^ (q ^ (s - 1) * m') - 1 ≠ 0 := by
      intro h0
      have h2 : |a ^ (q ^ (s - 1) * m')| = |a| ^ (q ^ (s - 1) * m') := abs_pow _ _
      have h3 : (2:ℤ) ≤ |a| ^ (q ^ (s - 1) * m') :=
        le_trans ha (le_self_pow₀ (by linarith) hdpos.ne')
      rw [show a ^ (q ^ (s - 1) * m') = 1 by linarith] at h2
      simp at h2; linarith
    have hdiv : (a ^ (q ^ (s - 1) * m') - 1) * eval a (cyclotomic m ℤ) ∣
        (a ^ (q ^ (s - 1) * m')) ^ q - 1 := by
      have hmem : q ^ (s - 1) * m' ∈ m.properDivisors := by
        rw [Nat.mem_properDivisors]; refine ⟨⟨q, hmd⟩, ?_⟩
        rw [hmd]; have := hq.two_le
        nlinarith
      have := eval_dvd (x := a) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
      rw [← pow_mul, ← hmd]
      simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using this
    have hS : eval a (cyclotomic m ℤ) ∣ ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
      have hgeom : (a ^ (q ^ (s - 1) * m')) ^ q - 1 = (a ^ (q ^ (s - 1) * m') - 1) *
          ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
        rw [← geom_sum_mul]; ring
      rw [hgeom] at hdiv
      exact (mul_dvd_mul_iff_left hbne).1 hdiv
    have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 c (hq.odd_of_ne_two hq2)
    simp only [one_pow, mul_one] at key
    rw [show (1:ℤ) + q * c = a ^ (q ^ (s - 1) * m') by linarith] at key
    intro hsq
    have h3 : (q:ℤ) ^ 2 ∣ (q : ℤ) := by
      have := (dvd_sub (hsq.trans hS) key)
      simpa using this
    have h4 : q ^ 2 ∣ q := by exact_mod_cast h3
    have := Nat.le_of_dvd hq.pos h4
    have := hq.two_le
    nlinarith

private lemma eq_two_pow_of_two_dvd_cyclotomic {q n : ℕ} (hqodd : Odd q)
    (hn1 : 1 < n) (h2N : 2 ∣ ((cyclotomic n ℤ).eval (q : ℤ)).natAbs) :
    ∃ k : ℕ, n = 2 ^ k := by
  let ev : ℤ → ℤ := fun x => (cyclotomic n ℤ).eval x
  have hE2 : (2 : ℤ) ∣ ev (q : ℤ) := by
    simpa [ev] using Int.natCast_dvd.2 h2N
  have hevalmod : (ev (q : ℤ) : ZMod 2) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hE2
  have hqmod : (q : ZMod 2) = 1 := by
    obtain ⟨t, rfl⟩ := hqodd
    have h2 : (2 : ZMod 2) = 0 := by decide
    push_cast
    rw [h2, zero_mul, zero_add]
  have hmapq : (cyclotomic n (ZMod 2)).eval (q : ZMod 2) =
      (ev (q : ℤ) : ZMod 2) := by
    have h := Polynomial.eval_intCast_map (Int.castRingHom (ZMod 2))
      (cyclotomic n ℤ) (q : ℤ)
    rw [Polynomial.map_cyclotomic_int] at h
    simpa [ev] using h
  have hmap1 : (cyclotomic n (ZMod 2)).eval (1 : ZMod 2) =
      (ev (1 : ℤ) : ZMod 2) := by
    have h := Polynomial.eval_intCast_map (Int.castRingHom (ZMod 2))
      (cyclotomic n ℤ) (1 : ℤ)
    rw [Polynomial.map_cyclotomic_int] at h
    simpa [ev] using h
  have heval1mod : (ev (1 : ℤ) : ZMod 2) = 0 := by
    have h1 : (ev (q : ℤ) : ZMod 2) =
        (ev (1 : ℤ) : ZMod 2) := by
      calc
        (ev (q : ℤ) : ZMod 2) =
            (cyclotomic n (ZMod 2)).eval (q : ZMod 2) := hmapq.symm
        _ = (cyclotomic n (ZMod 2)).eval 1 := by rw [hqmod]
        _ = (ev (1 : ℤ) : ZMod 2) := hmap1
    rw [← h1]
    exact hevalmod
  by_cases hpp : IsPrimePow n
  · rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hkpos, hpk⟩ := hpp
    obtain ⟨k', hksucc⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hn_eq : n = p ^ (k' + 1) := by rw [← hpk, hksucc]
    have heval1 : ev (1 : ℤ) = (p : ℤ) := by
      dsimp [ev]
      rw [hn_eq]
      haveI : Fact p.Prime := ⟨hp⟩
      exact eval_one_cyclotomic_prime_pow (R := ℤ) k'
    have hpmod : (p : ZMod 2) = 0 := by
      rw [heval1] at heval1mod
      simpa using heval1mod
    have h2dvd : 2 ∣ p := (ZMod.natCast_eq_zero_iff p 2).1 hpmod
    have hp2 : p = 2 := by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2dvd
      omega
    exact ⟨k' + 1, by rw [hn_eq, hp2]⟩
  · have heval1 : ev (1 : ℤ) = 1 := by
      dsimp [ev]
      apply eval_one_cyclotomic_not_prime_pow
      intro p hp k hpk
      apply hpp
      rw [isPrimePow_nat_iff]
      have hkpos : 0 < k := by
        by_contra hk0
        have hkz : k = 0 := by omega
        rw [hkz, pow_zero] at hpk
        omega
      exact ⟨p, k, hp, hkpos, hpk⟩
    rw [heval1] at heval1mod
    norm_num at heval1mod

private lemma not_four_dvd_of_two_dvd_cyclotomic {q n : ℕ} (hqodd : Odd q)
    (hn3 : 3 ≤ n) (h2N : 2 ∣ ((cyclotomic n ℤ).eval (q : ℤ)).natAbs) :
    ¬ 4 ∣ ((cyclotomic n ℤ).eval (q : ℤ)).natAbs := by
  obtain ⟨k, hnk⟩ :=
    eq_two_pow_of_two_dvd_cyclotomic hqodd (by omega : 1 < n) h2N
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk : k = 0 ∨ k = 1 := by omega
    rw [hnk] at hn3
    rcases hk with rfl | rfl <;> norm_num at hn3
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hj1 : 1 ≤ j := by omega
  subst n
  have hq4sq : ((q : ZMod 4) ^ 2) = 1 := by
    obtain ⟨t, rfl⟩ := hqodd
    have h4 : (4 : ZMod 4) = 0 := by decide
    push_cast
    calc
      (2 * (t : ZMod 4) + 1) ^ 2 =
          1 + 4 * (t : ZMod 4) ^ 2 + 4 * (t : ZMod 4) := by ring
      _ = 1 := by simp [h4]
  have hpow : ((q : ZMod 4) ^ (2 ^ j)) = 1 := by
    have h2j : 2 ^ j = 2 * 2 ^ (j - 1) := by
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      simp [pow_succ, mul_comm]
    rw [h2j, pow_mul, hq4sq, one_pow]
  have hcyc4 : (cyclotomic (2 ^ (j + 1)) (ZMod 4)).eval (q : ZMod 4) = 2 := by
    rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two (n := j)]
    simp [Finset.sum_range_succ, hpow]
    decide
  let E : ℤ := (cyclotomic (2 ^ (j + 1)) ℤ).eval (q : ℤ)
  have hmap4 : (cyclotomic (2 ^ (j + 1)) (ZMod 4)).eval (q : ZMod 4) =
      (E : ZMod 4) := by
    have h := Polynomial.eval_intCast_map (Int.castRingHom (ZMod 4))
      (cyclotomic (2 ^ (j + 1)) ℤ) (q : ℤ)
    rw [Polynomial.map_cyclotomic_int] at h
    simpa [E] using h
  have hEcast : (E : ZMod 4) = 2 := by
    rw [← hmap4, hcyc4]
  intro h4N
  have h4E : (4 : ℤ) ∣ E := by
    have := Int.natCast_dvd.2 h4N
    simpa [E] using this
  have hzero : (E : ZMod 4) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd E 4).2 h4E
  rw [hEcast] at hzero
  exact (by decide : (2 : ZMod 4) ≠ 0) hzero

private lemma exists_prime_dvd_cyclotomic_not_dvd {q n : ℕ} (hq : q.Prime)
    (hqodd : Odd q) (hn3 : 3 ≤ n) :
    ∃ r : ℕ, r.Prime ∧ ¬ r ∣ n ∧
      r ∣ ((cyclotomic n ℤ).eval (q : ℤ)).natAbs := by
  have hq3 : 3 ≤ q := by
    have hqne2 : q ≠ 2 := by
      intro h2
      subst q
      exact (Nat.not_odd_iff_even.mpr (by decide : Even 2)) hqodd
    have := hq.two_le
    omega
  let N := ((cyclotomic n ℤ).eval (q : ℤ)).natAbs
  have hNgt : n < N := by
    by_cases hn6 : n = 6
    · subst n
      have hcyc6 : (cyclotomic 6 ℤ).eval (q : ℤ) = (q : ℤ) ^ 2 - (q : ℤ) + 1 := by
        rw [cyclotomic_six]
        simp
      have hq3z : (3 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq3
      have hcast : ((q ^ 2 - q + 1 : ℕ) : ℤ) =
          (q : ℤ) ^ 2 - (q : ℤ) + 1 := by
        have hqle : q ≤ q ^ 2 := by nlinarith
        rw [Nat.cast_add, Nat.cast_sub hqle, Nat.cast_pow]
        norm_num
      have hval : N = q ^ 2 - q + 1 := by
        dsimp [N]
        rw [hcyc6]
        exact Int.natAbs_eq_iff.mpr (Or.inl hcast.symm)
      have h6z : (6 : ℤ) < (q : ℤ) ^ 2 - (q : ℤ) + 1 := by nlinarith
      have h6nat : 6 < q ^ 2 - q + 1 := by
        rw [← hcast] at h6z
        exact_mod_cast h6z
      rw [hval]
      exact h6nat
    · have hle : n ≤ 2 ^ Nat.totient n := nat_le_two_pow_totient hn3 hn6
      have hqsub : 2 ≤ q - 1 := by omega
      have hpow_le : 2 ^ Nat.totient n ≤ (q - 1) ^ Nat.totient n :=
        Nat.pow_le_pow_left hqsub _
      have hlow : (q - 1) ^ Nat.totient n < N := by
        dsimp [N]
        exact sub_one_pow_totient_lt_natAbs_cyclotomic_eval (n := n) (q := q)
          (by omega) (by omega)
      exact lt_of_le_of_lt (hle.trans hpow_le) hlow
  have hN0 : N ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  by_contra hcon
  have hAll : ∀ r, r.Prime → r ∣ N → r ∣ n := by
    intro r hr hrN
    by_contra hrn
    exact hcon ⟨r, hr, hrn, hrN⟩
  have hNdvdn : N ∣ n := by
    rw [← Nat.factorization_le_iff_dvd hN0 hn0]
    intro p
    by_cases hp : p.Prime
    · by_cases hpN : p ∣ N
      · have hpn : p ∣ n := hAll p hp hpN
        have hfacN : N.factorization p ≤ 1 := by
          by_contra hle
          have h2 : 2 ≤ N.factorization p := by omega
          have hsq : p ^ 2 ∣ N := (hp.pow_dvd_iff_le_factorization hN0).2 h2
          by_cases hp2 : p = 2
          · subst p
            have hnot4 := not_four_dvd_of_two_dvd_cyclotomic hqodd hn3 hpN
            exact hnot4 (by simpa using hsq)
          · have hqabs : (2 : ℤ) ≤ |(q : ℤ)| := by
              have hq3z : (3 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq3
              rw [abs_of_nonneg (by linarith)]
              linarith
            have hqd : (p : ℤ) ∣ (cyclotomic n ℤ).eval (q : ℤ) := by
              exact Int.natCast_dvd.2 hpN
            obtain ⟨-, hnotsq⟩ :=
              P_lemma (q : ℤ) hqabs n p (by omega) hp hp2 hpn hqd
            apply hnotsq
            have hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ (cyclotomic n ℤ).eval (q : ℤ) :=
              Int.natCast_dvd.2 hsq
            simpa using hdvd
        have hfacn : 1 ≤ n.factorization p := by
          have := (hp.pow_dvd_iff_le_factorization (k := 1) hn0).1
            (by simpa using hpn)
          simpa using this
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpN]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime N hp]
      exact Nat.zero_le _
  have hNle : N ≤ n := Nat.le_of_dvd (by omega) hNdvdn
  omega

end OMA.A374464H3

theorem OMA.solution : OMA.R_oeis_a374464_R1.H3 := by
  intro q a hq hqodd ha
  let n := a + 1
  have hn3 : 3 ≤ n := by omega
  obtain ⟨r, hr, hrn, hrN⟩ :=
    OMA.A374464H3.exists_prime_dvd_cyclotomic_not_dvd (q := q) (n := n) hq hqodd hn3
  let E : ℤ := (cyclotomic n ℤ).eval (q : ℤ)
  have hrE : (r : ℤ) ∣ E := by
    have := Int.natCast_dvd.2 hrN
    simpa [E] using this
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : NeZero (n : ZMod r) := ⟨by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hrn⟩
  have hmap : (cyclotomic n (ZMod r)).eval (q : ZMod r) =
      (E : ZMod r) := by
    have h := Polynomial.eval_intCast_map (Int.castRingHom (ZMod r))
      (cyclotomic n ℤ) (q : ℤ)
    rw [Polynomial.map_cyclotomic_int] at h
    simpa [E] using h
  have hroot : (cyclotomic n (ZMod r)).IsRoot (q : ZMod r) := by
    rw [Polynomial.IsRoot.def, hmap]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd E r).2 hrE
  have hprim : IsPrimitiveRoot (q : ZMod r) n := (isRoot_cyclotomic_iff).1 hroot
  have horder : orderOf (q : ZMod r) = n := hprim.eq_orderOf.symm
  have hqne : (q : ZMod r) ≠ 0 := hprim.ne_zero (by omega : n ≠ 0)
  have hdvd : n ∣ r - 1 := by
    rw [← horder]
    exact ZMod.orderOf_dvd_card_sub_one hqne
  have hr1pos : 0 < r - 1 := by
    have := hr.two_le
    omega
  have hnle : n ≤ r - 1 := Nat.le_of_dvd hr1pos hdvd
  have hlarge : n + 1 ≤ r := by omega
  have hrodd : Odd r := hr.odd_of_ne_two (by omega)
  have hqne1 : (q : ZMod r) ≠ 1 := by
    intro h1
    have ho : orderOf (1 : ZMod r) = n := by
      rw [h1] at horder
      exact horder
    rw [orderOf_one] at ho
    omega
  have hgeom : ((q : ZMod r) - 1) *
      (∑ i ∈ Finset.range (a + 1), (q : ZMod r) ^ i) = 0 := by
    rw [mul_comm, geom_sum_mul]
    rw [show a + 1 = n by omega, hprim.pow_eq_one]
    simp
  have hsum0 : (∑ i ∈ Finset.range (a + 1), (q : ZMod r) ^ i) = 0 := by
    rcases mul_eq_zero.mp hgeom with h | h
    · exfalso
      exact hqne1 (sub_eq_zero.mp h)
    · exact h
  have hsigma0 : ((ArithmeticFunction.sigma 1 (q ^ a) : ℕ) : ZMod r) = 0 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
    push_cast
    exact hsum0
  have hsigma_dvd : r ∣ ArithmeticFunction.sigma 1 (q ^ a) := by
    rwa [ZMod.natCast_eq_zero_iff] at hsigma0
  exact ⟨r, hr, hrodd, hsigma_dvd, by omega⟩
