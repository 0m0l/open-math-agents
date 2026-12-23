import OMAReductions.R_oeis_a006521_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.GroupTheory.OrderOfElement

/-!
Reduction oeis-a006521.R1.H1.R1 of the Wieferich-prime exclusion subproblem H1 of oeis-a006521.R1.
Proves via quadratic reciprocity (legendreSym.at_two and Euler criterion) that any prime
divisor p > 2 of 2^n + 1 with n ∣ 2^n + 1 satisfies p % 8 = 1 or p % 8 = 3, eliminating
all p ≡ 5, 7 (mod 8); certifies via binary modular exponentiation that no prime
10000 < p ≤ 50000 with p % 8 ∈ {1, 3} is Wieferich; proves 1 < n, 3 ∣ n, and
orderOf (2 : ZMod p) % 4 = 2; and partitions p > 50000 across H1..H3.
-/

namespace OMA.R_oeis_a006521_R1_H1_R1

open OMA.R_oeis_a006521_R1

section Helpers

private lemma modPow_iter_eq :
    ∀ (n acc e b m : ℕ), 1 < m → e < 2 ^ n → acc < m →
      ((fun st : ℕ × ℕ × ℕ =>
        (if st.2.1 % 2 = 1 then st.1 * st.2.2 % m else st.1,
         st.2.1 / 2,
         st.2.2 * st.2.2 % m))^[n] (acc, e, b)).1 = (acc * b ^ e) % m
  | 0, acc, e, b, m, _, he, hacc => by
    have he0 : e = 0 := by simpa using he
    subst he0
    simpa using (Nat.mod_eq_of_lt hacc).symm
  | n + 1, acc, e, b, m, hm, he, hacc => by
    rw [Function.iterate_succ_apply]
    have he2 : e / 2 < 2 ^ n := by
      rw [pow_succ] at he
      omega
    have hacc' : (if e % 2 = 1 then acc * b % m else acc) < m := by
      split_ifs
      · exact Nat.mod_lt _ (by omega)
      · exact hacc
    rw [modPow_iter_eq n _ (e / 2) (b * b % m) m hm he2 hacc']
    have hpow : (b * b % m) ^ (e / 2) % m = (b ^ 2) ^ (e / 2) % m := by
      rw [Nat.pow_mod, show b * b = b ^ 2 by ring, Nat.mod_mod, ← Nat.pow_mod]
    split_ifs with hparity
    · calc ((acc * b % m) * (b * b % m) ^ (e / 2)) % m
        _ = ((acc * b % m) * ((b * b % m) ^ (e / 2) % m)) % m := by
          rw [Nat.mul_mod (acc * b % m), Nat.mod_mod]
        _ = ((acc * b % m) * ((b ^ 2) ^ (e / 2) % m)) % m := by rw [hpow]
        _ = ((acc * b) * (b ^ 2) ^ (e / 2)) % m := by rw [← Nat.mul_mod]
        _ = (acc * b ^ (2 * (e / 2) + 1)) % m := by rw [← pow_mul, pow_succ', mul_assoc]
        _ = (acc * b ^ e) % m := by rw [show 2 * (e / 2) + 1 = e by omega]
    · calc (acc * (b * b % m) ^ (e / 2)) % m
        _ = (acc % m * ((b * b % m) ^ (e / 2) % m)) % m := by rw [Nat.mul_mod acc]
        _ = (acc % m * ((b ^ 2) ^ (e / 2) % m)) % m := by rw [hpow]
        _ = (acc * (b ^ 2) ^ (e / 2)) % m := by rw [← Nat.mul_mod]
        _ = (acc * b ^ (2 * (e / 2))) % m := by rw [← pow_mul]
        _ = (acc * b ^ e) % m := by rw [show 2 * (e / 2) = e by omega]

private lemma zmod_neg_one_ne_one {p : ℕ} (hp2 : 2 < p) : (-1 : ZMod p) ≠ 1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by
    calc ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 := by norm_num
      _ = (-1 : ZMod p) + 1 := by rw [h]
      _ = 0 := by ring
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma not_mod8_five_or_seven {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : 0 < n) (hd : n ∣ 2 ^ n + 1) (hpn : p ∣ 2 ^ n + 1) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  have hodd_n : Odd n := odd_novak n hn hd
  have hx : (2 : ZMod p) ^ n = -1 := numerator_mod hpn
  have : Fact p.Prime := ⟨hp⟩
  have hp_ne2 : p ≠ 2 := by omega
  have hodd_p : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hleg := legendreSym.eq_pow p 2
  rw [legendreSym.at_two hp_ne2, ZMod.χ₈_nat_eq_if_mod_eight] at hleg
  have hne := zmod_neg_one_ne_one hp2
  by_contra hnot
  have h57 : p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases h57 with h5 | h7
  · have hpow : (2 : ZMod p) ^ (p / 2) = -1 := by
      have hif : (if p % 2 = 0 then (0 : ℤ) else if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1) = -1 := by
        simp [hodd_p, h5]
      rw [hif] at hleg
      simpa using hleg.symm
    have heven : Even (p / 2) := by
      rw [even_iff_two_dvd]
      omega
    have hbad : (-1 : ZMod p) = 1 := calc
      (-1 : ZMod p) = (-1 : ZMod p) ^ n := hodd_n.neg_one_pow.symm
      _ = ((2 : ZMod p) ^ (p / 2)) ^ n := by rw [hpow]
      _ = ((2 : ZMod p) ^ n) ^ (p / 2) := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ = (-1 : ZMod p) ^ (p / 2) := by rw [hx]
      _ = 1 := heven.neg_one_pow
    exact hne hbad
  · have hpow : (2 : ZMod p) ^ (p / 2) = 1 := by
      have hif : (if p % 2 = 0 then (0 : ℤ) else if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1) = 1 := by
        simp [hodd_p, h7]
      rw [hif] at hleg
      simpa using hleg.symm
    have hodd_half : Odd (p / 2) := Nat.odd_iff.mpr (by omega)
    have hbad : (1 : ZMod p) = -1 := calc
      (1 : ZMod p) = (1 : ZMod p) ^ n := (one_pow n).symm
      _ = ((2 : ZMod p) ^ (p / 2)) ^ n := by rw [hpow]
      _ = ((2 : ZMod p) ^ n) ^ (p / 2) := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ = (-1 : ZMod p) ^ (p / 2) := by rw [hx]
      _ = -1 := hodd_half.neg_one_pow
    exact hne hbad.symm

private lemma three_dvd_novak {p n : ℕ} (hp10 : 10000 < p)
    (hn : 0 < n) (hd : n ∣ 2 ^ n + 1) (hpn : p ∣ 2 ^ n + 1) :
    1 < n ∧ 3 ∣ n := by
  have hn1 : n ≠ 1 := by
    rintro rfl
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hpn
    omega
  refine ⟨by omega, ?_⟩
  let q := n.minFac
  have hq_prime : q.Prime := Nat.minFac_prime hn1
  have hq_dvd_n : q ∣ n := Nat.minFac_dvd n
  have hq_dvd : q ∣ 2 ^ n + 1 := hq_dvd_n.trans hd
  have hq_ne2 : q ≠ 2 := fun h => two_not_dvd_numerator n hn (h ▸ hq_dvd)
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; omega
  have hx : (2 : ZMod q) ^ n = -1 := numerator_mod hq_dvd
  have : Fact q.Prime := ⟨hq_prime⟩
  have h2_ne0 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hflt : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
  have h2n : (2 : ZMod q) ^ (2 * n) = 1 := by
    rw [Nat.mul_comm, pow_mul, hx]
    ring
  have hdvd1 : orderOf (2 : ZMod q) ∣ q - 1 := orderOf_dvd_iff_pow_eq_one.mpr hflt
  have hdvd2 : orderOf (2 : ZMod q) ∣ 2 * n := orderOf_dvd_iff_pow_eq_one.mpr h2n
  have hcop : Nat.Coprime (q - 1) n := by
    apply Nat.coprime_of_dvd
    intro r hr_prime hr1 hrn
    have hr_le : r ≤ q - 1 := Nat.le_of_dvd (by omega) hr1
    have hq_le : q ≤ r := Nat.minFac_le_of_dvd hr_prime.two_le hrn
    omega
  have hcop_d : Nat.Coprime (orderOf (2 : ZMod q)) n := hcop.coprime_dvd_left hdvd1
  have hdvd_2 : orderOf (2 : ZMod q) ∣ 2 := hcop_d.dvd_of_dvd_mul_right hdvd2
  have hsq : (2 : ZMod q) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_2
  have h3z : ((3 : ℕ) : ZMod q) = 0 := by
    have h4 : ((4 : ℕ) : ZMod q) = 1 := by
      calc ((4 : ℕ) : ZMod q) = (2 : ZMod q) ^ 2 := by norm_num
        _ = 1 := hsq
    calc ((3 : ℕ) : ZMod q) = ((4 : ℕ) : ZMod q) - 1 := by norm_num
      _ = 1 - 1 := by rw [h4]
      _ = 0 := sub_self 1
  have hq3_dvd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h3z
  have hq_eq : q = 3 := (Nat.prime_three.eq_one_or_self_of_dvd q hq3_dvd).resolve_left hq_prime.ne_one
  exact hq_eq ▸ hq_dvd_n

private lemma orderOf_two_mod_four_eq_two {p n : ℕ} (hp2 : 2 < p)
    (hn : 0 < n) (hd : n ∣ 2 ^ n + 1) (hpn : p ∣ 2 ^ n + 1) :
    orderOf (2 : ZMod p) % 4 = 2 := by
  have hodd := odd_novak n hn hd
  have hx : (2 : ZMod p) ^ n = -1 := numerator_mod hpn
  have h2n : (2 : ZMod p) ^ (2 * n) = 1 := by
    rw [Nat.mul_comm, pow_mul, hx]
    ring
  have hdvd2n : orderOf (2 : ZMod p) ∣ 2 * n := orderOf_dvd_iff_pow_eq_one.mpr h2n
  have hndvdn : ¬ orderOf (2 : ZMod p) ∣ n := by
    intro h
    have h1 : (2 : ZMod p) ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    exact zmod_neg_one_ne_one hp2 (hx.symm.trans h1)
  have h2dvd : 2 ∣ orderOf (2 : ZMod p) := by
    by_contra hnd2
    have hcop : Nat.Coprime (orderOf (2 : ZMod p)) 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hnd2).symm
    exact hndvdn (hcop.dvd_of_dvd_mul_left hdvd2n)
  have hn4dvd : ¬ 4 ∣ orderOf (2 : ZMod p) := by
    rintro ⟨k, hk⟩
    have h2k : 2 * (2 * k) ∣ 2 * n := by
      rw [show 2 * (2 * k) = 4 * k by ring, ← hk]
      exact hdvd2n
    have hk_dvd : 2 * k ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide) h2k
    have h2n_dvd : 2 ∣ n := dvd_trans (dvd_mul_right 2 k) hk_dvd
    exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2n_dvd)
  omega

private lemma bench_50k_point (k : ℕ) (hk : k < 5000) :
    ((8 * (k + 1250) + 1) % 3 = 0 ∨ (8 * (k + 1250) + 1) % 5 = 0 ∨
      (8 * (k + 1250) + 1) % 7 = 0 ∨ (8 * (k + 1250) + 1) % 11 = 0 ∨
      (8 * (k + 1250) + 1) % 13 = 0 ∨ (8 * (k + 1250) + 1) % 17 = 0 ∨
      (8 * (k + 1250) + 1) % 19 = 0 ∨
      ((fun st : ℕ × ℕ × ℕ =>
        (if st.2.1 % 2 = 1 then st.1 * st.2.2 % ((8 * (k + 1250) + 1) * (8 * (k + 1250) + 1)) else st.1,
         st.2.1 / 2, st.2.2 * st.2.2 % ((8 * (k + 1250) + 1) * (8 * (k + 1250) + 1))))^[16]
          (1, 8 * (k + 1250), 2 % ((8 * (k + 1250) + 1) * (8 * (k + 1250) + 1)))).1 ≠ 1) ∧
    ((8 * (k + 1250) + 3) % 3 = 0 ∨ (8 * (k + 1250) + 3) % 5 = 0 ∨
      (8 * (k + 1250) + 3) % 7 = 0 ∨ (8 * (k + 1250) + 3) % 11 = 0 ∨
      (8 * (k + 1250) + 3) % 13 = 0 ∨ (8 * (k + 1250) + 3) % 17 = 0 ∨
      (8 * (k + 1250) + 3) % 19 = 0 ∨
      ((fun st : ℕ × ℕ × ℕ =>
        (if st.2.1 % 2 = 1 then st.1 * st.2.2 % ((8 * (k + 1250) + 3) * (8 * (k + 1250) + 3)) else st.1,
         st.2.1 / 2, st.2.2 * st.2.2 % ((8 * (k + 1250) + 3) * (8 * (k + 1250) + 3))))^[16]
          (1, 8 * (k + 1250) + 2, 2 % ((8 * (k + 1250) + 3) * (8 * (k + 1250) + 3)))).1 ≠ 1) := by
  have hbench :
      let modPow := fun (m e : ℕ) =>
        ((fun st : ℕ × ℕ × ℕ =>
          (if st.2.1 % 2 = 1 then st.1 * st.2.2 % m else st.1,
           st.2.1 / 2, st.2.2 * st.2.2 % m))^[16] (1, e, 2 % m)).1
      let ok := fun (j : ℕ) =>
        j % 3 = 0 ∨ j % 5 = 0 ∨ j % 7 = 0 ∨ j % 11 = 0 ∨ j % 13 = 0 ∨
        j % 17 = 0 ∨ j % 19 = 0 ∨ modPow (j * j) (j - 1) ≠ 1
      (List.range 5000).all (fun i =>
        let b := 8 * (i + 1250)
        decide (ok (b + 1) ∧ ok (b + 3))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hbench k (List.mem_range.mpr hk))

private lemma wieferich_10001_to_50000 {p : ℕ} (hp10 : 10000 < p) (hp50 : p ≤ 50000)
    (hp : p.Prime) (hmod8 : p % 8 = 1 ∨ p % 8 = 3) (hw : p ^ 2 ∣ 2 ^ (p - 1) - 1) :
    False := by
  have hk_lt : (p - 1) / 8 - 1250 < 5000 := by omega
  have hok_p : p % 3 = 0 ∨ p % 5 = 0 ∨ p % 7 = 0 ∨ p % 11 = 0 ∨ p % 13 = 0 ∨
      p % 17 = 0 ∨ p % 19 = 0 ∨
      ((fun st : ℕ × ℕ × ℕ =>
        (if st.2.1 % 2 = 1 then st.1 * st.2.2 % (p * p) else st.1,
         st.2.1 / 2, st.2.2 * st.2.2 % (p * p)))^[16] (1, p - 1, 2 % (p * p))).1 ≠ 1 := by
    have hge : 1250 ≤ (p - 1) / 8 := by omega
    have hadd : (p - 1) / 8 - 1250 + 1250 = (p - 1) / 8 := Nat.sub_add_cancel hge
    have hdm : 8 * ((p - 1) / 8) + (p - 1) % 8 = p - 1 := Nat.div_add_mod (p - 1) 8
    rcases hmod8 with h1 | h3
    · have hm0 : (p - 1) % 8 = 0 := by omega
      have hsub : 8 * ((p - 1) / 8 - 1250 + 1250) = p - 1 := by
        rw [hadd]
        calc 8 * ((p - 1) / 8) = 8 * ((p - 1) / 8) + (p - 1) % 8 := by rw [hm0, add_zero]
          _ = p - 1 := hdm
      have hp_eq : 8 * ((p - 1) / 8 - 1250 + 1250) + 1 = p := by rw [hsub]; omega
      have hrow := (bench_50k_point ((p - 1) / 8 - 1250) hk_lt).1
      rw [hp_eq, hsub] at hrow
      exact hrow
    · have hm2 : (p - 1) % 8 = 2 := by omega
      have hsub : 8 * ((p - 1) / 8 - 1250 + 1250) + 2 = p - 1 := by
        rw [hadd]
        calc 8 * ((p - 1) / 8) + 2 = 8 * ((p - 1) / 8) + (p - 1) % 8 := by rw [hm2]
          _ = p - 1 := hdm
      have hp_eq : 8 * ((p - 1) / 8 - 1250 + 1250) + 3 = p := by
        calc 8 * ((p - 1) / 8 - 1250 + 1250) + 3 = (8 * ((p - 1) / 8 - 1250 + 1250) + 2) + 1 := by ring
          _ = (p - 1) + 1 := by rw [hsub]
          _ = p := by omega
      have hrow := (bench_50k_point ((p - 1) / 8 - 1250) hk_lt).2
      rw [hp_eq, hsub] at hrow
      exact hrow
  have hndvd : ∀ q : ℕ, 1 < q → q < 20 → p % q ≠ 0 := by
    intro q hq1 hq20 hdvd
    have hq_dvd : q ∣ p := Nat.dvd_of_mod_eq_zero hdvd
    rcases hp.eq_one_or_self_of_dvd q hq_dvd with h | h <;> omega
  have hne1 :
      ((fun st : ℕ × ℕ × ℕ =>
        (if st.2.1 % 2 = 1 then st.1 * st.2.2 % (p * p) else st.1,
         st.2.1 / 2, st.2.2 * st.2.2 % (p * p)))^[16] (1, p - 1, 2 % (p * p))).1 ≠ 1 := by
    rcases hok_p with h | h | h | h | h | h | h | h
    · exact absurd h (hndvd 3 (by decide) (by decide))
    · exact absurd h (hndvd 5 (by decide) (by decide))
    · exact absurd h (hndvd 7 (by decide) (by decide))
    · exact absurd h (hndvd 11 (by decide) (by decide))
    · exact absurd h (hndvd 13 (by decide) (by decide))
    · exact absurd h (hndvd 17 (by decide) (by decide))
    · exact absurd h (hndvd 19 (by decide) (by decide))
    · exact h
  have hm1 : 1 < p * p := by nlinarith
  have he16 : p - 1 < 2 ^ 16 := by omega
  have heq :
      ((fun st : ℕ × ℕ × ℕ =>
        (if st.2.1 % 2 = 1 then st.1 * st.2.2 % (p * p) else st.1,
         st.2.1 / 2, st.2.2 * st.2.2 % (p * p)))^[16] (1, p - 1, 2 % (p * p))).1 =
        (2 ^ (p - 1)) % (p * p) := by
    rw [modPow_iter_eq 16 1 (p - 1) (2 % (p * p)) (p * p) hm1 he16 hm1, one_mul,
      ← Nat.pow_mod]
  have hmod1 : (2 ^ (p - 1)) % (p * p) = 1 := by
    have hpow_pos : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
    rcases hw with ⟨t, ht⟩
    rw [sq] at ht
    have ht' : 2 ^ (p - 1) = (p * p) * t + 1 := by omega
    rw [ht', Nat.mul_add_mod, Nat.mod_eq_of_lt hm1]
  exact hne1 (heq.trans hmod1)

end Helpers

def H1 : Prop :=
  ∀ p : ℕ, 50000 < p → p.Prime → (p % 8 = 1 ∨ p % 8 = 3) → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    orderOf (2 : ZMod p) % 4 = 2 →
    ∀ n : ℕ, 1 < n → Odd n → 3 ∣ n → p ∣ n → n ∣ 2 ^ n + 1 → ¬ p ∣ 2 ^ n + 1

def H2 : Prop :=
  ∀ p : ℕ, 50000 < p → p.Prime → p % 8 = 1 → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    orderOf (2 : ZMod p) % 4 = 2 →
    ∀ n : ℕ, 1 < n → Odd n → 3 ∣ n → ¬ p ∣ n → n ∣ 2 ^ n + 1 → ¬ p ∣ 2 ^ n + 1

def H3 : Prop :=
  ∀ p : ℕ, 50000 < p → p.Prime → p % 8 = 3 → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    orderOf (2 : ZMod p) % 4 = 2 →
    ∀ n : ℕ, 1 < n → Odd n → 3 ∣ n → ¬ p ∣ n → n ∣ 2 ^ n + 1 → ¬ p ∣ 2 ^ n + 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a006521_R1.H1 := by
  intro h1 h2 h3 p hp10 hp hw n hn hd hpn
  have hp2 : 2 < p := by omega
  have hmod8 : p % 8 = 1 ∨ p % 8 = 3 := not_mod8_five_or_seven hp hp2 hn hd hpn
  by_cases hp50 : p ≤ 50000
  · exact wieferich_10001_to_50000 hp10 hp50 hp hmod8 hw
  · have hp_gt : 50000 < p := by omega
    have ⟨hn1, h3n⟩ := three_dvd_novak hp10 hn hd hpn
    have hodd := odd_novak n hn hd
    have hord := orderOf_two_mod_four_eq_two hp2 hn hd hpn
    by_cases hpn_dvd : p ∣ n
    · exact h1 p hp_gt hp hmod8 hw hord n hn1 hodd h3n hpn_dvd hd hpn
    · rcases hmod8 with hm1 | hm3
      · exact h2 p hp_gt hp hm1 hw hord n hn1 hodd h3n hpn_dvd hd hpn
      · exact h3 p hp_gt hp hm3 hw hord n hn1 hodd h3n hpn_dvd hd hpn

end OMA.R_oeis_a006521_R1_H1_R1
