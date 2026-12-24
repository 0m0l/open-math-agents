import OMAStatements.S_yamaguchi_jacobi_coefficient_nonvanishing

open MvPolynomial

/-!
Proof of Yamaguchi's Conjecture 4.3 (nonvanishing Jacobi coefficients for dual Reed–Muller shells).

Writing `x + (q - 1) y = (x - y) + q y`, with `A = q^(m-1) - 3` and `N = q^m - 6 = A + B`,
the binomial theorem gives
  `F_{q,m}(x, y) = ∑_{j=0}^{A} C(A, j) q^j y^j (x - y)^(N - j)`.
Hence the coefficient of `x^(N-k) y^k` is
  `c_k = (-1)^k C(N, k) + ∑_{j=1}^{min(A, k)} (-1)^(k-j) C(A, j) C(N - j, k - j) q^j`.

Write `q = p^r` with `p` prime and `r ≥ 1`. We show that for every `1 ≤ j ≤ min(A, k)`,
the `p`-adic valuation of the `j`-th term strictly exceeds `v_p(C(N, k))`:
using `C(N - j, k - j) C(N, j) = C(N, k) C(k, j)`, it suffices to prove
  `v_p(C(N, j)) < j * r + v_p(C(A, j))`.
Since `A - i = p^(r*(m-1)) - (i + 3)` and `N - i = p^(r*m) - (i + 6)` have the same `p`-adic
valuations as `i + 3` and `i + 6` respectively for `0 ≤ i < j ≤ A`, telescoping reduces this to
  `v_p((j + 3)(j + 4)(j + 5)) < j * r + v_p(60)`,
which holds for all `j ≥ 1` and all prime powers `p^r ≥ 3` (split into `p = 2, 3, 5, ≥ 7`).
Therefore `c_k ≡ (-1)^k C(N, k) ≢ 0 (mod p^(v_p(C(N, k)) + 1))`, so `c_k ≠ 0`.
-/

namespace OMA.YamaguchiProof

private lemma padicValNat_lt_of_lt_pow {p n e : ℕ} (hp : p.Prime) (hn : n ≠ 0) (h : n < p ^ e) :
    padicValNat p n < e := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hge
  push Not at hge
  have hdvd : p ^ e ∣ n := (padicValNat_dvd_iff_le hn).mpr hge
  have hle : p ^ e ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  omega

private lemma padicValNat_pow_sub {p s b : ℕ} (hp : p.Prime) (hb0 : 0 < b) (hbs : b < p ^ s) :
    padicValNat p (p ^ s - b) = padicValNat p b := by
  have : Fact p.Prime := ⟨hp⟩
  have hsub0 : p ^ s - b ≠ 0 := by omega
  have hbne : b ≠ 0 := by omega
  apply le_antisymm
  · have hdvd : p ^ padicValNat p (p ^ s - b) ∣ p ^ s - b := pow_padicValNat_dvd
    have hle : p ^ padicValNat p (p ^ s - b) ≤ p ^ s - b :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hsub0) hdvd
    have ht : padicValNat p (p ^ s - b) ≤ s := by
      by_contra hgt
      push Not at hgt
      have : p ^ s < p ^ padicValNat p (p ^ s - b) :=
        Nat.pow_lt_pow_right hp.one_lt hgt
      omega
    have hdb : p ^ padicValNat p (p ^ s - b) ∣ b :=
      (Nat.dvd_sub_iff_right (le_of_lt hbs) (Nat.pow_dvd_pow p ht)).mp hdvd
    exact (padicValNat_dvd_iff_le hbne).mp hdb
  · have hdvd : p ^ padicValNat p b ∣ b := pow_padicValNat_dvd
    have hle : p ^ padicValNat p b ≤ b := Nat.le_of_dvd hb0 hdvd
    have ht : padicValNat p b ≤ s := by
      by_contra hgt
      push Not at hgt
      have : p ^ s < p ^ padicValNat p b := Nat.pow_lt_pow_right hp.one_lt hgt
      omega
    have hdsub : p ^ padicValNat p b ∣ p ^ s - b :=
      Nat.dvd_sub (Nat.pow_dvd_pow p ht) hdvd
    exact (padicValNat_dvd_iff_le hsub0).mp hdsub

private lemma prod_shift_telescope (j : ℕ) :
    (∏ i ∈ Finset.range j, (i + 3)) * ((j + 3) * (j + 4) * (j + 5)) =
      60 * ∏ i ∈ Finset.range j, (i + 6) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc
      ((∏ i ∈ Finset.range j, (i + 3)) * (j + 3)) * ((j + 1 + 3) * (j + 1 + 4) * (j + 1 + 5))
          = ((∏ i ∈ Finset.range j, (i + 3)) * ((j + 3) * (j + 4) * (j + 5))) * (j + 6) := by ring
      _ = (60 * ∏ i ∈ Finset.range j, (i + 6)) * (j + 6) := by rw [ih]
      _ = 60 * ((∏ i ∈ Finset.range j, (i + 6)) * (j + 6)) := by ring

private lemma padicValNat_prod_range {p : ℕ} (hp : p.Prime) (f : ℕ → ℕ) (n : ℕ)
    (hf : ∀ i ∈ Finset.range n, f i ≠ 0) :
    padicValNat p (∏ i ∈ Finset.range n, f i) = ∑ i ∈ Finset.range n, padicValNat p (f i) := by
  have : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hprod_ne : ∏ i ∈ Finset.range n, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi =>
        hf i (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_self n)))
    have hn_ne : f n ≠ 0 := hf n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    rw [padicValNat.mul hprod_ne hn_ne,
      ih (fun i hi => hf i (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_self n))))]

private lemma lt_two_pow_two_mul_add_one {j : ℕ} (hj : 1 ≤ j) : j + 5 < 2 ^ (2 * j + 1) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have hpow : 2 ^ (2 * (j + 1) + 1) = 4 * 2 ^ (2 * j + 1) := by
      have : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      rw [this, pow_add]; ring
    omega

private lemma lt_three_pow_add_one {j : ℕ} (hj : 1 ≤ j) : j + 5 < 3 ^ (j + 1) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have hpow : 3 ^ (j + 1 + 1) = 3 * 3 ^ (j + 1) := by rw [pow_succ]; ring
    omega

private lemma lt_five_pow_add_one {j : ℕ} (hj : 1 ≤ j) : j + 5 < 5 ^ (j + 1) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have hpow : 5 ^ (j + 1 + 1) = 5 * 5 ^ (j + 1) := by rw [pow_succ]; ring
    omega

private lemma lt_seven_pow {j : ℕ} (hj : 1 ≤ j) : j + 5 < 7 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have hpow : 7 ^ (j + 1) = 7 * 7 ^ j := by rw [pow_succ]; ring
    omega

private lemma padicValNat_eq_zero_of_not_dvd {p n : ℕ} (h : ¬ p ∣ n) : padicValNat p n = 0 :=
  padicValNat.eq_zero_of_not_dvd h

private lemma padicValNat_two_of_mod_four_eq_two {n : ℕ} (h : n % 4 = 2) :
    padicValNat 2 n = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn : n ≠ 0 := by omega
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hd : 2 ^ 2 ∣ n := (padicValNat_dvd_iff_le hn).mpr hgt
    omega
  · exact (padicValNat_dvd_iff_le hn).mp (by norm_num; omega)

private lemma padicValNat_triple_lt {p r j : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hq : 3 ≤ p ^ r)
    (hj : 1 ≤ j) :
    padicValNat p (j + 3) + padicValNat p (j + 4) + padicValNat p (j + 5) <
      j * r + padicValNat p 60 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    have hr2 : 2 ≤ r := by
      by_contra hlt
      have : r = 1 := by omega
      subst this; norm_num at hq
    have hv60 : padicValNat 2 60 = 2 := by
      have : (60 : ℕ) = 2 ^ 2 * 15 := by norm_num
      rw [this, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]
    have hjr : 2 * j ≤ j * r := by
      have := Nat.mul_le_mul_left j hr2; linarith
    have hbound := lt_two_pow_two_mul_add_one hj
    have hv3_lt : padicValNat 2 (j + 3) < 2 * j + 1 :=
      padicValNat_lt_of_lt_pow Nat.prime_two (by omega) (by omega)
    have hv4_lt : padicValNat 2 (j + 4) < 2 * j + 1 :=
      padicValNat_lt_of_lt_pow Nat.prime_two (by omega) (by omega)
    have hv5_lt : padicValNat 2 (j + 5) < 2 * j + 1 :=
      padicValNat_lt_of_lt_pow Nat.prime_two (by omega) (by omega)
    rw [hv60]
    by_cases hmod0 : j % 4 = 0
    · have h3 : padicValNat 2 (j + 3) = 0 := padicValNat_eq_zero_of_not_dvd (by omega)
      have h5 : padicValNat 2 (j + 5) = 0 := padicValNat_eq_zero_of_not_dvd (by omega)
      omega
    · by_cases hmod1 : j % 4 = 1
      · have h4 : padicValNat 2 (j + 4) = 0 := padicValNat_eq_zero_of_not_dvd (by omega)
        have h5 : padicValNat 2 (j + 5) = 1 := padicValNat_two_of_mod_four_eq_two (by omega)
        omega
      · by_cases hmod2 : j % 4 = 2
        · have h3 : padicValNat 2 (j + 3) = 0 := padicValNat_eq_zero_of_not_dvd (by omega)
          have h5 : padicValNat 2 (j + 5) = 0 := padicValNat_eq_zero_of_not_dvd (by omega)
          omega
        · have hmod3 : j % 4 = 3 := by omega
          have h4 : padicValNat 2 (j + 4) = 0 := padicValNat_eq_zero_of_not_dvd (by omega)
          have h3 : padicValNat 2 (j + 3) = 1 := padicValNat_two_of_mod_four_eq_two (by omega)
          omega
  · by_cases hp3 : p = 3
    · subst hp3
      have hv60 : padicValNat 3 60 = 1 := by
        have : (60 : ℕ) = 3 ^ 1 * 20 := by norm_num
        rw [this, padicValNat.mul (by norm_num) (by norm_num),
          padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]
      have hjr : j ≤ j * r := by
        simpa using Nat.mul_le_mul_left j hr
      have hbound := lt_three_pow_add_one hj
      rw [hv60]
      by_cases h0 : j % 3 = 0
      · have h4 : padicValNat 3 (j + 4) = 0 := padicValNat_eq_zero_of_not_dvd (by omega)
        have h5 : padicValNat 3 (j + 5) = 0 := padicValNat_eq_zero_of_not_dvd (by omega)
        have h3 := padicValNat_lt_of_lt_pow Nat.prime_three (by omega) (show j + 3 < 3 ^ (j + 1) by omega)
        omega
      · by_cases h1 : j % 3 = 1
        · have h3 : padicValNat 3 (j + 3) = 0 := padicValNat_eq_zero_of_not_dvd (by omega)
          have h4 : padicValNat 3 (j + 4) = 0 := padicValNat_eq_zero_of_not_dvd (by omega)
          have h5 := padicValNat_lt_of_lt_pow Nat.prime_three (by omega) (show j + 5 < 3 ^ (j + 1) by omega)
          omega
        · have h2 : j % 3 = 2 := by omega
          have h3 : padicValNat 3 (j + 3) = 0 := padicValNat_eq_zero_of_not_dvd (by omega)
          have h5 : padicValNat 3 (j + 5) = 0 := padicValNat_eq_zero_of_not_dvd (by omega)
          have h4 := padicValNat_lt_of_lt_pow Nat.prime_three (by omega) (show j + 4 < 3 ^ (j + 1) by omega)
          omega
    · have hp5 : 5 ≤ p := by
        have := hp.two_le
        by_contra hlt
        have hp4 : p = 4 := by omega
        subst hp4; norm_num at hp
      have hjr : j ≤ j * r := by
        simpa using Nat.mul_le_mul_left j hr
      have huniq : ∀ a b : ℕ, a < b → b ≤ a + 2 → p ∣ a → ¬ p ∣ b := by
        intro a b hab hba hda hdb
        have : p ∣ b - a := Nat.dvd_sub hdb hda
        have hpos : 0 < b - a := by omega
        have hle : p ≤ b - a := Nat.le_of_dvd hpos this
        omega
      have hbound_le : ∀ t, t ≤ j + 5 → t ≠ 0 → padicValNat p t < j + padicValNat p 60 := by
        intro t ht ht0
        by_cases hp5eq : p = 5
        · subst hp5eq
          have hv60 : padicValNat 5 60 = 1 := by
            have : (60 : ℕ) = 5 ^ 1 * 12 := by norm_num
            rw [this, padicValNat.mul (by norm_num) (by norm_num),
              padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]
          rw [hv60]
          exact padicValNat_lt_of_lt_pow (by norm_num) ht0 (lt_of_le_of_lt ht (lt_five_pow_add_one hj))
        · have hp7 : 7 ≤ p := by
            by_contra hlt
            have hp6 : p = 6 := by omega
            subst hp6; norm_num at hp
          have hlt7 : j + 5 < p ^ j := lt_of_lt_of_le (lt_seven_pow hj) (Nat.pow_le_pow_left hp7 j)
          have hvp := padicValNat_lt_of_lt_pow hp ht0 (lt_of_le_of_lt ht hlt7)
          omega
      by_cases d3 : p ∣ j + 3
      · have d4 : ¬ p ∣ j + 4 := huniq (j + 3) (j + 4) (by omega) (by omega) d3
        have d5 : ¬ p ∣ j + 5 := huniq (j + 3) (j + 5) (by omega) (by omega) d3
        rw [padicValNat_eq_zero_of_not_dvd d4, padicValNat_eq_zero_of_not_dvd d5]
        have h3 := hbound_le (j + 3) (by omega) (by omega)
        omega
      · by_cases d4 : p ∣ j + 4
        · have d5 : ¬ p ∣ j + 5 := huniq (j + 4) (j + 5) (by omega) (by omega) d4
          rw [padicValNat_eq_zero_of_not_dvd d3, padicValNat_eq_zero_of_not_dvd d5]
          have h4 := hbound_le (j + 4) (by omega) (by omega)
          omega
        · by_cases d5 : p ∣ j + 5
          · rw [padicValNat_eq_zero_of_not_dvd d3, padicValNat_eq_zero_of_not_dvd d4]
            have h5 := hbound_le (j + 5) (by omega) (by omega)
            omega
          · rw [padicValNat_eq_zero_of_not_dvd d3, padicValNat_eq_zero_of_not_dvd d4,
              padicValNat_eq_zero_of_not_dvd d5]
            omega

private lemma descFactorial_eq_prod_sub (n j : ℕ) :
    n.descFactorial j = ∏ i ∈ Finset.range j, (n - i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, mul_comm]

private lemma padicValNat_choose_lt {p r m j : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hq : 3 ≤ p ^ r)
    (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjA : j ≤ (p ^ r) ^ (m - 1) - 3) :
    padicValNat p (((p ^ r) ^ m - 6).choose j) <
      j * r + padicValNat p (((p ^ r) ^ (m - 1) - 3).choose j) := by
  have : Fact p.Prime := ⟨hp⟩
  set q := p ^ r with hqdef
  set A := q ^ (m - 1) - 3 with hAdef
  set N := q ^ m - 6 with hNdef
  have hqm1 : q ≤ q ^ (m - 1) := by
    have hm1 : 1 ≤ m - 1 := by omega
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) hm1
  have hqm_eq : q ^ m = q * q ^ (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hAN : A ≤ N := by
    have : 3 * q ^ (m - 1) ≤ q * q ^ (m - 1) := Nat.mul_le_mul_right _ hq
    omega
  have hjN : j ≤ N := le_trans hjA hAN
  have hdescA : A.descFactorial j = j.factorial * A.choose j :=
    Nat.descFactorial_eq_factorial_mul_choose A j
  have hdescN : N.descFactorial j = j.factorial * N.choose j :=
    Nat.descFactorial_eq_factorial_mul_choose N j
  have hvalA : padicValNat p (A.descFactorial j) =
      padicValNat p j.factorial + padicValNat p (A.choose j) := by
    rw [hdescA, padicValNat.mul (Nat.factorial_ne_zero j) (Nat.ne_of_gt (Nat.choose_pos hjA))]
  have hvalN : padicValNat p (N.descFactorial j) =
      padicValNat p j.factorial + padicValNat p (N.choose j) := by
    rw [hdescN, padicValNat.mul (Nat.factorial_ne_zero j) (Nat.ne_of_gt (Nat.choose_pos hjN))]
  have hprodA : padicValNat p (A.descFactorial j) =
      ∑ i ∈ Finset.range j, padicValNat p (i + 3) := by
    rw [descFactorial_eq_prod_sub, padicValNat_prod_range hp (fun i => A - i) j
      (fun i hi => by have := Finset.mem_range.mp hi; omega)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hEq : A - i = p ^ (r * (m - 1)) - (i + 3) := by
      rw [hAdef, hqdef, ← pow_mul]; omega
    rw [hEq]
    exact padicValNat_pow_sub hp (by omega) (by rw [pow_mul, ← hqdef]; omega)
  have hprodN : padicValNat p (N.descFactorial j) =
      ∑ i ∈ Finset.range j, padicValNat p (i + 6) := by
    rw [descFactorial_eq_prod_sub, padicValNat_prod_range hp (fun i => N - i) j
      (fun i hi => by have := Finset.mem_range.mp hi; omega)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hEq : N - i = p ^ (r * m) - (i + 6) := by
      rw [hNdef, hqdef, ← pow_mul]; omega
    rw [hEq]
    exact padicValNat_pow_sub hp (by omega) (by rw [pow_mul, ← hqdef]; omega)
  have htele := prod_shift_telescope j
  have hv_tele : (∑ i ∈ Finset.range j, padicValNat p (i + 3)) +
      (padicValNat p (j + 3) + padicValNat p (j + 4) + padicValNat p (j + 5)) =
      padicValNat p 60 + ∑ i ∈ Finset.range j, padicValNat p (i + 6) := by
    have hL : padicValNat p ((∏ i ∈ Finset.range j, (i + 3)) * ((j + 3) * (j + 4) * (j + 5))) =
        (∑ i ∈ Finset.range j, padicValNat p (i + 3)) +
          (padicValNat p (j + 3) + padicValNat p (j + 4) + padicValNat p (j + 5)) := by
      have hpne : ∏ i ∈ Finset.range j, (i + 3) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i _ => by omega)
      rw [padicValNat.mul hpne (by positivity),
        padicValNat_prod_range hp (fun i => i + 3) j (fun i _ => by omega),
        padicValNat.mul (by positivity) (by omega),
        padicValNat.mul (by omega) (by omega)]
    have hR : padicValNat p (60 * ∏ i ∈ Finset.range j, (i + 6)) =
        padicValNat p 60 + ∑ i ∈ Finset.range j, padicValNat p (i + 6) := by
      have hpne : ∏ i ∈ Finset.range j, (i + 6) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i _ => by omega)
      rw [padicValNat.mul (by norm_num) hpne,
        padicValNat_prod_range hp (fun i => i + 6) j (fun i _ => by omega)]
    rw [← hL, ← hR, htele]
  have htrip := padicValNat_triple_lt hp hr hq hj1
  omega

private lemma choose_mul_choose_eq (N k j : ℕ) (hjk : j ≤ k) (hkN : k ≤ N) :
    (N - j).choose (k - j) * N.choose j = N.choose k * k.choose j := by
  have hjN : j ≤ N := le_trans hjk hkN
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k - j ≤ N - j by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial hjN
  have h3 := Nat.choose_mul_factorial_mul_factorial hkN
  have h4 := Nat.choose_mul_factorial_mul_factorial hjk
  have hsub : N - j - (k - j) = N - k := by omega
  rw [hsub] at h1
  have hpos : 0 < (N - j).factorial * (k - j).factorial * (N - k).factorial * j.factorial := by
    positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    (N - j).choose (k - j) * N.choose j *
        ((N - j).factorial * (k - j).factorial * (N - k).factorial * j.factorial)
        = ((N - j).choose (k - j) * (k - j).factorial * (N - k).factorial) *
            (N.choose j * j.factorial * (N - j).factorial) := by ring
    _ = (N - j).factorial * N.factorial := by rw [h1, h2]
    _ = (N.choose k * k.factorial * (N - k).factorial) * (N - j).factorial := by rw [h3, mul_comm]
    _ = N.choose k * (k.choose j * j.factorial * (k - j).factorial) *
          (N - k).factorial * (N - j).factorial := by rw [h4]
    _ = N.choose k * k.choose j *
          ((N - j).factorial * (k - j).factorial * (N - k).factorial * j.factorial) := by ring

private lemma pow_dvd_term {p r m k j : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hq : 3 ≤ p ^ r)
    (hm : 2 ≤ m) (hk : k ≤ (p ^ r) ^ m - 6) (hj1 : 1 ≤ j) (hjA : j ≤ (p ^ r) ^ (m - 1) - 3)
    (hjk : j ≤ k) :
    p ^ (padicValNat p (((p ^ r) ^ m - 6).choose k) + 1) ∣
      (p ^ r) ^ j * ((p ^ r) ^ (m - 1) - 3).choose j *
        ((p ^ r) ^ m - 6 - j).choose (k - j) := by
  have : Fact p.Prime := ⟨hp⟩
  set q := p ^ r
  set A := q ^ (m - 1) - 3
  set N := q ^ m - 6
  have hjN : j ≤ N := le_trans hjk hk
  have hposA : A.choose j ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hjA)
  have hposN : N.choose j ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hjN)
  have hposNk : N.choose k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hk)
  have hposkj : k.choose j ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hjk)
  have hposSub : (N - j).choose (k - j) ≠ 0 :=
    Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hqpow_ne : q ^ j ≠ 0 := by
    have : q ≠ 0 := by omega
    exact pow_ne_zero j this
  have hterm_ne : q ^ j * A.choose j * (N - j).choose (k - j) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hqpow_ne hposA) hposSub
  refine (padicValNat_dvd_iff_le hterm_ne).mpr ?_
  have hrel : padicValNat p ((N - j).choose (k - j)) + padicValNat p (N.choose j) =
      padicValNat p (N.choose k) + padicValNat p (k.choose j) := by
    have h := congrArg (padicValNat p) (choose_mul_choose_eq N k j hjk hk)
    rwa [padicValNat.mul hposSub hposN, padicValNat.mul hposNk hposkj] at h
  have hval_term : padicValNat p (q ^ j * A.choose j * (N - j).choose (k - j)) =
      j * r + padicValNat p (A.choose j) + padicValNat p ((N - j).choose (k - j)) := by
    rw [padicValNat.mul (mul_ne_zero hqpow_ne hposA) hposSub,
      padicValNat.mul hqpow_ne hposA,
      show q ^ j = p ^ (r * j) by rw [← pow_mul],
      padicValNat.prime_pow, mul_comm r j]
  have hlt : padicValNat p (N.choose j) < j * r + padicValNat p (A.choose j) :=
    padicValNat_choose_lt hp hr hq hm hj1 hjA
  omega

private lemma finsupp_eq_iff_pair {a b c d : ℕ} :
    (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) =
      (Finsupp.single (0 : Fin 2) c + Finsupp.single (1 : Fin 2) d) ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp [Finsupp.add_apply] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma coeff_X0_sub_X1_pow (n a b : ℕ) :
    coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b)
      ((X 0 - X 1 : MvPolynomial (Fin 2) ℤ) ^ n) =
    if a + b = n then (-1 : ℤ) ^ b * (n.choose b : ℤ) else 0 := by
  rw [sub_eq_add_neg, add_pow]
  rw [coeff_sum]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b)
        ((X 0 : MvPolynomial (Fin 2) ℤ) ^ i * (-X 1 : MvPolynomial (Fin 2) ℤ) ^ (n - i) *
          (n.choose i : MvPolynomial (Fin 2) ℤ)) =
      if i = a ∧ n - i = b then (-1 : ℤ) ^ b * (n.choose b : ℤ) else 0 := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hneg : (-X 1 : MvPolynomial (Fin 2) ℤ) ^ (n - i) =
        C ((-1 : ℤ) ^ (n - i)) * (X 1 : MvPolynomial (Fin 2) ℤ) ^ (n - i) := by
      rw [show (-X 1 : MvPolynomial (Fin 2) ℤ) = C (-1 : ℤ) * X 1 by simp, mul_pow, map_pow]
    rw [hneg, show (n.choose i : MvPolynomial (Fin 2) ℤ) = C (n.choose i : ℤ) by simp]
    have hrw : (X 0 : MvPolynomial (Fin 2) ℤ) ^ i *
        (C ((-1 : ℤ) ^ (n - i)) * (X 1 : MvPolynomial (Fin 2) ℤ) ^ (n - i)) *
        C (n.choose i : ℤ) =
        monomial (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) (n - i))
          ((-1 : ℤ) ^ (n - i) * (n.choose i : ℤ)) := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial]
      calc
        monomial (Finsupp.single (0 : Fin 2) i) 1 *
            (C ((-1 : ℤ) ^ (n - i)) * monomial (Finsupp.single (1 : Fin 2) (n - i)) 1) *
            C (n.choose i : ℤ)
            = C ((-1 : ℤ) ^ (n - i) * (n.choose i : ℤ)) *
                (monomial (Finsupp.single (0 : Fin 2) i) 1 *
                  monomial (Finsupp.single (1 : Fin 2) (n - i)) 1) := by
                  rw [map_mul]; ring
        _ = C ((-1 : ℤ) ^ (n - i) * (n.choose i : ℤ)) *
                monomial (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) (n - i)) 1 := by
                  rw [monomial_mul, mul_one]
        _ = monomial (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) (n - i))
                ((-1 : ℤ) ^ (n - i) * (n.choose i : ℤ)) := by
                  rw [C_mul_monomial, mul_one]
    rw [hrw, coeff_monomial]
    by_cases hcond : i = a ∧ n - i = b
    · rw [if_pos (finsupp_eq_iff_pair.mpr hcond), if_pos hcond]
      rcases hcond with ⟨rfl, hb⟩
      have hsym : n.choose i = n.choose b := by
        rw [← hb, Nat.choose_symm hi']
      rw [hb, hsym]
    · rw [if_neg (mt finsupp_eq_iff_pair.mp hcond), if_neg hcond]
  rw [Finset.sum_congr rfl hterm]
  by_cases hab : a + b = n
  · rw [if_pos hab]
    have ha_mem : a ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single a]
    · simp [show n - a = b by omega]
    · intro i _ hia
      simp [hia]
    · intro h; exact absurd ha_mem h
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [if_neg]
    intro ⟨h1, h2⟩
    omega

private lemma coeff_F_eq_sum (q m k : ℕ) (hq : 3 ≤ q) (hm : 2 ≤ m) (hk : k ≤ q ^ m - 6) :
    coeff (Finsupp.single 0 (q ^ m - k - 6) + Finsupp.single 1 k)
      (OMA.S_yamaguchi_jacobi_coefficient_nonvanishing.F q m) =
    ∑ j ∈ Finset.range (min (q ^ (m - 1) - 3) k + 1),
      (-1 : ℤ) ^ (k - j) * ((q ^ m - 6 - j).choose (k - j) : ℤ) *
        ((q ^ (m - 1) - 3).choose j : ℤ) * (q : ℤ) ^ j := by
  unfold OMA.S_yamaguchi_jacobi_coefficient_nonvanishing.F
  set A := q ^ (m - 1) - 3 with hAdef
  set B := (q - 1) * q ^ (m - 1) - 3 with hBdef
  set N := q ^ m - 6 with hNdef
  have hqm1 : q ≤ q ^ (m - 1) := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hqm_eq : q ^ m = q * q ^ (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hAB : A + B = N := by
    have hmul : (q - 1) * q ^ (m - 1) + q ^ (m - 1) = q * q ^ (m - 1) := by
      have h1 : 1 ≤ q := by omega
      calc (q - 1) * q ^ (m - 1) + q ^ (m - 1)
          = ((q - 1) + 1) * q ^ (m - 1) := by ring
        _ = q * q ^ (m - 1) := by rw [Nat.sub_add_cancel h1]
    have hBge : 3 ≤ (q - 1) * q ^ (m - 1) := by
      have : 2 * 3 ≤ (q - 1) * q ^ (m - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    omega
  have hrew : (X 0 + C ((q : ℤ) - 1) * X 1 : MvPolynomial (Fin 2) ℤ) =
      (X 0 - X 1) + C (q : ℤ) * X 1 := by
    rw [map_sub, map_one]; ring
  rw [hrew, add_pow, Finset.sum_mul, coeff_sum]
  have hterm : ∀ j ∈ Finset.range (A + 1),
      coeff (Finsupp.single (0 : Fin 2) (N - k) + Finsupp.single (1 : Fin 2) k)
        ((X 0 - X 1 : MvPolynomial (Fin 2) ℤ) ^ j *
          (C (q : ℤ) * X 1) ^ (A - j) * (A.choose j : MvPolynomial (Fin 2) ℤ) *
          (X 0 - X 1) ^ B) =
      if A - j ≤ k then
        (-1 : ℤ) ^ (k - (A - j)) * ((N - (A - j)).choose (k - (A - j)) : ℤ) *
          ((A.choose (A - j) : ℤ) * (q : ℤ) ^ (A - j))
      else 0 := by
    intro j hj
    have hj' : j ≤ A := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hrw : (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) ^ j *
        (C (q : ℤ) * X 1) ^ (A - j) * (A.choose j : MvPolynomial (Fin 2) ℤ) *
        (X 0 - X 1) ^ B =
        C ((A.choose j : ℤ) * (q : ℤ) ^ (A - j)) *
          ((X 1 : MvPolynomial (Fin 2) ℤ) ^ (A - j) * (X 0 - X 1) ^ (j + B)) := by
      rw [mul_pow, ← map_pow, show (A.choose j : MvPolynomial (Fin 2) ℤ) = C (A.choose j : ℤ) by simp,
        map_mul, pow_add]
      ring
    rw [hrw, coeff_C_mul, X_pow_eq_monomial, mul_comm (monomial _ _), coeff_mul_monomial']
    have hle_iff : Finsupp.single (1 : Fin 2) (A - j) ≤
        Finsupp.single (0 : Fin 2) (N - k) + Finsupp.single (1 : Fin 2) k ↔ A - j ≤ k := by
      constructor
      · intro h
        have h1 := h 1
        simp [Finsupp.add_apply] at h1
        omega
      · intro h i
        fin_cases i <;> simp [Finsupp.add_apply, h]
    by_cases hle : A - j ≤ k
    · rw [if_pos (hle_iff.mpr hle), if_pos hle]
      have hsub : (Finsupp.single (0 : Fin 2) (N - k) + Finsupp.single (1 : Fin 2) k) -
          Finsupp.single (1 : Fin 2) (A - j) =
          Finsupp.single (0 : Fin 2) (N - k) + Finsupp.single (1 : Fin 2) (k - (A - j)) := by
        ext i; fin_cases i <;> simp [Finsupp.add_apply, Finsupp.tsub_apply]
      rw [hsub, coeff_X0_sub_X1_pow]
      rw [if_pos (by omega)]
      rw [show j + B = N - (A - j) by omega, Nat.choose_symm hj']
      ring
    · rw [if_neg (mt hle_iff.mp hle), if_neg hle, mul_zero]
  have hNk : q ^ m - k - 6 = N - k := by omega
  rw [hNk, Finset.sum_congr rfl hterm]
  -- Reverse index j ↦ A - j
  rw [← Finset.sum_range_reflect]
  have hrefl : ∑ i ∈ Finset.range (A + 1),
      (if A - (A + 1 - 1 - i) ≤ k then
        (-1 : ℤ) ^ (k - (A - (A + 1 - 1 - i))) *
          ((N - (A - (A + 1 - 1 - i))).choose (k - (A - (A + 1 - 1 - i))) : ℤ) *
          ((A.choose (A - (A + 1 - 1 - i)) : ℤ) * (q : ℤ) ^ (A - (A + 1 - 1 - i)))
      else 0) =
      ∑ i ∈ Finset.range (A + 1),
        if i ≤ k then
          (-1 : ℤ) ^ (k - i) * ((N - i).choose (k - i) : ℤ) *
            ((A.choose i : ℤ)) * (q : ℤ) ^ i
        else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ A := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hidx : A - (A + 1 - 1 - i) = i := by omega
    rw [hidx]
    by_cases hik : i ≤ k
    · rw [if_pos hik, if_pos hik]; ring
    · rw [if_neg hik, if_neg hik]
  have hfilter : ∑ i ∈ Finset.range (A + 1),
      (if i ≤ k then
        (-1 : ℤ) ^ (k - i) * ((N - i).choose (k - i) : ℤ) * (A.choose i : ℤ) * (q : ℤ) ^ i
      else 0) =
      ∑ i ∈ Finset.range (min A k + 1),
        (-1 : ℤ) ^ (k - i) * ((N - i).choose (k - i) : ℤ) * (A.choose i : ℤ) * (q : ℤ) ^ i := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  calc
    ∑ x ∈ Finset.range (A + 1),
        (if A - (A + 1 - 1 - x) ≤ k then
          (-1 : ℤ) ^ (k - (A - (A + 1 - 1 - x))) *
            ((N - (A - (A + 1 - 1 - x))).choose (k - (A - (A + 1 - 1 - x))) : ℤ) *
            ((A.choose (A - (A + 1 - 1 - x)) : ℤ) * (q : ℤ) ^ (A - (A + 1 - 1 - x)))
        else 0)
        = _ := hrefl
    _ = _ := hfilter

end OMA.YamaguchiProof

theorem OMA.solution : type_of% @OMA.S_yamaguchi_jacobi_coefficient_nonvanishing.main := by
  intro q m k hpp hq hm hk
  obtain ⟨p, r, hp_prime, hr_pos, hqeq⟩ := hpp
  have hp : p.Prime := Nat.prime_iff.mpr hp_prime
  have : Fact p.Prime := ⟨hp⟩
  rw [OMA.YamaguchiProof.coeff_F_eq_sum q m k hq hm hk]
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  set v := padicValNat p ((q ^ m - 6).choose k) with hvdef
  set M := min (q ^ (m - 1) - 3) k with hMdef
  set rest : ℤ := ∑ j ∈ Finset.range M,
    (-1 : ℤ) ^ (k - (j + 1)) * ((q ^ m - 6 - (j + 1)).choose (k - (j + 1)) : ℤ) *
      ((q ^ (m - 1) - 3).choose (j + 1) : ℤ) * (q : ℤ) ^ (j + 1)
  have hdvd_rest : ((p ^ (v + 1) : ℕ) : ℤ) ∣ rest := by
    refine Finset.dvd_sum fun j hj => ?_
    have hj_lt : j < M := Finset.mem_range.mp hj
    have hjA : j + 1 ≤ q ^ (m - 1) - 3 := by omega
    have hjk : j + 1 ≤ k := by omega
    have hnat : p ^ (v + 1) ∣
        q ^ (j + 1) * (q ^ (m - 1) - 3).choose (j + 1) *
          (q ^ m - 6 - (j + 1)).choose (k - (j + 1)) := by
      have h := OMA.YamaguchiProof.pow_dvd_term hp hr_pos (by rwa [hqeq]) hm
        (by rwa [hqeq]) (by omega) (by rwa [hqeq]) hjk
      rwa [hqeq] at h
    have hint : ((p ^ (v + 1) : ℕ) : ℤ) ∣
        (((q ^ (j + 1) * (q ^ (m - 1) - 3).choose (j + 1) *
          (q ^ m - 6 - (j + 1)).choose (k - (j + 1)) : ℕ) : ℤ)) :=
      Int.natCast_dvd_natCast.mpr hnat
    have heq : (-1 : ℤ) ^ (k - (j + 1)) * ((q ^ m - 6 - (j + 1)).choose (k - (j + 1)) : ℤ) *
        ((q ^ (m - 1) - 3).choose (j + 1) : ℤ) * (q : ℤ) ^ (j + 1) =
        (-1 : ℤ) ^ (k - (j + 1)) *
          ((q ^ (j + 1) * (q ^ (m - 1) - 3).choose (j + 1) *
            (q ^ m - 6 - (j + 1)).choose (k - (j + 1)) : ℕ) : ℤ) := by
      push_cast; ring
    rw [heq]
    exact dvd_mul_of_dvd_right hint _
  intro hzero
  have hdvd_lead : ((p ^ (v + 1) : ℕ) : ℤ) ∣ (-1 : ℤ) ^ k * ((q ^ m - 6).choose k : ℤ) := by
    have : (-1 : ℤ) ^ k * ((q ^ m - 6).choose k : ℤ) = -rest := by linarith
    rw [this]
    exact dvd_neg.mpr hdvd_rest
  have hdvd_choose_int : ((p ^ (v + 1) : ℕ) : ℤ) ∣ ((q ^ m - 6).choose k : ℤ) := by
    have hmul : ((-1 : ℤ) ^ k) * ((-1 : ℤ) ^ k * ((q ^ m - 6).choose k : ℤ)) =
        ((q ^ m - 6).choose k : ℤ) := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    rw [← hmul]
    exact dvd_mul_of_dvd_right hdvd_lead _
  have hdvd_choose : p ^ (v + 1) ∣ (q ^ m - 6).choose k :=
    Int.natCast_dvd_natCast.mp hdvd_choose_int
  have hpos : (q ^ m - 6).choose k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hk)
  have hle : v + 1 ≤ padicValNat p ((q ^ m - 6).choose k) :=
    (padicValNat_dvd_iff_le hpos).mp hdvd_choose
  omega
