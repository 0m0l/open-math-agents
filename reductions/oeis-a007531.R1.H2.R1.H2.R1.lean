import OMAReductions.R_oeis_a007531_R1_H2_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# Reduction oeis-a007531.R1.H2.R1.H2.R1: Coprime odd-part factorization and mod-12 split

For `n ≡ 1 (mod 4)` with `4096 < k`, `k + 1 < n`, `(n - 1).factorization 2 + 1 = v_2(k!)`,
and `n^3 - n = k!`, we establish the exact coprime factorization:
  `n - 1 = 2 ^ (v - 1) * A`,  `n + 1 = 2 * C`,
where `v = k.factorial.factorization 2`, `A, n, C` are odd, positive, pairwise coprime,
and `A * n * C = k! / 2 ^ v`.

From this we prove unconditionally:
1. **Prime-power concentration**: for every odd prime `p ≤ k`, `p ^ (v_p(k!))` divides
   one of `A, n, C` and satisfies `p ^ (v_p(k!)) ≤ n`.
2. **Dyadic size lower bound**: `v < k`, `8 ^ k < k!`, hence `2 ^ k < n` and `5 ≤ A`.
3. **Mod-12 split** (equivalently, which factor carries `3 ^ (v_3(k!))`):
   - `H1`: `n % 12 = 1` (`3 ^ (v_3(k!)) ∣ A`),
   - `H2`: `n % 12 = 9` (`3 ^ (v_3(k!)) ∣ n`),
   - `H3`: `n % 12 = 5` (`3 ^ (v_3(k!)) ∣ C`).
-/

namespace OMA.R_oeis_a007531_R1_H2_R1_H2_R1

/-- For every `k ≥ 24`, `8 ^ k < k!`. -/
private theorem eight_pow_lt_factorial : ∀ k : ℕ, 24 ≤ k → 8 ^ k < k.factorial := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    rw [pow_succ, Nat.factorial_succ]
    calc
      8 ^ m * 8 < m.factorial * 8 := Nat.mul_lt_mul_of_pos_right ih (by norm_num)
      _ ≤ m.factorial * (m + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (m + 1) * m.factorial := Nat.mul_comm _ _

/-- Elementary upper bound `v_2(k!) < k` for `k ≥ 1`. -/
private theorem v2_factorial_lt (k : ℕ) (hk : 0 < k) : k.factorial.factorization 2 < k := by
  have hle : k.factorial.factorization 2 = ∑ i ∈ Finset.Ico 1 k, k / 2 ^ i := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hlog : Nat.log 2 k < k := Nat.log_lt_of_lt_pow (by omega) Nat.lt_two_pow_self
    have h := padicValNat_factorial (p := 2) (n := k) (b := k) hlog
    rw [Nat.factorization_def _ Nat.prime_two]
    exact h
  rw [hle]
  have hsum :
      ∀ m : ℕ, (∑ i ∈ Finset.Ico 1 m, k / 2 ^ i) * 2 ^ (m - 1) ≤ (2 ^ (m - 1) - 1) * k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp
      · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m), add_mul]
        have hm_eq : m = (m - 1) + 1 := by omega
        have hpow_split : 2 ^ m = 2 ^ (m - 1) * 2 := by
          conv_lhs => rw [hm_eq, pow_succ]
        have h1 :
            (∑ i ∈ Finset.Ico 1 m, k / 2 ^ i) * 2 ^ m ≤ (2 ^ (m - 1) - 1) * k * 2 := by
          calc
            (∑ i ∈ Finset.Ico 1 m, k / 2 ^ i) * 2 ^ m
                = (∑ i ∈ Finset.Ico 1 m, k / 2 ^ i) * 2 ^ (m - 1) * 2 := by rw [hpow_split]; ring
            _ ≤ (2 ^ (m - 1) - 1) * k * 2 := Nat.mul_le_mul_right 2 ih
        have h2 : k / 2 ^ m * 2 ^ m ≤ k := Nat.div_mul_le_self k (2 ^ m)
        have hpow_ge : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow (m - 1) 2 (by norm_num)
        have hsub : (2 ^ m - 1) * k = (2 ^ (m - 1) - 1) * k * 2 + k := by
          rw [hpow_split]
          zify [hpow_ge, show 1 ≤ 2 ^ (m - 1) * 2 by omega]
          ring
        change (∑ i ∈ Finset.Ico 1 m, k / 2 ^ i) * 2 ^ m + k / 2 ^ m * 2 ^ m ≤ (2 ^ m - 1) * k
        omega
  have hbound := hsum k
  have hpow_pos : 0 < 2 ^ (k - 1) := by positivity
  have hlt : (2 ^ (k - 1) - 1) * k < 2 ^ (k - 1) * k :=
    Nat.mul_lt_mul_of_pos_right (by omega) hk
  have hmul : (∑ i ∈ Finset.Ico 1 k, k / 2 ^ i) * 2 ^ (k - 1) < k * 2 ^ (k - 1) := by
    calc
      (∑ i ∈ Finset.Ico 1 k, k / 2 ^ i) * 2 ^ (k - 1) ≤ (2 ^ (k - 1) - 1) * k := hbound
      _ < 2 ^ (k - 1) * k := hlt
      _ = k * 2 ^ (k - 1) := Nat.mul_comm _ _
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem cubic_triple_eq (n : ℕ) (hn : 0 < n) : n ^ 3 - n = (n - 1) * n * (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have expand : (m + 1) ^ 3 = m * (m + 1) * (m + 2) + (m + 1) := by ring
  change (m + 1) ^ 3 - (m + 1) = (m + 1 - 1) * (m + 1) * (m + 1 + 1)
  rw [Nat.add_sub_cancel, expand, Nat.add_sub_cancel]

private theorem build_coprime_triple {n k : ℕ}
    (hk : 4096 < k) (hn : k + 1 < n) (hmod4 : n % 4 = 1)
    (hv2 : (n - 1).factorization 2 + 1 = k.factorial.factorization 2)
    (heq : n ^ 3 - n = k.factorial) :
    ∃ A C : ℕ,
      A % 2 = 1 ∧ C % 2 = 1 ∧ 5 ≤ A ∧ 0 < C ∧
      n - 1 = 2 ^ (k.factorial.factorization 2 - 1) * A ∧
      n + 1 = 2 * C ∧
      Nat.Coprime A n ∧ Nat.Coprime n C ∧ Nat.Coprime A C ∧
      A * n * C = k.factorial / 2 ^ k.factorial.factorization 2 ∧
      2 ^ k < n ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ k →
        (p ^ k.factorial.factorization p ∣ A ∨
         p ^ k.factorial.factorization p ∣ n ∨
         p ^ k.factorial.factorization p ∣ C) ∧
        p ^ k.factorial.factorization p ≤ n) := by
  set v := k.factorial.factorization 2 with hv_def
  set A := (n - 1) / 2 ^ (v - 1) with hA_def
  set C := (n + 1) / 2 with hC_def
  have htriple : (n - 1) * n * (n + 1) = k.factorial := by
    rw [← cubic_triple_eq n (by omega), heq]
  have hv_pos : 1 ≤ v := by omega
  have hv_eq_sub : (n - 1).factorization 2 = v - 1 := by omega
  have h2dvd_sub : 2 ^ (v - 1) ∣ n - 1 := by
    rw [← hv_eq_sub]
    exact Nat.ordProj_dvd (n - 1) 2
  have hn_sub : n - 1 = 2 ^ (v - 1) * A := (Nat.mul_div_cancel' h2dvd_sub).symm
  have hn_add : n + 1 = 2 * C := by omega
  have hA_odd : A % 2 = 1 := by
    by_contra h
    have h2A : 2 ∣ A := by omega
    have hdvd : 2 ^ v ∣ n - 1 := by
      have : 2 ^ v = 2 ^ (v - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hv_pos]
      rw [this, hn_sub]
      exact Nat.mul_dvd_mul_left _ h2A
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : n - 1 ≠ 0)).mp hdvd
    omega
  have hC_odd : C % 2 = 1 := by omega
  have hC_pos : 0 < C := by omega
  have hA_pos : 0 < A := by
    by_contra h
    have : A = 0 := Nat.eq_zero_of_not_pos h
    rw [this, mul_zero] at hn_sub
    omega
  have hcop_nm1_n : Nat.Coprime (n - 1) n := by
    have : n = (n - 1) + 1 := by omega
    rw [this]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hcop_n_np1 : Nat.Coprime n (n + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hcop_An : Nat.Coprime A n :=
    hcop_nm1_n.coprime_dvd_left ⟨2 ^ (v - 1), by rw [mul_comm]; exact hn_sub⟩
  have hcop_nC : Nat.Coprime n C :=
    hcop_n_np1.coprime_dvd_right ⟨2, by rw [mul_comm]; exact hn_add⟩
  have hcop_AC : Nat.Coprime A C := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    have hd1 : Nat.gcd A C ∣ n - 1 :=
      dvd_trans (Nat.gcd_dvd_left A C) ⟨2 ^ (v - 1), by rw [mul_comm]; exact hn_sub⟩
    have hd2 : Nat.gcd A C ∣ n + 1 :=
      dvd_trans (Nat.gcd_dvd_right A C) ⟨2, by rw [mul_comm]; exact hn_add⟩
    have hdsub : Nat.gcd A C ∣ (n + 1) - (n - 1) := Nat.dvd_sub hd2 hd1
    have h2eq : (n + 1) - (n - 1) = 2 := by omega
    rw [h2eq] at hdsub
    have hgcd_le : Nat.gcd A C ≤ 2 := Nat.le_of_dvd (by norm_num) hdsub
    have hgcd_odd : Nat.gcd A C % 2 = 1 := by
      by_contra h
      have h2g : 2 ∣ Nat.gcd A C := by omega
      have h2A : 2 ∣ A := dvd_trans h2g (Nat.gcd_dvd_left A C)
      omega
    omega
  have hprod : A * n * C = k.factorial / 2 ^ v := by
    have hk_dvd : 2 ^ v ∣ k.factorial := Nat.ordProj_dvd k.factorial 2
    have hpow_mul : 2 ^ v * (A * n * C) = k.factorial := by
      rw [← htriple, hn_sub, hn_add]
      have hv_split : 2 ^ v = 2 ^ (v - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hv_pos]
      rw [hv_split]
      ring
    exact Nat.mul_left_cancel (by positivity : 0 < 2 ^ v)
      (by rw [hpow_mul, Nat.mul_div_cancel' hk_dvd])
  have hn_gt_pow : 2 ^ k < n := by
    have h8 : 8 ^ k < k.factorial := eight_pow_lt_factorial k (by omega)
    have h8eq : (2 ^ k) ^ 3 = 8 ^ k := by
      rw [← pow_mul, mul_comm k 3, pow_mul]; norm_num
    by_contra hle
    push Not at hle
    have hcube : n ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left hle 3
    omega
  have hA_ge5 : 5 ≤ A := by
    have hv_lt : v < k := v2_factorial_lt k (by omega)
    have hpow_le : 2 ^ (v - 1) ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul_le : 2 ^ k ≤ 2 ^ (v - 1) * A := by omega
    have h4 : 4 * 2 ^ (k - 2) = 2 ^ k := by
      have hk2 : k = k - 2 + 2 := by omega
      conv_rhs => rw [hk2, pow_add]
      ring
    have hmul2 : 4 * 2 ^ (k - 2) ≤ 2 ^ (k - 2) * A := by
      calc
        4 * 2 ^ (k - 2) = 2 ^ k := h4
        _ ≤ 2 ^ (v - 1) * A := hmul_le
        _ ≤ 2 ^ (k - 2) * A := Nat.mul_le_mul_right A hpow_le
    have h4le : 4 ≤ A :=
      Nat.le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 2 ^ (k - 2))
    omega
  have hprime_conc : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ k →
      (p ^ k.factorial.factorization p ∣ A ∨
       p ^ k.factorial.factorization p ∣ n ∨
       p ^ k.factorial.factorization p ∣ C) ∧
      p ^ k.factorial.factorization p ≤ n := by
    intro p hp hp2 _hpk
    set e := k.factorial.factorization p
    have hdvd_k : p ^ e ∣ k.factorial := Nat.ordProj_dvd k.factorial p
    have hcop_p2 : Nat.Coprime (p ^ e) (2 ^ v) :=
      ((hp.coprime_iff_not_dvd).mpr
        (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))).pow e v
    have hdvd_odd : p ^ e ∣ A * n * C := by
      rw [hprod]
      have hk_split : k.factorial = 2 ^ v * (k.factorial / 2 ^ v) :=
        (Nat.mul_div_cancel' (Nat.ordProj_dvd k.factorial 2)).symm
      rw [hk_split] at hdvd_k
      exact hcop_p2.dvd_of_dvd_mul_left hdvd_k
    have hdvd_or : p ^ e ∣ A ∨ p ^ e ∣ n ∨ p ^ e ∣ C := by
      by_cases hpA : p ∣ A
      · left
        have hncn : ¬ p ∣ n := fun hpn => by
          have := Nat.dvd_gcd hpA hpn
          rw [Nat.coprime_iff_gcd_eq_one.mp hcop_An] at this
          exact hp.not_dvd_one this
        have hncC : ¬ p ∣ C := fun hC => by
          have := Nat.dvd_gcd hpA hC
          rw [Nat.coprime_iff_gcd_eq_one.mp hcop_AC] at this
          exact hp.not_dvd_one this
        have hcop_nC' : Nat.Coprime (p ^ e) (n * C) :=
          ((hp.coprime_iff_not_dvd.mpr hncn).mul_right
            (hp.coprime_iff_not_dvd.mpr hncC)).pow_left e
        rw [mul_assoc] at hdvd_odd
        exact hcop_nC'.dvd_of_dvd_mul_right hdvd_odd
      · by_cases hpn : p ∣ n
        · right; left
          have hncC : ¬ p ∣ C := fun hC => by
            have := Nat.dvd_gcd hpn hC
            rw [Nat.coprime_iff_gcd_eq_one.mp hcop_nC] at this
            exact hp.not_dvd_one this
          have hcop_AC' : Nat.Coprime (p ^ e) (A * C) :=
            ((hp.coprime_iff_not_dvd.mpr hpA).mul_right
              (hp.coprime_iff_not_dvd.mpr hncC)).pow_left e
          have hcomm : A * n * C = n * (A * C) := by ring
          rw [hcomm] at hdvd_odd
          exact hcop_AC'.dvd_of_dvd_mul_right hdvd_odd
        · right; right
          have hcop_An' : Nat.Coprime (p ^ e) (A * n) :=
            ((hp.coprime_iff_not_dvd.mpr hpA).mul_right
              (hp.coprime_iff_not_dvd.mpr hpn)).pow_left e
          exact hcop_An'.dvd_of_dvd_mul_left hdvd_odd
    have hle_n : p ^ e ≤ n := by
      rcases hdvd_or with hA | hn_d | hC
      · have hleA : p ^ e ≤ A := Nat.le_of_dvd hA_pos hA
        have hAle : A ≤ n - 1 := by
          rw [hn_sub]
          exact Nat.le_mul_of_pos_left A (by positivity)
        omega
      · exact Nat.le_of_dvd (by omega) hn_d
      · have hleC : p ^ e ≤ C := Nat.le_of_dvd hC_pos hC
        omega
    exact ⟨hdvd_or, hle_n⟩
  exact ⟨A, C, hA_odd, hC_odd, hA_ge5, hC_pos, hn_sub, hn_add,
    hcop_An, hcop_nC, hcop_AC, hprod, hn_gt_pow, hprime_conc⟩

/-- Case `n ≡ 1 (mod 12)`: `3 ^ v_3(k!)` divides the left factor `A`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 4096 < k → k + 1 < n → n % 12 = 1 →
    (∃ A C : ℕ,
      A % 2 = 1 ∧ C % 2 = 1 ∧ 5 ≤ A ∧ 0 < C ∧
      n - 1 = 2 ^ (k.factorial.factorization 2 - 1) * A ∧
      n + 1 = 2 * C ∧
      Nat.Coprime A n ∧ Nat.Coprime n C ∧ Nat.Coprime A C ∧
      A * n * C = k.factorial / 2 ^ k.factorial.factorization 2 ∧
      2 ^ k < n ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ k →
        (p ^ k.factorial.factorization p ∣ A ∨
         p ^ k.factorial.factorization p ∣ n ∨
         p ^ k.factorial.factorization p ∣ C) ∧
        p ^ k.factorial.factorization p ≤ n)) →
    n ^ 3 - n ≠ k.factorial

/-- Case `n ≡ 9 (mod 12)`: `3 ^ v_3(k!)` divides the middle factor `n`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 4096 < k → k + 1 < n → n % 12 = 9 →
    (∃ A C : ℕ,
      A % 2 = 1 ∧ C % 2 = 1 ∧ 5 ≤ A ∧ 0 < C ∧
      n - 1 = 2 ^ (k.factorial.factorization 2 - 1) * A ∧
      n + 1 = 2 * C ∧
      Nat.Coprime A n ∧ Nat.Coprime n C ∧ Nat.Coprime A C ∧
      A * n * C = k.factorial / 2 ^ k.factorial.factorization 2 ∧
      2 ^ k < n ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ k →
        (p ^ k.factorial.factorization p ∣ A ∨
         p ^ k.factorial.factorization p ∣ n ∨
         p ^ k.factorial.factorization p ∣ C) ∧
        p ^ k.factorial.factorization p ≤ n)) →
    n ^ 3 - n ≠ k.factorial

/-- Case `n ≡ 5 (mod 12)`: `3 ^ v_3(k!)` divides the right factor `C = (n + 1) / 2`. -/
def H3 : Prop :=
  ∀ n k : ℕ, 4096 < k → k + 1 < n → n % 12 = 5 →
    (∃ A C : ℕ,
      A % 2 = 1 ∧ C % 2 = 1 ∧ 5 ≤ A ∧ 0 < C ∧
      n - 1 = 2 ^ (k.factorial.factorization 2 - 1) * A ∧
      n + 1 = 2 * C ∧
      Nat.Coprime A n ∧ Nat.Coprime n C ∧ Nat.Coprime A C ∧
      A * n * C = k.factorial / 2 ^ k.factorial.factorization 2 ∧
      2 ^ k < n ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ k →
        (p ^ k.factorial.factorization p ∣ A ∨
         p ^ k.factorial.factorization p ∣ n ∨
         p ^ k.factorial.factorization p ∣ C) ∧
        p ^ k.factorial.factorization p ≤ n)) →
    n ^ 3 - n ≠ k.factorial

theorem main : H1 → H2 → H3 → OMA.R_oeis_a007531_R1_H2_R1.H2 := by
  intro h1 h2 h3 n k hk hn hmod4 hv2 heq
  have ht := build_coprime_triple hk hn hmod4 hv2 heq
  have h12 : n % 12 = 1 ∨ n % 12 = 9 ∨ n % 12 = 5 := by omega
  rcases h12 with hm | hm | hm
  · exact h1 n k hk hn hm ht heq
  · exact h2 n k hk hn hm ht heq
  · exact h3 n k hk hn hm ht heq

end OMA.R_oeis_a007531_R1_H2_R1_H2_R1
