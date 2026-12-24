import OMAReductions.R_oeis_a007531_R1_H2_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

namespace OMA.R_oeis_a007531_R1_H2_R1_H1_R1

-- 1. Factor n^3 - n as the product of three consecutive integers.
private lemma factor_eq {n : ℕ} (hn : 1 ≤ n) :
    (n - 1) * n * (n + 1) = n ^ 3 - n := by
  have h1 : (n - 1) * n * (n + 1) + n = n ^ 3 := by
    zify [hn]
    ring
  omega

-- 2. For even n >= 2, the three factors n - 1, n, n + 1 are pairwise coprime.
private lemma pairwise_coprime_even {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    (n - 1).Coprime n ∧ n.Coprime (n + 1) ∧ (n - 1).Coprime (n + 1) := by
  have h1 : (n - 1).Coprime n := by
    have h := (Nat.coprime_self_add_right (m := n - 1) (n := 1)).mpr (Nat.coprime_one_right _)
    rwa [Nat.sub_add_cancel (by omega)] at h
  have h2 : n.Coprime (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have h3 : (n - 1).Coprime (n + 1) := by
    have hsub : n + 1 = (n - 1) + 2 := by omega
    rw [hsub, Nat.coprime_self_add_right]
    rcases he with ⟨m, rfl⟩
    have hodd : Odd (m + m - 1) := ⟨m - 1, by omega⟩
    exact hodd.coprime_two_right
  exact ⟨h1, h2, h3⟩

-- 3. Prime-power partition: for every prime p <= k, p^(v_p(k!)) divides one of n-1, n, n+1.
private lemma prime_power_partition {n k p : ℕ}
    (hn : 2 ≤ n) (he : Even n) (hp : p.Prime)
    (heq : n ^ 3 - n = k.factorial) :
    p ^ (k.factorial.factorization p) ∣ n - 1 ∨
      p ^ (k.factorial.factorization p) ∣ n ∨
      p ^ (k.factorial.factorization p) ∣ n + 1 := by
  rcases pairwise_coprime_even hn he with ⟨h12, h23, h13⟩
  have hfac : (n - 1) * n * (n + 1) = k.factorial := by
    rw [factor_eq (by omega), heq]
  have hd : p ^ (k.factorial.factorization p) ∣ (n - 1) * n * (n + 1) := by
    rw [hfac]
    exact Nat.ordProj_dvd k.factorial p
  have h12_3 : ((n - 1) * n).Coprime (n + 1) := h13.mul_left h23
  have hd_or : ∀ {a b : ℕ}, a.Coprime b → p ^ (k.factorial.factorization p) ∣ a * b →
      p ^ (k.factorial.factorization p) ∣ a ∨ p ^ (k.factorial.factorization p) ∣ b := by
    intro a b hab hdab
    by_cases hpa : p ∣ a
    · left
      have hnb : ¬ (p ∣ b) := fun hpb =>
        hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
      exact (Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr hnb)).dvd_of_dvd_mul_right
        hdab
    · right
      exact (Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr hpa)).dvd_of_dvd_mul_left
        hdab
  rcases hd_or h12_3 hd with habd | hcd
  · rcases hd_or h12 habd with had | hbd
    · exact Or.inl had
    · exact Or.inr (Or.inl hbd)
  · exact Or.inr (Or.inr hcd)

-- 4. k-smoothness: every prime dividing n-1, n, or n+1 is at most k.
private lemma k_smooth {n k : ℕ} (hn : 1 ≤ n) (heq : n ^ 3 - n = k.factorial) :
    ∀ p : ℕ, p.Prime → (p ∣ n - 1 ∨ p ∣ n ∨ p ∣ n + 1) → p ≤ k := by
  intro p hp hpd
  have hfac : (n - 1) * n * (n + 1) = k.factorial := by
    rw [factor_eq hn, heq]
  have hd : p ∣ k.factorial := by
    rw [← hfac]
    rcases hpd with h | h | h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
    · exact dvd_mul_of_dvd_right h _
  exact hp.dvd_factorial.mp hd

-- 5. Exact 2-adic divisibility 2^(v_2(k!)) | n and strict lower bound k! < n^3.
private lemma two_pow_v2_dvd_n {n k : ℕ} (hn : 1 ≤ n)
    (hv2 : n.factorization 2 = k.factorial.factorization 2)
    (heq : n ^ 3 - n = k.factorial) :
    2 ^ (k.factorial.factorization 2) ∣ n ∧ k.factorial < n ^ 3 := by
  have hd : 2 ^ (k.factorial.factorization 2) ∣ n := by
    rw [← hv2]
    exact Nat.ordProj_dvd n 2
  have hlt : k.factorial < n ^ 3 := by
    have hpos : 0 < n := by omega
    have : n ^ 3 - n < n ^ 3 := Nat.sub_lt (Nat.pow_pos hpos) hpos
    omega
  exact ⟨hd, hlt⟩

-- Helper: for a prime p and pairwise coprime (n-1, n, n+1), if p | a then p^(v_p(k!)) | a.
private lemma prime_pow_dvd_of_dvd {k p a b c : ℕ} (hp : p.Prime)
    (hfac : a * b * c = k.factorial) (hab : a.Coprime b) (hac : a.Coprime c)
    (hpa : p ∣ a) : p ^ (k.factorial.factorization p) ∣ a := by
  have hd : p ^ (k.factorial.factorization p) ∣ a * (b * c) := by
    rw [← mul_assoc, hfac]
    exact Nat.ordProj_dvd k.factorial p
  have hcop : (p ^ (k.factorial.factorization p)).Coprime (b * c) := by
    have hnb : ¬ (p ∣ b) := fun hpb => hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
    have hnc : ¬ (p ∣ c) := fun hpc => hp.not_dvd_one (hac.gcd_eq_one ▸ Nat.dvd_gcd hpa hpc)
    exact ((hp.coprime_iff_not_dvd.mpr hnb).mul_right
      (hp.coprime_iff_not_dvd.mpr hnc)).pow_left _
  exact hcop.dvd_of_dvd_mul_right hd

def H1 : Prop :=
  ∀ n k : ℕ, 4096 < k → k + 1 < n → Even n → n % 3 = 0 →
    (n - 1).Coprime n → n.Coprime (n + 1) → (n - 1).Coprime (n + 1) →
    2 ^ (k.factorial.factorization 2) * 3 ^ (k.factorial.factorization 3) ∣ n →
    k.factorial < n ^ 3 →
    (∀ p : ℕ, p.Prime → p ≤ k →
      p ^ (k.factorial.factorization p) ∣ n - 1 ∨
      p ^ (k.factorial.factorization p) ∣ n ∨
      p ^ (k.factorial.factorization p) ∣ n + 1) →
    (∀ p : ℕ, p.Prime → (p ∣ n - 1 ∨ p ∣ n ∨ p ∣ n + 1) → p ≤ k) →
    n ^ 3 - n ≠ k.factorial

def H2 : Prop :=
  ∀ n k : ℕ, 4096 < k → k + 1 < n → Even n → n % 3 = 1 →
    (n - 1).Coprime n → n.Coprime (n + 1) → (n - 1).Coprime (n + 1) →
    2 ^ (k.factorial.factorization 2) ∣ n →
    3 ^ (k.factorial.factorization 3) ∣ n - 1 →
    k.factorial < n ^ 3 →
    (∀ p : ℕ, p.Prime → p ≤ k →
      p ^ (k.factorial.factorization p) ∣ n - 1 ∨
      p ^ (k.factorial.factorization p) ∣ n ∨
      p ^ (k.factorial.factorization p) ∣ n + 1) →
    (∀ p : ℕ, p.Prime → (p ∣ n - 1 ∨ p ∣ n ∨ p ∣ n + 1) → p ≤ k) →
    n ^ 3 - n ≠ k.factorial

def H3 : Prop :=
  ∀ n k : ℕ, 4096 < k → k + 1 < n → Even n → n % 3 = 2 →
    (n - 1).Coprime n → n.Coprime (n + 1) → (n - 1).Coprime (n + 1) →
    2 ^ (k.factorial.factorization 2) ∣ n →
    3 ^ (k.factorial.factorization 3) ∣ n + 1 →
    k.factorial < n ^ 3 →
    (∀ p : ℕ, p.Prime → p ≤ k →
      p ^ (k.factorial.factorization p) ∣ n - 1 ∨
      p ^ (k.factorial.factorization p) ∣ n ∨
      p ^ (k.factorial.factorization p) ∣ n + 1) →
    (∀ p : ℕ, p.Prime → (p ∣ n - 1 ∨ p ∣ n ∨ p ∣ n + 1) → p ≤ k) →
    n ^ 3 - n ≠ k.factorial

theorem main : H1 → H2 → H3 → OMA.R_oeis_a007531_R1_H2_R1.H1 := by
  intro h1 h2 h3 n k hk hkn he hv2 heq
  have hn2 : 2 ≤ n := by omega
  rcases pairwise_coprime_even hn2 he with ⟨h12, h23, h13⟩
  rcases two_pow_v2_dvd_n (by omega) hv2 heq with ⟨hd2, hlt⟩
  have hpart : ∀ p : ℕ, p.Prime → p ≤ k →
      p ^ (k.factorial.factorization p) ∣ n - 1 ∨
      p ^ (k.factorial.factorization p) ∣ n ∨
      p ^ (k.factorial.factorization p) ∣ n + 1 :=
    fun p hp _ => prime_power_partition hn2 he hp heq
  have hsmooth : ∀ p : ℕ, p.Prime → (p ∣ n - 1 ∨ p ∣ n ∨ p ∣ n + 1) → p ≤ k :=
    k_smooth (by omega) heq
  have hfac : (n - 1) * n * (n + 1) = k.factorial := by
    rw [factor_eq (by omega), heq]
  have h3p : Nat.Prime 3 := by norm_num
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm0 | hm1 | hm2
  · have h3n : 3 ∣ n := by omega
    have hfac' : n * (n - 1) * (n + 1) = k.factorial := by
      linarith [hfac]
    have hd3 : 3 ^ (k.factorial.factorization 3) ∣ n :=
      prime_pow_dvd_of_dvd h3p hfac' h12.symm h23 h3n
    have hcop23 : (2 ^ (k.factorial.factorization 2)).Coprime (3 ^ (k.factorial.factorization 3)) :=
      (Nat.coprime_primes (by norm_num) (by norm_num) |>.mpr (by norm_num)).pow _ _
    have hd6 : 2 ^ (k.factorial.factorization 2) * 3 ^ (k.factorial.factorization 3) ∣ n :=
      hcop23.mul_dvd_of_dvd_of_dvd hd2 hd3
    exact h1 n k hk hkn he hm0 h12 h23 h13 hd6 hlt hpart hsmooth heq
  · have h3m : 3 ∣ n - 1 := by omega
    have hd3 : 3 ^ (k.factorial.factorization 3) ∣ n - 1 :=
      prime_pow_dvd_of_dvd h3p hfac h12 h13 h3m
    exact h2 n k hk hkn he hm1 h12 h23 h13 hd2 hd3 hlt hpart hsmooth heq
  · have h3p1 : 3 ∣ n + 1 := by omega
    have hfac' : (n + 1) * (n - 1) * n = k.factorial := by
      linarith [hfac]
    have hd3 : 3 ^ (k.factorial.factorization 3) ∣ n + 1 :=
      prime_pow_dvd_of_dvd h3p hfac' h13.symm h23.symm h3p1
    exact h3 n k hk hkn he hm2 h12 h23 h13 hd2 hd3 hlt hpart hsmooth heq

end OMA.R_oeis_a007531_R1_H2_R1_H1_R1
