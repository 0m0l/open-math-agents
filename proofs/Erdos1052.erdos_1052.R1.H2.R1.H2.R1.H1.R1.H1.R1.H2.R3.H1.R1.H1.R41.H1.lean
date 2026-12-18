import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R1_H1_R41

/-!
The odd prime powers are distinct and congruent to one modulo six. Bounding their
reciprocal product by the product for the progression starting at seven excludes
all even exponents of two below fifty.
-/

open OMA.R_Erdos1052_erdos_1052_R1

namespace Erdos1052Exponent

def ratio (q : ℕ) : ℚ := (1 + (q : ℚ)) / q

lemma ratio_nonneg (q : ℕ) : 0 ≤ ratio q := by
  unfold ratio
  positivity

lemma one_le_ratio {q : ℕ} (hq : 0 < q) : 1 ≤ ratio q := by
  unfold ratio
  rw [le_div_iff₀ (by exact_mod_cast hq)]
  linarith

lemma ratio_anti {q r : ℕ} (hq : 0 < q) (hqr : q ≤ r) : ratio r ≤ ratio q := by
  have hr : 0 < r := lt_of_lt_of_le hq hqr
  unfold ratio
  rw [div_le_div_iff₀ (by exact_mod_cast hr) (by exact_mod_cast hq)]
  exact_mod_cast (show (1+r)*q ≤ (1+q)*r by nlinarith)

def strideProd (b : ℕ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => ratio b * strideProd (b+6) k

lemma stride_ge_one (k b : ℕ) (hb : 0 < b) : 1 ≤ strideProd b k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    exact one_le_mul_of_one_le_of_one_le (one_le_ratio hb) (ih (b+6) (by omega))

lemma spaced_bound (k b : ℕ) (Q : Finset ℕ) (hc : Q.card ≤ k) (hb : 0 < b)
    (hQ : ∀ q ∈ Q, b ≤ q ∧ q % 6 = 1) :
    ∏ q ∈ Q, ratio q ≤ strideProd b k := by
  induction k generalizing b Q with
  | zero =>
    have he : Q = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [he, strideProd]
  | succ k ih =>
    by_cases hn : Q.Nonempty
    · let m := Q.min' hn
      have hm : m ∈ Q := Finset.min'_mem Q hn
      have hmin := hQ m hm
      have htail := ih (b+6) (Q.erase m) (by rw [Finset.card_erase_of_mem hm]; omega)
        (by omega) (fun q hq => by
          have hmem := Finset.mem_of_mem_erase hq
          have hne := Finset.ne_of_mem_erase hq
          have hle : m ≤ q := Finset.min'_le Q q hmem
          have hres := hQ q hmem
          exact ⟨by omega, hres.2⟩)
      rw [← Finset.mul_prod_erase Q ratio hm, strideProd]
      exact mul_le_mul (ratio_anti hb hmin.1) htail
        (Finset.prod_nonneg fun q _ => ratio_nonneg q) (ratio_nonneg b)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.prod_empty]
      exact stride_ge_one _ _ hb

-- For exponents two through eight there are at most nine odd powers.
lemma small_bound : ratio 4 * strideProd 7 9 < 2 := by
  decide +kernel

-- For exponents ten through forty-eight there are at most forty-nine odd powers.
lemma large_bound : ratio 1024 * strideProd 7 49 < 2 := by
  decide +kernel

lemma power_residue {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have hq : ¬ 3 ∣ p ^ n.factorization p := fun h => h3 (h.trans (Nat.ordProj_dvd n p))
  have hs : 1 + p ^ n.factorization p ∣ 2*n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hp
  have hs' : ¬ 3 ∣ 1 + p ^ n.factorization p := fun h =>
    ((Nat.prime_three.dvd_mul.mp (h.trans hs)).elim (by decide) h3)
  omega

lemma exponent_even {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    Even (padicValNat 2 n) := by
  by_contra h
  obtain ⟨k, hk⟩ := (Nat.not_even_iff_odd.mp h).exists_bit1
  have hfac := Nat.factorization_def n Nat.prime_two
  have hd : 2 ∣ n := by
    by_contra hnd
    have := Nat.factorization_eq_zero_of_not_dvd hnd
    omega
  have hm := power_residue hn h3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,hn.2.ne'⟩)
  have h4 : 4 ^ k % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  rw [hfac, hk, pow_succ, pow_mul, Nat.mul_mod] at hm
  norm_num [h4] at hm

lemma ratio_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, ratio (p ^ n.factorization p) = 2 := by
  have hnum : (∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ))) = 2 * n := by
    exact_mod_cast prod_eq_two_mul hn
  have hden : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  unfold ratio
  rw [Finset.prod_div_distrib, hnum, hden, div_eq_iff (by exact_mod_cast hn.2.ne')]

lemma odd_ratio_bound {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hc : (n.primeFactors.erase 2).card ≤ k) :
    ∏ p ∈ n.primeFactors.erase 2, ratio (p ^ n.factorization p) ≤ strideProd 7 k := by
  let P := n.primeFactors.erase 2
  let f := fun p : ℕ => p ^ n.factorization p
  have he {p : ℕ} (hp : p ∈ P) : n.factorization p ≠ 0 :=
    ((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).factorization_pos_of_dvd
      hn.2.ne' (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp))).ne'
  have hinj : Set.InjOn f P := by
    intro p hp t ht heq
    have ep := Nat.primeFactors_prime_pow (he hp)
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
    have et := Nat.primeFactors_prime_pow (he ht)
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase ht))
    change f p = f t at heq
    change (f p).primeFactors = _ at ep
    rw [heq, et] at ep
    exact (Finset.singleton_inj.mp ep).symm
  change ∏ p ∈ P, ratio (f p) ≤ _
  rw [← Finset.prod_image hinj]
  apply spaced_bound k 7 (P.image f) (Finset.card_image_le.trans hc) (by decide)
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  have hmem := Finset.mem_of_mem_erase hp
  have hprime := Nat.prime_of_mem_primeFactors hmem
  have hlarge : 1 < f p := one_lt_pow₀ hprime.one_lt (he hp)
  have hodd : f p % 2 = 1 := Nat.odd_iff.mp ((hprime.odd_of_ne_two
    (Finset.ne_of_mem_erase hp)).pow)
  have hmod : f p % 3 = 1 := power_residue hn h3 hmem
  have hrem2 := Nat.mod_mod_of_dvd (f p) (by decide : 2 ∣ 6)
  have hrem3 := Nat.mod_mod_of_dvd (f p) (by decide : 3 ∣ 6)
  omega

end Erdos1052Exponent

open Erdos1052Exponent

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R1_H1_R41.H1 := by
  intro n hn h3
  have he := exponent_even hn h3
  refine ⟨he, ?_, fun p hp _ => power_residue hn h3 hp⟩
  by_contra! hsmall
  have hc := card_odd_primeFactors_le hn
  rw [Finset.filter_ne'] at hc
  have hprod := ratio_product hn
  have hfac := Nat.factorization_def n Nat.prime_two
  by_cases h2 : 2 ∈ n.primeFactors
  · rw [← Finset.mul_prod_erase _ _ h2, hfac] at hprod
    have hpos := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors h2)
    rw [hfac] at hpos
    obtain ⟨t, ht⟩ := he
    by_cases h8 : padicValNat 2 n ≤ 8
    · have hbound := odd_ratio_bound hn h3 (k := 9) (by omega)
      have hpow : 4 ≤ 2 ^ padicValNat 2 n :=
        pow_le_pow_right' (by decide : 1 ≤ (2:ℕ)) (show 2 ≤ padicValNat 2 n by omega)
      have hle := mul_le_mul (ratio_anti (by decide : 0 < 4) hpow) hbound
        (Finset.prod_nonneg fun p _ => ratio_nonneg _) (ratio_nonneg 4)
      linarith only [hle, hprod, small_bound]
    · have hbound := odd_ratio_bound hn h3 (k := 49) (by omega)
      have hpow : 1024 ≤ 2 ^ padicValNat 2 n :=
        pow_le_pow_right' (by decide : 1 ≤ (2:ℕ)) (show 10 ≤ padicValNat 2 n by omega)
      have hle := mul_le_mul (ratio_anti (by decide : 0 < 1024) hpow) hbound
        (Finset.prod_nonneg fun p _ => ratio_nonneg _) (ratio_nonneg 1024)
      linarith only [hle, hprod, large_bound]
  · have hnd : ¬ 2 ∣ n := fun hd => h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,hn.2.ne'⟩)
    have hz := Nat.factorization_eq_zero_of_not_dvd hnd
    rw [hfac] at hz
    have hbound := odd_ratio_bound hn h3 (k := 1) (by omega)
    rw [Finset.erase_eq_of_notMem h2, hprod] at hbound
    exact (by decide +kernel : strideProd 7 1 < 2).not_ge hbound
