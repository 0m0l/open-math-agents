import OMAReductions.R_oeis_a230148_R1

-- Credit: @sunidhiashtekar. Reuses @baenregod's parent reduction and listed ratios.
namespace OMA.R_oeis_a230148_R1_H2_R1

open Finset
open OMA.R_oeis_a230148_R1 (sigma_power sigma_product listed_ratio has_ratio)

private theorem geometric_dvd (p a b : ℕ) (hab : a ∣ b) :
    (∑ j ∈ range a, p^j) ∣ ∑ j ∈ range b, p^j := by
  obtain ⟨m,rfl⟩ := hab
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add]
    apply dvd_add ih
    simp_rw [pow_add]
    rw [← mul_sum]
    exact dvd_mul_left _ _

private theorem covered_sigma {k n : ℕ} (hk : k ≠ 0) (hn : n ≠ 0) (h : (k ∣ n ∧ ∀ p ∈ k.primeFactors, k.factorization p + 1 ∣ n.factorization p + 1)) :
    ArithmeticFunction.sigma 1 k ∣ ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hk,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [Nat.mul_one]
  exact dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => geometric_dvd p _ _ (h.2 p hp)))
    (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono h.1 hn))

private theorem abundance_strict {m n : ℕ} (hm : 0 < m) (hmn : m ∣ n) (hlt : m < n) :
    m.abundancyIndex < n.abundancyIndex := by
  obtain ⟨k,rfl⟩ := hmn
  have hk : 1 < k := by
    by_contra! h
    have hle := Nat.mul_le_mul_left m h
    simp only [Nat.mul_one] at hle
    omega
  have hk0 : k ≠ 0 := by omega
  rw [Nat.abundancyIndex, Nat.abundancyIndex, Nat.cast_mul, div_mul_eq_div_div_swap]
  apply div_lt_div_of_pos_right _ (by exact_mod_cast hm)
  rw [lt_div_iff₀ (by exact_mod_cast (show 0 < k by omega)), ← Nat.cast_mul, Nat.cast_lt, sum_mul]
  refine (sum_image (f := fun i : ℕ => i) (mul_left_injective₀ hk0).injOn).symm.trans_lt ?_
  refine sum_lt_sum_of_subset ?_ (Nat.one_mem_divisors.mpr (Nat.mul_ne_zero hm.ne' hk0)) ?_
    (by decide : 0 < (1 : ℕ)) (fun j _ _ => Nat.zero_le j)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_right (by omega : 0 < k)).mpr (Nat.dvd_of_mem_divisors hx), Nat.mul_ne_zero hm.ne' hk0⟩
  · intro h
    obtain ⟨x,_,hx⟩ := mem_image.mp h
    have hd : k ∣ x*k := dvd_mul_left k x
    rw [show x*k = 1 from hx] at hd
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hk) hd

private theorem forced_dvd {n k s d m : ℕ} (hn : 0 < n) (he : 513 * ArithmeticFunction.sigma 1 n = 1024*n)
    (hk : k ≠ 0) (h : (k ∣ n ∧ ∀ p ∈ k.primeFactors, k.factorization p + 1 ∣ n.factorization p + 1)) (hs : ArithmeticFunction.sigma 1 k = s)
    (hd : d ∣ 513*s) (hc : d.Coprime 1024) (hm : m ∣ k.lcm d) : m ∣ n := by
  have hsig := covered_sigma hk hn.ne' h
  rw [hs] at hsig
  have hbig := hd.trans (Nat.mul_dvd_mul_left 513 hsig)
  rw [he] at hbig
  exact hm.trans (Nat.lcm_dvd h.1 (hc.dvd_of_dvd_mul_left hbig))

private theorem exclude {n m : ℕ} (hn : 10^24 < n) (he : 513 * ArithmeticFunction.sigma 1 n = 1024*n)
    (hm : m ∈ ({397575,3145425129,7096702977,53164445037705,130468907286855,1229923663366167,2774951736355071} : Set ℕ)) (hm0 : 0 < m) (hsmall : m ≤ 10^24) (hd : m ∣ n) : False := by
  have h1 : m.abundancyIndex = 1024/513 := listed_ratio m hm
  have h2 : n.abundancyIndex = 1024/513 := has_ratio rfl (by omega) he
  have hlt := abundance_strict hm0 hd (by omega)
  rw [h1,h2] at hlt
  exact (lt_irrefl _ hlt)

private theorem sum_25 : ArithmeticFunction.sigma 1 25 = 31 := by
  have r0 : ArithmeticFunction.sigma 1 25 = 31 := by
    rw [show 25 = 5^2 by decide, sigma_power (by norm_num : Nat.Prime 5)]
    decide
  exact r0

private theorem exclude_25 {n : ℕ} (hn : 10^24 < n)
    (he : 513 * ArithmeticFunction.sigma 1 n = 1024*n) (h : ((25 : ℕ) ∣ n ∧ ∀ p ∈ (25 : ℕ).primeFactors, (25 : ℕ).factorization p + 1 ∣ n.factorization p + 1)) : False := by
  apply exclude (m := 397575) hn he (by norm_num) (by decide) (by decide)
  exact forced_dvd (n := n) (k := 25) (d := 15903) (Nat.zero_lt_of_lt hn) he (by decide) h sum_25 (by decide) (by decide) (by decide)

private theorem sum_31591215 : ArithmeticFunction.sigma 1 31591215 = 57395304 := by
  have r0 : ArithmeticFunction.sigma 1 59049 = 88573 := by
    rw [show 59049 = 3^10 by decide, sigma_power (by norm_num : Nat.Prime 3)]
    decide
  have r1 : ArithmeticFunction.sigma 1 5 = 6 := by
    rw [show 5 = 5^1 by decide, sigma_power (by norm_num : Nat.Prime 5)]
    decide
  have h1 := @sigma_product 59049 5 88573 6 (by decide) r0 r1
  have r2 : ArithmeticFunction.sigma 1 107 = 108 := by
    rw [show 107 = 107^1 by decide, sigma_power (by norm_num : Nat.Prime 107)]
    decide
  have h2 := @sigma_product 295245 107 531438 108 (by decide) h1 r2
  exact h2

private theorem exclude_31591215 {n : ℕ} (hn : 10^24 < n)
    (he : 513 * ArithmeticFunction.sigma 1 n = 1024*n) (h : ((31591215 : ℕ) ∣ n ∧ ∀ p ∈ (31591215 : ℕ).primeFactors, (31591215 : ℕ).factorization p + 1 ∣ n.factorization p + 1)) : False := by
  apply exclude (m := 53164445037705) hn he (by norm_num) (by decide) (by decide)
  exact forced_dvd (n := n) (k := 31591215) (d := 3680473869) (Nat.zero_lt_of_lt hn) he (by decide) h sum_31591215 (by decide) (by decide) (by decide)

private theorem sum_17220215 : ArithmeticFunction.sigma 1 17220215 = 21739968 := by
  have r0 : ArithmeticFunction.sigma 1 5 = 6 := by
    rw [show 5 = 5^1 by decide, sigma_power (by norm_num : Nat.Prime 5)]
    decide
  have r1 : ArithmeticFunction.sigma 1 23 = 24 := by
    rw [show 23 = 23^1 by decide, sigma_power (by norm_num : Nat.Prime 23)]
    decide
  have h1 := @sigma_product 5 23 6 24 (by decide) r0 r1
  have r2 : ArithmeticFunction.sigma 1 137 = 138 := by
    rw [show 137 = 137^1 by decide, sigma_power (by norm_num : Nat.Prime 137)]
    decide
  have h2 := @sigma_product 115 137 144 138 (by decide) h1 r2
  have r3 : ArithmeticFunction.sigma 1 1093 = 1094 := by
    rw [show 1093 = 1093^1 by decide, sigma_power (by norm_num : Nat.Prime 1093)]
    decide
  have h3 := @sigma_product 15755 1093 19872 1094 (by decide) h2 r3
  exact h3

private theorem exclude_17220215 {n : ℕ} (hn : 10^24 < n)
    (he : 513 * ArithmeticFunction.sigma 1 n = 1024*n) (h : ((17220215 : ℕ) ∣ n ∧ ∀ p ∈ (17220215 : ℕ).primeFactors, (17220215 : ℕ).factorization p + 1 ∣ n.factorization p + 1)) : False := by
  apply exclude (m := 130468907286855) hn he (by norm_num) (by decide) (by decide)
  exact forced_dvd (n := n) (k := 17220215) (d := 174259431) (Nat.zero_lt_of_lt hn) he (by decide) h sum_17220215 (by decide) (by decide) (by decide)

private theorem sum_43681 : ArithmeticFunction.sigma 1 43681 = 50673 := by
  have r0 : ArithmeticFunction.sigma 1 121 = 133 := by
    rw [show 121 = 11^2 by decide, sigma_power (by norm_num : Nat.Prime 11)]
    decide
  have r1 : ArithmeticFunction.sigma 1 361 = 381 := by
    rw [show 361 = 19^2 by decide, sigma_power (by norm_num : Nat.Prime 19)]
    decide
  have h1 := @sigma_product 121 361 133 381 (by decide) r0 r1
  exact h1

private theorem exclude_43681 {n : ℕ} (hn : 10^24 < n)
    (he : 513 * ArithmeticFunction.sigma 1 n = 1024*n) (h : ((43681 : ℕ) ∣ n ∧ ∀ p ∈ (43681 : ℕ).primeFactors, (43681 : ℕ).factorization p + 1 ∣ n.factorization p + 1)) : False := by
  apply exclude (m := 3145425129) hn he (by norm_num) (by decide) (by decide)
  exact forced_dvd (n := n) (k := 43681) (d := 25995249) (Nat.zero_lt_of_lt hn) he (by decide) h sum_43681 (by decide) (by decide) (by decide)

private theorem sum_229957 : ArithmeticFunction.sigma 1 229957 = 304038 := by
  have r0 : ArithmeticFunction.sigma 1 49 = 57 := by
    rw [show 49 = 7^2 by decide, sigma_power (by norm_num : Nat.Prime 7)]
    decide
  have r1 : ArithmeticFunction.sigma 1 13 = 14 := by
    rw [show 13 = 13^1 by decide, sigma_power (by norm_num : Nat.Prime 13)]
    decide
  have h1 := @sigma_product 49 13 57 14 (by decide) r0 r1
  have r2 : ArithmeticFunction.sigma 1 361 = 381 := by
    rw [show 361 = 19^2 by decide, sigma_power (by norm_num : Nat.Prime 19)]
    decide
  have h2 := @sigma_product 637 361 798 381 (by decide) h1 r2
  exact h2

private theorem exclude_229957 {n : ℕ} (hn : 10^24 < n)
    (he : 513 * ArithmeticFunction.sigma 1 n = 1024*n) (h : ((229957 : ℕ) ∣ n ∧ ∀ p ∈ (229957 : ℕ).primeFactors, (229957 : ℕ).factorization p + 1 ∣ n.factorization p + 1)) : False := by
  apply exclude (m := 7096702977) hn he (by norm_num) (by decide) (by decide)
  exact forced_dvd (n := n) (k := 229957) (d := 77985747) (Nat.zero_lt_of_lt hn) he (by decide) h sum_229957 (by decide) (by decide) (by decide)

private theorem sum_16644881 : ArithmeticFunction.sigma 1 16644881 = 18436992 := by
  have r0 : ArithmeticFunction.sigma 1 121 = 133 := by
    rw [show 121 = 11^2 by decide, sigma_power (by norm_num : Nat.Prime 11)]
    decide
  have r1 : ArithmeticFunction.sigma 1 151 = 152 := by
    rw [show 151 = 151^1 by decide, sigma_power (by norm_num : Nat.Prime 151)]
    decide
  have h1 := @sigma_product 121 151 133 152 (by decide) r0 r1
  have r2 : ArithmeticFunction.sigma 1 911 = 912 := by
    rw [show 911 = 911^1 by decide, sigma_power (by norm_num : Nat.Prime 911)]
    decide
  have h2 := @sigma_product 18271 911 20216 912 (by decide) h1 r2
  exact h2

private theorem exclude_16644881 {n : ℕ} (hn : 10^24 < n)
    (he : 513 * ArithmeticFunction.sigma 1 n = 1024*n) (h : ((16644881 : ℕ) ∣ n ∧ ∀ p ∈ (16644881 : ℕ).primeFactors, (16644881 : ℕ).factorization p + 1 ∣ n.factorization p + 1)) : False := by
  apply exclude (m := 1229923663366167) hn he (by norm_num) (by decide) (by decide)
  exact forced_dvd (n := n) (k := 16644881) (d := 73892007) (Nat.zero_lt_of_lt hn) he (by decide) h sum_16644881 (by decide) (by decide) (by decide)

private theorem sum_411684039 : ArithmeticFunction.sigma 1 411684039 = 701010856 := by
  have r0 : ArithmeticFunction.sigma 1 243 = 364 := by
    rw [show 243 = 3^5 by decide, sigma_power (by norm_num : Nat.Prime 3)]
    decide
  have r1 : ArithmeticFunction.sigma 1 13 = 14 := by
    rw [show 13 = 13^1 by decide, sigma_power (by norm_num : Nat.Prime 13)]
    decide
  have h1 := @sigma_product 243 13 364 14 (by decide) r0 r1
  have r2 : ArithmeticFunction.sigma 1 130321 = 137561 := by
    rw [show 130321 = 19^4 by decide, sigma_power (by norm_num : Nat.Prime 19)]
    decide
  have h2 := @sigma_product 3159 130321 5096 137561 (by decide) h1 r2
  exact h2

private theorem exclude_411684039 {n : ℕ} (hn : 10^24 < n)
    (he : 513 * ArithmeticFunction.sigma 1 n = 1024*n) (h : ((411684039 : ℕ) ∣ n ∧ ∀ p ∈ (411684039 : ℕ).primeFactors, (411684039 : ℕ).factorization p + 1 ∣ n.factorization p + 1)) : False := by
  apply exclude (m := 2774951736355071) hn he (by norm_num) (by decide) (by decide)
  exact forced_dvd (n := n) (k := 411684039) (d := 44952321141) (Nat.zero_lt_of_lt hn) he (by decide) h sum_411684039 (by decide) (by decide) (by decide)

-- The exponent condition ensures that each geometric sum for k divides
-- the corresponding geometric sum for n, even if more primes divide n.
def H1 : Prop := ∀ n : ℕ, 10^24 < n → 513 * ArithmeticFunction.sigma 1 n = 1024*n →
  5 ∣ n →
  let covers := fun k : ℕ => k ∣ n ∧ ∀ p ∈ k.primeFactors, k.factorization p + 1 ∣ n.factorization p + 1
  covers 25 ∨ covers 31591215 ∨ covers 17220215

def H2 : Prop := ∀ n : ℕ, 10^24 < n → 513 * ArithmeticFunction.sigma 1 n = 1024*n →
  ¬ 5 ∣ n →
  let covers := fun k : ℕ => k ∣ n ∧ ∀ p ∈ k.primeFactors, k.factorization p + 1 ∣ n.factorization p + 1
  covers 43681 ∨ covers 229957 ∨ covers 16644881 ∨ covers 411684039

theorem main : H1 → H2 → OMA.R_oeis_a230148_R1.H2 := by
  intro h₁ h₂ i j t _ _ _
  let c := 3^i * 19^j
  let A := 1024*c
  let B := 513 * ArithmeticFunction.sigma 1 c
  let g := A.gcd B
  let b := B/g
  let a := A/g
  change c.Coprime (b*t) → Odd (b*t) → 10^24 < c*(b*t) →
    ArithmeticFunction.sigma 1 (b*t) ≠ a*t
  intro hcop _ hn heq
  have hgb : g ∣ B := Nat.gcd_dvd_right A B
  have hga : g ∣ A := Nat.gcd_dvd_left A B
  have ha : g*a = A := Nat.mul_div_cancel' hga
  have hb : g*b = B := Nat.mul_div_cancel' hgb
  have hab : B*a = A*b := calc
    _ = (g*b)*a := by rw [hb]
    _ = (g*a)*b := by ring
    _ = _ := by rw [ha]
  have he : 513 * ArithmeticFunction.sigma 1 (c*(b*t)) = 1024*(c*(b*t)) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, heq]
    simpa only [A,B,Nat.mul_assoc] using congrArg (fun z : ℕ => z*t) hab
  by_cases hfive : 5 ∣ c*(b*t)
  · rcases h₁ _ hn he hfive with h | h | h
    · exact exclude_25 hn he h
    · exact exclude_31591215 hn he h
    · exact exclude_17220215 hn he h
  · rcases h₂ _ hn he hfive with h | h | h | h
    · exact exclude_43681 hn he h
    · exact exclude_229957 hn he h
    · exact exclude_16644881 hn he h
    · exact exclude_411684039 hn he h

end OMA.R_oeis_a230148_R1_H2_R1
