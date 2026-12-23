import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

/-
Proof by Astra 6.3 Medium, with divisor-sum lemmas shared within our team.
The previous box covers the larger primes. In the remaining cases take
a proper divisor by omitting the largest prime and trimming exponents.
The size bound caps the geometric mean of its remaining free primes.
The doubling inequality below bounds their contribution to the divisor
sum using AM–GM on reciprocals. Padding with copies of the mean bound
allows a power of two inputs. The resulting divisor is not deficient.
-/

private def sig (n : ℕ) := ∑ d ∈ n.divisors, d

private lemma sig_mul {a b : ℕ} (h : a.Coprime b) :
    sig (a*b) = sig a * sig b := h.sum_divisors_mul

private lemma sig_prime {p : ℕ} (h : p.Prime) : sig p = 1+p := by
  simpa [sig, Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k := 1) (f := fun i => i) h)

private lemma sig_def {n d z : ℕ} (hn : 0 < n) (hz : 1 < z)
    (hd : d*z ∣ n) (h : ∀ k ∈ n.properDivisors, k.Deficient) : sig d < 2*d := by
  have hp : 0 < d := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_right d z) hd) hn
  have hlt : d < n := lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_left hz hp)
    (Nat.le_of_dvd hn hd)
  have hh := h d (Nat.mem_properDivisors.mpr ⟨dvd_trans (dvd_mul_right d z) hd, hlt⟩)
  unfold Nat.Deficient at hh
  unfold sig
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega


private def Gap (k x s : ℕ) : Prop := x ≤ s ∧ k^k * x^(k-1) ≤ (s-x)^k

private lemma single (x : ℕ) : Gap 1 x (1+x) := by simp [Gap]

private lemma merge {k x y s t : ℕ} (hk : 0 < k) (hx : Gap k x s)
    (hy : Gap k y t) : Gap (2*k) (x*y) (s*t) := by
  obtain ⟨hx,h⟩ := hx
  obtain ⟨hy,h'⟩ := hy
  refine ⟨Nat.mul_le_mul hx hy, ?_⟩
  let a := (s-x)*y
  let b := (t-y)*x
  have hsum : a+b ≤ s*t-x*y := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hx
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hy
    simp only [a,b,Nat.add_sub_cancel_left]
    apply Nat.le_sub_of_add_le
    nlinarith
  have hfour : 4*(a*b) ≤ (s*t-x*y)^2 := by
    apply le_trans _ (Nat.pow_le_pow_left hsum 2)
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  have he : 2*k-1 = k-1+k := by omega
  calc
    _ = 4^k * ((k^k*x^(k-1)) * (k^k*y^(k-1)) * (y*x)^k) := by
      rw [he, show (2*k)^(2*k) = ((2*k)^2)^k by rw [pow_mul], mul_pow, pow_add]
      simp only [mul_pow]
      ring
    _ ≤ 4^k * ((s-x)^k * (t-y)^k * (y*x)^k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul h h'))
    _ = (4*(a*b))^k := by dsimp [a,b]; simp only [mul_pow]; ring
    _ ≤ _ := by simpa only [← pow_mul] using Nat.pow_le_pow_left hfour k


private lemma bound_pair {P T : ℕ} (h : Gap 4 (P*357^0) (T*358^0))
    (hP : P ≤ 357^4) : 361*P ≤ 357*T := by
  obtain ⟨hl, hg⟩ := h
  have hP' : P*357^0 ≤ 357^4 := by
    exact le_trans (Nat.mul_le_mul_right (357^0) hP) (by decide)
  have hpow : (4*(P*357^0))^4 ≤ (357*(T*358^0-P*357^0))^4 := by
    rw [mul_pow (4:ℕ), mul_pow (357:ℕ)]
    calc
      _ = (P*357^0) * (4^4 * (P*357^0)^(4-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul hP' hg
  have hle : 4*(P*357^0) ≤ 357*(T*358^0-P*357^0) := by
    by_contra! hc
    exact hpow.not_gt (Nat.pow_lt_pow_left hc (by decide))
  omega

set_option maxHeartbeats 3000000 in
private lemma eliminate_pair (n x0 x1 x2 x3 x4 : ℕ)
    (hn : n < 10^21) (hnpos : 0 < n) (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hpx0 : x0.Prime) (hlx0 : 49 ≤ x0)
    (hpx1 : x1.Prime) (hlx1 : x0+2 ≤ x1)
    (hpx2 : x2.Prime) (hlx2 : x1+2 ≤ x2)
    (hpx3 : x3.Prime) (hlx3 : x2+2 ≤ x3)
    (hpx4 : x4.Prime) (hlx4 : x3+2 ≤ x4)
    (hdvd : 3^1*5^1*13^1*19^1*23^1*43^1*47^1 * x0 * x1 * x2 * x3 * x4 ∣ n) : False := by
  have hsmall := lt_of_le_of_lt (Nat.le_of_dvd hnpos hdvd) hn
  have hdef := sig_def hnpos (show 1 < x4 from hpx4.one_lt) hdvd hd
  let P := x0*x1*x2*x3
  let T := (1+x0)*(1+x1)*(1+x2)*(1+x3)
  have hP : P ≤ 357^4 := by
    by_cases hx : x4 ≤ 358
    · dsimp only [P]
      rw [show (357:ℕ)^4 = 357*357*357*357 by decide]
      repeat' first | apply Nat.mul_le_mul | omega
    · have h := Nat.mul_le_mul_left P (show 359 ≤ x4 by omega)
      have hh : 172219515*(P*x4) < 10^21 := by
        simpa only [P, mul_assoc, show (172219515:ℕ) = 3^1*5^1*13^1*19^1*23^1*43^1*47^1 by decide] using hsmall
      omega
  have hbase : sig (3^1*5^1*13^1*19^1*23^1*43^1*47^1) = 340623360 := by
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1*23^1*43^1) (47^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1*23^1) (43^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1) (23^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1) (19^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1) (13^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1) (5^1) by decide)]
    unfold sig
    rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 5),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 13),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 19),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 23),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 43),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 47)]
    decide
  have hcx0 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*43^1*47^1) x0 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 43) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx0).mpr (by omega)).pow_left 1
  have hcx1 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*43^1*47^1*x0) x1 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 43) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx1).mpr (by omega)).pow_left 1
    · exact (Nat.coprime_primes hpx0 hpx1).mpr (by omega)
  have hcx2 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*43^1*47^1*x0*x1) x2 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 43) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx2).mpr (by omega)).pow_left 1
    · exact (Nat.coprime_primes hpx0 hpx2).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx2).mpr (by omega)
  have hcx3 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*43^1*47^1*x0*x1*x2) x3 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 43) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx3).mpr (by omega)).pow_left 1
    · exact (Nat.coprime_primes hpx0 hpx3).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx3).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx3).mpr (by omega)
  rw [sig_mul hcx3, sig_mul hcx2, sig_mul hcx1, sig_mul hcx0, hbase,
      sig_prime hpx0, sig_prime hpx1, sig_prime hpx2, sig_prime hpx3] at hdef
  have hgap : Gap 4 (P*357^0) (T*358^0) := by
    have h := (merge (by decide) (merge (by decide) (single x0) (single x1)) (merge (by decide) (single x2) (single x3)))
    simpa only [P, T, mul_assoc, pow_zero, pow_one, mul_one, one_mul, pow_succ, show 1+(357:ℕ) = 358 by decide] using h
  have hg := bound_pair hgap hP
  have hh : 340623360*T < 2*172219515*P := by
    simpa only [P,T,show (172219515:ℕ) = 3^1*5^1*13^1*19^1*23^1*43^1*47^1 by decide,mul_assoc] using hdef
  omega

private lemma bound_sq43 {P T : ℕ} (h : Gap 8 (P*137^3) (T*138^3))
    (hP : P ≤ 137^5) : 372846185*P ≤ 360045864*T := by
  obtain ⟨hl, hg⟩ := h
  have hP' : P*137^3 ≤ 137^8 := by
    exact le_trans (Nat.mul_le_mul_right (137^3) hP) (by decide)
  have hpow : (8*(P*137^3))^8 ≤ (137*(T*138^3-P*137^3))^8 := by
    rw [mul_pow (8:ℕ), mul_pow (137:ℕ)]
    calc
      _ = (P*137^3) * (8^8 * (P*137^3)^(8-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul hP' hg
  have hle : 8*(P*137^3) ≤ 137*(T*138^3-P*137^3) := by
    by_contra! hc
    exact hpow.not_gt (Nat.pow_lt_pow_left hc (by decide))
  omega

set_option maxHeartbeats 3000000 in
private lemma eliminate_sq43 (n x0 x1 x2 x3 x4 x5 : ℕ)
    (hn : n < 10^21) (hnpos : 0 < n) (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hpx0 : x0.Prime) (hlx0 : 45 ≤ x0)
    (hpx1 : x1.Prime) (hlx1 : x0+2 ≤ x1)
    (hpx2 : x2.Prime) (hlx2 : x1+2 ≤ x2)
    (hpx3 : x3.Prime) (hlx3 : x2+2 ≤ x3)
    (hpx4 : x4.Prime) (hlx4 : x3+2 ≤ x4)
    (hpx5 : x5.Prime) (hlx5 : x4+2 ≤ x5)
    (hdvd : 3^1*5^1*13^1*19^1*23^1*43^2 * x0 * x1 * x2 * x3 * x4 * x5 ∣ n) : False := by
  have hsmall := lt_of_le_of_lt (Nat.le_of_dvd hnpos hdvd) hn
  have hdef := sig_def hnpos (show 1 < x5 from hpx5.one_lt) hdvd hd
  let P := x0*x1*x2*x3*x4
  let T := (1+x0)*(1+x1)*(1+x2)*(1+x3)*(1+x4)
  have hP : P ≤ 137^5 := by
    by_cases hx : x5 ≤ 137
    · dsimp only [P]
      rw [show (137:ℕ)^5 = 137*137*137*137*137 by decide]
      repeat' first | apply Nat.mul_le_mul | omega
    · have h := Nat.mul_le_mul_left P (show 137 ≤ x5 by omega)
      have hh : 157562535*(P*x5) < 10^21 := by
        simpa only [P, mul_assoc, show (157562535:ℕ) = 3^1*5^1*13^1*19^1*23^1*43^2 by decide] using hsmall
      omega
  have hbase : sig (3^1*5^1*13^1*19^1*23^1*43^2) = 305303040 := by
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1*23^1) (43^2) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1) (23^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1) (19^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1) (13^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1) (5^1) by decide)]
    unfold sig
    rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 5),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 13),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 19),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 23),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 43)]
    decide
  have hcx0 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*43^2) x0 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 43) hpx0).mpr (by omega)).pow_left 2
  have hcx1 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*43^2*x0) x1 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 43) hpx1).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx1).mpr (by omega)
  have hcx2 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*43^2*x0*x1) x2 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 43) hpx2).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx2).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx2).mpr (by omega)
  have hcx3 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*43^2*x0*x1*x2) x3 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 43) hpx3).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx3).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx3).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx3).mpr (by omega)
  have hcx4 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*43^2*x0*x1*x2*x3) x4 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx4).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx4).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx4).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx4).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx4).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 43) hpx4).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx4).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx4).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx4).mpr (by omega)
    · exact (Nat.coprime_primes hpx3 hpx4).mpr (by omega)
  rw [sig_mul hcx4, sig_mul hcx3, sig_mul hcx2, sig_mul hcx1, sig_mul hcx0, hbase,
      sig_prime hpx0, sig_prime hpx1, sig_prime hpx2, sig_prime hpx3, sig_prime hpx4] at hdef
  have hgap : Gap 8 (P*137^3) (T*138^3) := by
    have h := (merge (by decide) (merge (by decide) (merge (by decide) (single x0) (single x1)) (merge (by decide) (single x2) (single x3))) (merge (by decide) (merge (by decide) (single x4) (single 137)) (merge (by decide) (single 137) (single 137))))
    simpa only [P, T, mul_assoc, pow_zero, pow_one, mul_one, one_mul, pow_succ, show 1+(137:ℕ) = 138 by decide] using h
  have hg := bound_sq43 hgap hP
  have hh : 305303040*T < 2*157562535*P := by
    simpa only [P,T,show (157562535:ℕ) = 3^1*5^1*13^1*19^1*23^1*43^2 by decide,mul_assoc] using hdef
  omega

private lemma bound_sq47 {P T : ℕ} (h : Gap 8 (P*133^3) (T*134^3))
    (hP : P ≤ 133^5) : 331721817*P ≤ 320011832*T := by
  obtain ⟨hl, hg⟩ := h
  have hP' : P*133^3 ≤ 133^8 := by
    exact le_trans (Nat.mul_le_mul_right (133^3) hP) (by decide)
  have hpow : (8*(P*133^3))^8 ≤ (133*(T*134^3-P*133^3))^8 := by
    rw [mul_pow (8:ℕ), mul_pow (133:ℕ)]
    calc
      _ = (P*133^3) * (8^8 * (P*133^3)^(8-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul hP' hg
  have hle : 8*(P*133^3) ≤ 133*(T*134^3-P*133^3) := by
    by_contra! hc
    exact hpow.not_gt (Nat.pow_lt_pow_left hc (by decide))
  omega

set_option maxHeartbeats 3000000 in
private lemma eliminate_sq47 (n x0 x1 x2 x3 x4 x5 : ℕ)
    (hn : n < 10^21) (hnpos : 0 < n) (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hpx0 : x0.Prime) (hlx0 : 49 ≤ x0)
    (hpx1 : x1.Prime) (hlx1 : x0+2 ≤ x1)
    (hpx2 : x2.Prime) (hlx2 : x1+2 ≤ x2)
    (hpx3 : x3.Prime) (hlx3 : x2+2 ≤ x3)
    (hpx4 : x4.Prime) (hlx4 : x3+2 ≤ x4)
    (hpx5 : x5.Prime) (hlx5 : x4+2 ≤ x5)
    (hdvd : 3^1*5^1*13^1*19^1*23^1*47^2 * x0 * x1 * x2 * x3 * x4 * x5 ∣ n) : False := by
  have hsmall := lt_of_le_of_lt (Nat.le_of_dvd hnpos hdvd) hn
  have hdef := sig_def hnpos (show 1 < x5 from hpx5.one_lt) hdvd hd
  let P := x0*x1*x2*x3*x4
  let T := (1+x0)*(1+x1)*(1+x2)*(1+x3)*(1+x4)
  have hP : P ≤ 133^5 := by
    by_cases hx : x5 ≤ 133
    · dsimp only [P]
      rw [show (133:ℕ)^5 = 133*133*133*133*133 by decide]
      repeat' first | apply Nat.mul_le_mul | omega
    · have h := Nat.mul_le_mul_left P (show 133 ≤ x5 by omega)
      have hh : 188239935*(P*x5) < 10^21 := by
        simpa only [P, mul_assoc, show (188239935:ℕ) = 3^1*5^1*13^1*19^1*23^1*47^2 by decide] using hsmall
      omega
  have hbase : sig (3^1*5^1*13^1*19^1*23^1*47^2) = 364008960 := by
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1*23^1) (47^2) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1) (23^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1) (19^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1) (13^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1) (5^1) by decide)]
    unfold sig
    rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 5),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 13),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 19),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 23),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 47)]
    decide
  have hcx0 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^2) x0 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx0).mpr (by omega)).pow_left 2
  have hcx1 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^2*x0) x1 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx1).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx1).mpr (by omega)
  have hcx2 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^2*x0*x1) x2 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx2).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx2).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx2).mpr (by omega)
  have hcx3 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^2*x0*x1*x2) x3 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx3).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx3).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx3).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx3).mpr (by omega)
  have hcx4 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^2*x0*x1*x2*x3) x4 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx4).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx4).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx4).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx4).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx4).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx4).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx4).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx4).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx4).mpr (by omega)
    · exact (Nat.coprime_primes hpx3 hpx4).mpr (by omega)
  rw [sig_mul hcx4, sig_mul hcx3, sig_mul hcx2, sig_mul hcx1, sig_mul hcx0, hbase,
      sig_prime hpx0, sig_prime hpx1, sig_prime hpx2, sig_prime hpx3, sig_prime hpx4] at hdef
  have hgap : Gap 8 (P*133^3) (T*134^3) := by
    have h := (merge (by decide) (merge (by decide) (merge (by decide) (single x0) (single x1)) (merge (by decide) (single x2) (single x3))) (merge (by decide) (merge (by decide) (single x4) (single 133)) (merge (by decide) (single 133) (single 133))))
    simpa only [P, T, mul_assoc, pow_zero, pow_one, mul_one, one_mul, pow_succ, show 1+(133:ℕ) = 134 by decide] using h
  have hg := bound_sq47 hgap hP
  have hh : 364008960*T < 2*188239935*P := by
    simpa only [P,T,show (188239935:ℕ) = 3^1*5^1*13^1*19^1*23^1*47^2 by decide,mul_assoc] using hdef
  omega

private lemma bound_sq59 {P T : ℕ} (h : Gap 4 (P*149^0) (T*150^0))
    (hP : P ≤ 149^4) : 153*P ≤ 149*T := by
  obtain ⟨hl, hg⟩ := h
  have hP' : P*149^0 ≤ 149^4 := by
    exact le_trans (Nat.mul_le_mul_right (149^0) hP) (by decide)
  have hpow : (4*(P*149^0))^4 ≤ (149*(T*150^0-P*149^0))^4 := by
    rw [mul_pow (4:ℕ), mul_pow (149:ℕ)]
    calc
      _ = (P*149^0) * (4^4 * (P*149^0)^(4-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul hP' hg
  have hle : 4*(P*149^0) ≤ 149*(T*150^0-P*149^0) := by
    by_contra! hc
    exact hpow.not_gt (Nat.pow_lt_pow_left hc (by decide))
  omega

set_option maxHeartbeats 3000000 in
private lemma eliminate_sq59 (n x0 x1 x2 x3 x4 : ℕ)
    (hn : n < 10^21) (hnpos : 0 < n) (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hpx0 : x0.Prime) (hlx0 : 61 ≤ x0)
    (hpx1 : x1.Prime) (hlx1 : x0+2 ≤ x1)
    (hpx2 : x2.Prime) (hlx2 : x1+2 ≤ x2)
    (hpx3 : x3.Prime) (hlx3 : x2+2 ≤ x3)
    (hpx4 : x4.Prime) (hlx4 : x3+2 ≤ x4)
    (hdvd : 3^1*5^1*13^1*19^1*23^1*47^1*59^2 * x0 * x1 * x2 * x3 * x4 ∣ n) : False := by
  have hsmall := lt_of_le_of_lt (Nat.le_of_dvd hnpos hdvd) hn
  have hdef := sig_def hnpos (show 1 < x4 from hpx4.one_lt) hdvd hd
  let P := x0*x1*x2*x3
  let T := (1+x0)*(1+x1)*(1+x2)*(1+x3)
  have hP : P ≤ 149^4 := by
    by_cases hx : x4 ≤ 149
    · dsimp only [P]
      rw [show (149:ℕ)^4 = 149*149*149*149 by decide]
      repeat' first | apply Nat.mul_le_mul | omega
    · have h := Nat.mul_le_mul_left P (show 149 ≤ x4 by omega)
      have hh : 13941770505*(P*x4) < 10^21 := by
        simpa only [P, mul_assoc, show (13941770505:ℕ) = 3^1*5^1*13^1*19^1*23^1*47^1*59^2 by decide] using hsmall
      omega
  have hbase : sig (3^1*5^1*13^1*19^1*23^1*47^1*59^2) = 27412439040 := by
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1) (59^2) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1*23^1) (47^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1) (23^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1) (19^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1) (13^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1) (5^1) by decide)]
    unfold sig
    rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 5),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 13),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 19),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 23),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 47),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 59)]
    decide
  have hcx0 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1*59^2) x0 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 59) hpx0).mpr (by omega)).pow_left 2
  have hcx1 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1*59^2*x0) x1 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 59) hpx1).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx1).mpr (by omega)
  have hcx2 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1*59^2*x0*x1) x2 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 59) hpx2).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx2).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx2).mpr (by omega)
  have hcx3 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1*59^2*x0*x1*x2) x3 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 59) hpx3).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx3).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx3).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx3).mpr (by omega)
  rw [sig_mul hcx3, sig_mul hcx2, sig_mul hcx1, sig_mul hcx0, hbase,
      sig_prime hpx0, sig_prime hpx1, sig_prime hpx2, sig_prime hpx3] at hdef
  have hgap : Gap 4 (P*149^0) (T*150^0) := by
    have h := (merge (by decide) (merge (by decide) (single x0) (single x1)) (merge (by decide) (single x2) (single x3)))
    simpa only [P, T, mul_assoc, pow_zero, pow_one, mul_one, one_mul, pow_succ, show 1+(149:ℕ) = 150 by decide] using h
  have hg := bound_sq59 hgap hP
  have hh : 27412439040*T < 2*13941770505*P := by
    simpa only [P,T,show (13941770505:ℕ) = 3^1*5^1*13^1*19^1*23^1*47^1*59^2 by decide,mul_assoc] using hdef
  omega

private lemma bound_sq61 {P T : ℕ} (h : Gap 4 (P*147^0) (T*148^0))
    (hP : P ≤ 147^4) : 151*P ≤ 147*T := by
  obtain ⟨hl, hg⟩ := h
  have hP' : P*147^0 ≤ 147^4 := by
    exact le_trans (Nat.mul_le_mul_right (147^0) hP) (by decide)
  have hpow : (4*(P*147^0))^4 ≤ (147*(T*148^0-P*147^0))^4 := by
    rw [mul_pow (4:ℕ), mul_pow (147:ℕ)]
    calc
      _ = (P*147^0) * (4^4 * (P*147^0)^(4-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul hP' hg
  have hle : 4*(P*147^0) ≤ 147*(T*148^0-P*147^0) := by
    by_contra! hc
    exact hpow.not_gt (Nat.pow_lt_pow_left hc (by decide))
  omega

set_option maxHeartbeats 3000000 in
private lemma eliminate_sq61 (n x0 x1 x2 x3 x4 : ℕ)
    (hn : n < 10^21) (hnpos : 0 < n) (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hpx0 : x0.Prime) (hlx0 : 63 ≤ x0)
    (hpx1 : x1.Prime) (hlx1 : x0+2 ≤ x1)
    (hpx2 : x2.Prime) (hlx2 : x1+2 ≤ x2)
    (hpx3 : x3.Prime) (hlx3 : x2+2 ≤ x3)
    (hpx4 : x4.Prime) (hlx4 : x3+2 ≤ x4)
    (hdvd : 3^1*5^1*13^1*19^1*23^1*47^1*61^2 * x0 * x1 * x2 * x3 * x4 ∣ n) : False := by
  have hsmall := lt_of_le_of_lt (Nat.le_of_dvd hnpos hdvd) hn
  have hdef := sig_def hnpos (show 1 < x4 from hpx4.one_lt) hdvd hd
  let P := x0*x1*x2*x3
  let T := (1+x0)*(1+x1)*(1+x2)*(1+x3)
  have hP : P ≤ 147^4 := by
    by_cases hx : x4 ≤ 147
    · dsimp only [P]
      rw [show (147:ℕ)^4 = 147*147*147*147 by decide]
      repeat' first | apply Nat.mul_le_mul | omega
    · have h := Nat.mul_le_mul_left P (show 147 ≤ x4 by omega)
      have hh : 14902995705*(P*x4) < 10^21 := by
        simpa only [P, mul_assoc, show (14902995705:ℕ) = 3^1*5^1*13^1*19^1*23^1*47^1*61^2 by decide] using hsmall
      omega
  have hbase : sig (3^1*5^1*13^1*19^1*23^1*47^1*61^2) = 29285867520 := by
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1) (61^2) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1*23^1) (47^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1) (23^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1) (19^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1) (13^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1) (5^1) by decide)]
    unfold sig
    rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 5),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 13),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 19),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 23),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 47),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 61)]
    decide
  have hcx0 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1*61^2) x0 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 61) hpx0).mpr (by omega)).pow_left 2
  have hcx1 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1*61^2*x0) x1 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 61) hpx1).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx1).mpr (by omega)
  have hcx2 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1*61^2*x0*x1) x2 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 61) hpx2).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx2).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx2).mpr (by omega)
  have hcx3 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1*61^2*x0*x1*x2) x3 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 61) hpx3).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx3).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx3).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx3).mpr (by omega)
  rw [sig_mul hcx3, sig_mul hcx2, sig_mul hcx1, sig_mul hcx0, hbase,
      sig_prime hpx0, sig_prime hpx1, sig_prime hpx2, sig_prime hpx3] at hdef
  have hgap : Gap 4 (P*147^0) (T*148^0) := by
    have h := (merge (by decide) (merge (by decide) (single x0) (single x1)) (merge (by decide) (single x2) (single x3)))
    simpa only [P, T, mul_assoc, pow_zero, pow_one, mul_one, one_mul, pow_succ, show 1+(147:ℕ) = 148 by decide] using h
  have hg := bound_sq61 hgap hP
  have hh : 29285867520*T < 2*14902995705*P := by
    simpa only [P,T,show (14902995705:ℕ) = 3^1*5^1*13^1*19^1*23^1*47^1*61^2 by decide,mul_assoc] using hdef
  omega

private lemma bound_a {P T : ℕ} (h : Gap 4 (P*514^1) (T*515^1))
    (hP : P ≤ 514^3) : 266252*P ≤ 264710*T := by
  obtain ⟨hl, hg⟩ := h
  have hP' : P*514^1 ≤ 514^4 := by
    exact le_trans (Nat.mul_le_mul_right (514^1) hP) (by decide)
  have hpow : (4*(P*514^1))^4 ≤ (514*(T*515^1-P*514^1))^4 := by
    rw [mul_pow (4:ℕ), mul_pow (514:ℕ)]
    calc
      _ = (P*514^1) * (4^4 * (P*514^1)^(4-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul hP' hg
  have hle : 4*(P*514^1) ≤ 514*(T*515^1-P*514^1) := by
    by_contra! hc
    exact hpow.not_gt (Nat.pow_lt_pow_left hc (by decide))
  omega

set_option maxHeartbeats 3000000 in
private lemma eliminate_a (n x0 x1 x2 x3 : ℕ)
    (hn : n < 10^21) (hnpos : 0 < n) (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hpx0 : x0.Prime) (hlx0 : 63 ≤ x0)
    (hpx1 : x1.Prime) (hlx1 : x0+2 ≤ x1)
    (hpx2 : x2.Prime) (hlx2 : x1+2 ≤ x2)
    (hpx3 : x3.Prime) (hlx3 : x2+2 ≤ x3)
    (hdvd : 3^1*5^1*13^1*19^1*23^1*47^1*59^1*61^1 * x0 * x1 * x2 * x3 ∣ n) : False := by
  have hsmall := lt_of_le_of_lt (Nat.le_of_dvd hnpos hdvd) hn
  have hdef := sig_def hnpos (show 1 < x3 from hpx3.one_lt) hdvd hd
  let P := x0*x1*x2
  let T := (1+x0)*(1+x1)*(1+x2)
  have hP : P ≤ 514^3 := by
    by_cases hx : x3 ≤ 514
    · dsimp only [P]
      rw [show (514:ℕ)^3 = 514*514*514 by decide]
      repeat' first | apply Nat.mul_le_mul | omega
    · have h := Nat.mul_le_mul_left P (show 514 ≤ x3 by omega)
      have hh : 14414372895*(P*x3) < 10^21 := by
        simpa only [P, mul_assoc, show (14414372895:ℕ) = 3^1*5^1*13^1*19^1*23^1*47^1*59^1*61^1 by decide] using hsmall
      omega
  have hbase : sig (3^1*5^1*13^1*19^1*23^1*47^1*59^1*61^1) = 28798156800 := by
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1*59^1) (61^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1) (59^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1*23^1) (47^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1) (23^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1) (19^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1) (13^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1) (5^1) by decide)]
    unfold sig
    rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 5),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 13),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 19),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 23),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 47),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 59),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 61)]
    decide
  have hcx0 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1*59^1*61^1) x0 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 59) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 61) hpx0).mpr (by omega)).pow_left 1
  have hcx1 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1*59^1*61^1*x0) x1 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 59) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 61) hpx1).mpr (by omega)).pow_left 1
    · exact (Nat.coprime_primes hpx0 hpx1).mpr (by omega)
  have hcx2 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1*59^1*61^1*x0*x1) x2 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 59) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 61) hpx2).mpr (by omega)).pow_left 1
    · exact (Nat.coprime_primes hpx0 hpx2).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx2).mpr (by omega)
  rw [sig_mul hcx2, sig_mul hcx1, sig_mul hcx0, hbase,
      sig_prime hpx0, sig_prime hpx1, sig_prime hpx2] at hdef
  have hgap : Gap 4 (P*514^1) (T*515^1) := by
    have h := (merge (by decide) (merge (by decide) (single x0) (single x1)) (merge (by decide) (single x2) (single 514)))
    simpa only [P, T, mul_assoc, pow_zero, pow_one, mul_one, one_mul, pow_succ, show 1+(514:ℕ) = 515 by decide] using h
  have hg := bound_a hgap hP
  have hh : 28798156800*T < 2*14414372895*P := by
    simpa only [P,T,show (14414372895:ℕ) = 3^1*5^1*13^1*19^1*23^1*47^1*59^1*61^1 by decide,mul_assoc] using hdef
  omega

private lemma bound_b {P T : ℕ} (h : Gap 4 (P*502^1) (T*503^1))
    (hP : P ≤ 502^3) : 254012*P ≤ 252506*T := by
  obtain ⟨hl, hg⟩ := h
  have hP' : P*502^1 ≤ 502^4 := by
    exact le_trans (Nat.mul_le_mul_right (502^1) hP) (by decide)
  have hpow : (4*(P*502^1))^4 ≤ (502*(T*503^1-P*502^1))^4 := by
    rw [mul_pow (4:ℕ), mul_pow (502:ℕ)]
    calc
      _ = (P*502^1) * (4^4 * (P*502^1)^(4-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul hP' hg
  have hle : 4*(P*502^1) ≤ 502*(T*503^1-P*502^1) := by
    by_contra! hc
    exact hpow.not_gt (Nat.pow_lt_pow_left hc (by decide))
  omega

set_option maxHeartbeats 3000000 in
private lemma eliminate_b (n x0 x1 x2 x3 : ℕ)
    (hn : n < 10^21) (hnpos : 0 < n) (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hpx0 : x0.Prime) (hlx0 : 69 ≤ x0)
    (hpx1 : x1.Prime) (hlx1 : x0+2 ≤ x1)
    (hpx2 : x2.Prime) (hlx2 : x1+2 ≤ x2)
    (hpx3 : x3.Prime) (hlx3 : x2+2 ≤ x3)
    (hdvd : 3^1*5^1*13^1*19^1*23^1*47^1*59^1*67^1 * x0 * x1 * x2 * x3 ∣ n) : False := by
  have hsmall := lt_of_le_of_lt (Nat.le_of_dvd hnpos hdvd) hn
  have hdef := sig_def hnpos (show 1 < x3 from hpx3.one_lt) hdvd hd
  let P := x0*x1*x2
  let T := (1+x0)*(1+x1)*(1+x2)
  have hP : P ≤ 502^3 := by
    by_cases hx : x3 ≤ 502
    · dsimp only [P]
      rw [show (502:ℕ)^3 = 502*502*502 by decide]
      repeat' first | apply Nat.mul_le_mul | omega
    · have h := Nat.mul_le_mul_left P (show 502 ≤ x3 by omega)
      have hh : 15832180065*(P*x3) < 10^21 := by
        simpa only [P, mul_assoc, show (15832180065:ℕ) = 3^1*5^1*13^1*19^1*23^1*47^1*59^1*67^1 by decide] using hsmall
      omega
  have hbase : sig (3^1*5^1*13^1*19^1*23^1*47^1*59^1*67^1) = 31585075200 := by
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1*59^1) (67^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1) (59^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1*23^1) (47^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1) (23^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1) (19^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1) (13^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1) (5^1) by decide)]
    unfold sig
    rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 5),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 13),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 19),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 23),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 47),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 59),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 67)]
    decide
  have hcx0 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1*59^1*67^1) x0 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 59) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 67) hpx0).mpr (by omega)).pow_left 1
  have hcx1 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1*59^1*67^1*x0) x1 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 59) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 67) hpx1).mpr (by omega)).pow_left 1
    · exact (Nat.coprime_primes hpx0 hpx1).mpr (by omega)
  have hcx2 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1*59^1*67^1*x0*x1) x2 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 59) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 67) hpx2).mpr (by omega)).pow_left 1
    · exact (Nat.coprime_primes hpx0 hpx2).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx2).mpr (by omega)
  rw [sig_mul hcx2, sig_mul hcx1, sig_mul hcx0, hbase,
      sig_prime hpx0, sig_prime hpx1, sig_prime hpx2] at hdef
  have hgap : Gap 4 (P*502^1) (T*503^1) := by
    have h := (merge (by decide) (merge (by decide) (single x0) (single x1)) (merge (by decide) (single x2) (single 502)))
    simpa only [P, T, mul_assoc, pow_zero, pow_one, mul_one, one_mul, pow_succ, show 1+(502:ℕ) = 503 by decide] using h
  have hg := bound_b hgap hP
  have hh : 31585075200*T < 2*15832180065*P := by
    simpa only [P,T,show (15832180065:ℕ) = 3^1*5^1*13^1*19^1*23^1*47^1*59^1*67^1 by decide,mul_assoc] using hdef
  omega

private lemma bound_c {P T : ℕ} (h : Gap 4 (P*498^1) (T*499^1))
    (hP : P ≤ 498^3) : 249996*P ≤ 248502*T := by
  obtain ⟨hl, hg⟩ := h
  have hP' : P*498^1 ≤ 498^4 := by
    exact le_trans (Nat.mul_le_mul_right (498^1) hP) (by decide)
  have hpow : (4*(P*498^1))^4 ≤ (498*(T*499^1-P*498^1))^4 := by
    rw [mul_pow (4:ℕ), mul_pow (498:ℕ)]
    calc
      _ = (P*498^1) * (4^4 * (P*498^1)^(4-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul hP' hg
  have hle : 4*(P*498^1) ≤ 498*(T*499^1-P*498^1) := by
    by_contra! hc
    exact hpow.not_gt (Nat.pow_lt_pow_left hc (by decide))
  omega

set_option maxHeartbeats 3000000 in
private lemma eliminate_c (n x0 x1 x2 x3 : ℕ)
    (hn : n < 10^21) (hnpos : 0 < n) (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hpx0 : x0.Prime) (hlx0 : 69 ≤ x0)
    (hpx1 : x1.Prime) (hlx1 : x0+2 ≤ x1)
    (hpx2 : x2.Prime) (hlx2 : x1+2 ≤ x2)
    (hpx3 : x3.Prime) (hlx3 : x2+2 ≤ x3)
    (hdvd : 3^1*5^1*13^1*19^1*23^1*47^1*61^1*67^1 * x0 * x1 * x2 * x3 ∣ n) : False := by
  have hsmall := lt_of_le_of_lt (Nat.le_of_dvd hnpos hdvd) hn
  have hdef := sig_def hnpos (show 1 < x3 from hpx3.one_lt) hdvd hd
  let P := x0*x1*x2
  let T := (1+x0)*(1+x1)*(1+x2)
  have hP : P ≤ 498^3 := by
    by_cases hx : x3 ≤ 498
    · dsimp only [P]
      rw [show (498:ℕ)^3 = 498*498*498 by decide]
      repeat' first | apply Nat.mul_le_mul | omega
    · have h := Nat.mul_le_mul_left P (show 498 ≤ x3 by omega)
      have hh : 16368864135*(P*x3) < 10^21 := by
        simpa only [P, mul_assoc, show (16368864135:ℕ) = 3^1*5^1*13^1*19^1*23^1*47^1*61^1*67^1 by decide] using hsmall
      omega
  have hbase : sig (3^1*5^1*13^1*19^1*23^1*47^1*61^1*67^1) = 32637911040 := by
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1*61^1) (67^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1) (61^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1*23^1) (47^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1) (23^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1) (19^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1) (13^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1) (5^1) by decide)]
    unfold sig
    rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 5),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 13),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 19),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 23),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 47),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 61),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 67)]
    decide
  have hcx0 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1*61^1*67^1) x0 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 61) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 67) hpx0).mpr (by omega)).pow_left 1
  have hcx1 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1*61^1*67^1*x0) x1 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 61) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 67) hpx1).mpr (by omega)).pow_left 1
    · exact (Nat.coprime_primes hpx0 hpx1).mpr (by omega)
  have hcx2 : Nat.Coprime (3^1*5^1*13^1*19^1*23^1*47^1*61^1*67^1*x0*x1) x2 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 47) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 61) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 67) hpx2).mpr (by omega)).pow_left 1
    · exact (Nat.coprime_primes hpx0 hpx2).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx2).mpr (by omega)
  rw [sig_mul hcx2, sig_mul hcx1, sig_mul hcx0, hbase,
      sig_prime hpx0, sig_prime hpx1, sig_prime hpx2] at hdef
  have hgap : Gap 4 (P*498^1) (T*499^1) := by
    have h := (merge (by decide) (merge (by decide) (single x0) (single x1)) (merge (by decide) (single x2) (single 498)))
    simpa only [P, T, mul_assoc, pow_zero, pow_one, mul_one, one_mul, pow_succ, show 1+(498:ℕ) = 499 by decide] using h
  have hg := bound_c hgap hP
  have hh : 32637911040*T < 2*16368864135*P := by
    simpa only [P,T,show (16368864135:ℕ) = 3^1*5^1*13^1*19^1*23^1*47^1*61^1*67^1 by decide,mul_assoc] using hdef
  omega


set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro c41 c43 c53 c59 c61 c47 prior xs ys h hpair
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0, e0⟩, _, ⟨hp0, rfl, h0, he0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1, e1⟩, _, ⟨hp1, rfl, h1, he1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2, e2⟩, _, ⟨hp2, rfl, h2, he2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3, e3⟩, _, ⟨hp3, rfl, h3, he3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4, e4⟩, _, ⟨hp4, rfl, h4, he4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨x0, f0⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨x1, f1⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨x2, f2⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨x3, f3⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨x4, f4⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain ⟨⟨x5, f5⟩, _, rfl, hl6⟩ := List.length_eq_succ_iff.mp hl5
  obtain ⟨⟨x6, f6⟩, _, rfl, hl7⟩ := List.length_eq_succ_iff.mp hl6
  obtain rfl := List.length_eq_zero_iff.mp hl7
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hx0, hgt0, hpX0, ho0, hf0, hx1, hgt1, hpX1, ho1, hf1, hx2, hgt2, hpX2, ho2, hf2, hx3, hgt3, hpX3, ho3, hf3, hx4, hgt4, hpX4, ho4, hf4, hx5, hgt5, hpX5, ho5, hf5, hx6, hgt6, hpX6, ho6, hf6, _⟩
  change 39 ≤ x0 at hx0
  by_cases hc0 : 49 ≤ x0
  · refine prior [(3,e0),(5,e1),(13,e2),(19,e3),(23,e4)] [(x0,f0),(x1,f1),(x2,f2),(x3,f3),(x4,f4),(x5,f5),(x6,f6)] ?_ hpair
    exact ⟨(.cons ⟨hp0,rfl,h0,he0⟩ (.cons ⟨hp1,rfl,h1,he1⟩ (.cons ⟨hp2,rfl,h2,he2⟩ (.cons ⟨hp3,rfl,h3,he3⟩ (.cons ⟨hp4,rfl,h4,he4⟩ .nil))))), ⟨hc0, hgt0, hpX0, ho0, hf0, hx1, hgt1, hpX1, ho1, hf1, hx2, hgt2, hpX2, ho2, hf2, hx3, hgt3, hpX3, ho3, hf3, hx4, hgt4, hpX4, ho4, hf4, hx5, hgt5, hpX5, ho5, hf5, hx6, hgt6, hpX6, ho6, hf6, trivial⟩, rfl⟩
  have cases0 : x0 = 41 ∨ x0 = 43 ∨ x0 = 47 := by
    have h39' : x0 ≠ 39 := by rintro rfl; norm_num at hpX0
    have h40' : x0 ≠ 40 := by rintro rfl; norm_num at hpX0
    have h42' : x0 ≠ 42 := by rintro rfl; norm_num at hpX0
    have h44' : x0 ≠ 44 := by rintro rfl; norm_num at hpX0
    have h45' : x0 ≠ 45 := by rintro rfl; norm_num at hpX0
    have h46' : x0 ≠ 46 := by rintro rfl; norm_num at hpX0
    have h48' : x0 ≠ 48 := by rintro rfl; norm_num at hpX0
    omega
  rcases cases0 with rfl | rfl | rfl
  · refine c41 [(3,e0),(5,e1),(13,e2),(19,e3),(23,e4),(41,f0)] [(x1,f1),(x2,f2),(x3,f3),(x4,f4),(x5,f5),(x6,f6)] ?_ hpair
    exact ⟨(.cons ⟨hp0,rfl,h0,he0⟩ (.cons ⟨hp1,rfl,h1,he1⟩ (.cons ⟨hp2,rfl,h2,he2⟩ (.cons ⟨hp3,rfl,h3,he3⟩ (.cons ⟨hp4,rfl,h4,he4⟩ (.cons ⟨hpX0,rfl,hf0,fun h => by contradiction⟩ .nil)))))), ⟨hx1, hgt1, hpX1, ho1, hf1, hx2, hgt2, hpX2, ho2, hf2, hx3, hgt3, hpX3, ho3, hf3, hx4, hgt4, hpX4, ho4, hf4, hx5, hgt5, hpX5, ho5, hf5, hx6, hgt6, hpX6, ho6, hf6, trivial⟩, rfl⟩
  · by_cases hbig : 2 ≤ f0
    · intro n hn hw hd
      refine eliminate_sq43 n x1 x2 x3 x4 x5 x6 hn hw.pos hd
        hpX1 hx1 hpX2 hx2 hpX3 hx3 hpX4 hx4 hpX5 hx5 hpX6 hx6 ?_
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 h0) ?_
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 h1) ?_
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 13 h2) ?_
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 19 h3) ?_
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 23 h4) ?_
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 43 hbig) ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x1 hf1.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x2 hf2.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x3 hf3.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x4 hf4.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x5 hf5.ne') ?_
      exact dvd_pow_self x6 hf6.ne'
    have heq0 : f0 = 1 := by omega
    by_cases hc1 : 49 ≤ x1
    · refine c43 [(3,e0),(5,e1),(13,e2),(19,e3),(23,e4),(43,f0)] [(x1,f1),(x2,f2),(x3,f3),(x4,f4),(x5,f5),(x6,f6)] ?_ hpair
      exact ⟨(.cons ⟨hp0,rfl,h0,he0⟩ (.cons ⟨hp1,rfl,h1,he1⟩ (.cons ⟨hp2,rfl,h2,he2⟩ (.cons ⟨hp3,rfl,h3,he3⟩ (.cons ⟨hp4,rfl,h4,he4⟩ (.cons ⟨hpX0,rfl,hf0,fun _ => heq0.symm⟩ .nil)))))), ⟨hc1, hgt1, hpX1, ho1, hf1, hx2, hgt2, hpX2, ho2, hf2, hx3, hgt3, hpX3, ho3, hf3, hx4, hgt4, hpX4, ho4, hf4, hx5, hgt5, hpX5, ho5, hf5, hx6, hgt6, hpX6, ho6, hf6, trivial⟩, rfl⟩
    have cases1 : x1 = 47 := by
      have h45' : x1 ≠ 45 := by rintro rfl; norm_num at hpX1
      have h46' : x1 ≠ 46 := by rintro rfl; norm_num at hpX1
      have h48' : x1 ≠ 48 := by rintro rfl; norm_num at hpX1
      omega
    rcases cases1 with rfl
    · intro n hn hw hd
      refine eliminate_pair n x2 x3 x4 x5 x6 hn hw.pos hd
        hpX2 hx2 hpX3 hx3 hpX4 hx4 hpX5 hx5 hpX6 hx6 ?_
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 h0) ?_
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 h1) ?_
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 13 h2) ?_
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 19 h3) ?_
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 23 h4) ?_
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 43 hf0) ?_
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 47 hf1) ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x2 hf2.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x3 hf3.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x4 hf4.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x5 hf5.ne') ?_
      exact dvd_pow_self x6 hf6.ne'
  · by_cases hbig : 2 ≤ f0
    · intro n hn hw hd
      refine eliminate_sq47 n x1 x2 x3 x4 x5 x6 hn hw.pos hd
        hpX1 hx1 hpX2 hx2 hpX3 hx3 hpX4 hx4 hpX5 hx5 hpX6 hx6 ?_
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 h0) ?_
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 h1) ?_
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 13 h2) ?_
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 19 h3) ?_
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 23 h4) ?_
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 47 hbig) ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x1 hf1.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x2 hf2.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x3 hf3.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x4 hf4.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x5 hf5.ne') ?_
      exact dvd_pow_self x6 hf6.ne'
    have heq0 : f0 = 1 := by omega
    by_cases hc1 : 67 ≤ x1
    · refine c47 [(3,e0),(5,e1),(13,e2),(19,e3),(23,e4),(47,f0)] [(x1,f1),(x2,f2),(x3,f3),(x4,f4),(x5,f5),(x6,f6)] ?_ hpair
      exact ⟨(.cons ⟨hp0,rfl,h0,he0⟩ (.cons ⟨hp1,rfl,h1,he1⟩ (.cons ⟨hp2,rfl,h2,he2⟩ (.cons ⟨hp3,rfl,h3,he3⟩ (.cons ⟨hp4,rfl,h4,he4⟩ (.cons ⟨hpX0,rfl,hf0,fun _ => heq0.symm⟩ .nil)))))), ⟨hc1, hgt1, hpX1, ho1, hf1, hx2, hgt2, hpX2, ho2, hf2, hx3, hgt3, hpX3, ho3, hf3, hx4, hgt4, hpX4, ho4, hf4, hx5, hgt5, hpX5, ho5, hf5, hx6, hgt6, hpX6, ho6, hf6, trivial⟩, rfl⟩
    have cases1 : x1 = 53 ∨ x1 = 59 ∨ x1 = 61 := by
      have h49' : x1 ≠ 49 := by rintro rfl; norm_num at hpX1
      have h50' : x1 ≠ 50 := by rintro rfl; norm_num at hpX1
      have h51' : x1 ≠ 51 := by rintro rfl; norm_num at hpX1
      have h52' : x1 ≠ 52 := by rintro rfl; norm_num at hpX1
      have h54' : x1 ≠ 54 := by rintro rfl; norm_num at hpX1
      have h55' : x1 ≠ 55 := by rintro rfl; norm_num at hpX1
      have h56' : x1 ≠ 56 := by rintro rfl; norm_num at hpX1
      have h57' : x1 ≠ 57 := by rintro rfl; norm_num at hpX1
      have h58' : x1 ≠ 58 := by rintro rfl; norm_num at hpX1
      have h60' : x1 ≠ 60 := by rintro rfl; norm_num at hpX1
      have h62' : x1 ≠ 62 := by rintro rfl; norm_num at hpX1
      have h63' : x1 ≠ 63 := by rintro rfl; norm_num at hpX1
      have h64' : x1 ≠ 64 := by rintro rfl; norm_num at hpX1
      have h65' : x1 ≠ 65 := by rintro rfl; norm_num at hpX1
      have h66' : x1 ≠ 66 := by rintro rfl; norm_num at hpX1
      omega
    rcases cases1 with rfl | rfl | rfl
    · refine c53 [(3,e0),(5,e1),(13,e2),(19,e3),(23,e4),(47,f0),(53,f1)] [(x2,f2),(x3,f3),(x4,f4),(x5,f5),(x6,f6)] ?_ hpair
      exact ⟨(.cons ⟨hp0,rfl,h0,he0⟩ (.cons ⟨hp1,rfl,h1,he1⟩ (.cons ⟨hp2,rfl,h2,he2⟩ (.cons ⟨hp3,rfl,h3,he3⟩ (.cons ⟨hp4,rfl,h4,he4⟩ (.cons ⟨hpX0,rfl,hf0,fun _ => heq0.symm⟩ (.cons ⟨hpX1,rfl,hf1,fun h => by contradiction⟩ .nil))))))), ⟨hx2, hgt2, hpX2, ho2, hf2, hx3, hgt3, hpX3, ho3, hf3, hx4, hgt4, hpX4, ho4, hf4, hx5, hgt5, hpX5, ho5, hf5, hx6, hgt6, hpX6, ho6, hf6, trivial⟩, rfl⟩
    · by_cases hbig : 2 ≤ f1
      · intro n hn hw hd
        refine eliminate_sq59 n x2 x3 x4 x5 x6 hn hw.pos hd
          hpX2 hx2 hpX3 hx3 hpX4 hx4 hpX5 hx5 hpX6 hx6 ?_
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 h0) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 h1) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 13 h2) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 19 h3) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 23 h4) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 47 hf0) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 59 hbig) ?_
        refine Nat.mul_dvd_mul (dvd_pow_self x2 hf2.ne') ?_
        refine Nat.mul_dvd_mul (dvd_pow_self x3 hf3.ne') ?_
        refine Nat.mul_dvd_mul (dvd_pow_self x4 hf4.ne') ?_
        refine Nat.mul_dvd_mul (dvd_pow_self x5 hf5.ne') ?_
        exact dvd_pow_self x6 hf6.ne'
      have heq1 : f1 = 1 := by omega
      by_cases hc2 : 71 ≤ x2
      · refine c59 [(3,e0),(5,e1),(13,e2),(19,e3),(23,e4),(47,f0),(59,f1)] [(x2,f2),(x3,f3),(x4,f4),(x5,f5),(x6,f6)] ?_ hpair
        exact ⟨(.cons ⟨hp0,rfl,h0,he0⟩ (.cons ⟨hp1,rfl,h1,he1⟩ (.cons ⟨hp2,rfl,h2,he2⟩ (.cons ⟨hp3,rfl,h3,he3⟩ (.cons ⟨hp4,rfl,h4,he4⟩ (.cons ⟨hpX0,rfl,hf0,fun _ => heq0.symm⟩ (.cons ⟨hpX1,rfl,hf1,fun _ => heq1.symm⟩ .nil))))))), ⟨hc2, hgt2, hpX2, ho2, hf2, hx3, hgt3, hpX3, ho3, hf3, hx4, hgt4, hpX4, ho4, hf4, hx5, hgt5, hpX5, ho5, hf5, hx6, hgt6, hpX6, ho6, hf6, trivial⟩, rfl⟩
      have cases2 : x2 = 61 ∨ x2 = 67 := by
        have h62' : x2 ≠ 62 := by rintro rfl; norm_num at hpX2
        have h63' : x2 ≠ 63 := by rintro rfl; norm_num at hpX2
        have h64' : x2 ≠ 64 := by rintro rfl; norm_num at hpX2
        have h65' : x2 ≠ 65 := by rintro rfl; norm_num at hpX2
        have h66' : x2 ≠ 66 := by rintro rfl; norm_num at hpX2
        have h68' : x2 ≠ 68 := by rintro rfl; norm_num at hpX2
        have h69' : x2 ≠ 69 := by rintro rfl; norm_num at hpX2
        have h70' : x2 ≠ 70 := by rintro rfl; norm_num at hpX2
        omega
      rcases cases2 with rfl | rfl
      · intro n hn hw hd
        refine eliminate_a n x3 x4 x5 x6 hn hw.pos hd
          hpX3 hx3 hpX4 hx4 hpX5 hx5 hpX6 hx6 ?_
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 h0) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 h1) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 13 h2) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 19 h3) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 23 h4) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 47 hf0) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 59 hf1) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 61 hf2) ?_
        refine Nat.mul_dvd_mul (dvd_pow_self x3 hf3.ne') ?_
        refine Nat.mul_dvd_mul (dvd_pow_self x4 hf4.ne') ?_
        refine Nat.mul_dvd_mul (dvd_pow_self x5 hf5.ne') ?_
        exact dvd_pow_self x6 hf6.ne'
      · intro n hn hw hd
        refine eliminate_b n x3 x4 x5 x6 hn hw.pos hd
          hpX3 hx3 hpX4 hx4 hpX5 hx5 hpX6 hx6 ?_
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 h0) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 h1) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 13 h2) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 19 h3) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 23 h4) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 47 hf0) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 59 hf1) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 67 hf2) ?_
        refine Nat.mul_dvd_mul (dvd_pow_self x3 hf3.ne') ?_
        refine Nat.mul_dvd_mul (dvd_pow_self x4 hf4.ne') ?_
        refine Nat.mul_dvd_mul (dvd_pow_self x5 hf5.ne') ?_
        exact dvd_pow_self x6 hf6.ne'
    · by_cases hbig : 2 ≤ f1
      · intro n hn hw hd
        refine eliminate_sq61 n x2 x3 x4 x5 x6 hn hw.pos hd
          hpX2 hx2 hpX3 hx3 hpX4 hx4 hpX5 hx5 hpX6 hx6 ?_
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 h0) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 h1) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 13 h2) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 19 h3) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 23 h4) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 47 hf0) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 61 hbig) ?_
        refine Nat.mul_dvd_mul (dvd_pow_self x2 hf2.ne') ?_
        refine Nat.mul_dvd_mul (dvd_pow_self x3 hf3.ne') ?_
        refine Nat.mul_dvd_mul (dvd_pow_self x4 hf4.ne') ?_
        refine Nat.mul_dvd_mul (dvd_pow_self x5 hf5.ne') ?_
        exact dvd_pow_self x6 hf6.ne'
      have heq1 : f1 = 1 := by omega
      by_cases hc2 : 71 ≤ x2
      · refine c61 [(3,e0),(5,e1),(13,e2),(19,e3),(23,e4),(47,f0),(61,f1)] [(x2,f2),(x3,f3),(x4,f4),(x5,f5),(x6,f6)] ?_ hpair
        exact ⟨(.cons ⟨hp0,rfl,h0,he0⟩ (.cons ⟨hp1,rfl,h1,he1⟩ (.cons ⟨hp2,rfl,h2,he2⟩ (.cons ⟨hp3,rfl,h3,he3⟩ (.cons ⟨hp4,rfl,h4,he4⟩ (.cons ⟨hpX0,rfl,hf0,fun _ => heq0.symm⟩ (.cons ⟨hpX1,rfl,hf1,fun _ => heq1.symm⟩ .nil))))))), ⟨hc2, hgt2, hpX2, ho2, hf2, hx3, hgt3, hpX3, ho3, hf3, hx4, hgt4, hpX4, ho4, hf4, hx5, hgt5, hpX5, ho5, hf5, hx6, hgt6, hpX6, ho6, hf6, trivial⟩, rfl⟩
      have cases2 : x2 = 67 := by
        have h63' : x2 ≠ 63 := by rintro rfl; norm_num at hpX2
        have h64' : x2 ≠ 64 := by rintro rfl; norm_num at hpX2
        have h65' : x2 ≠ 65 := by rintro rfl; norm_num at hpX2
        have h66' : x2 ≠ 66 := by rintro rfl; norm_num at hpX2
        have h68' : x2 ≠ 68 := by rintro rfl; norm_num at hpX2
        have h69' : x2 ≠ 69 := by rintro rfl; norm_num at hpX2
        have h70' : x2 ≠ 70 := by rintro rfl; norm_num at hpX2
        omega
      rcases cases2 with rfl
      · intro n hn hw hd
        refine eliminate_c n x3 x4 x5 x6 hn hw.pos hd
          hpX3 hx3 hpX4 hx4 hpX5 hx5 hpX6 hx6 ?_
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 h0) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 h1) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 13 h2) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 19 h3) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 23 h4) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 47 hf0) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 61 hf1) ?_
        refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 67 hf2) ?_
        refine Nat.mul_dvd_mul (dvd_pow_self x3 hf3.ne') ?_
        refine Nat.mul_dvd_mul (dvd_pow_self x4 hf4.ne') ?_
        refine Nat.mul_dvd_mul (dvd_pow_self x5 hf5.ne') ?_
        exact dvd_pow_self x6 hf6.ne'
