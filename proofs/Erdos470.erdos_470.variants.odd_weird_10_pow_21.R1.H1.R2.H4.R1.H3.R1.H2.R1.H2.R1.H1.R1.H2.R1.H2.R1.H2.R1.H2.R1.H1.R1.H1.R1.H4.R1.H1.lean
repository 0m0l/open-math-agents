import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1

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


private lemma bound0 {P T : ℕ} (h : Gap 8 (P*166^3) (T*167^3))
    (hP : P ≤ 166^5) : 795927504*P ≤ 773138858*T := by
  obtain ⟨hl, hg⟩ := h
  have hP' : P*166^3 ≤ 166^8 := by
    exact le_trans (Nat.mul_le_mul_right (166^3) hP) (by decide)
  have hpow : (8*(P*166^3))^8 ≤ (166*(T*167^3-P*166^3))^8 := by
    rw [mul_pow (8:ℕ), mul_pow (166:ℕ)]
    calc
      _ = (P*166^3) * (8^8 * (P*166^3)^(8-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul hP' hg
  have hle : 8*(P*166^3) ≤ 166*(T*167^3-P*166^3) := by
    by_contra! hc
    exact hpow.not_gt (Nat.pow_lt_pow_left hc (by decide))
  omega

set_option maxHeartbeats 3000000 in
private lemma eliminate0 (n x0 x1 x2 x3 x4 x5 x6 : ℕ)
    (hn : n < 10^21) (hnpos : 0 < n) (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hpx0 : x0.Prime) (hlx0 : 25 ≤ x0)
    (hpx1 : x1.Prime) (hlx1 : x0+2 ≤ x1)
    (hpx2 : x2.Prime) (hlx2 : x1+2 ≤ x2)
    (hpx3 : x3.Prime) (hlx3 : x2+2 ≤ x3)
    (hpx4 : x4.Prime) (hlx4 : x3+2 ≤ x4)
    (hpx5 : x5.Prime) (hlx5 : x4+2 ≤ x5)
    (hpx6 : x6.Prime) (hlx6 : x5+2 ≤ x6)
    (hu : x0 ≤ 31)
    (hdvd : 3^1*5^1*13^1*19^1*23^2 * x0 * x1 * x2 * x3 * x4 * x5 * x6 ∣ n) : False := by
  have hsmall := lt_of_le_of_lt (Nat.le_of_dvd hnpos hdvd) hn
  have hdef := sig_def hnpos (show 1 < x6 from hpx6.one_lt) hdvd hd
  let P := x1*x2*x3*x4*x5
  let T := (1+x1)*(1+x2)*(1+x3)*(1+x4)*(1+x5)
  have hP : P ≤ 166^5 := by
    by_cases hx : x6 ≤ 166
    · dsimp only [P]
      rw [show (166:ℕ)^5 = 166*166*166*166*166 by decide]
      repeat' first | apply Nat.mul_le_mul | omega
    · have h := Nat.mul_le_mul_left P (show 166 ≤ x6 by omega)
      have h' := Nat.mul_le_mul_right (P*x6) hlx0
      have hh : 1959945*(x0*(P*x6)) < 10^21 := by
        simpa only [P, mul_assoc, show (1959945:ℕ) = 3^1*5^1*13^1*19^1*23^2 by decide] using hsmall
      omega
  have hbase : sig (3^1*5^1*13^1*19^1*23^2) = 3716160 := by
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1) (23^2) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1) (19^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1) (13^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1) (5^1) by decide)]
    unfold sig
    rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 5),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 13),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 19),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 23)]
    decide
  have hcx0 : Nat.Coprime (3^1*5^1*13^1*19^1*23^2) x0 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx0).mpr (by omega)).pow_left 2
  have hcx1 : Nat.Coprime (3^1*5^1*13^1*19^1*23^2*x0) x1 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx1).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx1).mpr (by omega)
  have hcx2 : Nat.Coprime (3^1*5^1*13^1*19^1*23^2*x0*x1) x2 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx2).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx2).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx2).mpr (by omega)
  have hcx3 : Nat.Coprime (3^1*5^1*13^1*19^1*23^2*x0*x1*x2) x3 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx3).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx3).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx3).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx3).mpr (by omega)
  have hcx4 : Nat.Coprime (3^1*5^1*13^1*19^1*23^2*x0*x1*x2*x3) x4 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx4).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx4).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx4).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx4).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx4).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx4).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx4).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx4).mpr (by omega)
    · exact (Nat.coprime_primes hpx3 hpx4).mpr (by omega)
  have hcx5 : Nat.Coprime (3^1*5^1*13^1*19^1*23^2*x0*x1*x2*x3*x4) x5 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx5).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx5).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx5).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx5).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx5).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx5).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx5).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx5).mpr (by omega)
    · exact (Nat.coprime_primes hpx3 hpx5).mpr (by omega)
    · exact (Nat.coprime_primes hpx4 hpx5).mpr (by omega)
  rw [sig_mul hcx5, sig_mul hcx4, sig_mul hcx3, sig_mul hcx2, sig_mul hcx1, sig_mul hcx0, hbase,
      sig_prime hpx0, sig_prime hpx1, sig_prime hpx2, sig_prime hpx3, sig_prime hpx4, sig_prime hpx5] at hdef
  have hgap : Gap 8 (P*166^3) (T*167^3) := by
    have h := (merge (by decide) (merge (by decide) (merge (by decide) (single x1) (single x2)) (merge (by decide) (single x3) (single x4))) (merge (by decide) (merge (by decide) (single x5) (single 166)) (merge (by decide) (single 166) (single 166))))
    simpa only [P, T, mul_assoc, pow_zero, pow_one, mul_one, one_mul, pow_succ, show 1+(166:ℕ) = 167 by decide] using h
  have hg := bound0 hgap hP
  have hh : 3716160*((1+x0)*T) < 2*1959945*(x0*P) := by
    simpa only [P,T,show (1959945:ℕ) = 3^1*5^1*13^1*19^1*23^2 by decide,mul_assoc] using hdef
  have hx := Nat.mul_le_mul_right T hu
  have hy := Nat.mul_le_mul_left x0 hg
  rw [add_mul, one_mul, mul_add] at hh
  rw [mul_left_comm x0, mul_left_comm x0 _ T] at hy
  omega

private lemma bound1 {P T : ℕ} (h : Gap 8 (P*81^2) (T*82^2))
    (hP : P ≤ 81^6) : 583929*P ≤ 544644*T := by
  obtain ⟨hl, hg⟩ := h
  have hP' : P*81^2 ≤ 81^8 := by
    exact le_trans (Nat.mul_le_mul_right (81^2) hP) (by decide)
  have hpow : (8*(P*81^2))^8 ≤ (81*(T*82^2-P*81^2))^8 := by
    rw [mul_pow (8:ℕ), mul_pow (81:ℕ)]
    calc
      _ = (P*81^2) * (8^8 * (P*81^2)^(8-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul hP' hg
  have hle : 8*(P*81^2) ≤ 81*(T*82^2-P*81^2) := by
    by_contra! hc
    exact hpow.not_gt (Nat.pow_lt_pow_left hc (by decide))
  omega

set_option maxHeartbeats 3000000 in
private lemma eliminate1 (n x0 x1 x2 x3 x4 x5 x6 : ℕ)
    (hn : n < 10^21) (hnpos : 0 < n) (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hpx0 : x0.Prime) (hlx0 : 25 ≤ x0)
    (hpx1 : x1.Prime) (hlx1 : x0+2 ≤ x1)
    (hpx2 : x2.Prime) (hlx2 : x1+2 ≤ x2)
    (hpx3 : x3.Prime) (hlx3 : x2+2 ≤ x3)
    (hpx4 : x4.Prime) (hlx4 : x3+2 ≤ x4)
    (hpx5 : x5.Prime) (hlx5 : x4+2 ≤ x5)
    (hpx6 : x6.Prime) (hlx6 : x5+2 ≤ x6)
    (hdvd : 3^1*5^1*13^1*19^1*23^3 * x0 * x1 * x2 * x3 * x4 * x5 * x6 ∣ n) : False := by
  have hsmall := lt_of_le_of_lt (Nat.le_of_dvd hnpos hdvd) hn
  have hdef := sig_def hnpos (show 1 < x6 from hpx6.one_lt) hdvd hd
  let P := x0*x1*x2*x3*x4*x5
  let T := (1+x0)*(1+x1)*(1+x2)*(1+x3)*(1+x4)*(1+x5)
  have hP : P ≤ 81^6 := by
    by_cases hx : x6 ≤ 81
    · dsimp only [P]
      rw [show (81:ℕ)^6 = 81*81*81*81*81*81 by decide]
      repeat' first | apply Nat.mul_le_mul | omega
    · have h := Nat.mul_le_mul_left P (show 81 ≤ x6 by omega)
      have hh : 45078735*(P*x6) < 10^21 := by
        simpa only [P, mul_assoc, show (45078735:ℕ) = 3^1*5^1*13^1*19^1*23^3 by decide] using hsmall
      omega
  have hbase : sig (3^1*5^1*13^1*19^1*23^3) = 85478400 := by
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1*19^1) (23^3) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1*13^1) (19^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1*5^1) (13^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1) (5^1) by decide)]
    unfold sig
    rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 5),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 13),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 19),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 23)]
    decide
  have hcx0 : Nat.Coprime (3^1*5^1*13^1*19^1*23^3) x0 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx0).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx0).mpr (by omega)).pow_left 3
  have hcx1 : Nat.Coprime (3^1*5^1*13^1*19^1*23^3*x0) x1 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx1).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx1).mpr (by omega)).pow_left 3
    · exact (Nat.coprime_primes hpx0 hpx1).mpr (by omega)
  have hcx2 : Nat.Coprime (3^1*5^1*13^1*19^1*23^3*x0*x1) x2 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx2).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx2).mpr (by omega)).pow_left 3
    · exact (Nat.coprime_primes hpx0 hpx2).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx2).mpr (by omega)
  have hcx3 : Nat.Coprime (3^1*5^1*13^1*19^1*23^3*x0*x1*x2) x3 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx3).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx3).mpr (by omega)).pow_left 3
    · exact (Nat.coprime_primes hpx0 hpx3).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx3).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx3).mpr (by omega)
  have hcx4 : Nat.Coprime (3^1*5^1*13^1*19^1*23^3*x0*x1*x2*x3) x4 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx4).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx4).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx4).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx4).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx4).mpr (by omega)).pow_left 3
    · exact (Nat.coprime_primes hpx0 hpx4).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx4).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx4).mpr (by omega)
    · exact (Nat.coprime_primes hpx3 hpx4).mpr (by omega)
  have hcx5 : Nat.Coprime (3^1*5^1*13^1*19^1*23^3*x0*x1*x2*x3*x4) x5 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx5).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hpx5).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hpx5).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hpx5).mpr (by omega)).pow_left 1
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hpx5).mpr (by omega)).pow_left 3
    · exact (Nat.coprime_primes hpx0 hpx5).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx5).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx5).mpr (by omega)
    · exact (Nat.coprime_primes hpx3 hpx5).mpr (by omega)
    · exact (Nat.coprime_primes hpx4 hpx5).mpr (by omega)
  rw [sig_mul hcx5, sig_mul hcx4, sig_mul hcx3, sig_mul hcx2, sig_mul hcx1, sig_mul hcx0, hbase,
      sig_prime hpx0, sig_prime hpx1, sig_prime hpx2, sig_prime hpx3, sig_prime hpx4, sig_prime hpx5] at hdef
  have hgap : Gap 8 (P*81^2) (T*82^2) := by
    have h := (merge (by decide) (merge (by decide) (merge (by decide) (single x0) (single x1)) (merge (by decide) (single x2) (single x3))) (merge (by decide) (merge (by decide) (single x4) (single x5)) (merge (by decide) (single 81) (single 81))))
    simpa only [P, T, mul_assoc, pow_zero, pow_one, mul_one, one_mul, pow_succ, show 1+(81:ℕ) = 82 by decide] using h
  have hg := bound1 hgap hP
  have hh : 85478400*T < 2*45078735*P := by
    simpa only [P,T,show (45078735:ℕ) = 3^1*5^1*13^1*19^1*23^3 by decide,mul_assoc] using hdef
  omega

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro prior xs ys h hpair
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
  change 1 ≤ e0 at h0
  change 1 ≤ e1 at h1
  change 1 ≤ e2 at h2
  change 1 ≤ e3 at h3
  change 2 ≤ e4 at h4
  by_cases hexp : 3 ≤ e4
  · intro n hn hw hd
    refine eliminate1 n x0 x1 x2 x3 x4 x5 x6 hn hw.pos hd
      hpX0 hx0 hpX1 hx1 hpX2 hx2 hpX3 hx3 hpX4 hx4 hpX5 hx5 hpX6 hx6 ?_
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 h0) ?_
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 h1) ?_
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 13 h2) ?_
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 19 h3) ?_
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 23 hexp) ?_
    refine Nat.mul_dvd_mul (dvd_pow_self x0 hf0.ne') ?_
    refine Nat.mul_dvd_mul (dvd_pow_self x1 hf1.ne') ?_
    refine Nat.mul_dvd_mul (dvd_pow_self x2 hf2.ne') ?_
    refine Nat.mul_dvd_mul (dvd_pow_self x3 hf3.ne') ?_
    refine Nat.mul_dvd_mul (dvd_pow_self x4 hf4.ne') ?_
    refine Nat.mul_dvd_mul (dvd_pow_self x5 hf5.ne') ?_
    exact dvd_pow_self x6 hf6.ne'
  by_cases hc : 33 ≤ x0
  · refine prior _ _ ?_ hpair
    exact ⟨(.cons ⟨hp0,rfl,h0,he0⟩ (.cons ⟨hp1,rfl,h1,he1⟩ (.cons ⟨hp2,rfl,h2,he2⟩ (.cons ⟨hp3,rfl,h3,he3⟩ (.cons ⟨hp4,rfl,h4,fun _ => by dsimp; omega⟩ .nil))))), ⟨hc, hgt0, hpX0, ho0, hf0, hx1, hgt1, hpX1, ho1, hf1, hx2, hgt2, hpX2, ho2, hf2, hx3, hgt3, hpX3, ho3, hf3, hx4, hgt4, hpX4, ho4, hf4, hx5, hgt5, hpX5, ho5, hf5, hx6, hgt6, hpX6, ho6, hf6, trivial⟩, rfl⟩
  have hu : x0 ≤ 31 := by obtain ⟨w,hw⟩ := ho0; omega
  intro n hn hw hd
  refine eliminate0 n x0 x1 x2 x3 x4 x5 x6 hn hw.pos hd
    hpX0 hx0 hpX1 hx1 hpX2 hx2 hpX3 hx3 hpX4 hx4 hpX5 hx5 hpX6 hx6 hu ?_
  dsimp only [n]
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 h0) ?_
  refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 h1) ?_
  refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 13 h2) ?_
  refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 19 h3) ?_
  refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 23 h4) ?_
  refine Nat.mul_dvd_mul (dvd_pow_self x0 hf0.ne') ?_
  refine Nat.mul_dvd_mul (dvd_pow_self x1 hf1.ne') ?_
  refine Nat.mul_dvd_mul (dvd_pow_self x2 hf2.ne') ?_
  refine Nat.mul_dvd_mul (dvd_pow_self x3 hf3.ne') ?_
  refine Nat.mul_dvd_mul (dvd_pow_self x4 hf4.ne') ?_
  refine Nat.mul_dvd_mul (dvd_pow_self x5 hf5.ne') ?_
  exact dvd_pow_self x6 hf6.ne'
