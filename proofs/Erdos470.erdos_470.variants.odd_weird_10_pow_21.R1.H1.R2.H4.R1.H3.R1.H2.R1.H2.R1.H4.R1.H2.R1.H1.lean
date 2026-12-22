import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1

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


private lemma bound0 {P T : ℕ} (h : Gap 8 (P*84^0) (T*85^0))
    (hP : P ≤ 84^8) : 92*P ≤ 84*T := by
  obtain ⟨hl, hg⟩ := h
  have hP' : P*84^0 ≤ 84^8 := by
    exact le_trans (Nat.mul_le_mul_right (84^0) hP) (by decide)
  have hpow : (8*(P*84^0))^8 ≤ (84*(T*85^0-P*84^0))^8 := by
    rw [mul_pow (8:ℕ), mul_pow (84:ℕ)]
    calc
      _ = (P*84^0) * (8^8 * (P*84^0)^(8-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul hP' hg
  have hle : 8*(P*84^0) ≤ 84*(T*85^0-P*84^0) := by
    by_contra! hc
    exact hpow.not_gt (Nat.pow_lt_pow_left hc (by decide))
  omega

set_option maxHeartbeats 3000000 in
private lemma eliminate0 (n x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℕ)
    (hn : n < 10^21) (hnpos : 0 < n) (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hpx0 : x0.Prime) (hlx0 : 9 ≤ x0)
    (hpx1 : x1.Prime) (hlx1 : x0+2 ≤ x1)
    (hpx2 : x2.Prime) (hlx2 : x1+2 ≤ x2)
    (hpx3 : x3.Prime) (hlx3 : x2+2 ≤ x3)
    (hpx4 : x4.Prime) (hlx4 : x3+2 ≤ x4)
    (hpx5 : x5.Prime) (hlx5 : x4+2 ≤ x5)
    (hpx6 : x6.Prime) (hlx6 : x5+2 ≤ x6)
    (hpx7 : x7.Prime) (hlx7 : x6+2 ≤ x7)
    (hpx8 : x8.Prime) (hlx8 : x7+2 ≤ x8)
    (hpx9 : x9.Prime) (hlx9 : x8+2 ≤ x9)
    (hu : x0 ≤ 13)
    (hdvd : 3^4*7^1 * x0 * x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9 ∣ n) : False := by
  have hsmall := lt_of_le_of_lt (Nat.le_of_dvd hnpos hdvd) hn
  have hdef := sig_def hnpos (show 1 < x9 from hpx9.one_lt) hdvd hd
  let P := x1*x2*x3*x4*x5*x6*x7*x8
  let T := (1+x1)*(1+x2)*(1+x3)*(1+x4)*(1+x5)*(1+x6)*(1+x7)*(1+x8)
  have hP : P ≤ 84^8 := by
    by_cases hx : x9 ≤ 84
    · dsimp only [P]
      rw [show (84:ℕ)^8 = 84*84*84*84*84*84*84*84 by decide]
      repeat' first | apply Nat.mul_le_mul | omega
    · have h := Nat.mul_le_mul_left P (show 84 ≤ x9 by omega)
      have h' := Nat.mul_le_mul_right (P*x9) hlx0
      have hh : 567*(x0*(P*x9)) < 10^21 := by
        simpa only [P, mul_assoc, show (567:ℕ) = 3^4*7^1 by decide] using hsmall
      omega
  have hbase : sig (3^4*7^1) = 968 := by
    rw [sig_mul (show Nat.Coprime (3^4) (7^1) by decide)]
    unfold sig
    rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 7)]
    decide
  have hcx0 : Nat.Coprime (3^4*7^1) x0 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx0).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx0).mpr (by omega)).pow_left 1
  have hcx1 : Nat.Coprime (3^4*7^1*x0) x1 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx1).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx1).mpr (by omega)).pow_left 1
    · exact (Nat.coprime_primes hpx0 hpx1).mpr (by omega)
  have hcx2 : Nat.Coprime (3^4*7^1*x0*x1) x2 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx2).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx2).mpr (by omega)).pow_left 1
    · exact (Nat.coprime_primes hpx0 hpx2).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx2).mpr (by omega)
  have hcx3 : Nat.Coprime (3^4*7^1*x0*x1*x2) x3 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx3).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx3).mpr (by omega)).pow_left 1
    · exact (Nat.coprime_primes hpx0 hpx3).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx3).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx3).mpr (by omega)
  have hcx4 : Nat.Coprime (3^4*7^1*x0*x1*x2*x3) x4 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx4).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx4).mpr (by omega)).pow_left 1
    · exact (Nat.coprime_primes hpx0 hpx4).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx4).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx4).mpr (by omega)
    · exact (Nat.coprime_primes hpx3 hpx4).mpr (by omega)
  have hcx5 : Nat.Coprime (3^4*7^1*x0*x1*x2*x3*x4) x5 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx5).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx5).mpr (by omega)).pow_left 1
    · exact (Nat.coprime_primes hpx0 hpx5).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx5).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx5).mpr (by omega)
    · exact (Nat.coprime_primes hpx3 hpx5).mpr (by omega)
    · exact (Nat.coprime_primes hpx4 hpx5).mpr (by omega)
  have hcx6 : Nat.Coprime (3^4*7^1*x0*x1*x2*x3*x4*x5) x6 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx6).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx6).mpr (by omega)).pow_left 1
    · exact (Nat.coprime_primes hpx0 hpx6).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx6).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx6).mpr (by omega)
    · exact (Nat.coprime_primes hpx3 hpx6).mpr (by omega)
    · exact (Nat.coprime_primes hpx4 hpx6).mpr (by omega)
    · exact (Nat.coprime_primes hpx5 hpx6).mpr (by omega)
  have hcx7 : Nat.Coprime (3^4*7^1*x0*x1*x2*x3*x4*x5*x6) x7 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx7).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx7).mpr (by omega)).pow_left 1
    · exact (Nat.coprime_primes hpx0 hpx7).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx7).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx7).mpr (by omega)
    · exact (Nat.coprime_primes hpx3 hpx7).mpr (by omega)
    · exact (Nat.coprime_primes hpx4 hpx7).mpr (by omega)
    · exact (Nat.coprime_primes hpx5 hpx7).mpr (by omega)
    · exact (Nat.coprime_primes hpx6 hpx7).mpr (by omega)
  have hcx8 : Nat.Coprime (3^4*7^1*x0*x1*x2*x3*x4*x5*x6*x7) x8 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx8).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx8).mpr (by omega)).pow_left 1
    · exact (Nat.coprime_primes hpx0 hpx8).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx8).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx8).mpr (by omega)
    · exact (Nat.coprime_primes hpx3 hpx8).mpr (by omega)
    · exact (Nat.coprime_primes hpx4 hpx8).mpr (by omega)
    · exact (Nat.coprime_primes hpx5 hpx8).mpr (by omega)
    · exact (Nat.coprime_primes hpx6 hpx8).mpr (by omega)
    · exact (Nat.coprime_primes hpx7 hpx8).mpr (by omega)
  rw [sig_mul hcx8, sig_mul hcx7, sig_mul hcx6, sig_mul hcx5, sig_mul hcx4, sig_mul hcx3, sig_mul hcx2, sig_mul hcx1, sig_mul hcx0, hbase,
      sig_prime hpx0, sig_prime hpx1, sig_prime hpx2, sig_prime hpx3, sig_prime hpx4, sig_prime hpx5, sig_prime hpx6, sig_prime hpx7, sig_prime hpx8] at hdef
  have hgap : Gap 8 (P*84^0) (T*85^0) := by
    have h := (merge (by decide) (merge (by decide) (merge (by decide) (single x1) (single x2)) (merge (by decide) (single x3) (single x4))) (merge (by decide) (merge (by decide) (single x5) (single x6)) (merge (by decide) (single x7) (single x8))))
    simpa only [P, T, mul_assoc, pow_zero, pow_one, mul_one, one_mul, pow_succ, show 1+(84:ℕ) = 85 by decide] using h
  have hg := bound0 hgap hP
  have hh : 968*((1+x0)*T) < 2*567*(x0*P) := by
    simpa only [P,T,show (567:ℕ) = 3^4*7^1 by decide,mul_assoc] using hdef
  have hx := Nat.mul_le_mul_right T hu
  have hy := Nat.mul_le_mul_left x0 hg
  rw [add_mul, one_mul, mul_add] at hh
  rw [mul_left_comm x0, mul_left_comm x0 _ T] at hy
  omega

private lemma bound1 {P T : ℕ} (h : Gap 8 (P*68^0) (T*69^0))
    (hP : P ≤ 68^8) : 76*P ≤ 68*T := by
  obtain ⟨hl, hg⟩ := h
  have hP' : P*68^0 ≤ 68^8 := by
    exact le_trans (Nat.mul_le_mul_right (68^0) hP) (by decide)
  have hpow : (8*(P*68^0))^8 ≤ (68*(T*69^0-P*68^0))^8 := by
    rw [mul_pow (8:ℕ), mul_pow (68:ℕ)]
    calc
      _ = (P*68^0) * (8^8 * (P*68^0)^(8-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul hP' hg
  have hle : 8*(P*68^0) ≤ 68*(T*69^0-P*68^0) := by
    by_contra! hc
    exact hpow.not_gt (Nat.pow_lt_pow_left hc (by decide))
  omega

set_option maxHeartbeats 3000000 in
private lemma eliminate1 (n x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℕ)
    (hn : n < 10^21) (hnpos : 0 < n) (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hpx0 : x0.Prime) (hlx0 : 9 ≤ x0)
    (hpx1 : x1.Prime) (hlx1 : x0+2 ≤ x1)
    (hpx2 : x2.Prime) (hlx2 : x1+2 ≤ x2)
    (hpx3 : x3.Prime) (hlx3 : x2+2 ≤ x3)
    (hpx4 : x4.Prime) (hlx4 : x3+2 ≤ x4)
    (hpx5 : x5.Prime) (hlx5 : x4+2 ≤ x5)
    (hpx6 : x6.Prime) (hlx6 : x5+2 ≤ x6)
    (hpx7 : x7.Prime) (hlx7 : x6+2 ≤ x7)
    (hpx8 : x8.Prime) (hlx8 : x7+2 ≤ x8)
    (hpx9 : x9.Prime) (hlx9 : x8+2 ≤ x9)
    (hu : x0 ≤ 30)
    (hdvd : 3^4*7^2 * x0 * x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9 ∣ n) : False := by
  have hsmall := lt_of_le_of_lt (Nat.le_of_dvd hnpos hdvd) hn
  have hdef := sig_def hnpos (show 1 < x9 from hpx9.one_lt) hdvd hd
  let P := x1*x2*x3*x4*x5*x6*x7*x8
  let T := (1+x1)*(1+x2)*(1+x3)*(1+x4)*(1+x5)*(1+x6)*(1+x7)*(1+x8)
  have hP : P ≤ 68^8 := by
    by_cases hx : x9 ≤ 68
    · dsimp only [P]
      rw [show (68:ℕ)^8 = 68*68*68*68*68*68*68*68 by decide]
      repeat' first | apply Nat.mul_le_mul | omega
    · have h := Nat.mul_le_mul_left P (show 68 ≤ x9 by omega)
      have h' := Nat.mul_le_mul_right (P*x9) hlx0
      have hh : 3969*(x0*(P*x9)) < 10^21 := by
        simpa only [P, mul_assoc, show (3969:ℕ) = 3^4*7^2 by decide] using hsmall
      omega
  have hbase : sig (3^4*7^2) = 6897 := by
    rw [sig_mul (show Nat.Coprime (3^4) (7^2) by decide)]
    unfold sig
    rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 7)]
    decide
  have hcx0 : Nat.Coprime (3^4*7^2) x0 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx0).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx0).mpr (by omega)).pow_left 2
  have hcx1 : Nat.Coprime (3^4*7^2*x0) x1 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx1).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx1).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx1).mpr (by omega)
  have hcx2 : Nat.Coprime (3^4*7^2*x0*x1) x2 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx2).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx2).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx2).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx2).mpr (by omega)
  have hcx3 : Nat.Coprime (3^4*7^2*x0*x1*x2) x3 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx3).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx3).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx3).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx3).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx3).mpr (by omega)
  have hcx4 : Nat.Coprime (3^4*7^2*x0*x1*x2*x3) x4 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx4).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx4).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx4).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx4).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx4).mpr (by omega)
    · exact (Nat.coprime_primes hpx3 hpx4).mpr (by omega)
  have hcx5 : Nat.Coprime (3^4*7^2*x0*x1*x2*x3*x4) x5 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx5).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx5).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx5).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx5).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx5).mpr (by omega)
    · exact (Nat.coprime_primes hpx3 hpx5).mpr (by omega)
    · exact (Nat.coprime_primes hpx4 hpx5).mpr (by omega)
  have hcx6 : Nat.Coprime (3^4*7^2*x0*x1*x2*x3*x4*x5) x6 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx6).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx6).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx6).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx6).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx6).mpr (by omega)
    · exact (Nat.coprime_primes hpx3 hpx6).mpr (by omega)
    · exact (Nat.coprime_primes hpx4 hpx6).mpr (by omega)
    · exact (Nat.coprime_primes hpx5 hpx6).mpr (by omega)
  have hcx7 : Nat.Coprime (3^4*7^2*x0*x1*x2*x3*x4*x5*x6) x7 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx7).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx7).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx7).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx7).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx7).mpr (by omega)
    · exact (Nat.coprime_primes hpx3 hpx7).mpr (by omega)
    · exact (Nat.coprime_primes hpx4 hpx7).mpr (by omega)
    · exact (Nat.coprime_primes hpx5 hpx7).mpr (by omega)
    · exact (Nat.coprime_primes hpx6 hpx7).mpr (by omega)
  have hcx8 : Nat.Coprime (3^4*7^2*x0*x1*x2*x3*x4*x5*x6*x7) x8 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx8).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx8).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx8).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx8).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx8).mpr (by omega)
    · exact (Nat.coprime_primes hpx3 hpx8).mpr (by omega)
    · exact (Nat.coprime_primes hpx4 hpx8).mpr (by omega)
    · exact (Nat.coprime_primes hpx5 hpx8).mpr (by omega)
    · exact (Nat.coprime_primes hpx6 hpx8).mpr (by omega)
    · exact (Nat.coprime_primes hpx7 hpx8).mpr (by omega)
  rw [sig_mul hcx8, sig_mul hcx7, sig_mul hcx6, sig_mul hcx5, sig_mul hcx4, sig_mul hcx3, sig_mul hcx2, sig_mul hcx1, sig_mul hcx0, hbase,
      sig_prime hpx0, sig_prime hpx1, sig_prime hpx2, sig_prime hpx3, sig_prime hpx4, sig_prime hpx5, sig_prime hpx6, sig_prime hpx7, sig_prime hpx8] at hdef
  have hgap : Gap 8 (P*68^0) (T*69^0) := by
    have h := (merge (by decide) (merge (by decide) (merge (by decide) (single x1) (single x2)) (merge (by decide) (single x3) (single x4))) (merge (by decide) (merge (by decide) (single x5) (single x6)) (merge (by decide) (single x7) (single x8))))
    simpa only [P, T, mul_assoc, pow_zero, pow_one, mul_one, one_mul, pow_succ, show 1+(68:ℕ) = 69 by decide] using h
  have hg := bound1 hgap hP
  have hh : 6897*((1+x0)*T) < 2*3969*(x0*P) := by
    simpa only [P,T,show (3969:ℕ) = 3^4*7^2 by decide,mul_assoc] using hdef
  have hx := Nat.mul_le_mul_right T hu
  have hy := Nat.mul_le_mul_left x0 hg
  rw [add_mul, one_mul, mul_add] at hh
  rw [mul_left_comm x0, mul_left_comm x0 _ T] at hy
  omega

private lemma bound2 {P T : ℕ} (h : Gap 8 (P*59^0) (T*60^0))
    (hP : P ≤ 59^8) : 67*P ≤ 59*T := by
  obtain ⟨hl, hg⟩ := h
  have hP' : P*59^0 ≤ 59^8 := by
    exact le_trans (Nat.mul_le_mul_right (59^0) hP) (by decide)
  have hpow : (8*(P*59^0))^8 ≤ (59*(T*60^0-P*59^0))^8 := by
    rw [mul_pow (8:ℕ), mul_pow (59:ℕ)]
    calc
      _ = (P*59^0) * (8^8 * (P*59^0)^(8-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul hP' hg
  have hle : 8*(P*59^0) ≤ 59*(T*60^0-P*59^0) := by
    by_contra! hc
    exact hpow.not_gt (Nat.pow_lt_pow_left hc (by decide))
  omega

set_option maxHeartbeats 3000000 in
private lemma eliminate2 (n x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℕ)
    (hn : n < 10^21) (hnpos : 0 < n) (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hpx0 : x0.Prime) (hlx0 : 31 ≤ x0)
    (hpx1 : x1.Prime) (hlx1 : x0+2 ≤ x1)
    (hpx2 : x2.Prime) (hlx2 : x1+2 ≤ x2)
    (hpx3 : x3.Prime) (hlx3 : x2+2 ≤ x3)
    (hpx4 : x4.Prime) (hlx4 : x3+2 ≤ x4)
    (hpx5 : x5.Prime) (hlx5 : x4+2 ≤ x5)
    (hpx6 : x6.Prime) (hlx6 : x5+2 ≤ x6)
    (hpx7 : x7.Prime) (hlx7 : x6+2 ≤ x7)
    (hpx8 : x8.Prime) (hlx8 : x7+2 ≤ x8)
    (hpx9 : x9.Prime) (hlx9 : x8+2 ≤ x9)
    (hu : x0 ≤ 55)
    (hdvd : 3^4*7^2 * x0 * x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9 ∣ n) : False := by
  have hsmall := lt_of_le_of_lt (Nat.le_of_dvd hnpos hdvd) hn
  have hdef := sig_def hnpos (show 1 < x9 from hpx9.one_lt) hdvd hd
  let P := x1*x2*x3*x4*x5*x6*x7*x8
  let T := (1+x1)*(1+x2)*(1+x3)*(1+x4)*(1+x5)*(1+x6)*(1+x7)*(1+x8)
  have hP : P ≤ 59^8 := by
    by_cases hx : x9 ≤ 59
    · dsimp only [P]
      rw [show (59:ℕ)^8 = 59*59*59*59*59*59*59*59 by decide]
      repeat' first | apply Nat.mul_le_mul | omega
    · have h := Nat.mul_le_mul_left P (show 59 ≤ x9 by omega)
      have h' := Nat.mul_le_mul_right (P*x9) hlx0
      have hh : 3969*(x0*(P*x9)) < 10^21 := by
        simpa only [P, mul_assoc, show (3969:ℕ) = 3^4*7^2 by decide] using hsmall
      omega
  have hbase : sig (3^4*7^2) = 6897 := by
    rw [sig_mul (show Nat.Coprime (3^4) (7^2) by decide)]
    unfold sig
    rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 7)]
    decide
  have hcx0 : Nat.Coprime (3^4*7^2) x0 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx0).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx0).mpr (by omega)).pow_left 2
  have hcx1 : Nat.Coprime (3^4*7^2*x0) x1 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx1).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx1).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx1).mpr (by omega)
  have hcx2 : Nat.Coprime (3^4*7^2*x0*x1) x2 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx2).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx2).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx2).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx2).mpr (by omega)
  have hcx3 : Nat.Coprime (3^4*7^2*x0*x1*x2) x3 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx3).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx3).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx3).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx3).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx3).mpr (by omega)
  have hcx4 : Nat.Coprime (3^4*7^2*x0*x1*x2*x3) x4 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx4).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx4).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx4).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx4).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx4).mpr (by omega)
    · exact (Nat.coprime_primes hpx3 hpx4).mpr (by omega)
  have hcx5 : Nat.Coprime (3^4*7^2*x0*x1*x2*x3*x4) x5 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx5).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx5).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx5).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx5).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx5).mpr (by omega)
    · exact (Nat.coprime_primes hpx3 hpx5).mpr (by omega)
    · exact (Nat.coprime_primes hpx4 hpx5).mpr (by omega)
  have hcx6 : Nat.Coprime (3^4*7^2*x0*x1*x2*x3*x4*x5) x6 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx6).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx6).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx6).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx6).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx6).mpr (by omega)
    · exact (Nat.coprime_primes hpx3 hpx6).mpr (by omega)
    · exact (Nat.coprime_primes hpx4 hpx6).mpr (by omega)
    · exact (Nat.coprime_primes hpx5 hpx6).mpr (by omega)
  have hcx7 : Nat.Coprime (3^4*7^2*x0*x1*x2*x3*x4*x5*x6) x7 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx7).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx7).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx7).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx7).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx7).mpr (by omega)
    · exact (Nat.coprime_primes hpx3 hpx7).mpr (by omega)
    · exact (Nat.coprime_primes hpx4 hpx7).mpr (by omega)
    · exact (Nat.coprime_primes hpx5 hpx7).mpr (by omega)
    · exact (Nat.coprime_primes hpx6 hpx7).mpr (by omega)
  have hcx8 : Nat.Coprime (3^4*7^2*x0*x1*x2*x3*x4*x5*x6*x7) x8 := by
    simp only [Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hpx8).mpr (by omega)).pow_left 4
    · exact ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hpx8).mpr (by omega)).pow_left 2
    · exact (Nat.coprime_primes hpx0 hpx8).mpr (by omega)
    · exact (Nat.coprime_primes hpx1 hpx8).mpr (by omega)
    · exact (Nat.coprime_primes hpx2 hpx8).mpr (by omega)
    · exact (Nat.coprime_primes hpx3 hpx8).mpr (by omega)
    · exact (Nat.coprime_primes hpx4 hpx8).mpr (by omega)
    · exact (Nat.coprime_primes hpx5 hpx8).mpr (by omega)
    · exact (Nat.coprime_primes hpx6 hpx8).mpr (by omega)
    · exact (Nat.coprime_primes hpx7 hpx8).mpr (by omega)
  rw [sig_mul hcx8, sig_mul hcx7, sig_mul hcx6, sig_mul hcx5, sig_mul hcx4, sig_mul hcx3, sig_mul hcx2, sig_mul hcx1, sig_mul hcx0, hbase,
      sig_prime hpx0, sig_prime hpx1, sig_prime hpx2, sig_prime hpx3, sig_prime hpx4, sig_prime hpx5, sig_prime hpx6, sig_prime hpx7, sig_prime hpx8] at hdef
  have hgap : Gap 8 (P*59^0) (T*60^0) := by
    have h := (merge (by decide) (merge (by decide) (merge (by decide) (single x1) (single x2)) (merge (by decide) (single x3) (single x4))) (merge (by decide) (merge (by decide) (single x5) (single x6)) (merge (by decide) (single x7) (single x8))))
    simpa only [P, T, mul_assoc, pow_zero, pow_one, mul_one, one_mul, pow_succ, show 1+(59:ℕ) = 60 by decide] using h
  have hg := bound2 hgap hP
  have hh : 6897*((1+x0)*T) < 2*3969*(x0*P) := by
    simpa only [P,T,show (3969:ℕ) = 3^4*7^2 by decide,mul_assoc] using hdef
  have hx := Nat.mul_le_mul_right T hu
  have hy := Nat.mul_le_mul_left x0 hg
  rw [add_mul, one_mul, mul_add] at hh
  rw [mul_left_comm x0, mul_left_comm x0 _ T] at hy
  omega

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro prior xs ys h hpair
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0, e0⟩, _, ⟨hp0, rfl, h0, he0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1, e1⟩, _, ⟨hp1, rfl, h1, he1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain rfl := List.forall₂_nil_left_iff.mp hs2
  obtain ⟨⟨x0, f0⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨x1, f1⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨x2, f2⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨x3, f3⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨x4, f4⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain ⟨⟨x5, f5⟩, _, rfl, hl6⟩ := List.length_eq_succ_iff.mp hl5
  obtain ⟨⟨x6, f6⟩, _, rfl, hl7⟩ := List.length_eq_succ_iff.mp hl6
  obtain ⟨⟨x7, f7⟩, _, rfl, hl8⟩ := List.length_eq_succ_iff.mp hl7
  obtain ⟨⟨x8, f8⟩, _, rfl, hl9⟩ := List.length_eq_succ_iff.mp hl8
  obtain ⟨⟨x9, f9⟩, _, rfl, hl10⟩ := List.length_eq_succ_iff.mp hl9
  obtain rfl := List.length_eq_zero_iff.mp hl10
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hx0, hgt0, hpX0, ho0, hf0, hx1, hgt1, hpX1, ho1, hf1, hx2, hgt2, hpX2, ho2, hf2, hx3, hgt3, hpX3, ho3, hf3, hx4, hgt4, hpX4, ho4, hf4, hx5, hgt5, hpX5, ho5, hf5, hx6, hgt6, hpX6, ho6, hf6, hx7, hgt7, hpX7, ho7, hf7, hx8, hgt8, hpX8, ho8, hf8, hx9, hgt9, hpX9, ho9, hf9, _⟩
  change 4 ≤ e0 at h0
  change 1 ≤ e1 at h1
  by_cases hexp : 2 ≤ e1
  · change 9 ≤ x0 at hx0
    by_cases hu : x0 ≤ 30
    · intro n hn hw hd
      refine eliminate1 n x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 hn hw.pos hd
        hpX0 hx0 hpX1 hx1 hpX2 hx2 hpX3 hx3 hpX4 hx4 hpX5 hx5 hpX6 hx6 hpX7 hx7 hpX8 hx8 hpX9 hx9 hu ?_
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 h0) ?_
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 7 hexp) ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x0 hf0.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x1 hf1.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x2 hf2.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x3 hf3.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x4 hf4.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x5 hf5.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x6 hf6.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x7 hf7.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x8 hf8.ne') ?_
      exact dvd_pow_self x9 hf9.ne'

    have hmin : 31 ≤ x0 := by omega
    by_cases hu : x0 ≤ 55
    · intro n hn hw hd
      refine eliminate2 n x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 hn hw.pos hd
        hpX0 hmin hpX1 hx1 hpX2 hx2 hpX3 hx3 hpX4 hx4 hpX5 hx5 hpX6 hx6 hpX7 hx7 hpX8 hx8 hpX9 hx9 hu ?_
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 h0) ?_
      refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 7 hexp) ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x0 hf0.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x1 hf1.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x2 hf2.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x3 hf3.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x4 hf4.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x5 hf5.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x6 hf6.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x7 hf7.ne') ?_
      refine Nat.mul_dvd_mul (dvd_pow_self x8 hf8.ne') ?_
      exact dvd_pow_self x9 hf9.ne'

    intro n hn hw hd
    have hbig : 10^21 ≤ n := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      apply le_trans (b := 3^4 * (7^2 * (56 * (56 * (56 * (56 * (56 * (56 * (56 * (56 * (56 * 56))))))))))) (by decide)
      refine Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h0) ?_
      refine Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hexp) ?_
      refine Nat.mul_le_mul (le_trans (show 56 ≤ x0 by omega) (Nat.le_self_pow hf0.ne' x0)) ?_
      refine Nat.mul_le_mul (le_trans (show 56 ≤ x1 by omega) (Nat.le_self_pow hf1.ne' x1)) ?_
      refine Nat.mul_le_mul (le_trans (show 56 ≤ x2 by omega) (Nat.le_self_pow hf2.ne' x2)) ?_
      refine Nat.mul_le_mul (le_trans (show 56 ≤ x3 by omega) (Nat.le_self_pow hf3.ne' x3)) ?_
      refine Nat.mul_le_mul (le_trans (show 56 ≤ x4 by omega) (Nat.le_self_pow hf4.ne' x4)) ?_
      refine Nat.mul_le_mul (le_trans (show 56 ≤ x5 by omega) (Nat.le_self_pow hf5.ne' x5)) ?_
      refine Nat.mul_le_mul (le_trans (show 56 ≤ x6 by omega) (Nat.le_self_pow hf6.ne' x6)) ?_
      refine Nat.mul_le_mul (le_trans (show 56 ≤ x7 by omega) (Nat.le_self_pow hf7.ne' x7)) ?_
      refine Nat.mul_le_mul (le_trans (show 56 ≤ x8 by omega) (Nat.le_self_pow hf8.ne' x8)) ?_
      exact (le_trans (show 56 ≤ x9 by omega) (Nat.le_self_pow hf9.ne' x9))
    exact hn.not_ge hbig
  by_cases hc : 15 ≤ x0
  · refine prior _ _ ?_ hpair
    exact ⟨(.cons ⟨hp0,rfl,h0,he0⟩ (.cons ⟨hp1,rfl,h1,fun _ => by dsimp; omega⟩ .nil)), ⟨hc, hgt0, hpX0, ho0, hf0, hx1, hgt1, hpX1, ho1, hf1, hx2, hgt2, hpX2, ho2, hf2, hx3, hgt3, hpX3, ho3, hf3, hx4, hgt4, hpX4, ho4, hf4, hx5, hgt5, hpX5, ho5, hf5, hx6, hgt6, hpX6, ho6, hf6, hx7, hgt7, hpX7, ho7, hf7, hx8, hgt8, hpX8, ho8, hf8, hx9, hgt9, hpX9, ho9, hf9, trivial⟩, rfl⟩
  have hu : x0 ≤ 13 := by obtain ⟨w,hw⟩ := ho0; omega
  intro n hn hw hd
  refine eliminate0 n x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 hn hw.pos hd
    hpX0 hx0 hpX1 hx1 hpX2 hx2 hpX3 hx3 hpX4 hx4 hpX5 hx5 hpX6 hx6 hpX7 hx7 hpX8 hx8 hpX9 hx9 hu ?_
  dsimp only [n]
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 h0) ?_
  refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 7 h1) ?_
  refine Nat.mul_dvd_mul (dvd_pow_self x0 hf0.ne') ?_
  refine Nat.mul_dvd_mul (dvd_pow_self x1 hf1.ne') ?_
  refine Nat.mul_dvd_mul (dvd_pow_self x2 hf2.ne') ?_
  refine Nat.mul_dvd_mul (dvd_pow_self x3 hf3.ne') ?_
  refine Nat.mul_dvd_mul (dvd_pow_self x4 hf4.ne') ?_
  refine Nat.mul_dvd_mul (dvd_pow_self x5 hf5.ne') ?_
  refine Nat.mul_dvd_mul (dvd_pow_self x6 hf6.ne') ?_
  refine Nat.mul_dvd_mul (dvd_pow_self x7 hf7.ne') ?_
  refine Nat.mul_dvd_mul (dvd_pow_self x8 hf8.ne') ?_
  exact dvd_pow_self x9 hf9.ne'
