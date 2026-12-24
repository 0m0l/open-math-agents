import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H3_R1

/-!
Formal verification by Astra 6.3 Medium. The parent bound on odd weird
numbers is known (Fang, arXiv:2207.12906). Here we close one prime pattern.
Discard the largest free prime and all extra exponents. The resulting proper
divisor cannot be deficient: the size bound caps the geometric mean of its
free primes, so AM–GM bounds the sum of their reciprocals from below.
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

private lemma root_bound {a b k : ℕ} (hk : 0 < k) (h : a^k ≤ b^k) : a ≤ b := by
  by_contra! hab
  exact (not_lt_of_ge h) (Nat.pow_lt_pow_left hab hk.ne')

private lemma reciprocals {x y z m : ℕ} (hx : x ≤ z) (hy : y ≤ z)
    (h : x*y*z ≤ m^3) : 2*(x*y) ≤ m*(x+y) := by
  have hxy : x*y ≤ m^2 := by
    by_contra! he
    have hz : m < z := by
      by_contra! hle
      exact he.not_ge (by rw [sq]; exact Nat.mul_le_mul (hx.trans hle) (hy.trans hle))
    exact h.not_gt (by rw [pow_succ]; exact Nat.mul_lt_mul_of_lt_of_lt he hz)
  apply root_bound (k := 2) (by decide)
  calc
    _ = x*y * (4*(x*y)) := by ring
    _ ≤ m^2 * (x+y)^2 := by
      apply Nat.mul_le_mul hxy
      nlinarith [sq_nonneg ((x : ℤ) - y)]
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H3_R1.H1 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0, e0⟩, _, ⟨_, rfl, h0, _⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1, e1⟩, _, ⟨_, rfl, h1, _⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2, e2⟩, _, ⟨_, rfl, h2, _⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3, e3⟩, _, ⟨_, rfl, h3, _⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4, e4⟩, _, ⟨_, rfl, h4, _⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨x, ex⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨y, ey⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨z, ez⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain rfl := List.length_eq_zero_iff.mp hl3
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hx, hx2, hxp, _, hxe, hy, hy2, hyp, _, hye, hz, hz2, hzp, _, hze, _⟩
  intro n hn _ hd
  have hnpos : 0 < n := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    positivity
  have hdiv : 3^2 * 5^2 * 11^2 * 67^1 * 1303^1 * x * y * z ∣ n := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 (show 2 ≤ e0 from h0)) ?_
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 (show 2 ≤ e1 from h1)) ?_
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 11 (show 2 ≤ e2 from h2)) ?_
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 67 (show 1 ≤ e3 from h3)) ?_
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 1303 (show 1 ≤ e4 from h4)) ?_
    refine Nat.mul_dvd_mul (dvd_pow_self x hxe.ne') ?_
    refine Nat.mul_dvd_mul (dvd_pow_self y hye.ne') ?_
    exact dvd_pow_self z hze.ne'
  have hsmall := lt_of_le_of_lt (Nat.le_of_dvd hnpos hdiv) hn
  have hdef := sig_def hnpos (show 1 < z by omega) hdiv hd
  have hprod : x * y * z ≤ 7494^3 := by
    ring_nf at hsmall
    omega
  have hrec := reciprocals (show x ≤ z by omega) (show y ≤ z by omega) hprod
  have hcx : Nat.Coprime (3^2 * 5^2 * 11^2 * 67^1 * 1303^1) x := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by norm_num : Nat.Prime 3) hxp).mpr (by omega)).pow_left 2,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hxp).mpr (by omega)).pow_left 2⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 11) hxp).mpr (by omega)).pow_left 2⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 67) hxp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 1303) hxp).mpr (by omega)).pow_left 1⟩
  have hcy : Nat.Coprime (3^2 * 5^2 * 11^2 * 67^1 * 1303^1 * x) y := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by norm_num : Nat.Prime 3) hyp).mpr (by omega)).pow_left 2,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hyp).mpr (by omega)).pow_left 2⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 11) hyp).mpr (by omega)).pow_left 2⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 67) hyp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 1303) hyp).mpr (by omega)).pow_left 1⟩,
      (Nat.coprime_primes hxp hyp).mpr (by omega)⟩
  have hbase : sig (3^2 * 5^2 * 11^2 * 67^1 * 1303^1) = 4752730528 := by
    rw [sig_mul (show Nat.Coprime (3^2 * 5^2 * 11^2 * 67^1) (1303^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^2 * 5^2 * 11^2) (67^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^2 * 5^2) (11^2) by decide)]
    rw [sig_mul (show Nat.Coprime (3^2) (5^2) by decide)]
    unfold sig
    rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 5),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 11),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 67),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 1303)]
    decide
  rw [sig_mul hcy, sig_mul hcx, hbase, sig_prime hxp, sig_prime hyp] at hdef
  ring_nf at hdef hrec
  omega
