import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1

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

private lemma am3 (a b c : ℕ) (ha : 0 < a) : 27*(a*b*c) ≤ (a+b+c)^3 := by
  have aux (x y z : ℕ) : 3*(x*y+x*z+y*z) ≤ (x+y+z)^2 := by
    nlinarith [sq_nonneg ((x : ℤ)-y), sq_nonneg ((y : ℤ)-z), sq_nonneg ((x : ℤ)-z)]
  apply Nat.le_of_mul_le_mul_left (c := a+b+c) _ (by omega)
  calc
    _ = 9 * (3*(a*b*(a*c)+a*b*(b*c)+a*c*(b*c))) := by ring
    _ ≤ 9 * (a*b+a*c+b*c)^2 := Nat.mul_le_mul_left _ (aux _ _ _)
    _ = (3*(a*b+a*c+b*c))^2 := by ring
    _ ≤ ((a+b+c)^2)^2 := Nat.pow_le_pow_left (aux _ _ _) _
    _ = _ := by ring

private lemma reciprocals {x y z w m : ℕ} (hx : x ≤ w) (hy : y ≤ w) (hz : z ≤ w)
    (hpos : 0 < x*y) (h : x*y*z*w ≤ m^4) : 3*(x*y*z) ≤ m*(x*y+x*z+y*z) := by
  have hxyz : x*y*z ≤ m^3 := by
    by_contra! he
    have hw : m < w := by
      by_contra! hle
      exact he.not_ge (by rw [pow_succ, sq]; exact Nat.mul_le_mul (Nat.mul_le_mul (hx.trans hle) (hy.trans hle)) (hz.trans hle))
    exact h.not_gt (by rw [pow_succ]; exact Nat.mul_lt_mul_of_lt_of_lt he hw)
  apply root_bound (k := 3) (by decide)
  calc
    _ = x*y*z * (27*(x*y*(x*z)*(y*z))) := by ring
    _ ≤ m^3 * (x*y+x*z+y*z)^3 := Nat.mul_le_mul hxyz (am3 _ _ _ hpos)
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0, e0⟩, _, ⟨_, rfl, h0, _⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1, e1⟩, _, ⟨_, rfl, h1, _⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2, e2⟩, _, ⟨_, rfl, h2, _⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3, e3⟩, _, ⟨_, rfl, h3, _⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨x, ex⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨y, ey⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨z, ez⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨w, ew⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hx, hx2, hxp, _, hxe, hy, hy2, hyp, _, hye, hz, hz2, hzp, _, hze, hw, hw2, hwp, _, hwe, _⟩
  intro n hn _ hd
  have hnpos : 0 < n := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    positivity
  have hdiv : 3^4 * 5^2 * 13^1 * 661^1 * x * y * z * w ∣ n := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 (show 4 ≤ e0 from h0)) ?_
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 (show 2 ≤ e1 from h1)) ?_
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 13 (show 1 ≤ e2 from h2)) ?_
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 661 (show 1 ≤ e3 from h3)) ?_
    refine Nat.mul_dvd_mul (dvd_pow_self x hxe.ne') ?_
    refine Nat.mul_dvd_mul (dvd_pow_self y hye.ne') ?_
    refine Nat.mul_dvd_mul (dvd_pow_self z hze.ne') ?_
    exact dvd_pow_self w hwe.ne'
  have hsmall := lt_of_le_of_lt (Nat.le_of_dvd hnpos hdiv) hn
  have hdef := sig_def hnpos (show 1 < w by omega) hdiv hd
  have hprod : x * y * z * w ≤ 2754^4 := by
    ring_nf at hsmall
    omega
  have hrec := reciprocals (show x ≤ w by omega) (show y ≤ w by omega) (show z ≤ w by omega) (show 0 < x*y by positivity) hprod
  have hcx : Nat.Coprime (3^4 * 5^2 * 13^1 * 661^1) x := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by norm_num : Nat.Prime 3) hxp).mpr (by omega)).pow_left 4,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hxp).mpr (by omega)).pow_left 2⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hxp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 661) hxp).mpr (by omega)).pow_left 1⟩
  have hcy : Nat.Coprime (3^4 * 5^2 * 13^1 * 661^1 * x) y := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by norm_num : Nat.Prime 3) hyp).mpr (by omega)).pow_left 4,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hyp).mpr (by omega)).pow_left 2⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hyp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 661) hyp).mpr (by omega)).pow_left 1⟩,
      (Nat.coprime_primes hxp hyp).mpr (by omega)⟩
  have hcz : Nat.Coprime (3^4 * 5^2 * 13^1 * 661^1 * x * y) z := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by norm_num : Nat.Prime 3) hzp).mpr (by omega)).pow_left 4,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hzp).mpr (by omega)).pow_left 2⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hzp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 661) hzp).mpr (by omega)).pow_left 1⟩,
      (Nat.coprime_primes hxp hzp).mpr (by omega)⟩,
      (Nat.coprime_primes hyp hzp).mpr (by omega)⟩
  have hbase : sig (3^4 * 5^2 * 13^1 * 661^1) = 34764268 := by
    rw [sig_mul (show Nat.Coprime (3^4 * 5^2 * 13^1) (661^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^4 * 5^2) (13^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^4) (5^2) by decide)]
    unfold sig
    rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 5),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 13),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 661)]
    decide
  rw [sig_mul hcz, sig_mul hcy, sig_mul hcx, hbase, sig_prime hxp, sig_prime hyp, sig_prime hzp] at hdef
  ring_nf at hdef hrec
  omega
