import OMAStatements.S_arxiv_2505_00241

-- Problem: Enumeration Algorithm for Genus-4 Superspecial Hyperelliptic Curves with Automorphism Group $Q_8$
-- Upstream: formal-conjectures statements/arxiv-2505.00241.lean:0 (declaration OMA.S_arxiv_2505_00241.main)
-- Credit: @aliuyar1234
-- Attribution: Quadratic descent for superspecial Rosenhain hyperelliptic curves was established
-- in Ryo Ohashi, arXiv:2606.10414v1 (Theorem 1.3, June 2026). This file provides a self-contained,
-- purely algebraic block-determinant proof directly from the 16 Cartier-Manin coefficient conditions,
-- formalized and kernel-verified in Lean 4.33.1.

namespace Arxiv250500241

open Polynomial Finset Matrix OMA.S_arxiv_2505_00241

private theorem seven_impossible {K : Type*} [Field K] (a : K)
    (hz : HasZeroCartierManin 7 a) : False := by
  have h := hz 0 3
  change ((CurvePolynomial a) ^ 3).coeff 3 = 0 at h
  have hf : CurvePolynomial a = X * ((X ^ 4 - 1) * (X ^ 4 + C a * X ^ 2 + 1)) := by
    rw [CurvePolynomial, mul_assoc]
  rw [hf, mul_pow, show 3 = 0 + 3 by decide, coeff_X_pow_mul] at h
  rw [coeff_zero_eq_eval_zero] at h
  simp at h

private theorem quartic_root_descent {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {a s : K} (h : s ^ 4 + a * s ^ 2 + 1 = 0)
    (hs : s ^ (p ^ 2) = s) : a ^ (p ^ 2) = a := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at h
  have hs' : iterateFrobenius K p 2 s = s := hs
  have h' := congrArg (iterateFrobenius K p 2) h
  simp only [map_add, map_mul, map_one, map_zero, map_pow, hs'] at h'
  change s ^ 4 + a ^ (p ^ 2) * s ^ 2 + 1 = 0 at h'
  exact (mul_left_inj' (pow_ne_zero 2 hs0)).mp (by linear_combination h' - h)

private theorem exists_moving_root {K : Type*} [Field K] [IsAlgClosed K] (a : K) :
    ∃ s : K, s ^ 4 + a * s ^ 2 + 1 = 0 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (X ^ 4 + C a * X ^ 2 + 1)
    (by have hd : (X ^ 4 + C a * X ^ 2 + 1).degree = 4 := by compute_degree!
        rw [hd]; decide)
  exact ⟨s, by simpa [IsRoot] using hs⟩


-- Lucas’s congruence makes a Hasse derivative vanish when its last base-p digit lies
-- in the missing range. Evaluating that derivative gives the translated coefficient.
private theorem taylor_gap {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {f : K[X]} {c : ℕ} (h : ∀ n, c ≤ n % p → f.coeff n = 0)
    (s : K) (n : ℕ) (hn : c ≤ n % p) : (taylor s f).coeff n = 0 := by
  rw [taylor_coeff]
  suffices hasseDeriv n f = 0 by simp [this]
  ext i
  rw [hasseDeriv_coeff, coeff_zero]
  by_cases hi : c ≤ (i + n) % p
  · rw [h _ hi, mul_zero]
  · have hb : (i + n) % p < n % p := by omega
    have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := i+n) (k := n)
    rw [Nat.choose_eq_zero_of_lt hb, zero_mul] at hc
    rw [(CharP.cast_eq_zero_iff K p _).mpr (Nat.modEq_zero_iff_dvd.mp hc), zero_mul]

private theorem curve_gaps {K : Type*} [Field K] {p : ℕ} (hp : 7 ≤ p)
    {a : K} (hz : HasZeroCartierManin p a) (n : ℕ) (hn : p - 4 ≤ n % p) :
    ((CurvePolynomial a)^((p-1)/2)).coeff n = 0 := by
  have hp0 : 0 < p := by omega
  have hr := Nat.mod_lt n hp0
  have hd := Nat.mod_add_div n p
  by_cases hb : n / p < 4
  · let i : Fin 4 := ⟨n / p, hb⟩
    let j : Fin 4 := ⟨p - n % p - 1, by omega⟩
    have hij := hz i j
    have he : p * (i.val + 1) - (j.val + 1) = n := by
      dsimp [i,j]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    simpa only [he] using hij
  · apply coeff_eq_zero_of_natDegree_lt
    have hf : (CurvePolynomial a).natDegree ≤ 9 := by unfold CurvePolynomial; compute_degree!
    have hdeg := natDegree_pow_le (p := CurvePolynomial a) (n := (p-1)/2)
    have hbound := Nat.mul_le_mul_left ((p-1)/2) hf
    have ht := Nat.mul_le_mul_left p (show 4 ≤ n / p by omega)
    omega

private theorem quotient_gaps {K : Type*} [Field K] {p e : ℕ} [Fact p.Prime] [CharP K p]
    (hp : p = 2*e+1) (he : 3 ≤ e) {f J : K[X]} (s : K)
    (hj : taylor s f = X * J)
    (hg : ∀ n, p-4 ≤ n%p → (f^e).coeff n = 0)
    (n : ℕ) (hn : e-3 ≤ n%p) (hn' : n%p ≤ e) : (J^e).coeff n = 0 := by
  have ht := taylor_gap p hg s (n+e)
  rw [taylor_pow, hj, mul_pow, coeff_X_pow_mul] at ht
  apply ht
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show e < p by omega),
    Nat.mod_eq_of_lt (show n%p+e < p by omega)]
  omega

private theorem series_pow_gap {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (B : PowerSeries K) {n : ℕ} (h : ¬ p ∣ n) : (B^p).coeff n = 0 := by
  have hp := (Fact.out : p.Prime).ne_zero
  have hf : PowerSeries.map (frobenius K p) (PowerSeries.expand p hp B) = B^p :=
    MvPowerSeries.map_frobenius_expand p hp
  rw [← hf, PowerSeries.coeff_map, PowerSeries.coeff_expand_of_not_dvd p hp B h, map_zero]

private theorem series_mul_pow_gap {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {A : PowerSeries K} (B : PowerSeries K) (G : ℕ → Prop)
    (hg : ∀ n, G (n%p) → A.coeff n = 0) {n : ℕ} (hn : G (n%p)) :
    (A*B^p).coeff n = 0 := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ hij
  have he : i+j=n := by simpa using hij
  by_cases hd : p ∣ j
  · have hm : n%p = i%p := by
      obtain ⟨k,rfl⟩ := hd
      simp [← he]
    rw [hg i (hm ▸ hn), zero_mul]
  · rw [series_pow_gap p B hd, mul_zero]

private theorem trunc_inverse {K : Type*} [Field K] {J : K[X]} (G : PowerSeries K) (m : ℕ)
    (hg : (J : PowerSeries K) * G = 1) : X^m ∣ J * G.trunc m - 1 := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_sub, sub_eq_zero]
  have h := congrArg (PowerSeries.coeff i) hg
  rw [PowerSeries.coeff_mul] at h
  rw [coeff_mul]
  convert h using 1
  · apply Finset.sum_congr rfl
    rintro ⟨j,k⟩ hjk
    have : j+k=i := by simpa using hjk
    simp [PowerSeries.coeff_trunc, show k < m by omega]
  · simp [PowerSeries.coeff_one, coeff_one]

private theorem even_approx {K : Type*} [Field K] {J : K[X]} (hJ : J.coeff 0 ≠ 0)
    (m : ℕ) : ∃ A : K[X], A.natDegree ≤ m ∧ X^m ∣ J^m * A - 1 := by
  let G := ((J : PowerSeries K)⁻¹)^m
  have hj : (J : PowerSeries K).constantCoeff ≠ 0 := by simpa using hJ
  have hg : ((J^m : K[X]) : PowerSeries K) * G = 1 := by
    simp only [G, Polynomial.coe_pow, ← mul_pow, PowerSeries.mul_inv_cancel _ hj, one_pow]
  exact ⟨G.trunc m, natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by simp [PowerSeries.coeff_trunc, show ¬ i < m by omega]), trunc_inverse G m hg⟩

private theorem odd_approx {K : Type*} [Field K] {p e : ℕ} [Fact p.Prime] [CharP K p]
    (hp : p = 2*e+1) (he : 4 ≤ e) {J : K[X]} (hJ : J.coeff 0 ≠ 0)
    (hgap : ∀ n, e-3 ≤ n%p → n%p ≤ e → (J^e).coeff n = 0)
    (l : ℕ) : let m := p*l + e+1
              ∃ A : K[X], A.natDegree ≤ m-5 ∧ X^m ∣ J^m * A - 1 := by
  let m := p*l+e+1
  let U : PowerSeries K := J
  let B := U⁻¹^(l+1)
  let G := U^e * B^p
  have hj : U.constantCoeff ≠ 0 := by simpa [U] using hJ
  have hx : m+e = (l+1)*p := by dsimp [m]; rw [add_mul, one_mul, mul_comm l]; omega
  have hg : ((J^m : K[X]) : PowerSeries K) * G = 1 := by
    change ((J^m : K[X]) : PowerSeries K) * (U^e * (U⁻¹^(l+1))^p) = 1
    rw [Polynomial.coe_pow]
    change U^m * (U^e * (U⁻¹^(l+1))^p) = 1
    rw [← mul_assoc, ← pow_add, hx, ← pow_mul, ← mul_pow, PowerSeries.mul_inv_cancel _ hj, one_pow]
  refine ⟨G.trunc m, natDegree_le_iff_coeff_eq_zero.mpr ?_, trunc_inverse G m hg⟩
  intro i hi
  rw [PowerSeries.coeff_trunc]
  split_ifs with him
  · have hm : p*l ≤ i := by omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
    have hd : e-3 ≤ d ∧ d ≤ e := by dsimp [m] at him; omega
    have hd' : d < p := by omega
    apply series_mul_pow_gap p B (fun r => e-3 ≤ r ∧ r ≤ e)
    · intro n ⟨ha,hb⟩
      simpa only [U, ← Polynomial.coe_pow, Polynomial.coeff_coe] using hgap n ha hb
    · simpa [Nat.add_mod, Nat.mod_eq_of_lt hd'] using hd
  · rfl

-- Write m = ⌈pk/2⌉. We need B divisible by J^m, congruent to 1 modulo X^m,
-- and of degree at most ⌊9pk/2⌋. For odd k the four missing coefficients
-- lower the degree of the truncated inverse just enough.
private theorem approximation_data {K : Type*} [Field K] {p e : ℕ} [Fact p.Prime] [CharP K p]
    (hp : p = 2*e+1) (he : 4 ≤ e) {J : K[X]} (hJ : J.coeff 0 ≠ 0)
    (hd : J.natDegree ≤ 8) (hgap : ∀ n, e-3 ≤ n%p → n%p ≤ e → (J^e).coeff n = 0)
    (k : ℕ) : ∃ B : K[X], J^((p*k+1)/2) ∣ B ∧ X^((p*k+1)/2) ∣ B-1 ∧
        2*B.natDegree ≤ 9*p*k := by
  rcases Nat.even_or_odd' k with ⟨l,rfl | rfl⟩
  · have hm : (p*(2*l)+1)/2 = p*l := by rw [show p*(2*l) = 2*(p*l) by ring]; omega
    obtain ⟨A,hA,hX⟩ := even_approx hJ (p*l)
    rw [hm]
    refine ⟨_, dvd_mul_right _ A, hX, ?_⟩
    have hh := natDegree_mul_le (p := J^(p*l)) (q := A)
    rw [natDegree_pow] at hh
    have := Nat.mul_le_mul_left (p*l) hd
    rw [show 9*p*(2*l) = 18*(p*l) by ring]
    omega
  · let m := p*l + e+1
    have hpk : p*(2*l+1) = 2*(p*l)+p := by ring
    have hm : (p*(2*l+1)+1)/2 = m := by rw [hpk]; dsimp [m]; omega
    obtain ⟨A,hA,hX⟩ := odd_approx hp he hJ hgap l
    rw [hm]
    refine ⟨J^m*A, dvd_mul_right _ _, hX, ?_⟩
    have hh := natDegree_mul_le (p := J^m) (q := A)
    rw [natDegree_pow] at hh
    have ht := Nat.mul_le_mul_left m hd
    rw [Nat.mul_assoc 9, hpk]
    dsimp [m] at *
    omega

-- Newton’s recurrence encodes the coefficients of the truncated exponential.
-- Only indices strictly below p will need an invertible denominator.
private noncomputable def newton {K : Type*} [Field K] (b : ℕ → K[X]) : ℕ → K[X]
  | 0 => 1
  | n+1 => -C ((n+1 : ℕ) : K)⁻¹ *
    ∑ i : Fin (n+1), b (n+1-i.val) * newton b i.val
termination_by n => n

private def convAt {R : Type*} [Ring R] (b V : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ range n, b (n-i)*V i

private theorem newton_eq {K : Type*} [Field K] (b : ℕ → K[X]) (n : ℕ)
    (hn : (n : K) ≠ 0) : (n : K[X]) * newton b n = -convAt b (newton b) n := by
  cases n with
  | zero => simp at hn
  | succ n =>
    rw [newton, convAt, ← Fin.sum_univ_eq_sum_range]
    have hcinv : ((n+1 : ℕ) : K[X]) * C (((n+1 : ℕ) : K)⁻¹) = 1 := by
      rw [← C_eq_natCast, ← C_mul, mul_inv_cancel₀ hn, C_1]
    rw [← mul_assoc, mul_neg, hcinv, neg_mul, one_mul]

private def diffSeq {R : Type*} [Ring R] (V : ℕ → R) : ℕ → R
  | 0 => V 0
  | n+1 => V (n+1) - V n

private theorem convAt_diff {R : Type*} [Ring R] (b V : ℕ → R) (n : ℕ) :
    convAt b (diffSeq V) (n+1) = convAt b V (n+1) - convAt b V n := by
  simp only [convAt]
  rw [sum_range_succ', sum_range_succ' (f := fun i => b (n+1-i)*V i)]
  simp only [diffSeq, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, mul_sub, sum_sub_distrib]
  abel

private theorem convAt_sub_one {R : Type*} [Ring R] (b V : ℕ → R) (n : ℕ) :
    convAt (fun k => b k - 1) V n = convAt b V n - ∑ i ∈ range n, V i := by
  simp [convAt, sub_mul, sum_sub_distrib]

-- Subtracting consecutive coefficients multiplies a generating polynomial by 1−T.
-- This changes the input of Newton’s recurrence from b−1 to b.
private theorem diff_newton_eq {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (b : ℕ → K[X]) (n : ℕ) (hn : n < p) :
    let V := newton (fun k => b k - 1)
    (n : K[X]) * diffSeq V n = -convAt b (diffSeq V) n := by
  let V := newton (fun k => b k - 1)
  have he (k : ℕ) (hk : k < p) : convAt b V k = ∑ i ∈ range k, V i - k * V k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simp [convAt]
    have hn0 : (k : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      exact Nat.not_dvd_of_pos_of_lt hk' hk
    have H := newton_eq (fun k => b k - 1) k hn0
    change (k : K[X]) * V k = -convAt (fun k => b k - 1) V k at H
    rw [convAt_sub_one] at H
    linear_combination H
  change (n : K[X]) * diffSeq V n = -convAt b (diffSeq V) n
  cases n with
  | zero => simp [convAt]
  | succ n =>
    rw [convAt_diff, he _ hn, he _ (by omega), sum_range_succ]
    simp only [diffSeq, Nat.cast_succ]
    ring

private theorem newton_bounds {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (b V : ℕ → K[X]) (D : K[X]) (hv : V 0 = 1)
    (he : ∀ n < p, (n : K[X])*V n = -convAt b V n)
    (hb : ∀ k, 0 < k → k < p →
      D^((p*k+1)/2) ∣ b k ∧ 2*(b k).natDegree ≤ 9*p*k)
    {n : ℕ} (hn : n < p) :
    D^((p*n+1)/2) ∣ V n ∧ 2*(V n).natDegree ≤ 9*p*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp [hv]
    have hn0 : (n : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      exact Nat.not_dvd_of_pos_of_lt hn' hn
    have hu : IsUnit (n : K[X]) := by
      rw [← C_eq_natCast]
      exact (isUnit_iff_ne_zero.mpr hn0).map C
    have hvn := he n hn
    have ht (i : ℕ) (hi : i < n) :
        D^((p*n+1)/2) ∣ b (n-i)*V i ∧ 2*(b (n-i)*V i).natDegree ≤ 9*p*n := by
      obtain ⟨hb1, hb2⟩ := hb (n-i) (by omega) (by omega)
      obtain ⟨hv1, hv2⟩ := ih i hi (by omega)
      have hh := Nat.mul_add p (n-i) i
      have hh' := Nat.mul_add (9*p) (n-i) i
      rw [Nat.sub_add_cancel hi.le] at hh hh'
      constructor
      · apply dvd_trans _ (mul_dvd_mul hb1 hv1)
        rw [← pow_add]
        apply pow_dvd_pow
        omega
      · have := natDegree_mul_le (p := b (n-i)) (q := V i)
        omega
    constructor
    · apply (hu.dvd_mul_left).mp
      rw [hvn, dvd_neg, convAt]
      exact Finset.dvd_sum fun i hi => (ht _ (mem_range.mp hi)).1
    · have hdeg : (convAt b V n).natDegree ≤ 9*p*n/2 :=
        natDegree_sum_le_of_forall_le _ _ fun i hi => by
          have := (ht i (mem_range.mp hi)).2
          omega
      have hd := congrArg natDegree hvn
      rw [← C_eq_natCast, natDegree_C_mul hn0, natDegree_neg] at hd
      omega

private theorem sum_diff {R : Type*} [Ring R] (V : ℕ → R) (n : ℕ) :
    ∑ i ∈ range (n+1), diffSeq V i = V n := by
  induction n with
  | zero => simp [diffSeq]
  | succ n ih => rw [sum_range_succ, ih, diffSeq]; abel

-- The sequence V for b−1 gains powers of X. Its successive differences S satisfy
-- the recurrence for b and gain powers of J. Their sum telescopes back to V.
private theorem newton_package {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (J : K[X]) (b : ℕ → K[X])
    (hb : ∀ k, 0 < k → k < p →
      J^((p*k+1)/2) ∣ b k ∧ X^((p*k+1)/2) ∣ b k - 1 ∧ 2*(b k).natDegree ≤ 9*p*k) :
    ∃ S : ℕ → K[X], S 0 = 1 ∧ (1 < p → S 1 = -b 1) ∧
      (∀ n < p, J^((p*n+1)/2) ∣ S n ∧ 2*(S n).natDegree ≤ 9*p*n) ∧
      (∀ n, n+1 < p → X^((p*n+1)/2) ∣ S (n+1)) ∧
      X^((p*(p-1)+1)/2) ∣ ∑ i ∈ range p, S i := by
  let V := newton (fun k => b k - 1)
  have hv : V 0 = 1 := by unfold V; rw [newton]
  have hev (n : ℕ) (h : n < p) : (n : K[X])*V n = -convAt (fun k => b k - 1) V n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [convAt]
    apply newton_eq
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt hn h
  have hx {n : ℕ} (hn : n < p) : X^((p*n+1)/2) ∣ V n := by
    refine (newton_bounds p _ _ X hv hev ?_ hn).1
    intro k hk hk'
    obtain ⟨_,h₁,h₂⟩ := hb k hk hk'
    exact ⟨h₁, by have := natDegree_sub_le (b k) 1; simp only [natDegree_one] at this; omega⟩
  have hfirst (hn : 1 < p) : diffSeq V 1 = -b 1 := by
    have H := diff_newton_eq p b 1 hn
    change (1 : ℕ) * diffSeq V 1 = -convAt b (diffSeq V) 1 at H
    simpa [convAt, diffSeq, hv] using H
  refine ⟨diffSeq V, hv, hfirst, fun n hn => newton_bounds p b (diffSeq V) J hv (diff_newton_eq p b)
    (fun k hk hk' => ⟨(hb k hk hk').1, (hb k hk hk').2.2⟩) hn, ?_, ?_⟩
  · intro n hn
    apply dvd_sub _ (hx (by omega))
    exact dvd_trans (pow_dvd_pow X (by rw [Nat.mul_succ]; omega)) (hx hn)
  · have hp := (Fact.out : p.Prime).pos
    rw [show range p = range ((p-1)+1) by congr 1; omega, sum_diff]
    exact hx (by omega)

private theorem coprime_X_of_coeff {K : Type*} [Field K] {J : K[X]} (h : J.coeff 0 ≠ 0) :
    IsCoprime X J := by
  apply irreducible_X.coprime_iff_not_dvd.mpr
  simpa [X_dvd_iff] using h

-- In the translated coordinate, f = XJ and J = TL, with XT the factor
-- corresponding to the chosen four roots. Coprimality separates X from J.
private theorem even_coords {K : Type*} [Field K] {p e l : ℕ}
    (hp : p = 2*e+1) {J S : K[X]} (hj : J.coeff 0 ≠ 0) (hd : J.natDegree = 8)
    (hx : X^((p*(2*l-1)+1)/2) ∣ S) (hJ : J^((p*(2*l)+1)/2) ∣ S)
    (hs : 2*S.natDegree ≤ 9*p*(2*l)) :
    ∃ P : K[X], P.natDegree ≤ e ∧ X^e*S = (X*J)^(p*l)*P := by
  have hm : (p*(2*l)+1)/2 = p*l := by rw [show p*(2*l) = 2*(p*l) by ring]; omega
  rw [hm] at hJ
  have hv : X^(p*l) ∣ X^e*S := by
    obtain ⟨k, hk⟩ := hx
    rw [hk, ← mul_assoc, ← pow_add]
    apply dvd_mul_of_dvd_left
    apply pow_dvd_pow
    cases l with
    | zero => simp
    | succ l =>
      rw [show 2*(l+1)-1 = 2*l+1 by omega, Nat.mul_add, Nat.mul_one,
        Nat.mul_succ, show p*(2*l) = 2*(p*l) by ring]
      omega
  have H := ((coprime_X_of_coeff hj).pow).mul_dvd hv (dvd_mul_of_dvd_right hJ _)
  rw [← mul_pow] at H
  obtain ⟨P,hP⟩ := H
  refine ⟨P, ?_, hP⟩
  by_cases h0 : P = 0
  · simp [h0]
  have hJ0 : J ≠ 0 := by rintro rfl; simp at hj
  have hbase : (X:K[X])*J ≠ 0 := mul_ne_zero X_ne_zero hJ0
  have H := congrArg natDegree hP
  rw [natDegree_mul (pow_ne_zero _ hbase) h0, natDegree_pow, natDegree_mul X_ne_zero hJ0,
    natDegree_X, hd] at H
  have H' := natDegree_mul_le (p := (X:K[X])^e) (q := S)
  rw [natDegree_X_pow] at H'
  rw [show 9*p*(2*l)=18*(p*l) by ring] at hs
  omega

private theorem odd_coords {K : Type*} [Field K] {p e l : ℕ}
    (hp : p = 2*e+1) (he : 4 ≤ e) {J S T L : K[X]}
    (hj : J.coeff 0 ≠ 0) (hd : J.natDegree = 8) (hT : T.natDegree ≤ 3) (hTL : J = T*L)
    (hx : X^((p*(2*l)+1)/2) ∣ S) (hJ : J^((p*(2*l+1)+1)/2) ∣ S)
    (hs : 2*S.natDegree ≤ 9*p*(2*l+1)) :
    ∃ Q : K[X], Q.natDegree < e ∧ X^e*S = (X*J)^(p*l)*(X^e*J^e*L)*Q ∧
      (S.coeff 0 ≠ 0 → Q.coeff 0 ≠ 0) := by
  let m := p*l + (e+1)
  have heven : p*(2*l) = 2*(p*l) := by ring
  have hodd : p*(2*l+1) = 2*(p*l)+p := by ring
  rw [hodd, show (2*(p*l)+p+1)/2=m by dsimp [m]; omega] at hJ
  rw [heven, show (2*(p*l)+1)/2=p*l by omega] at hx
  obtain ⟨W,hW⟩ := ((coprime_X_of_coeff hj).pow).mul_dvd hx hJ
  refine ⟨T*W, ?_, ?_, ?_⟩
  · by_cases hw : W=0
    · simp [hw]; omega
    have hJ0 : J ≠ 0 := by rintro rfl; simp at hj
    have h := congrArg natDegree hW
    rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hJ0)) hw,
      natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hJ0), natDegree_X_pow,
      natDegree_pow, hd] at h
    rw [Nat.mul_assoc 9, hodd] at hs
    have := natDegree_mul_le (p := T) (q := W)
    dsimp [m] at h
    omega
  · rw [hW, mul_pow, show J^m = J^(p*l) * (J^e*J) by
           rw [← pow_succ, ← pow_add]]
    conv_lhs => enter [2, 1, 2, 2, 2]; rw [hTL]
    ring
  · intro hn hq
    apply hn
    simp only [mul_coeff_zero] at hq
    have hT0 : T.coeff 0 ≠ 0 := by
      intro hh
      simp [hTL, mul_coeff_zero, hh] at hj
    rw [hW, mul_coeff_zero, (mul_eq_zero.mp hq).resolve_left hT0, mul_zero]

-- The even and odd terms give the two groups of columns. Multiplying the
-- telescoping sum by X^e gives the required relation modulo X^(pe).
private theorem local_relation {K : Type*} [Field K] {p e : ℕ} [Fact p.Prime] [CharP K p]
    (hp : p = 2*e+1) (he : 4 ≤ e) {J T L : K[X]}
    (hj : J.coeff 0 ≠ 0) (hd : J.natDegree = 8) (hT : T.natDegree ≤ 3) (hTL : J = T*L)
    (hgap : ∀ n, e-3 ≤ n%p → n%p ≤ e → (J^e).coeff n = 0) :
    ∃ P Q : Fin p → K[X],
      (∀ n, (P n).natDegree ≤ e ∧ (Q n).natDegree < e) ∧
      (∀ n, n.val = 0 → Q n = 0) ∧ (∀ n, n.val = 1 → (Q n).coeff 0 ≠ 0) ∧
      X^(p*e) ∣ ∑ n, ((X*J)^(n.val/2))^p*(P n + (X^e*J^e*L)*Q n) := by
  classical
  choose b hb using approximation_data hp he hj hd.le hgap
  obtain ⟨S,_,hfirst,hs,hx,hSum⟩ := newton_package p J b (fun k _ _ => hb k)
  have hu : (S 1).coeff 0 ≠ 0 := by
    have hh := (hb 1).2.1
    have hX : (X:K[X]) ∣ b 1 - 1 := (dvd_pow_self _ (by simp; omega)).trans hh
    have := X_dvd_iff.mp hX
    rw [coeff_sub, coeff_one_zero, sub_eq_zero] at this
    simp [hfirst (by omega), this]
  have hrepr (n : Fin p) : ∃ P Q : K[X],
      (P.natDegree ≤ e ∧ Q.natDegree < e) ∧ (n.val=0 → Q=0) ∧
      (n.val=1 → Q.coeff 0 ≠ 0) ∧
      X^e*S n.val = ((X*J)^(n.val/2))^p*(P+(X^e*J^e*L)*Q) := by
    obtain ⟨j,hj'⟩ := Nat.even_or_odd' n.val
    obtain ⟨h₁,h₂⟩ := hs n.val n.isLt
    have hv (k : ℕ) (hk : k+1=n.val) := hx k (hk ▸ n.isLt)
    rcases hj' with h | h
    · have h₃ : X^((p*(2*j-1)+1)/2) ∣ S (2*j) := by
        cases j with
        | zero => simp
        | succ j =>
          have hh : 2*(j+1)-1+1=n.val := by omega
          simpa only [h, show 2*(j+1)-1+1=2*(j+1) by omega] using hv _ hh
      rw [h] at h₁ h₂
      obtain ⟨P,hP,hE⟩ := even_coords hp hj hd h₃ h₁ h₂
      exact ⟨P,0,⟨hP,by simpa using (show 0<e by omega)⟩,fun _ => rfl,
        fun hh => by omega, by simpa [h, ← pow_mul, Nat.mul_comm j p] using hE⟩
    · have h₃ := hv (2*j) h.symm
      rw [h] at h₁ h₂
      obtain ⟨Q,hQ,hE,hQ₀⟩ := odd_coords hp he hj hd hT hTL h₃ h₁ h₂
      refine ⟨0,Q, ⟨by simp,hQ⟩, (by omega), ?_, ?_⟩
      · intro hh
        apply hQ₀
        simpa [show j=0 by omega] using hu
      · simpa [h, show (2*j+1)/2=j by omega, ← pow_mul, Nat.mul_comm j p, mul_assoc] using hE
  choose P Q hdQ hzero hone hformula using hrepr
  refine ⟨P,Q,hdQ,hzero,hone,?_⟩
  simp_rw [← hformula, ← mul_sum, Fin.sum_univ_eq_sum_range S]
  have hh : (p*(p-1)+1)/2 = p*e := by
    rw [show p-1=2*e by omega, show p*(2*e)=2*(p*e) by ring]; omega
  rw [hh] at hSum
  exact dvd_mul_of_dvd_right hSum _

-- After centering both groups of columns, the first e+1 columns form an identity
-- block. The remaining entry in row i and column j is the indicated Hasse derivative.
private noncomputable def block {K : Type*} [Field K] (e : ℕ) (B : K[X]) :
    Matrix (Fin e) (Fin e) K[X] := fun i j => hasseDeriv (e+1+i.val-j.val) B

private theorem weighted_prod {K ι : Type*} [Field K] [DecidableEq ι] (s : Finset ι)
    (F : ι → K[X]) (d : ι → ℕ) (h : ∀ i ∈ s, (F i).natDegree ≤ d i) :
    (∏ i ∈ s, F i).natDegree ≤ ∑ i ∈ s, d i ∧
    (∏ i ∈ s, F i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (F i).coeff (d i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hd,hc⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    have ht := h a (mem_insert_self ..)
    simp only [prod_insert ha, sum_insert ha]
    exact ⟨natDegree_mul_le_of_le ht hd, by rw [coeff_mul_add_eq_of_natDegree_le ht hd, hc]⟩

private theorem weighted_det {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K[X]) (d : ι → ι → ℕ) (N : ℕ) (h : ∀ i j, (M i j).natDegree ≤ d i j)
    (ht : ∀ σ : Equiv.Perm ι, ∑ i, d (σ i) i = N) :
    M.det.natDegree ≤ N ∧ M.det.coeff N = (of (fun i j => (M i j).coeff (d i j))).det := by
  have H (σ : Equiv.Perm ι) := weighted_prod univ (fun i => M (σ i) i)
      (fun i => d (σ i) i) (fun i _ => h _ _)
  simp_rw [ht] at H
  rw [det_apply, det_apply, finsetSum_coeff]
  refine ⟨natDegree_sum_le_of_forall_le _ _ (fun σ _ => (natDegree_smul_le _ _).trans (H σ).1), ?_⟩
  apply sum_congr rfl
  intro σ _
  rw [coeff_smul, (H σ).2]
  rfl

private theorem block_top {K : Type*} [Field K] {p e : ℕ} [Fact p.Prime] [CharP K p]
    (hp : p = 2*e+1) (he : 0 < e) {B : K[X]}
    (hB : B.Monic) (hd : B.natDegree = 4*p+e+1) :
    (block e B).det.natDegree = 4*p*e ∧ (block e B).det.Monic := by
  let d (i j : Fin e) := 4*p+j.val-i.val
  have H (i j : Fin e) : d i j + (e+1+i.val-j.val) = 4*p+e+1 := by
    dsimp [d]; have := i.isLt; have := j.isLt; omega
  have Hsum (σ : Equiv.Perm (Fin e)) : ∑ i, d (σ i) i = 4*p*e := by
    have hh (i : Fin e) : d (σ i) i + (σ i).val = 4*p+i.val := by
      dsimp [d]; have := (σ i).isLt; omega
    have h := Finset.sum_congr (s₁ := univ) rfl (fun i _ => hh i)
    simp only [sum_add_distrib, Equiv.sum_comp, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul] at h
    rw [Nat.mul_comm e] at h
    omega
  have ⟨hdeg,hcoeff⟩ := weighted_det (block e B) d (4*p*e)
    (fun i j => (natDegree_hasseDeriv_le _ _).trans (by rw [hd]; have := H i j; omega)) Hsum
  let T := Matrix.of (fun i j : Fin e => ((block e B) i j).coeff (d i j))
  have hc (i j : Fin e) : T i j = ((e+1).choose (e+1+i.val-j.val) : K) := by
    change (hasseDeriv _ B).coeff _ = _
    rw [hasseDeriv_coeff, H, ← hd, coeff_natDegree, hB.leadingCoeff, mul_one, hd]
    have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := p) (n := 4*p+e+1) (k := e+1+i.val-j.val)
    have hr : e+1+i.val-j.val < p := by have := i.isLt; omega
    have hmod : (4*p+e+1)%p = e+1 := by
      rw [Nat.add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    apply CharP.natCast_eq_natCast' K p
    simpa [hmod, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr] using hl
  have ht : T.IsUpperTriangular := by
    intro i j hij
    rw [hc, Nat.choose_eq_zero_of_lt, Nat.cast_zero]
    change j.val < i.val at hij
    omega
  have hdiag : ∀ i, T i i = 1 := fun i => by rw [hc]; simp
  have hone : (block e B).det.coeff (4*p*e) = 1 :=
    hcoeff.trans ((det_of_isUpperTriangular ht).trans (by simp [hdiag]))
  have hdeg' := natDegree_eq_of_le_of_coeff_ne_zero hdeg (hone ▸ one_ne_zero)
  exact ⟨hdeg', by simpa [Monic, leadingCoeff, hdeg'] using hone⟩

private theorem block_eval {K : Type*} [Field K] (e : ℕ) {B P : K[X]} (b : K)
    (h : taylor b B = X^(e+1)*P) :
    (block e B).det.eval b = (P.coeff 0)^e := by
  let M := (block e B).map (evalRingHom b)
  change evalRingHom b _ = _
  rw [RingHom.map_det]
  have hm (i j : Fin e) : M i j = (X^(e+1)*P).coeff (e+1+i.val-j.val) := by
    change (hasseDeriv _ B).eval b = _
    rw [← taylor_coeff, h]
  have ht : M.IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    rw [hm, coeff_X_pow_mul', if_neg (by omega)]
  change M.det = _
  rw [det_of_isLowerTriangular _ ht]
  simp [hm, coeff_X_pow_mul']

private theorem hasse_translate {K : Type*} [Field K] (k : ℕ) (s : K) (P : K[X]) :
    taylor s (hasseDeriv k P) = hasseDeriv k (taylor s P) := by
  ext i
  rw [taylor_coeff, hasseDeriv_coeff, taylor_coeff]
  have h := DFunLike.congr_fun (hasseDeriv_comp (R := K) i k) P
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [h]
  simp [nsmul_eq_mul, Nat.choose_symm_add]

private theorem block_translate {K : Type*} [Field K] (e : ℕ) (s : K) (B : K[X]) :
    taylor s (block e B).det = (block e (taylor s B)).det := by
  change taylorAlgHom s _ = _
  rw [AlgHom.map_det]
  congr 1
  apply Matrix.ext; intro i j
  exact hasse_translate (e+1+i.val-j.val) s B

private theorem hasse_frob {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (F : K[X]) {r : ℕ} (h0 : 0 < r) (hr : r < p) : hasseDeriv r (F^p) = 0 := by
  ext i
  rw [hasseDeriv_coeff, coeff_zero, ← map_frobenius_expand p, coeff_map, coeff_expand
    (Fact.out : p.Prime).pos]
  split_ifs with h
  · have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := i+r) (k := r)
    rw [Nat.mod_eq_zero_of_dvd h, Nat.mod_eq_of_lt hr, Nat.choose_eq_zero_of_lt h0,
      zero_mul] at hc
    rw [(CharP.cast_eq_zero_iff K p _).mpr (Nat.modEq_zero_iff_dvd.mp hc), zero_mul]
  · simp

private theorem hasse_pull {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (F G : K[X]) {r : ℕ} (hr : r < p) : hasseDeriv r (F^p * G) = F^p * hasseDeriv r G := by
  rw [hasseDeriv_mul, Finset.sum_eq_single (0,r)]
  · simp
  · rintro ⟨i,j⟩ hij hn
    have hh : i+j=r := by simpa using hij
    have hi : 0 < i := by
      by_contra! hi
      exact hn (Prod.ext (by omega) (by omega))
    rw [hasse_frob p F hi (by omega), zero_mul]
  · simp

private theorem hasse_band {K : Type*} [Field K] {e r : ℕ} (he : e ≤ r)
    (B Q : K[X]) (hQ : Q.natDegree < e) :
    hasseDeriv r (B*Q) = ∑ j : Fin e, hasseDeriv (r-j.val) B * hasseDeriv j.val Q := by
  rw [mul_comm B, hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => hasseDeriv i Q * hasseDeriv j B)]
  rw [Fin.sum_univ_eq_sum_range (fun j => hasseDeriv (r-j) B * hasseDeriv j Q)]
  simp_rw [mul_comm (hasseDeriv _ Q)]
  symm
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  rw [hasseDeriv_eq_zero_of_lt_natDegree Q j (by simp only [mem_range] at hj; omega), mul_zero]

private theorem det_dvd_from_kernel {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K[X]) (v : ι → K[X]) (t : ι) (n : ℕ)
    (h : ∀ i, X^n ∣ (M *ᵥ v) i) (ht : (v t).coeff 0 ≠ 0) : X^n ∣ M.det := by
  have hh : X^n ∣ (M.adjugate *ᵥ (M *ᵥ v)) t := by
    exact dvd_sum (fun j _ => dvd_mul_of_dvd_right (h j) _)
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul] at hh
  have hc : IsCoprime X (v t) := irreducible_X.coprime_iff_not_dvd.mpr (by simpa [X_dvd_iff])
  exact hc.pow_left.dvd_of_dvd_mul_right hh

-- Taking jets of order below p treats every p-th power as a scalar. The relation
-- then yields a kernel vector modulo X^(pe) with a coordinate nonzero at X = 0.
private theorem local_det_dvd {K : Type*} [Field K] {p e : ℕ} [Fact p.Prime] [CharP K p]
    (hp : p = 2*e+1) (he : 4 ≤ e) {B F : K[X]} (hF : F.coeff 0 = 0)
    (P Q : Fin p → K[X]) (hd : ∀ n, (P n).natDegree ≤ e ∧ (Q n).natDegree < e)
    (hzero : ∀ n, n.val=0 → Q n = 0) (hone : ∀ n, n.val=1 → (Q n).coeff 0 ≠ 0)
    (hdiv : X^(p*e) ∣ ∑ n, (F^(n.val/2))^p*(P n + B*Q n)) :
    X^(p*e) ∣ (block e B).det := by
  classical
  let A (n : Fin p) := F^(n.val/2)
  let v (j : Fin e) := ∑ n : Fin p, (A n)^p * hasseDeriv j.val (Q n)
  let t : Fin e := ⟨0, by omega⟩
  apply det_dvd_from_kernel _ v t
  · intro i
    let r := e+1+i.val
    have hr : r < p := by dsimp [r]; have := i.isLt; omega
    obtain ⟨W,hW⟩ := hdiv
    have H := congrArg (hasseDeriv (R := K) r) hW
    simp only [map_sum, show X^(p*e) = ((X:K[X])^e)^p by rw [←pow_mul, Nat.mul_comm e p],
      hasse_pull p _ _ hr, map_add] at H
    have hd' (n : Fin p) : hasseDeriv r (P n) = 0 :=
      hasseDeriv_eq_zero_of_lt_natDegree _ _ (by have := (hd n).1; dsimp [r]; omega)
    simp_rw [hd', zero_add, hasse_band (show e ≤ r by dsimp [r]; omega) B _ (hd _).2,
      Finset.mul_sum] at H
    rw [sum_comm] at H
    use hasseDeriv r W
    rw [← Nat.mul_comm e p, pow_mul]
    convert H using 1
    change ∑ j : Fin e, (block e B) i j * (∑ n : Fin p, _ ) = _
    simp only [Finset.mul_sum, A, block, r]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro n _
    ring
  · let t₁ : Fin p := ⟨1,by omega⟩
    have hunit := hone t₁ rfl
    change (∑ n : Fin p, (A n)^p * hasseDeriv 0 (Q n)).coeff 0 ≠ 0
    rw [finsetSum_coeff, sum_eq_single t₁]
    · simpa [t₁, A] using hunit
    · intro n _ hn
      rcases Nat.eq_zero_or_pos n.val with h | h
      · simp [hzero n h]
      · have hh : n.val ≠ 1 := fun hh => hn (Fin.ext hh)
        have hdiv : n.val / 2 ≠ 0 := by omega
        simp [A, coeff_zero_eq_eval_zero,
          ← coeff_zero_eq_eval_zero F, hF, hdiv, show p ≠ 0 by omega]
    · simp

private noncomputable def rootPoly {K : Type*} [Field K] (S : Finset K) : K[X] :=
  ∏ s ∈ S, (X-C s)

private theorem rootDegree {K : Type*} [Field K] (S : Finset K) :
    (rootPoly S).natDegree = S.card := natDegree_finsetProd_X_sub_C_eq_card S id

private theorem rootMonic {K : Type*} [Field K] (S : Finset K) :
    (rootPoly S).Monic := monic_prod_of_monic _ _ fun k _ => monic_X_sub_C k

private theorem rootEval {K : Type*} [Field K] {S : Finset K} {b : K} (hb : b ∉ S) :
    (rootPoly S).eval b ≠ 0 := by
  classical
  simpa [rootPoly, eval_prod] using
    Finset.prod_ne_zero_iff.mpr (fun k (hk : k ∈ S) => sub_ne_zero.mpr (show b ≠ k by
      intro hh; exact hb (hh ▸ hk)))

private theorem rootErase {K : Type*} [Field K] [DecidableEq K] {S : Finset K} {s : K}
    (hs : s ∈ S) : rootPoly S = (X-C s)*rootPoly (S.erase s) :=
  (mul_prod_erase _ _ hs).symm

private theorem translated_factor {K : Type*} [Field K] (s : K) (P : K[X]) :
    taylor s ((X-C s)*P) = X*taylor s P := by simp

-- Each chosen root contributes multiplicity pe to the determinant in the x variable.
-- The four factors exhaust its degree and the leading coefficient is one.
private theorem global_block {K : Type*} [Field K] [DecidableEq K] {p e : ℕ}
    [Fact p.Prime] [CharP K p] (hp : p=2*e+1) (he : 4 ≤ e) {U S : Finset K}
    (hu : U.card = 9) (hs : S.card=4) (hsub : S ⊆ U)
    (hg : ∀ n, p-4 ≤ n%p → ((rootPoly U)^e).coeff n=0) :
    (block e ((rootPoly U)^e*rootPoly (U\S))).det = (rootPoly S)^(p*e) := by
  let f := rootPoly U
  let L := rootPoly (U\S)
  let B := f^e*L
  have hc : (U\S).card = 5 := by rw [card_sdiff_of_subset hsub, hu, hs]
  have hfac : f = rootPoly S * L := by
    rw [mul_comm]; exact (prod_sdiff hsub).symm
  have hdeg : B.natDegree = 4*p+e+1 := by
    dsimp [B]
    rw [natDegree_mul ((rootMonic U).pow e).ne_zero (rootMonic _).ne_zero, natDegree_pow,
      rootDegree, rootDegree, hu, hc]
    omega
  have hB := block_top hp (by omega : 0<e) (((rootMonic U).pow e).mul (rootMonic (U\S))) hdeg
  change (block e B).det = _
  apply eq_of_monic_of_dvd_of_natDegree_le ((rootMonic S).pow _) hB.2
  · rw [rootPoly, ← prod_pow]
    apply Finset.prod_dvd_of_coprime
    · intro s _ t _ hst
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hst).isUnit).pow
    · intro s hmem
      let T := taylor s (rootPoly (S.erase s))
      let L' := taylor s L
      let J := T*L'
      have hT : T.natDegree = 3 := by
        dsimp [T]; rw [natDegree_taylor, rootDegree, card_erase_of_mem hmem, hs]
      have hL : L'.natDegree = 5 := by simpa [L', L, rootDegree] using hc
      have hT0 : T.coeff 0 ≠ 0 := by simpa [T] using rootEval (b := s) (S := S.erase s) (by simp)
      have hL0 : L'.coeff 0 ≠ 0 := by
        simpa [L',L] using rootEval (b := s) (S := U\S) (by simp [hmem])
      have hJ0 : J.coeff 0 ≠ 0 := by simpa [J,mul_coeff_zero] using mul_ne_zero hT0 hL0
      have hJd : J.natDegree = 8 := by
        rw [show J = T*L' from rfl, natDegree_mul (by intro h; simp [h] at hT0)
          (by intro h; simp [h] at hL0), hT, hL]
      have hf : taylor s f = X*J := by
        rw [hfac, taylor_mul, rootErase hmem, translated_factor, mul_assoc]
      have hg' := quotient_gaps hp (by omega : 3≤e) s hf hg
      obtain ⟨P,Q,hdQ,h₀,h₁,hdiv⟩ := local_relation hp he hJ0 hJd hT.le (show J=T*L' by rfl) hg'
      have hl := local_det_dvd hp he (show ((X:K[X])*J).coeff 0=0 by simp [mul_coeff_zero])
        P Q hdQ h₀ h₁ hdiv
      have hhB : taylor s B = X^e*J^e*L' := by simp [B, hf, mul_pow, L']
      rw [← hhB, ← block_translate] at hl
      apply (map_dvd_iff (taylorEquiv s)).mp
      change taylor s ((X-C s)^(p*e)) ∣ taylor s (block e B).det
      rw [taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right]
      exact hl
  · rw [hB.1, natDegree_pow, rootDegree, hs]
    exact le_of_eq (by ring)

-- At an outside root the same matrix is triangular. Its diagonal gives a value
-- depending on the derivative of the full polynomial and the chosen root product.
private theorem fixed_product {K : Type*} [Field K] [DecidableEq K] {p e : ℕ}
    [Fact p.Prime] [CharP K p] (hp : p=2*e+1) (he : 4 ≤ e) {U S : Finset K}
    (hu : U.card = 9) (hs : S.card=4) (hsub : S ⊆ U)
    (hg : ∀ n, p-4 ≤ n%p → ((rootPoly U)^e).coeff n=0) {b : K} (hb : b ∈ U) (hb' : b ∉ S) :
    ((rootPoly S).eval b)^(e*(p+1)) = ((rootPoly U).derivative.eval b)^((e+1)*e) := by
  let h := rootPoly S
  let A := rootPoly ((U\S).erase b)
  have hL : rootPoly (U\S) = (X-C b)*A := rootErase (mem_sdiff.mpr ⟨hb,hb'⟩)
  have hf : rootPoly U = (X-C b)*(h*A) := by
    have H : rootPoly U = rootPoly (U\S)*h := (prod_sdiff hsub).symm
    rw [H, hL]; ring
  have hd : (rootPoly U).derivative.eval b = h.eval b*A.eval b := by
    simp [hf, derivative_mul]
  let P := taylor b ((h*A)^e*A)
  have hB : taylor b ((rootPoly U)^e*rootPoly (U\S)) = X^(e+1)*P := by
    rw [hf, hL, mul_pow]
    have H : (X-C b)^e*(h*A)^e*((X-C b)*A) = (X-C b)^(e+1)*((h*A)^e*A) := by ring
    rw [H, taylor_mul, taylor_pow]
    simp [P]
  have H := block_eval e b hB
  rw [global_block hp he hu hs hsub hg, eval_pow] at H
  have H' : (h.eval b)^(p*e) = ((h.eval b * A.eval b)^e * A.eval b)^e := by
    change (h.eval b)^(p*e) = P.coeff 0 ^ e at H
    simpa only [P, taylor_coeff_zero, eval_mul, eval_pow] using H
  change (h.eval b)^(e*(p+1)) = _
  rw [show e*(p+1)=p*e+e by ring, pow_add, H', ← mul_pow, hd, pow_mul]
  congr 1
  rw [pow_succ]
  ring

-- Compare two sets of four roots with three roots in common, evaluated at zero.
-- Replacing 1 by s shows s^(e(p+1)) = 1, which implies quadratic descent.
private theorem root_fixed {K : Type*} [Field K] [DecidableEq K] {p e : ℕ}
    [Fact p.Prime] [CharP K p] (hp : p=2*e+1) (he : 4 ≤ e) {U : Finset K}
    (hu : U.card = 9) (hg : ∀ n, p-4 ≤ n%p → ((rootPoly U)^e).coeff n=0)
    (h0 : (0:K) ∈ U) (h1 : (1:K) ∈ U) {s : K} (hs : s ∈ U)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) : s^(p^2) = s := by
  let V := ((U.erase 0).erase 1).erase s
  have hv : V.card = 6 := by
    dsimp [V]
    rw [card_erase_of_mem (by simp [hs,hs0,hs1]), card_erase_of_mem (by simp [h1]),
      card_erase_of_mem h0, hu]
  obtain ⟨T,ht,hcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ V.card by omega)
  have H (x) (hx : x ∈ T) : x ≠ s ∧ x ≠ 1 ∧ x ≠ 0 ∧ x ∈ U := by
    simpa [V, and_assoc] using ht hx
  have ht0 : (0:K) ∉ T := fun h => (H _ h).2.2.1 rfl
  have ht1 : (1:K) ∉ T := fun h => (H _ h).2.1 rfl
  have hts : s ∉ T := fun h => (H _ h).1 rfl
  have hT : T ⊆ U := fun _ h => (H _ h).2.2.2
  have H' (x : K) (hx : x ∈ U) (hx0 : x ≠ 0) (hxT : x ∉ T) :
      ((-x)*(rootPoly T).eval 0)^(e*(p+1)) = ((rootPoly U).derivative.eval 0)^((e+1)*e) := by
    have h := fixed_product hp he hu (S := insert x T) (by simp [hxT,hcard])
      (insert_subset hx hT) hg h0 (by simp [Ne.symm hx0, ht0])
    simpa [rootPoly, prod_insert hxT] using h
  have hh := (H' s hs hs0 hts).trans (H' 1 h1 one_ne_zero ht1).symm
  rw [mul_pow, mul_pow] at hh
  have htne := pow_ne_zero (e*(p+1)) (rootEval ht0)
  have hr := mul_right_cancel₀ htne hh
  rw [show -s = (-1)*s by ring, mul_pow] at hr
  have hu' : s^(e*(p+1)) = 1 := (mul_eq_left₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))).mp hr
  rw [show p^2=e*(p+1)*2+1 by rw [hp]; ring, pow_succ, pow_mul, hu', one_pow, one_mul]

private theorem disjoint_quartics {K : Type*} [Field K] {a s : K} (ha : a^2 ≠ 4)
    (hs : s^4 = 1) (hq : s^4 + a*s^2 + 1 = 0) : False := by
  have H : a*s^2 = -2 := by linear_combination hq - (hs)
  have H' := congrArg (fun x : K => x^2) H
  change (a*s^2)^2 = (-2)^2 at H'
  rw [mul_pow, ← pow_mul, show 2*2=4 by decide, hs, mul_one] at H'
  apply ha
  linear_combination H'

private theorem curve_roots_simple {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ}
    [CharP K p] (hp : 7 ≤ p) {a : K} (ha : a^2 ≠ 4) : (CurvePolynomial a).Separable := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr
  intro s
  rw [aeval_def, aeval_def]
  simp only [Algebra.algebraMap_self, eval₂_id, CurvePolynomial, derivative_mul, derivative_X,
    derivative_sub, derivative_pow, derivative_one, derivative_add, derivative_C, eval_add,
    eval_mul, eval_pow, eval_X, eval_C, eval_sub, eval_one,
    Nat.reduceSub, zero_mul, add_zero, zero_add, sub_zero, one_mul, pow_one]
  by_cases hs : s=0
  · subst s; simp
  have h2 : (2 : K) ≠ 0 := by
    change ((2:ℕ) : K) ≠ 0
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h4 : (4 : K) ≠ 0 := by
    convert mul_ne_zero h2 h2 using 1; norm_num
  by_cases h : s^4-1 = 0
  · right
    have hu : s^4=1 := sub_eq_zero.mp h
    have hq : s^4+a*s^2+1 ≠ 0 := fun hq => disjoint_quartics ha hu hq
    simp [h, hs, hq, h4]
  by_cases hq : s^4+a*s^2+1=0
  · right
    have hlin : 4*s^3+a*(2*s) ≠ 0 := by
      intro hh
      have hh' : (2*s)*(2*s^2+a)=0 := by linear_combination hh
      have hh'' := (mul_eq_zero.mp hh').resolve_left (mul_ne_zero h2 hs)
      have hu : s^4=1 := by linear_combination s^2*hh'' - hq
      exact h (sub_eq_zero.mpr hu)
    simp [hq, hs, h, hlin]
  · left; exact mul_ne_zero (mul_ne_zero hs h) hq

private theorem curve_split {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ}
    [CharP K p] (hp : 7 ≤ p) {a : K} (ha : a^2 ≠ 4) :
    ∃ U : Finset K, U.card = 9 ∧ CurvePolynomial a = ∏ s ∈ U, (X-C s) := by
  classical
  let f := CurvePolynomial a
  have hm : f.Monic := by unfold f CurvePolynomial; monicity!
  have hd : f.natDegree = 9 := by unfold f CurvePolynomial; compute_degree!
  have hs := IsAlgClosed.splits f
  have hn := nodup_roots (curve_roots_simple hp ha)
  refine ⟨f.roots.toFinset, ?_, ?_⟩
  · rw [Multiset.toFinset_card_of_nodup hn, ← hs.natDegree_eq_card_roots, hd]
  · change f = (f.roots.toFinset.val.map _).prod
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]
    exact hs.eq_prod_roots_of_monic hm

end Arxiv250500241

open Arxiv250500241 Polynomial OMA.S_arxiv_2505_00241 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_00241.main := by
  classical
  intro p hprime hp a ha hz
  by_cases h7 : p=7
  · subst p
    exact (seven_impossible a hz).elim
  let e := (p-1)/2
  obtain ⟨k,hk⟩ := hprime.out.odd_of_ne_two (by omega)
  have heq : p = 2*e+1 := by dsimp [e]; omega
  have he : 4 ≤ e := by omega
  obtain ⟨U,hu,hf⟩ := curve_split hp ha
  change CurvePolynomial a = rootPoly U at hf
  have hg (n : ℕ) (hn : p-4 ≤ n%p) : ((rootPoly U)^e).coeff n=0 := by
    exact hf ▸ curve_gaps hp hz n hn
  have hm (x) (hx : (CurvePolynomial a).eval x = 0) : x ∈ U := by
    by_contra hn
    exact rootEval hn (hf ▸ hx)
  obtain ⟨s,hs⟩ := exists_moving_root a
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s ≠ 1 := by rintro rfl; exact disjoint_quartics ha (by simp) hs
  apply quartic_root_descent p hs
  exact root_fixed heq he hu hg (hm 0 (by simp [CurvePolynomial])) (hm 1 (by simp [CurvePolynomial]))
    (hm s (by simp [CurvePolynomial,hs])) hs0 hs1
