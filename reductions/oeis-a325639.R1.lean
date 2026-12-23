import OMAStatements.S_oeis_a325639

/-!
For an odd sequence term n, remove the power of two from its divisor sum. The
binary polynomial of n divides that of the remaining odd part t. Comparing
quotient degrees forces t = n, t = n XOR (2n), or a lower bound excluding
all odd deficient nonsquares. The square branch also gives a modular
obstruction for prime powers, including every odd prime square.
-/
namespace OMA.R_oeis_a325639_R1

open Polynomial OMA.S_oeis_a325639

private theorem bit_coeff (n i : ℕ) :
    (toPoly n).coeff i = if n.testBit i then 1 else 0 := by
  classical
  by_cases hi : i < n.size
  · rw [toPoly, finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · split <;> simp_all [coeff_X_pow]
    · intro j hj hji
      split <;> simp_all [coeff_X_pow, Ne.symm]
    · simp [hi]
  · have hbit := Nat.testBit_lt_two_pow (i := i) (Nat.size_le.mp (by omega : n.size ≤ i))
    rw [toPoly, finsetSum_coeff, if_neg (by simp [hbit])]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := by simp only [Finset.mem_range] at hj; omega
    split <;> simp_all [coeff_X_pow, Ne.symm]

private theorem poly_inj : Function.Injective toPoly := by
  intro n m h
  apply Nat.eq_of_testBit_eq
  intro i
  have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff i) h
  rw [bit_coeff, bit_coeff] at hc
  cases hn : n.testBit i <;> cases hm : m.testBit i <;> simp_all

private theorem one_of_ne_zero : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide

private theorem poly_ofPoly (p : (ZMod 2)[X]) : toPoly (ofPoly p) = p := by
  classical
  have he : (ofPoly p).bitIndices = p.support.sort (· ≤ ·) := by
    rw [ofPoly, ← Finset.sort_toFinset (s := p.support) (r := (· ≤ ·))]
    rw [List.sum_toFinset _ (p.support.sort_nodup _), Nat.bitIndices_sum_map_two_pow (p.support.sortedLT_sort)]
    simp
  ext i
  rw [bit_coeff]
  by_cases hi : i ∈ p.support
  · have hb : (ofPoly p).testBit i = true := Nat.mem_bitIndices.mp (by simpa [he] using hi)
    simp [hb]
    have hn := mem_support_iff.mp hi
    exact (one_of_ne_zero _ hn).symm
  · have hb : (ofPoly p).testBit i = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      have := Nat.mem_bitIndices.mpr ht
      exact hi (by simpa [he] using this)
    simp [hb,notMem_support_iff.mp hi]

private theorem poly_shift (k n : ℕ) : toPoly (2^k * n) = X^k * toPoly n := by
  ext i
  rw [bit_coeff, Nat.testBit_two_pow_mul]
  by_cases hi : k ≤ i
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm k j, coeff_X_pow_mul, bit_coeff]
    simp
  · have h : (X^k * toPoly n).coeff i = 0 := by
      rw [mul_comm, coeff_mul_X_pow', if_neg (by omega)]
    simp [hi,h]

private theorem poly_xor (n m : ℕ) : toPoly (n ^^^ m) = toPoly n + toPoly m := by
  ext i
  rw [coeff_add,bit_coeff,bit_coeff,bit_coeff,Nat.testBit_xor]
  cases n.testBit i <;> cases m.testBit i <;> decide

private theorem poly_deg {n : ℕ} (hn : n ≠ 0) : (toPoly n).natDegree = n.log2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [bit_coeff, Nat.testBit_lt_two_pow ((Nat.log2_lt hn).mp hi)]
    simp
  · simp [bit_coeff,Nat.testBit_log2 hn]

private theorem poly_ne {n : ℕ} (hn : n ≠ 0) : toPoly n ≠ 0 := by
  intro h
  have e := congrArg (fun p : (ZMod 2)[X] => p.coeff n.log2) h
  simp [bit_coeff,Nat.testBit_log2 hn] at e

private theorem odd_poly_zero {n : ℕ} (hn : Odd n) : (toPoly n).coeff 0 = 1 := by
  rw [bit_coeff, if_pos]
  apply Nat.mod_two_eq_one_iff_testBit_zero.mp
  exact Nat.odd_iff.mp hn

private theorem odd_dvd {n t k : ℕ} (hn : Odd n) (hm : InSeq n)
    (hs : ArithmeticFunction.sigma 1 n = 2^k * t) : toPoly n ∣ toPoly t := by
  have he := congrArg toPoly hm.2
  change toPoly (ofPoly (EuclideanDomain.gcd (toPoly n) (toPoly (ArithmeticFunction.sigma 1 n)))) = _ at he
  rw [poly_ofPoly] at he
  have hd := EuclideanDomain.gcd_dvd_right (toPoly n) (toPoly (ArithmeticFunction.sigma 1 n))
  rw [he,hs,poly_shift] at hd
  rcases (irreducible_X (R := ZMod 2)).isCoprime_or_dvd (toPoly n) with h | h
  · exact h.symm.pow_right.dvd_of_dvd_mul_left hd
  · have := X_dvd_iff.mp h
    rw [odd_poly_zero hn] at this
    exact False.elim (one_ne_zero this)

theorem quotient_cases {n t k : ℕ} (hn : Odd n) (ht : Odd t)
    (hs : ArithmeticFunction.sigma 1 n = 2^k * t) (hm : InSeq n) :
    t = n ∨ t = n ^^^ (2*n) ∨ 2^(n.log2+2) ≤ t ∧ toPoly n ∣ toPoly t := by
  have hdn := poly_ne (by have := hm.1; omega : n ≠ 0)
  have ht0 : t ≠ 0 := by have := Nat.odd_iff.mp ht; omega
  have hdt := poly_ne ht0
  have hd := odd_dvd hn hm hs
  obtain ⟨q,hq⟩ := hd
  have hq0 : q ≠ 0 := by intro h; simp_all
  have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) hq
  rw [mul_coeff_zero, odd_poly_zero hn, odd_poly_zero ht, one_mul] at hc
  have hdegree : t.log2 = n.log2 + q.natDegree := by
    rw [← poly_deg ht0, hq, natDegree_mul hdn hq0, poly_deg (by have := hm.1; omega)]
  rcases Nat.lt_trichotomy q.natDegree 1 with hz | ho | hl
  · left
    have h := eq_C_of_natDegree_eq_zero (by omega : q.natDegree = 0)
    rw [←hc, C_1] at h
    apply poly_inj
    simpa [h] using hq
  · right; left
    have h := eq_X_add_C_of_degree_eq_one (by rw [degree_eq_natDegree hq0,ho]; rfl)
    rw [one_of_ne_zero _ (leadingCoeff_ne_zero.mpr hq0), ←hc, C_1, one_mul] at h
    apply poly_inj
    rw [hq,h,poly_xor,show 2*n=2^1*n by simp,poly_shift,pow_one]
    ring
  · right; right
    exact ⟨(Nat.le_log2 ht0).mp (by omega), ⟨q,hq⟩⟩

private theorem square_of_odd_sigma {n : ℕ} (hn : Odd n) (hs : Odd (ArithmeticFunction.sigma 1 n)) :
    IsSquare n := by
  classical
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp hn; omega
  rw [ArithmeticFunction.sigma_one_apply] at hs
  have hc := (Finset.odd_sum_iff_odd_card_odd (s := n.divisors) id).mp hs
  simp only [id_eq] at hc
  rw [Finset.filter_true_of_mem (fun d hd => hn.of_dvd_nat (Nat.dvd_of_mem_divisors hd)),
    Nat.card_divisors hn0] at hc
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn0
    _ = _ := by
      rw [←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have ho := Nat.odd_iff.mp (hc.of_dvd_nat (Finset.dvd_prod_of_mem (fun p => n.factorization p + 1) hp))
      rw [←pow_add]
      congr 1
      omega

private theorem odd_sigma_of_square {n : ℕ} (hn : Odd n) (hsq : IsSquare n) :
    Odd (ArithmeticFunction.sigma 1 n) := by
  classical
  obtain ⟨r,rfl⟩ := hsq
  have hr : r ≠ 0 := by intro h; simp [h] at hn
  rw [ArithmeticFunction.sigma_one_apply]
  apply (Finset.odd_sum_iff_odd_card_odd (s := (r*r).divisors) id).mpr
  simp only [id_eq]
  rw [Finset.filter_true_of_mem (fun d hd => hn.of_dvd_nat (Nat.dvd_of_mem_divisors hd)),
    Nat.card_divisors (mul_ne_zero hr hr)]
  apply Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) (by decide)
  intro p _
  rw [Nat.factorization_mul hr hr,Finsupp.add_apply]
  exact ⟨r.factorization p, by omega⟩

private theorem xor_gt {n : ℕ} (hn : n ≠ 0) : n < n ^^^ (2*n) := by
  have hlt := (Nat.log2_lt hn).mp (by omega : n.log2 < n.log2+1)
  have hb : (n ^^^ (2*n)).testBit (n.log2+1) = true := by
    rw [Nat.testBit_xor, Nat.testBit_lt_two_pow hlt, show 2*n=2^1*n by simp,Nat.testBit_two_pow_mul]
    simp [Nat.testBit_log2 hn]
  exact hlt.trans_le (Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr hb))

theorem le_odd_part {n t k : ℕ} (hn : Odd n) (ht : Odd t)
    (hs : ArithmeticFunction.sigma 1 n = 2^k * t) (hm : InSeq n) : n ≤ t := by
  have hn0 : n ≠ 0 := hm.1.ne'
  have ht0 : t ≠ 0 := by have := Nat.odd_iff.mp ht; omega
  obtain ⟨q,hq⟩ := odd_dvd hn hm hs
  have hq0 : q ≠ 0 := by
    intro h
    rw [h,mul_zero] at hq
    exact poly_ne ht0 hq
  by_cases hz : q.natDegree = 0
  · have hh := eq_C_of_natDegree_eq_zero hz
    have hqc : q.coeff 0 ≠ 0 := by intro h; rw [h,C_0] at hh; exact hq0 hh
    rw [one_of_ne_zero _ hqc,C_1] at hh
    have := poly_inj (show toPoly t = toPoly n by simpa [hh] using hq)
    omega
  · have hg : t.log2 = n.log2 + q.natDegree := by
      rw [← poly_deg ht0, hq, natDegree_mul (poly_ne hn0) hq0,poly_deg hn0]
    have h1 := (Nat.le_log2 ht0).mp (by omega : n.log2+1 ≤ t.log2)
    have h2 := (Nat.log2_lt hn0).mp (by omega : n.log2 < n.log2+1)
    omega

theorem deficient_exclusion {n : ℕ} (hn : Odd n) (hdef : ArithmeticFunction.sigma 1 n < 2*n)
    (hm : InSeq n) : IsSquare n := by
  by_contra hsq
  obtain ⟨k,t,ht,hs⟩ := Nat.exists_eq_two_pow_mul_odd (ArithmeticFunction.sigma_pos 1 n hm.1.ne').ne'
  have hb := le_odd_part hn ht hs hm
  cases k with
  | zero =>
    have : Odd (ArithmeticFunction.sigma 1 n) := by simpa [hs] using ht
    exact hsq (square_of_odd_sigma hn this)
  | succ k =>
    have h2 : 2 ≤ 2^(k+1) := calc
      2 = 2^1 := by decide
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith

private theorem sigma_gt {n : ℕ} (hn : 1 < n) : n < ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply]
  have hsub : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact Nat.one_mem_divisors.mpr (by omega)
    · obtain rfl := Finset.mem_singleton.mp h
      exact Nat.mem_divisors_self _ (by omega)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := id) hsub (fun i _ _ => Nat.zero_le _)
  have hne : 1 ≠ n := by omega
  simp [hne] at hsum
  omega

end OMA.R_oeis_a325639_R1

open ArithmeticFunction Finset

namespace OMA.PrimePowerObstruction

lemma sigma_even_exponent_mod {p m t : ℕ} (hp : p.Prime)
    (hsq : p ^ 2 ≡ 1 [MOD m]) :
    sigma 1 (p ^ (2 * t)) ≡ 1 + t * (p + 1) [MOD m] := by
  rw [sigma_one_apply_prime_pow hp]
  induction t with
  | zero =>
    simp
    rfl
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by omega,
      sum_range_succ, sum_range_succ]
    have hpow : p ^ (2 * t) ≡ 1 [MOD m] := by
      simpa [pow_mul] using hsq.pow t
    have ho : p ^ (2 * t + 1) ≡ p [MOD m] := by
      simpa [pow_succ] using hpow.mul_right p
    have he : p ^ (2 * t + 1 + 1) ≡ 1 [MOD m] := by
      simpa [pow_succ] using (ho.mul_right p).trans (by simpa [pow_two] using hsq)
    convert (ih.add ho).add he using 1
    ring

lemma xor_mod_of_one {r n : ℕ} (hr : 2 ≤ r) (hn : n ≡ 1 [MOD 2 ^ r]) :
    (n ^^^ (2 * n)) ≡ 3 [MOD 2 ^ r] := by
  have hm : 3 < 2 ^ r := lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hr)
  have hn' : n % 2 ^ r = 1 := by simpa [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < 2 ^ r by omega)] using hn
  have hd : (2 * n) % 2 ^ r = 2 := by
    simpa only [Nat.ModEq, Nat.mul_one, Nat.mod_eq_of_lt (show 2 < 2 ^ r by omega)] using hn.mul_left 2
  change (n ^^^ (2 * n)) % 2 ^ r = 3 % 2 ^ r
  rw [Nat.xor_mod_two_pow, hn', hd, Nat.mod_eq_of_lt hm]
  decide

lemma necessary_congruence {p t r : ℕ} (hp : p.Prime) (hr : 2 ≤ r)
    (hpsq : p^2 ≡ 1 [MOD 2 ^ r])
    (heq : sigma 1 (p ^ (2*t)) = (p ^ (2*t) ^^^ (2 * p ^ (2*t)))) :
    1 + t * (p+1) ≡ 3 [MOD 2 ^ r] := by
  have hpow : p ^ (2*t) ≡ 1 [MOD 2 ^ r] := by simpa [pow_mul] using hpsq.pow t
  refine (sigma_even_exponent_mod hp hpsq).symm.trans ?_
  rw [heq]
  exact xor_mod_of_one hr hpow

lemma prime_pow_deficient {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p ^ a) < 2 * p ^ a := by
  rw [sigma_one_apply_prime_pow hp]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ]
    have h := Nat.mul_le_mul_left (p^a) hp.two_le
    rw [pow_succ]
    omega

lemma prime_pow_sigma_gt {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    p ^ a < sigma 1 (p ^ a) := by
  rw [sigma_one_apply_prime_pow hp, sum_range_succ]
  have h : 0 < ∑ i ∈ range a, p ^ i :=
    Finset.sum_pos (fun _ _ => pow_pos hp.pos _) (⟨0, Finset.mem_range.mpr ha⟩)
  omega

lemma no_xor_square {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    sigma 1 (p ^ 2) ≠ (p ^ 2 ^^^ (2 * p ^ 2)) := by
  intro hx
  obtain ⟨e, m, hm, hfac⟩ := Nat.exists_eq_two_pow_mul_odd (show p - 1 ≠ 0 by have := hp.two_le; omega)
  obtain ⟨u, hu⟩ := hodd
  obtain ⟨v, hv⟩ := hm
  have he : 0 < e := by
    by_contra! he
    have he0 : e = 0 := by omega
    simp [he0] at hfac
    omega
  have hp' : p = 2 ^ e * m + 1 := by omega
  have hs : p ^ 2 ≡ 1 [MOD 2 ^ (e+1)] := by
    have hid : p^2 = 1 + 2^(e+1) * (m*(u+1)) := by
      rw [pow_succ (2 : ℕ)]
      nlinarith only [congrArg (· * (p+1)) hp', congrArg (2 ^ e * m * ·) hu]
    simp [hid, Nat.ModEq]
  have hc := necessary_congruence (t := 1) hp (show 2 ≤ e+1 by omega) hs (by simpa using hx)
  have hc' : p + 2 ≡ 1 + 2 [MOD 2 ^ (e+1)] := by
    convert hc using 1
    ring
  have hc'' : p ≡ 1 [MOD 2 ^ (e+1)] := hc'.add_right_cancel' 2
  have hd : 2 ^ (e+1) ∣ p - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp hc''.symm
  rw [hfac, pow_succ] at hd
  have hm2 : 2 ∣ m := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2 ^ e) hd
  omega

lemma xor_eight_restriction {p t : ℕ} (hp : p.Prime) (hodd : Odd p)
    (heq : sigma 1 (p ^ (2*t)) = (p ^ (2*t) ^^^ (2 * p ^ (2*t)))) :
    (p % 8 = 1 ∧ t % 4 = 1) ∨ (p % 8 = 5 ∧ t % 4 = 3) := by
  have hpmod : p ^ 2 ≡ 1 [MOD 2 ^ 3] := by
    change p ^ 2 % 8 = 1
    rw [Nat.pow_mod]
    obtain ⟨k, hk⟩ := hodd
    have hr : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases hr with h | h | h | h <;> rw [h]
  have hc := necessary_congruence hp (by decide : 2 ≤ 3) hpmod heq
  change (1 + t*(p+1)) % 8 = 3 at hc
  have hrs : 1 + t*(p+1) ≡ 1 + (t%8)*(p%8+1) [MOD 8] :=
    ((Nat.mod_modEq _ _).symm.mul ((Nat.mod_modEq _ _).symm.add_right 1)).add_left 1
  change _ = (1 + (t%8)*(p%8+1)) % 8 at hrs
  rw [hrs] at hc
  obtain ⟨k,hk⟩ := hodd
  have hr : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hr with h | h | h | h <;> rw [h] at hc <;> omega

end OMA.PrimePowerObstruction

namespace OMA.R_oeis_a325639_R1

open OMA.PrimePowerObstruction OMA.S_oeis_a325639 ArithmeticFunction

theorem even_prime_power_xor {p t : ℕ} (hp : p.Prime) (hodd : Odd p) (ht : 0 < t)
    (hm : InSeq (p ^ (2*t))) :
    sigma 1 (p ^ (2*t)) = (p ^ (2*t) ^^^ (2 * p ^ (2*t))) := by
  have hp2 : p ≡ 1 [MOD 2] := Nat.odd_iff.mp hodd
  have hsq : p ^ 2 ≡ 1 [MOD 2] := by simpa using hp2.pow 2
  have hsig := sigma_even_exponent_mod (t := t) hp hsq
  have hsigodd : Odd (sigma 1 (p ^ (2*t))) := by
    rw [Nat.odd_iff]
    have hzero : p+1 ≡ 0 [MOD 2] := by simp [Nat.ModEq, Nat.add_mod, Nat.odd_iff.mp hodd]
    have h1 : 1+t*(p+1) ≡ 1 [MOD 2] := by simpa using (hzero.mul_left t).add_left 1
    exact hsig.trans h1
  have hsmall := prime_pow_deficient hp (2*t)
  have hbig := prime_pow_sigma_gt hp (show 0 < 2*t by omega)
  have hlog : p ^ (2*t) < 2 ^ ((p ^ (2*t)).log2 + 1) := by
    exact (Nat.log2_lt (pow_ne_zero _ hp.ne_zero)).mp (by omega)
  rcases quotient_cases (k := 0) hodd.pow hsigodd (by simp) hm with h | h | h
  · omega
  · exact h
  · have hl := h.1
    rw [show (p^(2*t)).log2+2 = ((p^(2*t)).log2+1)+1 by omega, pow_succ] at hl
    omega

theorem prime_power_even_exponent_restriction {p t : ℕ} (hp : p.Prime) (hodd : Odd p)
    (ht : 0 < t) (hm : InSeq (p ^ (2*t))) :
    1 < t ∧ ((p % 8 = 1 ∧ t % 4 = 1) ∨ (p % 8 = 5 ∧ t % 4 = 3)) := by
  have hx := even_prime_power_xor hp hodd ht hm
  refine ⟨?_, xor_eight_restriction hp hodd hx⟩
  by_contra! ht'
  have ht1 : t = 1 := by omega
  subst t
  exact no_xor_square hp hodd (by simpa using hx)

end OMA.R_oeis_a325639_R1


namespace OMA.R_oeis_a325639_R1

open OMA.S_oeis_a325639 ArithmeticFunction

/-- Exclude odd nontrivial multiperfect numbers with power-of-two multiplier. -/
def H1 : Prop := ∀ n k : ℕ, 1 < n → Odd n → sigma 1 n ≠ 2^(k+1)*n

/-- The equation with binary polynomial quotient X+1 for squares. The only possible prime-power roots
have exponent greater than one and satisfy the indicated residue restrictions. -/
def H2 : Prop := ∀ r : ℕ, 1 < r → Odd r →
    (∀ p t : ℕ, p.Prime → r = p^t →
      1 < t ∧ ((p % 8 = 1 ∧ t % 4 = 1) ∨ (p % 8 = 5 ∧ t % 4 = 3))) →
    sigma 1 (r^2) ≠ (r^2 ^^^ (2*r^2))

/-- Nontrivial shifts of the XOR equation need only be tested on abundant nonsquares. -/
def H3 : Prop := ∀ n k : ℕ, 1 < n → Odd n → ¬ IsSquare n → 2*n < sigma 1 n →
    sigma 1 n ≠ 2^(k+1)*(n ^^^ (2*n))

/-- Higher degree quotients require an odd part of the divisor sum of at least
four times the highest power of two in n. -/
def H4 : Prop := ∀ n k t : ℕ, 1 < n → Odd n → Odd t → 2^(n.log2+2) ≤ t →
    sigma 1 n = 2^k*t → ¬ toPoly n ∣ toPoly t

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a325639.main := by
  intro h1 h2 h3 h4 n hm hn1
  rcases Nat.even_or_odd n with he | ho
  · exact he
  exfalso
  have hn : 1 < n := by have := hm.1; omega
  obtain ⟨k,t,ht,hs⟩ := Nat.exists_eq_two_pow_mul_odd (sigma_pos 1 n hm.1.ne').ne'
  rcases quotient_cases ho ht hs hm with h | h | ⟨hbig, hd⟩
  · subst t
    cases k with
    | zero => have := sigma_gt hn; simp at hs; omega
    | succ k => exact h1 n k hn ho hs
  · subst t
    cases k with
    | zero =>
      simp only [pow_zero,one_mul] at hs
      obtain ⟨r,hr⟩ := square_of_odd_sigma ho (hs ▸ ht)
      have hr' : n = r^2 := by simpa [pow_two] using hr
      have hrgt : 1 < r := by by_contra! h; interval_cases r <;> simp_all
      have hro : Odd r := ho.of_dvd_nat ⟨r,hr⟩
      apply h2 r hrgt hro _ (hr' ▸ hs)
      intro p a hp hpa
      have ha : 0 < a := by by_contra! h; simp_all
      have hpodd : Odd p := hro.of_dvd_nat (hpa ▸ dvd_pow_self p (by omega))
      have heq : n = p^(2*a) := by rw [hr',hpa,Nat.mul_comm 2 a,pow_mul]
      exact prime_power_even_exponent_restriction hp hpodd ha (heq ▸ hm)
    | succ k =>
      have htwo : 2 ≤ 2^(k+1) := Nat.pow_le_pow_right (n:=2) (by decide) (show 1≤k+1 by omega)
      have hgt := xor_gt hm.1.ne'
      have ha : 2*n < sigma 1 n := by rw [hs]; nlinarith
      have hns : ¬ IsSquare n := by
        intro hsq
        have hodd := Nat.odd_iff.mp (odd_sigma_of_square ho hsq)
        simp [hs,pow_succ,Nat.mul_mod] at hodd
      exact h3 n k hn ho hns ha hs
  · exact h4 n k t hn ho ht hbig hs hd

end OMA.R_oeis_a325639_R1
