import OMAStatements.S_oeis_a096343

/-
OEIS A096343, Jason Earls. Statement by @gblacher2 in PR #19343.
Source: https://oeis.org/A096343
Credit: @science-prince

A dyadic sieve for adjacent equal binary weights. The cost of a
single-site deviation vanishes below a threshold, has at most linear
growth, and never exceeds four times the squared deviation. Both H1
and H2 remain open. No distributional model enters the finite bounds.
-/

namespace OMA.R_oeis_a096343_R1

open Finset Real OMA.S_oeis_a096343

/-- The complementary divisors in a dyadic band are distinct and lie in
[k,2k), where k is their minimum. This gives a sharp bound even for one
large divisor. -/
theorem band_sum {Q d : ℕ} (hd : 0 < d) (s : Finset ℕ)
    (hs : ∀ q ∈ s, Q ≤ q ∧ q < 2 * Q ∧ q ∣ d) : (∑ q ∈ s, q) ≤ d := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  let b := s.max' h
  let k := d / b
  have hb : b ∈ s := s.max'_mem h
  have hbnd := hs b hb
  have hkb : k * b = d := Nat.div_mul_cancel hbnd.2.2
  have kp : 0 < k := Nat.pos_of_ne_zero fun e => by rw [e, zero_mul] at hkb; omega
  have hc : s.card ≤ (Ico k (2 * k)).card := by
    apply card_le_card_of_injOn (fun q => d / q)
    · intro q hq
      have g := hs q hq
      have qp := Nat.pos_of_dvd_of_pos g.2.2 hd
      refine mem_Ico.mpr ⟨Nat.div_le_div_left (s.le_max' q hq) qp, ?_⟩
      apply (Nat.div_lt_iff_lt_mul qp).mpr
      calc
        d = k * b := hkb.symm
        _ < k * (2 * q) := Nat.mul_lt_mul_of_pos_left (by omega) kp
        _ = 2 * k * q := by ring
    · intro q hq r hr eq
      have e := Nat.div_mul_cancel (hs q hq).2.2
      have p : 0 < d / q := Nat.pos_of_ne_zero fun z => by rw [z, zero_mul] at e; omega
      apply Nat.eq_of_mul_eq_mul_left p
      change d / q = d / r at eq
      rw [e, eq, Nat.div_mul_cancel (hs r hr).2.2]
  rw [Nat.card_Ico] at hc
  calc
    _ ≤ ∑ _q ∈ s, b := sum_le_sum fun q hq => s.le_max' q hq
    _ = s.card * b := by simp
    _ ≤ k * b := Nat.mul_le_mul_right _ (by omega)
    _ = d := hkb

/-- Maximise the positive parts of tangents to 4x² over the band.
The cost vanishes up to Q/4 and grows at most linearly. -/
theorem cost_bounds (Q x : ℕ) :
    let C := (Ico Q (2 * Q)).sup fun q => 4 * q * x - q ^ 2
    (4 * x ≤ Q → C = 0) ∧ C ≤ 4 * x ^ 2 ∧ C ≤ 8 * Q * x := by
  dsimp only
  refine ⟨fun hx => Nat.eq_zero_of_le_zero (Finset.sup_le fun q hq => ?_),
    Finset.sup_le fun q _ => ?_, Finset.sup_le fun q hq => ?_⟩
  · have h := Nat.mul_le_mul_left q (hx.trans (mem_Ico.mp hq).1)
    exact le_of_eq (Nat.sub_eq_zero_of_le (show 4 * q * x ≤ q ^ 2 by nlinarith))
  · have h : 4 * (q : ℤ) * x ≤ 4 * (x : ℤ) ^ 2 + (q : ℤ) ^ 2 := by
      nlinarith [sq_nonneg ((q : ℤ) - 2 * x)]
    have hn : 4 * q * x ≤ 4 * x ^ 2 + q ^ 2 := by exact_mod_cast h
    omega
  · exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right x (by have := (mem_Ico.mp hq).2; omega))

/-- Bound the band for a nonzero difference using two offsets from a
common centre. Use the largest qualifying modulus in both maxima. -/
theorem band_cost (Q d x y : ℕ) (hd : 0 < d) (hxy : d ≤ x + y) :
    let C := fun z : ℕ => (Ico Q (2 * Q)).sup fun q => 4 * q * z - q ^ 2
    2 * (∑ q ∈ Ico Q (2 * Q), if q ∣ d then q ^ 2 else 0) ≤ C x + C y := by
  let s := (Ico Q (2 * Q)).filter (· ∣ d)
  have hs : ∀ q ∈ s, Q ≤ q ∧ q < 2 * Q ∧ q ∣ d := by
    intro q hq
    obtain ⟨hm, h⟩ := mem_filter.mp hq
    exact ⟨(mem_Ico.mp hm).1, (mem_Ico.mp hm).2, h⟩
  dsimp only
  rw [← sum_filter]
  rcases s.eq_empty_or_nonempty with he | he
  · change 2 * (∑ q ∈ s, q ^ 2) ≤ _
    rw [he, sum_empty, mul_zero]
    exact Nat.zero_le _
  let b := s.max' he
  have hb := hs b (s.max'_mem he)
  have lim : (∑ q ∈ s, q ^ 2) ≤ b * d := by
    calc
      _ ≤ ∑ q ∈ s, b * q := sum_le_sum fun q hq => by
        rw [sq]
        exact Nat.mul_le_mul_right q (s.le_max' q hq)
      _ ≤ b * d := by rw [← mul_sum]; exact Nat.mul_le_mul_left b (band_sum hd s hs)
  have ct (z : ℕ) : 4 * b * z - b ^ 2 ≤ (Ico Q (2 * Q)).sup (fun q => 4 * q * z - q ^ 2) :=
    Finset.le_sup (f := fun q => 4 * q * z - q ^ 2) (mem_Ico.mpr ⟨hb.1, hb.2.1⟩)
  have aux : 2 * (b * d) + b ^ 2 + b ^ 2 ≤ 4 * b * x + 4 * b * y := by
    nlinarith only [Nat.mul_le_mul_left b (Nat.le_of_dvd hd hb.2.2), Nat.mul_le_mul_left b hxy]
  apply (Nat.mul_le_mul_left 2 lim).trans
  apply le_trans _ (Nat.add_le_add (ct x) (ct y))
  omega

/-- Finite character orthogonality with the constant character removed. -/
theorem oscillation (d q : ℕ) (hq : 0 < q) :
    (∑ j ∈ Ico 1 q, cos (d * (2 * π) / q * j)) =
      (if q ∣ d then (q : ℝ) else 0) - 1 := by
  rw [sum_Ico_eq_sub _ hq, sum_range_one, Nat.cast_zero, mul_zero, cos_zero]
  congr 1
  have q0 : (q : ℝ) ≠ 0 := by positivity
  by_cases h : q ∣ d
  · rw [if_pos h]
    obtain ⟨k, rfl⟩ := h
    have one (j : ℕ) : cos (↑(q * k) * (2 * π) / q * j) = 1 := by
      rw [show (↑(q * k) : ℝ) * (2 * π) / q * j = ↑(k * j) * (2 * π) by
        push_cast
        field_simp]
      exact cos_nat_mul_two_pi _
    simp only [one, sum_const, card_range, nsmul_eq_mul, mul_one]
  · have hn : ∀ z : ℤ, (d : ℝ) * (2 * π) / q ≠ z * (2 * π) := by
      intro z he
      apply h
      rw [Int.natCast_dvd_natCast.symm]
      refine ⟨z, ?_⟩
      have t : (d : ℝ) = q * (z : ℝ) := by
        apply mul_right_cancel₀ (show (2 : ℝ) * π ≠ 0 by positivity)
        rw [(div_eq_iff q0).mp he]
        ring
      exact_mod_cast t
    rw [if_neg h, ← show (∑ j ∈ range q, cos ((d : ℝ) * (2 * π) / q * j + 0)) =
      ∑ j ∈ range q, cos ((d : ℝ) * (2 * π) / q * j) by simp only [add_zero],
      Real.sum_cos q hn 0]
    rw [show (q : ℝ) * (d * (2 * π) / q) / 2 = d * π by field_simp,
        sin_nat_mul_pi, zero_mul, zero_div]

/-- Exact weighted identity, with no complex coefficients or error term. -/
theorem band_identity (Q d : ℕ) (hq : 0 < Q) :
    (∑ q ∈ Ico Q (2 * Q), (q : ℝ) * ∑ j ∈ Ico 1 q, cos (d * (2 * π) / q * j)) +
      ↑(∑ q ∈ Ico Q (2 * Q), q) =
      ↑(∑ q ∈ Ico Q (2 * Q), if q ∣ d then q ^ 2 else 0) := by
  rw [Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib]
  refine sum_congr rfl fun q h => ?_
  rw [oscillation d q (hq.trans_le (mem_Ico.mp h).1)]
  split <;> push_cast <;> ring

/-- Lower bound for the contribution from the constant character. -/
theorem baseline (Q : ℕ) (hq : 30 ≤ Q) :
    89 * Q ^ 2 ≤ 60 * ∑ q ∈ Ico Q (2 * Q), q := by
  have r := sum_range_add_sum_Ico (fun i => i) (show Q ≤ 2 * Q by omega)
  have a1 := sum_range_id_mul_two Q
  have a2 := sum_range_id_mul_two (2 * Q)
  rw [← r] at a2
  have e1 : Q - 1 + 1 = Q := by omega
  have e2 : 2 * Q - 1 + 1 = 2 * Q := by omega
  nlinarith [congrArg (fun x : ℕ => Q * x) e1, congrArg (fun x : ℕ => 2 * Q * x) e2,
    Nat.mul_le_mul_left Q hq]

/-- Removing trailing decimal zeroes before taking the digit product is exact.
In particular a(10^k m) uses the digits of m^(10^k m), with the exponent
unchanged. This motivates omitting multiples of ten in the estimates. -/
theorem strip_tens (k m : ℕ) (hm : 0 < m) :
    a (10 ^ k * m) = (Nat.digits 2
      ((Nat.digits 10 (m ^ (10 ^ k * m))).filter (· ≠ 0)).prod).count 1 := by
  unfold a
  rw [mul_pow, ← pow_mul, Nat.digits_base_pow_mul (by decide) (by positivity)]
  have hf (t : ℕ) : (List.replicate t (0 : ℕ)).filter (· ≠ 0) = [] := by
    simp
  rw [List.filter_append, hf, List.nil_append]

/-- Only the primes 3, 5 and 7 may divide the odd part of the product. -/
theorem factor_digits (l : List ℕ) (bound : ∀ x ∈ l, x < 10) :
    ∃ k : ℕ, (l.filter (· ≠ 0)).prod =
      2 ^ k * (3 ^ (l.count 3 + l.count 6 + 2 * l.count 9) * 5 ^ l.count 5 * 7 ^ l.count 7) := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x l ih =>
    obtain ⟨k, hk⟩ := ih fun y hy => bound y (List.mem_cons_of_mem _ hy)
    have hx := bound x List.mem_cons_self
    refine ⟨(if x = 8 then 3 else if x = 4 then 2 else if x = 2 ∨ x = 6 then 1 else 0) + k, ?_⟩
    simp only [ne_eq, decide_not] at hk
    interval_cases x <;> norm_num [List.filter_cons, List.count_cons, hk, pow_add] <;> ring

/-- Formula valid for the precise upstream convention, including n = 0. -/
theorem odd_part (n : ℕ) :
    let l := Nat.digits 10 (n ^ n)
    a n = (Nat.digits 2 (3 ^ (l.count 3 + l.count 6 + 2 * l.count 9) *
        5 ^ l.count 5 * 7 ^ l.count 7)).count 1 := by
  let l := Nat.digits 10 (n ^ n)
  obtain ⟨k, h⟩ := factor_digits l fun _ hx => Nat.digits_lt_base (by decide) hx
  change (Nat.digits 2 (l.filter (· ≠ 0)).prod).count 1 = _
  rw [h, Nat.digits_base_pow_mul (by decide) (by positivity), List.count_append]
  simp [List.count_replicate, l]

/-- A nontrivial odd integer has at least two set bits. -/
theorem odd_weight {m : ℕ} (hm : 1 < m) (ho : Odd m) :
    1 < (Nat.digits 2 m).count 1 := by
  have ht : m / 2 ≠ 0 := by omega
  have hn : Nat.digits 2 (m / 2) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr ht
  have e := Nat.getLast_digit_ne_zero 2 ht
  have h := List.getLast_mem hn
  have b : (Nat.digits 2 (m / 2)).getLast hn < 2 := Nat.digits_lt_base (by decide) h
  have g : (Nat.digits 2 (m / 2)).getLast hn = 1 := by omega
  rw [g] at h
  rw [Nat.digits_eq_cons_digits_div (by decide) (by omega), Nat.odd_iff.mp ho,
    List.count_cons_self]
  exact Nat.succ_lt_succ (List.count_pos_iff.mpr h)

/-- Decimal 5 and 9 each rule out weight one. -/
theorem digit_obstruction (n : ℕ) (h : 5 ∈ Nat.digits 10 (n ^ n) ∨
    9 ∈ Nat.digits 10 (n ^ n)) : 1 < a n := by
  rw [odd_part]
  apply odd_weight
  · apply one_lt_mul_of_lt_of_le _ (one_le_pow₀ (by decide))
    rcases h with h | h
    · exact one_lt_mul_of_le_of_lt (one_le_pow₀ (by decide))
        (one_lt_pow₀ (by decide) (List.count_pos_iff.mpr h).ne')
    · have := List.count_pos_iff.mpr h
      exact one_lt_mul_of_lt_of_le (one_lt_pow₀ (by decide) (by omega))
        (one_le_pow₀ (by decide))
  · exact ((show Odd (3 : ℕ) from Nat.odd_iff.mpr (by decide)).pow.mul
      (show Odd (5 : ℕ) from Nat.odd_iff.mpr (by decide)).pow).mul
      (show Odd (7 : ℕ) from Nat.odd_iff.mpr (by decide)).pow

/-- Recover a nonzero digit from a quotient. -/
theorem digit_at (m i d : ℕ) (hd : 0 < d) (he : m / 10 ^ i % 10 = d) :
    d ∈ Nat.digits 10 m := by
  rw [Nat.self_div_pow_eq_ofDigits_drop i m (by decide)] at he
  apply List.mem_of_mem_drop (i := i)
  have b : ∀ x ∈ (Nat.digits 10 m).drop i, x < 10 :=
    fun _ hx => Nat.digits_lt_base (by decide) (List.mem_of_mem_drop hx)
  cases hlist : (Nat.digits 10 m).drop i with
  | nil => rw [hlist, Nat.ofDigits_nil] at he; omega
  | cons x l =>
    rw [hlist, Nat.ofDigits_cons, Nat.add_mul_mod_self_left] at he
    rw [hlist] at b
    rw [Nat.mod_eq_of_lt (b x List.mem_cons_self)] at he
    exact List.mem_cons.mpr (Or.inl he.symm)

/-- A version of the binomial expansion with a natural remainder. -/
theorem binomial_prefix (x n : ℕ) : ∃ w : ℕ,
    (x + 1) ^ n = 1 + n * x + n.choose 2 * x ^ 2 + x ^ 3 * w := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨n.choose 2 + (x + 1) * w, ?_⟩
    rw [pow_succ, hw, Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    ring

/-- The digit at position 3k-1, counting units as position zero, is five
in (10^k+1)^(10^k+1) for every k ≥ 2, regardless of higher carries. -/
theorem right_five (k : ℕ) :
    5 ∈ Nat.digits 10 ((10 ^ (k+2) + 1) ^ (10 ^ (k+2) + 1)) := by
  let t : ℕ := 10 ^ (k+1)
  let x : ℕ := 10 ^ (k+2)
  have ht : 10 ≤ t := by
    unfold t
    rw [pow_succ]
    have : 0 < (10 : ℕ) ^ k := by positivity
    omega
  have hx : x = 10 * t := by unfold x t; rw [pow_succ (10 : ℕ) (k+1), mul_comm]
  have xp : 10 ≤ x := by omega
  obtain ⟨w, hw⟩ := binomial_prefix x (x + 1)
  have bin : (x + 1).choose 2 = (x + 1) * (5*t) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    rw [show (x+1)*x = 2*((x+1)*(5*t)) by rw [hx]; ring, Nat.mul_div_cancel_left _ (by decide)]
  rw [bin] at hw
  have repr : (x + 1) ^ (x + 1) = (1 + x + x^2) + (x^2*t) * (5 + 10 * (5*t+w)) := by
    rw [hw, hx]
    ring
  have small : 1 + x + x^2 < x^2*t := by
    have := Nat.mul_le_mul_left (x^2) ht
    nlinarith
  have base : (10 : ℕ) ^ (2*(k+2)+(k+1)) = x^2*t := by
    exact (pow_add (10 : ℕ) (2*(k+2)) (k+1)).trans (by rw [mul_comm 2, pow_mul])
  apply digit_at _ (2*(k+2)+(k+1)) 5 (by decide)
  change (x+1)^(x+1) / 10^(2*(k+2)+(k+1)) % 10 = 5
  rw [repr, base, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt small,
    zero_add, Nat.add_mul_mod_self_left]

/-- Every positive power of ten is a strict local minimum. In particular
neither incident edge yields an adjacent equality. -/
theorem ten_minimum (k : ℕ) : a (10^(k+1)) = 1 ∧
    1 < a (10^(k+1)-1) ∧ 1 < a (10^(k+1)+1) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := strip_tens (k+1) 1 (by decide)
    rw [mul_one, one_pow] at h
    rw [h]
    decide
  · let n : ℕ := 10^(k+1)-1
    have exp : n = 10^k * 10 - 1 := by unfold n; rw [pow_succ]
    have : 0 < (10 : ℕ)^k := by positivity
    have n9 : n ≡ 9 [MOD 10] := by change n % 10 = 9 % 10; omega
    have nsq : n^2 ≡ 1 [MOD 10] := (n9.pow 2).trans (by decide)
    have np : n^n ≡ 9 [MOD 10] := by
      calc
        n^n = (n^2)^(n/2) * n := by rw [← pow_mul, ← pow_succ, show 2*(n/2)+1=n by omega]
        _ ≡ 1^(n/2)*9 [MOD 10] := (nsq.pow _).mul n9
        _ = 9 := by simp
    apply digit_obstruction n
    right
    apply digit_at _ 0 9 (by decide)
    rw [pow_zero, Nat.div_one]
    exact np
  · apply digit_obstruction
    left
    cases k with
    | zero => exact digit_at (11^11) 9 5 (by decide) (by decide)
    | succ k => exact right_five k

/-- Each endpoint is used at most twice. The loss on the right uses
single-site deviations only, even though the left counts pairs. -/
theorem centered_bound (Q : ℕ) (s t : Finset ℕ) (c : ℕ → ℕ)
    (hs : ∀ n ∈ s, n ∈ t ∧ n + 1 ∈ t ∧ (n + 1) / 10 = n / 10) :
    let d := fun n => Nat.dist (a n) (a (n + 1))
    let C := fun x : ℕ => (Ico Q (2 * Q)).sup fun q => 4 * q * x - q ^ 2
    (∑ n ∈ s, ∑ q ∈ Ico Q (2 * Q), if q ∣ d n then q ^ 2 else 0) ≤
      (∑ n ∈ t, C (Nat.dist (a n) (c (n / 10)))) +
        (s.filter fun n => d n = 0).card * ∑ q ∈ Ico Q (2 * Q), q ^ 2 := by
  let d := fun n => Nat.dist (a n) (a (n + 1))
  let C := fun x : ℕ => (Ico Q (2 * Q)).sup fun q => 4 * q * x - q ^ 2
  let f (n : ℕ) := C (Nat.dist (a n) (c (n / 10)))
  let V := ∑ q ∈ Ico Q (2 * Q), q ^ 2
  let W (n : ℕ) := ∑ q ∈ Ico Q (2 * Q), if q ∣ d n then q ^ 2 else 0
  change (∑ n ∈ s, W n) ≤ (∑ n ∈ t, f n) + (s.filter fun n => d n = 0).card * V
  have left : (∑ n ∈ s, f n) ≤ ∑ n ∈ t, f n :=
    sum_le_sum_of_subset (fun n hn => (hs n hn).1)
  have right : (∑ n ∈ s, f (n + 1)) ≤ ∑ n ∈ t, f n := by
    have sub : s.image Nat.succ ⊆ t := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
      exact (hs n hn).2.1
    have b := sum_le_sum_of_subset (f := f) sub
    rw [sum_image (fun _ _ _ _ e => Nat.succ.inj e)] at b
    exact b
  have single (n : ℕ) (hn : n ∈ s) :
      2 * W n ≤ (f n + f (n + 1)) + 2 * ((if d n = 0 then 1 else 0) * V) := by
    by_cases hz : d n = 0
    · have hw : W n = V := by simp [W, hz, V]
      rw [hw, if_pos hz, one_mul]
      exact Nat.le_add_left _ _
    rw [if_neg hz, zero_mul, mul_zero, add_zero]
    have tri := Nat.dist.triangle_inequality (a n) (c (n / 10)) (a (n + 1))
    rw [Nat.dist_comm (c (n / 10))] at tri
    dsimp only [f]
    rw [(hs n hn).2.2]
    exact band_cost Q (d n) _ _ (Nat.pos_of_ne_zero hz) tri
  have h := sum_le_sum single
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, ← card_filter] at h
  omega

/-- Convert a one-sided bound for the nonconstant frequencies into a
lower bound on the number of genuine zeroes. The frequencies need only
be controlled in aggregate, so there can be cancellation between moduli. -/
theorem count_zeroes (Q : ℕ) (s : Finset ℕ) (d : ℕ → ℕ) (hq : 30 ≤ Q)
    (E : ℕ) (cost : 3 * E ≤ 2 * (s.card * Q ^ 2))
    (sieve : (∑ n ∈ s, ∑ q ∈ Ico Q (2 * Q), if q ∣ d n then q ^ 2 else 0) ≤
      E + (s.filter fun n => d n = 0).card * ∑ q ∈ Ico Q (2 * Q), q ^ 2)
    (freq : -(4 * ((s.card : ℝ) * Q ^ 2)) ≤ 5 * ∑ q ∈ Ico Q (2 * Q),
      ∑ n ∈ s, (q : ℝ) * ∑ j ∈ Ico 1 q, cos (d n * (2 * π) / q * j)) :
    s.card * Q ^ 2 ≤ 60 * ((s.filter fun n => d n = 0).card *
      ∑ q ∈ Ico Q (2 * Q), q ^ 2) := by
  let B := Ico Q (2 * Q)
  let W := ∑ n ∈ s, ∑ q ∈ B, if q ∣ d n then q ^ 2 else 0
  let R := ∑ q ∈ B, q
  let f (q n : ℕ) := (q : ℝ) * ∑ j ∈ Ico 1 q, cos (d n * (2 * π) / q * j)
  have hmin : -(4 * ((s.card : ℝ) * Q ^ 2)) ≤ 5 * ∑ q ∈ B, ∑ n ∈ s, f q n := freq
  rw [sum_comm] at hmin
  have ident : (∑ n ∈ s, ∑ q ∈ B, f q n) + (s.card : ℝ) * R = W := by
    rw [show (s.card : ℝ) * R = ∑ _n ∈ s, (R : ℝ) by rw [sum_const, nsmul_eq_mul],
      ← sum_add_distrib]
    unfold W
    conv_rhs => rw [Nat.cast_sum]
    exact sum_congr rfl (fun n _ => band_identity Q (d n) (by omega))
  have base : 89 * (s.card * Q ^ 2) ≤ 60 * (s.card * R) := by
    rw [mul_left_comm 89 s.card, mul_left_comm 60 s.card]
    exact Nat.mul_le_mul_left s.card (baseline Q hq)
  have lower : 41 * (s.card * Q ^ 2) ≤ 60 * W := by
    have rb : 89 * ((s.card : ℝ) * Q ^ 2) ≤ 60 * (s.card * (R : ℝ)) := by exact_mod_cast base
    have rl : 41 * ((s.card : ℝ) * Q ^ 2) ≤ 60 * (W : ℝ) := by linarith only [rb, ident, hmin]
    exact_mod_cast rl
  change s.card * Q ^ 2 ≤ 60 * ((s.filter fun n => d n = 0).card * ∑ q ∈ B, q ^ 2)
  have upper : W ≤ E + (s.filter fun n => d n = 0).card * ∑ q ∈ B, q ^ 2 := sieve
  omega

/- Use the eight internal edges between the nine nonmultiples of ten in
each complete decade. The scale is twice the integer square root of X
times its binary logarithm, with both factors under the square root. -/

/-- Eventual bound for the sum of single-site costs. The natural
subtraction takes the positive part. Each decade has its own centre. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ X ≥ M,
    let Q := 2 * Nat.sqrt (X * Nat.log 2 X)
    let s := (Ico X (2 * X)).filter fun n => 1 ≤ n % 10 ∧ n % 10 ≤ 8
    let t := (Icc X (2 * X)).filter fun n => n % 10 ≠ 0
    let C := fun x : ℕ => (Ico Q (2 * Q)).sup fun q => 4 * q * x - q ^ 2
    ∃ c : ℕ → ℕ, 3 * (∑ n ∈ t, C (Nat.dist (a n) (c (n / 10)))) ≤ 2 * (s.card * Q ^ 2)

/-- One-sided mean estimate for the nonconstant Fourier modes over a
band of moduli on arbitrarily late blocks. It allows individual bad moduli. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ X ≥ M,
    let Q := 2 * Nat.sqrt (X * Nat.log 2 X)
    let s := (Ico X (2 * X)).filter fun n => 1 ≤ n % 10 ∧ n % 10 ≤ 8
    (-(4 * ((s.card : ℝ) * Q ^ 2))) ≤ 5 * ∑ q ∈ Ico Q (2 * Q),
      ∑ n ∈ s, (q : ℝ) * ∑ j ∈ Ico 1 q,
        cos (Nat.dist (a n) (a (n + 1)) * (2 * π) / q * j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a096343.main := by
  rintro ⟨M, spread⟩ freq
  intro finite
  obtain ⟨b, hb⟩ := finite.bddAbove
  obtain ⟨X, hx, hf⟩ := freq (M + b + 225)
  obtain ⟨c, hc⟩ := spread X (by omega)
  let Q := 2 * Nat.sqrt (X * Nat.log 2 X)
  let s := (Ico X (2 * X)).filter fun n => 1 ≤ n % 10 ∧ n % 10 ≤ 8
  let t := (Icc X (2 * X)).filter fun n => n % 10 ≠ 0
  let d (n : ℕ) := Nat.dist (a n) (a (n + 1))
  have pos : 0 < s.card := by
    apply card_pos.mpr
    exact ⟨10 * (X / 10 + 1) + 1, mem_filter.mpr ⟨mem_Ico.mpr (by omega), by omega⟩⟩
  have hq : 30 ≤ Q := by
    have lg : 0 < Nat.log 2 X := Nat.log_pos (by decide) (by omega)
    have lb : X ≤ X * Nat.log 2 X := Nat.le_mul_of_pos_right X lg
    have : 15 ≤ Nat.sqrt (X * Nat.log 2 X) := Nat.le_sqrt.mpr (by omega)
    unfold Q
    omega
  have ha := centered_bound Q s t c (by
    intro n hn
    obtain ⟨h, i, j⟩ := mem_filter.mp hn
    obtain ⟨l, r⟩ := mem_Ico.mp h
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr (by omega), by omega⟩,
      mem_filter.mpr ⟨mem_Icc.mpr (by omega), by omega⟩, by omega⟩)
  have he := count_zeroes Q s d hq _ hc ha hf
  have hits : 0 < (s.filter fun n => d n = 0).card := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, zero_mul, mul_zero] at he
    exact (show 0 < s.card * Q ^ 2 by positivity).not_ge he
  obtain ⟨n, hn⟩ := card_pos.mp hits
  obtain ⟨hn, eq⟩ := mem_filter.mp hn
  have lo := (mem_Ico.mp (mem_filter.mp hn).1).1
  have last : n ≤ b := hb (show n ∈ {i : ℕ | 0 < i ∧ a i = a (i + 1)} from
    ⟨by omega, Nat.eq_of_dist_eq_zero eq⟩)
  omega

end OMA.R_oeis_a096343_R1
