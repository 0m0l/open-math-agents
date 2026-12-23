import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
For the six prime supports and the exponent restrictions on 3 and 5, an exponent search
shows that every abundant number under the size bound has a divisor from a finite list.
For each listed number, the sum of its divisors exceeds twice its value by a sum of
distinct proper divisors.
-/

namespace OMA.OddWeirdSixSeventeen

open scoped BigOperators

private def geometric (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geometric p e + p ^ (e + 1)

private theorem geometric_eq_sum (p e : ℕ) :
    geometric p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [geometric]
  | succ e ih =>
    rw [geometric, ih]
    exact (Finset.sum_range_succ (fun i => p ^ i) (e + 1)).symm

private theorem geometric_bound {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    geometric p e * (p - 1) ≤ p ^ e * p := by
  have hp' : p - 1 + 1 = p := by omega
  have h := geom_sum_mul_add (p - 1) (e + 1)
  rw [hp', ← geometric_eq_sum, pow_succ] at h
  omega

private def number (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun s => s.1 ^ s.2).prod

private def divisorSum (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun s => geometric s.1 s.2).prod

/-- The sorted-product identities follow the argument in
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H4`. -/
private theorem products_of_sort {n : ℕ} (hn : n ≠ 0) {ps : List ℕ}
    (hs : n.primeFactors.sort = ps) :
    n = number (ps.map fun p => (p, n.factorization p)) ∧
      (∑ d ∈ n.divisors, d) = divisorSum (ps.map fun p => (p, n.factorization p)) := by
  have hnodup : ps.Nodup := hs ▸ Finset.sort_nodup n.primeFactors _
  have hprod (f : ℕ → ℕ) : (∏ p ∈ n.primeFactors, f p) = (ps.map f).prod := by
    rw [← Finset.sort_toFinset (r := (· ≤ ·)) n.primeFactors, hs, List.prod_toFinset f hnodup]
  constructor
  · simpa only [number, List.map_map, Function.comp_def] using
      (Nat.prod_primeFactors_pow_factorization hn).trans
        (hprod fun p => p ^ n.factorization p)
  · rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    simpa only [mul_one, ← geometric_eq_sum, divisorSum, List.map_map, Function.comp_def] using
      (hprod fun p => geometric p (n.factorization p))

private theorem divisorSum_eq_sum_divisors (factors : List (ℕ × ℕ))
    (hprime : ∀ s ∈ factors, s.1.Prime) (hdistinct : (factors.map Prod.fst).Nodup) :
    (∑ d ∈ (number factors).divisors, d) = divisorSum factors := by
  induction factors with
  | nil => simp [number, divisorSum]
  | cons s rest ih =>
    have hsplit := List.nodup_cons.mp (by simpa only [List.map_cons] using hdistinct)
    have hp := hprime s (by simp)
    have htail (t : ℕ × ℕ) (ht : t ∈ rest) : t.1.Prime := hprime t (by simp [ht])
    have hcop : (s.1 ^ s.2).Coprime (number rest) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro k hk
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
      have hne : s.1 ≠ t.1 := by
        intro he
        have hmem : t.1 ∈ rest.map Prod.fst := List.mem_map_of_mem ht
        exact hsplit.1 (he.symm ▸ hmem)
      exact Nat.coprime_pow_primes _ _ hp (htail t ht) hne
    have hpower : (∑ d ∈ (s.1 ^ s.2).divisors, d) = geometric s.1 s.2 := by
      rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp,
        geometric_eq_sum]
    change (∑ d ∈ (s.1 ^ s.2 * number rest).divisors, d) =
      geometric s.1 s.2 * divisorSum rest
    rw [hcop.sum_divisors_mul, hpower, ih htail hsplit.2]

private theorem pseudoperfect_of_excess {n : ℕ} (hn : 0 < n) {t : Finset ℕ}
    (ht : t ⊆ n.properDivisors)
    (h : (∑ d ∈ n.divisors, d) = 2 * n + ∑ d ∈ t, d) : n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hd := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  have hs := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  omega

private theorem pseudoperfect_of_dvd {m n : ℕ} (hm : m.Pseudoperfect)
    (hd : m ∣ n) (hn : 0 < n) : n.Pseudoperfect := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨_, s, hs, hsum⟩ := hm
  have hk : k ≠ 0 := by
    intro h
    simp [h] at hn
  let scale : ℕ ↪ ℕ := ⟨(· * k), mul_left_injective₀ hk⟩
  refine ⟨hn, s.map scale, ?_, ?_⟩
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨had, hal⟩ := Nat.mem_properDivisors.mp (hs ha)
    exact Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right had _, Nat.mul_lt_mul_of_pos_right hal (Nat.pos_of_ne_zero hk)⟩
  · rw [Finset.sum_map]
    change ∑ a ∈ s, a * k = m * k
    rw [← Finset.sum_mul, hsum]

private structure Witness where
  exponents : List ℕ
  omitted : List ℕ

private def support (p q : ℕ) : List ℕ := [3, 5, 17, 19, p, q]

private def Witness.factors (w : Witness) (p q : ℕ) : List (ℕ × ℕ) :=
  (support p q).zip w.exponents

private def Witness.valid (w : Witness) (p q : ℕ) : Bool :=
  let factors := w.factors p q
  let n := number factors
  decide (0 < n) &&
    factors.all (fun s => decide s.1.Prime) &&
    decide ((factors.map Prod.fst).Nodup) &&
    decide w.omitted.Nodup &&
    w.omitted.all (fun d => decide (d ∣ n ∧ d < n)) &&
    (divisorSum factors == 2 * n + w.omitted.sum)

private theorem Witness.sound (w : Witness) {p q : ℕ} (h : w.valid p q = true) :
    (number (w.factors p q)).Pseudoperfect := by
  simp only [Witness.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hpos, hprime⟩, hdistinct⟩, hnodup⟩, hdiv⟩, hsum⟩ := h
  refine pseudoperfect_of_excess hpos (t := w.omitted.toFinset) ?_ ?_
  · intro d hd
    exact Nat.mem_properDivisors.mpr
      (of_decide_eq_true (List.all_eq_true.mp hdiv d (List.mem_toFinset.mp hd)))
  · rw [divisorSum_eq_sum_divisors _
        (fun s hs => of_decide_eq_true (List.all_eq_true.mp hprime s hs)) hdistinct,
      List.sum_toFinset _ hnodup]
    simpa using hsum

private def assigned (exponents : ℕ → ℕ) (free : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  free.map fun s => (s.1, exponents s.1)

private def upperNum (free : List (ℕ × ℕ)) : ℕ :=
  (free.map Prod.fst).prod

private def upperDen (free : List (ℕ × ℕ)) : ℕ :=
  (free.map fun s => s.1 - 1).prod

private theorem bounds_of_exponents (exponents : ℕ → ℕ) (free : List (ℕ × ℕ))
    (hfit : ∀ s ∈ free, 2 ≤ s.1 ∧ s.2 ≤ exponents s.1) :
    number free ∣ number (assigned exponents free) ∧
      divisorSum (assigned exponents free) * upperDen free ≤
        number (assigned exponents free) * upperNum free ∧ 0 < upperDen free := by
  induction free with
  | nil => simp [number, assigned, divisorSum, upperDen, upperNum]
  | cons s rest ih =>
    obtain ⟨hp, he⟩ := hfit s (by simp)
    obtain ⟨hdiv, hbound, hpos⟩ := ih (fun t ht => hfit t (by simp [ht]))
    refine ⟨mul_dvd_mul (pow_dvd_pow _ he) hdiv, ?_,
      Nat.mul_pos (show 0 < s.1 - 1 by omega) hpos⟩
    simp only [assigned, divisorSum, number, upperDen, upperNum, List.map_cons,
      List.prod_cons] at hbound ⊢
    rw [mul_mul_mul_comm (geometric _ _), mul_mul_mul_comm (_ ^ _)]
    exact Nat.mul_le_mul (geometric_bound hp _) hbound

/--
Each pair in `free` gives a prime and a lower bound for its exponent. The search
excludes a class if its least member is too large or its upper abundancy bound is
at most two. It accepts a class if a listed integer divides its least member.
The remaining split fixes the first exponent at its lower bound or raises that bound.
This uses the exponent splitting of
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R1.H4`.
-/
private def check (bases : List ℕ) :
    ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | 0, _, _ => false
  | fuel + 1, fixed, free =>
    let least := number fixed * number free
    if 10 ^ 21 ≤ least then true
    else if divisorSum fixed * upperNum free ≤ 2 * (number fixed * upperDen free) then true
    else if bases.any (fun m => decide (m ∣ least)) then true
    else
      match free with
      | [] => false
      | s :: rest =>
        check bases fuel (s :: fixed) rest &&
          check bases fuel fixed (rest ++ [(s.1, s.2 + 1)])

private theorem check_sound (bases : List ℕ) (hbases : ∀ m ∈ bases, Nat.Pseudoperfect m)
    (exponents : ℕ → ℕ) (fuel : ℕ) (fixed free : List (ℕ × ℕ)) {n : ℕ}
    (hsize : n < 10 ^ 21) (ha : n.Abundant)
    (hnum : n = number fixed * number (assigned exponents free))
    (hsum : (∑ d ∈ n.divisors, d) = divisorSum fixed * divisorSum (assigned exponents free))
    (hfit : ∀ s ∈ free, 2 ≤ s.1 ∧ s.2 ≤ exponents s.1)
    (hcheck : check bases fuel fixed free = true) : n.Pseudoperfect := by
  induction fuel generalizing fixed free with
  | zero => simp [check] at hcheck
  | succ fuel ih =>
    obtain ⟨hdiv, hbound, hpos⟩ := bounds_of_exponents exponents free hfit
    have hleast : number fixed * number free ∣ n := by
      rw [hnum]
      exact mul_dvd_mul (dvd_refl _) hdiv
    simp only [check] at hcheck
    split at hcheck
    · rename_i hlarge
      exact (hsize.not_ge (hlarge.trans (Nat.le_of_dvd ha.pos hleast))).elim
    split at hcheck
    · rename_i hsmall
      have hden : 0 < number fixed * upperDen free := by
        have hn := ha.pos.ne'
        rw [hnum, mul_ne_zero_iff] at hn
        exact Nat.mul_pos (Nat.pos_of_ne_zero hn.1) hpos
      have hle : (∑ d ∈ n.divisors, d) * (number fixed * upperDen free) ≤
          (2 * n) * (number fixed * upperDen free) := calc
        _ = (number fixed * divisorSum fixed) *
            (divisorSum (assigned exponents free) * upperDen free) := by rw [hsum]; ac_rfl
        _ ≤ (number fixed * divisorSum fixed) *
            (number (assigned exponents free) * upperNum free) := Nat.mul_le_mul_left _ hbound
        _ = n * (divisorSum fixed * upperNum free) := by rw [hnum]; ac_rfl
        _ ≤ n * (2 * (number fixed * upperDen free)) := Nat.mul_le_mul_left _ hsmall
        _ = _ := by ac_rfl
      exact ((Nat.abundant_iff_sum_divisors.mp ha).not_ge
        (Nat.le_of_mul_le_mul_right hle hden)).elim
    split at hcheck
    · rename_i hfound
      obtain ⟨m, hm, hdvd⟩ := List.any_eq_true.mp hfound
      exact pseudoperfect_of_dvd (hbases m hm) ((of_decide_eq_true hdvd).trans hleast) ha.pos
    cases free with
    | nil => simp at hcheck
    | cons s rest =>
      simp only [Bool.and_eq_true] at hcheck
      have hs := hfit s (by simp)
      have hrest (t : ℕ × ℕ) (ht : t ∈ rest) := hfit t (by simp [ht])
      by_cases he : exponents s.1 = s.2
      · apply ih (s :: fixed) rest ?_ ?_ hrest hcheck.1
        · rw [hnum]
          simp only [number, assigned, List.map_cons, List.prod_cons, he]
          ac_rfl
        · rw [hsum]
          simp only [divisorSum, assigned, List.map_cons, List.prod_cons, he]
          ac_rfl
      · have hbump : s.2 + 1 ≤ exponents s.1 := by omega
        have hnew (t : ℕ × ℕ) (ht : t ∈ rest ++ [(s.1, s.2 + 1)]) :
            2 ≤ t.1 ∧ t.2 ≤ exponents t.1 := by
          simp only [List.mem_append, List.mem_singleton] at ht
          rcases ht with ht | rfl
          · exact hrest t ht
          · exact ⟨hs.1, hbump⟩
        apply ih fixed (rest ++ [(s.1, s.2 + 1)]) ?_ ?_ hnew hcheck.2
        · rw [hnum]
          simp only [number, assigned, List.map_cons, List.map_append, List.map_nil,
            List.prod_cons, List.prod_nil, List.prod_append, mul_one]
          ac_rfl
        · rw [hsum]
          simp only [divisorSum, assigned, List.map_cons, List.map_append, List.map_nil,
            List.prod_cons, List.prod_nil, List.prod_append, mul_one]
          ac_rfl

/-- Each row gives the prime exponents in order and the proper divisors summing to the excess. -/
private def witnesses : ℕ → ℕ → List Witness
  | 29, 31 =>
    [⟨[1, 5, 3, 2, 3, 3],
       [25, 493, 243049, 15830553, 2825444625, 912618613875, 31619550798375, 623537541743955]⟩,
     ⟨[1, 5, 3, 3, 2, 2], [29, 41325, 8054141, 955767355, 447362065625, 47151961716875]⟩,
     ⟨[1, 5, 4, 2, 3, 2],
       [31, 51, 969, 303601, 28234893, 5758432125, 1081403991925, 77572582179375]⟩,
     ⟨[1, 6, 2, 3, 3, 3],
       [95, 125, 10875, 2853705, 737207125, 276452671875, 80435699399375, 3280929843921875]⟩,
     ⟨[1, 6, 2, 5, 3, 2], [1805, 7395, 3359625, 737207125, 254819909325, 99799414546875]⟩,
     ⟨[1, 6, 3, 2, 2, 2], [1615, 2325, 184875, 35532975, 2972609375, 840998128125]⟩,
     ⟨[1, 7, 2, 3, 3, 2], [125, 27075, 11844325, 1993396875, 508014943575, 57236028984375]⟩,
     ⟨[1, 7, 2, 4, 2, 3],
       [93, 361, 425, 36975, 28234893, 4890421875, 3341331841875, 1242654760078125]⟩]
  | 23, 29 =>
    [⟨[1, 2, 1, 2, 2, 2], [3335, 4205, 18411, 483575, 10586325, 48697095]⟩,
     ⟨[1, 2, 2, 1, 2, 2], [17, 493, 15341, 291479, 11122225, 274687275]⟩,
     ⟨[1, 2, 2, 2, 1, 1], [551, 6647, 240787, 4449325]⟩,
     ⟨[1, 3, 1, 1, 1, 1], [85, 667, 12673, 146625]⟩]
  | 23, 31 =>
    [⟨[1, 2, 2, 2, 2, 1], [1, 5, 1173, 24909, 954845, 26484385]⟩,
     ⟨[1, 3, 1, 1, 2, 1], [3, 57, 8625, 2563005]⟩,
     ⟨[1, 3, 1, 2, 1, 1], [51, 125, 55955, 4756175]⟩,
     ⟨[1, 3, 2, 1, 1, 1], [15, 17, 23, 2875, 411825, 5757475]⟩,
     ⟨[1, 4, 1, 1, 1, 1], [155, 5865, 7125, 89125]⟩]
  | 23, 37 =>
    [⟨[1, 3, 2, 2, 1, 2], [57, 75, 12765, 442187, 18445425, 864475585]⟩,
     ⟨[1, 3, 2, 2, 2, 1], [115, 185, 289, 135375, 14018523, 2219599475]⟩,
     ⟨[1, 4, 1, 2, 2, 2], [23, 51, 69, 703, 94461, 7469375, 106791875, 3002987525]⟩,
     ⟨[1, 4, 2, 1, 2, 1], [27455, 35625, 928625, 43571085]⟩,
     ⟨[1, 4, 2, 2, 1, 1], [1, 5, 5415, 361675, 9041875, 299945875]⟩,
     ⟨[1, 6, 1, 3, 3, 1], [475, 1615, 788785, 201140175]⟩]
  | 23, 41 =>
    [⟨[1, 4, 2, 2, 2, 1], [123, 13225, 14375, 2239625, 43571085, 1379751025]⟩]
  | 23, 43 =>
    [⟨[1, 4, 3, 3, 3, 3],
       [15, 43, 51, 20577, 9940439, 15612972125, 13815836859875, 1084242849220625]⟩,
     ⟨[1, 4, 3, 3, 4, 2],
       [23, 69, 867, 45125, 1603083, 329421525, 114051842963, 7444860580695]⟩,
     ⟨[1, 4, 3, 4, 3, 2],
       [15, 23, 1805, 285821, 27252411, 6259008975, 425907355875, 213847205555625]⟩,
     ⟨[1, 4, 4, 3, 3, 2],
       [19, 51, 57, 6375, 583015, 65884305, 2373171763, 278746743845, 19288179324625,
        365436981180795]⟩,
     ⟨[1, 5, 2, 3, 3, 2],
       [25, 51, 645, 182505, 28103125, 3665182099, 782376121875, 50351835103125]⟩,
     ⟨[1, 5, 2, 4, 2, 3],
       [51, 215, 7429, 541875, 28103125, 9077309375, 1374443287125, 60769797196155]⟩,
     ⟨[1, 5, 3, 2, 2, 2], [255, 625, 20425, 2492625, 39491635375, 1131383842665]⟩,
     ⟨[1, 6, 2, 3, 2, 2], [17, 23, 25, 731, 108375, 10152859, 6616453125, 6126394496875]⟩,
     ⟨[1, 7, 2, 2, 4, 3],
       [15, 57, 69, 138675, 69646875, 3808112829, 1290586644055, 185404043984375]⟩]
  | _, _ => []

private def verified (p q : ℕ) : Bool :=
  let rows := witnesses p q
  (rows.all fun w => w.valid p q) &&
    check (rows.map fun w => number (w.factors p q)) 20
      [(3, 1)] [(5, 2), (17, 1), (19, 1), (p, 1), (q, 1)]

private theorem solve_support {n p q : ℕ} (hsize : n < 10 ^ 21) (ha : n.Abundant)
    (h3 : n.factorization 3 = 1) (h5 : 2 ≤ n.factorization 5)
    (hs : n.primeFactors.sort = support p q) (h : verified p q = true) :
    n.Pseudoperfect := by
  simp only [verified, Bool.and_eq_true] at h
  obtain ⟨hvalid, hsearch⟩ := h
  obtain ⟨hnum, hsum⟩ := products_of_sort ha.pos.ne' hs
  have hbases (m : ℕ) (hm : m ∈ (witnesses p q).map fun w => number (w.factors p q)) :
      m.Pseudoperfect := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
    exact w.sound (List.all_eq_true.mp hvalid w hw)
  have hprime (r : ℕ) (hr : r ∈ support p q) : r.Prime ∧ r ∣ n := by
    rw [← hs, Finset.mem_sort] at hr
    exact ⟨Nat.prime_of_mem_primeFactors hr, Nat.dvd_of_mem_primeFactors hr⟩
  refine check_sound _ hbases n.factorization 20 [(3, 1)]
    [(5, 2), (17, 1), (19, 1), (p, 1), (q, 1)] hsize ha ?_ ?_ ?_ hsearch
  · simpa only [support, number, assigned, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, h3, mul_one] using hnum
  · simpa only [support, divisorSum, assigned, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, h3, mul_one] using hsum
  · intro s hmem
    have hps : s.1 ∈ [5, 17, 19, p, q] := List.mem_map_of_mem (f := Prod.fst) hmem
    obtain ⟨hp, hd⟩ := hprime s.1 (List.mem_cons_of_mem _ hps)
    refine ⟨hp.two_le, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact h5
    all_goals exact hp.factorization_pos_of_dvd ha.pos.ne' hd

end OMA.OddWeirdSixSeventeen

open OMA.OddWeirdSixSeventeen in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H1_R1.H4 := by
  intro n hsize _ ha _ _ h3 h5 hs _
  rcases hs with hs | ⟨t, ht, hs⟩
  · exact solve_support (p := 29) (q := 31) hsize ha h3 h5 hs (by decide +kernel)
  · apply solve_support (p := 23) (q := t) hsize ha h3 h5 hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
