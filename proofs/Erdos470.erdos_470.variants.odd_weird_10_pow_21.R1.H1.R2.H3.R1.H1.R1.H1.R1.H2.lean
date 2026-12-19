import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
The first two primes after 11 have finitely many possible values by the abundancy bound.
The proper divisors formed from the first five prime powers furnish an interval of subset sums.
The largest prime is handled using the deficiencies of its proper subproducts.
-/

namespace OMA.OddWeirdSixWithEleven

open Finset ArithmeticFunction
open scoped BigOperators

/- The prime-power index bounds are those of the parent reduction. -/

private def powerIndex (p e : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e

private def ceiling (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem ceiling_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ ceiling p := by
  have h : (1 : ℚ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  unfold ceiling
  exact div_nonneg (by positivity) (sub_nonneg.mpr h)

private theorem ceiling_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    ceiling q ≤ ceiling p := by
  have ppos : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
  have qpos : (1 : ℚ) < q := by exact_mod_cast (by omega : 1 < q)
  have pq : (p : ℚ) ≤ q := by exact_mod_cast hpq
  rw [ceiling, ceiling, div_le_div_iff₀ (sub_pos.mpr qpos) (sub_pos.mpr ppos)]
  nlinarith only [pq]

private theorem powerIndex_le_ceiling {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    powerIndex p e ≤ ceiling p := by
  have ppos : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  have hone : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
  rw [powerIndex, ceiling, div_le_div_iff₀ (pow_pos ppos _) (sub_pos.mpr hone),
    geom_sum_mul, pow_succ]
  nlinarith

private theorem powerIndex_nonneg (p e : ℕ) : 0 ≤ powerIndex p e := by
  unfold powerIndex
  positivity

private theorem tailIndex_nonneg (n : ℕ) (ps : List ℕ) :
    0 ≤ (ps.map fun p => powerIndex p (n.factorization p)).prod := by
  refine List.prod_nonneg fun x hx => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  exact powerIndex_nonneg _ _

private theorem tailBound (n : ℕ) {bs ps : List ℕ}
    (h : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p) bs ps) :
    (ps.map fun p => powerIndex p (n.factorization p)).prod ≤ (bs.map ceiling).prod := by
  induction h with
  | nil => simp
  | @cons b p bs ps hb _ ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul
      ((powerIndex_le_ceiling (hb.1.trans hb.2) _).trans (ceiling_antitone hb.1 hb.2))
      ih (tailIndex_nonneg n ps) (ceiling_nonneg hb.1)

private theorem sortedIndex {n : ℕ} (hn : n ≠ 0) :
    n.abundancyIndex =
      ((n.primeFactors.sort).map fun p => powerIndex p (n.factorization p)).prod := by
  have castProduct : (n : ℚ) =
      ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using
      congrArg (fun a : ℕ => (a : ℚ)) (Nat.prod_primeFactors_pow_factorization hn)
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset,
    Nat.abundancyIndex, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [powerIndex, mul_one, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, Finset.prod_div_distrib]
  rw [← castProduct]

private abbrev PrimeGap (a b : ℕ) : Prop :=
  ∀ k : Fin b, a < k.val → ¬ k.val.Prime

private theorem primeGeOfGap {a b p : ℕ} (hp : p.Prime) (h : a < p)
    (hgap : PrimeGap a b) : b ≤ p := by
  by_contra! hlt
  exact hgap ⟨p, hlt⟩ h hp

private theorem oddGap {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) :
    p + 2 ≤ q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  omega

private theorem eqHead {p q : ℕ} {tail : List ℕ}
    (h : p ∈ q :: tail) (hle : p ≤ q) (hs : (q :: tail).Pairwise (· < ·)) :
    p = q := by
  rcases List.mem_cons.mp h with he | hmem
  · exact he
  · exact ((not_lt_of_ge hle) ((List.pairwise_cons.mp hs).1 p hmem)).elim

private theorem threeDvd {n : ℕ} (ha : n.Abundant) (h3 : n.factorization 3 = 1) :
    3 ∣ n := by
  simpa using (Nat.prime_three.pow_dvd_iff_le_factorization (k := 1) ha.pos.ne').mpr h3.ge

private theorem support {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (hc : n.primeFactors.card = 6) (h3 : n.factorization 3 = 1)
    (h5 : 5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 : 11 ∣ n) :
    ∃ a b c, n.primeFactors.sort = [3, 5, 11, a, b, c] ∧
      a.Prime ∧ b.Prime ∧ c.Prime ∧ 13 ≤ a ∧ a < b ∧ b + 2 ≤ c := by
  have hlen : n.primeFactors.sort.length = 6 := by simpa using hc
  obtain ⟨x, xs, hx, hxlen⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨y, ys, hy, hylen⟩ := List.length_eq_succ_iff.mp hxlen
  obtain ⟨z, a, b, c, hz⟩ := List.length_eq_four.mp hylen
  have hs : n.primeFactors.sort = [x, y, z, a, b, c] := by
    rw [← hx, ← hy, hz]
  have facts {p : ℕ} (hp : p ∈ [x, y, z, a, b, c]) : p.Prime ∧ p ∣ n ∧ Odd p := by
    have hm : p ∈ n.primeFactors := by simpa only [← hs, Finset.mem_sort] using hp
    have hd := Nat.dvd_of_mem_primeFactors hm
    exact ⟨Nat.prime_of_mem_primeFactors hm, hd, ho.of_dvd_nat hd⟩
  have inSort {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ [x, y, z, a, b, c] := by
    rw [← hs, Finset.mem_sort]
    exact Nat.mem_primeFactors.mpr ⟨hp, hd, ha.pos.ne'⟩
  have order := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  rw [hs] at order
  have hx3 : 3 ≤ x := by
    have hp := facts (p := x) (by simp)
    obtain ⟨i, hi⟩ := hp.2.2
    have := hp.1.two_le
    omega
  have hxe : x = 3 := (eqHead (inSort Nat.prime_three (threeDvd ha h3)) hx3 order).symm
  subst x
  have hy5 := oddGap (by decide : Odd 3) (facts (p := y) (by simp)).2.2
    ((List.pairwise_cons.mp order).1 y (by simp))
  have hyMem : 5 ∈ [y, z, a, b, c] := by
    simpa using inSort (by decide : Nat.Prime 5) h5
  have order := (List.pairwise_cons.mp order).2
  have hye : y = 5 := (eqHead hyMem hy5 order).symm
  subst y
  have hz7 := oddGap (by decide : Odd 5) (facts (p := z) (by simp)).2.2
    ((List.pairwise_cons.mp order).1 z (by simp))
  have hz11 : 11 ≤ z := by
    have hzFacts := facts (p := z) (by simp)
    have hzNe : z ≠ 7 := fun h => h7 (h ▸ hzFacts.2.1)
    exact primeGeOfGap hzFacts.1 (show 7 < z by omega) (by decide : PrimeGap 7 11)
  have hzMem : 11 ∈ [z, a, b, c] := by
    simpa using inSort (by decide : Nat.Prime 11) h11
  have order := (List.pairwise_cons.mp order).2
  have hze : z = 11 := (eqHead hzMem hz11 order).symm
  subst z
  have fa := facts (p := a) (by simp)
  have fb := facts (p := b) (by simp)
  have fc := facts (p := c) (by simp)
  refine ⟨a, b, c, hs, fa.1, fb.1, fc.1, ?_, ?_, ?_⟩
  · exact oddGap (by decide : Odd 11) fa.2.2 ((List.pairwise_cons.mp order).1 a (by simp))
  · exact (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).1 b (by simp)
  · exact oddGap fb.2.2 fc.2.2
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).2).1 c
        (by simp))

private theorem exceeds {n a b c x y z : ℕ} (ha : n.Abundant) (h3 : n.factorization 3 = 1)
    (hs : n.primeFactors.sort = [3, 5, 11, a, b, c])
    (hx : 2 ≤ x ∧ x ≤ a) (hy : 2 ≤ y ∧ y ≤ b) (hz : 2 ≤ z ∧ z ≤ c) :
    2 < (11 / 6 : ℚ) * (ceiling x * (ceiling y * ceiling z)) := by
  have h := tailBound n (bs := [5, 11, x, y, z]) (ps := [5, 11, a, b, c])
    (.cons (by decide) (.cons (by decide) (.cons hx (.cons hy (.cons hz .nil)))))
  have hfirst : powerIndex 3 (n.factorization 3) = 4 / 3 := by
    norm_num [h3, powerIndex, Finset.sum_range_succ]
  have hi := Nat.abundant_iff_two_lt_abundancyIndex.mp ha
  rw [sortedIndex ha.pos.ne', hs] at hi
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hfirst] at h hi
  refine hi.trans_le ((mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℚ) ≤ 4 / 3)).trans_eq ?_)
  norm_num [show ceiling 5 = 5 / 4 by norm_num [ceiling],
    show ceiling 11 = 11 / 10 by norm_num [ceiling]]
  ring

private def admissible (a b : ℕ) : Prop :=
  12 * (a - 1) * (b - 1) * (b + 1) < 11 * a * b * (b + 2)

private instance (a b : ℕ) : Decidable (admissible a b) :=
  inferInstanceAs (Decidable (_ < _ : Prop))

private theorem admissible_of_exceeds {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : 2 < (11 / 6 : ℚ) * (ceiling a * (ceiling b * ceiling (b + 2)))) : admissible a b := by
  have ha' : (1 : ℚ) < a := by exact_mod_cast (show 1 < a by omega)
  have hb' : (1 : ℚ) < b := by exact_mod_cast (show 1 < b by omega)
  have hd : (0 : ℚ) < 6 * ((a : ℚ) - 1) * ((b : ℚ) - 1) * ((b : ℚ) + 1) := by positivity
  have he : (11 / 6 : ℚ) * (ceiling a * (ceiling b * ceiling (b + 2))) =
      (11 * (a : ℚ) * b * ((b : ℚ) + 2)) /
        (6 * ((a : ℚ) - 1) * ((b : ℚ) - 1) * ((b : ℚ) + 1)) := by
    unfold ceiling
    push_cast
    rw [show (b : ℚ) + 2 - 1 = (b : ℚ) + 1 by ring]
    simp only [div_mul_div_comm]
    congr 1 <;> ring
  rw [he, lt_div_iff₀ hd] at h
  unfold admissible
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  exact_mod_cast (show (12 : ℚ) * ((a : ℚ) - 1) * ((b : ℚ) - 1) * ((b : ℚ) + 1) <
      11 * (a : ℚ) * b * ((b : ℚ) + 2) by linarith only [h])

private def pairs : List (ℕ × ℕ) :=
  ((List.range 37).filter fun a => decide (13 ≤ a ∧ a.Prime)).flatMap fun a =>
    ((List.range 289).filter fun b => decide (a < b ∧ b.Prime ∧ admissible a b)).map
      fun b => (a, b)

private theorem mem_pairs {n a b c : ℕ} (ha : n.Abundant) (h3 : n.factorization 3 = 1)
    (hs : n.primeFactors.sort = [3, 5, 11, a, b, c]) (hpa : a.Prime) (hpb : b.Prime)
    (h13 : 13 ≤ a) (hab : a < b) (hbc : b + 2 ≤ c) : (a, b) ∈ pairs := by
  have h37 : a < 37 := by
    by_contra! h
    have hx := exceeds ha h3 hs (x := 37) (y := 37) (z := 37)
      ⟨by decide, h⟩ ⟨by decide, by omega⟩ ⟨by decide, by omega⟩
    norm_num [ceiling] at hx
  have h289 : b < 289 := by
    by_contra! h
    have hx := exceeds ha h3 hs (x := 13) (y := 289) (z := 289)
      ⟨by decide, h13⟩ ⟨by decide, h⟩ ⟨by decide, by omega⟩
    norm_num [ceiling] at hx
  have hx := exceeds ha h3 hs (x := a) (y := b) (z := b + 2)
    ⟨by omega, le_rfl⟩ ⟨by omega, le_rfl⟩ ⟨by omega, hbc⟩
  have had := admissible_of_exceeds (by omega) (by omega) hx
  exact List.mem_flatMap.mpr ⟨a,
    List.mem_filter.mpr ⟨List.mem_range.mpr h37, decide_eq_true ⟨h13, hpa⟩⟩,
    List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_range.mpr h289,
      decide_eq_true ⟨hab, hpb, had⟩⟩, rfl⟩⟩

private theorem primeProduct {n : ℕ} (hn : n ≠ 0) {ps : List ℕ}
    (hs : n.primeFactors.sort = ps) : (ps.map fun p => p ^ n.factorization p).prod = n := by
  subst ps
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

private abbrev limit : ℕ := 10 ^ 21

/- The geometric-sum and exponent-box arguments use the same bounds as the merged
   Erdős 470 proof for the seven-prime case R1.H1.R2.H3.R1.H2.R1.H4. -/

private theorem sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

private def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

private theorem powSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    powSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [powSum]
  | succ e ih => rw [powSum, ih, sigma_prime_pow_succ hp]

private theorem powSum_mul_pred {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    powSum p e * (p - 1) + 1 = p ^ (e + 1) := by
  have hsub : p - 1 + 1 = p := by omega
  induction e with
  | zero => simpa [powSum] using hsub
  | succ e ih =>
    calc
      powSum p (e + 1) * (p - 1) + 1 = (powSum p e * (p - 1) + 1) * p := by
        rw [powSum, add_mul, one_mul, add_assoc, hsub]
        ring
      _ = p ^ (e + 1 + 1) := by rw [ih]; exact (pow_succ p (e + 1)).symm

private theorem powSum_ceiling {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    powSum p e * (b - 1) ≤ p ^ e * b := by
  have hp := hb.trans hbp
  have hps : powSum p e * (p - 1) ≤ p ^ e * p := by
    have h := powSum_mul_pred hp e
    rw [pow_succ] at h
    omega
  have hrat : p * (b - 1) ≤ b * (p - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_one, mul_one, Nat.mul_comm p b]
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p - 1 by omega)
  calc powSum p e * (b - 1) * (p - 1)
      = (powSum p e * (p - 1)) * (b - 1) := by ring
    _ ≤ (p ^ e * p) * (b - 1) := Nat.mul_le_mul_right _ hps
    _ = p ^ e * (p * (b - 1)) := by ring
    _ ≤ p ^ e * (b * (p - 1)) := Nat.mul_le_mul_left _ hrat
    _ = p ^ e * b * (p - 1) := by ring

private theorem sigma_coprime_pow {m p : ℕ} (hp : p.Prime) (hc : m.Coprime p) (e : ℕ) :
    sigma 1 (m * p ^ e) = sigma 1 m * powSum p e := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right e), powSum_eq_sigma hp]

private theorem priorDeficient {m p e k : ℕ} (hm : 0 < m) (hp : p.Prime) (hk : k < e)
    (hprim : ∀ d ∈ (m * p ^ e).properDivisors, d.Deficient) :
    sigma 1 (m * p ^ k) < 2 * (m * p ^ k) := by
  have hmem : m * p ^ k ∈ (m * p ^ e).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left m (pow_dvd_pow p hk.le),
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp.one_lt hk) hm⟩
  have hd := hprim _ hmem
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m * p ^ k)
  unfold Nat.Deficient at hd
  rw [sigma_one_apply]
  omega

private theorem prefixBound {m p e b : ℕ} (hp : p.Prime) (hcop : m.Coprime p)
    (hb : 2 ≤ b) (hbp : b ≤ p) (ha : (m * p ^ e).Abundant) :
    2 * m * (b - 1) < sigma 1 m * b := by
  have h := Nat.abundant_iff_sum_divisors.mp ha
  rw [← sigma_one_apply, sigma_coprime_pow hp hcop] at h
  apply Nat.lt_of_mul_lt_mul_right (a := p ^ e)
  calc
    2 * m * (b - 1) * p ^ e = 2 * (m * p ^ e) * (b - 1) := by ring
    _ < (sigma 1 m * powSum p e) * (b - 1) := Nat.mul_lt_mul_of_pos_right h (by omega)
    _ = sigma 1 m * (powSum p e * (b - 1)) := by ring
    _ ≤ sigma 1 m * (p ^ e * b) := Nat.mul_le_mul_left _ (powSum_ceiling hb hbp e)
    _ = sigma 1 m * b * p ^ e := by ring

private theorem deficitBound {m p e : ℕ} (hp : p.Prime) (hcop : m.Coprime p)
    (ha : (m * p ^ e).Abundant) (hs : sigma 1 m ≤ 2 * m) :
    (2 * m - sigma 1 m) * p < 2 * m := by
  have h := prefixBound (e := e) hp hcop hp.two_le le_rfl ha
  have hpred : p - 1 + 1 = p := by have := hp.two_le; omega
  have hsm := Nat.sub_add_cancel hs
  nlinarith only [h, congrArg ((2 * m) * ·) hpred, congrArg (· * p) hsm]

private def exceptions (a : ℕ) : List ℕ := if a < 23 then [2, 10] else [2, 10, 22]

private theorem exceptions_lt {a x : ℕ} (h : x ∈ exceptions a) : x < 30 := by
  unfold exceptions at h
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;> omega

private def checkLast (m s p : ℕ) (bad : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, k =>
    let n := m * p ^ k
    let sum := s * powSum p k
    if limit ≤ n then true
    else if 2 * n ≤ sum then decide (sum - 2 * n ∉ bad)
    else checkLast m s p bad fuel (k + 1)

private theorem checkLast_sound {m s p e : ℕ} {bad : List ℕ}
    (hp : 0 < p) (hn : m * p ^ e < limit) (ha : 2 * (m * p ^ e) < s * powSum p e)
    (hprev : ∀ k < e, s * powSum p k < 2 * (m * p ^ k)) :
    ∀ {fuel k}, k ≤ e → checkLast m s p bad fuel k = true →
      s * powSum p e - 2 * (m * p ^ e) ∉ bad := by
  intro fuel
  induction fuel with
  | zero => simp [checkLast]
  | succ fuel ih =>
    intro k hk hcheck
    have hsize := (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp hk)).trans_lt hn
    rw [checkLast, if_neg (not_le_of_gt hsize)] at hcheck
    rcases lt_or_eq_of_le hk with hlt | rfl
    · rw [if_neg (not_le_of_gt (hprev k hlt))] at hcheck
      exact ih (by omega) hcheck
    · rw [if_pos ha.le, decide_eq_true_eq] at hcheck
      exact hcheck

/- With prefix `m` and deficit `d`, an exponent-one excess is `s - d * p`.
   For higher exponents, deficiency at exponent one and abundance at the final exponent give
   `s < d * p < s + d`, making `p = s / d + 1` the only candidate. -/
private def checkFixed (m s lower a : ℕ) : Bool :=
  let d := 2 * m - s
  let q := (s - 1) / d
  let r := s / d + 1
  let bad := exceptions a
  decide (30 ≤ d) &&
    (decide (s - d * q ∉ bad) || decide (q < lower) || decide (limit ≤ m * q)) &&
    (decide (r < lower) || decide (limit ≤ m * r ^ 2) || checkLast m s r bad 20 2)

private theorem checkFixed_sound {m p e lower a : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hcop : m.Coprime p) (he : 0 < e) (hlo : lower ≤ p)
    (hn : m * p ^ e < limit) (ha : (m * p ^ e).Abundant)
    (hprim : ∀ t ∈ (m * p ^ e).properDivisors, t.Deficient)
    (hcheck : checkFixed m (sigma 1 m) lower a = true) :
    30 ≤ 2 * m - sigma 1 m ∧ sigma 1 (m * p ^ e) - 2 * (m * p ^ e) ∉ exceptions a := by
  set s := sigma 1 m
  set d := 2 * m - s
  have hprev (k : ℕ) (hk : k < e) : s * powSum p k < 2 * (m * p ^ k) := by
    rw [← sigma_coprime_pow hp hcop]
    exact priorDeficient hm hp hk hprim
  have hdef : s < 2 * m := by simpa [powSum] using hprev 0 he
  have hds : d + s = 2 * m := Nat.sub_add_cancel hdef.le
  have hdp : d * p < 2 * m := deficitBound hp hcop ha hdef.le
  have hab := Nat.abundant_iff_sum_divisors.mp ha
  rw [← sigma_one_apply, sigma_coprime_pow hp hcop] at hab
  rw [sigma_coprime_pow hp hcop]
  simp only [checkFixed, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hd, hq⟩, hr⟩ := hcheck
  change 30 ≤ d at hd
  refine ⟨hd, ?_⟩
  have hdpos : 0 < d := by omega
  have hlinear : s * powSum p 1 + d * p = 2 * (m * p ^ 1) + s := by
    simp only [pow_one, powSum, one_mul]
    nlinarith only [congrArg (· * p) hds]
  by_cases h : e = 1
  · subst e
    change 2 * (m * p ^ 1) < s * powSum p 1 at hab
    have hpds : d * p < s := by omega
    have hex : s * powSum p 1 - 2 * (m * p ^ 1) = s - d * p := by omega
    rw [hex]
    intro hbad
    set q := (s - 1) / d
    have hpq : p ≤ q := (Nat.le_div_iff_mul_le hdpos).mpr (by rw [mul_comm]; omega)
    have heq : p = q := by
      by_contra! hne
      have h1 : q * d ≤ s - 1 := Nat.div_mul_le_self (s - 1) d
      have h2 := Nat.mul_le_mul_right d (show p + 1 ≤ q by omega)
      rw [add_mul, one_mul, mul_comm p d] at h2
      have := exceptions_lt hbad
      omega
    change ((s - d * q ∉ exceptions a ∨ q < lower) ∨ limit ≤ m * q) at hq
    rw [← heq] at hq
    rcases hq with (ha | hb) | hc
    · exact ha hbad
    · omega
    · rw [pow_one] at hn; omega
  · have he2 : 2 ≤ e := by omega
    have hdef1 := hprev 1 (by omega)
    have hlt : s < d * p := by omega
    set r := s / d + 1
    have hre : r = p := by
      have hlo' : s / d < p := (Nat.div_lt_iff_lt_mul hdpos).mpr (by simpa [mul_comm] using hlt)
      have hhi : p - 1 ≤ s / d := (Nat.le_div_iff_mul_le hdpos).mpr (by
        have hp1 : p - 1 + 1 = p := by have := hp.pos; omega
        have hmul := congrArg (d * ·) hp1
        rw [mul_add, mul_one] at hmul
        rw [mul_comm]
        omega)
      omega
    change ((r < lower ∨ limit ≤ m * r ^ 2) ∨ checkLast m s r (exceptions a) 20 2 = true) at hr
    rw [hre] at hr
    rcases hr with (hsmall | hlarge) | hok
    · omega
    · have hsize := Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos he2)
      omega
    · exact checkLast_sound hp.pos hn hab hprev he2 hok

private def boxMinN : List (ℕ × ℕ × Bool) → ℕ
  | [] => 1
  | (p, e, _) :: rest => p ^ e * boxMinN rest

private def boxMinSig : List (ℕ × ℕ × Bool) → ℕ
  | [] => 1
  | (p, e, _) :: rest => powSum p e * boxMinSig rest

private def boxUbNum : List (ℕ × ℕ × Bool) → ℕ
  | [] => 1
  | (p, e, fx) :: rest => (if fx then powSum p e else p) * boxUbNum rest

private def boxUbDen : List (ℕ × ℕ × Bool) → ℕ
  | [] => 1
  | (p, e, fx) :: rest => (if fx then p ^ e else p - 1) * boxUbDen rest

private def setSlot : List (ℕ × ℕ × Bool) → ℕ → (ℕ × ℕ × Bool) → List (ℕ × ℕ × Bool)
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: setSlot xs i v

private def findSmallestUnfixed : ℕ → List (ℕ × ℕ × Bool) → Option (ℕ × ℕ)
  | _, [] => none
  | idx, (p, e, fx) :: rest =>
    let tail := findSmallestUnfixed (idx + 1) rest
    if fx then tail
    else
      let w := p ^ e
      match tail with
      | none => some (idx, w)
      | some (j, wj) => if w ≤ wj then some (idx, w) else some (j, wj)

private def BoxFits (f : ℕ → ℕ) (slots : List (ℕ × ℕ × Bool)) : Prop :=
  ∀ s ∈ slots, s.2.1 ≤ f s.1 ∧ (s.2.2 = true → f s.1 = s.2.1)

private lemma box_props (f : ℕ → ℕ) :
    ∀ {slots : List (ℕ × ℕ × Bool)},
      slots.Pairwise (fun a b => a.1 < b.1) →
      (∀ s ∈ slots, s.1.Prime) →
      BoxFits f slots →
      let N := (slots.map fun s => s.1 ^ f s.1).prod
      let S := (slots.map fun s => sigma 1 (s.1 ^ f s.1)).prod
      boxMinN slots ∣ N ∧
      sigma 1 (boxMinN slots) = boxMinSig slots ∧
      S * boxUbDen slots ≤ N * boxUbNum slots
  | [], _, _, _ => by simp [boxMinN, boxMinSig, boxUbNum, boxUbDen, sigma_one_apply]
  | (p, e, fx) :: rest, hpw, hpr, hfits => by
    obtain ⟨hhead, hpw'⟩ := List.pairwise_cons.mp hpw
    have hp : p.Prime := hpr (p, e, fx) (by simp)
    have hpr' : ∀ s ∈ rest, s.1.Prime := fun s hs => hpr s (by simp [hs])
    have hfit0 := hfits (p, e, fx) (by simp)
    have hfits' : BoxFits f rest := fun s hs => hfits s (by simp [hs])
    obtain ⟨hdvd, hsig, hub⟩ := box_props f hpw' hpr' hfits'
    have hcop_min : Nat.Coprime (p ^ e) (boxMinN rest) := by
      have hcop_aux : ∀ {l : List (ℕ × ℕ × Bool)},
          (∀ s ∈ l, p < s.1 ∧ s.1.Prime) → Nat.Coprime (p ^ e) (boxMinN l) := by
        intro l hl
        induction l with
        | nil => simp [boxMinN]
        | cons s ls ih =>
          rcases s with ⟨q, eq, fx'⟩
          have hq := hl (q, eq, fx') (by simp)
          simp only [boxMinN]
          exact Nat.Coprime.mul_right
            (((Nat.coprime_primes hp hq.2).mpr hq.1.ne).pow _ _)
            (ih fun x hx => hl x (by simp [hx]))
      exact hcop_aux fun s hs => ⟨hhead s hs, hpr' s hs⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [boxMinN, List.map_cons, List.prod_cons]
      exact Nat.mul_dvd_mul (pow_dvd_pow p hfit0.1) hdvd
    · simp only [boxMinN, boxMinSig]
      rw [isMultiplicative_sigma.map_mul_of_coprime hcop_min, hsig, powSum_eq_sigma hp]
    · simp only [List.map_cons, List.prod_cons, boxUbNum, boxUbDen]
      have hstep : sigma 1 (p ^ f p) * (if fx then p ^ e else p - 1) ≤
          p ^ f p * (if fx then powSum p e else p) := by
        cases fx with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← powSum_eq_sigma hp]
          exact (powSum_ceiling hp.two_le le_rfl (f p))
        | true =>
          simp only [↓reduceIte]
          rw [hfit0.2 rfl, powSum_eq_sigma hp]
          exact le_of_eq (mul_comm _ _)
      calc sigma 1 (p ^ f p) * (rest.map fun s => sigma 1 (s.1 ^ f s.1)).prod *
            ((if fx then p ^ e else p - 1) * boxUbDen rest)
          = (sigma 1 (p ^ f p) * (if fx then p ^ e else p - 1)) *
            ((rest.map fun s => sigma 1 (s.1 ^ f s.1)).prod * boxUbDen rest) := by ring
        _ ≤ (p ^ f p * (if fx then powSum p e else p)) *
            ((rest.map fun s => s.1 ^ f s.1).prod * boxUbNum rest) :=
            Nat.mul_le_mul hstep hub
        _ = p ^ f p * (rest.map fun s => s.1 ^ f s.1).prod *
            ((if fx then powSum p e else p) * boxUbNum rest) := by ring

private lemma setSlot_split (f : ℕ → ℕ) :
    ∀ {slots : List (ℕ × ℕ × Bool)} {i p e : ℕ},
      slots[i]? = some (p, e, false) →
      slots.Pairwise (fun a b => a.1 < b.1) →
      (∀ s ∈ slots, s.1.Prime) →
      BoxFits f slots →
      (setSlot slots i (p, e, true)).Pairwise (fun a b => a.1 < b.1) ∧
      (∀ s ∈ setSlot slots i (p, e, true), s.1.Prime) ∧
      (setSlot slots i (p, e + 1, false)).Pairwise (fun a b => a.1 < b.1) ∧
      (∀ s ∈ setSlot slots i (p, e + 1, false), s.1.Prime) ∧
      (setSlot slots i (p, e, true)).map Prod.fst = slots.map Prod.fst ∧
      (setSlot slots i (p, e + 1, false)).map Prod.fst = slots.map Prod.fst ∧
      (BoxFits f (setSlot slots i (p, e, true)) ∨ BoxFits f (setSlot slots i (p, e + 1, false)))
  | [], _, _, _, hget, _, _, _ => by simp at hget
  | x :: xs, 0, p, e, hget, hpw, hpr, hfits => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    obtain ⟨hhead, hpw'⟩ := List.pairwise_cons.mp hpw
    have hp : p.Prime := hpr (p, e, false) (by simp)
    have hpr' : ∀ s ∈ xs, s.1.Prime := fun s hs => hpr s (by simp [hs])
    have hfit0 := hfits (p, e, false) (by simp)
    have hfits' : BoxFits f xs := fun s hs => hfits s (by simp [hs])
    refine ⟨List.pairwise_cons.mpr ⟨hhead, hpw'⟩, ?_, List.pairwise_cons.mpr ⟨hhead, hpw'⟩, ?_,
      rfl, rfl, ?_⟩
    · intro s hs; rcases List.mem_cons.mp hs with rfl | hs; exact hp; exact hpr' s hs
    · intro s hs; rcases List.mem_cons.mp hs with rfl | hs; exact hp; exact hpr' s hs
    · by_cases heq : f p = e
      · left; intro s hs; rcases List.mem_cons.mp hs with rfl | hs
        · dsimp only at hfit0 ⊢; exact ⟨hfit0.1, fun _ => heq⟩
        · exact hfits' s hs
      · right; intro s hs; rcases List.mem_cons.mp hs with rfl | hs
        · dsimp only at hfit0 ⊢; exact ⟨by omega, by simp⟩
        · exact hfits' s hs
  | x :: xs, i + 1, p, e, hget, hpw, hpr, hfits => by
    simp only [List.getElem?_cons_succ] at hget
    obtain ⟨hhead, hpw'⟩ := List.pairwise_cons.mp hpw
    have hx_pr : x.1.Prime := hpr x (by simp)
    have hpr' : ∀ s ∈ xs, s.1.Prime := fun s hs => hpr s (by simp [hs])
    have hfitx := hfits x (by simp)
    have hfits' : BoxFits f xs := fun s hs => hfits s (by simp [hs])
    obtain ⟨hpw1, hpr1, hpw2, hpr2, hmap1, hmap2, hdisj⟩ :=
      setSlot_split f hget hpw' hpr' hfits'
    have hhead_of_map : ∀ {l : List (ℕ × ℕ × Bool)}, l.map Prod.fst = xs.map Prod.fst →
        ∀ s ∈ l, x.1 < s.1 := by
      intro l hl s hs
      have hmem : s.1 ∈ xs.map Prod.fst := hl ▸ List.mem_map_of_mem hs
      obtain ⟨y, hy, hy1⟩ := List.mem_map.mp hmem
      rw [← hy1]; exact hhead y hy
    refine ⟨List.pairwise_cons.mpr ⟨hhead_of_map hmap1, hpw1⟩, ?_,
      List.pairwise_cons.mpr ⟨hhead_of_map hmap2, hpw2⟩, ?_,
      by simp [setSlot, hmap1], by simp [setSlot, hmap2], ?_⟩
    · intro s hs; rcases List.mem_cons.mp hs with rfl | hs; exact hx_pr; exact hpr1 s hs
    · intro s hs; rcases List.mem_cons.mp hs with rfl | hs; exact hx_pr; exact hpr2 s hs
    · rcases hdisj with h1 | h2
      · left; intro s hs; rcases List.mem_cons.mp hs with rfl | hs; exact hfitx; exact h1 s hs
      · right; intro s hs; rcases List.mem_cons.mp hs with rfl | hs; exact hfitx; exact h2 s hs

private lemma boxUbDen_pos : ∀ {slots : List (ℕ × ℕ × Bool)},
    (∀ s ∈ slots, s.1.Prime) → 0 < boxUbDen slots
  | [], _ => by simp [boxUbDen]
  | (p, e, fx) :: rest, hpr => by
    have hp := hpr (p, e, fx) (by simp)
    simp only [boxUbDen]
    refine Nat.mul_pos ?_ (boxUbDen_pos fun x hx => hpr x (by simp [hx]))
    cases fx
    · have := hp.two_le; simp; omega
    · simp; exact pow_pos hp.pos e

private def frozenSigma : List (ℕ × ℕ × Bool) → ℕ
  | [] => 1
  | (p, k, fixed) :: xs => (if fixed then powSum p k else 1) * frozenSigma xs

private theorem frozenSigma_dvd {f : ℕ → ℕ} {slots : List (ℕ × ℕ × Bool)}
    (hpr : ∀ s ∈ slots, s.1.Prime) (hf : BoxFits f slots) :
    frozenSigma slots ∣ (slots.map fun s => sigma 1 (s.1 ^ f s.1)).prod := by
  induction slots with
  | nil => simp [frozenSigma]
  | cons s xs ih =>
    obtain ⟨p, k, fixed⟩ := s
    have hp := hpr (p, k, fixed) (by simp)
    have he := (hf (p, k, fixed) (by simp)).2
    simp only [frozenSigma, List.map_cons, List.prod_cons]
    apply Nat.mul_dvd_mul _ (ih (fun s hs => hpr s (List.mem_cons_of_mem _ hs))
      (fun s hs => hf s (List.mem_cons_of_mem _ hs)))
    cases fixed
    · exact one_dvd _
    · simp [he rfl, powSum_eq_sigma hp]

private def excludesByGcd (g a : ℕ) : Bool :=
  decide (6 ≤ g) && (exceptions a).all fun x => decide (x % g ≠ 0)

private def findGcdSplit (a m s : ℕ) : ℕ → List (ℕ × ℕ × Bool) → Option ℕ
  | _, [] => none
  | i, (p, k, fixed) :: xs =>
    if !fixed && excludesByGcd (Nat.gcd (s * powSum p k) m) a then some i
    else findGcdSplit a m s (i + 1) xs

/- Fixing an exponent can force a common divisor of the prefix deficit and the full excess. -/
private def pickSlot (a : ℕ) (slots : List (ℕ × ℕ × Bool)) : Option ℕ :=
  match findGcdSplit a (2 * boxMinN slots) (frozenSigma slots) 0 slots with
  | some i => some i
  | none => (findSmallestUnfixed 0 slots).map Prod.fst

private def checkBox (a lower : ℕ) : ℕ → List (ℕ × ℕ × Bool) → Bool
  | 0, _ => false
  | fuel + 1, slots =>
    let minN := boxMinN slots
    let minS := boxMinSig slots
    if excludesByGcd (Nat.gcd (frozenSigma slots) (2 * minN)) a then true
    else if decide (limit ≤ minN * lower) || decide (2 * minN ≤ minS) then true
    else if lower * boxUbNum slots ≤ 2 * (lower - 1) * boxUbDen slots then true
    else if slots.all (fun s => s.2.2) then checkFixed minN minS lower a
    else
      match pickSlot a slots with
      | none => false
      | some i =>
        match slots[i]? with
        | some (p, k, false) =>
          checkBox a lower fuel (setSlot slots i (p, k, true)) &&
          checkBox a lower fuel (setSlot slots i (p, k + 1, false))
        | _ => false

private theorem box_exact {f : ℕ → ℕ} {slots : List (ℕ × ℕ × Bool)}
    (hf : BoxFits f slots) (hall : slots.all (fun s => s.2.2) = true) :
    boxMinN slots = (slots.map fun s => s.1 ^ f s.1).prod := by
  induction slots with
  | nil => rfl
  | cons s slots ih =>
    obtain ⟨p, k, fx⟩ := s
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have he := (hf (p, k, fx) (by simp)).2 hall.1
    simp only [boxMinN, List.map_cons, List.prod_cons, he]
    rw [ih (fun s hs => hf s (List.mem_cons_of_mem _ hs)) hall.2]

private theorem checkBox_sound {m p e a lower : ℕ} {f : ℕ → ℕ}
    (hm : 0 < m) (hp : p.Prime) (hcop : m.Coprime p) (he : 0 < e)
    (hlo : 2 ≤ lower) (hlop : lower ≤ p)
    (hn : m * p ^ e < limit) (ha : (m * p ^ e).Abundant)
    (hprim : ∀ t ∈ (m * p ^ e).properDivisors, t.Deficient) :
    ∀ {fuel slots}, checkBox a lower fuel slots = true →
      slots.Pairwise (fun a b => a.1 < b.1) →
      (∀ s ∈ slots, s.1.Prime) → BoxFits f slots →
      (slots.map fun s => s.1 ^ f s.1).prod = m →
      (slots.map fun s => sigma 1 (s.1 ^ f s.1)).prod = sigma 1 m →
      6 ≤ 2 * m - sigma 1 m ∧ sigma 1 (m * p ^ e) - 2 * (m * p ^ e) ∉ exceptions a
  | 0, _, hcheck, _, _, _, _, _ => by simp [checkBox] at hcheck
  | fuel + 1, slots, hcheck, hpw, hpr, hf, hN, hS => by
    obtain ⟨hdvd, hsigma, hub⟩ := box_props f hpw hpr hf
    rw [hN] at hdvd hub
    rw [hS] at hub
    have hmin := Nat.le_of_dvd hm hdvd
    have hpow : p ≤ p ^ e := le_self_pow₀ hp.pos (by omega)
    have hmproper : m < m * p ^ e := lt_mul_of_one_lt_right hm (hp.one_lt.trans_le hpow)
    rw [checkBox] at hcheck
    split_ifs at hcheck with hdiv hprune hbound hfrozen
    · let g := Nat.gcd (frozenSigma slots) (2 * boxMinN slots)
      change excludesByGcd g a = true at hdiv
      simp only [excludesByGcd, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hdiv
      have hg0 : g ∣ frozenSigma slots := Nat.gcd_dvd_left _ _
      have hg1 : g ∣ 2 * boxMinN slots := Nat.gcd_dvd_right _ _
      have hs : frozenSigma slots ∣ sigma 1 m := hS ▸ frozenSigma_dvd hpr hf
      have hgd := hg0.trans hs
      have hgn := hg1.trans (Nat.mul_dvd_mul_left 2 hdvd)
      have hd : sigma 1 m < 2 * m := by simpa using priorDeficient hm hp he hprim
      have hgD := Nat.dvd_sub hgn hgd
      refine ⟨hdiv.1.trans (Nat.le_of_dvd (by omega) hgD), ?_⟩
      intro hbad
      have hgS : g ∣ sigma 1 (m * p ^ e) := by
        rw [sigma_coprime_pow hp hcop]
        exact hgd.trans (dvd_mul_right _ _)
      have hgN : g ∣ 2 * (m * p ^ e) := by
        rw [← mul_assoc]
        exact hgn.trans (dvd_mul_right _ _)
      exact hdiv.2 _ hbad (Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hgS hgN))
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hprune
      rcases hprune with hlarge | habundant
      · have : boxMinN slots * lower ≤ m * p ^ e := Nat.mul_le_mul hmin (hlop.trans hpow)
        omega
      · have hd := hprim _ (Nat.mem_properDivisors.mpr
          ⟨hdvd.trans (dvd_mul_right m _), hmin.trans_lt hmproper⟩)
        unfold Nat.Deficient at hd
        have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := boxMinN slots)
        rw [← sigma_one_apply, hsigma] at hs
        omega
    · have hpref := prefixBound hp hcop hlo hlop ha
      have h1 := Nat.mul_lt_mul_of_pos_right hpref (boxUbDen_pos hpr)
      have h2 := Nat.mul_le_mul_right lower hub
      have h3 := Nat.mul_le_mul_left m hbound
      linarith only [h1, h2, h3]
    · have hex := (box_exact hf hfrozen).trans hN
      rw [← hsigma, hex] at hcheck
      obtain ⟨hd, hbad⟩ := checkFixed_sound hm hp hcop he hlop hn ha hprim hcheck
      exact ⟨by omega, hbad⟩
    · cases hfind : pickSlot a slots with
      | none => simp [hfind] at hcheck
      | some i =>
        simp only [hfind] at hcheck
        cases hget : slots[i]? with
        | none => simp [hget] at hcheck
        | some s =>
          obtain ⟨q, k, fx⟩ := s
          cases fx with
          | true => simp [hget] at hcheck
          | false =>
            simp only [hget, Bool.and_eq_true] at hcheck
            obtain ⟨hpw1, hpr1, hpw2, hpr2, hm1, hm2, hsplit⟩ := setSlot_split f hget hpw hpr hf
            have prod_congr {l : List (ℕ × ℕ × Bool)} (g : ℕ → ℕ)
                (hl : l.map Prod.fst = slots.map Prod.fst) :
                (l.map fun s => g s.1).prod = (slots.map fun s => g s.1).prod := by
              simpa [List.map_map, Function.comp_def] using
                congrArg (fun l : List ℕ => (l.map g).prod) hl
            rcases hsplit with hf1 | hf2
            · exact checkBox_sound hm hp hcop he hlo hlop hn ha hprim hcheck.1 hpw1 hpr1 hf1
                ((prod_congr (fun q => q ^ f q) hm1).trans hN)
                ((prod_congr (fun q => sigma 1 (q ^ f q)) hm1).trans hS)
            · exact checkBox_sound hm hp hcop he hlo hlop hn ha hprim hcheck.2 hpw2 hpr2 hf2
                ((prod_congr (fun q => q ^ f q) hm2).trans hN)
                ((prod_congr (fun q => sigma 1 (q ^ f q)) hm2).trans hS)

private def initialSlots (a b : ℕ) : List (ℕ × ℕ × Bool) :=
  [(3, 1, true), (5, 1, false), (11, 1, false), (a, 1, false), (b, 1, false)]

private def checkPair (ab : ℕ × ℕ) : Bool :=
  checkBox ab.1 (ab.2 + 2) 40 (initialSlots ab.1 ab.2)

/- The interval and bit-mask lemmas follow the merged seven-prime proof
   R1.H1.R2.H3.R1.H2.R1.H4, and the divisor-ratio argument follows the merged
   six-prime proof R1.H1.R2.H3.R1.H1.R1.H4. -/

private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

private lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

private lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

private def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

private lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := strictlyInc_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

private lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

private def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

private lemma checkGreedy_sound : ∀ {rest : List ℕ} {D : Finset ℕ} {C S : ℕ},
    checkGreedy C S rest = true →
    rest.Nodup →
    (∀ d ∈ rest, d ∉ D) →
    C ≤ S →
    Covered D C (S - C) →
    Covered (D ∪ rest.toFinset) C (S + rest.sum - C)
  | [], D, C, S, _, _, _, _, hcov => by simpa using hcov
  | d :: rest, D, C, S, hchk, hnd, hdisj, hCS, hcov => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hdD : d ∉ D := hdisj d (by simp)
    have hcov1 : Covered (insert d D) C (S + d - C) := by
      rw [show S + d - C = S - C + d by omega]
      exact subsetSumIntervalInsert hdD hcov (by omega)
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hD
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hD
    have hrec := checkGreedy_sound hchk.2 hnd' hdisj' (by omega) hcov1
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp [List.toFinset_cons]
    rw [hunion] at hrec
    simpa [List.sum_cons, add_assoc] using hrec

private def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

private lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

private def ratioThree : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: xs => decide (b ≤ 3 * a) && ratioThree (b :: xs)

private lemma ratioThree_cover {xs : List ℕ} {m : ℕ}
    (hr : ratioThree xs = true) (hhead : xs.head? = some 1) (hlast : xs.getLast? = some m)
    (hdiv : ∀ d ∈ xs, d ∣ m) :
    ∀ x, 1 ≤ x → x ≤ m → ∃ d, d ∣ m ∧ d ≤ x ∧ x ≤ 3 * d := by
  have aux : ∀ (l : List ℕ) (a b : ℕ), ratioThree (a :: l) = true →
      (a :: l).getLast? = some b → ∀ x, a ≤ x → x ≤ b → ∃ d ∈ a :: l, d ≤ x ∧ x ≤ 3 * d := by
    intro l
    induction l with
    | nil =>
      intro a b _ hlt x hax hxb
      simp only [List.getLast?_singleton, Option.some.injEq] at hlt
      subst b
      exact ⟨a, by simp, hax, by omega⟩
    | cons c cs ih =>
      intro a b hr' hlt x hax hxb
      simp only [ratioThree, Bool.and_eq_true, decide_eq_true_eq] at hr'
      by_cases hxc : x < c
      · exact ⟨a, by simp, hax, by omega⟩
      · have hlt' : (c :: cs).getLast? = some b := by simpa using hlt
        obtain ⟨d, hd, h1, h2⟩ := ih c b hr'.2 hlt' x (by omega) hxb
        exact ⟨d, List.mem_cons_of_mem a hd, h1, h2⟩
  cases xs with
  | nil => simp at hhead
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst a
    intro x hx1 hxm
    obtain ⟨d, hd, h1, h2⟩ := aux l 1 m hr hlast x hx1 hxm
    exact ⟨d, hdiv d hd, h1, h2⟩

private def squareDivisors : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => let ds := squareDivisors ps; ds ++ ds.map (p * ·)

private theorem squareDivisor_dvd {ps : List ℕ} {d : ℕ} (h : d ∈ squareDivisors ps) :
    d ∣ ps.prod := by
  induction ps generalizing d with
  | nil => simpa [squareDivisors] using h
  | cons p ps ih =>
    simp only [squareDivisors, List.mem_append] at h
    rcases h with h | h
    · exact dvd_mul_of_dvd_right (ih h) p
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact Nat.mul_dvd_mul_left p (ih hx)

private def properDivsFromFactors (ps : List ℕ) (m : ℕ) : List ℕ :=
  ((squareDivisors ps).filter (· < m)).insertionSort (· ≤ ·)

private def checkDivSet (ps : List ℕ) (m prefLen C targetSum : ℕ) : Bool :=
  let ds := properDivsFromFactors ps m
  let pref := ds.take prefLen
  let rest := ds.drop prefLen
  let Spref := pref.sum
  let bits := subsetMask pref
  strictlyInc ds &&
  ds.all (fun d => m % d == 0 && decide (d < m)) &&
  (ds.sum == targetSum) &&
  decide (2 * C ≤ Spref) &&
  checkBitsRange bits C (Spref - C) &&
  checkGreedy C Spref rest

private lemma checkDivSet_sound {ps : List ℕ} {m prefLen C targetSum : ℕ}
    (hchk : checkDivSet ps m prefLen C targetSum = true) :
    ∃ D : Finset ℕ,
      (∀ d ∈ D, d ∣ m ∧ d < m) ∧
      ∑ d ∈ D, d = targetSum ∧
      Covered D C (targetSum - C) := by
  unfold checkDivSet at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hsum_eq⟩, h2C⟩, hbits⟩, hgreedy⟩ := hchk
  set ds := properDivsFromFactors ps m
  set pref := ds.take prefLen
  set rest := ds.drop prefLen
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop prefLen ds
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hnd_pref : pref.Nodup := (List.nodup_append.mp hnd_split).1
  have hnd_rest : rest.Nodup := (List.nodup_append.mp hnd_split).2.1
  have hdisj_pr : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hmem
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hmem) d hd rfl
  have hcov_pref : Covered pref.toFinset C (pref.sum - C) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hnd_pref (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) C (pref.sum + rest.sum - C) :=
    checkGreedy_sound hgreedy hnd_rest hdisj_pr (by omega) hcov_pref
  have hfin_eq : pref.toFinset ∪ rest.toFinset = ds.toFinset := by
    rw [← hsplit, List.toFinset_append]
  have hsum_add : pref.sum + rest.sum = ds.sum := by
    rw [← List.sum_append, hsplit]
  rw [hfin_eq, hsum_add, hsum_eq] at hcov_all
  refine ⟨ds.toFinset, ?_, ?_, hcov_all⟩
  · intro d hd
    have h1 := hdvd d (List.mem_toFinset.mp hd)
    exact ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩
  · simpa [List.sum_toFinset _ hnd] using hsum_eq

private theorem coverage_mono {D E : Finset ℕ} {C S : ℕ} (hDE : D ⊆ E)
    (h : Covered D C S) : Covered E C S := by
  intro x hx hS
  obtain ⟨t, ht, he⟩ := h x hx hS
  exact ⟨t, ht.trans hDE, he⟩

private theorem subsetSum_compl {D : Finset ℕ} {t : Finset ℕ} (ht : t ⊆ D) :
    ∑ d ∈ D \ t, d = (∑ d ∈ D, d) - ∑ d ∈ t, d := by
  have := Finset.sum_sdiff (f := fun x : ℕ => x) ht
  omega

private def seedPrimes (a b : ℕ) : List ℕ := [3, 5, 11, a, b]

private def seed (a b : ℕ) : ℕ := (seedPrimes a b).prod

private def seedSum (a b : ℕ) : ℕ := 288 * (a + 1) * (b + 1) - seed a b

private def seedList (a b : ℕ) : List ℕ := (squareDivisors (seedPrimes a b)).insertionSort (· ≤ ·)

private def checkDense (a b : ℕ) : Bool :=
  let ds := seedList a b
  (ds.head? == some 1) && (ds.getLast? == some (seed a b)) && ratioThree ds

private def Dense (m : ℕ) : Prop :=
  ∀ x, 0 < x → x ≤ m → ∃ d, d ∣ m ∧ d ≤ x ∧ x < 4 * d

private theorem dense_of_check {a b : ℕ} (h : checkDense a b = true) : Dense (seed a b) := by
  simp only [checkDense, Bool.and_eq_true, beq_iff_eq] at h
  intro x hx hxm
  obtain ⟨d, hdm, hdx, hxd⟩ := ratioThree_cover h.2 h.1.1 h.1.2
    (fun d hd => squareDivisor_dvd ((List.mem_insertionSort (· ≤ ·)).mp hd)) x hx hxm
  exact ⟨d, hdm, hdx, by omega⟩

private theorem dense_mul {m p : ℕ} (hp : 0 < p) (hpm : p ≤ m) (hm : Dense m) :
    Dense (m * p) := by
  intro x hx hxm
  by_cases h : x ≤ m
  · obtain ⟨d, hd, hdx, hxd⟩ := hm x hx h
    exact ⟨d, dvd_mul_of_dvd_left hd _, hdx, hxd⟩
  · have hypos : 0 < x / p := Nat.div_pos (by omega) hp
    have hyle : x / p ≤ m := (Nat.div_le_iff_le_mul_add_pred hp).mpr (by rw [Nat.mul_comm p m]; omega)
    obtain ⟨d, hd, hdx, hxd⟩ := hm (x / p) hypos hyle
    refine ⟨d * p, Nat.mul_dvd_mul_right hd p, ?_, ?_⟩
    · exact (Nat.mul_le_mul_right p hdx).trans (Nat.div_mul_le_self x p)
    · have hlt : x < (x / p + 1) * p := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
      have hle : (x / p + 1) * p ≤ (4 * d) * p := Nat.mul_le_mul_right _ (by omega)
      simpa only [mul_assoc] using hlt.trans_le hle

private theorem dense_mul_pow {m p : ℕ} (hp : 0 < p) (hpm : p ≤ m) (hm : Dense m) (k : ℕ) :
    Dense (m * p ^ k) := by
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    have hp' : p ≤ m * p ^ k := hpm.trans (Nat.le_mul_of_pos_right _ (pow_pos hp _))
    simpa only [pow_succ, ← mul_assoc] using dense_mul hp hp' ih

private def residueDivisors (ps : List ℕ) : List ℕ := (squareDivisors ps).filter (· ≤ 430)

private def checkResidues (p : ℕ) (ps : List ℕ) : Bool :=
  let ds := residueDivisors ps
  let bits := subsetMask ds
  decide ds.Nodup && (47 :: List.range 128).any fun R => checkBitsRange bits R (R + p - 1)

private theorem residues_of_check {p : ℕ} {ps : List ℕ} (hm : ps.prod ≠ 0)
    (h : checkResidues p ps = true) : ∃ R, Covered ps.prod.divisors R (R + p - 1) := by
  simp only [checkResidues, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨hnd, R, _, hbits⟩ := h
  refine ⟨R, coverage_mono (D := (residueDivisors ps).toFinset) ?_ ?_⟩
  · intro x hx
    have hx' := ((List.mem_filter.mp (List.mem_toFinset.mp hx)).1 : x ∈ squareDivisors ps)
    exact Nat.mem_divisors.mpr ⟨squareDivisor_dvd hx', hm⟩
  · intro x hx hxp
    exact subsetSum_of_testBit hnd (testBit_of_checkBitsRange hbits hx hxp)

private def residueCases (a b : ℕ) : List (ℕ × List ℕ) :=
  [(5, [3, 11, a, b]), (11, [3, 5, a, b]), (a, [3, 5, 11, b]), (b, [3, 5, 11, a])]

private def checkComplement (m : ℕ) (px : ℕ × List ℕ) : Bool :=
  let p := px.1
  let u := px.2.prod
  decide (p.Prime ∧ p ∣ m ∧ u ∣ m ∧ u.Coprime p ∧ 180 ≤ u ∧ 3 ∣ u) &&
    checkResidues p px.2

private def checkCoverPair (ab : ℕ × ℕ) : Bool :=
  let a := ab.1
  let b := ab.2
  checkDivSet (seedPrimes a b) (seed a b) 9 30 (seedSum a b) && checkDense a b &&
    (residueCases a b).all (checkComplement (seed a b))

/- The decomposition by divisibility and the residue lifting use the argument of
   the merged six-prime proof R1.H1.R2.H3.R1.H1.R1.H4. -/

private lemma properDivisors_mul_prime_decomp {q e u : ℕ} (hq : q.Prime)
    (hcop : q.Coprime u) (hu : 0 < u) :
    let m := q ^ e * u
    (q * m).properDivisors = u.divisors ∪ m.properDivisors.image (q * ·) ∧
    Disjoint u.divisors (m.properDivisors.image (q * ·)) := by
  intro m
  have hm0 : 0 < m := Nat.mul_pos (pow_pos hq.pos e) hu
  have hqm0 : 0 < q * m := Nat.mul_pos hq.pos hm0
  have hdisj : Disjoint u.divisors (m.properDivisors.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro x hxu hxq
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxq
    have hxd : q * d ∣ u := (Nat.mem_divisors.mp hxu).1
    have hqdu : q ∣ u := dvd_trans (dvd_mul_right q d) hxd
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqdu)
  refine ⟨?_, hdisj⟩
  ext x
  simp only [Nat.mem_properDivisors, Finset.mem_union, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨hdvd, hlt⟩
    by_cases hqx : q ∣ x
    · obtain ⟨d, rfl⟩ := hqx
      right
      refine ⟨d, ⟨Nat.dvd_of_mul_dvd_mul_left hq.pos hdvd, ?_⟩, rfl⟩
      exact Nat.lt_of_mul_lt_mul_left hlt
    · left
      refine ⟨?_, hu.ne'⟩
      have hcopx : x.Coprime (q ^ (e + 1)) :=
        ((hq.coprime_iff_not_dvd.mpr hqx).symm).pow_right (e + 1)
      have hqm : q * m = q ^ (e + 1) * u := by
        change q * (q ^ e * u) = _
        rw [pow_succ']; ring
      rw [hqm] at hdvd
      exact hcopx.dvd_of_dvd_mul_left hdvd
  · rintro (⟨hxu, _⟩ | ⟨d, ⟨hdm, hdlt⟩, rfl⟩)
    · refine ⟨dvd_trans hxu (dvd_mul_of_dvd_right (dvd_mul_left u (q ^ e)) q), ?_⟩
      have hle : x ≤ u := Nat.le_of_dvd hu hxu
      have h1 : 1 < q * q ^ e := by
        have hq2 : 2 ≤ q := hq.two_le
        have hqe : 1 ≤ q ^ e := Nat.one_le_pow e q hq.pos
        nlinarith
      have : u < q * (q ^ e * u) := by nlinarith
      exact hle.trans_lt this
    · exact ⟨Nat.mul_dvd_mul_left q hdm, Nat.mul_lt_mul_of_pos_left hdlt hq.pos⟩

private def properSum (m : ℕ) : ℕ := ∑ d ∈ m.properDivisors, d

private theorem sigma_eq_properSum (m : ℕ) : sigma 1 m = properSum m + m := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  rfl

private def DivisorCoverage (m : ℕ) : Prop := Covered m.properDivisors 30 (properSum m - 30)

private theorem pow_le_powSum (p k : ℕ) : p ^ k ≤ powSum p k := by
  induction k with
  | zero => simp [powSum]
  | succ k ih =>
    rw [pow_succ, powSum]
    exact (Nat.mul_le_mul_right p ih).trans (Nat.le_succ _)

/- The `p`-free divisors provide one representative of each residue modulo `p`.
   Together with the scaled previous interval and complements, they cover the new interval. -/
private theorem properCoverage_step {p u e R : ℕ} (hp : p.Prime) (he : 0 < e)
    (hu : 0 < u) (hcop : p.Coprime u) (hbig : 60 ≤ properSum u)
    (hres : Covered u.divisors R (R + p - 1)) (hcov : DivisorCoverage (p ^ e * u)) :
    DivisorCoverage (p * (p ^ e * u)) := by
  let m := p ^ e * u
  let S := properSum m
  let T := properSum (p * m)
  have hm : 0 < m := Nat.mul_pos (pow_pos hp.pos _) hu
  obtain ⟨hdecomp, hdisj⟩ := properDivisors_mul_prime_decomp (e := e) hp hcop hu
  have hT : T = sigma 1 u + p * S := by
    change ∑ d ∈ (p * m).properDivisors, d = _
    rw [hdecomp, sum_union hdisj, sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
      ← mul_sum, sigma_one_apply]
    rfl
  have hsub : m.properDivisors ⊆ (p * m).properDivisors := by
    exact Nat.properDivisors_subset_divisors.trans (Nat.divisors_subset_properDivisors
      (Nat.mul_pos hp.pos hm).ne' (dvd_mul_left m p) (lt_mul_of_one_lt_left hm hp.one_lt).ne)
  have hSm : properSum m + m = (powSum p e) * sigma 1 u := by
    rw [← sigma_eq_properSum, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left e),
      ← powSum_eq_sigma hp]
  have hsum : p ^ e + 1 ≤ powSum p e := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [pow_succ, powSum]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right p (pow_le_powSum p k)) _
  have hS : sigma 1 u + (p + 1) * 30 ≤ S := by
    have H := Nat.mul_le_mul_right (sigma 1 u) hsum
    have hu60 : u + 60 ≤ sigma 1 u := by rw [sigma_eq_properSum]; omega
    have Hu := Nat.mul_le_mul_left (p ^ e) hu60
    have hpe : p ≤ p ^ e := le_self_pow₀ hp.pos (by omega)
    change S + p ^ e * u = _ at hSm
    nlinarith only [H, Hu, hSm, hpe, hp.two_le]
  have hR : R ≤ sigma 1 u := by
    obtain ⟨w, hw, hws⟩ := hres R le_rfl (by have := hp.two_le; omega)
    rw [sigma_one_apply, ← hws]
    exact Finset.sum_le_sum_of_subset hw
  intro x hl hh
  change x ≤ T - 30 at hh
  by_cases hx : x ≤ S - 30
  · exact coverage_mono hsub hcov x hl hx
  · have h30 : 30 ≤ S := by omega
    have hmul := Nat.mul_sub_left_distrib p S 30
    have hxlo : p * 30 + R ≤ x := by omega
    by_cases hhi : x ≤ p * (S - 30) + R + p - 1
    · let q := (x - R) / p
      let r := R + (x - R) % p
      have hq1 : 30 ≤ q := (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; omega)
      have hq2 : q ≤ S - 30 := by
        have hh' : (x - R) / p < (S - 30) + 1 :=
          (Nat.div_lt_iff_lt_mul hp.pos).mpr (by
            rw [add_mul, one_mul, Nat.mul_comm (S - 30) p]
            omega)
        exact Nat.le_of_lt_succ hh'
      obtain ⟨A, hA, hAs⟩ := hres r (by dsimp [r]; omega) (by
        have := Nat.mod_lt (x - R) hp.pos
        dsimp [r]
        omega)
      obtain ⟨B, hB, hBs⟩ := hcov q hq1 hq2
      refine ⟨A ∪ B.image (p * ·), ?_, ?_⟩
      · rw [hdecomp]
        exact union_subset_union hA (image_subset_image hB)
      · rw [sum_union (Disjoint.mono hA (image_subset_image hB) hdisj),
          sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h), ← mul_sum,
          hAs, hBs]
        have hdm := Nat.div_add_mod (x - R) p
        change R + (x - R) % p + p * ((x - R) / p) = x
        omega
    · have hqlo : 30 ≤ T - x := by omega
      have hqhi : T - x ≤ S - 30 := by
        have hbig := Nat.mul_le_mul_left p h30
        omega
      obtain ⟨A, hA, hAeq⟩ := hcov (T - x) hqlo hqhi
      have hA' := hA.trans hsub
      refine ⟨(p * m).properDivisors \ A, sdiff_subset, ?_⟩
      rw [subsetSum_compl hA', hAeq]
      change T - (T - x) = x
      omega

private theorem properSum_ge_sixty {m : ℕ} (hm : 180 ≤ m) (h3 : 3 ∣ m) :
    60 ≤ properSum m := by
  have hmem : m / 3 ∈ m.properDivisors := Nat.mem_properDivisors.mpr
    ⟨Nat.div_dvd_of_dvd h3, Nat.div_lt_self (by omega) (by decide)⟩
  have hle : m / 3 ≤ properSum m := Finset.single_le_sum (f := fun d : ℕ => d)
    (fun d _ => Nat.zero_le d) hmem
  omega

private def GoodDivisors (m : ℕ) : Prop := 0 < m ∧ DivisorCoverage m ∧ Dense m

private theorem extendGood {m m₀ : ℕ} {px : ℕ × List ℕ} (hbase : m₀ ∣ m)
    (hm : GoodDivisors m) (hcheck : checkComplement m₀ px = true) (k : ℕ) :
    GoodDivisors (m * px.1 ^ k) := by
  obtain ⟨p, ps⟩ := px
  obtain ⟨hm0, hcov, hdense⟩ := hm
  simp only [checkComplement, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hp, hpd, hps, hcopbase, hpsbig, h3⟩, hresCheck⟩ := hcheck
  have hpd' := hpd.trans hbase
  refine ⟨Nat.mul_pos hm0 (pow_pos hp.pos _), ?_,
    dense_mul_pow hp.pos (Nat.le_of_dvd hm0 hpd') hdense k⟩
  let e := m.factorization p
  let u := ordCompl[p] m
  have hmu : p ^ e * u = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have he : 0 < e := hp.factorization_pos_of_dvd hm0.ne' hpd'
  have hu : 0 < u := Nat.pos_of_mul_pos_left (hmu ▸ hm0 : 0 < p ^ e * u)
  have hcop : p.Coprime u := Nat.coprime_ordCompl hp hm0.ne'
  have hpsc : ps.prod ∣ u := (hcopbase.pow_right e).dvd_of_dvd_mul_left (hmu ▸ hps.trans hbase)
  obtain ⟨R, hres⟩ := residues_of_check (show ps.prod ≠ 0 by omega) hresCheck
  have hr := coverage_mono (Nat.divisors_subset_of_dvd hu.ne' hpsc) hres
  have huLarge := hpsbig.trans (Nat.le_of_dvd hu hpsc)
  have hu60 := properSum_ge_sixty huLarge (h3.trans hpsc)
  have aux : ∀ i, DivisorCoverage (p ^ (e + i) * u) := by
    intro i
    induction i with
    | zero => simpa [hmu] using hcov
    | succ i ih =>
      rw [Nat.add_succ, pow_succ', mul_assoc]
      exact properCoverage_step hp (by omega) hu hcop hu60 hr ih
  have heq : p ^ (e + k) * u = m * p ^ k := by
    rw [← hmu, pow_add]
    ring
  exact heq ▸ aux k

private theorem excess_lt_sigma {m p e : ℕ} (hm : 0 < m) (hp : p.Prime) (hc : m.Coprime p)
    (he : 0 < e) (hprim : ∀ t ∈ (m * p ^ e).properDivisors, t.Deficient) :
    sigma 1 (m * p ^ e) - 2 * (m * p ^ e) < sigma 1 m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hd := priorDeficient hm hp (Nat.lt_succ_self k) hprim
  rw [sigma_coprime_pow hp hc] at hd
  have h := Nat.mul_lt_mul_of_pos_right hd hp.pos
  have hs : sigma 1 (m * p ^ (k + 1)) < 2 * (m * p ^ (k + 1)) + sigma 1 m := by
    rw [sigma_coprime_pow hp hc, powSum, pow_succ]
    linarith only [h]
  have hspos : 0 < sigma 1 m := by rw [sigma_eq_properSum]; omega
  change sigma 1 (m * p ^ (k + 1)) - 2 * (m * p ^ (k + 1)) < sigma 1 m
  omega

/- The largest-prime divisor bridges the interval of proper-divisor sums and its
   translate by the prefix itself, as in the merged six-prime proof
   R1.H1.R2.H3.R1.H1.R1.H4. -/
private theorem coveredExcess {m p e : ℕ} (hm : GoodDivisors m) (hmLarge : 30000 ≤ m)
    (hp : p.Prime) (hp16 : 16 ≤ p) (hcop : m.Coprime p) (he : 0 < e)
    (ha : (m * p ^ e).Abundant)
    (hprim : ∀ t ∈ (m * p ^ e).properDivisors, t.Deficient)
    (hD : 6 ≤ 2 * m - sigma 1 m) :
    Covered (m * p ^ e).properDivisors 30 (sigma 1 m) := by
  obtain ⟨hm0, hcov, hdense⟩ := hm
  let n := m * p ^ e
  let S := properSum m
  let D := 2 * m - sigma 1 m
  let L := D + 60
  let R := S - 60 + 1
  have hσ : sigma 1 m = S + m := sigma_eq_properSum m
  change 6 ≤ D at hD
  have hdef : sigma 1 m < 2 * m := by simpa using priorDeficient hm0 hp he hprim
  have hsum : D + S = m := by dsimp [D]; omega
  have hdp : D * p < 2 * m := deficitBound hp hcop ha hdef.le
  have h16 : D * 16 < 2 * m := (Nat.mul_le_mul_left D hp16).trans_lt hdp
  have hp6 : 6 * p < 2 * m := (Nat.mul_le_mul_right p hD).trans_lt hdp
  have hLR : 4 * L ≤ R := by dsimp [L, R]; omega
  have hpR : p ≤ R := by dsimp [R]; omega
  have hRm : R < m := by dsimp [R]; omega
  have hmProper : m < n := lt_mul_of_one_lt_right hm0 (one_lt_pow₀ hp.one_lt he.ne')
  have hn0 : n ≠ 0 := (hm0.trans hmProper).ne'
  obtain ⟨d, hdm, hdu, hud⟩ := hdense (R / p) (Nat.div_pos hpR hp.pos)
    ((Nat.div_le_self R p).trans hRm.le)
  let t := d * p
  have htR : t ≤ R := (Nat.mul_le_mul_right p hdu).trans (Nat.div_mul_le_self R p)
  have htL : L ≤ t := by
    have hlt : R < (R / p + 1) * p := (Nat.div_lt_iff_lt_mul hp.pos).mp (by omega)
    have hle : (R / p + 1) * p ≤ (4 * d) * p := Nat.mul_le_mul_right p (by omega)
    have hR4 : R < 4 * t := by simpa only [mul_assoc] using hlt.trans_le hle
    omega
  have htm : t < m := htR.trans_lt hRm
  have htn : t ∈ n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul hdm (dvd_pow_self p he.ne'), htm.trans hmProper⟩
  have hnot : t ∉ m.properDivisors := by
    intro h
    exact (hp.coprime_iff_not_dvd.mp hcop.symm)
      ((dvd_mul_left p d).trans (Nat.mem_properDivisors.mp h).1)
  have hnotm : m ∉ insert t m.properDivisors := by
    simp only [mem_insert, not_or]
    exact ⟨htm.ne', fun h => (Nat.mem_properDivisors.mp h).2.false⟩
  have hsub : insert m (insert t m.properDivisors) ⊆ n.properDivisors := by
    have hdiv : m.divisors ⊆ n.properDivisors :=
      Nat.divisors_subset_properDivisors hn0 (dvd_mul_right m _) hmProper.ne
    exact insert_subset (Nat.mem_properDivisors.mpr ⟨dvd_mul_right m _, hmProper⟩)
      (insert_subset htn (Nat.properDivisors_subset_divisors.trans hdiv))
  have hcov1 := subsetSumIntervalInsert hnot hcov (show 30 + t ≤ (S - 30) + 1 by
    dsimp [R] at htR
    omega)
  have hcov2 := subsetSumIntervalInsert hnotm hcov1 (show 30 + m ≤ (S - 30 + t) + 1 by
    dsimp [L] at htL
    omega)
  intro x hx hxe
  exact coverage_mono hsub hcov2 x hx (by dsimp [L] at htL; omega)

private theorem pseudoperfect_of_excess {n : ℕ} (ha : n.Abundant) {t : Finset ℕ}
    (ht : t ⊆ n.properDivisors) (he : ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  refine ⟨ha.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  rw [subsetSum_compl ht, he]
  have h := sigma_eq_properSum n
  have ha' := Nat.abundant_iff_sum_divisors.mp ha
  rw [← sigma_one_apply] at ha'
  unfold properSum at h
  omega

private def smallDivisors (a b : ℕ) : List ℕ :=
  (squareDivisors (seedPrimes a b)).filter (· < 30)

private def checkSmall (ab : ℕ × ℕ) : Bool :=
  let ds := smallDivisors ab.1 ab.2
  let mask := subsetMask ds
  decide ds.Nodup && (List.range 30).all (fun x =>
    decide (x % 4 ≠ 2 ∨ x ∈ exceptions ab.1) || mask.testBit x)

private theorem checkSmall_sound {a b n x : ℕ} (h : checkSmall (a, b) = true)
    (hn : 0 < n) (hdvd : seed a b ∣ n) (hlt : seed a b < n) (hx : x < 30)
    (hmod : x % 4 = 2) (hbad : x ∉ exceptions a) :
    ∃ t ⊆ n.properDivisors, ∑ d ∈ t, d = x := by
  simp only [checkSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hbit := h.2 x (List.mem_range.mpr hx)
  simp only [Bool.or_eq_true, decide_eq_true_eq, hmod, ne_eq, not_true_eq_false, false_or,
    hbad] at hbit
  obtain ⟨t, ht, hsum⟩ := subsetSum_of_testBit h.1 hbit
  refine ⟨t, fun d hd => ?_, hsum⟩
  have hmem := (List.mem_filter.mp (List.mem_toFinset.mp (ht hd))).1
  have hdseed : d ∣ seed a b := squareDivisor_dvd hmem
  have hseed0 : 0 < seed a b := Nat.pos_of_dvd_of_pos hdvd hn
  exact Nat.mem_properDivisors.mpr ⟨hdseed.trans hdvd, (Nat.le_of_dvd hseed0 hdseed).trans_lt hlt⟩

private theorem sigma_list {ps : List ℕ} (f : ℕ → ℕ)
    (hpw : ps.Pairwise (· < ·)) (hpr : ∀ p ∈ ps, p.Prime) :
    sigma 1 (ps.map (fun p => p ^ f p)).prod = (ps.map (fun p => sigma 1 (p ^ f p))).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hl, hpw'⟩ := List.pairwise_cons.mp hpw
    have hp := hpr p (by simp)
    have htail : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    have hc : (p ^ f p).Coprime (ps.map fun q => q ^ f q).prod := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro r hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      exact ((Nat.coprime_primes hp (htail q hq)).mpr (hl q hq).ne).pow _ _
    simp only [List.map_cons, List.prod_cons]
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, ih hpw' htail]

private theorem seed_good {a b : ℕ} (hpw : (seedPrimes a b).Pairwise (· < ·))
    (hpr : ∀ p ∈ seedPrimes a b, p.Prime) (ha : a.Prime) (hb : b.Prime)
    (hsmall : 30000 ≤ seed a b) (hcheck : checkCoverPair (a, b) = true) :
    GoodDivisors (seed a b) := by
  simp only [checkCoverPair, Bool.and_eq_true] at hcheck
  obtain ⟨D, hD, hsum, hcov⟩ := checkDivSet_sound hcheck.1.1
  have hσ := sigma_list (fun _ => 1) hpw hpr
  simp only [pow_one] at hσ
  change sigma 1 (seed a b) = _ at hσ
  have h3 : sigma 1 3 = 4 := by decide
  have h5 : sigma 1 5 = 6 := by decide
  have h11 : sigma 1 11 = 12 := by decide
  have hσ1 {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
    simpa [powSum, add_comm] using (powSum_eq_sigma hp 1).symm
  simp only [seedPrimes, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    h3, h5, h11, hσ1 ha, hσ1 hb] at hσ
  have hsum' : seedSum a b = properSum (seed a b) := by
    have ht := sigma_eq_properSum (seed a b)
    unfold seedSum
    rw [show 288 * (a + 1) * (b + 1) = 4 * (6 * (12 * ((a + 1) * (b + 1)))) by ring,
      ← hσ, ht, Nat.add_sub_cancel]
  refine ⟨by omega, ?_, dense_of_check hcheck.1.2⟩
  have hsub : D ⊆ (seed a b).properDivisors := fun d hd => Nat.mem_properDivisors.mpr (hD d hd)
  rw [hsum'] at hcov
  exact coverage_mono hsub hcov

private theorem pow_shift {p k : ℕ} (hk : 0 < k) : p ^ k = p * p ^ (k - 1) := by
  calc p ^ k = p ^ (k - 1 + 1) := congrArg (p ^ ·) (Nat.sub_add_cancel (show 1 ≤ k by omega)).symm
    _ = p * p ^ (k - 1) := pow_succ' _ _

private theorem build_prefix {a b : ℕ} {f : ℕ → ℕ}
    (hf3 : f 3 = 1) (hf5 : 0 < f 5) (hf11 : 0 < f 11) (hfa : 0 < f a) (hfb : 0 < f b)
    (hbase : GoodDivisors (seed a b)) (hcheck : checkCoverPair (a, b) = true) :
    let m := ((seedPrimes a b).map fun p => p ^ f p).prod
    seed a b ∣ m ∧ GoodDivisors m := by
  simp only [checkCoverPair, Bool.and_eq_true, List.all_eq_true] at hcheck
  let m₀ := seed a b
  let m₁ := m₀ * 5 ^ (f 5 - 1)
  let m₂ := m₁ * 11 ^ (f 11 - 1)
  let m₃ := m₂ * a ^ (f a - 1)
  let m₄ := m₃ * b ^ (f b - 1)
  have hc5 := hcheck.2 (5, [3, 11, a, b]) (by simp [residueCases])
  have hc11 := hcheck.2 (11, [3, 5, a, b]) (by simp [residueCases])
  have hca := hcheck.2 (a, [3, 5, 11, b]) (by simp [residueCases])
  have hcb := hcheck.2 (b, [3, 5, 11, a]) (by simp [residueCases])
  have h1 : GoodDivisors m₁ := extendGood dvd_rfl hbase hc5 _
  have hd1 : m₀ ∣ m₁ := dvd_mul_right _ _
  have h2 : GoodDivisors m₂ := extendGood hd1 h1 hc11 _
  have hd2 : m₀ ∣ m₂ := dvd_mul_of_dvd_left hd1 _
  have h3 : GoodDivisors m₃ := extendGood hd2 h2 hca _
  have hd3 : m₀ ∣ m₃ := dvd_mul_of_dvd_left hd2 _
  have h4 : GoodDivisors m₄ := extendGood hd3 h3 hcb _
  have hd4 : m₀ ∣ m₄ := dvd_mul_of_dvd_left hd3 _
  dsimp only
  have hN : ((seedPrimes a b).map fun p => p ^ f p).prod = m₄ := by
    simp only [seedPrimes, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      hf3, pow_one, pow_shift hf5, pow_shift hf11, pow_shift hfa, pow_shift hfb]
    simp only [m₄, m₃, m₂, m₁, m₀, seed, seedPrimes, List.prod_cons, List.prod_nil, mul_one]
    ring
  rw [hN]
  exact ⟨hd4, h4⟩

private theorem slot_facts {a b : ℕ} (h13 : 13 ≤ a) (hab : a < b) (ha : a.Prime) (hb : b.Prime) :
    ((seedPrimes a b).Pairwise (· < ·) ∧ ∀ p ∈ seedPrimes a b, p.Prime) ∧
      (initialSlots a b).Pairwise (fun a b => a.1 < b.1) ∧
      (∀ s ∈ initialSlots a b, s.1.Prime) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp [seedPrimes, List.pairwise_cons]; omega
  · intro p hp
    simp only [seedPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | assumption | decide
  · simp [initialSlots, List.pairwise_cons]; omega
  · intro s hs
    simp only [initialSlots, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> first | assumption | decide

private theorem solve_pair {n a b c : ℕ} (hn : n < limit) (hodd : Odd n) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (h3 : n.factorization 3 = 1)
    (hs : n.primeFactors.sort = [3, 5, 11, a, b, c])
    (hpa : a.Prime) (hpb : b.Prime) (hpc : c.Prime)
    (h13 : 13 ≤ a) (hab : a < b) (hbc : b + 2 ≤ c) (hLarge : 30000 ≤ seed a b)
    (hbox : checkPair (a, b) = true) (hcover : checkCoverPair (a, b) = true)
    (hsmall : checkSmall (a, b) = true) : n.Pseudoperfect := by
  let f := n.factorization
  let m := ((seedPrimes a b).map fun p => p ^ f p).prod
  let e := f c
  have hpos {p : ℕ} (hp : p ∈ [3, 5, 11, a, b, c]) : 0 < f p := by
    have hp' : p ∈ n.primeFactors.sort := by rw [hs]; exact hp
    have hh : p ∈ n.primeFactors := by simpa only [Finset.mem_sort] using hp'
    exact (Nat.prime_of_mem_primeFactors hh).factorization_pos_of_dvd ha.pos.ne'
      (Nat.dvd_of_mem_primeFactors hh)
  have he : 0 < e := hpos (by simp)
  have hf5 : 0 < f 5 := hpos (by simp)
  have hf11 : 0 < f 11 := hpos (by simp)
  have hfa : 0 < f a := hpos (by simp)
  have hfb : 0 < f b := hpos (by simp)
  obtain ⟨⟨hordered, hprime⟩, hslots, hspr⟩ := slot_facts h13 hab hpa hpb
  have hN : n = m * c ^ e := by
    rw [← primeProduct ha.pos.ne' hs]
    simp only [m, seedPrimes, e, f, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one]
    ring
  have hcop : m.Coprime c := by
    apply Nat.coprime_list_prod_left_iff.mpr
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hlt : p < c := by
      simp only [seedPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega
    exact ((Nat.coprime_primes (hprime p hp) hpc).mpr hlt.ne).pow_left _
  obtain ⟨hseedm, hm⟩ := build_prefix h3 hf5 hf11 hfa hfb
    (seed_good hordered hprime hpa hpb hLarge hcover) hcover
  have hm0 : 0 < m := hm.1
  have hmlarge : 30000 ≤ m := hLarge.trans (Nat.le_of_dvd hm0 hseedm)
  have hsigma := sigma_list f hordered hprime
  have hNslots : ((initialSlots a b).map fun s => s.1 ^ f s.1).prod = m := rfl
  have hSslots : ((initialSlots a b).map fun s => sigma 1 (s.1 ^ f s.1)).prod = sigma 1 m :=
    hsigma.symm
  have hfit : BoxFits f (initialSlots a b) := by
    intro s hh
    simp only [initialSlots, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl
    · exact ⟨h3.ge, fun _ => h3⟩
    · exact ⟨hf5, by simp⟩
    · exact ⟨hf11, by simp⟩
    · exact ⟨hfa, by simp⟩
    · exact ⟨hfb, by simp⟩
  have hamb : (m * c ^ e).Abundant := hN ▸ ha
  have hbnd : m * c ^ e < limit := hN ▸ hn
  have hpv : ∀ d ∈ (m * c ^ e).properDivisors, d.Deficient := hN ▸ hprim
  obtain ⟨hd, hbad⟩ := checkBox_sound hm0 hpc hcop he (show 2 ≤ b + 2 by omega) hbc
    hbnd hamb hpv hbox hslots hspr hfit hNslots hSslots
  let E := sigma 1 n - 2 * n
  have hEbad : E ∉ exceptions a := by
    change sigma 1 n - 2 * n ∉ exceptions a
    rwa [hN]
  suffices h : ∃ t ⊆ n.properDivisors, ∑ d ∈ t, d = E by
    obtain ⟨t, ht, hsum⟩ := h
    exact pseudoperfect_of_excess ha ht hsum
  by_cases hE : E < 30
  · have hσ4 : 4 ∣ sigma 1 n := by
      rw [hN, sigma_coprime_pow hpc hcop, hsigma]
      have hσ3 : sigma 1 (3 ^ f 3) = 4 := by rw [show f 3 = 1 from h3]; decide
      simp only [seedPrimes, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        hσ3, mul_assoc]
      exact dvd_mul_right 4 _
    have hab' := Nat.abundant_iff_sum_divisors.mp ha
    rw [← sigma_one_apply] at hab'
    have hmod : E % 4 = 2 := by
      obtain ⟨i, hi⟩ := hodd
      obtain ⟨j, hj⟩ := hσ4
      dsimp [E]
      omega
    have hmn : m < n := by
      rw [hN]
      exact lt_mul_of_one_lt_right hm0 (one_lt_pow₀ hpc.one_lt he.ne')
    have hdvd : seed a b ∣ n := hN ▸ hseedm.trans (dvd_mul_right m (c ^ e))
    exact checkSmall_sound hsmall ha.pos hdvd ((Nat.le_of_dvd hm0 hseedm).trans_lt hmn) hE hmod hEbad
  · have h16 : 16 ≤ c := by omega
    have hfinal := coveredExcess hm hmlarge hpc h16 hcop he hamb hpv hd
    have hbound := excess_lt_sigma hm0 hpc hcop he hpv
    rw [← hN] at hfinal hbound
    exact hfinal E (by omega) hbound.le

/- There are 85 pairs satisfying the ordered-prime bounds. -/
private def verifyPair (ab : ℕ × ℕ) : Bool :=
  checkPair ab && checkCoverPair ab && checkSmall ab

private def pairs1 : List (ℕ × ℕ) := [(13, 17), (13, 19), (13, 23), (13, 29), (13, 31)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pairs1_verified : pairs1.all verifyPair = true := by decide +kernel

private def pairs2 : List (ℕ × ℕ) := [(13, 37), (13, 41), (13, 43), (13, 47), (13, 53)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pairs2_verified : pairs2.all verifyPair = true := by decide +kernel

private def pairs3 : List (ℕ × ℕ) := [(13, 59), (13, 61), (13, 67), (13, 71), (13, 73)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pairs3_verified : pairs3.all verifyPair = true := by decide +kernel

private def pairs4 : List (ℕ × ℕ) := [(13, 79), (13, 83), (13, 89), (13, 97), (13, 101)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pairs4_verified : pairs4.all verifyPair = true := by decide +kernel

private def pairs5 : List (ℕ × ℕ) := [(13, 103), (13, 107), (13, 109), (13, 113), (13, 127)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pairs5_verified : pairs5.all verifyPair = true := by decide +kernel

private def pairs6 : List (ℕ × ℕ) := [(13, 131), (13, 137), (13, 139), (13, 149), (13, 151)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pairs6_verified : pairs6.all verifyPair = true := by decide +kernel

private def pairs7 : List (ℕ × ℕ) := [(13, 157), (13, 163), (13, 167), (13, 173), (13, 179)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pairs7_verified : pairs7.all verifyPair = true := by decide +kernel

private def pairs8 : List (ℕ × ℕ) := [(13, 181), (13, 191), (13, 193), (13, 197), (13, 199)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pairs8_verified : pairs8.all verifyPair = true := by decide +kernel

private def pairs9 : List (ℕ × ℕ) := [(13, 211), (13, 223), (13, 227), (13, 229), (13, 233)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pairs9_verified : pairs9.all verifyPair = true := by decide +kernel

private def pairs10 : List (ℕ × ℕ) := [(13, 239), (13, 241), (13, 251), (13, 257), (13, 263)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pairs10_verified : pairs10.all verifyPair = true := by decide +kernel

private def pairs11 : List (ℕ × ℕ) := [(13, 269), (13, 271), (13, 277), (13, 281), (13, 283)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pairs11_verified : pairs11.all verifyPair = true := by decide +kernel

private def pairs12 : List (ℕ × ℕ) := [(17, 19), (17, 23), (17, 29), (17, 31), (17, 37)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pairs12_verified : pairs12.all verifyPair = true := by decide +kernel

private def pairs13 : List (ℕ × ℕ) := [(17, 41), (17, 43), (17, 47), (17, 53), (17, 59)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pairs13_verified : pairs13.all verifyPair = true := by decide +kernel

private def pairs14 : List (ℕ × ℕ) := [(17, 61), (17, 67), (17, 71), (17, 73), (19, 23)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pairs14_verified : pairs14.all verifyPair = true := by decide +kernel

private def pairs15 : List (ℕ × ℕ) := [(19, 29), (19, 31), (19, 37), (19, 41), (19, 43)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pairs15_verified : pairs15.all verifyPair = true := by decide +kernel

private def pairs16 : List (ℕ × ℕ) := [(19, 47), (19, 53), (19, 59), (23, 29), (23, 31)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pairs16_verified : pairs16.all verifyPair = true := by decide +kernel

private def pairs17 : List (ℕ × ℕ) := [(23, 37), (23, 41), (23, 43), (29, 31), (29, 37)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pairs17_verified : pairs17.all verifyPair = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pairs_eq : pairs =
    pairs1 ++ pairs2 ++ pairs3 ++ pairs4 ++ pairs5 ++
    pairs6 ++ pairs7 ++ pairs8 ++ pairs9 ++ pairs10 ++
    pairs11 ++ pairs12 ++ pairs13 ++ pairs14 ++ pairs15 ++
    pairs16 ++ pairs17 := by decide +kernel

private theorem checkedPairs : pairs.all verifyPair = true := by
  simp only [pairs_eq, List.all_append, Bool.and_self,
    pairs1_verified, pairs2_verified, pairs3_verified, pairs4_verified, pairs5_verified,
    pairs6_verified, pairs7_verified, pairs8_verified, pairs9_verified, pairs10_verified,
    pairs11_verified, pairs12_verified, pairs13_verified, pairs14_verified, pairs15_verified,
    pairs16_verified, pairs17_verified]

private theorem pseudoperfect {n : ℕ} (hn : n < limit) (hodd : Odd n) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 6)
    (h3 : n.factorization 3 = 1) (h5 : 5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 : 11 ∣ n) : n.Pseudoperfect := by
  obtain ⟨a, b, c, hs, hpa, hpb, hpc, h13, hab, hbc⟩ := support hodd ha hc h3 h5 h7 h11
  have hmem := mem_pairs ha h3 hs hpa hpb h13 hab hbc
  have hlarge : 30000 ≤ seed a b := by
    have hprod := Nat.mul_le_mul h13 (show 14 ≤ b by omega)
    simp only [seed, seedPrimes, List.prod_cons, List.prod_nil, mul_one]
    omega
  have hcheck := List.all_eq_true.mp checkedPairs _ hmem
  simp only [verifyPair, Bool.and_eq_true] at hcheck
  exact solve_pair hn hodd ha hprim h3 hs hpa hpb hpc h13 hab hbc hlarge
    hcheck.1.1 hcheck.1.2 hcheck.2

end OMA.OddWeirdSixWithEleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H1_R1.H2 := by
  intro n hn hodd habundant hprimitive hcard hthree hfive hseven heleven _
  exact OMA.OddWeirdSixWithEleven.pseudoperfect hn hodd habundant hprimitive hcard hthree hfive
    hseven heleven
