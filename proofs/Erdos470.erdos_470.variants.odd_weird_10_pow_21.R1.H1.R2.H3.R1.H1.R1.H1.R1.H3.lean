import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

-- Credit: @zianyan233
-- The divisor-sum, coverage and exponent-box lemmas follow the seven-prime H4 proof.

namespace OMA.OddWeirdSix13

open Finset ArithmeticFunction
open scoped BigOperators

def LIMIT : ℕ := 10 ^ 21

lemma sigma_one_prime_pow_one {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ 1) = p + 1 := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  omega

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, sigma_one_apply, Nat.divisors_one, sum_singleton,
      one_mul]
    have := hp.two_le; omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : sigma 1 (p ^ e) * (p - 1) * p + p = p ^ (e + 1) * p := by
      have : (sigma 1 (p ^ e) * (p - 1) + 1) * p = p ^ (e + 1) * p := congrArg (· * p) ih
      linarith
    have := hp.two_le; omega

lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  have h := sigma_prime_pow_mul_pred_add_one hp e
  rw [pow_succ] at h
  omega

lemma sigma_prod_coprime {s : Finset ℕ} {f : ℕ → ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) :
    sigma 1 (∏ a ∈ s, f a) = ∏ a ∈ s, sigma 1 (f a) := by
  classical
  revert hcop
  induction s using Finset.induction_on with
  | empty => intro _; simp [isMultiplicative_sigma.map_one]
  | @insert a s ha ih =>
    intro hcop
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : Nat.Coprime (f a) (∏ b ∈ s, f b) := by
      apply Nat.Coprime.prod_right
      intro b hb
      exact hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, ih]
    intro x hx y hy hxy
    exact hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy

lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  omega

def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

lemma powSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) : powSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [powSum]
  | succ e ih => rw [powSum, ih, sigma_prime_pow_succ hp]

private def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n (d + 1) fuel

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivFrom n 2 n

private lemma noDivFrom_false {n d fuel : ℕ} (h : noDivFrom n d fuel = false) :
    ∃ k, d ≤ k ∧ k * k ≤ n ∧ n % k = 0 := by
  induction fuel generalizing d with
  | zero => simp [noDivFrom] at h
  | succ f ih =>
    unfold noDivFrom at h
    split_ifs at h with h1 h2
    · exact ⟨d, le_rfl, Nat.not_lt.mp h1, beq_iff_eq.mp h2⟩
    · obtain ⟨k, hdk, hks, hmod⟩ := ih h
      exact ⟨k, by omega, hks, hmod⟩

private lemma isPrimeB_of_prime {p : ℕ} (hp : p.Prime) : isPrimeB p = true := by
  by_contra hf
  have hfalse : isPrimeB p = false := Bool.eq_false_iff.mpr hf
  simp only [isPrimeB, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hfalse
  rcases hfalse with h2 | hnd
  · exact h2 hp.two_le
  · obtain ⟨k, hk2, hks, hmod⟩ := noDivFrom_false hnd
    have hdvd : k ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd k hdvd with rfl | rfl
    · omega
    · nlinarith

-- Stage 1: abundancy ceilings and ordered prime support.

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


lemma sorted_support {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (hc : n.primeFactors.card = 6) (h3 : n.factorization 3 = 1) (h5 : 5 ∣ n)
    (h7 : ¬ 7 ∣ n) (h11 : ¬ 11 ∣ n) (h13 : 13 ∣ n) :
    ∃ q r s : ℕ, n.primeFactors.sort = [3, 5, 13, q, r, s] ∧
      17 ≤ q ∧ q < r ∧ r < s := by
  have hlen : n.primeFactors.sort.length = 6 := by simpa using hc
  obtain ⟨a, as, haList, haLen⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨b, bs, hbList, hbLen⟩ := List.length_eq_succ_iff.mp haLen
  obtain ⟨c, q, r, s, hrest⟩ := List.length_eq_four.mp hbLen
  have hs : n.primeFactors.sort = [a, b, c, q, r, s] := by
    rw [← haList, ← hbList, hrest]
  have mem {x : ℕ} (hx : x ∈ [a, b, c, q, r, s]) : x.Prime ∧ x ∣ n ∧ Odd x := by
    have hm : x ∈ n.primeFactors := by simpa only [← hs, Finset.mem_sort] using hx
    have hd := Nat.dvd_of_mem_primeFactors hm
    exact ⟨Nat.prime_of_mem_primeFactors hm, hd, ho.of_dvd_nat hd⟩
  have inSort {x : ℕ} (hp : x.Prime) (hd : x ∣ n) : x ∈ [a, b, c, q, r, s] := by
    rw [← hs, Finset.mem_sort]
    exact Nat.mem_primeFactors.mpr ⟨hp, hd, ha.pos.ne'⟩
  have order := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  rw [hs] at order
  have ha3 : 3 ≤ a := by
    have h := mem (x := a) (by simp)
    obtain ⟨k, hk⟩ := h.2.2
    have := h.1.two_le
    omega
  have hae : a = 3 := (eqHead (inSort Nat.prime_three (threeDvd ha h3)) ha3 order).symm
  subst a
  have hb5 := oddGap (by decide : Odd 3) (mem (x := b) (by simp)).2.2
    ((List.pairwise_cons.mp order).1 b (by simp))
  have h5mem : 5 ∈ [b, c, q, r, s] := by
    simpa using inSort (by decide : Nat.Prime 5) h5
  have hbe : b = 5 := (eqHead h5mem hb5 (List.pairwise_cons.mp order).2).symm
  subst b
  have hc7 := oddGap (by decide : Odd 5) (mem (x := c) (by simp)).2.2
    ((List.pairwise_cons.mp (List.pairwise_cons.mp order).2).1 c (by simp))
  have hc13 : 13 ≤ c := by
    obtain ⟨hpc, hdc, k, hk⟩ := mem (x := c) (by simp)
    have hc7' : c ≠ 7 := fun h => h7 (h ▸ hdc)
    have hc9' : c ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ hpc)
    have hc11' : c ≠ 11 := fun h => h11 (h ▸ hdc)
    omega
  have h13mem : 13 ∈ [c, q, r, s] := by
    simpa using inSort (by decide : Nat.Prime 13) h13
  have order := (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).2
  have hce : c = 13 := (eqHead h13mem hc13 order).symm
  subst c
  have hq := mem (x := q) (by simp)
  have hq15 := oddGap (by decide : Odd 13) hq.2.2 ((List.pairwise_cons.mp order).1 q (by simp))
  have hq17 : 17 ≤ q := by
    have hqne : q ≠ 15 := fun h => (by decide : ¬ Nat.Prime 15) (h ▸ hq.1)
    obtain ⟨k, hk⟩ := hq.2.2
    omega
  have order := (List.pairwise_cons.mp order).2
  exact ⟨q, r, s, hs, hq17, (List.pairwise_cons.mp order).1 r (by simp),
    (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).1 s (by simp)⟩

lemma ceiling_bound {n q r s a b c : ℕ} (ha : n.Abundant)
    (h3 : n.factorization 3 = 1) (hs : n.primeFactors.sort = [3, 5, 13, q, r, s])
    (haq : a ≤ q) (hbr : b ≤ r) (hcs : c ≤ s)
    (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) (hc2 : 2 ≤ c) :
    2 < (65 / 36 : ℚ) * ceiling a * ceiling b * ceiling c := by
  have htail := tailBound n (bs := [5, 13, a, b, c]) (ps := [5, 13, q, r, s])
    (.cons ⟨by decide, le_rfl⟩ (.cons ⟨by decide, le_rfl⟩
      (.cons ⟨ha2, haq⟩ (.cons ⟨hb2, hbr⟩ (.cons ⟨hc2, hcs⟩ .nil)))))
  have hfirst : powerIndex 3 (n.factorization 3) = 4 / 3 := by
    norm_num [h3, powerIndex, Finset.sum_range_succ]
  have hi := Nat.abundant_iff_two_lt_abundancyIndex.mp ha
  rw [sortedIndex ha.pos.ne', hs] at hi
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hfirst] at hi
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at htail
  have hbnd := hi.trans_le (mul_le_mul_of_nonneg_left htail (by norm_num : (0 : ℚ) ≤ 4 / 3))
  have hcalc : (4 / 3 : ℚ) * (ceiling 5 * (ceiling 13 * (ceiling a * (ceiling b * ceiling c)))) =
      (65 / 36 : ℚ) * ceiling a * ceiling b * ceiling c := by
    have h5 : ceiling 5 = 5 / 4 := by norm_num [ceiling]
    have h13 : ceiling 13 = 13 / 12 := by norm_num [ceiling]
    rw [h5, h13]
    ring
  rwa [hcalc] at hbnd

def pairs : List (ℕ × ℕ) :=
  [(17, 19), (17, 23), (17, 29), (17, 31), (17, 37), (17, 41), (17, 43),
   (19, 23), (19, 29), (19, 31), (19, 37), (19, 41), (23, 29), (23, 31)]

def tailLo (r : ℕ) : ℕ :=
  if r = 19 then 23 else if r = 23 then 29 else if r = 29 then 31 else if r = 31 then 37
  else if r = 37 then 41 else if r = 41 then 43 else 47

-- These are safe bounds, not an enumeration of attainable primes.
-- The first two bounds use primitive deficiency, not the ceiling alone.
def tailHi (q r : ℕ) : ℕ :=
  if q = 17 then
    if r = 19 then 12206 else if r = 23 then 13606 else if r = 29 then 152
    else if r = 31 then 113 else if r = 37 then 70 else if r = 41 then 59 else 55
  else if q = 19 then
    if r = 23 then 266 else if r = 29 then 76 else if r = 31 then 65
    else if r = 37 then 48 else 43
  else if r = 29 then 44 else 40

lemma support_mem {n q r s : ℕ} (hs : n.primeFactors.sort = [3, 5, 13, q, r, s])
    {p : ℕ} (hp : p ∈ [3, 5, 13, q, r, s]) : p ∈ n.primeFactors := by
  simpa only [← hs, Finset.mem_sort] using hp

lemma classify_pairs {n q r s : ℕ} (ho : Odd n) (ha : n.Abundant)
    (h3 : n.factorization 3 = 1) (hs : n.primeFactors.sort = [3, 5, 13, q, r, s])
    (hq17 : 17 ≤ q) (hqr : q < r) (hrs : r < s) :
    (q, r) ∈ pairs ∧ tailLo r ≤ s := by
  have hqm := support_mem hs (p := q) (by simp)
  have hrm := support_mem hs (p := r) (by simp)
  have hsm := support_mem hs (p := s) (by simp)
  have hqp := Nat.prime_of_mem_primeFactors hqm
  have hrp := Nat.prime_of_mem_primeFactors hrm
  have hsp := Nat.prime_of_mem_primeFactors hsm
  have hqodd := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hqm)
  have hrodd := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hrm)
  have hsodd := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hsm)
  have hqr2 := oddGap hqodd hrodd hqr
  have hrs2 := oddGap hrodd hsodd hrs
  have hq29 : q < 29 := by
    by_contra! h
    have hr31 : 31 ≤ r := by omega
    have hs37 := primeGeOfGap hsp (show 31 < s by omega) (by decide +kernel : PrimeGap 31 37)
    have hbad := ceiling_bound ha h3 hs h hr31 hs37 (by decide) (by decide) (by decide)
    norm_num [ceiling] at hbad
  have hr47 : r < 47 := by
    by_contra! h
    have hs53 := primeGeOfGap hsp (show 47 < s by omega) (by decide +kernel : PrimeGap 47 53)
    have hbad := ceiling_bound ha h3 hs hq17 h hs53
      (by decide) (by decide) (by decide)
    norm_num [ceiling] at hbad
  have hqc : q = 17 ∨ q = 19 ∨ q = 23 := by
    have hcheck : ∀ k : Fin 29, 17 ≤ k.val → k.val.Prime →
        k.val = 17 ∨ k.val = 19 ∨ k.val = 23 := by decide +kernel
    exact hcheck ⟨q, hq29⟩ hq17 hqp
  have hceil := ceiling_bound ha h3 hs (le_refl q) (le_refl r) hrs2
    (by omega) (by omega) (by omega)
  have hcheck (a : ℕ) (ha : a = 17 ∨ a = 19 ∨ a = 23) :
      ∀ k : Fin 47, a < k.val → k.val.Prime →
        2 < (65 / 36 : ℚ) * ceiling a * ceiling k.val * ceiling (k.val + 2) →
        (a, k.val) ∈ pairs := by
    rcases ha with rfl | rfl | rfl <;> decide +kernel
  have hm := hcheck q hqc ⟨r, hr47⟩ hqr hrp hceil
  have hgaps : ∀ k : Fin 47, k.val.Prime → 19 ≤ k.val → PrimeGap k.val (tailLo k.val) := by
    decide +kernel
  have hr19 : 19 ≤ r := by omega
  exact ⟨hm, primeGeOfGap hsp hrs (hgaps ⟨r, hr47⟩ hrp hr19)⟩

lemma sigma_deficient {n d : ℕ} (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hd : d ∣ n) (hlt : d < n) : sigma 1 d < 2 * d := by
  have hdef := hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at hdef
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma ordCompl3_bounds {n : ℕ} (hn : n ≠ 0) (h3 : n.factorization 3 = 1)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    n = 3 * ordCompl[3] n ∧ sigma 1 (ordCompl[3] n) < 2 * ordCompl[3] n ∧
      sigma 1 n - 2 * n < sigma 1 (ordCompl[3] n) := by
  set m := ordCompl[3] n
  have heq : 3 * m = n := by
    have hh : 3 ^ n.factorization 3 * m = n := Nat.ordProj_mul_ordCompl_eq_self n 3
    rwa [h3, pow_one] at hh
  have hnpos := Nat.pos_of_ne_zero hn
  have hm : sigma 1 m < 2 * m := sigma_deficient hprim ⟨3, by omega⟩ (by omega)
  have hs : sigma 1 n = 4 * sigma 1 m := by
    conv_lhs => rw [← heq]
    have hc : Nat.Coprime 3 m := Nat.coprime_ordCompl Nat.prime_three hn
    rw [isMultiplicative_sigma.map_mul_of_coprime hc]
    have h : sigma 1 3 = 4 := by
      simpa using sigma_one_prime_pow_one Nat.prime_three
    rw [h]
  have hsigpos := sigma_pos 1 m (show m ≠ 0 by omega)
  exact ⟨heq.symm, hm, by omega⟩

-- Stage 2: subset-sum coverage.

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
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

lemma covered_mul_add {D E : Finset ℕ} {p C S T : ℕ}
    (hp : 2 ≤ p) (hC : 1 ≤ C)
    (hdisj : Disjoint D (E.image (p * ·)))
    (hS : ∑ d ∈ D, d = S) (hT : ∑ d ∈ E, d = T)
    (hcovD : Covered D C (S - C))
    (hcovE : Covered E C (T - C))
    (hstep : (p + 2) * C ≤ S + 1)
    (hT_ge : 2 * C ≤ T) :
    Covered (D ∪ E.image (p * ·)) C (S + p * T - C) := by
  have hp_pos : 0 < p := by omega
  have hstep' : p * C + 2 * C ≤ S + 1 := by linarith
  have hS_ge : 2 * C ≤ S := by nlinarith
  have hmul_inj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp_pos h
  have hsum_img : ∀ t : Finset ℕ, ∑ d ∈ t.image (p * ·), d = p * ∑ d ∈ t, d := fun t => by
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h), Finset.mul_sum]
  intro x hxlo hxhi
  by_cases h1 : x ≤ S - C
  · obtain ⟨t, ht, hts⟩ := hcovD x hxlo h1
    exact ⟨t, ht.trans Finset.subset_union_left, hts⟩
  by_cases h2 : p * T + C ≤ x
  · obtain ⟨t, ht, hts⟩ := hcovD (x - p * T) (by omega) (by omega)
    have hdisj' : Disjoint t (E.image (p * ·)) := Disjoint.mono_left ht hdisj
    refine ⟨t ∪ E.image (p * ·), Finset.union_subset_union_left ht, ?_⟩
    rw [Finset.sum_union hdisj', hts, hsum_img, hT]
    omega
  · have hx_ge : p * C + C ≤ x := by omega
    have hx_le : x ≤ p * (T - C) + (S - C) := by
      have h1' : p * T + C ≤ p * (T - C) + (S - C) + 1 := by
        zify [show C ≤ T by omega, show C ≤ S by omega]
        nlinarith
      omega
    set y := min (T - C) ((x - C) / p)
    have hy_lo : C ≤ y := by
      apply le_min (by omega)
      have hcp : C * p ≤ x - C := by rw [mul_comm]; omega
      exact (Nat.le_div_iff_mul_le hp_pos).mpr hcp
    have hy_hi : y ≤ T - C := min_le_left _ _
    have hpy_le : p * y ≤ x - C :=
      (Nat.mul_le_mul_left p (min_le_right _ _)).trans (Nat.mul_div_le (x - C) p)
    set z := x - p * y
    have hz_hi : z ≤ S - C := by
      by_cases hmin : (x - C) / p ≤ T - C
      · have hy_eq : y = (x - C) / p := min_eq_right hmin
        have hmod : (x - C) - p * ((x - C) / p) < p := by
          have := Nat.div_add_mod (x - C) p
          have := Nat.mod_lt (x - C) hp_pos
          omega
        have hp_le : p ≤ S - 2 * C + 1 := by
          have : p ≤ p * C := Nat.le_mul_of_pos_right p hC
          omega
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
      · have hy_eq : y = T - C := min_eq_left (by omega)
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
    obtain ⟨t1, ht1, hts1⟩ := hcovD z (by omega) hz_hi
    obtain ⟨t2, ht2, hts2⟩ := hcovE y hy_lo hy_hi
    have hdisj' : Disjoint t1 (t2.image (p * ·)) :=
      Disjoint.mono ht1 (Finset.image_subset_image ht2) hdisj
    refine ⟨t1 ∪ t2.image (p * ·),
      Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
    rw [Finset.sum_union hdisj', hts1, hsum_img, hts2]
    omega

/-- Lift a covered divisor set `D` of `m` through `p^k` using an auxiliary `p`-free covered set `A`
dividing `m`. Every element stays a proper divisor of `m * p^k`, and the sum grows by at least `p^k`. -/
lemma covered_mul_extend {D A : Finset ℕ} {m p C S SA : ℕ}
    (hp : p.Prime) (hC : 1 ≤ C)
    (hD_dvd : ∀ d ∈ D, d ∣ m ∧ d < m) (hS : ∑ d ∈ D, d = S)
    (hcovD : Covered D C (S - C)) (hS_ge : 2 * C ≤ S)
    (hA_dvd : ∀ a ∈ A, a ∣ m ∧ a < m ∧ ¬ p ∣ a) (hSA : ∑ a ∈ A, a = SA)
    (hcovA : Covered A C (SA - C)) (hstepA : (p + 2) * C ≤ SA + 1) :
    ∀ k : ℕ, ∃ E : Finset ℕ, ∃ SE : ℕ,
      (∀ d ∈ E, d ∣ m * p ^ k ∧ d < m * p ^ k) ∧
      ∑ d ∈ E, d = SE ∧
      p ^ k * S ≤ SE ∧
      Covered E C (SE - C) := by
  intro k
  induction k with
  | zero =>
    exact ⟨D, S, by simpa using hD_dvd, hS, by simp, hcovD⟩
  | succ k ih =>
    obtain ⟨E, SE, hE_dvd, hSE, hSE_ge, hcovE⟩ := ih
    have hdisj : Disjoint A (E.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact (hA_dvd _ hx).2.2 (dvd_mul_right p d)
    have hmul_inj : Function.Injective (p * ·) :=
      fun a b h => Nat.eq_of_mul_eq_mul_left hp.pos h
    have hsum : ∑ d ∈ A ∪ E.image (p * ·), d = SA + p * SE := by
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hmul_inj h),
        ← Finset.mul_sum, hSA, hSE]
    have hSE_ge2C : 2 * C ≤ SE := by
      have hp1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      nlinarith
    refine ⟨A ∪ E.image (p * ·), SA + p * SE, ?_, hsum, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨hd1, hd2, _⟩ := hA_dvd x hx
        refine ⟨dvd_mul_of_dvd_left hd1 _, ?_⟩
        exact lt_of_lt_of_le hd2 (Nat.le_mul_of_pos_right m (pow_pos hp.pos _))
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hd1, hd2⟩ := hE_dvd d hd
        refine ⟨?_, ?_⟩
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact mul_dvd_mul hd1 dvd_rfl
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact Nat.mul_lt_mul_of_pos_right hd2 hp.pos
    · rw [pow_succ']
      calc p * p ^ k * S = p * (p ^ k * S) := by ring
        _ ≤ p * SE := Nat.mul_le_mul_left p hSE_ge
        _ ≤ SA + p * SE := Nat.le_add_left _ _
    · exact covered_mul_add hp.two_le hC hdisj hSA hSE hcovA hcovE hstepA hSE_ge2C

def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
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

def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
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

lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

lemma checkGreedy_sound : ∀ {rest : List ℕ} {D : Finset ℕ} {C S : ℕ},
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

def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insNat x as

def insSort : List ℕ → List ℕ
  | [] => []
  | a :: as => insNat a (insSort as)

def properDivsFromFactors (ps : List ℕ) (m : ℕ) : List ℕ :=
  let all := ps.foldl (fun acc p => acc.flatMap fun x => [x, x * p]) [1]
  insSort (all.filter (· < m))


-- Keep a greedy insertion ordering from the short interval found by the bitset.
-- This ordering lets us insert scaled divisors even when the two layers overlap.
inductive Grow (P : Finset ℕ) : Finset ℕ → Prop
  | start : Grow P P
  | insert {D : Finset ℕ} {d : ℕ} : Grow P D → d ∉ D →
      132 + d ≤ (∑ x ∈ D, x) + 1 → Grow P (insert d D)

lemma Grow.covered {P D : Finset ℕ} (h : Grow P D)
    (hP : Covered P 66 ((∑ x ∈ P, x) - 66)) :
    Covered D 66 ((∑ x ∈ D, x) - 66) := by
  induction h with
  | start => exact hP
  | @insert D d hD hd hb ih =>
    rw [Finset.sum_insert hd, show d + (∑ x ∈ D, x) - 66 = (∑ x ∈ D, x) - 66 + d by omega]
    exact subsetSumIntervalInsert hd ih (by omega)

lemma checkGreedy_grow {P : Finset ℕ} :
    ∀ {rest : List ℕ} {D : Finset ℕ},
      checkGreedy 66 (∑ x ∈ D, x) rest = true →
      rest.Nodup → (∀ d ∈ rest, d ∉ D) → Grow P D → Grow P (D ∪ rest.toFinset)
  | [], _, _, _, _, h => by simpa using h
  | d :: rest, D, hchk, hnd, hdisj, h => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hd : d ∉ D := hdisj d (by simp)
    have hnext : checkGreedy 66 (∑ x ∈ insert d D, x) rest = true := by
      simpa [Finset.sum_insert hd, Nat.add_comm] using hchk.2
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hm
    have hg := checkGreedy_grow hnext hnd' hdisj' (h.insert hd hchk.1)
    have heq : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    rwa [heq] at hg

def baseNumber (q r : ℕ) : ℕ := 3 * 5 * 13 * q * r

def baseDivs (q r : ℕ) : List ℕ := properDivsFromFactors [3, 5, 13, q, r] (baseNumber q r)

def checkBase (q r : ℕ) : Bool :=
  let ds := baseDivs q r
  let pref := ds.take 10
  let S := ds.sum
  strictlyInc ds &&
  ds.all (fun d => baseNumber q r % d == 0 && decide (d < baseNumber q r)) &&
  pref.all (fun d => decide (d ≤ 70)) &&
  decide (57975 ≤ S) &&
  decide (2 * baseNumber q r + 198 ≤ 3 * S) &&
  decide (132 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 66 (pref.sum - 66) &&
  checkGreedy 66 pref.sum (ds.drop 10)

def Extendable (P : Finset ℕ) (m : ℕ) : Prop :=
  ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧ Grow P D ∧
    57975 ≤ ∑ d ∈ D, d ∧ 2 * m + 198 ≤ 3 * ∑ d ∈ D, d

lemma baseSeed {q r : ℕ} (hchk : checkBase q r = true) :
    ∃ P : Finset ℕ, (∀ d ∈ P, d ≤ 70) ∧
      Covered P 66 ((∑ d ∈ P, d) - 66) ∧ Extendable P (baseNumber q r) := by
  set ds := baseDivs q r with hds
  set pref := ds.take 10 with hpref
  set rest := ds.drop 10 with hrest
  simp only [checkBase, ← hds, ← hpref, ← hrest, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨hinc, hdvd⟩, hsmall⟩, hsum⟩, hratio⟩, _⟩, hbits⟩, hgreedy⟩ := hchk
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop 10 ds
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hsumP : ∑ d ∈ pref.toFinset, d = pref.sum := by simpa using List.sum_toFinset id hpnd
  have hsumD : ∑ d ∈ ds.toFinset, d = ds.sum := by simpa using List.sum_toFinset id hnd
  refine ⟨pref.toFinset, fun d hd => hsmall d (List.mem_toFinset.mp hd), ?_, ds.toFinset,
    ?_, ?_, hsumD.symm ▸ hsum, hsumD.symm ▸ hratio⟩
  · rw [hsumP]
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  · intro d hd
    have h := hdvd d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩
  · rw [← hsplit, List.toFinset_append]
    exact checkGreedy_grow (by rwa [hsumP]) hrnd hdisj .start

lemma scale_sum {D : Finset ℕ} {p : ℕ} (hp : 0 < p) :
    ∑ d ∈ D.image (p * ·), d = p * ∑ d ∈ D, d := by
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp h), Finset.mul_sum]

lemma grow_union_of_small {P D E : Finset ℕ} (hD : Grow P D)
    (hsmall : ∀ d ∈ E, 132 + d ≤ (∑ x ∈ D, x) + 1) :
    Grow P (D ∪ E) := by
  induction E using Finset.induction_on with
  | empty => simpa using hD
  | @insert d E _ ih =>
    have hg := ih (fun x hx => hsmall x (Finset.mem_insert_of_mem hx))
    have hd := hsmall d (Finset.mem_insert_self d E)
    have hsum := Finset.sum_le_sum_of_subset (f := id) (Finset.subset_union_left (s₁ := D) (s₂ := E))
    change (∑ x ∈ D, x) ≤ ∑ x ∈ D ∪ E, x at hsum
    rw [Finset.union_insert]
    by_cases hm : d ∈ D ∪ E
    · simpa [Finset.insert_eq_of_mem hm] using hg
    · exact hg.insert hm (by omega)

lemma grow_union_image {P D E : Finset ℕ} {p : ℕ} (hp : 0 < p) (hD : Grow P D)
    (hE : Grow P E) (hsmall : ∀ d ∈ P, 132 + p * d ≤ (∑ x ∈ D, x) + 1) :
    Grow P (D ∪ E.image (p * ·)) := by
  induction hE with
  | start =>
    apply grow_union_of_small hD
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    exact hsmall x hx
  | @insert E d _ _ hstep ih =>
    rw [Finset.image_insert, Finset.union_insert]
    by_cases hd : p * d ∈ D ∪ E.image (p * ·)
    · simpa [Finset.insert_eq_of_mem hd] using ih
    · apply ih.insert hd
      have hsum := Finset.sum_le_sum_of_subset (f := id)
        (Finset.subset_union_right (s₁ := D) (s₂ := E.image (p * ·)))
      change (∑ x ∈ E.image (p * ·), x) ≤ ∑ x ∈ D ∪ E.image (p * ·), x at hsum
      rw [scale_sum hp] at hsum
      have hb := Nat.mul_le_mul_left p hstep
      linarith only [hb, hsum, hp]

lemma extend_once {P : Finset ℕ} {m p : ℕ} (hp : 0 < p) (hp43 : p ≤ 43)
    (hP : ∀ d ∈ P, d ≤ 70) (hm : Extendable P m) : Extendable P (m * p) := by
  obtain ⟨D, hD, hg, hS, hmass⟩ := hm
  have hs : ∀ d ∈ P, 132 + p * d ≤ (∑ x ∈ D, x) + 1 := by
    intro d hd
    have hpd := Nat.mul_le_mul hp43 (hP d hd)
    omega
  let E := D ∪ D.image (p * ·)
  have hSE0 := Finset.sum_le_sum_of_subset (f := id) (show D ⊆ E from Finset.subset_union_left)
  have hSE := Finset.sum_le_sum_of_subset (f := id)
    (show D.image (p * ·) ⊆ E from Finset.subset_union_right)
  change (∑ x ∈ D, x) ≤ ∑ x ∈ E, x at hSE0
  change (∑ x ∈ D.image (p * ·), x) ≤ ∑ x ∈ E, x at hSE
  rw [scale_sum hp] at hSE
  refine ⟨E, ?_, grow_union_image hp hg hg hs, hS.trans hSE0, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hD hd)
      exact Nat.mem_properDivisors.mpr
        ⟨dvd_mul_of_dvd_left h1 _, h2.trans_le (Nat.le_mul_of_pos_right m hp)⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hD hx)
      rw [mul_comm p x]
      exact Nat.mem_properDivisors.mpr
        ⟨mul_dvd_mul h1 dvd_rfl, Nat.mul_lt_mul_of_pos_right h2 hp⟩
  · have hpm := Nat.mul_le_mul_left p hmass
    nlinarith only [hpm, hSE, hp]

lemma extend_pow {P : Finset ℕ} {m p : ℕ} (hp : 0 < p) (hp43 : p ≤ 43)
    (hP : ∀ d ∈ P, d ≤ 70) (hm : Extendable P m) (k : ℕ) :
    Extendable P (m * p ^ k) := by
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    exact extend_once hp hp43 hP ih

set_option maxHeartbeats 800000 in
lemma finish_coverage {P : Finset ℕ} {n m s e : ℕ} (hs : s.Prime) (hfree : ¬ s ∣ m)
    (hn : n = m * s ^ e) (ha : n.Abundant) (h3 : n.factorization 3 = 1)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hP : Covered P 66 ((∑ d ∈ P, d) - 66)) (hm : Extendable P m)
    (hgap : 264 ≤ 2 * m - sigma 1 m) (htail : s * (2 * m - sigma 1 m) < 2 * m)
    (hex : 66 ≤ sigma 1 n - 2 * n) : n.Pseudoperfect := by
  obtain ⟨D, hD, hg, hS, hmass⟩ := hm
  -- For a large fresh prime, its abundance bound grows the available budget with m.
  have hsmall := Nat.mul_le_mul_left s hgap
  have hstep : (s + 2) * 66 ≤ (∑ x ∈ D, x) + 1 := by
    by_cases h3s : 3 ≤ s
    · nlinarith only [hsmall, htail, hmass, h3s]
    · have he : s = 2 := by have := hs.two_le; omega
      subst s
      omega
  have hdvd : ∀ d ∈ D, d ∣ m ∧ d < m := fun _ hd => Nat.mem_properDivisors.mp (hD hd)
  have haux : ∀ d ∈ D, d ∣ m ∧ d < m ∧ ¬ s ∣ d := by
    intro d hd
    obtain ⟨h1, h2⟩ := hdvd d hd
    exact ⟨h1, h2, fun hdvd => hfree (hdvd.trans h1)⟩
  let S : ℕ := ∑ d ∈ D, d
  have hcov : Covered D 66 (S - 66) := hg.covered hP
  have hS_ge : 2 * 66 ≤ S := (by decide : 2 * 66 ≤ 57975).trans hS
  obtain ⟨E, T, hE, _, hT, hcover⟩ := covered_mul_extend
    (D := D) (A := D) (S := S) (SA := S) hs (by decide : 1 ≤ 66)
    hdvd rfl hcov hS_ge haux rfl hcov hstep e
  have hwide : 2 * n + 198 ≤ 3 * T := by
    rw [hn]
    have hmass' : 2 * m + 198 ≤ 3 * S := hmass
    have hmul := Nat.mul_le_mul_left (s ^ e) hmass'
    have hp : 1 ≤ s ^ e := Nat.one_le_pow _ _ hs.pos
    nlinarith only [hmul, hT, hp]
  obtain ⟨hn3, hsu, hex'⟩ := ordCompl3_bounds ha.pos.ne' h3 hprim
  have htop : sigma 1 n - 2 * n ≤ T - 66 := by omega
  obtain ⟨A, hA, hAsum⟩ := hcover _ hex htop
  apply pseudoperfect_of_excess_subset ha _ hAsum
  intro d hd
  rw [hn]
  exact Nat.mem_properDivisors.mpr (hE d (hA hd))

-- Stage 3: exponent boxes with an analytic tail coordinate.

def boxMinN : List (ℕ × ℕ × Bool) → ℕ
  | [] => 1
  | (p, e, _) :: rest => p ^ e * boxMinN rest

def boxMinSig : List (ℕ × ℕ × Bool) → ℕ
  | [] => 1
  | (p, e, _) :: rest => powSum p e * boxMinSig rest

def boxUbNum : List (ℕ × ℕ × Bool) → ℕ
  | [] => 1
  | (p, e, fx) :: rest => (if fx then powSum p e else p) * boxUbNum rest

def boxUbDen : List (ℕ × ℕ × Bool) → ℕ
  | [] => 1
  | (p, e, fx) :: rest => (if fx then p ^ e else p - 1) * boxUbDen rest

def setSlot : List (ℕ × ℕ × Bool) → ℕ → (ℕ × ℕ × Bool) → List (ℕ × ℕ × Bool)
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: setSlot xs i v

def findSmallestUnfixed : ℕ → List (ℕ × ℕ × Bool) → Option (ℕ × ℕ)
  | _, [] => none
  | idx, (p, e, fx) :: rest =>
    let tail := findSmallestUnfixed (idx + 1) rest
    if fx then tail
    else
      let w := p ^ e
      match tail with
      | none => some (idx, w)
      | some (j, wj) => if w ≤ wj then some (idx, w) else some (j, wj)

def BoxFits (f : ℕ → ℕ) (slots : List (ℕ × ℕ × Bool)) : Prop :=
  ∀ s ∈ slots, s.2.1 ≤ f s.1 ∧ (s.2.2 = true → f s.1 = s.2.1)

lemma box_props (f : ℕ → ℕ) :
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
          exact (sigma_prime_pow_mul_pred_lt hp (f p)).le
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

lemma setSlot_split (f : ℕ → ℕ) :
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

lemma boxUbDen_pos : ∀ {slots : List (ℕ × ℕ × Bool)},
    (∀ s ∈ slots, s.1.Prime) → 0 < boxUbDen slots
  | [], _ => by simp [boxUbDen]
  | (p, e, fx) :: rest, hpr => by
    have hp := hpr (p, e, fx) (by simp)
    simp only [boxUbDen]
    refine Nat.mul_pos ?_ (boxUbDen_pos fun x hx => hpr x (by simp [hx]))
    cases fx
    · have := hp.two_le; simp; omega
    · simp; exact pow_pos hp.pos e


-- For a fixed prefix m, put T = sigma m and g = 2*m - T.
-- At exponent one the excess is T - s*g. A positive excess below 66
-- admits at most one s when 66 ≤ g. At higher exponents, deficiency
-- of m*s and abundance of n force s = T/g + 1.
def checkLinear (lo m T : ℕ) : Bool :=
  let g := 2 * m - T
  let p := (T - 1) / g
  if decide (lo ≤ p) && isPrimeB p then decide (T ≤ p * g ∨ p * g + 66 ≤ T) else true

def boundOK (cap m T : ℕ) : Bool :=
  decide (264 ≤ 2 * m - T) && decide (2 * m ≤ (cap + 1) * (2 * m - T))

def tailCut (m T : ℕ) : ℕ := T / (2 * m - T) + 1

def nextCandidate : ℕ → ℕ → ℕ
  | 0, lo => lo
  | k + 1, lo => if isPrimeB lo then lo else nextCandidate k (lo + 1)

lemma nextCandidate_ge (k lo : ℕ) : lo ≤ nextCandidate k lo := by
  induction k generalizing lo with
  | zero => exact le_rfl
  | succ k ih =>
    rw [nextCandidate]
    split
    · exact le_rfl
    · exact (Nat.le_succ lo).trans (ih _)

lemma nextCandidate_le {p : ℕ} (hp : p.Prime) (k : ℕ) {lo : ℕ} (hle : lo ≤ p) :
    nextCandidate k lo ≤ p := by
  induction k generalizing lo with
  | zero => exact hle
  | succ k ih =>
    rw [nextCandidate]
    split
    · exact hle
    · rename_i hn
      apply ih
      by_contra! h
      have he : lo = p := by omega
      exact hn (he ▸ isPrimeB_of_prime hp)

def checkPowers (m T p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, e =>
    let N := m * p ^ e
    let S := T * powSum p e
    if LIMIT ≤ N then true
    else if 2 * N ≤ S then decide (2 * N + 66 ≤ S)
    else checkPowers m T p fuel (e + 1)

def checkExact (cap lo m T : ℕ) : Bool :=
  let p := tailCut m T
  boundOK cap m T &&
    (if decide (lo ≤ p) && decide (p * (2 * m - T) < 2 * m) then
      checkPowers m T p 20 2 else true)

def checkDead (lo : ℕ) (slots : List (ℕ × ℕ × Bool)) : Bool :=
  decide (LIMIT ≤ boxMinN slots * lo) ||
    decide (boxUbNum slots * lo ≤ 2 * boxUbDen slots * (lo - 1))

def checkBox (cap : ℕ) : ℕ → ℕ → List (ℕ × ℕ × Bool) → Bool
  | 0, _, _ => false
  | fuel + 1, lo, slots =>
    let m := boxMinN slots
    let T := boxMinSig slots
    if 2 * m ≤ T then true
    else if checkDead lo slots then true
    else
      let cut := tailCut m T
      let next := nextCandidate 4 (max lo cut)
      (if lo < cut then boundOK cap m T && checkLinear lo m T else true) &&
      (if checkDead next slots then true
       else if slots.all (fun t => t.2.2) then checkExact cap next m T
       else
         match findSmallestUnfixed 0 slots with
         | none => false
         | some (i, _) =>
           match slots[i]? with
           | some (p, e, false) =>
             checkBox cap fuel next (setSlot slots i (p, e, true)) &&
             checkBox cap fuel next (setSlot slots i (p, e + 1, false))
           | _ => false)

structure TailData (n m s a : ℕ) : Prop where
  prime : s.Prime
  exp : 1 ≤ a
  free : ¬ s ∣ m
  eq_mul : n = m * s ^ a
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

lemma TailData.m_pos {n m s a : ℕ} (h : TailData n m s a) : 0 < m := by
  have hp := h.abundant.pos
  rw [h.eq_mul] at hp
  exact Nat.pos_of_mul_pos_right hp

lemma TailData.sigma_mul {n m s a d b : ℕ} (h : TailData n m s a) (hd : d ∣ m) :
    sigma 1 (d * s ^ b) = sigma 1 d * powSum s b := by
  have hc := h.prime.coprime_iff_not_dvd.mpr (fun hs => h.free (hs.trans hd))
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.symm.pow_right b), powSum_eq_sigma h.prime]

lemma TailData.sigma_eq {n m s a : ℕ} (h : TailData n m s a) :
    sigma 1 n = sigma 1 m * powSum s a := by
  conv_lhs => rw [h.eq_mul]
  exact h.sigma_mul dvd_rfl

lemma TailData.eq_of_nondef {n m s a d : ℕ} (h : TailData n m s a)
    (hd : d ∣ n) (hnd : 2 * d ≤ sigma 1 d) : d = n := by
  have hle := Nat.le_of_dvd h.abundant.pos hd
  by_contra hne
  exact (not_le_of_gt (sigma_deficient h.primitive hd (lt_of_le_of_ne hle hne))) hnd

lemma TailData.prefix_deficient {n m s a d : ℕ} (h : TailData n m s a)
    (hd : d ∣ m) : sigma 1 d < 2 * d := by
  have hpow : s ≤ s ^ a := by simpa using Nat.pow_le_pow_right h.prime.pos h.exp
  have hp := h.prime.two_le
  have hlt : m < n := by
    rw [h.eq_mul]
    have := Nat.mul_lt_mul_of_pos_left (show 1 < s ^ a by omega) h.m_pos
    simpa using this
  exact sigma_deficient h.primitive ((dvd_mul_of_dvd_left hd _).trans h.eq_mul.symm.dvd)
    ((Nat.le_of_dvd h.m_pos hd).trans_lt hlt)

lemma TailData.tail_ratio {n m s a : ℕ} (h : TailData n m s a) :
    2 * m * (s - 1) < sigma 1 m * s := by
  have hab := Nat.abundant_iff_sum_divisors.mp h.abundant
  rw [← sigma_one_apply, h.sigma_eq] at hab
  rw [h.eq_mul] at hab
  have hpos : 0 < s - 1 := by have := h.prime.two_le; omega
  have hx := Nat.mul_lt_mul_of_pos_right hab hpos
  have hy := Nat.mul_le_mul_left (sigma 1 m) (sigma_prime_pow_mul_pred_lt h.prime a).le
  rw [← powSum_eq_sigma h.prime] at hy
  apply Nat.lt_of_mul_lt_mul_right (a := s ^ a)
  linarith only [hx, hy]

lemma TailData.tail_gap_lt {n m s a : ℕ} (h : TailData n m s a) :
    s * (2 * m - sigma 1 m) < 2 * m := by
  have hm := h.prefix_deficient (d := m) dvd_rfl
  have hs := h.prime.two_le
  have hh := h.tail_ratio
  zify [hm.le, show 1 ≤ s by omega] at hh ⊢
  linarith only [hh]

def CheckResult (cap n m s : ℕ) : Prop :=
  s ≤ cap ∧ 264 ≤ 2 * m - sigma 1 m ∧ 66 ≤ sigma 1 n - 2 * n

lemma boundOK_sound {n m s a cap : ℕ} (h : TailData n m s a)
    (hb : boundOK cap m (sigma 1 m) = true) : s ≤ cap ∧ 264 ≤ 2 * m - sigma 1 m := by
  simp only [boundOK, Bool.and_eq_true, decide_eq_true_eq] at hb
  refine ⟨?_, hb.1⟩
  by_contra! hcap
  have hh : (cap + 1) * (2 * m - sigma 1 m) ≤ s * (2 * m - sigma 1 m) :=
    Nat.mul_le_mul_right _ hcap
  exact (not_lt_of_ge (hb.2.trans hh)) h.tail_gap_lt

lemma checkLinear_sound {n m s a lo : ℕ} (h : TailData n m s a) (hlo : lo ≤ s)
    (heq : n = m * s) (hgap : 264 ≤ 2 * m - sigma 1 m)
    (hchk : checkLinear lo m (sigma 1 m) = true) : 66 ≤ sigma 1 n - 2 * n := by
  set T := sigma 1 m
  set g := 2 * m - T
  have hdef : T < 2 * m := h.prefix_deficient dvd_rfl
  have hg : 0 < g := by omega
  have hsum : sigma 1 n = T * (s + 1) := by
    conv_lhs => rw [heq, ← pow_one s]
    exact (h.sigma_mul (b := 1) (d := m) dvd_rfl).trans (by simp [powSum]; rfl)
  have hab := Nat.abundant_iff_sum_divisors.mp h.abundant
  rw [← sigma_one_apply, hsum, heq] at hab
  have hg_eq : g + T = 2 * m := by omega
  have hmul := congrArg (s * ·) hg_eq
  have hsg : s * g < T := by linarith only [hmul, hab]
  have hsum' : T * (s + 1) = 2 * (m * s) + (T - s * g) := by
    linarith only [hmul, Nat.sub_add_cancel hsg.le]
  rw [hsum, heq, hsum', Nat.add_sub_cancel_left]
  by_contra! hex
  have hbound : (T - 1) / g = s := by
    apply le_antisymm
    · have hu : T - 1 < (s + 1) * g := by rw [Nat.add_mul, one_mul]; omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hg).mpr hu)
    · exact (Nat.le_div_iff_mul_le hg).mpr (by omega)
  have hc : (if decide (lo ≤ (T - 1) / g) && isPrimeB ((T - 1) / g) then
      decide (T ≤ ((T - 1) / g) * g ∨ ((T - 1) / g) * g + 66 ≤ T) else true) = true := hchk
  rw [hbound] at hc
  simp only [hlo, decide_true, isPrimeB_of_prime h.prime, Bool.and_self, ↓reduceIte,
    decide_eq_true_eq] at hc
  omega

lemma checkPowers_sound {n m s a b fuel : ℕ} (h : TailData n m s a)
    (hn : n < LIMIT) (hba : b ≤ a) (hc : checkPowers m (sigma 1 m) s fuel b = true) :
    66 ≤ sigma 1 n - 2 * n := by
  induction fuel generalizing b with
  | zero => simp [checkPowers] at hc
  | succ fuel ih =>
    have hdiv : m * s ^ b ∣ n := by rw [h.eq_mul]; exact mul_dvd_mul_left _ (pow_dvd_pow s hba)
    have hN := Nat.le_of_dvd h.abundant.pos hdiv
    have hS : sigma 1 (m * s ^ b) = sigma 1 m * powSum s b := h.sigma_mul dvd_rfl
    rw [checkPowers, if_neg (show ¬ LIMIT ≤ m * s ^ b by omega)] at hc
    by_cases hnd : 2 * (m * s ^ b) ≤ sigma 1 m * powSum s b
    · rw [if_pos hnd] at hc
      have hsame := h.eq_of_nondef hdiv (by rwa [hS])
      simp only [decide_eq_true_eq] at hc
      rw [← hsame, hS]
      omega
    · rw [if_neg hnd] at hc
      apply ih _ hc
      by_contra! hlt
      have he : b = a := by omega
      subst b
      have hab := Nat.abundant_iff_sum_divisors.mp h.abundant
      rw [← sigma_one_apply, h.sigma_eq, h.eq_mul] at hab
      omega

lemma checkExact_sound {n m s a lo cap : ℕ} (h : TailData n m s a)
    (hn : n < LIMIT) (hlo : lo ≤ s) (hcut : tailCut m (sigma 1 m) ≤ s)
    (hc : checkExact cap lo m (sigma 1 m) = true) : CheckResult cap n m s := by
  simp only [checkExact, Bool.and_eq_true] at hc
  obtain ⟨hcap, hgap⟩ := boundOK_sound h hc.1
  have htail := h.tail_gap_lt
  set T := sigma 1 m
  set g := 2 * m - T
  have hg : 0 < g := by omega
  have hg_eq : g + T = 2 * m := by
    have hdef : T < 2 * m := h.prefix_deficient dvd_rfl
    omega
  have hc_eq : s = tailCut m T := by
    apply le_antisymm _ hcut
    have hs : 1 ≤ s := h.prime.pos
    have hh : (s - 1) * g ≤ T := by
      have h1 : (s - 1) * g + g = s * g := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hs]
      omega
    have hq := (Nat.le_div_iff_mul_le hg).mpr hh
    change s ≤ T / g + 1
    omega
  have he : 2 ≤ a := by
    by_contra! hlt
    have ha := h.exp
    have h1 : a = 1 := by omega
    have hab := Nat.abundant_iff_sum_divisors.mp h.abundant
    rw [← sigma_one_apply, h.sigma_eq, h.eq_mul, h1, pow_one, powSum] at hab
    simp only [powSum, one_mul] at hab
    have hmul := congrArg (s * ·) hg_eq
    have hh : s * g ≤ T := by linarith only [hmul, hab]
    have hq := (Nat.le_div_iff_mul_le hg).mpr hh
    change T / g + 1 ≤ s at hcut
    omega
  have hb : checkPowers m T s 20 2 = true := by
    have hh := hc.2
    rw [← hc_eq] at hh
    simpa only [hlo, htail, decide_true, Bool.and_eq_true, and_self, ↓reduceIte] using hh
  exact ⟨hcap, hgap, checkPowers_sound h hn he hb⟩

lemma ratio_mono {U V lo s : ℕ} (hlo : 0 < lo) (hs : lo ≤ s)
    (h : U * lo ≤ V * (lo - 1)) : U * s ≤ V * (s - 1) := by
  have huv : U ≤ V := by
    apply Nat.le_of_mul_le_mul_right _ hlo
    exact h.trans (Nat.mul_le_mul_left V (by omega))
  calc
    U * s = U * lo + U * (s - lo) := by rw [← Nat.mul_add, Nat.add_sub_of_le hs]
    _ ≤ V * (lo - 1) + V * (s - lo) := Nat.add_le_add h (Nat.mul_le_mul_right _ huv)
    _ = V * (s - 1) := by rw [← Nat.mul_add, show lo - 1 + (s - lo) = s - 1 by omega]

structure BoxWitness (f : ℕ → ℕ) (slots : List (ℕ × ℕ × Bool)) (m : ℕ) : Prop where
  order : slots.Pairwise (fun a b => a.1 < b.1)
  primes : ∀ s ∈ slots, s.1.Prime
  fits : BoxFits f slots
  num_eq : (slots.map fun s => s.1 ^ f s.1).prod = m
  sig_eq : (slots.map fun s => sigma 1 (s.1 ^ f s.1)).prod = sigma 1 m

lemma BoxWitness.props {f : ℕ → ℕ} {slots : List (ℕ × ℕ × Bool)} {m : ℕ}
    (h : BoxWitness f slots m) :
    boxMinN slots ∣ m ∧ sigma 1 (boxMinN slots) = boxMinSig slots ∧
      sigma 1 m * boxUbDen slots ≤ m * boxUbNum slots := by
  simpa only [h.num_eq, h.sig_eq] using box_props f h.order h.primes h.fits

lemma BoxWitness.split_at {f : ℕ → ℕ} {slots : List (ℕ × ℕ × Bool)} {m i p e : ℕ}
    (h : BoxWitness f slots m) (hget : slots[i]? = some (p, e, false)) :
    BoxWitness f (setSlot slots i (p, e, true)) m ∨
      BoxWitness f (setSlot slots i (p, e + 1, false)) m := by
  obtain ⟨hpw1, hpr1, hpw2, hpr2, hmap1, hmap2, hfit⟩ :=
    setSlot_split f hget h.order h.primes h.fits
  have hprod {l : List (ℕ × ℕ × Bool)} (g : ℕ → ℕ)
      (heq : l.map Prod.fst = slots.map Prod.fst) :
      (l.map fun s => g s.1).prod = (slots.map fun s => g s.1).prod := by
    simpa only [List.map_map, Function.comp_def] using congrArg (fun t : List ℕ => (t.map g).prod) heq
  rcases hfit with hb | hb
  · exact Or.inl ⟨hpw1, hpr1, hb, (hprod (fun p => p ^ f p) hmap1).trans h.num_eq,
      (hprod (fun p => sigma 1 (p ^ f p)) hmap1).trans h.sig_eq⟩
  · exact Or.inr ⟨hpw2, hpr2, hb, (hprod (fun p => p ^ f p) hmap2).trans h.num_eq,
      (hprod (fun p => sigma 1 (p ^ f p)) hmap2).trans h.sig_eq⟩

lemma boxMinN_of_fixed (f : ℕ → ℕ) :
    ∀ {slots : List (ℕ × ℕ × Bool)}, slots.all (fun t => t.2.2) = true →
      BoxFits f slots → boxMinN slots = (slots.map fun s => s.1 ^ f s.1).prod
  | [], _, _ => rfl
  | (p, e, b) :: tail, h, hf => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hes : f p = e := (hf (p, e, b) (by simp)).2 h.1
    simp only [boxMinN, List.map_cons, List.prod_cons]
    rw [← hes, boxMinN_of_fixed f h.2 (fun t ht => hf t (by simp [ht]))]

lemma checkDead_sound {n m s a lo : ℕ} {f : ℕ → ℕ} {slots : List (ℕ × ℕ × Bool)}
    (h : TailData n m s a) (hn : n < LIMIT) (hlo : lo ≤ s) (hlo0 : 0 < lo)
    (hw : BoxWitness f slots m) (hc : checkDead lo slots = true) : False := by
  obtain ⟨hdiv, _, hratio⟩ := hw.props
  simp only [checkDead, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with hbig | hloidx
  · have hm := Nat.le_of_dvd h.m_pos hdiv
    have hs : s ≤ s ^ a := by simpa using Nat.pow_le_pow_right h.prime.pos h.exp
    have hh := Nat.mul_le_mul hm (hlo.trans hs)
    rw [← h.eq_mul] at hh
    omega
  · have hu := ratio_mono hlo0 hlo hloidx
    have hx := Nat.mul_lt_mul_of_pos_right h.tail_ratio (boxUbDen_pos hw.primes)
    have hy := Nat.mul_le_mul_right s hratio
    have hz := Nat.mul_le_mul_left m hu
    linarith only [hx, hy, hz]

lemma TailData.bottom_eq {n m s a M : ℕ} (h : TailData n m s a) (hM : M ∣ m)
    (hs : s < tailCut M (sigma 1 M)) : M = m ∧ n = m * s := by
  have hdef := h.prefix_deficient hM
  have hg : 0 < 2 * M - sigma 1 M := by omega
  have hle : s ≤ sigma 1 M / (2 * M - sigma 1 M) := by unfold tailCut at hs; omega
  have hmul := (Nat.le_div_iff_mul_le hg).mp hle
  have hpow : s ∣ s ^ a := by simpa using pow_dvd_pow s h.exp
  have hdiv : M * s ∣ n := by rw [h.eq_mul]; exact mul_dvd_mul hM hpow
  have hsig : sigma 1 (M * s) = sigma 1 M * (s + 1) := by
    conv_lhs => rw [← pow_one s]
    exact (h.sigma_mul (b := 1) hM).trans (by simp [powSum])
  have he : M * s = n := h.eq_of_nondef hdiv (by
    rw [hsig]
    have hz := congrArg (s * ·) (show (2 * M - sigma 1 M) + sigma 1 M = 2 * M by omega)
    linarith only [hmul, hz])
  have hh : m * s ≤ M * s := by
    rw [he, h.eq_mul]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (pow_pos h.prime.pos _) hpow)
  have hSame := le_antisymm (Nat.le_of_dvd h.m_pos hM) (Nat.le_of_mul_le_mul_right hh h.prime.pos)
  exact ⟨hSame, by simpa only [hSame] using he.symm⟩

set_option maxHeartbeats 800000 in
lemma checkBox_sound {n m s a cap : ℕ} (h : TailData n m s a) (hn : n < LIMIT) :
    ∀ {fuel lo : ℕ} {slots : List (ℕ × ℕ × Bool)}, 0 < lo → lo ≤ s →
      BoxWitness n.factorization slots m → checkBox cap fuel lo slots = true →
      CheckResult cap n m s
  | 0, _, _, _, _, _, hc => by simp [checkBox] at hc
  | fuel + 1, lo, slots, hlo0, hlo, hw, hc => by
    obtain ⟨hd, hsig, _⟩ := hw.props
    have hb := h.prefix_deficient hd
    rw [hsig] at hb
    rw [checkBox] at hc
    dsimp only at hc
    rw [if_neg (not_le.mpr hb)] at hc
    by_cases hd0 : checkDead lo slots = true
    · exact (checkDead_sound h hn hlo hlo0 hw hd0).elim
    rw [if_neg hd0] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hupper, hrest⟩ := hc
    by_cases hs : s < tailCut (boxMinN slots) (boxMinSig slots)
    · rw [if_pos (hlo.trans_lt hs)] at hupper
      rw [← hsig] at hs hupper
      obtain ⟨hm, he⟩ := h.bottom_eq hd hs
      rw [hm] at hupper
      simp only [Bool.and_eq_true] at hupper
      obtain ⟨hbnd, hlin⟩ := hupper
      obtain ⟨hcap, hgap⟩ := boundOK_sound h hbnd
      exact ⟨hcap, hgap, checkLinear_sound h hlo he hgap hlin⟩
    let cut := tailCut (boxMinN slots) (boxMinSig slots)
    let next := nextCandidate 4 (max lo cut)
    have hcut : cut ≤ s := by omega
    have hnlo : next ≤ s := nextCandidate_le h.prime 4 (max_le hlo hcut)
    have hnext0 : 0 < next := hlo0.trans_le ((le_max_left _ _).trans (nextCandidate_ge _ _))
    change (if checkDead next slots then true else _) = true at hrest
    by_cases hdead : checkDead next slots = true
    · exact (checkDead_sound h hn hnlo hnext0 hw hdead).elim
    rw [if_neg hdead] at hrest
    by_cases hfixed : slots.all (fun t => t.2.2) = true
    · rw [if_pos hfixed] at hrest
      have hmin := (boxMinN_of_fixed n.factorization hfixed hw.fits).trans hw.num_eq
      have hsig' : boxMinSig slots = sigma 1 m := hsig.symm.trans (congrArg (sigma 1) hmin)
      change checkExact cap next (boxMinN slots) (boxMinSig slots) = true at hrest
      change tailCut (boxMinN slots) (boxMinSig slots) ≤ s at hcut
      rw [hmin, hsig'] at hrest hcut
      exact checkExact_sound h hn hnlo hcut hrest
    rw [if_neg hfixed] at hrest
    cases hpick : findSmallestUnfixed 0 slots with
    | none => simp [hpick] at hrest
    | some pick =>
      obtain ⟨i, w⟩ := pick
      simp only [hpick] at hrest
      cases hget : slots[i]? with
      | none => simp [hget] at hrest
      | some slot =>
        obtain ⟨p, e, b⟩ := slot
        cases b with
        | true => simp [hget] at hrest
        | false =>
          simp only [hget, Bool.and_eq_true] at hrest
          rcases hw.split_at hget with hfix | hbump
          · exact checkBox_sound h hn hnext0 hnlo hfix hrest.1
          · exact checkBox_sound h hn hnext0 hnlo hbump hrest.2

def initSlots (q r : ℕ) : List (ℕ × ℕ × Bool) :=
  [(3, 1, true), (5, 1, false), (13, 1, false), (q, 1, false), (r, 1, false)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma checked_17_19 :
    checkBase 17 19 = true ∧ checkBox (tailHi 17 19) 32 (tailLo 19) (initSlots 17 19) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma checked_17_23 :
    checkBase 17 23 = true ∧ checkBox (tailHi 17 23) 32 (tailLo 23) (initSlots 17 23) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma checked_17_29 :
    checkBase 17 29 = true ∧ checkBox (tailHi 17 29) 32 (tailLo 29) (initSlots 17 29) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma checked_17_31 :
    checkBase 17 31 = true ∧ checkBox (tailHi 17 31) 32 (tailLo 31) (initSlots 17 31) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma checked_17_37 :
    checkBase 17 37 = true ∧ checkBox (tailHi 17 37) 32 (tailLo 37) (initSlots 17 37) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma checked_17_41 :
    checkBase 17 41 = true ∧ checkBox (tailHi 17 41) 32 (tailLo 41) (initSlots 17 41) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma checked_17_43 :
    checkBase 17 43 = true ∧ checkBox (tailHi 17 43) 32 (tailLo 43) (initSlots 17 43) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma checked_19_23 :
    checkBase 19 23 = true ∧ checkBox (tailHi 19 23) 32 (tailLo 23) (initSlots 19 23) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma checked_19_29 :
    checkBase 19 29 = true ∧ checkBox (tailHi 19 29) 32 (tailLo 29) (initSlots 19 29) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma checked_19_31 :
    checkBase 19 31 = true ∧ checkBox (tailHi 19 31) 32 (tailLo 31) (initSlots 19 31) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma checked_19_37 :
    checkBase 19 37 = true ∧ checkBox (tailHi 19 37) 32 (tailLo 37) (initSlots 19 37) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma checked_19_41 :
    checkBase 19 41 = true ∧ checkBox (tailHi 19 41) 32 (tailLo 41) (initSlots 19 41) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma checked_23_29 :
    checkBase 23 29 = true ∧ checkBox (tailHi 23 29) 32 (tailLo 29) (initSlots 23 29) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma checked_23_31 :
    checkBase 23 31 = true ∧ checkBox (tailHi 23 31) 32 (tailLo 31) (initSlots 23 31) = true := by
  decide +kernel

lemma pairChecks {q r : ℕ} (h : (q, r) ∈ pairs) :
    r ≤ 43 ∧ checkBase q r = true ∧ checkBox (tailHi q r) 32 (tailLo r) (initSlots q r) = true := by
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by decide, checked_17_19⟩
  · exact ⟨by decide, checked_17_23⟩
  · exact ⟨by decide, checked_17_29⟩
  · exact ⟨by decide, checked_17_31⟩
  · exact ⟨by decide, checked_17_37⟩
  · exact ⟨by decide, checked_17_41⟩
  · exact ⟨by decide, checked_17_43⟩
  · exact ⟨by decide, checked_19_23⟩
  · exact ⟨by decide, checked_19_29⟩
  · exact ⟨by decide, checked_19_31⟩
  · exact ⟨by decide, checked_19_37⟩
  · exact ⟨by decide, checked_19_41⟩
  · exact ⟨by decide, checked_23_29⟩
  · exact ⟨by decide, checked_23_31⟩

lemma sigma_list_prod {ps : List ℕ} (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, Nat.Prime p) (f : ℕ → ℕ) :
    sigma 1 ((ps.map fun p => p ^ f p).prod) = (ps.map fun p => sigma 1 (p ^ f p)).prod := by
  rw [← List.prod_toFinset _ hnd, ← List.prod_toFinset _ hnd]
  apply sigma_prod_coprime
  intro p hp q hq hne
  exact ((Nat.coprime_primes (hpr p (List.mem_toFinset.mp hp))
    (hpr q (List.mem_toFinset.mp hq))).mpr hne).pow _ _

lemma pow_eq_one_mul {p e : ℕ} (h : 1 ≤ e) : p ^ e = p * p ^ (e - 1) := by
  conv_lhs => rw [show e = (e - 1) + 1 by omega]
  rw [pow_succ']

set_option maxHeartbeats 900000 in
lemma finish_case {n q r s : ℕ} (hn : n < LIMIT) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (h3 : n.factorization 3 = 1)
    (hsort : n.primeFactors.sort = [3, 5, 13, q, r, s])
    (hq17 : 17 ≤ q) (hqr : q < r) (hrs : r < s)
    (hpairs : (q, r) ∈ pairs) (hslo : tailLo r ≤ s) : n.Pseudoperfect := by
  let f := n.factorization
  let ps : List ℕ := [3, 5, 13, q, r]
  let m := (ps.map fun p => p ^ f p).prod
  have hmem {p : ℕ} (hp : p ∈ ps) : p ∈ n.primeFactors := by
    apply support_mem hsort
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    tauto
  have hpPr : ∀ p ∈ ps, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors (hmem hp)
  have hf : ∀ p ∈ ps, 1 ≤ f p := fun p hp =>
    (hpPr p hp).factorization_pos_of_dvd ha.pos.ne' (Nat.dvd_of_mem_primeFactors (hmem hp))
  have hsm := support_mem hsort (p := s) (by simp)
  have hsp := Nat.prime_of_mem_primeFactors hsm
  have hse : 1 ≤ f s := hsp.factorization_pos_of_dvd ha.pos.ne' (Nat.dvd_of_mem_primeFactors hsm)
  have hq : q.Prime := hpPr q (by simp [ps])
  have hr : r.Prime := hpPr r (by simp [ps])
  have htotal : (ps ++ [s]).Pairwise (· < ·) := by
    change ([3, 5, 13, q, r, s] : List ℕ).Pairwise (· < ·)
    rw [← hsort]
    exact List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  have horder : ps.Pairwise (· < ·) := (List.pairwise_append.mp htotal).1
  have hnd : ps.Nodup := horder.imp Nat.ne_of_lt
  have hn_eq : n = m * s ^ f s := by
    have he := Nat.prod_primeFactors_pow_factorization ha.pos.ne'
    rw [← Finset.sort_toFinset n.primeFactors (· ≤ ·),
      List.prod_toFinset _ (Finset.sort_nodup n.primeFactors (· ≤ ·)), hsort] at he
    calc n = ((ps ++ [s]).map fun p => p ^ f p).prod := he
      _ = m * s ^ f s := by simp [m, List.prod_append]
  have hscop : s.Coprime m := by
    change s.Coprime (ps.map fun p => p ^ f p).prod
    rw [← List.prod_toFinset _ hnd]
    apply Nat.Coprime.prod_right
    intro p hp
    have hpl := List.mem_toFinset.mp hp
    have hlt : p < s := by
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hpl
      rcases hpl with rfl | rfl | rfl | rfl | rfl <;> omega
    exact ((Nat.coprime_primes hsp (hpPr p hpl)).mpr (Ne.symm hlt.ne)).pow_right _
  have htail : TailData n m s (f s) := ⟨hsp, hse, hsp.coprime_iff_not_dvd.mp hscop, hn_eq, ha, hprim⟩
  obtain ⟨hr43, hbase, hbox⟩ := pairChecks hpairs
  have hw : BoxWitness f (initSlots q r) m := by
    refine ⟨?_, ?_, ?_, rfl, (sigma_list_prod hnd hpPr f).symm⟩
    · have horder' : ((initSlots q r).map Prod.fst).Pairwise (· < ·) := horder
      simpa only [List.pairwise_map] using horder'
    · intro slot hint
      apply hpPr slot.1
      exact List.mem_map_of_mem (f := Prod.fst) hint
    · intro slot hint
      simp only [initSlots, List.mem_cons, List.not_mem_nil, or_false] at hint
      rcases hint with rfl | rfl | rfl | rfl | rfl
      · simp [f, h3]
      · exact ⟨hf 5 (by simp [ps]), by simp⟩
      · exact ⟨hf 13 (by simp [ps]), by simp⟩
      · exact ⟨hf q (by simp [ps]), by simp⟩
      · exact ⟨hf r (by simp [ps]), by simp⟩
  have hlo0 : 0 < tailLo r := by unfold tailLo; split_ifs <;> decide
  obtain ⟨_, hgap, hex⟩ := checkBox_sound htail hn hlo0 hslo hw hbox
  obtain ⟨P, hPsmall, hPcover, hsmall⟩ := baseSeed hbase
  have h5 := extend_pow (p := 5) (by decide) (by decide) hPsmall hsmall (f 5 - 1)
  have h13 := extend_pow (p := 13) (by decide) (by decide) hPsmall h5 (f 13 - 1)
  have hmq := extend_pow hq.pos (by omega : q ≤ 43) hPsmall h13 (f q - 1)
  have hmr := extend_pow hr.pos hr43 hPsmall hmq (f r - 1)
  have hm : Extendable P m := by
    have hm_eq : m = baseNumber q r * 5 ^ (f 5 - 1) * 13 ^ (f 13 - 1) *
        q ^ (f q - 1) * r ^ (f r - 1) := by
      simp only [m, ps, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have hf3 : f 3 = 1 := h3
      rw [hf3, pow_one,
        pow_eq_one_mul (hf 5 (by simp [ps])), pow_eq_one_mul (hf 13 (by simp [ps])),
        pow_eq_one_mul (hf q (by simp [ps])), pow_eq_one_mul (hf r (by simp [ps]))]
      unfold baseNumber
      ac_rfl
    rwa [hm_eq]
  exact finish_coverage hsp htail.free hn_eq ha h3 hprim hPcover hm hgap htail.tail_gap_lt hex

end OMA.OddWeirdSix13

open OMA.OddWeirdSix13 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H1_R1.H3 := by
  intro n hn ho ha hprim hc h3 h5 h7 h11 h13 _
  obtain ⟨q, r, s, hsort, hq, hqr, hrs⟩ := sorted_support ho ha hc h3 h5 h7 h11 h13
  obtain ⟨hpairs, hslo⟩ := classify_pairs ho ha h3 hsort hq hqr hrs
  exact finish_case hn ha hprim h3 hsort hq hqr hrs hpairs hslo
