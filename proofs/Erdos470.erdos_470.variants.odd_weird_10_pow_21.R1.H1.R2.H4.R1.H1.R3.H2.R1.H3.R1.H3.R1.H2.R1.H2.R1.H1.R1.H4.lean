import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
Proof of H4 of reduction
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1`:
`closes [(3,3,false),(13,1,false),(17,1,false),(23,1,false)] 33 6 (10^21) and`
`closes [(3,3,false),(13,1,false),(17,1,false),(23,1,false),(31,1,false)] 39 5 (10^21)`.

Both conjuncts are instances of a single unified 10-prime family
`n = 3^e1 * 13^e2 * 17^e3 * 23^e4 * p5^e5 * p6^e6 * p7^e7 * p8^e8 * p9^e9 * p10^e10 < 10^21`
with `3 <= e1`, `(p5 = 31 or 37 <= p5)`, and `41 <= p6 < p7 < p8 < p9 < p10`:
1. Base `137241 = 27 * 13 * 17 * 23` covers `[39, 104640]` (verified by an O(1) bitmask equality
   in `decide +kernel`), lifted via `mul_lift_iter` on `3, 13, 17, 23` and `lift_prime_pow` on
   `p5..p10` (with elementary `n < 10^21` upper bounds on each `p_k`), closing all `E >= 39`.
2. For `E < 39`, `n < 10^21` forces at least two of `e6..e10` to be odd, giving `4 | sigma(n)` and
   `E % 4 = 2`. Divisors of `137241` cover all `E < 39, E % 4 = 2` outside `{2, 6, 38}`.
   Hence `9 nmid sigma(n)` (forcing `e3` even, `e3 >= 2`), and `13, 17, 23, p5..p9 nmid sigma(M)`.
   A tiny unified `decide +kernel` scan (`checkSmallE_ok`, 5822 nodes, 126 candidates) using a
   generic `allOddLoop` rules out all `E < 39`.
-/

namespace Erdos470Conj10P

open ArithmeticFunction Finset

private abbrev LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Basic powSum, sigma, ratio peeling, parity, and pseudoperfect helpers -/

private def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

private lemma powSum_eq_sum_range (p e : ℕ) :
    powSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powSum]
  | succ k ih =>
    rw [powSum, ih, Finset.sum_mul, Finset.sum_range_succ' (n := k + 1)]
    simp only [pow_zero]
    congr 1

private lemma sigma_one_apply_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = powSum p e := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map, powSum_eq_sum_range]
  simp

private lemma powSum_pos (p e : ℕ) : 0 < powSum p e := by
  cases e <;> simp [powSum]

private lemma powSum_add_pow (p k : ℕ) :
    powSum p (k + 1) = powSum p k + p ^ (k + 1) := by
  rw [powSum_eq_sum_range, powSum_eq_sum_range, Finset.sum_range_succ]

private lemma pow_le_powSum (p e : ℕ) : p ^ e ≤ powSum p e := by
  rw [powSum_eq_sum_range]
  exact Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self e))

private lemma powSum_mul_pred_lt (p e : ℕ) (hp : 2 ≤ p) :
    powSum p e * (p - 1) < p * p ^ e := by
  induction e with
  | zero => simp [powSum]; omega
  | succ k ih =>
    rw [powSum]
    have h1 : (powSum p k * p + 1) * (p - 1) = powSum p k * (p - 1) * p + (p - 1) := by ring
    have h2 : powSum p k * (p - 1) + 1 ≤ p * p ^ k := ih
    have h3 : (powSum p k * (p - 1) + 1) * p ≤ p * p ^ k * p := Nat.mul_le_mul_right p h2
    have h4 : p * p ^ (k + 1) = p * p ^ k * p := by ring
    have h5 : (powSum p k * (p - 1) + 1) * p = powSum p k * (p - 1) * p + p := by ring
    omega

private lemma powSum_ratio_le {p e q : ℕ} (hp : p.Prime) (hq2 : 2 ≤ q) (hqp : q ≤ p) :
    powSum p e * (q - 1) ≤ p ^ e * q := by
  have hlt := powSum_mul_pred_lt p e hp.two_le
  have hcross : (q - 1) * p ≤ (p - 1) * q := by
    have h1 : (q - 1) * p + p = q * p := by cases q with | zero => omega | succ q' => simp; ring
    have h2 : (p - 1) * q + q = p * q := by
      cases p with | zero => have := hp.two_le; omega | succ p' => simp; ring
    nlinarith
  have h1 : powSum p e * (q - 1) * p ≤ p ^ e * q * p := by
    calc powSum p e * (q - 1) * p = powSum p e * ((q - 1) * p) := by ring
      _ ≤ powSum p e * ((p - 1) * q) := Nat.mul_le_mul_left _ hcross
      _ = (powSum p e * (p - 1)) * q := by ring
      _ ≤ (p * p ^ e) * q := Nat.mul_le_mul_right q (le_of_lt hlt)
      _ = p ^ e * q * p := by ring
  exact Nat.le_of_mul_le_mul_right h1 hp.pos

private lemma mul_ratio_step {A B p e q : ℕ} (hp : p.Prime) (hq2 : 2 ≤ q) (hqp : q ≤ p)
    (h : A * p ^ e < B * powSum p e) : A * (q - 1) < B * q := by
  have r := powSum_ratio_le (e := e) hp hq2 hqp
  have hlt : A * (q - 1) * p ^ e < B * q * p ^ e := by
    calc A * (q - 1) * p ^ e = (A * p ^ e) * (q - 1) := by ring
      _ < (B * powSum p e) * (q - 1) := Nat.mul_lt_mul_of_pos_right h (by omega)
      _ = B * (powSum p e * (q - 1)) := by ring
      _ ≤ B * (p ^ e * q) := Nat.mul_le_mul_left B r
      _ = B * q * p ^ e := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma peel_ratio {A B M S p e q : ℕ} (hp : p.Prime) (hq2 : 2 ≤ q) (hqp : q ≤ p)
    (h : A * (M * p ^ e) < B * (S * powSum p e)) :
    (A * (q - 1)) * M < (B * q) * S := by
  have h' : (A * M) * p ^ e < (B * S) * powSum p e := by
    have h1 : (A * M) * p ^ e = A * (M * p ^ e) := by ring
    have h2 : (B * S) * powSum p e = B * (S * powSum p e) := by ring
    omega
  have hstep := mul_ratio_step (A := A * M) (B := B * S) (e := e) hp hq2 hqp h'
  have h1 : (A * (q - 1)) * M = A * M * (q - 1) := by ring
  have h2 : (B * q) * S = B * S * q := by ring
  omega

private lemma even_powSum_of_odd {p e : ℕ} (hp : Odd p) (he : Odd e) : 2 ∣ powSum p e := by
  rcases he with ⟨k, rfl⟩
  induction k with
  | zero =>
    change 2 ∣ (1 * p + 1)
    rcases hp with ⟨m, rfl⟩
    exact ⟨m + 1, by ring⟩
  | succ k ih =>
    have heq : powSum p (2 * (k + 1) + 1) = powSum p (2 * k + 1) * (p * p) + (p + 1) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      rw [this, powSum, powSum]; ring
    rw [heq]
    rcases ih with ⟨a, ha⟩
    rcases hp with ⟨m, rfl⟩
    exact ⟨a * ((2 * m + 1) * (2 * m + 1)) + (m + 1), by rw [ha]; ring⟩

private lemma nine_dvd_powSum_17_of_odd {e : ℕ} (he : Odd e) : 9 ∣ powSum 17 e := by
  rcases he with ⟨k, rfl⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have heq : powSum 17 (2 * (k + 1) + 1) = powSum 17 (2 * k + 1) * 289 + 18 := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      rw [this, powSum, powSum]; ring
    rw [heq]
    rcases ih with ⟨a, ha⟩
    exact ⟨a * 289 + 2, by rw [ha]; ring⟩

private lemma sigma_eq_properDivisors_add_self {n : ℕ} (hn0 : n ≠ 0) :
    sigma 1 n = n.properDivisors.sum id + n := by
  have hnm : n ∉ n.properDivisors := by simp [Nat.mem_properDivisors]
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hn0, Finset.sum_insert hnm]
  simp [add_comm]

private lemma abundant_sigma {n : ℕ} (ha : n.Abundant) : 2 * n < sigma 1 n := by
  rw [Nat.Abundant] at ha
  have hn0 : n ≠ 0 := by rintro rfl; simp at ha
  rw [sigma_eq_properDivisors_add_self hn0]
  simp only [id_eq]; omega

private lemma deficient_sigma {d : ℕ} (hd0 : d ≠ 0) (hd : d.Deficient) : sigma 1 d < 2 * d := by
  rw [Nat.Deficient] at hd
  rw [sigma_eq_properDivisors_add_self hd0]
  simp only [id_eq]; omega

private lemma pseudoperfect_of_divisor_sum {n : ℕ} (ha : n.Abundant)
    (hElt : sigma 1 n - 2 * n < n)
    (T : Finset ℕ) (hTsub : T ⊆ n.divisors) (hTsum : T.sum id = sigma 1 n - 2 * n) :
    n.Pseudoperfect := by
  have hn0 : n ≠ 0 := by rw [Nat.Abundant] at ha; rintro rfl; simp at ha
  have hab : 2 * n < sigma 1 n := abundant_sigma ha
  have hsum_pd : n.properDivisors.sum id = sigma 1 n - n := by
    have h := sigma_eq_properDivisors_add_self hn0; omega
  have hTpd : T ⊆ n.properDivisors := by
    intro d hd
    have hd_mem := Nat.mem_divisors.mp (hTsub hd)
    rw [Nat.mem_properDivisors]
    refine ⟨hd_mem.1, ?_⟩
    have hle : d ≤ T.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    omega
  refine ⟨Nat.pos_of_ne_zero hn0, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hadd : (n.properDivisors \ T).sum id + T.sum id = n.properDivisors.sum id :=
    Finset.sum_sdiff hTpd
  simp only [id_eq] at hadd hsum_pd hTsum ⊢
  omega

private lemma cop_p {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : p.Coprime q :=
  (Nat.coprime_primes hp hq).mpr hne

private lemma sigma_prod_9 {p1 p2 p3 p4 p5 p6 p7 p8 p9 e1 e2 e3 e4 e5 e6 e7 e8 e9 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (h56 : p5 < p6) (h67 : p6 < p7) (h78 : p7 < p8) (h89 : p8 < p9) :
    sigma 1 (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) =
    powSum p1 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
  have hcp : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ ea eb, (a ^ ea).Coprime (b ^ eb) :=
    fun ha hb hlt ea eb => ((Nat.coprime_primes ha hb).mpr (ne_of_lt hlt)).pow ea eb
  have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have c12 : (p1 ^ e1).Coprime (p2 ^ e2) := hcp hp1 hp2 h12 e1 e2
  have c3 : (p1 ^ e1 * p2 ^ e2).Coprime (p3 ^ e3) :=
    (hcp hp1 hp3 (by omega) e1 e3).mul_left (hcp hp2 hp3 h23 e2 e3)
  have c4 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3).Coprime (p4 ^ e4) :=
    ((hcp hp1 hp4 (by omega) e1 e4).mul_left (hcp hp2 hp4 (by omega) e2 e4)).mul_left
      (hcp hp3 hp4 h34 e3 e4)
  have c5 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).Coprime (p5 ^ e5) :=
    (((hcp hp1 hp5 (by omega) e1 e5).mul_left (hcp hp2 hp5 (by omega) e2 e5)).mul_left
      (hcp hp3 hp5 (by omega) e3 e5)).mul_left (hcp hp4 hp5 h45 e4 e5)
  have c6 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Coprime (p6 ^ e6) :=
    ((((hcp hp1 hp6 (by omega) e1 e6).mul_left (hcp hp2 hp6 (by omega) e2 e6)).mul_left
      (hcp hp3 hp6 (by omega) e3 e6)).mul_left (hcp hp4 hp6 (by omega) e4 e6)).mul_left
      (hcp hp5 hp6 h56 e5 e6)
  have c7 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6).Coprime (p7 ^ e7) :=
    (((((hcp hp1 hp7 (by omega) e1 e7).mul_left (hcp hp2 hp7 (by omega) e2 e7)).mul_left
      (hcp hp3 hp7 (by omega) e3 e7)).mul_left (hcp hp4 hp7 (by omega) e4 e7)).mul_left
      (hcp hp5 hp7 (by omega) e5 e7)).mul_left (hcp hp6 hp7 h67 e6 e7)
  have c8 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7).Coprime (p8 ^ e8) :=
    ((((((hcp hp1 hp8 (by omega) e1 e8).mul_left (hcp hp2 hp8 (by omega) e2 e8)).mul_left
      (hcp hp3 hp8 (by omega) e3 e8)).mul_left (hcp hp4 hp8 (by omega) e4 e8)).mul_left
      (hcp hp5 hp8 (by omega) e5 e8)).mul_left (hcp hp6 hp8 (by omega) e6 e8)).mul_left
      (hcp hp7 hp8 h78 e7 e8)
  have c9 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).Coprime (p9 ^ e9) :=
    (((((((hcp hp1 hp9 (by omega) e1 e9).mul_left (hcp hp2 hp9 (by omega) e2 e9)).mul_left
      (hcp hp3 hp9 (by omega) e3 e9)).mul_left (hcp hp4 hp9 (by omega) e4 e9)).mul_left
      (hcp hp5 hp9 (by omega) e5 e9)).mul_left (hcp hp6 hp9 (by omega) e6 e9)).mul_left
      (hcp hp7 hp9 (by omega) e7 e9)).mul_left (hcp hp8 hp9 h89 e8 e9)
  rw [hm.map_mul_of_coprime c9, hm.map_mul_of_coprime c8, hm.map_mul_of_coprime c7,
    hm.map_mul_of_coprime c6, hm.map_mul_of_coprime c5, hm.map_mul_of_coprime c4,
    hm.map_mul_of_coprime c3, hm.map_mul_of_coprime c12,
    sigma_one_apply_prime_pow hp1, sigma_one_apply_prime_pow hp2, sigma_one_apply_prime_pow hp3,
    sigma_one_apply_prime_pow hp4, sigma_one_apply_prime_pow hp5, sigma_one_apply_prime_pow hp6,
    sigma_one_apply_prime_pow hp7, sigma_one_apply_prime_pow hp8, sigma_one_apply_prime_pow hp9]

private lemma prime_ge_37 {p : ℕ} (hp : p.Prime) (h : 33 ≤ p) : 37 ≤ p := by
  by_contra hlt; push Not at hlt; interval_cases p <;> norm_num at hp

private lemma prime_ge_41 {p : ℕ} (hp : p.Prime) (h : 39 ≤ p) : 41 ≤ p := by
  by_contra hlt; push Not at hlt; interval_cases p <;> norm_num at hp

private lemma prime_ge_43 {p : ℕ} (hp : p.Prime) (h : 41 < p) : 43 ≤ p := by
  by_contra hlt; push Not at hlt; interval_cases p; norm_num at hp

private lemma prime_ge_47 {p : ℕ} (hp : p.Prime) (h : 43 < p) : 47 ≤ p := by
  by_contra hlt; push Not at hlt; interval_cases p <;> norm_num at hp

private lemma prime_ge_53 {p : ℕ} (hp : p.Prime) (h : 47 < p) : 53 ≤ p := by
  by_contra hlt; push Not at hlt; interval_cases p <;> norm_num at hp

private lemma prime_ge_59 {p : ℕ} (hp : p.Prime) (h : 53 < p) : 59 ≤ p := by
  by_contra hlt; push Not at hlt; interval_cases p <;> norm_num at hp

private lemma odd_prime_ge_add2 {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) : p + 2 ≤ q := by
  rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, rfl⟩; omega

/- ### Part 2: Bitmask subset sums, base cover on 137241 = 27*13*17*23, and ResCovers -/

private def ssBits : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := ssBits ds
    b ||| (b <<< d)

private lemma ssBits_sound : ∀ (ds : List ℕ), ds.Nodup →
    ∀ t, (ssBits ds).testBit t = true →
      ∃ T ⊆ ds.toFinset, T.sum id = t
  | [], _, t, ht => by
    have ht0 : t = 0 := by
      cases t with
      | zero => rfl
      | succ k =>
        have hlt : 1 < 2 ^ (k + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        simp only [ssBits, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt] at ht
        simp at ht
    subst ht0
    exact ⟨∅, Finset.empty_subset _, rfl⟩
  | d :: ds, hnd, t, ht => by
    rw [List.nodup_cons] at hnd
    simp only [ssBits, Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with h1 | h2
    · rcases ssBits_sound ds hnd.2 t h1 with ⟨T, hTsub, hTsum⟩
      exact ⟨T, hTsub.trans (by intro x hx; simp [hx]), hTsum⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      rcases ssBits_sound ds hnd.2 (t - d) h2.2 with ⟨T, hTsub, hTsum⟩
      have hd_not : d ∉ T := fun hdT => hnd.1 (List.mem_toFinset.mp (hTsub hdT))
      refine ⟨insert d T, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_toFinset.mp (hTsub hx'))
      · rw [Finset.sum_insert hd_not, id_eq, hTsum]
        omega

private def Covers (a L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ a.divisors, T.sum id = t

private def divs137241 : List ℕ :=
  [1, 3, 9, 13, 17, 23, 27, 39, 51, 69, 117, 153, 207, 221, 299, 351,
   391, 459, 621, 663, 897, 1173, 1989, 2691, 3519, 5083, 5967, 8073,
   10557, 15249, 45747]

private lemma divs137241_nodup : divs137241.Nodup := by decide
private lemma divs137241_dvd : ∀ d ∈ divs137241, d ∣ 137241 := by decide

private def checkBase137241 : Bool :=
  let b := ssBits divs137241
  let W := 104640 - 39 + 1
  let mask := (1 <<< W) - 1
  ((b >>> 39) &&& mask) == mask

private lemma checkBase137241_ok : checkBase137241 = true := by decide +kernel

private lemma base_covers_137241 : Covers 137241 39 104640 := by
  set W := 104640 - 39 + 1
  have hmask : ((ssBits divs137241 >>> 39) &&& ((1 <<< W) - 1)) = (1 <<< W) - 1 := by
    have h := checkBase137241_ok
    unfold checkBase137241 at h
    exact beq_iff_eq.mp h
  intro t hlo hhi
  have hlt : t - 39 < W := by dsimp [W]; omega
  have h1 : ((1 <<< W) - 1).testBit (t - 39) = true := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hlt
  have h2 : (((ssBits divs137241 >>> 39) &&& ((1 <<< W) - 1)).testBit (t - 39)) = true := by
    rw [hmask]; exact h1
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at h2
  have ht : (ssBits divs137241).testBit t = true := by
    have heq : 39 + (t - 39) = t := by omega
    rw [heq] at h2
    exact h2.1
  rcases ssBits_sound divs137241 divs137241_nodup t ht with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨divs137241_dvd d (List.mem_toFinset.mp (hTsub hd)), by decide⟩

private def ResCovers (u p R : ℕ) : Prop :=
  ∀ r < p, ∃ c ≤ R, c % p = r ∧ ∃ T ⊆ u.divisors, T.sum id = c

private lemma resCovers_mono_dvd {u v p R : ℕ} (hv0 : v ≠ 0) (hdvd : u ∣ v)
    (hrc : ResCovers u p R) : ResCovers v p R := by
  intro r hr
  rcases hrc r hr with ⟨c, hcR, hcmod, T, hTsub, hTsum⟩
  exact ⟨c, hcR, hcmod, T, hTsub.trans (Nat.divisors_subset_of_dvd hv0 hdvd), hTsum⟩

private def checkResBits (ds : List ℕ) (p R : ℕ) : Bool :=
  let b := ssBits ds
  (List.range p).all fun r =>
    (List.range (R / p + 1)).any fun k =>
      decide (r + k * p ≤ R) && b.testBit (r + k * p)

private lemma resCovers_of_checkResBits {u p R : ℕ} {ds : List ℕ}
    (hu0 : u ≠ 0) (hnd : ds.Nodup) (hdvd : ∀ d ∈ ds, d ∣ u)
    (hok : checkResBits ds p R = true) : ResCovers u p R := by
  intro r hr
  have h1 := List.all_eq_true.mp hok r (List.mem_range.mpr hr)
  rcases List.any_eq_true.mp h1 with ⟨k, _, hk⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  rcases ssBits_sound ds hnd (r + k * p) hk.2 with ⟨T, hTsub, hTsum⟩
  refine ⟨r + k * p, hk.1, ?_, T, ?_, hTsum⟩
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp (hTsub hd)), hu0⟩

private def divsRes3 : List ℕ := [1, 13]
private def divsRes13 : List ℕ := [1, 3, 9, 17, 23, 27]
private def divsRes17 : List ℕ := [1, 3, 9, 13, 23, 27]
private def divsRes23 : List ℕ := [1, 3, 9, 13, 17, 27, 39, 51]

private lemma resCovers_3 : ResCovers (13 * 17 * 23) 3 14 :=
  resCovers_of_checkResBits (ds := divsRes3) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_13 : ResCovers (27 * 17 * 23) 13 43 :=
  resCovers_of_checkResBits (ds := divsRes13) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_17 : ResCovers (27 * 13 * 23) 17 43 :=
  resCovers_of_checkResBits (ds := divsRes17) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_23 : ResCovers (27 * 13 * 17) 23 61 :=
  resCovers_of_checkResBits (ds := divsRes23) (by decide) (by decide) (by decide) (by decide +kernel)

/- ### Part 3: Generic mul_lift_iter, lift_prime_pow, and covers_M4 -/

private lemma mul_lift_step {u p k L U R : ℕ} (hu0 : u ≠ 0) (hp : p.Prime)
    (hcop : u.Coprime p) (hrc : ResCovers u p R)
    (hLU : p * L + R ≤ U)
    (hcov : Covers (u * p ^ k) L U) :
    Covers (u * p ^ (k + 1)) L (p * U) := by
  have hp_pos : 0 < p := hp.pos
  have hup_ne : u * p ^ (k + 1) ≠ 0 := Nat.mul_ne_zero hu0 (pow_ne_zero _ hp.ne_zero)
  intro t hL hU
  by_cases hle : t ≤ U
  · rcases hcov t hL hle with ⟨T, hTsub, hTsum⟩
    exact ⟨T, hTsub.trans (Nat.divisors_subset_of_dvd hup_ne ⟨p, by ring⟩), hTsum⟩
  · push Not at hle
    rcases hrc (t % p) (Nat.mod_lt t hp_pos) with ⟨c, hcR, hcmod, T1, hT1sub, hT1sum⟩
    have hc_le : c ≤ t := by omega
    have hdvd_tc : p ∣ (t - c) := by
      have h1 : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
      have h2 : c = p * (c / p) + c % p := (Nat.div_add_mod c p).symm
      refine ⟨t / p - c / p, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    set x := (t - c) / p
    have htx : c + p * x = t := by
      have hmul : p * x = t - c := Nat.mul_div_cancel' hdvd_tc; omega
    have hxL : L ≤ x := Nat.le_of_mul_le_mul_left (by omega : p * L ≤ p * x) hp_pos
    have hxU : x ≤ U := Nat.le_of_mul_le_mul_left (by omega : p * x ≤ p * U) hp_pos
    rcases hcov x hxL hxU with ⟨T2, hT2sub, hT2sum⟩
    set T2' := T2.image (p * ·)
    have hT1_sub' : T1 ⊆ (u * p ^ (k + 1)).divisors :=
      hT1sub.trans (Nat.divisors_subset_of_dvd hup_ne (dvd_mul_right u _))
    have hT2'_sub : T2' ⊆ (u * p ^ (k + 1)).divisors := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
      have hd_dvd : d ∣ u * p ^ k := (Nat.mem_divisors.mp (hT2sub hd)).1
      refine Nat.mem_divisors.mpr ⟨?_, hup_ne⟩
      rcases hd_dvd with ⟨q, hq⟩
      exact ⟨q, by calc u * p ^ (k + 1) = p * (u * p ^ k) := by ring
        _ = p * (d * q) := by rw [hq]
        _ = (p * d) * q := by ring⟩
    have hdisj : Disjoint T1 T2' := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy2 with ⟨d, _, rfl⟩
      have hy_dvd : p * d ∣ u := (Nat.mem_divisors.mp (hT1sub hy1)).1
      have hp_dvd_u : p ∣ u := dvd_trans (dvd_mul_right p d) hy_dvd
      have h1 : p ∣ Nat.gcd u p := Nat.dvd_gcd hp_dvd_u (dvd_refl p)
      rw [hcop.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub' hT2'_sub, ?_⟩
    rw [Finset.sum_union hdisj, hT1sum]
    have hsum2 : T2'.sum id = p * x := by
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp_pos h)]
      simp only [id_eq] at hT2sum ⊢; rw [← Finset.mul_sum, hT2sum]
    rw [hsum2, htx]

private lemma mul_lift_iter {u p k L U R : ℕ} (hu0 : u ≠ 0) (hp : p.Prime)
    (hcop : u.Coprime p) (hrc : ResCovers u p R)
    (hLU : p * L + R ≤ U)
    (hcov : Covers (u * p ^ k) L U) :
    ∀ j, Covers (u * p ^ (k + j)) L (p ^ j * U) := by
  intro j
  induction j with
  | zero => simpa using hcov
  | succ j ih =>
    have hp1 : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
    have hLU' : p * L + R ≤ p ^ j * U := le_trans hLU (Nat.le_mul_of_pos_left U hp1)
    have hstep := mul_lift_step hu0 hp hcop hrc hLU' ih
    have heq1 : u * p ^ (k + (j + 1)) = u * p ^ (k + j + 1) := by ring
    have heq2 : p ^ (j + 1) * U = p * (p ^ j * U) := by ring
    rwa [heq1, heq2]

private lemma lift_prime_pow {a p L SA : ℕ} (ha0 : a ≠ 0) (hp : p.Prime)
    (hcop : a.Coprime p) (hL1 : 1 ≤ L) (hLSA : L ≤ SA)
    (hcond : L * (p + 1) ≤ SA + 1)
    (hcov : Covers a L SA) :
    ∀ e, Covers (a * p ^ e) L (SA * powSum p e) := by
  intro e
  induction e with
  | zero => simpa [powSum] using hcov
  | succ k ih =>
    set M := SA * powSum p k
    set q := p ^ (k + 1)
    have hq_pos : 0 < q := pow_pos hp.pos _
    have hne : a * p ^ (k + 1) ≠ 0 := Nat.mul_ne_zero ha0 (pow_ne_zero _ hp.ne_zero)
    have hgoal_eq : SA * powSum p (k + 1) = M + SA * q := by rw [powSum_add_pow, mul_add]
    rw [hgoal_eq]
    have hLp : L * p ≤ SA := by
      have : L * p + L = L * (p + 1) := by ring
      omega
    have hLqL : q * L + L ≤ M + 1 := by
      cases k with
      | zero =>
        change p ^ 1 * L + L ≤ SA * powSum p 0 + 1
        simp only [pow_one, powSum, mul_one]; linarith
      | succ k' =>
        have hmul : L * p ^ (k' + 2) ≤ SA * p ^ (k' + 1) := by
          calc L * p ^ (k' + 2) = (L * p) * p ^ (k' + 1) := by ring
            _ ≤ SA * p ^ (k' + 1) := Nat.mul_le_mul_right _ hLp
        have hps_ge : p ^ (k' + 1) + 1 ≤ powSum p (k' + 1) := by
          rw [powSum_add_pow]; have := powSum_pos p k'; omega
        have hM_ge : SA * p ^ (k' + 1) + SA ≤ M := by
          calc SA * p ^ (k' + 1) + SA = SA * (p ^ (k' + 1) + 1) := by ring
            _ ≤ SA * powSum p (k' + 1) := Nat.mul_le_mul_left SA hps_ge
        have hqL : q * L = L * p ^ (k' + 2) := by dsimp [q]; ring
        omega
    have hLq : L + q ≤ M + 1 := by
      have : q ≤ q * L := Nat.le_mul_of_pos_right q hL1; omega
    intro t hL hU
    by_cases hle : t ≤ M
    · rcases ih t hL hle with ⟨T, hTsub, hTsum⟩
      exact ⟨T, hTsub.trans (Nat.divisors_subset_of_dvd hne ⟨p, by ring⟩), hTsum⟩
    · push Not at hle
      set x := min SA ((t - L) / q)
      have hx_le_SA : x ≤ SA := min_le_left _ _
      have hx_ge_L : L ≤ x := by
        apply le_min hLSA
        rw [Nat.le_div_iff_mul_le hq_pos]
        have : L * q = q * L := mul_comm L q; omega
      have hqx_le : q * x ≤ t - L := by
        have h1 : x ≤ (t - L) / q := min_le_right _ _
        calc q * x ≤ q * ((t - L) / q) := Nat.mul_le_mul_left q h1
          _ ≤ t - L := Nat.mul_div_le (t - L) q
      have hqx_ge : t - M ≤ q * x := by
        by_cases hcase : SA ≤ (t - L) / q
        · have hx_eq : x = SA := min_eq_left hcase
          rw [hx_eq]; have : q * SA = SA * q := mul_comm q SA; omega
        · push Not at hcase
          have hx_eq : x = (t - L) / q := min_eq_right (le_of_lt hcase)
          rw [hx_eq]
          have hmod := Nat.mod_lt (t - L) hq_pos
          have hdiv := Nat.div_add_mod (t - L) q
          omega
      rcases ih (t - q * x) (by omega) (by omega) with ⟨T1, hT1sub, hT1sum⟩
      rcases hcov x hx_ge_L hx_le_SA with ⟨T2, hT2sub, hT2sum⟩
      set T2' := T2.image (q * ·)
      have hT1_sub' : T1 ⊆ (a * p ^ (k + 1)).divisors :=
        hT1sub.trans (Nat.divisors_subset_of_dvd hne ⟨p, by ring⟩)
      have hT2'_sub : T2' ⊆ (a * p ^ (k + 1)).divisors := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
        have hd_dvd : d ∣ a := (Nat.mem_divisors.mp (hT2sub hd)).1
        refine Nat.mem_divisors.mpr ⟨?_, hne⟩
        rcases hd_dvd with ⟨r, hr⟩
        exact ⟨r, by calc a * p ^ (k + 1) = (d * r) * q := by rw [hr]
          _ = (q * d) * r := by ring⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.mp hy2 with ⟨d, _, rfl⟩
        have hy_dvd : q * d ∣ a * p ^ k := (Nat.mem_divisors.mp (hT1sub hy1)).1
        have hq_dvd : p ^ (k + 1) ∣ a * p ^ k := dvd_trans (dvd_mul_right q d) hy_dvd
        have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
        have hp_dvd_a : p ∣ a := by
          rcases hq_dvd with ⟨r, hr⟩
          have hr' : p ^ k * a = p ^ k * (p * r) := by
            calc p ^ k * a = a * p ^ k := mul_comm _ _
              _ = p ^ (k + 1) * r := hr
              _ = p ^ k * (p * r) := by ring
          exact ⟨r, Nat.eq_of_mul_eq_mul_left hpk_pos hr'⟩
        have h1 : p ∣ Nat.gcd a p := Nat.dvd_gcd hp_dvd_a (dvd_refl p)
        rw [hcop.gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub' hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum]
      have hsum2 : T2'.sum id = q * x := by
        rw [Finset.sum_image (fun u _ v _ h => Nat.eq_of_mul_eq_mul_left hq_pos h)]
        simp only [id_eq] at hT2sum ⊢; rw [← Finset.mul_sum, hT2sum]
      rw [hsum2]; omega

private lemma covers_M4 {e1 e2 e3 e4 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) :
    let M4 := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4
    ∃ SA4, Covers M4 39 SA4 ∧ 104640 ≤ SA4 ∧ 3 * M4 ≤ 4 * SA4 := by
  have hp3 : Nat.Prime 3 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hp23 : Nat.Prime 23 := by decide
  set a0 := 13 * 17 * 23
  have hcov0 : Covers (a0 * 3 ^ 3) 39 104640 := by
    have : a0 * 3 ^ 3 = 137241 := by decide
    rw [this]; exact base_covers_137241
  have hcov1 : Covers (a0 * 3 ^ e1) 39 (3 ^ (e1 - 3) * 104640) := by
    have h := mul_lift_iter (u := a0) (p := 3) (k := 3) (L := 39) (U := 104640) (R := 14)
      (by decide) hp3 (by decide) resCovers_3 (by decide) hcov0 (e1 - 3)
    have : 3 + (e1 - 3) = e1 := by omega
    rwa [this] at h
  set SA1 := 3 ^ (e1 - 3) * 104640
  have hSA1_ge : 104640 ≤ SA1 := Nat.le_mul_of_pos_left 104640 (pow_pos (by decide) _)
  set a1 := 3 ^ e1 * 17 * 23
  have ha1_ne : a1 ≠ 0 := by positivity
  have hcop1 : a1.Coprime 13 :=
    (((by decide : Nat.Coprime 3 13).pow_left e1).mul_left (by decide)).mul_left (by decide)
  have hrc1 : ResCovers a1 13 43 := by
    refine resCovers_mono_dvd ha1_ne ?_ resCovers_13
    have hd3 : 27 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 3), by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
      _ = 27 * 3 ^ (e1 - 3) := by ring⟩
    exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right hd3 17) 23
  have hcov1' : Covers (a1 * 13 ^ 1) 39 SA1 := by
    have : a1 * 13 ^ 1 = a0 * 3 ^ e1 := by dsimp [a1, a0]; ring
    rw [this]; exact hcov1
  have hcov2 : Covers (a1 * 13 ^ e2) 39 (13 ^ (e2 - 1) * SA1) := by
    have h := mul_lift_iter (u := a1) (p := 13) (k := 1) (L := 39) (U := SA1) (R := 43)
      ha1_ne hp13 hcop1 hrc1 (by omega) hcov1' (e2 - 1)
    have : 1 + (e2 - 1) = e2 := by omega
    rwa [this] at h
  set SA2 := 13 ^ (e2 - 1) * SA1
  have hSA2_ge : 104640 ≤ SA2 := le_trans hSA1_ge (Nat.le_mul_of_pos_left SA1 (pow_pos (by decide) _))
  set a2 := 3 ^ e1 * 13 ^ e2 * 23
  have ha2_ne : a2 ≠ 0 := by positivity
  have hcop2 : a2.Coprime 17 :=
    (((by decide : Nat.Coprime 3 17).pow_left e1).mul_left ((by decide : Nat.Coprime 13 17).pow_left e2)).mul_left (by decide)
  have hrc2 : ResCovers a2 17 43 := by
    refine resCovers_mono_dvd ha2_ne ?_ resCovers_17
    have hd3 : 27 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 3), by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
      _ = 27 * 3 ^ (e1 - 3) := by ring⟩
    exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul hd3 (dvd_pow_self 13 (by omega))) 23
  have hcov2' : Covers (a2 * 17 ^ 1) 39 SA2 := by
    have : a2 * 17 ^ 1 = a1 * 13 ^ e2 := by dsimp [a2, a1]; ring
    rw [this]; exact hcov2
  have hcov3 : Covers (a2 * 17 ^ e3) 39 (17 ^ (e3 - 1) * SA2) := by
    have h := mul_lift_iter (u := a2) (p := 17) (k := 1) (L := 39) (U := SA2) (R := 43)
      ha2_ne hp17 hcop2 hrc2 (by omega) hcov2' (e3 - 1)
    have : 1 + (e3 - 1) = e3 := by omega
    rwa [this] at h
  set SA3 := 17 ^ (e3 - 1) * SA2
  have hSA3_ge : 104640 ≤ SA3 := le_trans hSA2_ge (Nat.le_mul_of_pos_left SA2 (pow_pos (by decide) _))
  set a3 := 3 ^ e1 * 13 ^ e2 * 17 ^ e3
  have ha3_ne : a3 ≠ 0 := by positivity
  have hcop3 : a3.Coprime 23 :=
    (((by decide : Nat.Coprime 3 23).pow_left e1).mul_left ((by decide : Nat.Coprime 13 23).pow_left e2)).mul_left
      ((by decide : Nat.Coprime 17 23).pow_left e3)
  have hrc3 : ResCovers a3 23 61 := by
    refine resCovers_mono_dvd ha3_ne ?_ resCovers_23
    have hd3 : 27 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 3), by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
      _ = 27 * 3 ^ (e1 - 3) := by ring⟩
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hd3 (dvd_pow_self 13 (by omega))) (dvd_pow_self 17 (by omega))
  have hcov3' : Covers (a3 * 23 ^ 1) 39 SA3 := by
    have : a3 * 23 ^ 1 = a2 * 17 ^ e3 := by dsimp [a3, a2]; ring
    rw [this]; exact hcov3
  have hcov4 : Covers (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4) 39 (23 ^ (e4 - 1) * SA3) := by
    have h := mul_lift_iter (u := a3) (p := 23) (k := 1) (L := 39) (U := SA3) (R := 61)
      ha3_ne hp23 hcop3 hrc3 (by omega) hcov3' (e4 - 1)
    have : 1 + (e4 - 1) = e4 := by omega
    rwa [this] at h
  set M4 := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4
  set SA4 := 23 ^ (e4 - 1) * SA3
  have hSA4_ge : 104640 ≤ SA4 := le_trans hSA3_ge (Nat.le_mul_of_pos_left SA3 (pow_pos (by decide) _))
  have hM4_ratio : 3 * M4 ≤ 4 * SA4 := by
    have hM4_eq : M4 = 137241 * (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 17 ^ (e3 - 1) * 23 ^ (e4 - 1)) := by
      have h1 : 3 ^ e1 = 27 * 3 ^ (e1 - 3) := by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
        _ = 27 * 3 ^ (e1 - 3) := by ring
      have h2 : 13 ^ e2 = 13 * 13 ^ (e2 - 1) := by calc 13 ^ e2 = 13 ^ (1 + (e2 - 1)) := by congr 1; omega
        _ = 13 * 13 ^ (e2 - 1) := by ring
      have h3 : 17 ^ e3 = 17 * 17 ^ (e3 - 1) := by calc 17 ^ e3 = 17 ^ (1 + (e3 - 1)) := by congr 1; omega
        _ = 17 * 17 ^ (e3 - 1) := by ring
      have h4 : 23 ^ e4 = 23 * 23 ^ (e4 - 1) := by calc 23 ^ e4 = 23 ^ (1 + (e4 - 1)) := by congr 1; omega
        _ = 23 * 23 ^ (e4 - 1) := by ring
      dsimp [M4]; rw [h1, h2, h3, h4]; ring
    have hSA4_eq : SA4 = 104640 * (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 17 ^ (e3 - 1) * 23 ^ (e4 - 1)) := by
      dsimp [SA4, SA3, SA2, SA1]; ring
    rw [hM4_eq, hSA4_eq]
    have hbase : 3 * 137241 ≤ 4 * 104640 := by decide
    have := Nat.mul_le_mul_right (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 17 ^ (e3 - 1) * 23 ^ (e4 - 1)) hbase
    linarith
  exact ⟨SA4, hcov4, hSA4_ge, hM4_ratio⟩

private lemma covers_n_from_39 {p5 p6 p7 p8 p9 p10 : ℕ}
    (e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 : ℕ)
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9) (he10 : 1 ≤ e10)
    (hp5 : p5.Prime) (hp5_ge : 31 ≤ p5)
    (hp6 : p6.Prime) (h56 : p5 < p6) (hp6_ge : 41 ≤ p6)
    (hp7 : p7.Prime) (h67 : p6 < p7) (hp7_ge : 43 ≤ p7)
    (hp8 : p8.Prime) (h78 : p7 < p8) (hp8_ge : 47 ≤ p8)
    (hp9 : p9.Prime) (h89 : p8 < p9) (hp9_ge : 53 ≤ p9)
    (hp10 : p10.Prime) (h910 : p9 < p10)
    (hbound : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT) :
    let n := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10
    ∃ SA10, Covers n 39 SA10 ∧ 3 * n ≤ 4 * SA10 := by
  have hp3 : Nat.Prime 3 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hp23 : Nat.Prime 23 := by decide
  rcases covers_M4 he1 he2 he3 he4 with ⟨SA4, hcov4, hSA4_ge, hM4_ratio⟩
  set M4 := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4
  set M5 := M4 * p5 ^ e5
  set M6 := M5 * p6 ^ e6
  set M7 := M6 * p7 ^ e7
  set M8 := M7 * p8 ^ e8
  set M9 := M8 * p9 ^ e9
  have hpe5 : p5 ≤ p5 ^ e5 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp5.pos he5)
  have hpe6 : p6 ≤ p6 ^ e6 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp6.pos he6)
  have hpe7 : p7 ≤ p7 ^ e7 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp7.pos he7)
  have hpe8 : p8 ≤ p8 ^ e8 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp8.pos he8)
  have hpe9 : p9 ≤ p9 ^ e9 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp9.pos he9)
  have hpe10 : p10 ≤ p10 ^ e10 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp10.pos he10)
  have hM4_ge : 137241 ≤ M4 := by
    have h1 : 27 ≤ 3 ^ e1 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 3) he1)
    have h2 : 13 ≤ 13 ^ e2 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 13) he2)
    have h3 : 17 ≤ 17 ^ e3 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 17) he3)
    have h4 : 23 ≤ 23 ^ e4 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 23) he4)
    exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4)
  have hM5_ge : 4254471 ≤ M5 := le_trans (by decide) (Nat.mul_le_mul hM4_ge (le_trans hp5_ge hpe5))
  have hM6_ge : 174433311 ≤ M6 := le_trans (by decide) (Nat.mul_le_mul hM5_ge (le_trans hp6_ge hpe6))
  have hM7_ge : 7500632373 ≤ M7 := le_trans (by decide) (Nat.mul_le_mul hM6_ge (le_trans hp7_ge hpe7))
  have hM8_ge : 352529721531 ≤ M8 := le_trans (by decide) (Nat.mul_le_mul hM7_ge (le_trans hp8_ge hpe8))
  have hM9_ge : 18684075241143 ≤ M9 := le_trans (by decide) (Nat.mul_le_mul hM8_ge (le_trans hp9_ge hpe9))
  have hcop_M4 : ∀ q, q.Prime → 31 ≤ q → M4.Coprime q := fun q hq hq31 =>
    (((cop_p hp3 hq (by omega)).pow_left e1).mul_left ((cop_p hp13 hq (by omega)).pow_left e2)).mul_left
      ((cop_p hp17 hq (by omega)).pow_left e3) |>.mul_left ((cop_p hp23 hq (by omega)).pow_left e4)
  -- Elementary upper bounds on p5..p10 from n < 10^21
  have hp5_le : p5 ≤ 440 := by
    by_contra hgt; push Not at hgt
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul hM4_ge (le_trans hgt hpe5)) (le_trans (by omega : 441 ≤ p6) hpe6))
      (le_trans (by omega : 441 ≤ p7) hpe7)) (le_trans (by omega : 441 ≤ p8) hpe8))
      (le_trans (by omega : 441 ≤ p9) hpe9)) (le_trans (by omega : 441 ≤ p10) hpe10)
    have hc : LIMIT ≤ 137241 * 441 * 441 * 441 * 441 * 441 * 441 := by decide
    have hbound' : M4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT := hbound
    omega
  have hp6_le : p6 ≤ 748 := by
    by_contra hgt; push Not at hgt
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul hM5_ge (le_trans hgt hpe6)) (le_trans (by omega : 749 ≤ p7) hpe7))
      (le_trans (by omega : 749 ≤ p8) hpe8)) (le_trans (by omega : 749 ≤ p9) hpe9))
      (le_trans (by omega : 749 ≤ p10) hpe10)
    have hc : LIMIT ≤ 4254471 * 749 * 749 * 749 * 749 * 749 := by decide
    have hbound' : M5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT := hbound
    omega
  have hp7_le : p7 ≤ 1547 := by
    by_contra hgt; push Not at hgt
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul hM6_ge (le_trans hgt hpe7)) (le_trans (by omega : 1548 ≤ p8) hpe8))
      (le_trans (by omega : 1548 ≤ p9) hpe9)) (le_trans (by omega : 1548 ≤ p10) hpe10)
    have hc : LIMIT ≤ 174433311 * 1548 * 1548 * 1548 * 1548 := by decide
    have hbound' : M6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT := hbound
    omega
  have hp8_le : p8 ≤ 5108 := by
    by_contra hgt; push Not at hgt
    have hm := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul hM7_ge (le_trans hgt hpe8)) (le_trans (by omega : 5109 ≤ p9) hpe9))
      (le_trans (by omega : 5109 ≤ p10) hpe10)
    have hc : LIMIT ≤ 7500632373 * 5109 * 5109 * 5109 := by decide
    have hbound' : M7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT := hbound
    omega
  have hp9_le : p9 ≤ 53260 := by
    by_contra hgt; push Not at hgt
    have hm := Nat.mul_le_mul (Nat.mul_le_mul hM8_ge (le_trans hgt hpe9)) (le_trans (by omega : 53261 ≤ p10) hpe10)
    have hc : LIMIT ≤ 352529721531 * 53261 * 53261 := by decide
    have hbound' : M8 * p9 ^ e9 * p10 ^ e10 < LIMIT := hbound
    omega
  have hp10_le : p10 ≤ 53521514 := by
    have hm := Nat.mul_le_mul hM9_ge hpe10
    have hbound' : M9 * p10 ^ e10 < 10 ^ 21 := hbound
    omega
  -- Lift p5, p6, p7, p8, p9, p10
  have hM4_ne : M4 ≠ 0 := by omega
  have hcov5 := lift_prime_pow hM4_ne hp5 (hcop_M4 p5 hp5 hp5_ge) (by decide) (by omega) (by omega) hcov4 e5
  set SA5 := SA4 * powSum p5 e5
  have hM5_ratio : 3 * M5 ≤ 4 * SA5 := by
    calc 3 * M5 = (3 * M4) * p5 ^ e5 := by dsimp [M5]; ring
      _ ≤ (4 * SA4) * powSum p5 e5 := Nat.mul_le_mul hM4_ratio (pow_le_powSum p5 e5)
      _ = 4 * SA5 := by dsimp [SA5]; ring
  have hM5_ne : M5 ≠ 0 := by omega
  have hcov6 := lift_prime_pow hM5_ne hp6
    ((hcop_M4 p6 hp6 (by omega)).mul_left ((cop_p hp5 hp6 (by omega)).pow_left e5))
    (by decide) (by omega) (by omega) hcov5 e6
  set SA6 := SA5 * powSum p6 e6
  have hM6_ratio : 3 * M6 ≤ 4 * SA6 := by
    calc 3 * M6 = (3 * M5) * p6 ^ e6 := by dsimp [M6]; ring
      _ ≤ (4 * SA5) * powSum p6 e6 := Nat.mul_le_mul hM5_ratio (pow_le_powSum p6 e6)
      _ = 4 * SA6 := by dsimp [SA6]; ring
  have hM6_ne : M6 ≠ 0 := by omega
  have hcov7 := lift_prime_pow hM6_ne hp7
    (((hcop_M4 p7 hp7 (by omega)).mul_left ((cop_p hp5 hp7 (by omega)).pow_left e5)).mul_left
      ((cop_p hp6 hp7 (by omega)).pow_left e6))
    (by decide) (by omega) (by omega) hcov6 e7
  set SA7 := SA6 * powSum p7 e7
  have hM7_ratio : 3 * M7 ≤ 4 * SA7 := by
    calc 3 * M7 = (3 * M6) * p7 ^ e7 := by dsimp [M7]; ring
      _ ≤ (4 * SA6) * powSum p7 e7 := Nat.mul_le_mul hM6_ratio (pow_le_powSum p7 e7)
      _ = 4 * SA7 := by dsimp [SA7]; ring
  have hM7_ne : M7 ≠ 0 := by omega
  have hcov8 := lift_prime_pow hM7_ne hp8
    ((((hcop_M4 p8 hp8 (by omega)).mul_left ((cop_p hp5 hp8 (by omega)).pow_left e5)).mul_left
      ((cop_p hp6 hp8 (by omega)).pow_left e6)).mul_left ((cop_p hp7 hp8 (by omega)).pow_left e7))
    (by decide) (by omega) (by omega) hcov7 e8
  set SA8 := SA7 * powSum p8 e8
  have hM8_ratio : 3 * M8 ≤ 4 * SA8 := by
    calc 3 * M8 = (3 * M7) * p8 ^ e8 := by dsimp [M8]; ring
      _ ≤ (4 * SA7) * powSum p8 e8 := Nat.mul_le_mul hM7_ratio (pow_le_powSum p8 e8)
      _ = 4 * SA8 := by dsimp [SA8]; ring
  have hM8_ne : M8 ≠ 0 := by omega
  have hcov9 := lift_prime_pow hM8_ne hp9
    (((((hcop_M4 p9 hp9 (by omega)).mul_left ((cop_p hp5 hp9 (by omega)).pow_left e5)).mul_left
      ((cop_p hp6 hp9 (by omega)).pow_left e6)).mul_left ((cop_p hp7 hp9 (by omega)).pow_left e7)).mul_left
      ((cop_p hp8 hp9 (by omega)).pow_left e8))
    (by decide) (by omega) (by omega) hcov8 e9
  set SA9 := SA8 * powSum p9 e9
  have hM9_ratio : 3 * M9 ≤ 4 * SA9 := by
    calc 3 * M9 = (3 * M8) * p9 ^ e9 := by dsimp [M9]; ring
      _ ≤ (4 * SA8) * powSum p9 e9 := Nat.mul_le_mul hM8_ratio (pow_le_powSum p9 e9)
      _ = 4 * SA9 := by dsimp [SA9]; ring
  have hM9_ne : M9 ≠ 0 := by omega
  have hcov10 := lift_prime_pow hM9_ne hp10
    ((((((hcop_M4 p10 hp10 (by omega)).mul_left ((cop_p hp5 hp10 (by omega)).pow_left e5)).mul_left
      ((cop_p hp6 hp10 (by omega)).pow_left e6)).mul_left ((cop_p hp7 hp10 (by omega)).pow_left e7)).mul_left
      ((cop_p hp8 hp10 (by omega)).pow_left e8)).mul_left ((cop_p hp9 hp10 (by omega)).pow_left e9))
    (by decide) (by omega) (by omega) hcov9 e10
  set SA10 := SA9 * powSum p10 e10
  have hn_ratio : 3 * (M9 * p10 ^ e10) ≤ 4 * SA10 := by
    calc 3 * (M9 * p10 ^ e10) = (3 * M9) * p10 ^ e10 := by ring
      _ ≤ (4 * SA9) * powSum p10 e10 := Nat.mul_le_mul hM9_ratio (pow_le_powSum p10 e10)
      _ = 4 * SA10 := by dsimp [SA10]; ring
  exact ⟨SA10, hcov10, hn_ratio⟩

/- ### Part 4: Certified small-E (< 39) elimination via generic allOddLoop -/

private def smallDivs137241 : List ℕ := [1, 3, 9, 13, 17, 23, 27]

private def checkSmallDivs137241 : Bool :=
  let b := ssBits smallDivs137241
  (List.range 39).all fun x =>
    if x % 4 != 2 || x == 2 || x == 6 || x == 38 then true
    else b.testBit x

private lemma checkSmallDivs137241_ok : checkSmallDivs137241 = true := by decide +kernel
private lemma smallDivs137241_nodup : smallDivs137241.Nodup := by decide
private lemma smallDivs137241_dvd : ∀ d ∈ smallDivs137241, d ∣ 137241 := by decide

private lemma small_E_mod4_is_2_6_38 {n E : ℕ} (hn0 : n ≠ 0) (hB : 137241 ∣ n)
    (hElt : E < 39) (hmod4 : E % 4 = 2) (hno : ¬ ∃ T ⊆ n.divisors, T.sum id = E) :
    E = 2 ∨ E = 6 ∨ E = 38 := by
  by_contra hnot
  have h1 := List.all_eq_true.mp checkSmallDivs137241_ok E (List.mem_range.mpr hElt)
  have hcond : (E % 4 != 2 || E == 2 || E == 6 || E == 38) = false := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne]
    push Not at hnot
    exact ⟨⟨⟨hmod4, hnot.1⟩, hnot.2.1⟩, hnot.2.2⟩
  rw [hcond] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  rcases ssBits_sound smallDivs137241 smallDivs137241_nodup E h1 with ⟨T, hTsub, hTsum⟩
  apply hno
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨dvd_trans (smallDivs137241_dvd d (List.mem_toFinset.mp (hTsub hd))) hB, hn0⟩

private def allPow (p limit : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, ps =>
    if limit < pe then true
    else f pe ps && allPow p limit f fuel (pe * p) (ps * p + 1)

private lemma allPow_sound {p limit : ℕ} {f : ℕ → ℕ → Bool} (hp : 1 ≤ p) :
    ∀ fuel e0 e, e0 ≤ e → p ^ e ≤ limit →
      allPow p limit f fuel (p ^ e0) (powSum p e0) = true →
      f (p ^ e) (powSum p e) = true
  | 0, _, _, _, _, h => by simp [allPow] at h
  | fuel + 1, e0, e, hle, hlim, h => by
    have hpe0_le : p ^ e0 ≤ limit := le_trans (Nat.pow_le_pow_right hp hle) hlim
    have hnot : ¬ (limit < p ^ e0) := Nat.not_lt.mpr hpe0_le
    simp only [allPow, hnot, ↓reduceIte, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact h.1
    · have hstep : p ^ e0 * p = p ^ (e0 + 1) := by ring
      have hps : powSum p e0 * p + 1 = powSum p (e0 + 1) := rfl
      rw [hstep, hps] at h
      exact allPow_sound hp fuel (e0 + 1) e hlt hlim h.2

private lemma allPow_sound_1 {p limit : ℕ} {f : ℕ → ℕ → Bool} (hp : 1 ≤ p)
    (fuel e : ℕ) (he : 1 ≤ e) (hlim : p ^ e ≤ limit)
    (h : allPow p limit f fuel p (p + 1) = true) :
    f (p ^ e) (powSum p e) = true := by
  have h1 : p ^ 1 = p := pow_one p
  have h2 : powSum p 1 = p + 1 := by simp [powSum]
  exact allPow_sound hp fuel 1 e he hlim (by rw [h1, h2]; exact h)

private lemma allPow_sound_3_27 {limit : ℕ} {f : ℕ → ℕ → Bool}
    (fuel e : ℕ) (he : 3 ≤ e) (hlim : 3 ^ e ≤ limit)
    (h : allPow 3 limit f fuel 27 40 = true) :
    f (3 ^ e) (powSum 3 e) = true :=
  allPow_sound (by decide : 1 ≤ 3) fuel 3 e he hlim h

private def allEvenPow17 (limit : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, ps =>
    if limit < pe then true
    else f pe ps && allEvenPow17 limit f fuel (pe * 289) (ps * 289 + 18)

private lemma allEvenPow17_sound {limit : ℕ} {f : ℕ → ℕ → Bool} :
    ∀ fuel k0 k, k0 ≤ k → 17 ^ (2 * k) ≤ limit →
      allEvenPow17 limit f fuel (17 ^ (2 * k0)) (powSum 17 (2 * k0)) = true →
      f (17 ^ (2 * k)) (powSum 17 (2 * k)) = true
  | 0, _, _, _, _, h => by simp [allEvenPow17] at h
  | fuel + 1, k0, k, hle, hlim, h => by
    have hpe0_le : 17 ^ (2 * k0) ≤ limit :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 17) (by omega)) hlim
    have hnot : ¬ (limit < 17 ^ (2 * k0)) := Nat.not_lt.mpr hpe0_le
    simp only [allEvenPow17, hnot, ↓reduceIte, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact h.1
    · have hstep : 17 ^ (2 * k0) * 289 = 17 ^ (2 * (k0 + 1)) := by ring
      have hps : powSum 17 (2 * k0) * 289 + 18 = powSum 17 (2 * (k0 + 1)) := by
        have heq : 2 * (k0 + 1) = (2 * k0) + 1 + 1 := by omega
        rw [heq, powSum, powSum]; ring
      rw [hstep, hps] at h
      exact allEvenPow17_sound fuel (k0 + 1) k hlt hlim h.2

private def allOddLoop (stop : ℕ → Bool) (body : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p =>
    if stop p then true
    else body p && allOddLoop stop body fuel (p + 2)

private lemma allOddLoop_sound {stop body : ℕ → Bool} :
    ∀ fuel start k,
      (∀ q, start ≤ q → q ≤ start + 2 * k → stop q = false) →
      allOddLoop stop body fuel start = true →
      body (start + 2 * k) = true
  | 0, _, _, _, h => by simp [allOddLoop] at h
  | fuel + 1, start, k, hnot, h => by
    have h0 : stop start = false := hnot start (le_refl _) (by omega)
    simp only [allOddLoop, h0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have heq : start + 2 * (k' + 1) = (start + 2) + 2 * k' := by omega
      rw [heq] at hnot ⊢
      exact allOddLoop_sound fuel (start + 2) k' (fun q hq1 hq2 => hnot q (by omega) hq2) h.2

private def not357 (p : ℕ) : Bool :=
  p % 3 != 0 && p % 5 != 0 && p % 7 != 0

private lemma prime_ge31_not357 {p : ℕ} (hp : p.Prime) (h31 : 31 ≤ p) : not357 p = true := by
  have hnd : ∀ d, 2 ≤ d → d ≤ 7 → p % d ≠ 0 := by
    intro d hd2 hd7 h0
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  simp only [not357, Bool.and_eq_true, bne_iff_ne]
  exact ⟨⟨hnd 3 (by decide) (by decide), hnd 5 (by decide) (by decide)⟩, hnd 7 (by decide) (by decide)⟩

private def checkP10 (M S p5 p6 p7 p8 p9 : ℕ) : Bool :=
  if 2 * M ≤ S then true
  else
    let D := 2 * M - S
    if 2 * M ≤ D * (p9 + 2) then true
    else if S % 9 == 0 || S % 13 == 0 || S % 17 == 0 || S % 23 == 0 ||
            S % p5 == 0 || S % p6 == 0 || S % p7 == 0 || S % p8 == 0 || S % p9 == 0 then true
    else
      let r := S % D
      (if r == 0 then 39 ≤ D else 39 ≤ r) &&
      allOddLoop (fun p10 => decide (LIMIT ≤ M * (p10 * p10)) || decide (2 * M ≤ D * p10))
        (fun p10 => allPow p10 (LIMIT / M) (fun pe ps =>
          !(2 * M * pe < S * ps && S * ps - 2 * M * pe < 39)) 40 (p10 * p10) (p10 * p10 + p10 + 1))
        200 (p9 + 2)

private lemma checkP10_sound {M S p5 p6 p7 p8 p9 p10 e10 : ℕ}
    (hMpos : 0 < M) (hdef : S < 2 * M)
    (hp9_odd : Odd p9) (hp10 : p10.Prime) (hp10_odd : Odd p10)
    (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hbound : M * p10 ^ e10 < LIMIT)
    (hab : 2 * (M * p10 ^ e10) < S * powSum p10 e10)
    (hnd9 : S % 9 ≠ 0) (hnd13 : S % 13 ≠ 0) (hnd17 : S % 17 ≠ 0) (hnd23 : S % 23 ≠ 0)
    (hnd5 : S % p5 ≠ 0) (hnd6 : S % p6 ≠ 0) (hnd7 : S % p7 ≠ 0) (hnd8 : S % p8 ≠ 0) (hnd9p : S % p9 ≠ 0)
    (hok : checkP10 M S p5 p6 p7 p8 p9 = true) :
    39 ≤ S * powSum p10 e10 - 2 * (M * p10 ^ e10) := by
  set D := 2 * M - S
  have hDpos : 0 < D := by dsimp [D]; omega
  have hDp10 : D * p10 < 2 * M := by
    have hab' : (2 * M) * p10 ^ e10 < S * powSum p10 e10 := by
      have h : (2 * M) * p10 ^ e10 = 2 * (M * p10 ^ e10) := by ring
      exact h.symm ▸ hab
    have h1 := mul_ratio_step (A := 2 * M) (B := S) (e := e10) hp10 hp10.two_le (le_refl p10) hab'
    have h2 : 2 * M * (p10 - 1) + 2 * M = 2 * M * p10 := by
      cases hp10_eq : p10 with | zero => have := hp10.pos; omega | succ q => simp; ring
    have h3 : D * p10 + S * p10 = 2 * M * p10 := by
      have : D + S = 2 * M := by dsimp [D]; omega
      calc D * p10 + S * p10 = (D + S) * p10 := by ring
        _ = 2 * M * p10 := by rw [this]
    omega
  have hDp9 : D * (p9 + 2) < 2 * M := lt_of_le_of_lt (Nat.mul_le_mul_left D h910) hDp10
  have hcond1 : ¬ (2 * M ≤ S) := by omega
  have hcond2 : ¬ (2 * M ≤ D * (p9 + 2)) := by omega
  have hcond3 : (S % 9 == 0 || S % 13 == 0 || S % 17 == 0 || S % 23 == 0 ||
      S % p5 == 0 || S % p6 == 0 || S % p7 == 0 || S % p8 == 0 || S % p9 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hnd9, hnd13⟩, hnd17⟩, hnd23⟩, hnd5⟩, hnd6⟩, hnd7⟩, hnd8⟩, hnd9p⟩
  dsimp only [checkP10] at hok
  simp only [hcond1, ↓reduceIte] at hok
  change (if 2 * M ≤ D * (p9 + 2) then true
    else if (S % 9 == 0 || S % 13 == 0 || S % 17 == 0 || S % 23 == 0 ||
        S % p5 == 0 || S % p6 == 0 || S % p7 == 0 || S % p8 == 0 || S % p9 == 0) = true then true
    else (if (S % D == 0) = true then decide (39 ≤ D) else decide (39 ≤ S % D)) && _) = true at hok
  rw [if_neg hcond2, hcond3] at hok
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
  rcases hok with ⟨h_e1, h_e2⟩
  rcases eq_or_lt_of_le he10 with rfl | he10_ge2
  · have hps1 : powSum p10 1 = p10 + 1 := by simp [powSum]
    rw [hps1, pow_one] at hab ⊢
    set E := S * (p10 + 1) - 2 * (M * p10)
    have hE_eq : E + D * p10 = S := by
      have hDS : D * p10 + S * p10 = 2 * (M * p10) := by
        have : D + S = 2 * M := by dsimp [D]; omega
        calc D * p10 + S * p10 = (D + S) * p10 := by ring
          _ = 2 * M * p10 := by rw [this]
          _ = 2 * (M * p10) := by ring
      have hSp : S * (p10 + 1) = S * p10 + S := by ring
      dsimp [E]; omega
    have hEpos : 0 < E := by dsimp [E]; omega
    have hmod : E % D = S % D := by rw [← hE_eq, Nat.add_mul_mod_self_left]
    by_cases hr0 : S % D = 0
    · have hcond : (S % D == 0) = true := beq_iff_eq.mpr hr0
      rw [hcond] at h_e1
      simp only [↓reduceIte, decide_eq_true_eq] at h_e1
      have hDle : D ≤ E := Nat.le_of_dvd hEpos (Nat.dvd_of_mod_eq_zero (by omega))
      omega
    · have hcond : (S % D == 0) = false := beq_eq_false_iff_ne.mpr hr0
      rw [hcond] at h_e1
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h_e1
      have hle : E % D ≤ E := Nat.mod_le E D
      omega
  · have he10_2 : 2 ≤ e10 := he10_ge2
    have hp10_sq_le : p10 * p10 ≤ p10 ^ e10 := by
      calc p10 * p10 = p10 ^ 2 := by ring
        _ ≤ p10 ^ e10 := Nat.pow_le_pow_right hp10.pos he10_2
    have hsq : M * (p10 * p10) < LIMIT := lt_of_le_of_lt (Nat.mul_le_mul_left M hp10_sq_le) hbound
    obtain ⟨k, hk⟩ : ∃ k, p10 = (p9 + 2) + 2 * k := by
      rcases hp9_odd with ⟨a, rfl⟩; rcases hp10_odd with ⟨b, rfl⟩
      exact ⟨b - a - 1, by omega⟩
    have hnot : ∀ q, p9 + 2 ≤ q → q ≤ (p9 + 2) + 2 * k →
        (decide (LIMIT ≤ M * (q * q)) || decide (2 * M ≤ D * q)) = false := by
      intro q _ hq2
      have hqp : q ≤ p10 := by omega
      have hq_sq : M * (q * q) < LIMIT :=
        lt_of_le_of_lt (Nat.mul_le_mul_left M (Nat.mul_le_mul hqp hqp)) hsq
      have hq_dm : D * q < 2 * M := lt_of_le_of_lt (Nat.mul_le_mul_left D hqp) hDp10
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hall := allOddLoop_sound 200 (p9 + 2) k hnot h_e2
    rw [← hk] at hall
    have hp2_eq : p10 ^ 2 = p10 * p10 := by ring
    have hps2_eq : powSum p10 2 = p10 ^ 2 + p10 + 1 := by simp [powSum]; ring
    rw [← hp2_eq, ← hps2_eq] at hall
    have hlim : p10 ^ e10 ≤ LIMIT / M := (Nat.le_div_iff_mul_le hMpos).mpr (by
      have : p10 ^ e10 * M = M * p10 ^ e10 := mul_comm _ _; omega)
    have hres := allPow_sound hp10.pos 40 2 e10 he10_2 hlim hall
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hres
    have h1 : 2 * M * p10 ^ e10 < S * powSum p10 e10 := by
      have : 2 * M * p10 ^ e10 = 2 * (M * p10 ^ e10) := by ring
      omega
    rcases hres with h | h
    · exact absurd h1 h
    · have : 2 * M * p10 ^ e10 = 2 * (M * p10 ^ e10) := by ring
      omega

private def checkP9 (n8 s8 p5 p6 p7 p8 : ℕ) : Bool :=
  allOddLoop
    (fun p9 => decide (LIMIT ≤ n8 * p9 * (p9 + 2)) ||
      decide (s8 * p9 * (p9 + 2) ≤ 2 * n8 * (p9 - 1) * (p9 + 1)))
    (fun p9 =>
      if !not357 p9 || s8 % p9 == 0 then true
      else allPow p9 (LIMIT / (n8 * (p9 + 2))) (fun pe9 ps9 =>
        checkP10 (n8 * pe9) (s8 * ps9) p5 p6 p7 p8 p9) 15 p9 (p9 + 1))
    80 (p8 + 2)

private def checkP8 (n7 s7 p5 p6 p7 : ℕ) : Bool :=
  allOddLoop
    (fun p8 => decide (LIMIT ≤ n7 * p8 * (p8 + 2) * (p8 + 4)) ||
      decide (s7 * p8 * (p8 + 2) * (p8 + 4) ≤ 2 * n7 * (p8 - 1) * (p8 + 1) * (p8 + 3)))
    (fun p8 =>
      if !not357 p8 || s7 % p8 == 0 then true
      else allPow p8 (LIMIT / (n7 * (p8 + 2) * (p8 + 4))) (fun pe8 ps8 =>
        let n8 := n7 * pe8; let s8 := s7 * ps8
        if s8 % 9 == 0 || s8 % 13 == 0 || s8 % 17 == 0 || s8 % 23 == 0 ||
           s8 % p5 == 0 || s8 % p6 == 0 || s8 % p7 == 0 || s8 % p8 == 0 then true
        else checkP9 n8 s8 p5 p6 p7 p8) 15 p8 (p8 + 1))
    40 (p7 + 2)

private def checkP7 (n6 s6 p5 p6 : ℕ) : Bool :=
  allOddLoop
    (fun p7 => decide (LIMIT ≤ n6 * p7 * (p7 + 2) * (p7 + 4) * (p7 + 6)) ||
      decide (s6 * p7 * (p7 + 2) * (p7 + 4) * (p7 + 6) ≤ 2 * n6 * (p7 - 1) * (p7 + 1) * (p7 + 3) * (p7 + 5)))
    (fun p7 =>
      if !not357 p7 || s6 % p7 == 0 then true
      else allPow p7 (LIMIT / (n6 * (p7 + 2) * (p7 + 4) * (p7 + 6))) (fun pe7 ps7 =>
        let n7 := n6 * pe7; let s7 := s6 * ps7
        if s7 % 9 == 0 || s7 % 13 == 0 || s7 % 17 == 0 || s7 % 23 == 0 ||
           s7 % p5 == 0 || s7 % p6 == 0 || s7 % p7 == 0 then true
        else checkP8 n7 s7 p5 p6 p7) 15 p7 (p7 + 1))
    30 (p6 + 2)

private def checkP6 (n5 s5 p5 : ℕ) : Bool :=
  let start6 := max 41 (p5 + 2)
  allOddLoop
    (fun p6 => decide (LIMIT ≤ n5 * p6 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8)) ||
      decide (s5 * p6 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8) ≤
        2 * n5 * (p6 - 1) * (p6 + 1) * (p6 + 3) * (p6 + 5) * (p6 + 7)))
    (fun p6 =>
      if !not357 p6 || s5 % p6 == 0 then true
      else allPow p6 (LIMIT / (n5 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8))) (fun pe6 ps6 =>
        let n6 := n5 * pe6; let s6 := s5 * ps6
        if s6 % 9 == 0 || s6 % 13 == 0 || s6 % 17 == 0 || s6 % 23 == 0 ||
           s6 % p5 == 0 || s6 % p6 == 0 then true
        else checkP7 n6 s6 p5 p6) 15 p6 (p6 + 1))
    25 start6

private def checkP5 (n4 s4 : ℕ) : Bool :=
  allOddLoop
    (fun p5 => decide (LIMIT ≤ n4 * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10)) ||
      decide (s4 * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10) ≤
        2 * n4 * (p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5) * (p5 + 7) * (p5 + 9)))
    (fun p5 =>
      if !(p5 == 31 || 37 ≤ p5) || !not357 p5 || s4 % p5 == 0 then true
      else
        let p6min := max 41 (p5 + 2)
        allPow p5 (LIMIT / (n4 * p6min * (p6min + 2) * (p6min + 4) * (p6min + 6) * (p6min + 8))) (fun pe5 ps5 =>
          let n5 := n4 * pe5; let s5 := s4 * ps5
          if s5 % 9 == 0 || s5 % 13 == 0 || s5 % 17 == 0 || s5 % 23 == 0 || s5 % p5 == 0 then true
          else checkP6 n5 s5 p5) 15 p5 (p5 + 1))
    25 31

private def checkSmallE : Bool :=
  let maxN4 := LIMIT / (31 * 41 * 43 * 47 * 53 * 59)
  allPow 3 (maxN4 / (13 * 289 * 23)) (fun pe1 ps1 =>
    if ps1 % 9 == 0 || ps1 % 13 == 0 || ps1 % 17 == 0 || ps1 % 23 == 0 then true
    else
    allPow 13 (maxN4 / (pe1 * 289 * 23)) (fun pe2 ps2 =>
      let s2 := ps1 * ps2
      if s2 % 9 == 0 || s2 % 13 == 0 || s2 % 17 == 0 || s2 % 23 == 0 then true
      else
      allEvenPow17 (maxN4 / (pe1 * pe2 * 23)) (fun pe3 ps3 =>
        let s3 := s2 * ps3
        if s3 % 9 == 0 || s3 % 13 == 0 || s3 % 17 == 0 || s3 % 23 == 0 then true
        else
        allPow 23 (maxN4 / (pe1 * pe2 * pe3)) (fun pe4 ps4 =>
          let n4 := pe1 * pe2 * pe3 * pe4
          let s4 := s3 * ps4
          if s4 % 9 == 0 || s4 % 13 == 0 || s4 % 17 == 0 || s4 % 23 == 0 then true
          else checkP5 n4 s4)
          15 23 24)
        10 289 307)
      20 13 14)
    45 27 40

private lemma checkSmallE_ok : checkSmallE = true := by decide +kernel

private lemma mod_ne_zero_of_mul_ndvd {q a b : ℕ} (h : ¬ q ∣ a * b) : a % q ≠ 0 := by
  intro h0
  exact h (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) b)

private lemma checkP9_sound {n8 s8 p5 p6 p7 p8 p9 e9 p10 e10 : ℕ}
    (hn8_pos : 0 < n8)
    (hp8_odd : Odd p8) (hp9 : p9.Prime) (hp9_odd : Odd p9) (hp9_ge : 31 ≤ p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hbound : n8 * p9 ^ e9 * p10 ^ e10 < LIMIT)
    (hdef : s8 * powSum p9 e9 < 2 * (n8 * p9 ^ e9))
    (hab : 2 * (n8 * p9 ^ e9 * p10 ^ e10) < s8 * powSum p9 e9 * powSum p10 e10)
    (hnd : ∀ q ∈ [9, 13, 17, 23, p5, p6, p7, p8, p9], ¬ q ∣ (s8 * powSum p9 e9))
    (hok : checkP9 n8 s8 p5 p6 p7 p8 = true) :
    39 ≤ s8 * powSum p9 e9 * powSum p10 e10 - 2 * (n8 * p9 ^ e9 * p10 ^ e10) := by
  have hpe9 : p9 ≤ p9 ^ e9 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp9.pos he9)
  have hpe10 : p10 ≤ p10 ^ e10 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp10.pos he10)
  have hab' : 2 * (n8 * p9 ^ e9 * p10 ^ e10) < 1 * (s8 * powSum p9 e9 * powSum p10 e10) := by
    simpa only [one_mul] using hab
  obtain ⟨k, hk⟩ : ∃ k, p9 = (p8 + 2) + 2 * k := by
    rcases hp8_odd with ⟨a, rfl⟩; rcases hp9_odd with ⟨b, rfl⟩
    exact ⟨b - a - 1, by omega⟩
  have hnot : ∀ q, p8 + 2 ≤ q → q ≤ (p8 + 2) + 2 * k →
      (decide (LIMIT ≤ n8 * q * (q + 2)) ||
        decide (s8 * q * (q + 2) ≤ 2 * n8 * (q - 1) * (q + 1))) = false := by
    intro q hq1 hq2
    have hqp : q ≤ p9 := by omega
    have hq_lim : n8 * q * (q + 2) < LIMIT := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left n8 (le_trans hqp hpe9)) (le_trans (by omega : q + 2 ≤ p10) hpe10)
      omega
    have hq_ab : 2 * n8 * (q - 1) * (q + 1) < s8 * q * (q + 2) := by
      have t1 := peel_ratio hp10 (by omega : 2 ≤ q + 2) (by omega) hab'
      have t2 := peel_ratio hp9 (by omega : 2 ≤ q) hqp t1
      have hsub : q + 2 - 1 = q + 1 := by omega
      rw [hsub] at t2
      have hL : 2 * n8 * (q - 1) * (q + 1) = 2 * (q + 1) * (q - 1) * n8 := by ring
      have hR : s8 * q * (q + 2) = 1 * (q + 2) * q * s8 := by ring
      omega
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  dsimp only [checkP9] at hok
  have hbody := allOddLoop_sound 80 (p8 + 2) k hnot hok
  rw [← hk] at hbody
  have hskip : (!not357 p9 || s8 % p9 == 0) = false := by
    rw [prime_ge31_not357 hp9 hp9_ge]
    simp only [Bool.not_true, Bool.false_or, beq_eq_false_iff_ne]
    exact mod_ne_zero_of_mul_ndvd (hnd p9 (by simp))
  rw [hskip] at hbody; simp only [Bool.false_eq_true, ↓reduceIte] at hbody
  have hlim : p9 ^ e9 ≤ LIMIT / (n8 * (p9 + 2)) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul_left (n8 * p9 ^ e9) (le_trans h910 hpe10)
      have h1 : p9 ^ e9 * (n8 * (p9 + 2)) = n8 * p9 ^ e9 * (p9 + 2) := by ring
      omega)
  have h10 := allPow_sound_1 hp9.pos 15 e9 he9 hlim hbody
  have hnd_mod : ∀ q ∈ [9, 13, 17, 23, p5, p6, p7, p8, p9], (s8 * powSum p9 e9) % q ≠ 0 :=
    fun q hq h0 => hnd q hq (Nat.dvd_of_mod_eq_zero h0)
  exact checkP10_sound (Nat.mul_pos hn8_pos (pow_pos hp9.pos e9)) hdef hp9_odd hp10 hp10_odd h910 he10
    hbound hab (hnd_mod 9 (by simp)) (hnd_mod 13 (by simp)) (hnd_mod 17 (by simp))
    (hnd_mod 23 (by simp)) (hnd_mod p5 (by simp)) (hnd_mod p6 (by simp))
    (hnd_mod p7 (by simp)) (hnd_mod p8 (by simp)) (hnd_mod p9 (by simp)) h10

private lemma checkP8_sound {n7 s7 p5 p6 p7 p8 e8 p9 e9 p10 e10 : ℕ}
    (hn7_pos : 0 < n7)
    (hp7_odd : Odd p7) (hp8 : p8.Prime) (hp8_odd : Odd p8) (hp8_ge : 31 ≤ p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hbound : n7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT)
    (hdef : s7 * powSum p8 e8 * powSum p9 e9 < 2 * (n7 * p8 ^ e8 * p9 ^ e9))
    (hab : 2 * (n7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) < s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hnd : ∀ q ∈ [9, 13, 17, 23, p5, p6, p7, p8, p9], ¬ q ∣ (s7 * powSum p8 e8 * powSum p9 e9))
    (hok : checkP8 n7 s7 p5 p6 p7 = true) :
    39 ≤ s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 - 2 * (n7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
  have hpe8 : p8 ≤ p8 ^ e8 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp8.pos he8)
  have hpe9 : p9 ≤ p9 ^ e9 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp9.pos he9)
  have hpe10 : p10 ≤ p10 ^ e10 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp10.pos he10)
  have hab' : 2 * (n7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      1 * (s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) := by simpa only [one_mul] using hab
  obtain ⟨k, hk⟩ : ∃ k, p8 = (p7 + 2) + 2 * k := by
    rcases hp7_odd with ⟨a, rfl⟩; rcases hp8_odd with ⟨b, rfl⟩
    exact ⟨b - a - 1, by omega⟩
  have hnot : ∀ q, p7 + 2 ≤ q → q ≤ (p7 + 2) + 2 * k →
      (decide (LIMIT ≤ n7 * q * (q + 2) * (q + 4)) ||
        decide (s7 * q * (q + 2) * (q + 4) ≤ 2 * n7 * (q - 1) * (q + 1) * (q + 3))) = false := by
    intro q hq1 hq2
    have hqp : q ≤ p8 := by omega
    have hq_lim : n7 * q * (q + 2) * (q + 4) < LIMIT := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left n7 (le_trans hqp hpe8))
        (le_trans (by omega : q + 2 ≤ p9) hpe9)) (le_trans (by omega : q + 4 ≤ p10) hpe10)
      omega
    have hq_ab : 2 * n7 * (q - 1) * (q + 1) * (q + 3) < s7 * q * (q + 2) * (q + 4) := by
      have t1 := peel_ratio hp10 (by omega : 2 ≤ q + 4) (by omega) hab'
      have t2 := peel_ratio hp9 (by omega : 2 ≤ q + 2) (by omega) t1
      have t3 := peel_ratio hp8 (by omega : 2 ≤ q) hqp t2
      have s1 : q + 4 - 1 = q + 3 := by omega
      have s2 : q + 2 - 1 = q + 1 := by omega
      rw [s1, s2] at t3
      have hL : 2 * n7 * (q - 1) * (q + 1) * (q + 3) = 2 * (q + 3) * (q + 1) * (q - 1) * n7 := by ring
      have hR : s7 * q * (q + 2) * (q + 4) = 1 * (q + 4) * (q + 2) * q * s7 := by ring
      omega
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  dsimp only [checkP8] at hok
  have hbody := allOddLoop_sound 40 (p7 + 2) k hnot hok
  rw [← hk] at hbody
  have hS7 : s7 * powSum p8 e8 * powSum p9 e9 = s7 * (powSum p8 e8 * powSum p9 e9) := by ring
  have hskip : (!not357 p8 || s7 % p8 == 0) = false := by
    rw [prime_ge31_not357 hp8 hp8_ge]
    simp only [Bool.not_true, Bool.false_or, beq_eq_false_iff_ne]
    exact mod_ne_zero_of_mul_ndvd (hS7 ▸ hnd p8 (by simp))
  rw [hskip] at hbody; simp only [Bool.false_eq_true, ↓reduceIte] at hbody
  have hlim : p8 ^ e8 ≤ LIMIT / (n7 * (p8 + 2) * (p8 + 4)) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left (n7 * p8 ^ e8) (le_trans h89 hpe9))
        (le_trans (by omega : p8 + 4 ≤ p10) hpe10)
      have h1 : p8 ^ e8 * (n7 * (p8 + 2) * (p8 + 4)) = n7 * p8 ^ e8 * (p8 + 2) * (p8 + 4) := by ring
      omega)
  have h9 := allPow_sound_1 hp8.pos 15 e8 he8 hlim hbody
  have h8c : ((s7 * powSum p8 e8) % 9 == 0 || (s7 * powSum p8 e8) % 13 == 0 ||
      (s7 * powSum p8 e8) % 17 == 0 || (s7 * powSum p8 e8) % 23 == 0 ||
      (s7 * powSum p8 e8) % p5 == 0 || (s7 * powSum p8 e8) % p6 == 0 ||
      (s7 * powSum p8 e8) % p7 == 0 || (s7 * powSum p8 e8) % p8 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨⟨mod_ne_zero_of_mul_ndvd (hnd 9 (by simp)),
      mod_ne_zero_of_mul_ndvd (hnd 13 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hnd 17 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hnd 23 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hnd p5 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hnd p6 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hnd p7 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hnd p8 (by simp))⟩
  rw [h8c] at h9; simp only [Bool.false_eq_true, ↓reduceIte] at h9
  exact checkP9_sound (Nat.mul_pos hn7_pos (pow_pos hp8.pos e8)) hp8_odd hp9 hp9_odd (by omega) h89 he9
    hp10 hp10_odd h910 he10 hbound hdef hab hnd h9

private lemma checkP7_sound {n6 s6 p5 p6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (hn6_pos : 0 < n6)
    (hp6_odd : Odd p6) (hp7 : p7.Prime) (hp7_odd : Odd p7) (hp7_ge : 31 ≤ p7) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hbound : n6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT)
    (hdef : s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 < 2 * (n6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9))
    (hab : 2 * (n6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hnd : ∀ q ∈ [9, 13, 17, 23, p5, p6, p7, p8, p9], ¬ q ∣ (s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9))
    (hok : checkP7 n6 s6 p5 p6 = true) :
    39 ≤ s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 -
      2 * (n6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
  have hpe7 : p7 ≤ p7 ^ e7 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp7.pos he7)
  have hpe8 : p8 ≤ p8 ^ e8 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp8.pos he8)
  have hpe9 : p9 ≤ p9 ^ e9 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp9.pos he9)
  have hpe10 : p10 ≤ p10 ^ e10 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp10.pos he10)
  have hab' : 2 * (n6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      1 * (s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) := by simpa only [one_mul] using hab
  obtain ⟨k, hk⟩ : ∃ k, p7 = (p6 + 2) + 2 * k := by
    rcases hp6_odd with ⟨a, rfl⟩; rcases hp7_odd with ⟨b, rfl⟩
    exact ⟨b - a - 1, by omega⟩
  have hnot : ∀ q, p6 + 2 ≤ q → q ≤ (p6 + 2) + 2 * k →
      (decide (LIMIT ≤ n6 * q * (q + 2) * (q + 4) * (q + 6)) ||
        decide (s6 * q * (q + 2) * (q + 4) * (q + 6) ≤
          2 * n6 * (q - 1) * (q + 1) * (q + 3) * (q + 5))) = false := by
    intro q hq1 hq2
    have hqp : q ≤ p7 := by omega
    have hq_lim : n6 * q * (q + 2) * (q + 4) * (q + 6) < LIMIT := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left n6 (le_trans hqp hpe7))
        (le_trans (by omega : q + 2 ≤ p8) hpe8)) (le_trans (by omega : q + 4 ≤ p9) hpe9))
        (le_trans (by omega : q + 6 ≤ p10) hpe10)
      omega
    have hq_ab : 2 * n6 * (q - 1) * (q + 1) * (q + 3) * (q + 5) < s6 * q * (q + 2) * (q + 4) * (q + 6) := by
      have t1 := peel_ratio hp10 (by omega : 2 ≤ q + 6) (by omega) hab'
      have t2 := peel_ratio hp9 (by omega : 2 ≤ q + 4) (by omega) t1
      have t3 := peel_ratio hp8 (by omega : 2 ≤ q + 2) (by omega) t2
      have t4 := peel_ratio hp7 (by omega : 2 ≤ q) hqp t3
      have s1 : q + 6 - 1 = q + 5 := by omega
      have s2 : q + 4 - 1 = q + 3 := by omega
      have s3 : q + 2 - 1 = q + 1 := by omega
      rw [s1, s2, s3] at t4
      have hL : 2 * n6 * (q - 1) * (q + 1) * (q + 3) * (q + 5) =
        2 * (q + 5) * (q + 3) * (q + 1) * (q - 1) * n6 := by ring
      have hR : s6 * q * (q + 2) * (q + 4) * (q + 6) = 1 * (q + 6) * (q + 4) * (q + 2) * q * s6 := by ring
      omega
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  dsimp only [checkP7] at hok
  have hbody := allOddLoop_sound 30 (p6 + 2) k hnot hok
  rw [← hk] at hbody
  have hS6 : s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 = s6 * (powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by ring
  have hskip : (!not357 p7 || s6 % p7 == 0) = false := by
    rw [prime_ge31_not357 hp7 hp7_ge]
    simp only [Bool.not_true, Bool.false_or, beq_eq_false_iff_ne]
    exact mod_ne_zero_of_mul_ndvd (hS6 ▸ hnd p7 (by simp))
  rw [hskip] at hbody; simp only [Bool.false_eq_true, ↓reduceIte] at hbody
  have hlim : p7 ^ e7 ≤ LIMIT / (n6 * (p7 + 2) * (p7 + 4) * (p7 + 6)) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (n6 * p7 ^ e7) (le_trans h78 hpe8))
        (le_trans (by omega : p7 + 4 ≤ p9) hpe9)) (le_trans (by omega : p7 + 6 ≤ p10) hpe10)
      have h1 : p7 ^ e7 * (n6 * (p7 + 2) * (p7 + 4) * (p7 + 6)) =
        n6 * p7 ^ e7 * (p7 + 2) * (p7 + 4) * (p7 + 6) := by ring
      omega)
  have h8 := allPow_sound_1 hp7.pos 15 e7 he7 hlim hbody
  have hS7 : s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 =
      (s6 * powSum p7 e7) * (powSum p8 e8 * powSum p9 e9) := by ring
  have h7c : ((s6 * powSum p7 e7) % 9 == 0 || (s6 * powSum p7 e7) % 13 == 0 ||
      (s6 * powSum p7 e7) % 17 == 0 || (s6 * powSum p7 e7) % 23 == 0 ||
      (s6 * powSum p7 e7) % p5 == 0 || (s6 * powSum p7 e7) % p6 == 0 ||
      (s6 * powSum p7 e7) % p7 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨mod_ne_zero_of_mul_ndvd (hS7 ▸ hnd 9 (by simp)),
      mod_ne_zero_of_mul_ndvd (hS7 ▸ hnd 13 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS7 ▸ hnd 17 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS7 ▸ hnd 23 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS7 ▸ hnd p5 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS7 ▸ hnd p6 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS7 ▸ hnd p7 (by simp))⟩
  rw [h7c] at h8; simp only [Bool.false_eq_true, ↓reduceIte] at h8
  exact checkP8_sound (Nat.mul_pos hn6_pos (pow_pos hp7.pos e7)) hp7_odd hp8 hp8_odd (by omega) h78 he8
    hp9 hp9_odd h89 he9 hp10 hp10_odd h910 he10 hbound hdef hab hnd h8

private lemma checkP6_sound {n5 s5 p5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (hn5_pos : 0 < n5)
    (hp5_odd : Odd p5) (hp6 : p6.Prime) (hp6_odd : Odd p6) (hp6_ge : 41 ≤ p6) (h56 : p5 + 2 ≤ p6) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hbound : n5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT)
    (hdef : s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 <
      2 * (n5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9))
    (hab : 2 * (n5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hnd : ∀ q ∈ [9, 13, 17, 23, p5, p6, p7, p8, p9],
      ¬ q ∣ (s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9))
    (hok : checkP6 n5 s5 p5 = true) :
    39 ≤ s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 -
      2 * (n5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
  have hpe6 : p6 ≤ p6 ^ e6 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp6.pos he6)
  have hpe7 : p7 ≤ p7 ^ e7 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp7.pos he7)
  have hpe8 : p8 ≤ p8 ^ e8 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp8.pos he8)
  have hpe9 : p9 ≤ p9 ^ e9 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp9.pos he9)
  have hpe10 : p10 ≤ p10 ^ e10 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp10.pos he10)
  have hab' : 2 * (n5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      1 * (s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) := by
    simpa only [one_mul] using hab
  set start6 := max 41 (p5 + 2)
  have hstart6_odd : Odd start6 := by
    by_cases hle : 41 ≤ p5 + 2
    · have : start6 = p5 + 2 := max_eq_right hle
      rw [this]; rcases hp5_odd with ⟨a, rfl⟩; exact ⟨a + 1, by ring⟩
    · have : start6 = 41 := max_eq_left (by omega)
      rw [this]; exact ⟨20, by decide⟩
  have hstart6_le : start6 ≤ p6 := max_le hp6_ge h56
  obtain ⟨k, hk⟩ : ∃ k, p6 = start6 + 2 * k := by
    rcases hstart6_odd with ⟨a, ha⟩; rcases hp6_odd with ⟨b, hb⟩
    exact ⟨b - a, by omega⟩
  have hnot : ∀ q, start6 ≤ q → q ≤ start6 + 2 * k →
      (decide (LIMIT ≤ n5 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8)) ||
        decide (s5 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) ≤
          2 * n5 * (q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7))) = false := by
    intro q hq1 hq2
    have hq41 : 41 ≤ q := le_trans (le_max_left _ _) hq1
    have hqp : q ≤ p6 := by omega
    have hq_lim : n5 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) < LIMIT := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left n5 (le_trans hqp hpe6)) (le_trans (by omega : q + 2 ≤ p7) hpe7))
        (le_trans (by omega : q + 4 ≤ p8) hpe8)) (le_trans (by omega : q + 6 ≤ p9) hpe9))
        (le_trans (by omega : q + 8 ≤ p10) hpe10)
      omega
    have hq_ab : 2 * n5 * (q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7) <
        s5 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) := by
      have t1 := peel_ratio hp10 (by omega : 2 ≤ q + 8) (by omega) hab'
      have t2 := peel_ratio hp9 (by omega : 2 ≤ q + 6) (by omega) t1
      have t3 := peel_ratio hp8 (by omega : 2 ≤ q + 4) (by omega) t2
      have t4 := peel_ratio hp7 (by omega : 2 ≤ q + 2) (by omega) t3
      have t5 := peel_ratio hp6 (by omega : 2 ≤ q) hqp t4
      have s1 : q + 8 - 1 = q + 7 := by omega
      have s2 : q + 6 - 1 = q + 5 := by omega
      have s3 : q + 4 - 1 = q + 3 := by omega
      have s4 : q + 2 - 1 = q + 1 := by omega
      rw [s1, s2, s3, s4] at t5
      have hL : 2 * n5 * (q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7) =
        2 * (q + 7) * (q + 5) * (q + 3) * (q + 1) * (q - 1) * n5 := by ring
      have hR : s5 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) =
        1 * (q + 8) * (q + 6) * (q + 4) * (q + 2) * q * s5 := by ring
      omega
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  dsimp only [checkP6] at hok
  have hbody := allOddLoop_sound 25 start6 k hnot hok
  rw [← hk] at hbody
  have hS5 : s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 =
      s5 * (powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by ring
  have hskip : (!not357 p6 || s5 % p6 == 0) = false := by
    rw [prime_ge31_not357 hp6 (by omega)]
    simp only [Bool.not_true, Bool.false_or, beq_eq_false_iff_ne]
    exact mod_ne_zero_of_mul_ndvd (hS5 ▸ hnd p6 (by simp))
  rw [hskip] at hbody; simp only [Bool.false_eq_true, ↓reduceIte] at hbody
  have hlim : p6 ^ e6 ≤ LIMIT / (n5 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8)) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (n5 * p6 ^ e6) (le_trans h67 hpe7)) (le_trans (by omega : p6 + 4 ≤ p8) hpe8))
        (le_trans (by omega : p6 + 6 ≤ p9) hpe9)) (le_trans (by omega : p6 + 8 ≤ p10) hpe10)
      have h1 : p6 ^ e6 * (n5 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8)) =
        n5 * p6 ^ e6 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8) := by ring
      omega)
  have h7 := allPow_sound_1 hp6.pos 15 e6 he6 hlim hbody
  have hS6 : s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 =
      (s5 * powSum p6 e6) * (powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by ring
  have h6c : ((s5 * powSum p6 e6) % 9 == 0 || (s5 * powSum p6 e6) % 13 == 0 ||
      (s5 * powSum p6 e6) % 17 == 0 || (s5 * powSum p6 e6) % 23 == 0 ||
      (s5 * powSum p6 e6) % p5 == 0 || (s5 * powSum p6 e6) % p6 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨⟨mod_ne_zero_of_mul_ndvd (hS6 ▸ hnd 9 (by simp)),
      mod_ne_zero_of_mul_ndvd (hS6 ▸ hnd 13 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS6 ▸ hnd 17 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS6 ▸ hnd 23 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS6 ▸ hnd p5 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS6 ▸ hnd p6 (by simp))⟩
  rw [h6c] at h7; simp only [Bool.false_eq_true, ↓reduceIte] at h7
  exact checkP7_sound (Nat.mul_pos hn5_pos (pow_pos hp6.pos e6)) hp6_odd hp7 hp7_odd (by omega) h67 he7
    hp8 hp8_odd h78 he8 hp9 hp9_odd h89 he9 hp10 hp10_odd h910 he10 hbound hdef hab hnd h7

private lemma checkP5_sound {n4 s4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (hn4_pos : 0 < n4)
    (hp5 : p5.Prime) (hp5_odd : Odd p5) (hp5_ok : p5 = 31 ∨ 37 ≤ p5) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp6_odd : Odd p6) (hp6_ge : 41 ≤ p6) (h56 : p5 + 2 ≤ p6) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hbound : n4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT)
    (hdef : s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 <
      2 * (n4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9))
    (hab : 2 * (n4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hnd : ∀ q ∈ [9, 13, 17, 23, p5, p6, p7, p8, p9],
      ¬ q ∣ (s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9))
    (hok : checkP5 n4 s4 = true) :
    39 ≤ s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 -
      2 * (n4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
  have hp5_ge31 : 31 ≤ p5 := by omega
  have hpe5 : p5 ≤ p5 ^ e5 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp5.pos he5)
  have hpe6 : p6 ≤ p6 ^ e6 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp6.pos he6)
  have hpe7 : p7 ≤ p7 ^ e7 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp7.pos he7)
  have hpe8 : p8 ≤ p8 ^ e8 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp8.pos he8)
  have hpe9 : p9 ≤ p9 ^ e9 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp9.pos he9)
  have hpe10 : p10 ≤ p10 ^ e10 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp10.pos he10)
  have hab' : 2 * (n4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      1 * (s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) := by
    simpa only [one_mul] using hab
  obtain ⟨k, hk⟩ : ∃ k, p5 = 31 + 2 * k := by
    rcases hp5_odd with ⟨b, hb⟩; exact ⟨b - 15, by omega⟩
  have hnot : ∀ q, 31 ≤ q → q ≤ 31 + 2 * k →
      (decide (LIMIT ≤ n4 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10)) ||
        decide (s4 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10) ≤
          2 * n4 * (q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7) * (q + 9))) = false := by
    intro q hq1 hq2
    have hqp : q ≤ p5 := by omega
    have hq_lim : n4 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10) < LIMIT := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left n4 (le_trans hqp hpe5)) (le_trans (by omega : q + 2 ≤ p6) hpe6))
        (le_trans (by omega : q + 4 ≤ p7) hpe7)) (le_trans (by omega : q + 6 ≤ p8) hpe8))
        (le_trans (by omega : q + 8 ≤ p9) hpe9)) (le_trans (by omega : q + 10 ≤ p10) hpe10)
      omega
    have hq_ab : 2 * n4 * (q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7) * (q + 9) <
        s4 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10) := by
      have t1 := peel_ratio hp10 (by omega : 2 ≤ q + 10) (by omega) hab'
      have t2 := peel_ratio hp9 (by omega : 2 ≤ q + 8) (by omega) t1
      have t3 := peel_ratio hp8 (by omega : 2 ≤ q + 6) (by omega) t2
      have t4 := peel_ratio hp7 (by omega : 2 ≤ q + 4) (by omega) t3
      have t5 := peel_ratio hp6 (by omega : 2 ≤ q + 2) (by omega) t4
      have t6 := peel_ratio hp5 (by omega : 2 ≤ q) hqp t5
      have s1 : q + 10 - 1 = q + 9 := by omega
      have s2 : q + 8 - 1 = q + 7 := by omega
      have s3 : q + 6 - 1 = q + 5 := by omega
      have s4' : q + 4 - 1 = q + 3 := by omega
      have s5 : q + 2 - 1 = q + 1 := by omega
      rw [s1, s2, s3, s4', s5] at t6
      have hL : 2 * n4 * (q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7) * (q + 9) =
        2 * (q + 9) * (q + 7) * (q + 5) * (q + 3) * (q + 1) * (q - 1) * n4 := by ring
      have hR : s4 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10) =
        1 * (q + 10) * (q + 8) * (q + 6) * (q + 4) * (q + 2) * q * s4 := by ring
      omega
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  dsimp only [checkP5] at hok
  have hbody := allOddLoop_sound 25 31 k hnot hok
  rw [← hk] at hbody
  have hS4 : s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 =
      s4 * (powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by ring
  have hskip : (!(p5 == 31 || decide (37 ≤ p5)) || !not357 p5 || s4 % p5 == 0) = false := by
    have hok_b : (p5 == 31 || decide (37 ≤ p5)) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact hp5_ok
    rw [hok_b, prime_ge31_not357 hp5 hp5_ge31]
    simp only [Bool.not_true, Bool.false_or, beq_eq_false_iff_ne]
    exact mod_ne_zero_of_mul_ndvd (hS4 ▸ hnd p5 (by simp))
  rw [hskip] at hbody; simp only [Bool.false_eq_true, ↓reduceIte] at hbody
  set p6min := max 41 (p5 + 2)
  have hp6min_le : p6min ≤ p6 := max_le hp6_ge h56
  have hlim : p5 ^ e5 ≤ LIMIT / (n4 * p6min * (p6min + 2) * (p6min + 4) * (p6min + 6) * (p6min + 8)) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (n4 * p5 ^ e5) (le_trans hp6min_le hpe6)) (le_trans (by omega : p6min + 2 ≤ p7) hpe7))
        (le_trans (by omega : p6min + 4 ≤ p8) hpe8)) (le_trans (by omega : p6min + 6 ≤ p9) hpe9))
        (le_trans (by omega : p6min + 8 ≤ p10) hpe10)
      have h1 : p5 ^ e5 * (n4 * p6min * (p6min + 2) * (p6min + 4) * (p6min + 6) * (p6min + 8)) =
        n4 * p5 ^ e5 * p6min * (p6min + 2) * (p6min + 4) * (p6min + 6) * (p6min + 8) := by ring
      omega)
  have h6 := allPow_sound_1 hp5.pos 15 e5 he5 hlim hbody
  have hS5 : s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 =
      (s4 * powSum p5 e5) * (powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by ring
  have h5c : ((s4 * powSum p5 e5) % 9 == 0 || (s4 * powSum p5 e5) % 13 == 0 ||
      (s4 * powSum p5 e5) % 17 == 0 || (s4 * powSum p5 e5) % 23 == 0 ||
      (s4 * powSum p5 e5) % p5 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨mod_ne_zero_of_mul_ndvd (hS5 ▸ hnd 9 (by simp)),
      mod_ne_zero_of_mul_ndvd (hS5 ▸ hnd 13 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS5 ▸ hnd 17 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS5 ▸ hnd 23 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS5 ▸ hnd p5 (by simp))⟩
  rw [h5c] at h6; simp only [Bool.false_eq_true, ↓reduceIte] at h6
  exact checkP6_sound (Nat.mul_pos hn4_pos (pow_pos hp5.pos e5)) hp5_odd hp6 hp6_odd hp6_ge h56 he6
    hp7 hp7_odd h67 he7 hp8 hp8_odd h78 he8 hp9 hp9_odd h89 he9 hp10 hp10_odd h910 he10
    hbound hdef hab hnd h6

private lemma small_E_impossible {e1 e2 e3 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3_even : Even e3) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp5 : p5.Prime) (hp5_odd : Odd p5) (hp5_ok : p5 = 31 ∨ 37 ≤ p5) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp6_odd : Odd p6) (hp6_ge : 41 ≤ p6) (h56 : p5 + 2 ≤ p6) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (hp7_ge : 43 ≤ p7) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (hp8_ge : 47 ≤ p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (hp9_ge : 53 ≤ p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (hp10_ge : 59 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hbound : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT)
    (hdef : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 <
      2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9))
    (hab : 2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hnd : ∀ q ∈ [9, 13, 17, 23, p5, p6, p7, p8, p9],
      ¬ q ∣ (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 *
        powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)) :
    39 ≤ powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 -
      2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
  obtain ⟨k3, hk3⟩ : ∃ k3, e3 = 2 * k3 ∧ 1 ≤ k3 := by
    rcases he3_even with ⟨k, hk⟩; exact ⟨k, by omega, by omega⟩
  set n4 := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4
  set s4 := powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4
  set S := s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9
  have hpe2 : 13 ≤ 13 ^ e2 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 13) he2)
  have hpe3 : 289 ≤ 17 ^ e3 := by
    have : 2 ≤ e3 := by omega
    exact le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 17) this)
  have hpe4 : 23 ≤ 23 ^ e4 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 23) he4)
  have hpe5 : 31 ≤ p5 ^ e5 := le_trans (by omega : 31 ≤ p5) (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp5.pos he5))
  have hpe6 : 41 ≤ p6 ^ e6 := le_trans hp6_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp6.pos he6))
  have hpe7 : 43 ≤ p7 ^ e7 := le_trans hp7_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp7.pos he7))
  have hpe8 : 47 ≤ p8 ^ e8 := le_trans hp8_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp8.pos he8))
  have hpe9 : 53 ≤ p9 ^ e9 := le_trans hp9_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp9.pos he9))
  have hpe10 : 59 ≤ p10 ^ e10 := le_trans hp10_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp10.pos he10))
  have htail : 31 * 41 * 43 * 47 * 53 * 59 ≤ p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpe5 hpe6) hpe7) hpe8) hpe9) hpe10
  have hn4_le : n4 ≤ LIMIT / (31 * 41 * 43 * 47 * 53 * 59) :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by
      have hm := Nat.mul_le_mul_left n4 htail
      have h1 : n4 * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) =
        3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by
        dsimp [n4]; ring
      have hbound' : n4 * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) < LIMIT := by
        rw [h1]; exact hbound
      omega)
  have hmod4 : ∀ (a b : ℕ), S = a * b →
      (a % 9 == 0 || a % 13 == 0 || a % 17 == 0 || a % 23 == 0) = false := by
    intro a b hab_eq
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨mod_ne_zero_of_mul_ndvd (hab_eq ▸ hnd 9 (by simp)),
      mod_ne_zero_of_mul_ndvd (hab_eq ▸ hnd 13 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hab_eq ▸ hnd 17 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hab_eq ▸ hnd 23 (by simp))⟩
  have hlim1 : 3 ^ e1 ≤ LIMIT / (31 * 41 * 43 * 47 * 53 * 59) / (13 * 289 * 23) :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by
      have hm := Nat.mul_le_mul_left (3 ^ e1) (Nat.mul_le_mul (Nat.mul_le_mul hpe2 hpe3) hpe4)
      have h1 : 3 ^ e1 * (13 ^ e2 * 17 ^ e3 * 23 ^ e4) = n4 := by dsimp [n4]; ring
      omega)
  have h0 := checkSmallE_ok
  dsimp only [checkSmallE] at h0
  have h1 := allPow_sound_3_27 45 e1 he1 hlim1 h0
  have h1c := hmod4 (powSum 3 e1) (powSum 13 e2 * powSum 17 e3 * powSum 23 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) (by dsimp [S, s4]; ring)
  rw [h1c] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have hlim2 : 13 ^ e2 ≤ LIMIT / (31 * 41 * 43 * 47 * 53 * 59) / (3 ^ e1 * 289 * 23) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul_left (3 ^ e1 * 13 ^ e2) (Nat.mul_le_mul hpe3 hpe4)
      have h1 : 13 ^ e2 * (3 ^ e1 * 289 * 23) = 3 ^ e1 * 13 ^ e2 * (289 * 23) := by ring
      have h2 : 3 ^ e1 * 13 ^ e2 * (17 ^ e3 * 23 ^ e4) = n4 := by dsimp [n4]; ring
      omega)
  have h2 := allPow_sound_1 (by decide : 1 ≤ 13) 20 e2 he2 hlim2 h1
  have h2c := hmod4 (powSum 3 e1 * powSum 13 e2) (powSum 17 e3 * powSum 23 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) (by dsimp [S, s4]; ring)
  rw [h2c] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
  have hlim3 : 17 ^ (2 * k3) ≤ LIMIT / (31 * 41 * 43 * 47 * 53 * 59) / (3 ^ e1 * 13 ^ e2 * 23) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul_left (3 ^ e1 * 13 ^ e2 * 17 ^ e3) hpe4
      have h1 : 17 ^ (2 * k3) * (3 ^ e1 * 13 ^ e2 * 23) = 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 := by rw [hk3.1]; ring
      have h2 : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 = n4 := rfl
      omega)
  have h2' : allEvenPow17 (LIMIT / (31 * 41 * 43 * 47 * 53 * 59) / (3 ^ e1 * 13 ^ e2 * 23)) _ 10
      (17 ^ (2 * 1)) (powSum 17 (2 * 1)) = true := h2
  have h3 := allEvenPow17_sound 10 1 k3 hk3.2 hlim3 h2'
  rw [← hk3.1] at h3
  have h3c := hmod4 (powSum 3 e1 * powSum 13 e2 * powSum 17 e3) (powSum 23 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) (by dsimp [S, s4]; ring)
  rw [h3c] at h3; simp only [Bool.false_eq_true, ↓reduceIte] at h3
  have hlim4 : 23 ^ e4 ≤ LIMIT / (31 * 41 * 43 * 47 * 53 * 59) / (3 ^ e1 * 13 ^ e2 * 17 ^ e3) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have h1 : 23 ^ e4 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3) = n4 := by dsimp [n4]; ring
      omega)
  have h4 := allPow_sound_1 (by decide : 1 ≤ 23) 15 e4 he4 hlim4 h3
  have h4c := hmod4 s4 (powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) (by dsimp [S]; ring)
  change (if (s4 % 9 == 0 || s4 % 13 == 0 || s4 % 17 == 0 || s4 % 23 == 0) = true then true else checkP5 n4 s4) = true at h4
  rw [h4c] at h4; simp only [Bool.false_eq_true, ↓reduceIte] at h4
  exact checkP5_sound (by positivity) hp5 hp5_odd hp5_ok he5 hp6 hp6_odd hp6_ge h56 he6
    hp7 hp7_odd h67 he7 hp8 hp8_odd h78 he8 hp9 hp9_odd h89 he9 hp10 hp10_odd h910 he10
    hbound hdef hab hnd h4

/- ### Part 5: Unified 10-prime solver and both conjuncts -/

private lemma four_dvd_sigma_10 {p5 p6 p7 p8 p9 p10 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9) (he10 : 1 ≤ e10)
    (hp5 : p5.Prime) (hp5_ge : 31 ≤ p5)
    (hp6 : p6.Prime) (hp6_odd : Odd p6) (hp6_ge : 41 ≤ p6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (hp7_ge : 43 ≤ p7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (hp8_ge : 47 ≤ p8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (hp9_ge : 53 ≤ p9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (hp10_ge : 59 ≤ p10)
    (hbound : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT) :
    4 ∣ (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) := by
  have hpair : ∀ {a b : ℕ}, 2 ∣ a → 2 ∣ b → 4 ∣ a * b := fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x * y, by rw [hx, hy]; ring⟩
  have hge2 : ∀ {p e : ℕ}, p.Prime → 1 ≤ e → ¬ Odd e → p * p ≤ p ^ e := by
    intro p e hp he hno
    have h2 : 2 ≤ e := by
      rcases Nat.even_or_odd e with ⟨k, hk⟩ | ho
      · omega
      · exact absurd ho hno
    calc p * p = p ^ 2 := by ring
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos h2
  have hM5 : 4254471 ≤ 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * p5 ^ e5 := by
    have h1 : 27 ≤ 3 ^ e1 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 3) he1)
    have h2 : 13 ≤ 13 ^ e2 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 13) he2)
    have h3 : 17 ≤ 17 ^ e3 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 17) he3)
    have h4 : 23 ≤ 23 ^ e4 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 23) he4)
    have h5 : 31 ≤ p5 ^ e5 := le_trans hp5_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp5.pos he5))
    exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5)
  have hp6_1 : 41 ≤ p6 ^ e6 := le_trans hp6_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp6.pos he6))
  have hp7_1 : 43 ≤ p7 ^ e7 := le_trans hp7_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp7.pos he7))
  have hp8_1 : 47 ≤ p8 ^ e8 := le_trans hp8_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp8.pos he8))
  have hp9_1 : 53 ≤ p9 ^ e9 := le_trans hp9_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp9.pos he9))
  have hp10_1 : 59 ≤ p10 ^ e10 := le_trans hp10_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp10.pos he10))
  by_cases ho6 : Odd e6
  · by_cases ho7 : Odd e7
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (by
          have h := hpair (even_powSum_of_odd hp6_odd ho6) (even_powSum_of_odd hp7_odd ho7)
          have heq : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum p5 e5 *
              powSum p6 e6 * powSum p7 e7 =
            (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum p5 e5) *
              (powSum p6 e6 * powSum p7 e7) := by ring
          rw [heq]; exact dvd_mul_of_dvd_right h _) _) _) _
    · by_cases ho8 : Odd e8
      · have h := hpair (even_powSum_of_odd hp6_odd ho6) (even_powSum_of_odd hp8_odd ho8)
        have heq : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum p5 e5 *
            powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
          (powSum p6 e6 * powSum p8 e8) *
            (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum p5 e5 *
              powSum p7 e7 * powSum p9 e9 * powSum p10 e10) := by ring
        rw [heq]; exact dvd_mul_of_dvd_left h _
      · by_cases ho9 : Odd e9
        · have h := hpair (even_powSum_of_odd hp6_odd ho6) (even_powSum_of_odd hp9_odd ho9)
          have heq : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum p5 e5 *
              powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
            (powSum p6 e6 * powSum p9 e9) *
              (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum p5 e5 *
                powSum p7 e7 * powSum p8 e8 * powSum p10 e10) := by ring
          rw [heq]; exact dvd_mul_of_dvd_left h _
        · by_cases ho10 : Odd e10
          · have h := hpair (even_powSum_of_odd hp6_odd ho6) (even_powSum_of_odd hp10_odd ho10)
            have heq : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum p5 e5 *
                powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
              (powSum p6 e6 * powSum p10 e10) *
                (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum p5 e5 *
                  powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by ring
            rw [heq]; exact dvd_mul_of_dvd_left h _
          · exfalso
            have h7 := le_trans (Nat.mul_le_mul hp7_ge hp7_ge) (hge2 hp7 he7 ho7)
            have h8 := le_trans (Nat.mul_le_mul hp8_ge hp8_ge) (hge2 hp8 he8 ho8)
            have h9 := le_trans (Nat.mul_le_mul hp9_ge hp9_ge) (hge2 hp9 he9 ho9)
            have h10 := le_trans (Nat.mul_le_mul hp10_ge hp10_ge) (hge2 hp10 he10 ho10)
            have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5 hp6_1) h7) h8) h9) h10
            have hc : LIMIT ≤ 4254471 * 41 * (43 * 43) * (47 * 47) * (53 * 53) * (59 * 59) := by decide
            omega
  · by_cases ho7 : Odd e7
    · by_cases ho8 : Odd e8
      · have h := hpair (even_powSum_of_odd hp7_odd ho7) (even_powSum_of_odd hp8_odd ho8)
        have heq : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum p5 e5 *
            powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
          (powSum p7 e7 * powSum p8 e8) *
            (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum p5 e5 *
              powSum p6 e6 * powSum p9 e9 * powSum p10 e10) := by ring
        rw [heq]; exact dvd_mul_of_dvd_left h _
      · by_cases ho9 : Odd e9
        · have h := hpair (even_powSum_of_odd hp7_odd ho7) (even_powSum_of_odd hp9_odd ho9)
          have heq : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum p5 e5 *
              powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
            (powSum p7 e7 * powSum p9 e9) *
              (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum p5 e5 *
                powSum p6 e6 * powSum p8 e8 * powSum p10 e10) := by ring
          rw [heq]; exact dvd_mul_of_dvd_left h _
        · by_cases ho10 : Odd e10
          · have h := hpair (even_powSum_of_odd hp7_odd ho7) (even_powSum_of_odd hp10_odd ho10)
            have heq : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum p5 e5 *
                powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
              (powSum p7 e7 * powSum p10 e10) *
                (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum p5 e5 *
                  powSum p6 e6 * powSum p8 e8 * powSum p9 e9) := by ring
            rw [heq]; exact dvd_mul_of_dvd_left h _
          · exfalso
            have h6 := le_trans (Nat.mul_le_mul hp6_ge hp6_ge) (hge2 hp6 he6 ho6)
            have h8 := le_trans (Nat.mul_le_mul hp8_ge hp8_ge) (hge2 hp8 he8 ho8)
            have h9 := le_trans (Nat.mul_le_mul hp9_ge hp9_ge) (hge2 hp9 he9 ho9)
            have h10 := le_trans (Nat.mul_le_mul hp10_ge hp10_ge) (hge2 hp10 he10 ho10)
            have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5 h6) hp7_1) h8) h9) h10
            have hc : LIMIT ≤ 4254471 * (41 * 41) * 43 * (47 * 47) * (53 * 53) * (59 * 59) := by decide
            omega
    · by_cases ho8 : Odd e8
      · by_cases ho9 : Odd e9
        · have h := hpair (even_powSum_of_odd hp8_odd ho8) (even_powSum_of_odd hp9_odd ho9)
          have heq : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum p5 e5 *
              powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
            (powSum p8 e8 * powSum p9 e9) *
              (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum p5 e5 *
                powSum p6 e6 * powSum p7 e7 * powSum p10 e10) := by ring
          rw [heq]; exact dvd_mul_of_dvd_left h _
        · by_cases ho10 : Odd e10
          · have h := hpair (even_powSum_of_odd hp8_odd ho8) (even_powSum_of_odd hp10_odd ho10)
            have heq : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum p5 e5 *
                powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
              (powSum p8 e8 * powSum p10 e10) *
                (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum p5 e5 *
                  powSum p6 e6 * powSum p7 e7 * powSum p9 e9) := by ring
            rw [heq]; exact dvd_mul_of_dvd_left h _
          · exfalso
            have h6 := le_trans (Nat.mul_le_mul hp6_ge hp6_ge) (hge2 hp6 he6 ho6)
            have h7 := le_trans (Nat.mul_le_mul hp7_ge hp7_ge) (hge2 hp7 he7 ho7)
            have h9 := le_trans (Nat.mul_le_mul hp9_ge hp9_ge) (hge2 hp9 he9 ho9)
            have h10 := le_trans (Nat.mul_le_mul hp10_ge hp10_ge) (hge2 hp10 he10 ho10)
            have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5 h6) h7) hp8_1) h9) h10
            have hc : LIMIT ≤ 4254471 * (41 * 41) * (43 * 43) * 47 * (53 * 53) * (59 * 59) := by decide
            omega
      · by_cases ho9 : Odd e9
        · by_cases ho10 : Odd e10
          · have h := hpair (even_powSum_of_odd hp9_odd ho9) (even_powSum_of_odd hp10_odd ho10)
            have heq : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum p5 e5 *
                powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
              (powSum p9 e9 * powSum p10 e10) *
                (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum p5 e5 *
                  powSum p6 e6 * powSum p7 e7 * powSum p8 e8) := by ring
            rw [heq]; exact dvd_mul_of_dvd_left h _
          · exfalso
            have h6 := le_trans (Nat.mul_le_mul hp6_ge hp6_ge) (hge2 hp6 he6 ho6)
            have h7 := le_trans (Nat.mul_le_mul hp7_ge hp7_ge) (hge2 hp7 he7 ho7)
            have h8 := le_trans (Nat.mul_le_mul hp8_ge hp8_ge) (hge2 hp8 he8 ho8)
            have h10 := le_trans (Nat.mul_le_mul hp10_ge hp10_ge) (hge2 hp10 he10 ho10)
            have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5 h6) h7) h8) hp9_1) h10
            have hc : LIMIT ≤ 4254471 * (41 * 41) * (43 * 43) * (47 * 47) * 53 * (59 * 59) := by decide
            omega
        · exfalso
          have h6 := le_trans (Nat.mul_le_mul hp6_ge hp6_ge) (hge2 hp6 he6 ho6)
          have h7 := le_trans (Nat.mul_le_mul hp7_ge hp7_ge) (hge2 hp7 he7 ho7)
          have h8 := le_trans (Nat.mul_le_mul hp8_ge hp8_ge) (hge2 hp8 he8 ho8)
          have h9 := le_trans (Nat.mul_le_mul hp9_ge hp9_ge) (hge2 hp9 he9 ho9)
          have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5 h6) h7) h8) h9) hp10_1
          have hc : LIMIT ≤ 4254471 * (41 * 41) * (43 * 43) * (47 * 47) * (53 * 53) * 59 := by decide
          omega

private lemma upper_10_21 {p5 p6 p7 p8 p9 p10 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 : ℕ}
    (hp5 : p5.Prime) (hp5_ge : 31 ≤ p5)
    (hp6 : p6.Prime) (hp6_ge : 41 ≤ p6)
    (hp7 : p7.Prime) (hp7_ge : 43 ≤ p7)
    (hp8 : p8.Prime) (hp8_ge : 47 ≤ p8)
    (hp9 : p9.Prime) (hp9_ge : 53 ≤ p9)
    (hp10 : p10.Prime) (hp10_ge : 59 ≤ p10) :
    10 * (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) <
    21 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
  have r1 := powSum_ratio_le (e := e1) (by decide : Nat.Prime 3) (by decide) (le_refl 3)
  have r2 := powSum_ratio_le (e := e2) (by decide : Nat.Prime 13) (by decide) (le_refl 13)
  have r3 := powSum_ratio_le (e := e3) (by decide : Nat.Prime 17) (by decide) (le_refl 17)
  have r4 := powSum_ratio_le (e := e4) (by decide : Nat.Prime 23) (by decide) (le_refl 23)
  have r5 := powSum_ratio_le (e := e5) hp5 (by decide) hp5_ge
  have r6 := powSum_ratio_le (e := e6) hp6 (by decide) hp6_ge
  have r7 := powSum_ratio_le (e := e7) hp7 (by decide) hp7_ge
  have r8 := powSum_ratio_le (e := e8) hp8 (by decide) hp8_ge
  have r9 := powSum_ratio_le (e := e9) hp9 (by decide) hp9_ge
  have r10 := powSum_ratio_le (e := e10) hp10 (by decide) hp10_ge
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r1 r2) r3) r4) r5) r6) r7) r8) r9) r10
  set N := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10
  set S := powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10
  have hL : S * 59070903091200 =
      powSum 3 e1 * (3 - 1) * (powSum 13 e2 * (13 - 1)) * (powSum 17 e3 * (17 - 1)) *
      (powSum 23 e4 * (23 - 1)) * (powSum p5 e5 * (31 - 1)) * (powSum p6 e6 * (41 - 1)) *
      (powSum p7 e7 * (43 - 1)) * (powSum p8 e8 * (47 - 1)) * (powSum p9 e9 * (53 - 1)) *
      (powSum p10 e10 * (59 - 1)) := by dsimp [S]; ring
  have hR : N * 122484493247493 =
      3 ^ e1 * 3 * (13 ^ e2 * 13) * (17 ^ e3 * 17) * (23 ^ e4 * 23) * (p5 ^ e5 * 31) *
      (p6 ^ e6 * 41) * (p7 ^ e7 * 43) * (p8 ^ e8 * 47) * (p9 ^ e9 * 53) * (p10 ^ e10 * 59) := by
    dsimp [N]; ring
  have hup : S * 59070903091200 ≤ N * 122484493247493 := by rw [hL, hR]; exact hmul
  have hNpos : 0 < N := by
    dsimp [N]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) e1) (pow_pos (by decide) e2)) (pow_pos (by decide) e3))
      (pow_pos (by decide) e4)) (pow_pos hp5.pos e5)) (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7))
      (pow_pos hp8.pos e8)) (pow_pos hp9.pos e9)) (pow_pos hp10.pos e10)
  have hcmp : 10 * 122484493247493 < 21 * 59070903091200 := by decide
  have h1 : 10 * S * 59070903091200 ≤ 10 * (N * 122484493247493) := by linarith
  have h2 : 10 * (N * 122484493247493) < 21 * N * 59070903091200 := by
    calc 10 * (N * 122484493247493) = N * (10 * 122484493247493) := by ring
      _ < N * (21 * 59070903091200) := Nat.mul_lt_mul_of_pos_left hcmp hNpos
      _ = 21 * N * 59070903091200 := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)

private lemma prime_ge31_not_dvd_2_6_38 {q E : ℕ} (hq : q.Prime) (hq31 : 31 ≤ q)
    (hmiss : E = 2 ∨ E = 6 ∨ E = 38) (hdvd : q ∣ E) : False := by
  rcases hmiss with rfl | rfl | rfl
  · have := Nat.le_of_dvd (by decide) hdvd; omega
  · have := Nat.le_of_dvd (by decide) hdvd; omega
  · rcases hq.dvd_mul.mp (show q ∣ 2 * 19 from hdvd) with h | h
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := Nat.le_of_dvd (by decide) h; omega

private lemma solve_10_prime {p5 p6 p7 p8 p9 p10 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9) (he10 : 1 ≤ e10)
    (hp5 : p5.Prime) (hp5_odd : Odd p5) (hp5_ok : p5 = 31 ∨ 37 ≤ p5)
    (hp6 : p6.Prime) (hp6_odd : Odd p6) (hp6_ge : 41 ≤ p6) (h56 : p5 < p6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (h67 : p6 < p7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h78 : p7 < p8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 < p9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (h910 : p9 < p10)
    (hbound : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT)
    (hweird : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).Weird)
    (hprim : ∀ d ∈ (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).properDivisors,
      d.Deficient) : False := by
  have hp3 : Nat.Prime 3 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hp23 : Nat.Prime 23 := by decide
  have hp5_ge : 31 ≤ p5 := by omega
  have hp7_ge : 43 ≤ p7 := prime_ge_43 hp7 (by omega)
  have hp8_ge : 47 ≤ p8 := prime_ge_47 hp8 (by omega)
  have hp9_ge : 53 ≤ p9 := prime_ge_53 hp9 (by omega)
  have hp10_ge : 59 ≤ p10 := prime_ge_59 hp10 (by omega)
  have h56_2 : p5 + 2 ≤ p6 := odd_prime_ge_add2 hp5_odd hp6_odd h56
  have h67_2 : p6 + 2 ≤ p7 := odd_prime_ge_add2 hp6_odd hp7_odd h67
  have h78_2 : p7 + 2 ≤ p8 := odd_prime_ge_add2 hp7_odd hp8_odd h78
  have h89_2 : p8 + 2 ≤ p9 := odd_prime_ge_add2 hp8_odd hp9_odd h89
  have h910_2 : p9 + 2 ≤ p10 := odd_prime_ge_add2 hp9_odd hp10_odd h910
  set M := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9
  set n := M * p10 ^ e10
  have hMpos : 0 < M := by
    dsimp [M]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (pow_pos hp3.pos e1) (pow_pos hp13.pos e2)) (pow_pos hp17.pos e3)) (pow_pos hp23.pos e4))
      (pow_pos hp5.pos e5)) (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)) (pow_pos hp9.pos e9)
  have hsig_M : sigma 1 M =
      powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 :=
    sigma_prod_9 hp3 hp13 hp17 hp23 hp5 hp6 hp7 hp8 hp9
      (by decide) (by decide) (by decide) (by omega) h56 h67 h78 h89
  have hcopM_p10 : M.Coprime p10 :=
    ((((((((cop_p hp3 hp10 (by omega)).pow_left e1).mul_left ((cop_p hp13 hp10 (by omega)).pow_left e2)).mul_left
      ((cop_p hp17 hp10 (by omega)).pow_left e3)).mul_left ((cop_p hp23 hp10 (by omega)).pow_left e4)).mul_left
      ((cop_p hp5 hp10 (by omega)).pow_left e5)).mul_left ((cop_p hp6 hp10 (by omega)).pow_left e6)).mul_left
      ((cop_p hp7 hp10 (by omega)).pow_left e7) |>.mul_left ((cop_p hp8 hp10 (by omega)).pow_left e8)).mul_left
      ((cop_p hp9 hp10 (by omega)).pow_left e9)
  have hsig_n : sigma 1 n = sigma 1 M * powSum p10 e10 := by
    have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
    rw [hm.map_mul_of_coprime (hcopM_p10.pow_right e10), sigma_one_apply_prime_pow hp10]
  have hab_n : 2 * n < sigma 1 n := abundant_sigma hweird.1
  have hab_exp : 2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 := by
    simpa only [n, M, hsig_n, hsig_M] using hab_n
  have h10_21 : 10 * sigma 1 n < 21 * n := by
    rw [hsig_n, hsig_M]
    exact upper_10_21 hp5 hp5_ge hp6 hp6_ge hp7 hp7_ge hp8 hp8_ge hp9 hp9_ge hp10 hp10_ge
  set E := sigma 1 n - 2 * n
  have hE_lt_n : E < n := by dsimp [E]; omega
  by_cases hE39 : 39 ≤ E
  · rcases covers_n_from_39 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10
      hp5 hp5_ge hp6 h56 hp6_ge hp7 h67 hp7_ge hp8 h78 hp8_ge hp9 h89 hp9_ge hp10 h910 hbound with
      ⟨SA10, hcov10, hn_ratio⟩
    have hn_ratio' : 3 * n ≤ 4 * SA10 := hn_ratio
    have hE_le : E ≤ SA10 := by dsimp [E]; omega
    rcases hcov10 E hE39 hE_le with ⟨T, hTsub, hTsum⟩
    exact hweird.2 (pseudoperfect_of_divisor_sum hweird.1 hE_lt_n T hTsub hTsum)
  · have hE_lt : E < 39 := Nat.lt_of_not_ge hE39
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hMpos (pow_pos hp10.pos e10))
    have h4sig : 4 ∣ sigma 1 n := by
      rw [hsig_n, hsig_M]
      exact four_dvd_sigma_10 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10
        hp5 hp5_ge hp6 hp6_odd hp6_ge hp7 hp7_odd hp7_ge hp8 hp8_odd hp8_ge
        hp9 hp9_odd hp9_ge hp10 hp10_odd hp10_ge hbound
    have hn_odd : Odd n := by
      dsimp [n, M]
      exact (((((((((Odd.pow (by decide : Odd 3)).mul (Odd.pow (by decide : Odd 13))).mul
        (Odd.pow (by decide : Odd 17))).mul (Odd.pow (by decide : Odd 23))).mul
        (Odd.pow hp5_odd)).mul (Odd.pow hp6_odd)).mul (Odd.pow hp7_odd)).mul
        (Odd.pow hp8_odd)).mul (Odd.pow hp9_odd)).mul (Odd.pow hp10_odd)
    have hE_mod4 : E % 4 = 2 := by
      rcases h4sig with ⟨a, ha⟩
      rcases hn_odd with ⟨b, hb⟩
      dsimp [E]; omega
    have hB_dvd : 137241 ∣ n := by
      have h1 : 27 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 3), by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
        _ = 27 * 3 ^ (e1 - 3) := by ring⟩
      have hB : 27 * 13 * 17 * 23 ∣ 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 :=
        Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul h1
          (dvd_pow_self 13 (by omega))) (dvd_pow_self 17 (by omega))) (dvd_pow_self 23 (by omega))
      exact dvd_trans hB (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _)
    have hno : ¬ ∃ T ⊆ n.divisors, T.sum id = E := fun ⟨T, hT, hTs⟩ =>
      hweird.2 (pseudoperfect_of_divisor_sum hweird.1 hE_lt_n T hT hTs)
    have hmiss := small_E_mod4_is_2_6_38 hn0 hB_dvd hE_lt hE_mod4 hno
    have hM_pd : M ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_right M _, by
      have hp10_pow : p10 ≤ p10 ^ e10 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp10.pos he10)
      have hp10_gt : 1 < p10 ^ e10 := by have := hp10.two_le; omega
      exact lt_mul_of_one_lt_right hMpos hp10_gt⟩
    have hdefM : sigma 1 M < 2 * M := deficient_sigma (Nat.ne_of_gt hMpos) (hprim M hM_pd)
    rw [hsig_M] at hdefM
    have hq_dvd_n : ∀ q ∈ [9, 13, 17, 23, p5, p6, p7, p8, p9], q ∣ n := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact dvd_trans (by decide : 9 ∣ 137241) hB_dvd
      · exact dvd_trans (by decide : 13 ∣ 137241) hB_dvd
      · exact dvd_trans (by decide : 17 ∣ 137241) hB_dvd
      · exact dvd_trans (by decide : 23 ∣ 137241) hB_dvd
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _) _) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _
    have hnd : ∀ q ∈ [9, 13, 17, 23, p5, p6, p7, p8, p9],
        ¬ q ∣ (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 *
          powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by
      intro q hq hqdvd
      have hq_sig : q ∣ sigma 1 n := by rw [hsig_n, hsig_M]; exact dvd_mul_of_dvd_left hqdvd _
      have hq_E : q ∣ E := Nat.dvd_sub hq_sig (dvd_mul_of_dvd_right (hq_dvd_n q hq) 2)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hmiss with h | h | h <;> rw [h] at hq_E <;> omega
      · rcases hmiss with h | h | h <;> rw [h] at hq_E <;> omega
      · rcases hmiss with h | h | h <;> rw [h] at hq_E <;> omega
      · rcases hmiss with h | h | h <;> rw [h] at hq_E <;> omega
      · exact prime_ge31_not_dvd_2_6_38 hp5 hp5_ge hmiss hq_E
      · exact prime_ge31_not_dvd_2_6_38 hp6 (by omega) hmiss hq_E
      · exact prime_ge31_not_dvd_2_6_38 hp7 (by omega) hmiss hq_E
      · exact prime_ge31_not_dvd_2_6_38 hp8 (by omega) hmiss hq_E
      · exact prime_ge31_not_dvd_2_6_38 hp9 (by omega) hmiss hq_E
    have he3_even : Even e3 := by
      rcases Nat.even_or_odd e3 with hev | hod
      · exact hev
      · exfalso
        have h9 : 9 ∣ powSum 17 e3 := nine_dvd_powSum_17_of_odd hod
        apply hnd 9 (by simp)
        have heq : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 *
            powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 =
          powSum 17 e3 * (powSum 3 e1 * powSum 13 e2 * powSum 23 e4 *
            powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by ring
        rw [heq]; exact dvd_mul_of_dvd_left h9 _
    have hge39 := small_E_impossible he1 he2 he3_even he3 he4
      hp5 hp5_odd hp5_ok he5 hp6 hp6_odd hp6_ge h56_2 he6 hp7 hp7_odd hp7_ge h67_2 he7
      hp8 hp8_odd hp8_ge h78_2 he8 hp9 hp9_odd hp9_ge h89_2 he9
      hp10 hp10_odd hp10_ge h910_2 he10 hbound hdefM hab_exp hnd
    have hE_eq : E = powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 *
        powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 -
      2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
      dsimp [E, n, M]; rw [hsig_n, hsig_M]
    omega

private theorem main_solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
  constructor
  · intro xs ys ⟨hxs, hys_fold, hys_len⟩ _ n0 hlt hweird hdef
    rcases xs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩ <;> simp at hxs
    rcases hxs with ⟨⟨_, hx1_p, he1⟩, ⟨_, hx2_p, he2⟩, ⟨_, hx3_p, he3⟩, ⟨_, hx4_p, he4⟩⟩
    rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hys_len
    simp only [List.foldr_cons, List.foldr_nil] at hys_fold
    rcases hys_fold with ⟨hp5_ge33, _, hp5, hp5_odd, he5,
      h56, _, hp6, hp6_odd, he6,
      h67, _, hp7, hp7_odd, he7,
      h78, _, hp8, hp8_odd, he8,
      h89, _, hp9, hp9_odd, he9,
      h910, _, hp10, hp10_odd, he10, _⟩
    have hn_eq : n0 = 3 ^ x1.2 * 13 ^ x2.2 * 17 ^ x3.2 * 23 ^ x4.2 *
        y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 * y4.1 ^ y4.2 * y5.1 ^ y5.2 * y6.1 ^ y6.2 := by
      dsimp only [n0]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, ← hx1_p, ← hx2_p, ← hx3_p, ← hx4_p]
      ring
    rw [hn_eq] at hlt hweird hdef
    have hp5_ge37 : 37 ≤ y1.1 := prime_ge_37 hp5 hp5_ge33
    have hp6_ge41 : 41 ≤ y2.1 := prime_ge_41 hp6 (by omega)
    exact solve_10_prime he1 he2 he3 he4 he5 he6 he7 he8 he9 he10
      hp5 hp5_odd (Or.inr hp5_ge37) hp6 hp6_odd hp6_ge41 (by omega)
      hp7 hp7_odd (by omega) hp8 hp8_odd (by omega) hp9 hp9_odd (by omega)
      hp10 hp10_odd (by omega) hlt hweird hdef
  · intro xs ys ⟨hxs, hys_fold, hys_len⟩ _ n0 hlt hweird hdef
    rcases xs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩ <;> simp at hxs
    rcases hxs with ⟨⟨_, hx1_p, he1⟩, ⟨_, hx2_p, he2⟩, ⟨_, hx3_p, he3⟩, ⟨_, hx4_p, he4⟩, ⟨_, hx5_p, he5⟩⟩
    rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | _⟩⟩⟩⟩⟩ <;> simp at hys_len
    simp only [List.foldr_cons, List.foldr_nil] at hys_fold
    rcases hys_fold with ⟨hp6_ge39, _, hp6, hp6_odd, he6,
      h67, _, hp7, hp7_odd, he7,
      h78, _, hp8, hp8_odd, he8,
      h89, _, hp9, hp9_odd, he9,
      h910, _, hp10, hp10_odd, he10, _⟩
    have hn_eq : n0 = 3 ^ x1.2 * 13 ^ x2.2 * 17 ^ x3.2 * 23 ^ x4.2 * 31 ^ x5.2 *
        y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 * y4.1 ^ y4.2 * y5.1 ^ y5.2 := by
      dsimp only [n0]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, ← hx1_p, ← hx2_p, ← hx3_p, ← hx4_p, ← hx5_p]
      ring
    rw [hn_eq] at hlt hweird hdef
    have hp6_ge41 : 41 ≤ y1.1 := prime_ge_41 hp6 hp6_ge39
    exact solve_10_prime he1 he2 he3 he4 he5 he6 he7 he8 he9 he10
      (by decide : Nat.Prime 31) (by decide : Odd 31) (Or.inl rfl) hp6 hp6_odd hp6_ge41 (by omega)
      hp7 hp7_odd (by omega) hp8 hp8_odd (by omega) hp9 hp9_odd (by omega)
      hp10 hp10_odd (by omega) hlt hweird hdef

end Erdos470Conj10P

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 :=
  Erdos470Conj10P.main_solution
