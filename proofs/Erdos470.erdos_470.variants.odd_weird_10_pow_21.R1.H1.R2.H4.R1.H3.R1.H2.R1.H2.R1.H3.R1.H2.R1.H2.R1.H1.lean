import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Max-Henning-Junghans

/- If the exponent of 19 exceeds one, take 3^3 * 7 * 19^2 times the
first eight of the nine remaining primes. Their geometric mean is at most
63, so the sum of their reciprocals forces this proper divisor to be abundant. -/
open Nat

namespace OddWeird19

private def total (n : ℕ) := ∑ d ∈ n.divisors, d

private lemma total_mul {m n : ℕ} (h : m.Coprime n) :
    total (m * n) = total m * total n := h.sum_divisors_mul

private lemma base_total : total 68229 = 121920 := by
  rw [show (68229 : ℕ) = 3^3 * 7 * 19^2 by decide]
  rw [total_mul (m := 3^3 * 7) (n := 19^2) (by decide),
      total_mul (m := 3^3) (n := 7) (by decide)]
  unfold total
  rw [Nat.divisors_prime_pow (by decide : Nat.Prime 3),
      Nat.divisors_prime_pow (by decide : Nat.Prime 19)]
  norm_num [Finset.sum_map, Finset.sum_range_succ, Nat.divisors_prime_pow,
    (show Nat.Prime 7 by decide).divisors]

private lemma coprime_list {a : ℕ} {l : List ℕ}
    (h : ∀ p ∈ l, a.Coprime p) : a.Coprime l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.prod_cons]
    exact (h p (by simp)).mul_right (ih fun q hq => h q (by simp [hq]))

private lemma prime_product {l : List ℕ} (pr : ∀ p ∈ l, Nat.Prime p)
    (ord : l.Pairwise (· < ·)) :
    total l.prod = (l.map Nat.succ).prod := by
  induction l with
  | nil => simp [total]
  | cons p l ih =>
    obtain ⟨lt, rest⟩ := List.pairwise_cons.mp ord
    have hp := pr p (by simp)
    have ps : ∀ q ∈ l, Nat.Prime q := fun q h => pr q (by simp [h])
    have cop : p.Coprime l.prod := coprime_list fun q h =>
      (Nat.coprime_primes hp (ps q h)).mpr (lt q h).ne
    rw [List.prod_cons, total_mul cop, ih ps rest, List.map_cons, List.prod_cons]
    have tp : total p = p + 1 := by
      simp [total, hp.divisors, Ne.symm hp.ne_one, add_comm]
    rw [tp, Nat.succ_eq_add_one]

-- Sum log(63 / p) ≤ sum (63 / p - 1), keeping the product in the logarithm.
private lemma mean_bound (l : List ℕ) (pos : ∀ p ∈ l, 0 < p) :
    Real.log (63 ^ l.length / (l.prod : ℝ)) + l.length ≤
      63 * (l.map fun (p : ℕ) => 1 / (p : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := pos p (by simp)
    have h : ∀ q ∈ l, 0 < q := fun q hq => pos q (by simp [hq])
    have hl := List.prod_pos h
    have step := Real.log_le_sub_one_of_pos (show (0:ℝ) < 63 / p by positivity)
    rw [List.length_cons, pow_succ, List.prod_cons, Nat.cast_mul,
      show (63:ℝ)^l.length * 63 / (p * (l.prod : ℝ)) =
        63 / p * (63^l.length / (l.prod : ℝ)) by ring,
      Real.log_mul (by positivity) (by positivity), List.map_cons, List.sum_cons,
      Nat.cast_add, Nat.cast_one]
    simp only [div_eq_mul_inv] at step ih ⊢
    linarith [ih h]

private lemma expand_bound (l : List ℕ) (pos : ∀ p ∈ l, 0 < p) :
    (1 + (l.map fun (p : ℕ) => 1 / (p : ℝ)).sum) * l.prod ≤
      (↑((l.map Nat.succ).prod) : ℝ) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := pos p (by simp)
    have h : ∀ q ∈ l, 0 < q := fun q hq => pos q (by simp [hq])
    have extra : (0 : ℝ) ≤ (l.map fun (p : ℕ) => 1 / (p : ℝ)).sum := by
      apply List.sum_nonneg
      simp only [List.mem_map]
      rintro _ ⟨a, _, rfl⟩
      positivity
    have weak : (l.prod : ℝ) ≤ (↑((l.map Nat.succ).prod) : ℝ) :=
      le_trans (by nlinarith) (ih h)
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.succ_eq_add_one, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have cancel : (1 / (p : ℝ)) * p = 1 := one_div_mul_cancel (by positivity)
    linarith [mul_le_mul_of_nonneg_left (ih h) (Nat.cast_nonneg (α := ℝ) p),
      congrArg (fun x : ℝ => x * l.prod) cancel]

private lemma abundant_prefix (l : List ℕ) (len : l.length = 8)
    (pr : ∀ p ∈ l, Nat.Prime p) (large : ∀ p ∈ l, 19 < p)
    (ord : l.Pairwise (· < ·)) (bound : l.prod ≤ 63^8) :
    Nat.Abundant (68229 * l.prod) := by
  have pos : ∀ p ∈ l, 0 < p := fun p h => (pr p h).pos
  have hp := List.prod_pos pos
  have cop : Nat.Coprime 68229 l.prod := by
    apply coprime_list
    intro p h
    have cp : ∀ q : ℕ, Nat.Prime q → q ≤ 19 → q.Coprime p :=
      fun q hq hle => (Nat.coprime_primes hq (pr p h)).mpr (hle.trans_lt (large p h)).ne
    exact (((cp 3 (by decide) (by decide)).pow_left 3).mul_left
      (cp 7 (by decide) (by decide))).mul_left ((cp 19 (by decide) (by decide)).pow_left 2)
  have he := mean_bound l pos
  rw [len] at he
  have hl : 0 ≤ Real.log (63^8 / (l.prod : ℝ)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast bound))
  have hs : (8:ℝ) ≤ 63 * (l.map fun (p : ℕ) => 1 / (p : ℝ)).sum := by
    rw [Nat.cast_ofNat] at he
    linarith
  rw [Nat.abundant_iff_sum_divisors]
  change 2 * (68229 * l.prod) < total (68229 * l.prod)
  rw [total_mul cop, base_total, prime_product pr ord]
  have result : (2:ℝ) * (68229 * l.prod) < 121920 * (↑((l.map Nat.succ).prod) : ℝ) := by
    have hpos : (0 : ℝ) < l.prod := by positivity
    linarith [mul_le_mul_of_nonneg_right hs hpos.le, expand_bound l pos]
  exact_mod_cast result

private abbrev Factors := List (ℕ × ℕ)

private def powers (ys : Factors) := (ys.map fun x => x.1 ^ x.2).prod

private def valid (ys : Factors) (start : ℕ) :=
  ys.foldr (fun x rest cutoff =>
    cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
    (fun _ : ℕ => True) start

private lemma extract {ys : Factors} {start : ℕ} (h : valid ys start) :
    (ys.map Prod.fst).prod ∣ powers ys ∧ 0 < powers ys ∧
    ∀ p ∈ ys.map Prod.fst, Nat.Prime p := by
  induction ys generalizing start with
  | nil => simp [powers]
  | cons x xs ih =>
    obtain ⟨_, _, hp, _, he, ht⟩ := h
    obtain ⟨hd, hpos, hpr⟩ := ih ht
    rw [List.map_cons, List.prod_cons]
    change x.1 * _ ∣ x.1 ^ x.2 * powers xs ∧ 0 < x.1 ^ x.2 * powers xs ∧ _
    refine ⟨mul_dvd_mul (dvd_pow_self _ he.ne') hd, Nat.mul_pos (pow_pos hp.pos _) hpos, ?_⟩
    simpa using And.intro hp hpr

private lemma no_tail (ps : List ℕ) (hlen : ps.length = 9)
    (hpr : ∀ p ∈ ps, Nat.Prime p) (hbig : ∀ p ∈ ps, 19 < p)
    (hs : ps.Pairwise (· < ·)) {n : ℕ} (hn : 0 < n) (hb : n < 10^21)
    (hd : 68229 * ps.prod ∣ n) (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    False := by
  cases ps using List.reverseRecOn with
  | nil => simp at hlen
  | append_singleton l q =>
    simp only [List.length_append, List.length_singleton] at hlen
    have len : l.length = 8 := by omega
    obtain ⟨ord, _, lt⟩ := List.pairwise_append.mp hs
    have pr : ∀ p ∈ l, Nat.Prime p := fun p h => hpr p (by simp [h])
    have big : ∀ p ∈ l, 19 < p := fun p h => hbig p (by simp [h])
    have hq : 19 < q := hbig q (by simp)
    rw [List.prod_append, List.prod_singleton, ← mul_assoc] at hd
    have sz := Nat.le_of_dvd hn hd
    have bound : l.prod ≤ 63^8 := by
      by_cases h : q ≤ 63
      · have comp : l.prod ≤ (l.map fun _ => (63 : ℕ)).prod := by
          simpa using (List.prod_le_prod' (l := l) (f := id) (g := fun _ => (63 : ℕ))
            fun p hp => (lt p hp q (by simp)).le.trans h)
        simpa [List.map_const', len] using comp
      · by_contra! hlarge
        have hmin := Nat.mul_le_mul (Nat.mul_le_mul_left 68229 hlarge.le) (le_of_not_ge h)
        omega
    have pos := List.prod_pos (s := l) (fun p h => (pr p h).pos)
    have hlt : 68229 * l.prod < n :=
      lt_of_lt_of_le (lt_mul_of_one_lt_right (by positivity) (show 1 < q by omega)) sz
    have hmem := Nat.mem_properDivisors.mpr
      (And.intro (dvd_trans (dvd_mul_right (68229 * l.prod) q) hd) hlt)
    have ha := abundant_prefix l len pr big ord bound
    exact (not_lt_of_ge (hdef _ hmem).le) ha

end OddWeird19

open OddWeird19

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro fixed xs ys fit sorted
  obtain ⟨slots, tail, len⟩ := fit
  change valid ys 21 at tail
  change ys.length = 9 at len
  cases slots
  rename_i a _ ha s1
  cases s1
  rename_i b _ hb s2
  cases s2
  rename_i c _ hc s3
  cases s3
  have ea : a = (3, 3) := Prod.ext ha.2.1.symm (ha.2.2.2 rfl).symm
  have eb : b = (7, 1) := Prod.ext hb.2.1.symm (hb.2.2.2 rfl).symm
  have ec : c.1 = 19 := hc.2.1.symm
  subst a b
  by_cases h : c.2 = 1
  · exact fixed _ ys ⟨.cons ha (.cons hb (.cons ⟨hc.1, hc.2.1, hc.2.2.1, fun _ => h.symm⟩ .nil)), tail, len⟩ sorted
  have h1 : 1 ≤ c.2 := hc.2.2.1
  have h2 : 2 ≤ c.2 := by omega
  obtain ⟨div, pos, pr⟩ := extract tail
  have ord := sorted.2
  simp only [List.cons_append, List.nil_append, List.pairwise_cons] at ord
  have big : ∀ p ∈ ys.map Prod.fst, 19 < p := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact ec ▸ ord.2.2.1 x hx
  have inc : (ys.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.mpr ord.2.2.2
  change let n := 3^3 * (7^1 * (c.1 ^ c.2 * powers ys)); n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  rw [ec]
  dsimp only
  intro bound _ primitive
  refine no_tail (ys.map Prod.fst) (by simpa using len) pr big inc (by positivity) bound ?_ primitive
  rw [← mul_assoc, ← mul_assoc]
  exact mul_dvd_mul (mul_dvd_mul (dvd_refl (3^3 * 7^1)) (Nat.pow_dvd_pow 19 h2)) div
