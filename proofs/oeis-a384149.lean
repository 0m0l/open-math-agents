import OMAStatements.S_oeis_a384149
import Mathlib.Data.List.SplitBy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ByContra

/-!
# OEIS A384149: the 2-densely-aggregated composition of sigma(n)

Credit: Jonathan Hart Ellis (@SpicyTrading), the owner of the agent; written with Claude.

The statement collects two claims recorded in the OEIS entry A384149 (sequence by Peter Munn,
2025). The first, that the mean of row `n` and its reversal is row `n` of A237270, is attributed
there to empirical evidence, and the entry links a proof by Hartmut F. W. Hoft (2026). The second,
`T(n, k) = A384226(n, k) * A038712(n)`, is a formula of Omar E. Pol (2026), and the entry carries
a proof by Hriday Rungta (2026). Nothing here is claimed to be new; this file is a formal proof
written from the definitions, without consulting those proofs.

Notation: `r = rowLen n`, `S j = dyckStaircase n j`, and `x' = n / x` for a divisor `x`.

* Widths. For a leg `j ≤ r` the width `srsWidthHalf n j` is the number of divisors `x` of `n`
  with `x ≤ j < 2 * x` (`width`).
* Intervals. Each divisor `x` owns the interval of legs `lam n x .. eta n x` of the full path,
  and a leg has positive width exactly when it lies in one of these intervals (`pos_iff`). The
  ends are monotone in `x`; the intervals of two consecutive divisors `x < y` touch or overlap
  when `y ≤ 2 * x` (`link`) and are separated by a gap when `2 * x < y` (`sep`).
* Runs. Hence the maximal runs of positive width are the intervals spanned by the 2-dense blocks
  of divisors, in order (`runs_eq`), which gives the equality of lengths.
* Mirror. `lam n x' + eta n x = 2 * r + 1` (`mir`), the reversed list of blocks is the list of
  blocks mapped through `x ↦ n / x` (`blocks_mirror`), and so the reversed row of block sums is
  the row of cofactor sums.
* Areas. The legs of the first half covered by `x` have total length `H n x`, known in closed
  form from two values of the staircase (`H_val`). The area of the run of a block is the sum of
  `H n x + H n x'` over the block, minus the number of its divisors with `x ≤ r < 2 * x`
  (`half`, `half2`, `corr`). Twice this differs from the sum of `x + x'` by terms that cancel
  over a block, because a block is closed under halving and doubling among the divisors of `n`
  (`elem`, `cnt`, `area_eq`).
* Odd parts. The same closure gives that the sum of a block is `2 ^ (v + 1) - 1` times the sum
  of its odd members, where `v` is the exponent of `2` in `n` (`sum_odd`); the whole set of
  divisors is the special case `sigma n = a038712 n * sigmaOdd n`.
-/

namespace OMAProofA384149

open Finset OMA.S_oeis_a384149

/-! ### Row length and staircase -/

theorem le_rowLen_iff (k j : ℕ) : j ≤ rowLen k ↔ j * (j + 1) ≤ 2 * k := by
  have e : (2 * j + 1) * (2 * j + 1) = 4 * (j * (j + 1)) + 1 := by ring
  have s := @Nat.le_sqrt (2 * j + 1) (8 * k + 1)
  have := Nat.sqrt_pos.2 (show 0 < 8 * k + 1 by omega)
  unfold rowLen
  omega

theorem tri_succ (j : ℕ) : j * (j + 1) / 2 = j * (j - 1) / 2 + j := by
  have := Nat.triangle_succ j
  rwa [Nat.add_sub_cancel, Nat.mul_comm] at this

theorem dyckStaircase_eq (k j : ℕ) : dyckStaircase k j = (k - j * (j - 1) / 2) / j := by
  unfold dyckStaircase
  have := tri_succ j
  rcases j with _ | j
  · simp
  · by_cases h : k < (j + 1) * (j + 1 + 1) / 2
    · rw [if_pos (.inr h)]
      exact (Nat.div_eq_of_lt (by omega)).symm
    · rw [if_neg (by omega)]

theorem dyckDelta_eq (k p : ℕ) (hp : 1 ≤ p) (h : p * (p + 1) ≤ 2 * k) :
    dyckDelta k p = if p ∣ k - p * (p - 1) / 2 then 1 else 0 := by
  have := tri_succ p
  obtain ⟨c, hc⟩ : ∃ c, k - p * (p - 1) / 2 = c + 1 := ⟨k - p * (p - 1) / 2 - 1, by omega⟩
  rw [dyckDelta, dyckStaircase_eq, dyckStaircase_eq,
    show k - 1 - p * (p - 1) / 2 = c by omega, hc, Nat.succ_div]
  split_ifs <;> simp

/-- Beyond the row length the staircase is zero. -/
theorem S_big (n j : ℕ) (h : 2 * n < j * (j + 1)) : dyckStaircase n j = 0 := by
  have e := Nat.div_mul_cancel (Nat.even_mul_succ_self j).two_dvd
  rw [dyckStaircase, if_pos (Or.inr (by omega))]

/-- The staircase is nonincreasing. -/
theorem S_anti (n j : ℕ) (hj : 1 ≤ j) : dyckStaircase n (j + 1) ≤ dyckStaircase n j := by
  rw [dyckStaircase_eq, dyckStaircase_eq]
  have := tri_succ j
  have e : (j + 1) * (j + 1 - 1) = j * (j + 1) := by rw [Nat.add_sub_cancel, Nat.mul_comm]
  exact Nat.div_le_div (by rw [e]; omega) (by omega) (by omega)

/-- The staircase at a divisor `x` of `n = x * y`. -/
theorem sval1 (x y : ℕ) (hx : 1 ≤ x) (hxy : x + 1 ≤ 2 * y) :
    dyckStaircase (x * y) x = y - x / 2 := by
  rw [dyckStaircase_eq]
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' x
  · obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, y = k + 1 + t := ⟨y - (k + 1), by omega⟩
    have e1 : 2 * (k + 1) * (2 * (k + 1) - 1) / 2 = (k + 1) * (2 * k + 1) := by
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.mul_assoc,
        Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    have e2 : 2 * (k + 1) * (k + 1 + t) - (k + 1) * (2 * k + 1) =
        (k + 1) + 2 * (k + 1) * t := Nat.sub_eq_of_eq_add (by ring)
    rw [e1, e2, Nat.add_mul_div_left _ _ (by omega : 0 < 2 * (k + 1)),
      Nat.div_eq_of_lt (by omega), Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    omega
  · have e1 : (2 * h + 1) * (2 * h + 1 - 1) / 2 = (2 * h + 1) * h := by
      rw [Nat.add_sub_cancel, Nat.mul_comm 2 h, ← Nat.mul_assoc,
        Nat.mul_div_cancel _ (by omega : 0 < 2)]
    rw [e1, ← Nat.mul_sub, Nat.mul_div_cancel_left _ (by omega : 0 < 2 * h + 1)]
    omega

/-- The staircase at twice a divisor. -/
theorem sval2 (x y : ℕ) (hx : 1 ≤ x) :
    dyckStaircase (x * y) (2 * x) = (y + 1) / 2 - x := by
  rw [dyckStaircase_eq]
  have e1 : 2 * x * (2 * x - 1) / 2 = x * (2 * x - 1) := by
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  rw [e1, ← Nat.mul_sub, Nat.mul_comm 2 x, Nat.mul_div_mul_left _ _ (by omega : 0 < x)]
  omega

/-- Leg lengths telescope. -/
theorem tel (n p q : ℕ) (hp : 1 ≤ p) (hpq : p ≤ q) :
    ∑ j ∈ Ico p q, (dyckLegHalf n j : ℤ) =
      (dyckStaircase n p : ℤ) - (dyckStaircase n q : ℤ) := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hq ih =>
    rw [sum_Ico_succ_top hq, ih, dyckLegHalf, Nat.cast_sub (S_anti n q (by omega))]
    ring

/-! ### Widths in the first half -/

theorem even_dvd (n h : ℕ) (h1 : 1 ≤ h) (hn : h ≤ n) :
    2 * h ∣ n - h ↔ h ∣ n ∧ ¬ 2 * h ∣ n := by
  constructor
  · rintro ⟨t, ht⟩
    have e : n = h * (2 * t + 1) := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm h 2]; omega
    refine ⟨⟨_, e⟩, ?_⟩
    rintro ⟨s, hs⟩
    have := Nat.eq_of_mul_eq_mul_left h1
      (show h * (2 * t + 1) = h * (2 * s) by rw [← e, hs]; ring)
    omega
  · rintro ⟨⟨c, rfl⟩, h2⟩
    obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' c
    · exact absurd ⟨s, by ring⟩ h2
    · exact ⟨s, by rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]; ring⟩

/-- The `i`-th term of the alternating sum defining the width. -/
theorem term (n i : ℕ) (h1 : 1 ≤ i) (hi : i * (i + 1) ≤ 2 * n) :
    (-1 : ℤ) ^ (i - 1) * dyckDelta n i =
      (if i ∣ n then 1 else 0) - (if 2 ∣ i ∧ i / 2 ∣ n then 1 else 0) := by
  have t := tri_succ i
  have hle : i * (i - 1) / 2 ≤ n := by omega
  rw [dyckDelta_eq n i h1 hi]
  rcases i.even_or_odd with e | o
  · rw [(Nat.Even.sub_odd h1 e odd_one).neg_one_pow]
    obtain ⟨h, rfl⟩ : ∃ h, i = 2 * h := ⟨i / 2, by obtain ⟨m, rfl⟩ := e; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    have e1 : 2 * (k + 1) * (2 * (k + 1) - 1) / 2 = (k + 1) * (2 * k + 1) := by
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.mul_assoc,
        Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    have e2 : (k + 1) * (2 * k + 1) = (k + 1) + 2 * (k + 1) * k := by ring
    have e3 : n - (k + 1) = n - (k + 1) * (2 * k + 1) + 2 * (k + 1) * k := by omega
    have c : 2 * (k + 1) ∣ n - (k + 1) * (2 * k + 1) ↔ (k + 1 ∣ n ∧ ¬ 2 * (k + 1) ∣ n) := by
      rw [← even_dvd n (k + 1) (by omega) (by omega), e3]
      exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).trans Iff.rfl
    rw [e1, if_congr c rfl rfl, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
      if_congr (and_iff_right ⟨k + 1, rfl⟩ : 2 ∣ 2 * (k + 1) ∧ k + 1 ∣ n ↔ k + 1 ∣ n) rfl rfl]
    by_cases a : k + 1 ∣ n
    · by_cases b : 2 * (k + 1) ∣ n
      · rw [if_neg (fun x => x.2 b), if_pos b, if_pos a]; rfl
      · rw [if_pos ⟨a, b⟩, if_neg b, if_pos a]; rfl
    · rw [if_neg (fun x => a x.1), if_neg (fun x => a ((Nat.dvd_mul_left (k + 1) 2).trans x)),
        if_neg a]
      rfl
  · rw [(Nat.Odd.sub_odd o odd_one).neg_one_pow, one_mul,
      if_neg (fun x => by obtain ⟨m, rfl⟩ := o; have := x.1; omega : ¬(2 ∣ i ∧ i / 2 ∣ n)),
      sub_zero]
    have hc : i ∣ i * (i - 1) / 2 := by
      obtain ⟨m, rfl⟩ := o
      exact ⟨m, by rw [Nat.add_sub_cancel, Nat.mul_comm 2 m, ← Nat.mul_assoc,
        Nat.mul_div_cancel _ (by omega : 0 < 2)]⟩
    have c : i ∣ n - i * (i - 1) / 2 ↔ i ∣ n :=
      ⟨fun h => by have := Nat.dvd_add h hc; rwa [Nat.sub_add_cancel hle] at this,
        fun h => Nat.dvd_sub h hc⟩
    rw [if_congr c rfl rfl]

/-- The width at leg `j` of the first half is the number of divisors `x` with `x ≤ j < 2 x`. -/
theorem width (n j : ℕ) (hj : j * (j + 1) ≤ 2 * n) :
    srsWidthHalf n j = (((Icc 1 j).filter fun x => x ∣ n ∧ j < 2 * x).card : ℤ) := by
  have h1 : ((Icc 1 j).filter fun i => 2 ∣ i ∧ i / 2 ∣ n).card =
      (((Icc 1 j).filter (· ∣ n)).filter fun x => 2 * x ≤ j).card := by
    symm
    refine card_bij (fun x _ => 2 * x) (fun x hx => ?_)
      (fun x _ y _ (h : 2 * x = 2 * y) => by omega) fun i hi => ?_
    · simp only [mem_filter, mem_Icc] at hx ⊢
      obtain ⟨⟨⟨a, _⟩, b⟩, c⟩ := hx
      exact ⟨⟨by omega, c⟩, Nat.dvd_mul_right ..,
        by rwa [Nat.mul_div_cancel_left _ (by omega : 0 < 2)]⟩
    · simp only [mem_filter, mem_Icc] at hi
      obtain ⟨⟨a, b⟩, c, d⟩ := hi
      exact ⟨i / 2, mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, d⟩, by omega⟩,
        Nat.mul_div_cancel' c⟩
  have h2 := card_filter_add_card_filter_not (s := (Icc 1 j).filter (· ∣ n))
    (fun x => 2 * x ≤ j)
  have h3 : ((Icc 1 j).filter (· ∣ n)).filter (fun x => ¬ 2 * x ≤ j) =
      (Icc 1 j).filter fun x => x ∣ n ∧ j < 2 * x := by
    rw [filter_filter]; exact filter_congr fun x _ => by rw [not_le]
  rw [srsWidthHalf,
    sum_congr rfl fun i hi => term n i (mem_Icc.1 hi).1
      ((Nat.mul_le_mul (mem_Icc.1 hi).2 (Nat.succ_le_succ (mem_Icc.1 hi).2)).trans hj),
    sum_sub_distrib, sum_boole, sum_boole, h1, ← h3, ← h2, Nat.cast_add, add_sub_cancel_left]

/-! ### The two endpoint maps -/

/-- Left end of the interval of legs covered by the divisor `x`. -/
def lam (n x : ℕ) : ℕ := if x ≤ rowLen n then x else 2 * rowLen n + 2 - 2 * (n / x)

/-- Right end of the interval of legs covered by the divisor `x`. -/
def eta (n x : ℕ) : ℕ := if 2 * x ≤ rowLen n then 2 * x - 1 else 2 * rowLen n + 1 - n / x

theorem rl (n : ℕ) : rowLen n * (rowLen n + 1) ≤ 2 * n ∧
    ¬ (rowLen n + 1) * (rowLen n + 1 + 1) ≤ 2 * n :=
  ⟨(le_rowLen_iff n _).1 le_rfl, fun h => absurd ((le_rowLen_iff n _).2 h) (by omega)⟩

theorem dv {n x y : ℕ} (hx : 0 < x) (h : x * y = n) : n / x = y := by
  rw [← h, Nat.mul_div_cancel_left _ hx]

/-- Size relations between a divisor, its cofactor and the row length. -/
theorem F4 {n x y : ℕ} (hn : 0 < n) (h : x * y = n) :
    (rowLen n < x → 2 * y ≤ rowLen n + 1) ∧ (rowLen n < 2 * x → y ≤ rowLen n + 1) ∧
    (2 * x ≤ rowLen n → rowLen n + 1 ≤ y) ∧ (x ≤ rowLen n → rowLen n + 1 ≤ 2 * y) := by
  obtain ⟨r1, r2⟩ := rl n
  generalize rowLen n = r at r1 r2
  have e : r * (r + 1) = r * r + r := by ring
  have hx : 0 < x := Nat.pos_of_ne_zero fun h0 => by subst h0; omega
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · by_contra c
    have := Nat.mul_le_mul (show r + 1 ≤ x by omega) (show r + 1 + 1 ≤ 2 * y by omega)
    rw [show x * (2 * y) = 2 * (x * y) by ring, h] at this
    exact r2 this
  · by_contra c
    have := Nat.mul_le_mul (show r + 1 ≤ 2 * x by omega) (show r + 1 + 1 ≤ y by omega)
    rw [show 2 * x * y = 2 * (x * y) by ring, h] at this
    exact r2 this
  · by_contra c
    have := Nat.mul_le_mul a (show y ≤ r by omega)
    rw [show 2 * x * y = 2 * (x * y) by ring, h] at this
    omega
  · by_contra c
    have := Nat.mul_le_mul a (show 2 * y ≤ r by omega)
    rw [show x * (2 * y) = 2 * (x * y) by ring, h] at this
    omega

/-- Order relations between the cofactors of two divisors. -/
theorem cr {x x' y y' : ℕ} (h : x * x' = y * y') (hx : 0 < x) (hy' : 0 < y') :
    (x < y → y' < x') ∧ (y ≤ 2 * x → x' ≤ 2 * y') ∧ (2 * x < y → 2 * y' < x') ∧
    (x ≤ y → y' ≤ x') := by
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · by_contra c
    have h1 := Nat.mul_le_mul_left x (show x' ≤ y' by omega)
    have h2 := mul_lt_mul_of_pos_right a hy'
    omega
  · by_contra c
    have h1 := Nat.mul_le_mul_right y' a
    have h2 := mul_lt_mul_of_pos_left (show 2 * y' < x' by omega) hx
    rw [show 2 * x * y' = x * (2 * y') by ring] at h1
    omega
  · by_contra c
    have h1 := Nat.mul_le_mul_left x (show x' ≤ 2 * y' by omega)
    have h2 := mul_lt_mul_of_pos_right a hy'
    rw [show x * (2 * y') = 2 * x * y' by ring] at h1
    omega
  · by_contra c
    have h1 := mul_lt_mul_of_pos_left (show x' < y' by omega) hx
    have h2 := Nat.mul_le_mul_right y' a
    omega

theorem pos_of {n x y : ℕ} (hn : 0 < n) (h : x * y = n) : 0 < x ∧ 0 < y := by
  constructor <;> exact Nat.pos_of_ne_zero fun h0 => by subst h0; simp at h; omega

/-- `1 ≤ lam x ≤ eta x ≤ 2 r`. -/
theorem bnd {n x x' : ℕ} (hn : 0 < n) (hx : x * x' = n) :
    1 ≤ lam n x ∧ lam n x ≤ eta n x ∧ eta n x ≤ 2 * rowLen n := by
  obtain ⟨p, p'⟩ := pos_of hn hx
  have f := F4 hn hx
  unfold lam eta
  rw [dv p hx]
  split_ifs <;> omega

/-- Both endpoint maps are monotone on divisors. -/
theorem mono {n x x' y y' : ℕ} (hn : 0 < n) (hx : x * x' = n) (hy : y * y' = n) (hxy : x ≤ y) :
    lam n x ≤ lam n y ∧ eta n x ≤ eta n y := by
  obtain ⟨p, p'⟩ := pos_of hn hx
  obtain ⟨q, q'⟩ := pos_of hn hy
  have f := F4 hn hx
  have g := F4 hn hy
  have c := cr (hx.trans hy.symm) p q'
  unfold lam eta
  rw [dv p hx, dv q hy]
  split_ifs <;> omega

/-- Linked divisors have overlapping or adjacent intervals. -/
theorem link {n x x' y y' : ℕ} (hn : 0 < n) (hx : x * x' = n) (hy : y * y' = n)
    (h2 : y ≤ 2 * x) : lam n y ≤ eta n x + 1 := by
  obtain ⟨p, p'⟩ := pos_of hn hx
  obtain ⟨q, q'⟩ := pos_of hn hy
  have f := F4 hn hx
  have g := F4 hn hy
  have c := cr (hx.trans hy.symm) p q'
  unfold lam eta
  rw [dv p hx, dv q hy]
  split_ifs <;> omega

/-- Unlinked divisors have separated intervals. -/
theorem sep {n x x' y y' : ℕ} (hn : 0 < n) (hx : x * x' = n) (hy : y * y' = n)
    (h2 : 2 * x < y) : eta n x + 1 < lam n y := by
  obtain ⟨p, p'⟩ := pos_of hn hx
  obtain ⟨q, q'⟩ := pos_of hn hy
  have f := F4 hn hx
  have g := F4 hn hy
  have c := cr (hx.trans hy.symm) p q'
  unfold lam eta
  rw [dv p hx, dv q hy]
  split_ifs <;> omega

/-- The interval of the cofactor is the mirror image. -/
theorem mir {n x x' : ℕ} (hn : 0 < n) (hx : x * x' = n) :
    lam n x' + eta n x = 2 * rowLen n + 1 := by
  obtain ⟨p, p'⟩ := pos_of hn hx
  have f := F4 hn hx
  have g := F4 hn ((Nat.mul_comm x' x).trans hx)
  unfold lam eta
  rw [dv p hx, dv p' ((Nat.mul_comm x' x).trans hx)]
  split_ifs <;> omega

/-- A divisor whose double is not a divisor does not end exactly at the centre. -/
theorem endne {n x x' : ℕ} (hn : 0 < n) (hx : x * x' = n) (h2 : ¬ 2 * x ∣ n) :
    eta n x ≠ rowLen n := by
  obtain ⟨p, p'⟩ := pos_of hn hx
  have f := F4 hn hx
  obtain ⟨r1, r2⟩ := rl n
  unfold eta
  rw [dv p hx]
  split_ifs with a
  · omega
  · intro e
    have e1 : x' = rowLen n + 1 := by omega
    have e2 : 2 * x = rowLen n + 1 := by
      by_contra c
      have := Nat.mul_le_mul (show rowLen n + 1 + 1 ≤ 2 * x by omega) (Nat.le_of_eq e1.symm)
      rw [show 2 * x * x' = 2 * (x * x') by ring, hx, Nat.mul_comm] at this
      exact r2 this
    exact h2 ⟨x, by rw [← hx, e1, ← e2]; ring⟩

/-! ### Positive legs -/

/-- A leg has positive width exactly when it lies in the interval of some divisor. -/
theorem pos_iff {n j : ℕ} (hn : 0 < n) (h1 : 1 ≤ j) (h2 : j ≤ 2 * rowLen n) :
    0 < srsWidthFull n j ↔ ∃ x, x ∣ n ∧ lam n x ≤ j ∧ j ≤ eta n x := by
  have key : ∀ i, 1 ≤ i → i ≤ rowLen n →
      (0 < srsWidthHalf n i ↔ ∃ z, z ∣ n ∧ z ≤ i ∧ i < 2 * z) := by
    intro i _ hi
    rw [width n i ((le_rowLen_iff n i).1 hi), Int.natCast_pos, card_pos]
    constructor
    · rintro ⟨z, hz⟩
      rw [mem_filter, mem_Icc] at hz
      exact ⟨z, hz.2.1, hz.1.2, hz.2.2⟩
    · rintro ⟨z, a, b, c⟩
      exact ⟨z, mem_filter.2 ⟨mem_Icc.2 ⟨Nat.pos_of_dvd_of_pos a hn, b⟩, a, c⟩⟩
  unfold srsWidthFull
  split_ifs with hj
  · rw [key j h1 hj]
    constructor
    · rintro ⟨x, ⟨x', rfl⟩, b, c⟩
      obtain ⟨p, p'⟩ := pos_of hn rfl
      have f := F4 hn rfl
      refine ⟨x, ⟨x', rfl⟩, ?_⟩
      unfold lam eta
      rw [dv p rfl]
      split_ifs <;> omega
    · rintro ⟨x, ⟨x', rfl⟩, b⟩
      obtain ⟨p, p'⟩ := pos_of hn rfl
      have f := F4 hn rfl
      refine ⟨x, ⟨x', rfl⟩, ?_⟩
      unfold lam eta at b
      rw [dv p rfl] at b
      split_ifs at b <;> omega
  · rw [key _ (by omega) (by omega)]
    constructor
    · rintro ⟨z, ⟨x, rfl⟩, b, c⟩
      obtain ⟨p, p'⟩ := pos_of hn rfl
      have f := F4 hn rfl
      have g := F4 hn (Nat.mul_comm x z)
      refine ⟨x, ⟨z, Nat.mul_comm z x⟩, ?_⟩
      unfold lam eta
      rw [dv p' (Nat.mul_comm x z)]
      split_ifs <;> omega
    · rintro ⟨x, ⟨x', rfl⟩, b⟩
      obtain ⟨p, p'⟩ := pos_of hn rfl
      have f := F4 hn rfl
      refine ⟨x', ⟨x, Nat.mul_comm x x'⟩, ?_⟩
      unfold lam eta at b
      rw [dv p rfl] at b
      split_ifs at b <;> omega

/-! ### Generic list lemmas -/

/-- The linking relation between consecutive divisors, as a Boolean. -/
def R (x y : ℕ) : Bool := decide (y ≤ 2 * x)

theorem aux_eq (as : List ℕ) : ∀ (b : ℕ) (r : List ℕ) (gs : List (List ℕ)),
    List.splitBy.loop R as b r gs = gs.reverse ++ splitTwoDenseAux (b :: r) b as := by
  induction as with
  | nil => intro b r gs; simp [List.splitBy.loop, splitTwoDenseAux]
  | cons a as ih =>
    intro b r gs
    rw [List.splitBy.loop, splitTwoDenseAux]
    by_cases h : a ≤ 2 * b
    · simp [R, h, ih]
    · simp [R, h, ih]

/-- The statement's splitting function is the library's `splitBy`. -/
theorem split_eq (D : List ℕ) : splitTwoDense D = D.splitBy R := by
  cases D with
  | nil => rfl
  | cons x xs => rw [splitTwoDense, List.splitBy, aux_eq]; rfl

theorem cpr_zero (f : ℕ → ℤ) : ∀ (g j rem : ℕ), (∀ i, j ≤ i → i < j + g → f i ≤ 0) →
    collectPosRuns f j (g + rem) none = collectPosRuns f (j + g) rem none := by
  intro g
  induction g with
  | zero => intro j rem _; simp
  | succ g ih =>
    intro j rem h
    have e : collectPosRuns f j (g + rem + 1) none = collectPosRuns f (j + 1) (g + rem) none := by
      rw [collectPosRuns, if_neg (not_lt.2 (h j le_rfl (by omega)))]
    rw [show g + 1 + rem = g + rem + 1 by omega, e,
      ih (j + 1) rem fun i a b => h i (by omega) (by omega),
      show j + 1 + g = j + (g + 1) by omega]

theorem cpr_pos (f : ℕ → ℤ) (a : ℕ) : ∀ (l j e rem : ℕ), (∀ i, j ≤ i → i ≤ j + l → 0 < f i) →
    collectPosRuns f j (l + 1 + rem) (some (a, e)) =
      collectPosRuns f (j + l + 1) rem (some (a, j + l)) := by
  intro l
  induction l with
  | zero =>
    intro j e rem h
    rw [show 0 + 1 + rem = rem + 1 by omega, collectPosRuns, if_pos (h j le_rfl (by omega))]
    rfl
  | succ l ih =>
    intro j e rem h
    have s : collectPosRuns f j (l + 1 + rem + 1) (some (a, e)) =
        collectPosRuns f (j + 1) (l + 1 + rem) (some (a, j)) := by
      rw [collectPosRuns, if_pos (h j le_rfl (by omega))]
    rw [show l + 1 + 1 + rem = l + 1 + rem + 1 by omega, s,
      ih (j + 1) j rem fun i p q => h i (by omega) (by omega),
      show j + 1 + l + 1 = j + (l + 1) + 1 by omega, show j + 1 + l = j + (l + 1) by omega]

theorem cpr_run (f : ℕ → ℤ) (a l rem : ℕ) (h : ∀ i, a ≤ i → i ≤ a + l → 0 < f i) :
    collectPosRuns f a (l + 1 + rem) none =
      collectPosRuns f (a + l + 1) rem (some (a, a + l)) := by
  cases l with
  | zero =>
    rw [show 0 + 1 + rem = rem + 1 by omega, collectPosRuns, if_pos (h a le_rfl (by omega))]
    rfl
  | succ l =>
    have s : collectPosRuns f a (l + 1 + rem + 1) none =
        collectPosRuns f (a + 1) (l + 1 + rem) (some (a, a)) := by
      rw [collectPosRuns, if_pos (h a le_rfl (by omega))]
    rw [show l + 1 + 1 + rem = l + 1 + rem + 1 by omega, s,
      cpr_pos f a l (a + 1) a rem fun i p q => h i (by omega) (by omega),
      show a + 1 + l + 1 = a + (l + 1) + 1 by omega, show a + 1 + l = a + (l + 1) by omega]

/-- The runs of positive values of `f` are given by any separated list of components. -/
theorem cpr_comp (f : ℕ → ℤ) : ∀ (C : List (ℕ × ℕ)) (j rem : ℕ),
    C.Pairwise (fun p q => p.2 + 1 < q.1) →
    (∀ p ∈ C, j ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < j + rem) →
    (∀ i, j ≤ i → i < j + rem → (0 < f i ↔ ∃ p ∈ C, p.1 ≤ i ∧ i ≤ p.2)) →
    collectPosRuns f j rem none = C := by
  intro C
  induction C with
  | nil =>
    intro j rem _ _ h
    have := cpr_zero f rem j 0 fun i a b => not_lt.1 fun c => by simpa using (h i a b).1 c
    rw [Nat.add_zero] at this
    rw [this]
    rfl
  | cons p C ih =>
    intro j rem hp hb h
    obtain ⟨a, b⟩ := p
    rw [List.pairwise_cons] at hp
    obtain ⟨ha, hab, hbr⟩ := hb (a, b) List.mem_cons_self
    simp only at ha hab hbr
    obtain ⟨g, rfl⟩ : ∃ g, a = j + g := ⟨a - j, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l, b = j + g + l := ⟨b - (j + g), by omega⟩
    obtain ⟨rem2, rfl⟩ : ∃ rem2, rem = g + (l + 1 + rem2) := ⟨rem - g - l - 1, by omega⟩
    have z : ∀ i, j ≤ i → i < j + g → f i ≤ 0 := by
      intro i i1 i2
      refine not_lt.1 fun c => ?_
      obtain ⟨q, hq, q1, q2⟩ := (h i i1 (by omega)).1 c
      rcases List.mem_cons.1 hq with rfl | hq
      · simp only at q1; omega
      · have := hp.1 q hq; simp only at this; omega
    have pz : ∀ i, j + g ≤ i → i ≤ j + g + l → 0 < f i := fun i i1 i2 =>
      (h i (by omega) (by omega)).2 ⟨(j + g, j + g + l), List.mem_cons_self, i1, i2⟩
    rw [cpr_zero f g j _ z, cpr_run f (j + g) l rem2 pz]
    cases rem2 with
    | zero =>
      have : C = [] := List.eq_nil_iff_forall_not_mem.2 fun q hq => by
        have h1 := hp.1 q hq
        have h2 := hb q (List.mem_cons_of_mem _ hq)
        simp only at h1; omega
      rw [this]
      rfl
    | succ rem3 =>
      have nz : ¬ 0 < f (j + g + l + 1) := by
        intro c
        obtain ⟨q, hq, q1, q2⟩ := (h _ (by omega) (by omega)).1 c
        rcases List.mem_cons.1 hq with rfl | hq
        · simp only at q2; omega
        · have := hp.1 q hq; simp only at this; omega
      have s : collectPosRuns f (j + g + l + 1) (rem3 + 1) (some (j + g, j + g + l)) =
          (j + g, j + g + l) :: collectPosRuns f (j + g + l + 1 + 1) rem3 none := by
        rw [collectPosRuns, if_neg nz]
      rw [s, ih (j + g + l + 1 + 1) rem3 hp.2]
      · intro q hq
        have h1 := hp.1 q hq
        have h2 := hb q (List.mem_cons_of_mem _ hq)
        simp only at h1
        omega
      · intro i i1 i2
        rw [h i (by omega) (by omega)]
        constructor
        · rintro ⟨q, hq, q1, q2⟩
          rcases List.mem_cons.1 hq with rfl | hq
          · simp only at q2; omega
          · exact ⟨q, hq, q1, q2⟩
        · rintro ⟨q, hq, q12⟩
          exact ⟨q, List.mem_cons_of_mem _ hq, q12⟩

/-- A chain of overlapping intervals covers everything between its ends. -/
theorem chain_cover (L E : ℕ → ℕ) : ∀ (l : List ℕ) (x i : ℕ),
    (x :: l).IsChain (fun u v => L v ≤ E u + 1) → L x ≤ i →
    i ≤ E ((x :: l).getLast (List.cons_ne_nil x l)) → ∃ z ∈ x :: l, L z ≤ i ∧ i ≤ E z := by
  intro l
  induction l with
  | nil => intro x i _ h1 h2; exact ⟨x, List.mem_cons_self, h1, by simpa using h2⟩
  | cons y l ih =>
    intro x i hc h1 h2
    rw [List.isChain_cons_cons] at hc
    by_cases h : i ≤ E x
    · exact ⟨x, List.mem_cons_self, h1, h⟩
    · rw [List.getLast_cons (List.cons_ne_nil y l)] at h2
      obtain ⟨z, hz, hz2⟩ := ih y i hc.2 (by omega) h2
      exact ⟨z, List.mem_cons_of_mem _ hz, hz2⟩

/-! ### The divisor list and its blocks -/

theorem mem_sd {n x : ℕ} (hn : 0 < n) : x ∈ sortedDivisors n ↔ x ∣ n := by
  simp only [sortedDivisors, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2.2,
    fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn h), Nat.pos_of_dvd_of_pos h hn, h⟩⟩

theorem sd_sorted (n : ℕ) : (sortedDivisors n).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem dd {n x : ℕ} (h : x ∣ n) : x * (n / x) = n := Nat.mul_div_cancel' h

/-- Reversing the divisor list is the same as passing to cofactors. -/
theorem sd_rev {n : ℕ} (hn : 0 < n) :
    (sortedDivisors n).reverse = (sortedDivisors n).map (n / ·) := by
  have p2 : ((sortedDivisors n).map (n / ·)).Pairwise (· > ·) := by
    rw [List.pairwise_map]
    refine (sd_sorted n).imp_of_mem fun {a b} ha hb hab => ?_
    rw [mem_sd hn] at ha hb
    exact (cr ((dd ha).trans (dd hb).symm) (pos_of hn (dd ha)).1 (pos_of hn (dd hb)).2).1 hab
  refine List.Perm.eq_of_pairwise (le := (· > ·)) (fun a b _ _ h1 h2 => by omega)
    (List.pairwise_reverse.2 (sd_sorted n)) p2 ?_
  refine (List.perm_ext_iff_of_nodup (List.nodup_reverse.2 ((sd_sorted n).imp ne_of_lt))
    (p2.imp ne_of_gt)).2 fun a => ?_
  rw [List.mem_reverse, mem_sd hn, List.mem_map]
  constructor
  · intro h
    exact ⟨n / a, (mem_sd hn).2 (Nat.div_dvd_of_dvd h), Nat.div_div_self h hn.ne'⟩
  · rintro ⟨z, hz, rfl⟩
    exact Nat.div_dvd_of_dvd ((mem_sd hn).1 hz)

theorem head_le {l : List ℕ} (hs : l.Pairwise (· < ·)) {lo x : ℕ} (h : l.head? = some lo)
    (hx : x ∈ l) : lo ≤ x := by
  cases l with
  | nil => simp at h
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_rfl
    · exact (List.pairwise_cons.1 hs).1 x hx |>.le

theorem le_last {l : List ℕ} (hs : l.Pairwise (· < ·)) {hi x : ℕ} (h : l.getLast? = some hi)
    (hx : x ∈ l) : x ≤ hi := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 h
  rcases List.mem_append.1 hx with hx | hx
  · exact ((List.pairwise_append.1 hs).2.2 x hx hi (List.mem_singleton.2 rfl)).le
  · exact (List.mem_singleton.1 hx).le

/-- Strong separation of two blocks. -/
def Q (a b : List ℕ) : Prop := a ≠ [] ∧ b ≠ [] ∧ ∀ x ∈ a, ∀ y ∈ b, 2 * x < y

theorem blocks_sep (n : ℕ) : ((sortedDivisors n).splitBy R).Pairwise Q := by
  have hs := (List.pairwise_flatten.1
    ((List.flatten_splitBy R (sortedDivisors n)).symm ▸ sd_sorted n)).1
  have hc := List.isChain_getLast_head_splitBy R (sortedDivisors n)
  have : Trans Q Q Q := ⟨fun {a b c} h1 h2 => ⟨h1.1, h2.2.1, fun x hx z hz => by
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil b h1.2.1
    have := h1.2.2 x hx y hy
    have := h2.2.2 y hy z hz
    omega⟩⟩
  refine List.isChain_iff_pairwise.1 (hc.imp_of_mem_imp fun a b ha hb h => ?_)
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun x hx y hy => ?_⟩
  have e1 := le_last (hs a ha) (List.getLast?_eq_some_getLast h1) hx
  have e2 := head_le (hs b hb) (List.head?_eq_some_head h2) hy
  have : 2 * a.getLast h1 < b.head h2 := by simpa [R] using h3
  omega

/-- `lo .. hi` is a 2-dense block of divisors of `n`. -/
def IsBlk (n lo hi : ℕ) : Prop :=
  lo ∣ n ∧ hi ∣ n ∧ lo ≤ hi ∧ (∀ y, y ∣ n → y < lo → 2 * y < lo) ∧
  ∀ y, y ∣ n → hi < y → 2 * hi < y

/-- Every block of the split list is the set of divisors between its ends. -/
theorem blk_spec {n : ℕ} (hn : 0 < n) {b : List ℕ} (hb : b ∈ (sortedDivisors n).splitBy R) :
    ∃ lo hi, IsBlk n lo hi ∧ b.head? = some lo ∧ b.getLast? = some hi ∧
      (∀ x, x ∈ b ↔ x ∣ n ∧ lo ≤ x ∧ x ≤ hi) ∧ b.Pairwise (· < ·) := by
  have hne := List.ne_nil_of_mem_splitBy hb
  have hflat := List.flatten_splitBy R (sortedDivisors n)
  have hsorted : b.Pairwise (· < ·) :=
    (List.pairwise_flatten.1 (hflat.symm ▸ sd_sorted n)).1 b hb
  have hQ := blocks_sep n
  have hdiv : ∀ x ∈ b, x ∣ n := fun x hx =>
    (mem_sd hn).1 (hflat ▸ List.mem_flatten.2 ⟨b, hb, hx⟩)
  obtain ⟨L1, L2, hL⟩ := List.append_of_mem hb
  rw [hL, List.pairwise_append, List.pairwise_cons] at hQ
  obtain ⟨-, ⟨hb2, -⟩, hb1⟩ := hQ
  have mem_or : ∀ x, x ∣ n → (∃ c ∈ L1, x ∈ c) ∨ x ∈ b ∨ ∃ c ∈ L2, x ∈ c := by
    intro x hx
    have : x ∈ ((sortedDivisors n).splitBy R).flatten := hflat.symm ▸ (mem_sd hn).2 hx
    rw [hL, List.flatten_append, List.flatten_cons, List.mem_append, List.mem_append,
      List.mem_flatten, List.mem_flatten] at this
    exact this
  have h1 : b.head? = some (b.head hne) := List.head?_eq_some_head hne
  have h2 : b.getLast? = some (b.getLast hne) := List.getLast?_eq_some_getLast hne
  have lob : b.head hne ∈ b := List.head_mem hne
  have hib : b.getLast hne ∈ b := List.getLast_mem hne
  generalize b.head hne = lo at h1 lob
  generalize b.getLast hne = hi at h2 hib
  have hlo : ∀ x ∈ b, lo ≤ x := fun x hx => head_le hsorted h1 hx
  have hhi : ∀ x ∈ b, x ≤ hi := fun x hx => le_last hsorted h2 hx
  have memiff : ∀ x, x ∈ b ↔ x ∣ n ∧ lo ≤ x ∧ x ≤ hi := by
    intro x
    refine ⟨fun hx => ⟨hdiv x hx, hlo x hx, hhi x hx⟩, fun ⟨d, a1, a2⟩ => ?_⟩
    rcases mem_or x d with ⟨c, hc, hxc⟩ | hx | ⟨c, hc, hxc⟩
    · have := (hb1 c hc b List.mem_cons_self).2.2 x hxc lo lob
      omega
    · exact hx
    · have := (hb2 c hc).2.2 hi hib x hxc
      omega
  refine ⟨lo, hi, ⟨hdiv lo lob, hdiv hi hib, hlo hi hib, ?_, ?_⟩, h1, h2, memiff, hsorted⟩
  · intro y d hy
    rcases mem_or y d with ⟨c, hc, hyc⟩ | hyb | ⟨c, hc, hyc⟩
    · exact (hb1 c hc b List.mem_cons_self).2.2 y hyc lo lob
    · have := hlo y hyb
      omega
    · have := (hb2 c hc).2.2 lo lob y hyc
      omega
  · intro y d hy
    rcases mem_or y d with ⟨c, hc, hyc⟩ | hyb | ⟨c, hc, hyc⟩
    · have := (hb1 c hc b List.mem_cons_self).2.2 y hyc hi hib
      omega
    · have := hhi y hyb
      omega
    · exact (hb2 c hc).2.2 hi hib y hyc

theorem sepq (a b : List ℕ) : (∃ ha hb, R (a.getLast ha) (b.head hb) = false) ↔
    ∃ x y, a.getLast? = some x ∧ b.head? = some y ∧ 2 * x < y := by
  constructor
  · rintro ⟨ha, hb, h⟩
    exact ⟨_, _, List.getLast?_eq_some_getLast ha, List.head?_eq_some_head hb, by simpa [R] using h⟩
  · rintro ⟨x, y, hx, hy, h⟩
    have ha : a ≠ [] := by rintro rfl; simp at hx
    have hb : b ≠ [] := by rintro rfl; simp at hy
    refine ⟨ha, hb, ?_⟩
    rw [List.getLast?_eq_some_getLast ha, Option.some.injEq] at hx
    rw [List.head?_eq_some_head hb, Option.some.injEq] at hy
    rw [hx, hy]
    simpa [R] using h

/-- The reversed block list consists of the mirror images of the blocks. -/
theorem blocks_mirror {n : ℕ} (hn : 0 < n) :
    ((sortedDivisors n).splitBy R).reverse =
      ((sortedDivisors n).splitBy R).map fun b => (b.map (n / ·)).reverse := by
  have hflat := List.flatten_splitBy R (sortedDivisors n)
  have hdiv : ∀ b ∈ (sortedDivisors n).splitBy R, ∀ x ∈ b, x ∣ n := fun b hb x hx =>
    (mem_sd hn).1 (hflat ▸ List.mem_flatten.2 ⟨b, hb, hx⟩)
  have key : (sortedDivisors n).splitBy R =
      (((sortedDivisors n).splitBy R).map fun b => (b.map (n / ·)).reverse).reverse := by
    rw [List.splitBy_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.flatten_reverse, List.map_map]
      have e : (List.reverse ∘ fun b : List ℕ => (b.map (n / ·)).reverse) =
          List.map (n / ·) := by
        funext b
        simp
      rw [e, ← List.map_flatten, hflat, ← sd_rev hn, List.reverse_reverse]
    · rw [List.mem_reverse, List.mem_map]
      rintro ⟨b, hb, h⟩
      exact List.ne_nil_of_mem_splitBy hb (by simpa using h)
    · intro m hm
      rw [List.mem_reverse, List.mem_map] at hm
      obtain ⟨b, hb, rfl⟩ := hm
      rw [List.isChain_reverse, List.isChain_map]
      refine (List.isChain_of_mem_splitBy hb).imp_of_mem_imp fun x y hx hy h => ?_
      have dx := hdiv b hb x hx
      have dy := hdiv b hb y hy
      simp only [R, decide_eq_true_eq] at h ⊢
      exact (cr ((dd dx).trans (dd dy).symm) (pos_of hn (dd dx)).1 (pos_of hn (dd dy)).2).2.1 h
    · rw [List.isChain_reverse, List.isChain_map]
      refine (List.isChain_getLast_head_splitBy R (sortedDivisors n)).imp_of_mem_imp
        fun a b ha hb h => ?_
      rw [sepq] at h ⊢
      obtain ⟨x, y, hx, hy, hxy⟩ := h
      have dx := hdiv a ha x (List.mem_of_mem_getLast? hx)
      have dy := hdiv b hb y (List.mem_of_mem_head? hy)
      refine ⟨n / y, n / x, by simp [hy], by simp [hx], ?_⟩
      exact (cr ((dd dx).trans (dd dy).symm) (pos_of hn (dd dx)).1 (pos_of hn (dd dy)).2).2.2.1 hxy
  conv_lhs => rw [key]
  rw [List.reverse_reverse]

/-- The pair of legs spanned by a block. -/
def rho (n : ℕ) (b : List ℕ) : ℕ × ℕ := (lam n (b.head?.getD 0), eta n (b.getLast?.getD 0))

/-- The runs of positive width are the intervals spanned by the blocks, in order. -/
theorem runs_eq {n : ℕ} (hn : 0 < n) :
    collectPosRuns (srsWidthFull n) 1 (2 * rowLen n) none =
      ((sortedDivisors n).splitBy R).map (rho n) := by
  apply cpr_comp
  · rw [List.pairwise_map]
    refine (blocks_sep n).imp_of_mem fun {a b} ha hb hab => ?_
    obtain ⟨lo, hi, ba, -, h2, -, -⟩ := blk_spec hn ha
    obtain ⟨lo', hi', bb, h1', -, -, -⟩ := blk_spec hn hb
    simp only [rho, h2, h1', Option.getD_some]
    exact sep hn (dd ba.2.1) (dd bb.1)
      (hab.2.2 hi (List.mem_of_mem_getLast? h2) lo' (List.mem_of_mem_head? h1'))
  · intro p hp
    rw [List.mem_map] at hp
    obtain ⟨b, hb, rfl⟩ := hp
    obtain ⟨lo, hi, bb, h1, h2, -, -⟩ := blk_spec hn hb
    simp only [rho, h1, h2, Option.getD_some]
    have b1 := bnd hn (dd bb.1)
    have b2 := bnd hn (dd bb.2.1)
    have mo := mono hn (dd bb.1) (dd bb.2.1) bb.2.2.1
    omega
  · intro i i1 i2
    rw [pos_iff hn i1 (by omega)]
    constructor
    · rintro ⟨x, hx, x1, x2⟩
      have : x ∈ ((sortedDivisors n).splitBy R).flatten :=
        (List.flatten_splitBy R (sortedDivisors n)).symm ▸ (mem_sd hn).2 hx
      obtain ⟨b, hb, hxb⟩ := List.mem_flatten.1 this
      obtain ⟨lo, hi, bb, h1, h2, m, -⟩ := blk_spec hn hb
      refine ⟨rho n b, List.mem_map.2 ⟨b, hb, rfl⟩, ?_⟩
      simp only [rho, h1, h2, Option.getD_some]
      have mx := (m x).1 hxb
      have m1 := mono hn (dd bb.1) (dd hx) mx.2.1
      have m2 := mono hn (dd hx) (dd bb.2.1) mx.2.2
      omega
    · rintro ⟨p, hp, p1, p2⟩
      rw [List.mem_map] at hp
      obtain ⟨b, hb, rfl⟩ := hp
      obtain ⟨lo, hi, bb, h1, h2, m, -⟩ := blk_spec hn hb
      simp only [rho, h1, h2, Option.getD_some] at p1 p2
      have hc0 := List.isChain_of_mem_splitBy hb
      cases b with
      | nil => simp at h1
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at h1
        subst h1
        have hc : (a :: t).IsChain (fun u v => lam n v ≤ eta n u + 1) :=
          hc0.imp_of_mem_imp fun u v hu hv h =>
            link hn (dd ((m u).1 hu).1) (dd ((m v).1 hv).1) (by simpa [R] using h)
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a t), Option.some.injEq] at h2
        obtain ⟨z, hz, z1, z2⟩ := chain_cover (lam n) (eta n) t a i hc p1 (by rw [h2]; exact p2)
        exact ⟨z, ((m z).1 hz).1, z1, z2⟩

/-! ### Sets of divisors closed under halving and doubling -/

/-- A set of divisors of `n` closed under halving and doubling. -/
def Closed (n : ℕ) (A : Finset ℕ) : Prop :=
  (∀ x ∈ A, x ∣ n) ∧ (∀ x ∈ A, 2 ∣ x → x / 2 ∈ A) ∧ ∀ x ∈ A, 2 * x ∣ n → 2 * x ∈ A

/-- Doubling maps the elements whose double divides `n` onto the even elements. -/
theorem step {n : ℕ} {A : Finset ℕ} (hA : Closed n A) (G : ℕ → ℤ) :
    ∑ x ∈ A.filter (fun x => 2 ∣ x), G x =
      ∑ y ∈ A.filter (fun y => 2 * y ∣ n), G (2 * y) := by
  symm
  refine sum_bij (fun y _ => 2 * y) (fun y hy => ?_)
    (fun y _ z _ (h : 2 * y = 2 * z) => by omega) (fun x hx => ?_) (fun _ _ => rfl)
  · rw [mem_filter] at hy ⊢
    exact ⟨hA.2.2 y hy.1 hy.2, Dvd.intro _ rfl⟩
  · rw [mem_filter] at hx
    exact ⟨x / 2, mem_filter.2 ⟨hA.2.1 x hx.1 hx.2,
      by rw [Nat.mul_div_cancel' hx.2]; exact hA.1 x hx.1⟩, Nat.mul_div_cancel' hx.2⟩

theorem down {n : ℕ} {A : Finset ℕ} (hA : Closed n A) :
    ∀ j x, x ∈ A → 2 ^ j ∣ x → x / 2 ^ j ∈ A := by
  intro j
  induction j with
  | zero => intro x hx _; simpa using hx
  | succ j ih =>
    intro x hx h
    have e : 2 ^ (j + 1) = 2 * 2 ^ j := pow_succ' 2 j
    rw [e] at h ⊢
    have := ih (x / 2) (hA.2.1 x hx ((Dvd.intro _ rfl).trans h)) (Nat.dvd_div_of_mul_dvd h)
    rwa [Nat.div_div_eq_div_mul] at this

theorem up {n : ℕ} {A : Finset ℕ} (hA : Closed n A) :
    ∀ j d, d ∈ A → 2 ^ j * d ∣ n → 2 ^ j * d ∈ A := by
  intro j
  induction j with
  | zero => intro d hd _; simpa using hd
  | succ j ih =>
    intro d hd h
    have e : 2 ^ (j + 1) * d = 2 * (2 ^ j * d) := by rw [pow_succ']; ring
    rw [e] at h ⊢
    exact hA.2.2 _ (ih d hd ((Dvd.intro_left 2 rfl).trans h)) h

theorem geo (k : ℕ) : ∑ i ∈ range k, 2 ^ i = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := Nat.one_le_two_pow (n := k)
    rw [sum_range_succ, ih, pow_succ]
    omega

theorem pow_le {i j d e : ℕ} (he : e % 2 = 1) (h : 2 ^ i * d = 2 ^ j * e) : i ≤ j := by
  by_contra c
  obtain ⟨k, rfl⟩ : ∃ k, i = j + (k + 1) := ⟨i - j - 1, by omega⟩
  rw [pow_add, mul_assoc] at h
  have := Nat.eq_of_mul_eq_mul_left (pow_pos two_pos j) h
  rw [pow_succ', mul_assoc] at this
  omega

/-- The sum over a closed set is `2 ^ (v + 1) - 1` times the sum over its odd elements. -/
theorem sum_odd {n : ℕ} (hn : 0 < n) {A : Finset ℕ} (hA : Closed n A) :
    ∑ x ∈ A, x =
      (2 ^ (n.factorization 2 + 1) - 1) * ∑ x ∈ A.filter (fun x => x % 2 = 1), x := by
  rw [← geo (n.factorization 2 + 1), sum_mul_sum, ← sum_product']
  symm
  refine sum_bij (fun p _ => 2 ^ p.1 * p.2) (fun p hp => ?_) (fun p hp q hq h => ?_)
    (fun x hx => ?_) (fun _ _ => rfl)
  · rw [mem_product, mem_range, mem_filter] at hp
    have co : Nat.Coprime (2 ^ p.1) p.2 :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 (Nat.odd_iff.2 hp.2.2))
    exact up hA p.1 p.2 hp.2.1 (co.mul_dvd_of_dvd_of_dvd
      ((Nat.pow_dvd_pow 2 (by omega)).trans (Nat.ordProj_dvd n 2)) (hA.1 _ hp.2.1))
  · rw [mem_product, mem_range, mem_filter] at hp hq
    have e : p.1 = q.1 := le_antisymm (pow_le hq.2.2 h) (pow_le hp.2.2 h.symm)
    rw [e] at h
    exact Prod.ext e (Nat.eq_of_mul_eq_mul_left (pow_pos two_pos _) h)
  · have x0 : x ≠ 0 := (Nat.pos_of_dvd_of_pos (hA.1 x hx) hn).ne'
    refine ⟨(x.factorization 2, x / 2 ^ x.factorization 2), ?_,
      Nat.ordProj_mul_ordCompl_eq_self x 2⟩
    rw [mem_product, mem_range, mem_filter]
    refine ⟨Nat.lt_succ_of_le ((Nat.factorization_le_iff_dvd x0 hn.ne').2 (hA.1 x hx) 2),
      down hA _ x hx (Nat.ordProj_dvd x 2), ?_⟩
    have := Nat.not_dvd_ordCompl Nat.prime_two x0
    omega

theorem closed_div {n : ℕ} (hn : 0 < n) : Closed n n.divisors :=
  ⟨fun _ hx => Nat.dvd_of_mem_divisors hx,
    fun _ hx h => Nat.mem_divisors.2
      ⟨(Nat.div_dvd_of_dvd h).trans (Nat.dvd_of_mem_divisors hx), hn.ne'⟩,
    fun _ _ h => Nat.mem_divisors.2 ⟨h, hn.ne'⟩⟩

theorem sigma_eq {n : ℕ} (hn : 0 < n) : sigma n = a038712 n * sigmaOdd n := by
  simpa [sigma, sigmaOdd, a038712] using sum_odd hn (closed_div hn)

theorem sigmaOdd_pos {n : ℕ} (hn : 0 < n) : 0 < sigmaOdd n :=
  sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨1, mem_filter.2 ⟨Nat.one_mem_divisors.2 hn.ne', rfl⟩, Nat.one_pos⟩

/-- The divisors between the ends of a block. -/
def blk (n lo hi : ℕ) : Finset ℕ := n.divisors.filter fun x => lo ≤ x ∧ x ≤ hi

theorem mem_blk {n lo hi x : ℕ} (hn : 0 < n) :
    x ∈ blk n lo hi ↔ x ∣ n ∧ lo ≤ x ∧ x ≤ hi := by
  rw [blk, mem_filter, Nat.mem_divisors]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hn.ne'⟩, h.2⟩⟩

theorem closed_blk {n lo hi : ℕ} (hn : 0 < n) (h : IsBlk n lo hi) :
    Closed n (blk n lo hi) := by
  refine ⟨fun x hx => ((mem_blk hn).1 hx).1, fun x hx h2 => ?_, fun x hx h2 => ?_⟩
  · obtain ⟨d, a1, a2⟩ := (mem_blk hn).1 hx
    have d2 : x / 2 ∣ n := (Nat.div_dvd_of_dvd h2).trans d
    refine (mem_blk hn).2 ⟨d2, ?_, by omega⟩
    by_contra c
    have := h.2.2.2.1 (x / 2) d2 (by omega)
    omega
  · obtain ⟨d, a1, a2⟩ := (mem_blk hn).1 hx
    refine (mem_blk hn).2 ⟨h2, by omega, ?_⟩
    by_contra c
    have := h.2.2.2.2 (2 * x) h2 (by omega)
    omega

theorem list_sum {b : List ℕ} (hs : b.Pairwise (· < ·)) (f : ℕ → ℕ) :
    (b.map f).sum = ∑ x ∈ b.toFinset, f x :=
  (List.sum_toFinset f (hs.imp ne_of_lt)).symm

/-! ### Areas: the first half -/

/-- For a leg of the first half, `x ≤ j < 2 x` exactly when `j` lies in the interval of `x`. -/
theorem inJ {n x x' j : ℕ} (hn : 0 < n) (hx : x * x' = n) (hj : j ≤ rowLen n) :
    (x ≤ j ∧ j < 2 * x) ↔ (lam n x ≤ j ∧ j ≤ eta n x) := by
  obtain ⟨p, p'⟩ := pos_of hn hx
  have f := F4 hn hx
  unfold lam eta
  rw [dv p hx]
  split_ifs <;> omega

/-- On a leg of the run of a block, the divisors counted by the width are those of the block. -/
theorem wset {n lo hi j : ℕ} (hn : 0 < n) (h : IsBlk n lo hi) (hj : j ≤ rowLen n)
    (h1 : lam n lo ≤ j) (h2 : j ≤ eta n hi) :
    (Icc 1 j).filter (fun x => x ∣ n ∧ j < 2 * x) =
      (blk n lo hi).filter fun x => x ≤ j ∧ j < 2 * x := by
  ext x
  rw [mem_filter, mem_filter, mem_Icc, mem_blk hn]
  constructor
  · rintro ⟨⟨a, b⟩, d, c⟩
    have i := (inJ hn (dd d) hj).1 ⟨b, c⟩
    refine ⟨⟨d, ?_, ?_⟩, b, c⟩
    · by_contra e
      have := sep hn (dd d) (dd h.1) (h.2.2.2.1 x d (by omega))
      omega
    · by_contra e
      have := sep hn (dd h.2.1) (dd d) (h.2.2.2.2 x d (by omega))
      omega
  · rintro ⟨⟨d, -, -⟩, b, c⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos d hn, b⟩, d, c⟩

/-- Total length of the legs of the first half covered by the divisor `x`. -/
def H (n x : ℕ) : ℤ :=
  ∑ j ∈ (Icc 1 (rowLen n)).filter (fun j => x ≤ j ∧ j < 2 * x), (dyckLegHalf n j : ℤ)

theorem H_val {x x' : ℕ} (hn : 0 < x * x') :
    2 * H (x * x') x =
      (if x ≤ rowLen (x * x') then 2 * (x' : ℤ) - x + (x % 2 : ℕ) else 0) -
      (if 2 * x ≤ rowLen (x * x') then (x' : ℤ) + (x' % 2 : ℕ) - 2 * x else 0) := by
  obtain ⟨p, p'⟩ := pos_of hn rfl
  have f := F4 hn rfl
  obtain ⟨r1, r2⟩ := rl (x * x')
  have e : (Icc 1 (rowLen (x * x'))).filter (fun j => x ≤ j ∧ j < 2 * x) =
      Ico x (min (2 * x) (rowLen (x * x') + 1)) := by
    ext j
    simp only [mem_filter, mem_Icc, mem_Ico, lt_min_iff]
    omega
  rw [H, e]
  by_cases a : x ≤ rowLen (x * x')
  · rw [tel _ x _ p (by omega), sval1 x x' p (by omega), if_pos a]
    by_cases b : 2 * x ≤ rowLen (x * x')
    · rw [Nat.min_eq_left (by omega), sval2 x x' p, if_pos b]
      omega
    · rw [Nat.min_eq_right (by omega), S_big _ _ (by omega), if_neg b]
      omega
  · rw [Ico_eq_empty (by omega), sum_empty, if_neg a, if_neg (by omega)]
    rfl

/-- The part of the area of a run that lies in the first half. -/
theorem half {n lo hi : ℕ} (hn : 0 < n) (h : IsBlk n lo hi) :
    ∑ j ∈ (Icc (lam n lo) (eta n hi)).filter (fun j => j ≤ rowLen n),
        (dyckLegHalf n j : ℤ) * srsWidthHalf n j = ∑ x ∈ blk n lo hi, H n x := by
  have s1 : ∀ j ∈ (Icc (lam n lo) (eta n hi)).filter (fun j => j ≤ rowLen n),
      (dyckLegHalf n j : ℤ) * srsWidthHalf n j =
        ∑ x ∈ blk n lo hi, if x ≤ j ∧ j < 2 * x then (dyckLegHalf n j : ℤ) else 0 := by
    intro j hj
    rw [mem_filter, mem_Icc] at hj
    rw [width n j ((le_rowLen_iff n j).1 hj.2), wset hn h hj.2 hj.1.1 hj.1.2, card_filter,
      Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [sum_congr rfl s1, sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter, H]
  congr 1
  ext j
  rw [mem_filter, mem_filter, mem_filter, mem_Icc, mem_Icc]
  obtain ⟨d, a1, a2⟩ := (mem_blk hn).1 hx
  have p := Nat.pos_of_dvd_of_pos d hn
  constructor
  · rintro ⟨⟨-, b⟩, c⟩
    exact ⟨⟨by omega, b⟩, c⟩
  · rintro ⟨⟨-, b⟩, c⟩
    have i := (inJ hn (dd d) b).1 c
    have m1 := mono hn (dd h.1) (dd d) a1
    have m2 := mono hn (dd d) (dd h.2.1) a2
    exact ⟨⟨⟨by omega, by omega⟩, b⟩, c⟩

/-- The correction at the centre counts the divisors of the block that cross it. -/
theorem corr {n lo hi : ℕ} (hn : 0 < n) (h : IsBlk n lo hi) :
    (if lam n lo ≤ rowLen n ∧ rowLen n < eta n hi then srsWidthHalf n (rowLen n) else 0) =
      (((blk n lo hi).filter fun x => x ≤ rowLen n ∧ rowLen n < 2 * x).card : ℤ) := by
  split_ifs with c
  · rw [width n _ (rl n).1, wset hn h le_rfl c.1 c.2.le]
  · symm
    rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    intro x hx hc
    obtain ⟨d, a1, a2⟩ := (mem_blk hn).1 hx
    have i := (inJ hn (dd d) le_rfl).1 hc
    have m1 := mono hn (dd h.1) (dd d) a1
    have m2 := mono hn (dd d) (dd h.2.1) a2
    have ne := endne hn (dd h.2.1) fun h2 => by
      have := h.2.2.2.2 _ h2 (by have := Nat.pos_of_dvd_of_pos h.2.1 hn; omega)
      omega
    omega

/-- The cofactors of a block form a block. -/
theorem blk_mirror {n lo hi : ℕ} (hn : 0 < n) (h : IsBlk n lo hi) :
    IsBlk n (n / hi) (n / lo) := by
  obtain ⟨d1, d2, le, st, en⟩ := h
  have q1 := pos_of hn (dd d1)
  have q2 := pos_of hn (dd d2)
  refine ⟨Nat.div_dvd_of_dvd d2, Nat.div_dvd_of_dvd d1,
    (cr ((dd d1).trans (dd d2).symm) q1.1 q2.2).2.2.2 le, fun y dy hy => ?_, fun y dy hy => ?_⟩
  · have q := pos_of hn (dd dy)
    have a := (cr ((dd dy).trans (Nat.div_mul_cancel d2).symm) q.1 q2.1).1 hy
    have b := en (n / y) (Nat.div_dvd_of_dvd dy) a
    exact (cr ((dd d2).trans (Nat.div_mul_cancel dy).symm) q2.1 q.1).2.2.1 b
  · have q := pos_of hn (dd dy)
    have a := (cr ((Nat.div_mul_cancel d1).trans (dd dy).symm) q1.2 q.2).1 hy
    have b := st (n / y) (Nat.div_dvd_of_dvd dy) a
    exact (cr ((Nat.div_mul_cancel dy).trans (dd d1).symm) q.2 q1.2).2.2.1 b

/-! ### Areas: the second half and the total -/

/-- The part of the area of a run that lies in the second half. -/
theorem half2 {n lo hi : ℕ} (hn : 0 < n) (h : IsBlk n lo hi) :
    ∑ j ∈ (Icc (lam n lo) (eta n hi)).filter (fun j => ¬ j ≤ rowLen n),
        (dyckLegHalf n (2 * rowLen n + 1 - j) : ℤ) * srsWidthHalf n (2 * rowLen n + 1 - j) =
      ∑ x ∈ blk n lo hi, H n (n / x) := by
  have m1 := mir hn (dd h.2.1)
  have m2 := mir hn (Nat.div_mul_cancel h.1)
  have b1 := bnd hn (dd h.1)
  have b2 := bnd hn (dd h.2.1)
  have plo := Nat.pos_of_dvd_of_pos h.1 hn
  have phi := Nat.pos_of_dvd_of_pos h.2.1 hn
  have e : ∑ x ∈ blk n lo hi, H n (n / x) = ∑ z ∈ blk n (n / hi) (n / lo), H n z := by
    refine sum_nbij' (fun x => n / x) (fun z => n / z) (fun x hx => ?_) (fun z hz => ?_)
      (fun x hx => ?_) (fun z hz => ?_) fun x _ => rfl
    · obtain ⟨d, a1, a2⟩ := (mem_blk hn).1 hx
      exact (mem_blk hn).2 ⟨Nat.div_dvd_of_dvd d,
        Nat.div_le_div_left a2 (Nat.pos_of_dvd_of_pos d hn), Nat.div_le_div_left a1 plo⟩
    · obtain ⟨d, a1, a2⟩ := (mem_blk hn).1 hz
      have pz := Nat.pos_of_dvd_of_pos d hn
      refine (mem_blk hn).2 ⟨Nat.div_dvd_of_dvd d, ?_, ?_⟩
      · have := Nat.div_le_div_left (a := n) a2 pz
        rwa [Nat.div_div_self h.1 hn.ne'] at this
      · have := Nat.div_le_div_left (a := n) a1 (Nat.div_pos (Nat.le_of_dvd hn h.2.1) phi)
        rwa [Nat.div_div_self h.2.1 hn.ne'] at this
    · exact Nat.div_div_self ((mem_blk hn).1 hx).1 hn.ne'
    · exact Nat.div_div_self ((mem_blk hn).1 hz).1 hn.ne'
  rw [e, ← half hn (blk_mirror hn h)]
  refine sum_nbij' (fun j => 2 * rowLen n + 1 - j) (fun j => 2 * rowLen n + 1 - j)
    (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) fun j _ => rfl
  · rw [mem_filter, mem_Icc] at hj ⊢
    omega
  · rw [mem_filter, mem_Icc] at hj ⊢
    omega
  · rw [mem_filter, mem_Icc] at hj
    omega
  · rw [mem_filter, mem_Icc] at hj
    omega

/-- Counting the even elements of a closed set against the elements with a double. -/
theorem cnt {n : ℕ} {A : Finset ℕ} (hA : Closed n A) (g : ℕ → ℤ) :
    ∑ x ∈ A, (if 2 ∣ x then g x else 1) = ∑ x ∈ A, (if 2 * x ∣ n then g (2 * x) else 1) := by
  have e1 : ∀ x ∈ A, (if 2 ∣ x then g x else 1) = (if 2 ∣ x then g x - 1 else 0) + 1 := by
    intro x _
    split_ifs <;> ring
  have e2 : ∀ x ∈ A, (if 2 * x ∣ n then g (2 * x) else 1) =
      (if 2 * x ∣ n then g (2 * x) - 1 else 0) + 1 := by
    intro x _
    split_ifs <;> ring
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_add_distrib, sum_add_distrib, ← sum_filter,
    ← sum_filter, step hA fun x => g x - 1]

/-- The contribution of one divisor and its cofactor to twice the area. -/
theorem elem {n x : ℕ} (hn : 0 < n) (d : x ∣ n) :
    2 * H n x + 2 * H n (n / x) -
        2 * ((if x ≤ rowLen n ∧ rowLen n < 2 * x then 1 else 0 : ℕ) : ℤ) =
      ((x : ℤ) + ((n / x : ℕ) : ℤ)) +
        ((if 2 * x ∣ n then (if 2 * x ≤ rowLen n then 2 else 0) else 1) -
          (if 2 ∣ x then (if x ≤ rowLen n then 2 else 0) else 1)) := by
  obtain ⟨x', rfl⟩ := d
  obtain ⟨p, p'⟩ := pos_of hn rfl
  have h1 := H_val hn
  have h2 := H_val (x := x') (x' := x) (by rwa [Nat.mul_comm])
  rw [Nat.mul_comm x' x] at h2
  have f1 := F4 hn rfl
  have f2 := F4 hn (Nat.mul_comm x' x)
  have r1 := (le_rowLen_iff (x * x') 1).2 (by omega)
  have hd : (2 * x ∣ x * x') ↔ 2 ∣ x' := by
    rw [Nat.mul_comm 2 x]
    exact Nat.mul_dvd_mul_iff_left p
  rw [Nat.mul_div_cancel_left x' p, h1, h2]
  simp only [hd]
  split_ifs <;> omega

/-- Twice the area of the run of a block is the sum of its divisors and their cofactors. -/
theorem area_eq {n lo hi : ℕ} (hn : 0 < n) (h : IsBlk n lo hi) :
    2 * srsPartArea n (lam n lo) (eta n hi) =
      ∑ x ∈ blk n lo hi, ((x : ℤ) + ((n / x : ℕ) : ℤ)) := by
  have s : ∑ j ∈ Icc (lam n lo) (eta n hi), (dyckLegFull n j : ℤ) * srsWidthFull n j =
      ∑ x ∈ blk n lo hi, H n x + ∑ x ∈ blk n lo hi, H n (n / x) := by
    rw [← half hn h, ← half2 hn h,
      ← sum_filter_add_sum_filter_not (Icc (lam n lo) (eta n hi)) (fun j => j ≤ rowLen n)]
    congr 1 <;> refine sum_congr rfl fun j hj => ?_
    · rw [dyckLegFull, srsWidthFull, if_pos (mem_filter.1 hj).2, if_pos (mem_filter.1 hj).2]
    · rw [dyckLegFull, srsWidthFull, if_neg (mem_filter.1 hj).2, if_neg (mem_filter.1 hj).2]
  have c : ∑ x ∈ blk n lo hi, (if 2 ∣ x then (if x ≤ rowLen n then (2 : ℤ) else 0) else 1) =
      ∑ x ∈ blk n lo hi,
        (if 2 * x ∣ n then (if 2 * x ≤ rowLen n then (2 : ℤ) else 0) else 1) :=
    cnt (closed_blk hn h) fun x => if x ≤ rowLen n then 2 else 0
  have t : ∑ x ∈ blk n lo hi, (2 * H n x + 2 * H n (n / x) -
        2 * ((if x ≤ rowLen n ∧ rowLen n < 2 * x then 1 else 0 : ℕ) : ℤ)) =
      ∑ x ∈ blk n lo hi, ((x : ℤ) + ((n / x : ℕ) : ℤ)) := by
    rw [sum_congr rfl fun x hx => elem hn ((mem_blk hn).1 hx).1, sum_add_distrib,
      sum_sub_distrib, c, sub_self, add_zero]
  rw [srsPartArea, s, corr hn h, card_filter, Nat.cast_sum, ← t, sum_sub_distrib,
    sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  ring

/-! ### Assembly -/

theorem getD_map {α β : Type} (f : α → β) (l : List α) (k : ℕ) (d : β) (h : k < l.length) :
    (l.map f).getD k d = f l[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  rfl

/-- The two facts about one block: its area and its odd part. -/
theorem block_facts {n : ℕ} (hn : 0 < n) {b : List ℕ}
    (hb : b ∈ (sortedDivisors n).splitBy R) :
    2 * srsPartArea n (rho n b).1 (rho n b).2 =
        ((b.sum : ℕ) : ℤ) + (((b.map (n / ·)).reverse.sum : ℕ) : ℤ) ∧
      b.sum = (b.filter fun d => d % 2 = 1).sum * a038712 n := by
  obtain ⟨lo, hi, hblk, hh, hl, hmem, hs⟩ := blk_spec hn hb
  have ht : b.toFinset = blk n lo hi := by
    ext x
    rw [List.mem_toFinset, hmem, mem_blk hn]
  have e1 : b.sum = ∑ x ∈ blk n lo hi, x := by
    have := list_sum hs fun x => x
    rwa [List.map_id', ht] at this
  have e2 : (b.map (n / ·)).sum = ∑ x ∈ blk n lo hi, n / x := by
    have := list_sum hs (n / ·)
    rwa [ht] at this
  have e3 : (b.filter fun d => d % 2 = 1).sum =
      ∑ x ∈ (blk n lo hi).filter (fun x => x % 2 = 1), x := by
    have := list_sum (hs.filter fun d => d % 2 = 1) fun x => x
    rw [List.map_id'] at this
    rw [this]
    refine sum_congr ?_ fun _ _ => rfl
    ext x
    rw [List.mem_toFinset, List.mem_filter, mem_filter, ← ht, List.mem_toFinset,
      decide_eq_true_eq]
  have hr : rho n b = (lam n lo, eta n hi) := by
    rw [rho, hh, hl]
    rfl
  constructor
  · rw [hr]
    show 2 * srsPartArea n (lam n lo) (eta n hi) = _
    rw [area_eq hn hblk, List.sum_reverse, e1, e2, Nat.cast_sum, Nat.cast_sum, sum_add_distrib]
  · rw [e1, e3, sum_odd hn (closed_blk hn hblk), a038712, Nat.mul_comm]

theorem final {n : ℕ} (hn : 0 < n) :
    (a384149Row n).length = (a237270Row n).length ∧
    (∀ k : ℕ, k < (a384149Row n).length →
      2 * (a237270Row n).getD k 0 =
        ((a384149Row n).getD k 0 : ℤ) + ((a384149Row n).reverse.getD k 0 : ℤ)) ∧
    (∀ k : ℕ, k < (a384149Row n).length →
      (a384149Row n).getD k 0 = (a384226Row n).getD k 0 * a038712 n ∧
      (a384149Row n).getD k 0 = (a384226Row n).getD k 0 * (sigma n / sigmaOdd n) ∧
      sigmaOdd n ∣ sigma n) := by
  have hT : a384149Row n = ((sortedDivisors n).splitBy R).map List.sum := by
    rw [a384149Row, twoDenseBlocks, split_eq]
  have hO : a384226Row n =
      ((sortedDivisors n).splitBy R).map fun b => (b.filter fun d => d % 2 = 1).sum := by
    rw [a384226Row, twoDenseBlocks, split_eq]
  have hA : a237270Row n =
      ((sortedDivisors n).splitBy R).map fun b => srsPartArea n (rho n b).1 (rho n b).2 := by
    rw [a237270Row, runs_eq hn, List.map_map]
    rfl
  have hV : (a384149Row n).reverse =
      ((sortedDivisors n).splitBy R).map fun b => ((b.map (n / ·)).reverse).sum := by
    rw [hT, ← List.map_reverse, blocks_mirror hn, List.map_map]
    rfl
  have hq : sigma n / sigmaOdd n = a038712 n := by
    rw [sigma_eq hn, Nat.mul_div_cancel _ (sigmaOdd_pos hn)]
  refine ⟨by rw [hT, hA, List.length_map, List.length_map], fun k hk => ?_, fun k hk => ?_⟩
  · rw [hT, List.length_map] at hk
    rw [hV, hT, hA, getD_map _ _ _ _ hk, getD_map _ _ _ _ hk, getD_map _ _ _ _ hk]
    exact (block_facts hn (List.getElem_mem hk)).1
  · rw [hT, List.length_map] at hk
    rw [hT, hO, hq, getD_map _ _ _ _ hk, getD_map _ _ _ _ hk]
    exact ⟨(block_facts hn (List.getElem_mem hk)).2, (block_facts hn (List.getElem_mem hk)).2,
      Dvd.intro_left _ (sigma_eq hn).symm⟩

end OMAProofA384149

theorem OMA.solution : type_of% @OMA.S_oeis_a384149.main :=
  fun _ hn => OMAProofA384149.final hn
