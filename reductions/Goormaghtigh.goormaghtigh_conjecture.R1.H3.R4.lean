import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1
import Mathlib

-- Reduction Goormaghtigh.goormaghtigh_conjecture.R1.H3.R4
-- of step Goormaghtigh.goormaghtigh_conjecture.R1.H3
-- Credit: @JasonSandoz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Competing reduction of H3 (both representations at least four digits).
-- The three leaves are the branch leaves of R1.H3.R1 (normalization adapted
-- from that file, credit @galkatz373), strengthened by two proved infinite
-- exclusions discharged in main:
--   * Fencepost family: repunit y n = repunit x (2*n - 1) has no solutions
--     for n at least 4, x, y at least 2. This removes the length pairs
--     (4,7), (5,9), (6,11), ... from every branch.
--   * Gap-two even-even: odd bases differing by 2 with even lengths have
--     no equal repunits. This removes y = x + 2 from the even branch and
--     the corresponding pattern from the general branch.
-- The leaves remain wide open. No existing leaf is closed by this file;
-- odd-odd gap-two is not proved here.
--
-- Orientation (roadmap convention: a = smaller base, longer length M; b = larger base,
-- shorter length N; known solutions (a, b, M, N) = (2, 5, 5, 3) and (2, 90, 13, 3)).
-- In the parent step R1.H3 the binders are symmetric. In this file and its leaves,
-- after the ordering x < y used by R1.H3.R1: x = smaller base a, y = larger base b,
-- m = longer length M (of x), n = shorter length N (of y). The Mersenne leaf H2 fixes
-- the smaller base x = 2.
-- Slot: R1.H3.R2 and R1.H3.R3 are already on main, so this competing reduction of R1.H3
-- is filed as R1.H3.R4.

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4

open Finset

/- Fencepost theorem (Jay, 2026-12-16): R_{d+1}(y) = R_{2d+1}(x) has no
   solutions for d ≥ 3, x ≥ 2, y ≥ 2.  In n = d+1 form: R_n(y) = R_{2n-1}(x)
   has zero solutions for all n ≥ 4 — the infinite family (4,7), (5,9),
   (6,11), ...  Rational fenceposts y0 = x^2 + (x-1)/d < y < x^2 + x/d = y1
   would be forced, but d*y would lie strictly between d*x^2+x-1 and d*x^2+x.
   Lower fence: Bernoulli.  Upper fence: binomial truncation + defect bound.
   repunit defined exactly as upstream formal-conjectures. -/

namespace GoormaghtighFencepost

private def repunit (base digits : ℕ) : ℕ := ∑ i ∈ Finset.range digits, base ^ i

/-- Quadratic binomial truncation: `(1+t)^d ≥ 1 + d*t + (d(d-1)/2)*t^2`, `t ≥ 0`. -/
theorem quad_trunc {t : ℚ} (ht : 0 ≤ t) (d : ℕ) :
    1 + d * t + ((d : ℚ) * (d - 1) / 2) * t ^ 2 ≤ (1 + t) ^ d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have h1 : (1 + d * t + ((d : ℚ) * (d - 1) / 2) * t ^ 2) * (1 + t)
        ≤ (1 + t) ^ d * (1 + t) :=
      mul_le_mul_of_nonneg_right ih (by positivity)
    have hdiff : (1 + d * t + ((d : ℚ) * (d - 1) / 2) * t ^ 2) * (1 + t)
        = (1 + (d + 1) * t + (((d : ℚ) + 1) * d / 2) * t ^ 2)
          + ((d : ℚ) * (d - 1) / 2) * t ^ 3 := by
      push_cast
      ring
    have hnonneg : (0 : ℚ) ≤ ((d : ℚ) * (d - 1) / 2) * t ^ 3 := by
      apply mul_nonneg _ (pow_nonneg ht 3)
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · norm_num
      · have hd1 : (1 : ℚ) ≤ d := by exact_mod_cast hd
        nlinarith [Nat.cast_nonneg (α := ℚ) d]
    have h2 : (1 + t) ^ (d + 1) = (1 + t) ^ d * (1 + t) := by ring
    rw [h2]
    push_cast
    linarith [h1, hdiff, hnonneg]

/-- Defect bound: `∑_{s<k} (k-s) x^{2s+1} < x^{2k}` for `x ≥ 2`, `k ≥ 2`.
    With `k = d-1` this is the upper-fence defect sum. -/
theorem S_bound {x : ℚ} (hx : 2 ≤ x) : ∀ k : ℕ, 2 ≤ k →
    ∑ s ∈ Finset.range k, ((k : ℚ) - s) * x ^ (2 * s + 1) < x ^ (2 * k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    norm_num [Finset.sum_range_succ]
    nlinarith [hx, sq_nonneg x,
      mul_nonneg (show (0 : ℚ) ≤ x - 2 by linarith) (sq_nonneg x)]
  | succ k hk ih =>
    have hx0 : (0 : ℚ) < x := by linarith
    have hkey : x ^ 3 ≤ (x ^ 2 - 1) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg x)
        (show (0 : ℚ) ≤ (x - 2) * (x + 1) by nlinarith)]
    have hsplit : ∑ s ∈ Finset.range (k + 1), (((k : ℚ) + 1) - s) * x ^ (2 * s + 1)
        = (∑ s ∈ Finset.range k, ((k : ℚ) - s) * x ^ (2 * s + 1))
          + ∑ s ∈ Finset.range (k + 1), x ^ (2 * s + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hterm : ∑ s ∈ Finset.range k, (((k : ℚ) + 1) - s) * x ^ (2 * s + 1)
          = (∑ s ∈ Finset.range k, ((k : ℚ) - s) * x ^ (2 * s + 1))
            + ∑ s ∈ Finset.range k, x ^ (2 * s + 1) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro s _
        push_cast
        ring
      rw [hterm]
      push_cast
      ring
    have hgeom : ∑ s ∈ Finset.range (k + 1), x ^ (2 * s + 1)
        < x ^ (2 * k + 3) / (x ^ 2 - 1) := by
      have h5 : ∑ s ∈ Finset.range (k + 1), x ^ (2 * s + 1)
          = x * ((x ^ 2) ^ (k + 1) - 1) / (x ^ 2 - 1) := by
        have hterm : ∀ s ∈ Finset.range (k + 1), x ^ (2 * s + 1) = x * (x ^ 2) ^ s := by
          intro s _
          rw [pow_succ', ← pow_mul]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
          geom_sum_eq (show x ^ 2 ≠ 1 by nlinarith), mul_div_assoc]
      rw [h5]
      have hpos : (0 : ℚ) < x ^ 2 - 1 := by nlinarith
      rw [div_lt_iff₀ hpos, div_mul_cancel₀ _ (ne_of_gt hpos)]
      have e : x ^ (2 * k + 3) = x * x ^ (2 * k + 2) := by
        rw [show 2 * k + 3 = (2 * k + 2) + 1 from by omega, pow_succ']
      have e2 : (x ^ 2) ^ (k + 1) = x ^ (2 * k + 2) := by
        rw [← pow_mul]
        congr 1
      rw [e, e2]
      nlinarith [pow_pos hx0 (2 * k + 2), hx0]
    have hgoal : x ^ (2 * k) + x ^ (2 * k + 3) / (x ^ 2 - 1) ≤ x ^ (2 * (k + 1)) := by
      have hpos : (0 : ℚ) < x ^ 2 - 1 := by nlinarith
      have hfrac : x ^ 3 / (x ^ 2 - 1) ≤ x ^ 2 - 1 := by
        rw [div_le_iff₀ hpos]
        have e : (x ^ 2 - 1) * (x ^ 2 - 1) = (x ^ 2 - 1) ^ 2 := by ring
        linarith [hkey]
      have e1 : x ^ (2 * k + 3) / (x ^ 2 - 1) = x ^ (2 * k) * (x ^ 3 / (x ^ 2 - 1)) := by
        rw [show 2 * k + 3 = 2 * k + 3 from rfl, pow_add, mul_div_assoc]
      have e2 : x ^ (2 * (k + 1)) = x ^ (2 * k) * x ^ 2 := by
        rw [show 2 * (k + 1) = 2 * k + 2 from by ring, pow_add]
      rw [e1, e2]
      have hA : (0 : ℚ) ≤ x ^ (2 * k) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hfrac hA]
    have hgoal' : ∑ s ∈ Finset.range (k + 1), (((k : ℚ) + 1) - s) * x ^ (2 * s + 1)
        < x ^ (2 * (k + 1)) := by
      calc ∑ s ∈ Finset.range (k + 1), (((k : ℚ) + 1) - s) * x ^ (2 * s + 1)
          = (∑ s ∈ Finset.range k, ((k : ℚ) - s) * x ^ (2 * s + 1))
            + ∑ s ∈ Finset.range (k + 1), x ^ (2 * s + 1) := hsplit
        _ < x ^ (2 * k) + x ^ (2 * k + 3) / (x ^ 2 - 1) := add_lt_add ih hgeom
        _ ≤ x ^ (2 * (k + 1)) := hgoal
    have ecast : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
    rwa [ecast]

/-- Pairing identity: `R_{2d+1}(x) = 1 + ∑_{s<d} (x^{2s+1} + x^{2s+2})` over ℚ. -/
theorem pair_sum (x : ℚ) (d : ℕ) :
    ∑ i ∈ Finset.range (2 * d + 1), x ^ i
      = 1 + ∑ s ∈ Finset.range d, (x ^ (2 * s + 1) + x ^ (2 * s + 2)) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have e : 2 * (d + 1) + 1 = (2 * d + 1) + 2 := by omega
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring_nf

theorem repunit_cast (b k : ℕ) :
    (repunit b k : ℚ) = ∑ i ∈ Finset.range k, (b : ℚ) ^ i := by
  unfold repunit
  push_cast
  rfl

/-- Lower fence: `R_{d+1}(x^2 + (x-1)/d) < R_{2d+1}(x)` for `x ≥ 2`, `d ≥ 1`. -/
theorem lower_fence {x : ℚ} (hx : 2 ≤ x) {d : ℕ} (hd : 1 ≤ d) :
    ∑ r ∈ Finset.range (d + 1), (x ^ 2 + (x - 1) / d) ^ r
      < ∑ i ∈ Finset.range (2 * d + 1), x ^ i := by
  have hx0 : (0 : ℚ) < x := by linarith
  have hx0' : x ≠ 0 := ne_of_gt hx0
  have hd0 : (0 : ℚ) < d := by exact_mod_cast hd
  have hd0' : (d : ℚ) ≠ 0 := ne_of_gt hd0
  set u : ℚ := (x - 1) / x ^ 2 with hu
  have hu0 : 0 < u := by
    rw [hu]
    exact div_pos (by linarith) (by positivity)
  have hu1 : u < 1 := by
    rw [hu, div_lt_one (by positivity)]
    nlinarith
  have hud : u / d ≤ 1 := by
    rw [div_le_one hd0]
    calc u ≤ 1 := hu1.le
      _ ≤ d := by exact_mod_cast hd
  have hud0 : (0 : ℚ) ≤ u / d := div_nonneg hu0.le hd0.le
  have hy0 : x ^ 2 + (x - 1) / d = x ^ 2 * (1 + u / d) := by
    rw [hu]
    field_simp
  have hbern : 1 - u ≤ (1 - u / d) ^ d := by
    have h := one_add_mul_le_pow (a := -(u / d)) (by linarith) d
    have e : (d : ℚ) * (-(u / d)) = -u := by field_simp
    have e2 : (1 : ℚ) + -(u / d) = 1 - u / d := by ring
    simp only [e, e2] at h
    linarith
  have hprod : (1 - u) * (1 + u / d) ^ d ≤ 1 := by
    calc (1 - u) * (1 + u / d) ^ d
        ≤ (1 - u / d) ^ d * (1 + u / d) ^ d :=
          mul_le_mul_of_nonneg_right hbern (by positivity)
      _ = (1 - (u / d) ^ 2) ^ d := by rw [← mul_pow]; ring_nf
      _ ≤ 1 := by
          apply pow_le_one₀
          · nlinarith [mul_le_mul hud hud hud0 (by norm_num : (0 : ℚ) ≤ 1)]
          · nlinarith [sq_nonneg (u / d)]
  have hkey : (1 + u / d) ^ d < 1 + 1 / x := by
    have h1u : (0 : ℚ) < 1 - u := by linarith
    have hle : (1 + u / d) ^ d ≤ 1 / (1 - u) := by
      rw [le_div_iff₀ h1u]
      linarith [hprod]
    have hlt : 1 / (1 - u) < 1 + 1 / x := by
      have e : 1 - u = (x ^ 2 - x + 1) / x ^ 2 := by
        rw [hu]
        field_simp
        ring
      rw [e, div_div_eq_mul_div, one_mul,
        div_lt_iff₀ (show (0 : ℚ) < x ^ 2 - x + 1 by nlinarith [sq_nonneg (x - 1)])]
      have e2 : (1 + 1 / x) * (x ^ 2 - x + 1) = x ^ 2 + 1 / x := by
        field_simp
        ring
      rw [e2]
      have hpos : (0 : ℚ) < 1 / x := by positivity
      linarith
    linarith
  have hterm : ∀ s ∈ Finset.range d,
      (x ^ 2 + (x - 1) / d) ^ (s + 1) < x ^ (2 * s + 1) + x ^ (2 * s + 2) := by
    intro s hs
    rw [Finset.mem_range] at hs
    have hpow : (1 + u / d) ^ (s + 1) ≤ (1 + u / d) ^ d :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have e1 : (x ^ 2 + (x - 1) / d) ^ (s + 1)
        = x ^ (2 * s + 2) * (1 + u / d) ^ (s + 1) := by
      rw [hy0, mul_pow, ← pow_mul]
      ring_nf
    rw [e1]
    calc x ^ (2 * s + 2) * (1 + u / d) ^ (s + 1)
        ≤ x ^ (2 * s + 2) * (1 + u / d) ^ d :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ < x ^ (2 * s + 2) * (1 + 1 / x) :=
          mul_lt_mul_of_pos_left hkey (by positivity)
      _ = x ^ (2 * s + 1) + x ^ (2 * s + 2) := by
          have e : x ^ (2 * s + 2) = x ^ (2 * s + 1) * x := by
            rw [show 2 * s + 2 = (2 * s + 1) + 1 from by omega, pow_succ]
          rw [e]
          field_simp
          ring
  rw [pair_sum, Finset.sum_range_succ']
  have hsum : ∑ s ∈ Finset.range d, (x ^ 2 + (x - 1) / d) ^ (s + 1)
      < ∑ s ∈ Finset.range d, (x ^ (2 * s + 1) + x ^ (2 * s + 2)) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hterm
  simp only [pow_zero]
  linarith

/-- Upper fence: `R_{d+1}(x^2 + x/d) > R_{2d+1}(x)` for `x ≥ 2`, `d ≥ 3`. -/
theorem upper_fence {x : ℚ} (hx : 2 ≤ x) {d : ℕ} (hd : 3 ≤ d) :
    ∑ i ∈ Finset.range (2 * d + 1), x ^ i
      < ∑ r ∈ Finset.range (d + 1), (x ^ 2 + x / d) ^ r := by
  have hx0 : (0 : ℚ) < x := by linarith
  have hx0' : x ≠ 0 := ne_of_gt hx0
  have hd0 : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd0' : (d : ℚ) ≠ 0 := ne_of_gt hd0
  set t : ℚ := 1 / (d * x) with ht
  have ht0 : 0 ≤ t := by positivity
  have hy1 : x ^ 2 + x / d = x ^ 2 * (1 + t) := by
    rw [ht]
    field_simp
  have htop : x ^ (2 * d) + x ^ (2 * d - 1) + ((d : ℚ) - 1) / (2 * d) * x ^ (2 * d - 2)
      ≤ (x ^ 2 + x / d) ^ d := by
    have hq := quad_trunc ht0 d
    have e1 : (x ^ 2 + x / d) ^ d = x ^ (2 * d) * (1 + t) ^ d := by
      rw [hy1, mul_pow, ← pow_mul]
    rw [e1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (by positivity))
    have e2 : x ^ (2 * d) = x ^ (2 * d - 2) * x ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have e3 : x ^ (2 * d - 1) = x ^ (2 * d - 2) * x := by
      rw [show 2 * d - 1 = (2 * d - 2) + 1 from by omega, pow_succ]
    have heq : x ^ (2 * d) * (1 + d * t + ((d : ℚ) * (d - 1) / 2) * t ^ 2)
        = x ^ (2 * d) + x ^ (2 * d - 1) + ((d : ℚ) - 1) / (2 * d) * x ^ (2 * d - 2) := by
      rw [e2, e3, ht]
      field_simp
    exact le_of_eq heq.symm
  have hmid : ∀ s ∈ Finset.range (d - 1),
      x ^ (2 * s + 2) + ((s : ℚ) + 1) / d * x ^ (2 * s + 1)
        ≤ (x ^ 2 + x / d) ^ (s + 1) := by
    intro s _
    have hb := one_add_mul_le_pow (a := t) (by linarith) (s + 1)
    have e1 : (x ^ 2 + x / d) ^ (s + 1) = x ^ (2 * s + 2) * (1 + t) ^ (s + 1) := by
      rw [hy1, mul_pow, ← pow_mul]
      ring_nf
    rw [e1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
    have e : x ^ (2 * s + 2) = x ^ (2 * s + 1) * x := by
      rw [show 2 * s + 2 = (2 * s + 1) + 1 from by omega, pow_succ]
    have heq : x ^ (2 * s + 2) * (1 + ((s + 1 : ℕ) : ℚ) * t)
        = x ^ (2 * s + 2) + ((s : ℚ) + 1) / d * x ^ (2 * s + 1) := by
      rw [e, ht]
      push_cast
      field_simp
    exact le_of_eq heq.symm
  have hS := S_bound hx (d - 1) (by omega)
  rw [pair_sum]
  have hsplitR : ∑ r ∈ Finset.range (d + 1), (x ^ 2 + x / d) ^ r
      = 1 + (∑ s ∈ Finset.range (d - 1), (x ^ 2 + x / d) ^ (s + 1))
        + (x ^ 2 + x / d) ^ d := by
    have key : ∀ (f : ℕ → ℚ) (d : ℕ), 1 ≤ d →
        ∑ r ∈ Finset.range (d + 1), f r
          = f 0 + (∑ s ∈ Finset.range (d - 1), f (s + 1)) + f d := by
      intro f d hd
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      ring
    rw [key _ d (by omega)]
    simp only [pow_zero]
  have hsplitL : 1 + ∑ s ∈ Finset.range d, (x ^ (2 * s + 1) + x ^ (2 * s + 2))
      = 1 + (∑ s ∈ Finset.range (d - 1), (x ^ (2 * s + 1) + x ^ (2 * s + 2)))
        + (x ^ (2 * d - 1) + x ^ (2 * d)) := by
    have e : d - 1 + 1 = d := by omega
    conv_lhs => rw [← e, Finset.sum_range_succ]
    have e1 : 2 * (d - 1) + 1 = 2 * d - 1 := by omega
    have e2 : 2 * (d - 1) + 2 = 2 * d := by omega
    rw [e1, e2]
    ring
  rw [hsplitR, hsplitL]
  have hmid_sum : ∑ s ∈ Finset.range (d - 1),
        (x ^ (2 * s + 2) + ((s : ℚ) + 1) / d * x ^ (2 * s + 1))
      ≤ ∑ s ∈ Finset.range (d - 1), (x ^ 2 + x / d) ^ (s + 1) :=
    Finset.sum_le_sum hmid
  have hdefect : ∑ s ∈ Finset.range (d - 1), (x ^ (2 * s + 1) + x ^ (2 * s + 2))
      < (∑ s ∈ Finset.range (d - 1),
          (x ^ (2 * s + 2) + ((s : ℚ) + 1) / d * x ^ (2 * s + 1)))
        + ((d : ℚ) - 1) / (2 * d) * x ^ (2 * d - 2) := by
    have hdiff : (∑ s ∈ Finset.range (d - 1),
            (x ^ (2 * s + 2) + ((s : ℚ) + 1) / d * x ^ (2 * s + 1)))
          + ((d : ℚ) - 1) / (2 * d) * x ^ (2 * d - 2)
          - ∑ s ∈ Finset.range (d - 1), (x ^ (2 * s + 1) + x ^ (2 * s + 2))
        = (((d : ℚ) - 1) / 2 * x ^ (2 * d - 2)
            - ∑ s ∈ Finset.range (d - 1), (((d - 1 : ℕ) : ℚ) - s) * x ^ (2 * s + 1)) / d := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hterm : ∀ s ∈ Finset.range (d - 1),
          ((s : ℚ) + 1) / d * x ^ (2 * s + 1)
            = x ^ (2 * s + 1) - (((d - 1 : ℕ) : ℚ) - s) * x ^ (2 * s + 1) / d := by
        intro s hs
        rw [Finset.mem_range] at hs
        have hcast : (((d - 1 : ℕ) : ℚ)) = (d : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          norm_num
        rw [hcast]
        field_simp
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div]
      field_simp
      ring
    have hpos : (0 : ℚ) < ((d : ℚ) - 1) / 2 * x ^ (2 * d - 2)
        - ∑ s ∈ Finset.range (d - 1), (((d - 1 : ℕ) : ℚ) - s) * x ^ (2 * s + 1) := by
      have hd3 : (3 : ℚ) ≤ d := by exact_mod_cast hd
      have hxpow : (0 : ℚ) < x ^ (2 * d - 2) := pow_pos hx0 _
      have e : 2 * (d - 1) = 2 * d - 2 := by omega
      rw [e] at hS
      nlinarith [hS, hxpow, hd3]
    linarith [hdiff, div_pos hpos hd0]
  linarith [hmid_sum, htop, hdefect]

/-- **Fencepost theorem**: `R_{d+1}(y) ≠ R_{2d+1}(x)` for `d ≥ 3`, `x ≥ 2`, `y ≥ 2`.
    Equivalently `R_n(y) ≠ R_{2n-1}(x)` for all `n ≥ 4`: the family
    (4,7), (5,9), (6,11), ... has zero solutions. -/
theorem fencepost {d x y : ℕ} (hd : 3 ≤ d) (hx : 2 ≤ x) (hy : 2 ≤ y) :
    repunit y (d + 1) ≠ repunit x (2 * d + 1) := by
  intro h
  have hxq : (2 : ℚ) ≤ x := by exact_mod_cast hx
  have hyq : (0 : ℚ) ≤ y := by positivity
  have hdq : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
  have hcast : ∑ r ∈ Finset.range (d + 1), (y : ℚ) ^ r
      = ∑ i ∈ Finset.range (2 * d + 1), (x : ℚ) ^ i := by
    have h2 := congrArg (fun n : ℕ => (n : ℚ)) h
    rwa [repunit_cast, repunit_cast] at h2
  have hlow := lower_fence hxq (by omega : 1 ≤ d)
  have hup := upper_fence hxq hd
  have hgt : x ^ 2 + ((x : ℚ) - 1) / d < y := by
    by_contra hc
    push Not at hc
    have hmono : ∑ r ∈ Finset.range (d + 1), (y : ℚ) ^ r
        ≤ ∑ r ∈ Finset.range (d + 1), (x ^ 2 + ((x : ℚ) - 1) / d) ^ r :=
      Finset.sum_le_sum fun r _ => pow_le_pow_left₀ hyq hc r
    linarith
  have hlt : (y : ℚ) < x ^ 2 + x / d := by
    by_contra hc
    push Not at hc
    have hmono : ∑ r ∈ Finset.range (d + 1), (x ^ 2 + (x : ℚ) / d) ^ r
        ≤ ∑ r ∈ Finset.range (d + 1), (y : ℚ) ^ r :=
      Finset.sum_le_sum fun r _ => pow_le_pow_left₀ (by positivity) hc r
    linarith
  have h1 : (d : ℚ) * x ^ 2 + x - 1 < d * y := by
    have hm := mul_lt_mul_of_pos_left hgt hdq
    field_simp at hm
    nlinarith [hm]
  have h2 : (d : ℚ) * y < d * x ^ 2 + x := by
    have hm := mul_lt_mul_of_pos_left hlt hdq
    field_simp at hm
    nlinarith [hm]
  have h1' : (d : ℤ) * x ^ 2 + x - 1 < d * y := by exact_mod_cast h1
  have h2' : (d : ℤ) * y < d * x ^ 2 + x := by exact_mod_cast h2
  omega

/-- n-form: `R_n(y) ≠ R_{2n-1}(x)` for all `n ≥ 4`, `x ≥ 2`, `y ≥ 2`. -/
theorem fencepost_n {n x y : ℕ} (hn : 4 ≤ n) (hx : 2 ≤ x) (hy : 2 ≤ y) :
    repunit y n ≠ repunit x (2 * n - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have e : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
  rw [e]
  exact fencepost (by omega) hx hy


end GoormaghtighFencepost

/- Gap-two even-even exclusion (Round 8).
   For odd smaller base y = 2t+1 (t >= 1), larger base x = y+2 = 2t+3,
   and even lengths 2a, 2b (a,b >= 1), R_{2a}(x) != R_{2b}(y).
   Equality would give the Pell-type equation tU^2 - (t+1)V^2 = -1
   for U = x^a, V = y^b.  The descent
     (U,V) |-> ((2t+1)U - 2(t+1)V, (2t+1)V - 2tU)
   preserves the equation, lowers V while V > 1, and swaps which
   coordinate is divisible by y = 2t+1.  Initially exactly V is
   divisible by y; at V = 1 neither coordinate is.  Contradiction.
   Odd-odd gap-two is NOT attempted here (needs Lucas LTE). -/

namespace GoormaghtighGapTwo

private def repunit (base digits : ℕ) : ℕ := ∑ i ∈ Finset.range digits, base ^ i

theorem sub_one_mul_repunit_add_one {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    (b - 1) * repunit b n + 1 = b ^ n := by
  have h := geom_sum_mul_add (b - 1) n
  rw [Nat.sub_add_cancel hb] at h
  rw [mul_comm]
  exact h

/-- No positive solution of `tU^2 - (t+1)V^2 = -1` (t >= 1) has exactly
    one coordinate divisible by `2t+1`.  Strong induction on V via descent. -/
theorem pell_no_exactly_one_dvd {t : ℤ} (ht : 1 ≤ t) :
    ∀ U V : ℤ, 1 ≤ U → 1 ≤ V → t * U ^ 2 - (t + 1) * V ^ 2 = -1 →
      ((2 * t + 1 ∣ U ∧ ¬ 2 * t + 1 ∣ V) ∨
        (¬ 2 * t + 1 ∣ U ∧ 2 * t + 1 ∣ V)) → False := by
  have key : ∀ n : ℕ, ∀ U V : ℤ, V = n + 1 → 1 ≤ U → 1 ≤ V →
      t * U ^ 2 - (t + 1) * V ^ 2 = -1 →
      ((2 * t + 1 ∣ U ∧ ¬ 2 * t + 1 ∣ V) ∨
        (¬ 2 * t + 1 ∣ U ∧ 2 * t + 1 ∣ V)) → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro U V hVn hU hV h hdiv
      by_cases hV1 : V = 1
      · -- Base: U = 1, and 2t+1 >= 3 divides neither coordinate.
        subst hV1
        have hU2 : U ^ 2 = 1 := by
          have hfact : t * (U ^ 2 - 1) = 0 := by linarith
          rcases mul_eq_zero.mp hfact with ht0 | h1
          · linarith
          · linarith
        have hU1 : U = 1 := by nlinarith [hU, hU2, sq_nonneg (U - 1)]
        subst hU1
        have hndvd : ¬ (2 * t + 1 ∣ (1 : ℤ)) := by
          intro hd
          have hle := Int.le_of_dvd (by norm_num) hd
          linarith
        rcases hdiv with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact hndvd h1
        · exact hndvd h2
      · have hV2 : 2 ≤ V := by omega
        -- U > V.
        have hUV : V < U := by
          by_contra hle
          push Not at hle
          have hsq : U ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (by linarith) hle 2
          nlinarith [h, ht, hV2, hsq, sq_nonneg V]
        -- Descent coordinates.
        set U' : ℤ := (2 * t + 1) * U - 2 * (t + 1) * V with hU'def
        set V' : ℤ := (2 * t + 1) * V - 2 * t * U with hV'def
        have hV'lt : V' < V := by rw [hV'def]; nlinarith [hUV, ht]
        have hV'pos : 0 < V' := by
          have hprod : V' * ((2 * t + 1) * V + 2 * t * U) = V ^ 2 + 4 * t := by
            rw [hV'def]
            linear_combination -4 * t * h
          have hsum : 0 < (2 * t + 1) * V + 2 * t * U := by nlinarith [ht, hU, hV]
          by_contra hle
          push Not at hle
          have hnonpos : V' * ((2 * t + 1) * V + 2 * t * U) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hle hsum.le
          nlinarith [hprod, hnonpos, ht, sq_nonneg V]
        have hU'pos : 0 < U' := by
          by_contra hle
          push Not at hle
          -- Δ = -U' >= 0.
          set Δ : ℤ := 2 * (t + 1) * V - (2 * t + 1) * U with hΔdef
          have hΔ : 0 ≤ Δ := by rw [hΔdef]; rw [hU'def] at hle; linarith
          have hident : Δ * (2 * (t + 1) * V + (2 * t + 1) * U)
              = 4 * (t + 1) - U ^ 2 := by
            rw [hΔdef]
            linear_combination -4 * (t + 1) * h
          have hsum : 0 < 2 * (t + 1) * V + (2 * t + 1) * U := by nlinarith [ht, hU, hV]
          rcases eq_or_lt_of_le hΔ with hΔ0 | hΔpos
          · -- Δ = 0 gives U^2 = 4(t+1), then (t+1) ∣ 1, impossible.
            have hU2 : U ^ 2 = 4 * (t + 1) := by
              have := hident
              rw [← hΔ0] at this
              simp at this
              linarith
            have hdvd : (t + 1) ∣ (1 : ℤ) := by
              refine ⟨V ^ 2 - 4 * t, ?_⟩
              linear_combination h - t * hU2
            have hle := Int.le_of_dvd (by norm_num) hdvd
            linarith
          · -- Δ >= 1: product too large.
            have hΔ1 : 1 ≤ Δ := hΔpos
            have hge : 2 * (t + 1) * V + (2 * t + 1) * U
                ≤ Δ * (2 * (t + 1) * V + (2 * t + 1) * U) :=
              le_mul_of_one_le_left hsum.le hΔ1
            nlinarith [hident, hge, ht, hV2, hU, sq_nonneg U]
        have heq' : t * U' ^ 2 - (t + 1) * V' ^ 2 = -1 := by
          rw [hU'def, hV'def]
          linear_combination h
        -- Divisibility by 2t+1 swaps coordinates.
        have hdvdU' : (2 * t + 1 ∣ U') ↔ (2 * t + 1 ∣ V) := by
          constructor
          · intro hd
            obtain ⟨c, hc⟩ := hd
            refine ⟨U - c - V, ?_⟩
            rw [hU'def] at hc
            linear_combination -hc
          · intro hd
            obtain ⟨c, hc⟩ := hd
            refine ⟨U - V - c, ?_⟩
            rw [hU'def]
            linarith
        have hdvdV' : (2 * t + 1 ∣ V') ↔ (2 * t + 1 ∣ U) := by
          constructor
          · intro hd
            obtain ⟨c, hc⟩ := hd
            refine ⟨c - V + U, ?_⟩
            rw [hV'def] at hc
            linarith
          · intro hd
            obtain ⟨c, hc⟩ := hd
            refine ⟨V - U + c, ?_⟩
            rw [hV'def]
            linarith
        have hdiv' : (2 * t + 1 ∣ U' ∧ ¬ 2 * t + 1 ∣ V') ∨
            (¬ 2 * t + 1 ∣ U' ∧ 2 * t + 1 ∣ V') := by
          rcases hdiv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨fun hd => h2 (hdvdU'.mp hd), hdvdV'.mpr h1⟩
          · exact Or.inl ⟨hdvdU'.mpr h2, fun hd => h1 (hdvdV'.mp hd)⟩
        -- Apply induction hypothesis at V' < V.
        have hn' : V'.toNat - 1 < n := by
          have h1 : V'.toNat < V.toNat := by omega
          have h2 : V.toNat = n + 1 := by
            rw [hVn]
            simp
          omega
        exact ih (V'.toNat - 1) hn' U' V' (by
          have h1 : (1 : ℤ) ≤ V' := hV'pos
          have h2 : V' = (V'.toNat : ℤ) := (Int.toNat_of_nonneg hV'pos.le).symm
          omega) hU'pos hV'pos heq' hdiv'
  intro U V hU hV h hdiv
  exact key (V.toNat - 1) U V (by
    have h2 : V = (V.toNat : ℤ) := (Int.toNat_of_nonneg (by linarith)).symm
    omega) hU hV h hdiv

/-- **Gap-two even-even exclusion**: for odd smaller base `y = 2t+1`
    (`t >= 1`), larger base `x = y + 2`, and even lengths `2a, 2b`
    (`a, b >= 1`), `R_{2a}(x) != R_{2b}(y)`. -/
theorem gap_two_even_even {t a b : ℕ} (ht : 1 ≤ t) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    repunit (2 * t + 3) (2 * a) ≠ repunit (2 * t + 1) (2 * b) := by
  intro h
  -- Geometric identities in ℕ, then cast to ℤ.
  have hxgeom : (2 * t + 2) * repunit (2 * t + 3) (2 * a) + 1
      = (2 * t + 3) ^ (2 * a) := by
    have h1 := sub_one_mul_repunit_add_one (b := 2 * t + 3) (by omega) (2 * a)
    have h2 : 2 * t + 3 - 1 = 2 * t + 2 := by omega
    rwa [h2] at h1
  have hygeom : (2 * t) * repunit (2 * t + 1) (2 * b) + 1
      = (2 * t + 1) ^ (2 * b) := by
    have h1 := sub_one_mul_repunit_add_one (b := 2 * t + 1) (by omega) (2 * b)
    have h2 : 2 * t + 1 - 1 = 2 * t := by omega
    rwa [h2] at h1
  -- Pell equation for U = (2t+3)^a, V = (2t+1)^b over ℤ.
  have htZ : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have hUpos : (1 : ℤ) ≤ (2 * (t : ℤ) + 3) ^ a := by
    apply one_le_pow₀
    linarith
  have hVpos : (1 : ℤ) ≤ (2 * (t : ℤ) + 1) ^ b := by
    apply one_le_pow₀
    linarith
  have hpell : (t : ℤ) * ((2 * (t : ℤ) + 3) ^ a) ^ 2
      - ((t : ℤ) + 1) * ((2 * (t : ℤ) + 1) ^ b) ^ 2 = -1 := by
    have hxZ : (2 * (t : ℤ) + 2) * (repunit (2 * t + 3) (2 * a) : ℤ) + 1
        = ((2 * (t : ℤ) + 3) ^ a) ^ 2 := by
      have hcast := congrArg (fun m : ℕ => (m : ℤ)) hxgeom
      push_cast at hcast
      have epow : (2 * (t : ℤ) + 3) ^ (2 * a) = ((2 * (t : ℤ) + 3) ^ a) ^ 2 := by
        rw [← pow_mul]
        congr 1
        ring
      rw [epow] at hcast
      convert hcast using 1
    have hyZ : (2 * (t : ℤ)) * (repunit (2 * t + 1) (2 * b) : ℤ) + 1
        = ((2 * (t : ℤ) + 1) ^ b) ^ 2 := by
      have hcast := congrArg (fun m : ℕ => (m : ℤ)) hygeom
      push_cast at hcast
      have epow : (2 * (t : ℤ) + 1) ^ (2 * b) = ((2 * (t : ℤ) + 1) ^ b) ^ 2 := by
        rw [← pow_mul]
        congr 1
        ring
      rw [epow] at hcast
      convert hcast using 1
    have hRZ : (repunit (2 * t + 3) (2 * a) : ℤ)
        = (repunit (2 * t + 1) (2 * b) : ℤ) := by exact_mod_cast h
    linear_combination -(t : ℤ) * hxZ + ((t : ℤ) + 1) * hyZ
      + 2 * (t : ℤ) * ((t : ℤ) + 1) * hRZ
  -- Exactly one coordinate divisible by 2t+1: V yes, U no.
  have hdvdV : (2 * (t : ℤ) + 1) ∣ ((2 * (t : ℤ) + 1) ^ b) := by
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [pow_succ]
    exact ⟨(2 * (t : ℤ) + 1) ^ b', by ring⟩
  have hndvdU : ¬ (2 * (t : ℤ) + 1) ∣ ((2 * (t : ℤ) + 3) ^ a) := by
    intro hd
    -- Descend to ℕ: 2t+1 ∣ (2t+3)^a, but gcd(2t+1, 2t+3) = 1.
    have hdN : (2 * t + 1) ∣ (2 * t + 3) ^ a := by
      have e1 : ((2 * t + 1 : ℕ) : ℤ) = 2 * (t : ℤ) + 1 := by push_cast; ring
      have e2 : ((2 * (t : ℤ) + 3) ^ a) = (((2 * t + 3) ^ a : ℕ) : ℤ) := by
        push_cast
        ring
      rw [← e1, e2] at hd
      exact_mod_cast hd
    have hcop : Nat.Coprime (2 * t + 1) (2 * t + 3) := by
      have e : 2 * t + 3 = (2 * t + 1) + 2 := by ring
      rw [e, Nat.coprime_self_add_right]
      exact Nat.coprime_two_right.mpr ⟨t, by ring⟩
    have hcopPow : Nat.Coprime (2 * t + 1) ((2 * t + 3) ^ a) :=
      hcop.pow_right a
    have h1 : 2 * t + 1 = 1 :=
      Nat.eq_one_of_dvd_coprimes hcopPow (dvd_refl _) hdN
    omega
  exact pell_no_exactly_one_dvd htZ _ _ hUpos hVpos hpell (Or.inr ⟨hndvdU, hdvdV⟩)


end GoormaghtighGapTwo


private theorem repunit_strictMono_base {x y k : ℕ} (hk : 2 ≤ k) (hxy : x < y) :
    Goormaghtigh.repunit x k < Goormaghtigh.repunit y k := by
  unfold Goormaghtigh.repunit
  apply Finset.sum_lt_sum
  · intro i _
    exact Nat.pow_le_pow_left hxy.le i
  · exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hxy⟩

private theorem repunit_mono_digits {y m n : ℕ} (hmn : m ≤ n) :
    Goormaghtigh.repunit y m ≤ Goormaghtigh.repunit y n := by
  unfold Goormaghtigh.repunit
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

private theorem repunit_geom {y n : ℕ} (hy : 2 ≤ y) :
    (y - 1) * Goormaghtigh.repunit y n + 1 = y ^ n := by
  induction n with
  | zero => simp [Goormaghtigh.repunit]
  | succ k ih =>
    unfold Goormaghtigh.repunit at ih ⊢
    rw [Finset.sum_range_succ, mul_add]
    have h1 : (y - 1) * y ^ k + y ^ k = y ^ (k + 1) := by
      have : (y - 1) * y ^ k + 1 * y ^ k = ((y - 1) + 1) * y ^ k := (add_mul _ _ _).symm
      rw [one_mul, Nat.sub_add_cancel (by omega)] at this
      rw [pow_succ']
      exact this
    omega

private theorem repunit_sub_one_eq_mul {y n : ℕ} (hn : 1 ≤ n) :
    Goormaghtigh.repunit y n = 1 + y * Goormaghtigh.repunit y (n - 1) := by
  cases n with
  | zero => omega
  | succ k =>
    unfold Goormaghtigh.repunit
    rw [Nat.add_sub_cancel, Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, pow_succ']
    omega

private theorem repunit_coprime_base {y n : ℕ} (hn : 1 ≤ n) :
    (Goormaghtigh.repunit y n).Coprime y := by
  rw [repunit_sub_one_eq_mul hn]
  refine Nat.coprime_of_dvd' fun p hp hpr hpy => ?_
  have h1 : p ∣ 1 := by
    have := Nat.dvd_sub hpr (dvd_mul_of_dvd_left hpy (Goormaghtigh.repunit y (n - 1)))
    rwa [Nat.add_sub_cancel] at this
  have hle := Nat.le_of_dvd (by decide) h1
  have hge := hp.two_le
  omega

private theorem repunit_gt_pow_pred {y n : ℕ} (hn : 2 ≤ n) :
    y ^ (n - 1) < Goormaghtigh.repunit y n := by
  unfold Goormaghtigh.repunit
  have h1 : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp)]
  have hpos : 0 < ∑ i ∈ Finset.range (n - 1), y ^ i := by
    apply Finset.sum_pos' (fun i _ => Nat.zero_le _)
    exact ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  omega

private theorem repunit_lt_pow {y n : ℕ} (hy : 2 ≤ y) :
    Goormaghtigh.repunit y n < y ^ n := by
  have hg := repunit_geom (n := n) hy
  have h1 : 1 ≤ y - 1 := by omega
  have h2 : Goormaghtigh.repunit y n ≤ (y - 1) * Goormaghtigh.repunit y n := Nat.le_mul_of_pos_left _ h1
  omega

private theorem repunit_mod_two_of_even_base {y n : ℕ} (hy : Even y) (hn : 1 ≤ n) :
    Goormaghtigh.repunit y n % 2 = 1 := by
  rw [repunit_sub_one_eq_mul hn]
  obtain ⟨k, rfl⟩ := hy
  have h : 1 + (k + k) * Goormaghtigh.repunit (k + k) (n - 1) = 1 + 2 * (k * Goormaghtigh.repunit (k + k) (n - 1)) := by ring
  rw [h]
  omega

private theorem repunit_mod_two_of_odd_base {y n : ℕ} (hy : Odd y) :
    Goormaghtigh.repunit y n % 2 = n % 2 := by
  induction n with
  | zero => simp [Goormaghtigh.repunit]
  | succ k ih =>
    unfold Goormaghtigh.repunit at ih ⊢
    rw [Finset.sum_range_succ]
    have hpow : (y ^ k) % 2 = 1 := by
      have : Odd (y ^ k) := hy.pow
      exact Nat.odd_iff.mp this
    omega

private theorem add_one_dvd_repunit_even {y k : ℕ} :
    (y + 1) ∣ Goormaghtigh.repunit y (2 * k) := by
  induction k with
  | zero => simp [Goormaghtigh.repunit]
  | succ m ih =>
    unfold Goormaghtigh.repunit at ih ⊢
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : y ^ (2 * m) + y ^ (2 * m + 1) = (y + 1) * y ^ (2 * m) := by
      rw [pow_succ]; ring
    rw [add_assoc, hpair]
    exact dvd_add ih (dvd_mul_right (y + 1) (y ^ (2 * m)))

/-- Even-repunit branch, strengthened: the fencepost lengths `m = 2*n - 1`
    and the gap-two bases `y = x + 2` are discharged in `main`. -/
def H1 : Prop :=
  ∀ x y m n : ℕ, 3 ≤ x → x < y → Odd x → Odd y →
    4 ≤ n → n < m → 6 ≤ m → Even m → Even n →
    (x + 1) ∣ Goormaghtigh.repunit x m → (y + 1) ∣ Goormaghtigh.repunit y n →
    (y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1) →
    Goormaghtigh.repunit x m = Goormaghtigh.repunit y n →
    m ≠ 2 * n - 1 → y ≠ x + 2 →
    False

/-- Odd-repunit Mersenne branch, strengthened by `m ≠ 2*n - 1`. -/
def H2 : Prop :=
  ∀ y m n : ℕ, 3 ≤ y → 4 ≤ n → n < m →
    (Odd y → Odd n) →
    (y - 1) * (2 ^ m - 1) = y ^ n - 1 →
    2 ^ m - 1 = Goormaghtigh.repunit y n →
    m ≠ 2 * n - 1 →
    False

/-- General odd-repunit branch, strengthened: fencepost lengths and the
    gap-two even-even pattern are discharged in `main`. -/
def H3 : Prop :=
  ∀ x y m n : ℕ, 3 ≤ x → x < y → 4 ≤ n → n < m →
    (Odd x → Odd m) → (Odd y → Odd n) →
    (Goormaghtigh.repunit x m).Coprime (x * y) →
    x ^ (m - 1) < y ^ n → y ^ (n - 1) < x ^ m →
    (y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1) →
    Goormaghtigh.repunit x m = Goormaghtigh.repunit y n →
    m ≠ 2 * n - 1 →
    ¬ (y = x + 2 ∧ Even m ∧ Even n ∧ Odd x) →
    False

theorem gap_two_dispatch {x y m n : ℕ} (hx3 : 3 ≤ x) (hyx : y = x + 2)
    (hm : Even m) (hn : Even n) (hxodd : Odd x) (hm4 : 4 ≤ m) (hn4 : 4 ≤ n)
    (heq : Goormaghtigh.repunit x m = Goormaghtigh.repunit y n) : False := by
  obtain ⟨t, ht⟩ := hxodd
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  have ht1 : 1 ≤ t := by omega
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hne := GoormaghtighGapTwo.gap_two_even_even (t := t) (a := b) (b := a)
    ht1 hb1 ha1
  apply hne
  have e1 : GoormaghtighGapTwo.repunit (2 * t + 3) (2 * b)
      = Goormaghtigh.repunit y n := by
    congr 1 <;> omega
  have e2 : GoormaghtighGapTwo.repunit (2 * t + 1) (2 * a)
      = Goormaghtigh.repunit x m := by
    congr 1 <;> omega
  rw [e1, e2]
  exact heq.symm

theorem main_ordered (hEven : H1) (hBase2 : H2) (hOddGen : H3)
    {x y m n : ℕ} (hx : 2 ≤ x) (hxy : x < y) (hm : 4 ≤ m) (hn : 4 ≤ n)
    (heq : Goormaghtigh.repunit x m = Goormaghtigh.repunit y n) : False := by
  have hy : 3 ≤ y := by omega
  have hnm : n < m := by
    by_contra hge
    have hmn : m ≤ n := by omega
    have h1 : Goormaghtigh.repunit x m < Goormaghtigh.repunit y m :=
      repunit_strictMono_base (by omega) hxy
    have h2 : Goormaghtigh.repunit y m ≤ Goormaghtigh.repunit y n :=
      repunit_mono_digits hmn
    omega
  have hfence : m ≠ 2 * n - 1 := by
    intro hfm
    have hne := GoormaghtighFencepost.fencepost_n (n := n) (x := x) (y := y)
      hn hx (by omega)
    apply hne
    have e1 : GoormaghtighFencepost.repunit y n = Goormaghtigh.repunit y n := rfl
    have e2 : GoormaghtighFencepost.repunit x (2 * n - 1)
        = Goormaghtigh.repunit x m := by subst hfm; rfl
    rw [e1, e2, heq]
  have hgx := repunit_geom (n := m) hx
  have hgy := repunit_geom (n := n) (by omega : 2 ≤ y)
  have hgeom : (y - 1) * (x ^ m - 1) = (x - 1) * (y ^ n - 1) := by
    have hxm : 1 ≤ x ^ m := one_le_pow₀ (by omega)
    have hyn : 1 ≤ y ^ n := one_le_pow₀ (by omega)
    have h1 : (y - 1) * ((x - 1) * Goormaghtigh.repunit x m)
        = (x - 1) * ((y - 1) * Goormaghtigh.repunit y n) := by
      rw [heq]; ring
    have h2 : (x - 1) * Goormaghtigh.repunit x m = x ^ m - 1 := by omega
    have h3 : (y - 1) * Goormaghtigh.repunit y n = y ^ n - 1 := by omega
    rwa [h2, h3] at h1
  have hcop : (Goormaghtigh.repunit x m).Coprime (x * y) :=
    (repunit_coprime_base (by omega : 1 ≤ m)).mul_right
      (heq ▸ repunit_coprime_base (by omega : 1 ≤ n))
  have hxm_lt : x ^ (m - 1) < y ^ n :=
    lt_trans (repunit_gt_pow_pred (by omega)) (heq ▸ repunit_lt_pow (by omega))
  have hyn_lt : y ^ (n - 1) < x ^ m :=
    lt_trans (repunit_gt_pow_pred (by omega)) (heq.symm ▸ repunit_lt_pow hx)
  by_cases hpar : Goormaghtigh.repunit x m % 2 = 0
  · have hx_odd : Odd x := by
      rcases Nat.even_or_odd x with hex | hox
      · exfalso; have := repunit_mod_two_of_even_base hex (by omega : 1 ≤ m); omega
      · exact hox
    have hy_odd : Odd y := by
      rcases Nat.even_or_odd y with hey | hoy
      · exfalso; have := repunit_mod_two_of_even_base hey (by omega : 1 ≤ n); omega
      · exact hoy
    have hm_even : Even m := by
      have := repunit_mod_two_of_odd_base (n := m) hx_odd
      exact Nat.even_iff.mpr (by omega)
    have hn_even : Even n := by
      have := repunit_mod_two_of_odd_base (n := n) hy_odd
      exact Nat.even_iff.mpr (by omega)
    have hx3 : 3 ≤ x := by obtain ⟨k, rfl⟩ := hx_odd; omega
    have hm6 : 6 ≤ m := by
      obtain ⟨k, rfl⟩ := hm_even; obtain ⟨j, rfl⟩ := hn_even; omega
    have hdx : (x + 1) ∣ Goormaghtigh.repunit x m := by
      obtain ⟨k, rfl⟩ := hm_even; rw [← two_mul]; exact add_one_dvd_repunit_even
    have hdy : (y + 1) ∣ Goormaghtigh.repunit y n := by
      obtain ⟨k, rfl⟩ := hn_even; rw [← two_mul]; exact add_one_dvd_repunit_even
    by_cases hgap : y = x + 2
    · exact gap_two_dispatch hx3 hgap hm_even hn_even hx_odd hm hn heq
    · exact hEven x y m n hx3 hxy hx_odd hy_odd hn hnm hm6 hm_even hn_even
        hdx hdy hgeom heq hfence hgap
  · have hpar1 : Goormaghtigh.repunit x m % 2 = 1 := by omega
    have hox_imp : Odd x → Odd m := fun hox => by
      have := repunit_mod_two_of_odd_base (n := m) hox
      exact Nat.odd_iff.mpr (by omega)
    have hoy_imp : Odd y → Odd n := fun hoy => by
      have := repunit_mod_two_of_odd_base (n := n) hoy
      exact Nat.odd_iff.mpr (by omega)
    by_cases hx2 : x = 2
    · subst hx2
      have h2m : Goormaghtigh.repunit 2 m = 2 ^ m - 1 := by omega
      have hgeom2 : (y - 1) * (2 ^ m - 1) = y ^ n - 1 := by simpa using hgeom
      exact hBase2 y m n hy hn hnm hoy_imp hgeom2 (h2m ▸ heq) hfence
    · by_cases hpat : y = x + 2 ∧ Even m ∧ Even n ∧ Odd x
      · exact gap_two_dispatch (by omega) hpat.1 hpat.2.1 hpat.2.2.1
          hpat.2.2.2 hm hn heq
      · exact hOddGen x y m n (by omega) hxy hn hnm hox_imp hoy_imp hcop
          hxm_lt hyn_lt hgeom heq hfence hpat

theorem main : H1 → H2 → H3 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1.H3 := by
  intro hEven hBase2 hOddGen x y m n hx hy hxy hm hn heq
  exfalso
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact main_ordered hEven hBase2 hOddGen hx hlt hm hn heq
  · exact main_ordered hEven hBase2 hOddGen hy hgt hn hm heq.symm

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4
