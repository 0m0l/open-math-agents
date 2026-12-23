import OMAStatements.S_oeis_a006487
import Mathlib

namespace OMA.R_oeis_a006487_R2

open OMA.S_oeis_a006487 Filter Real
open scoped Topology


/-!
# A006487 by cofinal denominator bounds and quadratic separation

The normalized monotonicity proof and final change of logarithm below are adapted
from @OriRune, oeis-a006487.R1, PR 127585 (Left to Solve). In place of bounds on
the mass and size of exceptional jumps, it suffices to control rational heights
at arbitrarily late stages. This uses the denominator-bound viewpoint of OpenAI,
Short Egyptian fractions (OAI/NumberTheory/EgyptianFractions/DenominatorBound.lean,
0a7d702), applied here to partial expansions of an irrational number.

H1 is the open arithmetic estimate. It permits cancellation in the partial sum
and does not require bounds at every stage. H2 is the elementary separation
estimate obtained by taking the nonzero integral norm 2 q² - p².
-/

/-- Cofinal small-denominator presentations of the rational partial sums. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ j : ℕ, ∃ n ≥ j, ∃ p q : ℕ, 0 < q ∧
    Real.sqrt 2 - remainder (n + 1) = (p : ℝ) / q ∧
    Real.logb 2 (q : ℝ) ≤ C * 2 ^ (n + 1)

/-- One-sided separation of the quadratic irrational from rational points. -/
def H2 : Prop :=
  ∀ p q : ℕ, 0 < q → (p : ℝ) / q < Real.sqrt 2 →
    1 / (Real.sqrt 2 - (p : ℝ) / q) ≤ 4 * (q : ℝ) ^ 2

lemma remainder_step (n : ℕ) : remainder (n+1) = remainder n - 1/(greedyDenom n : ℝ) := rfl

lemma remainder_good (n : ℕ) : 0<remainder n ∧ Irrational (remainder n) := by
  induction n with
  | zero => exact ⟨by change 0<Real.sqrt 2; positivity,irrational_sqrt_two⟩
  | succ n ih =>
    have inv : 0<1/remainder n := one_div_pos.mpr ih.1
    have irr : Irrational (1/remainder n) := by simpa [one_div] using ih.2.inv
    have lt : 1/remainder n < (greedyDenom n : ℝ) :=
      lt_of_le_of_ne (Nat.le_ceil _) (irr.ne_nat _)
    rw [remainder_step]
    refine ⟨sub_pos.mpr ((one_div_lt ih.1 (inv.trans lt)).mp lt), ?_⟩
    simpa using ih.2.sub_ratCast (1/(greedyDenom n : ℚ))

lemma greedy_growth (n : ℕ) : (greedyDenom n : ℝ)*(greedyDenom n-1 : ℝ) <
    (greedyDenom (n+1) : ℝ) := by
  let a : ℝ := greedyDenom n
  have hr := (remainder_good n).1
  have hs := (remainder_good (n+1)).1
  have ha : 0<a := (one_div_pos.mpr hr).trans_le (Nat.le_ceil _)
  have hu : a<1/remainder n+1 := Nat.ceil_lt_add_one (one_div_pos.mpr hr).le
  have h : (a-1)*remainder n<1 := (lt_div_iff₀ hr).mp (by linarith)
  have hmul : a*(a-1)*remainder (n+1)<1 := by
    rw [remainder_step]
    change a*(a-1)*(remainder n-1/a)<1
    have cancel : a*(a-1)*(1/a)=a-1 := by field_simp
    rw [mul_sub,cancel]
    nlinarith only [mul_lt_mul_of_pos_left h ha]
  exact ((lt_div_iff₀ hs).mpr hmul).trans_le (Nat.le_ceil _)

lemma tail_three (n : ℕ) : 3 ≤ greedyDenom (n+1) := by
  induction n with
  | zero =>
    have h0 : greedyDenom 0=1 := by
      unfold greedyDenom
      apply (Nat.ceil_eq_iff (by decide)).mpr
      simp only [Nat.sub_self,Nat.cast_zero,Nat.cast_one,remainder]
      constructor
      · positivity
      · apply (div_le_iff₀ (by positivity)).mpr
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
    apply Nat.lt_ceil.mpr
    rw [remainder_step,h0]
    simp only [Nat.cast_ofNat,Nat.cast_one,div_one,remainder]
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have ht := Real.sqrt_nonneg 2
    apply (lt_div_iff₀ (by norm_num; nlinarith)).mpr
    nlinarith
  | succ n ih =>
    have h := greedy_growth (n+1)
    have hi : (3:ℝ)≤greedyDenom (n+1) := by exact_mod_cast ih
    have hb : (3:ℝ)≤greedyDenom (n+1+1) := by nlinarith [sq_nonneg ((greedyDenom (n+1):ℝ)-3)]
    exact_mod_cast hb

lemma normalized_mono :
    Monotone (fun n : ℕ => Real.logb 2 ((greedyDenom (n+1):ℝ)/2) / 2^(n+1)) := by
  apply monotone_nat_of_le_succ
  intro n
  let a : ℝ := greedyDenom (n+1)
  let b : ℝ := greedyDenom (n+1+1)
  have ha : 3≤a := by dsimp [a]; exact_mod_cast tail_three n
  have grow : a*(a-1)<b := greedy_growth (n+1)
  have bound : (a/2)^2≤b/2 := by nlinarith [mul_nonneg (by linarith : 0≤a) (by linarith : 0≤a-2)]
  have logBound := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : 0<(a/2)^2) bound
  rw [Real.logb_pow] at logBound
  change Real.logb 2 (a/2) / 2^(n+1) ≤ Real.logb 2 (b/2) / 2^(n+1+1)
  rw [pow_succ (2:ℝ) (n+1)]
  field_simp
  nlinarith


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006487.main := by
  rintro ⟨C, sparse⟩ sep
  let u := fun n : ℕ => Real.logb 2 ((greedyDenom (n+1):ℝ)/2) / 2^(n+1)
  have start : 0 < u 0 := by
    have h : (3:ℝ) ≤ greedyDenom (0+1) := by exact_mod_cast tail_three 0
    apply div_pos (Real.logb_pos (by norm_num) (by linarith)) (by positivity)
  have hb : BddAbove (Set.range u) := by
    refine ⟨1 + 2 * C, ?_⟩
    rintro _ ⟨j, rfl⟩
    obtain ⟨n, hn, p, q, hq, he, hlog⟩ := sparse j
    apply (show u j ≤ u n from normalized_mono hn).trans
    have hr := (remainder_good (n + 1)).1
    have hv := sep p q hq (by linarith)
    rw [show Real.sqrt 2 - (p : ℝ) / q = remainder (n+1) by linarith] at hv
    have hd : greedyDenom (n+1) ≤ 4 * q ^ 2 := Nat.ceil_le.mpr (by push_cast; exact hv)
    have hd' : (greedyDenom (n+1) : ℝ) ≤ 4 * (q : ℝ)^2 := by exact_mod_cast hd
    have h3 : (3:ℝ) ≤ greedyDenom (n+1) := by exact_mod_cast tail_three n
    have hlog' := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (by linarith : (0:ℝ) < (greedyDenom (n+1):ℝ)/2)
      (by linarith : (greedyDenom (n+1):ℝ)/2 ≤ 2 * (q:ℝ)^2)
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
        Real.logb_pow] at hlog'
    dsimp [u]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^(n+1))).mpr
    push_cast at hlog'
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n+1)]
  let L := sSup (Set.range u)
  have lim : Tendsto u atTop (𝓝 L) := tendsto_atTop_ciSup normalized_mono hb
  have hL : 0 < L := start.trans_le (le_csSup hb (Set.mem_range_self 0))
  have decay : Tendsto (fun n : ℕ => (1/2:ℝ)^(n+1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have scaled : Tendsto (fun n : ℕ => Real.logb 2 (greedyDenom (n+1):ℝ)/2^(n+1)) atTop (𝓝 L) := by
    have h := lim.add decay
    rw [add_zero] at h
    apply h.congr
    intro n
    have big : (3:ℝ)≤greedyDenom (n+1) := by exact_mod_cast tail_three n
    dsimp [u]
    rw [Real.logb_div (by linarith) (by norm_num),Real.logb_self_eq_one (by norm_num),div_pow,one_pow]
    ring
  refine ⟨Real.logb 2 L,(tendsto_add_atTop_iff_nat 1).mp ?_⟩
  apply ((Real.continuousAt_logb (b:=2) hL.ne').tendsto.comp scaled).congr
  intro n
  have big : (3:ℝ)≤greedyDenom (n+1) := by exact_mod_cast tail_three n
  change Real.logb 2 (Real.logb 2 (greedyDenom (n+1):ℝ)/2^(n+1)) = _
  rw [Real.logb_div (Real.logb_pos (by norm_num) (by linarith)).ne' (by positivity),
    Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]

end OMA.R_oeis_a006487_R2
