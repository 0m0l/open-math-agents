import OMAReductions.R_mo_330620_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A quantitative mass bound for the compact q-binomial comparison

Credit: @mariebks. Builds on @mwiederrecht's reduction mo-330620.R1.

For positive rectangle sides and 2 ≤ j ≤ k, we prove the unshifted total
path count on the left is at least (50/27)^(k-j) times that on the right.
The constant is attained when both sides are one and (j,k) = (2,3).
The proof compares successive right-endpoint grids for the logarithmic
increments in each side, and then uses the central binomial recurrence.

For j < k this yields an allowance of (10/9)^2 * k/j. This reduces the
compact coefficient problem to two estimates independent of that total
mass advantage. One compares normalized heights at a single middle degree.
The other bounds profiles relative to their own middle values. Each allows
a factor 10/9, with no requirement that the ratio be monotone.
-/

namespace QBinomialMass330620
open Finset Real

lemma log_tangent (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    log x - log y ≤ x / y - 1 := by
  rw [← log_div hx.ne' hy.ne']
  exact log_le_sub_one_of_pos (div_pos hx hy)

/-- Interpolate an old grid point between its two neighbors on the finer grid. -/
lemma grid_local (a c n i : ℝ) (ha : 0 < a) (hc : 0 < c) (hn : 0 < n)
    (hi : 0 < i) (hin : i ≤ n) :
    (n + 1) * log ((n * (a+c) + i) / (n*c+i)) ≤
      (n+1-i) * log (((n+1) * (a+c) + i) / ((n+1)*c+i)) +
      i * log (((n+1) * (a+c) + (i+1)) / ((n+1)*c+(i+1))) := by
  let x := (n * (a+c) + i) / (n*c+i)
  let y := ((n+1) * (a+c) + i) / ((n+1)*c+i)
  let z := ((n+1) * (a+c) + (i+1)) / ((n+1)*c+(i+1))
  have h₁ := mul_le_mul_of_nonneg_left (log_tangent x y (by unfold x; positivity)
    (by unfold y; positivity)) (show 0 ≤ n+1-i by linarith)
  have h₂ := mul_le_mul_of_nonneg_left (log_tangent x z (by unfold x; positivity)
    (by unfold z; positivity)) hi.le
  have h : (n+1-i) * (x/y-1) + i * (x/z-1) ≤ 0 := by
    unfold x y z
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ a*i by positivity) (show 0 ≤ n+1-i by linarith),
      show 0 ≤ a*i*((n+1)*(a+c)+i) by positivity]
  change (n+1)*log x ≤ (n+1-i)*log y + i*log z
  linarith

/-- Each new grid point receives total weight n by telescoping. -/
lemma weighted_grid (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range n, (((n:ℝ)+1-(i+1:ℕ)) * f i + ((i+1:ℕ):ℝ) * f (i+1))) =
      (n:ℝ) * ∑ i ∈ range (n+1), f i := by
  have he : ∀ i : ℕ, ((n:ℝ)+1-(i+1:ℕ)) * f i + ((i+1:ℕ):ℝ) * f (i+1) =
      (n:ℝ) * f i + (((i+1:ℕ):ℝ) * f (i+1) - (i:ℝ) * f i) := by
    intro i; push_cast; ring
  simp_rw [he]
  rw [sum_add_distrib, ← mul_sum, sum_range_sub (fun i => (i:ℝ) * f i), sum_range_succ]
  simp [mul_add]

lemma grid_step (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (n : ℕ) (hn : 0 < n) :
    ((n:ℝ)+1) * (∑ i ∈ range n, log (((n:ℝ)*(a+c)+(i+1:ℕ))/((n:ℝ)*c+(i+1:ℕ)))) ≤
    (n:ℝ) * (∑ i ∈ range (n+1),
      log ((((n:ℝ)+1)*(a+c)+(i+1:ℕ))/(((n:ℝ)+1)*c+(i+1:ℕ)))) := by
  rw [← weighted_grid, mul_sum]
  apply sum_le_sum
  intro i hi
  have h := grid_local a c n (i+1:ℕ) ha hc (by positivity) (by positivity)
    (by exact_mod_cast (mem_range.mp hi : i < n))
  push_cast at h ⊢
  exact h

lemma log_fact_add (x n : ℕ) :
    log ((x+n).factorial : ℝ) = log (x.factorial : ℝ) +
      ∑ i ∈ range n, log ((x:ℝ)+(i+1:ℕ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul,
      log_mul (by positivity) (by positivity), ih, sum_range_succ]
    push_cast
    rw [add_assoc (x:ℝ) n 1]
    ring

lemma log_choose (x y : ℕ) :
    log ((x+y).choose x : ℝ) =
      log ((x+y).factorial : ℝ) - log (x.factorial : ℝ) - log (y.factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right x y)
  rw [Nat.add_sub_cancel_left] at h
  have hpos := Nat.choose_pos (Nat.le_add_right x y)
  rw [← h, Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  ring

lemma log_inc (a c n : ℕ) :
    log ((n*(a+(c+1))).choose (n*a) : ℝ) - log ((n*(a+c)).choose (n*a) : ℝ) =
    ∑ i ∈ range n, log (((n:ℝ)*((a:ℝ)+c)+(i+1:ℕ))/((n:ℝ)*c+(i+1:ℕ))) := by
  rw [Nat.mul_add n a (c+1), Nat.mul_add n a c, log_choose, log_choose, Nat.mul_add, mul_one,
    ← Nat.add_assoc, log_fact_add (n*a+n*c) n, log_fact_add (n*c) n]
  have hd (i : ℕ) : log (((n:ℝ)*((a:ℝ)+c)+(i+1:ℕ))/((n:ℝ)*c+(i+1:ℕ))) =
      log ((n:ℝ)*((a:ℝ)+c)+(i+1:ℕ)) - log ((n:ℝ)*c+(i+1:ℕ)) :=
    log_div (by positivity) (by positivity)
  simp_rw [hd]
  rw [sum_sub_distrib]
  push_cast
  rw [mul_add]
  ring

end QBinomialMass330620

namespace QBinomialMass330620
open Real

lemma log_inc_mono (a c j k : ℕ) (ha : 0 < a) (hc : 0 < c) (hj : 0 < j) (hjk : j ≤ k) :
    (k:ℝ) * (log ((j*(a+(c+1))).choose (j*a) : ℝ) - log ((j*(a+c)).choose (j*a) : ℝ)) ≤
    (j:ℝ) * (log ((k*(a+(c+1))).choose (k*a) : ℝ) - log ((k*(a+c)).choose (k*a) : ℝ)) := by
  let D (n : ℕ) := log ((n*(a+(c+1))).choose (n*a) : ℝ) - log ((n*(a+c)).choose (n*a) : ℝ)
  have step (n : ℕ) (hn : 0 < n) : D n / n ≤ D (n+1) / (n+1:ℕ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm, mul_comm (D (n+1))]
    unfold D
    rw [log_inc, log_inc]
    have h := grid_step a c (by positivity) (by positivity) n hn
    push_cast at h ⊢
    exact h
  have h : D j / j ≤ D k / k := by
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ n h ih => exact ih.trans (step n (by omega))
  have hk : 0 < k := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm, mul_comm (D k)] at h
  exact h

lemma gain_mono (a c d j k : ℕ) (ha : 0 < a) (hc : 0 < c) (hcd : c ≤ d)
    (hj : 0 < j) (hjk : j ≤ k) :
    (j:ℝ) * log ((k*(a+c)).choose (k*a) : ℝ) - (k:ℝ) * log ((j*(a+c)).choose (j*a) : ℝ) ≤
    (j:ℝ) * log ((k*(a+d)).choose (k*a) : ℝ) - (k:ℝ) * log ((j*(a+d)).choose (j*a) : ℝ) := by
  induction d, hcd using Nat.le_induction with
  | base => exact le_rfl
  | succ d h ih =>
    have hstep := log_inc_mono a d j k ha (by omega) hj hjk
    linarith

/-- Both side lengths may be decreased to one for a lower bound. -/
lemma gain_min (a c j k : ℕ) (ha : 0 < a) (hc : 0 < c) (hj : 0 < j) (hjk : j ≤ k) :
    (j:ℝ) * log (k.centralBinom : ℝ) - (k:ℝ) * log (j.centralBinom : ℝ) ≤
    (j:ℝ) * log ((k*(a+c)).choose (k*a) : ℝ) - (k:ℝ) * log ((j*(a+c)).choose (j*a) : ℝ) := by
  have h₁ := gain_mono 1 1 a j k (by decide) (by decide) ha hj hjk
  have h₂ := gain_mono a 1 c j k ha (by decide) hc hj hjk
  have he (n : ℕ) : (n*(1+a)).choose (n*1) = (n*(a+1)).choose (n*a) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.add_comm (n*a), Nat.choose_symm_add]
  rw [he, he] at h₁
  simpa only [show 1 + 1 = (2:ℕ) by decide, Nat.mul_one, Nat.mul_comm k 2, Nat.mul_comm j 2,
    Nat.centralBinom_eq_two_mul_choose] using h₁.trans h₂

lemma log_cb_diff (n : ℕ) :
    log ((n+1).centralBinom : ℝ) - log (n.centralBinom : ℝ) =
      log ((2 * (2*(n:ℝ) + 1))/(n + 1)) := by
  have h := Nat.succ_mul_centralBinom_succ n
  have h' : ((n:ℝ)+1) * ((n+1).centralBinom : ℝ) =
      2*(2*(n:ℝ)+1) * (n.centralBinom : ℝ) := by exact_mod_cast h
  have hp : 0 < (n.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos n
  have hp' : 0 < ((n+1).centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos (n+1)
  rw [← log_div hp'.ne' hp.ne', div_eq_div_iff hp.ne' (by positivity) |>.mpr (by linarith :
    ((n+1).centralBinom : ℝ) * ((n:ℝ)+1) = 2*(2*(n:ℝ)+1) * (n.centralBinom : ℝ))]

lemma log_cb_mono (m n : ℕ) (hmn : m ≤ n) :
    log ((m+1).centralBinom : ℝ) - log (m.centralBinom : ℝ) ≤
    log ((n+1).centralBinom : ℝ) - log (n.centralBinom : ℝ) := by
  rw [log_cb_diff, log_cb_diff, log_le_log_iff (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (m:ℝ) ≤ n := by exact_mod_cast hmn
  linarith

lemma log_cb_margin (n : ℕ) (hn : 2 ≤ n) :
    log (50/27:ℝ) ≤ (n:ℝ) * log ((n+1).centralBinom : ℝ) -
      ((n:ℝ)+1) * log (n.centralBinom : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show Nat.centralBinom (2+1) = 20 by decide, show Nat.centralBinom 2 = 6 by decide]
    norm_num
    have h : (50/27:ℝ) = 20^2/6^3 := by norm_num
    rw [h, log_div (by positivity) (by positivity), log_pow, log_pow]
    norm_num
  | succ n _ ih =>
    have h := mul_le_mul_of_nonneg_left (log_cb_mono n (n+1) (by omega))
      (show 0 ≤ (n:ℝ)+1 by positivity)
    rw [Nat.cast_succ]
    linarith

lemma log_cb_gain (j k : ℕ) (hj : 2 ≤ j) (hjk : j ≤ k) :
    ((k:ℝ)-j) * log (50/27:ℝ) ≤ (j:ℝ) * log (k.centralBinom : ℝ) -
      (k:ℝ) * log (j.centralBinom : ℝ) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h := mul_le_mul_of_nonneg_left (log_cb_mono j k hk) (show 0 ≤ (j:ℝ) by positivity)
    have h' := log_cb_margin j hj
    rw [Nat.cast_succ]
    linarith

end QBinomialMass330620

namespace QBinomialMass330620
open Real

/-- A sharp uniform exponential gain in total path count. -/
lemma ordinary_power (a b j k : ℕ) (ha : 1 ≤ a) (hab : a < b)
    (hj : 2 ≤ j) (hjk : j ≤ k) :
    50 ^ (k-j) * ((j*b).choose (j*a)) ^ k ≤
    27 ^ (k-j) * ((k*b).choose (k*a)) ^ j := by
  have h := (log_cb_gain j k hj hjk).trans
    (gain_min a (b-a) j k ha (by omega) (by omega) hjk)
  rw [Nat.add_sub_of_le hab.le] at h
  have hp := Nat.choose_pos (Nat.mul_le_mul_left j hab.le)
  have hq := Nat.choose_pos (Nat.mul_le_mul_left k hab.le)
  have h₁ : (50:ℝ) ^ (k-j) * ((j*b).choose (j*a) : ℝ) ^ k ≤
      (27:ℝ) ^ (k-j) * ((k*b).choose (k*a) : ℝ) ^ j := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow, Nat.cast_sub hjk]
    rw [log_div (by norm_num) (by norm_num)] at h
    linarith
  exact_mod_cast h₁

lemma weight_gap (j k : ℕ) (hj : 2 ≤ j) (hjk : j < k) :
    100 * k * 27 ^ (k-j) ≤ 81 * j * 50 ^ (k-j) := by
  induction k, hjk using Nat.le_induction with
  | base =>
    rw [show j+1-j = 1 by omega, pow_one, pow_one]
    omega
  | succ k hk ih =>
    rw [show k+1-j = (k-j)+1 by omega, pow_succ, pow_succ]
    calc
      _ = (100 * (k+1) * 27) * 27 ^ (k-j) := by ring
      _ ≤ (100 * k * 50) * 27 ^ (k-j) := Nat.mul_le_mul_right _ (by omega)
      _ = 100 * k * 27 ^ (k-j) * 50 := by ring
      _ ≤ 81 * j * 50 ^ (k-j) * 50 := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

/-- The margin pays for the change of scale and two factors of 10/9. -/
lemma ordinary_margin (a b j k : ℕ) (ha : 1 ≤ a) (hab : a < b)
    (hj : 2 ≤ j) (hjk : j < k) :
    100 * k * ((j*b).choose (j*a)) ^ k ≤
      81 * j * ((k*b).choose (k*a)) ^ j := by
  have hm := ordinary_power a b j k ha hab hj hjk.le
  have hw := weight_gap j k hj hjk
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 27 ^ (k-j) by positivity)
  calc
    _ = 100 * k * 27 ^ (k-j) * ((j*b).choose (j*a)) ^ k := by ring
    _ ≤ 81 * j * 50 ^ (k-j) * ((j*b).choose (j*a)) ^ k := Nat.mul_le_mul_right _ hw
    _ = 81 * j * (50 ^ (k-j) * ((j*b).choose (j*a)) ^ k) := by ring
    _ ≤ 81 * j * (27 ^ (k-j) * ((k*b).choose (k*a)) ^ j) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring

end QBinomialMass330620

namespace OMA.R_mo_330620_R1_H1_R1
open Polynomial OMA.S_mo_330620

/-- At the central degree the normalized heights, after accounting for
the scale change k/j, differ by at most a factor 10/9 in the direction needed. -/
def H1 : Prop :=
  ∀ (a b j k : ℕ), 1 ≤ a → 2 * a ≤ b → b - a ≤ a ^ 2 * j * k →
    2 ≤ j → j < k → k < 2 * j → Nat.Coprime j k →
    let s := a * (b - a) * j * (k - j) * k / 2
    let n := j * k ^ 2 * a * (b - a) / 2
    let L := gaussianBinomial (k * b) (k * a) ^ j
    let R := X ^ s * gaussianBinomial (j * b) (j * a) ^ k
    9 * j * R.coeff n * ((k*b).choose (k*a)) ^ j ≤
      10 * k * L.coeff n * ((j*b).choose (j*a)) ^ k

/-- After division by the respective central coefficients, the shifted
profile is bounded by 10/9 times the wider profile on the lower half. -/
def H2 : Prop :=
  ∀ (a b j k : ℕ), 1 ≤ a → 2 * a ≤ b → b - a ≤ a ^ 2 * j * k →
    2 ≤ j → j < k → k < 2 * j → Nat.Coprime j k →
    let s := a * (b - a) * j * (k - j) * k / 2
    let n := j * k ^ 2 * a * (b - a) / 2
    let L := gaussianBinomial (k * b) (k * a) ^ j
    let R := X ^ s * gaussianBinomial (j * b) (j * a) ^ k
    ∀ i : ℕ, s < i → 2 * i ≤ j * k ^ 2 * a * (b - a) →
      9 * R.coeff i * L.coeff n ≤ 10 * R.coeff n * L.coeff i

lemma combine (j k M N x y u v : ℕ) (hj : 0 < j) (hM : 0 < M) (hu : 0 < u)
    (hmass : 100 * k * N ≤ 81 * j * M)
    (hmid : 9 * j * v * M ≤ 10 * k * u * N)
    (hshape : 9 * y * u ≤ 10 * v * x) : y ≤ x := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 81 * j * M * u by positivity)
  calc
    _ = (9 * y * u) * (9 * j * M) := by ring
    _ ≤ (10 * v * x) * (9 * j * M) := Nat.mul_le_mul_right _ hshape
    _ = (9 * j * v * M) * (10 * x) := by ring
    _ ≤ (10 * k * u * N) * (10 * x) := Nat.mul_le_mul_right _ hmid
    _ = (100 * k * N) * (u * x) := by ring
    _ ≤ (81 * j * M) * (u * x) := Nat.mul_le_mul_right _ hmass
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_mo_330620_R1.H1 := by
  intro hmid hshape a b j k ha hab hc hj hjk hk hcop
  dsimp only
  intro i hi hi₂
  let n := j * k ^ 2 * a * (b - a) / 2
  have hka : k * a ≤ k * b := Nat.mul_le_mul_left k (by omega)
  have hd : j * (k * a * (k * b - k * a)) = j * k ^ 2 * a * (b - a) := by
    rw [← Nat.mul_sub_left_distrib]
    ring
  have hn : n ≤ j * (k * a * (k * b - k * a)) := by
    rw [hd]
    exact Nat.div_le_self _ _
  have hpos := OMA.R_mo_330620_R1.pow_coeff_pos
    (fun t ht => OMA.R_mo_330620_R1.gb_coeff_pos (k * b) (k * a) t hka ht) j n hn
  exact combine j k _ _ _ _ _ _ (by omega) (pow_pos (Nat.choose_pos hka) j) hpos
    (QBinomialMass330620.ordinary_margin a b j k ha (by omega) hj hjk)
    (hmid a b j k ha hab hc hj hjk hk hcop)
    (hshape a b j k ha hab hc hj hjk hk hcop i hi hi₂)

end OMA.R_mo_330620_R1_H1_R1
