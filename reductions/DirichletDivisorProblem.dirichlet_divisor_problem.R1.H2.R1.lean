import OMAReductions.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1
import Mathlib

/-!
Sample in the variable y = √x, so the cutoff stays fixed on [N,N+1).
The derivative cost of each weighted frequency is at most 4π d(n).
A grid of N² points therefore has bounded interpolation error even
using only d(n) ≤ n. For each quadrature it suffices to bound arbitrarily
high discrete moments with a fixed one-power loss over the grid size.
-/

namespace OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H2_R1

open Finset Filter Real Asymptotics

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ N : ℕ in atTop,
    (∑ j ∈ range (N^2),
      |∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
        cos (4 * π * √(n : ℝ) * (N + (j : ℝ) / (N : ℝ)^2))| ^ (2*k)) ≤ (N : ℝ)^3

def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ N : ℕ in atTop,
    (∑ j ∈ range (N^2),
      |∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
        sin (4 * π * √(n : ℝ) * (N + (j : ℝ) / (N : ℝ)^2))| ^ (2*k)) ≤ (N : ℝ)^3

lemma grid {N : ℕ} (hN : 0 < N) {y : ℝ} (hl : N ≤ y) (hu : y < N + 1) :
    ∃ j ∈ range (N^2), |y - (N + (j : ℝ) / (N : ℝ)^2)| ≤ 1 / (N : ℝ)^2 := by
  have hp : 0 < (N : ℝ)^2 := by positivity
  let j := ⌊(y - N) * (N : ℝ)^2⌋₊
  have hj : (j : ℝ) ≤ (y - N) * (N : ℝ)^2 :=
    Nat.floor_le (mul_nonneg (sub_nonneg.mpr hl) hp.le)
  have hlt : (j : ℝ) < (N : ℝ)^2 := by
    exact hj.trans_lt (mul_lt_of_lt_one_left hp (by linarith))
  refine ⟨j, mem_range.mpr (by exact_mod_cast hlt), ?_⟩
  rw [← sub_sub, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr hj)),
    sub_le_iff_le_add, ← add_div, le_div_iff₀ hp, add_comm (1 : ℝ)]
  exact le_of_lt (Nat.lt_floor_add_one _)

lemma entry_error {N n : ℕ} (hn : n ∈ Icc 1 N) {y z : ℝ}
    (hy : |y - z| ≤ 1 / (N : ℝ)^2) :
    let a := (n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)
    let w := 4 * π * √(n : ℝ)
    |a * cos (w * y - π / 4) - a * cos (w * z - π / 4)| ≤
      4 * π * N * (1 / (N : ℝ)^2) := by
  intro a w
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
  have hw : a * w ≤ 4 * π * N := by
    have hs : √(n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [sqrt_eq_rpow]
      exact rpow_le_rpow_of_exponent_le h1 (by norm_num)
    have hc : (n.divisors.card : ℝ) ≤ N := by
      exact_mod_cast (Nat.card_divisors_le_self n).trans (mem_Icc.mp hn).2
    calc
      a * w = 4 * π * (a * √(n : ℝ)) := by dsimp [w]; ring
      _ ≤ 4 * π * (a * (n : ℝ) ^ ((3 : ℝ) / 4)) := by
        have ha : 0 ≤ a := by unfold a; positivity
        gcongr
      _ ≤ 4 * π * N := by
        unfold a
        rw [div_mul_cancel₀ _ (by positivity)]
        gcongr
  have ha : 0 ≤ a := by unfold a; positivity
  have hw0 : 0 ≤ w := by unfold w; positivity
  rw [← mul_sub, abs_mul, abs_of_nonneg ha]
  refine (mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le _ _) ha).trans ?_
  rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg hw0, ← mul_assoc]
  exact mul_le_mul hw hy (abs_nonneg _) (by positivity)

lemma moment_bound {N k j : ℕ} {ε x : ℝ} (hx : 1 ≤ x) (hn : (N : ℝ) ≤ x)
    (hk : 0 < k) (he : 3 ≤ ε * ((2*k : ℕ) : ℝ)) (hj : j ∈ range (N^2))
    (f : ℕ → ℝ) (h : (∑ i ∈ range (N^2), |f i| ^ (2*k)) ≤ (N : ℝ)^3) :
    |f j| ≤ x ^ ε := by
  have hx0 := zero_le_one.trans hx
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (show 2*k ≠ 0 by omega)).mp
  calc
    _ ≤ (∑ i ∈ range (N^2), |f i| ^ (2*k)) :=
      single_le_sum (f := fun i => |f i| ^ (2*k)) (fun _ _ => by positivity) hj
    _ ≤ (N : ℝ)^3 := h
    _ ≤ x^3 := by gcongr
    _ = x ^ (3 : ℝ) := by norm_cast
    _ ≤ x ^ (ε * ((2*k : ℕ) : ℝ)) := rpow_le_rpow_of_exponent_le hx he
    _ = _ := rpow_mul_natCast hx0 _ _

lemma interpolate {N : ℕ} (hN : 0 < N) {y z : ℝ}
    (hy : |y - z| ≤ 1 / (N : ℝ)^2) :
    let T := fun t : ℝ => ∑ n ∈ Icc 1 N,
      ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
        cos (4 * π * √(n : ℝ) * t - π / 4)
    |T y - T z| ≤ 4 * π := by
  intro T
  unfold T
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (4 * π * N * (1 / (N : ℝ)^2))
    (fun n hn => entry_error hn hy)).trans ?_
  rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  exact le_of_eq (by field_simp)

theorem main : H1 → H2 →
    OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1.H2 := by
  intro hc hs ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / ε)
  have hk0 : 0 < k := by exact_mod_cast (lt_trans (by positivity : 0 < 3 / ε) hk)
  have he : 3 ≤ ε * ((2*k : ℕ) : ℝ) := by
    push_cast
    linarith [(div_lt_iff₀ hε).mp hk]
  obtain ⟨B, hB⟩ := eventually_atTop.1 ((hc k hk0).and (hs k hk0))
  apply IsBigO.of_bound (4 * π + 2)
  filter_upwards [eventually_ge_atTop 1, tendsto_sqrt_atTop.eventually
    (eventually_ge_atTop ((B : ℝ) + 1))] with x hx hy
  let N := ⌊√x⌋₊
  have hN : B + 1 ≤ N := Nat.le_floor (by push_cast; exact hy)
  have hp : 0 < N := by omega
  have hl : (N : ℝ) ≤ √x := Nat.floor_le (sqrt_nonneg _)
  have hnx : (N : ℝ) ≤ x := hl.trans (by nlinarith [sq_sqrt (by linarith : 0 ≤ x)])
  obtain ⟨j, hj, hgrid⟩ := grid hp hl (Nat.lt_floor_add_one _)
  let a := fun n : ℕ => (n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)
  let w := fun n : ℕ => 4 * π * √(n : ℝ)
  let F := fun (f : ℝ → ℝ) (i : ℕ) =>
    ∑ n ∈ Icc 1 N, a n * f (w n * (N + (i : ℝ) / (N : ℝ)^2))
  let T := fun t : ℝ => ∑ n ∈ Icc 1 N, a n * cos (w n * t - π / 4)
  let z := (N : ℝ) + (j : ℝ) / (N : ℝ)^2
  obtain ⟨hC, hS⟩ := hB N (by omega)
  have hcos := moment_bound hx hnx hk0 he hj (F cos) hC
  have hsin := moment_bound hx hnx hk0 he hj (F sin) hS
  have herr : |T √x - T z| ≤ 4 * π := interpolate hp hgrid
  have hval : T z = F cos j * cos (π / 4) + F sin j * sin (π / 4) := by
    unfold T F z
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [cos_sub, mul_add, mul_assoc]
  have hsample : |T z| ≤ x ^ ε + x ^ ε := by
    rw [hval]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hcos
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans hsin
  simp only [Real.norm_eq_abs, Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc]
  change |T √x| ≤ (4 * π + 2) * |x ^ ε|
  rw [abs_of_pos (by positivity : 0 < x ^ ε)]
  calc
    _ ≤ |T √x - T z| + |T z| := by simpa using abs_add_le (T √x - T z) (T z)
    _ ≤ 4 * π + (x ^ ε + x ^ ε) := add_le_add herr hsample
    _ ≤ _ := by nlinarith [one_le_rpow hx hε.le, Real.pi_pos]

end OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H2_R1
