import OMAReductions.R_Erdos30_erdos_30_R4
import Mathlib

/-!
# A cubic convolution identity for the short interval step

Truncate the inverse of the constant arithmetic function at the cube
root of the right endpoint. The cube of the residual vanishes up to
that endpoint. Expanding gives three sums with logarithmic weights,
with coefficients 3, -3, 1. Compare each sum on the short interval
with its own average on the full prefix, in just the direction needed
for its coefficient. The lower bound on the full prefix is elementary.

The three one-sided discrepancy estimates remain hypotheses.
-/

namespace OMA.R_Erdos30_erdos_30_R4_H1_R2

open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private lemma inverse_real :
    (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = 1 := by
  have hz : ((ζ : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) =
      (ζ : ArithmeticFunction ℝ) := by
    ext d
    simp only [intCoe_apply, natCoe_apply, Int.cast_natCast]
  rw [← hz, ← intCoe_mul, moebius_mul_coe_zeta, intCoe_one]

private lemma support_mul {n k l : ℕ} {A B : ArithmeticFunction ℝ}
    (ha : ∀ i : ℕ, i^3 ≤ n^k → A i = 0)
    (hb : ∀ j : ℕ, j^3 ≤ n^l → B j = 0) :
    ∀ d : ℕ, d^3 ≤ n^(k+l) → (A * B) d = 0 := by
  intro d hd
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro x hx
  have h := (Nat.mem_divisorsAntidiagonal.mp hx).1
  rw [← h, mul_pow, pow_add] at hd
  by_cases hi : x.1^3 ≤ n^k
  · rw [ha _ hi, zero_mul]
  have hj : x.2^3 ≤ n^l := by
    by_contra! hlt
    exact hd.not_gt (Nat.mul_lt_mul_of_lt_of_lt (lt_of_not_ge hi) hlt)
  rw [hb _ hj, mul_zero]

private lemma cubic_identity {n : ℕ} (M : ArithmeticFunction ℝ)
    (hm : ∀ d : ℕ, M d = if d^3 ≤ n then (μ d : ℝ) else 0)
    (m : ℕ) (hle : m ≤ n) :
    vonMangoldt m =
      3 * (M * ArithmeticFunction.log) m -
      3 * (M^2 * (ζ : ArithmeticFunction ℝ) * ArithmeticFunction.log) m +
      (M^3 * (ζ : ArithmeticFunction ℝ)^2 * ArithmeticFunction.log) m := by
  let Z : ArithmeticFunction ℝ := ζ
  let R : ArithmeticFunction ℝ := 1 - M * Z
  have hR : ∀ i : ℕ, i^3 ≤ n^1 → R i = 0 := by
    intro i hi
    rw [pow_one] at hi
    change (1 : ArithmeticFunction ℝ) i - (M * (ζ : ArithmeticFunction ℝ)) i = 0
    rw [← inverse_real, sub_eq_zero, coe_mul_zeta_apply, coe_mul_zeta_apply]
    refine sum_congr rfl fun d hd => ?_
    rw [hm d, if_pos ((Nat.pow_le_pow_left (Nat.divisor_le hd) 3).trans hi)]
    rfl
  have hR3 : ∀ d : ℕ, d ≤ n → (R^3) d = 0 := by
    intro d hd
    rw [pow_succ, sq]
    exact support_mul (support_mul hR hR) hR d (Nat.pow_le_pow_left hd 3)
  have hzero : (R^3 * vonMangoldt) m = 0 := by
    rw [ArithmeticFunction.mul_apply]
    refine sum_eq_zero fun x hx => ?_
    obtain ⟨hp, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    rw [hR3 _ ((Nat.le_of_dvd (Nat.pos_of_ne_zero hne) ⟨x.2, hp.symm⟩).trans hle), zero_mul]
  let A := M * ArithmeticFunction.log
  let B := M^2 * Z * ArithmeticFunction.log
  let C := M^3 * Z^2 * ArithmeticFunction.log
  have he : vonMangoldt + B + B + B = R^3 * vonMangoldt + A + A + A + C := by
    dsimp [R, A, B, C, Z]
    rw [← vonMangoldt_mul_zeta]
    ring
  have hh := congrArg (fun f : ArithmeticFunction ℝ => f m) he
  simp only [ArithmeticFunction.add_apply, hzero] at hh
  change vonMangoldt m = 3 * A m - 3 * B m + C m
  linarith only [hh]

private lemma prefix_identity {n : ℕ} (M : ArithmeticFunction ℝ)
    (hm : ∀ d : ℕ, M d = if d^3 ≤ n then (μ d : ℝ) else 0)
    (x : ℝ) (hx : x ≤ n) :
    Chebyshev.psi x =
      3 * (∑ m ∈ Ioc 0 ⌊x⌋₊, (M * ArithmeticFunction.log) m) -
      3 * (∑ m ∈ Ioc 0 ⌊x⌋₊, (M^2 * (ζ : ArithmeticFunction ℝ) * ArithmeticFunction.log) m) +
      ∑ m ∈ Ioc 0 ⌊x⌋₊, (M^3 * (ζ : ArithmeticFunction ℝ)^2 * ArithmeticFunction.log) m := by
  have hf : ⌊x⌋₊ ≤ n := by simpa using Nat.floor_mono hx
  unfold Chebyshev.psi
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun m h => cubic_identity M hm m ((mem_Ioc.mp h).2.trans hf)

private lemma full_prefix (n : ℕ) (hn : 256 ≤ n) :
    5 * (n : ℝ) / 8 ≤ Chebyshev.psi (n : ℝ) := by
  have hr : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ)+1)/2^5 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at h
  norm_num at h
  have h₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  apply le_trans _ (Chebyshev.psi_ge n)
  linarith only [hr, h, h₂, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (show 0 ≤ (n : ℝ) by positivity)]

/-- Lower discrepancy bound for one truncated factor. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ M : ArithmeticFunction ℝ,
    (∀ d : ℕ, M d = if d^3 ≤ n then (μ d : ℝ) else 0) →
    let h := (n : ℝ) ^ ((21 : ℝ) / 40)
    let F := fun x : ℝ => ∑ m ∈ Ioc 0 ⌊x⌋₊,
      (M * ArithmeticFunction.log) m
    h / n * F n ≤ F n - F (n - h) + h / 64

/-- Upper discrepancy bound for two truncated factors. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ M : ArithmeticFunction ℝ,
    (∀ d : ℕ, M d = if d^3 ≤ n then (μ d : ℝ) else 0) →
    let h := (n : ℝ) ^ ((21 : ℝ) / 40)
    let F := fun x : ℝ => ∑ m ∈ Ioc 0 ⌊x⌋₊,
      (M^2 * (ζ : ArithmeticFunction ℝ) * ArithmeticFunction.log) m
    F n - F (n - h) ≤ h / n * F n + h / 64

/-- Lower discrepancy bound for three truncated factors. -/
def H3 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ M : ArithmeticFunction ℝ,
    (∀ d : ℕ, M d = if d^3 ≤ n then (μ d : ℝ) else 0) →
    let h := (n : ℝ) ^ ((21 : ℝ) / 40)
    let F := fun x : ℝ => ∑ m ∈ Ioc 0 ⌊x⌋₊,
      (M^3 * (ζ : ArithmeticFunction ℝ)^2 * ArithmeticFunction.log) m
    h / n * F n ≤ F n - F (n - h) + h / 64

theorem main : H1 → H2 → H3 → OMA.R_Erdos30_erdos_30_R4.H1 := by
  intro h₁ h₂ h₃
  filter_upwards [h₁, h₂, h₃, eventually_ge_atTop (256 : ℕ)] with n ha hb hc hn
  let M : ArithmeticFunction ℝ :=
    ⟨fun d => if d^3 ≤ n then (μ d : ℝ) else 0, by simp⟩
  have hm : ∀ d : ℕ, M d = if d^3 ≤ n then (μ d : ℝ) else 0 := fun _ => rfl
  specialize ha M hm
  specialize hb M hm
  specialize hc M hm
  let h := (n : ℝ) ^ ((21 : ℝ) / 40)
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh : 0 ≤ h := by unfold h; positivity
  have lower : 5 * h / 8 ≤ h / n * Chebyshev.psi (n : ℝ) := by
    calc
      5 * h / 8 = h / n * (5 * (n : ℝ) / 8) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (full_prefix n hn) (by positivity)
  rw [prefix_identity M hm _ le_rfl] at lower
  rw [prefix_identity M hm _ le_rfl, prefix_identity M hm _ (sub_le_self _ hh)]
  linarith only [lower, ha, hb, hc, hh]

end OMA.R_Erdos30_erdos_30_R4_H1_R2
