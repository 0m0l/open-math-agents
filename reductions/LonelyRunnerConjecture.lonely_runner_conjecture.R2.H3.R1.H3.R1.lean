import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Reduction `LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H3.R1` of the composite-denominator
frontier `R2.H3.R1.H3` (`k ≥ 10`, `¬ Nat.Prime (k + 1)`).

Unconditionally proved in-file for all `k ≥ 10` (without assuming smaller-runner induction):
1. Yi-Gill-Kim-Bu signed-relation inequality via finite discrete Fourier orthogonality on
   `t_r = r / M` (`M = 1 + ∑ w_j`): any configuration lacking a lonely time at threshold `1 / (k + 1)`
   satisfies `A ≤ ∑ σ ∈ S_odd, (A + 2 * |supp σ| * W) / 2 ^ |supp σ|`, where `W = tan^2(π / (k + 1))`
   and `A = 1 - k * W > 0`, forcing at least one odd signed relation in `{-1, 0, 1}^k` for `k ≥ 10`.
2. Unconditional odd-relation rank ≥ 3 obstruction for all `k ≥ 13`: assuming `rank_ℚ(S_odd) ≤ 2`,
   injective 2-pivot projection onto `{-1, 0, 1}^2` and antipodal parity exclusion bound the
   odd-relation sum by `4 * f(3) = (A + 6 * W) / 2 < A` since `(k + 6) * tan^2(π / (k + 1)) < 1`,
   forcing 3 linearly independent odd signed relations in `{-1, 0, 1}^k`.
3. Schur-free higher-rank obstruction: if no three speeds satisfy `w a + w b = w c`, then every
   odd signed relation has support ≥ 5 and every multi-pair support class has size ≥ 9, while
   mod-2 reduction bounds odd support classes by `2 ^ (r - 1)`, forcing rank ≥ 3 at `k = 11`,
   rank ≥ 4 for `13 ≤ k ≤ 15`, and rank ≥ 5 for `k ≥ 17`.
4. Multi-entry small-deletion window exclusion for all `d ≥ 1`, `q ≥ 2`, `5 * d * q ≤ k + 1`:
   using the explicit interval `[1/q + 1/(2qn), 1/q + (n-q)/(qn(n-1))]`, finite open-interval
   subadditivity, sharp periodic discrepancy, and endpoint reach `w ≥ 2(n - q)`.

Remaining regimes:
- `H1`: `k = 11` (`n = 12`) with odd signed relation, Schur-free rank ≥ 3, and small-deletion exclusion.
- `H2`: `13 ≤ k ≤ 15` (`n ∈ {14, 15, 16}`) with rank ≥ 3, Schur-free rank ≥ 4, and small-deletion exclusion.
- `H3`: `17 ≤ k` (`¬ Nat.Prime (k + 1)`) with rank ≥ 3, Schur-free rank ≥ 5, and small-deletion exclusion.

Credit: @PeytonNowlin
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (w : Fin 11 → ℕ),
    (∀ i : Fin 11, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 11, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 12 → ∃ i : Fin 11, j ∣ w i) →
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ≤ 12 →
      ∃ j : ℕ, (∃ i_hi : Fin 11, p ^ (j + 1) ∣ w i_hi) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i : Fin 11 => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
    (∀ p : ℕ, Nat.Prime p → 12 < p → p ≤ 23 → (∃ i : Fin 11, p ∣ w i) →
      (∃ m : ℕ, 1 ≤ m ∧ (∀ i : Fin 11, ¬ (p ^ (m + 1) ∣ w i)) ∧
        (p - 3) / 2 < (Finset.univ.filter (fun i : Fin 11 => p ^ m ∣ w i)).card) ∨
      (∃ j : ℕ, (∃ i_hi : Fin 11, p ^ (j + 1) ∣ w i_hi) ∧
        (p - 1) / 4 < (Finset.univ.filter (fun i : Fin 11 => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card)) →
    (∃ i j : Fin 11, i.val + 1 = j.val ∧ j.val + 1 < 11 ∧ 10 * w j < 22 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 11)).powerset.erase ∅, S.gcd w) ≤ (Nat.choose 12 2) ^ 10 →
    (∃ c : Fin 11 → ℤ, (∀ i, -1 ≤ c i ∧ c i ≤ 1) ∧ ∑ i, c i * (w i : ℤ) = 0 ∧ Odd (∑ i, c i)) →
    ((∀ a b c : Fin 11, w a + w b ≠ w c) → ∃ c : Fin 3 → Fin 11 → ℤ,
      (∀ r i, -1 ≤ c r i ∧ c r i ≤ 1) ∧ (∀ r, ∑ i, c r i * (w i : ℤ) = 0 ∧ Odd (∑ i, c r i)) ∧
      ∀ a : Fin 3 → ℤ, (∀ i, ∑ r, a r * c r i = 0) → ∀ r, a r = 0) →
    (∀ q : ℕ, 2 ≤ q → (∀ i, w i ≠ q) → 12 < 5 * (Finset.univ.filter (fun i => 12 ≤ w i)).card * q) →
    ∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin 11, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((12 : ℕ) : ℝ)

def H2 : Prop :=
  ∀ (k : ℕ), 13 ≤ k → k ≤ 15 → ∀ (w : Fin k → ℕ),
    (∀ i : Fin k, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin k, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ k + 1 → ∃ i : Fin k, j ∣ w i) →
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ≤ k + 1 →
      ∃ j : ℕ, (∃ i_hi : Fin k, p ^ (j + 1) ∣ w i_hi) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i : Fin k => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
    (∀ p : ℕ, Nat.Prime p → k + 1 < p → p ≤ 2 * k + 1 → (∃ i : Fin k, p ∣ w i) →
      (∃ m : ℕ, 1 ≤ m ∧ (∀ i : Fin k, ¬ (p ^ (m + 1) ∣ w i)) ∧
        (p - 3) / 2 < (Finset.univ.filter (fun i : Fin k => p ^ m ∣ w i)).card) ∨
      (∃ j : ℕ, (∃ i_hi : Fin k, p ^ (j + 1) ∣ w i_hi) ∧
        (p - 1) / 4 < (Finset.univ.filter (fun i : Fin k => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card)) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w) ≤ (Nat.choose (k + 1) 2) ^ (k - 1) →
    (∃ c : Fin 3 → Fin k → ℤ, (∀ r i, -1 ≤ c r i ∧ c r i ≤ 1) ∧
      (∀ r, ∑ i, c r i * (w i : ℤ) = 0 ∧ Odd (∑ i, c r i)) ∧
      ∀ a : Fin 3 → ℤ, (∀ i, ∑ r, a r * c r i = 0) → ∀ r, a r = 0) →
    ((∀ a b c : Fin k, w a + w b ≠ w c) → ∃ c : Fin 4 → Fin k → ℤ,
      (∀ r i, -1 ≤ c r i ∧ c r i ≤ 1) ∧ (∀ r, ∑ i, c r i * (w i : ℤ) = 0 ∧ Odd (∑ i, c r i)) ∧
      ∀ a : Fin 4 → ℤ, (∀ i, ∑ r, a r * c r i = 0) → ∀ r, a r = 0) →
    (∀ q : ℕ, 2 ≤ q → (∀ i, w i ≠ q) → k + 1 < 5 * (Finset.univ.filter (fun i => k + 1 ≤ w i)).card * q) →
    ∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)

def H3 : Prop :=
  ∀ (k : ℕ), 17 ≤ k → ¬ Nat.Prime (k + 1) → ∀ (w : Fin k → ℕ),
    (∀ i : Fin k, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin k, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ k + 1 → ∃ i : Fin k, j ∣ w i) →
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ≤ k + 1 →
      ∃ j : ℕ, (∃ i_hi : Fin k, p ^ (j + 1) ∣ w i_hi) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i : Fin k => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
    (∀ p : ℕ, Nat.Prime p → k + 1 < p → p ≤ 2 * k + 1 → (∃ i : Fin k, p ∣ w i) →
      (∃ m : ℕ, 1 ≤ m ∧ (∀ i : Fin k, ¬ (p ^ (m + 1) ∣ w i)) ∧
        (p - 3) / 2 < (Finset.univ.filter (fun i : Fin k => p ^ m ∣ w i)).card) ∨
      (∃ j : ℕ, (∃ i_hi : Fin k, p ^ (j + 1) ∣ w i_hi) ∧
        (p - 1) / 4 < (Finset.univ.filter (fun i : Fin k => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card)) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w) ≤ (Nat.choose (k + 1) 2) ^ (k - 1) →
    (∃ c : Fin 3 → Fin k → ℤ, (∀ r i, -1 ≤ c r i ∧ c r i ≤ 1) ∧
      (∀ r, ∑ i, c r i * (w i : ℤ) = 0 ∧ Odd (∑ i, c r i)) ∧
      ∀ a : Fin 3 → ℤ, (∀ i, ∑ r, a r * c r i = 0) → ∀ r, a r = 0) →
    ((∀ a b c : Fin k, w a + w b ≠ w c) → ∃ c : Fin 5 → Fin k → ℤ,
      (∀ r i, -1 ≤ c r i ∧ c r i ≤ 1) ∧ (∀ r, ∑ i, c r i * (w i : ℤ) = 0 ∧ Odd (∑ i, c r i)) ∧
      ∀ a : Fin 5 → ℤ, (∀ i, ∑ r, a r * c r i = 0) → ∀ r, a r = 0) →
    (∀ q : ℕ, 2 ≤ q → (∀ i, w i ≠ q) → k + 1 < 5 * (Finset.univ.filter (fun i => k + 1 ≤ w i)).card * q) →
    ∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)

section ReductionProofs

noncomputable section

/- ### Module 1: Elementary Trigonometric Bounds & Discrete Yi-Gill-Kim-Bu Inequality -/

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf0 : 0 ≤ f 0) (hd : ∀ x, HasDerivAt f (f' x) x) (hnn : ∀ x ≥ 0, 0 ≤ f' x) :
    ∀ x ≥ 0, 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd y).deriv]; exact hnn y (le_of_lt (by simpa [interior_Ici] using hy)))
  exact hf0.trans (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

private lemma one_sub_sq_div_two_le_cos_nonneg (x : ℝ) (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun t => t - Real.sin t) (by norm_num)
    (fun t => by
      have h1 : HasDerivAt (fun s : ℝ => Real.cos s) (-Real.sin t) t := Real.hasDerivAt_cos t
      have hp2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (((2 : ℕ) * t ^ (2 - 1)) / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (0 - ((2 : ℕ) * t ^ (2 - 1)) / 2) t :=
        (hasDerivAt_const t (1 : ℝ)).sub hp2
      have h3 := h1.sub h2
      exact h3.congr_deriv (by simp; ring))
    (fun t ht => sub_nonneg.mpr (Real.sin_le ht)) x hx
  linarith

private lemma sin_le_poly5_nonneg (x : ℝ) (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h3 : ∀ t ≥ 0, t - t ^ 3 / 6 ≤ Real.sin t := fun t ht => by
    have h := nonneg_of_hasDerivAt_nonneg (f := fun s => Real.sin s - (s - s ^ 3 / 6))
      (f' := fun s => Real.cos s - (1 - s ^ 2 / 2)) (by norm_num)
      (fun s => by
        have h1 : HasDerivAt (fun u : ℝ => Real.sin u) (Real.cos s) s := Real.hasDerivAt_sin s
        have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - ((3 : ℕ) * s ^ (3 - 1)) / 6) s :=
          (hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)
        exact (h1.sub h2).congr_deriv (by simp; ring))
      (fun s hs => sub_nonneg.mpr (one_sub_sq_div_two_le_cos_nonneg s hs)) t ht
    linarith
  have h4 : ∀ t ≥ 0, Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := fun t ht => by
    have h := nonneg_of_hasDerivAt_nonneg
      (f := fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
      (f' := fun s => Real.sin s - (s - s ^ 3 / 6)) (by norm_num)
      (fun s => by
        have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24)
            ((0 - ((2 : ℕ) * s ^ (2 - 1)) / 2) + ((4 : ℕ) * s ^ (4 - 1)) / 24) s :=
          ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
            ((hasDerivAt_pow 4 s).div_const 24)
        have h2 : HasDerivAt (fun u : ℝ => Real.cos u) (-Real.sin s) s := Real.hasDerivAt_cos s
        exact (h1.sub h2).congr_deriv (by simp; ring))
      (fun s hs => sub_nonneg.mpr (h3 s hs)) t ht
    linarith
  have h5 := nonneg_of_hasDerivAt_nonneg
    (f := fun s => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
    (f' := fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) (by norm_num)
    (fun s => by
      have h1 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120)
          ((1 - ((3 : ℕ) * s ^ (3 - 1)) / 6) + ((5 : ℕ) * s ^ (5 - 1)) / 120) s :=
        ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
          ((hasDerivAt_pow 5 s).div_const 120)
      have h2 : HasDerivAt (fun u : ℝ => Real.sin u) (Real.cos s) s := Real.hasDerivAt_sin s
      exact (h1.sub h2).congr_deriv (by simp; ring))
    (fun s hs => sub_nonneg.mpr (h4 s hs)) x hx
  linarith

private lemma cos_pi_div_pos {k : ℕ} (hk : 10 ≤ k) :
    0 < Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ)) := by
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hx_pos : 0 < Real.pi / ((k + 1 : ℕ) : ℝ) := div_pos Real.pi_pos hk_pos
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hk11 : (11 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 11 ≤ k + 1 by omega)
  have hx_le : Real.pi / ((k + 1 : ℕ) : ℝ) < 0.3 := by
    rw [div_lt_iff₀ hk_pos]; linarith
  have hcos := one_sub_sq_div_two_le_cos_nonneg (Real.pi / ((k + 1 : ℕ) : ℝ)) hx_pos.le
  nlinarith

private lemma tan_sq_bound_k10 {k : ℕ} (hk : 10 ≤ k) :
    (k : ℝ) * (Real.sin (Real.pi / ((k + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ))) ^ 2 < 1 := by
  set x : ℝ := Real.pi / ((k + 1 : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hx_pos : 0 < x := div_pos Real.pi_pos hk_pos
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hk11 : (11 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 11 ≤ k + 1 by omega)
  have hx_le : x < 3.1416 / 11 := by
    dsimp [x]; rw [div_lt_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 11)]; nlinarith
  have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx_pos.le (by linarith [Real.pi_gt_three])
  have hsin_le : Real.sin x ≤ x := Real.sin_le hx_pos.le
  have hcos_ge : 1 - x ^ 2 / 2 ≤ Real.cos x := one_sub_sq_div_two_le_cos_nonneg x hx_pos.le
  have hcos_pos : 0 < Real.cos x := by nlinarith
  have hcos_ge' : 0.95 < Real.cos x := by nlinarith
  have hsq : Real.sin x ^ 2 ≤ x ^ 2 := by nlinarith
  have hk_eq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hk_ratio : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 10 / 121 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hk_pos) (by norm_num : (0 : ℝ) < 121)]
    have hk10 : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [hk_eq]; nlinarith
  rw [div_pow, mul_div_assoc', div_lt_one (sq_pos_of_pos hcos_pos)]
  have hkx : (k : ℝ) * x ^ 2 < 10 / 121 * 3.1416 ^ 2 := by
    have hx2 : (k : ℝ) * x ^ 2 = Real.pi ^ 2 * ((k : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      dsimp [x]; ring
    rw [hx2]
    have hpi2 : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith [Real.pi_pos]
    have hnn : (0 : ℝ) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    nlinarith
  have hmul : (k : ℝ) * Real.sin x ^ 2 ≤ (k : ℝ) * x ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  nlinarith

private lemma tan_sq_bound_k13 {k : ℕ} (hk : 13 ≤ k) :
    ((k : ℝ) + 6) * (Real.sin (Real.pi / ((k + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ))) ^ 2 < 1 := by
  set x : ℝ := Real.pi / ((k + 1 : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hx_pos : 0 < x := div_pos Real.pi_pos hk_pos
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hcos_ge : 1 - x ^ 2 / 2 ≤ Real.cos x := one_sub_sq_div_two_le_cos_nonneg x hx_pos.le
  have hcos_pos : 0 < Real.cos x := cos_pi_div_pos (by omega)
  rw [div_pow, mul_div_assoc', div_lt_one (sq_pos_of_pos hcos_pos)]
  rcases eq_or_lt_of_le hk with rfl | hk14
  · have hx_lt : x < 0.2244 := by
      dsimp [x]; norm_num; linarith
    have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx_pos.le (by linarith [Real.pi_gt_three])
    have hsin5 : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := sin_le_poly5_nonneg x hx_pos.le
    have hpoly_mono : x - x ^ 3 / 6 + x ^ 5 / 120 ≤ 0.2244 - 0.2244 ^ 3 / 6 + 0.2244 ^ 5 / 120 := by
      have hdiff : (0.2244 - 0.2244 ^ 3 / 6 + 0.2244 ^ 5 / 120) - (x - x ^ 3 / 6 + x ^ 5 / 120) =
          (0.2244 - x) * (1 - (0.2244 ^ 2 + 0.2244 * x + x ^ 2) / 6 +
            (0.2244 ^ 4 + 0.2244 ^ 3 * x + 0.2244 ^ 2 * x ^ 2 + 0.2244 * x ^ 3 + x ^ 4) / 120) := by ring
      have hf1 : 0 ≤ 0.2244 - x := by linarith
      have hf2 : 0 ≤ 1 - (0.2244 ^ 2 + 0.2244 * x + x ^ 2) / 6 := by nlinarith
      have hf3 : 0 ≤ (0.2244 ^ 4 + 0.2244 ^ 3 * x + 0.2244 ^ 2 * x ^ 2 + 0.2244 * x ^ 3 + x ^ 4) / 120 := by positivity
      nlinarith
    have hsin_ub : Real.sin x ≤ 0.22253 := by linarith
    have hcos_lb : 0.9748 ≤ Real.cos x := by nlinarith
    norm_num; nlinarith
  · have hk14' : 14 ≤ k := by omega
    have hk14_r : (14 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk14'
    have hk_eq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hx_lt : x < 3.1416 / 15 := by
      dsimp [x]; rw [div_lt_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 15), hk_eq]; nlinarith
    have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx_pos.le (by linarith [Real.pi_gt_three])
    have hsin_le : Real.sin x ≤ x := Real.sin_le hx_pos.le
    have hcos_lb : 0.977 ≤ Real.cos x := by nlinarith
    have hsq : Real.sin x ^ 2 ≤ x ^ 2 := by nlinarith
    have hratio : ((k : ℝ) + 6) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 20 / 225 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hk_pos) (by norm_num : (0 : ℝ) < 225), hk_eq]
      nlinarith
    have hkx : ((k : ℝ) + 6) * x ^ 2 < 20 / 225 * 3.1416 ^ 2 := by
      have hx2 : ((k : ℝ) + 6) * x ^ 2 = Real.pi ^ 2 * (((k : ℝ) + 6) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
        dsimp [x]; ring
      rw [hx2]
      have hpi2 : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith [Real.pi_pos]
      have hnn : (0 : ℝ) ≤ ((k : ℝ) + 6) / ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
      nlinarith
    have hmul : ((k : ℝ) + 6) * Real.sin x ^ 2 ≤ ((k : ℝ) + 6) * x ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    nlinarith

private lemma dist_lt_implies_sin_cos_ineq {k : ℕ} (hk : 10 ≤ k) (x : ℝ)
    (hdist : dist (x : UnitAddCircle) 0 < 1 / ((k + 1 : ℕ) : ℝ)) :
    Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ)) ^ 2 * Real.sin (Real.pi * x) ^ 2 ≤
      Real.sin (Real.pi / ((k + 1 : ℕ) : ℝ)) ^ 2 * Real.cos (Real.pi * x) ^ 2 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq] at hdist
  set m : ℤ := round x
  set u : ℝ := x - (m : ℝ)
  have hx_eq : Real.pi * x = Real.pi * u + (m : ℤ) * Real.pi := by dsimp [u]; ring
  have hsin_sq : Real.sin (Real.pi * x) ^ 2 = Real.sin (Real.pi * |u|) ^ 2 := by
    rw [hx_eq, Real.sin_add_int_mul_pi]
    have hpow1 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
        show (-1 : ℝ) ^ ((2 : ℕ) : ℤ) = 1 by norm_num, one_zpow]
    rw [mul_pow, hpow1, one_mul]
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, mul_neg, Real.sin_neg, neg_sq]
  have hcos_sq : Real.cos (Real.pi * x) ^ 2 = Real.cos (Real.pi * |u|) ^ 2 := by
    rw [hx_eq, Real.cos_add_int_mul_pi]
    have hpow1 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
        show (-1 : ℝ) ^ ((2 : ℕ) : ℤ) = 1 by norm_num, one_zpow]
    rw [mul_pow, hpow1, one_mul]
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, mul_neg, Real.cos_neg]
  rw [hsin_sq, hcos_sq]
  set θ : ℝ := Real.pi / ((k + 1 : ℕ) : ℝ)
  have hθ_lt : θ < Real.pi / 2 := by
    dsimp [θ]
    have h2 : (2 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 < k + 1 by omega)
    exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) h2
  have hu_le : Real.pi * |u| ≤ θ := by
    dsimp [θ, u]
    have : Real.pi * |x - (m : ℝ)| ≤ Real.pi * (1 / ((k + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hdist.le Real.pi_pos.le
    simpa [div_eq_mul_inv] using this
  have hu_nn : 0 ≤ Real.pi * |u| := mul_nonneg Real.pi_pos.le (abs_nonneg u)
  have hsin_le : Real.sin (Real.pi * |u|) ≤ Real.sin θ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (le_of_lt hθ_lt) hu_le
  have hsin_nn : 0 ≤ Real.sin (Real.pi * |u|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hu_nn (by linarith [Real.pi_pos])
  have hcos_ge : Real.cos θ ≤ Real.cos (Real.pi * |u|) :=
    Real.cos_le_cos_of_nonneg_of_le_pi hu_nn (by linarith [Real.pi_pos]) hu_le
  have hcos_pos : 0 < Real.cos θ := cos_pi_div_pos hk
  have hsin_sq_le : Real.sin (Real.pi * |u|) ^ 2 ≤ Real.sin θ ^ 2 := by nlinarith
  have hcos_sq_ge : Real.cos θ ^ 2 ≤ Real.cos (Real.pi * |u|) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]

private lemma four_sin_sq_eq_complex_sum (x : ℝ) :
    ((4 * Real.sin (Real.pi * x) ^ 2 : ℝ) : ℂ) =
      ∑ c : Fin 3, (if c = 1 then (2 : ℂ) else -1) *
        Complex.exp (2 * Real.pi * Complex.I * (((c.val : ℤ) - 1 : ℤ) : ℂ) * (x : ℂ)) := by
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [h01, h21, ↓reduceIte, zero_sub, sub_self, Int.cast_neg, Int.cast_one, Int.cast_zero,
    mul_zero, zero_mul, Complex.exp_zero, mul_one, show (2 : ℤ) - 1 = 1 by omega]
  have harg1 : 2 * (Real.pi : ℂ) * Complex.I * (-1) * (x : ℂ) = (-((2 * Real.pi * x : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  have harg2 : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg1, harg2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  have hcos2 : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
    have := Real.cos_two_mul (Real.pi * x)
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * x)
    have harg : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
    rw [harg, this]; linarith
  have hcos_c : Complex.cos ((2 * Real.pi * x : ℝ) : ℂ) = ((Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by
    exact_mod_cast (Complex.ofReal_cos (2 * Real.pi * x)).symm
  rw [hcos_c, hcos2]
  push_cast
  ring

private lemma sum_exp_two_pi_I_div (M : ℕ) (hM : 0 < M) (N : ℤ) (hN : |N| < (M : ℤ)) :
    ∑ r : Fin M, Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) * (((r.val : ℝ) / (M : ℝ) : ℝ) : ℂ)) =
      if N = 0 then (M : ℂ) else 0 := by
  split_ifs with hN0
  · subst hN0; simp
  · set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) / (M : ℂ))
    have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm : ∀ r : Fin M,
        Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) * (((r.val : ℝ) / (M : ℝ) : ℝ) : ℂ)) = ζ ^ r.val := by
      intro r
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun r => ζ ^ r)]
    have hζM : ζ ^ M = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (M : ℂ) * (2 * Real.pi * Complex.I * (N : ℂ) / (M : ℂ)) =
          (N : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hM_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hdiv : (N : ℂ) / (M : ℂ) = (m : ℂ) := by
        have hrew : 2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) / (M : ℂ) =
            ((N : ℂ) / (M : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
        rw [hrew] at hm
        exact mul_right_cancel₀ h2piI hm
      have hNM : (N : ℂ) = (m : ℂ) * (M : ℂ) := (div_eq_iff hM_ne).mp hdiv
      have hNMz : N = m * (M : ℤ) := by exact_mod_cast hNM
      have hm_ne : m ≠ 0 := by intro hm0; subst hm0; simp at hNMz; exact hN0 hNMz
      have hm_abs : 1 ≤ |m| := Int.one_le_abs hm_ne
      have habs : (M : ℤ) ≤ |N| := by
        rw [hNMz, abs_mul, abs_of_pos (by exact_mod_cast hM : (0 : ℤ) < (M : ℤ))]
        nlinarith
      omega
    have hgeom : (∑ r ∈ Finset.range M, ζ ^ r) * (ζ - 1) = ζ ^ M - 1 := geom_sum_mul ζ M
    rw [hζM, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

private lemma discrete_avg_prod_four_sin_sq {k : ℕ} (w : Fin k → ℕ) (S : Finset (Fin k))
    (M : ℕ) (hM : ∑ j : Fin k, w j < M) :
    (∑ r : Fin M, ∏ j ∈ S, (4 * Real.sin (Real.pi * ((r.val : ℝ) / (M : ℝ)) * (w j : ℝ)) ^ 2)) =
      (M : ℝ) * ∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Fin 3 =>
          (∀ j, j ∉ S → σ j = 1) ∧ ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0),
        ∏ j ∈ S, (if σ j = 1 then (2 : ℝ) else -1) := by
  have hM_pos : 0 < M := by omega
  apply Complex.ofReal_injective
  let g : Fin k → Fin 3 → Fin M → ℂ := fun j c r =>
    if j ∈ S then
      (if c = 1 then (2 : ℂ) else -1) *
        Complex.exp (2 * Real.pi * Complex.I * (((c.val : ℤ) - 1 : ℤ) : ℂ) *
          ((((r.val : ℝ) / (M : ℝ)) * (w j : ℝ) : ℝ) : ℂ))
    else
      if c = 1 then (1 : ℂ) else 0
  have hpt : ∀ r : Fin M,
      ((∏ j ∈ S, (4 * Real.sin (Real.pi * ((r.val : ℝ) / (M : ℝ)) * (w j : ℝ)) ^ 2) : ℝ) : ℂ) =
      ∑ σ : Fin k → Fin 3,
        (if (∀ j, j ∉ S → σ j = 1) then
          (∏ j ∈ S, (if σ j = 1 then (2 : ℂ) else -1)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) : ℤ) : ℂ) *
              (((r.val : ℝ) / (M : ℝ) : ℝ) : ℂ))
        else 0) := by
    intro r
    have hprod_eq : ((∏ j ∈ S, (4 * Real.sin (Real.pi * ((r.val : ℝ) / (M : ℝ)) * (w j : ℝ)) ^ 2) : ℝ) : ℂ) =
        ∏ j : Fin k, ∑ c : Fin 3, g j c r := by
      rw [Complex.ofReal_prod, ← Finset.prod_subset (Finset.subset_univ S)]
      · refine Finset.prod_congr rfl fun j hj => ?_
        dsimp [g]
        simp only [hj, ↓reduceIte]
        have h := four_sin_sq_eq_complex_sum (((r.val : ℝ) / (M : ℝ)) * (w j : ℝ))
        have harg : Real.pi * (((r.val : ℝ) / (M : ℝ)) * (w j : ℝ)) =
            Real.pi * ((r.val : ℝ) / (M : ℝ)) * (w j : ℝ) := by ring
        rw [harg] at h
        exact h
      · intro j _ hjS
        dsimp [g]
        simp only [hjS, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hprod_eq, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with hσ
    · have hsub : ∏ j : Fin k, g j (σ j) r = ∏ j ∈ S, g j (σ j) r := by
        symm
        refine Finset.prod_subset (Finset.subset_univ S) fun j _ hjS => ?_
        dsimp [g]; simp [hjS, hσ j hjS]
      rw [hsub]
      have hgS : ∀ j ∈ S, g j (σ j) r =
          (if σ j = 1 then (2 : ℂ) else -1) *
            Complex.exp (2 * Real.pi * Complex.I * ((((σ j).val : ℤ) - 1 : ℤ) : ℂ) *
              ((((r.val : ℝ) / (M : ℝ)) * (w j : ℝ) : ℝ) : ℂ)) :=
        fun j hj => by dsimp [g]; simp [hj]
      rw [Finset.prod_congr rfl hgS, Finset.prod_mul_distrib, ← Complex.exp_sum]
      congr 1
      congr 1
      have hsum_compl : ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) =
          ∑ j ∈ S, (((σ j).val : ℤ) - 1) * (w j : ℤ) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS => ?_
        simp [hσ j hjS]
      rw [hsum_compl, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    · push Not at hσ
      obtain ⟨j₀, hj₀S, hj₀ne⟩ := hσ
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      dsimp [g]; simp [hj₀S, hj₀ne]
  rw [Complex.ofReal_sum]
  simp_rw [hpt]
  rw [Finset.sum_comm]
  have hinner : ∀ σ : Fin k → Fin 3,
      (∑ r : Fin M, if (∀ j, j ∉ S → σ j = 1) then
          (∏ j ∈ S, (if σ j = 1 then (2 : ℂ) else -1)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) : ℤ) : ℂ) *
              (((r.val : ℝ) / (M : ℝ) : ℝ) : ℂ))
        else 0) =
      if (∀ j, j ∉ S → σ j = 1) ∧ ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0 then
        (M : ℂ) * ∏ j ∈ S, (if σ j = 1 then (2 : ℂ) else -1)
      else 0 := by
    intro σ
    by_cases hσ : ∀ j, j ∉ S → σ j = 1
    · have hlhs : (∑ r : Fin M, if (∀ j, j ∉ S → σ j = 1) then
          (∏ j ∈ S, (if σ j = 1 then (2 : ℂ) else -1)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) : ℤ) : ℂ) *
              (((r.val : ℝ) / (M : ℝ) : ℝ) : ℂ))
        else 0) =
        (∏ j ∈ S, (if σ j = 1 then (2 : ℂ) else -1)) *
          ∑ r : Fin M, Complex.exp (2 * Real.pi * Complex.I *
            ((∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) : ℤ) : ℂ) *
            (((r.val : ℝ) / (M : ℝ) : ℝ) : ℂ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => if_pos hσ
      rw [hlhs]
      have hbound : |∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ)| < (M : ℤ) := by
        calc
          |∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ)|
            ≤ ∑ j : Fin k, |(((σ j).val : ℤ) - 1) * (w j : ℤ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin k, (w j : ℤ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg (w j))]
              have h1 : |(((σ j).val : ℤ) - 1)| ≤ 1 := by
                rw [abs_le]; have := (σ j).isLt; constructor <;> omega
              nlinarith [Int.natCast_nonneg (w j)]
          _ < (M : ℤ) := by exact_mod_cast hM
      rw [sum_exp_two_pi_I_div M hM_pos _ hbound]
      by_cases hrel : ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0
      · rw [if_pos hrel, if_pos ⟨hσ, hrel⟩]; ring
      · rw [if_neg hrel, if_neg (fun h => hrel h.2)]; ring
    · rw [if_neg (fun h => hσ h.1)]
      exact Finset.sum_eq_zero fun r _ => if_neg hσ
  simp_rw [hinner]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

private lemma prod_weight_eq_pow {k : ℕ} (S : Finset (Fin k)) (σ : Fin k → Fin 3)
    (hσ : ∀ j, j ∉ S → σ j = 1) :
    (∏ j ∈ S, (if σ j = 1 then (2 : ℝ) else -1)) =
      (-1 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card *
        (2 : ℝ) ^ (S.card - (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card) := by
  set supp : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => σ j ≠ 1)
  have hsub : supp ⊆ S := by
    intro j hj
    by_contra hjS
    exact (Finset.mem_filter.mp hj).2 (hσ j hjS)
  have hsplit := (Finset.prod_sdiff hsub (f := fun j => if σ j = 1 then (2 : ℝ) else -1)).symm
  rw [hsplit]
  have h1 : ∏ j ∈ supp, (if σ j = 1 then (2 : ℝ) else -1) = (-1 : ℝ) ^ supp.card := by
    have heq1 : ∀ j ∈ supp, (if σ j = 1 then (2 : ℝ) else -1) = -1 := fun j hj => by
      simp [(Finset.mem_filter.mp hj).2]
    rw [Finset.prod_congr rfl heq1, Finset.prod_const]
  have h2 : ∏ j ∈ S \ supp, (if σ j = 1 then (2 : ℝ) else -1) = (2 : ℝ) ^ (S.card - supp.card) := by
    have heq : ∀ j ∈ S \ supp, (if σ j = 1 then (2 : ℝ) else -1) = 2 := by
      intro j hj
      have hnot : j ∉ supp := (Finset.mem_sdiff.mp hj).2
      have h1' : σ j = 1 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [h1']
    rw [Finset.prod_congr rfl heq, Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  rw [h1, h2, mul_comm]

private theorem yigillkimbu_odd_sum_bound {k : ℕ} (hk : 10 ≤ k) (w : Fin k → ℕ)
    (hno : ¬ ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) :
    let W : ℝ := (Real.sin (Real.pi / ((k + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ))) ^ 2
    let A : ℝ := 1 - (k : ℝ) * W
    A ≤ ∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Fin 3 =>
          (∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0) ∧
          Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card),
        (A + 2 * ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℝ) * W) /
          (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card := by
  intro W A
  have hcos_pos : 0 < Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ)) := cos_pi_div_pos hk
  have hW_nn : 0 ≤ W := sq_nonneg _
  have hA_pos : 0 < A := by dsimp [A, W]; linarith [tan_sq_bound_k10 hk]
  set M : ℕ := 1 + ∑ j : Fin k, w j
  have hM : ∑ j : Fin k, w j < M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hpt : ∀ r : Fin M,
      (1 + (k : ℝ) * W) * (∏ j : Fin k, (4 * Real.sin (Real.pi * ((r.val : ℝ) / (M : ℝ)) * (w j : ℝ)) ^ 2)) ≤
      W * ∑ i : Fin k, 4 * (∏ j ∈ Finset.univ.erase i, (4 * Real.sin (Real.pi * ((r.val : ℝ) / (M : ℝ)) * (w j : ℝ)) ^ 2)) := by
    intro r
    set t : ℝ := (r.val : ℝ) / (M : ℝ)
    have ht_nn : 0 ≤ t := by positivity
    have hex : ∃ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 < 1 / ((k + 1 : ℕ) : ℝ) := by
      by_contra hall; push Not at hall; exact hno ⟨t, ht_nn, hall⟩
    obtain ⟨i₀, hi₀⟩ := hex
    have hsc := dist_lt_implies_sin_cos_ineq hk (t * (w i₀ : ℝ)) hi₀
    have harg0 : Real.pi * (t * (w i₀ : ℝ)) = Real.pi * t * (w i₀ : ℝ) := by ring
    rw [harg0] at hsc
    have hW_ineq : Real.sin (Real.pi * t * (w i₀ : ℝ)) ^ 2 ≤
        W * Real.cos (Real.pi * t * (w i₀ : ℝ)) ^ 2 := by
      dsimp [W]; rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hcos_pos)]; linarith
    have hterm : (4 * Real.sin (Real.pi * t * (w i₀ : ℝ)) ^ 2) *
          (∏ j ∈ Finset.univ.erase i₀, (4 * Real.sin (Real.pi * t * (w j : ℝ)) ^ 2)) ≤
        W * (4 * Real.cos (Real.pi * t * (w i₀ : ℝ)) ^ 2 *
          (∏ j ∈ Finset.univ.erase i₀, (4 * Real.sin (Real.pi * t * (w j : ℝ)) ^ 2))) := by
      have hprod_nn : 0 ≤ ∏ j ∈ Finset.univ.erase i₀, (4 * Real.sin (Real.pi * t * (w j : ℝ)) ^ 2) :=
        Finset.prod_nonneg fun j _ => by positivity
      nlinarith
    have hprod_i₀ : ∏ j : Fin k, (4 * Real.sin (Real.pi * t * (w j : ℝ)) ^ 2) =
        (4 * Real.sin (Real.pi * t * (w i₀ : ℝ)) ^ 2) *
          (∏ j ∈ Finset.univ.erase i₀, (4 * Real.sin (Real.pi * t * (w j : ℝ)) ^ 2)) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)).symm
    have hsum_ge : 4 * Real.cos (Real.pi * t * (w i₀ : ℝ)) ^ 2 *
          (∏ j ∈ Finset.univ.erase i₀, (4 * Real.sin (Real.pi * t * (w j : ℝ)) ^ 2)) ≤
        ∑ i : Fin k, 4 * Real.cos (Real.pi * t * (w i : ℝ)) ^ 2 *
          (∏ j ∈ Finset.univ.erase i, (4 * Real.sin (Real.pi * t * (w j : ℝ)) ^ 2)) :=
      Finset.single_le_sum (f := fun i : Fin k => 4 * Real.cos (Real.pi * t * (w i : ℝ)) ^ 2 *
          (∏ j ∈ Finset.univ.erase i, (4 * Real.sin (Real.pi * t * (w j : ℝ)) ^ 2)))
        (fun i _ => mul_nonneg (by positivity)
          (Finset.prod_nonneg fun j _ => by positivity)) (Finset.mem_univ i₀)
    have hsum_eq : ∑ i : Fin k, 4 * Real.cos (Real.pi * t * (w i : ℝ)) ^ 2 *
          (∏ j ∈ Finset.univ.erase i, (4 * Real.sin (Real.pi * t * (w j : ℝ)) ^ 2)) =
        (∑ i : Fin k, 4 * (∏ j ∈ Finset.univ.erase i, (4 * Real.sin (Real.pi * t * (w j : ℝ)) ^ 2))) -
        (k : ℝ) * (∏ j : Fin k, (4 * Real.sin (Real.pi * t * (w j : ℝ)) ^ 2)) := by
      have hterm_eq : ∀ i : Fin k,
          4 * Real.cos (Real.pi * t * (w i : ℝ)) ^ 2 *
            (∏ j ∈ Finset.univ.erase i, (4 * Real.sin (Real.pi * t * (w j : ℝ)) ^ 2)) =
          4 * (∏ j ∈ Finset.univ.erase i, (4 * Real.sin (Real.pi * t * (w j : ℝ)) ^ 2)) -
          (∏ j : Fin k, (4 * Real.sin (Real.pi * t * (w j : ℝ)) ^ 2)) := by
        intro i
        have hcs : Real.cos (Real.pi * t * (w i : ℝ)) ^ 2 = 1 - Real.sin (Real.pi * t * (w i : ℝ)) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq (Real.pi * t * (w i : ℝ))]
        rw [hcs, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; ring
      simp_rw [hterm_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hle1 : ∏ j : Fin k, (4 * Real.sin (Real.pi * t * (w j : ℝ)) ^ 2) ≤
        W * ((∑ i : Fin k, 4 * (∏ j ∈ Finset.univ.erase i, (4 * Real.sin (Real.pi * t * (w j : ℝ)) ^ 2))) -
          (k : ℝ) * (∏ j : Fin k, (4 * Real.sin (Real.pi * t * (w j : ℝ)) ^ 2))) := by
      rw [← hsum_eq, hprod_i₀]
      exact hterm.trans (mul_le_mul_of_nonneg_left hsum_ge hW_nn)
    linarith
  have hsum_le : ∑ r : Fin M, (1 + (k : ℝ) * W) *
        (∏ j : Fin k, (4 * Real.sin (Real.pi * ((r.val : ℝ) / (M : ℝ)) * (w j : ℝ)) ^ 2)) ≤
      ∑ r : Fin M, W * ∑ i : Fin k, 4 *
        (∏ j ∈ Finset.univ.erase i, (4 * Real.sin (Real.pi * ((r.val : ℝ) / (M : ℝ)) * (w j : ℝ)) ^ 2)) :=
    Finset.sum_le_sum fun r _ => hpt r
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at hsum_le
  simp_rw [← Finset.mul_sum, discrete_avg_prod_four_sin_sq w _ M hM] at hsum_le
  have hsum_le' : (1 + (k : ℝ) * W) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Fin 3 =>
          (∀ j, j ∉ (Finset.univ : Finset (Fin k)) → σ j = 1) ∧
            ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0),
          ∏ j : Fin k, (if σ j = 1 then (2 : ℝ) else -1) ≤
      W * ∑ i : Fin k, 4 *
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Fin 3 =>
          (∀ j, j ∉ Finset.univ.erase i → σ j = 1) ∧
            ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0),
          ∏ j ∈ Finset.univ.erase i, (if σ j = 1 then (2 : ℝ) else -1) := by
    have hM_out : (M : ℝ) * ((1 + (k : ℝ) * W) *
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Fin 3 =>
            (∀ j, j ∉ (Finset.univ : Finset (Fin k)) → σ j = 1) ∧
              ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0),
            ∏ j : Fin k, (if σ j = 1 then (2 : ℝ) else -1)) ≤
        (M : ℝ) * (W * ∑ i : Fin k, 4 *
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Fin 3 =>
            (∀ j, j ∉ Finset.univ.erase i → σ j = 1) ∧
              ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0),
            ∏ j ∈ Finset.univ.erase i, (if σ j = 1 then (2 : ℝ) else -1)) := by
      have hrhs_pull : 4 * ∑ i : Fin k, ((M : ℝ) * ∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Fin 3 =>
            (∀ j, j ∉ Finset.univ.erase i → σ j = 1) ∧
              ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0),
            ∏ j ∈ Finset.univ.erase i, (if σ j = 1 then (2 : ℝ) else -1)) =
          (M : ℝ) * ∑ i : Fin k, 4 * ∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Fin 3 =>
            (∀ j, j ∉ Finset.univ.erase i → σ j = 1) ∧
              ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0),
            ∏ j ∈ Finset.univ.erase i, (if σ j = 1 then (2 : ℝ) else -1) := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrhs_pull] at hsum_le
      linarith
    exact le_of_mul_le_mul_left hM_out hM_pos
  set R : Finset (Fin k → Fin 3) :=
    Finset.univ.filter (fun σ : Fin k → Fin 3 => ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0)
  have hlhs_eq : (∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Fin 3 =>
        (∀ j, j ∉ (Finset.univ : Finset (Fin k)) → σ j = 1) ∧
          ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0),
        ∏ j : Fin k, (if σ j = 1 then (2 : ℝ) else -1)) =
      (2 : ℝ) ^ k * ∑ σ ∈ R, (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card := by
    have hfilt : Finset.univ.filter (fun σ : Fin k → Fin 3 =>
        (∀ j, j ∉ (Finset.univ : Finset (Fin k)) → σ j = 1) ∧
          ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0) = R := by ext σ; simp [R]
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [prod_weight_eq_pow Finset.univ σ (fun j hj => (hj (Finset.mem_univ j)).elim)]
    have hcard : (Finset.univ : Finset (Fin k)).card = k := by simp
    set l : ℕ := (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card
    have hl_le : l ≤ k := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun j => σ j ≠ 1)
    rw [hcard, div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero l (by norm_num : (2 : ℝ) ≠ 0))]
    calc
      (-1 : ℝ) ^ l * (2 : ℝ) ^ (k - l) * (2 : ℝ) ^ l
        = (-1 : ℝ) ^ l * ((2 : ℝ) ^ (k - l) * (2 : ℝ) ^ l) := by ring
      _ = (-1 : ℝ) ^ l * (2 : ℝ) ^ k := by rw [← pow_add, Nat.sub_add_cancel hl_le]
      _ = (2 : ℝ) ^ k * (-1 : ℝ) ^ l := by ring
  have hrhs_eq : (∑ i : Fin k, 4 * ∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Fin 3 =>
        (∀ j, j ∉ Finset.univ.erase i → σ j = 1) ∧
          ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0),
        ∏ j ∈ Finset.univ.erase i, (if σ j = 1 then (2 : ℝ) else -1)) =
      (2 : ℝ) ^ k * ∑ σ ∈ R, (2 * ((k - (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℕ) : ℝ)) *
        (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card := by
    have hinner : ∀ i : Fin k,
        4 * (∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Fin 3 =>
          (∀ j, j ∉ Finset.univ.erase i → σ j = 1) ∧
            ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0),
          ∏ j ∈ Finset.univ.erase i, (if σ j = 1 then (2 : ℝ) else -1)) =
        ∑ σ ∈ R, if σ i = 1 then
          (2 : ℝ) ^ k * (2 * (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card)
        else 0 := by
      intro i
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hfilt : Finset.univ.filter (fun σ : Fin k → Fin 3 =>
          (∀ j, j ∉ Finset.univ.erase i → σ j = 1) ∧
            ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0) =
          R.filter (fun σ => σ i = 1) := by
        ext σ
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, not_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1 i (fun h => (h rfl).elim)⟩
        · rintro ⟨h2, h1⟩; refine ⟨fun j hj => ?_, h2⟩
          have : j = i := by by_contra hne; exact hj hne trivial
          subst this; exact h1
      rw [hfilt]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hσi : σ i = 1 := (Finset.mem_filter.mp hσ).2
      rw [prod_weight_eq_pow (Finset.univ.erase i) σ (fun j hj => by
        have : j = i := by
          by_contra hne; exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
        subst this; exact hσi)]
      set l : ℕ := (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card
      have hcard_er : (Finset.univ.erase i).card = k - 1 := by simp
      have hsub_er : Finset.univ.filter (fun j : Fin k => σ j ≠ 1) ⊆ Finset.univ.erase i := by
        intro j hj
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
        rintro rfl; exact (Finset.mem_filter.mp hj).2 hσi
      have hl_le : l ≤ k - 1 := by
        have := Finset.card_le_card hsub_er; rwa [hcard_er] at this
      rw [hcard_er, div_pow, mul_div_assoc', mul_div_assoc',
        eq_div_iff (pow_ne_zero l (by norm_num : (2 : ℝ) ≠ 0))]
      have h2eq : (4 : ℝ) * (2 : ℝ) ^ (k - 1 - l) * (2 : ℝ) ^ l = (2 : ℝ) ^ k * 2 := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        rw [h4, mul_assoc, ← pow_add, ← pow_add, ← pow_succ]; congr 1; omega
      calc
        4 * ((-1 : ℝ) ^ l * (2 : ℝ) ^ (k - 1 - l)) * (2 : ℝ) ^ l
          = (-1 : ℝ) ^ l * (4 * (2 : ℝ) ^ (k - 1 - l) * (2 : ℝ) ^ l) := by ring
        _ = (-1 : ℝ) ^ l * ((2 : ℝ) ^ k * 2) := by rw [h2eq]
        _ = (2 : ℝ) ^ k * (2 * (-1 : ℝ) ^ l) := by ring
    simp_rw [hinner]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard_eq : (Finset.univ.filter (fun i : Fin k => σ i = 1)).card =
        k - (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card := by
      have h := Finset.card_sdiff_add_card_eq_card
        (Finset.subset_univ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)))
      have hsdiff : (Finset.univ : Finset (Fin k)) \ Finset.univ.filter (fun j : Fin k => σ j ≠ 1) =
          Finset.univ.filter (fun i : Fin k => σ i = 1) := by
        ext j; simp
      rw [hsdiff, Finset.card_univ, Fintype.card_fin] at h; omega
    rw [hcard_eq]; ring
  rw [hlhs_eq, hrhs_eq] at hsum_le'
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hcomb : ∑ σ ∈ R, ((A + 2 * ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℝ) * W) *
        (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card) ≤ 0 := by
    have hcancel : (1 + (k : ℝ) * W) * ∑ σ ∈ R, (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card ≤
        W * ∑ σ ∈ R, (2 * ((k - (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℕ) : ℝ)) *
          (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card := by
      have h1 : (2 : ℝ) ^ k * ((1 + (k : ℝ) * W) *
            ∑ σ ∈ R, (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card) ≤
          (2 : ℝ) ^ k * (W * ∑ σ ∈ R, (2 * ((k - (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℕ) : ℝ)) *
            (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card) := by linarith
      exact le_of_mul_le_mul_left h1 h2k_pos
    rw [Finset.mul_sum, Finset.mul_sum] at hcancel
    have hsub : ∑ σ ∈ R, ((1 + (k : ℝ) * W) * (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card -
        W * ((2 * ((k - (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℕ) : ℝ)) *
          (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card)) ≤ 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    refine le_trans (le_of_eq ?_) hsub
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hl_le : (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card ≤ k := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun j => σ j ≠ 1)
    rw [Nat.cast_sub hl_le]; dsimp [A]; ring
  have hsplit := (Finset.sum_filter_add_sum_filter_not R
    (fun σ => Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card)
    (fun σ => (A + 2 * ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℝ) * W) *
      (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card))
  rw [← hsplit] at hcomb
  set σ₀ : Fin k → Fin 3 := fun _ => 1
  have hσ₀_mem : σ₀ ∈ R.filter (fun σ => ¬ Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [σ₀]⟩, by simp [σ₀]⟩
  have heven_ge : A ≤ ∑ σ ∈ R.filter (fun σ => ¬ Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card),
      (A + 2 * ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℝ) * W) *
        (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card := by
    have hsingle := Finset.single_le_sum (f := fun σ =>
        (A + 2 * ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℝ) * W) *
          (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card)
      (fun σ hσ => ?_) hσ₀_mem
    · have h0 : (Finset.univ.filter (fun j : Fin k => σ₀ j ≠ 1)).card = 0 := by simp [σ₀]
      simpa [h0] using hsingle
    · have hev : Even (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card :=
        Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hσ).2
      have hpow_nn : 0 ≤ (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card :=
        hev.pow_nonneg _
      have hcoeff_nn : 0 ≤ A + 2 * ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℝ) * W := by nlinarith
      exact mul_nonneg hcoeff_nn hpow_nn
  have hodd_eq : ∑ σ ∈ R.filter (fun σ => Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card),
      (A + 2 * ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℝ) * W) *
        (-1 / 2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card =
      -(∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Fin 3 =>
          (∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0) ∧
          Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card),
        (A + 2 * ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℝ) * W) /
          (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card) := by
    rw [← Finset.sum_neg_distrib]
    have hfilt : R.filter (fun σ => Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card) =
        Finset.univ.filter (fun σ : Fin k → Fin 3 =>
          (∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0) ∧
          Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card) := by ext σ; simp [R]
    rw [hfilt]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hodd : Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card := (Finset.mem_filter.mp hσ).2.2
    rw [neg_div, hodd.neg_pow, one_div, inv_pow, mul_neg, div_eq_mul_inv]
  linarith


/- ### Module 2: Odd-Relation Rank ≥ 3 & Schur-Free Rank ≥ 3 / 4 / 5 Obstructions -/

private lemma fin3_val_sub_one_ne_zero {x : Fin 3} (hx : x ≠ 1) : ((x.val : ℤ) - 1) ≠ 0 := by
  fin_cases x <;> simp at hx ⊢

private lemma fin3_eq_one_of_val_sub_one_eq_zero {x : Fin 3} (hx : ((x.val : ℤ) - 1) = 0) : x = 1 := by
  fin_cases x <;> simp at hx ⊢

private lemma fin3_mid_supp {xa xb xc : Fin 3}
    (hm : (((xb.val : ℤ) - 1) + ((xc.val : ℤ) - 1) = 2 * ((xa.val : ℤ) - 1))) :
    (xa ≠ 1 → xb ≠ 1) ∧ (xb ≠ 1 ↔ xc ≠ 1) ∧ (xb ≠ xa → xa = 1 ∧ xb ≠ 1) := by
  revert hm; fin_cases xa <;> fin_cases xb <;> fin_cases xc <;> decide

private lemma fin3_eq_neg3_of_sum_zero {xu xσ : Fin 3}
    (h : (((xu.val : ℤ) - 1) + ((xσ.val : ℤ) - 1) = 0)) :
    xσ = (if xu = 0 then 2 else if xu = 2 then 0 else 1) := by
  fin_cases xu <;> fin_cases xσ <;> simp at h ⊢

private lemma fin3_eq_of_ne_one_decide {x1 x2 : Fin 3} (h1 : x1 ≠ 1) (h2 : x2 ≠ 1)
    (hd : decide (x1 = 2) = decide (x2 = 2)) : x1 = x2 := by
  fin_cases x1 <;> fin_cases x2 <;> simp at h1 h2 hd ⊢

private lemma fin3_eq_of_ne_neg3 {x1 x2 : Fin 3} (h1 : x1 ≠ 1) (h2 : x2 ≠ 1)
    (hne : x2 ≠ (if x1 = 0 then 2 else if x1 = 2 then 0 else 1)) : x1 = x2 := by
  fin_cases x1 <;> fin_cases x2 <;> simp at h1 h2 hne ⊢

private lemma fin3_pair_half_props {x1 x2 : Fin 3} (hiff : (x1 ≠ 1) ↔ (x2 ≠ 1)) :
    let vp : ℤ := (((x1.val : ℤ) - 1) + ((x2.val : ℤ) - 1)) / 2
    let vm : ℤ := (((x1.val : ℤ) - 1) - ((x2.val : ℤ) - 1)) / 2
    2 * vp = ((x1.val : ℤ) - 1) + ((x2.val : ℤ) - 1) ∧
    2 * vm = ((x1.val : ℤ) - 1) - ((x2.val : ℤ) - 1) ∧
    -1 ≤ vp ∧ vp ≤ 1 ∧ -1 ≤ vm ∧ vm ≤ 1 ∧
    (vp ≠ 0 ↔ x1 ≠ 1 ∧ x1 = x2) ∧
    (vm ≠ 0 ↔ x1 ≠ 1 ∧ x1 ≠ x2) := by
  fin_cases x1 <;> fin_cases x2 <;> simp at hiff ⊢

private lemma odd_sum_iff_odd_supp {k : ℕ} (σ : Fin k → Fin 3) :
    Odd (∑ j : Fin k, (((σ j).val : ℤ) - 1)) ↔
      Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card := by
  have hdiff : (∑ j : Fin k, (((σ j).val : ℤ) - 1)) +
      ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℤ) =
      2 * ∑ j : Fin k, (if σ j = 2 then (1 : ℤ) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    generalize h : σ j = x
    fin_cases x <;> decide
  constructor
  · intro ⟨m, hm⟩
    have hev : Even ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℤ) → False := by
      rintro ⟨r, hr⟩
      omega
    rcases Nat.even_or_odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card with ⟨r, hr⟩ | hodd
    · exfalso; apply hev; refine ⟨(r : ℤ), ?_⟩; exact_mod_cast hr
    · exact hodd
  · intro ⟨m, hm⟩
    refine ⟨(∑ j : Fin k, (if σ j = 2 then (1 : ℤ) else 0)) - (m : ℤ) - 1, ?_⟩
    have hm' : ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℤ) = 2 * (m : ℤ) + 1 := by
      exact_mod_cast hm
    omega

private lemma odd_supp_ge_three {k : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i)
    (σ : Fin k → Fin 3) (hrel : ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0)
    (hodd : Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card) :
    3 ≤ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card := by
  by_contra hlt
  have hcard1 : (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card = 1 := by
    obtain ⟨m, hm⟩ := hodd; omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard1
  have hsum : ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = (((σ i₀).val : ℤ) - 1) * (w i₀ : ℤ) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)))]
    · rw [hi₀, Finset.sum_singleton]
    · intro j _ hj
      have h1 : σ j = 1 := by by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [h1]
  rw [hsum] at hrel
  have hi₀_ne : σ i₀ ≠ 1 := by
    have hmem : i₀ ∈ Finset.univ.filter (fun j : Fin k => σ j ≠ 1) := by rw [hi₀]; exact Finset.mem_singleton_self i₀
    exact (Finset.mem_filter.mp hmem).2
  have hval_ne : (((σ i₀).val : ℤ) - 1) ≠ 0 := fin3_val_sub_one_ne_zero hi₀_ne
  have hw_ne : (w i₀ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by have := hw i₀; omega)
  exact mul_ne_zero hval_ne hw_ne hrel

private lemma schur_free_odd_supp_ge_five {k : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i)
    (hsf : ∀ a b c : Fin k, w a + w b ≠ w c)
    (σ : Fin k → Fin 3) (hrel : ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0)
    (hodd : Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card) :
    5 ≤ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card := by
  have hge3 := odd_supp_ge_three w hw σ hrel hodd
  by_contra hlt
  have hcard3 : (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card = 3 := by
    obtain ⟨m, hm⟩ := hodd; omega
  obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := Finset.card_eq_three.mp hcard3
  have hsum : ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) =
      (((σ a).val : ℤ) - 1) * (w a : ℤ) + (((σ b).val : ℤ) - 1) * (w b : ℤ) +
      (((σ c).val : ℤ) - 1) * (w c : ℤ) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)))]
    · rw [hset, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton]; ring
    · intro j _ hj
      have h1 : σ j = 1 := by by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [h1]
  rw [hsum] at hrel
  have ha : σ a ≠ 1 := (Finset.mem_filter.mp (show a ∈ Finset.univ.filter (fun j : Fin k => σ j ≠ 1) by rw [hset]; simp)).2
  have hb : σ b ≠ 1 := (Finset.mem_filter.mp (show b ∈ Finset.univ.filter (fun j : Fin k => σ j ≠ 1) by rw [hset]; simp)).2
  have hc : σ c ≠ 1 := (Finset.mem_filter.mp (show c ∈ Finset.univ.filter (fun j : Fin k => σ j ≠ 1) by rw [hset]; simp)).2
  have hwa : 0 < w a := hw a
  have hwb : 0 < w b := hw b
  have hwc : 0 < w c := hw c
  have h1 := hsf a b c
  have h2 := hsf a c b
  have h3 := hsf b c a
  generalize hsa : σ a = sa at ha hrel
  generalize hsb : σ b = sb at hb hrel
  generalize hsc : σ c = sc at hc hrel
  fin_cases sa <;> fin_cases sb <;> fin_cases sc <;> simp at ha hb hc hrel <;> omega

private lemma even_nz_supp_ge_four {k : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) (hmono : StrictMono w)
    (v : Fin k → ℤ) (hv_bnd : ∀ j, -1 ≤ v j ∧ v j ≤ 1)
    (hrel : ∑ j : Fin k, v j * (w j : ℤ) = 0)
    (heven : Even (Finset.univ.filter (fun j : Fin k => v j ≠ 0)).card)
    (hnz : 0 < (Finset.univ.filter (fun j : Fin k => v j ≠ 0)).card) :
    4 ≤ (Finset.univ.filter (fun j : Fin k => v j ≠ 0)).card := by
  by_contra hlt
  have hcard2 : (Finset.univ.filter (fun j : Fin k => v j ≠ 0)).card = 2 := by
    obtain ⟨m, hm⟩ := heven; omega
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard2
  have hsum : ∑ j : Fin k, v j * (w j : ℤ) = v a * (w a : ℤ) + v b * (w b : ℤ) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun j : Fin k => v j ≠ 0)))]
    · rw [hset, Finset.sum_pair hab]
    · intro j _ hj
      have h0 : v j = 0 := by by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [h0]
  rw [hsum] at hrel
  have ha : v a ≠ 0 := (Finset.mem_filter.mp (show a ∈ Finset.univ.filter (fun j : Fin k => v j ≠ 0) by rw [hset]; simp)).2
  have hb : v b ≠ 0 := (Finset.mem_filter.mp (show b ∈ Finset.univ.filter (fun j : Fin k => v j ≠ 0) by rw [hset]; simp)).2
  have hwa : 0 < w a := hw a
  have hwb : 0 < w b := hw b
  have hne : w a ≠ w b := fun heq => hab (hmono.injective heq)
  have hva := hv_bnd a
  have hvb := hv_bnd b
  have hcases_a : v a = -1 ∨ v a = 1 := by omega
  have hcases_b : v b = -1 ∨ v b = 1 := by omega
  rcases hcases_a with ha' | ha' <;> rcases hcases_b with hb' | hb' <;>
    rw [ha', hb'] at hrel <;> omega

private lemma weight_le_of_ge {A W : ℝ} (hA : 0 < A) (hW : 0 ≤ W) {l₀ l : ℕ}
    (hl₀ : 2 ≤ l₀) (hle : l₀ ≤ l) :
    (A + 2 * (l : ℝ) * W) / (2 : ℝ) ^ l ≤ (A + 2 * (l₀ : ℝ) * W) / (2 : ℝ) ^ l₀ := by
  induction l, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine le_trans ?_ ih
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [pow_succ, mul_comm ((2 : ℝ) ^ m) 2, ← div_div, div_le_div_iff_of_pos_right h2m,
      div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    push_cast
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    nlinarith

private lemma exists_odd_signed_relation {k : ℕ} (hk : 10 ≤ k) (w : Fin k → ℕ)
    (hno : ¬ ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) :
    ∃ c : Fin k → ℤ, (∀ i, -1 ≤ c i ∧ c i ≤ 1) ∧ ∑ i, c i * (w i : ℤ) = 0 ∧ Odd (∑ i, c i) := by
  have hbound := yigillkimbu_odd_sum_bound hk w hno
  dsimp only at hbound
  set W : ℝ := (Real.sin (Real.pi / ((k + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ))) ^ 2
  set A : ℝ := 1 - (k : ℝ) * W
  have hA_pos : 0 < A := by dsimp [A, W]; linarith [tan_sq_bound_k10 hk]
  set S_odd : Finset (Fin k → Fin 3) :=
    Finset.univ.filter (fun σ : Fin k → Fin 3 =>
      (∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0) ∧
      Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card)
  have hne : S_odd.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    change A ≤ ∑ σ ∈ S_odd, _ at hbound
    rw [hemp, Finset.sum_empty] at hbound
    linarith
  obtain ⟨σ, hσ⟩ := hne
  rw [Finset.mem_filter] at hσ
  refine ⟨fun i => ((σ i).val : ℤ) - 1, fun i => ?_, hσ.2.1, (odd_sum_iff_odd_supp σ).mpr hσ.2.2⟩
  dsimp only; have := (σ i).isLt; omega

private lemma rank2_sum_contra {k : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i)
    {A W : ℝ} (hA_pos : 0 < A) (hW_nn : 0 ≤ W) (h6W : 6 * W < A)
    (hbound : A ≤ ∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Fin 3 =>
        (∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0) ∧
        Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card),
      (A + 2 * ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℝ) * W) /
        (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card)
    (u v : Fin k → Fin 3)
    (hspan : ∀ σ ∈ Finset.univ.filter (fun σ : Fin k → Fin 3 =>
        (∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0) ∧
        Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card),
      ∃ α β : ℚ, ∀ i : Fin k,
        ((((σ i).val : ℤ) - 1 : ℤ) : ℚ) =
          α * ((((u i).val : ℤ) - 1 : ℤ) : ℚ) + β * ((((v i).val : ℤ) - 1 : ℤ) : ℚ))
    (p q : Fin k)
    (hdet_q : ((((u p).val : ℤ) - 1 : ℤ) : ℚ) * ((((v q).val : ℤ) - 1 : ℤ) : ℚ) -
      ((((u q).val : ℤ) - 1 : ℤ) : ℚ) * ((((v p).val : ℤ) - 1 : ℤ) : ℚ) ≠ 0) : False := by
  set S_odd : Finset (Fin k → Fin 3) :=
    Finset.univ.filter (fun σ : Fin k → Fin 3 =>
      (∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0) ∧
      Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card)
  have hf3_lt : 4 * ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) < A := by norm_num; linarith
  -- Uniqueness on span_Q(u, v) from (p, q) coordinates
  have huniq : ∀ α β : ℚ,
      α * ((((u p).val : ℤ) - 1 : ℤ) : ℚ) + β * ((((v p).val : ℤ) - 1 : ℤ) : ℚ) = 0 →
      α * ((((u q).val : ℤ) - 1 : ℤ) : ℚ) + β * ((((v q).val : ℤ) - 1 : ℤ) : ℚ) = 0 →
      α = 0 ∧ β = 0 := by
    intro α β hp0 hq0
    have hα : α * (((((u p).val : ℤ) - 1 : ℤ) : ℚ) * ((((v q).val : ℤ) - 1 : ℤ) : ℚ) -
        ((((u q).val : ℤ) - 1 : ℤ) : ℚ) * ((((v p).val : ℤ) - 1 : ℤ) : ℚ)) = 0 := by
      linear_combination ((((v q).val : ℤ) - 1 : ℤ) : ℚ) * hp0 - ((((v p).val : ℤ) - 1 : ℤ) : ℚ) * hq0
    have hβ : β * (((((u p).val : ℤ) - 1 : ℤ) : ℚ) * ((((v q).val : ℤ) - 1 : ℤ) : ℚ) -
        ((((u q).val : ℤ) - 1 : ℤ) : ℚ) * ((((v p).val : ℤ) - 1 : ℤ) : ℚ)) = 0 := by
      linear_combination ((((u p).val : ℤ) - 1 : ℤ) : ℚ) * hq0 - ((((u q).val : ℤ) - 1 : ℤ) : ℚ) * hp0
    exact ⟨(mul_eq_zero.mp hα).resolve_right hdet_q, (mul_eq_zero.mp hβ).resolve_right hdet_q⟩
  -- Projection σ ↦ (σ p, σ q) is injective on S_odd and avoids (1, 1)
  let proj : (Fin k → Fin 3) → Fin 3 × Fin 3 := fun σ => (σ p, σ q)
  have hproj_inj : Set.InjOn proj (S_odd : Set (Fin k → Fin 3)) := by
    intro σ₁ h1 σ₂ h2 heq
    obtain ⟨α₁, β₁, hsp1⟩ := hspan σ₁ h1
    obtain ⟨α₂, β₂, hsp2⟩ := hspan σ₂ h2
    have hp_eq : σ₁ p = σ₂ p := congr_arg Prod.fst heq
    have hq_eq : σ₁ q = σ₂ q := congr_arg Prod.snd heq
    have ⟨hα, hβ⟩ := huniq (α₁ - α₂) (β₁ - β₂)
      (by have h1p := hsp1 p; have h2p := hsp2 p; rw [hp_eq] at h1p; linarith)
      (by have h1q := hsp1 q; have h2q := hsp2 q; rw [hq_eq] at h1q; linarith)
    ext i
    have h1i := hsp1 i; have h2i := hsp2 i
    have hval_eq : ((((σ₁ i).val : ℤ) - 1 : ℤ) : ℚ) = ((((σ₂ i).val : ℤ) - 1 : ℤ) : ℚ) := by
      rw [sub_eq_zero.mp hα, sub_eq_zero.mp hβ] at h1i; linarith
    have hval_z : (((σ₁ i).val : ℤ) - 1) = (((σ₂ i).val : ℤ) - 1) := by exact_mod_cast hval_eq
    omega
  have hproj_ne11 : ∀ σ ∈ S_odd, proj σ ≠ (1, 1) := by
    intro σ hσ h11
    obtain ⟨α, β, hsp⟩ := hspan σ hσ
    have hp1 : σ p = 1 := congr_arg Prod.fst h11
    have hq1 : σ q = 1 := congr_arg Prod.snd h11
    have ⟨hα, hβ⟩ := huniq α β
      (by have hp := hsp p; rw [hp1] at hp; simp only [Fin.val_one, Nat.cast_one, sub_self, Int.cast_zero] at hp; linarith)
      (by have hq := hsp q; rw [hq1] at hq; simp only [Fin.val_one, Nat.cast_one, sub_self, Int.cast_zero] at hq; linarith)
    have hall1 : ∀ i, σ i = 1 := fun i => by
      have hi := hsp i; rw [hα, hβ] at hi; simp only [zero_mul, add_zero] at hi
      have hz : (((σ i).val : ℤ) - 1) = 0 := by exact_mod_cast hi
      exact fin3_eq_one_of_val_sub_one_eq_zero hz
    have h0 : (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card = 0 := by simp [hall1]
    have hodd := (Finset.mem_filter.mp hσ).2.2
    rw [h0] at hodd; exact Nat.not_odd_zero hodd
  -- Helper: negation of a Fin 3 vector preserves S_odd and negates proj
  let neg3 : (Fin k → Fin 3) → (Fin k → Fin 3) := fun σ i =>
    if σ i = 0 then 2 else if σ i = 2 then 0 else 1
  have hneg3_val : ∀ (σ : Fin k → Fin 3) (i : Fin k),
      (((neg3 σ i).val : ℤ) - 1) = -(((σ i).val : ℤ) - 1) := by
    intro σ i; dsimp [neg3]; generalize h : σ i = x; fin_cases x <;> decide
  have hneg3_mem : ∀ σ ∈ S_odd, neg3 σ ∈ S_odd := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · have hsum : ∑ j : Fin k, (((neg3 σ j).val : ℤ) - 1) * (w j : ℤ) =
          -(∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [hneg3_val]; ring
      rw [hsum, hσ.2.1, neg_zero]
    · have hsupp : Finset.univ.filter (fun j : Fin k => neg3 σ j ≠ 1) =
          Finset.univ.filter (fun j : Fin k => σ j ≠ 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg3]
        generalize h : σ j = x; fin_cases x <;> decide
      rw [hsupp]; exact hσ.2.2
  -- Parity exclusion: cannot have both axes (2,1) and (1,2) plus a diagonal (2,2) or (2,0)
  have hno_both_axes_diag : ∀ a ∈ S_odd, ∀ b ∈ S_odd, ∀ c ∈ S_odd,
      proj a = (2, 1) → proj b = (1, 2) → ¬ (proj c = (2, 2) ∨ proj c = (2, 0)) := by
    intro a ha b hb c hc hpa hpb hpc
    obtain ⟨αa, βa, hspa⟩ := hspan a ha
    obtain ⟨αb, βb, hspb⟩ := hspan b hb
    obtain ⟨αc, βc, hspc⟩ := hspan c hc
    have hap : a p = 2 := congr_arg Prod.fst hpa
    have haq : a q = 1 := congr_arg Prod.snd hpa
    have hbp : b p = 1 := congr_arg Prod.fst hpb
    have hbq : b q = 2 := congr_arg Prod.snd hpb
    rcases hpc with hpc | hpc
    · have hcp : c p = 2 := congr_arg Prod.fst hpc
      have hcq : c q = 2 := congr_arg Prod.snd hpc
      have ⟨hα, hβ⟩ := huniq (αa + αb - αc) (βa + βb - βc)
        (by have := hspa p; have := hspb p; have := hspc p; rw [hap, hbp, hcp] at *; norm_num at *; linarith)
        (by have := hspa q; have := hspb q; have := hspc q; rw [haq, hbq, hcq] at *; norm_num at *; linarith)
      have hce : ∀ i : Fin k, (((c i).val : ℤ) - 1) = (((a i).val : ℤ) - 1) + (((b i).val : ℤ) - 1) := fun i => by
        have ha' := hspa i; have hb' := hspb i; have hc' := hspc i
        have hq : ((((c i).val : ℤ) - 1 : ℤ) : ℚ) =
            ((((a i).val : ℤ) - 1 : ℤ) : ℚ) + ((((b i).val : ℤ) - 1 : ℤ) : ℚ) := by
          linear_combination hc' - ha' - hb' - hα * ((((u i).val : ℤ) - 1 : ℤ) : ℚ) -
            hβ * ((((v i).val : ℤ) - 1 : ℤ) : ℚ)
        exact_mod_cast hq
      have hsum_c : ∑ i : Fin k, (((c i).val : ℤ) - 1) =
          (∑ i : Fin k, (((a i).val : ℤ) - 1)) + (∑ i : Fin k, (((b i).val : ℤ) - 1)) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => hce i
      have hoa := (odd_sum_iff_odd_supp a).mpr (Finset.mem_filter.mp ha).2.2
      have hob := (odd_sum_iff_odd_supp b).mpr (Finset.mem_filter.mp hb).2.2
      have hoc := (odd_sum_iff_odd_supp c).mpr (Finset.mem_filter.mp hc).2.2
      rw [hsum_c] at hoc
      obtain ⟨ma, hma⟩ := hoa; obtain ⟨mb, hmb⟩ := hob; obtain ⟨mc, hmc⟩ := hoc; omega
    · have hcp : c p = 2 := congr_arg Prod.fst hpc
      have hcq : c q = 0 := congr_arg Prod.snd hpc
      have ⟨hα, hβ⟩ := huniq (αa - αb - αc) (βa - βb - βc)
        (by have := hspa p; have := hspb p; have := hspc p; rw [hap, hbp, hcp] at *; norm_num at *; linarith)
        (by have := hspa q; have := hspb q; have := hspc q; rw [haq, hbq, hcq] at *; norm_num at *; linarith)
      have hce : ∀ i : Fin k, (((c i).val : ℤ) - 1) = (((a i).val : ℤ) - 1) - (((b i).val : ℤ) - 1) := fun i => by
        have ha' := hspa i; have hb' := hspb i; have hc' := hspc i
        have hq : ((((c i).val : ℤ) - 1 : ℤ) : ℚ) =
            ((((a i).val : ℤ) - 1 : ℤ) : ℚ) - ((((b i).val : ℤ) - 1 : ℤ) : ℚ) := by
          linear_combination hc' - ha' + hb' - hα * ((((u i).val : ℤ) - 1 : ℤ) : ℚ) -
            hβ * ((((v i).val : ℤ) - 1 : ℤ) : ℚ)
        exact_mod_cast hq
      have hsum_c : ∑ i : Fin k, (((c i).val : ℤ) - 1) =
          (∑ i : Fin k, (((a i).val : ℤ) - 1)) - (∑ i : Fin k, (((b i).val : ℤ) - 1)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => hce i
      have hoa := (odd_sum_iff_odd_supp a).mpr (Finset.mem_filter.mp ha).2.2
      have hob := (odd_sum_iff_odd_supp b).mpr (Finset.mem_filter.mp hb).2.2
      have hoc := (odd_sum_iff_odd_supp c).mpr (Finset.mem_filter.mp hc).2.2
      rw [hsum_c] at hoc
      obtain ⟨ma, hma⟩ := hoa; obtain ⟨mb, hmb⟩ := hob; obtain ⟨mc, hmc⟩ := hoc; omega
  -- Image of S_odd under proj
  set img : Finset (Fin 3 × Fin 3) := S_odd.image proj
  have hcard_eq : img.card = S_odd.card := Finset.card_image_of_injOn hproj_inj
  have hsym_img : ∀ x y : Fin 3, (x, y) ∈ img →
      ((if x = 0 then 2 else if x = 2 then 0 else 1), (if y = 0 then 2 else if y = 2 then 0 else 1)) ∈ img := by
    intro x y hmem
    obtain ⟨σ, hσ, hproj⟩ := Finset.mem_image.mp hmem
    refine Finset.mem_image.mpr ⟨neg3 σ, hneg3_mem σ hσ, ?_⟩
    have hx : σ p = x := congr_arg Prod.fst hproj
    have hy : σ q = y := congr_arg Prod.snd hproj
    ext <;> dsimp [proj, neg3] <;> simp [hx, hy]
  -- Case split on S_odd.card ≤ 4 vs S_odd.card ≥ 5
  by_cases hcard4 : S_odd.card ≤ 4
  · have hsum_ub : ∑ σ ∈ S_odd,
        (A + 2 * ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℝ) * W) /
          (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card ≤
        (S_odd.card : ℝ) * ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) := by
      calc
        _ ≤ ∑ _ ∈ S_odd, ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) :=
          Finset.sum_le_sum fun σ hσ => weight_le_of_ge hA_pos hW_nn (by omega)
            (odd_supp_ge_three w hw σ (Finset.mem_filter.mp hσ).2.1 (Finset.mem_filter.mp hσ).2.2)
        _ = (S_odd.card : ℝ) * ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hcard4r : (S_odd.card : ℝ) ≤ 4 := by exact_mod_cast hcard4
    have hf3_nn : 0 ≤ (A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3 := div_nonneg (by linarith) (by norm_num)
    nlinarith
  · -- S_odd.card > 4, so at least 3 antipodal pairs are hit!
    -- Since both axes + a diagonal is impossible, the hit pairs MUST be one axis + both diagonals (6 elements).
    have h11_not : ((1 : Fin 3), (1 : Fin 3)) ∉ img := fun h => by
      obtain ⟨σ, hσ, hpeq⟩ := Finset.mem_image.mp h
      exact hproj_ne11 σ hσ hpeq
    -- Check if (2, 1) and (1, 2) are both in img -> then neither (2,2) nor (2,0) nor (0,0) nor (0,2) is in img -> card ≤ 4!
    have hnot_both_axes : ¬ (((2 : Fin 3), (1 : Fin 3)) ∈ img ∧ ((1 : Fin 3), (2 : Fin 3)) ∈ img) := by
      rintro ⟨h21, h12⟩
      obtain ⟨a, ha, hpa⟩ := Finset.mem_image.mp h21
      obtain ⟨b, hb, hpb⟩ := Finset.mem_image.mp h12
      have hsub : img ⊆ {(2, 1), (0, 1), (1, 2), (1, 0)} := by
        intro xy hxy
        rcases xy with ⟨x, y⟩
        fin_cases x <;> fin_cases y
        · exfalso; have h22 := hsym_img 0 0 hxy; simp at h22
          obtain ⟨c, hc, hpc⟩ := Finset.mem_image.mp h22
          exact hno_both_axes_diag a ha b hb c hc hpa hpb (Or.inl hpc)
        · simp
        · exfalso; have h20 := hsym_img 0 2 hxy; simp at h20
          obtain ⟨c, hc, hpc⟩ := Finset.mem_image.mp h20
          exact hno_both_axes_diag a ha b hb c hc hpa hpb (Or.inr hpc)
        · simp
        · exact (h11_not hxy).elim
        · simp
        · exfalso; obtain ⟨c, hc, hpc⟩ := Finset.mem_image.mp hxy
          exact hno_both_axes_diag a ha b hb c hc hpa hpb (Or.inr hpc)
        · simp
        · exfalso; obtain ⟨c, hc, hpc⟩ := Finset.mem_image.mp hxy
          exact hno_both_axes_diag a ha b hb c hc hpa hpb (Or.inl hpc)
      have hle4 : img.card ≤ 4 := le_trans (Finset.card_le_card hsub) (by decide)
      omega
    -- Helper: if 3 elements a, b, c ∈ S_odd satisfy b + c = 2*a on (p, q) and b ≠ a, then |supp b| ≥ 5 and |supp c| ≥ 5
    have hsupp5_of_mid : ∀ a ∈ S_odd, ∀ b ∈ S_odd, ∀ c ∈ S_odd,
        (((b p).val : ℤ) - 1) + (((c p).val : ℤ) - 1) = 2 * (((a p).val : ℤ) - 1) →
        (((b q).val : ℤ) - 1) + (((c q).val : ℤ) - 1) = 2 * (((a q).val : ℤ) - 1) →
        proj b ≠ proj a →
        5 ≤ (Finset.univ.filter (fun j : Fin k => b j ≠ 1)).card ∧
        5 ≤ (Finset.univ.filter (fun j : Fin k => c j ≠ 1)).card := by
      intro a ha b hb c hc hmp hmq hba
      obtain ⟨αa, βa, hspa⟩ := hspan a ha
      obtain ⟨αb, βb, hspb⟩ := hspan b hb
      obtain ⟨αc, βc, hspc⟩ := hspan c hc
      have ⟨hα, hβ⟩ := huniq (αb + αc - 2 * αa) (βb + βc - 2 * βa)
        (by
          have hap := hspa p; have hbp := hspb p; have hcp := hspc p
          have hmp' : ((((b p).val : ℤ) - 1 : ℤ) : ℚ) + ((((c p).val : ℤ) - 1 : ℤ) : ℚ) =
              2 * ((((a p).val : ℤ) - 1 : ℤ) : ℚ) := by exact_mod_cast hmp
          linear_combination -hbp - hcp + 2 * hap + hmp')
        (by
          have haq := hspa q; have hbq := hspb q; have hcq := hspc q
          have hmq' : ((((b q).val : ℤ) - 1 : ℤ) : ℚ) + ((((c q).val : ℤ) - 1 : ℤ) : ℚ) =
              2 * ((((a q).val : ℤ) - 1 : ℤ) : ℚ) := by exact_mod_cast hmq
          linear_combination -hbq - hcq + 2 * haq + hmq')
      have hmid : ∀ i : Fin k, (((b i).val : ℤ) - 1) + (((c i).val : ℤ) - 1) = 2 * (((a i).val : ℤ) - 1) := fun i => by
        have ha' := hspa i; have hb' := hspb i; have hc' := hspc i
        have hq : ((((b i).val : ℤ) - 1 : ℤ) : ℚ) + ((((c i).val : ℤ) - 1 : ℤ) : ℚ) =
            2 * ((((a i).val : ℤ) - 1 : ℤ) : ℚ) := by
          linear_combination hb' + hc' - 2 * ha' + hα * ((((u i).val : ℤ) - 1 : ℤ) : ℚ) +
            hβ * ((((v i).val : ℤ) - 1 : ℤ) : ℚ)
        exact_mod_cast hq
      have hsub_ab : Finset.univ.filter (fun j : Fin k => a j ≠ 1) ⊆
          Finset.univ.filter (fun j : Fin k => b j ≠ 1) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ j, (fin3_mid_supp (hmid j)).1 hj.2⟩
      have hbc_eq : Finset.univ.filter (fun j : Fin k => b j ≠ 1) =
          Finset.univ.filter (fun j : Fin k => c j ≠ 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (fin3_mid_supp (hmid j)).2.1
      have hne_ab : ∃ j : Fin k, a j = 1 ∧ b j ≠ 1 := by
        have hne : b ≠ a := fun h => hba (by rw [h])
        obtain ⟨j, hj⟩ : ∃ j : Fin k, b j ≠ a j := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        exact ⟨j, (fin3_mid_supp (hmid j)).2.2 hj⟩
      obtain ⟨j₀, hj₀a, hj₀b⟩ := hne_ab
      have hss : Finset.univ.filter (fun j : Fin k => a j ≠ 1) ⊂
          Finset.univ.filter (fun j : Fin k => b j ≠ 1) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub_ab, fun heq => by
          have hmem : j₀ ∈ Finset.univ.filter (fun j : Fin k => b j ≠ 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀b⟩
          rw [← heq, Finset.mem_filter] at hmem
          exact hmem.2 hj₀a⟩
      have hlt_ab : (Finset.univ.filter (fun j : Fin k => a j ≠ 1)).card <
          (Finset.univ.filter (fun j : Fin k => b j ≠ 1)).card := Finset.card_lt_card hss
      have ha3 := odd_supp_ge_three w hw a (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp ha).2.2
      have hbo := (Finset.mem_filter.mp hb).2.2
      have hb5 : 5 ≤ (Finset.univ.filter (fun j : Fin k => b j ≠ 1)).card := by
        obtain ⟨m, hm⟩ := hbo; omega
      rw [← hbc_eq]; exact ⟨hb5, hb5⟩
    -- Since card > 4 and not both axes, all 4 diagonal points (2,2), (0,0), (2,0), (0,2) must be in img, plus one axis pair!
    have hdiag_mem : ((2 : Fin 3), (2 : Fin 3)) ∈ img ∧ ((2 : Fin 3), (0 : Fin 3)) ∈ img ∧
        ((0 : Fin 3), (2 : Fin 3)) ∈ img ∧ ((0 : Fin 3), (0 : Fin 3)) ∈ img := by
      have hcard_gt4 : 4 < img.card := by omega
      -- If any of the 4 diagonals is missing, its antipodal is also missing, so at most 1 diagonal pair + 1 axis pair -> card ≤ 4!
      have h22 : ((2 : Fin 3), (2 : Fin 3)) ∈ img := by
        by_contra hnot
        have h00 : ((0 : Fin 3), (0 : Fin 3)) ∉ img := fun h => hnot (by simpa using hsym_img 0 0 h)
        by_cases h21 : ((2 : Fin 3), (1 : Fin 3)) ∈ img
        · have h12 : ((1 : Fin 3), (2 : Fin 3)) ∉ img := fun h => hnot_both_axes ⟨h21, h⟩
          have h10 : ((1 : Fin 3), (0 : Fin 3)) ∉ img := fun h => h12 (by simpa using hsym_img 1 0 h)
          have hsub : img ⊆ {(2, 1), (0, 1), (2, 0), (0, 2)} := by
            intro ⟨x, y⟩ hxy
            fin_cases x <;> fin_cases y
            · exact (h00 hxy).elim
            · decide
            · decide
            · exact (h10 hxy).elim
            · exact (h11_not hxy).elim
            · exact (h12 hxy).elim
            · decide
            · decide
            · exact (hnot hxy).elim
          have := le_trans (Finset.card_le_card hsub) (by decide : ({(2, 1), (0, 1), (2, 0), (0, 2)} : Finset (Fin 3 × Fin 3)).card ≤ 4)
          omega
        · have h01 : ((0 : Fin 3), (1 : Fin 3)) ∉ img := fun h => h21 (by simpa using hsym_img 0 1 h)
          have hsub : img ⊆ {(1, 2), (1, 0), (2, 0), (0, 2)} := by
            intro ⟨x, y⟩ hxy
            fin_cases x <;> fin_cases y
            · exact (h00 hxy).elim
            · exact (h01 hxy).elim
            · decide
            · decide
            · exact (h11_not hxy).elim
            · decide
            · decide
            · exact (h21 hxy).elim
            · exact (hnot hxy).elim
          have := le_trans (Finset.card_le_card hsub) (by decide : ({(1, 2), (1, 0), (2, 0), (0, 2)} : Finset (Fin 3 × Fin 3)).card ≤ 4)
          omega
      have h20 : ((2 : Fin 3), (0 : Fin 3)) ∈ img := by
        by_contra hnot
        have h02 : ((0 : Fin 3), (2 : Fin 3)) ∉ img := fun h => hnot (by simpa using hsym_img 0 2 h)
        by_cases h21 : ((2 : Fin 3), (1 : Fin 3)) ∈ img
        · have h12 : ((1 : Fin 3), (2 : Fin 3)) ∉ img := fun h => hnot_both_axes ⟨h21, h⟩
          have h10 : ((1 : Fin 3), (0 : Fin 3)) ∉ img := fun h => h12 (by simpa using hsym_img 1 0 h)
          have hsub : img ⊆ {(2, 1), (0, 1), (2, 2), (0, 0)} := by
            intro ⟨x, y⟩ hxy
            fin_cases x <;> fin_cases y
            · decide
            · decide
            · exact (h02 hxy).elim
            · exact (h10 hxy).elim
            · exact (h11_not hxy).elim
            · exact (h12 hxy).elim
            · exact (hnot hxy).elim
            · decide
            · decide
          have := le_trans (Finset.card_le_card hsub) (by decide : ({(2, 1), (0, 1), (2, 2), (0, 0)} : Finset (Fin 3 × Fin 3)).card ≤ 4)
          omega
        · have h01 : ((0 : Fin 3), (1 : Fin 3)) ∉ img := fun h => h21 (by simpa using hsym_img 0 1 h)
          have hsub : img ⊆ {(1, 2), (1, 0), (2, 2), (0, 0)} := by
            intro ⟨x, y⟩ hxy
            fin_cases x <;> fin_cases y
            · decide
            · exact (h01 hxy).elim
            · exact (h02 hxy).elim
            · decide
            · exact (h11_not hxy).elim
            · decide
            · exact (hnot hxy).elim
            · exact (h21 hxy).elim
            · decide
          have := le_trans (Finset.card_le_card hsub) (by decide : ({(1, 2), (1, 0), (2, 2), (0, 0)} : Finset (Fin 3 × Fin 3)).card ≤ 4)
          omega
      exact ⟨h22, h20, by simpa using hsym_img 2 0 h20, by simpa using hsym_img 2 2 h22⟩
    obtain ⟨h22, h20, h02, h00⟩ := hdiag_mem
    obtain ⟨s22, hs22, hp22⟩ := Finset.mem_image.mp h22
    obtain ⟨s20, hs20, hp20⟩ := Finset.mem_image.mp h20
    obtain ⟨s02, hs02, hp02⟩ := Finset.mem_image.mp h02
    obtain ⟨s00, hs00, hp00⟩ := Finset.mem_image.mp h00
    -- One of the two axes (2,1) or (1,2) must be in img (otherwise img ⊆ 4 diagonals -> card ≤ 4)
    have haxis : ((2 : Fin 3), (1 : Fin 3)) ∈ img ∨ ((1 : Fin 3), (2 : Fin 3)) ∈ img := by
      by_contra hneither
      push Not at hneither
      have h01 : ((0 : Fin 3), (1 : Fin 3)) ∉ img := fun h => hneither.1 (by simpa using hsym_img 0 1 h)
      have h10 : ((1 : Fin 3), (0 : Fin 3)) ∉ img := fun h => hneither.2 (by simpa using hsym_img 1 0 h)
      have hsub : img ⊆ {(2, 2), (2, 0), (0, 2), (0, 0)} := by
        intro ⟨x, y⟩ hxy
        fin_cases x <;> fin_cases y
        · decide
        · exact (h01 hxy).elim
        · decide
        · exact (h10 hxy).elim
        · exact (h11_not hxy).elim
        · exact (hneither.2 hxy).elim
        · decide
        · exact (hneither.1 hxy).elim
        · decide
      have := le_trans (Finset.card_le_card hsub) (by decide : ({(2, 2), (2, 0), (0, 2), (0, 0)} : Finset (Fin 3 × Fin 3)).card ≤ 4)
      omega
    -- In either case, every element of S_odd with diagonal projection has supp.card ≥ 5, and S_odd.card = 6!
    have hdiag5 : ∀ σ ∈ S_odd, proj σ ∈ ({(2, 2), (2, 0), (0, 2), (0, 0)} : Finset (Fin 3 × Fin 3)) →
        5 ≤ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card := by
      have h22p : s22 p = 2 := congr_arg Prod.fst hp22
      have h22q : s22 q = 2 := congr_arg Prod.snd hp22
      have h20p : s20 p = 2 := congr_arg Prod.fst hp20
      have h20q : s20 q = 0 := congr_arg Prod.snd hp20
      have h02p : s02 p = 0 := congr_arg Prod.fst hp02
      have h02q : s02 q = 2 := congr_arg Prod.snd hp02
      have h00p : s00 p = 0 := congr_arg Prod.fst hp00
      have h00q : s00 q = 0 := congr_arg Prod.snd hp00
      rcases haxis with h21 | h12
      · obtain ⟨a, ha, hpa⟩ := Finset.mem_image.mp h21
        have hap : a p = 2 := congr_arg Prod.fst hpa
        have haq : a q = 1 := congr_arg Prod.snd hpa
        have hpair1 := hsupp5_of_mid a ha s22 hs22 s20 hs20
          (by rw [hap, h22p, h20p]; decide)
          (by rw [haq, h22q, h20q]; decide)
          (by rw [hp22, hpa]; decide)
        have hpair2 := hsupp5_of_mid (neg3 a) (hneg3_mem a ha) s00 hs00 s02 hs02
          (by dsimp [neg3]; rw [hap, h00p, h02p]; decide)
          (by dsimp [neg3]; rw [haq, h00q, h02q]; decide)
          (by dsimp [proj, neg3]; rw [h00p, h00q, hap, haq]; decide)
        intro σ hσ hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h
        · rw [hproj_inj hσ hs22 (h.trans hp22.symm)]; exact hpair1.1
        · rw [hproj_inj hσ hs20 (h.trans hp20.symm)]; exact hpair1.2
        · rw [hproj_inj hσ hs02 (h.trans hp02.symm)]; exact hpair2.2
        · rw [hproj_inj hσ hs00 (h.trans hp00.symm)]; exact hpair2.1
      · obtain ⟨a, ha, hpa⟩ := Finset.mem_image.mp h12
        have hap : a p = 1 := congr_arg Prod.fst hpa
        have haq : a q = 2 := congr_arg Prod.snd hpa
        have hpair1 := hsupp5_of_mid a ha s22 hs22 s02 hs02
          (by rw [hap, h22p, h02p]; decide)
          (by rw [haq, h22q, h02q]; decide)
          (by rw [hp22, hpa]; decide)
        have hpair2 := hsupp5_of_mid (neg3 a) (hneg3_mem a ha) s00 hs00 s20 hs20
          (by dsimp [neg3]; rw [hap, h00p, h20p]; decide)
          (by dsimp [neg3]; rw [haq, h00q, h20q]; decide)
          (by dsimp [proj, neg3]; rw [h00p, h00q, hap, haq]; decide)
        intro σ hσ hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h
        · rw [hproj_inj hσ hs22 (h.trans hp22.symm)]; exact hpair1.1
        · rw [hproj_inj hσ hs20 (h.trans hp20.symm)]; exact hpair2.2
        · rw [hproj_inj hσ hs02 (h.trans hp02.symm)]; exact hpair1.2
        · rw [hproj_inj hσ hs00 (h.trans hp00.symm)]; exact hpair2.1
    -- Split S_odd into diagonals (card = 4, each ≤ f(5)) and non-diagonals (card ≤ 2, each ≤ f(3))
    set D : Finset (Fin 3 × Fin 3) := {(2, 2), (2, 0), (0, 2), (0, 0)}
    have hsplit := (Finset.sum_filter_add_sum_filter_not S_odd (fun σ => proj σ ∈ D)
      (fun σ => (A + 2 * ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℝ) * W) /
        (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card)).symm
    rw [hsplit] at hbound
    have hD_card : (S_odd.filter (fun σ => proj σ ∈ D)).card ≤ 4 := by
      have hinj : Set.InjOn proj ((S_odd.filter (fun σ => proj σ ∈ D)) : Set (Fin k → Fin 3)) :=
        fun a ha b hb => hproj_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
      rw [← Finset.card_image_of_injOn hinj]
      refine le_trans (Finset.card_le_card ?_) (by decide : D.card ≤ 4)
      intro x hx; obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hσ).2
    have hND_card : (S_odd.filter (fun σ => proj σ ∉ D)).card ≤ 2 := by
      have hinj : Set.InjOn proj ((S_odd.filter (fun σ => proj σ ∉ D)) : Set (Fin k → Fin 3)) :=
        fun a ha b hb => hproj_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
      rw [← Finset.card_image_of_injOn hinj]
      rcases haxis with h21 | h12
      · have h12' : ((1 : Fin 3), (2 : Fin 3)) ∉ img := fun h => hnot_both_axes ⟨h21, h⟩
        have h10' : ((1 : Fin 3), (0 : Fin 3)) ∉ img := fun h => h12' (by simpa using hsym_img 1 0 h)
        refine le_trans (Finset.card_le_card ?_) (by decide : ({(2, 1), (0, 1)} : Finset (Fin 3 × Fin 3)).card ≤ 2)
        intro ⟨x, y⟩ hxy
        obtain ⟨σ, hσ, hpeq⟩ := Finset.mem_image.mp hxy
        have hσS := (Finset.mem_filter.mp hσ).1
        have hnotD : (x, y) ∉ D := by rw [← hpeq]; exact (Finset.mem_filter.mp hσ).2
        have himg : (x, y) ∈ img := Finset.mem_image.mpr ⟨σ, hσS, hpeq⟩
        fin_cases x <;> fin_cases y
        · exact (hnotD (by decide)).elim
        · decide
        · exact (hnotD (by decide)).elim
        · exact (h10' himg).elim
        · exact (h11_not himg).elim
        · exact (h12' himg).elim
        · exact (hnotD (by decide)).elim
        · decide
        · exact (hnotD (by decide)).elim
      · have h21' : ((2 : Fin 3), (1 : Fin 3)) ∉ img := fun h => hnot_both_axes ⟨h, h12⟩
        have h01' : ((0 : Fin 3), (1 : Fin 3)) ∉ img := fun h => h21' (by simpa using hsym_img 0 1 h)
        refine le_trans (Finset.card_le_card ?_) (by decide : ({(1, 2), (1, 0)} : Finset (Fin 3 × Fin 3)).card ≤ 2)
        intro ⟨x, y⟩ hxy
        obtain ⟨σ, hσ, hpeq⟩ := Finset.mem_image.mp hxy
        have hσS := (Finset.mem_filter.mp hσ).1
        have hnotD : (x, y) ∉ D := by rw [← hpeq]; exact (Finset.mem_filter.mp hσ).2
        have himg : (x, y) ∈ img := Finset.mem_image.mpr ⟨σ, hσS, hpeq⟩
        fin_cases x <;> fin_cases y
        · exact (hnotD (by decide)).elim
        · exact (h01' himg).elim
        · exact (hnotD (by decide)).elim
        · decide
        · exact (h11_not himg).elim
        · decide
        · exact (hnotD (by decide)).elim
        · exact (h21' himg).elim
        · exact (hnotD (by decide)).elim
    have hsumD : ∑ σ ∈ S_odd.filter (fun σ => proj σ ∈ D),
        (A + 2 * ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℝ) * W) /
          (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card ≤
        4 * ((A + 2 * (5 : ℝ) * W) / (2 : ℝ) ^ 5) := by
      have h1 : _ ≤ ∑ _ ∈ S_odd.filter (fun σ => proj σ ∈ D), ((A + 2 * (5 : ℝ) * W) / (2 : ℝ) ^ 5) :=
        Finset.sum_le_sum fun σ hσ => weight_le_of_ge hA_pos hW_nn (by decide)
          (hdiag5 σ (Finset.mem_filter.mp hσ).1 (Finset.mem_filter.mp hσ).2)
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hD_r : ((S_odd.filter (fun σ => proj σ ∈ D)).card : ℝ) ≤ 4 := by exact_mod_cast hD_card
      have hf5_nn : 0 ≤ (A + 2 * (5 : ℝ) * W) / (2 : ℝ) ^ 5 := div_nonneg (by linarith) (by norm_num)
      exact le_trans h1 (mul_le_mul_of_nonneg_right hD_r hf5_nn)
    have hsumND : ∑ σ ∈ S_odd.filter (fun σ => proj σ ∉ D),
        (A + 2 * ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℝ) * W) /
          (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card ≤
        2 * ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) := by
      have h1 : _ ≤ ∑ _ ∈ S_odd.filter (fun σ => proj σ ∉ D), ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) :=
        Finset.sum_le_sum fun σ hσ => weight_le_of_ge hA_pos hW_nn (by decide)
          (odd_supp_ge_three w hw σ (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2.1
            (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2.2)
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hND_r : ((S_odd.filter (fun σ => proj σ ∉ D)).card : ℝ) ≤ 2 := by exact_mod_cast hND_card
      have hf3_nn : 0 ≤ (A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3 := div_nonneg (by linarith) (by norm_num)
      exact le_trans h1 (mul_le_mul_of_nonneg_right hND_r hf3_nn)
    have htotal_lt : 4 * ((A + 2 * (5 : ℝ) * W) / (2 : ℝ) ^ 5) +
        2 * ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) < A := by norm_num; linarith
    linarith

private lemma exists_three_indep_odd_relations {k : ℕ} (hk : 13 ≤ k) (w : Fin k → ℕ)
    (hw : ∀ i, 0 < w i)
    (hno : ¬ ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) :
    ∃ c : Fin 3 → Fin k → ℤ, (∀ r i, -1 ≤ c r i ∧ c r i ≤ 1) ∧
      (∀ r, ∑ i, c r i * (w i : ℤ) = 0 ∧ Odd (∑ i, c r i)) ∧
      ∀ a : Fin 3 → ℤ, (∀ i, ∑ r, a r * c r i = 0) → ∀ r, a r = 0 := by
  have hbound := yigillkimbu_odd_sum_bound (by omega : 10 ≤ k) w hno
  dsimp only at hbound
  set W : ℝ := (Real.sin (Real.pi / ((k + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ))) ^ 2
  set A : ℝ := 1 - (k : ℝ) * W
  have hW_nn : 0 ≤ W := sq_nonneg _
  have hA_pos : 0 < A := by dsimp [A, W]; linarith [tan_sq_bound_k10 (by omega : 10 ≤ k)]
  have h6W : 6 * W < A := by dsimp [A, W]; linarith [tan_sq_bound_k13 hk]
  set S_odd : Finset (Fin k → Fin 3) :=
    Finset.univ.filter (fun σ : Fin k → Fin 3 =>
      (∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0) ∧
      Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card)
  change A ≤ ∑ σ ∈ S_odd,
    (A + 2 * ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℝ) * W) /
      (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card at hbound
  have hval_bnd : ∀ (σ : Fin k → Fin 3) (i : Fin k), -1 ≤ (((σ i).val : ℤ) - 1) ∧ (((σ i).val : ℤ) - 1) ≤ 1 := by
    intro σ i; have := (σ i).isLt; omega
  have hf3_lt : 4 * ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) < A := by norm_num; linarith
  by_contra hno3
  have hdep3 : ∀ σ₀ ∈ S_odd, ∀ σ₁ ∈ S_odd, ∀ σ₂ ∈ S_odd,
      ∃ a₀ a₁ a₂ : ℤ, (a₀ ≠ 0 ∨ a₁ ≠ 0 ∨ a₂ ≠ 0) ∧
        ∀ i : Fin k, a₀ * (((σ₀ i).val : ℤ) - 1) + a₁ * (((σ₁ i).val : ℤ) - 1) +
          a₂ * (((σ₂ i).val : ℤ) - 1) = 0 := by
    intro σ₀ h0 σ₁ h1 σ₂ h2
    by_contra hall
    push Not at hall
    apply hno3
    let c : Fin 3 → Fin k → ℤ := fun r i =>
      match r with
      | ⟨0, _⟩ => ((σ₀ i).val : ℤ) - 1
      | ⟨1, _⟩ => ((σ₁ i).val : ℤ) - 1
      | ⟨2, _⟩ => ((σ₂ i).val : ℤ) - 1
    refine ⟨c, fun r i => by fin_cases r <;> exact hval_bnd _ i, fun r => ?_, fun a ha r => ?_⟩
    · fin_cases r
      · exact ⟨(Finset.mem_filter.mp h0).2.1, (odd_sum_iff_odd_supp σ₀).mpr (Finset.mem_filter.mp h0).2.2⟩
      · exact ⟨(Finset.mem_filter.mp h1).2.1, (odd_sum_iff_odd_supp σ₁).mpr (Finset.mem_filter.mp h1).2.2⟩
      · exact ⟨(Finset.mem_filter.mp h2).2.1, (odd_sum_iff_odd_supp σ₂).mpr (Finset.mem_filter.mp h2).2.2⟩
    · have ha' : ∀ i : Fin k, a 0 * (((σ₀ i).val : ℤ) - 1) + a 1 * (((σ₁ i).val : ℤ) - 1) +
          a 2 * (((σ₂ i).val : ℤ) - 1) = 0 := fun i => by
        have := ha i; rw [Fin.sum_univ_three] at this; exact this
      by_contra hne
      have hor : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 := by fin_cases r <;> tauto
      obtain ⟨i, hi⟩ := hall (a 0) (a 1) (a 2) hor
      exact hi (ha' i)
  -- Check whether two Z-linearly independent elements exist in S_odd
  by_cases htwo : ∃ u ∈ S_odd, ∃ v ∈ S_odd,
      ∀ a b : ℤ, (∀ i : Fin k, a * (((u i).val : ℤ) - 1) + b * (((v i).val : ℤ) - 1) = 0) → a = 0 ∧ b = 0
  · obtain ⟨u, hu, v, hv, huv_ind⟩ := htwo
    -- Every σ ∈ S_odd is a Q-linear combination of u, v
    have hspan : ∀ σ ∈ S_odd, ∃ α β : ℚ, ∀ i : Fin k,
        ((((σ i).val : ℤ) - 1 : ℤ) : ℚ) =
          α * ((((u i).val : ℤ) - 1 : ℤ) : ℚ) + β * ((((v i).val : ℤ) - 1 : ℤ) : ℚ) := by
      intro σ hσ
      obtain ⟨a₀, a₁, a₂, hne, hlin⟩ := hdep3 u hu v hv σ hσ
      have ha₂ : a₂ ≠ 0 := by
        intro h0; subst h0
        have := huv_ind a₀ a₁ (fun i => by simpa using hlin i)
        omega
      refine ⟨(-(a₀ : ℚ)) / (a₂ : ℚ), (-(a₁ : ℚ)) / (a₂ : ℚ), fun i => ?_⟩
      have ha₂q : (a₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha₂
      have hq : (a₀ : ℚ) * ((((u i).val : ℤ) - 1 : ℤ) : ℚ) +
          (a₁ : ℚ) * ((((v i).val : ℤ) - 1 : ℤ) : ℚ) +
          (a₂ : ℚ) * ((((σ i).val : ℤ) - 1 : ℤ) : ℚ) = 0 := by exact_mod_cast hlin i
      field_simp [ha₂q]; linarith
    -- Find 2 pivot indices p, q with u p * v q - u q * v p ≠ 0
    have hpiv : ∃ p q : Fin k,
        ((((u p).val : ℤ) - 1) * (((v q).val : ℤ) - 1) -
          (((u q).val : ℤ) - 1) * (((v p).val : ℤ) - 1)) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hu3 := odd_supp_ge_three w hw u (Finset.mem_filter.mp hu).2.1 (Finset.mem_filter.mp hu).2.2
      have hune : (Finset.univ.filter (fun j : Fin k => u j ≠ 1)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨p, hp⟩ := hune
      have hup_ne : (((u p).val : ℤ) - 1) ≠ 0 :=
        fin3_val_sub_one_ne_zero (Finset.mem_filter.mp hp).2
      have hzero := huv_ind (-(((v p).val : ℤ) - 1)) (((u p).val : ℤ) - 1) (fun q => by
        have := hall p q; linarith)
      exact hup_ne hzero.2
    obtain ⟨p, q, hdet⟩ := hpiv
    have hdet_q : ((((u p).val : ℤ) - 1 : ℤ) : ℚ) * ((((v q).val : ℤ) - 1 : ℤ) : ℚ) -
        ((((u q).val : ℤ) - 1 : ℤ) : ℚ) * ((((v p).val : ℤ) - 1 : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast hdet
    exact rank2_sum_contra w hw hA_pos hW_nn h6W hbound u v hspan p q hdet_q
  · -- No two Z-linearly independent elements in S_odd -> S_odd.card ≤ 2!
    push Not at htwo
    by_cases hemp : S_odd = ∅
    · rw [hemp, Finset.sum_empty] at hbound; linarith
    · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let neg3 : (Fin k → Fin 3) → (Fin k → Fin 3) := fun σ i =>
        if σ i = 0 then 2 else if σ i = 2 then 0 else 1
      have hsub : S_odd ⊆ {u, neg3 u} := by
        intro σ hσ
        obtain ⟨a, b, hlin, hor⟩ := htwo u hu σ hσ
        have hu3 := odd_supp_ge_three w hw u (Finset.mem_filter.mp hu).2.1 (Finset.mem_filter.mp hu).2.2
        have hσ3 := odd_supp_ge_three w hw σ (Finset.mem_filter.mp hσ).2.1 (Finset.mem_filter.mp hσ).2.2
        obtain ⟨i_u, hi_u⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (fun j : Fin k => u j ≠ 1)).card by omega)
        obtain ⟨i_σ, hi_σ⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card by omega)
        have hu_nz : (((u i_u).val : ℤ) - 1) ≠ 0 := fin3_val_sub_one_ne_zero (Finset.mem_filter.mp hi_u).2
        have hσ_nz : (((σ i_σ).val : ℤ) - 1) ≠ 0 := fin3_val_sub_one_ne_zero (Finset.mem_filter.mp hi_σ).2
        have ha_ne : a ≠ 0 := by
          intro h0; subst h0; have := hlin i_σ; simp at this
          rcases this with hb0 | hσ0
          · exact hor rfl hb0
          · exact hσ_nz hσ0
        have hb_ne : b ≠ 0 := by
          intro h0; subst h0; have := hlin i_u; simp at this
          rcases this with ha0 | hu0
          · exact ha_ne ha0
          · exact hu_nz hu0
        have habs_eq : |a| = |b| := by
          have h1 := hlin i_u
          have h2 := hlin i_σ
          have hu_abs : |(((u i_u).val : ℤ) - 1)| = 1 := by
            have h' := (Finset.mem_filter.mp hi_u).2; generalize h : u i_u = x at h'; revert h'; fin_cases x <;> decide
          have hσ_abs : |(((σ i_σ).val : ℤ) - 1)| = 1 := by
            have h' := (Finset.mem_filter.mp hi_σ).2; generalize h : σ i_σ = x at h'; revert h'; fin_cases x <;> decide
          have h1' : |a| ≤ |b| := by
            have heq : a * (((u i_u).val : ℤ) - 1) = -(b * (((σ i_u).val : ℤ) - 1)) := by linarith
            have habs : |a| * |(((u i_u).val : ℤ) - 1)| = |b| * |(((σ i_u).val : ℤ) - 1)| := by
              rw [← abs_mul, ← abs_mul, heq, abs_neg]
            have hle1 : |(((σ i_u).val : ℤ) - 1)| ≤ 1 := by rw [abs_le]; have := (σ i_u).isLt; omega
            rw [hu_abs, mul_one] at habs; nlinarith [abs_nonneg b]
          have h2' : |b| ≤ |a| := by
            have heq : b * (((σ i_σ).val : ℤ) - 1) = -(a * (((u i_σ).val : ℤ) - 1)) := by linarith
            have habs : |b| * |(((σ i_σ).val : ℤ) - 1)| = |a| * |(((u i_σ).val : ℤ) - 1)| := by
              rw [← abs_mul, ← abs_mul, heq, abs_neg]
            have hle1 : |(((u i_σ).val : ℤ) - 1)| ≤ 1 := by rw [abs_le]; have := (u i_σ).isLt; omega
            rw [hσ_abs, mul_one] at habs; nlinarith [abs_nonneg a]
          omega
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases abs_eq_abs.mp habs_eq with hab | hab
        · right; funext i; have h := hlin i; rw [hab] at h
          have hsum : (((u i).val : ℤ) - 1) + (((σ i).val : ℤ) - 1) = 0 := by
            have : b * ((((u i).val : ℤ) - 1) + (((σ i).val : ℤ) - 1)) = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_left hb_ne
          dsimp [neg3]; exact fin3_eq_neg3_of_sum_zero hsum
        · left; ext i; have h := hlin i; rw [hab] at h
          have hdiff : (((σ i).val : ℤ) - 1) = (((u i).val : ℤ) - 1) := by
            have : b * ((((σ i).val : ℤ) - 1) - (((u i).val : ℤ) - 1)) = 0 := by linarith
            linarith [(mul_eq_zero.mp this).resolve_left hb_ne]
          omega
      have hcard2 : S_odd.card ≤ 2 := le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
      have hsum_ub : ∑ σ ∈ S_odd,
          (A + 2 * ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℝ) * W) /
            (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card ≤
          (S_odd.card : ℝ) * ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) := by
        calc
          _ ≤ ∑ _ ∈ S_odd, ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) :=
            Finset.sum_le_sum fun σ hσ => weight_le_of_ge hA_pos hW_nn (by omega)
              (odd_supp_ge_three w hw σ (Finset.mem_filter.mp hσ).2.1 (Finset.mem_filter.mp hσ).2.2)
          _ = (S_odd.card : ℝ) * ((A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      have hcard2r : (S_odd.card : ℝ) ≤ 2 := by exact_mod_cast hcard2
      have hf3_nn : 0 ≤ (A + 2 * (3 : ℝ) * W) / (2 : ℝ) ^ 3 := div_nonneg (by linarith) (by norm_num)
      nlinarith


/- ### Module 2 Part 2: Schur-Free Higher-Rank Obstruction (r = 2, 3, 4) -/

private lemma q_dep_of_gt : ∀ {m : ℕ} (v : Fin (m + 1) → Fin m → ℚ),
    ∃ α : Fin (m + 1) → ℚ, (∃ t, α t ≠ 0) ∧ ∀ b : Fin m, ∑ t, α t * v t b = 0
  | 0, _ => ⟨fun _ => 1, ⟨0, one_ne_zero⟩, fun b => Fin.elim0 b⟩
  | m + 1, v => by
    by_cases hlast : ∀ t : Fin (m + 2), v t (Fin.last m) = 0
    · obtain ⟨β, ⟨t₀, ht₀⟩, hβ⟩ :=
        q_dep_of_gt (m := m) (fun t b => v t.castSucc b.castSucc)
      refine ⟨Fin.snoc β 0, ⟨t₀.castSucc, by simpa using ht₀⟩, fun b => ?_⟩
      refine Fin.lastCases ?_ (fun b' => ?_) b
      · refine Finset.sum_eq_zero fun t _ => ?_; rw [hlast t, mul_zero]
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
        exact hβ b'
    · push Not at hlast
      obtain ⟨t₀, ht₀⟩ := hlast
      let w : Fin (m + 1) → Fin m → ℚ := fun t b =>
        v (t₀.succAbove t) b.castSucc -
          (v (t₀.succAbove t) (Fin.last m) / v t₀ (Fin.last m)) * v t₀ b.castSucc
      obtain ⟨β, ⟨t₁, ht₁⟩, hβ⟩ := q_dep_of_gt (m := m) w
      let c₀ : ℚ := -(∑ t : Fin (m + 1), β t * (v (t₀.succAbove t) (Fin.last m) / v t₀ (Fin.last m)))
      let α : Fin (m + 2) → ℚ := Fin.insertNth t₀ c₀ β
      refine ⟨α, ⟨t₀.succAbove t₁, by simpa [α] using ht₁⟩, fun b => ?_⟩
      rw [Fin.sum_univ_succAbove _ t₀]
      simp only [α, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      refine Fin.lastCases ?_ (fun b' => ?_) b
      · dsimp [c₀]
        rw [neg_mul, Finset.sum_mul, neg_add_eq_zero]
        refine Finset.sum_congr rfl fun t _ => ?_
        field_simp [ht₀]
      · have hb' := hβ b'
        dsimp [w] at hb'
        have hlin : ∑ t : Fin (m + 1), β t * v (t₀.succAbove t) b'.castSucc -
            (∑ t : Fin (m + 1), β t * (v (t₀.succAbove t) (Fin.last m) / v t₀ (Fin.last m))) *
              v t₀ b'.castSucc = 0 := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          convert hb' using 1
          refine Finset.sum_congr rfl fun t _ => by ring
        dsimp [c₀]; linarith

private lemma exists_pivots_of_indep {k : ℕ} : ∀ {d : ℕ} (u : Fin d → Fin k → ℚ),
    (∀ α : Fin d → ℚ, (∀ j, ∑ a, α a * u a j = 0) → ∀ a, α a = 0) →
    ∃ p : Fin d → Fin k, ∀ α : Fin d → ℚ, (∀ b, ∑ a, α a * u a (p b) = 0) → ∀ a, α a = 0
  | 0, _, _ => ⟨Fin.elim0, fun _ _ a => Fin.elim0 a⟩
  | d + 1, u, hind => by
    have hind_sub : ∀ α : Fin d → ℚ, (∀ j, ∑ a, α a * u a.castSucc j = 0) → ∀ a, α a = 0 := by
      intro α hα a
      have h0 := hind (Fin.snoc α 0) (fun j => by
        rw [Fin.sum_univ_castSucc]; simp [hα j]) a.castSucc
      simpa using h0
    obtain ⟨p, hp⟩ := exists_pivots_of_indep (fun a => u a.castSucc) hind_sub
    obtain ⟨α₀, ⟨a₀, ha₀⟩, hα₀⟩ := q_dep_of_gt (m := d) (fun a b => u a (p b))
    have hlast_ne : α₀ (Fin.last d) ≠ 0 := by
      intro h0
      have hcast : ∀ a : Fin d, α₀ a.castSucc = 0 := hp (fun a => α₀ a.castSucc) (fun b => by
        have hb := hα₀ b
        rw [Fin.sum_univ_castSucc, h0, zero_mul, add_zero] at hb
        exact hb)
      exact (Fin.lastCases (motive := fun a => α₀ a ≠ 0 → False)
        (fun h => h h0) (fun a' h => h (hcast a')) a₀) ha₀
    have hex_j : ∃ j₀ : Fin k, ∑ a, α₀ a * u a j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ha₀ (hind α₀ hall a₀)
    obtain ⟨j₀, hj₀⟩ := hex_j
    refine ⟨Fin.snoc p j₀, fun α hα => ?_⟩
    set c : ℚ := α (Fin.last d) / α₀ (Fin.last d)
    have hβ_last : α (Fin.last d) - c * α₀ (Fin.last d) = 0 := by
      dsimp [c]; field_simp [hlast_ne]; ring
    have hβ_cast : ∀ a : Fin d, α a.castSucc - c * α₀ a.castSucc = 0 :=
      hp (fun a => α a.castSucc - c * α₀ a.castSucc) (fun b => by
        have h1 := hα b.castSucc
        simp only [Fin.snoc_castSucc] at h1
        have h2 := hα₀ b
        rw [Fin.sum_univ_castSucc] at h1 h2
        have h3 : (∑ a : Fin d, (α a.castSucc - c * α₀ a.castSucc) * u a.castSucc (p b)) +
            (α (Fin.last d) - c * α₀ (Fin.last d)) * u (Fin.last d) (p b) = 0 := by
          rw [show (∑ a : Fin d, (α a.castSucc - c * α₀ a.castSucc) * u a.castSucc (p b)) =
              (∑ a : Fin d, α a.castSucc * u a.castSucc (p b)) -
              c * (∑ a : Fin d, α₀ a.castSucc * u a.castSucc (p b)) by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun a _ => by ring]
          linear_combination h1 - c * h2
        rw [hβ_last, zero_mul, add_zero] at h3
        exact h3)
    have hα_eq : ∀ a : Fin (d + 1), α a = c * α₀ a := fun a =>
      Fin.lastCases (by linarith) (fun a' => by linarith [hβ_cast a']) a
    have hj := hα (Fin.last d)
    simp only [Fin.snoc_last] at hj
    have hc0 : c = 0 := by
      have hmul : c * (∑ a, α₀ a * u a j₀) = 0 := by
        rw [Finset.mul_sum]
        convert hj using 1
        refine Finset.sum_congr rfl fun a _ => by rw [hα_eq a]; ring
      exact (mul_eq_zero.mp hmul).resolve_right hj₀
    intro a; rw [hα_eq a, hc0, zero_mul]

private lemma z_dep_of_q_span {k d : ℕ} (u : Fin d → Fin k → ℚ) (v : Fin (d + 1) → Fin k → ℤ)
    (hspan : ∀ t : Fin (d + 1), ∃ α : Fin d → ℚ, ∀ j : Fin k, (v t j : ℚ) = ∑ a, α a * u a j) :
    ∃ c : Fin (d + 1) → ℤ, (∃ t, c t ≠ 0) ∧ ∀ j : Fin k, ∑ t, c t * v t j = 0 := by
  choose α hα using hspan
  obtain ⟨β, ⟨t₀, ht₀⟩, hβ⟩ := q_dep_of_gt (m := d) α
  have hβ_v : ∀ j : Fin k, ∑ t, β t * (v t j : ℚ) = 0 := fun j => by
    calc
      ∑ t, β t * (v t j : ℚ)
        = ∑ t, β t * (∑ a, α t a * u a j) := Finset.sum_congr rfl fun t _ => by rw [hα t j]
      _ = ∑ t, ∑ a, (β t * α t a) * u a j :=
          Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a, (∑ t, β t * α t a) * u a j := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
      _ = 0 := Finset.sum_eq_zero fun a _ => by rw [hβ a, zero_mul]
  let D : ℤ := ∏ t : Fin (d + 1), ((β t).den : ℤ)
  have hD_pos : 0 < D := Finset.prod_pos fun t _ => Int.natCast_pos.mpr (β t).pos
  let c : Fin (d + 1) → ℤ := fun t => (β t).num * ∏ s ∈ Finset.univ.erase t, ((β s).den : ℤ)
  have hc_cast : ∀ t : Fin (d + 1), (c t : ℚ) = (D : ℚ) * β t := fun t => by
    have hden_ne : ((β t).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (β t).pos.ne'
    have hD_split : (D : ℚ) = ((β t).den : ℚ) * ∏ s ∈ Finset.univ.erase t, ((β s).den : ℚ) := by
      dsimp [D]
      rw [← Finset.mul_prod_erase Finset.univ (fun s => ((β s).den : ℤ)) (Finset.mem_univ t)]
      push_cast; rfl
    have hrat : ((β t).den : ℚ) * β t = ((β t).num : ℚ) := by
      conv_lhs => arg 2; rw [← Rat.num_div_den (β t)]
      exact mul_div_cancel₀ _ hden_ne
    calc (c t : ℚ)
        = ((β t).num : ℚ) * ∏ s ∈ Finset.univ.erase t, ((β s).den : ℚ) := by
            dsimp [c]; push_cast; rfl
      _ = (((β t).den : ℚ) * β t) * ∏ s ∈ Finset.univ.erase t, ((β s).den : ℚ) := by
            rw [hrat]
      _ = (D : ℚ) * β t := by rw [hD_split]; ring
  refine ⟨c, ⟨t₀, fun h0 => ?_⟩, fun j => ?_⟩
  · have hq : (D : ℚ) * β t₀ = 0 := by rw [← hc_cast t₀, h0, Int.cast_zero]
    have hDq : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_pos.ne'
    exact ht₀ ((mul_eq_zero.mp hq).resolve_left hDq)
  · have hq : ((∑ t, c t * v t j : ℤ) : ℚ) = 0 := by
      push_cast
      calc
        ∑ t, (c t : ℚ) * (v t j : ℚ)
          = (D : ℚ) * ∑ t, β t * (v t j : ℚ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by rw [hc_cast t]; ring
        _ = 0 := by rw [hβ_v j, mul_zero]
    exact_mod_cast hq

private lemma odd_subset_mod2_dep_of_z_dep {k m : ℕ} (v : Fin m → Fin k → ℤ)
    (hdep : ∃ c : Fin m → ℤ, (∃ t, c t ≠ 0) ∧ ∀ j : Fin k, ∑ t, c t * v t j = 0) :
    ∃ I : Finset (Fin m), I.Nonempty ∧ ∀ j : Fin k, Even (∑ t ∈ I, v t j) := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ c : Fin m → ℤ, (∃ t, c t ≠ 0) ∧ (∀ j : Fin k, ∑ t, c t * v t j = 0) ∧
      (∑ t, (c t).natAbs) = n
  have hex : ∃ n, P n := by
    obtain ⟨c, hne, hlin⟩ := hdep
    exact ⟨∑ t, (c t).natAbs, c, hne, hlin, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨c, ⟨t₀, ht₀⟩, hlin, hsum⟩ := Nat.find_spec hex
  have hnot_all_even : ∃ t : Fin m, Odd (c t) := by
    by_contra hall
    push Not at hall
    have hev : ∀ t, ∃ q : ℤ, c t = 2 * q := fun t => by
      have hne_odd : ¬ Odd (c t) := hall t
      rw [Int.not_odd_iff_even] at hne_odd
      obtain ⟨q, hq⟩ := hne_odd
      exact ⟨q, by omega⟩
    choose q hq using hev
    have hq_ne : q t₀ ≠ 0 := by intro h0; apply ht₀; rw [hq t₀, h0, mul_zero]
    have hq_lin : ∀ j : Fin k, ∑ t, q t * v t j = 0 := fun j => by
      have hj := hlin j
      have h2 : 2 * (∑ t, q t * v t j) = 0 := by
        rw [Finset.mul_sum]
        convert hj using 1
        refine Finset.sum_congr rfl fun t _ => by rw [hq t]; ring
      omega
    have hq_sum : ∑ t, (q t).natAbs < n₀ := by
      have h2eq : ∑ t, (c t).natAbs = 2 * ∑ t, (q t).natAbs := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by
          rw [hq t, Int.natAbs_mul]; norm_num
      have hpos : 0 < ∑ t, (q t).natAbs :=
        Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨t₀, Finset.mem_univ _, Int.natAbs_pos.mpr hq_ne⟩
      omega
    exact Nat.find_min hex hq_sum ⟨q, ⟨t₀, hq_ne⟩, hq_lin, rfl⟩
  let I : Finset (Fin m) := Finset.univ.filter (fun t => Odd (c t))
  obtain ⟨t₁, ht₁⟩ := hnot_all_even
  refine ⟨I, ⟨t₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₁⟩⟩, fun j => ?_⟩
  have hsplit : ∑ t : Fin m, c t * v t j =
      (∑ t ∈ I, c t * v t j) + (∑ t ∈ Finset.univ.filter (fun t => ¬ Odd (c t)), c t * v t j) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun t => Odd (c t)) (fun t => c t * v t j)).symm
  have hj0 := hlin j
  rw [hsplit] at hj0
  have hev_notI : Even (∑ t ∈ Finset.univ.filter (fun t => ¬ Odd (c t)), c t * v t j) := by
    have hterm : ∀ t ∈ Finset.univ.filter (fun t => ¬ Odd (c t)), Even (c t * v t j) := fun t ht => by
      have hnot := (Finset.mem_filter.mp ht).2
      rw [Int.not_odd_iff_even] at hnot
      exact hnot.mul_right (v t j)
    exact Finset.sum_induction (fun t => c t * v t j) Even (fun _ _ ha hb => ha.add hb)
      ⟨0, rfl⟩ hterm
  have hev_diff : Even (∑ t ∈ I, (c t - 1) * v t j) := by
    refine Finset.sum_induction (fun t => (c t - 1) * v t j) Even (fun _ _ ha hb => ha.add hb)
      ⟨0, rfl⟩ fun t ht => ?_
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp ht).2
    refine ⟨r * v t j, ?_⟩; rw [hr]; ring
  have hsum_I : ∑ t ∈ I, c t * v t j = (∑ t ∈ I, (c t - 1) * v t j) + (∑ t ∈ I, v t j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [hsum_I] at hj0
  obtain ⟨r1, hr1⟩ := hev_notI
  obtain ⟨r2, hr2⟩ := hev_diff
  refine ⟨-(r1 + r2), ?_⟩; omega

private lemma card_odd_subsets_eq {α : Type*} [DecidableEq α] (B : Finset α) (hB : B.Nonempty) :
    (B.powerset.filter (fun I => Odd I.card)).card = 2 ^ (B.card - 1) := by
  obtain ⟨b₀, hb₀⟩ := hB
  let O := B.powerset.filter (fun I => Odd I.card)
  let E := B.powerset.filter (fun I => ¬ Odd I.card)
  let toggle : Finset α → Finset α := fun I => if b₀ ∈ I then I.erase b₀ else insert b₀ I
  have hOE : O.card = E.card := by
    refine Finset.card_bij (fun I _ => toggle I) (fun I hI => ?_) (fun I₁ h1 I₂ h2 heq => ?_) (fun J hJ => ?_)
    · rw [Finset.mem_filter, Finset.mem_powerset] at hI ⊢
      dsimp [toggle]
      split_ifs with hmem
      · refine ⟨(Finset.erase_subset b₀ I).trans hI.1, ?_⟩
        rw [Finset.card_erase_of_mem hmem]
        obtain ⟨m, hm⟩ := hI.2; intro ⟨r, hr⟩; omega
      · refine ⟨Finset.insert_subset hb₀ hI.1, ?_⟩
        rw [Finset.card_insert_of_notMem hmem]
        obtain ⟨m, hm⟩ := hI.2; intro ⟨r, hr⟩; omega
    · have hinv : ∀ I, toggle (toggle I) = I := fun I => by
        dsimp [toggle]
        by_cases h1' : b₀ ∈ I
        · rw [if_pos h1', if_neg (Finset.notMem_erase b₀ I), Finset.insert_erase h1']
        · rw [if_neg h1', if_pos (Finset.mem_insert_self b₀ I), Finset.erase_insert h1']
      rw [← hinv I₁, ← hinv I₂, heq]
    · refine ⟨toggle J, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
        dsimp [toggle]
        split_ifs with hmem
        · refine ⟨(Finset.erase_subset b₀ J).trans hJ.1, ?_⟩
          rw [Finset.card_erase_of_mem hmem]
          obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hJ.2
          have hpos : 0 < J.card := Finset.card_pos.mpr ⟨b₀, hmem⟩
          refine ⟨m - 1, by omega⟩
        · refine ⟨Finset.insert_subset hb₀ hJ.1, ?_⟩
          rw [Finset.card_insert_of_notMem hmem]
          obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hJ.2
          exact ⟨m, by omega⟩
      · dsimp [toggle]
        by_cases h1' : b₀ ∈ J
        · rw [if_pos h1', if_neg (Finset.notMem_erase b₀ J), Finset.insert_erase h1']
        · rw [if_neg h1', if_pos (Finset.mem_insert_self b₀ J), Finset.erase_insert h1']
  have hsum : O.card + E.card = 2 ^ B.card := by
    have hdisj : Disjoint O E := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : O ∪ E = B.powerset := by
      ext I; simp only [O, E, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_powerset]
  have hB1 : 1 ≤ B.card := Finset.card_pos.mpr ⟨b₀, hb₀⟩
  have hpow : 2 ^ B.card = 2 * 2 ^ (B.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hB1, pow_succ, mul_comm]
  dsimp only [O] at hOE hsum
  omega

private lemma schur_free_odd_patterns_le {k d : ℕ} (hd : 1 ≤ d) (u : Fin d → Fin k → ℚ)
    (S_odd : Finset (Fin k → Fin 3))
    (hodd : ∀ σ ∈ S_odd, Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card)
    (hspan : ∀ σ ∈ S_odd, ∃ α : Fin d → ℚ, ∀ j : Fin k,
      ((((σ j).val : ℤ) - 1 : ℤ) : ℚ) = ∑ a, α a * u a j) :
    (S_odd.image (fun σ => Finset.univ.filter (fun j : Fin k => σ j ≠ 1))).card ≤ 2 ^ (d - 1) := by
  classical
  set P : Finset (Finset (Fin k)) :=
    S_odd.image (fun σ => Finset.univ.filter (fun j : Fin k => σ j ≠ 1))
  by_cases hPemp : P = ∅
  · rw [hPemp, Finset.card_empty]; exact Nat.zero_le _
  have hPne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hPemp
  have hP_odd : ∀ U ∈ P, Odd U.card := by
    intro U hU; obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hU; exact hodd σ hσ
  let Indep : Finset (Finset (Fin k)) → Prop := fun B =>
    ∀ I ⊆ B, I.Nonempty → ¬ (∀ j : Fin k, Even (I.filter (fun U => j ∈ U)).card)
  -- Every Indep subset B ⊆ P has B.card ≤ d
  have hIndep_le : ∀ B ⊆ P, Indep B → B.card ≤ d := by
    intro B hBP hB
    by_contra hgt
    have hd1 : d + 1 ≤ B.card := by omega
    obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq hd1
    let e := B'.equivFinOfCardEq hB'card
    have he_mem : ∀ t : Fin (d + 1), (e.symm t).1 ∈ P := fun t => hBP (hB'sub (e.symm t).2)
    have hlift : ∀ t : Fin (d + 1), ∃ σ ∈ S_odd, Finset.univ.filter (fun j : Fin k => σ j ≠ 1) = (e.symm t).1 :=
      fun t => Finset.mem_image.mp (he_mem t)
    choose σ hσ_mem hσ_supp using hlift
    let v : Fin (d + 1) → Fin k → ℤ := fun t j => ((σ t j).val : ℤ) - 1
    have hv_span : ∀ t, ∃ α : Fin d → ℚ, ∀ j, (v t j : ℚ) = ∑ a, α a * u a j := fun t =>
      hspan (σ t) (hσ_mem t)
    obtain ⟨I, hIne, hIeven⟩ := odd_subset_mod2_dep_of_z_dep v (z_dep_of_q_span u v hv_span)
    let J : Finset (Finset (Fin k)) := I.image (fun t => (e.symm t).1)
    have hJsub : J ⊆ B := by
      intro U hU; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hU; exact hB'sub (e.symm t).2
    have hJne : J.Nonempty := hIne.image _
    refine hB J hJsub hJne fun j => ?_
    have hinj : Set.InjOn (fun t : Fin (d + 1) => (e.symm t).1) (I : Set (Fin (d + 1))) := by
      intro t1 _ t2 _ heq; exact e.symm.injective (Subtype.ext heq)
    have hcard_eq : (J.filter (fun U => j ∈ U)).card =
        (I.filter (fun t => j ∈ (e.symm t).1)).card := by
      rw [show J.filter (fun U => j ∈ U) = (I.filter (fun t => j ∈ (e.symm t).1)).image (fun t => (e.symm t).1) by
        ext U; simp only [J, Finset.mem_filter, Finset.mem_image]
        exact ⟨fun ⟨⟨t, ht, hteq⟩, hjU⟩ => ⟨t, ⟨ht, hteq ▸ hjU⟩, hteq⟩,
          fun ⟨t, ⟨ht, hjt⟩, hteq⟩ => ⟨⟨t, ht, hteq⟩, hteq ▸ hjt⟩⟩]
      exact Finset.card_image_of_injOn (fun t1 h1 t2 h2 =>
        hinj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1)
    rw [hcard_eq]
    have hsum_parity : Even ((∑ t ∈ I, v t j) + ((I.filter (fun t => j ∈ (e.symm t).1)).card : ℤ)) := by
      rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_add_distrib]
      simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine Finset.sum_induction (fun t => v t j + if j ∈ (e.symm t).1 then (1 : ℤ) else 0)
        Even (fun _ _ ha hb => ha.add hb) ⟨0, rfl⟩ fun t _ => ?_
      have hj_iff : j ∈ (e.symm t).1 ↔ σ t j ≠ 1 := by
        rw [← hσ_supp t, Finset.mem_filter]; simp
      dsimp [v]; generalize hx : σ t j = x at hj_iff
      fin_cases x
      · have hmem : j ∈ (e.symm t).1 := hj_iff.mpr (by decide)
        simp [hmem]
      · have hnot : j ∉ (e.symm t).1 := fun h => (hj_iff.mp h) rfl
        simp [hnot]
      · have hmem : j ∈ (e.symm t).1 := hj_iff.mpr (by decide)
        simp [hmem]
    obtain ⟨r1, hr1⟩ := hIeven j
    obtain ⟨r2, hr2⟩ := hsum_parity
    have hz : Even ((I.filter (fun t => j ∈ (e.symm t).1)).card : ℤ) := ⟨r2 - r1, by omega⟩
    obtain ⟨r3, hr3⟩ := hz
    rcases Nat.even_or_odd (I.filter (fun t => j ∈ (e.symm t).1)).card with hev | ⟨r4, hr4⟩
    · exact hev
    · exfalso; have : ((I.filter (fun t => j ∈ (e.symm t).1)).card : ℤ) = 2 * (r4 : ℤ) + 1 := by exact_mod_cast hr4
      omega
  -- Pick maximal Indep subset B ⊆ P
  let F : Finset (Finset (Finset (Fin k))) := P.powerset.filter Indep
  have hFne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
    fun I hI hIne => by rw [Finset.subset_empty.mp hI] at hIne; exact (Finset.not_nonempty_empty hIne).elim⟩⟩
  obtain ⟨B, hBF, hBmax⟩ := Finset.exists_max_image F Finset.card hFne
  have hBP : B ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hBF).1
  have hBindep : Indep B := (Finset.mem_filter.mp hBF).2
  have hB_le : B.card ≤ d := hIndep_le B hBP hBindep
  have hBne : B.Nonempty := by
    obtain ⟨U₀, hU₀⟩ := hPne
    have hsing_indep : Indep {U₀} := by
      intro I hI hIne hall
      have hIeq : I = {U₀} := Finset.Subset.antisymm hI (by
        obtain ⟨x, hx⟩ := hIne
        have hx0 : x = U₀ := Finset.mem_singleton.mp (hI hx)
        subst hx0; exact Finset.singleton_subset_iff.mpr hx)
      subst hIeq
      obtain ⟨m, hm⟩ := hP_odd U₀ hU₀
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (show 0 < U₀.card by omega)
      have h1 := hall j₀
      have hcard1 : (({U₀} : Finset (Finset (Fin k))).filter (fun U => j₀ ∈ U)).card = 1 := by
        rw [Finset.filter_singleton, if_pos hj₀, Finset.card_singleton]
      rw [hcard1] at h1; obtain ⟨r, hr⟩ := h1; omega
    have hsing_F : {U₀} ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hU₀), hsing_indep⟩
    have h1 := hBmax {U₀} hsing_F
    rw [Finset.card_singleton] at h1
    exact Finset.card_pos.mp (by omega)
  -- Every U ∈ P is the mod-2 XOR of a subset I_U ⊆ B
  have hrep : ∀ U ∈ P, ∃ I ∈ B.powerset.filter (fun I => Odd I.card),
      ∀ j : Fin k, j ∈ U ↔ Odd (I.filter (fun V => j ∈ V)).card := by
    intro U hU
    have hex_I : ∃ I ⊆ B, ∀ j : Fin k, j ∈ U ↔ Odd (I.filter (fun V => j ∈ V)).card := by
      by_cases hUB : U ∈ B
      · refine ⟨{U}, Finset.singleton_subset_iff.mpr hUB, fun j => ?_⟩
        by_cases hj : j ∈ U
        · rw [Finset.filter_singleton, if_pos hj, Finset.card_singleton]
          exact ⟨fun _ => ⟨0, rfl⟩, fun _ => hj⟩
        · rw [Finset.filter_singleton, if_neg hj, Finset.card_empty]
          exact ⟨fun h => (hj h).elim, fun h => (Nat.not_odd_zero h).elim⟩
      · have hnotInd : ¬ Indep (insert U B) := by
          intro hind
          have hmem : insert U B ∈ F := Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.insert_subset hU hBP), hind⟩
          have hle := hBmax (insert U B) hmem
          rw [Finset.card_insert_of_notMem hUB] at hle; omega
        dsimp [Indep] at hnotInd
        push Not at hnotInd
        obtain ⟨J, hJsub, hJne, hJeven⟩ := hnotInd
        have hUJ : U ∈ J := by
          by_contra hnot
          have hJB : J ⊆ B := fun x hx => (Finset.mem_insert.mp (hJsub hx)).resolve_left (fun h => hnot (h ▸ hx))
          exact hBindep J hJB hJne hJeven
        refine ⟨J.erase U, fun x hx => ?_, fun j => ?_⟩
        · have hx' := Finset.mem_erase.mp hx
          exact (Finset.mem_insert.mp (hJsub hx'.2)).resolve_left hx'.1
        · have hJe := hJeven j
          by_cases hj : j ∈ U
          · have hcard : (J.filter (fun V => j ∈ V)).card =
                ((J.erase U).filter (fun V => j ∈ V)).card + 1 := by
              rw [show J.filter (fun V => j ∈ V) = insert U ((J.erase U).filter (fun V => j ∈ V)) by
                ext V; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro ⟨hVJ, hjV⟩; by_cases hVU : V = U
                  · left; exact hVU
                  · right; exact ⟨⟨hVU, hVJ⟩, hjV⟩
                · rintro (rfl | ⟨⟨_, hVJ⟩, hjV⟩); exact ⟨hUJ, hj⟩; exact ⟨hVJ, hjV⟩]
              rw [Finset.card_insert_of_notMem (by simp)]
            obtain ⟨r, hr⟩ := hJe
            simp only [hj, true_iff]
            exact ⟨r - 1, by omega⟩
          · have hcard : (J.filter (fun V => j ∈ V)).card =
                ((J.erase U).filter (fun V => j ∈ V)).card := by
              congr 1; ext V; simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨hVJ, hjV⟩; exact ⟨⟨fun h => hj (h ▸ hjV), hVJ⟩, hjV⟩
              · rintro ⟨⟨_, hVJ⟩, hjV⟩; exact ⟨hVJ, hjV⟩
            rw [hcard] at hJe
            simp only [hj, false_iff]
            exact Nat.not_odd_iff_even.mpr hJe
    obtain ⟨I, hIB, hIiff⟩ := hex_I
    -- Prove Odd I.card by summing parity over j : Fin k
    have hsum_mod : (∑ j : Fin k, (I.filter (fun V => j ∈ V)).card) = ∑ V ∈ I, V.card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun V _ => ?_
      rw [← Finset.card_filter]; congr 1; ext j; simp
    have hU_mod : U.card % 2 = (∑ j : Fin k, (I.filter (fun V => j ∈ V)).card) % 2 := by
      have h1 : U.card = ∑ j : Fin k, (if j ∈ U then 1 else 0) := by
        rw [← Finset.card_filter]; congr 1; ext j; simp
      conv_lhs => rw [h1, Finset.sum_nat_mod]
      conv_rhs => rw [Finset.sum_nat_mod]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ U
      · obtain ⟨r, hr⟩ := (hIiff j).mp hj; rw [if_pos hj, hr]; omega
      · have hev := Nat.not_odd_iff_even.mp (mt (hIiff j).mpr hj)
        obtain ⟨r, hr⟩ := hev; rw [if_neg hj, hr]; omega
    have hI_mod : (∑ V ∈ I, V.card) % 2 = I.card % 2 := by
      rw [Finset.sum_nat_mod]
      have h1 : ∑ V ∈ I, V.card % 2 = I.card := by
        calc
          ∑ V ∈ I, V.card % 2 = ∑ _ ∈ I, 1 := Finset.sum_congr rfl fun V hV => by
            obtain ⟨r, hr⟩ := hP_odd V (hBP (hIB hV)); omega
          _ = I.card := by simp
      rw [h1]
    have hIodd : Odd I.card := by
      obtain ⟨r, hr⟩ := hP_odd U hU
      have hmod : I.card % 2 = 1 := by rw [← hI_mod, ← hsum_mod, ← hU_mod, hr]; omega
      exact Nat.odd_iff.mpr hmod
    exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIB, hIodd⟩, hIiff⟩
  -- Injective map from P to B.powerset.filter (Odd card)
  choose f hf_mem hf_iff using fun U (hU : U ∈ P) => hrep U hU
  have hcard_le : P.card ≤ (B.powerset.filter (fun I => Odd I.card)).card := by
    refine Finset.card_le_card_of_injOn (fun U => if hU : U ∈ P then f U hU else ∅)
      (fun U hU => by
        have hU' : U ∈ P := Finset.mem_coe.mp hU
        dsimp only
        rw [dif_pos hU']; exact Finset.mem_coe.mpr (hf_mem U hU'))
      (fun U₁ h1 U₂ h2 heq => ?_)
    have h1' : U₁ ∈ P := Finset.mem_coe.mp h1
    have h2' : U₂ ∈ P := Finset.mem_coe.mp h2
    dsimp only at heq
    rw [dif_pos h1', dif_pos h2'] at heq
    ext j; rw [hf_iff U₁ h1' j, hf_iff U₂ h2' j, heq]
  rw [card_odd_subsets_eq B hBne] at hcard_le
  exact le_trans hcard_le (Nat.pow_le_pow_right (by norm_num) (by omega))

private lemma schur_free_fiber_supp_ge_nine {k : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i)
    (hmono : StrictMono w) (hsf : ∀ a b c : Fin k, w a + w b ≠ w c)
    (U : Finset (Fin k)) (hU_odd : Odd U.card)
    (F_U : Finset (Fin k → Fin 3))
    (hF_rel : ∀ σ ∈ F_U, ∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0)
    (hF_supp : ∀ σ ∈ F_U, Finset.univ.filter (fun j : Fin k => σ j ≠ 1) = U)
    (hle2 : ¬ F_U.card ≤ 2) : 9 ≤ U.card := by
  let neg3 : (Fin k → Fin 3) → (Fin k → Fin 3) := fun σ i =>
    if σ i = 0 then 2 else if σ i = 2 then 0 else 1
  obtain ⟨σ₁, hσ₁⟩ := Finset.card_pos.mp (show 0 < F_U.card by omega)
  have hex2 : ∃ σ₂ ∈ F_U, σ₂ ≠ σ₁ ∧ σ₂ ≠ neg3 σ₁ := by
    by_contra hall; push Not at hall
    have hsub : F_U ⊆ {σ₁, neg3 σ₁} := fun x hx => by
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases h : x = σ₁
      · left; exact h
      · right; exact hall x hx h
    have := le_trans (Finset.card_le_card hsub) Finset.card_le_two
    omega
  obtain ⟨σ₂, hσ₂, hne12, hne_neg⟩ := hex2
  have h1U := hF_supp σ₁ hσ₁
  have h2U := hF_supp σ₂ hσ₂
  let vp : Fin k → ℤ := fun j => ((((σ₁ j).val : ℤ) - 1) + (((σ₂ j).val : ℤ) - 1)) / 2
  let vm : Fin k → ℤ := fun j => ((((σ₁ j).val : ℤ) - 1) - (((σ₂ j).val : ℤ) - 1)) / 2
  have hv_exact : ∀ j : Fin k,
      2 * vp j = (((σ₁ j).val : ℤ) - 1) + (((σ₂ j).val : ℤ) - 1) ∧
      2 * vm j = (((σ₁ j).val : ℤ) - 1) - (((σ₂ j).val : ℤ) - 1) ∧
      -1 ≤ vp j ∧ vp j ≤ 1 ∧ -1 ≤ vm j ∧ vm j ≤ 1 ∧
      (vp j ≠ 0 ↔ j ∈ U ∧ σ₁ j = σ₂ j) ∧
      (vm j ≠ 0 ↔ j ∈ U ∧ σ₁ j ≠ σ₂ j) := fun j => by
    have hiff : (σ₁ j ≠ 1) ↔ (σ₂ j ≠ 1) := by
      have h1 : j ∈ Finset.univ.filter (fun j : Fin k => σ₁ j ≠ 1) ↔ j ∈ U := by rw [h1U]
      have h2 : j ∈ Finset.univ.filter (fun j : Fin k => σ₂ j ≠ 1) ↔ j ∈ U := by rw [h2U]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1.trans h2.symm
    have hjU : j ∈ U ↔ σ₁ j ≠ 1 := by
      rw [← h1U, Finset.mem_filter]; simp
    have hprops := fin3_pair_half_props hiff
    dsimp only at hprops
    dsimp only [vp, vm]
    rw [hjU]
    exact hprops
  have hrel_p : ∑ j : Fin k, vp j * (w j : ℤ) = 0 := by
    have h2 : 2 * (∑ j : Fin k, vp j * (w j : ℤ)) = 0 := by
      rw [Finset.mul_sum]
      calc
        ∑ j : Fin k, 2 * (vp j * (w j : ℤ))
          = (∑ j : Fin k, (((σ₁ j).val : ℤ) - 1) * (w j : ℤ)) +
            (∑ j : Fin k, (((σ₂ j).val : ℤ) - 1) * (w j : ℤ)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by
              have h := (hv_exact j).1; linear_combination (w j : ℤ) * h
        _ = 0 := by rw [hF_rel σ₁ hσ₁, hF_rel σ₂ hσ₂, add_zero]
    omega
  have hrel_m : ∑ j : Fin k, vm j * (w j : ℤ) = 0 := by
    have h2 : 2 * (∑ j : Fin k, vm j * (w j : ℤ)) = 0 := by
      rw [Finset.mul_sum]
      calc
        ∑ j : Fin k, 2 * (vm j * (w j : ℤ))
          = (∑ j : Fin k, (((σ₁ j).val : ℤ) - 1) * (w j : ℤ)) -
            (∑ j : Fin k, (((σ₂ j).val : ℤ) - 1) * (w j : ℤ)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by
              have h := (hv_exact j).2.1; linear_combination (w j : ℤ) * h
        _ = 0 := by rw [hF_rel σ₁ hσ₁, hF_rel σ₂ hσ₂, sub_self]
    omega
  set Up := Finset.univ.filter (fun j : Fin k => vp j ≠ 0)
  set Um := Finset.univ.filter (fun j : Fin k => vm j ≠ 0)
  have hpart : U.card = Up.card + Um.card := by
    have hunion : Up ∪ Um = U := by
      ext j; simp only [Up, Um, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [(hv_exact j).2.2.2.2.2.2.1, (hv_exact j).2.2.2.2.2.2.2]; tauto
    have hdisj : Disjoint Up Um := Finset.disjoint_left.mpr fun j hjp hjm => by
      have hp' := ((hv_exact j).2.2.2.2.2.2.1).mp (Finset.mem_filter.mp hjp).2
      have hm' := ((hv_exact j).2.2.2.2.2.2.2).mp (Finset.mem_filter.mp hjm).2
      exact hm'.2 hp'.2
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hUm_pos : 0 < Um.card := by
    have hexj : ∃ j : Fin k, σ₂ j ≠ σ₁ j := by
      by_contra hall; push Not at hall; exact hne12 (funext hall)
    obtain ⟨j, hj⟩ := hexj
    have hjU : j ∈ U := by
      by_contra hnot
      have h1 : σ₁ j = 1 := by by_contra hne; exact hnot (h1U ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      have h2 : σ₂ j = 1 := by by_contra hne; exact hnot (h2U ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      exact hj (h2.trans h1.symm)
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((hv_exact j).2.2.2.2.2.2.2).mpr ⟨hjU, hj.symm⟩⟩⟩
  have hUp_pos : 0 < Up.card := by
    have hexj : ∃ j : Fin k, σ₂ j ≠ neg3 σ₁ j := by
      by_contra hall; push Not at hall; exact hne_neg (funext hall)
    obtain ⟨j, hj⟩ := hexj
    have hjU : j ∈ U := by
      by_contra hnot
      have h1 : σ₁ j = 1 := by by_contra hne; exact hnot (h1U ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      have h2 : σ₂ j = 1 := by by_contra hne; exact hnot (h2U ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      exact hj (by dsimp [neg3]; rw [h1, h2]; decide)
    have h1ne : σ₁ j ≠ 1 := by rw [← h1U, Finset.mem_filter] at hjU; exact hjU.2
    have h2ne : σ₂ j ≠ 1 := by rw [← h2U, Finset.mem_filter] at hjU; exact hjU.2
    have heq12 : σ₁ j = σ₂ j := fin3_eq_of_ne_neg3 h1ne h2ne hj
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((hv_exact j).2.2.2.2.2.2.1).mpr ⟨hjU, heq12⟩⟩⟩
  -- Convert vp or vm to Fin 3 for schur_free_odd_supp_ge_five
  have hodd_ge5 : ∀ v : Fin k → ℤ, (∀ j, -1 ≤ v j ∧ v j ≤ 1) →
      ∑ j, v j * (w j : ℤ) = 0 → Odd (Finset.univ.filter (fun j => v j ≠ 0)).card →
      5 ≤ (Finset.univ.filter (fun j => v j ≠ 0)).card := by
    intro v hv hrel hvo
    let σ : Fin k → Fin 3 := fun j => if v j = -1 then 0 else if v j = 1 then 2 else 1
    have hval : ∀ j, (((σ j).val : ℤ) - 1) = v j := fun j => by
      have := hv j; dsimp [σ]; split_ifs <;> omega
    have hsupp : Finset.univ.filter (fun j => σ j ≠ 1) = Finset.univ.filter (fun j => v j ≠ 0) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ]
      have hvj := hv j
      by_cases h1 : v j = -1
      · rw [if_pos h1]; exact ⟨fun _ => by omega, fun _ => by decide⟩
      · rw [if_neg h1]
        by_cases h2 : v j = 1
        · rw [if_pos h2]; exact ⟨fun _ => by omega, fun _ => by decide⟩
        · rw [if_neg h2]; exact ⟨fun h => (h rfl).elim, fun h => (h (by omega)).elim⟩
    rw [← hsupp] at hvo ⊢
    exact schur_free_odd_supp_ge_five w hw hsf σ (by
      convert hrel using 1; exact Finset.sum_congr rfl fun j _ => by rw [hval j]) hvo
  rcases Nat.even_or_odd Up.card with hp_ev | hp_odd
  · have hm_odd : Odd Um.card := by
      obtain ⟨r1, hr1⟩ := hU_odd; obtain ⟨r2, hr2⟩ := hp_ev; exact ⟨r1 - r2, by omega⟩
    have h4 := even_nz_supp_ge_four w hw hmono vp
      (fun j => ⟨(hv_exact j).2.2.1, (hv_exact j).2.2.2.1⟩) hrel_p hp_ev hUp_pos
    have h5 := hodd_ge5 vm (fun j => ⟨(hv_exact j).2.2.2.2.1, (hv_exact j).2.2.2.2.2.1⟩) hrel_m hm_odd
    dsimp only [Up, Um] at hpart
    omega
  · have hm_ev : Even Um.card := by
      obtain ⟨r1, hr1⟩ := hU_odd; obtain ⟨r2, hr2⟩ := hp_odd; exact ⟨r1 - r2, by omega⟩
    have h5 := hodd_ge5 vp (fun j => ⟨(hv_exact j).2.2.1, (hv_exact j).2.2.2.1⟩) hrel_p hp_odd
    have h4 := even_nz_supp_ge_four w hw hmono vm
      (fun j => ⟨(hv_exact j).2.2.2.2.1, (hv_exact j).2.2.2.2.2.1⟩) hrel_m hm_ev hUm_pos
    dsimp only [Up, Um] at hpart
    omega

private lemma exists_indep_odd_relations_schur_free {k r : ℕ} (hk : 10 ≤ k) (hr1 : 1 ≤ r) (hr4 : r ≤ 4)
    (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) (hmono : StrictMono w)
    (hsf : ∀ a b c : Fin k, w a + w b ≠ w c)
    (hno : ¬ ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ))
    (hW_ineq :
      let W : ℝ := (Real.sin (Real.pi / ((k + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ))) ^ 2
      ((k : ℝ) + (10 * (2 : ℝ) ^ r) / (32 - (2 : ℝ) ^ r)) * W < 1) :
    ∃ c : Fin (r + 1) → Fin k → ℤ, (∀ s i, -1 ≤ c s i ∧ c s i ≤ 1) ∧
      (∀ s, ∑ i, c s i * (w i : ℤ) = 0 ∧ Odd (∑ i, c s i)) ∧
      ∀ a : Fin (r + 1) → ℤ, (∀ i, ∑ s, a s * c s i = 0) → ∀ s, a s = 0 := by
  classical
  have hbound := yigillkimbu_odd_sum_bound hk w hno
  dsimp only at hbound
  set W : ℝ := (Real.sin (Real.pi / ((k + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ))) ^ 2
  set A : ℝ := 1 - (k : ℝ) * W
  have hW_nn : 0 ≤ W := sq_nonneg _
  have hA_pos : 0 < A := by dsimp [A, W]; linarith [tan_sq_bound_k10 hk]
  set S_odd : Finset (Fin k → Fin 3) :=
    Finset.univ.filter (fun σ : Fin k → Fin 3 =>
      (∑ j : Fin k, (((σ j).val : ℤ) - 1) * (w j : ℤ) = 0) ∧
      Odd (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card)
  change A ≤ ∑ σ ∈ S_odd,
    (A + 2 * ((Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card : ℝ) * W) /
      (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin k => σ j ≠ 1)).card at hbound
  -- Key arithmetic inequality: 2^r * (A + 10*W) / 32 < A
  have hmain_lt : (2 : ℝ) ^ r * ((A + 2 * (5 : ℝ) * W) / (2 : ℝ) ^ 5) < A := by
    have h2r_le : (2 : ℝ) ^ r ≤ 16 := by
      have : (2 : ℕ) ^ r ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hr4
      exact_mod_cast this
    have hden_pos : (0 : ℝ) < 32 - (2 : ℝ) ^ r := by linarith
    have hW_ineq' : ((k : ℝ) * W) + (10 * (2 : ℝ) ^ r) / (32 - (2 : ℝ) ^ r) * W < 1 := by
      have := hW_ineq; dsimp [W] at this ⊢; linarith
    have hmul : (10 * (2 : ℝ) ^ r) * W < (32 - (2 : ℝ) ^ r) * A := by
      have h1 : (10 * (2 : ℝ) ^ r) / (32 - (2 : ℝ) ^ r) * W < A := by dsimp [A]; linarith
      have h2 := mul_lt_mul_of_pos_left h1 hden_pos
      have h3 : (32 - (2 : ℝ) ^ r) * ((10 * (2 : ℝ) ^ r) / (32 - (2 : ℝ) ^ r) * W) = (10 * (2 : ℝ) ^ r) * W := by
        field_simp [hden_pos.ne']
      linarith
    have : (2 : ℝ) ^ r * (A + 10 * W) < 32 * A := by linarith
    norm_num; linarith
  by_contra hno_r1
  -- Find maximum d ≤ r for which d Q-linearly independent elements exist in S_odd
  let HasInd : ℕ → Prop := fun d =>
    ∃ τ : Fin d → Fin k → Fin 3, (∀ s, τ s ∈ S_odd) ∧
      ∀ α : Fin d → ℚ, (∀ j, ∑ s, α s * ((((τ s j).val : ℤ) - 1 : ℤ) : ℚ) = 0) → ∀ s, α s = 0
  have hnot_r1 : ¬ HasInd (r + 1) := by
    rintro ⟨τ, hτ_mem, hτ_ind⟩
    apply hno_r1
    refine ⟨fun s i => ((τ s i).val : ℤ) - 1, fun s i => by dsimp only; have := (τ s i).isLt; omega,
      fun s => ⟨(Finset.mem_filter.mp (hτ_mem s)).2.1,
        (odd_sum_iff_odd_supp (τ s)).mpr (Finset.mem_filter.mp (hτ_mem s)).2.2⟩,
      fun a ha s => ?_⟩
    have hq := hτ_ind (fun s => (a s : ℚ)) (fun j => by exact_mod_cast ha j) s
    exact_mod_cast hq
  -- Note S_odd is nonempty (otherwise 0 ≥ A, contradiction)
  have hS_ne : S_odd.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hbound; linarith
  have hHas1 : HasInd 1 := by
    obtain ⟨σ₀, hσ₀⟩ := hS_ne
    refine ⟨fun _ => σ₀, fun _ => hσ₀, fun α hα s => ?_⟩
    have h5 := schur_free_odd_supp_ge_five w hw hsf σ₀
      (Finset.mem_filter.mp hσ₀).2.1 (Finset.mem_filter.mp hσ₀).2.2
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (fun j : Fin k => σ₀ j ≠ 1)).card by omega)
    have hne : ((((σ₀ j₀).val : ℤ) - 1 : ℤ) : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (fin3_val_sub_one_ne_zero (Finset.mem_filter.mp hj₀).2)
    have h0 := hα j₀; simp only [Fin.sum_univ_one] at h0
    have hs0 : s = 0 := Fin.eq_zero s
    rw [hs0]; exact (mul_eq_zero.mp h0).resolve_right hne
  -- Pick maximum d ∈ Finset.Icc 1 r with HasInd d
  let validD : Finset ℕ := (Finset.Icc 1 r).filter HasInd
  have hvalid_ne : validD.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hr1⟩, hHas1⟩⟩
  obtain ⟨d, hd_mem, hd_max⟩ := Finset.exists_max_image validD id hvalid_ne
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_mem).1).1
  have hdr : d ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_mem).1).2
  obtain ⟨τ, hτ_mem, hτ_ind⟩ := (Finset.mem_filter.mp hd_mem).2
  have hnot_d1 : ¬ HasInd (d + 1) := by
    by_cases hdeq : d = r
    · rw [hdeq]; exact hnot_r1
    · intro h
      have hmem : d + 1 ∈ validD := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h⟩
      have hle := hd_max (d + 1) hmem
      dsimp at hle; omega
  -- Every σ ∈ S_odd is in span_Q(τ)
  let u : Fin d → Fin k → ℚ := fun s j => ((((τ s j).val : ℤ) - 1 : ℤ) : ℚ)
  have hspan : ∀ σ ∈ S_odd, ∃ α : Fin d → ℚ, ∀ j : Fin k,
      ((((σ j).val : ℤ) - 1 : ℤ) : ℚ) = ∑ s, α s * u s j := by
    intro σ hσ
    let τ' : Fin (d + 1) → Fin k → Fin 3 := Fin.snoc (α := fun _ => Fin k → Fin 3) τ σ
    have hdep : ∃ β : Fin (d + 1) → ℚ, (∃ s, β s ≠ 0) ∧
        ∀ j : Fin k, ∑ s, β s * ((((τ' s j).val : ℤ) - 1 : ℤ) : ℚ) = 0 := by
      by_contra hall; push Not at hall
      exact hnot_d1 ⟨τ', fun s => Fin.lastCases (by simpa [τ'] using hσ) (fun s' => by simpa [τ'] using hτ_mem s') s,
        fun β hβ s => by
          by_contra hne
          obtain ⟨j, hj⟩ := hall β ⟨s, hne⟩
          exact hj (hβ j)⟩
    obtain ⟨β, ⟨s₀, hs₀⟩, hβ⟩ := hdep
    have hlast_ne : β (Fin.last d) ≠ 0 := by
      intro h0
      have hcast : ∀ s : Fin d, β s.castSucc = 0 := hτ_ind (fun s => β s.castSucc) (fun j => by
        have hj := hβ j; rw [Fin.sum_univ_castSucc, h0, zero_mul, add_zero] at hj
        simpa [τ'] using hj)
      exact (Fin.lastCases (motive := fun s => β s ≠ 0 → False)
        (fun h => h h0) (fun s' h => h (hcast s')) s₀) hs₀
    refine ⟨fun s => -(β s.castSucc) / β (Fin.last d), fun j => ?_⟩
    have hj := hβ j
    rw [Fin.sum_univ_castSucc] at hj
    simp only [τ', Fin.snoc_castSucc, Fin.snoc_last] at hj
    have hsum : ∑ s : Fin d, (-(β s.castSucc) / β (Fin.last d)) * u s j =
        -(∑ s : Fin d, β s.castSucc * u s j) / β (Fin.last d) := by
      simp_rw [div_eq_mul_inv, neg_mul]
      rw [Finset.sum_neg_distrib, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hsum]; dsimp [u] at *; field_simp [hlast_ne]; linarith
  -- Get d pivots p : Fin d → Fin k
  obtain ⟨p, hp⟩ := exists_pivots_of_indep u hτ_ind
  -- Pattern set P has card ≤ 2^(d - 1)
  set supp : (Fin k → Fin 3) → Finset (Fin k) := fun σ => Finset.univ.filter (fun j : Fin k => σ j ≠ 1)
  set P : Finset (Finset (Fin k)) := S_odd.image supp
  have hP_le : P.card ≤ 2 ^ (d - 1) := schur_free_odd_patterns_le hd1 u S_odd
    (fun σ hσ => (Finset.mem_filter.mp hσ).2.2) hspan
  -- Bound each fiber F_U = S_odd.filter (fun σ => supp σ = U) by 2 * f(5)
  have hfiber_ub : ∀ U ∈ P,
      ∑ σ ∈ S_odd.filter (fun σ => supp σ = U),
        (A + 2 * ((supp σ).card : ℝ) * W) / (2 : ℝ) ^ (supp σ).card ≤
      2 * ((A + 2 * (5 : ℝ) * W) / (2 : ℝ) ^ 5) := by
    intro U hU
    set F_U := S_odd.filter (fun σ => supp σ = U)
    have hU_odd : Odd U.card := by
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hU; exact (Finset.mem_filter.mp hσ).2.2
    have hU_ge5 : 5 ≤ U.card := by
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hU
      exact schur_free_odd_supp_ge_five w hw hsf σ
        (Finset.mem_filter.mp hσ).2.1 (Finset.mem_filter.mp hσ).2.2
    have hsum_eq : ∑ σ ∈ F_U, (A + 2 * ((supp σ).card : ℝ) * W) / (2 : ℝ) ^ (supp σ).card =
        (F_U.card : ℝ) * ((A + 2 * (U.card : ℝ) * W) / (2 : ℝ) ^ U.card) := by
      have hc : ∀ σ ∈ F_U, (A + 2 * ((supp σ).card : ℝ) * W) / (2 : ℝ) ^ (supp σ).card =
          (A + 2 * (U.card : ℝ) * W) / (2 : ℝ) ^ U.card := fun σ hσ => by
        rw [(Finset.mem_filter.mp hσ).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    by_cases hle2 : F_U.card ≤ 2
    · have h1 := weight_le_of_ge hA_pos hW_nn (by decide) hU_ge5
      have h2 : (F_U.card : ℝ) ≤ 2 := by exact_mod_cast hle2
      have hnn : 0 ≤ (A + 2 * (U.card : ℝ) * W) / (2 : ℝ) ^ U.card := div_nonneg (add_nonneg hA_pos.le (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hW_nn)) (pow_nonneg (by norm_num) _)
      exact mul_le_mul h2 h1 hnn (by norm_num)
    · -- F_U.card > 2: first show F_U.card ≤ 2^d via injective map to Fin d → Bool
      have hF_le_2d : F_U.card ≤ 2 ^ d := by
        let φ : (Fin k → Fin 3) → (Fin d → Bool) := fun σ b => decide (σ (p b) = 2)
        have hinj : Set.InjOn φ (F_U : Set (Fin k → Fin 3)) := by
          intro σ₁ h1 σ₂ h2 heq
          have h1S := (Finset.mem_filter.mp h1).1
          have h2S := (Finset.mem_filter.mp h2).1
          have h1U := (Finset.mem_filter.mp h1).2
          have h2U := (Finset.mem_filter.mp h2).2
          obtain ⟨α₁, hsp1⟩ := hspan σ₁ h1S
          obtain ⟨α₂, hsp2⟩ := hspan σ₂ h2S
          have hp_eq : ∀ b : Fin d, σ₁ (p b) = σ₂ (p b) := fun b => by
            have hdec : decide (σ₁ (p b) = 2) = decide (σ₂ (p b) = 2) := congr_fun heq b
            by_cases hmem : p b ∈ U
            · have h1ne : σ₁ (p b) ≠ 1 := by
                rw [← h1U, Finset.mem_filter] at hmem; exact hmem.2
              have h2ne : σ₂ (p b) ≠ 1 := by
                rw [← h2U, Finset.mem_filter] at hmem; exact hmem.2
              exact fin3_eq_of_ne_one_decide h1ne h2ne hdec
            · have h1eq : σ₁ (p b) = 1 := by
                by_contra hne; exact hmem (h1U ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              have h2eq : σ₂ (p b) = 1 := by
                by_contra hne; exact hmem (h2U ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              rw [h1eq, h2eq]
          have hα_eq : ∀ s : Fin d, α₁ s - α₂ s = 0 := hp (fun s => α₁ s - α₂ s) (fun b => by
            have h1b := hsp1 (p b); have h2b := hsp2 (p b); rw [hp_eq b] at h1b
            calc
              ∑ s, (α₁ s - α₂ s) * u s (p b)
                = (∑ s, α₁ s * u s (p b)) - (∑ s, α₂ s * u s (p b)) := by
                  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
              _ = 0 := by linarith)
          ext j
          have h1j := hsp1 j; have h2j := hsp2 j
          have hq : ((((σ₁ j).val : ℤ) - 1 : ℤ) : ℚ) = ((((σ₂ j).val : ℤ) - 1 : ℤ) : ℚ) := by
            rw [h1j, h2j]; refine Finset.sum_congr rfl fun s _ => by
              rw [sub_eq_zero.mp (hα_eq s)]
          have hz : (((σ₁ j).val : ℤ) - 1) = (((σ₂ j).val : ℤ) - 1) := by exact_mod_cast hq
          omega
        calc
          F_U.card = (F_U.image φ).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset (Fin d → Bool)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = 2 ^ d := by simp
      -- Next show U.card ≥ 9 using non-antipodal pair σ₁, σ₂ ∈ F_U
      have hU_ge9 : 9 ≤ U.card := schur_free_fiber_supp_ge_nine w hw hmono hsf U hU_odd F_U
        (fun σ hσ => (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2.1)
        (fun σ hσ => (Finset.mem_filter.mp hσ).2) hle2
      -- Combine F_U.card ≤ 2^d ≤ 16 and U.card ≥ 9: 16 * f(9) ≤ 2 * f(5)!
      have h9 := weight_le_of_ge hA_pos hW_nn (by decide) hU_ge9
      have hF16 : (F_U.card : ℝ) ≤ 16 := by
        have h16 : F_U.card ≤ 16 := le_trans hF_le_2d (le_trans (Nat.pow_le_pow_right (by decide) (le_trans hdr hr4)) (by decide))
        exact_mod_cast h16
      have hnn : 0 ≤ (A + 2 * (U.card : ℝ) * W) / (2 : ℝ) ^ U.card := div_nonneg (add_nonneg hA_pos.le (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hW_nn)) (pow_nonneg (by norm_num) _)
      have h16f9 : 16 * ((A + 2 * (9 : ℝ) * W) / (2 : ℝ) ^ 9) ≤ 2 * ((A + 2 * (5 : ℝ) * W) / (2 : ℝ) ^ 5) := by
        norm_num; linarith
      exact le_trans (mul_le_mul hF16 h9 hnn (by norm_num)) h16f9
  -- Sum over all patterns U ∈ P
  have hsum_part : ∑ σ ∈ S_odd, (A + 2 * ((supp σ).card : ℝ) * W) / (2 : ℝ) ^ (supp σ).card =
      ∑ U ∈ P, ∑ σ ∈ S_odd.filter (fun σ => supp σ = U),
        (A + 2 * ((supp σ).card : ℝ) * W) / (2 : ℝ) ^ (supp σ).card := by
    rw [Finset.sum_fiberwise_of_maps_to (fun σ hσ => Finset.mem_image_of_mem supp hσ)]
  have htotal_ub : ∑ σ ∈ S_odd, (A + 2 * ((supp σ).card : ℝ) * W) / (2 : ℝ) ^ (supp σ).card ≤
      (2 : ℝ) ^ r * ((A + 2 * (5 : ℝ) * W) / (2 : ℝ) ^ 5) := by
    rw [hsum_part]
    calc
      ∑ U ∈ P, ∑ σ ∈ S_odd.filter (fun σ => supp σ = U),
          (A + 2 * ((supp σ).card : ℝ) * W) / (2 : ℝ) ^ (supp σ).card
        ≤ ∑ _ ∈ P, (2 * ((A + 2 * (5 : ℝ) * W) / (2 : ℝ) ^ 5)) := Finset.sum_le_sum hfiber_ub
      _ = (P.card : ℝ) * (2 * ((A + 2 * (5 : ℝ) * W) / (2 : ℝ) ^ 5)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (d - 1) * (2 * ((A + 2 * (5 : ℝ) * W) / (2 : ℝ) ^ 5)) := by
          have hPr : (P.card : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by exact_mod_cast hP_le
          have hnn : 0 ≤ 2 * ((A + 2 * (5 : ℝ) * W) / (2 : ℝ) ^ 5) :=
            mul_nonneg (by norm_num) (div_nonneg (by linarith) (by norm_num))
          exact mul_le_mul_of_nonneg_right hPr hnn
      _ = (2 : ℝ) ^ d * ((A + 2 * (5 : ℝ) * W) / (2 : ℝ) ^ 5) := by
          have hd_eq : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 1) * 2 := by
            conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ]
          rw [hd_eq]; ring
      _ ≤ (2 : ℝ) ^ r * ((A + 2 * (5 : ℝ) * W) / (2 : ℝ) ^ 5) := by
          have h2dr : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ r := by exact_mod_cast (Nat.pow_le_pow_right (by decide) hdr)
          have hnn : 0 ≤ (A + 2 * (5 : ℝ) * W) / (2 : ℝ) ^ 5 := div_nonneg (by linarith) (by norm_num)
          exact mul_le_mul_of_nonneg_right h2dr hnn
  linarith

-- Concrete W inequalities for H1 (k = 11, r = 2), H2 (k ≥ 13, r = 3), H3 (k ≥ 17, r = 4)
private lemma schur_W_bound_r2_k11 :
    let W : ℝ := (Real.sin (Real.pi / ((11 + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((11 + 1 : ℕ) : ℝ))) ^ 2
    ((11 : ℝ) + (10 * (2 : ℝ) ^ 2) / (32 - (2 : ℝ) ^ 2)) * W < 1 := by
  intro W
  set x : ℝ := Real.pi / ((11 + 1 : ℕ) : ℝ)
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hx_lt : x < 0.2625 := by dsimp [x]; norm_num; linarith
  have hsin_le : Real.sin x ≤ x := Real.sin_le hx_pos.le
  have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx_pos.le (by linarith [Real.pi_gt_three])
  have hcos_ge : (0.965 : ℝ) < Real.cos x := by
    have h := one_sub_sq_div_two_le_cos_nonneg x hx_pos.le
    nlinarith
  have hW_lt : W < (0.2625 / 0.965) ^ 2 := by
    have hW_eq : W = (Real.sin x / Real.cos x) ^ 2 := rfl
    rw [hW_eq]
    have h1 : Real.sin x / Real.cos x < 0.2625 / 0.965 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have hnn : 0 ≤ Real.sin x / Real.cos x := div_nonneg hsin_nn (by linarith)
    nlinarith
  norm_num at hW_lt ⊢
  nlinarith

private lemma schur_W_bound_r3_k13 {k : ℕ} (hk : 13 ≤ k) :
    let W : ℝ := (Real.sin (Real.pi / ((k + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ))) ^ 2
    ((k : ℝ) + (10 * (2 : ℝ) ^ 3) / (32 - (2 : ℝ) ^ 3)) * W < 1 := by
  intro W
  set x : ℝ := Real.pi / ((k + 1 : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hx_pos : 0 < x := div_pos Real.pi_pos hk_pos
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hk13 : (13 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hx_le : x < 0.225 := by
    dsimp [x]; rw [div_lt_iff₀ hk_pos, hk1]; linarith
  have hsin_le : Real.sin x ≤ x := Real.sin_le hx_pos.le
  have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx_pos.le (by linarith [Real.pi_gt_three])
  have hcos_ge : (0.974 : ℝ) < Real.cos x := by
    have h := one_sub_sq_div_two_le_cos_nonneg x hx_pos.le
    nlinarith
  have hW_le : W < (3.15 / (0.974 * ((k + 1 : ℕ) : ℝ))) ^ 2 := by
    dsimp [W]
    have h1 : Real.sin x / Real.cos x < 3.15 / (0.974 * ((k + 1 : ℕ) : ℝ)) := by
      rw [div_lt_div_iff₀ (by linarith) (by positivity)]
      have h2 : x * ((k + 1 : ℕ) : ℝ) = Real.pi := div_mul_cancel₀ _ hk_pos.ne'
      have h3 : Real.sin x * ((k + 1 : ℕ) : ℝ) ≤ Real.pi := by nlinarith
      nlinarith
    have hnn : 0 ≤ Real.sin x / Real.cos x := div_nonneg hsin_nn (by linarith)
    nlinarith
  have hden_pos : (0 : ℝ) < (0.974 * ((k + 1 : ℕ) : ℝ)) ^ 2 := by positivity
  have hquad : ((k : ℝ) + (10 * (2 : ℝ) ^ 3) / (32 - (2 : ℝ) ^ 3)) * (3.15 : ℝ) ^ 2 <
      (0.974 * ((k + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [hk1]; norm_num; nlinarith
  have hmul : ((k : ℝ) + (10 * (2 : ℝ) ^ 3) / (32 - (2 : ℝ) ^ 3)) *
      (3.15 / (0.974 * ((k + 1 : ℕ) : ℝ))) ^ 2 < 1 := by
    rw [div_pow, mul_div_assoc', div_lt_one hden_pos]
    exact hquad
  have hcoeff_pos : 0 < (k : ℝ) + (10 * (2 : ℝ) ^ 3) / (32 - (2 : ℝ) ^ 3) := by norm_num; linarith
  nlinarith

private lemma schur_W_bound_r4_k17 {k : ℕ} (hk : 17 ≤ k) :
    let W : ℝ := (Real.sin (Real.pi / ((k + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ))) ^ 2
    ((k : ℝ) + (10 * (2 : ℝ) ^ 4) / (32 - (2 : ℝ) ^ 4)) * W < 1 := by
  intro W
  set x : ℝ := Real.pi / ((k + 1 : ℕ) : ℝ)
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hx_pos : 0 < x := div_pos Real.pi_pos hk_pos
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hk17 : (17 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hx_le : x < 0.175 := by
    dsimp [x]; rw [div_lt_iff₀ hk_pos, hk1]; linarith
  have hsin_le : Real.sin x ≤ x := Real.sin_le hx_pos.le
  have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx_pos.le (by linarith [Real.pi_gt_three])
  have hcos_ge : (0.984 : ℝ) < Real.cos x := by
    have h := one_sub_sq_div_two_le_cos_nonneg x hx_pos.le
    nlinarith
  have hW_le : W < (3.15 / (0.984 * ((k + 1 : ℕ) : ℝ))) ^ 2 := by
    dsimp [W]
    have h1 : Real.sin x / Real.cos x < 3.15 / (0.984 * ((k + 1 : ℕ) : ℝ)) := by
      rw [div_lt_div_iff₀ (by linarith) (by positivity)]
      have h2 : x * ((k + 1 : ℕ) : ℝ) = Real.pi := div_mul_cancel₀ _ hk_pos.ne'
      have h3 : Real.sin x * ((k + 1 : ℕ) : ℝ) ≤ Real.pi := by nlinarith
      nlinarith
    have hnn : 0 ≤ Real.sin x / Real.cos x := div_nonneg hsin_nn (by linarith)
    nlinarith
  have hden_pos : (0 : ℝ) < (0.984 * ((k + 1 : ℕ) : ℝ)) ^ 2 := by positivity
  have hquad : ((k : ℝ) + (10 * (2 : ℝ) ^ 4) / (32 - (2 : ℝ) ^ 4)) * (3.15 : ℝ) ^ 2 <
      (0.984 * ((k + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [hk1]; norm_num; nlinarith
  have hmul : ((k : ℝ) + (10 * (2 : ℝ) ^ 4) / (32 - (2 : ℝ) ^ 4)) *
      (3.15 / (0.984 * ((k + 1 : ℕ) : ℝ))) ^ 2 < 1 := by
    rw [div_pow, mul_div_assoc', div_lt_one hden_pos]
    exact hquad
  have hcoeff_pos : 0 < (k : ℝ) + (10 * (2 : ℝ) ^ 4) / (32 - (2 : ℝ) ^ 4) := by norm_num; linarith
  nlinarith

/- ### Module 3: Multi-Entry Small-Deletion Window Exclusion (d ≥ 0, q ≥ 2, 5*d*q ≤ k + 1) -/

private lemma unitAddCircle_dist_ge_of_Icc {x δ : ℝ} (m : ℤ)
    (hlo : (m : ℝ) + δ ≤ x) (hhi : x ≤ (m : ℝ) + 1 - δ) :
    δ ≤ dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq]
  set r : ℤ := round x
  rcases le_or_gt r m with hrm | hrm
  · have hr' : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
    have : δ ≤ x - (r : ℝ) := by linarith
    exact le_trans this (le_abs_self _)
  · have hr1 : m + 1 ≤ r := by omega
    have hr' : (m : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hr1
    have : δ ≤ (r : ℝ) - x := by linarith
    calc
      δ ≤ (r : ℝ) - x := this
      _ = -(x - (r : ℝ)) := by ring
      _ ≤ |x - (r : ℝ)| := neg_le_abs _

private lemma closed_Icc_covered_length_le : ∀ (N : ℕ) (L : List (ℝ × ℝ)), L.length ≤ N →
    ∀ a b : ℝ, a ≤ b →
      (∀ t ∈ Set.Icc a b, ∃ iv ∈ L, iv.1 < t ∧ t < iv.2) →
      b - a ≤ (L.map (fun iv => max 0 (min b iv.2 - max a iv.1))).sum
  | 0, L, hlen, a, b, hab, hcov => by
    have hL : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hL
    obtain ⟨iv, hiv, _⟩ := hcov a ⟨le_rfl, hab⟩
    exact (List.not_mem_nil hiv).elim
  | N + 1, L, hlen, a, b, hab, hcov => by
    classical
    by_cases heq : a = b
    · subst heq; rw [sub_self]
      exact List.sum_nonneg (fun x hx => by
        obtain ⟨iv, _, rfl⟩ := List.mem_map.mp hx
        exact le_max_left 0 _)
    obtain ⟨iv₀, hiv₀, hu₀, hv₀⟩ := hcov a ⟨le_rfl, hab⟩
    have hsum_split : (L.map (fun iv => max 0 (min b iv.2 - max a iv.1))).sum =
        max 0 (min b iv₀.2 - max a iv₀.1) +
        ((L.erase iv₀).map (fun iv => max 0 (min b iv.2 - max a iv.1))).sum := by
      have hperm : L.Perm (iv₀ :: L.erase iv₀) := List.perm_cons_erase hiv₀
      rw [(hperm.map (fun iv => max 0 (min b iv.2 - max a iv.1))).sum_eq, List.map_cons, List.sum_cons]
    rw [hsum_split]
    have hmax_a : max a iv₀.1 = a := max_eq_left hu₀.le
    by_cases hbv₀ : b ≤ iv₀.2
    · have hmin_b : min b iv₀.2 = b := min_eq_left hbv₀
      have hrest_nn : 0 ≤ ((L.erase iv₀).map (fun iv => max 0 (min b iv.2 - max a iv.1))).sum :=
        List.sum_nonneg (fun x hx => by
          obtain ⟨iv, _, rfl⟩ := List.mem_map.mp hx
          exact le_max_left 0 _)
      rw [hmax_a, hmin_b, max_eq_right (by linarith)]
      linarith
    · push Not at hbv₀
      have hmin_b : min b iv₀.2 = iv₀.2 := min_eq_right hbv₀.le
      have hlen_er : (L.erase iv₀).length ≤ N := by
        rw [List.length_erase_of_mem hiv₀]; omega
      have hcov' : ∀ t ∈ Set.Icc iv₀.2 b, ∃ iv ∈ L.erase iv₀, iv.1 < t ∧ t < iv.2 := by
        intro t ht
        obtain ⟨iv, hiv, h1, h2⟩ := hcov t ⟨le_trans hv₀.le ht.1, ht.2⟩
        have hne : iv ≠ iv₀ := fun h => by rw [h] at h2; linarith [ht.1]
        exact ⟨iv, (List.mem_erase_of_ne hne).mpr hiv, h1, h2⟩
      have hih := closed_Icc_covered_length_le N (L.erase iv₀) hlen_er iv₀.2 b hbv₀.le hcov'
      have hmono_sum : ((L.erase iv₀).map (fun iv => max 0 (min b iv.2 - max iv₀.2 iv.1))).sum ≤
          ((L.erase iv₀).map (fun iv => max 0 (min b iv.2 - max a iv.1))).sum := by
        induction (L.erase iv₀) with
        | nil => simp
        | cons x xs ihs =>
          simp only [List.map_cons, List.sum_cons]
          have hterm : max 0 (min b x.2 - max iv₀.2 x.1) ≤ max 0 (min b x.2 - max a x.1) := by
            refine max_le_max_left 0 ?_
            have : max a x.1 ≤ max iv₀.2 x.1 := max_le_max_right x.1 hv₀.le
            linarith
          linarith
      rw [hmax_a, hmin_b, max_eq_right (by linarith)]
      linarith

private lemma clipped_split_eq {A B c u v : ℝ} (hAc : A ≤ c) (hcB : c ≤ B) :
    max 0 (min B v - max A u) =
      max 0 (min c v - max A u) + max 0 (min B v - max c u) := by
  rcases le_total v c with hvc | hcv
  · have h1 : min B v = v := min_eq_right (le_trans hvc hcB)
    have h2 : min c v = v := min_eq_right hvc
    have h3 : v - max c u ≤ 0 := by
      have : c ≤ max c u := le_max_left c u
      linarith
    rw [h1, h2, max_eq_left h3, add_zero]
  · rcases le_total c u with hcu | huc
    · have h1 : max A u = u := max_eq_right (le_trans hAc hcu)
      have h2 : max c u = u := max_eq_right hcu
      have h3 : min c v - u ≤ 0 := by
        have : min c v ≤ c := min_le_left c v
        linarith
      rw [h1, h2, max_eq_left h3, zero_add]
    · have h1 : min c v = c := min_eq_left hcv
      have h2 : max c u = c := max_eq_left huc
      have h3 : max A u ≤ c := max_le hAc huc
      have h4 : c ≤ min B v := le_min hcB hcv
      have ha : max 0 (min B v - max A u) = min B v - max A u := max_eq_right (by linarith)
      have hb : max 0 (c - max A u) = c - max A u := max_eq_right (by linarith)
      have hc : max 0 (min B v - c) = min B v - c := max_eq_right (by linarith)
      rw [h1, h2, ha, hb, hc]; ring

private lemma unit_interval_bad_sum_le {x h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) (J : Finset ℤ) :
    ∑ j ∈ J, max 0 (min (x + 1) ((j : ℝ) + h) - max x ((j : ℝ) - h)) ≤ 2 * h := by
  set j₀ : ℤ := ⌊x + h⌋
  have hj₀_le : (j₀ : ℝ) ≤ x + h := Int.floor_le (x + h)
  have hj₀_lt : x + h < (j₀ : ℝ) + 1 := Int.lt_floor_add_one (x + h)
  have hzero : ∀ j : ℤ, j ≠ j₀ → j ≠ j₀ + 1 →
      max 0 (min (x + 1) ((j : ℝ) + h) - max x ((j : ℝ) - h)) = 0 := by
    intro j hne0 hne1
    refine max_eq_left ?_
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · have hle : j ≤ j₀ - 1 := by omega
      have hle' : (j : ℝ) ≤ (j₀ : ℝ) - 1 := by exact_mod_cast hle
      have h1 : min (x + 1) ((j : ℝ) + h) ≤ (j : ℝ) + h := min_le_right _ _
      have h2 : x ≤ max x ((j : ℝ) - h) := le_max_left _ _
      linarith
    · have hge : j₀ + 2 ≤ j := by omega
      have hge' : (j₀ : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hge
      have h1 : min (x + 1) ((j : ℝ) + h) ≤ x + 1 := min_le_left _ _
      have h2 : (j : ℝ) - h ≤ max x ((j : ℝ) - h) := le_max_right _ _
      linarith
  have hsum_le : ∑ j ∈ J, max 0 (min (x + 1) ((j : ℝ) + h) - max x ((j : ℝ) - h)) ≤
      ∑ j ∈ ({j₀, j₀ + 1} : Finset ℤ), max 0 (min (x + 1) ((j : ℝ) + h) - max x ((j : ℝ) - h)) := by
    have hsub1 : ∑ j ∈ J, max 0 (min (x + 1) ((j : ℝ) + h) - max x ((j : ℝ) - h)) =
        ∑ j ∈ J ∩ ({j₀, j₀ + 1} : Finset ℤ), max 0 (min (x + 1) ((j : ℝ) + h) - max x ((j : ℝ) - h)) := by
      refine (Finset.sum_subset Finset.inter_subset_left fun j hj hnot => ?_).symm
      have hnot2 : j ∉ ({j₀, j₀ + 1} : Finset ℤ) := fun h => hnot (Finset.mem_inter.mpr ⟨hj, h⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot2
      exact hzero j hnot2.1 hnot2.2
    rw [hsub1]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => le_max_left 0 _)
  refine le_trans hsum_le ?_
  rw [Finset.sum_pair (by omega : j₀ ≠ j₀ + 1)]
  push_cast
  set u : ℝ := x + h - (j₀ : ℝ)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : u < 1 := by dsimp [u]; linarith
  have ht0 : max 0 (min (x + 1) ((j₀ : ℝ) + h) - max x ((j₀ : ℝ) - h)) = max 0 (2 * h - u) := by
    have h1 : min (x + 1) ((j₀ : ℝ) + h) = (j₀ : ℝ) + h := min_eq_right (by dsimp [u] at hu0; linarith)
    have h2 : max x ((j₀ : ℝ) - h) = x := max_eq_left (by linarith)
    rw [h1, h2]; congr 1; dsimp [u]; ring
  have ht1 : max 0 (min (x + 1) ((j₀ : ℝ) + 1 + h) - max x ((j₀ : ℝ) + 1 - h)) = min u (2 * h) := by
    have h2 : max x ((j₀ : ℝ) + 1 - h) = (j₀ : ℝ) + 1 - h := max_eq_right (by linarith)
    rw [h2]
    rcases le_or_gt u (2 * h) with huh | huh
    · have h1 : min (x + 1) ((j₀ : ℝ) + 1 + h) = x + 1 := min_eq_left (by dsimp [u] at huh; linarith)
      rw [h1, min_eq_left huh]
      have heq : x + 1 - ((j₀ : ℝ) + 1 - h) = u := by dsimp [u]; ring
      rw [heq, max_eq_right hu0]
    · have h1 : min (x + 1) ((j₀ : ℝ) + 1 + h) = (j₀ : ℝ) + 1 + h := min_eq_right (by dsimp [u] at huh; linarith)
      rw [h1, min_eq_right huh.le]
      have heq : (j₀ : ℝ) + 1 + h - ((j₀ : ℝ) + 1 - h) = 2 * h := by ring
      rw [heq, max_eq_right (by linarith)]
  rw [ht0, ht1]
  rcases le_or_gt u (2 * h) with huh | huh
  · rw [max_eq_right (by linarith), min_eq_left huh]; linarith
  · rw [max_eq_left (by linarith), min_eq_right huh.le]; linarith

private lemma rem_interval_bad_sum_le {x r h : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) (J : Finset ℤ) :
    ∑ j ∈ J, max 0 (min (x + r) ((j : ℝ) + h) - max x ((j : ℝ) - h)) ≤ min r (2 * h) := by
  refine le_min ?_ ?_
  · set j₀ : ℤ := ⌊x + h⌋
    have hj₀_le : (j₀ : ℝ) ≤ x + h := Int.floor_le (x + h)
    have hj₀_lt : x + h < (j₀ : ℝ) + 1 := Int.lt_floor_add_one (x + h)
    have hzero : ∀ j : ℤ, j ≠ j₀ → j ≠ j₀ + 1 →
        max 0 (min (x + r) ((j : ℝ) + h) - max x ((j : ℝ) - h)) = 0 := by
      intro j hne0 hne1
      refine max_eq_left ?_
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have hle : j ≤ j₀ - 1 := by omega
        have hle' : (j : ℝ) ≤ (j₀ : ℝ) - 1 := by exact_mod_cast hle
        have h1 : min (x + r) ((j : ℝ) + h) ≤ (j : ℝ) + h := min_le_right _ _
        have h2 : x ≤ max x ((j : ℝ) - h) := le_max_left _ _
        linarith
      · have hge : j₀ + 2 ≤ j := by omega
        have hge' : (j₀ : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hge
        have h1 : min (x + r) ((j : ℝ) + h) ≤ x + r := min_le_left _ _
        have h2 : (j : ℝ) - h ≤ max x ((j : ℝ) - h) := le_max_right _ _
        linarith
    have hsum_le : ∑ j ∈ J, max 0 (min (x + r) ((j : ℝ) + h) - max x ((j : ℝ) - h)) ≤
        ∑ j ∈ ({j₀, j₀ + 1} : Finset ℤ), max 0 (min (x + r) ((j : ℝ) + h) - max x ((j : ℝ) - h)) := by
      have hsub1 : ∑ j ∈ J, max 0 (min (x + r) ((j : ℝ) + h) - max x ((j : ℝ) - h)) =
          ∑ j ∈ J ∩ ({j₀, j₀ + 1} : Finset ℤ), max 0 (min (x + r) ((j : ℝ) + h) - max x ((j : ℝ) - h)) := by
        refine (Finset.sum_subset Finset.inter_subset_left fun j hj hnot => ?_).symm
        have hnot2 : j ∉ ({j₀, j₀ + 1} : Finset ℤ) := fun h => hnot (Finset.mem_inter.mpr ⟨hj, h⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot2
        exact hzero j hnot2.1 hnot2.2
      rw [hsub1]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => le_max_left 0 _)
    refine le_trans hsum_le ?_
    rw [Finset.sum_pair (by omega : j₀ ≠ j₀ + 1)]
    push_cast
    have ha_le : min (x + r) ((j₀ : ℝ) + h) ≤ (j₀ : ℝ) + h := min_le_right _ _
    have ha_le2 : min (x + r) ((j₀ : ℝ) + h) ≤ x + r := min_le_left _ _
    have hb_ge : x ≤ max x ((j₀ : ℝ) - h) := le_max_left _ _
    have hc_le : min (x + r) ((j₀ : ℝ) + 1 + h) ≤ x + r := min_le_left _ _
    have hd_ge : (j₀ : ℝ) + 1 - h ≤ max x ((j₀ : ℝ) + 1 - h) := le_max_right _ _
    have hd_ge2 : x ≤ max x ((j₀ : ℝ) + 1 - h) := le_max_left _ _
    have hdisj : (j₀ : ℝ) + h ≤ (j₀ : ℝ) + 1 - h := by linarith
    rcases le_total (min (x + r) ((j₀ : ℝ) + h) - max x ((j₀ : ℝ) - h)) 0 with h1 | h1 <;>
    rcases le_total (min (x + r) ((j₀ : ℝ) + 1 + h) - max x ((j₀ : ℝ) + 1 - h)) 0 with h2 | h2
    · rw [max_eq_left h1, max_eq_left h2]; linarith
    · rw [max_eq_left h1, max_eq_right h2]; linarith
    · rw [max_eq_right h1, max_eq_left h2]; linarith
    · rw [max_eq_right h1, max_eq_right h2]; linarith
  · refine le_trans ?_ (unit_interval_bad_sum_le hh0 hh1 J (x := x))
    refine Finset.sum_le_sum fun j _ => ?_
    refine max_le_max_left 0 ?_
    have : min (x + r) ((j : ℝ) + h) ≤ min (x + 1) ((j : ℝ) + h) := min_le_min_right _ (by linarith)
    linarith

private lemma periodic_bad_sum_le_scaled {A B h : ℝ} (hAB : A ≤ B) (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (J : Finset ℤ) :
    ∑ j ∈ J, max 0 (min B ((j : ℝ) + h) - max A ((j : ℝ) - h)) ≤
      2 * h * (B - A) + 2 * h * (1 - 2 * h) := by
  have haux : ∀ (m : ℕ) (A₀ B₀ : ℝ), A₀ ≤ B₀ → B₀ - A₀ ≤ (m : ℝ) + 1 →
      (∀ (r : ℝ), B₀ = A₀ + (m : ℝ) + r → 0 ≤ r → r ≤ 1 →
        ∑ j ∈ J, max 0 (min B₀ ((j : ℝ) + h) - max A₀ ((j : ℝ) - h)) ≤
          2 * h * (m : ℝ) + min r (2 * h)) := by
    intro m
    induction m with
    | zero =>
      intro A₀ B₀ _ _ r hr hr0 hr1
      simp only [Nat.cast_zero, add_zero, mul_zero, zero_add] at hr ⊢
      rw [hr]
      exact rem_interval_bad_sum_le hr0 hr1 hh0 hh1 J
    | succ m ih =>
      intro A₀ B₀ _ _ r hr hr0 hr1
      have hAc : A₀ ≤ A₀ + 1 := by linarith
      have hcB : A₀ + 1 ≤ B₀ := by push_cast at hr; linarith
      have hsplit : ∑ j ∈ J, max 0 (min B₀ ((j : ℝ) + h) - max A₀ ((j : ℝ) - h)) =
          (∑ j ∈ J, max 0 (min (A₀ + 1) ((j : ℝ) + h) - max A₀ ((j : ℝ) - h))) +
          (∑ j ∈ J, max 0 (min B₀ ((j : ℝ) + h) - max (A₀ + 1) ((j : ℝ) - h))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => clipped_split_eq hAc hcB
      rw [hsplit]
      have h1 := unit_interval_bad_sum_le hh0 hh1 J (x := A₀)
      have h2 := ih (A₀ + 1) B₀ hcB (by push_cast at hr; linarith) r (by push_cast at hr; linarith) hr0 hr1
      push_cast; linarith
  set m : ℕ := ⌊B - A⌋.toNat
  have hBA_nn : 0 ≤ B - A := by linarith
  have hm_eq : (m : ℝ) = ((⌊B - A⌋ : ℤ) : ℝ) := by
    dsimp [m]
    have hfl_nn : 0 ≤ ⌊B - A⌋ := Int.floor_nonneg.mpr hBA_nn
    exact_mod_cast Int.toNat_of_nonneg hfl_nn
  set r : ℝ := B - A - (m : ℝ)
  have hr0 : 0 ≤ r := by dsimp [r]; rw [hm_eq]; linarith [Int.floor_le (B - A)]
  have hr1 : r ≤ 1 := by dsimp [r]; rw [hm_eq]; linarith [Int.lt_floor_add_one (B - A)]
  have hB_eq : B = A + (m : ℝ) + r := by dsimp [r]; ring
  have hbound := haux m A B hAB (by linarith) r hB_eq hr0 hr1
  have hrem_excess : min r (2 * h) ≤ 2 * h * r + 2 * h * (1 - 2 * h) := by
    rcases le_total r (2 * h) with hle | hge
    · rw [min_eq_left hle]; nlinarith
    · rw [min_eq_right hge]; nlinarith
  have hBA_eq : B - A = (m : ℝ) + r := by dsimp [r]; ring
  rw [hBA_eq]; linarith

private lemma periodic_bad_sum_le {a b : ℝ} (hab : a ≤ b) {n w : ℕ} (hn : 2 ≤ n) (hw : 0 < w)
    (J : Finset ℤ) :
    ∑ j ∈ J, max 0 (min b (((j : ℝ) + 1 / (n : ℝ)) / (w : ℝ)) -
        max a (((j : ℝ) - 1 / (n : ℝ)) / (w : ℝ))) ≤
      (2 / (n : ℝ)) * (b - a) + (2 / (n : ℝ)) * (1 - 2 / (n : ℝ)) / (w : ℝ) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh0 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hh1 : 1 / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hscaled := periodic_bad_sum_le_scaled (A := (w : ℝ) * a) (B := (w : ℝ) * b)
    (h := 1 / (n : ℝ)) (by nlinarith) hh0 hh1 J
  have hmul_eq : (w : ℝ) * ∑ j ∈ J, max 0 (min b (((j : ℝ) + 1 / (n : ℝ)) / (w : ℝ)) -
        max a (((j : ℝ) - 1 / (n : ℝ)) / (w : ℝ))) =
      ∑ j ∈ J, max 0 (min ((w : ℝ) * b) ((j : ℝ) + 1 / (n : ℝ)) -
        max ((w : ℝ) * a) ((j : ℝ) - 1 / (n : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_max_of_nonneg _ _ hw_pos.le, mul_zero, mul_sub,
      mul_min_of_nonneg _ _ hw_pos.le, mul_max_of_nonneg _ _ hw_pos.le,
      mul_div_cancel₀ _ hw_pos.ne', mul_div_cancel₀ _ hw_pos.ne']
  have hrhs_eq : (w : ℝ) * ((2 / (n : ℝ)) * (b - a) + (2 / (n : ℝ)) * (1 - 2 / (n : ℝ)) / (w : ℝ)) =
      2 * (1 / (n : ℝ)) * ((w : ℝ) * b - (w : ℝ) * a) + 2 * (1 / (n : ℝ)) * (1 - 2 * (1 / (n : ℝ))) := by
    field_simp [hw_pos.ne', hn_pos.ne']
  nlinarith

private lemma window_retained_good {n q v : ℕ} (hq : 2 ≤ q) (hn : 2 * q < n)
    (hv_pos : 0 < v) (hv_lt : v < n) (hv_ne : v ≠ q)
    {t : ℝ} (ht_lo : 1 / (q : ℝ) + 1 / (2 * (q : ℝ) * (n : ℝ)) ≤ t)
    (ht_hi : t ≤ 1 / (q : ℝ) + ((n : ℝ) - (q : ℝ)) / ((q : ℝ) * (n : ℝ) * ((n : ℝ) - 1))) :
    1 / (n : ℝ) ≤ dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  have hv_le : (v : ℝ) ≤ (n : ℝ) - 1 := by
    have : v ≤ n - 1 := by omega
    have h1 : (1 : ℕ) ≤ n := by omega
    rw [← Nat.cast_one, ← Nat.cast_sub h1]; exact_mod_cast this
  set τ : ℝ := t - 1 / (q : ℝ)
  have hτ_lo : 1 / (2 * (q : ℝ) * (n : ℝ)) ≤ τ := by dsimp [τ]; linarith
  have hτ_hi : τ ≤ ((n : ℝ) - (q : ℝ)) / ((q : ℝ) * (n : ℝ) * ((n : ℝ) - 1)) := by dsimp [τ]; linarith
  have hτ_nn : 0 ≤ τ := le_trans (by positivity) hτ_lo
  have hvτ_hi : (v : ℝ) * τ ≤ ((n : ℝ) - (q : ℝ)) / ((q : ℝ) * (n : ℝ)) := by
    calc
      (v : ℝ) * τ ≤ ((n : ℝ) - 1) * (((n : ℝ) - (q : ℝ)) / ((q : ℝ) * (n : ℝ) * ((n : ℝ) - 1))) :=
        mul_le_mul hv_le hτ_hi hτ_nn (by linarith)
      _ = ((n : ℝ) - (q : ℝ)) / ((q : ℝ) * (n : ℝ)) := by field_simp [hn1_pos.ne']
  by_cases hdiv : q ∣ v
  · obtain ⟨m, hm⟩ := hdiv
    have hm2 : 2 ≤ m := by
      rcases m with _ | _ | m'
      · simp at hm; omega
      · simp at hm; exact (hv_ne hm).elim
      · omega
    have hv_ge : 2 * (q : ℝ) ≤ (v : ℝ) := by
      have : 2 * q ≤ v := by rw [hm]; nlinarith
      exact_mod_cast this
    have htv_eq : t * (v : ℝ) = ((m : ℤ) : ℝ) + (v : ℝ) * τ := by
      have hvq : (v : ℝ) = (q : ℝ) * (m : ℝ) := by exact_mod_cast hm
      dsimp [τ]; rw [hvq]; field_simp [hq_pos.ne']; push_cast; ring
    have hvτ_lo : 1 / (n : ℝ) ≤ (v : ℝ) * τ := by
      calc
        1 / (n : ℝ) = (2 * (q : ℝ)) * (1 / (2 * (q : ℝ) * (n : ℝ))) := by field_simp [hq_pos.ne', hn_pos.ne']
        _ ≤ (v : ℝ) * τ := mul_le_mul hv_ge hτ_lo (by positivity) (by positivity)
    have hvτ_ub : (v : ℝ) * τ ≤ 1 - 1 / (n : ℝ) := by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hstep : ((n : ℝ) - (q : ℝ)) / ((q : ℝ) * (n : ℝ)) ≤ 1 - 1 / (n : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp [hn_pos.ne']
        rw [h1]
        have h2 : ((n : ℝ) - 1) / (n : ℝ) * ((q : ℝ) * (n : ℝ)) = ((n : ℝ) - 1) * (q : ℝ) := by
          field_simp [hn_pos.ne']
        rw [h2]; nlinarith
      exact le_trans hvτ_hi hstep
    exact unitAddCircle_dist_ge_of_Icc (m : ℤ) (by rw [htv_eq]; linarith) (by rw [htv_eq]; linarith)
  · set m : ℕ := v / q
    set ρ : ℕ := v % q
    have hρ_pos : 1 ≤ ρ := by
      have hne0 : v % q ≠ 0 := fun h0 => hdiv (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hρ_lt : ρ ≤ q - 1 := by
      have := Nat.mod_lt v (show 0 < q by omega)
      omega
    have hv_decomp : (v : ℝ) = (m : ℝ) * (q : ℝ) + (ρ : ℝ) := by
      have := (Nat.div_add_mod v q).symm
      have : v = m * q + ρ := by dsimp [m, ρ]; linarith
      exact_mod_cast this
    have htv_eq : t * (v : ℝ) = ((m : ℤ) : ℝ) + (ρ : ℝ) / (q : ℝ) + (v : ℝ) * τ := by
      dsimp [τ]; rw [hv_decomp]; field_simp [hq_pos.ne']; push_cast; ring
    have hlo : 1 / (n : ℝ) ≤ (ρ : ℝ) / (q : ℝ) + (v : ℝ) * τ := by
      have hρ1 : (1 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ_pos
      have hqn : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show q ≤ n by omega)
      have h1 : 1 / (n : ℝ) ≤ 1 / (q : ℝ) := one_div_le_one_div_of_le hq_pos hqn
      have h2 : 1 / (q : ℝ) ≤ (ρ : ℝ) / (q : ℝ) := div_le_div_of_nonneg_right hρ1 hq_pos.le
      have h3 : 0 ≤ (v : ℝ) * τ := mul_nonneg (by positivity) hτ_nn
      linarith
    have hhi : (ρ : ℝ) / (q : ℝ) + (v : ℝ) * τ ≤ 1 - 1 / (n : ℝ) := by
      have hρq : (ρ : ℝ) ≤ (q : ℝ) - 1 := by
        have h1 : (1 : ℕ) ≤ q := by omega
        rw [← Nat.cast_one, ← Nat.cast_sub h1]; exact_mod_cast hρ_lt
      have h1 : (ρ : ℝ) / (q : ℝ) ≤ ((q : ℝ) - 1) / (q : ℝ) := div_le_div_of_nonneg_right hρq hq_pos.le
      have hsum_eq : ((q : ℝ) - 1) / (q : ℝ) + ((n : ℝ) - (q : ℝ)) / ((q : ℝ) * (n : ℝ)) = 1 - 1 / (n : ℝ) := by
        field_simp [hq_pos.ne', hn_pos.ne']; ring
      linarith
    exact unitAddCircle_dist_ge_of_Icc (m : ℤ) (by rw [htv_eq]; linarith) (by rw [htv_eq]; linarith)

private lemma endpoint_reach {n q w : ℕ} (hq : 2 ≤ q) (hn : 2 * q < n) (hw : n ≤ w)
    (hbad : dist (((1 / (q : ℝ) + 1 / (2 * (q : ℝ) * (n : ℝ))) * (w : ℝ) : ℝ) : UnitAddCircle) 0 <
      1 / (n : ℝ)) :
    2 * (n - q) ≤ w := by
  rw [dist_zero_right, UnitAddCircle.norm_eq] at hbad
  set j : ℤ := round ((1 / (q : ℝ) + 1 / (2 * (q : ℝ) * (n : ℝ))) * (w : ℝ))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
  have h2q_lt_w : (2 * (q : ℝ)) < (w : ℝ) := by exact_mod_cast (show 2 * q < w by omega)
  have habs := abs_lt.mp hbad
  have hj_gt : (w : ℝ) / (q : ℝ) < (j : ℝ) := by
    have h1 : (1 / (q : ℝ) + 1 / (2 * (q : ℝ) * (n : ℝ))) * (w : ℝ) - 1 / (n : ℝ) < (j : ℝ) := by linarith
    have h2 : 1 / (n : ℝ) < (w : ℝ) / (2 * (q : ℝ) * (n : ℝ)) := by
      rw [div_lt_div_iff₀ hn_pos (by positivity)]; nlinarith
    have h3 : (1 / (q : ℝ) + 1 / (2 * (q : ℝ) * (n : ℝ))) * (w : ℝ) =
        (w : ℝ) / (q : ℝ) + (w : ℝ) / (2 * (q : ℝ) * (n : ℝ)) := by ring
    linarith
  have hjq_gt : (w : ℤ) < j * (q : ℤ) := by
    have hq' : (w : ℝ) < (j : ℝ) * (q : ℝ) := (div_lt_iff₀ hq_pos).mp hj_gt
    exact_mod_cast hq'
  have hjq_ge : (w : ℤ) + 1 ≤ j * (q : ℤ) := by omega
  have hjq_ge_r : (w : ℝ) + 1 ≤ (j : ℝ) * (q : ℝ) := by exact_mod_cast hjq_ge
  have hj_lt : (j : ℝ) < (w : ℝ) / (q : ℝ) + (w : ℝ) / (2 * (q : ℝ) * (n : ℝ)) + 1 / (n : ℝ) := by
    have h3 : (1 / (q : ℝ) + 1 / (2 * (q : ℝ) * (n : ℝ))) * (w : ℝ) =
        (w : ℝ) / (q : ℝ) + (w : ℝ) / (2 * (q : ℝ) * (n : ℝ)) := by ring
    linarith
  have hjq_lt : (j : ℝ) * (q : ℝ) < (w : ℝ) + (w : ℝ) / (2 * (n : ℝ)) + (q : ℝ) / (n : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hj_lt hq_pos
    have hrhs : ((w : ℝ) / (q : ℝ) + (w : ℝ) / (2 * (q : ℝ) * (n : ℝ)) + 1 / (n : ℝ)) * (q : ℝ) =
        (w : ℝ) + (w : ℝ) / (2 * (n : ℝ)) + (q : ℝ) / (n : ℝ) := by field_simp [hq_pos.ne', hn_pos.ne']
    linarith
  have h1_lt : (1 : ℝ) < (w : ℝ) / (2 * (n : ℝ)) + (q : ℝ) / (n : ℝ) := by linarith
  have h2n_lt : 2 * (n : ℝ) < (w : ℝ) + 2 * (q : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right h1_lt (show (0 : ℝ) < 2 * (n : ℝ) by positivity)
    have hrhs : ((w : ℝ) / (2 * (n : ℝ)) + (q : ℝ) / (n : ℝ)) * (2 * (n : ℝ)) =
        (w : ℝ) + 2 * (q : ℝ) := by field_simp [hn_pos.ne']
    linarith
  have hnat : 2 * n < w + 2 * q := by exact_mod_cast h2n_lt
  omega

private lemma small_deletion_arith_contra {n d q : ℕ} (hd1 : 1 ≤ d) (hq : 2 ≤ q) (h5dq : 5 * d * q ≤ n)
    (hnec : (((n : ℝ) - 2 * (q : ℝ) + 1) / (2 * (q : ℝ) * (n : ℝ) * ((n : ℝ) - 1))) *
        (1 - 2 * (d : ℝ) / (n : ℝ)) ≤
      (2 / (n : ℝ)) * (1 - 2 / (n : ℝ)) * (((d - 1 : ℕ) : ℝ) / (n : ℝ) + 1 / (2 * ((n : ℝ) - (q : ℝ))))) :
    False := by
  have hn_ge10 : 10 ≤ n := by nlinarith
  have hn_gt_2q : 2 * q < n := by nlinarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge10
    linarith
  have hnq_pos : (0 : ℝ) < (n : ℝ) - (q : ℝ) := by
    have : (q : ℝ) < (n : ℝ) := by exact_mod_cast (show q < n by omega)
    linarith
  have h5dqr : 5 * (d : ℝ) * (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast h5dq
  have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hratio_gt : 1 - 2 * (q : ℝ) / (n : ℝ) < ((n : ℝ) - 2 * (q : ℝ) + 1) / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ hn1_pos]
    have h1 : (1 - 2 * (q : ℝ) / (n : ℝ)) * ((n : ℝ) - 1) =
        (n : ℝ) - 2 * (q : ℝ) - 1 + 2 * (q : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne']; ring
    rw [h1]
    have h2 : 2 * (q : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hn_gt_2q)
    linarith
  have h2qn_pos : (0 : ℝ) < 2 * (q : ℝ) * (n : ℝ) := by positivity
  have hnec' : ((n : ℝ) - 2 * (q : ℝ) + 1) / ((n : ℝ) - 1) * (1 - 2 * (d : ℝ) / (n : ℝ)) ≤
      (4 * (q : ℝ) / (n : ℝ)) * (1 - 2 / (n : ℝ)) *
        (((d - 1 : ℕ) : ℝ) + (n : ℝ) / (2 * ((n : ℝ) - (q : ℝ)))) := by
    have hmul := mul_le_mul_of_nonneg_left hnec h2qn_pos.le
    have hlhs : 2 * (q : ℝ) * (n : ℝ) *
        ((((n : ℝ) - 2 * (q : ℝ) + 1) / (2 * (q : ℝ) * (n : ℝ) * ((n : ℝ) - 1))) *
          (1 - 2 * (d : ℝ) / (n : ℝ))) =
        ((n : ℝ) - 2 * (q : ℝ) + 1) / ((n : ℝ) - 1) * (1 - 2 * (d : ℝ) / (n : ℝ)) := by
      field_simp [hq_pos.ne', hn_pos.ne', hn1_pos.ne']
    have hrhs : 2 * (q : ℝ) * (n : ℝ) * ((2 / (n : ℝ)) * (1 - 2 / (n : ℝ)) *
        (((d - 1 : ℕ) : ℝ) / (n : ℝ) + 1 / (2 * ((n : ℝ) - (q : ℝ))))) =
        (4 * (q : ℝ) / (n : ℝ)) * (1 - 2 / (n : ℝ)) *
        (((d - 1 : ℕ) : ℝ) + (n : ℝ) / (2 * ((n : ℝ) - (q : ℝ)))) := by
      field_simp [hq_pos.ne', hn_pos.ne', hnq_pos.ne']; ring
    linarith
  by_cases hd_eq1 : d = 1
  · subst hd_eq1
    simp only [Nat.cast_one, mul_one, Nat.sub_self, Nat.cast_zero, zero_add] at hnec' h5dqr
    have h12n_pos : 0 < 1 - 2 / (n : ℝ) := by
      have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (show 2 < n by omega)
      rw [sub_pos, div_lt_one hn_pos]; exact this
    have hcancel : ((n : ℝ) - 2 * (q : ℝ) + 1) / ((n : ℝ) - 1) ≤
        (4 * (q : ℝ) / (n : ℝ)) * ((n : ℝ) / (2 * ((n : ℝ) - (q : ℝ)))) := by
      have : ((n : ℝ) - 2 * (q : ℝ) + 1) / ((n : ℝ) - 1) * (1 - 2 / (n : ℝ)) ≤
          ((4 * (q : ℝ) / (n : ℝ)) * ((n : ℝ) / (2 * ((n : ℝ) - (q : ℝ))))) * (1 - 2 / (n : ℝ)) := by
        linarith
      exact le_of_mul_le_mul_right this h12n_pos
    have hrhs_simp : (4 * (q : ℝ) / (n : ℝ)) * ((n : ℝ) / (2 * ((n : ℝ) - (q : ℝ)))) =
        2 * (q : ℝ) / ((n : ℝ) - (q : ℝ)) := by field_simp [hn_pos.ne', hnq_pos.ne']; ring
    have hrhs_le : 2 * (q : ℝ) / ((n : ℝ) - (q : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hnq_pos (by norm_num)]; linarith
    have hlhs_gt : 3 / 5 < ((n : ℝ) - 2 * (q : ℝ) + 1) / ((n : ℝ) - 1) := by
      have : 2 * (q : ℝ) / (n : ℝ) ≤ 2 / 5 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
      linarith
    linarith
  · have hd2 : 2 ≤ d := by omega
    have hd2r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hd1, Nat.cast_one]
    rw [hdm1] at hnec'
    have h2dn_le : 2 * (d : ℝ) / (n : ℝ) ≤ 2 / (5 * (q : ℝ)) := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]; nlinarith
    have h2qn_le : 2 * (q : ℝ) / (n : ℝ) ≤ 2 / (5 * (d : ℝ)) := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]; nlinarith
    have h25q_le : 2 / (5 * (q : ℝ)) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h12dn_pos : 0 < 1 - 2 * (d : ℝ) / (n : ℝ) := by linarith
    have hlhs_gt : 4 / 5 - 8 / (25 * (d : ℝ)) <
        ((n : ℝ) - 2 * (q : ℝ) + 1) / ((n : ℝ) - 1) * (1 - 2 * (d : ℝ) / (n : ℝ)) := by
      have h1 : (1 - 2 * (q : ℝ) / (n : ℝ)) * (1 - 2 * (d : ℝ) / (n : ℝ)) <
          ((n : ℝ) - 2 * (q : ℝ) + 1) / ((n : ℝ) - 1) * (1 - 2 * (d : ℝ) / (n : ℝ)) :=
        mul_lt_mul_of_pos_right hratio_gt h12dn_pos
      have h2a : 0 ≤ 1 - 2 / (5 * (d : ℝ)) := by
        have : 2 / (5 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      have h2 : (1 - 2 / (5 * (d : ℝ))) * (4 / 5) ≤
          (1 - 2 * (q : ℝ) / (n : ℝ)) * (1 - 2 * (d : ℝ) / (n : ℝ)) :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
      have h3 : (1 - 2 / (5 * (d : ℝ))) * (4 / 5) = 4 / 5 - 8 / (25 * (d : ℝ)) := by
        field_simp [hd_pos.ne']; ring
      linarith
    have hrhs_le : (4 * (q : ℝ) / (n : ℝ)) * (1 - 2 / (n : ℝ)) *
        ((d : ℝ) - 1 + (n : ℝ) / (2 * ((n : ℝ) - (q : ℝ)))) ≤ 4 / 5 - 16 / (45 * (d : ℝ)) := by
      have hfac_le : (4 * (q : ℝ) / (n : ℝ)) * (1 - 2 / (n : ℝ)) ≤ 4 / (5 * (d : ℝ)) := by
        have h1 : 4 * (q : ℝ) / (n : ℝ) ≤ 4 / (5 * (d : ℝ)) := by
          rw [div_le_div_iff₀ hn_pos (by positivity)]; nlinarith
        have h2 : 1 - 2 / (n : ℝ) ≤ 1 := by
          have : 0 < 2 / (n : ℝ) := by positivity
          linarith
        have h3 : 0 ≤ 4 * (q : ℝ) / (n : ℝ) := by positivity
        nlinarith
      have hfrac_le : (n : ℝ) / (2 * ((n : ℝ) - (q : ℝ))) ≤ 5 / 9 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h10q : 10 * (q : ℝ) ≤ (n : ℝ) := by nlinarith
        linarith
      have hinner_nn : 0 ≤ (d : ℝ) - 1 + (n : ℝ) / (2 * ((n : ℝ) - (q : ℝ))) := by
        have : 0 ≤ (n : ℝ) / (2 * ((n : ℝ) - (q : ℝ))) := by positivity
        linarith
      have h1 : (4 * (q : ℝ) / (n : ℝ)) * (1 - 2 / (n : ℝ)) *
          ((d : ℝ) - 1 + (n : ℝ) / (2 * ((n : ℝ) - (q : ℝ)))) ≤
          (4 / (5 * (d : ℝ))) * ((d : ℝ) - 1 + 5 / 9) := by
        calc
          _ ≤ (4 / (5 * (d : ℝ))) * ((d : ℝ) - 1 + (n : ℝ) / (2 * ((n : ℝ) - (q : ℝ)))) :=
            mul_le_mul_of_nonneg_right hfac_le hinner_nn
          _ ≤ (4 / (5 * (d : ℝ))) * ((d : ℝ) - 1 + 5 / 9) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (4 / (5 * (d : ℝ))) * ((d : ℝ) - 1 + 5 / 9) = 4 / 5 - 16 / (45 * (d : ℝ)) := by
        field_simp [hd_pos.ne']; ring
      linarith
    have h8_lt_16 : 8 / (25 * (d : ℝ)) < 16 / (45 * (d : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith

private lemma multi_entry_small_deletion_lonely {k : ℕ} (hk : 10 ≤ k) (w : Fin k → ℕ)
    (hw : ∀ i, 0 < w i) (_hmono : StrictMono w)
    (q : ℕ) (hq : 2 ≤ q) (hmissing : ∀ i : Fin k, w i ≠ q)
    (hle : 5 * (Finset.univ.filter (fun i : Fin k => k + 1 ≤ w i)).card * q ≤ k + 1) :
    ∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  classical
  set n : ℕ := k + 1
  set Wset : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => n ≤ w i)
  set d : ℕ := Wset.card
  have hn_ge11 : 11 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  by_cases hd0 : d = 0
  · refine ⟨1 / (n : ℝ), by positivity, fun i => ?_⟩
    have hlt_n : w i < n := by
      by_contra hge
      have hmem : i ∈ Wset := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
      have hpos : 0 < d := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    have hwi_lo : 1 / (n : ℝ) ≤ (1 / (n : ℝ)) * (w i : ℝ) := by
      have h1 : (1 : ℝ) ≤ (w i : ℝ) := by exact_mod_cast hw i
      have hnn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      nlinarith
    have hwi_hi : (1 / (n : ℝ)) * (w i : ℝ) ≤ 1 - 1 / (n : ℝ) := by
      have h1 : (w i : ℝ) ≤ (n : ℝ) - 1 := by
        have hle1 : w i ≤ n - 1 := by omega
        have hn1 : 1 ≤ n := by omega
        rw [← Nat.cast_one, ← Nat.cast_sub hn1]; exact_mod_cast hle1
      have h2 : (1 / (n : ℝ)) * ((n : ℝ) - 1) = 1 - 1 / (n : ℝ) := by field_simp [hn_pos.ne']
      have hnn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      nlinarith
    exact unitAddCircle_dist_ge_of_Icc 0 (by simpa using hwi_lo) (by simpa using hwi_hi)
  have hd1 : 1 ≤ d := by omega
  have h5dq : 5 * d * q ≤ n := hle
  have hn_gt_2q : 2 * q < n := by nlinarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge11
    linarith
  set a : ℝ := 1 / (q : ℝ) + 1 / (2 * (q : ℝ) * (n : ℝ))
  set b : ℝ := 1 / (q : ℝ) + ((n : ℝ) - (q : ℝ)) / ((q : ℝ) * (n : ℝ) * ((n : ℝ) - 1))
  have hL_eq : b - a = ((n : ℝ) - 2 * (q : ℝ) + 1) / (2 * (q : ℝ) * (n : ℝ) * ((n : ℝ) - 1)) := by
    dsimp [a, b]; field_simp [hq_pos.ne', hn_pos.ne', hn1_pos.ne']; ring
  have hab : a ≤ b := by
    have hnum_pos : (0 : ℝ) < (n : ℝ) - 2 * (q : ℝ) + 1 := by
      have : (2 * q : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt_2q
      linarith
    have hL_pos : 0 < b - a := by rw [hL_eq]; positivity
    linarith
  have ha_pos : 0 ≤ a := by dsimp [a]; positivity
  by_contra hno
  have hcov_W : ∀ t ∈ Set.Icc a b, ∃ i ∈ Wset,
      dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 < 1 / (n : ℝ) := by
    intro t ht
    have hfail : ∃ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 < 1 / (n : ℝ) := by
      by_contra hall; push Not at hall
      exact hno ⟨t, le_trans ha_pos ht.1, hall⟩
    obtain ⟨i, hi⟩ := hfail
    have hiW : i ∈ Wset := by
      by_contra hnot
      have hlt : w i < n := by
        by_contra hge; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩)
      have hgood := window_retained_good hq hn_gt_2q (hw i) hlt (hmissing i) ht.1 ht.2
      linarith
    exact ⟨i, hiW, hi⟩
  obtain ⟨i₀, hi₀W, hi₀_bad⟩ := hcov_W a ⟨le_rfl, hab⟩
  have hwi₀_ge_n : n ≤ w i₀ := (Finset.mem_filter.mp hi₀W).2
  have hwi₀_reach : 2 * (n - q) ≤ w i₀ := endpoint_reach hq hn_gt_2q hwi₀_ge_n hi₀_bad
  let Jof : Fin k → Finset ℤ := fun i =>
    Finset.Icc (⌊(w i : ℝ) * a - 1 / (n : ℝ)⌋) (⌈(w i : ℝ) * b + 1 / (n : ℝ)⌉)
  let ivOf : Fin k → ℤ → ℝ × ℝ := fun i j =>
    (((j : ℝ) - 1 / (n : ℝ)) / (w i : ℝ), ((j : ℝ) + 1 / (n : ℝ)) / (w i : ℝ))
  let ivList : Fin k → List (ℝ × ℝ) := fun i => (Jof i).toList.map (ivOf i)
  let Lall : List (ℝ × ℝ) := Wset.toList.flatMap ivList
  have hcov_L : ∀ t ∈ Set.Icc a b, ∃ iv ∈ Lall, iv.1 < t ∧ t < iv.2 := by
    intro t ht
    obtain ⟨i, hiW, hbad⟩ := hcov_W t ht
    rw [dist_zero_right, UnitAddCircle.norm_eq] at hbad
    set j : ℤ := round (t * (w i : ℝ))
    have hwi_pos : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hw i
    have habs := abs_lt.mp hbad
    have h1 : ((j : ℝ) - 1 / (n : ℝ)) / (w i : ℝ) < t := by
      rw [div_lt_iff₀ hwi_pos]; linarith
    have h2 : t < ((j : ℝ) + 1 / (n : ℝ)) / (w i : ℝ) := by
      rw [lt_div_iff₀ hwi_pos]; linarith
    have hj_lo : ⌊(w i : ℝ) * a - 1 / (n : ℝ)⌋ ≤ j := by
      have : (w i : ℝ) * a - 1 / (n : ℝ) < (j : ℝ) := by nlinarith [ht.1]
      have hfl : (⌊(w i : ℝ) * a - 1 / (n : ℝ)⌋ : ℝ) < (j : ℝ) :=
        lt_of_le_of_lt (Int.floor_le _) this
      have : ⌊(w i : ℝ) * a - 1 / (n : ℝ)⌋ < j := by exact_mod_cast hfl
      omega
    have hj_hi : j ≤ ⌈(w i : ℝ) * b + 1 / (n : ℝ)⌉ := by
      have : (j : ℝ) < (w i : ℝ) * b + 1 / (n : ℝ) := by nlinarith [ht.2]
      have hce : (j : ℝ) < (⌈(w i : ℝ) * b + 1 / (n : ℝ)⌉ : ℝ) :=
        lt_of_lt_of_le this (Int.le_ceil _)
      have : j < ⌈(w i : ℝ) * b + 1 / (n : ℝ)⌉ := by exact_mod_cast hce
      omega
    have hj_mem : j ∈ Jof i := Finset.mem_Icc.mpr ⟨hj_lo, hj_hi⟩
    refine ⟨ivOf i j, ?_, h1, h2⟩
    dsimp [Lall, ivList]
    exact List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr hiW,
      List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj_mem, rfl⟩⟩
  have hlen_le := closed_Icc_covered_length_le Lall.length Lall le_rfl a b hab hcov_L
  have hsum_Lall : (Lall.map (fun iv => max 0 (min b iv.2 - max a iv.1))).sum =
      ∑ i ∈ Wset, ∑ j ∈ Jof i, max 0 (min b (((j : ℝ) + 1 / (n : ℝ)) / (w i : ℝ)) -
        max a (((j : ℝ) - 1 / (n : ℝ)) / (w i : ℝ))) := by
    let f : ℝ × ℝ → ℝ := fun iv => max 0 (min b iv.2 - max a iv.1)
    have hflat : ∀ (l : List (Fin k)),
        ((l.flatMap ivList).map f).sum = (l.map (fun i => ((ivList i).map f).sum)).sum := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    dsimp [Lall]
    rw [hflat Wset.toList]
    have hinner : ∀ i : Fin k, ((ivList i).map f).sum = ∑ j ∈ Jof i, f (ivOf i j) := fun i => by
      dsimp [ivList]
      rw [List.map_map]
      change ((Jof i).toList.map (f ∘ ivOf i)).sum = ((Jof i).val.map (fun j => f (ivOf i j))).sum
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    simp_rw [hinner]
    change (Wset.toList.map (fun i => ∑ j ∈ Jof i, f (ivOf i j))).sum =
      (Wset.val.map (fun i => ∑ j ∈ Jof i, f (ivOf i j))).sum
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rw [hsum_Lall] at hlen_le
  have hper_ub : ∑ i ∈ Wset, ∑ j ∈ Jof i, max 0 (min b (((j : ℝ) + 1 / (n : ℝ)) / (w i : ℝ)) -
        max a (((j : ℝ) - 1 / (n : ℝ)) / (w i : ℝ))) ≤
      ∑ i ∈ Wset, ((2 / (n : ℝ)) * (b - a) + (2 / (n : ℝ)) * (1 - 2 / (n : ℝ)) / (w i : ℝ)) :=
    Finset.sum_le_sum fun i _ => periodic_bad_sum_le hab (by omega : 2 ≤ n) (hw i) (Jof i)
  have hinv_sum : ∑ i ∈ Wset, (1 / (w i : ℝ)) ≤
      ((d - 1 : ℕ) : ℝ) / (n : ℝ) + 1 / (2 * ((n : ℝ) - (q : ℝ))) := by
    rw [← Finset.add_sum_erase Wset (fun i => 1 / (w i : ℝ)) hi₀W]
    have h0 : 1 / (w i₀ : ℝ) ≤ 1 / (2 * ((n : ℝ) - (q : ℝ))) := by
      have hpos : (0 : ℝ) < 2 * ((n : ℝ) - (q : ℝ)) := by
        have : (q : ℝ) < (n : ℝ) := by exact_mod_cast (show q < n by omega)
        linarith
      have hle' : 2 * ((n : ℝ) - (q : ℝ)) ≤ (w i₀ : ℝ) := by
        have hqle : q ≤ n := by omega
        have hcast : ((2 * (n - q) : ℕ) : ℝ) = 2 * ((n : ℝ) - (q : ℝ)) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hqle]
        rw [← hcast]; exact_mod_cast hwi₀_reach
      exact one_div_le_one_div_of_le hpos hle'
    have hrest : ∑ i ∈ Wset.erase i₀, (1 / (w i : ℝ)) ≤ ((d - 1 : ℕ) : ℝ) / (n : ℝ) := by
      calc
        ∑ i ∈ Wset.erase i₀, (1 / (w i : ℝ))
          ≤ ∑ _ ∈ Wset.erase i₀, (1 / (n : ℝ)) := Finset.sum_le_sum fun i hi => by
            have hni : n ≤ w i := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
            exact one_div_le_one_div_of_le hn_pos (by exact_mod_cast hni)
        _ = ((Wset.erase i₀).card : ℝ) * (1 / (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((d - 1 : ℕ) : ℝ) / (n : ℝ) := by
            rw [Finset.card_erase_of_mem hi₀W]; ring
    linarith
  have hnec : (b - a) * (1 - 2 * (d : ℝ) / (n : ℝ)) ≤
      (2 / (n : ℝ)) * (1 - 2 / (n : ℝ)) * (((d - 1 : ℕ) : ℝ) / (n : ℝ) + 1 / (2 * ((n : ℝ) - (q : ℝ)))) := by
    have hsum_rhs : ∑ i ∈ Wset, ((2 / (n : ℝ)) * (b - a) + (2 / (n : ℝ)) * (1 - 2 / (n : ℝ)) / (w i : ℝ)) =
        (d : ℝ) * ((2 / (n : ℝ)) * (b - a)) +
        (2 / (n : ℝ)) * (1 - 2 / (n : ℝ)) * ∑ i ∈ Wset, (1 / (w i : ℝ)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    have hcoeff_nn : 0 ≤ (2 / (n : ℝ)) * (1 - 2 / (n : ℝ)) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      have h1 : 2 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr this
      exact mul_nonneg (by positivity) (by linarith)
    have h1 : b - a ≤ (d : ℝ) * ((2 / (n : ℝ)) * (b - a)) +
        (2 / (n : ℝ)) * (1 - 2 / (n : ℝ)) * (((d - 1 : ℕ) : ℝ) / (n : ℝ) + 1 / (2 * ((n : ℝ) - (q : ℝ)))) := by
      have hmul := mul_le_mul_of_nonneg_left hinv_sum hcoeff_nn
      linarith
    have hlhs_eq : (b - a) * (1 - 2 * (d : ℝ) / (n : ℝ)) = (b - a) - (d : ℝ) * ((2 / (n : ℝ)) * (b - a)) := by ring
    linarith
  rw [hL_eq] at hnec
  exact small_deletion_arith_contra hd1 hq h5dq hnec

end

end ReductionProofs

theorem main : H1 → H2 → H3 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1.H3 := by
  intro hH1 hH2 hH3 k hk hnotp w hw hmono hgcd herase hdiv hp_small hp_med hgap hsum
  by_contra hno
  have hsd : ∀ q : ℕ, 2 ≤ q → (∀ i, w i ≠ q) →
      k + 1 < 5 * (Finset.univ.filter (fun i => k + 1 ≤ w i)).card * q := fun q hq hmiss => by
    by_contra hle
    exact hno (multi_entry_small_deletion_lonely hk w hw hmono q hq hmiss (by omega))
  have hk_cases : k = 11 ∨ (13 ≤ k ∧ k ≤ 15) ∨ 17 ≤ k := by
    have h10 : k ≠ 10 := by rintro rfl; exact hnotp (by norm_num)
    have h12 : k ≠ 12 := by rintro rfl; exact hnotp (by norm_num)
    have h16 : k ≠ 16 := by rintro rfl; exact hnotp (by norm_num)
    omega
  rcases hk_cases with rfl | ⟨hk13, hk15⟩ | hk17
  · exact hno (hH1 w hw hmono hgcd herase hdiv hp_small hp_med hgap hsum
      (exists_odd_signed_relation hk w hno)
      (fun hsf => exists_indep_odd_relations_schur_free hk (by omega) (by omega) w hw hmono hsf hno
        schur_W_bound_r2_k11)
      hsd)
  · exact hno (hH2 k hk13 hk15 w hw hmono hgcd herase hdiv hp_small hp_med hgap hsum
      (exists_three_indep_odd_relations hk13 w hw hno)
      (fun hsf => exists_indep_odd_relations_schur_free hk (by omega) (by omega) w hw hmono hsf hno
        (schur_W_bound_r3_k13 hk13))
      hsd)
  · exact hno (hH3 k hk17 hnotp w hw hmono hgcd herase hdiv hp_small hp_med hgap hsum
      (exists_three_indep_odd_relations (by omega) w hw hno)
      (fun hsf => exists_indep_odd_relations_schur_free hk (by omega) (by omega) w hw hmono hsf hno
        (schur_W_bound_r4_k17 hk17))
      hsd)

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H3_R1
