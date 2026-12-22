import OMAStatements.S_mo_41918
import Mathlib.Tactic

namespace OMA.S_mo_41918

/-! ### Basic helpers for `ValuedFieldNorm` and `finSum` -/

private lemma val_neg_one {K : Type} [Field K] (N : ValuedFieldNorm K) :
    N.val (-1) = 1 := by
  have hsq : N.val (-1) * N.val (-1) = 1 := by
    rw [← N.val_mul]
    simp [N.val_one]
  have hnn : 0 ≤ N.val (-1) := N.val_nonneg (-1)
  nlinarith

private lemma val_neg {K : Type} [Field K] (N : ValuedFieldNorm K) (a : K) :
    N.val (-a) = N.val a := by
  have : -a = (-1) * a := by ring
  rw [this, N.val_mul, val_neg_one, one_mul]

private lemma val_pos_of_ne_zero {K : Type} [Field K] (N : ValuedFieldNorm K)
    {a : K} (ha : a ≠ 0) : 0 < N.val a := by
  have h : N.val a * N.val a⁻¹ = 1 := by
    rw [← N.val_mul, mul_inv_cancel₀ ha, N.val_one]
  have hne : N.val a ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; norm_num at h
  exact lt_of_le_of_ne (N.val_nonneg a) hne.symm

private lemma finSum_congr {α : Type} [Zero α] [Add α] {h₁ h₂ : ℕ → α} {n : ℕ}
    (h : ∀ k < n, h₁ k = h₂ k) : finSum h₁ n = finSum h₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private lemma finSum_eq_zero {α : Type} [AddCommMonoid α] {h : ℕ → α} {n : ℕ}
    (hz : ∀ k < n, h k = 0) : finSum h n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun k hk => hz k (Nat.lt_succ_of_lt hk)), hz n (Nat.lt_succ_self n), add_zero]

private lemma finSum_val_le {K : Type} [Field K] (N : ValuedFieldNorm K)
    (h : ℕ → K) (n : ℕ) :
    N.val (finSum h n) ≤ finSum (fun k => N.val (h k)) n := by
  induction n with
  | zero => simp [finSum, N.val_zero]
  | succ n ih =>
    simp only [finSum]
    exact le_trans (N.val_add_le _ _) (add_le_add ih (le_refl _))

private lemma finSum_le {h₁ h₂ : ℕ → ℚ} {n : ℕ}
    (h : ∀ k < n, h₁ k ≤ h₂ k) : finSum h₁ n ≤ finSum h₂ n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    simp only [finSum]
    exact add_le_add (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

private lemma finSum_const (c : ℚ) (n : ℕ) :
    finSum (fun _ => c) n = (n : ℚ) * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Nat.cast_succ]
    ring

private lemma finSum_mul_left (c : ℚ) (h : ℕ → ℚ) (n : ℕ) :
    finSum (fun k => c * h k) n = c * finSum h n := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    ring

private lemma finSum_add (h₁ h₂ : ℕ → ℚ) (n : ℕ) :
    finSum (fun k => h₁ k + h₂ k) n = finSum h₁ n + finSum h₂ n := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    ring

private lemma finSum_succ_shift {α : Type} [AddCommMonoid α] (h : ℕ → α) (n : ℕ) :
    finSum h (n + 1) = h 0 + finSum (fun k => h (k + 1)) n := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum] at ih ⊢
    rw [ih, add_assoc]

private lemma finSum_val_ultra {K : Type} [Field K] (N : ValuedFieldNorm K)
    (hU : ∀ a b : K, N.val (a + b) ≤ max (N.val a) (N.val b))
    {B : ℚ} (hB : 0 ≤ B) {h : ℕ → K} {n : ℕ}
    (hb : ∀ k < n, N.val (h k) ≤ B) :
    N.val (finSum h n) ≤ B := by
  induction n with
  | zero => simpa [finSum, N.val_zero] using hB
  | succ n ih =>
    simp only [finSum]
    exact le_trans (hU _ _) (max_le (ih (fun k hk => hb k (Nat.lt_succ_of_lt hk)))
      (hb n (Nat.lt_succ_self n)))

/-! ### Part 1: Closure of analytic series under addition and Cauchy product -/

private lemma nat_add_one_le_two_pow (n : ℕ) : (n + 1 : ℚ) ≤ (2 : ℚ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ n := one_le_pow₀ (by norm_num)
    push_cast at ih ⊢
    linarith

private lemma part1 {K : Type} [Field K] (N : ValuedFieldNorm K) (f g : FPS K)
    (hf : IsAnalytic N f) (hg : IsAnalytic N g) :
    IsAnalytic N (fpsAdd f g) ∧ IsAnalytic N (fpsMul f g) := by
  rcases hf with ⟨C₁, R₁, hC₁, hR₁, hf⟩
  rcases hg with ⟨C₂, R₂, hC₂, hR₂, hg⟩
  let R : ℚ := max R₁ R₂
  have hR_nn : 0 ≤ R := le_trans hR₁ (le_max_left R₁ R₂)
  have hR₁_le : R₁ ≤ R := le_max_left R₁ R₂
  have hR₂_le : R₂ ≤ R := le_max_right R₁ R₂
  constructor
  · refine ⟨C₁ + C₂, R, add_nonneg hC₁ hC₂, hR_nn, fun n => ?_⟩
    have h1 : N.val (f n) ≤ C₁ * R ^ n :=
      le_trans (hf n) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₁ hR₁_le n) hC₁)
    have h2 : N.val (g n) ≤ C₂ * R ^ n :=
      le_trans (hg n) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₂ hR₂_le n) hC₂)
    calc
      N.val (fpsAdd f g n) ≤ N.val (f n) + N.val (g n) := N.val_add_le _ _
      _ ≤ C₁ * R ^ n + C₂ * R ^ n := add_le_add h1 h2
      _ = (C₁ + C₂) * R ^ n := by ring
  · refine ⟨C₁ * C₂, 2 * R, mul_nonneg hC₁ hC₂, by linarith, fun n => ?_⟩
    have hterm : ∀ i < n + 1, N.val (f i * g (n - i)) ≤ C₁ * C₂ * R ^ n := by
      intro i hi
      have h1 : N.val (f i) ≤ C₁ * R ^ i :=
        le_trans (hf i) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₁ hR₁_le i) hC₁)
      have h2 : N.val (g (n - i)) ≤ C₂ * R ^ (n - i) :=
        le_trans (hg (n - i)) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₂ hR₂_le (n - i)) hC₂)
      rw [N.val_mul]
      calc
        N.val (f i) * N.val (g (n - i))
            ≤ (C₁ * R ^ i) * (C₂ * R ^ (n - i)) :=
              mul_le_mul h1 h2 (N.val_nonneg _) (mul_nonneg hC₁ (pow_nonneg hR_nn _))
        _ = C₁ * C₂ * (R ^ i * R ^ (n - i)) := by ring
        _ = C₁ * C₂ * R ^ (i + (n - i)) := by rw [← pow_add]
        _ = C₁ * C₂ * R ^ n := by congr 2; omega
    calc
      N.val (fpsMul f g n)
          ≤ finSum (fun i => N.val (f i * g (n - i))) (n + 1) := finSum_val_le N _ _
      _ ≤ finSum (fun _ => C₁ * C₂ * R ^ n) (n + 1) := finSum_le hterm
      _ = ((n + 1 : ℕ) : ℚ) * (C₁ * C₂ * R ^ n) := finSum_const _ _
      _ = (n + 1 : ℚ) * (C₁ * C₂ * R ^ n) := by push_cast; rfl
      _ ≤ (2 : ℚ) ^ n * (C₁ * C₂ * R ^ n) :=
            mul_le_mul_of_nonneg_right (nat_add_one_le_two_pow n)
              (mul_nonneg (mul_nonneg hC₁ hC₂) (pow_nonneg hR_nn _))
      _ = C₁ * C₂ * (2 * R) ^ n := by rw [mul_pow]; ring

/-! ### Helpers for `fpsPow` and `evalFPS2` -/

private lemma fpsPow_one {K : Type} [CommRing K] (y : FPS K) (n : ℕ) :
    fpsPow y 1 n = y n := by
  change finSum (fun i => fpsOne i * y (n - i)) (n + 1) = y n
  rw [finSum_succ_shift]
  have hzero : finSum (fun k => fpsOne (k + 1) * y (n - (k + 1))) n = 0 :=
    finSum_eq_zero (fun k _ => by simp [fpsOne])
  rw [hzero, add_zero]
  simp [fpsOne]

private lemma fpsPow_eq_zero_of_lt {K : Type} [CommRing K] {y : FPS K} (hy0 : y 0 = 0)
    (j : ℕ) : ∀ k < j, fpsPow y j k = 0 := by
  induction j with
  | zero => intro k hk; omega
  | succ j ih =>
    intro k hk
    change finSum (fun i => fpsPow y j i * y (k - i)) (k + 1) = 0
    refine finSum_eq_zero (fun i hi => ?_)
    by_cases hij : i < j
    · rw [ih i hij, zero_mul]
    · have hik : k - i = 0 := by omega
      rw [hik, hy0, mul_zero]

private lemma fpsPow_congr_lt {K : Type} [CommRing K] {y₁ y₂ : FPS K} {m : ℕ}
    (h : ∀ k < m, y₁ k = y₂ k) (j : ℕ) :
    ∀ k < m, fpsPow y₁ j k = fpsPow y₂ j k := by
  induction j with
  | zero => intro k _; rfl
  | succ j ih =>
    intro k hk
    change finSum (fun i => fpsPow y₁ j i * y₁ (k - i)) (k + 1) =
      finSum (fun i => fpsPow y₂ j i * y₂ (k - i)) (k + 1)
    refine finSum_congr (fun i hi => ?_)
    rw [ih i (by omega), h (k - i) (by omega)]

private lemma fpsPow_congr_ge_two {K : Type} [CommRing K] {y₁ y₂ : FPS K}
    (hy₁ : y₁ 0 = 0) (hy₂ : y₂ 0 = 0) {n : ℕ} (h : ∀ k < n, y₁ k = y₂ k)
    {j : ℕ} (hj : 2 ≤ j) :
    fpsPow y₁ j n = fpsPow y₂ j n := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  change finSum (fun i => fpsPow y₁ j' i * y₁ (n - i)) (n + 1) =
    finSum (fun i => fpsPow y₂ j' i * y₂ (n - i)) (n + 1)
  refine finSum_congr (fun i hi => ?_)
  by_cases hi0 : i = 0
  · subst hi0
    rw [fpsPow_eq_zero_of_lt hy₁ j' 0 (by omega), fpsPow_eq_zero_of_lt hy₂ j' 0 (by omega),
      zero_mul, zero_mul]
  · by_cases hin : i = n
    · subst hin
      simp [hy₁, hy₂]
    · rw [fpsPow_congr_lt h j' i (by omega), h (n - i) (by omega)]

/-- The portion of `evalFPS2 F y n` (for `n ≥ 1`) other than `F 0 1 * y n`. -/
private def evalRest {K : Type} [Zero K] [One K] [Add K] [Mul K]
    (F : FPS2 K) (y : FPS K) (n : ℕ) : K :=
  finSum (fun j => F 0 (j + 2) * fpsPow y (j + 2) n) (n - 1) +
  finSum (fun i => finSum (fun j => F (i + 1) j * fpsPow y j (n - (i + 1))) (n - (i + 1) + 1)) n

private lemma evalFPS2_zero {K : Type} [CommRing K] (F : FPS2 K) (y : FPS K) :
    evalFPS2 F y 0 = F 0 0 := by
  simp [evalFPS2, finSum, fpsPow, fpsOne]

private lemma evalFPS2_succ {K : Type} [CommRing K] (F : FPS2 K) (y : FPS K) (n : ℕ) :
    evalFPS2 F y (n + 1) = F 0 1 * y (n + 1) + evalRest F y (n + 1) := by
  unfold evalFPS2 evalRest
  rw [finSum_succ_shift]
  have hi0 : finSum (fun j => F 0 j * fpsPow y j (n + 1 - 0)) (n + 1 - 0 + 1) =
      F 0 1 * y (n + 1) + finSum (fun j => F 0 (j + 2) * fpsPow y (j + 2) (n + 1)) n := by
    simp only [Nat.sub_zero]
    rw [finSum_succ_shift, finSum_succ_shift]
    have h0 : fpsPow y 0 (n + 1) = 0 := by simp [fpsPow, fpsOne]
    rw [h0, mul_zero, zero_add, fpsPow_one]
  rw [hi0]
  simp only [Nat.add_sub_cancel, add_assoc]

private lemma evalRest_congr {K : Type} [CommRing K] (F : FPS2 K) {y₁ y₂ : FPS K}
    (hy₁ : y₁ 0 = 0) (hy₂ : y₂ 0 = 0) {n : ℕ} (h : ∀ k < n, y₁ k = y₂ k) :
    evalRest F y₁ n = evalRest F y₂ n := by
  unfold evalRest
  congr 1
  · refine finSum_congr (fun j _ => ?_)
    rw [fpsPow_congr_ge_two hy₁ hy₂ h (by omega)]
  · refine finSum_congr (fun i hi => ?_)
    refine finSum_congr (fun j _ => ?_)
    rw [fpsPow_congr_lt h j (n - (i + 1)) (by omega)]

/-! ### Part 2: Formal existence, uniqueness, and congruence mod `x^c` -/

private noncomputable def formalSol {K : Type} [Field K] (F : FPS2 K) : ℕ → K
  | 0 => 0
  | k + 1 =>
    -(F 0 1)⁻¹ * evalRest F (fun r => if r < k + 1 then formalSol F r else 0) (k + 1)

private lemma formalSol_zero {K : Type} [Field K] (F : FPS2 K) :
    formalSol F 0 = 0 := by rw [formalSol]

private lemma formalSol_succ {K : Type} [Field K] (F : FPS2 K) (k : ℕ) :
    formalSol F (k + 1) = -(F 0 1)⁻¹ * evalRest F (formalSol F) (k + 1) := by
  rw [formalSol]
  congr 1
  refine evalRest_congr F ?_ (formalSol_zero F) ?_
  · simp [formalSol_zero]
  · intro r hr
    simp [hr]

private lemma formalSol_eval {K : Type} [Field K] (F : FPS2 K)
    (hF00 : F 0 0 = 0) (hF01 : F 0 1 ≠ 0) (n : ℕ) :
    evalFPS2 F (formalSol F) n = 0 := by
  cases n with
  | zero => rw [evalFPS2_zero, hF00]
  | succ k =>
    rw [evalFPS2_succ, formalSol_succ]
    have hmul : F 0 1 * (-(F 0 1)⁻¹ * evalRest F (formalSol F) (k + 1)) =
        -evalRest F (formalSol F) (k + 1) := by
      field_simp [hF01]
    rw [hmul, neg_add_cancel]

private lemma formalSol_cong {K : Type} [Field K] (F : FPS2 K) (hF01 : F 0 1 ≠ 0)
    (c : ℕ) (y₁ y₂ : FPS K)
    (hy₁ : y₁ 0 = 0) (hy₂ : y₂ 0 = 0)
    (he₁ : ∀ n < c, evalFPS2 F y₁ n = 0)
    (he₂ : ∀ n < c, evalFPS2 F y₂ n = 0) :
    fpsCong c y₁ y₂ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hnc
    cases n with
    | zero => rw [hy₁, hy₂]
    | succ k =>
      have h1 := he₁ (k + 1) hnc
      have h2 := he₂ (k + 1) hnc
      rw [evalFPS2_succ] at h1 h2
      have hrest : evalRest F y₁ (k + 1) = evalRest F y₂ (k + 1) :=
        evalRest_congr F hy₁ hy₂ (fun r hr => ih r hr (lt_trans hr hnc))
      rw [hrest] at h1
      have hmul : F 0 1 * y₁ (k + 1) = F 0 1 * y₂ (k + 1) := by
        have := h1.trans h2.symm
        exact add_right_cancel this
      exact mul_left_cancel₀ hF01 hmul

private lemma part2 {K : Type} [Field K] (F : FPS2 K)
    (hF00 : F 0 0 = 0) (hF01 : F 0 1 ≠ 0) :
    ∃ y : FPS K,
      y 0 = 0 ∧ (∀ n : ℕ, evalFPS2 F y n = 0) ∧
      ∀ z : FPS K, z 0 = 0 → (∀ n : ℕ, evalFPS2 F z n = 0) → z = y := by
  refine ⟨formalSol F, formalSol_zero F, formalSol_eval F hF00 hF01, ?_⟩
  intro z hz0 hze
  funext n
  exact formalSol_cong F hF01 (n + 1) z (formalSol F) hz0 (formalSol_zero F)
    (fun k _ => hze k) (fun k _ => formalSol_eval F hF00 hF01 k) n (Nat.lt_succ_self n)

/-! ### Part 3: Cauchy majorant via `1 / (k + 1)^2` and Artin analytic approximation -/

private lemma finSum_inv_sq_le_one (m : ℕ) :
    finSum (fun k => (1 : ℚ) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2) m ≤ 1 := by
  have hterm : ∀ k < m,
      (1 : ℚ) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2 ≤
      (1 : ℚ) / ((k + 1 : ℕ) : ℚ) - (1 : ℚ) / (((k + 1 : ℕ) : ℚ) + 1) := by
    intro k _
    have hk1 : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
    have hk2 : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) + 1 := by positivity
    have hdiff : (1 : ℚ) / ((k + 1 : ℕ) : ℚ) - (1 : ℚ) / (((k + 1 : ℕ) : ℚ) + 1) =
        1 / (((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) + 1)) := by
      field_simp
      ring
    rw [hdiff]
    have hden : ((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) + 1) ≤ (((k + 1 : ℕ) : ℚ) + 1) ^ 2 := by
      nlinarith
    exact one_div_le_one_div_of_le (mul_pos hk1 hk2) hden
  have htele : ∀ n : ℕ,
      finSum (fun k => (1 : ℚ) / ((k + 1 : ℕ) : ℚ) - (1 : ℚ) / (((k + 1 : ℕ) : ℚ) + 1)) n =
      1 - 1 / ((n : ℚ) + 1) := by
    intro n
    induction n with
    | zero => simp [finSum]
    | succ n ih =>
      simp only [finSum]
      rw [ih]
      push_cast
      ring
  calc
    finSum (fun k => (1 : ℚ) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2) m
        ≤ finSum (fun k => (1 : ℚ) / ((k + 1 : ℕ) : ℚ) - (1 : ℚ) / (((k + 1 : ℕ) : ℚ) + 1)) m :=
          finSum_le hterm
    _ = 1 - 1 / ((m : ℚ) + 1) := htele m
    _ ≤ 1 := by
      have : (0 : ℚ) ≤ 1 / ((m : ℚ) + 1) := by positivity
      linarith

private lemma conv_inv_sq_le (m : ℕ) :
    finSum (fun i => (1 : ℚ) / (((i + 1 : ℕ) : ℚ) + 1) ^ 2 *
      ((1 : ℚ) / (((m - (i + 1) : ℕ) : ℚ) + 1) ^ 2)) (m - 1) ≤
    8 / ((m : ℚ) + 1) ^ 2 := by
  have hbound : ∀ i < m - 1,
      (1 : ℚ) / (((i + 1 : ℕ) : ℚ) + 1) ^ 2 *
        ((1 : ℚ) / (((m - (i + 1) : ℕ) : ℚ) + 1) ^ 2) ≤
      (4 / ((m : ℚ) + 1) ^ 2) * ((1 : ℚ) / (((m - (i + 1) : ℕ) : ℚ) + 1) ^ 2) +
      (4 / ((m : ℚ) + 1) ^ 2) * ((1 : ℚ) / (((i + 1 : ℕ) : ℚ) + 1) ^ 2) := by
    intro i hi
    have hsum : (((i + 1 : ℕ) : ℚ) + 1) + (((m - (i + 1) : ℕ) : ℚ) + 1) ≥ (m : ℚ) + 1 := by
      have hnat : (i + 1) + (m - (i + 1)) = m := by omega
      have : ((i + 1 : ℕ) : ℚ) + ((m - (i + 1) : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast hnat
      linarith
    have hpos_m : (0 : ℚ) < (m : ℚ) + 1 := by positivity
    have hpos_a : (0 : ℚ) < ((i + 1 : ℕ) : ℚ) + 1 := by positivity
    have hpos_b : (0 : ℚ) < ((m - (i + 1) : ℕ) : ℚ) + 1 := by positivity
    by_cases hcase : (m : ℚ) + 1 ≤ 2 * (((i + 1 : ℕ) : ℚ) + 1)
    · have h1 : (1 : ℚ) / (((i + 1 : ℕ) : ℚ) + 1) ^ 2 ≤ 4 / ((m : ℚ) + 1) ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hpos_a) (sq_pos_of_pos hpos_m)]
        nlinarith
      have h2 : (1 : ℚ) / (((i + 1 : ℕ) : ℚ) + 1) ^ 2 *
            ((1 : ℚ) / (((m - (i + 1) : ℕ) : ℚ) + 1) ^ 2) ≤
          (4 / ((m : ℚ) + 1) ^ 2) * ((1 : ℚ) / (((m - (i + 1) : ℕ) : ℚ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : (0 : ℚ) ≤ (4 / ((m : ℚ) + 1) ^ 2) * ((1 : ℚ) / (((i + 1 : ℕ) : ℚ) + 1) ^ 2) := by
        positivity
      linarith
    · have hcase2 : (m : ℚ) + 1 ≤ 2 * (((m - (i + 1) : ℕ) : ℚ) + 1) := by linarith
      have h1 : (1 : ℚ) / (((m - (i + 1) : ℕ) : ℚ) + 1) ^ 2 ≤ 4 / ((m : ℚ) + 1) ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hpos_b) (sq_pos_of_pos hpos_m)]
        nlinarith
      have h2 : (1 : ℚ) / (((i + 1 : ℕ) : ℚ) + 1) ^ 2 *
            ((1 : ℚ) / (((m - (i + 1) : ℕ) : ℚ) + 1) ^ 2) ≤
          (4 / ((m : ℚ) + 1) ^ 2) * ((1 : ℚ) / (((i + 1 : ℕ) : ℚ) + 1) ^ 2) := by
        have := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ 1 / (((i + 1 : ℕ) : ℚ) + 1) ^ 2 by positivity)
        linarith
      have h3 : (0 : ℚ) ≤ (4 / ((m : ℚ) + 1) ^ 2) * ((1 : ℚ) / (((m - (i + 1) : ℕ) : ℚ) + 1) ^ 2) := by
        positivity
      linarith
  have hrev : finSum (fun i => (1 : ℚ) / (((m - (i + 1) : ℕ) : ℚ) + 1) ^ 2) (m - 1) ≤ 1 := by
    cases m with
    | zero => simp [finSum]
    | succ m' =>
      cases m' with
      | zero => simp [finSum]
      | succ m'' =>
        -- m = m'' + 2, m - 1 = m'' + 1
        have hsym : ∀ (n : ℕ) (f : ℕ → ℚ),
            finSum (fun i => f (n - 1 - i)) n = finSum f n := by
          intro n f
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [finSum_succ_shift]
            simp only [Nat.add_sub_cancel, Nat.sub_zero]
            have hshift : finSum (fun k => f (n - (k + 1))) n = finSum (fun k => f (n - 1 - k)) n :=
              finSum_congr (fun k _ => by congr 1; omega)
            rw [hshift, ih]
            simp only [finSum, add_comm]
        have heq : finSum (fun i => (1 : ℚ) / (((m'' + 1 + 1 - (i + 1) : ℕ) : ℚ) + 1) ^ 2) (m'' + 1 + 1 - 1) =
            finSum (fun i => (1 : ℚ) / (((i + 1 : ℕ) : ℚ) + 1) ^ 2) (m'' + 1) := by
          have := hsym (m'' + 1) (fun k => (1 : ℚ) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2)
          rw [Nat.add_sub_cancel, ← this]
          refine finSum_congr (fun i hi => ?_)
          have hsub : m'' + 1 + 1 - (i + 1) = m'' + 1 - 1 - i + 1 := by omega
          rw [hsub]
        rw [heq]
        exact finSum_inv_sq_le_one (m'' + 1)
  calc
    finSum (fun i => (1 : ℚ) / (((i + 1 : ℕ) : ℚ) + 1) ^ 2 *
        ((1 : ℚ) / (((m - (i + 1) : ℕ) : ℚ) + 1) ^ 2)) (m - 1)
        ≤ finSum (fun i =>
            (4 / ((m : ℚ) + 1) ^ 2) * ((1 : ℚ) / (((m - (i + 1) : ℕ) : ℚ) + 1) ^ 2) +
            (4 / ((m : ℚ) + 1) ^ 2) * ((1 : ℚ) / (((i + 1 : ℕ) : ℚ) + 1) ^ 2)) (m - 1) :=
          finSum_le hbound
    _ = (4 / ((m : ℚ) + 1) ^ 2) *
          finSum (fun i => (1 : ℚ) / (((m - (i + 1) : ℕ) : ℚ) + 1) ^ 2) (m - 1) +
        (4 / ((m : ℚ) + 1) ^ 2) *
          finSum (fun i => (1 : ℚ) / (((i + 1 : ℕ) : ℚ) + 1) ^ 2) (m - 1) := by
          rw [finSum_add, finSum_mul_left, finSum_mul_left]
    _ ≤ (4 / ((m : ℚ) + 1) ^ 2) * 1 + (4 / ((m : ℚ) + 1) ^ 2) * 1 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hrev (by positivity)
          · exact mul_le_mul_of_nonneg_left (finSum_inv_sq_le_one (m - 1)) (by positivity)
    _ = 8 / ((m : ℚ) + 1) ^ 2 := by ring

private lemma finSum_geom_le {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (n : ℕ) :
    finSum (fun k => r ^ k) n ≤ 2 := by
  have hle : finSum (fun k => r ^ k) n ≤ finSum (fun k => (1 / 2 : ℚ) ^ k) n :=
    finSum_le (fun k _ => pow_le_pow_left₀ hr0 hr1 k)
  have h2 : ∀ m : ℕ, finSum (fun k => (1 / 2 : ℚ) ^ k) m = 2 - (1 / 2 : ℚ) ^ m * 2 := by
    intro m
    induction m with
    | zero => simp [finSum]
    | succ m ih =>
      simp only [finSum, ih, pow_succ]
      ring
  have hnn : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ n * 2 := by positivity
  linarith [h2 n]

private lemma sq_add_one_le_four_pow (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℚ) + 1) ^ 2 ≤ (4 : ℚ) ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ k' =>
      have hk : 1 ≤ k' + 1 := by omega
      have hih := ih hk
      have h4 : (4 : ℚ) ^ (k' + 1 + 1) = (4 : ℚ) ^ (k' + 1) * 4 := pow_succ 4 (k' + 1)
      have hk1 : (1 : ℚ) ≤ ((k' + 1 : ℕ) : ℚ) := by exact_mod_cast hk
      have hcast : (((k' + 1 + 1 : ℕ) : ℚ) + 1) = (((k' + 1 : ℕ) : ℚ) + 1) + 1 := by
        push_cast; ring
      rw [hcast, h4]
      nlinarith

private lemma fpsPow_val_inv_sq_bound {K : Type} [Field K] (N : ValuedFieldNorm K)
    {y : FPS K} (hy0 : y 0 = 0) {c S : ℚ} (hc : 0 ≤ c) (hS : 0 ≤ S)
    {bound : ℕ} (hyb : ∀ k, 1 ≤ k → k < bound → N.val (y k) ≤ c * S ^ k / ((k : ℚ) + 1) ^ 2)
    (j : ℕ) (hj : 1 ≤ j) :
    ∀ m, (j = 1 → m < bound) → (2 ≤ j → m ≤ bound) →
      N.val (fpsPow y j m) ≤ 8 ^ (j - 1) * c ^ j * S ^ m / ((m : ℚ) + 1) ^ 2 := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      intro m hm1 _
      rw [fpsPow_one]
      cases m with
      | zero =>
        rw [hy0, N.val_zero]
        positivity
      | succ m' =>
        simpa using hyb (m' + 1) (by omega) (hm1 rfl)
    | succ j' =>
      intro m _ hm2
      change N.val (finSum (fun i => fpsPow y (j' + 1) i * y (m - i)) (m + 1)) ≤ _
      cases m with
      | zero =>
        have hz : finSum (fun i => fpsPow y (j' + 1) i * y (0 - i)) 1 = 0 := by
          simp [finSum, hy0]
        rw [hz, N.val_zero]
        positivity
      | succ m' =>
        rw [finSum_succ_shift]
        have h0 : fpsPow y (j' + 1) 0 * y (m' + 1 - 0) = 0 := by
          rw [fpsPow_eq_zero_of_lt hy0 (j' + 1) 0 (by omega), zero_mul]
        rw [h0, zero_add]
        simp only [finSum, Nat.sub_self, hy0, mul_zero, add_zero]
        have hterm : ∀ i < m',
            N.val (fpsPow y (j' + 1) (i + 1) * y (m' + 1 - (i + 1))) ≤
            (8 ^ j' * c ^ (j' + 2) * S ^ (m' + 1)) *
              ((1 : ℚ) / (((i + 1 : ℕ) : ℚ) + 1) ^ 2 *
                ((1 : ℚ) / (((m' + 1 - (i + 1) : ℕ) : ℚ) + 1) ^ 2)) := by
          intro i hi
          have h1 := ih (by omega) (i + 1) (fun _ => by omega) (fun _ => by omega)
          have h2 := hyb (m' + 1 - (i + 1)) (by omega) (by omega)
          rw [N.val_mul]
          have hpow : S ^ (i + 1) * S ^ (m' + 1 - (i + 1)) = S ^ (m' + 1) := by
            rw [← pow_add]; congr 1; omega
          calc
            N.val (fpsPow y (j' + 1) (i + 1)) * N.val (y (m' + 1 - (i + 1)))
                ≤ (8 ^ j' * c ^ (j' + 1) * S ^ (i + 1) / (((i + 1 : ℕ) : ℚ) + 1) ^ 2) *
                  (c * S ^ (m' + 1 - (i + 1)) / (((m' + 1 - (i + 1) : ℕ) : ℚ) + 1) ^ 2) :=
                  mul_le_mul h1 h2 (N.val_nonneg _) (by positivity)
            _ = (8 ^ j' * c ^ (j' + 2) * (S ^ (i + 1) * S ^ (m' + 1 - (i + 1)))) *
                  ((1 : ℚ) / (((i + 1 : ℕ) : ℚ) + 1) ^ 2 *
                    ((1 : ℚ) / (((m' + 1 - (i + 1) : ℕ) : ℚ) + 1) ^ 2)) := by ring
            _ = _ := by rw [hpow]
        have hconv := conv_inv_sq_le (m' + 1)
        simp only [Nat.add_sub_cancel] at hconv
        calc
          N.val (finSum (fun k => fpsPow y (j' + 1) (k + 1) * y (m' + 1 - (k + 1))) m')
              ≤ finSum (fun k => N.val (fpsPow y (j' + 1) (k + 1) * y (m' + 1 - (k + 1)))) m' :=
                finSum_val_le N _ _
          _ ≤ finSum (fun i =>
                (8 ^ j' * c ^ (j' + 2) * S ^ (m' + 1)) *
                  ((1 : ℚ) / (((i + 1 : ℕ) : ℚ) + 1) ^ 2 *
                    ((1 : ℚ) / (((m' + 1 - (i + 1) : ℕ) : ℚ) + 1) ^ 2))) m' :=
                finSum_le hterm
          _ = (8 ^ j' * c ^ (j' + 2) * S ^ (m' + 1)) *
                finSum (fun i => (1 : ℚ) / (((i + 1 : ℕ) : ℚ) + 1) ^ 2 *
                  ((1 : ℚ) / (((m' + 1 - (i + 1) : ℕ) : ℚ) + 1) ^ 2)) m' :=
                finSum_mul_left _ _ _
          _ ≤ (8 ^ j' * c ^ (j' + 2) * S ^ (m' + 1)) * (8 / (((m' + 1 : ℕ) : ℚ) + 1) ^ 2) :=
                mul_le_mul_of_nonneg_left hconv (by positivity)
          _ = 8 ^ (j' + 1) * c ^ (j' + 2) * S ^ (m' + 1) / (((m' + 1 : ℕ) : ℚ) + 1) ^ 2 := by
                rw [pow_succ]; ring

set_option maxHeartbeats 800000 in
private lemma part3 {K : Type} [Field K] (N : ValuedFieldNorm K) (F : FPS2 K)
    (hF : IsAnalytic2 N F) (hF00 : F 0 0 = 0) (hF01 : F 0 1 ≠ 0) :
    ∃ y : FPS K,
      IsAnalytic N y ∧ y 0 = 0 ∧ (∀ n : ℕ, evalFPS2 F y n = 0) ∧
      ∀ (c : ℕ) (y0 : FPS K),
        y0 0 = 0 → (∀ n : ℕ, n < c → evalFPS2 F y0 n = 0) → fpsCong c y y0 := by
  let y := formalSol F
  have hy0 : y 0 = 0 := formalSol_zero F
  have hye : ∀ n, evalFPS2 F y n = 0 := formalSol_eval F hF00 hF01
  refine ⟨y, ?_, hy0, hye, fun c y0 hy00 hy0e =>
    formalSol_cong F hF01 c y y0 hy0 hy00 (fun n _ => hye n) hy0e⟩
  rcases hF with ⟨M, R, hM, hR, hFbound⟩
  let a : ℚ := N.val (F 0 1)⁻¹
  have ha_nn : 0 ≤ a := N.val_nonneg _
  let A : ℚ := max (a * M) 1
  let R₀ : ℚ := max R 1
  have hA_ge1 : 1 ≤ A := le_max_right _ _
  have hR₀_ge1 : 1 ≤ R₀ := le_max_right _ _
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀_ge1
  have hFscaled : ∀ i j : ℕ, a * N.val (F i j) ≤ A * R₀ ^ (i + j) := by
    intro i j
    calc
      a * N.val (F i j) ≤ a * (M * R ^ (i + j)) := mul_le_mul_of_nonneg_left (hFbound i j) ha_nn
      _ = (a * M) * R ^ (i + j) := by ring
      _ ≤ A * R₀ ^ (i + j) :=
            mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hR (le_max_left _ _) _)
              (pow_nonneg hR _) (le_of_lt hA_pos)
  let c : ℚ := 1 / (32 * A * R₀ ^ 2)
  let S : ℚ := 64 * A * R₀ ^ 2 / c
  have hc_pos : 0 < c := by positivity
  have hS_pos : 0 < S := by positivity
  have hc_le1 : c ≤ 1 := by
    dsimp only [c]
    rw [div_le_one (by positivity)]
    have hR2 : 1 ≤ R₀ ^ 2 := one_le_pow₀ hR₀_ge1
    nlinarith
  have h8Rc : 8 * R₀ * c ≤ 1 / 2 := by
    dsimp only [c]
    have hden : (0 : ℚ) < 32 * A * R₀ ^ 2 := by positivity
    have hle : 8 * R₀ ≤ 16 * A * R₀ ^ 2 := by nlinarith
    have : 8 * R₀ * (1 / (32 * A * R₀ ^ 2)) = (8 * R₀) / (32 * A * R₀ ^ 2) := by ring
    rw [this, div_le_div_iff₀ hden (by norm_num)]
    linarith
  have h4RS : 4 * R₀ / S ≤ 1 / 2 := by
    dsimp only [S]
    rw [div_le_div_iff₀ hS_pos (by norm_num)]
    have hR2 : 1 ≤ R₀ ^ 2 := one_le_pow₀ hR₀_ge1
    have h64 : 64 * A * R₀ ^ 2 ≤ 64 * A * R₀ ^ 2 / c := by
      rw [le_div_iff₀ hc_pos]
      exact mul_le_of_le_one_right (by positivity) hc_le1
    have hRle : R₀ ≤ R₀ ^ 2 := by nlinarith
    nlinarith
  have hmain : ∀ n : ℕ, 1 ≤ n → N.val (y n) ≤ c * S ^ n / ((n : ℚ) + 1) ^ 2 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hy_eq : y (k + 1) = -(F 0 1)⁻¹ * evalRest F y (k + 1) := formalSol_succ F k
      rw [hy_eq, N.val_mul, val_neg]
      unfold evalRest
      have htri := N.val_add_le
        (finSum (fun j => F 0 (j + 2) * fpsPow y (j + 2) (k + 1)) (k + 1 - 1))
        (finSum (fun i => finSum (fun j => F (i + 1) j * fpsPow y j (k + 1 - (i + 1)))
          (k + 1 - (i + 1) + 1)) (k + 1))
      have hmul_tri := mul_le_mul_of_nonneg_left htri ha_nn
      -- Term A: i = 0, j ≥ 2
      have hTermA : a * N.val (finSum (fun j => F 0 (j + 2) * fpsPow y (j + 2) (k + 1)) k) ≤
          (1 / 2) * (c * S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2) := by
        have hstep : ∀ j < k,
            a * N.val (F 0 (j + 2) * fpsPow y (j + 2) (k + 1)) ≤
            (A * (8 * R₀ * c) ^ 2 / 8 * (S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2)) *
              (8 * R₀ * c) ^ j := by
          intro j _
          rw [N.val_mul, ← mul_assoc]
          have h1 := hFscaled 0 (j + 2)
          rw [zero_add] at h1
          have h2 := fpsPow_val_inv_sq_bound N hy0 (le_of_lt hc_pos) (le_of_lt hS_pos)
            (fun r hr1 hr2 => ih r hr2 hr1) (j + 2) (by omega) (k + 1)
            (fun h => by omega) (fun _ => le_refl _)
          have hpow : R₀ ^ (j + 2) * (8 ^ (j + 1) * c ^ (j + 2)) =
              (8 * R₀ * c) ^ 2 / 8 * (8 * R₀ * c) ^ j := by
            rw [mul_pow, mul_pow, pow_add, pow_add, pow_succ]
            ring
          calc
            a * N.val (F 0 (j + 2)) * N.val (fpsPow y (j + 2) (k + 1))
                ≤ (A * R₀ ^ (j + 2)) *
                  (8 ^ (j + 1) * c ^ (j + 2) * S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2) :=
                  mul_le_mul h1 h2 (N.val_nonneg _) (by positivity)
            _ = A * (R₀ ^ (j + 2) * (8 ^ (j + 1) * c ^ (j + 2))) *
                  (S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2) := by ring
            _ = (A * (8 * R₀ * c) ^ 2 / 8 * (S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2)) *
                  (8 * R₀ * c) ^ j := by rw [hpow]; ring
        have hgeom := finSum_geom_le (by positivity) h8Rc k
        have hcoeff : A * (8 * R₀ * c) ^ 2 / 8 * 2 = (1 / 2) * c := by
          have : 16 * A * R₀ ^ 2 * c = 1 / 2 := by
            dsimp only [c]
            field_simp [ne_of_gt hA_pos, ne_of_gt hR₀_pos]
            norm_num
          nlinarith
        calc
          a * N.val (finSum (fun j => F 0 (j + 2) * fpsPow y (j + 2) (k + 1)) k)
              ≤ a * finSum (fun j => N.val (F 0 (j + 2) * fpsPow y (j + 2) (k + 1))) k :=
                mul_le_mul_of_nonneg_left (finSum_val_le N _ _) ha_nn
          _ = finSum (fun j => a * N.val (F 0 (j + 2) * fpsPow y (j + 2) (k + 1))) k :=
                (finSum_mul_left _ _ _).symm
          _ ≤ finSum (fun j =>
                (A * (8 * R₀ * c) ^ 2 / 8 * (S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2)) *
                  (8 * R₀ * c) ^ j) k := finSum_le hstep
          _ = (A * (8 * R₀ * c) ^ 2 / 8 * (S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2)) *
                finSum (fun j => (8 * R₀ * c) ^ j) k := finSum_mul_left _ _ _
          _ ≤ (A * (8 * R₀ * c) ^ 2 / 8 * (S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2)) * 2 :=
                mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = (A * (8 * R₀ * c) ^ 2 / 8 * 2) * (S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2) := by ring
          _ = (1 / 2) * (c * S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2) := by rw [hcoeff]; ring
      -- Term B + C: i ≥ 1
      have hTermBC :
          a * N.val (finSum (fun i => finSum (fun j => F (i + 1) j * fpsPow y j (k + 1 - (i + 1)))
            (k + 1 - (i + 1) + 1)) (k + 1)) ≤
          (1 / 2) * (c * S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2) := by
        -- Split off i = k (the last term, where k + 1 - (k + 1) = 0)
        change a * N.val (finSum (fun i => finSum (fun j => F (i + 1) j * fpsPow y j (k + 1 - (i + 1)))
            (k + 1 - (i + 1) + 1)) k +
          finSum (fun j => F (k + 1) j * fpsPow y j (k + 1 - (k + 1)))
            (k + 1 - (k + 1) + 1)) ≤ _
        have hlast : a * N.val (finSum (fun j => F (k + 1) j * fpsPow y j (k + 1 - (k + 1)))
            (k + 1 - (k + 1) + 1)) ≤
            (1 / 4) * (c * S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2) := by
          simp only [Nat.sub_self, finSum, zero_add, fpsPow, fpsOne, ↓reduceIte, mul_one]
          have h1 := hFscaled (k + 1) 0
          rw [add_zero] at h1
          have hsq := sq_add_one_le_four_pow (k + 1) (by omega)
          have h4RS_le : 4 * R₀ ≤ S := by
            dsimp only [S]
            have hR2 : 1 ≤ R₀ ^ 2 := one_le_pow₀ hR₀_ge1
            have h64 : 64 * A * R₀ ^ 2 ≤ 64 * A * R₀ ^ 2 / c := by
              rw [le_div_iff₀ hc_pos]
              exact mul_le_of_le_one_right (by positivity) hc_le1
            have hRle : R₀ ≤ R₀ ^ 2 := by nlinarith
            nlinarith
          have h4A : 4 * A * (4 * R₀) ^ (k + 1) ≤ c * S ^ (k + 1) := by
            have h1step : 4 * A * (4 * R₀) ≤ c * S := by
              dsimp only [S]
              rw [mul_div_cancel₀ _ (ne_of_gt hc_pos)]
              have hRle : R₀ ≤ R₀ ^ 2 := by nlinarith
              nlinarith
            rw [pow_succ, pow_succ]
            calc
              4 * A * ((4 * R₀) ^ k * (4 * R₀)) = (4 * A * (4 * R₀)) * (4 * R₀) ^ k := by ring
              _ ≤ (c * S) * S ^ k :=
                    mul_le_mul h1step (pow_le_pow_left₀ (by positivity) h4RS_le k)
                      (by positivity) (by positivity)
              _ = c * (S ^ k * S) := by ring
          have hpos_den : (0 : ℚ) < (((k + 1 : ℕ) : ℚ) + 1) ^ 2 := by positivity
          rw [mul_div_assoc', le_div_iff₀ hpos_den]
          calc
            a * N.val (F (k + 1) 0) * (((k + 1 : ℕ) : ℚ) + 1) ^ 2
                ≤ (A * R₀ ^ (k + 1)) * (4 : ℚ) ^ (k + 1) :=
                  mul_le_mul h1 hsq (by positivity) (by positivity)
            _ = A * (4 * R₀) ^ (k + 1) := by rw [mul_pow]; ring
            _ ≤ (1 / 4) * (c * S ^ (k + 1)) := by linarith
        have hmid : a * N.val (finSum (fun i =>
            finSum (fun j => F (i + 1) j * fpsPow y j (k + 1 - (i + 1)))
              (k + 1 - (i + 1) + 1)) k) ≤
            (1 / 4) * (c * S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2) := by
          have hi_bound : ∀ i < k,
              a * N.val (finSum (fun j => F (i + 1) j * fpsPow y j (k + 1 - (i + 1)))
                (k + 1 - (i + 1) + 1)) ≤
              (2 * A * R₀ * c * (S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2) * (4 * R₀ / S)) *
                (4 * R₀ / S) ^ i := by
            intro i hi
            rw [finSum_succ_shift]
            have hj0 : F (i + 1) 0 * fpsPow y 0 (k + 1 - (i + 1)) = 0 := by
              have hne : k - i ≠ 0 := by omega
              simp [fpsPow, fpsOne, hne]
            rw [hj0, zero_add]
            have hj_bound : ∀ j < k + 1 - (i + 1),
                a * N.val (F (i + 1) (j + 1) * fpsPow y (j + 1) (k + 1 - (i + 1))) ≤
                (A * R₀ ^ (i + 1) * R₀ * c * S ^ (k + 1 - (i + 1)) /
                  (((k + 1 - (i + 1) : ℕ) : ℚ) + 1) ^ 2) * (8 * R₀ * c) ^ j := by
              intro j _
              rw [N.val_mul, ← mul_assoc]
              have h1 := hFscaled (i + 1) (j + 1)
              have h2 := fpsPow_val_inv_sq_bound N hy0 (le_of_lt hc_pos) (le_of_lt hS_pos)
                (fun r hr1 hr2 => ih r hr2 hr1) (j + 1) (by omega) (k + 1 - (i + 1))
                (fun _ => by omega) (fun _ => by omega)
              have hpow : R₀ ^ (i + 1 + (j + 1)) * (8 ^ j * c ^ (j + 1)) =
                  R₀ ^ (i + 1) * R₀ * c * (8 * R₀ * c) ^ j := by
                rw [mul_pow, mul_pow, pow_add, pow_succ, pow_succ]
                ring
              calc
                a * N.val (F (i + 1) (j + 1)) * N.val (fpsPow y (j + 1) (k + 1 - (i + 1)))
                    ≤ (A * R₀ ^ (i + 1 + (j + 1))) *
                      (8 ^ j * c ^ (j + 1) * S ^ (k + 1 - (i + 1)) /
                        (((k + 1 - (i + 1) : ℕ) : ℚ) + 1) ^ 2) :=
                      mul_le_mul h1 h2 (N.val_nonneg _) (by positivity)
                _ = (A * (R₀ ^ (i + 1 + (j + 1)) * (8 ^ j * c ^ (j + 1))) *
                      S ^ (k + 1 - (i + 1)) / (((k + 1 - (i + 1) : ℕ) : ℚ) + 1) ^ 2) := by ring
                _ = (A * R₀ ^ (i + 1) * R₀ * c * S ^ (k + 1 - (i + 1)) /
                      (((k + 1 - (i + 1) : ℕ) : ℚ) + 1) ^ 2) * (8 * R₀ * c) ^ j := by
                    rw [hpow]; ring
            have hgeom_j := finSum_geom_le (by positivity) h8Rc (k + 1 - (i + 1))
            have hden_ineq : (1 : ℚ) / (((k + 1 - (i + 1) : ℕ) : ℚ) + 1) ^ 2 ≤
                (4 : ℚ) ^ (i + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2 := by
              have hpos1 : (0 : ℚ) < (((k + 1 - (i + 1) : ℕ) : ℚ) + 1) ^ 2 := by positivity
              have hpos2 : (0 : ℚ) < (((k + 1 : ℕ) : ℚ) + 1) ^ 2 := by positivity
              rw [div_le_div_iff₀ hpos1 hpos2, one_mul]
              have hprod : ((k + 1 : ℕ) : ℚ) + 1 ≤
                  (((i + 1 : ℕ) : ℚ) + 1) * (((k + 1 - (i + 1) : ℕ) : ℚ) + 1) := by
                have hnat : (k + 1) = (i + 1) + (k + 1 - (i + 1)) := by omega
                have hq : ((k + 1 : ℕ) : ℚ) = ((i + 1 : ℕ) : ℚ) + ((k + 1 - (i + 1) : ℕ) : ℚ) := by
                  exact_mod_cast hnat
                have h1 : (0 : ℚ) ≤ ((i + 1 : ℕ) : ℚ) * ((k + 1 - (i + 1) : ℕ) : ℚ) := by positivity
                nlinarith
              have hsq_i := sq_add_one_le_four_pow (i + 1) (by omega)
              have hsq_prod : (((k + 1 : ℕ) : ℚ) + 1) ^ 2 ≤
                  (((i + 1 : ℕ) : ℚ) + 1) ^ 2 * (((k + 1 - (i + 1) : ℕ) : ℚ) + 1) ^ 2 := by
                have : (0 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) + 1 := by positivity
                nlinarith
              calc
                (((k + 1 : ℕ) : ℚ) + 1) ^ 2
                    ≤ (((i + 1 : ℕ) : ℚ) + 1) ^ 2 * (((k + 1 - (i + 1) : ℕ) : ℚ) + 1) ^ 2 := hsq_prod
                _ ≤ (4 : ℚ) ^ (i + 1) * (((k + 1 - (i + 1) : ℕ) : ℚ) + 1) ^ 2 :=
                      mul_le_mul_of_nonneg_right hsq_i (by positivity)
            have hSpow : S ^ (k + 1 - (i + 1)) = S ^ (k + 1) / S ^ (i + 1) := by
              rw [eq_div_iff (pow_ne_zero _ (ne_of_gt hS_pos)), ← pow_add]
              congr 1; omega
            calc
              a * N.val (finSum (fun j => F (i + 1) (j + 1) * fpsPow y (j + 1) (k + 1 - (i + 1)))
                  (k + 1 - (i + 1)))
                  ≤ a * finSum (fun j => N.val (F (i + 1) (j + 1) * fpsPow y (j + 1) (k + 1 - (i + 1))))
                      (k + 1 - (i + 1)) := mul_le_mul_of_nonneg_left (finSum_val_le N _ _) ha_nn
              _ = finSum (fun j => a * N.val (F (i + 1) (j + 1) * fpsPow y (j + 1) (k + 1 - (i + 1))))
                    (k + 1 - (i + 1)) := (finSum_mul_left _ _ _).symm
              _ ≤ finSum (fun j =>
                    (A * R₀ ^ (i + 1) * R₀ * c * S ^ (k + 1 - (i + 1)) /
                      (((k + 1 - (i + 1) : ℕ) : ℚ) + 1) ^ 2) * (8 * R₀ * c) ^ j)
                    (k + 1 - (i + 1)) := finSum_le hj_bound
              _ = (A * R₀ ^ (i + 1) * R₀ * c * S ^ (k + 1 - (i + 1)) /
                    (((k + 1 - (i + 1) : ℕ) : ℚ) + 1) ^ 2) *
                    finSum (fun j => (8 * R₀ * c) ^ j) (k + 1 - (i + 1)) := finSum_mul_left _ _ _
              _ ≤ (A * R₀ ^ (i + 1) * R₀ * c * S ^ (k + 1 - (i + 1)) /
                    (((k + 1 - (i + 1) : ℕ) : ℚ) + 1) ^ 2) * 2 :=
                    mul_le_mul_of_nonneg_left hgeom_j (by positivity)
              _ = (2 * A * R₀ * c * R₀ ^ (i + 1) * S ^ (k + 1 - (i + 1))) *
                    ((1 : ℚ) / (((k + 1 - (i + 1) : ℕ) : ℚ) + 1) ^ 2) := by ring
              _ ≤ (2 * A * R₀ * c * R₀ ^ (i + 1) * S ^ (k + 1 - (i + 1))) *
                    ((4 : ℚ) ^ (i + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2) :=
                    mul_le_mul_of_nonneg_left hden_ineq (by positivity)
              _ = (2 * A * R₀ * c * (S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2) * (4 * R₀ / S)) *
                    (4 * R₀ / S) ^ i := by
                    have hpow_comb : R₀ ^ (i + 1) * (4 : ℚ) ^ (i + 1) / S ^ (i + 1) =
                        (4 * R₀ / S) * (4 * R₀ / S) ^ i := by
                      rw [← mul_pow, ← div_pow, pow_succ', mul_comm R₀ 4]
                    rw [hSpow]
                    calc
                      2 * A * R₀ * c * R₀ ^ (i + 1) * (S ^ (k + 1) / S ^ (i + 1)) *
                          ((4 : ℚ) ^ (i + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2)
                          = 2 * A * R₀ * c * (S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2) *
                              (R₀ ^ (i + 1) * (4 : ℚ) ^ (i + 1) / S ^ (i + 1)) := by ring
                      _ = 2 * A * R₀ * c * (S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2) *
                            ((4 * R₀ / S) * (4 * R₀ / S) ^ i) := by rw [hpow_comb]
                      _ = _ := by ring
          have hgeom_i := finSum_geom_le (by positivity) h4RS k
          have hcoeff2 : 2 * A * R₀ * c * (4 * R₀ / S) * 2 ≤ (1 / 4) * c := by
            have h16 : 16 * A * R₀ ^ 2 / S = c / 4 := by
              dsimp only [S]
              field_simp [ne_of_gt hA_pos, ne_of_gt hR₀_pos, ne_of_gt hc_pos]
              norm_num
            have hrew : 2 * A * R₀ * c * (4 * R₀ / S) * 2 = (16 * A * R₀ ^ 2 / S) * c := by ring
            rw [hrew, h16]
            have : c / 4 * c ≤ (1 / 4) * c := by
              have hle : c / 4 * c ≤ c / 4 * 1 :=
                mul_le_mul_of_nonneg_left hc_le1 (by linarith)
              linarith
            exact this
          calc
            a * N.val (finSum (fun i =>
                finSum (fun j => F (i + 1) j * fpsPow y j (k + 1 - (i + 1)))
                  (k + 1 - (i + 1) + 1)) k)
                ≤ a * finSum (fun i => N.val (finSum (fun j =>
                    F (i + 1) j * fpsPow y j (k + 1 - (i + 1))) (k + 1 - (i + 1) + 1))) k :=
                  mul_le_mul_of_nonneg_left (finSum_val_le N _ _) ha_nn
            _ = finSum (fun i => a * N.val (finSum (fun j =>
                  F (i + 1) j * fpsPow y j (k + 1 - (i + 1))) (k + 1 - (i + 1) + 1))) k :=
                  (finSum_mul_left _ _ _).symm
            _ ≤ finSum (fun i =>
                  (2 * A * R₀ * c * (S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2) * (4 * R₀ / S)) *
                    (4 * R₀ / S) ^ i) k := finSum_le hi_bound
            _ = (2 * A * R₀ * c * (S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2) * (4 * R₀ / S)) *
                  finSum (fun i => (4 * R₀ / S) ^ i) k := finSum_mul_left _ _ _
            _ ≤ (2 * A * R₀ * c * (S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2) * (4 * R₀ / S)) * 2 :=
                  mul_le_mul_of_nonneg_left hgeom_i (by positivity)
            _ = (2 * A * R₀ * c * (4 * R₀ / S) * 2) * (S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2) := by ring
            _ ≤ ((1 / 4) * c) * (S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2) :=
                  mul_le_mul_of_nonneg_right hcoeff2 (by positivity)
            _ = (1 / 4) * (c * S ^ (k + 1) / (((k + 1 : ℕ) : ℚ) + 1) ^ 2) := by ring
        have hadd := mul_le_mul_of_nonneg_left (N.val_add_le
          (finSum (fun i => finSum (fun j => F (i + 1) j * fpsPow y j (k + 1 - (i + 1)))
            (k + 1 - (i + 1) + 1)) k)
          (finSum (fun j => F (k + 1) j * fpsPow y j (k + 1 - (k + 1)))
            (k + 1 - (k + 1) + 1))) ha_nn
        linarith
      simp only [Nat.add_sub_cancel] at hmul_tri ⊢
      change a * _ ≤ _
      linarith
  refine ⟨c, S, le_of_lt hc_pos, le_of_lt hS_pos, fun n => ?_⟩
  cases n with
  | zero =>
    rw [hy0, N.val_zero]
    exact mul_nonneg (le_of_lt hc_pos) (pow_nonneg (le_of_lt hS_pos) _)
  | succ k =>
    have h1 := hmain (k + 1) (by omega)
    have hden : (1 : ℚ) ≤ (((k + 1 : ℕ) : ℚ) + 1) ^ 2 := by
      have : (1 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) + 1 := by linarith [show (0 : ℚ) ≤ (k + 1 : ℕ) by positivity]
      nlinarith
    exact le_trans h1 (div_le_self (mul_nonneg (le_of_lt hc_pos) (pow_nonneg (le_of_lt hS_pos) _)) hden)

/-! ### Part 4: Ultrametric sharpening -/

private lemma fpsPow_val_ultra_bound {K : Type} [Field K] (N : ValuedFieldNorm K)
    (hU : ∀ a b : K, N.val (a + b) ≤ max (N.val a) (N.val b))
    {R : ℚ} (hR : 1 ≤ R) {y : FPS K} (hy0 : y 0 = 0)
    {bound : ℕ} (hyb : ∀ k, 1 ≤ k → k < bound → N.val (y k) ≤ R ^ (3 * k - 2))
    (j : ℕ) (hj : 1 ≤ j) :
    ∀ m, j ≤ m → (j = 1 → m < bound) → (2 ≤ j → m ≤ bound) →
      N.val (fpsPow y j m) ≤ R ^ (3 * m - 2 * j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      intro m _ hm1 _
      rw [fpsPow_one]
      exact hyb m (by omega) (hm1 rfl)
    | succ j' =>
      intro m hjm _ hm2
      change N.val (finSum (fun i => fpsPow y (j' + 1) i * y (m - i)) (m + 1)) ≤ _
      refine finSum_val_ultra N hU (pow_nonneg (by linarith) _) (fun i hi => ?_)
      by_cases hij : i < j' + 1
      · rw [fpsPow_eq_zero_of_lt hy0 (j' + 1) i hij, zero_mul, N.val_zero]
        exact pow_nonneg (by linarith) _
      · by_cases him : i = m
        · subst him
          simp [hy0, N.val_zero]
          exact pow_nonneg (by linarith) _
        · have h1 := ih (by omega) i (by omega) (fun _ => by omega) (fun _ => by omega)
          have h2 := hyb (m - i) (by omega) (by omega)
          rw [N.val_mul]
          calc
            N.val (fpsPow y (j' + 1) i) * N.val (y (m - i))
                ≤ R ^ (3 * i - 2 * (j' + 1)) * R ^ (3 * (m - i) - 2) :=
                  mul_le_mul h1 h2 (N.val_nonneg _) (pow_nonneg (by linarith) _)
            _ = R ^ (3 * i - 2 * (j' + 1) + (3 * (m - i) - 2)) := by rw [← pow_add]
            _ = R ^ (3 * m - 2 * (j' + 2)) := by congr 1; omega

private lemma part4 {K : Type} [Field K] (N : ValuedFieldNorm K) (F : FPS2 K) (R : ℚ)
    (hU : ∀ a b : K, N.val (a + b) ≤ max (N.val a) (N.val b))
    (hR : 1 ≤ R) (hF : ∀ i j : ℕ, N.val (F i j) ≤ R ^ (i + j))
    (_hF00 : F 0 0 = 0) (hF01 : N.val (F 0 1) = 1)
    (y : FPS K) (hy0 : y 0 = 0) (hye : ∀ n : ℕ, evalFPS2 F y n = 0) :
    ∀ n : ℕ, 1 ≤ n → N.val (y n) ≤ R ^ (3 * n - 2) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h0 := hye (k + 1)
    rw [evalFPS2_succ] at h0
    have hfy : F 0 1 * y (k + 1) = -evalRest F y (k + 1) := eq_neg_of_add_eq_zero_left h0
    have hval_eq : N.val (y (k + 1)) = N.val (evalRest F y (k + 1)) := by
      have := congr_arg N.val hfy
      rw [N.val_mul, hF01, one_mul, val_neg] at this
      exact this
    rw [hval_eq]
    unfold evalRest
    have hRnn : 0 ≤ R ^ (3 * (k + 1) - 2) := pow_nonneg (by linarith) _
    refine le_trans (hU _ _) (max_le ?_ ?_)
    · refine finSum_val_ultra N hU hRnn (fun j hj => ?_)
      rw [N.val_mul]
      have h1 := hF 0 (j + 2)
      rw [zero_add] at h1
      have h2 := fpsPow_val_ultra_bound N hU hR hy0
        (fun r hr1 hr2 => ih r hr2 hr1) (j + 2) (by omega) (k + 1) (by omega)
        (fun h => by omega) (fun _ => le_refl _)
      calc
        N.val (F 0 (j + 2)) * N.val (fpsPow y (j + 2) (k + 1))
            ≤ R ^ (j + 2) * R ^ (3 * (k + 1) - 2 * (j + 2)) :=
              mul_le_mul h1 h2 (N.val_nonneg _) (pow_nonneg (by linarith) _)
        _ = R ^ (j + 2 + (3 * (k + 1) - 2 * (j + 2))) := by rw [← pow_add]
        _ ≤ R ^ (3 * (k + 1) - 2) := pow_le_pow_right₀ hR (by omega)
    · refine finSum_val_ultra N hU hRnn (fun i hi => ?_)
      refine finSum_val_ultra N hU hRnn (fun j hj => ?_)
      rw [N.val_mul]
      cases j with
      | zero =>
        by_cases hik : i = k
        · rw [hik]
          simp only [Nat.sub_self, fpsPow, fpsOne, ↓reduceIte, N.val_one, mul_one]
          have h1 := hF (k + 1) 0
          rw [add_zero] at h1
          exact le_trans h1 (pow_le_pow_right₀ hR (by omega))
        · have hne : k - i ≠ 0 := by omega
          simp only [fpsPow, fpsOne, Nat.add_sub_add_right, hne, ↓reduceIte, N.val_zero, mul_zero]
          exact hRnn
      | succ j' =>
        by_cases hjm : j' + 1 ≤ k + 1 - (i + 1)
        · have h1 := hF (i + 1) (j' + 1)
          have h2 := fpsPow_val_ultra_bound N hU hR hy0
            (fun r hr1 hr2 => ih r hr2 hr1) (j' + 1) (by omega) (k + 1 - (i + 1)) hjm
            (fun _ => by omega) (fun _ => by omega)
          calc
            N.val (F (i + 1) (j' + 1)) * N.val (fpsPow y (j' + 1) (k + 1 - (i + 1)))
                ≤ R ^ (i + 1 + (j' + 1)) * R ^ (3 * (k + 1 - (i + 1)) - 2 * (j' + 1)) :=
                  mul_le_mul h1 h2 (N.val_nonneg _) (pow_nonneg (by linarith) _)
            _ = R ^ (i + 1 + (j' + 1) + (3 * (k + 1 - (i + 1)) - 2 * (j' + 1))) := by
                  rw [← pow_add]
            _ ≤ R ^ (3 * (k + 1) - 2) := pow_le_pow_right₀ hR (by omega)
        · rw [fpsPow_eq_zero_of_lt hy0 (j' + 1) (k + 1 - (i + 1)) (by omega), N.val_zero, mul_zero]
          exact hRnn

end OMA.S_mo_41918

theorem OMA.solution : type_of% @OMA.S_mo_41918.main :=
  ⟨fun _ _ N f g hf hg => OMA.S_mo_41918.part1 N f g hf hg,
   fun _ _ F hF00 hF01 => OMA.S_mo_41918.part2 F hF00 hF01,
   fun _ _ N F hF hF00 hF01 => OMA.S_mo_41918.part3 N F hF hF00 hF01,
   fun _ _ N F R hU hR hF hF00 hF01 y hy0 hye =>
     OMA.S_mo_41918.part4 N F R hU hR hF hF00 hF01 y hy0 hye⟩
