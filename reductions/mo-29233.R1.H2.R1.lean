import OMAReductions.R_mo_29233_R1
import Mathlib

/-!
Top-level saddle-point reduction for `OMA.R_mo_29233_R1.H2` (First Borwein Conjecture for `n > 7000`,
Chen Wang, Adv. Math. 394 (2022), 108028, Theorem 12.1).
Splits the analytic circle-integral proof into three standalone obligations:
- `H1`: primary and secondary peak integral estimates (Sections 8 and 9);
- `H2`: Section 11 tail integral factor bound;
- `H3`: Andrews polynomial decomposition, head positivity, saddle-point existence, and Section 10 bounds.
-/

noncomputable section

namespace OMA.R_mo_29233_R1_H2_R1

open Finset BigOperators Real Complex MeasureTheory

/-- Primary and secondary saddle-point peak bounds (`lambda > 77`, `g > 0`, `eps_0 < 544/1000`, `eps_1 < 197/1000` or `47/1000`). -/
def H1 : Prop :=
  ∀ n : ℕ, 7000 < n → ∀ r : ℝ, Real.exp (-√(2 / √3 / n)) < r → r ≤ 1 →
  let lam := ∑ k ∈ Icc 1 n, r ^ k; let θ0 := r / (3 * lam)
  let g := ∑ k ∈ Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
  let P0 (q : ℂ) := ∏ k ∈ Ico 2 n, (1 + q ^ k + q ^ (2 * k))
  (77 < lam ∧ 0 < g) ∧
  (∀ m : ℕ, (∑ k ∈ Ico 2 n, (k : ℝ) * (2 * r ^ (2 * k) + r ^ k) / (1 + r ^ k + r ^ (2 * k)) = m) →
    ‖((√(g / (2 * Real.pi)) : ℝ) : ℂ) * (∫ θ in (-θ0)..θ0, (P0 (r * Complex.exp (I * θ)) / P0 r) * Complex.exp (-I * m * θ)) - 1‖ < 544 / 1000) ∧
  (∀ (j0 : ℕ) (isE : Bool) (Pj : ℕ → ℂ → ℂ), 1000 * (2 * j0 + 1) < 6 * n →
    (∀ j ≤ j0, Continuous (Pj j)) → (∀ q, Pj 0 q = P0 q) →
    (∀ j, 1 ≤ j → j ≤ j0 → ∀ q,
      Pj j q * ((1 - q ^ (3 * n - 3 * j)) * (1 - q ^ (6 * j + 3)) * (1 - q ^ (6 * j))) =
      Pj (j - 1) q * (q ^ (6 * j) * (1 - q ^ (n - 3 * j)) * (1 - q ^ (n - 3 * j + 1)) *
        (1 - q ^ (n - 3 * j + 2)) * (1 - q ^ (3 * j - 1)) * (1 - q ^ (if isE then 3 * j - 2 else 3 * j + 1)))) →
    √(g / (2 * Real.pi)) * ∑ j ∈ Icc 1 j0, ∫ θ in (-θ0)..θ0, ‖Pj j (r * Complex.exp (I * θ)) / P0 r‖ <
      if isE then 47 / 1000 else 197 / 1000)

/-- Section 11 tail integral factor bound (`≤ 198/1000` for `D`, `≤ 211/1000` for `E, F`). -/
def H2 : Prop :=
  ∀ n : ℕ, 7000 < n → ∀ (isD : Bool) (r : ℝ), Real.exp (-√(2 / √3 / n)) < r → r ≤ 1 →
  let j0 := if isD then Nat.log 2 n else Nat.log 2 n + 2
  let lam := ∑ k ∈ Icc 1 n, r ^ k; let θ0 := r / (3 * lam)
  let g := ∑ k ∈ Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
  √(g / (2 * Real.pi)) * (2 * ∫ θ in θ0..Real.pi,
    ∏ m ∈ Ico (3 * j0 + 2) (n - 3 * j0),
      ‖(1 : ℂ) + (r * Complex.exp (I * θ)) ^ m + (r * Complex.exp (I * θ)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) ≤
    if isD then 198 / 1000 else 211 / 1000

/-- Andrews polynomial decomposition, head positivity, saddle-point existence, and Section 10 tail/remainder bounds. -/
def H3 : Prop :=
  ∀ n : ℕ, 7000 < n →
  let x : Polynomial ℤ := Polynomial.X; let bp := ∏ j ∈ range n, (1-x^(3*j+1))*(1-x^(3*j+2))
  let jD := Nat.log 2 n; let jE := jD+2; let K := (n-1)/3+1; let N := n^2-n-2
  let r0 := Real.exp (-√(2/√3/n)); let P0 (q : ℂ) := ∏ k ∈ Ico 2 n, (1+q^k+q^(2*k))
  let ev (P : Polynomial ℤ) (q : ℂ) := Polynomial.aeval q P
  let L (j : ℕ) (q : ℂ) := (1-q^(3*n-3*j))*(1-q^(6*j+3))*(1-q^(6*j))
  let U (j : ℕ) (q : ℂ) := q^(6*j)*(1-q^(n-3*j))*(1-q^(n-3*j+1))*(1-q^(n-3*j+2))*(1-q^(3*j-1))
  let S (A : ℕ → Polynomial ℤ) a b q := ∑ j ∈ Ico a b, ‖ev (A j) q‖
  let T j0 (r : ℝ) (q : ℂ) := ∏ k ∈ Ico (3*j0+2) (n-3*j0), ‖1+q^k+q^(2*k)‖/(1+r^k+r^(2*k))
  let M := √(2*Real.pi*(2/9*(n:ℝ)^3))
  ∃ B D E F : Polynomial ℤ, ∃ Dj Ej Fj : ℕ → Polynomial ℤ,
    (∀ m, bp.coeff (3*m+1) = -B.coeff m) ∧ (∀ k ≤ 3*n^2, bp.coeff (3*n^2-k) = bp.coeff k) ∧
    B = x*(1+x^n)*D+E ∧ D.natDegree ≤ N ∧ E.natDegree ≤ N ∧
    (∀ m ≤ N, D.coeff (N-m) = D.coeff m ∧ E.coeff (N-m) = F.coeff m) ∧
    (∀ m < n, 0 ≤ D.coeff m ∧ 0 ≤ E.coeff m ∧ 0 ≤ F.coeff m) ∧
    (∀ m, n ≤ m → 2*m ≤ N → ∃ r, r0 < r ∧ r ≤ 1 ∧ ∑ k ∈ Ico 2 n, (k:ℝ)*(2*r^(2*k)+r^k)/(1+r^k+r^(2*k)) = m) ∧
    D = ∑ j ∈ range K, Dj j ∧ E = ∑ j ∈ range K, Ej j ∧ F = ∑ j ∈ range K, Fj j ∧
    (∀ q, ev (Dj 0) q = P0 q ∧ ev (Ej 0) q = P0 q ∧ ev (Fj 0) q = P0 q) ∧
    (∀ j, 1 ≤ j → j ≤ jE → ∀ q, ev (Fj j) q = q^(3*j)*ev (Ej j) q ∧
      ev (Dj j) q * L j q = ev (Dj (j-1)) q * (U j q * (1-q^(3*j+1))) ∧
      ev (Ej j) q * L j q = ev (Ej (j-1)) q * (U j q * (1-q^(3*j-2)))) ∧
    (∀ r θ : ℝ, r0 < r → r ≤ 1 → let q : ℂ := r * Complex.exp (I*θ)
      S Dj 0 (jD+1) q ≤ 1185/1000 * ‖P0 r‖ * T jD r q ∧ S Ej 0 (jE+1) q ≤ 144/100 * ‖P0 r‖ * T jE r q ∧
      M * S Dj (jD+1) K q / ‖P0 r‖ ≤ 4/1000 ∧ M * S Ej (jE+1) K q / ‖P0 r‖ ≤ 50/1000 ∧
      M * S Fj (jE+1) K q / ‖P0 r‖ ≤ 50/1000)

namespace Assembly

lemma nat_log2_bounds {n : ℕ} (hn : 7000 < n) :
    let L := Nat.log 2 n
    12 ≤ L ∧
    1000 * (6 * L + 2) < 12 * n ∧
    1000 * (6 * (L + 2) + 2) < 13 * n ∧
    10000 * (3 * L + 2) ^ 2 ≤ 2063 * n ∧
    10000 * (3 * (L + 2) + 2) ^ 2 ≤ 2766 * n := by
  intro L
  have h2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hL12 : 12 ≤ L := by
    have : Nat.log 2 4096 ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
    have h12 : Nat.log 2 4096 = 12 := by decide
    omega
  have hind1 : ∀ k : ℕ, 13 ≤ k → 1000 * (6 * k + 14) < 13 * 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  have hind2 : ∀ k : ℕ, 13 ≤ k → 1000 * (6 * k + 2) < 12 * 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  have hind3 : ∀ k : ℕ, 13 ≤ k → 10000 * (3 * k + 2) ^ 2 ≤ 2063 * 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ]
      have hstep : (3 * (m + 1) + 2) ^ 2 ≤ 2 * (3 * m + 2) ^ 2 := by nlinarith
      calc 10000 * (3 * (m + 1) + 2) ^ 2 ≤ 10000 * (2 * (3 * m + 2) ^ 2) := Nat.mul_le_mul_left _ hstep
        _ = 2 * (10000 * (3 * m + 2) ^ 2) := by ring
        _ ≤ 2 * (2063 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
        _ = 2063 * (2 ^ m * 2) := by ring
  have hind4 : ∀ k : ℕ, 13 ≤ k → 10000 * (3 * k + 8) ^ 2 ≤ 2766 * 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ]
      have hstep : (3 * (m + 1) + 8) ^ 2 ≤ 2 * (3 * m + 8) ^ 2 := by nlinarith
      calc 10000 * (3 * (m + 1) + 8) ^ 2 ≤ 10000 * (2 * (3 * m + 8) ^ 2) := Nat.mul_le_mul_left _ hstep
        _ = 2 * (10000 * (3 * m + 8) ^ 2) := by ring
        _ ≤ 2 * (2766 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
        _ = 2766 * (2 ^ m * 2) := by ring
  refine ⟨hL12, ?_, ?_, ?_, ?_⟩
  · by_cases h12 : L = 12
    · rw [h12]; omega
    · exact lt_of_lt_of_le (hind2 L (by omega)) (Nat.mul_le_mul_left 12 h2L)
  · by_cases h12 : L = 12
    · rw [h12]; omega
    · exact lt_of_lt_of_le (by simpa [show 6 * (L + 2) + 2 = 6 * L + 14 by omega] using hind1 L (by omega))
        (Nat.mul_le_mul_left 13 h2L)
  · by_cases h12 : L = 12
    · rw [h12]; omega
    · exact le_trans (hind3 L (by omega)) (Nat.mul_le_mul_left 2063 h2L)
  · by_cases h12 : L = 12
    · rw [h12]; omega
    · exact le_trans (by simpa [show 3 * (L + 2) + 2 = 3 * L + 8 by omega] using hind4 L (by omega))
        (Nat.mul_le_mul_left 2766 h2L)


lemma integral_exp_I_int_mul (k : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * θ) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast; ring
  · have hne : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hint := integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hne
    have hfun : (fun θ : ℝ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
        (fun θ : ℝ => Complex.exp ((Complex.I * (k : ℂ)) * (θ : ℂ))) := rfl
    rw [hfun, hint]
    have heq : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : Complex.I * (k : ℂ) * (Real.pi : ℂ) -
          Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub, hdiff,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [heq, sub_self, zero_div]

theorem poly_coeff_eq_circle_integral (P : Polynomial ℤ) (m : ℕ) (r : ℝ) (hr : 0 < r) :
    ((P.coeff m : ℤ) : ℂ) =
      ((r : ℂ) ^ m)⁻¹ / (2 * Real.pi) *
        ∫ θ in (-Real.pi)..Real.pi,
          Polynomial.aeval ((r : ℂ) * Complex.exp (Complex.I * θ)) P *
            Complex.exp (-Complex.I * (m : ℂ) * θ) := by
  set N := max (P.natDegree + 1) (m + 1)
  have hN1 : P.natDegree < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN2 : m < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hexp : ∀ θ : ℝ,
      Polynomial.aeval ((r : ℂ) * Complex.exp (Complex.I * θ)) P * Complex.exp (-Complex.I * (m : ℂ) * θ) =
      ∑ k ∈ range N, ((P.coeff k : ℤ) : ℂ) * (r : ℂ) ^ k *
        Complex.exp (Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * θ) := by
    intro θ
    rw [Polynomial.aeval_eq_sum_range' hN1, sum_mul]
    apply sum_congr rfl
    intro k _
    rw [zsmul_eq_mul, mul_pow, ← Complex.exp_nat_mul, mul_assoc, mul_assoc, ← Complex.exp_add,
      ← mul_assoc]
    congr 2
    push_cast; ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_exp_I_int_mul]
    rw [sum_eq_single m]
    · simp only [sub_self, ↓reduceIte]
      have hrm : (r : ℂ) ^ m ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr (ne_of_gt hr))
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
        exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      field_simp
    · intro k _ hkm
      rw [if_neg (by omega : ((k : ℤ) - (m : ℤ)) ≠ 0), mul_zero]
    · intro hm'; exact absurd (mem_range.mpr hN2) hm'
  · intro k _
    have hc : Continuous (fun θ : ℝ => ((P.coeff k : ℤ) : ℂ) * (r : ℂ) ^ k *
        Complex.exp (Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ))) := by fun_prop
    exact hc.intervalIntegrable _ _


-- === Master Circle-Integral Positivity Assembly ===

private lemma continuous_aeval_int (P : Polynomial ℤ) :
    Continuous (fun q : ℂ => Polynomial.aeval q P) := by
  have h : (fun q : ℂ => Polynomial.aeval q P) =
      fun q : ℂ => ∑ i ∈ Finset.range (P.natDegree + 1), ((P.coeff i : ℤ) : ℂ) * q ^ i := by
    ext q
    rw [Polynomial.aeval_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [zsmul_eq_mul]
  rw [h]
  exact continuous_finsetSum _ fun _ _ => by fun_prop

private lemma g_le_two_ninths_cube (n : ℕ) {r : ℝ} (hr0 : 0 < r) :
    ∑ k ∈ Finset.Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) /
      (1 + r ^ k + r ^ (2 * k)) ^ 2 ≤ (2 / 9 : ℝ) * (n : ℝ) ^ 3 := by
  have hterm : ∀ k ∈ Finset.Ico 2 n,
      (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2 ≤
        (2 / 3 : ℝ) * (k : ℝ) ^ 2 := fun k _ => by
    have hpow : r ^ (2 * k) = (r ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
    set t := r ^ k
    have ht0 : 0 ≤ t := pow_nonneg (le_of_lt hr0) k
    have hrat : t * (1 + 4 * t + t ^ 2) / (1 + t + t ^ 2) ^ 2 ≤ 2 / 3 := by
      rw [div_le_iff₀ (by positivity)]
      have hid : (2 / 3 : ℝ) * (1 + t + t ^ 2) ^ 2 - t * (1 + 4 * t + t ^ 2) =
          (1 / 3) * (1 - t) ^ 2 * (2 + 5 * t + 2 * t ^ 2) := by ring
      have hnn : 0 ≤ (1 / 3 : ℝ) * (1 - t) ^ 2 * (2 + 5 * t + 2 * t ^ 2) := by positivity
      linarith only [hid, hnn]
    rw [hpow]
    calc (k : ℝ) ^ 2 * t * (1 + 4 * t + t ^ 2) / (1 + t + t ^ 2) ^ 2
        = (t * (1 + 4 * t + t ^ 2) / (1 + t + t ^ 2) ^ 2) * (k : ℝ) ^ 2 := by ring
      _ ≤ (2 / 3 : ℝ) * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hrat (sq_nonneg _)
  have hsum_sq : ∀ N : ℕ, ∑ k ∈ Finset.Ico 2 N, (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 / 3 := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      by_cases hm : 2 ≤ m
      · rw [Finset.sum_Ico_succ_top hm]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        push_cast
        nlinarith only [ih, hm0]
      · have hemp : Finset.Ico 2 (m + 1) = ∅ := Finset.Ico_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        positivity
  calc ∑ k ∈ Finset.Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
      ≤ ∑ k ∈ Finset.Ico 2 n, (2 / 3 : ℝ) * (k : ℝ) ^ 2 := Finset.sum_le_sum hterm
    _ = (2 / 3 : ℝ) * ∑ k ∈ Finset.Ico 2 n, (k : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (2 / 3 : ℝ) * ((n : ℝ) ^ 3 / 3) := mul_le_mul_of_nonneg_left (hsum_sq n) (by norm_num)
    _ = (2 / 9 : ℝ) * (n : ℝ) ^ 3 := by ring

set_option maxHeartbeats 600000 in
private lemma coeff_nonneg_of_saddle (h1 : H1) (h2 : H2) {n m : ℕ} (hn : 7000 < n) (isD : Bool) {r : ℝ}
    (hr0 : Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ))) < r) (hr1 : r ≤ 1)
    (hsaddle : ∑ k ∈ Finset.Ico 2 n, (k : ℝ) * (2 * r ^ (2 * k) + r ^ k) / (1 + r ^ k + r ^ (2 * k)) = (m : ℝ))
    {P : Polynomial ℤ} {Pj : ℕ → Polynomial ℤ}
    (hP_eq : P = ∑ j ∈ Finset.range ((n - 1) / 3 + 1), Pj j)
    (hPj0 : ∀ q : ℂ, Polynomial.aeval q (Pj 0) = ∏ k ∈ Finset.Ico 2 n, (1 + q ^ k + q ^ (2 * k)))
    (heps1 :
      let j0 := if isD then Nat.log 2 n else Nat.log 2 n + 2
      let lam := ∑ k ∈ Finset.Icc 1 n, r ^ k
      let θ0 := r / (3 * lam)
      let g := ∑ k ∈ Finset.Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
      let P0 : ℂ → ℂ := fun q => ∏ k ∈ Finset.Ico 2 n, (1 + q ^ k + q ^ (2 * k))
      Real.sqrt (g / (2 * Real.pi)) *
        ∑ j ∈ Finset.Icc 1 j0, ∫ θ in (-θ0)..θ0,
          ‖Polynomial.aeval ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) (Pj j) / P0 (r : ℂ)‖ <
        if isD then 197 / 1000 else 47 / 1000)
    (htail :
      let j0 := if isD then Nat.log 2 n else Nat.log 2 n + 2
      let P0 : ℂ → ℂ := fun q => ∏ k ∈ Finset.Ico 2 n, (1 + q ^ k + q ^ (2 * k))
      ∀ θ : ℝ, let q : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
        ∑ j ∈ Finset.Icc 0 j0, ‖Polynomial.aeval q (Pj j)‖ ≤
          (if isD then (1185 / 1000 : ℝ) else 144 / 100) * ‖P0 (r : ℂ)‖ *
          ∏ k ∈ Finset.Ico (3 * j0 + 2) (n - 3 * j0), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k)))
    (hrem :
      let j0 := if isD then Nat.log 2 n else Nat.log 2 n + 2
      let K := (n - 1) / 3 + 1
      let P0 : ℂ → ℂ := fun q => ∏ k ∈ Finset.Ico 2 n, (1 + q ^ k + q ^ (2 * k))
      ∀ θ : ℝ, let q : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
        Real.sqrt (2 * Real.pi * ((2 / 9 : ℝ) * (n : ℝ) ^ 3)) *
          (∑ j ∈ Finset.Ico (j0 + 1) K, ‖Polynomial.aeval q (Pj j)‖) / ‖P0 (r : ℂ)‖ ≤
          if isD then 4 / 1000 else 50 / 1000) :
    0 ≤ P.coeff m := by
  set j0 := if isD then Nat.log 2 n else Nat.log 2 n + 2
  set K := (n - 1) / 3 + 1
  set lam := ∑ k ∈ Finset.Icc 1 n, r ^ k
  set θ0 := r / (3 * lam)
  set g := ∑ k ∈ Finset.Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
  let P0 : ℂ → ℂ := fun q => ∏ k ∈ Finset.Ico 2 n, (1 + q ^ k + q ^ (2 * k))
  let qf : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hr_pos : 0 < r := lt_trans (Real.exp_pos _) hr0
  have h1_n := h1 n hn r hr0 hr1
  have hlam_gt : (77 : ℝ) < lam := h1_n.1.1
  have hlam_pos : 0 < lam := by linarith only [hlam_gt]
  have hθ0_pos : 0 < θ0 := div_pos hr_pos (mul_pos (by norm_num) hlam_pos)
  have hθ0_lt_pi : θ0 < Real.pi := by
    have h1' : θ0 ≤ 1 / (3 * 77) := by
      dsimp only [θ0]
      rw [div_le_div_iff₀ (mul_pos (by norm_num) hlam_pos) (by norm_num)]
      nlinarith only [hr1, hlam_gt]
    linarith only [h1', Real.pi_gt_three]
  have hg_pos : 0 < g := h1_n.1.2
  have hg_ub : g ≤ (2 / 9 : ℝ) * (n : ℝ) ^ 3 := g_le_two_ninths_cube n hr_pos
  have hP0R_pos : 0 < ∏ k ∈ Finset.Ico 2 n, (1 + r ^ k + r ^ (2 * k)) :=
    Finset.prod_pos fun _ _ => by positivity
  have hP0r_eq : P0 (r : ℂ) = ((∏ k ∈ Finset.Ico 2 n, (1 + r ^ k + r ^ (2 * k)) : ℝ) : ℂ) := by
    dsimp only [P0]; push_cast; rfl
  have hP0r_norm : ‖P0 (r : ℂ)‖ = ∏ k ∈ Finset.Ico 2 n, (1 + r ^ k + r ^ (2 * k)) := by
    rw [hP0r_eq, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hP0R_pos)]
  have hlb := nat_log2_bounds hn
  have hj0_lt_K : j0 + 1 ≤ K := by
    dsimp only [j0, K]; cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  set P0R := ∏ k ∈ Finset.Ico 2 n, (1 + r ^ k + r ^ (2 * k))
  set sc : ℝ := r ^ m * Real.sqrt (2 * Real.pi * g) / P0R
  have hsc_pos : 0 < sc := by dsimp only [sc]; positivity
  have hsqrt_div : Real.sqrt (2 * Real.pi * g) / (2 * Real.pi) = Real.sqrt (g / (2 * Real.pi)) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    calc Real.sqrt (2 * Real.pi * g) / (2 * Real.pi)
        = Real.sqrt (2 * Real.pi * g) / Real.sqrt ((2 * Real.pi) ^ 2) := by rw [Real.sqrt_sq (le_of_lt h2pi)]
      _ = Real.sqrt ((2 * Real.pi * g) / (2 * Real.pi) ^ 2) := (Real.sqrt_div (by positivity) _).symm
      _ = Real.sqrt (g / (2 * Real.pi)) := by congr 1; field_simp [ne_of_gt h2pi]
  have hcircle : ((sc * (P.coeff m : ℝ) : ℝ) : ℂ) =
      ((Real.sqrt (g / (2 * Real.pi)) : ℝ) : ℂ) *
        ∫ θ in (-Real.pi)..Real.pi,
          (Polynomial.aeval (qf θ) P / P0 (r : ℂ)) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := by
    have hc := poly_coeff_eq_circle_integral P m r hr_pos
    have hmul := congrArg (fun z : ℂ => ((sc : ℝ) : ℂ) * z) hc
    have hL : ((sc : ℝ) : ℂ) * ((P.coeff m : ℤ) : ℂ) = ((sc * (P.coeff m : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hL] at hmul; rw [hmul]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro θ _; dsimp only
    have hrm : (r : ℂ) ^ m ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos))
    have h2piC : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hP0R_neC : (P0R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hP0R_pos)
    have hcoef : ((sc : ℝ) : ℂ) * (((r : ℂ) ^ m)⁻¹ / (2 * Real.pi)) =
        ((Real.sqrt (g / (2 * Real.pi)) : ℝ) : ℂ) / P0 (r : ℂ) := by
      rw [hP0r_eq, ← hsqrt_div]
      dsimp only [sc, P0R]
      push_cast
      field_simp [hrm, h2piC, hP0R_neC]
    calc ((sc : ℝ) : ℂ) * (((r : ℂ) ^ m)⁻¹ / (2 * Real.pi) *
          (Polynomial.aeval (qf θ) P * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))))
        = (((sc : ℝ) : ℂ) * (((r : ℂ) ^ m)⁻¹ / (2 * Real.pi))) *
          (Polynomial.aeval (qf θ) P * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) := by ring
      _ = (((Real.sqrt (g / (2 * Real.pi)) : ℝ) : ℂ) / P0 (r : ℂ)) *
          (Polynomial.aeval (qf θ) P * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) := by rw [hcoef]
      _ = ((Real.sqrt (g / (2 * Real.pi)) : ℝ) : ℂ) *
          (Polynomial.aeval (qf θ) P / P0 (r : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) := by ring
  let Fsmall : ℝ → ℂ := fun θ =>
    ((∑ j ∈ Finset.Icc 0 j0, Polynomial.aeval (qf θ) (Pj j)) / P0 (r : ℂ)) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))
  let Frem : ℝ → ℂ := fun θ =>
    ((∑ j ∈ Finset.Ico (j0 + 1) K, Polynomial.aeval (qf θ) (Pj j)) / P0 (r : ℂ)) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))
  have hP_split : ∀ θ : ℝ,
      (Polynomial.aeval (qf θ) P / P0 (r : ℂ)) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) =
        Fsmall θ + Frem θ := fun θ => by
    dsimp only [Fsmall, Frem]
    have hsum : Polynomial.aeval (qf θ) P =
        (∑ j ∈ Finset.Icc 0 j0, Polynomial.aeval (qf θ) (Pj j)) +
        (∑ j ∈ Finset.Ico (j0 + 1) K, Polynomial.aeval (qf θ) (Pj j)) := by
      rw [hP_eq, map_sum]
      have hunion : Finset.range K = Finset.Icc 0 j0 ∪ Finset.Ico (j0 + 1) K := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.Icc 0 j0) (Finset.Ico (j0 + 1) K) :=
        Finset.disjoint_left.mpr fun j h1' h2' => by simp only [Finset.mem_Icc, Finset.mem_Ico] at h1' h2'; omega
      rw [hunion, Finset.sum_union hdisj]
    rw [hsum]; ring
  have hqf_cont : Continuous qf := by dsimp only [qf]; fun_prop
  have hFsmall_cont : Continuous Fsmall :=
    (((continuous_finsetSum _ fun j _ => (continuous_aeval_int (Pj j)).comp hqf_cont).div_const _).mul (by fun_prop))
  have hFrem_cont : Continuous Frem :=
    (((continuous_finsetSum _ fun j _ => (continuous_aeval_int (Pj j)).comp hqf_cont).div_const _).mul (by fun_prop))
  let F0 : ℝ → ℂ := fun θ => (P0 (qf θ) / P0 (r : ℂ)) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))
  let F1 : ℝ → ℂ := fun θ =>
    ((∑ j ∈ Finset.Icc 1 j0, Polynomial.aeval (qf θ) (Pj j)) / P0 (r : ℂ)) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))
  have hFsmall_eq : ∀ θ : ℝ, Fsmall θ = F0 θ + F1 θ := fun θ => by
    dsimp only [Fsmall, F0, F1]
    have hIcc : Finset.Icc 0 j0 = insert 0 (Finset.Icc 1 j0) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), hPj0]; ring
  have hF0_cont : Continuous F0 := by
    have h0eq : F0 = fun θ => (Polynomial.aeval (qf θ) (Pj 0) / P0 (r : ℂ)) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := by
      ext θ; dsimp only [F0]; rw [hPj0]
    rw [h0eq]
    exact (((continuous_aeval_int (Pj 0)).comp hqf_cont).div_const _).mul (by fun_prop)
  have hF1_cont : Continuous F1 :=
    (((continuous_finsetSum _ fun j _ => (continuous_aeval_int (Pj j)).comp hqf_cont).div_const _).mul (by fun_prop))
  let cG : ℂ := ((Real.sqrt (g / (2 * Real.pi)) : ℝ) : ℂ)
  let I0 : ℂ := cG * ∫ θ in (-θ0)..θ0, F0 θ
  let I1 : ℂ := cG * ∫ θ in (-θ0)..θ0, F1 θ
  let I2 : ℂ := cG * ((∫ θ in (-Real.pi)..(-θ0), Fsmall θ) + (∫ θ in θ0..Real.pi, Fsmall θ))
  let I3 : ℂ := cG * ∫ θ in (-Real.pi)..Real.pi, Frem θ
  have hdecomp : ((sc * (P.coeff m : ℝ) : ℝ) : ℂ) - 1 = (I0 - 1) + I1 + I2 + I3 := by
    rw [hcircle]
    have hadd1 : ∫ θ in (-Real.pi)..Real.pi,
          (Polynomial.aeval (qf θ) P / P0 (r : ℂ)) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) =
        (∫ θ in (-Real.pi)..Real.pi, Fsmall θ) + (∫ θ in (-Real.pi)..Real.pi, Frem θ) := by
      rw [← intervalIntegral.integral_add (hFsmall_cont.intervalIntegrable _ _) (hFrem_cont.intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun θ _ => hP_split θ
    have hsplit3 : ∫ θ in (-Real.pi)..Real.pi, Fsmall θ =
        (∫ θ in (-Real.pi)..(-θ0), Fsmall θ) + (∫ θ in (-θ0)..θ0, Fsmall θ) + (∫ θ in θ0..Real.pi, Fsmall θ) := by
      have h1' := intervalIntegral.integral_add_adjacent_intervals
        (hFsmall_cont.intervalIntegrable (μ := volume) (-Real.pi) (-θ0))
        (hFsmall_cont.intervalIntegrable (μ := volume) (-θ0) θ0)
      have h2' := intervalIntegral.integral_add_adjacent_intervals
        (hFsmall_cont.intervalIntegrable (μ := volume) (-Real.pi) θ0)
        (hFsmall_cont.intervalIntegrable (μ := volume) θ0 Real.pi)
      rw [← h2', ← h1']
    have hmid : ∫ θ in (-θ0)..θ0, Fsmall θ = (∫ θ in (-θ0)..θ0, F0 θ) + (∫ θ in (-θ0)..θ0, F1 θ) := by
      rw [← intervalIntegral.integral_add (hF0_cont.intervalIntegrable _ _) (hF1_cont.intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun θ _ => hFsmall_eq θ
    rw [hadd1, hsplit3, hmid]
    dsimp only [I0, I1, I2, I3, cG]; ring
  have hI0 : ‖I0 - 1‖ < 544 / 1000 := h1_n.2.1 m hsaddle
  have hI1 : ‖I1‖ < if isD then 197 / 1000 else 47 / 1000 := by
    dsimp only [I1, cG]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have htri : ‖∫ θ in (-θ0)..θ0, F1 θ‖ ≤
        ∑ j ∈ Finset.Icc 1 j0, ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval (qf θ) (Pj j) / P0 (r : ℂ)‖ := by
      calc ‖∫ θ in (-θ0)..θ0, F1 θ‖
          ≤ ∫ θ in (-θ0)..θ0, ‖F1 θ‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith only [hθ0_pos])
        _ ≤ ∫ θ in (-θ0)..θ0, ∑ j ∈ Finset.Icc 1 j0, ‖Polynomial.aeval (qf θ) (Pj j) / P0 (r : ℂ)‖ := by
            apply intervalIntegral.integral_mono_on (by linarith only [hθ0_pos])
              (continuous_norm.comp hF1_cont |>.intervalIntegrable _ _)
              ((continuous_finsetSum _ fun j _ => continuous_norm.comp (((continuous_aeval_int (Pj j)).comp hqf_cont).div_const _)).intervalIntegrable _ _)
            intro θ _
            dsimp only [F1, Function.comp_apply]
            have hexp1 : ‖Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))‖ = 1 := by
              rw [show -Complex.I * (m : ℂ) * (θ : ℂ) = (((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, hexp1, mul_one, Finset.sum_div]
            exact norm_sum_le _ _
        _ = ∑ j ∈ Finset.Icc 1 j0, ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval (qf θ) (Pj j) / P0 (r : ℂ)‖ :=
            intervalIntegral.integral_finsetSum fun j _ =>
              (continuous_norm.comp (((continuous_aeval_int (Pj j)).comp hqf_cont).div_const _)).intervalIntegrable _ _
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)) heps1
  have hI2 : ‖I2‖ ≤ (if isD then (1185 / 1000 : ℝ) else 144 / 100) * (if isD then 198 / 1000 else 211 / 1000) := by
    let G : ℝ → ℝ := fun θ =>
      ∏ k ∈ Finset.Ico (3 * j0 + 2) (n - 3 * j0), ‖(1 : ℂ) + qf θ ^ k + qf θ ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k))
    have hG_cont : Continuous G := continuous_finsetProd _ fun _ _ => (continuous_norm.comp (by dsimp only [qf]; fun_prop)).div_const _
    have hG_even : ∀ θ : ℝ, G (-θ) = G θ := fun θ => by
      dsimp only [G]
      apply Finset.prod_congr rfl; intro k _
      congr 1
      have hconj : starRingEnd ℂ (qf θ) = qf (-θ) := by
        dsimp only [qf]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
        congr 2; push_cast; ring
      have hterm : (1 : ℂ) + qf (-θ) ^ k + qf (-θ) ^ (2 * k) =
          starRingEnd ℂ ((1 : ℂ) + qf θ ^ k + qf θ ^ (2 * k)) := by
        rw [map_add, map_add, map_one, map_pow, map_pow, hconj]
      rw [hterm, Complex.norm_conj]
    have hFsmall_bd : ∀ θ : ℝ, ‖Fsmall θ‖ ≤ (if isD then (1185 / 1000 : ℝ) else 144 / 100) * G θ := fun θ => by
      dsimp only [Fsmall]
      have hexp1 : ‖Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))‖ = 1 := by
        rw [show -Complex.I * (m : ℂ) * (θ : ℂ) = (((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp1, mul_one, norm_div]
      rw [div_le_iff₀ (by rw [hP0r_norm]; exact hP0R_pos)]
      have h1' := le_trans (norm_sum_le _ _) (htail θ)
      have heq : (if isD then (1185 / 1000 : ℝ) else 144 / 100) * ‖P0 (r : ℂ)‖ * G θ =
          (if isD then (1185 / 1000 : ℝ) else 144 / 100) * G θ * ‖P0 (r : ℂ)‖ := by ring
      linarith only [h1', heq]
    have hneg_int : ‖∫ θ in (-Real.pi)..(-θ0), Fsmall θ‖ ≤
        (if isD then (1185 / 1000 : ℝ) else 144 / 100) * ∫ θ in θ0..Real.pi, G θ := by
      calc ‖∫ θ in (-Real.pi)..(-θ0), Fsmall θ‖
          ≤ ∫ θ in (-Real.pi)..(-θ0), ‖Fsmall θ‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith only [hθ0_lt_pi])
        _ ≤ ∫ θ in (-Real.pi)..(-θ0), (if isD then (1185 / 1000 : ℝ) else 144 / 100) * G θ :=
            intervalIntegral.integral_mono_on (by linarith only [hθ0_lt_pi])
              ((continuous_norm.comp hFsmall_cont).intervalIntegrable _ _)
              ((continuous_const.mul hG_cont).intervalIntegrable _ _) (fun θ _ => hFsmall_bd θ)
        _ = (if isD then (1185 / 1000 : ℝ) else 144 / 100) * ∫ θ in (-Real.pi)..(-θ0), G θ :=
            intervalIntegral.integral_const_mul _ _
        _ = (if isD then (1185 / 1000 : ℝ) else 144 / 100) * ∫ θ in θ0..Real.pi, G θ := by
            congr 1
            have h1' := intervalIntegral.integral_comp_neg (f := G) (a := -Real.pi) (b := -θ0)
            simp only [neg_neg] at h1'
            rw [← h1']
            exact intervalIntegral.integral_congr fun θ _ => (hG_even θ).symm
    have hpos_int : ‖∫ θ in θ0..Real.pi, Fsmall θ‖ ≤
        (if isD then (1185 / 1000 : ℝ) else 144 / 100) * ∫ θ in θ0..Real.pi, G θ := by
      calc ‖∫ θ in θ0..Real.pi, Fsmall θ‖
          ≤ ∫ θ in θ0..Real.pi, ‖Fsmall θ‖ :=
            intervalIntegral.norm_integral_le_integral_norm (le_of_lt hθ0_lt_pi)
        _ ≤ ∫ θ in θ0..Real.pi, (if isD then (1185 / 1000 : ℝ) else 144 / 100) * G θ :=
            intervalIntegral.integral_mono_on (le_of_lt hθ0_lt_pi)
              ((continuous_norm.comp hFsmall_cont).intervalIntegrable _ _)
              ((continuous_const.mul hG_cont).intervalIntegrable _ _) (fun θ _ => hFsmall_bd θ)
        _ = (if isD then (1185 / 1000 : ℝ) else 144 / 100) * ∫ θ in θ0..Real.pi, G θ :=
            intervalIntegral.integral_const_mul _ _
    have hsec11 := h2 n hn isD r hr0 hr1
    dsimp only at hsec11
    dsimp only [I2, cG]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (g / (2 * Real.pi)) * ‖(∫ θ in (-Real.pi)..(-θ0), Fsmall θ) + ∫ θ in θ0..Real.pi, Fsmall θ‖
        ≤ Real.sqrt (g / (2 * Real.pi)) * (‖∫ θ in (-Real.pi)..(-θ0), Fsmall θ‖ + ‖∫ θ in θ0..Real.pi, Fsmall θ‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (g / (2 * Real.pi)) *
            ((if isD then (1185 / 1000 : ℝ) else 144 / 100) * (2 * ∫ θ in θ0..Real.pi, G θ)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          linarith only [hneg_int, hpos_int]
      _ = (if isD then (1185 / 1000 : ℝ) else 144 / 100) * (Real.sqrt (g / (2 * Real.pi)) * (2 * ∫ θ in θ0..Real.pi, G θ)) := by ring
      _ ≤ (if isD then (1185 / 1000 : ℝ) else 144 / 100) * (if isD then 198 / 1000 else 211 / 1000) :=
          mul_le_mul_of_nonneg_left hsec11 (by cases isD <;> norm_num)
  have hI3 : ‖I3‖ ≤ if isD then 4 / 1000 else 50 / 1000 := by
    set M := Real.sqrt (2 * Real.pi * ((2 / 9 : ℝ) * (n : ℝ) ^ 3))
    have hM_pos : 0 < M := Real.sqrt_pos.mpr (by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity)
    set B : ℝ := if isD then 4 / 1000 else 50 / 1000
    have hB_nn : 0 ≤ B := by dsimp only [B]; cases isD <;> norm_num
    have hpt : ∀ θ ∈ Set.uIoc (-Real.pi) Real.pi, ‖Frem θ‖ ≤ B / M := fun θ _ => by
      dsimp only [Frem]
      have hexp1 : ‖Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))‖ = 1 := by
        rw [show -Complex.I * (m : ℂ) * (θ : ℂ) = (((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp1, mul_one, norm_div]
      have h1' : ‖∑ j ∈ Finset.Ico (j0 + 1) K, Polynomial.aeval (qf θ) (Pj j)‖ / ‖P0 (r : ℂ)‖ ≤
          (∑ j ∈ Finset.Ico (j0 + 1) K, ‖Polynomial.aeval (qf θ) (Pj j)‖) / ‖P0 (r : ℂ)‖ :=
        div_le_div_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
      have h2' : (∑ j ∈ Finset.Ico (j0 + 1) K, ‖Polynomial.aeval (qf θ) (Pj j)‖) / ‖P0 (r : ℂ)‖ ≤ B / M := by
        rw [le_div_iff₀ hM_pos, mul_comm, ← mul_div_assoc]
        exact hrem θ
      exact le_trans h1' h2'
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
      rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
    rw [hlen] at hint
    have hsqrt_le : Real.sqrt (g / (2 * Real.pi)) * (2 * Real.pi) ≤ M := by
      have heq : Real.sqrt (g / (2 * Real.pi)) * (2 * Real.pi) = Real.sqrt (2 * Real.pi * g) := by
        rw [← hsqrt_div, div_mul_cancel₀ _ (by positivity)]
      rw [heq]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg_ub (by positivity))
    dsimp only [I3, cG]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (g / (2 * Real.pi)) * ‖∫ θ in (-Real.pi)..Real.pi, Frem θ‖
        ≤ Real.sqrt (g / (2 * Real.pi)) * (B / M * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint (Real.sqrt_nonneg _)
      _ = (Real.sqrt (g / (2 * Real.pi)) * (2 * Real.pi)) * (B / M) := by ring
      _ ≤ M * (B / M) := mul_le_mul_of_nonneg_right hsqrt_le (div_nonneg hB_nn (le_of_lt hM_pos))
      _ = B := mul_div_cancel₀ B (ne_of_gt hM_pos)
  have hnorm_lt : ‖((sc * (P.coeff m : ℝ) : ℝ) : ℂ) - 1‖ < 1 := by
    rw [hdecomp]
    have htri : ‖(I0 - 1) + I1 + I2 + I3‖ ≤ ‖I0 - 1‖ + ‖I1‖ + ‖I2‖ + ‖I3‖ := by
      calc ‖(I0 - 1) + I1 + I2 + I3‖
          ≤ ‖(I0 - 1) + I1 + I2‖ + ‖I3‖ := norm_add_le _ _
        _ ≤ (‖(I0 - 1) + I1‖ + ‖I2‖) + ‖I3‖ := by gcongr; exact norm_add_le _ _
        _ ≤ (‖I0 - 1‖ + ‖I1‖ + ‖I2‖) + ‖I3‖ := by gcongr; exact norm_add_le _ _
    cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte] at hI1 hI2 hI3 <;> linarith only [htri, hI0, hI1, hI2, hI3]
  have habs : |sc * (P.coeff m : ℝ) - 1| < 1 := by
    have heq : ((sc * (P.coeff m : ℝ) : ℝ) : ℂ) - 1 = (((sc * (P.coeff m : ℝ) - 1 : ℝ) : ℂ)) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs] at hnorm_lt
    exact hnorm_lt
  have hpos_prod : 0 < sc * (P.coeff m : ℝ) := by linarith only [(abs_lt.mp habs).1]
  have hpos_coeff : (0 : ℝ) < (P.coeff m : ℝ) := by
    by_contra hle; push Not at hle
    have : sc * (P.coeff m : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hsc_pos) hle
    linarith only [hpos_prod, this]
  exact_mod_cast le_of_lt hpos_coeff

end Assembly

open Assembly in
theorem main : H1 → H2 → H3 → OMA.R_mo_29233_R1.H2 := by
  intro h1 h2 h3 n k hn hk hndiv
  obtain ⟨B, D, E, F, Dj, Ej, Fj, hbpB, hbpPal, hB_eq, hDdeg, hEdeg, hpal, hhead, hsaddle,
    hD_sum, hE_sum, hF_sum, h0_eq, hratios, hbounds⟩ := h3 n hn
  set jD := Nat.log 2 n
  set jE := Nat.log 2 n + 2
  set N := n ^ 2 - n - 2
  have hlb := nat_log2_bounds hn
  have hjD_bd : 1000 * (2 * jD + 1) < 6 * n := by dsimp only [jD]; omega
  have hjE_bd : 1000 * (2 * jE + 1) < 6 * n := by dsimp only [jE]; omega
  have hhalf_nonneg : ∀ m : ℕ, 2 * m ≤ N → 0 ≤ D.coeff m ∧ 0 ≤ E.coeff m ∧ 0 ≤ F.coeff m := fun m hm2 => by
    by_cases hmlt : m < n
    · exact hhead m hmlt
    · push Not at hmlt
      obtain ⟨r, hr0, hr1, hrsad⟩ := hsaddle m hmlt hm2
      have h1_r := h1 n hn r hr0 hr1
      have hD_eps1 := h1_r.2.2 jD false (fun j q => Polynomial.aeval q (Dj j)) hjD_bd
        (fun j _ => continuous_aeval_int (Dj j)) (fun q => (h0_eq q).1)
        (fun j hj1 hj2 q => by
          simp only [Bool.false_eq_true, ↓reduceIte]
          have h := (hratios j hj1 (by dsimp only [jD, jE] at hj2 ⊢; omega) q).2.1
          linear_combination h)
      have hE_eps1 := h1_r.2.2 jE true (fun j q => Polynomial.aeval q (Ej j)) hjE_bd
        (fun j _ => continuous_aeval_int (Ej j)) (fun q => (h0_eq q).2.1)
        (fun j hj1 hj2 q => by
          simp only [↓reduceIte]
          have h := (hratios j hj1 hj2 q).2.2
          linear_combination h)
      have hF_eps1 :
          let lam := ∑ k ∈ Finset.Icc 1 n, r ^ k
          let θ0 := r / (3 * lam)
          let g := ∑ k ∈ Finset.Ico 2 n, (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
          let P0 : ℂ → ℂ := fun q => ∏ k ∈ Finset.Ico 2 n, (1 + q ^ k + q ^ (2 * k))
          Real.sqrt (g / (2 * Real.pi)) *
            ∑ j ∈ Finset.Icc 1 jE, ∫ θ in (-θ0)..θ0,
              ‖Polynomial.aeval ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) (Fj j) / P0 (r : ℂ)‖ < 47 / 1000 := by
        intro lam θ0 g P0
        have hr_pos : 0 < r := lt_trans (Real.exp_pos _) hr0
        have hlam_pos : 0 < lam := lt_trans (by norm_num) h1_r.1.1
        have hθ0_pos : 0 < θ0 := div_pos hr_pos (mul_pos (by norm_num) hlam_pos)
        have hle : ∑ j ∈ Finset.Icc 1 jE, ∫ θ in (-θ0)..θ0,
              ‖Polynomial.aeval ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) (Fj j) / P0 (r : ℂ)‖ ≤
            ∑ j ∈ Finset.Icc 1 jE, ∫ θ in (-θ0)..θ0,
              ‖Polynomial.aeval ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) (Ej j) / P0 (r : ℂ)‖ := by
          apply Finset.sum_le_sum; intro j hj
          have hj1 := (Finset.mem_Icc.mp hj).1
          have hj2 := (Finset.mem_Icc.mp hj).2
          apply intervalIntegral.integral_mono_on (by linarith only [hθ0_pos])
            ((continuous_norm.comp (((continuous_aeval_int (Fj j)).comp (by fun_prop)).div_const _)).intervalIntegrable _ _)
            ((continuous_norm.comp (((continuous_aeval_int (Ej j)).comp (by fun_prop)).div_const _)).intervalIntegrable _ _)
          intro θ _
          set q : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
          have hqnorm : ‖q‖ = r := by
            dsimp only [q]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos), mul_comm Complex.I,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          have hrj := (hratios j hj1 hj2 q).1
          dsimp only at hrj
          dsimp only [Function.comp_apply]
          rw [show (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) = q from rfl, hrj, norm_div, norm_div, norm_mul, norm_pow, hqnorm]
          apply div_le_div_of_nonneg_right _ (norm_nonneg _)
          have hrp : r ^ (3 * j) ≤ 1 := pow_le_one₀ (le_of_lt hr_pos) hr1
          calc r ^ (3 * j) * ‖Polynomial.aeval q (Ej j)‖
              ≤ 1 * ‖Polynomial.aeval q (Ej j)‖ := mul_le_mul_of_nonneg_right hrp (norm_nonneg _)
            _ = ‖Polynomial.aeval q (Ej j)‖ := one_mul _
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)) hE_eps1
      have hIccD : Finset.Icc 0 jD = Finset.Ico 0 (jD + 1) := by ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have hIccE : Finset.Icc 0 jE = Finset.Ico 0 (jE + 1) := by ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have hF_tail :
          let P0 : ℂ → ℂ := fun q => ∏ k ∈ Finset.Ico 2 n, (1 + q ^ k + q ^ (2 * k))
          ∀ θ : ℝ, let q : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
            ∑ j ∈ Finset.Icc 0 jE, ‖Polynomial.aeval q (Fj j)‖ ≤
              (144 / 100 : ℝ) * ‖P0 (r : ℂ)‖ *
              ∏ k ∈ Finset.Ico (3 * jE + 2) (n - 3 * jE), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k)) := by
        intro P0 θ q
        have hr_pos : 0 < r := lt_trans (Real.exp_pos _) hr0
        have hqnorm : ‖q‖ = r := by
          dsimp only [q]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos), mul_comm Complex.I,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hle : ∑ j ∈ Finset.Icc 0 jE, ‖Polynomial.aeval q (Fj j)‖ ≤
            ∑ j ∈ Finset.Icc 0 jE, ‖Polynomial.aeval q (Ej j)‖ := by
          apply Finset.sum_le_sum; intro j hj
          have hj2 := (Finset.mem_Icc.mp hj).2
          by_cases hj0 : j = 0
          · subst hj0
            have h0q := h0_eq q; dsimp only at h0q
            rw [h0q.2.2, h0q.2.1]
          · have hrj := (hratios j (by omega) hj2 q).1; dsimp only at hrj
            rw [hrj, norm_mul, norm_pow, hqnorm]
            have hrp : r ^ (3 * j) ≤ 1 := pow_le_one₀ (le_of_lt hr_pos) hr1
            calc r ^ (3 * j) * ‖Polynomial.aeval q (Ej j)‖
                ≤ 1 * ‖Polynomial.aeval q (Ej j)‖ := mul_le_mul_of_nonneg_right hrp (norm_nonneg _)
              _ = ‖Polynomial.aeval q (Ej j)‖ := one_mul _
        exact le_trans hle (by rw [hIccE]; exact (hbounds r θ hr0 hr1).2.1)
      refine ⟨?_, ?_, ?_⟩
      · exact coeff_nonneg_of_saddle h1 h2 hn true hr0 hr1 hrsad hD_sum (fun q => (h0_eq q).1)
          hD_eps1 (fun θ => by dsimp only; simp only [↓reduceIte]; rw [show Finset.Icc 0 (Nat.log 2 n) = Finset.Ico 0 (Nat.log 2 n + 1) from hIccD]; exact (hbounds r θ hr0 hr1).1) (fun θ => (hbounds r θ hr0 hr1).2.2.1)
      · exact coeff_nonneg_of_saddle h1 h2 hn false hr0 hr1 hrsad hE_sum (fun q => (h0_eq q).2.1)
          hE_eps1 (fun θ => by dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; rw [show Finset.Icc 0 (Nat.log 2 n + 2) = Finset.Ico 0 (Nat.log 2 n + 2 + 1) from hIccE]; exact (hbounds r θ hr0 hr1).2.1) (fun θ => (hbounds r θ hr0 hr1).2.2.2.1)
      · exact coeff_nonneg_of_saddle h1 h2 hn false hr0 hr1 hrsad hF_sum (fun q => (h0_eq q).2.2)
          hF_eps1 hF_tail (fun θ => (hbounds r θ hr0 hr1).2.2.2.2)
  have hD_all : ∀ m : ℕ, 0 ≤ D.coeff m := fun m => by
    by_cases hdeg : m ≤ N
    · by_cases h2m : 2 * m ≤ N
      · exact (hhalf_nonneg m h2m).1
      · have h := (hpal (N - m) (by omega)).1
        rw [show N - (N - m) = m by omega] at h
        rw [h]; exact (hhalf_nonneg (N - m) (by omega)).1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hDdeg (by omega))]
  have hE_all : ∀ m : ℕ, 0 ≤ E.coeff m := fun m => by
    by_cases hdeg : m ≤ N
    · by_cases h2m : 2 * m ≤ N
      · exact (hhalf_nonneg m h2m).2.1
      · have h := (hpal (N - m) (by omega)).2
        rw [show N - (N - m) = m by omega] at h
        rw [h]; exact (hhalf_nonneg (N - m) (by omega)).2.2
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hEdeg (by omega))]
  have hB_all : ∀ m : ℕ, 0 ≤ B.coeff m := fun m => by
    have hB_exp : B = (Polynomial.X : Polynomial ℤ) ^ 1 * D + Polynomial.X ^ (n + 1) * D + E := by
      rw [hB_eq, pow_one, mul_add, mul_one, add_mul, ← pow_succ']
    rw [hB_exp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
    have h1' : 0 ≤ if 1 ≤ m then D.coeff (m - 1) else 0 := by split_ifs <;> [exact hD_all _; exact le_refl 0]
    have h2' : 0 ≤ if n + 1 ≤ m then D.coeff (m - (n + 1)) else 0 := by split_ifs <;> [exact hD_all _; exact le_refl 0]
    linarith [hE_all m]
  have hmod : k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h1m | h2m
  · have hk_eq : k = 3 * (k / 3) + 1 := by omega
    rw [hk_eq, hbpB]
    linarith [hB_all (k / 3)]
  · rw [← hbpPal k hk]
    have hk_eq : 3 * n ^ 2 - k = 3 * ((3 * n ^ 2 - k) / 3) + 1 := by omega
    rw [hk_eq, hbpB]
    linarith [hB_all ((3 * n ^ 2 - k) / 3)]

end OMA.R_mo_29233_R1_H2_R1
end
