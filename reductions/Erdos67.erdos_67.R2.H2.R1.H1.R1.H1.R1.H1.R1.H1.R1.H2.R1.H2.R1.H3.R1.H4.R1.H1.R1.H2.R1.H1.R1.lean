import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-!
# Reduction of Dyadic Vinogradov–Korobov Prime Exponential Sum
(`...H4.R1.H1.R1.H2.R1.H1`)

Reduces the dyadic prime exponential sum bound
`‖∑_{Z ≤ p ≤ 2Z} p^{-(1 + i t)}‖ ≤ C / (log Z)^2`
(for `Z ≥ Z₀`, `(log Z)^3 ≤ |t|`, `(log |t|)^{6667/10000} ≤ log Z`) to:
1. `H1`: Vinogradov–Korobov zero-free region and `-ζ'/ζ` bound.
2. `H2`: Twisted twice-smoothed Perron identity for `ψ_{2, t}(x)` and pole integral bound.
-/

open scoped BigOperators
open ArithmeticFunction Complex MeasureTheory Filter

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1

/-- Vinogradov–Korobov zero-free region and polynomial `-ζ'/ζ` bound. -/
def H1 : Prop :=
  ∃ (c A : ℝ) (g : ℂ → ℂ), 0 < c ∧ c ≤ 1 / 4 ∧ 0 < A ∧
    (∀ σ τ : ℝ, 1 - c / Real.log (|τ| + 3) ^ (66668 / 100000 : ℝ) ≤ σ → σ ≤ 2 →
      DifferentiableAt ℂ g (σ + Complex.I * τ) ∧
      ‖g (σ + Complex.I * τ)‖ ≤ A * Real.log (|τ| + 3) ^ (9 : ℕ) ∧
      ((σ, τ) ≠ (1, 0) →
        riemannZeta (σ + Complex.I * τ) ≠ 0 ∧
        g (σ + Complex.I * τ) =
          -deriv riemannZeta (σ + Complex.I * τ) / riemannZeta (σ + Complex.I * τ) -
            1 / ((σ + Complex.I * τ) - 1)))

/-- Twisted twice-smoothed Perron identity for `ψ_{2, t}(x)` and pole integral bound. -/
def H2 : Prop :=
  (∀ x σ t : ℝ, 1 ≤ x → 1 < σ → σ ≤ 2 →
    ((1 / 2 : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) * ((x - (n : ℝ) : ℝ) : ℂ) ^ 2) =
      (1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
        (-deriv riemannZeta ((σ : ℂ) + Complex.I * (u + t)) /
          riemannZeta ((σ : ℂ) + Complex.I * (u + t))) *
          (x : ℂ) ^ ((σ : ℂ) + Complex.I * u + 2) /
            (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2))) ∧
  (∀ x σ t : ℝ, 1 ≤ x → 1 < σ → σ ≤ 2 → 1 ≤ |t| →
    ‖(1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ,
        (1 / (((σ : ℂ) + Complex.I * (u + t)) - 1)) *
          (x : ℂ) ^ ((σ : ℂ) + Complex.I * u + 2) /
            (((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2))‖ ≤
      x ^ 3 / |t| ^ 3 + 4 * x ^ 2 / |t|)

section Helpers

private noncomputable def psiT (t x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t)

private noncomputable def psi2T (t x : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) * ((x - (n : ℝ) : ℝ) : ℂ) ^ 2

private lemma diff2_quad_err (r x h : ℝ) (hh : 0 < h) :
    let q : ℝ → ℝ := fun u => if r ≤ u then (1 / 2 : ℝ) * (u - r) ^ 2 else 0
    |(q (x + 2 * h) - 2 * q (x + h) + q x) - (if r ≤ x then h ^ 2 else 0)| ≤
      if x < r ∧ r ≤ x + 2 * h then h ^ 2 else 0 := by
  intro q
  by_cases h1 : r ≤ x
  · have h2 : r ≤ x + h := by linarith
    have h3 : r ≤ x + 2 * h := by linarith
    have hnot : ¬(x < r ∧ r ≤ x + 2 * h) := fun h => by linarith [h.1]
    simp only [q, if_pos h1, if_pos h2, if_pos h3, if_neg hnot]
    have : (1 / 2 : ℝ) * (x + 2 * h - r) ^ 2 - 2 * ((1 / 2 : ℝ) * (x + h - r) ^ 2) +
        (1 / 2 : ℝ) * (x - r) ^ 2 - h ^ 2 = 0 := by ring
    rw [this, abs_zero]
  · by_cases h2 : r ≤ x + h
    · have h3 : r ≤ x + 2 * h := by linarith
      have hin : x < r ∧ r ≤ x + 2 * h := ⟨by linarith, h3⟩
      simp only [q, if_neg h1, if_pos h2, if_pos h3, if_pos hin, sub_zero]
      have hval : (1 / 2 : ℝ) * (x + 2 * h - r) ^ 2 - 2 * ((1 / 2 : ℝ) * (x + h - r) ^ 2) + 0 =
          h ^ 2 - (1 / 2 : ℝ) * (r - x) ^ 2 := by ring
      rw [hval, abs_le]
      have : 0 ≤ r - x := by linarith
      have : r - x ≤ h := by linarith
      constructor <;> nlinarith
    · by_cases h3 : r ≤ x + 2 * h
      · have hin : x < r ∧ r ≤ x + 2 * h := ⟨by linarith, h3⟩
        simp only [q, if_neg h1, if_neg h2, if_pos h3, if_pos hin, sub_zero]
        have : 0 ≤ x + 2 * h - r := by linarith
        have : x + 2 * h - r ≤ h := by linarith
        rw [abs_le]; constructor <;> nlinarith
      · have hnot : ¬(x < r ∧ r ≤ x + 2 * h) := fun h => h3 h.2
        simp only [q, if_neg h1, if_neg h2, if_neg h3, if_neg hnot]; simp

/-- Unsmoothing bound for complex `psiT` from `psi2T`. -/
private lemma norm_psiT_le_diff2 {t x h : ℝ} (hx : 2 ≤ x) (hh : 0 < h) (hhx : 2 * h ≤ x) :
    ‖psiT t x‖ ≤ ‖psi2T t (x + 2 * h) - 2 * psi2T t (x + h) + psi2T t x‖ / h ^ 2 +
      (2 * h + 1) * Real.log (2 * x) := by
  let N : ℕ := ⌊x + 2 * h⌋₊
  have hpsi2_eq : ∀ u : ℝ, 1 ≤ u → u ≤ x + 2 * h →
      psi2T t u = ∑ n ∈ Finset.Icc 1 N,
        ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) *
          ((if (n : ℝ) ≤ u then (1 / 2 : ℝ) * (u - (n : ℝ)) ^ 2 else 0 : ℝ) : ℂ) := by
    intro u hu huN
    have hsub : Finset.Icc 1 ⌊u⌋₊ ⊆ Finset.Icc 1 N := fun n hn =>
      Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hn).1, (Finset.mem_Icc.1 hn).2.trans (Nat.floor_mono huN)⟩
    unfold psi2T
    rw [Finset.mul_sum, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hnu : (n : ℝ) ≤ u := (Nat.le_floor_iff (by linarith)).1 (Finset.mem_Icc.1 hn).2
      rw [if_pos hnu]; push_cast; ring
    · intro n hn hnot
      have hgt : ¬((n : ℝ) ≤ u) := fun hle =>
        hnot (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hn).1, (Nat.le_floor_iff (by linarith)).2 hle⟩)
      rw [if_neg hgt]; simp
  have hpsi_eq : (h ^ 2 : ℂ) * psiT t x = ∑ n ∈ Finset.Icc 1 N,
      ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) * ((if (n : ℝ) ≤ x then h ^ 2 else 0 : ℝ) : ℂ) := by
    have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 N := fun n hn =>
      Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hn).1, (Finset.mem_Icc.1 hn).2.trans (Nat.floor_mono (by linarith))⟩
    unfold psiT
    rw [Finset.mul_sum, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).1 (Finset.mem_Icc.1 hn).2
      rw [if_pos hnx]; push_cast; ring
    · intro n hn hnot
      have hgt : ¬((n : ℝ) ≤ x) := fun hle =>
        hnot (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hn).1, (Nat.le_floor_iff (by linarith)).2 hle⟩)
      rw [if_neg hgt]; simp
  have hdiff : ‖(psi2T t (x + 2 * h) - 2 * psi2T t (x + h) + psi2T t x) - (h ^ 2 : ℂ) * psiT t x‖ ≤
      h ^ 2 * ((2 * h + 1) * Real.log (2 * x)) := by
    rw [hpsi2_eq (x + 2 * h) (by linarith) le_rfl,
        hpsi2_eq (x + h) (by linarith) (by linarith),
        hpsi2_eq x (by linarith) (by linarith), hpsi_eq]
    have hrew : (∑ n ∈ Finset.Icc 1 N, ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) *
          ((if (n : ℝ) ≤ x + 2 * h then (1 / 2 : ℝ) * (x + 2 * h - (n : ℝ)) ^ 2 else 0 : ℝ) : ℂ)) -
        2 * (∑ n ∈ Finset.Icc 1 N, ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) *
          ((if (n : ℝ) ≤ x + h then (1 / 2 : ℝ) * (x + h - (n : ℝ)) ^ 2 else 0 : ℝ) : ℂ)) +
        (∑ n ∈ Finset.Icc 1 N, ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) *
          ((if (n : ℝ) ≤ x then (1 / 2 : ℝ) * (x - (n : ℝ)) ^ 2 else 0 : ℝ) : ℂ)) -
        (∑ n ∈ Finset.Icc 1 N, ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) *
          ((if (n : ℝ) ≤ x then h ^ 2 else 0 : ℝ) : ℂ)) =
        ∑ n ∈ Finset.Icc 1 N, ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) *
          ((((if (n : ℝ) ≤ x + 2 * h then (1 / 2 : ℝ) * (x + 2 * h - (n : ℝ)) ^ 2 else 0) -
            2 * (if (n : ℝ) ≤ x + h then (1 / 2 : ℝ) * (x + h - (n : ℝ)) ^ 2 else 0) +
            (if (n : ℝ) ≤ x then (1 / 2 : ℝ) * (x - (n : ℝ)) ^ 2 else 0)) -
            (if (n : ℝ) ≤ x then h ^ 2 else 0) : ℝ) : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by push_cast; ring
    rw [hrew]
    calc ‖∑ n ∈ Finset.Icc 1 N, _‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t) * _‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, Λ n * (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + 2 * h then h ^ 2 else 0) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg,
            Complex.norm_natCast_cpow_of_pos (by omega), show (-Complex.I * (t : ℂ)).re = 0 by simp,
            Real.rpow_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (diff2_quad_err (n : ℝ) x h hh) vonMangoldt_nonneg
      _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + 2 * h⌋₊, h ^ 2 * Real.log (2 * x) := by
          have hsub : (Finset.Icc 1 N).filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + 2 * h) ⊆
              Finset.Ioc ⌊x⌋₊ ⌊x + 2 * h⌋₊ := by
            intro n hn
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hn ⊢
            refine ⟨(Nat.floor_lt (by linarith)).2 hn.2.1, (Nat.le_floor_iff (by linarith)).2 hn.2.2⟩
          calc ∑ n ∈ Finset.Icc 1 N, Λ n * (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + 2 * h then h ^ 2 else 0)
              = ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + 2 * h), Λ n * h ^ 2 := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
            _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + 2 * h⌋₊, Λ n * h ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg vonMangoldt_nonneg (sq_nonneg h)
            _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + 2 * h⌋₊, h ^ 2 * Real.log (2 * x) := by
                refine Finset.sum_le_sum fun n hn => ?_
                have hn_pos : (0 : ℝ) < (n : ℝ) := by
                  have h1 : ⌊x⌋₊ < n := (Finset.mem_Ioc.1 hn).1
                  exact Nat.cast_pos.2 (by omega)
                have hn_le : (n : ℝ) ≤ 2 * x := by
                  have h2 : (n : ℝ) ≤ x + 2 * h := (Nat.le_floor_iff (by linarith)).1 (Finset.mem_Ioc.1 hn).2
                  linarith
                have hL : Λ n ≤ Real.log (2 * x) := vonMangoldt_le_log.trans (Real.log_le_log hn_pos hn_le)
                nlinarith [sq_nonneg h]
      _ = ((Finset.Ioc ⌊x⌋₊ ⌊x + 2 * h⌋₊).card : ℝ) * (h ^ 2 * Real.log (2 * x)) := by simp
      _ ≤ (2 * h + 1) * (h ^ 2 * Real.log (2 * x)) := by
          have hc : ((Finset.Ioc ⌊x⌋₊ ⌊x + 2 * h⌋₊).card : ℝ) ≤ 2 * h + 1 := by
            rw [Nat.card_Ioc]
            have hle : ⌊x⌋₊ ≤ ⌊x + 2 * h⌋₊ := Nat.floor_mono (by linarith)
            rw [Nat.cast_sub hle]
            have h1 : (⌊x + 2 * h⌋₊ : ℝ) ≤ x + 2 * h := Nat.floor_le (by linarith)
            have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
            linarith
          exact mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg h) (Real.log_nonneg (by linarith)))
      _ = h ^ 2 * ((2 * h + 1) * Real.log (2 * x)) := by ring
  have htri : ‖(h ^ 2 : ℂ) * psiT t x‖ ≤
      ‖psi2T t (x + 2 * h) - 2 * psi2T t (x + h) + psi2T t x‖ +
        ‖(psi2T t (x + 2 * h) - 2 * psi2T t (x + h) + psi2T t x) - (h ^ 2 : ℂ) * psiT t x‖ := by
    have := norm_sub_le (psi2T t (x + 2 * h) - 2 * psi2T t (x + h) + psi2T t x)
      ((psi2T t (x + 2 * h) - 2 * psi2T t (x + h) + psi2T t x) - (h ^ 2 : ℂ) * psiT t x)
    simpa using this
  have hnorm_h2 : ‖(h ^ 2 : ℂ) * psiT t x‖ = h ^ 2 * ‖psiT t x‖ := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  rw [hnorm_h2] at htri
  have hdiv := div_le_div_of_nonneg_right (show h ^ 2 * ‖psiT t x‖ ≤
      ‖psi2T t (x + 2 * h) - 2 * psi2T t (x + h) + psi2T t x‖ + h ^ 2 * ((2 * h + 1) * Real.log (2 * x)) by linarith) (sq_nonneg h)
  have hh2_ne : h ^ 2 ≠ 0 := (sq_pos_of_pos hh).ne'
  rw [mul_div_cancel_left₀ _ hh2_ne, add_div, mul_div_cancel_left₀ _ hh2_ne] at hdiv
  exact hdiv

/-- Abel summation on `[a, b]` for nonincreasing nonnegative weights `w`. -/
private lemma abel_sum_Icc {a b : ℕ} (hab : a ≤ b) (ha : 1 ≤ a)
    (u : ℕ → ℂ) (w : ℕ → ℝ) (hw_nn : ∀ n, a ≤ n → n ≤ b → 0 ≤ w n)
    (hw_anti : ∀ n, a ≤ n → n < b → w (n + 1) ≤ w n)
    (M : ℝ) (hM : 0 ≤ M)
    (hS : ∀ k : ℕ, a - 1 ≤ k → k ≤ b → ‖∑ n ∈ Finset.Icc 1 k, u n‖ ≤ M) :
    ‖∑ n ∈ Finset.Icc a b, u n * (w n : ℂ)‖ ≤ 3 * M * w a := by
  let S : ℕ → ℂ := fun k => ∑ n ∈ Finset.Icc 1 k, u n
  have hstep : ∀ n : ℕ, 1 ≤ n → u n = S n - S (n - 1) := by
    intro n hn
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
    simp only [S, hIcc, Finset.sum_insert hnot]; ring
  have hid : ∑ n ∈ Finset.Icc a b, u n * (w n : ℂ) =
      S b * (w b : ℂ) - S (a - 1) * (w a : ℂ) +
        ∑ n ∈ Finset.Ico a b, S n * ((w n - w (n + 1) : ℝ) : ℂ) := by
    induction b, hab using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
      rw [hstep a ha]; ring
    | succ k hak ih =>
      have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : k + 1 ∉ Finset.Icc a k := by simp
      have hIco : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot2 : k ∉ Finset.Ico a k := by simp
      rw [hIcc, Finset.sum_insert hnot1, hIco, Finset.sum_insert hnot2,
        ih (fun n h1 h2 => hw_nn n h1 (by omega)) (fun n h1 h2 => hw_anti n h1 (by omega))
          (fun m h1 h2 => hS m h1 (by omega)),
        hstep (k + 1) (by omega), Nat.add_sub_cancel]
      push_cast; ring
  rw [hid]
  have h1 : ‖S b * (w b : ℂ)‖ ≤ M * w b := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn b hab le_rfl)]
    exact mul_le_mul_of_nonneg_right (hS b (by omega) le_rfl) (hw_nn b hab le_rfl)
  have h2 : ‖S (a - 1) * (w a : ℂ)‖ ≤ M * w a := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn a le_rfl hab)]
    exact mul_le_mul_of_nonneg_right (hS (a - 1) le_rfl (by omega)) (hw_nn a le_rfl hab)
  have h3 : ‖∑ n ∈ Finset.Ico a b, S n * ((w n - w (n + 1) : ℝ) : ℂ)‖ ≤ M * (w a - w b) := by
    calc _ ≤ ∑ n ∈ Finset.Ico a b, ‖S n * ((w n - w (n + 1) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico a b, M * (w n - w (n + 1)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hna : a ≤ n := (Finset.mem_Ico.1 hn).1
          have hnb : n < b := (Finset.mem_Ico.1 hn).2
          have hsub_nn : 0 ≤ w n - w (n + 1) := sub_nonneg.2 (hw_anti n hna hnb)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsub_nn]
          exact mul_le_mul_of_nonneg_right (hS n (by omega) (by omega)) hsub_nn
      _ = M * ∑ n ∈ Finset.Ico a b, (w n - w (n + 1)) := (Finset.mul_sum _ _ _).symm
      _ = M * (w a - w b) := by
          congr 1
          clear hid h1 h2 hS hw_nn hw_anti
          induction b, hab using Nat.le_induction with
          | base => simp
          | succ k hak ih =>
            have hIco : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
              ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hIco, Finset.sum_insert (by simp), ih]
            ring
  have hwb_le : w b ≤ w a := by
    clear hid h1 h2 h3 hS hw_nn
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k hak ih =>
      exact (hw_anti k hak (by omega)).trans (ih (fun n h1 h2 => hw_anti n h1 (by omega)))
  have htri1 := norm_add_le (S b * (w b : ℂ) - S (a - 1) * (w a : ℂ))
    (∑ n ∈ Finset.Ico a b, S n * ((w n - w (n + 1) : ℝ) : ℂ))
  have htri2 := norm_sub_le (S b * (w b : ℂ)) (S (a - 1) * (w a : ℂ))
  have hwb_nn : 0 ≤ w b := hw_nn b hab le_rfl
  nlinarith

/-- Prime-power tail on `[Z, 2Z]`: `∑_{n ∈ [Z, 2Z], ¬ n.Prime} Λ n / (n * log n) ≤ 4 * log (2Z) / √Z`. -/
private lemma prime_power_tail {Z : ℝ} (hZ : 16 ≤ Z) :
    ∑ n ∈ (Finset.Icc ⌈Z⌉₊ ⌊2 * Z⌋₊).filter (fun n => ¬ n.Prime),
      Λ n / ((n : ℝ) * Real.log (n : ℝ)) ≤ 4 * Real.log (2 * Z) / Real.sqrt Z := by
  have hZ0 : 0 < Z := by linarith
  let P := (Finset.Icc 2 ⌊Real.sqrt (2 * Z)⌋₊).filter Nat.Prime
  let K := Finset.Icc 2 (Nat.log 2 ⌊2 * Z⌋₊)
  have hsub : ∀ n ∈ (Finset.Icc ⌈Z⌉₊ ⌊2 * Z⌋₊).filter (fun n => ¬ n.Prime),
      Λ n ≠ 0 → ∃ pk ∈ P ×ˢ K, pk.1 ^ pk.2 = n := by
    intro n hn hne
    have hpp : IsPrimePow n := by
      by_contra hnot; exact hne (vonMangoldt_eq_zero_iff.2 hnot)
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, k, hp, hk, rfl⟩
    have hnotp : ¬ (p ^ k).Prime := (Finset.mem_filter.1 hn).2
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1; exact hnotp (by simpa using hp)
    have hle2Z : p ^ k ≤ ⌊2 * Z⌋₊ := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).2
    have hp2_le : p ^ 2 ≤ ⌊2 * Z⌋₊ := le_trans (Nat.pow_le_pow_right hp.pos hk2) hle2Z
    have hp_le_sq : p ≤ ⌊Real.sqrt (2 * Z)⌋₊ := by
      rw [Nat.le_floor_iff (Real.sqrt_nonneg _)]
      have h1 : ((p : ℝ)) ^ 2 ≤ 2 * Z := by
        have hfl : (⌊2 * Z⌋₊ : ℝ) ≤ 2 * Z := Nat.floor_le (by linarith)
        have hp2R : ((p : ℝ)) ^ 2 ≤ (⌊2 * Z⌋₊ : ℝ) := by exact_mod_cast hp2_le
        linarith
      exact (Real.le_sqrt (Nat.cast_nonneg p) (by linarith)).2 h1
    have hk_le : k ≤ Nat.log 2 ⌊2 * Z⌋₊ := by
      have h2k : 2 ^ k ≤ ⌊2 * Z⌋₊ := le_trans (Nat.pow_le_pow_left hp.two_le k) hle2Z
      exact Nat.le_log_of_pow_le (by norm_num) h2k
    exact ⟨(p, k), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp.two_le, hp_le_sq⟩, hp⟩,
      Finset.mem_Icc.2 ⟨hk2, hk_le⟩⟩, rfl⟩
  have hterm_le : ∀ n ∈ (Finset.Icc ⌈Z⌉₊ ⌊2 * Z⌋₊).filter (fun n => ¬ n.Prime),
      Λ n / ((n : ℝ) * Real.log (n : ℝ)) ≤ if Λ n ≠ 0 then 1 / Z else 0 := by
    intro n hn
    by_cases h0 : Λ n = 0
    · simp [h0]
    · rw [if_pos h0]
      have hnZ : Z ≤ (n : ℝ) := Nat.le_of_ceil_le (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hL : Λ n ≤ Real.log (n : ℝ) := vonMangoldt_le_log
      calc Λ n / ((n : ℝ) * Real.log (n : ℝ))
          ≤ Real.log (n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) :=
            div_le_div_of_nonneg_right hL (by positivity)
        _ = 1 / (n : ℝ) := by field_simp [hlogn.ne']
        _ ≤ 1 / Z := one_div_le_one_div_of_le hZ0 hnZ
  have hcard : ((Finset.Icc ⌈Z⌉₊ ⌊2 * Z⌋₊).filter (fun n => ¬ n.Prime ∧ Λ n ≠ 0)).card ≤
      (P ×ˢ K).card := by
    refine Finset.card_le_card_of_surjOn (fun pk : ℕ × ℕ => pk.1 ^ pk.2) ?_
    intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter] at hn
    rcases hsub n (Finset.mem_filter.2 ⟨hn.1, hn.2.1⟩) hn.2.2 with ⟨pk, hpk, heq⟩
    exact ⟨pk, Finset.mem_coe.2 hpk, heq⟩
  have hP_card : (P.card : ℝ) ≤ Real.sqrt (2 * Z) := by
    have h1 : P.card ≤ ⌊Real.sqrt (2 * Z)⌋₊ := by
      calc P.card ≤ (Finset.Icc 2 ⌊Real.sqrt (2 * Z)⌋₊).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ ⌊Real.sqrt (2 * Z)⌋₊ := by rw [Nat.card_Icc]; omega
    exact (by exact_mod_cast h1 : (P.card : ℝ) ≤ (⌊Real.sqrt (2 * Z)⌋₊ : ℝ)).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hK_card : (K.card : ℝ) ≤ 2 * Real.log (2 * Z) := by
    have h1 : K.card ≤ Nat.log 2 ⌊2 * Z⌋₊ := by rw [Nat.card_Icc]; omega
    have h2 : ((Nat.log 2 ⌊2 * Z⌋₊ : ℕ) : ℝ) ≤ Real.log (2 * Z) / Real.log 2 := by
      have hpos : 0 < ⌊2 * Z⌋₊ := Nat.floor_pos.2 (by linarith)
      have hpow : (2 : ℝ) ^ (Nat.log 2 ⌊2 * Z⌋₊) ≤ 2 * Z := by
        have hnat : 2 ^ Nat.log 2 ⌊2 * Z⌋₊ ≤ ⌊2 * Z⌋₊ := Nat.pow_log_le_self 2 hpos.ne'
        exact (by exact_mod_cast hnat : (2 : ℝ) ^ Nat.log 2 ⌊2 * Z⌋₊ ≤ (⌊2 * Z⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
      rw [le_div_iff₀ (Real.log_pos one_lt_two)]
      have := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at this
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv : Real.log (2 * Z) / Real.log 2 ≤ 2 * Real.log (2 * Z) := by
      rw [div_le_iff₀ (Real.log_pos one_lt_two)]
      nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Z)]
    exact ((by exact_mod_cast h1 : (K.card : ℝ) ≤ _).trans h2).trans hdiv
  have hsq2 : Real.sqrt (2 * Z) ≤ 2 * Real.sqrt Z := by
    rw [Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg Z]
  calc ∑ n ∈ (Finset.Icc ⌈Z⌉₊ ⌊2 * Z⌋₊).filter (fun n => ¬ n.Prime), Λ n / ((n : ℝ) * Real.log (n : ℝ))
      ≤ ∑ n ∈ (Finset.Icc ⌈Z⌉₊ ⌊2 * Z⌋₊).filter (fun n => ¬ n.Prime), (if Λ n ≠ 0 then 1 / Z else 0) :=
        Finset.sum_le_sum hterm_le
    _ = (((Finset.Icc ⌈Z⌉₊ ⌊2 * Z⌋₊).filter (fun n => ¬ n.Prime ∧ Λ n ≠ 0)).card : ℝ) * (1 / Z) := by
        rw [← Finset.sum_filter, Finset.filter_filter]; simp
    _ ≤ ((P ×ˢ K).card : ℝ) * (1 / Z) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (P.card : ℝ) * (K.card : ℝ) / Z := by rw [Finset.card_product, Nat.cast_mul]; ring
    _ ≤ (2 * Real.sqrt Z) * (2 * Real.log (2 * Z)) / Z := by
        gcongr; exact hP_card.trans hsq2
    _ = 4 * Real.log (2 * Z) / Real.sqrt Z := by
        have hne : Real.sqrt Z ≠ 0 := (Real.sqrt_pos.2 hZ0).ne'
        rw [eq_div_iff hne, div_mul_eq_mul_div, div_eq_iff hZ0.ne']
        have hsq : Real.sqrt Z * Real.sqrt Z = Z := Real.mul_self_sqrt hZ0.le
        calc (2 * Real.sqrt Z) * (2 * Real.log (2 * Z)) * Real.sqrt Z
            = 4 * Real.log (2 * Z) * (Real.sqrt Z * Real.sqrt Z) := by ring
          _ = 4 * Real.log (2 * Z) * Z := by rw [hsq]

private lemma norm_denom_ge {σ u : ℝ} (hσ : 1 / 2 ≤ σ) :
    (1 / 2 : ℝ) * (1 + u ^ 2) ≤ ‖((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2)‖ ∧
    |u| ^ 3 ≤ ‖((σ : ℂ) + Complex.I * u) * ((σ : ℂ) + Complex.I * u + 1) * ((σ : ℂ) + Complex.I * u + 2)‖ := by
  have h1 : 1 / 2 ≤ ‖(σ : ℂ) + Complex.I * u‖ ∧ |u| ≤ ‖(σ : ℂ) + Complex.I * u‖ := by
    constructor
    · calc (1 / 2 : ℝ) ≤ σ := hσ
        _ ≤ |((σ : ℂ) + Complex.I * u).re| := by simp [le_abs_self]
        _ ≤ _ := Complex.abs_re_le_norm _
    · calc |u| = |((σ : ℂ) + Complex.I * u).im| := by simp
        _ ≤ _ := Complex.abs_im_le_norm _
  have h2 : 1 ≤ ‖(σ : ℂ) + Complex.I * u + 1‖ ∧ |u| ≤ ‖(σ : ℂ) + Complex.I * u + 1‖ := by
    constructor
    · calc (1 : ℝ) ≤ σ + 1 := by linarith
        _ ≤ |((σ : ℂ) + Complex.I * u + 1).re| := by simp [le_abs_self]
        _ ≤ _ := Complex.abs_re_le_norm _
    · calc |u| = |((σ : ℂ) + Complex.I * u + 1).im| := by simp
        _ ≤ _ := Complex.abs_im_le_norm _
  have h3 : 2 ≤ ‖(σ : ℂ) + Complex.I * u + 2‖ ∧ |u| ≤ ‖(σ : ℂ) + Complex.I * u + 2‖ := by
    constructor
    · calc (2 : ℝ) ≤ σ + 2 := by linarith
        _ ≤ |((σ : ℂ) + Complex.I * u + 2).re| := by simp [le_abs_self]
        _ ≤ _ := Complex.abs_re_le_norm _
    · calc |u| = |((σ : ℂ) + Complex.I * u + 2).im| := by simp
        _ ≤ _ := Complex.abs_im_le_norm _
  have hsq : 1 + u ^ 2 ≤ ‖(σ : ℂ) + Complex.I * u + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  rw [norm_mul, norm_mul]
  constructor
  · have h23 : 1 + u ^ 2 ≤ ‖(σ : ℂ) + Complex.I * u + 1‖ * ‖(σ : ℂ) + Complex.I * u + 2‖ := by
      have hle : ‖(σ : ℂ) + Complex.I * u + 1‖ ≤ ‖(σ : ℂ) + Complex.I * u + 2‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply]; simp; nlinarith
      nlinarith [norm_nonneg ((σ : ℂ) + Complex.I * u + 1)]
    nlinarith [h1.1, h23, sq_nonneg u]
  · calc |u| ^ 3 = |u| * |u| * |u| := by ring
      _ ≤ ‖(σ : ℂ) + Complex.I * u‖ * ‖(σ : ℂ) + Complex.I * u + 1‖ * ‖(σ : ℂ) + Complex.I * u + 2‖ := by
          gcongr; exact h1.2; exact h2.2; exact h3.2

private lemma log_pow9_le {y : ℝ} (hy : 3 ≤ y) :
    Real.log y ^ (9 : ℕ) ≤ 18 ^ (9 : ℕ) * y ^ (1 / 2 : ℝ) := by
  have hy0 : 0 < y := by linarith
  have hlog_le : Real.log y ≤ 18 * y ^ (1 / 18 : ℝ) := by
    have h1 : Real.log (y ^ (1 / 18 : ℝ)) ≤ y ^ (1 / 18 : ℝ) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy0 _)).trans (by linarith)
    rw [Real.log_rpow hy0] at h1; linarith
  calc Real.log y ^ (9 : ℕ) ≤ (18 * y ^ (1 / 18 : ℝ)) ^ (9 : ℕ) :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 9
    _ = 18 ^ (9 : ℕ) * (y ^ (1 / 18 : ℝ)) ^ (9 : ℕ) := by rw [mul_pow]
    _ = 18 ^ (9 : ℕ) * y ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (y ^ (1 / 18 : ℝ)), ← Real.rpow_mul hy0.le]; norm_num

set_option maxHeartbeats 2400000 in
private lemma main_aux (h1 : H1) (h2 : H2) :
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
  rcases h1 with ⟨c, A, g, hc_pos, hc_le, hA_pos, hg⟩
  rcases h2 with ⟨hPerron, hPole⟩
  -- Choose `Z₀` large enough so `(c / 4) * (log Z)^(1 / 33335) ≥ 25 * log(log Z)` and `4 * log(2Z) / √Z ≤ 1 / (log Z)^2`.
  let K : ℝ := 10000000 / c
  have hK_pos : 0 < K := by positivity
  let L₀ : ℝ := max (Real.exp 100) (K ^ (66670 : ℝ))
  have hL₀_ge : Real.exp 100 ≤ L₀ := le_max_left _ _
  have hL₀_K : K ^ (66670 : ℝ) ≤ L₀ := le_max_right _ _
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (Real.exp_pos _) hL₀_ge
  let Z₀ : ℝ := Real.exp (2 * L₀)
  let M_c : ℝ := 100 * A * 2 ^ (9 : ℕ) * 18 ^ (9 : ℕ) + 10
  refine ⟨2000 * M_c + 1000, Z₀, by positivity, fun Z t hZ ht_lo ht_hi => ?_⟩
  have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZ
  have hlZ_ge : 2 * L₀ ≤ Real.log Z := by
    rw [← Real.log_exp (2 * L₀)]; exact Real.log_le_log (Real.exp_pos _) hZ
  have hlZ_pos : 0 < Real.log Z := by linarith
  have hlZ_ge100 : 100 ≤ Real.log Z := by linarith [Real.add_one_le_exp (100 : ℝ)]
  have hZ_ge16 : 16 ≤ Z := by
    have := Real.add_one_le_exp (Real.log Z); rw [Real.exp_log hZ_pos] at this; linarith
  have ht_ge1 : 1 ≤ |t| := by
    have : (1 : ℝ) ≤ Real.log Z ^ (3 : ℕ) := one_le_pow₀ (by linarith)
    linarith
  -- Key contour-shift bound on `‖psi2T t u‖` for any `u ∈ [Z / 2, 4 * Z]`:
  have hpsi2_bd : ∀ u : ℝ, Z / 2 ≤ u → u ≤ 4 * Z →
      ‖psi2T t u‖ ≤ M_c * u ^ 3 / Real.log u ^ (5 : ℕ) := by
    intro u hu1 hu2
    have hu_pos : 0 < u := by linarith
    have hlu_ge : L₀ ≤ Real.log u := by
      have h1 : Real.log (Z / 2) ≤ Real.log u := Real.log_le_log (by positivity) hu1
      rw [Real.log_div hZ_pos.ne' (by norm_num)] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [Real.add_one_le_exp (100 : ℝ)]
    have hlu_pos : 0 < Real.log u := lt_of_lt_of_le hL₀_pos hlu_ge
    have hlu_ge10 : 10 ≤ Real.log u := by linarith [Real.add_one_le_exp (100 : ℝ)]
    have hu_ge1 : 1 ≤ u := by
      have := Real.add_one_le_exp (Real.log u); rw [Real.exp_log hu_pos] at this; linarith
    have hlu_le_2lZ : Real.log u ≤ 2 * Real.log Z := by
      have h1 : Real.log u ≤ Real.log (4 * Z) := Real.log_le_log hu_pos hu2
      rw [Real.log_mul (by norm_num) hZ_pos.ne'] at h1
      have hlog4 : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    have hlZ_le_2lu : Real.log Z ≤ 2 * Real.log u := by
      have h1 : Real.log (Z / 2) ≤ Real.log u := Real.log_le_log (by positivity) hu1
      rw [Real.log_div hZ_pos.ne' (by norm_num)] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    let σ₁ : ℝ := 1 + 1 / Real.log u
    have hσ₁_gt1 : 1 < σ₁ := by dsimp [σ₁]; linarith [div_pos one_pos hlu_pos]
    have hσ₁_le2 : σ₁ ≤ 2 := by
      dsimp [σ₁]; have : 1 / Real.log u ≤ 1 := by rw [div_le_one hlu_pos]; linarith
      linarith
    let T : ℝ := Real.log u ^ (20 : ℕ)
    have hT_ge3 : 3 ≤ T := by
      have : (10 : ℝ) ^ (20 : ℕ) ≤ T := pow_le_pow_left₀ (by norm_num) hlu_ge10 20
      have h10 : (3 : ℝ) ≤ (10 : ℝ) ^ (20 : ℕ) := by
        calc (3 : ℝ) ≤ 10 := by norm_num
          _ = (10 : ℝ) ^ (1 : ℕ) := by simp
          _ ≤ (10 : ℝ) ^ (20 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
      linarith
    have hT_pos : 0 < T := by linarith
    let σ₀ : ℝ := 1 - c / Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ)
    have hlogtT_ge1 : 1 ≤ Real.log (|t| + T + 3) := by
      have h3 : Real.exp 1 ≤ |t| + T + 3 := by linarith [Real.exp_one_lt_d9, abs_nonneg t]
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h3
    have hlogtT_pow_ge1 : 1 ≤ Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ) :=
      Real.one_le_rpow hlogtT_ge1 (by norm_num)
    have hσ₀_ge : 1 / 2 ≤ σ₀ := by
      dsimp [σ₀]
      have : c / Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hσ₀_le_σ₁ : σ₀ ≤ σ₁ := by
      dsimp [σ₀, σ₁]; linarith [div_pos hc_pos (by linarith : 0 < Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ)),
        div_pos one_pos hlu_pos]
    -- Bound `log(|t| + 3) ≤ 2 * (log u)^(10000 / 6667)` and `log(|t| + T + 3) ≤ 3 * (log u)^(10000 / 6667)`:
    have hlogt_le : Real.log |t| ≤ Real.log Z ^ (10000 / 6667 : ℝ) := by
      have h0 : 0 ≤ Real.log |t| := Real.log_nonneg ht_ge1
      calc Real.log |t| = (Real.log |t| ^ (6667 / 10000 : ℝ)) ^ (10000 / 6667 : ℝ) := by
            rw [← Real.rpow_mul h0]; norm_num
        _ ≤ Real.log Z ^ (10000 / 6667 : ℝ) := Real.rpow_le_rpow (by positivity) ht_hi (by norm_num)
    have hlogt3_le : Real.log (|t| + 3) ≤ 4 * Real.log u ^ (10000 / 6667 : ℝ) := by
      have h1 : |t| + 3 ≤ 4 * |t| := by linarith
      have h2 : Real.log (|t| + 3) ≤ Real.log |t| + Real.log 4 := by
        calc Real.log (|t| + 3) ≤ Real.log (4 * |t|) := Real.log_le_log (by linarith) h1
          _ = Real.log 4 + Real.log |t| := Real.log_mul (by norm_num) (by linarith)
          _ = Real.log |t| + Real.log 4 := by ring
      have hlog4 : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hlu_big : (4 : ℝ) ≤ Real.log u ^ (10000 / 6667 : ℝ) := by
        calc (4 : ℝ) ≤ Real.log u := by linarith
          _ = Real.log u ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ Real.log u ^ (10000 / 6667 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hZ_u11 : Real.log Z ≤ (11 / 10 : ℝ) * Real.log u := by
        have h1 : Real.log (Z / 2) ≤ Real.log u := Real.log_le_log (by positivity) hu1
        rw [Real.log_div hZ_pos.ne' (by norm_num)] at h1
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hZ_u2 : Real.log Z ^ (10000 / 6667 : ℝ) ≤ 2 * Real.log u ^ (10000 / 6667 : ℝ) := by
        calc Real.log Z ^ (10000 / 6667 : ℝ) ≤ ((11 / 10 : ℝ) * Real.log u) ^ (10000 / 6667 : ℝ) :=
              Real.rpow_le_rpow hlZ_pos.le hZ_u11 (by norm_num)
          _ = (11 / 10 : ℝ) ^ (10000 / 6667 : ℝ) * Real.log u ^ (10000 / 6667 : ℝ) :=
              Real.mul_rpow (by norm_num) hlu_pos.le
          _ ≤ 2 * Real.log u ^ (10000 / 6667 : ℝ) := by
              have h11 : (11 / 10 : ℝ) ^ (10000 / 6667 : ℝ) ≤ 2 := by
                calc (11 / 10 : ℝ) ^ (10000 / 6667 : ℝ) ≤ (11 / 10 : ℝ) ^ (2 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ ≤ 2 := by norm_num
              exact mul_le_mul_of_nonneg_right h11 (Real.rpow_nonneg hlu_pos.le _)
      linarith
    have hlogtT_le : Real.log (|t| + T + 3) ≤ 5 * Real.log u ^ (10000 / 6667 : ℝ) := by
      have hprod : |t| + T + 3 ≤ (|t| + 3) * (T + 1) := by nlinarith [abs_nonneg t]
      have h1 : Real.log (|t| + T + 3) ≤ Real.log (|t| + 3) + Real.log (T + 1) := by
        calc Real.log (|t| + T + 3) ≤ Real.log ((|t| + 3) * (T + 1)) := Real.log_le_log (by linarith) hprod
          _ = Real.log (|t| + 3) + Real.log (T + 1) := Real.log_mul (by linarith) (by linarith)
      have hT1 : Real.log (T + 1) ≤ Real.log u ^ (10000 / 6667 : ℝ) := by
        have hTle : T + 1 ≤ Real.log u ^ (21 : ℕ) := by
          dsimp only [T]; rw [pow_succ]; nlinarith [pow_nonneg hlu_pos.le 20]
        have h2 : Real.log (T + 1) ≤ 21 * Real.log (Real.log u) := by
          calc Real.log (T + 1) ≤ Real.log (Real.log u ^ (21 : ℕ)) := Real.log_le_log (by linarith) hTle
            _ = 21 * Real.log (Real.log u) := by rw [Real.log_pow]; norm_num
        have hll : Real.log (Real.log u) ≤ Real.log u / 21 := by
          have hr : Real.log (Real.log u ^ (1 / 2 : ℝ)) ≤ Real.log u ^ (1 / 2 : ℝ) :=
            (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlu_pos _)).trans (by linarith)
          rw [Real.log_rpow hlu_pos] at hr
          have h42 : (42 : ℝ) ≤ Real.log u ^ (1 / 2 : ℝ) := by
            have h1764 : (42 : ℝ) ^ (2 : ℕ) ≤ Real.log u := by
              have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 100) 4
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
              norm_num at hsum; linarith [le_trans hL₀_ge hlu_ge]
            calc (42 : ℝ) = ((42 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ Real.log u ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h1764 (by norm_num)
          have hsq : Real.log u ^ (1 / 2 : ℝ) * Real.log u ^ (1 / 2 : ℝ) = Real.log u := by
            rw [← Real.rpow_add hlu_pos]; norm_num
          nlinarith [Real.rpow_nonneg hlu_pos.le (1 / 2 : ℝ)]
        have hlu_le_rp : Real.log u ≤ Real.log u ^ (10000 / 6667 : ℝ) := by
          calc Real.log u = Real.log u ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ Real.log u ^ (10000 / 6667 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        linarith
      linarith
    -- Holomorphic integrand `F s = g (s + I * t) * u^(s + 2) / (s * (s + 1) * (s + 2))`:
    let F : ℂ → ℂ := fun s => g (s + Complex.I * t) * (u : ℂ) ^ (s + 2) / (s * (s + 1) * (s + 2))
    have hF_vert_eq : ∀ v : ℝ,
        F (σ₁ + Complex.I * v) =
          (-deriv riemannZeta ((σ₁ : ℂ) + Complex.I * (v + t)) /
            riemannZeta ((σ₁ : ℂ) + Complex.I * (v + t))) *
            (u : ℂ) ^ ((σ₁ : ℂ) + Complex.I * v + 2) /
              (((σ₁ : ℂ) + Complex.I * v) * ((σ₁ : ℂ) + Complex.I * v + 1) * ((σ₁ : ℂ) + Complex.I * v + 2)) -
          (1 / (((σ₁ : ℂ) + Complex.I * (v + t)) - 1)) *
            (u : ℂ) ^ ((σ₁ : ℂ) + Complex.I * v + 2) /
              (((σ₁ : ℂ) + Complex.I * v) * ((σ₁ : ℂ) + Complex.I * v + 1) * ((σ₁ : ℂ) + Complex.I * v + 2)) := by
      intro v
      have hne : (σ₁, v + t) ≠ (1, 0) := fun h => by have := congrArg Prod.fst h; linarith
      have hge : 1 - c / Real.log (|v + t| + 3) ^ (66668 / 100000 : ℝ) ≤ σ₁ := by
        have : 0 ≤ c / Real.log (|v + t| + 3) ^ (66668 / 100000 : ℝ) :=
          div_nonneg hc_pos.le (Real.rpow_nonneg (Real.log_nonneg (by linarith [abs_nonneg (v + t)])) _)
        linarith
      have hgeq := (hg σ₁ (v + t) hge hσ₁_le2).2.2 hne
      have harg : (σ₁ : ℂ) + Complex.I * (v : ℂ) + Complex.I * (t : ℂ) = (σ₁ : ℂ) + Complex.I * ((v + t : ℝ) : ℂ) := by
        push_cast; ring
      dsimp only [F]
      rw [harg, hgeq.2, show ((v + t : ℝ) : ℂ) = (v : ℂ) + (t : ℂ) from Complex.ofReal_add v t]; ring
    -- Tail bound for `|v| ≥ 3`:
    let Btail1 : ℝ := (2 ^ (9 : ℕ) * A * 2 * 18 ^ (9 : ℕ) * Real.exp 1) * u ^ 3
    let Btail2 : ℝ := (2 ^ (9 : ℕ) * A * 4 ^ (9 : ℕ) * Real.exp 1) * u ^ 3 * Real.log u ^ (14 : ℕ)
    have hF_norm_tail : ∀ v : ℝ, 3 ≤ |v| →
        ‖F (σ₁ + Complex.I * v)‖ ≤ Btail1 * |v| ^ (-(5 / 2 : ℝ)) + Btail2 * |v| ^ (-(3 : ℝ)) := by
      intro v hv
      have hge : 1 - c / Real.log (|v + t| + 3) ^ (66668 / 100000 : ℝ) ≤ σ₁ := by
        have : 0 ≤ c / Real.log (|v + t| + 3) ^ (66668 / 100000 : ℝ) :=
          div_nonneg hc_pos.le (Real.rpow_nonneg (Real.log_nonneg (by linarith [abs_nonneg (v + t)])) _)
        linarith
      have hg_bd := (hg σ₁ (v + t) hge hσ₁_le2).2.1
      have hlog_add : Real.log (|v + t| + 3) ≤ Real.log (|v| + 3) + Real.log (|t| + 3) := by
        have h1 : |v + t| + 3 ≤ (|v| + 3) * (|t| + 3) := by
          have := abs_add_le v t; nlinarith [abs_nonneg v, abs_nonneg t]
        calc Real.log (|v + t| + 3) ≤ Real.log ((|v| + 3) * (|t| + 3)) := Real.log_le_log (by linarith [abs_nonneg (v + t)]) h1
          _ = Real.log (|v| + 3) + Real.log (|t| + 3) := Real.log_mul (by linarith [abs_nonneg v]) (by linarith [abs_nonneg t])
      have hpow9_add : Real.log (|v + t| + 3) ^ (9 : ℕ) ≤
          2 ^ (9 : ℕ) * Real.log (|v| + 3) ^ (9 : ℕ) + 2 ^ (9 : ℕ) * Real.log (|t| + 3) ^ (9 : ℕ) := by
        have ha : 0 ≤ Real.log (|v| + 3) := Real.log_nonneg (by linarith [abs_nonneg v])
        have hb : 0 ≤ Real.log (|t| + 3) := Real.log_nonneg (by linarith [abs_nonneg t])
        have hle_max : Real.log (|v| + 3) + Real.log (|t| + 3) ≤ 2 * max (Real.log (|v| + 3)) (Real.log (|t| + 3)) := by
          have hm1 := le_max_left (Real.log (|v| + 3)) (Real.log (|t| + 3))
          have hm2 := le_max_right (Real.log (|v| + 3)) (Real.log (|t| + 3))
          linarith
        have hmax : (Real.log (|v| + 3) + Real.log (|t| + 3)) ^ (9 : ℕ) ≤
            (2 * max (Real.log (|v| + 3)) (Real.log (|t| + 3))) ^ (9 : ℕ) :=
          pow_le_pow_left₀ (by linarith) hle_max 9
        have hmax2 : (2 * max (Real.log (|v| + 3)) (Real.log (|t| + 3))) ^ (9 : ℕ) ≤
            2 ^ (9 : ℕ) * Real.log (|v| + 3) ^ (9 : ℕ) + 2 ^ (9 : ℕ) * Real.log (|t| + 3) ^ (9 : ℕ) := by
          rw [mul_pow]
          rcases max_choice (Real.log (|v| + 3)) (Real.log (|t| + 3)) with hm | hm <;> rw [hm]
          · linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (9 : ℕ)) (pow_nonneg hb 9)]
          · linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (9 : ℕ)) (pow_nonneg ha 9)]
        exact (pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg (v + t)])) hlog_add 9).trans (hmax.trans hmax2)
      have hv_bd : Real.log (|v| + 3) ^ (9 : ℕ) ≤ 2 * 18 ^ (9 : ℕ) * |v| ^ (1 / 2 : ℝ) := by
        have h1 := log_pow9_le (y := |v| + 3) (by linarith)
        have h2 : (|v| + 3) ^ (1 / 2 : ℝ) ≤ 2 * |v| ^ (1 / 2 : ℝ) := by
          calc (|v| + 3) ^ (1 / 2 : ℝ) ≤ (2 * |v|) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
            _ = 2 ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) (abs_nonneg v)
            _ ≤ 2 * |v| ^ (1 / 2 : ℝ) := by
                have h2le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
                  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
                exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg (abs_nonneg v) _)
        nlinarith [show (0 : ℝ) ≤ (18 : ℝ) ^ (9 : ℕ) by positivity]
      have ht_bd : Real.log (|t| + 3) ^ (9 : ℕ) ≤ 4 ^ (9 : ℕ) * Real.log u ^ (14 : ℕ) := by
        calc Real.log (|t| + 3) ^ (9 : ℕ) ≤ (4 * Real.log u ^ (10000 / 6667 : ℝ)) ^ (9 : ℕ) :=
              pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg t])) hlogt3_le 9
          _ = 4 ^ (9 : ℕ) * (Real.log u ^ (10000 / 6667 : ℝ)) ^ (9 : ℕ) := by rw [mul_pow]
          _ = 4 ^ (9 : ℕ) * Real.log u ^ (90000 / 6667 : ℝ) := by
              rw [← Real.rpow_natCast (Real.log u ^ (10000 / 6667 : ℝ)), ← Real.rpow_mul hlu_pos.le]; norm_num
          _ ≤ 4 ^ (9 : ℕ) * Real.log u ^ (14 : ℕ) := by
              rw [← Real.rpow_natCast (Real.log u) 14]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)
      have hpow_norm : ‖(u : ℂ) ^ ((σ₁ : ℂ) + Complex.I * v + 2)‖ = Real.exp 1 * u ^ 3 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
        have hre : ((σ₁ : ℂ) + Complex.I * v + 2).re = (3 : ℕ) + 1 / Real.log u := by simp [σ₁]; push_cast; ring
        rw [hre, Real.rpow_add hu_pos, Real.rpow_natCast, Real.rpow_def_of_pos hu_pos,
          mul_one_div_cancel hlu_pos.ne']; ring
      have hden := (norm_denom_ge (σ := σ₁) (u := v) (by linarith)).2
      have hv_pos : 0 < |v| := by linarith
      have harg : (σ₁ : ℂ) + Complex.I * (v : ℂ) + Complex.I * (t : ℂ) = (σ₁ : ℂ) + Complex.I * ((v + t : ℝ) : ℂ) := by
        push_cast; ring
      dsimp only [F]
      rw [harg, norm_div, norm_mul, hpow_norm]
      calc ‖g (σ₁ + Complex.I * ((v + t : ℝ) : ℂ))‖ * (Real.exp 1 * u ^ 3) /
            ‖((σ₁ : ℂ) + Complex.I * v) * ((σ₁ : ℂ) + Complex.I * v + 1) * ((σ₁ : ℂ) + Complex.I * v + 2)‖
          ≤ (A * Real.log (|v + t| + 3) ^ (9 : ℕ)) * (Real.exp 1 * u ^ 3) / |v| ^ 3 := by
            have hlg_nn : 0 ≤ Real.log (|v + t| + 3) := Real.log_nonneg (by linarith [abs_nonneg (v + t)])
            exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hg_bd (by positivity)) (by positivity) hden
        _ ≤ (A * (2 ^ (9 : ℕ) * (2 * 18 ^ (9 : ℕ) * |v| ^ (1 / 2 : ℝ)) +
              2 ^ (9 : ℕ) * (4 ^ (9 : ℕ) * Real.log u ^ (14 : ℕ)))) * (Real.exp 1 * u ^ 3) / |v| ^ 3 := by
            have hcomb : Real.log (|v + t| + 3) ^ (9 : ℕ) ≤
                2 ^ (9 : ℕ) * (2 * 18 ^ (9 : ℕ) * |v| ^ (1 / 2 : ℝ)) +
                2 ^ (9 : ℕ) * (4 ^ (9 : ℕ) * Real.log u ^ (14 : ℕ)) := by
              nlinarith [hpow9_add, hv_bd, ht_bd]
            gcongr
        _ = Btail1 * |v| ^ (-(5 / 2 : ℝ)) + Btail2 * |v| ^ (-(3 : ℝ)) := by
            have hrp1 : |v| ^ (1 / 2 : ℝ) / |v| ^ (3 : ℕ) = |v| ^ (-(5 / 2 : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_sub hv_pos]; norm_num
            have hrp2 : 1 / |v| ^ (3 : ℕ) = |v| ^ (-(3 : ℝ)) := by
              rw [Real.rpow_neg hv_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
            dsimp only [Btail1, Btail2]
            rw [← hrp1, ← hrp2]; ring
    -- Differentiability of `F` on `[σ₀, σ₁] × [-T, T]`:
    have hF_diff_rect : DifferentiableOn ℂ F (Set.uIcc σ₀ σ₁ ×ℂ Set.uIcc (-T) T) := by
      intro s hs
      rw [Set.uIcc_of_le hσ₀_le_σ₁, Set.uIcc_of_le (by linarith : -T ≤ T)] at hs
      have hs_re : σ₀ ≤ s.re ∧ s.re ≤ σ₁ := hs.1
      have hs_im : -T ≤ s.im ∧ s.im ≤ T := hs.2
      have habs_im : |s.im + t| ≤ |t| + T := by
        have := abs_add_le s.im t
        have h1 : |s.im| ≤ T := abs_le.2 hs_im
        linarith
      have hge_s : 1 - c / Real.log (|s.im + t| + 3) ^ (66668 / 100000 : ℝ) ≤ s.re := by
        have hlog_le : Real.log (|s.im + t| + 3) ≤ Real.log (|t| + T + 3) :=
          Real.log_le_log (by linarith [abs_nonneg (s.im + t)]) (by linarith)
        have hpow_le : Real.log (|s.im + t| + 3) ^ (66668 / 100000 : ℝ) ≤
            Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ) :=
          Real.rpow_le_rpow (Real.log_nonneg (by linarith [abs_nonneg (s.im + t)])) hlog_le (by norm_num)
        have hdiv : c / Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ) ≤
            c / Real.log (|s.im + t| + 3) ^ (66668 / 100000 : ℝ) :=
          div_le_div_of_nonneg_left hc_pos.le
            (Real.rpow_pos_of_pos (Real.log_pos (by linarith [abs_nonneg (s.im + t)])) _) hpow_le
        dsimp only [σ₀] at hs_re; linarith
      have hseq : s + Complex.I * t = (s.re : ℂ) + Complex.I * ((s.im + t : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      have hg_diff : DifferentiableAt ℂ (fun z : ℂ => g (z + Complex.I * t)) s := by
        have h1 : DifferentiableAt ℂ g (s + Complex.I * t) := by
          rw [hseq]; exact (hg s.re (s.im + t) hge_s (hs_re.2.trans hσ₁_le2)).1
        exact h1.comp s (differentiableAt_id.add (differentiableAt_const _))
      have hpow_diff : DifferentiableAt ℂ (fun z : ℂ => (u : ℂ) ^ (z + 2)) s :=
        (differentiableAt_const (u : ℂ)).cpow (differentiableAt_id.add (differentiableAt_const 2))
          (Or.inl (by simp [hu_pos] : 0 < ((u : ℂ)).re))
      have hden_ne : s * (s + 1) * (s + 2) ≠ 0 := by
        have h0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
        have h1 : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
        have h2 : s + 2 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
        exact mul_ne_zero (mul_ne_zero h0 h1) h2
      have hden_diff : DifferentiableAt ℂ (fun z : ℂ => z * (z + 1) * (z + 2)) s :=
        (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))).mul
          (differentiableAt_id.add (differentiableAt_const 2))
      exact ((hg_diff.mul hpow_diff).div hden_diff hden_ne).differentiableWithinAt
    -- Continuity and integrability of `F (σ₁ + I * v)` and `P (v)` on `ℝ`:
    have hF_cont_vert : Continuous (fun v : ℝ => F (σ₁ + Complex.I * v)) := by
      refine continuous_iff_continuousAt.2 fun v => ?_
      have hge : 1 - c / Real.log (|v + t| + 3) ^ (66668 / 100000 : ℝ) ≤ σ₁ := by
        have : 0 ≤ c / Real.log (|v + t| + 3) ^ (66668 / 100000 : ℝ) :=
          div_nonneg hc_pos.le (Real.rpow_nonneg (Real.log_nonneg (by linarith [abs_nonneg (v + t)])) _)
        linarith
      have hseq : (σ₁ : ℂ) + Complex.I * (v : ℂ) + Complex.I * (t : ℂ) = (σ₁ : ℂ) + Complex.I * ((v + t : ℝ) : ℂ) := by
        push_cast; ring
      have hg_d : DifferentiableAt ℂ (fun z : ℂ => g (z + Complex.I * t)) ((σ₁ : ℂ) + Complex.I * v) := by
        have h1 : DifferentiableAt ℂ g ((σ₁ : ℂ) + Complex.I * v + Complex.I * t) := by
          rw [hseq]; exact (hg σ₁ (v + t) hge hσ₁_le2).1
        exact h1.comp ((σ₁ : ℂ) + Complex.I * v) (differentiableAt_id.add (differentiableAt_const _))
      have hden_ne : ((σ₁ : ℂ) + Complex.I * v) * ((σ₁ : ℂ) + Complex.I * v + 1) * ((σ₁ : ℂ) + Complex.I * v + 2) ≠ 0 := by
        have h0 : (σ₁ : ℂ) + Complex.I * v ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
        have h1 : (σ₁ : ℂ) + Complex.I * v + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
        have h2 : (σ₁ : ℂ) + Complex.I * v + 2 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
        exact mul_ne_zero (mul_ne_zero h0 h1) h2
      have hpow : DifferentiableAt ℂ (fun z : ℂ => (u : ℂ) ^ (z + 2)) ((σ₁ : ℂ) + Complex.I * v) :=
        (differentiableAt_const (u : ℂ)).cpow (differentiableAt_id.add (differentiableAt_const 2))
          (Or.inl (by simp [hu_pos] : 0 < ((u : ℂ)).re))
      have hden : DifferentiableAt ℂ (fun z : ℂ => z * (z + 1) * (z + 2)) ((σ₁ : ℂ) + Complex.I * v) :=
        (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))).mul
          (differentiableAt_id.add (differentiableAt_const 2))
      have hFd : DifferentiableAt ℂ F ((σ₁ : ℂ) + Complex.I * v) := (hg_d.mul hpow).div hden hden_ne
      have hlin : Continuous (fun w : ℝ => (σ₁ : ℂ) + Complex.I * (w : ℂ)) :=
        continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
      exact ContinuousAt.comp (g := F) (f := fun w : ℝ => (σ₁ : ℂ) + Complex.I * (w : ℂ)) hFd.continuousAt hlin.continuousAt
    have hF_int : Integrable (fun v : ℝ => F (σ₁ + Complex.I * v)) volume := by
      have htail_int : IntegrableOn (fun v : ℝ => Btail1 * |v| ^ (-(5 / 2 : ℝ)) + Btail2 * |v| ^ (-(3 : ℝ)))
          (Set.Ici 3) volume := by
        have h1 : IntegrableOn (fun v : ℝ => v ^ (-(5 / 2 : ℝ))) (Set.Ioi (3 : ℝ)) volume :=
          integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 3)
        have h2 : IntegrableOn (fun v : ℝ => v ^ (-(3 : ℝ))) (Set.Ioi (3 : ℝ)) volume :=
          integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) < -1) (by norm_num : (0 : ℝ) < 3)
        have hIoi : IntegrableOn (fun v : ℝ => Btail1 * v ^ (-(5 / 2 : ℝ)) + Btail2 * v ^ (-(3 : ℝ))) (Set.Ioi (3 : ℝ)) volume :=
          (h1.const_mul Btail1).add (h2.const_mul Btail2)
        have hIci : IntegrableOn (fun v : ℝ => Btail1 * v ^ (-(5 / 2 : ℝ)) + Btail2 * v ^ (-(3 : ℝ))) (Set.Ici (3 : ℝ)) volume := by
          rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact hIoi
        refine hIci.congr_fun (fun v hv => ?_) measurableSet_Ici
        simp only [abs_of_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hv)]
      have htail_neg : IntegrableOn (fun v : ℝ => Btail1 * |v| ^ (-(5 / 2 : ℝ)) + Btail2 * |v| ^ (-(3 : ℝ)))
          (Set.Iic (-3)) volume := by
        have hcomp := htail_int.comp_neg
        convert hcomp using 1
        · ext v; simp [Set.mem_Iic, Set.mem_Ici]
        · funext v; simp [abs_neg]
      have hmid : IntegrableOn (fun v : ℝ => F (σ₁ + Complex.I * v)) (Set.Icc (-3) 3) volume :=
        hF_cont_vert.continuousOn.integrableOn_compact isCompact_Icc
      have hpos : IntegrableOn (fun v : ℝ => F (σ₁ + Complex.I * v)) (Set.Ici 3) volume :=
        htail_int.mono' hF_cont_vert.aestronglyMeasurable.restrict
          ((ae_restrict_iff' measurableSet_Ici).2 (Filter.Eventually.of_forall fun v hv =>
            hF_norm_tail v (by rw [abs_of_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hv)]; exact hv)))
      have hneg : IntegrableOn (fun v : ℝ => F (σ₁ + Complex.I * v)) (Set.Iic (-3)) volume :=
        htail_neg.mono' hF_cont_vert.aestronglyMeasurable.restrict
          ((ae_restrict_iff' measurableSet_Iic).2 (Filter.Eventually.of_forall fun v hv =>
            hF_norm_tail v (by have hv' : v ≤ -3 := hv; rw [abs_of_neg (by linarith)]; linarith)))
      have hunion : (Set.Iic (-3 : ℝ) ∪ Set.Icc (-3) 3) ∪ Set.Ici 3 = Set.univ := by
        ext v; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
        by_cases h1 : v ≤ -3
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : v ≤ 3
          · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
          · exact Or.inr (by linarith)
      rw [← integrableOn_univ, ← hunion]
      exact (hneg.union hmid).union hpos
    have hP_int : Integrable (fun v : ℝ =>
        (1 / (((σ₁ : ℂ) + Complex.I * (v + t)) - 1)) * (u : ℂ) ^ ((σ₁ : ℂ) + Complex.I * v + 2) /
          (((σ₁ : ℂ) + Complex.I * v) * ((σ₁ : ℂ) + Complex.I * v + 1) * ((σ₁ : ℂ) + Complex.I * v + 2))) volume := by
      have hP_cont : Continuous (fun v : ℝ =>
          (1 / (((σ₁ : ℂ) + Complex.I * (v + t)) - 1)) * (u : ℂ) ^ ((σ₁ : ℂ) + Complex.I * v + 2) /
            (((σ₁ : ℂ) + Complex.I * v) * ((σ₁ : ℂ) + Complex.I * v + 1) * ((σ₁ : ℂ) + Complex.I * v + 2))) := by
        refine continuous_iff_continuousAt.2 fun v => ?_
        have hne1 : ((σ₁ : ℂ) + Complex.I * ((v : ℂ) + (t : ℂ))) - 1 ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        have hne2 : ((σ₁ : ℂ) + Complex.I * v) * ((σ₁ : ℂ) + Complex.I * v + 1) * ((σ₁ : ℂ) + Complex.I * v + 2) ≠ 0 := by
          have h0 : (σ₁ : ℂ) + Complex.I * v ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
          have h1 : (σ₁ : ℂ) + Complex.I * v + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
          have h2 : (σ₁ : ℂ) + Complex.I * v + 2 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
          exact mul_ne_zero (mul_ne_zero h0 h1) h2
        have hlin : Continuous (fun w : ℝ => (σ₁ : ℂ) + Complex.I * (w : ℂ)) :=
          continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
        have hcp : ContinuousAt (fun w : ℝ => (u : ℂ) ^ ((σ₁ : ℂ) + Complex.I * w + 2)) v := by
          have hd : DifferentiableAt ℂ (fun z : ℂ => (u : ℂ) ^ (z + 2)) ((σ₁ : ℂ) + Complex.I * v) :=
            (differentiableAt_const (u : ℂ)).cpow (differentiableAt_id.add (differentiableAt_const 2))
              (Or.inl (by simp [hu_pos] : 0 < ((u : ℂ)).re))
          exact ContinuousAt.comp (g := fun z : ℂ => (u : ℂ) ^ (z + 2))
            (f := fun w : ℝ => (σ₁ : ℂ) + Complex.I * (w : ℂ)) hd.continuousAt hlin.continuousAt
        have hsub_c : Continuous (fun w : ℝ => ((σ₁ : ℂ) + Complex.I * ((w : ℂ) + (t : ℂ))) - 1) :=
          (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.add continuous_const))).sub continuous_const
        have hden_c : Continuous (fun w : ℝ =>
            ((σ₁ : ℂ) + Complex.I * (w : ℂ)) * ((σ₁ : ℂ) + Complex.I * (w : ℂ) + 1) * ((σ₁ : ℂ) + Complex.I * (w : ℂ) + 2)) :=
          (hlin.mul (hlin.add continuous_const)).mul (hlin.add continuous_const)
        exact ((continuousAt_const.div hsub_c.continuousAt hne1).mul hcp).div hden_c.continuousAt hne2
      let C_P : ℝ := (Real.log u * Real.exp 1 * u ^ 3) * 2
      refine (integrable_inv_one_add_sq.const_mul C_P).mono' hP_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => ?_)
      have h1 : 1 / Real.log u ≤ ‖((σ₁ : ℂ) + Complex.I * ((v : ℂ) + (t : ℂ))) - 1‖ := by
        calc 1 / Real.log u = |(((σ₁ : ℂ) + Complex.I * ((v : ℂ) + (t : ℂ))) - 1).re| := by
              simp [σ₁, abs_of_pos hlu_pos]
          _ ≤ _ := Complex.abs_re_le_norm _
      have hpow_norm : ‖(u : ℂ) ^ ((σ₁ : ℂ) + Complex.I * v + 2)‖ = Real.exp 1 * u ^ 3 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
        have hre : ((σ₁ : ℂ) + Complex.I * v + 2).re = (3 : ℕ) + 1 / Real.log u := by simp [σ₁]; push_cast; ring
        rw [hre, Real.rpow_add hu_pos, Real.rpow_natCast, Real.rpow_def_of_pos hu_pos,
          mul_one_div_cancel hlu_pos.ne']; ring
      have hden := (norm_denom_ge (σ := σ₁) (u := v) (by linarith)).1
      rw [norm_div, norm_mul, norm_div, norm_one, hpow_norm]
      have hinv1 : 1 / ‖((σ₁ : ℂ) + Complex.I * ((v : ℂ) + (t : ℂ))) - 1‖ ≤ Real.log u := by
        rw [div_le_iff₀ (lt_of_lt_of_le (div_pos one_pos hlu_pos) h1)]
        have := mul_le_mul_of_nonneg_left h1 hlu_pos.le
        rwa [mul_one_div_cancel hlu_pos.ne'] at this
      calc (1 / ‖((σ₁ : ℂ) + Complex.I * ((v : ℂ) + (t : ℂ))) - 1‖) * (Real.exp 1 * u ^ 3) /
            ‖((σ₁ : ℂ) + Complex.I * v) * ((σ₁ : ℂ) + Complex.I * v + 1) * ((σ₁ : ℂ) + Complex.I * v + 2)‖
          ≤ (Real.log u * (Real.exp 1 * u ^ 3)) / ((1 / 2) * (1 + v ^ 2)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hinv1 (by positivity)) (by positivity) hden
        _ = C_P * (1 + v ^ 2)⁻¹ := by dsimp [C_P]; field_simp
    -- Rewrite `psi2T t u` as `(1/(2π)) ∫ F + pole`:
    have hpsi2_split : psi2T t u =
        ((1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, F (σ₁ + Complex.I * v)) +
        ((1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ,
          (1 / (((σ₁ : ℂ) + Complex.I * (v + t)) - 1)) * (u : ℂ) ^ ((σ₁ : ℂ) + Complex.I * v + 2) /
            (((σ₁ : ℂ) + Complex.I * v) * ((σ₁ : ℂ) + Complex.I * v + 1) * ((σ₁ : ℂ) + Complex.I * v + 2))) := by
      rw [show psi2T t u = _ from hPerron u σ₁ t hu_ge1 hσ₁_gt1 hσ₁_le2, ← mul_add, ← integral_add hF_int hP_int]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      dsimp only; rw [hF_vert_eq v]; ring
    -- Split `∫ F` into `[-T, T]`, `Iic (-T)`, `Ioi T`:
    have hsplit : ∫ v : ℝ, F (σ₁ + Complex.I * v) =
        (∫ v in (-T)..T, F (σ₁ + Complex.I * v)) +
        (∫ v in Set.Iic (-T), F (σ₁ + Complex.I * v)) +
        (∫ v in Set.Ioi T, F (σ₁ + Complex.I * v)) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have h12 : Disjoint (Set.Iic (-T)) (Set.Ioc (-T) T) := by
        rw [Set.disjoint_left]; intro v h1 h2; simp only [Set.mem_Iic, Set.mem_Ioc] at h1 h2; linarith
      have h123 : Disjoint (Set.Iic (-T) ∪ Set.Ioc (-T) T) (Set.Ioi T) := by
        rw [Set.disjoint_left]; intro v h1 h2
        simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi] at h1 h2
        rcases h1 with h1 | h1 <;> linarith
      have hunion : (Set.Iic (-T) ∪ Set.Ioc (-T) T) ∪ Set.Ioi T = Set.univ := by
        ext v; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi, Set.mem_univ, iff_true]
        by_cases h1 : v ≤ -T
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : v ≤ T
          · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
          · exact Or.inr (by linarith)
      have h_all : ∫ v : ℝ, F (σ₁ + Complex.I * v) =
          ∫ v in (Set.Iic (-T) ∪ Set.Ioc (-T) T) ∪ Set.Ioi T, F (σ₁ + Complex.I * v) := by
        rw [hunion, setIntegral_univ]
      rw [h_all,
        setIntegral_union h123 measurableSet_Ioi hF_int.integrableOn hF_int.integrableOn,
        setIntegral_union h12 measurableSet_Ioc hF_int.integrableOn hF_int.integrableOn]
      ring
    -- 1. Vertical tails:
    have hIoi1 : ∫ v in Set.Ioi T, v ^ (-(5 / 2 : ℝ)) = (2 / 3 : ℝ) * T ^ (-(3 / 2 : ℝ)) := by
      rw [integral_Ioi_rpow_of_lt (by norm_num : -(5 / 2 : ℝ) < -1) hT_pos]
      have : (-(5 / 2 : ℝ) + 1) = -(3 / 2 : ℝ) := by norm_num
      rw [this]; ring
    have hIoi2 : ∫ v in Set.Ioi T, v ^ (-(3 : ℝ)) = (1 / 2 : ℝ) * T ^ (-(2 : ℝ)) := by
      rw [integral_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) < -1) hT_pos]
      have : (-(3 : ℝ) + 1) = -(2 : ℝ) := by norm_num
      rw [this]; ring
    have htail_pos : ‖∫ v in Set.Ioi T, F (σ₁ + Complex.I * v)‖ ≤
        Btail1 * ((2 / 3 : ℝ) * T ^ (-(3 / 2 : ℝ))) + Btail2 * ((1 / 2 : ℝ) * T ^ (-(2 : ℝ))) := by
      have hi1 : IntegrableOn (fun v : ℝ => Btail1 * v ^ (-(5 / 2 : ℝ))) (Set.Ioi T) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 2 : ℝ) < -1) hT_pos).const_mul Btail1
      have hi2 : IntegrableOn (fun v : ℝ => Btail2 * v ^ (-(3 : ℝ))) (Set.Ioi T) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) < -1) hT_pos).const_mul Btail2
      calc ‖∫ v in Set.Ioi T, F (σ₁ + Complex.I * v)‖
          ≤ ∫ v in Set.Ioi T, ‖F (σ₁ + Complex.I * v)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ v in Set.Ioi T, (Btail1 * v ^ (-(5 / 2 : ℝ)) + Btail2 * v ^ (-(3 : ℝ))) := by
            refine setIntegral_mono_on hF_int.integrableOn.norm (hi1.add hi2) measurableSet_Ioi fun v hv => ?_
            have hv3 : 3 ≤ |v| := by rw [abs_of_pos (lt_trans hT_pos hv)]; linarith [Set.mem_Ioi.1 hv]
            have h1 := hF_norm_tail v hv3
            rwa [abs_of_pos (lt_trans hT_pos hv)] at h1
        _ = Btail1 * (∫ v in Set.Ioi T, v ^ (-(5 / 2 : ℝ))) + Btail2 * (∫ v in Set.Ioi T, v ^ (-(3 : ℝ))) := by
            rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
        _ = _ := by rw [hIoi1, hIoi2]
    have htail_neg : ‖∫ v in Set.Iic (-T), F (σ₁ + Complex.I * v)‖ ≤
        Btail1 * ((2 / 3 : ℝ) * T ^ (-(3 / 2 : ℝ))) + Btail2 * ((1 / 2 : ℝ) * T ^ (-(2 : ℝ))) := by
      have hi_pos : IntegrableOn (fun v : ℝ => Btail1 * v ^ (-(5 / 2 : ℝ)) + Btail2 * v ^ (-(3 : ℝ))) (Set.Ici T) volume := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        exact ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 2 : ℝ) < -1) hT_pos).const_mul Btail1).add
           ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) < -1) hT_pos).const_mul Btail2)
      have hint_dom : IntegrableOn (fun v : ℝ => Btail1 * (-v) ^ (-(5 / 2 : ℝ)) + Btail2 * (-v) ^ (-(3 : ℝ)))
          (Set.Iic (-T)) volume := by
        have hcomp := hi_pos.comp_neg
        convert hcomp using 1; ext v; simp
      have hdom_eq : ∫ v in Set.Iic (-T), (Btail1 * (-v) ^ (-(5 / 2 : ℝ)) + Btail2 * (-v) ^ (-(3 : ℝ))) =
          Btail1 * ((2 / 3 : ℝ) * T ^ (-(3 / 2 : ℝ))) + Btail2 * ((1 / 2 : ℝ) * T ^ (-(2 : ℝ))) := by
        have h1 : ∫ v in Set.Iic (-T), (Btail1 * (-v) ^ (-(5 / 2 : ℝ)) + Btail2 * (-v) ^ (-(3 : ℝ))) =
            ∫ v in Set.Ici T, (Btail1 * v ^ (-(5 / 2 : ℝ)) + Btail2 * v ^ (-(3 : ℝ))) := by
          rw [← MeasureTheory.integral_indicator measurableSet_Ici,
            ← MeasureTheory.integral_indicator measurableSet_Iic]
          have hneg := MeasureTheory.integral_neg_eq_self
            (fun v : ℝ => (Set.Ici T).indicator (fun w => Btail1 * w ^ (-(5 / 2 : ℝ)) + Btail2 * w ^ (-(3 : ℝ))) v) volume
          convert hneg using 1
          congr 1; funext x
          by_cases hx : x ≤ -T
          · have hx' : T ≤ -x := by linarith
            simp [Set.indicator_of_mem, hx, hx']
          · have hx' : ¬ T ≤ -x := by linarith
            simp [Set.indicator_of_notMem, hx, hx']
        rw [h1, integral_Ici_eq_integral_Ioi,
          integral_add ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 2 : ℝ) < -1) hT_pos).const_mul Btail1)
            ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) < -1) hT_pos).const_mul Btail2),
          integral_const_mul, integral_const_mul, hIoi1, hIoi2]
      calc ‖∫ v in Set.Iic (-T), F (σ₁ + Complex.I * v)‖
          ≤ ∫ v in Set.Iic (-T), ‖F (σ₁ + Complex.I * v)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ v in Set.Iic (-T), (Btail1 * (-v) ^ (-(5 / 2 : ℝ)) + Btail2 * (-v) ^ (-(3 : ℝ))) := by
            refine setIntegral_mono_on hF_int.integrableOn.norm hint_dom measurableSet_Iic fun v hv => ?_
            have hv_neg : v < 0 := lt_of_le_of_lt hv (by linarith)
            have hv3 : 3 ≤ |v| := by rw [abs_of_neg hv_neg]; linarith [Set.mem_Iic.1 hv]
            have h1 := hF_norm_tail v hv3
            rwa [abs_of_neg hv_neg] at h1
        _ = _ := hdom_eq
    -- 2. Cauchy's theorem on `[σ₀, σ₁] × [-T, T]`:
    have hCauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      ((σ₀ : ℂ) + (-T : ℝ) * Complex.I) ((σ₁ : ℂ) + (T : ℝ) * Complex.I)
      (by
        have hre1 : ((σ₀ : ℂ) + (-T : ℝ) * Complex.I).re = σ₀ := by simp
        have hre2 : ((σ₁ : ℂ) + (T : ℝ) * Complex.I).re = σ₁ := by simp
        have him1 : ((σ₀ : ℂ) + (-T : ℝ) * Complex.I).im = -T := by simp
        have him2 : ((σ₁ : ℂ) + (T : ℝ) * Complex.I).im = T := by simp
        rw [hre1, hre2, him1, him2]; exact hF_diff_rect)
    have hrect_rearrange :
        ∫ v in (-T)..T, F (σ₁ + Complex.I * v) =
          (∫ v in (-T)..T, F (σ₀ + Complex.I * v)) +
          Complex.I * ((∫ σ in σ₀..σ₁, F (σ + (-T : ℝ) * Complex.I)) -
                       (∫ σ in σ₀..σ₁, F (σ + (T : ℝ) * Complex.I))) := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.I_im, Complex.ofReal_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
        mul_one, zero_add, smul_eq_mul] at hCauchy
      have hcomm1 : (∫ y : ℝ in (-T)..T, F (↑σ₁ + ↑y * Complex.I)) = ∫ v in (-T)..T, F (σ₁ + Complex.I * v) :=
        intervalIntegral.integral_congr fun v _ => by ring_nf
      have hcomm2 : (∫ y : ℝ in (-T)..T, F (↑σ₀ + ↑y * Complex.I)) = ∫ v in (-T)..T, F (σ₀ + Complex.I * v) :=
        intervalIntegral.integral_congr fun v _ => by ring_nf
      rw [hcomm1, hcomm2] at hCauchy
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -Complex.I * hCauchy + (∫ v in (-T)..T, F (σ₁ + Complex.I * v)) * hI2
        - (∫ v in (-T)..T, F (σ₀ + Complex.I * v)) * hI2
    -- 3. Horizontal edges `σ ∈ [σ₀, σ₁]`, `Im = ±T`:
    have hhoriz_bd : ∀ sgn : ℝ, |sgn| = T →
        ‖∫ σ in σ₀..σ₁, F (σ + (sgn : ℂ) * Complex.I)‖ ≤
          A * Real.log (|t| + T + 3) ^ (9 : ℕ) * (Real.exp 1 * u ^ 3) / T ^ 3 := by
      intro sgn hsgn
      have hbd_pt : ∀ σ ∈ Set.uIoc σ₀ σ₁,
          ‖F (σ + (sgn : ℂ) * Complex.I)‖ ≤ A * Real.log (|t| + T + 3) ^ (9 : ℕ) * (Real.exp 1 * u ^ 3) / T ^ 3 := by
        intro σ hσ
        rw [Set.uIoc_of_le hσ₀_le_σ₁] at hσ
        have hσ_ge : σ₀ ≤ σ := hσ.1.le
        have hσ_le : σ ≤ σ₁ := hσ.2
        have habs_st : |sgn + t| ≤ |t| + T := by have := abs_add_le sgn t; linarith
        have hlog_le : Real.log (|sgn + t| + 3) ≤ Real.log (|t| + T + 3) :=
          Real.log_le_log (by linarith [abs_nonneg (sgn + t)]) (by linarith)
        have hge : 1 - c / Real.log (|sgn + t| + 3) ^ (66668 / 100000 : ℝ) ≤ σ := by
          have hpow_le : Real.log (|sgn + t| + 3) ^ (66668 / 100000 : ℝ) ≤
              Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ) :=
            Real.rpow_le_rpow (Real.log_nonneg (by linarith [abs_nonneg (sgn + t)])) hlog_le (by norm_num)
          have hdiv : c / Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ) ≤
              c / Real.log (|sgn + t| + 3) ^ (66668 / 100000 : ℝ) :=
            div_le_div_of_nonneg_left hc_pos.le
              (Real.rpow_pos_of_pos (Real.log_pos (by linarith [abs_nonneg (sgn + t)])) _) hpow_le
          dsimp only [σ₀] at hσ_ge; linarith
        have hseq : (σ : ℂ) + (sgn : ℂ) * Complex.I = (σ : ℂ) + Complex.I * (sgn : ℂ) := by ring
        rw [hseq]
        have harg : (σ : ℂ) + Complex.I * (sgn : ℂ) + Complex.I * (t : ℂ) = (σ : ℂ) + Complex.I * ((sgn + t : ℝ) : ℂ) := by
          push_cast; ring
        have hg_bd := (hg σ (sgn + t) hge (hσ_le.trans hσ₁_le2)).2.1
        have hpow_norm : ‖(u : ℂ) ^ ((σ : ℂ) + Complex.I * sgn + 2)‖ ≤ Real.exp 1 * u ^ 3 := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, show ((σ : ℂ) + Complex.I * sgn + 2).re = σ + 2 by simp]
          calc u ^ (σ + 2) ≤ u ^ (σ₁ + 2) := Real.rpow_le_rpow_of_exponent_le hu_ge1 (by linarith)
            _ = Real.exp 1 * u ^ 3 := by
                have : σ₁ + 2 = (3 : ℕ) + 1 / Real.log u := by dsimp [σ₁]; push_cast; ring
                rw [this, Real.rpow_add hu_pos, Real.rpow_natCast, Real.rpow_def_of_pos hu_pos,
                  mul_one_div_cancel hlu_pos.ne']; ring
        have hden := (norm_denom_ge (σ := σ) (u := sgn) (by linarith)).2
        rw [hsgn] at hden
        dsimp only [F]
        rw [harg, norm_div, norm_mul]
        calc ‖g (σ + Complex.I * ((sgn + t : ℝ) : ℂ))‖ * ‖(u : ℂ) ^ ((σ : ℂ) + Complex.I * sgn + 2)‖ /
              ‖((σ : ℂ) + Complex.I * sgn) * ((σ : ℂ) + Complex.I * sgn + 1) * ((σ : ℂ) + Complex.I * sgn + 2)‖
            ≤ (A * Real.log (|t| + T + 3) ^ (9 : ℕ)) * (Real.exp 1 * u ^ 3) / T ^ 3 := by
              refine div_le_div₀ (by positivity) ?_ (by positivity) hden
              refine mul_le_mul ?_ hpow_norm (norm_nonneg _) (by positivity)
              exact hg_bd.trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg (sgn + t)])) hlog_le 9) hA_pos.le)
          _ = _ := by ring
      have hlen : |σ₁ - σ₀| ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]
        have h1 : 1 / Real.log u ≤ 1 / 2 := by rw [div_le_iff₀ hlu_pos]; linarith
        have h2 : c / Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ) ≤ 1 / 4 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        dsimp only [σ₁, σ₀]; linarith
      calc ‖∫ σ in σ₀..σ₁, F (σ + (sgn : ℂ) * Complex.I)‖
          ≤ (A * Real.log (|t| + T + 3) ^ (9 : ℕ) * (Real.exp 1 * u ^ 3) / T ^ 3) * |σ₁ - σ₀| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbd_pt
        _ ≤ A * Real.log (|t| + T + 3) ^ (9 : ℕ) * (Real.exp 1 * u ^ 3) / T ^ 3 := by
            have hnn : 0 ≤ A * Real.log (|t| + T + 3) ^ (9 : ℕ) * (Real.exp 1 * u ^ 3) / T ^ 3 := by positivity
            nlinarith
    -- 4. Left vertical edge `Re = σ₀`, `v ∈ [-T, T]`:
    have hleft_bd : ‖∫ v in (-T)..T, F (σ₀ + Complex.I * v)‖ ≤
        (2 * Real.pi * A * Real.log (|t| + T + 3) ^ (9 : ℕ)) * u ^ 3 *
          Real.exp (-c * Real.log u / Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ)) := by
      have hpow_sig0 : u ^ (σ₀ + 2) =
          u ^ 3 * Real.exp (-c * Real.log u / Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ)) := by
        have : σ₀ + 2 = (3 : ℕ) + (-c / Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ)) := by
          dsimp [σ₀]; push_cast; ring
        rw [this, Real.rpow_add hu_pos, Real.rpow_natCast, Real.rpow_def_of_pos hu_pos]
        congr 2; ring
      have hcont_left : ContinuousOn (fun v : ℝ => F (σ₀ + Complex.I * v)) (Set.uIcc (-T) T) := by
        have hlin : Continuous (fun w : ℝ => (σ₀ : ℂ) + Complex.I * (w : ℂ)) :=
          continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
        refine hF_diff_rect.continuousOn.comp hlin.continuousOn fun w hw => ?_
        exact ⟨by simp [Set.left_mem_uIcc], by simpa using hw⟩
      have hint_inv : IntervalIntegrable (fun v : ℝ =>
          (2 * A * Real.log (|t| + T + 3) ^ (9 : ℕ) * u ^ 3 *
            Real.exp (-c * Real.log u / Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ))) *
            (1 + v ^ 2)⁻¹) volume (-T) T :=
        (integrable_inv_one_add_sq.const_mul _).intervalIntegrable
      have hint_atan : ∫ v in (-T)..T, (1 + v ^ 2)⁻¹ ≤ Real.pi := by
        rw [integral_inv_one_add_sq]
        linarith [Real.arctan_lt_pi_div_two T, Real.neg_pi_div_two_lt_arctan (-T)]
      calc ‖∫ v in (-T)..T, F (σ₀ + Complex.I * v)‖
          ≤ ∫ v in (-T)..T, ‖F (σ₀ + Complex.I * v)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ v in (-T)..T,
              (2 * A * Real.log (|t| + T + 3) ^ (9 : ℕ) * u ^ 3 *
                Real.exp (-c * Real.log u / Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ))) *
                (1 + v ^ 2)⁻¹ := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (hcont_left.norm.intervalIntegrable) hint_inv fun v hv => ?_
            have hv_abs : |v| ≤ T := abs_le.2 hv
            have habs_vt : |v + t| ≤ |t| + T := by have := abs_add_le v t; linarith
            have hlog_le : Real.log (|v + t| + 3) ≤ Real.log (|t| + T + 3) :=
              Real.log_le_log (by linarith [abs_nonneg (v + t)]) (by linarith)
            have hge : 1 - c / Real.log (|v + t| + 3) ^ (66668 / 100000 : ℝ) ≤ σ₀ := by
              have hpow_le : Real.log (|v + t| + 3) ^ (66668 / 100000 : ℝ) ≤
                  Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ) :=
                Real.rpow_le_rpow (Real.log_nonneg (by linarith [abs_nonneg (v + t)])) hlog_le (by norm_num)
              have hdiv : c / Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ) ≤
                  c / Real.log (|v + t| + 3) ^ (66668 / 100000 : ℝ) :=
                div_le_div_of_nonneg_left hc_pos.le
                  (Real.rpow_pos_of_pos (Real.log_pos (by linarith [abs_nonneg (v + t)])) _) hpow_le
              dsimp only [σ₀]; linarith
            have hg_bd := (hg σ₀ (v + t) hge (by linarith)).2.1
            have hpow_norm : ‖(u : ℂ) ^ ((σ₀ : ℂ) + Complex.I * v + 2)‖ =
                u ^ 3 * Real.exp (-c * Real.log u / Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ)) := by
              rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, show ((σ₀ : ℂ) + Complex.I * v + 2).re = σ₀ + 2 by simp,
                hpow_sig0]
            have hden := (norm_denom_ge (σ := σ₀) (u := v) hσ₀_ge).1
            have harg : (σ₀ : ℂ) + Complex.I * (v : ℂ) + Complex.I * (t : ℂ) = (σ₀ : ℂ) + Complex.I * ((v + t : ℝ) : ℂ) := by
              push_cast; ring
            dsimp only [F]
            rw [harg, norm_div, norm_mul, hpow_norm]
            calc ‖g (σ₀ + Complex.I * ((v + t : ℝ) : ℂ))‖ *
                  (u ^ 3 * Real.exp (-c * Real.log u / Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ))) /
                  ‖((σ₀ : ℂ) + Complex.I * v) * ((σ₀ : ℂ) + Complex.I * v + 1) * ((σ₀ : ℂ) + Complex.I * v + 2)‖
                ≤ (A * Real.log (|t| + T + 3) ^ (9 : ℕ)) *
                    (u ^ 3 * Real.exp (-c * Real.log u / Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ))) /
                    ((1 / 2) * (1 + v ^ 2)) := by
                  refine div_le_div₀ (by positivity) ?_ (by positivity) hden
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact hg_bd.trans (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg (v + t)])) hlog_le 9) hA_pos.le)
              _ = _ := by field_simp
        _ = _ * ∫ v in (-T)..T, (1 + v ^ 2)⁻¹ := intervalIntegral.integral_const_mul _ _
        _ ≤ _ * Real.pi := mul_le_mul_of_nonneg_left hint_atan (by positivity)
        _ = (2 * Real.pi * A * Real.log (|t| + T + 3) ^ (9 : ℕ)) * u ^ 3 *
              Real.exp (-c * Real.log u / Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ)) := by ring
    -- 5. Numeric bounds on all terms against `M_c * u^3 / (log u)^5`:
    have hlogtT_pow9 : Real.log (|t| + T + 3) ^ (9 : ℕ) ≤ 5 ^ (9 : ℕ) * Real.log u ^ (14 : ℕ) := by
      calc Real.log (|t| + T + 3) ^ (9 : ℕ) ≤ (5 * Real.log u ^ (10000 / 6667 : ℝ)) ^ (9 : ℕ) :=
            pow_le_pow_left₀ (by linarith) hlogtT_le 9
        _ = 5 ^ (9 : ℕ) * (Real.log u ^ (10000 / 6667 : ℝ)) ^ (9 : ℕ) := by rw [mul_pow]
        _ = 5 ^ (9 : ℕ) * Real.log u ^ (90000 / 6667 : ℝ) := by
            rw [← Real.rpow_natCast (Real.log u ^ (10000 / 6667 : ℝ)), ← Real.rpow_mul hlu_pos.le]; norm_num
        _ ≤ 5 ^ (9 : ℕ) * Real.log u ^ (14 : ℕ) := by
            rw [← Real.rpow_natCast (Real.log u) 14]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)
    have hleft_exp : Real.exp (-c * Real.log u / Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ)) ≤
        1 / Real.log u ^ (25 : ℕ) := by
      have hden_le : Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ) ≤
          5 * Real.log u ^ (66668 / 66670 : ℝ) := by
        calc Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ)
            ≤ (5 * Real.log u ^ (10000 / 6667 : ℝ)) ^ (66668 / 100000 : ℝ) :=
              Real.rpow_le_rpow (by linarith) hlogtT_le (by norm_num)
          _ = 5 ^ (66668 / 100000 : ℝ) * (Real.log u ^ (10000 / 6667 : ℝ)) ^ (66668 / 100000 : ℝ) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ 5 * Real.log u ^ (66668 / 66670 : ℝ) := by
              have h5 : (5 : ℝ) ^ (66668 / 100000 : ℝ) ≤ 5 := by
                simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5) (by norm_num : (66668 / 100000 : ℝ) ≤ 1)
              have hrp : (Real.log u ^ (10000 / 6667 : ℝ)) ^ (66668 / 100000 : ℝ) = Real.log u ^ (66668 / 66670 : ℝ) := by
                rw [← Real.rpow_mul hlu_pos.le]; norm_num
              rw [hrp]; exact mul_le_mul_of_nonneg_right h5 (by positivity)
      have hll_le : 25 * Real.log (Real.log u) ≤ (c / 5) * Real.log u ^ (1 / 33335 : ℝ) := by
        have hll_r : Real.log (Real.log u) ≤ 66670 * Real.log u ^ (1 / 66670 : ℝ) := by
          have h1 : Real.log (Real.log u ^ (1 / 66670 : ℝ)) ≤ Real.log u ^ (1 / 66670 : ℝ) :=
            (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlu_pos _)).trans (by linarith)
          rw [Real.log_rpow hlu_pos] at h1; linarith
        have hK_le : K ≤ Real.log u ^ (1 / 66670 : ℝ) := by
          calc K = (K ^ (66670 : ℝ)) ^ (1 / 66670 : ℝ) := by
                rw [← Real.rpow_mul hK_pos.le]; norm_num
            _ ≤ Real.log u ^ (1 / 66670 : ℝ) :=
                Real.rpow_le_rpow (by positivity) (le_trans hL₀_K hlu_ge) (by norm_num)
        have hmul_rp : Real.log u ^ (1 / 66670 : ℝ) * Real.log u ^ (1 / 66670 : ℝ) = Real.log u ^ (1 / 33335 : ℝ) := by
          rw [← Real.rpow_add hlu_pos]; norm_num
        have hcK : c * K = 10000000 := by dsimp only [K]; field_simp
        have h1 : (c / 5) * K * Real.log u ^ (1 / 66670 : ℝ) ≤ (c / 5) * Real.log u ^ (1 / 33335 : ℝ) := by
          rw [← hmul_rp]
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (by positivity : 0 ≤ c / 5))
            (Real.rpow_nonneg hlu_pos.le (1 / 66670 : ℝ))
          linarith
        have h2 : (c / 5) * K = 2000000 := by linarith
        rw [h2] at h1; linarith
      have hexp_arg : 25 * Real.log (Real.log u) ≤ c * Real.log u / Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have hprod : Real.log u ^ (1 / 33335 : ℝ) * Real.log u ^ (66668 / 66670 : ℝ) = Real.log u := by
          rw [← Real.rpow_add hlu_pos]; norm_num
        calc 25 * Real.log (Real.log u) * Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ)
            ≤ ((c / 5) * Real.log u ^ (1 / 33335 : ℝ)) * (5 * Real.log u ^ (66668 / 66670 : ℝ)) :=
              mul_le_mul hll_le hden_le (by positivity) (by positivity)
          _ = c * (Real.log u ^ (1 / 33335 : ℝ) * Real.log u ^ (66668 / 66670 : ℝ)) := by ring
          _ = c * Real.log u := by rw [hprod]
      rw [show (1 : ℝ) / Real.log u ^ (25 : ℕ) = Real.exp (-(25 * Real.log (Real.log u))) by
        rw [Real.exp_neg, show (25 : ℝ) * Real.log (Real.log u) = Real.log (Real.log u) * ((25 : ℕ) : ℝ) by
          push_cast; ring, ← Real.rpow_def_of_pos hlu_pos, Real.rpow_natCast, one_div]]
      apply Real.exp_le_exp.2
      have : -c * Real.log u / Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ) =
          -(c * Real.log u / Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ)) := by ring
      linarith
    have hT_pow1 : T ^ (-(3 / 2 : ℝ)) ≤ 1 / Real.log u ^ (5 : ℕ) := by
      have h1 : T ^ (-(3 / 2 : ℝ)) = Real.log u ^ (-(30 : ℝ)) := by
        dsimp only [T]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlu_pos.le]; norm_num
      rw [h1, show (1 : ℝ) / Real.log u ^ (5 : ℕ) = Real.log u ^ (-(5 : ℝ)) by
        rw [Real.rpow_neg hlu_pos.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hT_pow2 : Real.log u ^ (14 : ℕ) * T ^ (-(2 : ℝ)) ≤ 1 / Real.log u ^ (5 : ℕ) := by
      have h1 : T ^ (-(2 : ℝ)) = 1 / Real.log u ^ (40 : ℕ) := by
        dsimp only [T]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlu_pos.le, show ((20 : ℕ) : ℝ) * -(2 : ℝ) = -((40 : ℕ) : ℝ) by
          push_cast; ring, Real.rpow_neg hlu_pos.le, Real.rpow_natCast, one_div]
      rw [h1]
      have h2 : Real.log u ^ (14 : ℕ) * (1 / Real.log u ^ (40 : ℕ)) = 1 / Real.log u ^ (26 : ℕ) := by
        have hne : Real.log u ≠ 0 := hlu_pos.ne'; field_simp
      rw [h2]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    have hT_pow3 : Real.log u ^ (14 : ℕ) / T ^ (3 : ℕ) ≤ 1 / Real.log u ^ (5 : ℕ) := by
      have h1 : Real.log u ^ (14 : ℕ) / T ^ (3 : ℕ) = 1 / Real.log u ^ (46 : ℕ) := by
        dsimp only [T]; have hne : Real.log u ≠ 0 := hlu_pos.ne'; field_simp
      rw [h1]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
    have hPole_bd : u ^ 3 / |t| ^ 3 + 4 * u ^ 2 / |t| ≤ 5 * u ^ 3 / Real.log u ^ (5 : ℕ) := by
      have ht3 : Real.log u ^ (5 : ℕ) ≤ |t| ^ 3 := by
        have h1 : Real.log Z ^ (9 : ℕ) ≤ |t| ^ 3 := by
          calc Real.log Z ^ (9 : ℕ) = (Real.log Z ^ (3 : ℕ)) ^ (3 : ℕ) := by ring
            _ ≤ |t| ^ 3 := pow_le_pow_left₀ (by positivity) ht_lo 3
        have h2 : Real.log u ^ (5 : ℕ) ≤ Real.log Z ^ (9 : ℕ) := by
          calc Real.log u ^ (5 : ℕ) ≤ (2 * Real.log Z) ^ (5 : ℕ) := pow_le_pow_left₀ hlu_pos.le hlu_le_2lZ 5
            _ = 32 * Real.log Z ^ (5 : ℕ) := by ring
            _ ≤ Real.log Z ^ (4 : ℕ) * Real.log Z ^ (5 : ℕ) := by
                have h32 : (32 : ℝ) ≤ Real.log Z ^ (4 : ℕ) := by
                  calc (32 : ℝ) ≤ 100 ^ (4 : ℕ) := by norm_num
                    _ ≤ Real.log Z ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hlZ_ge100 4
                exact mul_le_mul_of_nonneg_right h32 (by positivity)
            _ = Real.log Z ^ (9 : ℕ) := by ring
        linarith
      have hterm1 : u ^ 3 / |t| ^ 3 ≤ u ^ 3 / Real.log u ^ (5 : ℕ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) ht3
      have hterm2 : 4 * u ^ 2 / |t| ≤ 4 * u ^ 3 / Real.log u ^ (5 : ℕ) := by
        have hu_l5 : Real.log u ^ (5 : ℕ) ≤ u := by
          have h5 : Real.log u ^ (5 : ℕ) ≤ Real.exp (Real.log u) := by
            have hsum := Real.sum_le_exp_of_nonneg hlu_pos.le 7
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
            have h6 : Real.log u ^ (5 : ℕ) ≤ Real.log u ^ (6 : ℕ) / 720 := by
              rw [show Real.log u ^ (6 : ℕ) = Real.log u ^ (5 : ℕ) * Real.log u by ring]
              have h720 : (720 : ℝ) ≤ Real.log u := by
                have hsum4 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 100) 4
                simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum4
                norm_num at hsum4; linarith [le_trans hL₀_ge hlu_ge]
              have hnn5 : 0 ≤ Real.log u ^ (5 : ℕ) := pow_nonneg hlu_pos.le 5
              nlinarith
            have : (0 : ℝ) ≤ 1 + Real.log u / 1 + Real.log u ^ 2 / 2 + Real.log u ^ 3 / 6 +
                Real.log u ^ 4 / 24 + Real.log u ^ 5 / 120 := by positivity
            norm_num at hsum; linarith
          rwa [Real.exp_log hu_pos] at h5
        have h1 : 4 * u ^ 2 / |t| ≤ 4 * u ^ 2 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg u]
        have h2 : 4 * u ^ 2 ≤ 4 * u ^ 3 / Real.log u ^ (5 : ℕ) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg u]
        linarith
      have hsum5 : u ^ 3 / Real.log u ^ (5 : ℕ) + 4 * u ^ 3 / Real.log u ^ (5 : ℕ) = 5 * u ^ 3 / Real.log u ^ (5 : ℕ) := by ring
      linarith
    -- Assemble `‖psi2T t u‖ ≤ M_c * u^3 / (log u)^5`:
    have hF_tot : ‖∫ v : ℝ, F (σ₁ + Complex.I * v)‖ ≤
        (2 * Real.pi * (M_c - 10)) * u ^ 3 / Real.log u ^ (5 : ℕ) := by
      have hrect_norm : ‖∫ v in (-T)..T, F (σ₁ + Complex.I * v)‖ ≤
          ‖∫ v in (-T)..T, F (σ₀ + Complex.I * v)‖ +
          ‖∫ σ in σ₀..σ₁, F (σ + (-T : ℝ) * Complex.I)‖ +
          ‖∫ σ in σ₀..σ₁, F (σ + (T : ℝ) * Complex.I)‖ := by
        rw [hrect_rearrange]
        have h1 := norm_add_le (∫ v in (-T)..T, F (σ₀ + Complex.I * v))
          (Complex.I * ((∫ σ in σ₀..σ₁, F (σ + (-T : ℝ) * Complex.I)) -
                        (∫ σ in σ₀..σ₁, F (σ + (T : ℝ) * Complex.I))))
        rw [norm_mul, Complex.norm_I, one_mul] at h1
        have h2 := norm_sub_le (∫ σ in σ₀..σ₁, F (σ + (-T : ℝ) * Complex.I))
          (∫ σ in σ₀..σ₁, F (σ + (T : ℝ) * Complex.I))
        linarith
      have htot1 : ‖∫ v : ℝ, F (σ₁ + Complex.I * v)‖ ≤
          ‖∫ v in (-T)..T, F (σ₁ + Complex.I * v)‖ +
          ‖∫ v in Set.Iic (-T), F (σ₁ + Complex.I * v)‖ +
          ‖∫ v in Set.Ioi T, F (σ₁ + Complex.I * v)‖ := by
        rw [hsplit]
        linarith [norm_add_le ((∫ v in (-T)..T, F (σ₁ + Complex.I * v)) +
            (∫ v in Set.Iic (-T), F (σ₁ + Complex.I * v))) (∫ v in Set.Ioi T, F (σ₁ + Complex.I * v)),
          norm_add_le (∫ v in (-T)..T, F (σ₁ + Complex.I * v)) (∫ v in Set.Iic (-T), F (σ₁ + Complex.I * v))]
      have hhor1 := hhoriz_bd (-T) (by rw [abs_neg, abs_of_pos hT_pos])
      have hhor2 := hhoriz_bd T (abs_of_pos hT_pos)
      have he_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hpi_ge3 : 3 ≤ Real.pi := by linarith [Real.pi_gt_three]
      let U : ℝ := A * 2 ^ (9 : ℕ) * 18 ^ (9 : ℕ) * u ^ 3 / Real.log u ^ (5 : ℕ)
      have hU_nn : 0 ≤ U := by positivity
      have hleft_U : ‖∫ v in (-T)..T, F (σ₀ + Complex.I * v)‖ ≤ 2 * Real.pi * U := by
        have h5le : (5 : ℝ) ^ (9 : ℕ) ≤ 2 ^ (9 : ℕ) * 18 ^ (9 : ℕ) := by norm_num
        have h14_25 : Real.log u ^ (14 : ℕ) * (1 / Real.log u ^ (25 : ℕ)) ≤ 1 / Real.log u ^ (5 : ℕ) := by
          have : Real.log u ^ (14 : ℕ) * (1 / Real.log u ^ (25 : ℕ)) = 1 / Real.log u ^ (11 : ℕ) := by
            have hne : Real.log u ≠ 0 := hlu_pos.ne'; field_simp
          rw [this]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
        calc ‖∫ v in (-T)..T, F (σ₀ + Complex.I * v)‖
            ≤ (2 * Real.pi * A * u ^ 3) * (Real.log (|t| + T + 3) ^ (9 : ℕ) *
                Real.exp (-c * Real.log u / Real.log (|t| + T + 3) ^ (66668 / 100000 : ℝ))) := by linarith [hleft_bd]
          _ ≤ (2 * Real.pi * A * u ^ 3) * ((5 ^ (9 : ℕ) * Real.log u ^ (14 : ℕ)) * (1 / Real.log u ^ (25 : ℕ))) := by
              gcongr
          _ ≤ (2 * Real.pi * A * u ^ 3) * (5 ^ (9 : ℕ) * (1 / Real.log u ^ (5 : ℕ))) := by
              have : (5 ^ (9 : ℕ) * Real.log u ^ (14 : ℕ)) * (1 / Real.log u ^ (25 : ℕ)) =
                  5 ^ (9 : ℕ) * (Real.log u ^ (14 : ℕ) * (1 / Real.log u ^ (25 : ℕ))) := by ring
              rw [this]; gcongr
          _ ≤ 2 * Real.pi * U := by
              dsimp only [U]
              have hfac : 0 ≤ 2 * Real.pi * A * u ^ 3 / Real.log u ^ (5 : ℕ) := by positivity
              have : (2 * Real.pi * A * u ^ 3) * (5 ^ (9 : ℕ) * (1 / Real.log u ^ (5 : ℕ))) =
                  5 ^ (9 : ℕ) * (2 * Real.pi * A * u ^ 3 / Real.log u ^ (5 : ℕ)) := by ring
              have : 2 * Real.pi * (A * 2 ^ (9 : ℕ) * 18 ^ (9 : ℕ) * u ^ 3 / Real.log u ^ (5 : ℕ)) =
                  (2 ^ (9 : ℕ) * 18 ^ (9 : ℕ)) * (2 * Real.pi * A * u ^ 3 / Real.log u ^ (5 : ℕ)) := by ring
              nlinarith
      have hhor_U : A * Real.log (|t| + T + 3) ^ (9 : ℕ) * (Real.exp 1 * u ^ 3) / T ^ 3 ≤ 3 * U := by
        have h5le : (5 : ℝ) ^ (9 : ℕ) ≤ 2 ^ (9 : ℕ) * 18 ^ (9 : ℕ) := by norm_num
        calc A * Real.log (|t| + T + 3) ^ (9 : ℕ) * (Real.exp 1 * u ^ 3) / T ^ 3
            ≤ A * (5 ^ (9 : ℕ) * Real.log u ^ (14 : ℕ)) * (3 * u ^ 3) / T ^ 3 := by gcongr
          _ = 3 * A * 5 ^ (9 : ℕ) * u ^ 3 * (Real.log u ^ (14 : ℕ) / T ^ 3) := by ring
          _ ≤ 3 * A * 5 ^ (9 : ℕ) * u ^ 3 * (1 / Real.log u ^ (5 : ℕ)) := by gcongr
          _ ≤ 3 * U := by
              dsimp only [U]
              have hfac : 0 ≤ 3 * A * u ^ 3 / Real.log u ^ (5 : ℕ) := by positivity
              have : 3 * A * 5 ^ (9 : ℕ) * u ^ 3 * (1 / Real.log u ^ (5 : ℕ)) =
                  5 ^ (9 : ℕ) * (3 * A * u ^ 3 / Real.log u ^ (5 : ℕ)) := by ring
              have : 3 * (A * 2 ^ (9 : ℕ) * 18 ^ (9 : ℕ) * u ^ 3 / Real.log u ^ (5 : ℕ)) =
                  (2 ^ (9 : ℕ) * 18 ^ (9 : ℕ)) * (3 * A * u ^ 3 / Real.log u ^ (5 : ℕ)) := by ring
              nlinarith
      have htail_U : Btail1 * ((2 / 3 : ℝ) * T ^ (-(3 / 2 : ℝ))) + Btail2 * ((1 / 2 : ℝ) * T ^ (-(2 : ℝ))) ≤ 6 * U := by
        have h1 : Btail1 * ((2 / 3 : ℝ) * T ^ (-(3 / 2 : ℝ))) ≤ 4 * U := by
          dsimp only [Btail1, U]
          calc (2 ^ (9 : ℕ) * A * 2 * 18 ^ (9 : ℕ) * Real.exp 1) * u ^ 3 * ((2 / 3 : ℝ) * T ^ (-(3 / 2 : ℝ)))
              ≤ (2 ^ (9 : ℕ) * A * 2 * 18 ^ (9 : ℕ) * 3) * u ^ 3 * ((2 / 3 : ℝ) * (1 / Real.log u ^ (5 : ℕ))) := by gcongr
            _ = 4 * (A * 2 ^ (9 : ℕ) * 18 ^ (9 : ℕ) * u ^ 3 / Real.log u ^ (5 : ℕ)) := by ring
        have h2 : Btail2 * ((1 / 2 : ℝ) * T ^ (-(2 : ℝ))) ≤ 2 * U := by
          have h4le : (4 : ℝ) ^ (9 : ℕ) ≤ 18 ^ (9 : ℕ) := by norm_num
          dsimp only [Btail2, U]
          calc (2 ^ (9 : ℕ) * A * 4 ^ (9 : ℕ) * Real.exp 1) * u ^ 3 * Real.log u ^ (14 : ℕ) * ((1 / 2 : ℝ) * T ^ (-(2 : ℝ)))
              = (2 ^ (9 : ℕ) * A * 4 ^ (9 : ℕ) * Real.exp 1 * (1 / 2 : ℝ)) * u ^ 3 * (Real.log u ^ (14 : ℕ) * T ^ (-(2 : ℝ))) := by ring
            _ ≤ (2 ^ (9 : ℕ) * A * 18 ^ (9 : ℕ) * 3 * (1 / 2 : ℝ)) * u ^ 3 * (1 / Real.log u ^ (5 : ℕ)) := by gcongr
            _ = (3 / 2 : ℝ) * (A * 2 ^ (9 : ℕ) * 18 ^ (9 : ℕ) * u ^ 3 / Real.log u ^ (5 : ℕ)) := by ring
            _ ≤ 2 * (A * 2 ^ (9 : ℕ) * 18 ^ (9 : ℕ) * u ^ 3 / Real.log u ^ (5 : ℕ)) := by
                have : 0 ≤ A * 2 ^ (9 : ℕ) * 18 ^ (9 : ℕ) * u ^ 3 / Real.log u ^ (5 : ℕ) := by positivity
                linarith
        linarith
      have hM_eq : (2 * Real.pi * (M_c - 10)) * u ^ 3 / Real.log u ^ (5 : ℕ) = 2 * Real.pi * 100 * U := by
        dsimp only [M_c, U]; ring
      rw [hM_eq]
      have : 18 * U ≤ 2 * Real.pi * 99 * U := by nlinarith
      linarith [htot1, hrect_norm, hleft_U, hhor1, hhor2, hhor_U, htail_pos, htail_neg, htail_U]
    rw [hpsi2_split]
    have htri := norm_add_le ((1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, F (σ₁ + Complex.I * v))
      ((1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ,
        (1 / (((σ₁ : ℂ) + Complex.I * (v + t)) - 1)) * (u : ℂ) ^ ((σ₁ : ℂ) + Complex.I * v + 2) /
          (((σ₁ : ℂ) + Complex.I * v) * ((σ₁ : ℂ) + Complex.I * v + 1) * ((σ₁ : ℂ) + Complex.I * v + 2)))
    have hnorm1 : ‖(1 / (2 * Real.pi : ℂ)) * ∫ v : ℝ, F (σ₁ + Complex.I * v)‖ ≤
        (M_c - 10) * u ^ 3 / Real.log u ^ (5 : ℕ) := by
      rw [norm_mul, norm_div, norm_one,
        show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
          rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]]
      calc 1 / (2 * Real.pi) * ‖∫ v : ℝ, F (σ₁ + Complex.I * v)‖
          ≤ 1 / (2 * Real.pi) * ((2 * Real.pi * (M_c - 10)) * u ^ 3 / Real.log u ^ (5 : ℕ)) :=
            mul_le_mul_of_nonneg_left hF_tot (by positivity)
        _ = (M_c - 10) * u ^ 3 / Real.log u ^ (5 : ℕ) := by field_simp
    have hnorm2 := (hPole u σ₁ t hu_ge1 hσ₁_gt1 hσ₁_le2 ht_ge1).trans hPole_bd
    have : 0 ≤ u ^ 3 / Real.log u ^ (5 : ℕ) := by positivity
    have hsum_eq : (M_c - 10) * u ^ 3 / Real.log u ^ (5 : ℕ) + 5 * u ^ 3 / Real.log u ^ (5 : ℕ) =
        (M_c - 5) * u ^ 3 / Real.log u ^ (5 : ℕ) := by ring
    have hle_M : (M_c - 5) * u ^ 3 / Real.log u ^ (5 : ℕ) ≤ M_c * u ^ 3 / Real.log u ^ (5 : ℕ) := by
      have : (M_c - 5) * u ^ 3 / Real.log u ^ (5 : ℕ) = (M_c - 5) * (u ^ 3 / Real.log u ^ (5 : ℕ)) := by ring
      have : M_c * u ^ 3 / Real.log u ^ (5 : ℕ) = M_c * (u ^ 3 / Real.log u ^ (5 : ℕ)) := by ring
      linarith
    linarith
  -- Unsmooth to get `‖psiT t k‖ ≤ (500 * M_c + 20) * Z / Real.log Z` for all `k ∈ [⌈Z⌉₊ - 1, ⌊2Z⌋₊]`:
  have hpsiT_bd : ∀ k : ℕ, ⌈Z⌉₊ - 1 ≤ k → k ≤ ⌊2 * Z⌋₊ →
      ‖psiT t (k : ℝ)‖ ≤ (500 * M_c + 20) * Z / Real.log Z := by
    intro k hk1 hk2
    have hk_ge : Z / 2 ≤ (k : ℝ) := by
      have h1 : Z ≤ (⌈Z⌉₊ : ℝ) := Nat.le_ceil Z
      have h2 : (⌈Z⌉₊ : ℝ) - 1 ≤ (k : ℝ) := by
        have hpos : 1 ≤ ⌈Z⌉₊ := Nat.ceil_pos.2 hZ_pos
        have : ((⌈Z⌉₊ - 1 : ℕ) : ℝ) = (⌈Z⌉₊ : ℝ) - 1 := by rw [Nat.cast_sub hpos]; simp
        rw [← this]; exact_mod_cast hk1
      linarith
    have hk_le : (k : ℝ) ≤ 2 * Z := (by exact_mod_cast hk2 : (k : ℝ) ≤ (⌊2 * Z⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    let h : ℝ := (k : ℝ) / Real.log Z ^ (2 : ℕ)
    have hh_pos : 0 < h := by positivity
    have h2h_le : 2 * h ≤ (k : ℝ) / 2 := by
      dsimp only [h]
      have h4 : (4 : ℝ) ≤ Real.log Z ^ (2 : ℕ) := by nlinarith
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have huns := norm_psiT_le_diff2 (t := t) (x := (k : ℝ)) (h := h) (by linarith) hh_pos (by linarith)
    have hb0 := hpsi2_bd (k : ℝ) hk_ge (by linarith)
    have hb1 := hpsi2_bd ((k : ℝ) + h) (by linarith) (by linarith)
    have hb2 := hpsi2_bd ((k : ℝ) + 2 * h) (by linarith) (by linarith)
    have hpt : ∀ u : ℝ, Z / 2 ≤ u → u ≤ 3 * Z →
        M_c * u ^ 3 / Real.log u ^ (5 : ℕ) ≤ 30 * M_c * Z ^ 3 / Real.log Z ^ (5 : ℕ) := by
      intro u hu1 hu2
      have hlu_99 : (99 / 100 : ℝ) * Real.log Z ≤ Real.log u := by
        have h1 : Real.log (Z / 2) ≤ Real.log u := Real.log_le_log (by positivity) hu1
        rw [Real.log_div hZ_pos.ne' (by norm_num)] at h1
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hpow99 : (9 / 10 : ℝ) * Real.log Z ^ (5 : ℕ) ≤ Real.log u ^ (5 : ℕ) := by
        have hnum : (9 / 10 : ℝ) ≤ (99 / 100 : ℝ) ^ (5 : ℕ) := by norm_num
        calc (9 / 10 : ℝ) * Real.log Z ^ (5 : ℕ) ≤ (99 / 100 : ℝ) ^ (5 : ℕ) * Real.log Z ^ (5 : ℕ) :=
              mul_le_mul_of_nonneg_right hnum (by positivity)
          _ = ((99 / 100 : ℝ) * Real.log Z) ^ (5 : ℕ) := (mul_pow _ _ _).symm
          _ ≤ Real.log u ^ (5 : ℕ) := pow_le_pow_left₀ (by positivity) hlu_99 5
      have hu3 : u ^ 3 ≤ 27 * Z ^ 3 := by
        calc u ^ 3 ≤ (3 * Z) ^ 3 := pow_le_pow_left₀ (by linarith) hu2 3
          _ = 27 * Z ^ 3 := by ring
      calc M_c * u ^ 3 / Real.log u ^ (5 : ℕ)
          ≤ M_c * (27 * Z ^ 3) / ((9 / 10 : ℝ) * Real.log Z ^ (5 : ℕ)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hu3 (by positivity)) (by positivity) hpow99
        _ = 30 * M_c * Z ^ 3 / Real.log Z ^ (5 : ℕ) := by ring
    have hdiff_bd : ‖psi2T t ((k : ℝ) + 2 * h) - 2 * psi2T t ((k : ℝ) + h) + psi2T t (k : ℝ)‖ ≤
        120 * M_c * Z ^ 3 / Real.log Z ^ (5 : ℕ) := by
      have ht1 := norm_add_le (psi2T t ((k : ℝ) + 2 * h) - 2 * psi2T t ((k : ℝ) + h)) (psi2T t (k : ℝ))
      have ht2 := norm_sub_le (psi2T t ((k : ℝ) + 2 * h)) (2 * psi2T t ((k : ℝ) + h))
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at ht2
      have hp0 := hb0.trans (hpt (k : ℝ) hk_ge (by linarith))
      have hp1 := hb1.trans (hpt ((k : ℝ) + h) (by linarith) (by linarith))
      have hp2 := hb2.trans (hpt ((k : ℝ) + 2 * h) (by linarith) (by linarith))
      have h120 : 30 * M_c * Z ^ 3 / Real.log Z ^ (5 : ℕ) + 2 * (30 * M_c * Z ^ 3 / Real.log Z ^ (5 : ℕ)) +
          30 * M_c * Z ^ 3 / Real.log Z ^ (5 : ℕ) = 120 * M_c * Z ^ 3 / Real.log Z ^ (5 : ℕ) := by ring
      linarith
    have hdiv_bd : ‖psi2T t ((k : ℝ) + 2 * h) - 2 * psi2T t ((k : ℝ) + h) + psi2T t (k : ℝ)‖ / h ^ 2 ≤
        480 * M_c * Z / Real.log Z := by
      have hh2_ge : Z ^ 2 / (4 * Real.log Z ^ (4 : ℕ)) ≤ h ^ 2 := by
        dsimp only [h]
        rw [div_pow, show (Real.log Z ^ (2 : ℕ)) ^ 2 = Real.log Z ^ (4 : ℕ) by ring]
        calc Z ^ 2 / (4 * Real.log Z ^ (4 : ℕ)) = (Z / 2) ^ 2 / Real.log Z ^ (4 : ℕ) := by ring
          _ ≤ (k : ℝ) ^ 2 / Real.log Z ^ (4 : ℕ) :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk_ge 2) (by positivity)
      calc ‖psi2T t ((k : ℝ) + 2 * h) - 2 * psi2T t ((k : ℝ) + h) + psi2T t (k : ℝ)‖ / h ^ 2
          ≤ (120 * M_c * Z ^ 3 / Real.log Z ^ (5 : ℕ)) / (Z ^ 2 / (4 * Real.log Z ^ (4 : ℕ))) :=
            div_le_div₀ (by positivity) hdiff_bd (by positivity) hh2_ge
        _ = 480 * M_c * Z / Real.log Z := by
            have hne1 : Z ≠ 0 := hZ_pos.ne'
            have hne2 : Real.log Z ≠ 0 := hlZ_pos.ne'
            field_simp; ring
    have hbdry_bd : (2 * h + 1) * Real.log (2 * (k : ℝ)) ≤ 20 * Z / Real.log Z := by
      have h1 : 2 * h + 1 ≤ 5 * Z / Real.log Z ^ (2 : ℕ) := by
        dsimp only [h]
        have hZ_l2 : Real.log Z ^ (2 : ℕ) ≤ Z := by
          have hsum := Real.sum_le_exp_of_nonneg hlZ_pos.le 4
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
          rw [Real.exp_log hZ_pos] at hsum; norm_num at hsum
          have h3 : Real.log Z ^ (2 : ℕ) ≤ Real.log Z ^ (3 : ℕ) / 6 := by
            rw [show Real.log Z ^ (3 : ℕ) = Real.log Z ^ (2 : ℕ) * Real.log Z by ring]
            nlinarith [sq_nonneg (Real.log Z)]
          nlinarith [sq_nonneg (Real.log Z)]
        have h1le : (1 : ℝ) ≤ Z / Real.log Z ^ (2 : ℕ) := (one_le_div (by positivity)).2 hZ_l2
        have hk_div : 2 * ((k : ℝ) / Real.log Z ^ (2 : ℕ)) ≤ 4 * Z / Real.log Z ^ (2 : ℕ) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        have h5z : 4 * Z / Real.log Z ^ (2 : ℕ) + Z / Real.log Z ^ (2 : ℕ) = 5 * Z / Real.log Z ^ (2 : ℕ) := by ring
        linarith
      have hlog2k : Real.log (2 * (k : ℝ)) ≤ 4 * Real.log Z := by
        calc Real.log (2 * (k : ℝ)) ≤ Real.log (4 * Z) := Real.log_le_log (by positivity) (by linarith)
          _ = Real.log 4 + Real.log Z := Real.log_mul (by norm_num) hZ_pos.ne'
          _ ≤ 4 * Real.log Z := by
              have hlog4 : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
              linarith
      calc (2 * h + 1) * Real.log (2 * (k : ℝ))
          ≤ (5 * Z / Real.log Z ^ (2 : ℕ)) * (4 * Real.log Z) :=
            mul_le_mul h1 hlog2k (Real.log_nonneg (by linarith)) (by positivity)
        _ = 20 * Z / Real.log Z := by field_simp [hlZ_pos.ne']; ring
    have h1 : 480 * M_c * Z / Real.log Z + 20 * Z / Real.log Z ≤ (500 * M_c + 20) * Z / Real.log Z := by
      have : 0 ≤ M_c * Z / Real.log Z := by positivity
      have : 480 * M_c * Z / Real.log Z + 20 * Z / Real.log Z = 480 * (M_c * Z / Real.log Z) + 20 * Z / Real.log Z := by ring
      have : (500 * M_c + 20) * Z / Real.log Z = 500 * (M_c * Z / Real.log Z) + 20 * Z / Real.log Z := by ring
      linarith
    linarith [huns, hdiv_bd, hbdry_bd, h1]
  -- Final step: split `∑_{n ∈ [⌈Z⌉₊, ⌊2Z⌋₊]} Λ n * n^{-(1 + it)} / log n` into primes + prime powers,
  -- apply Abel summation to the full sum, and `prime_power_tail` to the prime-power error!
  let a : ℕ := ⌈Z⌉₊
  let b : ℕ := ⌊2 * Z⌋₊
  have ha1 : 1 ≤ a := Nat.ceil_pos.2 hZ_pos
  have ha_ge16 : 16 ≤ a := by exact_mod_cast le_trans hZ_ge16 (Nat.le_ceil Z)
  have hab : a ≤ b := by
    have h1 : (a : ℝ) < Z + 1 := Nat.ceil_lt_add_one hZ_pos.le
    have h2 : 2 * Z - 1 < (b : ℝ) := by linarith [Nat.lt_floor_add_one (2 * Z)]
    have h3 : (a : ℝ) ≤ (b : ℝ) := by linarith
    exact_mod_cast h3
  let u_seq : ℕ → ℂ := fun n => ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-Complex.I * t)
  let w_seq : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log (n : ℝ))
  have hprime_eq : ∑ p ∈ (Finset.Icc a b).filter Nat.Prime, (p : ℂ) ^ (-(1 + Complex.I * t)) =
      (∑ n ∈ Finset.Icc a b, u_seq n * (w_seq n : ℂ)) -
      (∑ n ∈ (Finset.Icc a b).filter (fun n => ¬ n.Prime), u_seq n * (w_seq n : ℂ)) := by
    have hsplit_fin : ∑ n ∈ Finset.Icc a b, u_seq n * (w_seq n : ℂ) =
        (∑ n ∈ (Finset.Icc a b).filter Nat.Prime, u_seq n * (w_seq n : ℂ)) +
        (∑ n ∈ (Finset.Icc a b).filter (fun n => ¬ n.Prime), u_seq n * (w_seq n : ℂ)) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Icc a b) Nat.Prime _).symm
    have hprime_term : ∑ n ∈ (Finset.Icc a b).filter Nat.Prime, u_seq n * (w_seq n : ℂ) =
        ∑ p ∈ (Finset.Icc a b).filter Nat.Prime, (p : ℂ) ^ (-(1 + Complex.I * t)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpr : p.Prime := (Finset.mem_filter.1 hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hpr.pos
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hpr.ne_zero
      have hlogp_ne : (Real.log (p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
      have hL : Λ p = Real.log (p : ℝ) := ArithmeticFunction.vonMangoldt_apply_prime hpr
      have hcp : (p : ℂ) ^ (-(1 + Complex.I * t)) = (p : ℂ) ^ (-Complex.I * t) * ((p : ℂ))⁻¹ := by
        rw [show -(1 + Complex.I * (t : ℂ)) = (-Complex.I * t) + (-1 : ℂ) by ring,
          Complex.cpow_add _ _ hp_ne, Complex.cpow_neg_one]
      dsimp only [u_seq, w_seq]
      rw [hL, hcp, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_natCast]; field_simp [hp_ne, hlogp_ne]
    rw [hsplit_fin, hprime_term]; ring
  have habel : ‖∑ n ∈ Finset.Icc a b, u_seq n * (w_seq n : ℂ)‖ ≤
      3 * ((500 * M_c + 20) * Z / Real.log Z) * w_seq a := by
    refine abel_sum_Icc hab ha1 u_seq w_seq ?_ ?_ ((500 * M_c + 20) * Z / Real.log Z) (by positivity) ?_
    · intro n hn _
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      dsimp only [w_seq]; positivity
    · intro n hn _
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      dsimp only [w_seq]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      have h2 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_le_log (by linarith) h1
      exact mul_le_mul h1 h2 hlogn.le (by positivity)
    · intro k hk1 hk2
      have heq : ∑ n ∈ Finset.Icc 1 k, u_seq n = psiT t (k : ℝ) := by
        unfold psiT; rw [Nat.floor_natCast]
      rw [heq]; exact hpsiT_bd k hk1 hk2
  have hwa : w_seq a ≤ 1 / (Z * Real.log Z) := by
    dsimp only [w_seq]
    have haZ : Z ≤ (a : ℝ) := Nat.le_ceil Z
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul haZ (Real.log_le_log hZ_pos haZ) hlZ_pos.le (by linarith))
  have habel' : ‖∑ n ∈ Finset.Icc a b, u_seq n * (w_seq n : ℂ)‖ ≤
      (1500 * M_c + 60) / Real.log Z ^ (2 : ℕ) := by
    calc ‖∑ n ∈ Finset.Icc a b, u_seq n * (w_seq n : ℂ)‖
        ≤ 3 * ((500 * M_c + 20) * Z / Real.log Z) * w_seq a := habel
      _ ≤ 3 * ((500 * M_c + 20) * Z / Real.log Z) * (1 / (Z * Real.log Z)) :=
          mul_le_mul_of_nonneg_left hwa (by positivity)
      _ = (1500 * M_c + 60) / Real.log Z ^ (2 : ℕ) := by
          have hne1 : Z ≠ 0 := hZ_pos.ne'
          have hne2 : Real.log Z ≠ 0 := hlZ_pos.ne'
          field_simp; ring
  have hpp_bd : ‖∑ n ∈ (Finset.Icc a b).filter (fun n => ¬ n.Prime), u_seq n * (w_seq n : ℂ)‖ ≤
      1 / Real.log Z ^ (2 : ℕ) := by
    have h1 : ‖∑ n ∈ (Finset.Icc a b).filter (fun n => ¬ n.Prime), u_seq n * (w_seq n : ℂ)‖ ≤
        ∑ n ∈ (Finset.Icc a b).filter (fun n => ¬ n.Prime), Λ n / ((n : ℝ) * Real.log (n : ℝ)) := by
      calc _ ≤ ∑ n ∈ (Finset.Icc a b).filter (fun n => ¬ n.Prime), ‖u_seq n * (w_seq n : ℂ)‖ := norm_sum_le _ _
        _ = ∑ n ∈ (Finset.Icc a b).filter (fun n => ¬ n.Prime), Λ n / ((n : ℝ) * Real.log (n : ℝ)) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            have hna : a ≤ n := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
            have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
            dsimp only [u_seq, w_seq]
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg,
              Complex.norm_natCast_cpow_of_pos (by omega), show (-Complex.I * (t : ℂ)).re = 0 by simp,
              Real.rpow_zero, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
            ring
    have h2 := h1.trans (prime_power_tail hZ_ge16)
    have h3 : 4 * Real.log (2 * Z) / Real.sqrt Z ≤ 1 / Real.log Z ^ (2 : ℕ) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.2 hZ_pos) (by positivity), one_mul]
      have hlog2Z : Real.log (2 * Z) ≤ 2 * Real.log Z := by
        rw [Real.log_mul (by norm_num) hZ_pos.ne']
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have h8 : 4 * Real.log (2 * Z) * Real.log Z ^ (2 : ℕ) ≤ 8 * Real.log Z ^ (3 : ℕ) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2Z (by norm_num : (0 : ℝ) ≤ 4))
          (sq_nonneg (Real.log Z))
        linarith [show 4 * (2 * Real.log Z) * Real.log Z ^ (2 : ℕ) = 8 * Real.log Z ^ (3 : ℕ) by ring]
      have hsqZ : 8 * Real.log Z ^ (3 : ℕ) ≤ Real.sqrt Z := by
        rw [Real.le_sqrt (by positivity) hZ_pos.le]
        have hsum := Real.sum_le_exp_of_nonneg hlZ_pos.le 8
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
        rw [Real.exp_log hZ_pos] at hsum
        have h7 : (8 * Real.log Z ^ (3 : ℕ)) ^ 2 ≤ Real.log Z ^ (7 : ℕ) / 5040 := by
          have : (8 * Real.log Z ^ (3 : ℕ)) ^ 2 = 64 * Real.log Z ^ (6 : ℕ) := by ring
          have hlZ_big : (64 * 5040 : ℝ) ≤ Real.log Z := by
            have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 100) 5
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
            norm_num at hs; linarith
          rw [this, pow_succ]; nlinarith [pow_nonneg hlZ_pos.le 6]
        have hrest : (0 : ℝ) ≤ 1 + Real.log Z / 1 + Real.log Z ^ 2 / 2 + Real.log Z ^ 3 / 6 +
            Real.log Z ^ 4 / 24 + Real.log Z ^ 5 / 120 + Real.log Z ^ 6 / 720 := by positivity
        norm_num at hsum; linarith
      linarith
    exact h2.trans h3
  rw [hprime_eq]
  have htri := norm_sub_le (∑ n ∈ Finset.Icc a b, u_seq n * (w_seq n : ℂ))
    (∑ n ∈ (Finset.Icc a b).filter (fun n => ¬ n.Prime), u_seq n * (w_seq n : ℂ))
  have hfin : (1500 * M_c + 60) / Real.log Z ^ (2 : ℕ) + 1 / Real.log Z ^ (2 : ℕ) ≤
      (2000 * M_c + 1000) / Real.log Z ^ (2 : ℕ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ M_c by positivity]) (by positivity)
  linarith

end Helpers

theorem main : H1 → H2 →
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 :=
  fun h1 h2 => main_aux h1 h2

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
