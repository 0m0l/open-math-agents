import OMAStatements.S_mo_283451
import Mathlib

open Filter MeasureTheory OMA.S_mo_283451

namespace OMA_H_S

lemma hd (n : ℕ) (c x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s => morseFlow n c x s i) (-(2 * c i * morseFlow n c x t i)) t := by
  unfold morseFlow
  have := (((hasDerivAt_id t).const_mul (-2 * c i)).exp).mul_const (x i)
  simp only [id] at this
  exact this.congr_deriv (by ring)

lemma hF (n : ℕ) (c x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => morseF n c (morseFlow n c x s)) (-gradNormSq n c (morseFlow n c x t)) t := by
  unfold morseF gradNormSq
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  exact (((hd n c x i t).pow 2).const_mul (c i)).congr_deriv (by push_cast; ring)

lemma tel (B : ℕ → ℤ) (n : ℕ → ℤ) (Z : ℕ → ℤ) (h0 : Z 0 = n 0) (hs : ∀ k, Z (k+1) = n (k+1) - B k) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Z k - B k) =
    (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * n k) - (-1)^N * B N := by
  induction N with
  | zero => simp [h0]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun k => (-1 : ℤ) ^ k * n k) (m+1), hs]
    ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_283451.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n c x t
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Finset.prod_ne_zero_iff]
    · intro i
      exact (OMA_H_S.hd n c x i t).deriv
    · intro ht
      have hcont : Continuous (fun s => gradNormSq n c (morseFlow n c x s)) := by
        unfold gradNormSq morseFlow
        fun_prop
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (fun s _ => OMA_H_S.hF n c x s) (hcont.neg.intervalIntegrable _ _)
      rw [intervalIntegral.integral_neg] at h
      have h0 : morseFlow n c x 0 = x := by
        funext i; simp [morseFlow]
      rw [h0] at h
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, gradNormSq n c (morseFlow n c x s) :=
        intervalIntegral.integral_nonneg ht (fun s _ => Finset.sum_nonneg (fun i _ => sq_nonneg _))
      constructor <;> linarith
    · intro i
      constructor
      · intro hc
        have h1 : Tendsto (fun s : ℝ => -2 * c i * s) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (by linarith)
        have := (Real.tendsto_exp_atBot.comp h1).mul_const (x i)
        rw [zero_mul] at this
        exact this
      · intro hc hx
        have h1 : Tendsto (fun s : ℝ => -2 * c i * s) atTop atTop :=
          tendsto_id.const_mul_atTop (by linarith)
        have := (Real.tendsto_exp_atTop.comp h1).atTop_mul_const (abs_pos.mpr hx)
        refine this.congr (fun s => ?_)
        simp [morseFlow, abs_mul, Real.abs_exp]
  · intro N n d hdd hN
    have rn : ∀ k, Module.finrank ℚ (LinearMap.range (d k)) + Module.finrank ℚ (LinearMap.ker (d k)) = n (k+1) := by
      intro k
      rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]
    have le : ∀ k : ℕ, morseDimB d k ≤ morseDimZ d k ∧ morseDimZ d k - morseDimB d k ≤ n k := by
      intro k
      cases k with
      | zero =>
        have := Submodule.finrank_le (LinearMap.range (d 0))
        rw [Module.finrank_fin_fun] at this
        exact ⟨this, Nat.sub_le _ _⟩
      | succ m =>
        refine ⟨Submodule.finrank_mono (LinearMap.range_le_ker_iff.mpr (hdd m)), ?_⟩
        have h1 := rn m
        show Module.finrank ℚ (LinearMap.ker (d m)) - _ ≤ _
        omega
    refine ⟨le, ?_⟩
    have hB : morseDimB d N = 0 := by
      unfold morseDimB
      rw [hN, LinearMap.range_zero, finrank_bot]
    have := OMA_H_S.tel (fun k => (morseDimB d k : ℤ)) (fun k => (n k : ℤ)) (fun k => (morseDimZ d k : ℤ)) rfl
      (fun k => by
        have h1 := rn k
        show (Module.finrank ℚ (LinearMap.ker (d k)) : ℤ) = (n (k+1) : ℤ) - (Module.finrank ℚ (LinearMap.range (d k)) : ℤ)
        omega) N
    rw [this, hB]
    simp
  · intro a b t hb hab
    dsimp only
    refine ⟨by ring, ?_, ?_, ?_⟩
    · intro h0 ht
      rw [lt_min_iff] at ht
      obtain ⟨h1, h2⟩ := ht
      have e : (a - 3 * t) ^ 2 - (b - t) ^ 2 = (a - b - 2 * t) * (a + b - 4 * t) := by ring
      refine ⟨by linarith, by linarith, ?_⟩
      rw [e]
      exact mul_pos (by linarith) (by linarith)
    · intro h
      exact ⟨by linarith, by ring, by linarith⟩
    · intro h
      exact ⟨by linarith, by ring, by linarith, by linarith⟩
