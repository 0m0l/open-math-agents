import OMAStatements.S_mo_283451
import Mathlib

open Filter MeasureTheory OMA.S_mo_283451

private lemma hasDerivAt_morseFlow_coord (n : ℕ) (c x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s => morseFlow n c x s i) (-(2 * c i * morseFlow n c x t i)) t := by
  unfold morseFlow
  have he : HasDerivAt (fun s : ℝ => Real.exp (-2 * c i * s))
      (-2 * c i * Real.exp (-2 * c i * t)) t :=
    (((hasDerivAt_id' t).const_mul (-2 * c i)).exp).congr_deriv (by ring)
  exact (he.mul_const (x i)).congr_deriv (by ring)

theorem OMA.solution : type_of% @OMA.S_mo_283451.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Quadratic Morse model & negative gradient flow
    intro n c x t
    refine ⟨?_, fun i => (hasDerivAt_morseFlow_coord n c x i t).deriv, ?_, ?_⟩
    · simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const, mul_ne_zero_iff]
      norm_num
    · intro ht
      have hfd : ∀ s : ℝ, HasDerivAt (fun r => morseF n c (morseFlow n c x r))
          (-gradNormSq n c (morseFlow n c x s)) s := fun s => by
        have hsum : HasDerivAt (fun r => ∑ i : Fin n, c i * (morseFlow n c x r i) ^ 2)
            (∑ i : Fin n, c i * (2 * morseFlow n c x s i * (-(2 * c i * morseFlow n c x s i)))) s :=
          HasDerivAt.fun_sum fun i _ =>
            ((hasDerivAt_morseFlow_coord n c x i s).pow 2).const_mul (c i)
              |>.congr_deriv (by ring)
        refine hsum.congr_deriv ?_
        unfold gradNormSq; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hgc : Continuous (fun s => gradNormSq n c (morseFlow n c x s)) :=
        continuous_finsetSum _ fun i _ =>
          ((continuous_const.mul ((Real.continuous_exp.comp
            (continuous_const.mul continuous_id')).mul continuous_const))).pow 2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hfd s) (hgc.neg.intervalIntegrable 0 t)
      have hneg : ∫ s in (0 : ℝ)..t, -gradNormSq n c (morseFlow n c x s) =
          -(∫ s in (0 : ℝ)..t, gradNormSq n c (morseFlow n c x s)) :=
        intervalIntegral.integral_neg
      have h0 : morseF n c (morseFlow n c x 0) = morseF n c x := by
        simp [morseF, morseFlow]
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, gradNormSq n c (morseFlow n c x s) :=
        intervalIntegral.integral_nonneg ht fun s _ =>
          Finset.sum_nonneg fun i _ => sq_nonneg _
      exact ⟨by linarith, by linarith⟩
    · intro i
      refine ⟨?_, ?_⟩
      · intro hci
        have hlin : Tendsto (fun s : ℝ => -2 * c i * s) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (by linarith)
        simpa [morseFlow] using (Real.tendsto_exp_atBot.comp hlin).mul_const (x i)
      · intro hci hxi
        have hlin : Tendsto (fun s : ℝ => -2 * c i * s) atTop atTop :=
          tendsto_id.const_mul_atTop (by linarith)
        have hlim := (Real.tendsto_exp_atTop.comp hlin).atTop_mul_const (abs_pos.mpr hxi)
        refine hlim.congr fun s => ?_
        dsimp only [Function.comp_def]
        rw [morseFlow, abs_mul, abs_of_pos (Real.exp_pos _)]
  · -- (2) Finite graded rational Morse chain complex
    intro N n d hd hdN
    have hrank : ∀ k : ℕ, n (k + 1) = morseDimZ d (k + 1) + morseDimB d k := fun k => by
      have h := LinearMap.finrank_range_add_finrank_ker (d k)
      rw [Module.finrank_fin_fun] at h
      dsimp only [morseDimZ, morseDimB]; omega
    have hblez : ∀ k : ℕ, morseDimB d k ≤ morseDimZ d k := fun k => by
      cases k with
      | zero =>
        unfold morseDimB morseDimZ
        exact (Submodule.finrank_le (LinearMap.range (d 0))).trans_eq (Module.finrank_fin_fun ℚ)
      | succ k =>
        unfold morseDimB morseDimZ
        have hsub : LinearMap.range (d (k + 1)) ≤ LinearMap.ker (d k) := by
          rintro _ ⟨v, rfl⟩
          exact LinearMap.mem_ker.mpr (by simpa using LinearMap.congr_fun (hd k) v)
        exact Submodule.finrank_mono hsub
    have hzlen : ∀ k : ℕ, morseDimZ d k ≤ n k := fun k => by
      cases k with
      | zero => exact le_rfl
      | succ k =>
        have := hrank k; omega
    refine ⟨fun k => ⟨hblez k, (Nat.sub_le _ _).trans (hzlen k)⟩, ?_⟩
    have hpartial : ∀ m : ℕ,
        ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (n k : ℤ) =
        (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * ((morseDimZ d k : ℤ) - (morseDimB d k : ℤ))) +
          (-1 : ℤ) ^ m * (morseDimB d m : ℤ) := by
      intro m
      induction m with
      | zero => simp [morseDimZ]
      | succ m ih =>
        rw [Finset.sum_range_succ (f := fun k => (-1 : ℤ) ^ k * (n k : ℤ)) (m + 1),
          Finset.sum_range_succ (f := fun k => (-1 : ℤ) ^ k * ((morseDimZ d k : ℤ) - (morseDimB d k : ℤ))) (m + 1),
          ih]
        have hr : (n (m + 1) : ℤ) = (morseDimZ d (m + 1) : ℤ) + (morseDimB d m : ℤ) := by
          exact_mod_cast hrank m
        rw [hr, pow_succ]; ring
    have hBN : morseDimB d N = 0 := by
      unfold morseDimB; rw [hdN, LinearMap.range_zero, finrank_bot]
    simpa [hBN] using hpartial N
  · -- (3) Symplectic MMP ray on Bl_1(CP^2)
    intro a b t hb hba
    dsimp only
    refine ⟨by ring, ?_, ?_, ?_⟩
    · intro ht hlt
      have htb : t < b := lt_of_lt_of_le hlt (min_le_left _ _)
      have htf : t < (a - b) / 2 := lt_of_lt_of_le hlt (min_le_right _ _)
      have hE : 0 < b - t := by linarith
      have hF : 0 < a - b - 2 * t := by linarith
      have hsum : 0 < a + b - 4 * t := by linarith
      exact ⟨hE, hF, by nlinarith⟩
    · intro h3; exact ⟨by linarith, by ring, by linarith⟩
    · intro h3; exact ⟨by linarith, by ring, by linarith, by linarith⟩
