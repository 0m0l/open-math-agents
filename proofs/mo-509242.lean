import OMAStatements.S_mo_509242
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open OMA.S_mo_509242 MeasureTheory

private lemma exp_le_of_rpow_bound {α β K : ℝ} (hK : 0 < K)
    (h : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ^ α ≤ K * (N : ℝ) ^ β) : α ≤ β := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < α - β := sub_pos.mpr hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 : ℝ) (Real.exp (Real.log K / (α - β))))
  have hN1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hN_ge : 1 ≤ N := by
    have : (1 : ℕ) < N := by exact_mod_cast hN1
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one hN1
  have hbound := h N hN_ge
  have hdiv : (N : ℝ) ^ (α - β) ≤ K := by
    rw [Real.rpow_sub hN_pos]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hN_pos β)).mpr hbound
  have hlog : (α - β) * Real.log (N : ℝ) ≤ Real.log K := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hN_pos (α - β)) hdiv
    rw [Real.log_rpow hN_pos] at h1
    linarith
  have hN_exp : Real.exp (Real.log K / (α - β)) < (N : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hN
  have hlog_gt : Real.log K / (α - β) < Real.log (N : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hN_exp
    rwa [Real.log_exp] at this
  have hmul : Real.log K < (α - β) * Real.log (N : ℝ) := by
    have := (div_lt_iff₀ hpos).mp hlog_gt
    linarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_509242.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d s t p q A B C hA hB hC hlam
    refine exp_le_of_rpow_bound (K := C * A / B) (by positivity) ?_
    intro N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h1 := hlam (N : ℝ) hN1
    rw [div_mul_eq_mul_div, le_div_iff₀ hB]
    linarith
  · intro X _ μ N r I f hr hI hdisj hInt hVal
    have hpoint : ∀ x : X, |∑ i : Fin N, f i x| ^ r = ∑ i : Fin N, |f i x| ^ r := by
      intro x
      by_cases hex : ∃ i : Fin N, f i x ≠ 0
      · obtain ⟨i₀, hi₀⟩ := hex
        have hzero : ∀ j : Fin N, j ≠ i₀ → f j x = 0 := by
          intro j hj
          by_contra hfj
          have hmem_j : x ∈ Function.support (f j) := hfj
          have hmem_i : x ∈ Function.support (f i₀) := hi₀
          exact Set.disjoint_left.mp (hdisj j i₀ hj) hmem_j hmem_i
        have hsum1 : ∑ i : Fin N, f i x = f i₀ x :=
          Finset.sum_eq_single i₀ (fun j _ hj => hzero j hj) (fun h => absurd (Finset.mem_univ i₀) h)
        have hsum2 : ∑ i : Fin N, |f i x| ^ r = |f i₀ x| ^ r := by
          refine Finset.sum_eq_single i₀ (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i₀) h)
          rw [hzero j hj, abs_zero, Real.zero_rpow (ne_of_gt hr)]
        rw [hsum1, hsum2]
      · push Not at hex
        have hsum1 : ∑ i : Fin N, f i x = 0 := Finset.sum_eq_zero (fun i _ => hex i)
        have hsum2 : ∑ i : Fin N, |f i x| ^ r = 0 := by
          refine Finset.sum_eq_zero (fun i _ => ?_)
          rw [hex i, abs_zero, Real.zero_rpow (ne_of_gt hr)]
        rw [hsum1, abs_zero, Real.zero_rpow (ne_of_gt hr), hsum2]
    simp_rw [hpoint]
    rw [integral_finsetSum Finset.univ (fun i _ => hInt i)]
    have hsumI : ∑ i : Fin N, ∫ x, |f i x| ^ r ∂μ = (N : ℝ) * I := by
      simp [hVal]
    rw [hsumI, Real.mul_rpow (Nat.cast_nonneg N) hI]
  · intro p q A B C hp hq hA hB hC hN
    have hinv : 1 / q ≤ 1 / p := by
      refine exp_le_of_rpow_bound (K := C * A / B) (by positivity) ?_
      intro N hN1
      have h1 := hN N hN1
      rw [div_mul_eq_mul_div, le_div_iff₀ hB]
      linarith
    exact (one_div_le_one_div hq hp).mp hinv
  · intro d s t p q hp hpq hscal
    have hq : 0 < q := lt_of_lt_of_le hp hpq
    have hdiv : (d : ℝ) / q ≤ (d : ℝ) / p :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg d) hp hpq
    linarith
