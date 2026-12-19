import OMAStatements.S_mo_366175
import Mathlib
-- Credit: @pankajarm

namespace OMA.X212w8D

open Set MeasureTheory

lemma ind_int (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (F : ℝ → ℝ) :
    ∫ s in (0 : ℝ)..1, (Icc (0 : ℝ) t).indicator F s = ∫ s in (0 : ℝ)..t, F s := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le ht.1,
    integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
  congr 2
  ext s
  simp only [mem_inter_iff, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨_, h2⟩, h3, _⟩; exact ⟨h3, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1.le, h2⟩, h1, h2.trans ht.2⟩

lemma ind_ii (t : ℝ) (F : ℝ → ℝ) (hF : IntervalIntegrable F volume 0 1) :
    IntervalIntegrable (fun s => (Icc (0 : ℝ) t).indicator F s) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hF ⊢
  exact hF.indicator measurableSet_Icc

lemma ind_mul (t c : ℝ) (G : ℝ → ℝ) :
    (fun s => (Icc (0 : ℝ) t).indicator (fun _ => c) s * G s) =
      fun s => (Icc (0 : ℝ) t).indicator (fun s => c * G s) s := by
  funext s
  by_cases h : s ∈ Icc (0 : ℝ) t <;> simp [indicator, h]

lemma ind_mul2 (t u c d : ℝ) :
    (fun s => (Icc (0 : ℝ) t).indicator (fun _ => c) s * (Icc (0 : ℝ) u).indicator (fun _ => d) s)
      = fun s => (Icc (0 : ℝ) (min t u)).indicator (fun _ => c * d) s := by
  funext s
  simp only [indicator, mem_Icc, le_min_iff]
  split_ifs <;> simp_all

end OMA.X212w8D

open Set MeasureTheory OMA.X212w8D in
theorem OMA.solution : type_of% @OMA.S_mo_366175.main := by
  intro n t c ht
  constructor
  · intro h h' h0 hc hd
    have hii : IntervalIntegrable h' volume 0 1 :=
      (hc.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
    have hterm : ∀ i, IntervalIntegrable
        (fun s => (Icc (0 : ℝ) (t i)).indicator (fun _ => c i) s * h' s) volume 0 1 := by
      intro i
      rw [ind_mul]
      exact ind_ii _ _ (hii.const_mul (c i))
    simp_rw [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum (fun i _ => hterm i)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ind_mul, ind_int _ (ht i), intervalIntegral.integral_const_mul]
    have hsub : uIcc 0 (t i) ⊆ Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le (ht i).1]; exact Icc_subset_Icc le_rfl (ht i).2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hd x (hsub hx))
      ((hc.mono hsub).intervalIntegrable), h0, sub_zero]
  · have hsq : (fun s => (∑ i : Fin n, (Icc (0 : ℝ) (t i)).indicator (fun _ => c i) s) ^ 2) =
        fun s => ∑ i : Fin n, ∑ j : Fin n,
          (Icc (0 : ℝ) (min (t i) (t j))).indicator (fun _ => c i * c j) s := by
      funext s
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      exact congrFun (ind_mul2 (t i) (t j) (c i) (c j)) s
    have hint : ∀ i j : Fin n, IntervalIntegrable
        (fun s => (Icc (0 : ℝ) (min (t i) (t j))).indicator (fun _ => c i * c j) s) volume 0 1 :=
      fun i j => ind_ii _ _ intervalIntegrable_const
    have hint2 : ∀ i : Fin n, IntervalIntegrable (fun s => ∑ j : Fin n,
        (Icc (0 : ℝ) (min (t i) (t j))).indicator (fun _ => c i * c j) s) volume 0 1 := by
      intro i
      have := IntervalIntegrable.sum Finset.univ (fun j _ => hint i j)
      rw [Finset.sum_fn] at this
      exact this
    rw [hsq, intervalIntegral.integral_finsetSum (fun i _ => hint2 i)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [intervalIntegral.integral_finsetSum (fun j _ => hint i j)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hm : min (t i) (t j) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min (ht i).1 (ht j).1, (min_le_left _ _).trans (ht i).2⟩
    rw [ind_int _ hm, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
