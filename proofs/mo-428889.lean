import OMAStatements.S_mo_428889
import Mathlib
open OMA.S_mo_428889
namespace FockTest
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
noncomputable def cut (N : ℕ) (x : ∀ n, E n) : lp E 2 := ∑ n ∈ Finset.range N, lp.single 2 n (x n)
lemma cutval (N : ℕ) (x : ∀ n, E n) (n : ℕ) : (cut N x : lp E 2) n = if n < N then x n else 0 := by
 classical
 rw [cut, lp.coeFn_sum, Finset.sum_apply]
 by_cases h : n < N
 · rw [if_pos h, Finset.sum_eq_single n]
   · simp
   · intro b _ hb; exact lp.single_apply_ne _ _ _ (Ne.symm hb)
   · simp [h]
 · rw [if_neg h]; apply Finset.sum_eq_zero; intro i hi
   apply lp.single_apply_ne; intro e; subst i; exact h (Finset.mem_range.mp hi)
lemma cutsq (N : ℕ) (x : ∀ n, E n) : ‖cut N x‖ ^ 2 = ∑ n ∈ Finset.range N, ‖x n‖ ^ 2 := by
 have ht := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (cut N x)
 norm_num at ht
 rw [ht, tsum_eq_sum (s := Finset.range N)]
 · apply Finset.sum_congr rfl; intro i hi; rw [cutval, if_pos (Finset.mem_range.mp hi)]
 · intro i hi; simp [cutval, show ¬ i < N by simpa using hi]
end FockTest
open FockTest
theorem OMA.solution : type_of% @OMA.S_mo_428889.main := by
 classical
 intro E _ _ _ I F a
 let L := fun k l => F.tensor k l (a k)
 change (∀ x : lp E 2, Summable (fun n => ‖coeff E L x n‖ ^ 2)) ↔ _
 let row (n : ℕ) : lp E 2 →L[ℂ] E n := ∑ l ∈ Finset.range (n+1), (entry E L n l).comp (lp.evalCLM ℂ E 2 l)
 have hr (n) (x : lp E 2) : row n x = coeff E L x n := by simp [row, coeff, ContinuousLinearMap.sum_apply]; rfl
 let T (N : ℕ) : lp E 2 →L[ℂ] lp E 2 := ∑ n ∈ Finset.range N, (lp.singleContinuousLinearMap ℂ E 2 n).comp (row n)
 have hT (N) (x : lp E 2) : T N x = cut N (coeff E L x) := by simp [T, cut, ContinuousLinearMap.sum_apply, hr]
 constructor
 · intro h
   obtain ⟨B,hB⟩ := banach_steinhaus (g := T) (by
     intro x
     refine ⟨Real.sqrt (∑' n, ‖coeff E L x n‖ ^ 2), fun N => Real.le_sqrt_of_sq_le ?_⟩
     rw [hT, cutsq]; exact (h x).sum_le_tsum _ (fun _ _ => sq_nonneg _))
   refine ⟨B^2, fun N x => ?_⟩
   have hb := (T N).le_opNorm (cut N x)
   have hb' := hb.trans (mul_le_mul_of_nonneg_right (hB N) (norm_nonneg _))
   have hs := pow_le_pow_left₀ (norm_nonneg _) hb' 2
   rw [hT, cutsq, mul_pow, cutsq] at hs
   have he (n : ℕ) (hn : n < N) : coeff E L (cut N x) n = coeff E L x n := by
     unfold coeff
     apply Finset.sum_congr rfl
     intro l hl
     rw [cutval]
     congr 1
     have hl' := Finset.mem_range.mp hl
     exact if_pos (by omega)
   have hsum : (∑ n ∈ Finset.range N, ‖coeff E L x n‖ ^ 2) =
       ∑ n ∈ Finset.range N, ‖coeff E L (cut N x) n‖ ^ 2 := by
     apply Finset.sum_congr rfl
     intro n hn
     rw [he n (Finset.mem_range.mp hn)]
   rw [hsum]
   exact hs
 · rintro ⟨C,h⟩ x
   have hm := (memℓp_gen_iff (p := 2) (by norm_num)).mp x.property
   norm_num at hm
   apply summable_of_sum_range_le (fun _ => sq_nonneg _) (c := max C 0 * ∑' n, ‖x n‖ ^ 2)
   intro N
   exact (h N x).trans (mul_le_mul (le_max_left _ _) (hm.sum_le_tsum _ (fun _ _ => sq_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_max_right _ _))
