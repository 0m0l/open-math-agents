import OMAStatements.S_mo_475671
import Mathlib

lemma mo_tele (z : ℂ) (n : ℕ) (h : ∀ m ≤ n, completedRiemannZeta (z - m) ≠ 0) :
    ∏ j : Fin n, completedRiemannZeta (z - (j + 1)) / completedRiemannZeta (z - j) =
      completedRiemannZeta (z - n) / completedRiemannZeta z := by
  induction n with
  | zero => simp_all
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp [ih fun m hm => h m (by omega), h n (by omega)]

open OMA.S_mo_475671 in
lemma mo_recur (n : ℕ) (s : ℂ) (h : ∀ m ≤ 2 * n + 2, completedRiemannZeta (2 * s - m) ≠ 0) :
    siegelGK (n + 1) s =
      completedRiemannZeta (2 * s - (n + 1 : ℕ)) / completedRiemannZeta (2 * s) * siegelGK n (s - 1) := by
  rw [← mo_tele _ _ fun m hm => h m (by omega)]
  simp [siegelGK, Finset.prod_filter, Fin.prod_univ_succ]
  ring_nf

open OMA.S_mo_475671 in
theorem OMA.solution : type_of% @OMA.S_mo_475671.main := by
  refine ⟨?_, mo_recur, fun n h => ?_, ?_, fun n hn => ?_⟩
  · intro n S L
    have key : ∀ k, (∑ i ∈ S, if i = k then 1 else 0) +
        ∑ p ∈ L, ((if p.1 = k then 1 else 0) + if p.2 = k then 1 else 0) = n := by
      intro k
      rw [Finset.sum_finset_product _ Finset.univ Finset.Ioi (by simp [L])]
      simp [S, Finset.sum_add_distrib, Finset.filter_gt_eq_Iio, apply_ite Finset.card]
      omega
    have := Fintype.sum_congr _ _ key
    rw [Finset.sum_add_distrib, Finset.sum_comm (t := L)] at this
    simp [S, Finset.sum_add_distrib] at this
    refine ⟨?_, ?_, key, fun i => by ring⟩ <;> simp [S] <;> linarith
  · clear h
    induction n with
    | zero => simp [siegelGK, siegelGKClosed]
    | succ n ih =>
      intro s h
      rw [mo_recur n s (fun m hm => h m (by omega)),
        ih (s - 1) (fun m hm => by convert h (m + 2) (by omega) using 2; push_cast; ring)]
      rcases n.even_or_odd' with ⟨k, rfl | rfl⟩ <;>
        simp only [siegelGKClosed, Finset.prod_div_distrib, show (2 * k + 1) / 2 = k by omega,
          show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1 + 1 + 1) / 2 = k + 1 by omega] <;>
        rw [Finset.prod_range_succ]
      · rw [Finset.prod_range_succ']
        push_cast
        ring_nf
      · rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ',
          show 2 * (s - 1) - 2 * (k : ℂ) = 2 * s - ((2 * k + 1 + 1 : ℕ) : ℂ) by push_cast; ring]
        simp only [← div_div]
        rw [div_mul_div_cancel₀' (h _ (by omega))]
        push_cast
        ring_nf
  · intro n s h
    simp only [siegelGKClosed, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j hj => by
      rw [show 2 * ((n : ℂ) - s) - (2 * n - 1 - 2 * j) = 1 - (2 * s - 2 * j) by ring,
        show 2 * ((n : ℂ) - s) - 2 * j = 1 - (2 * s - (2 * n - 1 - 2 * j)) by ring,
        completedRiemannZeta_one_sub, completedRiemannZeta_one_sub, div_mul_div_cancel₀' (h j hj).1,
        div_self (h j hj).2]
  · refine ⟨by ring, fun j hj _ => ?_, fun j hj => ⟨?_, fun h0 => ?_⟩⟩ <;> simp at hj <;> try omega
    have hre : 1 < (2 * (n : ℂ) - 2 * j).re := by
      simp
      linarith [(by norm_cast; omega : (j : ℝ) + 1 ≤ n)]
    apply riemannZeta_ne_zero_of_one_lt_re hre
    rw [riemannZeta_def_of_ne_zero fun h => by norm_num [h] at hre, h0, zero_div]
