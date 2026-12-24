import OMAReductions.R_arxiv_2509_21253_R1
import Mathlib
open Finset

theorem OMA.solution : OMA.R_arxiv_2509_21253_R1.H2 := by
  classical
  intro X A k m P L hp hl hm ht hk he
  let U := {e : ℝ | ∃ μ : X → ℝ, (∀ x ∈ A, 0 ≤ μ x) ∧
      (∑ x ∈ A, μ x) = 1 ∧ e = ∑ x ∈ A, ∑ y ∈ A, k x y * μ x * μ y}
  have ha : A.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at ht
    exact hp.ne ht
  obtain ⟨p,hpA,low⟩ := exists_min_image (A ×ˢ A) (fun p => k p.1 p.2) (ha.product ha)
  have kp := hk _ (mem_product.mp hpA).1 _ (mem_product.mp hpA).2
  have lower : k p.1 p.2 ∈ lowerBounds U := by
    rintro e ⟨μ,nn,one,rfl⟩
    calc
      _ = ∑ x ∈ A, ∑ y ∈ A, k p.1 p.2 * μ x * μ y := by
        simp [← mul_sum,one]
      _ ≤ _ := sum_le_sum fun x hx => sum_le_sum fun y hy =>
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (low (x,y) (mem_product.mpr ⟨hx,hy⟩)) (nn x hx)) (nn y hy)
  let T := ∑ x ∈ A, ∑ y ∈ A, k x y * m x * m y
  have witness : T / (P*P) ∈ U := by
    refine ⟨fun x => m x / P,fun x hx => div_nonneg (hm x hx) hp.le,?_,?_⟩
    · rw [← sum_div,ht,div_self hp.ne']
    · unfold T
      rw [sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_div]
      exact sum_congr rfl fun y _ => by ring
  have pos := kp.trans_le (le_csInf (show U.Nonempty from ⟨_,witness⟩) lower)
  have ub := csInf_le (show BddBelow U from ⟨_,lower⟩) witness
  change P ≤ L * (sInf U)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ pos]
  have z := (le_div_iff₀ (by positivity : 0 < P*P)).mp ub
  apply le_of_mul_le_mul_right _ hp
  exact le_trans (by apply le_of_eq; ring) (z.trans he)
