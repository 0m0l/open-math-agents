import OMAStatements.S_mo_495534
import Mathlib

namespace OMA.W271

open Real Set
open scoped ContDiff

noncomputable def H (x y t : ℝ) : ℝ := cos x + sin t * cos y

open OMA.S_mo_495534 in
theorem dxH : dx H = fun x _ _ => -sin x := by
  funext x y t; simp [dx, H]

open OMA.S_mo_495534 in
theorem dyH : dy H = fun _ y t => -(sin t * sin y) := by
  funext x y t; simp [dy, H]

open OMA.S_mo_495534 in
theorem dtH : dt H = fun _ y t => cos t * cos y := by
  funext x y t
  show deriv (fun t => cos x + sin t * cos y) t = _
  simp

theorem fin_sin (v : ℝ) : {t ∈ Icc (-(π / 2)) (3 * π / 2) | sin t = v}.Finite := by
  have h1 : {t ∈ Icc (-(π / 2)) (π / 2) | sin t = v}.Subsingleton := by
    intro a ha b hb
    exact injOn_sin ha.1 hb.1 (ha.2.trans hb.2.symm)
  have h2 : {t ∈ Icc (π / 2) (3 * π / 2) | sin t = v}.Subsingleton := by
    intro a ha b hb
    have := injOn_sin (x₁ := π - a) (x₂ := π - b)
      ⟨by linarith [ha.1.2], by linarith [ha.1.1]⟩ ⟨by linarith [hb.1.2], by linarith [hb.1.1]⟩
      (by rw [sin_pi_sub, sin_pi_sub, ha.2, hb.2])
    linarith
  apply (h1.finite.union h2.finite).subset
  rintro t ⟨⟨ht1, ht2⟩, hv⟩
  by_cases h : t ≤ π / 2
  · exact Or.inl ⟨⟨ht1, h⟩, hv⟩
  · exact Or.inr ⟨⟨by linarith, ht2⟩, hv⟩

theorem cos_of_sin_zero {x : ℝ} (h : sin x = 0) : cos x = 1 ∨ cos x = -1 := by
  have := sin_sq_add_cos_sq x
  rw [h] at this
  have : (cos x - 1) * (cos x + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

open OMA.S_mo_495534 in
theorem aux : type_of% @OMA.S_mo_495534.main := by
  refine ⟨H, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [H]
    fun_prop
  · intro y t; simp only [H]; intro x
    simp [cos_add_two_pi]
  · intro x t; simp only [H]; intro y
    simp [cos_add_two_pi]
  · intro x y t
    simp [H, sin_add_two_pi]
  · rintro x y t ⟨hx, hy, ht⟩
    rw [dxH] at hx
    rw [dyH] at hy
    rw [dtH] at ht
    simp only at hx hy ht
    have hdxx : dx (dx H) x y t = -cos x := by rw [dxH]; simp [dx]
    have hdyx : dy (dx H) x y t = 0 := by rw [dxH]; simp [dy]
    have htx : dt (dx H) x y t = 0 := by rw [dxH]; simp [dt]
    have hxy : dx (dy H) x y t = 0 := by rw [dyH]; simp [dx]
    have hyy : dy (dy H) x y t = -(sin t * cos y) := by rw [dyH]; simp [dy]
    have hty : dt (dy H) x y t = -(cos t * sin y) := by rw [dyH]; simp [dt]
    have hxt : dx (dt H) x y t = 0 := by rw [dtH]; simp [dx]
    have hyt : dy (dt H) x y t = -(cos t * sin y) := by rw [dtH]; simp [dy]
    have htt : dt (dt H) x y t = -(sin t * cos y) := by rw [dtH]; simp [dt]
    rw [Hessian, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.tail_cons, Matrix.head_fin_const]
    rw [hdxx, hdyx, htx, hxy, hyy, hty, hxt, hyt, htt]
    have sx : sin x = 0 := by linarith
    have cx := cos_of_sin_zero sx
    have e1 := sin_sq_add_cos_sq t
    have e2 := sin_sq_add_cos_sq y
    have key : (sin t * cos y) ^ 2 - (cos t * sin y) ^ 2 ≠ 0 := by
      rcases mul_eq_zero.1 (neg_eq_zero.1 hy) with h | h
      · rw [h] at e1
        have : cos y = 0 := by
          rcases mul_eq_zero.1 ht with h' | h'
          · nlinarith
          · exact h'
        rw [h, this]; nlinarith
      · rw [h] at e2
        have : cos t = 0 := by
          rcases mul_eq_zero.1 ht with h' | h'
          · exact h'
          · nlinarith
        rw [h, this]; nlinarith
    intro hd
    apply key
    rcases cx with c | c <;> rw [c] at hd <;> nlinarith
  · intro s
    let F : Finset ℝ := {0, s - 1, 1 - s, s + 1, -s - 1}
    apply (F.finite_toSet.biUnion fun v _ => fin_sin v).subset
    rintro t ⟨ht, hreg⟩
    simp only [IsRegularSlice, not_forall, not_or, not_not] at hreg
    obtain ⟨x, y, hs, hx, hy⟩ := hreg
    rw [dxH] at hx
    rw [dyH] at hy
    simp only [neg_eq_zero] at hx hy
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe]
    have cx := cos_of_sin_zero hx
    simp only [H] at hs
    rcases mul_eq_zero.1 hy with h | h
    · exact ⟨0, by simp [F], ht, h⟩
    · have cy := cos_of_sin_zero h
      rcases cx with c1 | c1 <;> rcases cy with c2 | c2 <;> rw [c1, c2] at hs
      · exact ⟨s - 1, by simp [F], ht, by linarith⟩
      · exact ⟨1 - s, by simp [F], ht, by linarith⟩
      · exact ⟨s + 1, by simp [F], ht, by linarith⟩
      · exact ⟨-s - 1, by simp [F], ht, by linarith⟩
  · intro y
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [dxH]; simp
    · rw [dyH]; simp
    · rw [dyH]; simp [dy]
    · rw [dyH]; simp [dx]

end OMA.W271

theorem OMA.solution : type_of% @OMA.S_mo_495534.main := OMA.W271.aux
