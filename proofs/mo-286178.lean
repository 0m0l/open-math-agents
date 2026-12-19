import OMAStatements.S_mo_286178
import Mathlib
open OMA.S_mo_286178
lemma alg (a b k m d : ℝ) (hm : m ≠ 0) : a = k*b ↔ m*a-d*b = (k-d/m)/m*(m^2*b) := by
  field_simp [hm]
  constructor
  · rintro rfl; ring
  · intro h
    apply mul_left_cancel₀ hm
    linear_combination h

theorem OMA.solution : type_of% @OMA.S_mo_286178.main := by
  rintro n _ g h μ _ gs ms hp ha hc v k
  have L : Differentiable ℝ (normalLine n) := by unfold normalLine; fun_prop
  have G := (ha 0 (by simp)).1
  have M := hp 0
  have H : Real.sqrt (h 0 0 0) = μ 0 := by rw [hc,G,mul_one,Real.sqrt_sq M.le]
  let D := deriv (fun t => μ (normalLine n t)) 0
  have A (i j : Fin n) : deriv (fun t => h (normalLine n t) i.succ j.succ) 0 = (2 * μ 0 * D) * g 0 i.succ j.succ + μ 0 ^ 2 * deriv (fun t => g (normalLine n t) i.succ j.succ) 0 := by
    simp only [hc]
    have d := ((ms.differentiable (by simp)).comp L).differentiableAt (x := 0)
    have e := (((gs i.succ j.succ).differentiable (by simp)).comp L).differentiableAt (x := 0)
    change deriv ((μ ∘ normalLine n)^2 * ((fun x => g x i.succ j.succ) ∘ normalLine n)) 0 = _
    rw [deriv_mul (d.pow 2) e, deriv_pow d]
    simp [Function.comp_def,normalLine,D]
  unfold principal
  rw [G,Real.sqrt_one,H]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  simp only [A]
  simp only [hc]
  have eq : (∑ j : Fin n, (-(2 * μ 0 * D * g 0 i.succ j.succ + μ 0 ^ 2 * deriv (fun t => g (normalLine n t) i.succ j.succ) 0) / (2 * μ 0)) * v j) = μ 0 * (∑ j : Fin n, (-deriv (fun t => g (normalLine n t) i.succ j.succ) 0 / (2 * 1)) * v j) - D * ∑ j : Fin n, g 0 i.succ j.succ * v j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [M.ne']
    ring
  rw [eq,alg _ _ _ _ D M.ne']
  simp only [D, Finset.mul_sum, mul_assoc]
