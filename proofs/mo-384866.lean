import OMAStatements.S_mo_384866
import Mathlib

-- Credit: @pankajarm
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384866.main) := by
  intro h
  have hw : ∀ t : ℝ, ((1/2 : ℂ) * Complex.exp (Real.pi * Complex.I * t)) ^ 2 =
      OMA.S_mo_384866.loop (1/4) t := by
    intro t
    unfold OMA.S_mo_384866.loop
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have key := h id differentiableOn_id
    (by
      intro z hz w hw0
      have hz0 : z ≠ 0 := hz.1
      have : w.val = 0 := by simpa using hw0
      have := w.property
      simp_all)
    (by
      intro z hz p T
      apply LinearMap.ext
      intro x
      rw [LinearMap.zero_apply]
      by_cases hp : (p : ℤ) = 0
      · have : ((p : ℤ) - 1) ≠ 0 := by omega
        have hx := (T x).property
        simp only [OMA.S_mo_384866.hodge, if_neg this, Submodule.mem_bot] at hx
        exact Subtype.ext hx
      · have hx := x.property
        simp only [OMA.S_mo_384866.hodge, if_neg hp, Submodule.mem_bot] at hx
        have : x = 0 := Subtype.ext hx
        rw [this, map_zero])
    (1/4) (by norm_num) (by norm_num)
    (fun t => (1/2 : ℂ) * Complex.exp (Real.pi * Complex.I * t)) (by fun_prop)
    (fun t _ => hw t)
    (fun w => w.val)
    (by have := hw 0; simpa [OMA.S_mo_384866.loop] using this)
    (by have := hw 1; simpa [OMA.S_mo_384866.loop] using this)
  simp at key
  norm_num at key
