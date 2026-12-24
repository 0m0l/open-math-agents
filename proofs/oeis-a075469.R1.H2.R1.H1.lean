import OMAReductions.R_oeis_a075469_R1_H2_R1

theorem a075_H1 : ∀ (N : ℕ) [NeZero N] (f : ZMod N → ℝ),
    (∑ a : ZMod N, ((ZMod.dft (fun x => (f x : ℂ)) a) ^ 2).re) =
      (N : ℝ) * ∑ x : ZMod N, f x * f (-x) := by
  intro N _ f
  set F := ZMod.dft (fun x => (f x : ℂ))
  have key : ∑ a : ZMod N, F a ^ 2 = (N : ℂ) * ∑ x : ZMod N, (f x : ℂ) * f (-x) := by
    have h2 : ∀ a, F a ^ 2 = ∑ x, ZMod.stdAddChar (-(x * a)) * (f x : ℂ) * F a := by
      intro a
      rw [sq]
      conv_lhs => arg 1; rw [show F a = ZMod.dft (fun x => (f x : ℂ)) a from rfl, ZMod.dft_apply]
      rw [Finset.sum_mul]; simp [smul_eq_mul]
    simp_rw [h2]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hd := congrFun (ZMod.dft_dft (fun x => (f x : ℂ))) x
    rw [ZMod.dft_apply] at hd
    simp only [smul_eq_mul] at hd
    calc ∑ a, ZMod.stdAddChar (-(x * a)) * (f x : ℂ) * F a
        = (f x : ℂ) * ∑ a, ZMod.stdAddChar (-(a * x)) * F a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; rw [mul_comm x a]; ring
      _ = _ := by rw [hd]; ring
  have := congrArg Complex.re key
  rw [Complex.re_sum] at this
  rw [this]
  simp [← Complex.ofReal_mul, ← Complex.ofReal_sum]

theorem OMA.solution : OMA.R_oeis_a075469_R1_H2_R1.H1 := a075_H1
