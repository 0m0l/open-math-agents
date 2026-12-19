import OMAReductions.R_mo_379999_R1

-- Credit: @vavo
open Complex Filter
open UpperHalfPlane hiding I

theorem OMA.solution : OMA.R_mo_379999_R1.H2 := by
  intro a p j ha z
  let b : ℕ → ℂ := fun n => if h : 0 < n then a ⟨n,h⟩ else 0
  let C : ℂ := 2 * Real.pi * I
  have hb : b =O[atTop] (fun n : ℕ => (n : ℝ)^p) := by
    apply Asymptotics.isBigO_of_le atTop
    intro n
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases h : 0 < n
    · simpa [b,h] using ha ⟨n,h⟩
    · simp [b,h]
  have extend (f : ℕ → ℂ) :
      (∑' n : ℕ+, a n * f n) = ∑' n : ℕ, b n * f n := by
    have hs : Function.support (fun n => b n * f n) ⊆ Set.range (fun n : ℕ+ => n.val) := by
      intro n hn
      by_cases h : 0 < n
      · exact ⟨⟨n,h⟩,rfl⟩
      · exact False.elim (hn (by simp [b,h]))
    rw [← PNat.coe_injective.tsum_eq hs]
    exact tsum_congr fun n => by simp only [b,dif_pos n.pos]; rfl
  have hu (l : ℕ) : SummableLocallyUniformlyOn
      (fun n : ℕ => fun x => b n * iteratedDerivWithin l
        (fun w : ℂ => exp (C*w)^n) upperHalfPlaneSet x) upperHalfPlaneSet := by
    simpa [C, Pi.smul_def, smul_eq_mul] using
      summableLocallyUniformlyOn_iteratedDerivWithin_smul_cexp l p (p := 1) (by norm_num) hb
  simp_rw [mul_assoc (a _)]
  rw [extend (fun n => (n : ℂ)^j * exp (C*z)^n)]
  have he (w : ℂ) := extend (fun n => exp (C*w)^n)
  change iteratedDerivWithin j (fun w => ∑' n : ℕ+, a n * exp (C*w)^n.val)
    upperHalfPlaneSet (z : ℂ) = _
  rw [funext he, iteratedDerivWithin_tsum j isOpen_upperHalfPlaneSet z.2]
  · rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [iteratedDerivWithin_const_mul_field, iteratedDerivWithin_of_isOpen
      isOpen_upperHalfPlaneSet z.2]
    have hfun : (fun w : ℂ => exp (C*w)^n) = fun w => exp (C*n*w) := by
      funext w
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    rw [hfun, iteratedDeriv_cexp_const_mul, ← Complex.exp_nat_mul, mul_pow]
    change b n * (C^j * (n : ℂ)^j * exp (C*n*z)) = C^j * _
    rw [show C*(n : ℂ)*z = n*(C*z) by ring]
    ring
  · intro x hx
    simpa using (hu 0).summable hx
  · intro l _ _
    apply SummableLocallyUniformlyOn_congr _ (hu l)
    intro n x _
    exact (iteratedDerivWithin_const_mul_field _ _).symm
  · intro n l x _ hx
    simp_rw [funext (fun y : ℂ => iteratedDerivWithin_const_mul_field
      (n := l) (s := upperHalfPlaneSet) (x := y) (b n) (fun w : ℂ => exp (C*w)^n))]
    exact (differentiableAt_iteratedDerivWithin_cexp n l isOpen_upperHalfPlaneSet hx).const_mul _
