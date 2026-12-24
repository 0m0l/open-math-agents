import OMAStatements.S_mo_50275
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_50275.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ e₁ e₂ e₃ x h g₂ g₃
    have h3 : e₃ = -e₁ - e₂ := by linear_combination h
    simp only [g₂, g₃]
    subst h3; ring
  · intro K _ h2 e₁ e₂ e₃ p dp ddp ψ dψ ddψ h hdp hddp hψ hd hdd hne
    have h3 : e₃ = -e₁ - e₂ := by linear_combination h
    have h4 : (4:K) ≠ 0 := by
      have : (4:K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    have hsq : dψ ^ 2 = (p - e₂) * (p - e₃) := by
      have : 4 * (p - e₁) * (dψ ^ 2) = 4 * (p - e₁) * ((p - e₂) * (p - e₃)) := by
        rw [← hψ]
        rw [← hψ] at hdp
        rw [← hd] at hdp
        linear_combination hdp
      have hne' : p - e₁ ≠ 0 := by
        rw [← hψ]; exact pow_ne_zero _ hne
      exact mul_left_cancel₀ (mul_ne_zero h4 hne') this
    have hdd2 : 2 * (dψ ^ 2 + ψ * ddψ) = ddp := by
      rw [hdd]; field_simp
    have key : ψ * ddψ = ψ * ((2 * p + e₁) * ψ) := by
      apply mul_left_cancel₀ h2
      subst h3
      linear_combination hdd2 + hddp - 2 * hsq - 2 * (2 * p + e₁) * hψ
    have := mul_left_cancel₀ hne key
    rw [this]; ring
  · intro x hx ψ
    have hopen : ∀ᶠ t in nhds x, Real.sin t ≠ 0 :=
      Real.continuous_sin.continuousAt.eventually_ne hx
    have h1 : deriv ψ =ᶠ[nhds x] fun t => -Real.cos t / Real.sin t ^ 2 := by
      filter_upwards [hopen] with t ht
      exact ((Real.hasDerivAt_sin t).inv ht).deriv
    have h2 : HasDerivAt (fun t => -Real.cos t / Real.sin t ^ 2)
        ((- -Real.sin x * Real.sin x ^ 2 - -Real.cos x * ((2:ℕ) * Real.sin x ^ (2-1) * Real.cos x)) / (Real.sin x ^ 2) ^ 2) x :=
      (Real.hasDerivAt_cos x).neg.div ((Real.hasDerivAt_sin x).pow 2) (pow_ne_zero _ hx)
    rw [h1.deriv_eq, h2.deriv]
    simp only [ψ]
    have hc : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := Real.cos_sq' x
    field_simp
    push_cast
    ring_nf
    rw [hc]; ring
  · intro p g₂ g₃ x hp hdp hdd
    have a := hdp.hasDerivAt
    have b := hp.hasDerivAt
    have := ((((a.pow 2).sub ((b.pow 3).const_mul 4)).add (b.const_mul g₂)).add_const g₃)
    refine this.deriv.trans ?_
    rw [hdd]; push_cast; ring
