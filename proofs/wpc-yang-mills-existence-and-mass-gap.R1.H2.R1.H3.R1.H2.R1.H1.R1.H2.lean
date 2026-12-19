import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro g C order T k hn hsimple hreg hord hprop hcurv hstress hU z space hz
  have tube : ∀ w : Hierarchy.OPEComplexTimes 2, w ∈ Hierarchy.orderedTube 2 ↔ (w 0).im < (w 1).im := by
    intro w
    show StrictMono (fun i => (w i).im) ↔ _
    rw [Fin.strictMono_iff_lt_succ]
    simp [Fin.forall_fin_one]
  obtain ⟨U, hUo, ⟨z₀, hz₀⟩, hUsub, hU0⟩ := hU space
  set v : Fin 2 → T.Tag := fun _ => ⟨4, T.centeredTrace⟩ with hv
  set ℓ : ℂ → Hierarchy.OPEComplexTimes 2 := fun t => z₀ + t • (z - z₀) with hℓ
  have hℓc : Continuous ℓ := by fun_prop
  have hℓd : Differentiable ℂ ℓ := by fun_prop
  set S : Set ℂ := ℓ ⁻¹' Hierarchy.orderedTube 2 with hS
  have hSeq : S = {t : ℂ | (ℓ t 0).im < (ℓ t 1).im} := by
    ext t; exact tube (ℓ t)
  have hSo : IsOpen S := by
    rw [hSeq]
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have hSc : Convex ℝ S := by
    rw [hSeq]
    intro x hx y hy a b ha hb hab
    simp only [hℓ, Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Complex.add_im, Complex.mul_im, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.mul_re] at hx hy ⊢
    obtain rfl : b = 1 - a := by linarith
    rcases ha.eq_or_lt with h | h
    · subst h
      simp only [zero_mul, sub_zero, zero_add, one_mul, add_zero] at hy ⊢
      linarith
    · nlinarith [mul_pos h (sub_pos.2 hx), mul_nonneg hb (sub_nonneg.2 hy.le)]
  have hdiff : DifferentiableOn ℂ (fun t => T.continuation v (ℓ t) space) S :=
    (hprop.reconstruction.analytic v space).comp hℓd.differentiableOn (fun t ht => ht)
  have han := hdiff.analyticOnNhd hSo
  have h0S : (0 : ℂ) ∈ S := by
    rw [hS, Set.mem_preimage]
    simpa [hℓ] using hUsub hz₀
  have hev : (fun t => T.continuation v (ℓ t) space) =ᶠ[nhds 0] 0 := by
    have hmem : ℓ ⁻¹' U ∈ nhds (0 : ℂ) :=
      (hUo.preimage hℓc).mem_nhds (by simpa [hℓ] using hz₀)
    filter_upwards [hmem] with t ht
    exact hU0 _ ht
  have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hSc.isPreconnected h0S hev
  have h1S : (1 : ℂ) ∈ S := by
    rw [hS, Set.mem_preimage]
    simpa [hℓ] using hz
  have := hall h1S
  simpa [hℓ] using this
