import OMAStatements.S_mo_45645

open OMA.S_mo_45645
open Complex Filter Set Asymptotics

theorem OMA.solution : type_of% @OMA.S_mo_45645.main := by
  have strip : ∀ (f : ℂ → ℂ) (ML MR : ℝ), 0 < ML → 0 < MR →
      DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ)) →
      (∃ c < Real.pi, ∃ B : ℝ, Asymptotics.IsBigO
        (Filter.comap (fun z : ℂ ↦ |z.im|) Filter.atTop ⊓
          Filter.principal (Complex.re ⁻¹' Set.Ioo (1 / 2 : ℝ) (3 / 2 : ℝ)))
        f (fun z ↦ Real.exp (B * Real.exp (c * |z.im|)))) →
      (∀ z : ℂ, z.re = 1 / 2 → ‖f z‖ ≤ ML) →
      (∀ z : ℂ, z.re = 3 / 2 → ‖f z‖ ≤ MR) →
      ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
        ‖f z‖ ≤ ML ^ (3 / 2 - z.re) * MR ^ (z.re - 1 / 2) := by
    intro f ML MR hML hMR hf hg hl hr z hz₁ hz₂
    let w : ℂ → ℂ := fun x ↦ Complex.exp (-((3 / 2 - x) * (Real.log ML : ℂ) +
      (x - 1 / 2) * (Real.log MR : ℂ)))
    let A : ℂ → ℝ := fun x ↦ (3 / 2 - x.re) * Real.log ML +
      (x.re - 1 / 2) * Real.log MR
    have hw : ∀ x, ‖w x‖ = Real.exp (-A x) := by
      intro x
      dsimp [w, A]
      rw [Complex.norm_exp]
      simp [Complex.mul_re, Complex.div_re]
    have hratio (x : ℂ) :
        ‖w x * f x‖ ≤ 1 ↔ ‖f x‖ ≤ Real.exp (A x) := by
      rw [norm_mul, hw, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    have hwD : Differentiable ℂ w := by
      dsimp [w]
      fun_prop
    have hwB (x : ℂ) (hx₁ : 1 / 2 ≤ x.re) (hx₂ : x.re ≤ 3 / 2) :
        ‖w x‖ ≤ Real.exp (|Real.log ML| + |Real.log MR|) := by
      rw [hw, Real.exp_le_exp]
      have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log ML))
        (sub_nonneg.mpr hx₂)
      have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log MR))
        (sub_nonneg.mpr hx₁)
      have h₃ := mul_le_mul_of_nonneg_right (show 3 / 2 - x.re ≤ 1 by linarith)
        (abs_nonneg (Real.log ML))
      have h₄ := mul_le_mul_of_nonneg_right (show x.re - 1 / 2 ≤ 1 by linarith)
        (abs_nonneg (Real.log MR))
      dsimp [A]
      linarith
    have hgrowth : ∃ c < Real.pi / ((3 / 2 : ℝ) - 1 / 2), ∃ B : ℝ,
        IsBigO (comap (fun x : ℂ ↦ |x.im|) atTop ⊓
          𝓟 (Complex.re ⁻¹' Ioo (1 / 2 : ℝ) (3 / 2 : ℝ)))
          (fun x ↦ w x * f x) (fun x ↦ Real.exp (B * Real.exp (c * |x.im|))) := by
      obtain ⟨c, hc, B, hB⟩ := hg
      refine ⟨c, by convert hc using 1 <;> ring, B, ?_⟩
      obtain ⟨C, hC⟩ := isBigO_iff.mp hB
      let K := Real.exp (|Real.log ML| + |Real.log MR|)
      refine isBigO_iff.mpr ⟨K * C, ?_⟩
      rw [eventually_inf_principal] at hC ⊢
      filter_upwards [hC] with x hx hx'
      have hxI : x.re ∈ Ioo (1 / 2 : ℝ) (3 / 2 : ℝ) := hx'
      rw [norm_mul, mul_assoc]
      exact (mul_le_mul_of_nonneg_right (hwB x hxI.1.le hxI.2.le) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hx hx') (Real.exp_pos _).le)
    have hn : ‖w z * f z‖ ≤ 1 := by
      apply PhragmenLindelof.vertical_strip (hwD.diffContOnCl.smul hf) hgrowth _ _ hz₁ hz₂
      · intro x hx
        apply (hratio x).2
        norm_num [A, hx, Real.exp_log hML]
        exact hl x hx
      · intro x hx
        apply (hratio x).2
        norm_num [A, hx, Real.exp_log hMR]
        exact hr x hx
    have h := (hratio z).1 hn
    simpa [A, Real.rpow_def_of_pos hML, Real.rpow_def_of_pos hMR, ← Real.exp_add,
      mul_comm (Real.log ML), mul_comm (Real.log MR)] using h
  refine ⟨strip, ?_, ?_⟩
  · intro f N k hN hf hg hl hr
    have hN0 : 0 < N := by linarith
    have hp : 0 < Real.log N ^ k := pow_pos (Real.log_pos hN) _
    have h := strip f (Real.sqrt N * Real.log N ^ k) (Real.log N ^ k)
      (mul_pos (Real.sqrt_pos.2 hN0) hp) hp hf hg hl hr 1
      (by norm_num) (by norm_num)
    norm_num [Complex.one_re] at h
    convert h using 1
    rw [Real.mul_rpow (Real.sqrt_nonneg _) hp.le, mul_assoc, ← Real.rpow_add hp]
    norm_num
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]
    norm_num
  · intro f N B m hN hf hb
    have hp := Real.log_pos hN
    have hr : 0 < 1 / Real.log N := one_div_pos.2 hp
    have h : ‖iteratedDeriv m f 1‖ ≤ (m.factorial : ℝ) * B / (1 / Real.log N) ^ m := by
      exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr hf hb
    simpa [one_div, inv_pow, div_inv_eq_mul] using h
