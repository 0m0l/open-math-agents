import OMAStatements.S_mo_347975
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347975.main := by
  intro V J E _ _ _ _ _ q hq onto _ _ _ r hr f hf det_tensor b
  obtain ⟨v0, hv0⟩ := onto b
  obtain ⟨e, hx, heq⟩ := hq v0
  have hqc : Continuous q := hq.continuous
  let σ : J → J := fun j => q (((r : ℂ))⁻¹ • e.symm j)
  have hσc : ContinuousOn σ e.target :=
    hqc.comp_continuousOn ((continuousOn_const.smul e.continuousOn_symm))
  have hσ : ∀ j ∈ e.target, r • σ j = j := by
    intro j hj
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    show r • q (((r : ℂ))⁻¹ • e.symm j) = j
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hr', one_smul]
    have : q (e.symm j) = e (e.symm j) := by rw [heq]
    rw [this, e.right_inv hj]
  have hb : b ∈ e.target := by
    rw [← hv0]
    have : q v0 = e v0 := by rw [heq]
    rw [this]; exact e.map_source hx
  refine ⟨e.target, e.open_target, hb, ?_⟩
  have hfx : ∀ x : f ⁻¹' e.target, f ((-σ (f x)) +ᵥ (x : E)) = 0 := by
    intro x
    rw [det_tensor, smul_neg, hσ _ x.2, neg_add_cancel]
  have hfi : ∀ (u : e.target) (e' : {e : E // f e = 0}), f (σ u +ᵥ (e' : E)) = u := by
    intro u e'
    rw [det_tensor, hσ _ u.2, e'.2, add_zero]
  let t : (f ⁻¹' e.target) ≃ (e.target × {e : E // f e = 0}) :=
    { toFun := fun x => (⟨f x, x.2⟩, ⟨(-σ (f x)) +ᵥ (x : E), hfx x⟩)
      invFun := fun p => ⟨σ p.1 +ᵥ (p.2 : E), by
        show f (σ p.1 +ᵥ (p.2 : E)) ∈ e.target
        rw [hfi]; exact p.1.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        simp
      right_inv := by
        rintro ⟨u, e'⟩
        have h1 := hfi u e'
        ext
        · simp [h1]
        · simp [h1] }
  have hσf : Continuous fun x : f ⁻¹' e.target => σ (f x) :=
    hσc.comp_continuous (hf.comp continuous_subtype_val) (fun x => x.2)
  refine ⟨{ toEquiv := t, continuous_toFun := ?_, continuous_invFun := ?_ }, fun x => rfl⟩
  · show Continuous fun x : f ⁻¹' e.target =>
      ((⟨f x, x.2⟩ : e.target), (⟨(-σ (f x)) +ᵥ (x : E), hfx x⟩ : {e : E // f e = 0}))
    refine Continuous.prodMk ?_ ?_
    · exact (hf.comp continuous_subtype_val).subtype_mk _
    · exact (hσf.neg.vadd continuous_subtype_val).subtype_mk _
  · show Continuous fun p : e.target × {e : E // f e = 0} =>
      (⟨σ p.1 +ᵥ (p.2 : E), _⟩ : f ⁻¹' e.target)
    refine Continuous.subtype_mk ?_ _
    refine Continuous.vadd ?_ (continuous_subtype_val.comp continuous_snd)
    exact hσc.comp_continuous (continuous_subtype_val.comp continuous_fst) (fun p => p.1.2)
