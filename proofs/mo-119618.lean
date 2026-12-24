import OMAStatements.S_mo_119618

namespace OMA.Mo119618Proof

private def DiscCircle : Type := Circle

private noncomputable instance : Group DiscCircle := inferInstanceAs (Group Circle)

private instance : TopologicalSpace DiscCircle := ⊥

private instance : DiscreteTopology DiscCircle := ⟨rfl⟩

private lemma circle_exp_add (x y : ℝ) :
    Circle.exp (x + y) = Circle.exp x * Circle.exp y := by
  apply Subtype.ext
  change Complex.exp (((x + y : ℝ) : ℂ) * Complex.I) =
    Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((y : ℂ) * Complex.I)
  push_cast
  rw [add_mul, Complex.exp_add]

private lemma circle_exp_zero : Circle.exp 0 = 1 := by
  apply Subtype.ext
  change Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1
  simp

private lemma circle_exp_pi : Circle.exp Real.pi = -1 := by
  apply Subtype.ext
  change Complex.exp ((Real.pi : ℂ) * Complex.I) = -1
  exact Complex.exp_pi_mul_I

private lemma circle_exp_eq_one_iff (t : ℝ) :
    Circle.exp t = 1 ↔ ∃ k : ℤ, t = k * (2 * Real.pi) := by
  have hcoe : Circle.exp t = 1 ↔ Complex.exp ((t : ℂ) * Complex.I) = 1 :=
    Subtype.ext_iff
  rw [hcoe, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    apply Complex.ofReal_injective
    have hk' : (t : ℂ) * Complex.I = ((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by
      push_cast
      linear_combination hk
    exact mul_right_cancel₀ hI hk'
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

private lemma circle_exp_surj (z : Circle) : ∃ t : ℝ, Circle.exp t = z := by
  refine ⟨Complex.arg (z : ℂ), Subtype.ext ?_⟩
  change Complex.exp ((Complex.arg (z : ℂ) : ℂ) * Complex.I) = (z : ℂ)
  have hz := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  have hnorm : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  simpa [hnorm] using hz

private lemma continuous_circle_exp : Continuous Circle.exp :=
  Circle.exp.continuous

private lemma exists_qlinear_map :
    ∃ f : ℝ →ₗ[ℚ] ℝ, f (2 * Real.pi) = 0 ∧ f 1 = Real.pi := by
  let p : Submodule ℚ ℝ := Submodule.span ℚ {2 * Real.pi}
  have h1_not_mem : (1 : ℝ) ∉ p := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨q, hq⟩
    have hq_mul : (q : ℝ) * (2 * Real.pi) = 1 := by simpa [Rat.smul_def] using hq
    have hq_ne : q ≠ 0 := by
      intro h0
      rw [h0] at hq_mul
      simp at hq_mul
    have hpi : Real.pi = ((2 * q)⁻¹ : ℚ) := by
      push_cast
      have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq_ne
      field_simp [hqR]
      linarith
    exact irrational_pi.ne_rat (2 * q)⁻¹ hpi
  let v : ℝ ⧸ p := Submodule.Quotient.mk 1
  have hv : v ≠ 0 := by
    intro h0
    exact h1_not_mem ((Submodule.Quotient.mk_eq_zero p).mp h0)
  let S : Submodule ℚ (ℝ ⧸ p) := Submodule.span ℚ {v}
  obtain ⟨q, hq⟩ := S.exists_isCompl
  let e : ℚ ≃ₗ[ℚ] S := LinearEquiv.toSpanNonzeroSingleton ℚ (ℝ ⧸ p) v hv
  let proj : (ℝ ⧸ p) →ₗ[ℚ] S := S.linearProjOfIsCompl q hq
  let scale : ℚ →ₗ[ℚ] ℝ := LinearMap.toSpanSingleton ℚ ℝ Real.pi
  let f : ℝ →ₗ[ℚ] ℝ := scale.comp (e.symm.toLinearMap.comp (proj.comp p.mkQ))
  refine ⟨f, ?_, ?_⟩
  · have h2pi : p.mkQ (2 * Real.pi) = 0 :=
      (Submodule.Quotient.mk_eq_zero p).mpr (Submodule.subset_span rfl)
    simp [f, h2pi]
  · have h1mk : p.mkQ 1 = v := rfl
    have hvS : v ∈ S := Submodule.subset_span rfl
    have hproj : proj v = ⟨v, hvS⟩ := Submodule.linearProjOfIsCompl_apply_left hq ⟨v, hvS⟩
    have he : e.symm ⟨v, hvS⟩ = 1 := by
      rw [LinearEquiv.symm_apply_eq]
      apply Subtype.ext
      change v = (1 : ℚ) • v
      rw [one_smul]
    simp only [f, LinearMap.comp_apply, h1mk, hproj, LinearEquiv.coe_toLinearMap, he]
    simp [scale]

private lemma exists_discontinuous_circle_hom :
    ∃ ψ : Circle →* Circle, ¬ Continuous ψ := by
  obtain ⟨f, hf_pi, hf_one⟩ := exists_qlinear_map
  have hwell : ∀ t₁ t₂ : ℝ, Circle.exp t₁ = Circle.exp t₂ → f t₁ = f t₂ := by
    intro t₁ t₂ h
    have h1 : Circle.exp (t₁ - t₂) = 1 := by
      rw [sub_eq_add_neg, circle_exp_add]
      have hneg : Circle.exp (-t₂) = (Circle.exp t₂)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← circle_exp_add, neg_add_cancel, circle_exp_zero]
      rw [hneg, h, mul_inv_cancel]
    obtain ⟨k, hk⟩ := (circle_exp_eq_one_iff (t₁ - t₂)).mp h1
    have hsub : t₁ - t₂ = (k : ℚ) • (2 * Real.pi) := by
      rw [Rat.smul_def]
      push_cast
      exact hk
    have hf0 : f (t₁ - t₂) = 0 := by
      rw [hsub, f.map_smul, hf_pi, smul_zero]
    exact sub_eq_zero.mp (by simpa [map_sub] using hf0)
  let raw : Circle → Circle := fun z => Circle.exp (f (circle_exp_surj z).choose)
  have hraw_exp : ∀ t : ℝ, raw (Circle.exp t) = Circle.exp (f t) := by
    intro t
    dsimp [raw]
    congr 1
    exact hwell _ t (circle_exp_surj (Circle.exp t)).choose_spec
  let ψ : Circle →* Circle :=
    { toFun := raw
      map_one' := by
        rw [← circle_exp_zero, hraw_exp, f.map_zero, circle_exp_zero]
      map_mul' := by
        intro z₁ z₂
        obtain ⟨t₁, rfl⟩ := circle_exp_surj z₁
        obtain ⟨t₂, rfl⟩ := circle_exp_surj z₂
        rw [← circle_exp_add, hraw_exp, hraw_exp, hraw_exp, f.map_add, circle_exp_add] }
  refine ⟨ψ, ?_⟩
  intro hcont
  have hrat : ∀ q : ℚ, ψ (Circle.exp ((q : ℝ) * (2 * Real.pi))) = 1 := by
    intro q
    change raw (Circle.exp ((q : ℝ) * (2 * Real.pi))) = 1
    rw [hraw_exp]
    have hsmul : (q : ℝ) * (2 * Real.pi) = q • (2 * Real.pi) := by rw [Rat.smul_def]
    rw [hsmul, f.map_smul, hf_pi, smul_zero, circle_exp_zero]
  have hdense_rat : DenseRange (fun q : ℚ => (q : ℝ) * (2 * Real.pi)) := by
    have hsurj : Function.Surjective (fun x : ℝ => x * (2 * Real.pi)) :=
      (Homeomorph.mulRight₀ (2 * Real.pi) Real.two_pi_pos.ne').surjective
    exact hsurj.denseRange.comp Rat.denseRange_cast (continuous_id.mul continuous_const)
  have hdense_circle : DenseRange (fun q : ℚ => Circle.exp ((q : ℝ) * (2 * Real.pi))) :=
    Function.Surjective.denseRange circle_exp_surj |>.comp hdense_rat continuous_circle_exp
  have hconst_one : ∀ z : Circle, ψ z = 1 := by
    intro z
    have heq : (ψ : Circle → Circle) = fun _ => (1 : Circle) :=
      hdense_circle.equalizer hcont continuous_const (funext hrat)
    exact congr_fun heq z
  have hcontra := hconst_one (Circle.exp 1)
  have hval : ψ (Circle.exp 1) = -1 := by
    change raw (Circle.exp 1) = -1
    rw [hraw_exp, hf_one, circle_exp_pi]
  rw [hval] at hcontra
  have hne : (-1 : Circle) ≠ 1 := by
    intro h
    have hc := congr_arg (fun z : Circle => (z : ℂ)) h
    norm_num at hc
  exact hne hcontra

end OMA.Mo119618Proof

theorem OMA.solution : type_of% @OMA.S_mo_119618.main := by
  refine ⟨OMA.Mo119618Proof.DiscCircle, inferInstance, inferInstance, inferInstance, ?_⟩
  let ι : OMA.Mo119618Proof.DiscCircle → Circle := fun x => x
  let βι : StoneCech OMA.Mo119618Proof.DiscCircle → Circle :=
    stoneCechExtend (continuous_of_discreteTopology : Continuous ι)
  have hβι_cont : Continuous βι := continuous_stoneCechExtend _
  have hβι_unit : ∀ g : OMA.Mo119618Proof.DiscCircle, βι (stoneCechUnit g) = ι g :=
    fun g => congr_fun (stoneCechExtend_extends (continuous_of_discreteTopology : Continuous ι)) g
  have hβι_left : ∀ (g : OMA.Mo119618Proof.DiscCircle)
      (y : StoneCech OMA.Mo119618Proof.DiscCircle),
      βι (OMA.S_mo_119618.leftMul g y) = ι g * βι y := by
    intro g
    have hfun : (fun y => βι (OMA.S_mo_119618.leftMul g y)) = fun y => ι g * βι y := by
      refine denseRange_stoneCechUnit.equalizer
        (hβι_cont.comp (continuous_stoneCechExtend _))
        (continuous_const.mul hβι_cont) ?_
      funext h
      have hl : OMA.S_mo_119618.leftMul g (stoneCechUnit h) = stoneCechUnit (g * h) :=
        congr_fun (stoneCechExtend_extends (continuous_of_discreteTopology : Continuous _)) h
      change βι (OMA.S_mo_119618.leftMul g (stoneCechUnit h)) = ι g * βι (stoneCechUnit h)
      rw [hl, hβι_unit, hβι_unit]
      rfl
    exact congr_fun hfun
  have hβι_mul : ∀ x y : StoneCech OMA.Mo119618Proof.DiscCircle,
      βι (OMA.S_mo_119618.stoneCechMul x y) = βι x * βι y := by
    intro x y
    have hfun : (fun z => βι (OMA.S_mo_119618.stoneCechMul z y)) = fun z => βι z * βι y := by
      refine denseRange_stoneCechUnit.equalizer
        (hβι_cont.comp (continuous_stoneCechExtend _))
        (hβι_cont.mul continuous_const) ?_
      funext g
      have hm : OMA.S_mo_119618.stoneCechMul (stoneCechUnit g) y =
          OMA.S_mo_119618.leftMul g y :=
        congr_fun (stoneCechExtend_extends (continuous_of_discreteTopology : Continuous _)) g
      change βι (OMA.S_mo_119618.stoneCechMul (stoneCechUnit g) y) = βι (stoneCechUnit g) * βι y
      rw [hm, hβι_left, hβι_unit]
    exact congr_fun hfun x
  obtain ⟨ψ, hψ_ncont⟩ := OMA.Mo119618Proof.exists_discontinuous_circle_hom
  refine ⟨fun x => ψ (βι x), ?_, ?_⟩
  · intro x y
    dsimp only
    rw [hβι_mul, ψ.map_mul]
  · intro hcont
    apply hψ_ncont
    have hsurj : Function.Surjective βι := fun z => ⟨stoneCechUnit z, hβι_unit z⟩
    have hclosed : IsClosedMap βι := hβι_cont.isClosedMap
    rw [continuous_iff_isClosed]
    intro F hF
    have hpre : IsClosed ((fun x => ψ (βι x)) ⁻¹' F) := hF.preimage hcont
    have himg : βι '' ((fun x => ψ (βι x)) ⁻¹' F) = ψ ⁻¹' F :=
      Set.image_preimage_eq (ψ ⁻¹' F) hsurj
    rw [← himg]
    exact hclosed _ hpre
