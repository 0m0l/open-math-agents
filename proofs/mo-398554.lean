import OMAStatements.S_mo_398554

open OMA.S_mo_398554
open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace OMA.P_mo_398554

abbrev G := ℂ ≃ₐ[ℝ] ℂ
noncomputable abbrev X := Spec (CommRingCat.of ℝ)
noncomputable abbrev P := Spec (CommRingCat.of ℂ)
noncomputable abbrev π : P ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
noncomputable def act (g : G) : P ⟶ P := Spec.map (CommRingCat.ofHom g.toRingHom)

lemma casesG (g : G) : g = 1 ∨ g = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj g.toAlgHom with h | h
  · left
    ext z
    exact congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f z) h
  · right
    ext z
    exact congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f z) h

lemma conj_ne : Complex.conjAe ≠ (1 : G) := by
  intro h
  have hh := congrArg (fun f : G => (f Complex.I).im) h
  simp [Complex.conjAe_coe] at hh
  norm_num at hh

lemma act_one : act 1 = 𝟙 P := by
  unfold act
  rw [← Spec.map_id]
  rfl

lemma act_mul (g h : G) : act (g * h) = act g ≫ act h := by
  rw [act, act, act, ← Spec.map_comp]
  rfl

lemma act_comp (g : G) : act g ≫ π = π := by
  unfold act π
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact g.commutes r

noncomputable def F : ℂ ⊗[ℝ] ℂ →ₐ[ℂ] (G → ℂ) :=
  AlgHom.pi fun g : G => AlgHom.liftEquiv ℝ ℂ ℂ ℂ g.toAlgHom

lemma F_tmul (x y : ℂ) (g : G) : F (x ⊗ₜ[ℝ] y) g = x * g y := by
  rfl

lemma F_surj : Function.Surjective F := by
  intro f
  let a := (f 1 + f Complex.conjAe) / 2
  let b := (f 1 - f Complex.conjAe) / (2 * Complex.I)
  refine ⟨a ⊗ₜ[ℝ] (1 : ℂ) + b ⊗ₜ[ℝ] Complex.I, ?_⟩
  funext g
  rw [map_add, Pi.add_apply, F_tmul, F_tmul]
  rcases casesG g with rfl | rfl
  · simp [a, b]
    field_simp [Complex.I_ne_zero]
    <;> ring
  · simp [a, b, Complex.conjAe_coe]
    field_simp [Complex.I_ne_zero]
    <;> ring

lemma F_bij : Function.Bijective F := by
  classical
  letI := Fintype.ofFinite G
  have hc : Fintype.card G = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_eq_two_iff]
    refine ⟨Complex.conjAe, 1, conj_ne, ?_⟩
    ext g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact (casesG g).symm
  have hd : Module.finrank ℂ (ℂ ⊗[ℝ] ℂ) = Module.finrank ℂ (G → ℂ) := by
    rw [Module.finrank_baseChange, Complex.finrank_real_complex, Module.finrank_pi, hc]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr
    (show Function.Surjective F.toLinearMap from F_surj), F_surj⟩

noncomputable def forward : (∐ fun _ : G => P) ⟶ pullback π π :=
  Sigma.desc fun g => pullback.lift (𝟙 P) (act g) (by rw [Category.id_comp, act_comp])

lemma forward_iso : IsIso forward := by
  let e := AlgEquiv.ofBijective F F_bij
  have he : IsIso (CommRingCat.ofHom F.toRingHom) := by
    exact (ConcreteCategory.isIso_iff_bijective _).mpr F_bij
  letI := he
  have h : forward = sigmaSpec (fun _ : G => CommRingCat.of ℂ) ≫
      Spec.map (CommRingCat.ofHom F.toRingHom) ≫ (pullbackSpecIso ℝ ℂ ℂ).inv := by
    apply Sigma.hom_ext
    intro g
    apply pullback.hom_ext
    · simp only [forward, Sigma.ι_desc_assoc, pullback.lift_fst, Category.assoc,
        ι_sigmaSpec_assoc, pullbackSpecIso_inv_fst]
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
      apply congrArg Spec.map
      ext z
      change z = F (z ⊗ₜ[ℝ] (1 : ℂ)) g
      rw [F_tmul, map_one, mul_one]
    · simp only [forward, Sigma.ι_desc_assoc, pullback.lift_snd, Category.assoc,
        ι_sigmaSpec_assoc, pullbackSpecIso_inv_snd, act]
      rw [← Spec.map_comp, ← Spec.map_comp]
      apply congrArg Spec.map
      ext z
      change g z = F ((1 : ℂ) ⊗ₜ[ℝ] z) g
      rw [F_tmul, one_mul]
  rw [h]
  have hs : IsIso (sigmaSpec (fun _ : G => CommRingCat.of ℂ)) := inferInstance
  have hm : IsIso (Spec.map (CommRingCat.ofHom F.toRingHom)) := inferInstance
  infer_instance

lemma trivial : TrivialOver π act act_comp π := by
  have := forward_iso
  let e := (asIso forward).trans (pullbackSymmetry π π)
  have h (g : G) : Sigma.ι (fun _ : G => P) g ≫ e.hom =
      pullback.lift (act g) (𝟙 P) (by rw [Category.id_comp, act_comp]) := by
    apply pullback.hom_ext <;> simp [e, forward, pullback.lift_fst, pullback.lift_snd]
  refine ⟨e.symm, ?_, ?_⟩
  · apply (cancel_epi e.hom).mp
    apply Sigma.hom_ext
    intro g
    simp [← Category.assoc, h, pullback.lift_snd]
  · intro g
    apply (cancel_epi e.hom).mp
    apply Sigma.hom_ext
    intro k
    have hh : Sigma.ι (fun _ : G => P) k ≫ e.hom ≫
        pullback.map π π π π (act g) (𝟙 P) (𝟙 X)
          (by rw [act_comp g, Category.comp_id]) (by simp) =
        Sigma.ι (fun _ : G => P) (k * g) ≫ e.hom := by
      rw [← Category.assoc, h, h]
      apply pullback.hom_ext <;> simp [act_mul, pullback.map, Category.assoc,
        pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc]
    have hh' := congrArg (fun q => q ≫ e.inv) hh
    simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id, Category.comp_id, Sigma.ι_desc] at hh' ⊢
    exact hh' 

lemma etale : Etale π := by
  have : Algebra.Etale ℝ ℂ := ⟨Algebra.FormallyEtale.of_isSeparable ℝ ℂ,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  exact HasRingHomProperty.Spec_iff.mpr (by
    change (algebraMap ℝ ℂ).Etale
    rw [RingHom.etale_algebraMap]
    infer_instance)

lemma surj : Surjective π := by
  constructor
  intro x
  exact ⟨⟨⊥, inferInstance⟩, Subsingleton.elim _ _⟩

noncomputable def B : PrincipalBundle G X where
  P := P
  π := π
  flat := by have := etale; infer_instance
  surjective := surj
  act := act
  act_one := act_one
  act_mul := act_mul
  act_comp := act_comp
  free_transitive := forward_iso
  etale_locally_trivial := ⟨Unit, fun _ => P, fun _ => π, fun _ => etale,
    fun x => ⟨(), surj.surj x⟩, fun _ => trivial⟩

end OMA.P_mo_398554

open OMA.P_mo_398554 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_398554.main) := by
  intro hm
  obtain ⟨ι, U, u, hu, hc, ht⟩ := hm G X B
  let x : X := ⟨⊥, inferInstance⟩
  obtain ⟨i, y, hy⟩ := hc x
  have := hu i
  have : Surjective (u i) := ⟨fun z => ⟨y, Subsingleton.elim _ _⟩⟩
  have : IsIso (u i) := (isIso_iff_isOpenImmersion_and_surjective _).mpr
    ⟨inferInstance, inferInstance⟩
  obtain ⟨e, -, -⟩ := ht i
  let f := e.inv ≫ pullback.fst B.π (u i)
  have : IsIso f := by dsimp [f]; infer_instance
  have hi : Function.Injective f := ConcreteCategory.bijective_of_isIso f.base |>.1
  have : Subsingleton B.P := by change Subsingleton P; infer_instance
  have hh : Sigma.ι (fun _ : G => U i) 1 y =
      Sigma.ι (fun _ : G => U i) Complex.conjAe y :=
    hi (Subsingleton.elim _ _)
  rw [← sigmaMk_mk, ← sigmaMk_mk] at hh
  exact conj_ne (congrArg Sigma.fst ((sigmaMk _).injective hh)).symm
