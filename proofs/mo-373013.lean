import OMAStatements.S_mo_373013

open OMA.S_mo_373013
open CategoryTheory
open scoped TensorProduct

namespace OMA.P_mo_373013

section GaloisTensor

lemma surjective_of_dual_eq_zero {l V ι : Type*} [Field l] [AddCommGroup V] [Module l V]
    [Fintype ι] (f : V →ₗ[l] (ι → l))
    (h : ∀ c : ι → l, (∀ x : V, ∑ i : ι, c i * f x i = 0) → c = 0) :
    Function.Surjective f := by
  letI : DecidableEq ι := Classical.decEq ι
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have hdual : (LinearMap.range f).dualAnnihilator = ⊥ := by
    rw [eq_bot_iff]
    intro φ hφ
    rw [Submodule.mem_bot]
    have hc : (fun i => φ (Pi.single i (1 : l) : ι → l)) = 0 := by
      apply h
      intro x
      have hx : φ (f x) = 0 := (Submodule.mem_dualAnnihilator φ).mp hφ (f x) ⟨x, rfl⟩
      have hfx : f x = ∑ i : ι, f x i • (Pi.single i (1 : l) : ι → l) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hfx, map_sum] at hx
      simpa [map_smul, smul_eq_mul, mul_comm] using hx
    apply LinearMap.ext
    intro v
    have hv : v = ∑ i : ι, v i • (Pi.single i (1 : l) : ι → l) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp [map_smul, congrFun hc]
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range f)
  rw [hdual, finrank_bot, add_zero] at hsum
  exact hsum

lemma galoisMapTwo_apply_tmul (k l : Type*) [Field k] [Field l] [Algebra k l]
    (a b : l) (σ : l ≃ₐ[k] l) :
    galoisMapTwo k l (a ⊗ₜ[k] b) σ = a * σ b := rfl

lemma galoisMapThree_apply_tmul (k l : Type*) [Field k] [Field l] [Algebra k l]
    (a b c : l) (σ τ : l ≃ₐ[k] l) :
    galoisMapThree k l ((a ⊗ₜ[k] b) ⊗ₜ[k] c) (σ, τ) = a * σ b * (σ * τ) c := rfl

lemma galoisMapTwo_bijective (k l : Type) [Field k] [Field l] [Algebra k l]
    [FiniteDimensional k l] [IsGalois k l] :
    Function.Bijective (galoisMapTwo k l) := by
  have hcard : Nat.card (l ≃ₐ[k] l) = Module.finrank k l := IsGalois.card_aut_eq_finrank k l
  have hfin : Finite (l ≃ₐ[k] l) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Module.finrank_pos.ne')
  letI : Fintype (l ≃ₐ[k] l) := Fintype.ofFinite (l ≃ₐ[k] l)
  have hdim : Module.finrank l (TensorProduct k l l) = Module.finrank l ((l ≃ₐ[k] l) → l) := by
    rw [Module.finrank_baseChange, Module.finrank_pi, Fintype.card_eq_nat_card, hcard]
  have hsurj : Function.Surjective (galoisMapTwo k l).toLinearMap := by
    apply surjective_of_dual_eq_zero
    intro c hc
    have hli : LinearIndependent l (fun σ : l ≃ₐ[k] l => (σ : l →ₐ[k] l).toLinearMap) :=
      (linearIndependent_algHom_toLinearMap k l l).comp
        (fun σ : l ≃ₐ[k] l => (σ : l →ₐ[k] l)) AlgEquiv.coe_toAlgHom_injective
    have hzero : ∑ σ : l ≃ₐ[k] l, c σ • (σ : l →ₐ[k] l).toLinearMap = 0 := by
      ext b
      have hb := hc (1 ⊗ₜ[k] b)
      simpa [LinearMap.sum_apply, galoisMapTwo_apply_tmul] using hb
    ext σ
    exact Fintype.linearIndependent_iff.mp hli c hzero σ
  haveI : FiniteDimensional l (TensorProduct k l l) :=
    FiniteDimensional.of_finrank_pos (by rw [hdim]; exact Module.finrank_pos)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩

lemma galoisMapThree_bijective (k l : Type) [Field k] [Field l] [Algebra k l]
    [FiniteDimensional k l] [IsGalois k l] :
    Function.Bijective (galoisMapThree k l) := by
  have hcard : Nat.card (l ≃ₐ[k] l) = Module.finrank k l := IsGalois.card_aut_eq_finrank k l
  have hfin : Finite (l ≃ₐ[k] l) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Module.finrank_pos.ne')
  letI : Fintype (l ≃ₐ[k] l) := Fintype.ofFinite (l ≃ₐ[k] l)
  have hdim : Module.finrank l (TensorProduct k (TensorProduct k l l) l) =
      Module.finrank l ((l ≃ₐ[k] l) × (l ≃ₐ[k] l) → l) := by
    rw [Module.finrank_tensorProduct, Module.finrank_baseChange, Module.finrank_pi,
      Fintype.card_prod, Fintype.card_eq_nat_card, hcard]
  have hsurj : Function.Surjective (galoisMapThree k l).toLinearMap := by
    apply surjective_of_dual_eq_zero
    intro c hc
    have hli : LinearIndependent l (fun σ : l ≃ₐ[k] l => (σ : l →ₐ[k] l).toLinearMap) :=
      (linearIndependent_algHom_toLinearMap k l l).comp
        (fun σ : l ≃ₐ[k] l => (σ : l →ₐ[k] l)) AlgEquiv.coe_toAlgHom_injective
    have hmid : ∀ (σ : l ≃ₐ[k] l) (c₀ : l), ∑ τ : l ≃ₐ[k] l, c (σ, τ) * (σ * τ) c₀ = 0 := by
      intro σ c₀
      have hzero : ∑ σ' : l ≃ₐ[k] l,
          (∑ τ : l ≃ₐ[k] l, c (σ', τ) * (σ' * τ) c₀) • (σ' : l →ₐ[k] l).toLinearMap = 0 := by
        ext b
        have hb := hc ((1 ⊗ₜ[k] b) ⊗ₜ[k] c₀)
        rw [Fintype.sum_prod_type] at hb
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, AlgHom.toLinearMap_apply,
          AlgEquiv.coe_algHom, LinearMap.zero_apply]
        have hrew : ∀ σ' : l ≃ₐ[k] l,
            (∑ τ : l ≃ₐ[k] l, c (σ', τ) * (σ' * τ) c₀) * σ' b =
              ∑ τ : l ≃ₐ[k] l, c (σ', τ) * (galoisMapThree k l ((1 ⊗ₜ[k] b) ⊗ₜ[k] c₀) (σ', τ)) := by
          intro σ'
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun τ _ => ?_
          simp only [galoisMapThree_apply_tmul, one_mul]
          ring
        simp_rw [hrew]
        exact hb
      exact Fintype.linearIndependent_iff.mp hli _ hzero σ
    ext ⟨σ, τ⟩
    have hli2 : LinearIndependent l (fun τ' : l ≃ₐ[k] l => ((σ * τ' : l ≃ₐ[k] l) : l →ₐ[k] l).toLinearMap) :=
      hli.comp (fun τ' => σ * τ') (mul_right_injective σ)
    have hzero2 : ∑ τ' : l ≃ₐ[k] l, c (σ, τ') • ((σ * τ' : l ≃ₐ[k] l) : l →ₐ[k] l).toLinearMap = 0 := by
      ext c₀
      simpa [LinearMap.sum_apply] using hmid σ c₀
    exact Fintype.linearIndependent_iff.mp hli2 (fun τ' => c (σ, τ')) hzero2 τ
  haveI : FiniteDimensional l (TensorProduct k (TensorProduct k l l) l) :=
    FiniteDimensional.of_finrank_pos (by rw [hdim]; exact Module.finrank_pos)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩

lemma galoisMap_face_equations (k l : Type) [Field k] [Field l] [Algebra k l] :
    ((galoisMapTwo k l).restrictScalars k).comp (cech0 k l) = galoisFace0 k l ∧
    ((galoisMapTwo k l).restrictScalars k).comp (cech1 k l) = galoisFace1 k l ∧
    ((galoisMapThree k l).restrictScalars k).comp (cechThree0 k l) =
      (galoisFaceThree0 k l).comp ((galoisMapTwo k l).restrictScalars k) ∧
    ((galoisMapThree k l).restrictScalars k).comp (cechThree1 k l) =
      (galoisFaceThree1 k l).comp ((galoisMapTwo k l).restrictScalars k) ∧
    ((galoisMapThree k l).restrictScalars k).comp (cechThree2 k l) =
      (galoisFaceThree2 k l).comp ((galoisMapTwo k l).restrictScalars k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x σ
    change galoisMapTwo k l (1 ⊗ₜ[k] x) σ = σ x
    simp [galoisMapTwo_apply_tmul]
  · ext x σ
    change galoisMapTwo k l (x ⊗ₜ[k] 1) σ = x
    simp [galoisMapTwo_apply_tmul]
  · apply Algebra.TensorProduct.ext'
    intro a b
    ext ⟨σ, τ⟩
    simp [cechThree0, galoisFaceThree0, galoisMapThree_apply_tmul, galoisMapTwo_apply_tmul,
      map_mul, AlgEquiv.mul_apply]
  · apply Algebra.TensorProduct.ext'
    intro a b
    ext ⟨σ, τ⟩
    change galoisMapThree k l (cechThree1 k l (a ⊗ₜ[k] b)) (σ, τ) =
      galoisMapTwo k l (a ⊗ₜ[k] b) (σ * τ)
    simp [cechThree1, galoisMapThree_apply_tmul, galoisMapTwo_apply_tmul]
  · apply Algebra.TensorProduct.ext'
    intro a b
    ext ⟨σ, τ⟩
    change galoisMapThree k l ((a ⊗ₜ[k] b) ⊗ₜ[k] 1) (σ, τ) =
      galoisMapTwo k l (a ⊗ₜ[k] b) σ
    simp [galoisMapThree_apply_tmul, galoisMapTwo_apply_tmul]

end GaloisTensor

section TwoLimit

def pseudoConeEquivInverse {C₀ C₁ C₂ : Type} [Category C₀] [Category C₁] [Category C₂]
    (D : CechDiagram C₀ C₁ C₂) (T : Type) [Category T] :
    PseudoConeObj D T ⥤ (T ⥤ CechObj D) where
  obj P :=
    { obj := fun t => ⟨P.functor.obj t, P.natIso.app t, P.cocycle t⟩
      map := fun u => ⟨P.functor.map u, (P.natIso.hom.naturality u).symm⟩
      map_id := fun t => by
        change CechHom.mk _ _ = CechHom.mk _ _
        congr 1
        exact P.functor.map_id t
      map_comp := fun f g => by
        change CechHom.mk _ _ = CechHom.mk _ _
        congr 1
        exact P.functor.map_comp f g }
  map α :=
    { app := fun t => ⟨α.natTrans.app t, α.comm t⟩
      naturality := fun _ _ u => by
        change CechHom.mk _ _ = CechHom.mk _ _
        congr 1
        exact α.natTrans.naturality u }
  map_id P := by
    ext t
    rfl
  map_comp α β := by
    ext t
    rfl

lemma pseudoConeEquivFunctor_isEquivalence (C₀ C₁ C₂ : Type)
    [Category C₀] [Category C₁] [Category C₂]
    (D : CechDiagram C₀ C₁ C₂) (T : Type) [Category T] :
    (pseudoConeEquivFunctor D T).IsEquivalence := by
  refine Functor.IsEquivalence.mk' (pseudoConeEquivInverse D T) ?_ ?_
  · refine NatIso.ofComponents (fun F => NatIso.ofComponents (fun t => Iso.refl _) ?_) ?_
    · intro X Y f
      simp [pseudoConeEquivFunctor, pseudoConeEquivInverse]
      rfl
    · intro F G η
      ext t
      simp [pseudoConeEquivFunctor, pseudoConeEquivInverse]
      rfl
  · refine NatIso.ofComponents (fun P => ?_) ?_
    · exact
        { hom := ⟨𝟙 P.functor, fun t => by simp [pseudoConeEquivFunctor, pseudoConeEquivInverse]⟩
          inv := ⟨𝟙 P.functor, fun t => by simp [pseudoConeEquivFunctor, pseudoConeEquivInverse]⟩
          hom_inv_id := by change PseudoConeHom.mk _ _ = PseudoConeHom.mk _ _; congr 1; exact Category.id_comp _
          inv_hom_id := by change PseudoConeHom.mk _ _ = PseudoConeHom.mk _ _; congr 1; exact Category.id_comp _ }
    · intro P Q α
      change PseudoConeHom.mk _ _ = PseudoConeHom.mk _ _
      congr 1
      ext t
      simp [pseudoConeEquivFunctor, pseudoConeEquivInverse]

def cechGaloisToHfp {G C : Type} [Group G] [Category C] (A : StrictCatAction G C) :
    CechObj (galoisCechDiagram A) ⥤ HfpObj A where
  obj X :=
    { obj := X.obj
      iso := fun g =>
        { hom := X.iso.hom g
          inv := X.iso.inv g
          hom_inv_id := congrFun X.iso.hom_inv_id g
          inv_hom_id := congrFun X.iso.inv_hom_id g }
      cocycle := fun g h => by
        let f : ∀ x : G, (A.act x).obj X.obj ⟶ X.obj := fun x => X.iso.hom x
        have hcoc : (eqToIso (A.act_mul g h).symm).hom.app X.obj ≫ f (g * h) =
            (A.act g).map (f h) ≫ f g := by
          have h := congrFun X.cocycle (g, h)
          dsimp [galoisCechDiagram] at h
          simp only [Category.comp_id, Category.id_comp] at h
          exact h
        have hcancel : (eqToIso (A.act_mul g h)).hom.app X.obj ≫
            (eqToIso (A.act_mul g h).symm).hom.app X.obj = 𝟙 _ := by
          have h1 := congrArg (fun α => α.app X.obj)
            ((eqToIso (A.act_mul g h)).hom_inv_id)
          simpa using h1
        change f (g * h) = (eqToIso (A.act_mul g h)).hom.app X.obj ≫ (A.act g).map (f h) ≫ f g
        rw [← hcoc, ← Category.assoc, hcancel, Category.id_comp] }
  map f := ⟨f.hom, fun g => congrFun f.comm g⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def hfpToCechGalois {G C : Type} [Group G] [Category C] (A : StrictCatAction G C) :
    HfpObj A ⥤ CechObj (galoisCechDiagram A) where
  obj X :=
    { obj := X.obj
      iso := Pi.isoMk X.iso
      cocycle := by
        funext ⟨g, h⟩
        dsimp [galoisCechDiagram]
        simp only [Category.comp_id, Category.id_comp]
        change (eqToIso (A.act_mul g h).symm).hom.app X.obj ≫ (X.iso (g * h)).hom =
          (A.act g).map (X.iso h).hom ≫ (X.iso g).hom
        rw [X.cocycle g h]
        have hcancel : (eqToIso (A.act_mul g h).symm).hom.app X.obj ≫
            (eqToIso (A.act_mul g h)).hom.app X.obj = 𝟙 _ := by
          have h1 := congrArg (fun α => α.app X.obj)
            ((eqToIso (A.act_mul g h)).inv_hom_id)
          simpa using h1
        rw [← Category.assoc, hcancel, Category.id_comp] }
  map f := ⟨f.hom, funext f.comm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma cechGalois_equiv_hfp (G C : Type) [Group G] [Category C] (A : StrictCatAction G C) :
    Nonempty (CechObj (galoisCechDiagram A) ≌ HfpObj A) := by
  let unitIso : 𝟭 (CechObj (galoisCechDiagram A)) ≅ cechGaloisToHfp A ⋙ hfpToCechGalois A :=
    NatIso.ofComponents
      (fun X =>
        { hom := ⟨𝟙 X.obj, funext fun g => by
            let f : (A.act g).obj X.obj ⟶ X.obj := X.iso.hom g
            change f ≫ 𝟙 X.obj = (A.act g).map (𝟙 X.obj) ≫ f
            simp⟩
          inv := ⟨𝟙 X.obj, funext fun g => by
            let f : (A.act g).obj X.obj ⟶ X.obj := X.iso.hom g
            change f ≫ 𝟙 X.obj = (A.act g).map (𝟙 X.obj) ≫ f
            simp⟩
          hom_inv_id := by change CechHom.mk _ _ = CechHom.mk _ _; congr 1; exact Category.id_comp _
          inv_hom_id := by change CechHom.mk _ _ = CechHom.mk _ _; congr 1; exact Category.id_comp _ })
      (fun {X Y} f => by
        change CechHom.mk _ _ = CechHom.mk _ _
        congr 1
        simp [cechGaloisToHfp, hfpToCechGalois])
  let counitIso : hfpToCechGalois A ⋙ cechGaloisToHfp A ≅ 𝟭 (HfpObj A) :=
    NatIso.ofComponents
      (fun X =>
        { hom := ⟨𝟙 X.obj, fun g => by
            change (X.iso g).hom ≫ 𝟙 X.obj = (A.act g).map (𝟙 X.obj) ≫ (X.iso g).hom; simp⟩
          inv := ⟨𝟙 X.obj, fun g => by
            change (X.iso g).hom ≫ 𝟙 X.obj = (A.act g).map (𝟙 X.obj) ≫ (X.iso g).hom; simp⟩
          hom_inv_id := by change HfpHom.mk _ _ = HfpHom.mk _ _; congr 1; exact Category.id_comp _
          inv_hom_id := by change HfpHom.mk _ _ = HfpHom.mk _ _; congr 1; exact Category.id_comp _ })
      (fun {X Y} f => by
        change HfpHom.mk _ _ = HfpHom.mk _ _
        congr 1
        simp [cechGaloisToHfp, hfpToCechGalois])
  exact ⟨CategoryTheory.Equivalence.mk (cechGaloisToHfp A) (hfpToCechGalois A) unitIso counitIso⟩

end TwoLimit

section Counterexamples

lemma galComplex_eq_one_or_conjAe (σ : ℂ ≃ₐ[ℝ] ℂ) :
    σ = 1 ∨ σ = Complex.conjAe := by
  have hsq : σ Complex.I * σ Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  have hfac : (σ Complex.I - Complex.I) * (σ Complex.I + Complex.I) = 0 := by
    ring_nf
    rw [Complex.I_sq]
    have : σ Complex.I ^ 2 = -1 := by rw [sq]; exact hsq
    rw [this]
    ring
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left
    have hI : σ Complex.I = Complex.I := sub_eq_zero.mp h1
    ext z
    rw [← Complex.re_add_im z, map_add, map_mul, hI]
    have hr : σ (z.re : ℂ) = (z.re : ℂ) := σ.commutes z.re
    have hi : σ (z.im : ℂ) = (z.im : ℂ) := σ.commutes z.im
    rw [hr, hi]
    rfl
  · right
    have hI : σ Complex.I = -Complex.I := eq_neg_of_add_eq_zero_left h2
    ext z
    rw [← Complex.re_add_im z, map_add, map_mul, hI]
    simp only [Complex.conjAe_coe, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hr := σ.commutes z.re
    have hi := σ.commutes z.im
    change σ (algebraMap ℝ ℂ z.re) + σ (algebraMap ℝ ℂ z.im) * (-Complex.I) = _
    rw [hr, hi]
    rfl

lemma complex_eq_ofReal_of_conj_eq {z : ℂ} (h : starRingEnd ℂ z = z) :
    z = (z.re : ℂ) := by
  apply Complex.ext
  · simp
  · have him := congrArg Complex.im h
    simp at him ⊢
    linarith

lemma bmu2Pullback_isEquivalence : bmu2Pullback.IsEquivalence := by
  have hfaith : bmu2Pullback.Faithful := by
    refine ⟨fun {r s} {a b} hab => ?_⟩
    have hval : ((a.val : ℝ) : ℂ) = ((b.val : ℝ) : ℂ) :=
      congrArg (fun f => (f.hom.val : ℂ)) hab
    change BMu2Hom.mk _ _ = BMu2Hom.mk _ _
    congr 1
    apply Units.ext
    exact Complex.ofReal_injective hval
  have hfull : bmu2Pullback.Full := by
    refine ⟨fun {r s} f => ?_⟩
    have hconj : starRingEnd ℂ (f.hom.val : ℂ) = (f.hom.val : ℂ) := by
      have hcomm := congrArg (fun g => (g.val : ℂ)) (f.comm Complex.conjAe)
      change (f.hom.val : ℂ) * 1 = 1 * Complex.conjAe (f.hom.val : ℂ) at hcomm
      simpa [Complex.conjAe_coe] using hcomm.symm
    have hreal : (f.hom.val : ℂ) = ((f.hom.val : ℂ).re : ℂ) :=
      complex_eq_ofReal_of_conj_eq hconj
    have hne : (f.hom.val : ℂ).re ≠ 0 := by
      intro h0
      rw [h0, Complex.ofReal_zero] at hreal
      exact f.hom.val.ne_zero hreal
    let u : ℝˣ := Units.mk0 (f.hom.val : ℂ).re hne
    have hsq : u ^ 2 * r.val = s.val := by
      apply Units.ext
      apply Complex.ofReal_injective
      have hfsq := congrArg Units.val f.hom.sq_mul
      change (f.hom.val : ℂ) ^ 2 * (r.val : ℝ) = (s.val : ℝ) at hfsq
      rw [hreal] at hfsq
      simpa [u] using hfsq
    refine ⟨⟨u, hsq⟩, ?_⟩
    change HfpHom.mk _ _ = HfpHom.mk _ _
    congr 1
    change BMu2Hom.mk _ _ = BMu2Hom.mk _ _
    congr 1
    apply Units.ext
    exact hreal.symm
  have hess : bmu2Pullback.EssSurj := by
    refine ⟨fun X => ?_⟩
    have hcomp : ∀ {u v w : BMu2 ℂ} (a : u ⟶ v) (b : v ⟶ w), (a ≫ b).val = b.val * a.val :=
      fun _ _ => rfl
    have hnat : ∀ {F G : BMu2 ℂ ⥤ BMu2 ℂ} (h : F = G) (x : BMu2 ℂ),
        ((eqToIso h).hom.app x).val = 1 := fun h _ => by subst h; rfl
    have hcoc : ∀ σ τ : ℂ ≃ₐ[ℝ] ℂ,
        ((X.iso (σ * τ)).hom.val : ℂ) =
          ((X.iso σ).hom.val : ℂ) * σ ((X.iso τ).hom.val : ℂ) := by
      intro σ τ
      have h := congrArg (fun f => (f.val : ℂ)) (X.cocycle σ τ)
      simp only [hcomp, Units.val_mul] at h
      rw [hnat] at h
      simpa [bmu2Action, bmu2Map] using h
    have ha1 : ((X.iso 1).hom.val : ℂ) = 1 := by
      have h := hcoc 1 1
      simp only [mul_one, AlgEquiv.one_apply] at h
      exact mul_left_cancel₀ (X.iso 1).hom.val.ne_zero (by rw [mul_one]; exact h.symm)
    let a : ℂ := ((X.iso Complex.conjAe).hom.val : ℂ)
    have hnorm : a * starRingEnd ℂ a = 1 := by
      have h := hcoc Complex.conjAe Complex.conjAe
      have hsq1 : Complex.conjAe * Complex.conjAe = 1 := by
        ext z
        simp [AlgEquiv.mul_apply, Complex.conjAe_coe]
      rw [hsq1, ha1] at h
      simpa [a, Complex.conjAe_coe] using h.symm
    have hc_exists : ∃ c : ℂ, c ≠ 0 ∧ a * starRingEnd ℂ c = c := by
      by_cases ha : a = -1
      · refine ⟨Complex.I, Complex.I_ne_zero, ?_⟩
        rw [ha, Complex.conj_I]
        ring
      · refine ⟨1 + a, ?_, ?_⟩
        · intro h0
          apply ha
          linear_combination h0
        · rw [map_add, map_one, mul_add, mul_one, hnorm, add_comm]
    rcases hc_exists with ⟨c, hc0, hca⟩
    let cu : ℂˣ := Units.mk0 c hc0
    let w : ℂ := (X.obj.val : ℂ) / c ^ 2
    have hw_ne : w ≠ 0 := div_ne_zero X.obj.val.ne_zero (pow_ne_zero 2 hc0)
    have hconj_u : a ^ 2 * starRingEnd ℂ (X.obj.val : ℂ) = (X.obj.val : ℂ) := by
      have h := congrArg Units.val (X.iso Complex.conjAe).hom.sq_mul
      simpa [a, bmu2Action, bmu2Map, Complex.conjAe_coe] using h
    have hw_conj : starRingEnd ℂ w = w := by
      dsimp only [w]
      rw [map_div₀, map_pow]
      have hden : starRingEnd ℂ c ^ 2 ≠ 0 := pow_ne_zero 2 (by simp [hc0])
      rw [div_eq_div_iff hden (pow_ne_zero 2 hc0)]
      have hcsq : c ^ 2 = a ^ 2 * starRingEnd ℂ c ^ 2 := by
        calc c ^ 2 = (a * starRingEnd ℂ c) ^ 2 := by rw [hca]
          _ = a ^ 2 * starRingEnd ℂ c ^ 2 := mul_pow _ _ _
      rw [hcsq]
      calc starRingEnd ℂ (X.obj.val : ℂ) * (a ^ 2 * starRingEnd ℂ c ^ 2)
          = (a ^ 2 * starRingEnd ℂ (X.obj.val : ℂ)) * starRingEnd ℂ c ^ 2 := by ring
        _ = (X.obj.val : ℂ) * starRingEnd ℂ c ^ 2 := by rw [hconj_u]
    have hw_real : w = (w.re : ℂ) := complex_eq_ofReal_of_conj_eq hw_conj
    have hw_re_ne : w.re ≠ 0 := by
      intro h0
      rw [h0, Complex.ofReal_zero] at hw_real
      exact hw_ne hw_real
    let r : BMu2 ℝ := ⟨Units.mk0 w.re hw_re_ne⟩
    refine ⟨r, ⟨?_⟩⟩
    have hsq_hom : cu ^ 2 * ((bmu2Map (algebraMap ℝ ℂ)).obj r).val = X.obj.val := by
      apply Units.ext
      change c ^ 2 * (w.re : ℂ) = (X.obj.val : ℂ)
      rw [← hw_real]
      dsimp only [w]
      exact mul_div_cancel₀ _ (pow_ne_zero 2 hc0)
    have hsq_inv : cu⁻¹ ^ 2 * X.obj.val = ((bmu2Map (algebraMap ℝ ℂ)).obj r).val := by
      rw [← hsq_hom, ← mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, one_mul]
    have hcomm_hom : ∀ σ : ℂ ≃ₐ[ℝ] ℂ,
        ((bmu2Pullback.obj r).iso σ).hom ≫ (⟨cu, hsq_hom⟩ : (bmu2Pullback.obj r).obj ⟶ X.obj) =
          (bmu2Action.act σ).map ⟨cu, hsq_hom⟩ ≫ (X.iso σ).hom := by
      intro σ
      change BMu2Hom.mk _ _ = BMu2Hom.mk _ _
      congr 1
      apply Units.ext
      change c * 1 = ((X.iso σ).hom.val : ℂ) * σ c
      rcases galComplex_eq_one_or_conjAe σ with rfl | rfl
      · rw [ha1, AlgEquiv.one_apply, mul_one, one_mul]
      · simpa [a, Complex.conjAe_coe] using hca.symm
    have hcomm_inv : ∀ σ : ℂ ≃ₐ[ℝ] ℂ,
        (X.iso σ).hom ≫ (⟨cu⁻¹, hsq_inv⟩ : X.obj ⟶ (bmu2Pullback.obj r).obj) =
          (bmu2Action.act σ).map ⟨cu⁻¹, hsq_inv⟩ ≫ ((bmu2Pullback.obj r).iso σ).hom := by
      intro σ
      change BMu2Hom.mk _ _ = BMu2Hom.mk _ _
      congr 1
      apply Units.ext
      change c⁻¹ * ((X.iso σ).hom.val : ℂ) = 1 * σ c⁻¹
      rw [one_mul, map_inv₀]
      rcases galComplex_eq_one_or_conjAe σ with rfl | rfl
      · rw [ha1, AlgEquiv.one_apply, mul_one]
      · have hσc : starRingEnd ℂ c ≠ 0 := by simp [hc0]
        rw [Complex.conjAe_coe]
        change c⁻¹ * a = (starRingEnd ℂ c)⁻¹
        field_simp [hc0, hσc]
        exact hca
    exact
      { hom := ⟨⟨cu, hsq_hom⟩, hcomm_hom⟩
        inv := ⟨⟨cu⁻¹, hsq_inv⟩, hcomm_inv⟩
        hom_inv_id := by
          change HfpHom.mk _ _ = HfpHom.mk _ _
          congr 1
          change BMu2Hom.mk _ _ = BMu2Hom.mk _ _
          congr 1
          simp
        inv_hom_id := by
          change HfpHom.mk _ _ = HfpHom.mk _ _
          congr 1
          change BMu2Hom.mk _ _ = BMu2Hom.mk _ _
          congr 1
          simp }
  exact { faithful := hfaith, full := hfull, essSurj := hess }

lemma bmu2PiFunctor_isEquivalence (ι A : Type) [CommRing A] :
    (bmu2PiFunctor ι A).IsEquivalence := by
  let invF : (ι → BMu2 A) ⥤ BMu2 (ι → A) :=
    { obj := fun u => ⟨MulEquiv.piUnits.symm (fun i => (u i).val)⟩
      map := fun a => ⟨MulEquiv.piUnits.symm (fun i => (a i).val), by
        apply Units.ext
        funext i
        exact congrArg Units.val (a i).sq_mul⟩
      map_id := fun _ => by
        change BMu2Hom.mk _ _ = BMu2Hom.mk _ _
        congr 1
      map_comp := fun _ _ => by
        change BMu2Hom.mk _ _ = BMu2Hom.mk _ _
        congr 1 }
  refine Functor.IsEquivalence.mk' invF ?_ ?_
  · refine NatIso.ofComponents (fun u => ?_) (fun {u v} a => ?_)
    · exact
        { hom := ⟨1, by apply Units.ext; funext i; simp [bmu2PiFunctor, invF]⟩
          inv := ⟨1, by apply Units.ext; funext i; simp [bmu2PiFunctor, invF]⟩
          hom_inv_id := by change BMu2Hom.mk _ _ = BMu2Hom.mk _ _; congr 1; simp
          inv_hom_id := by change BMu2Hom.mk _ _ = BMu2Hom.mk _ _; congr 1; simp }
    · change BMu2Hom.mk _ _ = BMu2Hom.mk _ _
      congr 1
      apply Units.ext
      funext i
      simp [bmu2PiFunctor, invF]
  · refine NatIso.ofComponents (fun u => ?_) (fun {u v} a => ?_)
    · refine Pi.isoMk fun i =>
        { hom := ⟨1, by apply Units.ext; simp [bmu2PiFunctor, invF]⟩
          inv := ⟨1, by apply Units.ext; simp [bmu2PiFunctor, invF]⟩
          hom_inv_id := by change BMu2Hom.mk _ _ = BMu2Hom.mk _ _; congr 1; simp
          inv_hom_id := by change BMu2Hom.mk _ _ = BMu2Hom.mk _ _; congr 1; simp }
    · funext i
      change BMu2Hom.mk _ _ = BMu2Hom.mk _ _
      congr 1
      apply Units.ext
      simp [bmu2PiFunctor, invF]

lemma bmu2_complex_all_iso (u v : BMu2 ℂ) : Nonempty (u ≅ v) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((v.val : ℂ) / (u.val : ℂ)) (by norm_num : 0 < 2)
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at ha
    exact div_ne_zero v.val.ne_zero u.val.ne_zero ha.symm
  let au : ℂˣ := Units.mk0 a ha0
  have hsq : au ^ 2 * u.val = v.val := by
    apply Units.ext
    change a ^ 2 * (u.val : ℂ) = (v.val : ℂ)
    rw [ha, div_mul_cancel₀ _ u.val.ne_zero]
  have hsq' : au⁻¹ ^ 2 * v.val = u.val := by
    rw [← hsq, ← mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, one_mul]
  exact ⟨{
    hom := ⟨au, hsq⟩
    inv := ⟨au⁻¹, hsq'⟩
    hom_inv_id := by change BMu2Hom.mk _ _ = BMu2Hom.mk _ _; congr 1; simp
    inv_hom_id := by change BMu2Hom.mk _ _ = BMu2Hom.mk _ _; congr 1; simp }⟩

lemma bmu2_one_not_iso_neg_one :
    IsEmpty (bmu2Pullback.obj ⟨1⟩ ≅ bmu2Pullback.obj ⟨-1⟩) := by
  refine ⟨fun e => ?_⟩
  haveI : bmu2Pullback.IsEquivalence := bmu2Pullback_isEquivalence
  let f : (⟨1⟩ : BMu2 ℝ) ⟶ ⟨-1⟩ := bmu2Pullback.preimage e.hom
  have hsq : (f.val : ℝ) ^ 2 * 1 = -1 := by
    simpa using congrArg Units.val f.sq_mul
  have hnn : 0 ≤ (f.val : ℝ) ^ 2 := sq_nonneg _
  linarith

lemma bmu2_forget_not_full : ¬ (hfpForget bmu2Action).Full := by
  intro hfull
  obtain ⟨e⟩ := bmu2_complex_all_iso
    ((hfpForget bmu2Action).obj (bmu2Pullback.obj ⟨1⟩))
    ((hfpForget bmu2Action).obj (bmu2Pullback.obj ⟨-1⟩))
  let f : bmu2Pullback.obj ⟨1⟩ ⟶ bmu2Pullback.obj ⟨-1⟩ := (hfpForget bmu2Action).preimage e.hom
  haveI : bmu2Pullback.IsEquivalence := bmu2Pullback_isEquivalence
  let g : (⟨1⟩ : BMu2 ℝ) ⟶ ⟨-1⟩ := bmu2Pullback.preimage f
  have hsq : (g.val : ℝ) ^ 2 * 1 = -1 := by
    simpa using congrArg Units.val g.sq_mul
  have hnn : 0 ≤ (g.val : ℝ) ^ 2 := sq_nonneg _
  linarith

lemma bmu2_not_equiv_strictFixed :
    IsEmpty (HfpObj bmu2Action ≌ StrictFixedFullSub bmu2Action) := by
  refine ⟨fun E => ?_⟩
  let X := bmu2Pullback.obj ⟨1⟩
  let Y := bmu2Pullback.obj ⟨-1⟩
  obtain ⟨e⟩ := bmu2_complex_all_iso (E.functor.obj X).1 (E.functor.obj Y).1
  let eSub : E.functor.obj X ≅ E.functor.obj Y :=
    { hom := e.hom
      inv := e.inv
      hom_inv_id := e.hom_inv_id
      inv_hom_id := e.inv_hom_id }
  exact bmu2_one_not_iso_neg_one.false (E.unitIso.app X ≪≫ E.inverse.mapIso eSub ≪≫ (E.unitIso.app Y).symm)

lemma bmu2_not_equiv_isoInvariant :
    IsEmpty (HfpObj bmu2Action ≌ IsoInvariantFullSub bmu2Action) := by
  refine ⟨fun E => ?_⟩
  let X := bmu2Pullback.obj ⟨1⟩
  let Y := bmu2Pullback.obj ⟨-1⟩
  obtain ⟨e⟩ := bmu2_complex_all_iso (E.functor.obj X).1 (E.functor.obj Y).1
  let eSub : E.functor.obj X ≅ E.functor.obj Y :=
    { hom := e.hom
      inv := e.inv
      hom_inv_id := e.hom_inv_id
      inv_hom_id := e.inv_hom_id }
  exact bmu2_one_not_iso_neg_one.false (E.unitIso.app X ≪≫ E.inverse.mapIso eSub ≪≫ (E.unitIso.app Y).symm)

open Classical

noncomputable def galComplexSign (σ : ℂ ≃ₐ[ℝ] ℂ) : Multiplicative (ZMod 2) :=
  if σ = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)

lemma galComplexSign_mul (σ τ : ℂ ≃ₐ[ℝ] ℂ) :
    galComplexSign (σ * τ) = galComplexSign σ * galComplexSign τ := by
  have hne : Complex.conjAe ≠ 1 := by
    intro h
    have hI := AlgEquiv.congr_fun h Complex.I
    simp [Complex.conjAe_coe] at hI
    have hIm := congrArg Complex.im hI
    norm_num at hIm
  have hsq : Complex.conjAe * Complex.conjAe = 1 := by
    ext z
    simp [AlgEquiv.mul_apply, Complex.conjAe_coe]
  rcases galComplex_eq_one_or_conjAe σ with rfl | rfl <;>
  rcases galComplex_eq_one_or_conjAe τ with rfl | rfl
  · simp [galComplexSign]
  · simp [galComplexSign, hne]
  · simp [galComplexSign, hne]
  · simp only [galComplexSign, hsq, ↓reduceIte, hne]
    decide

lemma trivial_action_not_equiv_subcat (S : Type) [Category S]
    (ι : S ⥤ SingleObj (Multiplicative (ZMod 2))) (hι : Function.Injective ι.obj) :
    IsEmpty (HfpObj (trivialCatAction (ℂ ≃ₐ[ℝ] ℂ) (SingleObj (Multiplicative (ZMod 2)))) ≌ S) := by
  refine ⟨fun E => ?_⟩
  let A := trivialCatAction (ℂ ≃ₐ[ℝ] ℂ) (SingleObj (Multiplicative (ZMod 2)))
  have hsq : Complex.conjAe * Complex.conjAe = 1 := by
    ext z
    simp [AlgEquiv.mul_apply, Complex.conjAe_coe]
  have hne : Complex.conjAe ≠ 1 := by
    intro h
    have hI := AlgEquiv.congr_fun h Complex.I
    simp [Complex.conjAe_coe] at hI
    have hIm := congrArg Complex.im hI
    norm_num at hIm
  have hsign_sq : ∀ σ : ℂ ≃ₐ[ℝ] ℂ, galComplexSign σ * galComplexSign σ = 1 := by
    intro σ
    rw [← galComplexSign_mul]
    rcases galComplex_eq_one_or_conjAe σ with rfl | rfl
    · simp [galComplexSign]
    · simp [galComplexSign, hsq]
  have hnat : ∀ σ τ : ℂ ≃ₐ[ℝ] ℂ,
      (eqToIso (A.act_mul σ τ)).hom.app (SingleObj.star (Multiplicative (ZMod 2))) = 𝟙 _ :=
    fun _ _ => rfl
  let X₀ : HfpObj A :=
    { obj := SingleObj.star _
      iso := fun _ => Iso.refl _
      cocycle := fun σ τ => by
        rw [hnat σ τ]
        simp }
  let X₁ : HfpObj A :=
    { obj := SingleObj.star _
      iso := fun σ =>
        { hom := galComplexSign σ
          inv := galComplexSign σ
          hom_inv_id := hsign_sq σ
          inv_hom_id := hsign_sq σ }
      cocycle := fun σ τ => by
        rw [hnat σ τ, Category.id_comp]
        change galComplexSign (σ * τ) = galComplexSign σ * galComplexSign τ
        exact galComplexSign_mul σ τ }
  have heq : E.functor.obj X₀ = E.functor.obj X₁ := hι (Subsingleton.elim _ _)
  let isoX : X₀ ≅ X₁ :=
    E.unitIso.app X₀ ≪≫ E.inverse.mapIso (eqToIso heq) ≪≫ (E.unitIso.app X₁).symm
  have hcomm := isoX.hom.comm Complex.conjAe
  dsimp [X₀, X₁, A, trivialCatAction] at hcomm
  rw [Category.id_comp] at hcomm
  have hinv : isoX.inv.hom ≫ isoX.hom.hom = 𝟙 _ := congrArg HfpHom.hom isoX.inv_hom_id
  have h1 : (1 : Multiplicative (ZMod 2)) = galComplexSign Complex.conjAe := by
    change 𝟙 (SingleObj.star (Multiplicative (ZMod 2))) = (X₁.iso Complex.conjAe).hom
    calc 𝟙 _ = isoX.inv.hom ≫ isoX.hom.hom := hinv.symm
      _ = isoX.inv.hom ≫ (isoX.hom.hom ≫ (X₁.iso Complex.conjAe).hom) := by rw [← hcomm]
      _ = (isoX.inv.hom ≫ isoX.hom.hom) ≫ (X₁.iso Complex.conjAe).hom := (Category.assoc _ _ _).symm
      _ = 𝟙 _ ≫ (X₁.iso Complex.conjAe).hom := by rw [hinv]; rfl
      _ = (X₁.iso Complex.conjAe).hom := Category.id_comp _
  simp only [galComplexSign, hne, ↓reduceIte] at h1
  exact absurd h1.symm (by decide)

end Counterexamples

end OMA.P_mo_373013

theorem OMA.solution : type_of% @OMA.S_mo_373013.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k l _ _ _ _ _
    obtain ⟨h1, h2, h3, h4, h5⟩ := OMA.P_mo_373013.galoisMap_face_equations k l
    exact ⟨OMA.P_mo_373013.galoisMapTwo_bijective k l,
      OMA.P_mo_373013.galoisMapThree_bijective k l, h1, h2, h3, h4, h5⟩
  · exact OMA.P_mo_373013.pseudoConeEquivFunctor_isEquivalence
  · exact OMA.P_mo_373013.cechGalois_equiv_hfp
  · refine ⟨OMA.P_mo_373013.bmu2Pullback_isEquivalence,
      fun ι A _ => OMA.P_mo_373013.bmu2PiFunctor_isEquivalence ι A,
      OMA.P_mo_373013.bmu2_complex_all_iso,
      fun σ => by change BMu2.mk _ = BMu2.mk _; congr 1; exact map_one _,
      OMA.P_mo_373013.bmu2_forget_not_full,
      ⟨bmu2Pullback.obj ⟨1⟩, bmu2Pullback.obj ⟨-1⟩,
        OMA.P_mo_373013.bmu2_complex_all_iso _ _,
        OMA.P_mo_373013.bmu2_one_not_iso_neg_one⟩,
      OMA.P_mo_373013.bmu2_not_equiv_strictFixed,
      OMA.P_mo_373013.bmu2_not_equiv_isoInvariant⟩
  · exact OMA.P_mo_373013.trivial_action_not_equiv_subcat
