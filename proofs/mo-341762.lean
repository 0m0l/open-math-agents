import OMAStatements.S_mo_341762

open OMA.S_mo_341762
open scoped BigOperators

namespace OMA.P_mo_341762

abbrev U := Additive ℂˣ

noncomputable def character {n : ℕ} (x : Fin n → U) : (Fin n → ℤ) →ₗ[ℤ] U :=
  (Pi.basisFun ℤ (Fin n)).constr ℤ x

lemma character_apply {n : ℕ} (x : Fin n → U) (v : Fin n → ℤ) :
    character x v = ∑ i, v i • x i := by
  simp [character, Module.Basis.equivFun_apply]

lemma character_basis {n : ℕ} (x : Fin n → U) (i : Fin n) :
    character x (Pi.basisFun ℤ (Fin n) i) = x i := by
  simp [character]

lemma continuous_character {n : ℕ} (v : Fin n → ℤ) :
    Continuous (fun x : Fin n → U => character x v) := by
  simp only [character_apply]
  fun_prop

lemma character_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (x : Fin n → ℂˣ) :
    x ∈ kernel A ↔ Submodule.span ℤ (Set.range (fun i => A i)) ≤ LinearMap.ker (character x) := by
  rw [Submodule.span_le]
  change (∀ i, (∏ j, x j ^ A i j) = 1) ↔ Set.range (fun i => A i) ⊆ _
  rw [Set.range_subset_iff]
  apply forall_congr'
  intro i
  change (∏ j, x j ^ A i j) = 1 ↔ character x (fun j => A i j) = 0
  have hv := character_apply (fun j => Additive.ofMul (x j)) (fun j => A i j)
  exact (show (∏ j, x j ^ A i j) = 1 ↔ (∑ j, A i j • Additive.ofMul (x j)) = 0 from Iff.rfl).trans
    (Iff.of_eq (congrArg (fun a : U => a = 0) hv.symm))

noncomputable def descend {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (x : kernel A) : Quot A →ₗ[ℤ] U :=
  (Submodule.span ℤ (Set.range (fun i => A i))).liftQ (character x.val)
    ((character_zero_iff A x.val).mp x.property)

lemma continuous_descend {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} (v : Quot A) :
    Continuous (fun x : kernel A => descend x v) := by
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
  exact (continuous_character w).comp continuous_subtype_val

noncomputable def ascend {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (f : Quot A →ₗ[ℤ] U) : kernel A := by
  let q := (Submodule.span ℤ (Set.range (fun i => A i))).mkQ
  refine ⟨fun i => f (q (Pi.basisFun ℤ (Fin n) i)), ?_⟩
  apply (character_zero_iff A _).mpr
  have h : character (fun i => f (q (Pi.basisFun ℤ (Fin n) i))) = f.comp q := by
    apply (Pi.basisFun ℤ (Fin n)).ext
    intro i
    simp only [character_basis, LinearMap.comp_apply]
  rw [h]
  intro v hv
  change f (Submodule.Quotient.mk v) = 0
  rw [(Submodule.Quotient.mk_eq_zero _).mpr hv, map_zero]

lemma ascend_descend {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} (x : kernel A) :
    ascend (descend x) = x := by
  apply Subtype.ext
  funext i
  exact character_basis x.val i

lemma descend_ascend {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} (f : Quot A →ₗ[ℤ] U) :
    descend (ascend f) = f := by
  apply LinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
  change character (fun i => f ((Submodule.span ℤ (Set.range (fun i => A i))).mkQ
    (Pi.basisFun ℤ (Fin n) i))) w = _
  rw [show character (fun i => f ((Submodule.span ℤ (Set.range (fun i => A i))).mkQ
    (Pi.basisFun ℤ (Fin n) i))) =
      f.comp (Submodule.span ℤ (Set.range (fun i => A i))).mkQ by
    apply (Pi.basisFun ℤ (Fin n)).ext
    intro i
    simp only [character_basis, LinearMap.comp_apply]]
  rfl

lemma components_of_model {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [ConnectedSpace Y] [DiscreteTopology Z]
    (e : X ≃ Y × Z) (hc : Continuous (Prod.snd ∘ e))
    (hf : ∀ z, Continuous (fun y => e.symm (y,z))) :
    Nat.card (ConnectedComponents X) = Nat.card Z := by
  classical
  have hh (x y : X) : (ConnectedComponents.mk x = ConnectedComponents.mk y) ↔
      (e x).2 = (e y).2 := by
    rw [ConnectedComponents.coe_eq_coe']
    constructor
    · intro h
      exact isPreconnected_connectedComponent.constant hc.continuousOn h mem_connectedComponent
    · intro h
      let z := (e y).2
      have hp := isPreconnected_univ.image (fun a => e.symm (a,z)) (hf z).continuousOn
      have h₁ : x ∈ (fun a => e.symm (a,z)) '' Set.univ :=
        ⟨(e x).1, trivial, by simp [z, ← h]⟩
      have h₂ : y ∈ (fun a => e.symm (a,z)) '' Set.univ :=
        ⟨(e y).1, trivial, by simp [z]⟩
      exact hp.subset_connectedComponent h₂ h₁
  let f : ConnectedComponents X → Z := Quotient.lift (fun x : X => (e x).2)
    (fun x y h => (hh x y).mp (ConnectedComponents.coe_eq_coe.mpr h))
  apply Nat.card_congr (Equiv.ofBijective f _)
  constructor
  · intro a b
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    exact (hh x y).mpr
  · intro z
    refine ⟨ConnectedComponents.mk (e.symm (Classical.choice inferInstance,z)), ?_⟩
    change (e (e.symm _)).2 = z
    simp


end OMA.P_mo_341762

open OMA.P_mo_341762

theorem OMA.solution : type_of% @OMA.S_mo_341762.main := by
  classical
  intro m n A
  haveI : AddGroup.FG (Quot A) := Module.Finite.iff_addGroup_fg.mp inferInstance
  obtain ⟨k, ι, hi, p, hp, a, ⟨e₀⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (Quot A)
  letI : Fintype ι := hi
  haveI (i : ι) : NeZero (p i ^ a i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let T := DirectSum ι (fun i => ZMod (p i ^ a i))
  haveI : Finite T := Finite.of_equiv (∀ i : ι, ZMod (p i ^ a i)) DFinsupp.equivFunOnFintype.symm
  let e : Quot A ≃+ (Fin k → ℤ) × T :=
    e₀.trans ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin k)).toAddEquiv.prodCongr (AddEquiv.refl T))
  let D := T →+ U
  have hd : Nat.card D = Nat.card T :=
    (Nat.card_congr (AddMonoidHom.toMultiplicativeLeft : D ≃ (Multiplicative T →* ℂˣ))).trans
      (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative T) ℂ)
  haveI : Finite D := Nat.finite_of_card_ne_zero (by rw [hd]; exact Nat.card_pos.ne')
  letI : TopologicalSpace D := TopologicalSpace.induced (fun f : D => (f : T → U)) inferInstance
  haveI : T1Space U := (inferInstance : T1Space ℂˣ)
  haveI : T1Space D := (show Topology.IsEmbedding (fun f : D => (f : T → U)) from
    ⟨⟨rfl⟩, DFunLike.coe_injective⟩).t1Space
  haveI : DiscreteTopology D := inferInstance
  let F (x : kernel A) : ((Fin k → U) × D) :=
    (fun i => descend x (e.symm (Pi.basisFun ℤ (Fin k) i, 0)),
      (descend x).toAddMonoidHom.comp (e.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _)))
  let G (y : (Fin k → U) × D) : Quot A →ₗ[ℤ] U :=
    (((character y.1).toAddMonoidHom.coprod y.2).comp e.toAddMonoidHom).toIntLinearMap
  have hFG (y : (Fin k → U) × D) : F (ascend (G y)) = y := by
    apply Prod.ext
    · funext i
      change descend (ascend (G y)) (e.symm (Pi.basisFun ℤ (Fin k) i,0)) = y.1 i
      rw [descend_ascend]
      change character y.1 (e (e.symm (Pi.basisFun ℤ (Fin k) i,0))).1 +
        y.2 (e (e.symm (Pi.basisFun ℤ (Fin k) i,0))).2 = y.1 i
      rw [e.apply_symm_apply]
      simp only [map_zero, add_zero, character_basis]
    · apply AddMonoidHom.ext
      intro t
      change descend (ascend (G y)) (e.symm (0,t)) = y.2 t
      rw [descend_ascend]
      change character y.1 (e (e.symm (0,t))).1 + y.2 (e (e.symm (0,t))).2 = y.2 t
      rw [e.apply_symm_apply]
      simp

  have hGF (x : kernel A) : G (F x) = descend x := by
    have h : character (F x).1 =
        ((descend x).toAddMonoidHom.comp (e.symm.toAddMonoidHom.comp
          (AddMonoidHom.inl _ _))).toIntLinearMap := by
      apply (Pi.basisFun ℤ (Fin k)).ext
      intro i
      change character (F x).1 (Pi.basisFun ℤ (Fin k) i) = descend x (e.symm (Pi.basisFun ℤ (Fin k) i,0))
      rw [character_basis]
    apply LinearMap.ext
    intro v
    change character (F x).1 (e v).1 + descend x (e.symm (0,(e v).2)) = descend x v
    rw [h]
    change descend x (e.symm ((e v).1,0)) + descend x (e.symm (0,(e v).2)) = descend x v
    rw [← map_add, ← map_add]
    have hv : ((e v).1, (0 : T)) + (0, (e v).2) = e v := by
      apply Prod.ext <;> simp
    rw [hv, e.symm_apply_apply]

  let E : kernel A ≃ (Fin k → U) × D :=
    ⟨F, fun y => ascend (G y), fun x => by change ascend (G (F x)) = x; rw [hGF, ascend_descend], hFG⟩
  haveI : ConnectedSpace U := (inferInstance : ConnectedSpace ℂˣ)
  have hcard := components_of_model E
    (by
      apply continuous_induced_rng.mpr
      apply continuous_pi
      intro t
      exact continuous_descend (e.symm (0,t)))
    (by
      intro z
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      change Continuous (fun y : Fin k → U =>
        character y (e ((Submodule.span ℤ (Set.range (fun i => A i))).mkQ
          (Pi.basisFun ℤ (Fin n) i))).1 + z (e ((Submodule.span ℤ (Set.range (fun i => A i))).mkQ
          (Pi.basisFun ℤ (Fin n) i))).2)
      exact (continuous_character _).add continuous_const)
  rw [hcard, hd]
  have ht (x : Quot A) : (∃ q : ℕ, 0 < q ∧ q • x = 0) ↔ (e x).1 = 0 := by
    constructor
    · rintro ⟨q, hq, h⟩
      have hh : q • (e x).1 = 0 := by
        simpa using congrArg (fun v => (e v).1) h
      funext i
      have := congrFun hh i
      simp at this
      exact this.resolve_left hq.ne'
    · intro h
      obtain ⟨q, hq, hh⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
        (isAddTorsion_of_finite (e x).2)
      refine ⟨q,hq,e.injective ?_⟩
      simpa [h, hh] using (show q • e x = 0 by ext <;> simp [h, hh])
  exact Nat.card_congr (Equiv.ofBijective
    (fun t : T => (⟨e.symm (0,t), (ht _).mpr (by simp)⟩ :
      {x : Quot A // ∃ q : ℕ, 0 < q ∧ q • x = 0}))
    ⟨fun x y h => by simpa using congrArg (fun v => (e v.val).2) h,
      fun x => ⟨(e x.val).2, Subtype.ext (e.injective (by apply Prod.ext <;> simp [(ht _).mp x.property]))⟩⟩)
