import OMAStatements.S_mo_349590
import Mathlib

open CategoryTheory AlgebraicTopology

theorem OMA.solution : type_of% @OMA.S_mo_349590.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Chain complexes, Dold-Kan Gamma, and HomotopyCategory
    intro n G H
    let S := HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) n
    have eChain : (S.obj G ⟶ S.obj H) ≃ (G ⟶ H) :=
      (Functor.FullyFaithful.ofFullyFaithful S).homEquiv.symm
    let eDK : (CategoryTheory.Abelian.DoldKan.Γ.obj (S.obj G) ⟶
               CategoryTheory.Abelian.DoldKan.Γ.obj (S.obj H)) ≃ (S.obj G ⟶ S.obj H) :=
      CategoryTheory.Abelian.DoldKan.equivalence.symm.fullyFaithfulFunctor.homEquiv.symm
    let eGamma : (CategoryTheory.Abelian.DoldKan.Γ.obj (S.obj G) ⟶
                  CategoryTheory.Abelian.DoldKan.Γ.obj (S.obj H)) ≃ (G ⟶ H) :=
      eDK.trans eChain
    let Q := HomotopyCategory.quotient AddCommGrpCat.{0} (ComplexShape.down ℕ)
    have hHomot : ∀ f g : S.obj G ⟶ S.obj H, Homotopy f g → f = g := by
      intro f g h
      have hzero : h.hom = 0 := by
        funext i j
        by_cases hi : i = n
        · subst i
          by_cases hj : j = n
          · subst j
            exact h.zero n n (by simp [ComplexShape.down_Rel])
          · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) n H j hj).eq_of_tgt _ _
        · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) n G i hi).eq_of_src _ _
      have hfn : f.f n = g.f n := by
        have hc := h.comm n
        rw [hzero] at hc
        simpa [dNext, prevD] using hc
      exact HomologicalComplex.from_single_hom_ext hfn
    have eHomot : (Q.obj (S.obj G) ⟶ Q.obj (S.obj H)) ≃ (S.obj G ⟶ S.obj H) :=
      { toFun := fun q => q.out
        invFun := fun f => Q.map f
        left_inv := fun q => HomotopyCategory.quotient_map_out q
        right_inv := fun f => by
          have heq : Q.map (Q.map f).out = Q.map f := HomotopyCategory.quotient_map_out (Q.map f)
          exact hHomot _ _ (HomotopyCategory.homotopyOfEq _ _ heq) }
    refine ⟨⟨eChain⟩, ⟨eGamma⟩, ⟨eHomot.trans eChain⟩, ?_⟩
    intro m hmn
    have hsubC : Subsingleton (S.obj G ⟶
        (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) m).obj H) := by
      refine Subsingleton.intro fun f g => ?_
      apply HomologicalComplex.from_single_hom_ext
      exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) m H n hmn.symm).eq_of_tgt _ _
    have hsubG : Subsingleton
        (CategoryTheory.Abelian.DoldKan.Γ.obj (S.obj G) ⟶
         CategoryTheory.Abelian.DoldKan.Γ.obj
           ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) m).obj H)) :=
      (CategoryTheory.Abelian.DoldKan.equivalence.symm.fullyFaithfulFunctor.homEquiv.symm :
        (CategoryTheory.Abelian.DoldKan.Γ.obj (S.obj G) ⟶
         CategoryTheory.Abelian.DoldKan.Γ.obj
           ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) m).obj H)) ≃
        (S.obj G ⟶
          (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) m).obj H)).subsingleton
    exact ⟨hsubC, hsubG⟩
  · -- Part 2: DerivedCategory.singleFunctor full faithfulness and Ext^0
    intro _ _ n G H
    let eD : ((DerivedCategory.singleFunctor AddCommGrpCat.{0} n).obj G ⟶
              (DerivedCategory.singleFunctor AddCommGrpCat.{0} n).obj H) ≃ (G ⟶ H) :=
      (Functor.FullyFaithful.ofFullyFaithful
        (DerivedCategory.singleFunctor AddCommGrpCat.{0} n)).homEquiv.symm
    exact ⟨⟨eD⟩, ⟨Abelian.Ext.homEquiv₀⟩⟩
  · -- Part 3: McCord G-linearization B(G, X) universal property and S^0 = Bool
    intro X x0 G H A _ _ _ K
    let eUniv : ((X →₀ G) ⧸ K →+ A) ≃ {φ : X → (G →+ A) // φ x0 = 0} :=
      { toFun := fun f =>
          ⟨fun x => (f.comp (QuotientAddGroup.mk' K)).comp (Finsupp.singleAddHom x), by
            ext g
            change f (QuotientAddGroup.mk (Finsupp.single x0 g)) = 0
            have hm : Finsupp.single x0 g ∈ K :=
              AddSubgroup.subset_closure ⟨g, rfl⟩
            rw [(QuotientAddGroup.eq_zero_iff _).mpr hm, map_zero]⟩
        invFun := fun ⟨φ, hφ⟩ =>
          QuotientAddGroup.lift K (Finsupp.liftAddHom φ) (fun v hv => by
            refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hv
            · rintro _ ⟨g, rfl⟩
              exact AddMonoidHom.mem_ker.mpr <| show Finsupp.liftAddHom φ (Finsupp.single x0 g) = 0 by
                rw [Finsupp.liftAddHom_apply_single, hφ]; rfl
            · exact AddSubgroup.zero_mem _
            · intro a b _ _ ha hb; exact AddSubgroup.add_mem _ ha hb
            · intro a _ ha; exact AddSubgroup.neg_mem _ ha)
        left_inv := fun f => by
          apply QuotientAddGroup.addMonoidHom_ext
          apply Finsupp.addHom_ext
          intro x g
          simp
        right_inv := fun ⟨φ, hφ⟩ => by
          apply Subtype.ext
          funext x
          ext g
          simp }
    refine ⟨⟨eUniv⟩, ?_⟩
    dsimp only
    let K0G : AddSubgroup (Bool →₀ G) :=
      AddSubgroup.closure {v : Bool →₀ G | ∃ g : G, v = Finsupp.single false g}
    let K0H : AddSubgroup (Bool →₀ H) :=
      AddSubgroup.closure {v : Bool →₀ H | ∃ h : H, v = Finsupp.single false h}
    let eBoolG : ((Bool →₀ G) ⧸ K0G) ≃+ G :=
      { toFun := QuotientAddGroup.lift K0G
          (Finsupp.liftAddHom (fun b : Bool => if b then AddMonoidHom.id G else 0))
          (fun v hv => by
            refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hv
            · rintro _ ⟨g, rfl⟩
              exact AddMonoidHom.mem_ker.mpr <| by
                rw [Finsupp.liftAddHom_apply_single]; rfl
            · exact AddSubgroup.zero_mem _
            · intro a b _ _ ha hb; exact AddSubgroup.add_mem _ ha hb
            · intro a _ ha; exact AddSubgroup.neg_mem _ ha)
        invFun := fun g => QuotientAddGroup.mk (Finsupp.single true g)
        left_inv := fun q => by
          obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective q
          refine Finsupp.induction_linear v ?_ ?_ ?_
          · simp
          · intro a b ha hb
            simp only [QuotientAddGroup.mk_add, map_add] at ha hb ⊢
            rw [Finsupp.single_add, QuotientAddGroup.mk_add, ha, hb]
          · intro b g
            cases b
            · have hm : Finsupp.single false g ∈ K0G :=
                AddSubgroup.subset_closure ⟨g, rfl⟩
              have hz : (QuotientAddGroup.mk (Finsupp.single false g) : (Bool →₀ G) ⧸ K0G) = 0 :=
                (QuotientAddGroup.eq_zero_iff _).mpr hm
              change QuotientAddGroup.mk (Finsupp.single true
                (Finsupp.liftAddHom (fun b : Bool => if b then AddMonoidHom.id G else 0)
                  (Finsupp.single false g))) = QuotientAddGroup.mk (Finsupp.single false g)
              rw [hz, Finsupp.liftAddHom_apply_single]; change QuotientAddGroup.mk (Finsupp.single true (0 : G)) = 0; rw [Finsupp.single_zero]; rfl
            · change QuotientAddGroup.mk (Finsupp.single true
                (Finsupp.liftAddHom (fun b : Bool => if b then AddMonoidHom.id G else 0)
                  (Finsupp.single true g))) = QuotientAddGroup.mk (Finsupp.single true g)
              rw [Finsupp.liftAddHom_apply_single]; rfl
        right_inv := fun g => by
          change Finsupp.liftAddHom (fun b : Bool => if b then AddMonoidHom.id G else 0)
              (Finsupp.single true g) = g
          rw [Finsupp.liftAddHom_apply_single]; rfl
        map_add' := map_add _ }
    let eBoolH : ((Bool →₀ H) ⧸ K0H) ≃+ H :=
      { toFun := QuotientAddGroup.lift K0H
          (Finsupp.liftAddHom (fun b : Bool => if b then AddMonoidHom.id H else 0))
          (fun v hv => by
            refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hv
            · rintro _ ⟨h, rfl⟩
              exact AddMonoidHom.mem_ker.mpr <| by
                rw [Finsupp.liftAddHom_apply_single]; rfl
            · exact AddSubgroup.zero_mem _
            · intro a b _ _ ha hb; exact AddSubgroup.add_mem _ ha hb
            · intro a _ ha; exact AddSubgroup.neg_mem _ ha)
        invFun := fun h => QuotientAddGroup.mk (Finsupp.single true h)
        left_inv := fun q => by
          obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective q
          refine Finsupp.induction_linear v ?_ ?_ ?_
          · simp
          · intro a b ha hb
            simp only [QuotientAddGroup.mk_add, map_add] at ha hb ⊢
            rw [Finsupp.single_add, QuotientAddGroup.mk_add, ha, hb]
          · intro b h
            cases b
            · have hm : Finsupp.single false h ∈ K0H :=
                AddSubgroup.subset_closure ⟨h, rfl⟩
              have hz : (QuotientAddGroup.mk (Finsupp.single false h) : (Bool →₀ H) ⧸ K0H) = 0 :=
                (QuotientAddGroup.eq_zero_iff _).mpr hm
              change QuotientAddGroup.mk (Finsupp.single true
                (Finsupp.liftAddHom (fun b : Bool => if b then AddMonoidHom.id H else 0)
                  (Finsupp.single false h))) = QuotientAddGroup.mk (Finsupp.single false h)
              rw [hz, Finsupp.liftAddHom_apply_single]; change QuotientAddGroup.mk (Finsupp.single true (0 : H)) = 0; rw [Finsupp.single_zero]; rfl
            · change QuotientAddGroup.mk (Finsupp.single true
                (Finsupp.liftAddHom (fun b : Bool => if b then AddMonoidHom.id H else 0)
                  (Finsupp.single true h))) = QuotientAddGroup.mk (Finsupp.single true h)
              rw [Finsupp.liftAddHom_apply_single]; rfl
        right_inv := fun h => by
          change Finsupp.liftAddHom (fun b : Bool => if b then AddMonoidHom.id H else 0)
              (Finsupp.single true h) = h
          rw [Finsupp.liftAddHom_apply_single]; rfl
        map_add' := map_add _ }
    let eBoolHom : (((Bool →₀ G) ⧸ K0G) →+ ((Bool →₀ H) ⧸ K0H)) ≃ (G →+ H) :=
      { toFun := fun f => (eBoolH.toAddMonoidHom.comp f).comp eBoolG.symm.toAddMonoidHom
        invFun := fun φ => (eBoolH.symm.toAddMonoidHom.comp φ).comp eBoolG.toAddMonoidHom
        left_inv := fun f => by ext q; simp
        right_inv := fun φ => by ext g; simp }
    exact ⟨eBoolHom⟩
