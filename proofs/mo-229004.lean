import OMAStatements.S_mo_229004

open scoped unitInterval

namespace OMA.S_mo_229004

/-! ## Helper Lemmas on `PointedMap`, `PointedHomotopic`, and `WedgeSum` -/

private lemma pointedMap_ext {X Y : PointedSpace} {f g : PointedMap X Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr 1; exact ContinuousMap.ext h

private lemma pointedMap_comp_id {X Y : PointedSpace} (f : PointedMap X Y) :
    f.comp (PointedMap.id X) = f := pointedMap_ext fun _ => rfl

private lemma pointedMap_id_comp {X Y : PointedSpace} (f : PointedMap X Y) :
    (PointedMap.id Y).comp f = f := pointedMap_ext fun _ => rfl

private lemma pointedMap_comp_assoc {W X Y Z : PointedSpace}
    (h : PointedMap Y Z) (g : PointedMap X Y) (f : PointedMap W X) :
    (h.comp g).comp f = h.comp (g.comp f) := pointedMap_ext fun _ => rfl

private lemma pointedMap_const_comp {X Y Z : PointedSpace} (f : PointedMap X Y) :
    (PointedMap.const Y Z).comp f = PointedMap.const X Z := pointedMap_ext fun _ => rfl

private lemma pointedMap_comp_const {X Y Z : PointedSpace} (g : PointedMap Y Z) :
    g.comp (PointedMap.const X Y) = PointedMap.const X Z :=
  pointedMap_ext fun _ => g.map_pt

private lemma pointedHomotopic_comp_left {X Y Z : PointedSpace}
    (h : PointedMap Y Z) {f g : PointedMap X Y} (H : PointedHomotopic f g) :
    PointedHomotopic (h.comp f) (h.comp g) :=
  H.elim fun F =>
    ⟨{ toFun := fun p => h.toFun (F p)
       continuous_toFun := h.toFun.continuous.comp F.continuous
       map_zero_left := fun x => congrArg h.toFun (F.map_zero_left x)
       map_one_left := fun x => congrArg h.toFun (F.map_one_left x)
       prop' := fun t x hx => congrArg h.toFun (F.prop' t x hx) }⟩

private lemma pointedHomotopic_comp_right {X Y Z : PointedSpace}
    {g₁ g₂ : PointedMap Y Z} (H : PointedHomotopic g₁ g₂) (f : PointedMap X Y) :
    PointedHomotopic (g₁.comp f) (g₂.comp f) :=
  H.elim fun F =>
    ⟨{ toFun := fun p => F (p.1, f.toFun p.2)
       continuous_toFun := F.continuous.comp (continuous_fst.prodMk (f.toFun.continuous.comp continuous_snd))
       map_zero_left := fun x => F.map_zero_left (f.toFun x)
       map_one_left := fun x => F.map_one_left (f.toFun x)
       prop' := fun t x hx => by
         have hx' : f.toFun x ∈ ({Y.pt} : Set Y.carrier) := by
           rw [Set.mem_singleton_iff] at hx ⊢
           rw [hx, f.map_pt]
         exact F.prop' t (f.toFun x) hx' }⟩

private lemma pointedHomotopic_comp {X Y Z : PointedSpace}
    {g₁ g₂ : PointedMap Y Z} {f₁ f₂ : PointedMap X Y}
    (Hg : PointedHomotopic g₁ g₂) (Hf : PointedHomotopic f₁ f₂) :
    PointedHomotopic (g₁.comp f₁) (g₂.comp f₂) :=
  (pointedHomotopic_comp_left g₁ Hf).trans (pointedHomotopic_comp_right Hg f₂)

private lemma wedgeCod_comp_inl {X Y Z : PointedSpace} (f : PointedMap X Z) (g : PointedMap Y Z) :
    (wedgeCod f g).comp (wedgeInl X Y) = f := pointedMap_ext fun _ => rfl

private lemma wedgeCod_comp_inr {X Y Z : PointedSpace} (f : PointedMap X Z) (g : PointedMap Y Z) :
    (wedgeCod f g).comp (wedgeInr X Y) = g := pointedMap_ext fun _ => rfl

private lemma comp_wedgeCod {X Y Z W : PointedSpace}
    (h : PointedMap Z W) (f : PointedMap X Z) (g : PointedMap Y Z) :
    h.comp (wedgeCod f g) = wedgeCod (h.comp f) (h.comp g) :=
  pointedMap_ext fun q => Quotient.inductionOn q fun s => by cases s <;> rfl

private lemma wedgeCod_homotopic {X Y Z : PointedSpace}
    {f₁ f₂ : PointedMap X Z} {g₁ g₂ : PointedMap Y Z}
    (Hf : PointedHomotopic f₁ f₂) (Hg : PointedHomotopic g₁ g₂) :
    PointedHomotopic (wedgeCod f₁ g₁) (wedgeCod f₂ g₂) := by
  refine Hf.elim fun F => Hg.elim fun G => ?_
  have hrel : ∀ (t : I) (a b : X.carrier ⊕ Y.carrier), wedgeRel X Y a b →
      Sum.elim (fun x => F (t, x)) (fun y => G (t, y)) a =
      Sum.elim (fun x => F (t, x)) (fun y => G (t, y)) b := by
    intro t a b hab
    rcases hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · have h1 : F (t, X.pt) = Z.pt := (F.prop' t X.pt rfl).trans f₁.map_pt
      have h2 : G (t, Y.pt) = Z.pt := (G.prop' t Y.pt rfl).trans g₁.map_pt
      exact h1.trans h2.symm
    · have h1 : F (t, X.pt) = Z.pt := (F.prop' t X.pt rfl).trans f₁.map_pt
      have h2 : G (t, Y.pt) = Z.pt := (G.prop' t Y.pt rfl).trans g₁.map_pt
      exact h2.trans h1.symm
  -- Use IsQuotientMap on I × (X ⊕ Y) → I × (X ∨ Y) via compact I
  have hcont : Continuous (fun p : I × (WedgeSum X Y).carrier =>
      Quotient.lift (Sum.elim (fun x => F (p.1, x)) (fun y => G (p.1, y))) (hrel p.1) p.2) := by
    let φ : (X.carrier ⊕ Y.carrier) → C(I, Z.carrier) :=
      Sum.elim
        (fun x => ⟨fun t => F (t, x), F.continuous.comp (continuous_id.prodMk continuous_const)⟩)
        (fun y => ⟨fun t => G (t, y), G.continuous.comp (continuous_id.prodMk continuous_const)⟩)
    have hφ_cont : Continuous φ :=
      Continuous.sumElim
        (ContinuousMap.continuous_of_continuous_uncurry _
          (F.continuous.comp (continuous_snd.prodMk continuous_fst)))
        (ContinuousMap.continuous_of_continuous_uncurry _
          (G.continuous.comp (continuous_snd.prodMk continuous_fst)))
    have hφ_lift : Continuous (@Quotient.lift _ _ (wedgeSetoid X Y) φ (fun a b hab => ContinuousMap.ext fun t => by
        cases a <;> cases b <;> exact hrel t _ _ hab)) :=
      continuous_quot_lift _ hφ_cont
    have heq : (fun p : I × (WedgeSum X Y).carrier =>
        @Quotient.lift _ _ (wedgeSetoid X Y) (Sum.elim (fun x => F (p.1, x)) (fun y => G (p.1, y))) (hrel p.1) p.2) =
        fun p => (@Quotient.lift _ _ (wedgeSetoid X Y) φ (fun a b hab => ContinuousMap.ext fun t => by
          cases a <;> cases b <;> exact hrel t _ _ hab) p.2) p.1 := by
      funext ⟨t, q⟩
      refine Quotient.inductionOn q fun s => by cases s <;> rfl
    rw [heq]
    exact continuous_eval.comp ((hφ_lift.comp continuous_snd).prodMk continuous_fst)
  exact ⟨{
    toFun := fun p => Quotient.lift (Sum.elim (fun x => F (p.1, x)) (fun y => G (p.1, y))) (hrel p.1) p.2
    continuous_toFun := hcont
    map_zero_left := fun q => Quotient.inductionOn q fun s => by
      cases s with
      | inl x => exact F.map_zero_left x
      | inr y => exact G.map_zero_left y
    map_one_left := fun q => Quotient.inductionOn q fun s => by
      cases s with
      | inl x => exact F.map_one_left x
      | inr y => exact G.map_one_left y
    prop' := fun t q hq => by
      rw [Set.mem_singleton_iff] at hq
      subst hq
      exact F.prop' t X.pt rfl
  }⟩

/-! ## Part 1: Reduced Suspension–Loop Adjunction `Σ ⊣ Ω` -/

private lemma suspAdj_left_inv {Y Z : PointedSpace} (f : PointedMap (ReducedSusp Y) Z) :
    suspAdjFrom (suspAdjTo f) = f :=
  pointedMap_ext fun q => Quotient.inductionOn q fun _ => rfl

private lemma suspAdj_right_inv {Y Z : PointedSpace} (g : PointedMap Y (LoopSpacePt Z)) :
    suspAdjTo (suspAdjFrom g) = g :=
  pointedMap_ext fun _ => Path.ext (funext fun _ => rfl)

private lemma suspAdjTo_homotopic {Y Z : PointedSpace}
    {f₁ f₂ : PointedMap (ReducedSusp Y) Z} (H : PointedHomotopic f₁ f₂) :
    PointedHomotopic (suspAdjTo f₁) (suspAdjTo f₂) :=
  H.elim fun F =>
    ⟨{ toFun := fun p =>
        ({ toContinuousMap :=
            ⟨fun s => F (p.1, suspMk Y s p.2),
             F.continuous.comp (continuous_const.prodMk
               (continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)))⟩
           source' := by
             change F (p.1, suspMk Y 0 p.2) = Z.pt
             have h0 : suspMk Y 0 p.2 = (ReducedSusp Y).pt :=
               Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)
             rw [h0]
             exact (F.prop' p.1 (ReducedSusp Y).pt rfl).trans f₁.map_pt
           target' := by
             change F (p.1, suspMk Y 1 p.2) = Z.pt
             have h1 : suspMk Y 1 p.2 = (ReducedSusp Y).pt :=
               Quotient.sound (Or.inr ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩)
             rw [h1]
             exact (F.prop' p.1 (ReducedSusp Y).pt rfl).trans f₁.map_pt } : Path Z.pt Z.pt)
       continuous_toFun := by
         change Continuous (fun p : I × Y.carrier => ({ toContinuousMap := _, source' := _, target' := _ } : Path Z.pt Z.pt))
         rw [continuous_induced_rng]
         exact ContinuousMap.continuous_of_continuous_uncurry _
           (F.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
             (continuous_quotient_mk'.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))))
       map_zero_left := fun y => Path.ext (funext fun s => F.map_zero_left (suspMk Y s y))
       map_one_left := fun y => Path.ext (funext fun s => F.map_one_left (suspMk Y s y))
       prop' := fun t y hy => by
         rw [Set.mem_singleton_iff] at hy
         subst hy
         refine Path.ext (funext fun s => ?_)
         have hy' : suspMk Y s Y.pt = (ReducedSusp Y).pt :=
           Quotient.sound (Or.inr ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩)
         change F (t, suspMk Y s Y.pt) = f₁.toFun (suspMk Y s Y.pt)
         rw [hy']
         exact F.prop' t (ReducedSusp Y).pt rfl }⟩

private lemma suspAdjFrom_homotopic {Y Z : PointedSpace}
    {g₁ g₂ : PointedMap Y (LoopSpacePt Z)} (H : PointedHomotopic g₁ g₂) :
    PointedHomotopic (suspAdjFrom g₁) (suspAdjFrom g₂) := by
  refine H.elim fun G => ?_
  have hbase : ∀ (t : I) (r : I × Y.carrier), SuspBase Y r → loopEval (G (t, r.2)) r.1 = Z.pt := by
    intro t r hr
    rcases hr with h0 | h1 | hy
    · rw [h0]; exact (G (t, r.2)).source
    · rw [h1]; exact (G (t, r.2)).target
    · rw [hy]
      have hG : G (t, Y.pt) = g₁.toFun Y.pt := G.prop' t Y.pt rfl
      rw [hG, g₁.map_pt]; rfl
  have hrel : ∀ (t : I) (p q : I × Y.carrier), suspRel Y p q →
      loopEval (G (t, p.2)) p.1 = loopEval (G (t, q.2)) q.1 := by
    intro t p q hpq
    rcases hpq with rfl | ⟨hp, hq⟩
    · rfl
    · exact (hbase t p hp).trans (hbase t q hq).symm
  have hcont : Continuous (fun p : I × (ReducedSusp Y).carrier =>
      Quotient.lift (fun r : I × Y.carrier => loopEval (G (p.1, r.2)) r.1) (hrel p.1) p.2) := by
    let φ : I × Y.carrier → C(I, Z.carrier) :=
      fun r => ⟨fun t => loopEval (G (t, r.2)) r.1,
        continuous_eval.comp
          ((continuous_induced_dom.comp (G.continuous.comp (continuous_id.prodMk continuous_const))).prodMk
            continuous_const)⟩
    have hφ_cont : Continuous φ :=
      ContinuousMap.continuous_of_continuous_uncurry _
        (continuous_eval.comp
          ((continuous_induced_dom.comp
            (G.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))).prodMk
            (continuous_fst.comp continuous_fst)))
    have hφ_lift : Continuous (@Quotient.lift _ _ (suspSetoid Y) φ (fun p q hpq => ContinuousMap.ext fun t => hrel t p q hpq)) :=
      continuous_quot_lift _ hφ_cont
    have heq : (fun p : I × (ReducedSusp Y).carrier =>
        @Quotient.lift _ _ (suspSetoid Y) (fun r : I × Y.carrier => loopEval (G (p.1, r.2)) r.1) (hrel p.1) p.2) =
        fun p => (@Quotient.lift _ _ (suspSetoid Y) φ (fun a b hab => ContinuousMap.ext fun t => hrel t a b hab) p.2) p.1 := by
      funext ⟨t, q⟩
      exact Quotient.inductionOn q fun _ => rfl
    rw [heq]
    exact continuous_eval.comp ((hφ_lift.comp continuous_snd).prodMk continuous_fst)
  exact ⟨{
    toFun := fun p => Quotient.lift (fun r : I × Y.carrier => loopEval (G (p.1, r.2)) r.1) (hrel p.1) p.2
    continuous_toFun := hcont
    map_zero_left := fun q => Quotient.inductionOn q fun r => by
      have hG : G (0, r.2) = g₁.toFun r.2 := G.map_zero_left r.2
      change loopEval (G (0, r.2)) r.1 = loopEval (g₁.toFun r.2) r.1
      rw [hG]
    map_one_left := fun q => Quotient.inductionOn q fun r => by
      have hG : G (1, r.2) = g₂.toFun r.2 := G.map_one_left r.2
      change loopEval (G (1, r.2)) r.1 = loopEval (g₂.toFun r.2) r.1
      rw [hG]
    prop' := fun t q hq => by
      rw [Set.mem_singleton_iff] at hq
      subst hq
      have hG : G (t, Y.pt) = g₁.toFun Y.pt := G.prop' t Y.pt rfl
      change loopEval (G (t, Y.pt)) 0 = loopEval (g₁.toFun Y.pt) 0
      rw [hG]
  }⟩

private def suspAdjEquiv (Y Z : PointedSpace) :
    PointedHomotopyClasses (ReducedSusp Y) Z ≃ PointedHomotopyClasses Y (LoopSpacePt Z) where
  toFun := Quotient.lift (fun f => pointedClass (suspAdjTo f)) fun _ _ h =>
    Quotient.sound (suspAdjTo_homotopic h)
  invFun := Quotient.lift (fun g => pointedClass (suspAdjFrom g)) fun _ _ h =>
    Quotient.sound (suspAdjFrom_homotopic h)
  left_inv := fun q => Quotient.inductionOn q fun f => by
    change pointedClass (suspAdjFrom (suspAdjTo f)) = pointedClass f
    rw [suspAdj_left_inv]
  right_inv := fun q => Quotient.inductionOn q fun g => by
    change pointedClass (suspAdjTo (suspAdjFrom g)) = pointedClass g
    rw [suspAdj_right_inv]

private lemma susp_triangle_left (Y : PointedSpace) :
    (suspCounit (ReducedSusp Y)).comp (suspMap (suspUnit Y)) = PointedMap.id (ReducedSusp Y) :=
  pointedMap_ext fun q => Quotient.inductionOn q fun _ => rfl

private lemma susp_triangle_right (X : PointedSpace) :
    (loopMap (suspCounit X)).comp (suspUnit (LoopSpacePt X)) = PointedMap.id (LoopSpacePt X) :=
  pointedMap_ext fun _ => Path.ext (funext fun _ => rfl)

/-! ## Part 3: Yoneda Detection for Co-H-Spaces and Homotopy Co-Groups -/

private lemma postCompClass_id {X Z : PointedSpace} (a : PointedHomotopyClasses X Z) :
    postCompClass (PointedMap.id Z) a = a :=
  Quotient.inductionOn a fun f => by
    change pointedClass ((PointedMap.id Z).comp f) = pointedClass f
    rw [pointedMap_id_comp]

private lemma postCompClass_comp {X Z W V : PointedSpace}
    (k : PointedMap W V) (h : PointedMap Z W) (a : PointedHomotopyClasses X Z) :
    postCompClass (k.comp h) a = postCompClass k (postCompClass h a) :=
  Quotient.inductionOn a fun f => by
    change pointedClass ((k.comp h).comp f) = pointedClass (k.comp (h.comp f))
    rw [pointedMap_comp_assoc]

private lemma postCompClass_const {X Z W : PointedSpace} (h : PointedMap Z W) :
    postCompClass h (constClass X Z) = constClass X W := by
  change pointedClass (h.comp (PointedMap.const X Z)) = pointedClass (PointedMap.const X W)
  rw [pointedMap_comp_const]

private lemma pointedClass_exact {X Y : PointedSpace} {f g : PointedMap X Y}
    (h : pointedClass f = pointedClass g) : PointedHomotopic f g :=
  Quotient.exact h

private lemma coHSpace_iff_naturalUnitalMagma (X : PointedSpace) :
    Nonempty (CoHSpace X) ↔ Nonempty (NaturalUnitalMagma X) := by
  constructor
  · rintro ⟨C⟩
    refine ⟨{
      mul := fun Z => Quotient.lift₂ (fun f g => pointedClass ((wedgeCod f g).comp C.comul))
        (fun _ _ _ _ hf hg => Quotient.sound
          (pointedHomotopic_comp_right (wedgeCod_homotopic hf hg) C.comul))
      one_mul := fun Z a => Quotient.inductionOn a fun f => by
        change pointedClass ((wedgeCod (PointedMap.const X Z) f).comp C.comul) = pointedClass f
        have h1 : wedgeCod (PointedMap.const X Z) f = f.comp (wedgeProj₂ X X) := by
          rw [wedgeProj₂, comp_wedgeCod, pointedMap_comp_const, pointedMap_comp_id]
        rw [h1, pointedMap_comp_assoc]
        exact Quotient.sound ((pointedHomotopic_comp_left f C.counit_right).trans
          (by rw [pointedMap_comp_id]; exact ContinuousMap.HomotopicRel.refl _))
      mul_one := fun Z a => Quotient.inductionOn a fun f => by
        change pointedClass ((wedgeCod f (PointedMap.const X Z)).comp C.comul) = pointedClass f
        have h1 : wedgeCod f (PointedMap.const X Z) = f.comp (wedgeProj₁ X X) := by
          rw [wedgeProj₁, comp_wedgeCod, pointedMap_comp_id, pointedMap_comp_const]
        rw [h1, pointedMap_comp_assoc]
        exact Quotient.sound ((pointedHomotopic_comp_left f C.counit_left).trans
          (by rw [pointedMap_comp_id]; exact ContinuousMap.HomotopicRel.refl _))
      natural := fun h a b => Quotient.inductionOn₂ a b fun f g => by
        change pointedClass (h.comp ((wedgeCod f g).comp C.comul)) =
          pointedClass ((wedgeCod (h.comp f) (h.comp g)).comp C.comul)
        rw [← pointedMap_comp_assoc, comp_wedgeCod]
    }⟩
  · rintro ⟨M⟩
    rcases Quotient.exists_rep (M.mul (WedgeSum X X) (pointedClass (wedgeInl X X)) (pointedClass (wedgeInr X X)))
      with ⟨μ, hμ⟩
    change pointedClass μ = _ at hμ
    have hleft : PointedHomotopic ((wedgeProj₁ X X).comp μ) (PointedMap.id X) := by
      apply pointedClass_exact
      change postCompClass (wedgeProj₁ X X) (pointedClass μ) = pointedClass (PointedMap.id X)
      rw [hμ, M.natural]
      change M.mul X (pointedClass ((wedgeProj₁ X X).comp (wedgeInl X X)))
        (pointedClass ((wedgeProj₁ X X).comp (wedgeInr X X))) = pointedClass (PointedMap.id X)
      rw [wedgeProj₁, wedgeCod_comp_inl, wedgeCod_comp_inr]
      exact M.mul_one X (pointedClass (PointedMap.id X))
    have hright : PointedHomotopic ((wedgeProj₂ X X).comp μ) (PointedMap.id X) := by
      apply pointedClass_exact
      change postCompClass (wedgeProj₂ X X) (pointedClass μ) = pointedClass (PointedMap.id X)
      rw [hμ, M.natural]
      change M.mul X (pointedClass ((wedgeProj₂ X X).comp (wedgeInl X X)))
        (pointedClass ((wedgeProj₂ X X).comp (wedgeInr X X))) = pointedClass (PointedMap.id X)
      rw [wedgeProj₂, wedgeCod_comp_inl, wedgeCod_comp_inr]
      exact M.one_mul X (pointedClass (PointedMap.id X))
    exact ⟨⟨μ, hleft, hright⟩⟩

private lemma homotopyCoGroup_iff_naturalGroupStructure (X : PointedSpace) :
    Nonempty (HomotopyCoGroup X) ↔ Nonempty (NaturalGroupStructure X) := by
  constructor
  · rintro ⟨G⟩
    refine ⟨{
      mul := fun Z => Quotient.lift₂ (fun f g => pointedClass ((wedgeCod f g).comp G.comul))
        (fun _ _ _ _ hf hg => Quotient.sound
          (pointedHomotopic_comp_right (wedgeCod_homotopic hf hg) G.comul))
      one_mul := fun Z a => Quotient.inductionOn a fun f => by
        change pointedClass ((wedgeCod (PointedMap.const X Z) f).comp G.comul) = pointedClass f
        have h1 : wedgeCod (PointedMap.const X Z) f = f.comp (wedgeProj₂ X X) := by
          rw [wedgeProj₂, comp_wedgeCod, pointedMap_comp_const, pointedMap_comp_id]
        rw [h1, pointedMap_comp_assoc]
        exact Quotient.sound ((pointedHomotopic_comp_left f G.counit_right).trans
          (by rw [pointedMap_comp_id]; exact ContinuousMap.HomotopicRel.refl _))
      mul_one := fun Z a => Quotient.inductionOn a fun f => by
        change pointedClass ((wedgeCod f (PointedMap.const X Z)).comp G.comul) = pointedClass f
        have h1 : wedgeCod f (PointedMap.const X Z) = f.comp (wedgeProj₁ X X) := by
          rw [wedgeProj₁, comp_wedgeCod, pointedMap_comp_id, pointedMap_comp_const]
        rw [h1, pointedMap_comp_assoc]
        exact Quotient.sound ((pointedHomotopic_comp_left f G.counit_left).trans
          (by rw [pointedMap_comp_id]; exact ContinuousMap.HomotopicRel.refl _))
      natural := fun h a b => Quotient.inductionOn₂ a b fun f g => by
        change pointedClass (h.comp ((wedgeCod f g).comp G.comul)) =
          pointedClass ((wedgeCod (h.comp f) (h.comp g)).comp G.comul)
        rw [← pointedMap_comp_assoc, comp_wedgeCod]
      mul_assoc := fun Z a b c => Quotient.inductionOn₃ a b c fun f g h => by
        change pointedClass ((wedgeCod ((wedgeCod f g).comp G.comul) h).comp G.comul) =
          pointedClass ((wedgeCod f ((wedgeCod g h).comp G.comul)).comp G.comul)
        have hL : (wedgeCod ((wedgeCod f g).comp G.comul) h).comp G.comul =
            (wedgeCod f (wedgeCod g h)).comp
              ((wedgeAssoc X X X).comp ((wedgeMap G.comul (PointedMap.id X)).comp G.comul)) := by
          rw [← pointedMap_comp_assoc, ← pointedMap_comp_assoc]
          congr 1
          apply pointedMap_ext
          intro q
          refine Quotient.inductionOn q fun s => ?_
          cases s with
          | inl x =>
            change (wedgeCod f g).toFun (G.comul.toFun x) =
              (wedgeCod f (wedgeCod g h)).toFun ((wedgeAssoc X X X).toFun (wedgeInl (WedgeSum X X) X |>.toFun (G.comul.toFun x)))
            generalize G.comul.toFun x = q'
            exact Quotient.inductionOn q' fun s' => by cases s' <;> rfl
          | inr x => rfl
        have hR : (wedgeCod f ((wedgeCod g h).comp G.comul)).comp G.comul =
            (wedgeCod f (wedgeCod g h)).comp ((wedgeMap (PointedMap.id X) G.comul).comp G.comul) := by
          rw [← pointedMap_comp_assoc]
          congr 1
          apply pointedMap_ext
          intro q
          refine Quotient.inductionOn q fun s => ?_
          cases s with
          | inl x => rfl
          | inr x => rfl
        rw [hL, hR]
        exact Quotient.sound (pointedHomotopic_comp_left _ G.coassoc)
      inv := fun Z => Quotient.lift (fun f => pointedClass (f.comp G.coinv))
        (fun _ _ hf => Quotient.sound (pointedHomotopic_comp_right hf G.coinv))
      inv_mul_cancel := fun Z a => Quotient.inductionOn a fun f => by
        change pointedClass ((wedgeCod (f.comp G.coinv) f).comp G.comul) = constClass X Z
        have h1 : (wedgeCod (f.comp G.coinv) f).comp G.comul =
            f.comp ((wedgeFold X).comp ((wedgeMap G.coinv (PointedMap.id X)).comp G.comul)) := by
          rw [← pointedMap_comp_assoc, ← pointedMap_comp_assoc]
          congr 1
          apply pointedMap_ext
          intro q
          exact Quotient.inductionOn q fun s => by cases s <;> rfl
        rw [h1]
        exact Quotient.sound ((pointedHomotopic_comp_left f G.coinv_left).trans
          (by rw [pointedMap_comp_const]; exact ContinuousMap.HomotopicRel.refl _))
      mul_inv_cancel := fun Z a => Quotient.inductionOn a fun f => by
        change pointedClass ((wedgeCod f (f.comp G.coinv)).comp G.comul) = constClass X Z
        have h1 : (wedgeCod f (f.comp G.coinv)).comp G.comul =
            f.comp ((wedgeFold X).comp ((wedgeMap (PointedMap.id X) G.coinv).comp G.comul)) := by
          rw [← pointedMap_comp_assoc, ← pointedMap_comp_assoc]
          congr 1
          apply pointedMap_ext
          intro q
          exact Quotient.inductionOn q fun s => by cases s <;> rfl
        rw [h1]
        exact Quotient.sound ((pointedHomotopic_comp_left f G.coinv_right).trans
          (by rw [pointedMap_comp_const]; exact ContinuousMap.HomotopicRel.refl _))
    }⟩
  · rintro ⟨G⟩
    rcases Quotient.exists_rep (G.mul (WedgeSum X X) (pointedClass (wedgeInl X X)) (pointedClass (wedgeInr X X)))
      with ⟨μ, hμ⟩
    rcases Quotient.exists_rep (G.inv X (pointedClass (PointedMap.id X))) with ⟨ι, hι⟩
    change pointedClass μ = _ at hμ
    change pointedClass ι = _ at hι
    have hleft : PointedHomotopic ((wedgeProj₁ X X).comp μ) (PointedMap.id X) := by
      apply pointedClass_exact
      change postCompClass (wedgeProj₁ X X) (pointedClass μ) = pointedClass (PointedMap.id X)
      rw [hμ, G.natural]
      change G.mul X (pointedClass ((wedgeProj₁ X X).comp (wedgeInl X X)))
        (pointedClass ((wedgeProj₁ X X).comp (wedgeInr X X))) = pointedClass (PointedMap.id X)
      rw [wedgeProj₁, wedgeCod_comp_inl, wedgeCod_comp_inr]
      exact G.mul_one X (pointedClass (PointedMap.id X))
    have hright : PointedHomotopic ((wedgeProj₂ X X).comp μ) (PointedMap.id X) := by
      apply pointedClass_exact
      change postCompClass (wedgeProj₂ X X) (pointedClass μ) = pointedClass (PointedMap.id X)
      rw [hμ, G.natural]
      change G.mul X (pointedClass ((wedgeProj₂ X X).comp (wedgeInl X X)))
        (pointedClass ((wedgeProj₂ X X).comp (wedgeInr X X))) = pointedClass (PointedMap.id X)
      rw [wedgeProj₂, wedgeCod_comp_inl, wedgeCod_comp_inr]
      exact G.one_mul X (pointedClass (PointedMap.id X))
    have hcoassoc : PointedHomotopic
        ((wedgeAssoc X X X).comp ((wedgeMap μ (PointedMap.id X)).comp μ))
        ((wedgeMap (PointedMap.id X) μ).comp μ) := by
      apply pointedClass_exact
      let W := WedgeSum X (WedgeSum X X)
      let i₁ : PointedMap X W := wedgeInl X (WedgeSum X X)
      let i₂ : PointedMap X W := (wedgeInr X (WedgeSum X X)).comp (wedgeInl X X)
      let i₃ : PointedMap X W := (wedgeInr X (WedgeSum X X)).comp (wedgeInr X X)
      have hL : pointedClass ((wedgeAssoc X X X).comp ((wedgeMap μ (PointedMap.id X)).comp μ)) =
          G.mul W (G.mul W (pointedClass i₁) (pointedClass i₂)) (pointedClass i₃) := by
        change postCompClass ((wedgeAssoc X X X).comp (wedgeMap μ (PointedMap.id X))) (pointedClass μ) = _
        rw [hμ, G.natural]
        congr 1
        · change postCompClass (wedgeCod i₁ i₂) (pointedClass μ) = _
          rw [hμ, G.natural]
          change G.mul W (pointedClass ((wedgeCod i₁ i₂).comp (wedgeInl X X)))
            (pointedClass ((wedgeCod i₁ i₂).comp (wedgeInr X X))) = _
          rw [wedgeCod_comp_inl, wedgeCod_comp_inr]
      have hR : pointedClass ((wedgeMap (PointedMap.id X) μ).comp μ) =
          G.mul W (pointedClass i₁) (G.mul W (pointedClass i₂) (pointedClass i₃)) := by
        change postCompClass (wedgeMap (PointedMap.id X) μ) (pointedClass μ) = _
        rw [hμ, G.natural]
        congr 1
        · change postCompClass (wedgeInr X (WedgeSum X X)) (pointedClass μ) = _
          rw [hμ, G.natural]
          rfl
      rw [hL, hR, G.mul_assoc]
    have hcoinv_left : PointedHomotopic
        ((wedgeFold X).comp ((wedgeMap ι (PointedMap.id X)).comp μ))
        (PointedMap.const X X) := by
      apply pointedClass_exact
      change postCompClass ((wedgeFold X).comp (wedgeMap ι (PointedMap.id X))) (pointedClass μ) =
        constClass X X
      rw [hμ, G.natural]
      have h1 : postCompClass ((wedgeFold X).comp (wedgeMap ι (PointedMap.id X))) (pointedClass (wedgeInl X X)) =
          pointedClass ι := by
        change pointedClass (((wedgeFold X).comp (wedgeMap ι (PointedMap.id X))).comp (wedgeInl X X)) = _
        congr 1
      have h2 : postCompClass ((wedgeFold X).comp (wedgeMap ι (PointedMap.id X))) (pointedClass (wedgeInr X X)) =
          pointedClass (PointedMap.id X) := by
        change pointedClass (((wedgeFold X).comp (wedgeMap ι (PointedMap.id X))).comp (wedgeInr X X)) = _
        congr 1
      rw [h1, h2, hι]
      exact G.inv_mul_cancel X (pointedClass (PointedMap.id X))
    have hcoinv_right : PointedHomotopic
        ((wedgeFold X).comp ((wedgeMap (PointedMap.id X) ι).comp μ))
        (PointedMap.const X X) := by
      apply pointedClass_exact
      change postCompClass ((wedgeFold X).comp (wedgeMap (PointedMap.id X) ι)) (pointedClass μ) =
        constClass X X
      rw [hμ, G.natural]
      have h1 : postCompClass ((wedgeFold X).comp (wedgeMap (PointedMap.id X) ι)) (pointedClass (wedgeInl X X)) =
          pointedClass (PointedMap.id X) := by
        change pointedClass (((wedgeFold X).comp (wedgeMap (PointedMap.id X) ι)).comp (wedgeInl X X)) = _
        congr 1
      have h2 : postCompClass ((wedgeFold X).comp (wedgeMap (PointedMap.id X) ι)) (pointedClass (wedgeInr X X)) =
          pointedClass ι := by
        change pointedClass (((wedgeFold X).comp (wedgeMap (PointedMap.id X) ι)).comp (wedgeInr X X)) = _
        congr 1
      rw [h1, h2, hι]
      exact G.mul_inv_cancel X (pointedClass (PointedMap.id X))
    exact ⟨{ comul := μ, counit_left := hleft, counit_right := hright,
             coassoc := hcoassoc, coinv := ι,
             coinv_left := hcoinv_left, coinv_right := hcoinv_right }⟩

/-! ## Part 2: Every Space Pointed Homotopy Equivalent to `Σ Y` is a Homotopy Co-Group -/

private def asPath {Z : PointedSpace} (γ : (LoopSpacePt Z).carrier) : Path Z.pt Z.pt := γ

private lemma pointedClass_eq {X Y : PointedSpace} {f g : PointedMap X Y}
    (h : PointedHomotopic f g) : pointedClass f = pointedClass g :=
  Quotient.sound h

private noncomputable def loopMul {Y Z : PointedSpace} (f g : PointedMap Y (LoopSpacePt Z)) :
    PointedMap Y (LoopSpacePt Z) where
  toFun :=
    ⟨fun y => (asPath (f.toFun y)).trans (asPath (g.toFun y)), by
      change Continuous (fun y : Y.carrier => (asPath (f.toFun y)).trans (asPath (g.toFun y)))
      rw [continuous_induced_rng]
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      let F1 : Y.carrier × I → Z.carrier := fun p =>
        loopEval (f.toFun p.1) (Set.projIcc 0 1 zero_le_one (2 * (p.2 : ℝ)))
      let F2 : Y.carrier × I → Z.carrier := fun p =>
        loopEval (g.toFun p.1) (Set.projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1))
      have hF1 : Continuous F1 :=
        continuous_eval.comp
          ((continuous_induced_dom.comp (f.toFun.continuous.comp continuous_fst)).prodMk
            ((continuous_projIcc (h := zero_le_one)).comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
      have hF2 : Continuous F2 :=
        continuous_eval.comp
          ((continuous_induced_dom.comp (g.toFun.continuous.comp continuous_fst)).prodMk
            ((continuous_projIcc (h := zero_le_one)).comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)))
      have heq : (fun p : Y.carrier × I => ((asPath (f.toFun p.1)).trans (asPath (g.toFun p.1))) p.2) =
          fun p => if (p.2 : ℝ) ≤ 1 / 2 then F1 p else F2 p := by
        funext ⟨y, t⟩
        simp only [Path.trans_apply, F1, F2]
        split_ifs with h
        · exact congrArg (asPath (f.toFun y)) (Set.projIcc_of_mem zero_le_one ⟨by linarith [t.2.1], by linarith⟩).symm
        · exact congrArg (asPath (g.toFun y)) (Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith [t.2.2]⟩).symm
      change Continuous (fun p : Y.carrier × I => ((asPath (f.toFun p.1)).trans (asPath (g.toFun p.1))) p.2)
      rw [heq]
      refine Continuous.if_le hF1 hF2 (continuous_subtype_val.comp continuous_snd) continuous_const ?_
      intro ⟨y, t⟩ ht
      simp only [F1, F2]
      have h1 : Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)) = 1 := by
        apply Subtype.ext; rw [ht]; norm_num
      have h2 : Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1) = 0 := by
        apply Subtype.ext; rw [ht]; norm_num
      rw [h1, h2]
      exact (asPath (f.toFun y)).target.trans (asPath (g.toFun y)).source.symm⟩
  map_pt := Path.ext (funext fun t => by
    change ((asPath (f.toFun Y.pt)).trans (asPath (g.toFun Y.pt))) t = Z.pt
    rw [Path.trans_apply]
    split_ifs <;> simp [asPath, f.map_pt, g.map_pt] <;> rfl)

private def loopInv {Y Z : PointedSpace} (f : PointedMap Y (LoopSpacePt Z)) :
    PointedMap Y (LoopSpacePt Z) where
  toFun :=
    ⟨fun y => (asPath (f.toFun y)).symm, by
      change Continuous (fun y : Y.carrier => (asPath (f.toFun y)).symm)
      rw [continuous_induced_rng]
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      have hsymm : Continuous (fun t : I => unitInterval.symm t) :=
        Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
      exact continuous_eval.comp
        ((continuous_induced_dom.comp (f.toFun.continuous.comp continuous_fst)).prodMk
          (hsymm.comp continuous_snd))⟩
  map_pt := Path.ext (funext fun t => by
    change (asPath (f.toFun Y.pt)).symm t = Z.pt
    rw [Path.symm_apply]
    change loopEval (f.toFun Y.pt) _ = Z.pt
    rw [f.map_pt]; rfl)

private lemma loopMul_homotopic {Y Z : PointedSpace}
    {f₁ f₂ g₁ g₂ : PointedMap Y (LoopSpacePt Z)}
    (Hf : PointedHomotopic f₁ f₂) (Hg : PointedHomotopic g₁ g₂) :
    PointedHomotopic (loopMul f₁ g₁) (loopMul f₂ g₂) := by
  refine Hf.elim fun F => Hg.elim fun G => ?_
  refine ⟨{
    toFun := fun p => (asPath (F p)).trans (asPath (G p))
    continuous_toFun := by
      change Continuous (fun p : I × Y.carrier => (asPath (F p)).trans (asPath (G p)))
      rw [continuous_induced_rng]
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      let F1 : (I × Y.carrier) × I → Z.carrier := fun p =>
        loopEval (F p.1) (Set.projIcc 0 1 zero_le_one (2 * (p.2 : ℝ)))
      let F2 : (I × Y.carrier) × I → Z.carrier := fun p =>
        loopEval (G p.1) (Set.projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1))
      have hFcont : Continuous (fun p : I × Y.carrier => (asPath (F p)).toContinuousMap) :=
        continuous_induced_dom.comp F.continuous
      have hGcont : Continuous (fun p : I × Y.carrier => (asPath (G p)).toContinuousMap) :=
        continuous_induced_dom.comp G.continuous
      have hF1 : Continuous F1 :=
        continuous_eval.comp
          ((hFcont.comp continuous_fst).prodMk
            ((continuous_projIcc (h := zero_le_one)).comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
      have hF2 : Continuous F2 :=
        continuous_eval.comp
          ((hGcont.comp continuous_fst).prodMk
            ((continuous_projIcc (h := zero_le_one)).comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)))
      have heq : (fun p : (I × Y.carrier) × I => ((asPath (F p.1)).trans (asPath (G p.1))) p.2) =
          fun p => if (p.2 : ℝ) ≤ 1 / 2 then F1 p else F2 p := by
        funext ⟨p, t⟩
        simp only [Path.trans_apply, F1, F2]
        split_ifs with h
        · exact congrArg (asPath (F p)) (Set.projIcc_of_mem zero_le_one ⟨by linarith [t.2.1], by linarith⟩).symm
        · exact congrArg (asPath (G p)) (Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith [t.2.2]⟩).symm
      change Continuous (fun p : (I × Y.carrier) × I => ((asPath (F p.1)).trans (asPath (G p.1))) p.2)
      rw [heq]
      refine Continuous.if_le hF1 hF2 (continuous_subtype_val.comp continuous_snd) continuous_const ?_
      intro ⟨p, t⟩ ht
      simp only [F1, F2]
      have h1 : Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)) = 1 := by apply Subtype.ext; rw [ht]; norm_num
      have h2 : Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1) = 0 := by apply Subtype.ext; rw [ht]; norm_num
      rw [h1, h2]
      exact (asPath (F p)).target.trans (asPath (G p)).source.symm
    map_zero_left := fun y => by
      have hF : F (0, y) = f₁.toFun y := F.map_zero_left y
      have hG : G (0, y) = g₁.toFun y := G.map_zero_left y
      change (asPath (F (0, y))).trans (asPath (G (0, y))) = (asPath (f₁.toFun y)).trans (asPath (g₁.toFun y))
      rw [hF, hG]
    map_one_left := fun y => by
      have hF : F (1, y) = f₂.toFun y := F.map_one_left y
      have hG : G (1, y) = g₂.toFun y := G.map_one_left y
      change (asPath (F (1, y))).trans (asPath (G (1, y))) = (asPath (f₂.toFun y)).trans (asPath (g₂.toFun y))
      rw [hF, hG]
    prop' := fun t y hy => by
      rw [Set.mem_singleton_iff] at hy; subst hy
      have hF : F (t, Y.pt) = f₁.toFun Y.pt := F.prop' t Y.pt rfl
      have hG : G (t, Y.pt) = g₁.toFun Y.pt := G.prop' t Y.pt rfl
      change (asPath (F (t, Y.pt))).trans (asPath (G (t, Y.pt))) = (asPath (f₁.toFun Y.pt)).trans (asPath (g₁.toFun Y.pt))
      rw [hF, hG]
  }⟩

private lemma loopInv_homotopic {Y Z : PointedSpace}
    {f₁ f₂ : PointedMap Y (LoopSpacePt Z)} (Hf : PointedHomotopic f₁ f₂) :
    PointedHomotopic (loopInv f₁) (loopInv f₂) :=
  Hf.elim fun F =>
    ⟨{ toFun := fun p => (asPath (F p)).symm
       continuous_toFun := by
         change Continuous (fun p : I × Y.carrier => (asPath (F p)).symm)
         rw [continuous_induced_rng]
         have hsymm : Continuous (fun t : I => unitInterval.symm t) :=
           Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
         exact ContinuousMap.continuous_of_continuous_uncurry _
           (continuous_eval.comp
             ((continuous_induced_dom.comp (F.continuous.comp continuous_fst)).prodMk
               (hsymm.comp continuous_snd)))
       map_zero_left := fun y => congrArg Path.symm (F.map_zero_left y)
       map_one_left := fun y => congrArg Path.symm (F.map_one_left y)
       prop' := fun t y hy => congrArg Path.symm (F.prop' t y hy) }⟩

private lemma loop_one_mul {Y Z : PointedSpace} (f : PointedMap Y (LoopSpacePt Z)) :
    PointedHomotopic (loopMul (PointedMap.const Y (LoopSpacePt Z)) f) f := by
  -- Reparametrization τ(s, t) = projI ((2*t - (1 - s)) / (1 + s))
  let τ : I × I → I := fun p =>
    Set.projIcc 0 1 zero_le_one ((2 * (p.2 : ℝ) - (1 - (p.1 : ℝ))) / (1 + (p.1 : ℝ)))
  have hτ_cont : Continuous τ :=
    continuous_projIcc.comp
      (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).div
        (continuous_const.add (continuous_subtype_val.comp continuous_fst))
        (fun p => by linarith [p.1.2.1]))
  refine ⟨{
    toFun := fun p =>
      ({ toContinuousMap :=
          ⟨fun t => loopEval (f.toFun p.2) (τ (p.1, t)),
           continuous_eval.comp
             ((continuous_induced_dom.comp (f.toFun.continuous.comp continuous_const)).prodMk
               (hτ_cont.comp (continuous_const.prodMk continuous_id)))⟩
         source' := by
           have h0 : τ (p.1, 0) = 0 := by
             apply Subtype.ext
             dsimp only [τ]
             have h0c : ((0 : I) : ℝ) = 0 := rfl
             rw [h0c, Set.projIcc_of_le_left]
             have h1 : (0 : ℝ) ≤ p.1 := p.1.2.1
             have h2 : (p.1 : ℝ) ≤ 1 := p.1.2.2
             exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
           change loopEval (f.toFun p.2) (τ (p.1, 0)) = Z.pt
           rw [h0]; exact (f.toFun p.2).source
         target' := by
           have h1 : τ (p.1, 1) = 1 := by
             apply Subtype.ext
             dsimp only [τ]
             have h1c : ((1 : I) : ℝ) = 1 := rfl
             have hd : (1 : ℝ) + (p.1 : ℝ) ≠ 0 := by linarith [p.1.2.1]
             have heq : (2 * (1 : ℝ) - (1 - (p.1 : ℝ))) / (1 + (p.1 : ℝ)) = 1 := by
               field_simp [hd]; ring
             rw [h1c, heq, Set.projIcc_right]
           change loopEval (f.toFun p.2) (τ (p.1, 1)) = Z.pt
           rw [h1]; exact (f.toFun p.2).target } : Path Z.pt Z.pt)
    continuous_toFun := by
      change Continuous (fun p : I × Y.carrier => ({ toContinuousMap := _, source' := _, target' := _ } : Path Z.pt Z.pt))
      rw [continuous_induced_rng]
      exact ContinuousMap.continuous_of_continuous_uncurry _
        (continuous_eval.comp
          ((continuous_induced_dom.comp (f.toFun.continuous.comp (continuous_snd.comp continuous_fst))).prodMk
            (hτ_cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))))
    map_zero_left := fun y => Path.ext (funext fun t => by
      change loopEval (f.toFun y) (τ (0, t)) = ((Path.refl Z.pt).trans (asPath (f.toFun y))) t
      rw [Path.trans_apply]
      split_ifs with h
      · have h0 : τ (0, t) = 0 := by
          apply Subtype.ext; dsimp only [τ]
          have h0c : ((0 : I) : ℝ) = 0 := rfl
          rw [h0c, Set.projIcc_of_le_left]
          linarith
        rw [h0]; exact (asPath (f.toFun y)).source
      · congr 1; apply Subtype.ext; dsimp only [τ]
        have h0c : ((0 : I) : ℝ) = 0 := rfl
        have heq : (2 * (t : ℝ) - (1 - 0)) / (1 + 0) = 2 * (t : ℝ) - 1 := by ring
        rw [h0c, heq, Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith [t.2.2]⟩])
    map_one_left := fun y => Path.ext (funext fun t => by
      change loopEval (f.toFun y) (τ (1, t)) = loopEval (f.toFun y) t
      congr 1; apply Subtype.ext; dsimp only [τ]
      have h1c : ((1 : I) : ℝ) = 1 := rfl
      have heq : (2 * (t : ℝ) - (1 - 1)) / (1 + 1) = t := by ring
      rw [h1c, heq, Set.projIcc_of_mem zero_le_one t.2])
    prop' := fun s y hy => by
      rw [Set.mem_singleton_iff] at hy; subst hy
      refine Path.ext (funext fun t => ?_)
      change loopEval (f.toFun Y.pt) (τ (s, t)) = ((Path.refl Z.pt).trans (asPath (f.toFun Y.pt))) t
      rw [Path.trans_apply]
      split_ifs <;> simp [asPath, f.map_pt] <;> rfl
  }⟩

private lemma loop_mul_one {Y Z : PointedSpace} (f : PointedMap Y (LoopSpacePt Z)) :
    PointedHomotopic (loopMul f (PointedMap.const Y (LoopSpacePt Z))) f := by
  let τ : I × I → I := fun p =>
    Set.projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) / (1 + (p.1 : ℝ)))
  have hτ_cont : Continuous τ :=
    continuous_projIcc.comp
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).div
        (continuous_const.add (continuous_subtype_val.comp continuous_fst))
        (fun p => by linarith [p.1.2.1]))
  refine ⟨{
    toFun := fun p =>
      ({ toContinuousMap :=
          ⟨fun t => loopEval (f.toFun p.2) (τ (p.1, t)),
           continuous_eval.comp
             ((continuous_induced_dom.comp (f.toFun.continuous.comp continuous_const)).prodMk
               (hτ_cont.comp (continuous_const.prodMk continuous_id)))⟩
         source' := by
           have h0 : τ (p.1, 0) = 0 := by
             apply Subtype.ext; dsimp only [τ]; norm_num
           change loopEval (f.toFun p.2) (τ (p.1, 0)) = Z.pt
           rw [h0]; exact (f.toFun p.2).source
         target' := by
           have h1 : τ (p.1, 1) = 1 := by
             apply Subtype.ext; dsimp only [τ]
             have h1c : ((1 : I) : ℝ) = 1 := rfl
             rw [h1c, Set.projIcc_of_right_le]
             have hle : (1 : ℝ) + (p.1 : ℝ) ≤ 2 := by linarith [p.1.2.2]
             have hpos : (0 : ℝ) < 1 + (p.1 : ℝ) := by linarith [p.1.2.1]
             rw [le_div_iff₀ hpos]; linarith
           change loopEval (f.toFun p.2) (τ (p.1, 1)) = Z.pt
           rw [h1]; exact (f.toFun p.2).target } : Path Z.pt Z.pt)
    continuous_toFun := by
      change Continuous (fun p : I × Y.carrier => ({ toContinuousMap := _, source' := _, target' := _ } : Path Z.pt Z.pt))
      rw [continuous_induced_rng]
      exact ContinuousMap.continuous_of_continuous_uncurry _
        (continuous_eval.comp
          ((continuous_induced_dom.comp (f.toFun.continuous.comp (continuous_snd.comp continuous_fst))).prodMk
            (hτ_cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))))
    map_zero_left := fun y => Path.ext (funext fun t => by
      change loopEval (f.toFun y) (τ (0, t)) = ((asPath (f.toFun y)).trans (Path.refl Z.pt)) t
      rw [Path.trans_apply]
      split_ifs with h
      · congr 1; apply Subtype.ext; dsimp only [τ]
        have h0c : ((0 : I) : ℝ) = 0 := rfl
        have heq : 2 * (t : ℝ) / (1 + 0) = 2 * (t : ℝ) := by ring
        rw [h0c, heq, Set.projIcc_of_mem zero_le_one ⟨by linarith [t.2.1], by linarith⟩]
      · have h1 : τ (0, t) = 1 := by
          apply Subtype.ext; dsimp only [τ]
          have h0c : ((0 : I) : ℝ) = 0 := rfl
          rw [h0c, Set.projIcc_of_right_le zero_le_one (by linarith)]
          rfl
        rw [h1]; exact (asPath (f.toFun y)).target)
    map_one_left := fun y => Path.ext (funext fun t => by
      change loopEval (f.toFun y) (τ (1, t)) = loopEval (f.toFun y) t
      congr 1; apply Subtype.ext; dsimp only [τ]
      have h1c : ((1 : I) : ℝ) = 1 := rfl
      have heq : 2 * (t : ℝ) / (1 + 1) = t := by ring
      rw [h1c, heq, Set.projIcc_of_mem zero_le_one t.2])
    prop' := fun s y hy => by
      rw [Set.mem_singleton_iff] at hy; subst hy
      refine Path.ext (funext fun t => ?_)
      change loopEval (f.toFun Y.pt) (τ (s, t)) = ((asPath (f.toFun Y.pt)).trans (Path.refl Z.pt)) t
      rw [Path.trans_apply]
      split_ifs <;> simp [asPath, f.map_pt] <;> rfl
  }⟩

private lemma loop_mul_assoc {Y Z : PointedSpace}
    (f g h : PointedMap Y (LoopSpacePt Z)) :
    PointedHomotopic (loopMul (loopMul f g) h) (loopMul f (loopMul g h)) := by
  -- Reparametrization τ(s, t) mapping [0, (1+s)/4] → [0, 1/4], [(1+s)/4, (2+s)/4] → [1/4, 1/2], [(2+s)/4, 1] → [1/2, 1]
  let τ : I × I → I := fun p =>
    let s : ℝ := p.1
    let t : ℝ := p.2
    Set.projIcc 0 1 zero_le_one
      (if t ≤ (1 + s) / 4 then t / (1 + s)
       else if t ≤ (2 + s) / 4 then t - s / 4
       else (2 * t - s) / (2 - s))
  have hτ_cont : Continuous τ := by
    refine continuous_projIcc.comp ?_
    have hc1 : Continuous (fun p : I × I => (p.2 : ℝ) / (1 + (p.1 : ℝ))) :=
      (continuous_subtype_val.comp continuous_snd).div
        (continuous_const.add (continuous_subtype_val.comp continuous_fst))
        (fun p => by linarith [p.1.2.1])
    have hc2 : Continuous (fun p : I × I => (p.2 : ℝ) - (p.1 : ℝ) / 4) :=
      (continuous_subtype_val.comp continuous_snd).sub
        ((continuous_subtype_val.comp continuous_fst).div_const 4)
    have hc3 : Continuous (fun p : I × I => (2 * (p.2 : ℝ) - (p.1 : ℝ)) / (2 - (p.1 : ℝ))) :=
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
        (continuous_subtype_val.comp continuous_fst)).div
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
        (fun p => by linarith [p.1.2.2])
    have hc23 : Continuous (fun p : I × I =>
        if (p.2 : ℝ) ≤ (2 + (p.1 : ℝ)) / 4 then (p.2 : ℝ) - (p.1 : ℝ) / 4
        else (2 * (p.2 : ℝ) - (p.1 : ℝ)) / (2 - (p.1 : ℝ))) := by
      refine Continuous.if_le hc2 hc3 (continuous_subtype_val.comp continuous_snd)
        ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).div_const 4) ?_
      intro p hp
      have hd : (2 : ℝ) - (p.1 : ℝ) ≠ 0 := by linarith [p.1.2.2]
      rw [hp]; field_simp [hd]; ring
    refine Continuous.if_le hc1 hc23 (continuous_subtype_val.comp continuous_snd)
      ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).div_const 4) ?_
    intro p hp
    have hle : (p.2 : ℝ) ≤ (2 + (p.1 : ℝ)) / 4 := by linarith
    rw [if_pos hle, hp]
    have hd : (1 : ℝ) + (p.1 : ℝ) ≠ 0 := by linarith [p.1.2.1]
    field_simp [hd]; ring
  let lhs : PointedMap Y (LoopSpacePt Z) := loopMul (loopMul f g) h
  refine ⟨{
    toFun := fun p =>
      ({ toContinuousMap :=
          ⟨fun t => loopEval (lhs.toFun p.2) (τ (p.1, t)),
           continuous_eval.comp
             ((continuous_induced_dom.comp (lhs.toFun.continuous.comp continuous_const)).prodMk
               (hτ_cont.comp (continuous_const.prodMk continuous_id)))⟩
         source' := by
           have h0 : τ (p.1, 0) = 0 := by
             apply Subtype.ext; dsimp only [τ]
             have h0c : ((0 : I) : ℝ) = 0 := rfl
             have hle : (0 : ℝ) ≤ (1 + (p.1 : ℝ)) / 4 := by linarith [p.1.2.1]
             rw [h0c, if_pos hle, zero_div, Set.projIcc_left]
           change loopEval (lhs.toFun p.2) (τ (p.1, 0)) = Z.pt
           rw [h0]; exact (lhs.toFun p.2).source
         target' := by
           have h1 : τ (p.1, 1) = 1 := by
             apply Subtype.ext; dsimp only [τ]
             have h1c : ((1 : I) : ℝ) = 1 := rfl
             have hgt1 : ¬ ((1 : ℝ) ≤ (1 + (p.1 : ℝ)) / 4) := by linarith [p.1.2.2]
             have hgt2 : ¬ ((1 : ℝ) ≤ (2 + (p.1 : ℝ)) / 4) := by linarith [p.1.2.2]
             have hd : (2 : ℝ) - (p.1 : ℝ) ≠ 0 := by linarith [p.1.2.2]
             have heq : (2 * (1 : ℝ) - (p.1 : ℝ)) / (2 - (p.1 : ℝ)) = 1 := by field_simp [hd]
             rw [h1c, if_neg hgt1, if_neg hgt2, heq, Set.projIcc_right]
           change loopEval (lhs.toFun p.2) (τ (p.1, 1)) = Z.pt
           rw [h1]; exact (lhs.toFun p.2).target } : Path Z.pt Z.pt)
    continuous_toFun := by
      change Continuous (fun p : I × Y.carrier => ({ toContinuousMap := _, source' := _, target' := _ } : Path Z.pt Z.pt))
      rw [continuous_induced_rng]
      exact ContinuousMap.continuous_of_continuous_uncurry _
        (continuous_eval.comp
          ((continuous_induced_dom.comp (lhs.toFun.continuous.comp (continuous_snd.comp continuous_fst))).prodMk
            (hτ_cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))))
    map_zero_left := fun y => Path.ext (funext fun t => by
      change loopEval (lhs.toFun y) (τ (0, t)) = loopEval (lhs.toFun y) t
      congr 1; apply Subtype.ext; dsimp only [τ]
      have h0 : ((0 : I) : ℝ) = 0 := rfl
      rw [h0]
      have heq : (if (t : ℝ) ≤ (1 + 0) / 4 then (t : ℝ) / (1 + 0)
        else if (t : ℝ) ≤ (2 + 0) / 4 then (t : ℝ) - 0 / 4
        else (2 * (t : ℝ) - 0) / (2 - 0)) = t := by
        split_ifs <;> ring
      rw [heq, Set.projIcc_of_mem zero_le_one t.2])
    map_one_left := fun y => Path.ext (funext fun t => by
      change loopEval (lhs.toFun y) (τ (1, t)) =
        ((asPath (f.toFun y)).trans ((asPath (g.toFun y)).trans (asPath (h.toFun y)))) t
      have h1coe : ((1 : I) : ℝ) = 1 := rfl
      by_cases h1 : (t : ℝ) ≤ 1 / 2
      · have hτ : (τ (1, t) : ℝ) = (t : ℝ) / 2 := by
          dsimp only [τ]; rw [h1coe]
          have hle : (t : ℝ) ≤ (1 + 1) / 4 := by linarith
          rw [if_pos hle]
          have heq : (t : ℝ) / (1 + 1) = (t : ℝ) / 2 := by ring
          rw [heq, Set.projIcc_of_mem zero_le_one ⟨by linarith [t.2.1], by linarith⟩]
        change (((asPath (f.toFun y)).trans (asPath (g.toFun y))).trans (asPath (h.toFun y))) (τ (1, t)) = _
        rw [Path.trans_apply, Path.trans_apply, dif_pos h1]
        have hle1 : (τ (1, t) : ℝ) ≤ 1 / 2 := by rw [hτ]; linarith
        have hle2 : 2 * (τ (1, t) : ℝ) ≤ 1 / 2 := by rw [hτ]; linarith
        rw [dif_pos hle1, Path.trans_apply, dif_pos hle2]
        congr 1; apply Subtype.ext; change 2 * (2 * (τ (1, t) : ℝ)) = 2 * (t : ℝ); rw [hτ]; ring
      · by_cases h2 : (t : ℝ) ≤ 3 / 4
        · have hτ : (τ (1, t) : ℝ) = (t : ℝ) - 1 / 4 := by
            dsimp only [τ]; rw [h1coe]
            have hgt : ¬ ((t : ℝ) ≤ (1 + 1) / 4) := by linarith
            have hle : (t : ℝ) ≤ (2 + 1) / 4 := by linarith
            rw [if_neg hgt, if_pos hle]
            rw [Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
          change (((asPath (f.toFun y)).trans (asPath (g.toFun y))).trans (asPath (h.toFun y))) (τ (1, t)) = _
          rw [Path.trans_apply, Path.trans_apply, dif_neg h1]
          have hle1 : (τ (1, t) : ℝ) ≤ 1 / 2 := by rw [hτ]; linarith
          have hgt2 : ¬ (2 * (τ (1, t) : ℝ) ≤ 1 / 2) := by rw [hτ]; linarith
          have hle3 : 2 * (t : ℝ) - 1 ≤ 1 / 2 := by linarith
          rw [dif_pos hle1, Path.trans_apply, dif_neg hgt2, Path.trans_apply, dif_pos hle3]
          congr 1; apply Subtype.ext; change 2 * (2 * (τ (1, t) : ℝ)) - 1 = 2 * (2 * (t : ℝ) - 1); rw [hτ]; ring
        · have hτ : (τ (1, t) : ℝ) = 2 * (t : ℝ) - 1 := by
            dsimp only [τ]; rw [h1coe]
            have hgt1 : ¬ ((t : ℝ) ≤ (1 + 1) / 4) := by linarith
            have hgt2 : ¬ ((t : ℝ) ≤ (2 + 1) / 4) := by linarith
            rw [if_neg hgt1, if_neg hgt2]
            have heq : (2 * (t : ℝ) - 1) / (2 - 1) = 2 * (t : ℝ) - 1 := by ring
            rw [heq, Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith [t.2.2]⟩]
          change (((asPath (f.toFun y)).trans (asPath (g.toFun y))).trans (asPath (h.toFun y))) (τ (1, t)) = _
          rw [Path.trans_apply, Path.trans_apply, dif_neg h1]
          have hgt1 : ¬ ((τ (1, t) : ℝ) ≤ 1 / 2) := by rw [hτ]; linarith
          have hgt3 : ¬ (2 * (t : ℝ) - 1 ≤ 1 / 2) := by linarith
          rw [dif_neg hgt1, Path.trans_apply, dif_neg hgt3]
          congr 1; apply Subtype.ext; change 2 * (τ (1, t) : ℝ) - 1 = 2 * (2 * (t : ℝ) - 1) - 1; rw [hτ])
    prop' := fun s y hy => by
      rw [Set.mem_singleton_iff] at hy; subst hy
      refine Path.ext (funext fun t => ?_)
      change loopEval (lhs.toFun Y.pt) (τ (s, t)) = loopEval (lhs.toFun Y.pt) t
      rw [lhs.map_pt]; rfl
  }⟩

private lemma loop_mul_inv_cancel {Y Z : PointedSpace} (f : PointedMap Y (LoopSpacePt Z)) :
    PointedHomotopic (loopMul f (loopInv f)) (PointedMap.const Y (LoopSpacePt Z)) := by
  let τ : I × I → I := fun p =>
    Set.projIcc 0 1 zero_le_one (if (p.2 : ℝ) ≤ 1 / 2 then (1 - (p.1 : ℝ)) * (2 * (p.2 : ℝ))
      else (1 - (p.1 : ℝ)) * (2 - 2 * (p.2 : ℝ)))
  have hτ_cont : Continuous τ := by
    refine continuous_projIcc.comp ?_
    refine Continuous.if_le
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
      (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    intro p hp; rw [hp]; ring
  refine ⟨{
    toFun := fun p =>
      ({ toContinuousMap :=
          ⟨fun t => loopEval (f.toFun p.2) (τ (p.1, t)),
           continuous_eval.comp
             ((continuous_induced_dom.comp (f.toFun.continuous.comp continuous_const)).prodMk
               (hτ_cont.comp (continuous_const.prodMk continuous_id)))⟩
         source' := by
           have h0 : τ (p.1, 0) = 0 := by apply Subtype.ext; dsimp only [τ]; norm_num
           change loopEval (f.toFun p.2) (τ (p.1, 0)) = Z.pt
           rw [h0]; exact (f.toFun p.2).source
         target' := by
           have h1 : τ (p.1, 1) = 0 := by apply Subtype.ext; dsimp only [τ]; norm_num
           change loopEval (f.toFun p.2) (τ (p.1, 1)) = Z.pt
           rw [h1]; exact (f.toFun p.2).source } : Path Z.pt Z.pt)
    continuous_toFun := by
      change Continuous (fun p : I × Y.carrier => ({ toContinuousMap := _, source' := _, target' := _ } : Path Z.pt Z.pt))
      rw [continuous_induced_rng]
      exact ContinuousMap.continuous_of_continuous_uncurry _
        (continuous_eval.comp
          ((continuous_induced_dom.comp (f.toFun.continuous.comp (continuous_snd.comp continuous_fst))).prodMk
            (hτ_cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))))
    map_zero_left := fun y => Path.ext (funext fun t => by
      change loopEval (f.toFun y) (τ (0, t)) = ((asPath (f.toFun y)).trans (asPath (f.toFun y)).symm) t
      rw [Path.trans_apply]
      split_ifs with h
      · congr 1; apply Subtype.ext; dsimp only [τ]
        rw [if_pos h]
        have heq : (1 - (0 : ℝ)) * (2 * (t : ℝ)) = 2 * (t : ℝ) := by ring
        change (Set.projIcc 0 1 zero_le_one ((1 - (0 : ℝ)) * (2 * (t : ℝ))) : ℝ) = 2 * (t : ℝ)
        rw [heq, Set.projIcc_of_mem]
        exact ⟨by linarith [t.2.1], by linarith⟩
      · rw [Path.symm_apply]
        congr 1; apply Subtype.ext; dsimp only [τ]
        rw [if_neg h]
        have heq : (1 - (0 : ℝ)) * (2 - 2 * (t : ℝ)) = 1 - (2 * (t : ℝ) - 1) := by ring
        change (Set.projIcc 0 1 zero_le_one ((1 - (0 : ℝ)) * (2 - 2 * (t : ℝ))) : ℝ) = 1 - (2 * (t : ℝ) - 1)
        rw [heq, Set.projIcc_of_mem]
        exact ⟨by linarith [t.2.2], by linarith⟩)
    map_one_left := fun y => Path.ext (funext fun t => by
      have h0 : τ (1, t) = 0 := by
        apply Subtype.ext; dsimp only [τ]; split_ifs <;> norm_num
      change loopEval (f.toFun y) (τ (1, t)) = Z.pt
      rw [h0]; exact (f.toFun y).source)
    prop' := fun s y hy => by
      rw [Set.mem_singleton_iff] at hy; subst hy
      refine Path.ext (funext fun t => ?_)
      change loopEval (f.toFun Y.pt) (τ (s, t)) = ((asPath (f.toFun Y.pt)).trans (asPath (f.toFun Y.pt)).symm) t
      rw [Path.trans_apply]
      split_ifs <;> simp [asPath, f.map_pt] <;> rfl
  }⟩

private lemma loop_inv_mul_cancel {Y Z : PointedSpace} (f : PointedMap Y (LoopSpacePt Z)) :
    PointedHomotopic (loopMul (loopInv f) f) (PointedMap.const Y (LoopSpacePt Z)) := by
  have h1 : loopMul (loopInv f) f = loopMul (loopInv f) (loopInv (loopInv f)) :=
    pointedMap_ext fun y => by
      change (asPath (f.toFun y)).symm.trans (asPath (f.toFun y)) =
        (asPath (f.toFun y)).symm.trans (asPath (f.toFun y)).symm.symm
      rw [Path.symm_symm]
  rw [h1]
  exact loop_mul_inv_cancel (loopInv f)

private noncomputable def reducedSuspNaturalGroup (Y : PointedSpace) : NaturalGroupStructure (ReducedSusp Y) where
  mul := fun Z a b =>
    (suspAdjEquiv Y Z).symm
      (Quotient.lift₂ (fun f g => pointedClass (loopMul f g))
        (fun _ _ _ _ hf hg => pointedClass_eq (loopMul_homotopic hf hg))
        (suspAdjEquiv Y Z a) (suspAdjEquiv Y Z b))
  one_mul := fun Z a => Quotient.inductionOn a fun f => by
    have hconst : suspAdjEquiv Y Z (constClass (ReducedSusp Y) Z) = constClass Y (LoopSpacePt Z) := by
      change pointedClass (suspAdjTo (PointedMap.const (ReducedSusp Y) Z)) = pointedClass (PointedMap.const Y (LoopSpacePt Z))
      exact congrArg pointedClass (pointedMap_ext fun _ => Path.ext (funext fun _ => rfl))
    rw [hconst]
    have h := pointedClass_eq (loop_one_mul (suspAdjTo f))
    change (suspAdjEquiv Y Z).symm (pointedClass (loopMul (PointedMap.const Y (LoopSpacePt Z)) (suspAdjTo f))) = _
    rw [h]
    exact (suspAdjEquiv Y Z).symm_apply_apply (pointedClass f)
  mul_one := fun Z a => Quotient.inductionOn a fun f => by
    have hconst : suspAdjEquiv Y Z (constClass (ReducedSusp Y) Z) = constClass Y (LoopSpacePt Z) := by
      change pointedClass (suspAdjTo (PointedMap.const (ReducedSusp Y) Z)) = pointedClass (PointedMap.const Y (LoopSpacePt Z))
      exact congrArg pointedClass (pointedMap_ext fun _ => Path.ext (funext fun _ => rfl))
    rw [hconst]
    have h := pointedClass_eq (loop_mul_one (suspAdjTo f))
    change (suspAdjEquiv Y Z).symm (pointedClass (loopMul (suspAdjTo f) (PointedMap.const Y (LoopSpacePt Z)))) = _
    rw [h]
    exact (suspAdjEquiv Y Z).symm_apply_apply (pointedClass f)
  natural := fun h a b => Quotient.inductionOn₂ a b fun f g => by
    change pointedClass (h.comp (suspAdjFrom (loopMul (suspAdjTo f) (suspAdjTo g)))) =
      pointedClass (suspAdjFrom (loopMul (suspAdjTo (h.comp f)) (suspAdjTo (h.comp g))))
    congr 1
    apply pointedMap_ext
    intro q
    refine Quotient.inductionOn q fun ⟨t, y⟩ => ?_
    change h.toFun (((asPath ((suspAdjTo f).toFun y)).trans (asPath ((suspAdjTo g).toFun y))) t) =
      (((asPath ((suspAdjTo (h.comp f)).toFun y)).trans (asPath ((suspAdjTo (h.comp g)).toFun y)))) t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl
  mul_assoc := fun Z a b c => Quotient.inductionOn₃ a b c fun f g h => by
    have h1 : suspAdjEquiv Y Z ((suspAdjEquiv Y Z).symm (pointedClass (loopMul (suspAdjTo f) (suspAdjTo g)))) =
        pointedClass (loopMul (suspAdjTo f) (suspAdjTo g)) := (suspAdjEquiv Y Z).apply_symm_apply _
    have h2 : suspAdjEquiv Y Z ((suspAdjEquiv Y Z).symm (pointedClass (loopMul (suspAdjTo g) (suspAdjTo h)))) =
        pointedClass (loopMul (suspAdjTo g) (suspAdjTo h)) := (suspAdjEquiv Y Z).apply_symm_apply _
    change (suspAdjEquiv Y Z).symm
        (Quotient.lift₂ _ _ (suspAdjEquiv Y Z ((suspAdjEquiv Y Z).symm (pointedClass (loopMul (suspAdjTo f) (suspAdjTo g)))))
          (pointedClass (suspAdjTo h))) =
      (suspAdjEquiv Y Z).symm
        (Quotient.lift₂ _ _ (pointedClass (suspAdjTo f))
          (suspAdjEquiv Y Z ((suspAdjEquiv Y Z).symm (pointedClass (loopMul (suspAdjTo g) (suspAdjTo h))))))
    rw [h1, h2]
    exact congrArg (suspAdjEquiv Y Z).symm (pointedClass_eq (loop_mul_assoc (suspAdjTo f) (suspAdjTo g) (suspAdjTo h)))
  inv := fun Z a =>
    (suspAdjEquiv Y Z).symm
      (Quotient.lift (fun f => pointedClass (loopInv f))
        (fun _ _ hf => pointedClass_eq (loopInv_homotopic hf))
        (suspAdjEquiv Y Z a))
  inv_mul_cancel := fun Z a => Quotient.inductionOn a fun f => by
    have h1 : suspAdjEquiv Y Z ((suspAdjEquiv Y Z).symm (pointedClass (loopInv (suspAdjTo f)))) =
        pointedClass (loopInv (suspAdjTo f)) := (suspAdjEquiv Y Z).apply_symm_apply _
    change (suspAdjEquiv Y Z).symm
      (Quotient.lift₂ _ _ (suspAdjEquiv Y Z ((suspAdjEquiv Y Z).symm (pointedClass (loopInv (suspAdjTo f)))))
        (pointedClass (suspAdjTo f))) = constClass (ReducedSusp Y) Z
    rw [h1]
    change (suspAdjEquiv Y Z).symm (pointedClass (loopMul (loopInv (suspAdjTo f)) (suspAdjTo f))) = _
    rw [pointedClass_eq (loop_inv_mul_cancel (suspAdjTo f))]
    change pointedClass (suspAdjFrom (PointedMap.const Y (LoopSpacePt Z))) = constClass (ReducedSusp Y) Z
    congr 1; exact pointedMap_ext fun q => Quotient.inductionOn q fun _ => rfl
  mul_inv_cancel := fun Z a => Quotient.inductionOn a fun f => by
    have h1 : suspAdjEquiv Y Z ((suspAdjEquiv Y Z).symm (pointedClass (loopInv (suspAdjTo f)))) =
        pointedClass (loopInv (suspAdjTo f)) := (suspAdjEquiv Y Z).apply_symm_apply _
    change (suspAdjEquiv Y Z).symm
      (Quotient.lift₂ _ _ (pointedClass (suspAdjTo f))
        (suspAdjEquiv Y Z ((suspAdjEquiv Y Z).symm (pointedClass (loopInv (suspAdjTo f)))))) = constClass (ReducedSusp Y) Z
    rw [h1]
    change (suspAdjEquiv Y Z).symm (pointedClass (loopMul (suspAdjTo f) (loopInv (suspAdjTo f)))) = _
    rw [pointedClass_eq (loop_mul_inv_cancel (suspAdjTo f))]
    change pointedClass (suspAdjFrom (PointedMap.const Y (LoopSpacePt Z))) = constClass (ReducedSusp Y) Z
    congr 1; exact pointedMap_ext fun q => Quotient.inductionOn q fun _ => rfl

private def preCompClass {X Y Z : PointedSpace} (f : PointedMap X Y) :
    PointedHomotopyClasses Y Z → PointedHomotopyClasses X Z :=
  Quotient.lift (fun g => pointedClass (g.comp f)) fun _ _ hg =>
    Quotient.sound (pointedHomotopic_comp_right hg f)

private def transportNaturalGroup {X Y : PointedSpace}
    (e : PointedHomotopyEquiv X Y) (G : NaturalGroupStructure Y) :
    NaturalGroupStructure X where
  mul := fun Z a b => preCompClass e.toFun (G.mul Z (preCompClass e.invFun a) (preCompClass e.invFun b))
  one_mul := fun Z a => Quotient.inductionOn a fun f => by
    have hc : preCompClass e.invFun (constClass X Z) = constClass Y Z := by
      change pointedClass ((PointedMap.const X Z).comp e.invFun) = constClass Y Z
      rw [pointedMap_const_comp]; rfl
    rw [hc, G.one_mul]
    change pointedClass ((f.comp e.invFun).comp e.toFun) = pointedClass f
    rw [pointedMap_comp_assoc]
    exact Quotient.sound ((pointedHomotopic_comp_left f e.left_inv).trans
      (by rw [pointedMap_comp_id]; exact ContinuousMap.HomotopicRel.refl _))
  mul_one := fun Z a => Quotient.inductionOn a fun f => by
    have hc : preCompClass e.invFun (constClass X Z) = constClass Y Z := by
      change pointedClass ((PointedMap.const X Z).comp e.invFun) = constClass Y Z
      rw [pointedMap_const_comp]; rfl
    rw [hc, G.mul_one]
    change pointedClass ((f.comp e.invFun).comp e.toFun) = pointedClass f
    rw [pointedMap_comp_assoc]
    exact Quotient.sound ((pointedHomotopic_comp_left f e.left_inv).trans
      (by rw [pointedMap_comp_id]; exact ContinuousMap.HomotopicRel.refl _))
  natural := fun {Z W} h a b => by
    have hcomm : ∀ {A B : PointedSpace} (k : PointedMap A B) (u : PointedHomotopyClasses B Z),
        postCompClass h (preCompClass k u) = preCompClass k (postCompClass h u) :=
      fun k u => Quotient.inductionOn u fun g => by
        change pointedClass (h.comp (g.comp k)) = pointedClass ((h.comp g).comp k)
        rw [pointedMap_comp_assoc]
    rw [hcomm, G.natural, hcomm, hcomm]
  mul_assoc := fun Z a b c => by
    have hrt : ∀ u : PointedHomotopyClasses Y Z,
        preCompClass e.invFun (preCompClass e.toFun u) = u :=
      fun u => Quotient.inductionOn u fun g => by
        change pointedClass ((g.comp e.toFun).comp e.invFun) = pointedClass g
        rw [pointedMap_comp_assoc]
        exact Quotient.sound ((pointedHomotopic_comp_left g e.right_inv).trans
          (by rw [pointedMap_comp_id]; exact ContinuousMap.HomotopicRel.refl _))
    rw [hrt, hrt, G.mul_assoc]
  inv := fun Z a => preCompClass e.toFun (G.inv Z (preCompClass e.invFun a))
  inv_mul_cancel := fun Z a => by
    have hrt : ∀ u : PointedHomotopyClasses Y Z,
        preCompClass e.invFun (preCompClass e.toFun u) = u :=
      fun u => Quotient.inductionOn u fun g => by
        change pointedClass ((g.comp e.toFun).comp e.invFun) = pointedClass g
        rw [pointedMap_comp_assoc]
        exact Quotient.sound ((pointedHomotopic_comp_left g e.right_inv).trans
          (by rw [pointedMap_comp_id]; exact ContinuousMap.HomotopicRel.refl _))
    rw [hrt, G.inv_mul_cancel]
    change pointedClass ((PointedMap.const Y Z).comp e.toFun) = constClass X Z
    rw [pointedMap_const_comp]; rfl
  mul_inv_cancel := fun Z a => by
    have hrt : ∀ u : PointedHomotopyClasses Y Z,
        preCompClass e.invFun (preCompClass e.toFun u) = u :=
      fun u => Quotient.inductionOn u fun g => by
        change pointedClass ((g.comp e.toFun).comp e.invFun) = pointedClass g
        rw [pointedMap_comp_assoc]
        exact Quotient.sound ((pointedHomotopic_comp_left g e.right_inv).trans
          (by rw [pointedMap_comp_id]; exact ContinuousMap.HomotopicRel.refl _))
    rw [hrt, G.mul_inv_cancel]
    change pointedClass ((PointedMap.const Y Z).comp e.toFun) = constClass X Z
    rw [pointedMap_const_comp]; rfl

private lemma homotopyCoGroup_of_equiv_susp (X Y : PointedSpace)
    (he : Nonempty (PointedHomotopyEquiv X (ReducedSusp Y))) :
    Nonempty (HomotopyCoGroup X) := by
  rcases he with ⟨e⟩
  exact (homotopyCoGroup_iff_naturalGroupStructure X).mpr
    ⟨transportNaturalGroup e (reducedSuspNaturalGroup Y)⟩

/-! ## Part 4: Diagonal Factorization & Reduced Cup-Product Vanishing -/

private lemma diag_factor_and_cup_vanish (X : PointedSpace) (C : CoHSpace X) :
    PointedHomotopic ((wedgeIncl X X).comp C.comul) (diagMap X) ∧
    ∀ (R : ReducedCohomologyCupData) (a b : R.H X), R.cup a b = R.zero X := by
  have hdiag : PointedHomotopic ((wedgeIncl X X).comp C.comul) (diagMap X) := by
    refine C.counit_left.elim fun H1 => C.counit_right.elim fun H2 => ?_
    refine ⟨{
      toFun := fun p => (H1 p, H2 p)
      continuous_toFun := H1.continuous.prodMk H2.continuous
      map_zero_left := fun x => by
        have h1 : H1 (0, x) = (wedgeProj₁ X X).toFun (C.comul.toFun x) := H1.map_zero_left x
        have h2 : H2 (0, x) = (wedgeProj₂ X X).toFun (C.comul.toFun x) := H2.map_zero_left x
        change (H1 (0, x), H2 (0, x)) = (wedgeIncl X X).toFun (C.comul.toFun x)
        rw [h1, h2]
        generalize C.comul.toFun x = q
        exact Quotient.inductionOn q fun s => by cases s <;> rfl
      map_one_left := fun x => Prod.ext (H1.map_one_left x) (H2.map_one_left x)
      prop' := fun t x hx => by
        rw [Set.mem_singleton_iff] at hx; subst hx
        have h1 : H1 (t, X.pt) = X.pt := (H1.prop' t X.pt rfl).trans ((wedgeProj₁ X X).comp C.comul).map_pt
        have h2 : H2 (t, X.pt) = X.pt := (H2.prop' t X.pt rfl).trans ((wedgeProj₂ X X).comp C.comul).map_pt
        have hpt := ((wedgeIncl X X).comp C.comul).map_pt
        exact Prod.ext (h1.trans (congrArg Prod.fst hpt).symm) (h2.trans (congrArg Prod.snd hpt).symm)
    }⟩
  refine ⟨hdiag, fun R a b => ?_⟩
  rw [R.cup_eq_diag, ← R.map_homotopic hdiag, R.map_comp, R.wedge_vanish, R.map_zero]

/-! ## Part 5: Ganea's Counit-Section Criterion -/

private lemma ganea_section_of_equiv_susp (X Y : PointedSpace)
    (he : Nonempty (PointedHomotopyEquiv X (ReducedSusp Y))) :
    ∃ s : PointedMap X (ReducedSusp (LoopSpacePt X)),
      PointedHomotopic ((suspCounit X).comp s) (PointedMap.id X) := by
  rcases he with ⟨e⟩
  let s : PointedMap X (ReducedSusp (LoopSpacePt X)) :=
    (suspMap (loopMap e.invFun)).comp ((suspMap (suspUnit Y)).comp e.toFun)
  refine ⟨s, ?_⟩
  have hnat : (suspCounit X).comp (suspMap (loopMap e.invFun)) =
      e.invFun.comp (suspCounit (ReducedSusp Y)) :=
    pointedMap_ext fun q => Quotient.inductionOn q fun _ => rfl
  have hcomp : (suspCounit X).comp s = e.invFun.comp e.toFun := by
    dsimp only [s]
    rw [← pointedMap_comp_assoc, hnat, pointedMap_comp_assoc,
        ← pointedMap_comp_assoc (suspCounit (ReducedSusp Y)), susp_triangle_left,
        pointedMap_id_comp]
  rw [hcomp]
  exact e.left_inv

private lemma coHSpace_of_ganea_section (X : PointedSpace)
    (hs : ∃ s : PointedMap X (ReducedSusp (LoopSpacePt X)),
      PointedHomotopic ((suspCounit X).comp s) (PointedMap.id X)) :
    Nonempty (CoHSpace X) := by
  rcases hs with ⟨s, hsec⟩
  have hG : Nonempty (HomotopyCoGroup (ReducedSusp (LoopSpacePt X))) :=
    (homotopyCoGroup_iff_naturalGroupStructure _).mpr ⟨reducedSuspNaturalGroup (LoopSpacePt X)⟩
  rcases hG with ⟨G⟩
  let μ : PointedMap X (WedgeSum X X) :=
    (wedgeMap (suspCounit X) (suspCounit X)).comp (G.comul.comp s)
  have h1 : (wedgeProj₁ X X).comp (wedgeMap (suspCounit X) (suspCounit X)) =
      (suspCounit X).comp (wedgeProj₁ _ _) :=
    pointedMap_ext fun q => Quotient.inductionOn q fun r => by
      cases r with
      | inl a => rfl
      | inr b => exact (suspCounit X).map_pt.symm
  have h2 : (wedgeProj₂ X X).comp (wedgeMap (suspCounit X) (suspCounit X)) =
      (suspCounit X).comp (wedgeProj₂ _ _) :=
    pointedMap_ext fun q => Quotient.inductionOn q fun r => by
      cases r with
      | inl a => exact (suspCounit X).map_pt.symm
      | inr b => rfl
  have hleft : PointedHomotopic ((wedgeProj₁ X X).comp μ) (PointedMap.id X) := by
    dsimp only [μ]
    rw [← pointedMap_comp_assoc, h1, pointedMap_comp_assoc, ← pointedMap_comp_assoc (wedgeProj₁ _ _)]
    have hstep : PointedHomotopic ((suspCounit X).comp (((wedgeProj₁ _ _).comp G.comul).comp s))
        ((suspCounit X).comp ((PointedMap.id _).comp s)) :=
      pointedHomotopic_comp_left (suspCounit X) (pointedHomotopic_comp_right G.counit_left s)
    rw [pointedMap_id_comp] at hstep
    exact hstep.trans hsec
  have hright : PointedHomotopic ((wedgeProj₂ X X).comp μ) (PointedMap.id X) := by
    dsimp only [μ]
    rw [← pointedMap_comp_assoc, h2, pointedMap_comp_assoc, ← pointedMap_comp_assoc (wedgeProj₂ _ _)]
    have hstep : PointedHomotopic ((suspCounit X).comp (((wedgeProj₂ _ _).comp G.comul).comp s))
        ((suspCounit X).comp ((PointedMap.id _).comp s)) :=
      pointedHomotopic_comp_left (suspCounit X) (pointedHomotopic_comp_right G.counit_right s)
    rw [pointedMap_id_comp] at hstep
    exact hstep.trans hsec
  exact ⟨⟨μ, hleft, hright⟩⟩

end OMA.S_mo_229004

theorem OMA.solution : type_of% @OMA.S_mo_229004.main :=
  ⟨fun Y Z => ⟨OMA.S_mo_229004.suspAdj_left_inv, OMA.S_mo_229004.suspAdj_right_inv,
      ⟨OMA.S_mo_229004.suspAdjEquiv Y Z, fun _ => rfl⟩⟩,
   OMA.S_mo_229004.susp_triangle_left,
   OMA.S_mo_229004.susp_triangle_right,
   OMA.S_mo_229004.homotopyCoGroup_of_equiv_susp,
   fun X => ⟨OMA.S_mo_229004.coHSpace_iff_naturalUnitalMagma X,
      OMA.S_mo_229004.homotopyCoGroup_iff_naturalGroupStructure X⟩,
   OMA.S_mo_229004.diag_factor_and_cup_vanish,
   OMA.S_mo_229004.ganea_section_of_equiv_susp,
   OMA.S_mo_229004.coHSpace_of_ganea_section⟩
