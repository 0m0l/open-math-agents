import OMAStatements.S_mo_472619

namespace OMA.S_mo_472619

/-!
## General Category Theory & Abelian Group Helpers
-/

private lemma natTrans_ext {C : Cat.{u₁}} {D : Cat.{u₂}} {F G : Functor C D}
    {α β : NatTrans F G} (h : ∀ X, α.app X = β.app X) : α = β := by
  cases α; cases β; congr; funext X; exact h X

private lemma abHom_ext {A B : AbGrp} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

private lemma ab_add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private lemma ab_add_right_neg (A : AbGrp) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [ab_add_zero] at h; exact h

private lemma ab_neg_neg (A : AbGrp) (a : A.Carrier) : A.neg (A.neg a) = a := by
  have h := congrArg (fun t => A.add t a) (A.add_left_neg (A.neg a))
  rw [A.add_assoc, A.add_left_neg, ab_add_zero, A.zero_add] at h
  exact h

private lemma ab_neg_add (A : AbGrp) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have h : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg b) a b, A.add_comm (A.neg b) a, A.add_assoc a (A.neg b) b,
      A.add_left_neg, ab_add_zero, A.add_left_neg]
  have h2 := congrArg (fun t => A.add t (A.neg (A.add a b))) h
  rw [A.add_assoc, ab_add_right_neg, ab_add_zero, A.zero_add] at h2
  exact h2.symm

private lemma ab_add4 (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private lemma abHom_map_zero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h1 := f.map_add A.zero A.zero
  rw [A.zero_add] at h1
  have h2 := congrArg (B.add (B.neg (f.toFun A.zero))) h1
  rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
  exact h2.symm

private lemma abHom_map_neg {A B : AbGrp} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have h1 : B.add (f.toFun (A.neg a)) (f.toFun a) = B.zero := by
    rw [← f.map_add, A.add_left_neg, abHom_map_zero]
  have h2 := congrArg (fun t => B.add t (B.neg (f.toFun a))) h1
  rw [B.add_assoc, ab_add_right_neg, ab_add_zero, B.zero_add] at h2
  exact h2

private lemma ab_sub_eq_zero_iff (A : AbGrp) (a b : A.Carrier) :
    A.add a (A.neg b) = A.zero ↔ a = b := by
  constructor
  · intro h
    have h2 := congrArg (fun t => A.add t b) h
    rw [A.add_assoc, A.add_left_neg, ab_add_zero, A.zero_add] at h2
    exact h2
  · intro h; subst h; exact ab_add_right_neg A a

/-!
## Part 1: Right Kan Extension along a Localization with Left Adjoint
-/

private theorem part1_ran_via_left_adjoint
    (K D E : Cat.{1}) (L : Functor D K) (Q : Functor K D)
    (adj : Adjunction L Q)
    (_hff : ∀ X : D.Obj, ∃ inv : D.Hom (Q.obj (L.obj X)) X,
      D.comp (adj.unit.app X) inv = D.id (Q.obj (L.obj X)) ∧
      D.comp inv (adj.unit.app X) = D.id X)
    (F : Functor K E) :
    IsRightKanExt Q F (F.compCat L) (NatTrans.whiskerLeft F adj.counit) := by
  intro G α
  let β : NatTrans G (F.compCat L) :=
    { app := fun X => E.comp (α.app (L.obj X)) (G.map (adj.unit.app X))
      naturality := fun {X Y} f => by
        have hα := α.naturality (L.map f)
        have hu := adj.unit.naturality f
        refine (E.assoc _ _ _).trans ?_
        refine (congrArg (fun t => E.comp t (G.map (adj.unit.app X))) hα).trans ?_
        refine (E.assoc _ _ _).symm.trans ?_
        refine (congrArg (E.comp (α.app (L.obj Y))) (G.map_comp _ _).symm).trans ?_
        refine (congrArg (fun t => E.comp (α.app (L.obj Y)) (G.map t)) hu).trans ?_
        refine (congrArg (E.comp (α.app (L.obj Y))) (G.map_comp _ _)).trans ?_
        exact E.assoc _ _ _ }
  refine ⟨β, ?_, ?_⟩
  · apply natTrans_ext; intro Y
    have hα := α.naturality (adj.counit.app Y)
    refine (E.assoc _ _ _).trans ?_
    refine (congrArg (fun t => E.comp t (G.map (adj.unit.app (Q.obj Y)))) hα).trans ?_
    refine (E.assoc _ _ _).symm.trans ?_
    refine (congrArg (E.comp (α.app Y)) (G.map_comp _ _).symm).trans ?_
    refine (congrArg (fun t => E.comp (α.app Y) (G.map t)) (adj.right_triangle Y)).trans ?_
    refine (congrArg (E.comp (α.app Y)) (G.map_id _)).trans ?_
    exact E.comp_id _
  · intro β' hβ'
    apply natTrans_ext; intro X
    have hcomp : E.comp (F.map (adj.counit.app (L.obj X))) (β'.app (Q.obj (L.obj X))) = α.app (L.obj X) :=
      congrArg (fun (γ : NatTrans (G.compCat Q) F) => γ.app (L.obj X)) hβ'
    have hnat := β'.naturality (adj.unit.app X)
    refine (E.id_comp _).symm.trans ?_
    refine (congrArg (fun t => E.comp t (β'.app X)) (F.map_id _).symm).trans ?_
    refine (congrArg (fun t => E.comp (F.map t) (β'.app X)) (adj.left_triangle X).symm).trans ?_
    refine (congrArg (fun t => E.comp t (β'.app X)) (F.map_comp _ _)).trans ?_
    refine (E.assoc _ _ _).symm.trans ?_
    refine (congrArg (E.comp (F.map (adj.counit.app (L.obj X)))) hnat).trans ?_
    refine (E.assoc _ _ _).trans ?_
    exact congrArg (fun t => E.comp t (G.map (adj.unit.app X))) hcomp

/-!
## Part 2: Canonical Comparison `Lan_j(F ∘ i) => Ran_Q(F)` and Exact Agreement
-/

private theorem part2_comparison_and_agreement
    (P K D E : Cat.{1}) (L : Functor D K) (Q : Functor K D)
    (adj : Adjunction L Q)
    (i : Functor P K)
    (hproj : ∀ A : P.Obj, CatIso K (L.obj (Q.obj (i.obj A))) (i.obj A))
    (hproj_eq : ∀ A : P.Obj, (hproj A).hom = adj.counit.app (i.obj A))
    (F : Functor K E) :
    let j := Q.compCat i
    let phi : NatTrans (F.compCat i) ((F.compCat L).compCat j) := {
      app := fun A => F.map (hproj A).inv
      naturality := fun {A B} f => by
        dsimp [j, Functor.compCat]
        rw [← F.map_comp, ← F.map_comp]
        apply congrArg F.map
        have hnat := adj.counit.naturality (i.map f)
        dsimp [Functor.idCat, Functor.compCat] at hnat
        rw [← hproj_eq A, ← hproj_eq B] at hnat
        have h1 : K.comp (hproj B).inv (K.comp (i.map f) (hproj A).hom) =
                  L.map (Q.map (i.map f)) := by
          rw [hnat, K.assoc, (hproj B).inv_hom, K.id_comp]
        have h2 : K.comp (K.comp (hproj B).inv (i.map f)) (K.comp (hproj A).hom (hproj A).inv) =
                  K.comp (L.map (Q.map (i.map f))) (hproj A).inv := by
          rw [K.assoc, ← K.assoc (hproj B).inv (i.map f) (hproj A).hom, h1]
        rw [(hproj A).hom_inv, K.comp_id] at h2
        exact h2.symm
    }
    (∀ (H : Functor D E) (ups : NatTrans (F.compCat i) (H.compCat j)),
      IsLeftKanExt j (F.compCat i) H ups →
      ∃ (theta : NatTrans H (F.compCat L)),
        NatTrans.vcomp (NatTrans.whiskerRight theta j) ups = phi ∧
        ∀ (theta' : NatTrans H (F.compCat L)),
          NatTrans.vcomp (NatTrans.whiskerRight theta' j) ups = phi → theta' = theta) ∧
    (∀ (gen : ProjectiveGeneration j),
      (∀ X : D.Obj,
        IsCoequalizer E ((F.compCat L).map (j.map (gen.u X)))
          ((F.compCat L).map (j.map (gen.v X)))
          ((F.compCat L).map (gen.q X))) →
      IsLeftKanExt j (F.compCat i) (F.compCat L) phi ∧
      ∀ (H : Functor D E) (ups : NatTrans (F.compCat i) (H.compCat j)),
        IsLeftKanExt j (F.compCat i) H ups →
        ∃ (iso : NatIso H (F.compCat L)),
          NatTrans.vcomp (NatTrans.whiskerRight iso.hom j) ups = phi) := by
  intro j phi
  have hphi_inv_nat : ∀ {A B : P.Obj} (f : P.Hom A B),
      E.comp (F.map (i.map f)) (F.map (hproj A).hom) =
      E.comp (F.map (hproj B).hom) ((F.compCat L).map (j.map f)) := by
    intro A B f
    dsimp [j, Functor.compCat]
    rw [← F.map_comp, ← F.map_comp, hproj_eq A, hproj_eq B]
    have hnat := adj.counit.naturality (i.map f)
    dsimp [Functor.idCat, Functor.compCat] at hnat
    exact congrArg F.map hnat
  constructor
  · -- (2a) Unique canonical comparison θ : H => F ∘ L
    intro H ups hlan
    exact hlan (F.compCat L) phi
  · -- (2b) Exact agreement when j is projectively generating and F ∘ L preserves coequalizers
    intro gen hpres
    have hlan_FL : IsLeftKanExt j (F.compCat i) (F.compCat L) phi := by
      intro G α
      -- For each X : D.Obj, factor G.map (gen.q X) ∘ α (p0 X) ∘ F (hproj (p0 X)).hom through (F ∘ L)(gen.q X)
      have hfactor : ∀ X : D.Obj,
          ∃ k : E.Hom ((F.compCat L).obj X) (G.obj X),
            E.comp k ((F.compCat L).map (gen.q X)) =
              E.comp (G.map (gen.q X)) (E.comp (α.app (gen.p0 X)) (F.map (hproj (gen.p0 X)).hom)) ∧
            ∀ k', E.comp k' ((F.compCat L).map (gen.q X)) =
              E.comp (G.map (gen.q X)) (E.comp (α.app (gen.p0 X)) (F.map (hproj (gen.p0 X)).hom)) → k' = k := by
        intro X
        apply (hpres X).2
        have hcoeq_D := (gen.isCoequalizer X).1
        -- Show both sides equal G.map (gen.q X ∘ j.map (u X)) ∘ α (p1 X) ∘ F (hproj (p1 X)).hom
        have hside : ∀ (w : P.Hom (gen.p1 X) (gen.p0 X)),
            E.comp (E.comp (G.map (gen.q X)) (E.comp (α.app (gen.p0 X)) (F.map (hproj (gen.p0 X)).hom)))
              ((F.compCat L).map (j.map w)) =
            E.comp (G.map (D.comp (gen.q X) (j.map w)))
              (E.comp (α.app (gen.p1 X)) (F.map (hproj (gen.p1 X)).hom)) := by
          intro w
          have hα := α.naturality w
          refine (E.assoc _ _ _).symm.trans ?_
          refine (congrArg (E.comp (G.map (gen.q X))) (E.assoc _ _ _).symm).trans ?_
          refine (congrArg (fun t => E.comp (G.map (gen.q X)) (E.comp (α.app (gen.p0 X)) t)) (hphi_inv_nat w).symm).trans ?_
          refine (congrArg (E.comp (G.map (gen.q X))) (E.assoc _ _ _)).trans ?_
          refine (congrArg (fun t => E.comp (G.map (gen.q X)) (E.comp t (F.map (hproj (gen.p1 X)).hom))) hα.symm).trans ?_
          refine (congrArg (E.comp (G.map (gen.q X))) (E.assoc _ _ _).symm).trans ?_
          refine (E.assoc _ _ _).trans ?_
          exact congrArg (fun t => E.comp t (E.comp (α.app (gen.p1 X)) (F.map (hproj (gen.p1 X)).hom))) (G.map_comp _ _).symm
        exact (hside (gen.u X)).trans ((congrArg (fun t => E.comp (G.map t) (E.comp (α.app (gen.p1 X)) (F.map (hproj (gen.p1 X)).hom))) hcoeq_D).trans (hside (gen.v X)).symm)
      let β_app : ∀ X : D.Obj, E.Hom ((F.compCat L).obj X) (G.obj X) :=
        fun X => Classical.choose (hfactor X)
      have hβ_spec : ∀ X : D.Obj,
          E.comp (β_app X) ((F.compCat L).map (gen.q X)) =
            E.comp (G.map (gen.q X)) (E.comp (α.app (gen.p0 X)) (F.map (hproj (gen.p0 X)).hom)) :=
        fun X => (Classical.choose_spec (hfactor X)).1
      have hβ_uniq : ∀ (X : D.Obj) (k' : E.Hom ((F.compCat L).obj X) (G.obj X)),
          E.comp k' ((F.compCat L).map (gen.q X)) =
            E.comp (G.map (gen.q X)) (E.comp (α.app (gen.p0 X)) (F.map (hproj (gen.p0 X)).hom)) →
          k' = β_app X :=
        fun X => (Classical.choose_spec (hfactor X)).2
      have hβ_proj : ∀ (A : P.Obj) (Y : D.Obj) (f : D.Hom (j.obj A) Y),
          E.comp (β_app Y) ((F.compCat L).map f) =
            E.comp (G.map f) (E.comp (α.app A) (F.map (hproj A).hom)) := by
        intro A Y f
        obtain ⟨h, hh⟩ := gen.projective_lift A Y f
        have hα := α.naturality h
        refine (congrArg (fun t => E.comp (β_app Y) ((F.compCat L).map t)) hh.symm).trans ?_
        refine (congrArg (E.comp (β_app Y)) ((F.compCat L).map_comp _ _)).trans ?_
        refine (E.assoc _ _ _).trans ?_
        refine (congrArg (fun t => E.comp t ((F.compCat L).map (j.map h))) (hβ_spec Y)).trans ?_
        refine (E.assoc _ _ _).symm.trans ?_
        refine (congrArg (E.comp (G.map (gen.q Y))) (E.assoc _ _ _).symm).trans ?_
        refine (congrArg (fun t => E.comp (G.map (gen.q Y)) (E.comp (α.app (gen.p0 Y)) t)) (hphi_inv_nat h).symm).trans ?_
        refine (congrArg (E.comp (G.map (gen.q Y))) (E.assoc _ _ _)).trans ?_
        refine (congrArg (fun t => E.comp (G.map (gen.q Y)) (E.comp t (F.map (hproj A).hom))) hα.symm).trans ?_
        refine (congrArg (E.comp (G.map (gen.q Y))) (E.assoc _ _ _).symm).trans ?_
        refine (E.assoc _ _ _).trans ?_
        refine (congrArg (fun t => E.comp t (E.comp (α.app A) (F.map (hproj A).hom))) (G.map_comp _ _).symm).trans ?_
        exact congrArg (fun t => E.comp (G.map t) (E.comp (α.app A) (F.map (hproj A).hom))) hh
      let β : NatTrans (F.compCat L) G :=
        { app := β_app
          naturality := fun {X Y} f => by
            have h1 : E.comp (E.comp (G.map f) (β_app X)) ((F.compCat L).map (gen.q X)) =
                E.comp (E.comp (β_app Y) ((F.compCat L).map f)) ((F.compCat L).map (gen.q X)) := by
              refine (E.assoc _ _ _).symm.trans ?_
              refine (congrArg (E.comp (G.map f)) (hβ_spec X)).trans ?_
              refine (E.assoc _ _ _).trans ?_
              refine (congrArg (fun t => E.comp t (E.comp (α.app (gen.p0 X)) (F.map (hproj (gen.p0 X)).hom))) (G.map_comp _ _).symm).trans ?_
              refine (hβ_proj (gen.p0 X) Y (D.comp f (gen.q X))).symm.trans ?_
              refine (congrArg (E.comp (β_app Y)) ((F.compCat L).map_comp _ _)).trans ?_
              exact E.assoc _ _ _
            have huniq := (hpres X).2 (E.comp (E.comp (β_app Y) ((F.compCat L).map f)) ((F.compCat L).map (gen.q X)))
              (by
                refine (E.assoc _ _ _).symm.trans ?_
                refine (congrArg (E.comp _) ((F.compCat L).map_comp _ _).symm).trans ?_
                refine (congrArg (fun t => E.comp _ ((F.compCat L).map t)) (gen.isCoequalizer X).1).trans ?_
                refine (congrArg (E.comp _) ((F.compCat L).map_comp _ _)).trans ?_
                exact E.assoc _ _ _)
            obtain ⟨_, _, hk_uniq⟩ := huniq
            exact (hk_uniq _ h1).trans (hk_uniq _ rfl).symm }
      refine ⟨β, ?_, ?_⟩
      · apply natTrans_ext; intro A
        have h := hβ_proj A (j.obj A) (D.id (j.obj A))
        rw [(F.compCat L).map_id, E.comp_id, G.map_id, E.id_comp] at h
        refine (congrArg (fun t => E.comp t (F.map (hproj A).inv)) h).trans ?_
        refine (E.assoc _ _ _).symm.trans ?_
        refine (congrArg (E.comp (α.app A)) (F.map_comp _ _).symm).trans ?_
        refine (congrArg (fun t => E.comp (α.app A) (F.map t)) (hproj A).hom_inv).trans ?_
        refine (congrArg (E.comp (α.app A)) (F.map_id _)).trans ?_
        exact E.comp_id _
      · intro β' hβ'
        apply natTrans_ext; intro X
        apply hβ_uniq X
        have hcomp : E.comp (β'.app (j.obj (gen.p0 X))) (F.map (hproj (gen.p0 X)).inv) = α.app (gen.p0 X) :=
          congrArg (fun (γ : NatTrans (F.compCat i) (G.compCat j)) => γ.app (gen.p0 X)) hβ'
        have hnat := β'.naturality (gen.q X)
        refine hnat.symm.trans ?_
        refine (congrArg (E.comp (G.map (gen.q X))) (E.comp_id _).symm).trans ?_
        refine (congrArg (fun t => E.comp (G.map (gen.q X)) (E.comp (β'.app (j.obj (gen.p0 X))) t)) (F.map_id _).symm).trans ?_
        refine (congrArg (fun t => E.comp (G.map (gen.q X)) (E.comp (β'.app (j.obj (gen.p0 X))) (F.map t))) (hproj (gen.p0 X)).inv_hom.symm).trans ?_
        refine (congrArg (fun t => E.comp (G.map (gen.q X)) (E.comp (β'.app (j.obj (gen.p0 X))) t)) (F.map_comp _ _)).trans ?_
        refine (congrArg (E.comp (G.map (gen.q X))) (E.assoc _ _ _)).trans ?_
        exact congrArg (fun t => E.comp (G.map (gen.q X)) (E.comp t (F.map (hproj (gen.p0 X)).hom))) hcomp
    refine ⟨hlan_FL, ?_⟩
    intro H ups hlan_H
    obtain ⟨θ, hθ, _⟩ := hlan_H (F.compCat L) phi
    obtain ⟨η, hη, _⟩ := hlan_FL H ups
    have hcomp_id_H : NatTrans.vcomp η θ =
        { app := fun X => E.id (H.obj X), naturality := fun f => by rw [E.comp_id, E.id_comp] } := by
      have hid_eq : NatTrans.vcomp (NatTrans.whiskerRight
          ({ app := fun X => E.id (H.obj X), naturality := fun f => by rw [E.comp_id, E.id_comp] } : NatTrans H H) j) ups = ups := by
        apply natTrans_ext; intro A
        exact E.id_comp _
      have h1 : NatTrans.vcomp (NatTrans.whiskerRight (NatTrans.vcomp η θ) j) ups = ups := by
        apply natTrans_ext; intro A
        have hθA : E.comp (θ.app (j.obj A)) (ups.app A) = phi.app A := congrArg (fun γ => γ.app A) hθ
        have hηA : E.comp (η.app (j.obj A)) (phi.app A) = ups.app A := congrArg (fun γ => γ.app A) hη
        refine (E.assoc _ _ _).symm.trans ?_
        refine (congrArg (E.comp (η.app (j.obj A))) hθA).trans ?_
        exact hηA
      obtain ⟨_, _, hu_uniq⟩ := hlan_H H ups
      exact (hu_uniq _ h1).trans (hu_uniq _ hid_eq).symm
    have hcomp_id_FL : NatTrans.vcomp θ η =
        { app := fun X => E.id ((F.compCat L).obj X), naturality := fun f => by rw [E.comp_id, E.id_comp] } := by
      have hid_eq : NatTrans.vcomp (NatTrans.whiskerRight
          ({ app := fun X => E.id ((F.compCat L).obj X), naturality := fun f => by rw [E.comp_id, E.id_comp] } : NatTrans (F.compCat L) (F.compCat L)) j) phi = phi := by
        apply natTrans_ext; intro A
        exact E.id_comp _
      have h1 : NatTrans.vcomp (NatTrans.whiskerRight (NatTrans.vcomp θ η) j) phi = phi := by
        apply natTrans_ext; intro A
        have hθA : E.comp (θ.app (j.obj A)) (ups.app A) = phi.app A := congrArg (fun γ => γ.app A) hθ
        have hηA : E.comp (η.app (j.obj A)) (phi.app A) = ups.app A := congrArg (fun γ => γ.app A) hη
        refine (E.assoc _ _ _).symm.trans ?_
        refine (congrArg (E.comp (θ.app (j.obj A))) hηA).trans ?_
        exact hθA
      obtain ⟨_, _, hu_uniq⟩ := hlan_FL (F.compCat L) phi
      exact (hu_uniq _ h1).trans (hu_uniq _ hid_eq).symm
    let iso : NatIso H (F.compCat L) :=
      { hom := θ
        inv := η
        hom_inv := fun X => congrArg (fun γ => γ.app X) hcomp_id_FL
        inv_hom := fun X => congrArg (fun γ => γ.app X) hcomp_id_H }
    exact ⟨iso, hθ⟩

/-!
## Part 3: Discrete Animation Equivalence `AbCat ≃ PSigmaCat`
-/

/-- Scalar multiplication `z • a` in an abelian group `A`. -/
private def natMulAb (A : AbGrp) (a : A.Carrier) : Nat → A.Carrier
  | 0 => A.zero
  | n + 1 => A.add (natMulAb A a n) a

private def intMulAb (A : AbGrp) (a : A.Carrier) : Int → A.Carrier
  | Int.ofNat n => natMulAb A a n
  | Int.negSucc n => A.neg (natMulAb A a (n + 1))

private lemma natMulAb_add (A : AbGrp) (a : A.Carrier) (m n : Nat) :
    natMulAb A a (m + n) = A.add (natMulAb A a m) (natMulAb A a n) := by
  induction n with
  | zero => rw [Nat.add_zero]; exact (ab_add_zero A _).symm
  | succ n ih =>
    rw [Nat.add_succ]; dsimp [natMulAb]; rw [ih, A.add_assoc]

private lemma natMulAb_zero (A : AbGrp) (n : Nat) : natMulAb A A.zero n = A.zero := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp [natMulAb]; rw [ih, A.zero_add]

private lemma natMulAb_add_elem (A : AbGrp) (a b : A.Carrier) (n : Nat) :
    natMulAb A (A.add a b) n = A.add (natMulAb A a n) (natMulAb A b n) := by
  induction n with
  | zero => exact (A.zero_add A.zero).symm
  | succ n ih =>
    dsimp [natMulAb]
    rw [ih, A.add_assoc, ← A.add_assoc (natMulAb A b n) a b, A.add_comm (natMulAb A b n) a,
      A.add_assoc a (natMulAb A b n) b, ← A.add_assoc]

private lemma natMulAb_neg (A : AbGrp) (a : A.Carrier) (n : Nat) :
    natMulAb A (A.neg a) n = A.neg (natMulAb A a n) := by
  induction n with
  | zero => exact (ab_neg_zero A).symm
  | succ n ih => dsimp [natMulAb]; rw [ih, ab_neg_add]

private lemma intMulAb_neg (A : AbGrp) (a : A.Carrier) (z : Int) :
    intMulAb A a (-z) = A.neg (intMulAb A a z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact (ab_neg_zero A).symm
    | succ k => rfl
  | negSucc k =>
    change natMulAb A a (k + 1) = A.neg (A.neg (natMulAb A a (k + 1)))
    exact (ab_neg_neg A _).symm

private lemma intMulAb_add (A : AbGrp) (a : A.Carrier) (z₁ z₂ : Int) :
    intMulAb A a (z₁ + z₂) = A.add (intMulAb A a z₁) (intMulAb A a z₂) := by
  have hsub : ∀ m n : Nat,
      intMulAb A a (Int.ofNat m - Int.ofNat n) = A.add (natMulAb A a m) (A.neg (natMulAb A a n)) := by
    intro m n
    by_cases h : n ≤ m
    · have heq : Int.ofNat m - Int.ofNat n = Int.ofNat (m - n) := by
        change (m : Int) - (n : Int) = ((m - n : Nat) : Int); omega
      rw [heq]; dsimp [intMulAb]
      have hm : natMulAb A a m = A.add (natMulAb A a (m - n)) (natMulAb A a n) := by
        rw [← natMulAb_add, Nat.sub_add_cancel h]
      rw [hm, A.add_assoc, ab_add_right_neg, ab_add_zero]
    · have hlt : m < n := by omega
      have heq : Int.ofNat m - Int.ofNat n = Int.negSucc (n - m - 1) := by
        change (m : Int) - (n : Int) = -(((n - m - 1 : Nat) : Int) + 1); omega
      rw [heq]; dsimp [intMulAb]
      have hn : natMulAb A a n = A.add (natMulAb A a (n - m - 1 + 1)) (natMulAb A a m) := by
        rw [← natMulAb_add]; congr 1; omega
      rw [hn, ab_neg_add, A.add_comm (A.neg (natMulAb A a (n - m - 1 + 1))),
        ← A.add_assoc, ab_add_right_neg, A.zero_add]
  cases z₁ with
  | ofNat m =>
    cases z₂ with
    | ofNat n => exact natMulAb_add A a m n
    | negSucc n =>
      have : Int.ofNat m + Int.negSucc n = Int.ofNat m - Int.ofNat (n + 1) := by
        change (m : Int) + -(((n : Nat) : Int) + 1) = (m : Int) - ((n + 1 : Nat) : Int); omega
      rw [this]; exact hsub m (n + 1)
  | negSucc m =>
    cases z₂ with
    | ofNat n =>
      have : Int.negSucc m + Int.ofNat n = Int.ofNat n - Int.ofNat (m + 1) := by
        change -(((m : Nat) : Int) + 1) + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int); omega
      rw [this, A.add_comm]; exact hsub n (m + 1)
    | negSucc n =>
      have : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        change -(((m : Nat) : Int) + 1) + -(((n : Nat) : Int) + 1) = -(((m + n + 1 : Nat) : Int) + 1); omega
      rw [this]; dsimp [intMulAb]
      have heq : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [heq, natMulAb_add, ab_neg_add]

private lemma intMulAb_one (A : AbGrp) (a : A.Carrier) : intMulAb A a 1 = a := by
  dsimp [intMulAb, natMulAb]; exact A.zero_add a

private lemma abHom_map_natMul {A B : AbGrp} (f : AbHom A B) (a : A.Carrier) (n : Nat) :
    f.toFun (natMulAb A a n) = natMulAb B (f.toFun a) n := by
  induction n with
  | zero => exact abHom_map_zero f
  | succ n ih => dsimp [natMulAb]; rw [f.map_add, ih]

private lemma abHom_map_intMul {A B : AbGrp} (f : AbHom A B) (a : A.Carrier) (z : Int) :
    f.toFun (intMulAb A a z) = intMulAb B (f.toFun a) z := by
  cases z with
  | ofNat n => exact abHom_map_natMul f a n
  | negSucc n => dsimp [intMulAb]; rw [abHom_map_neg, abHom_map_natMul]

private lemma abHom_finInt_one_ext {A : AbGrp} {f g : AbHom (FinIntGrp 1) A}
    (h : f.toFun (fun _ => 1) = g.toFun (fun _ => 1)) : f = g := by
  apply abHom_ext; intro v
  let e1 : (FinIntGrp 1).Carrier := fun _ => 1
  have hv : v = intMulAb (FinIntGrp 1) e1 (v ⟨0, by decide⟩) := by
    funext i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    have h1 : ∀ z : Int, (intMulAb (FinIntGrp 1) e1 z) ⟨0, by decide⟩ = z := by
      have hn : ∀ k : Nat, (natMulAb (FinIntGrp 1) e1 k) ⟨0, by decide⟩ = (k : Int) := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          change (natMulAb (FinIntGrp 1) e1 k) ⟨0, by decide⟩ + 1 = ((k + 1 : Nat) : Int)
          rw [ih]; omega
      intro z
      cases z with
      | ofNat n => exact hn n
      | negSucc n =>
        change -((natMulAb (FinIntGrp 1) e1 (n + 1)) ⟨0, by decide⟩) = -(((n : Nat) : Int) + 1)
        rw [hn (n + 1)]; omega
    exact (h1 (v ⟨0, by decide⟩)).symm
  rw [hv, abHom_map_intMul, abHom_map_intMul, h]

/-- Functor `AbCat → PSigmaCat`: Yoneda restricted to `FreeAb_fg`. -/
private def abToPSigmaObj (A : AbGrp) : PSigmaObj where
  val n := AbHom (FinIntGrp n) A
  map f g := AbHom.compAb g f
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  preserves_terminal := by
    refine ⟨{ toFun := fun _ => A.zero, map_add := fun _ _ => (A.zero_add A.zero).symm }, fun g => ?_⟩
    apply abHom_ext; intro v
    have hv : v = (FinIntGrp 0).zero := funext fun i => Fin.elim0 i
    rw [hv, abHom_map_zero]
  preserves_prod m n a b := by
    let c : AbHom (FinIntGrp (m + n)) A :=
      { toFun := fun v => A.add (a.toFun (fun i => v ⟨i.val, by omega⟩))
          (b.toFun (fun j => v ⟨m + j.val, by omega⟩))
        map_add := fun v w => by
          have ha : a.toFun (fun i => v ⟨i.val, by omega⟩ + w ⟨i.val, by omega⟩) =
              A.add (a.toFun (fun i => v ⟨i.val, by omega⟩)) (a.toFun (fun i => w ⟨i.val, by omega⟩)) :=
            a.map_add (fun i => v ⟨i.val, by omega⟩) (fun i => w ⟨i.val, by omega⟩)
          have hb : b.toFun (fun j => v ⟨m + j.val, by omega⟩ + w ⟨m + j.val, by omega⟩) =
              A.add (b.toFun (fun j => v ⟨m + j.val, by omega⟩)) (b.toFun (fun j => w ⟨m + j.val, by omega⟩)) :=
            b.map_add (fun j => v ⟨m + j.val, by omega⟩) (fun j => w ⟨m + j.val, by omega⟩)
          change A.add (a.toFun (fun i => v ⟨i.val, by omega⟩ + w ⟨i.val, by omega⟩))
              (b.toFun (fun j => v ⟨m + j.val, by omega⟩ + w ⟨m + j.val, by omega⟩)) = _
          rw [ha, hb]
          exact ab_add4 A _ _ _ _ }
    refine ⟨c, ⟨?_, ?_⟩, ?_⟩
    · apply abHom_ext; intro v
      dsimp [c, AbHom.compAb, finInl]
      have h1 : (fun i : Fin m => if i.val < m then v i else 0) = v := by
        funext i; simp [i.isLt]
      have h2 : (fun j : Fin n => if h : m + j.val < m then v ⟨m + j.val, h⟩ else 0) = (FinIntGrp n).zero := by
        funext j
        have hnot : ¬ (m + j.val < m) := by omega
        simp [hnot]; rfl
      rw [congrArg a.toFun h1, congrArg b.toFun h2, abHom_map_zero, ab_add_zero]
    · apply abHom_ext; intro v
      dsimp [c, AbHom.compAb, finInr]
      have h1 : (fun i : Fin m => if h : m ≤ i.val then v ⟨i.val - m, by omega⟩ else 0) = (FinIntGrp m).zero := by
        funext i
        have hnot : ¬ (m ≤ i.val) := by omega
        simp [hnot]; rfl
      have h2 : (fun j : Fin n => if h : m ≤ m + j.val then v ⟨m + j.val - m, by omega⟩ else 0) = v := by
        funext j
        have hle : m ≤ m + j.val := by omega
        simp only [hle, ↓reduceDIte]
        exact congrArg v (Fin.ext (by dsimp; omega))
      rw [congrArg a.toFun h1, congrArg b.toFun h2, abHom_map_zero, A.zero_add]
    · intro c' ⟨hl, hr⟩
      apply abHom_ext; intro v
      have hv : v = (FinIntGrp (m + n)).add
          ((finInl m n).toFun (fun i => v ⟨i.val, by omega⟩))
          ((finInr m n).toFun (fun j => v ⟨m + j.val, by omega⟩)) := by
        funext k
        dsimp [FinIntGrp, finInl, finInr]
        by_cases hk : k.val < m
        · have hnot : ¬ (m ≤ k.val) := by omega
          simp [hk, hnot]
        · have hle : m ≤ k.val := by omega
          simp only [hk, hle, ↓reduceDIte]
          change v k = 0 + v ⟨m + (k.val - m), by omega⟩
          rw [Int.zero_add]
          exact (congrArg v (Fin.ext (by dsimp; omega))).symm
      have hl' := congrArg (fun (f : AbHom (FinIntGrp m) A) => f.toFun (fun i => v ⟨i.val, by omega⟩)) hl
      have hr' := congrArg (fun (f : AbHom (FinIntGrp n) A) => f.toFun (fun j => v ⟨m + j.val, by omega⟩)) hr
      dsimp [AbHom.compAb] at hl' hr'
      calc c'.toFun v
          = c'.toFun ((FinIntGrp (m + n)).add ((finInl m n).toFun (fun i => v ⟨i.val, by omega⟩))
              ((finInr m n).toFun (fun j => v ⟨m + j.val, by omega⟩))) := congrArg c'.toFun hv
        _ = A.add (c'.toFun ((finInl m n).toFun (fun i => v ⟨i.val, by omega⟩)))
              (c'.toFun ((finInr m n).toFun (fun j => v ⟨m + j.val, by omega⟩))) := c'.map_add _ _
        _ = A.add (a.toFun (fun i => v ⟨i.val, by omega⟩)) (b.toFun (fun j => v ⟨m + j.val, by omega⟩)) := by
            rw [hl', hr']

private def abToPSigma : Functor AbCat PSigmaCat where
  obj := abToPSigmaObj
  map f :=
    { app := fun _ g => AbHom.compAb f g
      naturality := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Standard morphisms in `FreeAbFgCat` for the Lawvere theory of abelian groups. -/
private def freeZeroHom : AbHom (FinIntGrp 1) (FinIntGrp 0) where
  toFun _ i := Fin.elim0 i
  map_add _ _ := funext fun i => Fin.elim0 i

private def freeAddHom : AbHom (FinIntGrp 1) (FinIntGrp (1 + 1)) where
  toFun v _ := v ⟨0, by decide⟩
  map_add _ _ := rfl

private def freeNegHom : AbHom (FinIntGrp 1) (FinIntGrp 1) where
  toFun v i := -v i
  map_add v w := funext fun i => by dsimp [FinIntGrp]; omega

private noncomputable def psigmaPair (X : PSigmaObj) (m n : Nat) (a : X.val m) (b : X.val n) : X.val (m + n) :=
  Classical.choose (X.preserves_prod m n a b)

private lemma psigmaPair_inl (X : PSigmaObj) (m n : Nat) (a : X.val m) (b : X.val n) :
    X.map (finInl m n) (psigmaPair X m n a b) = a :=
  (Classical.choose_spec (X.preserves_prod m n a b)).1.1

private lemma psigmaPair_inr (X : PSigmaObj) (m n : Nat) (a : X.val m) (b : X.val n) :
    X.map (finInr m n) (psigmaPair X m n a b) = b :=
  (Classical.choose_spec (X.preserves_prod m n a b)).1.2

private lemma psigmaPair_uniq (X : PSigmaObj) (m n : Nat) (a : X.val m) (b : X.val n)
    (c : X.val (m + n)) (hl : X.map (finInl m n) c = a) (hr : X.map (finInr m n) c = b) :
    c = psigmaPair X m n a b :=
  (Classical.choose_spec (X.preserves_prod m n a b)).2 c ⟨hl, hr⟩

private lemma psigma_map_comp_eq (X : PSigmaObj) {k m n : Nat}
    (g : FreeAbFgCat.Hom m n) (f : FreeAbFgCat.Hom k m) (h : FreeAbFgCat.Hom k n) (x : X.val n)
    (heq : AbHom.compAb g f = h) : X.map f (X.map g x) = X.map h x :=
  (X.map_comp g f x).symm.trans (congrArg (fun φ => X.map φ x) heq)

private noncomputable def psigmaToAbObj (X : PSigmaObj) : AbGrp where
  Carrier := X.val 1
  zero := X.map freeZeroHom (Classical.choose X.preserves_terminal)
  add a b := X.map freeAddHom (psigmaPair X 1 1 a b)
  neg a := X.map freeNegHom a
  add_assoc a b c := by
    let t := psigmaPair X (1 + 1) 1 (psigmaPair X 1 1 a b) c
    let fL : AbHom (FinIntGrp (1 + 1)) (FinIntGrp ((1 + 1) + 1)) :=
      { toFun := fun v k =>
          if k.val = 0 then v ⟨0, by decide⟩
          else if k.val = 1 then v ⟨0, by decide⟩
          else v ⟨1, by decide⟩
        map_add := fun v w => funext fun k => by
          dsimp [FinIntGrp]
          split
          · rfl
          · split <;> rfl }
    let fR : AbHom (FinIntGrp (1 + 1)) (FinIntGrp ((1 + 1) + 1)) :=
      { toFun := fun v k =>
          if k.val = 0 then v ⟨0, by decide⟩
          else v ⟨1, by decide⟩
        map_add := fun v w => funext fun k => by
          dsimp [FinIntGrp]
          split <;> rfl }
    have hL : X.map fL t = psigmaPair X 1 1 (X.map freeAddHom (psigmaPair X 1 1 a b)) c := by
      apply psigmaPair_uniq
      · refine (psigma_map_comp_eq X fL (finInl 1 1) (AbHom.compAb (finInl (1 + 1) 1) freeAddHom) t ?_).trans ?_
        · apply abHom_ext; intro v; funext k
          rcases k with ⟨k, hk⟩
          have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases this with rfl | rfl | rfl <;> rfl
        · exact (X.map_comp (finInl (1 + 1) 1) freeAddHom t).trans (congrArg (X.map freeAddHom) (psigmaPair_inl ..))
      · refine (psigma_map_comp_eq X fL (finInr 1 1) (finInr (1 + 1) 1) t ?_).trans (psigmaPair_inr ..)
        apply abHom_ext; intro v; funext k
        rcases k with ⟨k, hk⟩
        have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases this with rfl | rfl | rfl <;> rfl
    have hR : X.map fR t = psigmaPair X 1 1 a (X.map freeAddHom (psigmaPair X 1 1 b c)) := by
      apply psigmaPair_uniq
      · refine (psigma_map_comp_eq X fR (finInl 1 1) (AbHom.compAb (finInl (1 + 1) 1) (finInl 1 1)) t ?_).trans ?_
        · apply abHom_ext; intro v; funext k
          rcases k with ⟨k, hk⟩
          have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases this with rfl | rfl | rfl <;> rfl
        · exact (X.map_comp (finInl (1 + 1) 1) (finInl 1 1) t).trans
            ((congrArg (X.map (finInl 1 1)) (psigmaPair_inl ..)).trans (psigmaPair_inl ..))
      · let gBC : AbHom (FinIntGrp (1 + 1)) (FinIntGrp ((1 + 1) + 1)) :=
          { toFun := fun v k =>
              if k.val = 0 then 0
              else if k.val = 1 then v ⟨0, by decide⟩
              else v ⟨1, by decide⟩
            map_add := fun v w => funext fun k => by
              dsimp [FinIntGrp]
              split
              · rfl
              · split <;> rfl }
        have hgBC : X.map gBC t = psigmaPair X 1 1 b c := by
          apply psigmaPair_uniq
          · refine (psigma_map_comp_eq X gBC (finInl 1 1) (AbHom.compAb (finInl (1 + 1) 1) (finInr 1 1)) t ?_).trans ?_
            · apply abHom_ext; intro v; funext k
              rcases k with ⟨k, hk⟩
              have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
              rcases this with rfl | rfl | rfl <;> rfl
            · exact (X.map_comp (finInl (1 + 1) 1) (finInr 1 1) t).trans
                ((congrArg (X.map (finInr 1 1)) (psigmaPair_inl ..)).trans (psigmaPair_inr ..))
          · refine (psigma_map_comp_eq X gBC (finInr 1 1) (finInr (1 + 1) 1) t ?_).trans (psigmaPair_inr ..)
            apply abHom_ext; intro v; funext k
            rcases k with ⟨k, hk⟩
            have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
            rcases this with rfl | rfl | rfl <;> rfl
        refine (psigma_map_comp_eq X fR (finInr 1 1) (AbHom.compAb gBC freeAddHom) t ?_).trans ?_
        · apply abHom_ext; intro v; funext k
          rcases k with ⟨k, hk⟩
          have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases this with rfl | rfl | rfl <;> rfl
        · exact (X.map_comp gBC freeAddHom t).trans (congrArg (X.map freeAddHom) hgBC)
    rw [← hL, ← hR]
    refine (X.map_comp fL freeAddHom t).symm.trans ?_
    refine (congrArg (fun φ => X.map φ t) ?_).trans (X.map_comp fR freeAddHom t)
    apply abHom_ext; intro v; funext k
    rcases k with ⟨k, hk⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  zero_add a := by
    let p0 : AbHom (FinIntGrp (1 + 1)) (FinIntGrp 1) :=
      { toFun := fun v _ => v ⟨1, by decide⟩
        map_add := fun _ _ => rfl }
    have hp : X.map p0 a = psigmaPair X 1 1 (X.map freeZeroHom (Classical.choose X.preserves_terminal)) a := by
      apply psigmaPair_uniq
      · let t0 : AbHom (FinIntGrp 0) (FinIntGrp 1) := { toFun := fun _ _ => 0, map_add := fun _ _ => rfl }
        have h0 : X.map t0 a = Classical.choose X.preserves_terminal :=
          Classical.choose_spec X.preserves_terminal (X.map t0 a)
        refine (psigma_map_comp_eq X p0 (finInl 1 1) (AbHom.compAb t0 freeZeroHom) a ?_).trans ?_
        · apply abHom_ext; intro v; funext k
          rcases k with ⟨k, hk⟩
          have : k = 0 := by omega
          subst this; rfl
        · exact (X.map_comp t0 freeZeroHom a).trans (congrArg (X.map freeZeroHom) h0)
      · refine (psigma_map_comp_eq X p0 (finInr 1 1) (AbHom.idAb (FinIntGrp 1)) a ?_).trans (X.map_id 1 a)
        apply abHom_ext; intro v; funext k
        rcases k with ⟨k, hk⟩
        have : k = 0 := by omega
        subst this; rfl
    rw [← hp]
    refine (psigma_map_comp_eq X p0 freeAddHom (AbHom.idAb (FinIntGrp 1)) a ?_).trans (X.map_id 1 a)
    apply abHom_ext; intro v; funext k
    rcases k with ⟨k, hk⟩
    have : k = 0 := by omega
    subst this; rfl
  add_comm a b := by
    let swap : AbHom (FinIntGrp (1 + 1)) (FinIntGrp (1 + 1)) :=
      { toFun := fun v k => if k.val = 0 then v ⟨1, by decide⟩ else v ⟨0, by decide⟩
        map_add := fun v w => funext fun k => by dsimp [FinIntGrp]; split <;> rfl }
    have hsw : X.map swap (psigmaPair X 1 1 a b) = psigmaPair X 1 1 b a := by
      apply psigmaPair_uniq
      · refine (psigma_map_comp_eq X swap (finInl 1 1) (finInr 1 1) _ ?_).trans (psigmaPair_inr ..)
        apply abHom_ext; intro v; funext k
        rcases k with ⟨k, hk⟩
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> rfl
      · refine (psigma_map_comp_eq X swap (finInr 1 1) (finInl 1 1) _ ?_).trans (psigmaPair_inl ..)
        apply abHom_ext; intro v; funext k
        rcases k with ⟨k, hk⟩
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> rfl
    rw [← hsw]
    refine (psigma_map_comp_eq X swap freeAddHom freeAddHom _ ?_).symm
    apply abHom_ext; intro v; funext k
    rcases k with ⟨k, hk⟩
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  add_left_neg a := by
    let fNeg : AbHom (FinIntGrp (1 + 1)) (FinIntGrp 1) :=
      { toFun := fun v _ => -(v ⟨0, by decide⟩) + v ⟨1, by decide⟩
        map_add := fun v w => funext fun _ => by
          dsimp [FinIntGrp]; omega }
    have hf : X.map fNeg a = psigmaPair X 1 1 (X.map freeNegHom a) a := by
      apply psigmaPair_uniq
      · refine psigma_map_comp_eq X fNeg (finInl 1 1) freeNegHom a ?_
        apply abHom_ext; intro v; funext k
        rcases k with ⟨k, hk⟩
        have : k = 0 := by omega
        subst this; dsimp [AbHom.compAb, fNeg, finInl, freeNegHom]; omega
      · refine (psigma_map_comp_eq X fNeg (finInr 1 1) (AbHom.idAb (FinIntGrp 1)) a ?_).trans (X.map_id 1 a)
        apply abHom_ext; intro v; funext k
        rcases k with ⟨k, hk⟩
        have : k = 0 := by omega
        subst this; dsimp [AbHom.compAb, fNeg, finInr, FreeAbFgCat, AbHom.idAb]; omega
    rw [← hf]
    let t0 : AbHom (FinIntGrp 0) (FinIntGrp 1) := { toFun := fun _ _ => 0, map_add := fun _ _ => rfl }
    have h0 : X.map t0 a = Classical.choose X.preserves_terminal :=
      Classical.choose_spec X.preserves_terminal (X.map t0 a)
    refine (psigma_map_comp_eq X fNeg freeAddHom (AbHom.compAb t0 freeZeroHom) a ?_).trans ?_
    · apply abHom_ext; intro v; funext k
      rcases k with ⟨k, hk⟩
      have : k = 0 := by omega
      subst this; dsimp [AbHom.compAb, fNeg, freeAddHom, t0, freeZeroHom]; omega
    · exact (X.map_comp t0 freeZeroHom a).trans (congrArg (X.map freeZeroHom) h0)

private lemma psigmaHom_ext {X Y : PSigmaObj} {α β : PSigmaHom X Y}
    (h : ∀ n x, α.app n x = β.app n x) : α = β := by
  cases α; cases β; congr; funext n; funext x; exact h n x

private noncomputable def psigmaToAb : Functor PSigmaCat AbCat where
  obj := psigmaToAbObj
  map {X Y} α :=
    { toFun := α.app 1
      map_add := fun a b => by
        dsimp [psigmaToAbObj]
        refine (α.naturality freeAddHom (psigmaPair X 1 1 a b)).symm.trans ?_
        congr 1
        apply psigmaPair_uniq Y 1 1 (α.app 1 a) (α.app 1 b)
        · exact (α.naturality (finInl 1 1) (psigmaPair X 1 1 a b)).trans (congrArg (α.app 1) (psigmaPair_inl X 1 1 a b))
        · exact (α.naturality (finInr 1 1) (psigmaPair X 1 1 a b)).trans (congrArg (α.app 1) (psigmaPair_inr X 1 1 a b)) }
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def psigma_unit_iso_hom (A : AbGrp) :
    AbHom A (psigmaToAbObj (abToPSigmaObj A)) :=
  { toFun := fun a =>
      { toFun := fun v => intMulAb A a (v ⟨0, by decide⟩)
        map_add := fun v w => intMulAb_add A a (v ⟨0, by decide⟩) (w ⟨0, by decide⟩) }
    map_add := fun a b => by
      apply abHom_finInt_one_ext
      let fa : AbHom (FinIntGrp 1) A :=
        { toFun := fun v => intMulAb A a (v ⟨0, by decide⟩)
          map_add := fun v w => intMulAb_add A a (v ⟨0, by decide⟩) (w ⟨0, by decide⟩) }
      let fb : AbHom (FinIntGrp 1) A :=
        { toFun := fun v => intMulAb A b (v ⟨0, by decide⟩)
          map_add := fun v w => intMulAb_add A b (v ⟨0, by decide⟩) (w ⟨0, by decide⟩) }
      let fab : AbHom (FinIntGrp (1 + 1)) A :=
        { toFun := fun v => A.add (intMulAb A a (v ⟨0, by decide⟩)) (intMulAb A b (v ⟨1, by decide⟩))
          map_add := fun v w => by
            change A.add (intMulAb A a (v ⟨0, by decide⟩ + w ⟨0, by decide⟩))
                (intMulAb A b (v ⟨1, by decide⟩ + w ⟨1, by decide⟩)) = _
            rw [intMulAb_add, intMulAb_add]
            exact ab_add4 A _ _ _ _ }
      have hp : fab = psigmaPair (abToPSigmaObj A) 1 1 fa fb := by
        apply psigmaPair_uniq (abToPSigmaObj A) 1 1 fa fb fab
        · apply abHom_finInt_one_ext
          dsimp [abToPSigmaObj, AbHom.compAb, fab, fa, finInl]
          rw [intMulAb_one]; exact ab_add_zero A a
        · apply abHom_finInt_one_ext
          dsimp [abToPSigmaObj, AbHom.compAb, fab, fb, finInr]
          rw [intMulAb_one]; exact A.zero_add b
      change intMulAb A (A.add a b) 1 = ((psigmaPair (abToPSigmaObj A) 1 1 fa fb).compAb freeAddHom).toFun (fun _ => 1)
      rw [← hp, intMulAb_one]
      dsimp [AbHom.compAb, fab, freeAddHom]
      rw [intMulAb_one, intMulAb_one] }

private noncomputable def psigmaUnitIso :
    NatIso (Functor.idCat AbCat) (psigmaToAb.compCat abToPSigma) where
  hom :=
    { app := psigma_unit_iso_hom
      naturality := fun {A B} f => by
        apply abHom_ext; intro a
        apply abHom_finInt_one_ext
        exact (congrArg f.toFun (intMulAb_one A a)).trans (intMulAb_one B (f.toFun a)).symm }
  inv :=
    { app := fun A =>
        { toFun := fun g => g.toFun (fun _ => 1)
          map_add := fun g₁ g₂ => by
            dsimp [Functor.compCat, psigmaToAb, abToPSigma, psigmaToAbObj, abToPSigmaObj]
            let p := psigmaPair (abToPSigmaObj A) 1 1 g₁ g₂
            have h1 : p.toFun (fun _ => 1) = A.add (g₁.toFun (fun _ => 1)) (g₂.toFun (fun _ => 1)) := by
              have hv : (fun _ : Fin (1 + 1) => (1 : Int)) =
                  (FinIntGrp (1 + 1)).add ((finInl 1 1).toFun (fun _ => 1)) ((finInr 1 1).toFun (fun _ => 1)) := by
                funext k; rcases k with ⟨k, hk⟩
                have : k = 0 ∨ k = 1 := by omega
                rcases this with rfl | rfl <;> rfl
              have hl : p.toFun ((finInl 1 1).toFun (fun _ => 1)) = g₁.toFun (fun _ => 1) :=
                congrArg (fun (f : AbHom (FinIntGrp 1) A) => f.toFun (fun _ => 1))
                  (psigmaPair_inl (abToPSigmaObj A) 1 1 g₁ g₂)
              have hr : p.toFun ((finInr 1 1).toFun (fun _ => 1)) = g₂.toFun (fun _ => 1) :=
                congrArg (fun (f : AbHom (FinIntGrp 1) A) => f.toFun (fun _ => 1))
                  (psigmaPair_inr (abToPSigmaObj A) 1 1 g₁ g₂)
              exact (congrArg p.toFun hv).trans ((p.map_add _ _).trans (by rw [hl, hr]))
            exact h1 }
      naturality := fun _ => rfl }
  hom_inv A := by
    apply abHom_ext; intro g
    apply abHom_finInt_one_ext
    dsimp [AbCat, AbHom.compAb, AbHom.idAb, psigma_unit_iso_hom]
    exact intMulAb_one A _
  inv_hom A := by
    apply abHom_ext; intro a
    dsimp [AbCat, AbHom.compAb, AbHom.idAb, psigma_unit_iso_hom]
    exact intMulAb_one A a

/-- Evaluation morphism `FinIntGrp 1 → FinIntGrp n` determined by `v : FinIntGrp n`. -/
private def evalHom {n : Nat} (v : (FinIntGrp n).Carrier) : AbHom (FinIntGrp 1) (FinIntGrp n) where
  toFun c i := c ⟨0, by decide⟩ * v i
  map_add c₁ c₂ := funext fun i => Int.add_mul (c₁ ⟨0, by decide⟩) (c₂ ⟨0, by decide⟩) (v i)

private lemma evalHom_comp {m n : Nat} (f : AbHom (FinIntGrp m) (FinIntGrp n)) (v : (FinIntGrp m).Carrier) :
    AbHom.compAb f (evalHom v) = evalHom (f.toFun v) := by
  apply abHom_finInt_one_ext
  dsimp [AbHom.compAb]
  have h1 : (evalHom v).toFun (fun _ => 1) = v := by
    funext i; dsimp [evalHom]; exact Int.one_mul (v i)
  have h2 : (evalHom (f.toFun v)).toFun (fun _ => 1) = f.toFun v := by
    funext i; dsimp [evalHom]; exact Int.one_mul (f.toFun v i)
  rw [h1, h2]

/-- Forward counit map `X.val n → AbHom (FinIntGrp n) (psigmaToAbObj X)`. -/
private noncomputable def psigmaEvalHom (X : PSigmaObj) (n : Nat) (x : X.val n) :
    AbHom (FinIntGrp n) (psigmaToAbObj X) where
  toFun v := X.map (evalHom v) x
  map_add v w := by
    dsimp [psigmaToAbObj]
    let eVW : AbHom (FinIntGrp (1 + 1)) (FinIntGrp n) :=
      { toFun := fun c i => c ⟨0, by decide⟩ * v i + c ⟨1, by decide⟩ * w i
        map_add := fun c₁ c₂ => funext fun i => by
          dsimp [FinIntGrp]; rw [Int.add_mul, Int.add_mul]; omega }
    have hp : X.map eVW x = psigmaPair X 1 1 (X.map (evalHom v) x) (X.map (evalHom w) x) := by
      apply psigmaPair_uniq
      · refine psigma_map_comp_eq X eVW (finInl 1 1) (evalHom v) x ?_
        apply abHom_ext; intro c; funext i
        dsimp [AbHom.compAb, eVW, finInl, evalHom]
        rw [Int.zero_mul, Int.add_zero]
      · refine psigma_map_comp_eq X eVW (finInr 1 1) (evalHom w) x ?_
        apply abHom_ext; intro c; funext i
        dsimp [AbHom.compAb, eVW, finInr, evalHom]
        rw [Int.zero_mul, Int.zero_add]
    rw [← hp]
    refine (psigma_map_comp_eq X eVW freeAddHom (evalHom ((FinIntGrp n).add v w)) x ?_).symm
    apply abHom_ext; intro c; funext i
    dsimp [AbHom.compAb, eVW, freeAddHom, evalHom, FinIntGrp]
    exact (Int.mul_add (c ⟨0, by decide⟩) (v i) (w i)).symm

/-- Inverse of the counit at `X : PSigmaObj` and `n : Nat`, built by induction on `n`. -/
private noncomputable def psigmaCounitInvApp (X : PSigmaObj) :
    (n : Nat) → AbHom (FinIntGrp n) (psigmaToAbObj X) → X.val n
  | 0, _ => Classical.choose X.preserves_terminal
  | n + 1, g =>
    psigmaPair X n 1
      (psigmaCounitInvApp X n (AbHom.compAb g (finInl n 1)))
      ((AbHom.compAb g (finInr n 1)).toFun (fun _ => 1))

private lemma psigmaCounit_hom_inv (X : PSigmaObj) (n : Nat) (x : X.val n) :
    psigmaCounitInvApp X n (psigmaEvalHom X n x) = x := by
  induction n with
  | zero => exact (Classical.choose_spec X.preserves_terminal x).symm
  | succ n ih =>
    dsimp [psigmaCounitInvApp]
    symm
    apply psigmaPair_uniq
    · have h1 := ih (X.map (finInl n 1) x)
      rw [← h1]
      congr 1
      apply abHom_ext; intro v
      dsimp [psigmaEvalHom, AbHom.compAb]
      refine psigma_map_comp_eq X (finInl n 1) (evalHom v) (evalHom ((finInl n 1).toFun v)) x ?_
      exact evalHom_comp (finInl n 1) v
    · dsimp [psigmaEvalHom, AbHom.compAb]
      have heq : evalHom ((finInr n 1).toFun (fun _ => 1)) = finInr n 1 := by
        apply abHom_ext; intro c; funext i
        dsimp [evalHom, finInr]
        by_cases hi : n ≤ i.val
        · simp only [hi, ↓reduceDIte]
          exact (Int.mul_one _).trans (congrArg c (Fin.ext (by omega)))
        · simp [hi]
      exact congrArg (fun φ => X.map φ x) heq.symm

private lemma psigmaCounit_inv_hom (X : PSigmaObj) (n : Nat) (g : AbHom (FinIntGrp n) (psigmaToAbObj X)) :
    psigmaEvalHom X n (psigmaCounitInvApp X n g) = g := by
  induction n with
  | zero =>
    apply abHom_ext; intro v
    have hv : v = (FinIntGrp 0).zero := funext fun i => Fin.elim0 i
    rw [hv]
    dsimp [psigmaEvalHom, psigmaCounitInvApp]
    exact (congrArg (fun φ => X.map φ (Classical.choose X.preserves_terminal))
      (abHom_ext fun _ => funext fun i => Fin.elim0 i)).trans (abHom_map_zero g).symm
  | succ n ih =>
    have hl : AbHom.compAb (psigmaEvalHom X (n + 1) (psigmaCounitInvApp X (n + 1) g)) (finInl n 1) =
        AbHom.compAb g (finInl n 1) := by
      rw [← ih (AbHom.compAb g (finInl n 1))]
      apply abHom_ext; intro v
      dsimp [psigmaEvalHom, AbHom.compAb, psigmaCounitInvApp]
      refine (congrArg (fun φ => X.map φ _) (evalHom_comp (finInl n 1) v).symm).trans ?_
      exact (X.map_comp (finInl n 1) (evalHom v) _).trans (congrArg (X.map (evalHom v)) (psigmaPair_inl ..))
    have hr : AbHom.compAb (psigmaEvalHom X (n + 1) (psigmaCounitInvApp X (n + 1) g)) (finInr n 1) =
        AbHom.compAb g (finInr n 1) := by
      apply abHom_finInt_one_ext
      dsimp [psigmaEvalHom, AbHom.compAb, psigmaCounitInvApp]
      have heq : evalHom ((finInr n 1).toFun (fun _ => 1)) = finInr n 1 := by
        apply abHom_ext; intro c; funext i
        dsimp [evalHom, finInr]
        by_cases hi : n ≤ i.val
        · simp only [hi, ↓reduceDIte]
          exact (Int.mul_one _).trans (congrArg c (Fin.ext (by omega)))
        · simp [hi]
      exact (congrArg (fun φ => X.map φ _) heq).trans (psigmaPair_inr ..)
    have huniq := (abToPSigmaObj (psigmaToAbObj X)).preserves_prod n 1
      (AbHom.compAb g (finInl n 1)) (AbHom.compAb g (finInr n 1))
    obtain ⟨_, _, hc_uniq⟩ := huniq
    exact (hc_uniq _ ⟨hl, hr⟩).trans (hc_uniq g ⟨rfl, rfl⟩).symm

private noncomputable def psigmaCounitIso :
    NatIso (abToPSigma.compCat psigmaToAb) (Functor.idCat PSigmaCat) where
  hom :=
    { app := fun (X : PSigmaObj) =>
        { app := psigmaCounitInvApp X
          naturality := fun {m n} f g => by
            change X.map f (psigmaCounitInvApp X n g) = psigmaCounitInvApp X m (AbHom.compAb g f)
            rw [← psigmaCounit_hom_inv X m (X.map f (psigmaCounitInvApp X n g))]
            congr 1
            have hinv := psigmaCounit_inv_hom X n g
            apply abHom_ext; intro v
            dsimp [psigmaEvalHom, AbHom.compAb]
            refine (psigma_map_comp_eq X f (evalHom v) (evalHom (f.toFun v)) _ (evalHom_comp f v)).trans ?_
            exact congrArg (fun (h : AbHom (FinIntGrp n) (psigmaToAbObj X)) => h.toFun (f.toFun v)) hinv }
      naturality := fun {X Y} α => by
        apply psigmaHom_ext; intro n g
        change α.app n (psigmaCounitInvApp X n g) =
          psigmaCounitInvApp Y n (AbHom.compAb (psigmaToAb.map α) g)
        rw [← psigmaCounit_hom_inv Y n (α.app n (psigmaCounitInvApp X n g))]
        congr 1
        apply abHom_ext; intro v
        dsimp [psigmaEvalHom, psigmaToAb, AbHom.compAb]
        exact (α.naturality (evalHom v) _).trans
          (congrArg (α.app 1) (congrArg (fun (h : AbHom (FinIntGrp n) (psigmaToAbObj X)) => h.toFun v)
            (psigmaCounit_inv_hom X n g))) }
  inv :=
    { app := fun (X : PSigmaObj) =>
        { app := psigmaEvalHom X
          naturality := fun {m n} f x => by
            apply abHom_ext; intro v
            dsimp [psigmaEvalHom, abToPSigma, abToPSigmaObj, AbHom.compAb]
            exact (psigma_map_comp_eq X f (evalHom v) (evalHom (f.toFun v)) x (evalHom_comp f v)).symm }
      naturality := fun {X Y} α => by
        apply psigmaHom_ext; intro n x
        apply abHom_ext; intro v
        dsimp [PSigmaCat, Functor.idCat, Functor.compCat, abToPSigma, psigmaToAb, abToPSigmaObj, psigmaEvalHom, AbHom.compAb]
        exact (α.naturality (evalHom v) x).symm }
  hom_inv X := psigmaHom_ext fun n x => psigmaCounit_hom_inv X n x
  inv_hom X := psigmaHom_ext fun n g => psigmaCounit_inv_hom X n g

private theorem part3_animation_equiv : Nonempty (CatEquiv AbCat PSigmaCat) :=
  ⟨{ toFun := abToPSigma, invFun := psigmaToAb, unitIso := psigmaUnitIso, counitIso := psigmaCounitIso }⟩

/-!
## Part 4: Concrete Homological Instantiation (`KAbCat → AbCat`) and Obstruction
-/

/-! ### 4.1 Free abelian group universal property -/

private noncomputable def freeGen {S : Type} (s : S) : (FreeAbGrp S).Carrier :=
  ⟨fun t => if Classical.propDecidable (t = s) |>.decide then 1 else 0,
   ⟨[s], fun t ht => by
     by_cases h : t = s
     · subst h; exact List.mem_cons_self ..
     · exfalso; apply ht; simp [h]⟩⟩

private lemma freeGen_apply_self {S : Type} (s : S) : (freeGen s).val s = 1 := by
  dsimp [freeGen]; simp

private lemma freeGen_apply_ne {S : Type} {s t : S} (h : t ≠ s) : (freeGen s).val t = 0 := by
  dsimp [freeGen]; simp [h]

private noncomputable def dedupList {S : Type} : List S → List S
  | [] => []
  | a :: l =>
    if Classical.propDecidable (a ∈ l) |>.decide then dedupList l else a :: dedupList l

private lemma mem_dedupList {S : Type} (l : List S) (x : S) : x ∈ dedupList l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons a l ih =>
    dsimp [dedupList]
    by_cases h : a ∈ l
    · simp only [h, decide_true, ↓reduceIte, ih]
      exact ⟨fun hx => List.mem_cons_of_mem a hx, fun hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h
        · exact hx'⟩
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

private lemma nodup_dedupList {S : Type} (l : List S) : (dedupList l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    dsimp [dedupList]
    by_cases h : a ∈ l
    · simp only [h, decide_true, ↓reduceIte]; exact ih
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h ((mem_dedupList l a).mp hm), ih⟩

private def abSumList (A : AbGrp) {S : Type} (f : S → A.Carrier) : List S → A.Carrier
  | [] => A.zero
  | a :: l => A.add (f a) (abSumList A f l)

private lemma abSumList_add (A : AbGrp) {S : Type} (f g : S → A.Carrier) (l : List S) :
    abSumList A (fun s => A.add (f s) (g s)) l = A.add (abSumList A f l) (abSumList A g l) := by
  induction l with
  | nil => exact (A.zero_add A.zero).symm
  | cons a l ih =>
    dsimp [abSumList]
    rw [ih, A.add_assoc, ← A.add_assoc (g a) (abSumList A f l) (abSumList A g l),
      A.add_comm (g a) (abSumList A f l), A.add_assoc (abSumList A f l) (g a) (abSumList A g l),
      ← A.add_assoc]

private lemma abSumList_zero_of_all {A : AbGrp} {S : Type} {f : S → A.Carrier} {l : List S}
    (h : ∀ s ∈ l, f s = A.zero) : abSumList A f l = A.zero := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    dsimp [abSumList]
    rw [h a (List.mem_cons_self ..), A.zero_add, ih (fun s hs => h s (List.mem_cons_of_mem a hs))]

private lemma abSumList_eq_of_nodup_supp {A : AbGrp} {S : Type} {f : S → A.Carrier}
    {l₁ l₂ : List S} (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (hs₁ : ∀ s, f s ≠ A.zero → s ∈ l₁) (hs₂ : ∀ s, f s ≠ A.zero → s ∈ l₂) :
    abSumList A f l₁ = abSumList A f l₂ := by
  induction l₁ generalizing l₂ f with
  | nil =>
    dsimp [abSumList]
    symm
    apply abSumList_zero_of_all
    intro s _
    apply Classical.byContradiction
    intro hne
    exact List.not_mem_nil (hs₁ s hne)
  | cons a l₁ ih =>
    rw [List.nodup_cons] at hnd₁
    dsimp [abSumList]
    by_cases ha : f a = A.zero
    · rw [ha, A.zero_add]
      apply ih hnd₁.2 hnd₂
      · intro s hs
        rcases List.mem_cons.mp (hs₁ s hs) with rfl | hmem
        · exact False.elim (hs ha)
        · exact hmem
      · exact hs₂
    · have ha₂ : a ∈ l₂ := hs₂ a ha
      -- Split l₂ around a
      have hsplit : ∀ (L : List S), L.Nodup → a ∈ L →
          ∃ L', L'.Nodup ∧ (∀ x, x ∈ L' ↔ x ∈ L ∧ x ≠ a) ∧ abSumList A f L = A.add (f a) (abSumList A f L') := by
        intro L hL hmem
        induction L with
        | nil => cases hmem
        | cons b bs ihL =>
          rw [List.nodup_cons] at hL
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · refine ⟨bs, hL.2, fun x => ⟨fun hx => ⟨List.mem_cons_of_mem _ hx, fun h => hL.1 (h ▸ hx)⟩,
              fun ⟨hx, hne⟩ => by rcases List.mem_cons.mp hx with rfl | hx'; exact False.elim (hne rfl); exact hx'⟩, rfl⟩
          · obtain ⟨L', hL'nd, hL'mem, hL'sum⟩ := ihL hL.2 hmem'
            have hbne : b ≠ a := fun h => hL.1 (h ▸ hmem')
            refine ⟨b :: L', List.nodup_cons.mpr ⟨fun hb => hL.1 ((hL'mem b).mp hb).1, hL'nd⟩, fun x => ?_, ?_⟩
            · simp only [List.mem_cons, hL'mem]
              constructor
              · rintro (rfl | ⟨hx, hne⟩)
                · exact ⟨Or.inl rfl, hbne⟩
                · exact ⟨Or.inr hx, hne⟩
              · rintro ⟨rfl | hx, hne⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hx, hne⟩
            · dsimp [abSumList]
              rw [hL'sum, ← A.add_assoc, A.add_comm (f b) (f a), A.add_assoc]
      obtain ⟨l₂', hnd₂', hmem₂', hsum₂⟩ := hsplit l₂ hnd₂ ha₂
      rw [hsum₂]
      congr 1
      let f' : S → A.Carrier := fun s => if Classical.propDecidable (s = a) |>.decide then A.zero else f s
      have hcongr : ∀ (L : List S), a ∉ L → abSumList A f L = abSumList A f' L := by
        intro L hnot
        induction L with
        | nil => rfl
        | cons x xs ihL =>
          dsimp [abSumList]
          have hxa : x ≠ a := fun h => hnot (h ▸ List.mem_cons_self ..)
          have hfx : f' x = f x := by dsimp [f']; simp [hxa]
          rw [hfx, ihL (fun hm => hnot (List.mem_cons_of_mem x hm))]
      rw [hcongr l₁ hnd₁.1, hcongr l₂' (fun hm => ((hmem₂' a).mp hm).2 rfl)]
      apply ih hnd₁.2 hnd₂'
      · intro s hs
        have hsa : s ≠ a := by
          intro h; subst h; apply hs; dsimp [f']; simp
        have hfs : f s ≠ A.zero := by
          intro h; apply hs; dsimp [f']; simp [hsa, h]
        rcases List.mem_cons.mp (hs₁ s hfs) with rfl | hmem
        · exact False.elim (hsa rfl)
        · exact hmem
      · intro s hs
        have hsa : s ≠ a := by
          intro h; subst h; apply hs; dsimp [f']; simp
        have hfs : f s ≠ A.zero := by
          intro h; apply hs; dsimp [f']; simp [hsa, h]
        exact (hmem₂' s).mpr ⟨hs₂ s hfs, hsa⟩

private noncomputable def freeLift {S : Type} {A : AbGrp} (φ : S → A.Carrier) :
    AbHom (FreeAbGrp S) A where
  toFun x := abSumList A (fun s => intMulAb A (φ s) (x.val s)) (dedupList (Classical.choose x.property))
  map_add x y := by
    let lx := dedupList (Classical.choose x.property)
    let ly := dedupList (Classical.choose y.property)
    let lxy := dedupList (Classical.choose ((FreeAbGrp S).add x y).property)
    let lall := dedupList (lx ++ ly ++ lxy)
    have hnd_all : lall.Nodup := nodup_dedupList _
    have hx_eq : abSumList A (fun s => intMulAb A (φ s) (x.val s)) lx =
        abSumList A (fun s => intMulAb A (φ s) (x.val s)) lall := by
      apply abSumList_eq_of_nodup_supp (nodup_dedupList _) hnd_all
      · intro s hs
        rw [mem_dedupList]
        apply Classical.choose_spec x.property
        intro h0; apply hs; rw [h0]; rfl
      · intro s hs
        rw [mem_dedupList]
        apply List.mem_append_left
        apply List.mem_append_left
        rw [mem_dedupList]
        apply Classical.choose_spec x.property
        intro h0; apply hs; rw [h0]; rfl
    have hy_eq : abSumList A (fun s => intMulAb A (φ s) (y.val s)) ly =
        abSumList A (fun s => intMulAb A (φ s) (y.val s)) lall := by
      apply abSumList_eq_of_nodup_supp (nodup_dedupList _) hnd_all
      · intro s hs
        rw [mem_dedupList]
        apply Classical.choose_spec y.property
        intro h0; apply hs; rw [h0]; rfl
      · intro s hs
        rw [mem_dedupList]
        apply List.mem_append_left
        apply List.mem_append_right
        rw [mem_dedupList]
        apply Classical.choose_spec y.property
        intro h0; apply hs; rw [h0]; rfl
    have hxy_eq : abSumList A (fun s => intMulAb A (φ s) (((FreeAbGrp S).add x y).val s)) lxy =
        abSumList A (fun s => intMulAb A (φ s) (((FreeAbGrp S).add x y).val s)) lall := by
      apply abSumList_eq_of_nodup_supp (nodup_dedupList _) hnd_all
      · intro s hs
        rw [mem_dedupList]
        apply Classical.choose_spec ((FreeAbGrp S).add x y).property
        intro h0; apply hs; rw [h0]; rfl
      · intro s hs
        rw [mem_dedupList]
        apply List.mem_append_right
        rw [mem_dedupList]
        apply Classical.choose_spec ((FreeAbGrp S).add x y).property
        intro h0; apply hs; rw [h0]; rfl
    rw [hx_eq, hy_eq, hxy_eq, ← abSumList_add]
    congr 1; funext s
    exact intMulAb_add A (φ s) (x.val s) (y.val s)

private lemma freeLift_gen {S : Type} {A : AbGrp} (φ : S → A.Carrier) (s : S) :
    (freeLift φ).toFun (freeGen s) = φ s := by
  dsimp [freeLift]
  have heq : abSumList A (fun t => intMulAb A (φ t) ((freeGen s).val t))
      (dedupList (Classical.choose (freeGen s).property)) =
      abSumList A (fun t => intMulAb A (φ t) ((freeGen s).val t)) [s] := by
    apply abSumList_eq_of_nodup_supp (nodup_dedupList _) (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
    · intro t ht
      rw [mem_dedupList]
      apply Classical.choose_spec (freeGen s).property
      intro h0; apply ht; rw [h0]; rfl
    · intro t ht
      by_cases h : t = s
      · subst h; exact List.mem_cons_self ..
      · exfalso; apply ht; rw [freeGen_apply_ne h]; rfl
  rw [heq]
  dsimp [abSumList]
  rw [freeGen_apply_self, intMulAb_one, ab_add_zero]

private lemma freeAb_ext {S : Type} {A : AbGrp} {f g : AbHom (FreeAbGrp S) A}
    (h : ∀ s : S, f.toFun (freeGen s) = g.toFun (freeGen s)) : f = g := by
  apply abHom_ext; intro x
  -- Express x as abSumList (FreeAbGrp S) (fun s => intMulAb (FreeAbGrp S) (freeGen s) (x.val s)) l
  let l := dedupList (Classical.choose x.property)
  have hx : x = abSumList (FreeAbGrp S) (fun s => intMulAb (FreeAbGrp S) (freeGen s) (x.val s)) l := by
    apply Subtype.ext; funext t
    have hval : ∀ (L : List S), L.Nodup →
        (abSumList (FreeAbGrp S) (fun s => intMulAb (FreeAbGrp S) (freeGen s) (x.val s)) L).val t =
        if Classical.propDecidable (t ∈ L) |>.decide then x.val t else 0 := by
      intro L hL
      induction L with
      | nil => simp [abSumList, FreeAbGrp]
      | cons a bs ih =>
        rw [List.nodup_cons] at hL
        change (intMulAb (FreeAbGrp S) (freeGen a) (x.val a)).val t +
            (abSumList (FreeAbGrp S) (fun s => intMulAb (FreeAbGrp S) (freeGen s) (x.val s)) bs).val t = _
        rw [ih hL.2]
        have him : ∀ (z : Int), (intMulAb (FreeAbGrp S) (freeGen a) z).val t =
            if Classical.propDecidable (t = a) |>.decide then z else 0 := by
          intro z
          have hnm : ∀ (k : Nat), (natMulAb (FreeAbGrp S) (freeGen a) k).val t =
              if Classical.propDecidable (t = a) |>.decide then Int.ofNat k else 0 := by
            intro k; induction k with
            | zero => simp [natMulAb, FreeAbGrp]
            | succ k ihk =>
              change (natMulAb (FreeAbGrp S) (freeGen a) k).val t + (freeGen a).val t = _
              rw [ihk]
              by_cases hta : t = a
              · simp [hta, freeGen_apply_self]
              · simp [hta, freeGen_apply_ne hta]
          cases z with
          | ofNat k => exact hnm k
          | negSucc k =>
            change -((natMulAb (FreeAbGrp S) (freeGen a) (k + 1)).val t) = _
            rw [hnm (k + 1)]
            by_cases hta : t = a
            · simp [hta]; omega
            · simp [hta]
        rw [him (x.val a)]
        by_cases hta : t = a
        · subst hta
          simp [hL.1]
        · by_cases htb : t ∈ bs
          · simp [hta, htb]
          · simp [hta, htb]
    rw [hval l (nodup_dedupList _)]
    by_cases ht : t ∈ l
    · simp [ht]
    · simp only [ht, decide_false]
      apply Classical.byContradiction
      intro hne
      apply ht
      rw [mem_dedupList]
      exact Classical.choose_spec x.property t hne
  have hmap_sum : ∀ (φ : AbHom (FreeAbGrp S) A) (L : List S),
      φ.toFun (abSumList (FreeAbGrp S) (fun s => intMulAb (FreeAbGrp S) (freeGen s) (x.val s)) L) =
      abSumList A (fun s => intMulAb A (φ.toFun (freeGen s)) (x.val s)) L := by
    intro φ L
    induction L with
    | nil => exact abHom_map_zero φ
    | cons a bs ih =>
      dsimp [abSumList]
      rw [φ.map_add, abHom_map_intMul, ih]
  rw [hx, hmap_sum f l, hmap_sum g l]
  congr 1; funext s; rw [h s]

/-! ### 4.2 Quotient abelian groups (`H_0`, `H_0 mod 2`, `H_1 mod 2`) -/

private def quotLift2 {α : Type} {r : α → α → Prop} {β : Type} (f : α → α → β)
    (h₂ : ∀ a b₁ b₂, r b₁ b₂ → f a b₁ = f a b₂)
    (h₁ : ∀ a₁ a₂ b, r a₁ a₂ → f a₁ b = f a₂ b) : Quot r → Quot r → β :=
  fun q₁ q₂ =>
    Quot.lift (fun a => Quot.lift (fun b => f a b) (fun b₁ b₂ hb => h₂ a b₁ b₂ hb) q₂)
      (fun a₁ a₂ ha => by
        induction q₂ using Quot.ind with | _ b =>
        exact h₁ a₁ a₂ b ha)
      q₁

private def h0AbGrp (C : ChainComplex) : AbGrp where
  Carrier := Quot (H0Rel C)
  zero := Quot.mk _ (C.deg 0).zero
  add := quotLift2 (fun x y => Quot.mk _ ((C.deg 0).add x y))
    (fun a b₁ b₂ ⟨z, hz⟩ => by
      apply Quot.sound
      refine ⟨z, ?_⟩
      rw [ab_neg_add, (C.deg 0).add_assoc, ← (C.deg 0).add_assoc b₁ ((C.deg 0).neg a),
        (C.deg 0).add_comm b₁ ((C.deg 0).neg a), (C.deg 0).add_assoc ((C.deg 0).neg a) b₁,
        ← (C.deg 0).add_assoc a ((C.deg 0).neg a), ab_add_right_neg, (C.deg 0).zero_add, hz])
    (fun a₁ a₂ b ⟨z, hz⟩ => by
      apply Quot.sound
      refine ⟨z, ?_⟩
      rw [ab_neg_add, (C.deg 0).add_assoc, ← (C.deg 0).add_assoc b ((C.deg 0).neg a₂),
        (C.deg 0).add_comm b ((C.deg 0).neg a₂), (C.deg 0).add_assoc ((C.deg 0).neg a₂) b,
        ab_add_right_neg, ab_add_zero, hz])
  neg := Quot.lift (fun x => Quot.mk _ ((C.deg 0).neg x))
    (fun a b ⟨z, hz⟩ => by
      apply Quot.sound
      refine ⟨(C.deg 1).neg z, ?_⟩
      rw [abHom_map_neg, ← hz, ab_neg_add, ab_neg_neg])
  add_assoc a b c := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    induction c using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) ((C.deg 0).add_assoc a b c)
  zero_add a := by
    induction a using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) ((C.deg 0).zero_add a)
  add_comm a b := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) ((C.deg 0).add_comm a b)
  add_left_neg a := by
    induction a using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) ((C.deg 0).add_left_neg a)

private lemma h0Rel_equiv (C : ChainComplex) :
    ∀ x y : (C.deg 0).Carrier, Quot.mk (H0Rel C) x = Quot.mk (H0Rel C) y ↔ H0Rel C x y := by
  intro x y
  constructor
  · intro h
    -- Use Quot.lift into Prop? No, prove Equivalence of H0Rel!
    have hrefl : ∀ a, H0Rel C a a := fun a => ⟨(C.deg 1).zero, by rw [ab_add_right_neg, abHom_map_zero]⟩
    have hsymm : ∀ a b, H0Rel C a b → H0Rel C b a := fun a b ⟨z, hz⟩ =>
      ⟨(C.deg 1).neg z, by rw [abHom_map_neg, ← hz, ab_neg_add, ab_neg_neg, (C.deg 0).add_comm]⟩
    have htrans : ∀ a b c, H0Rel C a b → H0Rel C b c → H0Rel C a c := fun a b c ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ =>
      ⟨(C.deg 1).add z₁ z₂, by
        rw [(C.d 0).map_add, ← hz₁, ← hz₂, (C.deg 0).add_assoc,
          ← (C.deg 0).add_assoc ((C.deg 0).neg b) b, (C.deg 0).add_left_neg, (C.deg 0).zero_add]⟩
    let P : Quot (H0Rel C) → Prop :=
      Quot.lift (fun u => H0Rel C u y) (fun a b hab => propext ⟨fun h => htrans b a y (hsymm a b hab) h, fun h => htrans a b y hab h⟩)
    have hPy : P (Quot.mk (H0Rel C) y) := hrefl y
    rw [← h] at hPy
    exact hPy
  · exact Quot.sound

private def QFunctor : Functor KAbCat AbCat where
  obj C := h0AbGrp C.toComplex
  map {C D} fq :=
    { toFun := Quot.lift
        (fun f => Quot.lift (fun x => Quot.mk (H0Rel D.toComplex) ((f.f 0).toFun x))
          (fun a b ⟨z, hz⟩ => by
            apply Quot.sound
            refine ⟨(f.f 1).toFun z, ?_⟩
            rw [f.comm 0, ← hz, (f.f 0).map_add, abHom_map_neg]))
        (fun f₁ f₂ ⟨h, h0, _⟩ => by
          funext q
          induction q using Quot.ind with | _ x =>
          apply Quot.sound
          exact ⟨(h 0).toFun x, h0 x⟩)
        fq
      map_add := fun a b => by
        induction fq using Quot.ind with | _ f =>
        induction a using Quot.ind with | _ x =>
        induction b using Quot.ind with | _ y =>
        exact congrArg (Quot.mk _) ((f.f 0).map_add x y) }
  map_id C := by
    apply abHom_ext; intro q
    induction q using Quot.ind with | _ x => rfl
  map_comp {C D E} gq fq := by
    induction gq using Quot.ind with | _ g =>
    induction fq using Quot.ind with | _ f =>
    apply abHom_ext; intro q
    induction q using Quot.ind with | _ x => rfl

private def iFunctor : Functor FreeAbCat KAbCat where
  obj S := deg0Complex (FreeAbGrp S)
  map {S T} f :=
    Quot.mk _
      { f := fun n => match n with
          | 0 => f
          | _ + 1 => AbHom.idAb ZeroAbGrp
        comm := fun n x => by
          cases n with
          | zero => exact (abHom_map_zero f).symm
          | succ k => rfl }
  map_id S := by
    apply congrArg (Quot.mk _)
    congr 1; funext n; cases n <;> rfl
  map_comp {R S T} g f := by
    apply congrArg (Quot.mk _)
    congr 1; funext n; cases n <;> rfl

/-! ### 4.3 Canonical Functorial Free Resolution `L : AbCat → KAbCat` and Adjunction `L ⊣ Q` -/

private structure ResStep where
  gen : Type
  tgt : AbGrp
  d : AbHom (FreeAbGrp gen) tgt

private noncomputable def resStep (M : AbGrp) : Nat → ResStep
  | 0 => ⟨M.Carrier, M, freeLift id⟩
  | n + 1 =>
    let p := resStep M n
    ⟨{ x : (FreeAbGrp p.gen).Carrier // p.d.toFun x = p.tgt.zero }, FreeAbGrp p.gen, freeLift Subtype.val⟩

private lemma resStep_d0_gen (M : AbGrp) (m : M.Carrier) :
    (resStep M 0).d.toFun (freeGen m) = m :=
  freeLift_gen id m

private lemma resStep_d_gen (M : AbGrp) (n : Nat) (s : (resStep M (n + 1)).gen) :
    (resStep M (n + 1)).d.toFun (freeGen s) = s.val :=
  freeLift_gen Subtype.val s

private noncomputable def freeResComplex (M : AbGrp) : AcyclicComplex where
  toComplex :=
    { deg := fun n => FreeAbGrp (resStep M n).gen
      d := fun n => (resStep M (n + 1)).d
      d_sq := fun n x => by
        have hcomp : AbHom.compAb (resStep M (n + 1)).d (resStep M (n + 2)).d =
            { toFun := fun _ => (FreeAbGrp (resStep M n).gen).zero
              map_add := fun _ _ => ((FreeAbGrp (resStep M n).gen).zero_add _).symm } := by
          apply freeAb_ext; intro s
          dsimp [AbHom.compAb]
          rw [resStep_d_gen]
          exact s.property
        exact congrArg (fun (f : AbHom _ _) => f.toFun x) hcomp }
  acyclic := fun n x hx =>
    ⟨freeGen ⟨x, hx⟩, resStep_d_gen M (n + 1) ⟨x, hx⟩⟩

private noncomputable def augMap (M : AbGrp) : AbHom (FreeAbGrp M.Carrier) M :=
  freeLift id

private noncomputable def liftChainMap0 {M : AbGrp} {C : AcyclicComplex}
    (g : AbHom M (h0AbGrp C.toComplex)) : AbHom (FreeAbGrp M.Carrier) (C.toComplex.deg 0) :=
  freeLift (fun m => Classical.choose (Quot.exists_rep (g.toFun m)))

private lemma liftChainMap0_h0 {M : AbGrp} {C : AcyclicComplex}
    (g : AbHom M (h0AbGrp C.toComplex)) (x : (FreeAbGrp M.Carrier).Carrier) :
    Quot.mk (H0Rel C.toComplex) ((liftChainMap0 g).toFun x) = g.toFun ((augMap M).toFun x) := by
  have hhom : AbHom.compAb
      ({ toFun := Quot.mk (H0Rel C.toComplex), map_add := fun _ _ => rfl } : AbHom (C.toComplex.deg 0) (h0AbGrp C.toComplex))
      (liftChainMap0 g) =
      AbHom.compAb g (augMap M) := by
    apply freeAb_ext; intro m
    dsimp [AbHom.compAb, liftChainMap0, augMap]
    rw [freeLift_gen, freeLift_gen]
    exact Classical.choose_spec (Quot.exists_rep (g.toFun m))
  exact congrArg (fun (φ : AbHom _ _) => φ.toFun x) hhom

/-- Comparison theorem: lifting a homomorphism `g : M → H_0(C)` to a chain map `freeResComplex M → C`. -/
private noncomputable def liftChainMap {M : AbGrp} {C : AcyclicComplex}
    (g : AbHom M (h0AbGrp C.toComplex)) :
    ChainMap (freeResComplex M).toComplex C.toComplex :=
  let f0 := liftChainMap0 g
  let hf0_q := liftChainMap0_h0 g
  let f1 : AbHom (FreeAbGrp (resStep M 1).gen) (C.toComplex.deg 1) :=
    freeLift (fun s => Classical.choose ((h0Rel_equiv C.toComplex (f0.toFun s.val) (C.toComplex.deg 0).zero).mp
      ((hf0_q s.val).trans ((congrArg g.toFun s.property).trans (abHom_map_zero g)))))
  let hf1_comm : ∀ x : (FreeAbGrp (resStep M 1).gen).Carrier,
      (C.toComplex.d 0).toFun (f1.toFun x) = f0.toFun ((resStep M 1).d.toFun x) := by
    have hhom : AbHom.compAb (C.toComplex.d 0) f1 = AbHom.compAb f0 (resStep M 1).d := by
      apply freeAb_ext; intro s
      have hspec := Classical.choose_spec ((h0Rel_equiv C.toComplex (f0.toFun s.val) (C.toComplex.deg 0).zero).mp
        ((hf0_q s.val).trans ((congrArg g.toFun s.property).trans (abHom_map_zero g))))
      have hspec' : f0.toFun s.val = (C.toComplex.d 0).toFun (Classical.choose ((h0Rel_equiv C.toComplex (f0.toFun s.val) (C.toComplex.deg 0).zero).mp
          ((hf0_q s.val).trans ((congrArg g.toFun s.property).trans (abHom_map_zero g))))) :=
        ((ab_add_zero (C.toComplex.deg 0) (f0.toFun s.val)).symm.trans
          (congrArg ((C.toComplex.deg 0).add (f0.toFun s.val)) (ab_neg_zero (C.toComplex.deg 0)).symm)).trans hspec
      exact (congrArg (C.toComplex.d 0).toFun (freeLift_gen _ s)).trans
        (hspec'.symm.trans (congrArg f0.toFun (resStep_d_gen M 0 s)).symm)
    intro x
    exact congrArg (fun (φ : AbHom _ _) => φ.toFun x) hhom
  let step : (n : Nat) →
      { fn : AbHom (FreeAbGrp (resStep M (n + 1)).gen) (C.toComplex.deg (n + 1)) //
        ∀ x : (FreeAbGrp (resStep M (n + 2)).gen).Carrier,
          (C.toComplex.d n).toFun (fn.toFun ((resStep M (n + 2)).d.toFun x)) = (C.toComplex.deg n).zero } :=
    Nat.rec
      ⟨f1, fun x =>
        (hf1_comm ((resStep M 2).d.toFun x)).trans
          ((congrArg f0.toFun ((freeResComplex M).toComplex.d_sq 0 x)).trans (abHom_map_zero f0))⟩
      (fun n prev =>
        let pf : ∀ s : (resStep M (n + 2)).gen, (C.toComplex.d n).toFun (prev.1.toFun s.val) = (C.toComplex.deg n).zero :=
          fun s => (congrArg (fun t => (C.toComplex.d n).toFun (prev.1.toFun t)) (resStep_d_gen M (n + 1) s)).symm.trans
            (prev.2 (freeGen s))
        let fn1 : AbHom (FreeAbGrp (resStep M (n + 2)).gen) (C.toComplex.deg (n + 2)) :=
          freeLift (fun s => Classical.choose (C.acyclic n (prev.1.toFun s.val) (pf s)))
        have hfn1_comm : ∀ x : (FreeAbGrp (resStep M (n + 2)).gen).Carrier,
            (C.toComplex.d (n + 1)).toFun (fn1.toFun x) = prev.1.toFun ((resStep M (n + 2)).d.toFun x) := by
          have hhom : AbHom.compAb (C.toComplex.d (n + 1)) fn1 = AbHom.compAb prev.1 (resStep M (n + 2)).d := by
            apply freeAb_ext; intro s
            exact (congrArg (C.toComplex.d (n + 1)).toFun (freeLift_gen _ s)).trans
              ((Classical.choose_spec (C.acyclic n (prev.1.toFun s.val) (pf s))).trans
                (congrArg prev.1.toFun (resStep_d_gen M (n + 1) s)).symm)
          intro x
          exact congrArg (fun (φ : AbHom _ _) => φ.toFun x) hhom
        ⟨fn1, fun x =>
          (hfn1_comm ((resStep M (n + 3)).d.toFun x)).trans
            ((congrArg prev.1.toFun ((freeResComplex M).toComplex.d_sq (n + 1) x)).trans (abHom_map_zero prev.1))⟩)
  { f := fun n => match n with | 0 => f0 | k + 1 => (step k).1
    comm := fun n x => by
      cases n with
      | zero => exact hf1_comm x
      | succ k =>
        have hhom : AbHom.compAb (C.toComplex.d (k + 1)) (step (k + 1)).1 =
            AbHom.compAb (step k).1 (resStep M (k + 2)).d := by
          apply freeAb_ext; intro s
          let pf : ∀ s : (resStep M (k + 2)).gen, (C.toComplex.d k).toFun ((step k).1.toFun s.val) = (C.toComplex.deg k).zero :=
            fun s => (congrArg (fun t => (C.toComplex.d k).toFun ((step k).1.toFun t)) (resStep_d_gen M (k + 1) s)).symm.trans
              ((step k).2 (freeGen s))
          exact (congrArg (C.toComplex.d (k + 1)).toFun (freeLift_gen (fun s => Classical.choose (C.acyclic k ((step k).1.toFun s.val) (pf s))) s)).trans
            ((Classical.choose_spec (C.acyclic k ((step k).1.toFun s.val) (pf s))).trans
              (congrArg (step k).1.toFun (resStep_d_gen M (k + 1) s)).symm)
        exact congrArg (fun (φ : AbHom _ _) => φ.toFun x) hhom }

private lemma liftChainMap_h0 {M : AbGrp} {C : AcyclicComplex}
    (g : AbHom M (h0AbGrp C.toComplex)) (x : (FreeAbGrp M.Carrier).Carrier) :
    Quot.mk (H0Rel C.toComplex) (((liftChainMap g).f 0).toFun x) = g.toFun ((augMap M).toFun x) :=
  liftChainMap0_h0 g x

/-- Uniqueness up to chain homotopy: any two chain maps `φ, ψ : freeResComplex M → C`
    inducing the same map on `H_0` are chain homotopic. -/
private lemma freeRes_chainHomotopic {M : AbGrp} {C : AcyclicComplex}
    (φ ψ : ChainMap (freeResComplex M).toComplex C.toComplex)
    (h0_eq : ∀ x : (FreeAbGrp M.Carrier).Carrier,
      Quot.mk (H0Rel C.toComplex) ((φ.f 0).toFun x) = Quot.mk (H0Rel C.toComplex) ((ψ.f 0).toFun x)) :
    ChainHomotopic φ ψ := by
  let diffHom : (n : Nat) → AbHom (FreeAbGrp (resStep M n).gen) (C.toComplex.deg n) := fun n =>
    { toFun := fun x => (C.toComplex.deg n).add ((φ.f n).toFun x) ((C.toComplex.deg n).neg ((ψ.f n).toFun x))
      map_add := fun x y => by
        have hφ : (φ.f n).toFun ((FreeAbGrp (resStep M n).gen).add x y) =
            (C.toComplex.deg n).add ((φ.f n).toFun x) ((φ.f n).toFun y) := (φ.f n).map_add x y
        have hψ : (ψ.f n).toFun ((FreeAbGrp (resStep M n).gen).add x y) =
            (C.toComplex.deg n).add ((ψ.f n).toFun x) ((ψ.f n).toFun y) := (ψ.f n).map_add x y
        rw [hφ, hψ, ab_neg_add]
        exact ab_add4 (C.toComplex.deg n) _ _ _ _ }
  let h0 : AbHom (FreeAbGrp (resStep M 0).gen) (C.toComplex.deg 1) :=
    freeLift (fun m => Classical.choose ((h0Rel_equiv C.toComplex _ _).mp (h0_eq (freeGen m))))
  have hh0 : ∀ x : (FreeAbGrp (resStep M 0).gen).Carrier,
      (diffHom 0).toFun x = (C.toComplex.d 0).toFun (h0.toFun x) := by
    have hhom : diffHom 0 = AbHom.compAb (C.toComplex.d 0) h0 := by
      apply freeAb_ext; intro m
      exact (Classical.choose_spec ((h0Rel_equiv C.toComplex _ _).mp (h0_eq (freeGen m)))).trans
        (congrArg (C.toComplex.d 0).toFun (freeLift_gen (fun m => Classical.choose ((h0Rel_equiv C.toComplex _ _).mp (h0_eq (freeGen m)))) m)).symm
    intro x
    exact congrArg (fun (f : AbHom _ _) => f.toFun x) hhom
  let hrec : (n : Nat) →
      { hn : AbHom (FreeAbGrp (resStep M n).gen) (C.toComplex.deg (n + 1)) //
        ∀ x : (FreeAbGrp (resStep M (n + 1)).gen).Carrier,
          (C.toComplex.d n).toFun ((C.toComplex.deg (n + 1)).add
            ((diffHom (n + 1)).toFun x)
            ((C.toComplex.deg (n + 1)).neg (hn.toFun ((resStep M (n + 1)).d.toFun x)))) = (C.toComplex.deg n).zero } :=
    Nat.rec
      ⟨h0, fun x => by
        have hφ0 : (C.toComplex.d 0).toFun ((φ.f 1).toFun x) = (φ.f 0).toFun ((resStep M 1).d.toFun x) := φ.comm 0 x
        have hψ0 : (C.toComplex.d 0).toFun ((ψ.f 1).toFun x) = (ψ.f 0).toFun ((resStep M 1).d.toFun x) := ψ.comm 0 x
        rw [(C.toComplex.d 0).map_add, abHom_map_neg]
        dsimp only [diffHom]
        rw [(C.toComplex.d 0).map_add, abHom_map_neg, hφ0, hψ0]
        have h1 := hh0 ((resStep M 1).d.toFun x)
        dsimp only [diffHom] at h1
        rw [← h1, ab_add_right_neg]⟩
      (fun n prev =>
        let hn1 : AbHom (FreeAbGrp (resStep M (n + 1)).gen) (C.toComplex.deg (n + 2)) :=
          freeLift (fun s => Classical.choose (C.acyclic n _ (prev.2 (freeGen s))))
        have hhn1 : ∀ x : (FreeAbGrp (resStep M (n + 1)).gen).Carrier,
            (diffHom (n + 1)).toFun x =
            (C.toComplex.deg (n + 1)).add ((C.toComplex.d (n + 1)).toFun (hn1.toFun x))
              (prev.1.toFun ((resStep M (n + 1)).d.toFun x)) := by
          have hhom : diffHom (n + 1) =
              { toFun := fun x => (C.toComplex.deg (n + 1)).add ((C.toComplex.d (n + 1)).toFun (hn1.toFun x))
                  (prev.1.toFun ((resStep M (n + 1)).d.toFun x))
                map_add := fun x y => by
                  have h1 : (C.toComplex.d (n + 1)).toFun (hn1.toFun ((FreeAbGrp (resStep M (n + 1)).gen).add x y)) =
                      (C.toComplex.deg (n + 1)).add ((C.toComplex.d (n + 1)).toFun (hn1.toFun x))
                        ((C.toComplex.d (n + 1)).toFun (hn1.toFun y)) :=
                    (congrArg (C.toComplex.d (n + 1)).toFun (hn1.map_add x y)).trans ((C.toComplex.d (n + 1)).map_add _ _)
                  have h2 : prev.1.toFun ((resStep M (n + 1)).d.toFun ((FreeAbGrp (resStep M (n + 1)).gen).add x y)) =
                      (C.toComplex.deg (n + 1)).add (prev.1.toFun ((resStep M (n + 1)).d.toFun x))
                        (prev.1.toFun ((resStep M (n + 1)).d.toFun y)) :=
                    (congrArg prev.1.toFun ((resStep M (n + 1)).d.map_add x y)).trans (prev.1.map_add _ _)
                  rw [h1, h2]
                  exact ab_add4 (C.toComplex.deg (n + 1)) _ _ _ _ } := by
            apply freeAb_ext; intro s
            have hsp := Classical.choose_spec (C.acyclic n _ (prev.2 (freeGen s)))
            have hgen := (congrArg (C.toComplex.d (n + 1)).toFun
              (freeLift_gen (fun s => Classical.choose (C.acyclic n _ (prev.2 (freeGen s)))) s)).trans hsp
            dsimp only [hn1]
            exact ((ab_add_zero _ _).symm.trans
              ((congrArg ((C.toComplex.deg (n + 1)).add _) ((C.toComplex.deg (n + 1)).add_left_neg _).symm).trans
                (((C.toComplex.deg (n + 1)).add_assoc _ _ _).symm.trans
                  (congrArg (fun t => (C.toComplex.deg (n + 1)).add t _) hgen.symm))))
          intro x
          exact congrArg (fun (f : AbHom _ _) => f.toFun x) hhom
        ⟨hn1, fun x => by
          have hφ1 : (C.toComplex.d (n + 1)).toFun ((φ.f (n + 2)).toFun x) = (φ.f (n + 1)).toFun ((resStep M (n + 2)).d.toFun x) := φ.comm (n + 1) x
          have hψ1 : (C.toComplex.d (n + 1)).toFun ((ψ.f (n + 2)).toFun x) = (ψ.f (n + 1)).toFun ((resStep M (n + 2)).d.toFun x) := ψ.comm (n + 1) x
          rw [(C.toComplex.d (n + 1)).map_add, abHom_map_neg]
          dsimp only [diffHom]
          rw [(C.toComplex.d (n + 1)).map_add, abHom_map_neg, hφ1, hψ1]
          have h1 := hhn1 ((resStep M (n + 2)).d.toFun x)
          dsimp only [diffHom] at h1
          have hdsq : (resStep M (n + 1)).d.toFun ((resStep M (n + 2)).d.toFun x) = (FreeAbGrp (resStep M n).gen).zero :=
            (freeResComplex M).toComplex.d_sq n x
          rw [hdsq, abHom_map_zero, ab_add_zero] at h1
          rw [← h1, ab_add_right_neg]⟩)
  refine ⟨fun n => (hrec n).1, hh0, fun n x => ?_⟩
  have hhom : diffHom (n + 1) =
      { toFun := fun x => (C.toComplex.deg (n + 1)).add ((C.toComplex.d (n + 1)).toFun ((hrec (n + 1)).1.toFun x))
          ((hrec n).1.toFun ((resStep M (n + 1)).d.toFun x))
        map_add := fun x y => by
          have h1 : (C.toComplex.d (n + 1)).toFun ((hrec (n + 1)).1.toFun ((FreeAbGrp (resStep M (n + 1)).gen).add x y)) =
              (C.toComplex.deg (n + 1)).add ((C.toComplex.d (n + 1)).toFun ((hrec (n + 1)).1.toFun x))
                ((C.toComplex.d (n + 1)).toFun ((hrec (n + 1)).1.toFun y)) :=
            (congrArg (C.toComplex.d (n + 1)).toFun ((hrec (n + 1)).1.map_add x y)).trans ((C.toComplex.d (n + 1)).map_add _ _)
          have h2 : (hrec n).1.toFun ((resStep M (n + 1)).d.toFun ((FreeAbGrp (resStep M (n + 1)).gen).add x y)) =
              (C.toComplex.deg (n + 1)).add ((hrec n).1.toFun ((resStep M (n + 1)).d.toFun x))
                ((hrec n).1.toFun ((resStep M (n + 1)).d.toFun y)) :=
            (congrArg (hrec n).1.toFun ((resStep M (n + 1)).d.map_add x y)).trans ((hrec n).1.map_add _ _)
          rw [h1, h2]
          exact ab_add4 (C.toComplex.deg (n + 1)) _ _ _ _ } := by
    apply freeAb_ext; intro s
    have hsp := Classical.choose_spec (C.acyclic n _ ((hrec n).2 (freeGen s)))
    have hgen : (C.toComplex.d (n + 1)).toFun ((hrec (n + 1)).1.toFun (freeGen s)) =
        (C.toComplex.deg (n + 1)).add ((diffHom (n + 1)).toFun (freeGen s))
          ((C.toComplex.deg (n + 1)).neg ((hrec n).1.toFun ((resStep M (n + 1)).d.toFun (freeGen s)))) :=
      (congrArg (C.toComplex.d (n + 1)).toFun (freeLift_gen _ s)).trans hsp
    dsimp only
    exact ((ab_add_zero _ _).symm.trans
      ((congrArg ((C.toComplex.deg (n + 1)).add _) ((C.toComplex.deg (n + 1)).add_left_neg _).symm).trans
        (((C.toComplex.deg (n + 1)).add_assoc _ _ _).symm.trans
          (congrArg (fun t => (C.toComplex.deg (n + 1)).add t _) hgen.symm))))
  exact congrArg (fun (f : AbHom _ _) => f.toFun x) hhom

/-- Augmentation isomorphism `H_0(freeResComplex M) ≅ M`. -/
private noncomputable def freeResUnit (M : AbGrp) : AbHom M (h0AbGrp (freeResComplex M).toComplex) where
  toFun m := Quot.mk (H0Rel (freeResComplex M).toComplex) (freeGen m)
  map_add m₁ m₂ := by
    apply Quot.sound
    let diff := (FreeAbGrp M.Carrier).add (freeGen (M.add m₁ m₂))
      ((FreeAbGrp M.Carrier).neg ((FreeAbGrp M.Carrier).add (freeGen m₁) (freeGen m₂)))
    have hker : (augMap M).toFun diff = M.zero := by
      dsimp [diff, augMap]
      rw [(freeLift id).map_add, abHom_map_neg, (freeLift id).map_add,
        freeLift_gen, freeLift_gen, freeLift_gen]
      exact ab_add_right_neg M (M.add m₁ m₂)
    exact ⟨freeGen ⟨diff, hker⟩, (resStep_d_gen M 0 ⟨diff, hker⟩).symm⟩

private noncomputable def freeResUnitInv (M : AbGrp) : AbHom (h0AbGrp (freeResComplex M).toComplex) M where
  toFun := Quot.lift (fun x => (augMap M).toFun x)
    (fun a b ⟨z, hz⟩ => by
      have h1 := congrArg (augMap M).toFun hz
      have h0 : (augMap M).toFun ((resStep M 1).d.toFun z) = M.zero := by
        have hhom : AbHom.compAb (augMap M) (resStep M 1).d =
            { toFun := fun _ => M.zero, map_add := fun _ _ => (M.zero_add M.zero).symm } := by
          apply freeAb_ext; intro s
          dsimp [AbHom.compAb]
          rw [resStep_d_gen]; exact s.property
        exact congrArg (fun (f : AbHom _ _) => f.toFun z) hhom
      have h2 : M.add ((augMap M).toFun a) (M.neg ((augMap M).toFun b)) = M.zero := by
        refine (congrArg (M.add ((augMap M).toFun a)) (abHom_map_neg (augMap M) b).symm).trans ?_
        refine ((augMap M).map_add a ((FreeAbGrp M.Carrier).neg b)).symm.trans ?_
        exact h1.trans h0
      exact (ab_sub_eq_zero_iff M _ _).mp h2)
  map_add a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact (augMap M).map_add x y

private lemma freeResUnit_inv_hom (M : AbGrp) :
    AbHom.compAb (freeResUnitInv M) (freeResUnit M) = AbHom.idAb M := by
  apply abHom_ext; intro m
  exact resStep_d0_gen M m

private lemma congrArg₂ {α β γ : Type _} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ := ha ▸ hb ▸ rfl

private lemma freeResUnit_hom_inv (M : AbGrp) :
    AbHom.compAb (freeResUnit M) (freeResUnitInv M) = AbHom.idAb (h0AbGrp (freeResComplex M).toComplex) := by
  apply abHom_ext; intro q
  induction q using Quot.ind with | _ x =>
  dsimp [AbHom.compAb, AbHom.idAb, freeResUnitInv, freeResUnit]
  apply Quot.sound
  let diff := (FreeAbGrp M.Carrier).add (freeGen ((augMap M).toFun x)) ((FreeAbGrp M.Carrier).neg x)
  have hker : (augMap M).toFun diff = M.zero :=
    ((augMap M).map_add (freeGen ((augMap M).toFun x)) ((FreeAbGrp M.Carrier).neg x)).trans
      ((congrArg₂ M.add (freeLift_gen id ((augMap M).toFun x)) (abHom_map_neg (augMap M) x)).trans
        (ab_add_right_neg M ((augMap M).toFun x)))
  exact ⟨freeGen ⟨diff, hker⟩, (resStep_d_gen M 0 ⟨diff, hker⟩).symm⟩

private noncomputable def LFunctor : Functor AbCat KAbCat where
  obj := freeResComplex
  map {M N} f := Quot.mk _ (liftChainMap (AbHom.compAb (freeResUnit N) f))
  map_id M := by
    apply Quot.sound
    apply freeRes_chainHomotopic
    intro x
    exact (liftChainMap_h0 (AbHom.compAb (freeResUnit M) (AbHom.idAb M)) x).trans
      (congrArg (fun (φ : AbHom (h0AbGrp (freeResComplex M).toComplex) (h0AbGrp (freeResComplex M).toComplex)) =>
        φ.toFun (Quot.mk (H0Rel (freeResComplex M).toComplex) x))
        (freeResUnit_hom_inv M))
  map_comp {M N P} g f := by
    apply Quot.sound
    apply freeRes_chainHomotopic
    intro x
    have h1 := liftChainMap_h0 (AbHom.compAb (freeResUnit N) f) x
    have h2 := liftChainMap_h0 (AbHom.compAb (freeResUnit P) g)
      (((liftChainMap (AbHom.compAb (freeResUnit N) f)).f 0).toFun x)
    have h4 := congrArg (fun (φ : AbHom _ _) => φ.toFun (f.toFun ((augMap M).toFun x))) (freeResUnit_inv_hom N)
    exact (liftChainMap_h0 (AbHom.compAb (freeResUnit P) (AbHom.compAb g f)) x).trans
      ((congrArg (freeResUnit P).toFun (congrArg g.toFun h4.symm)).trans
        ((congrArg (freeResUnit P).toFun (congrArg g.toFun (congrArg (freeResUnitInv N).toFun h1.symm))).trans h2.symm))

private noncomputable def adjLQ : Adjunction LFunctor QFunctor where
  unit :=
    { app := freeResUnit
      naturality := fun {M N} f => by
        apply abHom_ext; intro m
        dsimp [Functor.idCat, Functor.compCat, QFunctor, LFunctor, AbHom.compAb, freeResUnit]
        exact (liftChainMap_h0 (AbHom.compAb (freeResUnit N) f) (freeGen m)).trans
          (congrArg (AbHom.compAb (freeResUnit N) f).toFun (freeLift_gen id m)) }
  counit :=
    { app := fun C => Quot.mk _ (liftChainMap (AbHom.idAb (h0AbGrp C.toComplex)))
      naturality := fun {C D} fq => by
        induction fq using Quot.ind with | _ f =>
        apply Quot.sound
        apply freeRes_chainHomotopic
        intro x
        let qf := QFunctor.map (Quot.mk _ f)
        have h1 := liftChainMap_h0 (AbHom.idAb (h0AbGrp C.toComplex)) x
        have h2 := liftChainMap_h0 (AbHom.idAb (h0AbGrp D.toComplex))
          (((liftChainMap (AbHom.compAb (freeResUnit (h0AbGrp D.toComplex)) qf)).f 0).toFun x)
        have h3 := liftChainMap_h0 (AbHom.compAb (freeResUnit (h0AbGrp D.toComplex)) qf) x
        have h5 := congrArg (fun (φ : AbHom _ _) => φ.toFun (qf.toFun ((augMap (h0AbGrp C.toComplex)).toFun x)))
          (freeResUnit_inv_hom (h0AbGrp D.toComplex))
        exact (congrArg qf.toFun h1).trans (h5.symm.trans ((congrArg (freeResUnitInv (h0AbGrp D.toComplex)).toFun h3.symm).trans h2.symm)) }
  left_triangle M := by
    apply Quot.sound
    apply freeRes_chainHomotopic
    intro x
    have h1 := liftChainMap_h0 (AbHom.idAb (h0AbGrp (freeResComplex M).toComplex))
      (((liftChainMap (AbHom.compAb (freeResUnit (h0AbGrp (freeResComplex M).toComplex)) (freeResUnit M))).f 0).toFun x)
    have h2 := liftChainMap_h0 (AbHom.compAb (freeResUnit (h0AbGrp (freeResComplex M).toComplex)) (freeResUnit M)) x
    have h4 := congrArg (fun (φ : AbHom (h0AbGrp (freeResComplex M).toComplex) (h0AbGrp (freeResComplex M).toComplex)) =>
      φ.toFun ((freeResUnit M).toFun ((augMap M).toFun x)))
      (freeResUnit_inv_hom (h0AbGrp (freeResComplex M).toComplex))
    exact h1.trans ((congrArg (freeResUnitInv (h0AbGrp (freeResComplex M).toComplex)).toFun h2).trans
      (h4.trans (congrArg (fun (φ : AbHom (h0AbGrp (freeResComplex M).toComplex) (h0AbGrp (freeResComplex M).toComplex)) =>
        φ.toFun (Quot.mk (H0Rel (freeResComplex M).toComplex) x)) (freeResUnit_hom_inv M))))
  right_triangle C := by
    apply abHom_ext; intro q
    dsimp [AbCat, AbHom.compAb, AbHom.idAb, QFunctor, LFunctor, freeResUnit]
    exact (liftChainMap_h0 (AbHom.idAb (h0AbGrp C.toComplex)) (freeGen q)).trans (freeLift_gen id q)

/-- Counit is an isomorphism on `i.obj S = deg0Complex (FreeAbGrp S)`. -/
private noncomputable def counitIsoFree (S : Type) :
    CatIso KAbCat (LFunctor.obj (QFunctor.obj (iFunctor.obj S))) (iFunctor.obj S) := by
  let invMap : ChainMap (iFunctor.obj S).toComplex (LFunctor.obj (QFunctor.obj (iFunctor.obj S))).toComplex :=
    { f := fun n => match n with
        | 0 => freeLift (fun s => freeGen (Quot.mk (H0Rel (iFunctor.obj S).toComplex) (freeGen s)))
        | _ + 1 => { toFun := fun _ => (FreeAbGrp _).zero, map_add := fun _ _ => ((FreeAbGrp _).zero_add _).symm }
      comm := fun n x => by
        cases n with
        | zero =>
          exact (abHom_map_zero _).trans (abHom_map_zero _).symm
        | succ k =>
          exact abHom_map_zero _ }
  refine
    { hom := adjLQ.counit.app (iFunctor.obj S)
      inv := Quot.mk _ invMap
      hom_inv := by
        apply Quot.sound
        -- On deg0Complex (FreeAbGrp S), two chain maps agreeing in degree 0 are literally equal (homotopic via 0)!
        refine ⟨fun n => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }, fun x => ?_, fun n x => ?_⟩
        · have hhom : AbHom.compAb ((liftChainMap (AbHom.idAb (h0AbGrp (deg0Complex (FreeAbGrp S)).toComplex))).f 0)
              (invMap.f 0) = AbHom.idAb (FreeAbGrp S) := by
            apply freeAb_ext; intro s
            have hinv_s : (invMap.f 0).toFun (freeGen s) = freeGen (Quot.mk (H0Rel (deg0Complex (FreeAbGrp S)).toComplex) (freeGen s)) :=
              freeLift_gen _ s
            have hq : Quot.mk (H0Rel (deg0Complex (FreeAbGrp S)).toComplex)
                (((liftChainMap (AbHom.idAb (h0AbGrp (deg0Complex (FreeAbGrp S)).toComplex))).f 0).toFun
                  (freeGen (Quot.mk (H0Rel (deg0Complex (FreeAbGrp S)).toComplex) (freeGen s)))) =
                Quot.mk (H0Rel (deg0Complex (FreeAbGrp S)).toComplex) (freeGen s) :=
              (liftChainMap_h0 (AbHom.idAb (h0AbGrp (deg0Complex (FreeAbGrp S)).toComplex))
                (freeGen (Quot.mk (H0Rel (deg0Complex (FreeAbGrp S)).toComplex) (freeGen s)))).trans
                (freeLift_gen id _)
            obtain ⟨z, hz⟩ := (h0Rel_equiv (deg0Complex (FreeAbGrp S)).toComplex _ _).mp hq
            exact (congrArg ((liftChainMap (AbHom.idAb (h0AbGrp (deg0Complex (FreeAbGrp S)).toComplex))).f 0).toFun hinv_s).trans
              ((ab_sub_eq_zero_iff (FreeAbGrp S) _ _).mp hz)
          have hx := congrArg (fun (φ : AbHom _ _) => φ.toFun x) hhom
          exact (congrArg (fun t => (FreeAbGrp S).add t ((FreeAbGrp S).neg x)) hx).trans (ab_add_right_neg (FreeAbGrp S) x)
        · rfl
      inv_hom := by
        apply Quot.sound
        apply freeRes_chainHomotopic
        intro x
        dsimp [ChainMap.compCh, ChainMap.idCh, adjLQ]
        have hhom : AbHom.compAb
            ({ toFun := Quot.mk (H0Rel (freeResComplex (h0AbGrp (iFunctor.obj S).toComplex)).toComplex)
               map_add := fun _ _ => rfl } : AbHom (FreeAbGrp (h0AbGrp (iFunctor.obj S).toComplex).Carrier) (h0AbGrp (freeResComplex (h0AbGrp (iFunctor.obj S).toComplex)).toComplex))
            (AbHom.compAb (invMap.f 0) ((liftChainMap (AbHom.idAb (h0AbGrp (iFunctor.obj S).toComplex))).f 0)) =
            { toFun := Quot.mk (H0Rel (freeResComplex (h0AbGrp (iFunctor.obj S).toComplex)).toComplex)
              map_add := fun _ _ => rfl } := by
          apply freeAb_ext; intro q
          dsimp [AbHom.compAb]
          -- Both sides map to q under freeResUnitInv!
          have hinj : ∀ a b : (h0AbGrp (freeResComplex (h0AbGrp (iFunctor.obj S).toComplex)).toComplex).Carrier,
              (freeResUnitInv _).toFun a = (freeResUnitInv _).toFun b → a = b := by
            intro a b hab
            have ha := congrArg (fun (φ : AbHom _ _) => φ.toFun a) (freeResUnit_hom_inv (h0AbGrp (iFunctor.obj S).toComplex))
            have hb := congrArg (fun (φ : AbHom _ _) => φ.toFun b) (freeResUnit_hom_inv (h0AbGrp (iFunctor.obj S).toComplex))
            dsimp [AbHom.compAb, AbHom.idAb] at ha hb
            rw [← ha, ← hb, hab]
          apply hinj
          have hinv0 : AbHom.compAb (augMap (h0AbGrp (iFunctor.obj S).toComplex)) (invMap.f 0) =
              { toFun := Quot.mk (H0Rel (iFunctor.obj S).toComplex), map_add := fun _ _ => rfl } := by
            apply freeAb_ext; intro s
            exact (congrArg (augMap _).toFun (freeLift_gen _ s)).trans (freeLift_gen id _)
          have h1 := congrArg (fun (φ : AbHom _ _) => φ.toFun (((liftChainMap (AbHom.idAb (h0AbGrp (iFunctor.obj S).toComplex))).f 0).toFun (freeGen q))) hinv0
          have h2 : Quot.mk (H0Rel (iFunctor.obj S).toComplex)
              (((liftChainMap (AbHom.idAb (h0AbGrp (iFunctor.obj S).toComplex))).f 0).toFun (freeGen q)) = q :=
            (liftChainMap_h0 (AbHom.idAb (h0AbGrp (iFunctor.obj S).toComplex)) (freeGen q)).trans (freeLift_gen id q)
          exact h1.trans (h2.trans (freeLift_gen id q).symm)
        exact congrArg (fun (φ : AbHom _ _) => φ.toFun x) hhom }

/-! ### 4.4 Mod-2 Homology Functors `F1 = H_0 mod 2` and `F2 = H_1 mod 2` -/

private def h0Mod2AbGrp (C : ChainComplex) : AbGrp where
  Carrier := Quot (H0Mod2Rel C)
  zero := Quot.mk _ (C.deg 0).zero
  add := quotLift2 (fun x y => Quot.mk _ ((C.deg 0).add x y))
    (fun a b₁ b₂ ⟨w, z, hwz⟩ => by
      apply Quot.sound
      refine ⟨w, z, ?_⟩
      rw [ab_neg_add, (C.deg 0).add_assoc, ← (C.deg 0).add_assoc b₁ ((C.deg 0).neg a),
        (C.deg 0).add_comm b₁ ((C.deg 0).neg a), (C.deg 0).add_assoc ((C.deg 0).neg a) b₁,
        ← (C.deg 0).add_assoc a ((C.deg 0).neg a), ab_add_right_neg, (C.deg 0).zero_add, hwz])
    (fun a₁ a₂ b ⟨w, z, hwz⟩ => by
      apply Quot.sound
      refine ⟨w, z, ?_⟩
      rw [ab_neg_add, (C.deg 0).add_assoc, ← (C.deg 0).add_assoc b ((C.deg 0).neg a₂),
        (C.deg 0).add_comm b ((C.deg 0).neg a₂), (C.deg 0).add_assoc ((C.deg 0).neg a₂) b,
        ab_add_right_neg, ab_add_zero, hwz])
  neg := Quot.lift (fun x => Quot.mk _ ((C.deg 0).neg x))
    (fun a b ⟨w, z, hwz⟩ => by
      apply Quot.sound
      refine ⟨(C.deg 1).neg w, (C.deg 0).neg z, ?_⟩
      exact (ab_neg_add (C.deg 0) a ((C.deg 0).neg b)).symm.trans
        ((congrArg (C.deg 0).neg hwz).trans
          ((ab_neg_add (C.deg 0) _ _).trans
            (congrArg₂ (C.deg 0).add (abHom_map_neg (C.d 0) w).symm (ab_neg_add (C.deg 0) z z)))))
  add_assoc a b c := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    induction c using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) ((C.deg 0).add_assoc a b c)
  zero_add a := by
    induction a using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) ((C.deg 0).zero_add a)
  add_comm a b := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) ((C.deg 0).add_comm a b)
  add_left_neg a := by
    induction a using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) ((C.deg 0).add_left_neg a)

private def F1Functor : Functor KAbCat AbCat where
  obj C := h0Mod2AbGrp C.toComplex
  map {C D} fq :=
    { toFun := Quot.lift
        (fun f => Quot.lift (fun x => Quot.mk (H0Mod2Rel D.toComplex) ((f.f 0).toFun x))
          (fun a b ⟨w, z, hwz⟩ => by
            apply Quot.sound
            refine ⟨(f.f 1).toFun w, (f.f 0).toFun z, ?_⟩
            rw [f.comm 0, ← (f.f 0).map_add, ← (f.f 0).map_add, ← hwz, (f.f 0).map_add, abHom_map_neg]))
        (fun f₁ f₂ ⟨h, h0, _⟩ => by
          funext q
          induction q using Quot.ind with | _ x =>
          apply Quot.sound
          refine ⟨(h 0).toFun x, (D.toComplex.deg 0).zero, ?_⟩
          rw [(D.toComplex.deg 0).zero_add, ab_add_zero, h0 x])
        fq
      map_add := fun a b => by
        induction fq using Quot.ind with | _ f =>
        induction a using Quot.ind with | _ x =>
        induction b using Quot.ind with | _ y =>
        exact congrArg (Quot.mk _) ((f.f 0).map_add x y) }
  map_id C := by
    apply abHom_ext; intro q
    induction q using Quot.ind with | _ x => rfl
  map_comp {C D E} gq fq := by
    induction gq using Quot.ind with | _ g =>
    induction fq using Quot.ind with | _ f =>
    apply abHom_ext; intro q
    induction q using Quot.ind with | _ x => rfl

/-- Projective coequalizer generation for `j = Q ∘ i : FreeAbCat → AbCat`. -/
private noncomputable def freeAbProjGen : ProjectiveGeneration (QFunctor.compCat iFunctor) where
  p0 M := M.Carrier
  p1 M := (resStep M 1).gen
  u M := (resStep M 1).d
  v M := { toFun := fun _ => (FreeAbGrp M.Carrier).zero
           map_add := fun _ _ => ((FreeAbGrp M.Carrier).zero_add _).symm }
  q M :=
    { toFun := Quot.lift (fun x => (resStep M 0).d.toFun x)
        (fun a b ⟨z, hz⟩ => by
          dsimp [iFunctor, deg0Complex] at hz
          rw [(ab_sub_eq_zero_iff (FreeAbGrp M.Carrier) a b).mp hz])
      map_add := fun a b => by
        induction a using Quot.ind with | _ x =>
        induction b using Quot.ind with | _ y =>
        exact (resStep M 0).d.map_add x y }
  isCoequalizer M := by
    constructor
    · apply abHom_ext; intro q
      induction q using Quot.ind with | _ x =>
      dsimp [AbCat, AbHom.compAb, Functor.compCat, QFunctor, iFunctor]
      have h0 : (resStep M 0).d.toFun ((resStep M 1).d.toFun x) = M.zero := by
        have hhom : AbHom.compAb (resStep M 0).d (resStep M 1).d =
            { toFun := fun _ => M.zero, map_add := fun _ _ => (M.zero_add M.zero).symm } := by
          apply freeAb_ext; intro s
          exact (congrArg (augMap M).toFun (resStep_d_gen M 0 s)).trans s.property
        exact congrArg (fun (f : AbHom _ _) => f.toFun x) hhom
      exact h0.trans (abHom_map_zero (augMap M)).symm
    · intro (Z : AbGrp) (h : AbHom _ Z) hh
      let k : AbHom M Z :=
        { toFun := fun m => h.toFun (Quot.mk _ (freeGen m))
          map_add := fun m₁ m₂ => by
            let diff := (FreeAbGrp M.Carrier).add (freeGen (M.add m₁ m₂))
              ((FreeAbGrp M.Carrier).neg ((FreeAbGrp M.Carrier).add (freeGen m₁) (freeGen m₂)))
            have hker : (augMap M).toFun diff = M.zero :=
              ((augMap M).map_add _ _).trans
                ((congrArg₂ M.add (freeLift_gen id (M.add m₁ m₂))
                  ((abHom_map_neg (augMap M) _).trans
                    (congrArg M.neg (((augMap M).map_add _ _).trans
                      (congrArg₂ M.add (freeLift_gen id m₁) (freeLift_gen id m₂)))))).trans
                  (ab_add_right_neg M (M.add m₁ m₂)))
            have h1 := congrArg (fun (φ : AbHom _ _) => φ.toFun (Quot.mk _ (freeGen ⟨diff, hker⟩))) hh
            have h2 : h.toFun (Quot.mk (H0Rel (deg0Complex (FreeAbGrp M.Carrier)).toComplex) diff) = Z.zero :=
              (congrArg (fun t => h.toFun (Quot.mk (H0Rel (deg0Complex (FreeAbGrp M.Carrier)).toComplex) t))
                (resStep_d_gen M 0 ⟨diff, hker⟩).symm).trans (h1.trans (abHom_map_zero h))
            have h3 : h.toFun (Quot.mk (H0Rel (deg0Complex (FreeAbGrp M.Carrier)).toComplex) diff) =
                Z.add (h.toFun (Quot.mk _ (freeGen (M.add m₁ m₂))))
                  (Z.neg (Z.add (h.toFun (Quot.mk _ (freeGen m₁))) (h.toFun (Quot.mk _ (freeGen m₂))))) :=
              (h.map_add (Quot.mk _ (freeGen (M.add m₁ m₂)))
                ((h0AbGrp _).neg ((h0AbGrp _).add (Quot.mk _ (freeGen m₁)) (Quot.mk _ (freeGen m₂))))).trans
                (congrArg (Z.add _) ((abHom_map_neg h _).trans (congrArg Z.neg (h.map_add _ _))))
            exact (ab_sub_eq_zero_iff Z _ _).mp (h3.symm.trans h2) }
      refine ⟨k, ?_, ?_⟩
      · apply abHom_ext; intro q
        induction q using Quot.ind with | _ x =>
        let diff := (FreeAbGrp M.Carrier).add (freeGen ((augMap M).toFun x)) ((FreeAbGrp M.Carrier).neg x)
        have hker : (augMap M).toFun diff = M.zero :=
          ((augMap M).map_add _ _).trans
            ((congrArg₂ M.add (freeLift_gen id ((augMap M).toFun x)) (abHom_map_neg (augMap M) x)).trans
              (ab_add_right_neg M ((augMap M).toFun x)))
        have h1 := congrArg (fun (φ : AbHom _ _) => φ.toFun (Quot.mk _ (freeGen ⟨diff, hker⟩))) hh
        have h2 : h.toFun (Quot.mk (H0Rel (deg0Complex (FreeAbGrp M.Carrier)).toComplex) diff) = Z.zero :=
          (congrArg (fun t => h.toFun (Quot.mk (H0Rel (deg0Complex (FreeAbGrp M.Carrier)).toComplex) t))
            (resStep_d_gen M 0 ⟨diff, hker⟩).symm).trans (h1.trans (abHom_map_zero h))
        have h3 : h.toFun (Quot.mk (H0Rel (deg0Complex (FreeAbGrp M.Carrier)).toComplex) diff) =
            Z.add (h.toFun (Quot.mk _ (freeGen ((augMap M).toFun x))))
              (Z.neg (h.toFun (Quot.mk _ x))) :=
          (h.map_add (Quot.mk _ (freeGen ((augMap M).toFun x))) ((h0AbGrp _).neg (Quot.mk _ x))).trans
            (congrArg (Z.add _) (abHom_map_neg h _))
        exact (ab_sub_eq_zero_iff Z _ _).mp (h3.symm.trans h2)
      · intro k' hk'
        apply abHom_ext; intro m
        have h1 := congrArg (fun (φ : AbHom _ _) => φ.toFun (Quot.mk _ (freeGen m))) hk'
        exact (congrArg k'.toFun (freeLift_gen id m).symm).trans h1
  projective_lift S Y f := by
    refine ⟨freeLift (fun s => freeGen (f.toFun (Quot.mk _ (freeGen s)))), ?_⟩
    apply abHom_ext; intro q
    induction q using Quot.ind with | _ x =>
    have hhom : AbHom.compAb
        ({ toFun := Quot.lift (fun x => (augMap Y).toFun x)
            (fun a b ⟨z, hz⟩ => by
              dsimp [iFunctor, deg0Complex] at hz
              rw [(ab_sub_eq_zero_iff (FreeAbGrp Y.Carrier) a b).mp hz])
           map_add := fun a b => by
             induction a using Quot.ind with | _ x =>
             induction b using Quot.ind with | _ y =>
             exact (augMap Y).map_add x y } : AbHom _ Y)
        (AbHom.compAb ((QFunctor.compCat iFunctor).map (freeLift (fun s => freeGen (f.toFun (Quot.mk _ (freeGen s))))))
          ({ toFun := Quot.mk (H0Rel (deg0Complex (FreeAbGrp S)).toComplex), map_add := fun _ _ => rfl } : AbHom (FreeAbGrp S) (h0AbGrp (deg0Complex (FreeAbGrp S)).toComplex))) =
        AbHom.compAb f ({ toFun := Quot.mk (H0Rel (deg0Complex (FreeAbGrp S)).toComplex), map_add := fun _ _ => rfl } : AbHom (FreeAbGrp S) (h0AbGrp (deg0Complex (FreeAbGrp S)).toComplex)) := by
      apply freeAb_ext; intro s
      exact (congrArg (augMap Y).toFun (freeLift_gen _ s)).trans (freeLift_gen id _)
    exact congrArg (fun (φ : AbHom _ _) => φ.toFun x) hhom

/-- `F1 ∘ L` preserves the projective coequalizer presentations in `AbCat`. -/
private lemma F1L_preserves_coeq (M : AbGrp) :
    IsCoequalizer AbCat
      ((F1Functor.compCat LFunctor).map ((QFunctor.compCat iFunctor).map (freeAbProjGen.u M)))
      ((F1Functor.compCat LFunctor).map ((QFunctor.compCat iFunctor).map (freeAbProjGen.v M)))
      ((F1Functor.compCat LFunctor).map (freeAbProjGen.q M)) := by
  constructor
  · exact ((F1Functor.compCat LFunctor).map_comp _ _).symm.trans
      ((congrArg (F1Functor.compCat LFunctor).map (freeAbProjGen.isCoequalizer M).1).trans
        ((F1Functor.compCat LFunctor).map_comp _ _))
  · intro (Z : AbGrp) (h : AbHom _ Z) hh
    let M0 : AbGrp := (QFunctor.compCat iFunctor).obj (freeAbProjGen.p0 M)
    let embed : M.Carrier → (h0Mod2AbGrp (freeResComplex M0).toComplex).Carrier :=
      fun m => Quot.mk (H0Mod2Rel _) (freeGen (Quot.mk (H0Rel (deg0Complex (FreeAbGrp M.Carrier)).toComplex) (freeGen m)))
    have hq_embed : ∀ m : M.Carrier,
        ((F1Functor.compCat LFunctor).map (freeAbProjGen.q M)).toFun (embed m) =
        Quot.mk (H0Mod2Rel (freeResComplex M).toComplex) (freeGen m) := by
      intro m
      have h1 : Quot.mk (H0Rel (freeResComplex M).toComplex)
          (((liftChainMap (AbHom.compAb (freeResUnit M) (freeAbProjGen.q M))).f 0).toFun
            (freeGen (Quot.mk (H0Rel (deg0Complex (FreeAbGrp M.Carrier)).toComplex) (freeGen m)))) =
          Quot.mk (H0Rel (freeResComplex M).toComplex) (freeGen m) :=
        (liftChainMap_h0 (AbHom.compAb (freeResUnit M) (freeAbProjGen.q M)) _).trans
          ((congrArg (AbHom.compAb (freeResUnit M) (freeAbProjGen.q M)).toFun (freeLift_gen id _)).trans
            (congrArg (freeResUnit M).toFun (freeLift_gen id m)))
      obtain ⟨w, hw⟩ := (h0Rel_equiv (freeResComplex M).toComplex _ _).mp h1
      apply Quot.sound
      exact ⟨w, (FreeAbGrp M.Carrier).zero, ((FreeAbGrp M.Carrier).zero_add _).symm ▸ (ab_add_zero (FreeAbGrp M.Carrier) _).symm ▸ hw⟩
    -- Key: if two elements x, y ∈ (F1 ∘ L)(M) are related by H0Mod2Rel, then freeLift (fun m => h (embed m)) agrees!
    let k0 : AbHom (FreeAbGrp M.Carrier) Z := freeLift (fun m => h.toFun (embed m))
    have hkh : AbHom.compAb h (freeLift embed) = k0 := by
      apply freeAb_ext; intro m
      exact (congrArg h.toFun (freeLift_gen embed m)).trans (freeLift_gen (fun m => h.toFun (embed m)) m).symm
    have hq_hom : ∀ y : (FreeAbGrp M.Carrier).Carrier,
        Quot.mk (H0Mod2Rel (freeResComplex M0).toComplex) (freeGen (Quot.mk (H0Rel (deg0Complex (FreeAbGrp M.Carrier)).toComplex) y)) =
        (freeLift embed).toFun y := by
      have hhom2 : AbHom.compAb
          ({ toFun := Quot.lift (fun a => Quot.mk (H0Mod2Rel (freeResComplex M0).toComplex) a)
              (fun a b ⟨w', hw'⟩ => Quot.sound ⟨w', (FreeAbGrp _).zero, ((FreeAbGrp _).zero_add _).symm ▸ (ab_add_zero (FreeAbGrp _) _).symm ▸ hw'⟩)
             map_add := fun a b => by
               induction a using Quot.ind with | _ a =>
               induction b using Quot.ind with | _ b => rfl } : AbHom (h0AbGrp (freeResComplex M0).toComplex) (h0Mod2AbGrp (freeResComplex M0).toComplex))
          (AbHom.compAb (freeResUnit M0) ({ toFun := Quot.mk (H0Rel (deg0Complex (FreeAbGrp M.Carrier)).toComplex), map_add := fun _ _ => rfl } : AbHom (FreeAbGrp M.Carrier) M0)) =
          freeLift embed := by
        apply freeAb_ext; intro m
        exact (freeLift_gen embed m).symm
      intro y
      exact congrArg (fun (φ : AbHom _ _) => φ.toFun y) hhom2
    have hk0_mod2 : ∀ a b : (FreeAbGrp M.Carrier).Carrier, H0Mod2Rel (freeResComplex M).toComplex a b →
        k0.toFun a = k0.toFun b := by
      intro a b ⟨w, z, hwz⟩
      -- Show k0(d_0 w) = 0 and k0(z + z) = 0!
      have hk0_d0 : k0.toFun ((resStep M 1).d.toFun w) = Z.zero := by
        have hhom : AbHom.compAb k0 (resStep M 1).d =
            { toFun := fun _ => Z.zero, map_add := fun _ _ => (Z.zero_add Z.zero).symm } := by
          apply freeAb_ext; intro s
          have hhh := congrArg (fun (φ : AbHom _ _) => φ.toFun
            (Quot.mk (H0Mod2Rel _) (freeGen (Quot.mk (H0Rel (deg0Complex (FreeAbGrp (resStep M 1).gen)).toComplex) (freeGen s))))) hh
          have hrhs : ((F1Functor.compCat LFunctor).map ((QFunctor.compCat iFunctor).map (freeAbProjGen.v M))).toFun
              (Quot.mk (H0Mod2Rel _) (freeGen (Quot.mk (H0Rel (deg0Complex (FreeAbGrp (resStep M 1).gen)).toComplex) (freeGen s)))) =
              Quot.mk (H0Mod2Rel (freeResComplex M0).toComplex) (FreeAbGrp M0.Carrier).zero := by
            have h1 : Quot.mk (H0Rel (freeResComplex M0).toComplex)
                (((liftChainMap (AbHom.compAb (freeResUnit M0) ((QFunctor.compCat iFunctor).map (freeAbProjGen.v M)))).f 0).toFun
                  (freeGen (Quot.mk _ (freeGen s)))) =
                Quot.mk (H0Rel (freeResComplex M0).toComplex) (FreeAbGrp M0.Carrier).zero :=
              (liftChainMap_h0 (AbHom.compAb (freeResUnit M0) ((QFunctor.compCat iFunctor).map (freeAbProjGen.v M))) _).trans
                ((congrArg (AbHom.compAb (freeResUnit M0) ((QFunctor.compCat iFunctor).map (freeAbProjGen.v M))).toFun (freeLift_gen id _)).trans
                  (abHom_map_zero (freeResUnit M0)))
            obtain ⟨w', hw'⟩ := (h0Rel_equiv (freeResComplex M0).toComplex _ _).mp h1
            apply Quot.sound
            exact ⟨w', (FreeAbGrp M0.Carrier).zero,
              hw'.trans ((ab_add_zero (FreeAbGrp M0.Carrier) _).symm.trans
                (congrArg ((FreeAbGrp M0.Carrier).add _) ((FreeAbGrp M0.Carrier).zero_add _).symm))⟩
          have hlhs : ((F1Functor.compCat LFunctor).map ((QFunctor.compCat iFunctor).map (freeAbProjGen.u M))).toFun
              (Quot.mk (H0Mod2Rel _) (freeGen (Quot.mk (H0Rel (deg0Complex (FreeAbGrp (resStep M 1).gen)).toComplex) (freeGen s)))) =
              (freeLift embed).toFun s.val := by
            have h1 : Quot.mk (H0Rel (freeResComplex M0).toComplex)
                (((liftChainMap (AbHom.compAb (freeResUnit M0) ((QFunctor.compCat iFunctor).map (freeAbProjGen.u M)))).f 0).toFun
                  (freeGen (Quot.mk _ (freeGen s)))) =
                Quot.mk (H0Rel (freeResComplex M0).toComplex)
                  (freeGen (Quot.mk (H0Rel (deg0Complex (FreeAbGrp M.Carrier)).toComplex) s.val)) :=
              (liftChainMap_h0 (AbHom.compAb (freeResUnit M0) ((QFunctor.compCat iFunctor).map (freeAbProjGen.u M))) _).trans
                ((congrArg (AbHom.compAb (freeResUnit M0) ((QFunctor.compCat iFunctor).map (freeAbProjGen.u M))).toFun (freeLift_gen id _)).trans
                  (congrArg (fun t => Quot.mk (H0Rel (freeResComplex M0).toComplex) (freeGen (Quot.mk _ t))) (resStep_d_gen M 0 s)))
            obtain ⟨w', hw'⟩ := (h0Rel_equiv (freeResComplex M0).toComplex _ _).mp h1
            exact (Quot.sound ⟨w', (FreeAbGrp M0.Carrier).zero, ((FreeAbGrp M0.Carrier).zero_add _).symm ▸ (ab_add_zero (FreeAbGrp M0.Carrier) _).symm ▸ hw'⟩).trans
              (hq_hom s.val)
          exact (congrArg k0.toFun (resStep_d_gen M 0 s)).trans
            ((congrArg (fun (φ : AbHom _ _) => φ.toFun s.val) hkh).symm.trans
              ((congrArg h.toFun hlhs.symm).trans (hhh.trans ((congrArg h.toFun hrhs).trans (abHom_map_zero h)))))
        exact congrArg (fun (φ : AbHom _ _) => φ.toFun w) hhom
      have hk0_two : k0.toFun ((FreeAbGrp M.Carrier).add z z) = Z.zero := by
        have h2 : (freeLift embed).toFun ((FreeAbGrp M.Carrier).add z z) =
            (h0Mod2AbGrp (freeResComplex M0).toComplex).zero := by
          refine ((freeLift embed).map_add z z).trans ?_
          generalize (freeLift embed).toFun z = qz
          induction qz using Quot.ind with | _ u =>
          apply Quot.sound
          refine ⟨(FreeAbGrp _).zero, u, ?_⟩
          exact (congrArg ((FreeAbGrp M0.Carrier).add _) (ab_neg_zero (FreeAbGrp M0.Carrier))).trans
            ((ab_add_zero (FreeAbGrp M0.Carrier) _).trans
              (((FreeAbGrp M0.Carrier).zero_add _).symm.trans
                (congrArg (fun t => (FreeAbGrp M0.Carrier).add t _) (abHom_map_zero _).symm)))
        exact (congrArg (fun (φ : AbHom _ _) => φ.toFun ((FreeAbGrp M.Carrier).add z z)) hkh).symm.trans
          ((congrArg h.toFun h2).trans (abHom_map_zero h))
      have hsub := congrArg k0.toFun hwz
      have hlhs : k0.toFun ((FreeAbGrp M.Carrier).add a ((FreeAbGrp M.Carrier).neg b)) =
          Z.add (k0.toFun a) (Z.neg (k0.toFun b)) :=
        (k0.map_add a ((FreeAbGrp M.Carrier).neg b)).trans (congrArg (Z.add _) (abHom_map_neg k0 b))
      have hrhs : k0.toFun ((FreeAbGrp M.Carrier).add ((resStep M 1).d.toFun w) ((FreeAbGrp M.Carrier).add z z)) = Z.zero :=
        (k0.map_add _ _).trans ((congrArg₂ Z.add hk0_d0 hk0_two).trans (Z.zero_add Z.zero))
      exact (ab_sub_eq_zero_iff Z _ _).mp (hlhs.symm.trans (hsub.trans hrhs))
    let k : AbHom ((F1Functor.compCat LFunctor).obj M) Z :=
      { toFun := Quot.lift k0.toFun hk0_mod2
        map_add := fun a b => by
          induction a using Quot.ind with | _ x =>
          induction b using Quot.ind with | _ y =>
          exact k0.map_add x y }
    refine ⟨k, ?_, ?_⟩
    · apply abHom_ext; intro q
      induction q using Quot.ind with | _ x =>
      have hhom : AbHom.compAb (AbHom.compAb k ((F1Functor.compCat LFunctor).map (freeAbProjGen.q M)))
          ({ toFun := Quot.mk (H0Mod2Rel (freeResComplex M0).toComplex), map_add := fun _ _ => rfl } : AbHom (FreeAbGrp M0.Carrier) (h0Mod2AbGrp (freeResComplex M0).toComplex)) =
          AbHom.compAb h ({ toFun := Quot.mk (H0Mod2Rel (freeResComplex M0).toComplex), map_add := fun _ _ => rfl } : AbHom (FreeAbGrp M0.Carrier) (h0Mod2AbGrp (freeResComplex M0).toComplex)) := by
        apply freeAb_ext; intro qy
        induction qy using Quot.ind with | _ y =>
        have hhom_y :
            AbHom.compAb (AbHom.compAb k ((F1Functor.compCat LFunctor).map (freeAbProjGen.q M))) (freeLift embed) =
            AbHom.compAb h (freeLift embed) := by
          apply freeAb_ext; intro m
          exact (congrArg (AbHom.compAb k ((F1Functor.compCat LFunctor).map (freeAbProjGen.q M))).toFun (freeLift_gen embed m)).trans
            ((congrArg k.toFun (hq_embed m)).trans
              ((freeLift_gen (fun m => h.toFun (embed m)) m).trans (congrArg h.toFun (freeLift_gen embed m)).symm))
        exact (congrArg (AbHom.compAb k ((F1Functor.compCat LFunctor).map (freeAbProjGen.q M))).toFun (hq_hom y)).trans
          ((congrArg (fun (φ : AbHom _ _) => φ.toFun y) hhom_y).trans (congrArg h.toFun (hq_hom y).symm))
      exact congrArg (fun (φ : AbHom _ _) => φ.toFun x) hhom
    · intro k' hk'
      apply abHom_ext; intro q
      induction q using Quot.ind with | _ x =>
      have hhom : AbHom.compAb k' ({ toFun := Quot.mk (H0Mod2Rel (freeResComplex M).toComplex), map_add := fun _ _ => rfl } : AbHom (FreeAbGrp M.Carrier) (h0Mod2AbGrp (freeResComplex M).toComplex)) =
          AbHom.compAb k ({ toFun := Quot.mk (H0Mod2Rel (freeResComplex M).toComplex), map_add := fun _ _ => rfl } : AbHom (FreeAbGrp M.Carrier) (h0Mod2AbGrp (freeResComplex M).toComplex)) := by
        apply freeAb_ext; intro m
        exact (congrArg k'.toFun (hq_embed m).symm).trans
          ((congrArg (fun (φ : AbHom _ _) => φ.toFun (embed m)) hk').trans (freeLift_gen (fun m => h.toFun (embed m)) m).symm)
      exact congrArg (fun (φ : AbHom _ _) => φ.toFun x) hhom

/-! ### 4.5 `F2 = H_1 mod 2` and Strict Obstruction at `ZMod2Grp` -/

private def h1Mod2AbGrp (C : ChainComplex) : AbGrp where
  Carrier := Quot (H1Mod2Rel C)
  zero := Quot.mk _ ⟨(C.deg 1).zero, ⟨(C.deg 0).zero, by rw [abHom_map_zero, (C.deg 0).zero_add]⟩⟩
  add := quotLift2
    (fun x y => Quot.mk _ ⟨(C.deg 1).add x.val y.val, by
      rcases x.property with ⟨zx, hzx⟩
      rcases y.property with ⟨zy, hzy⟩
      refine ⟨(C.deg 0).add zx zy, ?_⟩
      rw [(C.d 0).map_add, hzx, hzy, (C.deg 0).add_assoc,
        ← (C.deg 0).add_assoc zx zy zy, (C.deg 0).add_comm zx zy,
        (C.deg 0).add_assoc zy zx zy, ← (C.deg 0).add_assoc, (C.deg 0).add_comm zy zx]⟩)
    (fun a b₁ b₂ ⟨w, z, hwz⟩ => by
      apply Quot.sound
      refine ⟨w, z, ?_⟩
      dsimp only
      rw [ab_neg_add, (C.deg 1).add_assoc, ← (C.deg 1).add_assoc b₁.val ((C.deg 1).neg a.val),
        (C.deg 1).add_comm b₁.val ((C.deg 1).neg a.val), (C.deg 1).add_assoc ((C.deg 1).neg a.val) b₁.val,
        ← (C.deg 1).add_assoc a.val ((C.deg 1).neg a.val), ab_add_right_neg, (C.deg 1).zero_add, hwz])
    (fun a₁ a₂ b ⟨w, z, hwz⟩ => by
      apply Quot.sound
      refine ⟨w, z, ?_⟩
      dsimp only
      rw [ab_neg_add, (C.deg 1).add_assoc, ← (C.deg 1).add_assoc b.val ((C.deg 1).neg a₂.val),
        (C.deg 1).add_comm b.val ((C.deg 1).neg a₂.val), (C.deg 1).add_assoc ((C.deg 1).neg a₂.val) b.val,
        ab_add_right_neg, ab_add_zero, hwz])
  neg := Quot.lift
    (fun x => Quot.mk _ ⟨(C.deg 1).neg x.val, by
      rcases x.property with ⟨zx, hzx⟩
      refine ⟨(C.deg 0).neg zx, ?_⟩
      rw [abHom_map_neg, hzx, ab_neg_add]⟩)
    (fun a b ⟨w, z, hwz⟩ => by
      apply Quot.sound
      refine ⟨(C.deg 2).neg w, (C.deg 1).neg z, ?_⟩
      exact (ab_neg_add (C.deg 1) a.val ((C.deg 1).neg b.val)).symm.trans
        ((congrArg (C.deg 1).neg hwz).trans
          ((ab_neg_add (C.deg 1) _ _).trans
            (congrArg₂ (C.deg 1).add (abHom_map_neg (C.d 1) w).symm (ab_neg_add (C.deg 1) z z)))))
  add_assoc a b c := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    induction c using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) (Subtype.ext ((C.deg 1).add_assoc a.val b.val c.val))
  zero_add a := by
    induction a using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext ((C.deg 1).zero_add a.val))
  add_comm a b := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (Subtype.ext ((C.deg 1).add_comm a.val b.val))
  add_left_neg a := by
    induction a using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext ((C.deg 1).add_left_neg a.val))

private def F2Functor : Functor KAbCat AbCat where
  obj C := h1Mod2AbGrp C.toComplex
  map {C D} fq :=
    { toFun := Quot.lift
        (fun (f : ChainMap C.toComplex D.toComplex) => Quot.lift
          (fun (x : H1Mod2Cycle C.toComplex) => Quot.mk (H1Mod2Rel D.toComplex)
            (Subtype.mk ((f.f 1).toFun x.val) (by
              rcases x.property with ⟨z, hz⟩
              exact ⟨(f.f 0).toFun z, (f.comm 0 x.val).trans ((congrArg (f.f 0).toFun hz).trans ((f.f 0).map_add z z))⟩)))
          (fun a b ⟨w, z, hwz⟩ => by
            apply Quot.sound
            refine ⟨(f.f 2).toFun w, (f.f 1).toFun z, ?_⟩
            dsimp only
            rw [f.comm 1, ← (f.f 1).map_add, ← (f.f 1).map_add, ← hwz, (f.f 1).map_add, abHom_map_neg]))
        (fun f₁ f₂ ⟨h, _, hs⟩ => by
          funext q
          induction q using Quot.ind with | _ x =>
          apply Quot.sound
          rcases x.property with ⟨z, hz⟩
          refine ⟨(h 1).toFun x.val, (h 0).toFun z, ?_⟩
          dsimp only
          rw [hs 0 x.val, hz, (h 0).map_add])
        fq
      map_add := fun a b => by
        induction fq using Quot.ind with | _ f =>
        induction a using Quot.ind with | _ x =>
        induction b using Quot.ind with | _ y =>
        exact congrArg (Quot.mk _) (Subtype.ext ((f.f 1).map_add x.val y.val)) }
  map_id C := by
    apply abHom_ext; intro q
    induction q using Quot.ind with | _ x => rfl
  map_comp {C D E} gq fq := by
    induction gq using Quot.ind with | _ g =>
    induction fq using Quot.ind with | _ f =>
    apply abHom_ext; intro q
    induction q using Quot.ind with | _ x => rfl

private def zeroAbFunctor : Functor AbCat AbCat where
  obj _ := ZeroAbGrp
  map _ := AbHom.idAb ZeroAbGrp
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma F2_trivial_on_free (S : Type) (x : (F2Functor.obj (iFunctor.obj S)).Carrier) :
    x = (F2Functor.obj (iFunctor.obj S)).zero := by
  induction x using Quot.ind with | _ a =>
  rcases a with ⟨u, hu⟩
  cases u
  rfl

private lemma H2_is_lan :
    ∃ (ups2 : NatTrans (F2Functor.compCat iFunctor) (zeroAbFunctor.compCat (QFunctor.compCat iFunctor))),
      IsLeftKanExt (QFunctor.compCat iFunctor) (F2Functor.compCat iFunctor) zeroAbFunctor ups2 := by
  let ups2 : NatTrans (F2Functor.compCat iFunctor) (zeroAbFunctor.compCat (QFunctor.compCat iFunctor)) :=
    { app := fun _ => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }
      naturality := fun _ => rfl }
  refine ⟨ups2, fun G α => ?_⟩
  let β : NatTrans zeroAbFunctor G :=
    { app := fun M => { toFun := fun _ => (G.obj M).zero, map_add := fun _ _ => ((G.obj M).zero_add _).symm }
      naturality := fun {M N} f => by
        apply abHom_ext; intro _
        dsimp [AbCat, AbHom.compAb, zeroAbFunctor]
        exact abHom_map_zero (G.map f) }
  refine ⟨β, ?_, ?_⟩
  · apply natTrans_ext; intro S
    apply abHom_ext; intro x
    exact (congrArg (((β.whiskerRight (QFunctor.compCat iFunctor)).vcomp ups2).app S).toFun (F2_trivial_on_free S x)).trans
      ((abHom_map_zero (α.app S)).symm.trans (congrArg (α.app S).toFun (F2_trivial_on_free S x).symm))
  · intro β' _
    apply natTrans_ext; intro M
    apply abHom_ext; intro u
    cases u
    exact abHom_map_zero (β'.app M)

/-- Non-trivial element of `F2(L(ZMod2Grp)) = Tor_1(Z/2, Z/2)`. -/
private lemma F2L_ZMod2_nontrivial :
    ∃ y : ((F2Functor.compCat LFunctor).obj ZMod2Grp).Carrier,
      y ≠ ((F2Functor.compCat LFunctor).obj ZMod2Grp).zero := by
  -- Construct the 1-cycle y = freeGen ⟨2 • freeGen true, _⟩
  let twoTrue : (FreeAbGrp Bool).Carrier := (FreeAbGrp Bool).add (freeGen true) (freeGen true)
  have hker : (augMap ZMod2Grp).toFun twoTrue = ZMod2Grp.zero :=
    ((augMap ZMod2Grp).map_add (freeGen true) (freeGen true)).trans
      ((congrArg₂ ZMod2Grp.add (freeLift_gen (id : ZMod2Grp.Carrier → ZMod2Grp.Carrier) true)
        (freeLift_gen (id : ZMod2Grp.Carrier → ZMod2Grp.Carrier) true)).trans rfl)
  let yCyc : H1Mod2Cycle (freeResComplex ZMod2Grp).toComplex :=
    ⟨freeGen ⟨twoTrue, hker⟩, ⟨freeGen true, resStep_d_gen ZMod2Grp 0 ⟨twoTrue, hker⟩⟩⟩
  refine ⟨Quot.mk (H1Mod2Rel (freeResComplex ZMod2Grp).toComplex) yCyc, ?_⟩
  -- Define a parity homomorphism ψ : FreeAbGrp (resStep ZMod2Grp 1).gen → ZMod2Grp
  -- sending generator s : { x : FreeAbGrp Bool // ε x = false } to ((x.val true / 2) % 2 ≠ 0)
  have heven : ∀ x : (FreeAbGrp Bool).Carrier, (augMap ZMod2Grp).toFun x = false →
      x.val true % 2 = 0 := by
    intro x hx
    have hmod : augMap ZMod2Grp =
        ({ toFun := fun u => decide (u.val true % 2 ≠ 0)
           map_add := fun u v => by
             change decide ((u.val true + v.val true) % 2 ≠ 0) =
               (decide (u.val true % 2 ≠ 0) ^^ decide (v.val true % 2 ≠ 0))
             have hu := Int.emod_nonneg (u.val true) (by omega : (2 : Int) ≠ 0)
             have hv := Int.emod_nonneg (v.val true) (by omega : (2 : Int) ≠ 0)
             have hu2 : u.val true % 2 < 2 := Int.emod_lt_of_pos _ (by omega)
             have hv2 : v.val true % 2 < 2 := Int.emod_lt_of_pos _ (by omega)
             have hadd : (u.val true + v.val true) % 2 = (u.val true % 2 + v.val true % 2) % 2 := Int.add_emod _ _ _
             have hu01 : u.val true % 2 = 0 ∨ u.val true % 2 = 1 := by omega
             have hv01 : v.val true % 2 = 0 ∨ v.val true % 2 = 1 := by omega
             rcases hu01 with h1 | h1 <;> rcases hv01 with h2 | h2
             · have h3 : (u.val true + v.val true) % 2 = 0 := by omega
               simp [h1, h2, h3]
             · have h3 : (u.val true + v.val true) % 2 = 1 := by omega
               simp [h1, h2, h3]
             · have h3 : (u.val true + v.val true) % 2 = 1 := by omega
               simp [h1, h2, h3]
             · have h3 : (u.val true + v.val true) % 2 = 0 := by omega
               simp [h1, h2, h3] } : AbHom (FreeAbGrp Bool) ZMod2Grp) := by
      apply freeAb_ext; intro b
      refine (freeLift_gen id b).trans ?_
      cases b
      · change false = decide ((freeGen false).val true % 2 ≠ 0)
        rw [freeGen_apply_ne (show true ≠ false by decide)]; decide
      · change true = decide ((freeGen true).val true % 2 ≠ 0)
        rw [freeGen_apply_self]; decide
    have h1 : decide (x.val true % 2 ≠ 0) = false :=
      (congrArg (fun (φ : AbHom _ _) => φ.toFun x) hmod).symm.trans hx
    have : ¬ (x.val true % 2 ≠ 0) := by
      intro hne
      have : decide (x.val true % 2 ≠ 0) = true := decide_eq_true hne
      rw [this] at h1; cases h1
    omega
  -- Define integer-valued homomorphism halfTrue : FreeAbGrp (resStep ZMod2Grp 1).gen → Int (via FinIntGrp 1)
  let halfTrue : AbHom (FreeAbGrp (resStep ZMod2Grp 1).gen) (FinIntGrp 1) :=
    freeLift (fun s => fun _ => s.val.val true / 2)
  -- Show 2 * halfTrue(u) = ((resStep ZMod2Grp 1).d u).val true for all u
  have h2half : ∀ u : (FreeAbGrp (resStep ZMod2Grp 1).gen).Carrier,
      2 * (halfTrue.toFun u ⟨0, by decide⟩) = ((resStep ZMod2Grp 1).d.toFun u).val true := by
    have hhom : ({ toFun := fun u _ => 2 * (halfTrue.toFun u ⟨0, by decide⟩)
                   map_add := fun u v => funext fun _ => by
                     dsimp [FinIntGrp]
                     rw [halfTrue.map_add]; dsimp [FinIntGrp]; omega } : AbHom _ (FinIntGrp 1)) =
        { toFun := fun u _ => ((resStep ZMod2Grp 1).d.toFun u).val true
          map_add := fun u v => funext fun _ => by
            rw [(resStep ZMod2Grp 1).d.map_add]; rfl } := by
      apply freeAb_ext; intro s
      funext i
      have h1 : halfTrue.toFun (freeGen s) ⟨0, by decide⟩ = s.val.val true / 2 :=
        congrArg (fun (f : (FinIntGrp 1).Carrier) => f ⟨0, by decide⟩)
          (freeLift_gen (fun s : (resStep ZMod2Grp 1).gen => (fun _ : Fin 1 => s.val.val true / 2 : (FinIntGrp 1).Carrier)) s)
      have h2 : ((resStep ZMod2Grp 1).d.toFun (freeGen s)).val true = s.val.val true :=
        congrFun (congrArg Subtype.val (resStep_d_gen ZMod2Grp 0 s)) true
      have hev := heven s.val s.property
      change 2 * halfTrue.toFun (freeGen s) ⟨0, by decide⟩ = ((resStep ZMod2Grp 1).d.toFun (freeGen s)).val true
      omega
    intro u
    exact congrArg (fun (φ : AbHom _ (FinIntGrp 1)) => φ.toFun u ⟨0, by decide⟩) hhom
  -- Define ψ : Quot (H1Mod2Rel _) → Bool by x ↦ decide (halfTrue x.val 0 % 2 ≠ 0)
  let ψ : ((F2Functor.compCat LFunctor).obj ZMod2Grp).Carrier → Bool :=
    Quot.lift (fun x => decide ((halfTrue.toFun x.val ⟨0, by decide⟩) % 2 ≠ 0))
      (fun a b ⟨w, z, hwz⟩ => by
        have h1 := congrArg (fun u => halfTrue.toFun u ⟨0, by decide⟩) hwz
        have h1l : halfTrue.toFun ((FreeAbGrp _).add a.val ((FreeAbGrp _).neg b.val)) ⟨0, by decide⟩ =
            halfTrue.toFun a.val ⟨0, by decide⟩ + -(halfTrue.toFun b.val ⟨0, by decide⟩) :=
          (congrFun (halfTrue.map_add a.val ((FreeAbGrp _).neg b.val)) (⟨0, by decide⟩ : Fin 1)).trans
            (congrArg (halfTrue.toFun a.val ⟨0, by decide⟩ + ·) (congrFun (abHom_map_neg halfTrue b.val) (⟨0, by decide⟩ : Fin 1)))
        have h1r : halfTrue.toFun ((FreeAbGrp _).add ((resStep ZMod2Grp 2).d.toFun w) ((FreeAbGrp _).add z z)) ⟨0, by decide⟩ =
            halfTrue.toFun ((resStep ZMod2Grp 2).d.toFun w) ⟨0, by decide⟩ + (halfTrue.toFun z ⟨0, by decide⟩ + halfTrue.toFun z ⟨0, by decide⟩) :=
          (congrFun (halfTrue.map_add _ _) (⟨0, by decide⟩ : Fin 1)).trans
            (congrArg (_ + ·) (congrFun (halfTrue.map_add z z) (⟨0, by decide⟩ : Fin 1)))
        have h1' := h1l.symm.trans (h1.trans h1r)
        have hw0 : halfTrue.toFun ((resStep ZMod2Grp 2).d.toFun w) ⟨0, by decide⟩ = 0 := by
          have h2 := h2half ((resStep ZMod2Grp 2).d.toFun w)
          have hdsq : ((resStep ZMod2Grp 1).d.toFun ((resStep ZMod2Grp 2).d.toFun w)).val true = 0 :=
            congrFun (congrArg Subtype.val ((freeResComplex ZMod2Grp).toComplex.d_sq 0 w)) true
          omega
        rw [hw0] at h1'
        have ha_eq : (halfTrue.toFun a.val ⟨0, by decide⟩) % 2 = (halfTrue.toFun b.val ⟨0, by decide⟩) % 2 := by
          omega
        rw [ha_eq])
  intro heq
  have hψ := congrArg ψ heq
  have hLHS : ψ (Quot.mk (H1Mod2Rel (freeResComplex ZMod2Grp).toComplex) yCyc) = true := by
    have h1 : halfTrue.toFun yCyc.val ⟨0, by decide⟩ = twoTrue.val true / 2 :=
      congrArg (fun (f : (FinIntGrp 1).Carrier) => f ⟨0, by decide⟩)
        (freeLift_gen (fun s : (resStep ZMod2Grp 1).gen => (fun _ : Fin 1 => s.val.val true / 2 : (FinIntGrp 1).Carrier)) ⟨twoTrue, hker⟩)
    have h2 : twoTrue.val true = 2 := by
      change (freeGen true).val true + (freeGen true).val true = 2
      rw [freeGen_apply_self]; rfl
    change decide ((halfTrue.toFun yCyc.val ⟨0, by decide⟩) % 2 ≠ 0) = true
    rw [h1, h2]
    decide
  have hRHS : ψ ((F2Functor.compCat LFunctor).obj ZMod2Grp).zero = false := by
    have h1 : halfTrue.toFun (FreeAbGrp (resStep ZMod2Grp 1).gen).zero ⟨0, by decide⟩ = 0 :=
      congrFun (abHom_map_zero halfTrue) ⟨0, by decide⟩
    change decide ((halfTrue.toFun (FreeAbGrp (resStep ZMod2Grp 1).gen).zero ⟨0, by decide⟩) % 2 ≠ 0) = false
    rw [h1]
    decide
  have hcontra : true = false := hLHS.symm.trans (hψ.trans hRHS)
  cases hcontra

private theorem part4_homological_instantiation :
    ∃ (Q : Functor KAbCat AbCat) (L : Functor AbCat KAbCat)
      (adj : Adjunction L Q) (i : Functor FreeAbCat KAbCat)
      (F1 F2 : Functor KAbCat AbCat),
      (∀ C : AcyclicComplex, (Q.obj C).Carrier = Quot (H0Rel C.toComplex)) ∧
      (∀ S : Type, i.obj S = deg0Complex (FreeAbGrp S)) ∧
      (∀ M : AbGrp, ∃ inv : AbHom (Q.obj (L.obj M)) M,
        AbHom.compAb (adj.unit.app M) inv = AbHom.idAb (Q.obj (L.obj M)) ∧
        AbHom.compAb inv (adj.unit.app M) = AbHom.idAb M) ∧
      (∀ S : Type, ∃ iso : CatIso KAbCat (L.obj (Q.obj (i.obj S))) (i.obj S),
        iso.hom = adj.counit.app (i.obj S)) ∧
      (∀ C : AcyclicComplex, (F1.obj C).Carrier = Quot (H0Mod2Rel C.toComplex)) ∧
      (∃ (ups1 : NatTrans (F1.compCat i) ((F1.compCat L).compCat (Q.compCat i))),
        IsLeftKanExt (Q.compCat i) (F1.compCat i) (F1.compCat L) ups1) ∧
      (∀ C : AcyclicComplex, (F2.obj C).Carrier = Quot (H1Mod2Rel C.toComplex)) ∧
      (∃ (H2 : Functor AbCat AbCat) (ups2 : NatTrans (F2.compCat i) (H2.compCat (Q.compCat i))),
        IsLeftKanExt (Q.compCat i) (F2.compCat i) H2 ups2 ∧
        (∀ x : (H2.obj ZMod2Grp).Carrier, x = (H2.obj ZMod2Grp).zero) ∧
        (∃ y : ((F2.compCat L).obj ZMod2Grp).Carrier, y ≠ ((F2.compCat L).obj ZMod2Grp).zero) ∧
        ¬ Nonempty (NatIso H2 (F2.compCat L))) := by
  refine ⟨QFunctor, LFunctor, adjLQ, iFunctor, F1Functor, F2Functor,
    fun _ => rfl, fun _ => rfl,
    fun M => ⟨freeResUnitInv M, freeResUnit_hom_inv M, freeResUnit_inv_hom M⟩,
    fun S => ⟨counitIsoFree S, rfl⟩,
    fun _ => rfl, ?_, fun _ => rfl, ?_⟩
  · -- F1 ∘ L is Lan_{Q ∘ i}(F1 ∘ i) by Part 2b + freeAbProjGen + F1L_preserves_coeq!
    have h2 := (part2_comparison_and_agreement FreeAbCat KAbCat AbCat AbCat
      LFunctor QFunctor adjLQ iFunctor counitIsoFree (fun _ => rfl) F1Functor).2
      freeAbProjGen F1L_preserves_coeq
    exact ⟨_, h2.1⟩
  · obtain ⟨ups2, hlan2⟩ := H2_is_lan
    refine ⟨zeroAbFunctor, ups2, hlan2, fun x => by cases x; rfl, F2L_ZMod2_nontrivial, ?_⟩
    rintro ⟨iso⟩
    obtain ⟨y, hy⟩ := F2L_ZMod2_nontrivial
    apply hy
    have h1 := congrArg (fun (φ : AbHom _ _) => φ.toFun y) (iso.hom_inv ZMod2Grp)
    dsimp [AbCat, AbHom.compAb, AbHom.idAb] at h1
    have hzero : (iso.inv.app ZMod2Grp).toFun y = (zeroAbFunctor.obj ZMod2Grp).zero := rfl
    exact h1.symm.trans ((congrArg (iso.hom.app ZMod2Grp).toFun hzero).trans (abHom_map_zero (iso.hom.app ZMod2Grp)))

end OMA.S_mo_472619

theorem OMA.solution : type_of% @OMA.S_mo_472619.main :=
  ⟨OMA.S_mo_472619.part1_ran_via_left_adjoint,
   OMA.S_mo_472619.part2_comparison_and_agreement,
   OMA.S_mo_472619.part3_animation_equiv,
   OMA.S_mo_472619.part4_homological_instantiation⟩


