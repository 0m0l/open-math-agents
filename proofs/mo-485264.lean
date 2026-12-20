import OMAStatements.S_mo_485264

namespace OMA.S_mo_485264

/-! ### Group and Equivalence Relation Helpers -/

private lemma group_mul_left_cancel (G : GroupData) {a b c : G.Carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h' := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h'
  exact h'

private lemma group_hom_inv {H G : GroupData} (φ : GroupHomData H G) (h : H.Carrier) :
    φ.toFun (H.inv h) = G.inv (φ.toFun h) := by
  apply group_mul_left_cancel G (a := φ.toFun h)
  rw [← φ.map_mul, H.mul_inv, φ.map_one, G.mul_inv]

private lemma orbitRel_equiv {G : GroupData} (X : RightGSet G) :
    Equivalence (OrbitRel X) where
  refl x := ⟨G.one, X.act_one x⟩
  symm := fun ⟨g, hg⟩ => ⟨G.inv g, by rw [← hg, X.act_mul, G.mul_inv, X.act_one]⟩
  trans := fun ⟨g1, h1⟩ ⟨g2, h2⟩ => ⟨G.mul g1 g2, by rw [← X.act_mul, h1, h2]⟩

private lemma balancedRel_equiv {H G : GroupData} (φ : GroupHomData H G) (E : RightGSet H) :
    Equivalence (BalancedRel φ E) where
  refl p := ⟨H.one, E.act_one p.1, by rw [φ.map_one, G.one_mul]⟩
  symm := fun {p q} ⟨h, h1, h2⟩ =>
    ⟨H.inv h, by rw [← h1, E.act_mul, H.mul_inv, E.act_one], by
      rw [h2, group_hom_inv, ← G.mul_assoc, G.inv_mul, G.one_mul]⟩
  trans := fun {p q r} ⟨h1, ha1, hb1⟩ ⟨h2, ha2, hb2⟩ =>
    ⟨H.mul h1 h2, by rw [← E.act_mul, ha1, ha2], by
      rw [hb1, hb2, φ.map_mul, G.mul_assoc]⟩

private lemma quot_eq_iff_rel {α : Type} {r : α → α → Prop} (hr : Equivalence r) {a b : α} :
    Quot.mk r a = Quot.mk r b ↔ r a b := by
  constructor
  · intro h
    have hlift : ∀ x : Quot r, (Quot.lift (fun y => r a y)
        (fun y z hyz => propext ⟨fun hay => hr.trans hay hyz, fun haz => hr.trans haz (hr.symm hyz)⟩) x) =
        (Quot.lift (fun y => r a y)
        (fun y z hyz => propext ⟨fun hay => hr.trans hay hyz, fun haz => hr.trans haz (hr.symm hyz)⟩) x) :=
      fun _ => rfl
    have heq := congrArg (Quot.lift (fun y => r a y)
      (fun y z hyz => propext ⟨fun hay => hr.trans hay hyz, fun haz => hr.trans haz (hr.symm hyz)⟩)) h
    exact heq.mp (hr.refl a)
  · exact Quot.sound

private lemma equivMap_ext {G H : GroupData} {φ : GroupHomData G H}
    {X : RightGSet G} {Y : RightGSet H} (f1 f2 : EquivMap φ X Y)
    (h : ∀ x, f1.toFun x = f2.toFun x) : f1 = f2 := by
  cases f1; cases f2
  have hf : _ = _ := funext h
  subst hf; rfl

/-! ### Part 1: Freeness of `inducedAct` and `InducedRightGSet ≅ PullbackRightGSet` -/

private lemma inducedAct_free {H G : GroupData} (φ : GroupHomData H G)
    (E_H : PrincipalBundle H) (x : InducedCarrier φ E_H.toRightGSet) (g1 g2 : G.Carrier)
    (h : inducedAct φ E_H.toRightGSet x g1 = inducedAct φ E_H.toRightGSet x g2) : g1 = g2 := by
  induction x using Quot.ind with
  | _ p =>
    change Quot.mk (BalancedRel φ E_H.toRightGSet) (p.1, G.mul p.2 g1) =
           Quot.mk (BalancedRel φ E_H.toRightGSet) (p.1, G.mul p.2 g2) at h
    rcases (quot_eq_iff_rel (balancedRel_equiv φ E_H.toRightGSet)).mp h with ⟨k, hk1, hk2⟩
    have hk : k = H.one := E_H.act_free p.1 k H.one (hk1.trans (E_H.act_one p.1).symm)
    subst hk
    rw [φ.map_one, G.one_mul] at hk2
    exact group_mul_left_cancel G hk2

private def inducedPsi {H G : GroupData} {φ : GroupHomData H G}
    {E_H : PrincipalBundle H} {E_G : PrincipalBundle G}
    (j : EquivMap φ E_H.toRightGSet E_G.toRightGSet) :
    EquivMap (idHom G) (InducedRightGSet φ E_H.toRightGSet) (PullbackRightGSet j) where
  toFun x :=
    { base := inducedToBase φ E_H.toRightGSet x
      total := inducedToTotal j x
      compat := by
        induction x using Quot.ind with
        | _ p =>
          change proj E_G.toRightGSet (j.toFun p.1) = proj E_G.toRightGSet (E_G.act (j.toFun p.1) p.2)
          exact Quot.sound ⟨p.2, rfl⟩ }
  map_act x g := by
    induction x using Quot.ind with
    | _ p =>
      change (⟨proj E_H.toRightGSet p.1, E_G.act (j.toFun p.1) (G.mul p.2 g), _⟩ : PullbackCarrier j) =
             ⟨proj E_H.toRightGSet p.1, E_G.act (E_G.act (j.toFun p.1) p.2) g, _⟩
      simp only [E_G.act_mul]

private noncomputable def inducedPhi {H G : GroupData} {φ : GroupHomData H G}
    {E_H : PrincipalBundle H} {E_G : PrincipalBundle G}
    (j : EquivMap φ E_H.toRightGSet E_G.toRightGSet) :
    EquivMap (idHom G) (PullbackRightGSet j) (InducedRightGSet φ E_H.toRightGSet) where
  toFun y :=
    let e := Classical.choose (Quot.exists_rep y.base)
    have he : proj E_H.toRightGSet e = y.base := Classical.choose_spec (Quot.exists_rep y.base)
    have hcompat : proj E_G.toRightGSet (j.toFun e) = proj E_G.toRightGSet y.total := by
      have h1 : baseMap j (proj E_H.toRightGSet e) = proj E_G.toRightGSet (j.toFun e) := rfl
      rw [← h1, he, y.compat]
    Quot.mk (BalancedRel φ E_H.toRightGSet) (e, E_G.trans (j.toFun e) y.total hcompat)
  map_act y g := by
    dsimp only [PullbackRightGSet, InducedRightGSet, idHom]
    let e := Classical.choose (Quot.exists_rep y.base)
    have he : proj E_H.toRightGSet e = y.base := Classical.choose_spec (Quot.exists_rep y.base)
    have hc1 : proj E_G.toRightGSet (j.toFun e) = proj E_G.toRightGSet y.total := by
      change baseMap j (proj E_H.toRightGSet e) = _; rw [he, y.compat]
    have hc2 : proj E_G.toRightGSet (j.toFun e) = proj E_G.toRightGSet (E_G.act y.total g) := by
      rw [hc1]; exact Quot.sound ⟨g, rfl⟩
    have hg : E_G.trans (j.toFun e) (E_G.act y.total g) hc2 =
        G.mul (E_G.trans (j.toFun e) y.total hc1) g := by
      apply E_G.act_free (j.toFun e)
      rw [E_G.act_trans, ← E_G.act_mul, E_G.act_trans]
    change Quot.mk (BalancedRel φ E_H.toRightGSet) (e, E_G.trans (j.toFun e) (E_G.act y.total g) hc2) =
           Quot.mk (BalancedRel φ E_H.toRightGSet) (e, G.mul (E_G.trans (j.toFun e) y.total hc1) g)
    rw [hg]

private lemma inducedPhi_mk {H G : GroupData} {φ : GroupHomData H G}
    {E_H : PrincipalBundle H} {E_G : PrincipalBundle G}
    (j : EquivMap φ E_H.toRightGSet E_G.toRightGSet)
    (e : E_H.Carrier) (t : E_G.Carrier)
    (hc : baseMap j (proj E_H.toRightGSet e) = proj E_G.toRightGSet t) :
    (inducedPhi j).toFun ⟨proj E_H.toRightGSet e, t, hc⟩ =
      Quot.mk (BalancedRel φ E_H.toRightGSet) (e, E_G.trans (j.toFun e) t hc) := by
  dsimp only [inducedPhi]
  let e' := Classical.choose (Quot.exists_rep (proj E_H.toRightGSet e))
  have he' : proj E_H.toRightGSet e' = proj E_H.toRightGSet e :=
    Classical.choose_spec (Quot.exists_rep (proj E_H.toRightGSet e))
  apply Quot.sound
  let h := E_H.trans e' e he'
  refine ⟨h, E_H.act_trans e' e he', ?_⟩
  apply E_G.act_free (j.toFun e')
  rw [E_G.act_trans, ← E_G.act_mul, ← j.map_act, E_H.act_trans]
  exact (E_G.act_trans (j.toFun e) t hc).symm

private lemma inducedPhi_psi {H G : GroupData} {φ : GroupHomData H G}
    {E_H : PrincipalBundle H} {E_G : PrincipalBundle G}
    (j : EquivMap φ E_H.toRightGSet E_G.toRightGSet)
    (x : InducedCarrier φ E_H.toRightGSet) :
    (inducedPhi j).toFun ((inducedPsi j).toFun x) = x := by
  induction x using Quot.ind with
  | _ p =>
    dsimp only [inducedPsi, inducedToBase, inducedToTotal]
    refine (inducedPhi_mk j p.1 (E_G.act (j.toFun p.1) p.2) _).trans ?_
    have htr : proj E_G.toRightGSet (j.toFun p.1) = proj E_G.toRightGSet (E_G.act (j.toFun p.1) p.2) :=
      Quot.sound ⟨p.2, rfl⟩
    have hg : E_G.trans (j.toFun p.1) (E_G.act (j.toFun p.1) p.2) htr = p.2 :=
      E_G.act_free (j.toFun p.1) _ p.2 (E_G.act_trans _ _ htr)
    exact congrArg (fun g => Quot.mk (BalancedRel φ E_H.toRightGSet) (p.1, g)) hg

private lemma inducedPsi_phi {H G : GroupData} {φ : GroupHomData H G}
    {E_H : PrincipalBundle H} {E_G : PrincipalBundle G}
    (j : EquivMap φ E_H.toRightGSet E_G.toRightGSet)
    (y : PullbackCarrier j) :
    (inducedPsi j).toFun ((inducedPhi j).toFun y) = y := by
  rcases y with ⟨b, t, hc⟩
  rcases Quot.exists_rep b with ⟨e, rfl⟩
  refine (congrArg (inducedPsi j).toFun (inducedPhi_mk j e t hc)).trans ?_
  dsimp only [inducedPsi, inducedToBase, inducedToTotal]
  have pb_ext : ∀ (a b : PullbackCarrier j), a.base = b.base → a.total = b.total → a = b := by
    intro a b h1 h2; cases a; cases b; subst h1; subst h2; rfl
  exact pb_ext _ _ rfl (E_G.act_trans (j.toFun e) t hc)

/-! ### Part 2: Bijection Between `FrameLiftTriangle` and `BaseLiftTriangle` -/

private def frameToBase {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : PrincipalBundle G2} {E1 : PrincipalBundle G1} {E0 : PrincipalBundle G0}
    {P : PrincipalBundle G0}
    {j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet}
    {j1 : EquivMap φ E1.toRightGSet E0.toRightGSet}
    {f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet}
    (F : FrameLiftTriangle j2 j1 f0) : BaseLiftTriangle j2 j1 f0 where
  tau1 := Quot.lift (fun p => inducedToBase φ E1.toRightGSet (F.f1.toFun p)) (by
    intro p q hpq
    rcases hpq with ⟨g, rfl⟩
    rw [F.f1.map_act]
    induction (F.f1.toFun p) using Quot.ind with
    | _ x => rfl)
  tau2 := Quot.lift (fun p => inducedToBase (compHom ψ φ) E2.toRightGSet (F.f2.toFun p)) (by
    intro p q hpq
    rcases hpq with ⟨g, rfl⟩
    rw [F.f2.map_act]
    induction (F.f2.toFun p) using Quot.ind with
    | _ x => rfl)
  comm1 m := by
    induction m using Quot.ind with
    | _ p =>
      change baseMap j1 (inducedToBase φ E1.toRightGSet (F.f1.toFun p)) = proj E0.toRightGSet (f0.toFun p)
      rw [← F.comm1 p]
      exact (inducedPsi j1 |>.toFun (F.f1.toFun p)).compat
  comm2 m := by
    induction m using Quot.ind with
    | _ p =>
      change baseMap j2 (inducedToBase (compHom ψ φ) E2.toRightGSet (F.f2.toFun p)) =
             inducedToBase φ E1.toRightGSet (F.f1.toFun p)
      rw [← F.comm2 p]
      induction (F.f2.toFun p) using Quot.ind with
      | _ x => rfl

private noncomputable def baseToFrame {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : PrincipalBundle G2} {E1 : PrincipalBundle G1} {E0 : PrincipalBundle G0}
    {P : PrincipalBundle G0}
    {j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet}
    {j1 : EquivMap φ E1.toRightGSet E0.toRightGSet}
    {f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet}
    (B : BaseLiftTriangle j2 j1 f0) : FrameLiftTriangle j2 j1 f0 :=
  let j12 : EquivMap (compHom ψ φ) E2.toRightGSet E0.toRightGSet :=
    { toFun := fun x => j1.toFun (j2.toFun x)
      map_act := fun x g => by rw [j2.map_act, j1.map_act]; rfl }
  have hj12_base : ∀ b, baseMap j12 b = baseMap j1 (baseMap j2 b) := fun b => by
    induction b using Quot.ind with | _ x => rfl
  { f1 :=
      { toFun := fun p => (inducedPhi j1).toFun ⟨B.tau1 (proj P.toRightGSet p), f0.toFun p, B.comm1 (proj P.toRightGSet p)⟩
        map_act := fun p g => by
          have hproj : proj P.toRightGSet (P.act p g) = proj P.toRightGSet p :=
            (Quot.sound ⟨g, rfl⟩).symm
          have hact : (⟨B.tau1 (proj P.toRightGSet (P.act p g)), f0.toFun (P.act p g), B.comm1 _⟩ : PullbackCarrier j1) =
              (PullbackRightGSet j1).act ⟨B.tau1 (proj P.toRightGSet p), f0.toFun p, B.comm1 _⟩ g := by
            have pb_ext : ∀ (a b : PullbackCarrier j1), a.base = b.base → a.total = b.total → a = b := by
              intro a b h1 h2; cases a; cases b; subst h1; subst h2; rfl
            exact pb_ext _ _ (congrArg B.tau1 hproj) (f0.map_act p g)
          exact (congrArg (inducedPhi j1).toFun hact).trans ((inducedPhi j1).map_act _ g) }
    f2 :=
      { toFun := fun p => (inducedPhi j12).toFun ⟨B.tau2 (proj P.toRightGSet p), f0.toFun p,
          by rw [hj12_base, B.comm2, B.comm1]; rfl⟩
        map_act := fun p g => by
          have hproj : proj P.toRightGSet (P.act p g) = proj P.toRightGSet p :=
            (Quot.sound ⟨g, rfl⟩).symm
          have hact : (⟨B.tau2 (proj P.toRightGSet (P.act p g)), f0.toFun (P.act p g),
                by rw [hj12_base, B.comm2, B.comm1]; rfl⟩ : PullbackCarrier j12) =
              (PullbackRightGSet j12).act ⟨B.tau2 (proj P.toRightGSet p), f0.toFun p,
                by rw [hj12_base, B.comm2, B.comm1]; rfl⟩ g := by
            have pb_ext : ∀ (a b : PullbackCarrier j12), a.base = b.base → a.total = b.total → a = b := by
              intro a b h1 h2; cases a; cases b; subst h1; subst h2; rfl
            exact pb_ext _ _ (congrArg B.tau2 hproj) (f0.map_act p g)
          exact (congrArg (inducedPhi j12).toFun hact).trans ((inducedPhi j12).map_act _ g) }
    comm1 := fun p => by
      have h := congrArg PullbackCarrier.total (inducedPsi_phi j1 ⟨B.tau1 (proj P.toRightGSet p), f0.toFun p, B.comm1 _⟩)
      exact h
    comm2 := fun p => by
      dsimp only
      let q12 : PullbackCarrier j12 := ⟨B.tau2 (proj P.toRightGSet p), f0.toFun p,
        by rw [hj12_base, B.comm2, B.comm1]; rfl⟩
      have hPsi : (inducedPsi j1).toFun (inducedTransition j2 ((inducedPhi j12).toFun q12)) =
                  ⟨B.tau1 (proj P.toRightGSet p), f0.toFun p, B.comm1 _⟩ := by
        have htot : ∀ x : InducedCarrier (compHom ψ φ) E2.toRightGSet,
            inducedToTotal j1 (inducedTransition j2 x) = inducedToTotal j12 x := fun x => by
          induction x using Quot.ind with | _ q => rfl
        have hbase : ∀ x : InducedCarrier (compHom ψ φ) E2.toRightGSet,
            inducedToBase φ E1.toRightGSet (inducedTransition j2 x) =
              baseMap j2 (inducedToBase (compHom ψ φ) E2.toRightGSet x) := fun x => by
          induction x using Quot.ind with | _ q => rfl
        have h12 := inducedPsi_phi j12 q12
        have hb12 := congrArg PullbackCarrier.base h12
        have ht12 := congrArg PullbackCarrier.total h12
        dsimp only [inducedPsi] at hb12 ht12 ⊢
        have hb : inducedToBase φ E1.toRightGSet (inducedTransition j2 ((inducedPhi j12).toFun q12)) =
            B.tau1 (proj P.toRightGSet p) :=
          (hbase _).trans ((congrArg (baseMap j2) hb12).trans (B.comm2 (proj P.toRightGSet p)))
        have ht : inducedToTotal j1 (inducedTransition j2 ((inducedPhi j12).toFun q12)) =
            f0.toFun p :=
          (htot _).trans ht12
        have pb_ext : ∀ (a b : PullbackCarrier j1), a.base = b.base → a.total = b.total → a = b := by
          intro a b h1 h2; cases a; cases b; subst h1; subst h2; rfl
        exact pb_ext _ _ hb ht
      rw [← inducedPhi_psi j1 (inducedTransition j2 ((inducedPhi j12).toFun q12)), hPsi] }

private lemma frameLift_ext {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : PrincipalBundle G2} {E1 : PrincipalBundle G1} {E0 : PrincipalBundle G0}
    {P : PrincipalBundle G0}
    {j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet}
    {j1 : EquivMap φ E1.toRightGSet E0.toRightGSet}
    {f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet}
    (F1 F2 : FrameLiftTriangle j2 j1 f0)
    (h1 : F1.f1 = F2.f1) (h2 : F1.f2 = F2.f2) : F1 = F2 := by
  cases F1; cases F2; subst h1; subst h2; rfl

private lemma baseLift_ext {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : PrincipalBundle G2} {E1 : PrincipalBundle G1} {E0 : PrincipalBundle G0}
    {P : PrincipalBundle G0}
    {j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet}
    {j1 : EquivMap φ E1.toRightGSet E0.toRightGSet}
    {f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet}
    (B1 B2 : BaseLiftTriangle j2 j1 f0)
    (h1 : B1.tau1 = B2.tau1) (h2 : B1.tau2 = B2.tau2) : B1 = B2 := by
  cases B1; cases B2; subst h1; subst h2; rfl

private lemma baseToFrame_frameToBase {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : PrincipalBundle G2} {E1 : PrincipalBundle G1} {E0 : PrincipalBundle G0}
    {P : PrincipalBundle G0}
    {j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet}
    {j1 : EquivMap φ E1.toRightGSet E0.toRightGSet}
    {f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet}
    (F : FrameLiftTriangle j2 j1 f0) : baseToFrame (frameToBase F) = F := by
  apply frameLift_ext
  · apply equivMap_ext; intro p
    dsimp only [baseToFrame, frameToBase]
    have h : (⟨inducedToBase φ E1.toRightGSet (F.f1.toFun p), f0.toFun p,
          by rw [← F.comm1 p]; exact ((inducedPsi j1).toFun (F.f1.toFun p)).compat⟩ : PullbackCarrier j1) =
        (inducedPsi j1).toFun (F.f1.toFun p) := by
      dsimp only [inducedPsi]; simp only [F.comm1 p]
    exact (congrArg (inducedPhi j1).toFun h).trans (inducedPhi_psi j1 (F.f1.toFun p))
  · apply equivMap_ext; intro p
    dsimp only [baseToFrame, frameToBase]
    let j12 : EquivMap (compHom ψ φ) E2.toRightGSet E0.toRightGSet :=
      { toFun := fun x => j1.toFun (j2.toFun x)
        map_act := fun x g => by rw [j2.map_act, j1.map_act]; rfl }
    have hcomm12 : inducedToTotal j12 (F.f2.toFun p) = f0.toFun p := by
      have htot : ∀ x : InducedCarrier (compHom ψ φ) E2.toRightGSet,
          inducedToTotal j12 x = inducedToTotal j1 (inducedTransition j2 x) := fun x => by
        induction x using Quot.ind with | _ q => rfl
      rw [htot (F.f2.toFun p), F.comm2 p, F.comm1 p]
    have h : (⟨inducedToBase (compHom ψ φ) E2.toRightGSet (F.f2.toFun p), f0.toFun p,
          by rw [← hcomm12]; exact ((inducedPsi j12).toFun (F.f2.toFun p)).compat⟩ : PullbackCarrier j12) =
        (inducedPsi j12).toFun (F.f2.toFun p) := by
      dsimp only [inducedPsi]; simp only [hcomm12]
    exact (congrArg (inducedPhi j12).toFun h).trans (inducedPhi_psi j12 (F.f2.toFun p))

private lemma frameToBase_baseToFrame {G2 G1 G0 : GroupData}
    {ψ : GroupHomData G2 G1} {φ : GroupHomData G1 G0}
    {E2 : PrincipalBundle G2} {E1 : PrincipalBundle G1} {E0 : PrincipalBundle G0}
    {P : PrincipalBundle G0}
    {j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet}
    {j1 : EquivMap φ E1.toRightGSet E0.toRightGSet}
    {f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet}
    (B : BaseLiftTriangle j2 j1 f0) : frameToBase (baseToFrame B) = B := by
  apply baseLift_ext
  · funext m; induction m using Quot.ind with
    | _ p =>
      exact congrArg PullbackCarrier.base (inducedPsi_phi j1 ⟨B.tau1 (proj P.toRightGSet p), f0.toFun p, B.comm1 _⟩)
  · funext m; induction m using Quot.ind with
    | _ p =>
      let j12 : EquivMap (compHom ψ φ) E2.toRightGSet E0.toRightGSet :=
        { toFun := fun x => j1.toFun (j2.toFun x)
          map_act := fun x g => by rw [j2.map_act, j1.map_act]; rfl }
      exact congrArg PullbackCarrier.base (inducedPsi_phi j12 ⟨B.tau2 (proj P.toRightGSet p), f0.toFun p, _⟩)

/-! ### Part 3: Bijection Between `FrameHomotopyTriangle` and `BaseHomotopyTriangle` -/

private lemma part3 {G2 G1 G0 : GroupData}
    (ψ : GroupHomData G2 G1) (φ : GroupHomData G1 G0)
    (E2 : PrincipalBundle G2) (E1 : PrincipalBundle G1) (E0 : PrincipalBundle G0)
    (P : PrincipalBundle G0) (I : IntervalData)
    (j2 : EquivMap ψ E2.toRightGSet E1.toRightGSet)
    (j1 : EquivMap φ E1.toRightGSet E0.toRightGSet)
    (H0 : I.Carrier → EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
    (F0 : FrameLiftTriangle j2 j1 (H0 I.i0))
    (F1 : FrameLiftTriangle j2 j1 (H0 I.i1))
    (B0 : BaseLiftTriangle j2 j1 (H0 I.i0))
    (B1 : BaseLiftTriangle j2 j1 (H0 I.i1))
    (h01 : ∀ p, B0.tau1 (proj P.toRightGSet p) = inducedToBase φ E1.toRightGSet (F0.f1.toFun p))
    (h02 : ∀ p, B0.tau2 (proj P.toRightGSet p) = inducedToBase (compHom ψ φ) E2.toRightGSet (F0.f2.toFun p))
    (h11 : ∀ p, B1.tau1 (proj P.toRightGSet p) = inducedToBase φ E1.toRightGSet (F1.f1.toFun p))
    (h12 : ∀ p, B1.tau2 (proj P.toRightGSet p) = inducedToBase (compHom ψ φ) E2.toRightGSet (F1.f2.toFun p)) :
    ∃ (toBaseH : FrameHomotopyTriangle I j2 j1 H0 F0 F1 → BaseHomotopyTriangle I j2 j1 H0 B0 B1)
      (toFrameH : BaseHomotopyTriangle I j2 j1 H0 B0 B1 → FrameHomotopyTriangle I j2 j1 H0 F0 F1),
      (∀ F, toFrameH (toBaseH F) = F) ∧
      (∀ B, toBaseH (toFrameH B) = B) ∧
      (∀ F p t, (toBaseH F).H1 (proj P.toRightGSet p) t =
        inducedToBase φ E1.toRightGSet ((F.L1 t).toFun p)) ∧
      (∀ F p t, (toBaseH F).H2 (proj P.toRightGSet p) t =
        inducedToBase (compHom ψ φ) E2.toRightGSet ((F.L2 t).toFun p)) := by
  have hB0 : B0 = frameToBase F0 := baseLift_ext B0 (frameToBase F0)
    (funext fun m => Quot.inductionOn m h01) (funext fun m => Quot.inductionOn m h02)
  have hB1 : B1 = frameToBase F1 := baseLift_ext B1 (frameToBase F1)
    (funext fun m => Quot.inductionOn m h11) (funext fun m => Quot.inductionOn m h12)
  have hF0 : baseToFrame B0 = F0 := by rw [hB0, baseToFrame_frameToBase]
  have hF1 : baseToFrame B1 = F1 := by rw [hB1, baseToFrame_frameToBase]
  let sliceF (F : FrameHomotopyTriangle I j2 j1 H0 F0 F1) (t : I.Carrier) : FrameLiftTriangle j2 j1 (H0 t) :=
    { f1 := F.L1 t, f2 := F.L2 t, comm1 := F.comm1 t, comm2 := F.comm2 t }
  let sliceB (B : BaseHomotopyTriangle I j2 j1 H0 B0 B1) (t : I.Carrier) : BaseLiftTriangle j2 j1 (H0 t) :=
    { tau1 := fun m => B.H1 m t, tau2 := fun m => B.H2 m t,
      comm1 := fun m => B.comm1 m t, comm2 := fun m => B.comm2 m t }
  let toBaseH : FrameHomotopyTriangle I j2 j1 H0 F0 F1 → BaseHomotopyTriangle I j2 j1 H0 B0 B1 := fun F =>
    { H1 := fun m t => (frameToBase (sliceF F t)).tau1 m
      H2 := fun m t => (frameToBase (sliceF F t)).tau2 m
      comm1 := fun m t => (frameToBase (sliceF F t)).comm1 m
      comm2 := fun m t => (frameToBase (sliceF F t)).comm2 m
      end1_i0 := fun m => by
        have hs : sliceF F I.i0 = F0 := frameLift_ext _ _ F.end1_i0 F.end2_i0
        rw [hs, hB0]
      end1_i1 := fun m => by
        have hs : sliceF F I.i1 = F1 := frameLift_ext _ _ F.end1_i1 F.end2_i1
        rw [hs, hB1]
      end2_i0 := fun m => by
        have hs : sliceF F I.i0 = F0 := frameLift_ext _ _ F.end1_i0 F.end2_i0
        rw [hs, hB0]
      end2_i1 := fun m => by
        have hs : sliceF F I.i1 = F1 := frameLift_ext _ _ F.end1_i1 F.end2_i1
        rw [hs, hB1] }
  let toFrameH : BaseHomotopyTriangle I j2 j1 H0 B0 B1 → FrameHomotopyTriangle I j2 j1 H0 F0 F1 := fun B =>
    { L1 := fun t => (baseToFrame (sliceB B t)).f1
      L2 := fun t => (baseToFrame (sliceB B t)).f2
      comm1 := fun t p => (baseToFrame (sliceB B t)).comm1 p
      comm2 := fun t p => (baseToFrame (sliceB B t)).comm2 p
      end1_i0 := by
        have hs : sliceB B I.i0 = B0 := baseLift_ext _ _ (funext B.end1_i0) (funext B.end2_i0)
        rw [hs, hF0]
      end1_i1 := by
        have hs : sliceB B I.i1 = B1 := baseLift_ext _ _ (funext B.end1_i1) (funext B.end2_i1)
        rw [hs, hF1]
      end2_i0 := by
        have hs : sliceB B I.i0 = B0 := baseLift_ext _ _ (funext B.end1_i0) (funext B.end2_i0)
        rw [hs, hF0]
      end2_i1 := by
        have hs : sliceB B I.i1 = B1 := baseLift_ext _ _ (funext B.end1_i1) (funext B.end2_i1)
        rw [hs, hF1] }
  refine ⟨toBaseH, toFrameH, ?_, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · intro F
    have hL1 : (toFrameH (toBaseH F)).L1 = F.L1 := funext fun t => by
      change (baseToFrame (frameToBase (sliceF F t))).f1 = (sliceF F t).f1
      rw [baseToFrame_frameToBase]
    have hL2 : (toFrameH (toBaseH F)).L2 = F.L2 := funext fun t => by
      change (baseToFrame (frameToBase (sliceF F t))).f2 = (sliceF F t).f2
      rw [baseToFrame_frameToBase]
    have extF : ∀ (X Y : FrameHomotopyTriangle I j2 j1 H0 F0 F1), X.L1 = Y.L1 → X.L2 = Y.L2 → X = Y := by
      intro X Y h1 h2; cases X; cases Y; subst h1; subst h2; rfl
    exact extF _ _ hL1 hL2
  · intro B
    have hH1 : (toBaseH (toFrameH B)).H1 = B.H1 := funext fun m => funext fun t => by
      change (frameToBase (baseToFrame (sliceB B t))).tau1 m = (sliceB B t).tau1 m
      rw [frameToBase_baseToFrame]
    have hH2 : (toBaseH (toFrameH B)).H2 = B.H2 := funext fun m => funext fun t => by
      change (frameToBase (baseToFrame (sliceB B t))).tau2 m = (sliceB B t).tau2 m
      rw [frameToBase_baseToFrame]
    have extB : ∀ (X Y : BaseHomotopyTriangle I j2 j1 H0 B0 B1), X.H1 = Y.H1 → X.H2 = Y.H2 → X = Y := by
      intro X Y h1 h2; cases X; cases Y; subst h1; subst h2; rfl
    exact extB _ _ hH1 hH2

/-! ### Part 4: `O(1) = ℤ/2ℤ` Separation (Necessity of `G_0`-Equivariance) -/

private def trivGroup : GroupData where
  Carrier := Unit
  mul _ _ := ()
  one := ()
  inv _ := ()
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul _ := rfl
  mul_inv _ := rfl

private def z2Group : GroupData where
  Carrier := Bool
  mul := xor
  one := false
  inv b := b
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul a := by cases a <;> rfl
  mul_inv a := by cases a <;> rfl

private def trivToZ2 : GroupHomData trivGroup z2Group where
  toFun _ := false
  map_mul _ _ := rfl
  map_one := rfl

private def e1Bundle : PrincipalBundle trivGroup where
  Carrier := Bool
  act b _ := b
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_free _ _ _ _ := rfl
  trans _ _ _ := ()
  act_trans x y h := by
    rcases (quot_eq_iff_rel (orbitRel_equiv { Carrier := Bool, act := fun b _ => b, act_one := fun _ => rfl, act_mul := fun _ _ _ => rfl })).mp h with ⟨_, hg⟩
    exact hg

private def z2Bundle : PrincipalBundle z2Group where
  Carrier := Bool
  act := xor
  act_one a := by cases a <;> rfl
  act_mul a b c := by cases a <;> cases b <;> cases c <;> rfl
  act_free x g h hEq := by cases x <;> cases g <;> cases h <;> first | rfl | exact absurd hEq (by decide)
  trans x y _ := xor x y
  act_trans x y _ := by cases x <;> cases y <;> rfl

private lemma part4 :
    ∃ (G1 G0 : GroupData) (φ : GroupHomData G1 G0)
      (E1 : PrincipalBundle G1) (E0 : PrincipalBundle G0) (P : PrincipalBundle G0)
      (j1 : EquivMap φ E1.toRightGSet E0.toRightGSet)
      (f0 : EquivMap (idHom G0) P.toRightGSet E0.toRightGSet)
      (f1_raw : P.Carrier → InducedCarrier φ E1.toRightGSet),
      (∃ g : G0.Carrier, g ≠ G0.one) ∧
      (∀ p, inducedToTotal j1 (f1_raw p) = f0.toFun p) ∧
      ¬ (∃ τ1 : BaseSpace P.toRightGSet → BaseSpace E1.toRightGSet,
          ∀ p, τ1 (proj P.toRightGSet p) = inducedToBase φ E1.toRightGSet (f1_raw p)) := by
  let j1 : EquivMap trivToZ2 e1Bundle.toRightGSet z2Bundle.toRightGSet :=
    { toFun := fun b => b, map_act := fun b _ => by cases b <;> rfl }
  let f0 : EquivMap (idHom z2Group) z2Bundle.toRightGSet z2Bundle.toRightGSet :=
    { toFun := fun b => b, map_act := fun _ _ => rfl }
  let f1_raw : z2Bundle.Carrier → InducedCarrier trivToZ2 e1Bundle.toRightGSet :=
    fun b => Quot.mk (BalancedRel trivToZ2 e1Bundle.toRightGSet) (b, false)
  refine ⟨trivGroup, z2Group, trivToZ2, e1Bundle, z2Bundle, z2Bundle, j1, f0, f1_raw,
    ⟨true, fun h => Bool.noConfusion h⟩, fun b => by cases b <;> rfl, ?_⟩
  rintro ⟨τ1, hτ⟩
  have hp : proj z2Bundle.toRightGSet false = proj z2Bundle.toRightGSet true :=
    Quot.sound ⟨true, rfl⟩
  have h1 : proj e1Bundle.toRightGSet false = proj e1Bundle.toRightGSet true := by
    calc proj e1Bundle.toRightGSet false
        = τ1 (proj z2Bundle.toRightGSet false) := (hτ false).symm
      _ = τ1 (proj z2Bundle.toRightGSet true) := congrArg τ1 hp
      _ = proj e1Bundle.toRightGSet true := hτ true
  rcases (quot_eq_iff_rel (orbitRel_equiv e1Bundle.toRightGSet)).mp h1 with ⟨_, hg⟩
  exact Bool.noConfusion hg

end OMA.S_mo_485264

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_485264.main :=
  ⟨fun _ _ φ E_H _ j =>
    ⟨OMA.S_mo_485264.inducedAct_free φ E_H,
     OMA.S_mo_485264.inducedPsi j, OMA.S_mo_485264.inducedPhi j,
     OMA.S_mo_485264.inducedPhi_psi j, OMA.S_mo_485264.inducedPsi_phi j,
     fun _ => rfl, fun _ => rfl⟩,
   fun _ _ _ _ _ _ _ _ _ _ _ _ =>
    ⟨OMA.S_mo_485264.frameToBase, OMA.S_mo_485264.baseToFrame,
     OMA.S_mo_485264.baseToFrame_frameToBase, OMA.S_mo_485264.frameToBase_baseToFrame,
     fun _ _ => rfl, fun _ _ => rfl⟩,
   fun _ _ _ ψ φ E2 E1 E0 P I j2 j1 H0 F0 F1 B0 B1 h01 h02 h11 h12 =>
    OMA.S_mo_485264.part3 ψ φ E2 E1 E0 P I j2 j1 H0 F0 F1 B0 B1 h01 h02 h11 h12,
   OMA.S_mo_485264.part4⟩
