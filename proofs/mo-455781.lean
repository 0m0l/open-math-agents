import OMAStatements.S_mo_455781

open OMA.S_mo_455781

/-! ### Section 1: Basic `QVec` and `QLinMap` helpers -/

private lemma qvec_add_zero (V : QVec) (x : V.Carrier) : V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private lemma qvec_neg_add (V : QVec) (x : V.Carrier) : V.add (V.neg x) x = V.zero := by
  rw [V.add_comm, V.add_neg]

private lemma qvec_zero_smul (V : QVec) (x : V.Carrier) : V.smul 0 x = V.zero := by
  have h1 : V.add (V.smul 0 x) (V.smul 0 x) = V.smul 0 x := by
    rw [← V.add_smul]; exact congrArg (fun c => V.smul c x) (Rat.add_zero 0)
  have h2 := congrArg (fun t => V.add t (V.neg (V.smul 0 x))) h1
  rw [V.add_assoc, V.add_neg, qvec_add_zero] at h2
  exact h2

private lemma qvec_smul_zero (V : QVec) (c : Rat) : V.smul c V.zero = V.zero := by
  have h1 : V.add (V.smul c V.zero) (V.smul c V.zero) = V.smul c V.zero := by
    rw [← V.smul_add, V.zero_add]
  have h2 := congrArg (fun t => V.add t (V.neg (V.smul c V.zero))) h1
  rw [V.add_assoc, V.add_neg, qvec_add_zero] at h2
  exact h2

private lemma qvec_smul_eq_zero_imp (V : QVec) {c : Rat} {x : V.Carrier}
    (hc : c ≠ 0) (h : V.smul c x = V.zero) : x = V.zero := by
  have h1 := congrArg (V.smul c⁻¹) h
  rw [← V.mul_smul, Rat.inv_mul_cancel c hc, V.one_smul, qvec_smul_zero] at h1
  exact h1

private lemma qvec_sub_eq_zero (V : QVec) {x y : V.Carrier}
    (h : V.add x (V.neg y) = V.zero) : x = y := by
  have h1 := congrArg (fun t => V.add t y) h
  rw [V.add_assoc, qvec_neg_add, qvec_add_zero, V.zero_add] at h1
  exact h1

private lemma qlin_map_zero {V W : QVec} (f : QLinMap V W) : f.toFun V.zero = W.zero := by
  have h1 : W.add (f.toFun V.zero) (f.toFun V.zero) = f.toFun V.zero := by
    rw [← f.map_add, V.zero_add]
  have h2 := congrArg (fun t => W.add t (W.neg (f.toFun V.zero))) h1
  rw [W.add_assoc, W.add_neg, qvec_add_zero] at h2
  exact h2

private lemma qlin_ext {V W : QVec} {f g : QLinMap V W} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  simp only [QLinMap.mk.injEq]
  exact funext h

private lemma polyModHom_ext {M : ModPoly} {f g : PolyModHom M}
    (h : ∀ p, f.lin.toFun p = g.lin.toFun p) : f = g := by
  cases f; cases g
  simp only [PolyModHom.mk.injEq]
  exact qlin_ext h

private lemma polyQ_ext {p q : PolyQ} (h : ∀ k, p.coeff k = q.coeff k) : p = q := by
  cases p; cases q
  simp only [PolyQ.mk.injEq]
  exact funext h

private lemma qLinearFunctor_ext {A B : QLinearCat} {F G : QLinearFunctor A B}
    (hobj : F.obj = G.obj)
    (hmap : ∀ (x y : A.Obj) (f : (A.Hom x y).Carrier),
      F.map f = hobj ▸ G.map f) : F = G := by
  cases F; cases G
  dsimp only at hobj
  subst hobj
  congr
  funext x y f
  exact hmap x y f

/-! ### Section 2: Part 1 — 1-Categorical Colimit in `Q`-Linear Categories -/

private lemma part1 (C : QLinearCat)
    (F0 : QLinearFunctor (spanDiagram .i0) C)
    (F1 : QLinearFunctor (spanDiagram .i1) C)
    (F2 : QLinearFunctor (spanDiagram .i2) C)
    (h1 : F1.comp (spanTransition .i0 .i1 trivial) = F0)
    (h2 : F2.comp (spanTransition .i0 .i2 trivial) = F0) :
    ∃ H : QLinearFunctor catRat C,
      H.comp (QLinearFunctor.id catRat) = F1 ∧
      H.comp (QLinearFunctor.id catRat) = F2 ∧
      H.comp evalZeroFunctor = F0 ∧
      ∀ H' : QLinearFunctor catRat C,
        H'.comp (QLinearFunctor.id catRat) = F1 → H' = H := by
  have hcomp_id : ∀ (G : QLinearFunctor catRat C), G.comp (QLinearFunctor.id catRat) = G := by
    intro G
    cases G; rfl
  have h12 : F1 = F2 := by
    have h12_comp : F1.comp evalZeroFunctor = F2.comp evalZeroFunctor := h1.trans h2.symm
    have hobj : F1.obj = F2.obj := by
      funext u
      cases u
      exact congrFun (congrArg QLinearFunctor.obj h12_comp) ()
    refine qLinearFunctor_ext hobj fun x y q => ?_
    cases x; cases y
    have hq : (PolyQ.const q).evalZero = q := rfl
    have hmap_eq : ∀ (F G : QLinearFunctor catRat C) (heq : F.comp evalZeroFunctor = G.comp evalZeroFunctor),
        ∀ (ho : F.obj = G.obj), F.map q = ho ▸ G.map q := by
      intro F G heq ho
      cases F; cases G
      dsimp only at ho
      subst ho
      exact congrFun (congrFun (congrFun (eq_of_heq (QLinearFunctor.mk.inj heq).2) ()) ()) (PolyQ.const q)
    exact hmap_eq F1 F2 h12_comp hobj
  refine ⟨F1, hcomp_id F1, (hcomp_id F1).trans h12, h1, fun H' hH' => ?_⟩
  rw [hcomp_id H'] at hH'
  exact hH'

/-! ### Section 3: Part 2 — 1-Categorical Module Limit Equivalence -/

private lemma part2 :
    (∀ (V W : QVec), IsBijective (@modLimitDiagHom V W)) ∧
    (∀ X : ModLimitObj,
      ∃ (V : QVec) (α : ModLimitHom (modLimitDiagObj V) X)
        (β : ModLimitHom X (modLimitDiagObj V)),
        (∀ x, β.f1.toFun (α.f1.toFun x) = x) ∧
        (∀ x, β.f2.toFun (α.f2.toFun x) = x) ∧
        (∀ y, α.f1.toFun (β.f1.toFun y) = y) ∧
        (∀ y, α.f2.toFun (β.f2.toFun y) = y)) := by
  constructor
  · intro V W
    constructor
    · intro f g h
      exact congrArg ModLimitHom.f1 h
    · intro h
      refine ⟨h.f1, ?_⟩
      cases h with
      | mk f1 f2 comm =>
        have hf : f1 = f2 := qlin_ext comm
        subst hf; rfl
  · intro X
    refine ⟨X.M1,
      { f1 := QLinMap.id X.M1, f2 := X.iso.toMap, comm := fun _ => rfl },
      { f1 := QLinMap.id X.M1, f2 := X.iso.invMap, comm := fun x => (X.iso.left_inv x).symm },
      fun _ => rfl,
      fun x => X.iso.left_inv x,
      fun _ => rfl,
      fun y => X.iso.right_inv y⟩

/-! ### Section 4: Part 3 — Koszul Resolution and `rHomPolyQ` -/

private def polyShift (p : PolyQ) : PolyQ where
  coeff := fun k => p.coeff (k + 1)
  supportBound := by
    rcases p.supportBound with ⟨N, hN⟩
    exact ⟨N, fun k hk => hN (k + 1) (by omega)⟩

private lemma polyQ_decomp (p : PolyQ) :
    p = PolyQ.add (PolyQ.const p.evalZero) (PolyQ.mulX (polyShift p)) := by
  apply polyQ_ext
  intro k
  cases k with
  | zero =>
    show p.coeff 0 = p.coeff 0 + 0
    exact (Rat.add_zero _).symm
  | succ k =>
    show p.coeff (k + 1) = 0 + p.coeff (k + 1)
    exact (Rat.zero_add _).symm

private lemma polyQ_mulX_inj {p q : PolyQ} (h : PolyQ.mulX p = PolyQ.mulX q) : p = q := by
  apply polyQ_ext
  intro k
  exact congrFun (congrArg PolyQ.coeff h) (k + 1)

private lemma polyModHom_resMod_zero (f : PolyModHom (resMod qVecZero)) :
    f = (qVecPolyModHom (resMod qVecZero)).zero :=
  polyModHom_ext fun _ => rfl

private lemma polyModHom_resMod_rat_eq (f : PolyModHom (resMod qVecRat)) (p : PolyQ) :
    f.lin.toFun p = Rat.mul (f.lin.toFun (PolyQ.const 1)) p.evalZero := by
  have hd := polyQ_decomp p
  let fp : Rat := f.lin.toFun p
  let fc : Rat := f.lin.toFun (PolyQ.const p.evalZero)
  let fx : Rat := f.lin.toFun (PolyQ.mulX (polyShift p))
  let f1 : Rat := f.lin.toFun (PolyQ.const 1)
  have h1 : fp = fc + fx :=
    (congrArg f.lin.toFun hd).trans (f.lin.map_add _ _)
  have h2 : fx = 0 := f.comm_X (polyShift p)
  have h3 : PolyQ.const p.evalZero = PolyQ.smul p.evalZero (PolyQ.const 1) := by
    apply polyQ_ext; intro k; cases k with
    | zero => exact (Rat.mul_one _).symm
    | succ k => exact (Rat.mul_zero _).symm
  have h4 : fc = p.evalZero * f1 := by
    change f.lin.toFun (PolyQ.const p.evalZero) = p.evalZero * f1
    rw [h3]; exact f.lin.map_smul p.evalZero (PolyQ.const 1)
  change fp = f1 * p.evalZero
  rw [h1, h2, h4, Rat.add_zero, Rat.mul_comm]

private lemma cohom_zero_of_subsingleton (X : CochainQ) (n : Int)
    (hsub : ∀ a b : (X.obj n).Carrier, a = b) (x : Cohom X n) :
    x = (cohomQVec X n).zero := by
  refine Quot.inductionOn x fun a => ?_
  show Quot.mk _ a = Quot.mk _ (cocycleZero X n)
  congr 1
  exact Subtype.ext (hsub a.1 (cocycleZero X n).1)

private def cohom_zero_diff_iso (X : CochainQ) (n : Int)
    (hd : ∀ w, (X.d (n - 1)).toFun w = (X.obj (n - 1 + 1)).zero)
    (hdn : ∀ x, (X.d n).toFun x = (X.obj (n + 1)).zero) :
    QLinIso (cohomQVec X n) (X.obj n) where
  toMap :=
    { toFun := Quot.lift (fun a => a.1) (by
        intro a b ⟨w, hw⟩
        rw [hd w] at hw
        have htz : (Int.sub_add_cancel n 1).symm ▸ (X.obj n).zero = (X.obj (n - 1 + 1)).zero := by
          have : ∀ (m : Int) (hm : m = n), hm.symm ▸ (X.obj n).zero = (X.obj m).zero := by
            intro m hm; cases hm; rfl
          exact this (n - 1 + 1) (Int.sub_add_cancel n 1)
        rw [← htz] at hw
        have heq : (X.obj n).add a.1 ((X.obj n).neg b.1) = (X.obj n).zero := by
          have : ∀ (m : Int) (hm : m = n) (u v : (X.obj n).Carrier),
              (hm.symm ▸ u : (X.obj m).Carrier) = hm.symm ▸ v → u = v := by
            intro m hm u v h; cases hm; exact h
          exact (this (n - 1 + 1) (Int.sub_add_cancel n 1) _ _ hw).symm
        exact qvec_sub_eq_zero (X.obj n) heq)
      map_add := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b => rfl
      map_smul := fun c x => Quot.inductionOn x fun a => rfl }
  invMap :=
    { toFun := fun x => Quot.mk (CoboundaryRel X n) ⟨x, hdn x⟩
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  left_inv := fun x => Quot.inductionOn x fun ⟨a, ha⟩ => rfl
  right_inv := fun _ => rfl

private lemma part3 :
    IsQiso koszulAug ∧
    Nonempty (QLinIso (cohomQVec rHomPolyQ 0) qVecRat) ∧
    Nonempty (QLinIso (cohomQVec rHomPolyQ 1) qVecRat) ∧
    (∀ n : Int, n ≠ 0 → n ≠ 1 → ∀ x : Cohom rHomPolyQ n, x = (cohomQVec rHomPolyQ n).zero) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- IsQiso koszulAug
    intro n
    by_cases h0 : n = 0
    · subst h0
      constructor
      · intro x y hxy
        refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_)) hxy
        intro hab
        -- Extract a.1.evalZero = b.1.evalZero via Quot.lift on unitCochain 0
        have heval : a.1.evalZero = b.1.evalZero := by
          let isoU := cohom_zero_diff_iso unitCochain 0 (fun _ => rfl) (fun _ => rfl)
          exact congrArg isoU.toMap.toFun hab
        apply Quot.sound
        let diff := PolyQ.add a.1 (PolyQ.neg b.1)
        refine ⟨polyShift diff, ?_⟩
        show PolyQ.mulX (polyShift diff) = diff
        have hd0 : diff.evalZero = 0 := by
          show a.1.evalZero + (-b.1.evalZero) = 0
          rw [heval]; exact Rat.add_neg_cancel _
        have hdecomp := polyQ_decomp diff
        rw [hd0] at hdecomp
        have hconst0 : PolyQ.const 0 = PolyQ.zero := by
          apply polyQ_ext; intro k; cases k <;> rfl
        rw [hconst0] at hdecomp
        have hza : PolyQ.add PolyQ.zero (PolyQ.mulX (polyShift diff)) = PolyQ.mulX (polyShift diff) :=
          qVecPoly.zero_add _
        rw [hza] at hdecomp
        exact hdecomp.symm
      · intro y
        refine Quot.inductionOn y fun ⟨q, _⟩ => ?_
        refine ⟨Quot.mk (CoboundaryRel koszulBase 0) ⟨PolyQ.const q, rfl⟩, rfl⟩
    · by_cases hm1 : n = -1
      · subst hm1
        have hk : ∀ x : Cohom koszulBase (-1), x = (cohomQVec koszulBase (-1)).zero := by
          intro x
          refine Quot.inductionOn x fun ⟨p, hp⟩ => ?_
          show Quot.mk _ ⟨p, hp⟩ = Quot.mk _ (cocycleZero koszulBase (-1))
          congr 1; apply Subtype.ext
          have h0p : PolyQ.mulX PolyQ.zero = PolyQ.zero := by
            apply polyQ_ext; intro k; cases k <;> rfl
          exact polyQ_mulX_inj (hp.trans h0p.symm)
        have hu : ∀ y : Cohom unitCochain (-1), y = (cohomQVec unitCochain (-1)).zero :=
          cohom_zero_of_subsingleton unitCochain (-1) (fun _ _ => rfl)
        exact ⟨fun x y _ => (hk x).trans (hk y).symm,
               fun y => ⟨(cohomQVec koszulBase (-1)).zero, (hu _).trans (hu y).symm⟩⟩
      · have hk : ∀ x : Cohom koszulBase n, x = (cohomQVec koszulBase n).zero := by
          apply cohom_zero_of_subsingleton
          intro a b
          have hne : ¬ (n = -1 ∨ n = 0) := by omega
          have hobj : koszulBase.obj n = qVecZero := by
            dsimp only [koszulBase]; rw [if_neg hne]
          have : ∀ (V : QVec) (hV : V = qVecZero) (a b : V.Carrier), a = b := by
            intro V hV a b; subst hV; rfl
          exact this (koszulBase.obj n) hobj a b
        have hu : ∀ y : Cohom unitCochain n, y = (cohomQVec unitCochain n).zero := by
          apply cohom_zero_of_subsingleton
          intro a b
          have hobj : unitCochain.obj n = qVecZero := by
            dsimp only [unitCochain]; rw [if_neg h0]
          have : ∀ (V : QVec) (hV : V = qVecZero) (a b : V.Carrier), a = b := by
            intro V hV a b; subst hV; rfl
          exact this (unitCochain.obj n) hobj a b
        exact ⟨fun x y _ => (hk x).trans (hk y).symm,
               fun y => ⟨(cohomQVec koszulBase n).zero, (hu _).trans (hu y).symm⟩⟩
  · -- H^0(rHomPolyQ) ≅ Q
    let iso0 := cohom_zero_diff_iso rHomPolyQ 0 (fun _ => rfl) (fun _ => rfl)
    let mk0 : Rat → (rHomPolyQ.obj 0).Carrier := fun q =>
      ({ lin := { toFun := fun (p : PolyQ) => q * p.evalZero
                  map_add := fun p1 p2 => Rat.mul_add q p1.evalZero p2.evalZero
                  map_smul := fun c p => by
                    show q * (c * p.evalZero) = c * (q * p.evalZero)
                    rw [← Rat.mul_assoc, Rat.mul_comm q c, Rat.mul_assoc] }
         comm_X := fun _ => Rat.mul_zero q },
       (qVecPolyModHom (resMod (unitCochain.obj (0 - 1)))).zero)
    refine ⟨{
      toMap :=
        { toFun := fun x => (iso0.toMap.toFun x).1.lin.toFun (PolyQ.const 1)
          map_add := fun x y => by rw [iso0.toMap.map_add]; rfl
          map_smul := fun c x => by rw [iso0.toMap.map_smul]; rfl }
      invMap :=
        { toFun := fun q => iso0.invMap.toFun (mk0 q)
          map_add := fun q1 q2 => by
            refine (congrArg iso0.invMap.toFun ?_).trans (iso0.invMap.map_add (mk0 q1) (mk0 q2))
            apply Prod.ext
            · apply polyModHom_ext; intro p; exact Rat.add_mul q1 q2 p.evalZero
            · exact polyModHom_ext fun _ => rfl
          map_smul := fun c q => by
            refine (congrArg iso0.invMap.toFun ?_).trans (iso0.invMap.map_smul c (mk0 q))
            apply Prod.ext
            · apply polyModHom_ext; intro p; exact Rat.mul_assoc c q p.evalZero
            · exact polyModHom_ext fun _ => rfl }
      left_inv := fun x => by
        let qx : Rat := (iso0.toMap.toFun x).1.lin.toFun (PolyQ.const 1)
        have h1 : mk0 qx = iso0.toMap.toFun x := by
          apply Prod.ext
          · apply polyModHom_ext; intro p
            exact (polyModHom_resMod_rat_eq (iso0.toMap.toFun x).1 p).symm
          · exact (polyModHom_resMod_zero (iso0.toMap.toFun x).2).symm
        exact (congrArg iso0.invMap.toFun h1).trans (iso0.left_inv x)
      right_inv := fun q => by
        change (iso0.toMap.toFun (iso0.invMap.toFun (mk0 q))).1.lin.toFun (PolyQ.const 1) = q
        rw [iso0.right_inv (mk0 q)]
        exact Rat.mul_one q }⟩
  · -- H^1(rHomPolyQ) ≅ Q
    let iso1 := cohom_zero_diff_iso rHomPolyQ 1 (fun _ => rfl) (fun _ => rfl)
    let mk1 : Rat → (rHomPolyQ.obj 1).Carrier := fun q =>
      ((qVecPolyModHom (resMod (unitCochain.obj 1))).zero,
       { lin := { toFun := fun (p : PolyQ) => q * p.evalZero
                  map_add := fun p1 p2 => Rat.mul_add q p1.evalZero p2.evalZero
                  map_smul := fun c p => by
                    show q * (c * p.evalZero) = c * (q * p.evalZero)
                    rw [← Rat.mul_assoc, Rat.mul_comm q c, Rat.mul_assoc] }
         comm_X := fun _ => Rat.mul_zero q })
    refine ⟨{
      toMap :=
        { toFun := fun x => (iso1.toMap.toFun x).2.lin.toFun (PolyQ.const 1)
          map_add := fun x y => by rw [iso1.toMap.map_add]; rfl
          map_smul := fun c x => by rw [iso1.toMap.map_smul]; rfl }
      invMap :=
        { toFun := fun q => iso1.invMap.toFun (mk1 q)
          map_add := fun q1 q2 => by
            refine (congrArg iso1.invMap.toFun ?_).trans (iso1.invMap.map_add (mk1 q1) (mk1 q2))
            apply Prod.ext
            · exact polyModHom_ext fun _ => rfl
            · apply polyModHom_ext; intro p; exact Rat.add_mul q1 q2 p.evalZero
          map_smul := fun c q => by
            refine (congrArg iso1.invMap.toFun ?_).trans (iso1.invMap.map_smul c (mk1 q))
            apply Prod.ext
            · exact polyModHom_ext fun _ => rfl
            · apply polyModHom_ext; intro p; exact Rat.mul_assoc c q p.evalZero }
      left_inv := fun x => by
        let qx : Rat := (iso1.toMap.toFun x).2.lin.toFun (PolyQ.const 1)
        have h1 : mk1 qx = iso1.toMap.toFun x := by
          apply Prod.ext
          · exact (polyModHom_resMod_zero (iso1.toMap.toFun x).1).symm
          · apply polyModHom_ext; intro p
            exact (polyModHom_resMod_rat_eq (iso1.toMap.toFun x).2 p).symm
        exact (congrArg iso1.invMap.toFun h1).trans (iso1.left_inv x)
      right_inv := fun q => by
        change (iso1.toMap.toFun (iso1.invMap.toFun (mk1 q))).2.lin.toFun (PolyQ.const 1) = q
        rw [iso1.right_inv (mk1 q)]
        exact Rat.mul_one q }⟩
  · -- H^n(rHomPolyQ) = 0 for n ≠ 0, 1
    intro n h0 h1 x
    apply cohom_zero_of_subsingleton
    intro a b
    have hobj1 : unitCochain.obj n = qVecZero := by dsimp only [unitCochain]; rw [if_neg h0]
    have hobj2 : unitCochain.obj (n - 1) = qVecZero := by
      dsimp only [unitCochain]; rw [if_neg (by omega : n - 1 ≠ 0)]
    have hsub : ∀ (V : QVec) (hV : V = qVecZero) (u v : PolyModHom (resMod V)), u = v := by
      intro V hV u v; subst hV; exact (polyModHom_resMod_zero u).trans (polyModHom_resMod_zero v).symm
    exact Prod.ext (hsub _ hobj1 a.1 b.1) (hsub _ hobj2 a.2 b.2)

/-! ### Section 5: Part 4 — Homotopy Pullback `holimRHom` and `¬ IsQiso comparisonMap` -/

private lemma part4 :
    (holimIdClass ≠ (cohomQVec holimRHom 0).zero ∧
      ∀ x : Cohom holimRHom 0, ∃ c : Rat, x = (cohomQVec holimRHom 0).smul c holimIdClass) ∧
    (∀ x : Cohom holimRHom 1, x = (cohomQVec holimRHom 1).zero) ∧
    (holimExt2Class ≠ (cohomQVec holimRHom 2).zero ∧
      ∀ x : Cohom holimRHom 2, ∃ c : Rat, x = (cohomQVec holimRHom 2).smul c holimExt2Class) ∧
    (∀ n : Int, n ≠ 0 → n ≠ 2 → ∀ x : Cohom holimRHom n, x = (cohomQVec holimRHom n).zero) ∧
    ¬ IsQiso comparisonMap := by
  -- H^0(holimRHom)
  have hH0 : holimIdClass ≠ (cohomQVec holimRHom 0).zero ∧
      ∀ x : Cohom holimRHom 0, ∃ c : Rat, x = (cohomQVec holimRHom 0).smul c holimIdClass := by
    have hd_m1 : ∀ w, (holimRHom.d (-1)).toFun w = (holimRHom.obj (-1 + 1)).zero := by
      intro w
      apply Prod.ext
      · rfl
      · apply Prod.ext <;> exact polyModHom_ext fun _ => rfl
    let eval0 : Cohom holimRHom 0 → Rat :=
      Quot.lift (fun a => a.1.1.1) (by
        intro a b ⟨w, hw⟩
        have hw' : (holimRHom.obj 0).add a.1 ((holimRHom.obj 0).neg b.1) = (holimRHom.obj 0).zero :=
          ((hd_m1 w).symm.trans hw).symm
        exact congrArg (fun t => t.1.1) (qvec_sub_eq_zero (holimRHom.obj 0) hw'))
    constructor
    · intro h
      have h10 : (1 : Rat) = 0 := congrArg eval0 h
      exact (by decide : (1 : Rat) ≠ 0) h10
    · intro x
      refine Quot.inductionOn x fun ⟨⟨⟨q1, q2⟩, ⟨f0, f1⟩⟩, hcoc⟩ => ?_
      let r1 : Rat := q1
      let r2 : Rat := q2
      have hqeq : r1 = r2 := by
        have hdiff : ((r1 - r2) * (PolyQ.const 1).evalZero) + (-0) = 0 :=
          congrArg (fun t => t.2.1.lin.toFun (PolyQ.const 1)) hcoc
        have h1 : (PolyQ.const 1).evalZero = 1 := rfl
        rw [h1] at hdiff
        grind
      have hqeq' : q1 = q2 := hqeq
      subst hqeq'
      refine ⟨q1, ?_⟩
      show Quot.mk _ _ = Quot.mk _ _
      congr 1; apply Subtype.ext
      apply Prod.ext
      · apply Prod.ext <;> exact (Rat.mul_one q1).symm
      · apply Prod.ext <;> exact polyModHom_ext fun _ => rfl
  -- H^1(holimRHom) = 0
  have hH1 : ∀ x : Cohom holimRHom 1, x = (cohomQVec holimRHom 1).zero := by
    intro x
    refine Quot.inductionOn x fun ⟨⟨⟨u1, u2⟩, ⟨f0, f1⟩⟩, hcoc⟩ => ?_
    apply Quot.sound
    let f0' : PolyModHom (resMod qVecRat) := f0
    let c : Rat := f0'.lin.toFun (PolyQ.const 1)
    refine ⟨((c, (0 : Rat)), ((qVecPolyModHom (resMod qVecZero)).zero, (qVecPolyModHom (resMod qVecZero)).zero)), ?_⟩
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · apply polyModHom_ext; intro p
        let v : Rat := f0'.lin.toFun p
        show (c - 0) * p.evalZero + (-0) = v + (-0)
        have hv : v = c * p.evalZero := polyModHom_resMod_rat_eq f0' p
        rw [hv]; grind
      · exact polyModHom_ext fun _ => rfl
  -- H^2(holimRHom)
  have hH2 : holimExt2Class ≠ (cohomQVec holimRHom 2).zero ∧
      ∀ x : Cohom holimRHom 2, ∃ c : Rat, x = (cohomQVec holimRHom 2).smul c holimExt2Class := by
    have hd_1 : ∀ w, (holimRHom.d 1).toFun w = (holimRHom.obj (1 + 1)).zero := by
      intro w
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · exact polyModHom_ext fun _ => rfl
        · exact polyModHom_ext fun _ => Rat.add_zero 0
    let eval2 : Cohom holimRHom 2 → Rat :=
      Quot.lift (fun a => a.1.2.2.lin.toFun (PolyQ.const 1)) (by
        intro a b ⟨w, hw⟩
        have hw' : (holimRHom.obj 2).add a.1 ((holimRHom.obj 2).neg b.1) = (holimRHom.obj 2).zero :=
          ((hd_1 w).symm.trans hw).symm
        exact congrArg (fun t => t.2.2.lin.toFun (PolyQ.const 1)) (qvec_sub_eq_zero (holimRHom.obj 2) hw'))
    constructor
    · intro h
      have h1 : (1 : Rat) = 0 := congrArg eval2 h
      exact (by decide : (1 : Rat) ≠ 0) h1
    · intro x
      refine Quot.inductionOn x fun ⟨⟨⟨u1, u2⟩, ⟨f0, f1⟩⟩, hcoc⟩ => ?_
      refine ⟨f1.lin.toFun (PolyQ.const 1), ?_⟩
      show Quot.mk _ _ = Quot.mk _ _
      congr 1; apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · exact polyModHom_ext fun _ => rfl
        · apply polyModHom_ext; intro p
          exact polyModHom_resMod_rat_eq f1 p
  -- H^n(holimRHom) = 0 for n ≠ 0, 2
  have hHn : ∀ n : Int, n ≠ 0 → n ≠ 2 → ∀ x : Cohom holimRHom n, x = (cohomQVec holimRHom n).zero := by
    intro n h0 h2 x
    by_cases h1 : n = 1
    · subst h1; exact hH1 x
    · apply cohom_zero_of_subsingleton
      intro a b
      have hu0 : unitCochain.obj n = qVecZero := by dsimp only [unitCochain]; rw [if_neg h0]
      have hu1 : unitCochain.obj (n - 1) = qVecZero := by
        dsimp only [unitCochain]; rw [if_neg (by omega : n - 1 ≠ 0)]
      have hu2 : unitCochain.obj (n - 1 - 1) = qVecZero := by
        dsimp only [unitCochain]; rw [if_neg (by omega : n - 1 - 1 ≠ 0)]
      have hsubV : ∀ (V : QVec) (hV : V = qVecZero) (u v : V.Carrier), u = v := by
        intro V hV u v; subst hV; rfl
      have hsubM : ∀ (V : QVec) (hV : V = qVecZero) (u v : PolyModHom (resMod V)), u = v := by
        intro V hV u v; subst hV; exact (polyModHom_resMod_zero u).trans (polyModHom_resMod_zero v).symm
      exact Prod.ext
        (Prod.ext (hsubV _ hu0 a.1.1 b.1.1) (hsubV _ hu0 a.1.2 b.1.2))
        (Prod.ext (hsubM _ hu1 a.2.1 b.2.1) (hsubM _ hu2 a.2.2 b.2.2))
  -- ¬ IsQiso comparisonMap
  have hnotqiso : ¬ IsQiso comparisonMap := by
    intro hq
    rcases (hq 2).2 holimExt2Class with ⟨x, hx⟩
    have hx0 : x = (cohomQVec unitCochain 2).zero :=
      cohom_zero_of_subsingleton unitCochain 2 (fun _ _ => rfl) x
    rw [hx0] at hx
    have hmap0 : cohomMap comparisonMap 2 (cohomQVec unitCochain 2).zero = (cohomQVec holimRHom 2).zero := rfl
    rw [hmap0] at hx
    exact hH2.1 hx.symm
  exact ⟨hH0, hH1, hH2, hHn, hnotqiso⟩

/-! ### Section 6: Part 5 — Brick Rigidity in `D(Q)` and Non-Equivalence -/

private lemma shiftCohom_zero_of_cohom_zero (Y : CochainQ) (n j : Int)
    (h : ∀ y : Cohom Y (j + n), y = (cohomQVec Y (j + n)).zero)
    (y : Cohom (shiftCochain Y n) j) : y = (cohomQVec (shiftCochain Y n) j).zero := by
  refine Quot.inductionOn y fun ⟨a, ha⟩ => ?_
  have ha' : (Y.d (j + n)).toFun a = (Y.obj (j + n + 1)).zero := by
    have htr : ∀ (m : Int) (hm : j + n + 1 = m) (u : (Y.obj (j + n + 1)).Carrier),
        (hm ▸ u : (Y.obj m).Carrier) = (Y.obj m).zero → u = (Y.obj (j + n + 1)).zero := by
      intro m hm u hu; cases hm; exact hu
    exact htr (j + 1 + n) (by omega) _ ha
  have hq : Quot.mk (CoboundaryRel Y (j + n)) ⟨a, ha'⟩ = (cohomQVec Y (j + n)).zero := h _
  -- Extract coboundary witness via Quot.lift? No, CoboundaryRel is an equivalence relation!
  -- Actually we can transport directly via a QLinMap from Cohom Y (j + n) to Cohom (shiftCochain Y n) j!
  let toShift : Cohom Y (j + n) → Cohom (shiftCochain Y n) j :=
    Quot.lift (fun c => Quot.mk (CoboundaryRel (shiftCochain Y n) j) ⟨c.1, by
      dsimp only [shiftCochain]
      rw [c.2]
      have htz : ∀ (m : Int) (hm : j + n + 1 = m), hm ▸ (Y.obj (j + n + 1)).zero = (Y.obj m).zero := by
        intro m hm; cases hm; rfl
      exact htz (j + 1 + n) (by omega)⟩) (by
      intro c1 c2 ⟨w, hw⟩
      apply Quot.sound
      have heq1 : j + n - 1 = j - 1 + n := by omega
      refine ⟨(heq1 ▸ w : (Y.obj (j - 1 + n)).Carrier), ?_⟩
      have hstep : ∀ (a1 a2 b1 b2 : Int) (ha : a1 = a2) (hb1 : a1 + 1 = b1) (hb2 : a2 + 1 = b2)
          (hb : b1 = b2) (u : (Y.obj a1).Carrier),
          hb2 ▸ (Y.d a2).toFun (ha ▸ u) = hb ▸ (hb1 ▸ (Y.d a1).toFun u) := by
        intro a1 a2 b1 b2 ha hb1 hb2 hb u
        cases ha; cases hb1; cases hb2; rfl
      dsimp only [shiftCochain]
      have h1 := hstep (j + n - 1) (j - 1 + n) (j + n - 1 + 1) (j - 1 + 1 + n) heq1 rfl (by omega) (by omega) w
      rw [h1, hw]
      have h2 : ∀ (m1 m2 : Int) (h1 : m1 = j + n) (h2 : m2 = j) (h12 : m1 = m2 + n) (v : (Y.obj (j + n)).Carrier),
          (h12 ▸ (h1.symm ▸ v : (Y.obj m1).Carrier) : (Y.obj (m2 + n)).Carrier) =
            (h2.symm ▸ v : ((shiftCochain Y n).obj m2).Carrier) := by
        intro m1 m2 h1 h2 h12 v; cases h2; cases h1; rfl
      dsimp only
      exact h2 (j + n - 1 + 1) (j - 1 + 1) (Int.sub_add_cancel (j + n) 1) (Int.sub_add_cancel j 1) (by omega) _)
  exact congrArg toShift hq

private lemma part5 :
    (∀ (Y : CochainQ) (n : Int),
      HasScalarEndQ Y → n ≠ 0 →
      ∀ f : (derivedHomQ Y (shiftCochain Y n)).Carrier,
        f = (derivedHomQ Y (shiftCochain Y n)).zero) ∧
    ¬ ∃ (Y : CochainQ),
        Nonempty (QLinIso (derivedHomQ Y Y) (cohomQVec holimRHom 0)) ∧
        Nonempty (QLinIso (derivedHomQ Y (shiftCochain Y 2)) (cohomQVec holimRHom 2)) := by
  have hrig : ∀ (Y : CochainQ) (n : Int),
      HasScalarEndQ Y → n ≠ 0 →
      ∀ f : (derivedHomQ Y (shiftCochain Y n)).Carrier,
        f = (derivedHomQ Y (shiftCochain Y n)).zero := by
    intro Y n hsc hn f
    funext j
    apply qlin_ext; intro x
    -- Define projection endomorphism onto degree j
    let proj : (derivedHomQ Y Y).Carrier := fun k =>
      if k = j then QLinMap.id (cohomQVec Y k) else QLinMap.zero (cohomQVec Y k) (cohomQVec Y k)
    rcases hsc proj with ⟨c, hc⟩
    by_cases hx : x = (cohomQVec Y j).zero
    · rw [hx]; exact qlin_map_zero (f j)
    · -- Since x ≠ 0 and proj j x = c • x, we have c = 1
      have hc1 : c = 1 := by
        have hpx : (proj j).toFun x = (cohomQVec Y j).smul c x :=
          congrArg (fun (g : (derivedHomQ Y Y).Carrier) => (g j).toFun x) hc
        dsimp only [proj, QLinMap.id] at hpx
        rw [if_pos rfl] at hpx
        dsimp only [QLinMap.id] at hpx
        have hsub : (cohomQVec Y j).smul (1 + (-c)) x = (cohomQVec Y j).zero := by
          rw [(cohomQVec Y j).add_smul, (cohomQVec Y j).one_smul]
          have hneg : (cohomQVec Y j).smul (-c) x = (cohomQVec Y j).neg ((cohomQVec Y j).smul c x) := by
            have k1 : (cohomQVec Y j).add ((cohomQVec Y j).smul c x) ((cohomQVec Y j).smul (-c) x) =
                (cohomQVec Y j).zero := by
              rw [← (cohomQVec Y j).add_smul, Rat.add_neg_cancel, qvec_zero_smul]
            have k2 := congrArg (fun t => (cohomQVec Y j).add ((cohomQVec Y j).neg ((cohomQVec Y j).smul c x)) t) k1
            rw [← (cohomQVec Y j).add_assoc, qvec_neg_add, (cohomQVec Y j).zero_add, qvec_add_zero] at k2
            exact k2
          rw [hneg, ← hpx, (cohomQVec Y j).add_neg]
        by_cases h1c : 1 + (-c) = 0
        · grind
        · exact False.elim (hx (qvec_smul_eq_zero_imp (cohomQVec Y j) h1c hsub))
      -- Therefore for j + n ≠ j, H^{j + n}(Y) = 0!
      have hjn0 : ∀ y : Cohom Y (j + n), y = (cohomQVec Y (j + n)).zero := by
        intro (y : (cohomQVec Y (j + n)).Carrier)
        have hpy : (proj (j + n)).toFun y = (cohomQVec Y (j + n)).smul c y :=
          congrArg (fun (g : (derivedHomQ Y Y).Carrier) => (g (j + n)).toFun y) hc
        dsimp only [proj] at hpy
        rw [if_neg (by omega : j + n ≠ j), hc1, (cohomQVec Y (j + n)).one_smul] at hpy
        exact hpy.symm
      exact shiftCohom_zero_of_cohom_zero Y n j hjn0 ((f j).toFun x)
  refine ⟨hrig, ?_⟩
  rintro ⟨Y, ⟨e0⟩, ⟨e2⟩⟩
  have hH0 := part4.1
  have hH2 := part4.2.2.1
  -- Show derivedId Y ≠ 0
  have hid_ne : derivedId Y ≠ (derivedHomQ Y Y).zero := by
    intro hid0
    have hall0 : ∀ f : (derivedHomQ Y Y).Carrier, f = (derivedHomQ Y Y).zero := by
      intro f
      funext j; apply qlin_ext; intro x
      have hx0 : x = (cohomQVec Y j).zero :=
        congrArg (fun (g : (derivedHomQ Y Y).Carrier) => (g j).toFun x) hid0
      rw [hx0]; exact qlin_map_zero (f j)
    have h0eq : holimIdClass = (cohomQVec holimRHom 0).zero := by
      rw [← e0.right_inv holimIdClass, hall0 (e0.invMap.toFun holimIdClass)]
      exact qlin_map_zero e0.toMap
    exact hH0.1 h0eq
  -- Show HasScalarEndQ Y
  have hsc : HasScalarEndQ Y := by
    let id0 : (cohomQVec holimRHom 0).Carrier := holimIdClass
    rcases hH0.2 (e0.toMap.toFun (derivedId Y)) with ⟨c0, hc0⟩
    have hc0' : e0.toMap.toFun (derivedId Y) = (cohomQVec holimRHom 0).smul c0 id0 := hc0
    have hc0_ne : c0 ≠ 0 := by
      intro h0
      rw [h0, qvec_zero_smul] at hc0'
      have := congrArg e0.invMap.toFun hc0'
      rw [e0.left_inv, qlin_map_zero] at this
      exact hid_ne this
    intro f
    rcases hH0.2 (e0.toMap.toFun f) with ⟨cf, hcf⟩
    have hcf' : e0.toMap.toFun f = (cohomQVec holimRHom 0).smul cf id0 := hcf
    refine ⟨cf * c0⁻¹, ?_⟩
    have heq : e0.toMap.toFun f = e0.toMap.toFun ((derivedHomQ Y Y).smul (cf * c0⁻¹) (derivedId Y)) := by
      rw [e0.toMap.map_smul, hc0', ← (cohomQVec holimRHom 0).mul_smul, Rat.mul_assoc,
        Rat.inv_mul_cancel c0 hc0_ne, Rat.mul_one, hcf']
    have h2 := congrArg e0.invMap.toFun heq
    rw [e0.left_inv, e0.left_inv] at h2
    exact h2
  -- By hrig with n = 2 ≠ 0, derivedHomQ Y (shiftCochain Y 2) = 0
  have h2eq : holimExt2Class = (cohomQVec holimRHom 2).zero := by
    rw [← e2.right_inv holimExt2Class, hrig Y 2 hsc (by omega) (e2.invMap.toFun holimExt2Class)]
    exact qlin_map_zero e2.toMap
  exact hH2.1 h2eq

/-! ### Section 7: Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_455781.main :=
  ⟨part1, part2, part3, part4, part5⟩
