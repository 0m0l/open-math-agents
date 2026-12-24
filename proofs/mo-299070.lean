import OMAStatements.S_mo_299070

open OMA.S_mo_299070

namespace LerayProof

variable {A B : AbGroup}

private lemma cancel (A : AbGroup) {a b c : A.carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have e := congrArg (A.add (A.neg a)) h
  simp only [← A.add_assoc, A.add_left_neg, A.zero_add] at e
  exact e

private lemma rn (A : AbGroup) (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma undo (A : AbGroup) (a b : A.carrier) :
    A.add a (A.add (A.neg a) b) = b := by
  rw [← A.add_assoc, rn, A.zero_add]

private lemma swap (A : AbGroup) (a b c d : A.carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b, A.add_comm b c, A.add_assoc c, ← A.add_assoc]

private lemma negSum (A : AbGroup) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply cancel A (a := A.add a b)
  rw [rn, swap, rn, rn, A.zero_add]

private lemma nz (A : AbGroup) : A.neg A.zero = A.zero := by
  simpa only [A.add_zero] using A.add_left_neg A.zero

private lemma mz (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply cancel B (a := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, B.add_zero]

private lemma mn (f : AbHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply cancel B (a := f.toFun a)
  rw [← f.map_add, rn, mz, rn]

private lemma recover {α : Type} {r : α → α → Prop}
    (re : ∀ x, r x x) (sy : ∀ {x y}, r x y → r y x)
    (tr : ∀ {x y z}, r x y → r y z → r x z)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let P : Quot r → Prop := Quot.lift (r a)
    (fun _ _ e => propext ⟨fun p => tr p e, fun p => tr p (sy e)⟩)
  have p : P (Quot.mk r a) := re a
  rw [h] at p
  exact p

variable (K : FirstQuadBicomplex)

private lemma tot1 {x y : Z1Tot K}
    (h : Quot.mk (B1TotRel K) x = Quot.mk _ y) : B1TotRel K x y := by
  refine recover ?_ ?_ ?_ h
  · intro z
    exact ⟨(K.obj 0 0).zero, by rw [mz, AbGroup.add_zero], by rw [mz, AbGroup.add_zero]⟩
  · intro u v ⟨a, p, q⟩
    refine ⟨(K.obj 0 0).neg a, ?_, ?_⟩ <;>
      simp only [p, q, mn, AbGroup.add_assoc, rn, AbGroup.add_zero]
  · intro u v w ⟨a, p, q⟩ ⟨b, s, t⟩
    refine ⟨(K.obj 0 0).add a b, ?_, ?_⟩
    · rw [s, p, AbHom.map_add, AbGroup.add_assoc]
    · rw [t, q, AbHom.map_add, AbGroup.add_assoc]

private lemma tot2 {x y : Z2Tot K}
    (h : Quot.mk (B2TotRel K) x = Quot.mk _ y) : B2TotRel K x y := by
  refine recover ?_ ?_ ?_ h
  · intro z
    refine ⟨(K.obj 1 0).zero, (K.obj 0 1).zero, ?_, ?_, ?_⟩ <;>
      simp only [mz, nz, AbGroup.add_zero]
  · intro u v ⟨a, b, p, q, s⟩
    refine ⟨(K.obj 1 0).neg a, (K.obj 0 1).neg b, ?_, ?_, ?_⟩
    · rw [p, mn, AbGroup.add_assoc, rn, AbGroup.add_zero]
    · rw [q, mn, mn, ← negSum, AbGroup.add_assoc, rn, AbGroup.add_zero]
    · rw [s, mn, AbGroup.add_assoc, rn, AbGroup.add_zero]
  · intro u v w ⟨a, b, p, q, s⟩ ⟨c, d, t, i, j⟩
    refine ⟨(K.obj 1 0).add a c, (K.obj 0 1).add b d, ?_, ?_, ?_⟩
    · rw [t, p, AbHom.map_add, AbGroup.add_assoc]
    · rw [i, q, (K.dv 1 0).map_add, (K.dh 0 1).map_add, negSum,
        AbGroup.add_assoc, swap]
    · rw [j, s, AbHom.map_add, AbGroup.add_assoc]

private lemma row {C : AbGroup} {α : Type} (v : AbHom A B) (d : AbHom A C)
    (f : α → C.carrier) {x y : α}
    (h : Quot.mk (fun u w => ∃ a, v.toFun a = B.zero ∧ f w = C.add (f u) (d.toFun a)) x =
      Quot.mk _ y) : ∃ a, v.toFun a = B.zero ∧ f y = C.add (f x) (d.toFun a) := by
  refine recover ?_ ?_ ?_ h
  · intro u
    exact ⟨A.zero, mz _, by rw [mz, C.add_zero]⟩
  · intro u w ⟨a, p, q⟩
    exact ⟨A.neg a, by rw [mn, p, nz], by rw [q, mn, C.add_assoc, rn, C.add_zero]⟩
  · intro u w z ⟨a, p, q⟩ ⟨b, s, t⟩
    exact ⟨A.add a b, by rw [v.map_add, p, s, B.zero_add],
      by rw [t, q, d.map_add, C.add_assoc]⟩

private lemma row10 {x y : Z_E2_10 K}
    (h : Quot.mk (B_E2_10Rel K) x = Quot.mk _ y) : B_E2_10Rel K x y :=
  row (K.dv 0 0) (K.dh 0 0) Z_E2_10.val h

private lemma row20 {x y : Z_E2_20 K}
    (h : Quot.mk (B_E2_20Rel K) x = Quot.mk _ y) : B_E2_20Rel K x y :=
  row (K.dv 1 0) (K.dh 1 0) Z_E2_20.val h

private lemma col {x y : Z_E2_01 K}
    (h : Quot.mk (B_E2_01Rel K) x = Quot.mk _ y) : B_E2_01Rel K x y := by
  refine recover ?_ ?_ ?_ h
  · intro u
    exact ⟨(K.obj 0 0).zero, by rw [mz, AbGroup.add_zero]⟩
  · intro u w ⟨a, q⟩
    exact ⟨(K.obj 0 0).neg a, by rw [q, mn, AbGroup.add_assoc, rn, AbGroup.add_zero]⟩
  · intro u w z ⟨a, q⟩ ⟨b, t⟩
    exact ⟨(K.obj 0 0).add a b, by rw [t, q, AbHom.map_add, AbGroup.add_assoc]⟩

private lemma infInj (x y : E2_10 K) (h : inf1 K x = inf1 K y) : x = y := by
  induction x using Quot.ind with
  | _ x =>
  induction y using Quot.ind with
  | _ y =>
  obtain ⟨a, p, q⟩ := tot1 K h
  simp only [AbGroup.zero_add] at q
  exact Quot.sound ⟨a, q.symm, p⟩

private lemma infAdd (x y : E2_10 K) :
    inf1 K (addE2_10 K x y) = addH1Tot K (inf1 K x) (inf1 K y) := by
  induction x using Quot.ind with
  | _ x =>
  induction y using Quot.ind with
  | _ y =>
  refine Quot.sound ⟨(K.obj 0 0).zero, ?_, ?_⟩ <;> simp only [mz, AbGroup.add_zero]

private lemma edgeAdd (x y : H1Tot K) :
    edge K (addH1Tot K x y) = addE2_01 K (edge K x) (edge K y) := by
  induction x using Quot.ind with
  | _ x =>
  induction y using Quot.ind with
  | _ y => rfl

private lemma edgeInf (y : E2_10 K) : edge K (inf1 K y) = zeroE2_01 K := by
  induction y using Quot.ind with
  | _ y => rfl

private lemma addZero (x : H1Tot K) :
    addH1Tot K x (inf1 K (zeroE2_10 K)) = x := by
  induction x using Quot.ind with
  | _ x =>
  refine Quot.sound ⟨(K.obj 0 0).zero, ?_, ?_⟩ <;> simp only [mz, AbGroup.add_zero]

private lemma fiber (x y : H1Tot K) (h : edge K x = edge K y) :
    ∃ t, addH1Tot K x (inf1 K t) = y := by
  induction x using Quot.ind with
  | _ x =>
  induction y using Quot.ind with
  | _ y =>
  obtain ⟨a, ha⟩ := col K h
  change y.x01 = (K.obj 0 1).add x.x01 ((K.dv 0 0).toFun a) at ha
  let b := (K.obj 1 0).add x.x10 ((K.dh 0 0).toFun a)
  have hv : (K.dv 1 0).toFun b = (K.dv 1 0).toFun y.x10 := by
    unfold b
    rw [AbHom.map_add, ← x.cross_eq, ← K.dh_dv 0 0 a, ← AbHom.map_add, ← ha, y.cross_eq]
  have hh : (K.dh 1 0).toFun b = (K.obj 2 0).zero := by
    unfold b
    rw [AbHom.map_add, K.dh_dh 0 0 a, x.dh10_eq, AbGroup.zero_add]
  let t : Z_E2_10 K := ⟨(K.obj 1 0).add ((K.obj 1 0).neg b) y.x10,
    by rw [AbHom.map_add, mn, hv, AbGroup.add_left_neg],
    by rw [AbHom.map_add, mn, hh, y.dh10_eq, AbGroup.add_left_neg]⟩
  refine ⟨Quot.mk _ t, Quot.sound ⟨a, ?_, ?_⟩⟩
  · change y.x10 = (K.obj 1 0).add ((K.obj 1 0).add x.x10 t.val) ((K.dh 0 0).toFun a)
    rw [AbGroup.add_assoc, AbGroup.add_comm _ t.val, ← AbGroup.add_assoc]
    exact (undo _ b y.x10).symm
  · simpa only [AbGroup.add_zero] using ha

private lemma edgeExact (x : H1Tot K) :
    edge K x = zeroE2_01 K ↔ ∃ y, inf1 K y = x := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := fiber K (inf1 K (zeroE2_10 K)) x (by rw [edgeInf, h])
    exact ⟨addE2_10 K (zeroE2_10 K) t, (infAdd K _ _).trans ht⟩
  · rintro ⟨y, rfl⟩
    exact edgeInf K y

private lemma total (z : E2_01 K) :
    ∃ w, d2Rel K z w ∧ ∀ w', d2Rel K z w' → w' = w := by
  induction z using Quot.ind with
  | _ x =>
  obtain ⟨u, hu⟩ := x.dh_in_im_dv
  let w : Z_E2_20 K := ⟨(K.dh 1 0).toFun u,
    by rw [← K.dh_dv 1 0 u, hu, K.dh_dh 0 1 x.val], K.dh_dh 1 0 u⟩
  refine ⟨Quot.mk _ w, ⟨x, u, w, rfl, rfl, hu, rfl⟩, ?_⟩
  rintro _ ⟨y, v, t, e, rfl, hv, ht⟩
  obtain ⟨a, ha⟩ := col K e
  let b := (K.obj 1 0).add u ((K.dh 0 0).toFun a)
  have h : (K.dv 1 0).toFun b = (K.dv 1 0).toFun v := by
    unfold b
    rw [AbHom.map_add, hu, hv, ha, AbHom.map_add, K.dh_dv 0 0 a]
  symm
  refine Quot.sound ⟨(K.obj 1 0).add ((K.obj 1 0).neg b) v, ?_, ?_⟩
  · rw [AbHom.map_add, mn, h, AbGroup.add_left_neg]
  · dsimp only [b, w]
    rw [AbHom.map_add, mn, AbHom.map_add, K.dh_dh 0 0 a, AbGroup.add_zero, undo, ht]

private lemma dAdd (z z' : E2_01 K) (w w' : E2_20 K) :
    d2Rel K z w → d2Rel K z' w' → d2Rel K (addE2_01 K z z') (addE2_20 K w w') := by
  rintro ⟨x, u, t, rfl, rfl, p, q⟩ ⟨y, v, s, rfl, rfl, i, j⟩
  have h : (K.dv 1 0).toFun ((K.obj 1 0).add u v) =
      (K.dh 0 1).toFun ((K.obj 0 1).add x.val y.val) := by
    rw [AbHom.map_add, AbHom.map_add, p, i]
  refine ⟨⟨(K.obj 0 1).add x.val y.val,
    by rw [AbHom.map_add, x.dv_eq, y.dv_eq, AbGroup.zero_add], _, h⟩,
    (K.obj 1 0).add u v, ⟨(K.obj 2 0).add t.val s.val,
    by rw [AbHom.map_add, t.dv_eq, s.dv_eq, AbGroup.zero_add],
    by rw [AbHom.map_add, t.dh_eq, s.dh_eq, AbGroup.zero_add]⟩, rfl, rfl, h, ?_⟩
  simp only [AbHom.map_add, q, j]

private lemma dExact (z : E2_01 K) :
    d2Rel K z (zeroE2_20 K) ↔ ∃ x, edge K x = z := by
  constructor
  · rintro ⟨x, u, w, rfl, e, p, q⟩
    obtain ⟨a, ha, h⟩ := row20 K e.symm
    change (K.obj 2 0).zero = (K.obj 2 0).add w.val ((K.dh 1 0).toFun a) at h
    exact ⟨Quot.mk _ ⟨(K.obj 1 0).add u a, x.val,
      by rw [AbHom.map_add, ← q, ← h],
      by rw [AbHom.map_add, ha, AbGroup.add_zero, p], x.dv_eq⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    induction x using Quot.ind with
    | _ x =>
    exact ⟨⟨x.x01, x.dv01_eq, x.x10, x.cross_eq.symm⟩, x.x10,
      ⟨(K.obj 2 0).zero, mz _, mz _⟩, rfl, rfl, x.cross_eq.symm, x.dh10_eq.symm⟩

private lemma infExact (w : E2_20 K) :
    inf2 K w = zeroH2Tot K ↔ ∃ z, d2Rel K z w := by
  constructor
  · induction w using Quot.ind with
    | _ w =>
    intro h
    obtain ⟨u, v, p, q, s⟩ := tot2 K h.symm
    simp only [AbGroup.zero_add] at p q s
    have e : (K.dv 1 0).toFun u = (K.dh 0 1).toFun v := by
      apply cancel (K.obj 1 1) (a := (K.obj 1 1).neg ((K.dv 1 0).toFun u))
      rw [AbGroup.add_left_neg]
      exact q
    let x : Z_E2_01 K := ⟨v, s.symm, u, e⟩
    exact ⟨Quot.mk _ x, x, u, w, rfl, rfl, e, p⟩
  · rintro ⟨_, x, u, w, rfl, rfl, p, q⟩
    symm
    refine Quot.sound ⟨u, x.val, ?_, ?_, ?_⟩
    · simp only [AbGroup.zero_add, q]
    · simp only [p, AbGroup.add_left_neg, AbGroup.zero_add]
    · simp only [x.dv_eq, AbGroup.zero_add]

variable {K} (R : SectionRetraction K)

private lemma retr2 (w : E2_20 K) : eStar2 R (inf2 K w) = w := by
  induction w using Quot.ind with
  | _ w =>
  refine Quot.sound ⟨(K.obj 1 0).zero, mz _, ?_⟩
  simp only [R.e2_retr w, mz, AbGroup.add_zero]

include R in
private lemma inj2 (x y : E2_20 K) (h : inf2 K x = inf2 K y) : x = y := by
  have e := congrArg (eStar2 R) h
  rwa [retr2, retr2] at e

include R in
private lemma vanish (z : E2_01 K) : d2Rel K z (zeroE2_20 K) := by
  obtain ⟨w, h, _⟩ := total K z
  have e : w = zeroE2_20 K := inj2 R _ _ ((infExact K w).mpr ⟨z, h⟩)
  exact e ▸ h

include R in
private lemma surj (z : E2_01 K) : ∃ x, edge K x = z :=
  (dExact K z).mp (vanish R z)

private lemma retr1 (y : E2_10 K) : eStar1 R (inf1 K y) = y := by
  induction y using Quot.ind with
  | _ y =>
  refine Quot.sound ⟨(K.obj 0 0).zero, mz _, ?_⟩
  simp only [R.e1_retr y, mz, AbGroup.add_zero]

private lemma shift (x : H1Tot K) (t : E2_10 K) :
    eStar1 R (addH1Tot K x (inf1 K t)) = addE2_10 K (eStar1 R x) t := by
  induction x using Quot.ind with
  | _ x =>
  induction t using Quot.ind with
  | _ t =>
  refine Quot.sound ⟨(K.obj 0 0).zero, mz _, ?_⟩
  simp only
  rw [R.e1_add (x.x10, x.x01) (t.val, (K.obj 0 1).zero),
    R.e1_retr t, mz, AbGroup.add_zero]

private lemma plus10 (y : E2_10 K) : addE2_10 K (zeroE2_10 K) y = y := by
  induction y using Quot.ind with
  | _ y =>
  refine Quot.sound ⟨(K.obj 0 0).zero, mz _, ?_⟩
  simp only [AbGroup.zero_add, mz, AbGroup.add_zero]

private lemma plus01 (y : E2_01 K) : addE2_01 K y (zeroE2_01 K) = y := by
  induction y using Quot.ind with
  | _ y =>
  refine Quot.sound ⟨(K.obj 0 0).zero, ?_⟩
  simp only [mz, AbGroup.add_zero]

private lemma opposite (y : E2_10 K) : ∃ t, addE2_10 K y t = zeroE2_10 K := by
  induction y using Quot.ind with
  | _ y =>
  refine ⟨Quot.mk _ ⟨(K.obj 1 0).neg y.val, by rw [mn, y.dv_eq, nz],
    by rw [mn, y.dh_eq, nz]⟩, Quot.sound ⟨(K.obj 0 0).zero, mz _, ?_⟩⟩
  simp only [rn, mz, AbGroup.add_zero]

private lemma normalized (z : E2_01 K) :
    ∃ x, edge K x = z ∧ eStar1 R x = zeroE2_10 K ∧
      ∀ y, edge K y = z → eStar1 R y = zeroE2_10 K → y = x := by
  obtain ⟨u, hu⟩ := surj R z
  obtain ⟨t, ht⟩ := opposite (eStar1 R u)
  let x := addH1Tot K u (inf1 K t)
  have he : edge K x = z := by unfold x; rw [edgeAdd, edgeInf, plus01, hu]
  have hs : eStar1 R x = zeroE2_10 K := (shift R u t).trans ht
  refine ⟨x, he, hs, ?_⟩
  intro y hy sy
  obtain ⟨a, ha⟩ := fiber K x y (he.trans hy.symm)
  rw [← ha, shift, hs, plus10] at sy
  rw [← ha, sy, addZero]

private lemma idempotent (A : AbGroup) {a : A.carrier} (h : A.add a a = a) :
    a = A.zero := cancel A (h.trans (A.add_zero a).symm)

private def productSection : SectionRetraction ellipticProductBicomplex where
  e0 a := a
  e1 x := x.1
  e2 x := x.1
  e0_dv _ := rfl
  e1_dv _ := rfl
  e2_dv _ := rfl
  e1_add _ _ := rfl
  e2_add _ _ := rfl
  e1_dh_of_cocycle _ := rfl
  e2_dh_of_cocycle _ := rfl
  e1_d0 _ := rfl
  e2_d1 _ _ := rfl
  e1_retr _ := rfl
  e2_retr _ := rfl

end LerayProof

open LerayProof

theorem OMA.solution : type_of% @OMA.S_mo_299070.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K
    exact ⟨infInj K, infAdd K, edgeAdd K, edgeExact K, total K, dAdd K, dExact K, infExact K⟩
  · intro K R
    exact ⟨retr2 R, inj2 R, vanish R, surj R, retr1 R, normalized R⟩
  · intro D
    have zS : D.E2_10_to_Ext1S (zeroE2_10 D.K) = D.Ext1_S_H.zero := by
      apply idempotent
      rw [← D.E2_10_map_add, plus10]
    have zH : D.E2_01_to_HomS (zeroE2_01 D.K) = D.Hom_S_Hdual_H.zero := by
      apply idempotent
      rw [← D.E2_01_map_add, plus01]
    have split : ∀ y, ellipticSplit D (ellipticInf D y) = y := by
      intro y
      unfold ellipticSplit ellipticInf
      rw [D.H1Tot_left_inv, retr1, D.E2_10_right_inv]
    have liftEdge (x : H1Tot D.K) :
        ellipticEdge D (D.H1Tot_to_Ext1G x) = D.E2_01_to_HomS (edge D.K x) := by
      unfold ellipticEdge
      rw [D.H1Tot_left_inv]
    refine ⟨?_, ?_, ?_, ?_, ?_, split, ?_⟩
    · intro x y h
      exact (split x).symm.trans ((congrArg (ellipticSplit D) h).trans (split y))
    · intro x y
      have h := D.E2_10_map_add (D.Ext1S_to_E2_10 x) (D.Ext1S_to_E2_10 y)
      rw [D.E2_10_right_inv, D.E2_10_right_inv] at h
      unfold ellipticInf
      rw [← h, D.E2_10_left_inv, infAdd, D.H1Tot_map_add]
    · intro x y
      have h := D.H1Tot_map_add (D.Ext1G_to_H1Tot x) (D.Ext1G_to_H1Tot y)
      rw [D.H1Tot_right_inv, D.H1Tot_right_inv] at h
      unfold ellipticEdge
      rw [← h, D.H1Tot_left_inv, edgeAdd, D.E2_01_map_add]
    · intro x
      constructor
      · intro hx
        unfold ellipticEdge at hx
        rw [← zH] at hx
        have h := congrArg D.HomS_to_E2_01 hx
        rw [D.E2_01_left_inv, D.E2_01_left_inv] at h
        obtain ⟨y, hy⟩ := (edgeExact D.K _).mp h
        refine ⟨D.E2_10_to_Ext1S y, ?_⟩
        unfold ellipticInf
        rw [D.E2_10_left_inv, hy, D.H1Tot_right_inv]
      · rintro ⟨y, rfl⟩
        unfold ellipticInf
        rw [liftEdge, edgeInf, zH]
    · intro u
      obtain ⟨x, hx⟩ := surj D.sectionRetr (D.HomS_to_E2_01 u)
      exact ⟨D.H1Tot_to_Ext1G x, by rw [liftEdge, hx, D.E2_01_right_inv]⟩
    · intro u
      obtain ⟨x, he, hs, uniq⟩ := normalized D.sectionRetr (D.HomS_to_E2_01 u)
      refine ⟨D.H1Tot_to_Ext1G x, by rw [liftEdge, he, D.E2_01_right_inv], ?_, ?_⟩
      · unfold ellipticSplit
        rw [D.H1Tot_left_inv, hs, zS]
      · intro y hy sy
        unfold ellipticEdge at hy
        unfold ellipticSplit at sy
        rw [← zS] at sy
        have e := congrArg D.HomS_to_E2_01 hy
        have s := congrArg D.Ext1S_to_E2_10 sy
        rw [D.E2_01_left_inv] at e
        rw [D.E2_10_left_inv, D.E2_10_left_inv] at s
        have h := congrArg D.H1Tot_to_Ext1G (uniq (D.Ext1G_to_H1Tot y) e s)
        rwa [D.H1Tot_right_inv] at h
  · refine ⟨⟨productSection⟩, ?_, ?_, ?_⟩
    · refine ⟨Quot.mk _ ⟨(1 : Int), rfl, rfl⟩, ?_⟩
      intro h
      obtain ⟨_, _, e⟩ := row10 ellipticProductBicomplex h
      exact (by decide : (0 : Int) ≠ 1 + 0) e
    · refine ⟨Quot.mk _ ⟨((1 : Int), (0 : Int)), rfl, (0 : Int), rfl⟩,
        Quot.mk _ ⟨((0 : Int), (1 : Int)), rfl, (0 : Int), rfl⟩, ?_, ?_, ?_⟩
      · intro h
        obtain ⟨_, e⟩ := col ellipticProductBicomplex h
        exact (by decide : ((0 : Int), (0 : Int)) ≠ (1 + 0, 0 + 0)) e
      · intro h
        obtain ⟨_, e⟩ := col ellipticProductBicomplex h
        exact (by decide : ((0 : Int), (0 : Int)) ≠ (0 + 0, 1 + 0)) e
      · intro h
        obtain ⟨_, e⟩ := col ellipticProductBicomplex h
        exact (by decide : ((0 : Int), (1 : Int)) ≠ (1 + 0, 0 + 0)) e
    · refine ⟨Quot.mk _ ⟨(1 : Int), rfl, rfl⟩, ?_⟩
      intro h
      obtain ⟨_, _, e⟩ := row20 ellipticProductBicomplex h
      exact (by decide : (0 : Int) ≠ 1 + 0) e
  · let a : Z_E2_01 twistedBicomplex := ⟨(1 : Int), rfl, (1 : Int), rfl⟩
    let b : Z_E2_20 twistedBicomplex := ⟨(1 : Int), rfl, rfl⟩
    let z : E2_01 twistedBicomplex := Quot.mk _ a
    let w : E2_20 twistedBicomplex := Quot.mk _ b
    have hd : d2Rel twistedBicomplex z w := ⟨a, (1 : Int), b, rfl, rfl, rfl, rfl⟩
    have hw : w ≠ zeroE2_20 twistedBicomplex := by
      intro h
      obtain ⟨u, hu, e⟩ := row20 twistedBicomplex h
      change u = (0 : Int) at hu
      subst u
      exact (by decide : (0 : Int) ≠ 1 + 0) e
    have hn : ¬ d2Rel twistedBicomplex z (zeroE2_20 twistedBicomplex) := by
      intro h
      obtain ⟨_, _, uniq⟩ := total twistedBicomplex z
      exact hw ((uniq _ hd).trans (uniq _ h).symm)
    exact ⟨⟨z, w, hd, hw, fun x hx => hn ((dExact _ z).mpr ⟨x, hx⟩)⟩,
      fun R => hn (vanish R z)⟩
