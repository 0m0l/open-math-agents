import OMAStatements.S_mo_299070

open OMA.S_mo_299070

namespace OMA.P_mo_299070

/-! ### Helper lemmas for `AbGroup`, `AbHom`, and `Quot` -/

private theorem ab_add_left_cancel (A : AbGroup) {a b c : A.carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h2 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h2
  exact h2

private theorem ab_add_right_neg (A : AbGroup) (a : A.carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

private theorem ab_neg_neg (A : AbGroup) (a : A.carrier) : A.neg (A.neg a) = a := by
  apply ab_add_left_cancel A (a := A.neg a)
  rw [ab_add_right_neg, A.add_left_neg]

private theorem ab_neg_add (A : AbGroup) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply ab_add_left_cancel A (a := A.add a b)
  rw [ab_add_right_neg, A.add_assoc, ← A.add_assoc b, A.add_comm b (A.neg a),
    A.add_assoc (A.neg a), ab_add_right_neg, A.add_zero, ab_add_right_neg]

private theorem ab_map_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply ab_add_left_cancel B (a := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, B.add_zero]

private theorem ab_map_neg {A B : AbGroup} (f : AbHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply ab_add_left_cancel B (a := f.toFun a)
  rw [← f.map_add, ab_add_right_neg, ab_map_zero, ab_add_right_neg]

private theorem quot_eq_iff {α : Type} {r : α → α → Prop} (hr : Equivalence r)
    {a b : α} : Quot.mk r a = Quot.mk r b ↔ r a b := by
  constructor
  · intro h
    let P : Quot r → Prop := Quot.lift (fun x => r a x)
      (fun _ _ hxy => propext ⟨fun hax => hr.trans hax hxy, fun hay => hr.trans hay (hr.symm hxy)⟩)
    have hP : P (Quot.mk r a) = P (Quot.mk r b) := congrArg P h
    exact hP.mp (hr.refl a)
  · exact Quot.sound

/-! ### Equivalence relations for the five quotient groups -/

private theorem equiv_B1TotRel (K : FirstQuadBicomplex) : Equivalence (B1TotRel K) where
  refl z := ⟨(K.obj 0 0).zero, by rw [ab_map_zero, (K.obj 1 0).add_zero],
    by rw [ab_map_zero, (K.obj 0 1).add_zero]⟩
  symm := fun ⟨a, h1, h2⟩ => ⟨(K.obj 0 0).neg a, by
    rw [h1, ab_map_neg, (K.obj 1 0).add_assoc, ab_add_right_neg, (K.obj 1 0).add_zero], by
    rw [h2, ab_map_neg, (K.obj 0 1).add_assoc, ab_add_right_neg, (K.obj 0 1).add_zero]⟩
  trans := fun ⟨a, ha1, ha2⟩ ⟨b, hb1, hb2⟩ => ⟨(K.obj 0 0).add a b, by
    rw [hb1, ha1, (K.dh 0 0).map_add, (K.obj 1 0).add_assoc], by
    rw [hb2, ha2, (K.dv 0 0).map_add, (K.obj 0 1).add_assoc]⟩

private theorem equiv_B2TotRel (K : FirstQuadBicomplex) : Equivalence (B2TotRel K) where
  refl z := ⟨(K.obj 1 0).zero, (K.obj 0 1).zero,
    by rw [ab_map_zero, (K.obj 2 0).add_zero],
    by rw [ab_map_zero, ab_map_zero, ab_neg_zero, (K.obj 1 1).zero_add, (K.obj 1 1).add_zero],
    by rw [ab_map_zero, (K.obj 0 2).add_zero]⟩
  symm := fun ⟨a10, a01, h20, h11, h02⟩ => ⟨(K.obj 1 0).neg a10, (K.obj 0 1).neg a01,
    by rw [h20, ab_map_neg, (K.obj 2 0).add_assoc, ab_add_right_neg, (K.obj 2 0).add_zero],
    by
      rw [h11, ab_map_neg, ab_neg_neg, ab_map_neg, (K.obj 1 1).add_assoc]
      have hcancel : (K.obj 1 1).add
          ((K.obj 1 1).add ((K.obj 1 1).neg ((K.dv 1 0).toFun a10)) ((K.dh 0 1).toFun a01))
          ((K.obj 1 1).add ((K.dv 1 0).toFun a10) ((K.obj 1 1).neg ((K.dh 0 1).toFun a01))) =
          (K.obj 1 1).zero := by
        rw [(K.obj 1 1).add_assoc, ← (K.obj 1 1).add_assoc ((K.dh 0 1).toFun a01),
          (K.obj 1 1).add_comm ((K.dh 0 1).toFun a01) ((K.dv 1 0).toFun a10),
          (K.obj 1 1).add_assoc ((K.dv 1 0).toFun a10), ab_add_right_neg, (K.obj 1 1).add_zero,
          (K.obj 1 1).add_left_neg]
      rw [hcancel, (K.obj 1 1).add_zero],
    by rw [h02, ab_map_neg, (K.obj 0 2).add_assoc, ab_add_right_neg, (K.obj 0 2).add_zero]⟩
  trans := fun ⟨a10, a01, ha20, ha11, ha02⟩ ⟨b10, b01, hb20, hb11, hb02⟩ =>
    ⟨(K.obj 1 0).add a10 b10, (K.obj 0 1).add a01 b01,
      by rw [hb20, ha20, (K.dh 1 0).map_add, (K.obj 2 0).add_assoc],
      by
        rw [hb11, ha11, (K.dv 1 0).map_add, ab_neg_add, (K.dh 0 1).map_add, (K.obj 1 1).add_assoc]
        congr 1
        rw [(K.obj 1 1).add_assoc, (K.obj 1 1).add_assoc,
          ← (K.obj 1 1).add_assoc ((K.dh 0 1).toFun a01),
          (K.obj 1 1).add_comm ((K.dh 0 1).toFun a01) ((K.obj 1 1).neg ((K.dv 1 0).toFun b10)),
          (K.obj 1 1).add_assoc ((K.obj 1 1).neg ((K.dv 1 0).toFun b10)),
          ← (K.obj 1 1).add_assoc],
      by rw [hb02, ha02, (K.dv 0 1).map_add, (K.obj 0 2).add_assoc]⟩

private theorem equiv_B_E2_10Rel (K : FirstQuadBicomplex) : Equivalence (B_E2_10Rel K) where
  refl x := ⟨(K.obj 0 0).zero, ab_map_zero _, by rw [ab_map_zero, (K.obj 1 0).add_zero]⟩
  symm := fun ⟨a, hdv, ha⟩ => ⟨(K.obj 0 0).neg a,
    by rw [ab_map_neg, hdv, ab_neg_zero],
    by rw [ha, ab_map_neg, (K.obj 1 0).add_assoc, ab_add_right_neg, (K.obj 1 0).add_zero]⟩
  trans := fun ⟨a, hdva, ha⟩ ⟨b, hdvb, hb⟩ => ⟨(K.obj 0 0).add a b,
    by rw [(K.dv 0 0).map_add, hdva, hdvb, (K.obj 0 1).zero_add],
    by rw [hb, ha, (K.dh 0 0).map_add, (K.obj 1 0).add_assoc]⟩

private theorem equiv_B_E2_01Rel (K : FirstQuadBicomplex) : Equivalence (B_E2_01Rel K) where
  refl x := ⟨(K.obj 0 0).zero, by rw [ab_map_zero, (K.obj 0 1).add_zero]⟩
  symm := fun ⟨a, ha⟩ => ⟨(K.obj 0 0).neg a,
    by rw [ha, ab_map_neg, (K.obj 0 1).add_assoc, ab_add_right_neg, (K.obj 0 1).add_zero]⟩
  trans := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨(K.obj 0 0).add a b,
    by rw [hb, ha, (K.dv 0 0).map_add, (K.obj 0 1).add_assoc]⟩

private theorem equiv_B_E2_20Rel (K : FirstQuadBicomplex) : Equivalence (B_E2_20Rel K) where
  refl x := ⟨(K.obj 1 0).zero, ab_map_zero _, by rw [ab_map_zero, (K.obj 2 0).add_zero]⟩
  symm := fun ⟨a, hdv, ha⟩ => ⟨(K.obj 1 0).neg a,
    by rw [ab_map_neg, hdv, ab_neg_zero],
    by rw [ha, ab_map_neg, (K.obj 2 0).add_assoc, ab_add_right_neg, (K.obj 2 0).add_zero]⟩
  trans := fun ⟨a, hdva, ha⟩ ⟨b, hdvb, hb⟩ => ⟨(K.obj 1 0).add a b,
    by rw [(K.dv 1 0).map_add, hdva, hdvb, (K.obj 1 1).zero_add],
    by rw [hb, ha, (K.dh 1 0).map_add, (K.obj 2 0).add_assoc]⟩

/-! ### Part 1: Five-term exact sequence for any first-quadrant bicomplex -/

private theorem part1_inf1_inj (K : FirstQuadBicomplex) (x y : E2_10 K)
    (h : inf1 K x = inf1 K y) : x = y := by
  induction x using Quot.ind with | _ x =>
  induction y using Quot.ind with | _ y =>
  rcases (quot_eq_iff (equiv_B1TotRel K)).1 h with ⟨a, ha1, ha2⟩
  dsimp only at ha1 ha2
  rw [(K.obj 0 1).zero_add] at ha2
  exact Quot.sound ⟨a, ha2.symm, ha1⟩

private theorem part1_inf1_add (K : FirstQuadBicomplex) (x y : E2_10 K) :
    inf1 K (addE2_10 K x y) = addH1Tot K (inf1 K x) (inf1 K y) := by
  induction x using Quot.ind with | _ x =>
  induction y using Quot.ind with | _ y =>
  refine Quot.sound ⟨(K.obj 0 0).zero, ?_, ?_⟩
  · dsimp only; rw [ab_map_zero, (K.obj 1 0).add_zero]
  · dsimp only; rw [ab_map_zero, (K.obj 0 1).add_zero]

private theorem part1_edge_add (K : FirstQuadBicomplex) (x y : H1Tot K) :
    edge K (addH1Tot K x y) = addE2_01 K (edge K x) (edge K y) := by
  induction x using Quot.ind with | _ x =>
  induction y using Quot.ind with | _ y =>
  rfl

private theorem part1_exact_H1 (K : FirstQuadBicomplex) (x : H1Tot K) :
    edge K x = zeroE2_01 K ↔ ∃ y : E2_10 K, inf1 K y = x := by
  induction x using Quot.ind with | _ z =>
  constructor
  · intro h
    rcases (quot_eq_iff (equiv_B_E2_01Rel K)).1 h with ⟨a, ha⟩
    dsimp only at ha
    let y : Z_E2_10 K := {
      val := (K.obj 1 0).add z.x10 ((K.dh 0 0).toFun a)
      dv_eq := by
        rw [(K.dv 1 0).map_add, ← z.cross_eq, ← K.dh_dv 0 0 a, ← (K.dh 0 1).map_add, ← ha, ab_map_zero]
      dh_eq := by
        rw [(K.dh 1 0).map_add, z.dh10_eq, K.dh_dh 0 0 a, (K.obj 2 0).zero_add]
    }
    refine ⟨Quot.mk _ y, Quot.sound ⟨(K.obj 0 0).neg a, ?_, ?_⟩⟩
    · dsimp only [y]
      rw [ab_map_neg, (K.obj 1 0).add_assoc, ab_add_right_neg, (K.obj 1 0).add_zero]
    · dsimp only [y]
      rw [(K.obj 0 1).zero_add, ab_map_neg]
      apply ab_add_left_cancel (K.obj 0 1) (a := (K.dv 0 0).toFun a)
      rw [ab_add_right_neg, (K.obj 0 1).add_comm, ← ha]
  · rintro ⟨y, hy⟩
    rw [← hy]
    induction y using Quot.ind with | _ y =>
    exact (quot_eq_iff (equiv_B_E2_01Rel K)).2 ⟨(K.obj 0 0).zero, by rw [ab_map_zero, (K.obj 0 1).add_zero]⟩

private theorem part1_d2_total_unique (K : FirstQuadBicomplex) (z : E2_01 K) :
    ∃ w : E2_20 K, d2Rel K z w ∧ ∀ w' : E2_20 K, d2Rel K z w' → w' = w := by
  induction z using Quot.ind with | _ x01 =>
  rcases x01.dh_in_im_dv with ⟨x10, hx10⟩
  let x20 : Z_E2_20 K := {
    val := (K.dh 1 0).toFun x10
    dv_eq := by rw [← K.dh_dv 1 0 x10, hx10, K.dh_dh 0 1 x01.val]
    dh_eq := K.dh_dh 1 0 x10
  }
  refine ⟨Quot.mk _ x20, ⟨x01, x10, x20, rfl, rfl, hx10, rfl⟩, ?_⟩
  rintro w' ⟨x01', x10', x20', hz, hw', hx10', hx20'⟩
  rcases (quot_eq_iff (equiv_B_E2_01Rel K)).1 hz with ⟨a00, ha00⟩
  rw [hw']
  refine (quot_eq_iff (equiv_B_E2_20Rel K)).2 ?_
  let d10 := (K.obj 1 0).add ((K.obj 1 0).add x10 ((K.obj 1 0).neg x10')) ((K.dh 0 0).toFun a00)
  refine ⟨d10, ?_, ?_⟩
  · dsimp only [d10]
    rw [(K.dv 1 0).map_add, (K.dv 1 0).map_add, ab_map_neg, hx10, hx10', ha00,
      (K.dh 0 1).map_add, ab_neg_add, ← K.dh_dv 0 0 a00,
      ← (K.obj 1 1).add_assoc, (K.obj 1 1).add_assoc ((K.dh 0 1).toFun x01.val),
      (K.obj 1 1).add_comm ((K.obj 1 1).neg ((K.dh 0 1).toFun x01.val)),
      ← (K.obj 1 1).add_assoc ((K.dh 0 1).toFun x01.val),
      (K.obj 1 1).add_comm ((K.dh 0 1).toFun x01.val),
      (K.obj 1 1).add_assoc ((K.obj 1 1).neg ((K.dh 0 1).toFun ((K.dv 0 0).toFun a00))),
      ab_add_right_neg, (K.obj 1 1).add_zero, (K.obj 1 1).add_left_neg]
  · dsimp only [d10, x20]
    rw [hx20', (K.dh 1 0).map_add, (K.dh 1 0).map_add, ab_map_neg, K.dh_dh 0 0 a00,
      (K.obj 2 0).add_zero, ← (K.obj 2 0).add_assoc, (K.obj 2 0).add_comm ((K.dh 1 0).toFun x10'),
      (K.obj 2 0).add_assoc, ab_add_right_neg, (K.obj 2 0).add_zero]

private theorem part1_d2_add (K : FirstQuadBicomplex) (z1 z2 : E2_01 K) (w1 w2 : E2_20 K)
    (h1 : d2Rel K z1 w1) (h2 : d2Rel K z2 w2) :
    d2Rel K (addE2_01 K z1 z2) (addE2_20 K w1 w2) := by
  rcases h1 with ⟨x01_1, x10_1, x20_1, rfl, rfl, hdv1, hdh1⟩
  rcases h2 with ⟨x01_2, x10_2, x20_2, rfl, rfl, hdv2, hdh2⟩
  refine ⟨{
    val := (K.obj 0 1).add x01_1.val x01_2.val
    dv_eq := by rw [(K.dv 0 1).map_add, x01_1.dv_eq, x01_2.dv_eq, (K.obj 0 2).zero_add]
    dh_in_im_dv := ⟨(K.obj 1 0).add x10_1 x10_2, by rw [(K.dv 1 0).map_add, (K.dh 0 1).map_add, hdv1, hdv2]⟩
  }, (K.obj 1 0).add x10_1 x10_2, {
    val := (K.obj 2 0).add x20_1.val x20_2.val
    dv_eq := by rw [(K.dv 2 0).map_add, x20_1.dv_eq, x20_2.dv_eq, (K.obj 2 1).zero_add]
    dh_eq := by rw [(K.dh 2 0).map_add, x20_1.dh_eq, x20_2.dh_eq, (K.obj 3 0).zero_add]
  }, rfl, rfl, ?_, ?_⟩
  · dsimp only; rw [(K.dv 1 0).map_add, (K.dh 0 1).map_add, hdv1, hdv2]
  · dsimp only; rw [(K.dh 1 0).map_add, hdh1, hdh2]

private theorem part1_exact_E2_01 (K : FirstQuadBicomplex) (z : E2_01 K) :
    d2Rel K z (zeroE2_20 K) ↔ ∃ x : H1Tot K, edge K x = z := by
  constructor
  · rintro ⟨x01, x10, x20, rfl, hw, hdv, hdh⟩
    rcases (quot_eq_iff (equiv_B_E2_20Rel K)).1 hw with ⟨a10, ha10_dv, ha10_dh⟩
    dsimp only at ha10_dh
    let ztot : Z1Tot K := {
      x10 := (K.obj 1 0).add x10 ((K.obj 1 0).neg a10)
      x01 := x01.val
      dh10_eq := by
        rw [(K.dh 1 0).map_add, ab_map_neg, ← hdh, ha10_dh, (K.obj 2 0).zero_add, ab_add_right_neg]
      cross_eq := by
        rw [(K.dv 1 0).map_add, ab_map_neg, ha10_dv, ab_neg_zero, (K.obj 1 1).add_zero, hdv]
      dv01_eq := x01.dv_eq
    }
    exact ⟨Quot.mk _ ztot, rfl⟩
  · rintro ⟨x, rfl⟩
    induction x using Quot.ind with | _ ztot =>
    exact ⟨{
      val := ztot.x01
      dv_eq := ztot.dv01_eq
      dh_in_im_dv := ⟨ztot.x10, ztot.cross_eq.symm⟩
    }, ztot.x10, {
      val := (K.obj 2 0).zero
      dv_eq := ab_map_zero _
      dh_eq := ab_map_zero _
    }, rfl, rfl, ztot.cross_eq.symm, ztot.dh10_eq.symm⟩

private theorem part1_exact_E2_20 (K : FirstQuadBicomplex) (w : E2_20 K) :
    inf2 K w = zeroH2Tot K ↔ ∃ z : E2_01 K, d2Rel K z w := by
  induction w using Quot.ind with | _ x20 =>
  constructor
  · intro h
    rcases (quot_eq_iff (equiv_B2TotRel K)).1 h with ⟨a10, a01, h20, h11, h02⟩
    dsimp only at h20 h11 h02
    rw [(K.obj 0 2).zero_add] at h02
    rw [(K.obj 1 1).zero_add] at h11
    have hdv_eq : (K.dv 1 0).toFun ((K.obj 1 0).neg a10) = (K.dh 0 1).toFun ((K.obj 0 1).neg a01) := by
      rw [ab_map_neg, ab_map_neg]
      apply ab_add_left_cancel (K.obj 1 1) (a := (K.dh 0 1).toFun a01)
      rw [ab_add_right_neg, (K.obj 1 1).add_comm, ← h11]
    have hx20_eq : x20.val = (K.dh 1 0).toFun ((K.obj 1 0).neg a10) := by
      rw [ab_map_neg]
      apply ab_add_left_cancel (K.obj 2 0) (a := (K.dh 1 0).toFun a10)
      rw [ab_add_right_neg, (K.obj 2 0).add_comm, ← h20]
    let x01 : Z_E2_01 K := {
      val := (K.obj 0 1).neg a01
      dv_eq := by rw [ab_map_neg, ← h02, ab_neg_zero]
      dh_in_im_dv := ⟨(K.obj 1 0).neg a10, hdv_eq⟩
    }
    exact ⟨Quot.mk _ x01, x01, (K.obj 1 0).neg a10, x20, rfl, rfl, hdv_eq, hx20_eq⟩
  · rintro ⟨z, x01, x10, x20', _, hw, hdv, hdh⟩
    rw [hw]
    refine Quot.sound ⟨(K.obj 1 0).neg x10, (K.obj 0 1).neg x01.val, ?_, ?_, ?_⟩
    · dsimp only
      rw [hdh, ab_map_neg, ab_add_right_neg]
    · dsimp only
      rw [(K.obj 1 1).zero_add, ab_map_neg, ab_neg_neg, ab_map_neg, hdv, ab_add_right_neg]
    · dsimp only
      rw [(K.obj 0 2).zero_add, ab_map_neg, x01.dv_eq, ab_neg_zero]

/-! ### Group operations on `H1Tot`, `E2_10`, `E2_01` for Part 2 -/

private def zeroH1Tot (K : FirstQuadBicomplex) : H1Tot K :=
  Quot.mk _ {
    x10 := (K.obj 1 0).zero
    x01 := (K.obj 0 1).zero
    dh10_eq := ab_map_zero _
    cross_eq := by rw [ab_map_zero, ab_map_zero]
    dv01_eq := ab_map_zero _
  }

private def negH1Tot (K : FirstQuadBicomplex) : H1Tot K → H1Tot K :=
  Quot.lift
    (fun z => Quot.mk _ {
      x10 := (K.obj 1 0).neg z.x10
      x01 := (K.obj 0 1).neg z.x01
      dh10_eq := by rw [ab_map_neg, z.dh10_eq, ab_neg_zero]
      cross_eq := by rw [ab_map_neg, ab_map_neg, z.cross_eq]
      dv01_eq := by rw [ab_map_neg, z.dv01_eq, ab_neg_zero]
    })
    (fun z z' ⟨a, ha1, ha2⟩ => Quot.sound ⟨(K.obj 0 0).neg a,
      by dsimp only; rw [ha1, ab_neg_add, ab_map_neg],
      by dsimp only; rw [ha2, ab_neg_add, ab_map_neg]⟩)

private theorem addH1Tot_zero (K : FirstQuadBicomplex) (x : H1Tot K) :
    addH1Tot K x (zeroH1Tot K) = x := by
  induction x using Quot.ind with | _ z =>
  refine Quot.sound ⟨(K.obj 0 0).zero, ?_, ?_⟩
  · dsimp only; rw [(K.obj 1 0).add_zero, ab_map_zero, (K.obj 1 0).add_zero]
  · dsimp only; rw [(K.obj 0 1).add_zero, ab_map_zero, (K.obj 0 1).add_zero]

private theorem addH1Tot_left_neg (K : FirstQuadBicomplex) (x : H1Tot K) :
    addH1Tot K (negH1Tot K x) x = zeroH1Tot K := by
  induction x using Quot.ind with | _ z =>
  refine Quot.sound ⟨(K.obj 0 0).zero, ?_, ?_⟩
  · dsimp only; rw [(K.obj 1 0).add_left_neg, ab_map_zero, (K.obj 1 0).add_zero]
  · dsimp only; rw [(K.obj 0 1).add_left_neg, ab_map_zero, (K.obj 0 1).add_zero]

private theorem addH1Tot_assoc (K : FirstQuadBicomplex) (x y z : H1Tot K) :
    addH1Tot K (addH1Tot K x y) z = addH1Tot K x (addH1Tot K y z) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  induction z using Quot.ind with | _ c =>
  refine Quot.sound ⟨(K.obj 0 0).zero, ?_, ?_⟩
  · dsimp only; rw [ab_map_zero, (K.obj 1 0).add_zero, (K.obj 1 0).add_assoc]
  · dsimp only; rw [ab_map_zero, (K.obj 0 1).add_zero, (K.obj 0 1).add_assoc]

private theorem addE2_01_zero (K : FirstQuadBicomplex) (z : E2_01 K) :
    addE2_01 K z (zeroE2_01 K) = z := by
  induction z using Quot.ind with | _ x =>
  refine Quot.sound ⟨(K.obj 0 0).zero, ?_⟩
  dsimp only; rw [(K.obj 0 1).add_zero, ab_map_zero, (K.obj 0 1).add_zero]

private theorem addE2_10_zero (K : FirstQuadBicomplex) (y : E2_10 K) :
    addE2_10 K y (zeroE2_10 K) = y := by
  induction y using Quot.ind with | _ x =>
  refine Quot.sound ⟨(K.obj 0 0).zero, ab_map_zero _, ?_⟩
  dsimp only; rw [(K.obj 1 0).add_zero, ab_map_zero, (K.obj 1 0).add_zero]

private theorem addE2_10_right_neg (K : FirstQuadBicomplex) (x : Z_E2_10 K) :
    addE2_10 K (Quot.mk _ x) (Quot.mk _ {
      val := (K.obj 1 0).neg x.val
      dv_eq := by rw [ab_map_neg, x.dv_eq, ab_neg_zero]
      dh_eq := by rw [ab_map_neg, x.dh_eq, ab_neg_zero]
    }) = zeroE2_10 K := by
  refine Quot.sound ⟨(K.obj 0 0).zero, ab_map_zero _, ?_⟩
  dsimp only; rw [ab_add_right_neg, ab_map_zero, (K.obj 1 0).add_zero]

private theorem eStar1_add {K : FirstQuadBicomplex} (R : SectionRetraction K) (x y : H1Tot K) :
    eStar1 R (addH1Tot K x y) = addE2_10 K (eStar1 R x) (eStar1 R y) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  refine Quot.sound ⟨(K.obj 0 0).zero, ab_map_zero _, ?_⟩
  dsimp only
  rw [R.e1_add (a.x10, a.x01) (b.x10, b.x01), ab_map_zero, (K.obj 1 0).add_zero]

private theorem eStar1_zero {K : FirstQuadBicomplex} (R : SectionRetraction K) :
    eStar1 R (zeroH1Tot K) = zeroE2_10 K := by
  have h := R.e1_retr { val := (K.obj 1 0).zero, dv_eq := ab_map_zero _, dh_eq := ab_map_zero _ }
  refine Quot.sound ⟨(K.obj 0 0).zero, ab_map_zero _, ?_⟩
  dsimp only
  rw [h, ab_map_zero, (K.obj 1 0).add_zero]

private theorem eStar1_neg {K : FirstQuadBicomplex} (R : SectionRetraction K) (x : H1Tot K) :
    addE2_10 K (eStar1 R x) (eStar1 R (negH1Tot K x)) = zeroE2_10 K := by
  rw [← eStar1_add]
  have hcomm : addH1Tot K x (negH1Tot K x) = zeroH1Tot K := by
    induction x using Quot.ind with | _ z =>
    refine Quot.sound ⟨(K.obj 0 0).zero, ?_, ?_⟩
    · dsimp only; rw [ab_add_right_neg, ab_map_zero, (K.obj 1 0).add_zero]
    · dsimp only; rw [ab_add_right_neg, ab_map_zero, (K.obj 0 1).add_zero]
  rw [hcomm, eStar1_zero]

private theorem edge_neg {K : FirstQuadBicomplex} (x : H1Tot K) :
    addE2_01 K (edge K x) (edge K (negH1Tot K x)) = zeroE2_01 K := by
  rw [← part1_edge_add]
  have hcomm : addH1Tot K x (negH1Tot K x) = zeroH1Tot K := by
    induction x using Quot.ind with | _ z =>
    refine Quot.sound ⟨(K.obj 0 0).zero, ?_, ?_⟩
    · dsimp only; rw [ab_add_right_neg, ab_map_zero, (K.obj 1 0).add_zero]
    · dsimp only; rw [ab_add_right_neg, ab_map_zero, (K.obj 0 1).add_zero]
  rw [hcomm]
  rfl

/-! ### Part 2: Section-induced vanishing of `d_2^{0,1}` and canonical splitting -/

private theorem part2_eStar2_inf2 (K : FirstQuadBicomplex) (R : SectionRetraction K) (w : E2_20 K) :
    eStar2 R (inf2 K w) = w := by
  induction w using Quot.ind with | _ x =>
  refine Quot.sound ⟨(K.obj 1 0).zero, ab_map_zero _, ?_⟩
  dsimp only
  rw [R.e2_retr x, ab_map_zero, (K.obj 2 0).add_zero]

private theorem part2_inf2_inj (K : FirstQuadBicomplex) (R : SectionRetraction K)
    (w1 w2 : E2_20 K) (h : inf2 K w1 = inf2 K w2) : w1 = w2 := by
  have h2 := congrArg (eStar2 R) h
  rw [part2_eStar2_inf2, part2_eStar2_inf2] at h2
  exact h2

private theorem part2_d2_zero (K : FirstQuadBicomplex) (R : SectionRetraction K) (z : E2_01 K) :
    d2Rel K z (zeroE2_20 K) := by
  rcases part1_d2_total_unique K z with ⟨w, hw, _⟩
  have hinf : inf2 K w = zeroH2Tot K := (part1_exact_E2_20 K w).2 ⟨z, hw⟩
  have hinf0 : inf2 K (zeroE2_20 K) = zeroH2Tot K := rfl
  have hw0 : w = zeroE2_20 K := part2_inf2_inj K R w (zeroE2_20 K) (hinf.trans hinf0.symm)
  rw [← hw0]
  exact hw

private theorem part2_edge_surj (K : FirstQuadBicomplex) (R : SectionRetraction K) (z : E2_01 K) :
    ∃ x : H1Tot K, edge K x = z :=
  (part1_exact_E2_01 K z).1 (part2_d2_zero K R z)

private theorem part2_eStar1_inf1 (K : FirstQuadBicomplex) (R : SectionRetraction K) (y : E2_10 K) :
    eStar1 R (inf1 K y) = y := by
  induction y using Quot.ind with | _ x =>
  refine Quot.sound ⟨(K.obj 0 0).zero, ab_map_zero _, ?_⟩
  dsimp only
  rw [R.e1_retr x, ab_map_zero, (K.obj 1 0).add_zero]

private theorem part2_unique_lift (K : FirstQuadBicomplex) (R : SectionRetraction K) (z : E2_01 K) :
    ∃ x : H1Tot K,
      edge K x = z ∧ eStar1 R x = zeroE2_10 K ∧
      ∀ x' : H1Tot K, edge K x' = z → eStar1 R x' = zeroE2_10 K → x' = x := by
  rcases part2_edge_surj K R z with ⟨x0, hx0⟩
  let x := addH1Tot K x0 (negH1Tot K (inf1 K (eStar1 R x0)))
  refine ⟨x, ?_, ?_, ?_⟩
  · dsimp only [x]
    rw [part1_edge_add, hx0]
    have hedge_inf : edge K (negH1Tot K (inf1 K (eStar1 R x0))) = zeroE2_01 K := by
      have h := edge_neg (inf1 K (eStar1 R x0))
      have h0 : edge K (inf1 K (eStar1 R x0)) = zeroE2_01 K :=
        (part1_exact_H1 K _).2 ⟨eStar1 R x0, rfl⟩
      rw [h0] at h
      have hzero_add : ∀ u : E2_01 K, addE2_01 K (zeroE2_01 K) u = u := by
        intro u; induction u using Quot.ind with | _ u =>
        refine Quot.sound ⟨(K.obj 0 0).zero, ?_⟩
        dsimp only; rw [(K.obj 0 1).zero_add, ab_map_zero, (K.obj 0 1).add_zero]
      rw [hzero_add] at h
      exact h
    rw [hedge_inf, addE2_01_zero]
  · dsimp only [x]
    rw [eStar1_add]
    have he := eStar1_neg R (inf1 K (eStar1 R x0))
    rw [part2_eStar1_inf1] at he
    exact he
  · intro x' hx' he'
    let d := addH1Tot K x' (negH1Tot K x)
    have hd_edge : edge K d = zeroE2_01 K := by
      dsimp only [d]
      rw [part1_edge_add, hx']
      have h := edge_neg x
      have hx_edge : edge K x = z := by
        dsimp only [x]
        rw [part1_edge_add, hx0]
        have hedge_inf : edge K (negH1Tot K (inf1 K (eStar1 R x0))) = zeroE2_01 K := by
          have h1 := edge_neg (inf1 K (eStar1 R x0))
          have h0 : edge K (inf1 K (eStar1 R x0)) = zeroE2_01 K :=
            (part1_exact_H1 K _).2 ⟨eStar1 R x0, rfl⟩
          rw [h0] at h1
          have hzero_add : ∀ u : E2_01 K, addE2_01 K (zeroE2_01 K) u = u := by
            intro u; induction u using Quot.ind with | _ u =>
            refine Quot.sound ⟨(K.obj 0 0).zero, ?_⟩
            dsimp only; rw [(K.obj 0 1).zero_add, ab_map_zero, (K.obj 0 1).add_zero]
          rw [hzero_add] at h1
          exact h1
        rw [hedge_inf, addE2_01_zero]
      rw [hx_edge] at h
      exact h
    rcases (part1_exact_H1 K d).1 hd_edge with ⟨y, hy⟩
    have hy0 : y = zeroE2_10 K := by
      have h1 := congrArg (eStar1 R) hy
      rw [part2_eStar1_inf1] at h1
      rw [h1]
      dsimp only [d]
      rw [eStar1_add, he']
      have he_x : eStar1 R x = zeroE2_10 K := by
        dsimp only [x]
        rw [eStar1_add]
        have he1 := eStar1_neg R (inf1 K (eStar1 R x0))
        rw [part2_eStar1_inf1] at he1
        exact he1
      have he_neg := eStar1_neg R x
      rw [he_x] at he_neg
      exact he_neg
    have hd0 : d = zeroH1Tot K := by
      rw [← hy, hy0]
      rfl
    have hcalc : x' = addH1Tot K d x := by
      dsimp only [d]
      rw [addH1Tot_assoc, addH1Tot_left_neg, addH1Tot_zero]
    rw [hcalc, hd0]
    induction x using Quot.ind with | _ z =>
    refine Quot.sound ⟨(K.obj 0 0).zero, ?_, ?_⟩
    · dsimp only; rw [(K.obj 1 0).zero_add, ab_map_zero, (K.obj 1 0).add_zero]
    · dsimp only; rw [(K.obj 0 1).zero_add, ab_map_zero, (K.obj 0 1).add_zero]

/-! ### Part 3: Elliptic curve Leray short exact sequence & splitting -/

private theorem part3 (D : EllipticLerayData) :
    (∀ x y : D.Ext1_S_H.carrier, ellipticInf D x = ellipticInf D y → x = y) ∧
    (∀ x y : D.Ext1_S_H.carrier,
      ellipticInf D (D.Ext1_S_H.add x y) = D.Ext1_G_piH.add (ellipticInf D x) (ellipticInf D y)) ∧
    (∀ x y : D.Ext1_G_piH.carrier,
      ellipticEdge D (D.Ext1_G_piH.add x y) = D.Hom_S_Hdual_H.add (ellipticEdge D x) (ellipticEdge D y)) ∧
    (∀ x : D.Ext1_G_piH.carrier,
      ellipticEdge D x = D.Hom_S_Hdual_H.zero ↔ ∃ y : D.Ext1_S_H.carrier, ellipticInf D y = x) ∧
    (∀ u : D.Hom_S_Hdual_H.carrier, ∃ x : D.Ext1_G_piH.carrier, ellipticEdge D x = u) ∧
    (∀ y : D.Ext1_S_H.carrier, ellipticSplit D (ellipticInf D y) = y) ∧
    (∀ u : D.Hom_S_Hdual_H.carrier, ∃ x : D.Ext1_G_piH.carrier,
      ellipticEdge D x = u ∧ ellipticSplit D x = D.Ext1_S_H.zero ∧
      ∀ x' : D.Ext1_G_piH.carrier,
        ellipticEdge D x' = u → ellipticSplit D x' = D.Ext1_S_H.zero → x' = x) := by
  have hE2_10_zero : D.E2_10_to_Ext1S (zeroE2_10 D.K) = D.Ext1_S_H.zero := by
    apply ab_add_left_cancel D.Ext1_S_H (a := D.E2_10_to_Ext1S (zeroE2_10 D.K))
    rw [← D.E2_10_map_add, addE2_10_zero, D.Ext1_S_H.add_zero]
  have hE2_01_zero : D.E2_01_to_HomS (zeroE2_01 D.K) = D.Hom_S_Hdual_H.zero := by
    apply ab_add_left_cancel D.Hom_S_Hdual_H (a := D.E2_01_to_HomS (zeroE2_01 D.K))
    rw [← D.E2_01_map_add, addE2_01_zero, D.Hom_S_Hdual_H.add_zero]
  have hExt1S_add : ∀ x y, D.Ext1S_to_E2_10 (D.Ext1_S_H.add x y) =
      addE2_10 D.K (D.Ext1S_to_E2_10 x) (D.Ext1S_to_E2_10 y) := by
    intro x y
    have h := congrArg D.Ext1S_to_E2_10
      (D.E2_10_map_add (D.Ext1S_to_E2_10 x) (D.Ext1S_to_E2_10 y))
    rw [D.E2_10_left_inv, D.E2_10_right_inv, D.E2_10_right_inv] at h
    exact h.symm
  have hExt1G_add : ∀ x y, D.Ext1G_to_H1Tot (D.Ext1_G_piH.add x y) =
      addH1Tot D.K (D.Ext1G_to_H1Tot x) (D.Ext1G_to_H1Tot y) := by
    intro x y
    have h := congrArg D.Ext1G_to_H1Tot
      (D.H1Tot_map_add (D.Ext1G_to_H1Tot x) (D.Ext1G_to_H1Tot y))
    rw [D.H1Tot_left_inv, D.H1Tot_right_inv, D.H1Tot_right_inv] at h
    exact h.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    dsimp only [ellipticInf] at h
    have h1 := congrArg D.Ext1G_to_H1Tot h
    rw [D.H1Tot_left_inv, D.H1Tot_left_inv] at h1
    have h2 := part1_inf1_inj D.K _ _ h1
    have h3 := congrArg D.E2_10_to_Ext1S h2
    rw [D.E2_10_right_inv, D.E2_10_right_inv] at h3
    exact h3
  · intro x y
    dsimp only [ellipticInf]
    rw [hExt1S_add, part1_inf1_add, D.H1Tot_map_add]
  · intro x y
    dsimp only [ellipticEdge]
    rw [hExt1G_add, part1_edge_add, D.E2_01_map_add]
  · intro x
    dsimp only [ellipticEdge, ellipticInf]
    constructor
    · intro h
      have h1 := congrArg D.HomS_to_E2_01 (h.trans hE2_01_zero.symm)
      rw [D.E2_01_left_inv, D.E2_01_left_inv] at h1
      rcases (part1_exact_H1 D.K (D.Ext1G_to_H1Tot x)).1 h1 with ⟨y, hy⟩
      refine ⟨D.E2_10_to_Ext1S y, ?_⟩
      rw [D.E2_10_left_inv, hy, D.H1Tot_right_inv]
    · rintro ⟨y, rfl⟩
      rw [D.H1Tot_left_inv]
      have h := (part1_exact_H1 D.K (inf1 D.K (D.Ext1S_to_E2_10 y))).2 ⟨D.Ext1S_to_E2_10 y, rfl⟩
      rw [h, hE2_01_zero]
  · intro u
    rcases part2_edge_surj D.K D.sectionRetr (D.HomS_to_E2_01 u) with ⟨x, hx⟩
    refine ⟨D.H1Tot_to_Ext1G x, ?_⟩
    dsimp only [ellipticEdge]
    rw [D.H1Tot_left_inv, hx, D.E2_01_right_inv]
  · intro y
    dsimp only [ellipticSplit, ellipticInf]
    rw [D.H1Tot_left_inv, part2_eStar1_inf1, D.E2_10_right_inv]
  · intro u
    rcases part2_unique_lift D.K D.sectionRetr (D.HomS_to_E2_01 u) with ⟨x, hxe, hxs, hxuniq⟩
    refine ⟨D.H1Tot_to_Ext1G x, ?_, ?_, ?_⟩
    · dsimp only [ellipticEdge]
      rw [D.H1Tot_left_inv, hxe, D.E2_01_right_inv]
    · dsimp only [ellipticSplit]
      rw [D.H1Tot_left_inv, hxs, hE2_10_zero]
    · intro x' hx'e hx's
      dsimp only [ellipticEdge] at hx'e
      dsimp only [ellipticSplit] at hx's
      have h1 := congrArg D.HomS_to_E2_01 hx'e
      rw [D.E2_01_left_inv] at h1
      have h2 := congrArg D.Ext1S_to_E2_10 (hx's.trans hE2_10_zero.symm)
      rw [D.E2_10_left_inv, D.E2_10_left_inv] at h2
      have h3 := hxuniq (D.Ext1G_to_H1Tot x') h1 h2
      have h4 := congrArg D.H1Tot_to_Ext1G h3
      rw [D.H1Tot_right_inv] at h4
      exact h4

/-! ### Part 4: Concrete non-degenerate split witness (`ellipticProductBicomplex`) -/

private def productRetr : SectionRetraction ellipticProductBicomplex where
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

private theorem part4 :
    Nonempty (SectionRetraction ellipticProductBicomplex) ∧
    (∃ y : E2_10 ellipticProductBicomplex, y ≠ zeroE2_10 ellipticProductBicomplex) ∧
    (∃ z1 z2 : E2_01 ellipticProductBicomplex,
      z1 ≠ zeroE2_01 ellipticProductBicomplex ∧
      z2 ≠ zeroE2_01 ellipticProductBicomplex ∧
      z1 ≠ z2) ∧
    (∃ w : E2_20 ellipticProductBicomplex, w ≠ zeroE2_20 ellipticProductBicomplex) := by
  refine ⟨⟨productRetr⟩, ?_, ?_, ?_⟩
  · refine ⟨Quot.mk _ { val := (1 : Int), dv_eq := rfl, dh_eq := rfl }, ?_⟩
    intro h
    rcases (quot_eq_iff (equiv_B_E2_10Rel ellipticProductBicomplex)).1 h with ⟨_, _, h0⟩
    change (0 : Int) = Int.add 1 0 at h0
    exact absurd h0 (by decide)
  · refine ⟨Quot.mk _ { val := ((1 : Int), (0 : Int)), dv_eq := rfl, dh_in_im_dv := ⟨(0 : Int), rfl⟩ },
      Quot.mk _ { val := ((0 : Int), (1 : Int)), dv_eq := rfl, dh_in_im_dv := ⟨(0 : Int), rfl⟩ }, ?_, ?_, ?_⟩
    · intro h
      rcases (quot_eq_iff (equiv_B_E2_01Rel ellipticProductBicomplex)).1 h with ⟨_, h0⟩
      have h1 := congrArg Prod.fst h0
      change (0 : Int) = 1 + 0 at h1
      exact absurd h1 (by decide)
    · intro h
      rcases (quot_eq_iff (equiv_B_E2_01Rel ellipticProductBicomplex)).1 h with ⟨_, h0⟩
      have h1 := congrArg Prod.snd h0
      change (0 : Int) = 1 + 0 at h1
      exact absurd h1 (by decide)
    · intro h
      rcases (quot_eq_iff (equiv_B_E2_01Rel ellipticProductBicomplex)).1 h with ⟨_, h0⟩
      have h1 := congrArg Prod.fst h0
      change (0 : Int) = 1 + 0 at h1
      exact absurd h1 (by decide)
  · refine ⟨Quot.mk _ { val := (1 : Int), dv_eq := rfl, dh_eq := rfl }, ?_⟩
    intro h
    rcases (quot_eq_iff (equiv_B_E2_20Rel ellipticProductBicomplex)).1 h with ⟨_, _, h0⟩
    change (0 : Int) = Int.add 1 0 at h0
    exact absurd h0 (by decide)

/-! ### Part 5: Concrete non-split witness without section (`twistedBicomplex`) -/

private theorem part5 :
    (∃ (z : E2_01 twistedBicomplex) (w : E2_20 twistedBicomplex),
      d2Rel twistedBicomplex z w ∧
      w ≠ zeroE2_20 twistedBicomplex ∧
      ∀ x : H1Tot twistedBicomplex, edge twistedBicomplex x ≠ z) ∧
    (SectionRetraction twistedBicomplex → False) := by
  let x01 : Z_E2_01 twistedBicomplex := {
    val := (1 : Int)
    dv_eq := rfl
    dh_in_im_dv := ⟨(1 : Int), rfl⟩
  }
  let x20 : Z_E2_20 twistedBicomplex := {
    val := (1 : Int)
    dv_eq := rfl
    dh_eq := rfl
  }
  let z : E2_01 twistedBicomplex := Quot.mk _ x01
  let w : E2_20 twistedBicomplex := Quot.mk _ x20
  have hd2 : d2Rel twistedBicomplex z w := ⟨x01, (1 : Int), x20, rfl, rfl, rfl, rfl⟩
  have hw_ne : w ≠ zeroE2_20 twistedBicomplex := by
    intro h
    rcases (quot_eq_iff (equiv_B_E2_20Rel twistedBicomplex)).1 h with ⟨a, hdv, ha⟩
    change a = (0 : Int) at hdv
    change (0 : Int) = Int.add 1 a at ha
    rw [hdv] at ha
    exact absurd ha (by decide)
  have hno_lift : ∀ x : H1Tot twistedBicomplex, edge twistedBicomplex x ≠ z := by
    intro x hx
    have hd2_0 : d2Rel twistedBicomplex z (zeroE2_20 twistedBicomplex) :=
      (part1_exact_E2_01 twistedBicomplex z).2 ⟨x, hx⟩
    rcases part1_d2_total_unique twistedBicomplex z with ⟨w0, _, huniq⟩
    exact hw_ne ((huniq w hd2).trans (huniq (zeroE2_20 twistedBicomplex) hd2_0).symm)
  refine ⟨⟨z, w, hd2, hw_ne, hno_lift⟩, ?_⟩
  intro R
  rcases part2_edge_surj twistedBicomplex R z with ⟨x, hx⟩
  exact hno_lift x hx

end OMA.P_mo_299070

theorem OMA.solution : type_of% @OMA.S_mo_299070.main :=
  ⟨fun K => ⟨OMA.P_mo_299070.part1_inf1_inj K, OMA.P_mo_299070.part1_inf1_add K,
      OMA.P_mo_299070.part1_edge_add K, OMA.P_mo_299070.part1_exact_H1 K,
      OMA.P_mo_299070.part1_d2_total_unique K, OMA.P_mo_299070.part1_d2_add K,
      OMA.P_mo_299070.part1_exact_E2_01 K, OMA.P_mo_299070.part1_exact_E2_20 K⟩,
   fun K R => ⟨OMA.P_mo_299070.part2_eStar2_inf2 K R, OMA.P_mo_299070.part2_inf2_inj K R,
      OMA.P_mo_299070.part2_d2_zero K R, OMA.P_mo_299070.part2_edge_surj K R,
      OMA.P_mo_299070.part2_eStar1_inf1 K R, OMA.P_mo_299070.part2_unique_lift K R⟩,
   OMA.P_mo_299070.part3,
   OMA.P_mo_299070.part4,
   OMA.P_mo_299070.part5⟩
