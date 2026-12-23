import OMAStatements.S_mo_495667

namespace OMA.S_mo_495667

/-! ### Section 1: Basic `CRing`, `CRingHom`, `ringSum`, `ringPow`, and `InFGIdeal` Lemmas -/

private lemma cr_add_zero (R : CRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private lemma cr_add_neg (R : CRing) (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.neg_add]

private lemma cr_add_left_cancel (R : CRing) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (fun u => R.add (R.neg a) u) h
  rw [← R.add_assoc, R.neg_add, R.zero_add, ← R.add_assoc, R.neg_add, R.zero_add] at h1
  exact h1

private lemma cr_eq_neg_of_add_eq_zero (R : CRing) {a b : R.Carrier}
    (h : R.add a b = R.zero) : b = R.neg a := by
  apply cr_add_left_cancel R (a := a)
  rw [h, cr_add_neg]

private lemma cr_neg_zero (R : CRing) : R.neg R.zero = R.zero :=
  (cr_eq_neg_of_add_eq_zero R (R.zero_add R.zero)).symm

private lemma cr_neg_neg (R : CRing) (a : R.Carrier) : R.neg (R.neg a) = a :=
  (cr_eq_neg_of_add_eq_zero R (R.neg_add a)).symm

private lemma cr_neg_add_distrib (R : CRing) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply cr_eq_neg_of_add_eq_zero R
  calc R.add (R.add a b) (R.add (R.neg a) (R.neg b))
      = R.add (R.add a (R.neg a)) (R.add b (R.neg b)) := by
          rw [R.add_assoc, ← R.add_assoc b, R.add_comm b (R.neg a), R.add_assoc (R.neg a),
            ← R.add_assoc]
    _ = R.zero := by rw [cr_add_neg, cr_add_neg, R.zero_add]

private lemma cr_sub_eq_zero_iff (R : CRing) (a b : R.Carrier) :
    R.add a (R.neg b) = R.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun u => R.add u b) h
    rw [R.add_assoc, R.neg_add, cr_add_zero, R.zero_add] at h1
    exact h1
  · intro h; rw [h, cr_add_neg]

private lemma cr_mul_zero (R : CRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply cr_add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, cr_add_zero]

private lemma cr_zero_mul (R : CRing) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, cr_mul_zero]

private lemma cr_mul_neg (R : CRing) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply cr_eq_neg_of_add_eq_zero R
  rw [← R.left_distrib, cr_add_neg, cr_mul_zero]

private lemma cr_neg_mul (R : CRing) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, cr_mul_neg, R.mul_comm]

private lemma cr_right_distrib (R : CRing) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private lemma cr_hom_map_neg {R S : CRing} (f : CRingHom R S) (a : R.Carrier) :
    f.toFun (R.neg a) = S.neg (f.toFun a) := by
  apply cr_eq_neg_of_add_eq_zero S
  rw [← f.map_add, cr_add_neg, f.map_zero]

private lemma cr_hom_map_ringSum {R S : CRing} (f : CRingHom R S) :
    ∀ (n : Nat) (g : Fin n → R.Carrier),
      f.toFun (ringSum R n g) = ringSum S n (fun k => f.toFun (g k))
  | 0, _ => f.map_zero
  | n + 1, g => by
    dsimp [ringSum]
    rw [f.map_add, cr_hom_map_ringSum f n (fun k => g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)]

private lemma cr_hom_map_ringPow {R S : CRing} (f : CRingHom R S) (x : R.Carrier) :
    ∀ (k : Nat), f.toFun (ringPow R x k) = ringPow S (f.toFun x) k
  | 0 => f.map_one
  | k + 1 => by
    dsimp [ringPow]
    rw [f.map_mul, cr_hom_map_ringPow f x k]

private lemma ideal_neg_mem {R : CRing} (I : Ideal R) {a : R.Carrier} (h : I.mem a) :
    I.mem (R.neg a) := by
  have h1 : R.neg a = R.mul (R.neg R.one) a := by
    rw [cr_neg_mul, R.one_mul]
  rw [h1]
  exact I.mul_mem_left (R.neg R.one) h

private lemma inFGIdeal_add (R : CRing) (gens : List R.Carrier) {a b : R.Carrier}
    (ha : InFGIdeal R gens a) (hb : InFGIdeal R gens b) : InFGIdeal R gens (R.add a b) := by
  induction ha with
  | zero => rw [R.zero_add]; exact hb
  | add_mul c g x hg _ ih =>
    rw [R.add_assoc]
    exact InFGIdeal.add_mul c g _ hg ih

private lemma inFGIdeal_mul_left (R : CRing) (gens : List R.Carrier) (d : R.Carrier) {a : R.Carrier}
    (ha : InFGIdeal R gens a) : InFGIdeal R gens (R.mul d a) := by
  induction ha with
  | zero => rw [cr_mul_zero]; exact InFGIdeal.zero
  | add_mul c g x hg _ ih =>
    rw [R.left_distrib, ← R.mul_assoc]
    exact InFGIdeal.add_mul (R.mul d c) g _ hg ih

private def fgIdeal (R : CRing) (gens : List R.Carrier) : Ideal R where
  mem := InFGIdeal R gens
  zero_mem := InFGIdeal.zero
  add_mem := fun ha hb => inFGIdeal_add R gens ha hb
  mul_mem_left := fun c _ ha => inFGIdeal_mul_left R gens c ha

private lemma inFGIdeal_map {R S : CRing} (f : CRingHom R S) (gens : List R.Carrier) {a : R.Carrier}
    (ha : InFGIdeal R gens a) : InFGIdeal S (gens.map f.toFun) (f.toFun a) := by
  induction ha with
  | zero => rw [f.map_zero]; exact InFGIdeal.zero
  | add_mul c g x hg _ ih =>
    rw [f.map_add, f.map_mul]
    exact InFGIdeal.add_mul (f.toFun c) (f.toFun g) (f.toFun x) (List.mem_map_of_mem hg) ih

/-! ### Section 2: Quotient Rings and Filtered Colimit Rings (Part 1) -/

private def quotRel (R : CRing) (I : Ideal R) (a b : R.Carrier) : Prop :=
  I.mem (R.add a (R.neg b))

private lemma quotRel_refl (R : CRing) (I : Ideal R) (a : R.Carrier) : quotRel R I a a := by
  dsimp [quotRel]; rw [cr_add_neg]; exact I.zero_mem

private lemma quotRel_symm (R : CRing) (I : Ideal R) {a b : R.Carrier}
    (h : quotRel R I a b) : quotRel R I b a := by
  dsimp [quotRel] at h ⊢
  have h1 := ideal_neg_mem I h
  rw [cr_neg_add_distrib, cr_neg_neg, R.add_comm] at h1
  exact h1

private lemma quotRel_trans (R : CRing) (I : Ideal R) {a b c : R.Carrier}
    (hab : quotRel R I a b) (hbc : quotRel R I b c) : quotRel R I a c := by
  dsimp [quotRel] at hab hbc ⊢
  have h1 := I.add_mem hab hbc
  have heq : R.add (R.add a (R.neg b)) (R.add b (R.neg c)) = R.add a (R.neg c) := by
    rw [R.add_assoc, ← R.add_assoc (R.neg b), R.neg_add, R.zero_add]
  rw [heq] at h1
  exact h1

private lemma quot_mk_eq_iff (R : CRing) (I : Ideal R) (a b : R.Carrier) :
    Quot.mk (quotRel R I) a = Quot.mk (quotRel R I) b ↔ quotRel R I a b := by
  constructor
  · intro h
    let P : Quot (quotRel R I) → Prop :=
      Quot.lift (fun x => quotRel R I a x)
        (fun x y hxy => propext ⟨fun hax => quotRel_trans R I hax hxy,
          fun hay => quotRel_trans R I hay (quotRel_symm R I hxy)⟩)
    have hp : P (Quot.mk (quotRel R I) a) := quotRel_refl R I a
    rw [h] at hp
    exact hp
  · exact Quot.sound

private def quotRing (R : CRing) (I : Ideal R) : CRing where
  Carrier := Quot (quotRel R I)
  zero := Quot.mk (quotRel R I) R.zero
  one := Quot.mk (quotRel R I) R.one
  add := Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk (quotRel R I) (R.add a b))
      (fun b1 b2 hb => Quot.sound (by
        dsimp [quotRel] at hb ⊢
        rw [cr_neg_add_distrib]
        have heq : R.add (R.add a b1) (R.add (R.neg a) (R.neg b2)) = R.add b1 (R.neg b2) := by
          rw [R.add_assoc, ← R.add_assoc b1, R.add_comm b1 (R.neg a), R.add_assoc (R.neg a),
            ← R.add_assoc, cr_add_neg, R.zero_add]
        rw [heq]; exact hb)))
    (fun a1 a2 ha => funext fun q => by
      induction q using Quot.ind with
      | _ b =>
        apply Quot.sound
        dsimp [quotRel] at ha ⊢
        rw [cr_neg_add_distrib]
        have heq : R.add (R.add a1 b) (R.add (R.neg a2) (R.neg b)) = R.add a1 (R.neg a2) := by
          rw [R.add_assoc, ← R.add_assoc b, R.add_comm b (R.neg a2), R.add_assoc (R.neg a2),
            ← R.add_assoc, R.add_assoc a1, cr_add_neg, cr_add_zero]
        rw [heq]; exact ha)
  neg := Quot.lift (fun a => Quot.mk (quotRel R I) (R.neg a))
    (fun a1 a2 ha => Quot.sound (by
      dsimp [quotRel] at ha ⊢
      have h1 := ideal_neg_mem I ha
      rw [cr_neg_add_distrib] at h1
      exact h1))
  mul := Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk (quotRel R I) (R.mul a b))
      (fun b1 b2 hb => Quot.sound (by
        dsimp [quotRel] at hb ⊢
        rw [← cr_mul_neg, ← R.left_distrib]
        exact I.mul_mem_left a hb)))
    (fun a1 a2 ha => funext fun q => by
      induction q using Quot.ind with
      | _ b =>
        apply Quot.sound
        dsimp [quotRel] at ha ⊢
        rw [← cr_neg_mul, ← cr_right_distrib, R.mul_comm]
        exact I.mul_mem_left b ha)
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) (R.add_assoc a b c)
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (R.add_comm a b)
  zero_add := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (R.zero_add a)
  neg_add := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (R.neg_add a)
  mul_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) (R.mul_assoc a b c)
  mul_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (R.mul_comm a b)
  one_mul := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (R.one_mul a)
  left_distrib := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) (R.left_distrib a b c)

private def quotProj (R : CRing) (I : Ideal R) : CRingHom R (quotRing R I) where
  toFun := Quot.mk (quotRel R I)
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

private lemma isQuotRing_quot (R : CRing) (I : Ideal R) :
    IsQuotRing R I (quotRing R I) (quotProj R I) where
  surj := fun q => by
    induction q using Quot.ind with
    | _ r => exact ⟨r, rfl⟩
  ker_iff := fun r => by
    dsimp [quotProj, quotRing]
    rw [quot_mk_eq_iff]
    dsimp [quotRel]
    rw [cr_neg_zero, cr_add_zero]

private def quotLift {R T : CRing} (I : Ideal R) (f : CRingHom R T)
    (hf : ∀ r : R.Carrier, I.mem r → f.toFun r = T.zero) : CRingHom (quotRing R I) T where
  toFun := Quot.lift f.toFun (fun a b hab => by
    have h0 := hf _ hab
    rw [f.map_add, cr_hom_map_neg] at h0
    exact (cr_sub_eq_zero_iff T _ _).mp h0)
  map_zero := f.map_zero
  map_one := f.map_one
  map_add := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact f.map_add a b
  map_mul := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact f.map_mul a b

/-! ### Filtered Colimit Ring Construction -/

private def colimRel {J : DirectedPoset} (S : DirectedRingSys J)
    (u v : Sigma (fun i : J.Idx => (S.ring i).Carrier)) : Prop :=
  ∃ (k : J.Idx) (hik : J.le u.1 k) (hjk : J.le v.1 k),
    (S.trans hik).toFun u.2 = (S.trans hjk).toFun v.2

private lemma colimRel_refl {J : DirectedPoset} (S : DirectedRingSys J)
    (u : Sigma (fun i : J.Idx => (S.ring i).Carrier)) : colimRel S u u :=
  ⟨u.1, J.le_refl u.1, J.le_refl u.1, rfl⟩

private lemma colimRel_symm {J : DirectedPoset} (S : DirectedRingSys J)
    {u v : Sigma (fun i : J.Idx => (S.ring i).Carrier)}
    (h : colimRel S u v) : colimRel S v u := by
  rcases h with ⟨k, hik, hjk, heq⟩
  exact ⟨k, hjk, hik, heq.symm⟩

private lemma colimRel_trans {J : DirectedPoset} (S : DirectedRingSys J)
    {u v w : Sigma (fun i : J.Idx => (S.ring i).Carrier)}
    (h1 : colimRel S u v) (h2 : colimRel S v w) : colimRel S u w := by
  rcases h1 with ⟨k1, h1u, h1v, heq1⟩
  rcases h2 with ⟨k2, h2v, h2w, heq2⟩
  let k := J.upper k1 k2
  have hk1 : J.le k1 k := J.le_upper_left k1 k2
  have hk2 : J.le k2 k := J.le_upper_right k1 k2
  refine ⟨k, J.le_trans h1u hk1, J.le_trans h2w hk2, ?_⟩
  rw [← S.trans_comp h1u hk1, heq1, S.trans_comp h1v hk1,
    ← S.trans_comp h2v hk2, heq2, S.trans_comp h2w hk2]

private lemma colim_mk_eq_iff {J : DirectedPoset} (S : DirectedRingSys J)
    (u v : Sigma (fun i : J.Idx => (S.ring i).Carrier)) :
    Quot.mk (colimRel S) u = Quot.mk (colimRel S) v ↔ colimRel S u v := by
  constructor
  · intro h
    let P : Quot (colimRel S) → Prop :=
      Quot.lift (fun x => colimRel S u x)
        (fun x y hxy => propext ⟨fun hux => colimRel_trans S hux hxy,
          fun huy => colimRel_trans S huy (colimRel_symm S hxy)⟩)
    have hp : P (Quot.mk (colimRel S) u) := colimRel_refl S u
    rw [h] at hp
    exact hp
  · exact Quot.sound

private def colimRing {J : DirectedPoset} (S : DirectedRingSys J) : CRing where
  Carrier := Quot (colimRel S)
  zero := Quot.mk (colimRel S) ⟨J.base, (S.ring J.base).zero⟩
  one := Quot.mk (colimRel S) ⟨J.base, (S.ring J.base).one⟩
  add := Quot.lift
    (fun u => Quot.lift
      (fun v => Quot.mk (colimRel S) ⟨J.upper u.1 v.1,
        (S.ring (J.upper u.1 v.1)).add
          ((S.trans (J.le_upper_left u.1 v.1)).toFun u.2)
          ((S.trans (J.le_upper_right u.1 v.1)).toFun v.2)⟩)
      (fun v1 v2 hv => Quot.sound (by
        rcases hv with ⟨k, h1k, h2k, heq⟩
        let m1 := J.upper u.1 v1.1
        let m2 := J.upper u.1 v2.1
        let m := J.upper (J.upper m1 m2) k
        have hm1 : J.le m1 m := J.le_trans (J.le_upper_left m1 m2) (J.le_upper_left _ k)
        have hm2 : J.le m2 m := J.le_trans (J.le_upper_right m1 m2) (J.le_upper_left _ k)
        have hkm : J.le k m := J.le_upper_right _ k
        refine ⟨m, hm1, hm2, ?_⟩
        rw [(S.trans hm1).map_add, (S.trans hm2).map_add,
          S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp]
        congr 1
        rw [← S.trans_comp h1k hkm, heq, S.trans_comp h2k hkm])))
    (fun u1 u2 hu => funext fun q => by
      induction q using Quot.ind with
      | _ v =>
        apply Quot.sound
        rcases hu with ⟨k, h1k, h2k, heq⟩
        let m1 := J.upper u1.1 v.1
        let m2 := J.upper u2.1 v.1
        let m := J.upper (J.upper m1 m2) k
        have hm1 : J.le m1 m := J.le_trans (J.le_upper_left m1 m2) (J.le_upper_left _ k)
        have hm2 : J.le m2 m := J.le_trans (J.le_upper_right m1 m2) (J.le_upper_left _ k)
        have hkm : J.le k m := J.le_upper_right _ k
        refine ⟨m, hm1, hm2, ?_⟩
        rw [(S.trans hm1).map_add, (S.trans hm2).map_add,
          S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp]
        congr 1
        rw [← S.trans_comp h1k hkm, heq, S.trans_comp h2k hkm])
  neg := Quot.lift (fun u => Quot.mk (colimRel S) ⟨u.1, (S.ring u.1).neg u.2⟩)
    (fun u1 u2 hu => Quot.sound (by
      rcases hu with ⟨k, h1k, h2k, heq⟩
      refine ⟨k, h1k, h2k, ?_⟩
      rw [cr_hom_map_neg, cr_hom_map_neg, heq]))
  mul := Quot.lift
    (fun u => Quot.lift
      (fun v => Quot.mk (colimRel S) ⟨J.upper u.1 v.1,
        (S.ring (J.upper u.1 v.1)).mul
          ((S.trans (J.le_upper_left u.1 v.1)).toFun u.2)
          ((S.trans (J.le_upper_right u.1 v.1)).toFun v.2)⟩)
      (fun v1 v2 hv => Quot.sound (by
        rcases hv with ⟨k, h1k, h2k, heq⟩
        let m1 := J.upper u.1 v1.1
        let m2 := J.upper u.1 v2.1
        let m := J.upper (J.upper m1 m2) k
        have hm1 : J.le m1 m := J.le_trans (J.le_upper_left m1 m2) (J.le_upper_left _ k)
        have hm2 : J.le m2 m := J.le_trans (J.le_upper_right m1 m2) (J.le_upper_left _ k)
        have hkm : J.le k m := J.le_upper_right _ k
        refine ⟨m, hm1, hm2, ?_⟩
        rw [(S.trans hm1).map_mul, (S.trans hm2).map_mul,
          S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp]
        congr 1
        rw [← S.trans_comp h1k hkm, heq, S.trans_comp h2k hkm])))
    (fun u1 u2 hu => funext fun q => by
      induction q using Quot.ind with
      | _ v =>
        apply Quot.sound
        rcases hu with ⟨k, h1k, h2k, heq⟩
        let m1 := J.upper u1.1 v.1
        let m2 := J.upper u2.1 v.1
        let m := J.upper (J.upper m1 m2) k
        have hm1 : J.le m1 m := J.le_trans (J.le_upper_left m1 m2) (J.le_upper_left _ k)
        have hm2 : J.le m2 m := J.le_trans (J.le_upper_right m1 m2) (J.le_upper_left _ k)
        have hkm : J.le k m := J.le_upper_right _ k
        refine ⟨m, hm1, hm2, ?_⟩
        rw [(S.trans hm1).map_mul, (S.trans hm2).map_mul,
          S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp]
        congr 1
        rw [← S.trans_comp h1k hkm, heq, S.trans_comp h2k hkm])
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ u =>
    induction y using Quot.ind with | _ v =>
    induction z using Quot.ind with | _ w =>
    apply Quot.sound
    let m1 := J.upper (J.upper u.1 v.1) w.1
    let m2 := J.upper u.1 (J.upper v.1 w.1)
    let m := J.upper m1 m2
    refine ⟨m, J.le_upper_left m1 m2, J.le_upper_right m1 m2, ?_⟩
    dsimp only
    simp only [CRingHom.map_add, S.trans_comp]
    exact (S.ring m).add_assoc _ _ _
  add_comm := fun x y => by
    induction x using Quot.ind with | _ u =>
    induction y using Quot.ind with | _ v =>
    apply Quot.sound
    let m1 := J.upper u.1 v.1
    let m2 := J.upper v.1 u.1
    let m := J.upper m1 m2
    refine ⟨m, J.le_upper_left m1 m2, J.le_upper_right m1 m2, ?_⟩
    rw [(S.trans _).map_add, (S.trans _).map_add,
      S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp]
    exact (S.ring m).add_comm _ _
  zero_add := fun x => by
    induction x using Quot.ind with | _ u =>
    apply Quot.sound
    let m := J.upper J.base u.1
    refine ⟨m, J.le_refl m, J.le_upper_right J.base u.1, ?_⟩
    rw [S.trans_id, (S.trans _).map_zero, (S.ring m).zero_add]
  neg_add := fun x => by
    induction x using Quot.ind with | _ u =>
    apply Quot.sound
    let m := J.upper (J.upper u.1 u.1) J.base
    refine ⟨m, J.le_upper_left _ J.base, J.le_upper_right _ J.base, ?_⟩
    dsimp only
    simp only [CRingHom.map_add, CRingHom.map_zero, cr_hom_map_neg, S.trans_comp]
    exact (S.ring m).neg_add _
  mul_assoc := fun x y z => by
    induction x using Quot.ind with | _ u =>
    induction y using Quot.ind with | _ v =>
    induction z using Quot.ind with | _ w =>
    apply Quot.sound
    let m1 := J.upper (J.upper u.1 v.1) w.1
    let m2 := J.upper u.1 (J.upper v.1 w.1)
    let m := J.upper m1 m2
    refine ⟨m, J.le_upper_left m1 m2, J.le_upper_right m1 m2, ?_⟩
    dsimp only
    simp only [CRingHom.map_mul, S.trans_comp]
    exact (S.ring m).mul_assoc _ _ _
  mul_comm := fun x y => by
    induction x using Quot.ind with | _ u =>
    induction y using Quot.ind with | _ v =>
    apply Quot.sound
    let m1 := J.upper u.1 v.1
    let m2 := J.upper v.1 u.1
    let m := J.upper m1 m2
    refine ⟨m, J.le_upper_left m1 m2, J.le_upper_right m1 m2, ?_⟩
    rw [(S.trans _).map_mul, (S.trans _).map_mul,
      S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp]
    exact (S.ring m).mul_comm _ _
  one_mul := fun x => by
    induction x using Quot.ind with | _ u =>
    apply Quot.sound
    let m := J.upper J.base u.1
    refine ⟨m, J.le_refl m, J.le_upper_right J.base u.1, ?_⟩
    rw [S.trans_id, (S.trans _).map_one, (S.ring m).one_mul]
  left_distrib := fun x y z => by
    induction x using Quot.ind with | _ u =>
    induction y using Quot.ind with | _ v =>
    induction z using Quot.ind with | _ w =>
    apply Quot.sound
    let m1 := J.upper u.1 (J.upper v.1 w.1)
    let m2 := J.upper (J.upper u.1 v.1) (J.upper u.1 w.1)
    let m := J.upper m1 m2
    refine ⟨m, J.le_upper_left m1 m2, J.le_upper_right m1 m2, ?_⟩
    dsimp only
    simp only [CRingHom.map_mul, CRingHom.map_add, S.trans_comp]
    exact (S.ring m).left_distrib _ _ _

private def colimIn {J : DirectedPoset} (S : DirectedRingSys J) (i : J.Idx) :
    CRingHom (S.ring i) (colimRing S) where
  toFun := fun x => Quot.mk (colimRel S) ⟨i, x⟩
  map_zero := Quot.sound ⟨J.upper i J.base, J.le_upper_left i J.base, J.le_upper_right i J.base, by
    rw [(S.trans _).map_zero, (S.trans _).map_zero]⟩
  map_one := Quot.sound ⟨J.upper i J.base, J.le_upper_left i J.base, J.le_upper_right i J.base, by
    rw [(S.trans _).map_one, (S.trans _).map_one]⟩
  map_add := fun a b => Quot.sound ⟨J.upper i i, J.le_upper_left i i, J.le_refl _, by
    rw [(S.trans _).map_add, S.trans_id]⟩
  map_mul := fun a b => Quot.sound ⟨J.upper i i, J.le_upper_left i i, J.le_refl _, by
    rw [(S.trans _).map_mul, S.trans_id]⟩

private lemma isColimitRing_colim {J : DirectedPoset} (S : DirectedRingSys J) :
    IsColimitRing S (colimRing S) (colimIn S) where
  compat := fun {i j} h x => Quot.sound ⟨j, J.le_refl j, h, by rw [S.trans_id]⟩
  surj := fun a => by
    induction a using Quot.ind with
    | _ u => exact ⟨u.1, u.2, rfl⟩
  ker_eq := fun x y h => (colim_mk_eq_iff S _ _).mp h

private def colimLift {J : DirectedPoset} (S : DirectedRingSys J) (T : CRing)
    (f : ∀ i : J.Idx, CRingHom (S.ring i) T)
    (hcompat : ∀ {i j : J.Idx} (h : J.le i j) (x : (S.ring i).Carrier),
      (f j).toFun ((S.trans h).toFun x) = (f i).toFun x) :
    CRingHom (colimRing S) T where
  toFun := Quot.lift (fun u => (f u.1).toFun u.2) (fun u v huv => by
    rcases huv with ⟨k, hik, hjk, heq⟩
    rw [← hcompat hik u.2, heq, hcompat hjk v.2])
  map_zero := (f J.base).map_zero
  map_one := (f J.base).map_one
  map_add := fun x y => by
    induction x using Quot.ind with | _ u =>
    induction y using Quot.ind with | _ v =>
    dsimp [colimRing]
    rw [(f _).map_add, hcompat, hcompat]
  map_mul := fun x y => by
    induction x using Quot.ind with | _ u =>
    induction y using Quot.ind with | _ v =>
    dsimp [colimRing]
    rw [(f _).map_mul, hcompat, hcompat]

/-! ### Section 3: Lifting Finite Data & `InFGIdeal` Relations (Part 2) -/

private lemma lift_list {J : DirectedPoset} {S : DirectedRingSys J} {A : CRing}
    {inMap : ∀ i : J.Idx, CRingHom (S.ring i) A} (hcolim : IsColimitRing S A inMap)
    (l : List A.Carrier) :
    ∃ (i0 : J.Idx) (l0 : List (S.ring i0).Carrier), l0.map (inMap i0).toFun = l := by
  induction l with
  | nil => exact ⟨J.base, [], rfl⟩
  | cons a rest ih =>
    obtain ⟨i1, x1, hx1⟩ := hcolim.surj a
    obtain ⟨i2, l2, hl2⟩ := ih
    let k := J.upper i1 i2
    refine ⟨k, (S.trans (J.le_upper_left i1 i2)).toFun x1 ::
      l2.map (S.trans (J.le_upper_right i1 i2)).toFun, ?_⟩
    simp only [List.map_cons, List.map_map]
    rw [hcolim.compat (J.le_upper_left i1 i2) x1, hx1]
    congr 1
    rw [← hl2]
    apply List.map_congr_left
    intro y _
    exact hcolim.compat (J.le_upper_right i1 i2) y

private lemma inFGIdeal_lift {J : DirectedPoset} {S : DirectedRingSys J} {A : CRing}
    {inMap : ∀ i : J.Idx, CRingHom (S.ring i) A} (hcolim : IsColimitRing S A inMap)
    {i0 : J.Idx} (gens0 : List (S.ring i0).Carrier) {a : A.Carrier}
    (ha : InFGIdeal A (gens0.map (inMap i0).toFun) a) :
    ∀ (k : J.Idx) (h0k : J.le i0 k) (z : (S.ring k).Carrier),
      (inMap k).toFun z = a →
      ∃ (k' : J.Idx) (hkk' : J.le k k'),
        InFGIdeal (S.ring k') (gens0.map (S.trans (J.le_trans h0k hkk')).toFun)
          ((S.trans hkk').toFun z) := by
  induction ha with
  | zero =>
    intro k h0k z hz
    have hz0 : (inMap k).toFun z = (inMap k).toFun (S.ring k).zero := by
      rw [hz, (inMap k).map_zero]
    obtain ⟨k', hkk', hkk'2, heq⟩ := hcolim.ker_eq z (S.ring k).zero hz0
    refine ⟨k', hkk', ?_⟩
    rw [heq, (S.trans hkk'2).map_zero]
    exact InFGIdeal.zero
  | add_mul c g x hg hx ih =>
    intro k h0k z hz
    -- Extract g0 ∈ gens0 with inMap i0 g0 = g
    obtain ⟨g0, hg0_mem, hg0_eq⟩ := List.mem_map.mp hg
    -- Lift c to some index ic
    obtain ⟨ic, c0, hc0⟩ := hcolim.surj c
    -- Lift x to some index ix
    obtain ⟨ix, x0, hx0⟩ := hcolim.surj x
    let m := J.upper (J.upper k ic) ix
    have hkm : J.le k m := J.le_trans (J.le_upper_left k ic) (J.le_upper_left _ ix)
    have hicm : J.le ic m := J.le_trans (J.le_upper_right k ic) (J.le_upper_left _ ix)
    have hixm : J.le ix m := J.le_upper_right _ ix
    have h0m : J.le i0 m := J.le_trans h0k hkm
    -- Apply IH to x0 at m
    obtain ⟨m1, hmm1, hx_mem⟩ := ih m h0m ((S.trans hixm).toFun x0) (by rw [hcolim.compat, hx0])
    -- Now in S.ring m1, z and c0 * g0 + x0 have the same image in A
    let cm1 := (S.trans (J.le_trans hicm hmm1)).toFun c0
    let gm1 := (S.trans (J.le_trans h0m hmm1)).toFun g0
    let xm1 := (S.trans hmm1).toFun ((S.trans hixm).toFun x0)
    let zm1 := (S.trans (J.le_trans hkm hmm1)).toFun z
    have hsame : (inMap m1).toFun zm1 = (inMap m1).toFun ((S.ring m1).add ((S.ring m1).mul cm1 gm1) xm1) := by
      rw [(inMap m1).map_add, (inMap m1).map_mul, hcolim.compat, hz,
        hcolim.compat, hc0, hcolim.compat, hg0_eq, hcolim.compat, hcolim.compat, hx0]
    obtain ⟨k', hm1k', hm1k'2, heq⟩ := hcolim.ker_eq zm1 _ hsame
    refine ⟨k', J.le_trans (J.le_trans hkm hmm1) hm1k', ?_⟩
    rw [← S.trans_comp (J.le_trans hkm hmm1) hm1k', heq,
      (S.trans hm1k'2).map_add, (S.trans hm1k'2).map_mul]
    have hgm1 : (S.trans hm1k'2).toFun gm1 ∈
        gens0.map (S.trans (J.le_trans h0k (J.le_trans (J.le_trans hkm hmm1) hm1k'))).toFun := by
      dsimp [gm1]
      rw [S.trans_comp]
      exact List.mem_map_of_mem hg0_mem
    have hxm1 : InFGIdeal (S.ring k')
        (gens0.map (S.trans (J.le_trans h0k (J.le_trans (J.le_trans hkm hmm1) hm1k'))).toFun)
        ((S.trans hm1k'2).toFun xm1) := by
      have hmap := inFGIdeal_map (S.trans hm1k'2) _ hx_mem
      rw [List.map_map] at hmap
      have hlist : gens0.map ((S.trans hm1k'2).toFun ∘ (S.trans (J.le_trans h0m hmm1)).toFun) =
          gens0.map (S.trans (J.le_trans h0k (J.le_trans (J.le_trans hkm hmm1) hm1k'))).toFun := by
        apply List.map_congr_left
        intro y _
        exact S.trans_comp (J.le_trans h0m hmm1) hm1k'2 y
      rw [hlist] at hmap
      exact hmap
    exact InFGIdeal.add_mul _ _ _ hgm1 hxm1

private theorem part2_tail_colimit {J : DirectedPoset} (S : DirectedRingSys J)
    (A : CRing) (inMap : ∀ i : J.Idx, CRingHom (S.ring i) A)
    (gens : List A.Carrier) (I : Ideal A) (Q : CRing) (proj : CRingHom A Q)
    (hcolim : IsColimitRing S A inMap)
    (hI : ∀ x : A.Carrier, I.mem x ↔ InFGIdeal A gens x)
    (hquot : IsQuotRing A I Q proj)
    (i0 : J.Idx) (gens0 : List (S.ring i0).Carrier)
    (hgens0 : gens0.map (inMap i0).toFun = gens)
    (i1 : J.Idx) (h01 : J.le i0 i1) :
    ∃ (QS : DirectedRingSys (tailPoset J i1))
      (qProj : ∀ t : (tailPoset J i1).Idx, CRingHom (S.ring t.val) (QS.ring t))
      (qIn : ∀ t : (tailPoset J i1).Idx, CRingHom (QS.ring t) Q),
      (∀ (t : (tailPoset J i1).Idx) (Ii : Ideal (S.ring t.val)),
        (∀ x, Ii.mem x ↔ InFGIdeal (S.ring t.val)
          (gens0.map (S.trans (J.le_trans h01 t.property)).toFun) x) →
        IsQuotRing (S.ring t.val) Ii (QS.ring t) (qProj t)) ∧
      (∀ (t : (tailPoset J i1).Idx) (x : (S.ring t.val).Carrier),
        (qIn t).toFun ((qProj t).toFun x) = proj.toFun ((inMap t.val).toFun x)) ∧
      IsColimitRing QS Q qIn := by
  let It : ∀ t : (tailPoset J i1).Idx, Ideal (S.ring t.val) :=
    fun t => fgIdeal (S.ring t.val) (gens0.map (S.trans (J.le_trans h01 t.property)).toFun)
  let qRing : (tailPoset J i1).Idx → CRing := fun t => quotRing (S.ring t.val) (It t)
  let qProj : ∀ t : (tailPoset J i1).Idx, CRingHom (S.ring t.val) (qRing t) :=
    fun t => quotProj (S.ring t.val) (It t)
  let qTrans : ∀ {t1 t2 : (tailPoset J i1).Idx}, (tailPoset J i1).le t1 t2 →
      CRingHom (qRing t1) (qRing t2) := fun {t1 t2} h =>
    quotLift (It t1)
      { toFun := fun x => (qProj t2).toFun ((S.trans h).toFun x)
        map_zero := by rw [(S.trans h).map_zero, (qProj t2).map_zero]
        map_one := by rw [(S.trans h).map_one, (qProj t2).map_one]
        map_add := fun a b => by rw [(S.trans h).map_add, (qProj t2).map_add]
        map_mul := fun a b => by rw [(S.trans h).map_mul, (qProj t2).map_mul] }
      (fun r hr => by
        rw [(isQuotRing_quot (S.ring t2.val) (It t2)).ker_iff]
        have hmap := inFGIdeal_map (S.trans h) _ hr
        rw [List.map_map] at hmap
        have hlist : gens0.map ((S.trans h).toFun ∘ (S.trans (J.le_trans h01 t1.property)).toFun) =
            gens0.map (S.trans (J.le_trans h01 t2.property)).toFun := by
          apply List.map_congr_left; intro y _
          exact S.trans_comp (J.le_trans h01 t1.property) h y
        rw [hlist] at hmap
        exact hmap)
  let QS : DirectedRingSys (tailPoset J i1) :=
    { ring := qRing
      trans := fun {t1 t2} h => qTrans h
      trans_id := fun t x => by
        induction x using Quot.ind with
        | _ r => exact congrArg (Quot.mk _) (S.trans_id t.val r)
      trans_comp := fun {t1 t2 t3} h12 h23 x => by
        induction x using Quot.ind with
        | _ r => exact congrArg (Quot.mk _) (S.trans_comp h12 h23 r) }
  let qIn : ∀ t : (tailPoset J i1).Idx, CRingHom (QS.ring t) Q := fun t =>
    quotLift (It t)
      { toFun := fun x => proj.toFun ((inMap t.val).toFun x)
        map_zero := by rw [(inMap t.val).map_zero, proj.map_zero]
        map_one := by rw [(inMap t.val).map_one, proj.map_one]
        map_add := fun a b => by rw [(inMap t.val).map_add, proj.map_add]
        map_mul := fun a b => by rw [(inMap t.val).map_mul, proj.map_mul] }
      (fun r hr => by
        rw [hquot.ker_iff, hI]
        have hmap := inFGIdeal_map (inMap t.val) _ hr
        rw [List.map_map] at hmap
        have hlist : gens0.map ((inMap t.val).toFun ∘ (S.trans (J.le_trans h01 t.property)).toFun) = gens := by
          rw [← hgens0]
          apply List.map_congr_left; intro y _
          exact hcolim.compat (J.le_trans h01 t.property) y
        rw [hlist] at hmap
        exact hmap)
  refine ⟨QS, qProj, qIn, ?_, fun t x => rfl, ?_⟩
  · intro t Ii hIi
    exact
      { surj := (isQuotRing_quot (S.ring t.val) (It t)).surj
        ker_iff := fun r => ((isQuotRing_quot (S.ring t.val) (It t)).ker_iff r).trans (hIi r).symm }
  · refine
      { compat := fun {t1 t2} h x => by
          induction x using Quot.ind with
          | _ r =>
            dsimp [QS, qTrans, qIn, quotLift, qProj, quotProj]
            rw [hcolim.compat h r]
        surj := fun q => by
          obtain ⟨a, ha⟩ := hquot.surj q
          obtain ⟨i, x, hx⟩ := hcolim.surj a
          let k := J.upper i1 i
          refine ⟨⟨k, J.le_upper_left i1 i⟩, (qProj ⟨k, J.le_upper_left i1 i⟩).toFun
            ((S.trans (J.le_upper_right i1 i)).toFun x), ?_⟩
          dsimp [qIn, quotLift, qProj, quotProj]
          rw [hcolim.compat (J.le_upper_right i1 i) x, hx, ha]
        ker_eq := fun {t1 t2} x y hxy => by
          induction x using Quot.ind with | _ r1 =>
          induction y using Quot.ind with | _ r2 =>
          dsimp [qIn, quotLift] at hxy
          let m := J.upper t1.val t2.val
          have hm1 : J.le t1.val m := J.le_upper_left t1.val t2.val
          have hm2 : J.le t2.val m := J.le_upper_right t1.val t2.val
          have h0m : J.le i0 m := J.le_trans h01 (J.le_trans t1.property hm1)
          let diff := (S.ring m).add ((S.trans hm1).toFun r1) ((S.ring m).neg ((S.trans hm2).toFun r2))
          have hdiff_mem : InFGIdeal A (gens0.map (inMap i0).toFun) ((inMap m).toFun diff) := by
            rw [hgens0, ← hI, ← hquot.ker_iff]
            dsimp [diff]
            rw [(inMap m).map_add, cr_hom_map_neg, proj.map_add, cr_hom_map_neg,
              hcolim.compat hm1 r1, hcolim.compat hm2 r2, hxy, cr_add_neg]
          obtain ⟨k', hmk', hmem⟩ := inFGIdeal_lift hcolim gens0 hdiff_mem m h0m diff rfl
          let tk' : (tailPoset J i1).Idx := ⟨k', J.le_trans (J.le_trans t1.property hm1) hmk'⟩
          refine ⟨tk', J.le_trans hm1 hmk', J.le_trans hm2 hmk', ?_⟩
          apply Quot.sound
          dsimp [quotRel, It, fgIdeal]
          rw [← S.trans_comp hm1 hmk', ← S.trans_comp hm2 hmk', ← cr_hom_map_neg, ← (S.trans hmk').map_add]
          exact hmem }

/-! ### Section 4: Lifting Finite Families & Part 3 (Descent of `ZariskiJacobianSmooth`) -/

private lemma lift_fin {J : DirectedPoset} {S : DirectedRingSys J} {A : CRing}
    {inMap : ∀ i : J.Idx, CRingHom (S.ring i) A} (hcolim : IsColimitRing S A inMap)
    (n : Nat) (f : Fin n → A.Carrier) :
    ∃ (i0 : J.Idx) (f0 : Fin n → (S.ring i0).Carrier),
      ∀ k : Fin n, (inMap i0).toFun (f0 k) = f k := by
  induction n with
  | zero => exact ⟨J.base, fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩
  | succ n ih =>
    obtain ⟨i1, f1, hf1⟩ := ih (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
    obtain ⟨i2, x2, hx2⟩ := hcolim.surj (f ⟨n, Nat.lt_succ_self n⟩)
    let k := J.upper i1 i2
    refine ⟨k, fun j => if h : j.val < n then
        (S.trans (J.le_upper_left i1 i2)).toFun (f1 ⟨j.val, h⟩)
      else (S.trans (J.le_upper_right i1 i2)).toFun x2, ?_⟩
    intro j
    dsimp only
    by_cases hj : j.val < n
    · rw [dif_pos hj, hcolim.compat, hf1 ⟨j.val, hj⟩]
    · rw [dif_neg hj, hcolim.compat, hx2]
      have hjn : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
      rw [hjn]

private lemma lift_fin2 {J : DirectedPoset} {S : DirectedRingSys J} {A : CRing}
    {inMap : ∀ i : J.Idx, CRingHom (S.ring i) A} (hcolim : IsColimitRing S A inMap)
    (n m : Nat) (f : Fin n → Fin m → A.Carrier) :
    ∃ (i0 : J.Idx) (f0 : Fin n → Fin m → (S.ring i0).Carrier),
      ∀ a b, (inMap i0).toFun (f0 a b) = f a b := by
  induction n with
  | zero => exact ⟨J.base, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | succ n ih =>
    obtain ⟨i1, f1, hf1⟩ := ih (fun a => f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)
    obtain ⟨i2, f2, hf2⟩ := lift_fin hcolim m (f ⟨n, Nat.lt_succ_self n⟩)
    let k := J.upper i1 i2
    refine ⟨k, fun a b => if h : a.val < n then
        (S.trans (J.le_upper_left i1 i2)).toFun (f1 ⟨a.val, h⟩ b)
      else (S.trans (J.le_upper_right i1 i2)).toFun (f2 b), ?_⟩
    intro a b
    dsimp only
    by_cases ha : a.val < n
    · rw [dif_pos ha, hcolim.compat, hf1 ⟨a.val, ha⟩ b]
    · rw [dif_neg ha, hcolim.compat, hf2 b]
      have han : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
      rw [han]

private lemma lift_fin3 {J : DirectedPoset} {S : DirectedRingSys J} {A : CRing}
    {inMap : ∀ i : J.Idx, CRingHom (S.ring i) A} (hcolim : IsColimitRing S A inMap)
    (n m r : Nat) (f : Fin n → Fin m → Fin r → A.Carrier) :
    ∃ (i0 : J.Idx) (f0 : Fin n → Fin m → Fin r → (S.ring i0).Carrier),
      ∀ a b c, (inMap i0).toFun (f0 a b c) = f a b c := by
  induction n with
  | zero => exact ⟨J.base, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | succ n ih =>
    obtain ⟨i1, f1, hf1⟩ := ih (fun a => f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)
    obtain ⟨i2, f2, hf2⟩ := lift_fin2 hcolim m r (f ⟨n, Nat.lt_succ_self n⟩)
    let k := J.upper i1 i2
    refine ⟨k, fun a b c => if h : a.val < n then
        (S.trans (J.le_upper_left i1 i2)).toFun (f1 ⟨a.val, h⟩ b c)
      else (S.trans (J.le_upper_right i1 i2)).toFun (f2 b c), ?_⟩
    intro a b c
    dsimp only
    by_cases ha : a.val < n
    · rw [dif_pos ha, hcolim.compat, hf1 ⟨a.val, ha⟩ b c]
    · rw [dif_neg ha, hcolim.compat, hf2 b c]
      have han : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
      rw [han]

private lemma lift_fin_inFGIdeal {J : DirectedPoset} {S : DirectedRingSys J} {A : CRing}
    {inMap : ∀ i : J.Idx, CRingHom (S.ring i) A} (hcolim : IsColimitRing S A inMap)
    {i0 : J.Idx} (gens0 : List (S.ring i0).Carrier)
    (n : Nat) (k : J.Idx) (h0k : J.le i0 k) (z : Fin n → (S.ring k).Carrier)
    (hz : ∀ j : Fin n, InFGIdeal A (gens0.map (inMap i0).toFun) ((inMap k).toFun (z j))) :
    ∃ (k' : J.Idx) (hkk' : J.le k k'),
      ∀ j : Fin n, InFGIdeal (S.ring k') (gens0.map (S.trans (J.le_trans h0k hkk')).toFun)
        ((S.trans hkk').toFun (z j)) := by
  induction n with
  | zero => exact ⟨k, J.le_refl k, fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨k1, hkk1, hk1⟩ := ih (fun j => z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      (fun j => hz ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    obtain ⟨k2, hkk2, hk2⟩ := inFGIdeal_lift hcolim gens0 (hz ⟨n, Nat.lt_succ_self n⟩) k h0k
      (z ⟨n, Nat.lt_succ_self n⟩) rfl
    let m := J.upper k1 k2
    have hk1m : J.le k1 m := J.le_upper_left k1 k2
    have hk2m : J.le k2 m := J.le_upper_right k1 k2
    refine ⟨m, J.le_trans hkk1 hk1m, ?_⟩
    intro j
    by_cases hj : j.val < n
    · have hmap := inFGIdeal_map (S.trans hk1m) _ (hk1 ⟨j.val, hj⟩)
      rw [List.map_map, S.trans_comp] at hmap
      have hlist : gens0.map ((S.trans hk1m).toFun ∘ (S.trans (J.le_trans h0k hkk1)).toFun) =
          gens0.map (S.trans (J.le_trans h0k (J.le_trans hkk1 hk1m))).toFun := by
        apply List.map_congr_left; intro y _; exact S.trans_comp _ _ y
      rw [hlist] at hmap
      exact hmap
    · have hjn : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
      rw [hjn]
      have hmap := inFGIdeal_map (S.trans hk2m) _ hk2
      rw [List.map_map, S.trans_comp] at hmap
      have hlist : gens0.map ((S.trans hk2m).toFun ∘ (S.trans (J.le_trans h0k hkk2)).toFun) =
          gens0.map (S.trans (J.le_trans h0k (J.le_trans hkk1 hk1m))).toFun := by
        apply List.map_congr_left; intro y _; exact S.trans_comp _ _ y
      rw [hlist] at hmap
      exact hmap

private lemma lift_fin2_inFGIdeal {J : DirectedPoset} {S : DirectedRingSys J} {A : CRing}
    {inMap : ∀ i : J.Idx, CRingHom (S.ring i) A} (hcolim : IsColimitRing S A inMap)
    {i0 : J.Idx} (gens0 : List (S.ring i0).Carrier)
    (n m : Nat) (k : J.Idx) (h0k : J.le i0 k) (z : Fin n → Fin m → (S.ring k).Carrier)
    (hz : ∀ a b, InFGIdeal A (gens0.map (inMap i0).toFun) ((inMap k).toFun (z a b))) :
    ∃ (k' : J.Idx) (hkk' : J.le k k'),
      ∀ a b, InFGIdeal (S.ring k') (gens0.map (S.trans (J.le_trans h0k hkk')).toFun)
        ((S.trans hkk').toFun (z a b)) := by
  induction n with
  | zero => exact ⟨k, J.le_refl k, fun a => Fin.elim0 a⟩
  | succ n ih =>
    obtain ⟨k1, hkk1, hk1⟩ := ih (fun a => z ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)
      (fun a b => hz ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ b)
    obtain ⟨k2, hkk2, hk2⟩ := lift_fin_inFGIdeal hcolim gens0 m k h0k
      (z ⟨n, Nat.lt_succ_self n⟩) (hz ⟨n, Nat.lt_succ_self n⟩)
    let k' := J.upper k1 k2
    have hk1m : J.le k1 k' := J.le_upper_left k1 k2
    have hk2m : J.le k2 k' := J.le_upper_right k1 k2
    refine ⟨k', J.le_trans hkk1 hk1m, ?_⟩
    intro a b
    by_cases ha : a.val < n
    · have hmap := inFGIdeal_map (S.trans hk1m) _ (hk1 ⟨a.val, ha⟩ b)
      rw [List.map_map, S.trans_comp] at hmap
      have hlist : gens0.map ((S.trans hk1m).toFun ∘ (S.trans (J.le_trans h0k hkk1)).toFun) =
          gens0.map (S.trans (J.le_trans h0k (J.le_trans hkk1 hk1m))).toFun := by
        apply List.map_congr_left; intro y _; exact S.trans_comp _ _ y
      rw [hlist] at hmap; exact hmap
    · have han : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
      rw [han]
      have hmap := inFGIdeal_map (S.trans hk2m) _ (hk2 b)
      rw [List.map_map, S.trans_comp] at hmap
      have hlist : gens0.map ((S.trans hk2m).toFun ∘ (S.trans (J.le_trans h0k hkk2)).toFun) =
          gens0.map (S.trans (J.le_trans h0k (J.le_trans hkk1 hk1m))).toFun := by
        apply List.map_congr_left; intro y _; exact S.trans_comp _ _ y
      rw [hlist] at hmap; exact hmap

private lemma lift_fin3_inFGIdeal {J : DirectedPoset} {S : DirectedRingSys J} {A : CRing}
    {inMap : ∀ i : J.Idx, CRingHom (S.ring i) A} (hcolim : IsColimitRing S A inMap)
    {i0 : J.Idx} (gens0 : List (S.ring i0).Carrier)
    (n m r : Nat) (k : J.Idx) (h0k : J.le i0 k) (z : Fin n → Fin m → Fin r → (S.ring k).Carrier)
    (hz : ∀ a b c, InFGIdeal A (gens0.map (inMap i0).toFun) ((inMap k).toFun (z a b c))) :
    ∃ (k' : J.Idx) (hkk' : J.le k k'),
      ∀ a b c, InFGIdeal (S.ring k') (gens0.map (S.trans (J.le_trans h0k hkk')).toFun)
        ((S.trans hkk').toFun (z a b c)) := by
  induction n with
  | zero => exact ⟨k, J.le_refl k, fun a => Fin.elim0 a⟩
  | succ n ih =>
    obtain ⟨k1, hkk1, hk1⟩ := ih (fun a => z ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)
      (fun a b c => hz ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ b c)
    obtain ⟨k2, hkk2, hk2⟩ := lift_fin2_inFGIdeal hcolim gens0 m r k h0k
      (z ⟨n, Nat.lt_succ_self n⟩) (hz ⟨n, Nat.lt_succ_self n⟩)
    let k' := J.upper k1 k2
    have hk1m : J.le k1 k' := J.le_upper_left k1 k2
    have hk2m : J.le k2 k' := J.le_upper_right k1 k2
    refine ⟨k', J.le_trans hkk1 hk1m, ?_⟩
    intro a b c
    by_cases ha : a.val < n
    · have hmap := inFGIdeal_map (S.trans hk1m) _ (hk1 ⟨a.val, ha⟩ b c)
      rw [List.map_map, S.trans_comp] at hmap
      have hlist : gens0.map ((S.trans hk1m).toFun ∘ (S.trans (J.le_trans h0k hkk1)).toFun) =
          gens0.map (S.trans (J.le_trans h0k (J.le_trans hkk1 hk1m))).toFun := by
        apply List.map_congr_left; intro y _; exact S.trans_comp _ _ y
      rw [hlist] at hmap; exact hmap
    · have han : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
      rw [han]
      have hmap := inFGIdeal_map (S.trans hk2m) _ (hk2 b c)
      rw [List.map_map, S.trans_comp] at hmap
      have hlist : gens0.map ((S.trans hk2m).toFun ∘ (S.trans (J.le_trans h0k hkk2)).toFun) =
          gens0.map (S.trans (J.le_trans h0k (J.le_trans hkk1 hk1m))).toFun := by
        apply List.map_congr_left; intro y _; exact S.trans_comp _ _ y
      rw [hlist] at hmap; exact hmap

private lemma zariskiSmooth_pushforward {J : DirectedPoset} {S : DirectedRingSys J}
    {A : CRing} {inMap : ∀ i : J.Idx, CRingHom (S.ring i) A} {m : Nat}
    (DS : CompatDerivSys S A inMap m) {i1 i : J.Idx} (h : J.le i1 i)
    (gens1 : List (S.ring i1).Carrier)
    (hs : ZariskiJacobianSmooth (S.ring i1) m (DS.derivAt i1) gens1) :
    ZariskiJacobianSmooth (S.ring i) m (DS.derivAt i) (gens1.map (S.trans h).toFun) := by
  rcases hs with ⟨s, hh, hu, hN, hM, hcov, hjac⟩
  refine ⟨s, fun α => (S.trans h).toFun (hh α), fun α => (S.trans h).toFun (hu α), hN,
    fun α b c => (S.trans h).toFun (hM α b ⟨c.val, by simpa [List.length_map] using c.isLt⟩), ?_, ?_⟩
  · have h1 := inFGIdeal_map (S.trans h) gens1 hcov
    rw [(S.trans h).map_add, cr_hom_map_neg, (S.trans h).map_one, cr_hom_map_ringSum] at h1
    have hsum : ringSum (S.ring i) s (fun α => (S.trans h).toFun ((S.ring i1).mul (hu α) (hh α))) =
        ringSum (S.ring i) s (fun α => (S.ring i).mul ((S.trans h).toFun (hu α)) ((S.trans h).toFun (hh α))) := by
      congr 1; funext α; exact (S.trans h).map_mul _ _
    rw [hsum] at h1
    exact h1
  · intro α a c
    have ha_lt : a.val < gens1.length := by simpa [List.length_map] using a.isLt
    have hc_lt : c.val < gens1.length := by simpa [List.length_map] using c.isLt
    have h1 := inFGIdeal_map (S.trans h) gens1 (hjac α ⟨a.val, ha_lt⟩ ⟨c.val, hc_lt⟩)
    rw [(S.trans h).map_add, cr_hom_map_neg, cr_hom_map_ringSum] at h1
    have hsum : ringSum (S.ring i) m (fun b => (S.trans h).toFun
        ((S.ring i1).mul ((DS.derivAt i1 b).toFun (gens1.get ⟨a.val, ha_lt⟩))
          (hM α b ⟨c.val, hc_lt⟩))) =
        ringSum (S.ring i) m (fun b => (S.ring i).mul
          ((DS.derivAt i b).toFun ((gens1.map (S.trans h).toFun).get a))
          ((S.trans h).toFun (hM α b ⟨c.val, hc_lt⟩))) := by
      congr 1; funext b
      rw [(S.trans h).map_mul, ← DS.comm_trans h b, List.get_eq_getElem, List.get_eq_getElem,
        List.getElem_map]
    have hdelta : (S.trans h).toFun (if a.val = c.val then ringPow (S.ring i1) (hh α) (hN α) else (S.ring i1).zero) =
        if a.val = c.val then ringPow (S.ring i) ((S.trans h).toFun (hh α)) (hN α) else (S.ring i).zero := by
      split
      · exact cr_hom_map_ringPow (S.trans h) (hh α) (hN α)
      · exact (S.trans h).map_zero
    rw [hsum, hdelta] at h1
    exact h1

private theorem part3_descent {J : DirectedPoset} (S : DirectedRingSys J)
    (A : CRing) (inMap : ∀ i : J.Idx, CRingHom (S.ring i) A)
    (m : Nat) (DS : CompatDerivSys S A inMap m)
    (gens : List A.Carrier) (I : Ideal A) (Q : CRing) (proj : CRingHom A Q)
    (hcolim : IsColimitRing S A inMap)
    (hI : ∀ x : A.Carrier, I.mem x ↔ InFGIdeal A gens x)
    (hquot : IsQuotRing A I Q proj)
    (hsmooth : ZariskiJacobianSmooth A m DS.derivLim gens) :
    ∃ (i1 : J.Idx) (gens1 : List (S.ring i1).Carrier),
      gens1.map (inMap i1).toFun = gens ∧
      (∀ (i : J.Idx) (h : J.le i1 i),
        ZariskiJacobianSmooth (S.ring i) m (DS.derivAt i)
          (gens1.map (S.trans h).toFun)) ∧
      ∃ (QS : DirectedRingSys (tailPoset J i1))
        (qProj : ∀ t : (tailPoset J i1).Idx, CRingHom (S.ring t.val) (QS.ring t))
        (qIn : ∀ t : (tailPoset J i1).Idx, CRingHom (QS.ring t) Q),
        (∀ (t : (tailPoset J i1).Idx) (Ii : Ideal (S.ring t.val)),
          (∀ x, Ii.mem x ↔ InFGIdeal (S.ring t.val) (gens1.map (S.trans t.property).toFun) x) →
          IsQuotRing (S.ring t.val) Ii (QS.ring t) (qProj t)) ∧
        (∀ (t : (tailPoset J i1).Idx) (x : (S.ring t.val).Carrier),
          (qIn t).toFun ((qProj t).toFun x) = proj.toFun ((inMap t.val).toFun x)) ∧
        IsColimitRing QS Q qIn := by
  obtain ⟨i0, gens0, hgens0⟩ := lift_list hcolim gens
  rcases hsmooth with ⟨s, hh, hu, hN, hM, hcov, hjac⟩
  obtain ⟨ih, hh0, hhh0⟩ := lift_fin hcolim s hh
  obtain ⟨iu, hu0, hhu0⟩ := lift_fin hcolim s hu
  obtain ⟨iM, hM0, hhM0⟩ := lift_fin3 hcolim s m gens.length hM
  let k0 := J.upper (J.upper i0 ih) (J.upper iu iM)
  have h0k0 : J.le i0 k0 := J.le_trans (J.le_upper_left i0 ih) (J.le_upper_left _ _)
  have hhk0 : J.le ih k0 := J.le_trans (J.le_upper_right i0 ih) (J.le_upper_left _ _)
  have huk0 : J.le iu k0 := J.le_trans (J.le_upper_left iu iM) (J.le_upper_right _ _)
  have hMk0 : J.le iM k0 := J.le_trans (J.le_upper_right iu iM) (J.le_upper_right _ _)
  let gk0 := gens0.map (S.trans h0k0).toFun
  let hk0 : Fin s → (S.ring k0).Carrier := fun α => (S.trans hhk0).toFun (hh0 α)
  let uk0 : Fin s → (S.ring k0).Carrier := fun α => (S.trans huk0).toFun (hu0 α)
  let Mk0 : Fin s → Fin m → Fin gens.length → (S.ring k0).Carrier :=
    fun α b c => (S.trans hMk0).toFun (hM0 α b c)
  have hgk0_len : gk0.length = gens.length := by rw [← hgens0]; simp [gk0]
  -- Lift cover relation at k0
  let covElem : (S.ring k0).Carrier :=
    (S.ring k0).add (ringSum (S.ring k0) s (fun α => (S.ring k0).mul (uk0 α) (hk0 α)))
      ((S.ring k0).neg (S.ring k0).one)
  have hcov_k0 : InFGIdeal A (gens0.map (inMap i0).toFun) ((inMap k0).toFun covElem) := by
    rw [hgens0]
    dsimp [covElem]
    rw [(inMap k0).map_add, cr_hom_map_neg, (inMap k0).map_one, cr_hom_map_ringSum]
    have hsum : ringSum A s (fun α => (inMap k0).toFun ((S.ring k0).mul (uk0 α) (hk0 α))) =
        ringSum A s (fun α => A.mul (hu α) (hh α)) := by
      congr 1; funext α
      rw [(inMap k0).map_mul, hcolim.compat, hhu0, hcolim.compat, hhh0]
    rw [hsum]; exact hcov
  obtain ⟨k1, hk0k1, hcov_k1⟩ := inFGIdeal_lift hcolim gens0 hcov_k0 k0 h0k0 covElem rfl
  -- Lift Jacobian relations at k0
  let jacElem : Fin s → Fin gens.length → Fin gens.length → (S.ring k0).Carrier :=
    fun α a c =>
      (S.ring k0).add
        (ringSum (S.ring k0) m (fun b =>
          (S.ring k0).mul ((DS.derivAt k0 b).toFun (gk0.get ⟨a.val, by rw [hgk0_len]; exact a.isLt⟩))
            (Mk0 α b c)))
        ((S.ring k0).neg (if a.val = c.val then ringPow (S.ring k0) (hk0 α) (hN α) else (S.ring k0).zero))
  have hjac_k0 : ∀ α a c, InFGIdeal A (gens0.map (inMap i0).toFun) ((inMap k0).toFun (jacElem α a c)) := by
    intro α a c
    rw [hgens0]
    dsimp [jacElem]
    rw [(inMap k0).map_add, cr_hom_map_neg, cr_hom_map_ringSum]
    have hsum : ringSum A m (fun b => (inMap k0).toFun
        ((S.ring k0).mul ((DS.derivAt k0 b).toFun (gk0[a.val]'(by rw [hgk0_len]; exact a.isLt)))
          (Mk0 α b c))) =
        ringSum A m (fun b => A.mul ((DS.derivLim b).toFun (gens.get a)) (hM α b c)) := by
      congr 1; funext b
      rw [(inMap k0).map_mul, ← DS.comm_in k0 b, hcolim.compat, hhM0]
      congr 2
      rw [List.get_eq_getElem]
      dsimp [gk0]
      rw [List.getElem_map, hcolim.compat]
      have hlen0 : gens0.length = gens.length := by rw [← hgens0]; exact (List.length_map _).symm
      have ha0 : a.val < gens0.length := by rw [hlen0]; exact a.isLt
      have hgen_eq : (inMap i0).toFun gens0[a.val] = gens[a.val] := by
        have := congrArg (fun l => l[a.val]?) hgens0
        simp only [List.getElem?_map, List.getElem?_eq_getElem ha0,
          List.getElem?_eq_getElem a.isLt] at this
        exact Option.some.inj this
      exact hgen_eq
    have hdelta : (inMap k0).toFun (if a.val = c.val then ringPow (S.ring k0) (hk0 α) (hN α) else (S.ring k0).zero) =
        if a.val = c.val then ringPow A (hh α) (hN α) else A.zero := by
      split
      · rw [cr_hom_map_ringPow, hcolim.compat, hhh0]
      · exact (inMap k0).map_zero
    rw [hsum, hdelta]
    exact hjac α a c
  obtain ⟨k2, hk0k2, hjac_k2⟩ := lift_fin3_inFGIdeal hcolim gens0 s gens.length gens.length
    k0 h0k0 jacElem hjac_k0
  let i1 := J.upper k1 k2
  have hk1i1 : J.le k1 i1 := J.le_upper_left k1 k2
  have hk2i1 : J.le k2 i1 := J.le_upper_right k1 k2
  have hk0i1 : J.le k0 i1 := J.le_trans hk0k1 hk1i1
  have h0i1 : J.le i0 i1 := J.le_trans h0k0 hk0i1
  let gens1 := gens0.map (S.trans h0i1).toFun
  have hgens1 : gens1.map (inMap i1).toFun = gens := by
    rw [← hgens0, List.map_map]
    apply List.map_congr_left; intro y _; exact hcolim.compat h0i1 y
  have hgens1_len : gens1.length = gens.length := by rw [← hgens1]; exact (List.length_map _).symm
  -- Smoothness at i1
  have hsmooth_i1 : ZariskiJacobianSmooth (S.ring i1) m (DS.derivAt i1) gens1 := by
    refine ⟨s, fun α => (S.trans hk0i1).toFun (hk0 α), fun α => (S.trans hk0i1).toFun (uk0 α), hN,
      fun α b c => (S.trans hk0i1).toFun (Mk0 α b ⟨c.val, hgens1_len ▸ c.isLt⟩), ?_, ?_⟩
    · have h1 := inFGIdeal_map (S.trans hk1i1) _ hcov_k1
      rw [List.map_map, S.trans_comp] at h1
      have hlist : gens0.map ((S.trans hk1i1).toFun ∘ (S.trans (J.le_trans h0k0 hk0k1)).toFun) = gens1 := by
        apply List.map_congr_left; intro y _; exact S.trans_comp _ _ y
      rw [hlist] at h1
      dsimp [covElem] at h1
      rw [(S.trans hk0i1).map_add, cr_hom_map_neg, (S.trans hk0i1).map_one, cr_hom_map_ringSum] at h1
      have hsum : ringSum (S.ring i1) s (fun α => (S.trans hk0i1).toFun ((S.ring k0).mul (uk0 α) (hk0 α))) =
          ringSum (S.ring i1) s (fun α => (S.ring i1).mul ((S.trans hk0i1).toFun (uk0 α))
            ((S.trans hk0i1).toFun (hk0 α))) := by
        congr 1; funext α; exact (S.trans hk0i1).map_mul _ _
      rw [hsum] at h1; exact h1
    · intro α a c
      have ha_lt : a.val < gens.length := hgens1_len ▸ a.isLt
      have hc_lt : c.val < gens.length := hgens1_len ▸ c.isLt
      have h1 := inFGIdeal_map (S.trans hk2i1) _ (hjac_k2 α ⟨a.val, ha_lt⟩ ⟨c.val, hc_lt⟩)
      rw [List.map_map, S.trans_comp] at h1
      have hlist : gens0.map ((S.trans hk2i1).toFun ∘ (S.trans (J.le_trans h0k0 hk0k2)).toFun) = gens1 := by
        apply List.map_congr_left; intro y _; exact S.trans_comp _ _ y
      rw [hlist] at h1
      dsimp [jacElem] at h1
      rw [(S.trans hk0i1).map_add, cr_hom_map_neg, cr_hom_map_ringSum] at h1
      have hsum : ringSum (S.ring i1) m (fun b => (S.trans hk0i1).toFun
          ((S.ring k0).mul ((DS.derivAt k0 b).toFun (gk0[a.val]'(by rw [hgk0_len]; exact ha_lt)))
            (Mk0 α b ⟨c.val, hc_lt⟩))) =
          ringSum (S.ring i1) m (fun b => (S.ring i1).mul
            ((DS.derivAt i1 b).toFun (gens1.get a))
            ((S.trans hk0i1).toFun (Mk0 α b ⟨c.val, hc_lt⟩))) := by
        congr 1; funext b
        rw [(S.trans hk0i1).map_mul, ← DS.comm_trans hk0i1 b]
        congr 2
        rw [List.get_eq_getElem]
        dsimp [gk0, gens1]
        rw [List.getElem_map, List.getElem_map, S.trans_comp]
      have hdelta : (S.trans hk0i1).toFun (if a.val = c.val then ringPow (S.ring k0) (hk0 α) (hN α) else (S.ring k0).zero) =
          if a.val = c.val then ringPow (S.ring i1) ((S.trans hk0i1).toFun (hk0 α)) (hN α) else (S.ring i1).zero := by
        split
        · exact cr_hom_map_ringPow (S.trans hk0i1) (hk0 α) (hN α)
        · exact (S.trans hk0i1).map_zero
      rw [hsum, hdelta] at h1; exact h1
  refine ⟨i1, gens1, hgens1, fun i h => zariskiSmooth_pushforward DS h gens1 hsmooth_i1, ?_⟩
  exact part2_tail_colimit S A inMap gens I Q proj hcolim hI hquot i1 gens1 hgens1 i1 (J.le_refl i1)

/-! ### Section 5: Part 4 — Concrete Non-Vacuous Realization via `ℤ/2ℤ[ε]/(ε²)` -/

private def dualZ2 : CRing where
  Carrier := Bool × Bool
  zero := (false, false)
  one := (true, false)
  add := fun x y => (x.1 ^^ y.1, x.2 ^^ y.2)
  neg := id
  mul := fun x y => (x.1 && y.1, (x.1 && y.2) ^^ (x.2 && y.1))
  add_assoc := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  add_comm := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  zero_add := fun ⟨a1, a2⟩ => by cases a1 <;> cases a2 <;> rfl
  neg_add := fun ⟨a1, a2⟩ => by cases a1 <;> cases a2 <;> rfl
  mul_assoc := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  mul_comm := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  one_mul := fun ⟨a1, a2⟩ => by cases a1 <;> cases a2 <;> rfl
  left_distrib := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl

private def dualZ2IdHom : CRingHom dualZ2 dualZ2 where
  toFun := id
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

private def dualZ2Deriv : RingDeriv dualZ2 where
  toFun := fun x => (x.2, false)
  map_add := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  leibniz := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private def dualZ2Sys : DirectedRingSys natDirectedPoset where
  ring := fun _ => dualZ2
  trans := fun _ => dualZ2IdHom
  trans_id := fun _ _ => rfl
  trans_comp := fun _ _ _ => rfl

private def dualZ2DS : CompatDerivSys dualZ2Sys dualZ2 (fun _ => dualZ2IdHom) 1 where
  derivAt := fun _ _ => dualZ2Deriv
  derivLim := fun _ => dualZ2Deriv
  comm_trans := fun _ _ _ => rfl
  comm_in := fun _ _ _ => rfl

private theorem part4_witness :
    ∃ (S : DirectedRingSys natDirectedPoset)
       (A : CRing) (inMap : ∀ i : Nat, CRingHom (S.ring i) A)
       (DS : CompatDerivSys S A inMap 1)
       (g : A.Carrier),
      IsColimitRing S A inMap ∧
      g ≠ A.zero ∧
      ZariskiJacobianSmooth A 1 DS.derivLim [g] := by
  refine ⟨dualZ2Sys, dualZ2, fun _ => dualZ2IdHom, dualZ2DS, (false, true), ?_,
    fun h => Bool.noConfusion (congrArg Prod.snd h), ?_⟩
  · exact
      { compat := fun _ _ => rfl
        surj := fun a => ⟨natDirectedPoset.base, a, rfl⟩
        ker_eq := fun {i j} x y h => ⟨Nat.max i j, Nat.le_max_left i j, Nat.le_max_right i j, h⟩ }
  · refine ⟨1, fun _ => dualZ2.one, fun _ => dualZ2.one, fun _ => 0, fun _ _ _ => dualZ2.one, ?_, ?_⟩
    · exact InFGIdeal.zero
    · intro α a c
      have ha : a = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
      have hc : c = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp c.isLt)
      subst ha; subst hc
      exact InFGIdeal.zero

end OMA.S_mo_495667

/-! ### Section 6: Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_495667.main := by
  open OMA.S_mo_495667 in
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, part4_witness⟩
  · intro R gens
    exact ⟨fgIdeal R gens, fun _ => Iff.rfl⟩
  · intro R I
    refine ⟨quotRing R I, quotProj R I, isQuotRing_quot R I, ?_⟩
    intro T f hf
    refine ⟨quotLift I f hf, fun _ => rfl, fun g' hg' q => ?_⟩
    induction q using Quot.ind with
    | _ r => exact hg' r
  · intro J S
    refine ⟨colimRing S, colimIn S, isColimitRing_colim S, ?_⟩
    intro T f hcompat
    refine ⟨colimLift S T f hcompat, fun _ _ => rfl, fun g' hg' a => ?_⟩
    induction a using Quot.ind with
    | _ u => exact hg' u.1 u.2
  · intro J S A inMap gens I Q proj hcolim hI hquot
    obtain ⟨i0, gens0, hgens0⟩ := lift_list hcolim gens
    exact ⟨i0, gens0, hgens0, fun i1 h01 =>
      part2_tail_colimit S A inMap gens I Q proj hcolim hI hquot i0 gens0 hgens0 i1 h01⟩
  · exact fun S A inMap m DS gens I Q proj hcolim hI hquot hsmooth =>
      part3_descent S A inMap m DS gens I Q proj hcolim hI hquot hsmooth
