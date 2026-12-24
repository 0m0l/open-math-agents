import OMAStatements.S_mo_309560

namespace OMA.S_mo_309560

/-! ### Section 1: Basic `AbGrp`, `Subgrp`, and `subquotAb` Infrastructure -/

private lemma ab_add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private lemma ab_add_neg (A : AbGrp) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.neg_add]

private lemma ab_add_left_cancel (A : AbGrp) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (fun u => A.add (A.neg a) u) h
  rw [← A.add_assoc, A.neg_add, A.zero_add, ← A.add_assoc, A.neg_add, A.zero_add] at h1
  exact h1

private lemma ab_eq_neg_of_add_eq_zero (A : AbGrp) {a b : A.Carrier}
    (h : A.add a b = A.zero) : b = A.neg a := by
  apply ab_add_left_cancel A (a := a)
  rw [h, ab_add_neg]

private lemma ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero :=
  (ab_eq_neg_of_add_eq_zero A (A.zero_add A.zero)).symm

private lemma ab_neg_neg (A : AbGrp) (a : A.Carrier) : A.neg (A.neg a) = a :=
  (ab_eq_neg_of_add_eq_zero A (A.neg_add a)).symm

private lemma ab_neg_add_distrib (A : AbGrp) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply ab_eq_neg_of_add_eq_zero A
  calc A.add (A.add a b) (A.add (A.neg a) (A.neg b))
      = A.add (A.add a (A.neg a)) (A.add b (A.neg b)) := by
          rw [A.add_assoc, ← A.add_assoc b, A.add_comm b (A.neg a), A.add_assoc (A.neg a),
            ← A.add_assoc]
    _ = A.zero := by rw [ab_add_neg, ab_add_neg, A.zero_add]

private lemma ab_sub_eq_zero_iff (A : AbGrp) (a b : A.Carrier) :
    A.add a (A.neg b) = A.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun u => A.add u b) h
    rw [A.add_assoc, A.neg_add, ab_add_zero, A.zero_add] at h1
    exact h1
  · intro h; rw [h, ab_add_neg]

private lemma abHom_map_neg {A B : AbGrp} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply ab_eq_neg_of_add_eq_zero B
  rw [← f.map_add, ab_add_neg, f.map_zero]

private def topSubgrp (A : AbGrp) : Subgrp A where
  mem := fun _ => True
  zero_mem := trivial
  add_mem := fun _ _ => trivial
  neg_mem := fun _ => trivial

private def sqRel (A : AbGrp) (M N : Subgrp A) (x y : { a : A.Carrier // M.mem a }) : Prop :=
  N.mem (A.add x.1 (A.neg y.1))

private lemma sqRel_refl (A : AbGrp) (M N : Subgrp A) (x : { a : A.Carrier // M.mem a }) :
    sqRel A M N x x := by
  dsimp [sqRel]; rw [ab_add_neg]; exact N.zero_mem

private lemma sqRel_symm (A : AbGrp) (M N : Subgrp A) {x y : { a : A.Carrier // M.mem a }}
    (h : sqRel A M N x y) : sqRel A M N y x := by
  dsimp [sqRel] at h ⊢
  have h1 := N.neg_mem h
  rw [ab_neg_add_distrib, ab_neg_neg, A.add_comm] at h1
  exact h1

private lemma sqRel_trans (A : AbGrp) (M N : Subgrp A) {x y z : { a : A.Carrier // M.mem a }}
    (h1 : sqRel A M N x y) (h2 : sqRel A M N y z) : sqRel A M N x z := by
  dsimp [sqRel] at h1 h2 ⊢
  have h := N.add_mem h1 h2
  have heq : A.add (A.add x.1 (A.neg y.1)) (A.add y.1 (A.neg z.1)) = A.add x.1 (A.neg z.1) := by
    rw [A.add_assoc, ← A.add_assoc (A.neg y.1), A.neg_add, A.zero_add]
  rw [heq] at h
  exact h

private lemma sq_mk_eq_iff (A : AbGrp) (M N : Subgrp A) (x y : { a : A.Carrier // M.mem a }) :
    Quot.mk (sqRel A M N) x = Quot.mk (sqRel A M N) y ↔ sqRel A M N x y := by
  constructor
  · intro h
    let P : Quot (sqRel A M N) → Prop :=
      Quot.lift (fun z => sqRel A M N x z)
        (fun z1 z2 hz => propext ⟨fun h1 => sqRel_trans A M N h1 hz,
          fun h2 => sqRel_trans A M N h2 (sqRel_symm A M N hz)⟩)
    have hp : P (Quot.mk (sqRel A M N) x) := sqRel_refl A M N x
    rw [h] at hp
    exact hp
  · exact Quot.sound

private def subquotAb (A : AbGrp) (M N : Subgrp A) : AbGrp where
  Carrier := Quot (sqRel A M N)
  zero := Quot.mk (sqRel A M N) ⟨A.zero, M.zero_mem⟩
  add := Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk (sqRel A M N) ⟨A.add x.1 y.1, M.add_mem x.2 y.2⟩)
      (fun y1 y2 hy => Quot.sound (by
        dsimp [sqRel] at hy ⊢
        rw [ab_neg_add_distrib]
        have heq : A.add (A.add x.1 y1.1) (A.add (A.neg x.1) (A.neg y2.1)) = A.add y1.1 (A.neg y2.1) := by
          rw [A.add_assoc, ← A.add_assoc y1.1, A.add_comm y1.1 (A.neg x.1), A.add_assoc (A.neg x.1),
            ← A.add_assoc, ab_add_neg, A.zero_add]
        rw [heq]; exact hy)))
    (fun x1 x2 hx => funext fun q => by
      induction q using Quot.ind with
      | _ y =>
        apply Quot.sound
        dsimp [sqRel] at hx ⊢
        rw [ab_neg_add_distrib]
        have heq : A.add (A.add x1.1 y.1) (A.add (A.neg x2.1) (A.neg y.1)) = A.add x1.1 (A.neg x2.1) := by
          rw [A.add_assoc, ← A.add_assoc y.1, A.add_comm y.1 (A.neg x2.1), A.add_assoc (A.neg x2.1),
            ← A.add_assoc, A.add_assoc x1.1, ab_add_neg, ab_add_zero]
        rw [heq]; exact hx)
  neg := Quot.lift (fun x => Quot.mk (sqRel A M N) ⟨A.neg x.1, M.neg_mem x.2⟩)
    (fun x1 x2 hx => Quot.sound (by
      dsimp [sqRel] at hx ⊢
      have h1 := N.neg_mem hx
      rw [ab_neg_add_distrib] at h1
      exact h1))
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.add_assoc a.1 b.1 c.1))
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.add_comm a.1 b.1))
  zero_add := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.zero_add a.1))
  neg_add := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.neg_add a.1))

private def subquotProj (A : AbGrp) (M N : Subgrp A) (a : A.Carrier) (ha : M.mem a) :
    (subquotAb A M N).Carrier :=
  Quot.mk (sqRel A M N) ⟨a, ha⟩

private lemma isSubquot_subquot (A : AbGrp) (M N : Subgrp A) :
    IsSubquot A M N (subquotAb A M N) (subquotProj A M N) where
  map_zero := rfl
  map_add := fun _ _ => rfl
  surj := fun q => by
    induction q using Quot.ind with
    | _ x => exact ⟨x.1, x.2, rfl⟩
  ker_iff := fun ha => by
    dsimp [subquotProj, subquotAb]
    rw [sq_mk_eq_iff]
    dsimp [sqRel]
    rw [ab_neg_zero, ab_add_zero]

private def subquotLift {A B : AbGrp} (M N : Subgrp A)
    (g : ∀ a : A.Carrier, M.mem a → B.Carrier)
    (hg_zero : g A.zero M.zero_mem = B.zero)
    (hg_add : ∀ {a b} (ha : M.mem a) (hb : M.mem b),
      g (A.add a b) (M.add_mem ha hb) = B.add (g a ha) (g b hb))
    (hg_ker : ∀ {a} (ha : M.mem a), N.mem a → g a ha = B.zero) :
    AbHom (subquotAb A M N) B where
  toFun := Quot.lift (fun x => g x.1 x.2) (fun x y hxy => by
    have h0 := hg_ker (M.add_mem x.2 (M.neg_mem y.2)) hxy
    rw [hg_add x.2 (M.neg_mem y.2)] at h0
    have hneg : g (A.neg y.1) (M.neg_mem y.2) = B.neg (g y.1 y.2) := by
      apply ab_eq_neg_of_add_eq_zero B
      rw [← hg_add y.2 (M.neg_mem y.2)]
      have hcong : ∀ {u v : A.Carrier} (hu : M.mem u) (hv : M.mem v), u = v → g u hu = g v hv := by
        intro u v hu hv h; subst h; rfl
      rw [hcong _ M.zero_mem (ab_add_neg A y.1), hg_zero]
    rw [hneg] at h0
    exact (ab_sub_eq_zero_iff B _ _).mp h0)
  map_zero := hg_zero
  map_add := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact hg_add a.2 b.2

private lemma abHom_inj_of_ker_zero {A B : AbGrp} (f : AbHom A B)
    (hker : ∀ x : A.Carrier, f.toFun x = B.zero → x = A.zero) :
    ∀ x y : A.Carrier, f.toFun x = f.toFun y → x = y := by
  intro x y hxy
  have h0 : f.toFun (A.add x (A.neg y)) = B.zero := by
    rw [f.map_add, abHom_map_neg, hxy, ab_add_neg]
  exact (ab_sub_eq_zero_iff A x y).mp (hker _ h0)

/-! ### Section 2: Cohomology & Spectral Sequence Pages (Part 1) -/

private def cocycleSubgrp (C : CochainCpx) (n : Nat) : Subgrp (C.obj n) where
  mem := IsCocycle C n
  zero_mem := (C.d n).map_zero
  add_mem := fun {a b} ha hb => by
    dsimp [IsCocycle] at ha hb ⊢
    rw [(C.d n).map_add, ha, hb, (C.obj (n + 1)).zero_add]
  neg_mem := fun {a} ha => by
    dsimp [IsCocycle] at ha ⊢
    rw [abHom_map_neg, ha, ab_neg_zero]

private def cobdrySubgrp (C : CochainCpx) (n : Nat) : Subgrp (C.obj n) where
  mem := IsCobdry C n
  zero_mem := by
    cases n with
    | zero => rfl
    | succ m => exact ⟨(C.obj m).zero, (C.d m).map_zero⟩
  add_mem := fun {a b} ha hb => by
    cases n with
    | zero =>
      dsimp [IsCobdry] at ha hb ⊢
      rw [ha, hb, (C.obj 0).zero_add]
    | succ m =>
      rcases ha with ⟨ya, hya⟩
      rcases hb with ⟨yb, hyb⟩
      exact ⟨(C.obj m).add ya yb, by rw [(C.d m).map_add, hya, hyb]⟩
  neg_mem := fun {a} ha => by
    cases n with
    | zero =>
      dsimp [IsCobdry] at ha ⊢
      rw [ha, ab_neg_zero]
    | succ m =>
      rcases ha with ⟨y, hy⟩
      exact ⟨(C.obj m).neg y, by rw [abHom_map_neg, hy]⟩

private def cohomAb (C : CochainCpx) (n : Nat) : AbGrp :=
  subquotAb (C.obj n) (cocycleSubgrp C n) (cobdrySubgrp C n)

private def cohomProj (C : CochainCpx) (n : Nat) (x : (C.obj n).Carrier) (hx : IsCocycle C n x) :
    (cohomAb C n).Carrier :=
  subquotProj (C.obj n) (cocycleSubgrp C n) (cobdrySubgrp C n) x hx

private lemma isCohomology_cohom (C : CochainCpx) (n : Nat) :
    IsCohomology C n (cohomAb C n) (cohomProj C n) :=
  let h := isSubquot_subquot (C.obj n) (cocycleSubgrp C n) (cobdrySubgrp C n)
  ⟨h.surj, fun _ hx => h.ker_iff hx, fun _ _ hx hy _ => h.map_add hx hy⟩

private lemma filt_mono (FC : FilteredCochainCpx) {p q n : Nat} (hpq : p ≤ q)
    {x : (FC.cpx.obj n).Carrier} (hx : (FC.filt q n).mem x) : (FC.filt p n).mem x := by
  induction hpq with
  | refl => exact hx
  | step _ ih => exact ih (FC.filt_antitone _ n x hx)

private def pageZSubgrp (FC : FilteredCochainCpx) (r p n : Nat) : Subgrp (FC.cpx.obj n) where
  mem := InPageZ FC r p n
  zero_mem := ⟨(FC.filt p n).zero_mem, by rw [(FC.cpx.d n).map_zero]; exact (FC.filt (p + r) (n + 1)).zero_mem⟩
  add_mem := fun ha hb =>
    ⟨(FC.filt p n).add_mem ha.1 hb.1, by
      rw [(FC.cpx.d n).map_add]
      exact (FC.filt (p + r) (n + 1)).add_mem ha.2 hb.2⟩
  neg_mem := fun ha =>
    ⟨(FC.filt p n).neg_mem ha.1, by
      rw [abHom_map_neg]
      exact (FC.filt (p + r) (n + 1)).neg_mem ha.2⟩

private def pageBSubgrp (FC : FilteredCochainCpx) (r p n : Nat) : Subgrp (FC.cpx.obj n) where
  mem := InPageB FC r p n
  zero_mem := by
    cases n with
    | zero => rfl
    | succ m =>
      exact ⟨(FC.filt p (m + 1)).zero_mem, (FC.cpx.obj m).zero,
        (FC.filt (p - r) m).zero_mem, (FC.cpx.d m).map_zero⟩
  add_mem := fun {a b} ha hb => by
    cases n with
    | zero =>
      dsimp [InPageB] at ha hb ⊢
      rw [ha, hb, (FC.cpx.obj 0).zero_add]
    | succ m =>
      rcases ha with ⟨ha1, ya, hya1, hya2⟩
      rcases hb with ⟨hb1, yb, hyb1, hyb2⟩
      exact ⟨(FC.filt p (m + 1)).add_mem ha1 hb1, (FC.cpx.obj m).add ya yb,
        (FC.filt (p - r) m).add_mem hya1 hyb1, by rw [(FC.cpx.d m).map_add, hya2, hyb2]⟩
  neg_mem := fun {a} ha => by
    cases n with
    | zero =>
      dsimp [InPageB] at ha ⊢
      rw [ha, ab_neg_zero]
    | succ m =>
      rcases ha with ⟨ha1, y, hy1, hy2⟩
      exact ⟨(FC.filt p (m + 1)).neg_mem ha1, (FC.cpx.obj m).neg y,
        (FC.filt (p - r) m).neg_mem hy1, by rw [abHom_map_neg, hy2]⟩

private def pageDSubgrp (FC : FilteredCochainCpx) (r p n : Nat) : Subgrp (FC.cpx.obj n) where
  mem := InPageD FC r p n
  zero_mem := by
    cases r with
    | zero => exact (FC.filt (p + 1) n).zero_mem
    | succ k =>
      exact ⟨(FC.cpx.obj n).zero, (FC.cpx.obj n).zero,
        (pageZSubgrp FC k (p + 1) n).zero_mem, (pageBSubgrp FC k p n).zero_mem,
        ((FC.cpx.obj n).zero_add _).symm⟩
  add_mem := fun {a b} ha hb => by
    cases r with
    | zero => exact (FC.filt (p + 1) n).add_mem ha hb
    | succ k =>
      rcases ha with ⟨ua, va, hua, hva, rfl⟩
      rcases hb with ⟨ub, vb, hub, hvb, rfl⟩
      refine ⟨(FC.cpx.obj n).add ua ub, (FC.cpx.obj n).add va vb,
        (pageZSubgrp FC k (p + 1) n).add_mem hua hub,
        (pageBSubgrp FC k p n).add_mem hva hvb, ?_⟩
      let A := FC.cpx.obj n
      rw [A.add_assoc, ← A.add_assoc va, A.add_comm va ub, A.add_assoc ub, ← A.add_assoc]
  neg_mem := fun {a} ha => by
    cases r with
    | zero => exact (FC.filt (p + 1) n).neg_mem ha
    | succ k =>
      rcases ha with ⟨u, v, hu, hv, rfl⟩
      exact ⟨(FC.cpx.obj n).neg u, (FC.cpx.obj n).neg v,
        (pageZSubgrp FC k (p + 1) n).neg_mem hu,
        (pageBSubgrp FC k p n).neg_mem hv,
        ab_neg_add_distrib (FC.cpx.obj n) u v⟩

private def pageAb (FC : FilteredCochainCpx) (r p n : Nat) : AbGrp :=
  subquotAb (FC.cpx.obj n) (pageZSubgrp FC r p n) (pageDSubgrp FC r p n)

private def pageProj (FC : FilteredCochainCpx) (r p n : Nat) (x : (FC.cpx.obj n).Carrier)
    (hx : InPageZ FC r p n x) : (pageAb FC r p n).Carrier :=
  subquotProj (FC.cpx.obj n) (pageZSubgrp FC r p n) (pageDSubgrp FC r p n) x hx

private lemma isPage_page (FC : FilteredCochainCpx) (r p n : Nat) :
    IsPage FC r p n (pageAb FC r p n) (pageProj FC r p n) :=
  let h := isSubquot_subquot (FC.cpx.obj n) (pageZSubgrp FC r p n) (pageDSubgrp FC r p n)
  ⟨h.surj, fun _ hx => h.ker_iff hx, fun _ _ hx hy _ => h.map_add hx hy⟩

private lemma d_maps_pageZ (FC : FilteredCochainCpx) (r p n : Nat) {x : (FC.cpx.obj n).Carrier}
    (hx : InPageZ FC r p n x) : InPageZ FC r (p + r) (n + 1) ((FC.cpx.d n).toFun x) :=
  ⟨hx.2, by rw [FC.cpx.d_sq]; exact (FC.filt (p + r + r) (n + 2)).zero_mem⟩

private lemma d_maps_pageD_clean (FC : FilteredCochainCpx) (r p n : Nat) {x : (FC.cpx.obj n).Carrier}
    (hx : InPageD FC r p n x) : InPageD FC r (p + r) (n + 1) ((FC.cpx.d n).toFun x) := by
  cases r with
  | zero =>
    exact FC.d_preserves (p + 1) n x hx
  | succ k =>
    rcases hx with ⟨u, v, hu, hv, rfl⟩
    have hdv : (FC.cpx.d n).toFun v = (FC.cpx.obj (n + 1)).zero := by
      cases n with
      | zero => rw [hv, (FC.cpx.d 0).map_zero]
      | succ m =>
        rcases hv with ⟨_, y, _, rfl⟩
        exact FC.cpx.d_sq m y
    rw [(FC.cpx.d n).map_add, hdv, ab_add_zero]
    refine ⟨(FC.cpx.obj (n + 1)).zero, (FC.cpx.d n).toFun u,
      (pageZSubgrp FC k (p + (k + 1) + 1) (n + 1)).zero_mem, ?_,
      ((FC.cpx.obj (n + 1)).zero_add _).symm⟩
    have hdu : (FC.filt (p + (k + 1)) (n + 1)).mem ((FC.cpx.d n).toFun u) := by
      have hidx : p + 1 + k = p + (k + 1) := by omega
      rw [← hidx]; exact hu.2
    have hsub : p + (k + 1) - k = p + 1 := by omega
    exact ⟨hdu, u, by rw [hsub]; exact hu.1, rfl⟩

private def dPageImpl (FC : FilteredCochainCpx) (r p n : Nat) :
    AbHom (pageAb FC r p n) (pageAb FC r (p + r) (n + 1)) :=
  subquotLift (pageZSubgrp FC r p n) (pageDSubgrp FC r p n)
    (fun x hx => pageProj FC r (p + r) (n + 1) ((FC.cpx.d n).toFun x) (d_maps_pageZ FC r p n hx))
    (by
      dsimp [pageProj, subquotProj, pageAb, subquotAb]
      apply Quot.sound; dsimp [sqRel]
      rw [(FC.cpx.d n).map_zero, ab_neg_zero, (FC.cpx.obj (n + 1)).zero_add]
      exact (pageDSubgrp FC r (p + r) (n + 1)).zero_mem)
    (fun {a b} ha hb => by
      dsimp [pageProj, subquotProj, pageAb, subquotAb]
      exact congrArg (Quot.mk _) (Subtype.ext ((FC.cpx.d n).map_add a b)))
    (fun {a} ha hD => by
      exact ((isPage_page FC r (p + r) (n + 1)).2.1 _ (d_maps_pageZ FC r p n ha)).mpr
        (d_maps_pageD_clean FC r p n hD))

private theorem part1_filtered_ss (FC : FilteredCochainCpx) :
    ∃ (H : Nat → AbGrp)
      (hProj : ∀ n x, IsCocycle FC.cpx n x → (H n).Carrier)
      (E : Nat → Nat → Nat → AbGrp)
      (eProj : ∀ r p n x, InPageZ FC r p n x → (E r p n).Carrier)
      (dPage : ∀ r p n, AbHom (E r p n) (E r (p + r) (n + 1))),
      (∀ n, IsCohomology FC.cpx n (H n) (hProj n)) ∧
      (∀ r p n, IsPage FC r p n (E r p n) (eProj r p n)) ∧
      (∀ p : Nat,
        ∃ (QC : CochainCpx) (qMap : ∀ n, AbHom (FC.cpx.obj n) (QC.obj n))
          (QH : Nat → AbGrp) (qhProj : ∀ n x, IsCocycle QC n x → (QH n).Carrier)
          (qHMap : ∀ n, AbHom (H n) (QH n)),
          (∀ n, IsAbQuot (FC.cpx.obj n) (FC.filt p n) (QC.obj n) (qMap n)) ∧
          (∀ n x, (qMap (n + 1)).toFun ((FC.cpx.d n).toFun x) = (QC.d n).toFun ((qMap n).toFun x)) ∧
          (∀ n, IsCohomology QC n (QH n) (qhProj n)) ∧
          (∀ n x hx hqx, (qHMap n).toFun (hProj n x hx) = qhProj n ((qMap n).toFun x) hqx) ∧
          (∀ n c, InCohomFilt FC p n (H n) (hProj n) c ↔ (qHMap n).toFun c = (QH n).zero)) ∧
      (∀ r p n x hx hdx,
        (dPage r p n).toFun (eProj r p n x hx) = eProj r (p + r) (n + 1) ((FC.cpx.d n).toFun x) hdx) ∧
      (∀ r p n e, (dPage r (p + r) (n + 1)).toFun ((dPage r p n).toFun e) = (E r (p + r + r) (n + 2)).zero) ∧
      (∀ r p n,
        ∃ (kerE imE : Subgrp (E r p n)) (HE : AbGrp)
          (heProj : ∀ e, kerE.mem e → HE.Carrier) (iso : AbHom (E (r + 1) p n) HE),
          (∀ e, kerE.mem e ↔ (dPage r p n).toFun e = (E r (p + r) (n + 1)).zero) ∧
          (∀ e, imE.mem e ↔
            e = (E r p n).zero ∨
            ∃ (p' m : Nat) (hp : p' + r = p) (hn : m + 1 = n) (y : (E r p' m).Carrier),
              (hp ▸ hn ▸ (dPage r p' m).toFun y) = e) ∧
          IsSubquot (E r p n) kerE imE HE heProj ∧
          IsAbIso iso) ∧
      (IsBoundedFilt FC →
        (∀ n c, InCohomFilt FC 0 n (H n) (hProj n) c) ∧
        (∀ n c, InCohomFilt FC (n + 1) n (H n) (hProj n) c → c = (H n).zero) ∧
        (∀ r p n, p ≤ n → p < r → n - p + 1 < r →
          (∀ e, (dPage r p n).toFun e = (E r (p + r) (n + 1)).zero) ∧
          ∃ (Fp Fp1 : Subgrp (H n)) (grH : AbGrp)
            (grProj : ∀ c, Fp.mem c → grH.Carrier) (convIso : AbHom (E r p n) grH),
            (∀ c, Fp.mem c ↔ InCohomFilt FC p n (H n) (hProj n) c) ∧
            (∀ c, Fp1.mem c ↔ InCohomFilt FC (p + 1) n (H n) (hProj n) c) ∧
            IsSubquot (H n) Fp Fp1 grH grProj ∧
            IsAbIso convIso ∧
            (∀ x (hxZ : InPageZ FC r p n x) (hxC : IsCocycle FC.cpx n x)
               (hxF : Fp.mem (hProj n x hxC)),
              convIso.toFun (eProj r p n x hxZ) = grProj (hProj n x hxC) hxF))) := by
  refine ⟨cohomAb FC.cpx, cohomProj FC.cpx, pageAb FC, pageProj FC, dPageImpl FC,
    isCohomology_cohom FC.cpx, isPage_page FC, ?_, ?_, ?_, ?_, ?_⟩
  · -- Skeletal / quotient kernel characterization
    intro p
    let qObj : Nat → AbGrp := fun n => subquotAb (FC.cpx.obj n) (topSubgrp _) (FC.filt p n)
    let qMap : ∀ n, AbHom (FC.cpx.obj n) (qObj n) := fun n =>
      { toFun := fun x => subquotProj (FC.cpx.obj n) (topSubgrp _) (FC.filt p n) x trivial
        map_zero := rfl
        map_add := fun _ _ => rfl }
    let qd : ∀ n, AbHom (qObj n) (qObj (n + 1)) := fun n =>
      subquotLift (topSubgrp _) (FC.filt p n)
        (fun x _ => (qMap (n + 1)).toFun ((FC.cpx.d n).toFun x))
        (by rw [(FC.cpx.d n).map_zero, (qMap (n + 1)).map_zero])
        (fun _ _ => by rw [(FC.cpx.d n).map_add, (qMap (n + 1)).map_add])
        (fun {a} _ ha => ((isSubquot_subquot _ _ _).ker_iff trivial).mpr (FC.d_preserves p n a ha))
    let QC : CochainCpx :=
      { obj := qObj
        d := qd
        d_sq := fun n q => by
          induction q using Quot.ind with
          | _ x =>
            dsimp [qd, subquotLift, qMap, subquotProj]
            rw [FC.cpx.d_sq]; rfl }
    let qHMap : ∀ n, AbHom (cohomAb FC.cpx n) (cohomAb QC n) := fun n =>
      subquotLift (cocycleSubgrp FC.cpx n) (cobdrySubgrp FC.cpx n)
        (fun x hx => cohomProj QC n ((qMap n).toFun x) (by
          dsimp [IsCocycle, QC, qd, subquotLift, qMap, subquotProj]
          rw [hx]; rfl))
        (by
          dsimp [cohomProj, subquotProj, cohomAb, subquotAb]
          exact congrArg (Quot.mk _) (Subtype.ext (qMap n).map_zero))
        (fun _ _ => by
          dsimp [cohomProj, subquotProj, cohomAb, subquotAb]
          exact congrArg (Quot.mk _) (Subtype.ext ((qMap n).map_add _ _)))
        (fun {a} ha hB => by
          apply ((isCohomology_cohom QC n).2.1 _ _).mpr
          cases n with
          | zero => dsimp [IsCobdry]; rw [hB, (qMap 0).map_zero]
          | succ m =>
            rcases hB with ⟨y, rfl⟩
            exact ⟨(qMap m).toFun y, rfl⟩)
    refine ⟨QC, qMap, cohomAb QC, cohomProj QC, qHMap, ?_, fun _ _ => rfl,
      isCohomology_cohom QC, fun _ _ _ _ => rfl, ?_⟩
    · intro n
      exact
        { surj := fun q => by
            obtain ⟨a, _, ha⟩ := (isSubquot_subquot (FC.cpx.obj n) (topSubgrp _) (FC.filt p n)).surj q
            exact ⟨a, ha⟩
          ker_iff := fun a => (isSubquot_subquot (FC.cpx.obj n) (topSubgrp _) (FC.filt p n)).ker_iff trivial }
    · intro n c
      constructor
      · rintro ⟨x, hx, hxf, rfl⟩
        have hqx0 : (qMap n).toFun x = (QC.obj n).zero :=
          ((isSubquot_subquot (FC.cpx.obj n) (topSubgrp _) (FC.filt p n)).ker_iff trivial).mpr hxf
        dsimp [qHMap, subquotLift, cohomProj, subquotProj]
        apply ((isCohomology_cohom QC n).2.1 _ _).mpr
        rw [hqx0]
        exact (cobdrySubgrp QC n).zero_mem
      · intro h0
        induction c using Quot.ind with
        | _ x =>
          have hB := ((isCohomology_cohom QC n).2.1 _ _).mp h0
          cases n with
          | zero =>
            have hxf : (FC.filt p 0).mem x.1 :=
              ((isSubquot_subquot (FC.cpx.obj 0) (topSubgrp _) (FC.filt p 0)).ker_iff trivial).mp hB
            exact ⟨x.1, x.2, hxf, rfl⟩
          | succ m =>
            rcases hB with ⟨qy, hqy⟩
            induction qy using Quot.ind with
            | _ y =>
              let x' := (FC.cpx.obj (m + 1)).add x.1 ((FC.cpx.obj (m + 1)).neg ((FC.cpx.d m).toFun y.1))
              have hx'f : (FC.filt p (m + 1)).mem x' := by
                apply ((isSubquot_subquot (FC.cpx.obj (m + 1)) (topSubgrp _) (FC.filt p (m + 1))).ker_iff trivial).mp
                change (qMap (m + 1)).toFun x' = (qObj (m + 1)).zero
                dsimp [x']
                rw [(qMap (m + 1)).map_add, abHom_map_neg]
                have hdy : (qMap (m + 1)).toFun ((FC.cpx.d m).toFun y.1) = (qMap (m + 1)).toFun x.1 := hqy
                rw [hdy, ab_add_neg]
              have hx'c : IsCocycle FC.cpx (m + 1) x' := by
                dsimp [IsCocycle, x']
                rw [(FC.cpx.d (m + 1)).map_add, abHom_map_neg, x.2, FC.cpx.d_sq, ab_neg_zero,
                  (FC.cpx.obj (m + 2)).zero_add]
              refine ⟨x', hx'c, hx'f, ?_⟩
              apply Quot.sound
              dsimp [sqRel, cobdrySubgrp, IsCobdry, x']
              refine ⟨(FC.cpx.obj m).neg y.1, ?_⟩
              rw [abHom_map_neg, (FC.cpx.obj (m + 1)).add_comm x.1,
                (FC.cpx.obj (m + 1)).add_assoc, ab_add_neg, ab_add_zero]
  · -- dPage commutes with eProj
    intro r p n x hx hdx; rfl
  · -- dPage ∘ dPage = 0
    intro r p n e
    induction e using Quot.ind with
    | _ x =>
      dsimp [dPageImpl, subquotLift, pageProj, subquotProj]
      apply ((isPage_page FC r (p + r + r) (n + 2)).2.1 _ _).mpr
      rw [FC.cpx.d_sq]
      exact (pageDSubgrp FC r (p + r + r) (n + 2)).zero_mem
  · -- H(E_r) ≅ E_{r+1}
    intro r p n
    let kerE : Subgrp (pageAb FC r p n) :=
      { mem := fun e => (dPageImpl FC r p n).toFun e = (pageAb FC r (p + r) (n + 1)).zero
        zero_mem := (dPageImpl FC r p n).map_zero
        add_mem := fun ha hb => by
          rw [(dPageImpl FC r p n).map_add, ha, hb, (pageAb FC r (p + r) (n + 1)).zero_add]
        neg_mem := fun ha => by
          rw [abHom_map_neg, ha, ab_neg_zero] }
    let imE : Subgrp (pageAb FC r p n) :=
      { mem := fun e =>
          e = (pageAb FC r p n).zero ∨
          ∃ (p' m : Nat) (hp : p' + r = p) (hn : m + 1 = n) (y : (pageAb FC r p' m).Carrier),
            (hp ▸ hn ▸ (dPageImpl FC r p' m).toFun y) = e
        zero_mem := Or.inl rfl
        add_mem := fun {a b} ha hb => by
          rcases ha with rfl | ⟨p1, m1, hp1, hn1, y1, rfl⟩
          · rw [(pageAb FC r p n).zero_add]; exact hb
          · rcases hb with rfl | ⟨p2, m2, hp2, hn2, y2, rfl⟩
            · rw [ab_add_zero]; exact Or.inr ⟨p1, m1, hp1, hn1, y1, rfl⟩
            · cases hp1; cases hn1
              have hp12 : p2 = p1 := by omega
              have hm12 : m2 = m1 := by omega
              cases hp12; cases hm12
              exact Or.inr ⟨p1, m1, rfl, rfl, (pageAb FC r p1 m1).add y1 y2,
                by dsimp only; exact (dPageImpl FC r p1 m1).map_add y1 y2⟩
        neg_mem := fun {a} ha => by
          rcases ha with rfl | ⟨p1, m1, hp1, hn1, y1, rfl⟩
          · rw [ab_neg_zero]; exact Or.inl rfl
          · cases hp1; cases hn1
            exact Or.inr ⟨p1, m1, rfl, rfl, (pageAb FC r p1 m1).neg y1,
              by dsimp only; exact abHom_map_neg (dPageImpl FC r p1 m1) y1⟩ }
    let HE := subquotAb (pageAb FC r p n) kerE imE
    let heProj := subquotProj (pageAb FC r p n) kerE imE
    have hZ_sub : ∀ {x}, InPageZ FC (r + 1) p n x → InPageZ FC r p n x := fun hx =>
      ⟨hx.1, FC.filt_antitone (p + r) (n + 1) _ hx.2⟩
    have hZ_ker : ∀ {x} (hx : InPageZ FC (r + 1) p n x),
        kerE.mem (pageProj FC r p n x (hZ_sub hx)) := by
      intro x hx
      apply ((isPage_page FC r (p + r) (n + 1)).2.1 _ _).mpr
      cases r with
      | zero => exact hx.2
      | succ k =>
        refine ⟨(FC.cpx.d n).toFun x, (FC.cpx.obj (n + 1)).zero,
          ⟨hx.2, by rw [FC.cpx.d_sq]; exact (FC.filt _ _).zero_mem⟩,
          (pageBSubgrp FC k (p + (k + 1)) (n + 1)).zero_mem, (ab_add_zero _ _).symm⟩
    let iso : AbHom (pageAb FC (r + 1) p n) HE :=
      subquotLift (pageZSubgrp FC (r + 1) p n) (pageDSubgrp FC (r + 1) p n)
        (fun x hx => heProj (pageProj FC r p n x (hZ_sub hx)) (hZ_ker hx))
        rfl
        (fun _ _ => rfl)
        (fun {a} ha hD => by
          apply (isSubquot_subquot (pageAb FC r p n) kerE imE).ker_iff (hZ_ker ha) |>.mpr
          rcases hD with ⟨u, v, hu, hv, rfl⟩
          have hu_in_Dr : InPageD FC r p n u := by
            cases r with
            | zero => exact hu.1
            | succ k =>
              exact ⟨u, (FC.cpx.obj n).zero,
                ⟨hu.1, FC.filt_antitone (p + 1 + k) (n + 1) _ hu.2⟩,
                (pageBSubgrp FC k p n).zero_mem, (ab_add_zero _ _).symm⟩
          have hvu : pageProj FC r p n ((FC.cpx.obj n).add u v) (hZ_sub ha) =
              pageProj FC r p n v (by
                have := (pageZSubgrp FC r p n).add_mem (hZ_sub ha)
                  ((pageZSubgrp FC r p n).neg_mem ⟨FC.filt_antitone p n u hu.1,
                    FC.filt_antitone (p + r) (n + 1) _ (by
                      have hidx : p + 1 + r = p + r + 1 := by omega
                      rw [← hidx]; exact hu.2)⟩)
                have heq : (FC.cpx.obj n).add ((FC.cpx.obj n).add u v) ((FC.cpx.obj n).neg u) = v := by
                  rw [(FC.cpx.obj n).add_comm u v, (FC.cpx.obj n).add_assoc, ab_add_neg, ab_add_zero]
                rw [heq] at this; exact this) := by
            apply Quot.sound; dsimp [sqRel]
            rw [(FC.cpx.obj n).add_assoc, ab_add_neg, ab_add_zero]
            exact hu_in_Dr
          rw [hvu]
          cases n with
          | zero =>
            left
            apply ((isPage_page FC r p 0).2.1 _ _).mpr
            rw [hv]; exact (pageDSubgrp FC r p 0).zero_mem
          | succ m =>
            rcases hv with ⟨hv1, y, hy1, hy2⟩
            by_cases hrp : r ≤ p
            · right
              refine ⟨p - r, m, by omega, rfl, pageProj FC r (p - r) m y
                ⟨hy1, by rw [hy2, show p - r + r = p by omega]; exact hv1⟩, ?_⟩
              have hgen : ∀ {p1 p2 : Nat} (hp : p1 = p2) (w1 w2 : (FC.cpx.obj (m + 1)).Carrier)
                  (h1 : InPageZ FC r p1 (m + 1) w1) (h2 : InPageZ FC r p2 (m + 1) w2),
                  w1 = w2 → (hp ▸ pageProj FC r p1 (m + 1) w1 h1) = pageProj FC r p2 (m + 1) w2 h2 := by
                intro p1 p2 hp w1 w2 h1 h2 hw; cases hp; subst hw; rfl
              exact hgen (by omega) _ _ _ _ hy2
            · left
              apply ((isPage_page FC r p (m + 1)).2.1 _ _).mpr
              cases r with
              | zero => exact False.elim (hrp (Nat.zero_le p))
              | succ k =>
                have hpk : p - k = 0 := by omega
                have hpk1 : p - (k + 1) = 0 := by omega
                rw [hpk1] at hy1
                exact ⟨(FC.cpx.obj (m + 1)).zero, v,
                  (pageZSubgrp FC k (p + 1) (m + 1)).zero_mem,
                  ⟨hv1, y, by rw [hpk]; exact hy1, hy2⟩,
                  ((FC.cpx.obj (m + 1)).zero_add _).symm⟩)
    refine ⟨kerE, imE, HE, heProj, iso, fun _ => Iff.rfl, fun _ => Iff.rfl,
      isSubquot_subquot (pageAb FC r p n) kerE imE, ?_, ?_⟩
    · -- iso injective
      apply abHom_inj_of_ker_zero iso
      intro e he
      induction e using Quot.ind with
      | _ x =>
        have him := ((isSubquot_subquot (pageAb FC r p n) kerE imE).ker_iff _).mp he
        apply ((isPage_page FC (r + 1) p n).2.1 x.1 x.2).mpr
        have hDr_to_Dr1 : ∀ {w : (FC.cpx.obj n).Carrier}, InPageZ FC (r + 1) p n w →
            InPageD FC r p n w → InPageD FC (r + 1) p n w := by
          intro w hw hDw
          cases r with
          | zero =>
            exact ⟨w, (FC.cpx.obj n).zero, ⟨hDw, hw.2⟩,
              (pageBSubgrp FC 0 p n).zero_mem, (ab_add_zero _ _).symm⟩
          | succ k =>
            rcases hDw with ⟨u, v, hu, hv, rfl⟩
            have hdv : (FC.cpx.d n).toFun v = (FC.cpx.obj (n + 1)).zero := by
              cases n with
              | zero => rw [hv, (FC.cpx.d 0).map_zero]
              | succ m => rcases hv with ⟨_, y, _, rfl⟩; exact FC.cpx.d_sq m y
            have hdu : (FC.filt (p + 1 + (k + 1)) (n + 1)).mem ((FC.cpx.d n).toFun u) := by
              have h1 := hw.2
              rw [(FC.cpx.d n).map_add, hdv, ab_add_zero] at h1
              have hidx : p + (k + 1 + 1) = p + 1 + (k + 1) := by omega
              rw [← hidx]; exact h1
            have hv' : InPageB FC (k + 1) p n v := by
              cases n with
              | zero => exact hv
              | succ m =>
                rcases hv with ⟨hv1, y, hy1, hy2⟩
                exact ⟨hv1, y, filt_mono FC (by omega) hy1, hy2⟩
            exact ⟨u, v, ⟨hu.1, hdu⟩, hv', rfl⟩
        rcases him with h0 | ⟨p', m, hp, hn, y, hy⟩
        · exact hDr_to_Dr1 x.2 (((isPage_page FC r p n).2.1 x.1 (hZ_sub x.2)).mp h0)
        · subst hp; subst hn
          induction y using Quot.ind with
          | _ y0 =>
            have hdiff : InPageD FC r (p' + r) (m + 1)
                ((FC.cpx.obj (m + 1)).add x.1 ((FC.cpx.obj (m + 1)).neg ((FC.cpx.d m).toFun y0.1))) :=
              (sq_mk_eq_iff _ _ _ _ _).mp hy.symm
            have hdiffZ : InPageZ FC (r + 1) (p' + r) (m + 1)
                ((FC.cpx.obj (m + 1)).add x.1 ((FC.cpx.obj (m + 1)).neg ((FC.cpx.d m).toFun y0.1))) := by
              refine ⟨(FC.filt (p' + r) (m + 1)).add_mem x.2.1 ((FC.filt (p' + r) (m + 1)).neg_mem y0.2.2), ?_⟩
              rw [(FC.cpx.d (m + 1)).map_add, abHom_map_neg, FC.cpx.d_sq, ab_neg_zero, ab_add_zero]
              exact x.2.2
            have hdiffD1 := hDr_to_Dr1 hdiffZ hdiff
            have hdyB : InPageB FC r (p' + r) (m + 1) ((FC.cpx.d m).toFun y0.1) :=
              ⟨y0.2.2, y0.1, by rw [show p' + r - r = p' by omega]; exact y0.2.1, rfl⟩
            have hdyD1 : InPageD FC (r + 1) (p' + r) (m + 1) ((FC.cpx.d m).toFun y0.1) :=
              ⟨(FC.cpx.obj (m + 1)).zero, (FC.cpx.d m).toFun y0.1,
                (pageZSubgrp FC r (p' + r + 1) (m + 1)).zero_mem, hdyB,
                ((FC.cpx.obj (m + 1)).zero_add _).symm⟩
            have hsum := (pageDSubgrp FC (r + 1) (p' + r) (m + 1)).add_mem hdiffD1 hdyD1
            rw [(FC.cpx.obj (m + 1)).add_assoc, (FC.cpx.obj (m + 1)).neg_add, ab_add_zero] at hsum
            exact hsum
    · -- iso surjective
      intro q
      induction q using Quot.ind with
      | _ ek =>
        rcases ek with ⟨e, hek⟩
        induction e using Quot.ind with
        | _ x =>
          have hdxD : InPageD FC r (p + r) (n + 1) ((FC.cpx.d n).toFun x.1) :=
            ((isPage_page FC r (p + r) (n + 1)).2.1 _ _).mp hek
          cases r with
          | zero =>
            refine ⟨pageProj FC 1 p n x.1 ⟨x.2.1, hdxD⟩, rfl⟩
          | succ k =>
            rcases hdxD with ⟨u, v, hu, hv, hdx_eq⟩
            rcases hv with ⟨hv1, y, hy1, hy2⟩
            have hy_filt : (FC.filt (p + 1) n).mem y := by
              have hsub : p + (k + 1) - k = p + 1 := by omega
              rw [hsub] at hy1; exact hy1
            have hy_Z : InPageZ FC k (p + 1) n y :=
              ⟨hy_filt, by rw [hy2, show p + 1 + k = p + (k + 1) by omega]; exact hv1⟩
            let x' := (FC.cpx.obj n).add x.1 ((FC.cpx.obj n).neg y)
            have hx'_Z : InPageZ FC (k + 2) p n x' := by
              refine ⟨(FC.filt p n).add_mem x.2.1 ((FC.filt p n).neg_mem (FC.filt_antitone p n y hy_filt)), ?_⟩
              dsimp [x']
              rw [(FC.cpx.d n).map_add, abHom_map_neg, hdx_eq, hy2,
                (FC.cpx.obj (n + 1)).add_assoc, ab_add_neg, ab_add_zero]
              have hidx : p + (k + 2) = p + (k + 1) + 1 := by omega
              rw [hidx]; exact hu.1
            refine ⟨pageProj FC (k + 2) p n x' hx'_Z, ?_⟩
            apply congrArg (Quot.mk (sqRel (pageAb FC (k + 1) p n) kerE imE))
            apply Subtype.ext
            apply Quot.sound
            dsimp [sqRel, x']
            rw [(FC.cpx.obj n).add_comm x.1, (FC.cpx.obj n).add_assoc, ab_add_neg, ab_add_zero]
            exact ⟨(FC.cpx.obj n).neg y, (FC.cpx.obj n).zero,
              (pageZSubgrp FC k (p + 1) n).neg_mem hy_Z,
              (pageBSubgrp FC k p n).zero_mem, (ab_add_zero _ _).symm⟩
  · -- Bounded filtration stabilization & subquotient convergence
    intro hbdd
    refine ⟨fun n c => ?_, fun n c hc => ?_, fun r p n hpn hpr hnr => ?_⟩
    · induction c using Quot.ind with
      | _ x => exact ⟨x.1, x.2, FC.filt_zero n x.1, rfl⟩
    · rcases hc with ⟨x, hx, hxf, rfl⟩
      have hx0 : x = (FC.cpx.obj n).zero := hbdd (n + 1) n x (Nat.lt_succ_self n) hxf
      apply ((isCohomology_cohom FC.cpx n).2.1 x hx).mpr
      rw [hx0]; exact (cobdrySubgrp FC.cpx n).zero_mem
    · have hpr_gt : n + 1 < p + r := by omega
      refine ⟨fun e => ?_, ?_⟩
      · induction e using Quot.ind with
        | _ x =>
          apply ((isPage_page FC r (p + r) (n + 1)).2.1 _ _).mpr
          rw [hbdd (p + r) (n + 1) _ hpr_gt x.2.2]
          exact (pageDSubgrp FC r (p + r) (n + 1)).zero_mem
      · let Fp : Subgrp (cohomAb FC.cpx n) :=
          { mem := InCohomFilt FC p n (cohomAb FC.cpx n) (cohomProj FC.cpx n)
            zero_mem := ⟨(FC.cpx.obj n).zero, (cocycleSubgrp FC.cpx n).zero_mem,
              (FC.filt p n).zero_mem, rfl⟩
            add_mem := fun {a b} ha hb => by
              rcases ha with ⟨xa, hxa, hxaf, rfl⟩
              rcases hb with ⟨xb, hxb, hxbf, rfl⟩
              exact ⟨(FC.cpx.obj n).add xa xb, (cocycleSubgrp FC.cpx n).add_mem hxa hxb,
                (FC.filt p n).add_mem hxaf hxbf, rfl⟩
            neg_mem := fun {a} ha => by
              rcases ha with ⟨xa, hxa, hxaf, rfl⟩
              exact ⟨(FC.cpx.obj n).neg xa, (cocycleSubgrp FC.cpx n).neg_mem hxa,
                (FC.filt p n).neg_mem hxaf, rfl⟩ }
        let Fp1 : Subgrp (cohomAb FC.cpx n) :=
          { mem := InCohomFilt FC (p + 1) n (cohomAb FC.cpx n) (cohomProj FC.cpx n)
            zero_mem := ⟨(FC.cpx.obj n).zero, (cocycleSubgrp FC.cpx n).zero_mem,
              (FC.filt (p + 1) n).zero_mem, rfl⟩
            add_mem := fun {a b} ha hb => by
              rcases ha with ⟨xa, hxa, hxaf, rfl⟩
              rcases hb with ⟨xb, hxb, hxbf, rfl⟩
              exact ⟨(FC.cpx.obj n).add xa xb, (cocycleSubgrp FC.cpx n).add_mem hxa hxb,
                (FC.filt (p + 1) n).add_mem hxaf hxbf, rfl⟩
            neg_mem := fun {a} ha => by
              rcases ha with ⟨xa, hxa, hxaf, rfl⟩
              exact ⟨(FC.cpx.obj n).neg xa, (cocycleSubgrp FC.cpx n).neg_mem hxa,
                (FC.filt (p + 1) n).neg_mem hxaf, rfl⟩ }
        let grH := subquotAb (cohomAb FC.cpx n) Fp Fp1
        let grProj := subquotProj (cohomAb FC.cpx n) Fp Fp1
        have hZ_cocycle : ∀ {x}, InPageZ FC r p n x → IsCocycle FC.cpx n x := fun hx =>
          hbdd (p + r) (n + 1) _ hpr_gt hx.2
        let convIso : AbHom (pageAb FC r p n) grH :=
          subquotLift (pageZSubgrp FC r p n) (pageDSubgrp FC r p n)
            (fun x hx => grProj (cohomProj FC.cpx n x (hZ_cocycle hx))
              ⟨x, hZ_cocycle hx, hx.1, rfl⟩)
            rfl
            (fun _ _ => rfl)
            (fun {a} ha hD => by
              apply ((isSubquot_subquot (cohomAb FC.cpx n) Fp Fp1).ker_iff _).mpr
              cases r with
              | zero => exact False.elim (by omega)
              | succ k =>
                rcases hD with ⟨u, v, hu, hv, rfl⟩
                have huc : IsCocycle FC.cpx n u :=
                  hbdd (p + 1 + k) (n + 1) _ (by omega) hu.2
                refine ⟨u, huc, hu.1, ?_⟩
                apply Quot.sound; dsimp [sqRel, cobdrySubgrp]
                have heq : (FC.cpx.obj n).add u ((FC.cpx.obj n).neg ((FC.cpx.obj n).add u v)) =
                    (FC.cpx.obj n).neg v := by
                  rw [ab_neg_add_distrib, ← (FC.cpx.obj n).add_assoc, ab_add_neg, (FC.cpx.obj n).zero_add]
                rw [heq]
                apply (cobdrySubgrp FC.cpx n).neg_mem
                cases n with
                | zero => exact hv
                | succ m => rcases hv with ⟨_, y, _, hy⟩; exact ⟨y, hy⟩)
        refine ⟨Fp, Fp1, grH, grProj, convIso, fun _ => Iff.rfl, fun _ => Iff.rfl,
          isSubquot_subquot (cohomAb FC.cpx n) Fp Fp1, ⟨?_, ?_⟩, fun x hxZ hxC hxF => rfl⟩
        · -- convIso injective
          apply abHom_inj_of_ker_zero convIso
          intro e he
          induction e using Quot.ind with
          | _ x =>
            have hFp1 := ((isSubquot_subquot (cohomAb FC.cpx n) Fp Fp1).ker_iff _).mp he
            rcases hFp1 with ⟨u, huc, huf, hueq⟩
            have hdiff := (sq_mk_eq_iff _ _ _ _ _).mp hueq.symm
            apply ((isPage_page FC r p n).2.1 x.1 x.2).mpr
            cases r with
            | zero => exact False.elim (by omega)
            | succ k =>
              let v := (FC.cpx.obj n).add x.1 ((FC.cpx.obj n).neg u)
              have huZ : InPageZ FC k (p + 1) n u :=
                ⟨huf, by rw [huc]; exact (FC.filt _ _).zero_mem⟩
              have hvB : InPageB FC k p n v := by
                cases n with
                | zero => exact hdiff
                | succ m =>
                  rcases hdiff with ⟨y, hy⟩
                  have hpk : p - k = 0 := by omega
                  exact ⟨(FC.filt p (m + 1)).add_mem x.2.1 ((FC.filt p (m + 1)).neg_mem (FC.filt_antitone p (m + 1) u huf)),
                    y, by rw [hpk]; exact FC.filt_zero m y, hy⟩
              refine ⟨u, v, huZ, hvB, ?_⟩
              dsimp [v]
              rw [(FC.cpx.obj n).add_comm x.1, ← (FC.cpx.obj n).add_assoc, ab_add_neg,
                (FC.cpx.obj n).zero_add]
        · -- convIso surjective
          intro q
          induction q using Quot.ind with
          | _ cf =>
            rcases cf with ⟨c, ⟨x, hxc, hxf, rfl⟩⟩
            have hxZ : InPageZ FC r p n x :=
              ⟨hxf, by rw [hxc]; exact (FC.filt _ _).zero_mem⟩
            exact ⟨pageProj FC r p n x hxZ, rfl⟩

/-! ### Section 3: Part 2 — First-Quadrant Double Complex `Tot(K)` and `E_0, E_1, E_2` -/

private def totCarrier (K : DoubleCpx) (n : Nat) : Type :=
  ∀ (p q : Nat), p + q = n → (K.obj p q).Carrier

private def totAbGrp (K : DoubleCpx) (n : Nat) : AbGrp where
  Carrier := totCarrier K n
  zero := fun p q _ => (K.obj p q).zero
  add := fun x y p q h => (K.obj p q).add (x p q h) (y p q h)
  neg := fun x p q h => (K.obj p q).neg (x p q h)
  add_assoc := fun a b c => funext fun p => funext fun q => funext fun h =>
    (K.obj p q).add_assoc (a p q h) (b p q h) (c p q h)
  add_comm := fun a b => funext fun p => funext fun q => funext fun h =>
    (K.obj p q).add_comm (a p q h) (b p q h)
  zero_add := fun a => funext fun p => funext fun q => funext fun h =>
    (K.obj p q).zero_add (a p q h)
  neg_add := fun a => funext fun p => funext fun q => funext fun h =>
    (K.obj p q).neg_add (a p q h)

private def totDiff (K : DoubleCpx) (n : Nat) (x : totCarrier K n) : totCarrier K (n + 1) :=
  fun p q hpq =>
    match p, q, hpq with
    | 0, 0, hpq => False.elim (Nat.succ_ne_zero n hpq.symm)
    | 0, q' + 1, hpq => (K.dv 0 q').toFun (x 0 q' (Nat.succ.inj hpq))
    | p' + 1, 0, hpq => (K.dh p' 0).toFun (x p' 0 (by omega))
    | p' + 1, q' + 1, hpq =>
        (K.obj (p' + 1) (q' + 1)).add
          ((K.dh p' (q' + 1)).toFun (x p' (q' + 1) (by omega)))
          ((K.dv (p' + 1) q').toFun (x (p' + 1) q' (by omega)))

private def totCochainCpx (K : DoubleCpx) : CochainCpx where
  obj := totAbGrp K
  d := fun n =>
    { toFun := totDiff K n
      map_zero := by
        funext p q hpq
        cases p with
        | zero =>
          cases q with
          | zero => exact False.elim (Nat.succ_ne_zero n hpq.symm)
          | succ q' => exact (K.dv 0 q').map_zero
        | succ p' =>
          cases q with
          | zero => exact (K.dh p' 0).map_zero
          | succ q' =>
            dsimp [totDiff, totAbGrp]
            rw [(K.dh p' (q' + 1)).map_zero, (K.dv (p' + 1) q').map_zero,
              (K.obj (p' + 1) (q' + 1)).zero_add]
      map_add := fun x y => by
        funext p q hpq
        cases p with
        | zero =>
          cases q with
          | zero => exact False.elim (Nat.succ_ne_zero n hpq.symm)
          | succ q' => exact (K.dv 0 q').map_add _ _
        | succ p' =>
          cases q with
          | zero => exact (K.dh p' 0).map_add _ _
          | succ q' =>
            dsimp [totDiff, totAbGrp]
            rw [(K.dh p' (q' + 1)).map_add, (K.dv (p' + 1) q').map_add]
            let A := K.obj (p' + 1) (q' + 1)
            rw [A.add_assoc, ← A.add_assoc ((K.dh p' (q' + 1)).toFun (y p' (q' + 1) _)),
              A.add_comm ((K.dh p' (q' + 1)).toFun (y p' (q' + 1) _)),
              A.add_assoc, ← A.add_assoc] }
  d_sq := fun n x => by
    funext p q hpq
    cases p with
    | zero =>
      cases q with
      | zero => exact False.elim (by omega)
      | succ q' =>
        cases q' with
        | zero => exact False.elim (by omega)
        | succ q'' => exact K.dv_sq 0 q'' _
    | succ p' =>
      cases q with
      | zero =>
        cases p' with
        | zero => exact False.elim (by omega)
        | succ p'' => exact K.dh_sq p'' 0 _
      | succ q' =>
        dsimp [totDiff, totAbGrp]
        cases p' with
        | zero =>
          cases q' with
          | zero => exact K.anti_comm 0 0 _
          | succ q'' =>
            rw [(K.dv 1 (q'' + 1)).map_add, K.dv_sq 1 q'', ab_add_zero]
            exact K.anti_comm 0 (q'' + 1) _
        | succ p'' =>
          cases q' with
          | zero =>
            rw [(K.dh (p'' + 1) 1).map_add, K.dh_sq p'' 1, (K.obj (p'' + 2) 1).zero_add]
            exact K.anti_comm (p'' + 1) 0 _
          | succ q'' =>
            rw [(K.dh (p'' + 1) (q'' + 2)).map_add, K.dh_sq p'' (q'' + 2),
              (K.obj (p'' + 2) (q'' + 2)).zero_add,
              (K.dv (p'' + 2) (q'' + 1)).map_add, K.dv_sq (p'' + 2) q'', ab_add_zero]
            exact K.anti_comm (p'' + 1) (q'' + 1) _

private def totFilteredCpx (K : DoubleCpx) : FilteredCochainCpx where
  cpx := totCochainCpx K
  filt := fun p n =>
    { mem := fun x => ∀ (p' q' : Nat) (h : p' + q' = n), p' < p → x p' q' h = (K.obj p' q').zero
      zero_mem := fun _ _ _ _ => rfl
      add_mem := fun ha hb p' q' h hlt => by
        dsimp [totCochainCpx, totAbGrp]
        rw [ha p' q' h hlt, hb p' q' h hlt, (K.obj p' q').zero_add]
      neg_mem := fun ha p' q' h hlt => by
        dsimp [totCochainCpx, totAbGrp]
        rw [ha p' q' h hlt, ab_neg_zero] }
  filt_zero := fun _ _ _ _ _ hlt => False.elim (Nat.not_lt_zero _ hlt)
  filt_antitone := fun p n x hx p' q' h hlt => hx p' q' h (Nat.lt_succ_of_lt hlt)
  d_preserves := fun p n x hx p' q' h hlt => by
    cases p' with
    | zero =>
      cases q' with
      | zero => exact False.elim (by omega)
      | succ q'' =>
        dsimp [totCochainCpx, totDiff]
        rw [hx 0 q'' (Nat.succ.inj h) hlt, (K.dv 0 q'').map_zero]
    | succ p'' =>
      cases q' with
      | zero =>
        dsimp [totCochainCpx, totDiff]
        rw [hx p'' 0 (by omega) (Nat.lt_trans (Nat.lt_succ_self p'') hlt), (K.dh p'' 0).map_zero]
      | succ q'' =>
        dsimp [totCochainCpx, totDiff]
        rw [hx p'' (q'' + 1) (by omega) (Nat.lt_trans (Nat.lt_succ_self p'') hlt),
          (K.dh p'' (q'' + 1)).map_zero,
          hx (p'' + 1) q'' (by omega) hlt, (K.dv (p'' + 1) q'').map_zero,
          (K.obj (p'' + 1) (q'' + 1)).zero_add]

private lemma totFiltered_bounded (K : DoubleCpx) : IsBoundedFilt (totFilteredCpx K) := by
  intro p n x hnp hx
  funext p' q' h
  exact hx p' q' h (by omega)

/-- Single-bidegree embedding of `a : K.obj p q` into `Tot^{p+q}(K)`. -/
private def totSingle (K : DoubleCpx) (p q : Nat) (a : (K.obj p q).Carrier) : totCarrier K (p + q) :=
  fun p' q' _ =>
    if hp : p' = p then
      if hq : q' = q then hp ▸ hq ▸ a else (K.obj p' q').zero
    else (K.obj p' q').zero

private lemma totSingle_self (K : DoubleCpx) (p q : Nat) (a : (K.obj p q).Carrier) :
    totSingle K p q a p q rfl = a := by
  dsimp [totSingle]; simp only [↓reduceIte]

private lemma totSingle_ne (K : DoubleCpx) (p q : Nat) (a : (K.obj p q).Carrier)
    {p' q' : Nat} (hpq : p' + q' = p + q) (hne : p' ≠ p) :
    totSingle K p q a p' q' hpq = (K.obj p' q').zero := by
  dsimp [totSingle]; rw [dif_neg hne]

private lemma totSingle_filt (K : DoubleCpx) (p q : Nat) (a : (K.obj p q).Carrier) :
    ((totFilteredCpx K).filt p (p + q)).mem (totSingle K p q a) :=
  fun _ _ hpq hlt => totSingle_ne K p q a hpq (Nat.ne_of_lt hlt)

private def totIso0 (K : DoubleCpx) (p q : Nat) :
    AbHom (pageAb (totFilteredCpx K) 0 p (p + q)) (K.obj p q) :=
  subquotLift (pageZSubgrp (totFilteredCpx K) 0 p (p + q))
    (pageDSubgrp (totFilteredCpx K) 0 p (p + q))
    (fun x _ => x p q rfl)
    rfl
    (fun _ _ => rfl)
    (fun _ hD => hD p q rfl (Nat.lt_succ_self p))

private lemma totIso0_iso (K : DoubleCpx) (p q : Nat) : IsAbIso (totIso0 K p q) := by
  constructor
  · apply abHom_inj_of_ker_zero (totIso0 K p q)
    intro e he
    induction e using Quot.ind with
    | _ x =>
      apply ((isPage_page (totFilteredCpx K) 0 p (p + q)).2.1 x.1 x.2).mpr
      intro p' q' hpq hlt
      by_cases hp : p' = p
      · subst hp
        have hqq : q' = q := by omega
        subst hqq; exact he
      · exact x.2.1 p' q' hpq (by omega)
  · intro a
    refine ⟨pageProj (totFilteredCpx K) 0 p (p + q) (totSingle K p q a)
      ⟨totSingle_filt K p q a, (totFilteredCpx K).d_preserves p (p + q) _ (totSingle_filt K p q a)⟩, ?_⟩
    exact totSingle_self K p q a

private lemma totIso0_comm (K : DoubleCpx) (p q : Nat) (e : (pageAb (totFilteredCpx K) 0 p (p + q)).Carrier) :
    (totIso0 K p (q + 1)).toFun ((dPageImpl (totFilteredCpx K) 0 p (p + q)).toFun e) =
      (K.dv p q).toFun ((totIso0 K p q).toFun e) := by
  induction e using Quot.ind with
  | _ x =>
    cases p with
    | zero => rfl
    | succ p' =>
      dsimp [totIso0, dPageImpl, subquotLift, pageProj, subquotProj, totFilteredCpx, totCochainCpx, totDiff]
      rw [x.2.1 p' (q + 1) (by omega) (Nat.lt_succ_self p'), (K.dh p' (q + 1)).map_zero,
        (K.obj (p' + 1) (q + 1)).zero_add]

private def hvCpxImpl (K : DoubleCpx) (q : Nat) : CochainCpx where
  obj := fun p => cohomAb (vertCpx K p) q
  d := fun p =>
    subquotLift (cocycleSubgrp (vertCpx K p) q) (cobdrySubgrp (vertCpx K p) q)
      (fun x hx => cohomProj (vertCpx K (p + 1)) q ((K.dh p q).toFun x) (by
        dsimp [IsCocycle, vertCpx] at hx ⊢
        have h := K.anti_comm p q x
        rw [hx, (K.dh p (q + 1)).map_zero, (K.obj (p + 1) (q + 1)).zero_add] at h
        exact h))
      (by
        dsimp [cohomProj, subquotProj, cohomAb, subquotAb]
        exact congrArg (Quot.mk _) (Subtype.ext (K.dh p q).map_zero))
      (fun _ _ => by
        dsimp [cohomProj, subquotProj, cohomAb, subquotAb]
        exact congrArg (Quot.mk _) (Subtype.ext ((K.dh p q).map_add _ _)))
      (fun {a} _ hB => by
        apply ((isCohomology_cohom (vertCpx K (p + 1)) q).2.1 _ _).mpr
        cases q with
        | zero =>
          dsimp [IsCobdry, vertCpx] at hB ⊢
          rw [hB, (K.dh p 0).map_zero]
        | succ q' =>
          rcases hB with ⟨y_raw, hy_raw⟩
          let y : (K.obj p q').Carrier := y_raw
          have hy : (K.dv p q').toFun y = a := hy_raw
          refine ⟨(K.obj (p + 1) q').neg ((K.dh p q').toFun y), ?_⟩
          dsimp [vertCpx]
          rw [abHom_map_neg, ← hy]
          have h := K.anti_comm p q' y
          rw [(K.obj (p + 1) (q' + 1)).add_comm] at h
          exact (ab_eq_neg_of_add_eq_zero (K.obj (p + 1) (q' + 1)) h).symm)
  d_sq := fun p c => by
    induction c using Quot.ind with
    | _ x =>
      dsimp [subquotLift, cohomProj, subquotProj]
      apply ((isCohomology_cohom (vertCpx K (p + 2)) q).2.1 _ _).mpr
      let x0 : (K.obj p q).Carrier := x.1
      change IsCobdry (vertCpx K (p + 2)) q ((K.dh (p + 1) q).toFun ((K.dh p q).toFun x0))
      rw [K.dh_sq]
      exact (cobdrySubgrp (vertCpx K (p + 2)) q).zero_mem

private theorem part2_double_cpx (K : DoubleCpx) :
    ∃ (Tot : FilteredCochainCpx),
      IsBoundedFilt Tot ∧
      ∃ (E0 E1 E2 : Nat → Nat → AbGrp)
        (e0Proj : ∀ p q x, InPageZ Tot 0 p (p + q) x → (E0 p q).Carrier)
        (e1Proj : ∀ p q x, InPageZ Tot 1 p (p + q) x → (E1 p q).Carrier)
        (e2Proj : ∀ p q x, InPageZ Tot 2 p (p + q) x → (E2 p q).Carrier)
        (d0 : ∀ p q, AbHom (E0 p q) (E0 p (q + 1)))
        (d1 : ∀ p q, AbHom (E1 p q) (E1 (p + 1) q))
        (HvCpx : Nat → CochainCpx)
        (hvProj : ∀ p q x, IsCocycle (vertCpx K p) q x → ((HvCpx q).obj p).Carrier)
        (HhHv : Nat → Nat → AbGrp)
        (hhProj : ∀ p q y, IsCocycle (HvCpx q) p y → (HhHv p q).Carrier)
        (iso0 : ∀ p q, AbHom (E0 p q) (K.obj p q))
        (iso1 : ∀ p q, AbHom (E1 p q) ((HvCpx q).obj p))
        (iso2 : ∀ p q, AbHom (E2 p q) (HhHv p q)),
        (∀ p q, IsPage Tot 0 p (p + q) (E0 p q) (e0Proj p q)) ∧
        (∀ p q, IsPage Tot 1 p (p + q) (E1 p q) (e1Proj p q)) ∧
        (∀ p q, IsPage Tot 2 p (p + q) (E2 p q) (e2Proj p q)) ∧
        (∀ p q, IsCohomology (vertCpx K p) q ((HvCpx q).obj p) (hvProj p q)) ∧
        (∀ p q, IsCohomology (HvCpx q) p (HhHv p q) (hhProj p q)) ∧
        (∀ p q x (hx : InPageZ Tot 0 p (p + q) x)
           (hdx : InPageZ Tot 0 p (p + (q + 1)) ((Tot.cpx.d (p + q)).toFun x)),
          (d0 p q).toFun (e0Proj p q x hx) = e0Proj p (q + 1) ((Tot.cpx.d (p + q)).toFun x) hdx) ∧
        (∀ p q x (hx : InPageZ Tot 1 p (p + q) x)
           (hdx : InPageZ Tot 1 (p + 1) ((p + 1) + q) ((Nat.succ_add p q).symm ▸ (Tot.cpx.d (p + q)).toFun x)),
          (d1 p q).toFun (e1Proj p q x hx) =
            e1Proj (p + 1) q ((Nat.succ_add p q).symm ▸ (Tot.cpx.d (p + q)).toFun x) hdx) ∧
        (∀ p q, IsAbIso (iso0 p q)) ∧
        (∀ p q e, (iso0 p (q + 1)).toFun ((d0 p q).toFun e) = (K.dv p q).toFun ((iso0 p q).toFun e)) ∧
        (∀ p q, IsAbIso (iso1 p q)) ∧
        (∀ p q e, (iso1 (p + 1) q).toFun ((d1 p q).toFun e) = ((HvCpx q).d p).toFun ((iso1 p q).toFun e)) ∧
        (∀ p q, IsAbIso (iso2 p q)) ∧
        (∀ p q x hx hdx,
          ((HvCpx q).d p).toFun (hvProj p q x hx) = hvProj (p + 1) q ((K.dh p q).toFun x) hdx) := by
  let Tot := totFilteredCpx K
  let E0 : Nat → Nat → AbGrp := fun p q => pageAb Tot 0 p (p + q)
  let E1 : Nat → Nat → AbGrp := fun p q => pageAb Tot 1 p (p + q)
  let E2 : Nat → Nat → AbGrp := fun p q => pageAb Tot 2 p (p + q)
  let d0 : ∀ p q, AbHom (E0 p q) (E0 p (q + 1)) := fun p q => dPageImpl Tot 0 p (p + q)
  let d1 : ∀ p q, AbHom (E1 p q) (E1 (p + 1) q) := fun p q =>
    subquotLift (pageZSubgrp Tot 1 p (p + q)) (pageDSubgrp Tot 1 p (p + q))
      (fun x hx => pageProj Tot 1 (p + 1) ((p + 1) + q)
        ((Nat.succ_add p q).symm ▸ (Tot.cpx.d (p + q)).toFun x)
        (by
          have hgen : ∀ {m1 m2 : Nat} (hm : m1 = m2) (w : (Tot.cpx.obj m1).Carrier),
              InPageZ Tot 1 (p + 1) m1 w → InPageZ Tot 1 (p + 1) m2 (hm ▸ w) := by
            intro m1 m2 hm w hw; cases hm; exact hw
          exact hgen (Nat.succ_add p q).symm _ (d_maps_pageZ Tot 1 p (p + q) hx)))
      (by
        dsimp [pageProj, subquotProj, pageAb, subquotAb]
        apply Quot.sound; dsimp [sqRel]
        have hgen : ∀ {m1 m2 : Nat} (hm : m1 = m2) (w : (Tot.cpx.obj m1).Carrier),
            w = (Tot.cpx.obj m1).zero →
            InPageD Tot 1 (p + 1) m2 ((Tot.cpx.obj m2).add (hm ▸ w) ((Tot.cpx.obj m2).neg (Tot.cpx.obj m2).zero)) := by
          intro m1 m2 hm w hw; cases hm
          rw [hw, ab_neg_zero, (Tot.cpx.obj m1).zero_add]
          exact (pageDSubgrp Tot 1 (p + 1) m1).zero_mem
        exact hgen (Nat.succ_add p q).symm _ (Tot.cpx.d (p + q)).map_zero)
      (fun {a b} _ _ => by
        dsimp [pageProj, subquotProj, pageAb, subquotAb]
        apply congrArg (Quot.mk _)
        apply Subtype.ext
        dsimp only
        have hgen : ∀ {m1 m2 : Nat} (hm : m1 = m2) (u v : (Tot.cpx.obj m1).Carrier),
            hm ▸ (Tot.cpx.obj m1).add u v = (Tot.cpx.obj m2).add (hm ▸ u) (hm ▸ v) := by
          intro m1 m2 hm u v; cases hm; rfl
        rw [(Tot.cpx.d (p + q)).map_add]
        exact hgen (Nat.succ_add p q).symm _ _)
      (fun {a} _ hD => by
        apply ((isPage_page Tot 1 (p + 1) ((p + 1) + q)).2.1 _ _).mpr
        have hgen : ∀ {m1 m2 : Nat} (hm : m1 = m2) (w : (Tot.cpx.obj m1).Carrier),
            InPageD Tot 1 (p + 1) m1 w → InPageD Tot 1 (p + 1) m2 (hm ▸ w) := by
          intro m1 m2 hm w hw; cases hm; exact hw
        exact hgen (Nat.succ_add p q).symm _ (d_maps_pageD_clean Tot 1 p (p + q) hD))
  -- Helper: for x ∈ Z_1^{p, p+q}, x p q rfl is a vertical cocycle
  have hZ1_vcoc : ∀ p q {x}, InPageZ Tot 1 p (p + q) x → IsCocycle (vertCpx K p) q (x p q rfl) := by
    intro p q x hx
    have h1 := hx.2 p (q + 1) rfl (Nat.lt_succ_self p)
    cases p with
    | zero => exact h1
    | succ p' =>
      dsimp [Tot, totFilteredCpx, totCochainCpx, totDiff] at h1
      rw [hx.1 p' (q + 1) (by omega) (Nat.lt_succ_self p'), (K.dh p' (q + 1)).map_zero,
        (K.obj (p' + 1) (q + 1)).zero_add] at h1
      exact h1
  let iso1 : ∀ p q, AbHom (E1 p q) ((hvCpxImpl K q).obj p) := fun p q =>
    subquotLift (pageZSubgrp Tot 1 p (p + q)) (pageDSubgrp Tot 1 p (p + q))
      (fun x hx => cohomProj (vertCpx K p) q (x p q rfl) (hZ1_vcoc p q hx))
      rfl
      (fun _ _ => rfl)
      (fun {a} ha hD => by
        rcases hD with ⟨u, v, hu, hv, rfl⟩
        apply ((isCohomology_cohom (vertCpx K p) q).2.1 _ _).mpr
        have hu0 : u p q rfl = (K.obj p q).zero := hu.1 p q rfl (Nat.lt_succ_self p)
        dsimp [Tot, totFilteredCpx, totCochainCpx, totAbGrp]
        rw [hu0, (K.obj p q).zero_add]
        cases q with
        | zero =>
          cases p with
          | zero => exact congrFun (congrFun (congrFun hv 0) 0) rfl
          | succ p' =>
            rcases hv with ⟨_, y, hy1, rfl⟩
            dsimp [Tot, totFilteredCpx, totCochainCpx, totDiff, IsCobdry, vertCpx]
            rw [hy1 p' 0 rfl (Nat.lt_succ_self p'), (K.dh p' 0).map_zero]
        | succ q' =>
          rcases hv with ⟨_, y, hy1, rfl⟩
          refine ⟨y p q' rfl, ?_⟩
          cases p with
          | zero => rfl
          | succ p' =>
            dsimp [Tot, totFilteredCpx, totCochainCpx, totDiff, vertCpx]
            have hlt : p' + (q' + 1) = (p' + 1).add q' := by change p' + (q' + 1) = p' + 1 + q'; omega
            rw [hy1 p' (q' + 1) hlt (Nat.lt_succ_self p'), (K.dh p' (q' + 1)).map_zero,
              (K.obj (p' + 1) (q' + 1)).zero_add])
  -- Helper: for x ∈ Z_2^{p, p+q}, [x p q rfl] is a horizontal cocycle in hvCpxImpl K q
  have hZ2_sub_Z1 : ∀ p q {x}, InPageZ Tot 2 p (p + q) x → InPageZ Tot 1 p (p + q) x :=
    fun p q _ hx => ⟨hx.1, Tot.filt_antitone (p + 1) (p + q + 1) _ hx.2⟩
  have hZ2_hcoc : ∀ p q {x} (hx : InPageZ Tot 2 p (p + q) x),
      IsCocycle (hvCpxImpl K q) p (cohomProj (vertCpx K p) q (x p q rfl) (hZ1_vcoc p q (hZ2_sub_Z1 p q hx))) := by
    intro p q x hx
    apply ((isCohomology_cohom (vertCpx K (p + 1)) q).2.1 _ _).mpr
    have h1 := hx.2 (p + 1) q (by omega) (Nat.lt_succ_self (p + 1))
    cases q with
    | zero => exact h1
    | succ q' =>
      dsimp [Tot, totFilteredCpx, totCochainCpx, totDiff] at h1
      rw [(K.obj (p + 1) (q' + 1)).add_comm] at h1
      refine ⟨(K.obj (p + 1) q').neg (x (p + 1) q' (by omega)), ?_⟩
      dsimp [vertCpx]
      rw [abHom_map_neg]
      exact (ab_eq_neg_of_add_eq_zero (K.obj (p + 1) (q' + 1)) h1).symm
  let iso2 : ∀ p q, AbHom (E2 p q) (cohomAb (hvCpxImpl K q) p) := fun p q =>
    subquotLift (pageZSubgrp Tot 2 p (p + q)) (pageDSubgrp Tot 2 p (p + q))
      (fun x hx => cohomProj (hvCpxImpl K q) p
        (cohomProj (vertCpx K p) q (x p q rfl) (hZ1_vcoc p q (hZ2_sub_Z1 p q hx)))
        (hZ2_hcoc p q hx))
      rfl
      (fun _ _ => rfl)
      (fun {a} ha hD => by
        rcases hD with ⟨u, v, hu, hv, rfl⟩
        apply ((isCohomology_cohom (hvCpxImpl K q) p).2.1 _ _).mpr
        have hu0 : u p q rfl = (K.obj p q).zero := hu.1 p q rfl (Nat.lt_succ_self p)
        cases p with
        | zero =>
          dsimp [IsCobdry]
          apply ((isCohomology_cohom (vertCpx K 0) q).2.1 _ _).mpr
          dsimp [Tot, totFilteredCpx, totCochainCpx, totAbGrp]
          rw [hu0, (K.obj 0 q).zero_add]
          cases q with
          | zero => exact congrFun (congrFun (congrFun hv 0) 0) rfl
          | succ q' =>
            rcases hv with ⟨_, y, _, rfl⟩
            exact ⟨y 0 q' rfl, rfl⟩
        | succ p' =>
          have hcastB : ∀ {m1 m2 : Nat} (hm : m1 = m2) (w : (Tot.cpx.obj m1).Carrier),
              InPageB Tot 1 (p' + 1) m1 w → InPageB Tot 1 (p' + 1) m2 (hm ▸ w) := by
            intro m1 m2 hm w hw; cases hm; exact hw
          have hv' := hcastB (Nat.succ_add p' q) v hv
          rcases hv' with ⟨hv1, y, hy1, hy2⟩
          have hy_vcoc : IsCocycle (vertCpx K p') q (y p' q rfl) := by
            have h1 := hv1 p' (q + 1) (by omega) (Nat.lt_succ_self p')
            rw [← hy2] at h1
            cases p' with
            | zero => exact h1
            | succ p'' =>
              dsimp [Tot, totFilteredCpx, totCochainCpx, totDiff] at h1
              rw [hy1 p'' (q + 1) (by omega) (Nat.lt_succ_self p''), (K.dh p'' (q + 1)).map_zero,
                (K.obj (p'' + 1) (q + 1)).zero_add] at h1
              exact h1
          refine ⟨cohomProj (vertCpx K p') q (y p' q rfl) hy_vcoc, ?_⟩
          apply Quot.sound; dsimp [sqRel, cobdrySubgrp]
          have hcast_at : ∀ {m1 m2 : Nat} (hm : m1 = m2) (w : (Tot.cpx.obj m1).Carrier)
              (h : p' + 1 + q = m2), (hm ▸ w) (p' + 1) q h = w (p' + 1) q (h.trans hm.symm) := by
            intro m1 m2 hm w h; cases hm; rfl
          have hv_eq : ((Tot.cpx.d (p' + q)).toFun y) (p' + 1) q (Nat.succ_add p' q) = v (p' + 1) q rfl := by
            have h1 := congrFun (congrFun (congrFun hy2 (p' + 1)) q) (Nat.succ_add p' q)
            rw [hcast_at (Nat.succ_add p' q) v (Nat.succ_add p' q)] at h1
            exact h1
          dsimp [Tot, totFilteredCpx, totCochainCpx, totAbGrp]
          rw [hu0, (K.obj (p' + 1) q).zero_add, ← hv_eq]
          cases q with
          | zero =>
            dsimp [vertCpx, IsCobdry, Tot, totFilteredCpx, totCochainCpx, totDiff]
            exact ab_add_neg (K.obj (p' + 1) 0) _
          | succ q' =>
            refine ⟨(K.obj (p' + 1) q').neg (y (p' + 1) q' (by omega)), ?_⟩
            dsimp [vertCpx, Tot, totFilteredCpx, totCochainCpx, totDiff]
            rw [abHom_map_neg, ab_neg_add_distrib, ← (K.obj (p' + 1) (q' + 1)).add_assoc,
              ab_add_neg, (K.obj (p' + 1) (q' + 1)).zero_add])
  refine ⟨Tot, totFiltered_bounded K, E0, E1, E2,
    fun p q => pageProj Tot 0 p (p + q),
    fun p q => pageProj Tot 1 p (p + q),
    fun p q => pageProj Tot 2 p (p + q),
    d0, d1, hvCpxImpl K, fun p q => cohomProj (vertCpx K p) q,
    fun p q => cohomAb (hvCpxImpl K q) p, fun p q => cohomProj (hvCpxImpl K q) p,
    totIso0 K, iso1, iso2,
    fun p q => isPage_page Tot 0 p (p + q),
    fun p q => isPage_page Tot 1 p (p + q),
    fun p q => isPage_page Tot 2 p (p + q),
    fun p q => isCohomology_cohom (vertCpx K p) q,
    fun p q => isCohomology_cohom (hvCpxImpl K q) p,
    fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl,
    totIso0_iso K, totIso0_comm K,
    ?_, ?_, ?_, fun _ _ _ _ _ => rfl⟩
  · -- iso1 is an isomorphism
    intro p q
    constructor
    · apply abHom_inj_of_ker_zero (iso1 p q)
      intro e he
      induction e using Quot.ind with
      | _ x =>
        have hB := ((isCohomology_cohom (vertCpx K p) q).2.1 _ _).mp he
        apply ((isPage_page Tot 1 p (p + q)).2.1 x.1 x.2).mpr
        cases q with
        | zero =>
          refine ⟨x.1, (Tot.cpx.obj (p + 0)).zero, ⟨?_, ?_⟩,
            (pageBSubgrp Tot 0 p (p + 0)).zero_mem, (ab_add_zero _ _).symm⟩
          · intro p' q' hpq hlt
            by_cases hp : p' = p
            · subst hp
              have hq : q' = 0 := by omega
              subst hq
              exact hB
            · exact x.2.1 p' q' hpq (by omega)
          · exact Tot.d_preserves (p + 1) (p + 0) x.1 (fun p' q' hpq hlt => by
              by_cases hp : p' = p
              · subst hp
                have hq : q' = 0 := by omega
                subst hq
                exact hB
              · exact x.2.1 p' q' hpq (by omega))
        | succ q' =>
          rcases hB with ⟨y_raw, hy_raw⟩
          let y : (K.obj p q').Carrier := y_raw
          have hy : (K.dv p q').toFun y = x.1 p (q' + 1) rfl := hy_raw
          let ytot : (Tot.cpx.obj (p + q')).Carrier := totSingle K p q' y
          have hy_filt : (Tot.filt p (p + q')).mem ytot := totSingle_filt K p q' y
          let dy := (Tot.cpx.d (p + q')).toFun ytot
          have hdy_pq : dy p (q' + 1) rfl = x.1 p (q' + 1) rfl := by
            cases p with
            | zero =>
              dsimp [dy, ytot, Tot, totFilteredCpx, totCochainCpx, totDiff]
              rw [totSingle_self]; exact hy
            | succ p' =>
              dsimp [dy, ytot, Tot, totFilteredCpx, totCochainCpx, totDiff]
              rw [totSingle_ne K (p' + 1) q' y (by omega) (Nat.ne_of_lt (Nat.lt_succ_self p')),
                (K.dh p' (q' + 1)).map_zero, (K.obj (p' + 1) (q' + 1)).zero_add,
                totSingle_self]
              exact hy
          let u := (Tot.cpx.obj (p + (q' + 1))).add x.1 ((Tot.cpx.obj (p + (q' + 1))).neg dy)
          have hu_filt : (Tot.filt (p + 1) (p + (q' + 1))).mem u := by
            intro p' q'' hpq hlt
            dsimp [u, Tot, totFilteredCpx, totCochainCpx, totAbGrp]
            by_cases hp : p' = p
            · subst hp
              have hqq : q'' = q' + 1 := by omega
              subst hqq
              rw [hdy_pq, ab_add_neg]
            · dsimp [dy]
              rw [x.2.1 p' q'' hpq (by omega),
                Tot.d_preserves p (p + q') ytot hy_filt p' q'' hpq (by omega),
                ab_neg_zero, (K.obj p' q'').zero_add]
          refine ⟨u, dy, ⟨hu_filt, Tot.d_preserves (p + 1) (p + (q' + 1)) u hu_filt⟩,
            ⟨Tot.d_preserves p (p + q') ytot hy_filt, ytot, by rw [Nat.sub_zero]; exact hy_filt, rfl⟩, ?_⟩
          dsimp [u]
          rw [(Tot.cpx.obj _).add_assoc, (Tot.cpx.obj _).neg_add, ab_add_zero]
    · intro c
      induction c using Quot.ind with
      | _ a =>
        let a0 : (K.obj p q).Carrier := a.1
        let x := totSingle K p q a0
        have hxZ : InPageZ Tot 1 p (p + q) x := by
          refine ⟨totSingle_filt K p q a0, fun p' q' hpq hlt => ?_⟩
          by_cases hp : p' = p
          · subst hp
            have hqq : q' = q + 1 := by omega
            subst hqq
            cases p' with
            | zero =>
              dsimp [x, Tot, totFilteredCpx, totCochainCpx, totDiff]
              rw [totSingle_self]; exact a.2
            | succ p'' =>
              dsimp [x, Tot, totFilteredCpx, totCochainCpx, totDiff]
              rw [totSingle_ne K (p'' + 1) q a0 (by omega) (Nat.ne_of_lt (Nat.lt_succ_self p'')),
                (K.dh p'' (q + 1)).map_zero, (K.obj (p'' + 1) (q + 1)).zero_add, totSingle_self]
              exact a.2
          · exact Tot.d_preserves p (p + q) x (totSingle_filt K p q a0) p' q' hpq (by omega)
        refine ⟨pageProj Tot 1 p (p + q) x hxZ, ?_⟩
        exact congrArg (Quot.mk _) (Subtype.ext (totSingle_self K p q a0))
  · -- iso1 intertwines d1 with (HvCpx q).d p
    intro p q e
    induction e using Quot.ind with
    | _ x =>
      dsimp [iso1, d1, hvCpxImpl, subquotLift, pageProj, subquotProj]
      apply Quot.sound; dsimp [sqRel, cobdrySubgrp]
      have hcast : ∀ (n : Nat) (h : n = p + 1 + q) (y : (Tot.cpx.obj n).Carrier),
          (h ▸ y) (p + 1) q rfl = y (p + 1) q h.symm := fun _ h _ => by cases h; rfl
      rw [hcast (p + q + 1) (Nat.succ_add p q).symm ((Tot.cpx.d (p + q)).toFun x.1)]
      dsimp [Tot, totFilteredCpx, totCochainCpx, totDiff]
      cases q with
      | zero =>
        dsimp [vertCpx, IsCobdry, Tot, totFilteredCpx, totCochainCpx, totDiff]
        exact ab_add_neg (K.obj (p + 1) 0) _
      | succ q' =>
        refine ⟨x.1 (p + 1) q' (by omega), ?_⟩
        dsimp [vertCpx, Tot, totFilteredCpx, totCochainCpx, totDiff]
        rw [(K.obj (p + 1) (q' + 1)).add_comm ((K.dh p (q' + 1)).toFun _),
          (K.obj (p + 1) (q' + 1)).add_assoc, ab_add_neg, ab_add_zero]
  · -- iso2 is an isomorphism
    intro p q
    constructor
    · apply abHom_inj_of_ker_zero (iso2 p q)
      intro e he
      induction e using Quot.ind with
      | _ x =>
        have hB := ((isCohomology_cohom (hvCpxImpl K q) p).2.1 _ _).mp he
        apply ((isPage_page Tot 2 p (p + q)).2.1 x.1 x.2).mpr
        cases p with
        | zero =>
          have hB0 := ((isCohomology_cohom (vertCpx K 0) q).2.1 _ _).mp hB
          cases q with
          | zero =>
            refine ⟨x.1, (Tot.cpx.obj 0).zero, ⟨fun p' q' hpq hlt => ?_, fun p' q' hpq hlt => ?_⟩,
              (pageBSubgrp Tot 1 0 0).zero_mem, (ab_add_zero _ _).symm⟩
            · have hp0 : p' = 0 := by omega
              have hq0 : q' = 0 := by omega
              subst hp0; subst hq0; exact hB0
            · exact x.2.2 p' q' hpq hlt
          | succ q' =>
            rcases hB0 with ⟨y_raw, hy_raw⟩
            let y : (K.obj 0 q').Carrier := y_raw
            have hy : (K.dv 0 q').toFun y = x.1 0 (q' + 1) rfl := hy_raw
            let ytot : (Tot.cpx.obj (0 + q')).Carrier := totSingle K 0 q' y
            let dy := (Tot.cpx.d (0 + q')).toFun ytot
            let u := (Tot.cpx.obj (0 + (q' + 1))).add x.1 ((Tot.cpx.obj (0 + (q' + 1))).neg dy)
            have hu_filt : (Tot.filt 1 (0 + (q' + 1))).mem u := by
              intro p' q'' hpq hlt
              have hp0 : p' = 0 := by omega
              have hqq : q'' = q' + 1 := by omega
              subst hp0; subst hqq
              dsimp [u, dy, ytot, Tot, totFilteredCpx, totCochainCpx, totAbGrp, totDiff]
              rw [totSingle_self, hy, ab_add_neg]
            have hu_d : (Tot.filt 2 (0 + (q' + 1) + 1)).mem ((Tot.cpx.d (0 + (q' + 1))).toFun u) := by
              dsimp [u, dy]
              rw [(Tot.cpx.d (0 + (q' + 1))).map_add, abHom_map_neg]
              have hsq : (Tot.cpx.d (0 + (q' + 1))).toFun ((Tot.cpx.d (0 + q')).toFun ytot) =
                  (Tot.cpx.obj (0 + (q' + 1) + 1)).zero := Tot.cpx.d_sq (0 + q') ytot
              rw [hsq, ab_neg_zero, ab_add_zero]
              exact x.2.2
            refine ⟨u, dy, ⟨hu_filt, hu_d⟩,
              ⟨Tot.d_preserves 0 (0 + q') ytot (Tot.filt_zero (0 + q') ytot), ytot,
                Tot.filt_zero (0 + q') ytot, rfl⟩, ?_⟩
            dsimp [u]
            rw [(Tot.cpx.obj _).add_assoc, (Tot.cpx.obj _).neg_add, ab_add_zero]
        | succ p' =>
          rcases hB with ⟨cy, hcy⟩
          induction cy using Quot.ind with
          | _ y0 =>
            have hdiffB := (sq_mk_eq_iff _ _ _ _ _).mp hcy.symm
            cases q with
            | zero =>
              let y0a : (K.obj p' 0).Carrier := y0.1
              let ytot : (Tot.cpx.obj (p' + 0)).Carrier := totSingle K p' 0 y0a
              let dy := (Tot.cpx.d (p' + 0)).toFun ytot
              have hdy_filt : (Tot.filt (p' + 1) (p' + 1 + 0)).mem dy := by
                intro a b hab hlt
                by_cases hap : a = p'
                · subst hap
                  have hb1 : b = 1 := by omega
                  subst hb1
                  cases a with
                  | zero =>
                    dsimp [dy, ytot, Tot, totFilteredCpx, totCochainCpx, totDiff]
                    rw [totSingle_self]; exact y0.2
                  | succ p'' =>
                    dsimp [dy, ytot, Tot, totFilteredCpx, totCochainCpx, totDiff]
                    rw [totSingle_ne K (p'' + 1) 0 y0a (by omega) (Nat.ne_of_lt (Nat.lt_succ_self p'')),
                      (K.dh p'' 1).map_zero, (K.obj (p'' + 1) 1).zero_add, totSingle_self]
                    exact y0.2
                · exact Tot.d_preserves p' (p' + 0) ytot (totSingle_filt K p' 0 y0a) a b hab (by omega)
              have hdy_eq : dy (p' + 1) 0 rfl = x.1 (p' + 1) 0 rfl := by
                dsimp [dy, ytot, Tot, totFilteredCpx, totCochainCpx, totDiff]
                rw [totSingle_self]
                exact ((ab_sub_eq_zero_iff (K.obj (p' + 1) 0) _ _).mp hdiffB).symm
              let u := (Tot.cpx.obj (p' + 1 + 0)).add x.1 ((Tot.cpx.obj (p' + 1 + 0)).neg dy)
              have hu_filt : (Tot.filt (p' + 2) (p' + 1 + 0)).mem u := by
                intro a b hab hlt
                dsimp [u, Tot, totFilteredCpx, totCochainCpx, totAbGrp]
                by_cases ha : a = p' + 1
                · subst ha
                  have hb0 : b = 0 := by omega
                  subst hb0
                  rw [hdy_eq, ab_add_neg]
                · rw [x.2.1 a b hab (by omega), hdy_filt a b hab (by omega),
                    ab_neg_zero, (K.obj a b).zero_add]
              have hu_d : (Tot.filt (p' + 3) (p' + 1 + 0 + 1)).mem ((Tot.cpx.d _).toFun u) := by
                dsimp [u, dy]
                rw [(Tot.cpx.d _).map_add, abHom_map_neg, Tot.cpx.d_sq, ab_neg_zero, ab_add_zero]
                exact x.2.2
              refine ⟨u, dy, ⟨hu_filt, hu_d⟩,
                ⟨hdy_filt, ytot, by rw [show p' + 1 - 1 = p' by omega]; exact totSingle_filt K p' 0 y0a, rfl⟩, ?_⟩
              dsimp [u]; rw [(Tot.cpx.obj _).add_assoc, (Tot.cpx.obj _).neg_add, ab_add_zero]
            | succ q' =>
              rcases hdiffB with ⟨z_raw, hz_raw⟩
              let y0a : (K.obj p' (q' + 1)).Carrier := y0.1
              let z : (K.obj (p' + 1) q').Carrier := z_raw
              have hz : (K.dv (p' + 1) q').toFun z =
                  (K.obj (p' + 1) (q' + 1)).add (x.1 (p' + 1) (q' + 1) rfl)
                    ((K.obj (p' + 1) (q' + 1)).neg ((K.dh p' (q' + 1)).toFun y0a)) := hz_raw
              let y2 : totCarrier K (p' + (q' + 1)) := fun a' b' _ =>
                if ha : a' = p' + 1 then
                  if hb : b' = q' then ha ▸ hb ▸ z else (K.obj a' b').zero
                else (K.obj a' b').zero
              have hy2_filt : (Tot.filt (p' + 1) (p' + (q' + 1))).mem y2 :=
                fun a' b' _ hlt => by dsimp [y2]; rw [dif_neg (Nat.ne_of_lt hlt)]
              let ytot := (Tot.cpx.obj (p' + (q' + 1))).add (totSingle K p' (q' + 1) y0a) y2
              have hy_filt : (Tot.filt p' (p' + (q' + 1))).mem ytot :=
                (Tot.filt p' _).add_mem (totSingle_filt K p' (q' + 1) y0a)
                  (Tot.filt_antitone p' _ _ hy2_filt)
              let dy : (Tot.cpx.obj (p' + 1 + (q' + 1))).Carrier :=
                (Nat.succ_add p' (q' + 1)).symm ▸ (Tot.cpx.d (p' + (q' + 1))).toFun ytot
              have hdy_cast : ∀ a b (hab : a + b = p' + 1 + (q' + 1)),
                  dy a b hab = (Tot.cpx.d (p' + (q' + 1))).toFun ytot a b (by omega) := by
                have hgen : ∀ {m1 m2 : Nat} (hm : m1 = m2) (w : (Tot.cpx.obj m1).Carrier)
                    (a b : Nat) (hab : a + b = m2), (hm ▸ w) a b hab = w a b (hab.trans hm.symm) := by
                  intro m1 m2 hm w a b hab; cases hm; rfl
                intro a b hab
                exact hgen (Nat.succ_add p' (q' + 1)).symm _ a b hab
              have hdy_filt : (Tot.filt (p' + 1) (p' + 1 + (q' + 1))).mem dy := by
                intro a b hab hlt
                rw [hdy_cast a b hab]
                by_cases hap : a = p'
                · subst hap
                  have hb : b = q' + 2 := by omega
                  cases hb
                  cases a with
                  | zero =>
                    dsimp [ytot, y2, Tot, totFilteredCpx, totCochainCpx, totDiff, totAbGrp]
                    rw [totSingle_self, ab_add_zero]
                    exact y0.2
                  | succ p'' =>
                    dsimp [ytot, y2, Tot, totFilteredCpx, totCochainCpx, totDiff, totAbGrp]
                    rw [totSingle_ne K (p'' + 1) (q' + 1) y0a (by omega) (Nat.ne_of_lt (Nat.lt_succ_self p'')),
                      dif_neg (by omega), (K.obj p'' (q' + 2)).zero_add, (K.dh p'' (q' + 2)).map_zero,
                      (K.obj (p'' + 1) (q' + 2)).zero_add,
                      totSingle_self, dif_neg (by omega), ab_add_zero]
                    exact y0.2
                · exact Tot.d_preserves p' _ ytot hy_filt a b (by omega) (by omega)
              have hdy_eq : dy (p' + 1) (q' + 1) rfl = x.1 (p' + 1) (q' + 1) rfl := by
                rw [hdy_cast (p' + 1) (q' + 1) rfl]
                dsimp [ytot, y2, Tot, totFilteredCpx, totCochainCpx, totDiff, totAbGrp]
                rw [totSingle_self, dif_neg (Nat.ne_of_lt (Nat.lt_succ_self p')),
                  ab_add_zero, totSingle_ne K p' (q' + 1) y0a (by omega) (Nat.ne_of_gt (Nat.lt_succ_self p'))]
                simp only [↓reduceIte]
                rw [(K.obj (p' + 1) q').zero_add, hz,
                  (K.obj (p' + 1) (q' + 1)).add_comm (x.1 (p' + 1) (q' + 1) rfl),
                  ← (K.obj (p' + 1) (q' + 1)).add_assoc, ab_add_neg,
                  (K.obj (p' + 1) (q' + 1)).zero_add]
              let u := (Tot.cpx.obj (p' + 1 + (q' + 1))).add x.1 ((Tot.cpx.obj _).neg dy)
              have hu_filt : (Tot.filt (p' + 2) (p' + 1 + (q' + 1))).mem u := by
                intro a b hab hlt
                dsimp [u, Tot, totFilteredCpx, totCochainCpx, totAbGrp]
                by_cases ha : a = p' + 1
                · subst ha
                  have hb : b = q' + 1 := by omega
                  subst hb
                  rw [hdy_eq, ab_add_neg]
                · rw [x.2.1 a b hab (by omega), hdy_filt a b hab (by omega),
                    ab_neg_zero, (K.obj a b).zero_add]
              have hu_d : (Tot.filt (p' + 3) (p' + 1 + (q' + 1) + 1)).mem ((Tot.cpx.d _).toFun u) := by
                dsimp [u]
                rw [(Tot.cpx.d _).map_add, abHom_map_neg]
                have hddy : (Tot.cpx.d (p' + 1 + (q' + 1))).toFun dy = (Tot.cpx.obj _).zero := by
                  have hgen : ∀ {m1 m2 : Nat} (hm : m1 = m2) (w : (Tot.cpx.obj m1).Carrier),
                      (Tot.cpx.d m1).toFun w = (Tot.cpx.obj (m1 + 1)).zero →
                      (Tot.cpx.d m2).toFun (hm ▸ w) = (Tot.cpx.obj (m2 + 1)).zero := by
                    intro m1 m2 hm w hw; cases hm; exact hw
                  exact hgen (Nat.succ_add p' (q' + 1)).symm _ (Tot.cpx.d_sq _ ytot)
                rw [hddy, ab_neg_zero, ab_add_zero]
                exact x.2.2
              have hdy_B : InPageB Tot 1 (p' + 1) (p' + 1 + (q' + 1)) dy := by
                have hcastB : ∀ {m1 m2 : Nat} (hm : m1 = m2) (w : (Tot.cpx.obj m1).Carrier),
                    InPageB Tot 1 (p' + 1) m1 w → InPageB Tot 1 (p' + 1) m2 (hm ▸ w) := by
                  intro m1 m2 hm w hw; cases hm; exact hw
                have hdy_filt0 : (Tot.filt (p' + 1) (p' + (q' + 1) + 1)).mem ((Tot.cpx.d (p' + (q' + 1))).toFun ytot) := by
                  intro a b hab hlt
                  exact (hdy_cast a b (by omega)).symm.trans (hdy_filt a b (by omega) hlt)
                exact hcastB (Nat.succ_add p' (q' + 1)).symm _
                  ⟨hdy_filt0, ytot, by rw [show p' + 1 - 1 = p' by omega]; exact hy_filt, rfl⟩
              refine ⟨u, dy, ⟨hu_filt, hu_d⟩, hdy_B, ?_⟩
              dsimp [u]; rw [(Tot.cpx.obj _).add_assoc, (Tot.cpx.obj _).neg_add, ab_add_zero]
    · -- iso2 surjective
      intro c
      induction c using Quot.ind with
      | _ y =>
        rcases y with ⟨cy, hcy⟩
        induction cy using Quot.ind with
        | _ a =>
          have hB := ((isCohomology_cohom (vertCpx K (p + 1)) q).2.1 _ _).mp hcy
          cases q with
          | zero =>
            let a0 : (K.obj p 0).Carrier := a.1
            let x := totSingle K p 0 a0
            have hxZ : InPageZ Tot 2 p (p + 0) x := by
              refine ⟨totSingle_filt K p 0 a0, fun a' b' hab hlt => ?_⟩
              by_cases ha' : a' = p
              · subst ha'
                have hb' : b' = 1 := by omega
                subst hb'
                cases a' with
                | zero =>
                  dsimp [x, Tot, totFilteredCpx, totCochainCpx, totDiff]
                  rw [totSingle_self]; exact a.2
                | succ p' =>
                  dsimp [x, Tot, totFilteredCpx, totCochainCpx, totDiff]
                  rw [totSingle_ne K (p' + 1) 0 a0 (by omega) (Nat.ne_of_lt (Nat.lt_succ_self p')),
                    (K.dh p' 1).map_zero, (K.obj (p' + 1) 1).zero_add, totSingle_self]
                  exact a.2
              · by_cases ha'1 : a' = p + 1
                · subst ha'1
                  have hb' : b' = 0 := by omega
                  subst hb'
                  dsimp [x, Tot, totFilteredCpx, totCochainCpx, totDiff]
                  rw [totSingle_self]; exact hB
                · exact Tot.d_preserves p (p + 0) x (totSingle_filt K p 0 a0) a' b' hab (by omega)
            refine ⟨pageProj Tot 2 p (p + 0) x hxZ, ?_⟩
            exact congrArg (Quot.mk _) (Subtype.ext (congrArg (Quot.mk _) (Subtype.ext (totSingle_self K p 0 a0))))
          | succ q' =>
            rcases hB with ⟨z_raw, hz_raw⟩
            let a0 : (K.obj p (q' + 1)).Carrier := a.1
            let z : (K.obj (p + 1) q').Carrier := z_raw
            have hz : (K.dv (p + 1) q').toFun z = (K.dh p (q' + 1)).toFun a0 := hz_raw
            let x2 : totCarrier K (p + (q' + 1)) := fun a' b' hab =>
              if ha : a' = p + 1 then
                if hb : b' = q' then ha ▸ hb ▸ (K.obj (p + 1) q').neg z else (K.obj a' b').zero
              else (K.obj a' b').zero
            have hx2_filt : (Tot.filt (p + 1) (p + (q' + 1))).mem x2 :=
              fun a' b' _ hlt => by dsimp [x2]; rw [dif_neg (Nat.ne_of_lt hlt)]
            let x := (Tot.cpx.obj (p + (q' + 1))).add (totSingle K p (q' + 1) a0) x2
            have hx_filt : (Tot.filt p (p + (q' + 1))).mem x :=
              (Tot.filt p _).add_mem (totSingle_filt K p (q' + 1) a0)
                (Tot.filt_antitone p _ _ hx2_filt)
            have hxZ : InPageZ Tot 2 p (p + (q' + 1)) x := by
              refine ⟨hx_filt, fun a' b' hab hlt => ?_⟩
              by_cases ha' : a' = p
              · subst ha'; have hb' : b' = q' + 2 := by omega
                subst hb'
                cases a' with
                | zero =>
                  dsimp [x, x2, Tot, totFilteredCpx, totCochainCpx, totDiff, totAbGrp]
                  rw [totSingle_self, ab_add_zero]
                  exact a.2
                | succ p' =>
                  dsimp [x, x2, Tot, totFilteredCpx, totCochainCpx, totDiff, totAbGrp]
                  rw [totSingle_ne K (p' + 1) (q' + 1) a0 (by omega) (Nat.ne_of_lt (Nat.lt_succ_self p')),
                    dif_neg (by omega), (K.obj p' (q' + 2)).zero_add, (K.dh p' (q' + 2)).map_zero,
                    (K.obj (p' + 1) (q' + 2)).zero_add,
                    totSingle_self, dif_neg (by omega), ab_add_zero]
                  exact a.2
              · by_cases ha'1 : a' = p + 1
                · subst ha'1; have hb' : b' = q' + 1 := by omega
                  subst hb'
                  dsimp [x, x2, Tot, totFilteredCpx, totCochainCpx, totDiff, totAbGrp]
                  rw [totSingle_self, dif_neg (Nat.ne_of_lt (Nat.lt_succ_self p)),
                    ab_add_zero, totSingle_ne K p (q' + 1) a0 (by omega) (Nat.ne_of_gt (Nat.lt_succ_self p))]
                  simp only [↓reduceIte]
                  rw [(K.obj (p + 1) q').zero_add, abHom_map_neg, hz, ab_add_neg]
                · exact Tot.d_preserves p _ x hx_filt a' b' hab (by omega)
            refine ⟨pageProj Tot 2 p (p + (q' + 1)) x hxZ, ?_⟩
            apply congrArg (Quot.mk _)
            apply Subtype.ext
            apply congrArg (Quot.mk _)
            apply Subtype.ext
            dsimp [x, x2, Tot, totFilteredCpx, totCochainCpx, totAbGrp]
            rw [totSingle_self, dif_neg (Nat.ne_of_lt (Nat.lt_succ_self p)), ab_add_zero]

/-! ### Section 4: Part 3 — Functoriality & Sharpness Counterexample -/

private theorem part3_functoriality (FC FD : FilteredCochainCpx) (φ : FilteredCochainMap FC FD) :
    ∃ (HC HD : Nat → AbGrp)
      (hC : ∀ n x, IsCocycle FC.cpx n x → (HC n).Carrier)
      (hD : ∀ n x, IsCocycle FD.cpx n x → (HD n).Carrier)
      (φH : ∀ n, AbHom (HC n) (HD n))
      (EC ED : Nat → Nat → Nat → AbGrp)
      (eC : ∀ r p n x, InPageZ FC r p n x → (EC r p n).Carrier)
      (eD : ∀ r p n x, InPageZ FD r p n x → (ED r p n).Carrier)
      (dC : ∀ r p n, AbHom (EC r p n) (EC r (p + r) (n + 1)))
      (dD : ∀ r p n, AbHom (ED r p n) (ED r (p + r) (n + 1)))
      (φE : ∀ r p n, AbHom (EC r p n) (ED r p n)),
      (∀ n, IsCohomology FC.cpx n (HC n) (hC n)) ∧
      (∀ n, IsCohomology FD.cpx n (HD n) (hD n)) ∧
      (∀ n x hx hfx, (φH n).toFun (hC n x hx) = hD n ((φ.f n).toFun x) hfx) ∧
      (∀ p n c, InCohomFilt FC p n (HC n) (hC n) c →
        InCohomFilt FD p n (HD n) (hD n) ((φH n).toFun c)) ∧
      (∀ r p n, IsPage FC r p n (EC r p n) (eC r p n)) ∧
      (∀ r p n, IsPage FD r p n (ED r p n) (eD r p n)) ∧
      (∀ r p n x hx hdx, (dC r p n).toFun (eC r p n x hx) = eC r (p + r) (n + 1) ((FC.cpx.d n).toFun x) hdx) ∧
      (∀ r p n x hx hdx, (dD r p n).toFun (eD r p n x hx) = eD r (p + r) (n + 1) ((FD.cpx.d n).toFun x) hdx) ∧
      (∀ r p n x hx hfx, (φE r p n).toFun (eC r p n x hx) = eD r p n ((φ.f n).toFun x) hfx) ∧
      (∀ r p n e, (dD r p n).toFun ((φE r p n).toFun e) = (φE r (p + r) (n + 1)).toFun ((dC r p n).toFun e)) := by
  let φH : ∀ n, AbHom (cohomAb FC.cpx n) (cohomAb FD.cpx n) := fun n =>
    subquotLift (cocycleSubgrp FC.cpx n) (cobdrySubgrp FC.cpx n)
      (fun x hx => cohomProj FD.cpx n ((φ.f n).toFun x) (by
        dsimp [IsCocycle] at hx ⊢
        rw [← φ.comm_d, hx, (φ.f (n + 1)).map_zero]))
      (by
        dsimp [cohomProj, subquotProj, cohomAb, subquotAb]
        exact congrArg (Quot.mk _) (Subtype.ext (φ.f n).map_zero))
      (fun _ _ => by
        dsimp [cohomProj, subquotProj, cohomAb, subquotAb]
        exact congrArg (Quot.mk _) (Subtype.ext ((φ.f n).map_add _ _)))
      (fun {a} _ hB => by
        apply ((isCohomology_cohom FD.cpx n).2.1 _ _).mpr
        cases n with
        | zero => rw [hB, (φ.f 0).map_zero]; rfl
        | succ m =>
          rcases hB with ⟨y, rfl⟩
          exact ⟨(φ.f m).toFun y, (φ.comm_d m y).symm⟩)
  have hφZ : ∀ r p n {x}, InPageZ FC r p n x → InPageZ FD r p n ((φ.f n).toFun x) := fun r p n x hx =>
    ⟨φ.preserves_filt p n x hx.1, by rw [← φ.comm_d]; exact φ.preserves_filt (p + r) (n + 1) _ hx.2⟩
  let φE : ∀ r p n, AbHom (pageAb FC r p n) (pageAb FD r p n) := fun r p n =>
    subquotLift (pageZSubgrp FC r p n) (pageDSubgrp FC r p n)
      (fun x hx => pageProj FD r p n ((φ.f n).toFun x) (hφZ r p n hx))
      (by
        dsimp [pageProj, subquotProj, pageAb, subquotAb]
        exact congrArg (Quot.mk _) (Subtype.ext (φ.f n).map_zero))
      (fun _ _ => by
        dsimp [pageProj, subquotProj, pageAb, subquotAb]
        exact congrArg (Quot.mk _) (Subtype.ext ((φ.f n).map_add _ _)))
      (fun {a} _ hD => by
        apply ((isPage_page FD r p n).2.1 _ _).mpr
        cases r with
        | zero => exact φ.preserves_filt (p + 1) n a hD
        | succ k =>
          rcases hD with ⟨u, v, hu, hv, rfl⟩
          refine ⟨(φ.f n).toFun u, (φ.f n).toFun v, hφZ k (p + 1) n hu, ?_, (φ.f n).map_add u v⟩
          cases n with
          | zero => rw [hv, (φ.f 0).map_zero]; rfl
          | succ m =>
            rcases hv with ⟨hv1, y, hy1, hy2⟩
            exact ⟨φ.preserves_filt p (m + 1) v hv1, (φ.f m).toFun y,
              φ.preserves_filt (p - k) m y hy1, by rw [← φ.comm_d, hy2]⟩)
  refine ⟨cohomAb FC.cpx, cohomAb FD.cpx, cohomProj FC.cpx, cohomProj FD.cpx, φH,
    pageAb FC, pageAb FD, pageProj FC, pageProj FD, dPageImpl FC, dPageImpl FD, φE,
    isCohomology_cohom FC.cpx, isCohomology_cohom FD.cpx,
    fun _ _ _ _ => rfl, ?_, isPage_page FC, isPage_page FD,
    fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, ?_⟩
  · rintro p n c ⟨x, hx, hxf, rfl⟩
    exact ⟨(φ.f n).toFun x, by dsimp [IsCocycle] at hx ⊢; rw [← φ.comm_d, hx, (φ.f (n + 1)).map_zero],
      φ.preserves_filt p n x hxf, rfl⟩
  · intro r p n e
    induction e using Quot.ind with
    | _ x =>
      dsimp [φE, dPageImpl, subquotLift, pageProj, subquotProj]
      exact congrArg (Quot.mk _) (Subtype.ext (φ.comm_d n x.1).symm)

private def intProdAb : AbGrp where
  Carrier := Int × Int
  zero := (0, 0)
  add := fun x y => (x.1 + y.1, x.2 + y.2)
  neg := fun x => (-x.1, -x.2)
  add_assoc := fun _ _ _ => Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  add_comm := fun _ _ => Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  zero_add := fun _ => Prod.ext (Int.zero_add _) (Int.zero_add _)
  neg_add := fun _ => Prod.ext (Int.add_left_neg _) (Int.add_left_neg _)

private theorem part3_sharpness :
    ∃ (FC : FilteredCochainCpx) (σ : ∀ n, AbHom (FC.cpx.obj n) (FC.cpx.obj n)),
      IsBoundedFilt FC ∧
      (∀ n, IsAbIso (σ n)) ∧
      (∀ n x, (σ (n + 1)).toFun ((FC.cpx.d n).toFun x) = (FC.cpx.d n).toFun ((σ n).toFun x)) ∧
      ∀ (H : Nat → AbGrp) (hProj : ∀ n x, IsCocycle FC.cpx n x → (H n).Carrier)
        (σH : AbHom (H 1) (H 1)),
        (∀ n, IsCohomology FC.cpx n (H n) (hProj n)) →
        (∀ x hx hsx, σH.toFun (hProj 1 x hx) = hProj 1 ((σ 1).toFun x) hsx) →
        ∃ c : (H 1).Carrier,
          InCohomFilt FC 1 1 (H 1) (hProj 1) c ∧
          ¬ InCohomFilt FC 1 1 (H 1) (hProj 1) (σH.toFun c) := by
  let obj : Nat → AbGrp := fun n => match n with | 1 => intProdAb | _ => zeroAbGrp
  let C : CochainCpx :=
    { obj := obj
      d := fun n => zeroAbHom (obj n) (obj (n + 1))
      d_sq := fun _ _ => rfl }
  let filt : Nat → ∀ n, Subgrp (obj n) := fun p n =>
    match n with
    | 1 =>
      match p with
      | 0 => topSubgrp intProdAb
      | 1 =>
        { mem := fun x => x.2 = 0
          zero_mem := rfl
          add_mem := fun {a b} ha hb => show a.2 + b.2 = 0 by rw [ha, hb]; rfl
          neg_mem := fun {a} ha => show -a.2 = 0 by rw [ha]; rfl }
      | _ + 2 =>
        { mem := fun x => x = (0, 0)
          zero_mem := rfl
          add_mem := fun ha hb => by rw [ha, hb]; rfl
          neg_mem := fun ha => by rw [ha]; rfl }
    | _ => topSubgrp _
  let FC : FilteredCochainCpx :=
    { cpx := C
      filt := filt
      filt_zero := fun n x => by cases n with | zero => trivial | succ m => cases m <;> trivial
      filt_antitone := fun p n x hx => by
        cases n with
        | zero => trivial
        | succ m =>
          cases m with
          | zero =>
            cases p with
            | zero => trivial
            | succ p' =>
              cases p' with
              | zero => exact congrArg Prod.snd hx
              | succ _ => exact hx
          | succ _ => trivial
      d_preserves := fun p n x _ => by
        cases n with
        | zero =>
          cases p with
          | zero => trivial
          | succ p' => cases p' <;> rfl
        | succ _ => trivial }
  let σ : ∀ n, AbHom (obj n) (obj n) := fun n =>
    match n with
    | 1 =>
      { toFun := fun x => (x.2, x.1)
        map_zero := rfl
        map_add := fun _ _ => rfl }
    | _ => idAbHom _
  refine ⟨FC, σ, ?_, ?_, ?_, ?_⟩
  · intro p n x hnp hx
    cases n with
    | zero => rfl
    | succ m =>
      cases m with
      | zero =>
        cases p with
        | zero => exact False.elim (by omega)
        | succ p' =>
          cases p' with
          | zero => exact False.elim (by omega)
          | succ _ => exact hx
      | succ _ => rfl
  · intro n
    cases n with
    | zero => exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
    | succ m =>
      cases m with
      | zero =>
        exact ⟨fun ⟨a1, a2⟩ ⟨b1, b2⟩ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h),
          fun ⟨a, b⟩ => ⟨(b, a), rfl⟩⟩
      | succ _ => exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  · intro n x
    cases n with
    | zero => rfl
    | succ m => cases m <;> rfl
  · intro H hProj σH hCoh hσH
    have hx1c : IsCocycle FC.cpx 1 (1, 0) := rfl
    have hsx1c : IsCocycle FC.cpx 1 ((σ 1).toFun (1, 0)) := rfl
    refine ⟨hProj 1 (1, 0) hx1c, ⟨(1, 0), hx1c, rfl, rfl⟩, ?_⟩
    rintro ⟨y, hyc, hyf, hyeq⟩
    rw [hσH (1, 0) hx1c hsx1c] at hyeq
    have hdiff0 : hProj 1 ((FC.cpx.obj 1).add y ((FC.cpx.obj 1).neg (0, 1))) rfl = (H 1).zero := by
      have h1 := (hCoh 1).2.2 y ((FC.cpx.obj 1).neg (0, 1)) hyc rfl rfl
      have hneg : hProj 1 ((FC.cpx.obj 1).neg (0, 1)) rfl = (H 1).neg (hProj 1 (0, 1) rfl) := by
        apply ab_eq_neg_of_add_eq_zero (H 1)
        rw [← (hCoh 1).2.2 (0, 1) ((FC.cpx.obj 1).neg (0, 1)) rfl rfl rfl]
        exact ((hCoh 1).2.1 _ rfl).mpr ⟨(), rfl⟩
      rw [h1, hneg, hyeq]
      exact ab_add_neg (H 1) _
    have hB := ((hCoh 1).2.1 _ rfl).mp hdiff0
    rcases hB with ⟨_, h0⟩
    have hsnd : (0 : Int) = y.2 + (-1 : Int) := congrArg Prod.snd h0
    have hyf' : y.2 = 0 := hyf
    rw [hyf'] at hsnd
    exact Int.noConfusion hsnd

/-! ### Section 5: Part 4 — Hopf Fibration Double Complex `hopfDoubleCpx` -/

private theorem part4_hopf :
    ∃ (Tot : FilteredCochainCpx)
       (E : Nat → Nat → Nat → AbGrp)
       (eProj : ∀ r p n x, InPageZ Tot r p n x → (E r p n).Carrier)
       (dPage : ∀ r p n, AbHom (E r p n) (E r (p + r) (n + 1)))
       (iso0 : ∀ p q, AbHom (E 0 p (p + q)) (hopfDoubleCpx.obj p q)),
      IsBoundedFilt Tot ∧
      (∀ r p n, IsPage Tot r p n (E r p n) (eProj r p n)) ∧
      (∀ r p n x hx hdx,
        (dPage r p n).toFun (eProj r p n x hx) = eProj r (p + r) (n + 1) ((Tot.cpx.d n).toFun x) hdx) ∧
      (∀ p q, IsAbIso (iso0 p q)) ∧
      (∀ p q e, (iso0 p (q + 1)).toFun ((dPage 0 p (p + q)).toFun e) =
        (hopfDoubleCpx.dv p q).toFun ((iso0 p q).toFun e)) ∧
      IsAbIso (dPage 2 0 1) ∧
      (∃ e : (E 2 0 1).Carrier, (dPage 2 0 1).toFun e ≠ (E 2 2 2).zero) ∧
      (∀ e : (E 3 0 1).Carrier, e = (E 3 0 1).zero) ∧
      (∀ e : (E 3 2 2).Carrier, e = (E 3 2 2).zero) ∧
      (∃ iso00 : AbHom (E 3 0 0) intAbGrp, IsAbIso iso00) ∧
      (∃ iso21 : AbHom (E 3 2 3) intAbGrp, IsAbIso iso21) := by
  let Tot := totFilteredCpx hopfDoubleCpx
  -- Helper: for a : Int, construct x_a ∈ Tot^1 with (0,1) ↦ a, (1,0) ↦ -a
  let mkHopf1 : Int → totCarrier hopfDoubleCpx 1 := fun a p q hpq =>
    match p, q, hpq with
    | 0, 1, _ => a
    | 1, 0, _ => -a
    | 0, 0, hpq => False.elim (by omega)
    | _ + 2, _, hpq => False.elim (by omega)
    | 1, _ + 1, hpq => False.elim (by omega)
    | 0, _ + 2, hpq => False.elim (by omega)
  have hmkHopf1_Z2 : ∀ a : Int, InPageZ Tot 2 0 1 (mkHopf1 a) := by
    intro a
    refine ⟨Tot.filt_zero 1 _, fun p q hpq hlt => ?_⟩
    cases p with
    | zero =>
      cases q with
      | zero => exact False.elim (by omega)
      | succ q' =>
        cases q' with
        | zero => exact False.elim (by omega)
        | succ q'' =>
          cases q'' with
          | zero => rfl
          | succ _ => exact False.elim (by omega)
    | succ p' =>
      cases p' with
      | zero =>
        cases q with
        | zero => exact False.elim (by omega)
        | succ q' =>
          cases q' with
          | zero =>
            dsimp [Tot, totFilteredCpx, totCochainCpx, totDiff, hopfDoubleCpx, idAbHom, mkHopf1]
            exact Int.add_right_neg a
          | succ _ => exact False.elim (by omega)
      | succ _ => exact False.elim (by omega)
  -- Helper: D_2^{2,2} is zero on (2,0)
  have hD2_22 : ∀ {z : (Tot.cpx.obj 2).Carrier}, InPageD Tot 2 2 2 z →
      z 2 0 rfl = (hopfDoubleCpx.obj 2 0).zero := by
    intro z hD
    rcases hD with ⟨u, v, hu, hv, rfl⟩
    have hu0 : u 2 0 rfl = (hopfDoubleCpx.obj 2 0).zero := hu.1 2 0 rfl (Nat.lt_succ_self 2)
    rcases hv with ⟨hv1, y, hy1, rfl⟩
    have hy10 : y 1 0 rfl = (hopfDoubleCpx.obj 1 0).zero := by
      have h1 : (hopfDoubleCpx.obj 1 1).add (y 0 1 rfl) (y 1 0 rfl) = (hopfDoubleCpx.obj 1 1).zero :=
        hv1 1 1 rfl (by decide)
      have hy01 : y 0 1 rfl = (hopfDoubleCpx.obj 0 1).zero := hy1 0 1 rfl (by decide)
      rw [hy01] at h1
      exact ((hopfDoubleCpx.obj 1 1).zero_add (y 1 0 rfl)).symm.trans h1
    change (hopfDoubleCpx.obj 2 0).add (u 2 0 rfl) (y 1 0 rfl) = (hopfDoubleCpx.obj 2 0).zero
    rw [hu0, hy10]
    exact (hopfDoubleCpx.obj 2 0).zero_add _
  refine ⟨Tot, pageAb Tot, pageProj Tot, dPageImpl Tot, totIso0 hopfDoubleCpx,
    totFiltered_bounded hopfDoubleCpx, isPage_page Tot, fun _ _ _ _ _ _ => rfl,
    totIso0_iso hopfDoubleCpx, totIso0_comm hopfDoubleCpx, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- dPage 2 0 1 is an isomorphism
    constructor
    · apply abHom_inj_of_ker_zero (dPageImpl Tot 2 0 1)
      intro e he
      induction e using Quot.ind with
      | _ x =>
        have hD := ((isPage_page Tot 2 2 2).2.1 _ _).mp he
        have hx10 : x.1 1 0 rfl = (hopfDoubleCpx.obj 1 0).zero := hD2_22 hD
        have hx01 : x.1 0 1 rfl = (hopfDoubleCpx.obj 0 1).zero := by
          have h11 : (hopfDoubleCpx.obj 1 1).add (x.1 0 1 rfl) (x.1 1 0 rfl) = (hopfDoubleCpx.obj 1 1).zero :=
            x.2.2 1 1 rfl (by decide)
          rw [hx10] at h11
          exact (ab_add_zero (hopfDoubleCpx.obj 1 1) (x.1 0 1 rfl)).symm.trans h11
        apply ((isPage_page Tot 2 0 1).2.1 x.1 x.2).mpr
        have hx0 : x.1 = (Tot.cpx.obj 1).zero := by
          funext p q hpq
          cases p with
          | zero =>
            cases q with
            | zero => exact False.elim (by omega)
            | succ q' =>
              cases q' with
              | zero => exact hx01
              | succ _ => exact False.elim (by omega)
          | succ p' =>
            cases p' with
            | zero =>
              cases q with
              | zero => exact hx10
              | succ _ => exact False.elim (by omega)
            | succ _ => exact False.elim (by omega)
        rw [hx0]; exact (pageDSubgrp Tot 2 0 1).zero_mem
    · intro e
      induction e using Quot.ind with
      | _ z =>
        let a : Int := z.1 2 0 rfl
        refine ⟨pageProj Tot 2 0 1 (mkHopf1 (-a)) (hmkHopf1_Z2 (-a)), ?_⟩
        apply Quot.sound; dsimp [sqRel]
        have heq : (Tot.cpx.d 1).toFun (mkHopf1 (-a)) = z.1 := by
          funext p q hpq
          cases p with
          | zero =>
            cases q with
            | zero => exact False.elim (by omega)
            | succ q' =>
              cases q' with
              | zero => exact False.elim (by omega)
              | succ q'' =>
                cases q'' with
                | zero => exact (z.2.1 0 2 rfl (by decide)).symm
                | succ _ => exact False.elim (by omega)
          | succ p' =>
            cases p' with
            | zero =>
              cases q with
              | zero => exact False.elim (by omega)
              | succ q' =>
                cases q' with
                | zero =>
                  rw [z.2.1 1 1 rfl (by decide)]
                  dsimp [Tot, totFilteredCpx, totCochainCpx, totDiff, hopfDoubleCpx, idAbHom, mkHopf1]
                  exact Int.add_right_neg (-a)
                | succ _ => exact False.elim (by omega)
            | succ p'' =>
              cases p'' with
              | zero =>
                cases q with
                | zero =>
                  dsimp [Tot, totFilteredCpx, totCochainCpx, totDiff, hopfDoubleCpx, idAbHom, mkHopf1, a]
                  exact Int.neg_neg _
                | succ _ => exact False.elim (by omega)
              | succ _ => exact False.elim (by omega)
        rw [heq, ab_add_neg]; exact (pageDSubgrp Tot 2 2 2).zero_mem
  · -- dPage 2 0 1 is nonzero (at a = 1)
    refine ⟨pageProj Tot 2 0 1 (mkHopf1 1) (hmkHopf1_Z2 1), ?_⟩
    intro h0
    have hD := ((isPage_page Tot 2 2 2).2.1 _ _).mp h0
    have h1 := hD2_22 hD
    dsimp [Tot, totFilteredCpx, totCochainCpx, totDiff, hopfDoubleCpx, idAbHom, mkHopf1] at h1
    exact Int.noConfusion h1
  · -- E_3^{0,1} = 0
    intro e
    induction e using Quot.ind with
    | _ x =>
      have hx10 : x.1 1 0 rfl = (hopfDoubleCpx.obj 1 0).zero := x.2.2 2 0 rfl (by decide)
      have hx01 : x.1 0 1 rfl = (hopfDoubleCpx.obj 0 1).zero := by
        have h11 : (hopfDoubleCpx.obj 1 1).add (x.1 0 1 rfl) (x.1 1 0 rfl) = (hopfDoubleCpx.obj 1 1).zero :=
          x.2.2 1 1 rfl (by decide)
        rw [hx10] at h11
        exact (ab_add_zero (hopfDoubleCpx.obj 1 1) (x.1 0 1 rfl)).symm.trans h11
      apply ((isPage_page Tot 3 0 1).2.1 x.1 x.2).mpr
      have hx0 : x.1 = (Tot.cpx.obj 1).zero := by
        funext p q hpq
        cases p with
        | zero =>
          cases q with
          | zero => exact False.elim (by omega)
          | succ q' =>
            cases q' with
            | zero => exact hx01
            | succ _ => exact False.elim (by omega)
        | succ p' =>
          cases p' with
          | zero =>
            cases q with
            | zero => exact hx10
            | succ _ => exact False.elim (by omega)
          | succ _ => exact False.elim (by omega)
      rw [hx0]; exact (pageDSubgrp Tot 3 0 1).zero_mem
  · -- E_3^{2,2} = 0
    intro e
    induction e using Quot.ind with
    | _ z =>
      apply ((isPage_page Tot 3 2 2).2.1 z.1 z.2).mpr
      let a : Int := z.1 2 0 rfl
      refine ⟨(Tot.cpx.obj 2).zero, z.1, (pageZSubgrp Tot 2 3 2).zero_mem,
        ⟨z.2.1, mkHopf1 (-a), Tot.filt_zero 1 _, ?_⟩, ((Tot.cpx.obj 2).zero_add _).symm⟩
      funext p q hpq
      cases p with
      | zero =>
        cases q with
        | zero => exact False.elim (by simp at hpq)
        | succ q' =>
          cases q' with
          | zero => exact False.elim (by simp at hpq)
          | succ q'' =>
            cases q'' with
            | zero => exact (z.2.1 0 2 rfl (by decide)).symm
            | succ n => exact False.elim (by change 0 + (n + 3) = 2 at hpq; omega)
      | succ p' =>
        cases p' with
        | zero =>
          cases q with
          | zero => exact False.elim (by simp at hpq)
          | succ q' =>
            cases q' with
            | zero =>
              rw [z.2.1 1 1 rfl (by decide)]
              dsimp [Tot, totFilteredCpx, totCochainCpx, totDiff, hopfDoubleCpx, idAbHom, mkHopf1]
              exact Int.add_right_neg (-a)
            | succ n => exact False.elim (by change 1 + (n + 2) = 2 at hpq; omega)
        | succ p'' =>
          cases p'' with
          | zero =>
            cases q with
            | zero =>
              dsimp [Tot, totFilteredCpx, totCochainCpx, totDiff, hopfDoubleCpx, idAbHom, mkHopf1, a]
              exact Int.neg_neg _
            | succ n => exact False.elim (by change 2 + (n + 1) = 2 at hpq; omega)
          | succ n => exact False.elim (by change (n + 3) + q = 2 at hpq; omega)
  · -- E_3^{0,0} ≅ Z
    let iso00 : AbHom (pageAb Tot 3 0 0) intAbGrp :=
      subquotLift (pageZSubgrp Tot 3 0 0) (pageDSubgrp Tot 3 0 0)
        (fun x _ => x 0 0 rfl)
        rfl (fun _ _ => rfl)
        (fun {a} _ hD => by
          rcases hD with ⟨u, v, hu, hv, rfl⟩
          dsimp [Tot, totFilteredCpx, totCochainCpx, totAbGrp]
          rw [hu.1 0 0 rfl (by decide), hv]; rfl)
    refine ⟨iso00, ?_, ?_⟩
    · apply abHom_inj_of_ker_zero iso00
      intro e he
      induction e using Quot.ind with
      | _ x =>
        apply ((isPage_page Tot 3 0 0).2.1 x.1 x.2).mpr
        have hx0 : x.1 = (Tot.cpx.obj 0).zero := by
          funext p q hpq
          cases p with
          | zero => cases q with | zero => exact he | succ _ => exact False.elim (by omega)
          | succ _ => exact False.elim (by omega)
        rw [hx0]; exact (pageDSubgrp Tot 3 0 0).zero_mem
    · intro a
      refine ⟨pageProj Tot 3 0 0 (totSingle hopfDoubleCpx 0 0 a)
        ⟨Tot.filt_zero 0 _, fun p q hpq _ => by
          cases p with
          | zero =>
            cases q with
            | zero => exact False.elim (by omega)
            | succ q' => cases q' with | zero => rfl | succ _ => exact False.elim (by omega)
          | succ p' =>
            cases p' with
            | zero => cases q with | zero => rfl | succ _ => exact False.elim (by omega)
            | succ _ => exact False.elim (by omega)⟩,
        totSingle_self hopfDoubleCpx 0 0 a⟩
  · -- E_3^{2,3} ≅ Z
    let iso21 : AbHom (pageAb Tot 3 2 3) intAbGrp :=
      subquotLift (pageZSubgrp Tot 3 2 3) (pageDSubgrp Tot 3 2 3)
        (fun x _ => x 2 1 rfl)
        rfl (fun _ _ => rfl)
        (fun {a} _ hD => by
          rcases hD with ⟨u, v, hu, hv, rfl⟩
          have hu0 : u 2 1 rfl = (hopfDoubleCpx.obj 2 1).zero := hu.1 2 1 rfl (Nat.lt_succ_self 2)
          rcases hv with ⟨_, y, _, rfl⟩
          dsimp [Tot, totFilteredCpx, totCochainCpx, totAbGrp, totDiff, hopfDoubleCpx, zeroAbHom]
          rw [hu0]; rfl)
    refine ⟨iso21, ?_, ?_⟩
    · apply abHom_inj_of_ker_zero iso21
      intro e he
      induction e using Quot.ind with
      | _ x =>
        apply ((isPage_page Tot 3 2 3).2.1 x.1 x.2).mpr
        have hx0 : x.1 = (Tot.cpx.obj 3).zero := by
          funext p q hpq
          cases p with
          | zero => exact x.2.1 0 q hpq (by decide)
          | succ p' =>
            cases p' with
            | zero => exact x.2.1 1 q hpq (by decide)
            | succ p'' =>
              cases p'' with
              | zero =>
                have hq : q = 1 := by omega
                subst hq; exact he
              | succ p''' => rfl
        rw [hx0]; exact (pageDSubgrp Tot 3 2 3).zero_mem
    · intro a
      refine ⟨pageProj Tot 3 2 3 (totSingle hopfDoubleCpx 2 1 a)
        ⟨totSingle_filt hopfDoubleCpx 2 1 a, fun p q hpq _ => by
          cases p with
          | zero =>
            cases q with
            | zero => exact False.elim (by omega)
            | succ q' => rfl
          | succ p' =>
            cases p' with
            | zero =>
              cases q with
              | zero => rfl
              | succ q' =>
                dsimp [Tot, totFilteredCpx, totCochainCpx, totDiff, hopfDoubleCpx, zeroAbHom]
                cases q' with
                | zero => exact False.elim (by omega)
                | succ q'' =>
                  cases q'' with
                  | zero => exact False.elim (by omega)
                  | succ q''' => rfl
            | succ p'' =>
              cases p'' with
              | zero =>
                cases q with
                | zero => rfl
                | succ q' =>
                  cases q' with
                  | zero => exact False.elim (by omega)
                  | succ q'' => rfl
              | succ p''' => rfl⟩,
        totSingle_self hopfDoubleCpx 2 1 a⟩

end OMA.S_mo_309560

/-! ### Section 6: Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_309560.main := by
  open OMA.S_mo_309560 in
  exact ⟨part1_filtered_ss, part2_double_cpx, ⟨part3_functoriality, part3_sharpness⟩, part4_hopf⟩
