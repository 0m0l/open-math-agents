import OMAStatements.S_mo_269731

namespace OMA.P_mo_269731

open OMA.S_mo_269731

/-! ## Section 1: DVR Arithmetic, Quotient Equivalence & Part 1 (Modules & Flat Complexes) -/

private theorem quot_eq_iff {α : Type} {r : α → α → Prop}
    (hr : ∀ x, r x x) (hs : ∀ x y, r x y → r y x) (ht : ∀ x y z, r x y → r y z → r x z)
    {a b : α} : Quot.mk r a = Quot.mk r b ↔ r a b := by
  constructor
  · intro h
    let f : Quot r → Prop := Quot.lift (fun x => r a x) (fun x y hxy =>
      propext ⟨fun hax => ht a x y hax hxy, fun hay => ht a y x hay (hs x y hxy)⟩)
    have hf : f (Quot.mk r a) = f (Quot.mk r b) := congrArg f h
    exact hf.mp (hr a)
  · exact Quot.sound

private theorem dvr_add_zero {R : Type} (D : DVRData R) (a : R) : D.add a D.zero = a := by
  rw [D.add_comm, D.zero_add]

private theorem dvr_neg_eq {R : Type} (D : DVRData R) {a b : R} (h : D.add a b = D.zero) :
    b = D.neg a := by
  have h1 := congrArg (D.add (D.neg a)) h
  rw [← D.add_assoc, D.add_comm (D.neg a) a, D.add_neg_cancel, D.zero_add, dvr_add_zero] at h1
  exact h1

private theorem dvr_neg_neg {R : Type} (D : DVRData R) (a : R) : D.neg (D.neg a) = a := by
  symm; apply dvr_neg_eq D; rw [D.add_comm, D.add_neg_cancel]

private theorem dvr_neg_add {R : Type} (D : DVRData R) (a b : R) :
    D.neg (D.add a b) = D.add (D.neg a) (D.neg b) := by
  symm; apply dvr_neg_eq D
  rw [D.add_assoc, ← D.add_assoc b, D.add_comm b (D.neg a), D.add_assoc (D.neg a),
      D.add_neg_cancel, dvr_add_zero, D.add_neg_cancel]

private theorem dvr_mul_one {R : Type} (D : DVRData R) (a : R) : D.mul a D.one = a := by
  rw [D.mul_comm, D.one_mul]

private theorem dvr_mul_zero {R : Type} (D : DVRData R) (a : R) : D.mul a D.zero = D.zero := by
  have h1 := D.left_distrib a D.zero D.zero
  rw [D.zero_add] at h1
  have h2 := congrArg (fun t => D.add t (D.neg (D.mul a D.zero))) h1
  rw [D.add_neg_cancel, D.add_assoc, D.add_neg_cancel, dvr_add_zero] at h2
  exact h2.symm

private theorem dvr_zero_mul {R : Type} (D : DVRData R) (a : R) : D.mul D.zero a = D.zero := by
  rw [D.mul_comm, dvr_mul_zero]

private theorem dvr_right_distrib {R : Type} (D : DVRData R) (a b c : R) :
    D.mul (D.add a b) c = D.add (D.mul a c) (D.mul b c) := by
  rw [D.mul_comm, D.left_distrib, D.mul_comm c a, D.mul_comm c b]

private theorem dvr_mul_neg {R : Type} (D : DVRData R) (a b : R) :
    D.mul a (D.neg b) = D.neg (D.mul a b) := by
  apply dvr_neg_eq D
  rw [← D.left_distrib, D.add_neg_cancel, dvr_mul_zero]

private theorem dvr_neg_mul {R : Type} (D : DVRData R) (a b : R) :
    D.mul (D.neg a) b = D.neg (D.mul a b) := by
  rw [D.mul_comm, dvr_mul_neg, D.mul_comm]

private theorem dvr_sub_self {R : Type} (D : DVRData R) (a : R) : dvrSub D a a = D.zero :=
  D.add_neg_cancel a

private theorem dvr_eq_of_sub_eq_zero {R : Type} (D : DVRData R) {a b : R}
    (h : dvrSub D a b = D.zero) : a = b := by
  have h1 := congrArg (fun t => D.add t b) h
  dsimp only [dvrSub] at h1
  rw [D.zero_add, D.add_assoc, D.add_comm (D.neg b) b, D.add_neg_cancel, dvr_add_zero] at h1
  exact h1

private theorem dvr_mul_left_cancel {R : Type} (D : DVRData R) {a b c : R}
    (ha : a ≠ D.zero) (h : D.mul a b = D.mul a c) : b = c := by
  have hsub : D.mul a (dvrSub D b c) = D.zero := by
    dsimp only [dvrSub]; rw [D.left_distrib, dvr_mul_neg, h, D.add_neg_cancel]
  rcases D.no_zero_div a (dvrSub D b c) hsub with h0 | h0
  · exact False.elim (ha h0)
  · exact dvr_eq_of_sub_eq_zero D h0

private theorem dvr_mul_right_cancel {R : Type} (D : DVRData R) {a b c : R}
    (hc : c ≠ D.zero) (h : D.mul a c = D.mul b c) : a = b := by
  rw [D.mul_comm a c, D.mul_comm b c] at h
  exact dvr_mul_left_cancel D hc h

private theorem dvrPiPow_add {R : Type} (D : DVRData R) (m n : Nat) :
    dvrPiPow D (m + n) = D.mul (dvrPiPow D m) (dvrPiPow D n) := by
  induction n with
  | zero => dsimp only [dvrPiPow, mulPow]; rw [dvr_mul_one]; rfl
  | succ n ih =>
    have h1 : m + (n + 1) = (m + n) + 1 := Nat.add_assoc m n 1
    rw [h1]
    dsimp only [dvrPiPow, mulPow] at ih ⊢
    rw [ih, D.mul_assoc]

private theorem dvrPiPow_ne_zero {R : Type} (D : DVRData R) (n : Nat) :
    dvrPiPow D n ≠ D.zero := by
  induction n with
  | zero => exact D.zero_ne_one.symm
  | succ n ih =>
    intro h
    dsimp only [dvrPiPow, mulPow] at h
    rcases D.no_zero_div _ _ h with h1 | h2
    · exact ih h1
    · exact D.pi_ne_zero h2

private theorem dvr_div_pi_iff_val_pos {R : Type} (D : DVRData R) {x : R}
    {v : Nat} {u u' : R} (hu : D.mul u u' = D.one) (hx : x = D.mul u (dvrPiPow D v)) :
    dvrDivPi D x ↔ v ≥ 1 := by
  constructor
  · rintro ⟨t, ht⟩
    cases v with
    | zero =>
      dsimp only [dvrPiPow, mulPow] at hx
      rw [dvr_mul_one] at hx
      rw [hx] at ht
      have h1 : D.mul D.pi (D.mul t u') = D.one := by
        rw [← D.mul_assoc, ← ht, hu]
      exact False.elim (D.pi_not_unit ⟨D.mul t u', h1⟩)
    | succ k => omega
  · intro hv
    cases v with
    | zero => omega
    | succ k =>
      dsimp only [dvrPiPow, mulPow] at hx
      refine ⟨D.mul u (mulPow D.one D.mul D.pi k), ?_⟩
      rw [hx, D.mul_comm (mulPow D.one D.mul D.pi k) D.pi, ← D.mul_assoc,
          D.mul_comm u D.pi, D.mul_assoc]

/-! ### Module arithmetic helpers -/

private theorem mod_add_zero {R M : Type} {D : DVRData R} (modM : DVRMod D M) (x : M) :
    modM.add x modM.zero = x := by
  rw [modM.add_comm, modM.zero_add]

private theorem mod_neg_eq {R M : Type} {D : DVRData R} (modM : DVRMod D M) {x y : M}
    (h : modM.add x y = modM.zero) : y = modM.neg x := by
  have h1 := congrArg (modM.add (modM.neg x)) h
  rw [← modM.add_assoc, modM.add_comm (modM.neg x) x, modM.add_neg_cancel, modM.zero_add,
      mod_add_zero] at h1
  exact h1

private theorem mod_eq_of_sub_zero {R M : Type} {D : DVRData R} (modM : DVRMod D M) {x y : M}
    (h : modM.add x (modM.neg y) = modM.zero) : x = y := by
  have h1 := congrArg (fun t => modM.add t y) h
  rw [modM.zero_add, modM.add_assoc, modM.add_comm (modM.neg y) y, modM.add_neg_cancel,
      mod_add_zero] at h1
  exact h1

private theorem mod_smul_zero {R M : Type} {D : DVRData R} (modM : DVRMod D M) (r : R) :
    modM.smul r modM.zero = modM.zero := by
  have h1 := modM.smul_add r modM.zero modM.zero
  rw [modM.zero_add] at h1
  have h2 := congrArg (fun t => modM.add t (modM.neg (modM.smul r modM.zero))) h1
  rw [modM.add_neg_cancel, modM.add_assoc, modM.add_neg_cancel, mod_add_zero] at h2
  exact h2.symm

private theorem mod_smul_neg {R M : Type} {D : DVRData R} (modM : DVRMod D M) (r : R) (x : M) :
    modM.smul r (modM.neg x) = modM.neg (modM.smul r x) := by
  apply mod_neg_eq; rw [← modM.smul_add, modM.add_neg_cancel, mod_smul_zero]

private theorem mod_neg_add {R M : Type} {D : DVRData R} (modM : DVRMod D M) (x y : M) :
    modM.neg (modM.add x y) = modM.add (modM.neg x) (modM.neg y) := by
  symm; apply mod_neg_eq
  rw [modM.add_assoc, ← modM.add_assoc y, modM.add_comm y (modM.neg x),
      modM.add_assoc (modM.neg x), modM.add_neg_cancel, mod_add_zero, modM.add_neg_cancel]

private theorem mod_neg_neg {R M : Type} {D : DVRData R} (modM : DVRMod D M) (x : M) :
    modM.neg (modM.neg x) = x := by
  symm; apply mod_neg_eq; rw [modM.add_comm, modM.add_neg_cancel]

private theorem mod_neg_zero {R M : Type} {D : DVRData R} (modM : DVRMod D M) :
    modM.neg modM.zero = modM.zero :=
  (mod_neg_eq modM (modM.zero_add modM.zero)).symm

private theorem d_zero_aux {R : Type} {D : DVRData R} (C : FlatDVRComplex D) (i : Nat) :
    C.d i (C.mod i).zero = (C.mod (i + 1)).zero := by
  have h1 := C.d_add i (C.mod i).zero (C.mod i).zero
  rw [(C.mod i).zero_add] at h1
  have h2 := congrArg (fun t => (C.mod (i + 1)).add t ((C.mod (i + 1)).neg (C.d i (C.mod i).zero))) h1
  rw [(C.mod (i + 1)).add_neg_cancel, (C.mod (i + 1)).add_assoc, (C.mod (i + 1)).add_neg_cancel,
      mod_add_zero] at h2
  exact h2.symm

private theorem d_neg_aux {R : Type} {D : DVRData R} (C : FlatDVRComplex D) (i : Nat) (x : C.obj i) :
    C.d i ((C.mod i).neg x) = (C.mod (i + 1)).neg (C.d i x) := by
  apply mod_neg_eq; rw [← C.d_add, (C.mod i).add_neg_cancel, d_zero_aux]

/-! ### Part 1a: Torsion-Freeness Equivalence over Any DVR -/

private theorem locModRel_refl {R M : Type} (D : DVRData R) (modM : DVRMod D M) (p : M × Nat) :
    locModRel D modM p p :=
  ⟨0, rfl⟩

private theorem locModRel_symm {R M : Type} (D : DVRData R) (modM : DVRMod D M) (p q : M × Nat) :
    locModRel D modM p q → locModRel D modM q p := by
  rintro ⟨k, hk⟩; exact ⟨k, hk.symm⟩

private theorem locModRel_trans {R M : Type} (D : DVRData R) (modM : DVRMod D M) (p q s : M × Nat) :
    locModRel D modM p q → locModRel D modM q s → locModRel D modM p s := by
  rintro ⟨k1, h1⟩ ⟨k2, h2⟩
  refine ⟨k1 + k2 + q.2, ?_⟩
  have he1 : (k1 + k2 + q.2) + s.2 = (k2 + s.2) + (k1 + q.2) := by omega
  have he2 : (k1 + k2 + q.2) + p.2 = (k1 + p.2) + (k2 + q.2) := by omega
  rw [he1, dvrPiPow_add, modM.mul_smul, h1, ← modM.mul_smul, ← dvrPiPow_add]
  have he3 : (k2 + s.2) + (k1 + p.2) = (k1 + p.2) + (k2 + s.2) := by omega
  rw [he3, dvrPiPow_add, modM.mul_smul, h2, ← modM.mul_smul, ← dvrPiPow_add, he2]

private theorem part1a_torsion_equiv {R M : Type} (D : DVRData R) (modM : DVRMod D M) :
    ((∀ x y : M, locMap D modM x = locMap D modM y → x = y) ↔ IsTorsionFree D modM) ∧
    (IsTorsionFree D modM ↔ HasNoPiTorsion D modM) := by
  have htf_iff_pi : IsTorsionFree D modM ↔ HasNoPiTorsion D modM := by
    constructor
    · intro htf x hx
      exact htf D.pi x D.pi_ne_zero hx
    · intro hpi r x hr hrx
      rcases D.val_decomp r hr with ⟨v, u, u', hu, rfl⟩
      have h1 : modM.smul (dvrPiPow D v) x = modM.zero := by
        have h2 := congrArg (modM.smul u') hrx
        rw [mod_smul_zero, ← modM.mul_smul, ← D.mul_assoc, D.mul_comm u' u, hu, D.one_mul] at h2
        exact h2
      clear hr hrx hu u u'
      induction v with
      | zero =>
        dsimp only [dvrPiPow, mulPow] at h1
        rw [modM.one_smul] at h1; exact h1
      | succ k ih =>
        dsimp only [dvrPiPow, mulPow] at h1
        rw [D.mul_comm (mulPow D.one D.mul D.pi k) D.pi, modM.mul_smul] at h1
        exact ih (hpi _ h1)
  refine ⟨?_, htf_iff_pi⟩
  constructor
  · intro hinj
    rw [htf_iff_pi]
    intro x hx
    apply hinj x modM.zero
    apply Quot.sound
    exact ⟨1, by
      change modM.smul (dvrPiPow D 1) x = modM.smul (dvrPiPow D 1) modM.zero
      dsimp only [dvrPiPow, mulPow]
      rw [D.one_mul, mod_smul_zero, hx]⟩
  · intro htf x y hxy
    have hrel := (quot_eq_iff (locModRel_refl D modM) (locModRel_symm D modM)
      (locModRel_trans D modM)).mp hxy
    rcases hrel with ⟨k, hk⟩
    dsimp only at hk
    have hsub : modM.smul (dvrPiPow D (k + 0)) (modM.add x (modM.neg y)) = modM.zero := by
      rw [modM.smul_add, mod_smul_neg, hk, modM.add_neg_cancel]
    exact mod_eq_of_sub_zero modM (htf _ _ (dvrPiPow_ne_zero D (k + 0)) hsub)

/-! ### Part 1b: Universal Coefficient / Base Change Criterion for Flat DVR Complexes -/

private theorem cohomRel_refl {R : Type} {D : DVRData R} (C : FlatDVRComplex D) (i : Nat)
    (a : { z : C.obj i // IsCocycle C i z }) : cohomRel C i a a := by
  unfold cohomRel
  rw [(C.mod i).add_neg_cancel]
  cases i with
  | zero => rfl
  | succ k => exact ⟨(C.mod k).zero, d_zero_aux C k⟩

private theorem cohomRel_symm {R : Type} {D : DVRData R} (C : FlatDVRComplex D) (i : Nat)
    (a b : { z : C.obj i // IsCocycle C i z }) : cohomRel C i a b → cohomRel C i b a := by
  intro hab
  unfold cohomRel at hab ⊢
  have hneg : (C.mod i).add b.1 ((C.mod i).neg a.1) = (C.mod i).neg ((C.mod i).add a.1 ((C.mod i).neg b.1)) := by
    rw [mod_neg_add, mod_neg_neg, (C.mod i).add_comm]
  rw [hneg]
  cases i with
  | zero => rw [hab, mod_neg_zero]; rfl
  | succ k => rcases hab with ⟨y, hy⟩; exact ⟨(C.mod k).neg y, by rw [d_neg_aux, hy]⟩

private theorem cohomRel_trans {R : Type} {D : DVRData R} (C : FlatDVRComplex D) (i : Nat)
    (a b c : { z : C.obj i // IsCocycle C i z }) :
    cohomRel C i a b → cohomRel C i b c → cohomRel C i a c := by
  intro hab hbc
  unfold cohomRel at hab hbc ⊢
  have hsum : (C.mod i).add a.1 ((C.mod i).neg c.1) =
      (C.mod i).add ((C.mod i).add a.1 ((C.mod i).neg b.1)) ((C.mod i).add b.1 ((C.mod i).neg c.1)) := by
    rw [(C.mod i).add_assoc, ← (C.mod i).add_assoc ((C.mod i).neg b.1) b.1,
        (C.mod i).add_comm ((C.mod i).neg b.1) b.1, (C.mod i).add_neg_cancel, (C.mod i).zero_add]
  rw [hsum]
  cases i with
  | zero => rw [hab, hbc, (C.mod 0).zero_add]; rfl
  | succ k =>
    rcases hab with ⟨y1, hy1⟩; rcases hbc with ⟨y2, hy2⟩
    exact ⟨(C.mod k).add y1 y2, by rw [C.d_add, hy1, hy2]⟩

private theorem modPiCohomRel_refl {R : Type} {D : DVRData R} (C : FlatDVRComplex D) (i : Nat)
    (a : { z : C.obj i // IsModPiCocycle C i z }) : modPiCohomRel C i a a := by
  unfold modPiCohomRel
  rw [(C.mod i).add_neg_cancel]
  cases i with
  | zero => exact ⟨(C.mod 0).zero, (mod_smul_zero (C.mod 0) D.pi).symm⟩
  | succ k => exact ⟨(C.mod k).zero, (C.mod (k + 1)).zero, by rw [d_zero_aux, mod_smul_zero, (C.mod (k + 1)).zero_add]⟩

private theorem modPiCohomRel_symm {R : Type} {D : DVRData R} (C : FlatDVRComplex D) (i : Nat)
    (a b : { z : C.obj i // IsModPiCocycle C i z }) : modPiCohomRel C i a b → modPiCohomRel C i b a := by
  intro hab
  unfold modPiCohomRel at hab ⊢
  have hneg : (C.mod i).add b.1 ((C.mod i).neg a.1) = (C.mod i).neg ((C.mod i).add a.1 ((C.mod i).neg b.1)) := by
    rw [mod_neg_add, mod_neg_neg, (C.mod i).add_comm]
  rw [hneg]
  cases i with
  | zero =>
    rcases hab with ⟨z, hz⟩
    exact ⟨(C.mod 0).neg z, by rw [hz, mod_smul_neg]⟩
  | succ k =>
    rcases hab with ⟨y, z, hyz⟩
    exact ⟨(C.mod k).neg y, (C.mod (k + 1)).neg z, by rw [hyz, mod_neg_add, d_neg_aux, mod_smul_neg]⟩

private theorem modPiCohomRel_trans {R : Type} {D : DVRData R} (C : FlatDVRComplex D) (i : Nat)
    (a b c : { z : C.obj i // IsModPiCocycle C i z }) :
    modPiCohomRel C i a b → modPiCohomRel C i b c → modPiCohomRel C i a c := by
  intro hab hbc
  unfold modPiCohomRel at hab hbc ⊢
  have hsum : (C.mod i).add a.1 ((C.mod i).neg c.1) =
      (C.mod i).add ((C.mod i).add a.1 ((C.mod i).neg b.1)) ((C.mod i).add b.1 ((C.mod i).neg c.1)) := by
    rw [(C.mod i).add_assoc, ← (C.mod i).add_assoc ((C.mod i).neg b.1) b.1,
        (C.mod i).add_comm ((C.mod i).neg b.1) b.1, (C.mod i).add_neg_cancel, (C.mod i).zero_add]
  rw [hsum]
  cases i with
  | zero =>
    rcases hab with ⟨z1, hz1⟩; rcases hbc with ⟨z2, hz2⟩
    exact ⟨(C.mod 0).add z1 z2, by rw [hz1, hz2, (C.mod 0).smul_add]⟩
  | succ k =>
    rcases hab with ⟨y1, z1, h1⟩; rcases hbc with ⟨y2, z2, h2⟩
    refine ⟨(C.mod k).add y1 y2, (C.mod (k + 1)).add z1 z2, ?_⟩
    rw [h1, h2, C.d_add, (C.mod (k + 1)).smul_add]
    rw [(C.mod (k + 1)).add_assoc, ← (C.mod (k + 1)).add_assoc ((C.mod (k + 1)).smul D.pi z1),
        (C.mod (k + 1)).add_comm ((C.mod (k + 1)).smul D.pi z1) (C.d k y2),
        (C.mod (k + 1)).add_assoc (C.d k y2), ← (C.mod (k + 1)).add_assoc]

private theorem cohom_eq_zero_iff {R : Type} {D : DVRData R} (C : FlatDVRComplex D) (i : Nat)
    (a : { z : C.obj i // IsCocycle C i z }) :
    @Eq (ComplexCohom C i) (Quot.mk (cohomRel C i) a) (cohomMod C i).zero ↔ IsCoboundary C i a.1 := by
  dsimp only [cohomMod, ComplexCohom]
  rw [quot_eq_iff (cohomRel_refl C i) (cohomRel_symm C i) (cohomRel_trans C i)]
  unfold cohomRel; dsimp only
  rw [mod_neg_zero, mod_add_zero]

private theorem part1b_flat_complex {R : Type} (D : DVRData R) (C : FlatDVRComplex D) :
    IsTorsionFree D (cohomMod C 0) ∧
    (∀ i : Nat,
      IsTorsionFree D (cohomMod C (i + 1)) ↔
      ∀ z : ModPiCohom C i, ∃ x : ComplexCohom C i, specMap C i x = z) := by
  constructor
  · rw [(part1a_torsion_equiv D (cohomMod C 0)).2]
    intro x hx
    induction x using Quot.ind with | _ a =>
    have hsmul : (cohomMod C 0).smul D.pi (Quot.mk (cohomRel C 0) a) =
        Quot.mk (cohomRel C 0) ⟨(C.mod 0).smul D.pi a.1, by
          unfold IsCocycle; rw [C.d_smul, a.2, mod_smul_zero]⟩ := rfl
    rw [hsmul] at hx; replace hx := (cohom_eq_zero_iff C _ _).mp hx
    have ha0 : a.1 = (C.mod 0).zero := C.tf 0 D.pi a.1 D.pi_ne_zero hx
    rw [cohom_eq_zero_iff]
    exact ha0
  · intro i
    rw [(part1a_torsion_equiv D (cohomMod C (i + 1))).2]
    constructor
    · intro hpi z
      induction z using Quot.ind with | _ a =>
      rcases a.2 with ⟨w, hw⟩
      have hw_cocycle : IsCocycle C (i + 1) w := by
        unfold IsCocycle
        apply C.tf (i + 2) D.pi _ D.pi_ne_zero
        rw [← C.d_smul, ← hw, C.d_sq]
      have hpiw : (cohomMod C (i + 1)).smul D.pi (Quot.mk (cohomRel C (i + 1)) ⟨w, hw_cocycle⟩) =
          (cohomMod C (i + 1)).zero := by
        change Quot.mk (cohomRel C (i + 1)) ⟨(C.mod (i + 1)).smul D.pi w, _⟩ = (cohomMod C (i + 1)).zero
        exact (cohom_eq_zero_iff C (i + 1) _).mpr ⟨a.1, hw⟩
      have hw0 := hpi _ hpiw
      replace hw0 := (cohom_eq_zero_iff C _ _).mp hw0
      rcases hw0 with ⟨b, hb⟩
      let a' : C.obj i := (C.mod i).add a.1 ((C.mod i).neg ((C.mod i).smul D.pi b))
      have ha'_cocycle : IsCocycle C i a' := by
        unfold IsCocycle; dsimp only [a']
        rw [C.d_add, d_neg_aux, C.d_smul, hb, hw, (C.mod (i + 1)).add_neg_cancel]
      refine ⟨Quot.mk (cohomRel C i) ⟨a', ha'_cocycle⟩, ?_⟩
      apply Quot.sound
      unfold modPiCohomRel; dsimp only [a']
      rw [(C.mod i).add_assoc, (C.mod i).add_comm ((C.mod i).neg ((C.mod i).smul D.pi b)),
          ← (C.mod i).add_assoc, (C.mod i).add_neg_cancel, (C.mod i).zero_add, ← mod_smul_neg]
      cases i with
      | zero => exact ⟨(C.mod 0).neg b, rfl⟩
      | succ k =>
        exact ⟨(C.mod k).zero, (C.mod (k + 1)).neg b, by rw [d_zero_aux, (C.mod (k + 1)).zero_add]⟩
    · intro hsurj x hx
      induction x using Quot.ind with | _ w =>
      have hsmul : (cohomMod C (i + 1)).smul D.pi (Quot.mk (cohomRel C (i + 1)) w) =
          Quot.mk (cohomRel C (i + 1)) ⟨(C.mod (i + 1)).smul D.pi w.1, _⟩ := rfl
      rw [hsmul] at hx; replace hx := (cohom_eq_zero_iff C _ _).mp hx
      rcases hx with ⟨a, ha⟩
      have ha_mod : IsModPiCocycle C i a := ⟨w.1, ha⟩
      rcases hsurj (Quot.mk (modPiCohomRel C i) ⟨a, ha_mod⟩) with ⟨x', hx'⟩
      induction x' using Quot.ind with | _ a' =>
      have hrel := (quot_eq_iff (modPiCohomRel_refl C i) (modPiCohomRel_symm C i)
        (modPiCohomRel_trans C i)).mp hx'
      unfold modPiCohomRel at hrel; dsimp only at hrel
      rw [cohom_eq_zero_iff]
      cases i with
      | zero =>
        rcases hrel with ⟨b, hb⟩
        have hda : C.d 0 ((C.mod 0).add a'.1 ((C.mod 0).neg a)) = (C.mod 1).smul D.pi (C.d 0 b) := by
          rw [hb, C.d_smul]
        rw [C.d_add, a'.2, (C.mod 1).zero_add, d_neg_aux, ha, ← mod_smul_neg] at hda
        exact ⟨(C.mod 0).neg b, by
          rw [d_neg_aux]
          have hsub : (C.mod 1).smul D.pi ((C.mod 1).add ((C.mod 1).neg w.1) ((C.mod 1).neg (C.d 0 b))) = (C.mod 1).zero := by
            rw [(C.mod 1).smul_add, hda, mod_smul_neg, (C.mod 1).add_neg_cancel]
          have heq := mod_eq_of_sub_zero (C.mod 1) (C.tf 1 D.pi _ D.pi_ne_zero hsub)
          rw [← heq, mod_neg_neg]⟩
      | succ k =>
        rcases hrel with ⟨y, b, hyb⟩
        have hda : C.d (k + 1) ((C.mod (k + 1)).add a'.1 ((C.mod (k + 1)).neg a)) =
            (C.mod (k + 2)).smul D.pi (C.d (k + 1) b) := by
          rw [hyb, C.d_add, C.d_sq, (C.mod (k + 2)).zero_add, C.d_smul]
        rw [C.d_add, a'.2, (C.mod (k + 2)).zero_add, d_neg_aux, ha, ← mod_smul_neg] at hda
        refine ⟨(C.mod (k + 1)).neg b, ?_⟩
        rw [d_neg_aux]
        have hsub : (C.mod (k + 2)).smul D.pi ((C.mod (k + 2)).add ((C.mod (k + 2)).neg w.1) ((C.mod (k + 2)).neg (C.d (k + 1) b))) =
            (C.mod (k + 2)).zero := by
          rw [(C.mod (k + 2)).smul_add, hda, mod_smul_neg, (C.mod (k + 2)).add_neg_cancel]
        have heq := mod_eq_of_sub_zero (C.mod (k + 2)) (C.tf (k + 2) D.pi _ D.pi_ne_zero hsub)
        rw [← heq, mod_neg_neg]

/-! ## Section 2: Residue Field, Fraction Field & Smith Normal Form over Any DVR (Part 2a) -/

private theorem resRel_refl {R : Type} (D : DVRData R) (a : R) : resRel D a a :=
  ⟨D.zero, by rw [dvr_sub_self, dvr_mul_zero]⟩

private theorem resRel_symm {R : Type} (D : DVRData R) (a b : R) : resRel D a b → resRel D b a := by
  rintro ⟨t, ht⟩
  refine ⟨D.neg t, ?_⟩
  have hneg : dvrSub D b a = D.neg (dvrSub D a b) := by
    dsimp only [dvrSub]; rw [dvr_neg_add, dvr_neg_neg, D.add_comm]
  rw [hneg, ht, dvr_mul_neg]

private theorem resRel_trans {R : Type} (D : DVRData R) (a b c : R) :
    resRel D a b → resRel D b c → resRel D a c := by
  rintro ⟨t1, h1⟩ ⟨t2, h2⟩
  refine ⟨D.add t1 t2, ?_⟩
  have hsum : dvrSub D a c = D.add (dvrSub D a b) (dvrSub D b c) := by
    dsimp only [dvrSub]
    rw [D.add_assoc, ← D.add_assoc (D.neg b) b, D.add_comm (D.neg b) b, D.add_neg_cancel, D.zero_add]
  rw [hsum, h1, h2, D.left_distrib]

private theorem res_eq_iff {R : Type} (D : DVRData R) {a b : R} :
    (Quot.mk (resRel D) a : ResCarrier D) = Quot.mk (resRel D) b ↔ resRel D a b :=
  quot_eq_iff (resRel_refl D) (resRel_symm D) (resRel_trans D)

private noncomputable def resInvAux {R : Type} (D : DVRData R) (a : R) : R :=
  @dite _ (dvrDivPi D a) (Classical.propDecidable _)
    (fun _ => D.zero)
    (fun h =>
      have ha0 : a ≠ D.zero := fun hz => h ⟨D.zero, by rw [hz, dvr_mul_zero]⟩
      Classical.choose (Classical.choose_spec (Classical.choose_spec (D.val_decomp a ha0))))

private theorem resInvAux_mul {R : Type} (D : DVRData R) {a : R} (ha : ¬ dvrDivPi D a) :
    D.mul a (resInvAux D a) = D.one := by
  have ha0 : a ≠ D.zero := fun hz => ha ⟨D.zero, by rw [hz, dvr_mul_zero]⟩
  dsimp only [resInvAux]
  rw [dif_neg ha]
  let v := Classical.choose (D.val_decomp a ha0)
  let u := Classical.choose (Classical.choose_spec (D.val_decomp a ha0))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (D.val_decomp a ha0)))
  have hv0 : v = 0 := Classical.byContradiction fun hne => by
    have hdiv : dvrDivPi D a := (dvr_div_pi_iff_val_pos D hspec.1 hspec.2).mpr (by omega)
    exact ha hdiv
  have hau : a = u := by
    have h2 : a = D.mul u (mulPow D.one D.mul D.pi v) := hspec.2
    rw [hv0] at h2
    dsimp only [mulPow] at h2
    rw [dvr_mul_one] at h2
    exact h2
  exact Eq.trans (congrArg (fun x => D.mul x _) hau) hspec.1

private theorem resField_exists {R : Type} (D : DVRData R) :
    ∃ (Fk : FieldData (ResCarrier D)), IsResHom D Fk (Quot.mk (resRel D)) := by
  let zero0 : ResCarrier D := Quot.mk (resRel D) D.zero
  let one0 : ResCarrier D := Quot.mk (resRel D) D.one
  let add0 : ResCarrier D → ResCarrier D → ResCarrier D :=
    Quot.lift
      (fun a => Quot.lift (fun b => Quot.mk (resRel D) (D.add a b))
        (fun b1 b2 ⟨t, ht⟩ => Quot.sound ⟨t, by
          dsimp only [dvrSub] at ht ⊢
          rw [dvr_neg_add, D.add_assoc, ← D.add_assoc b1, D.add_comm b1 (D.neg a),
              ← D.add_assoc a, ← D.add_assoc a, D.add_neg_cancel, D.zero_add]
          exact ht⟩))
      (fun a1 a2 ⟨t, ht⟩ => funext (fun y => by
        induction y using Quot.ind with | _ b =>
        apply Quot.sound
        refine ⟨t, ?_⟩
        dsimp only [dvrSub] at ht ⊢
        rw [dvr_neg_add, D.add_assoc, ← D.add_assoc b, D.add_comm b (D.neg a2),
            D.add_assoc (D.neg a2), D.add_neg_cancel, dvr_add_zero]
        exact ht))
  let neg0 : ResCarrier D → ResCarrier D :=
    Quot.lift (fun a => Quot.mk (resRel D) (D.neg a))
      (fun a b ⟨t, ht⟩ => Quot.sound ⟨D.neg t, by
        dsimp only [dvrSub] at ht ⊢
        rw [← dvr_neg_add, ht, dvr_mul_neg]⟩)
  let mul0 : ResCarrier D → ResCarrier D → ResCarrier D :=
    Quot.lift
      (fun a => Quot.lift (fun b => Quot.mk (resRel D) (D.mul a b))
        (fun b1 b2 ⟨t, ht⟩ => Quot.sound ⟨D.mul a t, by
          dsimp only [dvrSub] at ht ⊢
          rw [← dvr_mul_neg, ← D.left_distrib, ht, ← D.mul_assoc, D.mul_comm a D.pi, D.mul_assoc]⟩))
      (fun a1 a2 ⟨t, ht⟩ => funext (fun y => by
        induction y using Quot.ind with | _ b =>
        apply Quot.sound
        refine ⟨D.mul t b, ?_⟩
        dsimp only [dvrSub] at ht ⊢
        rw [← dvr_neg_mul, ← dvr_right_distrib, ht, D.mul_assoc]))
  let inv0 : ResCarrier D → ResCarrier D :=
    Quot.lift (fun a => Quot.mk (resRel D) (resInvAux D a))
      (fun a b ⟨t, ht⟩ => by
        by_cases ha : dvrDivPi D a
        · have hb : dvrDivPi D b := by
            rcases ha with ⟨s, hs⟩
            refine ⟨dvrSub D s t, ?_⟩
            dsimp only [dvrSub] at ht ⊢
            rw [D.left_distrib, dvr_mul_neg, ← hs, ← ht]
            rw [dvr_neg_add, dvr_neg_neg, ← D.add_assoc, D.add_neg_cancel, D.zero_add]
          apply Quot.sound
          dsimp only [resInvAux]; rw [dif_pos ha, dif_pos hb]
          exact resRel_refl D D.zero
        · have hb : ¬ dvrDivPi D b := by
            intro ⟨s, hs⟩
            apply ha; refine ⟨D.add t s, ?_⟩
            dsimp only [dvrSub] at ht
            rw [D.left_distrib, ← ht, ← hs, D.add_assoc, D.add_comm (D.neg b) b,
                D.add_neg_cancel, dvr_add_zero]
          apply Quot.sound
          have hma := resInvAux_mul D ha
          have hmb := resInvAux_mul D hb
          refine ⟨D.mul (D.neg t) (D.mul (resInvAux D a) (resInvAux D b)), ?_⟩
          have h1 : dvrSub D (resInvAux D a) (resInvAux D b) =
              D.mul (dvrSub D b a) (D.mul (resInvAux D a) (resInvAux D b)) := by
            dsimp only [dvrSub]
            rw [dvr_right_distrib, dvr_neg_mul]
            have t1 : D.mul b (D.mul (resInvAux D a) (resInvAux D b)) = resInvAux D a := by
              rw [D.mul_comm (resInvAux D a), ← D.mul_assoc, hmb, D.one_mul]
            have t2 : D.mul a (D.mul (resInvAux D a) (resInvAux D b)) = resInvAux D b := by
              rw [← D.mul_assoc, hma, D.one_mul]
            rw [t1, t2]
          have hba : dvrSub D b a = D.mul D.pi (D.neg t) := by
            have hneg : dvrSub D b a = D.neg (dvrSub D a b) := by
              dsimp only [dvrSub]; rw [dvr_neg_add, dvr_neg_neg, D.add_comm]
            rw [hneg, ht, dvr_mul_neg]
          rw [h1, hba, D.mul_assoc])
  refine ⟨{
    zero := zero0
    one := one0
    add := add0
    neg := neg0
    mul := mul0
    inv := inv0
    add_assoc := fun x y z => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      induction z using Quot.ind with | _ c =>
      apply Quot.sound; rw [D.add_assoc]; exact resRel_refl D _
    zero_add := fun x => by
      induction x using Quot.ind with | _ a =>
      apply Quot.sound; rw [D.zero_add]; exact resRel_refl D _
    add_comm := fun x y => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      apply Quot.sound; rw [D.add_comm]; exact resRel_refl D _
    add_neg_cancel := fun x => by
      induction x using Quot.ind with | _ a =>
      apply Quot.sound; rw [D.add_neg_cancel]; exact resRel_refl D _
    mul_assoc := fun x y z => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      induction z using Quot.ind with | _ c =>
      apply Quot.sound; rw [D.mul_assoc]; exact resRel_refl D _
    one_mul := fun x => by
      induction x using Quot.ind with | _ a =>
      apply Quot.sound; rw [D.one_mul]; exact resRel_refl D _
    mul_comm := fun x y => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      apply Quot.sound; rw [D.mul_comm]; exact resRel_refl D _
    left_distrib := fun x y z => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      induction z using Quot.ind with | _ c =>
      apply Quot.sound; rw [D.left_distrib]; exact resRel_refl D _
    zero_ne_one := by
      intro h
      have hr := (res_eq_iff D).mp h
      rcases hr with ⟨t, ht⟩
      dsimp only [dvrSub] at ht
      rw [D.zero_add] at ht
      have h1 : D.mul D.pi (D.neg t) = D.one := by
        rw [dvr_mul_neg, ← ht, dvr_neg_neg]
      exact D.pi_not_unit ⟨D.neg t, h1⟩
    mul_inv_cancel := fun x hx => by
      induction x using Quot.ind with | _ a =>
      have ha : ¬ dvrDivPi D a := by
        intro hdiv
        apply hx
        apply Quot.sound
        rcases hdiv with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        dsimp only [dvrSub]
        have hnz : D.neg D.zero = D.zero := (dvr_neg_eq D (D.zero_add D.zero)).symm
        rw [hnz, dvr_add_zero, ht]
      apply Quot.sound
      rw [resInvAux_mul D ha]
      exact resRel_refl D _
  }, ?_⟩
  refine ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun a => ?_⟩
  change (Quot.mk (resRel D) a : ResCarrier D) = Quot.mk (resRel D) D.zero ↔ dvrDivPi D a
  rw [res_eq_iff]
  have hnz : D.neg D.zero = D.zero := (dvr_neg_eq D (D.zero_add D.zero)).symm
  dsimp only [resRel, dvrSub]
  rw [hnz, dvr_add_zero]

private theorem dvr_mul_left_comm {R : Type} (D : DVRData R) (a b c : R) :
    D.mul a (D.mul b c) = D.mul b (D.mul a c) := by
  rw [← D.mul_assoc, D.mul_comm a b, D.mul_assoc]

private theorem dvr_mul_ac4 {R : Type} (D : DVRData R) (a b c d : R) :
    D.mul (D.mul a b) (D.mul c d) = D.mul (D.mul a c) (D.mul b d) := by
  rw [D.mul_assoc, dvr_mul_left_comm D b c d, ← D.mul_assoc]

private theorem fracRel_refl {R : Type} (D : DVRData R) (p : R × Nat) : fracRel D p p := rfl

private theorem fracRel_symm {R : Type} (D : DVRData R) (p q : R × Nat) :
    fracRel D p q → fracRel D q p := Eq.symm

private theorem fracRel_trans {R : Type} (D : DVRData R) (p q s : R × Nat) :
    fracRel D p q → fracRel D q s → fracRel D p s := by
  intro h1 h2
  unfold fracRel at h1 h2 ⊢
  apply dvr_mul_right_cancel D (dvrPiPow_ne_zero D q.2)
  rw [D.mul_assoc, D.mul_comm (dvrPiPow D s.2) (dvrPiPow D q.2), ← D.mul_assoc, h1,
      D.mul_assoc, D.mul_comm (dvrPiPow D p.2) (dvrPiPow D s.2), ← D.mul_assoc q.1, h2,
      D.mul_assoc, D.mul_comm (dvrPiPow D q.2), ← D.mul_assoc]

private theorem frac_eq_iff {R : Type} (D : DVRData R) {p q : R × Nat} :
    (Quot.mk (fracRel D) p : FracCarrier D) = Quot.mk (fracRel D) q ↔ fracRel D p q :=
  quot_eq_iff (fracRel_refl D) (fracRel_symm D) (fracRel_trans D)

private noncomputable def fracInvAux {R : Type} (D : DVRData R) (p : R × Nat) : R × Nat :=
  @dite _ (p.1 = D.zero) (Classical.propDecidable _)
    (fun _ => (D.zero, 0))
    (fun h =>
      let v := Classical.choose (D.val_decomp p.1 h)
      let u' := Classical.choose (Classical.choose_spec (Classical.choose_spec (D.val_decomp p.1 h)))
      (D.mul u' (dvrPiPow D p.2), v))

private theorem fracInvAux_mul {R : Type} (D : DVRData R) {p : R × Nat} (hp : p.1 ≠ D.zero) :
    fracRel D (D.mul p.1 (fracInvAux D p).1, p.2 + (fracInvAux D p).2) (D.one, 0) := by
  dsimp only [fracInvAux]; rw [dif_neg hp]
  let v := Classical.choose (D.val_decomp p.1 hp)
  let u := Classical.choose (Classical.choose_spec (D.val_decomp p.1 hp))
  let u' := Classical.choose (Classical.choose_spec (Classical.choose_spec (D.val_decomp p.1 hp)))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (D.val_decomp p.1 hp)))
  unfold fracRel; dsimp only [dvrPiPow, mulPow]
  rw [dvr_mul_one, D.one_mul]
  change D.mul p.1 (D.mul u' (dvrPiPow D p.2)) = dvrPiPow D (p.2 + v)
  rw [hspec.2, dvrPiPow_add]
  change D.mul (D.mul u (dvrPiPow D v)) (D.mul u' (dvrPiPow D p.2)) = D.mul (dvrPiPow D p.2) (dvrPiPow D v)
  rw [D.mul_assoc, ← D.mul_assoc (dvrPiPow D v) u', D.mul_comm (dvrPiPow D v) u',
      ← D.mul_assoc u, ← D.mul_assoc u u', hspec.1, D.one_mul, D.mul_comm]

private theorem fracField_exists {R : Type} (D : DVRData R) :
    ∃ (FK : FieldData (FracCarrier D)), IsFracHom D FK (fun r => Quot.mk (fracRel D) (r, 0)) := by
  let zero0 : FracCarrier D := Quot.mk (fracRel D) (D.zero, 0)
  let one0 : FracCarrier D := Quot.mk (fracRel D) (D.one, 0)
  let add0 : FracCarrier D → FracCarrier D → FracCarrier D :=
    Quot.lift
      (fun p => Quot.lift
        (fun q => Quot.mk (fracRel D)
          (D.add (D.mul p.1 (dvrPiPow D q.2)) (D.mul q.1 (dvrPiPow D p.2)), p.2 + q.2))
        (fun q1 q2 hq => Quot.sound (by
          unfold fracRel at hq ⊢; dsimp only
          rw [dvr_right_distrib, dvr_right_distrib, dvrPiPow_add, dvrPiPow_add]
          congr 1
          · rw [D.mul_assoc, D.mul_assoc, dvr_mul_left_comm D (dvrPiPow D q1.2),
                D.mul_comm (dvrPiPow D q1.2) (dvrPiPow D q2.2), ← dvr_mul_left_comm D (dvrPiPow D q2.2)]
          · rw [D.mul_comm (dvrPiPow D p.2) (dvrPiPow D q2.2),
                D.mul_comm (dvrPiPow D p.2) (dvrPiPow D q1.2),
                dvr_mul_ac4, hq, ← dvr_mul_ac4])))
      (fun p1 p2 hp => funext (fun y => by
        induction y using Quot.ind with | _ q =>
        apply Quot.sound
        unfold fracRel at hp ⊢; dsimp only
        rw [dvr_right_distrib, dvr_right_distrib, dvrPiPow_add, dvrPiPow_add]
        congr 1
        · rw [dvr_mul_ac4, hp, ← dvr_mul_ac4]
        · exact dvr_mul_ac4 D q.1 (dvrPiPow D p1.2) (dvrPiPow D p2.2) (dvrPiPow D q.2)))
  let neg0 : FracCarrier D → FracCarrier D :=
    Quot.lift (fun p => Quot.mk (fracRel D) (D.neg p.1, p.2))
      (fun p q hp => Quot.sound (by
        unfold fracRel at hp ⊢; dsimp only
        rw [dvr_neg_mul, dvr_neg_mul, hp]))
  let mul0 : FracCarrier D → FracCarrier D → FracCarrier D :=
    Quot.lift
      (fun p => Quot.lift (fun q => Quot.mk (fracRel D) (D.mul p.1 q.1, p.2 + q.2))
        (fun q1 q2 hq => Quot.sound (by
          unfold fracRel at hq ⊢; dsimp only
          rw [dvrPiPow_add, dvrPiPow_add]
          rw [D.mul_assoc, D.mul_comm (dvrPiPow D p.2) (dvrPiPow D q2.2), ← D.mul_assoc q1.1, hq,
              D.mul_assoc, D.mul_comm (dvrPiPow D q1.2) (dvrPiPow D p.2), ← D.mul_assoc p.1])))
      (fun p1 p2 hp => funext (fun y => by
        induction y using Quot.ind with | _ q =>
        apply Quot.sound
        unfold fracRel at hp ⊢; dsimp only
        rw [dvrPiPow_add, dvrPiPow_add]
        rw [dvr_mul_ac4, hp, ← dvr_mul_ac4]))
  let inv0 : FracCarrier D → FracCarrier D :=
    Quot.lift (fun p => Quot.mk (fracRel D) (fracInvAux D p))
      (fun p q hp => by
        by_cases hp0 : p.1 = D.zero
        · have hq0 : q.1 = D.zero := by
            unfold fracRel at hp; rw [hp0, dvr_zero_mul] at hp
            rcases D.no_zero_div _ _ hp.symm with h | h
            · exact h
            · exact False.elim (dvrPiPow_ne_zero D p.2 h)
          apply Quot.sound
          dsimp only [fracInvAux]; rw [dif_pos hp0, dif_pos hq0]; rfl
        · have hq0 : q.1 ≠ D.zero := by
            intro hq0; unfold fracRel at hp; rw [hq0, dvr_zero_mul] at hp
            rcases D.no_zero_div _ _ hp with h | h
            · exact hp0 h
            · exact dvrPiPow_ne_zero D q.2 h
          apply Quot.sound
          have hmp := fracInvAux_mul D hp0
          have hmq := fracInvAux_mul D hq0
          unfold fracRel at hp hmp hmq ⊢
          dsimp only [dvrPiPow, mulPow] at hmp hmq
          rw [dvr_mul_one, D.one_mul] at hmp hmq
          change D.mul p.1 (fracInvAux D p).1 = dvrPiPow D (p.2 + (fracInvAux D p).2) at hmp
          change D.mul q.1 (fracInvAux D q).1 = dvrPiPow D (q.2 + (fracInvAux D q).2) at hmq
          apply dvr_mul_left_cancel D hp0
          apply dvr_mul_left_cancel D hq0
          have lhs_eq : D.mul q.1 (D.mul p.1 (D.mul (fracInvAux D p).1 (dvrPiPow D (fracInvAux D q).2))) =
              D.mul q.1 (D.mul (dvrPiPow D p.2) (dvrPiPow D ((fracInvAux D p).2 + (fracInvAux D q).2))) := by
            rw [← D.mul_assoc p.1, hmp, dvrPiPow_add, dvrPiPow_add, D.mul_assoc]
          have rhs_eq : D.mul q.1 (D.mul p.1 (D.mul (fracInvAux D q).1 (dvrPiPow D (fracInvAux D p).2))) =
              D.mul p.1 (D.mul (dvrPiPow D q.2) (dvrPiPow D ((fracInvAux D p).2 + (fracInvAux D q).2))) := by
            rw [dvr_mul_left_comm D q.1 p.1, ← D.mul_assoc q.1, hmq, dvrPiPow_add,
                dvrPiPow_add, D.mul_assoc, D.mul_comm (dvrPiPow D (fracInvAux D q).2)]
          rw [lhs_eq, rhs_eq, ← D.mul_assoc q.1, ← D.mul_assoc p.1, hp])
  refine ⟨{
    zero := zero0
    one := one0
    add := add0
    neg := neg0
    mul := mul0
    inv := inv0
    add_assoc := fun x y z => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      induction z using Quot.ind with | _ c =>
      apply Quot.sound; unfold fracRel; dsimp only
      have he : a.2 + (b.2 + c.2) = a.2 + b.2 + c.2 := (Nat.add_assoc a.2 b.2 c.2).symm
      rw [he]; congr 1
      rw [dvr_right_distrib, dvr_right_distrib, D.add_assoc, dvrPiPow_add, dvrPiPow_add]
      congr 1
      · rw [D.mul_assoc]
      · congr 1
        · rw [D.mul_assoc, D.mul_assoc, D.mul_comm (dvrPiPow D a.2) (dvrPiPow D c.2)]
        · rw [D.mul_assoc, D.mul_comm (dvrPiPow D a.2) (dvrPiPow D b.2)]
    zero_add := fun x => by
      induction x using Quot.ind with | _ a =>
      apply Quot.sound; unfold fracRel; dsimp only [dvrPiPow, mulPow]
      rw [dvr_zero_mul, D.zero_add, dvr_mul_one, Nat.zero_add]
    add_comm := fun x y => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      apply Quot.sound; unfold fracRel; dsimp only
      rw [D.add_comm, Nat.add_comm a.2 b.2]
    add_neg_cancel := fun x => by
      induction x using Quot.ind with | _ a =>
      apply Quot.sound; unfold fracRel; dsimp only [dvrPiPow, mulPow]
      rw [dvr_neg_mul, D.add_neg_cancel, dvr_zero_mul, dvr_zero_mul]
    mul_assoc := fun x y z => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      induction z using Quot.ind with | _ c =>
      apply Quot.sound; unfold fracRel; dsimp only
      rw [D.mul_assoc a.1 b.1 c.1, Nat.add_assoc a.2 b.2 c.2]
    one_mul := fun x => by
      induction x using Quot.ind with | _ a =>
      apply Quot.sound; unfold fracRel; dsimp only
      rw [D.one_mul, Nat.zero_add]
    mul_comm := fun x y => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      apply Quot.sound; unfold fracRel; dsimp only
      rw [D.mul_comm a.1 b.1, Nat.add_comm a.2 b.2]
    left_distrib := fun x y z => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      induction z using Quot.ind with | _ c =>
      apply Quot.sound; unfold fracRel; dsimp only
      rw [D.left_distrib, dvr_right_distrib, dvr_right_distrib,
          dvrPiPow_add, dvrPiPow_add, dvrPiPow_add, dvrPiPow_add, dvrPiPow_add]
      congr 1
      · rw [D.mul_assoc, D.mul_assoc, D.mul_assoc, D.mul_assoc, D.mul_assoc, D.mul_assoc]
        apply congrArg (D.mul a.1); apply congrArg (D.mul b.1)
        rw [dvr_mul_left_comm D (dvrPiPow D c.2) (dvrPiPow D a.2)]
        apply congrArg (D.mul (dvrPiPow D a.2)); apply congrArg (D.mul (dvrPiPow D c.2))
        exact dvr_mul_left_comm D (dvrPiPow D b.2) (dvrPiPow D a.2) _
      · rw [D.mul_assoc, D.mul_assoc, D.mul_assoc, D.mul_assoc, D.mul_assoc, D.mul_assoc]
        apply congrArg (D.mul a.1); apply congrArg (D.mul c.1)
        rw [dvr_mul_left_comm D (dvrPiPow D b.2) (dvrPiPow D a.2)]
        apply congrArg (D.mul (dvrPiPow D a.2)); apply congrArg (D.mul (dvrPiPow D b.2))
        exact dvr_mul_left_comm D (dvrPiPow D b.2) (dvrPiPow D a.2) _
    zero_ne_one := by
      intro h
      have hr := (frac_eq_iff D).mp h
      unfold fracRel at hr; dsimp only [dvrPiPow, mulPow] at hr
      rw [dvr_zero_mul, dvr_mul_one] at hr
      exact D.zero_ne_one hr
    mul_inv_cancel := fun x hx => by
      induction x using Quot.ind with | _ p =>
      have hp0 : p.1 ≠ D.zero := by
        intro hp0; apply hx; apply Quot.sound
        unfold fracRel; dsimp only [dvrPiPow, mulPow]
        rw [hp0, dvr_zero_mul, dvr_zero_mul]
      apply Quot.sound
      exact fracInvAux_mul D hp0
  }, ?_⟩
  refine ⟨rfl, rfl, fun a b => ?_, fun a b => ?_, fun a => ?_⟩
  · apply Quot.sound; unfold fracRel; dsimp only [dvrPiPow, mulPow]
    rw [dvr_mul_one, dvr_mul_one, dvr_mul_one, dvr_mul_one]
  · apply Quot.sound; unfold fracRel; dsimp only
  · change (Quot.mk (fracRel D) (a, 0) : FracCarrier D) = Quot.mk (fracRel D) (D.zero, 0) ↔ a = D.zero
    rw [frac_eq_iff]; unfold fracRel; dsimp only [dvrPiPow, mulPow]
    rw [dvr_mul_one, dvr_zero_mul]

/-! ### Finite Sum & Matrix Algebra over Any DVR -/

private theorem finSumAux_congr {A : Type} (z : A) (add : A → A → A) {k n : Nat} (hk : k ≤ n)
    {f g : Fin n → A} (h : ∀ i, f i = g i) :
    finSumAux z add k n hk f = finSumAux z add k n hk g := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [finSumAux]; rw [ih (Nat.le_of_succ_le hk), h]

private theorem finSum_congr {A : Type} (z : A) (add : A → A → A) {n : Nat}
    {f g : Fin n → A} (h : ∀ i, f i = g i) :
    finSum z add f = finSum z add g :=
  finSumAux_congr z add (Nat.le_refl n) h

private theorem dvr_finSum_zero {R : Type} (D : DVRData R) {n : Nat} (f : Fin n → R)
    (hf : ∀ i, f i = D.zero) : finSum D.zero D.add f = D.zero := by
  unfold finSum
  have haux : ∀ (k : Nat) (hk : k ≤ n), finSumAux D.zero D.add k n hk f = D.zero := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => dsimp only [finSumAux]; rw [ih (Nat.le_of_succ_le hk), hf, D.zero_add]
  exact haux n (Nat.le_refl n)

private theorem dvr_finSum_add {R : Type} (D : DVRData R) {n : Nat} (f g : Fin n → R) :
    finSum D.zero D.add (fun i => D.add (f i) (g i)) =
    D.add (finSum D.zero D.add f) (finSum D.zero D.add g) := by
  unfold finSum
  have haux : ∀ (k : Nat) (hk : k ≤ n),
      finSumAux D.zero D.add k n hk (fun i => D.add (f i) (g i)) =
      D.add (finSumAux D.zero D.add k n hk f) (finSumAux D.zero D.add k n hk g) := by
    intro k hk
    induction k with
    | zero => exact (D.zero_add D.zero).symm
    | succ k ih =>
      dsimp only [finSumAux]
      rw [ih (Nat.le_of_succ_le hk)]
      rw [D.add_assoc, ← D.add_assoc (finSumAux D.zero D.add k n _ g),
          D.add_comm (finSumAux D.zero D.add k n _ g) (f ⟨k, hk⟩),
          D.add_assoc (f ⟨k, hk⟩), ← D.add_assoc]
  exact haux n (Nat.le_refl n)

private theorem dvr_mul_finSum {R : Type} (D : DVRData R) {n : Nat} (c : R) (f : Fin n → R) :
    D.mul c (finSum D.zero D.add f) = finSum D.zero D.add (fun i => D.mul c (f i)) := by
  unfold finSum
  have haux : ∀ (k : Nat) (hk : k ≤ n),
      D.mul c (finSumAux D.zero D.add k n hk f) =
      finSumAux D.zero D.add k n hk (fun i => D.mul c (f i)) := by
    intro k hk
    induction k with
    | zero => exact dvr_mul_zero D c
    | succ k ih => dsimp only [finSumAux]; rw [D.left_distrib, ih]
  exact haux n (Nat.le_refl n)

private theorem dvr_finSum_mul {R : Type} (D : DVRData R) {n : Nat} (f : Fin n → R) (c : R) :
    D.mul (finSum D.zero D.add f) c = finSum D.zero D.add (fun i => D.mul (f i) c) := by
  rw [D.mul_comm, dvr_mul_finSum]
  exact finSum_congr D.zero D.add (fun i => D.mul_comm c (f i))

private theorem dvr_finSum_swap {R : Type} (D : DVRData R) {m n : Nat} (g : Fin m → Fin n → R) :
    finSum D.zero D.add (fun i => finSum D.zero D.add (g i)) =
    finSum D.zero D.add (fun j => finSum D.zero D.add (fun i => g i j)) := by
  unfold finSum
  have haux : ∀ (k : Nat) (hk : k ≤ m),
      finSumAux D.zero D.add k m hk (fun i => finSumAux D.zero D.add n n (Nat.le_refl n) (g i)) =
      finSumAux D.zero D.add n n (Nat.le_refl n) (fun j => finSumAux D.zero D.add k m hk (fun i => g i j)) := by
    intro k hk
    induction k with
    | zero => exact (dvr_finSum_zero D (fun _ => D.zero) (fun _ => rfl)).symm
    | succ k ih =>
      dsimp only [finSumAux]
      rw [ih (Nat.le_of_succ_le hk)]
      exact (dvr_finSum_add D (fun j => finSumAux D.zero D.add k m (Nat.le_of_succ_le hk) (fun i => g i j))
        (fun j => g ⟨k, hk⟩ j)).symm
  exact haux m (Nat.le_refl m)

private theorem dvr_finSum_ite_eq {R : Type} (D : DVRData R) {n : Nat} (p : Fin n) (v : R) :
    finSum D.zero D.add (fun i => if i = p then v else D.zero) = v := by
  unfold finSum
  have haux : ∀ (k : Nat) (hk : k ≤ n),
      finSumAux D.zero D.add k n hk (fun i => if i = p then v else D.zero) =
      if p.val < k then v else D.zero := by
    intro k hk
    induction k with
    | zero => simp [finSumAux]
    | succ k ih =>
      dsimp only [finSumAux]
      rw [ih (Nat.le_of_succ_le hk)]
      by_cases hlt : p.val < k
      · have hne : (⟨k, hk⟩ : Fin n) ≠ p := fun h => by rw [← h] at hlt; exact Nat.lt_irrefl k hlt
        rw [if_pos hlt, if_neg hne, if_pos (Nat.lt_trans hlt (Nat.lt_succ_self k)), dvr_add_zero]
      · by_cases heq : p.val = k
        · have hfin : (⟨k, hk⟩ : Fin n) = p := Fin.ext heq.symm
          rw [if_neg hlt, if_pos hfin, if_pos (by omega), D.zero_add]
        · have hne : (⟨k, hk⟩ : Fin n) ≠ p := fun h => heq (congrArg Fin.val h).symm
          rw [if_neg hlt, if_neg hne, if_neg (by omega), D.zero_add]
  rw [haux n (Nat.le_refl n), if_pos p.isLt]

private theorem dvr_finSum_ite_eq' {R : Type} (D : DVRData R) {n : Nat} (p : Fin n) (v : R) :
    finSum D.zero D.add (fun i => if p = i then v else D.zero) = v := by
  rw [finSum_congr D.zero D.add (g := fun i => if i = p then v else D.zero) (fun i => by
    by_cases h : i = p
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h])]
  exact dvr_finSum_ite_eq D p v

private theorem dvr_finSum_succ_first {R : Type} (D : DVRData R) {n : Nat} (f : Fin (n + 1) → R) :
    finSum D.zero D.add f =
    D.add (f ⟨0, Nat.zero_lt_succ n⟩) (finSum D.zero D.add (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
  unfold finSum
  have haux : ∀ (k : Nat) (hk : k ≤ n),
      finSumAux D.zero D.add (k + 1) (n + 1) (Nat.succ_le_succ hk) f =
      D.add (f ⟨0, Nat.zero_lt_succ n⟩)
            (finSumAux D.zero D.add k n hk (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
    intro k hk
    induction k with
    | zero => dsimp only [finSumAux]; rw [D.zero_add, dvr_add_zero]
    | succ k ih =>
      change D.add (finSumAux D.zero D.add (k + 1) (n + 1) (Nat.succ_le_succ (Nat.le_of_succ_le hk)) f)
                   (f ⟨k + 1, Nat.succ_lt_succ hk⟩) =
             D.add (f ⟨0, Nat.zero_lt_succ n⟩)
                   (D.add (finSumAux D.zero D.add k n (Nat.le_of_succ_le hk) (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
                          (f ⟨k + 1, Nat.succ_lt_succ hk⟩))
      rw [ih (Nat.le_of_succ_le hk), D.add_assoc]
  exact haux n (Nat.le_refl n)

private theorem dvrMatMul_assoc {R : Type} (D : DVRData R) {m k l n : Nat}
    (A : Fin m → Fin k → R) (B : Fin k → Fin l → R) (C : Fin l → Fin n → R) :
    dvrMatMul D (dvrMatMul D A B) C = dvrMatMul D A (dvrMatMul D B C) := by
  funext i j; unfold dvrMatMul
  refine Eq.trans
    (finSum_congr D.zero D.add (fun p => dvr_finSum_mul D (fun q => D.mul (A i q) (B q p)) (C p j))) ?_
  rw [dvr_finSum_swap]
  exact finSum_congr D.zero D.add (fun q => by
    rw [dvr_mul_finSum]
    exact finSum_congr D.zero D.add (fun p => D.mul_assoc (A i q) (B q p) (C p j)))

private theorem dvrMatMul_id_left {R : Type} (D : DVRData R) {m n : Nat} (A : Fin m → Fin n → R) :
    dvrMatMul D (dvrMatId D m) A = A := by
  funext i j; unfold dvrMatMul dvrMatId
  rw [finSum_congr D.zero D.add (g := fun l => if i = l then A i j else D.zero) (fun l => by
    by_cases h : i = l
    · subst h; rw [if_pos rfl, if_pos rfl, D.one_mul]
    · rw [if_neg h, if_neg h, dvr_zero_mul])]
  exact dvr_finSum_ite_eq' D i (A i j)

private theorem dvrMatMul_id_right {R : Type} (D : DVRData R) {m n : Nat} (A : Fin m → Fin n → R) :
    dvrMatMul D A (dvrMatId D n) = A := by
  funext i j; unfold dvrMatMul dvrMatId
  rw [finSum_congr D.zero D.add (g := fun l => if l = j then A i j else D.zero) (fun l => by
    by_cases h : l = j
    · subst h; rw [if_pos rfl, if_pos rfl, dvr_mul_one]
    · rw [if_neg h, if_neg h, dvr_mul_zero])]
  exact dvr_finSum_ite_eq D j (A i j)

private theorem dvrMatVec_mul {R : Type} (D : DVRData R) {m k n : Nat}
    (A : Fin m → Fin k → R) (B : Fin k → Fin n → R) (v : Fin n → R) :
    dvrMatVec D (dvrMatMul D A B) v = dvrMatVec D A (dvrMatVec D B v) := by
  funext i; unfold dvrMatVec dvrMatMul
  refine Eq.trans
    (finSum_congr D.zero D.add (fun j => dvr_finSum_mul D (fun l => D.mul (A i l) (B l j)) (v j))) ?_
  rw [dvr_finSum_swap]
  exact finSum_congr D.zero D.add (fun l => by
    rw [dvr_mul_finSum]
    exact finSum_congr D.zero D.add (fun j => D.mul_assoc (A i l) (B l j) (v j)))

private theorem dvrMatVec_id {R : Type} (D : DVRData R) {n : Nat} (v : Fin n → R) :
    dvrMatVec D (dvrMatId D n) v = v := by
  funext i; unfold dvrMatVec dvrMatId
  rw [finSum_congr D.zero D.add (g := fun j => if i = j then v i else D.zero) (fun j => by
    by_cases h : i = j
    · subst h; rw [if_pos rfl, if_pos rfl, D.one_mul]
    · rw [if_neg h, if_neg h, dvr_zero_mul])]
  exact dvr_finSum_ite_eq' D i (v i)

private theorem isDVRInvertible_id {R : Type} (D : DVRData R) (n : Nat) :
    IsDVRInvertible D (dvrMatId D n) :=
  ⟨dvrMatId D n, dvrMatMul_id_left D _, dvrMatMul_id_left D _⟩

private theorem isDVRInvertible_mul {R : Type} (D : DVRData R) {n : Nat}
    {U V : Fin n → Fin n → R} (hU : IsDVRInvertible D U) (hV : IsDVRInvertible D V) :
    IsDVRInvertible D (dvrMatMul D U V) := by
  rcases hU with ⟨Ui, hU1, hU2⟩
  rcases hV with ⟨Vi, hV1, hV2⟩
  refine ⟨dvrMatMul D Vi Ui, ?_, ?_⟩
  · rw [dvrMatMul_assoc, ← dvrMatMul_assoc D V Vi Ui, hV1, dvrMatMul_id_left, hU1]
  · rw [dvrMatMul_assoc, ← dvrMatMul_assoc D Ui U V, hU2, dvrMatMul_id_left, hV2]

/-! ### Elementary Matrices & Smith Normal Form over Any DVR -/

private def swapIdx {n : Nat} (a b i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

private theorem swapIdx_invol {n : Nat} (a b i : Fin n) : swapIdx a b (swapIdx a b i) = i := by
  unfold swapIdx
  by_cases h1 : i = a
  · subst h1; by_cases h2 : i = b
    · subst h2; simp
    · rw [if_pos rfl, if_neg (Ne.symm h2), if_pos rfl]
  · by_cases h2 : i = b
    · subst h2; rw [if_neg h1, if_pos rfl, if_pos rfl]
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]

private def swapMat {R : Type} (D : DVRData R) {n : Nat} (a b : Fin n) : Fin n → Fin n → R :=
  fun i j => if swapIdx a b i = j then D.one else D.zero

private theorem swapMat_mul_left {R : Type} (D : DVRData R) {m n : Nat} (a b : Fin m)
    (M : Fin m → Fin n → R) (i : Fin m) (j : Fin n) :
    dvrMatMul D (swapMat D a b) M i j = M (swapIdx a b i) j := by
  unfold dvrMatMul swapMat
  rw [finSum_congr D.zero D.add (g := fun l => if swapIdx a b i = l then M (swapIdx a b i) j else D.zero) (fun l => by
    by_cases h : swapIdx a b i = l
    · subst h; rw [if_pos rfl, if_pos rfl, D.one_mul]
    · rw [if_neg h, if_neg h, dvr_zero_mul])]
  exact dvr_finSum_ite_eq' D (swapIdx a b i) (M (swapIdx a b i) j)

private theorem swapMat_mul_right {R : Type} (D : DVRData R) {m n : Nat} (a b : Fin n)
    (M : Fin m → Fin n → R) (i : Fin m) (j : Fin n) :
    dvrMatMul D M (swapMat D a b) i j = M i (swapIdx a b j) := by
  unfold dvrMatMul swapMat
  rw [finSum_congr D.zero D.add (g := fun l => if l = swapIdx a b j then M i (swapIdx a b j) else D.zero) (fun l => by
    by_cases h : l = swapIdx a b j
    · subst h; rw [swapIdx_invol, if_pos rfl, if_pos rfl, dvr_mul_one]
    · have hne : swapIdx a b l ≠ j := fun h' => h (by rw [← h', swapIdx_invol])
      rw [if_neg hne, if_neg h, dvr_mul_zero])]
  exact dvr_finSum_ite_eq D (swapIdx a b j) (M i (swapIdx a b j))

private theorem swapMat_inv {R : Type} (D : DVRData R) {n : Nat} (a b : Fin n) :
    IsDVRInvertible D (swapMat D a b) := by
  refine ⟨swapMat D a b, ?_, ?_⟩ <;>
  · funext i j; rw [swapMat_mul_left]; unfold swapMat dvrMatId; rw [swapIdx_invol]

private def scaleRow0Mat {R : Type} (D : DVRData R) {m : Nat} (u : R) : Fin (m + 1) → Fin (m + 1) → R :=
  fun i j => if i = j then (if i.val = 0 then u else D.one) else D.zero

private theorem scaleRow0Mat_mul {R : Type} (D : DVRData R) {m n : Nat} (u : R)
    (M : Fin (m + 1) → Fin n → R) (i : Fin (m + 1)) (j : Fin n) :
    dvrMatMul D (scaleRow0Mat D u) M i j = if i.val = 0 then D.mul u (M i j) else M i j := by
  unfold dvrMatMul scaleRow0Mat
  rw [finSum_congr D.zero D.add
    (g := fun l => if i = l then (if i.val = 0 then D.mul u (M i j) else M i j) else D.zero) (fun l => by
    by_cases h : i = l
    · subst h; rw [if_pos rfl, if_pos rfl]
      by_cases h0 : i.val = 0
      · rw [if_pos h0, if_pos h0]
      · rw [if_neg h0, if_neg h0, D.one_mul]
    · rw [if_neg h, if_neg h, dvr_zero_mul])]
  exact dvr_finSum_ite_eq' D i _

private theorem scaleRow0Mat_inv {R : Type} (D : DVRData R) {m : Nat} {u u' : R}
    (hu : D.mul u u' = D.one) : IsDVRInvertible D (scaleRow0Mat D (m := m) u) := by
  refine ⟨scaleRow0Mat D u', ?_, ?_⟩
  · funext i j; rw [scaleRow0Mat_mul]; unfold scaleRow0Mat dvrMatId
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl]
      by_cases h0 : i.val = 0
      · rw [if_pos h0, if_pos h0, hu]
      · rw [if_neg h0, if_neg h0]
    · rw [if_neg hij, if_neg hij]
      by_cases h0 : i.val = 0
      · rw [if_pos h0, dvr_mul_zero]
      · rw [if_neg h0]
  · funext i j; rw [scaleRow0Mat_mul]; unfold scaleRow0Mat dvrMatId
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl]
      by_cases h0 : i.val = 0
      · rw [if_pos h0, if_pos h0, D.mul_comm, hu]
      · rw [if_neg h0, if_neg h0]
    · rw [if_neg hij, if_neg hij]
      by_cases h0 : i.val = 0
      · rw [if_pos h0, dvr_mul_zero]
      · rw [if_neg h0]

private def clearCol0Mat {R : Type} (D : DVRData R) {m : Nat} (c : Fin (m + 1) → R) :
    Fin (m + 1) → Fin (m + 1) → R :=
  fun i j => if i = j then D.one else if j.val = 0 then c i else D.zero

private theorem clearCol0Mat_mul {R : Type} (D : DVRData R) {m n : Nat} (c : Fin (m + 1) → R)
    (M : Fin (m + 1) → Fin n → R) (i : Fin (m + 1)) (j : Fin n) :
    dvrMatMul D (clearCol0Mat D c) M i j =
    if i.val = 0 then M i j else D.add (D.mul (c i) (M ⟨0, Nat.zero_lt_succ m⟩ j)) (M i j) := by
  unfold dvrMatMul clearCol0Mat
  by_cases h0 : i.val = 0
  · rw [if_pos h0]
    have hi0 : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext h0
    rw [finSum_congr D.zero D.add (g := fun l => if l = i then M i j else D.zero) (fun l => by
      by_cases hl : l = i
      · subst hl; rw [if_pos rfl, if_pos rfl, D.one_mul]
      · have hl0 : l.val ≠ 0 := fun hz => hl (Fin.ext (hz.trans h0.symm))
        rw [if_neg (Ne.symm hl), if_neg hl0, if_neg hl, dvr_zero_mul])]
    exact dvr_finSum_ite_eq D i (M i j)
  · rw [if_neg h0]
    rw [dvr_finSum_succ_first]
    have hne0 : i ≠ ⟨0, Nat.zero_lt_succ m⟩ := fun h => h0 (congrArg Fin.val h)
    rw [if_neg hne0, if_pos rfl]
    congr 1
    let i' : Fin m := ⟨i.val - 1, by omega⟩
    rw [finSum_congr D.zero D.add (g := fun l : Fin m => if l = i' then M i j else D.zero) (fun l => by
      by_cases hl : l = i'
      · subst hl
        have heq : i = ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ := Fin.ext (by dsimp only [i']; omega)
        rw [if_pos heq, if_pos rfl, D.one_mul, ← heq]
      · have hne : i ≠ ⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩ := fun h =>
          hl (Fin.ext (by have hv := congrArg Fin.val h; dsimp only [i'] at hv ⊢; omega))
        have hnz : l.val + 1 ≠ 0 := Nat.succ_ne_zero l.val
        rw [if_neg hne, if_neg hnz, if_neg hl, dvr_zero_mul])]
    exact dvr_finSum_ite_eq D i' (M i j)

private theorem clearCol0Mat_inv {R : Type} (D : DVRData R) {m : Nat} (c : Fin (m + 1) → R) :
    IsDVRInvertible D (clearCol0Mat D c) := by
  refine ⟨clearCol0Mat D (fun i => D.neg (c i)), ?_, ?_⟩
  · funext i j; rw [clearCol0Mat_mul]; unfold clearCol0Mat dvrMatId
    by_cases h0 : i.val = 0
    · rw [if_pos h0]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · have hj0 : j.val ≠ 0 := fun hz => hij (Fin.ext (h0.trans hz.symm))
        rw [if_neg hij, if_neg hj0, if_neg hij]
    · rw [if_neg h0]
      by_cases hj0 : j.val = 0
      · have hj : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hj0
        subst hj
        have hne : i ≠ ⟨0, Nat.zero_lt_succ m⟩ := fun h => h0 (congrArg Fin.val h)
        rw [if_pos rfl, if_neg hne, if_pos rfl, if_neg hne, dvr_mul_one, D.add_neg_cancel]
      · have h0ne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ j := fun h => hj0 (congrArg Fin.val h).symm
        rw [if_neg h0ne, if_neg hj0, dvr_mul_zero, D.zero_add]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hij, if_neg hj0, if_neg hij]
  · funext i j; rw [clearCol0Mat_mul]; unfold clearCol0Mat dvrMatId
    by_cases h0 : i.val = 0
    · rw [if_pos h0]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · have hj0 : j.val ≠ 0 := fun hz => hij (Fin.ext (h0.trans hz.symm))
        rw [if_neg hij, if_neg hj0, if_neg hij]
    · rw [if_neg h0]
      by_cases hj0 : j.val = 0
      · have hj : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hj0
        subst hj
        have hne : i ≠ ⟨0, Nat.zero_lt_succ m⟩ := fun h => h0 (congrArg Fin.val h)
        rw [if_pos rfl, if_neg hne, if_pos rfl, if_neg hne, dvr_mul_one, D.add_comm, D.add_neg_cancel]
      · have h0ne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ j := fun h => hj0 (congrArg Fin.val h).symm
        rw [if_neg h0ne, if_neg hj0, dvr_mul_zero, D.zero_add]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hij, if_neg hj0, if_neg hij]

private def clearRow0Mat {R : Type} (D : DVRData R) {n : Nat} (c : Fin (n + 1) → R) :
    Fin (n + 1) → Fin (n + 1) → R :=
  fun i j => if i = j then D.one else if i.val = 0 then c j else D.zero

private theorem clearRow0Mat_mul {R : Type} (D : DVRData R) {m n : Nat} (c : Fin (n + 1) → R)
    (M : Fin m → Fin (n + 1) → R) (i : Fin m) (j : Fin (n + 1)) :
    dvrMatMul D M (clearRow0Mat D c) i j =
    if j.val = 0 then M i j else D.add (D.mul (M i ⟨0, Nat.zero_lt_succ n⟩) (c j)) (M i j) := by
  unfold dvrMatMul clearRow0Mat
  by_cases h0 : j.val = 0
  · rw [if_pos h0]
    rw [finSum_congr D.zero D.add (g := fun l => if l = j then M i j else D.zero) (fun l => by
      by_cases hl : l = j
      · subst hl; rw [if_pos rfl, if_pos rfl, dvr_mul_one]
      · have hl0 : l.val ≠ 0 := fun hz => hl (Fin.ext (hz.trans h0.symm))
        rw [if_neg hl, if_neg hl0, if_neg hl, dvr_mul_zero])]
    exact dvr_finSum_ite_eq D j (M i j)
  · rw [if_neg h0]
    rw [dvr_finSum_succ_first]
    have hne0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ j := fun h => h0 (congrArg Fin.val h).symm
    rw [if_neg hne0, if_pos rfl]
    congr 1
    let j' : Fin n := ⟨j.val - 1, by omega⟩
    rw [finSum_congr D.zero D.add (g := fun l : Fin n => if l = j' then M i j else D.zero) (fun l => by
      by_cases hl : l = j'
      · subst hl
        have heq : (⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp only [j']; omega)
        rw [if_pos heq, if_pos rfl, dvr_mul_one, heq]
      · have hne : (⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩ : Fin (n + 1)) ≠ j := fun h =>
          hl (Fin.ext (by have hv := congrArg Fin.val h; dsimp only [j'] at hv ⊢; omega))
        have hnz : l.val + 1 ≠ 0 := Nat.succ_ne_zero l.val
        rw [if_neg hne, if_neg hnz, if_neg hl, dvr_mul_zero])]
    exact dvr_finSum_ite_eq D j' (M i j)

private theorem clearRow0Mat_inv {R : Type} (D : DVRData R) {n : Nat} (c : Fin (n + 1) → R) :
    IsDVRInvertible D (clearRow0Mat D c) := by
  refine ⟨clearRow0Mat D (fun j => D.neg (c j)), ?_, ?_⟩
  · funext i j; rw [clearRow0Mat_mul]; unfold clearRow0Mat dvrMatId
    by_cases h0 : j.val = 0
    · rw [if_pos h0]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · have hi0 : i.val ≠ 0 := fun hz => hij (Fin.ext (hz.trans h0.symm))
        rw [if_neg hij, if_neg hi0, if_neg hij]
    · rw [if_neg h0]
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi0
        subst hi
        have hne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ j := fun h => h0 (congrArg Fin.val h).symm
        rw [if_pos rfl, if_neg hne, if_pos rfl, if_neg hne, D.one_mul, D.add_comm, D.add_neg_cancel]
      · have hi0ne : i ≠ ⟨0, Nat.zero_lt_succ n⟩ := fun h => hi0 (congrArg Fin.val h)
        rw [if_neg hi0ne, if_neg hi0, dvr_zero_mul, D.zero_add]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hij, if_neg hi0, if_neg hij]
  · funext i j; rw [clearRow0Mat_mul]; unfold clearRow0Mat dvrMatId
    by_cases h0 : j.val = 0
    · rw [if_pos h0]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · have hi0 : i.val ≠ 0 := fun hz => hij (Fin.ext (hz.trans h0.symm))
        rw [if_neg hij, if_neg hi0, if_neg hij]
    · rw [if_neg h0]
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi0
        subst hi
        have hne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ j := fun h => h0 (congrArg Fin.val h).symm
        rw [if_pos rfl, if_neg hne, if_pos rfl, if_neg hne, D.one_mul, D.add_neg_cancel]
      · have hi0ne : i ≠ ⟨0, Nat.zero_lt_succ n⟩ := fun h => hi0 (congrArg Fin.val h)
        rw [if_neg hi0ne, if_neg hi0, dvr_zero_mul, D.zero_add]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hij, if_neg hi0, if_neg hij]

private def liftMat {R : Type} (D : DVRData R) {n : Nat} (U : Fin n → Fin n → R) :
    Fin (n + 1) → Fin (n + 1) → R :=
  fun i j =>
    if hi : i.val = 0 then
      if j.val = 0 then D.one else D.zero
    else
      if hj : j.val = 0 then D.zero
      else U ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩

private theorem liftMat_mul {R : Type} (D : DVRData R) {n : Nat}
    (U V : Fin n → Fin n → R) :
    dvrMatMul D (liftMat D U) (liftMat D V) = liftMat D (dvrMatMul D U V) := by
  funext i j; unfold dvrMatMul liftMat
  rw [dvr_finSum_succ_first]; dsimp only
  by_cases hi : i.val = 0
  · rw [dif_pos hi, dif_pos hi, if_pos rfl, D.one_mul, dif_pos rfl]
    rw [dvr_finSum_zero D _ (fun l => by rw [dif_pos hi, if_neg (Nat.succ_ne_zero l.val), dvr_zero_mul]), dvr_add_zero]
  · rw [dif_neg hi, dif_neg hi, dif_pos rfl, dvr_zero_mul, D.zero_add]
    by_cases hj : j.val = 0
    · rw [dif_pos hj]
      apply dvr_finSum_zero; intro l
      rw [dif_neg hi, dif_neg (Nat.succ_ne_zero l.val), dif_neg (Nat.succ_ne_zero l.val), dif_pos hj, dvr_mul_zero]
    · rw [dif_neg hj]
      exact finSum_congr D.zero D.add (fun l => by
        rw [dif_neg hi, dif_neg (Nat.succ_ne_zero l.val), dif_neg (Nat.succ_ne_zero l.val), dif_neg hj]
        have hl : (⟨l.val + 1 - 1, by have := l.isLt; omega⟩ : Fin n) = l := Fin.ext (Nat.add_sub_cancel l.val 1)
        rw [hl])

private theorem liftMat_id {R : Type} (D : DVRData R) (n : Nat) :
    liftMat D (dvrMatId D n) = dvrMatId D (n + 1) := by
  funext i j; unfold liftMat dvrMatId
  by_cases hi : i.val = 0
  · rw [dif_pos hi]
    by_cases hj : j.val = 0
    · rw [if_pos hj, if_pos (Fin.ext (hi.trans hj.symm))]
    · rw [if_neg hj, if_neg (fun h => hj ((congrArg Fin.val h).symm.trans hi))]
  · rw [dif_neg hi]
    by_cases hj : j.val = 0
    · rw [dif_pos hj, if_neg (fun h => hi ((congrArg Fin.val h).trans hj))]
    · rw [dif_neg hj]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · have hne : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨j.val - 1, by omega⟩ := fun h =>
          hij (Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
        rw [if_neg hne, if_neg hij]

private theorem liftMat_inv {R : Type} (D : DVRData R) {n : Nat} {U : Fin n → Fin n → R}
    (hU : IsDVRInvertible D U) : IsDVRInvertible D (liftMat D U) := by
  rcases hU with ⟨Ui, h1, h2⟩
  exact ⟨liftMat D Ui, by rw [liftMat_mul, h1, liftMat_id], by rw [liftMat_mul, h2, liftMat_id]⟩

private theorem dvr_min_val_entry {R : Type} (D : DVRData R) :
    ∀ (m n : Nat) (M : Fin m → Fin n → R),
      (∃ i j, M i j ≠ D.zero) →
      ∃ (i0 : Fin m) (j0 : Fin n) (v : Nat) (u u' : R),
        D.mul u u' = D.one ∧ M i0 j0 = D.mul u (dvrPiPow D v) ∧
        ∀ (i : Fin m) (j : Fin n), ∃ q : R, M i j = D.mul (dvrPiPow D v) q := by
  intro m n M hne
  have hex_v : ∃ v : Nat, ∃ (i0 : Fin m) (j0 : Fin n) (u u' : R),
      D.mul u u' = D.one ∧ M i0 j0 = D.mul u (dvrPiPow D v) := by
    rcases hne with ⟨i0, j0, hij⟩
    rcases D.val_decomp (M i0 j0) hij with ⟨v, u, u', hu, hv⟩
    exact ⟨v, i0, j0, u, u', hu, hv⟩
  have hmin : ∀ (P : Nat → Prop), (∃ v, P v) → ∃ v, P v ∧ ∀ w, w < v → ¬ P w := by
    intro P ⟨v0, hv0⟩
    have haux : ∀ (N : Nat), ∀ v ≤ N, P v → ∃ m, P m ∧ ∀ w, w < m → ¬ P w := by
      intro N
      induction N with
      | zero =>
        intro v hv hpv
        have hvz : v = 0 := by omega
        subst hvz
        exact ⟨0, hpv, fun w hw => by omega⟩
      | succ N ih =>
        intro v hv hpv
        by_cases hlt : ∃ w, w < v ∧ P w
        · rcases hlt with ⟨w, hwlt, hpw⟩
          exact ih w (by omega) hpw
        · exact ⟨v, hpv, fun w hwlt hpw => hlt ⟨w, hwlt, hpw⟩⟩
    exact haux v0 v0 (Nat.le_refl v0) hv0
  rcases hmin (fun v => ∃ (i0 : Fin m) (j0 : Fin n) (u u' : R),
      D.mul u u' = D.one ∧ M i0 j0 = D.mul u (dvrPiPow D v)) hex_v with
    ⟨v, ⟨i0, j0, u, u', hu, hv⟩, hleast⟩
  refine ⟨i0, j0, v, u, u', hu, hv, fun i j => ?_⟩
  by_cases h0 : M i j = D.zero
  · exact ⟨D.zero, by rw [h0, dvr_mul_zero]⟩
  · rcases D.val_decomp (M i j) h0 with ⟨w, w1, w1', hw1, hM⟩
    have hvw : v ≤ w := Classical.byContradiction fun hlt =>
      hleast w (by omega) ⟨i, j, w1, w1', hw1, hM⟩
    refine ⟨D.mul w1 (dvrPiPow D (w - v)), ?_⟩
    have hadd : w = v + (w - v) := by omega
    rw [hM, hadd]
    change D.mul w1 (dvrPiPow D (v + (w - v))) = D.mul (dvrPiPow D v) (D.mul w1 (dvrPiPow D (v + (w - v) - v)))
    rw [Nat.add_sub_cancel_left, dvrPiPow_add, ← D.mul_assoc, D.mul_comm w1 (dvrPiPow D v), D.mul_assoc]

private theorem dvr_snf {R : Type} (D : DVRData R) :
    ∀ (m n : Nat) (M : Fin m → Fin n → R), HasSNF D M := by
  intro m
  induction m with
  | zero =>
    intro n M
    exact ⟨dvrMatId D 0, dvrMatId D n, 0, fun i => Fin.elim0 i,
      isDVRInvertible_id D 0, isDVRInvertible_id D n, Nat.le_refl 0, Nat.zero_le n,
      fun i _ => Fin.elim0 i⟩
  | succ m ih =>
    intro n M
    cases n with
    | zero =>
      exact ⟨dvrMatId D (m + 1), dvrMatId D 0, 0, fun i => Fin.elim0 i,
        isDVRInvertible_id D (m + 1), isDVRInvertible_id D 0, Nat.zero_le _, Nat.le_refl 0,
        fun _ j => Fin.elim0 j⟩
    | succ n =>
      by_cases hzero : ∀ i j, M i j = D.zero
      · refine ⟨dvrMatId D (m + 1), dvrMatId D (n + 1), 0, fun i => Fin.elim0 i,
          isDVRInvertible_id D (m + 1), isDVRInvertible_id D (n + 1), Nat.zero_le _, Nat.zero_le _,
          fun i j => ?_⟩
        rw [dvrMatMul_id_left, dvrMatMul_id_right, dif_neg (by omega), hzero i j]
      · have hne : ∃ i j, M i j ≠ D.zero := Classical.byContradiction fun hall =>
          hzero (fun i j => Classical.byContradiction fun hne' => hall ⟨i, j, hne'⟩)
        rcases dvr_min_val_entry D (m + 1) (n + 1) M hne with ⟨i0, j0, v, u, u', hu, hv, hdiv⟩
        let i_zero : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
        let j_zero : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
        let U1 := dvrMatMul D (scaleRow0Mat D u') (swapMat D i_zero i0)
        let V1 := swapMat D j_zero j0
        let M1 := dvrMatMul D (dvrMatMul D U1 M) V1
        have hU1_inv : IsDVRInvertible D U1 :=
          isDVRInvertible_mul D (scaleRow0Mat_inv D (by rw [D.mul_comm]; exact hu)) (swapMat_inv D i_zero i0)
        have hV1_inv : IsDVRInvertible D V1 := swapMat_inv D j_zero j0
        have hM1_00 : M1 i_zero j_zero = dvrPiPow D v := by
          dsimp only [M1, U1, V1]
          rw [swapMat_mul_right, dvrMatMul_assoc, scaleRow0Mat_mul, swapMat_mul_left]
          have hs0 : swapIdx i_zero i0 i_zero = i0 := by unfold swapIdx; rw [if_pos rfl]
          have hs1 : swapIdx j_zero j0 j_zero = j0 := by unfold swapIdx; rw [if_pos rfl]
          rw [if_pos rfl, hs0, hs1, hv, ← D.mul_assoc, D.mul_comm u' u, hu, D.one_mul]
        have hM1_div : ∀ i j, ∃ q, M1 i j = D.mul (dvrPiPow D v) q := by
          intro i j
          dsimp only [M1, U1, V1]
          rw [swapMat_mul_right, dvrMatMul_assoc, scaleRow0Mat_mul, swapMat_mul_left]
          rcases hdiv (swapIdx i_zero i0 i) (swapIdx j_zero j0 j) with ⟨q, hq⟩
          by_cases h0 : i.val = 0
          · rw [if_pos h0, hq]; exact ⟨D.mul u' q, by rw [← D.mul_assoc, D.mul_comm u', D.mul_assoc]⟩
          · rw [if_neg h0, hq]; exact ⟨q, rfl⟩
        let qCol : Fin (m + 1) → R := fun i => Classical.choose (hM1_div i j_zero)
        let qRow : Fin (n + 1) → R := fun j => Classical.choose (hM1_div i_zero j)
        have hqCol : ∀ i, M1 i j_zero = D.mul (dvrPiPow D v) (qCol i) := fun i =>
          Classical.choose_spec (hM1_div i j_zero)
        have hqRow : ∀ j, M1 i_zero j = D.mul (dvrPiPow D v) (qRow j) := fun j =>
          Classical.choose_spec (hM1_div i_zero j)
        let U2 := clearCol0Mat D (fun i => D.neg (qCol i))
        let V2 := clearRow0Mat D (fun j => D.neg (qRow j))
        let M2 := dvrMatMul D (dvrMatMul D U2 M1) V2
        have hU2_inv : IsDVRInvertible D U2 := clearCol0Mat_inv D _
        have hV2_inv : IsDVRInvertible D V2 := clearRow0Mat_inv D _
        have hM2_00 : M2 i_zero j_zero = dvrPiPow D v := by
          dsimp only [M2, U2, V2]
          rw [clearRow0Mat_mul, if_pos rfl, clearCol0Mat_mul, if_pos rfl, hM1_00]
        have hM2_col0 : ∀ i : Fin (m + 1), i.val ≠ 0 → M2 i j_zero = D.zero := by
          intro i hi
          dsimp only [M2, U2, V2]
          rw [clearRow0Mat_mul, if_pos rfl, clearCol0Mat_mul, if_neg hi]
          change D.add (D.mul (D.neg (qCol i)) (M1 i_zero j_zero)) (M1 i j_zero) = D.zero
          rw [hM1_00, hqCol i, dvr_neg_mul, D.mul_comm (qCol i), D.add_comm, D.add_neg_cancel]
        have hM2_row0 : ∀ j : Fin (n + 1), j.val ≠ 0 → M2 i_zero j = D.zero := by
          intro j hj
          dsimp only [M2, U2, V2]
          rw [clearRow0Mat_mul, if_neg hj, clearCol0Mat_mul, if_pos rfl, clearCol0Mat_mul, if_pos rfl]
          change D.add (D.mul (M1 i_zero j_zero) (D.neg (qRow j))) (M1 i_zero j) = D.zero
          rw [hM1_00, hqRow j, dvr_mul_neg, D.add_comm, D.add_neg_cancel]
        let Msub : Fin m → Fin n → R := fun i j => M2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        rcases ih n Msub with ⟨Us, Vs, rs, es, hUs_inv, hVs_inv, hrs_m, hrs_n, hsnf_s⟩
        let U3 := liftMat D Us
        let V3 := liftMat D Vs
        let U := dvrMatMul D U3 (dvrMatMul D U2 U1)
        let V := dvrMatMul D (dvrMatMul D V1 V2) V3
        have hU_inv : IsDVRInvertible D U :=
          isDVRInvertible_mul D (liftMat_inv D hUs_inv) (isDVRInvertible_mul D hU2_inv hU1_inv)
        have hV_inv : IsDVRInvertible D V :=
          isDVRInvertible_mul D (isDVRInvertible_mul D hV1_inv hV2_inv) (liftMat_inv D hVs_inv)
        let e : Fin (rs + 1) → Nat := fun k =>
          if hk : k.val = 0 then v else es ⟨k.val - 1, by omega⟩
        refine ⟨U, V, rs + 1, e, hU_inv, hV_inv, Nat.succ_le_succ hrs_m, Nat.succ_le_succ hrs_n, ?_⟩
        intro i j
        have hprod : dvrMatMul D (dvrMatMul D U M) V = dvrMatMul D (dvrMatMul D U3 M2) V3 := by
          have h1 : dvrMatMul D U M = dvrMatMul D U3 (dvrMatMul D U2 (dvrMatMul D U1 M)) := by
            dsimp only [U]
            rw [dvrMatMul_assoc, dvrMatMul_assoc]
          have h2 : dvrMatMul D (dvrMatMul D U2 (dvrMatMul D U1 M)) (dvrMatMul D V1 V2) = M2 := by
            dsimp only [M2, M1]
            rw [← dvrMatMul_assoc D U2 (dvrMatMul D U1 M) V1, ← dvrMatMul_assoc D (dvrMatMul D U2 _) V1 V2]
          dsimp only [V]
          rw [h1, ← dvrMatMul_assoc D (dvrMatMul D U3 _) (dvrMatMul D V1 V2) V3,
              dvrMatMul_assoc D U3 _ (dvrMatMul D V1 V2), h2]
        rw [hprod]
        have hU3M2 : ∀ (a : Fin (m + 1)) (b : Fin (n + 1)),
            dvrMatMul D U3 M2 a b =
            if ha : a.val = 0 then M2 a b
            else if hb : b.val = 0 then D.zero
            else dvrMatMul D Us Msub ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩ := by
          intro a b; unfold dvrMatMul U3 liftMat
          rw [dvr_finSum_succ_first]; dsimp only
          by_cases ha : a.val = 0
          · rw [dif_pos ha, dif_pos ha, if_pos rfl, D.one_mul]
            have ha0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = a := Fin.ext ha.symm
            rw [ha0]
            rw [dvr_finSum_zero D _ (fun l => by rw [dif_pos ha, if_neg (Nat.succ_ne_zero l.val), dvr_zero_mul]), dvr_add_zero]
          · rw [dif_neg ha, dif_neg ha, dif_pos rfl, dvr_zero_mul, D.zero_add]
            by_cases hb : b.val = 0
            · rw [dif_pos hb]
              have hb0 : b = j_zero := Fin.ext hb
              rw [hb0]
              apply dvr_finSum_zero; intro l
              rw [hM2_col0 _ (Nat.succ_ne_zero l.val), dvr_mul_zero]
            · rw [dif_neg hb]
              exact finSum_congr D.zero D.add (fun l => by
                rw [dif_neg ha, dif_neg (Nat.succ_ne_zero l.val)]
                have hl : (⟨l.val + 1 - 1, by have := l.isLt; omega⟩ : Fin m) = l := Fin.ext (Nat.add_sub_cancel l.val 1)
                have hb' : (⟨(b.val - 1) + 1, Nat.succ_lt_succ (by have := b.isLt; omega)⟩ : Fin (n + 1)) = b := Fin.ext (by dsimp only; omega)
                dsimp only [Msub]
                rw [hl, hb'])
        change finSum D.zero D.add (fun l => D.mul (dvrMatMul D U3 M2 i l) (liftMat D Vs l j)) = _
        rw [dvr_finSum_succ_first]; dsimp only [liftMat]
        by_cases hi : i.val = 0
        · have hi0 : i = i_zero := Fin.ext hi
          by_cases hj : j.val = 0
          · rw [dif_pos rfl, if_pos hj, dvr_mul_one, hU3M2, dif_pos hi]
            rw [dvr_finSum_zero D _ (fun l => by
              rw [dif_neg (Nat.succ_ne_zero l.val), dif_pos hj, dvr_mul_zero]), dvr_add_zero]
            have hM2_ij : M2 i ⟨0, Nat.zero_lt_succ n⟩ = dvrPiPow D v := by rw [hi0]; exact hM2_00
            rw [hM2_ij, dif_pos ⟨hi.trans hj.symm, by omega⟩]
            dsimp only [e]; rw [dif_pos hi]
          · rw [dif_pos rfl, if_neg hj, dvr_mul_zero, D.zero_add]
            rw [dvr_finSum_zero D _ (fun l => by
              rw [hU3M2, dif_pos hi, hi0, hM2_row0 _ (Nat.succ_ne_zero l.val), dvr_zero_mul])]
            rw [dif_neg (fun h => hj (h.1.symm.trans hi))]
        · by_cases hj : j.val = 0
          · rw [dif_pos rfl, if_pos hj, dvr_mul_one, hU3M2, dif_neg hi, dif_pos rfl]
            rw [dvr_finSum_zero D _ (fun l => by
              rw [dif_neg (Nat.succ_ne_zero l.val), dif_pos hj, dvr_mul_zero]), D.zero_add]
            rw [dif_neg (fun h => hi (h.1.trans hj))]
          · rw [dif_pos rfl, if_neg hj, dvr_mul_zero, D.zero_add]
            rw [finSum_congr D.zero D.add
              (g := fun l : Fin n => D.mul (dvrMatMul D Us Msub ⟨i.val - 1, by omega⟩ l) (Vs l ⟨j.val - 1, by omega⟩))
              (fun l => by
                rw [hU3M2, dif_neg hi, dif_neg (Nat.succ_ne_zero l.val),
                    dif_neg (Nat.succ_ne_zero l.val), dif_neg hj]
                have hl : (⟨l.val + 1 - 1, by have := l.isLt; omega⟩ : Fin n) = l := Fin.ext (Nat.add_sub_cancel l.val 1)
                rw [hl])]
            change dvrMatMul D (dvrMatMul D Us Msub) Vs ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ = _
            rw [hsnf_s ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩]
            by_cases hcond : i.val = j.val ∧ i.val < rs + 1
            · rw [dif_pos hcond, dif_pos (by dsimp only; omega)]
              dsimp only [e]; rw [dif_neg hi]
            · rw [dif_neg hcond, dif_neg (by dsimp only; omega)]

/-! ## Section 3: Field Linear Algebra, Exact Cohomology Jump Formula & Criteria (Part 2b) -/

private theorem field_add_zero {L : Type} (F : FieldData L) (a : L) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem field_mul_zero {L : Type} (F : FieldData L) (a : L) : F.mul a F.zero = F.zero := by
  have h1 := F.left_distrib a F.zero F.zero
  rw [F.zero_add] at h1
  have h2 := congrArg (fun t => F.add t (F.neg (F.mul a F.zero))) h1
  rw [F.add_neg_cancel, F.add_assoc, F.add_neg_cancel, field_add_zero] at h2
  exact h2.symm

private theorem field_zero_mul {L : Type} (F : FieldData L) (a : L) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm]; exact field_mul_zero F a

private theorem field_mul_one {L : Type} (F : FieldData L) (a : L) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem field_add4 {L : Type} (F : FieldData L) (a b c d : L) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc, ← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d, ← F.add_assoc]

private theorem field_finSum_zero {L : Type} (F : FieldData L) {n : Nat} (f : Fin n → L)
    (hf : ∀ i, f i = F.zero) : finSum F.zero F.add f = F.zero := by
  unfold finSum
  have haux : ∀ (k : Nat) (hk : k ≤ n), finSumAux F.zero F.add k n hk f = F.zero := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => dsimp only [finSumAux]; rw [ih (Nat.le_of_succ_le hk), hf, F.zero_add]
  exact haux n (Nat.le_refl n)

private theorem field_finSum_add {L : Type} (F : FieldData L) {n : Nat} (f g : Fin n → L) :
    finSum F.zero F.add (fun i => F.add (f i) (g i)) =
    F.add (finSum F.zero F.add f) (finSum F.zero F.add g) := by
  unfold finSum
  have haux : ∀ (k : Nat) (hk : k ≤ n),
      finSumAux F.zero F.add k n hk (fun i => F.add (f i) (g i)) =
      F.add (finSumAux F.zero F.add k n hk f) (finSumAux F.zero F.add k n hk g) := by
    intro k hk
    induction k with
    | zero => exact (F.zero_add F.zero).symm
    | succ k ih =>
      dsimp only [finSumAux]; rw [ih (Nat.le_of_succ_le hk), field_add4]
  exact haux n (Nat.le_refl n)

private theorem field_mul_finSum {L : Type} (F : FieldData L) {n : Nat} (c : L) (f : Fin n → L) :
    F.mul c (finSum F.zero F.add f) = finSum F.zero F.add (fun i => F.mul c (f i)) := by
  unfold finSum
  have haux : ∀ (k : Nat) (hk : k ≤ n),
      F.mul c (finSumAux F.zero F.add k n hk f) =
      finSumAux F.zero F.add k n hk (fun i => F.mul c (f i)) := by
    intro k hk
    induction k with
    | zero => exact field_mul_zero F c
    | succ k ih => dsimp only [finSumAux]; rw [F.left_distrib, ih (Nat.le_of_succ_le hk)]
  exact haux n (Nat.le_refl n)

private theorem field_finSum_mul {L : Type} (F : FieldData L) {n : Nat} (f : Fin n → L) (c : L) :
    F.mul (finSum F.zero F.add f) c = finSum F.zero F.add (fun i => F.mul (f i) c) := by
  rw [F.mul_comm, field_mul_finSum]
  exact finSum_congr F.zero F.add (fun i => F.mul_comm c (f i))

private theorem field_finSum_swap {L : Type} (F : FieldData L) {m n : Nat} (g : Fin m → Fin n → L) :
    finSum F.zero F.add (fun i => finSum F.zero F.add (fun j => g i j)) =
    finSum F.zero F.add (fun j => finSum F.zero F.add (fun i => g i j)) := by
  unfold finSum
  have haux : ∀ (k : Nat) (hk : k ≤ m) (l : Nat) (hl : l ≤ n),
      finSumAux F.zero F.add k m hk (fun i => finSumAux F.zero F.add l n hl (fun j => g i j)) =
      finSumAux F.zero F.add l n hl (fun j => finSumAux F.zero F.add k m hk (fun i => g i j)) := by
    intro k hk l hl
    induction k with
    | zero =>
      dsimp only [finSumAux]
      induction l with
      | zero => rfl
      | succ l ihl => dsimp only [finSumAux]; rw [← ihl (Nat.le_of_succ_le hl), F.zero_add]
    | succ k ihk =>
      dsimp only [finSumAux]
      rw [ihk (Nat.le_of_succ_le hk)]
      clear ihk
      induction l with
      | zero => exact F.zero_add F.zero
      | succ l ihl =>
        dsimp only [finSumAux]
        rw [field_add4, ihl (Nat.le_of_succ_le hl)]
  exact haux m (Nat.le_refl m) n (Nat.le_refl n)

private theorem field_finSum_ite_eq {L : Type} (F : FieldData L) {n : Nat} (p : Fin n) (v : L) :
    finSum F.zero F.add (fun i => if i = p then v else F.zero) = v := by
  unfold finSum
  have haux : ∀ (k : Nat) (hk : k ≤ n),
      finSumAux F.zero F.add k n hk (fun i => if i = p then v else F.zero) =
      if p.val < k then v else F.zero := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      dsimp only [finSumAux]
      rw [ih (Nat.le_of_succ_le hk)]
      by_cases hlt : p.val < k
      · have hne : (⟨k, hk⟩ : Fin n) ≠ p := fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega
        rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt), if_neg hne, field_add_zero]
      · by_cases heq : p.val = k
        · have hfeq : (⟨k, hk⟩ : Fin n) = p := Fin.ext heq.symm
          rw [if_pos hfeq, if_neg hlt, F.zero_add, if_pos (by omega)]
        · have hne : (⟨k, hk⟩ : Fin n) ≠ p := fun h => heq (congrArg Fin.val h).symm
          rw [if_neg hne, if_neg hlt, F.zero_add, if_neg (by omega)]
  rw [haux n (Nat.le_refl n), if_pos p.isLt]

private theorem field_finSum_ite_eq' {L : Type} (F : FieldData L) {n : Nat} (p : Fin n) (v : L) :
    finSum F.zero F.add (fun i => if p = i then v else F.zero) = v := by
  rw [finSum_congr F.zero F.add (g := fun i => if i = p then v else F.zero) (fun i => by
    by_cases h : i = p
    · subst h; rfl
    · rw [if_neg (Ne.symm h), if_neg h])]
  exact field_finSum_ite_eq F p v

private theorem field_finSum_succ_first {L : Type} (F : FieldData L) {n : Nat} (f : Fin (n + 1) → L) :
    finSum F.zero F.add f =
    F.add (f ⟨0, Nat.zero_lt_succ n⟩)
          (finSum F.zero F.add (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
  unfold finSum
  have haux : ∀ (k : Nat) (hk : k ≤ n),
      finSumAux F.zero F.add (k + 1) (n + 1) (Nat.succ_le_succ hk) f =
      F.add (f ⟨0, Nat.zero_lt_succ n⟩)
            (finSumAux F.zero F.add k n hk (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
    intro k hk
    induction k with
    | zero => dsimp only [finSumAux]; rw [F.zero_add, field_add_zero]
    | succ k ih =>
      change F.add (finSumAux F.zero F.add (k + 1) (n + 1) (Nat.succ_le_succ (Nat.le_of_succ_le hk)) f)
                   (f ⟨k + 1, Nat.succ_lt_succ hk⟩) =
             F.add (f ⟨0, Nat.zero_lt_succ n⟩)
                   (F.add (finSumAux F.zero F.add k n (Nat.le_of_succ_le hk) (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
                          (f ⟨k + 1, Nat.succ_lt_succ hk⟩))
      rw [ih (Nat.le_of_succ_le hk), F.add_assoc]
  exact haux n (Nat.le_refl n)

private theorem field_finSum_split {L : Type} (F : FieldData L) {n : Nat} (r : Nat) (hr : r ≤ n)
    (f : Fin n → L) :
    finSum F.zero F.add f =
    F.add (finSum F.zero F.add (fun i : Fin r => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩))
          (finSum F.zero F.add (fun i : Fin (n - r) => f ⟨r + i.val, by have := i.isLt; omega⟩)) := by
  unfold finSum
  have haux : ∀ (k : Nat) (hk : k ≤ n - r),
      finSumAux F.zero F.add (r + k) n (by omega) f =
      F.add (finSumAux F.zero F.add r n hr f)
            (finSumAux F.zero F.add k (n - r) hk (fun i : Fin (n - r) => f ⟨r + i.val, by have := i.isLt; omega⟩)) := by
    intro k hk
    induction k with
    | zero => dsimp only [finSumAux]; rw [field_add_zero]; rfl
    | succ k ih =>
      change F.add (finSumAux F.zero F.add (r + k) n (by omega) f) (f ⟨r + k, by omega⟩) =
             F.add (finSumAux F.zero F.add r n hr f)
                   (F.add (finSumAux F.zero F.add k (n - r) (Nat.le_of_succ_le hk)
                     (fun i : Fin (n - r) => f ⟨r + i.val, by have := i.isLt; omega⟩)) (f ⟨r + k, by omega⟩))
      rw [ih (Nat.le_of_succ_le hk), F.add_assoc]
  have heq_aux : ∀ (k1 k2 : Nat) (h : k1 = k2) (hk1 : k1 ≤ n) (hk2 : k2 ≤ n),
      finSumAux F.zero F.add k1 n hk1 f = finSumAux F.zero F.add k2 n hk2 f := by
    intro k1 k2 h; subst h; intros; rfl
  have h1 : finSumAux F.zero F.add n n (Nat.le_refl n) f =
      finSumAux F.zero F.add (r + (n - r)) n (by omega) f :=
    heq_aux n (r + (n - r)) (by omega) (Nat.le_refl n) (by omega)
  rw [h1, haux (n - r) (Nat.le_refl _)]
  congr 1
  have hsub : ∀ (k : Nat) (hk : k ≤ r),
      finSumAux F.zero F.add k n (Nat.le_trans hk hr) f =
      finSumAux F.zero F.add k r hk (fun i : Fin r => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => dsimp only [finSumAux]; rw [ih (Nat.le_of_succ_le hk)]
  exact hsub r (Nat.le_refl r)

private theorem field_finSum_cast {L : Type} (F : FieldData L) {a b : Nat} (h : a = b) (f : Fin a → L) :
    finSum F.zero F.add f = finSum F.zero F.add (fun i : Fin b => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

private def fieldMatMul {L : Type} (F : FieldData L) {m k n : Nat}
    (A : Fin m → Fin k → L) (B : Fin k → Fin n → L) : Fin m → Fin n → L :=
  fun i j => finSum F.zero F.add (fun l => F.mul (A i l) (B l j))

private def fieldMatId {L : Type} (F : FieldData L) (n : Nat) : Fin n → Fin n → L :=
  fun i j => if i = j then F.one else F.zero

private def IsFieldInvertible {L : Type} (F : FieldData L) {n : Nat} (U : Fin n → Fin n → L) : Prop :=
  ∃ Uinv : Fin n → Fin n → L,
    fieldMatMul F U Uinv = fieldMatId F n ∧ fieldMatMul F Uinv U = fieldMatId F n

private def fieldStdDiag {L : Type} (F : FieldData L) (m n r : Nat) : Fin m → Fin n → L :=
  fun i j => if i.val = j.val ∧ i.val < r then F.one else F.zero

private theorem fieldMatMul_assoc {L : Type} (F : FieldData L) {m k l n : Nat}
    (A : Fin m → Fin k → L) (B : Fin k → Fin l → L) (C : Fin l → Fin n → L) :
    fieldMatMul F (fieldMatMul F A B) C = fieldMatMul F A (fieldMatMul F B C) := by
  funext i j; unfold fieldMatMul
  refine Eq.trans
    (finSum_congr F.zero F.add (fun p => field_finSum_mul F (fun q => F.mul (A i q) (B q p)) (C p j))) ?_
  rw [field_finSum_swap]
  exact finSum_congr F.zero F.add (fun q => by
    rw [field_mul_finSum]
    exact finSum_congr F.zero F.add (fun p => F.mul_assoc (A i q) (B q p) (C p j)))

private theorem fieldMatMul_id_left {L : Type} (F : FieldData L) {m n : Nat} (A : Fin m → Fin n → L) :
    fieldMatMul F (fieldMatId F m) A = A := by
  funext i j; unfold fieldMatMul fieldMatId
  rw [finSum_congr F.zero F.add (g := fun l => if i = l then A i j else F.zero) (fun l => by
    by_cases h : i = l
    · subst h; rw [if_pos rfl, if_pos rfl, F.one_mul]
    · rw [if_neg h, if_neg h, field_zero_mul])]
  exact field_finSum_ite_eq' F i (A i j)

private theorem fieldMatMul_id_right {L : Type} (F : FieldData L) {m n : Nat} (A : Fin m → Fin n → L) :
    fieldMatMul F A (fieldMatId F n) = A := by
  funext i j; unfold fieldMatMul fieldMatId
  rw [finSum_congr F.zero F.add (g := fun l => if l = j then A i j else F.zero) (fun l => by
    by_cases h : l = j
    · subst h; rw [if_pos rfl, if_pos rfl, field_mul_one]
    · rw [if_neg h, if_neg h, field_mul_zero])]
  exact field_finSum_ite_eq F j (A i j)

private theorem fieldMatVec_mul {L : Type} (F : FieldData L) {m k n : Nat}
    (A : Fin m → Fin k → L) (B : Fin k → Fin n → L) (v : Fin n → L) :
    fieldMatVec F (fieldMatMul F A B) v = fieldMatVec F A (fieldMatVec F B v) := by
  funext i; unfold fieldMatVec fieldMatMul
  refine Eq.trans
    (finSum_congr F.zero F.add (fun j => field_finSum_mul F (fun l => F.mul (A i l) (B l j)) (v j))) ?_
  rw [field_finSum_swap]
  exact finSum_congr F.zero F.add (fun l => by
    rw [field_mul_finSum]
    exact finSum_congr F.zero F.add (fun j => F.mul_assoc (A i l) (B l j) (v j)))

private theorem fieldMatVec_id {L : Type} (F : FieldData L) {n : Nat} (v : Fin n → L) :
    fieldMatVec F (fieldMatId F n) v = v := by
  funext i; unfold fieldMatVec fieldMatId
  rw [finSum_congr F.zero F.add (g := fun j => if i = j then v i else F.zero) (fun j => by
    by_cases h : i = j
    · subst h; rw [if_pos rfl, if_pos rfl, F.one_mul]
    · rw [if_neg h, if_neg h, field_zero_mul])]
  exact field_finSum_ite_eq' F i (v i)

private theorem fieldMatVec_add {L : Type} (F : FieldData L) {m n : Nat}
    (A : Fin m → Fin n → L) (u v : Fin n → L) :
    fieldMatVec F A (fun j => F.add (u j) (v j)) =
    fun i => F.add (fieldMatVec F A u i) (fieldMatVec F A v i) := by
  funext i; unfold fieldMatVec
  rw [← field_finSum_add]
  exact finSum_congr F.zero F.add (fun j => F.left_distrib (A i j) (u j) (v j))

private theorem fieldMatVec_zero {L : Type} (F : FieldData L) {m n : Nat} (A : Fin m → Fin n → L) :
    fieldMatVec F A (fun _ => F.zero) = fun _ => F.zero := by
  funext i; unfold fieldMatVec
  exact field_finSum_zero F _ (fun j => field_mul_zero F (A i j))

private theorem fieldMatVec_lincomb {L : Type} (F : FieldData L) {m n k : Nat}
    (A : Fin m → Fin n → L) (c : Fin k → L) (U : Fin k → Fin n → L) :
    fieldMatVec F A (fun j => finSum F.zero F.add (fun i => F.mul (c i) (U i j))) =
    fun p => finSum F.zero F.add (fun i => F.mul (c i) (fieldMatVec F A (U i) p)) := by
  funext p; unfold fieldMatVec
  refine Eq.trans (finSum_congr F.zero F.add (fun j => field_mul_finSum F (A p j) (fun i => F.mul (c i) (U i j)))) ?_
  rw [field_finSum_swap]
  exact finSum_congr F.zero F.add (fun i => by
    rw [field_mul_finSum]
    exact finSum_congr F.zero F.add (fun j => by
      rw [← F.mul_assoc, F.mul_comm (A p j) (c i), F.mul_assoc]))

private theorem isFieldInvertible_id {L : Type} (F : FieldData L) (n : Nat) :
    IsFieldInvertible F (fieldMatId F n) :=
  ⟨fieldMatId F n, fieldMatMul_id_left F _, fieldMatMul_id_left F _⟩

private theorem isFieldInvertible_mul {L : Type} (F : FieldData L) {n : Nat}
    {U V : Fin n → Fin n → L} (hU : IsFieldInvertible F U) (hV : IsFieldInvertible F V) :
    IsFieldInvertible F (fieldMatMul F U V) := by
  rcases hU with ⟨Ui, hU1, hU2⟩
  rcases hV with ⟨Vi, hV1, hV2⟩
  refine ⟨fieldMatMul F Vi Ui, ?_, ?_⟩
  · rw [fieldMatMul_assoc, ← fieldMatMul_assoc F V Vi Ui, hV1, fieldMatMul_id_left, hU1]
  · rw [fieldMatMul_assoc, ← fieldMatMul_assoc F Ui U V, hU2, fieldMatMul_id_left, hV2]

private theorem isFieldInvertible_symm {L : Type} (F : FieldData L) {n : Nat}
    {U Ui : Fin n → Fin n → L}
    (h1 : fieldMatMul F U Ui = fieldMatId F n) (h2 : fieldMatMul F Ui U = fieldMatId F n) :
    IsFieldInvertible F Ui :=
  ⟨U, h2, h1⟩

/-! ### Homogeneous Linear Systems Over a Field & Uniqueness of `HasQuotDim` -/

private def fieldSwapMat {L : Type} (F : FieldData L) {n : Nat} (a b : Fin n) : Fin n → Fin n → L :=
  fun i j => if swapIdx a b i = j then F.one else F.zero

private theorem fieldSwapMat_mul_left {L : Type} (F : FieldData L) {m n : Nat} (a b : Fin m)
    (M : Fin m → Fin n → L) (i : Fin m) (j : Fin n) :
    fieldMatMul F (fieldSwapMat F a b) M i j = M (swapIdx a b i) j := by
  unfold fieldMatMul fieldSwapMat
  rw [finSum_congr F.zero F.add (g := fun l => if swapIdx a b i = l then M (swapIdx a b i) j else F.zero) (fun l => by
    by_cases h : swapIdx a b i = l
    · subst h; rw [if_pos rfl, if_pos rfl, F.one_mul]
    · rw [if_neg h, if_neg h, field_zero_mul])]
  exact field_finSum_ite_eq' F (swapIdx a b i) (M (swapIdx a b i) j)

private theorem fieldSwapMat_mul_right {L : Type} (F : FieldData L) {m n : Nat} (a b : Fin n)
    (M : Fin m → Fin n → L) (i : Fin m) (j : Fin n) :
    fieldMatMul F M (fieldSwapMat F a b) i j = M i (swapIdx a b j) := by
  unfold fieldMatMul fieldSwapMat
  rw [finSum_congr F.zero F.add (g := fun l => if l = swapIdx a b j then M i (swapIdx a b j) else F.zero) (fun l => by
    by_cases h : l = swapIdx a b j
    · subst h; rw [swapIdx_invol, if_pos rfl, if_pos rfl, field_mul_one]
    · have hne : swapIdx a b l ≠ j := fun h' => h (by rw [← h', swapIdx_invol])
      rw [if_neg hne, if_neg h, field_mul_zero])]
  exact field_finSum_ite_eq F (swapIdx a b j) (M i (swapIdx a b j))

private theorem fieldSwapMat_inv {L : Type} (F : FieldData L) {n : Nat} (a b : Fin n) :
    IsFieldInvertible F (fieldSwapMat F a b) := by
  refine ⟨fieldSwapMat F a b, ?_, ?_⟩ <;>
  · funext i j; rw [fieldSwapMat_mul_left]; unfold fieldSwapMat fieldMatId; rw [swapIdx_invol]

private def fieldScaleRow0Mat {L : Type} (F : FieldData L) {m : Nat} (u : L) :
    Fin (m + 1) → Fin (m + 1) → L :=
  fun i j => if i = j then (if i.val = 0 then u else F.one) else F.zero

private theorem fieldScaleRow0Mat_mul {L : Type} (F : FieldData L) {m n : Nat} (u : L)
    (M : Fin (m + 1) → Fin n → L) (i : Fin (m + 1)) (j : Fin n) :
    fieldMatMul F (fieldScaleRow0Mat F u) M i j = if i.val = 0 then F.mul u (M i j) else M i j := by
  unfold fieldMatMul fieldScaleRow0Mat
  rw [finSum_congr F.zero F.add
    (g := fun l => if i = l then (if i.val = 0 then F.mul u (M i j) else M i j) else F.zero) (fun l => by
    by_cases h : i = l
    · subst h; rw [if_pos rfl, if_pos rfl]
      by_cases h0 : i.val = 0
      · rw [if_pos h0, if_pos h0]
      · rw [if_neg h0, if_neg h0, F.one_mul]
    · rw [if_neg h, if_neg h, field_zero_mul])]
  exact field_finSum_ite_eq' F i _

private theorem fieldScaleRow0Mat_inv {L : Type} (F : FieldData L) {m : Nat} {u : L}
    (hu : u ≠ F.zero) : IsFieldInvertible F (fieldScaleRow0Mat F (m := m) u) := by
  refine ⟨fieldScaleRow0Mat F (F.inv u), ?_, ?_⟩
  · funext i j; rw [fieldScaleRow0Mat_mul]; unfold fieldScaleRow0Mat fieldMatId
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl]
      by_cases h0 : i.val = 0
      · rw [if_pos h0, if_pos h0, F.mul_inv_cancel u hu]
      · rw [if_neg h0, if_neg h0]
    · rw [if_neg hij, if_neg hij]
      by_cases h0 : i.val = 0
      · rw [if_pos h0, field_mul_zero]
      · rw [if_neg h0]
  · funext i j; rw [fieldScaleRow0Mat_mul]; unfold fieldScaleRow0Mat fieldMatId
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl]
      by_cases h0 : i.val = 0
      · rw [if_pos h0, if_pos h0, F.mul_comm, F.mul_inv_cancel u hu]
      · rw [if_neg h0, if_neg h0]
    · rw [if_neg hij, if_neg hij]
      by_cases h0 : i.val = 0
      · rw [if_pos h0, field_mul_zero]
      · rw [if_neg h0]

private def fieldClearCol0Mat {L : Type} (F : FieldData L) {m : Nat} (c : Fin (m + 1) → L) :
    Fin (m + 1) → Fin (m + 1) → L :=
  fun i j => if i = j then F.one else if j.val = 0 then c i else F.zero

private theorem fieldClearCol0Mat_mul {L : Type} (F : FieldData L) {m n : Nat} (c : Fin (m + 1) → L)
    (M : Fin (m + 1) → Fin n → L) (i : Fin (m + 1)) (j : Fin n) :
    fieldMatMul F (fieldClearCol0Mat F c) M i j =
    if i.val = 0 then M i j else F.add (F.mul (c i) (M ⟨0, Nat.zero_lt_succ m⟩ j)) (M i j) := by
  unfold fieldMatMul fieldClearCol0Mat
  by_cases h0 : i.val = 0
  · rw [if_pos h0]
    rw [finSum_congr F.zero F.add (g := fun l => if l = i then M i j else F.zero) (fun l => by
      by_cases hl : l = i
      · subst hl; rw [if_pos rfl, if_pos rfl, F.one_mul]
      · have hl0 : l.val ≠ 0 := fun hz => hl (Fin.ext (hz.trans h0.symm))
        rw [if_neg (Ne.symm hl), if_neg hl0, if_neg hl, field_zero_mul])]
    exact field_finSum_ite_eq F i (M i j)
  · rw [if_neg h0, field_finSum_succ_first]
    have hne0 : i ≠ ⟨0, Nat.zero_lt_succ m⟩ := fun h => h0 (congrArg Fin.val h)
    rw [if_neg hne0, if_pos rfl]
    congr 1
    let i' : Fin m := ⟨i.val - 1, by omega⟩
    rw [finSum_congr F.zero F.add (g := fun l : Fin m => if l = i' then M i j else F.zero) (fun l => by
      by_cases hl : l = i'
      · subst hl
        have heq : i = ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ := Fin.ext (by dsimp only [i']; omega)
        rw [if_pos heq, if_pos rfl, F.one_mul, ← heq]
      · have hne : i ≠ ⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩ := fun h =>
          hl (Fin.ext (by have hv := congrArg Fin.val h; dsimp only [i'] at hv ⊢; omega))
        rw [if_neg hne, if_neg (Nat.succ_ne_zero l.val), if_neg hl, field_zero_mul])]
    exact field_finSum_ite_eq F i' (M i j)

private theorem fieldClearCol0Mat_inv {L : Type} (F : FieldData L) {m : Nat} (c : Fin (m + 1) → L) :
    IsFieldInvertible F (fieldClearCol0Mat F c) := by
  refine ⟨fieldClearCol0Mat F (fun i => F.neg (c i)), ?_, ?_⟩
  · funext i j; rw [fieldClearCol0Mat_mul]; unfold fieldClearCol0Mat fieldMatId
    by_cases h0 : i.val = 0
    · rw [if_pos h0]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · have hj0 : j.val ≠ 0 := fun hz => hij (Fin.ext (h0.trans hz.symm))
        rw [if_neg hij, if_neg hj0, if_neg hij]
    · rw [if_neg h0]
      by_cases hj0 : j.val = 0
      · have hj : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hj0
        subst hj
        have hne : i ≠ ⟨0, Nat.zero_lt_succ m⟩ := fun h => h0 (congrArg Fin.val h)
        rw [if_pos rfl, if_neg hne, if_pos rfl, if_neg hne, field_mul_one, F.add_neg_cancel]
      · have h0ne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ j := fun h => hj0 (congrArg Fin.val h).symm
        rw [if_neg h0ne, if_neg hj0, field_mul_zero, F.zero_add]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hij, if_neg hj0, if_neg hij]
  · funext i j; rw [fieldClearCol0Mat_mul]; unfold fieldClearCol0Mat fieldMatId
    by_cases h0 : i.val = 0
    · rw [if_pos h0]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · have hj0 : j.val ≠ 0 := fun hz => hij (Fin.ext (h0.trans hz.symm))
        rw [if_neg hij, if_neg hj0, if_neg hij]
    · rw [if_neg h0]
      by_cases hj0 : j.val = 0
      · have hj : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hj0
        subst hj
        have hne : i ≠ ⟨0, Nat.zero_lt_succ m⟩ := fun h => h0 (congrArg Fin.val h)
        rw [if_pos rfl, if_neg hne, if_pos rfl, if_neg hne, field_mul_one, F.add_comm, F.add_neg_cancel]
      · have h0ne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ j := fun h => hj0 (congrArg Fin.val h).symm
        rw [if_neg h0ne, if_neg hj0, field_mul_zero, F.zero_add]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hij, if_neg hj0, if_neg hij]

private def fieldClearRow0Mat {L : Type} (F : FieldData L) {n : Nat} (c : Fin (n + 1) → L) :
    Fin (n + 1) → Fin (n + 1) → L :=
  fun i j => if i = j then F.one else if i.val = 0 then c j else F.zero

private theorem fieldClearRow0Mat_mul {L : Type} (F : FieldData L) {m n : Nat} (c : Fin (n + 1) → L)
    (M : Fin m → Fin (n + 1) → L) (i : Fin m) (j : Fin (n + 1)) :
    fieldMatMul F M (fieldClearRow0Mat F c) i j =
    if j.val = 0 then M i j else F.add (F.mul (M i ⟨0, Nat.zero_lt_succ n⟩) (c j)) (M i j) := by
  unfold fieldMatMul fieldClearRow0Mat
  by_cases h0 : j.val = 0
  · rw [if_pos h0]
    rw [finSum_congr F.zero F.add (g := fun l => if l = j then M i j else F.zero) (fun l => by
      by_cases hl : l = j
      · subst hl; rw [if_pos rfl, if_pos rfl, field_mul_one]
      · have hl0 : l.val ≠ 0 := fun hz => hl (Fin.ext (hz.trans h0.symm))
        rw [if_neg hl, if_neg hl0, if_neg hl, field_mul_zero])]
    exact field_finSum_ite_eq F j (M i j)
  · rw [if_neg h0, field_finSum_succ_first]
    have hne0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ j := fun h => h0 (congrArg Fin.val h).symm
    rw [if_neg hne0, if_pos rfl]
    congr 1
    let j' : Fin n := ⟨j.val - 1, by omega⟩
    rw [finSum_congr F.zero F.add (g := fun l : Fin n => if l = j' then M i j else F.zero) (fun l => by
      by_cases hl : l = j'
      · subst hl
        have heq : (⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp only [j']; omega)
        rw [if_pos heq, if_pos rfl, field_mul_one, heq]
      · have hne : (⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩ : Fin (n + 1)) ≠ j := fun h =>
          hl (Fin.ext (by have hv := congrArg Fin.val h; dsimp only [j'] at hv ⊢; omega))
        rw [if_neg hne, if_neg (Nat.succ_ne_zero l.val), if_neg hl, field_mul_zero])]
    exact field_finSum_ite_eq F j' (M i j)

private theorem fieldClearRow0Mat_inv {L : Type} (F : FieldData L) {n : Nat} (c : Fin (n + 1) → L) :
    IsFieldInvertible F (fieldClearRow0Mat F c) := by
  refine ⟨fieldClearRow0Mat F (fun j => F.neg (c j)), ?_, ?_⟩
  · funext i j; rw [fieldClearRow0Mat_mul]; unfold fieldClearRow0Mat fieldMatId
    by_cases h0 : j.val = 0
    · rw [if_pos h0]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · have hi0 : i.val ≠ 0 := fun hz => hij (Fin.ext (hz.trans h0.symm))
        rw [if_neg hij, if_neg hi0, if_neg hij]
    · rw [if_neg h0]
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi0
        subst hi
        have hne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ j := fun h => h0 (congrArg Fin.val h).symm
        rw [if_pos rfl, if_neg hne, if_pos rfl, if_neg hne, F.one_mul, F.add_comm, F.add_neg_cancel]
      · have hi0ne : i ≠ ⟨0, Nat.zero_lt_succ n⟩ := fun h => hi0 (congrArg Fin.val h)
        rw [if_neg hi0ne, if_neg hi0, field_zero_mul, F.zero_add]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hij, if_neg hi0, if_neg hij]
  · funext i j; rw [fieldClearRow0Mat_mul]; unfold fieldClearRow0Mat fieldMatId
    by_cases h0 : j.val = 0
    · rw [if_pos h0]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · have hi0 : i.val ≠ 0 := fun hz => hij (Fin.ext (hz.trans h0.symm))
        rw [if_neg hij, if_neg hi0, if_neg hij]
    · rw [if_neg h0]
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi0
        subst hi
        have hne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ j := fun h => h0 (congrArg Fin.val h).symm
        rw [if_pos rfl, if_neg hne, if_pos rfl, if_neg hne, F.one_mul, F.add_neg_cancel]
      · have hi0ne : i ≠ ⟨0, Nat.zero_lt_succ n⟩ := fun h => hi0 (congrArg Fin.val h)
        rw [if_neg hi0ne, if_neg hi0, field_zero_mul, F.zero_add]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hij, if_neg hi0, if_neg hij]

private def fieldLiftMat {L : Type} (F : FieldData L) {n : Nat} (U : Fin n → Fin n → L) :
    Fin (n + 1) → Fin (n + 1) → L :=
  fun i j =>
    if hi : i.val = 0 then
      if j.val = 0 then F.one else F.zero
    else
      if hj : j.val = 0 then F.zero
      else U ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩

private theorem fieldLiftMat_mul {L : Type} (F : FieldData L) {n : Nat}
    (U V : Fin n → Fin n → L) :
    fieldMatMul F (fieldLiftMat F U) (fieldLiftMat F V) = fieldLiftMat F (fieldMatMul F U V) := by
  funext i j; unfold fieldMatMul fieldLiftMat
  rw [field_finSum_succ_first]; dsimp only
  by_cases hi : i.val = 0
  · rw [dif_pos hi, dif_pos hi, if_pos rfl, F.one_mul, dif_pos rfl]
    rw [field_finSum_zero F _ (fun l => by rw [dif_pos hi, if_neg (Nat.succ_ne_zero l.val), field_zero_mul]), field_add_zero]
  · rw [dif_neg hi, dif_neg hi, dif_pos rfl, field_zero_mul, F.zero_add]
    by_cases hj : j.val = 0
    · rw [dif_pos hj]
      apply field_finSum_zero; intro l
      rw [dif_neg hi, dif_neg (Nat.succ_ne_zero l.val), dif_neg (Nat.succ_ne_zero l.val), dif_pos hj, field_mul_zero]
    · rw [dif_neg hj]
      exact finSum_congr F.zero F.add (fun l => by
        rw [dif_neg hi, dif_neg (Nat.succ_ne_zero l.val), dif_neg (Nat.succ_ne_zero l.val), dif_neg hj]
        have hl : (⟨l.val + 1 - 1, by have := l.isLt; omega⟩ : Fin n) = l := Fin.ext (Nat.add_sub_cancel l.val 1)
        rw [hl])

private theorem fieldLiftMat_id {L : Type} (F : FieldData L) (n : Nat) :
    fieldLiftMat F (fieldMatId F n) = fieldMatId F (n + 1) := by
  funext i j; unfold fieldLiftMat fieldMatId
  by_cases hi : i.val = 0
  · rw [dif_pos hi]
    by_cases hj : j.val = 0
    · rw [if_pos hj, if_pos (Fin.ext (hi.trans hj.symm))]
    · rw [if_neg hj, if_neg (fun h => hj ((congrArg Fin.val h).symm.trans hi))]
  · rw [dif_neg hi]
    by_cases hj : j.val = 0
    · rw [dif_pos hj, if_neg (fun h => hi ((congrArg Fin.val h).trans hj))]
    · rw [dif_neg hj]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · have hne : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨j.val - 1, by omega⟩ := fun h =>
          hij (Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
        rw [if_neg hne, if_neg hij]

private theorem fieldLiftMat_inv {L : Type} (F : FieldData L) {n : Nat} {U : Fin n → Fin n → L}
    (hU : IsFieldInvertible F U) : IsFieldInvertible F (fieldLiftMat F U) := by
  rcases hU with ⟨Ui, h1, h2⟩
  exact ⟨fieldLiftMat F Ui, by rw [fieldLiftMat_mul, h1, fieldLiftMat_id], by rw [fieldLiftMat_mul, h2, fieldLiftMat_id]⟩

private theorem field_std_form {L : Type} (F : FieldData L) :
    ∀ (m n : Nat) (M : Fin m → Fin n → L),
      ∃ (U : Fin m → Fin m → L) (V : Fin n → Fin n → L) (r : Nat),
        IsFieldInvertible F U ∧ IsFieldInvertible F V ∧ r ≤ m ∧ r ≤ n ∧
        fieldMatMul F (fieldMatMul F U M) V = fieldStdDiag F m n r := by
  intro m
  induction m with
  | zero =>
    intro n M
    refine ⟨fieldMatId F 0, fieldMatId F n, 0, isFieldInvertible_id F 0, isFieldInvertible_id F n,
      Nat.le_refl 0, Nat.zero_le n, funext (fun i => Fin.elim0 i)⟩
  | succ m ih =>
    intro n M
    cases n with
    | zero =>
      refine ⟨fieldMatId F (m + 1), fieldMatId F 0, 0, isFieldInvertible_id F (m + 1), isFieldInvertible_id F 0,
        Nat.zero_le _, Nat.le_refl 0, funext (fun _ => funext (fun j => Fin.elim0 j))⟩
    | succ n =>
      by_cases hzero : ∀ i j, M i j = F.zero
      · refine ⟨fieldMatId F (m + 1), fieldMatId F (n + 1), 0,
          isFieldInvertible_id F (m + 1), isFieldInvertible_id F (n + 1),
          Nat.zero_le _, Nat.zero_le _, ?_⟩
        funext i j
        rw [fieldMatMul_id_left, fieldMatMul_id_right, hzero i j]
        unfold fieldStdDiag; rw [if_neg (by omega)]
      · have hne : ∃ i j, M i j ≠ F.zero := Classical.byContradiction fun hall =>
          hzero (fun i j => Classical.byContradiction fun hne' => hall ⟨i, j, hne'⟩)
        rcases hne with ⟨i0, j0, hij0⟩
        let i_zero : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
        let j_zero : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
        let U1 := fieldMatMul F (fieldScaleRow0Mat F (F.inv (M i0 j0))) (fieldSwapMat F i_zero i0)
        let V1 := fieldSwapMat F j_zero j0
        let M1 := fieldMatMul F (fieldMatMul F U1 M) V1
        have hinv_ne : F.inv (M i0 j0) ≠ F.zero := fun hz => by
          have h1 := F.mul_inv_cancel (M i0 j0) hij0
          rw [hz, field_mul_zero] at h1
          exact F.zero_ne_one h1
        have hU1_inv : IsFieldInvertible F U1 :=
          isFieldInvertible_mul F (fieldScaleRow0Mat_inv F hinv_ne) (fieldSwapMat_inv F i_zero i0)
        have hV1_inv : IsFieldInvertible F V1 := fieldSwapMat_inv F j_zero j0
        have hM1_00 : M1 i_zero j_zero = F.one := by
          dsimp only [M1, U1, V1]
          rw [fieldSwapMat_mul_right, fieldMatMul_assoc, fieldScaleRow0Mat_mul, fieldSwapMat_mul_left]
          have hs0 : swapIdx i_zero i0 i_zero = i0 := by unfold swapIdx; rw [if_pos rfl]
          have hs1 : swapIdx j_zero j0 j_zero = j0 := by unfold swapIdx; rw [if_pos rfl]
          rw [if_pos rfl, hs0, hs1, F.mul_comm, F.mul_inv_cancel (M i0 j0) hij0]
        let U2 := fieldClearCol0Mat F (fun i => F.neg (M1 i j_zero))
        let V2 := fieldClearRow0Mat F (fun j => F.neg (M1 i_zero j))
        let M2 := fieldMatMul F (fieldMatMul F U2 M1) V2
        have hU2_inv : IsFieldInvertible F U2 := fieldClearCol0Mat_inv F _
        have hV2_inv : IsFieldInvertible F V2 := fieldClearRow0Mat_inv F _
        have hM2_00 : M2 i_zero j_zero = F.one := by
          dsimp only [M2, U2, V2]
          rw [fieldClearRow0Mat_mul, if_pos rfl, fieldClearCol0Mat_mul, if_pos rfl, hM1_00]
        have hM2_col0 : ∀ i : Fin (m + 1), i.val ≠ 0 → M2 i j_zero = F.zero := by
          intro i hi; dsimp only [M2, U2, V2]
          rw [fieldClearRow0Mat_mul, if_pos rfl, fieldClearCol0Mat_mul, if_neg hi]
          change F.add (F.mul (F.neg (M1 i j_zero)) (M1 i_zero j_zero)) (M1 i j_zero) = F.zero
          rw [hM1_00, field_mul_one, F.add_comm, F.add_neg_cancel]
        have hM2_row0 : ∀ j : Fin (n + 1), j.val ≠ 0 → M2 i_zero j = F.zero := by
          intro j hj; dsimp only [M2, U2, V2]
          rw [fieldClearRow0Mat_mul, if_neg hj, fieldClearCol0Mat_mul, if_pos rfl, fieldClearCol0Mat_mul, if_pos rfl]
          change F.add (F.mul (M1 i_zero j_zero) (F.neg (M1 i_zero j))) (M1 i_zero j) = F.zero
          rw [hM1_00, F.one_mul, F.add_comm, F.add_neg_cancel]
        let Msub : Fin m → Fin n → L := fun i j => M2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        rcases ih n Msub with ⟨Us, Vs, rs, hUs_inv, hVs_inv, hrs_m, hrs_n, hsnf_s⟩
        let U3 := fieldLiftMat F Us
        let V3 := fieldLiftMat F Vs
        let U := fieldMatMul F U3 (fieldMatMul F U2 U1)
        let V := fieldMatMul F (fieldMatMul F V1 V2) V3
        refine ⟨U, V, rs + 1,
          isFieldInvertible_mul F (fieldLiftMat_inv F hUs_inv) (isFieldInvertible_mul F hU2_inv hU1_inv),
          isFieldInvertible_mul F (isFieldInvertible_mul F hV1_inv hV2_inv) (fieldLiftMat_inv F hVs_inv),
          Nat.succ_le_succ hrs_m, Nat.succ_le_succ hrs_n, ?_⟩
        have hprod : fieldMatMul F (fieldMatMul F U M) V = fieldMatMul F (fieldMatMul F U3 M2) V3 := by
          have h1 : fieldMatMul F U M = fieldMatMul F U3 (fieldMatMul F U2 (fieldMatMul F U1 M)) := by
            dsimp only [U]; rw [fieldMatMul_assoc, fieldMatMul_assoc]
          have h2 : fieldMatMul F (fieldMatMul F U2 (fieldMatMul F U1 M)) (fieldMatMul F V1 V2) = M2 := by
            dsimp only [M2, M1]
            rw [← fieldMatMul_assoc F U2 (fieldMatMul F U1 M) V1, ← fieldMatMul_assoc F (fieldMatMul F U2 _) V1 V2]
          dsimp only [V]
          rw [h1, ← fieldMatMul_assoc F (fieldMatMul F U3 _) (fieldMatMul F V1 V2) V3,
              fieldMatMul_assoc F U3 _ (fieldMatMul F V1 V2), h2]
        rw [hprod]
        have hU3M2 : ∀ (a : Fin (m + 1)) (b : Fin (n + 1)),
            fieldMatMul F U3 M2 a b =
            if ha : a.val = 0 then M2 a b
            else if hb : b.val = 0 then F.zero
            else fieldMatMul F Us Msub ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩ := by
          intro a b; unfold fieldMatMul U3 fieldLiftMat
          rw [field_finSum_succ_first]; dsimp only
          by_cases ha : a.val = 0
          · rw [dif_pos ha, dif_pos ha, if_pos rfl, F.one_mul]
            have ha0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = a := Fin.ext ha.symm
            rw [ha0]
            rw [field_finSum_zero F _ (fun l => by rw [dif_pos ha, if_neg (Nat.succ_ne_zero l.val), field_zero_mul]), field_add_zero]
          · rw [dif_neg ha, dif_neg ha, dif_pos rfl, field_zero_mul, F.zero_add]
            by_cases hb : b.val = 0
            · rw [dif_pos hb]
              have hb0 : b = j_zero := Fin.ext hb
              rw [hb0]
              apply field_finSum_zero; intro l
              rw [hM2_col0 _ (Nat.succ_ne_zero l.val), field_mul_zero]
            · rw [dif_neg hb]
              exact finSum_congr F.zero F.add (fun l => by
                rw [dif_neg ha, dif_neg (Nat.succ_ne_zero l.val)]
                have hl : (⟨l.val + 1 - 1, by have := l.isLt; omega⟩ : Fin m) = l := Fin.ext (Nat.add_sub_cancel l.val 1)
                have hb' : (⟨(b.val - 1) + 1, Nat.succ_lt_succ (by have := b.isLt; omega)⟩ : Fin (n + 1)) = b := Fin.ext (by dsimp only; omega)
                dsimp only [Msub]; rw [hl, hb'])
        funext i j
        change finSum F.zero F.add (fun l => F.mul (fieldMatMul F U3 M2 i l) (fieldLiftMat F Vs l j)) = fieldStdDiag F (m + 1) (n + 1) (rs + 1) i j
        rw [field_finSum_succ_first]; dsimp only [fieldLiftMat, fieldStdDiag]
        by_cases hi : i.val = 0
        · have hi0 : i = i_zero := Fin.ext hi
          by_cases hj : j.val = 0
          · rw [dif_pos rfl, if_pos hj, field_mul_one, hU3M2, dif_pos hi]
            rw [field_finSum_zero F _ (fun l => by
              rw [dif_neg (Nat.succ_ne_zero l.val), dif_pos hj, field_mul_zero]), field_add_zero]
            have hM2_ij : M2 i ⟨0, Nat.zero_lt_succ n⟩ = F.one := by rw [hi0]; exact hM2_00
            rw [hM2_ij, if_pos ⟨hi.trans hj.symm, by omega⟩]
          · rw [dif_pos rfl, if_neg hj, field_mul_zero, F.zero_add]
            rw [field_finSum_zero F _ (fun l => by
              rw [hU3M2, dif_pos hi, hi0, hM2_row0 _ (Nat.succ_ne_zero l.val), field_zero_mul])]
            rw [if_neg (fun h => hj (h.1.symm.trans hi))]
        · by_cases hj : j.val = 0
          · rw [dif_pos rfl, if_pos hj, field_mul_one, hU3M2, dif_neg hi, dif_pos rfl]
            rw [field_finSum_zero F _ (fun l => by
              rw [dif_neg (Nat.succ_ne_zero l.val), dif_pos hj, field_mul_zero]), F.zero_add]
            rw [if_neg (fun h => hi (h.1.trans hj))]
          · rw [dif_pos rfl, if_neg hj, field_mul_zero, F.zero_add]
            rw [finSum_congr F.zero F.add
              (g := fun l : Fin n => F.mul (fieldMatMul F Us Msub ⟨i.val - 1, by omega⟩ l) (Vs l ⟨j.val - 1, by omega⟩))
              (fun l => by
                rw [hU3M2, dif_neg hi, dif_neg (Nat.succ_ne_zero l.val),
                    dif_neg (Nat.succ_ne_zero l.val), dif_neg hj]
                have hl : (⟨l.val + 1 - 1, by have := l.isLt; omega⟩ : Fin n) = l := Fin.ext (Nat.add_sub_cancel l.val 1)
                rw [hl])]
            change fieldMatMul F (fieldMatMul F Us Msub) Vs ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ = _
            rw [hsnf_s]; unfold fieldStdDiag
            by_cases hcond : i.val = j.val ∧ i.val < rs + 1
            · rw [if_pos (by dsimp only; omega), if_pos hcond]
            · rw [if_neg (by dsimp only; omega), if_neg hcond]

private theorem field_homogeneous_nontrivial {L : Type} (F : FieldData L) :
    ∀ {m n : Nat} (M : Fin m → Fin n → L), m < n →
      ∃ c : Fin n → L, (∃ j, c j ≠ F.zero) ∧ fieldMatVec F M c = fun _ => F.zero := by
  intro m n M hlt
  rcases field_std_form F m n M with ⟨U, V, r, ⟨Ui, hU1, hU2⟩, ⟨Vi, hV1, hV2⟩, hrm, hrn, hdiag⟩
  have hrltn : r < n := Nat.lt_of_le_of_lt hrm hlt
  let e_r : Fin n → L := fun j => if j.val = r then F.one else F.zero
  let c : Fin n → L := fieldMatVec F V e_r
  refine ⟨c, ?_, ?_⟩
  · apply Classical.byContradiction
    intro hall
    have hcz : c = fun _ => F.zero := funext (fun j => Classical.byContradiction fun hne => hall ⟨j, hne⟩)
    have h1 : fieldMatVec F Vi c = e_r := by
      dsimp only [c]; rw [← fieldMatVec_mul, hV2, fieldMatVec_id]
    have h2 : e_r ⟨r, hrltn⟩ = F.zero := by
      rw [← h1, hcz, fieldMatVec_zero]
    dsimp only [e_r] at h2; rw [if_pos rfl] at h2
    exact F.zero_ne_one h2.symm
  · have hUMc : fieldMatVec F (fieldMatMul F U M) c = fun _ => F.zero := by
      dsimp only [c]; rw [← fieldMatVec_mul, hdiag]
      funext i; unfold fieldMatVec fieldStdDiag e_r
      apply field_finSum_zero; intro j
      by_cases hjr : j.val = r
      · rw [if_neg (by omega), field_zero_mul]
      · rw [if_neg hjr, field_mul_zero]
    have hMc : fieldMatVec F M c = fieldMatVec F Ui (fieldMatVec F (fieldMatMul F U M) c) := by
      rw [← fieldMatVec_mul F Ui (fieldMatMul F U M) c, ← fieldMatMul_assoc F Ui U M, hU2, fieldMatMul_id_left]
    rw [hMc, hUMc, fieldMatVec_zero]

private theorem hasQuotDim_le {L : Type} (F : FieldData L) {nPrev n nNext d1 d2 : Nat}
    {A : Fin n → Fin nPrev → L} {B : Fin nNext → Fin n → L}
    (h1 : HasQuotDim F A B d1) (h2 : HasQuotDim F A B d2) : d1 ≤ d2 := by
  rcases h1 with ⟨v, hv_ker, hv_indep, _⟩
  rcases h2 with ⟨w, _, _, hw_span⟩
  apply Classical.byContradiction
  intro hnotle
  have hlt : d2 < d1 := by omega
  have hex : ∀ i : Fin d1, ∃ (m : Fin d2 → L) (u : Fin nPrev → L),
      v i = fun idx => F.add (finSum F.zero F.add (fun j => F.mul (m j) (w j idx))) (fieldMatVec F A u idx) :=
    fun i => hw_span (v i) (hv_ker i)
  let M : Fin d2 → Fin d1 → L := fun j i => Classical.choose (hex i) j
  let U : Fin d1 → Fin nPrev → L := fun i => Classical.choose (Classical.choose_spec (hex i))
  have hMU : ∀ i : Fin d1,
      v i = fun idx => F.add (finSum F.zero F.add (fun j => F.mul (M j i) (w j idx))) (fieldMatVec F A (U i) idx) :=
    fun i => Classical.choose_spec (Classical.choose_spec (hex i))
  rcases field_homogeneous_nontrivial F M hlt with ⟨c, ⟨i0, hi0⟩, hMc⟩
  have hcomb : (fun idx => finSum F.zero F.add (fun i => F.mul (c i) (v i idx))) =
      fieldMatVec F A (fun p => finSum F.zero F.add (fun i => F.mul (c i) (U i p))) := by
    funext idx
    rw [fieldMatVec_lincomb]
    rw [finSum_congr F.zero F.add
      (g := fun i => F.add (F.mul (c i) (finSum F.zero F.add (fun j => F.mul (M j i) (w j idx))))
                           (F.mul (c i) (fieldMatVec F A (U i) idx)))
      (fun i => by rw [hMU i, F.left_distrib])]
    rw [field_finSum_add]
    have hfirst : finSum F.zero F.add (fun i => F.mul (c i) (finSum F.zero F.add (fun j => F.mul (M j i) (w j idx)))) = F.zero := by
      rw [finSum_congr F.zero F.add (fun i => field_mul_finSum F (c i) (fun j => F.mul (M j i) (w j idx)))]
      rw [field_finSum_swap]
      apply field_finSum_zero; intro j
      have hj := congrFun hMc j
      unfold fieldMatVec at hj
      have heq : finSum F.zero F.add (fun i => F.mul (c i) (F.mul (M j i) (w j idx))) =
          F.mul (finSum F.zero F.add (fun i => F.mul (M j i) (c i))) (w j idx) := by
        rw [field_finSum_mul]
        exact finSum_congr F.zero F.add (fun i => by rw [← F.mul_assoc, F.mul_comm (c i) (M j i)])
      rw [heq, hj, field_zero_mul]
    rw [hfirst, F.zero_add]
  exact hi0 (hv_indep c ⟨fun p => finSum F.zero F.add (fun i => F.mul (c i) (U i p)), hcomb⟩ i0)

private theorem hasQuotDim_unique {L : Type} (F : FieldData L) {nPrev n nNext d1 d2 : Nat}
    {A : Fin n → Fin nPrev → L} {B : Fin nNext → Fin n → L}
    (h1 : HasQuotDim F A B d1) (h2 : HasQuotDim F A B d2) : d1 = d2 :=
  Nat.le_antisymm (hasQuotDim_le F h1 h2) (hasQuotDim_le F h2 h1)

private theorem field_rank_unique {L : Type} (F : FieldData L) {m n r1 r2 : Nat}
    {M : Fin m → Fin n → L}
    {U1 : Fin m → Fin m → L} {V1 : Fin n → Fin n → L}
    {U2 : Fin m → Fin m → L} {V2 : Fin n → Fin n → L}
    (hU1 : IsFieldInvertible F U1) (hV1 : IsFieldInvertible F V1) (hr1m : r1 ≤ m) (hr1n : r1 ≤ n)
    (hD1 : fieldMatMul F (fieldMatMul F U1 M) V1 = fieldStdDiag F m n r1)
    (hU2 : IsFieldInvertible F U2) (hV2 : IsFieldInvertible F V2) (hr2m : r2 ≤ m) (hr2n : r2 ≤ n)
    (hD2 : fieldMatMul F (fieldMatMul F U2 M) V2 = fieldStdDiag F m n r2) :
    r1 = r2 := by
  have hle : ∀ {a b : Nat} {Ua : Fin m → Fin m → L} {Va : Fin n → Fin n → L}
      {Ub : Fin m → Fin m → L} {Vb : Fin n → Fin n → L},
      IsFieldInvertible F Ua → IsFieldInvertible F Va → a ≤ m → a ≤ n →
      fieldMatMul F (fieldMatMul F Ua M) Va = fieldStdDiag F m n a →
      IsFieldInvertible F Ub → IsFieldInvertible F Vb → b ≤ m → b ≤ n →
      fieldMatMul F (fieldMatMul F Ub M) Vb = fieldStdDiag F m n b →
      a ≤ b := by
    intro a b Ua Va Ub Vb ⟨Uai, hUa1, hUa2⟩ ⟨Vai, hVa1, hVa2⟩ ham han hDa ⟨Ubi, hUb1, hUb2⟩ ⟨Vbi, hVb1, hVb2⟩ hbm hbn hDb
    apply Classical.byContradiction
    intro hnotle
    have hlt : b < a := by omega
    let W := fieldMatMul F Ub Uai
    let T : Fin b → Fin a → L := fun i j => W ⟨i.val, Nat.lt_of_lt_of_le i.isLt hbm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt ham⟩
    rcases field_homogeneous_nontrivial F T hlt with ⟨c, ⟨j0, hj0⟩, hTc⟩
    let v : Fin n → L := fun j => if h : j.val < a then c ⟨j.val, h⟩ else F.zero
    have hDiagA : fieldMatVec F (fieldStdDiag F m n a) v = fun i => if h : i.val < a then c ⟨i.val, h⟩ else F.zero := by
      funext i; unfold fieldMatVec fieldStdDiag v
      by_cases hi : i.val < a
      · rw [dif_pos hi]
        let i_n : Fin n := ⟨i.val, Nat.lt_of_lt_of_le hi han⟩
        rw [finSum_congr F.zero F.add (g := fun j => if j = i_n then c ⟨i.val, hi⟩ else F.zero) (fun j => by
          by_cases hj : j = i_n
          · subst hj; rw [if_pos ⟨rfl, hi⟩, if_pos rfl, F.one_mul, dif_pos hi]
          · have hne : i.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
            rw [if_neg (fun h => hne h.1), if_neg hj, field_zero_mul])]
        exact field_finSum_ite_eq F i_n _
      · rw [dif_neg hi]
        apply field_finSum_zero; intro j; rw [if_neg (fun h => hi h.2), field_zero_mul]
    have hWM : fieldMatVec F (fieldMatMul F Ub M) (fieldMatVec F Va v) =
        fieldMatVec F W (fieldMatVec F (fieldStdDiag F m n a) v) := by
      rw [← hDa, ← fieldMatVec_mul, ← fieldMatVec_mul, ← fieldMatMul_assoc]
      dsimp only [W]
      rw [fieldMatMul_assoc F Ub Uai (fieldMatMul F Ua M), ← fieldMatMul_assoc F Uai Ua M, hUa2, fieldMatMul_id_left]
    have hTopZero : ∀ i : Fin b, fieldMatVec F (fieldMatMul F Ub M) (fieldMatVec F Va v) ⟨i.val, Nat.lt_of_lt_of_le i.isLt hbm⟩ = F.zero := by
      intro i
      rw [hWM, hDiagA]
      unfold fieldMatVec
      rw [field_finSum_split F a ham]
      have h1 : finSum F.zero F.add (fun j : Fin a =>
          F.mul (W ⟨i.val, Nat.lt_of_lt_of_le i.isLt hbm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt ham⟩)
                (if h : j.val < a then c ⟨j.val, h⟩ else F.zero)) = F.zero := by
        have hti := congrFun hTc i
        unfold fieldMatVec T at hti
        exact Eq.trans (finSum_congr F.zero F.add (fun j => by rw [dif_pos j.isLt])) hti
      have h2 : finSum F.zero F.add (fun j : Fin (m - a) =>
          F.mul (W ⟨i.val, Nat.lt_of_lt_of_le i.isLt hbm⟩ ⟨a + j.val, by have := j.isLt; omega⟩)
                (if h : a + j.val < a then c ⟨a + j.val, h⟩ else F.zero)) = F.zero := by
        apply field_finSum_zero; intro j; rw [dif_neg (by omega), field_mul_zero]
      rw [h1, h2, F.zero_add]
    have hAllZero : fieldMatVec F (fieldMatMul F Ub M) (fieldMatVec F Va v) = fun _ => F.zero := by
      have hEqB : fieldMatVec F (fieldMatMul F Ub M) (fieldMatVec F Va v) =
          fieldMatVec F (fieldStdDiag F m n b) (fieldMatVec F Vbi (fieldMatVec F Va v)) := by
        rw [← hDb, fieldMatVec_mul F (fieldMatMul F Ub M) Vb, ← fieldMatVec_mul F Vb Vbi,
            hVb1, fieldMatVec_id]
      funext i
      by_cases hi : i.val < b
      · exact hTopZero ⟨i.val, hi⟩
      · rw [hEqB]; unfold fieldMatVec fieldStdDiag
        apply field_finSum_zero; intro j; rw [if_neg (fun h => hi h.2), field_zero_mul]
    have hDiagZero : fieldMatVec F (fieldStdDiag F m n a) v = fun _ => F.zero := by
      have hM0 : fieldMatVec F M (fieldMatVec F Va v) = fun _ => F.zero := by
        have := congrArg (fieldMatVec F Ubi) hAllZero
        rw [← fieldMatVec_mul, ← fieldMatMul_assoc, hUb2, fieldMatMul_id_left, fieldMatVec_zero] at this
        exact this
      rw [← hDa, fieldMatVec_mul F (fieldMatMul F Ua M) Va v, fieldMatVec_mul F Ua M, hM0, fieldMatVec_zero]
    have hj0z := congrFun hDiagZero ⟨j0.val, Nat.lt_of_lt_of_le j0.isLt ham⟩
    rw [hDiagA] at hj0z
    dsimp only at hj0z; rw [dif_pos j0.isLt] at hj0z
    exact hj0 hj0z
  exact Nat.le_antisymm
    (hle hU1 hV1 hr1m hr1n hD1 hU2 hV2 hr2m hr2n hD2)
    (hle hU2 hV2 hr2m hr2n hD2 hU1 hV1 hr1m hr1n hD1)

private theorem hasQuotDim_of_ranks {L : Type} (F : FieldData L) {nPrev n nNext rA rB : Nat}
    {A : Fin n → Fin nPrev → L} {B : Fin nNext → Fin n → L}
    (hBA : fieldMatMul F B A = fun _ _ => F.zero)
    {UA : Fin n → Fin n → L} {VA : Fin nPrev → Fin nPrev → L}
    (hUA : IsFieldInvertible F UA) (hVA : IsFieldInvertible F VA) (hrAn : rA ≤ n) (hrAp : rA ≤ nPrev)
    (hDA : fieldMatMul F (fieldMatMul F UA A) VA = fieldStdDiag F n nPrev rA)
    {UB : Fin nNext → Fin nNext → L} {VB : Fin n → Fin n → L}
    (hUB : IsFieldInvertible F UB) (hVB : IsFieldInvertible F VB) (hrBnx : rB ≤ nNext) (hrBn : rB ≤ n)
    (hDB : fieldMatMul F (fieldMatMul F UB B) VB = fieldStdDiag F nNext n rB) :
    rA + rB ≤ n ∧ HasQuotDim F A B (n - rA - rB) := by
  rcases hUB with ⟨UBi, hUB1, hUB2⟩
  rcases hVB with ⟨VBi, hVB1, hVB2⟩
  let A1 : Fin n → Fin nPrev → L := fieldMatMul F VBi A
  have hA1_top : ∀ (i : Fin n) (j : Fin nPrev), i.val < rB → A1 i j = F.zero := by
    intro i j hi
    have h1 : fieldMatMul F (fieldStdDiag F nNext n rB) A1 = fun _ _ => F.zero := by
      rw [← hDB, fieldMatMul_assoc, fieldMatMul_assoc]
      dsimp only [A1]
      rw [← fieldMatMul_assoc F VB VBi A, hVB1, fieldMatMul_id_left, hBA]
      funext p q; unfold fieldMatMul
      exact field_finSum_zero F _ (fun l => field_mul_zero F (UB p l))
    have h2 := congrFun (congrFun h1 ⟨i.val, Nat.lt_of_lt_of_le hi hrBnx⟩) j
    unfold fieldMatMul fieldStdDiag at h2
    rw [finSum_congr F.zero F.add (g := fun l => if l = i then A1 i j else F.zero) (fun l => by
      by_cases hl : l = i
      · subst hl; rw [if_pos ⟨rfl, hi⟩, if_pos rfl, F.one_mul]
      · have hne : i.val ≠ l.val := fun heq => hl (Fin.ext heq.symm)
        rw [if_neg (fun h => hne h.1), if_neg hl, field_zero_mul])] at h2
    rw [field_finSum_ite_eq] at h2
    exact h2
  let Abot : Fin (n - rB) → Fin nPrev → L := fun i j => A1 ⟨rB + i.val, by have := i.isLt; omega⟩ j
  rcases field_std_form F (n - rB) nPrev Abot with ⟨Ubot, Vbot, rA', hUbot, hVbot, hrA'_sub, hrA'_p, hDbot⟩
  let Ulift : Fin n → Fin n → L := fun i j =>
    if hi : i.val < rB then
      if i = j then F.one else F.zero
    else
      if hj : j.val < rB then F.zero
      else Ubot ⟨i.val - rB, by omega⟩ ⟨j.val - rB, by omega⟩
  have hUlift_mul_gen : ∀ (P Q : Fin (n - rB) → Fin (n - rB) → L),
      fieldMatMul F
        (fun (i j : Fin n) => if hi : i.val < rB then (if i = j then F.one else F.zero) else if hj : j.val < rB then F.zero else P ⟨i.val - rB, by omega⟩ ⟨j.val - rB, by omega⟩)
        (fun (i j : Fin n) => if hi : i.val < rB then (if i = j then F.one else F.zero) else if hj : j.val < rB then F.zero else Q ⟨i.val - rB, by omega⟩ ⟨j.val - rB, by omega⟩) =
      (fun (i j : Fin n) => if hi : i.val < rB then (if i = j then F.one else F.zero) else if hj : j.val < rB then F.zero else fieldMatMul F P Q ⟨i.val - rB, by omega⟩ ⟨j.val - rB, by omega⟩) := by
    intro P Q; funext i j; unfold fieldMatMul
    rw [field_finSum_split F rB hrBn]
    by_cases hi : i.val < rB
    · rw [dif_pos hi]
      rw [field_finSum_zero F (fun l : Fin (n - rB) =>
          F.mul (if hi' : i.val < rB then (if i = ⟨rB + l.val, by have := l.isLt; omega⟩ then F.one else F.zero)
                 else if hl : rB + l.val < rB then F.zero else P ⟨i.val - rB, by omega⟩ ⟨rB + l.val - rB, by have := l.isLt; omega⟩)
                (if hl : rB + l.val < rB then (if (⟨rB + l.val, by have := l.isLt; omega⟩ : Fin n) = j then F.one else F.zero)
                 else if hj : j.val < rB then F.zero else Q ⟨rB + l.val - rB, by have := l.isLt; omega⟩ ⟨j.val - rB, by omega⟩))
        (fun l => by
          rw [dif_pos hi, if_neg (fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega), field_zero_mul]),
        field_add_zero]
      let ir : Fin rB := ⟨i.val, hi⟩
      rw [finSum_congr F.zero F.add (g := fun l : Fin rB => if l = ir then (if i = j then F.one else F.zero) else F.zero) (fun l => by
        dsimp only; rw [dif_pos hi, dif_pos l.isLt]
        by_cases hl : l = ir
        · subst hl
          have heq : i = ⟨ir.val, Nat.lt_of_lt_of_le ir.isLt hrBn⟩ := Fin.ext rfl
          rw [if_pos heq, if_pos rfl, F.one_mul, ← heq]
        · have hne : i ≠ ⟨l.val, Nat.lt_of_lt_of_le l.isLt hrBn⟩ := fun h => hl (Fin.ext (congrArg Fin.val h).symm)
          rw [if_neg hne, if_neg hl, field_zero_mul])]
      exact field_finSum_ite_eq F ir _
    · rw [dif_neg hi]
      have h1 : finSum F.zero F.add (fun l : Fin rB =>
          F.mul (if hi' : i.val < rB then (if i = ⟨l.val, Nat.lt_of_lt_of_le l.isLt hrBn⟩ then F.one else F.zero)
                 else if hl : l.val < rB then F.zero else P ⟨i.val - rB, by omega⟩ ⟨l.val - rB, by omega⟩)
                (if hl : l.val < rB then (if (⟨l.val, Nat.lt_of_lt_of_le l.isLt hrBn⟩ : Fin n) = j then F.one else F.zero)
                 else if hj : j.val < rB then F.zero else Q ⟨l.val - rB, by omega⟩ ⟨j.val - rB, by omega⟩)) = F.zero := by
        apply field_finSum_zero; intro l; rw [dif_neg hi, dif_pos l.isLt, field_zero_mul]
      rw [h1, F.zero_add]
      by_cases hj : j.val < rB
      · rw [dif_pos hj]
        apply field_finSum_zero; intro l; dsimp only
        rw [dif_neg hi, dif_neg (Nat.not_lt.mpr (Nat.le_add_right rB l.val)),
            dif_neg (Nat.not_lt.mpr (Nat.le_add_right rB l.val)), dif_pos hj, field_mul_zero]
      · rw [dif_neg hj]
        exact finSum_congr F.zero F.add (fun l => by
          dsimp only
          rw [dif_neg hi, dif_neg (by omega), dif_neg (by omega), dif_neg hj]
          have hl : (⟨rB + l.val - rB, by have := l.isLt; omega⟩ : Fin (n - rB)) = l := Fin.ext (Nat.add_sub_cancel_left rB l.val)
          rw [hl])
  rcases hUbot with ⟨Uboti, hUb1, hUb2⟩
  let Ulifti : Fin n → Fin n → L := fun i j =>
    if hi : i.val < rB then (if i = j then F.one else F.zero)
    else if hj : j.val < rB then F.zero else Uboti ⟨i.val - rB, by omega⟩ ⟨j.val - rB, by omega⟩
  have hUlift_id : (fun (i j : Fin n) => if hi : i.val < rB then (if i = j then F.one else F.zero)
      else if hj : j.val < rB then F.zero else fieldMatId F (n - rB) ⟨i.val - rB, by omega⟩ ⟨j.val - rB, by omega⟩) = fieldMatId F n := by
    funext i j; unfold fieldMatId
    by_cases hi : i.val < rB
    · rw [dif_pos hi]
    · rw [dif_neg hi]
      by_cases hj : j.val < rB
      · rw [dif_pos hj, if_neg (fun h => by subst h; exact hi hj)]
      · rw [dif_neg hj]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_pos rfl]
        · have hne : (⟨i.val - rB, by omega⟩ : Fin (n - rB)) ≠ ⟨j.val - rB, by omega⟩ := fun h =>
            hij (Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
          rw [if_neg hne, if_neg hij]
  have hUlift1 : fieldMatMul F Ulift Ulifti = fieldMatId F n := by
    dsimp only [Ulift, Ulifti]; rw [hUlift_mul_gen, hUb1, hUlift_id]
  have hUlift2 : fieldMatMul F Ulifti Ulift = fieldMatId F n := by
    dsimp only [Ulift, Ulifti]; rw [hUlift_mul_gen, hUb2, hUlift_id]
  have hUlift_inv : IsFieldInvertible F Ulift := ⟨Ulifti, hUlift1, hUlift2⟩
  have hUliftA1Vbot : ∀ (i : Fin n) (j : Fin nPrev),
      fieldMatMul F (fieldMatMul F Ulift A1) Vbot i j =
      if i.val ≥ rB ∧ i.val - rB = j.val ∧ j.val < rA' then F.one else F.zero := by
    intro i j
    have hUA1 : ∀ (a : Fin n) (b : Fin nPrev),
        fieldMatMul F Ulift A1 a b =
        if ha : a.val < rB then F.zero else fieldMatMul F Ubot Abot ⟨a.val - rB, by omega⟩ b := by
      intro a b; unfold fieldMatMul Ulift
      rw [field_finSum_split F rB hrBn]
      by_cases ha : a.val < rB
      · rw [dif_pos ha]
        have h1 : finSum F.zero F.add (fun l : Fin rB =>
            F.mul (if ha' : a.val < rB then (if a = ⟨l.val, Nat.lt_of_lt_of_le l.isLt hrBn⟩ then F.one else F.zero)
                   else if hl : l.val < rB then F.zero else Ubot ⟨a.val - rB, by omega⟩ ⟨l.val - rB, by omega⟩)
                  (A1 ⟨l.val, Nat.lt_of_lt_of_le l.isLt hrBn⟩ b)) = F.zero := by
          apply field_finSum_zero; intro l; rw [hA1_top _ _ l.isLt, field_mul_zero]
        have h2 : finSum F.zero F.add (fun l : Fin (n - rB) =>
            F.mul (if ha' : a.val < rB then (if a = ⟨rB + l.val, by have := l.isLt; omega⟩ then F.one else F.zero)
                   else if hl : rB + l.val < rB then F.zero else Ubot ⟨a.val - rB, by omega⟩ ⟨rB + l.val - rB, by have := l.isLt; omega⟩)
                  (A1 ⟨rB + l.val, by have := l.isLt; omega⟩ b)) = F.zero := by
          apply field_finSum_zero; intro l
          rw [dif_pos ha, if_neg (fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega), field_zero_mul]
        rw [h1, h2, F.zero_add]
      · rw [dif_neg ha]
        have h1 : finSum F.zero F.add (fun l : Fin rB =>
            F.mul (if ha' : a.val < rB then (if a = ⟨l.val, Nat.lt_of_lt_of_le l.isLt hrBn⟩ then F.one else F.zero)
                   else if hl : l.val < rB then F.zero else Ubot ⟨a.val - rB, by omega⟩ ⟨l.val - rB, by omega⟩)
                  (A1 ⟨l.val, Nat.lt_of_lt_of_le l.isLt hrBn⟩ b)) = F.zero := by
          apply field_finSum_zero; intro l; rw [dif_neg ha, dif_pos l.isLt, field_zero_mul]
        rw [h1, F.zero_add]
        exact finSum_congr F.zero F.add (fun l => by
          dsimp only
          rw [dif_neg ha, dif_neg (Nat.not_lt.mpr (Nat.le_add_right rB l.val))]
          have hl : (⟨rB + l.val - rB, by have := l.isLt; omega⟩ : Fin (n - rB)) = l := Fin.ext (Nat.add_sub_cancel_left rB l.val)
          rw [hl])
    change finSum F.zero F.add (fun l => F.mul (fieldMatMul F Ulift A1 i l) (Vbot l j)) = _
    by_cases hi : i.val < rB
    · rw [field_finSum_zero F _ (fun l => by rw [hUA1, dif_pos hi, field_zero_mul]), if_neg (by omega)]
    · rw [finSum_congr F.zero F.add (fun l => by rw [hUA1, dif_neg hi])]
      change fieldMatMul F (fieldMatMul F Ubot Abot) Vbot ⟨i.val - rB, by omega⟩ j = _
      rw [hDbot]; unfold fieldStdDiag
      by_cases hcond : i.val - rB = j.val ∧ i.val - rB < rA'
      · rw [if_pos hcond, if_pos (by omega)]
      · rw [if_neg hcond, if_neg (by omega)]
  -- Show rA' = rA by permuting rows rB..rB+rA'-1 to 0..rA'-1
  have hrA_eq : rA' = rA := by
    let P : Fin n → Fin n → L := fun i j =>
      if (if i.val < rA' then i.val + rB else if i.val < rA' + rB then i.val - rA' else i.val) = j.val
      then F.one else F.zero
    let Pi : Fin n → Fin n → L := fun i j =>
      if (if i.val < rB then i.val + rA' else if i.val < rA' + rB then i.val - rB else i.val) = j.val
      then F.one else F.zero
    have hP_inv : IsFieldInvertible F P := by
      refine ⟨Pi, ?_, ?_⟩
      · funext i j; unfold fieldMatMul P Pi fieldMatId
        let tgt : Fin n := ⟨if i.val < rA' then i.val + rB else if i.val < rA' + rB then i.val - rA' else i.val, by split; omega; split <;> omega⟩
        rw [finSum_congr F.zero F.add (g := fun l => if l = tgt then (if i = j then F.one else F.zero) else F.zero) (fun l => by
          by_cases hl : l = tgt
          · subst hl
            have hcond1 : (if i.val < rA' then i.val + rB else if i.val < rA' + rB then i.val - rA' else i.val) = tgt.val := rfl
            have hcond2 : (if tgt.val < rB then tgt.val + rA' else if tgt.val < rA' + rB then tgt.val - rB else tgt.val) = i.val := by
              by_cases h1 : i.val < rA'
              · have ht : tgt.val = i.val + rB := by dsimp only [tgt]; rw [if_pos h1]
                rw [if_neg (by omega), if_pos (by omega)]; omega
              · by_cases h2 : i.val < rA' + rB
                · have ht : tgt.val = i.val - rA' := by dsimp only [tgt]; rw [if_neg h1, if_pos h2]
                  rw [if_pos (by omega)]; omega
                · have ht : tgt.val = i.val := by dsimp only [tgt]; rw [if_neg h1, if_neg h2]
                  rw [if_neg (by omega), if_neg (by omega)]; exact ht
            rw [if_pos hcond1, if_pos rfl, F.one_mul, hcond2]
            by_cases hij : i = j
            · subst hij; rw [if_pos rfl, if_pos rfl]
            · rw [if_neg (fun h => hij (Fin.ext h)), if_neg hij]
          · have hne : (if i.val < rA' then i.val + rB else if i.val < rA' + rB then i.val - rA' else i.val) ≠ l.val :=
              fun h => hl (Fin.ext h.symm)
            rw [if_neg hne, if_neg hl, field_zero_mul])]
        exact field_finSum_ite_eq F tgt _
      · funext i j; unfold fieldMatMul P Pi fieldMatId
        let tgt : Fin n := ⟨if i.val < rB then i.val + rA' else if i.val < rA' + rB then i.val - rB else i.val, by split; omega; split <;> omega⟩
        rw [finSum_congr F.zero F.add (g := fun l => if l = tgt then (if i = j then F.one else F.zero) else F.zero) (fun l => by
          by_cases hl : l = tgt
          · subst hl
            have hcond1 : (if i.val < rB then i.val + rA' else if i.val < rA' + rB then i.val - rB else i.val) = tgt.val := rfl
            have hcond2 : (if tgt.val < rA' then tgt.val + rB else if tgt.val < rA' + rB then tgt.val - rA' else tgt.val) = i.val := by
              by_cases h1 : i.val < rB
              · have ht : tgt.val = i.val + rA' := by dsimp only [tgt]; rw [if_pos h1]
                rw [if_neg (by omega), if_pos (by omega)]; omega
              · by_cases h2 : i.val < rA' + rB
                · have ht : tgt.val = i.val - rB := by dsimp only [tgt]; rw [if_neg h1, if_pos h2]
                  rw [if_pos (by omega)]; omega
                · have ht : tgt.val = i.val := by dsimp only [tgt]; rw [if_neg h1, if_neg h2]
                  rw [if_neg (by omega), if_neg (by omega)]; exact ht
            rw [if_pos hcond1, if_pos rfl, F.one_mul, hcond2]
            by_cases hij : i = j
            · subst hij; rw [if_pos rfl, if_pos rfl]
            · rw [if_neg (fun h => hij (Fin.ext h)), if_neg hij]
          · have hne : (if i.val < rB then i.val + rA' else if i.val < rA' + rB then i.val - rB else i.val) ≠ l.val :=
              fun h => hl (Fin.ext h.symm)
            rw [if_neg hne, if_neg hl, field_zero_mul])]
        exact field_finSum_ite_eq F tgt _
    have hPA : fieldMatMul F (fieldMatMul F (fieldMatMul F P (fieldMatMul F Ulift VBi)) A) Vbot = fieldStdDiag F n nPrev rA' := by
      have hass : fieldMatMul F (fieldMatMul F (fieldMatMul F P (fieldMatMul F Ulift VBi)) A) Vbot =
          fieldMatMul F P (fieldMatMul F (fieldMatMul F Ulift A1) Vbot) := by
        dsimp only [A1]
        rw [fieldMatMul_assoc F P (fieldMatMul F Ulift VBi) A, fieldMatMul_assoc F Ulift VBi A,
            fieldMatMul_assoc F P _ Vbot]
      rw [hass]; funext i j; unfold fieldMatMul P fieldStdDiag
      let tgt : Fin n := ⟨if i.val < rA' then i.val + rB else if i.val < rA' + rB then i.val - rA' else i.val, by split; omega; split <;> omega⟩
      rw [finSum_congr F.zero F.add (g := fun l => if l = tgt then fieldMatMul F (fieldMatMul F Ulift A1) Vbot tgt j else F.zero) (fun l => by
        by_cases hl : l = tgt
        · subst hl; rw [if_pos rfl, if_pos rfl, F.one_mul]; rfl
        · have hne : (if i.val < rA' then i.val + rB else if i.val < rA' + rB then i.val - rA' else i.val) ≠ l.val :=
            fun h => hl (Fin.ext h.symm)
          rw [if_neg hne, if_neg hl, field_zero_mul])]
      rw [field_finSum_ite_eq, hUliftA1Vbot]
      by_cases h1 : i.val = j.val ∧ i.val < rA'
      · have htgt : tgt.val = i.val + rB := by dsimp only [tgt]; rw [if_pos h1.2]
        rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1]
        have hnot : ¬ (tgt.val ≥ rB ∧ tgt.val - rB = j.val ∧ j.val < rA') := by
          dsimp only [tgt]
          by_cases hlt1 : i.val < rA'
          · rw [if_pos hlt1]; omega
          · rw [if_neg hlt1]
            by_cases hlt2 : i.val < rA' + rB
            · rw [if_pos hlt2]; omega
            · rw [if_neg hlt2]; omega
        rw [if_neg hnot]
    exact field_rank_unique F
      (isFieldInvertible_mul F hP_inv (isFieldInvertible_mul F hUlift_inv (isFieldInvertible_symm F hVB1 hVB2)))
      hVbot (by omega) hrA'_p hPA hUA hVA hrAn hrAp hDA
  subst hrA_eq
  refine ⟨by omega, ?_⟩
  -- Construct explicit basis of ker(B) / im(A) using W = VB * Ulifti
  let W : Fin n → Fin n → L := fieldMatMul F VB Ulifti
  let Wi : Fin n → Fin n → L := fieldMatMul F Ulift VBi
  have hWWi : fieldMatMul F W Wi = fieldMatId F n := by
    dsimp only [W, Wi]
    rw [fieldMatMul_assoc, ← fieldMatMul_assoc F Ulifti Ulift VBi, hUlift2, fieldMatMul_id_left, hVB1]
  have hWiW : fieldMatMul F Wi W = fieldMatId F n := by
    dsimp only [W, Wi]
    rw [fieldMatMul_assoc, ← fieldMatMul_assoc F VBi VB Ulifti, hVB2, fieldMatMul_id_left, hUlift1]
  have hBW : fieldMatMul F (fieldMatMul F UB B) W = fieldStdDiag F nNext n rB := by
    dsimp only [W]
    rw [← fieldMatMul_assoc, hDB]
    funext i j; unfold fieldMatMul fieldStdDiag Ulifti
    by_cases hi : i.val < rB
    · let ir : Fin n := ⟨i.val, Nat.lt_of_lt_of_le hi hrBn⟩
      rw [finSum_congr F.zero F.add (g := fun l => if l = ir then (if ir = j then F.one else F.zero) else F.zero) (fun l => by
        by_cases hl : l = ir
        · subst hl; rw [if_pos ⟨rfl, hi⟩, if_pos rfl, F.one_mul, dif_pos hi]
        · have hne : i.val ≠ l.val := fun h => hl (Fin.ext h.symm)
          rw [if_neg (fun h => hne h.1), if_neg hl, field_zero_mul])]
      rw [field_finSum_ite_eq]
      by_cases hij : ir = j
      · subst hij; rw [if_pos rfl, if_pos ⟨rfl, hi⟩]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rw [if_neg hij, if_neg (fun h => hne h.1)]
    · rw [if_neg (fun h => hi h.2)]
      apply field_finSum_zero; intro l; rw [if_neg (fun h => hi h.2), field_zero_mul]
  let d := n - rA' - rB
  let v : Fin d → Fin n → L := fun k idx => W idx ⟨rB + rA' + k.val, by have := k.isLt; omega⟩
  have hW_col : ∀ (k : Fin n),
      (fun idx => W idx k) = fieldMatVec F W (fun j => if j = k then F.one else F.zero) := by
    intro k; funext idx; unfold fieldMatVec
    rw [finSum_congr F.zero F.add (g := fun j => if j = k then W idx k else F.zero) (fun j => by
      dsimp only
      by_cases hj : j = k
      · subst hj; rw [if_pos rfl, if_pos rfl, field_mul_one]
      · rw [if_neg hj, if_neg hj, field_mul_zero])]
    exact (field_finSum_ite_eq F k (W idx k)).symm
  refine ⟨v, ?_, ?_, ?_⟩
  · -- Each v k is in ker B
    intro k
    have h1 : fieldMatVec F (fieldMatMul F UB B) (v k) = fun _ => F.zero := by
      change fieldMatVec F (fieldMatMul F UB B) (fun idx => W idx ⟨rB + rA' + k.val, by have := k.isLt; omega⟩) = _
      rw [hW_col, ← fieldMatVec_mul, hBW]
      funext i; unfold fieldMatVec fieldStdDiag
      apply field_finSum_zero; intro j; dsimp only
      by_cases hj : j = ⟨rB + rA' + k.val, by have := k.isLt; omega⟩
      · subst hj; rw [if_neg (by dsimp only; omega), field_zero_mul]
      · rw [if_neg hj, field_mul_zero]
    have h2 := congrArg (fieldMatVec F UBi) h1
    rw [← fieldMatVec_mul, ← fieldMatMul_assoc, hUB2, fieldMatMul_id_left, fieldMatVec_zero] at h2
    exact h2
  · -- Linear independence mod im A
    intro c ⟨u, hu⟩ k
    let e_v : Fin n → L := fun j =>
      if h : rB + rA' ≤ j.val ∧ j.val < n then c ⟨j.val - (rB + rA'), by omega⟩ else F.zero
    have hsum_eq : (fun idx => finSum F.zero F.add (fun j => F.mul (c j) (v j idx))) = fieldMatVec F W e_v := by
      funext idx; unfold fieldMatVec v e_v
      have hsum_le : rB + rA' ≤ n := by omega
      rw [field_finSum_split F (rB + rA') hsum_le]
      have h1 : finSum F.zero F.add (fun j : Fin (rB + rA') =>
          F.mul (W idx ⟨j.val, Nat.lt_of_lt_of_le j.isLt hsum_le⟩) (if h : rB + rA' ≤ j.val ∧ j.val < n then c ⟨j.val - (rB + rA'), by omega⟩ else F.zero)) = F.zero := by
        apply field_finSum_zero; intro j; rw [dif_neg (by omega), field_mul_zero]
      rw [h1, F.zero_add]
      rw [field_finSum_cast F (show d = n - (rB + rA') by dsimp only [d]; rw [Nat.sub_sub, Nat.add_comm])]
      exact finSum_congr F.zero F.add (fun j => by
        dsimp only
        rw [dif_pos (by have := j.isLt; omega), F.mul_comm]
        have hj : (⟨rB + rA' + j.val - (rB + rA'), by have := j.isLt; omega⟩ : Fin d) = ⟨j.val, by have := j.isLt; dsimp only [d]; omega⟩ :=
          Fin.ext (Nat.add_sub_cancel_left (rB + rA') j.val)
        rw [hj])
    rw [hsum_eq] at hu
    have hWi_eq := congrArg (fieldMatVec F Wi) hu
    rw [← fieldMatVec_mul, hWiW, fieldMatVec_id] at hWi_eq
    rcases hVbot with ⟨Vboti, hVb1', hVb2'⟩
    have hWiAu : fieldMatVec F Wi (fieldMatVec F A u) =
        fieldMatVec F (fieldMatMul F (fieldMatMul F Ulift A1) Vbot) (fieldMatVec F Vboti u) := by
      dsimp only [Wi, A1]
      rw [← fieldMatVec_mul F (fieldMatMul F Ulift VBi) A u,
          ← fieldMatVec_mul F (fieldMatMul F (fieldMatMul F Ulift (fieldMatMul F VBi A)) Vbot) Vboti u,
          fieldMatMul_assoc F (fieldMatMul F Ulift (fieldMatMul F VBi A)) Vbot Vboti,
          hVb1', fieldMatMul_id_right, fieldMatMul_assoc]
    rw [hWiAu] at hWi_eq
    have hk := congrFun hWi_eq ⟨rB + rA' + k.val, by have := k.isLt; omega⟩
    dsimp only [e_v] at hk
    rw [dif_pos (by have := k.isLt; omega)] at hk
    have hkeq : (⟨rB + rA' + k.val - (rB + rA'), by have := k.isLt; omega⟩ : Fin d) = k :=
      Fin.ext (Nat.add_sub_cancel_left (rB + rA') k.val)
    rw [hkeq] at hk
    rw [hk]; unfold fieldMatVec
    apply field_finSum_zero; intro j
    rw [hUliftA1Vbot, if_neg (by dsimp only; omega), field_zero_mul]
  · -- Spanning ker B mod im A
    intro x hx
    let y : Fin n → L := fieldMatVec F Wi x
    have hxWy : x = fieldMatVec F W y := by
      dsimp only [y]; rw [← fieldMatVec_mul, hWWi, fieldMatVec_id]
    have hy_top : ∀ j : Fin n, j.val < rB → y j = F.zero := by
      intro j hj
      have h1 : fieldMatVec F (fieldStdDiag F nNext n rB) y = fun _ => F.zero := by
        rw [← hBW, fieldMatVec_mul F (fieldMatMul F UB B) W y, ← hxWy, fieldMatVec_mul F UB B x, hx, fieldMatVec_zero]
      have h2 := congrFun h1 ⟨j.val, Nat.lt_of_lt_of_le hj hrBnx⟩
      unfold fieldMatVec fieldStdDiag at h2
      rw [finSum_congr F.zero F.add (g := fun l => if l = j then y j else F.zero) (fun l => by
        by_cases hl : l = j
        · subst hl; rw [if_pos ⟨rfl, hj⟩, if_pos rfl, F.one_mul]
        · have hne : j.val ≠ l.val := fun h => hl (Fin.ext h.symm)
          rw [if_neg (fun h => hne h.1), if_neg hl, field_zero_mul])] at h2
      rw [field_finSum_ite_eq] at h2
      exact h2
    let c : Fin d → L := fun k => y ⟨rB + rA' + k.val, by have := k.isLt; omega⟩
    let w : Fin nPrev → L := fun j => if h : j.val < rA' then y ⟨rB + j.val, by omega⟩ else F.zero
    let u : Fin nPrev → L := fieldMatVec F Vbot w
    refine ⟨c, u, ?_⟩
    have hWiAu : fieldMatVec F Wi (fieldMatVec F A u) =
        fun j => if h : rB ≤ j.val ∧ j.val < rB + rA' then y j else F.zero := by
      have h1 : fieldMatVec F Wi (fieldMatVec F A u) =
          fieldMatVec F (fieldMatMul F (fieldMatMul F Ulift A1) Vbot) w := by
        dsimp only [Wi, A1, u]
        rw [← fieldMatVec_mul F A Vbot w, ← fieldMatVec_mul F (fieldMatMul F Ulift VBi) (fieldMatMul F A Vbot) w,
            ← fieldMatMul_assoc F (fieldMatMul F Ulift VBi) A Vbot, fieldMatMul_assoc F Ulift VBi A]
      rw [h1]; funext j; unfold fieldMatVec
      by_cases hj : rB ≤ j.val ∧ j.val < rB + rA'
      · rw [dif_pos hj]
        let jp : Fin nPrev := ⟨j.val - rB, by omega⟩
        rw [finSum_congr F.zero F.add (g := fun l => if l = jp then y j else F.zero) (fun l => by
          rw [hUliftA1Vbot]
          by_cases hl : l = jp
          · subst hl
            rw [if_pos (by dsimp only [jp]; omega), if_pos rfl, F.one_mul]
            dsimp only [w, jp]; rw [dif_pos (by omega)]
            congr 1; exact Fin.ext (by dsimp only; omega)
          · have hne : j.val - rB ≠ l.val := fun h => hl (Fin.ext h.symm)
            rw [if_neg (by omega), if_neg hl, field_zero_mul])]
        exact field_finSum_ite_eq F jp (y j)
      · rw [dif_neg hj]
        apply field_finSum_zero; intro l
        rw [hUliftA1Vbot, if_neg (by omega), field_zero_mul]
    have hAu_eq : fieldMatVec F A u = fieldMatVec F W (fun j => if h : rB ≤ j.val ∧ j.val < rB + rA' then y j else F.zero) := by
      rw [← hWiAu, ← fieldMatVec_mul F W Wi (fieldMatVec F A u), hWWi, fieldMatVec_id]
    have hcv_eq : (fun idx => finSum F.zero F.add (fun k => F.mul (c k) (v k idx))) =
        fieldMatVec F W (fun j => if h : rB + rA' ≤ j.val ∧ j.val < n then y j else F.zero) := by
      funext idx; unfold fieldMatVec c v
      have hsum_le : rB + rA' ≤ n := by omega
      rw [field_finSum_split F (rB + rA') hsum_le]
      have h1 : finSum F.zero F.add (fun j : Fin (rB + rA') =>
          F.mul (W idx ⟨j.val, Nat.lt_of_lt_of_le j.isLt hsum_le⟩) (if h : rB + rA' ≤ j.val ∧ j.val < n then y ⟨j.val, by omega⟩ else F.zero)) = F.zero := by
        apply field_finSum_zero; intro j; rw [dif_neg (by omega), field_mul_zero]
      rw [h1, F.zero_add]
      rw [field_finSum_cast F (show d = n - (rB + rA') by dsimp only [d]; rw [Nat.sub_sub, Nat.add_comm])]
      exact finSum_congr F.zero F.add (fun k => by
        dsimp only
        rw [dif_pos (by have := k.isLt; omega), F.mul_comm])
    have hy_split : y = fun j =>
        F.add (if h : rB + rA' ≤ j.val ∧ j.val < n then y j else F.zero)
              (if h : rB ≤ j.val ∧ j.val < rB + rA' then y j else F.zero) := by
      funext j
      by_cases h1 : j.val < rB
      · rw [dif_neg (by omega), dif_neg (by omega), F.zero_add, hy_top j h1]
      · by_cases h2 : j.val < rB + rA'
        · rw [dif_neg (by omega), dif_pos (by omega), F.zero_add]
        · rw [dif_pos (by have := j.isLt; omega), dif_neg (by omega), field_add_zero]
    funext idx
    rw [congrFun hcv_eq idx, congrFun hAu_eq idx]
    have hsum := congrFun (fieldMatVec_add F W
      (fun j => if h : rB + rA' ≤ j.val ∧ j.val < n then y j else F.zero)
      (fun j => if h : rB ≤ j.val ∧ j.val < rB + rA' then y j else F.zero)) idx
    rw [← hsum, ← hy_split, ← hxWy]

/-! ### Ring Homomorphisms, SNF Rank Counting, Torsion-Freeness & Part 2b -/

private theorem map_finSum {R L : Type} (D : DVRData R) (F : FieldData L) (f : R → L)
    (hf0 : f D.zero = F.zero) (hfadd : ∀ a b, f (D.add a b) = F.add (f a) (f b))
    {n : Nat} (g : Fin n → R) :
    f (finSum D.zero D.add g) = finSum F.zero F.add (fun i => f (g i)) := by
  unfold finSum
  have haux : ∀ (k : Nat) (hk : k ≤ n),
      f (finSumAux D.zero D.add k n hk g) = finSumAux F.zero F.add k n hk (fun i => f (g i)) := by
    intro k hk
    induction k with
    | zero => exact hf0
    | succ k ih => dsimp only [finSumAux]; rw [hfadd, ih (Nat.le_of_succ_le hk)]
  exact haux n (Nat.le_refl n)

private theorem mapMat_mul {R L : Type} (D : DVRData R) (F : FieldData L) (f : R → L)
    (hf0 : f D.zero = F.zero) (hfadd : ∀ a b, f (D.add a b) = F.add (f a) (f b))
    (hfmul : ∀ a b, f (D.mul a b) = F.mul (f a) (f b))
    {m k n : Nat} (A : Fin m → Fin k → R) (B : Fin k → Fin n → R) :
    mapMat f (dvrMatMul D A B) = fieldMatMul F (mapMat f A) (mapMat f B) := by
  funext i j; unfold mapMat dvrMatMul fieldMatMul
  rw [map_finSum D F f hf0 hfadd]
  exact finSum_congr F.zero F.add (fun l => hfmul (A i l) (B l j))

private theorem mapMat_id {R L : Type} (D : DVRData R) (F : FieldData L) (f : R → L)
    (hf0 : f D.zero = F.zero) (hf1 : f D.one = F.one) (n : Nat) :
    mapMat f (dvrMatId D n) = fieldMatId F n := by
  funext i j; unfold mapMat dvrMatId fieldMatId
  by_cases h : i = j
  · rw [if_pos h, if_pos h, hf1]
  · rw [if_neg h, if_neg h, hf0]

private theorem mapMat_inv {R L : Type} (D : DVRData R) (F : FieldData L) (f : R → L)
    (hf0 : f D.zero = F.zero) (hf1 : f D.one = F.one)
    (hfadd : ∀ a b, f (D.add a b) = F.add (f a) (f b))
    (hfmul : ∀ a b, f (D.mul a b) = F.mul (f a) (f b))
    {n : Nat} {U : Fin n → Fin n → R} (hU : IsDVRInvertible D U) :
    IsFieldInvertible F (mapMat f U) := by
  rcases hU with ⟨Ui, h1, h2⟩
  refine ⟨mapMat f Ui, ?_, ?_⟩
  · rw [← mapMat_mul D F f hf0 hfadd hfmul, h1, mapMat_id D F f hf0 hf1]
  · rw [← mapMat_mul D F f hf0 hfadd hfmul, h2, mapMat_id D F f hf0 hf1]

private def countNatPred : ∀ {r : Nat}, (Fin r → Bool) → Nat
  | 0, _ => 0
  | _ + 1, p => (if p ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) +
                countNatPred (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private theorem countNatPred_le {r : Nat} (p : Fin r → Bool) : countNatPred p ≤ r := by
  induction r with
  | zero => exact Nat.le_refl 0
  | succ r ih =>
    unfold countNatPred
    have h1 := ih (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    cases h0 : p ⟨0, Nat.zero_lt_succ r⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]; omega

private theorem countNatPred_add_not {r : Nat} (p : Fin r → Bool) :
    countNatPred p + countNatPred (fun i => !(p i)) = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    unfold countNatPred
    have h1 := ih (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    dsimp only
    by_cases h0 : p ⟨0, Nat.zero_lt_succ r⟩ = true
    · simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; omega
    · have h0f : p ⟨0, Nat.zero_lt_succ r⟩ = false := by
        cases hb : p ⟨0, Nat.zero_lt_succ r⟩
        · rfl
        · exact False.elim (h0 hb)
      simp only [h0f, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; omega

private theorem countNatPred_eq_zero_iff {r : Nat} (p : Fin r → Bool) :
    countNatPred p = 0 ↔ ∀ i : Fin r, p i = false := by
  induction r with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | succ r ih =>
    unfold countNatPred
    constructor
    · intro h i
      cases h0 : p ⟨0, Nat.zero_lt_succ r⟩
      · by_cases hi : i.val = 0
        · have heq : i = ⟨0, Nat.zero_lt_succ r⟩ := Fin.ext hi
          rw [heq]; exact h0
        · rw [h0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          have htail := (ih (fun j => p ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)).mp (by omega) ⟨i.val - 1, by omega⟩
          have heq : (⟨(i.val - 1) + 1, Nat.succ_lt_succ (by omega)⟩ : Fin (r + 1)) = i := Fin.ext (by dsimp only; omega)
          rw [heq] at htail; exact htail
      · rw [h0] at h; simp only [↓reduceIte] at h; omega
    · intro hall
      have h0 := hall ⟨0, Nat.zero_lt_succ r⟩
      rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte]
      have htail := (ih _).mpr (fun i => hall ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      omega

private def boolDiagMat {L : Type} (F : FieldData L) (m n r : Nat) (p : Fin r → Bool) :
    Fin m → Fin n → L :=
  fun i j => if h : i.val = j.val ∧ i.val < r then (if p ⟨i.val, h.2⟩ then F.one else F.zero) else F.zero

private theorem boolDiagMat_std_form {L : Type} (F : FieldData L) :
    ∀ (r m n : Nat), r ≤ m → r ≤ n → ∀ (p : Fin r → Bool),
      ∃ (U : Fin m → Fin m → L) (V : Fin n → Fin n → L),
        IsFieldInvertible F U ∧ IsFieldInvertible F V ∧
        fieldMatMul F (fieldMatMul F U (boolDiagMat F m n r p)) V =
          fieldStdDiag F m n (countNatPred p) := by
  intro r
  induction r with
  | zero =>
    intro m n _ _ p
    refine ⟨fieldMatId F m, fieldMatId F n, isFieldInvertible_id F m, isFieldInvertible_id F n, ?_⟩
    funext i j
    rw [fieldMatMul_id_left, fieldMatMul_id_right]
    unfold boolDiagMat fieldStdDiag countNatPred
    rw [dif_neg (by omega), if_neg (by omega)]
  | succ r ih =>
    intro m n hrm hrn p
    cases m with
    | zero => omega
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        let p' : Fin r → Bool := fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        rcases ih m n (by omega) (by omega) p' with ⟨Us, Vs, hUs, hVs, hsub⟩
        let U1 := fieldLiftMat F Us
        let V1 := fieldLiftMat F Vs
        have hU1 : IsFieldInvertible F U1 := fieldLiftMat_inv F hUs
        have hV1 : IsFieldInvertible F V1 := fieldLiftMat_inv F hVs
        let c := countNatPred p'
        have hc_le_r : c ≤ r := countNatPred_le p'
        have hM1 : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)),
            fieldMatMul F (fieldMatMul F U1 (boolDiagMat F (m + 1) (n + 1) (r + 1) p)) V1 i j =
            if i.val = 0 ∧ j.val = 0 then (if p ⟨0, Nat.zero_lt_succ r⟩ then F.one else F.zero)
            else if i.val = j.val ∧ 1 ≤ i.val ∧ i.val < c + 1 then F.one else F.zero := by
          have hU1B : ∀ (a : Fin (m + 1)) (b : Fin (n + 1)),
              fieldMatMul F U1 (boolDiagMat F (m + 1) (n + 1) (r + 1) p) a b =
              if ha : a.val = 0 then (if b.val = 0 then (if p ⟨0, Nat.zero_lt_succ r⟩ then F.one else F.zero) else F.zero)
              else if hb : b.val = 0 then F.zero
              else fieldMatMul F Us (boolDiagMat F m n r p') ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩ := by
            intro a b; unfold fieldMatMul U1 fieldLiftMat
            rw [field_finSum_succ_first]; dsimp only
            by_cases ha : a.val = 0
            · rw [dif_pos ha, dif_pos ha, if_pos rfl, F.one_mul]
              rw [field_finSum_zero F _ (fun l => by rw [dif_pos ha, if_neg (Nat.succ_ne_zero l.val), field_zero_mul]), field_add_zero]
              unfold boolDiagMat
              by_cases hb : b.val = 0
              · rw [if_pos hb, dif_pos ⟨by dsimp only; omega, Nat.zero_lt_succ r⟩]
              · rw [if_neg hb, dif_neg (by dsimp only; omega)]
            · rw [dif_neg ha, dif_neg ha, dif_pos rfl, field_zero_mul, F.zero_add]
              by_cases hb : b.val = 0
              · rw [dif_pos hb]
                apply field_finSum_zero; intro l
                unfold boolDiagMat
                rw [dif_neg (show ¬ ((⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩ : Fin (m + 1)).val = b.val ∧ (⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩ : Fin (m + 1)).val < r + 1) by dsimp only; omega), field_mul_zero]
              · rw [dif_neg hb]
                exact finSum_congr F.zero F.add (fun l => by
                  rw [dif_neg ha, dif_neg (Nat.succ_ne_zero l.val)]
                  have hl : (⟨l.val + 1 - 1, by have := l.isLt; omega⟩ : Fin m) = l := Fin.ext (Nat.add_sub_cancel l.val 1)
                  rw [hl]; congr 1
                  unfold boolDiagMat p'
                  by_cases hcond : l.val = b.val - 1 ∧ l.val < r
                  · rw [dif_pos (by dsimp only; omega), dif_pos hcond]
                  · rw [dif_neg (by dsimp only; omega), dif_neg hcond])
          intro i j
          change finSum F.zero F.add (fun l => F.mul (fieldMatMul F U1 (boolDiagMat F (m + 1) (n + 1) (r + 1) p) i l) (fieldLiftMat F Vs l j)) = _
          rw [field_finSum_succ_first]; dsimp only [fieldLiftMat]
          by_cases hi : i.val = 0
          · by_cases hj : j.val = 0
            · rw [dif_pos rfl, if_pos hj, field_mul_one, hU1B, dif_pos hi, if_pos rfl]
              rw [field_finSum_zero F _ (fun l => by rw [dif_neg (Nat.succ_ne_zero l.val), dif_pos hj, field_mul_zero]),
                  field_add_zero]
              rw [if_pos (And.intro hi hj)]
            · rw [dif_pos rfl, if_neg hj, field_mul_zero, F.zero_add]
              rw [field_finSum_zero F _ (fun l => by rw [hU1B, dif_pos hi, if_neg (Nat.succ_ne_zero l.val), field_zero_mul]),
                  if_neg (by omega), if_neg (by omega)]
          · by_cases hj : j.val = 0
            · rw [dif_pos rfl, if_pos hj, field_mul_one, hU1B, dif_neg hi, dif_pos rfl]
              rw [field_finSum_zero F _ (fun l => by rw [dif_neg (Nat.succ_ne_zero l.val), dif_pos hj, field_mul_zero]),
                  F.zero_add, if_neg (by omega), if_neg (by omega)]
            · rw [dif_pos rfl, if_neg hj, field_mul_zero, F.zero_add]
              rw [finSum_congr F.zero F.add
                (g := fun l : Fin n => F.mul (fieldMatMul F Us (boolDiagMat F m n r p') ⟨i.val - 1, by omega⟩ l) (Vs l ⟨j.val - 1, by omega⟩))
                (fun l => by
                  rw [hU1B, dif_neg hi, dif_neg (Nat.succ_ne_zero l.val),
                      dif_neg (Nat.succ_ne_zero l.val), dif_neg hj]
                  have hl : (⟨l.val + 1 - 1, by have := l.isLt; omega⟩ : Fin n) = l := Fin.ext (Nat.add_sub_cancel l.val 1)
                  rw [hl])]
              change fieldMatMul F (fieldMatMul F Us (boolDiagMat F m n r p')) Vs ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ = _
              rw [hsub]; unfold fieldStdDiag
              have hnot0 : ¬ (i.val = 0 ∧ j.val = 0) := by omega
              rw [if_neg hnot0]
              by_cases hcond : i.val = j.val ∧ 1 ≤ i.val ∧ i.val < c + 1
              · rw [if_pos (show i.val - 1 = j.val - 1 ∧ i.val - 1 < countNatPred p' by dsimp only [c] at hcond; omega), if_pos hcond]
              · rw [if_neg (show ¬ (i.val - 1 = j.val - 1 ∧ i.val - 1 < countNatPred p') by dsimp only [c] at hcond; omega), if_neg hcond]
        cases hp0 : p ⟨0, Nat.zero_lt_succ r⟩
        · -- p 0 = false: swap row 0 with row c and col 0 with col c
          have hcnt : countNatPred p = c := by
            unfold countNatPred; rw [hp0]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rfl
          rw [hcnt]
          let ic : Fin (m + 1) := ⟨c, by omega⟩
          let jc : Fin (n + 1) := ⟨c, by omega⟩
          let i0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
          let j0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
          refine ⟨fieldMatMul F (fieldSwapMat F i0 ic) U1, fieldMatMul F V1 (fieldSwapMat F j0 jc),
            isFieldInvertible_mul F (fieldSwapMat_inv F i0 ic) hU1,
            isFieldInvertible_mul F hV1 (fieldSwapMat_inv F j0 jc), ?_⟩
          funext i j
          rw [fieldMatMul_assoc F (fieldSwapMat F i0 ic) U1,
              ← fieldMatMul_assoc F (fieldMatMul F (fieldSwapMat F i0 ic) _) V1 (fieldSwapMat F j0 jc),
              fieldSwapMat_mul_right,
              fieldMatMul_assoc F (fieldSwapMat F i0 ic) (fieldMatMul F U1 _) V1,
              fieldSwapMat_mul_left, hM1, hp0]
          simp only [Bool.false_eq_true, ↓reduceIte]; unfold fieldStdDiag swapIdx
          by_cases hc0 : c = 0
          · have h1 : ∀ a b : Nat, ¬ (a = b ∧ 1 ≤ a ∧ a < c + 1) := by intro a b; omega
            have h2 : ¬ (i.val = j.val ∧ i.val < c) := by omega
            rw [if_neg h2]
            by_cases hcond0 : (if i = i0 then ic else if i = ic then i0 else i).val = 0 ∧
                (if j = j0 then jc else if j = jc then j0 else j).val = 0
            · rw [if_pos hcond0]
            · rw [if_neg hcond0, if_neg (h1 _ _)]
          · by_cases hi0 : i = i0
            · subst hi0; rw [if_pos rfl]
              by_cases hj0 : j = j0
              · subst hj0; rw [if_pos rfl, if_neg (by dsimp only [ic]; omega), if_pos (by dsimp only [ic, jc]; omega), if_pos (by dsimp only [i0, j0]; omega)]
              · by_cases hjc : j = jc
                · subst hjc; rw [if_neg hj0, if_pos rfl, if_neg (by dsimp only [ic]; omega), if_neg (by dsimp only [ic, j0]; omega), if_neg (by dsimp only [i0, jc]; omega)]
                · rw [if_neg hj0, if_neg hjc, if_neg (by dsimp only [ic]; omega),
                      if_neg (by intro h; exact hjc (Fin.ext h.1.symm)),
                      if_neg (by intro h; exact hj0 (Fin.ext h.1.symm))]
            · by_cases hic : i = ic
              · subst hic; rw [if_neg hi0, if_pos rfl]
                by_cases hj0 : j = j0
                · subst hj0; rw [if_pos rfl, if_neg (by dsimp only [i0, jc]; omega), if_neg (by dsimp only [i0]; omega), if_neg (by dsimp only [ic, j0]; omega)]
                · by_cases hjc : j = jc
                  · subst hjc; rw [if_neg hj0, if_pos rfl, if_pos ⟨rfl, rfl⟩, if_neg (by dsimp only [ic]; omega)]
                  · rw [if_neg hj0, if_neg hjc, if_neg (by intro h; exact hj0 (Fin.ext h.2)), if_neg (by dsimp only [i0]; omega), if_neg (by dsimp only [ic]; omega)]
              · rw [if_neg hi0, if_neg hic]
                by_cases hj0 : j = j0
                · subst hj0; rw [if_pos rfl, if_neg (by intro h; exact hi0 (Fin.ext h.1)),
                      if_neg (by intro h; exact hic (Fin.ext h.1)), if_neg (by intro h; exact hi0 (Fin.ext h.1))]
                · by_cases hjc : j = jc
                  · subst hjc; rw [if_neg hj0, if_pos rfl, if_neg (by intro h; exact hi0 (Fin.ext h.1)),
                        if_neg (by intro h; exact hi0 (Fin.ext h.1)), if_neg (by intro h; exact hic (Fin.ext h.1))]
                  · rw [if_neg hj0, if_neg hjc, if_neg (by intro h; exact hi0 (Fin.ext h.1))]
                    have hi_pos : 1 ≤ i.val := by
                      have hne : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
                      omega
                    have hi_ne_c : i.val ≠ c := fun h => hic (Fin.ext h)
                    by_cases hcond : i.val = j.val ∧ i.val < c
                    · rw [if_pos (by omega), if_pos hcond]
                    · rw [if_neg (by omega), if_neg hcond]
        · -- p 0 = true: already fieldStdDiag (c + 1)
          have hcnt : countNatPred p = c + 1 := by
            unfold countNatPred; rw [hp0]; simp only [↓reduceIte]; dsimp only [c, p']; omega
          rw [hcnt]
          refine ⟨U1, V1, hU1, hV1, ?_⟩
          funext i j; rw [hM1, hp0]; simp only [↓reduceIte]; unfold fieldStdDiag
          by_cases h0 : i.val = 0 ∧ j.val = 0
          · rw [if_pos h0, if_pos (by omega)]
          · rw [if_neg h0]
            by_cases hcond : i.val = j.val ∧ i.val < c + 1
            · rw [if_pos (by omega), if_pos hcond]
            · rw [if_neg (by omega), if_neg hcond]

private theorem snf_to_frac_std {R LK : Type} (D : DVRData R) (FK : FieldData LK) (fK : R → LK)
    (hfK : IsFracHom D FK fK) {m n r : Nat} {M : Fin m → Fin n → R}
    {U : Fin m → Fin m → R} {V : Fin n → Fin n → R} {e : Fin r → Nat}
    (hU : IsDVRInvertible D U) (hV : IsDVRInvertible D V)
    (hsnf : ∀ (i : Fin m) (j : Fin n),
      dvrMatMul D (dvrMatMul D U M) V i j =
        if h : i.val = j.val ∧ i.val < r then dvrPiPow D (e ⟨i.val, h.2⟩) else D.zero) :
    ∃ (UK : Fin m → Fin m → LK) (VK : Fin n → Fin n → LK),
      IsFieldInvertible FK UK ∧ IsFieldInvertible FK VK ∧
      fieldMatMul FK (fieldMatMul FK UK (mapMat fK M)) VK = fieldStdDiag FK m n r := by
  rcases hfK with ⟨hf0, hf1, hfadd, hfmul, hfker⟩
  let S : Fin m → Fin m → LK := fun i j =>
    if i = j then (if h : i.val < r then FK.inv (fK (dvrPiPow D (e ⟨i.val, h⟩))) else FK.one) else FK.zero
  let Si : Fin m → Fin m → LK := fun i j =>
    if i = j then (if h : i.val < r then fK (dvrPiPow D (e ⟨i.val, h⟩)) else FK.one) else FK.zero
  have hS_inv : IsFieldInvertible FK S := by
    refine ⟨Si, ?_, ?_⟩
    · funext i j; unfold fieldMatMul S Si fieldMatId
      rw [finSum_congr FK.zero FK.add (g := fun l => if l = i then
          (if i = j then (if h : i.val < r then FK.mul (FK.inv (fK (dvrPiPow D (e ⟨i.val, h⟩)))) (fK (dvrPiPow D (e ⟨i.val, h⟩))) else FK.one) else FK.zero)
          else FK.zero) (fun l => by
        by_cases hl : l = i
        · subst hl; rw [if_pos rfl, if_pos rfl]
          by_cases hij : l = j
          · subst hij; rw [if_pos rfl, if_pos rfl]
            by_cases hlt : l.val < r
            · rw [dif_pos hlt, dif_pos hlt, dif_pos hlt]
            · rw [dif_neg hlt, dif_neg hlt, dif_neg hlt, FK.one_mul]
          · rw [if_neg hij, if_neg hij, field_mul_zero]
        · rw [if_neg (Ne.symm hl), if_neg hl, field_zero_mul])]
      rw [field_finSum_ite_eq]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
        by_cases hlt : i.val < r
        · rw [dif_pos hlt, FK.mul_comm, FK.mul_inv_cancel _ (fun hz => dvrPiPow_ne_zero D _ ((hfker _).mp hz))]
        · rw [dif_neg hlt]
      · rw [if_neg hij, if_neg hij]
    · funext i j; unfold fieldMatMul S Si fieldMatId
      rw [finSum_congr FK.zero FK.add (g := fun l => if l = i then
          (if i = j then (if h : i.val < r then FK.mul (fK (dvrPiPow D (e ⟨i.val, h⟩))) (FK.inv (fK (dvrPiPow D (e ⟨i.val, h⟩)))) else FK.one) else FK.zero)
          else FK.zero) (fun l => by
        by_cases hl : l = i
        · subst hl; rw [if_pos rfl, if_pos rfl]
          by_cases hij : l = j
          · subst hij; rw [if_pos rfl, if_pos rfl]
            by_cases hlt : l.val < r
            · rw [dif_pos hlt, dif_pos hlt, dif_pos hlt]
            · rw [dif_neg hlt, dif_neg hlt, dif_neg hlt, FK.one_mul]
          · rw [if_neg hij, if_neg hij, field_mul_zero]
        · rw [if_neg (Ne.symm hl), if_neg hl, field_zero_mul])]
      rw [field_finSum_ite_eq]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
        by_cases hlt : i.val < r
        · rw [dif_pos hlt, FK.mul_inv_cancel _ (fun hz => dvrPiPow_ne_zero D _ ((hfker _).mp hz))]
        · rw [dif_neg hlt]
      · rw [if_neg hij, if_neg hij]
  refine ⟨fieldMatMul FK S (mapMat fK U), mapMat fK V,
    isFieldInvertible_mul FK hS_inv (mapMat_inv D FK fK hf0 hf1 hfadd hfmul hU),
    mapMat_inv D FK fK hf0 hf1 hfadd hfmul hV, ?_⟩
  rw [fieldMatMul_assoc FK S (mapMat fK U) (mapMat fK M),
      fieldMatMul_assoc FK S (fieldMatMul FK (mapMat fK U) (mapMat fK M)) (mapMat fK V),
      ← mapMat_mul D FK fK hf0 hfadd hfmul, ← mapMat_mul D FK fK hf0 hfadd hfmul]
  funext i j; unfold fieldMatMul S mapMat fieldStdDiag
  rw [finSum_congr FK.zero FK.add (g := fun l => if l = i then
      FK.mul (if h : i.val < r then FK.inv (fK (dvrPiPow D (e ⟨i.val, h⟩))) else FK.one)
             (fK (dvrMatMul D (dvrMatMul D U M) V i j))
      else FK.zero) (fun l => by
    by_cases hl : l = i
    · subst hl; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (Ne.symm hl), if_neg hl, field_zero_mul])]
  rw [field_finSum_ite_eq, hsnf i j]
  by_cases hcond : i.val = j.val ∧ i.val < r
  · rw [dif_pos hcond, dif_pos hcond.2, if_pos hcond, FK.mul_comm,
        FK.mul_inv_cancel _ (fun hz => dvrPiPow_ne_zero D _ ((hfker _).mp hz))]
  · rw [dif_neg hcond, if_neg hcond, hf0, field_mul_zero]

private theorem snf_to_res_std {R Lk : Type} (D : DVRData R) (Fk : FieldData Lk) (fk : R → Lk)
    (hfk : IsResHom D Fk fk) {m n r : Nat} {M : Fin m → Fin n → R}
    {U : Fin m → Fin m → R} {V : Fin n → Fin n → R} {e : Fin r → Nat}
    (hU : IsDVRInvertible D U) (hV : IsDVRInvertible D V) (hrm : r ≤ m) (hrn : r ≤ n)
    (hsnf : ∀ (i : Fin m) (j : Fin n),
      dvrMatMul D (dvrMatMul D U M) V i j =
        if h : i.val = j.val ∧ i.val < r then dvrPiPow D (e ⟨i.val, h.2⟩) else D.zero) :
    ∃ (Uk : Fin m → Fin m → Lk) (Vk : Fin n → Fin n → Lk),
      IsFieldInvertible Fk Uk ∧ IsFieldInvertible Fk Vk ∧
      fieldMatMul Fk (fieldMatMul Fk Uk (mapMat fk M)) Vk =
        fieldStdDiag Fk m n (countNatPred (fun k : Fin r => decide (e k = 0))) := by
  rcases hfk with ⟨hf0, hf1, hfadd, hfmul, hfker⟩
  let p : Fin r → Bool := fun k => decide (e k = 0)
  have hmap : fieldMatMul Fk (fieldMatMul Fk (mapMat fk U) (mapMat fk M)) (mapMat fk V) =
      boolDiagMat Fk m n r p := by
    rw [← mapMat_mul D Fk fk hf0 hfadd hfmul, ← mapMat_mul D Fk fk hf0 hfadd hfmul]
    funext i j; unfold mapMat boolDiagMat p
    rw [hsnf i j]
    by_cases hcond : i.val = j.val ∧ i.val < r
    · rw [dif_pos hcond, dif_pos hcond]
      cases he : e ⟨i.val, hcond.2⟩ with
      | zero => dsimp only [dvrPiPow, mulPow]; rw [hf1]; rfl
      | succ k =>
        have hdiv : dvrDivPi D (dvrPiPow D (k + 1)) := ⟨dvrPiPow D k, by
          dsimp only [dvrPiPow, mulPow]; rw [D.mul_comm]⟩
        rw [(hfker _).mpr hdiv]; rfl
    · rw [dif_neg hcond, dif_neg hcond, hf0]
  rcases boolDiagMat_std_form Fk r m n hrm hrn p with ⟨Ub, Vb, hUb, hVb, hDb⟩
  refine ⟨fieldMatMul Fk Ub (mapMat fk U), fieldMatMul Fk (mapMat fk V) Vb,
    isFieldInvertible_mul Fk hUb (mapMat_inv D Fk fk hf0 hf1 hfadd hfmul hU),
    isFieldInvertible_mul Fk (mapMat_inv D Fk fk hf0 hf1 hfadd hfmul hV) hVb, ?_⟩
  rw [fieldMatMul_assoc Fk Ub (mapMat fk U) (mapMat fk M),
      ← fieldMatMul_assoc Fk (fieldMatMul Fk Ub _) (mapMat fk V) Vb,
      fieldMatMul_assoc Fk Ub (fieldMatMul Fk (mapMat fk U) (mapMat fk M)) (mapMat fk V),
      hmap, hDb]

private theorem cohom_tf_iff_tors_zero {R : Type} (D : DVRData R) {N : Nat}
    (P : FreeDVRComplex D N) (k : Nat)
    {U : Fin (P.rank (k + 1)) → Fin (P.rank (k + 1)) → R}
    {V : Fin (P.rank k) → Fin (P.rank k) → R} {r : Nat} {e : Fin r → Nat}
    (hU : IsDVRInvertible D U) (hV : IsDVRInvertible D V) (hrm : r ≤ P.rank (k + 1)) (hrn : r ≤ P.rank k)
    (hsnf : ∀ (i : Fin (P.rank (k + 1))) (j : Fin (P.rank k)),
      dvrMatMul D (dvrMatMul D U (P.diff k)) V i j =
        if h : i.val = j.val ∧ i.val < r then dvrPiPow D (e ⟨i.val, h.2⟩) else D.zero) :
    IsTorsionFree D (cohomMod (freeComplexToFlat D P) (k + 1)) ↔
    countNatPred (fun idx : Fin r => !(decide (e idx = 0))) = 0 := by
  rcases hU with ⟨Ui, hU1, hU2⟩
  rcases hV with ⟨Vi, hV1, hV2⟩
  rw [countNatPred_eq_zero_iff]
  constructor
  · intro htf idx
    apply Classical.byContradiction
    intro hne
    have he_pos : e idx ≠ 0 := by
      intro hz; apply hne; rw [hz]; rfl
    let e_idx_m : Fin (P.rank (k + 1)) → R := fun i => if i.val = idx.val then D.one else D.zero
    let e_idx_n : Fin (P.rank k) → R := fun j => if j.val = idx.val then D.one else D.zero
    let x : Fin (P.rank (k + 1)) → R := dvrMatVec D Ui e_idx_m
    let y : Fin (P.rank k) → R := dvrMatVec D V e_idx_n
    have hdy : dvrMatVec D (P.diff k) y = fun i => D.mul (dvrPiPow D (e idx)) (x i) := by
      have hUdy : dvrMatVec D U (dvrMatVec D (P.diff k) y) =
          fun i => D.mul (dvrPiPow D (e idx)) (e_idx_m i) := by
        dsimp only [y]
        rw [← dvrMatVec_mul, ← dvrMatVec_mul]
        funext i; unfold dvrMatVec e_idx_m e_idx_n
        let idx_n : Fin (P.rank k) := ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hrn⟩
        rw [finSum_congr D.zero D.add
          (g := fun j => if j = idx_n then dvrMatMul D (dvrMatMul D U (P.diff k)) V i idx_n else D.zero)
          (fun j => by
            by_cases hj : j = idx_n
            · subst hj; rw [if_pos rfl, if_pos rfl, dvr_mul_one]
            · have hne' : j.val ≠ idx.val := fun h => hj (Fin.ext h)
              rw [if_neg hne', if_neg hj, dvr_mul_zero])]
        rw [dvr_finSum_ite_eq, hsnf]
        by_cases hi : i.val = idx.val
        · rw [if_pos hi, dif_pos ⟨hi, by omega⟩, dvr_mul_one]
          congr 2; exact Fin.ext hi
        · rw [if_neg hi, dif_neg (fun h => hi h.1), dvr_mul_zero]
      have h1 := congrArg (dvrMatVec D Ui) hUdy
      rw [← dvrMatVec_mul, hU2, dvrMatVec_id] at h1
      rw [h1]
      funext i; dsimp only [x]; unfold dvrMatVec
      rw [dvr_mul_finSum]
      exact finSum_congr D.zero D.add (fun j => by rw [← D.mul_assoc, D.mul_comm (Ui i j), D.mul_assoc])
    have hx_cyc : (freeComplexToFlat D P).d (k + 1) x = ((freeComplexToFlat D P).mod (k + 2)).zero := by
      have hpi_cyc : (freeComplexToFlat D P).d (k + 1) (fun i => D.mul (dvrPiPow D (e idx)) (x i)) =
          ((freeComplexToFlat D P).mod (k + 2)).zero := by
        rw [← hdy]
        exact (freeComplexToFlat D P).d_sq k y
      change (freeComplexToFlat D P).d (k + 1) (((freeComplexToFlat D P).mod (k + 1)).smul (dvrPiPow D (e idx)) x) = _ at hpi_cyc
      rw [(freeComplexToFlat D P).d_smul (k + 1) (dvrPiPow D (e idx)) x] at hpi_cyc
      exact (freeComplexToFlat D P).tf (k + 2) (dvrPiPow D (e idx)) _ (dvrPiPow_ne_zero D _) hpi_cyc
    let cls : ComplexCohom (freeComplexToFlat D P) (k + 1) := Quot.mk _ ⟨x, hx_cyc⟩
    have htor : (cohomMod (freeComplexToFlat D P) (k + 1)).smul (dvrPiPow D (e idx)) cls =
        (cohomMod (freeComplexToFlat D P) (k + 1)).zero := by
      apply Quot.sound
      refine ⟨y, ?_⟩
      change dvrMatVec D (P.diff k) y = fun i => D.add (D.mul (dvrPiPow D (e idx)) (x i)) (D.neg D.zero)
      have hnz : D.neg D.zero = D.zero := (dvr_neg_eq D (D.zero_add D.zero)).symm
      rw [hdy]; funext i; rw [hnz, dvr_add_zero]
    have hzero_cls : cls = (cohomMod (freeComplexToFlat D P) (k + 1)).zero :=
      htf (dvrPiPow D (e idx)) cls (dvrPiPow_ne_zero D _) htor
    have hrel := (quot_eq_iff (cohomRel_refl (freeComplexToFlat D P) (k + 1))
      (cohomRel_symm (freeComplexToFlat D P) (k + 1))
      (cohomRel_trans (freeComplexToFlat D P) (k + 1))).mp hzero_cls
    rcases hrel with ⟨w, hw⟩
    let w' : Fin (P.rank k) → R := w
    have hxw : x = dvrMatVec D (P.diff k) w' := by
      have hnz : D.neg D.zero = D.zero := (dvr_neg_eq D (D.zero_add D.zero)).symm
      funext i
      have hwi := congrFun hw i
      change dvrMatVec D (P.diff k) w' i = D.add (x i) (D.neg D.zero) at hwi
      rw [hnz, dvr_add_zero] at hwi
      exact hwi.symm
    have hUx : dvrMatVec D U x = dvrMatVec D (dvrMatMul D (dvrMatMul D U (P.diff k)) V) (dvrMatVec D Vi w') := by
      rw [hxw, ← dvrMatVec_mul, ← dvrMatVec_mul,
          dvrMatMul_assoc D (dvrMatMul D U (P.diff k)) V Vi, hV1, dvrMatMul_id_right]
    have hUx_idx := congrFun hUx ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hrm⟩
    have hlhs : dvrMatVec D U x ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hrm⟩ = D.one := by
      dsimp only [x]; rw [← dvrMatVec_mul, hU1, dvrMatVec_id]
      dsimp only [e_idx_m]; rw [if_pos rfl]
    rw [hlhs] at hUx_idx
    unfold dvrMatVec at hUx_idx
    let idx_n : Fin (P.rank k) := ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hrn⟩
    rw [finSum_congr D.zero D.add
      (g := fun j => if j = idx_n then D.mul (dvrPiPow D (e idx)) (dvrMatVec D Vi w' idx_n) else D.zero)
      (fun j => by
        rw [hsnf]
        by_cases hj : j = idx_n
        · subst hj; rw [dif_pos ⟨rfl, idx.isLt⟩, if_pos rfl]; rfl
        · have hne' : idx.val ≠ j.val := fun h => hj (Fin.ext h.symm)
          rw [dif_neg (fun h => hne' h.1), if_neg hj, dvr_zero_mul])] at hUx_idx
    rw [dvr_finSum_ite_eq] at hUx_idx
    cases he_eq : e idx with
    | zero => exact he_pos he_eq
    | succ m' =>
      rw [he_eq] at hUx_idx
      dsimp only [dvrPiPow, mulPow] at hUx_idx
      rw [D.mul_comm (mulPow D.one D.mul D.pi m') D.pi, D.mul_assoc] at hUx_idx
      exact D.pi_not_unit ⟨D.mul (mulPow D.one D.mul D.pi m') (dvrMatVec D Vi w' idx_n), hUx_idx.symm⟩
  · intro hall
    apply (part1a_torsion_equiv D (cohomMod (freeComplexToFlat D P) (k + 1))).2.mpr
    intro cls hpi
    induction cls using Quot.ind with | _ xc =>
    rcases xc with ⟨x, hx_cyc⟩
    let x' : Fin (P.rank (k + 1)) → R := x
    have hrel := (quot_eq_iff (cohomRel_refl (freeComplexToFlat D P) (k + 1))
      (cohomRel_symm (freeComplexToFlat D P) (k + 1))
      (cohomRel_trans (freeComplexToFlat D P) (k + 1))).mp hpi
    rcases hrel with ⟨y, hy⟩
    let y' : Fin (P.rank k) → R := y
    have hpix : (fun i => D.mul D.pi (x' i)) = dvrMatVec D (P.diff k) y' := by
      have hnz : D.neg D.zero = D.zero := (dvr_neg_eq D (D.zero_add D.zero)).symm
      funext i
      have hyi := congrFun hy i
      change dvrMatVec D (P.diff k) y' i = D.add (D.mul D.pi (x' i)) (D.neg D.zero) at hyi
      rw [hnz, dvr_add_zero] at hyi
      exact hyi.symm
    have hUx_tail : ∀ i : Fin (P.rank (k + 1)), ¬ (i.val < r) → dvrMatVec D U x' i = D.zero := by
      intro i hi
      have hUpi : dvrMatVec D U (fun j => D.mul D.pi (x' j)) =
          dvrMatVec D (dvrMatMul D (dvrMatMul D U (P.diff k)) V) (dvrMatVec D Vi y') := by
        rw [hpix, ← dvrMatVec_mul, ← dvrMatVec_mul,
            dvrMatMul_assoc D (dvrMatMul D U (P.diff k)) V Vi, hV1, dvrMatMul_id_right]
      have h1 := congrFun hUpi i
      have hlhs : dvrMatVec D U (fun j => D.mul D.pi (x' j)) i = D.mul D.pi (dvrMatVec D U x' i) := by
        unfold dvrMatVec; rw [dvr_mul_finSum]
        exact finSum_congr D.zero D.add (fun j => by rw [← D.mul_assoc, D.mul_comm (U i j) D.pi, D.mul_assoc])
      have hrhs : dvrMatVec D (dvrMatMul D (dvrMatMul D U (P.diff k)) V) (dvrMatVec D Vi y') i = D.zero := by
        unfold dvrMatVec
        apply dvr_finSum_zero; intro j
        rw [hsnf, dif_neg (fun h => hi h.2), dvr_zero_mul]
      rw [hlhs, hrhs] at h1
      rcases D.no_zero_div D.pi (dvrMatVec D U x' i) h1 with h | h
      · exact False.elim (D.pi_ne_zero h)
      · exact h
    let w : Fin (P.rank k) → R := fun j =>
      if h : j.val < r then dvrMatVec D U x' ⟨j.val, Nat.lt_of_lt_of_le h hrm⟩ else D.zero
    let z : Fin (P.rank k) → R := dvrMatVec D V w
    have hdz : dvrMatVec D (P.diff k) z = x' := by
      have hUdz : dvrMatVec D U (dvrMatVec D (P.diff k) z) = dvrMatVec D U x' := by
        dsimp only [z]
        rw [← dvrMatVec_mul, ← dvrMatVec_mul]
        funext i; unfold dvrMatVec
        by_cases hi : i.val < r
        · let i_n : Fin (P.rank k) := ⟨i.val, Nat.lt_of_lt_of_le hi hrn⟩
          rw [finSum_congr D.zero D.add (g := fun j => if j = i_n then dvrMatVec D U x' i else D.zero) (fun j => by
            rw [hsnf]
            by_cases hj : j = i_n
            · subst hj
              have he0 : e ⟨i.val, hi⟩ = 0 := by
                have hfb := hall ⟨i.val, hi⟩
                apply Classical.byContradiction; intro hne
                have hdec : decide (e ⟨i.val, hi⟩ = 0) = false := by
                  cases hd : decide (e ⟨i.val, hi⟩ = 0)
                  · rfl
                  · exact False.elim (hne (of_decide_eq_true hd))
                rw [hdec] at hfb; cases hfb
              rw [dif_pos ⟨rfl, hi⟩, if_pos rfl, he0]
              dsimp only [dvrPiPow, mulPow, w, i_n]
              rw [D.one_mul, dif_pos hi]
            · have hne' : i.val ≠ j.val := fun h => hj (Fin.ext h.symm)
              rw [dif_neg (fun h => hne' h.1), if_neg hj, dvr_zero_mul])]
          exact dvr_finSum_ite_eq D i_n _
        · change _ = dvrMatVec D U x' i
          rw [hUx_tail i hi]
          apply dvr_finSum_zero; intro j
          rw [hsnf, dif_neg (fun h => hi h.2), dvr_zero_mul]
      have h1 := congrArg (dvrMatVec D Ui) hUdz
      rw [← dvrMatVec_mul D Ui U (dvrMatVec D (P.diff k) z), ← dvrMatVec_mul D Ui U x',
          hU2, dvrMatVec_id, dvrMatVec_id] at h1
      exact h1
    apply Quot.sound
    refine ⟨z, ?_⟩
    have hnz : D.neg D.zero = D.zero := (dvr_neg_eq D (D.zero_add D.zero)).symm
    funext i
    change dvrMatVec D (P.diff k) z i = D.add (x' i) (D.neg D.zero)
    rw [hnz, dvr_add_zero, hdz]

private theorem eulerChar_jump {hEta hS t : Nat → Nat} (ht0 : t 0 = 0)
    (hjump : ∀ i, hS i = hEta i + t i + t (i + 1)) :
    ∀ m : Nat, eulerChar hS m = eulerChar hEta m +
      if m % 2 = 0 then Int.ofNat (t (m + 1)) else -Int.ofNat (t (m + 1)) := by
  intro m
  induction m with
  | zero =>
    unfold eulerChar
    have h0 := hjump 0
    rw [ht0] at h0
    rw [h0]; simp only [Nat.add_zero, Nat.zero_mod, ↓reduceIte, Int.ofNat_eq_natCast, Int.natCast_add]
  | succ m ih =>
    unfold eulerChar
    have hm := hjump (m + 1)
    by_cases heven : (m + 1) % 2 = 0
    · have hodd : m % 2 ≠ 0 := by omega
      rw [if_pos heven, if_pos heven, if_pos heven, ih, if_neg hodd, hm]
      simp only [Int.ofNat_eq_natCast, Int.natCast_add]; omega
    · have hmeven : m % 2 = 0 := by omega
      rw [if_neg heven, if_neg heven, if_neg heven, ih, if_pos hmeven, hm]
      simp only [Int.ofNat_eq_natCast, Int.natCast_add]; omega

private theorem part2b_jump_and_criteria {R Lk LK : Type} (D : DVRData R)
    (Fk : FieldData Lk) (fk : R → Lk) (hfk : IsResHom D Fk fk)
    (FK : FieldData LK) (fK : R → LK) (hfK : IsFracHom D FK fK)
    (N : Nat) (P : FreeDVRComplex D N) :
    ∃ (hEta hS t : Nat → Nat),
      (∀ i, HasCohomDimAlong D FK fK P i (hEta i)) ∧
      (∀ i, HasCohomDimAlong D Fk fk P i (hS i)) ∧
      (∀ i d1 d2, HasCohomDimAlong D FK fK P i d1 → HasCohomDimAlong D FK fK P i d2 → d1 = d2) ∧
      (∀ i d1 d2, HasCohomDimAlong D Fk fk P i d1 → HasCohomDimAlong D Fk fk P i d2 → d1 = d2) ∧
      t 0 = 0 ∧
      (∀ i, i > N → t i = 0) ∧
      (∀ i, hS i = hEta i + t i + t (i + 1)) ∧
      (∀ i, hEta i ≤ hS i) ∧
      eulerChar hS N = eulerChar hEta N ∧
      (∀ i, IsTorsionFree D (cohomMod (freeComplexToFlat D P) i) ↔ t i = 0) ∧
      ((∀ i, i > 0 → IsTorsionFree D (cohomMod (freeComplexToFlat D P) i)) ↔ (∀ i, hS i = hEta i)) ∧
      ((∀ i, i > 0 → hS i = 0) → ∀ i, i > 0 → IsTorsionFree D (cohomMod (freeComplexToFlat D P) i)) ∧
      (hS 0 = hEta 0 → IsTorsionFree D (cohomMod (freeComplexToFlat D P) 1)) := by
  have hsnf_all : ∀ k : Nat, HasSNF D (P.diff k) := fun k => dvr_snf D _ _ (P.diff k)
  let rK : Nat → Nat := fun k =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hsnf_all k)))
  let eOf : ∀ k : Nat, Fin (rK k) → Nat := fun k =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsnf_all k))))
  let rk : Nat → Nat := fun k => countNatPred (fun idx : Fin (rK k) => decide (eOf k idx = 0))
  let tDiff : Nat → Nat := fun k => countNatPred (fun idx : Fin (rK k) => !(decide (eOf k idx = 0)))
  have hrK_split : ∀ k, rk k + tDiff k = rK k := fun k => countNatPred_add_not _
  let t : Nat → Nat := fun i => match i with | 0 => 0 | k + 1 => tDiff k
  let hEta : Nat → Nat := fun i =>
    match i with | 0 => P.rank 0 - rK 0 | k + 1 => P.rank (k + 1) - rK k - rK (k + 1)
  let hS : Nat → Nat := fun i =>
    match i with | 0 => P.rank 0 - rk 0 | k + 1 => P.rank (k + 1) - rk k - rk (k + 1)
  have hsnf_spec : ∀ k,
      let U := Classical.choose (hsnf_all k)
      let V := Classical.choose (Classical.choose_spec (hsnf_all k))
      IsDVRInvertible D U ∧ IsDVRInvertible D V ∧ rK k ≤ P.rank (k + 1) ∧ rK k ≤ P.rank k ∧
      ∀ (i : Fin (P.rank (k + 1))) (j : Fin (P.rank k)),
        dvrMatMul D (dvrMatMul D U (P.diff k)) V i j =
          if h : i.val = j.val ∧ i.val < rK k then dvrPiPow D (eOf k ⟨i.val, h.2⟩) else D.zero :=
    fun k => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsnf_all k))))
  have hK_dim : ∀ i, (match i with | 0 => rK 0 ≤ P.rank 0 | k + 1 => rK k + rK (k + 1) ≤ P.rank (k + 1)) ∧
      HasCohomDimAlong D FK fK P i (hEta i) := by
    intro i
    cases i with
    | zero =>
      have hs0 := hsnf_spec 0
      rcases snf_to_frac_std D FK fK hfK hs0.1 hs0.2.1 hs0.2.2.2.2 with ⟨UK0, VK0, hUK0, hVK0, hDK0⟩
      have hzero_mat : fieldMatMul FK (mapMat fK (P.diff 0)) (fun (_ : Fin (P.rank 0)) (j : Fin 0) => Fin.elim0 j) = fun _ _ => FK.zero :=
        funext (fun _ => funext (fun j => Fin.elim0 j))
      have hA0 : fieldMatMul FK (fieldMatMul FK (fieldMatId FK (P.rank 0)) (fun (_ : Fin (P.rank 0)) (j : Fin 0) => Fin.elim0 j)) (fieldMatId FK 0) =
          fieldStdDiag FK (P.rank 0) 0 0 := funext (fun _ => funext (fun j => Fin.elim0 j))
      have hq := hasQuotDim_of_ranks FK hzero_mat (isFieldInvertible_id FK (P.rank 0)) (isFieldInvertible_id FK 0)
        (Nat.zero_le _) (Nat.le_refl 0) hA0 hUK0 hVK0 hs0.2.2.1 hs0.2.2.2.1 hDK0
      refine ⟨hs0.2.2.2.1, ?_⟩
      simpa only [HasCohomDimAlong, hEta, Nat.sub_zero] using hq.2
    | succ k =>
      have hsk := hsnf_spec k
      have hsk1 := hsnf_spec (k + 1)
      rcases snf_to_frac_std D FK fK hfK hsk.1 hsk.2.1 hsk.2.2.2.2 with ⟨UKk, VKk, hUKk, hVKk, hDKk⟩
      rcases snf_to_frac_std D FK fK hfK hsk1.1 hsk1.2.1 hsk1.2.2.2.2 with ⟨UKk1, VKk1, hUKk1, hVKk1, hDKk1⟩
      have hBA : fieldMatMul FK (mapMat fK (P.diff (k + 1))) (mapMat fK (P.diff k)) = fun _ _ => FK.zero := by
        rw [← mapMat_mul D FK fK hfK.1 hfK.2.2.1 hfK.2.2.2.1, P.diff_sq k]
        funext _ _; unfold mapMat; exact hfK.1
      have hq := hasQuotDim_of_ranks FK hBA hUKk hVKk hsk.2.2.1 hsk.2.2.2.1 hDKk
        hUKk1 hVKk1 hsk1.2.2.1 hsk1.2.2.2.1 hDKk1
      exact ⟨hq.1, hq.2⟩
  have hk_dim : ∀ i, HasCohomDimAlong D Fk fk P i (hS i) := by
    intro i
    cases i with
    | zero =>
      have hs0 := hsnf_spec 0
      rcases snf_to_res_std D Fk fk hfk hs0.1 hs0.2.1 hs0.2.2.1 hs0.2.2.2.1 hs0.2.2.2.2 with ⟨Uk0, Vk0, hUk0, hVk0, hDk0⟩
      have hzero_mat : fieldMatMul Fk (mapMat fk (P.diff 0)) (fun (_ : Fin (P.rank 0)) (j : Fin 0) => Fin.elim0 j) = fun _ _ => Fk.zero :=
        funext (fun _ => funext (fun j => Fin.elim0 j))
      have hA0 : fieldMatMul Fk (fieldMatMul Fk (fieldMatId Fk (P.rank 0)) (fun (_ : Fin (P.rank 0)) (j : Fin 0) => Fin.elim0 j)) (fieldMatId Fk 0) =
          fieldStdDiag Fk (P.rank 0) 0 0 := funext (fun _ => funext (fun j => Fin.elim0 j))
      have hrk0_le : rk 0 ≤ rK 0 := countNatPred_le _
      have hq := hasQuotDim_of_ranks Fk hzero_mat (isFieldInvertible_id Fk (P.rank 0)) (isFieldInvertible_id Fk 0)
        (Nat.zero_le _) (Nat.le_refl 0) hA0 hUk0 hVk0 (Nat.le_trans hrk0_le hs0.2.2.1) (Nat.le_trans hrk0_le hs0.2.2.2.1) hDk0
      simpa only [HasCohomDimAlong, hS, Nat.sub_zero] using hq.2
    | succ k =>
      have hsk := hsnf_spec k
      have hsk1 := hsnf_spec (k + 1)
      rcases snf_to_res_std D Fk fk hfk hsk.1 hsk.2.1 hsk.2.2.1 hsk.2.2.2.1 hsk.2.2.2.2 with ⟨Ukk, Vkk, hUkk, hVkk, hDkk⟩
      rcases snf_to_res_std D Fk fk hfk hsk1.1 hsk1.2.1 hsk1.2.2.1 hsk1.2.2.2.1 hsk1.2.2.2.2 with ⟨Ukk1, Vkk1, hUkk1, hVkk1, hDkk1⟩
      have hBA : fieldMatMul Fk (mapMat fk (P.diff (k + 1))) (mapMat fk (P.diff k)) = fun _ _ => Fk.zero := by
        rw [← mapMat_mul D Fk fk hfk.1 hfk.2.2.1 hfk.2.2.2.1, P.diff_sq k]
        funext _ _; unfold mapMat; exact hfk.1
      have hrk_le : rk k ≤ rK k := countNatPred_le _
      have hrk1_le : rk (k + 1) ≤ rK (k + 1) := countNatPred_le _
      have hq := hasQuotDim_of_ranks Fk hBA hUkk hVkk (Nat.le_trans hrk_le hsk.2.2.1) (Nat.le_trans hrk_le hsk.2.2.2.1) hDkk
        hUkk1 hVkk1 (Nat.le_trans hrk1_le hsk1.2.2.1) (Nat.le_trans hrk1_le hsk1.2.2.2.1) hDkk1
      exact hq.2
  have hjump : ∀ i, hS i = hEta i + t i + t (i + 1) := by
    intro i
    cases i with
    | zero =>
      have hle := (hK_dim 0).1
      have hsp := hrK_split 0
      dsimp only [hS, hEta, t]
      omega
    | succ k =>
      have hle := (hK_dim (k + 1)).1
      have hsp1 := hrK_split k
      have hsp2 := hrK_split (k + 1)
      dsimp only [hS, hEta, t]
      omega
  have ht_above : ∀ i, i > N → t i = 0 := by
    intro i hi
    cases i with
    | zero => omega
    | succ k =>
      have hrk_le := (hsnf_spec k).2.2.1
      have hrz := P.rank_zero_above (k + 1) hi
      have hsp := hrK_split k
      dsimp only [t]
      omega
  have htf_iff : ∀ i, IsTorsionFree D (cohomMod (freeComplexToFlat D P) i) ↔ t i = 0 := by
    intro i
    cases i with
    | zero =>
      exact ⟨fun _ => rfl, fun _ => (part1b_flat_complex D (freeComplexToFlat D P)).1⟩
    | succ k =>
      have hs := hsnf_spec k
      exact cohom_tf_iff_tors_zero D P k hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  refine ⟨hEta, hS, t,
    fun i => (hK_dim i).2,
    hk_dim,
    fun i d1 d2 h1 h2 => by cases i <;> exact hasQuotDim_unique FK h1 h2,
    fun i d1 d2 h1 h2 => by cases i <;> exact hasQuotDim_unique Fk h1 h2,
    rfl, ht_above, hjump,
    fun i => by have := hjump i; omega,
    ?_, htf_iff, ?_, ?_, ?_⟩
  · have he := eulerChar_jump (hEta := hEta) (hS := hS) (t := t) rfl hjump N
    have htn : t (N + 1) = 0 := ht_above (N + 1) (by omega)
    rw [htn] at he; simp only [Int.ofNat_eq_natCast] at he; split at he <;> omega
  · constructor
    · intro hall i
      have h1 : t i = 0 := by
        cases i with
        | zero => rfl
        | succ k => exact (htf_iff (k + 1)).mp (hall (k + 1) (by omega))
      have h2 : t (i + 1) = 0 := (htf_iff (i + 1)).mp (hall (i + 1) (by omega))
      have hj := hjump i
      omega
    · intro hall i hi
      cases i with
      | zero => omega
      | succ k =>
        have hj := hjump k
        have heq := hall k
        exact (htf_iff (k + 1)).mpr (by omega)
  · intro hvan i hi
    cases i with
    | zero => omega
    | succ k =>
      have hj := hjump (k + 1)
      have hz := hvan (k + 1) (by omega)
      exact (htf_iff (k + 1)).mpr (by omega)
  · intro h0
    have hj := hjump 0
    have ht0 : t 0 = 0 := rfl
    rw [h0, ht0] at hj
    change hEta 0 = hEta 0 + 0 + t 1 at hj
    exact (htf_iff 1).mpr (by omega)


-- ============================================================================
-- Section 4: Part 3a (Z_(2) DVR), Part 3b (Enriques-lift obstruction),
--            Part 3c (Concrete counterexamples), and OMA.solution
-- ============================================================================

private theorem ofNat_mul_eq (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

private theorem ofNat_one_eq : Int.ofNat 1 = 1 := rfl

private theorem zloc2Rel_refl (p : ZLoc2Raw) : zloc2Rel p p := rfl

private theorem zloc2Rel_symm (p q : ZLoc2Raw) (h : zloc2Rel p q) : zloc2Rel q p := h.symm

private theorem zloc2Rel_trans (p q r : ZLoc2Raw) (h1 : zloc2Rel p q) (h2 : zloc2Rel q r) :
    zloc2Rel p r := by
  unfold zloc2Rel at h1 h2 ⊢
  have hd : Int.ofNat q.den ≠ 0 := by
    have hne : q.den ≠ 0 := by have := q.den_odd; omega
    intro h; exact hne (Int.ofNat.inj h)
  have hmul : (p.num * Int.ofNat r.den) * Int.ofNat q.den =
      (r.num * Int.ofNat p.den) * Int.ofNat q.den := by
    calc (p.num * Int.ofNat r.den) * Int.ofNat q.den
        = (p.num * Int.ofNat q.den) * Int.ofNat r.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat r.den) (Int.ofNat q.den), ← Int.mul_assoc]
      _ = (q.num * Int.ofNat p.den) * Int.ofNat r.den := by rw [h1]
      _ = (q.num * Int.ofNat r.den) * Int.ofNat p.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat p.den) (Int.ofNat r.den), ← Int.mul_assoc]
      _ = (r.num * Int.ofNat q.den) * Int.ofNat p.den := by rw [h2]
      _ = (r.num * Int.ofNat p.den) * Int.ofNat q.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat q.den) (Int.ofNat p.den), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hd hmul

private def z2ZeroRaw : ZLoc2Raw := ⟨0, 1, rfl⟩
private def z2OneRaw : ZLoc2Raw := ⟨1, 1, rfl⟩
private def z2PiRaw : ZLoc2Raw := ⟨2, 1, rfl⟩

private def z2AddRaw (p q : ZLoc2Raw) : ZLoc2Raw :=
  ⟨p.num * Int.ofNat q.den + q.num * Int.ofNat p.den, p.den * q.den,
    by rw [Nat.mul_mod, p.den_odd, q.den_odd]⟩

private def z2NegRaw (p : ZLoc2Raw) : ZLoc2Raw :=
  ⟨-p.num, p.den, p.den_odd⟩

private def z2MulRaw (p q : ZLoc2Raw) : ZLoc2Raw :=
  ⟨p.num * q.num, p.den * q.den,
    by rw [Nat.mul_mod, p.den_odd, q.den_odd]⟩

private def z2Add : ZLoc2 → ZLoc2 → ZLoc2 :=
  Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk zloc2Rel (z2AddRaw p q))
      (fun q1 q2 hq => Quot.sound (by
        unfold zloc2Rel at hq ⊢; unfold z2AddRaw; dsimp only
        rw [ofNat_mul_eq, ofNat_mul_eq, Int.add_mul, Int.add_mul]
        have h1 : (p.num * Int.ofNat q1.den) * (Int.ofNat p.den * Int.ofNat q2.den) =
            (p.num * Int.ofNat q2.den) * (Int.ofNat p.den * Int.ofNat q1.den) := by ac_rfl
        have h2 : (q1.num * Int.ofNat p.den) * (Int.ofNat p.den * Int.ofNat q2.den) =
            (q2.num * Int.ofNat p.den) * (Int.ofNat p.den * Int.ofNat q1.den) := by
          calc (q1.num * Int.ofNat p.den) * (Int.ofNat p.den * Int.ofNat q2.den)
              = (q1.num * Int.ofNat q2.den) * (Int.ofNat p.den * Int.ofNat p.den) := by ac_rfl
            _ = (q2.num * Int.ofNat q1.den) * (Int.ofNat p.den * Int.ofNat p.den) := by rw [hq]
            _ = (q2.num * Int.ofNat p.den) * (Int.ofNat p.den * Int.ofNat q1.den) := by ac_rfl
        rw [h1, h2])))
    (fun p1 p2 hp => funext (fun q => by
      induction q using Quot.ind with | _ q =>
      exact Quot.sound (by
        unfold zloc2Rel at hp ⊢; unfold z2AddRaw; dsimp only
        rw [ofNat_mul_eq, ofNat_mul_eq, Int.add_mul, Int.add_mul]
        have h1 : (p1.num * Int.ofNat q.den) * (Int.ofNat p2.den * Int.ofNat q.den) =
            (p2.num * Int.ofNat q.den) * (Int.ofNat p1.den * Int.ofNat q.den) := by
          calc (p1.num * Int.ofNat q.den) * (Int.ofNat p2.den * Int.ofNat q.den)
              = (p1.num * Int.ofNat p2.den) * (Int.ofNat q.den * Int.ofNat q.den) := by
                  rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (Int.ofNat q.den) (Int.ofNat p2.den * Int.ofNat q.den),
                      Int.mul_assoc, Int.mul_comm (Int.ofNat q.den) (Int.ofNat q.den), ← Int.mul_assoc]
            _ = (p2.num * Int.ofNat p1.den) * (Int.ofNat q.den * Int.ofNat q.den) := by rw [hp]
            _ = (p2.num * Int.ofNat q.den) * (Int.ofNat p1.den * Int.ofNat q.den) := by
                  rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (Int.ofNat p1.den), Int.mul_assoc,
                      Int.mul_comm (Int.ofNat q.den) (Int.ofNat p1.den), ← Int.mul_assoc]
        have h2 : (q.num * Int.ofNat p1.den) * (Int.ofNat p2.den * Int.ofNat q.den) =
            (q.num * Int.ofNat p2.den) * (Int.ofNat p1.den * Int.ofNat q.den) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (Int.ofNat p1.den), Int.mul_assoc,
              Int.mul_comm (Int.ofNat q.den) (Int.ofNat p1.den), ← Int.mul_assoc,
              Int.mul_comm (Int.ofNat p1.den) (Int.ofNat q.den)]
        rw [h1, h2])))

private def z2Neg : ZLoc2 → ZLoc2 :=
  Quot.lift (fun p => Quot.mk zloc2Rel (z2NegRaw p))
    (fun _ _ h => Quot.sound (by
      unfold zloc2Rel at h ⊢; unfold z2NegRaw; dsimp only
      rw [Int.neg_mul, Int.neg_mul, h]))

private def z2Mul : ZLoc2 → ZLoc2 → ZLoc2 :=
  Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk zloc2Rel (z2MulRaw p q))
      (fun q1 q2 hq => Quot.sound (by
        unfold zloc2Rel at hq ⊢; unfold z2MulRaw; dsimp only
        rw [ofNat_mul_eq, ofNat_mul_eq]
        calc (p.num * q1.num) * (Int.ofNat p.den * Int.ofNat q2.den)
            = (p.num * Int.ofNat p.den) * (q1.num * Int.ofNat q2.den) := by ac_rfl
          _ = (p.num * Int.ofNat p.den) * (q2.num * Int.ofNat q1.den) := by rw [hq]
          _ = (p.num * q2.num) * (Int.ofNat p.den * Int.ofNat q1.den) := by ac_rfl)))
    (fun p1 p2 hp => funext (fun q => by
      induction q using Quot.ind with | _ q =>
      exact Quot.sound (by
        unfold zloc2Rel at hp ⊢; unfold z2MulRaw; dsimp only
        rw [ofNat_mul_eq, ofNat_mul_eq]
        calc (p1.num * q.num) * (Int.ofNat p2.den * Int.ofNat q.den)
            = (p1.num * Int.ofNat p2.den) * (q.num * Int.ofNat q.den) := by ac_rfl
          _ = (p2.num * Int.ofNat p1.den) * (q.num * Int.ofNat q.den) := by rw [hp]
          _ = (p2.num * q.num) * (Int.ofNat p1.den * Int.ofNat q.den) := by ac_rfl)))

private theorem nat_factor_two : ∀ (m : Nat), m ≠ 0 → ∃ (v k : Nat), k % 2 = 1 ∧ m = 2 ^ v * k := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hodd : m % 2 = 1
    · exact ⟨0, m, hodd, by simp only [Nat.pow_zero, Nat.one_mul]⟩
    · have hhalf_lt : m / 2 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by omega)
      have hhalf_ne : m / 2 ≠ 0 := by omega
      rcases ih (m / 2) hhalf_lt hhalf_ne with ⟨v, k, hk, heq⟩
      refine ⟨v + 1, k, hk, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc, ← heq]
      omega

private theorem z2Pi_pow (v : Nat) :
    mulPow (Quot.mk zloc2Rel z2OneRaw : ZLoc2) z2Mul (Quot.mk zloc2Rel z2PiRaw : ZLoc2) v =
      (Quot.mk zloc2Rel ⟨Int.ofNat (2 ^ v), 1, rfl⟩ : ZLoc2) := by
  induction v with
  | zero => rfl
  | succ v ih =>
    dsimp only [mulPow]
    rw [ih]
    apply Quot.sound
    unfold zloc2Rel z2MulRaw z2PiRaw
    dsimp only
    rw [Nat.pow_succ, ofNat_mul_eq, ofNat_one_eq, Int.mul_one, Int.mul_one]
    rfl

private theorem part3a_zloc2 :
    ∃ D2 : DVRData ZLoc2, D2.pi = Quot.mk zloc2Rel ⟨2, 1, rfl⟩ := by
  refine ⟨{
    zero := Quot.mk zloc2Rel z2ZeroRaw
    one := Quot.mk zloc2Rel z2OneRaw
    add := z2Add
    neg := z2Neg
    mul := z2Mul
    add_assoc := fun a b c => by
      induction a using Quot.ind with | _ a =>
      induction b using Quot.ind with | _ b =>
      induction c using Quot.ind with | _ c =>
      apply Quot.sound; unfold zloc2Rel z2AddRaw; dsimp only
      rw [ofNat_mul_eq, ofNat_mul_eq, ofNat_mul_eq, ofNat_mul_eq, ofNat_mul_eq]
      simp only [Int.add_mul, Int.mul_assoc, Int.add_assoc]
      congr 1
      congr 1 <;> ac_rfl
    zero_add := fun a => by
      induction a using Quot.ind with | _ a =>
      apply Quot.sound; unfold zloc2Rel z2AddRaw z2ZeroRaw; dsimp only
      rw [ofNat_one_eq]
      simp only [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]
    add_comm := fun a b => by
      induction a using Quot.ind with | _ a =>
      induction b using Quot.ind with | _ b =>
      apply Quot.sound; unfold zloc2Rel z2AddRaw; dsimp only
      rw [Int.add_comm, Nat.mul_comm]
    add_neg_cancel := fun a => by
      induction a using Quot.ind with | _ a =>
      apply Quot.sound; unfold zloc2Rel z2AddRaw z2NegRaw z2ZeroRaw; dsimp only
      rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
    mul_assoc := fun a b c => by
      induction a using Quot.ind with | _ a =>
      induction b using Quot.ind with | _ b =>
      induction c using Quot.ind with | _ c =>
      apply Quot.sound; unfold zloc2Rel z2MulRaw; dsimp only
      rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]
    one_mul := fun a => by
      induction a using Quot.ind with | _ a =>
      apply Quot.sound; unfold zloc2Rel z2MulRaw z2OneRaw; dsimp only
      simp only [Int.one_mul, Nat.one_mul]
    mul_comm := fun a b => by
      induction a using Quot.ind with | _ a =>
      induction b using Quot.ind with | _ b =>
      apply Quot.sound; unfold zloc2Rel z2MulRaw; dsimp only
      rw [Int.mul_comm a.num b.num, Nat.mul_comm a.den b.den]
    left_distrib := fun a b c => by
      induction a using Quot.ind with | _ a =>
      induction b using Quot.ind with | _ b =>
      induction c using Quot.ind with | _ c =>
      apply Quot.sound; unfold zloc2Rel z2AddRaw z2MulRaw; dsimp only
      rw [ofNat_mul_eq, ofNat_mul_eq, ofNat_mul_eq, ofNat_mul_eq, ofNat_mul_eq]
      simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
      have h1 : a.num * (b.num * (Int.ofNat c.den * (Int.ofNat a.den * (Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den))))) =
          a.num * (b.num * (Int.ofNat a.den * (Int.ofNat c.den * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den))))) := by ac_rfl
      have h2 : a.num * (c.num * (Int.ofNat b.den * (Int.ofNat a.den * (Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den))))) =
          a.num * (c.num * (Int.ofNat a.den * (Int.ofNat b.den * (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den))))) := by ac_rfl
      rw [h1, h2]
    zero_ne_one := fun h => by
      have hr := (quot_eq_iff zloc2Rel_refl zloc2Rel_symm zloc2Rel_trans).mp h
      unfold zloc2Rel z2ZeroRaw z2OneRaw at hr; dsimp only at hr
      rw [ofNat_one_eq] at hr
      simp only [Int.zero_mul, Int.one_mul] at hr; cases hr
    no_zero_div := fun a b hab => by
      induction a using Quot.ind with | _ a =>
      induction b using Quot.ind with | _ b =>
      have hr := (quot_eq_iff zloc2Rel_refl zloc2Rel_symm zloc2Rel_trans).mp hab
      unfold zloc2Rel z2MulRaw z2ZeroRaw at hr; dsimp only at hr
      rw [ofNat_one_eq, Int.mul_one, Int.zero_mul] at hr
      rcases Int.mul_eq_zero.mp hr with ha | hb
      · left; apply Quot.sound; unfold zloc2Rel z2ZeroRaw; dsimp only; rw [ha]; simp only [Int.zero_mul]
      · right; apply Quot.sound; unfold zloc2Rel z2ZeroRaw; dsimp only; rw [hb]; simp only [Int.zero_mul]
    pi := Quot.mk zloc2Rel z2PiRaw
    pi_ne_zero := fun h => by
      have hr := (quot_eq_iff zloc2Rel_refl zloc2Rel_symm zloc2Rel_trans).mp h
      unfold zloc2Rel z2PiRaw z2ZeroRaw at hr; dsimp only at hr
      rw [ofNat_one_eq, Int.mul_one, Int.zero_mul] at hr; cases hr
    pi_not_unit := fun ⟨q, hq⟩ => by
      induction q using Quot.ind with | _ q =>
      have hr := (quot_eq_iff zloc2Rel_refl zloc2Rel_symm zloc2Rel_trans).mp hq
      unfold zloc2Rel z2MulRaw z2PiRaw z2OneRaw at hr; dsimp only at hr
      rw [ofNat_one_eq, Int.mul_one, Int.one_mul, Nat.one_mul, Int.ofNat_eq_natCast] at hr
      have hodd := q.den_odd
      omega
    val_decomp := fun x hx => by
      induction x using Quot.ind with | _ p =>
      have hp_ne : p.num ≠ 0 := by
        intro h0; apply hx; apply Quot.sound
        unfold zloc2Rel z2ZeroRaw; dsimp only; rw [h0]; simp only [Int.zero_mul]
      have habs_ne : p.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hp_ne
      rcases nat_factor_two p.num.natAbs habs_ne with ⟨v, k, hk_odd, hk_eq⟩
      by_cases hpos : 0 ≤ p.num
      · let u : ZLoc2 := Quot.mk zloc2Rel ⟨Int.ofNat k, p.den, p.den_odd⟩
        let uinv : ZLoc2 := Quot.mk zloc2Rel ⟨Int.ofNat p.den, k, hk_odd⟩
        refine ⟨v, u, uinv, Quot.sound (by
          unfold zloc2Rel z2MulRaw z2OneRaw; dsimp only
          rw [ofNat_mul_eq, ofNat_one_eq, Int.mul_one, Int.one_mul, Int.mul_comm]), ?_⟩
        exact Eq.trans (Quot.sound (by
          unfold zloc2Rel z2MulRaw; dsimp only
          rw [Nat.mul_one, Int.mul_comm (Int.ofNat k), ← ofNat_mul_eq, ← hk_eq]
          have hnat : Int.ofNat p.num.natAbs = p.num := by
            rw [Int.ofNat_eq_natCast]; omega
          rw [hnat])) (congrArg (z2Mul u) (z2Pi_pow v).symm)
      · let u : ZLoc2 := Quot.mk zloc2Rel ⟨-Int.ofNat k, p.den, p.den_odd⟩
        let uinv : ZLoc2 := Quot.mk zloc2Rel ⟨-Int.ofNat p.den, k, hk_odd⟩
        refine ⟨v, u, uinv, Quot.sound (by
          unfold zloc2Rel z2MulRaw z2OneRaw; dsimp only
          rw [Int.neg_mul_neg, ofNat_mul_eq, ofNat_one_eq, Int.mul_one, Int.one_mul, Int.mul_comm]), ?_⟩
        exact Eq.trans (Quot.sound (by
          unfold zloc2Rel z2MulRaw; dsimp only
          rw [Nat.mul_one, Int.neg_mul, Int.mul_comm (Int.ofNat k), ← ofNat_mul_eq, ← hk_eq]
          have hnat : -Int.ofNat p.num.natAbs = p.num := by
            rw [Int.ofNat_eq_natCast]; omega
          rw [hnat])) (congrArg (z2Mul u) (z2Pi_pow v).symm)
  }, rfl⟩

private theorem part3b_enriques_obstruction {R Lk LK : Type} (D : DVRData R)
    (Fk : FieldData Lk) (fk : R → Lk) (hfk : IsResHom D Fk fk)
    (FK : FieldData LK) (fK : R → LK) (hfK : IsFracHom D FK fK)
    (P : FreeDVRComplex D 2)
    (hK0 : HasCohomDimAlong D FK fK P 0 1)
    (hK1 : HasCohomDimAlong D FK fK P 1 0)
    (hK2 : HasCohomDimAlong D FK fK P 2 0)
    (hk0 : HasCohomDimAlong D Fk fk P 0 1)
    (hk1 : HasCohomDimAlong D Fk fk P 1 1)
    (hk2 : HasCohomDimAlong D Fk fk P 2 1) :
    IsTorsionFree D (cohomMod (freeComplexToFlat D P) 1) ∧
    ¬ (∀ x y, locMap D (cohomMod (freeComplexToFlat D P) 2) x =
              locMap D (cohomMod (freeComplexToFlat D P) 2) y → x = y) := by
  rcases part2b_jump_and_criteria D Fk fk hfk FK fK hfK 2 P with
    ⟨hEta, hS, t, hhK, hhk, huniqK, huniqk, ht0, _, hjump, _, _, htf_iff, _, _, _⟩
  have hE0 : hEta 0 = 1 := huniqK 0 (hEta 0) 1 (hhK 0) hK0
  have hE1 : hEta 1 = 0 := huniqK 1 (hEta 1) 0 (hhK 1) hK1
  have _hE2 : hEta 2 = 0 := huniqK 2 (hEta 2) 0 (hhK 2) hK2
  have hS0 : hS 0 = 1 := huniqk 0 (hS 0) 1 (hhk 0) hk0
  have hS1 : hS 1 = 1 := huniqk 1 (hS 1) 1 (hhk 1) hk1
  have _hS2 : hS 2 = 1 := huniqk 2 (hS 2) 1 (hhk 2) hk2
  have hj0 := hjump 0
  rw [hS0, hE0, ht0] at hj0
  change 1 = 1 + 0 + t 1 at hj0
  have ht1 : t 1 = 0 := by omega
  have hj1 := hjump 1
  rw [hS1, hE1, ht1] at hj1
  change 1 = 0 + 0 + t 2 at hj1
  have ht2 : t 2 = 1 := by omega
  refine ⟨(htf_iff 1).mpr ht1, ?_⟩
  intro hinj
  have htf2 := (part1a_torsion_equiv D (cohomMod (freeComplexToFlat D P) 2)).1.mp hinj
  have ht2z := (htf_iff 2).mp htf2
  omega

private theorem hasCohomDim_zero_from_snf {R L : Type} (D : DVRData R) (F : FieldData L) (f : R → L)
    {N : Nat} (P : FreeDVRComplex D N) (r0 : Nat)
    (hCur : ∃ (U : Fin (P.rank 1) → Fin (P.rank 1) → L) (V : Fin (P.rank 0) → Fin (P.rank 0) → L),
      IsFieldInvertible F U ∧ IsFieldInvertible F V ∧ r0 ≤ P.rank 1 ∧ r0 ≤ P.rank 0 ∧
      fieldMatMul F (fieldMatMul F U (mapMat f (P.diff 0))) V =
        fieldStdDiag F (P.rank 1) (P.rank 0) r0) :
    HasCohomDimAlong D F f P 0 (P.rank 0 - r0) := by
  rcases hCur with ⟨Uc, Vc, hUc, hVc, hrc1, hrc2, hDc⟩
  have hBA : fieldMatMul F (mapMat f (P.diff 0)) (fun (_ : Fin (P.rank 0)) (j : Fin 0) => Fin.elim0 j) = fun _ _ => F.zero :=
    funext (fun _ => funext (fun j => Fin.elim0 j))
  have hA0 : fieldMatMul F (fieldMatMul F (fieldMatId F (P.rank 0)) (fun (_ : Fin (P.rank 0)) (j : Fin 0) => Fin.elim0 j)) (fieldMatId F 0) =
      fieldStdDiag F (P.rank 0) 0 0 := funext (fun _ => funext (fun j => Fin.elim0 j))
  have hq := (hasQuotDim_of_ranks F hBA (isFieldInvertible_id F (P.rank 0)) (isFieldInvertible_id F 0)
    (Nat.zero_le _) (Nat.le_refl 0) hA0 hUc hVc hrc1 hrc2 hDc).2
  simpa only [HasCohomDimAlong, Nat.sub_zero] using hq

private theorem hasCohomDim_succ_from_snf {R L : Type} (D : DVRData R) (F : FieldData L) (f : R → L)
    (hf0 : f D.zero = F.zero) (hfadd : ∀ a b, f (D.add a b) = F.add (f a) (f b))
    (hfmul : ∀ a b, f (D.mul a b) = F.mul (f a) (f b))
    {N : Nat} (P : FreeDVRComplex D N) (k rPrev rCur : Nat)
    (hPrev : ∃ (U : Fin (P.rank (k + 1)) → Fin (P.rank (k + 1)) → L) (V : Fin (P.rank k) → Fin (P.rank k) → L),
      IsFieldInvertible F U ∧ IsFieldInvertible F V ∧ rPrev ≤ P.rank (k + 1) ∧ rPrev ≤ P.rank k ∧
      fieldMatMul F (fieldMatMul F U (mapMat f (P.diff k))) V =
        fieldStdDiag F (P.rank (k + 1)) (P.rank k) rPrev)
    (hCur : ∃ (U : Fin (P.rank (k + 2)) → Fin (P.rank (k + 2)) → L) (V : Fin (P.rank (k + 1)) → Fin (P.rank (k + 1)) → L),
      IsFieldInvertible F U ∧ IsFieldInvertible F V ∧ rCur ≤ P.rank (k + 2) ∧ rCur ≤ P.rank (k + 1) ∧
      fieldMatMul F (fieldMatMul F U (mapMat f (P.diff (k + 1)))) V =
        fieldStdDiag F (P.rank (k + 2)) (P.rank (k + 1)) rCur) :
    HasCohomDimAlong D F f P (k + 1) (P.rank (k + 1) - rPrev - rCur) := by
  rcases hPrev with ⟨Up, Vp, hUp, hVp, hrp1, hrp2, hDp⟩
  rcases hCur with ⟨Uc, Vc, hUc, hVc, hrc1, hrc2, hDc⟩
  have hBA : fieldMatMul F (mapMat f (P.diff (k + 1))) (mapMat f (P.diff k)) = fun _ _ => F.zero := by
    rw [← mapMat_mul D F f hf0 hfadd hfmul, P.diff_sq k]
    funext _ _; unfold mapMat; exact hf0
  exact (hasQuotDim_of_ranks F hBA hUp hVp hrp1 hrp2 hDp hUc hVc hrc1 hrc2 hDc).2

private theorem part3c_concrete_counterexamples (D2 : DVRData ZLoc2)
    {Lk LK : Type}
    (Fk : FieldData Lk) (fk : ZLoc2 → Lk) (hfk : IsResHom D2 Fk fk)
    (FK : FieldData LK) (fK : ZLoc2 → LK) (hfK : IsFracHom D2 FK fK) :
    (∃ P : FreeDVRComplex D2 2,
      HasCohomDimAlong D2 FK fK P 0 1 ∧ HasCohomDimAlong D2 FK fK P 1 0 ∧ HasCohomDimAlong D2 FK fK P 2 0 ∧
      HasCohomDimAlong D2 Fk fk P 0 1 ∧ HasCohomDimAlong D2 Fk fk P 1 1 ∧ HasCohomDimAlong D2 Fk fk P 2 1 ∧
      ¬ (∀ x y, locMap D2 (cohomMod (freeComplexToFlat D2 P) 2) x =
                locMap D2 (cohomMod (freeComplexToFlat D2 P) 2) y → x = y)) ∧
    (∃ P : FreeDVRComplex D2 1,
      HasCohomDimAlong D2 FK fK P 0 1 ∧ HasCohomDimAlong D2 FK fK P 1 1 ∧
      HasCohomDimAlong D2 Fk fk P 0 2 ∧ HasCohomDimAlong D2 Fk fk P 1 2 ∧
      ¬ (∀ x y, locMap D2 (cohomMod (freeComplexToFlat D2 P) 1) x =
                locMap D2 (cohomMod (freeComplexToFlat D2 P) 1) y → x = y)) := by
  have hzero_std : ∀ {L : Type} (F : FieldData L) (m n : Nat),
      ∃ (U : Fin m → Fin m → L) (V : Fin n → Fin n → L),
        IsFieldInvertible F U ∧ IsFieldInvertible F V ∧ 0 ≤ m ∧ 0 ≤ n ∧
        fieldMatMul F (fieldMatMul F U (fun (_ : Fin m) (_ : Fin n) => F.zero)) V =
          fieldStdDiag F m n 0 := by
    intro L F m n
    refine ⟨fieldMatId F m, fieldMatId F n, isFieldInvertible_id F m, isFieldInvertible_id F n,
      Nat.zero_le m, Nat.zero_le n, ?_⟩
    rw [fieldMatMul_id_left, fieldMatMul_id_right]
    funext i j; unfold fieldStdDiag; rw [if_neg (by omega)]
  constructor
  · -- Counterexample 1: Enriques-lift complex P : 0 -> Z_(2) --0--> Z_(2) --pi--> Z_(2) -> 0
    let P : FreeDVRComplex D2 2 := {
      rank := fun i => if i ≤ 2 then 1 else 0
      diff := fun k _ _ => if k = 1 then D2.pi else D2.zero
      diff_sq := fun k => by
        funext i j; unfold dvrMatMul
        apply dvr_finSum_zero; intro l
        by_cases hk : k = 1
        · subst hk; simp only [Nat.add_eq_left, Nat.one_ne_zero, ↓reduceIte, dvr_zero_mul]
        · rw [if_neg hk, dvr_mul_zero]
      rank_zero_above := fun i hi => if_neg (by omega)
    }
    have hP0 : ∀ {L : Type} (F : FieldData L) (f : ZLoc2 → L), f D2.zero = F.zero →
        mapMat f (P.diff 0) = fun _ _ => F.zero := fun F f hf0 =>
      funext (fun _ => funext (fun _ => by unfold mapMat; exact hf0))
    have hP2 : ∀ {L : Type} (F : FieldData L) (f : ZLoc2 → L), f D2.zero = F.zero →
        mapMat f (P.diff 2) = fun _ _ => F.zero := fun F f hf0 =>
      funext (fun _ => funext (fun _ => by unfold mapMat; exact hf0))
    have hP1K : ∃ (U : Fin (P.rank 2) → Fin (P.rank 2) → LK) (V : Fin (P.rank 1) → Fin (P.rank 1) → LK),
        IsFieldInvertible FK U ∧ IsFieldInvertible FK V ∧ 1 ≤ P.rank 2 ∧ 1 ≤ P.rank 1 ∧
        fieldMatMul FK (fieldMatMul FK U (mapMat fK (P.diff 1))) V = fieldStdDiag FK (P.rank 2) (P.rank 1) 1 := by
      have hsnf1 : ∀ (i : Fin (P.rank 2)) (j : Fin (P.rank 1)),
          dvrMatMul D2 (dvrMatMul D2 (dvrMatId D2 (P.rank 2)) (P.diff 1)) (dvrMatId D2 (P.rank 1)) i j =
            if h : i.val = j.val ∧ i.val < 1 then dvrPiPow D2 ((fun _ : Fin 1 => 1) ⟨i.val, h.2⟩) else D2.zero := by
        intro i j
        rw [dvrMatMul_id_left, dvrMatMul_id_right]
        have hi0 : i.val = 0 := by have h := i.isLt; change i.val < 1 at h; omega
        have hj0 : j.val = 0 := by have h := j.isLt; change j.val < 1 at h; omega
        rw [dif_pos ⟨by omega, by omega⟩]
        dsimp only [P, dvrPiPow, mulPow]
        rw [if_pos rfl, D2.one_mul]
      rcases snf_to_frac_std D2 FK fK hfK (M := P.diff 1) (r := 1) (e := fun _ : Fin 1 => 1)
          (isDVRInvertible_id D2 (P.rank 2)) (isDVRInvertible_id D2 (P.rank 1)) hsnf1 with
        ⟨UK, VK, hUK, hVK, hDK⟩
      exact ⟨UK, VK, hUK, hVK, Nat.le_refl 1, Nat.le_refl 1, hDK⟩
    have hP1k : mapMat fk (P.diff 1) = fun _ _ => Fk.zero :=
      funext (fun _ => funext (fun _ => by
        unfold mapMat; dsimp only [P]; rw [if_pos rfl]
        exact (hfk.2.2.2.2 D2.pi).mpr ⟨D2.one, (dvr_mul_one D2 D2.pi).symm⟩))
    have hK0 : HasCohomDimAlong D2 FK fK P 0 1 :=
      hasCohomDim_zero_from_snf D2 FK fK P 0
        (by rw [hP0 FK fK hfK.1]; exact hzero_std FK (P.rank 1) (P.rank 0))
    have hK1 : HasCohomDimAlong D2 FK fK P 1 0 :=
      hasCohomDim_succ_from_snf D2 FK fK hfK.1 hfK.2.2.1 hfK.2.2.2.1 P 0 0 1
        (by rw [hP0 FK fK hfK.1]; exact hzero_std FK (P.rank 1) (P.rank 0)) hP1K
    have hK2 : HasCohomDimAlong D2 FK fK P 2 0 :=
      hasCohomDim_succ_from_snf D2 FK fK hfK.1 hfK.2.2.1 hfK.2.2.2.1 P 1 1 0
        hP1K (by rw [hP2 FK fK hfK.1]; exact hzero_std FK (P.rank 3) (P.rank 2))
    have hk0 : HasCohomDimAlong D2 Fk fk P 0 1 :=
      hasCohomDim_zero_from_snf D2 Fk fk P 0
        (by rw [hP0 Fk fk hfk.1]; exact hzero_std Fk (P.rank 1) (P.rank 0))
    have hk1 : HasCohomDimAlong D2 Fk fk P 1 1 :=
      hasCohomDim_succ_from_snf D2 Fk fk hfk.1 hfk.2.2.1 hfk.2.2.2.1 P 0 0 0
        (by rw [hP0 Fk fk hfk.1]; exact hzero_std Fk (P.rank 1) (P.rank 0))
        (by rw [hP1k]; exact hzero_std Fk (P.rank 2) (P.rank 1))
    have hk2 : HasCohomDimAlong D2 Fk fk P 2 1 :=
      hasCohomDim_succ_from_snf D2 Fk fk hfk.1 hfk.2.2.1 hfk.2.2.2.1 P 1 0 0
        (by rw [hP1k]; exact hzero_std Fk (P.rank 2) (P.rank 1))
        (by rw [hP2 Fk fk hfk.1]; exact hzero_std Fk (P.rank 3) (P.rank 2))
    exact ⟨P, hK0, hK1, hK2, hk0, hk1, hk2,
      (part3b_enriques_obstruction D2 Fk fk hfk FK fK hfK P hK0 hK1 hK2 hk0 hk1 hk2).2⟩
  · -- Counterexample 2: Multiple-fiber complex Q : 0 -> Z_(2)^2 --diag(pi,0)--> Z_(2)^2 -> 0
    let Q : FreeDVRComplex D2 1 := {
      rank := fun i => if i ≤ 1 then 2 else 0
      diff := fun k i j => if k = 0 ∧ i.val = 0 ∧ j.val = 0 then D2.pi else D2.zero
      diff_sq := fun k => by
        funext i j
        have hi : i.val < 0 := by
          have h0 : (if k + 1 + 1 ≤ 1 then 2 else 0) = 0 := if_neg (by omega)
          exact Nat.lt_of_lt_of_eq i.isLt h0
        exact absurd hi (Nat.not_lt_zero _)
      rank_zero_above := fun i hi => if_neg (by omega)
    }
    have hQ1 : ∀ {L : Type} (F : FieldData L) (f : ZLoc2 → L),
        mapMat f (Q.diff 1) = fun _ _ => F.zero := fun F f =>
      funext (fun i => Fin.elim0 i)
    have hQ0K : ∃ (U : Fin (Q.rank 1) → Fin (Q.rank 1) → LK) (V : Fin (Q.rank 0) → Fin (Q.rank 0) → LK),
        IsFieldInvertible FK U ∧ IsFieldInvertible FK V ∧ 1 ≤ Q.rank 1 ∧ 1 ≤ Q.rank 0 ∧
        fieldMatMul FK (fieldMatMul FK U (mapMat fK (Q.diff 0))) V = fieldStdDiag FK (Q.rank 1) (Q.rank 0) 1 := by
      have hsnf0 : ∀ (i : Fin (Q.rank 1)) (j : Fin (Q.rank 0)),
          dvrMatMul D2 (dvrMatMul D2 (dvrMatId D2 (Q.rank 1)) (Q.diff 0)) (dvrMatId D2 (Q.rank 0)) i j =
            if h : i.val = j.val ∧ i.val < 1 then dvrPiPow D2 ((fun _ : Fin 1 => 1) ⟨i.val, h.2⟩) else D2.zero := by
        intro i j
        rw [dvrMatMul_id_left, dvrMatMul_id_right]
        dsimp only [Q]
        by_cases h : i.val = j.val ∧ i.val < 1
        · rw [dif_pos h, if_pos ⟨rfl, by omega, by omega⟩]
          dsimp only [dvrPiPow, mulPow]; rw [D2.one_mul]
        · rw [dif_neg h, if_neg (by omega)]
      rcases snf_to_frac_std D2 FK fK hfK (M := Q.diff 0) (r := 1) (e := fun _ : Fin 1 => 1)
          (isDVRInvertible_id D2 (Q.rank 1)) (isDVRInvertible_id D2 (Q.rank 0)) hsnf0 with
        ⟨UK, VK, hUK, hVK, hDK⟩
      exact ⟨UK, VK, hUK, hVK, Nat.le_succ 1, Nat.le_succ 1, hDK⟩
    have hQ0k : mapMat fk (Q.diff 0) = fun _ _ => Fk.zero := by
      funext i j; unfold mapMat; dsimp only [Q]
      by_cases h : i.val = 0 ∧ j.val = 0
      · rw [if_pos ⟨rfl, h⟩]
        exact (hfk.2.2.2.2 D2.pi).mpr ⟨D2.one, (dvr_mul_one D2 D2.pi).symm⟩
      · rw [if_neg (fun hc => h hc.2)]; exact hfk.1
    have hK0 : HasCohomDimAlong D2 FK fK Q 0 1 :=
      hasCohomDim_zero_from_snf D2 FK fK Q 1 hQ0K
    have hK1 : HasCohomDimAlong D2 FK fK Q 1 1 :=
      hasCohomDim_succ_from_snf D2 FK fK hfK.1 hfK.2.2.1 hfK.2.2.2.1 Q 0 1 0
        hQ0K (by rw [hQ1 FK fK]; exact hzero_std FK (Q.rank 2) (Q.rank 1))
    have hk0 : HasCohomDimAlong D2 Fk fk Q 0 2 :=
      hasCohomDim_zero_from_snf D2 Fk fk Q 0
        (by rw [hQ0k]; exact hzero_std Fk (Q.rank 1) (Q.rank 0))
    have hk1 : HasCohomDimAlong D2 Fk fk Q 1 2 :=
      hasCohomDim_succ_from_snf D2 Fk fk hfk.1 hfk.2.2.1 hfk.2.2.2.1 Q 0 0 0
        (by rw [hQ0k]; exact hzero_std Fk (Q.rank 1) (Q.rank 0))
        (by rw [hQ1 Fk fk]; exact hzero_std Fk (Q.rank 2) (Q.rank 1))
    have hnotinj : ¬ (∀ x y, locMap D2 (cohomMod (freeComplexToFlat D2 Q) 1) x =
        locMap D2 (cohomMod (freeComplexToFlat D2 Q) 1) y → x = y) := by
      rcases part2b_jump_and_criteria D2 Fk fk hfk FK fK hfK 1 Q with
        ⟨hEta, hS, t, hhK, hhk, huniqK, huniqk, ht0, _, hjump, _, _, htf_iff, _, _, _⟩
      have hE0 : hEta 0 = 1 := huniqK 0 (hEta 0) 1 (hhK 0) hK0
      have hS0 : hS 0 = 2 := huniqk 0 (hS 0) 2 (hhk 0) hk0
      have hj0 := hjump 0
      rw [hS0, hE0, ht0] at hj0
      change 2 = 1 + 0 + t 1 at hj0
      intro hinj
      have htf1 := (part1a_torsion_equiv D2 (cohomMod (freeComplexToFlat D2 Q) 1)).1.mp hinj
      have ht1z := (htf_iff 1).mp htf1
      omega
    exact ⟨Q, hK0, hK1, hk0, hk1, hnotinj⟩

end OMA.P_mo_269731

theorem OMA.solution : type_of% @OMA.S_mo_269731.main :=
  ⟨OMA.P_mo_269731.part1a_torsion_equiv,
   OMA.P_mo_269731.part1b_flat_complex,
   fun D => ⟨OMA.P_mo_269731.resField_exists D, OMA.P_mo_269731.fracField_exists D, OMA.P_mo_269731.dvr_snf D⟩,
   OMA.P_mo_269731.part2b_jump_and_criteria,
   OMA.P_mo_269731.part3a_zloc2,
   OMA.P_mo_269731.part3b_enriques_obstruction,
   OMA.P_mo_269731.part3c_concrete_counterexamples⟩
