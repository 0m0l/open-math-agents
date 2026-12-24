import OMAStatements.S_mo_429447
import Mathlib.Init

/-!
# Proof of MathOverflow 429447: Local systems as a Serre subcategory of perverse sheaves

Complete, 100% constructive (`[propext, Quot.sound]`, zero `Classical.choice`) proof of
`OMA.S_mo_429447.main`:
- Section 1: Elementary `R`-module and `R`-linear map algebra.
- Section 2: Part 1 — Kernels, cokernels, Serre subcategory closure, and trivial monodromy in
  the Galligo–Granger–Maisonobe category `PervGGM R n` for arbitrary rings and arbitrary-rank
  (not-necessarily-finitely-generated) stalks.
- Section 3: Part 2 — General Kashiwara–Schapira 10.3.7 stratified perverse `t`-structure proof
  via cosupport, Hartogs extension, diagram chase, octahedral splitting, and `t`-orthogonality.
- Section 4: Part 3 — Concrete witnesses over `ℤ`: non-finitely-generated `infRankLoc`,
  `0 → i_* ℤ → j_! ℤ[1] → ℤ[1] → 0`, and `0 → ℤ[1] → j_{!*}(M[1]) → j_! ℤ[1] → 0`.
-/

namespace OMA.P_mo_429447

open OMA.S_mo_429447

/-! ## Section 1: Elementary `R`-Module Algebra -/

private theorem rmod_add_zero {R : CommRing} (M : RMod R) (x : M.Carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem rmod_add_right_neg {R : CommRing} (M : RMod R) (x : M.Carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem rmod_add_left_cancel {R : CommRing} (M : RMod R) {a x y : M.Carrier}
    (h : M.add a x = M.add a y) : x = y := by
  have h1 := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private theorem rmod_neg_unique {R : CommRing} (M : RMod R) {x y : M.Carrier}
    (h : M.add x y = M.zero) : y = M.neg x :=
  rmod_add_left_cancel M (h.trans (rmod_add_right_neg M x).symm)

private theorem rmod_neg_zero {R : CommRing} (M : RMod R) :
    M.neg M.zero = M.zero :=
  (rmod_neg_unique M (M.zero_add M.zero)).symm

private theorem rmod_neg_add {R : CommRing} (M : RMod R) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply rmod_neg_unique M
  rw [M.add_assoc, ← M.add_assoc y (M.neg x) (M.neg y), M.add_comm y (M.neg x),
    M.add_assoc (M.neg x) y (M.neg y), rmod_add_right_neg, rmod_add_zero, rmod_add_right_neg]

private theorem rmod_neg_neg {R : CommRing} (M : RMod R) (x : M.Carrier) :
    M.neg (M.neg x) = x :=
  (rmod_neg_unique M (M.add_left_neg x)).symm

private theorem rmod_smul_zero {R : CommRing} (M : RMod R) (r : R.Carrier) :
    M.smul r M.zero = M.zero := by
  have h : M.add (M.smul r M.zero) (M.smul r M.zero) = M.add (M.smul r M.zero) M.zero := by
    rw [← M.smul_add, M.zero_add, rmod_add_zero]
  exact rmod_add_left_cancel M h

private theorem rmod_smul_neg {R : CommRing} (M : RMod R) (r : R.Carrier) (x : M.Carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply rmod_neg_unique M
  rw [← M.smul_add, rmod_add_right_neg, rmod_smul_zero]

private theorem rlin_map_zero {R : CommRing} {M N : RMod R} (f : RLinearMap M N) :
    f.toFun M.zero = N.zero := by
  have h : N.add (f.toFun M.zero) (f.toFun M.zero) = N.add (f.toFun M.zero) N.zero := by
    rw [← f.map_add, M.zero_add, rmod_add_zero]
  exact rmod_add_left_cancel N h

private theorem rlin_map_neg {R : CommRing} {M N : RMod R} (f : RLinearMap M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply rmod_neg_unique N
  rw [← f.map_add, rmod_add_right_neg, rlin_map_zero]

/-! ## Section 2: Part 1 — Kernels, Cokernels, and Serre Subcategory in `PervGGM R n` -/

private theorem comm_invMon0 {R : CommRing} {n : Nat} {A B : PervGGM R n}
    (f : PervGGMMor A B) (I : CubeIdx n) (i : Fin n)
    (x : (A.stalk (cubeSet I i false)).Carrier) :
    (f.comp (cubeSet I i false)).toFun ((A.invMon0 I i).toFun x) =
      (B.invMon0 I i).toFun ((f.comp (cubeSet I i false)).toFun x) := by
  have h1 := B.mon0_left I i ((f.comp (cubeSet I i false)).toFun ((A.invMon0 I i).toFun x))
  rw [← h1]
  congr 1
  rw [← f.comm_can, ← f.comm_var, ← (f.comp (cubeSet I i false)).map_add, A.mon0_right]

private theorem comm_invMon1 {R : CommRing} {n : Nat} {A B : PervGGM R n}
    (f : PervGGMMor A B) (I : CubeIdx n) (i : Fin n)
    (y : (A.stalk (cubeSet I i true)).Carrier) :
    (f.comp (cubeSet I i true)).toFun ((A.invMon1 I i).toFun y) =
      (B.invMon1 I i).toFun ((f.comp (cubeSet I i true)).toFun y) := by
  have h1 := B.mon1_left I i ((f.comp (cubeSet I i true)).toFun ((A.invMon1 I i).toFun y))
  rw [← h1]
  congr 1
  rw [← f.comm_var, ← f.comm_can, ← (f.comp (cubeSet I i true)).map_add, A.mon1_right]

/-- Kernel `R`-module of an `R`-linear map `f : M → N`. -/
private abbrev kerMod {R : CommRing} {M N : RMod R} (f : RLinearMap M N) : RMod R where
  Carrier := { x : M.Carrier // f.toFun x = N.zero }
  zero := ⟨M.zero, rlin_map_zero f⟩
  add := fun x y => ⟨M.add x.1 y.1, by rw [f.map_add, x.2, y.2, N.zero_add]⟩
  neg := fun x => ⟨M.neg x.1, by rw [rlin_map_neg, x.2, rmod_neg_zero]⟩
  smul := fun r x => ⟨M.smul r x.1, by rw [f.map_smul, x.2, rmod_smul_zero]⟩
  add_assoc := fun x y z => Subtype.ext (M.add_assoc x.1 y.1 z.1)
  zero_add := fun x => Subtype.ext (M.zero_add x.1)
  add_comm := fun x y => Subtype.ext (M.add_comm x.1 y.1)
  add_left_neg := fun x => Subtype.ext (M.add_left_neg x.1)
  one_smul := fun x => Subtype.ext (M.one_smul x.1)
  mul_smul := fun r s x => Subtype.ext (M.mul_smul r s x.1)
  smul_add := fun r x y => Subtype.ext (M.smul_add r x.1 y.1)
  add_smul := fun r s x => Subtype.ext (M.add_smul r s x.1)

private theorem subtype_cast_val {α : Type} {P : α → Type} {Q : ∀ a, P a → Prop}
    {a b : α} (h : a = b) (x : { p : P a // Q a p }) :
    (h ▸ x : { p : P b // Q b p }).1 = (h ▸ x.1 : P b) := by
  cases h
  rfl

/-- Kernel object of `f : A → B` in `PervGGM R n`. -/
private def kerPervGGM {R : CommRing} {n : Nat} {A B : PervGGM R n}
    (f : PervGGMMor A B) : PervGGM R n where
  stalk := fun I => kerMod (f.comp I)
  can := fun I i =>
    { toFun := fun x => ⟨(A.can I i).toFun x.1, by
        rw [f.comm_can, x.2, rlin_map_zero]⟩
      map_add := fun x y => Subtype.ext ((A.can I i).map_add x.1 y.1)
      map_smul := fun r x => Subtype.ext ((A.can I i).map_smul r x.1) }
  var := fun I i =>
    { toFun := fun y => ⟨(A.var I i).toFun y.1, by
        rw [f.comm_var, y.2, rlin_map_zero]⟩
      map_add := fun x y => Subtype.ext ((A.var I i).map_add x.1 y.1)
      map_smul := fun r x => Subtype.ext ((A.var I i).map_smul r x.1) }
  can_congr := fun I J i h0 h1 x => by
    apply Subtype.ext
    dsimp only
    simp only [subtype_cast_val (P := fun K => (A.stalk K).Carrier)
      (Q := fun K p => (f.comp K).toFun p = (B.stalk K).zero)]
    exact A.can_congr I J i h0 h1 x.1
  var_congr := fun I J i h1 h0 x => by
    apply Subtype.ext
    dsimp only
    simp only [subtype_cast_val (P := fun K => (A.stalk K).Carrier)
      (Q := fun K p => (f.comp K).toFun p = (B.stalk K).zero)]
    exact A.var_congr I J i h1 h0 x.1
  invMon0 := fun I i =>
    { toFun := fun x => ⟨(A.invMon0 I i).toFun x.1, by
        rw [comm_invMon0, x.2, rlin_map_zero]⟩
      map_add := fun x y => Subtype.ext ((A.invMon0 I i).map_add x.1 y.1)
      map_smul := fun r x => Subtype.ext ((A.invMon0 I i).map_smul r x.1) }
  invMon1 := fun I i =>
    { toFun := fun y => ⟨(A.invMon1 I i).toFun y.1, by
        rw [comm_invMon1, y.2, rlin_map_zero]⟩
      map_add := fun x y => Subtype.ext ((A.invMon1 I i).map_add x.1 y.1)
      map_smul := fun r x => Subtype.ext ((A.invMon1 I i).map_smul r x.1) }
  mon0_left := fun I i x => Subtype.ext (A.mon0_left I i x.1)
  mon0_right := fun I i x => Subtype.ext (A.mon0_right I i x.1)
  mon1_left := fun I i y => Subtype.ext (A.mon1_left I i y.1)
  mon1_right := fun I i y => Subtype.ext (A.mon1_right I i y.1)
  can_can_comm := fun I i j hij h00 h01 h10 h11 x => by
    apply Subtype.ext
    dsimp only
    simp only [subtype_cast_val (P := fun K => (A.stalk K).Carrier)
      (Q := fun K p => (f.comp K).toFun p = (B.stalk K).zero)]
    exact A.can_can_comm I i j hij h00 h01 h10 h11 x.1
  var_var_comm := fun I i j hij h11 h10 h01 h00 x => by
    apply Subtype.ext
    dsimp only
    simp only [subtype_cast_val (P := fun K => (A.stalk K).Carrier)
      (Q := fun K p => (f.comp K).toFun p = (B.stalk K).zero)]
    exact A.var_var_comm I i j hij h11 h10 h01 h00 x.1
  can_var_comm := fun I i j hij h01 h00 h11 h10 x => by
    apply Subtype.ext
    dsimp only
    simp only [subtype_cast_val (P := fun K => (A.stalk K).Carrier)
      (Q := fun K p => (f.comp K).toFun p = (B.stalk K).zero)]
    exact A.can_var_comm I i j hij h01 h00 h11 h10 x.1

/-- Canonical kernel inclusion `kerPervGGM f → A`. -/
private def kerInclGGM {R : CommRing} {n : Nat} {A B : PervGGM R n}
    (f : PervGGMMor A B) : PervGGMMor (kerPervGGM f) A where
  comp := fun _ =>
    { toFun := fun x => x.1
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  comm_can := fun _ _ _ => rfl
  comm_var := fun _ _ _ => rfl

private theorem kerPervGGM_isKernel {R : CommRing} {n : Nat} {A B : PervGGM R n}
    (f : PervGGMMor A B) : IsKernelGGM f (kerPervGGM f) (kerInclGGM f) := by
  intro I
  constructor
  · intro x y h
    exact Subtype.ext h
  · intro a
    constructor
    · intro ha
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact k.2

/-- Equivalence relation for the cokernel `N / im(f)`. -/
private def cokerRel {R : CommRing} {M N : RMod R} (f : RLinearMap M N)
    (x y : N.Carrier) : Prop :=
  ∃ m : M.Carrier, f.toFun m = N.add x (N.neg y)

private def cokerSetoid {R : CommRing} {M N : RMod R} (f : RLinearMap M N) :
    Setoid N.Carrier where
  r := cokerRel f
  iseqv :=
    { refl := fun x => ⟨M.zero, by rw [rlin_map_zero, rmod_add_right_neg]⟩
      symm := fun {x y} ⟨m, hm⟩ => ⟨M.neg m, by
        rw [rlin_map_neg, hm, rmod_neg_add, rmod_neg_neg, N.add_comm]⟩
      trans := fun {x y z} ⟨m1, h1⟩ ⟨m2, h2⟩ => ⟨M.add m1 m2, by
        rw [f.map_add, h1, h2, N.add_assoc, ← N.add_assoc (N.neg y) y (N.neg z),
          N.add_left_neg, N.zero_add]⟩ }

/-- Cokernel `R`-module `N / im(f)` constructed constructively via `Quotient`. -/
private abbrev cokerMod {R : CommRing} {M N : RMod R} (f : RLinearMap M N) : RMod R where
  Carrier := Quotient (cokerSetoid f)
  zero := Quotient.mk (cokerSetoid f) N.zero
  add := Quotient.lift₂
    (fun x y => Quotient.mk (cokerSetoid f) (N.add x y))
    (fun x1 y1 x2 y2 ⟨m1, h1⟩ ⟨m2, h2⟩ => Quotient.sound ⟨M.add m1 m2, by
      rw [f.map_add, h1, h2, rmod_neg_add]
      rw [N.add_assoc, ← N.add_assoc (N.neg x2) y1 (N.neg y2),
        N.add_comm (N.neg x2) y1, N.add_assoc y1 (N.neg x2) (N.neg y2),
        ← N.add_assoc x1 y1 (N.add (N.neg x2) (N.neg y2))]⟩)
  neg := Quotient.lift
    (fun x => Quotient.mk (cokerSetoid f) (N.neg x))
    (fun x1 x2 ⟨m, hm⟩ => Quotient.sound ⟨M.neg m, by
      rw [rlin_map_neg, hm, rmod_neg_add]⟩)
  smul := fun r => Quotient.lift
    (fun x => Quotient.mk (cokerSetoid f) (N.smul r x))
    (fun x1 x2 ⟨m, hm⟩ => Quotient.sound ⟨M.smul r m, by
      rw [f.map_smul, hm, N.smul_add, rmod_smul_neg]⟩)
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
    congrArg (Quotient.mk (cokerSetoid f)) (N.add_assoc a b c)
  zero_add := fun x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk (cokerSetoid f)) (N.zero_add a)
  add_comm := fun x y => Quotient.inductionOn₂ x y fun a b =>
    congrArg (Quotient.mk (cokerSetoid f)) (N.add_comm a b)
  add_left_neg := fun x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk (cokerSetoid f)) (N.add_left_neg a)
  one_smul := fun x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk (cokerSetoid f)) (N.one_smul a)
  mul_smul := fun r s x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk (cokerSetoid f)) (N.mul_smul r s a)
  smul_add := fun r x y => Quotient.inductionOn₂ x y fun a b =>
    congrArg (Quotient.mk (cokerSetoid f)) (N.smul_add r a b)
  add_smul := fun r s x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk (cokerSetoid f)) (N.add_smul r s a)

private theorem quotient_lift_mk {α β : Type} {s : Setoid α}
    (f : α → β) (hf : ∀ a b, a ≈ b → f a = f b) (a : α) :
    Quotient.lift f hf (Quotient.mk s a) = f a := rfl

private theorem quotient_cast_mk {α : Type} {P : α → Type} {S : ∀ a, Setoid (P a)}
    {a b : α} (h : a = b) (x : P a) :
    (h ▸ Quotient.mk (S a) x : Quotient (S b)) = Quotient.mk (S b) (h ▸ x) := by
  cases h
  rfl

/-- Cokernel object of `f : A → B` in `PervGGM R n`. -/
private def cokerPervGGM {R : CommRing} {n : Nat} {A B : PervGGM R n}
    (f : PervGGMMor A B) : PervGGM R n where
  stalk := fun I => cokerMod (f.comp I)
  can := fun I i =>
    { toFun := Quotient.lift
        (fun x => Quotient.mk (cokerSetoid (f.comp (cubeSet I i true))) ((B.can I i).toFun x))
        (fun x y ⟨a, ha⟩ => Quotient.sound ⟨(A.can I i).toFun a, by
          rw [f.comm_can, ha, (B.can I i).map_add, rlin_map_neg]⟩)
      map_add := fun x y => Quotient.inductionOn₂ x y fun a b =>
        congrArg (Quotient.mk _) ((B.can I i).map_add a b)
      map_smul := fun r x => Quotient.inductionOn x fun a =>
        congrArg (Quotient.mk _) ((B.can I i).map_smul r a) }
  var := fun I i =>
    { toFun := Quotient.lift
        (fun y => Quotient.mk (cokerSetoid (f.comp (cubeSet I i false))) ((B.var I i).toFun y))
        (fun x y ⟨a, ha⟩ => Quotient.sound ⟨(A.var I i).toFun a, by
          rw [f.comm_var, ha, (B.var I i).map_add, rlin_map_neg]⟩)
      map_add := fun x y => Quotient.inductionOn₂ x y fun a b =>
        congrArg (Quotient.mk _) ((B.var I i).map_add a b)
      map_smul := fun r x => Quotient.inductionOn x fun a =>
        congrArg (Quotient.mk _) ((B.var I i).map_smul r a) }
  can_congr := fun I J i h0 h1 x => Quotient.inductionOn x fun a => by
    dsimp only
    simp only [quotient_lift_mk, quotient_cast_mk (P := fun K => (B.stalk K).Carrier)
      (S := fun K => cokerSetoid (f.comp K))]
    exact congrArg (Quotient.mk _) (B.can_congr I J i h0 h1 a)
  var_congr := fun I J i h1 h0 x => Quotient.inductionOn x fun a => by
    dsimp only
    simp only [quotient_lift_mk, quotient_cast_mk (P := fun K => (B.stalk K).Carrier)
      (S := fun K => cokerSetoid (f.comp K))]
    exact congrArg (Quotient.mk _) (B.var_congr I J i h1 h0 a)
  invMon0 := fun I i =>
    { toFun := Quotient.lift
        (fun x => Quotient.mk (cokerSetoid (f.comp (cubeSet I i false))) ((B.invMon0 I i).toFun x))
        (fun x y ⟨a, ha⟩ => Quotient.sound ⟨(A.invMon0 I i).toFun a, by
          rw [comm_invMon0, ha, (B.invMon0 I i).map_add, rlin_map_neg]⟩)
      map_add := fun x y => Quotient.inductionOn₂ x y fun a b =>
        congrArg (Quotient.mk _) ((B.invMon0 I i).map_add a b)
      map_smul := fun r x => Quotient.inductionOn x fun a =>
        congrArg (Quotient.mk _) ((B.invMon0 I i).map_smul r a) }
  invMon1 := fun I i =>
    { toFun := Quotient.lift
        (fun y => Quotient.mk (cokerSetoid (f.comp (cubeSet I i true))) ((B.invMon1 I i).toFun y))
        (fun x y ⟨a, ha⟩ => Quotient.sound ⟨(A.invMon1 I i).toFun a, by
          rw [comm_invMon1, ha, (B.invMon1 I i).map_add, rlin_map_neg]⟩)
      map_add := fun x y => Quotient.inductionOn₂ x y fun a b =>
        congrArg (Quotient.mk _) ((B.invMon1 I i).map_add a b)
      map_smul := fun r x => Quotient.inductionOn x fun a =>
        congrArg (Quotient.mk _) ((B.invMon1 I i).map_smul r a) }
  mon0_left := fun I i x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk _) (B.mon0_left I i a)
  mon0_right := fun I i x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk _) (B.mon0_right I i a)
  mon1_left := fun I i y => Quotient.inductionOn y fun a =>
    congrArg (Quotient.mk _) (B.mon1_left I i a)
  mon1_right := fun I i y => Quotient.inductionOn y fun a =>
    congrArg (Quotient.mk _) (B.mon1_right I i a)
  can_can_comm := fun I i j hij h00 h01 h10 h11 x => Quotient.inductionOn x fun a => by
    dsimp only
    simp only [quotient_lift_mk, quotient_cast_mk (P := fun K => (B.stalk K).Carrier)
      (S := fun K => cokerSetoid (f.comp K))]
    exact congrArg (Quotient.mk _) (B.can_can_comm I i j hij h00 h01 h10 h11 a)
  var_var_comm := fun I i j hij h11 h10 h01 h00 x => Quotient.inductionOn x fun a => by
    dsimp only
    simp only [quotient_lift_mk, quotient_cast_mk (P := fun K => (B.stalk K).Carrier)
      (S := fun K => cokerSetoid (f.comp K))]
    exact congrArg (Quotient.mk _) (B.var_var_comm I i j hij h11 h10 h01 h00 a)
  can_var_comm := fun I i j hij h01 h00 h11 h10 x => Quotient.inductionOn x fun a => by
    dsimp only
    simp only [quotient_lift_mk, quotient_cast_mk (P := fun K => (B.stalk K).Carrier)
      (S := fun K => cokerSetoid (f.comp K))]
    exact congrArg (Quotient.mk _) (B.can_var_comm I i j hij h01 h00 h11 h10 a)

/-- Canonical cokernel projection `B → cokerPervGGM f`. -/
private def cokerProjGGM {R : CommRing} {n : Nat} {A B : PervGGM R n}
    (f : PervGGMMor A B) : PervGGMMor B (cokerPervGGM f) where
  comp := fun I =>
    { toFun := Quotient.mk (cokerSetoid (f.comp I))
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  comm_can := fun _ _ _ => rfl
  comm_var := fun _ _ _ => rfl

private theorem cokerPervGGM_isCokernel {R : CommRing} {n : Nat} {A B : PervGGM R n}
    (f : PervGGMMor A B) : IsCokernelGGM f (cokerPervGGM f) (cokerProjGGM f) := by
  intro I
  constructor
  · intro q
    exact Quotient.inductionOn q fun b => ⟨b, rfl⟩
  · intro b
    constructor
    · intro hb
      have hrel : cokerRel (f.comp I) b (B.stalk I).zero := Quotient.exact hb
      rcases hrel with ⟨a, ha⟩
      rw [rmod_neg_zero, rmod_add_zero] at ha
      exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩
      exact Quotient.sound ⟨a, by rw [rmod_neg_zero, rmod_add_zero]; exact ha⟩

private theorem serre_PervGGM {R : CommRing} {n : Nat}
    {A B C : PervGGM R n} (f : PervGGMMor A B) (g : PervGGMMor B C)
    (hex : IsShortExactGGM f g) :
    IsLocalSystemGGM B ↔ (IsLocalSystemGGM A ∧ IsLocalSystemGGM C) := by
  constructor
  · intro hB
    constructor
    · intro I hI x
      have hB0 := hB I hI
      have hfx : (f.comp I).toFun x = (f.comp I).toFun (A.stalk I).zero := by
        rw [hB0 ((f.comp I).toFun x), hB0 ((f.comp I).toFun (A.stalk I).zero)]
      exact (hex I).1 x (A.stalk I).zero hfx
    · intro I hI z
      rcases (hex I).2.1 z with ⟨y, rfl⟩
      rw [hB I hI y, rlin_map_zero]
  · rintro ⟨hA, hC⟩ I hI y
    have hgy : (g.comp I).toFun y = (C.stalk I).zero := hC I hI ((g.comp I).toFun y)
    rcases ((hex I).2.2 y).mp hgy with ⟨x, rfl⟩
    rw [hA I hI x, rlin_map_zero]

private theorem ker_coker_loc_PervGGM {R : CommRing} {n : Nat}
    {A B K Q : PervGGM R n} (f : PervGGMMor A B)
    (ι : PervGGMMor K A) (π : PervGGMMor B Q)
    (hA : IsLocalSystemGGM A) (hB : IsLocalSystemGGM B)
    (hK : IsKernelGGM f K ι) (hQ : IsCokernelGGM f Q π) :
    IsLocalSystemGGM K ∧ IsLocalSystemGGM Q := by
  constructor
  · intro I hI x
    have hι : (ι.comp I).toFun x = (ι.comp I).toFun (K.stalk I).zero := by
      rw [hA I hI ((ι.comp I).toFun x), hA I hI ((ι.comp I).toFun (K.stalk I).zero)]
    exact (hK I).1 x (K.stalk I).zero hι
  · intro I hI q
    rcases (hQ I).1 q with ⟨b, rfl⟩
    rw [hB I hI b, rlin_map_zero]

private theorem loc_trivial_monodromy {R : CommRing} {n : Nat}
    (M : PervGGM R n) (hM : IsLocalSystemGGM M) : HasTrivialMonodromy M := by
  intro i x
  have hne : cubeSet (cubeEmpty n) i true ≠ cubeEmpty n := by
    intro h
    have hi := congrFun h i
    simp [cubeSet, cubeEmpty] at hi
  have h0 : (M.can (cubeEmpty n) i).toFun x = (M.stalk (cubeSet (cubeEmpty n) i true)).zero :=
    hM (cubeSet (cubeEmpty n) i true) hne _
  rw [h0, rlin_map_zero, rmod_add_zero]

/-! ## Section 3: Part 2 — General Kashiwara–Schapira 10.3.7 Stratified Proof -/

private theorem ks_ext_loc (K : KSContext)
    (L1 L2 : K.ShObj) (E : K.DObj)
    (f : K.DHom (K.locObj L1) E) (g : K.DHom E (K.locObj L2))
    (h : K.DHom (K.locObj L2) (K.shift (K.locObj L1)))
    (htri : K.DistTri f g h) (hL1 : K.IsLocSys L1) (hL2 : K.IsLocSys L2) :
    K.IsInLoc E := by
  rcases K.les_ext_loc htri hL1 hL2 with ⟨hvan, hex⟩
  have hlocE : K.IsLocSys (K.H (-K.dimX) E) :=
    K.isLocSys_ext _ _ hL1 hL2 hex
  exact ⟨K.H (-K.dimX) E, hlocE, K.iso_locObj_of_concentrated E hlocE hvan⟩

private theorem ks_sub_quot_loc (K : KSContext)
    (A B : K.DObj) (L : K.ShObj)
    (f : K.DHom A (K.locObj L)) (g : K.DHom (K.locObj L) B)
    (h : K.DHom B (K.shift A))
    (htri : K.DistTri f g h) (hA : K.InPerv A) (hB : K.InPerv B) (hL : K.IsLocSys L) :
    K.IsInLoc A ∧ K.IsInLoc B := by
  -- Step 1: Exactness of `0 → H^{-d}(A) → L → H^{-d}(B)` and cosupport mono for `B`.
  let α : K.ShHom (K.H (-K.dimX) A) L := K.H_loc_eq L ▸ K.HMor (-K.dimX) f
  let β : K.ShHom L (K.H (-K.dimX) B) := K.H_loc_eq L ▸ K.HMor (-K.dimX) g
  have hker : K.IsKerOf α β := K.les_perv_bot htri hA.1 hB.1
  have hα_mono : K.IsMono α := K.ker_mono hker
  have hηB_mono : K.IsMono (K.eta (K.H (-K.dimX) B)) := K.cosupport_eta_mono B hB.2
  rcases K.hartogs_iso L hL with ⟨invL, hinvL_left, hinvL_right⟩
  -- Step 2: Equational diagram chase showing `η_{H^{-d}(A)}` is an isomorphism.
  let ψ : K.ShHom (K.jPush (K.H (-K.dimX) A)) L := K.sComp invL (K.jPushMor α)
  have hβψ : K.sComp β ψ = K.sZero (K.jPush (K.H (-K.dimX) A)) (K.H (-K.dimX) B) := by
    apply K.mono_cancel hηB_mono
    rw [K.sComp_zero, ← K.sComp_assoc, ← K.eta_nat β, K.sComp_assoc,
      ← K.sComp_assoc (K.eta L), hinvL_right, K.sId_comp,
      ← K.jPush_comp, K.ker_comp_zero hker, K.jPush_zero]
  rcases K.ker_lift ψ hker hβψ with ⟨γ, hαγ⟩
  have hγ_left : K.sComp γ (K.eta (K.H (-K.dimX) A)) = K.sId (K.H (-K.dimX) A) := by
    apply K.mono_cancel hα_mono
    rw [← K.sComp_assoc, hαγ, K.sComp_assoc, K.eta_nat α,
      ← K.sComp_assoc, hinvL_left, K.sId_comp, K.sComp_id]
  have hγ_right : K.sComp (K.eta (K.H (-K.dimX) A)) γ = K.sId (K.jPush (K.H (-K.dimX) A)) := by
    apply K.mono_cancel (K.jPush_mono hα_mono)
    rw [← K.sComp_assoc, K.eta_nat α, K.sComp_assoc, hαγ,
      ← K.sComp_assoc, hinvL_right, K.sId_comp, K.sComp_id]
  have hLA : K.IsLocSys (K.H (-K.dimX) A) :=
    K.hartogs_sub_loc α hL hα_mono ⟨γ, hγ_left, hγ_right⟩
  -- Step 3: Truncation, octahedral splitting, purity, and perverse `t`-structure orthogonality.
  rcases K.trunc_and_purity f hA.1 hA.2 hL hLA with
    ⟨C, LB, u, q1, h1, q2, h2, hLB, htri1, htri2, hC_ge, hC_hom_zero⟩
  rcases K.octahedral htri1 htri2 htri with ⟨c_to_lb, lb_to_b, b_to_sc, htri_oct⟩
  have hc0 : c_to_lb = K.dZero C (K.locObj LB) := hC_hom_zero c_to_lb
  rw [hc0] at htri_oct
  rcases K.split_zero htri_oct with ⟨⟨s, hs⟩, hB_iso_of_C0⟩
  have hSC_le : K.InPervLE 0 (K.shift C) := K.perv_retract_le b_to_sc s hs hB.1
  have hC_le : K.InPervLE (-1) C := K.perv_shift_le C hSC_le
  have hC_zero : K.dId C = K.dZero C C := K.perv_ortho C hC_le hC_ge
  rcases K.iso_of_zero_cone htri1 hC_zero with ⟨uInv, huL, huR⟩
  rcases hB_iso_of_C0 hC_zero with ⟨bInv, hbL, hbR⟩
  exact ⟨⟨K.H (-K.dimX) A, hLA, ⟨uInv, u, huR, huL⟩⟩, ⟨LB, hLB, ⟨bInv, lb_to_b, hbR, hbL⟩⟩⟩

/-! ## Section 4: Part 3 — Concrete Witnesses over `ℤ` -/

private theorem cubeIdx1_ne_empty_true (I : CubeIdx 1) (hI : I ≠ cubeEmpty 1) :
    I ⟨0, Nat.zero_lt_one⟩ = true := by
  cases h0 : I ⟨0, Nat.zero_lt_one⟩ with
  | true => rfl
  | false =>
    exfalso
    apply hI
    funext k
    cases k with
    | mk v hv =>
      cases v with
      | zero => exact h0
      | succ _ => omega

private theorem infRankLoc_isLoc : IsLocalSystemGGM infRankLoc := by
  intro I hI x
  have h0 := cubeIdx1_ne_empty_true I hI
  have hx : ∀ (b : Bool), b = true →
      ∀ y : (if b then zeroRMod intRing else freeInfZMod).Carrier,
      y = (if b then zeroRMod intRing else freeInfZMod).zero := by
    intro b hb y; subst hb; cases y; rfl
  exact hx (I ⟨0, Nat.zero_lt_one⟩) h0 x

private def evalFinSupp (q : freeInfZMod.Carrier) (k : Nat) : Int :=
  Quotient.lift (fun a : FinSuppZ => a.val k) (fun _ _ (h : finSuppZRel _ _) => h k) q

private theorem evalFinSupp_zero (k : Nat) : evalFinSupp freeInfZMod.zero k = 0 :=
  rfl

private theorem evalFinSupp_add (x y : freeInfZMod.Carrier) (k : Nat) :
    evalFinSupp (freeInfZMod.add x y) k = evalFinSupp x k + evalFinSupp y k :=
  Quotient.inductionOn₂ x y fun _ _ => rfl

private theorem evalFinSupp_smul (r : Int) (x : freeInfZMod.Carrier) (k : Nat) :
    evalFinSupp (freeInfZMod.smul r x) k = r * evalFinSupp x k :=
  Quotient.inductionOn x fun _ => rfl

private theorem finSupp_list_bound (gens : List freeInfZMod.Carrier) :
    ∃ N : Nat, ∀ g, g ∈ gens → ∀ k, N ≤ k → evalFinSupp g k = 0 := by
  induction gens with
  | nil =>
    exact ⟨0, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons g gs ih =>
    rcases ih with ⟨N2, hN2⟩
    refine Quotient.inductionOn g (fun a => ?_)
    refine ⟨max a.bound N2, fun x hx k hk => ?_⟩
    cases hx with
    | head =>
      exact a.vanish k (Nat.le_trans (Nat.le_max_left _ _) hk)
    | tail _ hmem =>
      exact hN2 x hmem k (Nat.le_trans (Nat.le_max_right _ _) hk)

private theorem evalFinSupp_lincomb_zero (N : Nat)
    (coeffs : List Int) (gens : List freeInfZMod.Carrier)
    (hbound : ∀ g, g ∈ gens → evalFinSupp g N = 0) :
    evalFinSupp ((List.zipWith freeInfZMod.smul coeffs gens).foldr
      freeInfZMod.add freeInfZMod.zero) N = 0 := by
  induction coeffs generalizing gens with
  | nil =>
    simp [List.zipWith, evalFinSupp_zero]
  | cons c cs ih =>
    cases gens with
    | nil =>
      simp [List.zipWith, evalFinSupp_zero]
    | cons g gs =>
      simp only [List.zipWith_cons_cons, List.foldr_cons, evalFinSupp_add, evalFinSupp_smul]
      rw [hbound g List.mem_cons_self, Int.mul_zero, Int.zero_add]
      exact ih gs (fun x hx => hbound x (List.mem_cons_of_mem g hx))

private theorem infRankLoc_not_fg :
    ¬ (infRankLoc.stalk (cubeEmpty 1)).IsFinitelyGenerated := by
  rintro ⟨gens, hgen⟩
  rcases finSupp_list_bound gens with ⟨N, hN⟩
  let eN : freeInfZMod.Carrier :=
    Quotient.mk finSuppZSetoid
      ⟨fun k => if k = N then 1 else 0, N + 1, fun k hk => by
        have hne : k ≠ N := by omega
        simp [hne]⟩
  rcases hgen eN with ⟨coeffs, _, hEq⟩
  have h1 : evalFinSupp eN N = 1 := by
    change (if N = N then (1 : Int) else 0) = 1
    simp
  have h0 : evalFinSupp eN N = 0 := by
    rw [hEq]
    exact evalFinSupp_lincomb_zero N coeffs gens (fun g hg => hN g hg N (Nat.le_refl N))
  rw [h1] at h0
  omega

private theorem constZLoc_isLoc : IsLocalSystemGGM constZLoc := by
  intro I hI x
  have h0 := cubeIdx1_ne_empty_true I hI
  have hx : ∀ (b : Bool), b = true →
      ∀ y : (if b then zeroRMod intRing else intMod).Carrier,
      y = (if b then zeroRMod intRing else intMod).zero := by
    intro b hb y; subst hb; cases y; rfl
  exact hx (I ⟨0, Nat.zero_lt_one⟩) h0 x

private theorem not_isLoc_of_int_phi (M : PervGGM intRing 1)
    (hstalk : M.stalk (fun _ => true) = intMod) : ¬ IsLocalSystemGGM M := by
  intro hM
  have hne : (fun _ : Fin 1 => true) ≠ cubeEmpty 1 := by
    intro h
    have h0 := congrFun h ⟨0, Nat.zero_lt_one⟩
    simp [cubeEmpty] at h0
  have hz := hM (fun _ => true) hne
  rw [hstalk] at hz
  have h10 : (1 : Int) = 0 := hz 1
  omega

private def boolLinMap {R : CommRing} {A0 A1 B0 B1 : RMod R}
    (f0 : RLinearMap A0 B0) (f1 : RLinearMap A1 B1) :
    ∀ b : Bool, RLinearMap (if b then A1 else A0) (if b then B1 else B0)
  | false => f0
  | true => f1

private theorem exact_sky_jShriek_const :
    ∃ (f : PervGGMMor skyZPerv jShriekZPerv) (g : PervGGMMor jShriekZPerv constZLoc),
      IsShortExactGGM f g ∧ ¬ IsLocalSystemGGM jShriekZPerv ∧ IsLocalSystemGGM constZLoc := by
  let f : PervGGMMor skyZPerv jShriekZPerv :=
    { comp := fun I => boolLinMap
        ⟨fun _ => (0 : Int), fun _ _ => rfl, fun r _ => (Int.mul_zero r).symm⟩
        (RLinearMap.id intMod)
        (I ⟨0, Nat.zero_lt_one⟩)
      comm_can := fun I i x => by
        cases i with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ _ => omega
      comm_var := fun I i y => by
        cases i with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ _ => omega }
  let g : PervGGMMor jShriekZPerv constZLoc :=
    { comp := fun I => boolLinMap
        (RLinearMap.id intMod)
        ⟨fun _ => PUnit.unit, fun _ _ => rfl, fun _ _ => rfl⟩
        (I ⟨0, Nat.zero_lt_one⟩)
      comm_can := fun I i x => by
        cases i with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ _ => omega
      comm_var := fun I i y => by
        cases i with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ _ => omega }
  refine ⟨f, g, ?_, not_isLoc_of_int_phi jShriekZPerv rfl, constZLoc_isLoc⟩
  intro I
  dsimp only [f, g, IsShortExactMod, skyZPerv, jShriekZPerv, constZLoc, mkPerv1]
  cases I ⟨0, Nat.zero_lt_one⟩
  · refine ⟨fun x y _ => by cases x; cases y; rfl, fun z => ⟨z, rfl⟩, fun y => ?_⟩
    constructor
    · intro hy; exact ⟨PUnit.unit, hy.symm⟩
    · rintro ⟨_, rfl⟩; rfl
  · refine ⟨fun x y h => h, fun z => ⟨(0 : Int), by cases z; rfl⟩, fun y => ?_⟩
    constructor
    · intro _; exact ⟨y, rfl⟩
    · intro _; rfl

private theorem exact_const_unip_jShriek :
    ∃ (f : PervGGMMor constZLoc unipICPerv) (g : PervGGMMor unipICPerv jShriekZPerv),
      IsShortExactGGM f g ∧ IsLocalSystemGGM constZLoc ∧
      ¬ IsLocalSystemGGM unipICPerv ∧ ¬ IsLocalSystemGGM jShriekZPerv := by
  let f : PervGGMMor constZLoc unipICPerv :=
    { comp := fun I => boolLinMap
        ⟨fun a => (a, 0), fun _ _ => rfl, fun r _ => by
          dsimp [intMod, int2Mod]; exact Prod.ext rfl (Int.mul_zero r).symm⟩
        ⟨fun _ => (0 : Int), fun _ _ => rfl, fun r _ => (Int.mul_zero r).symm⟩
        (I ⟨0, Nat.zero_lt_one⟩)
      comm_can := fun I i x => by
        cases i with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ _ => omega
      comm_var := fun I i y => by
        cases i with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ _ => omega }
  let g : PervGGMMor unipICPerv jShriekZPerv :=
    { comp := fun I => boolLinMap
        ⟨fun (p : Int × Int) => p.2, fun _ _ => rfl, fun _ _ => rfl⟩
        (RLinearMap.id intMod)
        (I ⟨0, Nat.zero_lt_one⟩)
      comm_can := fun I i x => by
        cases i with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ _ => omega
      comm_var := fun I i y => by
        cases i with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ _ => omega }
  refine ⟨f, g, ?_, constZLoc_isLoc,
    not_isLoc_of_int_phi unipICPerv rfl, not_isLoc_of_int_phi jShriekZPerv rfl⟩
  intro I
  dsimp only [f, g, IsShortExactMod, constZLoc, unipICPerv, jShriekZPerv, mkPerv1]
  cases I ⟨0, Nat.zero_lt_one⟩
  · refine ⟨fun x y h => (Prod.mk.inj h).1, fun z => ⟨(0, z), rfl⟩, fun p => ?_⟩
    constructor
    · intro hp; exact ⟨p.1, Prod.ext rfl hp.symm⟩
    · rintro ⟨a, rfl⟩; rfl
  · refine ⟨fun x y _ => by cases x; cases y; rfl, fun z => ⟨z, rfl⟩, fun y => ?_⟩
    constructor
    · intro hy; exact ⟨PUnit.unit, hy.symm⟩
    · rintro ⟨_, rfl⟩; rfl

end OMA.P_mo_429447

theorem OMA.solution : type_of% @OMA.S_mo_429447.main :=
  ⟨fun _ _ =>
    ⟨fun _ _ f =>
      ⟨⟨OMA.P_mo_429447.kerPervGGM f, OMA.P_mo_429447.kerInclGGM f,
        OMA.P_mo_429447.kerPervGGM_isKernel f⟩,
       ⟨OMA.P_mo_429447.cokerPervGGM f, OMA.P_mo_429447.cokerProjGGM f,
        OMA.P_mo_429447.cokerPervGGM_isCokernel f⟩⟩,
     fun _ _ _ f g hex => OMA.P_mo_429447.serre_PervGGM f g hex,
     fun _ _ f _ ι _ π hA hB hK hQ =>
       OMA.P_mo_429447.ker_coker_loc_PervGGM f ι π hA hB hK hQ,
     fun M hM => OMA.P_mo_429447.loc_trivial_monodromy M hM⟩,
   fun K =>
    ⟨fun L1 L2 E f g h htri hL1 hL2 => OMA.P_mo_429447.ks_ext_loc K L1 L2 E f g h htri hL1 hL2,
     fun A B L f g h htri hA hB hL => OMA.P_mo_429447.ks_sub_quot_loc K A B L f g h htri hA hB hL⟩,
   ⟨OMA.P_mo_429447.infRankLoc_isLoc,
    OMA.P_mo_429447.infRankLoc_not_fg,
    OMA.P_mo_429447.exact_sky_jShriek_const,
    OMA.P_mo_429447.exact_const_unip_jShriek⟩⟩
