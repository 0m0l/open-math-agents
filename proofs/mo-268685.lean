import OMAStatements.S_mo_268685

namespace OMA.P_mo_268685

open OMA.S_mo_268685

/-! ### Section 1: First-principles `CRing` and `RMod` algebra helpers -/

private instance {R : Type} (rR : CRing R) : Std.Associative rR.add := ⟨rR.add_assoc⟩
private instance {R : Type} (rR : CRing R) : Std.Commutative rR.add := ⟨rR.add_comm⟩

private theorem cr_add_right_neg {R : Type} (rR : CRing R) (a : R) :
    rR.add a (rR.neg a) = rR.zero := by
  rw [rR.add_comm, rR.add_left_neg]

private theorem cr_add_left_cancel {R : Type} (rR : CRing R) {a b c : R}
    (h : rR.add a b = rR.add a c) : b = c := by
  calc b = rR.add rR.zero b := (rR.zero_add b).symm
    _ = rR.add (rR.add (rR.neg a) a) b := by rw [rR.add_left_neg]
    _ = rR.add (rR.neg a) (rR.add a b) := rR.add_assoc _ _ _
    _ = rR.add (rR.neg a) (rR.add a c) := by rw [h]
    _ = rR.add (rR.add (rR.neg a) a) c := (rR.add_assoc _ _ _).symm
    _ = rR.add rR.zero c := by rw [rR.add_left_neg]
    _ = c := rR.zero_add c

private theorem cr_neg_eq_of_add_eq_zero {R : Type} (rR : CRing R) {a b : R}
    (h : rR.add a b = rR.zero) : b = rR.neg a := by
  apply cr_add_left_cancel rR (a := a)
  rw [h, cr_add_right_neg]

private theorem cr_neg_zero {R : Type} (rR : CRing R) :
    rR.neg rR.zero = rR.zero :=
  (cr_neg_eq_of_add_eq_zero rR (rR.zero_add rR.zero)).symm

private theorem cr_neg_neg {R : Type} (rR : CRing R) (a : R) :
    rR.neg (rR.neg a) = a :=
  (cr_neg_eq_of_add_eq_zero rR (rR.add_left_neg a)).symm

private theorem cr_neg_add {R : Type} (rR : CRing R) (a b : R) :
    rR.neg (rR.add a b) = rR.add (rR.neg a) (rR.neg b) := by
  symm
  apply cr_neg_eq_of_add_eq_zero rR
  have h : rR.add (rR.add a b) (rR.add (rR.neg a) (rR.neg b)) =
      rR.add (rR.add a (rR.neg a)) (rR.add b (rR.neg b)) := by ac_rfl
  rw [h, cr_add_right_neg, cr_add_right_neg, rR.zero_add]

private theorem cr_sub_self {R : Type} (rR : CRing R) (a : R) :
    crSub rR a a = rR.zero :=
  cr_add_right_neg rR a

private theorem cr_mul_zero {R : Type} (rR : CRing R) (a : R) :
    rR.mul a rR.zero = rR.zero := by
  apply cr_add_left_cancel rR (a := rR.mul a rR.zero)
  rw [← rR.left_distrib, rR.zero_add, rR.add_zero]

private theorem cr_zero_mul {R : Type} (rR : CRing R) (a : R) :
    rR.mul rR.zero a = rR.zero := by
  rw [rR.mul_comm, cr_mul_zero]

private theorem cr_mul_neg {R : Type} (rR : CRing R) (a b : R) :
    rR.mul a (rR.neg b) = rR.neg (rR.mul a b) := by
  apply cr_neg_eq_of_add_eq_zero rR
  rw [← rR.left_distrib, cr_add_right_neg, cr_mul_zero]

private theorem cr_neg_mul {R : Type} (rR : CRing R) (a b : R) :
    rR.mul (rR.neg a) b = rR.neg (rR.mul a b) := by
  rw [rR.mul_comm, cr_mul_neg, rR.mul_comm]

private theorem cr_mul_sub {R : Type} (rR : CRing R) (a b c : R) :
    rR.mul a (crSub rR b c) = crSub rR (rR.mul a b) (rR.mul a c) := by
  rw [crSub, rR.left_distrib, cr_mul_neg]; rfl

private theorem cr_sub_mul {R : Type} (rR : CRing R) (a b c : R) :
    rR.mul (crSub rR a b) c = crSub rR (rR.mul a c) (rR.mul b c) := by
  rw [crSub, rR.right_distrib, cr_neg_mul]; rfl

private theorem cr_sub_eq_zero_iff {R : Type} (rR : CRing R) (a b : R) :
    crSub rR a b = rR.zero ↔ a = b := by
  constructor
  · intro h
    rw [crSub] at h
    calc a = rR.add (rR.add a (rR.neg b)) b := by rw [rR.add_assoc, rR.add_left_neg, rR.add_zero]
      _ = rR.add rR.zero b := by rw [h]
      _ = b := rR.zero_add b
  · intro h; rw [h, cr_sub_self]

private theorem rm_add_right_neg {R M : Type} {rR : CRing R} (mM : RMod rR M) (x : M) :
    mM.add x (mM.neg x) = mM.zero := by
  rw [mM.add_comm, mM.add_left_neg]

private theorem rm_add_left_cancel {R M : Type} {rR : CRing R} (mM : RMod rR M) {x y z : M}
    (h : mM.add x y = mM.add x z) : y = z := by
  calc y = mM.add mM.zero y := (mM.zero_add y).symm
    _ = mM.add (mM.add (mM.neg x) x) y := by rw [mM.add_left_neg]
    _ = mM.add (mM.neg x) (mM.add x y) := mM.add_assoc _ _ _
    _ = mM.add (mM.neg x) (mM.add x z) := by rw [h]
    _ = mM.add (mM.add (mM.neg x) x) z := (mM.add_assoc _ _ _).symm
    _ = mM.add mM.zero z := by rw [mM.add_left_neg]
    _ = z := mM.zero_add z

private theorem rm_neg_eq_of_add_eq_zero {R M : Type} {rR : CRing R} (mM : RMod rR M) {x y : M}
    (h : mM.add x y = mM.zero) : y = mM.neg x := by
  apply rm_add_left_cancel mM (x := x)
  rw [h, rm_add_right_neg]

private theorem rm_neg_neg {R M : Type} {rR : CRing R} (mM : RMod rR M) (x : M) :
    mM.neg (mM.neg x) = x :=
  (rm_neg_eq_of_add_eq_zero mM (mM.add_left_neg x)).symm

private theorem rm_neg_add {R M : Type} {rR : CRing R} (mM : RMod rR M) (x y : M) :
    mM.neg (mM.add x y) = mM.add (mM.neg x) (mM.neg y) := by
  symm
  apply rm_neg_eq_of_add_eq_zero mM
  calc mM.add (mM.add x y) (mM.add (mM.neg x) (mM.neg y))
      = mM.add x (mM.add y (mM.add (mM.neg x) (mM.neg y))) := mM.add_assoc _ _ _
    _ = mM.add x (mM.add (mM.neg x) (mM.add y (mM.neg y))) := by
        rw [← mM.add_assoc y, mM.add_comm y (mM.neg x), mM.add_assoc]
    _ = mM.add x (mM.add (mM.neg x) mM.zero) := by rw [rm_add_right_neg]
    _ = mM.add x (mM.neg x) := by rw [mM.add_zero]
    _ = mM.zero := rm_add_right_neg mM x

private theorem rm_smul_zero {R M : Type} {rR : CRing R} (mM : RMod rR M) (r : R) :
    mM.smul r mM.zero = mM.zero := by
  apply rm_add_left_cancel mM (x := mM.smul r mM.zero)
  rw [← mM.smul_add, mM.zero_add, mM.add_zero]

private theorem rm_zero_smul {R M : Type} {rR : CRing R} (mM : RMod rR M) (x : M) :
    mM.smul rR.zero x = mM.zero := by
  apply rm_add_left_cancel mM (x := mM.smul rR.zero x)
  rw [← mM.add_smul, rR.zero_add, mM.add_zero]

private theorem rm_neg_smul {R M : Type} {rR : CRing R} (mM : RMod rR M) (r : R) (x : M) :
    mM.smul (rR.neg r) x = mM.neg (mM.smul r x) := by
  apply rm_neg_eq_of_add_eq_zero mM
  rw [← mM.add_smul, cr_add_right_neg, rm_zero_smul]

private theorem rm_smul_neg {R M : Type} {rR : CRing R} (mM : RMod rR M) (r : R) (x : M) :
    mM.smul r (mM.neg x) = mM.neg (mM.smul r x) := by
  apply rm_neg_eq_of_add_eq_zero mM
  rw [← mM.smul_add, rm_add_right_neg, rm_smul_zero]

/-! ### Section 2: Lie–Rinehart & Pillar 1 (Cartan calculus) -/

private theorem lr_act_zero_right {A V : Type} (L : LieRinehart A V) (X : V) :
    L.act X L.ring.zero = L.ring.zero := by
  apply cr_add_left_cancel L.ring (a := L.act X L.ring.zero)
  rw [← L.act_add_right, L.ring.zero_add, L.ring.add_zero]

private theorem lr_act_neg_right {A V : Type} (L : LieRinehart A V) (X : V) (f : A) :
    L.act X (L.ring.neg f) = L.ring.neg (L.act X f) := by
  apply cr_neg_eq_of_add_eq_zero L.ring
  rw [← L.act_add_right, cr_add_right_neg, lr_act_zero_right]

private theorem lr_act_sub_right {A V : Type} (L : LieRinehart A V) (X : V) (f g : A) :
    L.act X (crSub L.ring f g) = crSub L.ring (L.act X f) (L.act X g) := by
  rw [crSub, L.act_add_right, lr_act_neg_right]; rfl

private theorem lr_bracket_skew {A V : Type} (L : LieRinehart A V) (X Y : V) :
    L.bracket Y X = L.mod.neg (L.bracket X Y) := by
  apply rm_neg_eq_of_add_eq_zero L.mod
  have h := L.bracket_self (L.mod.add X Y)
  rw [L.bracket_add_left, L.bracket_add_right, L.bracket_add_right,
      L.bracket_self, L.bracket_self, L.mod.zero_add, L.mod.add_zero] at h
  exact h

private theorem lr_bracket_zero_left {A V : Type} (L : LieRinehart A V) (Y : V) :
    L.bracket L.mod.zero Y = L.mod.zero := by
  apply rm_add_left_cancel L.mod (x := L.bracket L.mod.zero Y)
  rw [← L.bracket_add_left, L.mod.zero_add, L.mod.add_zero]

private theorem lr_bracket_neg_left {A V : Type} (L : LieRinehart A V) (X Y : V) :
    L.bracket (L.mod.neg X) Y = L.mod.neg (L.bracket X Y) := by
  apply rm_neg_eq_of_add_eq_zero L.mod
  rw [← L.bracket_add_left, rm_add_right_neg, lr_bracket_zero_left]

private theorem lr_bracket_smul_left {A V : Type} (L : LieRinehart A V) (a : A) (X Y : V) :
    L.bracket (L.mod.smul a X) Y =
      L.mod.add (L.mod.smul (L.ring.neg (L.act Y a)) X) (L.mod.smul a (L.bracket X Y)) := by
  rw [lr_bracket_skew L Y (L.mod.smul a X), L.bracket_smul_right, rm_neg_add,
      rm_neg_smul, lr_bracket_skew L X Y, rm_smul_neg, rm_neg_neg]

private theorem form1_zero {A V : Type} {L : LieRinehart A V} (α : Form1 L) :
    α.eval L.mod.zero = L.ring.zero := by
  apply cr_add_left_cancel L.ring (a := α.eval L.mod.zero)
  rw [← α.map_add, L.mod.zero_add, L.ring.add_zero]

private theorem form1_neg {A V : Type} {L : LieRinehart A V} (α : Form1 L) (X : V) :
    α.eval (L.mod.neg X) = L.ring.neg (α.eval X) := by
  apply cr_neg_eq_of_add_eq_zero L.ring
  rw [← α.map_add, rm_add_right_neg, form1_zero]

private theorem form2_skew {A V : Type} {L : LieRinehart A V} (ω : Form2 L) (X Y : V) :
    ω.eval Y X = L.ring.neg (ω.eval X Y) := by
  apply cr_neg_eq_of_add_eq_zero L.ring
  have h := ω.alt (L.mod.add X Y)
  rw [ω.map_add_left, ω.map_add_right, ω.map_add_right, ω.alt, ω.alt,
      L.ring.zero_add, L.ring.add_zero] at h
  exact h

private theorem form2_zero_left {A V : Type} {L : LieRinehart A V} (ω : Form2 L) (Y : V) :
    ω.eval L.mod.zero Y = L.ring.zero := by
  apply cr_add_left_cancel L.ring (a := ω.eval L.mod.zero Y)
  rw [← ω.map_add_left, L.mod.zero_add, L.ring.add_zero]

private theorem form2_neg_left {A V : Type} {L : LieRinehart A V} (ω : Form2 L) (X Y : V) :
    ω.eval (L.mod.neg X) Y = L.ring.neg (ω.eval X Y) := by
  apply cr_neg_eq_of_add_eq_zero L.ring
  rw [← ω.map_add_left, rm_add_right_neg, form2_zero_left]

private theorem d1_d0_eq_zero {A V : Type} (L : LieRinehart A V) (f : A) (X Y : V) :
    d1Eval L (d0 L f) X Y = L.ring.zero := by
  simp only [d1Eval, d0, L.bracket_act]
  exact cr_sub_self L.ring _

private theorem d2_d1_eq_zero {A V : Type} (L : LieRinehart A V) (α : Form1 L) (X Y Z : V) :
    d2Raw L (d1Eval L α) X Y Z = L.ring.zero := by
  have hXY := L.bracket_act X Y (α.eval Z)
  have hXZ := L.bracket_act X Z (α.eval Y)
  have hYZ := L.bracket_act Y Z (α.eval X)
  have hjac : L.ring.add (L.ring.add (α.eval (L.bracket X (L.bracket Y Z)))
      (α.eval (L.bracket Y (L.bracket Z X)))) (α.eval (L.bracket Z (L.bracket X Y))) = L.ring.zero := by
    have h0 := congrArg α.eval (L.bracket_jacobi X Y Z)
    rw [α.map_add, α.map_add, form1_zero] at h0
    exact h0
  have hb1 : α.eval (L.bracket (L.bracket X Y) Z) = L.ring.neg (α.eval (L.bracket Z (L.bracket X Y))) := by
    rw [lr_bracket_skew L Z (L.bracket X Y), form1_neg]
  have hb2 : α.eval (L.bracket (L.bracket X Z) Y) = α.eval (L.bracket Y (L.bracket Z X)) := by
    rw [lr_bracket_skew L Z X, lr_bracket_neg_left, ← lr_bracket_skew L (L.bracket Z X) Y]
  have hb3 : α.eval (L.bracket (L.bracket Y Z) X) = L.ring.neg (α.eval (L.bracket X (L.bracket Y Z))) := by
    rw [lr_bracket_skew L X (L.bracket Y Z), form1_neg]
  simp only [d2Raw, d1Eval, lr_act_sub_right]
  rw [hXY, hXZ, hYZ, hb1, hb2, hb3]
  simp only [crSub, cr_neg_add, cr_neg_neg]
  have hre : L.ring.add
      (L.ring.add
        (L.ring.add
          (L.ring.add (L.ring.add (L.act X (L.act Y (α.eval Z))) (L.ring.neg (L.act X (L.act Z (α.eval Y)))))
            (L.ring.neg (L.act X (α.eval (L.bracket Y Z)))))
          (L.ring.add (L.ring.add (L.ring.neg (L.act Y (L.act X (α.eval Z)))) (L.act Y (L.act Z (α.eval X))))
            (L.act Y (α.eval (L.bracket X Z)))))
        (L.ring.add (L.ring.add (L.act Z (L.act X (α.eval Y))) (L.ring.neg (L.act Z (L.act Y (α.eval X)))))
          (L.ring.neg (L.act Z (α.eval (L.bracket X Y))))))
      (L.ring.add
        (L.ring.add
          (L.ring.add
            (L.ring.add (L.ring.add (L.ring.neg (L.act X (L.act Y (α.eval Z)))) (L.act Y (L.act X (α.eval Z))))
              (L.act Z (α.eval (L.bracket X Y))))
            (L.ring.neg (α.eval (L.bracket Z (L.bracket X Y)))))
          (L.ring.add
            (L.ring.add (L.ring.add (L.act X (L.act Z (α.eval Y))) (L.ring.neg (L.act Z (L.act X (α.eval Y)))))
              (L.ring.neg (L.act Y (α.eval (L.bracket X Z)))))
            (L.ring.neg (α.eval (L.bracket Y (L.bracket Z X))))))
        (L.ring.add
          (L.ring.add (L.ring.add (L.ring.neg (L.act Y (L.act Z (α.eval X)))) (L.act Z (L.act Y (α.eval X))))
            (L.act X (α.eval (L.bracket Y Z))))
          (L.ring.neg (α.eval (L.bracket X (L.bracket Y Z)))))) =
      L.ring.add
        (L.ring.add
          (L.ring.add (L.ring.add (L.act X (L.act Y (α.eval Z))) (L.ring.neg (L.act X (L.act Y (α.eval Z)))))
            (L.ring.add (L.act Y (L.act X (α.eval Z))) (L.ring.neg (L.act Y (L.act X (α.eval Z))))))
          (L.ring.add (L.ring.add (L.act X (α.eval (L.bracket Y Z))) (L.ring.neg (L.act X (α.eval (L.bracket Y Z)))))
            (L.ring.add (L.act Y (L.act Z (α.eval X))) (L.ring.neg (L.act Y (L.act Z (α.eval X)))))))
        (L.ring.add
          (L.ring.add
            (L.ring.add (L.ring.add (L.act Z (L.act Y (α.eval X))) (L.ring.neg (L.act Z (L.act Y (α.eval X)))))
              (L.ring.add (L.act Y (α.eval (L.bracket X Z))) (L.ring.neg (L.act Y (α.eval (L.bracket X Z))))))
            (L.ring.add (L.ring.add (L.act Z (L.act X (α.eval Y))) (L.ring.neg (L.act Z (L.act X (α.eval Y)))))
              (L.ring.add (L.act X (L.act Z (α.eval Y))) (L.ring.neg (L.act X (L.act Z (α.eval Y)))))))
          (L.ring.add (L.ring.add (L.act Z (α.eval (L.bracket X Y))) (L.ring.neg (L.act Z (α.eval (L.bracket X Y)))))
            (L.ring.add (L.ring.add (L.ring.neg (α.eval (L.bracket X (L.bracket Y Z))))
              (L.ring.neg (α.eval (L.bracket Y (L.bracket Z X)))))
              (L.ring.neg (α.eval (L.bracket Z (L.bracket X Y))))))) := by ac_rfl
  rw [hre]
  simp only [cr_add_right_neg, L.ring.zero_add]
  rw [← cr_neg_add, ← cr_neg_add, hjac, cr_neg_zero]

private theorem cartan_magic_1 {A V : Type} (L : LieRinehart A V) (X : V) (α : Form1 L) (Y : V) :
    lie1Eval L X α Y = L.ring.add ((d0 L (iota1 L X α)).eval Y) (d1Eval L α X Y) := by
  simp only [lie1Eval, d0, iota1, d1Eval, crSub]
  have h : L.ring.add (L.act Y (α.eval X))
      (L.ring.add (L.ring.add (L.act X (α.eval Y)) (L.ring.neg (L.act Y (α.eval X))))
        (L.ring.neg (α.eval (L.bracket X Y)))) =
      L.ring.add (L.ring.add (L.act Y (α.eval X)) (L.ring.neg (L.act Y (α.eval X))))
        (L.ring.add (L.act X (α.eval Y)) (L.ring.neg (α.eval (L.bracket X Y)))) := by ac_rfl
  rw [h, cr_add_right_neg, L.ring.zero_add]

private theorem cartan_magic_2 {A V : Type} (L : LieRinehart A V) (X : V) (ω : Form2 L) (Y Z : V) :
    lie2Eval L X ω Y Z = L.ring.add (d1Eval L (iota2 L X ω) Y Z) (d2Eval L ω X Y Z) := by
  simp only [lie2Eval, d1Eval, iota2, d2Eval, d2Raw, crSub]
  have h1 : ω.eval (L.bracket X Z) Y = L.ring.neg (ω.eval Y (L.bracket X Z)) := form2_skew ω Y (L.bracket X Z)
  have h2 : ω.eval (L.bracket Y Z) X = L.ring.neg (ω.eval X (L.bracket Y Z)) := form2_skew ω X (L.bracket Y Z)
  rw [h1, h2, cr_neg_neg]
  have h : L.ring.add
      (L.ring.add (L.ring.add (L.act Y (ω.eval X Z)) (L.ring.neg (L.act Z (ω.eval X Y))))
        (L.ring.neg (ω.eval X (L.bracket Y Z))))
      (L.ring.add
        (L.ring.add (L.ring.add (L.act X (ω.eval Y Z)) (L.ring.neg (L.act Y (ω.eval X Z)))) (L.act Z (ω.eval X Y)))
        (L.ring.add (L.ring.add (L.ring.neg (ω.eval (L.bracket X Y) Z)) (L.ring.neg (ω.eval Y (L.bracket X Z))))
          (ω.eval X (L.bracket Y Z)))) =
      L.ring.add
        (L.ring.add (L.ring.add (L.act Y (ω.eval X Z)) (L.ring.neg (L.act Y (ω.eval X Z))))
          (L.ring.add (L.ring.add (L.act Z (ω.eval X Y)) (L.ring.neg (L.act Z (ω.eval X Y))))
            (L.ring.add (ω.eval X (L.bracket Y Z)) (L.ring.neg (ω.eval X (L.bracket Y Z))))))
        (L.ring.add (L.ring.add (L.act X (ω.eval Y Z)) (L.ring.neg (ω.eval (L.bracket X Y) Z)))
          (L.ring.neg (ω.eval Y (L.bracket X Z)))) := by ac_rfl
  rw [h]
  simp only [cr_add_right_neg, L.ring.zero_add]

private theorem cartan_commutator {A V : Type} (L : LieRinehart A V) (X Y : V) (ω : Form2 L) (Z : V) :
    (iota2 L (L.bracket X Y) ω).eval Z =
      crSub L.ring (lie1Eval L X (iota2 L Y ω) Z) (lie2Eval L X ω Y Z) := by
  simp only [iota2, lie1Eval, lie2Eval, crSub, cr_neg_add, cr_neg_neg]
  have h : L.ring.add (L.ring.add (L.act X (ω.eval Y Z)) (L.ring.neg (ω.eval Y (L.bracket X Z))))
      (L.ring.add (L.ring.add (L.ring.neg (L.act X (ω.eval Y Z))) (ω.eval (L.bracket X Y) Z))
        (ω.eval Y (L.bracket X Z))) =
      L.ring.add (L.ring.add (L.ring.add (L.act X (ω.eval Y Z)) (L.ring.neg (L.act X (ω.eval Y Z))))
        (L.ring.add (ω.eval Y (L.bracket X Z)) (L.ring.neg (ω.eval Y (L.bracket X Z)))))
        (ω.eval (L.bracket X Y) Z) := by ac_rfl
  rw [h, cr_add_right_neg, cr_add_right_neg, L.ring.zero_add, L.ring.zero_add]

/-! ### Section 3: Pillar 2 — Exact closedness defects & 5-way equivalence -/

private theorem arnold_liouville_defect {A V : Type} (L : LieRinehart A V) (S : AlmostSymplectic L)
    (f : A) (Y Z : V) :
    lie2Eval L (hamVec S f) S.ω Y Z = d2Eval L S.ω (hamVec S f) Y Z := by
  rw [cartan_magic_2]
  have hd : d1Eval L (iota2 L (hamVec S f) S.ω) Y Z = d1Eval L (d0 L f) Y Z := by
    simp only [d1Eval, iota2, hamVec, S.iota_sharp]
  rw [hd, d1_d0_eq_zero, L.ring.zero_add]

private theorem arnold_commutator_defect {A V : Type} (L : LieRinehart A V) (S : AlmostSymplectic L)
    (f g : A) (Z : V) :
    crSub L.ring
      ((iota2 L (L.bracket (hamVec S f) (hamVec S g)) S.ω).eval Z)
      ((iota2 L (hamVec S (poisson S f g)) S.ω).eval Z) =
    L.ring.neg (d2Eval L S.ω (hamVec S f) (hamVec S g) Z) := by
  rw [cartan_commutator, arnold_liouville_defect]
  have h1 : lie1Eval L (hamVec S f) (iota2 L (hamVec S g) S.ω) Z =
      (iota2 L (hamVec S (poisson S f g)) S.ω).eval Z := by
    have hlie : lie1Eval L (hamVec S f) (iota2 L (hamVec S g) S.ω) Z =
        lie1Eval L (hamVec S f) (d0 L g) Z := by
      simp only [lie1Eval, iota2, hamVec, S.iota_sharp]
    rw [hlie, cartan_magic_1, d1_d0_eq_zero, L.ring.add_zero]
    simp only [iota2, hamVec, S.iota_sharp, d0, iota1, poisson]
  rw [h1]
  simp only [crSub]
  have h : L.ring.add (L.ring.add ((iota2 L (hamVec S (poisson S f g)) S.ω).eval Z)
      (L.ring.neg (d2Eval L S.ω (hamVec S f) (hamVec S g) Z)))
      (L.ring.neg ((iota2 L (hamVec S (poisson S f g)) S.ω).eval Z)) =
      L.ring.add (L.ring.add ((iota2 L (hamVec S (poisson S f g)) S.ω).eval Z)
        (L.ring.neg ((iota2 L (hamVec S (poisson S f g)) S.ω).eval Z)))
        (L.ring.neg (d2Eval L S.ω (hamVec S f) (hamVec S g) Z)) := by ac_rfl
  rw [h, cr_add_right_neg, L.ring.zero_add]

private theorem poisson_skew {A V : Type} (L : LieRinehart A V) (S : AlmostSymplectic L) (f g : A) :
    poisson S g f = L.ring.neg (poisson S f g) := by
  have h1 : poisson S f g = S.ω.eval (hamVec S g) (hamVec S f) := by
    simp only [poisson, hamVec]
    exact (S.iota_sharp (d0 L g) (S.sharp (d0 L f))).symm
  have h2 : poisson S g f = S.ω.eval (hamVec S f) (hamVec S g) := by
    simp only [poisson, hamVec]
    exact (S.iota_sharp (d0 L f) (S.sharp (d0 L g))).symm
  rw [h1, h2, form2_skew]

private theorem poisson_jacobi_defect {A V : Type} (L : LieRinehart A V) (S : AlmostSymplectic L)
    (f g h : A) :
    jacobiSum S f g h = d2Eval L S.ω (hamVec S f) (hamVec S g) (hamVec S h) := by
  have hcomm := arnold_commutator_defect L S f g (hamVec S h)
  have hbr : (iota2 L (L.bracket (hamVec S f) (hamVec S g)) S.ω).eval (hamVec S h) =
      L.ring.neg (L.ring.add (poisson S f (poisson S g h)) (poisson S g (poisson S h f))) := by
    calc (iota2 L (L.bracket (hamVec S f) (hamVec S g)) S.ω).eval (hamVec S h)
        = S.ω.eval (L.bracket (hamVec S f) (hamVec S g)) (hamVec S h) := rfl
      _ = L.ring.neg (S.ω.eval (hamVec S h) (L.bracket (hamVec S f) (hamVec S g))) := form2_skew _ _ _
      _ = L.ring.neg ((d0 L h).eval (L.bracket (hamVec S f) (hamVec S g))) := by
          rw [hamVec, S.iota_sharp]
      _ = L.ring.neg (L.act (L.bracket (hamVec S f) (hamVec S g)) h) := rfl
      _ = L.ring.neg (crSub L.ring (L.act (hamVec S f) (L.act (hamVec S g) h))
            (L.act (hamVec S g) (L.act (hamVec S f) h))) := by rw [L.bracket_act]
      _ = L.ring.neg (L.ring.add (poisson S f (poisson S g h))
            (L.ring.neg (poisson S g (poisson S f h)))) := rfl
      _ = L.ring.neg (L.ring.add (poisson S f (poisson S g h)) (poisson S g (poisson S h f))) := by
          have hs : poisson S g (poisson S h f) = L.ring.neg (poisson S g (poisson S f h)) := by
            rw [poisson_skew L S f h]
            exact lr_act_neg_right L (hamVec S g) (poisson S f h)
          rw [hs]
  have hfg : (iota2 L (hamVec S (poisson S f g)) S.ω).eval (hamVec S h) =
      poisson S h (poisson S f g) := by
    simp only [iota2, hamVec, S.iota_sharp, d0, poisson]
  rw [hbr, hfg] at hcomm
  have hneg := congrArg L.ring.neg hcomm
  rw [cr_neg_neg] at hneg
  rw [← hneg]
  simp only [jacobiSum, crSub, cr_neg_add, cr_neg_neg]

private theorem berndt_moser_defect {A V : Type} (L : LieRinehart A V)
    (ω0 ω1 ωt : Form2 L) (α : Form1 L) (X : V)
    (hα : ∀ Y Z, d1Eval L α Y Z = crSub L.ring (ω1.eval Y Z) (ω0.eval Y Z))
    (hX : ∀ Y, (iota2 L X ωt).eval Y = L.ring.neg (α.eval Y))
    (Y Z : V) :
    L.ring.add (crSub L.ring (ω1.eval Y Z) (ω0.eval Y Z)) (lie2Eval L X ωt Y Z) =
      d2Eval L ωt X Y Z := by
  rw [cartan_magic_2]
  have hd : d1Eval L (iota2 L X ωt) Y Z = L.ring.neg (d1Eval L α Y Z) := by
    simp only [d1Eval, hX, lr_act_neg_right, crSub, cr_neg_add, cr_neg_neg]
  rw [hd, hα Y Z]
  have hre : L.ring.add (crSub L.ring (ω1.eval Y Z) (ω0.eval Y Z))
      (L.ring.add (L.ring.neg (crSub L.ring (ω1.eval Y Z) (ω0.eval Y Z))) (d2Eval L ωt X Y Z)) =
      L.ring.add (L.ring.add (crSub L.ring (ω1.eval Y Z) (ω0.eval Y Z))
        (L.ring.neg (crSub L.ring (ω1.eval Y Z) (ω0.eval Y Z)))) (d2Eval L ωt X Y Z) := by ac_rfl
  rw [hre, cr_add_right_neg, L.ring.zero_add]

/-! #### `A`-trilinearity and skew-symmetry of `d2Eval` -/

private theorem d2Eval_skew12 {A V : Type} (L : LieRinehart A V) (ω : Form2 L) (X Y Z : V) :
    d2Eval L ω Y X Z = L.ring.neg (d2Eval L ω X Y Z) := by
  simp only [d2Eval, d2Raw, crSub]
  rw [form2_skew ω Y X, lr_act_neg_right, lr_bracket_skew L X Y, form2_neg_left]
  simp only [cr_neg_add, cr_neg_neg]
  ac_rfl

private theorem d2Eval_skew23 {A V : Type} (L : LieRinehart A V) (ω : Form2 L) (X Y Z : V) :
    d2Eval L ω X Z Y = L.ring.neg (d2Eval L ω X Y Z) := by
  simp only [d2Eval, d2Raw, crSub]
  rw [form2_skew ω Z Y, lr_act_neg_right, lr_bracket_skew L Y Z, form2_neg_left]
  simp only [cr_neg_add, cr_neg_neg]
  ac_rfl

private theorem d2Eval_add1 {A V : Type} (L : LieRinehart A V) (ω : Form2 L) (X1 X2 Y Z : V) :
    d2Eval L ω (L.mod.add X1 X2) Y Z =
      L.ring.add (d2Eval L ω X1 Y Z) (d2Eval L ω X2 Y Z) := by
  simp only [d2Eval, d2Raw, L.act_add_left, ω.map_add_left, ω.map_add_right,
             L.act_add_right, L.bracket_add_left, crSub, cr_neg_add]
  ac_rfl

private theorem d2Eval_smul1 {A V : Type} (L : LieRinehart A V) (ω : Form2 L) (a : A) (X Y Z : V) :
    d2Eval L ω (L.mod.smul a X) Y Z = L.ring.mul a (d2Eval L ω X Y Z) := by
  simp only [d2Eval, d2Raw, L.act_smul_left, ω.map_smul_left, ω.map_smul_right,
             L.act_mul_right, lr_bracket_smul_left, ω.map_add_left, crSub,
             cr_neg_add, L.ring.left_distrib, cr_mul_neg, cr_neg_mul, cr_neg_neg]
  have hre : L.ring.add
      (L.ring.add
        (L.ring.add (L.ring.mul a (L.act X (ω.eval Y Z)))
          (L.ring.add (L.ring.neg (L.ring.mul (L.act Y a) (ω.eval X Z)))
            (L.ring.neg (L.ring.mul a (L.act Y (ω.eval X Z))))))
        (L.ring.add (L.ring.mul (L.act Z a) (ω.eval X Y)) (L.ring.mul a (L.act Z (ω.eval X Y)))))
      (L.ring.add
        (L.ring.add
          (L.ring.add (L.ring.mul (L.act Y a) (ω.eval X Z))
            (L.ring.neg (L.ring.mul a (ω.eval (L.bracket X Y) Z))))
          (L.ring.add (L.ring.neg (L.ring.mul (L.act Z a) (ω.eval X Y)))
            (L.ring.mul a (ω.eval (L.bracket X Z) Y))))
        (L.ring.neg (L.ring.mul a (ω.eval (L.bracket Y Z) X)))) =
      L.ring.add
        (L.ring.add (L.ring.add (L.ring.mul (L.act Y a) (ω.eval X Z))
          (L.ring.neg (L.ring.mul (L.act Y a) (ω.eval X Z))))
          (L.ring.add (L.ring.mul (L.act Z a) (ω.eval X Y))
          (L.ring.neg (L.ring.mul (L.act Z a) (ω.eval X Y)))))
        (L.ring.add
          (L.ring.add (L.ring.add (L.ring.mul a (L.act X (ω.eval Y Z)))
            (L.ring.neg (L.ring.mul a (L.act Y (ω.eval X Z)))))
            (L.ring.mul a (L.act Z (ω.eval X Y))))
          (L.ring.add
            (L.ring.add (L.ring.neg (L.ring.mul a (ω.eval (L.bracket X Y) Z)))
              (L.ring.mul a (ω.eval (L.bracket X Z) Y)))
            (L.ring.neg (L.ring.mul a (ω.eval (L.bracket Y Z) X))))) := by ac_rfl
  rw [hre, cr_add_right_neg, cr_add_right_neg, L.ring.zero_add, L.ring.zero_add]

private theorem d2Eval_zero1 {A V : Type} (L : LieRinehart A V) (ω : Form2 L) (Y Z : V) :
    d2Eval L ω L.mod.zero Y Z = L.ring.zero := by
  have h := d2Eval_smul1 L ω L.ring.zero L.mod.zero Y Z
  rw [rm_zero_smul, cr_zero_mul] at h
  exact h

private theorem d2Eval_zero2 {A V : Type} (L : LieRinehart A V) (ω : Form2 L) (X Z : V) :
    d2Eval L ω X L.mod.zero Z = L.ring.zero := by
  rw [d2Eval_skew12, d2Eval_zero1, cr_neg_zero]

private theorem d2Eval_zero3 {A V : Type} (L : LieRinehart A V) (ω : Form2 L) (X Y : V) :
    d2Eval L ω X Y L.mod.zero = L.ring.zero := by
  rw [d2Eval_skew23, d2Eval_zero2, cr_neg_zero]

private theorem d2Eval_add2 {A V : Type} (L : LieRinehart A V) (ω : Form2 L) (X Y1 Y2 Z : V) :
    d2Eval L ω X (L.mod.add Y1 Y2) Z =
      L.ring.add (d2Eval L ω X Y1 Z) (d2Eval L ω X Y2 Z) := by
  rw [d2Eval_skew12, d2Eval_add1, cr_neg_add, ← d2Eval_skew12, ← d2Eval_skew12]

private theorem d2Eval_smul2 {A V : Type} (L : LieRinehart A V) (ω : Form2 L) (a : A) (X Y Z : V) :
    d2Eval L ω X (L.mod.smul a Y) Z = L.ring.mul a (d2Eval L ω X Y Z) := by
  rw [d2Eval_skew12, d2Eval_smul1, ← cr_mul_neg, ← d2Eval_skew12]

private theorem d2Eval_add3 {A V : Type} (L : LieRinehart A V) (ω : Form2 L) (X Y Z1 Z2 : V) :
    d2Eval L ω X Y (L.mod.add Z1 Z2) =
      L.ring.add (d2Eval L ω X Y Z1) (d2Eval L ω X Y Z2) := by
  rw [d2Eval_skew23, d2Eval_add2, cr_neg_add, ← d2Eval_skew23, ← d2Eval_skew23]

private theorem d2Eval_smul3 {A V : Type} (L : LieRinehart A V) (ω : Form2 L) (a : A) (X Y Z : V) :
    d2Eval L ω X Y (L.mod.smul a Z) = L.ring.mul a (d2Eval L ω X Y Z) := by
  rw [d2Eval_skew23, d2Eval_smul2, ← cr_mul_neg, ← d2Eval_skew23]

private theorem d2Eval_finSumMod1 {A V : Type} (L : LieRinehart A V) (ω : Form2 L)
    {n : Nat} (f : Fin n → V) (Y Z : V)
    (h : ∀ i, d2Eval L ω (f i) Y Z = L.ring.zero) :
    d2Eval L ω (finSumMod L.mod f) Y Z = L.ring.zero := by
  induction n with
  | zero => exact d2Eval_zero1 L ω Y Z
  | succ k ih =>
    simp only [finSumMod]
    rw [d2Eval_add1, h ⟨0, Nat.zero_lt_succ k⟩, ih (fun i => f i.succ) (fun i => h i.succ), L.ring.zero_add]

private theorem d2Eval_finSumMod2 {A V : Type} (L : LieRinehart A V) (ω : Form2 L)
    {n : Nat} (X : V) (f : Fin n → V) (Z : V)
    (h : ∀ i, d2Eval L ω X (f i) Z = L.ring.zero) :
    d2Eval L ω X (finSumMod L.mod f) Z = L.ring.zero := by
  induction n with
  | zero => exact d2Eval_zero2 L ω X Z
  | succ k ih =>
    simp only [finSumMod]
    rw [d2Eval_add2, h ⟨0, Nat.zero_lt_succ k⟩, ih (fun i => f i.succ) (fun i => h i.succ), L.ring.zero_add]

private theorem d2Eval_finSumMod3 {A V : Type} (L : LieRinehart A V) (ω : Form2 L)
    {n : Nat} (X Y : V) (f : Fin n → V)
    (h : ∀ i, d2Eval L ω X Y (f i) = L.ring.zero) :
    d2Eval L ω X Y (finSumMod L.mod f) = L.ring.zero := by
  induction n with
  | zero => exact d2Eval_zero3 L ω X Y
  | succ k ih =>
    simp only [finSumMod]
    rw [d2Eval_add3, h ⟨0, Nat.zero_lt_succ k⟩, ih (fun i => f i.succ) (fun i => h i.succ), L.ring.zero_add]

private def selfMod {R : Type} (rR : CRing R) : RMod rR R where
  zero := rR.zero
  add := rR.add
  neg := rR.neg
  smul := rR.mul
  add_assoc := rR.add_assoc
  zero_add := rR.zero_add
  add_zero := rR.add_zero
  add_left_neg := rR.add_left_neg
  add_comm := rR.add_comm
  smul_add := rR.left_distrib
  add_smul := rR.right_distrib
  mul_smul := rR.mul_assoc
  one_smul := rR.one_mul

private theorem form1_finSumMod {A V : Type} (L : LieRinehart A V) (α : Form1 L)
    {n : Nat} (f : Fin n → V) (g : Fin n → A)
    (h : ∀ i, α.eval (f i) = g i) :
    α.eval (finSumMod L.mod f) = finSumMod (selfMod L.ring) g := by
  induction n with
  | zero => exact form1_zero α
  | succ k ih =>
    simp only [finSumMod]
    rw [α.map_add, h ⟨0, Nat.zero_lt_succ k⟩, ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)]
    rfl

private theorem form2_finSumMod_left {A V : Type} (L : LieRinehart A V) (ω : Form2 L)
    {n : Nat} (f : Fin n → V) (Y : V) (g : Fin n → A)
    (h : ∀ i, ω.eval (f i) Y = g i) :
    ω.eval (finSumMod L.mod f) Y = finSumMod (selfMod L.ring) g := by
  induction n with
  | zero => exact form2_zero_left ω Y
  | succ k ih =>
    simp only [finSumMod]
    rw [ω.map_add_left, h ⟨0, Nat.zero_lt_succ k⟩, ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)]
    rfl

private theorem form1_ext {A V : Type} {L : LieRinehart A V} {α β : Form1 L}
    (h : ∀ Y, α.eval Y = β.eval Y) : α = β := by
  cases α; cases β
  have hfun : _ = _ := funext h
  cases hfun
  rfl

private theorem coordFrame_ham_span {A V : Type} (L : LieRinehart A V) {n : Nat}
    (F : CoordFrame L n) (S : AlmostSymplectic L) (X : V) :
    X = finSumMod L.mod (fun i => L.mod.smul (S.ω.eval X (F.basis i)) (hamVec S (F.coord i))) := by
  let W := finSumMod L.mod (fun i => L.mod.smul (S.ω.eval X (F.basis i)) (hamVec S (F.coord i)))
  have hiota : iota2 L W S.ω = iota2 L X S.ω := by
    apply form1_ext
    intro Y
    have hY : (iota2 L X S.ω).eval Y =
        finSumMod (selfMod L.ring) (fun i => L.ring.mul (L.act Y (F.coord i)) (S.ω.eval X (F.basis i))) := by
      calc (iota2 L X S.ω).eval Y
          = (iota2 L X S.ω).eval (finSumMod L.mod (fun i => L.mod.smul (L.act Y (F.coord i)) (F.basis i))) :=
            congrArg (iota2 L X S.ω).eval (F.expand Y)
        _ = _ := form1_finSumMod L (iota2 L X S.ω)
          (fun i => L.mod.smul (L.act Y (F.coord i)) (F.basis i))
          (fun i => L.ring.mul (L.act Y (F.coord i)) (S.ω.eval X (F.basis i)))
          (fun i => (iota2 L X S.ω).map_smul (L.act Y (F.coord i)) (F.basis i))
    have hW : (iota2 L W S.ω).eval Y =
        finSumMod (selfMod L.ring) (fun i => L.ring.mul (L.act Y (F.coord i)) (S.ω.eval X (F.basis i))) := by
      exact form2_finSumMod_left L S.ω
        (fun i => L.mod.smul (S.ω.eval X (F.basis i)) (hamVec S (F.coord i))) Y
        (fun i => L.ring.mul (L.act Y (F.coord i)) (S.ω.eval X (F.basis i)))
        (fun i => by
          rw [S.ω.map_smul_left, hamVec, S.iota_sharp, d0, L.ring.mul_comm])
    rw [hW, hY]
  have hsharp := congrArg S.sharp hiota
  rw [S.sharp_iota, S.sharp_iota] at hsharp
  exact hsharp.symm

private theorem closed_of_ham_d2_zero {A V : Type} (L : LieRinehart A V) {n : Nat}
    (F : CoordFrame L n) (S : AlmostSymplectic L)
    (h : ∀ f g h, d2Eval L S.ω (hamVec S f) (hamVec S g) (hamVec S h) = L.ring.zero) :
    IsClosed2 L S.ω := by
  intro X Y Z
  rw [coordFrame_ham_span L F S X]
  apply d2Eval_finSumMod1
  intro i
  rw [d2Eval_smul1]
  have h1 : d2Eval L S.ω (hamVec S (F.coord i)) Y Z = L.ring.zero := by
    rw [coordFrame_ham_span L F S Y]
    apply d2Eval_finSumMod2
    intro j
    rw [d2Eval_smul2]
    have h2 : d2Eval L S.ω (hamVec S (F.coord i)) (hamVec S (F.coord j)) Z = L.ring.zero := by
      rw [coordFrame_ham_span L F S Z]
      apply d2Eval_finSumMod3
      intro k
      rw [d2Eval_smul3, h (F.coord i) (F.coord j) (F.coord k), cr_mul_zero]
    rw [h2, cr_mul_zero]
  rw [h1, cr_mul_zero]

private theorem pillar2B_proof {A V : Type} (L : LieRinehart A V) (n : Nat)
    (F : CoordFrame L n) (S : AlmostSymplectic L) :
    (IsClosed2 L S.ω ↔ ∀ (f : A) (Y Z : V), lie2Eval L (hamVec S f) S.ω Y Z = L.ring.zero) ∧
    (IsClosed2 L S.ω ↔ ∀ (f g : A), L.bracket (hamVec S f) (hamVec S g) = hamVec S (poisson S f g)) ∧
    (IsClosed2 L S.ω ↔ ∀ (f g h : A), jacobiSum S f g h = L.ring.zero) ∧
    (IsClosed2 L S.ω ↔
      ∀ (ω1 : Form2 L) (α : Form1 L) (X : V),
        (∀ Y Z, d1Eval L α Y Z = crSub L.ring (ω1.eval Y Z) (S.ω.eval Y Z)) →
        (∀ Y, (iota2 L X S.ω).eval Y = L.ring.neg (α.eval Y)) →
        ∀ Y Z, L.ring.add (crSub L.ring (ω1.eval Y Z) (S.ω.eval Y Z)) (lie2Eval L X S.ω Y Z) = L.ring.zero) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hcl f Y Z
      rw [arnold_liouville_defect, hcl]
    · intro hlie
      apply closed_of_ham_d2_zero L F S
      intro f g h
      rw [← arnold_liouville_defect]
      exact hlie f (hamVec S g) (hamVec S h)
  · constructor
    · intro hcl f g
      have hiota : iota2 L (L.bracket (hamVec S f) (hamVec S g)) S.ω =
          iota2 L (hamVec S (poisson S f g)) S.ω := by
        apply form1_ext
        intro Z
        have hd := arnold_commutator_defect L S f g Z
        rw [hcl, cr_neg_zero] at hd
        exact (cr_sub_eq_zero_iff L.ring _ _).mp hd
      have hs := congrArg S.sharp hiota
      rw [S.sharp_iota, S.sharp_iota] at hs
      exact hs
    · intro hbr
      apply closed_of_ham_d2_zero L F S
      intro f g h
      have hd := arnold_commutator_defect L S f g (hamVec S h)
      rw [hbr f g, cr_sub_self] at hd
      have hneg := congrArg L.ring.neg hd
      rw [cr_neg_zero, cr_neg_neg] at hneg
      exact hneg.symm
  · constructor
    · intro hcl f g h
      rw [poisson_jacobi_defect, hcl]
    · intro hjac
      apply closed_of_ham_d2_zero L F S
      intro f g h
      rw [← poisson_jacobi_defect]
      exact hjac f g h
  · constructor
    · intro hcl ω1 α X hα hX Y Z
      rw [berndt_moser_defect L S.ω ω1 S.ω α X hα hX Y Z, hcl]
    · intro hmos
      apply closed_of_ham_d2_zero L F S
      intro f g h
      let negDf : Form1 L :=
        { eval := fun Y => L.ring.neg ((d0 L f).eval Y)
          map_add := fun Y Z => by rw [(d0 L f).map_add, cr_neg_add]
          map_smul := fun a Y => by rw [(d0 L f).map_smul, cr_mul_neg] }
      have hα : ∀ Y Z, d1Eval L negDf Y Z = crSub L.ring (S.ω.eval Y Z) (S.ω.eval Y Z) := by
        intro Y Z
        rw [cr_sub_self]
        have hd0 := d1_d0_eq_zero L f Y Z
        have hneg : d1Eval L negDf Y Z = L.ring.neg (d1Eval L (d0 L f) Y Z) := by
          simp only [d1Eval, negDf, lr_act_neg_right, crSub, cr_neg_add, cr_neg_neg]
        rw [hneg, hd0, cr_neg_zero]
      have hX : ∀ Y, (iota2 L (hamVec S f) S.ω).eval Y = L.ring.neg (negDf.eval Y) := by
        intro Y
        simp only [iota2, hamVec, S.iota_sharp, negDf, cr_neg_neg]
      have hm := hmos S.ω negDf (hamVec S f) hα hX (hamVec S g) (hamVec S h)
      rw [cr_sub_self, L.ring.zero_add, arnold_liouville_defect] at hm
      exact hm

/-! ### Section 4: Pillar 3 — Pullback naturality & necessity of closedness -/

private theorem pull_zero {A1 V1 A2 V2 : Type} {L1 : LieRinehart A1 V1} {L2 : LieRinehart A2 V2}
    (φ : LRMor L1 L2) : φ.pull L2.ring.zero = L1.ring.zero := by
  apply cr_add_left_cancel L1.ring (a := φ.pull L2.ring.zero)
  rw [← φ.pull_add, L2.ring.zero_add, L1.ring.add_zero]

private theorem pull_sub {A1 V1 A2 V2 : Type} {L1 : LieRinehart A1 V1} {L2 : LieRinehart A2 V2}
    (φ : LRMor L1 L2) (f g : A2) :
    φ.pull (crSub L2.ring f g) = crSub L1.ring (φ.pull f) (φ.pull g) := by
  rw [crSub, φ.pull_add, φ.pull_neg]; rfl

private theorem pull_d2Eval {A1 V1 A2 V2 : Type} (L1 : LieRinehart A1 V1) (L2 : LieRinehart A2 V2)
    (φ : LRMor L1 L2) (ω : Form2 L2) (X Y Z : V1) :
    d2Eval L1 (pullForm2 φ ω) X Y Z = φ.pull (d2Eval L2 ω (φ.push X) (φ.push Y) (φ.push Z)) := by
  simp only [d2Eval, d2Raw, pullForm2, φ.pull_add, pull_sub, φ.pull_neg, φ.intertwine, φ.push_bracket]

/-! ### Section 5: Pillar 4 — 4D formal smooth germ ring `ℤ[[x₁, x₂, x₃, x₄]]` -/

private theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private theorem fin4_val_three : (3 : Fin 4).val = 3 := rfl

private def crNsmul {R : Type} (rR : CRing R) : Nat → R → R
  | 0, _ => rR.zero
  | n + 1, x => rR.add (crNsmul rR n x) x

private theorem crNsmul_zero {R : Type} (rR : CRing R) (n : Nat) :
    crNsmul rR n rR.zero = rR.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [crNsmul, ih, rR.zero_add]

private theorem crNsmul_add_right {R : Type} (rR : CRing R) (n : Nat) (x y : R) :
    crNsmul rR n (rR.add x y) = rR.add (crNsmul rR n x) (crNsmul rR n y) := by
  induction n with
  | zero => exact (rR.zero_add rR.zero).symm
  | succ k ih =>
    simp only [crNsmul, ih]
    ac_rfl

private theorem crNsmul_add_left {R : Type} (rR : CRing R) (m n : Nat) (x : R) :
    crNsmul rR (m + n) x = rR.add (crNsmul rR m x) (crNsmul rR n x) := by
  induction n with
  | zero => simp only [Nat.add_zero, crNsmul, rR.add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [crNsmul, ih, rR.add_assoc]

private theorem crNsmul_mul_left {R : Type} (rR : CRing R) (n : Nat) (x y : R) :
    crNsmul rR n (rR.mul x y) = rR.mul (crNsmul rR n x) y := by
  induction n with
  | zero => exact (cr_zero_mul rR y).symm
  | succ k ih => simp only [crNsmul, ih, rR.right_distrib]

private theorem crNsmul_mul_right {R : Type} (rR : CRing R) (n : Nat) (x y : R) :
    crNsmul rR n (rR.mul x y) = rR.mul x (crNsmul rR n y) := by
  rw [rR.mul_comm, crNsmul_mul_left, rR.mul_comm]

private def intCRing : CRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

private theorem intCRing_nsmul (n : Nat) (x : Int) :
    crNsmul intCRing n x = Int.ofNat n * x := by
  induction n with
  | zero => simp [crNsmul, intCRing]
  | succ k ih =>
    change crNsmul intCRing k x + x = Int.ofNat (k + 1) * x
    rw [ih]
    have hsucc : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    rw [hsucc, Int.add_mul, Int.one_mul]

private def sumRange {R : Type} (rR : CRing R) : Nat → (Nat → R) → R
  | 0, _ => rR.zero
  | n + 1, f => rR.add (sumRange rR n f) (f n)

private theorem sumRange_congr {R : Type} (rR : CRing R) (n : Nat) (f g : Nat → R)
    (h : ∀ k, k < n → f k = g k) :
    sumRange rR n f = sumRange rR n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

private theorem sumRange_zero {R : Type} (rR : CRing R) (n : Nat) :
    sumRange rR n (fun _ => rR.zero) = rR.zero := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumRange, ih, rR.zero_add]

private theorem sumRange_add {R : Type} (rR : CRing R) (n : Nat) (f g : Nat → R) :
    sumRange rR n (fun k => rR.add (f k) (g k)) = rR.add (sumRange rR n f) (sumRange rR n g) := by
  induction n with
  | zero => exact (rR.zero_add rR.zero).symm
  | succ m ih =>
    simp only [sumRange, ih]
    ac_rfl

private theorem sumRange_mul_left {R : Type} (rR : CRing R) (n : Nat) (a : R) (f : Nat → R) :
    rR.mul a (sumRange rR n f) = sumRange rR n (fun k => rR.mul a (f k)) := by
  induction n with
  | zero => exact cr_mul_zero rR a
  | succ m ih => simp only [sumRange, rR.left_distrib, ih]

private theorem sumRange_mul_right {R : Type} (rR : CRing R) (n : Nat) (f : Nat → R) (a : R) :
    rR.mul (sumRange rR n f) a = sumRange rR n (fun k => rR.mul (f k) a) := by
  induction n with
  | zero => exact cr_zero_mul rR a
  | succ m ih => simp only [sumRange, rR.right_distrib, ih]

private theorem sumRange_nsmul {R : Type} (rR : CRing R) (m n : Nat) (f : Nat → R) :
    crNsmul rR m (sumRange rR n f) = sumRange rR n (fun k => crNsmul rR m (f k)) := by
  induction n with
  | zero => exact crNsmul_zero rR m
  | succ k ih => simp only [sumRange, crNsmul_add_right, ih]

private theorem sumRange_succ_shift {R : Type} (rR : CRing R) (n : Nat) (f : Nat → R) :
    sumRange rR (n + 1) f = rR.add (f 0) (sumRange rR n (fun k => f (k + 1))) := by
  induction n with
  | zero => simp only [sumRange, rR.zero_add, rR.add_zero]
  | succ m ih =>
    change rR.add (sumRange rR (m + 1) f) (f (m + 1)) =
      rR.add (f 0) (rR.add (sumRange rR m (fun k => f (k + 1))) (f (m + 1)))
    rw [ih, rR.add_assoc]

private theorem sumRange_rev {R : Type} (rR : CRing R) (n : Nat) (f : Nat → R) :
    sumRange rR n (fun k => f (n - 1 - k)) = sumRange rR n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumRange_succ_shift rR m (fun k => f (m + 1 - 1 - k))]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    have h1 : sumRange rR m (fun k => f (m - (k + 1))) = sumRange rR m (fun k => f (m - 1 - k)) := by
      apply sumRange_congr
      intro k _
      congr 1
      omega
    rw [h1, ih, rR.add_comm]
    rfl

private theorem sumRange_swap_tri {R : Type} (rR : CRing R) (n : Nat) (F : Nat → Nat → R) :
    sumRange rR (n + 1) (fun k => sumRange rR (k + 1) (fun j => F j (k - j))) =
    sumRange rR (n + 1) (fun j => sumRange rR (n - j + 1) (fun m => F j m)) := by
  induction n with
  | zero => simp only [sumRange, Nat.sub_zero]
  | succ n ih =>
    change rR.add (sumRange rR (n + 1) (fun k => sumRange rR (k + 1) (fun j => F j (k - j))))
      (sumRange rR (n + 2) (fun j => F j (n + 1 - j))) =
      rR.add (sumRange rR (n + 1) (fun j => sumRange rR (n + 1 - j + 1) (fun m => F j m)))
        (sumRange rR (n + 1 - (n + 1) + 1) (fun m => F (n + 1) m))
    rw [ih]
    have hsplit : sumRange rR (n + 2) (fun j => F j (n + 1 - j)) =
        rR.add (sumRange rR (n + 1) (fun j => F j (n + 1 - j))) (F (n + 1) 0) := by
      change rR.add (sumRange rR (n + 1) (fun j => F j (n + 1 - j))) (F (n + 1) (n + 1 - (n + 1))) = _
      rw [Nat.sub_self]
    rw [hsplit, ← rR.add_assoc, ← sumRange_add]
    have hcongr : sumRange rR (n + 1) (fun j => rR.add (sumRange rR (n - j + 1) (fun m => F j m)) (F j (n + 1 - j))) =
        sumRange rR (n + 1) (fun j => sumRange rR (n + 1 - j + 1) (fun m => F j m)) := by
      apply sumRange_congr
      intro j hj
      have heq : n + 1 - j = n - j + 1 := by omega
      rw [heq]
      rfl
    rw [hcongr]
    have hlast : F (n + 1) 0 = sumRange rR (n + 1 - (n + 1) + 1) (fun m => F (n + 1) m) := by
      simp only [Nat.sub_self, sumRange, rR.zero_add]
    rw [hlast]

private def fpsCRing {R : Type} (rR : CRing R) : CRing (Nat → R) where
  zero := fun _ => rR.zero
  one := fun n => if n = 0 then rR.one else rR.zero
  add := fun f g n => rR.add (f n) (g n)
  neg := fun f n => rR.neg (f n)
  mul := fun f g n => sumRange rR (n + 1) (fun k => rR.mul (f k) (g (n - k)))
  add_assoc := fun f g h => funext fun n => rR.add_assoc (f n) (g n) (h n)
  zero_add := fun f => funext fun n => rR.zero_add (f n)
  add_zero := fun f => funext fun n => rR.add_zero (f n)
  add_left_neg := fun f => funext fun n => rR.add_left_neg (f n)
  add_comm := fun f g => funext fun n => rR.add_comm (f n) (g n)
  mul_assoc := fun f g h => funext fun n => by
    have hL : sumRange rR (n + 1) (fun k => rR.mul (sumRange rR (k + 1) (fun j => rR.mul (f j) (g (k - j)))) (h (n - k))) =
        sumRange rR (n + 1) (fun k => sumRange rR (k + 1) (fun j => rR.mul (rR.mul (f j) (g (k - j))) (h (n - k)))) := by
      apply sumRange_congr
      intro k _
      exact sumRange_mul_right rR (k + 1) _ _
    have hR : sumRange rR (n + 1) (fun j => rR.mul (f j) (sumRange rR (n - j + 1) (fun m => rR.mul (g m) (h (n - j - m))))) =
        sumRange rR (n + 1) (fun j => sumRange rR (n - j + 1) (fun m => rR.mul (rR.mul (f j) (g m)) (h (n - (j + m))))) := by
      apply sumRange_congr
      intro j _
      rw [sumRange_mul_left]
      apply sumRange_congr
      intro m _
      rw [rR.mul_assoc]
      congr 2
      exact congrArg h (Nat.sub_sub n j m)
    rw [hL, hR]
    have hmid : sumRange rR (n + 1) (fun k => sumRange rR (k + 1) (fun j => rR.mul (rR.mul (f j) (g (k - j))) (h (n - k)))) =
        sumRange rR (n + 1) (fun k => sumRange rR (k + 1) (fun j => rR.mul (rR.mul (f j) (g (k - j))) (h (n - (j + (k - j)))))) := by
      apply sumRange_congr
      intro k _
      apply sumRange_congr
      intro j hj
      congr 2
      omega
    rw [hmid]
    exact sumRange_swap_tri rR n (fun j m => rR.mul (rR.mul (f j) (g m)) (h (n - (j + m))))
  one_mul := fun f => funext fun n => by
    rw [sumRange_succ_shift]
    simp only [ite_true, Nat.sub_zero, rR.one_mul]
    have hz : sumRange rR n (fun k => rR.mul (if k + 1 = 0 then rR.one else rR.zero) (f (n - (k + 1)))) = rR.zero :=
      Eq.trans (sumRange_congr rR n _ _ fun k _ => by
        simp only [Nat.add_one_ne_zero, ite_false, cr_zero_mul]) (sumRange_zero rR n)
    rw [hz, rR.add_zero]
  mul_one := fun f => funext fun n => by
    change rR.add (sumRange rR n (fun k => rR.mul (f k) (if n - k = 0 then rR.one else rR.zero)))
      (rR.mul (f n) (if n - n = 0 then rR.one else rR.zero)) = f n
    simp only [Nat.sub_self, ite_true, rR.mul_one]
    have hz : sumRange rR n (fun k => rR.mul (f k) (if n - k = 0 then rR.one else rR.zero)) = rR.zero :=
      Eq.trans (sumRange_congr rR n _ _ fun k hk => by
        have hne : n - k ≠ 0 := by omega
        simp only [hne, ite_false, cr_mul_zero]) (sumRange_zero rR n)
    rw [hz, rR.zero_add]
  mul_comm := fun f g => funext fun n => by
    rw [← sumRange_rev rR (n + 1) (fun k => rR.mul (f k) (g (n - k)))]
    apply sumRange_congr
    intro k hk
    simp only [Nat.add_sub_cancel]
    rw [rR.mul_comm]
    congr 2
    omega
  left_distrib := fun f g h => funext fun n => by
    rw [← sumRange_add]
    apply sumRange_congr
    intro k _
    exact rR.left_distrib (f k) (g (n - k)) (h (n - k))
  right_distrib := fun f g h => funext fun n => by
    rw [← sumRange_add]
    apply sumRange_congr
    intro k _
    exact rR.right_distrib (f k) (g k) (h (n - k))

private def fpsDeriv {R : Type} (rR : CRing R) (f : Nat → R) : Nat → R :=
  fun n => crNsmul rR (n + 1) (f (n + 1))

private theorem fpsDeriv_add {R : Type} (rR : CRing R) (f g : Nat → R) :
    fpsDeriv rR ((fpsCRing rR).add f g) = (fpsCRing rR).add (fpsDeriv rR f) (fpsDeriv rR g) :=
  funext fun n => crNsmul_add_right rR (n + 1) (f (n + 1)) (g (n + 1))

private theorem fpsDeriv_mul {R : Type} (rR : CRing R) (f g : Nat → R) :
    fpsDeriv rR ((fpsCRing rR).mul f g) =
      (fpsCRing rR).add
        ((fpsCRing rR).mul (fpsDeriv rR f) g)
        ((fpsCRing rR).mul f (fpsDeriv rR g)) := by
  funext n
  simp only [fpsDeriv, fpsCRing]
  rw [sumRange_nsmul]
  have hsplit : sumRange rR (n + 2) (fun k => crNsmul rR (n + 1) (rR.mul (f k) (g (n + 1 - k)))) =
      sumRange rR (n + 2) (fun k =>
        rR.add (rR.mul (crNsmul rR k (f k)) (g (n + 1 - k)))
               (rR.mul (f k) (crNsmul rR (n + 1 - k) (g (n + 1 - k))))) := by
    apply sumRange_congr
    intro k hk
    have hsum : n + 1 = k + (n + 1 - k) := by omega
    calc crNsmul rR (n + 1) (rR.mul (f k) (g (n + 1 - k)))
        = crNsmul rR (k + (n + 1 - k)) (rR.mul (f k) (g (n + 1 - k))) :=
          congrArg (fun t => crNsmul rR t (rR.mul (f k) (g (n + 1 - k)))) hsum
      _ = rR.add (crNsmul rR k (rR.mul (f k) (g (n + 1 - k))))
                 (crNsmul rR (n + 1 - k) (rR.mul (f k) (g (n + 1 - k)))) := crNsmul_add_left rR _ _ _
      _ = _ := by rw [crNsmul_mul_left, crNsmul_mul_right]
  rw [hsplit, sumRange_add]
  have h1 : sumRange rR (n + 2) (fun k => rR.mul (crNsmul rR k (f k)) (g (n + 1 - k))) =
      sumRange rR (n + 1) (fun k => rR.mul (crNsmul rR (k + 1) (f (k + 1))) (g (n - k))) := by
    rw [sumRange_succ_shift]
    simp only [crNsmul, cr_zero_mul, rR.zero_add]
    apply sumRange_congr
    intro k _
    congr 2
    omega
  have h2 : sumRange rR (n + 2) (fun k => rR.mul (f k) (crNsmul rR (n + 1 - k) (g (n + 1 - k)))) =
      sumRange rR (n + 1) (fun k => rR.mul (f k) (crNsmul rR (n - k + 1) (g (n - k + 1)))) := by
    change rR.add (sumRange rR (n + 1) (fun k => rR.mul (f k) (crNsmul rR (n + 1 - k) (g (n + 1 - k)))))
      (rR.mul (f (n + 1)) (crNsmul rR (n + 1 - (n + 1)) (g (n + 1 - (n + 1))))) = _
    have hz0 : crNsmul rR (n + 1 - (n + 1)) (g (n + 1 - (n + 1))) = rR.zero := by
      rw [Nat.sub_self]; rfl
    rw [hz0, cr_mul_zero, rR.add_zero]
    apply sumRange_congr
    intro k hk
    have heq : n + 1 - k = n - k + 1 := by omega
    rw [heq]
  rw [h1, h2]

private def fpsLiftDeriv {R : Type} (D : R → R) (f : Nat → R) : Nat → R :=
  fun n => D (f n)

private theorem fpsLiftDeriv_add {R : Type} (rR : CRing R) (D : R → R)
    (hadd : ∀ a b, D (rR.add a b) = rR.add (D a) (D b)) (f g : Nat → R) :
    fpsLiftDeriv D ((fpsCRing rR).add f g) =
      (fpsCRing rR).add (fpsLiftDeriv D f) (fpsLiftDeriv D g) :=
  funext fun n => hadd (f n) (g n)

private theorem deriv_sumRange {R : Type} (rR : CRing R) (D : R → R)
    (hadd : ∀ a b, D (rR.add a b) = rR.add (D a) (D b))
    (n : Nat) (f : Nat → R) :
    D (sumRange rR n f) = sumRange rR n (fun k => D (f k)) := by
  have hz : D rR.zero = rR.zero := by
    apply cr_add_left_cancel rR (a := D rR.zero)
    rw [← hadd, rR.zero_add, rR.add_zero]
  induction n with
  | zero => exact hz
  | succ m ih => simp only [sumRange, hadd, ih]

private theorem fpsLiftDeriv_mul {R : Type} (rR : CRing R) (D : R → R)
    (hadd : ∀ a b, D (rR.add a b) = rR.add (D a) (D b))
    (hmul : ∀ a b, D (rR.mul a b) = rR.add (rR.mul (D a) b) (rR.mul a (D b)))
    (f g : Nat → R) :
    fpsLiftDeriv D ((fpsCRing rR).mul f g) =
      (fpsCRing rR).add
        ((fpsCRing rR).mul (fpsLiftDeriv D f) g)
        ((fpsCRing rR).mul f (fpsLiftDeriv D g)) := by
  funext n
  simp only [fpsLiftDeriv, fpsCRing]
  rw [deriv_sumRange rR D hadd, ← sumRange_add]
  apply sumRange_congr
  intro k _
  exact hmul (f k) (g (n - k))

private def fps1Ring : CRing (Nat → Int) := fpsCRing intCRing
private def fps2Ring : CRing (Nat → Nat → Int) := fpsCRing fps1Ring
private def fps3Ring : CRing (Nat → Nat → Nat → Int) := fpsCRing fps2Ring
private def fps4Ring : CRing FPS4 := fpsCRing fps3Ring

private theorem fps1Ring_nsmul (k : Nat) (f : Nat → Int) (n4 : Nat) :
    crNsmul fps1Ring k f n4 = Int.ofNat k * f n4 := by
  induction k with
  | zero => simp [crNsmul, fps1Ring, fpsCRing, intCRing]
  | succ m ih =>
    change crNsmul fps1Ring m f n4 + f n4 = Int.ofNat (m + 1) * f n4
    rw [ih]
    have hsucc : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
    rw [hsucc, Int.add_mul, Int.one_mul]

private theorem fps2Ring_nsmul (k : Nat) (f : Nat → Nat → Int) (n3 n4 : Nat) :
    crNsmul fps2Ring k f n3 n4 = Int.ofNat k * f n3 n4 := by
  induction k with
  | zero => simp [crNsmul, fps2Ring, fps1Ring, fpsCRing, intCRing]
  | succ m ih =>
    change crNsmul fps2Ring m f n3 n4 + f n3 n4 = Int.ofNat (m + 1) * f n3 n4
    rw [ih]
    have hsucc : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
    rw [hsucc, Int.add_mul, Int.one_mul]

private theorem fps3Ring_nsmul (k : Nat) (f : Nat → Nat → Nat → Int) (n2 n3 n4 : Nat) :
    crNsmul fps3Ring k f n2 n3 n4 = Int.ofNat k * f n2 n3 n4 := by
  induction k with
  | zero => simp [crNsmul, fps3Ring, fps2Ring, fps1Ring, fpsCRing, intCRing]
  | succ m ih =>
    change crNsmul fps3Ring m f n2 n3 n4 + f n2 n3 n4 = Int.ofNat (m + 1) * f n2 n3 n4
    rw [ih]
    have hsucc : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
    rw [hsucc, Int.add_mul, Int.one_mul]

private theorem fps4PartDeriv_eq_0 (f : FPS4) :
    fps4PartDeriv 0 f = fpsDeriv fps3Ring f := by
  funext n1 n2 n3 n4
  change Int.ofNat (n1 + 1) * f (n1 + 1) n2 n3 n4 = crNsmul fps3Ring (n1 + 1) (f (n1 + 1)) n2 n3 n4
  exact (fps3Ring_nsmul (n1 + 1) (f (n1 + 1)) n2 n3 n4).symm

private theorem fps4PartDeriv_eq_1 (f : FPS4) :
    fps4PartDeriv 1 f = fpsLiftDeriv (fpsDeriv fps2Ring) f := by
  funext n1 n2 n3 n4
  change Int.ofNat (n2 + 1) * f n1 (n2 + 1) n3 n4 = crNsmul fps2Ring (n2 + 1) (f n1 (n2 + 1)) n3 n4
  exact (fps2Ring_nsmul (n2 + 1) (f n1 (n2 + 1)) n3 n4).symm

private theorem fps4PartDeriv_eq_2 (f : FPS4) :
    fps4PartDeriv 2 f = fpsLiftDeriv (fpsLiftDeriv (fpsDeriv fps1Ring)) f := by
  funext n1 n2 n3 n4
  change Int.ofNat (n3 + 1) * f n1 n2 (n3 + 1) n4 = crNsmul fps1Ring (n3 + 1) (f n1 n2 (n3 + 1)) n4
  exact (fps1Ring_nsmul (n3 + 1) (f n1 n2 (n3 + 1)) n4).symm

private theorem fps4PartDeriv_eq_3 (f : FPS4) :
    fps4PartDeriv 3 f = fpsLiftDeriv (fpsLiftDeriv (fpsLiftDeriv (fpsDeriv intCRing))) f := by
  funext n1 n2 n3 n4
  change Int.ofNat (n4 + 1) * f n1 n2 n3 (n4 + 1) = crNsmul intCRing (n4 + 1) (f n1 n2 n3 (n4 + 1))
  exact (intCRing_nsmul (n4 + 1) (f n1 n2 n3 (n4 + 1))).symm

private theorem fps4PartDeriv_add (i : Fin 4) (f g : FPS4) :
    fps4PartDeriv i (fps4Ring.add f g) = fps4Ring.add (fps4PartDeriv i f) (fps4PartDeriv i g) := by
  revert i; apply fin4_cases
  · rw [fps4PartDeriv_eq_0, fps4PartDeriv_eq_0, fps4PartDeriv_eq_0]; exact fpsDeriv_add fps3Ring f g
  · rw [fps4PartDeriv_eq_1, fps4PartDeriv_eq_1, fps4PartDeriv_eq_1]
    exact fpsLiftDeriv_add fps3Ring _ (fpsDeriv_add fps2Ring) f g
  · rw [fps4PartDeriv_eq_2, fps4PartDeriv_eq_2, fps4PartDeriv_eq_2]
    exact fpsLiftDeriv_add fps3Ring _ (fpsLiftDeriv_add fps2Ring _ (fpsDeriv_add fps1Ring)) f g
  · rw [fps4PartDeriv_eq_3, fps4PartDeriv_eq_3, fps4PartDeriv_eq_3]
    exact fpsLiftDeriv_add fps3Ring _ (fpsLiftDeriv_add fps2Ring _ (fpsLiftDeriv_add fps1Ring _ (fpsDeriv_add intCRing))) f g

private theorem fps4PartDeriv_mul (i : Fin 4) (f g : FPS4) :
    fps4PartDeriv i (fps4Ring.mul f g) =
      fps4Ring.add (fps4Ring.mul (fps4PartDeriv i f) g) (fps4Ring.mul f (fps4PartDeriv i g)) := by
  revert i; apply fin4_cases
  · rw [fps4PartDeriv_eq_0, fps4PartDeriv_eq_0, fps4PartDeriv_eq_0]; exact fpsDeriv_mul fps3Ring f g
  · rw [fps4PartDeriv_eq_1, fps4PartDeriv_eq_1, fps4PartDeriv_eq_1]
    exact fpsLiftDeriv_mul fps3Ring _ (fpsDeriv_add fps2Ring) (fpsDeriv_mul fps2Ring) f g
  · rw [fps4PartDeriv_eq_2, fps4PartDeriv_eq_2, fps4PartDeriv_eq_2]
    exact fpsLiftDeriv_mul fps3Ring _
      (fpsLiftDeriv_add fps2Ring _ (fpsDeriv_add fps1Ring))
      (fpsLiftDeriv_mul fps2Ring _ (fpsDeriv_add fps1Ring) (fpsDeriv_mul fps1Ring)) f g
  · rw [fps4PartDeriv_eq_3, fps4PartDeriv_eq_3, fps4PartDeriv_eq_3]
    exact fpsLiftDeriv_mul fps3Ring _
      (fpsLiftDeriv_add fps2Ring _ (fpsLiftDeriv_add fps1Ring _ (fpsDeriv_add intCRing)))
      (fpsLiftDeriv_mul fps2Ring _
        (fpsLiftDeriv_add fps1Ring _ (fpsDeriv_add intCRing))
        (fpsLiftDeriv_mul fps1Ring _ (fpsDeriv_add intCRing) (fpsDeriv_mul intCRing))) f g

private theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

private theorem fps4PartDeriv_comm (i j : Fin 4) (f : FPS4) :
    fps4PartDeriv i (fps4PartDeriv j f) = fps4PartDeriv j (fps4PartDeriv i f) := by
  funext n1 n2 n3 n4
  revert i; apply fin4_cases <;> (revert j; apply fin4_cases) <;>
    (try rfl) <;> exact int_mul_left_comm _ _ _

private theorem fps4Ring_one_eq :
    fps4Ring.one = fun n1 n2 n3 n4 => if n1 = 0 ∧ n2 = 0 ∧ n3 = 0 ∧ n4 = 0 then 1 else 0 := by
  funext n1 n2 n3 n4
  simp only [fps4Ring, fps3Ring, fps2Ring, fps1Ring, fpsCRing, intCRing]
  cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> rfl

/-! #### General 4-coordinate Lie–Rinehart construction from 4 commuting derivations -/

private def fin4Sum {R : Type} (rR : CRing R) (f : Fin 4 → R) : R :=
  rR.add (rR.add (f 0) (f 1)) (rR.add (f 2) (f 3))

private theorem fin4Sum_add {R : Type} (rR : CRing R) (f g : Fin 4 → R) :
    fin4Sum rR (fun i => rR.add (f i) (g i)) = rR.add (fin4Sum rR f) (fin4Sum rR g) := by
  simp only [fin4Sum]; ac_rfl

private theorem fin4Sum_neg {R : Type} (rR : CRing R) (f : Fin 4 → R) :
    fin4Sum rR (fun i => rR.neg (f i)) = rR.neg (fin4Sum rR f) := by
  simp only [fin4Sum, cr_neg_add]

private theorem fin4Sum_sub {R : Type} (rR : CRing R) (f g : Fin 4 → R) :
    fin4Sum rR (fun i => crSub rR (f i) (g i)) = crSub rR (fin4Sum rR f) (fin4Sum rR g) := by
  simp only [crSub, fin4Sum_add, fin4Sum_neg]

private theorem fin4Sum_mul_left {R : Type} (rR : CRing R) (a : R) (f : Fin 4 → R) :
    rR.mul a (fin4Sum rR f) = fin4Sum rR (fun i => rR.mul a (f i)) := by
  simp only [fin4Sum, rR.left_distrib]

private theorem fin4Sum_mul_right {R : Type} (rR : CRing R) (f : Fin 4 → R) (a : R) :
    rR.mul (fin4Sum rR f) a = fin4Sum rR (fun i => rR.mul (f i) a) := by
  simp only [fin4Sum, rR.right_distrib]

private theorem fin4Sum_swap {R : Type} (rR : CRing R) (F : Fin 4 → Fin 4 → R) :
    fin4Sum rR (fun i => fin4Sum rR (fun j => F i j)) =
    fin4Sum rR (fun j => fin4Sum rR (fun i => F i j)) := by
  simp only [fin4Sum]; ac_rfl

private theorem fin4Sum_congr {R : Type} (rR : CRing R) (f g : Fin 4 → R) (h : ∀ i, f i = g i) :
    fin4Sum rR f = fin4Sum rR g := by
  simp only [fin4Sum, h]

private def fin4Mod {R : Type} (rR : CRing R) : RMod rR (Fin 4 → R) where
  zero := fun _ => rR.zero
  add := fun X Y i => rR.add (X i) (Y i)
  neg := fun X i => rR.neg (X i)
  smul := fun a X i => rR.mul a (X i)
  add_assoc := fun X Y Z => funext fun i => rR.add_assoc (X i) (Y i) (Z i)
  zero_add := fun X => funext fun i => rR.zero_add (X i)
  add_zero := fun X => funext fun i => rR.add_zero (X i)
  add_left_neg := fun X => funext fun i => rR.add_left_neg (X i)
  add_comm := fun X Y => funext fun i => rR.add_comm (X i) (Y i)
  smul_add := fun a X Y => funext fun i => rR.left_distrib a (X i) (Y i)
  add_smul := fun a b X => funext fun i => rR.right_distrib a b (X i)
  mul_smul := fun a b X => funext fun i => rR.mul_assoc a b (X i)
  one_smul := fun X => funext fun i => rR.one_mul (X i)

private def coordAct {A : Type} (rA : CRing A) (D : Fin 4 → A → A) (X : Fin 4 → A) (f : A) : A :=
  fin4Sum rA (fun i => rA.mul (X i) (D i f))

private def coordBracket {A : Type} (rA : CRing A) (D : Fin 4 → A → A) (X Y : Fin 4 → A) : Fin 4 → A :=
  fun k => crSub rA (coordAct rA D X (Y k)) (coordAct rA D Y (X k))

private theorem coordAct_add_right {A : Type} (rA : CRing A) (D : Fin 4 → A → A)
    (hadd : ∀ i f g, D i (rA.add f g) = rA.add (D i f) (D i g)) (X : Fin 4 → A) (f g : A) :
    coordAct rA D X (rA.add f g) = rA.add (coordAct rA D X f) (coordAct rA D X g) := by
  simp only [coordAct, hadd, rA.left_distrib, fin4Sum_add]

private theorem coordAct_mul_right {A : Type} (rA : CRing A) (D : Fin 4 → A → A)
    (hmul : ∀ i f g, D i (rA.mul f g) = rA.add (rA.mul (D i f) g) (rA.mul f (D i g)))
    (X : Fin 4 → A) (f g : A) :
    coordAct rA D X (rA.mul f g) =
      rA.add (rA.mul (coordAct rA D X f) g) (rA.mul f (coordAct rA D X g)) := by
  simp only [coordAct, hmul, rA.left_distrib, fin4Sum_add, fin4Sum_mul_left, fin4Sum_mul_right]
  congr 1
  · apply fin4Sum_congr; intro i; exact (rA.mul_assoc (X i) (D i f) g).symm
  · apply fin4Sum_congr; intro i
    rw [← rA.mul_assoc, rA.mul_comm (X i) f, rA.mul_assoc]

private theorem coordAct_commutator {A : Type} (rA : CRing A) (D : Fin 4 → A → A)
    (hadd : ∀ i f g, D i (rA.add f g) = rA.add (D i f) (D i g))
    (hmul : ∀ i f g, D i (rA.mul f g) = rA.add (rA.mul (D i f) g) (rA.mul f (D i g)))
    (hcomm : ∀ i j f, D i (D j f) = D j (D i f))
    (X Y : Fin 4 → A) (f : A) :
    coordAct rA D (coordBracket rA D X Y) f =
      crSub rA (coordAct rA D X (coordAct rA D Y f)) (coordAct rA D Y (coordAct rA D X f)) := by
  have hXY : coordAct rA D X (coordAct rA D Y f) =
      rA.add
        (fin4Sum rA (fun k => rA.mul (coordAct rA D X (Y k)) (D k f)))
        (fin4Sum rA (fun i => fin4Sum rA (fun k => rA.mul (rA.mul (X i) (Y k)) (D i (D k f))))) := by
    simp only [coordAct]
    have h1 : ∀ i, D i (fin4Sum rA (fun k => rA.mul (Y k) (D k f))) =
        fin4Sum rA (fun k => rA.add (rA.mul (D i (Y k)) (D k f)) (rA.mul (Y k) (D i (D k f)))) := by
      intro i
      simp only [fin4Sum, hadd, hmul]
    have h2 : fin4Sum rA (fun i => rA.mul (X i) (D i (fin4Sum rA (fun k => rA.mul (Y k) (D k f))))) =
        fin4Sum rA (fun i =>
          rA.add (fin4Sum rA (fun k => rA.mul (rA.mul (X i) (D i (Y k))) (D k f)))
                 (fin4Sum rA (fun k => rA.mul (rA.mul (X i) (Y k)) (D i (D k f))))) := by
      apply fin4Sum_congr
      intro i
      rw [h1 i, fin4Sum_mul_left, ← fin4Sum_add]
      apply fin4Sum_congr
      intro k
      rw [rA.left_distrib, rA.mul_assoc, rA.mul_assoc]
    rw [h2, fin4Sum_add]
    congr 1
    rw [fin4Sum_swap]
    apply fin4Sum_congr
    intro k
    rw [fin4Sum_mul_right]
  have hYX : coordAct rA D Y (coordAct rA D X f) =
      rA.add
        (fin4Sum rA (fun k => rA.mul (coordAct rA D Y (X k)) (D k f)))
        (fin4Sum rA (fun i => fin4Sum rA (fun k => rA.mul (rA.mul (X i) (Y k)) (D i (D k f))))) := by
    simp only [coordAct]
    have h1 : ∀ k, D k (fin4Sum rA (fun i => rA.mul (X i) (D i f))) =
        fin4Sum rA (fun i => rA.add (rA.mul (D k (X i)) (D i f)) (rA.mul (X i) (D k (D i f)))) := by
      intro k
      simp only [fin4Sum, hadd, hmul]
    have h2 : fin4Sum rA (fun k => rA.mul (Y k) (D k (fin4Sum rA (fun i => rA.mul (X i) (D i f))))) =
        fin4Sum rA (fun k =>
          rA.add (fin4Sum rA (fun i => rA.mul (rA.mul (Y k) (D k (X i))) (D i f)))
                 (fin4Sum rA (fun i => rA.mul (rA.mul (X i) (Y k)) (D i (D k f))))) := by
      apply fin4Sum_congr
      intro k
      rw [h1 k, fin4Sum_mul_left, ← fin4Sum_add]
      apply fin4Sum_congr
      intro i
      rw [rA.left_distrib, ← rA.mul_assoc (Y k) (D k (X i)), ← rA.mul_assoc (Y k) (X i),
          rA.mul_comm (Y k) (X i), hcomm k i f]
    rw [h2, fin4Sum_add]
    congr 1
    · rw [fin4Sum_swap]
      apply fin4Sum_congr
      intro i
      rw [fin4Sum_mul_right]
    · exact fin4Sum_swap rA _
  rw [hXY, hYX]
  simp only [coordAct, coordBracket, cr_sub_mul, fin4Sum_sub]
  simp only [crSub, cr_neg_add]
  have hcancel : rA.add
      (rA.add (fin4Sum rA (fun k => rA.mul (fin4Sum rA (fun i => rA.mul (X i) (D i (Y k)))) (D k f)))
        (fin4Sum rA (fun i => fin4Sum rA (fun k => rA.mul (rA.mul (X i) (Y k)) (D i (D k f))))))
      (rA.add (rA.neg (fin4Sum rA (fun k => rA.mul (fin4Sum rA (fun i => rA.mul (Y i) (D i (X k)))) (D k f))))
        (rA.neg (fin4Sum rA (fun i => fin4Sum rA (fun k => rA.mul (rA.mul (X i) (Y k)) (D i (D k f))))))) =
      rA.add
        (rA.add (fin4Sum rA (fun i => fin4Sum rA (fun k => rA.mul (rA.mul (X i) (Y k)) (D i (D k f)))))
          (rA.neg (fin4Sum rA (fun i => fin4Sum rA (fun k => rA.mul (rA.mul (X i) (Y k)) (D i (D k f)))))))
        (rA.add (fin4Sum rA (fun k => rA.mul (fin4Sum rA (fun i => rA.mul (X i) (D i (Y k)))) (D k f)))
          (rA.neg (fin4Sum rA (fun k => rA.mul (fin4Sum rA (fun i => rA.mul (Y i) (D i (X k)))) (D k f))))) := by ac_rfl
  rw [hcancel, cr_add_right_neg, rA.zero_add]

private def mkCoordLR {A : Type} (rA : CRing A) (D : Fin 4 → A → A)
    (hadd : ∀ i f g, D i (rA.add f g) = rA.add (D i f) (D i g))
    (hmul : ∀ i f g, D i (rA.mul f g) = rA.add (rA.mul (D i f) g) (rA.mul f (D i g)))
    (hcomm : ∀ i j f, D i (D j f) = D j (D i f)) :
    LieRinehart A (Fin 4 → A) where
  ring := rA
  mod := fin4Mod rA
  act := coordAct rA D
  act_add_left := fun X Y f => by
    simp only [coordAct, fin4Mod, rA.right_distrib, fin4Sum_add]
  act_smul_left := fun a X f => by
    simp only [coordAct, fin4Mod, fin4Sum_mul_left]
    apply fin4Sum_congr; intro i; exact rA.mul_assoc a (X i) (D i f)
  act_add_right := coordAct_add_right rA D hadd
  act_mul_right := coordAct_mul_right rA D hmul
  bracket := coordBracket rA D
  bracket_self := fun X => funext fun k => cr_sub_self rA _
  bracket_add_left := fun X Y Z => funext fun k => by
    simp only [coordBracket, fin4Mod, coordAct, rA.right_distrib, hadd, rA.left_distrib,
               fin4Sum_add, crSub, cr_neg_add]
    ac_rfl
  bracket_add_right := fun X Y Z => funext fun k => by
    simp only [coordBracket, fin4Mod, coordAct, rA.right_distrib, hadd, rA.left_distrib,
               fin4Sum_add, crSub, cr_neg_add]
    ac_rfl
  bracket_smul_right := fun X a Y => funext fun k => by
    simp only [coordBracket, fin4Mod]
    rw [coordAct_mul_right rA D hmul]
    have hsm : coordAct rA D (fun i => rA.mul a (Y i)) (X k) = rA.mul a (coordAct rA D Y (X k)) := by
      simp only [coordAct, fin4Sum_mul_left]
      apply fin4Sum_congr; intro i; exact rA.mul_assoc a (Y i) (D i (X k))
    rw [hsm, cr_mul_sub]
    simp only [crSub, rA.add_assoc]
  bracket_act := coordAct_commutator rA D hadd hmul hcomm
  bracket_jacobi := fun X Y Z => funext fun k => by
    simp only [fin4Mod, coordBracket]
    have h1 := coordAct_commutator rA D hadd hmul hcomm X Y (Z k)
    have h2 := coordAct_commutator rA D hadd hmul hcomm Y Z (X k)
    have h3 := coordAct_commutator rA D hadd hmul hcomm Z X (Y k)
    have hsub : ∀ W f g, coordAct rA D W (crSub rA f g) = crSub rA (coordAct rA D W f) (coordAct rA D W g) := by
      intro W f g
      have hneg : ∀ u, coordAct rA D W (rA.neg u) = rA.neg (coordAct rA D W u) := fun u => by
        apply cr_neg_eq_of_add_eq_zero rA
        rw [← coordAct_add_right rA D hadd, cr_add_right_neg]
        apply cr_add_left_cancel rA (a := coordAct rA D W rA.zero)
        rw [← coordAct_add_right rA D hadd, rA.zero_add, rA.add_zero]
      rw [crSub, coordAct_add_right rA D hadd, hneg]; rfl
    rw [hsub, hsub, hsub, h1, h2, h3]
    simp only [crSub, cr_neg_add, cr_neg_neg]
    have hre : rA.add
        (rA.add
          (rA.add (rA.add (coordAct rA D X (coordAct rA D Y (Z k))) (rA.neg (coordAct rA D X (coordAct rA D Z (Y k)))))
            (rA.add (rA.neg (coordAct rA D Y (coordAct rA D Z (X k)))) (coordAct rA D Z (coordAct rA D Y (X k)))))
          (rA.add (rA.add (coordAct rA D Y (coordAct rA D Z (X k))) (rA.neg (coordAct rA D Y (coordAct rA D X (Z k)))))
            (rA.add (rA.neg (coordAct rA D Z (coordAct rA D X (Y k)))) (coordAct rA D X (coordAct rA D Z (Y k))))))
        (rA.add (rA.add (coordAct rA D Z (coordAct rA D X (Y k))) (rA.neg (coordAct rA D Z (coordAct rA D Y (X k)))))
          (rA.add (rA.neg (coordAct rA D X (coordAct rA D Y (Z k)))) (coordAct rA D Y (coordAct rA D X (Z k))))) =
        rA.add
          (rA.add
            (rA.add (rA.add (coordAct rA D X (coordAct rA D Y (Z k))) (rA.neg (coordAct rA D X (coordAct rA D Y (Z k)))))
              (rA.add (coordAct rA D Y (coordAct rA D X (Z k))) (rA.neg (coordAct rA D Y (coordAct rA D X (Z k))))))
            (rA.add (rA.add (coordAct rA D Y (coordAct rA D Z (X k))) (rA.neg (coordAct rA D Y (coordAct rA D Z (X k)))))
              (rA.add (coordAct rA D Z (coordAct rA D Y (X k))) (rA.neg (coordAct rA D Z (coordAct rA D Y (X k)))))))
          (rA.add (rA.add (coordAct rA D Z (coordAct rA D X (Y k))) (rA.neg (coordAct rA D Z (coordAct rA D X (Y k)))))
            (rA.add (coordAct rA D X (coordAct rA D Z (Y k))) (rA.neg (coordAct rA D X (coordAct rA D Z (Y k)))))) := by ac_rfl
    rw [hre]
    simp only [cr_add_right_neg, rA.zero_add]

private def fps4LR : LieRinehart FPS4 (Fin 4 → FPS4) :=
  mkCoordLR fps4Ring fps4PartDeriv fps4PartDeriv_add fps4PartDeriv_mul fps4PartDeriv_comm

private theorem fps4Basis_eq (i j : Fin 4) :
    fps4Basis i j = if i.val = j.val then fps4Ring.one else fps4Ring.zero := by
  rw [fps4Ring_one_eq]; rfl

private theorem fps4LR_act_basis (i : Fin 4) (f : FPS4) :
    fps4LR.act (fps4Basis i) f = fps4PartDeriv i f := by
  simp only [fps4LR, mkCoordLR, coordAct, fin4Sum, fps4Basis_eq]
  revert i; apply fin4_cases <;>
    simp [fin4_val_three, fps4Ring.one_mul, cr_zero_mul, fps4Ring.zero_add, fps4Ring.add_zero]

private theorem fps4PartDeriv_zero (i : Fin 4) :
    fps4PartDeriv i fps4Ring.zero = fps4Ring.zero := by
  funext n1 n2 n3 n4
  revert i; apply fin4_cases <;>
    simp [fps4PartDeriv, fps4Ring, fps3Ring, fps2Ring, fps1Ring, fpsCRing, intCRing]

private theorem fps4PartDeriv_one (i : Fin 4) :
    fps4PartDeriv i fps4Ring.one = fps4Ring.zero := by
  rw [fps4Ring_one_eq]
  funext n1 n2 n3 n4
  revert i; apply fin4_cases <;>
    simp [fps4PartDeriv, fps4Ring, fps3Ring, fps2Ring, fps1Ring, fpsCRing, intCRing]

private theorem fps4LR_bracket_basis (i j : Fin 4) :
    fps4LR.bracket (fps4Basis i) (fps4Basis j) = fps4LR.mod.zero := by
  funext k
  change crSub fps4Ring (fps4LR.act (fps4Basis i) (fps4Basis j k))
    (fps4LR.act (fps4Basis j) (fps4Basis i k)) = fps4Ring.zero
  rw [fps4LR_act_basis, fps4LR_act_basis, fps4Basis_eq, fps4Basis_eq]
  split <;> split <;> simp only [fps4PartDeriv_one, fps4PartDeriv_zero, cr_sub_self]

private theorem fps4PartDeriv_coord (i j : Fin 4) :
    fps4PartDeriv i (fps4Coord j) = if i.val = j.val then fps4Ring.one else fps4Ring.zero := by
  rw [fps4Ring_one_eq]
  funext n1 n2 n3 n4
  revert i; apply fin4_cases <;> (revert j; apply fin4_cases) <;>
    (simp only [fps4PartDeriv, fps4Coord, fps4Ring, fps3Ring, fps2Ring, fps1Ring, fpsCRing, intCRing,
                Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three];
     cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> simp)

private theorem fps4LR_act_coord (X : Fin 4 → FPS4) (i : Fin 4) :
    fps4LR.act X (fps4Coord i) = X i := by
  simp only [fps4LR, mkCoordLR, coordAct, fin4Sum, fps4PartDeriv_coord]
  revert i; apply fin4_cases <;>
    simp [fin4_val_three, fps4Ring.mul_one, cr_mul_zero, fps4Ring.zero_add, fps4Ring.add_zero]

private def fps4Frame : CoordFrame fps4LR 4 where
  coord := fps4Coord
  basis := fps4Basis
  dual := fun i j => by
    change fps4LR.act (fps4Basis i) (fps4Coord j) = if i.val = j.val then fps4Ring.one else fps4Ring.zero
    rw [fps4LR_act_basis, fps4PartDeriv_coord]
  expand := fun X => funext fun k => by
    simp only [finSumMod, fps4LR_act_coord]
    simp only [fps4LR, mkCoordLR, fin4Mod, fps4Basis_eq]
    revert k; apply fin4_cases <;>
      simp [fin4_val_three, fps4Ring.mul_one, cr_mul_zero, fps4Ring.zero_add, fps4Ring.add_zero]

/-! #### Standard Darboux form `S0` and non-closed almost-symplectic form `Snc` on `FPS4` -/

private theorem form1_fps4_expand (α : Form1 fps4LR) (Y : Fin 4 → FPS4) :
    α.eval Y =
      fps4Ring.add
        (fps4Ring.add (fps4Ring.mul (Y 0) (α.eval (fps4Basis 0)))
                      (fps4Ring.mul (Y 1) (α.eval (fps4Basis 1))))
        (fps4Ring.add (fps4Ring.mul (Y 2) (α.eval (fps4Basis 2)))
                      (fps4Ring.mul (Y 3) (α.eval (fps4Basis 3)))) := by
  calc α.eval Y
      = α.eval (finSumMod fps4LR.mod (fun i => fps4LR.mod.smul (fps4LR.act Y (fps4Frame.coord i)) (fps4Frame.basis i))) :=
        congrArg α.eval (fps4Frame.expand Y)
    _ = _ := by
        simp only [finSumMod, α.map_add, α.map_smul, form1_zero, fps4Frame, fps4LR_act_coord]
        change fps4Ring.add (fps4Ring.mul (Y 0) (α.eval (fps4Basis 0)))
          (fps4Ring.add (fps4Ring.mul (Y 1) (α.eval (fps4Basis 1)))
            (fps4Ring.add (fps4Ring.mul (Y 2) (α.eval (fps4Basis 2)))
              (fps4Ring.add (fps4Ring.mul (Y 3) (α.eval (fps4Basis 3))) fps4Ring.zero))) = _
        rw [fps4Ring.add_zero]
        ac_rfl

private def s0Form2 : Form2 fps4LR where
  eval := fun X Y =>
    fps4Ring.add
      (crSub fps4Ring (fps4Ring.mul (X 0) (Y 1)) (fps4Ring.mul (X 1) (Y 0)))
      (crSub fps4Ring (fps4Ring.mul (X 2) (Y 3)) (fps4Ring.mul (X 3) (Y 2)))
  alt := fun X => by
    dsimp only [fps4LR, mkCoordLR]
    rw [fps4Ring.mul_comm (X 1) (X 0), cr_sub_self,
        fps4Ring.mul_comm (X 3) (X 2), cr_sub_self, fps4Ring.zero_add]
  map_add_left := fun X Y Z => by
    simp only [fps4LR, mkCoordLR, fin4Mod, fps4Ring.right_distrib, crSub, cr_neg_add]; ac_rfl
  map_smul_left := fun a X Y => by
    simp only [fps4LR, mkCoordLR, fin4Mod, fps4Ring.left_distrib, cr_mul_sub, fps4Ring.mul_assoc]
  map_add_right := fun X Y Z => by
    simp only [fps4LR, mkCoordLR, fin4Mod, fps4Ring.left_distrib, crSub, cr_neg_add]; ac_rfl
  map_smul_right := fun a X Y => by
    simp only [fps4LR, mkCoordLR, fin4Mod, fps4Ring.left_distrib, cr_mul_sub]
    have hm : ∀ u v : FPS4, fps4Ring.mul u (fps4Ring.mul a v) = fps4Ring.mul a (fps4Ring.mul u v) :=
      fun u v => by rw [← fps4Ring.mul_assoc, fps4Ring.mul_comm u a, fps4Ring.mul_assoc]
    rw [hm, hm, hm, hm]

private def s0AlmostSymp : AlmostSymplectic fps4LR where
  ω := s0Form2
  sharp := fun α k =>
    match k with
    | ⟨0, _⟩ => α.eval (fps4Basis 1)
    | ⟨1, _⟩ => fps4Ring.neg (α.eval (fps4Basis 0))
    | ⟨2, _⟩ => α.eval (fps4Basis 3)
    | ⟨3, _⟩ => fps4Ring.neg (α.eval (fps4Basis 2))
  iota_sharp := fun α Y => by
    rw [form1_fps4_expand α Y]
    simp only [s0Form2, crSub, cr_neg_mul, cr_neg_neg]
    rw [fps4Ring.mul_comm (Y 0), fps4Ring.mul_comm (Y 1),
        fps4Ring.mul_comm (Y 2), fps4Ring.mul_comm (Y 3)]
    ac_rfl
  sharp_iota := fun X => funext fun k => by
    simp only [iota2, s0Form2, fps4Basis_eq]
    revert k; apply fin4_cases <;>
      simp [fin4_val_three, fps4Ring.mul_one, cr_mul_zero, crSub, cr_neg_zero, cr_neg_neg,
            fps4Ring.zero_add, fps4Ring.add_zero]

private theorem fps4PartDeriv_neg_one (c : Fin 4) :
    fps4PartDeriv c (fps4Ring.neg fps4Ring.one) = fps4Ring.zero := by
  have h : fps4LR.act (fps4Basis c) (fps4Ring.neg fps4Ring.one) =
      fps4Ring.neg (fps4LR.act (fps4Basis c) fps4Ring.one) :=
    lr_act_neg_right fps4LR (fps4Basis c) fps4Ring.one
  rw [fps4LR_act_basis, fps4LR_act_basis, fps4PartDeriv_one, cr_neg_zero] at h
  exact h

private theorem s0_isClosed : IsClosed2 fps4LR s0AlmostSymp.ω := by
  intro X Y Z
  have hact0 : ∀ c a b : Fin 4,
      fps4LR.act (fps4Basis c) (s0AlmostSymp.ω.eval (fps4Basis a) (fps4Basis b)) = fps4Ring.zero := by
    intro c a b
    rw [fps4LR_act_basis]
    simp only [s0AlmostSymp, s0Form2, fps4Basis_eq]
    revert a; apply fin4_cases <;> (revert b; apply fin4_cases) <;>
      simp [fin4_val_three, fps4Ring.one_mul, cr_zero_mul, cr_mul_zero, crSub, cr_neg_zero,
            fps4Ring.zero_add, fps4Ring.add_zero, fps4PartDeriv_zero,
            fps4PartDeriv_one, fps4PartDeriv_neg_one]
  have hbas : ∀ i j k : Fin 4,
      d2Eval fps4LR s0AlmostSymp.ω (fps4Basis i) (fps4Basis j) (fps4Basis k) = fps4Ring.zero := by
    intro i j k
    simp only [d2Eval, d2Raw, fps4LR_bracket_basis, form2_zero_left]
    rw [hact0 i j k, hact0 j i k, hact0 k i j]
    simp only [fps4LR, mkCoordLR, crSub, cr_neg_zero, fps4Ring.zero_add]
  have h1 : ∀ a b : Fin 4, d2Eval fps4LR s0AlmostSymp.ω (fps4Basis a) (fps4Basis b) Z = fps4Ring.zero := by
    intro a b
    rw [fps4Frame.expand Z]
    apply d2Eval_finSumMod3
    intro c
    dsimp only [fps4Frame]
    rw [d2Eval_smul3, hbas a b c]
    exact cr_mul_zero fps4Ring _
  have h2 : ∀ a : Fin 4, d2Eval fps4LR s0AlmostSymp.ω (fps4Basis a) Y Z = fps4Ring.zero := by
    intro a
    rw [fps4Frame.expand Y]
    apply d2Eval_finSumMod2
    intro b
    dsimp only [fps4Frame]
    rw [d2Eval_smul2, h1 a b]
    exact cr_mul_zero fps4Ring _
  rw [fps4Frame.expand X]
  apply d2Eval_finSumMod1
  intro a
  dsimp only [fps4Frame]
  rw [d2Eval_smul1, h2 a]
  exact cr_mul_zero fps4Ring _

/-! #### Invertibility of `1 + x₃` in `FPS4` and construction of `Snc` -/

private def fps4InvOnePlusX3 : FPS4 :=
  fun n1 n2 n3 n4 =>
    if n1 = 0 ∧ n2 = 0 ∧ n4 = 0 then (if n3 % 2 = 0 then 1 else -1) else 0

private def fpsConst {R : Type} (rR : CRing R) (c : R) : Nat → R :=
  fun n => if n = 0 then c else rR.zero

private theorem fpsConst_mul {R : Type} (rR : CRing R) (a b : R) :
    (fpsCRing rR).mul (fpsConst rR a) (fpsConst rR b) = fpsConst rR (rR.mul a b) := by
  funext n
  cases n with
  | zero =>
    simp only [fpsCRing, fpsConst, sumRange, Nat.sub_self, ite_true, rR.zero_add]
  | succ m =>
    simp only [fpsCRing, fpsConst, Nat.add_one_ne_zero, ite_false]
    rw [sumRange_succ_shift]
    simp only [ite_true, Nat.sub_zero, Nat.add_one_ne_zero, ite_false, cr_mul_zero, rR.zero_add]
    exact Eq.trans (sumRange_congr rR (m + 1) _ _ fun k _ => by
      simp only [cr_zero_mul]) (sumRange_zero rR (m + 1))

private theorem fpsConst_sumRange {R : Type} (rR : CRing R) (m : Nat) (f : Nat → R) :
    sumRange (fpsCRing rR) m (fun k => fpsConst rR (f k)) = fpsConst rR (sumRange rR m f) := by
  induction m with
  | zero =>
    funext n
    cases n <;> rfl
  | succ r ih =>
    simp only [sumRange, ih]
    funext n
    cases n with
    | zero => rfl
    | succ _ => simp only [fpsCRing, fpsConst, Nat.add_one_ne_zero, ite_false, rR.zero_add]

private theorem fps4_onePlusX3_mul_inv :
    fps4Ring.mul fps4OnePlusX3 fps4InvOnePlusX3 = fps4Ring.one := by
  let p1 : Nat → Int := fun n => if n = 0 ∨ n = 1 then 1 else 0
  let q1 : Nat → Int := fun n => if n % 2 = 0 then 1 else -1
  have hpq1 : fps1Ring.mul p1 q1 = fps1Ring.one := by
    funext n
    cases n with
    | zero => rfl
    | succ m =>
      simp only [fps1Ring, fpsCRing, Nat.add_one_ne_zero, ite_false]
      rw [sumRange_succ_shift, sumRange_succ_shift]
      have hz : sumRange intCRing m (fun k => intCRing.mul (p1 (k + 1 + 1)) (q1 (m + 1 - (k + 1 + 1)))) = intCRing.zero :=
        Eq.trans (sumRange_congr intCRing m _ _ fun k _ => by
          have h0 : p1 (k + 1 + 1) = 0 := by simp [p1]
          change p1 (k + 1 + 1) * q1 (m + 1 - (k + 1 + 1)) = 0
          rw [h0, Int.zero_mul]) (sumRange_zero intCRing m)
      rw [hz]
      simp only [intCRing, Int.add_zero]
      have hp0 : p1 0 = 1 := rfl
      have hp1 : p1 1 = 1 := rfl
      rw [hp0, hp1, Int.one_mul, Int.one_mul, Nat.sub_zero, Nat.add_sub_cancel]
      simp only [q1]
      split <;> split <;> omega
  let p2 : Nat → Nat → Int := fun n3 => fpsConst intCRing (p1 n3)
  let q2 : Nat → Nat → Int := fun n3 => fpsConst intCRing (q1 n3)
  have hpq2 : fps2Ring.mul p2 q2 = fps2Ring.one := by
    funext n3
    change sumRange (fpsCRing intCRing) (n3 + 1) (fun k => (fpsCRing intCRing).mul (fpsConst intCRing (p1 k)) (fpsConst intCRing (q1 (n3 - k)))) =
      fps2Ring.one n3
    have hcongr : sumRange (fpsCRing intCRing) (n3 + 1) (fun k => (fpsCRing intCRing).mul (fpsConst intCRing (p1 k)) (fpsConst intCRing (q1 (n3 - k)))) =
        sumRange (fpsCRing intCRing) (n3 + 1) (fun k => fpsConst intCRing (intCRing.mul (p1 k) (q1 (n3 - k)))) := by
      apply sumRange_congr
      intro k _
      exact fpsConst_mul intCRing (p1 k) (q1 (n3 - k))
    rw [hcongr, fpsConst_sumRange]
    have hev := congrFun hpq1 n3
    change sumRange intCRing (n3 + 1) (fun k => intCRing.mul (p1 k) (q1 (n3 - k))) = fps1Ring.one n3 at hev
    rw [hev]
    funext n4
    cases n3 <;> cases n4 <;> rfl
  have hp4 : fps4OnePlusX3 = fpsConst fps3Ring (fpsConst fps2Ring p2) := by
    funext n1 n2 n3 n4
    cases n1 <;> cases n2 <;> cases n4 <;> (try rfl)
    cases n3 with
    | zero => rfl
    | succ m => cases m <;> rfl
  have hq4 : fps4InvOnePlusX3 = fpsConst fps3Ring (fpsConst fps2Ring q2) := by
    funext n1 n2 n3 n4
    cases n1 <;> cases n2 <;> cases n4 <;> rfl
  rw [hp4, hq4]
  change (fpsCRing fps3Ring).mul (fpsConst fps3Ring (fpsConst fps2Ring p2))
    (fpsConst fps3Ring (fpsConst fps2Ring q2)) = fps4Ring.one
  rw [fpsConst_mul]
  change fpsConst fps3Ring ((fpsCRing fps2Ring).mul (fpsConst fps2Ring p2) (fpsConst fps2Ring q2)) = fps4Ring.one
  rw [fpsConst_mul, hpq2]
  funext n1 n2 n3 n4
  cases n1 <;> cases n2 <;> rfl

private def sncForm2 : Form2 fps4LR where
  eval := fun X Y =>
    fps4Ring.add
      (fps4Ring.mul fps4OnePlusX3
        (crSub fps4Ring (fps4Ring.mul (X 0) (Y 1)) (fps4Ring.mul (X 1) (Y 0))))
      (crSub fps4Ring (fps4Ring.mul (X 2) (Y 3)) (fps4Ring.mul (X 3) (Y 2)))
  alt := fun X => by
    dsimp only [fps4LR, mkCoordLR]
    rw [fps4Ring.mul_comm (X 1) (X 0), cr_sub_self, cr_mul_zero,
        fps4Ring.mul_comm (X 3) (X 2), cr_sub_self, fps4Ring.zero_add]
  map_add_left := fun X Y Z => by
    simp only [fps4LR, mkCoordLR, fin4Mod, fps4Ring.right_distrib, fps4Ring.left_distrib,
               crSub, cr_neg_add, cr_mul_neg]; ac_rfl
  map_smul_left := fun a X Y => by
    simp only [fps4LR, mkCoordLR, fin4Mod, fps4Ring.left_distrib, cr_mul_sub, fps4Ring.mul_assoc]
    have hm : ∀ u : FPS4, fps4Ring.mul fps4OnePlusX3 (fps4Ring.mul a u) =
        fps4Ring.mul a (fps4Ring.mul fps4OnePlusX3 u) :=
      fun u => by rw [← fps4Ring.mul_assoc, fps4Ring.mul_comm fps4OnePlusX3 a, fps4Ring.mul_assoc]
    rw [hm, hm]
  map_add_right := fun X Y Z => by
    simp only [fps4LR, mkCoordLR, fin4Mod, fps4Ring.left_distrib, crSub, cr_neg_add, cr_mul_neg]; ac_rfl
  map_smul_right := fun a X Y => by
    simp only [fps4LR, mkCoordLR, fin4Mod, fps4Ring.left_distrib, cr_mul_sub]
    have hm : ∀ u v : FPS4, fps4Ring.mul u (fps4Ring.mul a v) = fps4Ring.mul a (fps4Ring.mul u v) :=
      fun u v => by rw [← fps4Ring.mul_assoc, fps4Ring.mul_comm u a, fps4Ring.mul_assoc]
    rw [hm, hm, hm, hm, hm, hm]

private def sncAlmostSymp : AlmostSymplectic fps4LR where
  ω := sncForm2
  sharp := fun α k =>
    match k with
    | ⟨0, _⟩ => fps4Ring.mul fps4InvOnePlusX3 (α.eval (fps4Basis 1))
    | ⟨1, _⟩ => fps4Ring.neg (fps4Ring.mul fps4InvOnePlusX3 (α.eval (fps4Basis 0)))
    | ⟨2, _⟩ => α.eval (fps4Basis 3)
    | ⟨3, _⟩ => fps4Ring.neg (α.eval (fps4Basis 2))
  iota_sharp := fun α Y => by
    rw [form1_fps4_expand α Y]
    simp only [sncForm2, crSub, cr_neg_mul, cr_neg_neg, fps4Ring.left_distrib]
    rw [← fps4Ring.mul_assoc fps4OnePlusX3, ← fps4Ring.mul_assoc fps4OnePlusX3,
        ← fps4Ring.mul_assoc fps4OnePlusX3, ← fps4Ring.mul_assoc fps4OnePlusX3,
        fps4_onePlusX3_mul_inv, fps4Ring.one_mul, fps4Ring.one_mul]
    rw [fps4Ring.mul_comm (Y 0), fps4Ring.mul_comm (Y 1),
        fps4Ring.mul_comm (Y 2), fps4Ring.mul_comm (Y 3)]
    ac_rfl
  sharp_iota := fun X => funext fun k => by
    simp only [iota2, sncForm2, fps4Basis_eq]
    revert k; apply fin4_cases
    · simp [fin4_val_three, fps4Ring.mul_one, cr_mul_zero, crSub,
            cr_neg_zero, fps4Ring.add_zero]
      rw [← fps4Ring.mul_assoc, fps4Ring.mul_comm fps4InvOnePlusX3, fps4_onePlusX3_mul_inv, fps4Ring.one_mul]
    · simp [fin4_val_three, fps4Ring.mul_one, cr_mul_zero, crSub,
            cr_neg_zero, fps4Ring.add_zero, fps4Ring.zero_add, cr_mul_neg, cr_neg_neg]
      rw [← fps4Ring.mul_assoc, fps4Ring.mul_comm fps4InvOnePlusX3, fps4_onePlusX3_mul_inv, fps4Ring.one_mul]
    · simp [fin4_val_three, fps4Ring.mul_one, cr_mul_zero, crSub, cr_neg_zero,
            fps4Ring.zero_add, fps4Ring.add_zero]
    · simp [fin4_val_three, fps4Ring.mul_one, cr_mul_zero, crSub, cr_neg_zero, cr_neg_neg,
            fps4Ring.zero_add]

private theorem snc_d2_eval0 :
    fps4Eval0 (d2Eval fps4LR sncAlmostSymp.ω (fps4Basis 2) (fps4Basis 0) (fps4Basis 1)) = 1 := by
  simp only [d2Eval, d2Raw, fps4LR_bracket_basis, form2_zero_left, fps4LR_act_basis]
  have h01 : sncAlmostSymp.ω.eval (fps4Basis 0) (fps4Basis 1) = fps4OnePlusX3 := by
    simp [sncAlmostSymp, sncForm2, fps4Basis_eq, fin4_val_three,
          fps4Ring.one_mul, cr_mul_zero, crSub, cr_neg_zero, fps4Ring.add_zero, fps4Ring.mul_one]
  have h21 : sncAlmostSymp.ω.eval (fps4Basis 2) (fps4Basis 1) = fps4Ring.zero := by
    simp [sncAlmostSymp, sncForm2, fps4Basis_eq, fin4_val_three,
          cr_zero_mul, cr_mul_zero, crSub, cr_neg_zero, fps4Ring.add_zero]
  have h20 : sncAlmostSymp.ω.eval (fps4Basis 2) (fps4Basis 0) = fps4Ring.zero := by
    simp [sncAlmostSymp, sncForm2, fps4Basis_eq, fin4_val_three,
          cr_zero_mul, cr_mul_zero, crSub, cr_neg_zero, fps4Ring.add_zero]
  rw [h01, h21, h20, fps4PartDeriv_zero, fps4PartDeriv_zero]
  simp only [fps4LR, mkCoordLR, crSub, cr_neg_zero, fps4Ring.add_zero]
  rfl

private theorem snc_ham_x3 : hamVec sncAlmostSymp (fps4Coord 3) = fps4Basis 2 := by
  funext k
  simp only [hamVec, sncAlmostSymp, d0, fps4LR_act_basis, fps4PartDeriv_coord, fps4Basis_eq]
  revert k; apply fin4_cases <;> simp [fin4_val_three, cr_mul_zero, cr_neg_zero]

private theorem snc_lie_eval0 :
    fps4Eval0 (lie2Eval fps4LR (hamVec sncAlmostSymp (fps4Coord 3)) sncAlmostSymp.ω (fps4Basis 0) (fps4Basis 1)) = 1 := by
  rw [arnold_liouville_defect, snc_ham_x3]
  exact snc_d2_eval0

private theorem snc_ham_x0 :
    hamVec sncAlmostSymp (fps4Coord 0) = fps4LR.mod.smul (fps4Ring.neg fps4InvOnePlusX3) (fps4Basis 1) := by
  funext k
  simp only [hamVec, sncAlmostSymp, d0, fps4LR_act_basis, fps4PartDeriv_coord]
  simp only [fps4LR, mkCoordLR, fin4Mod, fps4Basis_eq]
  revert k; apply fin4_cases <;> simp [fin4_val_three, fps4Ring.mul_one, cr_mul_zero, cr_neg_zero]

private theorem snc_ham_x1 :
    hamVec sncAlmostSymp (fps4Coord 1) = fps4LR.mod.smul fps4InvOnePlusX3 (fps4Basis 0) := by
  funext k
  simp only [hamVec, sncAlmostSymp, d0, fps4LR_act_basis, fps4PartDeriv_coord]
  simp only [fps4LR, mkCoordLR, fin4Mod, fps4Basis_eq]
  revert k; apply fin4_cases <;> simp [fin4_val_three, fps4Ring.mul_one, cr_mul_zero, cr_neg_zero]

private theorem fps4Eval0_mul (f g : FPS4) :
    fps4Eval0 (fps4Ring.mul f g) = fps4Eval0 f * fps4Eval0 g := by
  simp only [fps4Eval0, fps4Ring, fps3Ring, fps2Ring, fps1Ring, fpsCRing, intCRing,
             sumRange, Nat.sub_self, Int.zero_add]

private theorem snc_jacobi_eval0 :
    fps4Eval0 (jacobiSum sncAlmostSymp (fps4Coord 0) (fps4Coord 1) (fps4Coord 3)) = 1 := by
  rw [poisson_jacobi_defect, snc_ham_x0, snc_ham_x1, snc_ham_x3]
  rw [d2Eval_smul1, d2Eval_smul2]
  have hperm : d2Eval fps4LR sncAlmostSymp.ω (fps4Basis 1) (fps4Basis 0) (fps4Basis 2) =
      fps4Ring.neg (d2Eval fps4LR sncAlmostSymp.ω (fps4Basis 2) (fps4Basis 0) (fps4Basis 1)) := by
    rw [d2Eval_skew12, d2Eval_skew23, d2Eval_skew12, cr_neg_neg]
    rfl
  rw [hperm]
  change fps4Eval0 (fps4Ring.mul (fps4Ring.neg fps4InvOnePlusX3)
    (fps4Ring.mul fps4InvOnePlusX3 (fps4Ring.neg (d2Eval fps4LR sncAlmostSymp.ω (fps4Basis 2) (fps4Basis 0) (fps4Basis 1))))) = 1
  rw [cr_mul_neg, cr_mul_neg, cr_neg_mul, cr_neg_neg]
  rw [fps4Eval0_mul, fps4Eval0_mul, snc_d2_eval0]
  rfl

private theorem snc_no_pullback_closed :
    ∀ {A2 V2 : Type} (L2 : LieRinehart A2 V2) (φ : LRMor fps4LR L2) (ω0 : Form2 L2),
      IsClosed2 L2 ω0 →
      ¬ (∀ X Y, (pullForm2 φ ω0).eval X Y = sncAlmostSymp.ω.eval X Y) := by
  intro A2 V2 L2 φ ω0 hcl heq
  have hd : d2Eval fps4LR sncAlmostSymp.ω (fps4Basis 2) (fps4Basis 0) (fps4Basis 1) = fps4Ring.zero := by
    have hsame : d2Eval fps4LR sncAlmostSymp.ω (fps4Basis 2) (fps4Basis 0) (fps4Basis 1) =
        d2Eval fps4LR (pullForm2 φ ω0) (fps4Basis 2) (fps4Basis 0) (fps4Basis 1) := by
      simp only [d2Eval, d2Raw, heq]
    rw [hsame, pull_d2Eval, hcl, pull_zero]
    rfl
  have h1 := snc_d2_eval0
  rw [hd] at h1
  exact absurd h1 (by decide)

end OMA.P_mo_268685

theorem OMA.solution : type_of% @OMA.S_mo_268685.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A V L
    exact ⟨OMA.P_mo_268685.d1_d0_eq_zero L,
           OMA.P_mo_268685.d2_d1_eq_zero L,
           OMA.P_mo_268685.cartan_magic_1 L,
           OMA.P_mo_268685.cartan_magic_2 L,
           OMA.P_mo_268685.cartan_commutator L⟩
  · intro A V L S
    exact ⟨OMA.P_mo_268685.arnold_liouville_defect L S,
           OMA.P_mo_268685.arnold_commutator_defect L S,
           OMA.P_mo_268685.poisson_jacobi_defect L S,
           OMA.P_mo_268685.berndt_moser_defect L⟩
  · intro A V L n F S
    exact OMA.P_mo_268685.pillar2B_proof L n F S
  · intro A1 V1 A2 V2 L1 L2 φ ω
    exact ⟨OMA.P_mo_268685.pull_d2Eval L1 L2 φ ω,
           fun hcl X Y Z => by rw [OMA.P_mo_268685.pull_d2Eval, hcl, OMA.P_mo_268685.pull_zero]⟩
  · refine ⟨OMA.P_mo_268685.fps4LR, OMA.P_mo_268685.fps4Frame,
            OMA.P_mo_268685.s0AlmostSymp, OMA.P_mo_268685.sncAlmostSymp,
            rfl, OMA.P_mo_268685.fps4Ring_one_eq, fun _ _ _ _ _ _ => rfl,
            OMA.P_mo_268685.fps4LR_act_basis, OMA.P_mo_268685.fps4LR_bracket_basis,
            rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
            OMA.P_mo_268685.s0_isClosed, OMA.P_mo_268685.snc_d2_eval0,
            OMA.P_mo_268685.snc_lie_eval0, OMA.P_mo_268685.snc_jacobi_eval0,
            OMA.P_mo_268685.snc_no_pullback_closed⟩
