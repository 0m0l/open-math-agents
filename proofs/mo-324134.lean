import OMAStatements.S_mo_324134
import Mathlib

-- Problem: mo-324134
-- Upstream: https://mathoverflow.net/questions/324134
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_324134
open OMA.S_mo_324134

instance (W : QVec) : Zero W.carrier := ⟨W.zero⟩
instance (W : QVec) : Add W.carrier := ⟨W.add⟩
instance (W : QVec) : Neg W.carrier := ⟨W.neg⟩
instance (V : QVec) : AddCommGroup V.carrier where
  zero := V.zero
  add := V.add
  neg := V.neg
  add_assoc := V.add_assoc
  add_comm := V.add_comm
  zero_add := V.zero_add
  add_zero a := (V.add_comm _ _).trans (V.zero_add a)
  neg_add_cancel := V.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

instance (V : QVec) : Module ℚ V.carrier where
  smul := V.smul
  one_smul := V.one_smul
  mul_smul := V.mul_smul
  smul_add := V.smul_add
  add_smul := V.add_smul
  smul_zero r := by
    apply add_left_cancel (a := V.smul r V.zero)
    change V.add _ (V.smul r V.zero) = V.add _ V.zero
    rw [← V.smul_add, V.zero_add, V.add_comm, V.zero_add]
  zero_smul a := by
    apply add_left_cancel (a := V.smul 0 a)
    change V.add _ (V.smul 0 a) = V.add _ V.zero
    rw [← V.add_smul, zero_add, V.add_comm, V.zero_add]

variable (V : QVec)
lemma addE (a b : V.carrier) : V.add a b = a + b := rfl
lemma smulE (r : ℚ) (a : V.carrier) : V.smul r a = r • a := rfl
lemma zeroE : V.zero = 0 := rfl

variable (L : LInf3) (x y z : L.V.carrier)

lemma distadd21 (a b d : L.V.carrier) :
  (L.l₂ a (L.V.add d b)) = L.V.add (L.l₂ a d) (L.l₂ a b) := by
  rw [L.l₂_comm, L.l₂_add_left]
  simp only [L.l₂_comm]

lemma distadd31 (a b c d : L.V.carrier) :
  (L.l₃ a (L.V.add d b) c) = L.V.add (L.l₃ a d c) (L.l₃ a b c) := by
  rw [L.l₃_swap12, L.l₃_add_1]
  simp only [L.l₃_swap12, L.l₃_swap23]

lemma distadd32 (a b c d : L.V.carrier) :
  (L.l₃ a b (L.V.add d c)) = L.V.add (L.l₃ a b d) (L.l₃ a b c) := by
  rw [L.l₃_swap23 a b, L.l₃_swap12, L.l₃_add_1]
  simp only [L.l₃_swap12, L.l₃_swap23]

lemma distsmul21 (r : ℚ) (a b : L.V.carrier) :
  (L.l₂ a (L.V.smul r b)) = L.V.smul r (L.l₂ a b) := by
  rw [L.l₂_comm, L.l₂_smul_left]
  simp only [L.l₂_comm]

lemma distsmul31 (r : ℚ) (a b c : L.V.carrier) :
  (L.l₃ a (L.V.smul r b) c) = L.V.smul r (L.l₃ a b c) := by
  rw [L.l₃_swap12, L.l₃_smul_1]
  simp only [L.l₃_swap12]

lemma distsmul32 (r : ℚ) (a b c : L.V.carrier) :
  (L.l₃ a b (L.V.smul r c)) = L.V.smul r (L.l₃ a b c) := by
  rw [L.l₃_swap23 a b, L.l₃_swap12, L.l₃_smul_1]
  simp only [L.l₃_swap12, L.l₃_swap23]

lemma expand : mcCurv L (L.V.add x y) =
    L.V.add (L.V.add (L.V.add (mcCurv L x) (twist1 L x y))
      (L.V.smul (1 / 2) (twist2 L x y y))) (L.V.smul (1 / 6) (L.l₃ y y y)) := by
  simp only [mcCurv, twist1, twist2, L.l₁_add, L.l₂_add_left, L.l₃_add_1,
    distadd21, distadd32, L.l₂_comm, L.l₃_swap12, L.l₃_swap23]
  simp only [addE, smulE]
  module

lemma combine {a b : V.carrier} (r : ℚ) (ha : a = V.zero) (hb : b = V.zero) :
    V.add a (V.smul r b) = V.zero := by
  rw [ha, hb, V.zero_add, smulE, zeroE, smul_zero]

lemma square : L.V.add (twist1 L x (twist1 L x y)) (twist2 L x (mcCurv L x) y) = L.V.zero := by
  refine Eq.trans ?_ (combine L.V (1/24) (combine L.V (1/6) (combine L.V (1/2) (combine L.V 1 (L.st1 y) (L.st2 x y)) (L.st3 x x y)) (L.st4 x x x y)) (L.st5 x x x x y))
  simp only [mcCurv, twist1, twist2, L.l₁_add, L.l₂_add_left,
    L.l₁_smul, L.l₂_smul_left, distadd21, distadd31, distadd32, distsmul21, distsmul31, distsmul32]
  simp only [L.l₂_comm, L.l₃_swap12, L.l₃_swap23, addE, smulE]
  module

lemma leib : L.V.add (L.V.add (L.V.add (twist1 L x (twist2 L x y z))
      (twist2 L x (twist1 L x y) z)) (twist2 L x y (twist1 L x z)))
      (L.l₃ (mcCurv L x) y z) = L.V.zero := by
  refine Eq.trans ?_ (combine L.V (1/6) (combine L.V (1/2) (combine L.V 1 (L.st2 y z) (L.st3 x y z)) (L.st4 x x y z)) (L.st5 x x x y z))
  simp only [mcCurv, twist1, twist2, L.l₁_add, L.l₂_add_left, L.l₃_add_1,
    L.l₂_smul_left, L.l₃_smul_1, distadd21, distadd31, distadd32, distsmul21, distsmul31, distsmul32]
  simp only [L.l₂_comm, L.l₃_swap12, L.l₃_swap23, addE, smulE]
  module

lemma binzero : L.l₂ L.V.zero y = L.V.zero := by
  have h := L.l₂_smul_left 0 L.V.zero y
  simpa only [smulE, zeroE, zero_smul] using h

lemma trizero : L.l₃ L.V.zero y z = L.V.zero := by
  have h := L.l₃_smul_1 0 L.V.zero y z
  simpa only [smulE, zeroE, zero_smul] using h

lemma rightzero (a : V.carrier) : V.add a V.zero = a :=
  (V.add_comm _ _).trans (V.zero_add _)

def plane : QVec where
  carrier := ℚ × ℚ
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· • ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_left_neg := neg_add_cancel
  one_smul := one_smul ℚ
  mul_smul := mul_smul
  smul_add := smul_add
  add_smul := add_smul

def model : LInf3 where
  V := plane
  l₁ _ := (0, 0)
  l₂ _ _ := (0, 0)
  l₃ a b c := (0, a.1 * b.1 * c.1)
  l₁_add := by intros; simp [plane]
  l₁_smul := by intros; simp [plane]
  l₂_comm := by intros; rfl
  l₂_add_left := by intros; simp [plane]
  l₂_smul_left := by intros; simp [plane]
  l₃_swap12 := by intros; simp [plane, mul_comm]
  l₃_swap23 := by intros; simp [plane, mul_right_comm]
  l₃_add_1 := by
    intro a b c d
    simp [plane]
    change (a.1 + b.1) * c.1 * d.1 = _
    ring
  l₃_smul_1 := by
    intro r a b c
    simp [plane, mul_assoc]
    change r * a.1 * (b.1 * c.1) = _
    ring
  st1 := by intros; rfl
  st2 := by intros; simp [plane]
  st3 := by intros; simp [plane]
  st4 := by intros; simp [plane]
  st5 := by intros; simp [plane]


end OMA.Aux_mo_324134

open OMA.S_mo_324134 OMA.Aux_mo_324134

theorem OMA.solution : type_of% @OMA.S_mo_324134.main := by
  refine ⟨expand, ?_, ?_, ?_, ?_⟩
  · intro L x y h
    unfold IsStrictMC at h
    unfold IsHomotopyMC
    rw [expand, mcCurv, h, L.V.zero_add]
  · intro L x y h
    unfold IsHomotopyMC at *
    rw [expand, h, L.V.zero_add]
  · intro L x
    refine ⟨square L x, leib L x, ?_⟩
    intro h
    unfold IsHomotopyMC at h
    constructor
    · intro y
      have e := square L x y
      rw [h, twist2, binzero, L.l₃_swap12, trizero, L.V.zero_add, rightzero] at e
      exact e
    · intro y z
      have e := leib L x y z
      rw [h, trizero, rightzero] at e
      exact e
  · refine ⟨model, (1, 0), (-1, 0), ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have e := congrArg (fun p : ℚ × ℚ => p.1) h
      exact one_ne_zero (show (1 : ℚ) = 0 from e)
    · intro h
      have e := congrArg (fun p : ℚ × ℚ => p.1) h
      exact neg_ne_zero.mpr one_ne_zero (show (-1 : ℚ) = 0 from e)
    · change (0 : ℚ × ℚ) + (1 / 2 : ℚ) • (0 : ℚ × ℚ) = 0
      simp
    · intro h
      have e := congrArg (fun p : ℚ × ℚ => p.2) h
      change (0 : ℚ) + (1 / 2) * 0 + (1 / 6) * (1 * 1 * 1) = 0 at e
      norm_num at e
    · change (0 : ℚ × ℚ) + (1 / 2 : ℚ) • (0 : ℚ × ℚ) +
        (1 / 6 : ℚ) • ((0, (1 + -1) * (1 + -1) * (1 + -1)) : ℚ × ℚ) = 0
      norm_num [Prod.ext_iff]
