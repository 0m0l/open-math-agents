import OMAStatements.S_arxiv_2302_10162

namespace Disproof2302_10162

open OMA.S_arxiv_2302_10162

structure GF27 where
  c0 : ZMod 3
  c1 : ZMod 3
  c2 : ZMod 3
  deriving DecidableEq

lemma GF27.ext {x y : GF27} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) :
    x = y := by
  cases x; cases y; simp_all

def gfAdd (x y : GF27) : GF27 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩
def gfNeg (x : GF27) : GF27 := ⟨-x.c0, -x.c1, -x.c2⟩
def gfSub (x y : GF27) : GF27 := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩
def gfMul (x y : GF27) : GF27 :=
  let s := x.c1 * y.c2 + x.c2 * y.c1
  let d := x.c2 * y.c2
  ⟨x.c0 * y.c0 - s,
   x.c0 * y.c1 + x.c1 * y.c0 + s - d,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + d⟩

instance : Zero GF27 := ⟨⟨0, 0, 0⟩⟩
instance : One GF27 := ⟨⟨1, 0, 0⟩⟩
instance : Add GF27 := ⟨gfAdd⟩
instance : Neg GF27 := ⟨gfNeg⟩
instance : Sub GF27 := ⟨gfSub⟩
instance : Mul GF27 := ⟨gfMul⟩
instance : NatCast GF27 := ⟨fun n => ⟨n, 0, 0⟩⟩
instance : IntCast GF27 := ⟨fun n => ⟨n, 0, 0⟩⟩

lemma zero_c0 : (0 : GF27).c0 = 0 := rfl
lemma zero_c1 : (0 : GF27).c1 = 0 := rfl
lemma zero_c2 : (0 : GF27).c2 = 0 := rfl
lemma one_c0 : (1 : GF27).c0 = 1 := rfl
lemma one_c1 : (1 : GF27).c1 = 0 := rfl
lemma one_c2 : (1 : GF27).c2 = 0 := rfl
lemma add_c0 (x y : GF27) : (x + y).c0 = x.c0 + y.c0 := rfl
lemma add_c1 (x y : GF27) : (x + y).c1 = x.c1 + y.c1 := rfl
lemma add_c2 (x y : GF27) : (x + y).c2 = x.c2 + y.c2 := rfl
lemma neg_c0 (x : GF27) : (-x).c0 = -x.c0 := rfl
lemma neg_c1 (x : GF27) : (-x).c1 = -x.c1 := rfl
lemma neg_c2 (x : GF27) : (-x).c2 = -x.c2 := rfl
lemma sub_c0 (x y : GF27) : (x - y).c0 = x.c0 - y.c0 := rfl
lemma sub_c1 (x y : GF27) : (x - y).c1 = x.c1 - y.c1 := rfl
lemma sub_c2 (x y : GF27) : (x - y).c2 = x.c2 - y.c2 := rfl
lemma mul_c0 (x y : GF27) : (x * y).c0 = x.c0 * y.c0 - (x.c1 * y.c2 + x.c2 * y.c1) := rfl
lemma mul_c1 (x y : GF27) : (x * y).c1 =
    x.c0 * y.c1 + x.c1 * y.c0 + (x.c1 * y.c2 + x.c2 * y.c1) - x.c2 * y.c2 := rfl
lemma mul_c2 (x y : GF27) : (x * y).c2 =
    x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + x.c2 * y.c2 := rfl
lemma natCast_c0 (n : ℕ) : (n : GF27).c0 = n := rfl
lemma natCast_c1 (n : ℕ) : (n : GF27).c1 = 0 := rfl
lemma natCast_c2 (n : ℕ) : (n : GF27).c2 = 0 := rfl
lemma intCast_c0 (n : ℤ) : (n : GF27).c0 = n := rfl
lemma intCast_c1 (n : ℤ) : (n : GF27).c1 = 0 := rfl
lemma intCast_c2 (n : ℤ) : (n : GF27).c2 = 0 := rfl

instance : CommRing GF27 where
  add_assoc a b c := by apply GF27.ext <;> simp only [add_c0, add_c1, add_c2] <;> ring
  zero_add a := by apply GF27.ext <;> simp only [add_c0, add_c1, add_c2, zero_c0, zero_c1, zero_c2] <;> ring
  add_zero a := by apply GF27.ext <;> simp only [add_c0, add_c1, add_c2, zero_c0, zero_c1, zero_c2] <;> ring
  nsmul := nsmulRec
  add_comm a b := by apply GF27.ext <;> simp only [add_c0, add_c1, add_c2] <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by apply GF27.ext <;> simp only [add_c0, add_c1, add_c2, neg_c0, neg_c1, neg_c2, zero_c0, zero_c1, zero_c2] <;> ring
  sub_eq_add_neg a b := by apply GF27.ext <;> simp only [sub_c0, sub_c1, sub_c2, add_c0, add_c1, add_c2, neg_c0, neg_c1, neg_c2] <;> ring
  mul_assoc a b c := by apply GF27.ext <;> simp only [mul_c0, mul_c1, mul_c2] <;> ring
  zero_mul a := by apply GF27.ext <;> simp only [mul_c0, mul_c1, mul_c2, zero_c0, zero_c1, zero_c2] <;> ring
  mul_zero a := by apply GF27.ext <;> simp only [mul_c0, mul_c1, mul_c2, zero_c0, zero_c1, zero_c2] <;> ring
  one_mul a := by apply GF27.ext <;> simp only [mul_c0, mul_c1, mul_c2, one_c0, one_c1, one_c2] <;> ring
  mul_one a := by apply GF27.ext <;> simp only [mul_c0, mul_c1, mul_c2, one_c0, one_c1, one_c2] <;> ring
  npow := npowRec
  mul_comm a b := by apply GF27.ext <;> simp only [mul_c0, mul_c1, mul_c2] <;> ring
  left_distrib a b c := by apply GF27.ext <;> simp only [mul_c0, mul_c1, mul_c2, add_c0, add_c1, add_c2] <;> ring
  right_distrib a b c := by apply GF27.ext <;> simp only [mul_c0, mul_c1, mul_c2, add_c0, add_c1, add_c2] <;> ring
  natCast_zero := by apply GF27.ext <;> simp only [natCast_c0, natCast_c1, natCast_c2, zero_c0, zero_c1, zero_c2] <;> rfl
  natCast_succ n := by apply GF27.ext <;> simp only [natCast_c0, natCast_c1, natCast_c2, add_c0, add_c1, add_c2, one_c0, one_c1, one_c2] <;> simp
  intCast_ofNat n := by apply GF27.ext <;> simp only [intCast_c0, intCast_c1, intCast_c2, natCast_c0, natCast_c1, natCast_c2] <;> simp
  intCast_negSucc n := by apply GF27.ext <;> simp only [intCast_c0, intCast_c1, intCast_c2, neg_c0, neg_c1, neg_c2, natCast_c0, natCast_c1, natCast_c2] <;> simp

def gfInv (x : GF27) : GF27 :=
  if x = 0 then 0
  else
    let x2 := x * x
    let x4 := x2 * x2
    let x8 := x4 * x4
    let x16 := x8 * x8
    x16 * x8 * x

instance : Inv GF27 := ⟨gfInv⟩

lemma gf27_mul_inv_cancel : ∀ a : GF27, a ≠ 0 → a * a⁻¹ = 1 := by
  rintro ⟨a0, a1, a2⟩ ha
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;>
    (try exact absurd rfl ha) <;> decide

instance : Field GF27 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  div := fun a b => a * b⁻¹
  div_eq_mul_inv := fun _ _ => rfl
  zpow := zpowRec
  mul_inv_cancel := gf27_mul_inv_cancel
  inv_zero := by decide
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

def allGF27List : List GF27 :=
  (List.finRange 3).flatMap fun a =>
    (List.finRange 3).flatMap fun b =>
      (List.finRange 3).map fun c => ⟨a, b, c⟩

instance : Fintype GF27 where
  elems := ⟨Multiset.ofList allGF27List, by decide⟩
  complete x := by
    rcases x with ⟨a, b, c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

lemma gf27_card : Fintype.card GF27 = 3 ^ 3 := by decide

lemma bks_pt_false : bks (K := GF27) 3 (.affine ⟨0, 1, 0⟩ ⟨0, 0, 0⟩) = false := by
  decide

lemma inBase_pt_false : inBase (K := GF27) 3 (.affine ⟨0, 1, 0⟩ ⟨0, 0, 0⟩) = false := by
  decide

lemma vert_ne_four :
    intersection (bks (K := GF27) 3) (.vertical ⟨0, 1, 0⟩) ≠ 4 := by
  decide

lemma slope_ne_four :
    ∀ m : GF27,
      intersection (bks (K := GF27) 3) (.slope m (-(m * ⟨0, 1, 0⟩))) ≠ 4 := by
  rintro ⟨m0, m1, m2⟩
  fin_cases m0 <;> fin_cases m1 <;> fin_cases m2 <;> decide

end Disproof2302_10162

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2302_10162.main) := by
  intro hmain
  have h2 := hmain.2.1 3 (Nat.Prime.isPrimePow (by norm_num)) (by norm_num)
    Disproof2302_10162.GF27 Disproof2302_10162.gf27_card
  have hiff := h2.1 (.affine ⟨0, 1, 0⟩ ⟨0, 0, 0⟩) Disproof2302_10162.bks_pt_false
  have huncov : ¬ OMA.S_arxiv_2302_10162.Covered
      (OMA.S_arxiv_2302_10162.bks (K := Disproof2302_10162.GF27) 3) 4
      (.affine ⟨0, 1, 0⟩ ⟨0, 0, 0⟩) := by
    rintro ⟨l, hl, hcard⟩
    cases l with
    | slope m b =>
      simp only [OMA.S_arxiv_2302_10162.incident] at hl
      have hb : b = -(m * ⟨0, 1, 0⟩) := by
        have h0 : (⟨0, 0, 0⟩ : Disproof2302_10162.GF27) = 0 := rfl
        rw [h0] at hl
        exact eq_neg_of_add_eq_zero_right hl.symm
      rw [hb] at hcard
      exact Disproof2302_10162.slope_ne_four m hcard
    | vertical a =>
      simp only [OMA.S_arxiv_2302_10162.incident] at hl
      rw [← hl] at hcard
      exact Disproof2302_10162.vert_ne_four hcard
    | infinity =>
      simp [OMA.S_arxiv_2302_10162.incident] at hl
  have hinbase := hiff.mp huncov
  rw [Disproof2302_10162.inBase_pt_false] at hinbase
  cases hinbase
