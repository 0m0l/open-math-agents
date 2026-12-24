import OMAStatements.S_mo_459341
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_459341

namespace OMA.P_mo_459341

instance (K : FieldData) : CommRing K.Carrier :=
  letI : Add K.Carrier := ⟨K.add⟩
  letI : Neg K.Carrier := ⟨K.neg⟩
  letI : Mul K.Carrier := ⟨K.mul⟩
  letI : Zero K.Carrier := ⟨K.zero⟩
  letI : One K.Carrier := ⟨K.one⟩
  CommRing.ofMinimalAxioms K.add_assoc K.zero_add
    (fun a => (K.add_comm (K.neg a) a).trans (K.add_neg a))
    K.mul_assoc K.mul_comm K.one_mul K.left_distrib

lemma add_eq (K : FieldData) (a b : K.Carrier) : K.add a b = a + b := rfl
lemma mul_eq (K : FieldData) (a b : K.Carrier) : K.mul a b = a * b := rfl
lemma neg_eq (K : FieldData) (a : K.Carrier) : K.neg a = -a := rfl
lemma zero_eq (K : FieldData) : K.zero = (0 : K.Carrier) := rfl
lemma one_eq (K : FieldData) : K.one = (1 : K.Carrier) := rfl
lemma sub_eq (K : FieldData) (a b : K.Carrier) : K.sub a b = a - b :=
  (sub_eq_add_neg a b).symm

lemma cancel (K : FieldData) {a b : K.Carrier} (ha : a ≠ 0) (h : a * b = 0) : b = 0 := by
  have hi : a * K.inv a = 1 := K.mul_inv_cancel a ha
  linear_combination K.inv a * h - b * hi

lemma mat_assoc (K : FieldData) (A B C : Mat2 K) :
    (A.mul B).mul C = A.mul (B.mul C) := by
  simp only [Mat2.mul, add_eq, mul_eq]
  congr 1 <;> ring

lemma mat_left (K : FieldData) (A : Mat2 K) : (Mat2.id K).mul A = A := by
  cases A
  simp [Mat2.id, Mat2.mul, add_eq, mul_eq, zero_eq, one_eq]

lemma mat_right (K : FieldData) (A : Mat2 K) : A.mul (Mat2.id K) = A := by
  cases A
  simp [Mat2.id, Mat2.mul, add_eq, mul_eq, zero_eq, one_eq]

lemma conj_iff (K : FieldData) (P : GL2 K) (A B : Mat2 K) :
    (P.mat.mul A).mul P.inv = B ↔ P.mat.mul A = B.mul P.mat := by
  constructor
  · intro h
    rw [← h, mat_assoc, P.inv_mul, mat_right]
  · intro h
    rw [h, mat_assoc, P.mul_inv, mat_right]

def ident (K : FieldData) : GL2 K :=
  ⟨Mat2.id K, Mat2.id K, mat_left K _, mat_left K _⟩

lemma props (K : FieldData) (l : K.Carrier) (hl : l ≠ K.zero) :
    IsSL2 (hypergeomLS K l).M0.mat ∧ IsSL2 (hypergeomLS K l).M1.mat ∧
    IsSL2 (hypergeomLS K l).Minf.mat ∧
    IsUnipotent2 K (hypergeomLS K l).M0.mat ∧
    IsUnipotent2 K (hypergeomLS K l).M1.mat ∧
    IsIrreduciblePair K (hypergeomLS K l).M0.mat (hypergeomLS K l).M1.mat := by
  have hn : (1 : K.Carrier) ≠ 0 := Ne.symm K.zero_ne_one
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  all_goals dsimp only [IsSL2, hypergeomLS, Mat2.det, Mat2.id, Mat2.zero, Mat2.sub,
    Mat2.neg, Mat2.add, Mat2.mul, IsIrreduciblePair, HasInvariantLine]
  · simp [sub_eq, mul_eq, zero_eq, one_eq]
  · simp [sub_eq, mul_eq, zero_eq, one_eq]
  · simp [sub_eq, mul_eq, add_eq, neg_eq, one_eq]
  · exact fun h => hn (congrArg Mat2.b h)
  · simp [mul_eq, add_eq, neg_eq, zero_eq, one_eq]
  · exact fun h => hl (congrArg Mat2.c h)
  · simp [mul_eq, add_eq, neg_eq, zero_eq, one_eq]
  · rintro ⟨x, y, a, b, hxy, e₁, e₂, e₃, e₄⟩
    simp [mul_eq, add_eq, zero_eq, one_eq] at e₁ e₂ e₃ e₄
    have hy : y = 0 := by
      by_contra h
      have ha : a - 1 = 0 := cancel K h (by linear_combination -e₂)
      apply h
      linear_combination e₁ + x * ha
    subst y
    simp [zero_eq] at e₄ hxy
    exact hxy (cancel K hl e₄)

lemma localPair (K : FieldData) (l m : K.Carrier) (hl : l ≠ K.zero) (hm : m ≠ K.zero) :
    SameLocalMonodromyAt01 (hypergeomLS K l) (hypergeomLS K m) := by
  have el : l * K.inv l = 1 := K.mul_inv_cancel l hl
  have em : m * K.inv m = 1 := K.mul_inv_cancel m hm
  have e : m * K.inv l * (l * K.inv m) = 1 := by
    linear_combination (m * K.inv m) * el + em
  let P : GL2 K :=
    ⟨⟨1, 0, 0, m * K.inv l⟩, ⟨1, 0, 0, l * K.inv m⟩,
      by simp [Mat2.mul, Mat2.id, add_eq, mul_eq, zero_eq, one_eq, e],
      by simp [Mat2.mul, Mat2.id, add_eq, mul_eq, zero_eq, one_eq, mul_comm (l * K.inv m), e]⟩
  refine ⟨⟨ident K, (conj_iff K _ _ _).2 ?_⟩, ⟨P, (conj_iff K _ _ _).2 ?_⟩⟩
  · change Mat2.mul (Mat2.id K) _ = Mat2.mul _ (Mat2.id K)
    rw [mat_left, mat_right] <;> rfl
  · simp [P, hypergeomLS, Mat2.mul, add_eq, mul_eq, zero_eq, one_eq]
    linear_combination m * el

lemma globalPair (K : FieldData) (l m : K.Carrier) :
    GlobalIso (hypergeomLS K l) (hypergeomLS K m) ↔ l = m := by
  constructor
  · rintro ⟨P, h₀, h₁⟩
    have h₀ := (conj_iff K _ _ _).1 h₀
    have h₁ := (conj_iff K _ _ _).1 h₁
    have hc := congrArg Mat2.a h₀
    have ha := congrArg Mat2.b h₀
    have hm := congrArg Mat2.c h₁
    simp [hypergeomLS, Mat2.mul, add_eq, mul_eq, zero_eq, one_eq] at hc ha hm
    have hd : P.mat.d ≠ 0 := by
      intro h
      have e := congrArg Mat2.d P.mul_inv
      apply K.zero_ne_one
      simpa [Mat2.mul, Mat2.id, add_eq, mul_eq, zero_eq, one_eq, hc, h] using e
    have ha' : P.mat.a = P.mat.d := by linear_combination ha
    rw [ha'] at hm
    have : l - m = 0 := cancel K hd (by linear_combination hm)
    exact sub_eq_zero.mp this
  · rintro rfl
    refine ⟨ident K, (conj_iff K _ _ _).2 ?_, (conj_iff K _ _ _).2 ?_⟩
    all_goals change Mat2.mul (Mat2.id K) _ = Mat2.mul _ (Mat2.id K)
    all_goals rw [mat_left, mat_right]

lemma charEval (K : FieldData) (x t : K.Carrier) (hx : x ≠ K.zero) :
    CharPolyEval K (hypergeomLS K (katzParam K x)).Minf.mat t =
      K.mul (K.sub t x) (K.sub t (K.inv x)) := by
  have e : x * K.inv x = 1 := K.mul_inv_cancel x hx
  simp only [CharPolyEval, hypergeomLS, katzParam, Mat2.tr, Mat2.det, sub_eq, add_eq,
    mul_eq, one_eq, neg_eq]
  linear_combination -e

lemma katzPair (K : FieldData) (x y : K.Carrier) (hx : x ≠ K.zero) (hy : y ≠ K.zero) :
    GlobalIso (hypergeomLS K (katzParam K x)) (hypergeomLS K (katzParam K y)) ↔
      x = y ∨ x = K.inv y := by
  rw [globalPair]
  have ex : x * K.inv x = 1 := K.mul_inv_cancel x hx
  have ey : y * K.inv y = 1 := K.mul_inv_cancel y hy
  constructor
  · intro h
    have e : (x - y) * (x - K.inv y) = 0 := by
      simp only [katzParam, sub_eq, add_eq, one_eq] at h
      linear_combination x * h - ex + ey
    by_cases hxy : x = y
    · exact Or.inl hxy
    · exact Or.inr (sub_eq_zero.mp (cancel K (sub_ne_zero.mpr hxy) e))
  · rintro (rfl | h)
    · rfl
    have ei : K.inv x - y = 0 := cancel K hx (by rw [mul_sub, ex, h, mul_comm, ey, sub_self])
    simp only [katzParam, sub_eq, add_eq, one_eq]
    linear_combination h + ei

end OMA.P_mo_459341

open OMA.P_mo_459341

theorem OMA.solution : type_of% @OMA.S_mo_459341.main := by
  refine ⟨props, localPair, globalPair, charEval, katzPair, ?_, ?_, ?_⟩
  · intro K X Y
    simp [DualMat2.mul, congK1Embed, mat_left, mat_right, DualMat2.id,
      Mat2.add, Mat2.neg, Mat2.zero, zero_eq, add_eq, neg_eq, add_comm]
  · rintro K ⟨l, m, hl, hm, hne⟩ G D f r hf hr
    exact ⟨_, _, fun h => hne ((globalPair K l m).1 (hf _ _ h)), hr _ _ (localPair K l m hl hm)⟩
  · let l := katzParam F7 ⟨2, by decide⟩
    let m := katzParam F7 ⟨3, by decide⟩
    have hl : l ≠ F7.zero := by change (4 : Fin 7) ≠ 0; decide
    have hm : m ≠ F7.zero := by change (6 : Fin 7) ≠ 0; decide
    have hne : l ≠ m := by change (4 : Fin 7) ≠ 6; decide
    exact ⟨(props F7 l hl).2.2.2.2.2, (props F7 m hm).2.2.2.2.2, localPair F7 l m hl hm,
      fun h => hne ((globalPair F7 l m).1 h)⟩
