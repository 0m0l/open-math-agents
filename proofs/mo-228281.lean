import OMAStatements.S_mo_228281
import Mathlib

namespace OMA228281
open OMA.S_mo_228281
variable {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]

theorem exchange (x y : K) (hx : 0 < x) (hy : 0 < y) :
    (∀ k : ℕ, 0 < a2Seq x y k) ∧
    a2Seq x y 2 = (1 + y) / x ∧
    a2Seq x y 3 = (1 + x + y) / (x * y) ∧
    a2Seq x y 4 = (1 + x) / y ∧
    (∀ k : ℕ, a2Seq x y (k + 5) = a2Seq x y k) := by
  have hp (k : ℕ) : 0 < a2Seq x y k := by
    induction k using Nat.twoStepInduction with
    | zero => exact hx
    | one => exact hy
    | more k hk hk' =>
      exact div_pos (add_pos zero_lt_one hk') hk
  have h2 : a2Seq x y 2 = (1 + y) / x := rfl
  have h3 : a2Seq x y 3 = (1 + x + y) / (x * y) := by
    change (1 + a2Seq x y 2) / y = _
    rw [h2]
    field_simp
    ring
  have h4 : a2Seq x y 4 = (1 + x) / y := by
    change (1 + a2Seq x y 3) / a2Seq x y 2 = _
    rw [h3, h2]
    have hy' : 0 < 1 + y := by positivity
    field_simp
    ring
  have h5 : a2Seq x y 5 = x := by
    change (1 + a2Seq x y 4) / a2Seq x y 3 = _
    rw [h4, h3]
    have hxy : 0 < 1 + x + y := by positivity
    field_simp
    ring
  have h6 : a2Seq x y 6 = y := by
    change (1 + a2Seq x y 5) / a2Seq x y 4 = _
    rw [h5, h4]
    have hx' : 0 < 1 + x := by positivity
    field_simp
  refine ⟨hp, h2, h3, h4, ?_⟩
  intro k
  induction k using Nat.twoStepInduction with
  | zero => exact h5
  | one => exact h6
  | more k hk hk' =>
    change (1 + a2Seq x y (k + 1 + 5)) / a2Seq x y (k + 5) =
      (1 + a2Seq x y (k + 1)) / a2Seq x y k
    rw [hk, hk']

theorem flip (a b c d : K × K) (h₁ : 0 < orient2D a b c)
    (h₂ : 0 < orient2D a c d) :
    segProperIntersect a c b d ↔ 0 < orient2D b c d ∧ 0 < orient2D d a b := by
  have h₃ : orient2D a c b = - orient2D a b c := by unfold orient2D; ring
  have h₄ : orient2D b d c = - orient2D b c d := by unfold orient2D; ring
  have h₅ : orient2D b d a = orient2D d a b := by unfold orient2D; ring
  have h₆ : orient2D b c d + orient2D d a b =
    orient2D a b c + orient2D a c d := by unfold orient2D; ring
  simp only [segProperIntersect, h₃, h₄, h₅]
  constructor
  · intro ⟨_, h⟩
    rcases h with h | h <;> constructor <;> linarith [h.1, h.2]
  · intro ⟨h, h'⟩
    exact ⟨Or.inr ⟨by linarith, h₂⟩, Or.inl ⟨h', by linarith⟩⟩

def p5 : Fin 5 → K × K := ![(0, 0), (3, 0), (4, 1), (4, 2), (3, 4)]
def p3 : Fin 5 → K × K := ![(0, 0), (2, 1), (2, 2), (3, 4), (0, 1)]
def p2 : Fin 5 → K × K := ![(0, 0), (4, 2), (3, 2), (3, 4), (1, 4)]
def p1 : Fin 5 → K × K := ![(0, 0), (4, 1), (1, 1), (4, 3), (1, 2)]

private theorem areaFive (P : Fin 5 → K × K) :
    polyArea2 P = 0 + det2 (P ⟨0, by decide⟩) (P ⟨1, by decide⟩) +
      det2 (P ⟨1, by decide⟩) (P ⟨2, by decide⟩) +
      det2 (P ⟨2, by decide⟩) (P ⟨3, by decide⟩) +
      det2 (P ⟨3, by decide⟩) (P ⟨4, by decide⟩) +
      det2 (P ⟨4, by decide⟩) (P ⟨0, by decide⟩) := rfl

private theorem simpleExamples :
    IsSimpleCCWPolygon (p5 (K := K)) ∧ IsSimpleCCWPolygon (p3 (K := K)) ∧
    IsSimpleCCWPolygon (p2 (K := K)) ∧ IsSimpleCCWPolygon (p1 (K := K)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    refine ⟨by decide, ?_, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [p5, p3, p2, p1]
    · intro i
      fin_cases i <;> simp [p5, p3, p2, p1, finNext, finPrev] <;> norm_num [orient2D]
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [finNext, Fin.ext_iff, p5, p3, p2, p1] <;>
        norm_num [segIntersect, segProperIntersect, onSeg, orient2D]
    · rw [areaFive]
      simp [p5, p3, p2, p1]
      norm_num [det2]

private theorem allFive {F : Fin 5 → Prop} :
    (∀ i, F i) ↔ F ⟨0, by decide⟩ ∧ F ⟨1, by decide⟩ ∧ F ⟨2, by decide⟩ ∧
      F ⟨3, by decide⟩ ∧ F ⟨4, by decide⟩ := by
  constructor
  · intro h
    exact ⟨h _, h _, h _, h _, h _⟩
  · intro ⟨h0, h1, h2, h3, h4⟩ i
    fin_cases i <;> assumption

private theorem exampleDiags :
    (IsInternalDiag (p5 (K := K)) ⟨0, by decide⟩ ⟨2, by decide⟩ ∧
      IsInternalDiag (p5 (K := K)) ⟨0, by decide⟩ ⟨3, by decide⟩ ∧
      IsInternalDiag (p5 (K := K)) ⟨1, by decide⟩ ⟨3, by decide⟩ ∧
      IsInternalDiag (p5 (K := K)) ⟨1, by decide⟩ ⟨4, by decide⟩ ∧
      IsInternalDiag (p5 (K := K)) ⟨2, by decide⟩ ⟨4, by decide⟩) ∧
    (IsInternalDiag (p3 (K := K)) ⟨0, by decide⟩ ⟨2, by decide⟩ ∧
      IsInternalDiag (p3 (K := K)) ⟨0, by decide⟩ ⟨3, by decide⟩ ∧
      ¬ IsInternalDiag (p3 (K := K)) ⟨1, by decide⟩ ⟨3, by decide⟩ ∧
      IsInternalDiag (p3 (K := K)) ⟨1, by decide⟩ ⟨4, by decide⟩ ∧
      IsInternalDiag (p3 (K := K)) ⟨2, by decide⟩ ⟨4, by decide⟩) ∧
    (IsInternalDiag (p2 (K := K)) ⟨0, by decide⟩ ⟨2, by decide⟩ ∧
      IsInternalDiag (p2 (K := K)) ⟨0, by decide⟩ ⟨3, by decide⟩ ∧
      ¬ IsInternalDiag (p2 (K := K)) ⟨1, by decide⟩ ⟨3, by decide⟩ ∧
      ¬ IsInternalDiag (p2 (K := K)) ⟨1, by decide⟩ ⟨4, by decide⟩ ∧
      IsInternalDiag (p2 (K := K)) ⟨2, by decide⟩ ⟨4, by decide⟩) ∧
    (IsInternalDiag (p1 (K := K)) ⟨0, by decide⟩ ⟨2, by decide⟩ ∧
      ¬ IsInternalDiag (p1 (K := K)) ⟨0, by decide⟩ ⟨3, by decide⟩ ∧
      ¬ IsInternalDiag (p1 (K := K)) ⟨1, by decide⟩ ⟨3, by decide⟩ ∧
      ¬ IsInternalDiag (p1 (K := K)) ⟨1, by decide⟩ ⟨4, by decide⟩ ∧
      IsInternalDiag (p1 (K := K)) ⟨2, by decide⟩ ⟨4, by decide⟩) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp only [IsInternalDiag, allFive] <;>
    simp [p5, p3, p2, p1, finNext, finPrev, Fin.ext_iff] <;>
    norm_num [inCCWCone, onSeg, segProperIntersect, orient2D]

private theorem valid0 (P : Fin 5 → K × K) :
    IsValidPentTriang P .t02_03 ↔
      IsInternalDiag P ⟨0, by decide⟩ ⟨2, by decide⟩ ∧ IsInternalDiag P ⟨0, by decide⟩ ⟨3, by decide⟩ := Iff.rfl

private theorem valid1 (P : Fin 5 → K × K) :
    IsValidPentTriang P .t02_24 ↔
      IsInternalDiag P ⟨0, by decide⟩ ⟨2, by decide⟩ ∧ IsInternalDiag P ⟨2, by decide⟩ ⟨4, by decide⟩ := Iff.rfl

private theorem valid2 (P : Fin 5 → K × K) :
    IsValidPentTriang P .t03_13 ↔
      IsInternalDiag P ⟨0, by decide⟩ ⟨3, by decide⟩ ∧ IsInternalDiag P ⟨1, by decide⟩ ⟨3, by decide⟩ := Iff.rfl

private theorem valid3 (P : Fin 5 → K × K) :
    IsValidPentTriang P .t13_14 ↔
      IsInternalDiag P ⟨1, by decide⟩ ⟨3, by decide⟩ ∧ IsInternalDiag P ⟨1, by decide⟩ ⟨4, by decide⟩ := Iff.rfl

private theorem valid4 (P : Fin 5 → K × K) :
    IsValidPentTriang P .t14_24 ↔
      IsInternalDiag P ⟨1, by decide⟩ ⟨4, by decide⟩ ∧ IsInternalDiag P ⟨2, by decide⟩ ⟨4, by decide⟩ := Iff.rfl

theorem gap (P : Fin 5 → K × K) :
    pentTriangCount P ≠ 4 ∧
    (pentInternalDiagCount P ≤ 4 → pentTriangCount P ≤ 3) := by
  classical
  by_cases a : IsInternalDiag P ⟨0, by decide⟩ ⟨2, by decide⟩ <;>
  by_cases b : IsInternalDiag P ⟨0, by decide⟩ ⟨3, by decide⟩ <;>
  by_cases c : IsInternalDiag P ⟨1, by decide⟩ ⟨3, by decide⟩ <;>
  by_cases d : IsInternalDiag P ⟨1, by decide⟩ ⟨4, by decide⟩ <;>
  by_cases e : IsInternalDiag P ⟨2, by decide⟩ ⟨4, by decide⟩ <;>
  simp only [pentTriangCount, pentInternalDiagCount, valid0, valid1, valid2, valid3, valid4,
    a, b, c, d, e, true_and, and_true, false_and, and_false, if_true, if_false] <;> decide

theorem pentagons :
    ∃ P₅ P₃ P₂ P₁ : Fin 5 → K × K,
      (IsSimpleCCWPolygon P₅ ∧ ¬ HasReflexVertex P₅ ∧
        pentInternalDiagCount P₅ = 5 ∧ pentTriangCount P₅ = 5 ∧
        (∀ T : PentTriang, IsValidPentTriang P₅ T ∧ pentFlipDegree P₅ T = 2)) ∧
      (IsSimpleCCWPolygon P₃ ∧ HasReflexVertex P₃ ∧
        pentInternalDiagCount P₃ = 4 ∧ pentTriangCount P₃ = 3 ∧
        IsValidPentTriang P₃ .t02_03 ∧ pentFlipDegree P₃ .t02_03 = 1 ∧
        IsValidPentTriang P₃ .t02_24 ∧ pentFlipDegree P₃ .t02_24 = 2 ∧
        IsValidPentTriang P₃ .t14_24 ∧ pentFlipDegree P₃ .t14_24 = 1) ∧
      (IsSimpleCCWPolygon P₂ ∧ HasReflexVertex P₂ ∧
        pentInternalDiagCount P₂ = 3 ∧ pentTriangCount P₂ = 2 ∧
        IsValidPentTriang P₂ .t02_03 ∧ IsValidPentTriang P₂ .t02_24 ∧
        pentFlipAdj P₂ .t02_03 .t02_24 ∧
        (∀ T : PentTriang, IsValidPentTriang P₂ T →
          (pentTriangDiags T).1 = (⟨0, by decide⟩, ⟨2, by decide⟩) ∨
          (pentTriangDiags T).2 = (⟨0, by decide⟩, ⟨2, by decide⟩))) ∧
      (IsSimpleCCWPolygon P₁ ∧ HasReflexVertex P₁ ∧
        pentInternalDiagCount P₁ = 2 ∧ pentTriangCount P₁ = 1 ∧
        IsValidPentTriang P₁ .t02_24 ∧ pentFlipDegree P₁ .t02_24 = 0) := by
  classical
  obtain ⟨s5, s3, s2, s1⟩ := simpleExamples (K := K)
  obtain ⟨⟨a5,b5,c5,d5,e5⟩, ⟨a3,b3,c3,d3,e3⟩, ⟨a2,b2,c2,d2,e2⟩, ⟨a1,b1,c1,d1,e1⟩⟩ :=
    exampleDiags (K := K)
  have r5 : ¬ HasReflexVertex (p5 (K := K)) := by
    rintro ⟨i, h⟩
    fin_cases i <;> simp [p5, finNext, finPrev] at h <;> norm_num [orient2D] at h
  have r3 : HasReflexVertex (p3 (K := K)) := by
    refine ⟨⟨2, by decide⟩, ?_⟩
    simp [p3, finNext, finPrev]
    norm_num [orient2D]
  have r2 : HasReflexVertex (p2 (K := K)) := by
    refine ⟨⟨2, by decide⟩, ?_⟩
    simp [p2, finNext, finPrev]
    norm_num [orient2D]
  have r1 : HasReflexVertex (p1 (K := K)) := by
    refine ⟨⟨2, by decide⟩, ?_⟩
    simp [p1, finNext, finPrev]
    norm_num [orient2D]
  refine ⟨p5, p3, p2, p1, ⟨s5,r5,?_⟩, ⟨s3,r3,?_⟩, ⟨s2,r2,?_⟩, ⟨s1,r1,?_⟩⟩
  all_goals
    simp only [pentInternalDiagCount, pentTriangCount, valid0, valid1, valid2, valid3, valid4,
      a5,b5,c5,d5,e5,a3,b3,c3,d3,e3,a2,b2,c2,d2,e2,a1,b1,c1,d1,e1,
      true_and, and_true, false_and, and_false, if_true, if_false]
    norm_num
  · intro T
    cases T <;>
      simp only [pentFlipDegree, pentFlipAdj, valid0, valid1, valid2, valid3, valid4,
        a5,b5,c5,d5,e5, true_and, and_true, pentTriangDiags] <;> decide
  · simp only [pentFlipDegree, pentFlipAdj, valid0, valid1, valid2, valid3, valid4,
      a3,b3,c3,d3,e3, true_and, and_true, false_and, and_false, pentTriangDiags] <;> decide
  · constructor
    · simp only [pentFlipAdj, valid0, valid1, a2,b2,e2, true_and, pentTriangDiags]
      decide
    · intro T
      cases T <;>
        simp only [valid0, valid1, valid2, valid3, valid4, a2,b2,c2,d2,e2,
          true_and, and_true, false_and, and_false, pentTriangDiags] <;> decide
  · simp only [pentFlipDegree, pentFlipAdj, valid0, valid1, valid2, valid3, valid4,
      a1,b1,c1,d1,e1, true_and, and_true, false_and, and_false, pentTriangDiags] <;> decide

private theorem cyc (a b c : K × K) :
    orient2D a b c = orient2D b c a := by
  unfold orient2D
  ring

private theorem swap (a b c : K × K) :
    orient2D a b c = -orient2D b a c := by
  unfold orient2D
  ring

private theorem noProper {a b c d : K × K}
    (h : (0 < orient2D a b c ∧ 0 < orient2D a b d) ∨
      (orient2D a b c < 0 ∧ orient2D a b d < 0)) :
    ¬ segProperIntersect a b c d := by
  rintro ⟨h', _⟩
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rcases h' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> linarith

private theorem noHit {a b c d : K × K}
    (h : (0 < orient2D a b c ∧ 0 < orient2D a b d) ∨
      (orient2D a b c < 0 ∧ orient2D a b d < 0))
    (ha : orient2D c d a ≠ 0) (hb : orient2D c d b ≠ 0) :
    ¬ segIntersect a b c d := by
  have hc : orient2D a b c ≠ 0 := h.elim (fun h => h.1.ne') (fun h => h.1.ne)
  have hd : orient2D a b d ≠ 0 := h.elim (fun h => h.2.ne') (fun h => h.2.ne)
  simp [segIntersect, onSeg, noProper h, ha, hb, hc, hd]

private theorem hitComm (a b c d : K × K) :
    segIntersect a b c d ↔ segIntersect c d a b := by
  unfold segIntersect segProperIntersect
  tauto

private theorem nextVal {n : ℕ} (i : Fin n) :
    (finNext i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  change (i.val + 1) % n = _
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i.val + 1 = n by omega, Nat.mod_self]

private theorem prevVal {n : ℕ} (i : Fin n) :
    (finPrev i).val = if i.val = 0 then n - 1 else i.val - 1 := by
  change (i.val + n - 1) % n = _
  split_ifs with h
  · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show i.val + n - 1 = i.val - 1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

private def point (n i : ℕ) : K × K :=
  ((i : K), if i = 0 then 0 else -((i : K)^2 + (n : K)^2))

private theorem fromApex (n : ℕ) {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j < n) :
    0 < orient2D (point (K := K) n 0) (point n i) (point n j) := by
  have hiK : (0 : K) < (i : K) := by exact_mod_cast hi
  have hijK : (i : K) < (j : K) := by exact_mod_cast hij
  have hjK : (j : K) < (n : K) := by exact_mod_cast hj
  have hnj : (0 : K) < (n : K) := hiK.trans (hijK.trans hjK)
  have hp : (i : K) * (j : K) < (n : K) * (n : K) :=
    (mul_lt_mul_of_pos_left hjK hiK).trans
      (mul_lt_mul_of_pos_right (hijK.trans hjK) hnj)
  have he : orient2D (point (K := K) n 0) (point n i) (point n j) =
      ((j : K) - i) * ((n : K)^2 - (i : K) * j) := by
    simp [point, orient2D, hi.ne', (hi.trans hij).ne']
    ring
  rw [he, pow_two]
  exact mul_pos (sub_pos.mpr hijK) (sub_pos.mpr hp)

private theorem chainFormula (n : ℕ) {i j k : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    orient2D (point (K := K) n i) (point n j) (point n k) =
      -(((j : K) - i) * ((k : K) - j) * ((k : K) - i)) := by
  simp [orient2D, point, hi.ne', hj.ne', hk.ne']
  ring

private theorem chainTurn (n : ℕ) {i j k : ℕ} (hi : 0 < i) (hij : i < j) (hjk : j < k) :
    orient2D (point (K := K) n i) (point n j) (point n k) < 0 := by
  have hijK : (i : K) < (j : K) := by exact_mod_cast hij
  have hjkK : (j : K) < (k : K) := by exact_mod_cast hjk
  rw [chainFormula n hi (hi.trans hij) (hi.trans (hij.trans hjk))]
  exact neg_lt_zero.mpr (mul_pos (mul_pos (sub_pos.mpr hijK) (sub_pos.mpr hjkK))
    (sub_pos.mpr (hijK.trans hjkK)))

private theorem apexNe (n : ℕ) {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hj' : j < n) (hi' : i < n) (hij : i ≠ j) :
    orient2D (point (K := K) n 0) (point n i) (point n j) ≠ 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact (fromApex n hi h hj').ne'
  · rw [cyc, swap (point n i) (point n j), cyc (point n j) (point n i),
      cyc (point n i) (point n 0)]
    exact neg_ne_zero.mpr (fromApex n hj h hi').ne'

private theorem pointNe (n : ℕ) {i j k : ℕ} (hi : i < n) (hj : j < n)
    (hk : k < n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    orient2D (point (K := K) n i) (point n j) (point n k) ≠ 0 := by
  by_cases h₁ : i = 0
  · subst i
    exact apexNe n (by omega) (by omega) hk hj hjk
  by_cases h₂ : j = 0
  · subst j
    rw [cyc]
    exact apexNe n (by omega) (by omega) hi hk hik.symm
  by_cases h₃ : k = 0
  · subst k
    rw [← cyc (point n 0)]
    exact apexNe n (by omega) (by omega) hj hi hij
  rw [chainFormula n (by omega) (by omega) (by omega)]
  exact neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hij.symm))
      (sub_ne_zero.mpr (by exact_mod_cast hjk.symm)))
    (sub_ne_zero.mpr (by exact_mod_cast hik.symm)))

private theorem sumFin_eq_sum (n : ℕ) (f : Fin n → K) :
    sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, Fin.sum_univ_castSucc, ih]; rfl

theorem rigid (n : ℕ) (hn : 5 ≤ n) :
    ∃ P : Fin n → K × K,
      IsSimpleCCWPolygon P ∧ HasReflexVertex P ∧
      (∀ i j : Fin n, i.val < j.val →
        (IsInternalDiag P i j ↔ (i.val = 0 ∧ 2 ≤ j.val ∧ j.val ≤ n - 2))) ∧
      (∀ k : Fin n, 2 ≤ k.val → k.val ≤ n - 2 →
        orient2D (P (finPrev k)) (P k) (P (finNext k)) < 0) := by
  let P : Fin n → K × K := fun i => point n i.val
  let z : Fin n := ⟨0, by omega⟩
  let u : Fin n := ⟨1, by omega⟩
  have nz : (finNext z).val = 1 := by rw [nextVal]; simp [z, show 1 < n by omega]
  have pz : (finPrev z).val = n - 1 := by rw [prevVal]; simp [z]
  have regular (i j k : Fin n) (hij : i.val ≠ j.val) (hik : i.val ≠ k.val)
      (hjk : j.val ≠ k.val) : orient2D (P i) (P j) (P k) ≠ 0 :=
    pointNe n i.isLt j.isLt k.isLt hij hik hjk
  have middle (k : Fin n) (h₁ : 2 ≤ k.val) (h₂ : k.val ≤ n - 2) :
      orient2D (P (finPrev k)) (P k) (P (finNext k)) < 0 := by
    change orient2D (point n (finPrev k).val) (point n k.val) (point n (finNext k).val) < 0
    rw [prevVal, nextVal, if_neg (by omega), if_pos (by omega)]
    exact chainTurn n (by omega) (by omega) (by omega)
  have firstTurn (i : Fin n) (hi : i.val = 1) :
      0 < orient2D (P (finPrev i)) (P i) (P (finNext i)) := by
    change 0 < orient2D (point n (finPrev i).val) (point n i.val) (point n (finNext i).val)
    rw [prevVal, nextVal, hi]
    simp only [show (1 : ℕ) ≠ 0 by decide, if_false, if_pos (show 1 + 1 < n by omega)]
    exact fromApex n (by omega) (by omega) (by omega)
  have lastTurn (i : Fin n) (hi : i.val = n - 1) :
      0 < orient2D (P (finPrev i)) (P i) (P (finNext i)) := by
    change 0 < orient2D (point n (finPrev i).val) (point n i.val) (point n (finNext i).val)
    rw [prevVal, nextVal, if_neg (by omega), if_neg (by omega), ← cyc (point n 0)]
    exact fromApex n (by omega) (by omega) i.isLt
  have apexTurn : 0 < orient2D (P (finPrev z)) (P z) (P (finNext z)) := by
    change 0 < orient2D (point n (finPrev z).val) (point n 0) (point n (finNext z).val)
    rw [pz, nz, cyc]
    exact fromApex n (by omega) (by omega) (by omega)
  have edges (i j : Fin n) (hij : i.val < j.val) (hji : j ≠ finNext i)
      (hijn : i ≠ finNext j) :
      ¬ segIntersect (P i) (P (finNext i)) (P j) (P (finNext j)) := by
    have hi : i.val + 1 < n := by omega
    have ni : (finNext i).val = i.val + 1 := by rw [nextVal, if_pos hi]
    have hnij : j.val ≠ (finNext i).val := fun e => hji (Fin.ext e)
    have hnji : i.val ≠ (finNext j).val := fun e => hijn (Fin.ext e)
    have hij' : (finNext i).val < j.val := by omega
    by_cases hj : j.val + 1 < n
    · have nj : (finNext j).val = j.val + 1 := by rw [nextVal, if_pos hj]
      apply noHit _ (regular j (finNext j) i (by omega) (by omega) (by omega))
        (regular j (finNext j) (finNext i) (by omega) (by omega) (by omega))
      change (0 < orient2D (point n i.val) (point n (finNext i).val) (point n j.val) ∧
          0 < orient2D (point n i.val) (point n (finNext i).val) (point n (finNext j).val)) ∨ _
      by_cases h : i.val = 0
      · rw [h]
        exact Or.inl ⟨fromApex n (by omega) hij' j.isLt,
          fromApex n (by omega) (by omega) (finNext j).isLt⟩
      · exact Or.inr ⟨chainTurn n (by omega) (by omega) hij',
          chainTurn n (by omega) (by omega) (by omega)⟩
    · have nj : (finNext j).val = 0 := by rw [nextVal, if_neg hj]
      rw [hitComm]
      apply noHit _ (regular i (finNext i) j (by omega) (by omega) (by omega))
        (regular i (finNext i) (finNext j) (by omega) (by omega) (by omega))
      apply Or.inl
      have side (k : Fin n) (hk : 0 < k.val) (hkj : k.val < j.val) :
          0 < orient2D (P j) (P (finNext j)) (P k) := by
        change 0 < orient2D (point n j.val) (point n (finNext j).val) (point n k.val)
        rw [nj, cyc]
        exact fromApex n hk hkj j.isLt
      exact ⟨side i (by omega) hij, side (finNext i) (by omega) hij'⟩
  have detPos (i j : Fin n) (hi : 0 < i.val) (hij : i.val < j.val) :
      0 < det2 (P i) (P j) := by
    have he : orient2D (point (K := K) n 0) (P i) (P j) = det2 (P i) (P j) := by
      simp [point, orient2D, det2]
    rw [← he]
    exact fromApex n hi hij j.isLt
  refine ⟨P, ⟨by omega, ?_, ?_, ?_, ?_⟩, ?_, ?_, middle⟩
  · intro i j h
    apply Fin.ext
    have e : (i.val : K) = (j.val : K) := congrArg Prod.fst h
    exact_mod_cast e
  · intro i
    by_cases h0 : i.val = 0
    · have e : i = z := Fin.ext h0
      subst i
      exact apexTurn.ne'
    by_cases h1 : i.val = 1
    · exact (firstTurn i h1).ne'
    by_cases hn' : i.val = n - 1
    · exact (lastTurn i hn').ne'
    exact (middle i (by omega) (by omega)).ne
  · intro i j h hji hij
    have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
    rcases lt_or_gt_of_ne hv with hlt | hlt
    · exact edges i j hlt hji hij
    · rw [hitComm]
      exact edges j i hlt hij hji
  · rw [polyArea2, sumFin_eq_sum]
    apply Finset.sum_pos'
    · intro i _
      by_cases hi : i.val = 0
      · change 0 ≤ det2 (point n i.val) (point n (finNext i).val)
        simp [point, hi, det2]
      by_cases hnext : i.val + 1 < n
      · exact (detPos i (finNext i) (by omega) (by rw [nextVal, if_pos hnext]; omega)).le
      · change 0 ≤ det2 (point n i.val) (point n (finNext i).val)
        simp [nextVal, hnext, point, det2]
    · refine ⟨u, Finset.mem_univ _, detPos u (finNext u) (by change 0 < 1; decide) ?_⟩
      rw [nextVal, if_pos (show u.val + 1 < n by dsimp [u]; omega)]
      omega
  · exact ⟨⟨2, by omega⟩, middle _ (by change 2 ≤ 2; decide) (by change 2 ≤ n - 2; omega)⟩
  · intro i j hij
    have hi : i.val + 1 < n := by omega
    have ni : (finNext i).val = i.val + 1 := by rw [nextVal, if_pos hi]
    constructor
    · rintro ⟨_, hjni, hinj, hcone, _, _, _⟩
      have hgap : i.val + 1 < j.val := by
        have hne : j.val ≠ (finNext i).val := fun e => hjni (Fin.ext e)
        omega
      have h0 : i.val = 0 := by
        by_contra h
        have hright : orient2D (P i) (P (finNext i)) (P j) < 0 :=
          chainTurn n (by omega) (by omega) (by omega)
        rcases hcone with ⟨_, _, hr⟩ | ⟨hturn, hl | hr⟩
        · exact (not_lt_of_ge hright.le) hr
        · have hi2 : 2 ≤ i.val := by
            by_contra hh
            exact (not_lt_of_ge (firstTurn i (by omega)).le) hturn
          have hleft : orient2D (P (finPrev i)) (P i) (P j) < 0 := by
            change orient2D (point n (finPrev i).val) (point n i.val) (point n j.val) < 0
            rw [prevVal, if_neg h]
            exact chainTurn n (by omega) (by omega) hij
          exact (not_lt_of_ge hleft.le) hl
        · exact (not_lt_of_ge hright.le) hr
      have hj' : j.val + 1 < n := by
        by_contra h
        apply hinj
        apply Fin.ext
        rw [nextVal, if_neg h, h0]
      exact ⟨h0, by omega, by omega⟩
    · rintro ⟨h0, h₂, hlast⟩
      have e : i = z := Fin.ext h0
      subst i
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e
        have eq := congrArg Fin.val e
        change 0 = j.val at eq
        omega
      · intro e
        have eq := congrArg Fin.val e
        rw [nz] at eq
        omega
      · intro e
        have eq := congrArg Fin.val e
        rw [nextVal, if_pos (by omega)] at eq
        change 0 = j.val + 1 at eq
        omega
      · apply Or.inl
        refine ⟨apexTurn, ?_, ?_⟩
        · change 0 < orient2D (point n (finPrev z).val) (point n 0) (point n j.val)
          rw [pz, cyc]
          exact fromApex n (by omega) (by omega) (by omega)
        · change 0 < orient2D (point n 0) (point n (finNext z).val) (point n j.val)
          rw [nz]
          exact fromApex n (by omega) (by omega) j.isLt
      · refine Or.inr ⟨middle j h₂ hlast, Or.inl ?_⟩
        change 0 < orient2D (point n (finPrev j).val) (point n j.val) (point n 0)
        rw [← cyc (point n 0), prevVal, if_neg (by omega)]
        exact fromApex n (by omega) (by omega) j.isLt
      · intro k hk hkj hon
        exact regular z j k (by omega)
          (fun e => hk (Fin.ext e.symm)) (fun e => hkj (Fin.ext e.symm)) hon.1
      · intro k hk hkj hnz hnj
        have hk0 : 0 < k.val := by
          have hne : k.val ≠ 0 := fun e => hk (Fin.ext e)
          omega
        have hkn : k.val + 1 < n := by
          by_contra h
          apply hnz
          apply Fin.ext
          rw [nextVal, if_neg h]
        have nk : (finNext k).val = k.val + 1 := by rw [nextVal, if_pos hkn]
        have hne : k.val ≠ j.val := fun e => hkj (Fin.ext e)
        have hne' : (finNext k).val ≠ j.val := fun e => hnj (Fin.ext e)
        apply noProper
        rcases lt_or_gt_of_ne hne with h | h
        · apply Or.inr
          have side (l : Fin n) (hl : 0 < l.val) (hlj : l.val < j.val) :
              orient2D (P z) (P j) (P l) < 0 := by
            change orient2D (point n 0) (point n j.val) (point n l.val) < 0
            rw [cyc, swap (point n j.val), ← cyc (point n 0)]
            exact neg_lt_zero.mpr (fromApex n hl hlj j.isLt)
          exact ⟨side k hk0 h, side (finNext k) (by omega) (by omega)⟩
        · exact Or.inl ⟨fromApex n (by omega) h k.isLt,
            fromApex n (by omega) (by omega) (finNext k).isLt⟩

end OMA228281

open OMA.S_mo_228281 in
theorem OMA.solution : type_of% @OMA.S_mo_228281.main := by
  intro K _ _ _
  refine ⟨?_, OMA228281.exchange, OMA228281.flip, OMA228281.pentagons,
    OMA228281.gap, OMA228281.rigid⟩
  intro a b c d
  unfold det2
  ring
