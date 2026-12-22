import OMAStatements.S_mo_376233
import Mathlib.Tactic

namespace OMA.Helper
open OMA.S_mo_376233

private lemma part1 (M : Mat2) (F : BinaryQuartic) :
    invI (actMat2 M F) = M.det ^ 4 * invI F ∧
    invJ (actMat2 M F) = M.det ^ 6 * invJ F := by
  dsimp [invI, invJ, actMat2, Mat2.det]
  constructor <;> ring

private lemma part3 (F : BinaryQuartic) (x y z : QuarticElem) :
    quarticMul F x y = quarticMul F y x ∧
    quarticMul F (quarticMul F x y) z = quarticMul F x (quarticMul F y z) ∧
    quarticMul F QuarticElem.one x = x ∧
    quarticMul F x (y.add z) = (quarticMul F x y).add (quarticMul F x z) := by
  cases x; cases y; cases z
  dsimp [quarticMul, QuarticElem.one, QuarticElem.add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> ring

private lemma part4 (F : BinaryQuartic) (x y z : CubicElem) :
    cubicMul F x y = cubicMul F y x ∧
    cubicMul F (cubicMul F x y) z = cubicMul F x (cubicMul F y z) ∧
    cubicMul F CubicElem.one x = x ∧
    cubicMul F x (y.add z) = (cubicMul F x y).add (cubicMul F x z) := by
  cases x; cases y; cases z
  dsimp [cubicMul, CubicElem.one, CubicElem.add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> ring

set_option maxHeartbeats 1500000 in
private lemma part5 (F : BinaryQuartic) :
    27 * quarticDisc F = 4 * invI F ^ 3 - invJ F ^ 2 ∧
    cubicDisc F = quarticDisc F := by
  dsimp [quarticDisc, cubicDisc, det4, quarticTrace, quarticMul, cubicTrace, cubicMul, invI, invJ]
  simp only [mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, zero_sub]
  constructor <;> ring

private lemma part6 (F : BinaryQuartic) :
    let t := centeredGen F
    let t2 := cubicMul F t t
    let t3 := cubicMul F t2 t
    cubicTrace F t = 0 ∧
    cubicTrace F t2 = 6 * invI F ∧
    cubicTrace F t3 = -3 * invJ F ∧
    t3.add (CubicElem.smul (-3 * invI F) t) = CubicElem.smul (-invJ F) CubicElem.one := by
  dsimp [centeredGen, cubicMul, cubicTrace, CubicElem.add, CubicElem.smul, CubicElem.one, invI, invJ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · ring
  · congr 1 <;> ring

private lemma part2 (M : Mat2) (F : BinaryQuartic) (h : M.det = 1 ∨ M.det = -1) :
    invI (actMat2 M F) = invI F ∧
    invJ (actMat2 M F) = invJ F ∧
    quarticDisc (actMat2 M F) = quarticDisc F := by
  obtain ⟨hI, hJ⟩ := part1 M F
  have hd2 : M.det ^ 2 = 1 := by
    rcases h with h1 | h1 <;> rw [h1] <;> norm_num
  have hI' : invI (actMat2 M F) = invI F := by
    calc
      invI (actMat2 M F) = (M.det ^ 2) ^ 2 * invI F := by rw [hI]; ring
      _ = invI F := by rw [hd2]; ring
  have hJ' : invJ (actMat2 M F) = invJ F := by
    calc
      invJ (actMat2 M F) = (M.det ^ 2) ^ 3 * invJ F := by rw [hJ]; ring
      _ = invJ F := by rw [hd2]; ring
  have hD1 := (part5 (actMat2 M F)).1
  have hD2 := (part5 F).1
  rw [hI', hJ', ← hD2] at hD1
  exact ⟨hI', hJ', by omega⟩

private lemma part7 (F : BinaryQuartic) :
    let t := centeredGen F
    let t2 := cubicMul F t t
    let t3 := cubicMul F t2 t
    (invI F = 0 ↔ cubicTrace F t2 = 0) ∧
    (invI F = 0 ↔ t3 = CubicElem.smul (-invJ F) CubicElem.one) ∧
    (invI F = 0 → 27 * quarticDisc F = -(invJ F ^ 2) ∧ 27 * quarticDisc F ≤ 0) := by
  obtain ⟨_, htr2, _, hrel⟩ := part6 F
  refine ⟨?_, ?_, ?_⟩
  · rw [htr2]; omega
  · constructor
    · intro hI
      have h0 : CubicElem.smul (-3 * invI F) (centeredGen F) = ⟨0, 0, 0⟩ := by
        rw [hI]
        simp [CubicElem.smul]
      have h1 := hrel
      rw [h0] at h1
      simpa only [CubicElem.add, add_zero] using h1
    · intro ht3
      have h1 := hrel
      rw [ht3] at h1
      have hd1 := congrArg CubicElem.d1 h1
      dsimp [CubicElem.add, CubicElem.smul, CubicElem.one, centeredGen] at hd1
      omega
  · intro hI
    have hD := (part5 F).1
    rw [hI] at hD
    have hD' : 27 * quarticDisc F = -(invJ F ^ 2) := by linarith
    refine ⟨hD', ?_⟩
    rw [hD']
    nlinarith [sq_nonneg (invJ F)]

private lemma part8 (F : BinaryQuartic) :
    let t := centeredGen F
    let t2 := cubicMul F t t
    let t3 := cubicMul F t2 t
    (invJ F = 0 ↔ cubicTrace F t3 = 0) ∧
    (invJ F = 0 ↔ cubicMul F t (t2.add (CubicElem.smul (-3 * invI F) CubicElem.one)) = ⟨0, 0, 0⟩) ∧
    (invJ F = 0 → 27 * quarticDisc F = 4 * invI F ^ 3) := by
  obtain ⟨_, _, htr3, _⟩ := part6 F
  have hmul :
      cubicMul F (centeredGen F)
        ((cubicMul F (centeredGen F) (centeredGen F)).add (CubicElem.smul (-3 * invI F) CubicElem.one)) =
      CubicElem.smul (-invJ F) CubicElem.one := by
    dsimp [centeredGen, cubicMul, CubicElem.add, CubicElem.smul, CubicElem.one, invI, invJ]
    congr 1 <;> ring
  refine ⟨?_, ?_, ?_⟩
  · rw [htr3]; omega
  · rw [hmul]
    dsimp [CubicElem.smul, CubicElem.one]
    constructor
    · intro hJ
      rw [hJ]
      simp
    · intro h
      have hd0 := congrArg CubicElem.d0 h
      dsimp at hd0
      omega
  · intro hJ
    have hD := (part5 F).1
    rw [hJ] at hD
    linarith

private lemma part9 (F : BinaryQuartic) :
    let t := centeredGen F
    let t3 := cubicMul F (cubicMul F t t) t
    (invI F = 0 ∧ invJ F = 0) ↔ t3 = ⟨0, 0, 0⟩ := by
  obtain ⟨_, _, _, hrel⟩ := part6 F
  constructor
  · rintro ⟨hI, hJ⟩
    have h0 : CubicElem.smul (-3 * invI F) (centeredGen F) = ⟨0, 0, 0⟩ := by
      rw [hI]
      simp [CubicElem.smul]
    have h1 : CubicElem.smul (-invJ F) CubicElem.one = ⟨0, 0, 0⟩ := by
      rw [hJ]
      simp [CubicElem.smul]
    rw [h0, h1] at hrel
    simpa only [CubicElem.add, add_zero] using hrel
  · intro ht3
    rw [ht3] at hrel
    have hd1 := congrArg CubicElem.d1 hrel
    have hd0 := congrArg CubicElem.d0 hrel
    dsimp [CubicElem.add, CubicElem.smul, CubicElem.one, centeredGen] at hd0 hd1
    have hI : invI F = 0 := by omega
    rw [hI] at hd0
    exact ⟨hI, by omega⟩

private lemma part10 :
    ((let F1 : BinaryQuartic := ⟨1, 0, 0, 1, 0⟩
      invI F1 = 0 ∧ invJ F1 = -27 ∧ quarticDisc F1 = -27 ∧
      cubicMul F1 (cubicMul F1 (centeredGen F1) (centeredGen F1)) (centeredGen F1) =
        CubicElem.smul 27 CubicElem.one) ∧
     (let F2 : BinaryQuartic := ⟨1, 0, 0, 0, 1⟩
      invI F2 = 12 ∧ invJ F2 = 0 ∧ quarticDisc F2 = 256 ∧
      cubicMul F2 (centeredGen F2)
        ((cubicMul F2 (centeredGen F2) (centeredGen F2)).add (CubicElem.smul (-36) CubicElem.one)) =
        ⟨0, 0, 0⟩)) := by
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

end OMA.Helper

theorem OMA.solution : type_of% @OMA.S_mo_376233.main := by
  exact ⟨OMA.Helper.part1, OMA.Helper.part2, OMA.Helper.part3, OMA.Helper.part4,
    OMA.Helper.part5, OMA.Helper.part6, OMA.Helper.part7, OMA.Helper.part8,
    OMA.Helper.part9, OMA.Helper.part10⟩
