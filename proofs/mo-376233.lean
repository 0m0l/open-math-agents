import OMAStatements.S_mo_376233
import Mathlib

open OMA.S_mo_376233

namespace OMA.P_mo_376233

set_option maxHeartbeats 4000000 in
theorem relative (M : Mat2) (F : BinaryQuartic) :
    invI (actMat2 M F) = M.det ^ 4 * invI F ∧
    invJ (actMat2 M F) = M.det ^ 6 * invJ F := by
  constructor <;> simp only [invI, invJ, actMat2, Mat2.det] <;> ring

set_option maxHeartbeats 4000000 in
theorem disc (F : BinaryQuartic) :
    27 * quarticDisc F = 4 * invI F ^ 3 - invJ F ^ 2 ∧
    27 * cubicDisc F = 4 * invI F ^ 3 - invJ F ^ 2 := by
  constructor
  · simp only [quarticDisc, det4, quarticTrace, quarticMul, invI, invJ]
    ring
  · simp only [cubicDisc, cubicTrace, cubicMul, invI, invJ]
    ring

theorem quarticLaws (F : BinaryQuartic) (x y z : QuarticElem) :
    quarticMul F x y = quarticMul F y x ∧
    quarticMul F (quarticMul F x y) z = quarticMul F x (quarticMul F y z) ∧
    quarticMul F QuarticElem.one x = x ∧
    quarticMul F x (y.add z) = (quarticMul F x y).add (quarticMul F x z) := by
  rcases x with ⟨x0, x1, x2, x3⟩
  simp only [quarticMul, QuarticElem.add, QuarticElem.one, QuarticElem.mk.injEq]
  repeat' apply And.intro
  all_goals ring

theorem cubicLaws (F : BinaryQuartic) (x y z : CubicElem) :
    cubicMul F x y = cubicMul F y x ∧
    cubicMul F (cubicMul F x y) z = cubicMul F x (cubicMul F y z) ∧
    cubicMul F CubicElem.one x = x ∧
    cubicMul F x (y.add z) = (cubicMul F x y).add (cubicMul F x z) := by
  rcases x with ⟨x0, x1, x2⟩
  simp only [cubicMul, CubicElem.add, CubicElem.one, CubicElem.mk.injEq]
  repeat' apply And.intro
  all_goals ring

theorem traces (F : BinaryQuartic) :
    let t := centeredGen F
    let t2 := cubicMul F t t
    let t3 := cubicMul F t2 t
    cubicTrace F t = 0 ∧
    cubicTrace F t2 = 6 * invI F ∧
    cubicTrace F t3 = -3 * invJ F ∧
    t3 = ⟨-invJ F - 3 * invI F * F.a2, 9 * invI F, 0⟩ := by
  dsimp only [centeredGen, cubicMul, cubicTrace]
  simp only [CubicElem.mk.injEq, invI, invJ]
  repeat' apply And.intro
  all_goals ring

theorem oddLaw (F : BinaryQuartic) :
    let t := centeredGen F
    let t2 := cubicMul F t t
    cubicMul F t (t2.add (CubicElem.smul (-3 * invI F) CubicElem.one)) =
      ⟨-invJ F, 0, 0⟩ := by
  simp only [centeredGen, cubicMul, CubicElem.add, CubicElem.smul, CubicElem.one,
    CubicElem.mk.injEq, invI, invJ]
  repeat' apply And.intro
  all_goals ring

end OMA.P_mo_376233

open OMA.P_mo_376233

theorem OMA.solution : type_of% @OMA.S_mo_376233.main := by
  refine ⟨relative, ?_, quarticLaws, cubicLaws, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M F h
    obtain ⟨hi, hj⟩ := relative M F
    rcases h with h | h <;>
      rw [h] at hi hj <;> norm_num at hi hj
    all_goals
      refine ⟨hi, hj, ?_⟩
      have h1 := (disc (actMat2 M F)).1
      have h2 := (disc F).1
      rw [hi, hj] at h1
      omega
  · intro F
    obtain ⟨h1, h2⟩ := disc F
    exact ⟨h1, by omega⟩
  · intro F
    obtain ⟨h0, h2, h3, hc⟩ := traces F
    dsimp only at *
    refine ⟨h0, h2, h3, ?_⟩
    rw [hc]
    simp only [centeredGen, CubicElem.add, CubicElem.smul, CubicElem.one,
      CubicElem.mk.injEq]
    repeat' apply And.intro
    all_goals ring
  · intro F
    obtain ⟨_, h2, _, hc⟩ := traces F
    dsimp only at *
    rw [h2, hc]
    simp only [CubicElem.smul, CubicElem.one, CubicElem.mk.injEq]
    refine ⟨by omega, ?_, ?_⟩
    · constructor
      · intro h
        simp [h]
      · intro h
        omega
    · intro h
      have hd := (disc F).1
      rw [h] at hd
      simp at hd
      exact ⟨hd, hd ▸ neg_nonpos.mpr (sq_nonneg _)⟩
  · intro F
    obtain ⟨_, _, h3, _⟩ := traces F
    dsimp only at *
    rw [h3, oddLaw F]
    simp only [CubicElem.mk.injEq]
    refine ⟨by omega, by simp, ?_⟩
    intro h
    simpa [h] using (disc F).1
  · intro F
    have hc := (traces F).2.2.2
    dsimp only at *
    rw [hc]
    simp only [CubicElem.mk.injEq]
    constructor
    · rintro ⟨hi, hj⟩
      simp [hi, hj]
    · intro h
      have hi : invI F = 0 := by omega
      rw [hi] at h
      exact ⟨hi, by simpa using h.1⟩
  · simp only [CubicElem.smul, CubicElem.one, centeredGen, CubicElem.add, cubicMul,
      CubicElem.mk.injEq]
    decide +kernel
