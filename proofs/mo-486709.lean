import OMAStatements.S_mo_486709
import Mathlib

-- Problem: mo-486709
-- Upstream: https://mathoverflow.net/questions/486709
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_486709
open OMA.S_mo_486709
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma crossLie : isLieAlgebra (cross3 (K := K)) := by
  refine ⟨⟨fun X => ⟨?_, ?_⟩, fun Y => ⟨?_, ?_⟩⟩, ?_, ?_⟩ <;>
    intros <;> funext i <;> fin_cases i <;> simp [cross3] <;> ring

lemma indep (u v : Fin 3 → K)
    (h : ∀ a b : K, a • u + b • v = 0 → a = 0 ∧ b = 0) :
    cross3 u v ≠ 0 := by
  intro e
  have E := congrFun e 0
  have F := congrFun e 1
  have G := congrFun e 2
  simp [cross3] at E F G
  have U : u = 0 := by
    funext i
    exact (h (-v i) (u i) (by
      funext j
      fin_cases i <;> fin_cases j <;> simp <;> grind)).2
  exact one_ne_zero (h 1 0 (by simp [U])).1

lemma triple (u v : Fin 3 → K)
    (h : ∀ a b : K, a • u + b • v = 0 → a = 0 ∧ b = 0)
    (a b c : K) (e : a • u + b • v + c • cross3 u v = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have H : c * dot (cross3 u v) (cross3 u v) = 0 := by
    calc
      _ = dot (a • u + b • v + c • cross3 u v) (cross3 u v) := by
        simp [dot, Fin.sum_univ_succ, cross3]
        ring
      _ = 0 := by rw [e]; simp [dot]
  rcases mul_eq_zero.mp H with rfl | z
  · simp at e
    exact ⟨(h _ _ e).1, (h _ _ e).2, rfl⟩
  · exfalso
    apply indep u v h
    generalize cross3 u v = w at *
    simp [dot, Fin.sum_univ_succ] at z
    funext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma isoBasic (a b c t : K) :
    isBilinearOp (iso4Bracket a b c t) ∧ ∀ X, iso4Bracket a b c t X X = 0 := by
  refine ⟨⟨fun X => ⟨?_, ?_⟩, fun Y => ⟨?_, ?_⟩⟩, ?_⟩ <;>
    intros <;> funext i <;> fin_cases i <;> simp [iso4Bracket] <;> ring

lemma jac (a b c t : K) :
    isLieAlgebra (iso4Bracket a b c t) ↔ a * c = 0 ∧ a * t = 0 := by
  constructor
  · intro h
    have H := h.2.2 (stdBasis 1) (stdBasis 2) (stdBasis 3)
    have E := congrFun H 0
    have F := congrFun H 3
    simp [iso4Bracket, stdBasis] at E F
    exact ⟨mul_eq_zero.mpr E.symm, mul_eq_zero.mpr F.symm⟩
  · rintro ⟨h, g⟩
    refine ⟨(isoBasic a b c t).1, (isoBasic a b c t).2, ?_⟩
    intro X Y Z
    funext i
    fin_cases i <;> simp [iso4Bracket] <;> grind

lemma obstruction (a b c : K) (hc : 0 < c) (l : Fin 3 → K) :
    ¬ isComplementarySubalgebra (iso4Bracket a b c 0) l := by
  intro h
  have H := h ![l 0,1,0,0] ![l 1,0,1,0] (by simp [inGraphSubspace])
    (by simp [inGraphSubspace])
  simp [inGraphSubspace, iso4Bracket] at H
  nlinarith [sq_nonneg (l 0), sq_nonneg (l 1)]

lemma negGraph (a b r : K) (h : a * -(r * r) = 0) :
    ∃ l, isComplementarySubalgebra (iso4Bracket a b (-(r * r)) 0) l := by
  refine ⟨![r,0,-b], ?_⟩
  intro X Y hx hy
  simp [inGraphSubspace, iso4Bracket] at hx hy ⊢
  rw [hx, hy]
  simp only [mul_eq_zero, neg_eq_zero] at h
  rcases h with ha | hr | hr
  · rw [ha]; ring
  · rw [hr]; ring
  · rw [hr]; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma bLie (a : K) : isLieAlgebra (bianchiVBracket a) := by
  refine ⟨⟨fun X => ⟨?_, ?_⟩, fun Y => ⟨?_, ?_⟩⟩, ?_, ?_⟩ <;>
    intros <;> funext i <;> fin_cases i <;> simp [bianchiVBracket] <;> ring

lemma lc (a : K) (X Y : Fin 3 → K) :
    leviCivita3 (bianchiVBracket a) X Y =
      ![a * (X 1 * Y 1 + X 2 * Y 2), -a * X 1 * Y 0, -a * X 2 * Y 0] := by
  funext i
  fin_cases i <;> simp [leviCivita3, dot, Fin.sum_univ_succ, stdBasis, bianchiVBracket] <;> ring

lemma curvature (a : K) (X Y : Fin 3 → K) :
    dot (riemannCurv3 (bianchiVBracket a) X Y Y) X =
      -(a * a) * (dot X X * dot Y Y - dot X Y * dot X Y) := by
  unfold riemannCurv3
  simp only [lc]
  simp [dot, Fin.sum_univ_succ, bianchiVBracket]
  ring

lemma gram (X Y : Fin 3 → K) : 0 ≤ dot X X * dot Y Y - dot X Y * dot X Y := by
  have e : dot X X * dot Y Y - dot X Y * dot X Y =
      (cross3 X Y 0)^2 + (cross3 X Y 1)^2 + (cross3 X Y 2)^2 := by
    simp [dot, Fin.sum_univ_succ, cross3]
    ring
  rw [e]
  positivity

end OMA.Aux_mo_486709

open OMA.S_mo_486709 OMA.Aux_mo_486709

theorem OMA.solution : type_of% @OMA.S_mo_486709.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ _
    exact ⟨crossLie, fun u v h => ⟨indep u v h, triple u v h⟩⟩
  · intro K _ _ _ a b c t
    refine ⟨?_, ?_, ?_, jac a b c t⟩ <;>
      funext i <;> fin_cases i <;> simp [iso4Bracket, stdBasis]
  · intro K _ _ _ a b c t h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro hc rfl
      exact obstruction a b c hc
    · rintro r hr rfl rfl
      have ha := (mul_eq_zero.mp h).resolve_right (mul_ne_zero hr hr)
      subst a
      refine ⟨?_, ?_, ?_⟩
      · intro X
        funext i
        fin_cases i <;> simp [so3AddToIso4, iso4ToSO3Add, hr]
      · intro p
        apply Prod.ext
        · funext i
          fin_cases i <;> simp [so3AddToIso4, iso4ToSO3Add, hr]
        · rfl
      · intro X Y
        apply Prod.ext
        · funext i
          fin_cases i <;> simp [iso4ToSO3Add, iso4Bracket, cross3] <;> ring
        · simp [iso4ToSO3Add, iso4Bracket]
    · rintro rfl
      exact ⟨0, fun X Y _ _ => by simp [inGraphSubspace, iso4Bracket]⟩
    · intro ht
      refine ⟨![0,0,c / t], fun X Y _ _ => ?_⟩
      simp [inGraphSubspace, iso4Bracket]
      field_simp
    · rintro r rfl rfl
      exact negGraph a b r h
  · intro K _ _ _ a
    refine ⟨bLie a, fun X Y => ⟨curvature a X Y, ?_⟩⟩
    rw [curvature]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_self_nonneg a)) (gram X Y)
