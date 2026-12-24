import OMAStatements.S_mo_491943
import Mathlib

namespace R491943

open MvPolynomial OMA.S_mo_491943

lemma foot0 (p q : Point) : IsNormalFoot (X 0 : PlanePoly) p q ↔ q 0 = 0 ∧ q 1 = p 1 := by
  simp [IsNormalFoot, MvPolynomial.pderiv_X]
  intro _
  constructor <;> intro h <;> linarith

lemma foot1 (p q : Point) : IsNormalFoot (X 1 : PlanePoly) p q ↔ q 1 = 0 ∧ q 0 = p 0 := by
  simp [IsNormalFoot, MvPolynomial.pderiv_X]
  intro _
  constructor <;> intro h <;> linarith

lemma bis1 : DefinesBisector (X 0 : PlanePoly) (X 0) 0 := by
  intro p
  simp only [map_zero, true_iff]
  refine ⟨![0, p 1], ![0, p 1], (foot0 _ _).2 ⟨rfl, rfl⟩, (foot0 _ _).2 ⟨rfl, rfl⟩, rfl⟩

lemma bis2 : DefinesBisector (X 0 : PlanePoly) (X 1) (X 0 ^ 2 - X 1 ^ 2) := by
  intro p
  simp only [map_sub, map_pow, eval_X]
  constructor
  · intro h
    refine ⟨![0, p 1], ![p 0, 0], (foot0 _ _).2 ⟨rfl, rfl⟩, (foot1 _ _).2 ⟨rfl, rfl⟩, ?_⟩
    simp [sqDist]; linarith
  · rintro ⟨q, r, hq, hr, hd⟩
    rw [foot0] at hq; rw [foot1] at hr
    simp only [sqDist, hq.1, hq.2, hr.1, hr.2] at hd
    linarith

end R491943

open R491943 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_491943.main := by
  rintro ⟨D, hD⟩
  obtain ⟨h1, hb1, hdeg1, hmin1⟩ := hD (X 0) (X 0) ⟨0, bis1⟩
  have e1 : h1.totalDegree = 0 := by simpa using hmin1 0 bis1
  obtain ⟨h2, hb2, hdeg2, -⟩ := hD (X 0) (X 1) ⟨_, bis2⟩
  have e2 : h2.totalDegree = 0 := by
    rw [hdeg2, totalDegree_X, totalDegree_X, ← e1, hdeg1, totalDegree_X]
  rw [totalDegree_eq_zero_iff_eq_C] at e2
  have c0 : h2.coeff 0 = 0 := by
    have := (hb2 ![1, 1]).2 ⟨![0, 1], ![1, 0], (foot0 _ _).2 ⟨rfl, rfl⟩,
      (foot1 _ _).2 ⟨rfl, rfl⟩, by simp [OMA.S_mo_491943.sqDist]⟩
    rw [e2, eval_C] at this
    exact this
  obtain ⟨q, r, hq, hr, hd⟩ := (hb2 ![1, 0]).1 (by rw [e2, eval_C, c0])
  rw [foot0] at hq; rw [foot1] at hr
  simp [OMA.S_mo_491943.sqDist, hq.1, hq.2, hr.1, hr.2] at hd
