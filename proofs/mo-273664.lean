import OMAStatements.S_mo_273664
import Mathlib

open OMA.S_mo_273664

theorem OMA.mo273664_meet (A B J G X : Pt) (hdet : det (sub J A) (sub G B) ≠ 0) :
    (det (sub X A) (sub J A) = 0 ∧ det (sub X B) (sub G B) = 0) ↔ X = meet A B J G := by
  set D := det (sub J A) (sub G B) with hD
  set N := det (sub B A) (sub G B) with hN
  have hmeet : meet A B J G = (A.1 + N / D * (J.1 - A.1), A.2 + N / D * (J.2 - A.2)) := rfl
  have htD : N / D * D = N := div_mul_cancel₀ N hdet
  rw [hmeet]
  simp only [det, sub] at hD hN
  constructor
  · rintro ⟨e1, e2⟩
    simp only [det, sub] at e1 e2
    have key1 : (X.1 - A.1) * D = N * (J.1 - A.1) := by
      rw [hD, hN]; linear_combination (J.1 - A.1) * e2 - (G.1 - B.1) * e1
    have key2 : (X.2 - A.2) * D = N * (J.2 - A.2) := by
      rw [hD, hN]; linear_combination (J.2 - A.2) * e2 - (G.2 - B.2) * e1
    apply Prod.ext
    · show X.1 = A.1 + N / D * (J.1 - A.1)
      have : X.1 - A.1 = N / D * (J.1 - A.1) := by
        rw [div_mul_eq_mul_div, eq_div_iff hdet]; exact key1
      linarith
    · show X.2 = A.2 + N / D * (J.2 - A.2)
      have : X.2 - A.2 = N / D * (J.2 - A.2) := by
        rw [div_mul_eq_mul_div, eq_div_iff hdet]; exact key2
      linarith
  · rintro rfl
    simp only [det, sub]
    constructor
    · ring
    · linear_combination htD - (N / D) * hD + hN

theorem OMA.solution : type_of% @OMA.S_mo_273664.main := by
  intro a h b e f c d A B X hd0
  constructor
  · rintro ⟨J, G, hJ, hG, hd, hdet, hx1, hx2⟩
    have hJm : ((((J.1 + G.1) / 2 + (J.1 - G.1) / 2), ((J.2 + G.2) / 2 + (J.2 - G.2) / 2)) : Pt) = J :=
      Prod.ext (by ring) (by ring)
    have hGm : ((((J.1 + G.1) / 2 - (J.1 - G.1) / 2), ((J.2 + G.2) / 2 - (J.2 - G.2) / 2)) : Pt) = G :=
      Prod.ext (by ring) (by ring)
    refine ⟨((J.1 + G.1) / 2, (J.2 + G.2) / 2), ((J.1 - G.1) / 2, (J.2 - G.2) / 2), ?_, ?_, ?_, ?_, ?_⟩
    · simp only; linear_combination hd / 4
    · simp only [F] at hJ hG ⊢; linear_combination (hJ - hG) / 2
    · simp only [F] at hJ hG ⊢; linear_combination (hJ + hG) / 2
    · simp only; rw [hJm, hGm]; exact hdet
    · simp only; rw [hJm, hGm]; exact (OMA.mo273664_meet A B J G X hdet).mp ⟨hx1, hx2⟩
  · rintro ⟨m, v, hv, hgrad, hF, hdet, hX⟩
    refine ⟨(m.1 + v.1, m.2 + v.2), (m.1 - v.1, m.2 - v.2), ?_, ?_, ?_, hdet, ?_⟩
    · simp only [F] at hF ⊢; linear_combination hF + hgrad
    · simp only [F] at hF ⊢; linear_combination hF - hgrad
    · simp only; linear_combination 4 * hv
    · exact (OMA.mo273664_meet A B _ _ X hdet).mpr hX
