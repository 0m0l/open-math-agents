import OMAStatements.S_arxiv_2507_14033
import Mathlib

theorem OMA.grade_eq_aux (I J : Type) [PartialOrder I] [PartialOrder J]
    [BoundedOrder I] [BoundedOrder J] [Finite I] [Finite J]
    [GradeMinOrder ℕ I] [GradeMinOrder ℕ J] (e : I ≃o J) (x : I) :
    grade ℕ x = grade ℕ (e x) := by
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    by_cases hx : IsMin x
    · have h1 : IsMin (grade ℕ x) := (isMin_grade_iff).2 hx
      have h2 : IsMin (grade ℕ (e x)) := (isMin_grade_iff).2 (e.isMin_apply.2 hx)
      rw [h1.eq_bot, h2.eq_bot]
    · obtain ⟨y, hy⟩ := exists_covBy_of_wellFoundedGT hx
      have h1 := hy.grade ℕ
      have h2 := ((apply_covBy_apply_iff e).2 hy).grade ℕ
      rw [Nat.covBy_iff_add_one_eq] at h1 h2
      rw [← h1, ← h2, ih y hy.lt]

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_14033.main := by
  intro I J _ _ _ _ _ _ _ _ e
  refine ⟨OMA.grade_eq_aux I J e, ?_⟩
  apply Nat.card_congr
  refine e.toEquiv.subtypeEquiv ?_
  intro x
  show x ⋖ ⊤ ↔ e x ⋖ ⊤
  rw [← e.map_top, apply_covBy_apply_iff e]
