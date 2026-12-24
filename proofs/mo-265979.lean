import OMAStatements.S_mo_265979
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_265979.main := by
  intro V R _ _ _ A n i j
  induction n generalizing j with
  | zero =>
    refine Eq.trans ?_ (Fintype.sum_equiv (Equiv.refl _ : OMA.S_mo_265979.Prefixes V 0 ≃ PUnit)
      _ (fun _ => (if i = j then 1 else 0 : R)) (fun _ => rfl)).symm
    have hc : Fintype.card (OMA.S_mo_265979.Prefixes V 0) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨PUnit.unit, fun _ => rfl⟩
    simp [Matrix.one_apply, hc]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, Finset.sum_mul]
    refine Eq.trans ?_ (Fintype.sum_equiv (Equiv.refl _ : OMA.S_mo_265979.Prefixes V (n+1) ≃
      (OMA.S_mo_265979.Prefixes V n × V)) _
      (fun q => OMA.S_mo_265979.walkWeight A n i q.2 q.1 * A q.2 j) (fun _ => rfl)).symm
    exact (Fintype.sum_prod_type_right (fun q : OMA.S_mo_265979.Prefixes V n × V =>
      OMA.S_mo_265979.walkWeight A n i q.2 q.1 * A q.2 j)).symm
