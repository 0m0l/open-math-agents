import OMAStatements.S_mo_489670
import Mathlib.Analysis.Normed.Operator.Basic

open OMA.S_mo_489670

theorem OMA.solution : type_of% @OMA.S_mo_489670.main := by
  intro H _ _ hex T₁ T₂ h
  let values (T : H →L[ℝ] H) (v : H) : Set ℝ :=
    {r | ∃ u : H, ‖u‖ = 1 ∧ inner ℝ u v = 0 ∧ r = inner ℝ u (T u)}
  have bounds (T : H →L[ℝ] H) (u : H) (hu : ‖u‖ = 1) :
      |inner ℝ u (T u)| ≤ ‖T‖ := by
    have hop := T.le_opNorm u
    rw [hu, mul_one] at hop
    exact (abs_real_inner_le_norm u (T u)).trans (by rw [hu, one_mul]; exact hop)
  have lower (T : H →L[ℝ] H) (v : H) : BddBelow (values T v) := by
    refine ⟨-‖T‖, ?_⟩
    rintro _ ⟨u, hu, _, rfl⟩
    exact (abs_le.mp (bounds T u hu)).1
  have mem (T : H →L[ℝ] H) (v : H) :
      sInf (values T v) ∈ {m : ℝ | ∃ w : H, m = sInf (values T w)} :=
    ⟨v, rfl⟩
  have upper : BddAbove {m : ℝ | ∃ v : H, m = sInf (values T₂ v)} := by
    refine ⟨‖T₂‖, ?_⟩
    rintro _ ⟨v, rfl⟩
    obtain ⟨u, hu, huv⟩ := hex v
    exact (csInf_le (lower T₂ v) ⟨u, hu, huv, rfl⟩).trans
      (abs_le.mp (bounds T₂ u hu)).2
  unfold secondEig
  refine csSup_le ⟨_, mem T₁ 0⟩ ?_
  rintro _ ⟨v, rfl⟩
  refine le_trans ?_ (le_csSup upper (mem T₂ v))
  obtain ⟨u, hu, huv⟩ := hex v
  refine le_csInf ⟨_, u, hu, huv, rfl⟩ ?_
  rintro _ ⟨w, hw, hwv, rfl⟩
  exact (csInf_le (lower T₁ v) ⟨w, hw, hwv, rfl⟩).trans (h w)
