import OMAStatements.S_mo_489670
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic

open OMA.S_mo_489670

private lemma inner_bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) {u : H} (hu : ‖u‖ = 1) :
    -‖T‖ ≤ inner ℝ u (T u) ∧ inner ℝ u (T u) ≤ ‖T‖ := by
  have hcs : |inner ℝ u (T u)| ≤ ‖u‖ * ‖T u‖ := abs_real_inner_le_norm u (T u)
  have hop : ‖T u‖ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
  rw [hu, one_mul] at hcs
  rw [hu, mul_one] at hop
  exact abs_le.mp (hcs.trans hop)

theorem OMA.solution : type_of% @OMA.S_mo_489670.main := by
  intro H _ _ hdim T₁ T₂ hle
  unfold secondEig
  set S₁ : H → Set ℝ := fun v => {r : ℝ | ∃ u : H, ‖u‖ = 1 ∧ inner ℝ u v = 0 ∧ r = inner ℝ u (T₁ u)}
  set S₂ : H → Set ℝ := fun v => {r : ℝ | ∃ u : H, ‖u‖ = 1 ∧ inner ℝ u v = 0 ∧ r = inner ℝ u (T₂ u)}
  have hne₁ : ∀ v : H, (S₁ v).Nonempty := by
    intro v
    obtain ⟨u, hu1, hu2⟩ := hdim v
    exact ⟨inner ℝ u (T₁ u), u, hu1, hu2, rfl⟩
  have hne₂ : ∀ v : H, (S₂ v).Nonempty := by
    intro v
    obtain ⟨u, hu1, hu2⟩ := hdim v
    exact ⟨inner ℝ u (T₂ u), u, hu1, hu2, rfl⟩
  have hbdd₁ : ∀ v : H, BddBelow (S₁ v) := by
    intro v
    refine ⟨-‖T₁‖, ?_⟩
    rintro r ⟨u, hu1, -, rfl⟩
    exact (inner_bound T₁ hu1).1
  have hinf_le : ∀ v : H, sInf (S₁ v) ≤ sInf (S₂ v) := by
    intro v
    refine le_csInf (hne₂ v) ?_
    rintro r ⟨u, hu1, hu2, rfl⟩
    exact (csInf_le (hbdd₁ v) ⟨u, hu1, hu2, rfl⟩).trans (hle u)
  have hbdd_sup₂ : BddAbove {m : ℝ | ∃ v : H, m = sInf (S₂ v)} := by
    refine ⟨‖T₂‖, ?_⟩
    rintro m ⟨v, rfl⟩
    obtain ⟨u, hu1, hu2⟩ := hdim v
    have hbdd₂ : BddBelow (S₂ v) := by
      refine ⟨-‖T₂‖, ?_⟩
      rintro r ⟨w, hw1, -, rfl⟩
      exact (inner_bound T₂ hw1).1
    exact (csInf_le hbdd₂ ⟨u, hu1, hu2, rfl⟩).trans (inner_bound T₂ hu1).2
  have hne_sup₁ : {m : ℝ | ∃ v : H, m = sInf (S₁ v)}.Nonempty :=
    ⟨sInf (S₁ 0), 0, rfl⟩
  refine csSup_le hne_sup₁ ?_
  rintro m ⟨v, rfl⟩
  exact (hinf_le v).trans (le_csSup hbdd_sup₂ ⟨v, rfl⟩)
