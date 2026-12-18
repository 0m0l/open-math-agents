import OMAStatements.S_arxiv_2003_13651
import Mathlib

open OMA.S_arxiv_2003_13651 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13651.main := by
  intro W D C S M w g h Γ p hgh hdisj
  induction p generalizing w g h Γ with
  | truth => exact Iff.rfl
  | atom r ts =>
    simp only [Model.holds]
    have e : (fun i => (ts i).elim g (M.const w)) = (fun i => (ts i).elim h (M.const w)) := by
      funext i
      rcases hti : ts i with x | c
      · simp only [Sum.elim_inl]
        apply hgh
        intro hx
        exact Set.disjoint_left.mp hdisj ⟨i, hti⟩ hx
      · rfl
    rw [e]
  | conj p q ihp ihq =>
    simp only [Model.holds]
    simp only [Formula.free, Set.disjoint_union_left] at hdisj
    rw [ihp w g h Γ hgh hdisj.1, ihq w g h Γ hgh hdisj.2]
  | diamond p ih =>
    simp only [Model.holds]
    simp only [Formula.free] at hdisj
    apply exists_congr; intro v
    apply exists_congr; intro hv
    apply ih v _ _ Γ _ hdisj
    intro x hx
    simp only [hgh x hx]
  | all x p ih =>
    simp only [Model.holds]
    simp only [Formula.free] at hdisj
    apply forall_congr'; intro d
    apply ih w (Function.update g x d) (Function.update h x d) (Γ \ {x})
    · intro y hy
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [Function.update_of_ne hyx, Function.update_of_ne hyx]
        apply hgh
        intro hyΓ
        exact hy ⟨hyΓ, hyx⟩
    · rw [Set.disjoint_left]
      intro y hyp hyΓ
      exact Set.disjoint_left.mp hdisj ⟨hyp, hyΓ.2⟩ hyΓ.1
