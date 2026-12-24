import OMAStatements.S_mo_355059
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355059.main := by
  intro G X _ _ _ _ o f hc ho hm
  have hcov : IsCoveringMap (Circle.exp) := Circle.isCoveringMap_exp
  have hl : ∀ g, ∃! F : C(X, ℝ), F o = 0 ∧ Circle.exp ∘ F = fun x => f x g := by
    intro g
    exact hcov.existsUnique_continuousMap_lifts ⟨fun x => f x g, hc g⟩ o 0 (by simp [ho g])
  choose F hF using fun g => (hl g).exists
  have hu : ∀ g (F' : C(X, ℝ)), (F' o = 0 ∧ Circle.exp ∘ F' = fun x => f x g) → F' = F g :=
    fun g F' h' => (hl g).unique h' (hF g)
  have he : ∀ g x, Circle.exp (F g x) = f x g := fun g x => congrFun (hF g).2 x
  have hadd : ∀ g h, F (g*h) = F g + F h := by
    intro g h
    symm
    apply hu
    refine ⟨by simp [(hF g).1, (hF h).1], ?_⟩
    funext x
    simp [Circle.exp_add, he, hm]
  refine ⟨fun t x g => Circle.exp ((1-t) * F g x), ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    exact Circle.exp.continuous.comp (by fun_prop)
  · intro x g; simp [he]
  · intro x g; simp
  · intro t g; simp [(hF g).1]
  · intro t x g h
    simp only [hadd, ContinuousMap.add_apply, mul_add, Circle.exp_add]
