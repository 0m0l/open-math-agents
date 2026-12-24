-- Credit: @zhibuzhibu
import OMAStatements.S_mo_227829

namespace OMA.Work

theorem discrete_uncountable_obstruction (G : Type*) [Group G]
    [TopologicalSpace G] [DiscreteTopology G] [Uncountable G] :
    ¬ OMA.S_mo_227829.ApproximableByDiscreteSubgroups G := by
  rintro ⟨H, _, hcount, _, _, hdense⟩
  have hUnion : (⋃ n, (H n : Set G)).Countable :=
    Set.countable_iUnion hcount
  have hClosed : IsClosed (⋃ n, (H n : Set G)) :=
    isClosed_discrete _
  have hFull : (⋃ n, (H n : Set G)) = Set.univ :=
    hClosed.closure_eq.symm.trans hdense.closure_eq
  rw [hFull] at hUnion
  exact Set.not_countable_univ hUnion

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227829.main) := by
  classical
  intro h
  letI : TopologicalSpace (Multiplicative ℝ) := ⊥
  letI : DiscreteTopology (Multiplicative ℝ) := ⟨rfl⟩
  letI : Uncountable (Multiplicative ℝ) := by
    change Uncountable ℝ
    infer_instance
  exact OMA.Work.discrete_uncountable_obstruction (Multiplicative ℝ)
    (h (Multiplicative ℝ))
