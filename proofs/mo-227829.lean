import OMAStatements.S_mo_227829

namespace OMA227829Disproof

open OMA.S_mo_227829

private lemma disproof_main : ¬ (type_of% @OMA.S_mo_227829.main) := by
  intro hmain
  let G := Multiplicative ℝ
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : IsTopologicalGroup G := inferInstance
  have : LocallyCompactSpace G := inferInstance
  have : TopologicalSpace.MetrizableSpace G := inferInstance
  obtain ⟨H, _, hcount, _, _, hdense⟩ := hmain G
  have huniv : (⋃ n, (H n : Set G)) = Set.univ := by
    rw [← Dense.closure_eq hdense]
    exact (IsClosed.closure_eq (isClosed_discrete (s := ⋃ n, (H n : Set G)))).symm
  have hcount_univ : (Set.univ : Set G).Countable := by
    rw [← huniv]
    exact Set.countable_iUnion hcount
  have hcount_G : Countable G := Set.countable_univ_iff.mp hcount_univ
  have hcount_R : Countable ℝ :=
    Function.Injective.countable (f := Multiplicative.ofAdd) Multiplicative.ofAdd.injective
  exact not_countable hcount_R

end OMA227829Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227829.main) :=
  OMA227829Disproof.disproof_main
