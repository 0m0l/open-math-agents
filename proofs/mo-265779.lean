import OMAStatements.S_mo_265779

namespace OMA.P_mo_265779

open OMA.S_mo_265779

private def pointStructure : Cherry PUnit → PUnit := fun _ => PUnit.unit

private theorem pointStructure_isSW : SWStructure pointStructure where
  trivial x := Subsingleton.elim _ x
  rootUnary _ := rfl
  identify _ _ _ := rfl
  cut _ _ _ := rfl
  continuous _ _ _ _ := continuous_const

private def pointMap : PUnit → ℕ := fun _ => 2

private theorem pointMap_hasPrinted :
    ∃ G, PrintedStructure pointStructure pointMap G :=
  ⟨fun _ => 2, ⟨fun _ _ _ _ => continuous_const, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ => rfl⟩⟩

private def binaryPath (t : I) : Planted PUnit :=
  (.vertex t (.twig PUnit.unit) [.twig PUnit.unit], [])

private theorem noMultiplicativeEvaluation (G : Planted PUnit → ℕ)
    (hG : PrintedStructure pointStructure pointMap G)
    (hmul : ∀ p q, G (graft p q) = G p * G q) : False := by
  let p := unary (X := PUnit) PUnit.unit
  have hpath : Continuous (fun t => G (binaryPath t)) := by
    apply hG.continuous
    · exact BranchChart.vertex continuous_id (BranchChart.twig continuous_const)
        (ForestChart.cons (BranchChart.twig continuous_const) ForestChart.nil)
    · exact ForestChart.nil
  have hend : G (binaryPath 0) = G (binaryPath 1) :=
    PreconnectedSpace.constant inferInstance hpath
  have hzero : G (binaryPath 0) = G (graft p p) :=
    hG.identify _ _ (InContext.here (Identify.zero _ _))
  have hone : G (binaryPath 1) = G p :=
    hG.cut _ _ (InContext.here (Cut.one _ _))
  have hp : G p = 2 := hG.extendsMap PUnit.unit
  have h : (2 : ℕ) * 2 = 2 := by
    rw [← hp, ← hmul p p, ← hzero, hend, hone]
  norm_num at h

theorem counterexample : ¬ (type_of% @OMA.S_mo_265779.main) := by
  intro h
  obtain ⟨G, hG, hmul⟩ :=
    h pointStructure pointStructure_isSW pointMap continuous_const pointMap_hasPrinted
  exact noMultiplicativeEvaluation G hG hmul

end OMA.P_mo_265779

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265779.main) :=
  OMA.P_mo_265779.counterexample
