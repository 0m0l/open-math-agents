import OMAStatements.S_mo_267920
import Mathlib

namespace OMA.MO267920

open OMA.S_mo_267920

open OMA.S_mo_267920

theorem main' : 
    ∀ (α : Type) [MetricSpace α] [TopologicalSpace.SeparableSpace α],
    Isometry (kuratowskiEmbedding α)
    := by
  intro α _ _
  exact kuratowskiEmbedding.isometry α

end OMA.MO267920

theorem OMA.solution : type_of% @OMA.S_mo_267920.main := by
  exact OMA.MO267920.main'
