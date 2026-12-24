-- Credit: @zhibuzhibu
import OMAStatements.S_mo_284126

theorem OMA.solution : type_of% @OMA.S_mo_284126.main := by
  intro f hf hb z w
  apply hf.apply_eq_apply_of_bounded hb
