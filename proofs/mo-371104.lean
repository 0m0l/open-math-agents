import OMAStatements.S_mo_371104
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371104.main := by
  intro X _ _ _ F _ f g
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y hy
    obtain ⟨a, ha, hya⟩ := lt_sSup_iff.mp hy
    have hopen : IsOpen (closure {z | f z ≤ a})ᶜ := isClosed_closure.isOpen_compl
    filter_upwards [hopen.mem_nhds ha] with x' hx'
    exact lt_of_lt_of_le hya (le_sSup hx')
  · intro x
    apply sSup_le
    intro a ha
    by_contra hcon
    exact ha (subset_closure (le_of_lt (not_le.mp hcon)))
  · rintro h ⟨hlsc, hle⟩ x
    apply le_of_forall_lt_imp_le_of_dense
    intro a ha
    apply le_sSup
    intro hx
    have hcl : closure {z | f z ≤ a} ⊆ {z | h z ≤ a} :=
      closure_minimal (fun z hz => le_trans (hle z) hz) (hlsc.isClosed_preimage a)
    exact absurd (hcl hx) (not_le.mpr ha)
