import OMAStatements.S_mo_344912
import Mathlib
open Set Function Topology
theorem OMA.solution : type_of% @OMA.S_mo_344912.main := by
  intro X E Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ u f a hu hf hfSurj haSurj hfactor hconnected
  have ha : IsLocalHomeomorph a := isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 (by
    simpa only [Set.image_univ, hfSurj.range_eq] using (hfactor ▸ hu.isLocalHomeomorph : IsLocalHomeomorph (a ∘ f)).isLocalHomeomorphOn.of_comp_right (s := Set.univ) hf.isLocalHomeomorphOn)
  have haInj : Injective a := fun y z hyz => ((hconnected (a y)).isPreconnected.isDiscrete_iff_subsingleton.1 (isDiscrete_iff_forall_mem_exists_isOpen.2 fun w hw => let ⟨U, hU, hwU, hi⟩ := ha.isLocallyInjective w; ⟨U, hU, Set.ext fun v => ⟨fun ⟨hv, h⟩ => hi hv hwU (h.trans hw.symm), by rintro rfl; exact ⟨hwU, hw⟩⟩⟩)) rfl hyz.symm
  let e := ha.toHomeomorphOfBijective ⟨haInj, haSurj⟩
  let _ : Group Y := e.toEquiv.group
  have : ContinuousMul Y := ⟨e.symm.continuous.comp ((e.continuous.comp continuous_fst).mul (e.continuous.comp continuous_snd))⟩
  have : ContinuousInv Y := ⟨e.symm.continuous.comp e.continuous.inv⟩
  exact ⟨_, {}, fun y z => e.apply_symm_apply (e y * e z)⟩
