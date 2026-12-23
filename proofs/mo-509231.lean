import OMAStatements.S_mo_509231
import Mathlib
open Set Filter OMA.S_mo_509231

theorem OMA.solution : type_of% @OMA.S_mo_509231.main := by
  have tr {p : Ultrafilter ℕ} {U : Set (Ultrafilter ℕ)} (hu : IsOpen U) (hp : p ∈ U) : (pure ⁻¹' U : Set ℕ) ∈ p := by
    obtain ⟨_, ⟨s, rfl⟩, hs, hsU⟩ := ultrafilterBasis_is_basis.mem_nhds_iff.1 (hu.mem_nhds hp)
    exact mem_of_superset hs fun n hn => hsU (show pure n ∈ {u : Ultrafilter ℕ | s ∈ u} from hn)
  ext p
  simp only [mem_ofPred_eq, mem_iInter]
  refine ⟨fun h k => mem_closure_iff.2 fun V hVo hVp => ?_, fun h A hA k => ?_⟩
  · obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hVo _ hVp
    obtain ⟨a, d, hd, ha⟩ := h _ ((biInter_mem I.finite_toSet).2 fun i hi => tr (hu i hi).1 (hu i hi).2) k
    exact ⟨_, hsub fun i hi => mem_iInter₂.1 (ha i) i hi, a, d, hd, fun _ => rfl⟩
  obtain ⟨v, hv, a, d, hd, he⟩ := mem_closure_iff.1 (h k) (⋂ i : Fin k, (· i) ⁻¹' {q | A ∈ q}) (isOpen_iInter_of_finite fun i => (ultrafilter_isOpen_basic A).preimage (continuous_apply i)) (mem_iInter.2 fun _ => hA)
  exact ⟨a, d, hd, fun i => by simpa [he i] using mem_iInter.1 hv i⟩
