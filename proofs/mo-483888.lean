import OMAStatements.S_mo_483888
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Preorder.Finite

open OMA.S_mo_483888

theorem OMA.solution : type_of% @OMA.S_mo_483888.main := by
  classical
  intro G _ _ g hg
  have hne : Subgroup.centralizer ({g} : Set G) ≠ ⊤ := by
    intro htop
    apply hg
    rw [Subgroup.mem_center_iff]
    intro x
    have hx : x ∈ Subgroup.centralizer ({g} : Set G) := by rw [htop]; trivial
    exact ((Subgroup.mem_centralizer_iff.mp hx) g rfl).symm
  have : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G))
    SetLike.coe_injective
  have : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let S : Finset (Subgroup G) :=
    Finset.univ.filter (fun H : Subgroup G => Subgroup.centralizer ({g} : Set G) ≤ H ∧ H ≠ ⊤)
  have hmem : Subgroup.centralizer ({g} : Set G) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hne⟩
  obtain ⟨M, hMS, hMmax⟩ := Finset.exists_maximal ⟨_, hmem⟩
  rcases Finset.mem_filter.mp hMS with ⟨_, hle, hMne⟩
  refine ⟨M, ⟨hMne, fun K hMK => ?_⟩, hle⟩
  by_contra hKne
  have hKS : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle.trans hMK.le, hKne⟩
  exact hMK.not_ge (hMmax hKS hMK.le)
