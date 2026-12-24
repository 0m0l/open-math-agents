import OMAStatements.S_mo_483888
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.SetLike.Fintype

open OMA.S_mo_483888

theorem OMA.solution : type_of% @OMA.S_mo_483888.main := by
  intro G _ _ g hg
  haveI : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  haveI : WellFoundedGT (Subgroup G) := Finite.to_wellFoundedGT
  have hproper : Subgroup.centralizer ({g} : Set G) ≠ ⊤ := by
    intro htop
    apply hg
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply Subgroup.mem_centralizer_singleton_iff.mp
    rw [htop]
    exact Subgroup.mem_top x
  exact (eq_top_or_exists_le_coatom (Subgroup.centralizer ({g} : Set G))).resolve_left hproper
