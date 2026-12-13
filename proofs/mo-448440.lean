import OMAStatements.S_mo_448440
import Mathlib

namespace OMA.P448440
open OMA.S_mo_448440

lemma succ_mem {G : Type} [Group G] (H : Subgroup G) (hH : H < ⊤) (r : G →* H)
    (hr : ∀ h : H, r h = h) (k : ℕ) (hk : k ∈ retractChainLengths H) :
    k + 1 ∈ retractChainLengths (⊤ : Subgroup G) := by
  obtain ⟨hk1, L, hL0, hL⟩ := hk
  refine ⟨by omega, fun i => Nat.casesOn i ⊤ L, rfl, fun i hi => ?_⟩
  cases i with
  | zero =>
    show IsProperRetract (L 0) ⊤
    rw [hL0]
    exact ⟨hH, r.comp (⊤ : Subgroup G).subtype, fun x => hr x⟩
  | succ m => exact hL m (by omega)

theorem sol : type_of% @OMA.S_mo_448440.main := by
  intro G _ _ hbdd H hH r hr
  have hne : (retractChainLengths H).Nonempty :=
    ⟨1, le_rfl, fun _ => H, rfl, fun i hi => by omega⟩
  have hbddH : BddAbove (retractChainLengths H) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, fun k hk => ?_⟩
    have := hM (succ_mem H hH r hr k hk)
    omega
  have hmem := Nat.sSup_mem hne hbddH
  have := le_csSup hbdd (succ_mem H hH r hr _ hmem)
  unfold retractChainLength
  omega

end OMA.P448440

theorem OMA.solution : type_of% @OMA.S_mo_448440.main := OMA.P448440.sol
