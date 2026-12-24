import OMAStatements.S_mo_445478
import Mathlib

namespace OMA.P_mo_445478

variable {L : Type*} [Order.Frame L]

private def closedNucleus (a : L) : Nucleus L where
  toFun x := a ⊔ x
  map_inf' := sup_inf_left a
  idempotent' x := by simp [← sup_assoc]
  le_apply' _ := le_sup_right

private def openNucleus (a : L) : Nucleus L where
  toFun x := a ⇨ x
  map_inf' := himp_inf_distrib a
  idempotent' x := by simp [himp_himp]
  le_apply' _ := le_himp

private theorem closed_open_isCompl (a : L) : IsCompl (closedNucleus a) (openNucleus a) := by
  constructor
  · rw [disjoint_iff_inf_le]
    intro x
    change (a ⊔ x) ⊓ (a ⇨ x) ≤ x
    rw [inf_sup_right]
    exact sup_le inf_himp_le inf_le_left
  · rw [codisjoint_iff_le_sup]
    let n := closedNucleus a ⊔ openNucleus a
    have hopen : openNucleus a ≤ n := le_sup_right
    have hclosed : closedNucleus a ≤ n := le_sup_left
    have htop := hopen a
    change a ⇨ a ≤ n a at htop
    rw [himp_self] at htop
    intro x
    change ⊤ ≤ n x
    have hclosedx := hclosed x
    change a ⊔ x ≤ n x at hclosedx
    exact htop.trans ((n.monotone (le_sup_left.trans hclosedx)).trans_eq (n.idempotent x))

private def piece (j : Nucleus L) (a : L) : Nucleus L :=
  closedNucleus (j a) ⊓ openNucleus a

private theorem piece_le (j : Nucleus L) (a : L) : piece j a ≤ j := by
  intro x
  change (j a ⊔ x) ⊓ (a ⇨ x) ≤ j x
  rw [inf_sup_right]
  refine sup_le ?_ (inf_le_left.trans j.le_apply)
  calc
    j a ⊓ (a ⇨ x) ≤ j a ⊓ j (a ⇨ x) := inf_le_inf_left _ j.le_apply
    _ = j (a ⊓ (a ⇨ x)) := j.map_inf.symm
    _ ≤ j x := j.monotone inf_himp_le

private theorem pieces_sSup (j : Nucleus L) : j = ⨆ a : L, piece j a := by
  apply le_antisymm ?_ (iSup_le (piece_le j))
  intro x
  have hx := (le_iSup (piece j) x) x
  change (j x ⊔ x) ⊓ (x ⇨ x) ≤ (⨆ a : L, piece j a) x at hx
  simpa only [sup_eq_left.mpr j.le_apply, himp_self, inf_top_eq] using hx

private theorem piece_isCompl (j : Nucleus L) (a : L) :
    IsCompl (piece j a) (openNucleus (j a) ⊔ closedNucleus a) :=
  (closed_open_isCompl (j a)).inf_sup (closed_open_isCompl a).symm

end OMA.P_mo_445478

theorem OMA.solution : type_of% @OMA.S_mo_445478.main := by
  intro L _ j
  let S : Set (Nucleus L) := {k | j ≤ k ∧ ∃ l, IsCompl k l}
  change Heyting.IsRegular j ↔ j = sInf S
  constructor
  · intro hreg
    apply le_antisymm (le_sInf fun _ hk ↦ hk.1)
    have hbound (a : L) : sInf S ≤ (OMA.P_mo_445478.piece jᶜ a)ᶜ := by
      apply sInf_le
      have hcomp := OMA.P_mo_445478.piece_isCompl jᶜ a
      refine ⟨le_compl_compl.trans (compl_anti (OMA.P_mo_445478.piece_le jᶜ a)),
        OMA.P_mo_445478.piece jᶜ a, ?_⟩
      rw [hcomp.compl_eq]
      exact hcomp.symm
    have hle : jᶜ ≤ (sInf S)ᶜ := by
      rw [OMA.P_mo_445478.pieces_sSup jᶜ]
      exact iSup_le fun a ↦ le_compl_compl.trans (compl_anti (hbound a))
    exact le_compl_compl.trans ((compl_anti hle).trans_eq hreg.eq)
  · intro h
    change jᶜᶜ = j
    apply le_antisymm ?_ le_compl_compl
    refine (show jᶜᶜ ≤ sInf S from le_sInf ?_).trans_eq h.symm
    intro k hk
    rcases show j ≤ k ∧ ∃ l, IsCompl k l from hk with ⟨hjk, l, hl⟩
    have hh := compl_anti (compl_anti hjk)
    simpa only [hl.compl_eq, ← hl.eq_compl] using hh
