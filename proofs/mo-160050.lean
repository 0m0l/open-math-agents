import OMAStatements.S_mo_160050
import Mathlib

open Finset in
theorem Y160050sc (key : OMA.S_mo_160050.Sheet) (i : Fin 91) (c : Fin 5) :
    OMA.S_mo_160050.score key (OMA.S_mo_160050.probe (some (i, c))) +
        (if key (OMA.S_mo_160050.question i) = 0 then 1 else 0) =
      OMA.S_mo_160050.score key (OMA.S_mo_160050.probe none) +
        (if key (OMA.S_mo_160050.question i) = c.succ then 1 else 0) := by
  unfold OMA.S_mo_160050.score OMA.S_mo_160050.probe
  dsimp only
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (OMA.S_mo_160050.question i)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (OMA.S_mo_160050.question i))]
  have : ∑ x ∈ univ.erase (OMA.S_mo_160050.question i),
      (if Function.update (fun _ => (0 : Fin 6)) (OMA.S_mo_160050.question i) c.succ x = key x then 1 else 0) =
      ∑ x ∈ univ.erase (OMA.S_mo_160050.question i), (if (0 : Fin 6) = key x then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]
  simp only [Function.update_self, @eq_comm _ c.succ, @eq_comm _ (0 : Fin 6)]
  ring

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_160050.main := by
  refine ⟨by simp [Fintype.card_option, Fintype.card_prod], fun key => ?_⟩
  have hopt : ∀ (i : Fin 91) (c : Fin 5),
      OMA.S_mo_160050.score key (OMA.S_mo_160050.probe none) <
        OMA.S_mo_160050.score key (OMA.S_mo_160050.probe (some (i, c))) ↔
      key (OMA.S_mo_160050.question i) = c.succ := by
    intro i c
    have h := Y160050sc key i c
    by_cases h1 : key (OMA.S_mo_160050.question i) = c.succ
    · have h0 : key (OMA.S_mo_160050.question i) ≠ 0 := by rw [h1]; exact Fin.succ_ne_zero c
      rw [if_pos h1, if_neg h0] at h
      simp only [h1, iff_true]; omega
    · rw [if_neg h1] at h
      simp only [h1, iff_false, not_lt]
      split_ifs at h <;> omega
  have hdec : ∀ j : Fin 100, j.val < 91 →
      OMA.S_mo_160050.decode (fun p => OMA.S_mo_160050.score key (OMA.S_mo_160050.probe p)) j = key j := by
    intro j hj
    have hq : OMA.S_mo_160050.question ⟨j.val, hj⟩ = j := Fin.ext rfl
    unfold OMA.S_mo_160050.decode
    rw [dif_pos hj]
    dsimp only
    split
    · rename_i h
      have hm := Finset.min'_mem _ h
      rw [Finset.mem_filter] at hm
      have := (hopt _ _).mp hm.2
      rw [hq] at this
      exact this.symm
    · rename_i h
      by_contra hk
      obtain ⟨c0, hc0⟩ := Fin.exists_succ_eq_of_ne_zero (Ne.symm hk)
      apply h
      refine ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hopt _ _).mpr ?_⟩⟩
      rw [hq, hc0]
  have hle : (∑ j : Fin 100, if j.val < 91 then 1 else 0) ≤
      OMA.S_mo_160050.score key
        (OMA.S_mo_160050.decode (fun p => OMA.S_mo_160050.score key (OMA.S_mo_160050.probe p))) := by
    unfold OMA.S_mo_160050.score
    apply Finset.sum_le_sum
    intro j _
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hdec j h1) h2
    · exact Nat.zero_le _
    · exact le_rfl
  have h91 : (∑ j : Fin 100, if j.val < 91 then 1 else 0) = 91 := by decide
  omega
