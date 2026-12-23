import OMAStatements.S_mo_278070
import Mathlib

open OMA.S_mo_278070

/-- The claim is false. Counterexample: the submeasure phi with phi of the empty set 0 and phi of
every nonempty set 1. It is monotone, subadditive and lower semicontinuous, and A = all of Nat has
tail norm 1 = phi A. The tail norm of any B is 0 if B is finite and 1 if B is infinite, so no B
has tail norm strictly between 0 and 1. -/
noncomputable def S8phi (S : Set ℕ) : ENNReal := by
  classical
  exact if S = ∅ then 0 else 1

theorem S8phi_empty : S8phi ∅ = 0 := by
  unfold S8phi; rw [if_pos rfl]

theorem S8phi_ne {S : Set ℕ} (h : S ≠ ∅) : S8phi S = 1 := by
  unfold S8phi; rw [if_neg h]

theorem S8phi_le (S : Set ℕ) : S8phi S ≤ 1 := by
  by_cases h : S = ∅
  · rw [h, S8phi_empty]; exact zero_le_one
  · rw [S8phi_ne h]

theorem S8_tail_one {B : Set ℕ} (hB : ∀ n, B \ Set.Iic n ≠ ∅) : tailNorm S8phi B = 1 := by
  unfold tailNorm
  simp only [S8phi_ne (hB _), iInf_const]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278070.main) := by
  intro h
  have hmono : ∀ S T : Set ℕ, S ⊆ T → S8phi S ≤ S8phi T := by
    intro S T hST
    by_cases hS : S = ∅
    · rw [hS, S8phi_empty]; exact zero_le
    · have hT : T ≠ ∅ := fun hT => hS (Set.subset_eq_empty hST hT)
      rw [S8phi_ne hS, S8phi_ne hT]
  have hsub : ∀ S T : Set ℕ, S8phi (S ∪ T) ≤ S8phi S + S8phi T := by
    intro S T
    by_cases hS : S = ∅
    · rw [hS, Set.empty_union, S8phi_empty, zero_add]
    · rw [S8phi_ne hS]
      exact (S8phi_le _).trans le_self_add
  have hlsc : ∀ S : Set ℕ, S8phi S = ⨆ n : ℕ, S8phi (S ∩ Set.Iic n) := by
    intro S
    by_cases hS : S = ∅
    · rw [hS]; simp only [Set.empty_inter, S8phi_empty, iSup_const]
    · obtain ⟨k, hk⟩ := Set.nonempty_iff_ne_empty.2 hS
      rw [S8phi_ne hS]
      apply le_antisymm
      · have hne : S ∩ Set.Iic k ≠ ∅ := Set.nonempty_iff_ne_empty.1 ⟨k, hk, le_refl k⟩
        exact le_iSup_of_le k (by rw [S8phi_ne hne])
      · exact iSup_le fun n => S8phi_le _
  have huniv : ∀ n, (Set.univ : Set ℕ) \ Set.Iic n ≠ ∅ := fun n =>
    Set.nonempty_iff_ne_empty.1 ⟨n + 1, Set.mem_univ _, by simp⟩
  have ht : tailNorm S8phi Set.univ = 1 := S8_tail_one huniv
  have hphi : S8phi Set.univ = 1 := S8phi_ne (Set.univ_nonempty.ne_empty)
  obtain ⟨B, _, hB0, hB1⟩ := h S8phi S8phi_empty hmono hsub hlsc Set.univ
    (by rw [ht]; exact zero_lt_one) (by rw [ht, hphi]) (by rw [hphi]; exact ENNReal.one_lt_top)
  rw [ht] at hB1
  by_cases hB : ∀ n, B \ Set.Iic n ≠ ∅
  · rw [S8_tail_one hB] at hB1
    exact lt_irrefl _ hB1
  · obtain ⟨n, hn⟩ : ∃ n, B \ Set.Iic n = ∅ := by
      by_contra hc
      exact hB fun n hn => hc ⟨n, hn⟩
    have : tailNorm S8phi B ≤ 0 := by
      unfold tailNorm
      exact iInf_le_of_le n (by rw [hn, S8phi_empty])
    exact absurd hB0 (not_lt.2 this)
