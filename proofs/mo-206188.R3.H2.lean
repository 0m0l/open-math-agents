import OMAReductions.R_mo_206188_R3

/-!
MO 206188. Faithful coset action and a finite divisor sum. The integer test and
sharp constant 43/60 are from @HamsaOmar-dev, desk note #2351566.
-/

namespace OMA.R_mo_206188_R3

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem small_numbers : ∀ a : Fin 101, 1 < a.val →
    60 * (∑ d ∈ (Finset.range (a.val+1)).filter
      (fun d => d ∣ a.val ∧ a.val ∣ d.factorial), a.val / d) ≤ 43 * a.val := by
  decide +kernel

end OMA.R_mo_206188_R3

open Subgroup OMA.R_mo_206188_R3

theorem OMA.solution : OMA.R_mo_206188_R3.H2 := by
  classical
  intro G _ _ N _ hmin hlow hhigh S hS hinj
  let n := Nat.card N
  let A := (Finset.range (n+1)).filter (fun d => d ∣ n ∧ n ∣ d.factorial)
  have incl : S.image Subgroup.index ⊆ A := by
    intro d hd
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hm, hn⟩ := hS M hM
    have nd : M.index ∣ n :=
      ⟨Nat.card ↥(M ⊓ N : Subgroup G), by
        rw [mul_comm]
        exact (supplement_size (codisjoint_iff.mp (hm.not_le_iff_codisjoint.mp hn))).symm⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_of_dvd Nat.card_pos nd)), nd, ?_⟩
    have hcore : M.normalCore ⊓ N = ⊥ := by
      rcases hmin (M.normalCore ⊓ N) inferInstance inf_le_right with h | h
      · exact h
      · exact (hn ((h ▸ inf_le_left : N ≤ M.normalCore).trans M.normalCore_le)).elim
    have dv : n ∣ M.normalCore.index := by
      have hh := relIndex_dvd_index_of_normal M.normalCore N
      rwa [← inf_relIndex_right, hcore, relIndex_bot_left] at hh
    apply dv.trans
    rw [normalCore_eq_ker, index_ker, index_eq_card, ← Nat.card_perm]
    exact card_subgroup_dvd_card (MulAction.toPermHom G (G ⧸ M)).range
  have cmp := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => n / d) incl
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_image hinj] at cmp
  exact (Nat.mul_le_mul_left 60 cmp).trans (small_numbers ⟨n, Nat.lt_succ_of_le hhigh⟩ hlow)
