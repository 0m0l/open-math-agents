import OMAStatements.S_mo_114290
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_114290.main := by
  intro r hr
  have hr0 : (0 : ℤ) < r := by exact_mod_cast hr
  set N : ℤ := 3 * (r : ℤ) with hN
  have hN0 : 0 < N := by omega
  refine ⟨{n : ℤ | n % N < 2 * r}, ?_, ?_⟩
  · intro m
    have key : ((Finset.Ico m (m + N)).filter (· ∈ {n : ℤ | n % N < 2 * r})).card =
        (Finset.Ico (0 : ℤ) (2 * r)).card := by
      apply Finset.card_nbij' (fun n => n % N) (fun k => m + (k - m) % N)
      · intro n hn
        simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq, Finset.coe_Ico,
          Set.mem_Ico] at hn ⊢
        exact ⟨Int.emod_nonneg _ hN0.ne', hn.2⟩
      · intro k hk
        simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq, Finset.coe_Ico,
          Set.mem_Ico] at hk ⊢
        have h1 := Int.emod_nonneg (k - m) hN0.ne'
        have h2 := Int.emod_lt_of_pos (k - m) hN0
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Int.add_emod_emod, add_sub_cancel, Int.emod_eq_of_lt hk.1 (by omega)]
        exact hk.2
      · intro n hn
        simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hn
        beta_reduce
        have : (n % N - m) % N = (n - m) % N := by
          rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl N), ← Int.sub_emod]
        rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
        ring
      · intro k hk
        simp only [Finset.coe_Ico, Set.mem_Ico] at hk
        beta_reduce
        rw [Int.add_emod_emod, add_sub_cancel, Int.emod_eq_of_lt hk.1 (by omega)]
    rw [Int.card_Ico, show (2 * (r : ℤ) - 0).toNat = 2 * r by omega] at key
    convert key
  · intro n ⟨h0, h1, h2⟩
    simp only [Set.mem_setOf_eq] at h0 h1 h2
    have e0 := Int.emod_nonneg n hN0.ne'
    have e1 := Int.emod_lt_of_pos n hN0
    have a1 : (n + r) % N = (n % N + r) % N := (Int.emod_add_emod n N r).symm
    have a2 : (n + 2 * r) % N = (n % N + 2 * r) % N := (Int.emod_add_emod n N (2 * r)).symm
    by_cases hx : n % N < r
    · rw [a2, Int.emod_eq_of_lt (by omega) (by omega)] at h2
      omega
    · rw [a1, Int.emod_eq_of_lt (by omega) (by omega)] at h1
      omega
