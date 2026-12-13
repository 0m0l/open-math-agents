import OMAStatements.S_mo_368806

open Finset Fintype

theorem OMA.solution : type_of% @OMA.S_mo_368806.main := by
  intro A _ _ p _ _ n l w
  let hits : (Fin n → A) → Finset ℕ := fun x =>
    (OMA.S_mo_368806.starts n l).filter fun k =>
      ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i
  have hpi : ∀ S : Finset ℕ, S ⊆ OMA.S_mo_368806.starts n l →
      (∏ j : Fin n, ∑ a ∈ OMA.S_mo_368806.allowed w S j, p a) =
        ∑ x : Fin n → A, if S ⊆ hits x then ∏ j : Fin n, p (x j) else 0 := by
    intro S hS
    rw [prod_univ_sum]
    have hfilt :
        Fintype.piFinset (OMA.S_mo_368806.allowed w S) =
          Finset.univ.filter (fun x : Fin n → A => S ⊆ hits x) := by
      ext x
      simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        OMA.S_mo_368806.allowed, Finset.subset_iff, hits]
      constructor
      · intro hx k hk
        exact ⟨hS hk, fun j i hij => hx j k hk i hij⟩
      · intro hx j k hk i hij
        exact (hx hk).2 j i hij
    rw [hfilt, Finset.sum_filter]
  have halt : ∀ H : Finset ℕ,
      (∑ S ∈ H.powerset.filter (·.Nonempty), (-1 : ℝ) ^ (S.card + 1)) =
        if H.Nonempty then 1 else 0 := by
    intro H
    by_cases hH : H.Nonempty
    · rw [if_pos hH]
      have h0 : ∑ S ∈ H.powerset, (-1 : ℝ) ^ S.card = 0 := by
        have h1 : ∏ _i ∈ H, (1 + (-1 : ℝ)) = ∑ S ∈ H.powerset, ∏ _i ∈ S, (-1 : ℝ) :=
          Finset.prod_one_add H
        simp only [add_neg_cancel, Finset.prod_const] at h1
        have hcard : H.card ≠ 0 := Finset.card_ne_zero.mpr hH
        rw [zero_pow hcard] at h1
        exact h1.symm
      have herase : H.powerset.filter (·.Nonempty) = H.powerset.erase ∅ := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.nonempty_iff_ne_empty]
        tauto
      have hsplit : ∑ S ∈ H.powerset, (-1 : ℝ) ^ S.card =
          (-1 : ℝ) ^ (∅ : Finset ℕ).card + ∑ S ∈ H.powerset.erase ∅, (-1 : ℝ) ^ S.card :=
        (Finset.add_sum_erase H.powerset (fun S => (-1 : ℝ) ^ S.card)
          (Finset.empty_mem_powerset H)).symm
      rw [h0, Finset.card_empty, pow_zero] at hsplit
      rw [herase]
      have hneg : ∑ S ∈ H.powerset.erase ∅, (-1 : ℝ) ^ (S.card + 1) =
          -(∑ S ∈ H.powerset.erase ∅, (-1 : ℝ) ^ S.card) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [pow_succ]
        ring
      rw [hneg]
      linarith
    · rw [if_neg hH]
      have hH0 : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hH
      subst hH0
      have hfilt_empty : (∅ : Finset ℕ).powerset.filter (·.Nonempty) = ∅ := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty,
          Finset.notMem_empty, iff_false, not_and]
        rintro rfl
        exact Finset.not_nonempty_empty
      rw [hfilt_empty, Finset.sum_empty]
  have hrhs :
      (∑ S ∈ (OMA.S_mo_368806.starts n l).powerset.filter (·.Nonempty),
          (-1 : ℝ) ^ (S.card + 1) * ∏ j : Fin n, ∑ a ∈ OMA.S_mo_368806.allowed w S j, p a) =
        ∑ x : Fin n → A, if (hits x).Nonempty then ∏ j : Fin n, p (x j) else 0 := by
    have hstep1 :
        (∑ S ∈ (OMA.S_mo_368806.starts n l).powerset.filter (·.Nonempty),
            (-1 : ℝ) ^ (S.card + 1) * ∏ j : Fin n, ∑ a ∈ OMA.S_mo_368806.allowed w S j, p a) =
          ∑ S ∈ (OMA.S_mo_368806.starts n l).powerset.filter (·.Nonempty),
            ∑ x : Fin n → A,
              if S ⊆ hits x then (-1 : ℝ) ^ (S.card + 1) * ∏ j : Fin n, p (x j) else 0 := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSsub : S ⊆ OMA.S_mo_368806.starts n l :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      rw [hpi S hSsub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hfilt :
        ((OMA.S_mo_368806.starts n l).powerset.filter (·.Nonempty)).filter (fun S => S ⊆ hits x) =
          (hits x).powerset.filter (·.Nonempty) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨_, hne⟩, hsub⟩
        exact ⟨hsub, hne⟩
      · rintro ⟨hsub, hne⟩
        exact ⟨⟨hsub.trans (Finset.filter_subset _ _), hne⟩, hsub⟩
    rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, halt (hits x)]
    split_ifs <;> ring
  rw [hrhs, ← Finset.sum_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hits, Finset.Nonempty]
