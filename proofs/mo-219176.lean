import OMAStatements.S_mo_219176

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_219176
open Equiv Matrix

namespace OMA.P_mo_219176

lemma entry {n : ℕ} (g : Perm (Fin n)) (i j : Fin n) :
    (g.permMatrix ℂ - 1) i j = (if g i = j then 1 else 0) - (if i = j then 1 else 0) := by
  simp [Matrix.one_apply, Equiv.toPEquiv_apply]

lemma refl_swap {n : ℕ} {a b : Fin n} (hab : a ≠ b) : OMA.S_mo_219176.IsRefl (swap a b) := by
  unfold OMA.S_mo_219176.IsRefl
  apply le_antisymm
  · let v : Fin n → ℂ := fun i => if i = a then 1 else if i = b then -1 else 0
    have hv : (swap a b).permMatrix ℂ - 1 = vecMulVec (fun i => -v i) v := by
      ext i j
      rw [entry, vecMulVec_apply]
      by_cases hi : i = a
      · subst i
        by_cases hj : j = a
        · subst j; simp [v, hab, hab.symm]
        · by_cases hjb : j = b
          · subst j; simp [v, hab, hab.symm]
          · simp [v, hj, hjb, Ne.symm hj, Ne.symm hjb]
      · by_cases hib : i = b
        · subst i
          by_cases hj : j = a
          · subst j; simp [v, hab, hab.symm]
          · by_cases hjb : j = b
            · subst j; simp [v, hab, hab.symm]
            · simp [v, hj, hjb, hab.symm, Ne.symm hj, Ne.symm hjb]
        · rw [swap_apply_of_ne_of_ne hi hib]
          simp [v, hi, hib]
    rw [hv]
    exact rank_vecMulVec_le _ _
  · let A := ((swap a b).permMatrix ℂ - 1).submatrix (fun _ : Fin 1 => a) (fun _ : Fin 1 => a)
    have hd : A.det ≠ 0 := by
      simp [A, det_fin_one, entry, hab.symm]
    have h := rank_submatrix_le ((swap a b).permMatrix ℂ - 1) (fun _ : Fin 1 => a) (fun _ : Fin 1 => a)
    change A.rank ≤ _ at h
    rw [rank_of_det_ne_zero hd] at h
    simpa using h

lemma swap_of_refl {n : ℕ} {g : Perm (Fin n)} (h : OMA.S_mo_219176.IsRefl g) :
    ∃ a b : Fin n, a ≠ b ∧ g = swap a b := by
  have hm : ∃ a, g a ≠ a := by
    by_contra! hn
    have he : g = 1 := Equiv.ext hn
    simp [he, OMA.S_mo_219176.IsRefl] at h
  obtain ⟨a, ha⟩ := hm
  have hr (i : Fin n) (hi : g i ≠ i) (hia : i ≠ a) : g a = i ∧ g i = a := by
    by_contra hh
    let A := (g.permMatrix ℂ - 1).submatrix (![a, i] : Fin 2 → Fin n) ![a, i]
    have hd : A.det ≠ 0 := by
      simp only [A, det_fin_two, submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, entry]
      by_cases h1 : g a = i <;> by_cases h2 : g i = a <;>
        simp [ha, hi, hia, hia.symm, h1, h2] at hh ⊢ <;> norm_num <;> contradiction
    have hh' := rank_submatrix_le (g.permMatrix ℂ - 1) (![a, i] : Fin 2 → Fin n) ![a, i]
    change A.rank ≤ _ at hh'
    rw [rank_of_det_ne_zero hd] at hh'
    unfold OMA.S_mo_219176.IsRefl at h
    rw [h] at hh'
    norm_num at hh'
  have hb : g (g a) ≠ g a := fun e => ha (g.injective e)
  have hc := (hr (g a) hb ha).2
  refine ⟨a, g a, ha.symm, ?_⟩
  ext i
  by_cases hi : i = a
  · subst i; simp
  by_cases hj : i = g a
  · subst i; simp [hc]
  rw [swap_apply_of_ne_of_ne hi hj]
  by_contra hne
  exact hj (hr i (fun e => hne (congrArg Fin.val e)) hi).1.symm

def block (m : ℕ) : Subgroup (Perm (Fin (m+4))) where
  carrier := {g | ∀ x, (g x = 0 ∨ g x = 1) ↔ (x = 0 ∨ x = 1)}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh x
    exact (hg (h x)).trans (hh x)
  inv_mem' := by
    intro g hg x
    simpa using (hg (g⁻¹ x)).symm

lemma block_swap {m : ℕ} {a b : Fin (m+4)}
    (h : (a = 0 ∨ a = 1) ↔ (b = 0 ∨ b = 1)) : swap a b ∈ block m := by
  intro x
  change (swap a b x = 0 ∨ swap a b x = 1) ↔ _
  by_cases ha : x = a
  · subst x; simpa using h.symm
  by_cases hb : x = b
  · subst x; simpa using h
  simp [swap_apply_of_ne_of_ne ha hb]

lemma distinct_small (m : ℕ) :
    (0 : Fin (m+4)) ≠ 1 ∧ (0 : Fin (m+4)) ≠ 2 ∧ (0 : Fin (m+4)) ≠ 3 ∧
    (1 : Fin (m+4)) ≠ 2 ∧ (1 : Fin (m+4)) ≠ 3 ∧ (2 : Fin (m+4)) ≠ 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have he := congrArg Fin.val h
  · change 0 % (m+4) = 1 % (m+4) at he
    rw [Nat.mod_eq_of_lt (show 0 < m+4 by omega), Nat.mod_eq_of_lt (show 1 < m+4 by omega)] at he
    omega
  · change 0 % (m+4) = 2 % (m+4) at he
    rw [Nat.mod_eq_of_lt (show 0 < m+4 by omega), Nat.mod_eq_of_lt (show 2 < m+4 by omega)] at he
    omega
  · change 0 % (m+4) = 3 % (m+4) at he
    rw [Nat.mod_eq_of_lt (show 0 < m+4 by omega), Nat.mod_eq_of_lt (show 3 < m+4 by omega)] at he
    omega
  · change 1 % (m+4) = 2 % (m+4) at he
    rw [Nat.mod_eq_of_lt (show 1 < m+4 by omega), Nat.mod_eq_of_lt (show 2 < m+4 by omega)] at he
    omega
  · change 1 % (m+4) = 3 % (m+4) at he
    rw [Nat.mod_eq_of_lt (show 1 < m+4 by omega), Nat.mod_eq_of_lt (show 3 < m+4 by omega)] at he
    omega
  · change 2 % (m+4) = 3 % (m+4) at he
    rw [Nat.mod_eq_of_lt (show 2 < m+4 by omega), Nat.mod_eq_of_lt (show 3 < m+4 by omega)] at he
    omega

lemma Hblock (m : ℕ) : H m ≤ block m := by
  apply (Subgroup.closure_le _).2
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl <;> apply block_swap
  · simp
  · obtain ⟨_,h02,h03,h12,h13,_⟩ := distinct_small m
    simp [h02.symm,h03.symm,h12.symm,h13.symm]

lemma normal_swap_block {m : ℕ} {a b : Fin (m+4)}
    (h : swap a b ∈ Subgroup.normalizer (H m : Set (Perm (Fin (m+4))))) :
    swap a b ∈ block m := by
  have hs : swap (swap a b (0 : Fin (m+4))) (swap a b 1) ∈ H m := by
    have hh := (Subgroup.mem_normalizer_iff.mp h (swap 0 1)).mp
      (Subgroup.subset_closure (by simp) : swap 0 1 ∈ H m)
    rwa [mul_swap_eq_swap_mul, mul_inv_cancel_right] at hh
  have he := Hblock m hs
  have he' := he (swap a b 0)
  change (_ = 0 ∨ _ = 1) ↔ (_ = 0 ∨ _ = 1) at he'
  rw [swap_apply_left] at he'
  apply block_swap
  by_contra hn
  by_cases ha : a = 0 ∨ a = 1 <;> by_cases hb : b = 0 ∨ b = 1
  · exact hn (iff_of_true ha hb)
  · have h01 := (distinct_small m).1
    rcases ha with rfl | rfl <;> simp_all [swap_apply_def]
  · have h01 := (distinct_small m).1
    rcases hb with rfl | rfl <;> simp_all [swap_apply_def]
  · exact hn (iff_of_false ha hb)

end OMA.P_mo_219176

open OMA.P_mo_219176

theorem OMA.solution : type_of% @OMA.S_mo_219176.main := by
  intro m
  refine ⟨?_, ?_, ?_⟩
  · apply (Subgroup.eq_top_iff' _).2
    intro g
    induction g using Perm.swap_induction_on with
    | one => exact Subgroup.one_mem _
    | swap_mul g a b hab ih =>
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (refl_swap hab)) ih
  · apply le_antisymm
    · obtain ⟨h01,_,_,_,_,h23⟩ := distinct_small m
      apply (Subgroup.closure_le _).2
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl <;>
        apply Subgroup.subset_closure <;> exact ⟨Subgroup.subset_closure (by simp), refl_swap (by assumption)⟩
    · exact (Subgroup.closure_le _).2 fun g hg => hg.1
  · obtain ⟨h01,h02,h03,h12,h13,h23⟩ := distinct_small m
    let g : Perm (Fin (m+4)) := swap 0 2 * swap 1 3
    have hn : g ∈ Subgroup.normalizer (H m : Set (Perm (Fin (m+4)))) := by
      apply Subgroup.normalizer_le_normalizer_closure
      apply Subgroup.mem_normalizer_fintype
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      rcases hp with rfl | rfl <;> rw [mul_swap_eq_swap_mul, mul_inv_cancel_right] <;>
        simp [g, Perm.mul_apply, swap_apply_def, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
    have hle : Subgroup.closure {p | p ∈ Subgroup.normalizer (H m : Set (Perm (Fin (m+4)))) ∧ OMA.S_mo_219176.IsRefl p} ≤ block m := by
      apply (Subgroup.closure_le _).2
      intro p hp
      obtain ⟨a,b,_,rfl⟩ := swap_of_refl hp.2
      exact normal_swap_block hp.1
    intro eq
    rw [eq] at hle
    have hc := hle hn
    have hd := hc 0
    simp [g, Perm.mul_apply, swap_apply_def, h03, h03.symm, h02.symm, h12.symm] at hd
