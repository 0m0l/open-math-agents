import OMAStatements.S_mo_341331
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_341331.main := by
  constructor
  · intro p hp n
    set F := p.roots.toFinset.biUnion (fun x => ({⌊x⌋₊, ⌊x⌋₊ - 1} : Finset ℕ)) with hF
    have hsub : OMA.S_mo_341331.hits p n ⊆ ↑F := by
      rintro k ⟨hk1, hkn, x, ⟨hxl, hxu⟩, hx0⟩
      rw [Finset.mem_coe, hF, Finset.mem_biUnion]
      refine ⟨x, ?_, ?_⟩
      · rw [Multiset.mem_toFinset]; exact (Polynomial.mem_roots hp).mpr hx0
      · have h1 : k ≤ ⌊x⌋₊ := Nat.le_floor hxl
        have hx1 : (1 : ℝ) ≤ x := le_trans (by exact_mod_cast hk1) hxl
        have h2 : ⌊x⌋₊ < k + 2 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
    calc (OMA.S_mo_341331.hits p n).ncard ≤ F.card := by
          rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Finset.finite_toSet F)
      _ ≤ ∑ x ∈ p.roots.toFinset, ({⌊x⌋₊, ⌊x⌋₊ - 1} : Finset ℕ).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ p.roots.toFinset, 2 :=
          Finset.sum_le_sum (fun x _ => (Finset.card_insert_le _ _).trans (by simp))
      _ = 2 * p.roots.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * p.natDegree := by
          have := (Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p)
          omega
  · intro h
    have h1 := h (Polynomial.X - Polynomial.C 2) (Polynomial.X_sub_C_ne_zero 2) 2
    rw [Polynomial.natDegree_X_sub_C] at h1
    have hfin : (OMA.S_mo_341331.hits (Polynomial.X - Polynomial.C 2) 2).Finite :=
      (Set.finite_Icc 1 2).subset (fun k hk => ⟨hk.1, hk.2.1⟩)
    have hs : ({1, 2} : Set ℕ) ⊆ OMA.S_mo_341331.hits (Polynomial.X - Polynomial.C 2) 2 := by
      intro k hk
      rcases hk with rfl | rfl
      · exact ⟨le_refl _, by norm_num, 2, ⟨by norm_num, by norm_num⟩, by simp⟩
      · exact ⟨by norm_num, le_refl _, 2, ⟨by norm_num, by norm_num⟩, by simp⟩
    have h2 := Set.ncard_le_ncard hs hfin
    rw [Set.ncard_pair (by norm_num)] at h2
    omega
