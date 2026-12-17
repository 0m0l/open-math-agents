import OMAStatements.S_mo_341331
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_341331.main := by
  constructor
  · intro p hp n
    classical
    set S : Finset ℕ := p.roots.toFinset.biUnion (fun x => {⌊x⌋₊, ⌊x⌋₊ - 1})
    have hsub : OMA.S_mo_341331.hits p n ⊆ (S : Set ℕ) := by
      intro k hk
      rcases hk with ⟨hk1, _, x, ⟨hx1, hx2⟩, hpx⟩
      have hx_mem : x ∈ p.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
        exact hpx
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨x, hx_mem, ?_⟩
      have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg k) hx1
      have hfl1 : k ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr hx1
      have hfl2 : ⌊x⌋₊ ≤ k + 1 := by
        have hlt : x < ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
        have : ⌊x⌋₊ < k + 2 := (Nat.floor_lt hx0).mpr hlt
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hcard1 : (OMA.S_mo_341331.hits p n).ncard ≤ S.card := by
      calc (OMA.S_mo_341331.hits p n).ncard
          ≤ (S : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet S)
        _ = S.card := Set.ncard_coe_finset S
    have hcard2 : S.card ≤ 2 * p.roots.toFinset.card := by
      calc S.card
          ≤ ∑ x ∈ p.roots.toFinset, ({⌊x⌋₊, ⌊x⌋₊ - 1} : Finset ℕ).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ p.roots.toFinset, 2 := Finset.sum_le_sum fun x _ => Finset.card_le_two
        _ = 2 * p.roots.toFinset.card := by simp [mul_comm]
    have hcard3 : p.roots.toFinset.card ≤ p.natDegree :=
      le_trans (Multiset.toFinset_card_le p.roots) (Polynomial.card_roots' p)
    omega
  · intro h
    set p : Polynomial ℝ := Polynomial.X - Polynomial.C (2 : ℝ)
    have hp_ne : p ≠ 0 := Polynomial.X_sub_C_ne_zero (2 : ℝ)
    have hp_deg : p.natDegree = 1 := Polynomial.natDegree_X_sub_C (2 : ℝ)
    have hle := h p hp_ne 2
    rw [hp_deg] at hle
    have hfin : (OMA.S_mo_341331.hits p 2).Finite :=
      (Finset.finite_toSet (Finset.Icc 1 2)).subset fun k hk =>
        Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hk.1, hk.2.1⟩)
    have h1 : 1 ∈ OMA.S_mo_341331.hits p 2 :=
      ⟨by omega, by omega, 2, ⟨by norm_num, by norm_num⟩, by simp [p]⟩
    have h2 : 2 ∈ OMA.S_mo_341331.hits p 2 :=
      ⟨by omega, by omega, 2, ⟨by norm_num, by norm_num⟩, by simp [p]⟩
    have hsub : ({1, 2} : Set ℕ) ⊆ OMA.S_mo_341331.hits p 2 := by
      intro k hk; rcases hk with rfl | rfl <;> assumption
    have hge : 2 ≤ (OMA.S_mo_341331.hits p 2).ncard :=
      calc 2 = ({1, 2} : Set ℕ).ncard := (Set.ncard_pair (by decide : (1 : ℕ) ≠ 2)).symm
        _ ≤ (OMA.S_mo_341331.hits p 2).ncard := Set.ncard_le_ncard hsub hfin
    omega
