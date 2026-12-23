import OMAStatements.S_mo_341331
import Mathlib

open Polynomial OMA.S_mo_341331

private lemma coverBound (p : ℝ[X]) (hp : p ≠ 0) (n : ℕ) : (hits p n).ncard ≤ 2 * p.natDegree := by
  classical
  let s := p.roots.toFinset
  let t := s.biUnion (fun x => ({⌊x⌋₊, ⌊x⌋₊ - 1} : Finset ℕ))
  have hs : hits p n ⊆ (t : Set ℕ) := by
    rintro k ⟨hk, _, x, ⟨ha,hb⟩, hx⟩
    have h1 : k ≤ ⌊x⌋₊ := Nat.le_floor ha
    have h2 : ⌊x⌋₊ ≤ k+1 := by
      apply Nat.floor_le_of_le
      exact_mod_cast hb
    apply Finset.mem_biUnion.mpr
    refine ⟨x, Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hx), ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  calc
    _ ≤ (t : Set ℕ).ncard := Set.ncard_le_ncard hs t.finite_toSet
    _ = t.card := Set.ncard_coe_finset _
    _ ≤ ∑ x ∈ s, ({⌊x⌋₊, ⌊x⌋₊ - 1} : Finset ℕ).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ s, 2 := Finset.sum_le_sum (fun _ _ => Finset.card_le_two)
    _ ≤ _ := by
      simp only [Finset.sum_const, smul_eq_mul]
      have h := p.roots.toFinset_card_le.trans (card_roots' p)
      dsimp [s]
      omega

theorem OMA.solution : type_of% @OMA.S_mo_341331.main := by
  classical
  refine ⟨coverBound, ?_⟩
  intro h
  specialize h (X - C 2) (X_sub_C_ne_zero _) 2
  have hs : (↑({1,2} : Finset ℕ) : Set ℕ) ⊆ hits (X - C 2) 2 := by
    intro k hk
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> refine ⟨by decide, by decide, 2, ?_, ?_⟩ <;> norm_num [Set.mem_Icc]
  have hf : (hits (X - C 2) 2).Finite := (Set.finite_Iic 2).subset fun k hk => hk.2.1
  have hh := Set.ncard_le_ncard hs hf
  norm_num [Set.ncard_coe_finset, natDegree_X_sub_C] at hh h
  omega
