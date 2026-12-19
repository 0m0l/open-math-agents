import OMAStatements.S_mo_369917
import Mathlib
open scoped Pointwise
theorem mo369917_P_swap {G : Type*} [Group G] {m n : ℕ} (h : OMA.S_mo_369917.P G m n) : OMA.S_mo_369917.P G n m := by
  obtain ⟨A, x, y, hne, hdis, hU, hx, hy⟩ := h
  refine ⟨A ∘ Sum.swap, y, x, fun k => hne _, ?_, ?_, hy, hx⟩
  · intro i _ j _ hij
    exact hdis (Set.mem_univ _) (Set.mem_univ _) (fun e => hij (by simpa using congrArg Sum.swap e))
  · rw [Set.eq_univ_iff_forall] at hU ⊢
    intro z
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hU z)
    exact Set.mem_iUnion.mpr ⟨k.swap, by simpa using hk⟩

theorem mo369917_P_two_le {G : Type*} [Group G] {m n : ℕ} (h : OMA.S_mo_369917.P G m n) : 2 ≤ m := by
  obtain ⟨A, x, y, hne, hdis, hU, hx, hy⟩ := h
  by_contra hm
  have hx1 := Set.eq_univ_iff_forall.mp hx 1
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx1
  have hm1 : m = 1 := by have := i.pos; omega
  subst hm1
  have hall : ∀ z : G, z ∈ A (Sum.inl 0) := by
    intro z
    obtain ⟨i', hi'⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hx (x 0 * z))
    rw [Fin.fin_one_eq_zero i'] at hi'
    obtain ⟨s, hs, hsz⟩ := Set.mem_smul_set.mp hi'
    rw [smul_eq_mul, mul_left_cancel_iff] at hsz
    exact hsz ▸ hs
  obtain ⟨j, -⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hy 1)
  obtain ⟨z, hz⟩ := hne (Sum.inr j)
  have := hdis (Set.mem_univ (Sum.inl 0)) (Set.mem_univ (Sum.inr j)) Sum.inl_ne_inr
  exact Set.disjoint_left.mp this (hall z) hz

theorem OMA.solution : type_of% @OMA.S_mo_369917.main := by
  rintro G _ ⟨⟨m, n, hmn, h⟩, -⟩
  have h1 := mo369917_P_two_le h
  have h2 := mo369917_P_two_le (mo369917_P_swap h)
  have hm7 : m ≤ 7 := by omega
  obtain rfl : n = 7 - m := by omega
  interval_cases m
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (mo369917_P_swap h)
  · exact Or.inl (mo369917_P_swap h)
  · omega
  · omega
