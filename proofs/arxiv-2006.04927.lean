import OMAStatements.S_arxiv_2006_04927
import Mathlib
open OMA.S_arxiv_2006_04927 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_04927.main := by
  intro a ha0 ha1
  refine ⟨(1-a)^2/16, 4, by nlinarith, by norm_num, ?_⟩
  intro g hg
  have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  unfold latticeCount
  constructor
  · set m := ⌈(1-a)*g/4⌉₊ with hm
    have hm1 : (m:ℝ) < (1-a)*g/4 + 1 := Nat.ceil_lt_add_one (by nlinarith)
    have hm2 : (1-a)*g/4 ≤ m := Nat.le_ceil _
    have hmg : m ≤ g := by
      rw [hm]; apply Nat.ceil_le.2; nlinarith
    have key : m * m ≤ ((Finset.range (g + 1) ×ˢ Finset.range (g + 1)).filter
        (fun p : ℕ × ℕ => 2 * (p.2 : ℝ) < (p.1 : ℝ) - a * g)).card := by
      have := Finset.card_le_card_of_injOn (s := Finset.range m ×ˢ Finset.range m)
        (t := ((Finset.range (g + 1) ×ˢ Finset.range (g + 1)).filter
        (fun p : ℕ × ℕ => 2 * (p.2 : ℝ) < (p.1 : ℝ) - a * g)))
        (fun p => (g - p.1, p.2)) ?_ ?_
      · simpa using this
      · intro p hp
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp
        simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_setOf_eq]
        obtain ⟨h1, h2⟩ := hp
        have e : ((g - p.1 : ℕ) : ℝ) = g - p.1 := by
          rw [Nat.cast_sub (by omega)]
        have h1' : (p.1:ℝ) + 1 ≤ m := by exact_mod_cast h1
        have h2' : (p.2:ℝ) + 1 ≤ m := by exact_mod_cast h2
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [e]
        nlinarith
      · intro p hp q hq h
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp hq
        simp only [Prod.mk.injEq] at h
        ext <;> omega
    have := (Nat.cast_le (α := ℝ)).2 key
    push_cast at this
    nlinarith [mul_self_le_mul_self (by nlinarith : (0:ℝ) ≤ (1-a)*g/4) hm2]
  · have : ((Finset.range (g + 1) ×ˢ Finset.range (g + 1)).filter
        (fun p : ℕ × ℕ => 2 * (p.2 : ℝ) < (p.1 : ℝ) - a * g)).card ≤ (g+1)*(g+1) := by
      refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
      simp
    have h2 : (((g+1)*(g+1) : ℕ) : ℝ) ≤ 4 * (g:ℝ)^2 := by push_cast; nlinarith
    exact (Nat.cast_le.2 this).trans h2
