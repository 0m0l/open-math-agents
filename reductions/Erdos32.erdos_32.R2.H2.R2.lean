import OMAReductions.R_Erdos32_erdos_32_R2

namespace OMA.R_Erdos32_erdos_32_R2_H2_R2

open Filter Asymptotics
open scoped Classical

/-- Diagonal compactness of binary sequences. Each finite initial segment
of the limit occurs at arbitrarily late indices. -/
def H1 : Prop :=
  ∀ S : ℕ → Finset ℕ, ∃ A : Set ℕ, ∀ L M : ℕ, ∃ t ≥ M,
    ∀ a < L, a ∈ A ↔ a ∈ S t

/-- Finite hitting problem for translates of the primes. The same budget
applies at each cutoff across all horizons, with no compatibility required
between the finite solutions. -/
def H2 : Prop :=
  ∃ (b : ℕ → ℕ) (N : ℕ),
    (fun k : ℕ => (b k : ℝ)) =o[atTop] (fun k : ℕ => (k : ℝ) ^ 2) ∧
    ∀ t : ℕ, ∃ S : Finset ℕ,
      (∀ n : ℕ, N ≤ n → n < 2 ^ (t + 1) → ∃ a ∈ S, a ≤ n ∧ (n - a).Prime) ∧
      ∀ k ≤ t, (S ∩ Finset.range (2 ^ (k + 1))).card ≤ b k

theorem main : H1 → H2 → OMA.R_Erdos32_erdos_32_R2.H2 := by
  intro h1 h2
  obtain ⟨b, N, hb, h⟩ := h2
  choose S hc hs using h
  obtain ⟨A, hA⟩ := h1 S
  let B := fun j : ℕ => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ A)
  have sub (j : ℕ) : B j ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) :=
    Finset.filter_subset _ _
  refine ⟨B, sub, eventually_atTop.mpr ⟨N, ?_⟩, ?_⟩
  · intro k hk n hn
    obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hn
    obtain ⟨t, ht, he⟩ := hA (2 ^ (k + 1)) k
    obtain ⟨a, ha, han, hp⟩ := hc t n
      (hk.trans ((Nat.lt_two_pow_self).le.trans lo))
      (hi.trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ ht)))
    refine ⟨n - a, hp, ?_⟩
    by_cases hz : a = 0
    · left
      omega
    right
    refine ⟨Nat.log 2 a, ?_, a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨Nat.pow_log_le_self 2 hz, Nat.lt_pow_succ_log_self (by decide) a⟩,
      (he a (han.trans_lt hi)).mpr ha⟩, by omega⟩
    by_contra! hlt
    exact (han.trans_lt hi).not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (show k + 1 ≤ Nat.log 2 a from hlt)).trans (Nat.pow_log_le_self 2 hz))
  · apply IsLittleO.of_bound
    intro c hpos
    filter_upwards [hb.bound hpos] with k hbound
    obtain ⟨t, ht, he⟩ := hA (2 ^ (k + 1)) k
    have sep (i j : ℕ) (hij : i < j) : Disjoint (B i) (B j) := by
      apply Finset.disjoint_left.mpr
      intro a hai haj
      exact (Finset.mem_Ico.mp (sub i hai)).2.not_ge
        ((Nat.pow_le_pow_right (by decide : 0 < 2) (show i + 1 ≤ j from hij)).trans
          (Finset.mem_Ico.mp (sub j haj)).1)
    have hd : (↑(Finset.range (k + 1)) : Set ℕ).PairwiseDisjoint B := by
      intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact sep i j hlt
      · exact (sep j i hgt).symm
    have count : ∑ j ∈ Finset.range (k + 1), (B j).card ≤ b k := by
      rw [← Finset.card_biUnion hd]
      apply le_trans _ (hs t k ht)
      apply Finset.card_le_card
      intro a ha
      obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.mp ha
      have hal : a < 2 ^ (k + 1) :=
        (Finset.mem_Ico.mp (sub j haj)).2.trans_le
          (Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hj))
      exact Finset.mem_inter.mpr ⟨(he a hal).mp (Finset.mem_filter.mp haj).2,
        Finset.mem_range.mpr hal⟩
    apply le_trans _ hbound
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast count

end OMA.R_Erdos32_erdos_32_R2_H2_R2
