import OMAStatements.S_mo_349545
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_349545.main := by
  have key : ∀ v k : ℕ, 2 ≤ k → ∀ B : Finset (Finset (Fin v)), OMA.S_mo_349545.IsPacking v k B →
      B.card ≤ v * ((v - 1) / (k - 1)) / k := by
    intro v k hk B hB
    obtain ⟨hcard, hpair⟩ := hB
    have hr : ∀ a : Fin v, (B.filter (fun b => a ∈ b)).card ≤ (v - 1) / (k - 1) := by
      intro a
      rw [Nat.le_div_iff_mul_le (by omega)]
      have hdisj : ((B.filter (fun b => a ∈ b)) : Set (Finset (Fin v))).PairwiseDisjoint
          (fun b => b.erase a) := by
        intro b hb c hc hbc
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hb hc
        rw [Function.onFun, Finset.disjoint_left]
        intro y hyb hyc
        rw [Finset.mem_erase] at hyb hyc
        exact hbc (hpair y a hyb.1 b hb.1 c hc.1 hyb.2 hb.2 hyc.2 hc.2)
      have h1 := Finset.card_biUnion hdisj
      have h2 : ∑ b ∈ B.filter (fun b => a ∈ b), (b.erase a).card
          = ∑ b ∈ B.filter (fun b => a ∈ b), (k - 1) := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [Finset.mem_filter] at hb
        rw [Finset.card_erase_of_mem hb.2, hcard b hb.1]
      rw [h2, Finset.sum_const, smul_eq_mul] at h1
      have h3 : ((B.filter (fun b => a ∈ b)).biUnion (fun b => b.erase a)) ⊆ Finset.univ.erase a := by
        intro y hy
        rw [Finset.mem_biUnion] at hy
        obtain ⟨b, _, hy⟩ := hy
        rw [Finset.mem_erase] at hy ⊢
        exact ⟨hy.1, Finset.mem_univ _⟩
      have h4 := Finset.card_le_card h3
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h4
      omega
    have hs := Finset.sum_card_le (B := B) hr
    have he : ∑ s ∈ B, s.card = B.card * k := by
      rw [Finset.sum_congr rfl (fun b hb => hcard b hb), Finset.sum_const, smul_eq_mul]
    rw [he, Fintype.card_fin] at hs
    rw [Nat.le_div_iff_mul_le (by omega)]
    exact hs
  refine ⟨key, ?_⟩
  intro v hv B hB
  have h := key v 6 (by norm_num) B hB
  have h1 : (v - 1) / (6 - 1) ≤ 10 := by omega
  have h2 : v * ((v - 1) / (6 - 1)) ≤ 55 * 10 := Nat.mul_le_mul hv h1
  have h3 : v * ((v - 1) / (6 - 1)) / 6 ≤ 55 * 10 / 6 := Nat.div_le_div_right h2
  omega
