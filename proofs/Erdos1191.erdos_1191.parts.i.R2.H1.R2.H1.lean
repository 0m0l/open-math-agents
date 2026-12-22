import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R2
import Mathlib

/-!
# Proof of Erdos1191.erdos_1191.parts.i.R2.H1.R2.H1

Given `d > 0` and `s > 0`, choose `N = max (2 * s) (192 * d * s)` and `n ≥ N`.
1. Since `W = S ∩ (2 ^ (5 * n), 2 ^ (6 * n)]` is a finite Sidon set contained in `[1, 2 ^ (6 * n)]`,
   `sidon_short_pairs_le` with `h = 2 ^ (6 * n)` bounds its ordered pairs and forces
   `W.card ≤ 2 * 2 ^ (3 * n)`.
2. Partition `[5 * n, 6 * n]` into `K = n / s` disjoint stride-`s` annuli
   `A_k = S ∩ (2 ^ (5 * n + k * s), 2 ^ (5 * n + (k + 1) * s)]` (`k < K`). Applying
   `cell_partition_sq_le` with width `h = 2 ^ (4 * n)` and `M = 2 ^ (j + s - 4 * n)` to each `A_k`
   gives `2 ^ (4 * n) < 24 * d * n * ((A_k).card + 2 * P_k)`.
3. Summing over `k < K` using pairwise disjointness of `A_k ⊆ W` and `P_k ⊆ PW` yields
   `K * 2 ^ (4 * n) < 24 * d * n * W.card + 48 * d * n * PW.card`.
4. Since `n ≤ 2 * K * s` and `192 * d * s ≤ n < 2 ^ n`, we have `2 * (24 * d * n * W.card) ≤ K * 2 ^ (4 * n)`,
   leaving `K * 2 ^ (4 * n) < K * (192 * d * s * PW.card)`, hence `2 ^ (4 * n) < 192 * d * s * PW.card`.
-/
-- Credit: @longvvy

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R2

open Finset

private lemma card_sq_eq_card_add_two_lt_pairs (W : Finset ℕ) :
    W.card ^ 2 = W.card + 2 * ((W ×ˢ W).filter (fun p => p.1 < p.2)).card := by
  classical
  let P := (W ×ˢ W).filter (fun p => p.1 < p.2)
  let Q := (W ×ˢ W).filter (fun p => p.2 < p.1)
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    omega
  have hunion : P ∪ Q = W.offDiag := by
    ext ⟨a, b⟩
    simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨⟨ha, hb⟩, hlt⟩)
      · exact ⟨ha, hb, ne_of_lt hlt⟩
      · exact ⟨ha, hb, ne_of_gt hlt⟩
    · rintro ⟨ha, hb, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
      · exact Or.inr ⟨⟨ha, hb⟩, hlt⟩
  have hPQ : P.card = Q.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [P, Q, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      simp only [P, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨(q.2, q.1), ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
  have hoff : W.offDiag.card = W.card * W.card - W.card := Finset.offDiag_card W
  have hsum : P.card + Q.card = W.offDiag.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hge : W.card ≤ W.card * W.card := Nat.le_mul_self W.card
  have hsq_eq : W.card ^ 2 = W.card * W.card := sq W.card
  change W.card ^ 2 = W.card + 2 * P.card
  omega

private lemma sidon_window_card_le {S W : Finset ℕ} (hS : IsSidon (S : Set ℕ))
    (hsub : W ⊆ S) (n : ℕ) (hub : ∀ x ∈ W, x ≤ 2 ^ (6 * n)) :
    W.card ≤ 2 * 2 ^ (3 * n) := by
  let PW := (W ×ˢ W).filter (fun p => p.1 < p.2)
  let PS := (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.2 ≤ p.1 + 2 ^ (6 * n))
  have hPW_sub : PW ⊆ PS := by
    intro p hp
    simp only [PW, PS, Finset.mem_filter, Finset.mem_product] at hp ⊢
    have h2 : p.2 ≤ 2 ^ (6 * n) := hub p.2 hp.1.2
    exact ⟨⟨hsub hp.1.1, hsub hp.1.2⟩, hp.2, Nat.le_trans h2 (Nat.le_add_left _ _)⟩
  have hPW_le : PW.card ≤ 2 ^ (6 * n) :=
    (Finset.card_le_card hPW_sub).trans (sidon_short_pairs_le hS (2 ^ (6 * n)))
  have hsq := card_sq_eq_card_add_two_lt_pairs W
  change W.card ^ 2 = W.card + 2 * PW.card at hsq
  by_contra! hgt
  have hlo : 2 * 2 ^ (3 * n) + 1 ≤ W.card := hgt
  have hsub1 : (2 * 2 ^ (3 * n) + 1) * (2 * 2 ^ (3 * n)) ≤ W.card * (W.card - 1) :=
    Nat.mul_le_mul hlo (by omega)
  have hsq' : W.card * (W.card - 1) = 2 * PW.card := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← sq]
    omega
  have hpow : (2 ^ (3 * n)) ^ 2 = 2 ^ (6 * n) := by
    rw [← pow_mul, show 3 * n * 2 = 6 * n by ring]
  have h4 : (2 * 2 ^ (3 * n) + 1) * (2 * 2 ^ (3 * n)) = 4 * 2 ^ (6 * n) + 2 * 2 ^ (3 * n) := by
    rw [← hpow]
    ring
  have hpos : 0 < 2 ^ (6 * n) := Nat.two_pow_pos (6 * n)
  omega

private lemma solution_aux : H1 := by
  intro d s hd hs
  refine ⟨max (2 * s) (192 * d * s), ?_, ?_⟩
  · have : 0 < 2 * s := by omega
    exact lt_of_lt_of_le this (le_max_left _ _)
  · intro n hn S hS hdense
    have hn2s : 2 * s ≤ n := (le_max_left _ _).trans hn
    have hn192 : 192 * d * s ≤ n := (le_max_right _ _).trans hn
    let W := S.filter (fun x => 2 ^ (5 * n) < x ∧ x ≤ 2 ^ (6 * n))
    let PW := (W ×ˢ W).filter (fun p => p.1 < p.2 ∧ p.2 ≤ p.1 + 2 ^ (4 * n))
    change 2 ^ (4 * n) < 192 * d * s * PW.card
    have hW_sub : W ⊆ S := Finset.filter_subset _ _
    have hW_ub : ∀ x ∈ W, x ≤ 2 ^ (6 * n) := fun x hx => (Finset.mem_filter.mp hx).2.2
    have hW_card : W.card ≤ 2 * 2 ^ (3 * n) := sidon_window_card_le hS hW_sub n hW_ub
    let K := n / s
    have hK_pos : 0 < K := Nat.div_pos (by omega) hs
    have hn_le_2Ks : n ≤ 2 * K * s := by
      have hdiv : s * K + n % s = n := Nat.div_add_mod n s
      have hmod : n % s < s := Nat.mod_lt n hs
      have hsKs : s ≤ s * K := Nat.le_mul_of_pos_right s hK_pos
      nlinarith
    let A : ℕ → Finset ℕ := fun k =>
      S.filter (fun x => 2 ^ (5 * n + k * s) < x ∧ x ≤ 2 ^ (5 * n + (k + 1) * s))
    let P : ℕ → Finset (ℕ × ℕ) := fun k =>
      (A k ×ˢ A k).filter (fun p => p.1 < p.2 ∧ p.2 ≤ p.1 + 2 ^ (4 * n))
    have hA_sub_W : ∀ k ∈ Finset.range K, A k ⊆ W := by
      intro k hk x hx
      have hk_lt : k < K := Finset.mem_range.mp hk
      simp only [A, W, Finset.mem_filter] at hx ⊢
      have hlo : 5 * n ≤ 5 * n + k * s := Nat.le_add_right _ _
      have hk1 : (k + 1) * s ≤ n := by
        calc (k + 1) * s ≤ K * s := Nat.mul_le_mul_right s hk_lt
          _ ≤ n := Nat.div_mul_le_self n s
      have hhi : 5 * n + (k + 1) * s ≤ 6 * n := by omega
      exact ⟨hx.1, lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hlo) hx.2.1,
        le_trans hx.2.2 (Nat.pow_le_pow_right (by decide) hhi)⟩
    have hA_disj : (Finset.range K : Set ℕ).PairwiseDisjoint A := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [A, Finset.mem_filter] at hx₁ hx₂
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle : 5 * n + (k₁ + 1) * s ≤ 5 * n + k₂ * s := by
          have : (k₁ + 1) * s ≤ k₂ * s := Nat.mul_le_mul_right s hlt
          omega
        have hpow : 2 ^ (5 * n + (k₁ + 1) * s) ≤ 2 ^ (5 * n + k₂ * s) :=
          Nat.pow_le_pow_right (by decide) hle
        omega
      · have hle : 5 * n + (k₂ + 1) * s ≤ 5 * n + k₁ * s := by
          have : (k₂ + 1) * s ≤ k₁ * s := Nat.mul_le_mul_right s hlt
          omega
        have hpow : 2 ^ (5 * n + (k₂ + 1) * s) ≤ 2 ^ (5 * n + k₁ * s) :=
          Nat.pow_le_pow_right (by decide) hle
        omega
    have hA_sum : ∑ k ∈ Finset.range K, (A k).card ≤ W.card := by
      rw [← Finset.card_biUnion hA_disj]
      refine Finset.card_le_card (Finset.biUnion_subset.mpr fun k hk => hA_sub_W k hk)
    have hP_sub_PW : ∀ k ∈ Finset.range K, P k ⊆ PW := by
      intro k hk p hp
      simp only [P, PW, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hA_sub_W k hk hp.1.1, hA_sub_W k hk hp.1.2⟩, hp.2⟩
    have hP_disj : (Finset.range K : Set ℕ).PairwiseDisjoint P := by
      intro k₁ hk₁ k₂ hk₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [P, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      exact Finset.disjoint_left.mp (hA_disj hk₁ hk₂ hne) hp₁.1.1 hp₂.1.1
    have hP_sum : ∑ k ∈ Finset.range K, (P k).card ≤ PW.card := by
      rw [← Finset.card_biUnion hP_disj]
      refine Finset.card_le_card (Finset.biUnion_subset.mpr fun k hk => hP_sub_PW k hk)
    have hstep : ∀ k ∈ Finset.range K,
        2 ^ (4 * n) < 24 * d * n * ((A k).card + 2 * (P k).card) := by
      intro k hk
      have hk_lt : k < K := Finset.mem_range.mp hk
      let j := 5 * n + k * s
      have hjlo : 5 * n ≤ j := Nat.le_add_right _ _
      have hk1 : (k + 1) * s ≤ n := by
        calc (k + 1) * s ≤ K * s := Nat.mul_le_mul_right s hk_lt
          _ ≤ n := Nat.div_mul_le_self n s
      have hjhi : j + s ≤ 6 * n := by
        dsimp [j]
        have hks : k * s + s = (k + 1) * s := by ring
        omega
      have hAj : S.filter (fun x => 2 ^ j < x ∧ x ≤ 2 ^ (j + s)) = A k := by
        ext x
        simp only [A, j, Finset.mem_filter]
        rw [show 5 * n + k * s + s = 5 * n + (k + 1) * s by ring]
      have hdens := hdense j hjlo hjhi
      rw [hAj] at hdens
      let M := 2 ^ (j + s - 4 * n)
      have hM_mul : M * 2 ^ (4 * n) = 2 ^ (j + s) := by
        dsimp [M]
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hcs : (A k).card ^ 2 ≤ M * ((A k).card + 2 * (P k).card) := by
        apply cell_partition_sq_le (A k) (M := M) (h := 2 ^ (4 * n)) (Nat.two_pow_pos (4 * n))
        · intro x hx
          simp only [A, Finset.mem_filter] at hx
          exact lt_of_le_of_lt (Nat.zero_le _) hx.2.1
        · intro x hx
          simp only [A, Finset.mem_filter] at hx
          rw [hM_mul, show j + s = 5 * n + (k + 1) * s by dsimp [j]; ring]
          exact hx.2.2
      have hbound1 : M * 2 ^ (4 * n) <
          M * (4 * d * (j + s) * ((A k).card + 2 * (P k).card)) := by
        calc M * 2 ^ (4 * n) = 2 ^ (j + s) := hM_mul
          _ < 4 * d * (A k).card ^ 2 * (j + s) := hdens
          _ = 4 * d * (j + s) * (A k).card ^ 2 := by ring
          _ ≤ 4 * d * (j + s) * (M * ((A k).card + 2 * (P k).card)) :=
              Nat.mul_le_mul_left _ hcs
          _ = M * (4 * d * (j + s) * ((A k).card + 2 * (P k).card)) := by ring
      have hbound2 : 2 ^ (4 * n) < 4 * d * (j + s) * ((A k).card + 2 * (P k).card) :=
        Nat.lt_of_mul_lt_mul_left hbound1
      have hbound3 : 4 * d * (j + s) * ((A k).card + 2 * (P k).card) ≤
          24 * d * n * ((A k).card + 2 * (P k).card) := by
        have h24 : 4 * d * (j + s) ≤ 24 * d * n := by
          calc 4 * d * (j + s) ≤ 4 * d * (6 * n) := Nat.mul_le_mul_left _ hjhi
            _ = 24 * d * n := by ring
        exact Nat.mul_le_mul_right _ h24
      exact lt_of_lt_of_le hbound2 hbound3
    have hsum_lt : K * 2 ^ (4 * n) <
        24 * d * n * (W.card + 2 * PW.card) := by
      have hne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr hK_pos⟩
      have h1 := Finset.sum_lt_sum_of_nonempty hne hstep
      have hconst : ∑ _k ∈ Finset.range K, 2 ^ (4 * n) = K * 2 ^ (4 * n) := by
        simp [Finset.sum_const]
      have hcomb : (∑ k ∈ Finset.range K, 24 * d * n * ((A k).card + 2 * (P k).card)) =
          24 * d * n * ((∑ k ∈ Finset.range K, (A k).card) +
            2 * (∑ k ∈ Finset.range K, (P k).card)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hconst, hcomb] at h1
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ (Nat.add_le_add hA_sum (Nat.mul_le_mul_left 2 hP_sum)))
    have hpow_n : 192 * d * s ≤ 2 ^ n := le_trans hn192 (le_of_lt Nat.lt_two_pow_self)
    have hW_term : 2 * (24 * d * n * W.card) ≤ K * 2 ^ (4 * n) := by
      calc 2 * (24 * d * n * W.card)
          ≤ 2 * (24 * d * n * (2 * 2 ^ (3 * n))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hW_card)
        _ = 96 * d * n * 2 ^ (3 * n) := by ring
        _ ≤ 96 * d * (2 * K * s) * 2 ^ (3 * n) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn_le_2Ks)
        _ = K * (192 * d * s) * 2 ^ (3 * n) := by ring
        _ ≤ K * 2 ^ n * 2 ^ (3 * n) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K hpow_n)
        _ = K * 2 ^ (4 * n) := by
            rw [mul_assoc, ← pow_add, show n + 3 * n = 4 * n by ring]
    have hPW_term : 96 * d * n * PW.card ≤ K * (192 * d * s * PW.card) := by
      calc 96 * d * n * PW.card
          ≤ 96 * d * (2 * K * s) * PW.card :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn_le_2Ks)
        _ = K * (192 * d * s * PW.card) := by ring
    have h2 : 2 * (K * 2 ^ (4 * n)) <
        2 * (24 * d * n * W.card) + 96 * d * n * PW.card := by
      nlinarith
    have hK_lt : K * 2 ^ (4 * n) < K * (192 * d * s * PW.card) := by omega
    exact Nat.lt_of_mul_lt_mul_left hK_lt

end OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R2

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R2.H1 :=
  OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R2.solution_aux
