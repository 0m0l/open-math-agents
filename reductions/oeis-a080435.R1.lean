import OMAStatements.S_oeis_a080435

namespace OMA.R_oeis_a080435_R1

def H1 : Prop :=
  ∀ a : ℕ → ℕ, OMA.S_oeis_a080435.IsA080435 a →
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → n ^ 5 ≤ a n ^ 2

def H2 : Prop :=
  ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N →
    N ^ 5 ≤ ((Finset.Icc 2 N).filter Nat.Prime).card ^ 6

section Helpers

private theorem a_strictMono {a : ℕ → ℕ} (ha : OMA.S_oeis_a080435.IsA080435 a) :
    ∀ i j : ℕ, 1 ≤ i → i < j → a i < a j := by
  intro i j hi hij
  induction j with
  | zero => omega
  | succ m ih =>
    have hstep : a m < a (m + 1) := by
      have h := (ha.2 (m + 1) (by omega)).1
      simpa using h
    by_cases h : i = m
    · subst h
      exact hstep
    · exact lt_trans (ih (by omega)) hstep

private theorem le_a_self {a : ℕ → ℕ} (ha : OMA.S_oeis_a080435.IsA080435 a) :
    ∀ n : ℕ, 1 ≤ n → n ≤ a n := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      rw [ha.1]
    · have h1 := ih (by omega)
      have h2 := a_strictMono ha m (m + 1) (by omega) (by omega)
      omega

private theorem repPrimes_card_le_sq {a : ℕ → ℕ} (ha : OMA.S_oeis_a080435.IsA080435 a) (N : ℕ)
    [DecidablePred fun p : ℕ => p.Prime ∧ ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ a i + a j = p] :
    ((Finset.Icc 2 N).filter
      (fun p => p.Prime ∧ ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ a i + a j = p)).card ≤
    ((Finset.Icc 1 N).filter (fun k => a k ≤ N)).card ^ 2 := by
  classical
  let T : Finset ℕ := (Finset.Icc 1 N).filter (fun k => a k ≤ N)
  have hsub :
      (Finset.Icc 2 N).filter
        (fun p => p.Prime ∧ ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ a i + a j = p) ⊆
      (T ×ˢ T).image (fun q => a q.1 + a q.2) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_product] at hp ⊢
    rcases hp with ⟨⟨_, hpN⟩, _, i, j, hi, hj, heq⟩
    have hai : a i ≤ N := by omega
    have haj : a j ≤ N := by omega
    have hiN : i ≤ N := le_trans (le_a_self ha i hi) hai
    have hjN : j ≤ N := le_trans (le_a_self ha j hj) haj
    refine ⟨(i, j), ?_, heq⟩
    simp [T, hi, hiN, hai, hj, hjN, haj]
  calc ((Finset.Icc 2 N).filter
          (fun p => p.Prime ∧ ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ a i + a j = p)).card
      ≤ ((T ×ˢ T).image (fun q => a q.1 + a q.2)).card := Finset.card_le_card hsub
    _ ≤ (T ×ˢ T).card := Finset.card_image_le
    _ = T.card * T.card := Finset.card_product T T
    _ = T.card ^ 2 := (sq T.card).symm

private theorem active_card_pow_five_le {a : ℕ → ℕ} (ha : OMA.S_oeis_a080435.IsA080435 a)
    {n0 N : ℕ} (hgrow : ∀ n : ℕ, n0 ≤ n → n ^ 5 ≤ a n ^ 2) (hN : n0 ^ 3 ≤ N) :
    ((Finset.Icc 1 N).filter (fun k => a k ≤ N)).card ^ 5 ≤ N ^ 2 := by
  let T : Finset ℕ := (Finset.Icc 1 N).filter (fun k => a k ≤ N)
  change T.card ^ 5 ≤ N ^ 2
  have hmem_of_pos : 1 ≤ T.card → T.card ∈ T := by
    intro hm
    by_contra hnot
    have hsub : T ⊆ Finset.Icc 1 (T.card - 1) := by
      intro k hk
      have hk' := Finset.mem_filter.mp hk
      have hkIcc := Finset.mem_Icc.mp hk'.1
      refine Finset.mem_Icc.mpr ⟨hkIcc.1, ?_⟩
      by_contra hge
      have hmk : T.card ≤ k := by omega
      have ha_le : a T.card ≤ a k := by
        by_cases heq : T.card = k
        · rw [heq]
        · exact (a_strictMono ha T.card k hm (by omega)).le
      have hNle : T.card ≤ N := le_trans hmk hkIcc.2
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, hNle⟩, le_trans ha_le hk'.2⟩)
    have hle := Finset.card_le_card hsub
    have hcard : (Finset.Icc 1 (T.card - 1)).card = T.card - 1 := by simp
    omega
  by_cases hlt : T.card < n0
  · calc T.card ^ 5
        ≤ n0 ^ 5 := Nat.pow_le_pow_left hlt.le 5
      _ ≤ n0 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (n0 ^ 3) ^ 2 := by ring
      _ ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
  · by_cases h0 : T.card = 0
    · simp [h0]
    · have hmem : T.card ∈ T := hmem_of_pos (by omega)
      have ha_le : a T.card ≤ N := (Finset.mem_filter.mp hmem).2
      calc T.card ^ 5
          ≤ a T.card ^ 2 := hgrow T.card (by omega)
        _ ≤ N ^ 2 := Nat.pow_le_pow_left ha_le 2

private theorem missed_card_ge {a : ℕ → ℕ} (ha : OMA.S_oeis_a080435.IsA080435 a) (N : ℕ)
    [DecidablePred fun p : ℕ => p.Prime ∧ ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i + a j ≠ p] :
    ((Finset.Icc 2 N).filter Nat.Prime).card ≤
      ((Finset.Icc 2 N).filter
        (fun p => p.Prime ∧ ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i + a j ≠ p)).card +
      ((Finset.Icc 1 N).filter (fun k => a k ≤ N)).card ^ 2 := by
  let M := (Finset.Icc 2 N).filter
    (fun p => p.Prime ∧ ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i + a j ≠ p)
  classical
  let R := (Finset.Icc 2 N).filter
    (fun p => p.Prime ∧ ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ a i + a j = p)
  have hsub : (Finset.Icc 2 N).filter Nat.Prime ⊆ M ∪ R := by
    intro p hp
    simp only [M, R, Finset.mem_union, Finset.mem_filter] at hp ⊢
    by_cases hrep : ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ a i + a j = p
    · exact Or.inr ⟨hp.1, hp.2, hrep⟩
    · refine Or.inl ⟨hp.1, hp.2, ?_⟩
      intro i j hi hj heq
      exact hrep ⟨i, j, hi, hj, heq⟩
  calc ((Finset.Icc 2 N).filter Nat.Prime).card
      ≤ (M ∪ R).card := Finset.card_le_card hsub
    _ ≤ M.card + R.card := Finset.card_union_le M R
    _ ≤ M.card + ((Finset.Icc 1 N).filter (fun k => a k ≤ N)).card ^ 2 :=
        Nat.add_le_add_left (repPrimes_card_le_sq ha N) M.card

private theorem nat_pow_comparison {t M N : ℕ}
    (ht : t ^ 5 ≤ N ^ 2) (hN1 : 64 * (M + 1) ^ 6 < N) (hN2 : 64 ^ 5 < N) :
    (t ^ 2 + M + 1) ^ 6 < N ^ 5 := by
  by_cases hle : t ^ 2 ≤ M + 1
  · have hsum : t ^ 2 + M + 1 ≤ 2 * (M + 1) := by omega
    have h6 : (t ^ 2 + M + 1) ^ 6 ≤ 64 * (M + 1) ^ 6 := by
      calc (t ^ 2 + M + 1) ^ 6
          ≤ (2 * (M + 1)) ^ 6 := Nat.pow_le_pow_left hsum 6
        _ = 64 * (M + 1) ^ 6 := by ring
    have hNpow : N ≤ N ^ 5 := Nat.le_self_pow (by omega : 5 ≠ 0) N
    omega
  · have hsum : t ^ 2 + M + 1 ≤ 2 * t ^ 2 := by omega
    have h6 : (t ^ 2 + M + 1) ^ 6 ≤ 64 * t ^ 12 := by
      calc (t ^ 2 + M + 1) ^ 6
          ≤ (2 * t ^ 2) ^ 6 := Nat.pow_le_pow_left hsum 6
        _ = 64 * t ^ 12 := by ring
    have h30 : ((t ^ 2 + M + 1) ^ 6) ^ 5 < (N ^ 5) ^ 5 := by
      have hNpos : 0 < N ^ 24 := pow_pos (by omega : 0 < N) 24
      calc ((t ^ 2 + M + 1) ^ 6) ^ 5
          ≤ (64 * t ^ 12) ^ 5 := Nat.pow_le_pow_left h6 5
        _ = 64 ^ 5 * (t ^ 5) ^ 12 := by ring
        _ ≤ 64 ^ 5 * (N ^ 2) ^ 12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 12)
        _ = 64 ^ 5 * N ^ 24 := by ring
        _ < N * N ^ 24 := Nat.mul_lt_mul_of_pos_right hN2 hNpos
        _ = (N ^ 5) ^ 5 := by ring
    exact lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) h30

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080435.main := by
  classical
  intro h1 h2 a ha
  rcases h1 a ha with ⟨n0, hgrow⟩
  rcases h2 with ⟨N1, hpi⟩
  by_contra hnot_inf
  have hfin : {p : ℕ | Nat.Prime p ∧ ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i + a j ≠ p}.Finite :=
    Set.not_infinite.mp hnot_inf
  let F : Finset ℕ := hfin.toFinset
  let M : ℕ := F.card
  let N : ℕ := max (max N1 (n0 ^ 3)) (max (64 * (M + 1) ^ 6 + 1) (64 ^ 5 + 1))
  have hN_ge_N1 : N1 ≤ N :=
    le_trans (le_max_left N1 (n0 ^ 3))
      (le_max_left (max N1 (n0 ^ 3)) (max (64 * (M + 1) ^ 6 + 1) (64 ^ 5 + 1)))
  have hN_ge_n0 : n0 ^ 3 ≤ N :=
    le_trans (le_max_right N1 (n0 ^ 3))
      (le_max_left (max N1 (n0 ^ 3)) (max (64 * (M + 1) ^ 6 + 1) (64 ^ 5 + 1)))
  have hN_gt_M : 64 * (M + 1) ^ 6 < N := by
    have hle := le_trans (le_max_left (64 * (M + 1) ^ 6 + 1) (64 ^ 5 + 1))
      (le_max_right (max N1 (n0 ^ 3)) (max (64 * (M + 1) ^ 6 + 1) (64 ^ 5 + 1)))
    exact Nat.lt_of_succ_le hle
  have hN_gt_64 : 64 ^ 5 < N := by
    have hle := le_trans (le_max_right (64 * (M + 1) ^ 6 + 1) (64 ^ 5 + 1))
      (le_max_right (max N1 (n0 ^ 3)) (max (64 * (M + 1) ^ 6 + 1) (64 ^ 5 + 1)))
    exact Nat.lt_of_succ_le hle
  let t : ℕ := ((Finset.Icc 1 N).filter (fun k => a k ≤ N)).card
  have ht : t ^ 5 ≤ N ^ 2 := active_card_pow_five_le ha hgrow hN_ge_n0
  have hpow : (t ^ 2 + M + 1) ^ 6 < ((Finset.Icc 2 N).filter Nat.Prime).card ^ 6 :=
    lt_of_lt_of_le (nat_pow_comparison ht hN_gt_M hN_gt_64) (hpi N hN_ge_N1)
  have hlt : t ^ 2 + M + 1 < ((Finset.Icc 2 N).filter Nat.Prime).card :=
    lt_of_pow_lt_pow_left₀ 6 (Nat.zero_le _) hpow
  have hmiss_ge := missed_card_ge ha N
  change ((Finset.Icc 2 N).filter Nat.Prime).card ≤
    ((Finset.Icc 2 N).filter
      (fun p => p.Prime ∧ ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i + a j ≠ p)).card + t ^ 2 at hmiss_ge
  have hmiss_le :
      ((Finset.Icc 2 N).filter
        (fun p => p.Prime ∧ ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i + a j ≠ p)).card ≤ M := by
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp
    exact hfin.mem_toFinset.mpr hp.2
  omega

end OMA.R_oeis_a080435_R1
