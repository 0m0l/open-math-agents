import OMAReductions.R_oeis_a286297_R1

-- Step oeis-a286297.R1.H1: hypothesis H1 of reduction oeis-a286297.R1
-- Credit: @koolkao
-- H1 := (∀ c : ℤ, Set.InjOn (fun r : ℕ => V r c) {r : ℕ | |c| ≤ r}) ∧   (∀ d : ℤ, d ≤ 0 → Set.InjOn (fun r : ℕ => V r (r + d)) {r : ℕ | |(r : ℤ) + d| ≤ r}) ∧   (∀ s : ℤ, 0 ≤ s → Set.InjOn (fun r : ℕ => V r (s - r)) {r : ℕ | |s - r| ≤ r})
--
-- Proof. (1) The set that `next` minimizes over is nonempty (any value above all earlier values),
-- so `next i L` avoids the values of all conflicting cells of `L`. (2) For i < k the pair
-- (cell i, a i) is in `fill k`, so conflicting cells i < k get different values. (3) For |c| ≤ r
-- the index r^2 + r + c lies in [r^2, (r+1)^2), so its cell is (r, c), and a cell in a lower row has
-- a smaller index. (4) Two cells of one column or one diagonal conflict.

open OMA.S_oeis_a286297

lemma OMA.a286297_bound (L : List ((ℕ × ℤ) × ℕ)) : ∃ B : ℕ, ∀ e ∈ L, e.2 < B := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons x L ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B (x.2 + 1), ?_⟩
    intro e he
    rcases List.mem_cons.mp he with h | h
    · rw [h]
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    · exact lt_of_lt_of_le (hB e h) (le_max_left _ _)

lemma OMA.a286297_next_spec (i : ℕ) (L : List ((ℕ × ℤ) × ℕ)) :
    ∀ e ∈ L, Conflict (cell i) e.1 → e.2 ≠ next i L := by
  obtain ⟨B, hB⟩ := OMA.a286297_bound L
  have hne : {v : ℕ | ∀ e ∈ L, Conflict (cell i) e.1 → e.2 ≠ v}.Nonempty :=
    ⟨B, fun e he _ => (hB e he).ne⟩
  exact Nat.sInf_mem hne

lemma OMA.a286297_mem_fill (i k : ℕ) (h : i < k) : (cell i, a i) ∈ fill k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [fill]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | h1
    · exact List.mem_cons.mpr (Or.inr (ih h1))
    · rw [h1]
      exact List.mem_cons.mpr (Or.inl rfl)

lemma OMA.a286297_ne (i k : ℕ) (h : i < k) (hc : Conflict (cell k) (cell i)) : a i ≠ a k :=
  OMA.a286297_next_spec k (fill k) (cell i, a i) (OMA.a286297_mem_fill i k h) hc

lemma OMA.a286297_cell (r : ℕ) (c : ℤ) (h : |c| ≤ (r : ℤ)) :
    cell ((r : ℤ) ^ 2 + r + c).toNat = (r, c) := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have h0 : 0 ≤ (r : ℤ) ^ 2 + r + c := by nlinarith [sq_nonneg (r : ℤ)]
  obtain ⟨idx, hdef⟩ : ∃ idx : ℕ, idx = ((r : ℤ) ^ 2 + r + c).toNat := ⟨_, rfl⟩
  have hidx : (idx : ℤ) = (r : ℤ) ^ 2 + r + c := by
    rw [hdef]
    exact Int.toNat_of_nonneg h0
  rw [← hdef]
  have hs : Nat.sqrt idx = r := by
    symm
    rw [Nat.eq_sqrt']
    constructor
    · zify
      rw [hidx]
      linarith
    · zify
      rw [hidx]
      nlinarith
  unfold OMA.S_oeis_a286297.cell
  rw [hs]
  simp only [Prod.mk.injEq, true_and]
  rw [hidx]
  ring

lemma OMA.a286297_V_ne (r1 r2 : ℕ) (c1 c2 : ℤ) (h1 : |c1| ≤ (r1 : ℤ)) (h2 : |c2| ≤ (r2 : ℤ))
    (hr : r1 < r2) (hc : Conflict ((r2, c2) : ℕ × ℤ) (r1, c1)) : V r1 c1 ≠ V r2 c2 := by
  obtain ⟨hl1, hu1⟩ := abs_le.mp h1
  obtain ⟨hl2, hu2⟩ := abs_le.mp h2
  have hlt : ((r1 : ℤ) ^ 2 + r1 + c1).toNat < ((r2 : ℤ) ^ 2 + r2 + c2).toNat := by
    have h0 : 0 ≤ (r1 : ℤ) ^ 2 + r1 + c1 := by nlinarith [sq_nonneg (r1 : ℤ)]
    have hr' : (r1 : ℤ) + 1 ≤ r2 := by exact_mod_cast hr
    have hsq : ((r1 : ℤ) + 1) ^ 2 ≤ (r2 : ℤ) ^ 2 := pow_le_pow_left₀ (by positivity) hr' 2
    have hlt' : (r1 : ℤ) ^ 2 + r1 + c1 < (r2 : ℤ) ^ 2 + r2 + c2 := by nlinarith
    exact (Int.toNat_lt_toNat (lt_of_le_of_lt h0 hlt')).mpr hlt'
  have e1 := OMA.a286297_cell r1 c1 h1
  have e2 := OMA.a286297_cell r2 c2 h2
  exact OMA.a286297_ne _ _ hlt (by rw [e1, e2]; exact hc)

theorem OMA.solution : OMA.R_oeis_a286297_R1.H1 := by
  unfold OMA.R_oeis_a286297_R1.H1
  have key : ∀ f : ℕ → ℤ,
      (∀ r1 r2 : ℕ, r1 < r2 → Conflict ((r2, f r2) : ℕ × ℤ) (r1, f r1)) →
      Set.InjOn (fun r : ℕ => V r (f r)) {r : ℕ | |f r| ≤ (r : ℤ)} := by
    intro f hf r1 h1 r2 h2 heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact OMA.a286297_V_ne r1 r2 (f r1) (f r2) h1 h2 hlt (hf r1 r2 hlt) heq
    · exact OMA.a286297_V_ne r2 r1 (f r2) (f r1) h2 h1 hlt (hf r2 r1 hlt) heq.symm
  refine ⟨fun c => key (fun _ => c) ?_, fun d _ => key (fun r => (r : ℤ) + d) ?_,
    fun s _ => key (fun r => s - (r : ℤ)) ?_⟩
  · intro r1 r2 _
    exact Or.inr (Or.inl rfl)
  · intro r1 r2 _
    refine Or.inr (Or.inr (Or.inl ?_))
    show ((r2 : ℤ) + d) - (r2 : ℤ) = ((r1 : ℤ) + d) - (r1 : ℤ)
    ring
  · intro r1 r2 _
    refine Or.inr (Or.inr (Or.inr ?_))
    show (s - (r2 : ℤ)) + (r2 : ℤ) = (s - (r1 : ℤ)) + (r1 : ℤ)
    ring
