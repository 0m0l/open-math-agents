import OMAReductions.R_oeis_a377027_R1

-- Reduction oeis-a377027.R1.H2.R1 of step oeis-a377027.R1.H2
-- Credit: @Aranduil

/-!
# A377027: a two-adic balance on first occurrences

On every first occurrence of a value v the next term is a(v). On
every other step with no reset the valuation increases by the valuation
of the rank. Even ranks alone pay at least half the number of non-first
occurrences. First occurrences are separated. A last reset would therefore
force an average loss of at least 1/2 per first occurrence in the limit,
allowing for a logarithmic terminal valuation.

The two estimates below concern only the first occurrences, measuring
the valuations of their values and of the corresponding copied entries
separately. Their proposed gap is 7/4 - 4/3 = 5/12 < 1/2.
-/

namespace OMA.R_oeis_a377027_R1_H2_R1
open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R1 Finset

/-- At each positive even rank store one spare unit to pay for
the following odd rank of the same label. -/
private theorem rank_cost (c : ℕ) :
    1 + (if 0 < c+1 ∧ (c+1)%2 = 0 then 1 else 0) ≤
      (if c+1 = 1 then 1 else 0) + 2 * padicValNat 2 (c+1) +
        (if 0 < c ∧ c%2 = 0 then 1 else 0) := by
  by_cases he : (c+1)%2 = 0
  · have hv : 1 ≤ padicValNat 2 (c+1) :=
      one_le_padicValNat_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero he)
    have hl : (if 0 < c+1 ∧ (c+1)%2 = 0 then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
    omega
  · split_ifs <;> omega

private theorem ranks {a : ℕ → ℕ} (ha : IsA377027 a) (N : ℕ) :
    N ≤ ((range N).filter fun i => count a (i+1) (a (i+1)) = 1).card +
      2 * ∑ i ∈ range N, padicValNat 2 (count a (i+1) (a (i+1))) := by
  let f : ℕ → ℕ := fun c => if 0 < c ∧ c%2 = 0 then 1 else 0
  let T := range (N+1)
  have aux (m : ℕ) (hm : m ≤ N) :
      m + (∑ v ∈ T, f (count a m v)) ≤
        ((range m).filter fun i => count a (i+1) (a (i+1)) = 1).card +
          2 * ∑ i ∈ range m, padicValNat 2 (count a (i+1) (a (i+1))) := by
    induction m with
    | zero => simp [count_zero, f]
    | succ m ih =>
      specialize ih (by omega)
      have hmem : a (m+1) ∈ T := mem_range.mpr
        (by have := (term_bounds ha (m+1) (by omega)).2.1; omega)
      have hu : (∑ v ∈ T.erase (a (m+1)), f (count a (m+1) v)) =
          ∑ v ∈ T.erase (a (m+1)), f (count a m v) := by
        apply sum_congr rfl
        intro v hv
        have hne := (mem_erase.mp hv).1
        rw [count_succ, if_neg (Ne.symm hne), add_zero]
      rw [← sum_erase_add _ _ hmem] at ih
      rw [← sum_erase_add _ (fun v => f (count a (m+1) v)) hmem,
        hu, sum_range_succ, range_add_one, filter_insert]
      have hnot : m ∉ (range m).filter (fun i => count a (i+1) (a (i+1)) = 1) := by simp
      have hk : count a (m+1) (a (m+1)) = count a m (a (m+1)) + 1 := by
        rw [count_succ, if_pos rfl]
      have hcost : 1 + f (count a (m+1) (a (m+1))) ≤
          (if count a (m+1) (a (m+1)) = 1 then 1 else 0) +
            2 * padicValNat 2 (count a (m+1) (a (m+1))) + f (count a m (a (m+1))) := by
        rw [hk]
        exact rank_cost _
      by_cases hn : count a (m+1) (a (m+1)) = 1
      · rw [if_pos hn, card_insert_of_notMem hnot]
        rw [if_pos hn] at hcost
        omega
      · rw [if_neg hn]
        rw [if_neg hn] at hcost
        omega
  exact le_trans (Nat.le_add_right _ _) (aux N le_rfl)

private theorem next_old {a : ℕ → ℕ} (ha : IsA377027 a) {n : ℕ}
    (hn : 1 ≤ n) (h : count a n (a n) = 1) :
    count a (n+1) (a (n+1)) ≠ 1 := by
  have hh := (ha.2 (n+1) (by omega)).1
  rw [Nat.add_sub_cancel] at hh
  have hm := term_bounds ha n hn
  have hp : 0 < count a n (a (n+1)) := by
    rw [hh h]
    exact lt_of_lt_of_le (count_pos hm.1) (count_mono hm.2.1)
  rw [count_succ, if_pos rfl]
  omega

private theorem separated {a : ℕ → ℕ} (ha : IsA377027 a) (N : ℕ) :
    2 * ((range N).filter fun i => count a (i+1) (a (i+1)) = 1).card ≤ N+1 := by
  have aux (m : ℕ) :
      2 * ((range m).filter fun i => count a (i+1) (a (i+1)) = 1).card ≤
        m + if count a m (a m) = 1 then 1 else 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [range_add_one, filter_insert]
      by_cases h : count a (m+1) (a (m+1)) = 1
      · have ho : count a m (a m) ≠ 1 := by
          intro h'
          have hp : 1 ≤ m := by have := count_le a m (a m); omega
          exact next_old ha hp h' h
        rw [if_neg ho] at ih
        rw [if_pos h, card_insert_of_notMem (by simp), if_pos h]
        omega
      · rw [if_neg h, if_neg h]
        split_ifs at ih <;> omega
  have := aux N
  split_ifs at this <;> omega

/-- With a finite cutoff on resets, the sum of rank valuations plus the
copy contribution is paid by first occurrences and the final term,
up to the fixed cost of the initial segment. -/
private theorem balance {a : ℕ → ℕ} (ha : IsA377027 a) (M : ℕ)
    (hM : ∀ n : ℕ, M < n → 2 ≤ count a n (a n) → count a n (a n) * a n ≤ n) :
    ∃ C : ℕ, ∀ N ≥ M,
      let I := (range N).filter (fun i => count a (i+1) (a (i+1)) = 1)
      (∑ i ∈ range N, padicValNat 2 (count a (i+1) (a (i+1)))) +
        (∑ i ∈ I, padicValNat 2 (a (a (i+1)))) ≤
        (∑ i ∈ I, padicValNat 2 (a (i+1))) + padicValNat 2 (a (N+1)) + C := by
  let I := (range M).filter (fun i => count a (i+1) (a (i+1)) = 1)
  refine ⟨(∑ i ∈ range M, padicValNat 2 (count a (i+1) (a (i+1)))) +
      (∑ i ∈ I, padicValNat 2 (a (a (i+1)))), ?_⟩
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact Nat.le_add_left _ _
  | succ N hN ih =>
    dsimp only at ih ⊢
    rw [sum_range_succ, range_add_one, filter_insert]
    have hs := ha.2 (N+1+1) (by omega)
    rw [Nat.add_sub_cancel] at hs
    by_cases h : count a (N+1) (a (N+1)) = 1
    · have hnot : N ∉ (range N).filter (fun i => count a (i+1) (a (i+1)) = 1) := by simp
      rw [if_pos h, sum_insert hnot, sum_insert hnot, hs.1 h, h, padicValNat_one_right]
      omega
    · have hp : 0 < count a (N+1) (a (N+1)) := count_pos (Nat.succ_pos _)
      have hr : 2 ≤ count a (N+1) (a (N+1)) := by omega
      have hh := hs.2.1 hr (Nat.lt_succ_of_le (hM _ (by omega) hr))
      have hpos := (term_bounds ha (N+1) (by omega)).1
      rw [if_neg h, hh, padicValNat.mul hp.ne' hpos.ne']
      omega

private theorem terminal (m : ℕ) (hm : 0 < m) : 32 * padicValNat 2 m ≤ m + 160 := by
  have aux (k : ℕ) : 32 * k ≤ 2^k + 160 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      by_cases h : k < 5
      · omega
      · have hb : 32 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ k by omega)
        omega
  have hp : 2 ^ padicValNat 2 m ≤ m := Nat.le_of_dvd hm pow_padicValNat_dvd
  exact le_trans (aux _) (Nat.add_le_add_right hp _)

/-- On arbitrarily long prefixes the mean valuation of the distinct
labels is at most 7/4. -/
def H1 : Prop :=
  ∀ a, IsA377027 a → {n : ℕ | 1 ≤ n ∧ a n = 1}.Infinite →
    ∀ K : ℕ, ∃ N ≥ K,
      let I := (range N).filter (fun i => count a (i+1) (a (i+1)) = 1)
      4 * (∑ i ∈ I, padicValNat 2 (a (i+1))) ≤ 7 * I.card

/-- On all sufficiently long prefixes the mean valuation of the copies
obtained from the distinct labels is at least 4/3. -/
def H2 : Prop :=
  ∀ a, IsA377027 a → {n : ℕ | 1 ≤ n ∧ a n = 1}.Infinite →
    ∃ K : ℕ, ∀ N ≥ K,
      let I := (range N).filter (fun i => count a (i+1) (a (i+1)) = 1)
      4 * I.card ≤ 3 * (∑ i ∈ I, padicValNat 2 (a (a (i+1))))

theorem main : H1 → H2 → OMA.R_oeis_a377027_R1.H2 := by
  intro h₁ h₂ a ha hi
  by_contra hf
  obtain ⟨M, hM⟩ := Set.Finite.bddAbove (Set.not_infinite.mp hf)
  have tail : ∀ n : ℕ, M < n → 2 ≤ count a n (a n) → count a n (a n) * a n ≤ n := by
    intro n hn hr
    by_contra! h
    have hu : n+1 ≤ M := hM (show n+1 ∈
        {j : ℕ | 2 ≤ j ∧ 2 ≤ count a (j-1) (a (j-1)) ∧
          j ≤ count a (j-1) (a (j-1)) * a (j-1)} from by
      simp only [Set.mem_ofPred_eq, Nat.add_sub_cancel]
      exact ⟨by omega, hr, h⟩)
    omega
  obtain ⟨C, hC⟩ := balance ha M tail
  obtain ⟨K, hK⟩ := h₂ a ha hi
  obtain ⟨N, hN, hA⟩ := h₁ a ha hi (M + K + 100*C + 1000)
  have hB := hK N (by omega)
  have hbal := hC N (by omega)
  have hD := separated ha N
  have hE := ranks ha N
  have hs := term_bounds ha (N+1) (by omega)
  have ht := terminal _ hs.1
  have hu := hs.2.1
  dsimp only at hA hB hbal
  omega

end OMA.R_oeis_a377027_R1_H2_R1
