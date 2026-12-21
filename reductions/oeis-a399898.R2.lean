-- Credit: @MBimrose
import OMAStatements.S_oeis_a399898

/-!
# A head-adjacent sufficient condition for infinitely many missed sums (A399898)

Target: `OMA.S_oeis_a399898.main` (infinitely many positive integers missed by all rows
of the greedy grasshopper barrycade of Dębski et al., arXiv:2609.18476).

For a row head `a_i = g i 0`, write `B_i` for the set of prefix sums of rows `< i`.  For
`i >= 1` the stage-0 sums of row `i` are `a_i, a_i + 1`; at stage 1 the target is `2`
and the helper is at least `3`, so row `i` has no prefix sum equal to `a_n + 2` or
`a_n + 3` (lemma `no_sum_head_plus_two_three`).  If `a_i + 3` lies in `B_i` but `a_i + 2`
does not, then `a_i + 2` is missed globally: earlier rows miss it by hypothesis, row `i`
misses it locally, and the next head is at least `a_i + 4` because `a_i + 3` already
blocks the pair starting at `a_i + 2`.

The reduction isolates two genuinely open structural hypotheses:
* `H1`: infinitely many rows `i >= 1` have `a_i + 2` not covered by any earlier row
  (their `a_i + 3` may or may not be covered).
* `H2`: the greedy construction exists and only finitely many rows `i >= 1` have
  both `a_i + 2` and `a_i + 3` uncovered by earlier rows.

Given `H2`, choose its construction `g` and a threshold `N` beyond which no row is
"00".  Given any bound `B`, `H1` for `g` yields some `i >= max B N` with `a_i + 2`
uncovered.  By `H2`'s threshold, `a_i + 3` must then be covered by an earlier row,
so `a_i + 2` is missed globally.  The existential well-definedness component of
`H2` is paired with the open finiteness assertion and is not derivable from `H1`.
All local lemmas are proved from `IsConstruction`; no ported material from other
authors.
-/


namespace OMA.R_oeis_a399898_R2

open OMA.S_oeis_a399898 Finset Filter
open scoped Topology Classical

lemma entry_pos (g : ℕ → ℕ → ℕ) (hg : IsConstruction g) (r i : ℕ) : 0 < g r i := by
  rcases Nat.even_or_odd i with ⟨b, hb⟩ | ⟨b, hb⟩
  · have hi : i = 2 * b := by omega
    subst hi
    obtain ⟨k, _, hkH, _⟩ := hg r b
    exact hkH.1.1.1
  · have hi : i = 2 * b + 1 := by omega
    subst hi
    obtain ⟨k, hkF, _, hk1⟩ := hg r b
    have hkpos : 0 < k := hkF.1.1
    have hk1' : g r (2 * b + 1) = k := by simpa using hk1
    omega

lemma sumPrefix_zero (g : ℕ → ℕ → ℕ) (r : ℕ) : sumPrefix g r 0 = 0 := by
  simp [sumPrefix]

lemma sumPrefix_one (g : ℕ → ℕ → ℕ) (r : ℕ) : sumPrefix g r 1 = g r 0 := by
  simp [sumPrefix]

lemma sumPrefix_succ (g : ℕ → ℕ → ℕ) (r c : ℕ) :
    sumPrefix g r (c + 1) = sumPrefix g r c + g r c := by
  simp [sumPrefix, Finset.sum_range_succ]

lemma sumPrefix_mono (g : ℕ → ℕ → ℕ) (r : ℕ) {c d : ℕ} (h : c ≤ d) :
    sumPrefix g r c ≤ sumPrefix g r d := by
  unfold sumPrefix
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) ?_
  intro x _hx _
  exact Nat.zero_le _

lemma head_le_sumPrefix (g : ℕ → ℕ → ℕ) (r : ℕ) {c : ℕ} (hc : 0 < c) :
    g r 0 ≤ sumPrefix g r c := by
  have h1 : sumPrefix g r 1 ≤ sumPrefix g r c := sumPrefix_mono g r (by omega)
  rwa [sumPrefix_one] at h1

lemma stage0_target (g : ℕ → ℕ → ℕ) (hg : IsConstruction g) (r : ℕ) : g r 1 = 1 := by
  obtain ⟨k, hkF, _, hk1⟩ := hg r 0
  have hkpos : 0 < k := hkF.1.1
  have h1mem : Fresh (g r) 0 1 := by
    refine ⟨by norm_num, ?_⟩
    intro j hj
    omega
  have hle : k ≤ 1 := hkF.2 h1mem
  have hk1' : g r 1 = k := by simpa using hk1
  omega

lemma head_facts (g : ℕ → ℕ → ℕ) (hg : IsConstruction g) (r : ℕ) :
    Available g r (g r 0) ∧ Available g r (g r 0 + 1) ∧ 0 < g r 0 ∧ g r 0 ≠ 1 ∧
      (∀ x : ℕ, 0 < x → x ≠ 1 → Available g r x → Available g r (x + 1) → g r 0 ≤ x) := by
  obtain ⟨k, _, hkHelper, hk1⟩ := hg r 0
  have hg1 : g r 1 = 1 := stage0_target g hg r
  have hk : k = 1 := by
    have h := hk1
    have h' : g r 1 = k := by simpa using h
    omega
  have hleast : IsLeast {x | Helper g r 0 1 x} (g r 0) := by
    simpa [hk] using hkHelper
  have hmem : Helper g r 0 1 (g r 0) := hleast.1
  rcases hmem with ⟨hfresh, hne1, hav1, hav2⟩
  have hsum0 : sumPrefix g r 0 = 0 := sumPrefix_zero g r
  have hav_self : Available g r (g r 0) := by simpa [hsum0] using hav1
  have hav_succ : Available g r (g r 0 + 1) := by simpa [hsum0] using hav2
  refine ⟨hav_self, hav_succ, hfresh.1, hne1, ?_⟩
  intro x hx hx1 havx havs
  apply hleast.2
  refine ⟨?_, hx1, ?_, ?_⟩
  · exact ⟨hx, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  · simpa [hsum0] using havx
  · simpa [hsum0] using havs

lemma sumPrefix_two (g : ℕ → ℕ → ℕ) (hg : IsConstruction g) (i : ℕ) :
    sumPrefix g i 2 = g i 0 + 1 := by
  have hg1 : g i 1 = 1 := stage0_target g hg i
  rw [show (2 : ℕ) = 1 + 1 by norm_num, sumPrefix_succ, sumPrefix_one, hg1]

lemma head_step (g : ℕ → ℕ → ℕ) (hg : IsConstruction g) (r : ℕ) :
    g r 0 + 2 ≤ g (r + 1) 0 := by
  set a := g r 0
  set b := g (r + 1) 0
  rcases head_facts g hg r with ⟨_, _, hapos, hane1, haLeast⟩
  rcases head_facts g hg (r + 1) with ⟨hbAvail, hbAvail1, hbpos, hbne1, _⟩
  have hsum2 : sumPrefix g r 2 = a + 1 := by
    have := sumPrefix_two g hg r
    simp [a] at this ⊢
    exact this
  have hb_ne_a : b ≠ a := by
    intro heq
    have hbad := hbAvail r (by omega) 1 (by norm_num)
    apply hbad
    rw [sumPrefix_one]
    exact heq.symm
  have hb_ne_a1 : b ≠ a + 1 := by
    intro heq
    have hbad := hbAvail r (by omega) 2 (by norm_num)
    apply hbad
    rw [hsum2]
    exact heq.symm
  have hnot_lt : ¬ b < a := by
    intro hlt
    have hav_b_r : Available g r b := by
      intro i hi c hc
      exact hbAvail i (by omega) c hc
    have hav_b1_r : Available g r (b + 1) := by
      intro i hi c hc
      exact hbAvail1 i (by omega) c hc
    have hle := haLeast b hbpos hbne1 hav_b_r hav_b1_r
    omega
  omega

lemma head_lower (g : ℕ → ℕ → ℕ) (hg : IsConstruction g) : ∀ i : ℕ, 2 * i + 2 ≤ g i 0 := by
  intro i
  induction i with
  | zero =>
      rcases head_facts g hg 0 with ⟨_, _, hpos, hne1, _⟩
      omega
  | succ i ih =>
      have hs := head_step g hg i
      omega

lemma head_mono (g : ℕ → ℕ → ℕ) (hg : IsConstruction g) {r s : ℕ} (h : r ≤ s) :
    g r 0 ≤ g s 0 := by
  have hmono : Monotone (fun n => g n 0) :=
    monotone_nat_of_le_succ (fun n => by
      have hstep := head_step g hg n
      omega)
  exact hmono h

lemma target_stage_one (g : ℕ → ℕ → ℕ) (hg : IsConstruction g) {i : ℕ} (hi : 1 ≤ i) :
    ∀ k : ℕ, IsLeast {x | Fresh (g i) (2 * 1) x} k → k = 2 := by
  intro k hk
  have hg1 : g i 1 = 1 := stage0_target g hg i
  have hhead : 4 ≤ g i 0 := by
    have h := head_lower g hg i
    omega
  have h2 : Fresh (g i) 2 2 := by
    constructor
    · norm_num
    · intro j hj
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with rfl | rfl
      · omega
      · rw [hg1]; norm_num
  have hle : k ≤ 2 := hk.2 h2
  have hkpos : 0 < k := hk.1.1
  have hkne : k ≠ 1 := by
    intro h
    have hmem : Fresh (g i) 2 k := hk.1
    have := hmem.2 1 (by norm_num)
    rw [h, hg1] at this
    exact this rfl
  omega

lemma helper_ge_three (g : ℕ → ℕ → ℕ) (hg : IsConstruction g) {i : ℕ} (hi : 1 ≤ i) :
    3 ≤ g i 2 := by
  obtain ⟨k, hkF, hkH, _⟩ := hg i 1
  have hk : k = 2 := target_stage_one g hg hi k hkF
  have hmem : Helper g i 2 2 (g i 2) := by simpa [hk] using hkH.1
  rcases hmem with ⟨hfresh, hxne2, _, _⟩
  have hg0 : 4 ≤ g i 0 := by
    have h := head_lower g hg i
    omega
  have hg1 : g i 1 = 1 := stage0_target g hg i
  have hx0 : g i 2 ≠ g i 0 := by
    intro h; exact (hfresh.2 0 (by norm_num)) h.symm
  have hx1 : g i 2 ≠ 1 := by
    intro h; exact (hfresh.2 1 (by norm_num)) (by rw [hg1]; exact h.symm)
  have hxpos : 0 < g i 2 := hfresh.1
  omega

lemma sumPrefix_three (g : ℕ → ℕ → ℕ) (hg : IsConstruction g) (i : ℕ) :
    sumPrefix g i 3 = g i 0 + 1 + g i 2 := by
  rw [show (3 : ℕ) = 2 + 1 by norm_num, sumPrefix_succ, sumPrefix_two g hg]

lemma no_sum_head_plus_two_three (g : ℕ → ℕ → ℕ) (hg : IsConstruction g)
    {i : ℕ} (hi : 1 ≤ i) (c : ℕ) (hc : 0 < c) :
    sumPrefix g i c ≠ g i 0 + 2 ∧ sumPrefix g i c ≠ g i 0 + 3 := by
  have h2 := sumPrefix_two g hg i
  have h3 := sumPrefix_three g hg i
  have hx3 := helper_ge_three g hg hi
  have hc3 : c = 1 ∨ c = 2 ∨ 3 ≤ c := by omega
  rcases hc3 with rfl | rfl | hc3
  · rw [sumPrefix_one]; omega
  · rw [h2]; omega
  · have hge : sumPrefix g i 3 ≤ sumPrefix g i c := sumPrefix_mono g i hc3
    omega

lemma head_next_ge_four (g : ℕ → ℕ → ℕ) (hg : IsConstruction g) {i : ℕ} (_hi : 1 ≤ i)
    (h3 : ∃ r < i, ∃ c : ℕ, 0 < c ∧ sumPrefix g r c = g i 0 + 3) :
    g i 0 + 4 ≤ g (i + 1) 0 := by
  rcases h3 with ⟨r, hr, c, hc, hrc⟩
  have hgrow : g i 0 + 2 ≤ g (i + 1) 0 := head_step g hg i
  rcases head_facts g hg (i + 1) with ⟨hav0, hav1, hpos, hne1, _⟩
  have hne2 : g (i + 1) 0 ≠ g i 0 + 2 := by
    intro heq
    have hbad := hav1 r (by omega) c hc
    apply hbad
    omega
  have hne3 : g (i + 1) 0 ≠ g i 0 + 3 := by
    intro heq
    have hbad := hav0 r (by omega) c hc
    exact hbad (by omega)
  omega

lemma missed_of_exact_one (g : ℕ → ℕ → ℕ) (hg : IsConstruction g) {i : ℕ} (hi : 1 ≤ i)
    (hno2 : ∀ r < i, ∀ c : ℕ, 0 < c → sumPrefix g r c ≠ g i 0 + 2)
    (h3 : ∃ r < i, ∃ c : ℕ, 0 < c ∧ sumPrefix g r c = g i 0 + 3) :
    ∀ r c : ℕ, 0 < c → sumPrefix g r c ≠ g i 0 + 2 := by
  intro r c hc
  by_cases hri : r < i
  · exact hno2 r hri c hc
  · have hge : i ≤ r := by omega
    rcases eq_or_lt_of_le hge with rfl | hlt
    · exact (no_sum_head_plus_two_three g hg hi c hc).1
    · have hhead := head_next_ge_four g hg hi h3
      have hmono := head_mono g hg (show i + 1 ≤ r by omega)
      have hle := head_le_sumPrefix g r hc
      omega

/-- Infinitely many rows `i ≥ 1` have `a_i + 2` not covered by any earlier row. -/
def H1 : Prop :=
  ∀ g : ℕ → ℕ → ℕ, IsConstruction g → ∀ B : ℕ, ∃ i : ℕ,
    B ≤ i ∧ 1 ≤ i ∧
      (∀ r < i, ∀ c : ℕ, 0 < c → sumPrefix g r c ≠ g i 0 + 2)

/-- The greedy construction exists and, eventually, no row `i ≥ 1` misses both
head-adjacent candidates `a_i + 2` and `a_i + 3` from earlier rows. -/
def H2 : Prop :=
  ∃ g : ℕ → ℕ → ℕ, IsConstruction g ∧ ∃ N : ℕ, ∀ i : ℕ, N ≤ i → 1 ≤ i →
    ¬ ((∀ r < i, ∀ c : ℕ, 0 < c → sumPrefix g r c ≠ g i 0 + 2) ∧
       (∀ r < i, ∀ c : ℕ, 0 < c → sumPrefix g r c ≠ g i 0 + 3))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399898.main := by
  intro h1 h2
  obtain ⟨g, hg, N, hN⟩ := h2
  refine ⟨g, hg, ?_⟩
  apply Set.infinite_of_forall_exists_gt
  intro a
  set B := max (a + 1) N
  obtain ⟨i, hBi, hi1, hno2⟩ := h1 g hg B
  have haN : N ≤ i := le_trans (le_max_right _ _) hBi
  have hai : a + 1 ≤ i := le_trans (le_max_left _ _) hBi
  have hnot00 := hN i haN hi1
  have hcover3 : ∃ r < i, ∃ c : ℕ, 0 < c ∧ sumPrefix g r c = g i 0 + 3 := by
    by_contra hcon
    apply hnot00
    refine ⟨hno2, ?_⟩
    intro r hr c hc
    exact fun h => hcon ⟨r, hr, c, hc, h⟩
  refine ⟨g i 0 + 2, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · have hpos := entry_pos g hg i 0
      omega
    · intro r c hc
      exact missed_of_exact_one g hg hi1 hno2 hcover3 r c hc
  · have hlow := head_lower g hg i
    omega

end OMA.R_oeis_a399898_R2
