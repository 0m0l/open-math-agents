import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2_H3_R1
import Mathlib


/-!
An abstract verification of the transition-window identity used in the
Sendov H2 slot-counting argument.  This file deliberately contains only the
Boolean word hypotheses; it does not prove the global H2 bound.
-/

namespace SendovTransitionSlotIdentity

def flip (b : ℕ → Bool) (t : ℕ) : ℕ :=
  if b t = b (t + 1) then 0 else 1

def sampledChanges (b : ℕ → Bool) (c q : ℕ) : ℕ :=
  ∑ k ∈ Finset.range q,
    if b (c + 2 + 2 * k) = b (c + 4 + 2 * k) then 0 else 1

private lemma two_step_flip (b : ℕ → Bool)
    (hNo : ∀ t, b t ≠ b (t + 1) → b (t + 1) = b (t + 2)) (t : ℕ) :
    (if b t = b (t + 2) then 0 else 1) = flip b t + flip b (t + 1) := by
  by_cases h01 : b t = b (t + 1)
  · by_cases h12 : b (t + 1) = b (t + 2)
    · simp [flip, h01, h12]
    · have h02 : b t ≠ b (t + 2) := by
        intro h
        apply h12
        rw [← h01]
        exact h
      simp [flip, h01, h12]
  · have h12 := hNo t h01
    have h02 : b t ≠ b (t + 2) := by
      intro h
      apply h01
      rw [h12]
      exact h
    simp [flip, h12, h02]

private lemma sum_pairs (f : ℕ → ℕ) (x q : ℕ) :
    (∑ k ∈ Finset.range q, (f (x + 2 * k) + f (x + 2 * k + 1))) =
      ∑ r ∈ Finset.range (2 * q), f (x + r) := by
  induction q with
  | zero => simp
  | succ q ih =>
      have hmul : 2 * (q + 1) = 2 * q + 2 := by omega
      rw [Finset.sum_range_succ, ih, hmul,
        show 2 * q + 2 = (2 * q + 1) + 1 by omega,
        Finset.sum_range_succ,
        show 2 * q + 1 = (2 * q) + 1 by omega,
        Finset.sum_range_succ]
      have hidx : x + 2 * q + 1 = x + (2 * q + 1) := by omega
      rw [hidx]
      omega

private lemma sum_range_split_three (f : ℕ → ℕ) (x len : ℕ) :
    (∑ i ∈ Finset.range (len + 3), f (x + i)) =
      f x + f (x + 1) + f (x + 2) +
        ∑ r ∈ Finset.range len, f (x + 3 + r) := by
  induction len with
  | zero => simp [Finset.sum_range_succ]
  | succ len ih =>
      rw [show len + 1 + 3 = (len + 3) + 1 by omega,
        Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hidx : x + (len + 3) = x + 3 + len := by omega
      rw [hidx]
      omega

private lemma flip_period (M : ℕ) (b : ℕ → Bool)
    (hAnti : ∀ t, b (t + M) = !(b t)) (t : ℕ) :
    flip b (t + M) = flip b t := by
  have hidx : t + M + 1 = (t + 1) + M := by omega
  rw [flip, flip, hidx, hAnti t, hAnti (t + 1)]
  simp

private lemma sum_window_shift (f : ℕ → ℕ) (M s : ℕ) :
    (∑ i ∈ Finset.range M, f (s + 1 + i)) + f s =
      (∑ i ∈ Finset.range M, f (s + i)) + f (s + M) := by
  induction M with
  | zero => simp
  | succ M ih =>
      simp only [Finset.sum_range_succ]
      have hidx : s + 1 + M = s + M + 1 := by omega
      have hidxR : s + (M + 1) = s + M + 1 := by omega
      rw [hidx, hidxR]
      omega

private lemma sum_window_eq_base (f : ℕ → ℕ) (M s : ℕ)
    (hPeriod : ∀ t, f (t + M) = f t) :
    (∑ i ∈ Finset.range M, f (s + i)) =
      ∑ i ∈ Finset.range M, f i := by
  induction s with
  | zero => simp
  | succ s ih =>
      have hs := sum_window_shift f M s
      rw [hPeriod s] at hs
      have hshift := Nat.add_right_cancel hs
      rw [hshift, ih]

/-- A cyclic transition pattern with no adjacent transitions uses at most
half of its slots. This elementary budget is useful when the word is an
antipodal period of a `bstar` sequence. -/
theorem transition_count_le_half_period {M : ℕ} (b : ℕ → Bool)
    (hPeriod : ∀ t, flip b (t + M) = flip b t)
    (hNoAdjacent : ∀ t, flip b t + flip b (t + 1) ≤ 1) :
    2 * (∑ i ∈ Finset.range M, flip b i) ≤ M := by
  have hshift := sum_window_shift (flip b) M 0
  simp only [Nat.zero_add] at hshift
  have hshiftIndex :
      (∑ i ∈ Finset.range M, flip b (1 + i)) =
        ∑ i ∈ Finset.range M, flip b (i + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    omega
  rw [hshiftIndex] at hshift
  have hper0 : flip b M = flip b 0 := by simpa using hPeriod 0
  rw [hper0] at hshift
  have hsumshift :
      (∑ i ∈ Finset.range M, flip b (i + 1)) =
        ∑ i ∈ Finset.range M, flip b i := by omega
  have hsum :
      (∑ i ∈ Finset.range M, (flip b i + flip b (i + 1))) ≤ M := by
    calc
      (∑ i ∈ Finset.range M, (flip b i + flip b (i + 1))) ≤
          ∑ _i ∈ Finset.range M, 1 := by
            apply Finset.sum_le_sum
            intro i hi
            exact hNoAdjacent i
      _ = M := by simp
  calc
    2 * (∑ i ∈ Finset.range M, flip b i) =
        ∑ i ∈ Finset.range M, (flip b i + flip b (i + 1)) := by
      rw [Finset.sum_add_distrib, hsumshift]
      omega
    _ ≤ M := hsum

/-- The no-island rule implies that transition slots are never adjacent. -/
theorem no_adjacent_of_no_island (b : ℕ → Bool)
    (hNo : ∀ t, b t ≠ b (t + 1) → b (t + 1) = b (t + 2)) :
    ∀ t, flip b t + flip b (t + 1) ≤ 1 := by
  intro t
  by_cases hEq : b t = b (t + 1)
  · have h₀ : flip b t = 0 := by simp [flip, hEq]
    have h₁ : flip b (t + 1) ≤ 1 := by
      unfold flip
      split_ifs <;> omega
    omega
  · have hNext := hNo t hEq
    have h₀ : flip b t = 1 := by simp [flip, hEq]
    have h₁ : flip b (t + 1) = 0 := by simp [flip, hNext]
    omega

private theorem sampled_change_sum (b : ℕ → Bool)
    (hNo : ∀ t, b t ≠ b (t + 1) → b (t + 1) = b (t + 2))
    (c q : ℕ) :
    sampledChanges b c q =
      ∑ r ∈ Finset.range (2 * q), flip b (c + 2 + r) := by
  unfold sampledChanges
  calc
    (∑ k ∈ Finset.range q,
        if b (c + 2 + 2 * k) = b (c + 4 + 2 * k) then 0 else 1) =
      ∑ k ∈ Finset.range q,
        (flip b (c + 2 + 2 * k) + flip b (c + 2 + 2 * k + 1)) := by
          apply Finset.sum_congr rfl
          intro k hk
          have h := two_step_flip b hNo (c + 2 + 2 * k)
          have hidx2 : c + 2 + 2 * k + 2 = c + 4 + 2 * k := by omega
          rw [← hidx2]
          exact h
    _ = ∑ r ∈ Finset.range (2 * q), flip b (c + 2 + r) := by
          simpa only [Nat.add_assoc] using sum_pairs (flip b) (c + 2) q

/-- For an M=2n−1 antipodal word with no consecutive transitions, the
number of changes in the sampled signature at color `c`, plus the three
omitted transition slots, equals the transition count on a full M-window.
The first omitted slot is written as `c+M-1`, i.e. the cyclic predecessor
of `c`; the other two are `c` and `c+1` after using antipodality. -/
theorem sampled_transition_window_identity
    {n : ℕ} (hn : 4 ≤ n) (b : ℕ → Bool)
    (hAnti : ∀ t, b (t + (2 * n - 1)) = !(b t))
    (hNo : ∀ t, b t ≠ b (t + 1) → b (t + 1) = b (t + 2))
    (c : ℕ) :
    sampledChanges b c (n - 2) +
        flip b (c + (2 * n - 1) - 1) + flip b c + flip b (c + 1) =
      ∑ i ∈ Finset.range (2 * n - 1),
        flip b (c + (2 * n - 1) - 1 + i) := by
  let M := 2 * n - 1
  let q := n - 2
  have hq : 2 * q + 3 = M := by dsimp [q, M]; omega
  have hsample := sampled_change_sum b hNo c q
  let x := c + M - 1
  have hfull :
      (∑ i ∈ Finset.range M, flip b (x + i)) =
        flip b x + flip b (x + 1) + flip b (x + 2) +
          ∑ r ∈ Finset.range (2 * q), flip b (x + 3 + r) := by
    rw [← hq]
    exact sum_range_split_three (flip b) x (2 * q)
  have htail :
      (∑ r ∈ Finset.range (2 * q), flip b (x + 3 + r)) =
        ∑ r ∈ Finset.range (2 * q), flip b (c + 2 + r) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hp := flip_period M b hAnti (c + 2 + r)
    have hidx : x + 3 + r = c + 2 + r + M := by dsimp [x]; omega
    rw [hidx]
    exact hp
  have hfirst : flip b (x + 1) = flip b c := by
    have hidx : x + 1 = c + M := by dsimp [x]; omega
    rw [hidx]
    exact flip_period M b hAnti c
  have hsecond : flip b (x + 2) = flip b (c + 1) := by
    have hidx : x + 2 = c + 1 + M := by dsimp [x]; omega
    rw [hidx]
    exact flip_period M b hAnti (c + 1)
  rw [htail, hfirst, hsecond, ← hsample] at hfull
  change sampledChanges b c q + flip b x + flip b c + flip b (c + 1) =
    ∑ i ∈ Finset.range M, flip b (x + i)
  rw [hfull]
  omega

/-- The transition window in `sampled_transition_window_identity` is one
full antipodal period, so its count is independent of the starting color. -/
theorem sampled_transition_period_identity
    {n : ℕ} (hn : 4 ≤ n) (b : ℕ → Bool)
    (hAnti : ∀ t, b (t + (2 * n - 1)) = !(b t))
    (hNo : ∀ t, b t ≠ b (t + 1) → b (t + 1) = b (t + 2))
    (c : ℕ) :
    sampledChanges b c (n - 2) +
        flip b (c + (2 * n - 1) - 1) + flip b c + flip b (c + 1) =
      ∑ i ∈ Finset.range (2 * n - 1), flip b i := by
  let M := 2 * n - 1
  let x := c + M - 1
  have hwindow := sampled_transition_window_identity hn b hAnti hNo c
  have hperiod : ∀ t, flip b (t + M) = flip b t := by
    intro t
    exact flip_period M b hAnti t
  have hsum := sum_window_eq_base (flip b) M x hperiod
  simpa [M, x] using hwindow.trans hsum


end SendovTransitionSlotIdentity


namespace SendovN6Cyclic101

def qAt (q : Fin 11 → Bool) (t : ℕ) : Bool :=
  q ⟨t % 11, Nat.mod_lt _ (by decide)⟩

def qCount (q : Fin 11 → Bool) : ℕ :=
  ∑ c : Fin 11, if q c then 1 else 0

def qAdjacentCount (q : Fin 11 → Bool) : ℕ :=
  (Finset.univ.filter fun c : Fin 11 =>
    q c = true ∧ qAt q (c.val + 1) = true).card

def q101Count (q : Fin 11 → Bool) : ℕ :=
  (Finset.univ.filter fun c : Fin 11 =>
    qAt q (c.val + 10) = true ∧
    qAt q (c.val + 11) = false ∧
    qAt q (c.val + 12) = true).card

/-- On an 11-cycle, five nonadjacent marked positions have exactly four
cyclic `101` windows. -/
theorem five_nonadjacent_has_four_101_windows :
    ∀ q : Fin 11 → Bool, qCount q = 5 → qAdjacentCount q = 0 → q101Count q = 4 := by
  decide +kernel


end SendovN6Cyclic101


/-!
Lossless reduction of Sendov's conjecture (`Erdos504.erdos_504.variants.sendov.R1.H1`)
to discrete Triangle Betweenness with No-Zigzag and Wrap-Around `(TB)+(NZ)+(WA)`:
- `H1`: 2D Euclidean angle bound `< (1 - 1 / n) * pi` produces a `(TB)+(NZ)+(WA)` labeling
  on `Fin S.card` with `M = 2 * n - 1` steps.
- `H2`: Pure discrete bound `N <= 2 ^ (n - 1) + 2 ^ (n - 3)` for `n >= 4`.
- Proved directly in this file:
  1. `tb_bound_n3`: exact base case `n = 3` (`N <= 5` for `M = 5`).
  2. `tb_six_eighths_bound`: general `B^*` Half-Flip Theorem (`N <= 6 * 2 ^ (n - 3)` for `n >= 3`).
  3. `main : H1 -> H2 -> OMA.R_Erdos504_erdos_504_variants_sendov_R1.H1`.

-- Credit: @dynamicwebpaige
-/

namespace SendovH3Local.Parent

def H1 : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ (S : Finset ℂ),
    (∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y →
      EuclideanGeometry.angle x z y < (1 - 1 / (n : ℝ)) * Real.pi) →
    ∃ a : Fin S.card → Fin S.card → Fin (2 * n - 1),
      (∀ i j k : Fin S.card, i < j → j < k →
        (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) ∧
      (∀ i j k : Fin S.card, i < j → j < k →
        (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) ∧
      (∀ j k₁ k₂ : Fin S.card, j < k₁ → j < k₂ →
        ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2)) ∧
      (∀ i₁ i₂ j : Fin S.card, i₁ < j → i₂ < j →
        ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))

def H2 : Prop :=
  ∀ {n N : ℕ}, 4 ≤ n → ∀ (a : Fin N → Fin N → Fin (2 * n - 1)),
    (∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
    (∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
    (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2)) →
    (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2)) →
    N ≤ 2 ^ (n - 1) + 2 ^ (n - 3)

section Helpers

private def inPair (M x t : ℕ) : Bool :=
  decide (t ≡ x [MOD 2 * M] ∨ t ≡ x + 1 [MOD 2 * M])

private lemma inPair_iff (M x t : ℕ) :
    inPair M x t = true ↔ t ≡ x [MOD 2 * M] ∨ t ≡ x + 1 [MOD 2 * M] := by
  simp [inPair]

private lemma inPair_add_period (M x t : ℕ) : inPair M x (t + 2 * M) = inPair M x t := by
  simp only [inPair]
  have h : t + 2 * M ≡ t [MOD 2 * M] := by simp [Nat.ModEq]
  exact decide_eq_decide.mpr ⟨fun ht => ht.imp h.symm.trans h.symm.trans,
    fun ht => ht.imp h.trans h.trans⟩

private lemma inPair_mod (M x t₁ t₂ : ℕ) (h : t₁ % (2 * M) = t₂ % (2 * M)) :
    inPair M x t₁ = inPair M x t₂ := by
  simp only [inPair]
  apply decide_eq_decide.mpr
  simp only [Nat.ModEq, h]

private lemma inPair_shift (M x t : ℕ) : inPair M (x + M) (t + M) = inPair M x t := by
  simp only [inPair]
  refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · exact Or.inl (Nat.ModEq.add_right_cancel' M h)
    · rw [show x + M + 1 = x + 1 + M by omega] at h
      exact Or.inr (Nat.ModEq.add_right_cancel' M h)
  · rcases h with h | h
    · exact Or.inl (h.add_right M)
    · rw [show x + M + 1 = x + 1 + M by omega]
      exact Or.inr (h.add_right M)

private lemma inPair_shift_left (M x t : ℕ) : inPair M (x + M) t = inPair M x (t + M) := by
  rw [← inPair_add_period M (x + M) t, show t + 2 * M = t + M + M by omega, inPair_shift]

private lemma inPair_self (M x : ℕ) : inPair M x x = true ∧ inPair M x (x + 1) = true :=
  ⟨(inPair_iff M x x).mpr (Or.inl rfl), (inPair_iff M x (x + 1)).mpr (Or.inr rfl)⟩

private lemma inPair_step (M x s : ℕ) (hs : 1 ≤ s) (hin : inPair M x s = true) :
    inPair M x (s - 1) = true ∨ inPair M x (s + 1) = true := by
  simp only [inPair_iff] at hin ⊢
  rcases hin with h | h
  · right; right; exact h.add_right 1
  · left; left
    have h' : s - 1 + 1 ≡ x + 1 [MOD 2 * M] := by simpa [Nat.sub_add_cancel hs] using h
    exact Nat.ModEq.add_right_cancel' 1 h'

private lemma inPair_disjoint_same (M x y t : ℕ) (hx : x < M) (hy : y < M)
    (h1 : inPair M x t = true) (h2 : inPair M y t = true) :
    x = y ∨ x + 1 = y ∨ y + 1 = x := by
  rw [inPair_iff] at h1 h2
  have hm1 : x % (2 * M) = x := Nat.mod_eq_of_lt (by omega)
  have hm2 : (x + 1) % (2 * M) = x + 1 := Nat.mod_eq_of_lt (by omega)
  have hn1 : y % (2 * M) = y := Nat.mod_eq_of_lt (by omega)
  have hn2 : (y + 1) % (2 * M) = y + 1 := Nat.mod_eq_of_lt (by omega)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    have := h1.symm.trans h2 <;> simp only [Nat.ModEq, hm1, hm2, hn1, hn2] at this <;> omega

private lemma inPair_disjoint_opp (M x y t : ℕ) (hx : x < M) (hy : y < M)
    (h1 : inPair M x t = true) (h2 : inPair M (y + M) t = true) :
    (x = 0 ∧ y = M - 1) ∨ (x = M - 1 ∧ y = 0) := by
  rw [inPair_iff] at h1 h2
  have hm1 : x % (2 * M) = x := Nat.mod_eq_of_lt (by omega)
  have hm2 : (x + 1) % (2 * M) = x + 1 := Nat.mod_eq_of_lt (by omega)
  have hn1 : (y + M) % (2 * M) = y + M := Nat.mod_eq_of_lt (by omega)
  have hn2 : (y + M + 1) % (2 * M) = if y + 1 = M then 0 else y + M + 1 := by
    by_cases hy1 : y + 1 = M
    · rw [if_pos hy1, show y + M + 1 = 2 * M by omega, Nat.mod_self]
    · rw [if_neg hy1, Nat.mod_eq_of_lt (by omega)]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    (have := h1.symm.trans h2
     simp only [Nat.ModEq, hm1, hm2, hn1, hn2] at this
     try split_ifs at this) <;>
    omega

open Classical in
private noncomputable def forced (M N : ℕ) (a : Fin N → Fin N → Fin M) (j : Fin N) (t : ℕ) :
    Option Bool :=
  if ∃ i : Fin N, i < j ∧ inPair M (a i j).val t = true then some false
  else if ∃ k : Fin N, j < k ∧ inPair M (a j k).val t = true then some true
  else if ∃ i : Fin N, i < j ∧ inPair M ((a i j).val + M) t = true then some true
  else if ∃ k : Fin N, j < k ∧ inPair M ((a j k).val + M) t = true then some false
  else none

private lemma forced_period (M N : ℕ) (a : Fin N → Fin N → Fin M) (j : Fin N) (t : ℕ) :
    forced M N a j (t + 2 * M) = forced M N a j t := by
  simp [forced, inPair_add_period]

private lemma no_p1_p2 {M N : ℕ} {a : Fin N → Fin N → Fin M}
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    {j : Fin N} {t : ℕ}
    (h1 : ∃ i : Fin N, i < j ∧ inPair M (a i j).val t = true)
    (h2 : ∃ k : Fin N, j < k ∧ inPair M (a j k).val t = true) : False := by
  rcases h1 with ⟨i, hij, hi⟩
  rcases h2 with ⟨k, hjk, hk⟩
  have hd := inPair_disjoint_same M (a i j).val (a j k).val t (a i j).isLt (a j k).isLt hi hk
  have hn := hNZ i j k hij hjk
  omega

private lemma no_p1_p3 {M N : ℕ} {a : Fin N → Fin N → Fin M}
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    {j : Fin N} {t : ℕ}
    (h1 : ∃ i : Fin N, i < j ∧ inPair M (a i j).val t = true)
    (h3 : ∃ i : Fin N, i < j ∧ inPair M ((a i j).val + M) t = true) : False := by
  rcases h1 with ⟨i1, hi1, h1'⟩
  rcases h3 with ⟨i2, hi2, h3'⟩
  rcases inPair_disjoint_opp M (a i1 j).val (a i2 j).val t (a i1 j).isLt (a i2 j).isLt h1' h3' with
    ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hWAL i1 i2 j hi1 hi2 ⟨ha, hb⟩
  · exact hWAL i2 i1 j hi2 hi1 ⟨hb, ha⟩

private lemma no_p2_p4 {M N : ℕ} {a : Fin N → Fin N → Fin M}
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    {j : Fin N} {t : ℕ}
    (h2 : ∃ k : Fin N, j < k ∧ inPair M (a j k).val t = true)
    (h4 : ∃ k : Fin N, j < k ∧ inPair M ((a j k).val + M) t = true) : False := by
  rcases h2 with ⟨k1, hk1, h2'⟩
  rcases h4 with ⟨k2, hk2, h4'⟩
  rcases inPair_disjoint_opp M (a j k1).val (a j k2).val t (a j k1).isLt (a j k2).isLt h2' h4' with
    ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hWAR j k1 k2 hk1 hk2 ⟨ha, hb⟩
  · exact hWAR j k2 k1 hk2 hk1 ⟨hb, ha⟩

private lemma forced_false_iff (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (j : Fin N) (t : ℕ) :
    forced M N a j t = some false ↔
      (∃ i : Fin N, i < j ∧ inPair M (a i j).val t = true) ∨
      (∃ k : Fin N, j < k ∧ inPair M ((a j k).val + M) t = true) := by
  classical
  unfold forced
  split_ifs with h1 h2 h3 h4
  · simp [h1]
  · simp only [Option.some.injEq, Bool.true_eq_false, false_iff, not_or]
    exact ⟨fun hc => no_p1_p2 hNZ hc h2, fun hc => no_p2_p4 hWAR h2 hc⟩
  · simp only [Option.some.injEq, Bool.true_eq_false, false_iff, not_or]
    refine ⟨fun hc => absurd hc h1, ?_⟩
    rintro ⟨k, hjk, hk⟩
    rcases h3 with ⟨i, hij, hi⟩
    rw [inPair_shift_left] at hi hk
    exact no_p1_p2 hNZ ⟨i, hij, hi⟩ ⟨k, hjk, hk⟩
  · simp [h4]
  · simp [h1, h4]

private lemma forced_true_iff (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (j : Fin N) (t : ℕ) :
    forced M N a j t = some true ↔
      (∃ k : Fin N, j < k ∧ inPair M (a j k).val t = true) ∨
      (∃ i : Fin N, i < j ∧ inPair M ((a i j).val + M) t = true) := by
  classical
  unfold forced
  split_ifs with h1 h2 h3 h4
  · simp only [Option.some.injEq, Bool.false_eq_true, false_iff, not_or]
    exact ⟨fun hc => no_p1_p2 hNZ h1 hc, fun hc => no_p1_p3 hWAL h1 hc⟩
  · simp [h2]
  · simp [h3]
  · simp [h2, h3]
  · simp [h2, h3]

private lemma forced_antipodal (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (j : Fin N) (t : ℕ) :
    forced M N a j (t + M) = (forced M N a j t).map not := by
  cases h : forced M N a j t with
  | none =>
    by_contra hne
    cases h' : forced M N a j (t + M) with
    | none => simp [h'] at hne
    | some b =>
      cases b
      · rw [forced_false_iff M N a hNZ hWAR] at h'
        have ht : forced M N a j t = some true := by
          rw [forced_true_iff M N a hNZ hWAL]
          rcases h' with ⟨i, hij, hi⟩ | ⟨k, hjk, hk⟩
          · right; exact ⟨i, hij, by rwa [inPair_shift_left]⟩
          · left; exact ⟨k, hjk, by rwa [← inPair_shift]⟩
        simp [h] at ht
      · rw [forced_true_iff M N a hNZ hWAL] at h'
        have ht : forced M N a j t = some false := by
          rw [forced_false_iff M N a hNZ hWAR]
          rcases h' with ⟨k, hjk, hk⟩ | ⟨i, hij, hi⟩
          · right; exact ⟨k, hjk, by rwa [inPair_shift_left]⟩
          · left; exact ⟨i, hij, by rwa [← inPair_shift]⟩
        simp [h] at ht
  | some b =>
    cases b
    · rw [forced_false_iff M N a hNZ hWAR] at h
      simp only [Option.map_some, Bool.not_false]
      rw [forced_true_iff M N a hNZ hWAL]
      rcases h with ⟨i, hij, hi⟩ | ⟨k, hjk, hk⟩
      · right; exact ⟨i, hij, by rwa [inPair_shift]⟩
      · left; exact ⟨k, hjk, by rwa [← inPair_shift_left]⟩
    · rw [forced_true_iff M N a hNZ hWAL] at h
      simp only [Option.map_some, Bool.not_true]
      rw [forced_false_iff M N a hNZ hWAR]
      rcases h with ⟨k, hjk, hk⟩ | ⟨i, hij, hi⟩
      · right; exact ⟨k, hjk, by rwa [inPair_shift]⟩
      · left; exact ⟨i, hij, by rwa [← inPair_shift_left]⟩

private lemma forced_pair (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (j : Fin N) (s : ℕ) (hs : 1 ≤ s) (b : Bool) (h : forced M N a j s = some b) :
    forced M N a j (s - 1) = some b ∨ forced M N a j (s + 1) = some b := by
  cases b
  · simp only [forced_false_iff M N a hNZ hWAR] at h ⊢
    rcases h with ⟨i, hij, hi⟩ | ⟨k, hjk, hk⟩
    · rcases inPair_step M (a i j).val s hs hi with hpre | hsuc
      · left; left; exact ⟨i, hij, hpre⟩
      · right; left; exact ⟨i, hij, hsuc⟩
    · rcases inPair_step M ((a j k).val + M) s hs hk with hpre | hsuc
      · left; right; exact ⟨k, hjk, hpre⟩
      · right; right; exact ⟨k, hjk, hsuc⟩
  · simp only [forced_true_iff M N a hNZ hWAL] at h ⊢
    rcases h with ⟨k, hjk, hk⟩ | ⟨i, hij, hi⟩
    · rcases inPair_step M (a j k).val s hs hk with hpre | hsuc
      · left; left; exact ⟨k, hjk, hpre⟩
      · right; left; exact ⟨k, hjk, hsuc⟩
    · rcases inPair_step M ((a i j).val + M) s hs hi with hpre | hsuc
      · left; right; exact ⟨i, hij, hpre⟩
      · right; right; exact ⟨i, hij, hsuc⟩

private def walk (f : ℕ → Option Bool) : ℕ → ℕ → Option Bool
  | _, 0 => none
  | s, k + 1 => match f s with
    | some b => some b
    | none => walk f (s - 1) k

private lemma walk_mono (f : ℕ → Option Bool) (k s : ℕ) (b : Bool)
    (h : walk f s k = some b) : walk f s (k + 1) = some b := by
  induction k generalizing s with
  | zero => simp [walk] at h
  | succ k ih =>
    unfold walk at h ⊢
    cases hs : f s with
    | some b' => simp [hs] at h ⊢; exact h
    | none => simp [hs] at h ⊢; exact ih (s - 1) h

private lemma walk_eq_pred (f : ℕ → Option Bool) (k s : ℕ) (hk : 0 < k) (b : Bool)
    (hnone : f s = none) (hw : walk f s k = some b) : walk f (s - 1) k = some b := by
  cases k with
  | zero => omega
  | succ k' =>
    unfold walk at hw
    rw [hnone] at hw
    exact walk_mono f k' (s - 1) b hw

private lemma walk_period (f : ℕ → Option Bool) (P : ℕ)
    (hf : ∀ x, f (x + P) = f x) (k s : ℕ) (hs : k ≤ s) :
    walk f (s + P) k = walk f s k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    unfold walk
    rw [hf s]
    cases hs' : f s with
    | some b => rfl
    | none =>
      have hsub : s + P - 1 = (s - 1) + P := by omega
      rw [hsub]
      exact ih (s - 1) (by omega)

private lemma walk_antipodal (f : ℕ → Option Bool) (M : ℕ)
    (hf : ∀ x, f (x + M) = (f x).map not) (k s : ℕ) (hs : k ≤ s) :
    walk f (s + M) k = (walk f s k).map not := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    unfold walk
    rw [hf s]
    cases hs' : f s with
    | some b => rfl
    | none =>
      have hsub : s + M - 1 = (s - 1) + M := by omega
      rw [hsub]
      exact ih (s - 1) (by omega)

private lemma walk_of_self (f : ℕ → Option Bool) (k s : ℕ) (hk : 0 < k) (b : Bool)
    (h : f s = some b) : walk f s k = some b := by
  cases k with
  | zero => omega
  | succ k' => simp [walk, h]

private noncomputable def bstar (M N : ℕ) (a : Fin N → Fin N → Fin M) (j : Fin N) (t : ℕ) : Bool :=
  match walk (forced M N a j) (t + 2 * M) (2 * M) with
  | some b => b
  | none => decide (t % (2 * M) < M)

private lemma bstar_period (M N : ℕ) (a : Fin N → Fin N → Fin M) (j : Fin N) (t : ℕ) :
    bstar M N a j (t + 2 * M) = bstar M N a j t := by
  unfold bstar
  rw [show t + 2 * M + 2 * M = (t + 2 * M) + 2 * M by omega]
  rw [walk_period (forced M N a j) (2 * M) (forced_period M N a j) (2 * M) (t + 2 * M) (by omega)]
  simp

private lemma bstar_antipodal (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 0 < M) (j : Fin N) (t : ℕ) :
    bstar M N a j (t + M) = !(bstar M N a j t) := by
  unfold bstar
  rw [show t + M + 2 * M = (t + 2 * M) + M by omega]
  rw [walk_antipodal (forced M N a j) M (forced_antipodal M N a hNZ hWAR hWAL j) (2 * M) (t + 2 * M) (by omega)]
  cases hw : walk (forced M N a j) (t + 2 * M) (2 * M) with
  | some b => rfl
  | none =>
    simp only [Option.map_none]
    have hlt := Nat.mod_lt t (by omega : 0 < 2 * M)
    have hm : (t + M) % (2 * M) = if t % (2 * M) < M then t % (2 * M) + M else t % (2 * M) - M := by
      rw [Nat.add_mod]
      have hMmod : M % (2 * M) = M := Nat.mod_eq_of_lt (by omega)
      rw [hMmod]
      split_ifs with hc
      · exact Nat.mod_eq_of_lt (by omega)
      · have h1 : t % (2 * M) + M = (t % (2 * M) - M) + 2 * M := by omega
        rw [h1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    rw [hm]
    by_cases h1 : t % (2 * M) < M
    · simp [h1, show ¬ (t % (2 * M) + M < M) by omega]
    · simp [h1, show t % (2 * M) - M < M by omega]

private lemma bstar_of_forced (M N : ℕ) (a : Fin N → Fin N → Fin M) (hM : 0 < M)
    (j : Fin N) (t : ℕ) (b : Bool) (hf : forced M N a j t = some b) :
    bstar M N a j t = b := by
  unfold bstar
  have hf2 : forced M N a j (t + 2 * M) = some b := by rw [forced_period]; exact hf
  rw [walk_of_self (forced M N a j) (2 * M) (t + 2 * M) (by omega) b hf2]

private lemma bstar_left (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 0 < M) {i j : Fin N} (hij : i < j) :
    bstar M N a i (a i j).val = true ∧ bstar M N a i ((a i j).val + 1) = true := by
  have hs := inPair_self M (a i j).val
  constructor
  · apply bstar_of_forced M N a hM
    rw [forced_true_iff M N a hNZ hWAL]
    exact Or.inl ⟨j, hij, hs.1⟩
  · apply bstar_of_forced M N a hM
    rw [forced_true_iff M N a hNZ hWAL]
    exact Or.inl ⟨j, hij, hs.2⟩

private lemma bstar_right (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hM : 0 < M) {i j : Fin N} (hij : i < j) :
    bstar M N a j (a i j).val = false ∧ bstar M N a j ((a i j).val + 1) = false := by
  have hs := inPair_self M (a i j).val
  constructor
  · apply bstar_of_forced M N a hM
    rw [forced_false_iff M N a hNZ hWAR]
    exact Or.inl ⟨i, hij, hs.1⟩
  · apply bstar_of_forced M N a hM
    rw [forced_false_iff M N a hNZ hWAR]
    exact Or.inl ⟨i, hij, hs.2⟩

/-- Three consecutive edges from the two extreme-label sampled matchings cannot
form an alternating path.  In the `0, M-1, 0` case, the middle signature
compares the antipode of bit `1`; in the `M-1, 0, M-1` case, the middle
signature compares bit `M-1` directly. -/
private theorem sampled_matchings_no_alternating_three {n N : ℕ}
    (hn : 4 ≤ n) (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    {v₀ v₁ v₂ v₃ : Fin N} (h₀₁ : v₀ < v₁) (h₁₂ : v₁ < v₂) (h₂₃ : v₂ < v₃)
    (hpath :
      (((a v₀ v₁).val = 0 ∧ (a v₁ v₂).val = 2 * n - 2 ∧
        (a v₂ v₃).val = 0 ∧
        bstar (2 * n - 1) N a v₁ (2 * n) =
          bstar (2 * n - 1) N a v₂ (2 * n)) ∨
       ((a v₀ v₁).val = 2 * n - 2 ∧ (a v₁ v₂).val = 0 ∧
        (a v₂ v₃).val = 2 * n - 2 ∧
        bstar (2 * n - 1) N a v₁ (2 * n - 2) =
          bstar (2 * n - 1) N a v₂ (2 * n - 2)))) : False := by
  let M := 2 * n - 1
  have hM : 0 < M := by dsimp [M]; omega
  have hMsub : M - 1 = 2 * n - 2 := by dsimp [M]; omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
    intro j k₁ k₂ hj₁ hj₂ h
    apply hWAR j k₁ k₂ hj₁ hj₂
    exact ⟨h.1, by rw [hMsub] at h; exact h.2⟩
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
    intro i₁ i₂ j hi₁ hi₂ h
    apply hWAL i₁ i₂ j hi₁ hi₂
    exact ⟨h.1, by rw [hMsub] at h; exact h.2⟩
  rcases hpath with hpath | hpath
  · rcases hpath with ⟨h₀₁val, _h₁₂val, h₂₃val, hsample⟩
    have h₁bit : bstar M N a v₁ 1 = false := by
      have h := (bstar_right M N a hNZ hWAR' hM h₀₁).2
      rw [h₀₁val] at h
      simpa using h
    have h₂bit : bstar M N a v₂ 1 = true := by
      have h := (bstar_left M N a hNZ hWAL' hM h₂₃).2
      rw [h₂₃val] at h
      simpa using h
    have hanti₁ := bstar_antipodal M N a hNZ hWAR' hWAL' hM v₁ 1
    have hanti₂ := bstar_antipodal M N a hNZ hWAR' hWAL' hM v₂ 1
    have hidx : 1 + M = 2 * n := by dsimp [M]; omega
    rw [hidx] at hanti₁ hanti₂
    rw [hanti₁, hanti₂, h₁bit, h₂bit] at hsample
    simp at hsample
  · rcases hpath with ⟨_h₀₁val, _h₁₂val, h₂₃val, hsample⟩
    have h₁bit : bstar M N a v₁ (M - 1) = false := by
      have h := (bstar_right M N a hNZ hWAR' hM h₀₁).1
      have hval : (a v₀ v₁).val = M - 1 := by
        dsimp [M]
        exact _h₀₁val
      rw [hval] at h
      exact h
    have h₂bit : bstar M N a v₂ (M - 1) = true := by
      have h := (bstar_left M N a hNZ hWAL' hM h₂₃).1
      rw [h₂₃val] at h
      exact h
    rw [← hMsub] at hsample
    rw [h₁bit, h₂bit] at hsample
    simp at hsample


/-- At bit position zero, two vertices in the same `bstar` fiber cannot be
joined by an edge labeled either endpoint of the cyclic alphabet.  Label `0`
separates them at position zero directly; label `M - 1` separates them at
position `M`, hence at zero by antipodality. -/
private lemma bstar_same_at_zero_label_bounds (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 2 ≤ M) {i j : Fin N} (hij : i < j)
    (hsame : bstar M N a i 0 = bstar M N a j 0) :
    (a i j).val ≠ 0 ∧ (a i j).val ≠ M - 1 := by
  constructor
  · intro hzero
    have hi := (bstar_left M N a hNZ hWAL (by omega) hij).1
    have hj := (bstar_right M N a hNZ hWAR (by omega) hij).1
    rw [hzero] at hi hj
    rw [hi, hj] at hsame
    cases hsame
  · intro hlast
    have hMpos : 0 < M := by omega
    have hplus : (a i j).val + 1 = M := by omega
    have hi := (bstar_left M N a hNZ hWAL (by omega) hij).2
    have hj := (bstar_right M N a hNZ hWAR (by omega) hij).2
    rw [hplus] at hi hj
    have hianti := bstar_antipodal M N a hNZ hWAR hWAL hMpos i 0
    have hjanti := bstar_antipodal M N a hNZ hWAR hWAL hMpos j 0
    simp only [Nat.zero_add] at hianti hjanti
    have hsameM : bstar M N a i M = bstar M N a j M := by
      rw [hianti, hjanti, hsame]
    rw [hi, hj] at hsameM
    cases hsameM


private lemma bstar_no_island (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 2 ≤ M) (j : Fin N) (t : ℕ)
    (hflip : bstar M N a j t ≠ bstar M N a j (t + 1)) :
    bstar M N a j (t + 1) = bstar M N a j (t + 2) := by
  have h1 : bstar M N a j (t + 1) = bstar M N a j (t + 1) := rfl
  -- Check walk at (t + 1 + 2*M)
  unfold bstar at hflip ⊢
  cases hw : walk (forced M N a j) (t + 1 + 2 * M) (2 * M) with
  | none =>
    -- If walk is none at t+1+2M, could it be some at t+2M?
    -- Actually walk=none at s means forced(s)=none, forced(s-1)=none, ..., forced(s-2M+1)=none => forced is identically none!
    have hnone_all : ∀ d < 2 * M, forced M N a j (t + 1 + 2 * M - d) = none := by
      intro d hd
      by_contra hne
      cases hfd : forced M N a j (t + 1 + 2 * M - d) with
      | none => exact hne hfd
      | some b =>
        have hstep : ∀ m ≤ d, ∃ bm, walk (forced M N a j) (t + 1 + 2 * M - (d - m)) (m + 1) = some bm := by
          intro m hm
          induction m with
          | zero =>
            simp only [Nat.sub_zero]
            exact ⟨b, by simp [walk, hfd]⟩
          | succ m ih =>
            rcases ih (by omega) with ⟨bm, hbm⟩
            have hlt : t + 1 + 2 * M - (d - m) = (t + 1 + 2 * M - (d - (m + 1))) - 1 := by omega
            cases hfcur : forced M N a j (t + 1 + 2 * M - (d - (m + 1))) with
            | some b' => exact ⟨b', by simp [walk, hfcur]⟩
            | none =>
              refine ⟨bm, ?_⟩
              unfold walk
              rw [hfcur, ← hlt]
              exact hbm
        rcases hstep d (le_refl d) with ⟨bm, hbm⟩
        simp only [Nat.sub_self, Nat.sub_zero] at hbm
        have hle : d + 1 ≤ 2 * M := by omega
        have hreach : ∀ k, d + 1 ≤ k → walk (forced M N a j) (t + 1 + 2 * M) k = some bm := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ihk =>
            by_cases heq : d + 1 = k + 1
            · have hkd : k = d := by omega
              subst hkd
              exact hbm
            · exact walk_mono _ k _ bm (ihk (by omega))
        rw [hreach (2 * M) hle] at hw
        simp at hw
    -- Since forced is 2M-periodic and none on 2M consecutive integers, forced is none everywhere!
    have hnone_t : walk (forced M N a j) (t + 2 * M) (2 * M) = none := by
      by_contra hne
      cases hwt : walk (forced M N a j) (t + 2 * M) (2 * M) with
      | none => exact hne hwt
      | some b =>
        have hex : ∃ d < 2 * M, (forced M N a j (t + 2 * M - d)).isSome := by
          have : ∀ k s, (walk (forced M N a j) s k).isSome → ∃ d < k, (forced M N a j (s - d)).isSome := by
            intro k
            induction k with
            | zero => intro s hs; simp [walk] at hs
            | succ k ih =>
              intro s hs
              unfold walk at hs
              cases hfs : forced M N a j s with
              | some b' => exact ⟨0, by omega, by simp [hfs]⟩
              | none =>
                rw [hfs] at hs
                rcases ih (s - 1) hs with ⟨d, hd, hfd⟩
                exact ⟨d + 1, by omega, by rwa [show s - (d + 1) = s - 1 - d by omega]⟩
          exact this (2 * M) (t + 2 * M) (by simp [hwt])
        rcases hex with ⟨d, hd, hfd⟩
        cases hval : forced M N a j (t + 2 * M - d) with
        | none => simp [hval] at hfd
        | some b' =>
          have h0 := hnone_all (d + 1)
          by_cases hd1 : d + 1 < 2 * M
          · have heq : t + 1 + 2 * M - (d + 1) = t + 2 * M - d := by omega
            rw [heq, hval] at h0
            specialize h0 hd1
            simp at h0
          · have hdM : d = 2 * M - 1 := by omega
            have hper : forced M N a j (t + 1 + 2 * M - 0) = forced M N a j (t + 2 * M - d) := by
              rw [hdM, show t + 1 + 2 * M - 0 = (t + 2 * M - (2 * M - 1)) + 2 * M by omega, forced_period]
            have h00 := hnone_all 0 (by omega)
            rw [hper, hval] at h00
            simp at h00
    have hnone_t2 : walk (forced M N a j) (t + 2 + 2 * M) (2 * M) = none := by
      by_contra hne
      cases hwt2 : walk (forced M N a j) (t + 2 + 2 * M) (2 * M) with
      | none => exact hne hwt2
      | some b =>
        have hf_all_none : ∀ s, forced M N a j s = none := by
          intro s
          have hmod : s % (2 * M) < 2 * M := Nat.mod_lt s (by omega)
          have hrange : ∃ d < 2 * M, (t + 1 + 2 * M - d) % (2 * M) = s % (2 * M) := by
            let r1 := (t + 1) % (2 * M)
            let r2 := s % (2 * M)
            have hr1_lt : r1 < 2 * M := Nat.mod_lt (t + 1) (by omega)
            have hr2_lt : r2 < 2 * M := Nat.mod_lt s (by omega)
            have hr1_le : r1 ≤ t + 1 := Nat.mod_le (t + 1) (2 * M)
            have hdiv : t + 1 = (t + 1) / (2 * M) * (2 * M) + r1 := by
              rw [mul_comm]
              exact (Nat.div_add_mod (t + 1) (2 * M)).symm
            by_cases hle : r2 ≤ r1
            · refine ⟨r1 - r2, by omega, ?_⟩
              have hmul_eq : ((t + 1) / (2 * M) + 1) * (2 * M) = (t + 1) / (2 * M) * (2 * M) + 2 * M := by ring
              have hfull : t + 1 + 2 * M - (r1 - r2) = ((t + 1) / (2 * M) + 1) * (2 * M) + r2 := by
                rw [hmul_eq]; omega
              rw [hfull, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmod]
            · refine ⟨2 * M + r1 - r2, by omega, ?_⟩
              have hfull : t + 1 + 2 * M - (2 * M + r1 - r2) = ((t + 1) / (2 * M)) * (2 * M) + r2 := by omega
              rw [hfull, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmod]
          rcases hrange with ⟨d, hd, hmod_eq⟩
          have hmod_fn : ∀ x y, x % (2 * M) = y % (2 * M) → forced M N a j x = forced M N a j y := by
            intro x y hxy
            unfold forced
            simp only [inPair_mod M _ x y hxy]
          rw [← hmod_fn _ _ hmod_eq]
          exact hnone_all d hd
        have : ∀ k s, walk (forced M N a j) s k = none := by
          intro k
          induction k with
          | zero => intro s; rfl
          | succ k ih => intro s; simp [walk, hf_all_none s, ih]
        rw [this] at hwt2
        simp at hwt2
    rw [hw, hnone_t] at hflip
    rw [hnone_t2]
    set r := t % (2 * M)
    have hr_lt : r < 2 * M := Nat.mod_lt t (by omega)
    have hmod1 : (t + 1) % (2 * M) = (r + 1) % (2 * M) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * M)]
    have hmod2 : (t + 2) % (2 * M) = (r + 2) % (2 * M) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < 2 * M)]
    dsimp only at hflip ⊢
    simp only [ne_eq, decide_eq_decide] at hflip ⊢
    rw [hmod1] at hflip ⊢
    rw [hmod2]
    rcases lt_trichotomy (r + 1) M with hlt | heq | hgt
    · have hm1 : (r + 1) % (2 * M) = r + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm1] at hflip
      exact absurd (iff_of_true (by omega) (by omega)) hflip
    · have hm1 : (r + 1) % (2 * M) = M := by rw [heq, Nat.mod_eq_of_lt (by omega)]
      have hm2 : (r + 2) % (2 * M) = M + 1 := by
        rw [show r + 2 = M + 1 by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hm1, hm2]
      exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · by_cases htop : r + 1 = 2 * M
      · have hm1 : (r + 1) % (2 * M) = 0 := by rw [htop, Nat.mod_self]
        have hm2 : (r + 2) % (2 * M) = 1 := by
          rw [show r + 2 = 1 + 2 * M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm1, hm2]
        exact ⟨fun _ => by omega, fun _ => by omega⟩
      · have hm1 : (r + 1) % (2 * M) = r + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm1] at hflip
        exact absurd (iff_of_false (by omega) (by omega)) hflip
  | some b =>
    have hft1 : forced M N a j (t + 1 + 2 * M) = some b := by
      by_contra hne
      cases hfc : forced M N a j (t + 1 + 2 * M) with
      | some b' =>
        have hws : walk (forced M N a j) (t + 1 + 2 * M) (2 * M) = some b' :=
          walk_of_self _ (2 * M) _ (by omega) b' hfc
        rw [hws] at hw
        injection hw with hbb
        rw [hbb] at hfc
        exact hne hfc
      | none =>
        have hpred := walk_eq_pred (forced M N a j) (2 * M) (t + 1 + 2 * M) (by omega) b hfc hw
        rw [show t + 1 + 2 * M - 1 = t + 2 * M by omega] at hpred
        rw [hpred, hw] at hflip
        exact hflip rfl
    have hpair := forced_pair M N a hNZ hWAR hWAL j (t + 1 + 2 * M) (by omega) b hft1
    rcases hpair with hpre | hsuc
    · rw [show t + 1 + 2 * M - 1 = t + 2 * M by omega] at hpre
      have hwt := walk_of_self (forced M N a j) (2 * M) (t + 2 * M) (by omega) b hpre
      rw [hwt, hw] at hflip
      exact False.elim (hflip rfl)
    · rw [show t + 1 + 2 * M + 1 = t + 2 + 2 * M by omega] at hsuc
      have hwt2 := walk_of_self (forced M N a j) (2 * M) (t + 2 + 2 * M) (by omega) b hsuc
      rw [hwt2]

private lemma card_le_two_pow_of_sep (M N d off : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 0 < M) (S : Finset (Fin N))
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i < j →
      ∃ k : Fin d, off + 2 * k.val = (a i j).val ∨ off + 2 * k.val = (a i j).val + 1) :
    S.card ≤ 2 ^ d := by
  let f : Fin N → (Fin d → Bool) := fun j k => bstar M N a j (off + 2 * k.val)
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases hsep x hx y hy hlt with ⟨k, hk | hk⟩
      · have h1 := (bstar_left M N a hNZ hWAL hM hlt).1
        have h2 := (bstar_right M N a hNZ hWAR hM hlt).1
        have hk' := congr_fun hxy k
        simp only [f, hk] at hk'
        rw [h1, h2] at hk'
        simp at hk'
      · have h1 := (bstar_left M N a hNZ hWAL hM hlt).2
        have h2 := (bstar_right M N a hNZ hWAR hM hlt).2
        have hk' := congr_fun hxy k
        simp only [f, hk] at hk'
        rw [h1, h2] at hk'
        simp at hk'
    · rcases hsep y hy x hx hgt with ⟨k, hk | hk⟩
      · have h1 := (bstar_left M N a hNZ hWAL hM hgt).1
        have h2 := (bstar_right M N a hNZ hWAR hM hgt).1
        have hk' := congr_fun hxy k
        simp only [f, hk] at hk'
        rw [h1, h2] at hk'
        simp at hk'
      · have h1 := (bstar_left M N a hNZ hWAL hM hgt).2
        have h2 := (bstar_right M N a hNZ hWAR hM hgt).2
        have hk' := congr_fun hxy k
        simp only [f, hk] at hk'
        rw [h1, h2] at hk'
        simp at hk'
  have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  simpa using hle

/-! ### Radial-sector capacity

Fix an apex and one outgoing label.  NZ excludes the three neighboring
chord labels; WAL removes the wraparound extreme at the two boundary sectors.
The remaining chord labels form a path with `2*n-4` edges.  Its alternating
vertex cover gives `n-2` sampled `bstar` coordinates, so a radial sector has
at most `2^(n-2)` vertices. -/

private lemma radial_sample_offset {n : ℕ} (hn : 4 ≤ n) (c r : ℕ)
    (hr : r ≤ 2 * n - 5) :
    ∃ k : Fin (n - 2),
      c + 3 + 2 * k.val = c + 2 + r ∨
      c + 3 + 2 * k.val = c + 3 + r := by
  have hdiv : r % 2 + 2 * (r / 2) = r := by
    have h := Nat.mod_add_div r 2
    omega
  have hrem : r % 2 ≤ 1 := by omega
  have hrlt : r < 2 * (n - 2) := by omega
  let k : Fin (n - 2) := ⟨r / 2, by omega⟩
  have hmod : r % 2 = 0 ∨ r % 2 = 1 := by omega
  rcases hmod with hzero | hone
  · refine ⟨k, Or.inr ?_⟩
    dsimp [k]
    omega
  · refine ⟨k, Or.inl ?_⟩
    dsimp [k]
    omega

private lemma radial_sample_cover {n : ℕ} (hn : 4 ≤ n)
    (c e : Fin (2 * n - 1))
    (hsep : (c.val : ℕ) + 2 ≤ e.val ∨ e.val + 2 ≤ c.val)
    (hnot_hi : ¬ (c.val = 0 ∧ e.val = 2 * n - 2))
    (hnot_lo : ¬ (e.val = 0 ∧ c.val = 2 * n - 2)) :
    ∃ k : Fin (n - 2),
      c.val + 3 + 2 * k.val = e.val ∨
      c.val + 3 + 2 * k.val = e.val + 1 ∨
      c.val + 3 + 2 * k.val = e.val + (2 * n - 1) ∨
      c.val + 3 + 2 * k.val = e.val + (2 * n - 1) + 1 := by
  by_cases hhi : c.val + 2 ≤ e.val
  · let r := e.val - (c.val + 2)
    have hr : r ≤ 2 * n - 5 := by
      dsimp [r]
      by_contra hbad
      have hcontra : c.val = 0 ∧ e.val = 2 * n - 2 := by
        have he := e.isLt
        omega
      exact hnot_hi hcontra
    have hbase : c.val + 2 + r = e.val := by
      dsimp [r]
      omega
    rcases radial_sample_offset hn c.val r hr with ⟨k, hk | hk⟩
    · refine ⟨k, Or.inl ?_⟩
      omega
    · refine ⟨k, Or.inr (Or.inl ?_)⟩
      omega
  · have hlo : e.val + 2 ≤ c.val := by
      rcases hsep with h | h <;> omega
    have hbase_le : c.val + 2 ≤ e.val + (2 * n - 1) := by
      by_contra hbad
      have hcontra : e.val = 0 ∧ c.val = 2 * n - 2 := by
        have hc := c.isLt
        omega
      exact hnot_lo hcontra
    let r := e.val + (2 * n - 1) - (c.val + 2)
    have hr : r ≤ 2 * n - 5 := by
      dsimp [r]
      omega
    have hbase : c.val + 2 + r = e.val + (2 * n - 1) := by
      dsimp [r]
      omega
    rcases radial_sample_offset hn c.val r hr with ⟨k, hk | hk⟩
    · refine ⟨k, Or.inr (Or.inr (Or.inl ?_))⟩
      omega
    · refine ⟨k, Or.inr (Or.inr (Or.inr ?_))⟩
      omega

/-- Every fixed outgoing-label sector from a vertex has size at most
`2^(n-2)`.  Only NZ and the incoming wrap-around exclusion WAL are needed. -/
theorem radial_sector_card_bound {n N : ℕ} (hn : 4 ≤ n)
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (v : Fin N) (c : Fin (2 * n - 1)) (S : Finset (Fin N))
    (hsector : ∀ j ∈ S, v < j ∧ a v j = c) :
    S.card ≤ 2 ^ (n - 2) := by
  let M := 2 * n - 1
  have hM : 0 < M := by dsimp [M]; omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
    intro j k₁ k₂ hj₁ hj₂
    rw [show M - 1 = 2 * n - 2 by dsimp [M]; omega]
    exact hWAR j k₁ k₂ hj₁ hj₂
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
    intro i₁ i₂ j hi₁ hi₂
    rw [show M - 1 = 2 * n - 2 by dsimp [M]; omega]
    exact hWAL i₁ i₂ j hi₁ hi₂
  let f : Fin N → (Fin (n - 2) → Bool) := fun j k =>
    bstar M N a j (c.val + 3 + 2 * k.val)
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hxylt | hyx
    · obtain ⟨hvx, hcx⟩ := hsector x hx
      obtain ⟨hvy, hcy⟩ := hsector y hy
      have hcxv : (a v x).val = c.val := congrArg Fin.val hcx
      have hcyv : (a v y).val = c.val := congrArg Fin.val hcy
      have hsep : c.val + 2 ≤ (a x y).val ∨ (a x y).val + 2 ≤ c.val := by
        have h := hNZ v x y hvx hxylt
        simpa [hcxv] using h
      have hnot_hi : ¬ (c.val = 0 ∧ (a x y).val = 2 * n - 2) := by
        intro hh
        apply hWAL v x y hvy hxylt
        exact ⟨by simpa [hcyv] using hh.1, hh.2⟩
      have hnot_lo : ¬ ((a x y).val = 0 ∧ c.val = 2 * n - 2) := by
        intro hh
        apply hWAL x v y hxylt hvy
        exact ⟨hh.1, by simpa [hcyv] using hh.2⟩
      obtain ⟨k, hk | hk | hk | hk⟩ := radial_sample_cover hn c (a x y)
        hsep hnot_hi hnot_lo
      all_goals
        have hbits := congr_fun hxy k
        change bstar M N a x (c.val + 3 + 2 * k.val) =
          bstar M N a y (c.val + 3 + 2 * k.val) at hbits
        have hL := bstar_left M N a hNZ hWAL' hM hxylt
        have hR := bstar_right M N a hNZ hWAR' hM hxylt
        first
        | rw [hk, hL.1, hR.1] at hbits
        | rw [hk, hL.2, hR.2] at hbits
        | have hAx := bstar_antipodal M N a hNZ hWAR' hWAL' hM x (a x y).val
          have hAy := bstar_antipodal M N a hNZ hWAR' hWAL' hM y (a x y).val
          rw [hk, hAx, hAy, hL.1, hR.1] at hbits
        | have hAx := bstar_antipodal M N a hNZ hWAR' hWAL' hM x ((a x y).val + 1)
          have hAy := bstar_antipodal M N a hNZ hWAR' hWAL' hM y ((a x y).val + 1)
          rw [hk, show (a x y).val + M + 1 = ((a x y).val + 1) + M by omega,
            hAx, hAy, hL.2, hR.2] at hbits
        cases hbits
    · obtain ⟨hvx, hcx⟩ := hsector x hx
      obtain ⟨hvy, hcy⟩ := hsector y hy
      have hcxv : (a v x).val = c.val := congrArg Fin.val hcx
      have hcyv : (a v y).val = c.val := congrArg Fin.val hcy
      have hsep : c.val + 2 ≤ (a y x).val ∨ (a y x).val + 2 ≤ c.val := by
        have h := hNZ v y x hvy hyx
        simpa [hcyv] using h
      have hnot_hi : ¬ (c.val = 0 ∧ (a y x).val = 2 * n - 2) := by
        intro hh
        apply hWAL v y x hvx hyx
        exact ⟨by simpa [hcxv] using hh.1, hh.2⟩
      have hnot_lo : ¬ ((a y x).val = 0 ∧ c.val = 2 * n - 2) := by
        intro hh
        apply hWAL y v x hyx hvx
        exact ⟨hh.1, by simpa [hcxv] using hh.2⟩
      obtain ⟨k, hk | hk | hk | hk⟩ := radial_sample_cover hn c (a y x)
        hsep hnot_hi hnot_lo
      all_goals
        have hbits := congr_fun hxy k
        change bstar M N a x (c.val + 3 + 2 * k.val) =
          bstar M N a y (c.val + 3 + 2 * k.val) at hbits
        have hL := bstar_left M N a hNZ hWAL' hM hyx
        have hR := bstar_right M N a hNZ hWAR' hM hyx
        first
        | rw [hk, hL.1, hR.1] at hbits
        | rw [hk, hL.2, hR.2] at hbits
        | have hAx := bstar_antipodal M N a hNZ hWAR' hWAL' hM y (a y x).val
          have hAy := bstar_antipodal M N a hNZ hWAR' hWAL' hM x (a y x).val
          rw [hk, hAx, hAy, hL.1, hR.1] at hbits
        | have hAx := bstar_antipodal M N a hNZ hWAR' hWAL' hM y ((a y x).val + 1)
          have hAy := bstar_antipodal M N a hNZ hWAR' hWAL' hM x ((a y x).val + 1)
          rw [hk, show (a y x).val + M + 1 = ((a y x).val + 1) + M by omega,
            hAx, hAy, hL.2, hR.2] at hbits
        cases hbits
  have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  simpa [f] using hle

/-- A boundary edge with an extreme label forces the claimed vertex bound. -/
theorem boundary_edge_bound {n N : ℕ} (hn : 4 ≤ n) (hN : 2 ≤ N)
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (hedge : (a (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) : ℕ) = 0 ∨
      (a (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) : ℕ) = 2 * n - 2) :
    N ≤ 2 + 2 ^ (n - 1) := by
  let M := 2 * n - 1
  let p : Fin N := ⟨0, by omega⟩
  let q : Fin N := ⟨N - 1, by omega⟩
  have hpq : p < q := by
    change 0 < N - 1
    omega
  have hM0 : 0 < M := by dsimp [M]; omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
    intro j k₁ k₂ hj₁ hj₂
    rw [show M - 1 = 2 * n - 2 by dsimp [M]; omega]
    exact hWAR j k₁ k₂ hj₁ hj₂
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
    intro i₁ i₂ j hi₁ hi₂
    rw [show M - 1 = 2 * n - 2 by dsimp [M]; omega]
    exact hWAL i₁ i₂ j hi₁ hi₂
  have hedge' : (a p q : ℕ) = 0 ∨ (a p q : ℕ) = M - 1 := by
    rcases hedge with h0 | hmax
    · left
      simpa [p, q] using h0
    · right
      have hm : M - 1 = 2 * n - 2 := by dsimp [M]; omega
      rw [hm]
      simpa [p, q] using hmax
  let I : Finset (Fin N) := Finset.univ.filter (fun v => p < v ∧ v < q)
  let L : Finset (Fin N) := I.filter (fun v => (a p v : ℕ) = (a p q : ℕ))
  let R : Finset (Fin N) := I.filter (fun v => (a v q : ℕ) = (a p q : ℕ))
  have getL : ∀ v, v ∈ L → p < v ∧ v < q ∧ (a p v : ℕ) = (a p q : ℕ) := by
    intro v hv
    have hv' : v ∈ I ∧ (a p v : ℕ) = (a p q : ℕ) := by
      simpa only [L, Finset.mem_filter] using hv
    have hvI : p < v ∧ v < q := by
      simpa only [I, Finset.mem_filter, Finset.mem_univ, true_and] using hv'.1
    exact ⟨hvI.1, hvI.2, hv'.2⟩
  have getR : ∀ v, v ∈ R → p < v ∧ v < q ∧ (a v q : ℕ) = (a p q : ℕ) := by
    intro v hv
    have hv' : v ∈ I ∧ (a v q : ℕ) = (a p q : ℕ) := by
      simpa only [R, Finset.mem_filter] using hv
    have hvI : p < v ∧ v < q := by
      simpa only [I, Finset.mem_filter, Finset.mem_univ, true_and] using hv'.1
    exact ⟨hvI.1, hvI.2, hv'.2⟩
  have hside : ∀ v, p < v → v < q → v ∈ I → v ∈ L ∨ v ∈ R := by
    intro v hpv hvq hvI
    have ht := hTB p v q hpv hvq
    have htval : (a p v : ℕ) ≤ (a p q : ℕ) ∧ (a p q : ℕ) ≤ (a v q : ℕ) ∨
        (a v q : ℕ) ≤ (a p q : ℕ) ∧ (a p q : ℕ) ≤ (a p v : ℕ) := by
      rcases ht with h | h
      · exact Or.inl ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
      · exact Or.inr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    rcases htval with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rcases hedge' with he0 | heM
      · have hlabel : (a p v : ℕ) = (a p q : ℕ) := by omega
        left
        simpa only [L, Finset.mem_filter] using And.intro hvI hlabel
      · have hlabel : (a v q : ℕ) = (a p q : ℕ) := by
          have hlt : (a v q : ℕ) < M := (a v q).isLt
          omega
        right
        simpa only [R, Finset.mem_filter] using And.intro hvI hlabel
    · rcases hedge' with he0 | heM
      · have hlabel : (a v q : ℕ) = (a p q : ℕ) := by omega
        right
        simpa only [R, Finset.mem_filter] using And.intro hvI hlabel
      · have hlabel : (a p v : ℕ) = (a p q : ℕ) := by
          have hlt : (a p v : ℕ) < M := (a p v).isLt
          omega
        left
        simpa only [L, Finset.mem_filter] using And.intro hvI hlabel
  have hcover : (Finset.univ : Finset (Fin N)) ⊆ insert p (insert q (L ∪ R)) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_union]
    by_cases hvp : v = p
    · exact Or.inl hvp
    · by_cases hvq : v = q
      · exact Or.inr (Or.inl hvq)
      · have hpv : p < v := by
          change 0 < v.val
          have hv0 : v.val ≠ 0 := by
            intro hz
            apply hvp
            apply Fin.ext
            simp [p, hz]
          omega
        have hvq' : v < q := by
          change v.val < N - 1
          have hvlast : v.val ≠ N - 1 := by
            intro hz
            apply hvq
            apply Fin.ext
            simp [q, hz]
          omega
        have hvI : v ∈ I := by
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hpv, hvq'⟩
        rcases hside v hpv hvq' hvI with hL | hR
        · exact Or.inr (Or.inr (Or.inl hL))
        · exact Or.inr (Or.inr (Or.inr hR))
  have hdisjoint : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro v hvL hvR
    rcases getL v hvL with ⟨hpv, hvq, hL⟩
    rcases getR v hvR with ⟨_, _, hR⟩
    rcases hNZ p v q hpv hvq with h | h
    · rcases hedge' with he0 | heM <;> omega
    · rcases hedge' with he0 | heM <;> omega
  have hLpair : ∀ i, i ∈ L → ∀ j, j ∈ L → i < j →
      ((a p q : ℕ) = 0 ∧ 2 ≤ (a i j : ℕ) ∧ (a i j : ℕ) ≤ M - 2) ∨
      ((a p q : ℕ) = M - 1 ∧ 1 ≤ (a i j : ℕ) ∧ (a i j : ℕ) ≤ M - 3) := by
    intro i hi j hj hij
    rcases getL i hi with ⟨hpi, _, hei⟩
    rcases getL j hj with ⟨hpj, _, hej⟩
    have hnz := hNZ p i j hpi hij
    rcases hedge' with he0 | heM
    · have hlow : 2 ≤ (a i j : ℕ) := by omega
      have hhigh : (a i j : ℕ) ≤ M - 2 := by
        by_contra hbad
        have heq : (a i j : ℕ) = M - 1 := by omega
        exact hWAL' p i j hpj hij ⟨by omega, heq⟩
      exact Or.inl ⟨he0, hlow, hhigh⟩
    · have hhigh : (a i j : ℕ) ≤ M - 3 := by
        have hlt : (a i j : ℕ) < M := (a i j).isLt
        omega
      have hlow : 1 ≤ (a i j : ℕ) := by
        by_contra hbad
        have heq : (a i j : ℕ) = 0 := by omega
        exact hWAL' i p j hij hpj ⟨heq, by omega⟩
      exact Or.inr ⟨heM, hlow, hhigh⟩
  have hRpair : ∀ i, i ∈ R → ∀ j, j ∈ R → i < j →
      ((a p q : ℕ) = 0 ∧ 2 ≤ (a i j : ℕ) ∧ (a i j : ℕ) ≤ M - 2) ∨
      ((a p q : ℕ) = M - 1 ∧ 1 ≤ (a i j : ℕ) ∧ (a i j : ℕ) ≤ M - 3) := by
    intro i hi j hj hij
    rcases getR i hi with ⟨_, hiq, hei⟩
    rcases getR j hj with ⟨_, hjq, hej⟩
    have hnz := hNZ i j q hij hjq
    rcases hedge' with he0 | heM
    · have hlow : 2 ≤ (a i j : ℕ) := by omega
      have hhigh : (a i j : ℕ) ≤ M - 2 := by
        by_contra hbad
        have heq : (a i j : ℕ) = M - 1 := by omega
        exact hWAR' i q j hiq hij ⟨by omega, heq⟩
      exact Or.inl ⟨he0, hlow, hhigh⟩
    · have hhigh : (a i j : ℕ) ≤ M - 3 := by
        have hlt : (a i j : ℕ) < M := (a i j).isLt
        omega
      have hlow : 1 ≤ (a i j : ℕ) := by
        by_contra hbad
        have heq : (a i j : ℕ) = 0 := by omega
        exact hWAR' i j q hij hiq ⟨heq, by omega⟩
      exact Or.inr ⟨heM, hlow, hhigh⟩
  have hM0' : 0 < M := by dsimp [M]; omega
  have hLcard : L.card ≤ 2 ^ (n - 2) := by
    rcases hedge' with he0 | heM
    · apply card_le_two_pow_of_sep M N (n - 2) 3 a hNZ hWAR' hWAL' hM0' L
      intro i hi j hj hij
      rcases hLpair i hi j hj hij with ⟨_, hlo, hhi⟩ | ⟨heq, _, _⟩
      · refine ⟨⟨((a i j : ℕ) - 2) / 2, by omega⟩, ?_⟩
        dsimp
        omega
      · omega
    · apply card_le_two_pow_of_sep M N (n - 2) 2 a hNZ hWAR' hWAL' hM0' L
      intro i hi j hj hij
      rcases hLpair i hi j hj hij with ⟨heq, _, _⟩ | ⟨_, hlo, hhi⟩
      · omega
      · refine ⟨⟨((a i j : ℕ) - 1) / 2, by omega⟩, ?_⟩
        dsimp
        omega
  have hRcard : R.card ≤ 2 ^ (n - 2) := by
    rcases hedge' with he0 | heM
    · apply card_le_two_pow_of_sep M N (n - 2) 3 a hNZ hWAR' hWAL' hM0' R
      intro i hi j hj hij
      rcases hRpair i hi j hj hij with ⟨_, hlo, hhi⟩ | ⟨heq, _, _⟩
      · refine ⟨⟨((a i j : ℕ) - 2) / 2, by omega⟩, ?_⟩
        dsimp
        omega
      · omega
    · apply card_le_two_pow_of_sep M N (n - 2) 2 a hNZ hWAR' hWAL' hM0' R
      intro i hi j hj hij
      rcases hRpair i hi j hj hij with ⟨heq, _, _⟩ | ⟨_, hlo, hhi⟩
      · omega
      · refine ⟨⟨((a i j : ℕ) - 1) / 2, by omega⟩, ?_⟩
        dsimp
        omega
  have hcard : N ≤ (insert p (insert q (L ∪ R))).card := by
    have hh := Finset.card_le_card hcover
    simpa using hh
  have hcard' : N ≤ 2 + L.card + R.card := by
    have hq : (insert q (L ∪ R)).card ≤ (L ∪ R).card + 1 := Finset.card_insert_le q (L ∪ R)
    have hp : (insert p (insert q (L ∪ R))).card ≤ (insert q (L ∪ R)).card + 1 :=
      Finset.card_insert_le p (insert q (L ∪ R))
    have hu : (L ∪ R).card ≤ L.card + R.card := Finset.card_union_le L R
    omega
  have hpow : 2 ^ (n - 2) + 2 ^ (n - 2) = 2 ^ (n - 1) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
    omega
  omega

/-- The extreme-edge case therefore gives the target H2 inequality. -/
theorem H2_boundary_branch {n N : ℕ} (hn : 4 ≤ n) (hN : 2 ≤ N)
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (hedge : (a (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) : ℕ) = 0 ∨
      (a (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) : ℕ) = 2 * n - 2) :
    N ≤ 2 ^ (n - 1) + 2 ^ (n - 3) := by
  have hb := boundary_edge_bound hn hN a hTB hNZ hWAR hWAL hedge
  have hpow : 2 ≤ 2 ^ (n - 3) := by
    rw [show n - 3 = (n - 4) + 1 by omega, pow_succ']
    have hp : 0 < 2 ^ (n - 4) := by positivity
    omega
  omega

/-- In a counterexample to H2, the endpoint label is strictly interior. -/
theorem H2_counterexample_endpoint_interior {n N : ℕ} (hn : 4 ≤ n) (hN : 2 ≤ N)
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (hlarge : 2 ^ (n - 1) + 2 ^ (n - 3) < N) :
    1 ≤ (a (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) : ℕ) ∧
      (a (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) : ℕ) ≤ 2 * n - 3 := by
  let p : Fin N := ⟨0, by omega⟩
  let q : Fin N := ⟨N - 1, by omega⟩
  have hnot : ¬((a p q : ℕ) = 0 ∨ (a p q : ℕ) = 2 * n - 2) := by
    intro hext
    have hb := H2_boundary_branch hn hN a hTB hNZ hWAR hWAL hext
    omega
  have hlt : (a p q : ℕ) < 2 * n - 1 := (a p q).isLt
  have hne0 : (a p q : ℕ) ≠ 0 := by
    intro h0
    exact hnot (Or.inl h0)
  have hneM : (a p q : ℕ) ≠ 2 * n - 2 := by
    intro hM
    exact hnot (Or.inr hM)
  change 1 ≤ (a p q : ℕ) ∧ (a p q : ℕ) ≤ 2 * n - 3
  constructor <;> omega

/-- The edge label 1 or 2 imposes these endpoint B* signature restrictions. -/
theorem endpoint_signature_constraints_n4 {N : ℕ} (hN : 2 ≤ N)
    (a : Fin N → Fin N → Fin 7)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 6))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 6)) :
    (((a (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) : ℕ) = 1) →
      (bstar 7 N a (⟨0, by omega⟩ : Fin N) 1 = true ∧
       bstar 7 N a (⟨N - 1, by omega⟩ : Fin N) 1 = false)) ∧
    (((a (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) : ℕ) = 2) →
      (¬(bstar 7 N a (⟨0, by omega⟩ : Fin N) 0 = true ∧
         bstar 7 N a (⟨0, by omega⟩ : Fin N) 1 = false) ∧
       ¬(bstar 7 N a (⟨N - 1, by omega⟩ : Fin N) 0 = false ∧
         bstar 7 N a (⟨N - 1, by omega⟩ : Fin N) 1 = true))) := by
  let p : Fin N := ⟨0, by omega⟩
  let q : Fin N := ⟨N - 1, by omega⟩
  have hpq : p < q := by change 0 < N - 1; omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 7 - 1) := by
    simpa using hWAR
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 7 - 1) := by
    simpa using hWAL
  have hL := bstar_left 7 N a hNZ hWAL' (by norm_num) hpq
  have hR := bstar_right 7 N a hNZ hWAR' (by norm_num) hpq
  have hno (j : Fin N) (t : ℕ) (hflip : bstar 7 N a j t ≠ bstar 7 N a j (t + 1)) :
      bstar 7 N a j (t + 1) = bstar 7 N a j (t + 2) :=
    bstar_no_island 7 N a hNZ hWAR' hWAL' (by norm_num) j t hflip
  constructor
  · intro h1
    constructor
    · simpa [p, q, h1] using hL.1
    · simpa [p, q, h1] using hR.1
  · intro h2
    have hp2 : bstar 7 N a p 2 = true := by simpa [p, q, h2] using hL.1
    have hq2 : bstar 7 N a q 2 = false := by simpa [p, q, h2] using hR.1
    constructor
    · intro hFm
      have hf : bstar 7 N a p 0 ≠ bstar 7 N a p 1 := by
        rw [hFm.1, hFm.2]
        decide
      have h := hno p 0 hf
      have hbad : false = true := by
        calc
          false = bstar 7 N a p 1 := hFm.2.symm
          _ = bstar 7 N a p 2 := h
          _ = true := hp2
      cases hbad
    · intro hFp
      have hf : bstar 7 N a q 0 ≠ bstar 7 N a q 1 := by
        rw [hFp.1, hFp.2]
        decide
      have h := hno q 0 hf
      have hbad : true = false := by
        calc
          true = bstar 7 N a q 1 := hFp.2.symm
          _ = bstar 7 N a q 2 := h
          _ = false := hq2
      cases hbad

/-- TB and NZ orient the two endpoint labels around the endpoint-edge label. -/
theorem endpoint_triangle_orientation {n N : ℕ}
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (p v q : Fin N) (hpv : p < v) (hvq : v < q)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) :
    (((a p v : ℕ) ≤ (a p q : ℕ) ∧ (a p q : ℕ) ≤ (a v q : ℕ) ∧
        (a p v : ℕ) + 2 ≤ (a v q : ℕ)) ∨
      ((a v q : ℕ) ≤ (a p q : ℕ) ∧ (a p q : ℕ) ≤ (a p v : ℕ) ∧
        (a v q : ℕ) + 2 ≤ (a p v : ℕ))) := by
  have ht := hTB p v q hpv hvq
  have hnz := hNZ p v q hpv hvq
  have htval : (a p v : ℕ) ≤ (a p q : ℕ) ∧ (a p q : ℕ) ≤ (a v q : ℕ) ∨
      (a v q : ℕ) ≤ (a p q : ℕ) ∧ (a p q : ℕ) ≤ (a p v : ℕ) := by
    rcases ht with h | h
    · exact Or.inl ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    · exact Or.inr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  rcases htval with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rcases hnz with hgap | hgap
    · exact Or.inl ⟨h₁, h₂, hgap⟩
    · omega
  · rcases hnz with hgap | hgap
    · omega
    · exact Or.inr ⟨h₁, h₂, hgap⟩

/-- At endpoint label 1, every interior vertex has exactly one small endpoint label. -/
theorem endpoint_one_vertex_split {N M : ℕ} (a : Fin N → Fin N → Fin M)
    (p v q : Fin N) (hpv : p < v) (hvq : v < q)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hedge : (a p q : ℕ) = 1) :
    (((a p v : ℕ) ≤ 1 ∧ 2 ≤ (a v q : ℕ)) ∨
      ((a v q : ℕ) ≤ 1 ∧ 2 ≤ (a p v : ℕ))) := by
  have ht := hTB p v q hpv hvq
  have htval : (a p v : ℕ) ≤ (a p q : ℕ) ∧ (a p q : ℕ) ≤ (a v q : ℕ) ∨
      (a v q : ℕ) ≤ (a p q : ℕ) ∧ (a p q : ℕ) ≤ (a p v : ℕ) := by
    rcases ht with h | h
    · exact Or.inl ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    · exact Or.inr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  rcases htval with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rcases hNZ p v q hpv hvq with hgap | hgap
    · exact Or.inl ⟨by omega, by omega⟩
    · omega
  · rcases hNZ p v q hpv hvq with hgap | hgap
    · omega
    · exact Or.inr ⟨by omega, by omega⟩

/-- The labels from the first endpoint are nondecreasing inside the low-left part. -/
theorem endpoint_one_left_labels_mono {N M : ℕ} (a : Fin N → Fin N → Fin M)
    (p i j : Fin N) (hpi : p < i) (hij : i < j)
    (hTB : ∀ x y z : Fin N, x < y → y < z →
      (a x y ≤ a x z ∧ a x z ≤ a y z) ∨ (a y z ≤ a x z ∧ a x z ≤ a x y))
    (hNZ : ∀ x y z : Fin N, x < y → y < z →
      (a x y : ℕ) + 2 ≤ a y z ∨ (a y z : ℕ) + 2 ≤ a x y)
    (hpiSmall : (a p i : ℕ) ≤ 1) (hpjSmall : (a p j : ℕ) ≤ 1) :
    (a p i : ℕ) ≤ (a p j : ℕ) := by
  have hgap : (a p i : ℕ) + 2 ≤ (a i j : ℕ) := by
    rcases hNZ p i j hpi hij with h | h
    · exact h
    · omega
  rcases hTB p i j hpi hij with h | h
  · exact_mod_cast h.1
  · have hrev : (a i j : ℕ) ≤ (a p j : ℕ) := by exact_mod_cast h.1
    omega

/-- The labels to the last endpoint are nonincreasing inside the low-right part. -/
theorem endpoint_one_right_labels_antitone {N M : ℕ} (a : Fin N → Fin N → Fin M)
    (i j q : Fin N) (hij : i < j) (hjq : j < q)
    (hTB : ∀ x y z : Fin N, x < y → y < z →
      (a x y ≤ a x z ∧ a x z ≤ a y z) ∨ (a y z ≤ a x z ∧ a x z ≤ a x y))
    (hNZ : ∀ x y z : Fin N, x < y → y < z →
      (a x y : ℕ) + 2 ≤ a y z ∨ (a y z : ℕ) + 2 ≤ a x y)
    (hiqSmall : (a i q : ℕ) ≤ 1) (hjqSmall : (a j q : ℕ) ≤ 1) :
    (a j q : ℕ) ≤ (a i q : ℕ) := by
  have hgap : (a j q : ℕ) + 2 ≤ (a i j : ℕ) := by
    rcases hNZ i j q hij hjq with h | h
    · omega
    · exact h
  rcases hTB i j q hij hjq with h | h
  · have hdown : (a i j : ℕ) ≤ (a j q : ℕ) := by
      exact_mod_cast le_trans h.1 h.2
    rcases hNZ i j q hij hjq with hgap' | hgap'
    · have hgap'' : (a i j : ℕ) + 2 ≤ (a j q : ℕ) := by exact_mod_cast hgap'
      omega
    · have hgap'' : (a j q : ℕ) + 2 ≤ (a i j : ℕ) := by exact_mod_cast hgap'
      omega
  · exact_mod_cast h.1

/-- A low-left vertex before a low-right vertex has a high edge; the reverse order has a low edge. -/
theorem endpoint_one_cross_label {N M : ℕ} (a : Fin N → Fin N → Fin M)
    (p i j q : Fin N) (hpi : p < i) (hpj : p < j) (hiq : i < q) (hjq : j < q)
    (hTB : ∀ x y z : Fin N, x < y → y < z →
      (a x y ≤ a x z ∧ a x z ≤ a y z) ∨ (a y z ≤ a x z ∧ a x z ≤ a x y))
    (hNZ : ∀ x y z : Fin N, x < y → y < z →
      (a x y : ℕ) + 2 ≤ a y z ∨ (a y z : ℕ) + 2 ≤ a x y)
    (hedge : (a p q : ℕ) = 1)
    (hiSmall : (a p i : ℕ) ≤ 1) (hjSmall : (a j q : ℕ) ≤ 1) :
    (i < j → 2 ≤ (a i j : ℕ)) ∧ (j < i → (a j i : ℕ) ≤ 1) := by
  have hsplitI := endpoint_one_vertex_split a p i q hpi hiq hTB hNZ hedge
  have hsplitJ := endpoint_one_vertex_split a p j q hpj hjq hTB hNZ hedge
  have hiHigh : 2 ≤ (a i q : ℕ) := by
    rcases hsplitI with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
  have hjHigh : 2 ≤ (a p j : ℕ) := by
    rcases hsplitJ with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
  constructor
  · intro hij
    have hmono := hTB p i j hpi hij
    have hmono' :
        ((a p i : ℕ) ≤ (a p j : ℕ) ∧ (a p j : ℕ) ≤ (a i j : ℕ)) ∨
        ((a i j : ℕ) ≤ (a p j : ℕ) ∧ (a p j : ℕ) ≤ (a p i : ℕ)) := by
      rcases hmono with h | h
      · exact Or.inl ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
      · exact Or.inr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    rcases hmono' with ⟨_, h⟩ | ⟨h, _⟩
    · omega
    · omega
  · intro hji
    have hmono := hTB p j i hpj hji
    have hmono' :
        ((a p j : ℕ) ≤ (a p i : ℕ) ∧ (a p i : ℕ) ≤ (a j i : ℕ)) ∨
        ((a j i : ℕ) ≤ (a p i : ℕ) ∧ (a p i : ℕ) ≤ (a p j : ℕ)) := by
      rcases hmono with h | h
      · exact Or.inl ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
      · exact Or.inr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    rcases hmono' with ⟨h, _⟩ | ⟨_, h⟩
    · omega
    · omega

end Helpers

private def word14_one (u t : Fin 14) : Bool :=
  decide ((t.val + 14 - u.val) % 14 < 7)

private def word14_three (u t : Fin 14) : Bool :=
  let r := (t.val + 14 - u.val) % 14
  decide (r = 3 ∨ r = 4 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 12 ∨ r = 13)

private def word14_bad (u v : Fin 14) : Prop :=
  ((u.val + 14 - v.val) % 14 = 1 ∨ (u.val + 14 - v.val) % 14 = 4 ∨
   (u.val + 14 - v.val) % 14 = 5 ∨ (u.val + 14 - v.val) % 14 = 9 ∨
   (u.val + 14 - v.val) % 14 = 10 ∨ (u.val + 14 - v.val) % 14 = 13)

private lemma word14_bad_symm : ∀ u v : Fin 14, word14_bad u v → word14_bad v u := by
  unfold word14_bad
  decide

private def extend14 (b : Fin 7 → Bool) (t : Fin 14) : Bool :=
  if h : t.val < 7 then b ⟨t.val, h⟩ else !(b ⟨t.val - 7, by omega⟩)

private lemma bool14_classify :
    ∀ b : Fin 7 → Bool,
      (∀ t : Fin 14, extend14 b t ≠ extend14 b ⟨(t.val + 1) % 14, by omega⟩ →
        extend14 b ⟨(t.val + 1) % 14, by omega⟩ =
          extend14 b ⟨(t.val + 2) % 14, by omega⟩) →
      (∃ u : Fin 14, ∀ t : Fin 14, extend14 b t = word14_one u t) ∨
      (∃ u : Fin 14, ∀ t : Fin 14, extend14 b t = word14_three u t) := by
  set_option maxRecDepth 10000 in decide

private lemma pair14_one_gap :
    ∀ u v : Fin 14, ∀ r : Fin 7,
      word14_one u ⟨r.val, by omega⟩ = true →
      word14_one u ⟨r.val + 1, by omega⟩ = true →
      word14_one v ⟨r.val, by omega⟩ = false →
      word14_one v ⟨r.val + 1, by omega⟩ = false →
      u.val / 2 ≠ v.val / 2 := by
  decide

private lemma pair14_three_forbidden :
    ∀ u v : Fin 14, ∀ r : Fin 7,
      word14_bad u v →
      ¬(word14_three u ⟨r.val, by omega⟩ = true ∧
        word14_three u ⟨r.val + 1, by omega⟩ = true ∧
        word14_three v ⟨r.val, by omega⟩ = false ∧
        word14_three v ⟨r.val + 1, by omega⟩ = false) := by
  unfold word14_bad
  decide

private def word14_offset (t : Fin 4) : Fin 14 :=
  match t.val with
  | 0 => 0
  | 1 => 4
  | 2 => 5
  | _ => 9

private def word14_center (u : Fin 14) (t : Fin 4) : Fin 14 :=
  ⟨(u.val + 14 - (word14_offset t).val) % 14, Nat.mod_lt _ (by omega)⟩

private lemma word14_center_eq_bad :
    ∀ u v : Fin 14, ∀ t s : Fin 4,
      word14_center u t = word14_center v s →
      u = v ∨
        ((u.val + 14 - v.val) % 14 = 1 ∨ (u.val + 14 - v.val) % 14 = 4 ∨
         (u.val + 14 - v.val) % 14 = 5 ∨ (u.val + 14 - v.val) % 14 = 9 ∨
         (u.val + 14 - v.val) % 14 = 10 ∨ (u.val + 14 - v.val) % 14 = 13) := by
  decide

private lemma word14_center_same_u :
    ∀ u : Fin 14, ∀ t s : Fin 4,
      word14_center u t = word14_center u s → t = s := by
  decide

private lemma word14_three_set_bound :
    ∀ S : Finset (Fin 14),
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ word14_bad u v) →
      S.card ≤ 3 := by
  intro S hAvoid
  let U := {u : Fin 14 // u ∈ S}
  let f : U × Fin 4 → Fin 14 := fun x => word14_center x.1.1 x.2
  have hinj : Function.Injective f := by
    intro x y hxy
    have hcase := word14_center_eq_bad x.1.1 y.1.1 x.2 y.2 hxy
    rcases hcase with huv | hbad
    · have hsub : x.1 = y.1 := Subtype.ext huv
      have hts : x.2 = y.2 := word14_center_same_u x.1.1 x.2 y.2 (by simpa [f, hsub] using hxy)
      exact Prod.ext hsub hts
    · have hne : x.1.1 ≠ y.1.1 := by
        intro heq
        have hv : x.1.1.val = y.1.1.val := congrArg Fin.val heq
        simp [hv] at hbad
      have hav := hAvoid x.1.1 x.1.2 y.1.1 y.1.2 hne
      exact (hav hbad).elim
  have hcard := Fintype.card_le_of_injective f hinj
  have hcard' : 4 * S.card ≤ 14 := by
    simpa [f, U, Fintype.card_prod, Nat.mul_comm] using hcard
  omega

private theorem tb_bound_n4 {N : ℕ} (a : Fin N → Fin N → Fin 7)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 6))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 6)) :
    N ≤ 10 := by
  let hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 7 - 1) := by
    simpa using hWAR
  let hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 7 - 1) := by
    simpa using hWAL
  have hM0 : 0 < 7 := by norm_num
  have hM2 : 2 ≤ 7 := by norm_num
  have hcode : ∀ j : Fin N, ∃ c : Bool × Fin 14, ∀ t : Fin 14,
      bstar 7 N a j t.val =
        (if c.1 then word14_three c.2 t else word14_one c.2 t) := by
    intro j
    let b : Fin 7 → Bool := fun r => bstar 7 N a j r.val
    have hB : ∀ t : Fin 14, extend14 b t = bstar 7 N a j t.val := by
      intro t
      by_cases ht : t.val < 7
      · simp [extend14, ht, b]
      · have hanti := bstar_antipodal 7 N a hNZ hWAR' hWAL' hM0 j (t.val - 7)
        have harg : t.val - 7 + 7 = t.val := by omega
        simp only [extend14, dif_neg ht, b]
        rw [harg] at hanti
        exact hanti.symm
    have hnoIsland : ∀ t : Fin 14,
        extend14 b t ≠ extend14 b ⟨(t.val + 1) % 14, by omega⟩ →
          extend14 b ⟨(t.val + 1) % 14, by omega⟩ =
            extend14 b ⟨(t.val + 2) % 14, by omega⟩ := by
      intro t hflip
      have hflip' : bstar 7 N a j t.val ≠ bstar 7 N a j ((t.val + 1) % 14) := by
        simpa only [hB t, hB ⟨(t.val + 1) % 14, by omega⟩] using hflip
      have hmod1 : bstar 7 N a j ((t.val + 1) % 14) = bstar 7 N a j (t.val + 1) := by
        by_cases ht13 : t.val = 13
        · have hmod : (t.val + 1) % 14 = 0 := by omega
          rw [hmod, show t.val + 1 = 14 by omega]
          simpa using (bstar_period 7 N a j 0).symm
        · have hlt : t.val + 1 < 14 := by omega
          simp [Nat.mod_eq_of_lt hlt]
      have hmod2 : bstar 7 N a j ((t.val + 2) % 14) = bstar 7 N a j (t.val + 2) := by
        by_cases hlt : t.val + 2 < 14
        · simp [Nat.mod_eq_of_lt hlt]
        · have hsub : (t.val + 2) % 14 = t.val + 2 - 14 := by omega
          rw [hsub]
          have hper := bstar_period 7 N a j (t.val + 2 - 14)
          rw [show t.val + 2 - 14 + 14 = t.val + 2 by omega] at hper
          exact hper.symm
      rw [hB ⟨(t.val + 1) % 14, by omega⟩, hB ⟨(t.val + 2) % 14, by omega⟩]
      rw [hmod1] at hflip' ⊢
      rw [hmod2]
      exact bstar_no_island 7 N a hNZ hWAR' hWAL' hM2 j t.val hflip'
    rcases bool14_classify b hnoIsland with hOne | hThree
    · rcases hOne with ⟨u, hu⟩
      refine ⟨(false, u), ?_⟩
      intro t
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hB t]
      exact hu t
    · rcases hThree with ⟨u, hu⟩
      refine ⟨(true, u), ?_⟩
      intro t
      simp only [↓reduceIte]
      rw [← hB t]
      exact hu t
  let code : Fin N → Bool × Fin 14 := fun j => Classical.choose (hcode j)
  have code_spec (j : Fin N) : ∀ t : Fin 14,
      bstar 7 N a j t.val =
        (if (code j).1 then word14_three (code j).2 t else word14_one (code j).2 t) :=
    Classical.choose_spec (hcode j)
  have hpair (i j : Fin N) (hij : i < j) :
      bstar 7 N a i (a i j).val = true ∧
      bstar 7 N a i ((a i j).val + 1) = true ∧
      bstar 7 N a j (a i j).val = false ∧
      bstar 7 N a j ((a i j).val + 1) = false := by
    have hL := bstar_left 7 N a hNZ hWAL' hM0 hij
    have hR := bstar_right 7 N a hNZ hWAR' hM0 hij
    exact ⟨hL.1, hL.2, hR.1, hR.2⟩
  let S₁ : Finset (Fin N) := Finset.univ.filter (fun j => (code j).1 = false)
  let S₃ : Finset (Fin N) := Finset.univ.filter (fun j => (code j).1 = true)
  have hcover : (Finset.univ : Finset (Fin N)) ⊆ S₁ ∪ S₃ := by
    intro j _
    simp only [S₁, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases (code j).1 <;> simp
  have hcount : N ≤ S₁.card + S₃.card := by
    have hu := Finset.card_le_card hcover
    rw [Finset.card_univ, Fintype.card_fin] at hu
    have hu' := Finset.card_union_le S₁ S₃
    omega
  have hS₁ : S₁.card ≤ 7 := by
    let f : Fin N → Fin 7 := fun j => ⟨(code j).2.val / 2, by omega⟩
    have hinj : Set.InjOn f S₁ := by
      intro i hi j hj hsame
      have hiTag : (code i).1 = false := by simpa [S₁] using hi
      have hjTag : (code j).1 = false := by simpa [S₁] using hj
      have hiWord : ∀ t : Fin 14, bstar 7 N a i t.val = word14_one (code i).2 t := by
        intro t
        simpa [hiTag] using code_spec i t
      have hjWord : ∀ t : Fin 14, bstar 7 N a j t.val = word14_one (code j).2 t := by
        intro t
        simpa [hjTag] using code_spec j t
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp := hpair i j hlt
        have hg := pair14_one_gap (code i).2 (code j).2 (a i j)
          (by rw [← hiWord]; exact hp.1)
          (by rw [← hiWord]; exact hp.2.1)
          (by rw [← hjWord]; exact hp.2.2.1)
          (by rw [← hjWord]; exact hp.2.2.2)
        exact hg (congrArg Fin.val hsame)
      · have hp := hpair j i hgt
        have hg := pair14_one_gap (code j).2 (code i).2 (a j i)
          (by rw [← hjWord]; exact hp.1)
          (by rw [← hjWord]; exact hp.2.1)
          (by rw [← hiWord]; exact hp.2.2.1)
          (by rw [← hiWord]; exact hp.2.2.2)
        exact hg (congrArg Fin.val hsame).symm
    have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    simpa using hle
  have hS₃ : S₃.card ≤ 3 := by
    let idx : Fin N → Fin 14 := fun j => (code j).2
    have hinj : Set.InjOn idx S₃ := by
      intro i hi j hj hsame
      have hiTag : (code i).1 = true := by simpa [S₃] using hi
      have hjTag : (code j).1 = true := by simpa [S₃] using hj
      have hiWord : ∀ t : Fin 14, bstar 7 N a i t.val = word14_three (idx i) t := by
        intro t
        simpa [idx, hiTag] using code_spec i t
      have hjWord : ∀ t : Fin 14, bstar 7 N a j t.val = word14_three (idx j) t := by
        intro t
        simpa [idx, hjTag] using code_spec j t
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp := hpair i j hlt
        have h11 : word14_three (idx i) ⟨(a i j).val, by omega⟩ = true := by
          rw [← hiWord]
          exact hp.1
        have h00 : word14_three (idx j) ⟨(a i j).val, by omega⟩ = false := by
          rw [← hjWord]
          exact hp.2.2.1
        rw [hsame] at h11
        rw [h00] at h11
        cases h11
      · have hp := hpair j i hgt
        have h11 : word14_three (idx j) ⟨(a j i).val, by omega⟩ = true := by
          rw [← hjWord]
          exact hp.1
        have h00 : word14_three (idx i) ⟨(a j i).val, by omega⟩ = false := by
          rw [← hiWord]
          exact hp.2.2.1
        rw [hsame.symm] at h11
        rw [h00] at h11
        cases h11
    let R : Finset (Fin 14) := S₃.image idx
    have hRcard : R.card = S₃.card := Finset.card_image_iff.mpr hinj
    have hAvoid : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ¬ word14_bad u v := by
      intro u hu v hv huv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      have hij : i ≠ j := by
        intro heq
        apply huv
        simpa [heq]
      have hiTag : (code i).1 = true := by simpa [S₃] using hi
      have hjTag : (code j).1 = true := by simpa [S₃] using hj
      have hiWord : ∀ t : Fin 14, bstar 7 N a i t.val = word14_three (idx i) t := by
        intro t
        simpa [idx, hiTag] using code_spec i t
      have hjWord : ∀ t : Fin 14, bstar 7 N a j t.val = word14_three (idx j) t := by
        intro t
        simpa [idx, hjTag] using code_spec j t
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hp := hpair i j hlt
        have hnot : ¬ word14_bad (idx i) (idx j) := by
          intro hbad
          exact pair14_three_forbidden (idx i) (idx j) (a i j) hbad
            ⟨by rw [← hiWord]; exact hp.1,
             by rw [← hiWord]; exact hp.2.1,
             by rw [← hjWord]; exact hp.2.2.1,
             by rw [← hjWord]; exact hp.2.2.2⟩
        simpa [idx] using hnot
      · have hp := hpair j i hgt
        have hnot : ¬ word14_bad (idx j) (idx i) := by
          intro hbad
          exact pair14_three_forbidden (idx j) (idx i) (a j i) hbad
            ⟨by rw [← hjWord]; exact hp.1,
             by rw [← hjWord]; exact hp.2.1,
             by rw [← hiWord]; exact hp.2.2.1,
             by rw [← hiWord]; exact hp.2.2.2⟩
        intro hbad
        exact hnot (word14_bad_symm _ _ hbad)
    have hRbound := word14_three_set_bound R hAvoid
    rw [hRcard] at hRbound
    exact hRbound
  omega

private theorem tb_shared_edge_bounds {N M : ℕ} (a : Fin N → Fin N → Fin M)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    {u v w z : Fin N} (huw : u < w) (hvw : v < w) (hwz : w < z)
    (hu : a u w < a u z) (hv : a v w > a v z) :
    a u z ≤ a v z := by
  have hlu : a u z ≤ a w z := by
    rcases hTB u w z huw hwz with h | h
    · exact h.2
    · have hbad : a u z ≤ a u w := h.2
      omega
  have hhi : a w z ≤ a v z := by
    rcases hTB v w z hvw hwz with h | h
    · have hbad : a v w ≤ a v z := h.1
      omega
    · exact h.1
  exact le_trans hlu hhi

private def half9_u (r : Fin 9) : Bool :=
  match r.val with
  | 0 => false | 1 => false | 2 => false | _ => true

private def half9_v (r : Fin 9) : Bool :=
  match r.val with
  | 0 => false | 1 => false | 2 => true | 3 => true | 4 => true | 5 => true | 6 => true | _ => false

private def half9_w (r : Fin 9) : Bool :=
  match r.val with
  | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => true

private def half9_z (r : Fin 9) : Bool :=
  match r.val with
  | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => true | 6 => false | 7 => false | _ => true

private def extend18 (b : Fin 9 → Bool) (t : Fin 18) : Bool :=
  if h : t.val < 9 then b ⟨t.val, h⟩ else !(b ⟨t.val - 9, by omega⟩)

private def edgeDomain9 (u v : Fin 9 → Bool) : Finset (Fin 9) :=
  Finset.univ.filter (fun r =>
    extend18 u ⟨r.val, by omega⟩ = true ∧
    extend18 u ⟨r.val + 1, by omega⟩ = true ∧
    extend18 v ⟨r.val, by omega⟩ = false ∧
    extend18 v ⟨r.val + 1, by omega⟩ = false)

private theorem four_word_edge_domains :
    edgeDomain9 half9_u half9_v = {⟨7, by omega⟩} ∧
    edgeDomain9 half9_u half9_w = {⟨4, by omega⟩} ∧
    edgeDomain9 half9_u half9_z = {⟨6, by omega⟩} ∧
    edgeDomain9 half9_v half9_w = {⟨4, by omega⟩} ∧
    edgeDomain9 half9_v half9_z = {⟨2, by omega⟩} ∧
    edgeDomain9 half9_w half9_z = {⟨2, by omega⟩, ⟨6, by omega⟩} := by
  decide

private theorem four_word_codes_conflict
    (a : Fin 4 → Fin 4 → Fin 9)
    (hTB : ∀ i j k : Fin 4, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (h02 : a 0 2 ∈ edgeDomain9 half9_u half9_w)
    (h03 : a 0 3 ∈ edgeDomain9 half9_u half9_z)
    (h12 : a 1 2 ∈ edgeDomain9 half9_v half9_w)
    (h13 : a 1 3 ∈ edgeDomain9 half9_v half9_z)
    (h23 : a 2 3 ∈ edgeDomain9 half9_w half9_z) : False := by
  rcases four_word_edge_domains with ⟨_, huwEq, huzEq, hvwEq, hvzEq, hwzEq⟩
  have huw : a 0 2 = 4 := by
    have hm : a 0 2 ∈ ({(⟨4, by omega⟩ : Fin 9)} : Finset (Fin 9)) := by
      simpa only [huwEq] using h02
    simpa using Finset.mem_singleton.mp hm
  have huz : a 0 3 = 6 := by
    have hm : a 0 3 ∈ ({(⟨6, by omega⟩ : Fin 9)} : Finset (Fin 9)) := by
      simpa only [huzEq] using h03
    simpa using Finset.mem_singleton.mp hm
  have hvw : a 1 2 = 4 := by
    have hm : a 1 2 ∈ ({(⟨4, by omega⟩ : Fin 9)} : Finset (Fin 9)) := by
      simpa only [hvwEq] using h12
    simpa using Finset.mem_singleton.mp hm
  have hvz : a 1 3 = 2 := by
    have hm : a 1 3 ∈ ({(⟨2, by omega⟩ : Fin 9)} : Finset (Fin 9)) := by
      simpa only [hvzEq] using h13
    simpa using Finset.mem_singleton.mp hm
  have hwz : a 2 3 = 2 ∨ a 2 3 = 6 := by
    have hm : a 2 3 ∈ ({(⟨2, by omega⟩ : Fin 9), (⟨6, by omega⟩ : Fin 9)} : Finset (Fin 9)) := by
      simpa only [hwzEq] using h23
    rcases Finset.mem_insert.mp hm with h | h
    · left
      simpa using h
    · right
      simpa using Finset.mem_singleton.mp h
  have huwlt : a 0 2 < a 0 3 := by rw [huw, huz]; decide
  have hvwgt : a 1 2 > a 1 3 := by rw [hvw, hvz]; decide
  have hshared := tb_shared_edge_bounds a hTB (by decide) (by decide) (by decide)
    huwlt hvwgt
  rw [huz, hvz] at hshared
  exact (not_le_of_gt (show (2 : Fin 9) < 6 by decide)) hshared

/-! ## n = 5 finite code tables -/

private def key9 (k : ℕ) : Fin 9 → Bool :=
  fun r => decide (k / 2 ^ (8 - r.val) % 2 = 1)

private def rotateHalf9 (b : Fin 9 → Bool) (s : Fin 18) : Fin 9 → Bool :=
  fun r => extend18 b ⟨(r.val + 18 - s.val) % 18, Nat.mod_lt _ (by omega)⟩

private def rotateKey9 (k : ℕ) (s : Fin 18) : ℕ :=
  (Finset.univ : Finset (Fin 9)).sum fun r =>
    if rotateHalf9 (key9 k) s r then 2 ^ (8 - r.val) else 0

private def orbitKey9 (k : ℕ) : Finset ℕ :=
  Finset.univ.image (rotateKey9 k)

private def threeCodeKeys : Finset ℕ :=
  orbitKey9 12 ∪ orbitKey9 24 ∪ orbitKey9 28 ∪ orbitKey9 56

private def threeKeysList : List ℕ :=
  [12, 24, 25, 28, 48, 49, 51, 56, 57, 60, 96, 97, 99, 103, 112, 113, 115, 120, 121,
   124, 193, 195, 199, 207, 225, 227, 231, 241, 243, 249, 262, 268, 270, 280, 284,
   286, 304, 312, 316, 318, 387, 390, 391, 396, 398, 399, 408, 412, 414, 415, 451,
   454, 455, 460, 462, 463, 483, 486, 487, 499]

private theorem threeCodeKeys_eq_list : threeCodeKeys = threeKeysList.toFinset := by
  set_option maxRecDepth 10000 in decide

private def compatibleKey9 (p q : ℕ) : Bool :=
  decide (edgeDomain9 (key9 p) (key9 q) ≠ ∅) ||
    decide (edgeDomain9 (key9 q) (key9 p) ≠ ∅)

private def row9List (r : Fin 10) : List ℕ :=
  match r.val with
  | 0 => [396, 408, 412, 460]
  | 1 => [120, 121, 124, 249]
  | 2 => [96, 97, 112, 113, 225, 241]
  | 3 => [51, 99, 103, 115]
  | 4 => [262, 270, 390, 391, 398, 399]
  | 5 => [286, 318, 414, 415]
  | 6 => [227, 231, 243, 483, 487, 499]
  | 7 => [199, 207, 455, 463]
  | 8 => [193, 195, 387, 451]
  | _ => [454, 462, 486]

private def rowKey9 (r : Fin 10) : Finset ℕ := (row9List r).toFinset

private def rowsKey9 : Finset ℕ :=
  (Finset.univ : Finset (Fin 10)).biUnion rowKey9

private def rows9List : List (List ℕ) :=
  [[396, 408, 412, 460], [120, 121, 124, 249], [96, 97, 112, 113, 225, 241],
   [51, 99, 103, 115], [262, 270, 390, 391, 398, 399], [286, 318, 414, 415],
   [227, 231, 243, 483, 487, 499], [199, 207, 455, 463], [193, 195, 387, 451],
   [454, 462, 486]]

private def row9TableCheck : Bool :=
  threeKeysList.all (fun x =>
    if compatibleKey9 24 x then rows9List.any (fun row => row.contains x) else true) &&
  rows9List.all (fun row => row.all (fun x => row.all (fun y =>
    if x = y then true else !(compatibleKey9 x y))))

private theorem row9_table_bool : row9TableCheck = true := by
  set_option maxRecDepth 10000 in decide

private theorem row9_table :
    (∀ x ∈ threeKeysList, compatibleKey9 24 x = true → ∃ row ∈ rows9List, x ∈ row) ∧
    (∀ row ∈ rows9List, ∀ x ∈ row, ∀ y ∈ row, x ≠ y → compatibleKey9 x y ≠ true) := by
  have h := row9_table_bool
  simp only [row9TableCheck, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨hcover, hrows⟩
  constructor
  · intro x hx hcompat
    have hx' := hcover x hx
    rw [hcompat] at hx'
    have hany : rows9List.any (fun row => row.contains x) = true := by simpa using hx'
    have ⟨row, hrow, hcontains⟩ := List.any_eq_true.mp hany
    have hmem : x ∈ row := by simpa using hcontains
    exact ⟨row, hrow, hmem⟩
  · intro row hrow x hx y hy hxy
    have hr := hrows row hrow x hx y hy
    have hfalse : compatibleKey9 x y = false := by simpa [hxy] using hr
    intro htrue
    have : (false : Bool) = true := hfalse.symm.trans htrue
    cases this

private theorem rows9List_eq_ofFn : rows9List = List.ofFn row9List := by
  decide

private theorem row9_list_index {row : List ℕ} (hrow : row ∈ rows9List) :
    ∃ r : Fin 10, row = row9List r := by
  rw [rows9List_eq_ofFn] at hrow
  have hrange : row ∈ Set.range row9List := (List.mem_ofFn' row9List row).mp hrow
  rcases hrange with ⟨r, hr⟩
  exact ⟨r, hr.symm⟩

private theorem row9_table2 :
    (∀ x ∈ threeKeysList, compatibleKey9 24 x = true → x ∈ rowsKey9) ∧
    (∀ r : Fin 10, ∀ x ∈ rowKey9 r, ∀ y ∈ rowKey9 r, x ≠ y →
      compatibleKey9 x y ≠ true) := by
  have htable := row9_table
  constructor
  · intro x hx hcompat
    obtain ⟨row, hrow, hxrow⟩ := htable.1 x hx hcompat
    obtain ⟨r, rfl⟩ := row9_list_index hrow
    apply Finset.mem_biUnion.mpr
    exact ⟨r, Finset.mem_univ _, by simpa [rowKey9] using hxrow⟩
  · intro r x hx y hy hxy
    have hr : row9List r ∈ rows9List := by
      rw [rows9List_eq_ofFn]
      exact (List.mem_ofFn' row9List (row9List r)).2 (Set.mem_range.mpr ⟨r, rfl⟩)
    have hx' : x ∈ row9List r := by simpa [rowKey9] using hx
    have hy' : y ∈ row9List r := by simpa [rowKey9] using hy
    exact htable.2 (row9List r) hr x hx' y hy' hxy

/-- A pairwise-compatible subfamily of the three-change codes containing 24
has at most eleven members. The finite table partitions all neighbors of 24
into ten rows, and each row is an incompatibility class. -/
private theorem three_change_pivot_bound
    (S : Finset ℕ) (hsub : S ⊆ threeCodeKeys)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true)
    (hpivot : 24 ∈ S) : S.card ≤ 11 := by
  have hrows := row9_table2
  let T := S.erase 24
  have hrow : ∀ x : {x // x ∈ T}, x.val ∈ rowsKey9 := by
    intro x
    have hxErase : x.val ∈ S.erase 24 := x.property
    have hx : x.val ∈ S := (Finset.mem_erase.mp hxErase).2
    have hxne : x.val ≠ 24 := (Finset.mem_erase.mp hxErase).1
    have hxCode : x.val ∈ threeKeysList := by
      have hcode : x.val ∈ threeCodeKeys := hsub hx
      rw [threeCodeKeys_eq_list] at hcode
      exact hcode
    have hcompat : compatibleKey9 24 x.val = true := hpair 24 hpivot x.val hx hxne.symm
    exact hrows.1 x.val hxCode hcompat
  let f : {x // x ∈ T} → Fin 10 := fun x =>
    Classical.choose (Finset.mem_biUnion.mp (hrow x))
  have hfrow : ∀ x : {x // x ∈ T}, x.val ∈ rowKey9 (f x) := by
    intro x
    exact (Classical.choose_spec (Finset.mem_biUnion.mp (hrow x))).2
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hvalues : x.val ≠ y.val := by
      intro heq
      apply hne
      exact Subtype.ext heq
    have hxs : x.val ∈ S := (Finset.mem_erase.mp x.property).2
    have hys : y.val ∈ S := (Finset.mem_erase.mp y.property).2
    have hconf := hrows.2 (f x) x.val (hfrow x) y.val (by simpa [hxy] using hfrow y) hvalues
    have hcompatible := hpair x.val hxs y.val hys hvalues
    exact hconf hcompatible
  have hcard := Fintype.card_le_of_injective f hinj
  have hT : T.card ≤ 10 := by simpa [T] using hcard
  rw [Finset.card_erase_of_mem hpivot] at hT
  omega

private theorem n5_rotation_sizes :
    (orbitKey9 12).card = 18 ∧
    (orbitKey9 24).card = 18 ∧
    (orbitKey9 28).card = 18 ∧
    (orbitKey9 56).card = 6 := by
  decide

private theorem n5_code_orbits_disjoint :
    Disjoint (orbitKey9 12) (orbitKey9 24) ∧
    Disjoint (orbitKey9 12) (orbitKey9 28) ∧
    Disjoint (orbitKey9 12) (orbitKey9 56) ∧
    Disjoint (orbitKey9 24) (orbitKey9 28) ∧
    Disjoint (orbitKey9 24) (orbitKey9 56) ∧
    Disjoint (orbitKey9 28) (orbitKey9 56) := by
  decide

private abbrev ThreeKeyIndex := Fin threeKeysList.length

private def threeKeyAt (i : ThreeKeyIndex) : ℕ := threeKeysList.get i

private theorem threeCodeKeys_eq_image :
    threeCodeKeys = (Finset.univ : Finset ThreeKeyIndex).image threeKeyAt := by
  set_option maxRecDepth 10000 in decide

private theorem rotate_three_mem :
    ∀ i : ThreeKeyIndex, ∀ s : Fin 18,
      rotateKey9 (threeKeyAt i) s ∈ threeCodeKeys := by
  set_option maxRecDepth 10000 in decide

private theorem rotate_three_injective :
    ∀ i j : ThreeKeyIndex, ∀ s : Fin 18,
      rotateKey9 (threeKeyAt i) s = rotateKey9 (threeKeyAt j) s →
        threeKeyAt i = threeKeyAt j := by
  set_option maxRecDepth 10000 in decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rotate_compatible_three :
    ∀ i j : ThreeKeyIndex, ∀ s : Fin 18,
      compatibleKey9 (rotateKey9 (threeKeyAt i) s) (rotateKey9 (threeKeyAt j) s) =
        compatibleKey9 (threeKeyAt i) (threeKeyAt j) := by
  decide

private theorem rotate24_inverse :
    ∀ s : Fin 18,
      rotateKey9 (rotateKey9 24 s) ⟨(18 - s.val) % 18, Nat.mod_lt _ (by omega)⟩ = 24 := by
  set_option maxRecDepth 10000 in decide

private theorem rotate28_inverse :
    ∀ s : Fin 18,
      rotateKey9 (rotateKey9 28 s) ⟨(18 - s.val) % 18, Nat.mod_lt _ (by omega)⟩ = 28 := by
  decide

private def reflectHalf9 (b : Fin 9 → Bool) (r : Fin 9) : Bool :=
  extend18 b ⟨(18 - r.val) % 18, Nat.mod_lt _ (by omega)⟩

private def reflectKey9 (k : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin 9)).sum fun r =>
    if reflectHalf9 (key9 k) r then 2 ^ (8 - r.val) else 0

private theorem reflect_three_mem :
    ∀ i : ThreeKeyIndex, reflectKey9 (threeKeyAt i) ∈ threeCodeKeys := by
  set_option maxRecDepth 10000 in decide

private theorem reflect_three_injective :
    ∀ i j : ThreeKeyIndex,
      reflectKey9 (threeKeyAt i) = reflectKey9 (threeKeyAt j) →
        threeKeyAt i = threeKeyAt j := by
  set_option maxRecDepth 10000 in decide

private theorem reflect_compatible_three :
    ∀ i j : ThreeKeyIndex,
      compatibleKey9 (reflectKey9 (threeKeyAt i)) (reflectKey9 (threeKeyAt j)) =
        compatibleKey9 (threeKeyAt i) (threeKeyAt j) := by
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 10000000 in decide

private theorem reflect28_value : reflectKey9 28 = 199 := by decide

private theorem rotate199_to24 : rotateKey9 199 3 = 24 := by decide

private theorem index_of_three_code {k : ℕ} (hk : k ∈ threeCodeKeys) :
    ∃ i : ThreeKeyIndex, threeKeyAt i = k := by
  rw [threeCodeKeys_eq_image] at hk
  rcases Finset.mem_image.mp hk with ⟨i, _, hki⟩
  exact ⟨i, hki⟩

private theorem rotate_mem_of_mem {k : ℕ} (hk : k ∈ threeCodeKeys) (s : Fin 18) :
    rotateKey9 k s ∈ threeCodeKeys := by
  obtain ⟨i, rfl⟩ := index_of_three_code hk
  exact rotate_three_mem i s

private theorem rotate_inj_of_mem {p q : ℕ} (hp : p ∈ threeCodeKeys)
    (hq : q ∈ threeCodeKeys) (s : Fin 18)
    (h : rotateKey9 p s = rotateKey9 q s) : p = q := by
  obtain ⟨i, rfl⟩ := index_of_three_code hp
  obtain ⟨j, rfl⟩ := index_of_three_code hq
  exact rotate_three_injective i j s h

private theorem rotate_compat_of_mem {p q : ℕ} (hp : p ∈ threeCodeKeys)
    (hq : q ∈ threeCodeKeys) (s : Fin 18) :
    compatibleKey9 (rotateKey9 p s) (rotateKey9 q s) = compatibleKey9 p q := by
  obtain ⟨i, rfl⟩ := index_of_three_code hp
  obtain ⟨j, rfl⟩ := index_of_three_code hq
  exact rotate_compatible_three i j s

private theorem reflect_mem_of_mem {k : ℕ} (hk : k ∈ threeCodeKeys) :
    reflectKey9 k ∈ threeCodeKeys := by
  obtain ⟨i, rfl⟩ := index_of_three_code hk
  exact reflect_three_mem i

private theorem reflect_inj_of_mem {p q : ℕ} (hp : p ∈ threeCodeKeys)
    (hq : q ∈ threeCodeKeys)
    (h : reflectKey9 p = reflectKey9 q) : p = q := by
  obtain ⟨i, rfl⟩ := index_of_three_code hp
  obtain ⟨j, rfl⟩ := index_of_three_code hq
  exact reflect_three_injective i j h

private theorem reflect_compat_of_mem {p q : ℕ} (hp : p ∈ threeCodeKeys)
    (hq : q ∈ threeCodeKeys) :
    compatibleKey9 (reflectKey9 p) (reflectKey9 q) = compatibleKey9 p q := by
  obtain ⟨i, rfl⟩ := index_of_three_code hp
  obtain ⟨j, rfl⟩ := index_of_three_code hq
  exact reflect_compatible_three i j

private theorem three_change_bound_of_map
    (S : Finset ℕ) (hsub : S ⊆ threeCodeKeys)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true)
    (f : ℕ → ℕ)
    (hmem : ∀ x ∈ threeCodeKeys, f x ∈ threeCodeKeys)
    (hinj : ∀ x ∈ threeCodeKeys, ∀ y ∈ threeCodeKeys, f x = f y → x = y)
    (hcompat : ∀ x ∈ threeCodeKeys, ∀ y ∈ threeCodeKeys,
      compatibleKey9 (f x) (f y) = compatibleKey9 x y)
    (hpivot : ∃ x ∈ S, f x = 24) : S.card ≤ 11 := by
  let T := S.image f
  have hcard : T.card = S.card := by
    dsimp [T]
    rw [Finset.card_image_iff]
    intro x hx y hy hxy
    exact hinj x (hsub hx) y (hsub hy) hxy
  have hTsub : T ⊆ threeCodeKeys := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact hmem x (hsub hx)
  have hTpair : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → compatibleKey9 x y = true := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    have huv : u ≠ v := by
      intro huv
      apply hxy
      simpa [huv]
    rw [hcompat u (hsub hu) v (hsub hv)]
    exact hpair u hu v hv huv
  have hTpivot : 24 ∈ T := by
    rcases hpivot with ⟨x, hx, hfx⟩
    exact Finset.mem_image.mpr ⟨x, hx, hfx⟩
  have hT := three_change_pivot_bound T hTsub hTpair hTpivot
  omega

private theorem three_change_orbit24_bound
    (S : Finset ℕ) (hsub : S ⊆ threeCodeKeys)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true)
    (s : Fin 18) (hs : rotateKey9 24 s ∈ S) : S.card ≤ 11 := by
  let inv : Fin 18 := ⟨(18 - s.val) % 18, Nat.mod_lt _ (by omega)⟩
  apply three_change_bound_of_map S hsub hpair (fun k => rotateKey9 k inv)
  · intro x hx
    exact rotate_mem_of_mem hx inv
  · intro x hx y hy heq
    exact rotate_inj_of_mem hx hy inv heq
  · intro x hx y hy
    exact rotate_compat_of_mem hx hy inv
  · refine ⟨rotateKey9 24 s, hs, ?_⟩
    simpa [inv] using rotate24_inverse s

private theorem three_change_orbit28_bound
    (S : Finset ℕ) (hsub : S ⊆ threeCodeKeys)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true)
    (s : Fin 18) (hs : rotateKey9 28 s ∈ S) : S.card ≤ 11 := by
  let inv : Fin 18 := ⟨(18 - s.val) % 18, Nat.mod_lt _ (by omega)⟩
  let f : ℕ → ℕ := fun k => rotateKey9 (reflectKey9 (rotateKey9 k inv)) 3
  apply three_change_bound_of_map S hsub hpair f
  · intro x hx
    exact rotate_mem_of_mem (reflect_mem_of_mem (rotate_mem_of_mem hx inv)) 3
  · intro x hx y hy heq
    have h1 := rotate_inj_of_mem
      (reflect_mem_of_mem (rotate_mem_of_mem hx inv))
      (reflect_mem_of_mem (rotate_mem_of_mem hy inv)) 3 heq
    have h2 := reflect_inj_of_mem
      (rotate_mem_of_mem hx inv) (rotate_mem_of_mem hy inv) h1
    exact rotate_inj_of_mem hx hy inv h2
  · intro x hx y hy
    calc
      compatibleKey9 (f x) (f y) =
          compatibleKey9 (reflectKey9 (rotateKey9 x inv))
            (reflectKey9 (rotateKey9 y inv)) :=
        rotate_compat_of_mem
          (reflect_mem_of_mem (rotate_mem_of_mem hx inv))
          (reflect_mem_of_mem (rotate_mem_of_mem hy inv)) 3
      _ = compatibleKey9 (rotateKey9 x inv) (rotateKey9 y inv) :=
        reflect_compat_of_mem (rotate_mem_of_mem hx inv)
          (rotate_mem_of_mem hy inv)
      _ = compatibleKey9 x y := rotate_compat_of_mem hx hy inv
  · refine ⟨rotateKey9 28 s, hs, ?_⟩
    have hinv : rotateKey9 (rotateKey9 28 s) inv = 28 := by
      simpa [inv] using rotate28_inverse s
    dsimp [f]
    rw [hinv, reflect28_value, rotate199_to24]

private theorem three_change_BC_bound
    (S : Finset ℕ) (hsub : S ⊆ threeCodeKeys)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true)
    (hpivot : ∃ x ∈ S, x ∈ orbitKey9 24 ∪ orbitKey9 28) : S.card ≤ 11 := by
  rcases hpivot with ⟨x, hx, hBC⟩
  rcases Finset.mem_union.mp hBC with h24 | h28
  · rcases Finset.mem_image.mp h24 with ⟨s, _, hsx⟩
    apply three_change_orbit24_bound S hsub hpair s
    rw [hsx]
    exact hx
  · rcases Finset.mem_image.mp h28 with ⟨s, _, hsx⟩
    apply three_change_orbit28_bound S hsub hpair s
    rw [hsx]
    exact hx

private lemma rotation_packing
    {α : Type*} [DecidableEq α]
    (O T : Finset α) (r : α → α)
    (hTO : T ⊆ O)
    (hrot : ∀ x ∈ O, r x ∈ O)
    (hinj : Set.InjOn r (↑O : Set α))
    (hsep : ∀ x ∈ T, r x ∉ T) :
    2 * T.card ≤ O.card ∧
      (2 * T.card = O.card →
        ∀ x ∈ O, (r x ∈ T ↔ x ∉ T)) := by
  classical
  have him : (T.image r).card = T.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact hinj (hTO hx) (hTO hy) hxy
  have hd : Disjoint T (T.image r) := by
    apply Finset.disjoint_left.mpr
    intro y hy hyim
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyim
    exact hsep x hx hy
  have hsub : T ∪ T.image r ⊆ O := by
    intro y hy
    rcases Finset.mem_union.mp hy with ht | hi
    · exact hTO ht
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact hrot x (hTO hx)
  have hsize : (T ∪ T.image r).card = 2 * T.card := by
    rw [Finset.card_union_of_disjoint hd, him, two_mul]
  constructor
  · calc
      2 * T.card = (T ∪ T.image r).card := hsize.symm
      _ ≤ O.card := Finset.card_le_card hsub
  · intro heq
    have hcover : T ∪ T.image r = O :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    intro x hx
    constructor
    · intro hr ht
      exact hsep x ht hr
    · intro hnot
      have hm : r x ∈ T ∪ T.image r := by
        rw [hcover]
        exact hrot x hx
      rcases Finset.mem_union.mp hm with ht | hi
      · exact ht
      · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hi
        have eyx : y = x := hinj (hTO hy) hx hyx
        exact (hnot (eyx ▸ hy)).elim

private def rotateOnceKey (k : ℕ) : ℕ := rotateKey9 k 1

private def rotateSucc18 (s : Fin 18) : Fin 18 :=
  ⟨(s.val + 1) % 18, Nat.mod_lt _ (by omega)⟩

private def rotateSucc6 (s : Fin 6) : Fin 6 :=
  ⟨(s.val + 1) % 6, Nat.mod_lt _ (by omega)⟩

private theorem rotate_once_A :
    ∀ s : Fin 18, rotateOnceKey (rotateKey9 12 s) = rotateKey9 12 (rotateSucc18 s) := by
  decide

private theorem rotate_once_E :
    ∀ s : Fin 6, rotateOnceKey (rotateKey9 56 ⟨s.val, by omega⟩) =
      rotateKey9 56 ⟨(rotateSucc6 s).val, by omega⟩ := by
  decide

private theorem rotate_once_E18 :
    ∀ s : Fin 18, rotateOnceKey (rotateKey9 56 s) =
      rotateKey9 56 (rotateSucc18 s) := by
  decide

private theorem rotate_once_inj_A :
    ∀ s t : Fin 18,
      rotateOnceKey (rotateKey9 12 s) = rotateOnceKey (rotateKey9 12 t) →
        rotateKey9 12 s = rotateKey9 12 t := by
  decide

private theorem rotate_once_inj_E :
    ∀ s t : Fin 18,
      rotateOnceKey (rotateKey9 56 s) = rotateOnceKey (rotateKey9 56 t) →
        rotateKey9 56 s = rotateKey9 56 t := by
  decide

private theorem compatible_A_next :
    ∀ s : Fin 18,
      compatibleKey9 (rotateKey9 12 s) (rotateKey9 12 (rotateSucc18 s)) = false := by
  decide

private theorem compatible_E_next :
    ∀ s : Fin 6,
      compatibleKey9 (rotateKey9 56 ⟨s.val, by omega⟩)
        (rotateKey9 56 ⟨(rotateSucc6 s).val, by omega⟩) = false := by
  decide

private theorem compatible_E_next18 :
    ∀ s : Fin 18,
      compatibleKey9 (rotateKey9 56 s) (rotateKey9 56 (rotateSucc18 s)) = false := by
  decide

private theorem rotate_A_ne_next :
    ∀ s : Fin 18, rotateKey9 12 s ≠ rotateKey9 12 (rotateSucc18 s) := by
  decide

private theorem rotate_E_ne_next :
    ∀ s : Fin 18, rotateKey9 56 s ≠ rotateKey9 56 (rotateSucc18 s) := by
  decide

private theorem rotate_once_mem_A {x : ℕ} (hx : x ∈ orbitKey9 12) :
    rotateOnceKey x ∈ orbitKey9 12 := by
  rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
  apply Finset.mem_image.mpr
  exact ⟨rotateSucc18 s, Finset.mem_univ _, (rotate_once_A s).symm⟩

private theorem rotate_once_mem_E {x : ℕ} (hx : x ∈ orbitKey9 56) :
    rotateOnceKey x ∈ orbitKey9 56 := by
  rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
  apply Finset.mem_image.mpr
  exact ⟨rotateSucc18 s, Finset.mem_univ _, (rotate_once_E18 s).symm⟩

private theorem rotate_once_inj_on_A {x y : ℕ} (hx : x ∈ orbitKey9 12)
    (hy : y ∈ orbitKey9 12)
    (h : rotateOnceKey x = rotateOnceKey y) : x = y := by
  rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
  exact rotate_once_inj_A s t h

private theorem rotate_once_inj_on_E {x y : ℕ} (hx : x ∈ orbitKey9 56)
    (hy : y ∈ orbitKey9 56)
    (h : rotateOnceKey x = rotateOnceKey y) : x = y := by
  rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
  exact rotate_once_inj_E s t h

private theorem compat_rotate_A {x : ℕ} (hx : x ∈ orbitKey9 12) :
    compatibleKey9 x (rotateOnceKey x) = false := by
  rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
  simpa only [rotate_once_A] using compatible_A_next s

private theorem compat_rotate_E {x : ℕ} (hx : x ∈ orbitKey9 56) :
    compatibleKey9 x (rotateOnceKey x) = false := by
  rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
  simpa only [rotate_once_E18] using compatible_E_next18 s

private theorem rotate_once_ne_A {x : ℕ} (hx : x ∈ orbitKey9 12) :
    x ≠ rotateOnceKey x := by
  rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
  simpa only [rotate_once_A] using rotate_A_ne_next s

private theorem rotate_once_ne_E {x : ℕ} (hx : x ∈ orbitKey9 56) :
    x ≠ rotateOnceKey x := by
  rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
  simpa only [rotate_once_E18] using rotate_E_ne_next s

private theorem three_change_A_bound
    (S : Finset ℕ)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true) :
    (S ∩ orbitKey9 12).card ≤ 9 := by
  let T := S ∩ orbitKey9 12
  have hTO : T ⊆ orbitKey9 12 := Finset.inter_subset_right
  have hrot : ∀ x ∈ orbitKey9 12, rotateOnceKey x ∈ orbitKey9 12 := by
    intro x hx
    exact rotate_once_mem_A hx
  have hinj : Set.InjOn rotateOnceKey (↑(orbitKey9 12) : Set ℕ) := by
    intro x hx y hy hxy
    exact rotate_once_inj_on_A hx hy hxy
  have hsep : ∀ x ∈ T, rotateOnceKey x ∉ T := by
    intro x hx hrotT
    have hxS : x ∈ S := (Finset.mem_inter.mp hx).1
    have hxO : x ∈ orbitKey9 12 := (Finset.mem_inter.mp hx).2
    have hrotS : rotateOnceKey x ∈ S := (Finset.mem_inter.mp hrotT).1
    have hne : x ≠ rotateOnceKey x := rotate_once_ne_A hxO
    have hc := hpair x hxS (rotateOnceKey x) hrotS hne
    rw [compat_rotate_A hxO] at hc
    cases hc
  have hp := rotation_packing (orbitKey9 12) T rotateOnceKey hTO hrot hinj hsep
  have hsize : (orbitKey9 12).card = 18 := n5_rotation_sizes.1
  change T.card ≤ 9
  omega

private theorem three_change_E_bound
    (S : Finset ℕ)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true) :
    (S ∩ orbitKey9 56).card ≤ 3 := by
  let T := S ∩ orbitKey9 56
  have hTO : T ⊆ orbitKey9 56 := Finset.inter_subset_right
  have hrot : ∀ x ∈ orbitKey9 56, rotateOnceKey x ∈ orbitKey9 56 := by
    intro x hx
    exact rotate_once_mem_E hx
  have hinj : Set.InjOn rotateOnceKey (↑(orbitKey9 56) : Set ℕ) := by
    intro x hx y hy hxy
    exact rotate_once_inj_on_E hx hy hxy
  have hsep : ∀ x ∈ T, rotateOnceKey x ∉ T := by
    intro x hx hrotT
    have hxS : x ∈ S := (Finset.mem_inter.mp hx).1
    have hxO : x ∈ orbitKey9 56 := (Finset.mem_inter.mp hx).2
    have hrotS : rotateOnceKey x ∈ S := (Finset.mem_inter.mp hrotT).1
    have hne : x ≠ rotateOnceKey x := rotate_once_ne_E hxO
    have hc := hpair x hxS (rotateOnceKey x) hrotS hne
    rw [compat_rotate_E hxO] at hc
    cases hc
  have hp := rotation_packing (orbitKey9 56) T rotateOnceKey hTO hrot hinj hsep
  rcases n5_rotation_sizes with ⟨_, _, _, hsize⟩
  change T.card ≤ 3
  omega

private theorem three_change_AE_bound
    (S : Finset ℕ) (hsub : S ⊆ orbitKey9 12 ∪ orbitKey9 56)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true) :
    S.card ≤ 12 := by
  let TA := S ∩ orbitKey9 12
  let TE := S ∩ orbitKey9 56
  have hcover : S ⊆ TA ∪ TE := by
    intro x hx
    rcases Finset.mem_union.mp (hsub hx) with hA | hE
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hx, hA⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hx, hE⟩))
  have hcount : S.card ≤ TA.card + TE.card := by
    calc
      S.card ≤ (TA ∪ TE).card := Finset.card_le_card hcover
      _ ≤ TA.card + TE.card := Finset.card_union_le TA TE
  have hA := three_change_A_bound S hpair
  have hE := three_change_E_bound S hpair
  dsimp [TA, TE] at *
  omega

private theorem occupied_orbit_toggle
    (O S : Finset ℕ) (r : ℕ → ℕ)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true)
    (hrot : ∀ x ∈ O, r x ∈ O)
    (hinj : Set.InjOn r (↑O : Set ℕ))
    (hcompat : ∀ x ∈ O, compatibleKey9 x (r x) = false)
    (hne : ∀ x ∈ O, x ≠ r x)
    (hcard : 2 * (S ∩ O).card = O.card) :
    ∀ x ∈ O, (r x ∈ S ∩ O ↔ x ∉ S ∩ O) := by
  let T := S ∩ O
  have hTO : T ⊆ O := Finset.inter_subset_right
  have hsep : ∀ x ∈ T, r x ∉ T := by
    intro x hx hrx
    have hxS : x ∈ S := (Finset.mem_inter.mp hx).1
    have hxO : x ∈ O := (Finset.mem_inter.mp hx).2
    have hrxS : r x ∈ S := (Finset.mem_inter.mp hrx).1
    have hneq : x ≠ r x := hne x hxO
    have hbad := hpair x hxS (r x) hrxS hneq
    rw [hcompat x hxO] at hbad
    cases hbad
  have hp := rotation_packing O T r hTO hrot hinj hsep
  have hEq : 2 * T.card = O.card := by simpa [T] using hcard
  simpa [T] using hp.2 hEq

private theorem three_change_A_toggle
    (S : Finset ℕ)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true)
    (hcard : (S ∩ orbitKey9 12).card = 9) :
    ∀ x ∈ orbitKey9 12,
      (rotateOnceKey x ∈ S ∩ orbitKey9 12 ↔ x ∉ S ∩ orbitKey9 12) := by
  have hsize : (orbitKey9 12).card = 18 := n5_rotation_sizes.1
  have hEq : 2 * (S ∩ orbitKey9 12).card = (orbitKey9 12).card := by
    omega
  have hrot : ∀ x ∈ orbitKey9 12, rotateOnceKey x ∈ orbitKey9 12 := by
    intro x hx
    exact rotate_once_mem_A hx
  have hinj : Set.InjOn rotateOnceKey (↑(orbitKey9 12) : Set ℕ) := by
    intro x hx y hy hxy
    exact rotate_once_inj_on_A hx hy hxy
  have hcompat : ∀ x ∈ orbitKey9 12,
      compatibleKey9 x (rotateOnceKey x) = false := by
    intro x hx
    exact compat_rotate_A hx
  have hne : ∀ x ∈ orbitKey9 12, x ≠ rotateOnceKey x := by
    intro x hx
    exact rotate_once_ne_A hx
  exact occupied_orbit_toggle (orbitKey9 12) S rotateOnceKey hpair hrot hinj
    hcompat hne hEq

private theorem three_change_E_toggle
    (S : Finset ℕ)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true)
    (hcard : (S ∩ orbitKey9 56).card = 3) :
    ∀ x ∈ orbitKey9 56,
      (rotateOnceKey x ∈ S ∩ orbitKey9 56 ↔ x ∉ S ∩ orbitKey9 56) := by
  rcases n5_rotation_sizes with ⟨_, _, _, hsize⟩
  have hEq : 2 * (S ∩ orbitKey9 56).card = (orbitKey9 56).card := by
    omega
  have hrot : ∀ x ∈ orbitKey9 56, rotateOnceKey x ∈ orbitKey9 56 := by
    intro x hx
    exact rotate_once_mem_E hx
  have hinj : Set.InjOn rotateOnceKey (↑(orbitKey9 56) : Set ℕ) := by
    intro x hx y hy hxy
    exact rotate_once_inj_on_E hx hy hxy
  have hcompat : ∀ x ∈ orbitKey9 56,
      compatibleKey9 x (rotateOnceKey x) = false := by
    intro x hx
    exact compat_rotate_E hx
  have hne : ∀ x ∈ orbitKey9 56, x ≠ rotateOnceKey x := by
    intro x hx
    exact rotate_once_ne_E hx
  exact occupied_orbit_toggle (orbitKey9 56) S rotateOnceKey hpair hrot hinj
    hcompat hne hEq

private theorem three_change_AE_saturated
    (S : Finset ℕ) (hsub : S ⊆ orbitKey9 12 ∪ orbitKey9 56)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true)
    (hcard : S.card = 12) :
    (S ∩ orbitKey9 12).card = 9 ∧
    (S ∩ orbitKey9 56).card = 3 ∧
    (∀ x ∈ orbitKey9 12,
      (rotateOnceKey x ∈ S ∩ orbitKey9 12 ↔ x ∉ S ∩ orbitKey9 12)) ∧
    (∀ x ∈ orbitKey9 56,
      (rotateOnceKey x ∈ S ∩ orbitKey9 56 ↔ x ∉ S ∩ orbitKey9 56)) := by
  let TA := S ∩ orbitKey9 12
  let TE := S ∩ orbitKey9 56
  have hcover : S ⊆ TA ∪ TE := by
    intro x hx
    rcases Finset.mem_union.mp (hsub hx) with hA | hE
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hx, hA⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hx, hE⟩))
  have hcount : S.card ≤ TA.card + TE.card := by
    calc
      S.card ≤ (TA ∪ TE).card := Finset.card_le_card hcover
      _ ≤ TA.card + TE.card := Finset.card_union_le TA TE
  have hA := three_change_A_bound S hpair
  have hE := three_change_E_bound S hpair
  have hTA : TA.card = 9 := by dsimp [TA, TE] at *; omega
  have hTE : TE.card = 3 := by dsimp [TA, TE] at *; omega
  refine ⟨hTA, hTE, ?_, ?_⟩
  · exact three_change_A_toggle S hpair hTA
  · exact three_change_E_toggle S hpair hTE

private def Akey (s : Fin 18) : ℕ := rotateKey9 12 s

private def Ekey (s : Fin 18) : ℕ := rotateKey9 56 s

private theorem rotate_twice_A :
    ∀ s : Fin 18,
      rotateOnceKey (rotateOnceKey (Akey s)) =
        Akey ⟨(s.val + 2) % 18, Nat.mod_lt _ (by omega)⟩ := by
  decide

private theorem rotate_twice_E :
    ∀ s : Fin 18,
      rotateOnceKey (rotateOnceKey (Ekey s)) =
        Ekey ⟨(s.val + 2) % 18, Nat.mod_lt _ (by omega)⟩ := by
  decide

private theorem n5_witness_key_values :
    Akey 0 = 12 ∧ Akey 1 = 262 ∧ Akey 3 = 193 ∧ Akey 5 = 304 ∧
    Akey 6 = 408 ∧ Akey 7 = 460 ∧ Akey 8 = 486 ∧ Akey 10 = 249 ∧
    Akey 11 = 124 ∧ Akey 12 = 318 ∧ Akey 13 = 415 ∧ Akey 15 = 103 ∧
    Akey 17 = 25 ∧ Ekey 0 = 56 ∧ Ekey 1 = 284 ∧ Ekey 2 = 398 ∧
    Ekey 3 = 455 ∧ Ekey 4 = 227 ∧ Ekey 5 = 113 := by
  decide

private theorem cross_A0_E1_incompatible : compatibleKey9 12 284 = false := by decide

private theorem cross_A1_E2_incompatible : compatibleKey9 262 398 = false := by decide

private lemma rotation_toggle_twice
    {α : Type*} (O T : Finset α) (r : α → α)
    (hrot : ∀ x ∈ O, r x ∈ O)
    (htoggle : ∀ x ∈ O, (r x ∈ T ↔ x ∉ T))
    {x : α} (hx : x ∈ O) : r (r x) ∈ T ↔ x ∈ T := by
  have h1 := htoggle x hx
  have h2 := htoggle (r x) (hrot x hx)
  have hnot : r x ∉ T ↔ x ∈ T := by
    constructor
    · intro hnr
      by_contra hxT
      exact hnr (h1.mpr hxT)
    · intro hxT hr
      exact (h1.mp hr) hxT
  rw [h2]
  exact hnot

private theorem three_change_AE_saturation_patterns
    (S : Finset ℕ) (hsub : S ⊆ orbitKey9 12 ∪ orbitKey9 56)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true)
    (hcard : S.card = 12) :
    (249 ∈ S ∧ 227 ∈ S ∧ 486 ∈ S ∧ 398 ∈ S ∧ 408 ∈ S ∧ 56 ∈ S ∧ 318 ∈ S) ∨
    (415 ∈ S ∧ 455 ∈ S ∧ 103 ∈ S ∧ 113 ∈ S ∧ 25 ∈ S ∧ 284 ∈ S ∧ 124 ∈ S) := by
  classical
  let TA := S ∩ orbitKey9 12
  let TE := S ∩ orbitKey9 56
  rcases three_change_AE_saturated S hsub hpair hcard with
    ⟨hTAcard, hTEcard, hAtoggle, hEtoggle⟩
  rcases n5_witness_key_values with
    ⟨hA0v, hA1v, hA3v, hA5v, hA6v, hA7v, hA8v, hA10v, hA11v,
      hA12v, hA13v, hA15v, hA17v, hE0v, hE1v, hE2v, hE3v, hE4v, hE5v⟩
  have hrotA : ∀ x ∈ orbitKey9 12, rotateOnceKey x ∈ orbitKey9 12 := by
    intro x hx
    exact rotate_once_mem_A hx
  have hrotE : ∀ x ∈ orbitKey9 56, rotateOnceKey x ∈ orbitKey9 56 := by
    intro x hx
    exact rotate_once_mem_E hx
  have hAtoggle' : ∀ x ∈ orbitKey9 12,
      (rotateOnceKey x ∈ TA ↔ x ∉ TA) := by
    simpa [TA] using hAtoggle
  have hEtoggle' : ∀ x ∈ orbitKey9 56,
      (rotateOnceKey x ∈ TE ↔ x ∉ TE) := by
    simpa [TE] using hEtoggle
  have aMem (s : Fin 18) : Akey s ∈ orbitKey9 12 :=
    Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
  have eMem (s : Fin 18) : Ekey s ∈ orbitKey9 56 :=
    Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
  have aStep (s : Fin 18) (hs : Akey s ∈ orbitKey9 12) :
      Akey ⟨(s.val + 2) % 18, Nat.mod_lt _ (by omega)⟩ ∈ TA ↔ Akey s ∈ TA := by
    have hd := rotation_toggle_twice (orbitKey9 12) TA rotateOnceKey hrotA hAtoggle'
      (x := Akey s) hs
    calc
      Akey ⟨(s.val + 2) % 18, Nat.mod_lt _ (by omega)⟩ ∈ TA ↔
          rotateOnceKey (rotateOnceKey (Akey s)) ∈ TA := by rw [← rotate_twice_A s]
      _ ↔ Akey s ∈ TA := hd
  have eStep (s : Fin 18) (hs : Ekey s ∈ orbitKey9 56) :
      Ekey ⟨(s.val + 2) % 18, Nat.mod_lt _ (by omega)⟩ ∈ TE ↔ Ekey s ∈ TE := by
    have hd := rotation_toggle_twice (orbitKey9 56) TE rotateOnceKey hrotE hEtoggle'
      (x := Ekey s) hs
    calc
      Ekey ⟨(s.val + 2) % 18, Nat.mod_lt _ (by omega)⟩ ∈ TE ↔
          rotateOnceKey (rotateOnceKey (Ekey s)) ∈ TE := by rw [← rotate_twice_E s]
      _ ↔ Ekey s ∈ TE := hd
  have hA0O : 12 ∈ orbitKey9 12 := by
    rw [← hA0v]
    exact aMem 0
  have hE1O : 284 ∈ orbitKey9 56 := by
    rw [← hE1v]
    exact eMem 1
  have hE2O : 398 ∈ orbitKey9 56 := by
    rw [← hE2v]
    exact eMem 2
  have hA0T : Akey 0 ∈ TA ↔ 12 ∈ S := by
    simp [TA, hA0v, hA0O]
  have hE1T : Ekey 1 ∈ TE ↔ 284 ∈ S := by
    simp [TE, hE1v, hE1O]
  have hE2T : Ekey 2 ∈ TE ↔ 398 ∈ S := by
    simp [TE, hE2v, hE2O]
  have hCross01 : ¬ (12 ∈ S ∧ 284 ∈ S) := by
    rintro ⟨h12, h284⟩
    have hc := hpair 12 h12 284 h284 (by decide)
    rw [cross_A0_E1_incompatible] at hc
    cases hc
  have hCross12 : ¬ (262 ∈ S ∧ 398 ∈ S) := by
    rintro ⟨h262, h398⟩
    have hc := hpair 262 h262 398 h398 (by decide)
    rw [cross_A1_E2_incompatible] at hc
    cases hc
  by_cases hA0 : 12 ∈ S
  · left
    have hA0t : Akey 0 ∈ TA := hA0T.mpr hA0
    have hA2t : Akey 2 ∈ TA := by
      have h := (aStep 0 (aMem 0)).mpr
      simpa using h hA0t
    have hA4t : Akey 4 ∈ TA := by
      have h := (aStep 2 (aMem 2)).mpr
      simpa using h hA2t
    have hA6t : Akey 6 ∈ TA := by
      have h := (aStep 4 (aMem 4)).mpr
      simpa using h hA4t
    have hA8t : Akey 8 ∈ TA := by
      have h := (aStep 6 (aMem 6)).mpr
      simpa using h hA6t
    have hA10t : Akey 10 ∈ TA := by
      have h := (aStep 8 (aMem 8)).mpr
      simpa using h hA8t
    have hA12t : Akey 12 ∈ TA := by
      have h := (aStep 10 (aMem 10)).mpr
      simpa using h hA10t
    have hE1not : Ekey 1 ∉ TE := by
      intro h
      exact hCross01 ⟨hA0, hE1T.mp h⟩
    have hE2t : Ekey 2 ∈ TE := by
      have h := (hEtoggle' (Ekey 1) (eMem 1)).mpr hE1not
      have hr : rotateOnceKey (Ekey 1) = Ekey 2 := by decide
      simpa [hr] using h
    have hE4t : Ekey 4 ∈ TE := by
      have h := (eStep 2 (eMem 2)).mpr hE2t
      simpa using h
    have hE6t : Ekey 6 ∈ TE := by
      have h := (eStep 4 (eMem 4)).mpr hE4t
      simpa using h
    have hE0t : Ekey 0 ∈ TE := by
      have hr : Ekey 6 = Ekey 0 := by decide
      simpa [hr] using hE6t
    have hA6S : 408 ∈ S := by simpa [hA6v] using (Finset.mem_inter.mp hA6t).1
    have hA8S : 486 ∈ S := by simpa [hA8v] using (Finset.mem_inter.mp hA8t).1
    have hA10S : 249 ∈ S := by simpa [hA10v] using (Finset.mem_inter.mp hA10t).1
    have hA12S : 318 ∈ S := by simpa [hA12v] using (Finset.mem_inter.mp hA12t).1
    have hE0S : 56 ∈ S := by simpa [hE0v] using (Finset.mem_inter.mp hE0t).1
    have hE2S : 398 ∈ S := by simpa [hE2v] using (Finset.mem_inter.mp hE2t).1
    have hE4S : 227 ∈ S := by simpa [hE4v] using (Finset.mem_inter.mp hE4t).1
    exact ⟨hA10S, hE4S, hA8S, hE2S, hA6S, hE0S, hA12S⟩
  · right
    have hA0not : Akey 0 ∉ TA := by
      intro h
      exact hA0 (hA0T.mp h)
    have hA1t : Akey 1 ∈ TA := by
      have h := (hAtoggle' (Akey 0) (aMem 0)).mpr hA0not
      have hr : rotateOnceKey (Akey 0) = Akey 1 := by decide
      simpa [hr] using h
    have hA3t : Akey 3 ∈ TA := by
      have h := (aStep 1 (aMem 1)).mpr hA1t
      simpa using h
    have hA5t : Akey 5 ∈ TA := by
      have h := (aStep 3 (aMem 3)).mpr hA3t
      simpa using h
    have hA7t : Akey 7 ∈ TA := by
      have h := (aStep 5 (aMem 5)).mpr hA5t
      simpa using h
    have hA9t : Akey 9 ∈ TA := by
      have h := (aStep 7 (aMem 7)).mpr hA7t
      simpa using h
    have hA11t : Akey 11 ∈ TA := by
      have h := (aStep 9 (aMem 9)).mpr hA9t
      simpa using h
    have hA13t : Akey 13 ∈ TA := by
      have h := (aStep 11 (aMem 11)).mpr hA11t
      simpa using h
    have hA15t : Akey 15 ∈ TA := by
      have h := (aStep 13 (aMem 13)).mpr hA13t
      simpa using h
    have hA17t : Akey 17 ∈ TA := by
      have h := (aStep 15 (aMem 15)).mpr hA15t
      simpa using h
    have hE2not : Ekey 2 ∉ TE := by
      intro h
      exact hCross12 ⟨(by simpa [hA1v] using (Finset.mem_inter.mp hA1t).1), hE2T.mp h⟩
    have hE3t : Ekey 3 ∈ TE := by
      have h := (hEtoggle' (Ekey 2) (eMem 2)).mpr hE2not
      have hr : rotateOnceKey (Ekey 2) = Ekey 3 := by decide
      simpa [hr] using h
    have hE5t : Ekey 5 ∈ TE := by
      have h := (eStep 3 (eMem 3)).mpr hE3t
      simpa using h
    have hE7t : Ekey 7 ∈ TE := by
      have h := (eStep 5 (eMem 5)).mpr hE5t
      simpa using h
    have hE1t : Ekey 1 ∈ TE := by
      have hr : Ekey 7 = Ekey 1 := by decide
      simpa [hr] using hE7t
    have hA11S : 124 ∈ S := by simpa [hA11v] using (Finset.mem_inter.mp hA11t).1
    have hA13S : 415 ∈ S := by simpa [hA13v] using (Finset.mem_inter.mp hA13t).1
    have hA15S : 103 ∈ S := by simpa [hA15v] using (Finset.mem_inter.mp hA15t).1
    have hA17S : 25 ∈ S := by simpa [hA17v] using (Finset.mem_inter.mp hA17t).1
    have hE1S : 284 ∈ S := by simpa [hE1v] using (Finset.mem_inter.mp hE1t).1
    have hE3S : 455 ∈ S := by simpa [hE3v] using (Finset.mem_inter.mp hE3t).1
    have hE5S : 113 ∈ S := by simpa [hE5v] using (Finset.mem_inter.mp hE5t).1
    exact ⟨hA13S, hE3S, hA15S, hE5S, hA17S, hE1S, hA11S⟩

private def encodeKey9 (b : Fin 9 → Bool) : ℕ :=
  (Finset.univ : Finset (Fin 9)).sum fun r =>
    if b r then 2 ^ (8 - r.val) else 0

private theorem key9_encodeKey9 :
    ∀ b : Fin 9 → Bool, ∀ r : Fin 9, key9 (encodeKey9 b) r = b r := by
  set_option maxRecDepth 10000 in decide

private def word18One (u t : Fin 18) : Bool :=
  decide ((t.val + 18 - u.val) % 18 < 9)

private def noIsland18Bool (b : Fin 9 → Bool) : Bool :=
  (List.ofFn (fun t : Fin 18 => t)).all fun t =>
    !(extend18 b t != extend18 b ⟨(t.val + 1) % 18, by omega⟩) ||
      (extend18 b ⟨(t.val + 1) % 18, by omega⟩ ==
        extend18 b ⟨(t.val + 2) % 18, by omega⟩)

private lemma noIsland18Bool_of_prop {b : Fin 9 → Bool}
    (hno : ∀ t : Fin 18,
      extend18 b t ≠ extend18 b ⟨(t.val + 1) % 18, by omega⟩ →
        extend18 b ⟨(t.val + 1) % 18, by omega⟩ =
          extend18 b ⟨(t.val + 2) % 18, by omega⟩) :
    noIsland18Bool b = true := by
  unfold noIsland18Bool
  rw [List.all_eq_true]
  intro t _
  by_cases h : extend18 b t = extend18 b ⟨(t.val + 1) % 18, by omega⟩
  · simp [h]
  · simp [h, hno t h]

private theorem bool18_classify :
    ∀ b : Fin 9 → Bool, noIsland18Bool b = true →
      (∃ u : Fin 18, ∀ t : Fin 18, extend18 b t = word18One u t) ∨
      encodeKey9 b ∈ threeCodeKeys := by
  set_option maxRecDepth 10000 in decide

private noncomputable def bstarKey9 {N : ℕ} (a : Fin N → Fin N → Fin 9) (j : Fin N) : ℕ :=
  encodeKey9 (fun r => bstar 9 N a j r.val)

private theorem bstar_extend18 {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 8))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 8))
    (j : Fin N) (t : Fin 18) :
    extend18 (fun r => bstar 9 N a j r.val) t = bstar 9 N a j t.val := by
  by_cases ht : t.val < 9
  · simp [extend18, ht]
  · have hanti := bstar_antipodal 9 N a hNZ hWAR hWAL (by omega) j (t.val - 9)
    have harg : t.val - 9 + 9 = t.val := by omega
    simp only [extend18, dif_neg ht]
    have hEq : bstar 9 N a j t.val = !bstar 9 N a j (t.val - 9) := by
      calc
        bstar 9 N a j t.val = bstar 9 N a j (t.val - 9 + 9) :=
          congrArg (bstar 9 N a j) harg.symm
        _ = !bstar 9 N a j (t.val - 9) := hanti
    exact hEq.symm

set_option maxHeartbeats 0 in
private theorem bstar_no_island18 {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 8))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 8))
    (j : Fin N) (t : Fin 18)
    (hflip : extend18 (fun r => bstar 9 N a j r.val) t ≠
      extend18 (fun r => bstar 9 N a j r.val) ⟨(t.val + 1) % 18, by omega⟩) :
    extend18 (fun r => bstar 9 N a j r.val) ⟨(t.val + 1) % 18, by omega⟩ =
      extend18 (fun r => bstar 9 N a j r.val) ⟨(t.val + 2) % 18, by omega⟩ := by
  have hflip' : bstar 9 N a j t.val ≠ bstar 9 N a j ((t.val + 1) % 18) := by
    intro heq
    apply hflip
    calc
      extend18 (fun r => bstar 9 N a j r.val) t = bstar 9 N a j t.val :=
        bstar_extend18 a hNZ hWAR hWAL j t
      _ = bstar 9 N a j ((t.val + 1) % 18) := heq
      _ = extend18 (fun r => bstar 9 N a j r.val)
          ⟨(t.val + 1) % 18, by omega⟩ :=
        (bstar_extend18 a hNZ hWAR hWAL j
          ⟨(t.val + 1) % 18, by omega⟩).symm
  have hmod1 : bstar 9 N a j ((t.val + 1) % 18) = bstar 9 N a j (t.val + 1) := by
    by_cases htlast : t.val = 17
    · have hmod : (t.val + 1) % 18 = 0 := by omega
      have harg : t.val + 1 = 18 := by omega
      rw [hmod, harg]
      exact (bstar_period 9 N a j 0).symm
    · have hlt : t.val + 1 < 18 := by omega
      simp [Nat.mod_eq_of_lt hlt]
  have hmod2 : bstar 9 N a j ((t.val + 2) % 18) = bstar 9 N a j (t.val + 2) := by
    by_cases hlt : t.val + 2 < 18
    · simp [Nat.mod_eq_of_lt hlt]
    · have hsub : (t.val + 2) % 18 = t.val + 2 - 18 := by omega
      rw [hsub]
      have hper := bstar_period 9 N a j (t.val + 2 - 18)
      rw [show t.val + 2 - 18 + 18 = t.val + 2 by omega] at hper
      exact hper.symm
  rw [hmod1] at hflip'
  have hni := bstar_no_island 9 N a hNZ hWAR hWAL (by omega) j t.val hflip'
  calc
    extend18 (fun r => bstar 9 N a j r.val) ⟨(t.val + 1) % 18, by omega⟩ =
        bstar 9 N a j ((t.val + 1) % 18) :=
          bstar_extend18 a hNZ hWAR hWAL j ⟨(t.val + 1) % 18, by omega⟩
    _ = bstar 9 N a j (t.val + 1) := hmod1
    _ = bstar 9 N a j (t.val + 2) := hni
    _ = bstar 9 N a j ((t.val + 2) % 18) := hmod2.symm
    _ = extend18 (fun r => bstar 9 N a j r.val) ⟨(t.val + 2) % 18, by omega⟩ :=
        (bstar_extend18 a hNZ hWAR hWAL j
          ⟨(t.val + 2) % 18, by omega⟩).symm

set_option maxHeartbeats 0 in
private theorem bstar_classify_n5 {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 8))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 8))
    (j : Fin N) :
    (∃ u : Fin 18, ∀ t : Fin 18, bstar 9 N a j t.val = word18One u t) ∨
      bstarKey9 a j ∈ threeCodeKeys := by
  let b : Fin 9 → Bool := fun r => bstar 9 N a j r.val
  have hclass := bool18_classify b
    (noIsland18Bool_of_prop (bstar_no_island18 a hNZ hWAR hWAL j))
  rcases hclass with hOne | hThree
  · left
    rcases hOne with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    intro t
    calc
      bstar 9 N a j t.val = extend18 b t := (bstar_extend18 a hNZ hWAR hWAL j t).symm
      _ = word18One u t := hu t
  · right
    simpa [bstarKey9, b, encodeKey9] using hThree

private theorem bstar_label_mem_domain {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 8))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 8))
    {i j : Fin N} (hij : i < j) :
    a i j ∈ edgeDomain9 (key9 (bstarKey9 a i)) (key9 (bstarKey9 a j)) := by
  have hbitsI : key9 (bstarKey9 a i) = (fun r => bstar 9 N a i r.val) := by
    funext r
    exact key9_encodeKey9 _ r
  have hbitsJ : key9 (bstarKey9 a j) = (fun r => bstar 9 N a j r.val) := by
    funext r
    exact key9_encodeKey9 _ r
  have hwordI (t : Fin 18) :
      extend18 (key9 (bstarKey9 a i)) t = bstar 9 N a i t.val := by
    rw [hbitsI]
    exact bstar_extend18 a hNZ hWAR hWAL i t
  have hwordJ (t : Fin 18) :
      extend18 (key9 (bstarKey9 a j)) t = bstar 9 N a j t.val := by
    rw [hbitsJ]
    exact bstar_extend18 a hNZ hWAR hWAL j t
  have hL := bstar_left 9 N a hNZ hWAL (by omega) hij
  have hR := bstar_right 9 N a hNZ hWAR (by omega) hij
  rw [edgeDomain9, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [hwordI] using hL.1
  · simpa only [hwordI] using hL.2
  · simpa only [hwordJ] using hR.1
  · simpa only [hwordJ] using hR.2

private theorem n5_reverse_domains :
    edgeDomain9 (key9 227) (key9 249) = ∅ ∧
    edgeDomain9 (key9 486) (key9 227) = ∅ ∧
    edgeDomain9 (key9 398) (key9 486) = ∅ ∧
    edgeDomain9 (key9 408) (key9 398) = ∅ ∧
    edgeDomain9 (key9 56) (key9 408) = ∅ ∧
    edgeDomain9 (key9 398) (key9 318) = ∅ ∧
    edgeDomain9 (key9 455) (key9 415) = ∅ ∧
    edgeDomain9 (key9 103) (key9 455) = ∅ ∧
    edgeDomain9 (key9 113) (key9 103) = ∅ ∧
    edgeDomain9 (key9 25) (key9 113) = ∅ ∧
    edgeDomain9 (key9 284) (key9 25) = ∅ ∧
    edgeDomain9 (key9 113) (key9 124) = ∅ := by
  set_option maxRecDepth 10000 in decide

private theorem n5_even_pivot_domains :
    edgeDomain9 (key9 318) (key9 398) = {3} ∧
    edgeDomain9 (key9 318) (key9 56) = {6} ∧
    edgeDomain9 (key9 249) (key9 398) = {2, 3, 8} ∧
    edgeDomain9 (key9 249) (key9 56) = {1} := by
  set_option maxRecDepth 10000 in decide

private theorem n5_odd_pivot_domains :
    edgeDomain9 (key9 415) (key9 113) = {0, 5, 6} ∧
    edgeDomain9 (key9 415) (key9 284) = {7} ∧
    edgeDomain9 (key9 124) (key9 113) = {5} ∧
    edgeDomain9 (key9 124) (key9 284) = {2} := by
  set_option maxRecDepth 10000 in decide

private theorem vertex_lt_of_empty_reverse {N : ℕ}
    (a : Fin N → Fin N → Fin 9) (code : Fin N → ℕ)
    (hsound : ∀ {i j : Fin N}, i < j →
      a i j ∈ edgeDomain9 (key9 (code i)) (key9 (code j)))
    {i j : Fin N} {p q : ℕ} (hci : code i = p) (hcj : code j = q)
    (hpq : p ≠ q) (hrev : edgeDomain9 (key9 q) (key9 p) = ∅) : i < j := by
  rcases lt_trichotomy i j with hij | heq | hji
  · exact hij
  · subst j
    exact (hpq (hci.symm.trans hcj)).elim
  · have hm : a j i ∈ edgeDomain9 (key9 q) (key9 p) := by
      simpa [hcj, hci] using hsound hji
    rw [hrev] at hm
    simp at hm

private theorem no_even_ae_actual_pattern {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (code : Fin N → ℕ)
    (hsound : ∀ {i j : Fin N}, i < j →
      a i j ∈ edgeDomain9 (key9 (code i)) (key9 (code j)))
    (hpat : ∃ i249 i227 i486 i398 i408 i56 i318 : Fin N,
      code i249 = 249 ∧ code i227 = 227 ∧ code i486 = 486 ∧
      code i398 = 398 ∧ code i408 = 408 ∧ code i56 = 56 ∧ code i318 = 318) : False := by
  rcases hpat with ⟨i249, i227, i486, i398, i408, i56, i318,
    h249, h227, h486, h398, h408, h56, h318⟩
  rcases n5_reverse_domains with
    ⟨hR249227, hR227486, hR486398, hR398408, hR40856, hR318398,
      hR415455, hR455103, hR103113, hR11325, hR25284, hR124113⟩
  have h249227 : i249 < i227 :=
    vertex_lt_of_empty_reverse a code hsound h249 h227 (by decide) hR249227
  have h227486 : i227 < i486 :=
    vertex_lt_of_empty_reverse a code hsound h227 h486 (by decide) hR227486
  have h486398 : i486 < i398 :=
    vertex_lt_of_empty_reverse a code hsound h486 h398 (by decide) hR486398
  have h398408 : i398 < i408 :=
    vertex_lt_of_empty_reverse a code hsound h398 h408 (by decide) hR398408
  have h40856 : i408 < i56 :=
    vertex_lt_of_empty_reverse a code hsound h408 h56 (by decide) hR40856
  have h318398 : i318 < i398 :=
    vertex_lt_of_empty_reverse a code hsound h318 h398 (by decide) hR318398
  have h31856 : i318 < i56 := lt_trans h318398 (lt_trans h398408 h40856)
  have h249398 : i249 < i398 := lt_trans h249227 (lt_trans h227486 h486398)
  have h39856 : i398 < i56 := lt_trans h398408 h40856
  rcases n5_even_pivot_domains with ⟨hDom318398, hDom31856, hDom249398, hDom24956⟩
  have huw : a i318 i398 = 3 := by
    have hm := hsound h318398
    rw [h318, h398, hDom318398] at hm
    exact Finset.mem_singleton.mp hm
  have huz : a i318 i56 = 6 := by
    have hm := hsound h31856
    rw [h318, h56, hDom31856] at hm
    exact Finset.mem_singleton.mp hm
  have hvz : a i249 i56 = 1 := by
    -- The fourth table entry is applied to the edge from i249 to i56.
    have h24956 : i249 < i56 := lt_trans h249398 h39856
    have hm56 := hsound h24956
    rw [h249, h56, hDom24956] at hm56
    exact Finset.mem_singleton.mp hm56
  have hvwgt : a i249 i398 > a i249 i56 := by
    have hm := hsound h249398
    rw [h249, h398, hDom249398] at hm
    rcases Finset.mem_insert.mp hm with h2 | hm
    · rw [h2, hvz]
      decide
    · rcases Finset.mem_insert.mp hm with h3 | h8
      · rw [h3, hvz]
        decide
      · rw [Finset.mem_singleton.mp h8, hvz]
        decide
  have hshared := tb_shared_edge_bounds a hTB h318398 h249398 h39856
    (by rw [huw, huz]; decide) hvwgt
  rw [huz, hvz] at hshared
  exact (not_le_of_gt (show (1 : Fin 9) < 6 by decide)) hshared

private theorem no_odd_ae_actual_pattern {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (code : Fin N → ℕ)
    (hsound : ∀ {i j : Fin N}, i < j →
      a i j ∈ edgeDomain9 (key9 (code i)) (key9 (code j)))
    (hpat : ∃ i415 i455 i103 i113 i25 i284 i124 : Fin N,
      code i415 = 415 ∧ code i455 = 455 ∧ code i103 = 103 ∧
      code i113 = 113 ∧ code i25 = 25 ∧ code i284 = 284 ∧ code i124 = 124) : False := by
  rcases hpat with ⟨i415, i455, i103, i113, i25, i284, i124,
    h415, h455, h103, h113, h25, h284, h124⟩
  rcases n5_reverse_domains with
    ⟨_, _, _, _, _, _, hR415455, hR455103, hR103113,
      hR11325, hR25284, hR124113⟩
  have h415455 : i415 < i455 :=
    vertex_lt_of_empty_reverse a code hsound h415 h455 (by decide) hR415455
  have h455103 : i455 < i103 :=
    vertex_lt_of_empty_reverse a code hsound h455 h103 (by decide) hR455103
  have h103113 : i103 < i113 :=
    vertex_lt_of_empty_reverse a code hsound h103 h113 (by decide) hR103113
  have h11325 : i113 < i25 :=
    vertex_lt_of_empty_reverse a code hsound h113 h25 (by decide) hR11325
  have h25284 : i25 < i284 :=
    vertex_lt_of_empty_reverse a code hsound h25 h284 (by decide) hR25284
  have h124113 : i124 < i113 :=
    vertex_lt_of_empty_reverse a code hsound h124 h113 (by decide) hR124113
  have h415113 : i415 < i113 := lt_trans h415455 (lt_trans h455103 h103113)
  have h415284 : i415 < i284 := lt_trans h415113 (lt_trans h11325 h25284)
  have h113284 : i113 < i284 := lt_trans h11325 h25284
  have h124284 : i124 < i284 := lt_trans h124113 (lt_trans h11325 h25284)
  rcases n5_odd_pivot_domains with
    ⟨hDom415113, hDom415284, hDom124113, hDom124284⟩
  have huz : a i415 i284 = 7 := by
    have hm := hsound h415284
    rw [h415, h284, hDom415284] at hm
    exact Finset.mem_singleton.mp hm
  have hvw : a i124 i113 = 5 := by
    have hm := hsound h124113
    rw [h124, h113, hDom124113] at hm
    exact Finset.mem_singleton.mp hm
  have hvz : a i124 i284 = 2 := by
    have hm := hsound h124284
    rw [h124, h284, hDom124284] at hm
    exact Finset.mem_singleton.mp hm
  have huwlt : a i415 i113 < a i415 i284 := by
    have hm := hsound h415113
    rw [h415, h113, hDom415113] at hm
    rcases Finset.mem_insert.mp hm with h0 | hm
    · rw [h0, huz]
      decide
    · rcases Finset.mem_insert.mp hm with h5 | h6
      · rw [h5, huz]
        decide
      · rw [Finset.mem_singleton.mp h6, huz]
        decide
  have hshared := tb_shared_edge_bounds a hTB h415113 h124113 h113284 huwlt
    (by rw [hvw, hvz]; decide)
  rw [huz, hvz] at hshared
  exact (not_le_of_gt (show (2 : Fin 9) < 7 by decide)) hshared

private theorem pair18_one_gap :
    ∀ u v : Fin 18, ∀ r : Fin 9,
      word18One u ⟨r.val, by omega⟩ = true →
      word18One u ⟨r.val + 1, by omega⟩ = true →
      word18One v ⟨r.val, by omega⟩ = false →
      word18One v ⟨r.val + 1, by omega⟩ = false →
      u.val / 2 ≠ v.val / 2 := by
  set_option maxRecDepth 10000 in decide

private noncomputable def oneChangePattern {N : ℕ}
    (a : Fin N → Fin N → Fin 9) (j : Fin N) : Prop :=
  ∃ u : Fin 18, ∀ t : Fin 18, bstar 9 N a j t.val = word18One u t

private noncomputable def oneChangeVertices {N : ℕ}
    (a : Fin N → Fin N → Fin 9) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (oneChangePattern a)

private noncomputable def threeChangeVertices {N : ℕ}
    (a : Fin N → Fin N → Fin 9) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun j => bstarKey9 a j ∈ threeCodeKeys)

private noncomputable def oneChangeIndex {N : ℕ}
    (a : Fin N → Fin N → Fin 9)
    (j : {j : Fin N // j ∈ oneChangeVertices a}) : Fin 18 :=
  Classical.choose (by simpa [oneChangeVertices, oneChangePattern] using j.property)

private theorem oneChangeIndex_spec {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (j : {j : Fin N // j ∈ oneChangeVertices a}) :
    ∀ t : Fin 18, bstar 9 N a j.val t.val = word18One (oneChangeIndex a j) t :=
  Classical.choose_spec (by simpa [oneChangeVertices, oneChangePattern] using j.property)

private theorem one_change_vertices_bound {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 8))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 8)) :
    (oneChangeVertices a).card ≤ 9 := by
  classical
  let f : {j : Fin N // j ∈ oneChangeVertices a} → Fin 9 := fun j =>
    ⟨(oneChangeIndex a j).val / 2, by omega⟩
  have hinj : Function.Injective f := by
    intro i j hfj
    have hfloor : (oneChangeIndex a i).val / 2 = (oneChangeIndex a j).val / 2 := by
      have h := congrArg Fin.val hfj
      simpa [f] using h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hL := bstar_left 9 N a hNZ hWAL (by omega) hij
      have hR := bstar_right 9 N a hNZ hWAR (by omega) hij
      have hiWord := oneChangeIndex_spec a i
      have hjWord := oneChangeIndex_spec a j
      have hgap := pair18_one_gap (oneChangeIndex a i) (oneChangeIndex a j) (a i j)
        (by rw [← hiWord ⟨(a i j).val, by omega⟩]; exact hL.1)
        (by rw [← hiWord ⟨(a i j).val + 1, by omega⟩]; exact hL.2)
        (by rw [← hjWord ⟨(a i j).val, by omega⟩]; exact hR.1)
        (by rw [← hjWord ⟨(a i j).val + 1, by omega⟩]; exact hR.2)
      exact hgap hfloor
    · have hL := bstar_left 9 N a hNZ hWAL (by omega) hji
      have hR := bstar_right 9 N a hNZ hWAR (by omega) hji
      have hiWord := oneChangeIndex_spec a i
      have hjWord := oneChangeIndex_spec a j
      have hgap := pair18_one_gap (oneChangeIndex a j) (oneChangeIndex a i) (a j i)
        (by rw [← hjWord ⟨(a j i).val, by omega⟩]; exact hL.1)
        (by rw [← hjWord ⟨(a j i).val + 1, by omega⟩]; exact hL.2)
        (by rw [← hiWord ⟨(a j i).val, by omega⟩]; exact hR.1)
        (by rw [← hiWord ⟨(a j i).val + 1, by omega⟩]; exact hR.2)
      exact hgap hfloor.symm
  have hcard := Fintype.card_le_of_injective f hinj
  simpa using hcard

private theorem edgeDomain9_self_empty (b : Fin 9 → Bool) :
    edgeDomain9 b b = ∅ := by
  ext r
  constructor
  · intro hr
    change r ∈ Finset.univ.filter (fun r =>
      extend18 b ⟨r.val, by omega⟩ = true ∧
      extend18 b ⟨r.val + 1, by omega⟩ = true ∧
      extend18 b ⟨r.val, by omega⟩ = false ∧
      extend18 b ⟨r.val + 1, by omega⟩ = false) at hr
    rcases Finset.mem_filter.mp hr with ⟨_, ⟨h, _, h', _⟩⟩
    rw [h] at h'
    contradiction
  · intro hr
    simp at hr

private theorem three_change_vertices_bound {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 8))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 8)) :
    (threeChangeVertices a).card ≤ 11 := by
  classical
  let S := (threeChangeVertices a).image (fun j => bstarKey9 a j)
  have hsub : S ⊆ threeCodeKeys := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    have hj' : j ∈ Finset.univ.filter (fun j => bstarKey9 a j ∈ threeCodeKeys) := by
      simpa [threeChangeVertices] using hj
    exact (Finset.mem_filter.mp hj').2
  have hsound : ∀ {i j : Fin N}, i < j →
      a i j ∈ edgeDomain9 (key9 (bstarKey9 a i)) (key9 (bstarKey9 a j)) := by
    intro i j hij
    exact bstar_label_mem_domain a hNZ hWAR hWAL hij
  have hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hijne : i ≠ j := by
      intro hij
      subst j
      exact hxy rfl
    rcases lt_or_gt_of_ne hijne with hij | hji
    · have hm := hsound hij
      have hdom : edgeDomain9 (key9 (bstarKey9 a i))
          (key9 (bstarKey9 a j)) ≠ ∅ := by
        intro hempty
        rw [hempty] at hm
        simp at hm
      simpa [compatibleKey9, hdom]
    · have hm := hsound hji
      have hdom : edgeDomain9 (key9 (bstarKey9 a j))
          (key9 (bstarKey9 a i)) ≠ ∅ := by
        intro hempty
        rw [hempty] at hm
        simp at hm
      simpa [compatibleKey9, hdom]
  have hSbound : S.card ≤ 11 := by
    by_contra hnot
    have hlarge : 12 ≤ S.card := by omega
    by_cases hpivot : ∃ x ∈ S, x ∈ orbitKey9 24 ∪ orbitKey9 28
    · have hb := three_change_BC_bound S hsub hpair hpivot
      omega
    · have hsubAE : S ⊆ orbitKey9 12 ∪ orbitKey9 56 := by
        intro x hx
        have hxcode : x ∈ orbitKey9 12 ∪ orbitKey9 24 ∪ orbitKey9 28 ∪ orbitKey9 56 := by
          simpa [threeCodeKeys] using hsub hx
        rcases Finset.mem_union.mp hxcode with hABC | hE
        · rcases Finset.mem_union.mp hABC with hAB | hC
          · rcases Finset.mem_union.mp hAB with hA | hB
            · exact Finset.mem_union.mpr (Or.inl hA)
            · exact False.elim (hpivot ⟨x, hx,
                Finset.mem_union.mpr (Or.inl hB)⟩)
          · exact False.elim (hpivot ⟨x, hx,
              Finset.mem_union.mpr (Or.inr hC)⟩)
        · exact Finset.mem_union.mpr (Or.inr hE)
      have hAE := three_change_AE_bound S hsubAE hpair
      have h12 : S.card = 12 := by omega
      rcases three_change_AE_saturation_patterns S hsubAE hpair h12 with hEven | hOdd
      · rcases hEven with ⟨h249, h227, h486, h398, h408, h56, h318⟩
        have lift {k : ℕ} (hk : k ∈ S) : ∃ j : Fin N, bstarKey9 a j = k := by
          change k ∈ (threeChangeVertices a).image (fun j => bstarKey9 a j) at hk
          rcases Finset.mem_image.mp hk with ⟨j, _, hjk⟩
          exact ⟨j, hjk⟩
        obtain ⟨i249, hi249⟩ := lift h249
        obtain ⟨i227, hi227⟩ := lift h227
        obtain ⟨i486, hi486⟩ := lift h486
        obtain ⟨i398, hi398⟩ := lift h398
        obtain ⟨i408, hi408⟩ := lift h408
        obtain ⟨i56, hi56⟩ := lift h56
        obtain ⟨i318, hi318⟩ := lift h318
        have hbad := no_even_ae_actual_pattern a hTB (fun i => bstarKey9 a i) hsound
          ⟨i249, i227, i486, i398, i408, i56, i318,
            hi249, hi227, hi486, hi398, hi408, hi56, hi318⟩
        exact hbad.elim
      · rcases hOdd with ⟨h415, h455, h103, h113, h25, h284, h124⟩
        have lift {k : ℕ} (hk : k ∈ S) : ∃ j : Fin N, bstarKey9 a j = k := by
          change k ∈ (threeChangeVertices a).image (fun j => bstarKey9 a j) at hk
          rcases Finset.mem_image.mp hk with ⟨j, _, hjk⟩
          exact ⟨j, hjk⟩
        obtain ⟨i415, hi415⟩ := lift h415
        obtain ⟨i455, hi455⟩ := lift h455
        obtain ⟨i103, hi103⟩ := lift h103
        obtain ⟨i113, hi113⟩ := lift h113
        obtain ⟨i25, hi25⟩ := lift h25
        obtain ⟨i284, hi284⟩ := lift h284
        obtain ⟨i124, hi124⟩ := lift h124
        have hbad := no_odd_ae_actual_pattern a hTB (fun i => bstarKey9 a i) hsound
          ⟨i415, i455, i103, i113, i25, i284, i124,
            hi415, hi455, hi103, hi113, hi25, hi284, hi124⟩
        exact hbad.elim
  have hinj : Set.InjOn (fun j => bstarKey9 a j)
      (↑(threeChangeVertices a) : Set (Fin N)) := by
    intro i hi j hj hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hil | hjl
    · have hm := hsound hil
      have hm' : a i j ∈ edgeDomain9 (key9 (bstarKey9 a i))
          (key9 (bstarKey9 a i)) := by
        simpa [hij] using hm
      rw [edgeDomain9_self_empty] at hm'
      simp at hm'
    · have hm := hsound hjl
      have hm' : a j i ∈ edgeDomain9 (key9 (bstarKey9 a j))
          (key9 (bstarKey9 a j)) := by
        simpa [hij] using hm
      rw [edgeDomain9_self_empty] at hm'
      simp at hm'
  have hcardImage : S.card = (threeChangeVertices a).card := by
    dsimp [S]
    apply Finset.card_image_of_injOn
    intro i hi j hj hij
    exact hinj hi hj hij
  calc
    (threeChangeVertices a).card = S.card := hcardImage.symm
    _ ≤ 11 := hSbound

private theorem tb_bound_n5 {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 8))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 8)) : N ≤ 20 := by
  classical
  have hcover : (Finset.univ : Finset (Fin N)) ⊆
      oneChangeVertices a ∪ threeChangeVertices a := by
    intro j _
    rcases bstar_classify_n5 a hNZ hWAR hWAL j with hone | hthree
    · apply Finset.mem_union.mpr (Or.inl ?_)
      change j ∈ Finset.univ.filter (oneChangePattern a)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hone⟩
    · apply Finset.mem_union.mpr (Or.inr ?_)
      change j ∈ Finset.univ.filter (fun j => bstarKey9 a j ∈ threeCodeKeys)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hthree⟩
  have hcount : N ≤ (oneChangeVertices a).card + (threeChangeVertices a).card := by
    calc
      N = (Finset.univ : Finset (Fin N)).card := by simp
      _ ≤ (oneChangeVertices a ∪ threeChangeVertices a).card := Finset.card_le_card hcover
      _ ≤ (oneChangeVertices a).card + (threeChangeVertices a).card := Finset.card_union_le _ _
  have hOne := one_change_vertices_bound a hNZ hWAR hWAL
  have hThree := three_change_vertices_bound a hTB hNZ hWAR hWAL
  omega

private lemma sampled_position {n : ℕ} (hn : 2 ≤ n) (c d : Fin (2 * n - 1))
    (hcd : d ≠ c) :
    ∃ k : Fin (n - 1), ∃ e : ℕ, e ≤ 1 ∧
      c.val + 2 + 2 * k.val =
        d.val + e + (if d.val < c.val then 2 * n - 1 else 0) := by
  have hval : d.val ≠ c.val := by
    intro h
    exact hcd (Fin.ext h)
  let M := 2 * n - 1
  let q := if c.val < d.val then d.val - c.val - 1 else d.val + M - c.val - 1
  have hq : q < 2 * (n - 1) := by
    dsimp [q, M]
    split_ifs <;> omega
  have hdiv : q % 2 + 2 * (q / 2) = q := by
    have h := Nat.mod_add_div q 2
    omega
  have hrem : q % 2 ≤ 1 := by omega
  let k : Fin (n - 1) := ⟨q / 2, by omega⟩
  let e : ℕ := 1 - q % 2
  have he : e ≤ 1 := by dsimp [e]; omega
  by_cases hlt : c.val < d.val
  · have hqeq : q = d.val - c.val - 1 := by simp [q, hlt]
    have hres : c.val + 2 + 2 * k.val = d.val + e := by
      dsimp [k, e]
      rw [hqeq]
      omega
    exact ⟨k, e, he, by simpa [not_lt_of_gt hlt] using hres⟩
  · have hgt : d.val < c.val := by omega
    have hqeq : q = d.val + M - c.val - 1 := by simp [q, hlt]
    have hres : c.val + 2 + 2 * k.val = d.val + e + M := by
      dsimp [k, e]
      rw [hqeq]
      omega
    exact ⟨k, e, he, by simpa [hgt, M] using hres⟩

private noncomputable def sampledSig {n N : ℕ} (a : Fin N → Fin N → Fin (2 * n - 1))
    (c : Fin (2 * n - 1)) (j : Fin N) : Fin (n - 1) → Bool :=
  fun k => bstar (2 * n - 1) N a j (c.val + 2 + 2 * k.val)

private theorem sampled_signature_forces_label {n N : ℕ} (hn : 4 ≤ n)
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (c : Fin (2 * n - 1)) {i j : Fin N} (hij : i < j)
    (hsig : sampledSig a c i = sampledSig a c j) : a i j = c := by
  by_contra hne
  let M := 2 * n - 1
  have hM : 0 < M := by dsimp [M]; omega
  have hMsub : M - 1 = 2 * n - 2 := by dsimp [M]; omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
    intro j k₁ k₂ hj₁ hj₂ h
    have hmax : (a j k₂ : ℕ) = 2 * n - 2 := h.2.trans hMsub
    exact hWAR j k₁ k₂ hj₁ hj₂ ⟨h.1, hmax⟩
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
    intro i₁ i₂ j hi₁ hi₂ h
    have hmax : (a i₂ j : ℕ) = 2 * n - 2 := h.2.trans hMsub
    exact hWAL i₁ i₂ j hi₁ hi₂ ⟨h.1, hmax⟩
  obtain ⟨k, e, he, hs⟩ := sampled_position (by omega) c (a i j) hne
  have hecases : e = 0 ∨ e = 1 := by omega
  have hsame : bstar M N a i (c.val + 2 + 2 * k.val) =
      bstar M N a j (c.val + 2 + 2 * k.val) := by
    exact congrFun hsig k
  have hL := bstar_left M N a hNZ hWAL' hM hij
  have hR := bstar_right M N a hNZ hWAR' hM hij
  let t := (a i j).val + e
  have hleft : bstar M N a i t = true := by
    cases hecases with
    | inl he0 => simpa [t, he0] using hL.1
    | inr he1 => simpa [t, he1] using hL.2
  have hright : bstar M N a j t = false := by
    cases hecases with
    | inl he0 => simpa [t, he0] using hR.1
    | inr he1 => simpa [t, he1] using hR.2
  by_cases hwrap : (a i j).val < c.val
  · have hsample : c.val + 2 + 2 * k.val = t + M := by
      simpa [t, M, hwrap] using hs
    rw [hsample, bstar_antipodal M N a hNZ hWAR' hWAL' hM i t,
      bstar_antipodal M N a hNZ hWAR' hWAL' hM j t, hleft, hright] at hsame
    simp at hsame
  · have hsample : c.val + 2 + 2 * k.val = t := by
      simpa [t, M, hwrap] using hs
    rw [hsample, hleft, hright] at hsame
    simp at hsame

private theorem sampled_signature_matching {n N : ℕ} (hn : 4 ≤ n)
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (c : Fin (2 * n - 1)) :
    ∃ E : Finset (Fin N × Fin N),
      N - 2 ^ (n - 1) ≤ E.card ∧
      (∀ e ∈ E, e.1 < e.2 ∧ a e.1 e.2 = c) ∧
      (∀ e ∈ E, sampledSig a c e.1 = sampledSig a c e.2) ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
        e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) := by
  classical
  let M := 2 * n - 1
  have hM : 0 < M := by dsimp [M]; omega
  have hMsub : M - 1 = 2 * n - 2 := by dsimp [M]; omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
    intro j k₁ k₂ hj₁ hj₂ h
    have hmax : (a j k₂ : ℕ) = 2 * n - 2 := h.2.trans hMsub
    exact hWAR j k₁ k₂ hj₁ hj₂ ⟨h.1, hmax⟩
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
    intro i₁ i₂ j hi₁ hi₂ h
    have hmax : (a i₂ j : ℕ) = 2 * n - 2 := h.2.trans hMsub
    exact hWAL i₁ i₂ j hi₁ hi₂ ⟨h.1, hmax⟩
  let sig : Fin N → (Fin (n - 1) → Bool) := fun j => sampledSig a c j
  let side : Fin N → Bool := fun j => bstar (2 * n - 1) N a j c.val
  let L : Finset (Fin N) := Finset.univ.filter (fun j => side j = true)
  let R : Finset (Fin N) := Finset.univ.filter (fun j => side j = false)
  have hLinj : Set.InjOn sig (↑L : Set (Fin N)) := by
    intro i hi j hj hsame
    have hiSide : side i = true := by simpa [L] using hi
    have hjSide : side j = true := by simpa [L] using hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hlabel := sampled_signature_forces_label hn a hNZ hWAR hWAL c hij
        (by simpa [sig] using hsame)
      have hLater : side j = false := by
        dsimp [side]
        simpa [M, hlabel] using (bstar_right M N a hNZ hWAR' hM hij).1
      rw [hLater] at hjSide
      cases hjSide
    · have hlabel := sampled_signature_forces_label hn a hNZ hWAR hWAL c hji
        (by simpa [sig] using hsame.symm)
      have hLater : side i = false := by
        dsimp [side]
        simpa [M, hlabel] using (bstar_right M N a hNZ hWAR' hM hji).1
      rw [hLater] at hiSide
      cases hiSide
  have hRinj : Set.InjOn sig (↑R : Set (Fin N)) := by
    intro i hi j hj hsame
    have hiSide : side i = false := by simpa [R] using hi
    have hjSide : side j = false := by simpa [R] using hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hlabel := sampled_signature_forces_label hn a hNZ hWAR hWAL c hij
        (by simpa [sig] using hsame)
      have hEarlier : side i = true := by
        dsimp [side]
        simpa [M, hlabel] using (bstar_left M N a hNZ hWAL' hM hij).1
      rw [hEarlier] at hiSide
      cases hiSide
    · have hlabel := sampled_signature_forces_label hn a hNZ hWAR hWAL c hji
        (by simpa [sig] using hsame.symm)
      have hEarlier : side j = true := by
        dsimp [side]
        simpa [M, hlabel] using (bstar_left M N a hNZ hWAL' hM hji).1
      rw [hEarlier] at hjSide
      cases hjSide
  let U := L.image sig
  let V := R.image sig
  let H := U ∩ V
  have hLcard : U.card = L.card := by
    dsimp [U]
    apply Finset.card_image_of_injOn
    intro i hi j hj hij
    exact hLinj hi hj hij
  have hRcard : V.card = R.card := by
    dsimp [V]
    apply Finset.card_image_of_injOn
    intro i hi j hj hij
    exact hRinj hi hj hij
  have hsideDisjoint : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro j hjL hjR
    have hjT : side j = true := by simpa [L] using hjL
    have hjF : side j = false := by simpa [R] using hjR
    rw [hjT] at hjF
    cases hjF
  have hsideCover : L ∪ R = (Finset.univ : Finset (Fin N)) := by
    ext j
    simp only [Finset.mem_union, L, R, Finset.mem_filter, Finset.mem_univ, true_and]
    cases side j <;> simp
  have hUVimage : U ∪ V = (Finset.univ : Finset (Fin N)).image sig := by
    ext s
    constructor
    · intro hs
      rcases Finset.mem_union.mp hs with hsU | hsV
      · rcases Finset.mem_image.mp hsU with ⟨j, _, hjs⟩
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hjs⟩
      · rcases Finset.mem_image.mp hsV with ⟨j, _, hjs⟩
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hjs⟩
    · intro hs
      rcases Finset.mem_image.mp hs with ⟨j, _, hjs⟩
      by_cases hjT : side j = true
      · apply Finset.mem_union.mpr (Or.inl ?_)
        apply Finset.mem_image.mpr
        exact ⟨j, by simp [L, hjT], hjs⟩
      · have hjF : side j = false := by cases h : side j <;> simp_all
        apply Finset.mem_union.mpr (Or.inr ?_)
        apply Finset.mem_image.mpr
        exact ⟨j, by simp [R, hjF], hjs⟩
  have hImageBound : ((Finset.univ : Finset (Fin N)).image sig).card ≤ 2 ^ (n - 1) := by
    calc
      ((Finset.univ : Finset (Fin N)).image sig).card ≤
          (Finset.univ : Finset (Fin (n - 1) → Bool)).card := Finset.card_le_univ _
      _ = 2 ^ (n - 1) := by simp [Fintype.card_fun]
  have hcard : N = (U ∪ V).card + H.card := by
    calc
      N = (Finset.univ : Finset (Fin N)).card := by simp
      _ = (L ∪ R).card := by rw [hsideCover]
      _ = L.card + R.card := Finset.card_union_of_disjoint hsideDisjoint
      _ = U.card + V.card := by rw [hLcard, hRcard]
      _ = (U ∪ V).card + H.card := by
        dsimp [H]
        exact (Finset.card_union_add_card_inter U V).symm
  have hHbound : N - 2 ^ (n - 1) ≤ H.card := by
    rw [hUVimage] at hcard
    omega
  let HS := {s : Fin (n - 1) → Bool // s ∈ H}
  have hleftWitness (s : HS) : ∃ x : Fin N, x ∈ L ∧ sig x = s.val := by
    have hsU : s.val ∈ U := (Finset.mem_inter.mp s.property).1
    rcases Finset.mem_image.mp hsU with ⟨x, hx, hxs⟩
    exact ⟨x, hx, hxs⟩
  have hrightWitness (s : HS) : ∃ y : Fin N, y ∈ R ∧ sig y = s.val := by
    have hsV : s.val ∈ V := (Finset.mem_inter.mp s.property).2
    rcases Finset.mem_image.mp hsV with ⟨y, hy, hys⟩
    exact ⟨y, hy, hys⟩
  let x : HS → Fin N := fun s => Classical.choose (hleftWitness s)
  let y : HS → Fin N := fun s => Classical.choose (hrightWitness s)
  have hx (s : HS) : x s ∈ L ∧ sig (x s) = s.val := Classical.choose_spec (hleftWitness s)
  have hy (s : HS) : y s ∈ R ∧ sig (y s) = s.val := Classical.choose_spec (hrightWitness s)
  let edge : HS → Fin N × Fin N := fun s => (x s, y s)
  have hxyne (s : HS) : x s ≠ y s := by
    intro heq
    have hxt : side (x s) = true := by simpa [L] using (hx s).1
    have hyf : side (y s) = false := by simpa [R] using (hy s).1
    rw [heq] at hxt
    rw [hyf] at hxt
    cases hxt
  have horder (s : HS) : x s < y s := by
    rcases lt_trichotomy (x s) (y s) with hlt | heq | hgt
    · exact hlt
    · exact False.elim (hxyne s heq)
    · have hsig : sig (y s) = sig (x s) := (hy s).2.trans (hx s).2.symm
      have hlabel := sampled_signature_forces_label hn a hNZ hWAR hWAL c hgt
        (by simpa [sig] using hsig)
      have hfalse : side (x s) = false := by
        dsimp [side]
        simpa [M, hlabel] using (bstar_right M N a hNZ hWAR' hM hgt).1
      have htrue : side (x s) = true := by simpa [L] using (hx s).1
      rw [hfalse] at htrue
      cases htrue
  have hlabelEdge (s : HS) : a (x s) (y s) = c :=
    sampled_signature_forces_label hn a hNZ hWAR hWAL c (horder s)
      (by simpa [sig] using (hx s).2.trans (hy s).2.symm)
  have hsep (s t : HS) (hst : s ≠ t) :
      x s ≠ x t ∧ x s ≠ y t ∧ y s ≠ x t ∧ y s ≠ y t := by
    have hval : s.val ≠ t.val := by
      intro hv
      exact hst (Subtype.ext hv)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq
      apply hval
      calc
        s.val = sig (x s) := (hx s).2.symm
        _ = sig (x t) := congrArg sig heq
        _ = t.val := (hx t).2
    · intro heq
      apply hval
      calc
        s.val = sig (x s) := (hx s).2.symm
        _ = sig (y t) := congrArg sig heq
        _ = t.val := (hy t).2
    · intro heq
      apply hval
      calc
        s.val = sig (y s) := (hy s).2.symm
        _ = sig (x t) := congrArg sig heq
        _ = t.val := (hx t).2
    · intro heq
      apply hval
      calc
        s.val = sig (y s) := (hy s).2.symm
        _ = sig (y t) := congrArg sig heq
        _ = t.val := (hy t).2
  have hedgeInj : Function.Injective edge := by
    intro s t hst
    apply Subtype.ext
    have hfirst : x s = x t := by simpa [edge] using congrArg Prod.fst hst
    calc
      s.val = sig (x s) := (hx s).2.symm
      _ = sig (x t) := congrArg sig hfirst
      _ = t.val := (hx t).2
  let E : Finset (Fin N × Fin N) := Finset.univ.image edge
  have hEcard : E.card = H.card := by
    dsimp [E]
    calc
      (Finset.univ.image edge).card = (Finset.univ : Finset HS).card := by
        apply Finset.card_image_of_injOn
        intro s _ t _ hst
        exact hedgeInj hst
      _ = H.card := by simp [HS]
  have hElabel : ∀ e ∈ E, e.1 < e.2 ∧ a e.1 e.2 = c := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩
    exact ⟨horder s, hlabelEdge s⟩
  have hEsig : ∀ e ∈ E, sampledSig a c e.1 = sampledSig a c e.2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩
    exact (hx s).2.trans (hy s).2.symm
  have hEmatching : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
    intro e₁ h₁ e₂ h₂ hne
    rcases Finset.mem_image.mp h₁ with ⟨s, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨t, _, rfl⟩
    have hst : s ≠ t := by
      intro h
      subst t
      exact hne rfl
    exact hsep s t hst
  have hEbound : N - 2 ^ (n - 1) ≤ E.card := by omega
  exact ⟨E, hEbound, hElabel, hEsig, hEmatching⟩

end SendovH3Local.Parent

/-!
A standalone proof draft for the ordered-label combinatorics of Sendov H2.
This source was transcribed from the linked ChatGPT thread and is being checked
in the pinned Lean environment. The only assumptions about the upper triangle
are the indicated TB and NZ hypotheses.
-/

namespace SendovH3LocalThreshold

variable {N M : ℕ}

abbrev Lab (N M : ℕ) := Fin N → Fin N → Fin M

def TB (a : Lab N M) : Prop :=
  ∀ i j k, i < j → j < k →
    ((a i j).val ≤ (a i k).val ∧ (a i k).val ≤ (a j k).val) ∨
    ((a j k).val ≤ (a i k).val ∧ (a i k).val ≤ (a i j).val)

def NZ (a : Lab N M) : Prop :=
  ∀ i j k, i < j → j < k →
    (a i j).val + 2 ≤ (a j k).val ∨ (a j k).val + 2 ≤ (a i j).val

def Before (a : Lab N M) (t : ℕ) (x y : Fin N) : Prop :=
  (x < y ∧ t ≤ (a x y).val) ∨
  (y < x ∧ (a y x).val < t)

theorem before_irrefl (a : Lab N M) (t : ℕ) (x : Fin N) :
    ¬ Before a t x x := by simp [Before]

theorem before_asymm {a : Lab N M} {t : ℕ} {x y : Fin N}
    (h : Before a t x y) : ¬ Before a t y x := by
  intro h'
  rcases h with ⟨xy, lo⟩ | ⟨yx, hi⟩ <;>
    rcases h' with ⟨yx', lo'⟩ | ⟨xy', hi'⟩ <;> omega

theorem before_total {a : Lab N M} {t : ℕ} {x y : Fin N} (hne : x ≠ y) :
    Before a t x y ∨ Before a t y x := by
  rcases lt_or_gt_of_ne hne with h | h
  · by_cases ht : t ≤ (a x y).val
    · exact Or.inl (Or.inl ⟨h, ht⟩)
    · exact Or.inr (Or.inr ⟨h, lt_of_not_ge ht⟩)
  · by_cases ht : t ≤ (a y x).val
    · exact Or.inr (Or.inl ⟨h, ht⟩)
    · exact Or.inl (Or.inr ⟨h, lt_of_not_ge ht⟩)

theorem before_trans {a : Lab N M} (hTB : TB a) {t : ℕ} {x y z : Fin N}
    (hxy : Before a t x y) (hyz : Before a t y z) : Before a t x z := by
  rcases hxy with ⟨xy, h₁⟩ | ⟨yx, h₁⟩ <;>
    rcases hyz with ⟨yz, h₂⟩ | ⟨zy, h₂⟩
  · refine Or.inl ⟨lt_trans xy yz, ?_⟩
    rcases hTB x y z xy yz with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> omega
  · rcases lt_trichotomy x z with xz | eq | zx
    · refine Or.inl ⟨xz, ?_⟩
      rcases hTB x z y xz zy with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> omega
    · subst z
      omega
    · refine Or.inr ⟨zx, ?_⟩
      rcases hTB z x y zx xy with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> omega
  · rcases lt_trichotomy x z with xz | eq | zx
    · refine Or.inl ⟨xz, ?_⟩
      rcases hTB y x z yx xz with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> omega
    · subst z
      omega
    · refine Or.inr ⟨zx, ?_⟩
      rcases hTB y z x yz zx with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> omega
  · refine Or.inr ⟨lt_trans zy yx, ?_⟩
    rcases hTB z y x zy yx with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> omega

theorem threshold_strict_total_order {a : Lab N M} (hTB : TB a) (t : ℕ) :
    IsStrictTotalOrder (Fin N) (Before a t) where
  irrefl := before_irrefl a t
  trans := fun _ _ _ => before_trans hTB
  trichotomous := by
    intro x y hxy hyx
    by_contra hne
    exact (before_total (a := a) (t := t) hne).elim hxy hyx

/-- A wrapper lets us sort vertices by `Before` without replacing the usual
numeric order on the index type `Fin N`. -/
structure ThresholdVertex (N : ℕ) where
  val : Fin N
  deriving DecidableEq, Fintype

private def beforeVertex (a : Lab N M) (t : ℕ) (x y : ThresholdVertex N) : Prop :=
  Before a t x.val y.val

private def thresholdVertexEquiv (N : ℕ) : ThresholdVertex N ≃ Fin N where
  toFun := ThresholdVertex.val
  invFun := fun x => ⟨x⟩
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; rfl

/-- Enumerate the vertices increasingly in the strict total order cut at `t`.
This is the global rank reindexing used by the cyclic-cut transport. -/
theorem threshold_order_enum {a : Lab N M} (hTB : TB a) (t : ℕ) :
    ∃ e : Fin N ≃ Fin N, ∀ i j, i < j ↔ Before a t (e i) (e j) := by
  classical
  let r : ThresholdVertex N → ThresholdVertex N → Prop := beforeVertex a t
  letI : DecidableRel r := Classical.decRel r
  haveI : IsStrictTotalOrder (ThresholdVertex N) r := {
    irrefl := by
      intro x
      exact before_irrefl a t x.val
    trans := by
      intro x y z hxy hyz
      exact before_trans hTB hxy hyz
    trichotomous := by
      intro x y hxy hyx
      by_contra hne
      have hval : x.val ≠ y.val := by
        intro he
        apply hne
        cases x with
        | mk x => cases y with | mk y => simp_all
      exact (before_total (a := a) (t := t) hval).elim hxy hyx
  }
  letI : LinearOrder (ThresholdVertex N) := linearOrderOfSTO r
  let s : Finset (ThresholdVertex N) := Finset.univ
  have hs : s.card = N := by
    calc
      s.card = Fintype.card (ThresholdVertex N) := Finset.card_univ
      _ = Fintype.card (Fin N) := Fintype.card_congr (thresholdVertexEquiv N)
      _ = N := Fintype.card_fin N
  let oi : Fin N ≃o {x : ThresholdVertex N // x ∈ s} := s.orderIsoOfFin hs
  let e : Fin N ≃ Fin N :=
    oi.toEquiv.trans (Equiv.subtypeUnivEquiv (fun x : ThresholdVertex N => Finset.mem_univ x)) |>.trans
      (thresholdVertexEquiv N)
  refine ⟨e, ?_⟩
  intro i j
  have horder : i < j ↔ oi i < oi j := oi.lt_iff_lt.symm
  change i < j ↔ Before a t (e i) (e j)
  change i < j ↔ r (oi i).val (oi j).val at horder
  simpa [r, beforeVertex, e, Equiv.trans_apply, thresholdVertexEquiv] using horder


def EdgeAt (a : Lab N M) (c : Fin M) (x y : Fin N) : Prop :=
  x < y ∧ a x y = c

theorem flip_iff {a : Lab N M} {c : Fin M} {x y : Fin N} :
    (Before a c.val x y ∧ Before a (c.val + 1) y x) ↔ EdgeAt a c x y := by
  constructor
  · rintro ⟨h, h'⟩
    rcases h with ⟨xy, lo⟩ | ⟨yx, hi⟩ <;>
      rcases h' with ⟨yx', lo'⟩ | ⟨xy', hi'⟩
    · exact False.elim (lt_asymm xy yx')
    · exact ⟨xy, Fin.ext (by omega)⟩
    · exact False.elim (by omega)
    · exact False.elim (lt_asymm yx xy')
  · rintro ⟨xy, col⟩
    exact ⟨Or.inl ⟨xy, by simp [col]⟩, Or.inr ⟨xy, by simp [col]⟩⟩

theorem before_succ_of_no_forward_edge {a : Lab N M} {c : Fin M} {x y : Fin N}
    (h : Before a c.val x y) (hno : ¬ EdgeAt a c x y) :
    Before a (c.val + 1) x y := by
  have hne : x ≠ y := by
    intro heq
    subst y
    exact before_irrefl a c.val x h
  rcases before_total (a := a) (t := c.val + 1) hne with same | back
  · exact same
  · exact (hno (flip_iff.mp ⟨h, back⟩)).elim

theorem no_chain {a : Lab N M} (hNZ : NZ a) {c : Fin M} {x y z : Fin N}
    (hxy : EdgeAt a c x y) (hyz : EdgeAt a c y z) : False := by
  have bad := hNZ x y z hxy.1 hyz.1
  rw [hxy.2, hyz.2] at bad
  omega

/- An inversion of (p,h) and (q,k) has p before q and k before h. -/
theorem inversion_rectangle {a : Lab N M} (hTB : TB a) (hNZ : NZ a)
    {c : Fin M} {p h q k : Fin N}
    (ep : EdgeAt a c p h) (eq : EdgeAt a c q k)
    (tails : Before a c.val p q) (heads : Before a c.val k h) :
    EdgeAt a c p k ∧ EdgeAt a c q h := by
  have tails' := before_succ_of_no_forward_edge (c := c) tails (fun bad => no_chain hNZ bad eq)
  have heads' := before_succ_of_no_forward_edge (c := c) heads (fun bad => no_chain hNZ eq bad)
  have pflip := flip_iff.mpr ep
  have qflip := flip_iff.mpr eq
  constructor
  · exact flip_iff.mp ⟨before_trans hTB tails qflip.1, before_trans hTB heads' pflip.2⟩
  · exact flip_iff.mp ⟨before_trans hTB qflip.1 heads, before_trans hTB pflip.2 tails'⟩

/-- If `x ≺ z ≺ y` in the threshold order, and `(x,y)` and `(z,w)` are
both label-`c` edges oriented forward in that order, then the middle
cross-edge `(z,y)` also has label `c`. NZ excludes `(x,z)`, and persistence
of the other two order relations would otherwise contradict the flip at
`(x,y)`. -/
theorem interleaving_rectangle_middle_edge {a : Lab N M} (hTB : TB a) (hNZ : NZ a)
    {c : Fin M} {x z y w : Fin N}
    (hxz : Before a c.val x z) (hzy : Before a c.val z y)
    (hxy : EdgeAt a c x y) (hzw : EdgeAt a c z w) :
    EdgeAt a c z y := by
  have hno_xz : ¬ EdgeAt a c x z := by
    intro hxzEdge
    exact no_chain hNZ hxzEdge hzw
  by_contra hno_zy
  have hxz_next := before_succ_of_no_forward_edge hxz hno_xz
  have hzy_next := before_succ_of_no_forward_edge hzy hno_zy
  have hxy_flip := flip_iff.mpr hxy
  have hxy_next := before_trans hTB (before_trans hTB hxz_next hzy_next) hxy_flip.2
  exact before_irrefl a (c.val + 1) x hxy_next


noncomputable def colorPairs (a : Lab N M) (c : Fin M) :
    Finset (Fin N × Fin N) := by
  classical
  exact Finset.univ.filter fun e => EdgeAt a c e.1 e.2

noncomputable def inversionPairs {ι : Type*} [Fintype ι]
    (a : Lab N M) (c : Fin M) (tail head : ι → Fin N) :
    Finset (ι × ι) := by
  classical
  exact Finset.univ.filter fun p =>
    Before a c.val (tail p.1) (tail p.2) ∧ Before a c.val (head p.2) (head p.1)

@[simp] theorem mem_colorPairs {a : Lab N M} {c : Fin M} {x y : Fin N} :
    (x, y) ∈ colorPairs a c ↔ EdgeAt a c x y := by
  classical
  simp [colorPairs]

@[simp] theorem mem_inversionPairs {ι : Type*} [Fintype ι]
    {a : Lab N M} {c : Fin M} {tail head : ι → Fin N} {i j : ι} :
    (i, j) ∈ inversionPairs a c tail head ↔
      Before a c.val (tail i) (tail j) ∧ Before a c.val (head j) (head i) := by
  classical
  simp [inversionPairs]

theorem owner_count {ι V : Type*} [Fintype ι] [Fintype V]
    (J : Finset (ι × ι)) (C : Finset (V × V))
    (tail head : ι → V)
    (htail : Function.Injective tail) (hhead : Function.Injective head)
    (hJanti : ∀ i j : ι, (i, j) ∈ J → (j, i) ∉ J)
    (hmatch : ∀ i : ι, (tail i, head i) ∈ C)
    (hcross : ∀ i j : ι, (i, j) ∈ J →
      (tail i, head j) ∈ C ∧ (tail j, head i) ∈ C) :
    Fintype.card ι + 2 * J.card ≤ C.card := by
  classical
  let own : ι ⊕ (↥J ⊕ ↥J) → ι × ι :=
    Sum.elim (fun i => (i, i))
      (Sum.elim (fun e : ↥J => e.val)
        (fun e : ↥J => (e.val.2, e.val.1)))
  let decode : ι × ι → ι ⊕ (↥J ⊕ ↥J) := fun p =>
    if h : p ∈ J then Sum.inr (Sum.inl ⟨p, h⟩)
    else if h' : (p.2, p.1) ∈ J then
      Sum.inr (Sum.inr ⟨(p.2, p.1), h'⟩)
    else Sum.inl p.1
  have hdiag (i : ι) : (i, i) ∉ J :=
    fun hi => hJanti i i hi hi
  have hleft : Function.LeftInverse decode own := by
    intro t
    rcases t with i | (e | e)
    · simp [own, decode, hdiag i]
    · rcases e with ⟨⟨i, j⟩, hij⟩
      simp [own, decode, hij]
    · rcases e with ⟨⟨i, j⟩, hij⟩
      simp [own, decode, hij, hJanti i j hij]
  let put : ι ⊕ (↥J ⊕ ↥J) → ↥C := fun t =>
    ⟨(tail (own t).1, head (own t).2), by
      rcases t with i | (e | e)
      · exact hmatch i
      · exact (hcross e.val.1 e.val.2 e.property).1
      · exact (hcross e.val.1 e.val.2 e.property).2⟩
  have hput : Function.Injective put := by
    intro x y h
    have hp : (put x).val = (put y).val := congrArg Subtype.val h
    have ht : tail (own x).1 = tail (own y).1 := congrArg Prod.fst hp
    have hh : head (own x).2 = head (own y).2 := congrArg Prod.snd hp
    exact hleft.injective (Prod.ext (htail ht) (hhead hh))
  simpa [Fintype.card_sum, two_mul] using
    (Fintype.card_le_of_injective put hput)

/-- The index type can be the subtype of members of the input matching finset. -/
theorem inversion_bound {ι : Type*} [Fintype ι]
    {a : Lab N M} (hTB : TB a) (hNZ : NZ a) (c : Fin M)
    (tail head : ι → Fin N)
    (htail : Function.Injective tail) (hhead : Function.Injective head)
    (hedge : ∀ i, EdgeAt a c (tail i) (head i)) :
    Fintype.card ι + 2 * (inversionPairs a c tail head).card ≤
      (colorPairs a c).card := by
  apply owner_count (inversionPairs a c tail head) (colorPairs a c)
    tail head htail hhead
  · intro i j hij hji
    exact before_asymm (mem_inversionPairs.mp hij).1 (mem_inversionPairs.mp hji).1
  · intro i
    exact mem_colorPairs.mpr (hedge i)
  · intro i j hij
    obtain ⟨ht, hh⟩ := mem_inversionPairs.mp hij
    obtain ⟨hij', hji'⟩ := inversion_rectangle hTB hNZ (hedge i) (hedge j) ht hh
    exact ⟨mem_colorPairs.mpr hij', mem_colorPairs.mpr hji'⟩

/-- Direct input form for a finset of vertex-disjoint ordered pairs. -/
theorem finset_inversion_bound {a : Lab N M} (hTB : TB a) (hNZ : NZ a)
    (c : Fin M) (E : Finset (Fin N × Fin N))
    (hedge : ∀ e ∈ E, EdgeAt a c e.1 e.2)
    (hdisj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
      Disjoint ({e.1, e.2} : Finset (Fin N)) {f.1, f.2}) :
    E.card + 2 * (inversionPairs a c
      (fun e : ↥E => e.val.1) (fun e : ↥E => e.val.2)).card ≤
      (colorPairs a c).card := by
  classical
  have endpoint_inj (p : Fin N × Fin N → Fin N)
      (hp : ∀ e : Fin N × Fin N, p e ∈ ({e.1, e.2} : Finset (Fin N))) :
      Function.Injective (fun e : ↥E => p e.val) := by
    intro e f eq
    by_contra hne
    have hv : e.val ≠ f.val := fun h => hne (Subtype.ext h)
    have hd := hdisj e.val e.property f.val f.property hv
    have he := hp e.val
    have hf : p e.val ∈ ({f.val.1, f.val.2} : Finset (Fin N)) := by
      change p e.val = p f.val at eq
      rw [eq]
      exact hp f.val
    exact Finset.disjoint_left.mp hd he hf
  have ht := endpoint_inj Prod.fst (by intro e; simp)
  have hh := endpoint_inj Prod.snd (by intro e; simp)
  simpa using inversion_bound hTB hNZ c
    (fun e : ↥E => e.val.1) (fun e : ↥E => e.val.2)
    ht hh (fun e => hedge e.val e.property)


end SendovH3LocalThreshold

namespace SendovH3Local.Parent

def eqBlock6 (i : Fin 40) : ℕ :=
  if i.val < 16 then 0 else if i.val < 24 then 1 else 2

def eqCoord6 (i : Fin 40) : ℕ :=
  if i.val < 16 then i.val else if i.val < 24 then i.val - 16 else i.val - 24

def eqLabelVal6 (i j : Fin 40) : ℕ :=
  if i < j then
    if eqBlock6 i = eqBlock6 j then
      (if eqBlock6 i = 0 then 3 else 4) + 2 * Nat.log2 (eqCoord6 i ^^^ eqCoord6 j)
    else if eqBlock6 i = 0 ∧ eqBlock6 j = 1 then 0
    else if eqBlock6 i = 0 ∧ eqBlock6 j = 2 then 1
    else 2
  else 0

def eqLabel6 (i j : Fin 40) : Fin 11 :=
  ⟨eqLabelVal6 i j % 11, Nat.mod_lt _ (by decide)⟩

noncomputable def eqSig6 (c : Fin 11) (j : Fin 40) : Fin 5 → Bool := sampledSig (n := 6) eqLabel6 c j

example : eqLabel6 0 39 = 1 := by decide

example : eqLabel6 0 24 = 1 := by decide
theorem equality_family_label_one_does_not_force_equal_signature :
    eqLabel6 0 24 = 1 ∧ eqSig6 1 0 ≠ eqSig6 1 24 := by decide


/-- In the archived 40-vertex equality family, overlapping canonical
sampled-signature matching edges can have a connecting edge labelled `c+2`.
This refutes the proposed local claim that the connecting label must be `c+1`.
-/
theorem equality_family_wedge_connecting_label_c_plus_two :
    eqLabel6 0 1 = 3 ∧ eqSig6 3 0 = eqSig6 3 1 ∧
    eqLabel6 0 2 = 5 ∧ eqSig6 5 0 = eqSig6 5 2 ∧
    eqLabel6 1 2 = 5 := by decide

/-- In the same equality family, the connecting edge can instead have
the lower spoke's label `c`; side-injectivity cannot exclude this case either.
-/
theorem equality_family_wedge_connecting_label_c :
    eqLabel6 16 24 = 2 ∧ eqSig6 2 16 = eqSig6 2 24 ∧
    eqLabel6 16 17 = 4 ∧ eqSig6 4 16 = eqSig6 4 17 ∧
    eqLabel6 17 24 = 2 := by decide

set_option maxHeartbeats 0 in
theorem equality_family_eqLabel6_satisfies_H2_hypotheses :
    (∀ i j k : Fin 40, i < j → j < k →
      (eqLabel6 i j ≤ eqLabel6 i k ∧ eqLabel6 i k ≤ eqLabel6 j k) ∨
      (eqLabel6 j k ≤ eqLabel6 i k ∧ eqLabel6 i k ≤ eqLabel6 i j)) ∧
    (∀ i j k : Fin 40, i < j → j < k →
      (eqLabel6 i j : ℕ) + 2 ≤ eqLabel6 j k ∨
      (eqLabel6 j k : ℕ) + 2 ≤ eqLabel6 i j) ∧
    (∀ j k₁ k₂ : Fin 40, j < k₁ → j < k₂ →
      ¬((eqLabel6 j k₁ : ℕ) = 0 ∧ (eqLabel6 j k₂ : ℕ) = 10)) ∧
    (∀ i₁ i₂ j : Fin 40, i₁ < j → i₂ < j →
      ¬((eqLabel6 i₁ j : ℕ) = 0 ∧ (eqLabel6 i₂ j : ℕ) = 10)) := by decide


/-- The exact n=6, N=40 equality labeling has a vertex in two adjacent
canonical sampled-signature matchings. Thus adjacent matching supports need
not be disjoint, even when all four H2 hypotheses hold. -/
theorem equality_family_adjacent_matching_overlap :
    eqLabel6 1 17 = 0 ∧ eqSig6 0 1 = eqSig6 0 17 ∧
    eqLabel6 1 32 = 1 ∧ eqSig6 1 1 = eqSig6 1 32 ∧
    bstar 11 40 eqLabel6 1 0 = true ∧
    bstar 11 40 eqLabel6 17 0 = false ∧
    bstar 11 40 eqLabel6 1 1 = true ∧
    bstar 11 40 eqLabel6 32 1 = false := by decide


/-! ### A local weighted-charge fact for equal sampled signatures

For a matched pair at color `c`, `bstar_left/right` give opposite equal
bits at `c` and `c+1`; equality of sampled signatures gives a common bit at
`c+2`. If the two vertices have the same total transition count, then the
three-transition windows around `c` have equal totals once the common
signature transitions are canceled. The following Boolean calculation is
the resulting charge identity: the pair's charges add to exactly two.
This is only the local pair calculation; the transition-count decomposition
and the global H2 bound are separate obligations.
-/

private def sendovFlip (x y : Bool) : ℕ := if x = y then 0 else 1

private def sendovSlotCharge (p q : Bool) : ℕ :=
  2 - (sendovFlip p true + sendovFlip true q)

private theorem matched_pair_slot_charge (p₁ p₂ q : Bool)
    (hlocal : sendovFlip p₁ true + sendovFlip true q =
      sendovFlip p₂ false + sendovFlip false q) :
    sendovSlotCharge p₁ q + sendovSlotCharge p₂ q = 2 := by
  cases p₁ <;> cases p₂ <;> cases q <;>
    simp [sendovFlip, sendovSlotCharge] at hlocal ⊢


private noncomputable def bstarSampledChangeCount {n N : ℕ}
    (a : Fin N → Fin N → Fin (2 * n - 1)) (c : Fin (2 * n - 1))
    (j : Fin N) : ℕ :=
  ∑ k ∈ Finset.range (n - 2),
    sendovFlip (bstar (2 * n - 1) N a j (c.val + 2 + 2 * k))
      (bstar (2 * n - 1) N a j (c.val + 4 + 2 * k))

private noncomputable def bstarFullTransitionCount {n N : ℕ}
    (a : Fin N → Fin N → Fin (2 * n - 1)) (j : Fin N) : ℕ :=
  ∑ i ∈ Finset.range (2 * n - 1),
    sendovFlip (bstar (2 * n - 1) N a j i)
      (bstar (2 * n - 1) N a j (i + 1))

/-- The compiled abstract transition-window identity instantiated on the
actual `bstar` words and `sampledSig` indexing used by the H2 construction. -/
theorem bstar_sampled_transition_period_identity {n N : ℕ}
    (hn : 4 ≤ n) (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (j : Fin N) (c : Fin (2 * n - 1)) :
    bstarSampledChangeCount a c j +
        sendovFlip (bstar (2 * n - 1) N a j (c.val + (2 * n - 1) - 1))
          (bstar (2 * n - 1) N a j (c.val + (2 * n - 1))) +
        sendovFlip (bstar (2 * n - 1) N a j c.val)
          (bstar (2 * n - 1) N a j (c.val + 1)) +
        sendovFlip (bstar (2 * n - 1) N a j (c.val + 1))
          (bstar (2 * n - 1) N a j (c.val + 2)) =
      bstarFullTransitionCount a j := by
  let M : ℕ := 2 * n - 1
  have hM : 0 < M := by dsimp [M]; omega
  have hMsub : M - 1 = 2 * n - 2 := by dsimp [M]; omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
    intro j k₁ k₂ hj₁ hj₂ h
    apply hWAR j k₁ k₂ hj₁ hj₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
    intro i₁ i₂ j hi₁ hi₂ h
    apply hWAL i₁ i₂ j hi₁ hi₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hAnti := bstar_antipodal M N a hNZ hWAR' hWAL' hM j
  have hNo : ∀ t, bstar M N a j t ≠ bstar M N a j (t + 1) →
      bstar M N a j (t + 1) = bstar M N a j (t + 2) := by
    intro t ht
    exact bstar_no_island M N a hNZ hWAR' hWAL' (by omega) j t ht
  have h := SendovTransitionSlotIdentity.sampled_transition_period_identity
    hn (bstar M N a j) hAnti hNo c.val
  have hidx₁ : c.val + (2 * n - 1) - 1 + 1 = c.val + (2 * n - 1) := by omega
  have hidx₂ : c.val + 1 + 1 = c.val + 2 := by omega
  simpa [M, bstarSampledChangeCount, bstarFullTransitionCount, sendovFlip,
    SendovTransitionSlotIdentity.sampledChanges, SendovTransitionSlotIdentity.flip,
    hidx₁, hidx₂] using h


/-- Each actual `bstar` word has at most `n - 1` transitions in one
antipodal period: its transitions are cyclically nonadjacent in a period of
length `2*n-1`. -/
theorem bstar_full_transition_count_bound {n N : ℕ}
    (hn : 4 ≤ n) (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (j : Fin N) : bstarFullTransitionCount a j ≤ n - 1 := by
  let M := 2 * n - 1
  have hM : 0 < M := by dsimp [M]; omega
  have hMsub : M - 1 = 2 * n - 2 := by dsimp [M]; omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
    intro j k₁ k₂ hj₁ hj₂ h
    apply hWAR j k₁ k₂ hj₁ hj₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
    intro i₁ i₂ j hi₁ hi₂ h
    apply hWAL i₁ i₂ j hi₁ hi₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hAnti := bstar_antipodal M N a hNZ hWAR' hWAL' hM j
  have hNo : ∀ t, bstar M N a j t ≠ bstar M N a j (t + 1) →
      bstar M N a j (t + 1) = bstar M N a j (t + 2) := by
    intro t ht
    exact bstar_no_island M N a hNZ hWAR' hWAL' (by omega) j t ht
  have hPeriod : ∀ t,
      SendovTransitionSlotIdentity.flip (bstar M N a j) (t + M) =
        SendovTransitionSlotIdentity.flip (bstar M N a j) t := by
    intro t
    have hidx : t + M + 1 = (t + 1) + M := by omega
    rw [SendovTransitionSlotIdentity.flip,
      SendovTransitionSlotIdentity.flip, hidx, hAnti t, hAnti (t + 1)]
    simp
  have hNoAdjacent :=
    SendovTransitionSlotIdentity.no_adjacent_of_no_island (bstar M N a j) hNo
  have hbudget :=
    SendovTransitionSlotIdentity.transition_count_le_half_period
      (M := M) (bstar M N a j) hPeriod hNoAdjacent
  have hcount : 2 * bstarFullTransitionCount a j ≤ 2 * n - 1 := by
    simpa [M, bstarFullTransitionCount, sendovFlip,
      SendovTransitionSlotIdentity.flip] using hbudget
  omega


private lemma sendovFlip_complementary_ends (x q : Bool) :
    sendovFlip q x + sendovFlip q (!x) = 1 := by
  cases q <;> cases x <;> decide

private lemma sendovFlip_complementary_starts (x q : Bool) :
    sendovFlip x q + sendovFlip (!x) q = 1 := by
  cases x <;> cases q <;> decide

/-- For an edge whose endpoints have the same sampled signature, the two
endpoint words together contribute two transitions outside the shared sampled
windows: one at the cyclic predecessor and one just after the edge. The two
sampled transition counts agree, so their full-period transition counts sum
to twice that common count plus two. This is a local matching identity, not a
bound on how many such edges there can be. -/
theorem matched_pair_transition_balance {n N : ℕ}
    (hn : 4 ≤ n) (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (c : Fin (2 * n - 1)) {i j : Fin N} (hij : i < j)
    (hedge : a i j = c) (hsig : sampledSig a c i = sampledSig a c j) :
    bstarFullTransitionCount a i + bstarFullTransitionCount a j =
      2 * bstarSampledChangeCount a c i + 2 := by
  classical
  let M := 2 * n - 1
  have hM : 0 < M := by dsimp [M]; omega
  have hMsub : M - 1 = 2 * n - 2 := by dsimp [M]; omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
    intro j k₁ k₂ hj₁ hj₂ h
    apply hWAR j k₁ k₂ hj₁ hj₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
    intro i₁ i₂ j hi₁ hi₂ h
    apply hWAL i₁ i₂ j hi₁ hi₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hsample : bstarSampledChangeCount a c i =
      bstarSampledChangeCount a c j := by
    unfold bstarSampledChangeCount
    apply Finset.sum_congr rfl
    intro k hk
    have hklt : k < n - 2 := Finset.mem_range.mp hk
    have hb₀ : bstar M N a i (c.val + 2 + 2 * k) =
        bstar M N a j (c.val + 2 + 2 * k) := by
      simpa [sampledSig, M] using
        congrFun hsig (⟨k, by omega⟩ : Fin (n - 1))
    have hb₁ : bstar M N a i (c.val + 4 + 2 * k) =
        bstar M N a j (c.val + 4 + 2 * k) := by
      have h := congrFun hsig (⟨k + 1, by omega⟩ : Fin (n - 1))
      have hidx : c.val + 2 + 2 * (k + 1) = c.val + 4 + 2 * k := by omega
      simpa [sampledSig, M, hidx] using h
    change sendovFlip (bstar M N a i (c.val + 2 + 2 * k))
      (bstar M N a i (c.val + 4 + 2 * k)) =
      sendovFlip (bstar M N a j (c.val + 2 + 2 * k))
        (bstar M N a j (c.val + 4 + 2 * k))
    simp [sendovFlip, hb₀, hb₁]
  have hI := bstar_left M N a hNZ hWAL' hM hij
  have hJ := bstar_right M N a hNZ hWAR' hM hij
  have hI₀ : bstar M N a i c.val = true := by simpa [M, hedge] using hI.1
  have hI₁ : bstar M N a i (c.val + 1) = true := by simpa [M, hedge] using hI.2
  have hJ₀ : bstar M N a j c.val = false := by simpa [M, hedge] using hJ.1
  have hJ₁ : bstar M N a j (c.val + 1) = false := by simpa [M, hedge] using hJ.2
  have hAntiI := bstar_antipodal M N a hNZ hWAR' hWAL' hM i c.val
  have hAntiJ := bstar_antipodal M N a hNZ hWAR' hWAL' hM j c.val
  have hIend : bstar M N a i (c.val + M) = false := by
    simpa [hI₀] using hAntiI
  have hJend : bstar M N a j (c.val + M) = true := by
    simpa [hJ₀] using hAntiJ
  have hshared₀ : bstar M N a i (c.val + 2) =
      bstar M N a j (c.val + 2) := by
    simpa [sampledSig, M] using
      congrFun hsig (⟨0, by omega⟩ : Fin (n - 1))
  have hsharedLast : bstar M N a i (c.val + M - 1) =
      bstar M N a j (c.val + M - 1) := by
    have h := congrFun hsig (⟨n - 2, by omega⟩ : Fin (n - 1))
    have hidx : c.val + 2 + 2 * (n - 2) = c.val + M - 1 := by
      dsimp [M]
      omega
    simpa [sampledSig, M, hidx] using h
  have hmiddle :
      sendovFlip (bstar M N a i (c.val + 1)) (bstar M N a i (c.val + 2)) +
      sendovFlip (bstar M N a j (c.val + 1)) (bstar M N a j (c.val + 2)) = 1 := by
    rw [hI₁, hJ₁, hshared₀]
    exact sendovFlip_complementary_starts true (bstar M N a j (c.val + 2))
  have hpred :
      sendovFlip (bstar M N a i (c.val + M - 1)) (bstar M N a i (c.val + M)) +
      sendovFlip (bstar M N a j (c.val + M - 1)) (bstar M N a j (c.val + M)) = 1 := by
    rw [hsharedLast, hIend, hJend]
    exact sendovFlip_complementary_ends false
      (bstar M N a j (c.val + M - 1))
  have hfullI := bstar_sampled_transition_period_identity hn a hNZ hWAR hWAL i c
  have hfullJ := bstar_sampled_transition_period_identity hn a hNZ hWAR hWAL j c
  have hzeroI : sendovFlip (bstar M N a i c.val)
      (bstar M N a i (c.val + 1)) = 0 := by simp [sendovFlip, hI₀, hI₁]
  have hzeroJ : sendovFlip (bstar M N a j c.val)
      (bstar M N a j (c.val + 1)) = 0 := by simp [sendovFlip, hJ₀, hJ₁]
  calc
    bstarFullTransitionCount a i + bstarFullTransitionCount a j =
        (bstarSampledChangeCount a c i +
          sendovFlip (bstar M N a i (c.val + M - 1)) (bstar M N a i (c.val + M)) +
          sendovFlip (bstar M N a i c.val) (bstar M N a i (c.val + 1)) +
          sendovFlip (bstar M N a i (c.val + 1)) (bstar M N a i (c.val + 2))) +
        (bstarSampledChangeCount a c j +
          sendovFlip (bstar M N a j (c.val + M - 1)) (bstar M N a j (c.val + M)) +
          sendovFlip (bstar M N a j c.val) (bstar M N a j (c.val + 1)) +
          sendovFlip (bstar M N a j (c.val + 1)) (bstar M N a j (c.val + 2))) := by
      rw [← hfullI, ← hfullJ]
    _ = 2 * bstarSampledChangeCount a c i + 2 := by
      rw [hsample]
      omega


/-- The transition budget bounds the sampled-change count of any matched
signature. The equality-family examples do not contradict this local bound;
it does not count the number of matched signatures. -/
theorem matched_pair_sampled_change_bound {n N : ℕ}
    (hn : 4 ≤ n) (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (c : Fin (2 * n - 1)) {i j : Fin N} (hij : i < j)
    (hedge : a i j = c) (hsig : sampledSig a c i = sampledSig a c j) :
    bstarSampledChangeCount a c i + 1 ≤ n - 1 := by
  have hpair := matched_pair_transition_balance hn a hNZ hWAR hWAL c hij hedge hsig
  have hi := bstar_full_transition_count_bound hn a hNZ hWAR hWAL i
  have hj := bstar_full_transition_count_bound hn a hNZ hWAR hWAL j
  omega


/-! ### Forced event directions respect the vertex order

An event `11` versus `00` at some label is a necessary endpoint pattern
for the actual edge label. If that event occurs only in one orientation
across all labels, the total vertex order must use that orientation. This
turns a forced directed cycle in a proposed word family into a contradiction.
-/

private def bstarEvent {M N : ℕ} (a : Fin N → Fin N → Fin M)
    (i j : Fin N) (c : Fin M) : Prop :=
  bstar M N a i c.val = true ∧ bstar M N a i (c.val + 1) = true ∧
  bstar M N a j c.val = false ∧ bstar M N a j (c.val + 1) = false

private def sendovFourTB {M : ℕ} (x y z u v w : Fin M) : Prop :=
  (((x ≤ u ∧ u ≤ y) ∨ (y ≤ u ∧ u ≤ x)) ∧
   ((y ≤ w ∧ w ≤ z) ∨ (z ≤ w ∧ w ≤ y)) ∧
   ((x ≤ v ∧ v ≤ w) ∨ (w ≤ v ∧ v ≤ x)) ∧
   ((u ≤ v ∧ v ≤ z) ∨ (z ≤ v ∧ v ≤ u)))

private def sendovFourNZ {M : ℕ} (x y z u v w : Fin M) : Prop :=
  (((x.val : ℕ) + 2 ≤ y.val ∨ (y.val : ℕ) + 2 ≤ x.val) ∧
   ((y.val : ℕ) + 2 ≤ z.val ∨ (z.val : ℕ) + 2 ≤ y.val) ∧
   ((x.val : ℕ) + 2 ≤ w.val ∨ (w.val : ℕ) + 2 ≤ x.val) ∧
   ((u.val : ℕ) + 2 ≤ z.val ∨ (z.val : ℕ) + 2 ≤ u.val))

/-- Soundness of the four-word event-domain test.  In every actual labeling,
an ordered four-tuple supplies six labels from the corresponding directed
`bstar` event domains.  Those same labels satisfy TB and NZ on all four
increasing triples.  Thus an exhaustive finite check that these six domains
have no such assignment is a valid local obstruction. -/
private theorem bstar_ordered_four_vertex_event_assignment {n N : ℕ}
    (hn : 4 ≤ n)
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨
      (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    {i j k l : Fin N} (hij : i < j) (hjk : j < k) (hkl : k < l) :
    ∃ x y z u v w : Fin (2 * n - 1),
      bstarEvent a i j x ∧ bstarEvent a j k y ∧
      bstarEvent a k l z ∧ bstarEvent a i k u ∧
      bstarEvent a i l v ∧ bstarEvent a j l w ∧
      sendovFourTB x y z u v w ∧ sendovFourNZ x y z u v w := by
  have hM : 0 < 2 * n - 1 := by omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = (2 * n - 1) - 1) := by
    intro j k₁ k₂ hj₁ hj₂ h
    apply hWAR j k₁ k₂ hj₁ hj₂
    exact ⟨h.1, by omega⟩
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = (2 * n - 1) - 1) := by
    intro i₁ i₂ j hi₁ hi₂ h
    apply hWAL i₁ i₂ j hi₁ hi₂
    exact ⟨h.1, by omega⟩
  let x := a i j
  let y := a j k
  let z := a k l
  let u := a i k
  let v := a i l
  let w := a j l
  have hevx : bstarEvent a i j x := by
    have hL := bstar_left (2 * n - 1) N a hNZ hWAL' hM hij
    have hR := bstar_right (2 * n - 1) N a hNZ hWAR' hM hij
    exact ⟨hL.1, hL.2, hR.1, hR.2⟩
  have hevy : bstarEvent a j k y := by
    have hL := bstar_left (2 * n - 1) N a hNZ hWAL' hM hjk
    have hR := bstar_right (2 * n - 1) N a hNZ hWAR' hM hjk
    exact ⟨hL.1, hL.2, hR.1, hR.2⟩
  have hevz : bstarEvent a k l z := by
    have hL := bstar_left (2 * n - 1) N a hNZ hWAL' hM hkl
    have hR := bstar_right (2 * n - 1) N a hNZ hWAR' hM hkl
    exact ⟨hL.1, hL.2, hR.1, hR.2⟩
  have hevu : bstarEvent a i k u := by
    have hik : i < k := lt_trans hij hjk
    have hL := bstar_left (2 * n - 1) N a hNZ hWAL' hM hik
    have hR := bstar_right (2 * n - 1) N a hNZ hWAR' hM hik
    exact ⟨hL.1, hL.2, hR.1, hR.2⟩
  have hevv : bstarEvent a i l v := by
    have hil : i < l := lt_trans (lt_trans hij hjk) hkl
    have hL := bstar_left (2 * n - 1) N a hNZ hWAL' hM hil
    have hR := bstar_right (2 * n - 1) N a hNZ hWAR' hM hil
    exact ⟨hL.1, hL.2, hR.1, hR.2⟩
  have hevw : bstarEvent a j l w := by
    have hjl : j < l := lt_trans hjk hkl
    have hL := bstar_left (2 * n - 1) N a hNZ hWAL' hM hjl
    have hR := bstar_right (2 * n - 1) N a hNZ hWAR' hM hjl
    exact ⟨hL.1, hL.2, hR.1, hR.2⟩
  have hTB₁ := hTB i j k hij hjk
  have hTB₂ := hTB j k l hjk hkl
  have hTB₃ := hTB i j l hij (lt_trans hjk hkl)
  have hTB₄ := hTB i k l (lt_trans hij hjk) hkl
  have hNZ₁ := hNZ i j k hij hjk
  have hNZ₂ := hNZ j k l hjk hkl
  have hNZ₃ := hNZ i j l hij (lt_trans hjk hkl)
  have hNZ₄ := hNZ i k l (lt_trans hij hjk) hkl
  refine ⟨x, y, z, u, v, w, hevx, hevy, hevz, hevu, hevv, hevw, ?_, ?_⟩
  · dsimp [sendovFourTB, x, y, z, u, v, w]
    exact ⟨hTB₁, hTB₂, hTB₃, hTB₄⟩
  · dsimp [sendovFourNZ, x, y, z, u, v, w]
    exact ⟨hNZ₁, hNZ₂, hNZ₃, hNZ₄⟩


/-- For an intermediate vertex `f`, the actual endpoint event on `x--y`
occurs at a label between the two spoke labels. This packages the direct
TB-to-event bridge: the event comes from `bstar_left/right`, while the bracket
comes from TB on `x < f < y`. -/
private theorem bstar_intermediate_edge_event_bracket {n N : ℕ}
    (hn : 4 ≤ n)
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    {x f y : Fin N} (hxf : x < f) (hfy : f < y) :
    bstarEvent a x y (a x y) ∧
      (((a x f).val ≤ (a x y).val ∧ (a x y).val ≤ (a f y).val) ∨
       ((a f y).val ≤ (a x y).val ∧ (a x y).val ≤ (a x f).val)) := by
  have hM : 0 < 2 * n - 1 := by omega
  have hMsub : (2 * n - 1) - 1 = 2 * n - 2 := by omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = (2 * n - 1) - 1) := by
    intro j k₁ k₂ hj₁ hj₂ h
    apply hWAR j k₁ k₂ hj₁ hj₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = (2 * n - 1) - 1) := by
    intro i₁ i₂ j hi₁ hi₂ h
    apply hWAL i₁ i₂ j hi₁ hi₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hL := bstar_left (2 * n - 1) N a hNZ hWAL' hM (lt_trans hxf hfy)
  have hR := bstar_right (2 * n - 1) N a hNZ hWAR' hM (lt_trans hxf hfy)
  have hbracket := hTB x f y hxf hfy
  refine ⟨⟨hL.1, hL.2, hR.1, hR.2⟩, ?_⟩
  rcases hbracket with h | h
  · exact Or.inl ⟨Fin.le_iff_val_le_val.mp h.1, Fin.le_iff_val_le_val.mp h.2⟩
  · exact Or.inr ⟨Fin.le_iff_val_le_val.mp h.1, Fin.le_iff_val_le_val.mp h.2⟩

private def bstarOnlyForward {M N : ℕ} (a : Fin N → Fin N → Fin M)
    (i j : Fin N) : Prop :=
  (∃ c, bstarEvent a i j c) ∧ ∀ c, ¬ bstarEvent a j i c

private theorem bstar_only_forward_respects_order {M N : ℕ}
    (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 0 < M) {i j : Fin N} (h : bstarOnlyForward a i j) : i < j := by
  have hne : i ≠ j := by
    intro hij
    subst j
    rcases h.1 with ⟨c, h₁, h₂, h₃, h₄⟩
    have hfalse : true = false := h₁.symm.trans h₃
    cases hfalse
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hij
  · have hL := bstar_left M N a hNZ hWAL hM hji
    have hR := bstar_right M N a hNZ hWAR hM hji
    have hrev : bstarEvent a j i (a j i) := ⟨hL.1, hL.2, hR.1, hR.2⟩
    exact False.elim (h.2 (a j i) hrev)

/-- A one-way endpoint-event cycle cannot be realized by the ordered
vertices of a Sendov labeling. This is the order obstruction found in the
relaxed n=6, 41-word test; deriving such a cycle from the extremal profile
is still a separate open step. -/
theorem bstar_no_one_way_four_cycle {M N : ℕ}
    (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 0 < M) (x y z w : Fin N)
    (hxy : bstarOnlyForward a x y) (hyz : bstarOnlyForward a y z)
    (hzw : bstarOnlyForward a z w) (hwx : bstarOnlyForward a w x) : False := by
  have hxy' := bstar_only_forward_respects_order a hNZ hWAR hWAL hM hxy
  have hyz' := bstar_only_forward_respects_order a hNZ hWAR hWAL hM hyz
  have hzw' := bstar_only_forward_respects_order a hNZ hWAR hWAL hM hzw
  have hwx' := bstar_only_forward_respects_order a hNZ hWAR hWAL hM hwx
  omega


/-! ### The n=6 one-transition layer for actual `bstar` words

The finite half-word classification in `n6_h1_phase_compatibility.lean`
uses cyclic starts of an 11-one block.  The lemmas below connect that
classification to the actual `bstar` words and their edge events. -/

private def n6ExtendHalf (b : Fin 11 → Bool) (t : Fin 22) : Bool :=
  if h : t.val < 11 then b ⟨t.val, h⟩ else !b ⟨t.val - 11, by omega⟩

private def n6OneBlock (u t : Fin 22) : Bool :=
  decide ((t.val + 22 - u.val) % 22 < 11)

private def n6ExtendHalfAt (b : Fin 11 → Bool) (t : ℕ) : Bool :=
  n6ExtendHalf b ⟨t % 22, Nat.mod_lt _ (by decide)⟩

private def n6TransitionCount (b : Fin 11 → Bool) : ℕ :=
  ∑ i ∈ Finset.range 11,
    if n6ExtendHalfAt b i = n6ExtendHalfAt b (i + 1)
    then 0 else 1

/-- The antipodal extension of an 11-bit half-word with one transition is a
cyclic block of eleven ones. This is the same finite classification used in
the isolated n=6 audit, now stated beside the actual `bstar` definitions. -/
private theorem n6_one_transition_classify :
    ∀ b : Fin 11 → Bool, n6TransitionCount b = 1 →
      ∃ u : Fin 22, ∀ t : Fin 22, n6ExtendHalf b t = n6OneBlock u t := by
  set_option maxRecDepth 10000 in decide

private theorem n6_bstar_extend_half {N : ℕ} (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (j : Fin N) (t : Fin 22) :
    n6ExtendHalf (fun r => bstar 11 N a j r.val) t = bstar 11 N a j t.val := by
  by_cases ht : t.val < 11
  · simp [n6ExtendHalf, ht]
  · simp only [n6ExtendHalf, dif_neg ht]
    have hanti := bstar_antipodal 11 N a hNZ hWAR hWAL (by omega) j (t.val - 11)
    have hidx : t.val - 11 + 11 = t.val := by omega
    rw [hidx] at hanti
    exact hanti.symm

private theorem n6_bstar_extend_half_at {N : ℕ} (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (j : Fin N) {t : ℕ} (ht : t < 22) :
    n6ExtendHalfAt (fun r => bstar 11 N a j r.val) t = bstar 11 N a j t := by
  unfold n6ExtendHalfAt
  have hfin : (⟨t % 22, Nat.mod_lt _ (by decide)⟩ : Fin 22) = ⟨t, ht⟩ := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt ht
  rw [hfin]
  exact n6_bstar_extend_half a hNZ hWAR hWAL j ⟨t, ht⟩

/-- For an actual H2 `bstar` vertex with exactly one transition in its
11-label period, the full antipodal word is one cyclic 11-one block. -/
private theorem n6_actual_one_transition_classify {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (j : Fin N) (hcount : bstarFullTransitionCount (n := 6) a j = 1) :
    ∃ u : Fin 22, ∀ t : Fin 22,
      bstar 11 N a j t.val = n6OneBlock u t := by
  let b : Fin 11 → Bool := fun r => bstar 11 N a j r.val
  have hcounts : n6TransitionCount b = bstarFullTransitionCount (n := 6) a j := by
    unfold n6TransitionCount bstarFullTransitionCount
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    change (if n6ExtendHalfAt b i = n6ExtendHalfAt b (i + 1) then 0 else 1) = _
    dsimp [b]
    rw [← n6_bstar_extend_half_at a hNZ hWAR hWAL j (by omega),
      ← n6_bstar_extend_half_at a hNZ hWAR hWAL j (by omega)]
    rfl
  have hcount' : n6TransitionCount b = 1 := hcounts.trans hcount
  obtain ⟨u, hu⟩ := n6_one_transition_classify b hcount'
  refine ⟨u, ?_⟩
  intro t
  calc
    bstar 11 N a j t.val = n6ExtendHalf b t :=
      (n6_bstar_extend_half a hNZ hWAR hWAL j t).symm
    _ = n6OneBlock u t := hu t

private theorem n6_pair_one_gap :
    ∀ u v : Fin 22, ∀ c : Fin 11,
      u.val / 2 = v.val / 2 →
      n6OneBlock u ⟨c.val, by omega⟩ = true →
      n6OneBlock u ⟨c.val + 1, by omega⟩ = true →
      n6OneBlock v ⟨c.val, by omega⟩ = false →
      n6OneBlock v ⟨c.val + 1, by omega⟩ = false → False := by
  set_option maxRecDepth 10000 in decide

/-- The actual n=6 vertices with one `bstar` transition inject into the
eleven quotient bins of cyclic block starts. -/
private theorem n6_actual_one_transition_vertices_bound {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10)) :
    (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 1).card ≤ 11 := by
  classical
  let V := Finset.univ.filter fun j : Fin N =>
    bstarFullTransitionCount (n := 6) a j = 1
  have hVmem (j : {j : Fin N // j ∈ V}) :
      bstarFullTransitionCount (n := 6) a j.val = 1 := by
    have hmem := j.property
    change j.val ∈ Finset.univ.filter
      (fun j : Fin N => bstarFullTransitionCount (n := 6) a j = 1) at hmem
    exact (Finset.mem_filter.mp hmem).2
  let start : {j : Fin N // j ∈ V} → Fin 22 := fun j =>
    Classical.choose (n6_actual_one_transition_classify a hNZ hWAR hWAL
      j.val (hVmem j))
  have hstart (j : {j : Fin N // j ∈ V}) :
      ∀ t : Fin 22, bstar 11 N a j.val t.val = n6OneBlock (start j) t :=
    Classical.choose_spec (n6_actual_one_transition_classify a hNZ hWAR hWAL
      j.val (hVmem j))
  let f : {j : Fin N // j ∈ V} → Fin 11 := fun j =>
    ⟨(start j).val / 2, by omega⟩
  have hinj : Function.Injective f := by
    intro i j hf
    have hbin : (start i).val / 2 = (start j).val / 2 := by
      exact congrArg Fin.val hf
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hL := bstar_left 11 N a hNZ hWAL (by omega) hij
      have hR := bstar_right 11 N a hNZ hWAR (by omega) hij
      have hgap := n6_pair_one_gap (start i) (start j) (a i.val j.val) hbin
        (by rw [← hstart i]; exact hL.1)
        (by rw [← hstart i]; exact hL.2)
        (by rw [← hstart j]; exact hR.1)
        (by rw [← hstart j]; exact hR.2)
      exact hgap
    · have hL := bstar_left 11 N a hNZ hWAL (by omega) hji
      have hR := bstar_right 11 N a hNZ hWAR (by omega) hji
      have hgap := n6_pair_one_gap (start j) (start i) (a j.val i.val) hbin.symm
        (by rw [← hstart j]; exact hL.1)
        (by rw [← hstart j]; exact hL.2)
        (by rw [← hstart i]; exact hR.1)
        (by rw [← hstart i]; exact hR.2)
      exact hgap
  have hcard := Fintype.card_le_of_injective f hinj
  calc
    V.card = Fintype.card {j : Fin N // j ∈ V} := (Fintype.card_coe V).symm
    _ ≤ 11 := hcard


private abbrev n6Phase := Fin 11

private def n6PhaseList : List n6Phase := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

private theorem n6PhaseList_complete (c : n6Phase) : c ∈ n6PhaseList := by
  fin_cases c <;> simp [n6PhaseList]

private def n6NextPhase (p : n6Phase) : n6Phase :=
  ⟨(p.val + 1) % 11, Nat.mod_lt _ (by decide)⟩

private theorem n6NextPhase_ne (p : n6Phase) : n6NextPhase p ≠ p := by
  fin_cases p <;> decide

private def n6StartInBin (k : n6Phase) (odd : Bool) : Fin 22 :=
  if odd then ⟨2 * k.val + 1, by omega⟩ else ⟨2 * k.val, by omega⟩

private def n6BlockEvent (u v : Fin 22) : Bool :=
  n6PhaseList.any fun c =>
    n6OneBlock u ⟨c.val, by omega⟩ &&
    n6OneBlock u ⟨c.val + 1, by omega⟩ &&
    !(n6OneBlock v ⟨c.val, by omega⟩) &&
    !(n6OneBlock v ⟨c.val + 1, by omega⟩)

private theorem n6_odd_even_adjacent_no_event (k : n6Phase) :
    n6BlockEvent (n6StartInBin k true) (n6StartInBin (n6NextPhase k) false) = false ∧
    n6BlockEvent (n6StartInBin (n6NextPhase k) false) (n6StartInBin k true) = false := by
  fin_cases k <;> decide

private def n6PhaseAt (p : n6Phase) (t : ℕ) : n6Phase :=
  ⟨(p.val + t) % 11, Nat.mod_lt _ (by decide)⟩

private theorem n6PhaseAt_succ (p : n6Phase) (t : ℕ) :
    n6PhaseAt p (t + 1) = n6NextPhase (n6PhaseAt p t) := by
  apply Fin.ext
  simp [n6PhaseAt, n6NextPhase]
  omega

private theorem n6PhaseAt_iter_true (choice : n6Phase → Bool)
    (hstep : ∀ k, choice k = true → choice (n6NextPhase k) = true)
    (p : n6Phase) : ∀ t, choice p = true → choice (n6PhaseAt p t) = true := by
  intro t
  induction t with
  | zero =>
    intro hp
    have hphase : n6PhaseAt p 0 = p := by
      apply Fin.ext
      simp [n6PhaseAt]
    simpa [hphase] using hp
  | succ t ih =>
    intro hp
    rw [n6PhaseAt_succ]
    exact hstep _ (ih hp)

private theorem n6_compatible_bin_choices_constant (choice : n6Phase → Bool)
    (hcompat : ∀ k,
      n6BlockEvent (n6StartInBin k (choice k))
        (n6StartInBin (n6NextPhase k) (choice (n6NextPhase k))) = true ∨
      n6BlockEvent (n6StartInBin (n6NextPhase k) (choice (n6NextPhase k)))
        (n6StartInBin k (choice k)) = true) :
    ∀ k, choice k = choice 0 := by
  have hstep : ∀ k, choice k = true → choice (n6NextPhase k) = true := by
    intro k hk
    by_cases hn : choice (n6NextPhase k) = true
    · exact hn
    · have hn0 : choice (n6NextPhase k) = false := by
        cases h : choice (n6NextPhase k) <;> simp_all
      have hno := n6_odd_even_adjacent_no_event k
      rcases hcompat k with h | h
      · have h' : n6BlockEvent (n6StartInBin k true)
            (n6StartInBin (n6NextPhase k) false) = true := by
          simpa [hk, hn0] using h
        rw [h'] at hno
        cases hno.1
      · have h' : n6BlockEvent (n6StartInBin (n6NextPhase k) false)
            (n6StartInBin k true) = true := by
          simpa [hk, hn0] using h
        rw [h'] at hno
        cases hno.2
  have hstart : ∀ k, choice 0 = true → choice k = true := by
    intro k h0
    have h := n6PhaseAt_iter_true choice hstep 0 k.val h0
    have hphase : n6PhaseAt 0 k.val = k := by
      apply Fin.ext
      simp [n6PhaseAt]
    simpa [hphase] using h
  have hreturn : ∀ k, choice k = true → choice 0 = true := by
    intro k hk
    have h := n6PhaseAt_iter_true choice hstep k (11 - k.val) hk
    have hphase : n6PhaseAt k (11 - k.val) = 0 := by
      apply Fin.ext
      simp [n6PhaseAt]
    simpa [hphase] using h
  intro k
  cases h0 : choice 0 <;> cases hk : choice k
  · rfl
  · have ht := hreturn k hk
    rw [h0] at ht
    cases ht
  · have ht := hstart k h0
    rw [hk] at ht
    cases ht
  · rfl

/-- Saturating all eleven one-transition code bins forces a constant parity
of block starts, provided each consecutive pair has an actual endpoint event
in one orientation. -/
private theorem n6_saturated_starts_have_constant_parity
    {V : Type} [Fintype V]
    (f : V → n6Phase) (start : V → Fin 22)
    (hbin : ∀ v, (⟨(start v).val / 2, by omega⟩ : n6Phase) = f v)
    (hinj : Function.Injective f)
    (hcard : Fintype.card V = 11)
    (hadj : ∀ v w, f w = n6NextPhase (f v) →
      n6BlockEvent (start v) (start w) = true ∨
      n6BlockEvent (start w) (start v) = true) :
    ∃ e : Bool, ∀ v, (if (start v).val % 2 = 1 then true else false) = e := by
  classical
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by
      simpa only [Fintype.card_fin] using hcard⟩
  let owner : n6Phase → V := fun k => Classical.choose (hbij.2 k)
  have howner (k : n6Phase) : f (owner k) = k := Classical.choose_spec (hbij.2 k)
  let choice : n6Phase → Bool := fun k =>
    if (start (owner k)).val % 2 = 1 then true else false
  have hstart (k : n6Phase) : start (owner k) = n6StartInBin k (choice k) := by
    apply Fin.ext
    have hquot : (start (owner k)).val / 2 = k.val := by
      have h := congrArg Fin.val (hbin (owner k))
      simpa [howner] using h
    by_cases hp : (start (owner k)).val % 2 = 1
    · simp [choice, hp, n6StartInBin]
      omega
    · have hp0 : (start (owner k)).val % 2 = 0 := by omega
      simp [choice, hp, n6StartInBin]
      omega
  have hcompat : ∀ k,
      n6BlockEvent (n6StartInBin k (choice k))
        (n6StartInBin (n6NextPhase k) (choice (n6NextPhase k))) = true ∨
      n6BlockEvent (n6StartInBin (n6NextPhase k) (choice (n6NextPhase k)))
        (n6StartInBin k (choice k)) = true := by
    intro k
    have h := hadj (owner k) (owner (n6NextPhase k)) (by rw [howner, howner])
    simpa [hstart] using h
  have hconstant := n6_compatible_bin_choices_constant choice hcompat
  refine ⟨choice 0, ?_⟩
  intro v
  have hownerV : owner (f v) = v := by
    apply hinj
    rw [howner]
  have hv := hconstant (f v)
  have hp : (if (start v).val % 2 = 1 then true else false) = choice (f v) := by
    simp [choice, hownerV]
  exact hp.trans hv


private theorem n6_actual_pair_block_event {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    {i j : Fin N} (hij : i < j) (u v : Fin 22)
    (hi : ∀ t : Fin 22, bstar 11 N a i t.val = n6OneBlock u t)
    (hj : ∀ t : Fin 22, bstar 11 N a j t.val = n6OneBlock v t) :
    n6BlockEvent u v = true := by
  have hL := bstar_left 11 N a hNZ hWAL (by omega) hij
  have hR := bstar_right 11 N a hNZ hWAR (by omega) hij
  have hL₀ : n6OneBlock u ⟨(a i j).val, by omega⟩ = true := by
    rw [← hi]
    exact hL.1
  have hL₁ : n6OneBlock u ⟨(a i j).val + 1, by omega⟩ = true := by
    rw [← hi]
    exact hL.2
  have hR₀ : n6OneBlock v ⟨(a i j).val, by omega⟩ = false := by
    rw [← hj]
    exact hR.1
  have hR₁ : n6OneBlock v ⟨(a i j).val + 1, by omega⟩ = false := by
    rw [← hj]
    exact hR.2
  unfold n6BlockEvent
  rw [List.any_eq_true]
  refine ⟨a i j, n6PhaseList_complete (a i j), ?_⟩
  simp [hL₀, hL₁, hR₀, hR₁]

/-- If the actual n=6 one-transition layer reaches its 11-bin upper bound,
its block starts all have a common parity. The premise is exact saturation;
this does not show that a putative 41-vertex labeling saturates that layer. -/
private theorem n6_actual_saturated_one_transition_parity {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (hVcard : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 1).card = 11) :
    ∃ e : Bool,
      (∀ j : Fin N, bstarFullTransitionCount (n := 6) a j = 1 →
        ∃ u : Fin 22,
          (∀ t : Fin 22, bstar 11 N a j t.val = n6OneBlock u t) ∧
          (if u.val % 2 = 1 then true else false) = e) ∧
      (∀ k : n6Phase, ∃ j : Fin N,
        bstarFullTransitionCount (n := 6) a j = 1 ∧
        ∃ u : Fin 22,
          (∀ t : Fin 22, bstar 11 N a j t.val = n6OneBlock u t) ∧
          u.val / 2 = k.val) := by
  classical
  let V := Finset.univ.filter fun j : Fin N =>
    bstarFullTransitionCount (n := 6) a j = 1
  have hVmem (j : {j : Fin N // j ∈ V}) :
      bstarFullTransitionCount (n := 6) a j.val = 1 := by
    have hmem := j.property
    change j.val ∈ Finset.univ.filter
      (fun j : Fin N => bstarFullTransitionCount (n := 6) a j = 1) at hmem
    exact (Finset.mem_filter.mp hmem).2
  have hVcard' : Fintype.card {j : Fin N // j ∈ V} = 11 := by
    calc
      Fintype.card {j : Fin N // j ∈ V} = V.card := Fintype.card_coe V
      _ = 11 := by simpa [V] using hVcard
  let start : {j : Fin N // j ∈ V} → Fin 22 := fun j =>
    Classical.choose (n6_actual_one_transition_classify a hNZ hWAR hWAL
      j.val (hVmem j))
  have hstart (j : {j : Fin N // j ∈ V}) :
      ∀ t : Fin 22, bstar 11 N a j.val t.val = n6OneBlock (start j) t :=
    Classical.choose_spec (n6_actual_one_transition_classify a hNZ hWAR hWAL
      j.val (hVmem j))
  let f : {j : Fin N // j ∈ V} → n6Phase := fun j =>
    ⟨(start j).val / 2, by omega⟩
  have hbin (j : {j : Fin N // j ∈ V}) :
      (⟨(start j).val / 2, by omega⟩ : n6Phase) = f j := rfl
  have hinj : Function.Injective f := by
    intro i j hf
    have hbinEq : (start i).val / 2 = (start j).val / 2 := by
      exact congrArg Fin.val hf
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hL := bstar_left 11 N a hNZ hWAL (by omega) hij
      have hR := bstar_right 11 N a hNZ hWAR (by omega) hij
      have hgap := n6_pair_one_gap (start i) (start j) (a i.val j.val) hbinEq
        (by rw [← hstart i]; exact hL.1)
        (by rw [← hstart i]; exact hL.2)
        (by rw [← hstart j]; exact hR.1)
        (by rw [← hstart j]; exact hR.2)
      exact hgap
    · have hL := bstar_left 11 N a hNZ hWAL (by omega) hji
      have hR := bstar_right 11 N a hNZ hWAR (by omega) hji
      have hgap := n6_pair_one_gap (start j) (start i) (a j.val i.val) hbinEq.symm
        (by rw [← hstart j]; exact hL.1)
        (by rw [← hstart j]; exact hL.2)
        (by rw [← hstart i]; exact hR.1)
        (by rw [← hstart i]; exact hR.2)
      exact hgap
  have hadj : ∀ i j : {j : Fin N // j ∈ V},
      f j = n6NextPhase (f i) →
        n6BlockEvent (start i) (start j) = true ∨
        n6BlockEvent (start j) (start i) = true := by
    intro i j hnext
    have hne : i.val ≠ j.val := by
      intro heq
      have hij : i = j := Subtype.ext heq
      rw [hij] at hnext
      exact n6NextPhase_ne (f j) hnext.symm
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact Or.inl (n6_actual_pair_block_event a hNZ hWAR hWAL hij
        (start i) (start j) (hstart i) (hstart j))
    · exact Or.inr (n6_actual_pair_block_event a hNZ hWAR hWAL hji
        (start j) (start i) (hstart j) (hstart i))
  have hpar := n6_saturated_starts_have_constant_parity f start hbin hinj
    hVcard' hadj
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by
      simpa only [Fintype.card_fin] using hVcard'⟩
  rcases hpar with ⟨e, he⟩
  refine ⟨e, ?_, ?_⟩
  · intro j hj
    have hjmem : j ∈ V := by
      change j ∈ Finset.univ.filter
        (fun j : Fin N => bstarFullTransitionCount (n := 6) a j = 1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    let j' : {j : Fin N // j ∈ V} := ⟨j, hjmem⟩
    exact ⟨start j', hstart j', he j'⟩
  · intro k
    obtain ⟨j', hj'⟩ := hbij.2 k
    have hj'bin : (start j').val / 2 = k.val := by
      have hval := congrArg Fin.val hj'
      simpa [f] using hval
    exact ⟨j'.val, hVmem j', start j', hstart j', hj'bin⟩


/-! ### A general forbidden cross-layer event pattern

The following is the local TB obstruction suggested by comparing one-
transition anchors with two specific three-transition words.  It is stated
first in terms of exact `bstar` endpoint-event sets; deriving the occurrence
of these event sets from a saturated transition layer is a separate open
problem.
-/

private def hasUniqueForwardEvent {M N : ℕ} (a : Fin N → Fin N → Fin M)
    (i j : Fin N) (c : Fin M) : Prop :=
  bstarEvent a i j c ∧
  (∀ d, bstarEvent a i j d → d = c) ∧
  (∀ d, ¬ bstarEvent a j i d)

/-- If the only endpoint event between two `bstar` words has one specified
forward orientation and label, it determines both the order and edge label
in any actual H2 labeling. -/
private theorem bstar_edge_of_unique_forward_event {M N : ℕ}
    (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 0 < M) {i j : Fin N} {c : Fin M}
    (h : hasUniqueForwardEvent a i j c) : i < j ∧ a i j = c := by
  have horder : i < j :=
    bstar_only_forward_respects_order a hNZ hWAR hWAL hM
      ⟨⟨c, h.1⟩, h.2.2⟩
  have hL := bstar_left M N a hNZ hWAL hM horder
  have hR := bstar_right M N a hNZ hWAR hM horder
  have hactual : bstarEvent a i j (a i j) := ⟨hL.1, hL.2, hR.1, hR.2⟩
  exact ⟨horder, h.2.1 (a i j) hactual⟩

/-- These six endpoint-event patterns are incompatible with triangle
betweenness.  For `M = 2*n-1`, they force the same edge `z--y` to have label
at most `1` and at least `M-1`.  The word patterns that generate the six
event-set hypotheses are audited separately. -/
private theorem h2_forbids_cross_layer_fork {n N : ℕ} (hn : 4 ≤ n)
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨
      (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (v₀ v₂ vLast y z : Fin N)
    (h0z : hasUniqueForwardEvent a v₀ z ⟨2 * n - 4, by omega⟩)
    (h0y : hasUniqueForwardEvent a v₀ y ⟨1, by omega⟩)
    (h2z : hasUniqueForwardEvent a v₂ z ⟨2 * n - 4, by omega⟩)
    (h2y : hasUniqueForwardEvent a v₂ y ⟨2 * n - 2, by omega⟩)
    (hzLast : hasUniqueForwardEvent a z vLast ⟨2 * n - 2, by omega⟩)
    (hLastY : hasUniqueForwardEvent a vLast y ⟨1, by omega⟩) : False := by
  have hM : 0 < 2 * n - 1 := by omega
  have h0z' := bstar_edge_of_unique_forward_event a hNZ hWAR hWAL hM h0z
  have h0y' := bstar_edge_of_unique_forward_event a hNZ hWAR hWAL hM h0y
  have h2z' := bstar_edge_of_unique_forward_event a hNZ hWAR hWAL hM h2z
  have h2y' := bstar_edge_of_unique_forward_event a hNZ hWAR hWAL hM h2y
  have hzLast' := bstar_edge_of_unique_forward_event a hNZ hWAR hWAL hM hzLast
  have hLastY' := bstar_edge_of_unique_forward_event a hNZ hWAR hWAL hM hLastY
  have hzy : z < y := lt_trans hzLast'.1 hLastY'.1
  have hTB₀ := hTB v₀ z y h0z'.1 hzy
  have h0zVal : (a v₀ z : ℕ) = 2 * n - 4 := congrArg Fin.val h0z'.2
  have h0yVal : (a v₀ y : ℕ) = 1 := congrArg Fin.val h0y'.2
  have h2zVal : (a v₂ z : ℕ) = 2 * n - 4 := congrArg Fin.val h2z'.2
  have h2yVal : (a v₂ y : ℕ) = 2 * n - 2 := congrArg Fin.val h2y'.2
  have hupper : (a z y : ℕ) ≤ 1 := by
    rcases hTB₀ with h | h
    · have hbad := Fin.le_iff_val_le_val.mp h.1
      rw [h0zVal, h0yVal] at hbad
      omega
    · have hval := Fin.le_iff_val_le_val.mp h.1
      rw [h0yVal] at hval
      exact hval
  have hTB₂ := hTB v₂ z y h2z'.1 hzy
  have hlower : 2 * n - 2 ≤ (a z y : ℕ) := by
    rcases hTB₂ with h | h
    · have hval := Fin.le_iff_val_le_val.mp h.2
      rw [h2yVal] at hval
      exact hval
    · have hbad := Fin.le_iff_val_le_val.mp h.2
      rw [h2yVal, h2zVal] at hbad
      omega
  omega


/-! ### Five explicit word profiles ruled out by the general TB fork

This instantiates the abstract endpoint-event obstruction above with the
sector words suggested by Sendov's Boolean encoding.  The result is still a
conditional local exclusion: it rules out simultaneous occurrence of these
five profiles, but does not assert that a layer contains the required anchors.
-/

private def forkHalf0 {M : ℕ} (_i : Fin M) : Bool := true

private def forkHalf2 {M : ℕ} (i : Fin M) : Bool := decide (2 ≤ i.val)

private def forkHalfLast {M : ℕ} (i : Fin M) : Bool := decide (i.val < M - 2)

private def forkHalfY {M : ℕ} (i : Fin M) : Bool :=
  decide (i.val = 0 ∨ (3 ≤ i.val ∧ i.val < M - 1))

private def forkHalfZ {M : ℕ} (i : Fin M) : Bool :=
  decide ((1 ≤ i.val ∧ i.val ≤ M - 4) ∨ i.val = M - 1)

private def forkExtend {M : ℕ} (h : Fin M → Bool) : Fin (2 * M) → Bool :=
  fun t => if ht : t.val < M then h ⟨t.val, ht⟩ else !h ⟨t.val - M, by omega⟩

private def forkWordEvent {M : ℕ} (p q : Fin (2 * M) → Bool) (c : Fin M) : Prop :=
  p ⟨c.val, by omega⟩ = true ∧ p ⟨c.val + 1, by omega⟩ = true ∧
    q ⟨c.val, by omega⟩ = false ∧ q ⟨c.val + 1, by omega⟩ = false

private lemma forkWordEvent_W0_Z {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    forkWordEvent (forkExtend forkHalf0) (forkExtend forkHalfZ) c ↔
      c.val = M - 3 := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, forkHalf0, forkHalfZ, c.isLt, hc, hn]
    omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, forkHalf0, forkHalfZ, hplus] <;> omega

private lemma forkWordEvent_W2_Z {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    forkWordEvent (forkExtend forkHalf2) (forkExtend forkHalfZ) c ↔
      c.val = M - 3 := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, forkHalf2, forkHalfZ, c.isLt, hc, hn] <;> omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, forkHalf2, forkHalfZ, hplus] <;> omega

private lemma forkWordEvent_W0_Y {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    forkWordEvent (forkExtend forkHalf0) (forkExtend forkHalfY) c ↔
      c.val = 1 := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, forkHalf0, forkHalfY, c.isLt, hc, hn] <;> omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, forkHalf0, forkHalfY, hplus] <;> omega

private lemma forkWordEvent_W2_Y {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    forkWordEvent (forkExtend forkHalf2) (forkExtend forkHalfY) c ↔
      c.val = M - 1 := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, forkHalf2, forkHalfY, c.isLt, hc, hn] <;> omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, forkHalf2, forkHalfY, hplus] <;> omega

private lemma forkWordEvent_Z_Last {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    forkWordEvent (forkExtend forkHalfZ) (forkExtend forkHalfLast) c ↔
      c.val = M - 1 := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, forkHalfZ, forkHalfLast, c.isLt, hc, hn] <;> omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    have hlast : M - 1 < M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, forkHalfZ, forkHalfLast, hplus, hlast] <;> omega

private lemma forkWordEvent_Last_Y {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    forkWordEvent (forkExtend forkHalfLast) (forkExtend forkHalfY) c ↔
      c.val = 1 := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, forkHalfLast, forkHalfY, c.isLt, hc, hn] <;> omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, forkHalfLast, forkHalfY, hplus] <;> omega

private lemma forkNoEvent_Z_W0 {M : ℕ} (c : Fin M) :
    ¬ forkWordEvent (forkExtend forkHalfZ) (forkExtend forkHalf0) c := by
  simp [forkWordEvent, forkExtend, forkHalf0]

private lemma forkNoEvent_Y_W0 {M : ℕ} (c : Fin M) :
    ¬ forkWordEvent (forkExtend forkHalfY) (forkExtend forkHalf0) c := by
  simp [forkWordEvent, forkExtend, forkHalf0]

private lemma forkNoEvent_Z_W2 {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    ¬ forkWordEvent (forkExtend forkHalfZ) (forkExtend forkHalf2) c := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, forkHalfZ, forkHalf2, c.isLt, hc, hn] <;> omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, forkHalfZ, forkHalf2, hplus] <;> omega

private lemma forkNoEvent_Y_W2 {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    ¬ forkWordEvent (forkExtend forkHalfY) (forkExtend forkHalf2) c := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, forkHalfY, forkHalf2, c.isLt, hc, hn] <;> omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, forkHalfY, forkHalf2, hplus] <;> omega

private lemma forkNoEvent_Last_Z {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    ¬ forkWordEvent (forkExtend forkHalfLast) (forkExtend forkHalfZ) c := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, forkHalfLast, forkHalfZ, c.isLt, hc, hn] <;> omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, forkHalfLast, forkHalfZ, hplus] <;> omega

private lemma forkNoEvent_Y_Last {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    ¬ forkWordEvent (forkExtend forkHalfY) (forkExtend forkHalfLast) c := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, forkHalfY, forkHalfLast, c.isLt, hc, hn] <;> omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, forkHalfY, forkHalfLast, hplus] <;> omega

private lemma bstarEvent_iff_forkWordEvent {M N : ℕ}
    (a : Fin N → Fin N → Fin M) (i j : Fin N)
    (p q : Fin (2 * M) → Bool)
    (hp : ∀ t : Fin (2 * M), bstar M N a i t.val = p t)
    (hq : ∀ t : Fin (2 * M), bstar M N a j t.val = q t)
    (c : Fin M) :
    bstarEvent a i j c ↔ forkWordEvent p q c := by
  simp only [bstarEvent, forkWordEvent]
  rw [hp ⟨c.val, by omega⟩, hp ⟨c.val + 1, by omega⟩,
    hq ⟨c.val, by omega⟩, hq ⟨c.val + 1, by omega⟩]

private lemma hasUniqueForwardEvent_of_forkWords {M N : ℕ}
    (a : Fin N → Fin N → Fin M) (i j : Fin N)
    (p q : Fin (2 * M) → Bool) (c : Fin M)
    (hp : ∀ t : Fin (2 * M), bstar M N a i t.val = p t)
    (hq : ∀ t : Fin (2 * M), bstar M N a j t.val = q t)
    (hforward : ∀ d, forkWordEvent p q d ↔ d.val = c.val)
    (hreverse : ∀ d, ¬ forkWordEvent q p d) :
    hasUniqueForwardEvent a i j c := by
  have hevent : ∀ d, bstarEvent a i j d ↔ d.val = c.val := by
    intro d
    rw [bstarEvent_iff_forkWordEvent a i j p q hp hq d]
    exact hforward d
  refine ⟨(hevent c).2 rfl, ?_, ?_⟩
  · intro d hd
    exact Fin.ext ((hevent d).1 hd)
  · intro d hd
    exact hreverse d (bstarEvent_iff_forkWordEvent a j i q p hq hp d |>.1 hd)

/-! Five explicit antipodal word profiles cannot co-occur in any H2
labeling.  The premise says the actual `bstar` words have these profiles;
the theorem does not claim that an oversized labeling must contain them. -/
private theorem h2_forbids_five_fork_profiles {n N : ℕ} (hn : 4 ≤ n)
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨
      (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (v₀ v₂ vLast y z : Fin N)
    (h0 : ∀ t : Fin (2 * (2 * n - 1)),
      bstar (2 * n - 1) N a v₀ t.val = forkExtend forkHalf0 t)
    (h2 : ∀ t : Fin (2 * (2 * n - 1)),
      bstar (2 * n - 1) N a v₂ t.val = forkExtend forkHalf2 t)
    (hLast : ∀ t : Fin (2 * (2 * n - 1)),
      bstar (2 * n - 1) N a vLast t.val = forkExtend forkHalfLast t)
    (hy : ∀ t : Fin (2 * (2 * n - 1)),
      bstar (2 * n - 1) N a y t.val = forkExtend forkHalfY t)
    (hz : ∀ t : Fin (2 * (2 * n - 1)),
      bstar (2 * n - 1) N a z t.val = forkExtend forkHalfZ t) : False := by
  have hM : 7 ≤ 2 * n - 1 := by omega
  have h0z : hasUniqueForwardEvent a v₀ z ⟨2 * n - 4, by omega⟩ := by
    apply hasUniqueForwardEvent_of_forkWords a v₀ z
      (forkExtend forkHalf0) (forkExtend forkHalfZ) _ h0 hz
    · intro d
      have hsub : (2 * n - 1) - 3 = 2 * n - 4 := by omega
      simpa [hsub] using forkWordEvent_W0_Z hM d
    · exact forkNoEvent_Z_W0
  have h0y : hasUniqueForwardEvent a v₀ y ⟨1, by omega⟩ := by
    apply hasUniqueForwardEvent_of_forkWords a v₀ y
      (forkExtend forkHalf0) (forkExtend forkHalfY) _ h0 hy
    · intro d
      exact forkWordEvent_W0_Y hM d
    · exact forkNoEvent_Y_W0
  have h2z : hasUniqueForwardEvent a v₂ z ⟨2 * n - 4, by omega⟩ := by
    apply hasUniqueForwardEvent_of_forkWords a v₂ z
      (forkExtend forkHalf2) (forkExtend forkHalfZ) _ h2 hz
    · intro d
      have hsub : (2 * n - 1) - 3 = 2 * n - 4 := by omega
      simpa [hsub] using forkWordEvent_W2_Z hM d
    · exact forkNoEvent_Z_W2 hM
  have h2y : hasUniqueForwardEvent a v₂ y ⟨2 * n - 2, by omega⟩ := by
    apply hasUniqueForwardEvent_of_forkWords a v₂ y
      (forkExtend forkHalf2) (forkExtend forkHalfY) _ h2 hy
    · intro d
      have hsub : (2 * n - 1) - 1 = 2 * n - 2 := by omega
      simpa [hsub] using forkWordEvent_W2_Y hM d
    · exact forkNoEvent_Y_W2 hM
  have hzLast : hasUniqueForwardEvent a z vLast ⟨2 * n - 2, by omega⟩ := by
    apply hasUniqueForwardEvent_of_forkWords a z vLast
      (forkExtend forkHalfZ) (forkExtend forkHalfLast) _ hz hLast
    · intro d
      have hsub : (2 * n - 1) - 1 = 2 * n - 2 := by omega
      simpa [hsub] using forkWordEvent_Z_Last hM d
    · exact forkNoEvent_Last_Z hM
  have hLastY : hasUniqueForwardEvent a vLast y ⟨1, by omega⟩ := by
    apply hasUniqueForwardEvent_of_forkWords a vLast y
      (forkExtend forkHalfLast) (forkExtend forkHalfY) _ hLast hy
    · intro d
      exact forkWordEvent_Last_Y hM d
    · exact forkNoEvent_Y_Last hM
  exact h2_forbids_cross_layer_fork hn a hTB hNZ hWAR hWAL
    v₀ v₂ vLast y z h0z h0y h2z h2y hzLast hLastY


/-! ### Odd-start counterpart to the five-word fork

The previous fork uses an even-start saturated one-transition layer.  This
is a second, different profile: it is also forbidden by shared actual edge
labels and TB.  It handles an odd-start triple of one-transition anchors,
but still does not prove that a saturated layer must contain these anchors.
-/

private def oddForkHalfA {M : ℕ} (i : Fin M) : Bool := decide (1 ≤ i.val)

private def oddForkHalfB {M : ℕ} (i : Fin M) : Bool := decide (i.val < M - 1)

private def oddForkHalfC {M : ℕ} (i : Fin M) : Bool := decide (3 ≤ i.val)

private def oddForkHalfZ {M : ℕ} (i : Fin M) : Bool :=
  decide (i.val < 2 ∨ 4 ≤ i.val)

private def oddForkHalfY {M : ℕ} (i : Fin M) : Bool :=
  decide (2 ≤ i.val ∧ i.val < M - 2)

private lemma oddForkEvent_A_Z {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    forkWordEvent (forkExtend oddForkHalfA) (forkExtend oddForkHalfZ) c ↔
      c.val = 2 := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, oddForkHalfA, oddForkHalfZ, c.isLt, hc, hn] <;> omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, oddForkHalfA, oddForkHalfZ, hplus] <;> omega

private lemma oddForkEvent_A_Y {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    forkWordEvent (forkExtend oddForkHalfA) (forkExtend oddForkHalfY) c ↔
      c.val = M - 2 := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, oddForkHalfA, oddForkHalfY, c.isLt, hc, hn] <;> omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, oddForkHalfA, oddForkHalfY, hplus] <;> omega

private lemma oddForkEvent_B_Z {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    forkWordEvent (forkExtend oddForkHalfB) (forkExtend oddForkHalfZ) c ↔
      c.val = 2 := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, oddForkHalfB, oddForkHalfZ, c.isLt, hc, hn] <;> omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, oddForkHalfB, oddForkHalfZ, hplus] <;> omega

private lemma oddForkEvent_B_Y {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    forkWordEvent (forkExtend oddForkHalfB) (forkExtend oddForkHalfY) c ↔
      c.val = 0 := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, oddForkHalfB, oddForkHalfY, c.isLt, hc, hn] <;> omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, oddForkHalfB, oddForkHalfY, hplus] <;> omega

private lemma oddForkEvent_Z_C {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    forkWordEvent (forkExtend oddForkHalfZ) (forkExtend oddForkHalfC) c ↔
      c.val = 0 := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, oddForkHalfZ, oddForkHalfC, c.isLt, hc, hn] <;> omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, oddForkHalfZ, oddForkHalfC, hplus] <;> omega

private lemma oddForkEvent_C_Y {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    forkWordEvent (forkExtend oddForkHalfC) (forkExtend oddForkHalfY) c ↔
      c.val = M - 2 := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, oddForkHalfC, oddForkHalfY, c.isLt, hc, hn] <;> omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, oddForkHalfC, oddForkHalfY, hplus] <;> omega

private lemma oddForkNoEvent_Z_A {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    ¬ forkWordEvent (forkExtend oddForkHalfZ) (forkExtend oddForkHalfA) c := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, oddForkHalfZ, oddForkHalfA, c.isLt, hc, hn] <;> omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, oddForkHalfZ, oddForkHalfA, hplus] <;> omega

private lemma oddForkNoEvent_Y_A {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    ¬ forkWordEvent (forkExtend oddForkHalfY) (forkExtend oddForkHalfA) c := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, oddForkHalfY, oddForkHalfA, c.isLt, hc, hn] <;> omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, oddForkHalfY, oddForkHalfA, hplus] <;> omega

private lemma oddForkNoEvent_Z_B {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    ¬ forkWordEvent (forkExtend oddForkHalfZ) (forkExtend oddForkHalfB) c := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, oddForkHalfZ, oddForkHalfB, c.isLt, hc, hn] <;> omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, oddForkHalfZ, oddForkHalfB, hplus] <;> omega

private lemma oddForkNoEvent_Y_B {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    ¬ forkWordEvent (forkExtend oddForkHalfY) (forkExtend oddForkHalfB) c := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, oddForkHalfY, oddForkHalfB, c.isLt, hc, hn] <;> omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, oddForkHalfY, oddForkHalfB, hplus] <;> omega

private lemma oddForkNoEvent_C_Z {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    ¬ forkWordEvent (forkExtend oddForkHalfC) (forkExtend oddForkHalfZ) c := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, oddForkHalfC, oddForkHalfZ, c.isLt, hc, hn] <;> omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, oddForkHalfC, oddForkHalfZ, hplus] <;> omega

private lemma oddForkNoEvent_Y_C {M : ℕ} (hM : 7 ≤ M) (c : Fin M) :
    ¬ forkWordEvent (forkExtend oddForkHalfY) (forkExtend oddForkHalfC) c := by
  by_cases hc : c.val < M - 1
  · have hn : c.val + 1 < M := by omega
    simp [forkWordEvent, forkExtend, oddForkHalfY, oddForkHalfC, c.isLt, hc, hn] <;> omega
  · have hc' : c.val = M - 1 := by omega
    have hcf : c = ⟨M - 1, by omega⟩ := Fin.ext hc'
    have hplus : M - 1 + 1 = M := by omega
    rw [hcf]
    simp [forkWordEvent, forkExtend, oddForkHalfY, oddForkHalfC, hplus] <;> omega

private theorem h2_forbids_odd_fork_profiles {n N : ℕ} (hn : 4 ≤ n)
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (vA vB vC vY vZ : Fin N)
    (hA : ∀ t : Fin (2 * (2 * n - 1)),
      bstar (2 * n - 1) N a vA t.val = forkExtend oddForkHalfA t)
    (hB : ∀ t : Fin (2 * (2 * n - 1)),
      bstar (2 * n - 1) N a vB t.val = forkExtend oddForkHalfB t)
    (hC : ∀ t : Fin (2 * (2 * n - 1)),
      bstar (2 * n - 1) N a vC t.val = forkExtend oddForkHalfC t)
    (hY : ∀ t : Fin (2 * (2 * n - 1)),
      bstar (2 * n - 1) N a vY t.val = forkExtend oddForkHalfY t)
    (hZ : ∀ t : Fin (2 * (2 * n - 1)),
      bstar (2 * n - 1) N a vZ t.val = forkExtend oddForkHalfZ t) : False := by
  have hM : 7 ≤ 2 * n - 1 := by omega
  have hAZ : hasUniqueForwardEvent a vA vZ ⟨2, by omega⟩ := by
    apply hasUniqueForwardEvent_of_forkWords a vA vZ
      (forkExtend oddForkHalfA) (forkExtend oddForkHalfZ) _ hA hZ
    · intro d
      exact oddForkEvent_A_Z hM d
    · exact oddForkNoEvent_Z_A hM
  have hAY : hasUniqueForwardEvent a vA vY ⟨2 * n - 3, by omega⟩ := by
    apply hasUniqueForwardEvent_of_forkWords a vA vY
      (forkExtend oddForkHalfA) (forkExtend oddForkHalfY) _ hA hY
    · intro d
      have heq : (2 * n - 1) - 2 = 2 * n - 3 := by omega
      simpa [heq] using oddForkEvent_A_Y hM d
    · exact oddForkNoEvent_Y_A hM
  have hBZ : hasUniqueForwardEvent a vB vZ ⟨2, by omega⟩ := by
    apply hasUniqueForwardEvent_of_forkWords a vB vZ
      (forkExtend oddForkHalfB) (forkExtend oddForkHalfZ) _ hB hZ
    · intro d
      exact oddForkEvent_B_Z hM d
    · exact oddForkNoEvent_Z_B hM
  have hBY : hasUniqueForwardEvent a vB vY ⟨0, by omega⟩ := by
    apply hasUniqueForwardEvent_of_forkWords a vB vY
      (forkExtend oddForkHalfB) (forkExtend oddForkHalfY) _ hB hY
    · intro d
      exact oddForkEvent_B_Y hM d
    · exact oddForkNoEvent_Y_B hM
  have hZC : hasUniqueForwardEvent a vZ vC ⟨0, by omega⟩ := by
    apply hasUniqueForwardEvent_of_forkWords a vZ vC
      (forkExtend oddForkHalfZ) (forkExtend oddForkHalfC) _ hZ hC
    · intro d
      exact oddForkEvent_Z_C hM d
    · exact oddForkNoEvent_C_Z hM
  have hCY : hasUniqueForwardEvent a vC vY ⟨2 * n - 3, by omega⟩ := by
    apply hasUniqueForwardEvent_of_forkWords a vC vY
      (forkExtend oddForkHalfC) (forkExtend oddForkHalfY) _ hC hY
    · intro d
      have heq : (2 * n - 1) - 2 = 2 * n - 3 := by omega
      simpa [heq] using oddForkEvent_C_Y hM d
    · exact oddForkNoEvent_Y_C hM
  have hAZ' := bstar_edge_of_unique_forward_event a hNZ hWAR hWAL (by omega) hAZ
  have hAY' := bstar_edge_of_unique_forward_event a hNZ hWAR hWAL (by omega) hAY
  have hBZ' := bstar_edge_of_unique_forward_event a hNZ hWAR hWAL (by omega) hBZ
  have hBY' := bstar_edge_of_unique_forward_event a hNZ hWAR hWAL (by omega) hBY
  have hZC' := bstar_edge_of_unique_forward_event a hNZ hWAR hWAL (by omega) hZC
  have hCY' := bstar_edge_of_unique_forward_event a hNZ hWAR hWAL (by omega) hCY
  have hzy : vZ < vY := lt_trans hZC'.1 hCY'.1
  have hTB_A := hTB vA vZ vY hAZ'.1 hzy
  have hAYval : (a vA vY : ℕ) = 2 * n - 3 := congrArg Fin.val hAY'.2
  have hAZval : (a vA vZ : ℕ) = 2 := congrArg Fin.val hAZ'.2
  have hzyLower : 2 ≤ (a vZ vY : ℕ) := by
    rcases hTB_A with h | h
    · have hval := Fin.le_iff_val_le_val.mp h.2
      rw [hAYval] at hval
      omega
    · have hbad := Fin.le_iff_val_le_val.mp h.2
      rw [hAYval, hAZval] at hbad
      omega
  have hTB_B := hTB vB vZ vY hBZ'.1 hzy
  have hBZval : (a vB vZ : ℕ) = 2 := congrArg Fin.val hBZ'.2
  have hBYval : (a vB vY : ℕ) = 0 := congrArg Fin.val hBY'.2
  have hzyUpper : (a vZ vY : ℕ) ≤ 0 := by
    rcases hTB_B with h | h
    · have hbad := Fin.le_iff_val_le_val.mp h.1
      rw [hBZval, hBYval] at hbad
      omega
    · have hle := Fin.le_iff_val_le_val.mp h.1
      rw [hBYval] at hle
      exact hle
  omega


/-! ### One-sided transition charge for a fixed sampled signature

Instead of charging both omitted boundary transitions, charge only the
transition immediately before the sampled word.  Equal sampled signatures
agree at the final sample bit; an actual edge of the sampled color has
opposite bits at the antipodal copy of that color.  Hence two distinct
vertices in one signature fiber have complementary one-sided charges.  This
gives an injective map from positively charged vertices to sampled words.
-/

private noncomputable def bstarLeftSlotFlip {n N : ℕ}
    (a : Fin N → Fin N → Fin (2 * n - 1)) (c : Fin (2 * n - 1))
    (j : Fin N) : ℕ :=
  sendovFlip (bstar (2 * n - 1) N a j (c.val + (2 * n - 1) - 1))
    (bstar (2 * n - 1) N a j (c.val + (2 * n - 1)))

private noncomputable def bstarLeftSlotCharge {n N : ℕ}
    (a : Fin N → Fin N → Fin (2 * n - 1)) (c : Fin (2 * n - 1))
    (j : Fin N) : ℕ := 1 - bstarLeftSlotFlip a c j

/-- For a fixed color and a fixed sampled signature, there is at most one
vertex with any prescribed binary left-slot charge.  Equal sampled signatures
force opposite left-slot charges at the shared edge. -/
private theorem bstar_left_charge_signature_injective
    {n N : ℕ} (hn : 4 ≤ n)
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (c : Fin (2 * n - 1)) (q : ℕ) (hq : q = 0 ∨ q = 1) :
    Function.Injective (fun j : {j : Fin N // bstarLeftSlotCharge a c j = q} =>
      sampledSig a c j.1) := by
  intro v w hsig
  by_contra hne
  rcases lt_or_gt_of_ne hne with hvw | hwv
  · have hlabel := sampled_signature_forces_label hn a hNZ hWAR hWAL c hvw hsig
    let M : ℕ := 2 * n - 1
    have hM : 0 < M := by dsimp [M]; omega
    have hMsub : M - 1 = 2 * n - 2 := by dsimp [M]; omega
    have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
        ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
      intro j k₁ k₂ hj₁ hj₂ h
      apply hWAR j k₁ k₂ hj₁ hj₂
      exact ⟨h.1, by simpa [hMsub] using h.2⟩
    have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
        ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
      intro i₁ i₂ j hi₁ hi₂ h
      apply hWAL i₁ i₂ j hi₁ hi₂
      exact ⟨h.1, by simpa [hMsub] using h.2⟩
    have hL := bstar_left M N a hNZ hWAL' hM hvw
    have hR := bstar_right M N a hNZ hWAR' hM hvw
    have hlabelVal : (a v.1 w.1).val = c.val := congrArg Fin.val hlabel
    have hbitV : bstar M N a v.1 c.val = true := by
      simpa [M, hlabelVal] using hL.1
    have hbitW : bstar M N a w.1 c.val = false := by
      simpa [M, hlabelVal] using hR.1
    have hAntiV := bstar_antipodal M N a hNZ hWAR' hWAL' hM v.1 c.val
    have hAntiW := bstar_antipodal M N a hNZ hWAR' hWAL' hM w.1 c.val
    have htailV : bstar M N a v.1 (c.val + M) = false := by
      rw [hAntiV, hbitV]
      rfl
    have htailW : bstar M N a w.1 (c.val + M) = true := by
      rw [hAntiW, hbitW]
      rfl
    have hlast : bstar M N a v.1 (c.val + M - 1) =
        bstar M N a w.1 (c.val + M - 1) := by
      have h := congrFun hsig ⟨n - 2, by omega⟩
      have hidx : c.val + 2 + 2 * (n - 2) = c.val + M - 1 := by
        dsimp [M]
        omega
      simpa [sampledSig, M, hidx] using h
    have hlast' : bstar (2 * n - 1) N a v.1
          (c.val + (2 * n - 1) - 1) =
        bstar (2 * n - 1) N a w.1 (c.val + (2 * n - 1) - 1) := by
      simpa [M] using hlast
    have htailV' : bstar (2 * n - 1) N a v.1
        (c.val + (2 * n - 1)) = false := by simpa [M] using htailV
    have htailW' : bstar (2 * n - 1) N a w.1
        (c.val + (2 * n - 1)) = true := by simpa [M] using htailW
    have hflip : bstarLeftSlotFlip a c v.1 + bstarLeftSlotFlip a c w.1 = 1 := by
      dsimp [bstarLeftSlotFlip]
      rw [hlast']
      cases hp : bstar (2 * n - 1) N a w.1
          (c.val + (2 * n - 1) - 1) <;>
        simp [sendovFlip, hp, htailV', htailW']
    have hvcharge := v.2
    have hwcharge := w.2
    have hvflip : bstarLeftSlotFlip a c v.1 = 1 - q := by
      dsimp [bstarLeftSlotCharge] at hvcharge
      omega
    have hwflip : bstarLeftSlotFlip a c w.1 = 1 - q := by
      dsimp [bstarLeftSlotCharge] at hwcharge
      omega
    rw [hvflip, hwflip] at hflip
    rcases hq with hq | hq <;> simp [hq] at hflip <;> omega
  · have hlabel := sampled_signature_forces_label hn a hNZ hWAR hWAL c hwv hsig.symm
    let M : ℕ := 2 * n - 1
    have hM : 0 < M := by dsimp [M]; omega
    have hMsub : M - 1 = 2 * n - 2 := by dsimp [M]; omega
    have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
        ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
      intro j k₁ k₂ hj₁ hj₂ h
      apply hWAR j k₁ k₂ hj₁ hj₂
      exact ⟨h.1, by simpa [hMsub] using h.2⟩
    have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
        ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
      intro i₁ i₂ j hi₁ hi₂ h
      apply hWAL i₁ i₂ j hi₁ hi₂
      exact ⟨h.1, by simpa [hMsub] using h.2⟩
    have hL := bstar_left M N a hNZ hWAL' hM hwv
    have hR := bstar_right M N a hNZ hWAR' hM hwv
    have hlabelVal : (a w.1 v.1).val = c.val := congrArg Fin.val hlabel
    have hbitW : bstar M N a w.1 c.val = true := by
      simpa [M, hlabelVal] using hL.1
    have hbitV : bstar M N a v.1 c.val = false := by
      simpa [M, hlabelVal] using hR.1
    have hAntiV := bstar_antipodal M N a hNZ hWAR' hWAL' hM v.1 c.val
    have hAntiW := bstar_antipodal M N a hNZ hWAR' hWAL' hM w.1 c.val
    have htailV : bstar M N a v.1 (c.val + M) = true := by
      rw [hAntiV, hbitV]
      rfl
    have htailW : bstar M N a w.1 (c.val + M) = false := by
      rw [hAntiW, hbitW]
      rfl
    have hlast : bstar M N a v.1 (c.val + M - 1) =
        bstar M N a w.1 (c.val + M - 1) := by
      have h := congrFun hsig ⟨n - 2, by omega⟩
      have hidx : c.val + 2 + 2 * (n - 2) = c.val + M - 1 := by
        dsimp [M]
        omega
      simpa [sampledSig, M, hidx] using h
    have hlast' : bstar (2 * n - 1) N a v.1
          (c.val + (2 * n - 1) - 1) =
        bstar (2 * n - 1) N a w.1 (c.val + (2 * n - 1) - 1) := by
      simpa [M] using hlast
    have htailV' : bstar (2 * n - 1) N a v.1
        (c.val + (2 * n - 1)) = true := by simpa [M] using htailV
    have htailW' : bstar (2 * n - 1) N a w.1
        (c.val + (2 * n - 1)) = false := by simpa [M] using htailW
    have hflip : bstarLeftSlotFlip a c v.1 + bstarLeftSlotFlip a c w.1 = 1 := by
      dsimp [bstarLeftSlotFlip]
      rw [hlast']
      cases hp : bstar (2 * n - 1) N a w.1
          (c.val + (2 * n - 1) - 1) <;>
        simp [sendovFlip, hp, htailV', htailW']
    have hvcharge := v.2
    have hwcharge := w.2
    have hvflip : bstarLeftSlotFlip a c v.1 = 1 - q := by
      dsimp [bstarLeftSlotCharge] at hvcharge
      omega
    have hwflip : bstarLeftSlotFlip a c w.1 = 1 - q := by
      dsimp [bstarLeftSlotCharge] at hwcharge
      omega
    rw [hvflip, hwflip] at hflip
    rcases hq with hq | hq <;> simp [hq] at hflip <;> omega


/-- A positive one-sided charge in transition layer `h` forces the sampled
signature to have either `h` or `h-1` internal changes. -/
private theorem bstar_positive_left_charge_sampled_changes
    {n N : ℕ} (hn : 4 ≤ n)
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (j : Fin N) (c : Fin (2 * n - 1)) {h : ℕ}
    (hlevel : bstarFullTransitionCount a j = h)
    (hcharge : bstarLeftSlotCharge a c j = 1) :
    bstarSampledChangeCount a c j = h ∨
      bstarSampledChangeCount a c j + 1 = h := by
  let M : ℕ := 2 * n - 1
  have hM : 0 < M := by dsimp [M]; omega
  have hMtwo : 2 ≤ M := by dsimp [M]; omega
  have hMsub : M - 1 = 2 * n - 2 := by dsimp [M]; omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
    intro j k₁ k₂ hj₁ hj₂ h
    apply hWAR j k₁ k₂ hj₁ hj₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
    intro i₁ i₂ j hi₁ hi₂ h
    apply hWAL i₁ i₂ j hi₁ hi₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  let e₀ := sendovFlip (bstar M N a j c.val)
    (bstar M N a j (c.val + 1))
  let e₁ := sendovFlip (bstar M N a j (c.val + 1))
    (bstar M N a j (c.val + 2))
  have hcharge0 : bstarLeftSlotFlip a c j = 0 := by
    dsimp [bstarLeftSlotCharge] at hcharge
    omega
  have hnoAdjacent : ¬(e₀ = 1 ∧ e₁ = 1) := by
    intro he
    have hdiff : bstar M N a j c.val ≠
        bstar M N a j (c.val + 1) := by
      simpa [e₀, sendovFlip] using he.1
    have hNo := bstar_no_island M N a hNZ hWAR' hWAL' hMtwo j c.val hdiff
    have hsame : bstar M N a j (c.val + 1) =
        bstar M N a j (c.val + 2) := hNo
    have hnotdiff : ¬ bstar M N a j (c.val + 1) ≠
        bstar M N a j (c.val + 2) := by
      intro hdiff'
      exact hdiff' hsame
    have : e₁ ≠ 1 := by
      intro he1
      have hdiff' : bstar M N a j (c.val + 1) ≠
          bstar M N a j (c.val + 2) := by
        simpa [e₁, sendovFlip] using he1
      exact hnotdiff hdiff'
    exact this he.2
  have hidentity := bstar_sampled_transition_period_identity hn a hNZ hWAR hWAL j c
  have hleftZero : sendovFlip (bstar (2 * n - 1) N a j
        (c.val + (2 * n - 1) - 1))
      (bstar (2 * n - 1) N a j (c.val + (2 * n - 1))) = 0 := by
    simpa [bstarLeftSlotFlip, M] using hcharge0
  rw [hleftZero, hlevel] at hidentity
  have hid : bstarSampledChangeCount a c j + e₀ + e₁ = h := by
    dsimp [e₀, e₁] at hidentity
    omega
  have he₀ : e₀ ≤ 1 := by
    dsimp [e₀, sendovFlip]
    split <;> omega
  have he₁ : e₁ ≤ 1 := by
    dsimp [e₁, sendovFlip]
    split <;> omega
  omega


/-! ### Parity and global sum of the one-sided charges

The per-cut charge injection is useful only together with an exact global
accounting identity.  The next lemmas make that bookkeeping explicit: an
antipodal word has an odd number of transitions in one half-period, and the
left-slot charges over all cuts sum to `M - h`, where `h` is that transition
count.  These identities do not by themselves improve the H2 cardinality
bound.
-/

private lemma sendov_flip_sum_mod_two (b : ℕ → Bool) :
    ∀ m, (∑ i ∈ Finset.range m,
      sendovFlip (b i) (b (i + 1))) % 2 =
        if b 0 = b m then 0 else 1 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ]
      cases h0 : b 0 <;> cases hm : b m <;> cases hn : b (m + 1) <;>
        simp [sendovFlip, h0, hm, hn] at ih ⊢ <;> omega

private lemma sendov_sum_window_shift (f : ℕ → ℕ) (M s : ℕ) :
    (∑ i ∈ Finset.range M, f (s + 1 + i)) + f s =
      (∑ i ∈ Finset.range M, f (s + i)) + f (s + M) := by
  induction M with
  | zero => simp
  | succ M ih =>
      simp only [Finset.sum_range_succ]
      have hidx : s + 1 + M = s + M + 1 := by omega
      have hidxR : s + (M + 1) = s + M + 1 := by omega
      rw [hidx, hidxR]
      omega

private lemma sendov_sum_window_eq_base (f : ℕ → ℕ) (M s : ℕ)
    (hPeriod : ∀ t, f (t + M) = f t) :
    (∑ i ∈ Finset.range M, f (s + i)) =
      ∑ i ∈ Finset.range M, f i := by
  induction s with
  | zero => simp
  | succ s ih =>
      have hs := sendov_sum_window_shift f M s
      rw [hPeriod s] at hs
      have hshift :
          (∑ i ∈ Finset.range M, f (s + 1 + i)) =
            ∑ i ∈ Finset.range M, f (s + i) := by omega
      rw [hshift, ih]

private lemma sendov_periodic_left_charge_sum (M : ℕ) (f : ℕ → ℕ)
    (hPeriod : ∀ t, f (t + M) = f t) (hBound : ∀ t, f t ≤ 1) :
    (∑ c ∈ Finset.range M, (1 - f (c + M - 1))) +
        (∑ c ∈ Finset.range M, f c) = M := by
  have hpoint : ∀ c ∈ Finset.range M,
      (1 - f (c + M - 1)) + f (c + M - 1) = 1 := by
    intro c hc
    have h := hBound (c + M - 1)
    omega
  have hsum :
      (∑ c ∈ Finset.range M,
        ((1 - f (c + M - 1)) + f (c + M - 1))) = M := by
    calc
      _ = ∑ _c ∈ Finset.range M, 1 := by
        apply Finset.sum_congr rfl
        intro c hc
        exact hpoint c hc
      _ = M := by simp
  rw [Finset.sum_add_distrib] at hsum
  have hindex :
      (∑ c ∈ Finset.range M, f (c + M - 1)) =
        ∑ c ∈ Finset.range M, f ((M - 1) + c) := by
    apply Finset.sum_congr rfl
    intro c hc
    have hc' : c < M := Finset.mem_range.mp hc
    congr 1
    omega
  have hwindow := sendov_sum_window_eq_base f M (M - 1) hPeriod
  rw [hindex, hwindow] at hsum
  exact hsum

private noncomputable def bstarLeftSlotChargeNat {n N : ℕ}
    (a : Fin N → Fin N → Fin (2 * n - 1)) (j : Fin N) (c : ℕ) : ℕ :=
  1 - sendovFlip (bstar (2 * n - 1) N a j (c + (2 * n - 1) - 1))
    (bstar (2 * n - 1) N a j (c + (2 * n - 1) - 1 + 1))

/-- Over all `M` cuts, the one-sided charges of one actual `bstar` word
sum to `M - h`, where `h` is its full-period transition count.  This is the
aggregate identity needed before applying the per-cut signature injection. -/
private theorem bstar_left_charge_total {n N : ℕ}
    (hn : 4 ≤ n) (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (j : Fin N) :
    (∑ c ∈ Finset.range (2 * n - 1), bstarLeftSlotChargeNat a j c) +
        bstarFullTransitionCount a j = 2 * n - 1 := by
  let M : ℕ := 2 * n - 1
  have hM : 0 < M := by dsimp [M]; omega
  have hMsub : M - 1 = 2 * n - 2 := by dsimp [M]; omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
    intro j k₁ k₂ hj₁ hj₂ h
    apply hWAR j k₁ k₂ hj₁ hj₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
    intro i₁ i₂ j hi₁ hi₂ h
    apply hWAL i₁ i₂ j hi₁ hi₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hAnti := bstar_antipodal M N a hNZ hWAR' hWAL' hM j
  let f : ℕ → ℕ := fun t =>
    sendovFlip (bstar M N a j t) (bstar M N a j (t + 1))
  have hPeriod : ∀ t, f (t + M) = f t := by
    intro t
    have ht := hAnti t
    have ht1 := hAnti (t + 1)
    have hidx : t + M + 1 = t + 1 + M := by omega
    dsimp [f]
    rw [hidx, ht, ht1]
    simp [sendovFlip]
  have hBound : ∀ t, f t ≤ 1 := by
    intro t
    dsimp [f, sendovFlip]
    split <;> omega
  have hsum := sendov_periodic_left_charge_sum M f hPeriod hBound
  simpa [M, f, bstarLeftSlotChargeNat, bstarFullTransitionCount,
    sendovFlip] using hsum

private theorem bstar_left_charge_nat_eq_fin {n N : ℕ}
    (hn : 4 ≤ n) (a : Fin N → Fin N → Fin (2 * n - 1))
    (c : Fin (2 * n - 1)) (j : Fin N) :
    bstarLeftSlotChargeNat a j c.val = bstarLeftSlotCharge a c j := by
  have hidx : c.val + (2 * n - 1) - 1 + 1 = c.val + (2 * n - 1) := by omega
  simp [bstarLeftSlotChargeNat, bstarLeftSlotCharge, bstarLeftSlotFlip, hidx]

/-- Antipodality forces the number of transitions in one half-period to be
odd.  This parity fact is independent of the detailed H2 constraints. -/
private theorem bstar_full_transition_count_odd {n N : ℕ}
    (hn : 4 ≤ n) (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (j : Fin N) : bstarFullTransitionCount a j % 2 = 1 := by
  let M : ℕ := 2 * n - 1
  have hM : 0 < M := by dsimp [M]; omega
  have hMsub : M - 1 = 2 * n - 2 := by dsimp [M]; omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
    intro j k₁ k₂ hj₁ hj₂ h
    apply hWAR j k₁ k₂ hj₁ hj₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
    intro i₁ i₂ j hi₁ hi₂ h
    apply hWAL i₁ i₂ j hi₁ hi₂
    exact ⟨h.1, by simpa [hMsub] using h.2⟩
  have hAnti := bstar_antipodal M N a hNZ hWAR' hWAL' hM j
  have hEnds : bstar M N a j 0 ≠ bstar M N a j M := by
    have h := hAnti 0
    simp only [Nat.zero_add] at h
    rw [h]
    cases bstar M N a j 0 <;> decide
  have hpar := sendov_flip_sum_mod_two (bstar M N a j) M
  rw [if_neg hEnds] at hpar
  simpa [M, bstarFullTransitionCount, sendovFlip] using hpar

/-! ### The exact n=6 three-transition signature capacity

For `n=6`, a positive charge at transition level `3` can only land on a
five-bit sampled signature with two or three changes.  Encode a signature by
its first bit and the subset of its four adjacent positions where it changes.
This is a genuinely finite code space: there are `2 * (choose 4 2 + choose 4 3) = 20`
possible codes.  The per-cut injection below uses the checked uniqueness of
positive charges at a fixed sampled signature.
-/

private def n6SigChanges (s : Fin 5 → Bool) : ℕ :=
  ∑ k ∈ Finset.range 4,
    sendovFlip (s ⟨k % 5, Nat.mod_lt _ (by decide)⟩)
      (s ⟨(k + 1) % 5, Nat.mod_lt _ (by decide)⟩)

private def n6SigTransitions (s : Fin 5 → Bool) : Finset (Fin 4) :=
  Finset.univ.filter (fun k =>
    sendovFlip (s k.castSucc) (s k.succ) = 1)

private def n6SigCode (s : Fin 5 → Bool) : Bool × Finset (Fin 4) :=
  (s 0, n6SigTransitions s)

private theorem n6SigCode_injective : Function.Injective n6SigCode := by
  intro s t hcode
  have hfirst : s 0 = t 0 := congrArg Prod.fst hcode
  have htrans : n6SigTransitions s = n6SigTransitions t := congrArg Prod.snd hcode
  have hstep : ∀ k : Fin 4,
      sendovFlip (s k.castSucc) (s k.succ) =
        sendovFlip (t k.castSucc) (t k.succ) := by
    intro k
    have hm : k ∈ n6SigTransitions s ↔ k ∈ n6SigTransitions t := by
      rw [htrans]
    have hflip : sendovFlip (s k.castSucc) (s k.succ) = 1 ↔
        sendovFlip (t k.castSucc) (t k.succ) = 1 := by
      simpa [n6SigTransitions] using hm
    have hb1 : sendovFlip (s k.castSucc) (s k.succ) ≤ 1 := by
      cases s k.castSucc <;> cases s k.succ <;> simp [sendovFlip]
    have hb2 : sendovFlip (t k.castSucc) (t k.succ) ≤ 1 := by
      cases t k.castSucc <;> cases t k.succ <;> simp [sendovFlip]
    omega
  have hval : ∀ (i : ℕ) (hi : i < 5),
      s ⟨i, hi⟩ = t ⟨i, hi⟩ := by
    intro i hi
    induction i with
    | zero => simpa using hfirst
    | succ i ih =>
      have hi4 : i < 4 := by omega
      have hprev := ih (by omega)
      have htr := hstep ⟨i, hi4⟩
      have hnext : s ⟨i + 1, by omega⟩ = t ⟨i + 1, by omega⟩ := by
        cases hs0 : s ⟨i, by omega⟩ <;> cases ht0 : t ⟨i, by omega⟩ <;>
        cases hs1 : s ⟨i + 1, by omega⟩ <;> cases ht1 : t ⟨i + 1, by omega⟩ <;>
        simp_all [sendovFlip]
      simpa using hnext
  funext k
  exact hval k.val k.isLt

private theorem n6SigTransitions_card_eq_changes (s : Fin 5 → Bool) :
    (n6SigTransitions s).card = n6SigChanges s := by
  classical
  have hcard : (n6SigTransitions s).card =
      ∑ k ∈ (Finset.univ : Finset (Fin 4)),
        if sendovFlip (s k.castSucc) (s k.succ) = 1 then 1 else 0 := by
    calc
      (n6SigTransitions s).card =
          ∑ k ∈ n6SigTransitions s, 1 := by rw [Finset.card_eq_sum_ones]
      _ = ∑ k ∈ (Finset.univ : Finset (Fin 4)) with
            sendovFlip (s k.castSucc) (s k.succ) = 1, 1 := by rfl
      _ = _ := by rw [Finset.sum_filter]
  have hsum : (n6SigTransitions s).card =
      ∑ k ∈ (Finset.univ : Finset (Fin 4)),
        sendovFlip (s k.castSucc) (s k.succ) := by
    rw [hcard]
    apply Finset.sum_congr rfl
    intro k hk
    have hcases : sendovFlip (s k.castSucc) (s k.succ) = 0 ∨
        sendovFlip (s k.castSucc) (s k.succ) = 1 := by
      dsimp [sendovFlip]
      split <;> simp
    rcases hcases with h | h <;> simp [h]
  let f : ℕ → ℕ := fun k =>
    sendovFlip (s ⟨k % 5, Nat.mod_lt _ (by decide)⟩)
      (s ⟨(k + 1) % 5, Nat.mod_lt _ (by decide)⟩)
  have hfin : (∑ k : Fin 4, f k.val) =
      ∑ k : Fin 4, sendovFlip (s k.castSucc) (s k.succ) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : k.val % 5 = k.val := Nat.mod_eq_of_lt (by omega)
    have hk1 : (k.val + 1) % 5 = k.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hidx0 : (⟨k.val, by omega⟩ : Fin 5) = k.castSucc := Fin.ext rfl
    have hidx1 : (⟨k.val + 1, by omega⟩ : Fin 5) = k.succ := Fin.ext (by simp)
    dsimp [f]
    simpa [hk0, hk1, hidx0, hidx1]
  have hfrange := Fin.sum_univ_eq_sum_range f 4
  calc
    (n6SigTransitions s).card =
        ∑ k : Fin 4, sendovFlip (s k.castSucc) (s k.succ) := by
      simpa using hsum
    _ = ∑ k : Fin 4, f k.val := hfin.symm
    _ = ∑ k ∈ Finset.range 4, f k := hfrange
    _ = n6SigChanges s := by rfl

private theorem n6_sig_three_transition_code_card :
    Fintype.card (Bool × {T : Finset (Fin 4) // T.card = 2 ∨ T.card = 3}) = 20 := by
  classical
  decide +kernel

private theorem n6_sampled_change_count_eq
    {N : ℕ} (a : Fin N → Fin N → Fin 11) (c : Fin 11) (j : Fin N) :
    n6SigChanges (sampledSig (n := 6) a c j) =
      bstarSampledChangeCount (n := 6) a c j := by
  unfold n6SigChanges bstarSampledChangeCount sampledSig
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < 4 := Finset.mem_range.mp hk
  have hmod0 : k % 5 = k := Nat.mod_eq_of_lt (by omega)
  have hmod1 : (k + 1) % 5 = k + 1 := Nat.mod_eq_of_lt (by omega)
  have hidx : c.val + 2 + 2 * (k + 1) = c.val + 4 + 2 * k := by omega
  simp [hmod0, hmod1, hidx]

/-- A five-transition `bstar` word has exactly four cuts where its sampled
five-bit signature changes three times.  Each such cut is a negative left
charge.  The count follows from the 11-cycle gap lemma: five nonadjacent
transitions in eleven slots leave one extra zero, producing four `101`
windows. -/
private theorem n6_five_layer_three_change_slots {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (j : Fin N)
    (hlevel : bstarFullTransitionCount (n := 6) a j = 5) :
    ((Finset.univ : Finset (Fin 11)).filter fun c =>
      bstarSampledChangeCount (n := 6) a c j = 3).card = 4 ∧
    (∀ c : Fin 11, bstarSampledChangeCount (n := 6) a c j = 3 →
      bstarLeftSlotCharge (n := 6) a c j = 0) := by
  classical
  let b : ℕ → Bool := fun t => bstar 11 N a j t
  let f : ℕ → ℕ := fun t => SendovTransitionSlotIdentity.flip b t
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 11 - 1) := by
    intro j k₁ k₂ hj₁ hj₂ h
    exact hWAR j k₁ k₂ hj₁ hj₂ (by simpa using h)
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 11 - 1) := by
    intro i₁ i₂ j hi₁ hi₂ h
    exact hWAL i₁ i₂ j hi₁ hi₂ (by simpa using h)
  have hAnti := bstar_antipodal 11 N a hNZ hWAR' hWAL' (by omega) j
  have hAntiB : ∀ t, b (t + 11) = !(b t) := by
    simpa [b] using hAnti
  have hNo : ∀ t, b t ≠ b (t + 1) → b (t + 1) = b (t + 2) := by
    intro t ht
    exact bstar_no_island 11 N a hNZ hWAR' hWAL' (by omega) j t ht
  have hPeriod : ∀ t, f (t + 11) = f t := by
    intro t
    have h0 := hAntiB t
    have h1 := hAntiB (t + 1)
    have hidx : t + 11 + 1 = (t + 1) + 11 := by omega
    dsimp [f, SendovTransitionSlotIdentity.flip]
    rw [hidx, h0, h1]
    cases b t <;> cases b (t + 1) <;> decide
  have hNoAdjacent : ∀ t, f t + f (t + 1) ≤ 1 :=
    SendovTransitionSlotIdentity.no_adjacent_of_no_island b hNo
  have hTotal : (∑ i ∈ Finset.range 11, f i) = 5 := by
    simpa [f, b, bstarFullTransitionCount,
      SendovTransitionSlotIdentity.flip, sendovFlip] using hlevel
  let q : Fin 11 → Bool := fun c => decide (f c.val = 1)
  have hqTerm (c : Fin 11) : (if q c then 1 else 0) = f c.val := by
    have hf : f c.val = 0 ∨ f c.val = 1 := by
      dsimp [f, SendovTransitionSlotIdentity.flip]
      split_ifs <;> omega
    by_cases h : f c.val = 1
    · simp [q, h]
    · have hz : f c.val = 0 := by
        rcases hf with hf | hf
        · exact hf
        · exact (h hf).elim
      simp [q, h, hz]
  have hqCount : SendovN6Cyclic101.qCount q = 5 := by
    unfold SendovN6Cyclic101.qCount
    calc
      (∑ c : Fin 11, if q c then 1 else 0) =
          ∑ c : Fin 11, f c.val := by
        apply Finset.sum_congr rfl
        intro c hc
        exact hqTerm c
      _ = ∑ i ∈ Finset.range 11, f i := Fin.sum_univ_eq_sum_range f 11
      _ = 5 := hTotal
  have hqAt (t : ℕ) (ht : t ≤ 22) :
      SendovN6Cyclic101.qAt q t = decide (f t = 1) := by
    interval_cases t <;>
      simp [SendovN6Cyclic101.qAt, q, hPeriod]
  have hqAdjacent : SendovN6Cyclic101.qAdjacentCount q = 0 := by
    apply Finset.card_eq_zero.mpr
    ext c
    constructor
    · intro hc
      rcases Finset.mem_filter.mp hc with ⟨_, ⟨hc₀, hc₁⟩⟩
      have hf₀ : f c.val = 1 := by
        simpa [q] using (of_decide_eq_true hc₀)
      have hmap := hqAt (c.val + 1) (by omega)
      rw [hmap] at hc₁
      have hf₁ : f (c.val + 1) = 1 := of_decide_eq_true hc₁
      have hbad := hNoAdjacent c.val
      omega
    · intro hc
      simp at hc
  have hPattern (c : Fin 11) :
      SendovTransitionSlotIdentity.sampledChanges b c.val 4 = 3 ↔
        (SendovN6Cyclic101.qAt q (c.val + 10) = true ∧
         SendovN6Cyclic101.qAt q (c.val + 11) = false ∧
         SendovN6Cyclic101.qAt q (c.val + 12) = true) := by
    have hid := SendovTransitionSlotIdentity.sampled_transition_period_identity
      (n := 6) (by omega) b hAnti hNo c.val
    rw [hTotal] at hid
    have hid' : SendovTransitionSlotIdentity.sampledChanges b c.val 4 +
        f (c.val + 10) + f c.val + f (c.val + 1) = 5 := by
      simpa [f] using hid
    have hpair₀ : f (c.val + 10) + f c.val ≤ 1 := by
      have hh := hNoAdjacent (c.val + 10)
      have hidx : c.val + 10 + 1 = c.val + 11 := by omega
      rw [hidx, hPeriod c.val] at hh
      exact hh
    have hpair₁ : f c.val + f (c.val + 1) ≤ 1 := by
      have hh := hNoAdjacent (c.val + 11)
      have hidx : c.val + 11 + 1 = (c.val + 1) + 11 := by omega
      rw [hidx, hPeriod c.val, hPeriod (c.val + 1)] at hh
      exact hh
    have hq₀ := hqAt (c.val + 10) (by omega)
    have hq₁ := hqAt (c.val + 11) (by omega)
    have hq₂ := hqAt (c.val + 12) (by omega)
    constructor
    · intro hs
      have hsum : f (c.val + 10) + f c.val + f (c.val + 1) = 2 := by omega
      have hbits : f (c.val + 10) = 1 ∧ f c.val = 0 ∧
          f (c.val + 1) = 1 := by omega
      rcases hbits with ⟨hpre, hmid, hpost⟩
      constructor
      · rw [hq₀]
        simp [hpre]
      constructor
      · rw [hq₁]
        rw [hPeriod c.val]
        simp [hmid]
      · rw [hq₂]
        rw [show c.val + 12 = (c.val + 1) + 11 by omega,
          hPeriod (c.val + 1)]
        simp [hpost]
    · rintro ⟨hpre, hmid, hpost⟩
      rw [hq₀] at hpre
      rw [hq₁] at hmid
      rw [hq₂] at hpost
      have hpre' : f (c.val + 10) = 1 := of_decide_eq_true hpre
      have hmid' : f c.val = 0 := by
        have hne : f (c.val + 11) ≠ 1 := by
          intro heq
          rw [heq] at hmid
          simp at hmid
        rw [← hPeriod c.val]
        have hbound := hNoAdjacent (c.val + 10)
        have hidx : c.val + 10 + 1 = c.val + 11 := by omega
        rw [hidx] at hbound
        have hle : f (c.val + 11) ≤ 1 := by
          dsimp [f, SendovTransitionSlotIdentity.flip]
          split_ifs <;> omega
        omega
      have hpost' : f (c.val + 1) = 1 := by
        have hval : f (c.val + 12) = 1 := of_decide_eq_true hpost
        rw [show c.val + 12 = (c.val + 1) + 11 by omega,
          hPeriod (c.val + 1)] at hval
        exact hval
      omega
  have hfilter :
      (Finset.univ.filter fun c : Fin 11 =>
        bstarSampledChangeCount (n := 6) a c j = 3) =
      (Finset.univ.filter fun c : Fin 11 =>
        SendovN6Cyclic101.qAt q (c.val + 10) = true ∧
        SendovN6Cyclic101.qAt q (c.val + 11) = false ∧
        SendovN6Cyclic101.qAt q (c.val + 12) = true) := by
    have hsampleDef (c : Fin 11) :
        bstarSampledChangeCount (n := 6) a c j =
          SendovTransitionSlotIdentity.sampledChanges b c.val 4 := by
      simp [bstarSampledChangeCount, b,
        SendovTransitionSlotIdentity.sampledChanges,
        SendovTransitionSlotIdentity.flip, sendovFlip]
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hsampleDef c]
    exact hPattern c
  have h101 := SendovN6Cyclic101.five_nonadjacent_has_four_101_windows q
    hqCount hqAdjacent
  have hcard :
      (Finset.univ.filter fun c : Fin 11 =>
        SendovN6Cyclic101.qAt q (c.val + 10) = true ∧
        SendovN6Cyclic101.qAt q (c.val + 11) = false ∧
        SendovN6Cyclic101.qAt q (c.val + 12) = true).card = 4 := by
    exact h101
  constructor
  · rw [hfilter]
    exact hcard
  · intro c hc
    have hsampleDef :
        bstarSampledChangeCount (n := 6) a c j =
          SendovTransitionSlotIdentity.sampledChanges b c.val 4 := by
      simp [bstarSampledChangeCount, b,
        SendovTransitionSlotIdentity.sampledChanges,
        SendovTransitionSlotIdentity.flip, sendovFlip]
    have hc' : SendovTransitionSlotIdentity.sampledChanges b c.val 4 = 3 := by
      rw [← hsampleDef]
      exact hc
    have hcode := (hPattern c).mp hc'
    have hpre := hqAt (c.val + 10) (by omega)
    rw [hpre] at hcode
    have hflip : f (c.val + 10) = 1 := of_decide_eq_true hcode.1
    unfold bstarLeftSlotCharge bstarLeftSlotFlip
    rw [show c.val + 11 - 1 = c.val + 10 by omega]
    change 1 - f (c.val + 10) = 0
    rw [hflip]


/-- At a fixed cut, at most 20 three-transition vertices can carry a
positive left-slot charge.  The proof maps each such vertex to its actual
sampled transition code and uses the checked uniqueness of positive charges. -/
private theorem n6_three_layer_charge_cut_card_bound {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (c : Fin 11) :
    Fintype.card {j : Fin N //
      bstarFullTransitionCount (n := 6) a j = 3 ∧
        bstarLeftSlotCharge (n := 6) a c j = 1} ≤ 20 := by
  classical
  let X : Type := {j : Fin N //
    bstarFullTransitionCount (n := 6) a j = 3 ∧
      bstarLeftSlotCharge (n := 6) a c j = 1}
  let Y : Type := {q : Bool × Finset (Fin 4) // q.2.card = 2 ∨ q.2.card = 3}
  let f : X → Y := fun x => ⟨n6SigCode (sampledSig (n := 6) a c x.1), by
    have hchanges := bstar_positive_left_charge_sampled_changes
      (n := 6) (N := N) (by omega) a hNZ hWAR hWAL x.1 c x.2.1 x.2.2
    have hsample := n6_sampled_change_count_eq a c x.1
    rw [← hsample] at hchanges
    have hcardchanges := n6SigTransitions_card_eq_changes
      (sampledSig (n := 6) a c x.1)
    change (n6SigTransitions (sampledSig (n := 6) a c x.1)).card = 2 ∨
      (n6SigTransitions (sampledSig (n := 6) a c x.1)).card = 3
    rcases hchanges with hthree | htwo
    · exact Or.inr (by rw [hcardchanges]; exact hthree)
    · exact Or.inl (by rw [hcardchanges]; omega)
  ⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hcode : n6SigCode (sampledSig (n := 6) a c x.1) =
        n6SigCode (sampledSig (n := 6) a c y.1) := congrArg Subtype.val hxy
    have hsig : sampledSig (n := 6) a c x.1 =
        sampledSig (n := 6) a c y.1 := n6SigCode_injective hcode
    let Pos : Type := {j : Fin N // bstarLeftSlotCharge (n := 6) a c j = 1}
    have hinjective : Function.Injective
        (fun j : Pos => sampledSig (n := 6) a c j.1) :=
      bstar_left_charge_signature_injective
        (n := 6) (N := N) (by omega) a hNZ hWAR hWAL c 1 (Or.inr rfl)
    have heq : (⟨x.1, x.2.2⟩ : Pos) = ⟨y.1, y.2.2⟩ := hinjective hsig
    have hval : x.1 = y.1 := by
      have hp := congrArg (fun z : Pos => z.1) heq
      change x.1 = y.1 at hp
      exact hp
    exact Subtype.ext hval
  have hY : Fintype.card Y = 20 := by
    dsimp [Y]
    exact n6_sig_three_transition_code_card
  have hcard := Fintype.card_le_of_injective f hf
  calc
    Fintype.card X ≤ Fintype.card Y := hcard
    _ = 20 := hY

private theorem n6_sig_one_transition_code_card :
    Fintype.card (Bool × {T : Finset (Fin 4) // T.card = 0 ∨ T.card = 1}) = 10 := by
  classical
  decide +kernel

private theorem n6_sig_five_transition_code_card :
    Fintype.card (Bool × {T : Finset (Fin 4) // T.card = 4}) = 2 := by
  classical
  decide +kernel

private theorem n6_one_layer_charge_cut_card_bound {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (c : Fin 11) :
    Fintype.card {j : Fin N //
      bstarFullTransitionCount (n := 6) a j = 1 ∧
        bstarLeftSlotCharge (n := 6) a c j = 1} ≤ 10 := by
  classical
  let X : Type := {j : Fin N //
    bstarFullTransitionCount (n := 6) a j = 1 ∧
      bstarLeftSlotCharge (n := 6) a c j = 1}
  let Y : Type := {q : Bool × Finset (Fin 4) // q.2.card = 0 ∨ q.2.card = 1}
  let f : X → Y := fun x => ⟨n6SigCode (sampledSig (n := 6) a c x.1), by
    have hchanges := bstar_positive_left_charge_sampled_changes
      (n := 6) (N := N) (by omega) a hNZ hWAR hWAL x.1 c x.2.1 x.2.2
    have hsample := n6_sampled_change_count_eq a c x.1
    rw [← hsample] at hchanges
    have hcardchanges := n6SigTransitions_card_eq_changes
      (sampledSig (n := 6) a c x.1)
    change (n6SigTransitions (sampledSig (n := 6) a c x.1)).card = 0 ∨
      (n6SigTransitions (sampledSig (n := 6) a c x.1)).card = 1
    rcases hchanges with hone | hzero
    · exact Or.inr (by rw [hcardchanges]; exact hone)
    · exact Or.inl (by rw [hcardchanges]; omega)
  ⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hcode : n6SigCode (sampledSig (n := 6) a c x.1) =
        n6SigCode (sampledSig (n := 6) a c y.1) := congrArg Subtype.val hxy
    have hsig : sampledSig (n := 6) a c x.1 =
        sampledSig (n := 6) a c y.1 := n6SigCode_injective hcode
    let Pos : Type := {j : Fin N // bstarLeftSlotCharge (n := 6) a c j = 1}
    have hinjective : Function.Injective
        (fun j : Pos => sampledSig (n := 6) a c j.1) :=
      bstar_left_charge_signature_injective
        (n := 6) (N := N) (by omega) a hNZ hWAR hWAL c 1 (Or.inr rfl)
    have heq : (⟨x.1, x.2.2⟩ : Pos) = ⟨y.1, y.2.2⟩ := hinjective hsig
    have hval : x.1 = y.1 := by
      have hp := congrArg (fun z : Pos => z.1) heq
      change x.1 = y.1 at hp
      exact hp
    exact Subtype.ext hval
  have hY : Fintype.card Y = 10 := by
    dsimp [Y]
    exact n6_sig_one_transition_code_card
  have hcard := Fintype.card_le_of_injective f hf
  calc
    Fintype.card X ≤ Fintype.card Y := hcard
    _ = 10 := hY

private theorem n6_five_layer_charge_cut_card_bound {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (c : Fin 11) :
    Fintype.card {j : Fin N //
      bstarFullTransitionCount (n := 6) a j = 5 ∧
        bstarLeftSlotCharge (n := 6) a c j = 1} ≤ 2 := by
  classical
  let X : Type := {j : Fin N //
    bstarFullTransitionCount (n := 6) a j = 5 ∧
      bstarLeftSlotCharge (n := 6) a c j = 1}
  let Y : Type := {q : Bool × Finset (Fin 4) // q.2.card = 4}
  let f : X → Y := fun x => ⟨n6SigCode (sampledSig (n := 6) a c x.1), by
    have hchanges := bstar_positive_left_charge_sampled_changes
      (n := 6) (N := N) (by omega) a hNZ hWAR hWAL x.1 c x.2.1 x.2.2
    have hsample := n6_sampled_change_count_eq a c x.1
    rw [← hsample] at hchanges
    have hcardchanges := n6SigTransitions_card_eq_changes
      (sampledSig (n := 6) a c x.1)
    have hmax : (n6SigTransitions (sampledSig (n := 6) a c x.1)).card ≤ 4 := by
      calc
        _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ _
        _ = 4 := by simp
    change (n6SigTransitions (sampledSig (n := 6) a c x.1)).card = 4
    rcases hchanges with hfive | hfour
    · have hc5 : (n6SigTransitions (sampledSig (n := 6) a c x.1)).card = 5 :=
        hcardchanges.trans hfive
      omega
    · rw [hcardchanges]
      omega
  ⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hcode : n6SigCode (sampledSig (n := 6) a c x.1) =
        n6SigCode (sampledSig (n := 6) a c y.1) := congrArg Subtype.val hxy
    have hsig : sampledSig (n := 6) a c x.1 =
        sampledSig (n := 6) a c y.1 := n6SigCode_injective hcode
    let Pos : Type := {j : Fin N // bstarLeftSlotCharge (n := 6) a c j = 1}
    have hinjective : Function.Injective
        (fun j : Pos => sampledSig (n := 6) a c j.1) :=
      bstar_left_charge_signature_injective
        (n := 6) (N := N) (by omega) a hNZ hWAR hWAL c 1 (Or.inr rfl)
    have heq : (⟨x.1, x.2.2⟩ : Pos) = ⟨y.1, y.2.2⟩ := hinjective hsig
    have hval : x.1 = y.1 := by
      have hp := congrArg (fun z : Pos => z.1) heq
      change x.1 = y.1 at hp
      exact hp
    exact Subtype.ext hval
  have hY : Fintype.card Y = 2 := by
    dsimp [Y]
    exact n6_sig_five_transition_code_card
  have hcard := Fintype.card_le_of_injective f hf
  calc
    Fintype.card X ≤ Fintype.card Y := hcard
    _ = 2 := hY
private lemma sum_card_filter_swap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (P : α → β → Prop) [DecidableRel P] :
    (∑ a ∈ s, (t.filter fun b => P a b).card) =
      ∑ b ∈ t, (s.filter fun a => P a b).card := by
  classical
  calc
    (∑ a ∈ s, (t.filter fun b => P a b).card) =
        ∑ a ∈ s, ∑ b ∈ t, if P a b then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.card_eq_sum_ones]
      simp only [Finset.sum_filter]
    _ = ∑ b ∈ t, ∑ a ∈ s, if P a b then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ b ∈ t, (s.filter fun a => P a b).card := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.card_eq_sum_ones]
      simp only [Finset.sum_filter]

private theorem n6_vertex_left_charge_count {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (h : ℕ) (j : Fin N)
    (hlevel : bstarFullTransitionCount (n := 6) a j = h) :
    ((Finset.univ : Finset (Fin 11)).filter fun c =>
      bstarLeftSlotCharge (n := 6) a c j = 1).card = 11 - h := by
  classical
  have hchargeBit (c : Fin 11) :
      bstarLeftSlotCharge (n := 6) a c j = 0 ∨
        bstarLeftSlotCharge (n := 6) a c j = 1 := by
    dsimp [bstarLeftSlotCharge, bstarLeftSlotFlip]
    cases hp : bstar 11 N a j (c.val + 10) <;>
      cases hq : bstar 11 N a j (c.val + 11)
    · simp [sendovFlip, hp, hq]
    · simp [sendovFlip, hp, hq]
    · simp [sendovFlip, hp, hq]
    · simp [sendovFlip, hp, hq]
  have hcardSum :
      ((Finset.univ : Finset (Fin 11)).filter fun c =>
        bstarLeftSlotCharge (n := 6) a c j = 1).card =
          ∑ c : Fin 11, bstarLeftSlotCharge (n := 6) a c j := by
    calc
      _ = ∑ c ∈ (Finset.univ : Finset (Fin 11)),
          if bstarLeftSlotCharge (n := 6) a c j = 1 then 1 else 0 := by
        rw [Finset.card_eq_sum_ones]
        simp only [Finset.sum_filter]
      _ = ∑ c : Fin 11, bstarLeftSlotCharge (n := 6) a c j := by
        apply Finset.sum_congr rfl
        intro c hc
        rcases hchargeBit c with hzero | hone
        · simp [hzero]
        · simp [hone]
  have hnatSum :
      (∑ c : Fin 11, bstarLeftSlotCharge (n := 6) a c j) =
        ∑ c ∈ Finset.range 11, bstarLeftSlotChargeNat (n := 6) a j c := by
    calc
      _ = ∑ c : Fin 11, bstarLeftSlotChargeNat (n := 6) a j c.val := by
        apply Finset.sum_congr rfl
        intro c hc
        exact (bstar_left_charge_nat_eq_fin (n := 6) (N := N)
          (by omega) a c j).symm
      _ = ∑ c ∈ Finset.range 11, bstarLeftSlotChargeNat (n := 6) a j c :=
        Fin.sum_univ_eq_sum_range _ 11
  have htotal := bstar_left_charge_total (n := 6) (N := N)
    (by omega) a hNZ hWAR hWAL j
  have htotal' :
      (∑ c ∈ Finset.range 11, bstarLeftSlotChargeNat (n := 6) a j c) + h = 11 := by
    simpa [hlevel] using htotal
  rw [hcardSum, hnatSum]
  omega

private theorem n6_layer_charge_count_bound {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (h cap : ℕ)
    (hcap : ∀ c : Fin 11,
      Fintype.card {j : Fin N //
        bstarFullTransitionCount (n := 6) a j = h ∧
          bstarLeftSlotCharge (n := 6) a c j = 1} ≤ cap) :
    (11 - h) *
      (Finset.univ.filter fun j : Fin N =>
        bstarFullTransitionCount (n := 6) a j = h).card ≤ 11 * cap := by
  classical
  let V : Finset (Fin N) := Finset.univ.filter fun j =>
    bstarFullTransitionCount (n := 6) a j = h
  let Q (c : Fin 11) : Finset (Fin N) :=
    V.filter fun j => bstarLeftSlotCharge (n := 6) a c j = 1
  have hQ (c : Fin 11) : (Q c).card ≤ cap := by
    classical
    let s := V.filter fun j => bstarLeftSlotCharge (n := 6) a c j = 1
    let e : {j : Fin N //
        bstarFullTransitionCount (n := 6) a j = h ∧
          bstarLeftSlotCharge (n := 6) a c j = 1} ≃ s := {
      toFun := fun j => ⟨j.1, Finset.mem_filter.mpr
        ⟨by simpa [V] using j.2.1, j.2.2⟩⟩
      invFun := fun j => ⟨j.1, by
        rcases Finset.mem_filter.mp j.2 with ⟨hv, hcharge⟩
        exact ⟨by simpa [V] using hv, hcharge⟩⟩
      left_inv := by intro j; rfl
      right_inv := by intro j; cases j; rfl
    }
    have hcard :
        Fintype.card {j : Fin N //
          bstarFullTransitionCount (n := 6) a j = h ∧
            bstarLeftSlotCharge (n := 6) a c j = 1} = (Q c).card := by
      calc
        _ = Fintype.card s := Fintype.card_congr e
        _ = s.card := Fintype.card_coe s
        _ = (Q c).card := by rfl
    have hh := hcap c
    rw [hcard] at hh
    exact hh
  have hupper :
      (∑ c ∈ (Finset.univ : Finset (Fin 11)), (Q c).card) ≤ 11 * cap := by
    calc
      (∑ c ∈ (Finset.univ : Finset (Fin 11)), (Q c).card) ≤
          ∑ _c ∈ (Finset.univ : Finset (Fin 11)), cap := by
        apply Finset.sum_le_sum
        intro c hc
        exact hQ c
      _ = 11 * cap := by simp
  have hswap :
      (∑ c ∈ (Finset.univ : Finset (Fin 11)), (Q c).card) =
        ∑ j ∈ V,
          ((Finset.univ : Finset (Fin 11)).filter fun c =>
            bstarLeftSlotCharge (n := 6) a c j = 1).card := by
    simpa [Q] using
      (sum_card_filter_swap (Finset.univ : Finset (Fin 11)) V
        (fun c j => bstarLeftSlotCharge (n := 6) a c j = 1))
  have hinner (j : Fin N) (hj : j ∈ V) :
      ((Finset.univ : Finset (Fin 11)).filter fun c =>
        bstarLeftSlotCharge (n := 6) a c j = 1).card = 11 - h :=
    n6_vertex_left_charge_count a hNZ hWAR hWAL h j
      (by simpa [V] using (Finset.mem_filter.mp hj).2)
  have hsum :
      (∑ c ∈ (Finset.univ : Finset (Fin 11)), (Q c).card) =
        V.card * (11 - h) := by
    rw [hswap]
    calc
      _ = ∑ j ∈ V, (11 - h) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hinner j hj
      _ = V.card * (11 - h) := by simp
  have hmain : V.card * (11 - h) ≤ 11 * cap := by
    rw [← hsum]
    exact hupper
  simpa [V, Nat.mul_comm] using hmain

private theorem n6_layer_charge_sum_eq {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (h : ℕ) :
    (∑ c ∈ (Finset.univ : Finset (Fin 11)),
      ((Finset.univ.filter fun j : Fin N =>
        bstarFullTransitionCount (n := 6) a j = h).filter fun j =>
          bstarLeftSlotCharge (n := 6) a c j = 1).card) =
      (11 - h) * (Finset.univ.filter fun j : Fin N =>
        bstarFullTransitionCount (n := 6) a j = h).card := by
  classical
  let V : Finset (Fin N) := Finset.univ.filter fun j =>
    bstarFullTransitionCount (n := 6) a j = h
  let Q (c : Fin 11) : Finset (Fin N) :=
    V.filter fun j => bstarLeftSlotCharge (n := 6) a c j = 1
  have hswap :
      (∑ c ∈ (Finset.univ : Finset (Fin 11)), (Q c).card) =
        ∑ j ∈ V,
          ((Finset.univ : Finset (Fin 11)).filter fun c =>
            bstarLeftSlotCharge (n := 6) a c j = 1).card := by
    simpa [Q] using
      (sum_card_filter_swap (Finset.univ : Finset (Fin 11)) V
        (fun c j => bstarLeftSlotCharge (n := 6) a c j = 1))
  rw [hswap]
  calc
    _ = ∑ j ∈ V, (11 - h) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact n6_vertex_left_charge_count a hNZ hWAR hWAL h j
        (by simpa [V] using (Finset.mem_filter.mp hj).2)
    _ = V.card * (11 - h) := by simp
    _ = (11 - h) * V.card := Nat.mul_comm _ _
    _ = _ := by rfl

private theorem n6_one_layer_charge_finset_card_eq {N : ℕ}
    (a : Fin N → Fin N → Fin 11) (c : Fin 11) :
    Fintype.card {j : Fin N //
      bstarFullTransitionCount (n := 6) a j = 1 ∧
        bstarLeftSlotCharge (n := 6) a c j = 1} =
      ((Finset.univ.filter fun j : Fin N =>
        bstarFullTransitionCount (n := 6) a j = 1).filter fun j =>
          bstarLeftSlotCharge (n := 6) a c j = 1).card := by
  classical
  let V : Finset (Fin N) := Finset.univ.filter fun j =>
    bstarFullTransitionCount (n := 6) a j = 1
  let s := V.filter fun j => bstarLeftSlotCharge (n := 6) a c j = 1
  let e : {j : Fin N //
      bstarFullTransitionCount (n := 6) a j = 1 ∧
        bstarLeftSlotCharge (n := 6) a c j = 1} ≃ s := {
    toFun := fun j => ⟨j.1, Finset.mem_filter.mpr
      ⟨by simpa [V] using j.2.1, j.2.2⟩⟩
    invFun := fun j => ⟨j.1, by
      rcases Finset.mem_filter.mp j.2 with ⟨hv, hcharge⟩
      exact ⟨by simpa [V] using hv, hcharge⟩⟩
    left_inv := by intro j; rfl
    right_inv := by intro j; cases j; rfl
  }
  calc
    _ = Fintype.card s := Fintype.card_congr e
    _ = s.card := Fintype.card_coe s
    _ = _ := by rfl

/-- If the one-transition layer reaches its global bound of eleven vertices,
then every one of the eleven cuts saturates its ten-code injection bound. -/
private theorem n6_one_layer_all_cuts_saturated {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (hV : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 1).card = 11) :
    ∀ c : Fin 11, Fintype.card {j : Fin N //
      bstarFullTransitionCount (n := 6) a j = 1 ∧
        bstarLeftSlotCharge (n := 6) a c j = 1} = 10 := by
  classical
  let V : Finset (Fin N) := Finset.univ.filter fun j =>
    bstarFullTransitionCount (n := 6) a j = 1
  let Q (c : Fin 11) : Finset (Fin N) :=
    V.filter fun j => bstarLeftSlotCharge (n := 6) a c j = 1
  have htotal : (∑ c ∈ (Finset.univ : Finset (Fin 11)), (Q c).card) = 110 := by
    have hsum := n6_layer_charge_sum_eq a hNZ hWAR hWAL 1
    simpa [V, Q, hV] using hsum
  have hle (c : Fin 11) : (Q c).card ≤ 10 := by
    rw [← n6_one_layer_charge_finset_card_eq a c]
    exact n6_one_layer_charge_cut_card_bound a hNZ hWAR hWAL c
  have hEq (c : Fin 11) : (Q c).card = 10 := by
    by_contra hne
    have hle_c := hle c
    have hlt : (Q c).card < 10 := by omega
    have hsumlt :
        (∑ d ∈ (Finset.univ : Finset (Fin 11)), (Q d).card) <
          ∑ _d ∈ (Finset.univ : Finset (Fin 11)), 10 := by
      apply Finset.sum_lt_sum
      · intro d hd
        exact hle d
      · exact ⟨c, Finset.mem_univ c, hlt⟩
    have hsumcap :
        (∑ _d ∈ (Finset.univ : Finset (Fin 11)), 10) = 110 := by simp
    rw [htotal, hsumcap] at hsumlt
    omega
  intro c
  rw [n6_one_layer_charge_finset_card_eq a c]
  exact hEq c

/-- When the one-transition layer has its maximal eleven vertices, the
positive-charge vertices at any fixed cut realize every code with zero or
one sampled transition.  This upgrades the cardinality saturation to an
exact matching statement; it does not by itself exclude the 41-vertex profile. -/
private theorem n6_one_layer_charged_signature_surjective {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (hV : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 1).card = 11)
    (c : Fin 11) :
    Function.Surjective (fun x : {j : Fin N //
        bstarFullTransitionCount (n := 6) a j = 1 ∧
          bstarLeftSlotCharge (n := 6) a c j = 1} =>
      (⟨n6SigCode (sampledSig (n := 6) a c x.1), by
        have hchanges := bstar_positive_left_charge_sampled_changes
          (n := 6) (N := N) (by omega) a hNZ hWAR hWAL x.1 c x.2.1 x.2.2
        have hsample := n6_sampled_change_count_eq a c x.1
        rw [← hsample] at hchanges
        have hcardchanges := n6SigTransitions_card_eq_changes
          (sampledSig (n := 6) a c x.1)
        change (n6SigTransitions (sampledSig (n := 6) a c x.1)).card = 0 ∨
          (n6SigTransitions (sampledSig (n := 6) a c x.1)).card = 1
        rcases hchanges with hone | hzero
        · exact Or.inr (by rw [hcardchanges]; exact hone)
        · exact Or.inl (by rw [hcardchanges]; omega)
      ⟩ : {q : Bool × Finset (Fin 4) // q.2.card = 0 ∨ q.2.card = 1})) := by
  classical
  let X : Type := {j : Fin N //
    bstarFullTransitionCount (n := 6) a j = 1 ∧
      bstarLeftSlotCharge (n := 6) a c j = 1}
  let Y : Type := {q : Bool × Finset (Fin 4) // q.2.card = 0 ∨ q.2.card = 1}
  let f : X → Y := fun x => ⟨n6SigCode (sampledSig (n := 6) a c x.1), by
    have hchanges := bstar_positive_left_charge_sampled_changes
      (n := 6) (N := N) (by omega) a hNZ hWAR hWAL x.1 c x.2.1 x.2.2
    have hsample := n6_sampled_change_count_eq a c x.1
    rw [← hsample] at hchanges
    have hcardchanges := n6SigTransitions_card_eq_changes
      (sampledSig (n := 6) a c x.1)
    change (n6SigTransitions (sampledSig (n := 6) a c x.1)).card = 0 ∨
      (n6SigTransitions (sampledSig (n := 6) a c x.1)).card = 1
    rcases hchanges with hone | hzero
    · exact Or.inr (by rw [hcardchanges]; exact hone)
    · exact Or.inl (by rw [hcardchanges]; omega)
  ⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hcode : n6SigCode (sampledSig (n := 6) a c x.1) =
        n6SigCode (sampledSig (n := 6) a c y.1) := congrArg Subtype.val hxy
    have hsig : sampledSig (n := 6) a c x.1 =
        sampledSig (n := 6) a c y.1 := n6SigCode_injective hcode
    let Pos : Type := {j : Fin N // bstarLeftSlotCharge (n := 6) a c j = 1}
    have hinjective : Function.Injective
        (fun j : Pos => sampledSig (n := 6) a c j.1) :=
      bstar_left_charge_signature_injective
        (n := 6) (N := N) (by omega) a hNZ hWAR hWAL c 1 (Or.inr rfl)
    have heq : (⟨x.1, x.2.2⟩ : Pos) = ⟨y.1, y.2.2⟩ := hinjective hsig
    have hval : x.1 = y.1 := by
      have hp := congrArg (fun z : Pos => z.1) heq
      change x.1 = y.1 at hp
      exact hp
    exact Subtype.ext hval
  have hX : Fintype.card X = 10 := by
    dsimp [X]
    exact n6_one_layer_all_cuts_saturated a hNZ hWAR hWAL hV c
  have hY : Fintype.card Y = 10 := by
    dsimp [Y]
    exact n6_sig_one_transition_code_card
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by rw [hX, hY]⟩
  change Function.Surjective f
  exact hbij.2

/-- A three-transition vertex whose sampled code has at most one transition
must meet the saturated one-transition layer in a same-signature vertex.
The signature forces the edge label to be `c`; the `bstar` endpoint rules
then determine its orientation.  This is a local matching consequence, not
yet a global contradiction to the 41-vertex profile. -/
private theorem n6_h3_low_signature_forces_h1_edge {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (hV : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 1).card = 11)
    (c : Fin 11) (v : Fin N)
    (hv : bstarFullTransitionCount (n := 6) a v = 3)
    (hcode : (n6SigTransitions (sampledSig (n := 6) a c v)).card ≤ 1) :
    ∃ w : Fin N,
      bstarFullTransitionCount (n := 6) a w = 1 ∧
      bstarLeftSlotCharge (n := 6) a c w = 1 ∧ w ≠ v ∧
      sampledSig (n := 6) a c v = sampledSig (n := 6) a c w ∧
      ((bstar 11 N a v c.val = true ∧ v < w ∧ a v w = c) ∨
       (bstar 11 N a v c.val = false ∧ w < v ∧ a w v = c)) := by
  have hcode01 :
      (n6SigTransitions (sampledSig (n := 6) a c v)).card = 0 ∨
        (n6SigTransitions (sampledSig (n := 6) a c v)).card = 1 := by omega
  let y : {q : Bool × Finset (Fin 4) // q.2.card = 0 ∨ q.2.card = 1} :=
    ⟨n6SigCode (sampledSig (n := 6) a c v), hcode01⟩
  obtain ⟨x, hx⟩ :=
    n6_one_layer_charged_signature_surjective a hNZ hWAR hWAL hV c y
  let w := x.1
  have hw : bstarFullTransitionCount (n := 6) a w = 1 := x.2.1
  have hwcharge : bstarLeftSlotCharge (n := 6) a c w = 1 := x.2.2
  have hcodes : n6SigCode (sampledSig (n := 6) a c w) =
      n6SigCode (sampledSig (n := 6) a c v) := congrArg Subtype.val hx
  have hsig : sampledSig (n := 6) a c v = sampledSig (n := 6) a c w :=
    n6SigCode_injective hcodes.symm
  have hne : w ≠ v := by
    intro heq
    change x.1 = v at heq
    have hwx : bstarFullTransitionCount (n := 6) a x.1 = 1 := by
      simpa [w] using hw
    rw [heq] at hwx
    omega
  refine ⟨w, hw, hwcharge, hne, hsig, ?_⟩
  by_cases hvw : v < w
  · have hlabel := sampled_signature_forces_label (n := 6) (by omega)
      a hNZ hWAR hWAL c hvw hsig
    have hbits := bstar_left 11 N a hNZ hWAL (by omega) hvw
    rw [hlabel] at hbits
    exact Or.inl ⟨hbits.1, hvw, hlabel⟩
  · have hwv : w < v := by omega
    have hlabel := sampled_signature_forces_label (n := 6) (by omega)
      a hNZ hWAR hWAL c hwv hsig.symm
    have hbits := bstar_right 11 N a hNZ hWAR (by omega) hwv
    rw [hlabel] at hbits
    exact Or.inr ⟨hbits.1, hwv, hlabel⟩

/-- In the saturated n=6 profile, a three-transition vertex with a sampled
signature of at most one change must match a one-transition anchor with the
same signature.  The matched-edge transition balance forces that signature to
have exactly one change: zero changes would give total transition count two,
not the actual total four. -/
private theorem n6_h3_low_signature_has_one_change {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (hV : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 1).card = 11)
    (c : Fin 11) (v : Fin N)
    (hv : bstarFullTransitionCount (n := 6) a v = 3)
    (hcode : (n6SigTransitions (sampledSig (n := 6) a c v)).card ≤ 1) :
    (n6SigTransitions (sampledSig (n := 6) a c v)).card = 1 := by
  obtain ⟨w, hw, _, _, hsig, hedge⟩ :=
    n6_h3_low_signature_forces_h1_edge a hNZ hWAR hWAL hV c v hv hcode
  have hsample : bstarSampledChangeCount (n := 6) a c v = 1 := by
    rcases hedge with ⟨_, hvw, hlabel⟩ | ⟨_, hwv, hlabel⟩
    · have hbal := matched_pair_transition_balance (n := 6) (by omega) a hNZ hWAR hWAL
        c hvw hlabel hsig
      have hnum : 3 + 1 = 2 * bstarSampledChangeCount (n := 6) a c v + 2 := by
        simpa [hv, hw] using hbal
      omega
    · have hbal := matched_pair_transition_balance (n := 6) (by omega) a hNZ hWAR hWAL
        c hwv hlabel hsig.symm
      have hnum : 1 + 3 = 2 * bstarSampledChangeCount (n := 6) a c w + 2 := by
        simpa [hw, hv] using hbal
      have hsame : bstarSampledChangeCount (n := 6) a c w =
          bstarSampledChangeCount (n := 6) a c v := by
        unfold bstarSampledChangeCount
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : k < 4 := Finset.mem_range.mp hk
        have h₀ : bstar 11 N a w (c.val + 2 + 2 * k) =
            bstar 11 N a v (c.val + 2 + 2 * k) := by
          simpa [sampledSig] using (congrFun hsig.symm ⟨k, by omega⟩)
        have h₁ : bstar 11 N a w (c.val + 4 + 2 * k) =
            bstar 11 N a v (c.val + 4 + 2 * k) := by
          have h₁' := congrFun hsig.symm ⟨k + 1, by omega⟩
          have hidx : c.val + 2 + 2 * (k + 1) = c.val + 4 + 2 * k := by omega
          simpa [sampledSig, hidx] using h₁'
        rw [h₀, h₁]
      rw [hsame] at hnum
      omega
  calc
    (n6SigTransitions (sampledSig (n := 6) a c v)).card =
        n6SigChanges (sampledSig (n := 6) a c v) :=
      n6SigTransitions_card_eq_changes _
    _ = bstarSampledChangeCount (n := 6) a c v :=
      n6_sampled_change_count_eq a c v
    _ = 1 := hsample

/-- Matched sampled signatures on the two sides of a middle vertex force
the two incident labels to be their respective cuts.  NZ separates those
cuts by at least two, while TB puts the outer label in the interval between
them. This is a local consistency condition for cross-layer matches. -/
private theorem cross_layer_matched_cut_gap_and_interval {n N : ℕ}
    (hn : 4 ≤ n)
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨
        (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    {u w v : Fin N} (huw : u < w) (hwv : w < v)
    {c₁ c₃ : Fin (2 * n - 1)}
    (h1 : sampledSig a c₁ u = sampledSig a c₁ w)
    (h3 : sampledSig a c₃ w = sampledSig a c₃ v) :
    ((c₁ : ℕ) + 2 ≤ c₃ ∨ (c₃ : ℕ) + 2 ≤ c₁) ∧
      ((c₁ ≤ a u v ∧ a u v ≤ c₃) ∨
       (c₃ ≤ a u v ∧ a u v ≤ c₁)) := by
  have hlabel1 := sampled_signature_forces_label hn a hNZ hWAR hWAL c₁ huw h1
  have hlabel3 := sampled_signature_forces_label hn a hNZ hWAR hWAL c₃ hwv h3
  constructor
  · simpa [hlabel1, hlabel3] using hNZ u w v huw hwv
  · rcases hTB u w v huw hwv with h | h
    · exact Or.inl (by simpa [hlabel1, hlabel3] using h)
    · exact Or.inr (by simpa [hlabel1, hlabel3] using h)

/-- The charge method narrows the n=6 case to N≤40 or the unique possible
boundary profile (N₁,N₃,N₅)=(11,27,3) at N=41.  Ruling out that profile is
still necessary for the exact n=6 H2 bound. -/
theorem n6_h2_reduces_to_41_profile {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨
        (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10)) :
    N ≤ 40 ∨ (N = 41 ∧
      (Finset.univ.filter fun j : Fin N =>
        bstarFullTransitionCount (n := 6) a j = 1).card = 11 ∧
      (Finset.univ.filter fun j : Fin N =>
        bstarFullTransitionCount (n := 6) a j = 3).card = 27 ∧
      (Finset.univ.filter fun j : Fin N =>
        bstarFullTransitionCount (n := 6) a j = 5).card = 3) := by
  classical
  let V1 := Finset.univ.filter fun j : Fin N =>
    bstarFullTransitionCount (n := 6) a j = 1
  let V3 := Finset.univ.filter fun j : Fin N =>
    bstarFullTransitionCount (n := 6) a j = 3
  let V5 := Finset.univ.filter fun j : Fin N =>
    bstarFullTransitionCount (n := 6) a j = 5
  have hcap1 : ∀ c : Fin 11,
      Fintype.card {j : Fin N //
        bstarFullTransitionCount (n := 6) a j = 1 ∧
          bstarLeftSlotCharge (n := 6) a c j = 1} ≤ 10 :=
    fun c => n6_one_layer_charge_cut_card_bound a hNZ hWAR hWAL c
  have hcap3 : ∀ c : Fin 11,
      Fintype.card {j : Fin N //
        bstarFullTransitionCount (n := 6) a j = 3 ∧
          bstarLeftSlotCharge (n := 6) a c j = 1} ≤ 20 :=
    fun c => n6_three_layer_charge_cut_card_bound a hNZ hWAR hWAL c
  have hcap5 : ∀ c : Fin 11,
      Fintype.card {j : Fin N //
        bstarFullTransitionCount (n := 6) a j = 5 ∧
          bstarLeftSlotCharge (n := 6) a c j = 1} ≤ 2 :=
    fun c => n6_five_layer_charge_cut_card_bound a hNZ hWAR hWAL c
  have hN1charge := n6_layer_charge_count_bound a hNZ hWAR hWAL 1 10 hcap1
  have hN3charge := n6_layer_charge_count_bound a hNZ hWAR hWAL 3 20 hcap3
  have hN5charge := n6_layer_charge_count_bound a hNZ hWAR hWAL 5 2 hcap5
  have hN1 : V1.card ≤ 11 := by
    have hh : (11 - 1) * V1.card ≤ 11 * 10 := by simpa [V1] using hN1charge
    omega
  have hN3 : V3.card ≤ 27 := by
    have hh : (11 - 3) * V3.card ≤ 11 * 20 := by simpa [V3] using hN3charge
    omega
  have hN5 : V5.card ≤ 3 := by
    have hh : (11 - 5) * V5.card ≤ 11 * 2 := by simpa [V5] using hN5charge
    omega
  have hlevels : ∀ j : Fin N, j ∈ V1 ∪ (V3 ∪ V5) := by
    intro j
    have hbound := bstar_full_transition_count_bound
      (n := 6) (N := N) (by omega) a hNZ hWAR hWAL j
    have hodd := bstar_full_transition_count_odd
      (n := 6) (N := N) (by omega) a hNZ hWAR hWAL j
    have hcases : bstarFullTransitionCount (n := 6) a j = 1 ∨
        bstarFullTransitionCount (n := 6) a j = 3 ∨
        bstarFullTransitionCount (n := 6) a j = 5 := by omega
    simpa [V1, V3, V5] using hcases
  have hNsum : N ≤ V1.card + V3.card + V5.card := by
    have hcover : (Finset.univ : Finset (Fin N)) ⊆ V1 ∪ (V3 ∪ V5) := by
      intro j hj
      exact hlevels j
    calc
      N = (Finset.univ : Finset (Fin N)).card := by simp
      _ ≤ (V1 ∪ (V3 ∪ V5)).card := Finset.card_le_card hcover
      _ ≤ V1.card + V3.card + V5.card := by
        calc
          _ ≤ V1.card + (V3 ∪ V5).card := Finset.card_union_le _ _
          _ ≤ V1.card + (V3.card + V5.card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = V1.card + V3.card + V5.card := by omega
  have hsumBound : V1.card + V3.card + V5.card ≤ 41 := by omega
  by_cases hN : N ≤ 40
  · exact Or.inl hN
  · have hN41 : N = 41 := by omega
    have hprof1 : V1.card = 11 := by omega
    have hprof3 : V3.card = 27 := by omega
    have hprof5 : V5.card = 3 := by omega
    right
    refine ⟨hN41, ?_, ?_, ?_⟩
    · simpa [V1] using hprof1
    · simpa [V3] using hprof3
    · simpa [V5] using hprof5


/-! ### TB fan closure at an extreme label

At a label-zero edge `x--y`, triangle betweenness forces one of the two
spokes through an intermediate vertex to have label zero.  The actual
`bstar_left`/`bstar_right` endpoint rules then force the intermediate word's
first two bits to be `00` or `11`.  This is the local fan step needed before
using the event pattern at a general threshold cut.
-/

private theorem fan_closure_at_zero {M N : ℕ}
    (a : Fin N → Fin N → Fin M)
    (hTB : SendovH3LocalThreshold.TB a)
    (hNZ : SendovH3LocalThreshold.NZ a)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 0 < M) {x z y : Fin N} (hxz : x < z) (hzy : z < y)
    (hxy : (a x y).val = 0) :
    ((a x z).val = 0 ∧ bstar M N a z 0 = false ∧ bstar M N a z 1 = false) ∨
    ((a z y).val = 0 ∧ bstar M N a z 0 = true ∧ bstar M N a z 1 = true) := by
  have hxy0 : (a x y).val = 0 := hxy
  have hspoke : (a x z).val = 0 ∨ (a z y).val = 0 := by
    rcases hTB x z y hxz hzy with h | h
    · left
      omega
    · right
      omega
  rcases hspoke with hxz0 | hzy0
  · have hright := bstar_right M N a hNZ hWAR hM hxz
    refine Or.inl ⟨hxz0, ?_, ?_⟩
    · simpa [hxz0] using hright.1
    · simpa [hxz0] using hright.2
  · have hleft := bstar_left M N a hNZ hWAL hM hzy
    refine Or.inr ⟨hzy0, ?_, ?_⟩
    · simpa [hzy0] using hleft.1
    · simpa [hzy0] using hleft.2


/-! ### Fan closure at an arbitrary threshold cut

If an edge of label `c` is bracketed by a vertex in the strict total
order `Before a c`, then triangle betweenness forces one of the two
incident edges to have that same label.  The endpoint rules for `bstar`
then force the bracketed vertex to have equal bits at `c` and `c+1`.
This is the cut-invariant form of `fan_closure_at_zero`; it does not claim
that every vertex between the endpoints is an endpoint of a `c`-edge.
-/

private theorem fan_closure_at_cut {M N : ℕ}
    (a : Fin N → Fin N → Fin M)
    (hTB : SendovH3LocalThreshold.TB a)
    (hNZ : SendovH3LocalThreshold.NZ a)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 0 < M) {c : Fin M} {x z y : Fin N}
    (hxz : SendovH3LocalThreshold.Before a c.val x z)
    (hzy : SendovH3LocalThreshold.Before a c.val z y)
    (hxy : SendovH3LocalThreshold.EdgeAt a c x y) :
    (SendovH3LocalThreshold.EdgeAt a c x z ∧
      bstar M N a z c.val = false ∧ bstar M N a z (c.val + 1) = false) ∨
    (SendovH3LocalThreshold.EdgeAt a c z y ∧
      bstar M N a z c.val = true ∧ bstar M N a z (c.val + 1) = true) := by
  have hflip := SendovH3LocalThreshold.flip_iff.mpr hxy
  have hmiddle : SendovH3LocalThreshold.EdgeAt a c x z ∨
      SendovH3LocalThreshold.EdgeAt a c z y := by
    by_cases hxzc : SendovH3LocalThreshold.EdgeAt a c x z
    · exact Or.inl hxzc
    · by_cases hzyc : SendovH3LocalThreshold.EdgeAt a c z y
      · exact Or.inr hzyc
      · have hxz' := SendovH3LocalThreshold.before_succ_of_no_forward_edge hxz hxzc
        have hzy' := SendovH3LocalThreshold.before_succ_of_no_forward_edge hzy hzyc
        have hxy' := SendovH3LocalThreshold.before_trans hTB hxz' hzy'
        exact (SendovH3LocalThreshold.before_asymm hxy' hflip.2).elim
  rcases hmiddle with hxzc | hzyc
  · have hbits := bstar_right M N a hNZ hWAR hM hxzc.1
    refine Or.inl ⟨hxzc, ?_, ?_⟩
    · simpa [hxzc.2] using hbits.1
    · simpa [hxzc.2] using hbits.2
  · have hbits := bstar_left M N a hNZ hWAL hM hzyc.1
    refine Or.inr ⟨hzyc, ?_, ?_⟩
    · simpa [hzyc.2] using hbits.1
    · simpa [hzyc.2] using hbits.2


private noncomputable def fanMiddleSet {M N : ℕ}
    (a : Fin N → Fin N → Fin M) (c : Fin M) (x y : Fin N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun z =>
    SendovH3LocalThreshold.Before a c.val x z ∧ SendovH3LocalThreshold.Before a c.val z y)

private noncomputable def fanNeighborSet {M N : ℕ}
    (a : Fin N → Fin N → Fin M) (c : Fin M) (x : Fin N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun z =>
    SendovH3LocalThreshold.EdgeAt a c x z ∨ SendovH3LocalThreshold.EdgeAt a c z x)

/-! ### Quantitative forced-fan bound

Every vertex strictly between the endpoints of a label-`c` edge in the
threshold order must be a label-`c` neighbor of at least one endpoint.
Counting those distinct intermediate vertices together with the two
endpoints gives a lower bound on the sum of the endpoint degrees in the
label-`c` graph.
-/

private theorem fan_intermediate_vertex_degree_bound {M N : ℕ}
    (a : Fin N → Fin N → Fin M)
    (hTB : SendovH3LocalThreshold.TB a)
    (hNZ : SendovH3LocalThreshold.NZ a)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 0 < M) {c : Fin M} {x y : Fin N}
    (hxy : SendovH3LocalThreshold.EdgeAt a c x y) :
    (fanMiddleSet a c x y).card + 2 ≤
      (fanNeighborSet a c x).card + (fanNeighborSet a c y).card := by
  classical
  let middle := fanMiddleSet a c x y
  let leftNbr := fanNeighborSet a c x
  let rightNbr := fanNeighborSet a c y
  have hyLeft : y ∈ leftNbr := by
    change y ∈ Finset.univ.filter (fun z : Fin N =>
      SendovH3LocalThreshold.EdgeAt a c x z ∨ SendovH3LocalThreshold.EdgeAt a c z x)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inl hxy
  have hxRight : x ∈ rightNbr := by
    change x ∈ Finset.univ.filter (fun z : Fin N =>
      SendovH3LocalThreshold.EdgeAt a c y z ∨ SendovH3LocalThreshold.EdgeAt a c z y)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr hxy
  have hxNotMiddle : x ∉ middle := by
    intro hx
    change x ∈ Finset.univ.filter (fun z : Fin N =>
      SendovH3LocalThreshold.Before a c.val x z ∧ SendovH3LocalThreshold.Before a c.val z y) at hx
    have hx' := (Finset.mem_filter.mp hx).2.1
    exact SendovH3LocalThreshold.before_irrefl a c.val x hx'
  have hyNotMiddle : y ∉ middle := by
    intro hy
    change y ∈ Finset.univ.filter (fun z : Fin N =>
      SendovH3LocalThreshold.Before a c.val x z ∧ SendovH3LocalThreshold.Before a c.val z y) at hy
    have hy' := (Finset.mem_filter.mp hy).2.2
    exact SendovH3LocalThreshold.before_irrefl a c.val y hy'
  have hxyNe : x ≠ y := ne_of_lt hxy.1
  have hxNotInsert : x ∉ insert y middle := by
    intro hx
    rcases Finset.mem_insert.mp hx with hEq | hMem
    · exact hxyNe hEq
    · exact hxNotMiddle hMem
  have hlargeSub : insert x (insert y middle) ⊆ leftNbr ∪ rightNbr := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hEq | hz
    · subst z
      exact Finset.mem_union.mpr (Or.inr hxRight)
    · rcases Finset.mem_insert.mp hz with hEq | hz
      · subst z
        exact Finset.mem_union.mpr (Or.inl hyLeft)
      · have hz' : z ∈ Finset.univ.filter (fun z : Fin N =>
          SendovH3LocalThreshold.Before a c.val x z ∧ SendovH3LocalThreshold.Before a c.val z y) := by
          change z ∈ Finset.univ.filter (fun z : Fin N =>
            SendovH3LocalThreshold.Before a c.val x z ∧ SendovH3LocalThreshold.Before a c.val z y) at hz
          exact hz
        rcases (Finset.mem_filter.mp hz').2 with ⟨hxz, hzy⟩
        rcases fan_closure_at_cut a hTB hNZ hWAR hWAL hM hxz hzy hxy with h | h
        · apply Finset.mem_union.mpr
          left
          change z ∈ Finset.univ.filter (fun z : Fin N =>
            SendovH3LocalThreshold.EdgeAt a c x z ∨ SendovH3LocalThreshold.EdgeAt a c z x)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inl h.1
        · apply Finset.mem_union.mpr
          right
          change z ∈ Finset.univ.filter (fun z : Fin N =>
            SendovH3LocalThreshold.EdgeAt a c y z ∨ SendovH3LocalThreshold.EdgeAt a c z y)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inr h.1
  have hlargeCard : (insert x (insert y middle)).card = middle.card + 2 := by
    rw [Finset.card_insert_of_notMem hxNotInsert,
      Finset.card_insert_of_notMem hyNotMiddle]
  have hCard := Finset.card_le_card hlargeSub
  rw [hlargeCard] at hCard
  change middle.card + 2 ≤ leftNbr.card + rightNbr.card
  exact hCard.trans (Finset.card_union_le leftNbr rightNbr)


/-! ### Shared-edge obstruction for a four-word n=6 profile

These four antipodal words have endpoint-event domains that force two
opposing pairs of spoke labels. Triangle betweenness then traps the shared
edge between incompatible bounds. The words occur in some relaxed
maximum-clique families, so this is a local obstruction, not yet a proof
that all extremal relaxed families are impossible.
-/

private def n6QuartetHalfA : Fin 11 → Bool := fun i =>
  ([false, false, true, true, false, false, false, true, true, false, false] : List Bool).getD i.val false

private def n6QuartetHalfB : Fin 11 → Bool := fun i =>
  ([true, true, true, false, false, false, false, false, true, true, true] : List Bool).getD i.val false

private def n6QuartetHalfC : Fin 11 → Bool := fun i =>
  ([true, false, false, false, false, false, false, false, true, true, false] : List Bool).getD i.val false

private def n6QuartetHalfD : Fin 11 → Bool := fun i =>
  ([false, true, true, false, false, false, false, false, false, false, true] : List Bool).getD i.val false

private def n6QuartetWordEvent (p q : Fin 22 → Bool) (c : Fin 11) : Prop :=
  p ⟨c.val, by omega⟩ = true ∧ p ⟨c.val + 1, by omega⟩ = true ∧
  q ⟨c.val, by omega⟩ = false ∧ q ⟨c.val + 1, by omega⟩ = false

private theorem n6QuartetWordEventFacts :
    n6QuartetWordEvent (n6ExtendHalf n6QuartetHalfB)
        (n6ExtendHalf n6QuartetHalfA) ⟨0, by omega⟩ ∧
    (∀ c, ¬ n6QuartetWordEvent (n6ExtendHalf n6QuartetHalfA)
        (n6ExtendHalf n6QuartetHalfB) c) ∧
    (∀ c, n6QuartetWordEvent (n6ExtendHalf n6QuartetHalfA)
        (n6ExtendHalf n6QuartetHalfC) c ↔ c.val = 2) ∧
    (∀ c, ¬ n6QuartetWordEvent (n6ExtendHalf n6QuartetHalfC)
        (n6ExtendHalf n6QuartetHalfA) c) ∧
    (∀ c, n6QuartetWordEvent (n6ExtendHalf n6QuartetHalfB)
        (n6ExtendHalf n6QuartetHalfC) c ↔ c.val = 1) ∧
    (∀ c, ¬ n6QuartetWordEvent (n6ExtendHalf n6QuartetHalfC)
        (n6ExtendHalf n6QuartetHalfB) c) ∧
    (∀ c, n6QuartetWordEvent (n6ExtendHalf n6QuartetHalfA)
        (n6ExtendHalf n6QuartetHalfD) c ↔ c.val = 7) ∧
    (∀ c, ¬ n6QuartetWordEvent (n6ExtendHalf n6QuartetHalfD)
        (n6ExtendHalf n6QuartetHalfA) c) ∧
    (∀ c, n6QuartetWordEvent (n6ExtendHalf n6QuartetHalfB)
        (n6ExtendHalf n6QuartetHalfD) c ↔ c.val = 8) ∧
    (∀ c, ¬ n6QuartetWordEvent (n6ExtendHalf n6QuartetHalfD)
        (n6ExtendHalf n6QuartetHalfB) c) := by
  repeat' constructor
  all_goals
    first
    | intro c; fin_cases c <;> norm_num [n6QuartetWordEvent, n6ExtendHalf,
        n6QuartetHalfA, n6QuartetHalfB, n6QuartetHalfC, n6QuartetHalfD]
    | norm_num [n6QuartetWordEvent, n6ExtendHalf, n6QuartetHalfA,
        n6QuartetHalfB, n6QuartetHalfC, n6QuartetHalfD]

private theorem n6_bstar_event_iff_word_event {N : ℕ}
    (a : Fin N → Fin N → Fin 11) {i j : Fin N}
    (p q : Fin 22 → Bool)
    (hp : ∀ t : Fin 22, bstar 11 N a i t.val = p t)
    (hq : ∀ t : Fin 22, bstar 11 N a j t.val = q t)
    (c : Fin 11) :
    bstarEvent a i j c ↔ n6QuartetWordEvent p q c := by
  have hp0 := hp ⟨c.val, by omega⟩
  have hp1 := hp ⟨c.val + 1, by omega⟩
  have hq0 := hq ⟨c.val, by omega⟩
  have hq1 := hq ⟨c.val + 1, by omega⟩
  simpa [bstarEvent, n6QuartetWordEvent, hp0, hp1, hq0, hq1]

private theorem n6_quartet_unique_forward {N : ℕ}
    (a : Fin N → Fin N → Fin 11) (i j : Fin N)
    (p q : Fin 22 → Bool) (m : ℕ) (hm : m < 11)
    (hp : ∀ t : Fin 22, bstar 11 N a i t.val = p t)
    (hq : ∀ t : Fin 22, bstar 11 N a j t.val = q t)
    (hdom : ∀ c, n6QuartetWordEvent p q c ↔ c.val = m)
    (hrev : ∀ c, ¬ n6QuartetWordEvent q p c) :
    hasUniqueForwardEvent a i j ⟨m, hm⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · have hmval : (⟨m, hm⟩ : Fin 11).val = m := rfl
    exact (n6_bstar_event_iff_word_event a p q hp hq ⟨m, hm⟩).2
      ((hdom ⟨m, hm⟩).2 hmval)
  · intro d hd
    have hv := (hdom d).1
      ((n6_bstar_event_iff_word_event a p q hp hq d).1 hd)
    exact Fin.ext hv
  · intro d hd
    exact hrev d ((n6_bstar_event_iff_word_event a q p hq hp d).1 hd)

/-- The four explicit antipodal words cannot be the bstar words of four
vertices in any n=6 labeling satisfying triangle betweenness. -/
private theorem n6_forbids_shared_edge_quartet {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨
      (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (vA vB vC vD : Fin N)
    (hA : ∀ t : Fin 22, bstar 11 N a vA t.val = n6ExtendHalf n6QuartetHalfA t)
    (hB : ∀ t : Fin 22, bstar 11 N a vB t.val = n6ExtendHalf n6QuartetHalfB t)
    (hC : ∀ t : Fin 22, bstar 11 N a vC t.val = n6ExtendHalf n6QuartetHalfC t)
    (hD : ∀ t : Fin 22, bstar 11 N a vD t.val = n6ExtendHalf n6QuartetHalfD t) : False := by
  rcases n6QuartetWordEventFacts with
    ⟨hBA0, hAB0, hAC, hCA0, hBC, hCB0, hAD, hDA0, hBD, hDB0⟩
  have hWARB : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 11 - 1) := by
    simpa using hWAR
  have hWALB : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 11 - 1) := by
    simpa using hWAL
  have hBA : bstarOnlyForward a vB vA := by
    refine ⟨⟨⟨0, by omega⟩, ?_⟩, ?_⟩
    · exact (n6_bstar_event_iff_word_event a
        (n6ExtendHalf n6QuartetHalfB) (n6ExtendHalf n6QuartetHalfA)
        hB hA ⟨0, by omega⟩).2 hBA0
    · intro c hc
      exact hAB0 c ((n6_bstar_event_iff_word_event a
        (n6ExtendHalf n6QuartetHalfA) (n6ExtendHalf n6QuartetHalfB)
        hA hB c).1 hc)
  have hBAord := bstar_only_forward_respects_order a hNZ hWARB hWALB
    (by omega) hBA
  have hACu := n6_quartet_unique_forward a vA vC
    (n6ExtendHalf n6QuartetHalfA) (n6ExtendHalf n6QuartetHalfC) 2 (by omega)
    hA hC hAC hCA0
  have hBCu := n6_quartet_unique_forward a vB vC
    (n6ExtendHalf n6QuartetHalfB) (n6ExtendHalf n6QuartetHalfC) 1 (by omega)
    hB hC hBC hCB0
  have hADu := n6_quartet_unique_forward a vA vD
    (n6ExtendHalf n6QuartetHalfA) (n6ExtendHalf n6QuartetHalfD) 7 (by omega)
    hA hD hAD hDA0
  have hBDu := n6_quartet_unique_forward a vB vD
    (n6ExtendHalf n6QuartetHalfB) (n6ExtendHalf n6QuartetHalfD) 8 (by omega)
    hB hD hBD hDB0
  have hAC' := bstar_edge_of_unique_forward_event a hNZ hWARB hWALB
    (by omega) hACu
  have hBC' := bstar_edge_of_unique_forward_event a hNZ hWARB hWALB
    (by omega) hBCu
  have hAD' := bstar_edge_of_unique_forward_event a hNZ hWARB hWALB
    (by omega) hADu
  have hBD' := bstar_edge_of_unique_forward_event a hNZ hWARB hWALB
    (by omega) hBDu
  have hTB₁ := hTB vB vA vC hBAord hAC'.1
  have hTB₂ := hTB vB vA vD hBAord hAD'.1
  have hBCval : (a vB vC : ℕ) = 1 := by
    have h := congrArg Fin.val hBC'.2
    simpa using h
  have hACval : (a vA vC : ℕ) = 2 := by
    have h := congrArg Fin.val hAC'.2
    simpa using h
  have hADval : (a vA vD : ℕ) = 7 := by
    have h := congrArg Fin.val hAD'.2
    simpa using h
  have hBDval : (a vB vD : ℕ) = 8 := by
    have h := congrArg Fin.val hBD'.2
    simpa using h
  have hSharedUpper : (a vB vA : ℕ) ≤ 1 := by
    rcases hTB₁ with h | h
    · have hval := Fin.le_iff_val_le_val.mp h.1
      rw [hBCval] at hval
      exact hval
    · have hval := Fin.le_iff_val_le_val.mp h.1
      rw [hACval, hBCval] at hval
      omega
  have hSharedLower : 8 ≤ (a vB vA : ℕ) := by
    rcases hTB₂ with h | h
    · have hval := Fin.le_iff_val_le_val.mp h.2
      rw [hBDval, hADval] at hval
      omega
    · have hval := Fin.le_iff_val_le_val.mp h.2
      rw [hBDval] at hval
      exact hval
  omega


end SendovH3Local.Parent

namespace SendovH3Local.Parent

/-! ### Cross-layer vacancy count in the critical `n=6` profile

The 27 three-transition vertices contribute 8 positive one-sided charges
each, hence 216 occupied `(cut, sampled-code)` slots.  At each of 11 cuts
there are only 20 possible codes with two or three changes, for 220 slots
total.  A five-transition vertex has four three-change slots, all of charge
zero.  Since the charge-specific signature maps are injective, at most four
of the 12 low slots from three five-transition vertices can miss the
three-transition layer.  This forces at least eight cross-layer matches.
This is a counting consequence, not yet an order contradiction.
-/

private def n6H3PositiveIncidence {N : ℕ}
    (a : Fin N → Fin N → Fin 11) : Type :=
  Σ j : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 3),
    {c : Fin 11 // bstarLeftSlotCharge (n := 6) a c j.1 = 1}

private def n6H5LowIncidence {N : ℕ}
    (a : Fin N → Fin N → Fin 11) : Type :=
  Σ j : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 5),
    {c : Fin 11 // n6SigChanges (sampledSig (n := 6) a c j.1) = 3 ∧
      bstarLeftSlotCharge (n := 6) a c j.1 = 0}

private noncomputable instance n6H3PositiveIncidenceFintype {N : ℕ}
    (a : Fin N → Fin N → Fin 11) : Fintype (n6H3PositiveIncidence a) := by
  classical
  dsimp [n6H3PositiveIncidence]
  infer_instance

private noncomputable instance n6H5LowIncidenceFintype {N : ℕ}
    (a : Fin N → Fin N → Fin 11) : Fintype (n6H5LowIncidence a) := by
  classical
  dsimp [n6H5LowIncidence]
  infer_instance

/-- In the critical `N₃=27, N₅=3` profile, at least eight of the twelve
three-change, zero-charge incidences from the five-transition layer have the
same cut and sampled signature as a positive-charge three-transition
incidence. The conclusion is a slot-collision count; interpreting a matched
pair as an edge of label equal to the cut uses the separate
`sampled_signature_forces_label` lemma. -/
private theorem n6_h5_low_slots_match_h3_at_least_eight {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (hN3 : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 3).card = 27)
    (hN5 : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 5).card = 3) :
    (Finset.univ.filter fun x : n6H5LowIncidence a =>
      ∃ y : n6H3PositiveIncidence a,
        x.2.1 = y.2.1 ∧
        sampledSig (n := 6) a x.2.1 x.1.1 =
          sampledSig (n := 6) a y.2.1 y.1.1).card ≥ 8 := by
  classical
  let V3 : Finset (Fin N) := Finset.univ.filter fun j =>
    bstarFullTransitionCount (n := 6) a j = 3
  let V5 : Finset (Fin N) := Finset.univ.filter fun j =>
    bstarFullTransitionCount (n := 6) a j = 5
  let X3 : Type := Σ j : V3,
    {c : Fin 11 // bstarLeftSlotCharge (n := 6) a c j.1 = 1}
  let X5 : Type := Σ j : V5,
    {c : Fin 11 // n6SigChanges (sampledSig (n := 6) a c j.1) = 3 ∧
      bstarLeftSlotCharge (n := 6) a c j.1 = 0}
  let Code23 : Type :=
    {q : Bool × Finset (Fin 4) // q.2.card = 2 ∨ q.2.card = 3}
  let Slot : Type := Fin 11 × Code23
  have hV3 : Fintype.card V3 = 27 := by
    rw [Fintype.card_coe]
    simpa [V3] using hN3
  have hV5 : Fintype.card V5 = 3 := by
    rw [Fintype.card_coe]
    simpa [V5] using hN5
  have hcharge3 (j : V3) :
      Fintype.card {c : Fin 11 //
        bstarLeftSlotCharge (n := 6) a c j.1 = 1} = 8 := by
    let s : Finset (Fin 11) := Finset.univ.filter fun c =>
      bstarLeftSlotCharge (n := 6) a c j.1 = 1
    have hcount := n6_vertex_left_charge_count a hNZ hWAR hWAL 3 j.1
      ((Finset.mem_filter.mp j.2).2)
    let e : {c : Fin 11 // bstarLeftSlotCharge (n := 6) a c j.1 = 1} ≃ s := {
      toFun := fun c => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩⟩
      invFun := fun c => ⟨c.1, (Finset.mem_filter.mp c.2).2⟩
      left_inv := by intro c; apply Subtype.ext; rfl
      right_inv := by intro c; apply Subtype.ext; rfl
    }
    calc
      _ = Fintype.card s := Fintype.card_congr e
      _ = s.card := Fintype.card_coe s
      _ = 8 := by simpa [s] using hcount
  have hX3 : Fintype.card X3 = 216 := by
    rw [Fintype.card_sigma]
    simp_rw [hcharge3]
    calc
      (∑ _j : V3, 8) = Fintype.card V3 * 8 := by simp
      _ = 216 := by norm_num [hV3]
  have hlow5 (j : V5) :
      Fintype.card {c : Fin 11 //
        n6SigChanges (sampledSig (n := 6) a c j.1) = 3 ∧
          bstarLeftSlotCharge (n := 6) a c j.1 = 0} = 4 := by
    let s : Finset (Fin 11) := Finset.univ.filter fun c =>
      n6SigChanges (sampledSig (n := 6) a c j.1) = 3
    have hslots := n6_five_layer_three_change_slots a hNZ hWAR hWAL j.1
      ((Finset.mem_filter.mp j.2).2)
    have hcount : s.card = 4 := by
      simpa [s, n6_sampled_change_count_eq] using hslots.1
    have hzero (c : Fin 11)
        (hc : n6SigChanges (sampledSig (n := 6) a c j.1) = 3) :
        bstarLeftSlotCharge (n := 6) a c j.1 = 0 := by
      apply hslots.2 c
      rw [← n6_sampled_change_count_eq]
      exact hc
    let e : {c : Fin 11 //
        n6SigChanges (sampledSig (n := 6) a c j.1) = 3 ∧
          bstarLeftSlotCharge (n := 6) a c j.1 = 0} ≃ s := {
      toFun := fun c => ⟨c.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, c.2.1⟩⟩
      invFun := fun c => ⟨c.1,
        ⟨(Finset.mem_filter.mp c.2).2,
          hzero c.1 ((Finset.mem_filter.mp c.2).2)⟩⟩
      left_inv := by intro c; apply Subtype.ext; rfl
      right_inv := by intro c; apply Subtype.ext; rfl
    }
    calc
      _ = Fintype.card s := Fintype.card_congr e
      _ = s.card := Fintype.card_coe s
      _ = 4 := hcount
  have hX5 : Fintype.card X5 = 12 := by
    rw [Fintype.card_sigma]
    simp_rw [hlow5]
    calc
      (∑ _j : V5, 4) = Fintype.card V5 * 4 := by simp
      _ = 12 := by norm_num [hV5]
  have hSlot : Fintype.card Slot = 220 := by
    change Fintype.card (Fin 11 × Code23) = 220
    rw [Fintype.card_prod]
    have hcode : Fintype.card Code23 = 20 := by
      dsimp [Code23]
      exact n6_sig_three_transition_code_card
    rw [hcode]
    norm_num
  let f : X3 → Slot := fun x =>
    (x.2.1, ⟨n6SigCode (sampledSig (n := 6) a x.2.1 x.1.1), by
      have hchanges :
          n6SigChanges (sampledSig (n := 6) a x.2.1 x.1.1) = 2 ∨
            n6SigChanges (sampledSig (n := 6) a x.2.1 x.1.1) = 3 := by
        have hh := bstar_positive_left_charge_sampled_changes
          (n := 6) (N := N) (by omega) a hNZ hWAR hWAL x.1.1 x.2.1
          ((Finset.mem_filter.mp x.1.2).2) x.2.2
        rw [← n6_sampled_change_count_eq a x.2.1 x.1.1] at hh
        rcases hh with h | h
        · right
          exact h
        · left
          omega
      have htrans :
          (n6SigTransitions (sampledSig (n := 6) a x.2.1 x.1.1)).card = 2 ∨
            (n6SigTransitions (sampledSig (n := 6) a x.2.1 x.1.1)).card = 3 := by
        rw [n6SigTransitions_card_eq_changes]
        exact hchanges
      exact htrans⟩)
  have hf : Function.Injective f := by
    intro x y hxy
    rcases x with ⟨jx, ⟨cx, hcx⟩⟩
    rcases y with ⟨jy, ⟨cy, hcy⟩⟩
    dsimp [f] at hxy
    have hcut : cx = cy := congrArg Prod.fst hxy
    have hsig : sampledSig (n := 6) a cx jx.1 =
        sampledSig (n := 6) a cy jy.1 :=
      n6SigCode_injective
        (congrArg Subtype.val (congrArg Prod.snd hxy))
    let Pos : Type := {j : Fin N //
      bstarLeftSlotCharge (n := 6) a cx j = 1}
    have hinj : Function.Injective
        (fun j : Pos => sampledSig (n := 6) a cx j.1) :=
      bstar_left_charge_signature_injective
        (n := 6) (N := N) (by omega) a hNZ hWAR hWAL cx 1 (Or.inr rfl)
    have hcy' : bstarLeftSlotCharge (n := 6) a cx jy.1 = 1 := by
      rw [hcut]
      exact hcy
    have hsig' : sampledSig (n := 6) a cx jx.1 =
        sampledSig (n := 6) a cx jy.1 := by
      have h := hsig
      rw [← hcut] at h
      exact h
    have hj : jx = jy := by
      have heq : (⟨jx.1, hcx⟩ : Pos) = ⟨jy.1, hcy'⟩ :=
        hinj hsig'
      exact Subtype.ext (congrArg (fun z : Pos => z.1) heq)
    cases hj
    cases hcut
    rfl
  let g : X5 → Slot := fun x =>
    (x.2.1, ⟨n6SigCode (sampledSig (n := 6) a x.2.1 x.1.1), by
      have htrans :
          (n6SigTransitions (sampledSig (n := 6) a x.2.1 x.1.1)).card = 3 := by
        rw [n6SigTransitions_card_eq_changes, n6_sampled_change_count_eq]
        exact x.2.2.1
      exact Or.inr htrans⟩)
  have hg : Function.Injective g := by
    intro x y hxy
    rcases x with ⟨jx, ⟨cx, hcx⟩⟩
    rcases y with ⟨jy, ⟨cy, hcy⟩⟩
    dsimp [g] at hxy
    have hcut : cx = cy := congrArg Prod.fst hxy
    have hsig : sampledSig (n := 6) a cx jx.1 =
        sampledSig (n := 6) a cy jy.1 :=
      n6SigCode_injective
        (congrArg Subtype.val (congrArg Prod.snd hxy))
    let Neg : Type := {j : Fin N //
      bstarLeftSlotCharge (n := 6) a cx j = 0}
    have hinj : Function.Injective
        (fun j : Neg => sampledSig (n := 6) a cx j.1) :=
      bstar_left_charge_signature_injective
        (n := 6) (N := N) (by omega) a hNZ hWAR hWAL cx 0 (Or.inl rfl)
    have hcy' : bstarLeftSlotCharge (n := 6) a cx jy.1 = 0 := by
      rw [hcut]
      exact hcy.2
    have hsig' : sampledSig (n := 6) a cx jx.1 =
        sampledSig (n := 6) a cx jy.1 := by
      have h := hsig
      rw [← hcut] at h
      exact h
    have hj : jx = jy := by
      have heq : (⟨jx.1, hcx.2⟩ : Neg) = ⟨jy.1, hcy'⟩ :=
        hinj hsig'
      exact Subtype.ext (congrArg (fun z : Neg => z.1) heq)
    cases hj
    cases hcut
    rfl
  let occ : Finset Slot := Finset.univ.image f
  have hOcc : occ.card = 216 := by
    dsimp [occ]
    rw [Finset.card_image_of_injective _ hf]
    simpa using hX3
  have hVac : (Finset.univ \ occ).card = 4 := by
    calc
      (Finset.univ \ occ).card = (Finset.univ : Finset Slot).card - occ.card :=
        Finset.card_sdiff_of_subset (Finset.subset_univ _)
      _ = 220 - 216 := by
        have hUniv : (Finset.univ : Finset Slot).card = 220 := by
          simpa using hSlot
        rw [hUniv, hOcc]
      _ = 4 := by norm_num
  let Unmatched : Type := {x : X5 // g x ∉ occ}
  let Vacant : Type := {z : Slot // z ∈ Finset.univ \ occ}
  let avoid : Unmatched → Vacant := fun x =>
    ⟨g x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
  have hAvoid : Function.Injective avoid := by
    intro x y hxy
    have hgxy := congrArg Subtype.val hxy
    have hx := hg hgxy
    exact Subtype.ext hx
  have hUnmatched :
      (Finset.univ.filter fun x : X5 => g x ∉ occ).card ≤ 4 := by
    have hcard : Fintype.card Unmatched ≤ Fintype.card Vacant :=
      Fintype.card_le_of_injective avoid hAvoid
    have hVacType : Fintype.card Vacant = 4 := by
      rw [Fintype.card_coe]
      exact hVac
    have e : Unmatched ≃ Finset.univ.filter (fun x : X5 => g x ∉ occ) := {
      toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      left_inv := by intro x; apply Subtype.ext; rfl
      right_inv := by intro x; apply Subtype.ext; rfl
    }
    have hfinUnmatched : Fintype.card Unmatched ≤ 4 :=
      hcard.trans (by rw [hVacType])
    have hfinSubtype :
        Fintype.card (Finset.univ.filter (fun x : X5 => g x ∉ occ)) ≤ 4 := by
      rw [← Fintype.card_congr e]
      exact hfinUnmatched
    simpa only [Fintype.card_coe] using hfinSubtype
  let matchedCode : Finset X5 := Finset.univ.filter fun x => g x ∈ occ
  have hpart : matchedCode.card +
      (Finset.univ.filter fun x : X5 => g x ∉ occ).card = 12 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset X5)) (p := fun x => g x ∈ occ)
    simpa [matchedCode, hX5] using h
  have hmatchedCode : matchedCode.card ≥ 8 := by omega
  let matched : Finset X5 := Finset.univ.filter fun x : X5 =>
      ∃ y : X3,
        x.2.1 = y.2.1 ∧
        sampledSig (n := 6) a x.2.1 x.1.1 =
          sampledSig (n := 6) a y.2.1 y.1.1
  have hmatched_sub : matchedCode ⊆ matched := by
    intro x hx
    have hx' : g x ∈ occ := (Finset.mem_filter.mp hx).2
    rcases Finset.mem_image.mp hx' with ⟨y, hy, hxy⟩
    dsimp [f, g] at hxy
    have hcut : x.2.1 = y.2.1 := congrArg Prod.fst hxy.symm
    have hsig : sampledSig (n := 6) a x.2.1 x.1.1 =
        sampledSig (n := 6) a y.2.1 y.1.1 :=
      n6SigCode_injective
        (congrArg Subtype.val (congrArg Prod.snd hxy.symm))
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    exact ⟨y, hcut, hsig⟩
  have hfinal : matched.card ≥ 8 := by
    have hcard := Finset.card_le_card hmatched_sub
    omega
  exact hfinal


/-! ### A matched pair determines its cut

The preceding cardinality counts `(h=5 vertex, cut)` incidences.  In the
actual H2 labeling, a fixed pair of distinct vertices cannot match at two
different cuts: the sampled-signature theorem identifies the edge label
with the cut.  This is stronger than merely pairing a collision at `c` with
its antipodal copy at `c + 11`, which is outside the canonical `Fin 11` cut
range.
-/

private theorem n6_cross_layer_pair_match_cut_unique {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    {i j : Fin N} (hij : i ≠ j) {c₁ c₂ : Fin 11}
    (hmatch₁ : sampledSig (n := 6) a c₁ i =
      sampledSig (n := 6) a c₁ j)
    (hmatch₂ : sampledSig (n := 6) a c₂ i =
      sampledSig (n := 6) a c₂ j) : c₁ = c₂ := by
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · have h₁ := sampled_signature_forces_label (n := 6) (N := N) (by omega)
      a hNZ hWAR hWAL c₁ hij' hmatch₁
    have h₂ := sampled_signature_forces_label (n := 6) (N := N) (by omega)
      a hNZ hWAR hWAL c₂ hij' hmatch₂
    exact h₁.symm.trans h₂
  · have h₁ := sampled_signature_forces_label (n := 6) (N := N) (by omega)
      a hNZ hWAR hWAL c₁ hji' hmatch₁.symm
    have h₂ := sampled_signature_forces_label (n := 6) (N := N) (by omega)
      a hNZ hWAR hWAL c₂ hji' hmatch₂.symm
    exact h₁.symm.trans h₂


private def n6CrossLayerMatchedPair {N : ℕ}
    (a : Fin N → Fin N → Fin 11) (i j : Fin N) : Prop :=
  bstarFullTransitionCount (n := 6) a i = 5 ∧
  bstarFullTransitionCount (n := 6) a j = 3 ∧
  ∃ c : Fin 11,
    n6SigChanges (sampledSig (n := 6) a c i) = 3 ∧
    bstarLeftSlotCharge (n := 6) a c i = 0 ∧
    bstarLeftSlotCharge (n := 6) a c j = 1 ∧
    sampledSig (n := 6) a c i = sampledSig (n := 6) a c j

/-- In the critical profile, the eight forced incidence matches are in fact
eight distinct ordered `(h=5 vertex, h=3 vertex)` pairs.  A pair cannot be
counted at two canonical cuts, because `sampled_signature_forces_label`
recovers the unique edge label from either matching cut. -/
private theorem n6_h5_h3_distinct_pairs_at_least_eight {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (hN3 : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 3).card = 27)
    (hN5 : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 5).card = 3) :
    ∃ P : Finset (Fin N × Fin N), 8 ≤ P.card ∧
      ∀ p ∈ P, n6CrossLayerMatchedPair a p.1 p.2 := by
  classical
  let X5 := n6H5LowIncidence a
  let X3 := n6H3PositiveIncidence a
  let matched : Finset X5 := Finset.univ.filter fun x =>
    ∃ y : X3,
      x.2.1 = y.2.1 ∧
      sampledSig (n := 6) a x.2.1 x.1.1 =
        sampledSig (n := 6) a y.2.1 y.1.1
  have hmatched : matched.card ≥ 8 := by
    dsimp [matched, X5, X3]
    exact n6_h5_low_slots_match_h3_at_least_eight a hNZ hWAR hWAL hN3 hN5
  let I := {x : X5 // x ∈ matched}
  let partner : I → X3 := fun x =>
    Classical.choose (Finset.mem_filter.mp x.2).2
  have hpartner (x : I) :
      x.1.2.1 = (partner x).2.1 ∧
      sampledSig (n := 6) a x.1.2.1 x.1.1.1 =
        sampledSig (n := 6) a (partner x).2.1 (partner x).1.1 :=
    Classical.choose_spec (Finset.mem_filter.mp x.2).2
  let pair : I → Fin N × Fin N := fun x => (x.1.1.1, (partner x).1.1)
  have hpair_inj : Function.Injective pair := by
    intro x z hpairs
    have hH : x.1.1.1 = z.1.1.1 := congrArg Prod.fst hpairs
    have hX : (partner x).1.1 = (partner z).1.1 := congrArg Prod.snd hpairs
    have hne : x.1.1.1 ≠ (partner x).1.1 := by
      intro heq
      have hh5 := (Finset.mem_filter.mp x.1.1.2).2
      have hh3 := (Finset.mem_filter.mp (partner x).1.2).2
      rw [heq] at hh5
      omega
    have hsig1 : sampledSig (n := 6) a x.1.2.1 x.1.1.1 =
        sampledSig (n := 6) a x.1.2.1 (partner x).1.1 := by
      have hs := (hpartner x).2
      rw [← (hpartner x).1] at hs
      exact hs
    have hsig2 : sampledSig (n := 6) a z.1.2.1 x.1.1.1 =
        sampledSig (n := 6) a z.1.2.1 (partner x).1.1 := by
      have hs : sampledSig (n := 6) a z.1.2.1 z.1.1.1 =
          sampledSig (n := 6) a z.1.2.1 (partner z).1.1 := by
        have ht := (hpartner z).2
        rw [← (hpartner z).1] at ht
        exact ht
      calc
        sampledSig (n := 6) a z.1.2.1 x.1.1.1 =
            sampledSig (n := 6) a z.1.2.1 z.1.1.1 := by
          exact congrArg (fun v : Fin N => sampledSig (n := 6) a z.1.2.1 v) hH
        _ = sampledSig (n := 6) a z.1.2.1 (partner z).1.1 := hs
        _ = sampledSig (n := 6) a z.1.2.1 (partner x).1.1 := by
          exact congrArg (fun v : Fin N => sampledSig (n := 6) a z.1.2.1 v) hX.symm
    have hcut := n6_cross_layer_pair_match_cut_unique
      a hNZ hWAR hWAL hne hsig1 hsig2
    rcases x with ⟨⟨⟨ix, hix⟩, ⟨cx, hcx⟩⟩, hxmatched⟩
    rcases z with ⟨⟨⟨iz, hiz⟩, ⟨cz, hcz⟩⟩, hzmatched⟩
    change ix = iz at hH
    subst iz
    change cx = cz at hcut
    subst cz
    rfl
  have hcardImage : (Finset.univ.image pair).card = Fintype.card I := by
    rw [Finset.card_image_of_injective _ hpair_inj, Finset.card_univ]
  have hcardI : Fintype.card I = matched.card := Fintype.card_coe matched
  refine ⟨Finset.univ.image pair, ?_, ?_⟩
  · rw [hcardImage, hcardI]
    exact hmatched
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, -, rfl⟩
    change n6CrossLayerMatchedPair a x.1.1.1 (partner x).1.1
    unfold n6CrossLayerMatchedPair
    have hh5 : bstarFullTransitionCount (n := 6) a x.1.1.1 = 5 :=
      (Finset.mem_filter.mp x.1.1.2).2
    have hh3 : bstarFullTransitionCount (n := 6) a (partner x).1.1 = 3 :=
      (Finset.mem_filter.mp (partner x).1.2).2
    rcases hpartner x with ⟨hcut, hsig⟩
    refine ⟨hh5, hh3, x.1.2.1, x.1.2.2.1, x.1.2.2.2, ?_, ?_⟩
    · rw [hcut]
      exact (partner x).2.2
    · rw [← hcut] at hsig
      exact hsig


/-! ### Labels forced on the saturated one-transition anchor cycle

For cyclic 11-one-block words, moving the block start forward by two
positions preserves the five samples beginning two positions after the
corresponding edge label.  Thus two actual vertices with these consecutive
block words have equal sampled signatures, and `sampled_signature_forces_label`
recovers the label of their edge. -/

private def n6NextBlockStart (u : Fin 22) : Fin 22 :=
  ⟨(u.val + 2) % 22, Nat.mod_lt _ (by decide)⟩

private theorem n6_one_block_ext : ∀ u v : Fin 22,
    (∀ t : Fin 22, n6OneBlock u t = n6OneBlock v t) → u = v := by
  intro u v h
  have hu : n6OneBlock u u = true := by
    simp [n6OneBlock]
  have hv : n6OneBlock v v = true := by
    simp [n6OneBlock]
  have hvu : n6OneBlock v u = true := by
    calc
      n6OneBlock v u = n6OneBlock u u := (h u).symm
      _ = true := hu
  have huv : n6OneBlock u v = true := by
    calc
      n6OneBlock u v = n6OneBlock v v := h v
      _ = true := hv
  have h1 : (u.val + 22 - v.val) % 22 < 11 := by
    exact of_decide_eq_true hvu
  have h2 : (v.val + 22 - u.val) % 22 < 11 := by
    exact of_decide_eq_true huv
  apply Fin.ext
  omega

private theorem n6_one_block_start_eq_of_bin_parity {u v : Fin 22}
    (hbin : u.val / 2 = v.val / 2)
    (hpar : u.val % 2 = v.val % 2) : u = v := by
  apply Fin.ext
  omega

private theorem n6_parity_bool_injective {x y : ℕ} (hx : x < 2) (hy : y < 2)
    (h : (if x = 1 then true else false) = (if y = 1 then true else false)) :
    x = y := by
  by_cases h1 : x = 1 <;> by_cases h2 : y = 1
  · omega
  · simp [h1, h2] at h
  · simp [h1, h2] at h
  · omega

private theorem n6NextBlockStart_parity (u : Fin 22) :
    (n6NextBlockStart u).val % 2 = u.val % 2 := by
  fin_cases u <;> decide

private theorem n6NextBlockStart_ne (u : Fin 22) :
    n6NextBlockStart u ≠ u := by
  fin_cases u <;> decide

private theorem n6_one_block_successor_sample_eq (u : Fin 22) (k : Fin 5) :
    n6OneBlock u ⟨u.val % 11 + 2 + 2 * k.val, by omega⟩ =
      n6OneBlock (n6NextBlockStart u)
        ⟨u.val % 11 + 2 + 2 * k.val, by omega⟩ := by
  fin_cases u <;> fin_cases k <;> decide

/-- Actual vertices whose one-transition words start two positions apart
have sampled signatures equal at the residue of the first start.  The
exact H2 separation hypotheses then force their edge label to that residue. -/
private theorem n6_actual_successor_anchor_edge_label {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    {i j : Fin N} (hij : i < j) (u : Fin 22)
    (hi : ∀ t : Fin 22, bstar 11 N a i t.val = n6OneBlock u t)
    (hj : ∀ t : Fin 22,
      bstar 11 N a j t.val = n6OneBlock (n6NextBlockStart u) t) :
    a i j = ⟨u.val % 11, Nat.mod_lt _ (by decide)⟩ := by
  let c : Fin 11 := ⟨u.val % 11, Nat.mod_lt _ (by decide)⟩
  have hsig : sampledSig (n := 6) a c i = sampledSig (n := 6) a c j := by
    funext k
    change bstar 11 N a i (c.val + 2 + 2 * k.val) =
      bstar 11 N a j (c.val + 2 + 2 * k.val)
    have ht : c.val + 2 + 2 * k.val < 22 := by omega
    rw [hi ⟨c.val + 2 + 2 * k.val, ht⟩,
      hj ⟨c.val + 2 + 2 * k.val, ht⟩]
    exact n6_one_block_successor_sample_eq u k
  have hlabel := sampled_signature_forces_label (n := 6) (N := N)
    (by omega) a hNZ hWAR hWAL c hij hsig
  simpa [c] using hlabel

private theorem n6_actual_successor_anchor_edge_label_order_free {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    {i j : Fin N} (hne : i ≠ j) (u : Fin 22)
    (hi : ∀ t : Fin 22, bstar 11 N a i t.val = n6OneBlock u t)
    (hj : ∀ t : Fin 22,
      bstar 11 N a j t.val = n6OneBlock (n6NextBlockStart u) t) :
    (i < j ∧ a i j = ⟨u.val % 11, Nat.mod_lt _ (by decide)⟩) ∨
    (j < i ∧ a j i = ⟨u.val % 11, Nat.mod_lt _ (by decide)⟩) := by
  let c : Fin 11 := ⟨u.val % 11, Nat.mod_lt _ (by decide)⟩
  have hsig : sampledSig (n := 6) a c i = sampledSig (n := 6) a c j := by
    funext k
    change bstar 11 N a i (c.val + 2 + 2 * k.val) =
      bstar 11 N a j (c.val + 2 + 2 * k.val)
    have ht : c.val + 2 + 2 * k.val < 22 := by omega
    rw [hi ⟨c.val + 2 + 2 * k.val, ht⟩,
      hj ⟨c.val + 2 + 2 * k.val, ht⟩]
    exact n6_one_block_successor_sample_eq u k
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hlabel := sampled_signature_forces_label (n := 6) (N := N)
      (by omega) a hNZ hWAR hWAL c hij hsig
    exact Or.inl ⟨hij, by simpa [c] using hlabel⟩
  · have hlabel := sampled_signature_forces_label (n := 6) (N := N)
      (by omega) a hNZ hWAR hWAL c hji hsig.symm
    exact Or.inr ⟨hji, by simpa [c] using hlabel⟩

/-- Under exact saturation of the one-transition layer, every cyclic
two-step block start is represented by an actual vertex in that layer.
The result is about the abstract cyclic block encoding; it does not assert
that a 41-vertex H2 counterexample has this saturated layer. -/
private theorem n6_actual_saturated_successor_anchor_exists {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (hVcard : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 1).card = 11)
    {i : Fin N} (hiCount : bstarFullTransitionCount (n := 6) a i = 1)
    (u : Fin 22)
    (hi : ∀ t : Fin 22, bstar 11 N a i t.val = n6OneBlock u t) :
    ∃ j : Fin N,
      bstarFullTransitionCount (n := 6) a j = 1 ∧
      ∀ t : Fin 22,
        bstar 11 N a j t.val = n6OneBlock (n6NextBlockStart u) t := by
  obtain ⟨e, hrepr, hcover⟩ :=
    n6_actual_saturated_one_transition_parity a hNZ hWAR hWAL hVcard
  obtain ⟨u₀, hiRep, hiParity⟩ := hrepr i hiCount
  have huEq : u = u₀ := n6_one_block_ext u u₀ fun t => (hi t).symm.trans (hiRep t)
  have huParity : (if u.val % 2 = 1 then true else false) = e := by
    simpa [huEq] using hiParity
  let q : n6Phase := ⟨(n6NextBlockStart u).val / 2, by omega⟩
  obtain ⟨j, hjCount, v, hjRep, hjBin⟩ := hcover q
  obtain ⟨v₀, hjRep₀, hvParity₀⟩ := hrepr j hjCount
  have hvEq : v = v₀ := n6_one_block_ext v v₀ fun t => (hjRep t).symm.trans (hjRep₀ t)
  have hvParity : (if v.val % 2 = 1 then true else false) = e := by
    simpa [hvEq] using hvParity₀
  have hparBool : (if u.val % 2 = 1 then true else false) =
      (if v.val % 2 = 1 then true else false) := huParity.trans hvParity.symm
  have huMod : u.val % 2 < 2 := Nat.mod_lt _ (by decide)
  have hvMod : v.val % 2 < 2 := Nat.mod_lt _ (by decide)
  have hpar : u.val % 2 = v.val % 2 :=
    n6_parity_bool_injective huMod hvMod hparBool
  have hbin : (n6NextBlockStart u).val / 2 = v.val / 2 := by
    simpa [q] using hjBin.symm
  have hpar' : (n6NextBlockStart u).val % 2 = v.val % 2 :=
    (n6NextBlockStart_parity u).trans hpar
  have hvStart : n6NextBlockStart u = v :=
    n6_one_block_start_eq_of_bin_parity hbin hpar'
  refine ⟨j, hjCount, ?_⟩
  intro t
  simpa [hvStart] using hjRep t


/-- The saturated one-transition anchors contain a successor edge for every
cyclic block start, with the edge label forced by its common sampled code. -/
private theorem n6_actual_saturated_successor_anchor_edge {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (hVcard : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 1).card = 11)
    {i : Fin N} (hiCount : bstarFullTransitionCount (n := 6) a i = 1)
    (u : Fin 22)
    (hi : ∀ t : Fin 22, bstar 11 N a i t.val = n6OneBlock u t) :
    ∃ j : Fin N,
      bstarFullTransitionCount (n := 6) a j = 1 ∧
      ((i < j ∧ a i j = ⟨u.val % 11, Nat.mod_lt _ (by decide)⟩) ∨
       (j < i ∧ a j i = ⟨u.val % 11, Nat.mod_lt _ (by decide)⟩)) := by
  obtain ⟨j, hjCount, hj⟩ := n6_actual_saturated_successor_anchor_exists
    a hNZ hWAR hWAL hVcard hiCount u hi
  have hne : i ≠ j := by
    intro heq
    subst j
    have hsame : ∀ t : Fin 22,
        n6OneBlock u t = n6OneBlock (n6NextBlockStart u) t :=
      fun t => (hi t).symm.trans (hj t)
    exact n6NextBlockStart_ne u (n6_one_block_ext u (n6NextBlockStart u) hsame).symm
  exact ⟨j, hjCount,
    n6_actual_successor_anchor_edge_label_order_free a hNZ hWAR hWAL hne u hi hj⟩


/-- A vertex inserted between two consecutive edges of an increasing-label
anchor chain cannot use a label immediately adjacent to either chain label.
The first disjunction is the useful exclusion; the other two clauses retain
the exact TB interval and NZ separation forced at the insertion. -/
private theorem tb_nz_adjacent_anchor_gap_insertion {M N : ℕ}
    (a : Fin N → Fin N → Fin M)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨
        (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    {p x q r : Fin N} (hpx : p < x) (hxq : x < q) (hqr : q < r)
    (hlabels : (a q r : ℕ) = (a p q : ℕ) + 2) :
    ((a x q : ℕ) ≤ (a p q : ℕ) ∨
      (a p q : ℕ) + 4 ≤ (a x q : ℕ)) ∧
    ((a p x ≤ a p q ∧ a p q ≤ a x q) ∨
      (a x q ≤ a p q ∧ a p q ≤ a p x)) ∧
    ((a p x : ℕ) + 2 ≤ (a x q : ℕ) ∨
      (a x q : ℕ) + 2 ≤ (a p x : ℕ)) := by
  have hNZ' := hNZ x q r hxq hqr
  have hNZmid := hNZ p x q hpx hxq
  have hTB' := hTB p x q hpx hxq
  have hGap : (a x q : ℕ) ≤ (a p q : ℕ) ∨
      (a p q : ℕ) + 4 ≤ (a x q : ℕ) := by
    rcases hNZ' with h | h
    · left
      omega
    · right
      omega
  exact ⟨hGap, hTB', hNZmid⟩


/-- If a pair is ordered one way at an earlier threshold and the other way
at a later threshold, its actual ordered label lies in the intervening
half-open interval. -/
private theorem before_two_thresholds_bracket {N M : ℕ}
    (a : SendovH3LocalThreshold.Lab N M) {r s : ℕ} (hrs : r < s) {x y : Fin N}
    (hxy : SendovH3LocalThreshold.Before a r x y)
    (hyx : SendovH3LocalThreshold.Before a s y x) :
    x < y ∧ r ≤ (a x y).val ∧ (a x y).val < s := by
  have hxy' :
      (x.val < y.val ∧ r ≤ (a x y).val) ∨
        (y.val < x.val ∧ (a y x).val < r) := by
    simpa only [SendovH3LocalThreshold.Before, Fin.lt_def] using hxy
  have hyx' :
      (y.val < x.val ∧ s ≤ (a y x).val) ∨
        (x.val < y.val ∧ (a x y).val < s) := by
    simpa only [SendovH3LocalThreshold.Before, Fin.lt_def] using hyx
  rcases hxy' with ⟨hxylt, hrlo⟩ | ⟨hyxlt, hrhi⟩
  · rcases hyx' with ⟨hyxlt, hslo⟩ | ⟨hxylt', hshi⟩
    · omega
    · exact ⟨Fin.lt_def.mpr hxylt, hrlo, hshi⟩
  · rcases hyx' with ⟨hyxlt, hslo⟩ | ⟨hxylt, hshi⟩
    · omega
    · omega

/-- Two paths in the threshold orders force the outer edge label into the
intervening half-open interval. Thus any separate endpoint-event restriction
that leaves this interval empty is incompatible with TB. -/
private theorem tb_two_paths_force_gap_label {N M : ℕ}
    (a : SendovH3LocalThreshold.Lab N M)
    (hTB : SendovH3LocalThreshold.TB a)
    {r s : ℕ} (hrs : r < s) {z x y A : Fin N}
    (hzx : z < x) (hxa : x < A)
    (hzy : z < y) (hya : y < A)
    (hzxHigh : s ≤ (a z x).val)
    (hxaHigh : r ≤ (a x A).val)
    (hzyLow : (a z y).val < s)
    (hyaLow : (a y A).val < s)
    (houter : (a z A).val < r ∨ s ≤ (a z A).val) : False := by
  have hz_x : SendovH3LocalThreshold.Before a r z x :=
    Or.inl ⟨hzx, le_trans hrs.le hzxHigh⟩
  have hx_A : SendovH3LocalThreshold.Before a r x A := Or.inl ⟨hxa, hxaHigh⟩
  have hz_A : SendovH3LocalThreshold.Before a r z A :=
    SendovH3LocalThreshold.before_trans hTB hz_x hx_A
  have hA_y : SendovH3LocalThreshold.Before a s A y := Or.inr ⟨hya, hyaLow⟩
  have hy_z : SendovH3LocalThreshold.Before a s y z := Or.inr ⟨hzy, hzyLow⟩
  have hA_z : SendovH3LocalThreshold.Before a s A z :=
    SendovH3LocalThreshold.before_trans hTB hA_y hy_z
  obtain ⟨_, hlo, hhi⟩ := before_two_thresholds_bracket a hrs hz_A hA_z
  omega

/-- A concrete four-vertex obstruction extracted from the n=6 support-three
diagnostic. Two matched paths force the outer edge label into `[3,6)`, while
its word-event domain is `{2,6}`. This is a local consequence of TB through
`Before` transitivity; the profile-level incidence needed to produce this
pattern remains separate. -/
private theorem n6_two_matched_paths_forbid_gap_domain {N : ℕ}
    (a : SendovH3LocalThreshold.Lab N 11)
    (hTB : SendovH3LocalThreshold.TB a)
    {z x y A : Fin N}
    (hzx : z < x) (hxa : x < A)
    (hzy : z < y) (hya : y < A)
    (hzxVal : (a z x).val = 6)
    (hxaVal : (a x A).val = 3)
    (hzyVal : (a z y).val = 2)
    (hyaVal : (a y A).val = 5)
    (houter : (a z A).val = 2 ∨ (a z A).val = 6) : False := by
  apply tb_two_paths_force_gap_label a hTB (r := 3) (s := 6) (by omega)
    hzx hxa hzy hya
  · omega
  · omega
  · omega
  · omega
  · omega


end SendovH3Local.Parent

namespace SendovH3Local.Parent

/-! ### A seven-word obstruction in the n=6 critical profile

These seven words occur in one computed relaxed profile. The theorem below
checks that they cannot all be realized by actual `bstar` words of a labeling
satisfying TB, NZ, WAR, and WAL. It is a local exclusion only: no theorem yet
forces an arbitrary 41-vertex labeling to contain this particular pattern.
-/

private def n6ReflipHalf11 : Fin 11 → Bool := fun i =>
  ([true, false, false, true, true, false, false, false, true, true, false] : List Bool).getD i.val false

private def n6ReflipHalf13 : Fin 11 → Bool := fun i =>
  ([true, true, true, false, false, true, true, false, false, true, true] : List Bool).getD i.val false

private def n6ReflipHalf14 : Fin 11 → Bool := fun i =>
  ([false, false, false, false, true, true, false, false, true, true, true] : List Bool).getD i.val false

private def n6ReflipHalf37 : Fin 11 → Bool := fun i =>
  ([true, true, true, true, true, false, false, true, true, true, true] : List Bool).getD i.val false

private def n6ReflipHalf31 : Fin 11 → Bool := fun i =>
  ([true, true, true, false, false, false, true, true, true, true, true] : List Bool).getD i.val false

private def n6ReflipHalf15 : Fin 11 → Bool := fun i =>
  ([false, true, true, false, false, false, false, true, true, true, true] : List Bool).getD i.val false

private def n6ReflipHalf24 : Fin 11 → Bool := fun i =>
  ([false, false, true, true, true, false, false, false, true, true, true] : List Bool).getD i.val false

private theorem n6_reflip_word_domains :
    (∀ c, n6QuartetWordEvent (n6ExtendHalf n6ReflipHalf13)
      (n6ExtendHalf n6ReflipHalf14) c ↔ c.val = 0 ∨ c.val = 1) ∧
    (∀ c, ¬ n6QuartetWordEvent (n6ExtendHalf n6ReflipHalf14)
      (n6ExtendHalf n6ReflipHalf13) c) ∧
    (∀ c, n6QuartetWordEvent (n6ExtendHalf n6ReflipHalf14)
      (n6ExtendHalf n6ReflipHalf11) c ↔ c.val = 10) ∧
    (∀ c, ¬ n6QuartetWordEvent (n6ExtendHalf n6ReflipHalf11)
      (n6ExtendHalf n6ReflipHalf14) c) ∧
    (∀ c, n6QuartetWordEvent (n6ExtendHalf n6ReflipHalf37)
      (n6ExtendHalf n6ReflipHalf11) c ↔ c.val = 1) ∧
    (∀ c, ¬ n6QuartetWordEvent (n6ExtendHalf n6ReflipHalf11)
      (n6ExtendHalf n6ReflipHalf37) c) ∧
    (∀ c, n6QuartetWordEvent (n6ExtendHalf n6ReflipHalf37)
      (n6ExtendHalf n6ReflipHalf31) c ↔ c.val = 3) ∧
    (∀ c, ¬ n6QuartetWordEvent (n6ExtendHalf n6ReflipHalf31)
      (n6ExtendHalf n6ReflipHalf37) c) ∧
    (∀ c, n6QuartetWordEvent (n6ExtendHalf n6ReflipHalf31)
      (n6ExtendHalf n6ReflipHalf13) c ↔ c.val = 7) ∧
    (∀ c, ¬ n6QuartetWordEvent (n6ExtendHalf n6ReflipHalf13)
      (n6ExtendHalf n6ReflipHalf31) c) ∧
    (∀ c, n6QuartetWordEvent (n6ExtendHalf n6ReflipHalf13)
      (n6ExtendHalf n6ReflipHalf15) c ↔ c.val = 5) ∧
    (∀ c, n6QuartetWordEvent (n6ExtendHalf n6ReflipHalf15)
      (n6ExtendHalf n6ReflipHalf13) c ↔ c.val = 7) ∧
    (∀ c, n6QuartetWordEvent (n6ExtendHalf n6ReflipHalf24)
      (n6ExtendHalf n6ReflipHalf15) c ↔ c.val = 3) ∧
    (∀ c, ¬ n6QuartetWordEvent (n6ExtendHalf n6ReflipHalf15)
      (n6ExtendHalf n6ReflipHalf24) c) ∧
    (∀ c, n6QuartetWordEvent (n6ExtendHalf n6ReflipHalf24)
      (n6ExtendHalf n6ReflipHalf11) c ↔ c.val = 10) ∧
    (∀ c, ¬ n6QuartetWordEvent (n6ExtendHalf n6ReflipHalf11)
      (n6ExtendHalf n6ReflipHalf24) c) := by
  repeat' constructor
  all_goals
    first
    | intro c; fin_cases c <;> norm_num [n6QuartetWordEvent, n6ExtendHalf,
        n6ReflipHalf11, n6ReflipHalf13, n6ReflipHalf14, n6ReflipHalf37,
        n6ReflipHalf31, n6ReflipHalf15, n6ReflipHalf24]
    | norm_num [n6QuartetWordEvent, n6ExtendHalf, n6ReflipHalf11,
        n6ReflipHalf13, n6ReflipHalf14, n6ReflipHalf37, n6ReflipHalf31,
        n6ReflipHalf15, n6ReflipHalf24]

/-- The relaxed n=6 half-words 15 and 31 cannot both be actual `bstar`
words. Their endpoint-event sets are empty in both orientations, while every
actual ordered pair has an endpoint event at its edge label. -/
private theorem n6_forbids_reflip_word_pair_15_31 {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (v15 v31 : Fin N)
    (h15 : ∀ t : Fin 22, bstar 11 N a v15 t.val = n6ExtendHalf n6ReflipHalf15 t)
    (h31 : ∀ t : Fin 22, bstar 11 N a v31 t.val = n6ExtendHalf n6ReflipHalf31 t) : False := by
  have hNo1531 : ∀ c, ¬ n6QuartetWordEvent
      (n6ExtendHalf n6ReflipHalf15) (n6ExtendHalf n6ReflipHalf31) c := by
    intro c
    fin_cases c <;> norm_num [n6QuartetWordEvent, n6ExtendHalf,
      n6ReflipHalf15, n6ReflipHalf31]
  have hNo3115 : ∀ c, ¬ n6QuartetWordEvent
      (n6ExtendHalf n6ReflipHalf31) (n6ExtendHalf n6ReflipHalf15) c := by
    intro c
    fin_cases c <;> norm_num [n6QuartetWordEvent, n6ExtendHalf,
      n6ReflipHalf15, n6ReflipHalf31]
  by_cases hlt : v15 < v31
  · have hL := bstar_left 11 N a hNZ hWAL (by omega) hlt
    have hR := bstar_right 11 N a hNZ hWAR (by omega) hlt
    have hEvent : bstarEvent a v15 v31 (a v15 v31) :=
      ⟨hL.1, hL.2, hR.1, hR.2⟩
    exact hNo1531 (a v15 v31)
      ((n6_bstar_event_iff_word_event a
        (n6ExtendHalf n6ReflipHalf15) (n6ExtendHalf n6ReflipHalf31)
        h15 h31 (a v15 v31)).1 hEvent)
  · by_cases hgt : v31 < v15
    · have hL := bstar_left 11 N a hNZ hWAL (by omega) hgt
      have hR := bstar_right 11 N a hNZ hWAR (by omega) hgt
      have hEvent : bstarEvent a v31 v15 (a v31 v15) :=
        ⟨hL.1, hL.2, hR.1, hR.2⟩
      exact hNo3115 (a v31 v15)
        ((n6_bstar_event_iff_word_event a
          (n6ExtendHalf n6ReflipHalf31) (n6ExtendHalf n6ReflipHalf15)
          h31 h15 (a v31 v15)).1 hEvent)
    · have heq : v15 = v31 := by omega
      subst v31
      have h15zero := h15 ⟨0, by omega⟩
      rw [h31 ⟨0, by omega⟩] at h15zero
      norm_num [n6ExtendHalf, n6ReflipHalf15, n6ReflipHalf31] at h15zero

/-! ### Two-chain order on the saturated one-transition anchors

The one-transition words are cyclic blocks of eleven ones.  For either
parity of their starts, the forced endpoint events orient the eleven
successor comparisons into two chains with common endpoints.  The odd
parity case is not obtained by blindly shifting the even case across the
cut: its second chain ends at start 11, and the edge from starts 13 and 11
is oriented toward 11 because its event is at cut 0.
-/

private def n6ParityBlockStart (p : Fin 2) (i : Fin 11) : Fin 22 :=
  ⟨(2 * i.val + p.val) % 22, Nat.mod_lt _ (by decide)⟩

private def n6AnchorNextIndex (i : Fin 11) : Fin 11 :=
  ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩

private theorem n6_anchor_forward_word_event_facts :
    ∀ p : Fin 2, ∀ i : Fin 11, (hi : i.val < 6 - p.val) →
      n6QuartetWordEvent
          (n6OneBlock (n6ParityBlockStart p i))
          (n6OneBlock (n6ParityBlockStart p (n6AnchorNextIndex i)))
          ⟨(2 * i.val + p.val) % 11, Nat.mod_lt _ (by decide)⟩ ∧
        (∀ c : Fin 11, ¬ n6QuartetWordEvent
          (n6OneBlock (n6ParityBlockStart p (n6AnchorNextIndex i)))
          (n6OneBlock (n6ParityBlockStart p i)) c) := by
  intro p i hi
  fin_cases p <;> fin_cases i <;>
    simp_all [n6QuartetWordEvent, n6OneBlock, n6ParityBlockStart,
      n6AnchorNextIndex]
  all_goals intro c
  all_goals fin_cases c <;>
    norm_num [n6QuartetWordEvent, n6OneBlock, n6ParityBlockStart,
      n6AnchorNextIndex]

private theorem n6_anchor_backward_word_event_facts :
    ∀ p : Fin 2, ∀ i : Fin 11, (hlo : 6 - p.val ≤ i.val) →
      (hhi : i.val < 10) →
      n6QuartetWordEvent
          (n6OneBlock (n6ParityBlockStart p (n6AnchorNextIndex i)))
          (n6OneBlock (n6ParityBlockStart p i))
          ⟨(2 * i.val + p.val - 11) % 11, Nat.mod_lt _ (by decide)⟩ ∧
        (∀ c : Fin 11, ¬ n6QuartetWordEvent
          (n6OneBlock (n6ParityBlockStart p i))
          (n6OneBlock (n6ParityBlockStart p (n6AnchorNextIndex i))) c) := by
  intro p i hlo hhi
  fin_cases p <;> fin_cases i <;>
    simp_all [n6QuartetWordEvent, n6OneBlock, n6ParityBlockStart,
      n6AnchorNextIndex]
  all_goals intro c
  all_goals fin_cases c <;>
    norm_num [n6QuartetWordEvent, n6OneBlock, n6ParityBlockStart,
      n6AnchorNextIndex]

private theorem n6_anchor_base_word_event_facts :
    ∀ p : Fin 2,
    n6QuartetWordEvent
        (n6OneBlock (n6ParityBlockStart p 0))
        (n6OneBlock (n6ParityBlockStart p 10))
        ⟨(9 + p.val) % 11, Nat.mod_lt _ (by decide)⟩ ∧
      (∀ c : Fin 11, ¬ n6QuartetWordEvent
        (n6OneBlock (n6ParityBlockStart p 10))
        (n6OneBlock (n6ParityBlockStart p 0)) c) := by
  intro p
  fin_cases p <;> simp_all [n6QuartetWordEvent, n6OneBlock,
    n6ParityBlockStart]
  all_goals intro c
  all_goals fin_cases c <;>
    norm_num [n6QuartetWordEvent, n6OneBlock, n6ParityBlockStart]

private theorem n6_anchor_order_of_word_event {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    {x y : Fin N} {u v : Fin 22}
    (hx : ∀ t : Fin 22, bstar 11 N a x t.val = n6OneBlock u t)
    (hy : ∀ t : Fin 22, bstar 11 N a y t.val = n6OneBlock v t)
    {c : Fin 11}
    (he : n6QuartetWordEvent (n6OneBlock u) (n6OneBlock v) c)
    (hrev : ∀ d : Fin 11,
      ¬ n6QuartetWordEvent (n6OneBlock v) (n6OneBlock u) d) : x < y := by
  apply bstar_only_forward_respects_order a hNZ hWAR hWAL (by omega)
  refine ⟨⟨c, ?_⟩, ?_⟩
  · exact (n6_bstar_event_iff_word_event a (n6OneBlock u) (n6OneBlock v)
      hx hy c).2 he
  · intro d hd
    exact hrev d ((n6_bstar_event_iff_word_event a
      (n6OneBlock v) (n6OneBlock u) hy hx d).1 hd)

/-- If eleven actual vertices realize all one-transition block words of a
fixed start parity, their vertex order is constrained to two increasing
chains with common minimum and maximum.  The long first chain ends at index
`6 - p`; the other rises from index 0 to index 10 and then descends to that
same endpoint.  This is a structural order restriction, not yet a global
bound on the number of non-anchor vertices. -/
private theorem n6_actual_anchors_two_chains {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (p : Fin 2) (v : Fin 11 → Fin N)
    (hword : ∀ i : Fin 11, ∀ t : Fin 22,
      bstar 11 N a (v i) t.val =
        n6OneBlock (n6ParityBlockStart p i) t) :
    (∀ i : Fin 11, i.val < 6 - p.val →
      v i < v (n6AnchorNextIndex i)) ∧
    v 0 < v 10 ∧
    (∀ i : Fin 11, 6 - p.val ≤ i.val → i.val < 10 →
      v (n6AnchorNextIndex i) < v i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨he, hrev⟩ := n6_anchor_forward_word_event_facts p i hi
    exact n6_anchor_order_of_word_event a hNZ hWAR hWAL
      (hword i) (hword (n6AnchorNextIndex i)) he hrev
  · obtain ⟨he, hrev⟩ := n6_anchor_base_word_event_facts p
    exact n6_anchor_order_of_word_event a hNZ hWAR hWAL
      (hword 0) (hword 10) he hrev
  · intro i hi₀ hi₁
    obtain ⟨he, hrev⟩ := n6_anchor_backward_word_event_facts p i hi₀ hi₁
    exact n6_anchor_order_of_word_event a hNZ hWAR hWAL
      (hword (n6AnchorNextIndex i)) (hword i) he hrev


/-- The last anchor index is the common top endpoint of the two chains. -/
private def n6AnchorLastIndex (p : Fin 2) : Fin 11 :=
  ⟨6 - p.val, by have hp := p.isLt; omega⟩

/-- The first anchor word has no `00` event in the endpoint-label window. -/
private theorem n6_anchor_min_no_00_pair (p : Fin 2) (c : Fin 11) :
    ¬ (n6OneBlock (n6ParityBlockStart p 0)
          ⟨c.val, by omega⟩ = false ∧
        n6OneBlock (n6ParityBlockStart p 0)
          ⟨c.val + 1, by omega⟩ = false) := by
  fin_cases p <;> fin_cases c <;>
    norm_num [n6OneBlock, n6ParityBlockStart]

/-- The last anchor word has no `11` event in the endpoint-label window. -/
private theorem n6_anchor_max_no_11_pair (p : Fin 2) (c : Fin 11) :
    ¬ (n6OneBlock (n6ParityBlockStart p (n6AnchorLastIndex p))
          ⟨c.val, by omega⟩ = true ∧
        n6OneBlock (n6ParityBlockStart p (n6AnchorLastIndex p))
          ⟨c.val + 1, by omega⟩ = true) := by
  fin_cases p <;> fin_cases c <;>
    norm_num [n6OneBlock, n6ParityBlockStart, n6AnchorLastIndex]

/-- Under the saturated one-transition word hypothesis, its first anchor is
the least actual vertex and its common chain endpoint is the greatest.  The
proof uses the endpoint-event necessity for every ordered pair: a vertex
before the first anchor would require a `00` pair in the anchor word, and a
vertex after the last anchor would require a `11` pair there. -/
private theorem n6_saturated_anchors_are_global_extremes {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (p : Fin 2) (v : Fin 11 → Fin N)
    (hword : ∀ i : Fin 11, ∀ t : Fin 22,
      bstar 11 N a (v i) t.val =
        n6OneBlock (n6ParityBlockStart p i) t) :
    ∀ x : Fin N, v 0 ≤ x ∧ x ≤ v (n6AnchorLastIndex p) := by
  intro x
  constructor
  · by_contra h
    have hx : x < v 0 := by omega
    have hL := bstar_left 11 N a hNZ hWAL (by decide) hx
    have hR := bstar_right 11 N a hNZ hWAR (by decide) hx
    let c : Fin 11 := a x (v 0)
    have he : bstarEvent a x (v 0) c := ⟨hL.1, hL.2, hR.1, hR.2⟩
    rcases he with ⟨_, _, hzero₀, hzero₁⟩
    apply n6_anchor_min_no_00_pair p c
    constructor
    · have hzero := hzero₀
      rw [hword 0 ⟨c.val, by omega⟩] at hzero
      exact hzero
    · have hzero := hzero₁
      rw [hword 0 ⟨c.val + 1, by omega⟩] at hzero
      exact hzero
  · by_contra h
    have hx : v (n6AnchorLastIndex p) < x := by omega
    have hL := bstar_left 11 N a hNZ hWAL (by decide) hx
    have hR := bstar_right 11 N a hNZ hWAR (by decide) hx
    let c : Fin 11 := a (v (n6AnchorLastIndex p)) x
    have he : bstarEvent a (v (n6AnchorLastIndex p)) x c :=
      ⟨hL.1, hL.2, hR.1, hR.2⟩
    rcases he with ⟨hone₀, hone₁, _, _⟩
    apply n6_anchor_max_no_11_pair p c
    constructor
    · have hone := hone₀
      rw [hword (n6AnchorLastIndex p) ⟨c.val, by omega⟩] at hone
      exact hone
    · have hone := hone₁
      rw [hword (n6AnchorLastIndex p) ⟨c.val + 1, by omega⟩] at hone
      exact hone



end SendovH3Local.Parent

namespace SendovH3Local.Parent

/-- Four-vertex diamond rigidity: under the exact threshold abstraction's
triangle-betweenness and no-zigzag predicates, a label pattern `c, c+2, c`
along four ordered vertices forces both crossing chords to have label `c+2`.
This is a local constraint; by itself it gives no bound on the number of
vertices. -/
private theorem n6_four_vertex_diamond {N : ℕ}
    (a : SendovH3LocalThreshold.Lab N 11)
    (hTB : SendovH3LocalThreshold.TB a) (hNZ : SendovH3LocalThreshold.NZ a)
    {i j k l : Fin N} (hij : i < j) (hjk : j < k) (hkl : k < l)
    {c : ℕ} (hc : c ≤ 8)
    (hijc : (a i j).val = c)
    (hjkc : (a j k).val = c + 2)
    (hklc : (a k l).val = c) :
    (a i k).val = c + 2 ∧ (a j l).val = c + 2 := by
  have hik : i < k := lt_trans hij hjk
  have hjl : j < l := lt_trans hjk hkl
  constructor
  · have htb := hTB i j k hij hjk
    have hnz := hNZ i k l hik hkl
    rcases htb with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;>
      rcases hnz with h | h <;> omega
  · have htb := hTB j k l hjk hkl
    have hnz := hNZ i j l hij hjl
    rcases htb with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;>
      rcases hnz with h | h <;> omega


/-- If the two outer labels of a four-vertex pattern differ by at most one
and the middle label is at least two above them, TB and NZ force both
crossing chords above the corresponding outer labels. -/
private theorem n6_peak_close_chord_bounds {N M : ℕ}
    (a : SendovH3LocalThreshold.Lab N M)
    (hTB : SendovH3LocalThreshold.TB a) (hNZ : SendovH3LocalThreshold.NZ a)
    {i j k l : Fin N} (hij : i < j) (hjk : j < k) (hkl : k < l)
    (h₁ : (a i j).val ≤ (a k l).val + 1)
    (h₂ : (a k l).val ≤ (a i j).val + 1)
    (hpeak : (a k l).val + 2 ≤ (a j k).val) :
    (a k l).val + 2 ≤ (a i k).val ∧
      (a i k).val ≤ (a j k).val ∧
      (a i j).val + 2 ≤ (a j l).val ∧
      (a j l).val ≤ (a j k).val := by
  have hik : i < k := lt_trans hij hjk
  have hjl : j < l := lt_trans hjk hkl
  have hx_u : (a i j).val ≤ (a i k).val := by
    rcases hTB i j k hij hjk with h | h <;> omega
  have hu_y : (a i k).val ≤ (a j k).val := by
    rcases hTB i j k hij hjk with h | h <;> omega
  have hz_w : (a k l).val ≤ (a j l).val := by
    rcases hTB j k l hjk hkl with h | h <;> omega
  have hw_y : (a j l).val ≤ (a j k).val := by
    rcases hTB j k l hjk hkl with h | h <;> omega
  have hz_u : (a k l).val + 2 ≤ (a i k).val := by
    rcases hNZ i k l hik hkl with h | h <;> omega
  have hx_w : (a i j).val + 2 ≤ (a j l).val := by
    rcases hNZ i j l hij hjl with h | h <;> omega
  exact ⟨hz_u, hu_y, hx_w, hw_y⟩


/-- The order-dual near-level pattern forces the crossing chords at least
two below the high outer labels. -/
private theorem n6_valley_close_chord_bounds {N M : ℕ}
    (a : SendovH3LocalThreshold.Lab N M)
    (hTB : SendovH3LocalThreshold.TB a) (hNZ : SendovH3LocalThreshold.NZ a)
    {i j k l : Fin N} (hij : i < j) (hjk : j < k) (hkl : k < l)
    (h₁ : (a i j).val ≤ (a k l).val + 1)
    (h₂ : (a k l).val ≤ (a i j).val + 1)
    (hvalley : (a j k).val + 2 ≤ (a i j).val) :
    (a j k).val ≤ (a i k).val ∧
      (a i k).val + 2 ≤ (a k l).val ∧
      (a j k).val ≤ (a j l).val ∧
      (a j l).val + 2 ≤ (a i j).val := by
  have hik : i < k := lt_trans hij hjk
  have hjl : j < l := lt_trans hjk hkl
  have hy_u : (a j k).val ≤ (a i k).val := by
    rcases hTB i j k hij hjk with h | h <;> omega
  have hu_x : (a i k).val ≤ (a i j).val := by
    rcases hTB i j k hij hjk with h | h <;> omega
  have hy_z : (a j k).val < (a k l).val := by omega
  have hy_w : (a j k).val ≤ (a j l).val := by
    rcases hTB j k l hjk hkl with h | h <;> omega
  have hw_z : (a j l).val ≤ (a k l).val := by
    rcases hTB j k l hjk hkl with h | h <;> omega
  have hu_z : (a i k).val + 2 ≤ (a k l).val := by
    rcases hNZ i k l hik hkl with h | h <;> omega
  have hw_x : (a j l).val + 2 ≤ (a i j).val := by
    rcases hNZ i j l hij hjl with h | h <;> omega
  exact ⟨hy_u, hu_z, hy_w, hw_x⟩


/-- Exact canonicalization of the saturated n=6 one-transition anchors.
The saturation theorem first gives a common start parity and a representative
in every quotient bin. This packages those representatives as an injective
`Fin 11` family with canonical block words, then records the two-chain order
forced by their actual endpoint events. -/
private theorem n6_saturated_anchors_canonical_two_chains {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (hVcard : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 1).card = 11) :
    ∃ p : Fin 2, ∃ v : Fin 11 → Fin N,
      Function.Injective v ∧
      (∀ i : Fin 11, bstarFullTransitionCount (n := 6) a (v i) = 1) ∧
      (∀ i : Fin 11, ∀ t : Fin 22,
        bstar 11 N a (v i) t.val =
          n6OneBlock (n6ParityBlockStart p i) t) ∧
      (∀ i : Fin 11, i.val < 6 - p.val →
        v i < v (n6AnchorNextIndex i)) ∧
      v 0 < v 10 ∧
      (∀ i : Fin 11, 6 - p.val ≤ i.val → i.val < 10 →
        v (n6AnchorNextIndex i) < v i) := by
  classical
  obtain ⟨e, hrepr, hcover⟩ :=
    n6_actual_saturated_one_transition_parity a hNZ hWAR hWAL hVcard
  let p : Fin 2 := if e then 1 else 0
  have hparity_bool : (if p.val = 1 then true else false) = e := by
    cases e <;> simp [p]
  let anchor : Fin 11 → Fin N := fun i => Classical.choose (hcover i)
  have hanchor (i : Fin 11) :
      bstarFullTransitionCount (n := 6) a (anchor i) = 1 ∧
        ∃ u : Fin 22,
          (∀ t : Fin 22, bstar 11 N a (anchor i) t.val = n6OneBlock u t) ∧
          u.val / 2 = i.val := Classical.choose_spec (hcover i)
  let start : Fin 11 → Fin 22 := fun i => Classical.choose (hanchor i).2
  have hstart (i : Fin 11) :
      (∀ t : Fin 22, bstar 11 N a (anchor i) t.val = n6OneBlock (start i) t) ∧
        (start i).val / 2 = i.val := Classical.choose_spec (hanchor i).2
  have hparity (i : Fin 11) : (start i).val % 2 = p.val := by
    obtain ⟨u, huword, huparity⟩ := hrepr (anchor i) (hanchor i).1
    have huEq : start i = u := n6_one_block_ext (start i) u
      (fun t => ((hstart i).1 t).symm.trans (huword t))
    have hbool : (if (start i).val % 2 = 1 then true else false) = e := by
      simpa [huEq] using huparity
    exact n6_parity_bool_injective (Nat.mod_lt _ (by decide)) p.isLt
      (hbool.trans hparity_bool.symm)
  have hcanonical_parity (i : Fin 11) :
      (n6ParityBlockStart p i).val % 2 = p.val := by
    simp only [n6ParityBlockStart]
    have hi := i.isLt
    have hp := p.isLt
    omega
  have hcanonical_bin (i : Fin 11) :
      (n6ParityBlockStart p i).val / 2 = i.val := by
    simp only [n6ParityBlockStart]
    have hi := i.isLt
    have hp := p.isLt
    omega
  have hstartEq (i : Fin 11) : start i = n6ParityBlockStart p i :=
    n6_one_block_start_eq_of_bin_parity
      ((hstart i).2.trans (hcanonical_bin i).symm)
      ((hparity i).trans (hcanonical_parity i).symm)
  let v : Fin 11 → Fin N := anchor
  have hword (i : Fin 11) (t : Fin 22) :
      bstar 11 N a (v i) t.val = n6OneBlock (n6ParityBlockStart p i) t := by
    simpa [v, hstartEq i] using (hstart i).1 t
  have hinj : Function.Injective v := by
    intro i j hij
    have hwords : ∀ t : Fin 22,
        n6OneBlock (n6ParityBlockStart p i) t =
          n6OneBlock (n6ParityBlockStart p j) t := by
      intro t
      calc
        n6OneBlock (n6ParityBlockStart p i) t = bstar 11 N a (v i) t.val :=
          (hword i t).symm
        _ = bstar 11 N a (v j) t.val := by rw [hij]
        _ = n6OneBlock (n6ParityBlockStart p j) t := hword j t
    have hstarts := n6_one_block_ext _ _ hwords
    apply Fin.ext
    have hval := congrArg Fin.val hstarts
    have hi : 2 * i.val + p.val < 22 := by
      have hi' := i.isLt
      have hp' := p.isLt
      omega
    have hj : 2 * j.val + p.val < 22 := by
      have hj' := j.isLt
      have hp' := p.isLt
      omega
    change (2 * i.val + p.val) % 22 = (2 * j.val + p.val) % 22 at hval
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
    omega
  obtain ⟨hfirst, hmiddle, hlast⟩ :=
    n6_actual_anchors_two_chains a hNZ hWAR hWAL p v hword
  exact ⟨p, v, hinj, (fun i => (hanchor i).1), hword,
    hfirst, hmiddle, hlast⟩


/-- At exact saturation, the eleven canonical anchors exhaust the entire
one-transition layer.  Every vertex outside this layer is therefore a
different transition type; the anchor endpoints also bound the whole vertex
order.  This packages saturation with the independently proved endpoint
extremality, without asserting a bound on the higher-transition vertices. -/
private theorem n6_saturated_one_transition_layer_is_anchors_and_extremes
    {N : ℕ} (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (hVcard : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 1).card = 11) :
    ∃ p : Fin 2, ∃ v : Fin 11 → Fin N,
      Function.Injective v ∧
      (∀ i : Fin 11, bstarFullTransitionCount (n := 6) a (v i) = 1) ∧
      (∀ i : Fin 11, ∀ t : Fin 22,
        bstar 11 N a (v i) t.val =
          n6OneBlock (n6ParityBlockStart p i) t) ∧
      (∀ x : Fin N, bstarFullTransitionCount (n := 6) a x = 1 →
        ∃ i : Fin 11, v i = x) ∧
      (∀ x : Fin N, v 0 ≤ x ∧ x ≤ v (n6AnchorLastIndex p)) := by
  classical
  obtain ⟨p, v, hinj, hvcount, hword, _, _, _⟩ :=
    n6_saturated_anchors_canonical_two_chains a hNZ hWAR hWAL hVcard
  have hglobal := n6_saturated_anchors_are_global_extremes
    a hNZ hWAR hWAL p v hword
  let V : Finset (Fin N) := Finset.univ.filter fun j =>
    bstarFullTransitionCount (n := 6) a j = 1
  have hVcard' : Fintype.card {j : Fin N // j ∈ V} = 11 := by
    calc
      Fintype.card {j : Fin N // j ∈ V} = V.card := Fintype.card_coe V
      _ = 11 := by simpa [V] using hVcard
  let g : Fin 11 → {j : Fin N // j ∈ V} := fun i =>
    ⟨v i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvcount i⟩⟩
  have hginj : Function.Injective g := by
    intro i j hij
    apply hinj
    exact congrArg Subtype.val hij
  have hgbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).2
      ⟨hginj, by simpa only [Fintype.card_fin] using hVcard'.symm⟩
  refine ⟨p, v, hinj, hvcount, hword, ?_, hglobal⟩
  intro x hx
  have hxmem : x ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  obtain ⟨i, hi⟩ := hgbij.2 ⟨x, hxmem⟩
  exact ⟨i, congrArg Subtype.val hi⟩


/-- The global endpoint anchors impose a concrete two-sided constraint on
every non-anchor.  The endpoint labels bracket the fixed end-to-end label
with the NZ separation, while the first and last anchor words force the two
adjacent bits at the corresponding incident labels.  This is intended as a
local input to the remaining n=6 non-anchor analysis; it does not bound their
number. -/
private theorem n6_nonanchor_endpoint_pair_constraints {N : ℕ}
    (a : Fin N → Fin N → Fin 11)
    (hTB : SendovH3LocalThreshold.TB a)
    (hNZ : SendovH3LocalThreshold.NZ a)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (p : Fin 2) (v : Fin 11 → Fin N)
    (hvcount : ∀ i : Fin 11, bstarFullTransitionCount (n := 6) a (v i) = 1)
    (hword : ∀ i : Fin 11, ∀ t : Fin 22,
      bstar 11 N a (v i) t.val =
        n6OneBlock (n6ParityBlockStart p i) t)
    (hglobal : ∀ x : Fin N,
      v 0 ≤ x ∧ x ≤ v (n6AnchorLastIndex p)) :
    ∀ x : Fin N, bstarFullTransitionCount (n := 6) a x ≠ 1 →
      v 0 < x ∧ x < v (n6AnchorLastIndex p) ∧
      ((a (v 0) x).val + 2 ≤ (a x (v (n6AnchorLastIndex p))).val ∨
        (a x (v (n6AnchorLastIndex p))).val + 2 ≤ (a (v 0) x).val) ∧
      (((a (v 0) x).val ≤ (a (v 0) (v (n6AnchorLastIndex p))).val ∧
          (a (v 0) (v (n6AnchorLastIndex p))).val ≤
            (a x (v (n6AnchorLastIndex p))).val) ∨
        ((a x (v (n6AnchorLastIndex p))).val ≤
            (a (v 0) (v (n6AnchorLastIndex p))).val ∧
          (a (v 0) (v (n6AnchorLastIndex p))).val ≤ (a (v 0) x).val)) ∧
      n6OneBlock (n6ParityBlockStart p 0)
        ⟨(a (v 0) x).val, by have h := (a (v 0) x).isLt; omega⟩ = true ∧
      n6OneBlock (n6ParityBlockStart p 0)
        ⟨(a (v 0) x).val + 1, by have h := (a (v 0) x).isLt; omega⟩ = true ∧
      n6OneBlock (n6ParityBlockStart p (n6AnchorLastIndex p))
        ⟨(a x (v (n6AnchorLastIndex p))).val,
          by have h := (a x (v (n6AnchorLastIndex p))).isLt; omega⟩ = false ∧
      n6OneBlock (n6ParityBlockStart p (n6AnchorLastIndex p))
        ⟨(a x (v (n6AnchorLastIndex p))).val + 1,
          by have h := (a x (v (n6AnchorLastIndex p))).isLt; omega⟩ = false := by
  intro x hx
  have hfirst_ne : v 0 ≠ x := by
    intro heq
    subst x
    exact hx (hvcount 0)
  have hlast_ne : x ≠ v (n6AnchorLastIndex p) := by
    intro heq
    subst x
    exact hx (hvcount (n6AnchorLastIndex p))
  have hfirst_lt : v 0 < x := lt_of_le_of_ne (hglobal x).1 hfirst_ne
  have hlast_lt : x < v (n6AnchorLastIndex p) :=
    lt_of_le_of_ne (hglobal x).2 hlast_ne
  have hsep := hNZ (v 0) x (v (n6AnchorLastIndex p)) hfirst_lt hlast_lt
  have hbetween := hTB (v 0) x (v (n6AnchorLastIndex p)) hfirst_lt hlast_lt
  have hleft := bstar_left 11 N a hNZ hWAL (by decide) hfirst_lt
  have hright := bstar_right 11 N a hNZ hWAR (by decide) hlast_lt
  let leftBit : Fin 22 :=
    ⟨(a (v 0) x).val, by have h := (a (v 0) x).isLt; omega⟩
  let leftNext : Fin 22 :=
    ⟨(a (v 0) x).val + 1, by have h := (a (v 0) x).isLt; omega⟩
  let rightBit : Fin 22 :=
    ⟨(a x (v (n6AnchorLastIndex p))).val,
      by have h := (a x (v (n6AnchorLastIndex p))).isLt; omega⟩
  let rightNext : Fin 22 :=
    ⟨(a x (v (n6AnchorLastIndex p))).val + 1,
      by have h := (a x (v (n6AnchorLastIndex p))).isLt; omega⟩
  have hleft0 : n6OneBlock (n6ParityBlockStart p 0) leftBit = true := by
    rw [← hword 0 leftBit]
    exact hleft.1
  have hleft1 : n6OneBlock (n6ParityBlockStart p 0) leftNext = true := by
    rw [← hword 0 leftNext]
    exact hleft.2
  have hright0 :
      n6OneBlock (n6ParityBlockStart p (n6AnchorLastIndex p)) rightBit = false := by
    rw [← hword (n6AnchorLastIndex p) rightBit]
    exact hright.1
  have hright1 :
      n6OneBlock (n6ParityBlockStart p (n6AnchorLastIndex p)) rightNext = false := by
    rw [← hword (n6AnchorLastIndex p) rightNext]
    exact hright.2
  exact ⟨hfirst_lt, hlast_lt, hsep, hbetween,
    hleft0, hleft1, hright0, hright1⟩


/-- The endpoint event windows and the TB/NZ bracket exclude one transition
direction at an extreme interior endpoint label.  This small arithmetic
lemma records the four parity/cut cases independently of `bstar`. -/
private theorem n6_local_endpoint_transition_direction_forbidden
    (p e L R : ℕ) (b : ℕ → Bool)
    (he : e = 1 ∨ e = 9)
    (hLrange0 : p = 0 → L ≤ 9) (hLrange1 : p = 1 → 1 ≤ L)
    (hRrange0 : p = 0 → 1 ≤ R) (hRrange1 : p = 1 → R ≤ 9)
    (hLlt : L < 11) (hRlt : R < 11)
    (hsep : L + 2 ≤ R ∨ R + 2 ≤ L)
    (hbetween : (L ≤ e ∧ e ≤ R) ∨ (R ≤ e ∧ e ≤ L))
    (hL0 : b L = false) (hL1 : b (L + 1) = false)
    (hR0 : b R = true) (hR1 : b (R + 1) = true) :
    (p = 0 → ¬(b e = true ∧ b (e + 1) = false)) ∧
    (p = 1 → ¬(b e = false ∧ b (e + 1) = true)) := by
  constructor
  · intro hp hevent
    rcases he with he | he
    · subst e
      rcases hbetween with ⟨hL, _⟩ | ⟨hR, _⟩
      · have hcases : L = 0 ∨ L = 1 := by omega
        rcases hcases with hzero | hone
        · have hbit : b 1 = false := by simpa [hzero] using hL1
          cases hbit.symm.trans hevent.1
        · have hbit : b 1 = false := by simpa [hone] using hL0
          cases hbit.symm.trans hevent.1
      · have hRone : R = 1 := by omega
        have hbit : b 2 = true := by simpa [hRone] using hR1
        cases hbit.symm.trans hevent.2
    · subst e
      rcases hbetween with ⟨_, hR⟩ | ⟨hR, _⟩
      · have hcases : R = 9 ∨ R = 10 := by omega
        rcases hcases with hnine | hten
        · have hbit : b 10 = true := by simpa [hnine] using hR1
          cases hbit.symm.trans hevent.2
        · have hbit : b 10 = true := by simpa [hten] using hR0
          cases hbit.symm.trans hevent.2
      · have hLnine : L = 9 := by omega
        have hbit : b 9 = false := by simpa [hLnine] using hL0
        cases hbit.symm.trans hevent.1
  · intro hp hevent
    rcases he with he | he
    · subst e
      rcases hbetween with ⟨hL, _⟩ | ⟨hR, _⟩
      · have hLone : L = 1 := by omega
        have hbit : b 2 = false := by simpa [hLone] using hL1
        cases hbit.symm.trans hevent.2
      · have hcases : R = 0 ∨ R = 1 := by omega
        rcases hcases with hzero | hone
        · have hbit : b 1 = true := by simpa [hzero] using hR1
          cases hbit.symm.trans hevent.1
        · have hbit : b 1 = true := by simpa [hone] using hR0
          cases hbit.symm.trans hevent.1
    · subst e
      rcases hbetween with ⟨_, hR⟩ | ⟨hR, _⟩
      · have hRnine : R = 9 := by omega
        have hbit : b 9 = true := by simpa [hRnine] using hR0
        cases hbit.symm.trans hevent.1
      · have hcases : L = 9 ∨ L = 10 := by omega
        rcases hcases with hnine | hten
        · have hbit : b 10 = false := by simpa [hnine] using hL1
          cases hbit.symm.trans hevent.2
        · have hbit : b 10 = false := by simpa [hten] using hL0
          cases hbit.symm.trans hevent.2

/-- For the two canonical endpoint anchors, simultaneous `11` and `00`
windows confine the left and right incident edge labels to these intervals. -/
private theorem n6_anchor_endpoint_window_ranges
    (p : Fin 2) (L R : Fin 11)
    (hL0 : n6OneBlock (n6ParityBlockStart p 0)
      ⟨L.val, by have h := L.isLt; omega⟩ = true)
    (hL1 : n6OneBlock (n6ParityBlockStart p 0)
      ⟨L.val + 1, by have h := L.isLt; omega⟩ = true)
    (hR0 : n6OneBlock (n6ParityBlockStart p (n6AnchorLastIndex p))
      ⟨R.val, by have h := R.isLt; omega⟩ = false)
    (hR1 : n6OneBlock (n6ParityBlockStart p (n6AnchorLastIndex p))
      ⟨R.val + 1, by have h := R.isLt; omega⟩ = false) :
    (p.val = 0 → L.val ≤ 9) ∧ (p.val = 1 → 1 ≤ L.val) ∧
    (p.val = 0 → 1 ≤ R.val) ∧ (p.val = 1 → R.val ≤ 9) := by
  have hp : p.val = 0 ∨ p.val = 1 := by omega
  rcases hp with hp | hp
  · have hpf : p = 0 := Fin.ext hp
    subst p
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _
      by_contra h
      have hval : L.val = 10 := by omega
      have hfin : L = 10 := Fin.ext hval
      subst L
      norm_num [n6OneBlock, n6ParityBlockStart] at hL1
    · intro h
      norm_num at h
    · intro _
      by_contra h
      have hval : R.val = 0 := by omega
      have hfin : R = 0 := Fin.ext hval
      subst R
      norm_num [n6OneBlock, n6ParityBlockStart, n6AnchorLastIndex] at hR0
    · intro h
      norm_num at h
  · have hpf : p = 1 := Fin.ext hp
    subst p
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      norm_num at h
    · intro _
      by_contra h
      have hval : L.val = 0 := by omega
      have hfin : L = 0 := Fin.ext hval
      subst L
      norm_num [n6OneBlock, n6ParityBlockStart] at hL0
    · intro h
      norm_num at h
    · intro _
      by_contra h
      have hval : R.val = 10 := by omega
      have hfin : R = 10 := Fin.ext hval
      subst R
      norm_num [n6OneBlock, n6ParityBlockStart, n6AnchorLastIndex] at hR1

/-- Canonical one-transition anchor words already have the required
direction at endpoint cuts 1 and 9: even starts avoid `10`, odd starts avoid
`01`. -/
private theorem n6_one_block_extreme_transition_direction_forbidden
    (p : Fin 2) (i : Fin 11) (e : Fin 11)
    (he : e.val = 1 ∨ e.val = 9) :
    (p.val = 0 → ¬(
      n6OneBlock (n6ParityBlockStart p i)
        ⟨e.val, by have h := e.isLt; omega⟩ = true ∧
      n6OneBlock (n6ParityBlockStart p i)
        ⟨e.val + 1, by have h := e.isLt; omega⟩ = false)) ∧
    (p.val = 1 → ¬(
      n6OneBlock (n6ParityBlockStart p i)
        ⟨e.val, by have h := e.isLt; omega⟩ = false ∧
      n6OneBlock (n6ParityBlockStart p i)
        ⟨e.val + 1, by have h := e.isLt; omega⟩ = true)) := by
  have he' : e = 1 ∨ e = 9 := by
    rcases he with he | he
    · left
      exact Fin.ext he
    · right
      exact Fin.ext he
  rcases he' with he | he <;> subst e
  all_goals fin_cases p
  all_goals fin_cases i
  all_goals norm_num [n6OneBlock, n6ParityBlockStart]

/-- In the saturated-anchor n=6 case, an endpoint edge of label 1 or 9
forces a single transition direction at that cut for every vertex.  For
non-anchors this is the TB/NZ endpoint bracket plus the two anchor event
windows; one-transition vertices are handled by their canonical block words. -/
private theorem n6_saturated_extreme_endpoint_transition_direction
    {N : ℕ} (a : Fin N → Fin N → Fin 11)
    (hTB : SendovH3LocalThreshold.TB a)
    (hNZ : SendovH3LocalThreshold.NZ a)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (hVcard : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 1).card = 11)
    (hN : 2 ≤ N)
    (e : Fin 11)
    (hend : (a (⟨0, by omega⟩ : Fin N)
      (⟨N - 1, by omega⟩ : Fin N)).val = e.val)
    (hext : e.val = 1 ∨ e.val = 9) :
    ∃ p : Fin 2, ∃ v : Fin 11 → Fin N,
      (∀ i : Fin 11, bstarFullTransitionCount (n := 6) a (v i) = 1) ∧
      (∀ i : Fin 11, ∀ t : Fin 22,
        bstar 11 N a (v i) t.val =
          n6OneBlock (n6ParityBlockStart p i) t) ∧
      (∀ x : Fin N,
        (p.val = 0 → ¬(bstar 11 N a x e.val = true ∧
          bstar 11 N a x (e.val + 1) = false)) ∧
        (p.val = 1 → ¬(bstar 11 N a x e.val = false ∧
          bstar 11 N a x (e.val + 1) = true))) := by
  obtain ⟨p, v, _, hvcount, hword, hcover, hglobal⟩ :=
    n6_saturated_one_transition_layer_is_anchors_and_extremes
      a hNZ hWAR hWAL hVcard
  let first : Fin N := ⟨0, by omega⟩
  let last : Fin N := ⟨N - 1, by omega⟩
  have hvfirstVal : (v 0).val = 0 := by
    have h := (hglobal first).1
    change (v 0).val ≤ 0 at h
    omega
  have hvlastVal : (v (n6AnchorLastIndex p)).val = N - 1 := by
    have h := (hglobal last).2
    change last.val ≤ (v (n6AnchorLastIndex p)).val at h
    have hv := (v (n6AnchorLastIndex p)).isLt
    simp [last] at h
    omega
  have hvfirst : v 0 = first := Fin.ext hvfirstVal
  have hvlast : v (n6AnchorLastIndex p) = last := Fin.ext hvlastVal
  have hend' : (a (v 0) (v (n6AnchorLastIndex p))).val = e.val := by
    rw [hvfirst, hvlast]
    exact hend
  refine ⟨p, v, hvcount, hword, ?_⟩
  intro x
  by_cases hx : bstarFullTransitionCount (n := 6) a x = 1
  · obtain ⟨i, hi⟩ := hcover x hx
    subst x
    have hblock := n6_one_block_extreme_transition_direction_forbidden p i e hext
    constructor
    · intro hp hbad
      apply hblock.1 hp
      constructor
      · simpa only [hword i ⟨e.val, by have hh := e.isLt; omega⟩] using hbad.1
      · simpa only [hword i ⟨e.val + 1, by have hh := e.isLt; omega⟩] using hbad.2
    · intro hp hbad
      apply hblock.2 hp
      constructor
      · simpa only [hword i ⟨e.val, by have hh := e.isLt; omega⟩] using hbad.1
      · simpa only [hword i ⟨e.val + 1, by have hh := e.isLt; omega⟩] using hbad.2
  · have hpairs := n6_nonanchor_endpoint_pair_constraints
      a hTB hNZ hWAR hWAL p v hvcount hword hglobal x hx
    rcases hpairs with
      ⟨hfirst, hlast, hsep, hbetween, hL0, hL1, hR0, hR1⟩
    let L : Fin 11 := a (v 0) x
    let R : Fin 11 := a x (v (n6AnchorLastIndex p))
    have hranges := n6_anchor_endpoint_window_ranges p L R
      (by simpa [L] using hL0) (by simpa [L] using hL1)
      (by simpa [R] using hR0) (by simpa [R] using hR1)
    have hleft := bstar_right 11 N a hNZ hWAR (by decide) hfirst
    have hright := bstar_left 11 N a hNZ hWAL (by decide) hlast
    have hbetween' :
        (L.val ≤ e.val ∧ e.val ≤ R.val) ∨
        (R.val ≤ e.val ∧ e.val ≤ L.val) := by
      have hbetweenVal := hbetween
      rw [hend'] at hbetweenVal
      rcases hbetweenVal with h | h
      · left
        constructor <;> omega
      · right
        constructor <;> omega
    have hlocal := n6_local_endpoint_transition_direction_forbidden
      p.val e.val L.val R.val (fun t => bstar 11 N a x t) hext
      (fun hp => hranges.1 hp) (fun hp => hranges.2.1 hp)
      (fun hp => hranges.2.2.1 hp) (fun hp => hranges.2.2.2 hp)
      L.isLt R.isLt hsep hbetween'
      (by simpa [L] using hleft.1) (by simpa [L] using hleft.2)
      (by simpa [R] using hright.1) (by simpa [R] using hright.2)
    constructor
    · intro hp hbad
      exact hlocal.1 hp hbad
    · intro hp hbad
      exact hlocal.2 hp hbad

/-- For a saturated n=6 anchor set with extreme endpoint label, a zero
left-slot charge at the next cut fixes the endpoints of the preceding
five-bit signature.  The fixed value is determined by the common transition
direction forced by the anchors. -/
private theorem n6_extreme_endpoint_zero_charge_signature_ends
    {N : ℕ} (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (e : Fin 11) (hext : e.val = 1 ∨ e.val = 9)
    (p : Fin 2)
    (hdir : ∀ x : Fin N,
      (p.val = 0 → ¬(bstar 11 N a x e.val = true ∧
        bstar 11 N a x (e.val + 1) = false)) ∧
      (p.val = 1 → ¬(bstar 11 N a x e.val = false ∧
        bstar 11 N a x (e.val + 1) = true)))
    (x : Fin N)
    (hzero : bstarLeftSlotCharge (n := 6) a
      ⟨e.val + 1, by rcases hext with h | h <;> omega⟩ x = 0) :
    bstarLeftSlotCharge (n := 6) a e x = 1 ∧
      sampledSig (n := 6) a e x ⟨0, by omega⟩ =
        (if p.val = 0 then true else false) ∧
      sampledSig (n := 6) a e x ⟨4, by omega⟩ =
        (if p.val = 0 then true else false) := by
  let b : ℕ → Bool := fun t => bstar 11 N a x t
  let c : Fin 11 := ⟨e.val + 1, by rcases hext with h | h <;> omega⟩
  have hidx0 : c.val + 11 - 1 = e.val + 11 := by dsimp [c]
  have hidx1 : c.val + 11 = e.val + 12 := by dsimp [c]
  have hcharge : 1 - sendovFlip (b (e.val + 11)) (b (e.val + 12)) = 0 := by
    simpa [bstarLeftSlotCharge, bstarLeftSlotFlip, b, c, hidx0, hidx1] using hzero
  have hanti0 : b (e.val + 11) = !b e.val := by
    simpa [b] using bstar_antipodal 11 N a hNZ hWAR hWAL (by decide) x e.val
  have hanti1 : b (e.val + 12) = !b (e.val + 1) := by
    have h := bstar_antipodal 11 N a hNZ hWAR hWAL (by decide) x (e.val + 1)
    have hidx : e.val + 1 + 11 = e.val + 12 := by omega
    simpa [b, hidx] using h
  have hcharge' : 1 - sendovFlip (!b e.val) (!b (e.val + 1)) = 0 := by
    rw [← hanti0, ← hanti1]
    exact hcharge
  have hflip : sendovFlip (b e.val) (b (e.val + 1)) = 1 := by
    cases h0 : b (e.val) <;> cases h1 : b (e.val + 1) <;>
      simp [sendovFlip, h0, h1] at hcharge' ⊢
  have htransition : b (e.val) ≠ b (e.val + 1) := by
    intro heq
    have hzero : sendovFlip (b e.val) (b (e.val + 1)) = 0 := by
      simp [sendovFlip, heq]
    omega
  have hbits : b (e.val) = (if p.val = 0 then false else true) ∧
      b (e.val + 1) = (if p.val = 0 then true else false) := by
    by_cases hp : p.val = 0
    · have hp' : p = 0 := Fin.ext hp
      subst p
      have hnot := (hdir x).1 rfl
      change ¬ (b (e.val) = true ∧ b (e.val + 1) = false) at hnot
      cases h0 : b (e.val) <;> cases h1 : b (e.val + 1) <;>
        simp_all [sendovFlip]
    · have hpval : p.val = 1 := by have := p.isLt; omega
      have hp' : p = 1 := Fin.ext hpval
      subst p
      have hnot := (hdir x).2 rfl
      change ¬ (b (e.val) = false ∧ b (e.val + 1) = true) at hnot
      cases h0 : b (e.val) <;> cases h1 : b (e.val + 1) <;>
        simp_all [sendovFlip]
  have hprev : b (e.val - 1) = b e.val := by
    by_contra hne
    have hege : 1 ≤ e.val := by rcases hext with h | h <;> omega
    have hidx : e.val - 1 + 1 = e.val := by omega
    have hidx' : e.val - 1 + 2 = e.val + 1 := by omega
    have hne' : bstar 11 N a x (e.val - 1) ≠
        bstar 11 N a x (e.val - 1 + 1) := by simpa [hidx] using hne
    have hni := bstar_no_island 11 N a hNZ hWAR hWAL (by decide) x (e.val - 1) hne'
    apply htransition
    simpa [b, hidx, hidx'] using hni
  have hnext : b (e.val + 1) = b (e.val + 2) := by
    have htransition' : bstar 11 N a x e.val ≠ bstar 11 N a x (e.val + 1) := by
      simpa [b] using htransition
    have hni := bstar_no_island 11 N a hNZ hWAR hWAL (by decide) x e.val htransition'
    simpa [b] using hni
  have hantiPrev : b (e.val + 10) = !b (e.val - 1) := by
    have h := bstar_antipodal 11 N a hNZ hWAR hWAL (by decide) x (e.val - 1)
    have hidx : e.val - 1 + 11 = e.val + 10 := by omega
    simpa [b, hidx] using h
  have hchargeE : bstarLeftSlotCharge (n := 6) a e x = 1 := by
    unfold bstarLeftSlotCharge bstarLeftSlotFlip
    change 1 - sendovFlip (b (e.val + 10)) (b (e.val + 11)) = 1
    rw [hantiPrev, hprev, hanti0]
    simp [sendovFlip]
  have hfirst : sampledSig (n := 6) a e x ⟨0, by omega⟩ =
      (if p.val = 0 then true else false) := by
    simpa [sampledSig, b, hnext] using hbits.2
  have hlast : sampledSig (n := 6) a e x ⟨4, by omega⟩ =
      (if p.val = 0 then true else false) := by
    have hvalue : b (e.val + 10) = (if p.val = 0 then true else false) := by
      rw [hantiPrev, hprev]
      cases p <;> simp [hbits.1]
    simpa [sampledSig, b] using hvalue
  exact ⟨hchargeE, hfirst, hlast⟩

/-- In the saturated-anchor n=6 case with an extreme endpoint edge, the two
charge classes at the next cut inject into 8 and 32 sampled signatures.  This
closes this local N≤40 subcase; it does not cover interior endpoint labels. -/
private theorem n6_saturated_extreme_endpoint_le_40
    {N : ℕ} (a : Fin N → Fin N → Fin 11)
    (hTB : SendovH3LocalThreshold.TB a)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (hVcard : (Finset.univ.filter fun j : Fin N =>
      bstarFullTransitionCount (n := 6) a j = 1).card = 11)
    (hN : 2 ≤ N) (e : Fin 11)
    (hend : (a (⟨0, by omega⟩ : Fin N)
      (⟨N - 1, by omega⟩ : Fin N)).val = e.val)
    (hext : e.val = 1 ∨ e.val = 9) : N ≤ 40 := by
  classical
  obtain ⟨p, _v, _hvcount, _hword, hdir⟩ :=
    n6_saturated_extreme_endpoint_transition_direction
      a hTB hNZ hWAR hWAL hVcard hN e hend hext
  let c : Fin 11 := ⟨e.val + 1, by rcases hext with h | h <;> omega⟩
  let u : Bool := if p.val = 0 then true else false
  let Z : Type := {x : Fin N // bstarLeftSlotCharge (n := 6) a c x = 0}
  let P : Type := {x : Fin N // bstarLeftSlotCharge (n := 6) a c x = 1}
  let Y : Type := {s : Fin 5 → Bool //
    s ⟨0, by omega⟩ = u ∧ s ⟨4, by omega⟩ = u}
  let fZ : Z → Y := fun x =>
    ⟨sampledSig (n := 6) a e x.1, by
      have hends := n6_extreme_endpoint_zero_charge_signature_ends
        a hNZ hWAR hWAL e hext p hdir x.1 x.2
      simpa [u] using hends.2⟩
  have hfZ : Function.Injective fZ := by
    intro x y hxy
    have hsig : sampledSig (n := 6) a e x.1 =
        sampledSig (n := 6) a e y.1 := congrArg Subtype.val hxy
    let E : Type := {z : Fin N // bstarLeftSlotCharge (n := 6) a e z = 1}
    have hinj : Function.Injective (fun z : E => sampledSig (n := 6) a e z.1) :=
      bstar_left_charge_signature_injective
        (n := 6) (N := N) (by omega) a hNZ hWAR hWAL e 1 (Or.inr rfl)
    have hxends := n6_extreme_endpoint_zero_charge_signature_ends
      a hNZ hWAR hWAL e hext p hdir x.1 x.2
    have hyends := n6_extreme_endpoint_zero_charge_signature_ends
      a hNZ hWAR hWAL e hext p hdir y.1 y.2
    let x' : E := ⟨x.1, hxends.1⟩
    let y' : E := ⟨y.1, hyends.1⟩
    have hxy' : x' = y' := hinj hsig
    have hval : x.1 = y.1 := congrArg (fun z : E => z.1) hxy'
    exact Subtype.ext hval
  have hYcard : Fintype.card Y = 8 := by
    let fwd : Y → (Fin 3 → Bool) := fun s i =>
      s.1 ⟨i.val + 1, by have hi := i.isLt; omega⟩
    let back : (Fin 3 → Bool) → Y := fun t =>
      ⟨(fun i : Fin 5 =>
        if i.val = 0 ∨ i.val = 4 then u
        else t ⟨(i.val + 2) % 3, Nat.mod_lt _ (by decide)⟩), by
        constructor <;> simp⟩
    let eY : Y ≃ (Fin 3 → Bool) := {
      toFun := fwd
      invFun := back
      left_inv := by
        intro s
        apply Subtype.ext
        funext i
        fin_cases i
        · exact s.2.1.symm
        · simp [fwd, back]
        · simp [fwd, back]
        · simp [fwd, back]
        · exact s.2.2.symm
      right_inv := by
        intro t
        funext i
        fin_cases i <;> simp [fwd, back]
    }
    calc
      Fintype.card Y = Fintype.card (Fin 3 → Bool) := Fintype.card_congr eY
      _ = 8 := by norm_num [Fintype.card_fun]
  let Zset : Finset (Fin N) := Finset.univ.filter fun x =>
    bstarLeftSlotCharge (n := 6) a c x = 0
  let Pset : Finset (Fin N) := Finset.univ.filter fun x =>
    bstarLeftSlotCharge (n := 6) a c x = 1
  have hZequiv : Z ≃ Zset := {
    toFun := fun x => ⟨x.1, by simp [Zset, x.2]⟩
    invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
    left_inv := by intro x; apply Subtype.ext; rfl
    right_inv := by intro x; apply Subtype.ext; rfl
  }
  have hZcard : Fintype.card Z = Zset.card := by
    calc
      _ = Fintype.card Zset := Fintype.card_congr hZequiv
      _ = Zset.card := Fintype.card_coe Zset
  have hZbound : Zset.card ≤ 8 := by
    have hcard := Fintype.card_le_of_injective fZ hfZ
    calc
      Zset.card = Fintype.card Z := hZcard.symm
      _ ≤ Fintype.card Y := hcard
      _ = 8 := hYcard
  let fP : P → (Fin 5 → Bool) := fun x => sampledSig (n := 6) a c x.1
  have hfP : Function.Injective fP :=
    bstar_left_charge_signature_injective
      (n := 6) (N := N) (by omega) a hNZ hWAR hWAL c 1 (Or.inr rfl)
  have hPtype : Fintype.card P ≤ 32 := by
    have hcard := Fintype.card_le_of_injective fP hfP
    have hword : Fintype.card (Fin 5 → Bool) = 32 := by
      norm_num [Fintype.card_fun]
    rw [hword] at hcard
    exact hcard
  have hPequiv : P ≃ Pset := {
    toFun := fun x => ⟨x.1, by simp [Pset, x.2]⟩
    invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
    left_inv := by intro x; apply Subtype.ext; rfl
    right_inv := by intro x; apply Subtype.ext; rfl
  }
  have hPcard : Fintype.card P = Pset.card := by
    calc
      _ = Fintype.card Pset := Fintype.card_congr hPequiv
      _ = Pset.card := Fintype.card_coe Pset
  have hPbound : Pset.card ≤ 32 := by rw [← hPcard]; exact hPtype
  have hcharge01 (x : Fin N) :
      bstarLeftSlotCharge (n := 6) a c x = 0 ∨
        bstarLeftSlotCharge (n := 6) a c x = 1 := by
    have hflip : bstarLeftSlotFlip (n := 6) a c x = 0 ∨
        bstarLeftSlotFlip (n := 6) a c x = 1 := by
      unfold bstarLeftSlotFlip
      change sendovFlip (bstar 11 N a x (c.val + 10))
        (bstar 11 N a x (c.val + 11)) = 0 ∨
        sendovFlip (bstar 11 N a x (c.val + 10))
          (bstar 11 N a x (c.val + 11)) = 1
      unfold sendovFlip
      split <;> simp
    unfold bstarLeftSlotCharge
    rcases hflip with h | h <;> simp [h]
  have hUnion : Zset ∪ Pset = Finset.univ := by
    ext x
    simp [Zset, Pset, hcharge01 x]
  have hDisjoint : Disjoint Zset Pset := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    omega
  have hNcalc : N = Zset.card + Pset.card := by
    have hcard := Finset.card_union_of_disjoint hDisjoint
    rw [hUnion] at hcard
    simpa using hcard
  omega


end SendovH3Local.Parent

namespace OMA.SendovH3EndpointSplit

open SendovH3Local.Parent

theorem near_proved : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2_H3_R1.H1 := by
  intro N hN a hTB hNZ hWAR hWAL hend
  rcases n6_h2_reduces_to_41_profile a hTB hNZ hWAR hWAL with h | h
  · exact h
  · obtain ⟨_, hV, _, _⟩ := h
    let e : Fin 11 := a ⟨0, by omega⟩ ⟨N-1, by omega⟩
    exact n6_saturated_extreme_endpoint_le_40 a hTB hNZ hWAR hWAL hV hN e rfl hend

end OMA.SendovH3EndpointSplit

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2_H3_R1.H1 := by
  exact OMA.SendovH3EndpointSplit.near_proved
