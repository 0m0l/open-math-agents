import FormalConjectures.OEIS.«109671»
import Mathlib

-- Reduction OeisA109671.conjecture.R3 of Conjectures associated with A109671
-- Credit: @doncan-orozco
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Strong induction with two walks. Let Z u start at u and move down by a (k+1)
when that is possible and up otherwise. Then a (2k+1) = Z 0 k + 1, so the
conjecture says that Z 0 takes every value. On a block where the sequence is
three times its own beginning, a walk that enters at r + 3q stays in its class
modulo three and equals r + 3 (Z q). Entering with every residue, on blocks of
unbounded length, reaches every value by strong induction for Z 0 and Z 1
together. Two of the six classes are proved here at the blocks 3 * 2^j; the
other four are the hypotheses. No prime similarity and no power of two is needed.

The tripling block is by @kyka776 (PR #13801) and the focusing argument by
@amp2600 (PR #29672), as assembled in R2 by @perturbedmuffin (PR #123494),
following Daniel Larsen, Focusing Sequences and Self-Similarity,
Fibonacci Quarterly 58 (2020), pp. 231-240.
-/

namespace OMA.R_OeisA109671_conjecture_R3
open OeisA109671 Finset

/-- The walk from `u` with steps `a 1, a 2, ...`: down when possible, else up. -/
private def Z (u : ℕ) : ℕ → ℕ
  | 0 => u
  | k + 1 => if a (k + 1) ≤ Z u k then Z u k - a (k + 1) else Z u k + a (k + 1)

/-- After position `B` the sequence is three times its first `N - 1` terms. -/
private def Triple (B N : ℕ) : Prop := ∀ k : ℕ, 0 < k → k < N → a (B + k) = 3 * a k

/-- The first walk enters arbitrarily long blocks at zero or six. -/
def H1 : Prop := ∀ N : ℕ, ∃ B : ℕ, Triple B N ∧ (Z 0 B = 0 ∨ Z 0 B = 6)

/-- The first walk enters arbitrarily long blocks at four or ten. -/
def H2 : Prop := ∀ N : ℕ, ∃ B : ℕ, Triple B N ∧ (Z 0 B = 4 ∨ Z 0 B = 10)

/-- The second walk enters arbitrarily long blocks at one or seven. -/
def H3 : Prop := ∀ N : ℕ, ∃ B : ℕ, Triple B N ∧ (Z 1 B = 1 ∨ Z 1 B = 7)

/-- The second walk enters arbitrarily long blocks at five or eleven. -/
def H4 : Prop := ∀ N : ℕ, ∃ B : ℕ, Triple B N ∧ (Z 1 B = 5 ∨ Z 1 B = 11)

lemma a_even (n : ℕ) : a (2 * n) = a n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  rw [a.eq_def, if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 2 * n / 2 = n by omega]

lemma a_odd (n : ℕ) (hn : 0 < n) :
    a (2 * n + 1) =
      if a (2 * n - 1) > a n then a (2 * n - 1) - a n else a (2 * n - 1) + a n := by
  rw [a.eq_def, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show (2 * n + 1 - 1) / 2 = n by omega, show 2 * n + 1 - 2 = 2 * n - 1 by omega]

lemma a_dyadic (n k : ℕ) : a (2 ^ k * n) = a n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, a_even, ih]

lemma a_block_scale (seed : ∀ k : ℕ, 0 < k → a (3 * 2 ^ k - 1) = 1) :
    ∀ k j : ℕ, 0 < j → j < 2 ^ k → a (3 * 2 ^ k + j) = 3 * a j := by
  have one : a 1 = 1 := by rw [a.eq_def]; decide
  have three : a 3 = 2 := by
    change a (2 * 1 + 1) = 2
    rw [a_odd 1 (by decide), show 2 * 1 - 1 = 1 by decide, one]
    decide
  intro k
  induction k with
  | zero =>
    intro j hj hlt
    simp at hlt
    omega
  | succ k ih =>
    have hb : 3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) := by rw [pow_succ']; ring
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    intro j
    induction j using Nat.strong_induction_on with
    | _ j smaller =>
      intro hj hjk
      obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' j
      · calc
          a (3 * 2 ^ (k + 1) + 2 * q) = a (3 * 2 ^ k + q) := by
            rw [show 3 * 2 ^ (k + 1) + 2 * q = 2 * (3 * 2 ^ k + q) by omega, a_even]
          _ = 3 * a q := ih q (by omega) (by omega)
          _ = 3 * a (2 * q) := by rw [a_even]
      · rcases Nat.eq_zero_or_pos q with rfl | hq
        · rw [show 2 * 0 + 1 = 1 by decide, hb, a_odd _ (by positivity), ← hb,
            seed (k + 1) (by omega), mul_comm 3 (2 ^ k), a_dyadic, three, one]
          decide
        · rw [show 3 * 2 ^ (k + 1) + (2 * q + 1) = 2 * (3 * 2 ^ k + q) + 1 by omega,
            a_odd _ (by positivity), a_odd q hq,
            show 2 * (3 * 2 ^ k + q) - 1 = 3 * 2 ^ (k + 1) + (2 * q - 1) by omega,
            smaller (2 * q - 1) (by omega) (by omega) (by omega), ih q hq (by omega)]
          split <;> split <;> omega

private theorem firstValue : a 1 = 1 := by rw [a.eq_def]; decide

private theorem parity (n : ℕ) : a n % 2 = if n % 3 = 0 then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [a.eq_def]
        decide
      rw [a_even, ih k (by omega)]
      split <;> split <;> omega
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [firstValue]
      have hp := ih (2 * k - 1) (by omega)
      have hq := ih k (by omega)
      rw [a_odd k hk]
      generalize hx : a (2 * k - 1) = x at hp ⊢
      generalize hy : a k = y at hq ⊢
      have hshift : 2 * k - 1 + 1 = 2 * k := Nat.sub_add_cancel (by omega)
      have hprev : (2 * k - 1) % 3 = (2 * (k % 3) + 2) % 3 := by omega
      have hnext : (2 * k + 1) % 3 = (2 * (k % 3) + 1) % 3 := by omega
      rw [hprev] at hp
      rw [hnext]
      have hc : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hc with h | h | h <;> simp [h] at hp hq ⊢ <;> split <;> omega

private theorem focus_and_seed :
    (∀ j i : ℕ, i < 3 * 2 ^ j - 1 → 2 * a (3 * 2 ^ j - (i + 1)) ≤
      (∑ t ∈ range i, a (3 * 2 ^ j - (t + 1))) + 2) ∧
    ∀ k : ℕ, 0 < k → a (3*2^k-1) = 1 := by
  let prefixSum (s : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ range k, s i

  have prefixSucc (s : ℕ → ℕ) (k : ℕ) :
      prefixSum s (k + 1) = prefixSum s k + s k := by
    exact sum_range_succ s k

  have oddSumLe (s t : ℕ → ℕ) (k : ℕ)
      (h : ∀ i < k, s i = t (2 * i + 1)) :
      prefixSum s k ≤ prefixSum t (2 * k) := by
    induction k with
    | zero => simp [prefixSum]
    | succ k ih =>
      rw [prefixSucc, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        prefixSucc, prefixSucc, h k (by omega)]
      have hle := ih fun i hi => h i (by omega)
      omega

  let Focus (s : ℕ → ℕ) (m : ℕ) : Prop :=
    ∀ i < m, 2 * s i ≤ prefixSum s i + 2

  have focusInterleave {s t : ℕ → ℕ} {m n : ℕ}
      (hs : Focus s m) (hn : n ≤ 2 * m + 1)
      (hseed : t 0 = 1) (heven : ∀ j < m, s j = t (2 * j + 1))
      (hstep : ∀ j, 2 * j + 2 < n → t (2 * j + 2) ≤ t (2 * j) + t (2 * j + 1)) :
      Focus t n := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
      · cases k with
        | zero => simp [hseed, prefixSum]
        | succ k =>
          have hi' : 2 * k + 2 < n := by omega
          have hk : k < m := by omega
          have hf := ih (2 * k) (by omega) (by omega)
          have hg := hs k hk
          rw [heven k hk] at hg
          have hle := oddSumLe s t k fun j hj => heven j (by omega)
          have ht := hstep k hi'
          rw [Nat.mul_succ, prefixSucc t (2 * k + 1), prefixSucc t (2 * k)]
          omega
      · have hk : k < m := by omega
        have hf := hs k hk
        have ht := oddSumLe s t k fun j hj => heven j (by omega)
        rw [heven k hk] at hf
        rw [prefixSucc]
        omega

  let reverseBlock (n i : ℕ) : ℕ := a (n - (i + 1))

  -- Reading the old block backward bounds the new odd terms by the remaining budget.
  have firstDouble {n : ℕ} (hn : 0 < n) (hm : 3 ∣ n)
      (hfocus : Focus (reverseBlock n) (n - 1)) :
      reverseBlock (2 * n) 0 = 1 := by
    have bound (j : ℕ) (hj : j < n) :
        a (2 * j + 1) ≤ prefixSum (reverseBlock n) (n - 1 - j) + 2 := by
      induction j with
      | zero =>
        simpa only [Nat.mul_zero, Nat.zero_add, firstValue] using
          (show 1 ≤ prefixSum (reverseBlock n) (n - 1 - 0) + 2 by omega)
      | succ j ih =>
        have hj' : j < n := by omega
        let k := n - 1 - (j + 1)
        have eq : n - 1 - j = k + 1 := by dsimp [k]; omega
        have hk : k < n - 1 := by dsimp [k]; omega
        have ha : reverseBlock n k = a (j + 1) := by
          unfold reverseBlock
          congr 1
          dsimp [k]
          omega
        have hb := ih hj'
        rw [eq, prefixSucc, ha] at hb
        have hc := hfocus k hk
        rw [ha] at hc
        rw [a_odd (j + 1) (by omega), show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
        change (if a (2 * j + 1) > a (j + 1) then a (2 * j + 1) - a (j + 1)
          else a (2 * j + 1) + a (j + 1)) ≤ prefixSum (reverseBlock n) k + 2
        split <;> omega
    have hlast := bound (n - 1) (by omega)
    rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega, Nat.sub_self] at hlast
    simp only [prefixSum, sum_range_zero, Nat.zero_add] at hlast
    have hmod : (2 * n - 1) % 3 ≠ 0 := by
      obtain ⟨q, hq⟩ := hm
      omega
    have hp := parity (2 * n - 1)
    rw [if_neg hmod] at hp
    change a (2 * n - 1) = 1
    omega

  have focusDouble {n : ℕ} (hn : 0 < n) (hm : 3 ∣ n)
      (hfocus : Focus (reverseBlock n) (n - 1)) :
      Focus (reverseBlock (2 * n)) (2 * n - 1) := by
    refine focusInterleave hfocus (by omega) (firstDouble hn hm hfocus) ?_ ?_
    · intro j hj
      unfold reverseBlock
      rw [show 2 * n - (2 * j + 1 + 1) = 2 * (n - (j + 1)) by omega, a_even]
    · intro j hj
      let k := n - (j + 1)
      have hk : 0 < k := by dsimp [k]; omega
      unfold reverseBlock
      rw [show 2 * n - (2 * j + 2 + 1) = 2 * k - 1 by dsimp [k]; omega,
        show 2 * n - (2 * j + 1) = 2 * k + 1 by dsimp [k]; omega,
        show 2 * n - (2 * j + 1 + 1) = 2 * k by dsimp [k]; omega,
        a_even, a_odd k hk]
      split <;> omega

  have hf (j : ℕ) : Focus (reverseBlock (3 * 2 ^ j)) (3 * 2 ^ j - 1) := by
    induction j with
    | zero =>
      intro i hi
      have hi' : i = 0 ∨ i = 1 := by simpa using (show i < 2 → i = 0 ∨ i = 1 by omega) hi
      rcases hi' with rfl | rfl
      · change 2 * a 2 ≤ prefixSum (reverseBlock 3) 0 + 2
        have h : a 2 = 1 := by rw [show (2 : ℕ) = 2 * 1 by decide, a_even, firstValue]
        simp [h, prefixSum]
      · change 2 * a 1 ≤ prefixSum (reverseBlock 3) 1 + 2
        rw [firstValue]
        omega
    | succ j ih =>
      rw [pow_succ, show 3 * (2 ^ j * 2) = 2 * (3 * 2 ^ j) by ring]
      exact focusDouble (by positivity) (dvd_mul_right 3 _) ih
  refine ⟨fun j i hi => hf j i hi, ?_⟩
  intro k hk
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk) with ⟨j, rfl⟩
  rw [pow_succ, show 3 * (2 ^ j * 2) = 2 * (3 * 2 ^ j) by ring]
  exact firstDouble (by positivity) (dvd_mul_right 3 _) (hf j)


private theorem a_eq_walk (k : ℕ) : a (2 * k + 1) = Z 0 k + 1 := by
  induction k with
  | zero => simp [firstValue, Z]
  | succ k ih =>
    rw [a_odd (k + 1) (by omega), show 2 * (k + 1) - 1 = 2 * k + 1 by omega, ih, Z]
    split <;> split <;> omega

private theorem walk_next (u k : ℕ) : Z u (k + 1) =
    if a (k + 1) ≤ Z u k then Z u k - a (k + 1) else Z u k + a (k + 1) := rfl

private theorem walk_opposite (k : ℕ) : (Z 0 k + Z 1 k) % 2 = 1 := by
  induction k with
  | zero => simp [Z]
  | succ k ih =>
    rw [Z, Z]
    split <;> split <;> omega

/-- On a tripled block a walk keeps its class modulo three. -/
private theorem walk_block {u B N r q : ℕ} (hB : Triple B N) (hr : r < 3)
    (h : Z u B = r + 3 * q) : ∀ k : ℕ, k < N → Z u (B + k) = r + 3 * Z q k := by
  intro k
  induction k with
  | zero => intro _; simpa [Z] using h
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := hB (k + 1) (by omega) hk
    rw [← Nat.add_assoc] at h2
    rw [← Nat.add_assoc, Z, Z, h1, h2]
    split <;> split <;> omega

private theorem secondValue : a 2 = 1 := by
  rw [show (2 : ℕ) = 2 * 1 by decide, a_even, firstValue]

private theorem walk_two (k : ℕ) : Z 2 (k + 2) = Z 0 (k + 2) := by
  induction k with
  | zero => simp [Z, firstValue, secondValue]
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, walk_next 2 (k + 2), walk_next 0 (k + 2), ih]

private theorem walk_three (k : ℕ) : Z 3 (k + 2) = Z 1 (k + 2) := by
  induction k with
  | zero => simp [Z, firstValue, secondValue]
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, walk_next 3 (k + 2), walk_next 1 (k + 2), ih]

private theorem block_at (N : ℕ) : Triple (3 * 2 ^ N) N := fun k hk hkN =>
  a_block_scale focus_and_seed.2 N k hk (hkN.trans Nat.lt_two_pow_self)

private theorem centre_value (j : ℕ) : a (3 * 2 ^ j) = 2 := by
  have three : a 3 = 2 := by
    change a (2 * 1 + 1) = 2
    rw [a_odd 1 (by decide), show 2 * 1 - 1 = 1 by decide, firstValue]
    decide
  rw [mul_comm, a_dyadic, three]

private theorem entry_zero (j : ℕ) : Z 0 (3 * 2 ^ j) = 2 := by
  have hp : 0 < 2 ^ j := by positivity
  have h := a_eq_walk (3 * 2 ^ j)
  have hs := focus_and_seed.2 (j + 1) (by omega)
  rw [a_odd _ (by positivity), centre_value,
    show 2 * (3 * 2 ^ j) - 1 = 3 * 2 ^ (j + 1) - 1 by rw [pow_succ]; congr 1; ring, hs] at h
  simp at h
  omega

/-- The focusing bound also forces the second walk to one before the centre. -/
private theorem entry_one (j : ℕ) : Z 1 (3 * 2 ^ j) = 3 := by
  have hp : 0 < 2 ^ j := by positivity
  have hfocus := focus_and_seed.1 j
  have hc := centre_value j
  have h0 := entry_zero j
  generalize 3 * 2 ^ j = n at *
  have hn : 3 ≤ n ∨ n < 3 := by omega
  rcases hn with hn | hn
  swap
  · have hn' : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hn' with rfl | rfl | rfl
    · simp [Z] at h0
    · rw [firstValue] at hc; omega
    · rw [secondValue] at hc; omega
  have bound (i : ℕ) (hi : i < n) :
      Z 1 i ≤ (∑ t ∈ range (n - 1 - i), a (n - (t + 1))) + 1 := by
    induction i with
    | zero => simp [Z]
    | succ i ih =>
      have hb := ih (by omega)
      have hf := hfocus (n - 1 - (i + 1)) (by omega)
      rw [show n - 1 - i = (n - 1 - (i + 1)) + 1 by omega, sum_range_succ] at hb
      rw [show n - (n - 1 - (i + 1) + 1) = i + 1 by omega] at hb hf
      rw [Z]
      split <;> omega
  have hlast := bound (n - 1) (by omega)
  simp at hlast
  have hopp := walk_opposite (n - 1)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hlast hopp
  have hw := walk_opposite (m + 1)
  rw [h0] at hw
  rw [Z, hc] at h0 hw ⊢
  split at h0 <;> split <;> omega

private theorem all_values (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (z : ℕ) :
    (∃ k, Z 0 (k + 2) = z) ∧ ∃ k, Z 1 (k + 2) = z := by
  have step {u r q z' B k : ℕ} (hB : Triple B (k + 3)) (hr : r < 3)
      (he : Z u B = r + 3 * q) (hz : Z q (k + 2) = z') : ∃ k, Z u (k + 2) = r + 3 * z' :=
    ⟨B + k, by rw [Nat.add_assoc, walk_block hB hr he (k + 2) (by omega), hz]⟩
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · have three : a 3 = 2 := by simpa using centre_value 0
      have five : a 5 = 1 := by
        change a (2 * 2 + 1) = 1
        rw [a_odd 2 (by decide), show 2 * 2 - 1 = 3 by decide, three, secondValue]
        decide
      have four : a 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 by decide, a_even, secondValue]
      have six : a 6 = 2 := by rw [show (6 : ℕ) = 2 * 3 by decide, a_even, three]
      have seven : a 7 = 3 := by
        change a (2 * 3 + 1) = 3
        rw [a_odd 3 (by decide), show 2 * 3 - 1 = 5 by decide, five, three]
        decide
      exact ⟨⟨0, by simp [Z, firstValue, secondValue]⟩,
        ⟨5, by simp [Z, firstValue, secondValue, three, four, five, six, seven]⟩⟩
    obtain ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩⟩ := ih (z / 3) (by omega)
    have hk2 : Z 2 (k0 + 2) = z / 3 := by rw [walk_two, hk0]
    have hk3 : Z 3 (k1 + 2) = z / 3 := by rw [walk_three, hk1]
    have hc : z = 0 + 3 * (z / 3) ∨ z = 1 + 3 * (z / 3) ∨ z = 2 + 3 * (z / 3) := by omega
    constructor
    · rcases hc with hc | hc | hc <;> rw [hc]
      · obtain ⟨B, hB, he | he⟩ := h1 (k0 + 3)
        · exact step (q := 0) hB (by omega) (by omega) hk0
        · exact step (q := 2) hB (by omega) (by omega) hk2
      · obtain ⟨B, hB, he | he⟩ := h2 (k1 + 3)
        · exact step (q := 1) hB (by omega) (by omega) hk1
        · exact step (q := 3) hB (by omega) (by omega) hk3
      · exact step (q := 0) (block_at (k0 + 3)) (by omega) (by rw [entry_zero]) hk0
    · rcases hc with hc | hc | hc <;> rw [hc]
      · exact step (q := 1) (block_at (k1 + 3)) (by omega) (by rw [entry_one]) hk1
      · obtain ⟨B, hB, he | he⟩ := h3 (k0 + 3)
        · exact step (q := 0) hB (by omega) (by omega) hk0
        · exact step (q := 2) hB (by omega) (by omega) hk2
      · obtain ⟨B, hB, he | he⟩ := h4 (k1 + 3)
        · exact step (q := 1) hB (by omega) (by omega) hk1
        · exact step (q := 3) hB (by omega) (by omega) hk3

theorem main : H1 → H2 → H3 → H4 → type_of% @OeisA109671.conjecture := by
  intro h1 h2 h3 h4 m hm
  obtain ⟨⟨k, hk⟩, _⟩ := all_values h1 h2 h3 h4 (m - 1)
  exact ⟨2 * (k + 2) + 1, by omega, by rw [a_eq_walk, hk]; omega⟩

end OMA.R_OeisA109671_conjecture_R3
