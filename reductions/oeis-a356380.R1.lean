import OMAStatements.S_oeis_a356380
import Mathlib

-- Reduction oeis-a356380.R1 of A356380: the LIRO diagonal hits every positive integer exactly once.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Row `n + 1` is row `n` with the diagonal entry `row n n` deleted and the two sides of that entry
shuffled. By induction the values in row `n` are exactly the positive integers outside
`{d 0, …, d (n - 1)}`, so the diagonal is injective. Surjectivity is split at 7: the values
`1, …, 7` occur among `d 0, …, d 8`, and every larger value is left open.
-/

namespace OMA.R_oeis_a356380_R1

open OMA.S_oeis_a356380

/-- The checked range: every positive `m ≤ 7` occurs on the diagonal. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → m ≤ 7 → ∃ n : ℕ, d n = m

/-- The open tail: every `m > 7` occurs on the diagonal. -/
def H2 : Prop := ∀ m : ℕ, 7 < m → ∃ n : ℕ, d n = m

lemma even_repr (i : ℕ) (h : i % 2 = 0) : i = 2 * (i / 2) := by
  have hdv : 2 ∣ i := (Nat.dvd_iff_mod_eq_zero).mpr h
  exact (Nat.mul_div_cancel' hdv).symm

lemma odd_repr (i : ℕ) (h : i % 2 ≠ 0) : i % 2 = 1 ∧ i = 2 * (i / 2) + 1 := by
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
  · exact (h h0).elim
  · refine ⟨h1, ?_⟩
    have hdm := Nat.div_add_mod i 2
    rw [h1] at hdm
    exact hdm.symm

/-- Deleting the diagonal index is a bijection on the remaining indices, and row `n + 1` reads row `n` through it. -/
lemma row_index (n : ℕ) :
    ∃ s : ℕ → ℕ,
      (∀ i, row (n + 1) i = row n (s i)) ∧
      (∀ i, s i ≠ n) ∧
      (∀ i j, s i = s j → i = j) ∧
      (∀ t, t ≠ n → ∃ i, s i = t) := by
  let s : ℕ → ℕ := fun i =>
    if i < 2 * n then
      if i % 2 = 0 then n - 1 - i / 2 else 2 * n - i / 2
    else
      i + 1
  have s_even : ∀ i, i < 2 * n → i % 2 = 0 → s i = n - 1 - i / 2 := by
    intro i hlt he
    have : s i =
        (if i < 2 * n then if i % 2 = 0 then n - 1 - i / 2 else 2 * n - i / 2 else i + 1) := rfl
    rw [this, if_pos hlt, if_pos he]
  have s_odd : ∀ i, i < 2 * n → i % 2 ≠ 0 → s i = 2 * n - i / 2 := by
    intro i hlt he
    have : s i =
        (if i < 2 * n then if i % 2 = 0 then n - 1 - i / 2 else 2 * n - i / 2 else i + 1) := rfl
    rw [this, if_pos hlt, if_neg he]
  have s_tail : ∀ i, ¬ i < 2 * n → s i = i + 1 := by
    intro i hlt
    have : s i =
        (if i < 2 * n then if i % 2 = 0 then n - 1 - i / 2 else 2 * n - i / 2 else i + 1) := rfl
    rw [this, if_neg hlt]
  have even_lt : ∀ i, i < 2 * n → i % 2 = 0 → s i < n := by
    intro i hlt he
    rw [s_even i hlt he]
    have hn : n ≠ 0 := by
      intro hn0
      subst hn0
      exact Nat.not_lt_zero i hlt
    exact lt_of_le_of_lt (Nat.sub_le (n - 1) (i / 2)) (Nat.pred_lt hn)
  have odd_bounds : ∀ i, i < 2 * n → i % 2 ≠ 0 → n < s i ∧ s i ≤ 2 * n := by
    intro i hlt he
    rw [s_odd i hlt he]
    obtain ⟨_, hi⟩ := odd_repr i he
    have hi_lt : 2 * (i / 2) + 1 < 2 * n := by
      rw [hi] at hlt
      exact hlt
    have hn : 0 < n := by omega
    have hdiv_le : i / 2 ≤ n - 1 := by omega
    have hbase : 2 * n - (n - 1) = n + 1 := by omega
    have hsub : 2 * n - (n - 1) ≤ 2 * n - i / 2 := Nat.sub_le_sub_left hdiv_le (2 * n)
    have hlow : n + 1 ≤ 2 * n - i / 2 := by
      rw [← hbase]
      exact hsub
    refine ⟨?_, Nat.sub_le _ _⟩
    omega
  have tail_gt : ∀ i, ¬ i < 2 * n → 2 * n < s i := by
    intro i hlt
    rw [s_tail i hlt]
    have : 2 * n ≤ i := Nat.le_of_not_lt hlt
    omega
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hlt : i < 2 * n
    · by_cases he : i % 2 = 0
      · rw [s_even i hlt he, row.eq_2, if_pos hlt, if_pos he]
        simp [pick]
      · rw [s_odd i hlt he, row.eq_2, if_pos hlt, if_neg he]
        simp [pick]
    · rw [s_tail i hlt, row.eq_2, if_neg hlt]
  · intro i
    by_cases hlt : i < 2 * n
    · by_cases he : i % 2 = 0
      · have hltn := even_lt i hlt he
        omega
      · have hgt := (odd_bounds i hlt he).1
        omega
    · have hgt := tail_gt i hlt
      have : n ≤ 2 * n := by omega
      omega
  · intro i j h
    by_cases hi : i < 2 * n
    · by_cases hei : i % 2 = 0
      · by_cases hj : j < 2 * n
        · by_cases hej : j % 2 = 0
          · have hsub : n - 1 - i / 2 = n - 1 - j / 2 := by
              rw [← s_even i hi hei, ← s_even j hj hej, h]
            have hi2le : i / 2 ≤ n - 1 := by
              have heqi := even_repr i hei
              have : 2 * (i / 2) < 2 * n := by
                rw [heqi] at hi
                exact hi
              omega
            have hj2le : j / 2 ≤ n - 1 := by
              have heqj := even_repr j hej
              have : 2 * (j / 2) < 2 * n := by
                rw [heqj] at hj
                exact hj
              omega
            have hdiv : i / 2 = j / 2 := by
              calc
                i / 2 = (n - 1) - ((n - 1) - i / 2) := (Nat.sub_sub_self hi2le).symm
                _ = (n - 1) - ((n - 1) - j / 2) := by rw [hsub]
                _ = j / 2 := Nat.sub_sub_self hj2le
            have hi_eq : i = 2 * (i / 2) := even_repr i hei
            have hj_eq : j = 2 * (j / 2) := even_repr j hej
            omega
          · exact absurd h (ne_of_lt (lt_trans (even_lt i hi hei) (odd_bounds j hj hej).1))
        · have hnle : n ≤ 2 * n := by omega
          exact absurd h
            (ne_of_lt (lt_trans (even_lt i hi hei) (lt_of_le_of_lt hnle (tail_gt j hj))))
      · by_cases hj : j < 2 * n
        · by_cases hej : j % 2 = 0
          · exact absurd h
              (ne_of_gt (lt_trans (even_lt j hj hej) (odd_bounds i hi hei).1))
          · have hsub : 2 * n - i / 2 = 2 * n - j / 2 := by
              rw [← s_odd i hi hei, ← s_odd j hj hej, h]
            obtain ⟨_, hi_eq⟩ := odd_repr i hei
            obtain ⟨_, hj_eq⟩ := odd_repr j hej
            have hi2le : i / 2 ≤ 2 * n := by
              have : 2 * (i / 2) + 1 < 2 * n := by
                rw [hi_eq] at hi
                exact hi
              omega
            have hj2le : j / 2 ≤ 2 * n := by
              have : 2 * (j / 2) + 1 < 2 * n := by
                rw [hj_eq] at hj
                exact hj
              omega
            have hdiv : i / 2 = j / 2 := by
              calc
                i / 2 = 2 * n - (2 * n - i / 2) := (Nat.sub_sub_self hi2le).symm
                _ = 2 * n - (2 * n - j / 2) := by rw [hsub]
                _ = j / 2 := Nat.sub_sub_self hj2le
            omega
        · exact absurd h (ne_of_lt (lt_of_le_of_lt (odd_bounds i hi hei).2 (tail_gt j hj)))
    · by_cases hj : j < 2 * n
      · by_cases hej : j % 2 = 0
        · have hnle : n ≤ 2 * n := by omega
          exact absurd h
            (ne_of_gt (lt_trans (even_lt j hj hej) (lt_of_le_of_lt hnle (tail_gt i hi))))
        · exact absurd h (ne_of_gt (lt_of_le_of_lt (odd_bounds j hj hej).2 (tail_gt i hi)))
      · have : i + 1 = j + 1 := by rw [← s_tail i hi, ← s_tail j hj, h]
        omega
  · intro t ht
    by_cases htn : t < n
    · set i := 2 * (n - 1 - t) with hi_def
      refine ⟨i, ?_⟩
      have hi_lt : i < 2 * n := by
        rw [hi_def]
        omega
      have he : i % 2 = 0 := by
        rw [hi_def]
        exact Nat.mul_mod_right 2 (n - 1 - t)
      rw [s_even i hi_lt he, hi_def]
      have hdiv : (2 * (n - 1 - t)) / 2 = n - 1 - t :=
        Nat.mul_div_cancel_left (n - 1 - t) (by decide : 0 < 2)
      rw [hdiv]
      exact Nat.sub_sub_self (by omega : t ≤ n - 1)
    · by_cases h2 : t ≤ 2 * n
      · have hgt : n < t := by omega
        set i := 2 * (2 * n - t) + 1 with hi_def
        refine ⟨i, ?_⟩
        have hi_lt : i < 2 * n := by
          rw [hi_def]
          omega
        have hodd : i % 2 ≠ 0 := by
          rw [hi_def]
          have hz : (2 * (2 * n - t)) % 2 = 0 := Nat.mul_mod_right 2 (2 * n - t)
          have : (2 * (2 * n - t) + 1) % 2 = 1 := by
            rw [Nat.add_mod, hz]
          omega
        rw [s_odd i hi_lt hodd, hi_def]
        have hdiv : (2 * (2 * n - t) + 1) / 2 = 2 * n - t :=
          Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hdiv]
        exact Nat.sub_sub_self h2
      · have hi : ¬ t - 1 < 2 * n := by omega
        refine ⟨t - 1, ?_⟩
        rw [s_tail (t - 1) hi]
        omega

lemma row_pos (n i : ℕ) : 0 < row n i := by
  induction n generalizing i with
  | zero =>
    simp only [row.eq_1]
    omega
  | succ n ih =>
    rw [row.eq_2]
    split_ifs with hlt he
    · unfold pick
      exact ih _
    · unfold pick
      exact ih _
    · exact ih _

lemma d_pos (n : ℕ) : 0 < d n := by
  simpa [d] using row_pos n n

lemma row_step (n : ℕ)
    (inj : ∀ i j, row n i = row n j → i = j)
    (img : ∀ m : ℕ, 0 < m → ((∃ i, row n i = m) ↔ ∀ k, k < n → d k ≠ m)) :
    (∀ i j, row (n + 1) i = row (n + 1) j → i = j) ∧
    (∀ m : ℕ, 0 < m → ((∃ i, row (n + 1) i = m) ↔ ∀ k, k < n + 1 → d k ≠ m)) := by
  obtain ⟨s, hsrow, hsne, hsinj, hssurj⟩ := row_index n
  constructor
  · intro i j h
    rw [hsrow i, hsrow j] at h
    exact hsinj i j (inj _ _ h)
  · intro m hm
    constructor
    · intro ⟨i, hi⟩
      rw [hsrow i] at hi
      have hmem : ∀ k, k < n → d k ≠ m := (img m hm).mp ⟨s i, hi⟩
      intro k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk' | rfl
      · exact hmem k hk'
      · intro hdk
        exact hsne i (inj _ _ (hi.trans hdk.symm))
    · intro havoid
      have hprev : ∀ k, k < n → d k ≠ m := fun k hk => havoid k (Nat.lt_succ_of_lt hk)
      obtain ⟨t, ht⟩ := (img m hm).mpr hprev
      have htn : t ≠ n := by
        intro htn
        exact havoid n (Nat.lt_succ_self n) (by simpa [d, htn] using ht)
      obtain ⟨i, hi⟩ := hssurj t htn
      exact ⟨i, by rw [hsrow i, hi, ht]⟩

lemma row_facts (n : ℕ) :
    (∀ i j, row n i = row n j → i = j) ∧
    (∀ m : ℕ, 0 < m → ((∃ i, row n i = m) ↔ ∀ k, k < n → d k ≠ m)) := by
  induction n with
  | zero =>
    constructor
    · intro i j h
      simpa [row.eq_1] using h
    · intro m hm
      constructor
      · intro _ k hk
        cases hk
      · intro _
        exact ⟨m - 1, by simp only [row.eq_1]; omega⟩
  | succ n ih =>
    exact row_step n ih.1 ih.2

lemma d_inj {a b : ℕ} (h : d a = d b) : a = b := by
  rcases Nat.lt_trichotomy a b with hlt | rfl | hgt
  · have hrow : row b b = d a := by
      rw [d]
      rw [d, d] at h
      exact h.symm
    have hall : ∀ k, k < b → d k ≠ d a :=
      ((row_facts b).2 (d a) (d_pos a)).mp ⟨b, hrow⟩
    exact (hall a hlt rfl).elim
  · rfl
  · have hrow : row a a = d b := by
      rw [d]
      rw [d, d] at h
      exact h
    have hall : ∀ k, k < a → d k ≠ d b :=
      ((row_facts a).2 (d b) (d_pos b)).mp ⟨a, hrow⟩
    exact (hall b hgt rfl).elim

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356380.main := by
  intro h1 h2 m hm
  have hex : ∃ n, d n = m := by
    by_cases hm7 : m ≤ 7
    · exact h1 m hm hm7
    · exact h2 m (by omega)
  obtain ⟨n, hn⟩ := hex
  refine ExistsUnique.intro n hn ?_
  intro n' hn'
  exact d_inj (hn'.trans hn.symm)

end OMA.R_oeis_a356380_R1
