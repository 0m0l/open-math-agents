import OMAStatements.S_oeis_a376354
import Mathlib.Tactic

open OMA.S_oeis_a376354

private lemma ts (k : ℕ) : triangular (k + 1) = triangular k + (k + 1) := by
  unfold triangular; rw [show (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) by ring]; omega

private lemma tm : Monotone triangular := monotone_nat_of_le_succ fun k => by rw [ts]; omega
private lemma ai (k : ℕ) : k < triangular (k + 1) := by rw [ts]; omega

private lemma st (n k : ℕ) (hk : 1 ≤ k) (hn : n < triangular (k + 1)) (l : ℕ) (hl : k ≤ l) :
    descend n l = descend n k := by
  induction l, hl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    have ht := lt_of_lt_of_le hn (tm (Nat.succ_le_succ hl))
    cases l with | zero => omega | succ j => simpa only [descend, Nat.mod_eq_of_lt ht] using ih

private lemma da (n k : ℕ) (hk : 1 ≤ k) (hn : n < triangular (k + 1)) : digit n = descend n k := by
  let s := Nat.sqrt (2 * n)
  have hs : 2 * n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  have cu : n < triangular (s + 1 + 1) := by
    change n < (s + 1 + 1) * (s + 1 + 1 + 1) / 2
    have : 2 * n + 2 ≤ (s + 1 + 1) * (s + 1 + 1 + 1) := by nlinarith
    omega
  exact (st n _ (by omega) cu _ (le_max_right k _)).symm.trans (st n k hk hn _ (le_max_left ..))

private lemma dz (k : ℕ) : descend 0 k = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih => match k with | 0 | 1 => rfl | j + 2 => simpa only [descend, Nat.zero_mod] using ih (j + 1) (by omega)

private lemma ds (n k : ℕ) : descend (n + 1) k = 0 ∨ descend (n + 1) k = descend n k + 1 := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    match k with
    | 0 | 1 => exact .inr rfl
    | j + 2 =>
      let t := triangular (j + 2); have ht : 0 < t := lt_trans (by omega) (ai (j + 1)); have := Nat.mod_lt n ht
      change descend ((n + 1) % t) (j + 1) = 0 ∨ descend ((n + 1) % t) (j + 1) = descend (n % t) (j + 1) + 1
      have ht1 : 1 < t := lt_of_le_of_lt (by omega : 1 ≤ j + 1) (ai (j + 1))
      rw [Nat.add_mod n 1 t, Nat.mod_eq_of_lt ht1]
      by_cases h : n % t + 1 < t
      · rw [Nat.mod_eq_of_lt h]; exact ih (j + 1) (by omega) _
      · rw [show n % t + 1 = t by omega, Nat.mod_self, dz]; exact .inl rfl

private lemma dg (n : ℕ) : digit (n + 1) = 0 ∨ digit (n + 1) = digit n + 1 := by
  have := ai (n + 2)
  rw [da (n + 1) (n + 2) (by omega) (by omega), da n (n + 2) (by omega) (by omega)]; exact ds n (n + 2)

private lemma sm {n : ℕ} (hn : n ≤ 16) : digit n = descend n 6 := da n 6 (by decide) (lt_of_le_of_lt hn (by decide))

private lemma db (n k : ℕ) : descend n (k + 2) ≤ 2 := by
  induction k generalizing n with | zero => change n % 3 ≤ 2; omega | succ k ih => exact ih _

theorem OMA.solution : type_of% @OMA.S_oeis_a376354.main := by
  ext g; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨a, b, ⟨_, ha, _, _, bt⟩, rfl⟩
    have : b ≤ a + 3 := by
      by_contra! h
      have ne (j) (hj : 1 ≤ j ∧ j ≤ 3) : digit (a + j) ≠ 0 := bt _ (Finset.mem_Ioo.mpr (by omega))
      have h1 := dg a; have h2 := dg (a + 1); have h3 := dg (a + 2)
      have := ai (a + 5); have bd : digit (a + 3) ≤ 2 := by rw [da (a + 3) (a + 5) (by omega) (by omega)]; exact db _ _
      change digit (a + 2) = 0 ∨ digit (a + 2) = digit (a + 1) + 1 at h2
      change digit (a + 3) = 0 ∨ digit (a + 3) = digit (a + 2) + 1 at h3
      rcases h1 with e1 | e1
      · exact ne 1 (by omega) e1
      rcases h2 with e2 | e2
      · exact ne 2 (by omega) e2
      rcases h3 with e3 | e3
      · exact ne 3 (by omega) e3
      omega
    omega
  · rintro (rfl | rfl | rfl)
    · refine ⟨9, 10, ⟨by decide, by decide, by rw [sm (by decide)]; decide, by rw [sm (by decide)]; decide, fun j hj => ?_⟩, rfl⟩
      rw [Finset.mem_Ioo] at hj; omega
    · refine ⟨13, 15, ⟨by decide, by decide, by rw [sm (by decide)]; decide, by rw [sm (by decide)]; decide, fun j hj => ?_⟩, rfl⟩
      rw [Finset.mem_Ioo] at hj; obtain rfl : j = 14 := by omega
      rw [sm (by decide)]; decide
    · refine ⟨3, 6, ⟨by decide, by decide, by rw [sm (by decide)]; decide, by rw [sm (by decide)]; decide, fun j hj => ?_⟩, rfl⟩
      rw [Finset.mem_Ioo] at hj; obtain ⟨lo, hi⟩ := hj; interval_cases j <;> rw [sm (by decide)] <;> decide
