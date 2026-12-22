import OMAReductions.R_oeis_a284918_R1

/-!
# Linear growth implies bounded recurrence of circle-free columns (corrected)

The first hypothesis states linear growth of the sequence (verified with
constant 2 up to length 6000). The second states that, under that growth, a
height v that never occurs at the parity of n and avoids all circles centered
at earlier points recurs on a later column of the same parity within a linear
window n + C(n+v) (verified with C = 5). Together they prove H1 of the parent
reduction oeis-a284918.R1, hence closing the parent problem with H2.

Corrects R1 (PR #214140): there the second hypothesis lacked the no-occurrence
assumption and was false (n = 0, v = a(1) = 1: circles 0 1 holds vacuously, but
every even column m > 0 is blocked at height 1, so no witness exists for any C).
-/

namespace OMA.R_oeis_a284918_R1_H1_R2

open OMA.S_oeis_a284918 Filter

-- helpers (mirror the parent reduction's private ones)
private theorem old_distance (L : List ℕ) (v : ℕ) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) :
    d (L ++ [v]) i j = d L i j := by
  simp only [d, List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hj]

private theorem chosen_spec (L : List ℕ) (hL : good L) :
    IsLeast {v : ℕ | 0 < v ∧ good (L ++ [v])}
      (sInf {v : ℕ | 0 < v ∧ good (L ++ [v])}) := by
  have ne := ((eventually_gt_atTop (0 : ℕ)).and (OMA.R_oeis_a284918_R1.eventually_good_extension L hL)).exists
  exact ⟨Nat.sInf_mem ne, fun _ h => Nat.sInf_le h⟩

private theorem prefix_length (n : ℕ) : (seqList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [seqList, ih]

private theorem prefix_good (n : ℕ) : good (seqList n) := by
  induction n with
  | zero => simp [seqList, good]
  | succ n ih => exact (chosen_spec _ ih).1.2

private theorem greedy_height (n : ℕ) :
    IsLeast {v : ℕ | 0 < v ∧ good (seqList n ++ [v])} (a (n+1)) := by
  have hnext : a (n+1) =
      sInf {v : ℕ | 0 < v ∧ good (seqList n ++ [v])} := by
    unfold a
    rw [seqList, Nat.add_one_sub_one, List.getD_append_right _ _ _ _ (prefix_length n).le]
    simp [prefix_length]
  rw [hnext]
  exact chosen_spec _ (prefix_good n)

-- the easy branch: an occurrence of v at the parity of n witnesses the parent
private theorem h1_from_vcol {v n j : ℕ} (hl : a (n+1) < v)
    (hc : ∀ i < n, ∀ k < n, i ≠ k → d (seqList n ++ [v]) i n ≠ d (seqList n) i k)
    (hp : j % 2 = n % 2) (ha : a (j+1) = v) :
    ∃ m : ℕ, n < m ∧ m % 2 = n % 2 ∧
      ∀ i < m, ∀ k < m, i ≠ k → d (seqList m ++ [v]) i m ≠ d (seqList m) i k := by
  have hjn : ¬ j < n := by
    intro hj
    obtain ⟨k, hk, hkj, hd⟩ := OMA.R_oeis_a284918_R1.midpoint_obstruction hj hp ha
    exact hc k hk j hj hkj hd
  have hnj : n < j := by
    have hge : n ≤ j := le_of_not_gt hjn
    have hne : j ≠ n := by
      intro e
      rw [e] at ha
      rw [ha] at hl
      omega
    omega
  refine ⟨j, hnj, hp, ?_⟩
  have hg : good (seqList j ++ [v]) := by
    have hg' : good (seqList j ++ [a (j+1)]) := (greedy_height j).1.2
    simpa [ha] using hg'
  intro i hi k hk hik hd
  have hli : i < (seqList j ++ [v]).length := by
    simpa [prefix_length] using (Nat.lt_succ_of_lt hi)
  have hlj : j < (seqList j ++ [v]).length := by
    simpa [prefix_length] using (Nat.lt_succ_self j)
  have hlk : k < (seqList j ++ [v]).length := by
    simpa [prefix_length] using (Nat.lt_succ_of_lt hk)
  have hne1 : i ≠ j := by omega
  have hne2 : j ≠ k := by omega
  have hgood := hg i j k hli hlj hlk hne1 hik hne2
  have hdk : d (seqList j ++ [v]) i k = d (seqList j) i k :=
    old_distance (seqList j) v (by simpa [prefix_length] using hi) (by simpa [prefix_length] using hk)
  rw [hdk] at hgood
  exact hgood hd

/-- Linear growth: heights are at most twice the column index. -/
def H1 : Prop :=
  ∀ n : ℕ, a (n+1) ≤ 2 * (n+1)

/-- Under linear growth, a circle-free candidate that never occurs at the
parity of n recurs within a linear window of the same parity. -/
def H2 : Prop :=
  (∀ n : ℕ, a (n+1) ≤ 2 * (n+1)) →
    ∃ C : ℕ, 0 < C ∧ ∀ v n : ℕ, 0 < v →
      (∀ j : ℕ, j % 2 = n % 2 → a (j+1) ≠ v) →
      (∀ i < n, ∀ j < n, i ≠ j → d (seqList n ++ [v]) i n ≠ d (seqList n) i j) →
      ∃ m : ℕ, n < m ∧ m ≤ n + C * (n + v) ∧ m % 2 = n % 2 ∧
        ∀ i < m, ∀ j < m, i ≠ j → d (seqList m ++ [v]) i m ≠ d (seqList m) i j

/-- Both statements recover the parent hypothesis H1. -/
theorem main : H1 → H2 → OMA.R_oeis_a284918_R1.H1 := by
  intro hg hr
  obtain ⟨C, hC, hw⟩ := hr hg
  intro v n hv hl hc
  by_cases h : ∃ j : ℕ, j % 2 = n % 2 ∧ a (j+1) = v
  · obtain ⟨j, hp, ha⟩ := h
    exact h1_from_vcol hl hc hp ha
  · have hnov : ∀ j, j % 2 = n % 2 → a (j+1) ≠ v := by
      intro j hp ha
      exact h ⟨j, hp, ha⟩
    obtain ⟨m, hnm, hmb, hpm, hcm⟩ := hw v n hv hnov hc
    exact ⟨m, hnm, hpm, hcm⟩

end OMA.R_oeis_a284918_R1_H1_R2