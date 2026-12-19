import OMAReductions.R_oeis_a025482_R1

namespace A025482Bound

open OMA.S_oeis_a025482

theorem a_zero : a 0 = 0 := by rw [a]

theorem a_succ (n : ℕ) : a (n + 1) =
    if (n + 1) % 3 = 0 ∧ a ((n + 1) / 3) % 3 = 0 then a ((n + 1) / 3) / 3 else a n + 1 := by
  rw [a]

theorem A1 (m : ℕ) : a (3 * m + 1) = a (3 * m) + 1 := by
  rw [a_succ, if_neg (by omega)]

theorem A2 (m : ℕ) : a (3 * m + 2) = a (3 * m) + 2 := by
  rw [a_succ, if_neg (by omega), A1]

theorem A3 (m : ℕ) (h : a m % 3 = 0) : a (3 * m) = a m / 3 := by
  rcases m with _ | k
  · simp [a_zero]
  · have := a_succ (3 * k + 2)
    rw [show 3 * k + 2 + 1 = 3 * (k + 1) by ring, show 3 * (k + 1) / 3 = k + 1 by omega,
      if_pos ⟨by omega, h⟩] at this
    exact this

theorem A4 (m : ℕ) (h : a (m + 1) % 3 ≠ 0) : a (3 * (m + 1)) = a (3 * m) + 3 := by
  have := a_succ (3 * m + 2)
  rw [show 3 * m + 2 + 1 = 3 * (m + 1) by ring, show 3 * (m + 1) / 3 = m + 1 by omega,
    if_neg (fun hc => h hc.2), A2] at this
  rw [this]

def T : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 2, 3, 4, 5, 6, 7]

theorem a_tab : ∀ n, n ≤ 23 → a n = T.getD n 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | m
    · simp [a_zero, T]
    · rw [a_succ, ih ((m + 1) / 3) (by omega) (by omega), ih m (by omega) (by omega)]
      have hm : m ≤ 22 := by omega
      interval_cases m <;> decide

/-- `c` value `a (3 (q - i))` read off a window `w` (`w[j] = a (q - j)`). -/
def cAt (w : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, i => if w.getD i 0 % 3 = 0 then w.getD i 0 / 3 else cAt w k (i + 1) + 3

def okAt (w : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, i => decide (i < w.length) && (w.getD i 0 % 3 == 0 || okAt w k (i + 1))

theorem cAt_spec (w : List ℕ) (q : ℕ) (hq : w.length ≤ q + 1)
    (hw : ∀ j < w.length, a (q - j) = w.getD j 0) :
    ∀ k i, okAt w k i = true → a (3 * (q - i)) = cAt w k i := by
  intro k
  induction k with
  | zero => intro i h; simp [okAt] at h
  | succ k ih =>
    intro i h
    simp only [okAt, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hi, h⟩ := h
    have hwi := hw i hi
    simp only [cAt]
    by_cases hm : w.getD i 0 % 3 = 0
    · rw [if_pos hm, A3 _ (by rw [hwi]; exact hm), hwi]
    · rw [if_neg hm]
      have hk : okAt w k (i + 1) = true := by
        rcases h with h | h
        · exact absurd h hm
        · exact h
      have hiq : i < q := by
        by_contra hc
        have : q - i = 0 := by omega
        rw [this, a_zero] at hwi
        rw [← hwi] at hm
        exact hm rfl
      rw [show q - i = (q - (i + 1)) + 1 by omega, A4 _ (by rw [show q - (i+1) + 1 = q - i by omega, hwi]; exact hm),
        ih (i + 1) hk]

def ii (r j : ℕ) : ℕ := if j ≤ r then 0 else (j - r + 2) / 3
def ss (r j : ℕ) : ℕ := 3 * ii r j + r - j

def F (w : List ℕ) (r : ℕ) : List ℕ :=
  (List.range 8).map fun j => cAt w 8 (ii r j) + ss r j

def S : List (List ℕ) := [[1, 8, 7, 6, 5, 4, 3, 2],
  [1, 8, 7, 6, 5, 4, 3, 10],
  [1, 16, 15, 14, 13, 12, 11, 10],
  [2, 1, 8, 7, 6, 5, 4, 3],
  [2, 1, 16, 15, 14, 13, 12, 11],
  [2, 9, 8, 7, 6, 5, 4, 3],
  [2, 9, 8, 7, 6, 5, 4, 11],
  [2, 17, 16, 15, 14, 13, 12, 11],
  [3, 2, 1, 8, 7, 6, 5, 4],
  [3, 2, 1, 16, 15, 14, 13, 12],
  [3, 2, 9, 8, 7, 6, 5, 4],
  [3, 2, 17, 16, 15, 14, 13, 12],
  [3, 10, 9, 8, 7, 6, 5, 4],
  [4, 3, 2, 1, 8, 7, 6, 5],
  [4, 3, 2, 1, 16, 15, 14, 13],
  [4, 3, 2, 9, 8, 7, 6, 5],
  [4, 3, 2, 17, 16, 15, 14, 13],
  [4, 3, 10, 9, 8, 7, 6, 5],
  [4, 11, 10, 9, 8, 7, 6, 5],
  [5, 4, 3, 2, 1, 8, 7, 6],
  [5, 4, 3, 2, 1, 16, 15, 14],
  [5, 4, 3, 2, 9, 8, 7, 6],
  [5, 4, 3, 2, 17, 16, 15, 14],
  [5, 4, 3, 10, 9, 8, 7, 6],
  [5, 4, 11, 10, 9, 8, 7, 6],
  [5, 12, 11, 10, 9, 8, 7, 6],
  [6, 5, 4, 3, 2, 1, 8, 7],
  [6, 5, 4, 3, 2, 1, 16, 15],
  [6, 5, 4, 3, 2, 9, 8, 7],
  [6, 5, 4, 3, 2, 17, 16, 15],
  [6, 5, 4, 3, 10, 9, 8, 7],
  [6, 5, 4, 11, 10, 9, 8, 7],
  [6, 5, 12, 11, 10, 9, 8, 7],
  [7, 6, 5, 4, 3, 2, 1, 0],
  [7, 6, 5, 4, 3, 2, 1, 8],
  [7, 6, 5, 4, 3, 2, 1, 16],
  [7, 6, 5, 4, 3, 2, 9, 8],
  [7, 6, 5, 4, 3, 2, 17, 16],
  [7, 6, 5, 4, 3, 10, 9, 8],
  [7, 6, 5, 4, 11, 10, 9, 8],
  [7, 6, 5, 12, 11, 10, 9, 8],
  [8, 7, 6, 5, 4, 3, 2, 1],
  [8, 7, 6, 5, 4, 3, 2, 9],
  [8, 7, 6, 5, 4, 3, 2, 17],
  [8, 7, 6, 5, 4, 3, 10, 9],
  [8, 7, 6, 5, 4, 11, 10, 9],
  [8, 7, 6, 5, 12, 11, 10, 9],
  [9, 8, 7, 6, 5, 4, 3, 2],
  [9, 8, 7, 6, 5, 4, 3, 10],
  [9, 8, 7, 6, 5, 4, 11, 10],
  [9, 8, 7, 6, 5, 12, 11, 10],
  [10, 9, 8, 7, 6, 5, 4, 3],
  [10, 9, 8, 7, 6, 5, 4, 11],
  [10, 9, 8, 7, 6, 5, 12, 11],
  [11, 10, 9, 8, 7, 6, 5, 4],
  [11, 10, 9, 8, 7, 6, 5, 12],
  [12, 11, 10, 9, 8, 7, 6, 5],
  [13, 12, 11, 10, 9, 8, 7, 6],
  [14, 13, 12, 11, 10, 9, 8, 7],
  [15, 14, 13, 12, 11, 10, 9, 8],
  [16, 15, 14, 13, 12, 11, 10, 9],
  [17, 16, 15, 14, 13, 12, 11, 10]]

def closed : Bool :=
  S.all fun w => w.length == 8 && decide (w.getD 0 0 ≤ 17) &&
    (List.range 3).all fun r => ((List.range 8).all fun j => okAt w 8 (ii r j)) && S.contains (F w r)

theorem closed_true : closed = true := by decide +kernel

def Good (q : ℕ) : Prop := ∃ w ∈ S, ∀ j < 8, a (q - j) = w.getD j 0

theorem arith (q r j : ℕ) (hq : 7 ≤ q) (hr : r < 3) (hj : j < 8) :
    3 * q + r - j = 3 * (q - ii r j) + ss r j ∧ ss r j < 3 ∧ ii r j ≤ 3 := by
  interval_cases r <;> interval_cases j <;> simp [ii, ss] <;> omega

theorem step (q r : ℕ) (hq : 7 ≤ q) (hr : r < 3) (hg : Good q) : Good (3 * q + r) := by
  obtain ⟨w, hwS, hw⟩ := hg
  have hc := closed_true
  simp only [closed, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.mem_range, List.contains_iff_mem] at hc
  obtain ⟨⟨hlen, _⟩, hr3⟩ := hc w hwS
  obtain ⟨hok, hmem⟩ := hr3 r hr
  refine ⟨F w r, hmem, fun j hj => ?_⟩
  obtain ⟨he, hs, _⟩ := arith q r j hq hr hj
  have hcs := cAt_spec w q (by omega) (by rw [hlen]; exact hw) 8 (ii r j) (hok j hj)
  rw [he]
  simp only [F, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some]
  interval_cases h : ss r j
  · simp [hcs]
  · rw [A1, hcs]
  · rw [A2, hcs]

theorem good_base (q : ℕ) (h1 : 7 ≤ q) (h2 : q ≤ 23) : Good q := by
  refine ⟨(List.range 8).map (fun j => T.getD (q - j) 0), ?_, fun j hj => ?_⟩
  · interval_cases q <;> decide +kernel
  · rw [a_tab _ (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_range hj]

theorem good : ∀ n, 7 ≤ n → Good n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n ≤ 23
    · exact good_base n hn h
    · have := step (n / 3) (n % 3) (by omega) (Nat.mod_lt _ (by decide))
        (ih (n / 3) (by omega) (by omega))
      rwa [show 3 * (n / 3) + n % 3 = n by omega] at this

theorem bound (n : ℕ) : a n ≤ 17 := by
  by_cases h : n < 7
  · rw [a_tab n (by omega)]; interval_cases n <;> decide
  · obtain ⟨w, hwS, hw⟩ := good n (by omega)
    have hc := closed_true
    simp only [closed, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    have h0 := hw 0 (by decide)
    rw [Nat.sub_zero] at h0
    rw [h0]
    exact (hc w hwS).1.2

end A025482Bound

theorem OMA.solution : OMA.R_oeis_a025482_R1.H2 := A025482Bound.bound
