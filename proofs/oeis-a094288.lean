import OMAStatements.S_oeis_a094288

-- Credit: @vavo. Retains @agchua's walk decomposition and uses powers of
-- the seven-state transfer matrix to obtain both the recurrence and its initial terms.

/-- Sequences s(0..n) with values in lo..hi, s(0) = x, s(n) = y and R between consecutive
values. -/
def wS094288 (lo hi x : ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] (n y : ℕ) :
    Finset (Fin (n + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc lo hi).filter
    (fun s => s 0 = x ∧ s (Fin.last n) = y ∧ ∀ i : Fin n, R (s i.castSucc) (s i.succ))

theorem wmem094288 (lo hi x : ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] (n y : ℕ)
    (s : Fin (n + 1) → ℕ) :
    s ∈ wS094288 lo hi x R n y ↔ (∀ i, lo ≤ s i ∧ s i ≤ hi) ∧ s 0 = x ∧ s (Fin.last n) = y ∧
      ∀ i : Fin n, R (s i.castSucc) (s i.succ) := by
  unfold wS094288
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc]

/-- Removing the last value: a bijection onto the sequences one shorter. -/
theorem wfib094288 (lo hi x : ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] (n y z : ℕ)
    (hy1 : lo ≤ y) (hy2 : y ≤ hi) (hz : R z y) :
    ((wS094288 lo hi x R (n + 1) y).filter (fun s => s (Fin.last n).castSucc = z)).card =
      (wS094288 lo hi x R n z).card := by
  have e1 : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
  apply Finset.card_nbij' (fun s : Fin (n + 1 + 1) → ℕ => (Fin.init s : Fin (n + 1) → ℕ))
    (fun t : Fin (n + 1) → ℕ => (Fin.snoc t y : Fin (n + 1 + 1) → ℕ))
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_filter, wmem094288] at hs
    obtain ⟨⟨hr, h0, -, hst⟩, hz2⟩ := hs
    rw [Finset.mem_coe, wmem094288]
    refine ⟨fun i => hr i.castSucc, h0, hz2, fun i => ?_⟩
    exact hst i.castSucc
  · intro t ht
    rw [Finset.mem_coe, wmem094288] at ht
    obtain ⟨hr, h0, hl, hst⟩ := ht
    rw [Finset.mem_coe]
    simp only [Finset.mem_filter]
    rw [wmem094288]
    refine ⟨⟨fun i => ?_, ?_, ?_, fun i => ?_⟩, ?_⟩
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨i2, rfl⟩ | rfl
      · rw [Fin.snoc_castSucc]
        exact hr i2
      · rw [Fin.snoc_last]
        exact ⟨hy1, hy2⟩
    · show (Fin.snoc t y : Fin (n + 1 + 1) → ℕ) (Fin.castSucc 0) = x
      rw [Fin.snoc_castSucc]
      exact h0
    · rw [Fin.snoc_last]
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨i2, rfl⟩ | rfl
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hst i2
      · rw [e1, Fin.snoc_last, Fin.snoc_castSucc, hl]
        exact hz
    · rw [Fin.snoc_castSucc]
      exact hl
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_filter, wmem094288] at hs
    obtain ⟨⟨-, -, hl, -⟩, -⟩ := hs
    show (Fin.snoc (Fin.init s) y : Fin (n + 1 + 1) → ℕ) = s
    rw [← hl]
    exact Fin.snoc_init_self s
  · intro t _
    show Fin.init (Fin.snoc t y : Fin (n + 1 + 1) → ℕ) = t
    rw [Fin.init_snoc]

/-- The transfer-matrix recursion. -/
theorem wcard094288 (lo hi x : ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] (n y : ℕ)
    (hy1 : lo ≤ y) (hy2 : y ≤ hi) :
    (wS094288 lo hi x R (n + 1) y).card =
      ∑ z ∈ (Finset.Icc lo hi).filter (fun z => R z y), (wS094288 lo hi x R n z).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun s : Fin (n + 1 + 1) → ℕ => s (Fin.last n).castSucc)
    (t := (Finset.Icc lo hi).filter (fun z => R z y))]
  · apply Finset.sum_congr rfl
    intro z hz
    rw [Finset.mem_filter] at hz
    exact wfib094288 lo hi x R n y z hy1 hy2 hz.2
  · intro s hs
    rw [Finset.mem_coe, wmem094288] at hs
    obtain ⟨hr, -, hl, hst⟩ := hs
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    have h := hst (Fin.last n)
    have e1 : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
    rw [e1, hl] at h
    exact ⟨hr _, h⟩

/-- Sequences of length one. -/
theorem wbase094288 (lo hi x : ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] (y : ℕ) :
    (wS094288 lo hi x R 0 y).card = if y = x ∧ lo ≤ x ∧ x ≤ hi then 1 else 0 := by
  split_ifs with h
  · obtain ⟨hyx, h1, h2⟩ := h
    rw [Finset.card_eq_one]
    refine ⟨fun _ => y, ?_⟩
    ext s
    rw [wmem094288, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h0, -, -⟩
      funext i
      have hi0 : i = 0 := Fin.fin_one_eq_zero i
      rw [hi0]
      exact h0.trans hyx.symm
    · rintro rfl
      refine ⟨fun _ => ?_, hyx, rfl, fun i => i.elim0⟩
      show lo ≤ y ∧ y ≤ hi
      omega
  · rw [Finset.card_eq_zero]
    apply Finset.subset_empty.1
    intro s hs
    exfalso
    obtain ⟨hr, h0, hl, -⟩ := (wmem094288 lo hi x R 0 y s).1 hs
    have e : Fin.last 0 = 0 := Fin.last_zero
    rw [e] at hl
    have hr0 := hr 0
    apply h
    omega

/-- The step relation of A094288. -/
abbrev wR094288 (u v : ℕ) : Prop := v ≤ u + 1 ∧ u ≤ v + 1

theorem wf1094288 : (Finset.Icc 1 7).filter (fun z => wR094288 z 1) = {1, 2} := by
  ext z
  rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem wf2094288 : (Finset.Icc 1 7).filter (fun z => wR094288 z 2) = {1, 2, 3} := by
  ext z
  rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem wf3094288 : (Finset.Icc 1 7).filter (fun z => wR094288 z 3) = {2, 3, 4} := by
  ext z
  rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem wf4094288 : (Finset.Icc 1 7).filter (fun z => wR094288 z 4) = {3, 4, 5} := by
  ext z
  rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem wf5094288 : (Finset.Icc 1 7).filter (fun z => wR094288 z 5) = {4, 5, 6} := by
  ext z
  rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem wf6094288 : (Finset.Icc 1 7).filter (fun z => wR094288 z 6) = {5, 6, 7} := by
  ext z
  rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem wf7094288 : (Finset.Icc 1 7).filter (fun z => wR094288 z 7) = {6, 7} := by
  ext z
  rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem wr094288 (m : ℕ) :
    (wS094288 1 7 1 wR094288 (m + 1) 1).card =
      (wS094288 1 7 1 wR094288 m 1).card + (wS094288 1 7 1 wR094288 m 2).card ∧
    (wS094288 1 7 1 wR094288 (m + 1) 2).card =
      (wS094288 1 7 1 wR094288 m 1).card +
        ((wS094288 1 7 1 wR094288 m 2).card + (wS094288 1 7 1 wR094288 m 3).card) ∧
    (wS094288 1 7 1 wR094288 (m + 1) 3).card =
      (wS094288 1 7 1 wR094288 m 2).card +
        ((wS094288 1 7 1 wR094288 m 3).card + (wS094288 1 7 1 wR094288 m 4).card) ∧
    (wS094288 1 7 1 wR094288 (m + 1) 4).card =
      (wS094288 1 7 1 wR094288 m 3).card +
        ((wS094288 1 7 1 wR094288 m 4).card + (wS094288 1 7 1 wR094288 m 5).card) ∧
    (wS094288 1 7 1 wR094288 (m + 1) 5).card =
      (wS094288 1 7 1 wR094288 m 4).card +
        ((wS094288 1 7 1 wR094288 m 5).card + (wS094288 1 7 1 wR094288 m 6).card) ∧
    (wS094288 1 7 1 wR094288 (m + 1) 6).card =
      (wS094288 1 7 1 wR094288 m 5).card +
        ((wS094288 1 7 1 wR094288 m 6).card + (wS094288 1 7 1 wR094288 m 7).card) ∧
    (wS094288 1 7 1 wR094288 (m + 1) 7).card =
      (wS094288 1 7 1 wR094288 m 6).card + (wS094288 1 7 1 wR094288 m 7).card := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wcard094288 1 7 1 wR094288 m 1 (by norm_num) (by norm_num), wf1094288,
      Finset.sum_pair (show (1 : ℕ) ≠ 2 by decide)]
  · rw [wcard094288 1 7 1 wR094288 m 2 (by norm_num) (by norm_num), wf2094288,
      Finset.sum_insert (show (1 : ℕ) ∉ ({2, 3} : Finset ℕ) by simp),
      Finset.sum_pair (show (2 : ℕ) ≠ 3 by decide)]
  · rw [wcard094288 1 7 1 wR094288 m 3 (by norm_num) (by norm_num), wf3094288,
      Finset.sum_insert (show (2 : ℕ) ∉ ({3, 4} : Finset ℕ) by simp),
      Finset.sum_pair (show (3 : ℕ) ≠ 4 by decide)]
  · rw [wcard094288 1 7 1 wR094288 m 4 (by norm_num) (by norm_num), wf4094288,
      Finset.sum_insert (show (3 : ℕ) ∉ ({4, 5} : Finset ℕ) by simp),
      Finset.sum_pair (show (4 : ℕ) ≠ 5 by decide)]
  · rw [wcard094288 1 7 1 wR094288 m 5 (by norm_num) (by norm_num), wf5094288,
      Finset.sum_insert (show (4 : ℕ) ∉ ({5, 6} : Finset ℕ) by simp),
      Finset.sum_pair (show (5 : ℕ) ≠ 6 by decide)]
  · rw [wcard094288 1 7 1 wR094288 m 6 (by norm_num) (by norm_num), wf6094288,
      Finset.sum_insert (show (5 : ℕ) ∉ ({6, 7} : Finset ℕ) by simp),
      Finset.sum_pair (show (6 : ℕ) ≠ 7 by decide)]
  · rw [wcard094288 1 7 1 wR094288 m 7 (by norm_num) (by norm_num), wf7094288,
      Finset.sum_pair (show (6 : ℕ) ≠ 7 by decide)]

namespace A094288Transfer

def step : Matrix (Fin 7) (Fin 7) ℤ :=
  fun i j => if i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 then 1 else 0

theorem recurrence_row (j : Fin 7) :
    (step ^ 7) 0 j =
      7 * (step ^ 6) 0 j - 15 * (step ^ 5) 0 j + 5 * (step ^ 4) 0 j +
        15 * (step ^ 3) 0 j - 9 * (step ^ 2) 0 j - 3 * step 0 j +
        (1 : Matrix (Fin 7) (Fin 7) ℤ) 0 j := by
  revert j
  decide +kernel

def counts (n : ℕ) (i : Fin 7) : ℤ :=
  (wS094288 1 7 1 wR094288 n (i.val + 1)).card

theorem advance (n : ℕ) : counts (n + 1) = step.mulVec (counts n) := by
  funext i
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := wr094288 n
  fin_cases i <;> norm_num [counts, step, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> omega

theorem column (n : ℕ) : counts n = fun i => (step ^ n) i 0 := by
  induction n with
  | zero =>
    funext i
    simp only [counts, wbase094288, pow_zero, Matrix.one_apply]
    fin_cases i <;> decide
  | succ n ih =>
    rw [advance, ih]
    funext i
    rw [pow_succ', Matrix.mul_apply]
    rfl

theorem entry (n : ℕ) : (OMA.S_oeis_a094288.a n : ℤ) = (step ^ n) 0 0 :=
  congrFun (column n) 0

theorem initial :
    (step ^ 1) 0 0 = 1 ∧ (step ^ 2) 0 0 = 2 ∧ (step ^ 3) 0 0 = 4 ∧
      (step ^ 4) 0 0 = 9 ∧ (step ^ 5) 0 0 = 21 ∧ (step ^ 6) 0 0 = 51 ∧ (step ^ 7) 0 0 = 127 := by
  decide +kernel

end A094288Transfer

open OMA.S_oeis_a094288 A094288Transfer in
theorem OMA.solution : type_of% @OMA.S_oeis_a094288.main := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := initial
  rw [← entry 1] at v1
  rw [← entry 2] at v2
  rw [← entry 3] at v3
  rw [← entry 4] at v4
  rw [← entry 5] at v5
  rw [← entry 6] at v6
  rw [← entry 7] at v7
  have hrec : ∀ n : ℕ, 7 ≤ n → (a n : ℤ) = 7 * a (n - 1) - 15 * a (n - 2) +
      5 * a (n - 3) + 15 * a (n - 4) - 9 * a (n - 5) - 3 * a (n - 6) + a (n - 7) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    simp only [Nat.reduceSubDiff, Nat.add_sub_cancel, entry]
    have split (r : ℕ) : (step ^ (m + r)) 0 0 = ∑ i, (step ^ r) 0 i * (step ^ m) i 0 := by
      rw [Nat.add_comm, pow_add, Matrix.mul_apply]
    have split_zero := split 0
    rw [Nat.add_zero] at split_zero
    rw [split 7, split 6, split 5, split 4, split 3, split 2, split 1, split_zero]
    simp only [recurrence_row, pow_zero, pow_one, sub_mul, add_mul, mul_assoc,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ⟨hrec, ?_⟩
  have q1 : (a 1 : ℚ) = 1 := by exact_mod_cast v1
  have q2 : (a 2 : ℚ) = 2 := by exact_mod_cast v2
  have q3 : (a 3 : ℚ) = 4 := by exact_mod_cast v3
  have q4 : (a 4 : ℚ) = 9 := by exact_mod_cast v4
  have q5 : (a 5 : ℚ) = 21 := by exact_mod_cast v5
  have q6 : (a 6 : ℚ) = 51 := by exact_mod_cast v6
  have q7 : (a 7 : ℚ) = 127 := by exact_mod_cast v7
  obtain ⟨A, hA⟩ : ∃ A : PowerSeries ℚ,
      A = PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) := ⟨_, rfl⟩
  rw [← hA]
  have cA : ∀ m, PowerSeries.coeff m A = if m = 0 then (0 : ℚ) else (a m : ℚ) := by
    intro m
    rw [hA, PowerSeries.coeff_mk]
  have h2 : (PowerSeries.C (2 : ℚ) : PowerSeries ℚ) = 2 := map_ofNat _ 2
  have h3 : (PowerSeries.C (3 : ℚ) : PowerSeries ℚ) = 3 := map_ofNat _ 3
  have h5 : (PowerSeries.C (5 : ℚ) : PowerSeries ℚ) = 5 := map_ofNat _ 5
  have h6 : (PowerSeries.C (6 : ℚ) : PowerSeries ℚ) = 6 := map_ofNat _ 6
  have h7 : (PowerSeries.C (7 : ℚ) : PowerSeries ℚ) = 7 := map_ofNat _ 7
  have h9 : (PowerSeries.C (9 : ℚ) : PowerSeries ℚ) = 9 := map_ofNat _ 9
  have h15 : (PowerSeries.C (15 : ℚ) : PowerSeries ℚ) = 15 := map_ofNat _ 15
  have e : A * ((PowerSeries.X - 1) * (PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1) *
      (PowerSeries.X ^ 4 - 4 * PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 2 + 4 * PowerSeries.X - 1)) =
      PowerSeries.C (7 : ℚ) * (A * PowerSeries.X ^ 1) + PowerSeries.C (15 : ℚ) * (A * PowerSeries.X ^ 4) +
        PowerSeries.C (5 : ℚ) * (A * PowerSeries.X ^ 3) + A * PowerSeries.X ^ 7 - A -
        PowerSeries.C (15 : ℚ) * (A * PowerSeries.X ^ 2) - PowerSeries.C (9 : ℚ) * (A * PowerSeries.X ^ 5) -
        PowerSeries.C (3 : ℚ) * (A * PowerSeries.X ^ 6) := by
    rw [h7, h15, h5, h9, h3]
    ring
  have e2 : (-PowerSeries.X * (1 - 5 * PowerSeries.X + 5 * PowerSeries.X ^ 2 + 6 * PowerSeries.X ^ 3 -
      7 * PowerSeries.X ^ 4 - 2 * PowerSeries.X ^ 5 + PowerSeries.X ^ 6) : PowerSeries ℚ) =
      -PowerSeries.X ^ 1 + PowerSeries.C (5 : ℚ) * PowerSeries.X ^ 2 - PowerSeries.C (5 : ℚ) * PowerSeries.X ^ 3 -
        PowerSeries.C (6 : ℚ) * PowerSeries.X ^ 4 + PowerSeries.C (7 : ℚ) * PowerSeries.X ^ 5 +
        PowerSeries.C (2 : ℚ) * PowerSeries.X ^ 6 - PowerSeries.X ^ 7 := by
    rw [h5, h6, h7, h2]
    ring
  refine e.trans (Eq.trans ?_ e2.symm)
  ext m
  simp only [map_add, map_sub, map_neg, PowerSeries.coeff_C_mul]
  rcases Nat.lt_or_ge m 8 with hm | hm
  · interval_cases m <;> simp only [PowerSeries.coeff_mul_X_pow', cA, PowerSeries.coeff_X_pow] <;>
      norm_num [q1, q2, q3, q4, q5, q6, q7]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
    have t0 : PowerSeries.coeff (k + 8) A = (a (k + 8) : ℚ) := by
      rw [cA, if_neg (show ¬(k + 8 = 0) by omega)]
    have t1 : PowerSeries.coeff (k + 8) (A * PowerSeries.X ^ 1) = (a (k + 7) : ℚ) := by
      rw [show k + 8 = k + 7 + 1 by omega, PowerSeries.coeff_mul_X_pow, cA,
        if_neg (show ¬(k + 7 = 0) by omega)]
    have t2 : PowerSeries.coeff (k + 8) (A * PowerSeries.X ^ 2) = (a (k + 6) : ℚ) := by
      rw [show k + 8 = k + 6 + 2 by omega, PowerSeries.coeff_mul_X_pow, cA,
        if_neg (show ¬(k + 6 = 0) by omega)]
    have t3 : PowerSeries.coeff (k + 8) (A * PowerSeries.X ^ 3) = (a (k + 5) : ℚ) := by
      rw [show k + 8 = k + 5 + 3 by omega, PowerSeries.coeff_mul_X_pow, cA,
        if_neg (show ¬(k + 5 = 0) by omega)]
    have t4 : PowerSeries.coeff (k + 8) (A * PowerSeries.X ^ 4) = (a (k + 4) : ℚ) := by
      rw [show k + 8 = k + 4 + 4 by omega, PowerSeries.coeff_mul_X_pow, cA,
        if_neg (show ¬(k + 4 = 0) by omega)]
    have t5 : PowerSeries.coeff (k + 8) (A * PowerSeries.X ^ 5) = (a (k + 3) : ℚ) := by
      rw [show k + 8 = k + 3 + 5 by omega, PowerSeries.coeff_mul_X_pow, cA,
        if_neg (show ¬(k + 3 = 0) by omega)]
    have t6 : PowerSeries.coeff (k + 8) (A * PowerSeries.X ^ 6) = (a (k + 2) : ℚ) := by
      rw [show k + 8 = k + 2 + 6 by omega, PowerSeries.coeff_mul_X_pow, cA,
        if_neg (show ¬(k + 2 = 0) by omega)]
    have t7 : PowerSeries.coeff (k + 8) (A * PowerSeries.X ^ 7) = (a (k + 1) : ℚ) := by
      rw [show k + 8 = k + 1 + 7 by omega, PowerSeries.coeff_mul_X_pow, cA,
        if_neg (show ¬(k + 1 = 0) by omega)]
    have u1 : PowerSeries.coeff (k + 8) (PowerSeries.X ^ 1 : PowerSeries ℚ) = 0 := by
      rw [PowerSeries.coeff_X_pow, if_neg (show ¬(k + 8 = 1) by omega)]
    have u2 : PowerSeries.coeff (k + 8) (PowerSeries.X ^ 2 : PowerSeries ℚ) = 0 := by
      rw [PowerSeries.coeff_X_pow, if_neg (show ¬(k + 8 = 2) by omega)]
    have u3 : PowerSeries.coeff (k + 8) (PowerSeries.X ^ 3 : PowerSeries ℚ) = 0 := by
      rw [PowerSeries.coeff_X_pow, if_neg (show ¬(k + 8 = 3) by omega)]
    have u4 : PowerSeries.coeff (k + 8) (PowerSeries.X ^ 4 : PowerSeries ℚ) = 0 := by
      rw [PowerSeries.coeff_X_pow, if_neg (show ¬(k + 8 = 4) by omega)]
    have u5 : PowerSeries.coeff (k + 8) (PowerSeries.X ^ 5 : PowerSeries ℚ) = 0 := by
      rw [PowerSeries.coeff_X_pow, if_neg (show ¬(k + 8 = 5) by omega)]
    have u6 : PowerSeries.coeff (k + 8) (PowerSeries.X ^ 6 : PowerSeries ℚ) = 0 := by
      rw [PowerSeries.coeff_X_pow, if_neg (show ¬(k + 8 = 6) by omega)]
    have u7 : PowerSeries.coeff (k + 8) (PowerSeries.X ^ 7 : PowerSeries ℚ) = 0 := by
      rw [PowerSeries.coeff_X_pow, if_neg (show ¬(k + 8 = 7) by omega)]
    rw [t0, t1, t2, t3, t4, t5, t6, t7, u1, u2, u3, u4, u5, u6, u7]
    have h := hrec (k + 8) (by omega)
    rw [show k + 8 - 1 = k + 7 by omega,
      show k + 8 - 2 = k + 6 by omega,
      show k + 8 - 3 = k + 5 by omega,
      show k + 8 - 4 = k + 4 by omega,
      show k + 8 - 5 = k + 3 by omega,
      show k + 8 - 6 = k + 2 by omega,
      show k + 8 - 7 = k + 1 by omega] at h
    have hq := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at hq
    linear_combination (-1 : ℚ) * hq
