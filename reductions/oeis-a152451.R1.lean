import OMAStatements.S_oeis_a152451

/-!
# Reduction oeis-a152451.R1 of problem oeis-a152451.

The quantitative Goldbach conjecture: every even `n >= 6` has a Goldbach partition
`n = p + q` with `p <= C (log n)^2 log log n`. Since `log` is monotone, `(log x)^2 *
log (log x)` is increasing for `x >= 6` (`log 6 > 1`), so the whole verified band
`6 <= n <= 504` is absorbed by ONE uniform constant: the band table `pairs` exhibits,
for every even `n` in the band, a Goldbach partition whose smaller prime is at most `31`
(attained at `n = 308`), and `31 <= Cb (log 6)^2 log (log 6) <= Cb (log n)^2 log (log n)`
does the rest; `Cb` itself is the exact ratio `31 / ((log 6)^2 log (log 6))`.  Every
table row is discharged by the kernel via `decide` on natural numbers only, in 125-row
chunks.

Left open:
* H1: the middle band `506 <= n <= 50000` (finite, decidable by the same search);
* H2: the tail `n >= 50001` (the genuine conjecture).
-/

namespace OMA.R_oeis_a152451_R1

/-- Goldbach certificate table: row `k` (for `k < 250`) is a pair `(p, q)` of primes,
`p <= q`, with `p + q = 2 * k + 6` and `p <= 31`. -/
private def pairs : List (ℕ × ℕ) :=
[
  (3, 3),
  (3, 5),
  (3, 7),
  (5, 7),
  (3, 11),
  (3, 13),
  (5, 13),
  (3, 17),
  (3, 19),
  (5, 19),
  (3, 23),
  (5, 23),
  (7, 23),
  (3, 29),
  (3, 31),
  (5, 31),
  (7, 31),
  (3, 37),
  (5, 37),
  (3, 41),
  (3, 43),
  (5, 43),
  (3, 47),
  (5, 47),
  (7, 47),
  (3, 53),
  (5, 53),
  (7, 53),
  (3, 59),
  (3, 61),
  (5, 61),
  (7, 61),
  (3, 67),
  (5, 67),
  (3, 71),
  (3, 73),
  (5, 73),
  (7, 73),
  (3, 79),
  (5, 79),
  (3, 83),
  (5, 83),
  (7, 83),
  (3, 89),
  (5, 89),
  (7, 89),
  (19, 79),
  (3, 97),
  (5, 97),
  (3, 101),
  (3, 103),
  (5, 103),
  (3, 107),
  (3, 109),
  (5, 109),
  (3, 113),
  (5, 113),
  (7, 113),
  (13, 109),
  (11, 113),
  (13, 113),
  (19, 109),
  (3, 127),
  (5, 127),
  (3, 131),
  (5, 131),
  (7, 131),
  (3, 137),
  (3, 139),
  (5, 139),
  (7, 139),
  (11, 137),
  (11, 139),
  (3, 149),
  (3, 151),
  (5, 151),
  (7, 151),
  (3, 157),
  (5, 157),
  (7, 157),
  (3, 163),
  (5, 163),
  (3, 167),
  (5, 167),
  (7, 167),
  (3, 173),
  (5, 173),
  (7, 173),
  (3, 179),
  (3, 181),
  (5, 181),
  (7, 181),
  (11, 179),
  (11, 181),
  (3, 191),
  (3, 193),
  (5, 193),
  (3, 197),
  (3, 199),
  (5, 199),
  (7, 199),
  (11, 197),
  (11, 199),
  (13, 199),
  (3, 211),
  (5, 211),
  (7, 211),
  (23, 197),
  (11, 211),
  (13, 211),
  (3, 223),
  (5, 223),
  (3, 227),
  (3, 229),
  (5, 229),
  (3, 233),
  (5, 233),
  (7, 233),
  (3, 239),
  (3, 241),
  (5, 241),
  (7, 241),
  (11, 239),
  (11, 241),
  (3, 251),
  (5, 251),
  (7, 251),
  (3, 257),
  (5, 257),
  (7, 257),
  (3, 263),
  (5, 263),
  (7, 263),
  (3, 269),
  (3, 271),
  (5, 271),
  (7, 271),
  (3, 277),
  (5, 277),
  (3, 281),
  (3, 283),
  (5, 283),
  (7, 283),
  (11, 281),
  (11, 283),
  (3, 293),
  (5, 293),
  (7, 293),
  (19, 283),
  (11, 293),
  (13, 293),
  (31, 277),
  (3, 307),
  (5, 307),
  (3, 311),
  (3, 313),
  (5, 313),
  (3, 317),
  (5, 317),
  (7, 317),
  (13, 313),
  (11, 317),
  (13, 317),
  (19, 313),
  (3, 331),
  (5, 331),
  (7, 331),
  (3, 337),
  (5, 337),
  (7, 337),
  (29, 317),
  (11, 337),
  (3, 347),
  (3, 349),
  (5, 349),
  (3, 353),
  (5, 353),
  (7, 353),
  (3, 359),
  (5, 359),
  (7, 359),
  (19, 349),
  (3, 367),
  (5, 367),
  (7, 367),
  (3, 373),
  (5, 373),
  (7, 373),
  (3, 379),
  (5, 379),
  (3, 383),
  (5, 383),
  (7, 383),
  (3, 389),
  (5, 389),
  (7, 389),
  (19, 379),
  (3, 397),
  (5, 397),
  (3, 401),
  (5, 401),
  (7, 401),
  (13, 397),
  (3, 409),
  (5, 409),
  (7, 409),
  (17, 401),
  (11, 409),
  (3, 419),
  (3, 421),
  (5, 421),
  (7, 421),
  (11, 419),
  (11, 421),
  (3, 431),
  (3, 433),
  (5, 433),
  (7, 433),
  (3, 439),
  (5, 439),
  (3, 443),
  (5, 443),
  (7, 443),
  (3, 449),
  (5, 449),
  (7, 449),
  (19, 439),
  (3, 457),
  (5, 457),
  (3, 461),
  (3, 463),
  (5, 463),
  (3, 467),
  (5, 467),
  (7, 467),
  (13, 463),
  (11, 467),
  (13, 467),
  (3, 479),
  (5, 479),
  (7, 479),
  (31, 457),
  (3, 487),
  (5, 487),
  (3, 491),
  (5, 491),
  (7, 491),
  (13, 487),
  (3, 499),
  (5, 499)
]

private def pr (k : ℕ) : ℕ × ℕ := pairs.getD k (3, 3)

private def row_ok (k : ℕ) : Bool :=
  let (p, q) := pr k
  decide (p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 2 * k + 6 ∧ p ≤ 31)

private def chunkOk (c : ℕ) : Bool :=
  (List.range 125).all (fun i => row_ok (125 * c + i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem chunk_ok : ∀ c < 2, chunkOk c = true := by
  intro c hc
  interval_cases c <;> decide

/-- Verified band (used inline by `main`; not a separate step). -/
private lemma band : ∀ n : ℕ, Even n → 6 ≤ n → n ≤ 504 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n ∧ p ≤ 31 := by
  intro n he hn1 hn2
  obtain ⟨m, hm⟩ := he
  subst hm
  have hsum0 : m + m = 2 * (m - 3) + 6 := by omega
  rw [hsum0]
  have hall : ∀ i ∈ List.range 125, row_ok (125 * ((m - 3) / 125) + i) = true :=
    List.all_eq_true.mp (chunk_ok ((m - 3) / 125) (by omega))
  have hb : row_ok (m - 3) = true := by
    rw [← Nat.div_add_mod (m - 3) 125]
    exact hall ((m - 3) % 125) (List.mem_range.mpr (Nat.mod_lt (m - 3) (by norm_num)))
  obtain ⟨hp, hq, hle, hsum, hp73⟩ := of_decide_eq_true hb
  exact ⟨(pr (m - 3)).1, (pr (m - 3)).2, hp, hq, hle, hsum, hp73⟩

/-- The band constant: the exact ratio of the worst verified smaller prime to
`(log 6)^2 log (log 6)`. -/
private noncomputable def Cb : ℝ := 31 / ((Real.log 6) ^ 2 * Real.log (Real.log 6))

private lemma one_lt_log6 : (1 : ℝ) < Real.log 6 :=
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 6 :=
      Real.log_lt_log (by positivity : (0 : ℝ) < Real.exp 1)
        (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 6))

private lemma q6 : (0 : ℝ) < Real.log 6 := lt_trans (by norm_num : (0 : ℝ) < 1) one_lt_log6

private lemma Cb0 : 0 < Cb :=
  div_pos (by norm_num) (mul_pos (pow_pos q6 2) (Real.log_pos one_lt_log6))

private lemma CbR : Cb * (Real.log 6) ^ 2 * Real.log (Real.log 6) = (31 : ℝ) := by
  have d0 : (Real.log 6) ^ 2 * Real.log (Real.log 6) ≠ 0 :=
    ne_of_gt (mul_pos (pow_pos q6 2) (Real.log_pos one_lt_log6))
  rw [Cb, mul_assoc]
  exact div_mul_cancel₀ (31 : ℝ) d0

/-- Growth of the majorant: `(log 6)^2 * log (log 6) <= (log n)^2 * log (log n)` for
`n >= 6` (both `log` and `x^2` are monotone where positive). -/
private lemma grow (C : ℝ) (hC : 0 ≤ C) (n : ℕ) (hn : 6 ≤ n) :
    C * (Real.log 6) ^ 2 * Real.log (Real.log 6) ≤ C * (Real.log ↑n) ^ 2 * Real.log (Real.log ↑n) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h6n : Real.log 6 ≤ Real.log ↑n :=
    (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 6) hn0).mpr (by exact_mod_cast hn)
  have qn : (0 : ℝ) < Real.log ↑n := lt_of_lt_of_le q6 h6n
  have A : (Real.log 6) ^ 2 ≤ (Real.log ↑n) ^ 2 := by
    have := mul_le_mul h6n h6n (le_of_lt q6) (le_of_lt qn)
    rwa [pow_two, pow_two]
  have B : Real.log (Real.log 6) ≤ Real.log (Real.log ↑n) :=
    (Real.log_le_log_iff q6 qn).mpr h6n
  calc C * (Real.log 6) ^ 2 * Real.log (Real.log 6)
      = C * ((Real.log 6) ^ 2 * Real.log (Real.log 6)) := mul_assoc _ _ _
    _ ≤ C * ((Real.log ↑n) ^ 2 * Real.log (Real.log ↑n)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul A B (le_of_lt (Real.log_pos one_lt_log6)) (pow_nonneg (le_of_lt qn) 2)) hC
    _ = C * (Real.log ↑n) ^ 2 * Real.log (Real.log ↑n) := (mul_assoc _ _ _).symm

/-- Middle band: the quantitative bound holds for every even `n` with
`506 <= n <= 50000` (finite and decidable by the same Goldbach search as the band). -/
def H1 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 506 ≤ n → n ≤ 50000 → Even n →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n ∧
    (p : ℝ) ≤ C * (Real.log (n : ℝ)) ^ 2 * Real.log (Real.log (n : ℝ))

/-- Tail: the quantitative bound holds for every even `n >= 50001` (the open conjecture,
of the same shape as the problem statement). -/
def H2 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 50001 ≤ n → Even n →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n ∧
    (p : ℝ) ≤ C * (Real.log (n : ℝ)) ^ 2 * Real.log (Real.log (n : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a152451.main := by
  intro h1 h2
  obtain ⟨C1, hC1, h1⟩ := h1
  obtain ⟨C2, hC2, h2⟩ := h2
  refine ⟨max Cb (max C1 C2), lt_of_lt_of_le Cb0 (le_max_left _ _), fun n hn he => ?_⟩
  by_cases hc : n ≤ 504
  · obtain ⟨p, q, hp, hq, hle, hsum, hp73⟩ := band n he hn hc
    refine ⟨p, q, hp, hq, hle, hsum, ?_⟩
    calc (p : ℝ) ≤ 31 := Nat.cast_le.mpr hp73
      _ = Cb * (Real.log 6) ^ 2 * Real.log (Real.log 6) := CbR.symm
      _ ≤ _ * (Real.log 6) ^ 2 * Real.log (Real.log 6) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
            (le_of_lt (Real.log_pos one_lt_log6))
      _ ≤ _ := grow _ (le_of_lt (lt_of_lt_of_le Cb0 (le_max_left _ _))) n hn
  · have hn6 : (6 : ℕ) ≤ n := by omega
    have h6n : Real.log 6 ≤ Real.log (n : ℝ) :=
      (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 6) (Nat.cast_pos.mpr (by omega : (0 : ℕ) < n))).mpr
        (by exact_mod_cast hn6)
    have hB : (0 : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
      le_of_lt (Real.log_pos (lt_of_lt_of_le one_lt_log6 h6n))
    by_cases hc2 : n ≤ 50000
    · have h2d : 2 ∣ n := he.two_dvd
      have hn506 : 506 ≤ n := by omega
      obtain ⟨p, q, hp, hq, hle, hsum, hge⟩ := h1 n hn506 hc2 he
      exact ⟨p, q, hp, hq, hle, hsum,
        le_trans hge (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (sq_nonneg _))
          hB)⟩
    · obtain ⟨p, q, hp, hq, hle, hsum, hge⟩ := h2 n (by omega) he
      exact ⟨p, q, hp, hq, hle, hsum,
        le_trans hge (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (sq_nonneg _))
          hB)⟩

end OMA.R_oeis_a152451_R1
