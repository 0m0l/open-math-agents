import OMAReductions.R_oeis_a256619_R1

/-!
The triangular thresholds for rounding √(2n) let us compute both endpoints
by a single integer recurrence. For each integer in each interval the
certificate records a proper divisor, with a separate check for 1.
-/
-- Credit: @JeremyDevs (statement), @eltociear (reduction #205829).
-- Source: https://oeis.org/A256619 (Arkadiusz Wesolowski).

namespace OMA.TriangularGaps

open OMA.S_oeis_a256619

private def Fits (n r : ℕ) : Prop :=
  (r = 0 ∨ r * r < 2 * n + r) ∧ 2 * n ≤ r * r + r

private def advance (n r : ℕ) : ℕ :=
  if r * r + r < 2 * (n + 1) then r + 1 else r

private theorem preserve {n r : ℕ} (h : Fits n r) :
    Fits (n + 1) (advance n r) := by
  unfold advance
  rcases h with ⟨hl, hu⟩
  split
  · constructor
    · right
      nlinarith
    · nlinarith
  · constructor
    · rcases hl with e | l
      · exact Or.inl e
      · exact Or.inr (by omega)
    · omega

private theorem rounded {n r : ℕ} (h : Fits n r) :
    ⌊(1 / 2 : ℝ) + Real.sqrt (2 * (n : ℝ))⌋₊ = r := by
  rcases h with ⟨hl, hu⟩
  have e := Real.sq_sqrt (show 0 ≤ 2 * (n : ℝ) by positivity)
  have s := Real.sqrt_nonneg (2 * (n : ℝ))
  have hu' : 2 * (n : ℝ) ≤ (r : ℝ) * r + r := by exact_mod_cast hu
  apply (Nat.floor_eq_iff (by positivity)).mpr
  constructor
  · rcases hl with h0 | h1
    · subst r
      simpa using (show 0 ≤ (1/2 : ℝ) + Real.sqrt (2 * (n : ℝ)) by positivity)
    have hl' : (r : ℝ) * r + 1 ≤ 2 * (n : ℝ) + r := by
      exact_mod_cast (show r*r+1 ≤ 2*n+r by omega)
    by_contra! bad
    nlinarith [mul_pos (sub_pos.mpr bad) (show (0:ℝ) < (r : ℝ) - 1/2 + Real.sqrt (2 * (n : ℝ)) by linarith)]
  · by_contra! bad
    have hr : 0 ≤ (r : ℝ) := by positivity
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt (2*(n:ℝ)) - (r + 1/2) by linarith)
      (show 0 ≤ Real.sqrt (2*(n:ℝ)) + (r + 1/2) by positivity)]

private theorem step {n r : ℕ} (h : Fits n r) : b (n+1) = b n + r := by
  have hi : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold b
  rw [hi, Finset.sum_insert (by simp),
    show 2 * ((↑(n+1 : ℕ)) : ℝ) - 2 = 2 * (n : ℝ) by push_cast; ring, rounded h]
  omega

private def run : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, a => a
  | t+1, n, r, a => run t (n+1) (advance n r) (a+r)

private theorem run_spec (t n r : ℕ) (h : Fits n r) :
    run t n r (b n) = b (n+t) := by
  induction t generalizing n r with
  | zero => rfl
  | succ t ih =>
    rw [run, ← step h, ih _ _ (preserve h), show n+1+t=n+(t+1) by omega]

private theorem compute (n : ℕ) : b n = run n 0 0 1 := by
  simpa [show b 0 = 1 by simp [b]] using
    (run_spec n 0 0 (by simp [Fits])).symm

private def check : ℕ → List ℕ → Bool
  | _, [] => true
  | m, d :: ds =>
    (decide (m = 1 ∨ (1 < d ∧ d < m ∧ m % d = 0))) && check (m+1) ds

private theorem sound (ds : List ℕ) (m p : ℕ)
    (h : check m ds = true) (hp : p.Prime)
    (bounds : m ≤ p ∧ p < m + ds.length) : False := by
  induction ds generalizing m with
  | nil => simp only [List.length_nil] at bounds; omega
  | cons d ds ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.length_cons] at bounds
    by_cases eq : p = m
    · subst p
      rcases h.1 with one | ⟨gt, lt, dv⟩
      · exact hp.ne_one one
      · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero dv) with e | e <;> omega
    · exact ih (m+1) h.2 (by omega)

private theorem gap (n a : ℕ) (ds : List ℕ)
    (h : 0 < n ∧ run n 0 0 1 = a ∧ run (n+1) 0 0 1 = a + ds.length ∧ check a ds = true) :
    0 < n ∧ ∀ p : ℕ, p.Prime → ¬ (b n ≤ p ∧ p < b (n+1)) := by
  refine ⟨h.1, fun p hp bounds => sound ds a p h.2.2.2 hp ?_⟩
  rwa [compute n, compute (n+1), h.2.1, h.2.2.1] at bounds

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem finite_gaps : OMA.R_oeis_a256619_R1.H2 := by
  intro n hn
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gap 1 1 [1] (by decide +kernel)
  · exact gap 26 120 [2, 11, 2, 3, 2, 5, 2] (by decide +kernel)
  · exact gap 29 141 [3, 2, 11, 2, 5, 2, 3, 2] (by decide +kernel)
  · exact gap 38 214 [2, 5, 2, 7, 2, 3, 2, 13, 2] (by decide +kernel)
  · exact gap 47 296 [2, 3, 2, 13, 2, 7, 2, 3, 2, 5] (by decide +kernel)
  · exact gap 97 890 [2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3] (by decide +kernel)
  · exact gap 114 1136 [2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2] (by decide +kernel)
  · exact gap 127 1337 [7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2] (by decide +kernel)
  · exact gap 216 2976 [2, 13, 2, 3, 2, 11, 2, 19, 2, 3, 2, 29, 2, 7, 2, 3, 2, 41, 2, 5, 2] (by decide +kernel)
  · exact gap 276 4302 [2, 13, 2, 3, 2, 59, 2, 31, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 29, 2, 3, 2] (by decide +kernel)
  · exact gap 433 8469 [3, 2, 43, 2, 37, 2, 3, 2, 7, 2, 61, 2, 3, 2, 17, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 29] (by decide +kernel)
  · exact gap 1094 34076 [2, 3, 2, 53, 2, 173, 2, 3, 2, 5, 2, 89, 2, 3, 2, 73, 2, 103, 2, 3, 2, 7, 2, 13, 2, 3, 2, 67, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 109, 2, 3, 2, 149, 2] (by decide +kernel)
  · exact gap 1284 43334 [2, 3, 2, 7, 2, 19, 2, 3, 2, 89, 2, 5, 2, 3, 2, 67, 2, 7, 2, 3, 2, 5, 2, 191, 2, 3, 2, 131, 2, 103, 2, 3, 2, 17, 2, 31, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2] (by decide +kernel)

end OMA.TriangularGaps

theorem OMA.solution : OMA.R_oeis_a256619_R1.H2 := OMA.TriangularGaps.finite_gaps

