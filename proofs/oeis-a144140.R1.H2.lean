import OMAReductions.R_oeis_a144140_R1

/-
# Verification of the Fifteen No-Prime Intervals in OEIS A144140 (`R1.H2`)

For each of the fifteen integers `n` in A144140, squaring `n^(3/2) < p < (n+1)^(3/2)` reduces
the interval to `n^3 < p^2 < (n+1)^3`, and every integer `p` in the resulting finite window
is proved composite via its explicit smallest prime divisor.
-/

namespace OMA.OeisA144140H2

private lemma rpow_three_halves_sq (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast (x ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hx]
  norm_num

private lemma sq_bounds_of_rpow {n p : ℕ}
    (h1 : (n : ℝ) ^ (3 / 2 : ℝ) < (p : ℝ))
    (h2 : (p : ℝ) < ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) :
    n ^ 3 < p ^ 2 ∧ p ^ 2 < (n + 1) ^ 3 := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hpow1 : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hn0 _
  have hs1 : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 < (p : ℝ) ^ 2 := by nlinarith
  have hs2 : (p : ℝ) ^ 2 < (((n : ℝ) + 1) ^ (3 / 2 : ℝ)) ^ 2 := by nlinarith
  rw [rpow_three_halves_sq (n : ℝ) hn0] at hs1
  rw [rpow_three_halves_sq ((n : ℝ) + 1) hn1] at hs2
  have h1' : ((n ^ 3 : ℕ) : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by push_cast; exact hs1
  have h2' : ((p ^ 2 : ℕ) : ℝ) < (((n + 1) ^ 3 : ℕ) : ℝ) := by push_cast; exact hs2
  exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩

private def checkComposites (lo : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => (1 < d && d < lo && lo % d == 0) && checkComposites (lo + 1) ds

private lemma not_prime_of_checkComposites {lo : ℕ} {ds : List ℕ}
    (hchk : checkComposites lo ds = true) :
    ∀ p : ℕ, lo ≤ p → p < lo + ds.length → ¬ p.Prime := by
  induction ds generalizing lo with
  | nil => intro p h1 h2; simp at h2; omega
  | cons d ds ih =>
    simp only [checkComposites, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    intro p h1 h2 hp
    by_cases hpeq : p = lo
    · subst hpeq
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hchk.1.2
      rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega
    · exact ih hchk.2 p (by omega) (by simp at h2; omega) hp

private lemma no_prime_window {n lo hi : ℕ} (ds : List ℕ)
    (hn : 0 < n) (hlo : (lo - 1) ^ 2 ≤ n ^ 3) (hhi : (n + 1) ^ 3 ≤ (hi + 1) ^ 2)
    (hlen : hi + 1 ≤ lo + ds.length) (hchk : checkComposites lo ds = true) :
    0 < n ∧ ¬ ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ (3 / 2 : ℝ) < p ∧ (p : ℝ) < ((n : ℝ) + 1) ^ (3 / 2 : ℝ) := by
  refine ⟨hn, ?_⟩
  rintro ⟨p, hp, h1, h2⟩
  obtain ⟨hs1, hs2⟩ := sq_bounds_of_rpow h1 h2
  have hp_lo : lo ≤ p := by
    by_contra hlt
    have hle : p ≤ lo - 1 := by omega
    have hsq : p ^ 2 ≤ (lo - 1) ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have hp_hi : p ≤ hi := by
    by_contra hgt
    have hge : hi + 1 ≤ p := by omega
    have hsq : (hi + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  exact not_prime_of_checkComposites hchk p hp_lo (by omega) hp

end OMA.OeisA144140H2

theorem OMA.solution : OMA.R_oeis_a144140_R1.H2 := by
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.OeisA144140H2.no_prime_window (lo := 32) (hi := 36) [2, 3, 2, 5, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact OMA.OeisA144140H2.no_prime_window (lo := 90) (hi := 96) [2, 7, 2, 3, 2, 5, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact OMA.OeisA144140H2.no_prime_window (lo := 118) (hi := 124) [2, 7, 2, 11, 2, 3, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact OMA.OeisA144140H2.no_prime_window (lo := 141) (hi := 148) [3, 2, 11, 2, 5, 2, 3, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact OMA.OeisA144140H2.no_prime_window (lo := 182) (hi := 189) [2, 3, 2, 5, 2, 11, 2, 3] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact OMA.OeisA144140H2.no_prime_window (lo := 525) (hi := 536) [3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact OMA.OeisA144140H2.no_prime_window (lo := 1332) (hi := 1347) [2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact OMA.OeisA144140H2.no_prime_window (lo := 1639) (hi := 1656) [11, 2, 3, 2, 31, 2, 5, 2, 3, 2, 17, 2, 13, 2, 3, 2, 5, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact OMA.OeisA144140H2.no_prime_window (lo := 1675) (hi := 1692) [5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact OMA.OeisA144140H2.no_prime_window (lo := 2558) (hi := 2577) [2, 3, 2, 13, 2, 11, 2, 3, 2, 17, 2, 7, 2, 3, 2, 31, 2, 5, 2, 3] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact OMA.OeisA144140H2.no_prime_window (lo := 5353) (hi := 5379) [53, 2, 3, 2, 11, 2, 23, 2, 3, 2, 31, 2, 5, 2, 3, 2, 7, 2, 41, 2, 3, 2, 5, 2, 19, 2, 3] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact OMA.OeisA144140H2.no_prime_window (lo := 5752) (hi := 5778) [2, 11, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 73, 2, 3, 2, 29, 2, 23, 2, 3, 2, 53, 2] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact OMA.OeisA144140H2.no_prime_window (lo := 6492) (hi := 6519) [2, 43, 2, 3, 2, 73, 2, 67, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact OMA.OeisA144140H2.no_prime_window (lo := 31908) (hi := 31955) [2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 137, 2, 3, 2, 5, 2, 7, 2, 3, 2, 37, 2, 11, 2, 3, 2, 109, 2, 19, 2, 3, 2, 17, 2, 5, 2, 3, 2, 43, 2, 89, 2, 3, 2, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact OMA.OeisA144140H2.no_prime_window (lo := 34073) (hi := 34121) [13, 2, 5, 2, 3, 2, 53, 2, 173, 2, 3, 2, 5, 2, 89, 2, 3, 2, 73, 2, 103, 2, 3, 2, 7, 2, 13, 2, 3, 2, 67, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 109, 2, 3, 2, 149] (by decide) (by decide) (by decide) (by decide) (by decide)
