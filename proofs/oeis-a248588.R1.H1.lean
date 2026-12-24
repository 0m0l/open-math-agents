import OMAReductions.R_oeis_a248588_R1

open ArithmeticFunction

private def sigmaB (m : ℕ) : ℕ :=
  ((List.range (m + 1)).filter (fun d => decide (0 < d ∧ m % d = 0))).sum

private lemma sigmaB_eq (m : ℕ) (hm : 0 < m) : sigmaB m = sigma 1 m := by
  unfold sigmaB
  rw [ArithmeticFunction.sigma_apply]
  have hnodup : ((List.range (m + 1)).filter (fun d => decide (0 < d ∧ m % d = 0))).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hsum : ((List.range (m + 1)).filter (fun d => decide (0 < d ∧ m % d = 0))).sum =
      ∑ d ∈ ((List.range (m + 1)).filter (fun d => decide (0 < d ∧ m % d = 0))).toFinset, d := by
    simpa using (List.sum_toFinset id hnodup).symm
  rw [hsum]
  simp only [pow_one]
  congr 1
  ext d
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Nat.mem_divisors]
  constructor
  · rintro ⟨hdle, _, hmod⟩
    exact ⟨Nat.dvd_of_mod_eq_zero hmod, by omega⟩
  · rintro ⟨hdvd, _⟩
    have hdle : d ≤ m := Nat.le_of_dvd hm hdvd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm
    exact ⟨by omega, hdpos, Nat.mod_eq_zero_of_dvd hdvd⟩

private def witnesses : List ℕ := [
  2, 12, 4, 9, 40, 6, 8, 10, 15, 14, 21, 112, 27, 22, 16, 12, 39, 289, 65, 34,
  18, 20, 57, 60, 95, 46, 69, 28, 115, 96, 32, 58, 45, 62, 93, 24, 155, 340, 217, 44,
  63, 30, 50, 82, 123, 52, 129, 204, 75, 40, 141, 228, 235, 42, 36, 106, 99, 68, 265, 120,
  320, 118, 64, 56, 117, 54, 305, 940, 427, 134, 201, 168, 98, 70, 213, 48, 219, 66, 365, 280,
  147, 158, 237, 216, 395, 166, 105, 444, 171, 78, 581, 88, 180, 116, 445, 264, 245, 910, 954, 124
]

private def checkFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | n, m :: rest => decide (0 < m ∧ sigmaB m % (m + n) = 0) && checkFrom (n + 1) rest

private lemma checkFrom_sound : ∀ (i : ℕ) (L : List ℕ),
    checkFrom i L = true →
    ∀ n : ℕ, i ≤ n → n < i + L.length → ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 m := by
  intro i L
  induction L generalizing i with
  | nil => intro _ n h1 h2; simp at h2; omega
  | cons m tl ih =>
    intro h n h1 h2
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hmpos, hmod⟩, hrest⟩
    by_cases hni : n = i
    · subst hni
      rw [sigmaB_eq m hmpos] at hmod
      exact ⟨m, hmpos, Nat.dvd_of_mod_eq_zero hmod⟩
    · simp only [List.length_cons] at h2
      exact ih (i + 1) hrest n (by omega) (by omega)

private lemma witnesses_ok : checkFrom 1 witnesses = true := by decide +kernel
private lemma witnesses_len : witnesses.length = 100 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a248588_R1.H1 := by
  intro n hle hpos
  have h := checkFrom_sound 1 witnesses witnesses_ok n hpos
  rw [witnesses_len] at h
  exact h (by omega)
