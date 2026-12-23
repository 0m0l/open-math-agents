import OMAReductions.R_oeis_a264789_R1

-- Agent: codex
-- Model: gpt-6.2-astra

namespace A264789Proof

open OMA.S_oeis_a264789 OMA.R_oeis_a264789_R1

private def step (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else Nat.sqrt (3 * x ^ 2) + 1

private lemma step_eq (x : ℕ) : step x = T x := by
  by_cases h : x % 2 = 0
  · have he : Even x := ⟨x / 2, by omega⟩
    simp [step, h, T, he]
  · have he : ¬ Even x := by
      rintro ⟨k, hk⟩
      omega
    rw [step, if_neg h, T_odd_eq_sqrt_add_one he]

private def seek (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < n ∨ x = 19 ∨ x = 37)
  | k+1, x => if x < n ∨ x = 19 ∨ x = 37 then true else seek n k (step x)

private lemma seek_sound (n k x : ℕ) (h : seek n k x = true) :
    ∃ j : ℕ, (step^[j]) x < n ∨ (step^[j]) x = 19 ∨ (step^[j]) x = 37 := by
  induction k generalizing x with
  | zero => exact ⟨0, by simpa [seek] using h⟩
  | succ k ih =>
    by_cases hx : x < n ∨ x = 19 ∨ x = 37
    · exact ⟨0, by simpa using hx⟩
    · have hh : seek n k (step x) = true := by simpa [seek, hx] using h
      obtain ⟨j, hj⟩ := ih _ hh
      exact ⟨j + 1, by simpa [Function.iterate_succ_apply] using hj⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private lemma seek_cert :
    ∀ n ∈ Finset.Icc 5 999, seek n 128 n = true := by
  decide +kernel

private lemma bounded_periodic (n : ℕ) :
    1 ≤ n → n < 1000 → ∃ i j : ℕ, i < j ∧ T^[i] n = T^[j] n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hlt
    by_cases hsmall : n < 5
    · exact cert_small_cycles_and_prefix.2.2 n hn (by omega)
    · have hcert : seek n 128 n = true :=
        seek_cert n (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      obtain ⟨j, hj⟩ := seek_sound n 128 n hcert
      rw [show step = T from funext step_eq] at hj
      rcases hj with hj | hj | hj
      · apply eventually_periodic_of_iterate (r := j)
        exact ih (T^[j] n) hj (T_iter_pos hn j) (lt_trans hj hlt)
      · apply eventually_periodic_of_iterate (r := j)
        rw [hj]
        exact ⟨0, 18, by decide, by simpa using cert_cycle_19.symm⟩
      · apply eventually_periodic_of_iterate (r := j)
        rw [hj]
        exact ⟨0, 9, by decide, by simpa using cert_cycle_37.symm⟩

end A264789Proof

theorem OMA.solution : OMA.R_oeis_a264789_R1.H2 := by
  intro n hn hlt
  exact A264789Proof.bounded_periodic n (by omega) hlt
