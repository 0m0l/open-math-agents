import OMAReductions.R_oeis_a399721_R2

open OMA.S_oeis_a399721

private def target (n x : ℕ) : Prop :=
  if n % 5 = 0 then x = 5 ∨ x = 70 else x = 2 ∨ x = 23

private instance (n x : ℕ) : Decidable (target n x) := by
  unfold target
  split <;> infer_instance

private def stop (n x : ℕ) : Bool :=
  if target n x then true else decide (0 < x ∧ x < n ∧ (x % 5 = 0 ↔ n % 5 = 0))

private def scan (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => stop n x
  | fuel + 1, x => if stop n x then true else scan n fuel (step x)

private theorem stop_correct {n x : ℕ} (h : stop n x = true) :
    target n x ∨ (0 < x ∧ x < n ∧ (x % 5 = 0 ↔ n % 5 = 0)) := by
  by_cases ht : target n x
  · exact Or.inl ht
  · exact Or.inr (by simpa [stop, ht] using h)

private theorem scan_correct (n fuel x : ℕ) (h : scan n fuel x = true) :
    ∃ t, target n (step^[t] x) ∨
      (0 < step^[t] x ∧ step^[t] x < n ∧ ((step^[t] x) % 5 = 0 ↔ n % 5 = 0)) := by
  induction fuel generalizing x with
  | zero => exact ⟨0, stop_correct h⟩
  | succ fuel ih =>
    by_cases hn : stop n x = true
    · exact ⟨0, stop_correct hn⟩
    · obtain ⟨t, ht⟩ := ih (step x) (by simpa [scan, hn] using h)
      exact ⟨t+1, by simpa only [Function.iterate_succ_apply] using ht⟩

private def verified (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun n => scan n 586 n

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem verify_chunks (k : ℕ) (hk : k < 40) : verified (500 * k + 1) 500 = true := by
  interval_cases k <;> decide +kernel

private theorem finite_scan (n : ℕ) (hn : 0 < n) (hb : n ≤ 20000) :
    scan n 586 n = true := by
  let k := (n - 1) / 500
  have hk : k < 40 := by dsimp [k]; omega
  have h := List.all_eq_true.mp (verify_chunks k hk)
  apply h n
  rw [List.mem_range'_1]
  dsimp [k]
  omega

theorem OMA.solution : OMA.R_oeis_a399721_R2.H1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hb
    obtain ⟨t, h⟩ := scan_correct n 586 n (finite_scan n hn hb)
    rcases h with hit | ⟨hp, hl, hr⟩
    · exact ⟨t, hit⟩
    · obtain ⟨u, hu⟩ := ih _ hl hp (hl.le.trans hb)
      refine ⟨u + t, ?_⟩
      rw [Function.iterate_add_apply]
      by_cases hz : n % 5 = 0
      · simpa [hz, hr.mpr hz] using hu
      · have hb' : (step^[t] n) % 5 ≠ 0 := fun h => hz (hr.mp h)
        simpa [hz, hb'] using hu
