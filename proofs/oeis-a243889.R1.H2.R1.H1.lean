import OMAReductions.R_oeis_a243889_R1_H2_R1

-- The recurrence x ↦ 3x² starting at 1 computes the required power.
open OMA.S_oeis_a243889
-- Fermat's theorem, evaluated one binary digit at a time.
private def steps (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => steps m k ((x^2*3)%m)

private theorem steps_eq (m k t x : ℕ)
    (h : (x : ZMod m) = 3^(2^t-1 : ℕ)) :
    (steps m k x : ZMod m) = 3^(2^(t+k)-1 : ℕ) := by
  induction k generalizing t x with
  | zero => simpa [steps] using h
  | succ k ih =>
    rw [steps, show t + (k+1) = t+1+k by omega]
    apply ih
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, h, Nat.cast_ofNat,
      ← pow_mul, ← pow_succ, pow_succ 2]
    congr 1
    have : 0 < 2^t := by positivity
    omega

private theorem composite (k : ℕ) (hl : 3 < 2^k-1)
    (hn : steps (2^k-1) k 1 % (2^k-1) ≠ 3) : ¬ (2^k-1).Prime := by
  intro hp
  let _ : Fact (2^k-1).Prime := ⟨hp⟩
  have h := steps_eq (2^k-1) k 0 1 (by norm_num)
  rw [zero_add, ZMod.pow_card] at h
  apply hn
  have he := congrArg ZMod.val h
  rw [← Nat.cast_ofNat (R := ZMod (2^k-1)) (n := 3), ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hl] at he
  exact he

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem witness33 : ¬ (2^3181-1).Prime :=
  composite 3181 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem witness45 : ¬ (2^5413-1).Prime :=
  composite 5413 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem witness57 : ¬ (2^8221-1).Prime :=
  composite 8221 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem witness75 : ¬ (2^13513-1).Prime :=
  composite 13513 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem witness87 : ¬ (2^17761-1).Prime :=
  composite 17761 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem witness93 : ¬ (2^20101-1).Prime :=
  composite 20101 (by decide +kernel) (by decide +kernel)

private theorem indexed (i k : ℕ) (he : f i = k) (h : ¬ (2^k-1).Prime) : ¬ (2^f i-1).Prime := by
  rw [he]
  exact h

private abbrev Row (i : ℕ) : Prop :=
  ¬ Even i → (f i).Prime → f i ≠ 2281 → ¬ (2 ^ f i - 1).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases30 (i : ℕ) (lo : 30 ≤ i) (hi : i ≤ 38) : Row i := by
  interval_cases i
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ _ _ => indexed 33 3181 (by decide +kernel) witness33
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases39 (i : ℕ) (lo : 39 ≤ i) (hi : i ≤ 47) : Row i := by
  interval_cases i
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ _ _ => indexed 45 5413 (by decide +kernel) witness45
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases48 (i : ℕ) (lo : 48 ≤ i) (hi : i ≤ 56) : Row i := by
  interval_cases i
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases57 (i : ℕ) (lo : 57 ≤ i) (hi : i ≤ 65) : Row i := by
  interval_cases i
  · exact fun _ _ _ => indexed 57 8221 (by decide +kernel) witness57
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases66 (i : ℕ) (lo : 66 ≤ i) (hi : i ≤ 74) : Row i := by
  interval_cases i
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases75 (i : ℕ) (lo : 75 ≤ i) (hi : i ≤ 83) : Row i := by
  interval_cases i
  · exact fun _ _ _ => indexed 75 13513 (by decide +kernel) witness75
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases84 (i : ℕ) (lo : 84 ≤ i) (hi : i ≤ 92) : Row i := by
  interval_cases i
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ _ _ => indexed 87 17761 (by decide +kernel) witness87
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases93 (i : ℕ) (lo : 93 ≤ i) (hi : i ≤ 100) : Row i := by
  interval_cases i
  · exact fun _ _ _ => indexed 93 20101 (by decide +kernel) witness93
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim
  · exact fun _ h => absurd h (by unfold f; norm_num)
  · exact fun h => (h (by norm_num)).elim

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 30 ≤ i) (hi : i ≤ 100) : Row i := by
  by_cases hb30 : i ≤ 38
  · exact cases30 i (by omega) hb30
  by_cases hb39 : i ≤ 47
  · exact cases39 i (by omega) hb39
  by_cases hb48 : i ≤ 56
  · exact cases48 i (by omega) hb48
  by_cases hb57 : i ≤ 65
  · exact cases57 i (by omega) hb57
  by_cases hb66 : i ≤ 74
  · exact cases66 i (by omega) hb66
  by_cases hb75 : i ≤ 83
  · exact cases75 i (by omega) hb75
  by_cases hb84 : i ≤ 92
  · exact cases84 i (by omega) hb84
  exact cases93 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a243889_R1_H2_R1.H1 := by
  intro n hl hu
  exact allCases n hl hu
