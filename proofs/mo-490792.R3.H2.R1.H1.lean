import OMAReductions.R_mo_490792_R3_H2_R1

-- Credit: @vavo

private def residue (m : ℕ) : ℕ → ℕ → ℕ
  | 0, e => 2^e % m
  | t+1, e =>
      if e = 0 then 1 % m else
      let x := residue m t (e/2)
      (x*x*2^(e%2)) % m

private theorem correct (m t e : ℕ) : residue m t e = 2^e % m := by
  induction t generalizing e with
  | zero => rfl
  | succ t ih =>
    rw [residue]
    split
    · subst e
      simp
    · dsimp only
      rw [ih]
      conv_rhs => rw [show e = e/2 + e/2 + e%2 by omega, pow_add, pow_add]
      simp only [Nat.mul_mod, Nat.mod_mod]

private def fails (n : ℕ) : Bool :=
  let m := n^6 + 6^n
  decide (m % 2 = 1 ∧ residue m 800 (m-1) ≠ 1 % m)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem checked : (List.range 22).all (fun i => fails (14*i+7)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_490792_R3_H2_R1.H1 := by
  rintro n _ hi ⟨j,hj⟩ ⟨k,hk⟩ hp
  obtain ⟨i,hi',rfl⟩ : ∃ i : ℕ, i < 22 ∧ n = 14*i+7 :=
    ⟨k/2, by omega, by omega⟩
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi')
  simp only [fails, decide_eq_true_eq, correct] at h
  have hc := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr h.1)
  have hf := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime hp] at hf
  exact h.2 hf
