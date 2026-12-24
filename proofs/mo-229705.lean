import OMAStatements.S_mo_229705

lemma OMA.exists_doubling_primes_229705 :
    ∃ p : ℕ → ℕ, (∀ n, (p n).Prime) ∧ ∀ n, 2 * p n ≤ p (n + 1) := by
  classical
  choose q hq hprime using (fun k : ℕ => Nat.exists_infinite_primes (2 * k))
  let p : ℕ → ℕ := fun n => Nat.rec 2 (fun _ a => q a) n
  refine ⟨p, ?_, fun n => hq (p n)⟩
  intro n
  cases n with
  | zero => exact Nat.prime_two
  | succ n => exact hprime (p n)

theorem OMA.solution : type_of% @OMA.S_mo_229705.main := by
  obtain ⟨p, hprime, hstep⟩ := OMA.exists_doubling_primes_229705
  have hmono : StrictMono p := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hp := (hprime n).pos
    have hs := hstep n
    omega
  refine ⟨p, hmono, hprime, ?_⟩
  intro m n h
  have hp : (0 : ℝ) < (p m : ℝ) := by exact_mod_cast (hprime m).pos
  by_cases hnm : n < m
  · have hle : 2 * p n ≤ p m := (hstep n).trans (hmono.monotone (Nat.succ_le_of_lt hnm))
    have hr : 2 * (p n : ℝ) ≤ (p m : ℝ) := by exact_mod_cast hle
    have hh := (lt_div_iff₀ hp).mp h.1
    linarith
  · have hr : (p m : ℝ) ≤ (p n : ℝ) := by exact_mod_cast hmono.monotone (le_of_not_gt hnm)
    have hh := (div_lt_iff₀ hp).mp h.2
    linarith
