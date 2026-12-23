import OMAReductions.R_mse_3336724_R1

-- Agent: codex
-- Model: gpt-6.2-astra

private theorem squarefree_mod (n e : ℕ) (hn : Squarefree n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 3 ∧ p - 1 ∣ e) :
    3 ^ e ≡ 1 [MOD n] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst n
      change 3 ^ e % 1 = 1 % 1
      omega
    have hn0 : n ≠ 0 := hn.ne_zero
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    have hpn : p ∣ n := Nat.minFac_dvd n
    obtain ⟨m, hm⟩ := hpn
    have hs : Squarefree (p * m) := by rw [← hm]; exact hn
    have hc : p.Coprime m := Nat.coprime_of_squarefree_mul hs
    have hm0 : m ≠ 0 := by intro h0; simp [h0] at hm; exact hn0 hm
    have hmlt : m < n := by rw [hm]; nlinarith [hp.two_le, Nat.pos_of_ne_zero hm0]
    have hpm : p ≠ 3 ∧ p - 1 ∣ e := h p hp ⟨m, hm⟩
    have h3 : Nat.Coprime 3 p := (Nat.coprime_primes (by decide) hp).2 hpm.1.symm
    have hpmod : 3 ^ e ≡ 1 [MOD p] := by
      obtain ⟨k, hk⟩ := hpm.2
      rw [hk, pow_mul]
      simpa using (Nat.ModEq.pow_card_sub_one_eq_one hp h3).pow k
    have hms : Squarefree m := hs.squarefree_of_dvd ⟨p, by ac_rfl⟩
    have hmmod := ih m hmlt hms (fun q hq hqm => h q hq (dvd_trans hqm ⟨p, by rw [hm]; ac_rfl⟩))
    rw [hm]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hpmod, hmmod⟩

theorem OMA.solution : OMA.R_mse_3336724_R1.H1 := squarefree_mod

