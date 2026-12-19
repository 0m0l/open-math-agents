import OMAReductions.R_oeis_a230667_R1_H2_R1

-- Credit: @GearoidDC
-- OEIS A230667. The five obstructions are those of the registered reduction.
open OMA.S_oeis_a230667

-- Certify an order using a single period and only its proper positive residues.
private theorem forced_order {x : ℕ} (hx : 17 ≤ x) (hg : Good x)
    (q d : ℕ) (hq : 1 < q) (hu : q < 17 ∨ ¬ q.Prime) (hd : 0 < d) (hqx : q ∣ x)
    (period : 2 ^ d % q = 1)
    (cert : ∀ r : Fin d, 2 ^ r.val % q = 1 → r.val = 0) :
    d ∣ x - 1 := by
  have hm : 2 ^ (x - 1) % q = 1 := by
    rcases hg with hp | ⟨_, h⟩
    · rcases (Nat.dvd_prime hp).mp hqx with h | h
      · omega
      · rcases hu with hl | hc
        · omega
        · exact (hc (h.symm ▸ hp)).elim
    · rw [← Nat.mod_mod_of_dvd _ hqx, h, Nat.mod_eq_of_lt hq]
  have reduce (e : ℕ) : 2 ^ e % q = 2 ^ (e % d) % q := by
    conv_lhs => rw [← Nat.div_add_mod e d, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, period, one_pow, Nat.mod_eq_of_lt hq,
        one_mul, Nat.mod_mod]
  rw [reduce] at hm
  exact Nat.dvd_of_mod_eq_zero (cert ⟨_, Nat.mod_lt (x - 1) hd⟩ hm)

theorem OMA.solution : OMA.R_oeis_a230667_R1_H2_R1.H1 := by
  rintro m hm _ ⟨i, hi, obs⟩ allGood
  have force := forced_order (show 17 ≤ m + 2*i by omega) (allGood i hi)
  rcases obs with h | h | ⟨h, hn⟩ | ⟨h, hn⟩ | ⟨h, hn⟩
  · have := force 9 6 (by decide) (by decide) (by decide) h (by decide) (by decide)
    omega
  · have := force 25 20 (by decide) (by decide) (by decide) h (by decide) (by decide)
    omega
  · exact hn (force 7 3 (by decide) (by decide) (by decide) h (by decide) (by decide))
  · exact hn (force 11 10 (by decide) (by decide) (by decide) h (by decide) (by decide))
  · exact hn (force 13 12 (by decide) (by decide) (by decide) h (by decide) (by decide))
