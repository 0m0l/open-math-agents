import OMAReductions.R_Fermat_infinite_fermat_composite_R1

-- Step Fermat.infinite_fermat_composite.R1.H1: hypothesis H1 of reduction Fermat.infinite_fermat_composite.R1
-- Credit: @survexman
-- Converse of Pepin's test: Euler's criterion + quadratic reciprocity, (3/F_n) = (F_n/3) = (2/3) = -1.

theorem OMA.solution : OMA.R_Fermat_infinite_fermat_composite_R1.H1 := by
  intro n hn hp
  set F := Nat.fermatNumber n with hF
  have := Fact.mk hp
  have h4 : F % 4 = 1 := by
    have : 4 ∣ 2 ^ 2 ^ n := by
      have h2 : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      obtain ⟨c, hc⟩ := pow_dvd_pow 2 h2
      exact ⟨c, by rw [hc]; norm_num⟩
    rw [hF, Nat.fermatNumber]; omega
  have h3 : F % 3 = 2 := by
    obtain ⟨k, hk⟩ : ∃ k, 2 ^ n = 2 * k := ⟨2 ^ (n-1), by
      rw [← pow_succ']; congr 1; omega⟩
    rw [hF, Nat.fermatNumber, hk, pow_mul, Nat.add_mod, Nat.pow_mod]; norm_num
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hr := legendreSym.quadratic_reciprocity_one_mod_four (p := F) (q := 3) h4 (by norm_num)
  have hl : legendreSym 3 (F : ℤ) = -1 := by
    rw [legendreSym.mod]
    have : (F : ℤ) % ((3 : ℕ) : ℤ) = 2 := by omega
    rw [this, legendreSym.at_two (by norm_num)]
    rfl
  have he := legendreSym.eq_pow F 3
  have hr2 : legendreSym F 3 = -1 := by rw [← hl, hr]; norm_num
  rw [hr2] at he
  have hd : F / 2 = 2 ^ (2 ^ n - 1) := by
    rw [hF, Nat.fermatNumber]
    have : 2 ^ n = (2 ^ n - 1) + 1 := by have := Nat.one_le_two_pow (n := n); omega
    generalize 2 ^ n - 1 = m at this ⊢
    rw [this, pow_succ]; omega
  rw [hd] at he
  push_cast at he
  exact he.symm
