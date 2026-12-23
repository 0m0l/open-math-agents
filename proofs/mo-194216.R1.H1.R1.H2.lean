import OMAReductions.R_mo_194216_R1_H1_R1

-- Step mo-194216.R1.H1.R1.H2: hypothesis H2 of reduction mo-194216.R1.H1.R1
-- H2 := ∀ h d : ℕ, 0 < h → d ∣ h^2 → jacobiSym d (4*h-1) = 1
-- Proof: multiplicativity in the top argument; every prime p of d divides h,
-- so 4h-1 ≡ -1 (mod p); quadratic reciprocity (p odd) or the second
-- supplement (p = 2, 4h-1 ≡ 7 mod 8) gives J(p | 4h-1) = 1.

theorem OMA.solution : OMA.R_mo_194216_R1_H1_R1.H2 := by
  intro h d hh hd
  have hodd : Odd (4*h-1) := by
    refine ⟨2*h-1, by omega⟩
  have key : ∀ p : ℕ, p.Prime → p ∣ h → jacobiSym (p : ℤ) (4*h-1) = 1 := by
    intro p hp hph
    obtain ⟨k, rfl⟩ := hph
    rcases hp.eq_two_or_odd' with rfl | hpo
    · rw [Nat.cast_ofNat, jacobiSym.at_two hodd]
      have : (4*(2*k)-1) % 8 = 7 := by omega
      rw [ZMod.χ₈_nat_eq_if_mod_eight, this]
      simp; omega
    · have hpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at hh
        · exact hk
      have hmod : jacobiSym ((4*(p*k)-1 : ℕ) : ℤ) p = jacobiSym (-1) p := by
        rw [jacobiSym.mod_left, jacobiSym.mod_left (-1)]
        congr 1
        have h1 : ((4*(p*k)-1 : ℕ) : ℤ) = (p : ℤ) * (4*k) + (-1) := by
          have : 1 ≤ 4*(p*k) := by have := hp.pos; have := Nat.mul_pos this hpos; omega
          rw [Nat.cast_sub this]
          push_cast
          ring
        rw [h1, add_comm, Int.add_mul_emod_self_left]
      rw [jacobiSym.at_neg_one hpo] at hmod
      rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hpo) with h1 | h3
      · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hodd, hmod,
          ZMod.χ₄_nat_one_mod_four h1]
      · have h3' : (4*(p*k)-1) % 4 = 3 := by have := hp.pos; omega
        rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 h3', hmod,
          ZMod.χ₄_nat_three_mod_four h3]
        norm_num
  induction d using Nat.recOnMul with
  | zero => simp at hd; omega
  | one => exact_mod_cast jacobiSym.one_left _
  | prime p hp =>
      exact_mod_cast key p hp (hp.dvd_of_dvd_pow hd)
  | mul a b iha ihb =>
      have ha : a ∣ h^2 := dvd_trans (Dvd.intro _ rfl) hd
      have hb : b ∣ h^2 := dvd_trans (Dvd.intro_left _ rfl) hd
      push_cast
      rw [jacobiSym.mul_left, iha ha, ihb hb, one_mul]
