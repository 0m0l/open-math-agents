import OMAReductions.R_mo_214595_R1

/-! This uses the modulus 15029 of luciusacarr's original proof. One six-step
orbit identity propagates the complete finite certificate. -/

theorem OMA.solution : OMA.R_mo_214595_R1.H1 := by
  let K := ({1,3,7,9} : Finset ℕ)
  let P := ({7,19,113} : Finset ℕ)
  have witness (r : ℕ) (lo : 2 ≤ r) (away : r % 6 ≠ 3) :
      ∃ k ∈ K, ∃ p ∈ P, p ∣ 10 ^ 2 ^ r + k := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      by_cases small : r < 10
      · have table : ∀ i : Fin 10, 2 ≤ i.val → i.val % 6 ≠ 3 →
            ∃ k ∈ K, ∃ p ∈ P, p ∣ 10 ^ 2 ^ i.val + k := by decide +kernel
        exact table ⟨r,small⟩ lo away
      · obtain ⟨t,rfl⟩ : ∃ t, r = 4 + t + 6 := ⟨r - 10,by omega⟩
        obtain ⟨k,hk,p,hp,hd⟩ := ih (4 + t) (by omega) (by omega) (by omega)
        have base : 10 ^ 2 ^ 10 ≡ 10 ^ 2 ^ 4 [MOD 15029] := by decide +kernel
        have step : 10 ^ 2 ^ (4 + t + 6) ≡ 10 ^ 2 ^ (4 + t) [MOD 15029] := by
          rw [show 4 + t + 6 = 10 + t by omega, pow_add 2, pow_add 2, pow_mul, pow_mul]
          exact base.pow _
        have div : p ∣ 15029 := by
          simp [P] at hp
          rcases hp with rfl | rfl | rfl <;> decide
        exact ⟨k,hk,p,hp,Nat.modEq_zero_iff_dvd.mp
          (((step.of_dvd div).add_right k).trans (Nat.modEq_zero_iff_dvd.mpr hd))⟩
  intro r hr h
  obtain ⟨k,hk,p,hp,hd⟩ := witness r hr h
  have bound : 10 ^ 2 ^ 2 ≤ 10 ^ 2 ^ r :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hr)
  simp [P] at hp
  exact ⟨k,hk,Nat.not_prime_of_dvd_of_lt hd (by omega) (by norm_num at bound; omega)⟩
