import OMAReductions.R_oeis_a064807_R1_H1_R1_H3_R1

-- Step oeis-a064807.R1.H1.R1.H3.R1.H1
-- Credit: @pankajarm
-- Index-three subcase of @josephabickel's reduction for A064807.
-- Complementary divisors are both odd, and a square cannot be 2 modulo 3.
theorem OMA.solution : OMA.R_oeis_a064807_R1_H1_R1_H3_R1.H1 := by
  intro m _ hm h3 hσ
  have ho : Odd (ArithmeticFunction.sigma 1 m) := by
    rw [hσ]
    exact (show Odd (3 : ℕ) by decide).mul hm
  have hz : (ArithmeticFunction.sigma 1 m : ZMod 2) = 0 := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum,
        ← Nat.sum_divisorsAntidiagonal (n := m) (fun i _ => (i : ZMod 2))]
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      have h : a * b = m := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have ha := hm.of_dvd_nat (show a ∣ m from ⟨b, h.symm⟩)
      have hb := hm.of_dvd_nat (show b ∣ m from ⟨a, h.symm.trans (Nat.mul_comm a b)⟩)
      change (a : ZMod 2) + (b : ZMod 2) = 0
      rw [ha.natCast_zmod_two, hb.natCast_zmod_two]
      decide
    · rintro ⟨a, b⟩ hp _ he
      have h : a * b = m := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have e : b = a := congrArg Prod.fst he
      subst b
      rw [← h, Nat.mul_mod] at h3
      have hu : ∀ t : Fin 3, t.val * t.val % 3 ≠ 2 := by decide
      exact hu ⟨a % 3, Nat.mod_lt a (by decide)⟩ h3
    · exact fun _ hp => Nat.swap_mem_divisorsAntidiagonal.mpr hp
    · exact fun _ _ => rfl
  exact one_ne_zero (ho.natCast_zmod_two.symm.trans hz)
