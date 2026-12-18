import OMAStatements.S_mo_457470
import Mathlib

-- Problem: On the integer of the form p^a q^b closest to a given integer N
-- Upstream: formal-conjectures statements/mo-457470.lean:0 (declaration OMA.S_mo_457470.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_457470.main := by
  intro p q N hp hq hpq hN
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  have hg : ∀ b, b ≤ Nat.log q N → p ^ Nat.log p (N / q ^ b) * q ^ b ≤ N := by
    intro b hb
    have hqb : q ^ b ≤ N := Nat.pow_le_of_le_log hN.ne' hb
    have hpos : 0 < N / q ^ b := Nat.div_pos hqb (pow_pos hq.pos b)
    calc p ^ Nat.log p (N / q ^ b) * q ^ b ≤ (N / q ^ b) * q ^ b :=
          Nat.mul_le_mul_right _ (Nat.pow_log_le_self p hpos.ne')
      _ ≤ N := Nat.div_mul_le_self N (q ^ b)
  constructor
  · obtain ⟨b, hb, hbeq⟩ := Finset.exists_mem_eq_sup (Finset.range (Nat.log q N + 1))
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (fun b => p ^ Nat.log p (N / q ^ b) * q ^ b)
    refine ⟨?_, Nat.log p (N / q ^ b), b, ?_⟩
    · show (Finset.range (Nat.log q N + 1)).sup _ ≤ N
      rw [hbeq]
      exact hg b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))
    · show (Finset.range (Nat.log q N + 1)).sup _ = _
      rw [hbeq]
  · rintro m ⟨hmN, a, b, rfl⟩
    have hqb : q ^ b ≤ N := le_trans (Nat.le_mul_of_pos_left _ (pow_pos hp.pos a)) hmN
    have hb : b ≤ Nat.log q N := Nat.le_log_of_pow_le hq1 hqb
    have hpa : p ^ a ≤ N / q ^ b := (Nat.le_div_iff_mul_le (pow_pos hq.pos b)).mpr hmN
    have ha : a ≤ Nat.log p (N / q ^ b) := Nat.le_log_of_pow_le hp1 hpa
    calc p ^ a * q ^ b ≤ p ^ Nat.log p (N / q ^ b) * q ^ b :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos ha)
      _ ≤ OMA.S_mo_457470.closest p q N := by
          unfold OMA.S_mo_457470.closest
          exact Finset.le_sup (f := fun b => p ^ Nat.log p (N / q ^ b) * q ^ b)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))

