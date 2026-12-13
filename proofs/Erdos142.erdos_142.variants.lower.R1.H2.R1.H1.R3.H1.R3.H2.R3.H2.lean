import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R3_H2_R3
import Mathlib

/-! Keep the merged proof's colouring of the twelve residues. Pair the colours
of the quotient and the remainder using `finProdFinEquiv`. -/

private def low : Fin 12 → Fin 3 := ![0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2]

private theorem low_spec : ∀ r t : Fin 12,
    low r = low (r + t) → low (r + t) = low (r + 2 * t) → t = 0 := by decide

private def residue (n : ℕ) : Fin 12 := ⟨n % 12, by omega⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R3_H2_R3.H2 := by
  intro k
  induction k with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨fun a => finProdFinEquiv (c (a / 12), low (residue a)), ?_⟩
    intro a t h₁ h₂
    have e₁ := finProdFinEquiv.injective h₁
    have e₂ := finProdFinEquiv.injective h₂
    have ha : residue (a + t) = residue a + residue t := Fin.ext (Nat.add_mod a t 12)
    have hb : residue (a + 2 * t) = residue a + 2 * residue t := by
      apply Fin.ext
      change (a + 2 * t) % 12 = (a % 12 + (2 * (t % 12)) % 12) % 12
      omega
    have h := low_spec (residue a) (residue t)
      (ha ▸ congrArg Prod.snd e₁) (ha ▸ hb ▸ congrArg Prod.snd e₂)
    have ht : t % 12 = 0 := congrArg Fin.val h
    obtain ⟨s, rfl⟩ := Nat.dvd_of_mod_eq_zero ht
    have h₁ := congrArg Prod.fst e₁
    have h₂ := congrArg Prod.fst e₂
    rw [show (a + 12 * s) / 12 = a / 12 + s by omega] at h₁ h₂
    rw [show (a + 2 * (12 * s)) / 12 = a / 12 + 2 * s by omega] at h₂
    simpa [pow_succ, mul_comm] using Nat.mul_dvd_mul_left 12 (hc (a / 12) s h₁ h₂)
