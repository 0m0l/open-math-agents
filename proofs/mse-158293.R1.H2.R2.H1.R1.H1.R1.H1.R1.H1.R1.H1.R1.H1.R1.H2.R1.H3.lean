import OMAReductions.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3

open Finset OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

private abbrev Residue (n : ℕ) := ZMod (2 ^ (n + 1))

private def half (n : ℕ) : Residue n := ((2 ^ n : ℕ) : Residue n)

private def contrast (n : ℕ) (w : Residue n → ℝ) (r : Residue n) : ℝ :=
  w r + w (-r) - w (r + half n) - w (-r + half n)

private noncomputable def wave (n q : ℕ) (r : Residue n) : ℝ :=
  Real.cos (2 * Real.pi * (q : ℝ) * (r.val : ℝ) / (2 : ℝ) ^ (n + 1))

private lemma wave_neg (n q : ℕ) (r : Residue n) : wave n q (-r) = wave n q r := by
  unfold wave
  rw [ZMod.neg_val']
  have hM : (2 ^ (n + 1) : ℕ) ≠ 0 := by positivity
  have hmod := cos_nat_mod (2 ^ (n + 1)) q (2 ^ (n + 1) - r.val) hM
  push_cast at hmod
  rw [hmod, Nat.cast_sub (Nat.le_of_lt r.val_lt)]
  push_cast
  have hpos : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  rw [show
    2 * Real.pi * (q : ℝ) * ((2 : ℝ) ^ (n + 1) - r.val) / (2 : ℝ) ^ (n + 1) =
      (q : ℝ) * (2 * Real.pi) -
        2 * Real.pi * (q : ℝ) * (r.val : ℝ) / (2 : ℝ) ^ (n + 1) by
    field_simp]
  exact Real.cos_nat_mul_two_pi_sub _ _

private lemma wave_half (n q : ℕ) (r : Residue n) (hq : q % 2 = 1) :
    wave n q (r + half n) = -wave n q r := by
  unfold wave
  have hval : (half n).val = 2 ^ n := half_val n
  rw [ZMod.val_add, hval]
  have hM : (2 ^ (n + 1) : ℕ) ≠ 0 := by positivity
  have hmod := cos_nat_mod (2 ^ (n + 1)) q (r.val + 2 ^ n) hM
  push_cast at hmod
  rw [hmod]
  have hn : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hang :
      2 * Real.pi * (q : ℝ) * ((r.val : ℝ) + 2 ^ n) / (2 : ℝ) ^ (n + 1) =
        2 * Real.pi * (q : ℝ) * (r.val : ℝ) / (2 : ℝ) ^ (n + 1) + (q : ℝ) * Real.pi := by
    simp only [pow_succ (2 : ℝ) n]
    field_simp
  rw [hang, Real.cos_add_nat_mul_pi]
  rcases (Nat.odd_iff.mpr hq) with ⟨j, rfl⟩
  simp [pow_add, pow_mul]

theorem projection_fact : H3 := by
  change ∀ (n q : ℕ) (w : Residue n → ℝ), q % 2 = 1 →
    (∑ r : Residue n, contrast n w r * wave n q r) = 4 * ∑ r : Residue n, w r * wave n q r
  intro n q w hq
  let a (r : Residue n) := w r * wave n q r
  have hreflect : (∑ r : Residue n, w (-r) * wave n q r) = ∑ r, a r := by
    have h := Equiv.sum_comp (Equiv.neg (Residue n)) a
    change (∑ r : Residue n, w (-r) * wave n q (-r)) = _ at h
    simpa only [wave_neg] using h
  have hshift : (∑ r : Residue n, w (r + half n) * wave n q r) = -(∑ r, a r) := by
    have h := Equiv.sum_comp (Equiv.addRight (half n)) a
    change (∑ r : Residue n, w (r + half n) * wave n q (r + half n)) = _ at h
    simpa only [wave_half n q _ hq, mul_neg, sum_neg_distrib, neg_neg] using congrArg Neg.neg h
  have hboth : (∑ r : Residue n, w (-r + half n) * wave n q r) = -(∑ r, a r) := by
    have h := Equiv.sum_comp ((Equiv.neg (Residue n)).trans (Equiv.addRight (half n))) a
    change (∑ r : Residue n, w (-r + half n) * wave n q (-r + half n)) = _ at h
    simpa only [wave_half n q _ hq, wave_neg, mul_neg, sum_neg_distrib, neg_neg] using
      congrArg Neg.neg h
  change (∑ r : Residue n, contrast n w r * wave n q r) = 4 * ∑ r, a r
  simp only [contrast, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, hreflect, hshift, hboth]
  change (∑ r, a r) + (∑ r, a r) - -(∑ r, a r) - -(∑ r, a r) = _
  ring

end OMA.P_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 :=
  OMA.P_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3.projection_fact
