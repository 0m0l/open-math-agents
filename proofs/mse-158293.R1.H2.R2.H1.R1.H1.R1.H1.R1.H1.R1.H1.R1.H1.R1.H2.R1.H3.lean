import OMAReductions.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Proof of `mse-158293.R1.H2.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3`:
Reflection `r ↦ -r` leaves `wave n q r` invariant, and half-period translation `r ↦ r + half n`
negates `wave n q r` for every odd harmonic `q`. Splitting the sum of `contrast n w r * wave n q r`
into four terms and reindexing by the bijections `r ↦ -r`, `r ↦ r + half n`, and `r ↦ -r + half n`
yields `4 * ∑ r, w r * wave n q r`.
-/

namespace MSE158293H2R1H3

private def half (n : ℕ) : ZMod (2 ^ (n + 1)) := ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))

private noncomputable def wave (n q : ℕ) (r : ZMod (2 ^ (n + 1))) : ℝ :=
  Real.cos (2 * Real.pi * (q : ℝ) * (r.val : ℝ) / (2 : ℝ) ^ (n + 1))

private lemma half_add_half (n : ℕ) : half n + half n = 0 := by
  unfold half
  rw [← Nat.cast_add, ← two_mul, mul_comm, ← pow_succ]
  exact ZMod.natCast_self _

private lemma half_val (n : ℕ) : (half n).val = 2 ^ n := by
  unfold half
  apply ZMod.val_natCast_of_lt
  rw [pow_succ]
  have : 0 < 2 ^ n := by positivity
  omega

private lemma wave_neg (n q : ℕ) (r : ZMod (2 ^ (n + 1))) :
    wave n q (-r) = wave n q r := by
  unfold wave
  by_cases hr : r = 0
  · subst hr; simp
  · have hpos : NeZero (2 ^ (n + 1)) := ⟨by positivity⟩
    haveI : NeZero r := ⟨hr⟩
    have hval : (-r).val = 2 ^ (n + 1) - r.val := ZMod.val_neg_of_ne_zero r
    have hlt : r.val < 2 ^ (n + 1) := r.val_lt
    have hcast : ((-r).val : ℝ) = (2 : ℝ) ^ (n + 1) - (r.val : ℝ) := by
      rw [hval, Nat.cast_sub (le_of_lt hlt)]
      push_cast; rfl
    rw [hcast]
    have hpow : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    have harg : 2 * Real.pi * (q : ℝ) * ((2 : ℝ) ^ (n + 1) - (r.val : ℝ)) / (2 : ℝ) ^ (n + 1) =
        -(2 * Real.pi * (q : ℝ) * (r.val : ℝ) / (2 : ℝ) ^ (n + 1)) + (q : ℤ) * (2 * Real.pi) := by
      push_cast
      field_simp [hpow]
      ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]

private lemma wave_add_half (n q : ℕ) (hq : q % 2 = 1) (r : ZMod (2 ^ (n + 1))) :
    wave n q (r + half n) = -wave n q r := by
  unfold wave
  have hpos : NeZero (2 ^ (n + 1)) := ⟨by positivity⟩
  have hlt : r.val < 2 ^ (n + 1) := r.val_lt
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
  have hpow : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  obtain ⟨k, hk⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
  have hval_add : (r + half n).val = (r.val + 2 ^ n) % 2 ^ (n + 1) := by
    rw [ZMod.val_add, half_val]
  by_cases hcmp : r.val < 2 ^ n
  · have hv : (r + half n).val = r.val + 2 ^ n := by
      rw [hval_add, Nat.mod_eq_of_lt (by omega)]
    have hcast : ((r + half n).val : ℝ) = (r.val : ℝ) + (2 : ℝ) ^ n := by
      rw [hv]; push_cast; rfl
    rw [hcast]
    have harg : 2 * Real.pi * (q : ℝ) * ((r.val : ℝ) + (2 : ℝ) ^ n) / (2 : ℝ) ^ (n + 1) =
        (2 * Real.pi * (q : ℝ) * (r.val : ℝ) / (2 : ℝ) ^ (n + 1) + Real.pi) + ((k : ℤ) : ℝ) * (2 * Real.pi) := by
      have hqR : (q : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
      have h2R : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := pow_succ (2 : ℝ) n
      rw [hqR, h2R]
      push_cast
      field_simp
      ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
  · have hv : (r + half n).val = r.val - 2 ^ n := by
      rw [hval_add]
      have heq : r.val + 2 ^ n = (r.val - 2 ^ n) + 2 ^ (n + 1) := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hcast : ((r + half n).val : ℝ) = (r.val : ℝ) - (2 : ℝ) ^ n := by
      rw [hv, Nat.cast_sub (by omega)]
      push_cast; rfl
    rw [hcast]
    have harg : 2 * Real.pi * (q : ℝ) * ((r.val : ℝ) - (2 : ℝ) ^ n) / (2 : ℝ) ^ (n + 1) =
        (2 * Real.pi * (q : ℝ) * (r.val : ℝ) / (2 : ℝ) ^ (n + 1) - Real.pi) + ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      have hqR : (q : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
      have h2R : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := pow_succ (2 : ℝ) n
      rw [hqR, h2R]
      push_cast
      field_simp
      ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_sub_pi]

end MSE158293H2R1H3

theorem OMA.solution :
    OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro n q w hq
  dsimp only
  change (∑ r : ZMod (2 ^ (n + 1)),
      (w r + w (-r) - w (r + MSE158293H2R1H3.half n) - w (-r + MSE158293H2R1H3.half n)) *
        MSE158293H2R1H3.wave n q r) =
    4 * ∑ r : ZMod (2 ^ (n + 1)), w r * MSE158293H2R1H3.wave n q r
  have hsplit : ∀ r : ZMod (2 ^ (n + 1)),
      (w r + w (-r) - w (r + MSE158293H2R1H3.half n) - w (-r + MSE158293H2R1H3.half n)) *
        MSE158293H2R1H3.wave n q r =
      w r * MSE158293H2R1H3.wave n q r + w (-r) * MSE158293H2R1H3.wave n q r -
        w (r + MSE158293H2R1H3.half n) * MSE158293H2R1H3.wave n q r -
        w (-r + MSE158293H2R1H3.half n) * MSE158293H2R1H3.wave n q r := by
    intro r; ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  set S := ∑ r : ZMod (2 ^ (n + 1)), w r * MSE158293H2R1H3.wave n q r
  have h1 : ∑ r : ZMod (2 ^ (n + 1)), w (-r) * MSE158293H2R1H3.wave n q r = S := by
    have heq : ∀ r : ZMod (2 ^ (n + 1)),
        w (-r) * MSE158293H2R1H3.wave n q r = w (-r) * MSE158293H2R1H3.wave n q (-r) := by
      intro r; rw [MSE158293H2R1H3.wave_neg]
    simp_rw [heq]
    exact Equiv.sum_comp (Equiv.neg _) (fun t => w t * MSE158293H2R1H3.wave n q t)
  have h2 : ∑ r : ZMod (2 ^ (n + 1)),
      w (r + MSE158293H2R1H3.half n) * MSE158293H2R1H3.wave n q r = -S := by
    have heq : ∀ r : ZMod (2 ^ (n + 1)),
        w (r + MSE158293H2R1H3.half n) * MSE158293H2R1H3.wave n q r =
          -(w (r + MSE158293H2R1H3.half n) *
            MSE158293H2R1H3.wave n q (r + MSE158293H2R1H3.half n)) := by
      intro r; rw [MSE158293H2R1H3.wave_add_half n q hq r]; ring
    simp_rw [heq, Finset.sum_neg_distrib]
    congr 1
    exact Equiv.sum_comp (Equiv.addRight (MSE158293H2R1H3.half n))
      (fun t => w t * MSE158293H2R1H3.wave n q t)
  have h3 : ∑ r : ZMod (2 ^ (n + 1)),
      w (-r + MSE158293H2R1H3.half n) * MSE158293H2R1H3.wave n q r = -S := by
    have heq : ∀ r : ZMod (2 ^ (n + 1)),
        w (-r + MSE158293H2R1H3.half n) * MSE158293H2R1H3.wave n q r =
          -(w (-r + MSE158293H2R1H3.half n) *
            MSE158293H2R1H3.wave n q (-r + MSE158293H2R1H3.half n)) := by
      intro r
      rw [MSE158293H2R1H3.wave_add_half n q hq (-r), MSE158293H2R1H3.wave_neg]
      ring
    simp_rw [heq, Finset.sum_neg_distrib]
    congr 1
    let e : ZMod (2 ^ (n + 1)) ≃ ZMod (2 ^ (n + 1)) :=
      (Equiv.neg _).trans (Equiv.addRight (MSE158293H2R1H3.half n))
    exact Equiv.sum_comp e (fun t => w t * MSE158293H2R1H3.wave n q t)
  rw [h1, h2, h3]
  ring
