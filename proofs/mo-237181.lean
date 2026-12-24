import OMAStatements.S_mo_237181
import Mathlib

open MeasureTheory Set

private lemma volume_weightedBox {n : ℕ} (w : Fin n → ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume (OMA.S_mo_237181.weightedBox w r) =
      ENNReal.ofReal ((2 : ℝ) ^ n * r ^ (∑ i, w i)) := by
  have hset : OMA.S_mo_237181.weightedBox w r =
      Set.univ.pi (fun i => Set.Icc (-(r ^ w i)) (r ^ w i)) := by
    ext y
    simp [OMA.S_mo_237181.weightedBox, abs_le, Pi.le_def, forall_and]
  rw [hset, MeasureTheory.volume_pi_pi]
  have hterm : ∀ i : Fin n,
      volume (Set.Icc (-(r ^ w i)) (r ^ w i)) = ENNReal.ofReal (2 * r ^ w i) := by
    intro i
    rw [Real.volume_Icc]
    congr 1
    ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]

theorem OMA.solution : type_of% @OMA.S_mo_237181.main := by
  intro n w B a A ε ha hA hε hsub1 hsub2
  constructor
  · calc
      ENNReal.ofReal ((2 : ℝ) ^ n * a ^ (∑ i, w i) * ε ^ (∑ i, w i))
        = ENNReal.ofReal ((2 : ℝ) ^ n * (a * ε) ^ (∑ i, w i)) := by
            rw [mul_pow, mul_assoc]
      _ = volume (OMA.S_mo_237181.weightedBox w (a * ε)) :=
            (volume_weightedBox w (mul_nonneg ha hε)).symm
      _ ≤ volume B := measure_mono hsub1
  · calc
      volume B
        ≤ volume (OMA.S_mo_237181.weightedBox w (A * ε)) := measure_mono hsub2
      _ = ENNReal.ofReal ((2 : ℝ) ^ n * (A * ε) ^ (∑ i, w i)) :=
            volume_weightedBox w (mul_nonneg hA hε)
      _ = ENNReal.ofReal ((2 : ℝ) ^ n * A ^ (∑ i, w i) * ε ^ (∑ i, w i)) := by
            rw [mul_pow, mul_assoc]
