import OMAStatements.S_mo_94416
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_94416 MeasureTheory

namespace OMA.P_mo_94416

private lemma one_add_sum_sq_pos {n : ℕ} (g : Fin n → ℝ) :
    0 < 1 + ∑ k : Fin n, (g k) ^ 2 := by
  have hnn : 0 ≤ ∑ k : Fin n, (g k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  linarith

private lemma cauchy_schwarz_fin {n : ℕ} (v g : Fin n → ℝ) :
    (∑ i : Fin n, v i * g i) ^ 2 ≤ (∑ i : Fin n, (v i) ^ 2) * (∑ k : Fin n, (g k) ^ 2) := by
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (v i * g j - v j * g i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i : Fin n, ∑ j : Fin n, (v i * g j - v j * g i) ^ 2 =
      2 * ((∑ i : Fin n, (v i) ^ 2) * (∑ j : Fin n, (g j) ^ 2) -
        (∑ i : Fin n, v i * g i) ^ 2) := by
    have h1 : ∀ i j : Fin n, (v i * g j - v j * g i) ^ 2 =
        (v i) ^ 2 * (g j) ^ 2 + (v j) ^ 2 * (g i) ^ 2 - 2 * ((v i * g i) * (v j * g j)) := by
      intro i j; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

end OMA.P_mo_94416

theorem OMA.solution : type_of% @OMA.S_mo_94416.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n g
    set S : ℝ := ∑ k : Fin n, (g k) ^ 2
    have h1S : 0 < 1 + S := OMA.P_mo_94416.one_add_sum_sq_pos g
    have h1Sne : 1 + S ≠ 0 := ne_of_gt h1S
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [graphMetric, graphMetricInv, Matrix.of_apply]
      have hsplit : ∑ k : Fin n, ((if i = k then (1 : ℝ) else 0) + g i * g k) *
          ((if k = j then (1 : ℝ) else 0) - g k * g j / (1 + S)) =
          (∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) -
          (∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * (g k * g j / (1 + S))) +
          (∑ k : Fin n, (g i * g k) * (if k = j then (1 : ℝ) else 0)) -
          (∑ k : Fin n, (g i * g k) * (g k * g j / (1 + S))) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hsplit]
      have hs1 : ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) =
          if i = j then 1 else 0 := by
        simp
      have hs2 : ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * (g k * g j / (1 + S)) =
          g i * g j / (1 + S) := by
        simp [Finset.sum_ite_eq]
      have hs3 : ∑ k : Fin n, (g i * g k) * (if k = j then (1 : ℝ) else 0) = g i * g j := by
        simp [Finset.sum_ite_eq']
      have hs4 : ∑ k : Fin n, (g i * g k) * (g k * g j / (1 + S)) =
          (g i * g j / (1 + S)) * S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hs1, hs2, hs3, hs4]
      field_simp [h1Sne]
      ring
    · ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [graphMetric, graphMetricInv, Matrix.of_apply]
      have hsplit : ∑ k : Fin n, ((if i = k then (1 : ℝ) else 0) - g i * g k / (1 + S)) *
          ((if k = j then (1 : ℝ) else 0) + g k * g j) =
          (∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) +
          (∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * (g k * g j)) -
          (∑ k : Fin n, (g i * g k / (1 + S)) * (if k = j then (1 : ℝ) else 0)) -
          (∑ k : Fin n, (g i * g k / (1 + S)) * (g k * g j)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hsplit]
      have hs1 : ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) =
          if i = j then 1 else 0 := by
        simp
      have hs2 : ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * (g k * g j) = g i * g j := by
        simp [Finset.sum_ite_eq]
      have hs3 : ∑ k : Fin n, (g i * g k / (1 + S)) * (if k = j then (1 : ℝ) else 0) =
          g i * g j / (1 + S) := by
        simp [Finset.sum_ite_eq']
      have hs4 : ∑ k : Fin n, (g i * g k / (1 + S)) * (g k * g j) =
          (g i * g j / (1 + S)) * S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hs1, hs2, hs3, hs4]
      field_simp [h1Sne]
      ring
    · intro v
      have hquad : ∑ i : Fin n, ∑ j : Fin n, v i * graphMetricInv g i j * v j =
          (∑ i : Fin n, (v i) ^ 2) - (∑ i : Fin n, v i * g i) ^ 2 / (1 + S) := by
        simp only [graphMetricInv, Matrix.of_apply]
        change ∑ i : Fin n, ∑ j : Fin n,
          v i * ((if i = j then (1 : ℝ) else 0) - g i * g j / (1 + S)) * v j = _
        have h1 : ∀ i j : Fin n,
            v i * ((if i = j then (1 : ℝ) else 0) - g i * g j / (1 + S)) * v j =
            v i * (if i = j then (1 : ℝ) else 0) * v j -
              ((v i * g i) * (v j * g j)) / (1 + S) := by
          intro i j; ring
        simp_rw [h1, Finset.sum_sub_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp [Finset.sum_ite_eq, sq]
        · calc ∑ i : Fin n, ∑ j : Fin n, v i * g i * (v j * g j) / (1 + S)
              = ∑ i : Fin n, (∑ j : Fin n, (v i * g i) * (v j * g j)) / (1 + S) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [div_eq_mul_inv, Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => by ring
            _ = (∑ i : Fin n, (v i * g i) * (∑ j : Fin n, v j * g j)) / (1 + S) := by
                simp_rw [← Finset.mul_sum, div_eq_mul_inv]
                rw [← Finset.sum_mul]
            _ = (∑ i : Fin n, v i * g i) ^ 2 / (1 + S) := by
                rw [← Finset.sum_mul]
                ring
      rw [hquad]
      have hcs := OMA.P_mo_94416.cauchy_schwarz_fin v g
      have hdiv : (∑ i : Fin n, v i * g i) ^ 2 / (1 + S) ≤
          ((∑ i : Fin n, (v i) ^ 2) * S) / (1 + S) :=
        div_le_div_of_nonneg_right hcs (le_of_lt h1S)
      have heq : (∑ i : Fin n, (v i) ^ 2) - ((∑ i : Fin n, (v i) ^ 2) * S) / (1 + S) =
          (∑ i : Fin n, (v i) ^ 2) / (1 + S) := by
        field_simp [h1Sne]
        ring
      linarith
  · intro g
    rw [Matrix.det_fin_two]
    simp [graphMetric]
    ring
  · intro a b hab F w hw hFdiff hqdiff hFcont hF'cont hwcont hq'cont hFa hFb
    have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun s => F s * (deriv F s / w s))
          (deriv F x * (deriv F x / w x) + F x * deriv (fun s => deriv F s / w s) x) x := by
      intro x hx
      rw [huIcc] at hx
      exact (hFdiff x hx).hasDerivAt.mul (hqdiff x hx).hasDerivAt
    have hi1 : IntervalIntegrable (fun x => deriv F x * (deriv F x / w x)) volume a b := by
      have hc : ContinuousOn (fun x => deriv F x * (deriv F x / w x)) (Set.Icc a b) :=
        hF'cont.mul (hF'cont.div hwcont fun x hx => ne_of_gt (hw x hx))
      exact (huIcc ▸ hc).intervalIntegrable
    have hi2 : IntervalIntegrable (fun x => F x * deriv (fun s => deriv F s / w s) x) volume a b :=
      (huIcc ▸ (hFcont.mul hq'cont)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.add hi2)
    rw [hFb, hFa, zero_mul, zero_mul, sub_self] at hftc
    rw [intervalIntegral.integral_add hi1 hi2] at hftc
    have hsq : ∫ x in a..b, deriv F x * (deriv F x / w x) = ∫ x in a..b, (deriv F x) ^ 2 / w x := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      ring
    rw [hsq] at hftc
    have heq : ∫ x in a..b, F x * deriv (fun s => deriv F s / w s) x =
        -(∫ x in a..b, (deriv F x) ^ 2 / w x) := by linarith
    refine ⟨heq, ?_⟩
    rw [heq]
    have hnn : 0 ≤ ∫ x in a..b, (deriv F x) ^ 2 / w x :=
      intervalIntegral.integral_nonneg hab fun x hx =>
        div_nonneg (sq_nonneg _) (le_of_lt (hw x hx))
    linarith
  · intro E D hE0 hEnn hDnn hderiv t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hE0
    · have hcont : ContinuousOn E (Set.Icc 0 t) := fun s hs =>
        (hderiv s hs.1).continuousAt.continuousWithinAt
      have hd : ∀ s ∈ Set.Ioo 0 t, HasDerivAt E (-D s) s := fun s hs =>
        hderiv s (le_of_lt hs.1)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope E (fun s => -D s) ht_pos hcont hd
      have hDξ : 0 ≤ D ξ := hDnn ξ (le_of_lt hξ.1)
      have hle0 : (E t - E 0) / (t - 0) ≤ 0 := by linarith
      have hEt_le : E t ≤ 0 := by
        have := (div_le_iff₀ (sub_pos.mpr ht_pos)).mp hle0
        linarith
      linarith [hEnn t ht]
