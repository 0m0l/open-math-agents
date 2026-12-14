import OMAStatements.S_mo_35898
import Mathlib

open MeasureTheory
open scoped ENNReal

lemma mo35898_det (k : ℕ) (hk : 0 < k) (c : ℕ → Fin k → ℂ) (y : ℕ → ℂ) (e : ℕ → ℝ)
    (he0 : ∀ n, 0 ≤ e n) (hce : ∀ n, ∑ j, ‖c n j‖ ≤ 1 + e n)
    (hrec : ∀ n, y (n + k) + ∑ j, c n j * y (n + j) = 0) (S : ℝ)
    (hS : ∀ n, ∑ i ∈ Finset.range n, e i ≤ S) : ∃ B : ℝ, ∀ n, ‖y n‖ ≤ B := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let M : ℕ → ℝ := fun n => Finset.univ.sup' hne (fun j : Fin k => ‖y (n + j)‖)
  have hMle : ∀ n (j : Fin k), ‖y (n + j)‖ ≤ M n := fun n j =>
    Finset.le_sup' (fun j : Fin k => ‖y (n + j)‖) (Finset.mem_univ j)
  have hM0 : ∀ n, 0 ≤ M n := fun n => (norm_nonneg _).trans (hMle n ⟨0, hk⟩)
  have hstep : ∀ n, M (n + 1) ≤ (1 + e n) * M n := by
    intro n
    apply Finset.sup'_le
    intro j _
    have hMn := hM0 n
    have hen := he0 n
    by_cases hj : j.val + 1 < k
    · have := hMle n ⟨j.val + 1, hj⟩
      simp only at this
      rw [show n + 1 + (j : ℕ) = n + (j.val + 1) by ring]
      nlinarith
    · have hjk : j.val + 1 = k := by omega
      rw [show n + 1 + (j : ℕ) = n + k by omega]
      have hy : y (n + k) = -∑ i, c n i * y (n + i) := by
        linear_combination hrec n
      rw [hy, norm_neg]
      calc ‖∑ i, c n i * y (n + i)‖ ≤ ∑ i, ‖c n i * y (n + i)‖ := norm_sum_le _ _
        _ ≤ ∑ i, ‖c n i‖ * M n := by
          apply Finset.sum_le_sum
          intro i _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hMle n i) (norm_nonneg _)
        _ = (∑ i, ‖c n i‖) * M n := by rw [Finset.sum_mul]
        _ ≤ (1 + e n) * M n := mul_le_mul_of_nonneg_right (hce n) hMn
  have hind : ∀ n, M n ≤ M 0 * Real.exp (∑ i ∈ Finset.range n, e i) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Real.exp_add]
      have h1 := hstep n
      have h2 : 1 + e n ≤ Real.exp (e n) := by
        have := Real.add_one_le_exp (e n); linarith
      have h3 := hM0 n
      have h4 := hM0 0
      calc M (n + 1) ≤ (1 + e n) * M n := h1
        _ ≤ Real.exp (e n) * (M 0 * Real.exp (∑ i ∈ Finset.range n, e i)) := by
          apply mul_le_mul h2 ih h3 (Real.exp_pos _).le
        _ = _ := by ring
  refine ⟨M 0 * Real.exp S, fun n => ?_⟩
  have := hMle n ⟨0, hk⟩
  simp only [Nat.add_zero] at this
  calc ‖y n‖ ≤ M n := this
    _ ≤ M 0 * Real.exp (∑ i ∈ Finset.range n, e i) := hind n
    _ ≤ M 0 * Real.exp S := by
      apply mul_le_mul_of_nonneg_left _ (hM0 0)
      exact Real.exp_le_exp.2 (hS n)

theorem OMA.solution : type_of% @OMA.S_mo_35898.main := by
  intro Ω _ μ _ k hk c y hmeas hrec hsum
  have hmf : ∀ n, Measurable (fun ω =>
      ENNReal.ofReal (OMA.S_mo_35898.coefficientExcess (c ω n))) := by
    intro n
    unfold OMA.S_mo_35898.coefficientExcess
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.max measurable_const
    apply Measurable.sub_const
    apply Finset.measurable_sum
    intro j _
    exact (hmeas n j).norm
  have hint : ∫⁻ ω, ∑' n, ENNReal.ofReal (OMA.S_mo_35898.coefficientExcess (c ω n)) ∂μ < ∞ := by
    rw [lintegral_tsum (fun n => (hmf n).aemeasurable)]
    exact hsum
  have hfin := ae_lt_top (Measurable.tsum hmf) hint.ne
  filter_upwards [hrec, hfin] with ω h1 h2
  set e : ℕ → ℝ := fun n => OMA.S_mo_35898.coefficientExcess (c ω n) with he
  have he0 : ∀ n, 0 ≤ e n := fun n => le_max_left _ _
  refine mo35898_det k hk (c ω) (y ω) e he0 ?_ h1
    (∑' n, ENNReal.ofReal (e n)).toReal ?_
  · intro n
    have := le_max_right 0 ((∑ j, ‖c ω n j‖) - 1)
    simp only [he, OMA.S_mo_35898.coefficientExcess]
    linarith
  · intro n
    have h3 : ∑ i ∈ Finset.range n, e i = (∑ i ∈ Finset.range n, ENNReal.ofReal (e i)).toReal := by
      rw [ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)]
      exact Finset.sum_congr rfl (fun i _ => (ENNReal.toReal_ofReal (he0 i)).symm)
    rw [h3]
    exact ENNReal.toReal_mono h2.ne (ENNReal.sum_le_tsum _)
