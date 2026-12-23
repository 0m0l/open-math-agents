import OMAStatements.S_arxiv_2309_05473
import Mathlib

open Real Filter Topology

namespace Sn2Lemmas

noncomputable def E (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) - ((n : ℝ) * Real.log n - n + 1 / 2 * Real.log (2 * π * n))

lemma E_tendsto : Tendsto E atTop (𝓝 0) := by
  have h := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hs : (√π) ≠ 0 := by positivity
  have h2 : Tendsto (fun n => Real.log (Stirling.stirlingSeq n)) atTop (𝓝 (Real.log (√π))) :=
    (Real.continuousAt_log hs).tendsto.comp h
  have h3 : Real.log (√π) = 1 / 2 * Real.log π := by
    rw [Real.log_sqrt Real.pi_pos.le]; ring
  have h4 : Tendsto (fun n => Real.log (Stirling.stirlingSeq n) - 1 / 2 * Real.log π) atTop
      (𝓝 0) := by
    have := h2.sub_const (1 / 2 * Real.log π)
    rw [h3, sub_self] at this
    exact this
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Stirling.log_stirlingSeq_formula, E]
  have e1 : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log n := Real.log_mul (by norm_num) hn'.ne'
  have e2 : Real.log (2 * π * (n : ℝ)) = Real.log 2 + Real.log π + Real.log n := by
    rw [Real.log_mul (by positivity) hn'.ne', Real.log_mul (by norm_num) Real.pi_pos.ne']
  have e3 : Real.log ((n : ℝ) / Real.exp 1) = Real.log n - 1 := by
    rw [Real.log_div hn'.ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [e1, e2, e3]; ring


lemma main_id {N : ℕ} (w : Fin N → ℕ) (hw : ∀ i, 0 < w i) (hN : 0 < N) (k : ℕ) (hk : 0 < k) :
    (((k : ℝ) * ∑ i, (w i : ℝ)) * Real.log ((k : ℝ) * ∑ i, (w i : ℝ)) - (k : ℝ) * ∑ i, (w i : ℝ)
        + 1 / 2 * Real.log (2 * π * ((k : ℝ) * ∑ i, (w i : ℝ))))
      - ∑ i, (((w i : ℝ) * k) * Real.log ((w i : ℝ) * k) - (w i : ℝ) * k
        + 1 / 2 * Real.log (2 * π * ((w i : ℝ) * k)))
    = OMA.S_arxiv_2309_05473.rhs w k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hwi : ∀ i, (0 : ℝ) < w i := fun i => by exact_mod_cast hw i
  have hA : (0 : ℝ) < ∑ i, (w i : ℝ) := by
    haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    exact Finset.sum_pos (fun i _ => hwi i) Finset.univ_nonempty
  set A : ℝ := ∑ i, (w i : ℝ) with hAdef
  have hterm : ∀ i, (((w i : ℝ) * k) * Real.log ((w i : ℝ) * k) - (w i : ℝ) * k
        + 1 / 2 * Real.log (2 * π * ((w i : ℝ) * k)))
      = (k : ℝ) * ((w i : ℝ) * Real.log (w i)) + (w i : ℝ) * (k * Real.log k) - (w i : ℝ) * k
        + 1 / 2 * (Real.log (2 * π) + Real.log k) + 1 / 2 * Real.log (w i) := by
    intro i
    have e1 : Real.log ((w i : ℝ) * k) = Real.log (w i) + Real.log k :=
      Real.log_mul (hwi i).ne' hk'.ne'
    have e2 : Real.log (2 * π * ((w i : ℝ) * k)) =
        Real.log (2 * π) + Real.log (w i) + Real.log k := by
      rw [Real.log_mul (by positivity) (mul_pos (hwi i) hk').ne', e1]; ring
    rw [e1, e2]; ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e1 : Real.log ((k : ℝ) * A) = Real.log k + Real.log A := Real.log_mul hk'.ne' hA.ne'
  have e2 : Real.log (2 * π * ((k : ℝ) * A)) = Real.log (2 * π) + Real.log k + Real.log A := by
    rw [Real.log_mul (by positivity) (mul_pos hk' hA).ne', e1]; ring
  rw [e1, e2, OMA.S_arxiv_2309_05473.rhs]
  have e3 : Real.log (k * A : ℝ) = Real.log k + Real.log A := e1
  simp only [← hAdef]
  have e4 : Real.log (2 * π) = Real.log 2 + Real.log π := Real.log_mul (by norm_num) Real.pi_pos.ne'
  rw [e3]
  field_simp
  ring


lemma key {N : ℕ} (w : Fin N → ℕ) (hw : ∀ i, 0 < w i) (hN : 0 < N) (k : ℕ) (hk : 0 < k) :
    Real.log (OMA.S_arxiv_2309_05473.c w (k * ∑ i, w i)) - OMA.S_arxiv_2309_05473.rhs w k
      = E (k * ∑ i, w i) - ∑ i, E (w i * k) := by
  have ha : 0 < ∑ i, w i := by
    haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    exact Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have mid := main_id w hw hN k hk
  rw [← mid]
  unfold OMA.S_arxiv_2309_05473.c
  rw [if_pos (dvd_mul_left _ _), Nat.mul_div_cancel k ha]
  rw [Real.log_div (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
      (Finset.prod_ne_zero_iff.2 (fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))),
    Real.log_prod (fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]
  simp only [E, Finset.sum_sub_distrib]
  push_cast
  ring_nf

lemma main_thm {N : ℕ} (w : Fin N → ℕ) (hw : ∀ i, 0 < w i) (hN : 0 < N) :
    Tendsto (fun k : ℕ => Real.log (OMA.S_arxiv_2309_05473.c w (k * ∑ i, w i))
      - OMA.S_arxiv_2309_05473.rhs w k) atTop (𝓝 0) := by
  have ha : 0 < ∑ i, w i := by
    haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    exact Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have h1 : Tendsto (fun k : ℕ => E (k * ∑ i, w i)) atTop (𝓝 0) := by
    refine E_tendsto.comp (tendsto_atTop_mono (fun k => ?_) tendsto_id)
    exact Nat.le_mul_of_pos_right k ha
  have h2 : Tendsto (fun k : ℕ => ∑ i, E (w i * k)) atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ => ∑ i, E (w i * k)) atTop (𝓝 (∑ _i : Fin N, (0 : ℝ))) := by
      refine tendsto_finsetSum _ (fun i _ => ?_)
      refine E_tendsto.comp (tendsto_atTop_mono (fun k => ?_) tendsto_id)
      exact Nat.le_mul_of_pos_left k (hw i)
    simpa using this
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (key w hw hN k hk).symm

end Sn2Lemmas

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_05473.main := by
  intro N w hN hw
  refine ⟨fun d hd => ?_, Sn2Lemmas.main_thm w hw hN⟩
  simp [OMA.S_arxiv_2309_05473.c, hd]
