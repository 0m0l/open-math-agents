import OMAStatements.S_mo_94003
import Mathlib

section
open OMA.S_mo_94003 Function

private lemma hP {n : ℕ} {ε : ℝ} (hε : 0 < ε) (y : Fin n → ℝ) : 0 < ε ^ 2 + normSq n y := by
  unfold normSq; positivity

private lemma hR {n : ℕ} {ε : ℝ} (hε : 0 < ε) (p : ℝ) (j : Fin n) (x : Fin n → ℝ) :
    HasDerivAt (fun s => (ε ^ 2 + normSq n (update x j s)) ^ p)
      (2 * x j * p * (ε ^ 2 + normSq n x) ^ (p - 1)) (x j) := by
  have h : HasDerivAt (fun s => ε ^ 2 + normSq n (update x j s)) (2 * x j) (x j) :=
    ((HasDerivAt.fun_sum fun k _ =>
      (hasDerivAt_pi.1 (hasDerivAt_update x j (x j)) k).pow 2).const_add _).congr_deriv
        (by simp [Pi.single_apply])
  simpa using h.rpow_const (p := p) (.inl (hP hε _).ne')

private lemma hB {n : ℕ} {ε : ℝ} (hε : 0 < ε) (j : Fin n) :
    pDeriv n j (bubble n ε) = fun y => -((n : ℝ) - 2) * ε ^ (((n : ℝ) - 2) / 2) *
      (y j * (ε ^ 2 + normSq n y) ^ (-((n : ℝ) / 2))) := by
  ext y
  rw [pDeriv, show (fun s => bubble n ε (update y j s)) = fun s => ε ^ (((n : ℝ) - 2) / 2) *
      (ε ^ 2 + normSq n (update y j s)) ^ (-(((n : ℝ) - 2) / 2)) from funext fun s => by
    rw [bubble, Real.div_rpow hε.le (hP hε _).le, div_eq_mul_inv, ← Real.rpow_neg (hP hε _).le]]
  exact ((hR hε _ j y).const_mul _).deriv.trans (by
    rw [show -(((n : ℝ) - 2) / 2) - 1 = -((n : ℝ) / 2) by ring]; ring)

theorem OMA.solution : type_of% @OMA.S_mo_94003.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n lam E S V hn hlam
    have : (3 : ℝ) ≤ n := mod_cast hn
    have : (n : ℝ) - 2 ≠ 0 := by linarith
    have : (n : ℝ) ≠ 0 := by linarith
    refine ⟨by field_simp; ring, by field_simp, ?_, ?_, fun hV => by
      rw [Real.mul_rpow (by positivity) hV.le, ← Real.rpow_mul hlam.le,
        show 2 * (n : ℝ) / (n - 2) * ((n - 2) / n) = 2 by field_simp, Real.rpow_two]
      field_simp⟩ <;>
    simp only [← Real.rpow_natCast, ← Real.rpow_mul hlam.le, ← Real.rpow_add hlam,
      Nat.cast_ofNat] <;>
    convert Real.rpow_zero lam using 2 <;> field_simp <;> ring
  · intro n φ u x hφ hu
    simp only [lap, pDeriv, update_idem, update_self, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hF := hφ.fun_comp (contDiff_update 2 x j)
    have hU := hu.fun_comp (contDiff_update 2 x j)
    have dF := hF.differentiable (by norm_num)
    have dU := hU.differentiable (by norm_num)
    simp only [fun t => deriv_fun_mul (dF t) (dU t)]
    exact (((hF.differentiable_deriv_two _).hasDerivAt.mul (dU _).hasDerivAt).add
      ((dF _).hasDerivAt.mul (hU.differentiable_deriv_two _).hasDerivAt)).deriv.trans
        (by simp only [update_eq_self]; ring)
  · intro n ε x hn hε
    have : (3 : ℝ) ≤ n := mod_cast hn
    have : (n : ℝ) - 2 ≠ 0 := by linarith
    set D := ε ^ 2 + normSq n x
    have hD : 0 < D := hP hε x
    have hpd2 : ∀ j, pDeriv n j (pDeriv n j (bubble n ε)) x =
        -((n : ℝ) - 2) * ε ^ (((n : ℝ) - 2) / 2) *
          (D ^ (-((n : ℝ) / 2)) - n * x j ^ 2 * D ^ (-((n : ℝ) / 2) - 1)) := by
      intro j
      rw [hB hε j, pDeriv]
      simp only [update_self]
      exact (((hasDerivAt_id' _).fun_mul (hR hε _ j x)).const_mul _).deriv.trans
        (by rw [update_eq_self]; ring)
    have hrhs : bubble n ε x ^ ((n + 2 : ℝ) / (n - 2)) =
        ε ^ (((n : ℝ) - 2) / 2) * ε ^ 2 * D ^ (-((n : ℝ) / 2) - 1) := by
      rw [bubble, ← Real.rpow_mul (div_pos hε hD).le, Real.div_rpow hε.le hD.le, div_eq_mul_inv,
        ← Real.rpow_neg hD.le, ← Real.rpow_two, ← Real.rpow_add hε]
      congr 2 <;> field_simp <;> ring
    have hcore : -lap n (bubble n ε) x = n * (n - 2) * bubble n ε x ^ ((n + 2 : ℝ) / (n - 2)) := by
      simp only [lap, hpd2]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, hrhs,
        Real.rpow_sub_one hD.ne']
      field_simp
      simp only [D, normSq]
      ring
    exact ⟨hcore, by rw [neg_mul_comm, hcore, yamabeC]; field_simp⟩
  · intro n Q S S0 S1 d φ hn hQ hφ hS0 hS1
    have : (3 : ℝ) ≤ n := mod_cast hn
    have hn2 : (0 : ℝ) < n - 2 := by linarith
    have := hn2.ne'
    have hc : 0 < yamabeC n := div_pos (by linarith) hn2
    have hz : 0 < 4 / ((n : ℝ) - 2) := div_pos (by norm_num) hn2
    rw [show ((n : ℝ) + 2) / (n - 2) = 4 / (n - 2) + 1 by field_simp; ring,
      Real.rpow_add_one hφ.ne', ← inv_div (4 : ℝ)]
    refine ⟨fun h => ⟨fun hd hS => ?_, fun hd hS => ?_⟩, fun hS => ?_⟩
    · have : S ≤ Q * φ ^ (4 / ((n : ℝ) - 2)) := by
        nlinarith [mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc.le) hd]
      rw [Real.le_rpow_inv_iff_of_pos hφ.le (div_nonneg hS1.le (by linarith)) hz,
        le_div_iff₀ (by linarith)]
      linarith
    · have : Q * φ ^ (4 / ((n : ℝ) - 2)) ≤ S := by
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hd]
      rw [Real.rpow_inv_le_iff_of_pos (div_nonneg hS0.le (by linarith)) hφ.le hz,
        div_le_iff₀ (by linarith)]
      linarith
    · rw [Real.eq_rpow_inv hφ.le (div_pos_of_neg_of_neg hS hQ).le hz.ne', eq_div_iff hQ.ne]
      exact ⟨fun h => mul_right_cancel₀ hφ.ne' (by linarith), fun h => by rw [← h]; ring⟩

end
