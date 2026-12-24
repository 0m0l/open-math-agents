import OMAStatements.S_mo_476271
import Mathlib

namespace OMA_H_S
open Real Complex OMA.S_mo_476271

lemma fe (s : ℂ) (h1 : completedRiemannZeta (2 * s - 1) ≠ 0) (h2 : completedRiemannZeta (2 * s) ≠ 0) :
    phiSL2Z s * phiSL2Z (1 - s) = 1 := by
  unfold phiSL2Z
  have a : completedRiemannZeta (2 * (1 - s) - 1) = completedRiemannZeta (2 * s) := by
    rw [← completedRiemannZeta_one_sub (2*s)]; ring_nf
  have b : completedRiemannZeta (2 * (1 - s)) = completedRiemannZeta (2 * s - 1) := by
    rw [← completedRiemannZeta_one_sub (2*s-1)]; ring_nf
  rw [a, b]; field_simp

lemma cz (w : ℂ) (hw : 1 < w.re) : completedRiemannZeta w = Gammaℝ w * riemannZeta w := by
  have h0 : w ≠ 0 := by rintro rfl; simp at hw; linarith
  have hg : Gammaℝ w ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  rw [riemannZeta_def_of_ne_zero h0]; field_simp

lemma czne (w : ℂ) (hw : 1 < w.re) : completedRiemannZeta w ≠ 0 := by
  rw [cz w hw]
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos (by linarith)) (riemannZeta_ne_zero_of_one_lt_re hw)

lemma fac (s : ℂ) (hs : 1 < s.re) : phiSL2Z s =
        ((Real.sqrt Real.pi : ℝ) : ℂ) * (Complex.Gamma (s - 1 / 2) / Complex.Gamma s) *
          (riemannZeta (2 * s - 1) / riemannZeta (2 * s)) := by
  have h1 : 1 < (2*s-1).re := by simp; linarith
  have h2 : 1 < (2*s).re := by simp; linarith
  unfold phiSL2Z
  rw [cz _ h1, cz _ h2, mul_div_mul_comm]
  congr 1
  rw [Gammaℝ_def, Gammaℝ_def]
  have e1 : (2*s-1)/2 = s - 1/2 := by ring
  have e2 : (2*s)/2 = s := by ring
  have e3 : -(2*s-1)/2 = -s + 1/2 := by ring
  have e4 : -(2*s)/2 = -s := by ring
  rw [e1,e2,e3,e4]
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsq : ((Real.sqrt Real.pi : ℝ) : ℂ) = (π:ℂ)^(1/2:ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; norm_num
  rw [hsq, cpow_add _ _ hp]
  have : (π:ℂ)^(-s) ≠ 0 := by simp [cpow_eq_zero_iff, hp]
  field_simp

lemma diff (s : ℂ) (hs : 1 < s.re) : DifferentiableAt ℂ phiSL2Z s ∧ phiSL2Z s ≠ 0 := by
  have h1 : 1 < (2*s-1).re := by simp; linarith
  have h2 : 1 < (2*s).re := by simp; linarith
  refine ⟨?_, div_ne_zero (czne _ h1) (czne _ h2)⟩
  have d : ∀ w : ℂ, 1 < w.re → DifferentiableAt ℂ completedRiemannZeta w := by
    intro w hw
    apply differentiableAt_completedZeta
    · rintro rfl; simp at hw; linarith
    · rintro rfl; simp at hw
  unfold phiSL2Z
  exact ((d _ h1).comp s (by fun_prop)).div ((d _ h2).comp s (by fun_prop)) (czne _ h2)

lemma dir (s : ℂ) (hs : 1 < s.re) :
      Summable (fun n : ℕ ↦ (n.totient : ℂ) / (n : ℂ) ^ (2 * s)) ∧
      riemannZeta (2 * s - 1) / riemannZeta (2 * s) =
        ∑' n : ℕ, (n.totient : ℂ) / (n : ℂ) ^ (2 * s) := by
  have h2 : 1 < (2*s).re := by simp; linarith
  have h1 : 1 < (2*s-1).re := by simp; linarith
  have hw0 : 2*s ≠ 0 := by intro h; rw [h] at h2; simp at h2; linarith
  let f : ℕ → ℂ := fun n => (n.totient : ℂ)
  have hsum : LSeriesSummable f (2*s) := by
    apply LSeriesSummable_of_le_const_mul_rpow (x := 2) (by simp; linarith)
    refine ⟨1, fun n _ => ?_⟩
    norm_num [f]
    exact_mod_cast Nat.totient_le n
  have hone : LSeriesSummable (fun _ => (1:ℂ)) (2*s) := by
    have := (LSeriesSummable_one_iff (s := 2*s)).2 h2
    exact this
  have term : ∀ n, LSeries.term f (2*s) n = (n.totient : ℂ) / (n : ℂ) ^ (2 * s) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero, f]
    · rw [LSeries.term_of_ne_zero hn]
  have S : Summable (fun n : ℕ ↦ (n.totient : ℂ) / (n : ℂ) ^ (2 * s)) :=
    hsum.congr term
  refine ⟨S, ?_⟩
  have hconv : LSeries (LSeries.convolution f (fun _ => (1:ℂ))) (2*s) = LSeries f (2*s) * LSeries (fun _ => (1:ℂ)) (2*s) :=
    LSeries_convolution' hsum hone
  have hc : LSeries (LSeries.convolution f (fun _ => (1:ℂ))) (2*s) = riemannZeta (2*s-1) := by
    rw [zeta_eq_tsum_one_div_nat_cpow h1]
    unfold LSeries
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · have : (2*s-1) ≠ 0 := by intro h; rw [h] at h1; simp at h1; linarith
      simp [LSeries.term_zero, this]
    · rw [LSeries.term_of_ne_zero hn, LSeries.convolution_def]
      have : ∑ p ∈ n.divisorsAntidiagonal, f p.1 * (1:ℂ) = (n:ℂ) := by
        simp only [mul_one]
        rw [Nat.sum_divisorsAntidiagonal (fun a _ => f a)]
        simp only [f]
        exact_mod_cast Nat.sum_totient n
      dsimp only
      rw [this, cpow_sub _ _ (Nat.cast_ne_zero.2 hn), cpow_one]
      field_simp
  have hz : LSeries (fun _ => (1:ℂ)) (2*s) = riemannZeta (2*s) :=
    LSeries_one_eq_riemannZeta h2
  rw [← hc, hconv, hz, mul_div_cancel_right₀ _ (riemannZeta_ne_zero_of_one_lt_re h2)]
  exact tsum_congr term

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_476271.main := by
  open OMA.S_mo_476271 Complex in
  refine ⟨OMA_H_S.fac, OMA_H_S.fe, OMA_H_S.diff, fun s hs => ⟨(OMA_H_S.dir s hs).1, (OMA_H_S.dir s hs).2, Nat.totient_one⟩, fun p hp => ⟨?_, ?_, fun h => by omega⟩⟩
  · intro s h1 h2 h3 h4
    have hp0 : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have e1 : (p:ℂ)^(2*(1-s)) = (p:ℂ)^(2-2*s) := by ring_nf
    have e2 : (1:ℂ)-(1-s) = s := by ring
    have a : (p:ℂ)^(2*s) = ((p:ℂ)^s)^2 := by
      rw [sq, ← cpow_add _ _ hp0]; ring_nf
    have b : (p:ℂ)^(1-s) = p / (p:ℂ)^s := by
      rw [cpow_sub _ _ hp0, cpow_one]
    have c : (p:ℂ)^(2-2*s) = (p:ℂ)^2 / ((p:ℂ)^s)^2 := by
      rw [cpow_sub _ _ hp0, a]; norm_num
    have hx : (p:ℂ)^s ≠ 0 := by simp [cpow_eq_zero_iff, hp0]
    have hf := OMA_H_S.fe s h1 h2
    have hf' : phiSL2Z (1-s) = (phiSL2Z s)⁻¹ := eq_inv_of_mul_eq_one_right hf
    have hne : phiSL2Z s ≠ 0 := left_ne_zero_of_mul_eq_one hf
    have m : PhiGamma0 p s * PhiGamma0 p (1 - s) = 1 := by
      unfold PhiGamma0
      rw [e1, e2, hf', b, c]
      rw [a] at h3 ⊢
      rw [c] at h4
      generalize (p:ℂ)^s = x at *
      have h5 : (p:ℂ)^2 - x^2 ≠ 0 := by
        intro h; apply h4; rw [sub_eq_zero.1 h]; field_simp; ring
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
    have d : (PhiGamma0 p s).det =
          phiSL2Z s ^ 2 * (((p : ℂ) ^ (2 - 2 * s) - 1) / ((p : ℂ) ^ (2 * s) - 1)) := by
      unfold PhiGamma0
      rw [Matrix.det_smul, Matrix.det_fin_two_of, Fintype.card_fin, b, c]
      rw [a] at h3 ⊢
      generalize (p:ℂ)^s = x at *
      field_simp
      ring
    refine ⟨m, d, ?_⟩
    rw [← Matrix.det_mul, m, Matrix.det_one]
  · intro s hs
    have hp0 : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have nrm : ∀ z : ℂ, ‖(p:ℂ)^z‖ = (p:ℝ)^z.re := fun z =>
      norm_natCast_cpow_of_pos hp.pos z
    have hq : ‖(p:ℂ)^(-2*s)‖ < 1 := by
      rw [nrm]; apply Real.rpow_lt_one_of_one_lt_of_neg hp1; simp; linarith
    refine ⟨?_, ?_⟩
    · have t : ∀ k : ℕ, (p : ℂ) ^ (-2 * ((k + 1 : ℕ) : ℂ) * s) = (p:ℂ)^(-2*s) * ((p:ℂ)^(-2*s))^k := by
        intro k
        rw [← pow_succ', ← cpow_nat_mul]; congr 1; push_cast; ring
      rw [tsum_congr t, tsum_mul_left, tsum_geometric_of_norm_lt_one hq]
      have a : (p:ℂ)^(-2*s) = ((p:ℂ)^(2*s))⁻¹ := by rw [← cpow_neg]; ring_nf
      have c : (p:ℂ)^(2-2*s) = (p:ℂ)^2 / (p:ℂ)^(2*s) := by
        rw [cpow_sub _ _ hp0]; norm_num
      have hx : (p:ℂ)^(2*s) ≠ 0 := by simp [cpow_eq_zero_iff, hp0]
      have h1 : (p:ℂ)^(2*s) - 1 ≠ 0 := by
        intro h
        rw [a, sub_eq_zero.1 h] at hq; simp at hq
      rw [a, c]
      generalize (p:ℂ)^(2*s) = x at *
      field_simp
    · rw [nrm, nrm]
      apply Real.rpow_lt_rpow_of_exponent_lt hp1
      simp; linarith
