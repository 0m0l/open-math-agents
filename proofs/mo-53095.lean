import OMAStatements.S_mo_53095
import Mathlib.NumberTheory.LSeries.Dirichlet

namespace OMA.S_mo_53095

open scoped BigOperators
open Complex Filter Finset Set

private noncomputable def fullGrid {d : ℕ} (h : Fin d → ℤ) (q : ℕ) : ℂ :=
  if q = 0 then 0 else ∑ a : Grid d q, phase h a

private theorem dvd_gridGcd {d q b : ℕ} (a : Grid d q) :
    b ∣ gridGcd a ↔ b ∣ q ∧ ∀ i, b ∣ (a i).val := by
  simp [gridGcd, Nat.dvd_gcd_iff, Finset.dvd_gcd_iff]

private def scaleGrid {d q b m : ℕ} (hqm : q = b * m) (hb : 0 < b)
    (a : Grid d m) : Grid d q := fun i ↦
  ⟨b * (a i).val, by
    rw [hqm]
    exact Nat.mul_lt_mul_of_pos_left (a i).isLt hb⟩

private theorem gridGcd_scale {d q b m : ℕ} (hqm : q = b * m) (hb : 0 < b)
    (a : Grid d m) : gridGcd (scaleGrid hqm hb a) = b * gridGcd a := by
  unfold gridGcd
  simp only [scaleGrid, Finset.gcd_mul_left, normalize_eq]
  exact hqm.symm ▸ Nat.gcd_mul_left b m (Finset.univ.gcd fun i ↦ (a i).val)

private theorem phase_scale {d q b m : ℕ} (hqm : q = b * m)
    (hb : 0 < b) (hm : 0 < m) (h : Fin d → ℤ) (a : Grid d m) :
    phase h (scaleGrid hqm hb a) = phase h a := by
  unfold phase
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hb' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hq' : (q : ℂ) = (b : ℂ) * (m : ℂ) := by exact_mod_cast hqm
  apply congrArg fun z : ℂ ↦ Complex.exp (2 * (Real.pi : ℂ) * I * z)
  simp only [scaleGrid, hq', Nat.cast_mul]
  field_simp

private theorem sum_gcd_fiber {d q b : ℕ} (h : Fin d → ℤ)
    (hq : q ≠ 0) (hbq : b ∣ q) :
    (∑ a ∈ (univ : Finset (Grid d q)).filter (fun a ↦ gridGcd a = b), phase h a) =
      discrepancy h (q / b) := by
  classical
  have hb : 0 < b := Nat.pos_of_ne_zero (fun hb ↦ hq (zero_dvd_iff.mp (hb ▸ hbq)))
  have hqm : q = b * (q / b) := (Nat.mul_div_cancel' hbq).symm
  have hm : 0 < q / b := Nat.pos_of_ne_zero fun hm ↦ hq (by simpa [hm] using hqm)
  rw [discrepancy, if_neg hm.ne', ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun a _ ↦ scaleGrid hqm hb a) ?_ ?_ ?_ ?_
  · intro a ha
    have ha' : gridGcd a = 1 := (Finset.mem_filter.mp ha).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (gridGcd_scale hqm hb a).trans ?_⟩
    rw [ha', Nat.mul_one]
  · intro a _ c _ hac
    funext i
    apply Fin.ext
    have hi := congrArg (fun u : Grid d q ↦ (u i).val) hac
    exact Nat.eq_of_mul_eq_mul_left hb hi
  · intro a ha
    have ha' : gridGcd a = b := (Finset.mem_filter.mp ha).2
    have hdvd : b ∣ gridGcd a := by rw [ha']
    have hdiv : ∀ i, b ∣ (a i).val := ((dvd_gridGcd a).mp hdvd).2
    let u : Grid d (q / b) := fun i ↦ ⟨(a i).val / b, by
      apply Nat.lt_of_mul_lt_mul_left (a := b)
      rw [Nat.mul_div_cancel' (hdiv i), ← hqm]
      exact (a i).isLt⟩
    have hu : scaleGrid hqm hb u = a := by
      funext i
      apply Fin.ext
      exact Nat.mul_div_cancel' (hdiv i)
    have hg : b * gridGcd u = b * 1 := calc
      b * gridGcd u = gridGcd (scaleGrid hqm hb u) := (gridGcd_scale hqm hb u).symm
      _ = gridGcd a := congrArg gridGcd hu
      _ = b := ha'
      _ = b * 1 := (Nat.mul_one b).symm
    have hu' : gridGcd u = 1 := Nat.eq_of_mul_eq_mul_left hb hg
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩, hu⟩
  · intro a _
    exact (phase_scale hqm hb hm h a).symm

/-- Splitting the full grid by the common divisor gives Dirichlet convolution with one. -/
private theorem fullGrid_eq_convolution {d : ℕ} (h : Fin d → ℤ) :
    fullGrid h = LSeries.convolution (1 : ℕ → ℂ) (discrepancy h) := by
  classical
  funext q
  rcases eq_or_ne q 0 with rfl | hq
  · simp [fullGrid]
  rw [fullGrid, if_neg hq, LSeries.convolution_def]
  change ∑ a : Grid d q, phase h a =
    ∑ p ∈ q.divisorsAntidiagonal, (1 : ℂ) * discrepancy h p.2
  rw [Nat.sum_divisorsAntidiagonal (fun _ y ↦ (1 : ℂ) * discrepancy h y)]
  calc
    ∑ a : Grid d q, phase h a =
        ∑ b ∈ q.divisors, ∑ a ∈ (univ : Finset (Grid d q)).filter
          (fun a ↦ gridGcd a = b), phase h a := by
      symm
      apply Finset.sum_fiberwise_of_maps_to
      intro a _
      exact Nat.mem_divisors.mpr ⟨((dvd_gridGcd a).mp dvd_rfl).1, hq⟩
    _ = ∑ b ∈ q.divisors, (1 : ℂ) * discrepancy h (q / b) := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      simpa only [one_mul] using sum_gcd_fiber h hq (Nat.dvd_of_mem_divisors hb)

private theorem exp_frequency_eq_one_iff {q : ℕ} (hq : q ≠ 0) (k : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * I * ((k : ℂ) / (q : ℂ))) = 1 ↔
      (q : ℤ) ∣ k := by
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero]
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have he : (k : ℂ) / (q : ℂ) = (j : ℂ) :=
      mul_left_cancel₀ hpi (hj.trans (mul_comm _ _))
    have he' := (div_eq_iff hq').mp he
    rw [mul_comm] at he'
    exact_mod_cast he'
  · rintro ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    push_cast
    field_simp

private theorem sum_phase_one_coordinate {q : ℕ} (hq : q ≠ 0) (k : ℤ)
    (hk : ¬ (q : ℤ) ∣ k) :
    (∑ a : Fin q, Complex.exp (2 * (Real.pi : ℂ) * I *
      ((k : ℂ) * (a.val : ℂ) / (q : ℂ)))) = 0 := by
  let w := Complex.exp (2 * (Real.pi : ℂ) * I * ((k : ℂ) / (q : ℂ)))
  have hw : w ≠ 1 := mt (exp_frequency_eq_one_iff hq k).mp hk
  have hwq : w ^ q = 1 := by
    unfold w
    rw [← Complex.exp_nat_mul]
    have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    rw [show (q : ℂ) * (2 * (Real.pi : ℂ) * I * ((k : ℂ) / (q : ℂ))) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * I) by field_simp]
    exact Complex.exp_int_mul_two_pi_mul_I k
  calc
    _ = ∑ a : Fin q, w ^ a.val := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    _ = ∑ a ∈ Finset.range q, w ^ a := Fin.sum_univ_eq_sum_range (fun a ↦ w ^ a) q
    _ = 0 := by
      have hh := geom_sum_mul w q
      rw [hwq, sub_self] at hh
      exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hw)

private theorem fullGrid_vanish {d q : ℕ} (h : Fin d → ℤ) (i : Fin d)
    (hq : q ≠ 0) (hi : ¬ (q : ℤ) ∣ h i) : fullGrid h q = 0 := by
  classical
  let f (j : Fin d) (a : Fin q) :=
    Complex.exp (2 * (Real.pi : ℂ) * I * ((h j : ℂ) * (a.val : ℂ) / (q : ℂ)))
  calc
    fullGrid h q = ∑ a : Grid d q, ∏ j, f j (a j) := if_neg hq
    _ = ∏ j, ∑ a, f j a := (Fintype.prod_sum (κ := fun _ : Fin d ↦ Fin q) f).symm
    _ = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sum_phase_one_coordinate hq (h i) hi)

private theorem fullGrid_one {d : ℕ} (h : Fin d → ℤ) : fullGrid h 1 = 1 := by
  have hphase (a : Grid d 1) : phase h a = 1 := by
    unfold phase
    apply Finset.prod_eq_one
    intro i _
    simp
  simp [fullGrid, hphase]

private theorem fullGrid_vanish_above {d q : ℕ} (h : Fin d → ℤ) (i : Fin d)
    (hi : h i ≠ 0) (hq : (h i).natAbs < q) : fullGrid h q = 0 := by
  apply fullGrid_vanish h i (by omega)
  intro hd
  have hh := Int.natAbs_dvd_natAbs.mpr hd
  have hn : 0 < (h i).natAbs := Int.natAbs_pos.mpr hi
  exact (not_le_of_gt hq) (Nat.le_of_dvd hn (by simpa using hh))

private theorem norm_phase {d q : ℕ} (h : Fin d → ℤ) (a : Grid d q) :
    ‖phase h a‖ = 1 := by
  unfold phase
  rw [norm_prod]
  rw [← Finset.prod_const_one (M := ℝ) (s := (univ : Finset (Fin d)))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Complex.norm_exp]
  have he : 2 * (Real.pi : ℂ) * I * ((h i : ℂ) * ((a i).val : ℂ) / (q : ℂ)) =
      (((2 * Real.pi * (h i : ℝ) * ((a i).val : ℝ) / (q : ℝ) : ℝ) : ℂ) * I) := by
    push_cast
    ring
  simp [he]

private theorem norm_discrepancy_le {d : ℕ} (h : Fin d → ℤ) (q : ℕ) :
    ‖discrepancy h q‖ ≤ (q : ℝ) ^ d := by
  classical
  unfold discrepancy
  split_ifs
  · simp
  calc
    _ ≤ ∑ a : Grid d q, ‖if gridGcd a = 1 then phase h a else 0‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Grid d q, (1 : ℝ) := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      split_ifs <;> simp [norm_phase]
    _ = (q : ℝ) ^ d := by simp

private theorem summable_discrepancy {d : ℕ} (h : Fin d → ℤ) {s : ℂ}
    (hs : (d : ℝ) + 1 < s.re) : LSeriesSummable (discrepancy h) s := by
  have hs' : 1 < (s - (d : ℂ)).re := by
    rw [Complex.sub_re, Complex.natCast_re]
    linarith
  have hh : Summable (fun q : ℕ ↦ ‖LSeries.term (1 : ℕ → ℂ) (s - (d : ℂ)) q‖) :=
    (LSeriesSummable_one_iff.mpr hs').norm
  rw [LSeriesSummable, ← summable_norm_iff]
  refine hh.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun q ↦ ?_
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  simp only [LSeries.norm_term_eq, if_neg hq, Pi.one_apply, norm_one,
    Complex.sub_re, Complex.natCast_re]
  have hpos : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  calc
    _ ≤ (q : ℝ) ^ d / (q : ℝ) ^ s.re :=
      div_le_div_of_nonneg_right (norm_discrepancy_le h q) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub hpos, one_div, ← Real.rpow_neg hpos.le]
      congr 1
      ring

private theorem dirichlet_product {d : ℕ} (h : Fin d → ℤ) {s : ℂ}
    (hs : (d : ℝ) + 1 < s.re) :
    riemannZeta s * LSeries (discrepancy h) s = LSeries (fullGrid h) s := by
  have hs' : 1 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) d]
  rw [fullGrid_eq_convolution, LSeries_convolution' (LSeriesSummable_one_iff.mpr hs')
    (summable_discrepancy h hs), LSeries_one_eq_riemannZeta hs']

/-- The full-grid Dirichlet series is a finite sum at every nonzero frequency. -/
private noncomputable def gridPolynomial {d : ℕ} (h : Fin d → ℤ) (i : Fin d) (s : ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 (h i).natAbs, fullGrid h q / (q : ℂ) ^ s

private theorem gridPolynomial_eq {d : ℕ} (h : Fin d → ℤ) (i : Fin d)
    (hi : h i ≠ 0) (s : ℂ) : LSeries (fullGrid h) s = gridPolynomial h i s := by
  unfold LSeries gridPolynomial
  rw [tsum_eq_sum (s := Finset.Icc 1 (h i).natAbs)]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq0 : q ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hq).1
    exact LSeries.term_of_ne_zero hq0 (fullGrid h) s
  · intro q hq
    rcases eq_or_ne q 0 with rfl | hq'
    · simp
    have hgt : (h i).natAbs < q := by
      simp only [Finset.mem_Icc, not_and] at hq
      exact lt_of_not_ge (hq (Nat.one_le_iff_ne_zero.mpr hq'))
    simp [LSeries.term_of_ne_zero hq', fullGrid_vanish_above h i hi hgt]

private theorem differentiable_gridPolynomial {d : ℕ} (h : Fin d → ℤ)
    (i : Fin d) : Differentiable ℂ (gridPolynomial h i) := by
  unfold gridPolynomial
  intro s
  refine DifferentiableAt.fun_sum fun q hq ↦ ?_
  have hq' : (q : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hq).1)
  exact (differentiableAt_const (fullGrid h q)).div (differentiableAt_id.const_cpow (.inl hq'))
    (Complex.cpow_ne_zero_iff.mpr (.inl hq'))

private def halfPlane : Set ℂ := {s | 1 / 2 < s.re}

private theorem halfPlane_open : IsOpen halfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem halfPlane_pos {s : ℂ} (hs : s ∈ halfPlane) : 0 < s.re :=
  lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hs

private noncomputable def regularizedZeta (s : ℂ) : ℂ :=
  ((s - 1) * (completedRiemannZeta₀ s - 1 / s) + 1) / Gammaℝ s

private theorem regularizedZeta_eq {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    regularizedZeta s = (s - 1) * riemannZeta s := by
  rw [regularizedZeta, riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq, ← mul_div_assoc]
  congr 1
  have h₁ : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp
  ring

private theorem regularizedZeta_one : regularizedZeta 1 = 1 := by
  simp [regularizedZeta]

private theorem differentiableAt_regularizedZeta {s : ℂ} (hs : s ∈ halfPlane) :
    DifferentiableAt ℂ regularizedZeta s := by
  unfold regularizedZeta
  simp only [div_eq_mul_inv]
  have hs0 := Complex.ne_zero_of_re_pos (halfPlane_pos hs)
  exact (((differentiableAt_id.sub_const 1).mul
    (differentiable_completedZeta₀.differentiableAt.sub
      ((differentiableAt_const (1 : ℂ)).mul (differentiableAt_id.inv hs0)))).add_const 1).mul
      differentiable_Gammaℝ_inv.differentiableAt

private theorem zeroFree_of_rh (hr : RiemannHypothesis) {s : ℂ}
    (hs : s ∈ halfPlane) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro hz
  have hnt : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    change (1 / 2 : ℝ) < (-2 * ((n : ℂ) + 1)).re at hs
    simp [Complex.mul_re, Complex.add_re, Complex.add_im] at hs
    linarith
  have hh : (1 / 2 : ℝ) < s.re := hs
  linarith [hr s hz hnt hs1]

private theorem rh_of_zeroFree
    (hf : ∀ s ∈ halfPlane, s ≠ 1 → riemannZeta s ≠ 0) : RiemannHypothesis := by
  intro s hz hnt hs1
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num [riemannZeta_zero] at hz
    have hg : Gammaℝ s ≠ 0 := by
      intro hh
      obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hh
      cases n with
      | zero => exact hs0 (by simpa using hn)
      | succ n =>
        exact hnt ⟨n, by simpa [Nat.cast_succ, neg_mul] using hn⟩
    have hc : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs0] at hz
      exact (div_eq_zero_iff.mp hz).resolve_right hg
    have hsub : (1 - s) ∈ halfPlane := by
      change (1 / 2 : ℝ) < (1 - s).re
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have hsub1 : 1 - s ≠ 1 := fun he ↦ hs0 (sub_eq_self.mp he)
    apply hf (1 - s) hsub hsub1
    rw [riemannZeta_def_of_ne_zero (Complex.ne_zero_of_re_pos (halfPlane_pos hsub)),
      completedRiemannZeta_one_sub, hc, zero_div]
  · exact heq
  · exact (hf s hgt hs1 hz).elim

private theorem continuation_of_rh (hr : RiemannHypothesis) {d : ℕ}
    (h : Fin d → ℤ) (hh : h ≠ 0) : HasContinuation h := by
  obtain ⟨i, hi⟩ : ∃ i, h i ≠ 0 := by
    by_contra! hn
    exact hh (funext hn)
  have hnz : ∀ s ∈ halfPlane, regularizedZeta s ≠ 0 := by
    intro s hs
    by_cases h₁ : s = 1
    · simp [h₁, regularizedZeta_one]
    · rw [regularizedZeta_eq (Complex.ne_zero_of_re_pos (halfPlane_pos hs)) h₁]
      exact mul_ne_zero (sub_ne_zero.mpr h₁) (zeroFree_of_rh hr hs h₁)
  refine ⟨fun s ↦ (s - 1) * gridPolynomial h i s / regularizedZeta s, ?_, ?_⟩
  · intro s hs
    exact (((differentiableAt_id.sub_const 1).mul
      (differentiable_gridPolynomial h i).differentiableAt).div
      (differentiableAt_regularizedZeta hs) (hnz s hs)).differentiableWithinAt
  · intro s hs
    change (d : ℝ) + 1 < s.re at hs
    have hs' : 1 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hs0 := Complex.ne_zero_of_one_lt_re hs'
    have hs1 : s ≠ 1 := by
      rintro rfl
      simp at hs'
    change (s - 1) * gridPolynomial h i s / regularizedZeta s = LSeries (discrepancy h) s
    rw [regularizedZeta_eq hs0 hs1, ← gridPolynomial_eq h i hi, ← dirichlet_product h hs]
    apply (div_eq_iff (mul_ne_zero (sub_ne_zero.mpr hs1)
      (riemannZeta_ne_zero_of_one_lt_re hs'))).2
    ring

/-- A mode with a unit coordinate has just the denominator-one term in the full-grid series. -/
private theorem fullGrid_eq_delta {d : ℕ} (h : Fin d → ℤ) (i : Fin d)
    (hi : h i = 1) : fullGrid h = LSeries.delta := by
  funext q
  rcases eq_or_ne q 0 with rfl | hq
  · simp [fullGrid, LSeries.delta]
  rcases eq_or_ne q 1 with rfl | hq'
  · simp [fullGrid_one, LSeries.delta]
  rw [LSeries.delta, if_neg hq']
  exact fullGrid_vanish_above h i (by simp [hi]) (by simp [hi]; omega)

private theorem rh_of_unit_continuation {d : ℕ} (h : Fin d → ℤ) (i : Fin d)
    (hi : h i = 1) (hc : HasContinuation h) : RiemannHypothesis := by
  obtain ⟨F, hF, hEq⟩ := hc
  have hZ : DifferentiableOn ℂ regularizedZeta halfPlane :=
    fun _ hs ↦ (differentiableAt_regularizedZeta hs).differentiableWithinAt
  have hdiff : DifferentiableOn ℂ (fun s ↦ regularizedZeta s * F s) halfPlane :=
    hZ.mul hF
  have hdiff' : DifferentiableOn ℂ (fun s : ℂ ↦ s - 1) halfPlane :=
    (differentiable_id.sub_const 1).differentiableOn
  let center : ℂ := (d : ℂ) + 2
  have hcenter : center ∈ halfPlane := by
    change (1 / 2 : ℝ) < center.re
    simp [center]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hlocal : (fun s ↦ regularizedZeta s * F s) =ᶠ[nhds center] (fun s : ℂ ↦ s - 1) := by
    have hcenter' : (d : ℝ) + 1 < center.re := by simp [center]
    have hU : IsOpen {s : ℂ | (d : ℝ) + 1 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hU.mem_nhds hcenter'] with s hs
    change (d : ℝ) + 1 < s.re at hs
    have hs' : 1 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hs0 := Complex.ne_zero_of_one_lt_re hs'
    have hs1 : s ≠ 1 := by
      rintro rfl
      simp at hs'
    rw [regularizedZeta_eq hs0 hs1, hEq hs, mul_assoc, dirichlet_product h hs,
      fullGrid_eq_delta h i hi, LSeries_delta, Pi.one_apply, mul_one]
  have hglobal := (hdiff.analyticOnNhd halfPlane_open).eqOn_of_preconnected_of_eventuallyEq
    (hdiff'.analyticOnNhd halfPlane_open)
    (convex_halfSpace_re_gt (1 / 2)).isPreconnected hcenter hlocal
  apply rh_of_zeroFree
  intro s hs hs1 hz
  have he := hglobal hs
  change regularizedZeta s * F s = s - 1 at he
  rw [regularizedZeta_eq (Complex.ne_zero_of_re_pos (halfPlane_pos hs)) hs1,
    hz, mul_zero, zero_mul] at he
  exact hs1 (sub_eq_zero.mp he.symm)

end OMA.S_mo_53095

open OMA.S_mo_53095 in
theorem OMA.solution : type_of% @OMA.S_mo_53095.main := by
  intro d hd
  constructor
  · intro hr h hh
    exact continuation_of_rh hr h hh
  · intro H
    let i : Fin d := ⟨0, by omega⟩
    let h : Fin d → ℤ := fun _ ↦ 1
    have hh : h ≠ 0 := by
      intro he
      have hc := congrFun he i
      norm_num [h] at hc
    exact rh_of_unit_continuation h i rfl (H h hh)
