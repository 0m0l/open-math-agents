import OMAStatements.S_mo_394633
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open scoped Nat Topology
open Filter Set MeasureTheory intervalIntegral
namespace MO394633Proof
noncomputable section

-- The binomial series follows from the differential equation for its partial sums.
private def rising (c : ℂ) (j : ℕ) : ℂ := (ascPochhammer ℂ j).eval c
private def coeff (c : ℂ) (j : ℕ) : ℂ := rising c j / (j ! : ℂ)
private lemma rising_succ (c : ℂ) (j : ℕ) :
    rising c (j+1) = rising c j * (c+j) := ascPochhammer_succ_eval j c
private lemma coeff_succ (c : ℂ) (j : ℕ) :
    coeff c (j+1) = coeff c j * (c+j) / (j+1 : ℂ) := by
  rw [coeff, rising_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, coeff, div_mul_eq_mul_div, div_div]
  rw [mul_comm ((j : ℂ) + 1)]
private lemma summable_rec (c : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (b : ℕ → ℂ) (hb : ∀ j : ℕ, b (j+1) = b j * (c+j) / (j+1 : ℂ)) :
    Summable (fun j : ℕ => ‖b j‖ * r ^ j) := by
  let q := (1+r)/2
  have hq : r < q := by dsimp [q]; linarith
  rcases exists_nat_gt ((r * ‖c‖) / (q-r)) with ⟨N, hN⟩
  apply summable_of_ratio_norm_eventually_le (r := q) (by dsimp [q]; linarith)
  filter_upwards [eventually_ge_atTop N] with j hj
  have hlarge : r * ‖c‖ ≤ (q-r) * (j : ℝ) :=
    by
      have hn : (N : ℝ) ≤ j := by exact_mod_cast hj
      nlinarith [(div_lt_iff₀ (sub_pos.mpr hq)).mp hN,
        mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hq.le)]
  have hratio : (‖c + (j : ℂ)‖ / ((j : ℝ)+1)) * r ≤ q := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hn : ‖c + (j : ℂ)‖ ≤ ‖c‖ + (j : ℝ) := by simpa using norm_add_le c (j : ℂ)
    have : 0 ≤ q := hr.trans hq.le
    nlinarith [mul_le_mul_of_nonneg_right hn hr]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    hb, norm_div, norm_mul, pow_succ]
  have hjnorm : ‖(j : ℂ)+1‖ = (j : ℝ)+1 := by
    simpa only [Nat.cast_succ] using Complex.norm_natCast (j+1)
  rw [hjnorm]
  calc
    ‖b j‖ * ‖c + (j : ℂ)‖ / ((j : ℝ)+1) * (r^j*r) =
        ((‖c + (j : ℂ)‖ / ((j : ℝ)+1)) * r) * (‖b j‖ * r^j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio (by positivity)
private def tailCoeff (c : ℂ) (j : ℕ) : ℂ := coeff c j * (c+j)
private lemma tail_rec (c : ℂ) (j : ℕ) :
    tailCoeff c (j+1) = tailCoeff c j * ((c+1)+j) / (j+1 : ℂ) := by
  rw [tailCoeff, coeff_succ, tailCoeff]
  push_cast
  ring
private def binSum (c w : ℂ) (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.range N, coeff c j * w^j
private def line (w : ℂ) (s : ℝ) : ℂ := (s : ℂ) * w
private def factor (c w : ℂ) (s : ℝ) : ℂ :=
  Complex.exp (c * Complex.log (1 - line w s))
private lemma line_deriv (w : ℂ) (s : ℝ) : HasDerivAt (line w) w s := by
  convert (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w using 1 <;> try rfl
  simp
private lemma slit_sub {w : ℂ} (hw : ‖w‖ < 1) : 1-w ∈ Complex.slitPlane := by
  simpa only [sub_eq_add_neg, norm_neg] using
    (Complex.mem_slitPlane_of_norm_lt_one (z := -w) (by simpa using hw))
private lemma factor_deriv (c w : ℂ) (s : ℝ) (hs : ‖line w s‖ < 1) :
    HasDerivAt (factor c w) (factor c w s * (c * (-w / (1-line w s)))) s := by
  have hd : HasDerivAt (fun x => 1-line w x) (-w) s := by
    convert (hasDerivAt_const s (1 : ℂ)).sub (line_deriv w s) using 1 <;> try rfl
    simp
  exact ((hd.clog_real (slit_sub hs)).const_mul c).cexp
private lemma bin_deriv (c w : ℂ) (s : ℝ) (hs : ‖line w s‖ < 1) (j : ℕ) :
    HasDerivAt (fun x => binSum c (line w x) (j+1) * factor c w x)
      (-(w * factor c w s / (1-line w s)) * (tailCoeff c j * line w s ^ j)) s := by
  have hn : 1-line w s ≠ 0 := Complex.slitPlane_ne_zero (slit_sub hs)
  induction j with
  | zero =>
    simpa [binSum, coeff, rising, tailCoeff, div_eq_mul_inv, mul_comm, mul_left_comm,
      mul_assoc] using factor_deriv c w s hs
  | succ j ih =>
    have ht := (((line_deriv w s).pow (j+1)).const_mul (coeff c (j+1))).mul (factor_deriv c w s hs)
    convert ih.add ht using 1 <;> try rfl
    · funext x
      rw [show j.succ + 1 = (j+1)+1 from rfl, binSum, Finset.sum_range_succ, ← binSum]
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
      ring
    · simp only [Pi.pow_apply, tailCoeff, Nat.add_sub_cancel, pow_succ (line w s) j,
        Nat.cast_add, Nat.cast_one]
      have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
      rw [coeff_succ]
      field_simp
      ring
private lemma binomial (c w : ℂ) (hw : ‖w‖ < 1) :
    HasSum (fun j : ℕ => coeff c j * w^j) (Complex.exp (-c * Complex.log (1-w))) := by
  have hnorm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖line w s‖ ≤ ‖w‖ := by
    rw [line, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    simpa using mul_le_mul_of_nonneg_right hs.2 (norm_nonneg w)
  let H := fun s => -(w * factor c w s / (1-line w s))
  have hc : ContinuousOn H (Icc (0 : ℝ) 1) := by
    have hf : ContinuousOn (factor c w) (Icc (0 : ℝ) 1) :=
      fun s hs => (factor_deriv c w s ((hnorm s hs).trans_lt hw)).continuousAt.continuousWithinAt
    exact ((continuousOn_const.mul hf).div (by unfold line; fun_prop)
      (fun s hs => Complex.slitPlane_ne_zero (slit_sub ((hnorm s hs).trans_lt hw)))).neg
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let d := fun j : ℕ => ‖tailCoeff c j‖ * ‖w‖^j
  have hd : Tendsto d atTop (𝓝 0) :=
    (summable_rec (c+1) ‖w‖ (norm_nonneg _) hw _ (tail_rec c)).tendsto_atTop_zero
  have herr (j : ℕ) : ‖binSum c w (j+1) * factor c w 1 - 1‖ ≤ B * d j := by
    have hI : (0 : ℝ) ≤ 1 := zero_le_one
    have ht : IntervalIntegrable (fun s => H s * (tailCoeff c j * line w s^j)) volume 0 1 :=
      (hc.mul (by unfold line; fun_prop)).intervalIntegrable_of_Icc hI
    have hf := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun s hs => bin_deriv c w s ((hnorm s (by simpa [uIcc_of_le hI] using hs)).trans_lt hw) j)
      ht
    have hzero : binSum c 0 (j+1) = 1 := by
      clear ht hf
      induction j with
      | zero => simp [binSum, coeff, rising]
      | succ j ih =>
        rw [show j.succ + 1 = (j+1)+1 from rfl, binSum, Finset.sum_range_succ, ← binSum, ih]
        simp
    have hB0 : 0 ≤ B := (norm_nonneg (H 0)).trans (hB 0 (by simp))
    calc
      _ = ‖∫ s in (0 : ℝ)..1, H s * (tailCoeff c j * line w s^j)‖ := by
        rw [hf]
        simp [line, factor, hzero]
      _ ≤ _ := by
        have h := norm_integral_le_of_norm_le_const (C := B * d j) (a := (0 : ℝ)) (b := 1)
          (f := fun s => H s * (tailCoeff c j * line w s^j)) (fun s hs => by
            have hs : s ∈ Icc (0 : ℝ) 1 := uIcc_of_le hI ▸ uIoc_subset_uIcc hs
            simp only [norm_mul, norm_pow]
            refine mul_le_mul (hB s hs) (by dsimp [d]; gcongr; exact hnorm s hs) (by positivity) hB0)
        simpa using h
  have hb : Summable (fun j : ℕ => coeff c j * w^j) := by
    apply Summable.of_norm
    simpa only [norm_mul, norm_pow] using summable_rec c ‖w‖ (norm_nonneg _) hw _ (coeff_succ c)
  have hlim := (hb.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).mul_const (factor c w 1)
  have hlim' : Tendsto (fun j : ℕ => binSum c w (j+1) * factor c w 1) atTop (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) herr (by simpa using hd.const_mul B)
  have he := tendsto_nhds_unique hlim hlim'
  change (∑' j : ℕ, coeff c j * w^j) * factor c w 1 = 1 at he
  apply (eq_div_iff (Complex.exp_ne_zero _)).mpr at he
  have heq : (∑' j : ℕ, coeff c j * w^j) = Complex.exp (-c * Complex.log (1-w)) := by
    simpa [factor, line, div_eq_mul_inv, ← Complex.exp_neg, neg_mul] using he
  exact heq ▸ hb.hasSum

-- Fourier orthogonality leaves the diagonal indexed by the nonnegative shift.
private def unit (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))
private lemma norm_unit (x : ℝ) : ‖unit x‖ = 1 := by simp [unit, Complex.norm_exp, Complex.mul_re]
private lemma unit_add (x y : ℝ) : unit (x+y) = unit x * unit y := by simp [unit, mul_add, Complex.exp_add]
private lemma unit_pow (x : ℝ) (j : ℕ) : unit x ^ j = unit (j*x) := by
  simp only [unit, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  ring
private def zeta (r x : ℝ) : ℂ := 1 - (r : ℂ) * unit x
private def fourier (a : ℂ) (n k r x : ℝ) : ℂ :=
  Complex.exp (-(a+(n : ℂ)) * Complex.log (zeta r x) -
    (a-(n : ℂ)) * Complex.log (zeta r (-x))) * unit (-(k*x))
private lemma integral_unit (m : ℤ) :
    (∫ x in (-Real.pi)..Real.pi, unit (m*x)) =
      if m = 0 then (2 * (Real.pi : ℂ)) else 0 := by
  split_ifs with hm
  · subst m
    simp [unit, two_mul]
  have hn : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hm)
  simp only [unit, Complex.ofReal_mul, Complex.ofReal_intCast, ← mul_assoc]
  rw [integral_exp_mul_complex hn]
  have he : Complex.exp ((Complex.I * (m : ℂ)) * (Real.pi : ℂ)) =
      Complex.exp ((Complex.I * (m : ℂ)) * ((-Real.pi : ℝ) : ℂ)) := by
    have hperiod := Complex.exp_int_mul_two_pi_mul_I m
    have hd : Complex.I * (m : ℂ) * (Real.pi : ℂ) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
          Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) := by push_cast; ring
    exact congrArg Complex.exp hd |>.trans (by rw [Complex.exp_add, hperiod, one_mul])
  rw [he, sub_self, zero_div]
private lemma rising_add (c : ℂ) (k l : ℕ) :
    rising c k * rising (c+k) l = rising c (k+l) := by
  simpa [rising, Polynomial.eval_mul, Polynomial.eval_comp] using
    congrArg (Polynomial.eval c) (ascPochhammer_mul ℂ k l)
private lemma rising_factorial (k l : ℕ) :
    (k ! : ℂ) * rising (1+k) l = ((k+l)! : ℂ) := by
  induction l with
  | zero => simp [rising]
  | succ l ih =>
    rw [rising_succ, ← mul_assoc, ih, show k+l.succ = (k+l)+1 from rfl,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_succ]
    push_cast
    ring
private lemma diagonal (a : ℂ) (n : ℤ) (k l : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    coeff (a+n) (l+k) * (Real.sqrt t : ℂ)^(l+k) *
      (coeff (a-n) l * (Real.sqrt t : ℂ)^l) =
    ((Real.sqrt t : ℂ)^k / (k ! : ℂ) * rising (a+n) k) *
      (ordinaryHypergeometricCoefficient (a-n) (a+n+k) (1+k) l * (t : ℂ)^l) := by
  have hfac := rising_factorial k l
  have hz : rising (1+(k : ℂ)) l ≠ 0 := by
    intro h
    rw [h, mul_zero] at hfac
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hfac.symm
  have hsq : (Real.sqrt t : ℂ)^2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt ht
  rw [show l+k = k+l by omega, coeff, coeff, ← rising_add, ← hfac, pow_add]
  change _ = _ * (((l ! : ℂ)⁻¹ * rising (a - (n : ℂ)) l *
    rising (a + (n : ℂ) + (k : ℂ)) l * (rising (1 + (k : ℂ)) l)⁻¹) * (t : ℂ)^l)
  rw [← hsq, pow_two, mul_pow]
  field_simp [Nat.factorial_ne_zero]
private lemma integral_diagonal (f : ℝ → ℂ) (b₁ b₂ : ℕ → ℂ) (k : ℕ)
    (hS : Summable (fun p : ℕ × ℕ => ‖b₁ p.1‖ * ‖b₂ p.2‖))
    (hf : ∀ x : ℝ, HasSum (fun p : ℕ × ℕ =>
      (b₁ p.1*b₂ p.2) * unit (((p.1 : ℝ)-p.2-k)*x)) (f x)) :
    (∫ x in (-Real.pi)..Real.pi, f x) =
      (2*(Real.pi : ℂ)) * ∑' l : ℕ, b₁ (l+k)*b₂ l := by
  classical
  let term (p : ℕ × ℕ) (x : ℝ) := (b₁ p.1*b₂ p.2) * unit (((p.1 : ℝ)-p.2-k)*x)
  have hsum : HasSum (fun p : ℕ × ℕ => ∫ x in (-Real.pi)..Real.pi, term p x)
      (∫ x in (-Real.pi)..Real.pi, f x) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun (p : ℕ × ℕ) _ => ‖b₁ p.1‖ * ‖b₂ p.2‖)
    · intro p
      apply Continuous.aestronglyMeasurable
      unfold term unit
      fun_prop
    · exact fun p => ae_of_all _ fun x _ => by simp [term, norm_unit]
    · exact ae_of_all _ fun _ _ => hS
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun x _ => hf x
  have hI (p : ℕ × ℕ) :
      (∫ x in (-Real.pi)..Real.pi, term p x) =
        if p.1 = p.2+k then (2*(Real.pi : ℂ))*(b₁ p.1*b₂ p.2) else 0 := by
    simp only [term, intervalIntegral.integral_const_mul]
    have hcast : ((p.1 : ℤ) - p.2 - k : ℤ) = 0 ↔ p.1 = p.2+k := by omega
    have he := integral_unit ((p.1 : ℤ)-p.2-k)
    simp only [Int.cast_sub, Int.cast_natCast, hcast] at he
    rw [he]
    split_ifs <;> simp [mul_comm]
  let S : Set (ℕ × ℕ) := {p | p.1 = p.2+k}
  let e : ℕ ≃ S :=
    { toFun := fun l => ⟨(l+k,l), rfl⟩
      invFun := fun p => p.1.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨j,l⟩, h⟩ => Subtype.ext (Prod.ext h.symm rfl) }
  rw [← hsum.tsum_eq]
  calc
    _ = ∑' p : ℕ × ℕ, S.indicator (fun p => (2*(Real.pi : ℂ))*(b₁ p.1*b₂ p.2)) p :=
      tsum_congr fun p => by rw [hI, indicator_apply]; rfl
    _ = ∑' p : S, (2*(Real.pi : ℂ))*(b₁ p.1.1*b₂ p.1.2) := (tsum_subtype S _).symm
    _ = ∑' l : ℕ, (2*(Real.pi : ℂ))*(b₁ (l+k)*b₂ l) := (e.tsum_eq _).symm
    _ = _ := tsum_mul_left
private lemma circle_sum (a : ℂ) (n : ℤ) (k : ℕ) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) :
    (∫ x in (-Real.pi)..Real.pi, fourier a n k r x) =
      (2*(Real.pi : ℂ)) * ∑' l : ℕ, coeff (a+n) (l+k) * (r : ℂ)^(l+k) *
        (coeff (a-n) l * (r : ℂ)^l) := by
  have hb (c : ℂ) (z : ℝ) : Summable (fun j : ℕ => ‖coeff c j * ((r : ℂ)*unit z)^j‖) := by
    simpa only [norm_mul, norm_pow, norm_unit, Complex.norm_of_nonneg hr, mul_one] using
      summable_rec c r hr hr' _ (coeff_succ c)
  refine integral_diagonal (fourier a n k r) (fun j => coeff (a+n) j * (r : ℂ)^j)
    (fun j => coeff (a-n) j * (r : ℂ)^j) k ?_ ?_
  · have hn (c : ℂ) : Summable (fun j : ℕ => ‖coeff c j * (r : ℂ)^j‖) := by
      simpa only [norm_mul, norm_pow, norm_unit, mul_one] using hb c 0
    exact (hn (a+n)).mul_of_nonneg (hn (a-n)) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  · intro x
    have h (c : ℂ) (z : ℝ) := binomial c ((r : ℂ)*unit z)
      (by simpa only [norm_mul, norm_unit, Complex.norm_of_nonneg hr, mul_one] using hr')
    let f (j : ℕ) : ℂ := coeff (a+n) j * ((r : ℂ)*unit x)^j
    let g (j : ℕ) : ℂ := coeff (a-n) j * ((r : ℂ)*unit (-x))^j
    let A₁ := Complex.exp (-(a+n)*Complex.log (1-(r : ℂ)*unit x))
    let A₂ := Complex.exp (-(a-n)*Complex.log (1-(r : ℂ)*unit (-x)))
    have hf : HasSum f A₁ := h (a+n) x
    have hg : HasSum g A₂ := h (a-n) (-x)
    have hfg : Summable (fun p : ℕ × ℕ => f p.1 * g p.2) :=
      summable_mul_of_summable_norm (f := f) (g := g) (hb (a+n) x) (hb (a-n) (-x))
    have hh : HasSum (fun p : ℕ × ℕ => f p.1 * g p.2) (A₁*A₂) := hf.mul hg hfg
    have H := hh.mul_right (unit (-(k*x)))
    have htgt : Complex.exp (-(a+n)*Complex.log (1-(r : ℂ)*unit x)) *
        Complex.exp (-(a-n)*Complex.log (1-(r : ℂ)*unit (-x))) * unit (-(k*x)) =
        fourier a n k r x := by
      simp only [fourier, zeta, Complex.ofReal_intCast, sub_eq_add_neg, neg_mul, Complex.exp_add]
    rw [← htgt]
    have he (p : ℕ × ℕ) : f p.1 * g p.2 * unit (-(k*x)) =
        (coeff (a+n) p.1 * (r : ℂ)^p.1) * (coeff (a-n) p.2 * (r : ℂ)^p.2) *
          unit (((p.1 : ℝ)-p.2-k)*x) := by
      simp only [f, g, mul_pow, unit_pow]
      rw [show ((p.1 : ℝ)-p.2-k)*x = (p.1*x+p.2*(-x)) + -(k*x) by ring, unit_add, unit_add]
      ring
    exact (funext he) ▸ H
private lemma exact_fourier (a : ℂ) (n : ℤ) (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) :
    (∫ x in (-Real.pi)..Real.pi, fourier a n k (Real.sqrt t) x) =
      (2*(Real.pi : ℂ)) * OMA.S_mo_394633.A a n k t := by
  rw [circle_sum a n k (Real.sqrt_nonneg _) (by simpa using Real.sqrt_lt_sqrt ht ht')]
  congr 1
  simp_rw [diagonal a n k _ t ht]
  rw [tsum_mul_left, OMA.S_mo_394633.A, ordinaryHypergeometric_eq_tsum]
  rfl

-- Partition at polynomial roots to control each oscillatory integral.
open Polynomial
private lemma integral_split_bound {f : ℝ → ℂ} (hf : Continuous f) (S : Finset ℝ)
    {l r K : ℝ} (hlr : l ≤ r) (hK : 0 ≤ K)
    (h : ∀ a b, l ≤ a → a < b → b ≤ r → (∀ x ∈ Ioo a b, x ∉ S) →
      ‖∫ x in a..b, f x‖ ≤ K) :
    ‖∫ x in l..r, f x‖ ≤ (S.card+1 : ℝ)*K := by
  classical
  induction S using Finset.strongInductionOn generalizing l r
  rename_i S ih
  rcases hlr.eq_or_lt with rfl | hlt
  · simp [mul_nonneg (by positivity : 0 ≤ (S.card : ℝ)+1) hK]
  let T := S.filter (fun x => x ∈ Ioo l r)
  by_cases hn : T.Nonempty
  · let z := T.min' hn
    have hz := Finset.mem_filter.mp (T.min'_mem hn)
    have hnone (x : ℝ) (hx : x ∈ Ioo l z) : x ∉ S := by
      intro hm
      have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hm, hx.1, hx.2.trans hz.2.2⟩
      exact (not_lt_of_ge (T.min'_le x hxT)) hx.2
    have h₁ := h l z le_rfl hz.2.1 hz.2.2.le hnone
    have h₂ := ih (S.erase z) (Finset.erase_ssubset hz.1) (l := z) (r := r) hz.2.2.le
      (fun a b ha hab hb hS => h a b (hz.2.1.le.trans ha) hab hb
        (fun x hx hxS => hS x hx (Finset.mem_erase.mpr ⟨(ha.trans_lt hx.1).ne', hxS⟩)))
    have hc : (↑(S.erase z).card : ℝ) + 1 = S.card := by
      exact_mod_cast Finset.card_erase_add_one hz.1
    rw [hc] at h₂
    rw [← integral_add_adjacent_intervals (hf.intervalIntegrable l z) (hf.intervalIntegrable z r)]
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  · have hnone (x : ℝ) (hx : x ∈ Ioo l r) : x ∉ S :=
      fun hm => hn ⟨x, Finset.mem_filter.mpr ⟨hm, hx⟩⟩
    exact (h l r le_rfl hlt le_rfl hnone).trans (by nlinarith)
private lemma eval_deriv (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun x => p.eval x) (p.derivative.eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using! hp.add hq
  | monomial n a => simpa [mul_assoc, derivative_monomial] using! (hasDerivAt_pow n x).const_mul a
private lemma eval_cont (p : ℝ[X]) : Continuous (fun x => p.eval x) :=
  continuous_iff_continuousAt.mpr fun x => (eval_deriv p x).continuousAt
private lemma root_sign (p : ℝ[X]) {a b : ℝ}
    (h : ∀ x ∈ Ioo a b, x ∉ p.roots.toFinset) :
    (∀ x ∈ Icc a b, 0 ≤ p.eval x) ∨ (∀ x ∈ Icc a b, p.eval x ≤ 0) := by
  classical
  by_cases hp : p = 0
  · simp [hp]
  have cross (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
      (hxy : x ≤ y) (hs : 0 ∈ Icc (p.eval x) (p.eval y)) (h₁ : p.eval x ≠ 0)
      (h₂ : p.eval y ≠ 0) : False := by
    obtain ⟨z, hz, he⟩ := intermediate_value_Icc hxy (eval_cont p).continuousOn hs
    have hz₁ : x < z := lt_of_le_of_ne hz.1 (fun ee => h₁ (ee ▸ he))
    have hz₂ : z < y := lt_of_le_of_ne hz.2 (fun ee => h₂ (ee ▸ he))
    exact h z ⟨hx.1.trans_lt hz₁, hz₂.trans_le hy.2⟩
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr he))
  by_contra! hn
  obtain ⟨x, hx, hneg⟩ := hn.1
  obtain ⟨y, hy, hpos⟩ := hn.2
  rcases le_total x y with hxy | hxy
  · exact cross x y hx hy hxy ⟨hneg.le, hpos.le⟩ hneg.ne hpos.ne'
  · obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hxy (eval_cont p).continuousOn
      (show 0 ∈ Icc (p.eval x) (p.eval y) from ⟨hneg.le,hpos.le⟩)
    have hz₁ : y < z := lt_of_le_of_ne hz.1 (fun ee => hpos.ne' (ee ▸ he))
    have hz₂ : z < x := lt_of_le_of_ne hz.2 (fun ee => hneg.ne (ee ▸ he))
    exact h z ⟨hy.1.trans_lt hz₁, hz₂.trans_le hx.2⟩
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr he))
private def denom (α : ℝ) : ℝ[X] := (C (α^2) + X^2) * (1 + X^2)
private lemma denom_eval (α x : ℝ) : (denom α).eval x = (α^2+x^2)*(1+x^2) := by simp [denom]
private lemma denom_pos {α : ℝ} (hα : 0 < α) (x : ℝ) : 0 < (denom α).eval x := by
  rw [denom_eval]; positivity
private def amplitude (α x : ℝ) : ℝ := (Real.sqrt ((denom α).eval x))⁻¹
private def wave (α : ℝ) (phase : ℝ → ℝ) (x : ℝ) : ℂ := (amplitude α x : ℂ) * unit (phase x)
private lemma norm_wave {α : ℝ} (phase : ℝ → ℝ) (x : ℝ) :
    ‖wave α phase x‖ = amplitude α x := by
  rw [wave, norm_mul, norm_unit, mul_one, Complex.norm_of_nonneg (by unfold amplitude; positivity)]
private lemma amplitude_le {α x z : ℝ} (hz : 0 < z) (h : z^2 ≤ (denom α).eval x) :
    amplitude α x ≤ z⁻¹ := by
  exact inv_anti₀ hz (Real.le_sqrt_of_sq_le h)
private lemma unit_deriv {phase : ℝ → ℝ} {v x : ℝ} (h : HasDerivAt phase v x) :
    HasDerivAt (fun x => unit (phase x)) (unit (phase x) * (Complex.I * (v : ℂ))) x := by
  exact (h.ofReal_comp.const_mul Complex.I).cexp

-- Integration by parts uses the amplitude divided by the phase derivative.
private lemma oscillatory_good {α a b Y : ℝ} (hα : 0 < α) (hab : a ≤ b) (hY : 0 < Y) (p : ℝ[X]) (phase : ℝ → ℝ)
    (hphase : ∀ x, HasDerivAt phase (p.eval x / (denom α).eval x) x)
    (hp : ∀ x ∈ Icc a b, Y * (denom α).eval x ≤ x * |p.eval x|)
    (hsgn : let q := (denom α).derivative * p - C 2 * denom α * p.derivative
      (∀ x ∈ Icc a b, 0 ≤ q.eval x) ∨ (∀ x ∈ Icc a b, q.eval x ≤ 0)) :
    ‖∫ x in a..b, wave α phase x‖ ≤ 4/Y := by
  let D := denom α
  let q := D.derivative * p - C 2 * D * p.derivative
  let V := fun x => Real.sqrt (D.eval x) / p.eval x
  let V' := fun x => q.eval x / (2 * Real.sqrt (D.eval x) * p.eval x ^ 2)
  let U := fun x => (V x : ℂ) / Complex.I
  let U' := fun x => (V' x : ℂ) / Complex.I
  let E := fun x => unit (phase x)
  let E' := fun x => E x * (Complex.I * (↑(p.eval x / D.eval x) : ℂ))
  have hD (x : ℝ) : 0 < D.eval x := denom_pos hα x
  have hp0 (x : ℝ) (hx : x ∈ Icc a b) : p.eval x ≠ 0 := by
    intro he
    have hh := hp x hx
    rw [he, abs_zero, mul_zero] at hh
    exact (mul_pos hY (hD x)).not_ge hh
  have hV (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt V (V' x) x := by
    have hd := ((eval_deriv D x).sqrt (hD x).ne').div (eval_deriv p x) (hp0 x hx)
    convert hd using 1 <;> try rfl
    simp only [V', q, eval_sub, eval_mul, eval_C]
    have hs := Real.sq_sqrt (hD x).le
    field_simp [(Real.sqrt_pos.2 (hD x)).ne', hp0 x hx]
    rw [hs]
    ring
  have hU (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt U (U' x) x := by
    exact (hV x hx).ofReal_comp.div_const Complex.I
  have hE (x : ℝ) : HasDerivAt E (E' x) x := unit_deriv (hphase x)
  have hV' : ContinuousOn V' (Icc a b) := by
    exact (eval_cont q).continuousOn.div
      (by exact ((continuousOn_const.mul (eval_cont D).continuousOn.sqrt).mul ((eval_cont p).continuousOn.pow _)))
      (fun x hx => by positivity [hD x, sq_pos_of_ne_zero (hp0 x hx)])
  have hU' : ContinuousOn U' (Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hV').div_const _
  have hEc : Continuous E := continuous_iff_continuousAt.mpr fun x => (hE x).continuousAt
  have hE' : Continuous E' := hEc.mul (continuous_const.mul
    (Complex.continuous_ofReal.comp ((eval_cont p).div (eval_cont D) (fun x => (hD x).ne'))))
  have hUV (x : ℝ) (hx : x ∈ Icc a b) : |V x| ≤ 1/Y := by
    have hs := Real.sq_sqrt (hD x).le
    have hs0 := Real.sqrt_nonneg (D.eval x)
    have hxs : x ≤ Real.sqrt (D.eval x) := by
      apply Real.le_sqrt_of_sq_le
      rw [show D.eval x = (α^2+x^2)*(1+x^2) from denom_eval α x]
      nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg x), mul_nonneg (sq_nonneg α) (sq_nonneg x)]
    dsimp [V]
    rw [abs_div, abs_of_nonneg hs0, div_le_div_iff₀ (abs_pos.mpr (hp0 x hx)) hY, one_mul]
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 (hD x))
    calc
      (Real.sqrt (D.eval x) * Y) * Real.sqrt (D.eval x) = Y * D.eval x := by nlinarith
      _ ≤ x * |p.eval x| := hp x hx
      _ ≤ _ := by simpa only [mul_comm (Real.sqrt (D.eval x))] using
        mul_le_mul_of_nonneg_right hxs (abs_nonneg (p.eval x))
  have heq (x : ℝ) (hx : x ∈ Icc a b) : U x * E' x = wave α phase x := by
    have hs := Real.sq_sqrt (hD x).le
    have hs' : ((Real.sqrt (D.eval x) : ℝ) : ℂ)^2 = ((D.eval x : ℝ) : ℂ) := by exact_mod_cast hs
    simp only [U, E', V, wave, amplitude, E, Complex.ofReal_div, Complex.ofReal_inv]
    change _ = ((Real.sqrt (D.eval x) : ℝ) : ℂ)⁻¹ * unit (phase x)
    have hpC : ((p.eval x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp0 x hx
    have hdC : ((D.eval x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hD x).ne'
    have hsC : (Real.sqrt (D.eval x) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (hD x)).ne'
    field_simp [hpC, hdC, hsC, Complex.I_ne_zero]
    rw [← hs']
    ring
  have hparts := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := U) (v := E) (u' := U') (v' := E')
    (by rw [uIcc_of_le hab]; exact fun x hx => (hU x hx).continuousAt.continuousWithinAt)
    hEc.continuousOn
    (by simpa [min_eq_left hab, max_eq_right hab] using fun x (hx : x ∈ Ioo a b) =>
      hU x (Ioo_subset_Icc_self hx))
    (fun x _ => hE x) (hU'.intervalIntegrable_of_Icc hab) (hE'.intervalIntegrable _ _)
  have hnorm (x : ℝ) : ‖U' x * E x‖ = |V' x| := by simp [U', E, norm_unit]
  have hnorm₀ (x : ℝ) : ‖U x * E x‖ = |V x| := by simp [U, E, norm_unit]
  have hvar : (∫ x in a..b, |V' x|) ≤ 2/Y := by
    have hftc := integral_eq_sub_of_hasDerivAt
      (fun x hx => hV x (by simpa [uIcc_of_le hab] using hx)) (hV'.intervalIntegrable_of_Icc hab)
    have hb₁ := abs_le.mp (hUV b ⟨hab, le_rfl⟩)
    have ha₁ := abs_le.mp (hUV a ⟨le_rfl, hab⟩)
    have hsgn' : (∀ x ∈ Icc a b, 0 ≤ V' x) ∨ (∀ x ∈ Icc a b, V' x ≤ 0) := by
      rcases hsgn with h | h
      · exact Or.inl fun x hx => div_nonneg (h x hx) (by positivity)
      · exact Or.inr fun x hx => div_nonpos_of_nonpos_of_nonneg (h x hx) (by positivity)
    rcases hsgn' with h | h
    · rw [integral_congr (fun x hx => abs_of_nonneg (h x (uIcc_of_le hab ▸ hx))), hftc]
      linarith [hb₁.2, ha₁.1, show 2/Y = 2*(1/Y) by ring]
    · rw [integral_congr (fun x hx => abs_of_nonpos (h x (uIcc_of_le hab ▸ hx))), intervalIntegral.integral_neg,
        hftc]
      linarith [ha₁.2, hb₁.1, show 2/Y = 2*(1/Y) by ring]
  rw [integral_congr (fun x hx => (heq x (uIcc_of_le hab ▸ hx)).symm), hparts]
  have hi := norm_integral_le_integral_norm (μ := volume) (f := fun x => U' x * E x) hab
  simp_rw [hnorm] at hi
  have ht := (norm_sub_le (U b * E b - U a * E a) (∫ x in a..b, U' x * E x)).trans
    (add_le_add (norm_sub_le (U b * E b) (U a * E a)) hi)
  rw [hnorm₀, hnorm₀] at ht
  linarith [hUV a ⟨le_rfl, hab⟩, hUV b ⟨hab, le_rfl⟩, hvar,
    show 4/Y = 2*(1/Y)+2/Y by ring]
private def phasePoly (α y n m : ℝ) : ℝ[X] :=
  C (2*n*α - 2*m*α^2) - C (2*y*(1-α^2))*X + C (2*n*α - 2*m)*X^2
private lemma denom_lower (α x : ℝ) : x^2 ≤ (denom α).eval x := by
  rw [denom_eval]
  nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg x), mul_nonneg (sq_nonneg α) (sq_nonneg x),
    sq_nonneg α]

-- Three geometrically spaced points isolate the linear coefficient of the phase polynomial.
private lemma oscillatory_bad {α y n m a b : ℝ} (hα : 0 < α) (hα' : α < 1/16)
    (ha : 4*α ≤ a) (hab : a ≤ b) (hb : b ≤ 1/4) (phase : ℝ → ℝ)
    (hy : y ≠ 0)
    (hp : ∀ x ∈ Icc a b, x * |(phasePoly α y n m).eval x| ≤ |y| * (denom α).eval x) :
    ‖∫ x in a..b, wave α phase x‖ ≤ 7 := by
  have ha0 : 0 < a := by linarith
  have hY : 0 < |y| := abs_pos.mpr hy
  let T := fun x => (phasePoly α y n m).eval x / x
  have hT (x : ℝ) (hx : x ∈ Icc a b) : |T x| ≤ (5/4)*|y| := by
    have hx0 := ha0.trans_le hx.1
    have hx' := hx.2.trans hb
    have hs : α^2 + x^2 ≤ (17/16)*x^2 := by
      have hm : (4*α)^2 ≤ x^2 := sq_le_sq₀ (by positivity) hx0.le |>.2 (ha.trans hx.1)
      nlinarith
    have hs' : 1+x^2 ≤ 17/16 := by
      nlinarith [(sq_le_sq₀ hx0.le (by norm_num : (0:ℝ) ≤ 1/4)).2 hx']
    have hd : (denom α).eval x ≤ (5/4)*x^2 := by
      rw [denom_eval]
      calc
        _ ≤ ((17/16)*x^2)*(17/16) := mul_le_mul hs hs' (by positivity) (by positivity)
        _ ≤ _ := by nlinarith [sq_nonneg x]
    dsimp [T]
    rw [abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
    have hh := (hp x hx).trans (mul_le_mul_of_nonneg_left hd hY.le)
    apply le_of_mul_le_mul_left _ hx0
    nlinarith
  have hba : b < 100*a := by
    by_contra! hba
    have h10 : 10*a ∈ Icc a b := ⟨by linarith, by linarith⟩
    have h100 : 100*a ∈ Icc a b := ⟨by linarith, hba⟩
    have heq : T a + T (100*a) - (101/10)*T (10*a) = (81/10)*(2*y*(1-α^2)) := by
      simp only [T, phasePoly, eval_add, eval_sub, eval_mul, eval_X, eval_pow, eval_C]
      field_simp [ha0.ne']
      ring
    have hbound : |T a + T (100*a) - (101/10)*T (10*a)| ≤
        (5/4)*|y| + (5/4)*|y| + (101/10)*((5/4)*|y|) := by
      have h₁ := hT a ⟨le_rfl, hab⟩
      have h₂ := hT (100*a) h100
      have h₃ := hT (10*a) h10
      have hh := norm_sub_le (T a + T (100*a)) ((101/10)*T (10*a))
      simp only [Real.norm_eq_abs] at hh
      refine hh.trans ?_
      rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (101/10 : ℝ))]
      exact add_le_add ((abs_add_le ..).trans (add_le_add h₁ h₂))
        (mul_le_mul_of_nonneg_left h₃ (by norm_num))
    have hαsq : α^2 < 1/256 := by nlinarith [mul_pos (sub_pos.mpr hα') (show 0 < 1/16+α by positivity)]
    rw [heq, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (81/10 : ℝ)),
      abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), abs_of_pos (by linarith : 0 < 1-α^2)] at hbound
    nlinarith [mul_pos hY (sub_pos.mpr hαsq)]
  have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume a b :=
    (continuousOn_id.inv₀ (fun _ hx => (ha0.trans_le hx.1).ne')).intervalIntegrable_of_Icc hab
  calc
    _ ≤ ∫ x in a..b, x⁻¹ := norm_integral_le_of_norm_le hab
      (ae_of_all _ (fun x hx => by
        rw [norm_wave]
        exact amplitude_le (ha0.trans hx.1) (denom_lower α x))) hi
    _ = Real.log (b/a) := integral_inv_of_pos ha0 (ha0.trans_le hab)
    _ ≤ Real.log ((2:ℝ)^7) := Real.log_le_log (div_pos (ha0.trans_le hab) ha0)
      ((div_le_iff₀ ha0).2 (by norm_num; linarith))
    _ ≤ 7 := by
      rw [Real.log_pow]
      norm_num
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
private lemma oscillatory {α y n m : ℝ} (hα : 0 < α) (hα' : α < 1/16)
    (hy : y ≠ 0) (phase : ℝ → ℝ)
    (hphase : ∀ x, HasDerivAt phase ((phasePoly α y n m).eval x / (denom α).eval x) x) :
    ‖∫ x in (0:ℝ)..1, wave α phase x‖ ≤ 105+56/|y| := by
  classical
  let p := phasePoly α y n m
  let D := denom α
  let P := X*p - C |y| * D
  let M := -(X*p) - C |y| * D
  let Q := D.derivative*p - C 2*D*p.derivative
  let roots := fun q : ℝ[X] => q.roots.toFinset
  let S := roots P ∪ roots M ∪ roots Q
  have hD : D.natDegree ≤ 4 := by unfold D denom; compute_degree
  have hp : p.natDegree ≤ 2 := by unfold p phasePoly; compute_degree
  have hP : P.natDegree ≤ 4 := by
    exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_mul_le ..).trans (by rw [natDegree_X]; omega))
      ((natDegree_mul_le ..).trans (by rw [natDegree_C]; omega)))
  have hM : M.natDegree ≤ 4 := by
    exact (natDegree_sub_le _ _).trans (max_le
      (by rw [natDegree_neg]; exact (natDegree_mul_le ..).trans (by rw [natDegree_X]; omega))
      ((natDegree_mul_le ..).trans (by rw [natDegree_C]; omega)))
  have hQ : Q.natDegree ≤ 5 := by
    have hd' := D.natDegree_derivative_le
    have hp' := p.natDegree_derivative_le
    exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_mul_le ..).trans (by omega))
      ((natDegree_mul_le ..).trans (by
        have h := (natDegree_mul_le : (C (2:ℝ)*D).natDegree ≤ (C (2:ℝ)).natDegree + D.natDegree)
        rw [natDegree_C, zero_add] at h
        omega)))
  have hR (q : ℝ[X]) : (roots q).card ≤ q.natDegree :=
    (Multiset.toFinset_card_le _).trans q.card_roots'
  have hcard : S.card ≤ 13 := by
    have hu := Finset.card_union_le (roots P) (roots M)
    have hv := Finset.card_union_le (roots P ∪ roots M) (roots Q)
    have h₁ := hR P
    have h₂ := hR M
    have h₃ := hR Q
    dsimp [S]
    omega
  have hY := abs_pos.mpr hy
  have hc : Continuous (wave α phase) := by
    have hphasec : Continuous phase := continuous_iff_continuousAt.mpr fun x => (hphase x).continuousAt
    have hU : Continuous unit := by unfold unit; fun_prop
    exact (Complex.continuous_ofReal.comp ((eval_cont D).sqrt.inv₀
      (fun x => (Real.sqrt_pos.2 (denom_pos hα x)).ne'))).mul (hU.comp hphasec)
  have hspan : 4*α ≤ (1/4:ℝ) := by linarith
  have hmid : ‖∫ x in (4*α)..(1/4), wave α phase x‖ ≤ 98+56/|y| := by
    apply (integral_split_bound hc S hspan (show 0 ≤ 7+4/|y| by positivity) ?_).trans
    · have hh : (S.card : ℝ) ≤ 13 := by exact_mod_cast hcard
      calc
        _ ≤ 14*(7+4/|y|) := by gcongr; linarith
        _ = _ := by ring
    intro a b ha hab hb hS
    have hP' := root_sign P (fun x hx hxP => hS x hx (by simp [S, roots, hxP]))
    have hM' := root_sign M (fun x hx hxM => hS x hx (by simp [S, roots, hxM]))
    have hQ' := root_sign Q (fun x hx hxQ => hS x hx (by simp [S, roots, hxQ]))
    have ha0 : 0 < a := by linarith
    have good (H : ∀ x ∈ Icc a b, |y| *D.eval x ≤ x * |p.eval x|) :
        ‖∫ x in a..b, wave α phase x‖ ≤ 7+4/|y| :=
      (oscillatory_good hα hab.le hY p phase hphase H hQ').trans (by linarith)
    rcases hP' with hl | hl
    · apply good
      intro x hx
      have hh := hl x hx
      simp only [P, eval_sub, eval_mul, eval_X, eval_C] at hh
      exact (sub_nonneg.mp hh).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) (ha0.trans_le hx.1).le)
    rcases hM' with hu | hu
    · apply good
      intro x hx
      have hh := hu x hx
      simp only [M, eval_sub, eval_neg, eval_mul, eval_X, eval_C] at hh
      rw [← mul_neg] at hh
      exact (sub_nonneg.mp hh).trans
        (mul_le_mul_of_nonneg_left (neg_le_abs _) (ha0.trans_le hx.1).le)
    apply (oscillatory_bad (n := n) (m := m) hα hα' ha hab.le hb phase hy ?_).trans (by linarith [div_pos (by norm_num : (0:ℝ)<4) hY])
    intro x hx
    have H₁ := hl x hx
    have H₂ := hu x hx
    simp only [P, M, eval_sub, eval_neg, eval_mul, eval_X, eval_C] at H₁ H₂
    change x * |p.eval x| ≤ |y| * D.eval x
    calc
      x * |p.eval x| = |x * p.eval x| := by rw [abs_mul, abs_of_nonneg (ha0.trans_le hx.1).le]
      _ ≤ |y| * D.eval x := abs_le.mpr ⟨by linarith, by linarith⟩
  have hleft : ‖∫ x in (0:ℝ)..(4*α), wave α phase x‖ ≤ 4 := by
    have h := norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 4*α)
      (f := wave α phase) (C := α⁻¹) (fun x _ => by
        rw [norm_wave]
        apply amplitude_le hα
        rw [denom_eval]
        nlinarith [mul_nonneg (sq_nonneg α) (sq_nonneg x), mul_nonneg (sq_nonneg x) (sq_nonneg x)])
    refine h.trans_eq ?_
    rw [sub_zero, abs_of_pos (show 0 < 4*α by positivity)]
    field_simp
  have hright : ‖∫ x in (1/4:ℝ)..1, wave α phase x‖ ≤ 3 := by
    have h := norm_integral_le_of_norm_le_const (a := (1/4:ℝ)) (b := 1)
      (f := wave α phase) (C := 4) (fun x hx => by
        rw [uIoc_of_le (by norm_num : (1/4:ℝ) ≤ 1)] at hx
        rw [norm_wave]
        apply (amplitude_le ((by norm_num : (0:ℝ)<1/4).trans hx.1) (denom_lower α x)).trans
        have := inv_anti₀ (by norm_num : (0:ℝ)<1/4) hx.1.le
        norm_num at this
        exact this)
    norm_num at h
    exact h
  rw [← integral_add_adjacent_intervals (b := 4*α) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    ← integral_add_adjacent_intervals (a := 4*α) (b := 1/4) (c := 1) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have hh := (norm_add_le _ _).trans (add_le_add hleft ((norm_add_le _ _).trans (add_le_add hmid hright)))
  linarith

-- The tangent half-angle substitution relates the Fourier and oscillatory integrals.
open Complex (I)
private lemma unit_re (x : ℝ) : (unit x).re = Real.cos x := by simp [unit, Complex.exp_re, Complex.mul_re, Complex.mul_im]
private lemma unit_im (x : ℝ) : (unit x).im = Real.sin x := by simp [unit, Complex.exp_im, Complex.mul_re, Complex.mul_im]
private lemma zeta_re_pos {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (x : ℝ) :
    0 < (zeta r x).re := by
  simp only [zeta, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, unit_re]
  nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one x) hr]
private lemma log_zeta_neg {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (x : ℝ) :
    Complex.log (zeta r (-x)) = starRingEnd ℂ (Complex.log (zeta r x)) := by
  have hz : zeta r (-x) = starRingEnd ℂ (zeta r x) := by
    have hu : unit (-x) = starRingEnd ℂ (unit x) := by
      rw [unit, unit, ← Complex.exp_conj]
      simp
    simp [zeta, hu]
  rw [hz, Complex.log_conj _]
  exact fun hh => (zeta_re_pos hr hr' x).not_gt (Complex.arg_eq_pi_iff.mp hh).1
private lemma fourier_cont (a : ℂ) (n k : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Continuous (fourier a n k r) := by
  have hz : Continuous (fun x => Complex.log (zeta r x)) :=
    (by unfold zeta unit; fun_prop : Continuous (zeta r)).clog
      (fun x => Complex.mem_slitPlane_iff.mpr (Or.inl (zeta_re_pos hr hr' x)))
  exact (continuous_const.mul hz |>.sub (continuous_const.mul (hz.comp continuous_neg))).cexp.mul
    (by unfold unit; fun_prop)
private lemma fourier_polar {a : ℂ} (ha : a.re = 1/2) (n k : ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (x L θ : ℝ)
    (hl : Complex.log (zeta r x) = (L : ℂ) + I * (θ : ℂ)) :
    fourier a n k r x = (Real.exp (-L) : ℂ) * unit (-2*a.im*L - 2*n*θ - k*x) := by
  rw [fourier, log_zeta_neg hr hr', hl]
  rw [Complex.ofReal_exp]
  simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, unit, ← Complex.exp_add]
  apply congrArg Complex.exp
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ha] <;> ring
private lemma norm_fourier {a : ℂ} (ha : a.re = 1/2) (n k : ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (x : ℝ) :
    ‖fourier a n k r x‖ = ‖zeta r x‖⁻¹ := by
  rw [fourier_polar ha n k hr hr' x (Complex.log (zeta r x)).re (Complex.log (zeta r x)).im
    (by symm; simpa [mul_comm] using Complex.re_add_im (Complex.log (zeta r x)))]
  have hz : zeta r x ≠ 0 := by
    intro h
    have hh := zeta_re_pos hr hr' x
    simp [h] at hh
  simp [norm_unit, Complex.log_re,
    Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hz)]
private lemma polar_line {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (Real.sqrt (b^2+x^2) : ℂ) * unit (-Real.arctan (x/b)) = (b : ℂ) - I*(x : ℂ) := by
  have hs : Real.sqrt (1+(x/b)^2) = Real.sqrt (b^2+x^2)/b := by
    rw [show 1+(x/b)^2 = (b^2+x^2)/b^2 by field_simp [hb.ne'], Real.sqrt_div (by positivity),
      Real.sqrt_sq hb.le]
  have hS : Real.sqrt (b^2+x^2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
      one_mul, sub_zero, zero_sub, zero_add, add_zero, unit_re, unit_im, Real.cos_neg,
      Real.sin_neg, Real.cos_arctan, Real.sin_arctan, hs] <;>
    field_simp [hb.ne', hS]
private lemma zeta_tan {α r : ℝ} (hαr : (1+r)*α = 1-r) (x : ℝ) :
    zeta r (2*Real.arctan x) =
      ((1+r : ℝ) : ℂ) * ((α : ℂ)-I*(x : ℂ)) / (1-I*(x : ℂ)) := by
  have hd : (1-I*(x : ℂ)) ≠ 0 := by
    intro h
    simpa [Complex.sub_re, Complex.mul_re] using congrArg Complex.re h
  have h₁ := polar_line (show (0:ℝ)<1 by norm_num) x
  have h₂ := polar_line (show (0:ℝ)<1 by norm_num) (-x)
  norm_num [Real.arctan_neg, Complex.ofReal_neg] at h₁ h₂
  have hu : unit (2*Real.arctan x) * (1-I*(x : ℂ)) = 1+I*(x : ℂ) := by
    rw [← h₁, mul_left_comm, ← unit_add,
      show 2*Real.arctan x + -Real.arctan x = Real.arctan x by ring]
    simpa [sub_eq_add_neg] using h₂
  apply (eq_div_iff hd).mpr
  rw [zeta, sub_mul, mul_assoc, hu]
  push_cast
  have hh : (1+(r : ℂ))*(α : ℂ) = 1-(r : ℂ) := by exact_mod_cast hαr
  linear_combination -hh
private def logRadius (α r x : ℝ) : ℝ :=
  Real.log (1+r) + Real.log (α^2+x^2)/2 - Real.log (1+x^2)/2
private def angleTan (α x : ℝ) : ℝ := Real.arctan x - Real.arctan (x/α)
private lemma exp_logRadius {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) (x : ℝ) :
    Real.exp (logRadius α r x) = (1+r)*Real.sqrt (α^2+x^2)/Real.sqrt (1+x^2) := by
  rw [logRadius, ← Real.log_sqrt (by positivity), ← Real.log_sqrt (by positivity),
    Real.exp_sub, Real.exp_add, Real.exp_log (by positivity : 0<1+r),
    Real.exp_log (Real.sqrt_pos.2 (by positivity : 0<α^2+x^2)),
    Real.exp_log (Real.sqrt_pos.2 (by positivity : 0<1+x^2))]
private lemma log_zeta_tan {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r)
    (hαr : (1+r)*α = 1-r) (x : ℝ) :
    Complex.log (zeta r (2*Real.arctan x)) =
      (logRadius α r x : ℂ) + I*(angleTan α x : ℂ) := by
  have hl := polar_line hα x
  have h₁ := polar_line (show (0:ℝ)<1 by norm_num) x
  norm_num at h₁
  have he : Complex.exp ((logRadius α r x : ℂ) + I*(angleTan α x : ℂ)) =
      zeta r (2*Real.arctan x) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, exp_logRadius hα hr, zeta_tan hαr, ← hl, ← h₁]
    push_cast
    change _ * unit (angleTan α x) = _
    have hu : unit (angleTan α x) = unit (-Real.arctan (x/α)) / unit (-Real.arctan x) := by
      unfold angleTan unit
      rw [← Complex.exp_sub]
      congr 1
      push_cast
      ring
    rw [hu]
    ring
  rw [← he, Complex.log_exp] <;>
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add, angleTan] <;>
    linarith [(Real.arctan_mem_Ioo x).1, (Real.arctan_mem_Ioo x).2,
      (Real.arctan_mem_Ioo (x/α)).1, (Real.arctan_mem_Ioo (x/α)).2]
private def phaseTan (α r y n k x : ℝ) : ℝ :=
  -2*y*logRadius α r x - 2*n*angleTan α x - k*(2*Real.arctan x)
private lemma phaseTan_deriv {α : ℝ} (hα : 0 < α) (r y n k x : ℝ) :
    HasDerivAt (phaseTan α r y n k)
      ((phasePoly α y n (n+k)).eval x / (denom α).eval x) x := by
  have h₁ := ((hasDerivAt_pow 2 x).const_add (α^2)).log (show α^2+x^2 ≠ 0 by positivity)
  have h₂ := ((hasDerivAt_pow 2 x).const_add 1).log (show 1+x^2 ≠ 0 by positivity)
  have h₃ := Real.hasDerivAt_arctan x
  have h₄ := ((hasDerivAt_id x).div_const α).arctan
  have hL := (((h₁.div_const 2).const_add (Real.log (1+r))).sub (h₂.div_const 2))
  have hθ := h₃.sub h₄
  convert ((hL.const_mul (-2*y)).sub (hθ.const_mul (2*n))).sub
    ((h₃.const_mul 2).const_mul k) using 1 <;> try rfl
  simp only [phasePoly, denom_eval, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow,
    id_eq, Nat.cast_ofNat]
  have hA : α^2+x^2 ≠ 0 := by positivity
  have hB : 1+x^2 ≠ 0 := by positivity
  have hC : 1+(x/α)^2 ≠ 0 := by positivity
  field_simp [hα.ne', hA, hB, hC]
  ring
private lemma inner_integral {a : ℂ} (ha : a.re = 1/2) (hy : a.im ≠ 0)
    (n k : ℝ) {r α : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hα : 0 < α) (hα' : α < 1/16)
    (hαr : (1+r)*α = 1-r) :
    ‖∫ x in (0:ℝ)..(Real.pi/2), fourier a n k r x‖ ≤ 2*(105+56/|a.im|) := by
  have hder (x : ℝ) : HasDerivAt (fun z => 2*Real.arctan z) (2/(1+x^2)) x := by
    simpa only [div_eq_mul_inv, one_mul] using (Real.hasDerivAt_arctan x).const_mul 2
  have hc : Continuous (fun x : ℝ => 2/(1+x^2)) :=
    continuous_const.div (by fun_prop) (fun _ => by positivity)
  have hs := integral_deriv_smul_comp (a := (0:ℝ)) (b := 1)
    (g := fourier a n k r) (fun x _ => hder x) hc.continuousOn (fourier_cont a n k hr hr')
  have hcomp (x : ℝ) :
      (2/(1+x^2)) • fourier a n k r (2*Real.arctan x) =
        ((2/(1+r) : ℝ) : ℂ) * wave α (phaseTan α r a.im n k) x := by
    rw [fourier_polar ha n k hr hr' _ _ _ (log_zeta_tan hα hr hαr x)]
    rw [wave, amplitude, denom_eval, Real.sqrt_mul (by positivity)]
    have hA : Real.sqrt (α^2+x^2) ≠ 0 := by positivity
    have hB : Real.sqrt (1+x^2) ≠ 0 := by positivity
    have hh := Real.sq_sqrt (show 0 ≤ 1+x^2 by positivity)
    have he : (2/(1+x^2)) * Real.exp (-logRadius α r x) =
        (2/(1+r)) * (Real.sqrt (α^2+x^2)*Real.sqrt (1+x^2))⁻¹ := by
      rw [Real.exp_neg, exp_logRadius hα hr]
      nth_rw 1 [← hh]
      field_simp
    change ((2/(1+x^2) : ℝ) : ℂ) * _ = _
    simpa only [phaseTan, ← mul_assoc, ← Complex.ofReal_mul] using
      congrArg (fun z : ℝ => (z : ℂ)*unit (phaseTan α r a.im n k x)) he
  simp only [Function.comp_apply, Real.arctan_zero, mul_zero, Real.arctan_one,
    show 2*(Real.pi/4) = Real.pi/2 by ring] at hs
  rw [← hs, integral_congr (fun x _ => hcomp x), intervalIntegral.integral_const_mul, norm_mul,
    Complex.norm_of_nonneg (by positivity)]
  have hfac : 2/(1+r) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  exact mul_le_mul hfac (oscillatory hα hα' hy _ (phaseTan_deriv hα r a.im n k))
    (norm_nonneg _) (by norm_num)
private lemma half_integral {a : ℂ} (ha : a.re = 1/2) (hy : a.im ≠ 0)
    (n k : ℝ) {r α : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hα : 0 < α) (hα' : α < 1/16)
    (hαr : (1+r)*α = 1-r) :
    ‖∫ x in (0:ℝ)..Real.pi, fourier a n k r x‖ ≤ 2*(105+56/|a.im|)+Real.pi/2 := by
  have hc := fourier_cont a n k hr hr'
  rw [← integral_add_adjacent_intervals (b := Real.pi/2) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  apply (norm_add_le _ _).trans (add_le_add (inner_integral ha hy n k hr hr' hα hα' hαr) ?_)
  have h := norm_integral_le_of_norm_le_const (a := Real.pi/2) (b := Real.pi) (C := 1)
    (f := fourier a n k r) (fun x hx => by
      have hp := Real.pi_pos
      rw [uIoc_of_le (by linarith)] at hx
      rw [norm_fourier ha n k hr hr']
      have hh : 1 ≤ ‖zeta r x‖ := by
        refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
        simp only [zeta, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, unit_re]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hr
          (Real.cos_nonpos_of_pi_div_two_le_of_le hx.1.le (by linarith [hx.2]))]
      simpa using inv_anti₀ (by norm_num : (0:ℝ) < 1) hh)
  simpa [abs_of_nonneg (show 0 ≤ Real.pi-Real.pi/2 by linarith [Real.pi_pos]),
    show Real.pi-Real.pi/2 = Real.pi/2 by ring, abs_of_pos (by positivity : 0 < Real.pi/2)] using h

private theorem main_proof :
    ∀ a : ℂ, a.re = 1/2 → a.im ≠ 0 →
      ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ ∃ C : ℝ, 0 < C ∧
        ∀ t : ℝ, t₀ < t → t < 1 → ∀ n : ℤ, ∀ k : ℕ, ‖OMA.S_mo_394633.A a n k t‖ ≤ C := by
  intro a ha hy
  have hY : 0 < |a.im| := abs_pos.mpr hy
  refine ⟨4/5, by norm_num, by norm_num, 200+200/|a.im|, by positivity, ?_⟩
  intro t ht ht' n k
  let r := Real.sqrt t
  have ht0 : 0 ≤ t := by linarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr' : r < 1 := by simpa [r] using Real.sqrt_lt_sqrt ht0 ht'
  have hr₀ : 15/17 < r := (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 15/17)).mpr (by linarith)
  let α := (1-r)/(1+r)
  have hα : 0 < α := by dsimp [α]; positivity [sub_pos.mpr hr']
  have hα' : α < 1/16 := by
    dsimp [α]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hαr : (1+r)*α = 1-r := by dsimp [α]; field_simp
  have hc := fourier_cont a (n : ℝ) (k : ℝ) hr hr'
  have hneg (x : ℝ) : fourier a n k r (-x) = fourier a (-(n:ℝ)) (-(k:ℝ)) r x := by
    simp only [fourier, neg_neg, Complex.ofReal_neg]
    congr 2 <;> ring
  have hleft : ‖∫ x in (-Real.pi)..0, fourier a n k r x‖ ≤ 2*(105+56/|a.im|)+Real.pi/2 := by
    simpa only [← hneg, integral_comp_neg, neg_zero] using
      half_integral ha hy (-(n:ℝ)) (-(k:ℝ)) hr hr' hα hα' hαr
  have hright := half_integral ha hy (n:ℝ) (k:ℝ) hr hr' hα hα' hαr
  have hh := (norm_add_le _ _).trans (add_le_add hleft hright)
  rw [integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    exact_fourier a n k t ht0 ht', norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_of_nonneg Real.pi_pos.le] at hh
  let K := 105+56/|a.im|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hp : 2 ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
  have hmul := mul_le_mul_of_nonneg_right hp hK
  have hA : ‖OMA.S_mo_394633.A a n k t‖ ≤ K+1 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*Real.pi by positivity)
    change 2*Real.pi*‖OMA.S_mo_394633.A a n k t‖ ≤ 2*Real.pi*(K+1)
    change 2*Real.pi*‖OMA.S_mo_394633.A a n k t‖ ≤ 2*K+Real.pi/2+(2*K+Real.pi/2) at hh
    nlinarith
  have he : (56 : ℝ)/|a.im| ≤ 200/|a.im| := by gcongr; norm_num
  dsimp [K] at hA
  linarith
end
end MO394633Proof

theorem OMA.solution : type_of% @OMA.S_mo_394633.main :=
  MO394633Proof.main_proof
