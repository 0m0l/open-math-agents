import OMAReductions.R_oeis_a275345_R3
import Mathlib
namespace DivisorSpectrum
open ArithmeticFunction Matrix
open scoped zeta PowerSeries
noncomputable section
abbrev S := PowerSeries ℂ
private abbrev t : S := PowerSeries.X
private abbrev U : S := 1-t
abbrev granvik := OMA.S_oeis_a275345.B
def series (n : ℕ) : S := PowerSeries.mk (fun k => ((ζ^k) n : ℕ))
end
end DivisorSpectrum
namespace DivisorSpectrum
open Matrix Polynomial ArithmeticFunction
open scoped PowerSeries zeta NNReal ENNReal
noncomputable section

theorem zeta_power_prime {p : ℕ} (hp : p.Prime) (k e : ℕ) :
    (ζ ^ (k+1)) (p^e) = (e+k).choose k := by
  induction k generalizing e with
  | zero => simp [zeta_apply_ne (pow_ne_zero _ hp.ne_zero)]
  | succ k ih =>
    rw [pow_succ _ (k+1), mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    simpa [ih, Nat.add_assoc] using Nat.sum_range_add_choose e k

private theorem series_prime_power {p : ℕ} (hp : p.Prime) {e : ℕ} (he : e ≠ 0) :
    series (p^e) * U^(e+1) = t := by
  have h : series (p^e) = t * (PowerSeries.mk (fun k => ((e+k).choose e : ℂ))) := by
    ext k; cases k with
    | zero =>
      simp [series,PowerSeries.coeff_zero_eq_constantCoeff_apply,hp.ne_one,he,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.mk _)]
    | succ k => simp only [series,PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,zeta_power_prime hp]
                rw [Nat.choose_symm_add]
  rw [h,mul_assoc,PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one,mul_one]

/-- The nontrivial reciprocal roots at a prime power satisfy `(1-x)^e=x²`. -/
theorem prime_power_polynomial {p : ℕ} (hp : p.Prime) {e : ℕ} (he : e ≠ 0) :
    (granvik (p^e)).charpolyRev * (1-X)^(e+1) = ((1-X)^e-X^2) * (1-X)^(p^e) := by
  let n := p^e
  have hn : 0 < n := Nat.pow_pos hp.pos
  have det : U * ((granvik n).charpolyRev:S) = (1-t*U*series n)*U^n := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; rw [hk]; exact OMA.R_oeis_a275345_R3.determinant_formula k
  have hf : (1-t*U*series n)*U^e = U^e -t^2 := by
    calc
      _ = U^e - t*(series n*U^(e+1)) := by ring
      _ = _ := by rw [show series n * U^(e+1) = t from series_prime_power hp he]; ring
  apply Polynomial.coe_injective ℂ
  simp only [Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_pow,Polynomial.coe_one,Polynomial.coe_X]
  change ((granvik n).charpolyRev:S)*U^(e+1) = (U^e-t^2)*U^n
  calc
    _ = (U*((granvik n).charpolyRev:S))*U^e := by ring
    _ = _ := by rw [det,← hf]; ring

private theorem prime_root {p : ℕ} (hp : p.Prime) {e : ℕ} (he : e ≠ 0)
    {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1) :
    z ∈ spectrum ℂ (granvik (p^e)) ↔ (1-z⁻¹)^e = (z⁻¹)^2 := by
  let _ := invertibleOfNonzero hz
  have h := eval₂_reverse_eq_zero_iff (RingHom.id ℂ) z (granvik (p^e)).charpoly
  simp only [invOf_eq_inv, Polynomial.eval₂_id,Matrix.reverse_charpoly] at h
  rw [mem_spectrum_iff_isRoot_charpoly,Polynomial.IsRoot,← h]
  have tne : (1-z⁻¹) ≠ 0 := sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr h1))
  have eq := congrArg (Polynomial.eval z⁻¹) (prime_power_polynomial hp he)
  simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_one] at eq
  constructor
  · intro h'; rw [h',zero_mul] at eq
    exact sub_eq_zero.mp ((eq_zero_or_eq_zero_of_mul_eq_zero eq.symm).resolve_right (pow_ne_zero _ tne))
  · intro h'; rw [h',sub_self,zero_mul] at eq
    exact (eq_zero_or_eq_zero_of_mul_eq_zero eq).resolve_right (pow_ne_zero _ tne)

private theorem cutoff_exists {e : ℕ} (he : e ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (1-r)^e = r^2 := by
  let f : ℝ → ℝ := fun x => x^2-(1-x)^e
  have hc : Continuous f := by fun_prop
  have hr : (0:ℝ) ∈ Set.Ioo (f 0) (f 1) := by simp [f,he]
  obtain ⟨r,⟨hr0,hr1⟩,heq⟩ := intermediate_value_Ioo (zero_le_one : (0:ℝ) ≤ 1) hc.continuousOn hr
  exact ⟨r,hr0,hr1,(sub_eq_zero.mp heq).symm⟩

private theorem cutoff_radius {p : ℕ} (hp : p.Prime) {e : ℕ} (he : e ≠ 0)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (heq : (1-r)^e = r^2) :
    spectralRadius ℂ (granvik (p^e)) = ENNReal.ofReal r⁻¹ := by
  have hl : 1 < r⁻¹ := (one_lt_inv₀ hr).mpr hr1
  have hmem : (↑r⁻¹ : ℂ) ∈ spectrum ℂ (granvik (p^e)) := by
    apply (prime_root hp he (by exact_mod_cast (inv_ne_zero hr.ne')) (by exact_mod_cast hl.ne')).mpr
    push_cast; simp only [inv_inv]; exact_mod_cast heq
  have hnorm : (‖(↑r⁻¹ : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal r⁻¹ := by
    change ‖(↑r⁻¹:ℂ)‖ₑ = _
    rw [← ofReal_norm]; simp [abs_of_pos hr]
  apply le_antisymm _ (hnorm ▸ (le_iSup_of_le (↑r⁻¹:ℂ) (le_iSup_of_le hmem le_rfl) : _ ≤ spectralRadius ℂ (granvik (p^e))))
  refine iSup_le (fun z => iSup_le (fun hz => ?_))
  change ‖z‖ₑ ≤ _
  rw [← ofReal_norm]; apply ENNReal.ofReal_le_ofReal
  by_contra! hbig
  have hpos : 0 < ‖z‖ := lt_trans (inv_pos.mpr hr) hbig
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp hpos.ne'
  have hz1 : z ≠ 1 := by rintro rfl; simp at hbig; linarith
  have root := (prime_root hp he hz0 hz1).mp hz
  have ha : ‖z⁻¹‖ < r := by rw [norm_inv]; exact (inv_lt_comm₀ hpos hr).mpr hbig
  have hb : 1-r < ‖1-z⁻¹‖ := by
    have ht := norm_sub_norm_le (1:ℂ) z⁻¹; rw [norm_one] at ht; linarith
  have hpow : (1-r)^e < ‖1-z⁻¹‖^e := pow_lt_pow_left₀ hb (by linarith) he
  have eq := congrArg norm root
  simp only [norm_pow] at eq
  nlinarith [norm_nonneg z⁻¹]

/-- For any primes `p,q`, positive prime-power exponents give equal spectral
    radii exactly when the exponents agree. -/
theorem prime_powers_separate {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (spectralRadius ℂ (granvik (p^a))).toReal = (spectralRadius ℂ (granvik (q^b))).toReal ↔ a=b := by
  obtain ⟨r,hr,hr1,er⟩ := cutoff_exists ha
  have same (s : ℝ) (hs : 0<s) (hs1 : s<1) (es : (1-s)^b = s^2) := cutoff_radius hq hb hs hs1 es
  constructor
  · intro h
    obtain ⟨s,hs,hs1,es⟩ := cutoff_exists hb
    rw [cutoff_radius hp ha hr hr1 er,same s hs hs1 es,ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le),
      ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le),_root_.inv_inj] at h
    subst s
    exact (pow_right_injective₀ (by linarith : 0 < 1-r) (by linarith : (1-r:ℝ) ≠ 1)) (er.trans es.symm)
  · rintro rfl; rw [cutoff_radius hp ha hr hr1 er,cutoff_radius hq ha hr hr1 er]

end
end DivisorSpectrum

theorem OMA.solution : OMA.R_oeis_a275345_R3.H3 := fun _ _ _ _ => DivisorSpectrum.prime_powers_separate
