import OMAReductions.R_mo_431751_R1

-- Credit: @mattdax (AI-assisted).
/-!
# The far-prime term in the mean-value estimate (MO 431751, R1.H2)

For the term indexed by primes with q > 2p, the proof gives C = 640 and N0 = 2,
uniformly for all real T. The coefficients are grouped into dyadic blocks, where
Chebyshev's theta estimate bounds the squared masses. A finite Hilbert inequality
on the integer block indices follows from the first Bernoulli Fourier coefficient
and Parseval for a finite trigonometric polynomial. The reciprocal-kernel replacement
errors telescope. This establishes only the far-prime branch, not the near-diagonal
step or the full original question.

Source: H. A. Helfgott, https://mathoverflow.net/questions/431751 .
The Fourier coefficient and prime-sum estimates are imported from mathlib.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace FarPrimeDyadic

noncomputable def poly (s : Finset ℤ) (z : ℤ → ℂ) (x : UnitAddCircle) : ℂ :=
  ∑ j ∈ s, z j * fourier j x

theorem weighted_form (s : Finset ℤ) (z : ℤ → ℂ) (B : UnitAddCircle → ℂ)
    (hB : Integrable B AddCircle.haarAddCircle) :
    (∫ x : UnitAddCircle, B x * (conj (poly s z x) * poly s z x)
        ∂AddCircle.haarAddCircle) =
    ∑ j ∈ s, ∑ k ∈ s, (conj (z j) * z k) * fourierCoeff B (j-k) := by
  classical
  let F (j k : ℤ) (x : UnitAddCircle) : ℂ :=
    (conj (z j) * z k) * (fourier (k-j) x * B x)
  have hx (x : UnitAddCircle) :
      B x * (conj (poly s z x) * poly s z x) = ∑ j ∈ s, ∑ k ∈ s, F j k x := by
    simp only [poly, map_sum, map_mul]
    rw [sum_mul]
    simp only [mul_sum]
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro k hk
    simp only [F]
    rw [sub_eq_add_neg, fourier_add, fourier_neg]
    ring
  have hi (j k : ℤ) : Integrable (F j k) AddCircle.haarAddCircle := by
    simpa only [F, smul_eq_mul] using ((hB.fourier_smul (k-j)).const_mul (conj (z j) * z k))
  have he (j k : ℤ) : (∫ x, F j k x ∂AddCircle.haarAddCircle) =
      (conj (z j) * z k) * fourierCoeff B (j-k) := by
    simp only [F, MeasureTheory.integral_const_mul, fourierCoeff, neg_sub, smul_eq_mul]
  simp_rw [hx]
  rw [integral_finsetSum s (fun j hj => integrable_finsetSum s (fun k hk => hi j k))]
  apply sum_congr rfl
  intro j hj
  rw [integral_finsetSum s (fun k hk => hi j k)]
  exact sum_congr rfl (fun k _ => he j k)

theorem bernoulli_integrable :
    Integrable (((↑) : ℝ → ℂ) ∘ periodizedBernoulli 1 : UnitAddCircle → ℂ)
      AddCircle.haarAddCircle := by
  have hm : Measurable (periodizedBernoulli 1) := by
    exact (continuous_bernoulliFun 1).measurable.comp <|
      measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1:ℝ) 0).measurable
  have hb (x : UnitAddCircle) : |periodizedBernoulli 1 x| ≤ 1/2 := by
    let y := AddCircle.equivIco (1:ℝ) 0 x
    change |bernoulliFun 1 (y:ℝ)| ≤ 1/2
    rw [bernoulliFun_one, abs_le]
    obtain ⟨h0,h1⟩ := y.property
    constructor <;> linarith
  apply Integrable.of_bound (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable (1/2)
  exact ae_of_all _ fun x => by simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hb x

theorem constant_coeff (j k : ℤ) :
    fourierCoeff (fun _ : UnitAddCircle => (1:ℂ)) (j-k) = (if j=k then 1 else 0) := by
  have hf : (fun _ : UnitAddCircle => (1:ℂ)) = (fourier (T:=1) 0 : UnitAddCircle → ℂ) := by
    funext x
    rw [fourier_zero]
  rw [hf, fourierCoeff_fourier]
  by_cases hjk : j = k
  · subst k; simp
  · simp [hjk, sub_eq_zero]

theorem finite_parseval (s : Finset ℤ) (z : ℤ → ℂ) :
    (∫ x : UnitAddCircle, conj (poly s z x) * poly s z x ∂AddCircle.haarAddCircle) =
      ∑ j ∈ s, conj (z j) * z j := by
  have h := weighted_form s z (fun _ => 1) (integrable_const _)
  simpa [constant_coeff, Finset.sum_ite_eq, mul_ite] using h

theorem bernoulli_pair (v : ℂ) (n : ℤ) :
    (v * fourierCoeff (((↑) : ℝ → ℂ) ∘ periodizedBernoulli 1 : UnitAddCircle → ℂ) n).re =
    -v.im / (2 * Real.pi * (n:ℝ)) := by
  have hc : fourierCoeff (((↑) : ℝ → ℂ) ∘ periodizedBernoulli 1 : UnitAddCircle → ℂ) n =
      -(1:ℂ)/(2*(Real.pi:ℂ)*Complex.I*n) := by
    simpa using fourierCoeff_bernoulli_eq (k:=1) (by decide) n
  rw [hc]
  have hz : -(1:ℂ)/(2*(Real.pi:ℂ)*Complex.I*n) =
      (((2*Real.pi*(n:ℝ))⁻¹ : ℝ):ℂ) * Complex.I := by
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev, Complex.inv_I]
    ring
  rw [hz, ← mul_assoc, Complex.mul_I_re, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, div_eq_mul_inv, neg_mul]


theorem real_parseval (s : Finset ℤ) (z : ℤ → ℂ) :
    (∫ x : UnitAddCircle, ‖poly s z x‖^2 ∂AddCircle.haarAddCircle) = ∑ j ∈ s, ‖z j‖^2 := by
  apply Complex.ofReal_injective
  simpa only [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal,
    ← Complex.ofReal_sum] using finite_parseval s z

theorem bounded_form (s : Finset ℤ) (z : ℤ → ℂ)
    (B : UnitAddCircle → ℂ) (hB : Integrable B AddCircle.haarAddCircle)
    (K : ℝ) (hK : ∀ x, ‖B x‖ ≤ K) :
    ‖∑ j ∈ s, ∑ k ∈ s, (conj (z j)*z k)*fourierCoeff B (j-k)‖ ≤
      K * ∑ j ∈ s, ‖z j‖^2 := by
  rw [← weighted_form s z B hB]
  have hcont : Continuous (poly s z) := by
    unfold poly
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (fourier j).continuous
  have hb : Integrable (fun x : UnitAddCircle => K * ‖poly s z x‖^2) AddCircle.haarAddCircle :=
    (continuous_const.mul (hcont.norm.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ x : UnitAddCircle, K*‖poly s z x‖^2 ∂AddCircle.haarAddCircle := by
      apply norm_integral_le_of_norm_le hb
      apply ae_of_all
      intro x
      rw [norm_mul, norm_mul, Complex.norm_conj, ← sq]
      exact mul_le_mul_of_nonneg_right (hK x) (sq_nonneg _)
    _ = _ := by rw [integral_const_mul, real_parseval]

end FarPrimeDyadic


namespace FarPrimeDyadic

theorem first_bernoulli_bound (x : UnitAddCircle) : |periodizedBernoulli 1 x| ≤ 1 / 2 := by
  let y := AddCircle.equivIco (1 : ℝ) 0 x
  change |bernoulliFun 1 (y : ℝ)| ≤ 1 / 2
  rw [bernoulliFun_one, abs_le]
  obtain ⟨h0, h1⟩ := y.property
  constructor <;> linarith

end FarPrimeDyadic


open Finset MeasureTheory
open scoped ComplexConjugate
namespace FarPrimeDyadic

theorem triangle_double (s : Finset ℤ) (f : ℤ → ℤ → ℝ) (hdiag : ∀ i, f i i = 0)
    (hs : ∀ i j, f i j = f j i) :
    (∑ i ∈ s, ∑ j ∈ s, f i j) = 2 * ∑ i ∈ s, ∑ j ∈ s with i < j, f i j := by
  classical
  have hsplit (i j : ℤ) :
      f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt.mpr hij.le]
    · simp [hdiag]
    · simp [hji, not_lt.mpr hji.le]
  have halign (i j : ℤ) :
      (if i < j then f j i else 0) = (if i < j then f i j else 0) := by rw [hs j i]
  have hflip : (∑ i ∈ s, ∑ j ∈ s, if j < i then f i j else 0) =
      ∑ i ∈ s, ∑ j ∈ s, if i < j then f i j else 0 := by
    rw [sum_comm]; simp_rw [halign]
  calc
    _ = (∑ i ∈ s, ∑ j ∈ s, if i < j then f i j else 0) +
          (∑ i ∈ s, ∑ j ∈ s, if j < i then f i j else 0) := by
      simp only [← sum_add_distrib]
      exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => hsplit i j))
    _ = _ := by rw [hflip, two_mul]; simp only [sum_filter]

theorem finite_hilbert (s : Finset ℤ) (z : ℤ → ℂ) :
    |∑ i ∈ s, ∑ j ∈ s with i < j,
      (conj (z i)*z j).im / ((j:ℝ)-(i:ℝ))| ≤ (Real.pi/2) * ∑ j ∈ s, ‖z j‖^2 := by
  let B : UnitAddCircle → ℂ := ((↑) : ℝ → ℂ) ∘ periodizedBernoulli 1
  let F (i j : ℤ) := (conj (z i)*z j).im / ((j:ℝ)-(i:ℝ))
  let S : ℂ := ∑ i ∈ s, ∑ j ∈ s, (conj (z i)*z j) * fourierCoeff B (i-j)
  have hdiag (i : ℤ) : F i i = 0 := by simp [F]
  have hsym (i j : ℤ) : F i j = F j i := by
    simp only [F, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    rw [show (i:ℝ)-j = -((j:ℝ)-i) by ring]
    simp only [div_eq_mul_inv, inv_neg]
    ring
  have hr (i j : ℤ) : ((conj (z i)*z j) * fourierCoeff B (i-j)).re = F i j / (2*Real.pi) := by
    rw [show B = ((↑) : ℝ → ℂ) ∘ periodizedBernoulli 1 by rfl, bernoulli_pair]
    dsimp only [F]
    rw [Int.cast_sub, show (i:ℝ)-j = -((j:ℝ)-i) by ring]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_neg]
    ring
  have hre : S.re = (∑ i ∈ s, ∑ j ∈ s with i < j, F i j) / Real.pi := by
    simp only [S, Complex.re_sum, hr, ← sum_div]
    rw [triangle_double s F hdiag hsym]
    ring
  have hbound : ‖S‖ ≤ (1/2:ℝ) * ∑ j ∈ s, ‖z j‖^2 := by
    apply bounded_form s z B bernoulli_integrable
    intro x
    simpa only [B, Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using first_bernoulli_bound x
  have h := (Complex.abs_re_le_norm S).trans hbound
  rw [hre, abs_div, abs_of_pos Real.pi_pos] at h
  have hv := (div_le_iff₀ Real.pi_pos).mp h
  change |∑ i ∈ s, ∑ j ∈ s with i < j, F i j| ≤ _
  calc
    _ ≤ _ := hv
    _ = _ := by ring

end FarPrimeDyadic

namespace FarPrimeDyadic


/-- Error on reciprocal logarithmic differences in two bins d places apart. -/
theorem reciprocal_error {h d s : ℝ} (hh : 0 < h) (hd : 2 ≤ d)
    (hl : (d - 1) * h ≤ s) (hu : s ≤ (d + 1) * h) :
    |1 / s - 1 / (h*d)| ≤ 1 / (h*d*(d-1)) := by
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d-1 := by linarith
  have hs : 0 < s := lt_of_lt_of_le (mul_pos hd1 hh) hl
  have hp := mul_pos hh hd0
  have ha : |h*d - s| ≤ h := by
    apply abs_le.mpr
    constructor <;> nlinarith
  calc
    |1 / s - 1 / (h*d)| = |h*d-s| / (s*(h*d)) := by
      rw [show 1 / s - 1 / (h*d) = (h*d-s)/(s*(h*d)) by
        field_simp [hs.ne', hh.ne', hd0.ne'] <;> ring,
        abs_div, abs_of_pos (mul_pos hs hp)]
    _ ≤ h / (s*(h*d)) := by gcongr
    _ ≤ 1 / (h*d*(d-1)) := by
      apply (div_le_div_iff₀ (mul_pos hs hp) (mul_pos hp hd1)).2
      calc
        h*(h*d*(d-1)) = ((d-1)*h)*(h*d) := by ring
        _ ≤ s*(h*d) := mul_le_mul_of_nonneg_right hl hp.le
        _ = 1*(s*(h*d)) := by ring

/-- Telescoping discrete tail, with no analytic convergence lemma. -/
theorem telescoping (n : ℕ) :
    (∑ j ∈ range n, (1 : ℝ)/(((j:ℝ)+1)*((j:ℝ)+2))) = 1-1/((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    have ha : (n:ℝ)+1 ≠ 0 := by positivity
    have hb : (n:ℝ)+2 ≠ 0 := by positivity
    have h : ((n:ℝ)+1)+1 = (n:ℝ)+2 := by ring
    rw [h]
    field_simp [ha,hb] <;> ring

/-- A discrete shift does not cost more than the whole squared mass.
The index set s may be any subset of [0,L) whose translates stay in [0,L). -/
theorem shifted_mass (w : ℕ → ℝ) (s : Finset ℕ) (d L : ℕ)
    (h0 : s ⊆ range L) (hd : ∀ j ∈ s, j+d < L) :
    (∑ j ∈ s, w j * w (j+d)) ≤ ∑ j ∈ range L, (w j)^2 := by
  classical
  have hleft : (∑ j ∈ s, (w j)^2) ≤ ∑ j ∈ range L, (w j)^2 :=
    sum_le_sum_of_subset_of_nonneg h0 (fun a _ _ => sq_nonneg _)
  have him : s.image (fun j => j+d) ⊆ range L := by
    rintro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (hd j hj)
  have hright : (∑ j ∈ s, (w (j+d))^2) ≤ ∑ j ∈ range L, (w j)^2 := by
    calc
      _ = ∑ j ∈ s.image (fun j => j+d), (w j)^2 := by
        symm
        apply sum_image
        intro i _ j _ hij
        exact Nat.add_right_cancel hij
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg him (fun a _ _ => sq_nonneg _)
  have ht : (∑ j ∈ s, 2*(w j*w (j+d))) ≤
      ∑ j ∈ s, ((w j)^2 + (w (j+d))^2) := by
    apply sum_le_sum
    intro j _
    nlinarith [sq_nonneg (w j - w (j+d))]
  rw [← mul_sum, sum_add_distrib] at ht
  linarith


end FarPrimeDyadic

namespace FarPrimeDyadic


theorem prime_mass (s : Finset ℕ) (j : ℕ)
    (hs : ∀ p ∈ s, 2 ^ j ≤ p ∧ p ≤ 2 ^ (j + 1) ∧ p.Prime) :
    (∑ p ∈ s, Real.log (p : ℝ) ^ 2 / (p : ℝ)) ≤
        4 * Real.log 2 ^ 2 * ((j : ℝ) + 1) := by
  let L : ℝ := 2 ^ j
  let B : ℝ := ((j : ℝ) + 1) * Real.log 2
  have hL : 0 < L := by dsimp [L]; positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2:ℕ) by norm_num, Real.log_pow]
    norm_num
  have hpoint (p : ℕ) (hp : p ∈ s) :
      Real.log (p : ℝ) ^ 2 / (p : ℝ) ≤ (B / L) * Real.log (p : ℝ) := by
    obtain ⟨hlo, hhi, hpr⟩ := hs p hp
    have hLo : L ≤ (p : ℝ) := by dsimp [L]; exact_mod_cast hlo
    have hHi : (p : ℝ) ≤ (2 : ℝ)^(j+1) := by exact_mod_cast hhi
    have hp0 : (0:ℝ) < p := lt_of_lt_of_le hL hLo
    have hlog : Real.log (p:ℝ) ≤ B := by
      calc
        _ ≤ Real.log ((2:ℝ)^(j+1)) := Real.log_le_log hp0 hHi
        _ = B := by simp [Real.log_pow, B]
    have hd : Real.log p / (p:ℝ) ≤ B/L := by
      calc
        _ ≤ B / (p:ℝ) := div_le_div_of_nonneg_right hlog hp0.le
        _ ≤ B/L := div_le_div_of_nonneg_left hB hL hLo
    calc
      _ = Real.log (p:ℝ) * (Real.log (p:ℝ)/p) := by ring
      _ ≤ _ := by
        rw [mul_comm (B/L)]
        exact mul_le_mul_of_nonneg_left hd (Real.log_natCast_nonneg p)
  have hsub : s ⊆ Nat.primesLE (2^(j+1)) := by
    intro p hp
    exact Nat.mem_primesLE.mpr (hs p hp).2
  have hlogs : (∑ p ∈ s, Real.log (p:ℝ)) ≤ (2 * Real.log 2) * (2*L) := by
    calc
      _ ≤ ∑ p ∈ Nat.primesLE (2^(j+1)), Real.log (p:ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.log_natCast_nonneg p)
      _ = Chebyshev.theta (((2:ℕ)^(j+1):ℕ):ℝ) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
      _ ≤ Real.log 4 * (((2:ℕ)^(j+1):ℕ):ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
      _ = _ := by rw [h4]; simp [L, pow_succ, mul_comm]
  calc
    _ ≤ ∑ p ∈ s, (B/L) * Real.log (p:ℝ) := sum_le_sum hpoint
    _ = (B/L) * (∑ p ∈ s, Real.log (p:ℝ)) := (mul_sum s _ _).symm
    _ ≤ (B/L) * ((2*Real.log 2)*(2*L)) := mul_le_mul_of_nonneg_left hlogs (div_nonneg hB hL.le)
    _ = _ := by
      field_simp [hL.ne']
      dsimp [B]
      ring

theorem squared_mass (W : ℕ → ℝ) (K : ℕ) (h X : ℝ)
    (hh : 0 < h) (hX : 0 ≤ X) (hK : ((K:ℝ)+1)*h ≤ 2*X)
    (hn : ∀ j ∈ range (K+1), 0 ≤ W j)
    (hw : ∀ j ∈ range (K+1), W j ≤ 4*h^2*((j:ℝ)+1)) :
    (∑ j ∈ range (K+1), (W j)^2) ≤ 128*h*X^3 := by
  have hbound (j : ℕ) (hj : j ∈ range (K+1)) :
      (W j)^2 ≤ (4*h^2*((K:ℝ)+1))^2 := by
    have hle : (j:ℝ) ≤ (K:ℝ) := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    have hu : W j ≤ 4*h^2*((K:ℝ)+1) := by
      exact (hw j hj).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    exact pow_le_pow_left₀ (hn j hj) hu 2
  calc
    _ ≤ ∑ _j ∈ range (K+1), (4*h^2*((K:ℝ)+1))^2 := sum_le_sum hbound
    _ = 16*h*((((K:ℝ)+1)*h)^3) := by simp; ring
    _ ≤ 16*h*((2*X)^3) := by gcongr
    _ = _ := by ring

end FarPrimeDyadic

namespace FarPrimeDyadic


def primesInBin (N j : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun p => p.Prime ∧ Nat.log 2 p = j

theorem bin_bounds {N j p : ℕ} (hp : p ∈ primesInBin N j) :
    2^j ≤ p ∧ p < 2^(j+1) ∧ p.Prime := by
  obtain ⟨_,hpr,rfl⟩ := mem_filter.mp hp
  exact ⟨Nat.pow_log_le_self 2 hpr.ne_zero, Nat.lt_pow_succ_log_self (by decide) p, hpr⟩

theorem bin_log {N j p : ℕ} (hp : p ∈ primesInBin N j) :
    (j:ℝ)*Real.log 2 ≤ Real.log (p:ℝ) ∧
      Real.log (p:ℝ) < ((j:ℝ)+1)*Real.log 2 := by
  obtain ⟨hlo,hhi,hpr⟩ := bin_bounds hp
  have hLo : (2:ℝ)^j ≤ p := by exact_mod_cast hlo
  have hHi : (p:ℝ) < (2:ℝ)^(j+1) := by exact_mod_cast hhi
  constructor
  · simpa [Real.log_pow] using Real.log_le_log (by positivity : 0 < (2:ℝ)^j) hLo
  · have hp0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
    simpa [Real.log_pow] using Real.log_lt_log hp0 hHi

theorem cutoff_size {N : ℕ} (hN : 2 ≤ N) :
    (((Nat.log 2 N : ℕ) : ℝ) + 1) * Real.log 2 ≤ 2*Real.log (N:ℝ) := by
  have hLo : (2:ℝ)^(Nat.log 2 N) ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hsmall := Real.log_le_log (by positivity : 0 < (2:ℝ)^(Nat.log 2 N)) hLo
  rw [Real.log_pow] at hsmall
  have hbase : Real.log 2 ≤ Real.log (N:ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  nlinarith

theorem no_same {N j p q : ℕ} (hp : p ∈ primesInBin N j) (hq : q ∈ primesInBin N j) :
    ¬ 2*p < q := by
  have a := (bin_bounds hp).1
  have b := (bin_bounds hq).2.1
  rw [pow_succ] at b
  omega

theorem deep_far {N j k p q : ℕ} (hp : p ∈ primesInBin N j) (hq : q ∈ primesInBin N k)
    (hjk : j+2 ≤ k) : 2*p < q := by
  have a := (bin_bounds hp).2.1
  have b := (bin_bounds hq).1
  have c : (2:ℕ)^(j+2) ≤ 2^k := Nat.pow_le_pow_right (by decide) hjk
  rw [show j+2 = (j+1)+1 by omega, pow_succ] at c
  omega

theorem gap_window {N j d p q : ℕ} (hp : p ∈ primesInBin N j) (hq : q ∈ primesInBin N (j+d)) :
    ((d:ℝ)-1)*Real.log 2 < Real.log (q:ℝ) - Real.log (p:ℝ) ∧
    Real.log (q:ℝ) - Real.log (p:ℝ) < ((d:ℝ)+1)*Real.log 2 := by
  obtain ⟨hpl,hpu⟩ := bin_log hp
  obtain ⟨hql,hqu⟩ := bin_log hq
  push_cast at hql hqu
  constructor <;> nlinarith

end FarPrimeDyadic

namespace FarPrimeDyadic
open Finset
open scoped ComplexConjugate

def primesTo (N : ℕ) := (Icc 1 N).filter Nat.Prime
def binIds (N : ℕ) := range (Nat.log 2 N + 1)

theorem reindex {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ → A) :
    (∑ j ∈ binIds N, ∑ p ∈ primesInBin N j, f p) = ∑ p ∈ primesTo N, f p := by
  have h (p : ℕ) (hp : p ∈ primesTo N) : Nat.log 2 p ∈ binIds N :=
    mem_range.mpr <| Nat.lt_succ_of_le <| Nat.log_mono_right (mem_Icc.mp (mem_filter.mp hp).1).2
  simpa only [primesInBin, primesTo, filter_filter] using sum_fiberwise_of_maps_to h f

theorem pair_reindex (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ primesTo N, ∑ q ∈ primesTo N, f p q) =
      ∑ j ∈ binIds N, ∑ k ∈ binIds N, ∑ p ∈ primesInBin N j, ∑ q ∈ primesInBin N k, f p q := by
  rw [← reindex N (fun p => ∑ q ∈ primesTo N, f p q)]
  apply sum_congr rfl
  intro j hj
  calc
    _ = ∑ p ∈ primesInBin N j, ∑ k ∈ binIds N, ∑ q ∈ primesInBin N k, f p q :=
      sum_congr rfl (fun p _ => (reindex N (f p)).symm)
    _ = _ := sum_comm

theorem catalog_reindex (N : ℕ) (w : ℕ → ℝ) (g : ℕ → ℕ → ℝ) :
    (∑ x ∈ (Icc 1 N ×ˢ Icc 1 N).filter (fun x => 2*x.1 < x.2),
       (if x.1.Prime then w x.1 else 0) * (if x.2.Prime then w x.2 else 0) * g x.1 x.2) =
    ∑ j ∈ binIds N, ∑ k ∈ binIds N, ∑ p ∈ primesInBin N j, ∑ q ∈ primesInBin N k,
        if 2*p < q then w p * w q * g p q else 0 := by
  rw [← pair_reindex N (fun p q => if 2*p < q then w p*w q*g p q else 0)]
  simp only [sum_filter, sum_product, primesTo]
  apply sum_congr rfl
  intro p hp
  by_cases h : p.Prime
  · simp only [h, if_true]
    apply sum_congr rfl
    intro q hq
    by_cases hh : q.Prime <;> by_cases hq' : 2*p < q <;> simp [hh,hq']
  · simp [h]

noncomputable def phase (w : ℕ → ℝ) (T : ℝ) (p : ℕ) : ℂ :=
  (w p : ℂ) * Complex.exp (((T*Real.log (p:ℝ):ℝ):ℂ)*Complex.I)

noncomputable def blockPhase (N j : ℕ) (w : ℕ → ℝ) (T : ℝ) : ℂ :=
  ∑ p ∈ primesInBin N j, phase w T p

theorem phase_pair (w : ℕ → ℝ) (T : ℝ) (p q : ℕ) :
  (conj (phase w T p) * phase w T q).im =
    w p*w q*Real.sin (T*(Real.log (q:ℝ)-Real.log (p:ℝ))) := by
  have hc (x : ℝ) : conj (Complex.exp ((x:ℂ)*Complex.I)) =
      Complex.exp (-((x:ℂ)*Complex.I)) := by
    rw [← Complex.exp_conj]; simp
  simp only [phase, map_mul, Complex.conj_ofReal, hc]
  have hangle : -(((T*Real.log (p:ℝ):ℝ):ℂ)*Complex.I) +
      ((T*Real.log (q:ℝ):ℝ):ℂ)*Complex.I =
      ((T*(Real.log (q:ℝ)-Real.log (p:ℝ)):ℝ):ℂ)*Complex.I := by push_cast; ring
  have hr : (w p:ℂ)*Complex.exp (-(((T*Real.log (p:ℝ):ℝ):ℂ)*Complex.I)) *
      ((w q:ℂ)*Complex.exp (((T*Real.log (q:ℝ):ℝ):ℂ)*Complex.I)) =
      ((w p*w q:ℝ):ℂ)*Complex.exp (((T*(Real.log (q:ℝ)-Real.log (p:ℝ)):ℝ):ℂ)*Complex.I) := by
    rw [← hangle, Complex.exp_add, Complex.ofReal_mul (w p) (w q)]; ring
  rw [hr, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]

theorem phase_sum (N j k : ℕ) (w : ℕ → ℝ) (T : ℝ) :
    (conj (blockPhase N j w T) * blockPhase N k w T).im =
    ∑ p ∈ primesInBin N j, ∑ q ∈ primesInBin N k,
      w p*w q * Real.sin (T*(Real.log (q:ℝ)-Real.log (p:ℝ))) := by
  simp only [blockPhase, map_sum]
  rw [sum_mul]
  simp only [mul_sum, Complex.im_sum, phase_pair]

end FarPrimeDyadic


namespace FarPrimeDyadic
open Finset

theorem upper_shift (L : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ j ∈ range L, ∑ k ∈ range L with j < k, f j k) =
    ∑ d ∈ range L with 0 < d, ∑ j ∈ range L with j+d < L, f j (j+d) := by
  classical
  have row (j : ℕ) :
      (∑ k ∈ range L with j < k, f j k) =
        ∑ d ∈ range L with 0 < d ∧ j+d < L, f j (j+d) := by
    apply sum_nbij' (fun k => k-j) (fun d => j+d)
    · intro k hk
      simp only [mem_filter, mem_range] at hk ⊢
      omega
    · intro d hd
      simp only [mem_filter, mem_range] at hd ⊢
      omega
    · intro k hk
      simp only [mem_filter, mem_range] at hk
      change j+(k-j)=k
      omega
    · intro d hd
      simp
    · intro k hk
      have h := (mem_filter.mp hk).2
      simp [Nat.add_sub_of_le h.le]
  simp_rw [row]
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  by_cases h : 0 < d <;> simp [h]

noncomputable def shape (d : ℕ) : ℝ :=
  if d=1 then 2 else 1 / ((d:ℝ)*((d:ℝ)-1))

theorem shape_nonneg {d : ℕ} (hd : 0 < d) : 0 ≤ shape d := by
  by_cases h : d=1
  · simp [shape,h]
  · have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    exact (if_neg h : shape d = _).ge.trans' (div_nonneg (by norm_num) (mul_nonneg (by positivity) (sub_nonneg.mpr h1)))

theorem shape_sum (L : ℕ) : (∑ d ∈ range L with 0 < d, shape d) ≤ 3 := by
  classical
  have all : (∑ d ∈ range L with 0 < d, shape d) = ∑ d ∈ range L, shape d := by
    rw [sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases hd : 0 < d
    · simp [hd]
    · have : d = 0 := by omega
      simp [this, shape]
  rw [all]
  cases L with
  | zero => simp
  | succ L =>
    cases L with
    | zero => norm_num [shape]
    | succ n =>
      have a : (∑ d ∈ range 2, shape d) = 2 := by norm_num [sum_range_succ, shape]
      have b (j : ℕ) : shape (2+j) = 1/(((j:ℝ)+1)*((j:ℝ)+2)) := by
        rw [shape, if_neg (by omega : 2+j ≠ 1)]
        push_cast
        congr 1
        ring
      rw [show n+1+1 = 2+n by omega, sum_range_add, a]
      simp_rw [b]
      rw [telescoping]
      have h : 0 ≤ 1/((n:ℝ)+1) := by positivity
      linarith

theorem all_error (L : ℕ) (w : ℕ → ℝ) (E : ℕ → ℕ → ℝ) (h : ℝ) (hh : 0 < h)
    (hlocal : ∀ j k, j < k → k < L →
        |E j k| ≤ (shape (k-j)/h)*(w j*w k)) :
    |∑ j ∈ range L, ∑ k ∈ range L with j < k, E j k| ≤
        (3/h) * ∑ j ∈ range L, (w j)^2 := by
  classical
  let U : ℝ := ∑ j ∈ range L, (w j)^2
  have hU : 0 ≤ U := sum_nonneg fun _ _ => sq_nonneg _
  rw [upper_shift]
  calc
    _ ≤ ∑ d ∈ range L with 0 < d, |∑ j ∈ range L with j+d < L, E j (j+d)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ range L with 0 < d, (shape d/h)*U := by
      apply sum_le_sum
      intro d hd
      obtain ⟨_,hpos⟩ := mem_filter.mp hd
      let S := (range L).filter (fun j => j+d < L)
      have point (j : ℕ) (hj : j ∈ S) : |E j (j+d)| ≤ (shape d/h)*(w j*w (j+d)) := by
        simpa using hlocal j (j+d) (by omega) (mem_filter.mp hj).2
      calc
        _ ≤ ∑ j ∈ S, |E j (j+d)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ S, (shape d/h)*(w j*w (j+d)) := sum_le_sum point
        _ = (shape d/h) * ∑ j ∈ S, w j*w (j+d) := (mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (shifted_mass w S d L (filter_subset _ _) (fun j hj => (mem_filter.mp hj).2)) (div_nonneg (shape_nonneg hpos) hh.le)
    _ = ((∑ d ∈ range L with 0 < d, shape d)/h)*U := by rw [sum_div, sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (shape_sum _) hh.le) hU

end FarPrimeDyadic


namespace FarPrimeDyadic
open Finset
open scoped ComplexConjugate

theorem no_backward {N j k p q : ℕ} (hp : p ∈ primesInBin N j) (hq : q ∈ primesInBin N k)
    (hkj : k ≤ j) : ¬ 2*p < q := by
  have a := (bin_bounds hp).1
  have b := (bin_bounds hq).2.1
  have c : (2:ℕ)^k ≤ 2^j := Nat.pow_le_pow_right (by decide) hkj
  rw [pow_succ] at b
  omega

theorem far_log {p q : ℕ} (hp : 0 < p) (hf : 2*p < q) :
    Real.log 2 < Real.log (q:ℝ) - Real.log (p:ℝ) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hl : (2:ℝ)*(p:ℝ) < (q:ℝ) := by exact_mod_cast hf
  have hh := Real.log_lt_log (mul_pos (by norm_num) hp') hl
  rw [Real.log_mul (by norm_num) hp'.ne'] at hh
  linarith

theorem local_kernel {N j d p q : ℕ} (hd : 0 < d)
    (hp : p ∈ primesInBin N j) (hq : q ∈ primesInBin N (j+d)) (T : ℝ) :
    let t := Real.log (q:ℝ)-Real.log (p:ℝ)
    |(if 2*p < q then Real.sin (T*t)/t else 0) - Real.sin (T*t)/(Real.log 2*(d:ℝ))| ≤
        shape d / Real.log 2 := by
  intro t
  let h := Real.log 2
  have hh : 0 < h := Real.log_pos (by norm_num)
  let u := Real.sin (T*t)
  have hu : |u| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  by_cases hd1 : d=1
  · subst d
    have hr : |(if 2*p < q then u/t else 0)| ≤ 1/h := by
      split_ifs with hf
      · have ht : h < t := far_log (bin_bounds hp).2.2.pos hf
        rw [abs_div, abs_of_pos (lt_trans hh ht)]
        exact div_le_div₀ (by norm_num) hu hh ht.le
      · simpa using (one_div_nonneg.mpr hh.le)
    have hu' : |u/h| ≤ 1/h := by rw [abs_div, abs_of_pos hh]; exact div_le_div_of_nonneg_right hu hh.le
    change |(if 2*p < q then u/t else 0) - u/(h*(1:ℕ))| ≤ shape 1/h
    rw [Nat.cast_one, mul_one, show shape 1 = 2 by simp [shape]]
    calc
      _ ≤ |(if 2*p < q then u/t else 0)| + |u/h| := abs_sub _ _
      _ ≤ 1/h + 1/h := add_le_add hr hu'
      _ = _ := by ring
  · have hd2 : 2 ≤ d := by omega
    have hf : 2*p < q := deep_far hp hq (by omega)
    obtain ⟨hl,hr⟩ := gap_window hp hq
    have hb : |1/t - 1/(h*(d:ℝ))| ≤ 1/(h*(d:ℝ)*((d:ℝ)-1)) :=
      reciprocal_error hh (by exact_mod_cast hd2) hl.le hr.le
    rw [if_pos hf, shape, if_neg hd1]
    change |u/t - u/(h*(d:ℝ))| ≤ _
    rw [show u/t - u/(h*(d:ℝ)) = u*(1/t-1/(h*(d:ℝ))) by ring, abs_mul]
    calc
      _ ≤ 1*(1/(h*(d:ℝ)*((d:ℝ)-1))) := mul_le_mul hu hb (abs_nonneg _) (by norm_num)
      _ = _ := by dsimp only [h]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem phase_norm (w : ℕ → ℝ) (T : ℝ) (p : ℕ) : ‖phase w T p‖ = |w p| := by
  rw [phase, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero, mul_one]

theorem phase_mass (N j : ℕ) (w : ℕ → ℝ) (T : ℝ) (hw : ∀ p, 0 ≤ w p) :
    ‖blockPhase N j w T‖ ≤ ∑ p ∈ primesInBin N j, w p := by
  calc
    _ ≤ ∑ p ∈ primesInBin N j, ‖phase w T p‖ := norm_sum_le _ _
    _ = _ := sum_congr rfl (fun p _ => (phase_norm w T p).trans (abs_of_nonneg (hw p)))

theorem sum_error {s t : Finset ℕ} (F G : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (C : ℝ)
    (hp : ∀ p ∈ s, ∀ q ∈ t, |F p q-G p q| ≤ C*(w p*w q)) :
    |(∑ p ∈ s, ∑ q ∈ t, F p q) - ∑ p ∈ s, ∑ q ∈ t, G p q| ≤
      C*((∑ p ∈ s, w p)*(∑ q ∈ t, w q)) := by
  simp_rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ s, |∑ q ∈ t, (F p q-G p q)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ s, ∑ q ∈ t, C*(w p*w q) := by
      apply sum_le_sum
      intro p hps
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (hp p hps))
    _ = C*((∑ p ∈ s, w p)*(∑ q ∈ t, w q)) := by rw [sum_mul]; simp only [mul_sum]

end FarPrimeDyadic


namespace FarPrimeDyadic
open Finset
open scoped ComplexConjugate
noncomputable def raw (N j k : ℕ) (w : ℕ → ℝ) (T : ℝ) : ℝ :=
  ∑ p ∈ primesInBin N j, ∑ q ∈ primesInBin N k,
    if 2*p < q then w p*w q*
      (Real.sin (T*(Real.log (q:ℝ)-Real.log (p:ℝ))) / (Real.log (q:ℝ)-Real.log (p:ℝ))) else 0

noncomputable def ideal (N j k : ℕ) (w : ℕ → ℝ) (T : ℝ) : ℝ :=
  (conj (blockPhase N j w T) * blockPhase N k w T).im /
       (Real.log 2 * ((k:ℝ)-(j:ℝ)))

theorem raw_zero (N j k : ℕ) (w : ℕ → ℝ) (T : ℝ) (hkj : k ≤ j) : raw N j k w T = 0 := by
  apply sum_eq_zero
  intro p hp
  apply sum_eq_zero
  intro q hq
  rw [if_neg (no_backward hp hq hkj)]

theorem ideal_expand (N j k : ℕ) (w : ℕ → ℝ) (T : ℝ) :
    ideal N j k w T = ∑ p ∈ primesInBin N j, ∑ q ∈ primesInBin N k, w p*w q*
      (Real.sin (T*(Real.log (q:ℝ)-Real.log (p:ℝ))) /
        (Real.log 2*((k:ℝ)-(j:ℝ)))) := by
  rw [ideal, phase_sum]
  simp only [sum_div, mul_div_assoc]

theorem block_estimate (N j k : ℕ) (w : ℕ → ℝ) (T : ℝ) (hjk : j < k) (hw : ∀ n, 0 ≤ w n) :
    |raw N j k w T - ideal N j k w T| ≤
       (shape (k-j)/Real.log 2) *
       ((∑ p ∈ primesInBin N j, w p)*(∑ q ∈ primesInBin N k, w q)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hjk.le
  have hd : 0 < d := by omega
  rw [raw, ideal_expand]
  simp only [Nat.add_sub_cancel_left, Nat.cast_add, add_sub_cancel_left]
  apply sum_error
  intro p hp q hq
  let t := Real.log (q:ℝ)-Real.log (p:ℝ)
  let u := Real.sin (T*t)
  have hw' : 0 ≤ w p*w q := mul_nonneg (hw p) (hw q)
  have hg : |(if 2*p < q then w p*w q*(u/t) else 0) -
      w p*w q*(u/(Real.log 2*(d:ℝ)))| =
      (w p*w q)*|(if 2*p < q then u/t else 0) - u/(Real.log 2*(d:ℝ))| := by
    by_cases hf : 2*p < q
    · simp only [if_pos hf, ← mul_sub, abs_mul, abs_of_nonneg hw']
    · simp only [if_neg hf, zero_sub, abs_neg, abs_mul, abs_of_nonneg hw']
  rw [hg]
  exact (mul_le_mul_of_nonneg_left (local_kernel hd hp hq T) hw').trans_eq (mul_comm _ _)

theorem natural_hilbert (L : ℕ) (z : ℕ → ℂ) :
    |∑ i ∈ range L, ∑ j ∈ range L with i < j,
      (conj (z i)*z j).im / ((j:ℝ)-(i:ℝ))| ≤ (Real.pi/2) * ∑ j ∈ range L, ‖z j‖^2 := by
  classical
  let s := (range L).image (fun i : ℕ => (i:ℤ))
  have hh := finite_hilbert s (fun i => z i.toNat)
  have castsum (f : ℤ → ℝ) : (∑ i ∈ s, f i) = ∑ j ∈ range L, f (j:ℤ) := by
    apply sum_image
    intro a _ b _ hab
    change (a:ℤ)=(b:ℤ) at hab
    omega
  have intLt (a b : ℕ) : ((a:ℤ)<(b:ℤ)) ↔ a < b := by omega
  simp_rw [sum_filter, castsum] at hh
  simpa only [Int.toNat_natCast, intLt, Int.cast_natCast, sum_filter] using hh

end FarPrimeDyadic

namespace FarPrimeDyadic
open Finset
open scoped ComplexConjugate

theorem far_final {N : ℕ} (hN : 2 ≤ N) (T : ℝ) :
    |∑ x ∈ (Icc 1 N ×ˢ Icc 1 N).filter (fun x => 2*x.1 < x.2),
       (if x.1.Prime then Real.log (x.1:ℝ)^2/(x.1:ℝ) else 0) *
       (if x.2.Prime then Real.log (x.2:ℝ)^2/(x.2:ℝ) else 0) *
       (Real.sin (T*(Real.log (x.2:ℝ)-Real.log (x.1:ℝ))) /
        (Real.log (x.2:ℝ)-Real.log (x.1:ℝ)))| ≤ 640 * Real.log (N:ℝ)^3 := by
  classical
  let h := Real.log 2
  let L := Nat.log 2 N + 1
  let w : ℕ → ℝ := fun n => Real.log (n:ℝ)^2/(n:ℝ)
  let W (j : ℕ) := ∑ p ∈ primesInBin N j, w p
  let U := ∑ j ∈ range L, (W j)^2
  let z (j : ℕ) := blockPhase N j w T
  let R := ∑ j ∈ range L, ∑ k ∈ range L with j < k, raw N j k w T
  let I := ∑ j ∈ range L, ∑ k ∈ range L with j < k, ideal N j k w T
  have hh : 0 < h := Real.log_pos (by norm_num)
  have hw (n : ℕ) : 0 ≤ w n := div_nonneg (sq_nonneg _) (by positivity)
  have hW (j : ℕ) : 0 ≤ W j := sum_nonneg (fun p _ => hw p)
  have hU : 0 ≤ U := sum_nonneg (fun _ _ => sq_nonneg _)
  have hg : (∑ j ∈ binIds N, ∑ k ∈ binIds N, raw N j k w T) = R := by
    change (∑ j ∈ range L, ∑ k ∈ range L, raw N j k w T) =
      ∑ j ∈ range L, ∑ k ∈ range L with j < k, raw N j k w T
    apply sum_congr rfl
    intro j _
    rw [sum_filter]
    apply sum_congr rfl
    intro k _
    by_cases hjk : j < k
    · simp [hjk]
    · simp [hjk, raw_zero N j k w T (by omega)]
  have hdev : |R - I| ≤ (3/h)*U := by
    dsimp only [R,I]
    simp_rw [← sum_sub_distrib]
    exact all_error L W (fun j k => raw N j k w T - ideal N j k w T) h hh
      (fun j k hjk _ => block_estimate N j k w T hjk hw)
  have hnorm : (∑ j ∈ range L, ‖z j‖^2) ≤ U :=
    sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (phase_mass N j w T hw) 2)
  have hscale : I = (∑ j ∈ range L, ∑ k ∈ range L with j < k, (conj (z j)*z k).im/((k:ℝ)-(j:ℝ)))/h := by
    dsimp only [I,ideal,z,h]
    simp only [sum_div]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hideal : |I| ≤ (2/h)*U := by
    rw [hscale, abs_div, abs_of_pos hh]
    have hhbt := natural_hilbert L z
    calc
      _ ≤ ((Real.pi/2)*(∑ j ∈ range L, ‖z j‖^2))/h := div_le_div_of_nonneg_right hhbt hh.le
      _ ≤ (2*U)/h := by
        apply div_le_div_of_nonneg_right _ hh.le
        exact mul_le_mul (by linarith [Real.pi_lt_four] : Real.pi/2 ≤ 2) hnorm
          (sum_nonneg (fun j _ => sq_nonneg _)) (by norm_num)
      _ = _ := by ring
  have hmass' : U ≤ 128*h*(Real.log (N:ℝ))^3 := by
    apply squared_mass W (Nat.log 2 N) h (Real.log (N:ℝ)) hh (Real.log_natCast_nonneg _) (cutoff_size hN) (fun j _ => hW j)
    intro j hj
    exact prime_mass (primesInBin N j) j (fun p hp =>
      ⟨(bin_bounds hp).1, (bin_bounds hp).2.1.le, (bin_bounds hp).2.2⟩)
  rw [catalog_reindex N w (fun p q => Real.sin (T*(Real.log (q:ℝ)-Real.log (p:ℝ))) /
        (Real.log (q:ℝ)-Real.log (p:ℝ)))]
  change |∑ j ∈ binIds N, ∑ k ∈ binIds N, raw N j k w T| ≤ _
  rw [hg]
  calc
    |R| = |(R-I)+I| := by rw [sub_add_cancel]
    _ ≤ |R-I| + |I| := abs_add_le _ _
    _ ≤ (3/h)*U + (2/h)*U := add_le_add hdev hideal
    _ = (5/h)*U := by ring
    _ ≤ (5/h)*(128*h*(Real.log (N:ℝ))^3) := mul_le_mul_of_nonneg_left hmass' (by positivity)
    _ = _ := by field_simp [hh.ne']; ring

end FarPrimeDyadic

theorem OMA.solution : OMA.R_mo_431751_R1.H2 := by
  refine ⟨640, 2, ?_⟩
  intro N hN T _hT
  exact FarPrimeDyadic.far_final hN T
