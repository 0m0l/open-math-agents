import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R1_H3_R1_H3_R1
import Mathlib

/-! References.
* E. E. Kummer, Ueber die Ergaenzungssaetze zu den allgemeinen Reciprocitaetsgesetzen, J. Reine Angew. Math. 44 (1852), 93-146
  (Kummer theorem: the p-adic valuation of a binomial coefficient counts the carries). -/

/-! Round 7 uses the finite Fourier identities and recovery obstruction from
Round 6. All statements about the parent use its literal chart predicate. -/

namespace Erdos142A5

open Real Set MvPolynomial
open scoped BigOperators NNReal

/-- The literal chart predicate in the target reduction. -/
def Chart (s N : ℕ) [NeZero N] (p : ℝ) (v : ZMod N → ℝ) : Prop :=
  ∃ (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
    (b : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
    (∀ z, b z ∈ Icc 0 1) ∧ (∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) ∧ LipschitzWith L b ∧
    d + log (2+L) ≤ p ∧ ∀ u, v u = ∑' z : Fin d → ℤ, b fun i => z i - aeval
      (Sum.elim (fun _ => (u.val : ℝ)) fun j => (z (j.castLE i.2.le) : ℝ)) (P i)

theorem Chart.mono {s N : ℕ} [NeZero N] {p q : ℝ} {v : ZMod N → ℝ}
    (hv : Chart s N p v) (hpq : p ≤ q) : Chart s N q v := by
  obtain ⟨d,w,P,b,L,hw,hwi,hP,hb,hs,hL,hp,he⟩ := hv
  exact ⟨d,w,P,b,L,hw,hwi,hP,hb,hs,hL,hp.trans hpq,he⟩

/-- At degree zero the chart has no integer slots, so its value is constant. -/
theorem Chart.degreeZero {N : ℕ} [NeZero N] {p : ℝ} {v : ZMod N → ℝ}
    (hv : Chart 0 N p v) : ∃ c ∈ Icc (0 : ℝ) 1, ∀ x, v x = c := by
  obtain ⟨d,w,P,b,L,hw,hwi,hP,hb,hs,hL,hp,he⟩ := hv
  have hd : d = 0 := by
    by_contra h
    obtain ⟨hl,hu⟩ := hwi ⟨0, Nat.pos_of_ne_zero h⟩
    omega
  subst d
  refine ⟨b Fin.elim0, hb _, fun x => ?_⟩
  rw [he x]
  refine (tsum_eq_single (Fin.elim0 : Fin 0 → ℤ) (fun z hz => ?_)).trans ?_
  · exact (hz (Subsingleton.elim _ _)).elim
  · exact congrArg b (Subsingleton.elim _ _)

private theorem constant_chart {s N : ℕ} [NeZero N] {p c : ℝ} (hp : 2 ≤ p)
    (hc : c ∈ Icc 0 1) (v : ZMod N → ℝ) (hv : ∀ x, v x = c) : Chart s N p v := by
  exact ⟨0, Fin.elim0, (fun i => Fin.elim0 i), fun _ => c, 0, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ => hc, fun _ _ i => Fin.elim0 i,
    LipschitzWith.const c,
    by simpa using (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by linarith : 2-1 ≤ p),
    by intro x; simp [hv]⟩

end Erdos142A5

namespace Erdos142A5.Round3

open Real Set
open scoped BigOperators ZMod

section Fourier

variable {N : ℕ} [NeZero N]

noncomputable def cyclicFourier (f : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  𝔼 x, ZMod.stdAddChar (-(x*k)) * f x

private theorem cyclicFourier_eq_dft (f : ZMod N → ℂ) (k : ZMod N) :
    cyclicFourier f k = (N : ℂ)⁻¹ * ZMod.dft f k := by
  simp [cyclicFourier, ZMod.dft_apply, Fintype.expect_eq_sum_div_card, div_eq_mul_inv, mul_comm]

private theorem conj_stdAddChar (x : ZMod N) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply]
  rw [AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

private theorem cyclicFourier_inverse (f : ZMod N → ℂ) (x : ZMod N) :
    ∑ k, ZMod.stdAddChar (x*k) * cyclicFourier f k = f x := by
  have h := congrFun ((ZMod.dft (N := N) (E := ℂ)).symm_apply_apply f) x
  rw [ZMod.invDFT_apply, smul_eq_mul] at h
  simpa only [cyclicFourier_eq_dft, smul_eq_mul, mul_left_comm (ZMod.stdAddChar _), ← Finset.mul_sum,
    mul_comm x] using h

theorem cyclicFourier_parseval (f : ZMod N → ℂ) :
    (∑ k, ‖cyclicFourier f k‖^2) = 𝔼 x, ‖f x‖^2 := by
  symm
  rw [← Complex.ofReal_inj]
  simp only [← Complex.normSq_eq_norm_sq, Complex.ofReal_expect, Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self]
  calc
    _ = 𝔼 x, star (f x) * ∑ k, ZMod.stdAddChar (x*k) * cyclicFourier f k := by
      simp only [cyclicFourier_inverse]
      rfl
    _ = ∑ k, (𝔼 x, star (f x) * ZMod.stdAddChar (x*k)) * cyclicFourier f k := by
      simp only [Finset.mul_sum]
      rw [Finset.expect_sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.expect_mul]
      simp only [mul_assoc]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      unfold cyclicFourier
      rw [map_expect (starRingEnd ℂ)]
      apply Finset.expect_congr rfl
      intro x _
      rw [map_mul (starRingEnd ℂ)]
      change star (f x) * ZMod.stdAddChar (x*k) =
        star (ZMod.stdAddChar (-(x*k))) * star (f x)
      rw [conj_stdAddChar, neg_neg, mul_comm]

theorem cyclicFourier_corr (f j : ZMod N → ℂ) (k : ZMod N) :
    cyclicFourier (fun h => 𝔼 x, f x * j (x+h)) k =
      cyclicFourier f (-k) * cyclicFourier j k := by
  unfold cyclicFourier
  rw [Fintype.expect_mul_expect]
  simp_rw [Finset.mul_expect]
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  calc
    _ = 𝔼 y, ZMod.stdAddChar (-((y-x)*k)) * (f x * j y) := by
      apply Fintype.expect_equiv (Equiv.addLeft x)
      intro h
      simp [add_comm x h]
    _ = _ := by
      apply Finset.expect_congr rfl
      intro y _
      rw [show -((y-x)*k) = -(x * -k) + -(y*k) by ring, AddChar.map_add_eq_mul]
      ring

theorem corr_secondMoment_of_spectrum (f j : ZMod N → ℂ) {A : ℝ}
    (hf : ∀ k, ‖cyclicFourier f k‖ ≤ A) :
    (𝔼 h, ‖𝔼 x, f x * j (x+h)‖^2) ≤ A^2 * (𝔼 x, ‖j x‖^2) := by
  rw [← cyclicFourier_parseval (fun h => 𝔼 x, f x * j (x+h)),
    ← cyclicFourier_parseval j, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [cyclicFourier_corr, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf _) _) (sq_nonneg _)

end Fourier


section Comparison

variable {N : ℕ} [NeZero N]

noncomputable def characterComponent (k : ZMod N) (imaginary : Bool) (x : ZMod N) : ℝ :=
  let z := ZMod.stdAddChar (-(x*k))
  if imaginary then z.im else z.re

noncomputable def positiveCharacterMask (k : ZMod N) (imaginary negative : Bool) (x : ZMod N) : ℝ :=
  (1 + (if negative then -1 else 1) * characterComponent k imaginary x) / 2

private theorem component_of_fourier (r : ZMod N → ℝ) (k : ZMod N) (imaginary : Bool) :
    (if imaginary then (cyclicFourier (fun x => (r x : ℂ)) k).im
      else (cyclicFourier (fun x => (r x : ℂ)) k).re) =
    𝔼 x, r x * characterComponent k imaginary x := by
  cases imaginary
  · simp only [cyclicFourier, characterComponent, Bool.false_eq_true, if_false, Complex.re_expect,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact Finset.expect_congr rfl fun _ _ => mul_comm _ _
  · simp only [cyclicFourier, characterComponent, if_true, Complex.im_expect,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    exact Finset.expect_congr rfl fun _ _ => mul_comm _ _

theorem spectrum_of_positive_masks (r : ZMod N → ℝ) {δ ρ : ℝ}
    (hMean : -δ ≤ 𝔼 x, r x)
    (hUpper : ∀ k i j, (𝔼 x, r x * positiveCharacterMask k i j x) ≤ ρ) :
    ∀ k, ‖cyclicFourier (fun x => (r x : ℂ)) k‖ ≤ 2 * (2*ρ+δ) := by
  intro k
  have hcomponent (imaginary : Bool) : |𝔼 x, r x * characterComponent k imaginary x| ≤
      2*ρ+δ := by
    have hp := hUpper k imaginary false
    have hn := hUpper k imaginary true
    have e₁ : (𝔼 x, r x * positiveCharacterMask k imaginary false x) =
        ((𝔼 x, r x) + (𝔼 x, r x * characterComponent k imaginary x))/2 := by
      rw [div_eq_mul_inv, ← Finset.expect_add_distrib, Finset.expect_mul]
      exact Finset.expect_congr rfl fun x _ => by simp [positiveCharacterMask]; ring
    have e₂ : (𝔼 x, r x * positiveCharacterMask k imaginary true x) =
        ((𝔼 x, r x) - (𝔼 x, r x * characterComponent k imaginary x))/2 := by
      rw [div_eq_mul_inv, ← Finset.expect_sub_distrib, Finset.expect_mul]
      exact Finset.expect_congr rfl fun x _ => by simp [positiveCharacterMask]; ring
    rw [e₁] at hp
    rw [e₂] at hn
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hr := hcomponent false
  have hi := hcomponent true
  rw [← component_of_fourier] at hr hi
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by simp at hr hi; linarith)

end Comparison

section Torus

open MvPolynomial MeasureTheory
open scoped NNReal

noncomputable def rightLength {d : ℕ}
    (mul : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (path : ℝ → (Fin d → ℝ)) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt
    (∑ i, (deriv (fun u => mul (path u) (-path t)) t i) ^ 2)

/--
The positive integer-orbit tests of Definition A.1, in adapted rational
exponential coordinates and with the height of the multiplication law as
the rational complexity parameter. This height and the bracket/basis
height in A.1 are polynomially related at fixed degree (Lemma A.2 and BCH).
The path inequality is the Lipschitz inequality for the quotient metric,
expressed using the right-lattice-invariant lift of the observable.
-/
def Niltest (s : ℕ) (q : ℝ) (v : ℤ → ℝ) : Prop :=
  (∀ t, v t ∈ Icc 0 1) ∧
  if s = 0 then ∃ c : ℝ, ∀ t, v t = c
  else
    ∃ (d : ℕ) (w : Fin d → ℕ)
      (law : Fin d → MvPolynomial (Fin d ⊕ Fin d) ℚ),
      (d : ℝ) ≤ q ∧ Monotone w ∧ (∀ i, w i ∈ Icc 1 s) ∧
      (∀ i, ∀ m ∈ (law i).support, m.weight (Sum.elim w w) ≤ w i ∧
        ((((law i).coeff m).num.natAbs : ℕ) : ℝ) ≤ exp q ∧
        (((law i).coeff m).den : ℝ) ≤ exp q) ∧
      let mul := fun x y i => eval₂ (algebraMap ℚ ℝ) (Sum.elim x y) (law i)
      (∀ x, mul x 0 = x ∧ mul 0 x = x) ∧
      (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
      (∀ (x : Fin d → ℝ) (a b : ℝ), mul (a • x) (b • x) = (a + b) • x) ∧
      ∃ (Γ : Set (Fin d → ℝ)) (ell : ℕ),
        (0 : Fin d → ℝ) ∈ Γ ∧
        (∀ x ∈ Γ, -x ∈ Γ) ∧
        (∀ x ∈ Γ, ∀ y ∈ Γ, mul x y ∈ Γ) ∧
        1 ≤ ell ∧ (ell : ℝ) ≤ exp q ∧
        (∀ z : Fin d → ℤ, (fun i => (ell : ℝ) * (z i : ℝ)) ∈ Γ) ∧
        (∀ x ∈ Γ, ∃ z : Fin d → ℤ, ∀ i, x i = (z i : ℝ) / ell) ∧
        (∃ B : ℝ, ∀ x, ∃ z ∈ Γ, ∀ i, |mul x z i| ≤ B) ∧
        ∃ (F : (Fin d → ℝ) → ℝ) (L : ℝ≥0) (P : Fin d → Polynomial ℝ),
          (∀ x, F x ∈ Icc 0 1) ∧
          log (3 + (L : ℝ)) ≤ q ∧
          (∀ x, ∀ z ∈ Γ, F (mul x z) = F x) ∧
          (∀ path : ℝ → (Fin d → ℝ), ContDiff ℝ 1 path →
            |F (path 1) - F (path 0)| ≤ L * rightLength mul path) ∧
          (∀ i, (P i).natDegree ≤ w i) ∧
          (∀ t, v t = F (fun i => (P i).eval (t : ℝ)))

/-- Restrict the integer orbit to canonical cyclic representatives. -/
def Test (s N : ℕ) [NeZero N] (q : ℝ) (v : ZMod N → ℝ) : Prop :=
  ∃ u : ℤ → ℝ, Niltest s q u ∧ ∀ x, v x = u x.val

theorem Niltest.mono {s : ℕ} {p q : ℝ} {u : ℤ → ℝ}
    (hu : Niltest s p u) (hpq : p ≤ q) : Niltest s q u := by
  unfold Niltest at hu ⊢
  refine ⟨hu.1, ?_⟩
  have h := hu.2
  by_cases hs : s = 0
  · simpa only [if_pos hs] using h
  · simp only [if_neg hs] at h ⊢
    obtain ⟨d,w,law,hd,hw,hwi,hcoeff,hone,hassoc,hscale,
      Γ,ell,hzero,hneg,hmul,hell,hell',hgrid₁,hgrid₂,hcompact,F,L,P,hF,hL,hFΓ,hLip,hP,hu'⟩ := h
    have hExp := exp_le_exp.mpr hpq
    refine ⟨d,w,law,hd.trans hpq,hw,hwi,?_,hone,hassoc,hscale,
      Γ,ell,hzero,hneg,hmul,hell,hell'.trans hExp,hgrid₁,hgrid₂,hcompact,
      F,L,P,hF,hL.trans hpq,hFΓ,hLip,hP,hu'⟩
    intro i m hm
    obtain ⟨hwgt,hnum,hden⟩ := hcoeff i m hm
    exact ⟨hwgt,hnum.trans hExp,hden.trans hExp⟩

theorem Test.mono {s N : ℕ} [NeZero N] {p q : ℝ} {v : ZMod N → ℝ}
    (hv : Test s N p v) (hpq : p ≤ q) : Test s N q v := by
  obtain ⟨u,hu,hv'⟩ := hv
  exact ⟨u,hu.mono hpq,hv'⟩

private theorem continuous_velocity {d : ℕ}
    (mul : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hmul : ∀ i, ContDiff ℝ 1 (fun p : (Fin d → ℝ) × (Fin d → ℝ) => mul p.1 p.2 i))
    (path : ℝ → Fin d → ℝ) (hp : ContDiff ℝ 1 path) (i : Fin d) :
    Continuous (fun t => deriv (fun u => mul (path u) (-path t) i) t) := by
  let g (p : (Fin d → ℝ) × (Fin d → ℝ)) := mul p.1 p.2 i
  have hg : ContDiff ℝ 1 g := hmul i
  have hEq (t : ℝ) :
      deriv (fun u => mul (path u) (-path t) i) t =
        fderiv ℝ g (path t, -path t) (deriv path t, 0) := by
    have hd := (hp.differentiable (by norm_num) t).hasDerivAt
    exact ((hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
      (hd.prodMk (hasDerivAt_const t (-path t)))).deriv
  simp only [hEq]
  apply Continuous.clm_apply
  · exact (hg.continuous_fderiv (by norm_num)).comp (hp.continuous.prodMk hp.continuous.neg)
  · exact hp.continuous_deriv_one.prodMk continuous_const

/-- Euclidean speed in right-translated coordinates is continuous for polynomial laws. -/
theorem continuous_rightSpeed {d : ℕ}
    (mul : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hmul : ∀ i, ContDiff ℝ 1 (fun p : (Fin d → ℝ) × (Fin d → ℝ) => mul p.1 p.2 i))
    (path : ℝ → Fin d → ℝ) (hp : ContDiff ℝ 1 path) :
    Continuous (fun t => Real.sqrt
      (∑ i, (deriv (fun u => mul (path u) (-path t) i) t)^2)) := by
  exact (continuous_finsetSum _ fun i _ => (continuous_velocity mul hmul path hp i).pow _).sqrt

theorem rightLength_eq_integral {d : ℕ}
    (mul : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hmul : ∀ i, ContDiff ℝ 1 (fun p : (Fin d → ℝ) × (Fin d → ℝ) => mul p.1 p.2 i))
    (path : ℝ → Fin d → ℝ) (hp : ContDiff ℝ 1 path) :
    rightLength mul path =
      ∫ t in (0 : ℝ)..1, Real.sqrt
        (∑ i, (deriv (fun u => mul (path u) (-path t) i) t)^2) := by
  unfold rightLength
  congr 1
  funext t
  have hc (i : Fin d) : DifferentiableAt ℝ (fun u => mul (path u) (-path t) i) t := by
    have hs : ContDiff ℝ 1 (fun u => (path u, -path t)) := hp.prodMk contDiff_const
    exact ((hmul i).comp hs).differentiable (by norm_num) t
  rw [deriv_pi hc]

private theorem distance_le_additive_length {d : ℕ}
    (path : ℝ → Fin d → ℝ) (hp : ContDiff ℝ 1 path) :
    dist (path 1) (path 0) ≤ rightLength (fun x y : Fin d → ℝ => x+y) path := by
  let mul (x y : Fin d → ℝ) := x+y
  change _ ≤ rightLength mul path
  have hm (i : Fin d) : ContDiff ℝ 1 (fun t : (Fin d → ℝ) × (Fin d → ℝ) => mul t.1 t.2 i) :=
    (contDiff_pi.mp contDiff_fst i).add (contDiff_pi.mp contDiff_snd i)
  rw [rightLength_eq_integral mul hm path hp]
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1,
      Real.sqrt (∑ i, (deriv (fun u => mul (path u) (-path t) i) t)^2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sqrt_nonneg _
  apply (dist_pi_le_iff hnonneg).mpr
  intro i
  let coordinate (t : ℝ) := path t i
  have hp' : ContDiff ℝ 1 coordinate := contDiff_pi.mp hp i
  have hdiff (t : ℝ) : DifferentiableAt ℝ coordinate t := hp'.differentiable (by norm_num) t
  have hder (t : ℝ) : deriv (fun u => mul (path u) (-path t) i) t = deriv coordinate t :=
    ((hdiff t).hasDerivAt.add_const (-(coordinate t))).deriv
  rw [Real.dist_eq]
  change |coordinate 1-coordinate 0| ≤ _
  rw [← intervalIntegral.integral_deriv_eq_sub (fun t _ => hdiff t)
    (hp'.continuous_deriv_one.intervalIntegrable 0 1)]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
  refine intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (hp'.continuous_deriv_one.abs.intervalIntegrable 0 1)
    ((continuous_rightSpeed _ hm _ hp).intervalIntegrable 0 1) ?_
  intro t _
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [← hder]
  exact Finset.single_le_sum (f := fun j => (deriv (fun u => mul (path u) (-path t) j) t)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- An ordinary polynomial orbit in a real torus gives a niltest. -/
theorem niltest_of_periodic {s d : ℕ} (hs : 0 < s)
    (w : Fin d → ℕ) (hw : Monotone w) (hwi : ∀ i, w i ∈ Icc 1 s)
    (P : Fin d → Polynomial ℝ) (hP : ∀ i, (P i).natDegree ≤ w i)
    (F : (Fin d → ℝ) → ℝ) (L : ℝ≥0) (hF : ∀ z, F z ∈ Icc 0 1)
    (hFΓ : ∀ (x : Fin d → ℝ) (a : Fin d → ℤ), F (x + fun i => (a i : ℝ)) = F x)
    (hFL : LipschitzWith L F) {q : ℝ} (hd : (d : ℝ) ≤ q)
    (hcost : log (3+(L : ℝ)) ≤ q) :
    Niltest s q (fun t => F (fun i => (P i).eval (t : ℝ))) := by
  classical
  let law (i : Fin d) : MvPolynomial (Fin d ⊕ Fin d) ℚ := X (Sum.inl i) + X (Sum.inr i)
  let Γ : Set (Fin d → ℝ) := Set.range (fun z : Fin d → ℤ => fun i => (z i : ℝ))
  have hq : 0 ≤ q := by linarith [show 0 ≤ (d : ℝ) by positivity]
  have he (x y : Fin d → ℝ) :
      (fun i => eval₂ (algebraMap ℚ ℝ) (Sum.elim x y) (law i)) = x+y := by
    funext i
    simp [law]
  refine ⟨fun _ => hF _, ?_⟩
  rw [if_neg hs.ne']
  refine ⟨d,w,law,hd,hw,hwi,?_,?_,?_,?_,Γ,1,?_,?_,?_,le_rfl,?_,?_,?_,?_,
    F,L,P,hF,hcost,?_,?_,hP,fun _ => rfl⟩
  · intro i m hm
    change m ∈ (X (Sum.inl i) + X (Sum.inr i) : MvPolynomial (Fin d ⊕ Fin d) ℚ).support at hm
    have hm' := support_add hm
    rw [support_X,support_X,Finset.mem_union,Finset.mem_singleton,Finset.mem_singleton] at hm'
    have hn : Finsupp.single (Sum.inr i) (1 : ℕ) ≠ Finsupp.single (Sum.inl i) 1 := by
      intro heq
      have h := congrArg (fun m : Fin d ⊕ Fin d →₀ ℕ => m (Sum.inl i)) heq
      simp at h
    rcases hm' with rfl | rfl <;> simp [law, coeff_X, hn, Ne.symm hn, Finsupp.weight_single, one_le_exp hq]
  · intro x
    simp [he]
  · intro x y z
    simp [he,add_assoc]
  · intro x a b
    simp [he,add_smul]
  · exact ⟨0, by funext i; simp⟩
  · rintro x ⟨z,rfl⟩
    exact ⟨-z, by funext i; simp⟩
  · rintro x ⟨a,rfl⟩ y ⟨b,rfl⟩
    dsimp only
    rw [he]
    exact ⟨a+b, by funext i; simp⟩
  · simpa using one_le_exp hq
  · intro z
    exact ⟨z,by simp⟩
  · rintro x ⟨z,rfl⟩
    exact ⟨z,by simp⟩
  · refine ⟨1,fun x => ?_⟩
    let z : Fin d → ℤ := fun i => -⌊x i⌋
    refine ⟨fun i => (z i : ℝ), ⟨z,rfl⟩, fun i => ?_⟩
    have he' := congrFun (he x (fun i => (z i : ℝ))) i
    dsimp only
    rw [he']
    change |x i + (-⌊x i⌋ : ℤ)| ≤ 1
    push_cast
    exact abs_le.mpr ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩
  · rintro x y ⟨a,rfl⟩
    dsimp only
    rw [he]
    exact hFΓ x a
  · intro path hp
    have he' : (fun x y i => eval₂ (algebraMap ℚ ℝ) (Sum.elim x y) (law i)) =
        fun x y : Fin d → ℝ => x+y := by funext x y; exact he x y
    rw [he']
    calc
      _ ≤ (L : ℝ) * dist (path 1) (path 0) := by
        simpa only [Real.dist_eq] using hFL.dist_le_mul (path 1) (path 0)
      _ ≤ _ := mul_le_mul_of_nonneg_left (distance_le_additive_length path hp) L.coe_nonneg

private noncomputable def trigonometricMask (imaginary negative : Bool) (y : ℝ) : ℝ :=
  let phase := 2 * Real.pi * y
  (1 + (if negative then -1 else 1) *
    (if imaginary then Real.sin phase else Real.cos phase))/2

private theorem trigonometricMask_range (i j : Bool) (y : ℝ) :
    trigonometricMask i j y ∈ Icc 0 1 := by
  cases i <;> cases j <;> simp [trigonometricMask, Set.mem_Icc] <;>
    constructor <;> linarith [Real.sin_le_one (2 * Real.pi * y),
      Real.neg_one_le_sin (2 * Real.pi * y), Real.cos_le_one (2 * Real.pi * y),
      Real.neg_one_le_cos (2 * Real.pi * y)]

private theorem trigonometricMask_periodic (i j : Bool) (y : ℝ) (a : ℤ) :
    trigonometricMask i j (y + a) = trigonometricMask i j y := by
  simp only [trigonometricMask]
  rw [show 2 * Real.pi * (y + (a : ℝ)) =
    2 * Real.pi * y + (a : ℝ) * (2 * Real.pi) by ring]
  rw [Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

private theorem trigonometricMask_lip (i j : Bool) :
    LipschitzWith 4 (trigonometricMask i j) := by
  let trig := if i then Real.sin else Real.cos
  have ht : LipschitzWith 1 trig := by
    cases i
    · exact Real.lipschitzWith_cos
    · exact Real.lipschitzWith_sin
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h := ht.dist_le_mul (2 * Real.pi * x) (2 * Real.pi * y)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
    show 2 * Real.pi * x - 2 * Real.pi * y = (2*Real.pi)*(x-y) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)] at h
  let sign : ℝ := if j then -1 else 1
  have hs : |sign| = 1 := by cases j <;> norm_num [sign]
  have hform (t : ℝ) : trigonometricMask i j t = (1+sign*trig (2*Real.pi*t))/2 := by
    cases i <;> rfl
  rw [Real.dist_eq, Real.dist_eq, hform, hform, NNReal.coe_ofNat]
  rw [show (1+sign*trig (2*Real.pi*x))/2 - (1+sign*trig (2*Real.pi*y))/2 =
    sign*(trig (2*Real.pi*x)-trig (2*Real.pi*y))/2 by ring,
    abs_div, abs_mul, hs, one_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith [Real.pi_lt_four, abs_nonneg (x-y)]

theorem test_positiveCharacterMask {N : ℕ} [NeZero N] {q : ℝ} (hq : 6 ≤ q)
    (k : ZMod N) (i j : Bool) : Test 1 N q (positiveCharacterMask k i j) := by
  let a : ℝ := -(k.val : ℝ) / N
  let P : Fin 1 → Polynomial ℝ := fun _ => Polynomial.C a * Polynomial.X
  let F (x : Fin 1 → ℝ) := trigonometricMask i j (x 0)
  refine ⟨fun t => F (fun r => (P r).eval (t : ℝ)), ?_, ?_⟩
  · refine niltest_of_periodic (by decide : 0 < 1) (fun _ : Fin 1 => 1) (monotone_const)
      (fun _ => ⟨le_rfl,le_rfl⟩) P ?_ F 4 ?_ ?_ ?_ (by simp; linarith) ?_
    · intro r
      simpa [P] using (Polynomial.natDegree_C_mul_le a Polynomial.X)
    · exact fun x => trigonometricMask_range i j (x 0)
    · exact fun x z => trigonometricMask_periodic i j (x 0) (z 0)
    · have hEval : LipschitzWith 1 (fun x : Fin 1 → ℝ => x 0) := LipschitzWith.eval (0 : Fin 1)
      simpa only [mul_one, Function.comp_def, F] using (trigonometricMask_lip i j).comp hEval
    · rw [NNReal.coe_ofNat, show (3 : ℝ)+4 = 7 by norm_num]
      exact (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7)).trans (by norm_num; exact hq)
  · intro x
    have hcast : (((-((x.val : ℤ)*(k.val : ℤ)) : ℤ)) : ZMod N) = -(x*k) := by
      simp
    have hc : ZMod.stdAddChar (-(x*k)) =
        Complex.exp (((2 * Real.pi * (a * (x.val : ℝ)) : ℝ) : ℂ) * Complex.I) := by
      rw [← hcast, ZMod.stdAddChar_coe]
      congr 1
      unfold a
      push_cast
      ring
    simp only [positiveCharacterMask, characterComponent, hc, F, P, trigonometricMask,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, Int.cast_natCast]

end Torus

end Erdos142A5.Round3


namespace Erdos142A5.Round3

open Erdos142A5 Real Set
open scoped BigOperators NNReal ZMod

private noncomputable def indicatorMask {N : ℕ} (S : Finset (ZMod N)) (x : ZMod N) : ℝ :=
  if x ∈ S then 1 else 0

private theorem test_range {N s : ℕ} [NeZero N] {p : ℝ} {v : ZMod N → ℝ}
    (hv : Test s N p v) (x : ZMod N) : v x ∈ Icc 0 1 := by
  obtain ⟨u,hu,hv⟩ := hv
  rw [hv]
  exact hu.1 _

/-- The inverse estimates assumed by the target leaf. -/
def CyclicInverse : Prop :=
  ∀ s ≥ 2, ∃ C : ℕ, 2 ≤ C ∧
    ∀ (N : ℕ) [NeZero N] (p : ℝ), 2 ≤ p →
    ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    let M := Nat.rec (motive := fun _ => (ZMod N → ℂ) → ℂ) (fun g => 𝔼 x, g x)
      (fun _ m g => 𝔼 h, m fun x => g x*star (g (x+h))) (s+1) f
    exp (-p) ≤ M.re ^ ((2^(s+1) : ℝ)⁻¹) →
    let r := (p+C)^C
    ∃ v, Chart s N r v ∧ exp (-r) ≤ ‖𝔼 x, f x*(v x : ℂ)‖

private theorem indicatorMask_mem {N : ℕ} (S : Finset (ZMod N)) (x : ZMod N) :
    indicatorMask S x ∈ Icc (0 : ℝ) 1 := by
  unfold indicatorMask
  split <;> constructor <;> norm_num

private theorem constant_niltest (s : ℕ) {p c : ℝ} (hp : 2 ≤ p)
    (hc : c ∈ Icc 0 1) : Niltest s p (fun _ => c) := by
  by_cases hs : s = 0
  · subst s
    exact ⟨fun _ => hc, by simp⟩
  · have hcost : log (3 + ((0 : ℝ≥0) : ℝ)) ≤ p := by
      have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      norm_num at h ⊢
      exact h.trans hp
    exact niltest_of_periodic (d := 0) (Nat.pos_of_ne_zero hs) Fin.elim0
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) Fin.elim0 (fun i => Fin.elim0 i)
      (fun _ => c) 0 (fun _ => hc) (fun _ _ => rfl) (LipschitzWith.const c)
      (by simpa using (show (0 : ℝ) ≤ p by linarith)) hcost

private theorem constant_test (s N : ℕ) [NeZero N] {p c : ℝ} (hp : 2 ≤ p)
    (hc : c ∈ Icc 0 1) : Test s N p (fun _ => c) :=
  ⟨fun _ => c, constant_niltest s hp hc, fun _ => rfl⟩

private theorem expect_finsetMask_mul_const {N : ℕ} [NeZero N]
    (E : Finset (ZMod N)) (c : ℝ) :
    (𝔼 h : ZMod N, if h ∈ E then c else 0) = (E.card : ℝ)/(N : ℝ)*c := by
  classical
  simp [Finset.expect, ZMod.card, NNRat.smul_def, Finset.sum_ite_mem, div_eq_inv_mul,
    mul_comm, mul_left_comm]

private theorem norm_expect_bound {ι : Type*} [Fintype ι] (g : ι → ℂ) :
    ‖𝔼 x, g x‖ ≤ 𝔼 x, ‖g x‖ := by
  simp only [Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

private theorem complex_sq_mean {ι : Type*} [Fintype ι] (g : ι → ℂ) :
    ‖𝔼 i, g i‖^2 = 𝔼 i, 𝔼 j, (g i * star (g j)).re := by
  have h := congrArg Complex.re (Complex.mul_conj (𝔼 i, g i))
  have h' : (((𝔼 i, g i) * star (𝔼 i, g i)) : ℂ).re = ‖𝔼 i, g i‖^2 := by
    change ((𝔼 i, g i) * (starRingEnd ℂ) (𝔼 i, g i)).re = _
    simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using h
  rw [← h']
  change ((𝔼 i, g i) * (starRingEnd ℂ) (𝔼 i, g i)).re = _
  rw [map_expect, Fintype.expect_mul_expect, Complex.re_expect]
  exact Finset.expect_congr rfl (fun _ _ => Complex.re_expect _ _)

/-- Cauchy–Schwarz at the shifted site yields a derivative correlation.
The tests at the two shifts are allowed to be completely unrelated. -/
theorem shifted_correlation_cauchy {N : ℕ} [NeZero N]
    (e J : ZMod N → ℂ) (V : ZMod N → ZMod N → ℂ) :
    ‖𝔼 h, 𝔼 x, e x * J (x+h) * V h x‖^2 ≤
      (𝔼 y, ‖J y‖^2) *
        (𝔼 h, 𝔼 k, ‖𝔼 x, e x * star (e (x+h-k)) *
          (V h x * star (V k (x+h-k)))‖) := by
  let U (h y : ZMod N) := e (y-h) * V h (y-h)
  let m (y : ZMod N) := 𝔼 h, U h y
  have hFirst (h : ZMod N) :
      (𝔼 x, e x * J (x+h) * V h x) = 𝔼 y, J y * U h y := by
    apply Fintype.expect_equiv (Equiv.addRight h)
    intro x
    change e x * J (x+h) * V h x = J (x+h) * (e (x+h-h) * V h (x+h-h))
    rw [add_sub_cancel_right, mul_comm (e x), mul_assoc]
  have hRewrite :
      (𝔼 h, 𝔼 x, e x * J (x+h) * V h x) = 𝔼 y, J y * m y := by
    simp_rw [hFirst]
    rw [Finset.expect_comm]
    exact Finset.expect_congr rfl (fun _ _ => (Finset.mul_expect ..).symm)
  have hReindex (h k : ZMod N) :
      (𝔼 y, U h y * star (U k y)) =
        𝔼 x, e x * star (e (x+h-k)) * (V h x * star (V k (x+h-k))) := by
    symm
    apply Fintype.expect_equiv (Equiv.addRight h)
    intro x
    change _ = (e (x+h-h) * V h (x+h-h)) *
      star (e (x+h-k) * V k (x+h-k))
    rw [add_sub_cancel_right, star_mul]
    ring
  have hPair (h k : ZMod N) :
      (𝔼 y, (U h y * star (U k y)).re) ≤
        ‖𝔼 x, e x * star (e (x+h-k)) * (V h x * star (V k (x+h-k)))‖ := by
    rw [← Complex.re_expect, ← hReindex]
    exact Complex.re_le_norm _
  have hSwap :
      (𝔼 y, ‖m y‖^2) = 𝔼 h, 𝔼 k, 𝔼 y, (U h y * star (U k y)).re := by
    calc
      _ = 𝔼 y, 𝔼 h, 𝔼 k, (U h y * star (U k y)).re :=
        Finset.expect_congr rfl (fun y _ => complex_sq_mean (fun h => U h y))
      _ = 𝔼 h, 𝔼 y, 𝔼 k, (U h y * star (U k y)).re := Finset.expect_comm ..
      _ = _ := Finset.expect_congr rfl (fun h _ => Finset.expect_comm ..)
  rw [hRewrite]
  calc
    _ ≤ (𝔼 y, ‖J y‖*‖m y‖)^2 := by
      have hb := norm_expect_bound (fun y => J y * m y)
      simp only [norm_mul] at hb
      exact pow_le_pow_left₀ (norm_nonneg _) hb _
    _ ≤ (𝔼 y, ‖J y‖^2) * (𝔼 y, ‖m y‖^2) :=
      Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun y => ‖J y‖) (fun y => ‖m y‖)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Finset.expect_nonneg fun _ _ => sq_nonneg _)
      rw [hSwap]
      exact Finset.expect_le_expect fun h _ => Finset.expect_le_expect fun k _ => hPair h k


/-- The induction keeps a nonnegative, possibly nonconstant baseline.
A fixed first-site factor multiplies both the source and the baseline. -/
def RelativeComparisonAt (s : ℕ) : Prop :=
  ∀ e ∈ Ioo (0 : ℝ) 1, ∃ C : ℕ, 2 ≤ C ∧
    ∀ (N : ℕ) [NeZero N] (b : ℝ), 2 ≤ b → Odd N → exp ((b+2)^C) ≤ N →
    ∀ f g J : ZMod N → ℝ,
      (∀ x, f x ∈ Icc 0 (exp b)) → (∀ x, g x ∈ Icc 0 (exp b)) →
      (∀ x, J x ∈ Icc 0 (exp b)) →
      (∀ v, Test s N ((b+2)^C) v →
        (𝔼 x, (f x-g x)*v x) ≤ exp (-((b+2)^C))) →
      ∃ E : Finset (ZMod N), (E.card : ℝ) ≤ exp (-b)*N ∧
        ∀ h ∉ E, ∀ v, Test (s-1) N b v →
          (𝔼 x, (f x-(1+e)*g x)*J (x+h)*v x) ≤ exp (-b)

/-- Quantitative positive recovery on an adequately large subset of
violating shifts. The first-site factor can be absorbed into every upper
test required by the lower-degree comparison. -/
def RelativeRecoveryAt (r : ℕ) : Prop :=
  ∀ e ∈ Ioo (0 : ℝ) 1, ∀ D : ℕ, 2 ≤ D → ∃ C : ℕ, 2 ≤ C ∧
    ∀ (N : ℕ) [NeZero N] (b : ℝ), 2 ≤ b → Odd N → exp ((b+2)^C) ≤ N →
    ∀ f g J : ZMod N → ℝ,
      (∀ x, f x ∈ Icc 0 (exp b)) → (∀ x, g x ∈ Icc 0 (exp b)) →
      (∀ x, J x ∈ Icc 0 (exp b)) →
      ∀ (H : Finset (ZMod N)) (V : ZMod N → ZMod N → ℝ),
      exp (-b)*N < (H.card : ℝ) →
      (∀ h ∈ H, Test r N b (V h) ∧
        exp (-b) < (𝔼 x, (f x-(1+e)*g x)*J (x+h)*V h x)) →
      ∃ (H' : Finset (ZMod N)) (q δ : ℝ) (m n : ℕ)
        (A : Fin m → ZMod N → ℝ) (B : Fin n → ZMod N → ℝ),
        H' ⊆ H ∧ b ≤ q ∧ (q+2)^D ≤ (b+2)^C ∧
        ((m : ℝ)*n)*exp (-q)*N < (H'.card : ℝ) ∧
        ((m : ℝ)*n)*exp (-q) + (3*exp (2*b))*δ ≤ exp (-b) ∧
        (∀ i x, A i x ∈ Icc 0 1) ∧ (∀ j x, B j x ∈ Icc 0 1) ∧
        (∀ i v, Test r N ((q+2)^D) v →
          Test (r+1) N ((b+2)^C) (fun x => A i x*v x)) ∧
        ∀ h ∈ H', ∃ L : Fin m × Fin n → ZMod N → ℝ,
          (∀ ij, Test (r-1) N q (L ij)) ∧
          (𝔼 x, |V h x - ∑ ij, A ij.1 x*B ij.2 (x+h)*L ij x|) ≤ δ

/-- In the relative degree-one base case, one bounded nonnegative mask and
one indicator suffice for the signed bilinear estimate. -/
def RelativeBilinearAtOne : Prop :=
  ∀ e ∈ Ioo (0 : ℝ) 1, ∃ C : ℕ, 2 ≤ C ∧
    ∀ (N : ℕ) [NeZero N] (b : ℝ), 2 ≤ b → Odd N → exp ((b+2)^C) ≤ N →
    ∀ f g : ZMod N → ℝ,
      (∀ x, f x ∈ Icc 0 (exp b)) → (∀ x, g x ∈ Icc 0 (exp b)) →
      (∀ v, Test 1 N ((b+2)^C) v →
        (𝔼 x, (f x-g x)*v x) ≤ exp (-((b+2)^C))) →
      ∀ (U : ZMod N → ℝ) (H : Finset (ZMod N)), (∀ x, U x ∈ Icc 0 1) →
        (𝔼 h, indicatorMask H h * (𝔼 x, (f x-(1+e)*g x)*U (x+h))) ≤ exp (-(3*b))

theorem relativeComparison_one_of_bilinear (hBil : RelativeBilinearAtOne) :
    RelativeComparisonAt 1 := by
  classical
  intro e he
  obtain ⟨C,hC,hBil⟩ := hBil e he
  refine ⟨C,hC,?_⟩
  intro N _ b hb ho hN f g J hf hg hJ hUpper
  let a (x : ZMod N) := f x-(1+e)*g x
  let z (h : ZMod N) := 𝔼 x, a x*J (x+h)
  let H := Finset.univ.filter (fun h : ZMod N => exp (-b) < z h)
  let U (x : ZMod N) := J x/exp b
  have hU (x : ZMod N) : U x ∈ Icc 0 1 :=
    ⟨div_nonneg (hJ x).1 (exp_nonneg _),(div_le_one (exp_pos _)).mpr (hJ x).2⟩
  have hAvg (h : ZMod N) :
      indicatorMask H h * (𝔼 x, a x*U (x+h)) = (if h ∈ H then z h else 0)/exp b := by
    have hInner : (𝔼 x, a x*U (x+h)) = z h / exp b := by
      unfold U z
      simp only [div_eq_mul_inv, ← mul_assoc, Finset.expect_mul]
    rw [hInner]
    unfold indicatorMask
    split <;> simp
  have hBil' := hBil N b hb ho hN f g hf hg hUpper U H hU
  change (𝔼 h, indicatorMask H h * (𝔼 x, a x*U (x+h))) ≤ exp (-(3*b)) at hBil'
  simp_rw [hAvg, div_eq_mul_inv, ← Finset.expect_mul] at hBil'
  have hAvgBound : (𝔼 h : ZMod N, if h ∈ H then z h else 0) ≤ exp (-(2*b)) := by
    calc
      _ ≤ exp (-(3*b))*exp b := (div_le_iff₀ (exp_pos _)).mp (by
        simpa only [div_eq_mul_inv] using hBil')
      _ = _ := by rw [← exp_add]; congr 1; ring
  have hDens : (H.card : ℝ)/(N : ℝ)*exp (-b) ≤ exp (-(2*b)) := by
    rw [← expect_finsetMask_mul_const]
    refine (Finset.expect_le_expect fun h _ => ?_).trans hAvgBound
    split
    · exact (Finset.mem_filter.mp ‹h ∈ H›).2.le
    · exact le_rfl
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hH : (H.card : ℝ) ≤ exp (-b)*N := by
    apply (div_le_iff₀ hNpos).mp
    apply (mul_le_mul_iff_of_pos_right (exp_pos (-b))).mp
    rw [← exp_add, show -b + -b = -(2*b) by ring]
    exact hDens
  refine ⟨H,hH,?_⟩
  intro h hh v hv
  have hz : z h ≤ exp (-b) := by
    apply le_of_not_gt
    exact fun hn => hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  obtain ⟨u,hu,huv⟩ := hv
  obtain ⟨c,hc⟩ : ∃ c : ℝ, ∀ t, u t = c := by simpa [Niltest] using hu.2
  have hc' : c ∈ Icc (0 : ℝ) 1 := hc 0 ▸ hu.1 0
  calc
    _ = z h*c := by simp only [z,a,fun x => (huv x).trans (hc _),Finset.expect_mul]
    _ ≤ exp (-b)*c := mul_le_mul_of_nonneg_right hz hc'.1
    _ ≤ _ := mul_le_of_le_one_right (exp_nonneg _) hc'.2

private noncomputable def quadraticPhase {N : ℕ} [NeZero N]
    (h x : ZMod N) : ℂ := ZMod.stdAddChar (-(x*h^2))

/-- A quadratic change in the frequency with the shift is pseudorandom against
a product of three bounded functions, one at each of the two sites and one
depending only on the shift. -/
theorem quadraticPhase_product_bound {N : ℕ} [Fact N.Prime] [NeZero N]
    (hN : 2 < N) (A B C : ZMod N → ℂ)
    (hA : ∀ x, ‖A x‖ ≤ 1) (hB : ∀ x, ‖B x‖ ≤ 1) (hC : ∀ h, ‖C h‖ ≤ 1) :
    ‖𝔼 h, 𝔼 x, A x * B (x+h) * (C h * quadraticPhase h x)‖^2 ≤
      (N : ℝ)⁻¹ + Real.sqrt ((N : ℝ)⁻¹) := by
  classical
  let V (h x : ZMod N) := C h * quadraticPhase h x
  let W (t x : ZMod N) := A x * star (A (x-t))
  let K (t h : ZMod N) := h^2 - (h+t)^2
  have hPhase (t h x : ZMod N) :
      quadraticPhase h x * star (quadraticPhase (h+t) (x-t)) =
        ZMod.stdAddChar (-(x*K t h)) * ZMod.stdAddChar (-(t*(h+t)^2)) := by
    rw [quadraticPhase, quadraticPhase, conj_stdAddChar, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 1
    dsimp [K]
    ring
  have hPointwise (h t : ZMod N) :
      ‖𝔼 x, A x * star (A (x+h-(h+t))) * (V h x * star (V (h+t) (x+h-(h+t))))‖ ≤
        ‖cyclicFourier (W t) (K t h)‖ := by
    have hEq :
        (𝔼 x, A x * star (A (x+h-(h+t))) * (V h x * star (V (h+t) (x+h-(h+t))))) =
        (C h * star (C (h+t)) * ZMod.stdAddChar (-(t*(h+t)^2))) *
          cyclicFourier (W t) (K t h) := by
      rw [cyclicFourier, Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro x _
      rw [show x+h-(h+t) = x-t by abel]
      simp only [V, W, star_mul]
      have hh := hPhase t h x
      calc
        _ = C h * star (C (h+t)) * (A x * star (A (x-t))) *
            (quadraticPhase h x * star (quadraticPhase (h+t) (x-t))) := by ring
        _ = _ := by rw [hh]; ring
    rw [hEq, norm_mul, norm_mul, norm_mul, norm_star, AddChar.norm_apply, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (mul_le_one₀ (hC h) (norm_nonneg _) (hC (h+t)))
  have hW (t x : ZMod N) : ‖W t x‖ ≤ 1 := by
    simp only [W, norm_mul, norm_star]
    exact mul_le_one₀ (hA x) (norm_nonneg _) (hA (x-t))
  have hSq (t : ZMod N) : (∑ k, ‖cyclicFourier (W t) k‖^2) ≤ 1 := by
    rw [cyclicFourier_parseval]
    calc
      _ ≤ (𝔼 _ : ZMod N, (1 : ℝ)) := Finset.expect_le_expect fun x _ => by
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hW t x) 2
      _ = _ := Fintype.expect_const _
  have hSmall (t : ZMod N) (ht : t ≠ 0) :
      (𝔼 h, ‖cyclicFourier (W t) (K t h)‖) ≤ Real.sqrt ((N : ℝ)⁻¹) := by
    have hTwo : (2 : ZMod N) ≠ 0 := by
      intro hz
      have hdiv := (ZMod.natCast_eq_zero_iff 2 N).1 (by exact hz)
      exact (not_le_of_gt hN) (Nat.le_of_dvd (by decide) hdiv)
    have ht2 : -(2*t) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hTwo ht)
    let e : ZMod N ≃ ZMod N :=
      (Equiv.mulLeft₀ (-(2*t)) ht2).trans (Equiv.addRight (-(t^2)))
    have he (h : ZMod N) : e h = K t h := by
      change -(2*t)*h+ -(t^2) = h^2-(h+t)^2
      ring
    have hReindex :
        (𝔼 h, ‖cyclicFourier (W t) (K t h)‖) = 𝔼 k, ‖cyclicFourier (W t) k‖ :=
      Fintype.expect_equiv e _ _ fun h => by rw [he]
    rw [hReindex]
    apply Real.le_sqrt_of_sq_le
    have hcs := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
      (fun k => ‖cyclicFourier (W t) k‖) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Fintype.expect_const] at hcs
    refine hcs.trans ?_
    rw [Fintype.expect_eq_sum_div_card, ZMod.card, ← one_div]
    exact div_le_div_of_nonneg_right (hSq t) (Nat.cast_nonneg _)
  have hZero (h : ZMod N) : ‖cyclicFourier (W 0) (K 0 h)‖ ≤ 1 := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one (by decide : 2 ≠ 0)).mp ?_
    rw [one_pow]
    exact (Finset.single_le_sum (f := fun k => ‖cyclicFourier (W 0) k‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (K 0 h))).trans (hSq 0)
  have hAverage :
      (𝔼 t, 𝔼 h, ‖cyclicFourier (W t) (K t h)‖) ≤
        (N : ℝ)⁻¹ + Real.sqrt ((N : ℝ)⁻¹) := by
    calc
      _ ≤ (𝔼 t : ZMod N, ((if t = 0 then (1 : ℝ) else 0) + Real.sqrt ((N : ℝ)⁻¹))) := by
        apply Finset.expect_le_expect
        intro t _
        by_cases ht : t = 0
        · subst t
          rw [if_pos (show (0 : ZMod N) = 0 from rfl)]
          calc
            _ ≤ (𝔼 _ : ZMod N, (1 : ℝ)) := Finset.expect_le_expect fun h _ => hZero h
            _ ≤ _ := by rw [Fintype.expect_const]; linarith [sqrt_nonneg ((N : ℝ)⁻¹)]
        · simpa [ht] using hSmall t ht
      _ = _ := by
        rw [Finset.expect_add_distrib, Fintype.expect_const]
        congr 1
        rw [Fintype.expect_eq_sum_div_card, ZMod.card]
        simp [one_div]
  have hChange (h : ZMod N) :
      (𝔼 k, ‖𝔼 x, A x * star (A (x+h-k)) * (V h x * star (V k (x+h-k)))‖) =
      (𝔼 t, ‖𝔼 x, A x * star (A (x+h-(h+t))) * (V h x * star (V (h+t) (x+h-(h+t))))‖) :=
    by
      symm
      exact Fintype.expect_equiv (Equiv.addLeft h) _ _ (fun _ => rfl)
  have hBavg : (𝔼 y, ‖B y‖^2) ≤ 1 := by
    calc
      _ ≤ (𝔼 _ : ZMod N, (1 : ℝ)) := Finset.expect_le_expect fun y _ => by
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hB y) 2
      _ = _ := Fintype.expect_const _
  refine (shifted_correlation_cauchy A B V).trans ?_
  simp_rw [hChange]
  calc
    _ ≤ 𝔼 h, 𝔼 t, ‖𝔼 x, A x * star (A (x+h-(h+t))) *
        (V h x * star (V (h+t) (x+h-(h+t))))‖ :=
      mul_le_of_le_one_left (Finset.expect_nonneg fun _ _ =>
        Finset.expect_nonneg fun _ _ => norm_nonneg _) hBavg
    _ ≤ 𝔼 h, 𝔼 t, ‖cyclicFourier (W t) (K t h)‖ :=
      Finset.expect_le_expect fun h _ => Finset.expect_le_expect fun t _ => hPointwise h t
    _ = (𝔼 t, 𝔼 h, ‖cyclicFourier (W t) (K t h)‖) := Finset.expect_comm ..
    _ ≤ _ := hAverage


private theorem mean_character {N : ℕ} [NeZero N] {k : ZMod N} (hk : k ≠ 0) :
    (𝔼 x : ZMod N, ZMod.stdAddChar (x*k)) = 0 := by
  rw [Fintype.expect_eq_sum_div_card]
  have h := AddChar.sum_mulShift (R := ZMod N) (R' := ℂ) k (ZMod.isPrimitive_stdAddChar N)
  simpa [hk] using (congrArg (fun z : ℂ => z / (Fintype.card (ZMod N) : ℂ)) h)

private noncomputable def varyingMask {N : ℕ} [NeZero N] (h x : ZMod N) : ℝ :=
  positiveCharacterMask (h^2) false false x

private theorem varyingMask_formula {N : ℕ} [NeZero N] (h x : ZMod N) :
    varyingMask h x = (1 + (quadraticPhase h x).re)/2 := by
  simp [varyingMask, positiveCharacterMask, characterComponent, quadraticPhase]

private theorem varyingMask_moments {N : ℕ} [Fact N.Prime] [NeZero N] (hN : 2 < N)
    {h : ZMod N} (hh : h ≠ 0) :
    (𝔼 x, varyingMask h x) = 1/2 ∧
      (𝔼 x, ((varyingMask h x : ℝ) : ℂ) * quadraticPhase h x) = 1/4 := by
  have hTwo : (2 : ZMod N) ≠ 0 := by
    intro hz
    have hdiv := (ZMod.natCast_eq_zero_iff 2 N).1 (by exact hz)
    exact (not_le_of_gt hN) (Nat.le_of_dvd (by decide) hdiv)
  let z := quadraticPhase h
  have hMean : (𝔼 x, z x) = 0 := by
    simpa only [z, quadraticPhase, mul_neg] using
      mean_character (neg_ne_zero.mpr (pow_ne_zero 2 hh))
  have hSq : (𝔼 x, z x ^ 2) = 0 := by
    have h := mean_character (mul_ne_zero hTwo (neg_ne_zero.mpr (pow_ne_zero 2 hh)))
    convert h using 2 with x
    change (ZMod.stdAddChar (-(x*(_ : ZMod N)^2)))^2 = _
    rw [pow_two, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hPoly (x : ZMod N) : ((varyingMask h x : ℝ) : ℂ) * z x =
      (2*z x + z x^2 + 1) * (1/4) := by
    have hConj : star (z x) * z x = 1 := by
      change star (ZMod.stdAddChar (-(x*h^2))) * ZMod.stdAddChar (-(x*h^2)) = 1
      rw [conj_stdAddChar, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    have hRe : (2 : ℂ) * ((z x).re : ℂ) = z x + star (z x) := by
      apply Complex.ext <;> simp [two_mul]
    rw [varyingMask_formula]
    push_cast
    change ((1 + ((z x).re : ℂ)) / 2) * z x = _
    calc
      _ = (2*z x + (2 * (((z x).re : ℝ) : ℂ)) * z x) * (1/4) := by ring
      _ = _ := by
        rw [hRe]
        linear_combination (1/4 : ℂ) * hConj
  constructor
  · simp_rw [varyingMask_formula, div_eq_mul_inv, ← Finset.expect_mul,
      Finset.expect_add_distrib, Fintype.expect_const, ← Complex.re_expect]
    change (1 + (𝔼 x, z x).re) * (2 : ℝ)⁻¹ = 1/2
    rw [hMean]
    norm_num
  · change (𝔼 x, ((varyingMask h x : ℝ) : ℂ) * z x) = 1/4
    simp_rw [hPoly]
    rw [← Finset.expect_mul, Finset.expect_add_distrib, Finset.expect_add_distrib,
      ← Finset.mul_expect, Fintype.expect_const, hMean, hSq]
    norm_num

set_option maxHeartbeats 2000000 in
/-- The degree-two recovery hypothesis from Round 5 fails even for unit source
and mask. The upper comparison premise is essential in a replacement. -/
theorem not_relativeRecoveryAt_one : ¬ RelativeRecoveryAt 1 := by
  classical
  intro recovery
  obtain ⟨C,hC,hRec⟩ := recovery (1/2) (by norm_num) 2 le_rfl
  let Q : ℝ := 8^C
  have hQeq : (6 + 2 : ℝ)^C = Q := by norm_num [Q]
  have hQ : 1 ≤ Q := one_le_pow₀ (by norm_num)
  let a : ℝ := exp (-Q)/16
  have ha : 0 < a := div_pos (exp_pos _) (by norm_num)
  have ha1 : a ≤ 1 := by
    have h : exp (-Q) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    dsimp [a]
    linarith
  let X := max 3 (max (exp Q) (a^4)⁻¹)
  obtain ⟨N,hNceil,hP⟩ := Nat.exists_infinite_primes (⌈X⌉₊ + 1)
  have hX : X < (N : ℝ) := by
    have hh : ((⌈X⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hNceil
    have hh' := Nat.le_ceil X
    push_cast at hh
    linarith
  have hN3 : (3 : ℝ) < N := (le_max_left _ _).trans_lt hX
  have hN2 : 2 < N := by exact_mod_cast (show (2 : ℝ) < N by linarith)
  let _ : Fact N.Prime := ⟨hP⟩
  let _ : NeZero N := ⟨hP.ne_zero⟩
  have hNpos : 0 < (N : ℝ) := by linarith
  have hInv : (N : ℝ)⁻¹ ≤ a^4 := by
    have h : (a^4)⁻¹ ≤ (N : ℝ) :=
      (le_max_right (exp Q) _).trans ((le_max_right 3 _).trans hX.le)
    have hi := inv_anti₀ (by positivity : 0 < (a^4)⁻¹) h
    simpa only [inv_inv] using hi
  have hRoot : sqrt ((N : ℝ)⁻¹) ≤ a^2 := by
    rw [show a^2 = sqrt (a^4) by rw [show a^4 = (a^2)^2 by ring, sqrt_sq (sq_nonneg _)]]
    exact sqrt_le_sqrt hInv
  have hASq : a^4 ≤ a^2 := by
    calc
      a^4 = a^2*a^2 := by ring
      _ ≤ a^2 := mul_le_of_le_one_right (sq_nonneg _)
        (by simpa only [one_pow] using pow_le_pow_left₀ ha.le ha1 2)
  have hProd (A B T : ZMod N → ℂ)
      (hA : ∀ x, ‖A x‖ ≤ 1) (hB : ∀ y, ‖B y‖ ≤ 1) (hT : ∀ h, ‖T h‖ ≤ 1) :
      ‖𝔼 h, 𝔼 x, A x * B (x+h) * (T h * quadraticPhase h x)‖ ≤ exp (-Q)/8 := by
    have h := quadraticPhase_product_bound hN2 A B T hA hB hT
    have h' := h.trans (add_le_add (hInv.trans hASq) hRoot)
    have hBound : ‖𝔼 h, 𝔼 x, A x * B (x+h) * (T h * quadraticPhase h x)‖ ≤ 2*a := by
      apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp
      nlinarith [sq_nonneg a]
    simpa [a, show (2 : ℝ) * (exp (-Q)/16) = exp (-Q)/8 by ring] using hBound
  have hExp : exp (-6) < 1/2 := by
    have h : exp (-6) ≤ (7 : ℝ)⁻¹ := by
      rw [exp_neg]
      exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (6 : ℝ)])
    norm_num at h ⊢
    linarith
  let H := (Finset.univ : Finset (ZMod N)).erase 0
  have hH (h : ZMod N) (hh : h ∈ H) : h ≠ 0 := (Finset.mem_erase.mp hh).1
  have hHcard : exp (-6) * N < (H.card : ℝ) := by
    have hCard : (H.card : ℝ) + 1 = N := by
      exact_mod_cast (show H.card + 1 = N by
        dsimp [H]
        rw [← Nat.succ_eq_add_one, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, ZMod.card]
        omega)
    nlinarith [mul_lt_mul_of_pos_right hExp hNpos]
  have hOne : (1 : ℝ) ∈ Icc 0 (exp 6) := ⟨zero_le_one,one_le_exp (by norm_num)⟩
  have hZero : (0 : ℝ) ∈ Icc 0 (exp 6) := ⟨le_rfl,exp_nonneg _⟩
  have hV (h : ZMod N) (hh : h ∈ H) : Test 1 N 6 (varyingMask h) ∧
      exp (-6) < (𝔼 x : ZMod N, (1-(1+1/2)*0)*1*varyingMask h x) := by
    refine ⟨test_positiveCharacterMask le_rfl _ _ _, ?_⟩
    simp only [mul_zero, sub_zero, mul_one, one_mul,
      (varyingMask_moments hN2 (hH h hh)).1]
    exact hExp
  have hSize : exp ((6 + 2)^C) ≤ (N : ℝ) := by
    rw [hQeq]
    exact (le_max_left _ _).trans ((le_max_right 3 _).trans hX.le)
  obtain ⟨H',q,δ,m,n,A,B,hSub,hq,hCost,hMany,hBudget,hA,hB,_,hRec⟩ :=
    hRec N 6 (by norm_num) (hP.odd_of_ne_two (by omega)) hSize
      (fun _ => 1) (fun _ => 0) (fun _ => 1)
      (fun _ => hOne) (fun _ => hZero) (fun _ => hOne) H varyingMask hHcard hV
  rw [hQeq] at hCost
  have hqQ : q ≤ Q := by nlinarith [sq_nonneg q]
  have hδ : δ ≤ 1/8 := by
    have hCoeff : 3 ≤ 3 * exp (2*6) := by
      have he : 1 ≤ exp (2*6) := one_le_exp (by norm_num)
      linarith
    have hExp : exp (-6) ≤ 1/7 := by
      rw [exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (6 : ℝ)])
    have h0 : 0 ≤ ((m : ℝ)*n)*exp (-q) := by positivity
    by_contra! hh
    have hm := mul_le_mul_of_nonneg_right hCoeff (by linarith : 0 ≤ δ)
    linarith
  have hConst (h : ZMod N) (hh : h ∈ H') :
      ∃ l : Fin m × Fin n → ℝ, (∀ ij, l ij ∈ Icc 0 1) ∧
        (𝔼 x, |varyingMask h x - ∑ ij, A ij.1 x*B ij.2 (x+h)*l ij|) ≤ δ := by
    obtain ⟨L,hL,hError⟩ := hRec h hh
    have hc (ij : Fin m × Fin n) (x : ZMod N) : L ij x = L ij 0 := by
      obtain ⟨u,hu,he⟩ := hL ij
      obtain ⟨c,hc⟩ : ∃ c : ℝ, ∀ t, u t = c := by simpa [Niltest] using hu.2
      rw [he, he 0, hc, hc]
    refine ⟨fun ij => L ij 0,fun ij => test_range (hL ij) 0,?_⟩
    simpa only [hc] using hError
  choose l hl hError using hConst
  let T (ij : Fin m × Fin n) (h : ZMod N) : ℝ := if hh : h ∈ H' then l h hh ij else 0
  have hT (ij : Fin m × Fin n) (h : ZMod N) : T ij h ∈ Icc 0 1 := by
    unfold T
    split
    · exact hl _ _ _
    · exact ⟨le_rfl,zero_le_one⟩
  let M (h x : ZMod N) := ∑ ij, A ij.1 x * B ij.2 (x+h) * T ij h
  have hM (h : ZMod N) (hh : h ∈ H') :
      (𝔼 x, |varyingMask h x - M h x|) ≤ δ := by simpa [M,T,hh] using hError h hh
  have hScore (h : ZMod N) (hh : h ∈ H') :
      (1/8 : ℝ) ≤ (𝔼 x, ((M h x : ℝ) : ℂ) * quadraticPhase h x).re := by
    have he := norm_expect_bound (fun x =>
      ((varyingMask h x - M h x : ℝ) : ℂ) * quadraticPhase h x)
    have hh' : ‖𝔼 x, ((varyingMask h x - M h x : ℝ) : ℂ) * quadraticPhase h x‖ ≤ δ := by
      refine he.trans ?_
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, quadraticPhase,
        AddChar.norm_apply, mul_one] using hM h hh
    have he' := (Complex.re_le_norm _).trans hh'
    push_cast at he'
    simp only [sub_mul, Finset.expect_sub_distrib, (varyingMask_moments hN2 (hH h (hSub hh))).2,
      Complex.sub_re] at he'
    have hr : ((1/4 : ℂ)).re = 1/4 := by norm_num
    rw [hr] at he'
    linarith
  have hLower : (H'.card : ℝ)/(N : ℝ)*(1/8) ≤
      (𝔼 h, 𝔼 x, ((M h x : ℝ) : ℂ) * quadraticPhase h x).re := by
    rw [Complex.re_expect, ← expect_finsetMask_mul_const]
    apply Finset.expect_le_expect
    intro h _
    by_cases hh : h ∈ H'
    · simpa [hh] using hScore h hh
    · simp [M,T,hh]
  let W (ij : Fin m × Fin n) := 𝔼 h, 𝔼 x,
    (A ij.1 x : ℂ) * (B ij.2 (x+h) : ℂ) * ((T ij h : ℂ)*quadraticPhase h x)
  have hW (ij : Fin m × Fin n) : (W ij).re ≤ exp (-Q)/8 := by
    dsimp [W]
    refine (Complex.re_le_norm _).trans (hProd
      (fun x => (A ij.1 x : ℂ)) (fun y => (B ij.2 y : ℂ)) (fun h => (T ij h : ℂ)) ?_ ?_ ?_)
    · intro x
      simpa [abs_of_nonneg (hA ij.1 x).1] using (hA ij.1 x).2
    · intro x
      simpa [abs_of_nonneg (hB ij.2 x).1] using (hB ij.2 x).2
    · intro h
      simpa [abs_of_nonneg (hT ij h).1] using (hT ij h).2
  have hUpper : (𝔼 h, 𝔼 x, ((M h x : ℝ) : ℂ) * quadraticPhase h x).re ≤
      ((m : ℝ)*n)*(exp (-Q)/8) := by
    have hEq :
        (𝔼 h, 𝔼 x, ((M h x : ℝ) : ℂ) * quadraticPhase h x) =
        ∑ ij, W ij := by
      simp only [W, M, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
      simp_rw [Finset.expect_sum_comm]
      refine Finset.sum_congr rfl (fun _ _ => Finset.expect_congr rfl (fun _ _ =>
        Finset.expect_congr rfl (fun _ _ => by ring)))
    rw [hEq, Complex.re_sum]
    calc
      _ ≤ ∑ _ij : Fin m × Fin n, (exp (-Q)/8) := Finset.sum_le_sum fun ij _ => hW ij
      _ = _ := by simp [Fintype.card_prod]
  have hContr : ((m : ℝ)*n)*(exp (-Q)/8) < (H'.card : ℝ)/(N : ℝ)*(1/8) := by
    have h := (lt_div_iff₀ hNpos).mpr hMany
    have h' := mul_lt_mul_of_pos_right h (by norm_num : (0 : ℝ) < 1/8)
    calc
      _ ≤ ((m : ℝ)*n)*(exp (-q)/8) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hqQ)) (by norm_num))
          (by positivity)
      _ = ((m : ℝ)*n)*exp (-q)*(1/8) := by ring
      _ < _ := h'
  exact (not_lt_of_ge (hLower.trans hUpper)) hContr

/-- A lower-degree violation after multiplying the two sites by a fixed pair
of positive factors. Only the signed scores need to survive localization. -/
def RelativeLowerWitnessAt (r : ℕ) : Prop :=
  ∀ e ∈ Ioo (0 : ℝ) 1, ∀ D : ℕ, 2 ≤ D → ∃ C : ℕ, 2 ≤ C ∧
    ∀ (N : ℕ) [NeZero N] (b : ℝ), 2 ≤ b → Odd N → exp ((b+2)^C) ≤ N →
    ∀ f g J : ZMod N → ℝ,
      (∀ x, f x ∈ Icc 0 (exp b)) → (∀ x, g x ∈ Icc 0 (exp b)) →
      (∀ x, J x ∈ Icc 0 (exp b)) →
      (∀ v, Test (r+1) N ((b+2)^C) v →
        (𝔼 x, (f x-g x)*v x) ≤ exp (-((b+2)^C))) →
      ∀ (H : Finset (ZMod N)) (V : ZMod N → ZMod N → ℝ),
      exp (-b)*N < (H.card : ℝ) →
      (∀ h ∈ H, Test r N b (V h) ∧
        exp (-b) < (𝔼 x, (f x-(1+e)*g x)*J (x+h)*V h x)) →
      ∃ (q : ℝ) (A B : ZMod N → ℝ) (H' : Finset (ZMod N)),
        b ≤ q ∧ (q+2)^D ≤ (b+2)^C ∧ H' ⊆ H ∧ exp (-q)*N < (H'.card : ℝ) ∧
        (∀ x, A x ∈ Icc 0 1) ∧ (∀ x, B x ∈ Icc 0 1) ∧
        (∀ v, Test r N ((q+2)^D) v →
          Test (r+1) N ((b+2)^C) (fun x => A x*v x)) ∧
        ∀ h ∈ H', ∃ L, Test (r-1) N q L ∧
          exp (-q) < (𝔼 x, (f x-(1+e)*g x)*J (x+h)*(A x*B (x+h)*L x))

theorem relativeComparison_next_of_lower_witness {r : ℕ} (hPrev : RelativeComparisonAt r)
    (hRecover : RelativeLowerWitnessAt r) : RelativeComparisonAt (r+1) := by
  classical
  intro e he
  obtain ⟨D,hD,hPrev⟩ := hPrev e he
  obtain ⟨C,hC,hRecover⟩ := hRecover e he D hD
  refine ⟨C,hC,?_⟩
  intro N _ b hb ho hN f g J hf hg hJ hUpper
  let H := Finset.univ.filter (fun h : ZMod N => ∃ v,
    Test r N b v ∧ exp (-b) < (𝔼 x, (f x-(1+e)*g x)*J (x+h)*v x))
  have hBad (h : ZMod N) (hh : h ∈ H) :
      ∃ v, Test r N b v ∧ exp (-b) < (𝔼 x, (f x-(1+e)*g x)*J (x+h)*v x) :=
    (Finset.mem_filter.mp hh).2
  refine ⟨H, ?_, ?_⟩
  · by_contra! hLarge
    let V (h : ZMod N) := if hh : h ∈ H then Classical.choose (hBad h hh) else fun _ => 0
    have hV (h : ZMod N) (hh : h ∈ H) :
        Test r N b (V h) ∧ exp (-b) < (𝔼 x, (f x-(1+e)*g x)*J (x+h)*V h x) := by
      simpa only [V,dif_pos hh] using Classical.choose_spec (hBad h hh)
    obtain ⟨q,A,B,H',hbq,hCost,_,hMany,hA,hB,hTest,hL⟩ :=
      hRecover N b hb ho hN f g J hf hg hJ hUpper H V hLarge hV
    have hF (u w : ZMod N → ℝ) (hu : ∀ x, u x ∈ Icc 0 (exp b))
        (hw : ∀ x, w x ∈ Icc 0 1) (x : ZMod N) : u x*w x ∈ Icc 0 (exp q) :=
      ⟨mul_nonneg (hu x).1 (hw x).1, (mul_le_of_le_one_right (hu x).1 (hw x).2).trans
        ((hu x).2.trans (exp_le_exp.mpr hbq))⟩
    have hUpper' (v : ZMod N → ℝ) (hv : Test r N ((q+2)^D) v) :
        (𝔼 x, (f x*A x-g x*A x)*v x) ≤ exp (-((q+2)^D)) := by
      calc
        _ = (𝔼 x, (f x-g x)*(A x*v x)) := Finset.expect_congr rfl fun _ _ => by ring
        _ ≤ _ := (hUpper _ (hTest v hv)).trans (exp_le_exp.mpr (neg_le_neg hCost))
    obtain ⟨E,hE,hGood⟩ := hPrev N q (hb.trans hbq) ho ((exp_le_exp.mpr hCost).trans hN)
      (fun x => f x*A x) (fun x => g x*A x) (fun x => J x*B x)
      (hF f A hf hA) (hF g A hg hA) (hF J B hJ hB) hUpper'
    have hSub : H' ⊆ E := by
      intro h hh
      by_contra hn
      obtain ⟨L,hTestL,hScore⟩ := hL h hh
      apply (not_lt_of_ge (hGood h hn L hTestL))
      refine hScore.trans_eq (Finset.expect_congr rfl fun _ _ => ?_)
      ring
    exact (not_lt_of_ge ((by exact_mod_cast Finset.card_le_card hSub :
      (H'.card : ℝ) ≤ E.card).trans hE)) hMany
  · intro h hh v hv
    apply le_of_not_gt
    intro hgt
    have hr : r+1-1 = r := by omega
    exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,hr ▸ hv,hgt⟩)


/-- The original recovery premise can follow from the parent inverse premise
only when that inverse premise is false. -/
theorem inverse_implies_positive_recovery_iff :
    (CyclicInverse → ∀ r ≥ 1, RelativeRecoveryAt r) ↔ ¬ CyclicInverse := by
  constructor
  · exact fun recover inverse => not_relativeRecoveryAt_one (recover inverse 1 le_rfl)
  · exact fun noInverse inverse => (noInverse inverse).elim

/-- Comparison itself implies the proposed signed witness assertion. In
that direction every collection of purported violating shifts is too small. -/
theorem lower_witness_of_relative_comparison {r : ℕ}
    (comparison : RelativeComparisonAt (r+1)) : RelativeLowerWitnessAt r := by
  intro e he D hD
  obtain ⟨C, hC, compare⟩ := comparison e he
  refine ⟨C, hC, ?_⟩
  intro N _ b hb ho hN f g J hf hg hJ hUpper H V hMany hV
  obtain ⟨E, hE, hGood⟩ := compare N b hb ho hN f g J hf hg hJ hUpper
  have hSub : H ⊆ E := by
    intro h hh
    by_contra nh
    obtain ⟨hv, hs⟩ := hV h hh
    have hv' : Test (r+1-1) N b (V h) := by simpa using hv
    exact (not_lt_of_ge (hGood h nh _ hv')) hs
  have hCard : (H.card : ℝ) ≤ E.card := by exact_mod_cast Finset.card_le_card hSub
  exact ((not_lt_of_ge (hCard.trans hE)) hMany).elim

theorem signed_witness_iff_next_comparison {r : ℕ} (base : RelativeComparisonAt r) :
    RelativeLowerWitnessAt r ↔ RelativeComparisonAt (r+1) :=
  ⟨relativeComparison_next_of_lower_witness base, lower_witness_of_relative_comparison⟩

/-- The loss going from an averaged comparison to a common exceptional set
is reversible at polynomial budget. -/
theorem bilinear_of_relative_comparison_one (comparison : RelativeComparisonAt 1) :
    RelativeBilinearAtOne := by
  classical
  intro e he
  obtain ⟨D, hD, compare⟩ := comparison e he
  refine ⟨2*D, by omega, ?_⟩
  intro N _ b hb ho hN f g hf hg hUpper U H hU
  let q := 5*b
  have hbq : b ≤ q := by dsimp [q]; linarith
  have hq : 2 ≤ q := hb.trans hbq
  have hCost : (q+2)^D ≤ (b+2)^(2*D) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by linarith)
    dsimp [q]
    nlinarith [sq_nonneg (b-2)]
  have hqExp : exp b ≤ exp q := exp_le_exp.mpr hbq
  have hUq (x : ZMod N) : U x ∈ Icc 0 (exp q) :=
    ⟨(hU x).1, (hU x).2.trans (one_le_exp (by linarith))⟩
  obtain ⟨E, hE, hGood⟩ := compare N q hq ho ((exp_le_exp.mpr hCost).trans hN)
    f g U (fun x => ⟨(hf x).1, (hf x).2.trans hqExp⟩)
    (fun x => ⟨(hg x).1, (hg x).2.trans hqExp⟩) hUq
    (fun v hv => (hUpper v (hv.mono hCost)).trans (exp_le_exp.mpr (neg_le_neg hCost)))
  let score (h : ZMod N) := 𝔼 x, (f x-(1+e)*g x)*U (x+h)
  have hEvery (h : ZMod N) : score h ≤ exp b := by
    unfold score
    refine (Finset.expect_le_expect fun x _ => ?_).trans_eq (Fintype.expect_const _)
    have hSmall : f x-(1+e)*g x ≤ exp b :=
      (sub_le_self _ (mul_nonneg (by linarith [he.1]) (hg x).1)).trans (hf x).2
    exact (mul_le_mul_of_nonneg_right hSmall (hU (x+h)).1).trans
      (mul_le_of_le_one_right (exp_nonneg _) (hU (x+h)).2)
  have hNotE (h : ZMod N) (hh : h ∉ E) : score h ≤ exp (-q) := by
    simpa only [score, mul_one] using hGood h hh _ (constant_test 0 N hq
      (c := 1) ⟨zero_le_one, le_rfl⟩)
  have hPts (h : ZMod N) :
      indicatorMask H h * score h ≤ exp (-q) + (if h ∈ E then exp b else 0) := by
    by_cases hH : h ∈ H
    · by_cases hh : h ∈ E
      · simpa [indicatorMask, hH, hh] using (hEvery h).trans (le_add_of_nonneg_left (exp_nonneg _))
      · simpa [indicatorMask, hH, hh] using hNotE h hh
    · rw [show indicatorMask H h = 0 by simp [indicatorMask, hH], zero_mul]
      positivity
  change (𝔼 h, indicatorMask H h * score h) ≤ _
  refine (Finset.expect_le_expect fun h _ => hPts h).trans ?_
  rw [Finset.expect_add_distrib, Fintype.expect_const, expect_finsetMask_mul_const]
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hDens : (E.card : ℝ) / N ≤ exp (-q) := (div_le_iff₀ hNpos).mpr hE
  calc
    _ ≤ exp (-q) + exp (-q)*exp b :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hDens (exp_nonneg _))
    _ ≤ exp (-q+b) + exp (-q+b) := by
      rw [← exp_add]
      exact add_le_add (exp_le_exp.mpr (by linarith : -q ≤ -q+b)) le_rfl
    _ ≤ exp (-(3*b)) := by
      have h2 : 2 ≤ exp b := by linarith [add_one_le_exp b]
      rw [← two_mul]
      refine (mul_le_mul_of_nonneg_right h2 (exp_nonneg _)).trans_eq ?_
      rw [← exp_add]
      congr 1
      dsimp [q]
      ring

theorem bilinear_iff_relative_comparison_one :
    RelativeBilinearAtOne ↔ RelativeComparisonAt 1 :=
  ⟨relativeComparison_one_of_bilinear, bilinear_of_relative_comparison_one⟩


/-- With the degree-one premise retained, the full signed-witness split asks
for exactly the relative comparison family under the inverse assumption. -/
theorem signed_split_iff_relative_family :
    (RelativeBilinearAtOne ∧ (CyclicInverse → ∀ r ≥ 1, RelativeLowerWitnessAt r)) ↔
    (RelativeComparisonAt 1 ∧ (CyclicInverse → ∀ s ≥ 1, RelativeComparisonAt s)) := by
  constructor
  · rintro ⟨bilinear, recover⟩
    have base := relativeComparison_one_of_bilinear bilinear
    refine ⟨base, fun inverse s hs => ?_⟩
    induction s, hs using Nat.le_induction with
    | base => exact base
    | succ r hr ih => exact relativeComparison_next_of_lower_witness ih (recover inverse r hr)
  · rintro ⟨base, compare⟩
    exact ⟨bilinear_of_relative_comparison_one base, fun inverse r hr =>
      lower_witness_of_relative_comparison (compare inverse (r+1) (by omega))⟩

end Erdos142A5.Round3

namespace Erdos142A5

open Real Set MvPolynomial
open scoped BigOperators NNReal ENNReal

theorem abs_unit_product_sub {a b c d : ℝ}
    (_ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hc : c ∈ Icc 0 1) (_hd : d ∈ Icc 0 1) :
    |a*b-c*d| ≤ |a-c| + |b-d| := by
  calc
    |a*b-c*d| = |(a-c)*b+c*(b-d)| := by congr 1; ring
    _ ≤ |(a-c)*b| + |c*(b-d)| := abs_add_le _ _
    _ = |a-c| * b + c * |b-d| := by rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg hc.1]
    _ ≤ |a-c| + |b-d| := by
      exact add_le_add
        (mul_le_of_le_one_right (abs_nonneg _) hb.2)
        (mul_le_of_le_one_left (abs_nonneg _) hc.2)

noncomputable def unitTent (x : ℝ) : ℝ := max 0 (1 - |x|)

theorem unitTent_mem (x : ℝ) : unitTent x ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg x])⟩

theorem unitTent_eq_zero {x : ℝ} (hx : 1 ≤ |x|) : unitTent x = 0 := by
  unfold unitTent
  exact max_eq_left (sub_nonpos.mpr hx)

theorem unitTent_lip : LipschitzWith 1 unitTent := by
  have h : LipschitzWith 1 (fun x : ℝ => 1 - |x|) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show 1-|x|-(1-|y|) = -(|x|-|y|) by ring, abs_neg]
    exact abs_abs_sub_abs_le_abs_sub _ _
  change LipschitzWith 1 (fun x : ℝ => max 0 (1-|x|))
  simpa only [zero_max] using (LipschitzWith.const (α := ℝ) (0 : ℝ)).max h

theorem tsum_unitTent (x : ℝ) : (∑' k : ℤ, ENNReal.ofReal (unitTent ((k : ℝ)-x))) = 1 := by
  classical
  let a : ℤ := ⌊x⌋
  have ha := Int.floor_le x
  have hb := Int.lt_floor_add_one x
  change (a : ℝ) ≤ x at ha
  change x < (a : ℝ) + 1 at hb
  let S : Finset ℤ := {a,a+1}
  have hS (k : ℤ) (hk : k ∉ S) : ENNReal.ofReal (unitTent ((k : ℝ)-x)) = 0 := by
    have hk' : k ≠ a ∧ k ≠ a+1 := by simpa [S] using hk
    have h : k < a ∨ a+1 < k := by omega
    rw [unitTent_eq_zero, ENNReal.ofReal_zero]
    rcases h with h | h
    · have hh : (k : ℝ) + 1 ≤ a := by exact_mod_cast (show k+1 ≤ a by omega)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hh : (a : ℝ) + 2 ≤ k := by exact_mod_cast (show a+2 ≤ k by omega)
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [tsum_eq_sum hS]
  have hn : a ≠ a+1 := by omega
  simp only [S, Finset.sum_insert (show a ∉ ({a+1} : Finset ℤ) by simp), Finset.sum_singleton,
    Int.cast_add, Int.cast_one]
  have h₁ : unitTent ((a : ℝ)-x) = 1 + (a : ℝ)-x := by
    unfold unitTent
    rw [abs_of_nonpos (sub_nonpos.mpr ha), max_eq_right (by linarith)]
    ring
  have h₂ : unitTent ((a : ℝ)+1-x) = x-a := by
    unfold unitTent
    rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    ring
  rw [h₁, h₂, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  ring_nf
  rw [ENNReal.ofReal_one]

/-- The weight of a tuple in a one-dimensional tent partition in each slot.
The offset of a slot may depend arbitrarily on the earlier slots. -/
noncomputable def triangularTent {d : ℕ} (P : (i : Fin d) → (Fin i → ℤ) → ℝ)
    (z : Fin d → ℤ) : ℝ :=
  ∏ i, unitTent ((z i : ℝ) - P i (fun j => z (j.castLE i.2.le)))

theorem triangularTent_nonneg {d : ℕ} (P : (i : Fin d) → (Fin i → ℤ) → ℝ)
    (z : Fin d → ℤ) : 0 ≤ triangularTent P z :=
  Finset.prod_nonneg fun _ _ => (unitTent_mem _).1

theorem tsum_triangularTent {d : ℕ} (P : (i : Fin d) → (Fin i → ℤ) → ℝ) :
    (∑' z : Fin d → ℤ, ENNReal.ofReal (triangularTent P z)) = 1 := by
  induction d with
  | zero => simp [triangularTent]
  | succ d ih =>
      let e := Fin.consEquiv (n := d) (fun _ => ℤ)
      rw [← e.tsum_eq]
      rw [ENNReal.tsum_prod']
      have h (k : ℤ) (z : Fin d → ℤ) :
          triangularTent P (e (k,z)) = unitTent ((k : ℝ)-P 0 Fin.elim0) *
            triangularTent (fun i q => P i.succ (Fin.cons (α := fun _ => ℤ) k q)) z := by
        unfold triangularTent
        rw [Fin.prod_univ_succ]
        congr 1
        · have hz : P 0 (fun j => e (k,z) (j.castLE (0 : Fin (d+1)).2.le)) = P 0 Fin.elim0 := by
            apply congrArg (P 0)
            funext j
            exact Fin.elim0 j
          rw [hz]
          rfl
        · apply Finset.prod_congr rfl
          intro i _
          have hz : (fun j : Fin i.succ => e (k,z) (j.castLE i.succ.2.le)) =
                Fin.cons (α := fun _ => ℤ) k (fun j : Fin i => z (j.castLE i.2.le)) := by
            funext j
            refine Fin.cases ?_ (fun j => ?_) j
            · rfl
            · rfl
          rw [hz]
          rfl
      calc
        _ = ∑' k : ℤ, ENNReal.ofReal (unitTent ((k : ℝ)-P 0 Fin.elim0)) := by
          apply tsum_congr
          intro k
          simp only [h, ENNReal.ofReal_mul (unitTent_mem _).1]
          rw [ENNReal.tsum_mul_left, ih, mul_one]
        _ = 1 := tsum_unitTent _

private def quarterDigit (a : ℤ) : Fin 4 :=
  ⟨(a % 4).toNat, by
    have ha := Int.emod_nonneg a (by norm_num : (4 : ℤ) ≠ 0)
    have hb := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 4)
    omega⟩

private theorem quarterDigit_cast (a : ℤ) : ((quarterDigit a).val : ℤ) = a % 4 :=
  Int.toNat_of_nonneg (Int.emod_nonneg a (by norm_num))

private def quarterEquiv (d : ℕ) : ((Fin d → Fin 4) × (Fin d → ℤ)) ≃ (Fin d → ℤ) where
  toFun a i := 4 * a.2 i + (a.1 i).val
  invFun a := (fun i => quarterDigit (a i), fun i => a i / 4)
  left_inv := by
    intro a
    apply Prod.ext
    · funext i
      apply Fin.ext
      change (quarterDigit (4 * a.2 i + (a.1 i).val)).val = (a.1 i).val
      have h := quarterDigit_cast (4 * a.2 i + (a.1 i).val)
      have hi := (a.1 i).isLt
      omega
    · funext i
      have hi := (a.1 i).isLt
      change (4 * a.2 i + ((a.1 i).val : ℤ)) / 4 = a.2 i
      omega
  right_inv := by
    intro a
    funext i
    change 4 * (a i / 4) + ((quarterDigit (a i)).val : ℤ) = a i
    rw [quarterDigit_cast]
    omega

/-- A positive partition in triangular coordinates, with (4^d) sets of
quarter-box centers. -/
theorem quarter_partition {d : ℕ} (P : (i : Fin d) → (Fin i → ℤ) → ℝ) :
    (∑ j : Fin d → Fin 4, ∑' z : Fin d → ℤ,
      ENNReal.ofReal (∏ i, unitTent (4*((z i : ℝ) +
        P i (fun k => z (k.castLE i.2.le)) + ((j i).val : ℝ)/4)))) = 1 := by
  let T (i : Fin d) (z : Fin i → ℤ) : ℝ := -4 * P i (fun k => z k / 4)
  have h := tsum_triangularTent T
  rw [← (quarterEquiv d).tsum_eq] at h
  rw [ENNReal.tsum_prod'] at h
  rw [tsum_fintype] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro j _
  apply tsum_congr
  intro z
  symm
  congr 1
  unfold triangularTent
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  have hz (k : Fin d) : quarterEquiv d (j,z) k / 4 = z k := by
    have he := (quarterEquiv d).left_inv (j,z)
    exact congrFun (congrArg Prod.snd he) k
  have hcast : (quarterEquiv d (j,z) i : ℝ) = 4*(z i : ℝ) + (j i).val := by
    change ((4 * z i + ((j i).val : ℤ) : ℤ) : ℝ) = _
    push_cast
    ring
  simp only [T, hz, hcast]
  ring



private noncomputable def boxTent {d : ℕ} (z : Fin d → ℝ) : ℝ :=
  ∏ i, unitTent (4*z i)

private theorem finite_prod_unit {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, a i ∈ Icc (0 : ℝ) 1) :
    (∏ i ∈ s, a i) ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun i hi => (ha i hi).1),
    Finset.prod_le_one (fun i hi => (ha i hi).1) fun i hi => (ha i hi).2⟩

private theorem boxTent_unit {d : ℕ} (z : Fin d → ℝ) : boxTent z ∈ Icc 0 1 :=
  finite_prod_unit _ _ fun _ _ => unitTent_mem _

private theorem boxTent_support {d : ℕ} {z : Fin d → ℝ} (hz : boxTent z ≠ 0) :
    ∀ i, |z i| ≤ 1/4 := by
  intro i
  by_contra hi
  have h : 1 ≤ |4*z i| := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  exact hz (Finset.prod_eq_zero (Finset.mem_univ i) (unitTent_eq_zero h))

private theorem product_sub_bound {ι : Type*} (S : Finset ι)
    (a b : ι → ℝ) (ha : ∀ i, a i ∈ Icc (0 : ℝ) 1) (hb : ∀ i, b i ∈ Icc (0 : ℝ) 1) :
    |(∏ i ∈ S, a i) - (∏ i ∈ S, b i)| ≤ ∑ i ∈ S, |a i-b i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hs ih =>
      rw [Finset.prod_insert hs, Finset.prod_insert hs, Finset.sum_insert hs]
      exact (abs_unit_product_sub (ha i) (finite_prod_unit _ _ (fun j _ => ha j))
        (hb i) (finite_prod_unit _ _ (fun j _ => hb j))).trans (add_le_add le_rfl ih)

private theorem boxTent_lip {d : ℕ} : LipschitzWith (4*d : ℝ≥0) (@boxTent d) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq]
  calc
    _ ≤ ∑ i, |unitTent (4*x i)-unitTent (4*y i)| :=
      product_sub_bound _ _ _ (fun _ => unitTent_mem _) (fun _ => unitTent_mem _)
    _ ≤ ∑ _i : Fin d, 4 * dist x y := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := unitTent_lip.dist_le_mul (4*x i) (4*y i)
      simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
      exact h.trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) (by norm_num))
    _ = _ := by simp; ring

private noncomputable def quarterCenter {d : ℕ} (j : Fin d → Fin 4) (i : Fin d) : ℝ :=
  ((j i).val : ℝ) / 4

/-- The positive localization of an affine torus orbit in the literal
chart class. The partition has four choices per coordinate. -/
theorem affine_torus_chart_partition {s N d : ℕ} [NeZero N] (hs : 1 ≤ s)
    (F : (Fin d → ℝ) → ℝ) (L : ℝ≥0) (a c : Fin d → ℝ)
    (hF : ∀ z, F z ∈ Icc 0 1) (hL : LipschitzWith L F)
    (hPeriodic : ∀ (y : Fin d → ℝ) (k : Fin d → ℤ),
      F (fun i => y i + (k i : ℝ)) = F y) :
    ∃ W : (Fin d → Fin 4) → ZMod N → ℝ,
      (∀ j, Chart s N (d + log (2 + ((4*d + L : ℝ≥0) : ℝ))) (W j)) ∧
      ∀ x, F (fun i => a i * (x.val : ℝ) + c i) = ∑ j, W j x := by
  classical
  let B (j : Fin d → Fin 4) (z : Fin d → ℝ) :=
    boxTent z * F (fun i => quarterCenter j i - z i)
  let P (j : Fin d → Fin 4) (i : Fin d) : MvPolynomial (Unit ⊕ Fin i) ℝ :=
    C (c i - quarterCenter j i) + monomial (Finsupp.single (Sum.inl ()) 1) (a i)
  let atSlot (j : Fin d → Fin 4) (x : ZMod N) (z : Fin d → ℤ) (i : Fin d) :=
    (z i : ℝ) - aeval (Sum.elim (fun _ => (x.val : ℝ))
      (fun k : Fin i => (z (k.castLE i.2.le) : ℝ))) (P j i)
  let W (j : Fin d → Fin 4) (x : ZMod N) := ∑' z, B j (atSlot j x z)
  have hB (j : Fin d → Fin 4) (z : Fin d → ℝ) : B j z ∈ Icc 0 1 :=
    ⟨mul_nonneg (boxTent_unit z).1 (hF _).1, mul_le_one₀ (boxTent_unit z).2 (hF _).1 (hF _).2⟩
  refine ⟨W, ?_, ?_⟩
  · intro j
    refine ⟨d, fun _ => 1, P j, B j, 4*d+L, monotone_const, fun _ => ⟨le_rfl, hs⟩,
      ?_, hB j, fun z hz => boxTent_support (mul_ne_zero_iff.mp hz).1, ?_, le_rfl, fun _ => rfl⟩
    · intro i
      let w : Unit ⊕ Fin i → ℕ := Sum.elim 1 (fun _ => 1)
      change P j i ∈ restrictSupport ℝ {m | m.weight w ≤ 1}
      unfold P
      apply add_mem
      · change monomial 0 (c i - quarterCenter j i) ∈ restrictSupport ℝ {m | m.weight w ≤ 1}
        rw [monomial_mem_restrictSupport]
        exact Or.inl (by simp)
      · rw [monomial_mem_restrictSupport]
        exact Or.inl (by simp [Finsupp.weight_single, w])
    · refine LipschitzWith.of_dist_le_mul fun x y => ?_
      let T (z : Fin d → ℝ) (i : Fin d) := quarterCenter j i - z i
      have hT : dist (T x) (T y) ≤ dist x y := by
        apply (dist_pi_le_iff dist_nonneg).mpr
        intro i
        simp only [T, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm]
        exact dist_le_pi_dist x y i
      calc
        dist (B j x) (B j y) ≤ dist (boxTent x) (boxTent y) + dist (F (T x)) (F (T y)) := by
          simp only [Real.dist_eq]
          exact abs_unit_product_sub (boxTent_unit x) (hF _) (boxTent_unit y) (hF _)
        _ ≤ ((4*d : ℝ≥0) : ℝ) * dist x y + (L : ℝ) * dist x y :=
          add_le_add (boxTent_lip.dist_le_mul x y)
            ((hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hT L.coe_nonneg))
        _ = _ := by push_cast; ring
  · intro x
    let y : Fin d → ℝ := fun i => a i * (x.val : ℝ) + c i
    have hSlot (j : Fin d → Fin 4) (z : Fin d → ℤ) (i : Fin d) :
        atSlot j x z i = (z i : ℝ) - y i + quarterCenter j i := by
      unfold atSlot P y
      rw [← C_mul_X_eq_monomial, map_add, map_mul, aeval_C, aeval_C, aeval_X]
      simp only [Sum.elim_inl, Algebra.algebraMap_self_apply]
      ring
    have hBval (j : Fin d → Fin 4) (z : Fin d → ℤ) :
        B j (atSlot j x z) = boxTent (atSlot j x z) * F y := by
      have harg : (fun i => quarterCenter j i - atSlot j x z i) =
          (fun i => y i + ((-z i : ℤ) : ℝ)) := by
        funext i
        rw [hSlot, Int.cast_neg]
        ring
      simp only [B, harg, hPeriodic]
    have hPart : (∑ j : Fin d → Fin 4, ∑' z : Fin d → ℤ,
        ENNReal.ofReal (boxTent (atSlot j x z))) = 1 := by
      simpa only [boxTent, hSlot, sub_eq_add_neg, quarterCenter] using
        (quarter_partition (fun i _ => -y i))
    have hPartF : (∑ j : Fin d → Fin 4, ∑' z : Fin d → ℤ,
        ENNReal.ofReal (B j (atSlot j x z))) = ENNReal.ofReal (F y) := by
      simp only [hBval, ENNReal.ofReal_mul (boxTent_unit _).1, ENNReal.tsum_mul_right,
        ← Finset.sum_mul, hPart, one_mul]
    have hFinite (j : Fin d → Fin 4) :
        (∑' z : Fin d → ℤ, ENNReal.ofReal (B j (atSlot j x z))) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal (F y)) ENNReal.ofReal_ne_top ?_
      rw [← hPartF]
      exact Finset.single_le_sum
        (f := fun k => ∑' z : Fin d → ℤ, ENNReal.ofReal (B k (atSlot k x z)))
        (fun _ _ => zero_le) (Finset.mem_univ j)
    change F y = ∑ j, W j x
    rw [← ENNReal.toReal_ofReal (hF y).1, ← hPartF, ENNReal.toReal_sum (fun j _ => hFinite j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    exact tsum_congr fun z => ENNReal.toReal_ofReal (hB j _).1

/-- Signed score bound for a periodic affine observable, extracted directly
from the chart comparison at the stated budget. -/
theorem affine_torus_upper {s N d : ℕ} [NeZero N] (hs : 1 ≤ s) {R : ℝ}
    (F : (Fin d → ℝ) → ℝ) (L : ℝ≥0) (a c : Fin d → ℝ)
    (hF : ∀ z, F z ∈ Icc 0 1) (hL : LipschitzWith L F)
    (hPeriodic : ∀ (y : Fin d → ℝ) (k : Fin d → ℤ),
      F (fun i => y i + (k i : ℝ)) = F y)
    (hCost : (d : ℝ) + log (2 + ((4*d + L : ℝ≥0) : ℝ)) ≤ R)
    (r : ZMod N → ℝ) (hUpper : ∀ v, Chart s N R v → (𝔼 x, r x * v x) ≤ exp (-R)) :
    (𝔼 x : ZMod N, r x * F (fun i => a i * (x.val : ℝ) + c i)) ≤ (4 : ℝ)^d * exp (-R) := by
  classical
  obtain ⟨W, hW, hVal⟩ := affine_torus_chart_partition (N := N) hs F L a c hF hL hPeriodic
  simp_rw [hVal, Finset.mul_sum, Finset.expect_sum_comm]
  calc
    _ ≤ ∑ _j : Fin d → Fin 4, exp (-R) :=
      Finset.sum_le_sum fun j _ => hUpper (W j) ((hW j).mono hCost)
    _ = _ := by simp [Fintype.card_pi]

end Erdos142A5

namespace Erdos142A5.Round3

open Erdos142A5 Real Set
open scoped BigOperators NNReal ZMod

private theorem fourier_abs_sum_correlation {N : ℕ} [NeZero N] (S U : ZMod N → ℂ)
    (hS : ∀ x, ‖S x‖ ≤ 1) (hU : ∀ x, ‖U x‖ ≤ 1) :
    (∑ k, ‖cyclicFourier (fun x => 𝔼 h, S h * U (h+x)) k‖) ≤ 1 := by
  have hp (W : ZMod N → ℂ) (hW : ∀ x, ‖W x‖ ≤ 1) :
      (∑ k, ‖cyclicFourier W k‖^2) ≤ 1 := by
    rw [cyclicFourier_parseval]
    exact (Finset.expect_le_expect fun x _ => by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hW x) 2).trans_eq
        (Fintype.expect_const _)
  have hS' : (∑ k, ‖cyclicFourier S (-k)‖^2) ≤ 1 := by
    refine le_trans (le_of_eq ?_) (hp S hS)
    exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k => ‖cyclicFourier S (-k)‖) (fun k => ‖cyclicFourier U k‖)
  have hprod :
      (∑ k, ‖cyclicFourier S (-k)‖^2) * (∑ k, ‖cyclicFourier U k‖^2) ≤ 1 := by
    exact mul_le_one₀ hS' (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hp U hU)
  simp only [cyclicFourier_corr, norm_mul]
  apply (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
    zero_le_one (by decide : 2 ≠ 0)).mp
  rw [one_pow]
  exact hcs.trans hprod

private theorem character_mask_as_affine {N : ℕ} [NeZero N] (k : ZMod N) (i j : Bool) (x : ZMod N) :
    positiveCharacterMask k i j x = trigonometricMask i j (-(k.val : ℝ) / N * (x.val : ℝ)) := by
  let a : ℝ := -(k.val : ℝ) / N
  have hcast : (((-((x.val : ℤ)*(k.val : ℤ)) : ℤ)) : ZMod N) = -(x*k) := by simp
  have hc : ZMod.stdAddChar (-(x*k)) =
      Complex.exp (((2 * Real.pi * (a * (x.val : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    rw [← hcast, ZMod.stdAddChar_coe]
    congr 1
    unfold a
    push_cast
    ring
  simp only [positiveCharacterMask, characterComponent, hc, trigonometricMask, a,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]

private theorem chart_upper_character_mask {N : ℕ} [NeZero N] {R : ℝ} (hR : 10 ≤ R)
    (r : ZMod N → ℝ) (hUpper : ∀ v, Chart 1 N R v → (𝔼 x, r x*v x) ≤ exp (-R))
    (k : ZMod N) (i j : Bool) : (𝔼 x, r x * positiveCharacterMask k i j x) ≤ 4*exp (-R) := by
  let F (y : Fin 1 → ℝ) := trigonometricMask i j (y 0)
  have hL : LipschitzWith 4 F := by
    have hEval : LipschitzWith 1 (fun y : Fin 1 → ℝ => y 0) := LipschitzWith.eval (0 : Fin 1)
    simpa only [mul_one, Function.comp_def, F] using (trigonometricMask_lip i j).comp hEval
  have hP (y : Fin 1 → ℝ) (z : Fin 1 → ℤ) :
      F (fun i => y i + (z i : ℝ)) = F y := trigonometricMask_periodic i j (y 0) (z 0)
  have hCost : ((1 : ℕ) : ℝ) + log (2 + ((4*(1 : ℕ) + (4 : ℝ≥0) : ℝ≥0) : ℝ)) ≤ R := by
    norm_num
    have hh := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
    norm_num at hh
    linarith
  simpa only [F, add_zero, character_mask_as_affine, pow_one] using
    affine_torus_upper (d := 1) le_rfl F 4 (fun _ => -(k.val : ℝ) / N) (fun _ => 0)
      (fun y => trigonometricMask_range i j (y 0)) hL hP hCost r hUpper

/-- Four signed character components have polynomial-budget positive chart
certificates. The statement permits a variable nonnegative baseline in uses
where `r` is a source-minus-baseline residual. -/
theorem spectrum_of_chart_upper_near_mean {N : ℕ} [NeZero N] {R t : ℝ}
    (hR : 10 ≤ R) (hGap : t+8 ≤ R) (r : ZMod N → ℝ)
    (hMean : -(exp (-t)/4) ≤ 𝔼 x, r x)
    (hUpper : ∀ v, Chart 1 N R v → (𝔼 x, r x*v x) ≤ exp (-R)) :
    ∀ k, ‖cyclicFourier (fun x => (r x : ℂ)) k‖ ≤ exp (-t) := by
  have h3 : (3 : ℝ) ≤ exp 2 := by linarith [add_one_le_exp (2 : ℝ)]
  have h32 : (32 : ℝ) ≤ exp 8 := by
    calc
      _ ≤ (3:ℝ)^4 := by norm_num
      _ ≤ exp (2:ℝ)^4 := pow_le_pow_left₀ (by norm_num) h3 4
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hSmall : 32 * exp (-R) ≤ exp (-t) := by
    calc
      _ ≤ exp 8 * exp (-R) := mul_le_mul_of_nonneg_right h32 (exp_nonneg _)
      _ = exp (8-R) := by rw [← exp_add]; congr 1
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  intro k
  have hs := spectrum_of_positive_masks r hMean
    (chart_upper_character_mask hR r hUpper) k
  linarith

/-- The relative degree-one bilinear estimate at the quadratic chart budget
on the region where the signed mean has a small deficit. -/
theorem degree_one_bilinear_near_mean {N : ℕ} [NeZero N] {b e : ℝ}
    (hb : 2 ≤ b) (he : 0 ≤ e) (f g U : ZMod N → ℝ) (H : Finset (ZMod N))
    (hg : ∀ x, 0 ≤ g x) (hU : ∀ x, U x ∈ Icc 0 1)
    (hMean : -(exp (-(3*b))/4) ≤ 𝔼 x, (f x-g x))
    (hUpper : ∀ v, Chart 1 N ((b+2)^2) v →
      (𝔼 x, (f x-g x)*v x) ≤ exp (-((b+2)^2))) :
    (𝔼 h, indicatorMask H h * (𝔼 x, (f x-(1+e)*g x)*U (x+h))) ≤ exp (-(3*b)) := by
  classical
  let r (x : ZMod N) := f x-g x
  let K (x : ZMod N) := 𝔼 h, indicatorMask H h * U (h+x)
  have hR : 10 ≤ (b+2)^2 := by nlinarith [sq_nonneg (b-2)]
  have hGap : 3*b+8 ≤ (b+2)^2 := by nlinarith [sq_nonneg (b-2)]
  have hSpec := spectrum_of_chart_upper_near_mean hR hGap r hMean hUpper
  have hNorm : (∑ k, ‖cyclicFourier (fun x => (K x : ℂ)) k‖) ≤ 1 := by
    simp only [K, Complex.ofReal_expect, Complex.ofReal_mul]
    refine fourier_abs_sum_correlation (fun h => (indicatorMask H h : ℂ)) (fun x => (U x : ℂ)) ?_ ?_
    · intro h
      have hh := indicatorMask_mem H h
      simpa [abs_of_nonneg hh.1] using hh.2
    · intro x
      simpa [abs_of_nonneg (hU x).1] using (hU x).2
  have hFourier : (𝔼 x, (r x : ℂ)*(K x : ℂ)) =
      ∑ k, cyclicFourier (fun x => (r x : ℂ)) (-k) * cyclicFourier (fun x => (K x : ℂ)) k := by
    conv_lhs => arg 2; ext x; rw [← cyclicFourier_inverse (fun x => (K x : ℂ)) x]
    simp only [Finset.mul_sum, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [← mul_assoc]
    rw [← Finset.expect_mul]
    congr 1
    exact Finset.expect_congr rfl (fun x _ => by simp [mul_comm])
  calc
    _ ≤ 𝔼 h, indicatorMask H h * (𝔼 x, r x * U (x+h)) := by
      refine Finset.expect_le_expect fun h _ => mul_le_mul_of_nonneg_left ?_ (indicatorMask_mem H h).1
      refine Finset.expect_le_expect fun x _ => mul_le_mul_of_nonneg_right ?_ (hU _).1
      dsimp [r]
      nlinarith [mul_nonneg he (hg x)]
    _ = 𝔼 x, r x * K x := by
      simp only [K, Finset.mul_expect]
      rw [Finset.expect_comm]
      exact Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun h _ => by
        rw [add_comm x h]
        ring
    _ ≤ ‖𝔼 x, (r x : ℂ)*(K x : ℂ)‖ := by
      simpa only [Complex.re_expect, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero] using (Complex.re_le_norm (𝔼 x, (r x : ℂ)*(K x : ℂ)))
    _ ≤ exp (-(3*b)) := by
      rw [hFourier]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ k, exp (-(3*b)) * ‖cyclicFourier (fun x => (K x : ℂ)) k‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hSpec (-k)) (norm_nonneg _)
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_of_le_one_right (exp_nonneg _) hNorm

/-- The degree-one chart comparison with the threshold allowed by the
second-moment estimate. The conclusion is for the parent's translated tests. -/
theorem translated_degree_one_quadratic_near_mean {N : ℕ} [NeZero N] {b e : ℝ}
    (hb : 2 ≤ b) (he : 0 ≤ e) (f g J : ZMod N → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hJ : ∀ x, J x ∈ Icc 0 (exp b))
    (hMean : -(exp (-(5*b/2))/4) ≤ 𝔼 x, (f x-g x))
    (hUpper : ∀ v, Chart 1 N ((b+2)^2) v →
      (𝔼 x, (f x-g x)*v x) ≤ exp (-((b+2)^2))) :
    ∃ E : Finset (ZMod N), (E.card : ℝ) ≤ exp (-b)*N ∧ ∀ h ∉ E, ∀ v,
      Chart 0 N b v → (𝔼 x, (f x-(1+e)*g x)*J (x+h)*v (h+x)) ≤ exp (-b) := by
  classical
  let r (x : ZMod N) := f x-g x
  let score (h : ZMod N) := 𝔼 x, r x*J (x+h)
  let E := Finset.univ.filter fun h => exp (-b) < score h
  have hR : 10 ≤ (b+2)^2 := by nlinarith [sq_nonneg (b-2)]
  have hGap : 5*b/2+8 ≤ (b+2)^2 := by nlinarith [sq_nonneg (b-2)]
  have hSpec := spectrum_of_chart_upper_near_mean hR hGap r hMean hUpper
  have hJ2 : (𝔼 x, ‖(J x : ℂ)‖^2) ≤ exp b^2 := by
    refine (Finset.expect_le_expect fun x _ => ?_).trans_eq (Fintype.expect_const _)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hJ x).1]
    exact pow_le_pow_left₀ (hJ x).1 (hJ x).2 2
  have hMoment : (𝔼 h, (score h)^2) ≤ exp (-(3*b)) := by
    have hh := corr_secondMoment_of_spectrum (fun x => (r x : ℂ)) (fun x => (J x : ℂ)) hSpec
    have hh' : (𝔼 h, (score h)^2) ≤ exp (-(5*b/2))^2 * (𝔼 x, ‖(J x : ℂ)‖^2) := by
      simpa only [score, ← Complex.ofReal_mul, ← Complex.ofReal_expect, Complex.norm_real,
        Real.norm_eq_abs, sq_abs] using hh
    refine hh'.trans ((mul_le_mul_of_nonneg_left hJ2 (sq_nonneg _)).trans_eq ?_)
    rw [pow_two, pow_two, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    ring
  have hDensity : (E.card : ℝ) / N * exp (-(2*b)) ≤ exp (-(3*b)) := by
    rw [← expect_finsetMask_mul_const]
    refine (Finset.expect_le_expect fun h _ => ?_).trans hMoment
    by_cases hh : h ∈ E
    · simp only [if_pos hh]
      have hscore := (Finset.mem_filter.mp hh).2
      have hn := pow_le_pow_left₀ (exp_nonneg _) hscore.le 2
      rwa [pow_two (exp (-b)), ← exp_add, show -b + -b = -(2*b) by ring] at hn
    · simpa [hh] using sq_nonneg (score h)
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hE : (E.card : ℝ) ≤ exp (-b)*N := by
    apply (div_le_iff₀ hNpos).mp
    apply (mul_le_mul_iff_of_pos_right (exp_pos (-(2*b)))).mp
    rwa [← exp_add, show -b + -(2*b) = -(3*b) by ring]
  refine ⟨E, hE, ?_⟩
  intro h hh v hv
  obtain ⟨c, hc, hvconst⟩ := hv.degreeZero
  have hScore : score h ≤ exp (-b) := by
    apply le_of_not_gt
    exact fun hs => hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
  calc
    _ ≤ 𝔼 x, r x*J (x+h)*c := by
      refine Finset.expect_le_expect fun x _ => ?_
      rw [hvconst]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hJ _).1) hc.1
      dsimp [r]
      nlinarith [mul_nonneg he (hg x)]
    _ = score h*c := (Finset.expect_mul ..).symm
    _ ≤ exp (-b)*c := mul_le_mul_of_nonneg_right hScore hc.1
    _ ≤ exp (-b) := mul_le_of_le_one_right (exp_nonneg _) hc.2

end Erdos142A5.Round3

namespace Erdos142A5

open Real Set MvPolynomial
open scoped BigOperators NNReal Pointwise

noncomputable def ramp (a b width t : ℝ) : ℝ :=
  min 1 (max 0 (min (t - a) (b - t) / width))

noncomputable def carryLeft {N : ℕ} (u : ℤ → ℝ) (h : ZMod N) (η : ℝ) (x : ZMod N) : ℝ :=
  ramp 0 (N - (h.val : ℝ)) (η * N) x.val * u ((x.val : ℤ) + h.val)

noncomputable def carryRight {N : ℕ} (u : ℤ → ℝ) (h : ZMod N) (η : ℝ) (x : ZMod N) : ℝ :=
  ramp (N - (h.val : ℝ)) N (η * N) x.val * u ((x.val : ℤ) + h.val - N)

noncomputable def weightedSlots {ι : Type*} (w : ι → ℕ) (n : ℕ) : Submodule ℝ (MvPolynomial ι ℝ) :=
  restrictSupport ℝ {m | m.weight w ≤ n}

theorem weightedSlots_mono {ι : Type*} {w : ι → ℕ} {a b : ℕ} (h : a ≤ b) :
    weightedSlots w a ≤ weightedSlots w b :=
  restrictSupport_mono ℝ (fun m (hm : m.weight w ≤ a) => hm.trans h)

theorem weightedSlots_const {ι : Type*} (w : ι → ℕ) (n : ℕ) (c : ℝ) :
    C c ∈ weightedSlots w n := by
  change monomial 0 c ∈ restrictSupport ℝ {m | m.weight w ≤ n}
  rw [monomial_mem_restrictSupport]
  exact Or.inl (by simp)

theorem weightedSlots_X {ι : Type*} (w : ι → ℕ) (i : ι) :
    X i ∈ weightedSlots w (w i) := by
  rw [weightedSlots, X, monomial_mem_restrictSupport]
  exact Or.inl (by simp [Finsupp.weight_single])

theorem weightedSlots_mul {ι : Type*} {w : ι → ℕ} {a b : ℕ} {P Q : MvPolynomial ι ℝ}
    (hP : P ∈ weightedSlots w a) (hQ : Q ∈ weightedSlots w b) :
    P * Q ∈ weightedSlots w (a+b) := by
  have h := Submodule.mul_mem_mul hP hQ
  unfold weightedSlots at h ⊢
  rw [← restrictSupport_add] at h
  refine restrictSupport_mono ℝ (fun m hm => ?_) h
  obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp hm
  exact (map_add (Finsupp.weight w) u v).le.trans (Nat.add_le_add hu hv)

theorem weightedSlots_pow {ι : Type*} {w : ι → ℕ} {a : ℕ} {P : MvPolynomial ι ℝ}
    (hP : P ∈ weightedSlots w a) (k : ℕ) :
    P ^ k ∈ weightedSlots w (k*a) := by
  induction k with
  | zero => simpa using weightedSlots_const w 0 1
  | succ k ih =>
      rw [pow_succ, Nat.succ_mul]
      exact weightedSlots_mul ih hP

theorem weightedSlots_prod {ι κ : Type*} {w : ι → ℕ} (S : Finset κ)
    (a : κ → ℕ) (P : κ → MvPolynomial ι ℝ)
    (hP : ∀ i ∈ S, P i ∈ weightedSlots w (a i)) :
    (∏ i ∈ S, P i) ∈ weightedSlots w (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using weightedSlots_const w 0 1
  | insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact weightedSlots_mul (hP i (Finset.mem_insert_self _ _))
        (ih (fun j hj => hP j (Finset.mem_insert_of_mem hj)))

theorem weightedSlots_aeval {ι κ : Type*} {w : ι → ℕ} {w' : κ → ℕ}
    {v : ι → MvPolynomial κ ℝ} (hv : ∀ i, v i ∈ weightedSlots w' (w i))
    {n : ℕ} {P : MvPolynomial ι ℝ} (hP : P ∈ weightedSlots w n) :
    aeval v P ∈ weightedSlots w' n := by
  classical
  rw [P.as_sum, map_sum]
  apply Submodule.sum_mem
  intro m hm
  have hW : m.weight w ≤ n := (mem_restrictSupport_iff ℝ).mp hP hm
  rw [aeval_monomial]
  have hprod := weightedSlots_prod m.support (fun i => m i * w i)
    (fun i => v i ^ m i) (fun i _ => weightedSlots_pow (hv i) (m i))
  have hcost : ∑ i ∈ m.support, m i * w i = m.weight w := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hcost] at hprod
  change (C (coeff m P) * ∏ i ∈ m.support, v i ^ m i) ∈ weightedSlots w' n
  rw [C_mul']
  exact (weightedSlots w' n).smul_mem _ (weightedSlots_mono hW hprod)


private noncomputable def chartTerm {d : ℕ}
    (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
    (b : (Fin d → ℝ) → ℝ) (t : ℝ) (z : Fin d → ℤ) : ℝ :=
  b (fun i => (z i : ℝ) - aeval (Sum.elim (fun _ => t)
    (fun j => (z (j.castLE i.2.le) : ℝ))) (P i))

private theorem chartTerm_unique {d : ℕ}
    (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
    (b : (Fin d → ℝ) → ℝ)
    (hbox : ∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4)
    (t : ℝ) {y z : Fin d → ℤ} (hy : chartTerm P b t y ≠ 0) (hz : chartTerm P b t z ≠ 0) :
    y = z := by
  let shift (v : Fin d → ℤ) (i : Fin d) : ℝ :=
    aeval (Sum.elim (fun _ => t) fun j => (v (j.castLE i.2.le) : ℝ)) (P i)
  have heq (n : ℕ) : ∀ i : Fin d, i.val = n → y i = z i := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi
      have hshift : shift y i = shift z i := by
        dsimp only [shift]
        apply congrArg (fun ev : Unit ⊕ Fin i → ℝ => aeval ev (P i))
        funext j
        cases j with
        | inl _ => rfl
        | inr j =>
          change (y (j.castLE i.2.le) : ℝ) = (z (j.castLE i.2.le) : ℝ)
          rw [ih j.val (hi ▸ j.isLt) _ rfl]
      have hyb := abs_le.mp (hbox _ hy i)
      have hzb := abs_le.mp (hbox _ hz i)
      change -(1/4 : ℝ) ≤ (y i : ℝ) - shift y i ∧ (y i : ℝ) - shift y i ≤ 1/4 at hyb
      change -(1/4 : ℝ) ≤ (z i : ℝ) - shift z i ∧ (z i : ℝ) - shift z i ≤ 1/4 at hzb
      have hlt : (y i : ℝ) < (z i : ℝ) + 1 := by linarith [hyb.2, hzb.1]
      have hgt : (z i : ℝ) < (y i : ℝ) + 1 := by linarith [hzb.2, hyb.1]
      have hyz : y i < z i + 1 := by exact_mod_cast hlt
      have hzy : z i < y i + 1 := by exact_mod_cast hgt
      omega
  exact funext (fun i => heq i.val i rfl)

theorem Chart.mem_Icc {s N : ℕ} [NeZero N] {p : ℝ} {v : ZMod N → ℝ}
    (hv : Chart s N p v) (x : ZMod N) : v x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨d,w,P,b,L,hw,hwi,hP,hb,hs,hL,hp,he⟩ := hv
  have hx : v x = ∑' z, chartTerm P b (x.val : ℝ) z := he x
  rw [hx]
  by_cases hz : ∃ z, chartTerm P b (x.val : ℝ) z ≠ 0
  · obtain ⟨z,hz⟩ := hz
    rw [tsum_eq_single z (fun y hy => by
      by_contra hn
      exact hy (chartTerm_unique P b hs (x.val : ℝ) hn hz))]
    exact hb _
  · have hzero (z : Fin d → ℤ) : chartTerm P b (x.val : ℝ) z = 0 := by
      by_contra h
      exact hz ⟨z,h⟩
    simp only [hzero, tsum_zero, Set.mem_Icc, le_refl, zero_le_one, and_self]

private theorem ramp_bounds (a b w t : ℝ) : ramp a b w t ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem ramp_zero {a b w t : ℝ} (hw : 0 < w) (ht : t ≤ a ∨ b ≤ t) :
    ramp a b w t = 0 := by
  have h : min (t - a) (b - t) ≤ 0 := by
    rcases ht with h | h
    · exact (min_le_left _ _).trans (sub_nonpos.mpr h)
    · exact (min_le_right _ _).trans (sub_nonpos.mpr h)
  simp [ramp, max_eq_left (div_nonpos_of_nonpos_of_nonneg h hw.le)]

private theorem ramp_one {a b w t : ℝ} (hw : 0 < w) (ha : w ≤ t-a) (hb : w ≤ b-t) :
    ramp a b w t = 1 := by
  apply min_eq_left
  exact le_trans ((le_div_iff₀ hw).mpr (by simpa using le_min ha hb)) (le_max_right _ _)

theorem carry_bound :
  ∀ (N : ℕ) [NeZero N] (u : ℤ → ℝ), (∀ t, u t ∈ Icc 0 1) →
    ∀ (h : ZMod N) (η : ℝ), 0 < η →
      let e := fun x : ZMod N => u (x + h).val - carryLeft u h η x - carryRight u h η x
      (∀ x, e x ∈ Icc 0 1) ∧ (𝔼 x, e x) ≤ 4 * η + 4 / (N : ℝ) := by
  classical
  intro N _ u hu h η hη
  dsimp only
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let a := N - h.val
  have ha : (a : ℝ) = (N : ℝ) - h.val := by
    exact Nat.cast_sub (ZMod.val_lt h).le
  let k := ⌈η * (N : ℝ)⌉₊
  have hk : η * (N : ℝ) ≤ k := Nat.le_ceil _
  have hw : 0 < η * (N : ℝ) := mul_pos hη hN
  let bad := ((Finset.range k ∪ Finset.Ico (a-k) a) ∪ Finset.Ico a (a+k)) ∪
    Finset.Ico (N-k) N
  have hbad : bad.card ≤ 4*k := by
    have h₁ := Finset.card_union_le (Finset.range k) (Finset.Ico (a-k) a)
    have h₂ := Finset.card_union_le (Finset.range k ∪ Finset.Ico (a-k) a) (Finset.Ico a (a+k))
    have h₃ := Finset.card_union_le ((Finset.range k ∪ Finset.Ico (a-k) a) ∪
      Finset.Ico a (a+k)) (Finset.Ico (N-k) N)
    simp only [Finset.card_range, Nat.card_Ico] at h₁ h₂ h₃
    dsimp only [bad]
    omega
  let e := fun x : ZMod N => u (x+h).val - carryLeft u h η x - carryRight u h η x
  have he (x : ZMod N) : e x ∈ Icc 0 1 ∧ (x.val ∉ bad → e x = 0) := by
    have hx := ZMod.val_lt x
    have hh := ZMod.val_lt h
    have strips (hn : x.val ∉ bad) :
        k ≤ x.val ∧ (x.val < a → k + x.val < a) ∧
          (a ≤ x.val → a + k ≤ x.val) ∧ x.val < N-k := by
      simp only [bad, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hn
      omega
    rcases lt_or_ge x.val a with hxa | hax
    · have hv : ((x+h).val : ℤ) = (x.val : ℤ) + h.val := by
        rw [ZMod.val_add_of_lt (show x.val + h.val < N by omega), Nat.cast_add]
      have hxar : (x.val : ℝ) ≤ a := by exact_mod_cast hxa.le
      have rr : ramp ((N : ℝ) - h.val) N (η*N) x.val = 0 :=
        ramp_zero hw (Or.inl (ha ▸ hxar))
      have heq : e x = (1 - ramp 0 ((N : ℝ)-h.val) (η*N) x.val) * u (x+h).val := by
        dsimp [e, carryLeft, carryRight]
        rw [← hv, rr]
        ring
      rw [heq]
      constructor
      · obtain ⟨hr₀,hr₁⟩ := ramp_bounds 0 ((N : ℝ)-h.val) (η*N) x.val
        exact ⟨mul_nonneg (sub_nonneg.mpr hr₁) (hu _).1,
          mul_le_one₀ (by linarith) (hu _).1 (hu _).2⟩
      · intro hn
        obtain ⟨hfirst,hsecond,_,_⟩ := strips hn
        have hxk : (k : ℝ) ≤ x.val := by exact_mod_cast hfirst
        have hxa' : (k : ℝ) + x.val ≤ a := by exact_mod_cast (hsecond hxa).le
        have hr := ramp_one hw (by linarith : η*N ≤ (x.val : ℝ) - 0)
          (by linarith : η*N ≤ (N : ℝ)-h.val-x.val)
        rw [hr, sub_self, zero_mul]
    · have hv : ((x+h).val : ℤ) = (x.val : ℤ) + h.val - N := by
        have hval := ZMod.val_add_val_of_le (show N ≤ x.val + h.val by omega)
        omega
      have hxar : (a : ℝ) ≤ x.val := by exact_mod_cast hax
      have rl : ramp 0 ((N : ℝ)-h.val) (η*N) x.val = 0 :=
        ramp_zero hw (Or.inr (ha ▸ hxar))
      have heq : e x = (1 - ramp ((N : ℝ)-h.val) N (η*N) x.val) * u (x+h).val := by
        dsimp [e, carryLeft, carryRight]
        rw [← hv, rl]
        ring
      rw [heq]
      constructor
      · obtain ⟨hr₀,hr₁⟩ := ramp_bounds ((N : ℝ)-h.val) N (η*N) x.val
        exact ⟨mul_nonneg (sub_nonneg.mpr hr₁) (hu _).1,
          mul_le_one₀ (by linarith) (hu _).1 (hu _).2⟩
      · intro hn
        obtain ⟨_,_,hthird,hlast⟩ := strips hn
        have hxa' : (a : ℝ) + k ≤ x.val := by exact_mod_cast hthird hax
        have hxn : (x.val : ℝ) + k ≤ N := by exact_mod_cast (show x.val + k ≤ N by omega)
        have hr := ramp_one hw (by linarith : η*N ≤ (x.val : ℝ) - ((N : ℝ)-h.val))
          (by linarith : η*N ≤ (N : ℝ)-x.val)
        rw [hr, sub_self, zero_mul]
  have hsum : ∑ x : ZMod N, e x ≤ (bad.card : ℝ) := by
    let B := Finset.univ.filter (fun x : ZMod N => x.val ∈ bad)
    have hB : B.card ≤ bad.card :=
      Finset.card_le_card_of_injOn ZMod.val (by
        intro x hx
        exact (Finset.mem_filter.mp hx).2) (fun _ _ _ _ h => ZMod.val_injective N h)
    calc
      ∑ x : ZMod N, e x = ∑ x ∈ B, e x := by
        symm
        apply Finset.sum_subset (Finset.subset_univ B)
        intro x hx hxB
        apply (he x).2
        simpa [B] using hxB
      _ ≤ ∑ x ∈ B, (1 : ℝ) := Finset.sum_le_sum fun x _ => (he x).1.2
      _ = B.card := by simp
      _ ≤ bad.card := by exact_mod_cast hB
  refine ⟨fun x => (he x).1, ?_⟩
  change (𝔼 x, e x) ≤ _
  rw [Finset.expect, Finset.card_univ, ZMod.card, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast]
  have hsum' : ∑ x : ZMod N, e x ≤ 4 * η * N + 4 := by
    have hc : (bad.card : ℝ) ≤ 4 * k := by exact_mod_cast hbad
    have hk' : (k : ℝ) < η * N + 1 := Nat.ceil_lt_add_one hw.le
    linarith
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ hN).mpr
  rw [add_mul, div_mul_cancel₀ _ hN.ne']
  exact hsum'

private def chartWeight {d : ℕ} (w : Fin d → ℕ) (i : Fin d) : Unit ⊕ Fin i → ℕ :=
  Sum.elim 1 fun j => w (j.castLE i.2.le)

private def prependVar {d : ℕ} (i : Fin d) : Unit ⊕ Fin i → Unit ⊕ Fin i.succ :=
  Sum.map id Fin.succ

private noncomputable def translatedVars {d : ℕ} (i : Fin d) (c : ℝ) :
    Unit ⊕ Fin i → MvPolynomial (Unit ⊕ Fin i.succ) ℝ :=
  Sum.elim (fun _ => X (Sum.inl ()) + C c) (fun j => X (prependVar i (Sum.inr j)))

private theorem translatedVars_mem {d : ℕ} (w : Fin d → ℕ) (i : Fin d) (c : ℝ)
    (j : Unit ⊕ Fin i) :
    translatedVars i c j ∈ weightedSlots (chartWeight (Fin.cons 1 w) i.succ) (chartWeight w i j) := by
  cases j with
  | inl j =>
      have hX := weightedSlots_X (chartWeight (Fin.cons 1 w) i.succ) (Sum.inl ())
      have hC := weightedSlots_const (chartWeight (Fin.cons 1 w) i.succ) 1 c
      exact Submodule.add_mem _ hX hC
  | inr j =>
      exact weightedSlots_X (chartWeight (Fin.cons 1 w) i.succ) (prependVar i (Sum.inr j))

private theorem aeval_subst_real {ι κ : Type*} (v : κ → ℝ)
    (f : ι → MvPolynomial κ ℝ) (P : MvPolynomial ι ℝ) :
    aeval v (aeval f P) = aeval (fun i => aeval v (f i)) P := by
  have h : (aeval v).comp (aeval f) = aeval (fun i => aeval v (f i)) := by
    ext i
    simp
  exact DFunLike.congr_fun h P

private theorem ramp_unit (a b width x : ℝ) :
    ramp a b width x ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem ramp_nonzero {a b width x : ℝ} (hwidth : 0 < width)
    (h : ramp a b width x ≠ 0) : a < x ∧ x < b := by
  have hh : 0 < min (x-a) (b-x) / width := by
    by_contra h₀
    apply h
    simp [ramp, max_eq_left (le_of_not_gt h₀)]
  exact ⟨sub_pos.mp ((lt_min_iff.mp (div_pos_iff_of_pos_right hwidth |>.mp hh)).1),
    sub_pos.mp ((lt_min_iff.mp (div_pos_iff_of_pos_right hwidth |>.mp hh)).2)⟩

private theorem slotBump_lip (a b width : ℝ) (hw : 0 < width) :
    LipschitzWith ⟨width⁻¹, inv_nonneg.mpr hw.le⟩
      (fun z => ramp a b width (1/4-z)) := by
  let K : ℝ≥0 := ⟨width⁻¹, inv_nonneg.mpr hw.le⟩
  have h₁ : LipschitzWith 1 (fun z : ℝ => 1/4-z-a) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show (1/4-x-a)-(1/4-y-a) = -(x-y) by ring, abs_neg]
  have h₂ : LipschitzWith 1 (fun z : ℝ => b-(1/4-z)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show (b-(1/4-x))-(b-(1/4-y)) = x-y by ring]
  have hbase : LipschitzWith 1 (fun z : ℝ => min (1/4-z-a) (b-(1/4-z))) := by
    simpa using h₁.min h₂
  have hdiv : LipschitzWith K (fun z : ℝ => min (1/4-z-a) (b-(1/4-z)) / width) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hh := hbase.dist_le_mul x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hh
    simp only [Real.dist_eq, ← sub_div]
    rw [abs_div, abs_of_pos hw, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hw.le)
  have hmax : LipschitzWith K (fun z : ℝ => max 0 (min (1/4-z-a) (b-(1/4-z)) / width)) := by
    simpa only [zero_max] using (LipschitzWith.const (α := ℝ) (0 : ℝ)).max hdiv
  change LipschitzWith K (fun z => min 1 (max 0 (min (1/4-z-a) (b-(1/4-z)) / width)))
  simpa only [zero_max] using (LipschitzWith.const (α := ℝ) (1 : ℝ)).min hmax

private theorem tail_lipschitz (d : ℕ) :
    LipschitzWith 1 (Fin.tail : (Fin (d+1) → ℝ) → (Fin d → ℝ)) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simp only [NNReal.coe_one, one_mul]
    exact (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist x y i.succ

/-- A bounded chart's two translated components may be formed without a
representation theorem for nilsequences. -/
theorem Chart.cut_integer_orbit {s N : ℕ} [NeZero N] (hs : 0 < s)
    {p : ℝ} {v : ZMod N → ℝ} (hv : Chart s N p v) :
    ∃ u : ℤ → ℝ, (∀ t, u t ∈ Icc 0 1) ∧ (∀ x, v x = u x.val) ∧
      ∀ (a b η : ℝ), 0 ≤ a → b ≤ (N : ℝ) → 0 < η → η ≤ 1 → ∀ c : ℤ,
      Chart s N (p + 2 + log (2/η)) (fun x : ZMod N =>
        ramp a b (η*N) x.val * u ((x.val : ℤ) + c)) := by
  classical
  obtain ⟨d,w,P,B,L,hw,hwi,hP,hB,hbox,hLip,hcost,hv⟩ := hv
  let val (t : ℝ) (z : Fin d → ℤ) (i : Fin d) : ℝ :=
    aeval (Sum.elim (fun _ => t) fun j => (z (j.castLE i.2.le) : ℝ)) (P i)
  let term (t : ℝ) (z : Fin d → ℤ) : ℝ := B (fun i => (z i : ℝ) - val t z i)
  let u (t : ℤ) : ℝ := ∑' z, term t z
  have hu (t : ℤ) : u t ∈ Icc 0 1 := by
    have hconst : Chart s 1 p (fun _ => u t) := by
      refine ⟨d, w, (fun i => aeval (Sum.elim (fun _ => C (t : ℝ)) fun j => X (Sum.inr j)) (P i)),
        B, L, hw, hwi, ?_, hB, hbox, hLip, hcost, ?_⟩
      · intro i
        apply weightedSlots_aeval _ (hP i)
        intro j
        cases j with
        | inl _ => exact weightedSlots_const (chartWeight w i) 1 t
        | inr j => exact weightedSlots_X (chartWeight w i) (Sum.inr j)
      · intro x
        unfold u term val
        apply tsum_congr
        intro z
        congr 1
        funext i
        rw [aeval_subst_real]
        apply congrArg (fun y : ℝ => (z i : ℝ) - y)
        apply congrArg (fun input : Unit ⊕ Fin i → ℝ => aeval input (P i))
        funext j
        cases j <;> simp
    exact hconst.mem_Icc 0
  refine ⟨u, hu, by intro x; rw [hv]; rfl, ?_⟩
  intro a b η ha hb hη hη₁ c
  let n : ℝ := N
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let A : ℝ := a / (2*n)
  let D : ℝ := b / (2*n)
  let width : ℝ := η/2
  have hw₀ : 0 < width := by dsimp [width]; positivity
  let K : ℝ≥0 := ⟨width⁻¹, inv_nonneg.mpr hw₀.le⟩
  let b₀ (z : ℝ) : ℝ := ramp A D width (1/4-z)
  let B' (z : Fin (d+1) → ℝ) : ℝ := b₀ (z 0) * B (Fin.tail z)
  let w' : Fin (d+1) → ℕ := Fin.cons 1 w
  let P₀ : MvPolynomial (Unit ⊕ Fin (0 : Fin (d+1))) ℝ :=
    C (2*n)⁻¹ * X (Sum.inl ()) - C (1/4)
  let P' (i : Fin (d+1)) : MvPolynomial (Unit ⊕ Fin i) ℝ :=
    Fin.cases P₀ (fun j => aeval (translatedVars j c) (P j)) i
  have hK : (K : ℝ) = 2/η := by
    change (η/2)⁻¹ = 2/η
    rw [inv_div]
  have hk₂ : 2 ≤ (K : ℝ) := by
    rw [hK]
    exact (le_div_iff₀ hη).mpr (by linarith)
  have hB' (z : Fin (d+1) → ℝ) : B' z ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨h₁,h₂⟩ := ramp_unit A D width (1/4-z 0)
    exact ⟨mul_nonneg h₁ (hB _).1, mul_le_one₀ h₂ (hB _).1 (hB _).2⟩
  have hhead {z : ℝ} (hz : b₀ z ≠ 0) : |z| ≤ 1/4 := by
    obtain ⟨h₁,h₂⟩ := ramp_nonzero hw₀ hz
    have hA : 0 ≤ A := div_nonneg ha (by positivity)
    have hD : D ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 2*n)).mpr (by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨d+1, w', P', B', K+L, ?_, ?_, ?_, hB', ?_, ?_, ?_, ?_⟩
  · intro i j hij
    refine Fin.cases ?_ (fun i => ?_) i hij
    · intro _
      refine Fin.cases (by simp [w']) (fun j => ?_) j
      simpa [w'] using (hwi j).1
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · intro hij
        simpa [w'] using hw (Fin.succ_le_succ_iff.mp hij)
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [w'] using Nat.one_le_iff_ne_zero.mpr hs.ne'
    · simpa [w'] using hwi j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change P₀ ∈ weightedSlots (chartWeight w' 0) 1
      apply Submodule.sub_mem
      · exact (weightedSlots_mul (weightedSlots_const (chartWeight w' 0) 0 _)
          (weightedSlots_X (chartWeight w' 0) (Sum.inl ()) ))
      · exact weightedSlots_const (chartWeight w' 0) 1 _
    · change aeval (translatedVars j c) (P j) ∈ weightedSlots (chartWeight w' j.succ) (w j)
      exact weightedSlots_aeval (translatedVars_mem w j c) (hP j)
  · intro z hz i
    have hz₀ : b₀ (z 0) ≠ 0 := (mul_ne_zero_iff.mp hz).1
    have hzB : B (Fin.tail z) ≠ 0 := (mul_ne_zero_iff.mp hz).2
    exact Fin.cases (hhead hz₀) (fun j => hbox _ hzB j) i
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hKlip : LipschitzWith K b₀ := slotBump_lip A D width hw₀
    have h₁ := hKlip.dist_le_mul (x 0) (y 0)
    have h₂ := hLip.dist_le_mul (Fin.tail x) (Fin.tail y)
    have ht : dist (Fin.tail x) (Fin.tail y) ≤ dist x y := by
      simpa using (tail_lipschitz d).dist_le_mul x y
    simp only [Real.dist_eq] at h₁ h₂
    rw [Real.dist_eq]
    calc
      _ ≤ |b₀ (x 0) - b₀ (y 0)| + |B (Fin.tail x) - B (Fin.tail y)| :=
        abs_unit_product_sub (ramp_unit ..) (hB _) (ramp_unit ..) (hB _)
      _ ≤ (K : ℝ) * dist x y + (L : ℝ) * dist x y := by
        have hx : |b₀ (x 0) - b₀ (y 0)| ≤ (K : ℝ) * dist (x 0) (y 0) := by
          simpa only [Real.dist_eq] using h₁
        have hy : |B (Fin.tail x) - B (Fin.tail y)| ≤ (L : ℝ) * dist (Fin.tail x) (Fin.tail y) := by
          simpa [Real.dist_eq] using h₂
        exact add_le_add (hx.trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y 0) K.coe_nonneg))
          (hy.trans (mul_le_mul_of_nonneg_left ht L.coe_nonneg))
      _ = _ := by push_cast; ring
  · have hbound : 2 + ((K+L : ℝ≥0) : ℝ) ≤ (2+(L : ℝ)) * (K : ℝ) := by
      push_cast
      have hleft : 2 + (K : ℝ) ≤ 2 * (K : ℝ) := by linarith only [hk₂]
      have hright : (L : ℝ) ≤ (L : ℝ) * (K : ℝ) :=
        le_mul_of_one_le_right L.coe_nonneg (by linarith only [hk₂])
      calc
        2 + ((K : ℝ) + (L : ℝ)) = (2 + (K : ℝ)) + (L : ℝ) := by ring
        _ ≤ 2*(K : ℝ) + (L : ℝ)*(K : ℝ) := add_le_add hleft hright
        _ = _ := by ring
    have hlogs : log (2 + ((K+L : ℝ≥0) : ℝ)) ≤ log (2+(L : ℝ)) + log (2/η) := by
      refine (log_le_log (by positivity) hbound).trans_eq ?_
      rw [log_mul (by positivity) (by positivity), hK]
    push_cast at hlogs ⊢
    linarith only [hcost, hlogs]
  · intro x
    let ev (z : Fin (d+1) → ℤ) (i : Fin (d+1)) : ℝ :=
      aeval (Sum.elim (fun _ => (x.val : ℝ)) fun j => (z (j.castLE i.2.le) : ℝ)) (P' i)
    have hx₀ : 0 ≤ (x.val : ℝ)/(2*n) := by positivity
    have hx₁ : (x.val : ℝ)/(2*n) ≤ 1/2 := by
      have hx : (x.val : ℝ) ≤ n := by dsimp [n]; exact_mod_cast (ZMod.val_lt x).le
      apply (div_le_iff₀ (by positivity : 0 < 2*n)).mpr
      linarith
    have ev₀ (z : Fin (d+1) → ℤ) : ev z 0 = (x.val : ℝ)/(2*n) - 1/4 := by
      change aeval (Sum.elim (fun _ => (x.val : ℝ)) _) P₀ = _
      simp only [P₀, map_sub, map_mul, aeval_C, aeval_X, Sum.elim_inl,
        Algebra.algebraMap_self_apply, div_eq_mul_inv, mul_comm]
    have ev_succ (z : Fin (d+1) → ℤ) (i : Fin d) :
        ev z i.succ = val ((x.val : ℝ) + c) (Fin.tail z) i := by
      change aeval _ (aeval (translatedVars i c) (P i)) = _
      rw [aeval_subst_real]
      change aeval _ (P i) = aeval _ (P i)
      apply congrArg (fun input : Unit ⊕ Fin i → ℝ => aeval input (P i))
      funext j
      cases j with
      | inl j => simp [translatedVars]
      | inr j => simp [translatedVars, prependVar]; rfl
    have hb₀ (k : ℤ) :
        b₀ ((k : ℝ) - ((x.val : ℝ)/(2*n) - 1/4)) =
          if k = 0 then ramp a b (η*n) x.val else 0 := by
      by_cases hk : k = 0
      · subst k
        simp only [Int.cast_zero, b₀]
        have ht : (1/4:ℝ)-(0-((x.val : ℝ)/(2*n)-1/4)) = (x.val : ℝ)/(2*n) := by ring
        rw [ht]
        simp only [ramp, A, D, width, ← sub_div]
        rw [min_div_div_right (by positivity : 0 ≤ 2*n), div_div]
        congr 3
        ring
      · rw [if_neg hk]
        by_contra h
        have hq := abs_le.mp (hhead h)
        have hlo : (-1 : ℝ) < k := by linarith [hq.1]
        have hhi : (k : ℝ) < 1 := by linarith [hq.2]
        have hlo' : -1 < k := by exact_mod_cast hlo
        have hhi' : k < 1 := by exact_mod_cast hhi
        omega
    let r : ℝ := ramp a b (η*n) x.val
    let t : ℤ := (x.val : ℤ) + c
    have hk (z : Fin (d+1) → ℤ) :
        B' (fun i => (z i : ℝ) - ev z i) =
          if z 0 = 0 then r * term t (Fin.tail z) else 0 := by
      have hc : ((t : ℤ) : ℝ) = (x.val : ℝ) + c := by dsimp [t]; push_cast; rfl
      change b₀ ((z 0 : ℝ) - ev z 0) * B (fun i => (z i.succ : ℝ) - ev z i.succ) = _
      rw [ev₀, hb₀]
      simp only [ev_succ, term, hc]
      split <;> simp [r, Fin.tail]
    change r * (∑' z, term t z) = ∑' z, B' (fun i => (z i : ℝ) - ev z i)
    simp only [hk]
    rw [← tsum_mul_left]
    let j : (Fin d → ℤ) → Fin (d+1) → ℤ := fun z => Fin.cons (α := fun _ => ℤ) 0 z
    have hj : Function.Injective j := by
      intro z z' h
      exact congrArg Fin.tail h
    have hf : (fun z : Fin d → ℤ =>
      if j z 0 = 0 then r * term t (Fin.tail (j z)) else 0) =
        fun z => r * term t z := by
      funext z
      simp [j]
    rw [← hf]
    refine hj.tsum_eq (f := fun z => if z 0 = 0 then r * term t (Fin.tail z) else 0) ?_
    intro z hz
    have h0 : z 0 = 0 := by
      by_contra hn
      exact hz (by simp [hn])
    exact ⟨Fin.tail z, by simpa only [j, h0] using Fin.cons_self_tail z⟩

/-- Both carry cutoffs use the same bounded integer extension of the chart. -/
theorem Chart.carry_charts {s N : ℕ} [NeZero N] (hs : 0 < s)
    {p : ℝ} {v : ZMod N → ℝ} (hv : Chart s N p v) (h : ZMod N)
    {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ u : ℤ → ℝ, (∀ t, u t ∈ Icc 0 1) ∧ (∀ x, v x = u x.val) ∧
      Chart s N (p + 2 + log (2/η)) (carryLeft u h η) ∧
      Chart s N (p + 2 + log (2/η)) (carryRight u h η) := by
  obtain ⟨u, hu, hvu, hcut⟩ := hv.cut_integer_orbit hs
  refine ⟨u, hu, hvu, ?_, ?_⟩
  · exact hcut 0 ((N : ℝ) - h.val) η le_rfl (sub_le_self _ (by positivity)) hη hη₁ h.val
  · have hh : (h.val : ℝ) ≤ N := by exact_mod_cast (ZMod.val_lt h).le
    have h' := hcut ((N : ℝ) - h.val) N η (sub_nonneg.mpr hh) le_rfl hη hη₁ ((h.val : ℤ) - N)
    have he :
        (fun x : ZMod N => ramp ((N : ℝ)-h.val) N (η*N) x.val *
          u ((x.val : ℤ) + ((h.val : ℤ) - N))) = carryRight u h η := by
      funext x
      unfold carryRight
      rw [add_sub_assoc]
    rwa [he] at h'



private def splitSlots (V : Type*) (d e : ℕ) :
    ((Fin d → V) × (Fin e → V)) ≃ (Fin (d+e) → V) where
  toFun p := Fin.addCases p.1 p.2
  invFun z := (fun i => z (i.castAdd e), fun i => z (Fin.natAdd d i))
  left_inv p := by
    ext i <;> simp [Fin.addCases_left, Fin.addCases_right]
  right_inv z := by
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [Fin.addCases_left]
    · simp [Fin.addCases_right]

private theorem chartTerm_summable_norm {d : ℕ}
    (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
    (b : (Fin d → ℝ) → ℝ)
    (hbox : ∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1/4) (t : ℝ) :
    Summable (fun z => ‖chartTerm P b t z‖) := by
  classical
  apply summable_of_hasFiniteSupport
  by_cases hnz : ∃ z, chartTerm P b t z ≠ 0
  · obtain ⟨z, hz⟩ := hnz
    apply (Set.finite_singleton z).subset
    intro y hy
    exact Set.mem_singleton_iff.mpr (chartTerm_unique P b hbox t (by
      exact fun h => hy (by simp [h])) hz)
  · apply Set.finite_empty.subset
    intro y hy
    exact (hnz ⟨y, fun h => hy (by simp [h])⟩).elim

theorem Chart.degree_le {r s N : ℕ} [NeZero N] {p : ℝ} {v : ZMod N → ℝ}
    (hv : Chart r N p v) (hrs : r ≤ s) : Chart s N p v := by
  obtain ⟨d,w,P,b,L,hw,hwi,hP,hb,hs,hL,hp,he⟩ := hv
  exact ⟨d,w,P,b,L,hw,fun i => ⟨(hwi i).1,(hwi i).2.trans hrs⟩,hP,hb,hs,hL,hp,he⟩

/-- The weight-one block can precede the other triangular slots. Both ranks
add and the combined chart fits the sum of the two budgets. -/
theorem Chart.mul_degree_one {s N : ℕ} [NeZero N] (hs : 1 ≤ s) {p q : ℝ}
    {f g : ZMod N → ℝ} (hf : Chart 1 N p f) (hg : Chart s N q g) :
    Chart s N (p+q) (fun x => f x*g x) := by
  classical
  obtain ⟨d,w,P,B,L,_,hw,hP,hB,hBox,hLip,hp,hf⟩ := hf
  obtain ⟨e,w',P',B',L',hw',hwI,hP',hB',hBox',hLip',hq,hg⟩ := hg
  let combinedWeight : Fin (d+e) → ℕ := Fin.addCases w w'
  let R (i : Fin e) (j : Unit ⊕ Fin i) : Unit ⊕ Fin (Fin.natAdd d i) :=
    Sum.map id (Fin.natAdd d) j
  let poly (i : Fin (d+e)) : MvPolynomial (Unit ⊕ Fin i) ℝ :=
    Fin.addCases (fun i => P i) (fun i => aeval (fun j => X (R i j)) (P' i)) i
  let Lft (z : Fin (d+e) → ℝ) (i : Fin d) := z (i.castAdd e)
  let Rgt (z : Fin (d+e) → ℝ) (i : Fin e) := z (Fin.natAdd d i)
  let bump (z : Fin (d+e) → ℝ) := B (Lft z) * B' (Rgt z)
  have hW (i : Fin d) : w i = 1 := le_antisymm (hw i).2 (hw i).1
  have hCl (i : Fin d) : combinedWeight (i.castAdd e) = w i := Fin.addCases_left ..
  have hCr (i : Fin e) : combinedWeight (Fin.natAdd d i) = w' i := Fin.addCases_right ..
  have hPl (i : Fin d) : poly (i.castAdd e) = P i := Fin.addCases_left ..
  have hPr (i : Fin e) : poly (Fin.natAdd d i) = aeval (fun j => X (R i j)) (P' i) :=
    Fin.addCases_right ..
  have hSmallL (i : Fin d) (j : Fin i) :
      j.castLE (i.castAdd e).2.le = (j.castLE i.2.le).castAdd e := by rfl
  have hSmallR (i : Fin e) (j : Fin i) :
      (Fin.natAdd d j).castLE (Fin.natAdd d i).2.le = Fin.natAdd d (j.castLE i.2.le) := by rfl
  refine ⟨d+e, combinedWeight, poly, bump, L+L', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · rw [hCl, hCl, hW, hW]
    · rw [hCl, hCr, hW]
      exact (hwI _).1
    · exfalso
      rename_i i j
      change d + i.val ≤ j.val at hij
      omega
    · rw [hCr, hCr]
      apply hw'
      change d + _ ≤ d + _ at hij
      omega
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [hCl, hW]
      exact ⟨le_rfl, hs⟩
    · simpa only [hCr] using hwI j
  · intro i
    change poly i ∈ weightedSlots (chartWeight combinedWeight i) (combinedWeight i)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [hPl, hCl]
      have hh : chartWeight combinedWeight (i.castAdd e) = chartWeight w i := by
        funext j
        cases j with
        | inl u => rfl
        | inr j => exact (congrArg combinedWeight (hSmallL i j)).trans (hCl _)
      rw [hh]
      exact hP i
    · rw [hPr, hCr]
      apply weightedSlots_aeval _ (hP' i)
      intro j
      have hh : chartWeight combinedWeight (Fin.natAdd d i) (R i j) = chartWeight w' i j := by
        cases j with
        | inl u => rfl
        | inr j => exact (congrArg combinedWeight (hSmallR i j)).trans (hCr _)
      change X (R i j) ∈ weightedSlots (chartWeight combinedWeight (Fin.natAdd d i)) (chartWeight w' i j)
      rw [← hh]
      exact weightedSlots_X _ _
  · intro z
    exact ⟨mul_nonneg (hB _).1 (hB' _).1, mul_le_one₀ (hB _).2 (hB' _).1 (hB' _).2⟩
  · intro z hz i
    exact Fin.addCases (fun i => hBox _ (mul_ne_zero_iff.mp hz).1 i)
      (fun i => hBox' _ (mul_ne_zero_iff.mp hz).2 i) i
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hLft : dist (Lft x) (Lft y) ≤ dist x y :=
      (dist_pi_le_iff dist_nonneg).mpr (fun i => dist_le_pi_dist x y (i.castAdd e))
    have hRgt : dist (Rgt x) (Rgt y) ≤ dist x y :=
      (dist_pi_le_iff dist_nonneg).mpr (fun i => dist_le_pi_dist x y (Fin.natAdd d i))
    calc
      dist (bump x) (bump y) ≤ dist (B (Lft x)) (B (Lft y)) + dist (B' (Rgt x)) (B' (Rgt y)) := by
        simp only [Real.dist_eq]
        exact abs_unit_product_sub (hB _) (hB' _) (hB _) (hB' _)
      _ ≤ (L : ℝ)*dist x y + (L' : ℝ)*dist x y := add_le_add
        ((hLip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hLft L.coe_nonneg))
        ((hLip'.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hRgt L'.coe_nonneg))
      _ = _ := by push_cast; ring
  · have hLL : 2 + ((L+L' : ℝ≥0) : ℝ) ≤ (2+(L:ℝ))*(2+(L':ℝ)) := by
      push_cast
      nlinarith [L.coe_nonneg,L'.coe_nonneg,mul_nonneg L.coe_nonneg L'.coe_nonneg]
    have hlog := log_le_log (by positivity) hLL
    rw [log_mul (by positivity) (by positivity)] at hlog
    push_cast at hlog ⊢
    linarith
  · intro x
    have hprod (u : (Fin d → ℤ) × (Fin e → ℤ)) :
        chartTerm poly bump (x.val : ℝ) (splitSlots ℤ d e u) =
        chartTerm P B (x.val : ℝ) u.1 * chartTerm P' B' (x.val : ℝ) u.2 := by
      let z := splitSlots ℤ d e u
      let val (i : Fin (d+e)) :=
        aeval (Sum.elim (fun _ => (x.val : ℝ)) (fun j => (z (j.castLE i.2.le) : ℝ))) (poly i)
      have hl (i : Fin d) : z (i.castAdd e) = u.1 i := by simp [z, splitSlots]
      have hr (i : Fin e) : z (Fin.natAdd d i) = u.2 i := by simp [z, splitSlots]
      have hevl (i : Fin d) : val (i.castAdd e) =
          aeval (Sum.elim (fun _ => (x.val : ℝ)) (fun j => (u.1 (j.castLE i.2.le) : ℝ))) (P i) := by
        simp only [val, hPl]
        apply congrArg (fun input : Unit ⊕ Fin i → ℝ => aeval input (P i))
        funext j
        cases j with
        | inl _ => rfl
        | inr j => simp only [Sum.elim_inr, hSmallL, hl]
      have hevr (i : Fin e) : val (Fin.natAdd d i) =
          aeval (Sum.elim (fun _ => (x.val : ℝ)) (fun j => (u.2 (j.castLE i.2.le) : ℝ))) (P' i) := by
        simp only [val, hPr, aeval_subst_real, aeval_X]
        apply congrArg (fun input : Unit ⊕ Fin i → ℝ => aeval input (P' i))
        funext j
        cases j with
        | inl _ => rfl
        | inr j =>
          change (z ((Fin.natAdd d j).castLE (Fin.natAdd d i).2.le) : ℝ) = _
          rw [hSmallR, hr]
          rfl
      change B (fun i => (z (i.castAdd e) : ℝ) - val (i.castAdd e)) *
        B' (fun i => (z (Fin.natAdd d i) : ℝ) - val (Fin.natAdd d i)) = _
      simp only [chartTerm, hl, hr, hevl, hevr]
    change f x*g x = ∑' z, chartTerm poly bump (x.val : ℝ) z
    rw [← (splitSlots ℤ d e).tsum_eq]
    simp only [hprod]
    rw [hf, hg]
    exact tsum_mul_tsum_of_summable_norm (chartTerm_summable_norm P B hBox _)
      (chartTerm_summable_norm P' B' hBox' _)

end Erdos142A5

namespace Erdos142A5.Round7

open Erdos142A5 Erdos142A5.Round3 Real Set
open scoped BigOperators NNReal

/-- A bounded mask specified on a small number of cyclic linear phases. -/
def AffineMask {N : ℕ} [NeZero N] (b : ℝ) (J : ZMod N → ℝ) : Prop :=
  ∃ (d : ℕ) (L : ℝ≥0) (a : Fin d → ℝ) (F : (Fin d → ℝ) → ℝ),
    (d : ℝ) ≤ b ∧ (L : ℝ) ≤ exp b ∧ (∀ i, ∃ k : ℤ, a i * N = k) ∧
    (∀ z, F z ∈ Icc 0 1) ∧ LipschitzWith L F ∧
    (∀ (y : Fin d → ℝ) (k : Fin d → ℤ), F (fun i => y i + (k i : ℝ)) = F y) ∧
    ∀ x, J x = exp b * F (fun i => a i * (x.val : ℝ))

private theorem four_le_exp_two : (4 : ℝ) ≤ exp 2 := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  calc
    (4 : ℝ) = 2^2 := by norm_num
    _ ≤ exp (1:ℝ)^2 := pow_le_pow_left₀ (by norm_num) h2 2
    _ = exp 2 := by rw [← exp_nat_mul]; norm_num

private theorem affineMask_charts {N : ℕ} [NeZero N] {b : ℝ}
    (hb : 2 ≤ b) (J : ZMod N → ℝ) (hMask : AffineMask b J) :
    ∃ (d : ℕ) (W : ZMod N → (Fin d → Fin 4) → ZMod N → ℝ),
      (4 : ℝ)^d ≤ exp (2*b) ∧ (∀ h j, Chart 1 N (2*b+3) (W h j)) ∧
      ∀ h x, J (x+h) = exp b * ∑ j, W h j x := by
  classical
  obtain ⟨d, L, a, F, hd, hL, hInt, hF, hLip, hPeriodic, hJ⟩ := hMask
  choose k hk using hInt
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have h8 : (8 : ℝ) ≤ exp 3 := by
    rw [show (3 : ℝ) = 1+2 by norm_num, exp_add]
    nlinarith [mul_le_mul h2 four_le_exp_two (show (0 : ℝ) ≤ 4 by norm_num) (exp_nonneg 1)]
  have hExpBound : 2 + ((4*d+L : ℝ≥0) : ℝ) ≤ exp (b+3) := by
    push_cast
    rw [exp_add]
    have hb1 := add_one_le_exp b
    have ht := mul_le_mul_of_nonneg_left h8 (exp_nonneg b)
    linarith
  have hChart : (d : ℝ) + log (2 + ((4*d+L : ℝ≥0) : ℝ)) ≤ 2*b+3 := by
    have hh := log_le_log (by positivity : 0 < 2 + ((4*d+L : ℝ≥0) : ℝ)) hExpBound
    rw [log_exp] at hh
    linarith
  have hCount : (4 : ℝ)^d ≤ exp (2*b) := by
    calc
      _ ≤ exp (2:ℝ)^d := pow_le_pow_left₀ (by norm_num) four_le_exp_two d
      _ = exp (2*(d : ℝ)) := by rw [← exp_nat_mul]; congr 1; ring
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have hShift (x h : ZMod N) :
      F (fun i => a i * ((x+h).val : ℝ)) =
        F (fun i => a i * (x.val : ℝ) + a i * (h.val : ℝ)) := by
    by_cases hlt : x.val + h.val < N
    · simp only [ZMod.val_add_of_lt hlt, Nat.cast_add, mul_add]
    have hval : ((x+h).val : ℤ) = (x.val : ℤ) + h.val - N := by
      have hh := ZMod.val_add_val_of_le (le_of_not_gt hlt)
      omega
    have hvalR := congrArg (fun z : ℤ => (z : ℝ)) hval
    push_cast at hvalR
    have harg : (fun i => a i * ((x+h).val : ℝ)) =
        (fun i => (a i * (x.val : ℝ) + a i * (h.val : ℝ)) + ((-k i : ℤ) : ℝ)) := by
      funext i
      rw [hvalR, mul_sub, mul_add, hk, Int.cast_neg, sub_eq_add_neg]
    rw [harg, hPeriodic]
  have hFor (h : ZMod N) : ∃ W : (Fin d → Fin 4) → ZMod N → ℝ,
      (∀ j, Chart 1 N (2*b+3) (W j)) ∧ ∀ x, J (x+h) = exp b * ∑ j, W j x := by
    obtain ⟨W, hW, hVal⟩ := affine_torus_chart_partition (N := N) le_rfl F L a
      (fun i => a i * (h.val : ℝ)) hF hLip hPeriodic
    refine ⟨W, fun j => (hW j).mono hChart, fun x => ?_⟩
    rw [hJ, hShift, hVal]
  choose W hW hVal using hFor
  exact ⟨d, W, hCount, hW, hVal⟩

private theorem affineMask_mul_chart_score {N s : ℕ} [NeZero N] {b R q : ℝ}
    (hs : 1 ≤ s) (hb : 2 ≤ b) (r J v : ZMod N → ℝ) (hMask : AffineMask b J) (h : ZMod N)
    (hv : Chart s N q v) (hR : (2*b+3)+q ≤ R)
    (hUpper : ∀ W, Chart s N R W → (𝔼 x, r x*W x) ≤ exp (-R)) :
    (𝔼 x, r x*J (x+h)*v x) ≤ exp (3*b-R) := by
  classical
  obtain ⟨d, W, hCount, hW, hVal⟩ := affineMask_charts hb J hMask
  have hP (j : Fin d → Fin 4) : Chart s N R (fun x => W h j x * v x) :=
    ((hW h j).mul_degree_one hs hv).mono hR
  have hEq : (𝔼 x, r x*J (x+h)*v x) = exp b * ∑ j, (𝔼 x, r x*(W h j x * v x)) := by
    rw [← Finset.expect_sum_comm, Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro x _
    rw [hVal, Finset.mul_sum]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hEq]
  calc
    _ ≤ exp b * ∑ _j : Fin d → Fin 4, exp (-R) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hUpper _ (hP j)) (exp_nonneg _)
    _ = exp b * ((4 : ℝ)^d * exp (-R)) := by simp [Fintype.card_pi]
    _ ≤ exp b * (exp (2*b) * exp (-R)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCount (exp_nonneg _)) (exp_nonneg _)
    _ = _ := by rw [← exp_add, ← exp_add]; congr 1; ring

/-- The affine-mask branch of degree-one comparison already works at the
quadratic budget, without any restriction on the size of the cyclic group. -/
theorem translated_degree_one_affine_mask {N : ℕ} [NeZero N] {b e : ℝ}
    (hb : 2 ≤ b) (he : 0 ≤ e) (f g J : ZMod N → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hMask : AffineMask b J)
    (hUpper : ∀ v, Chart 1 N ((b+2)^2) v →
      (𝔼 x, (f x-g x)*v x) ≤ exp (-((b+2)^2))) :
    ∀ h v, Chart 0 N b v →
      (𝔼 x, (f x-(1+e)*g x)*J (x+h)*v (h+x)) ≤ exp (-b) := by
  intro h v hv
  obtain ⟨c, hc, hvconst⟩ := hv.degreeZero
  let r (x : ZMod N) := f x-g x
  have hBudget : (2*b+3)+2 ≤ (b+2)^2 := by nlinarith [sq_nonneg b]
  have hOnes : Chart 1 N 2 (fun _ => 1) :=
    constant_chart le_rfl ⟨zero_le_one, le_rfl⟩ _ fun _ => rfl
  have hOne : (𝔼 x, r x * J (x+h)) ≤ exp (-b) := by
    have hh := affineMask_mul_chart_score le_rfl hb r J (fun _ => 1) hMask h hOnes hBudget hUpper
    simp only [mul_one] at hh
    exact hh.trans (exp_le_exp.mpr (by nlinarith [sq_nonneg b]))
  have hJ (x : ZMod N) : 0 ≤ J x := by
    obtain ⟨d,L,a,F,_,_,_,hF,_,_,hEq⟩ := hMask
    rw [hEq]
    exact mul_nonneg (exp_nonneg _) (hF _).1
  calc
    _ ≤ 𝔼 x, r x * J (x+h) * c := by
      refine Finset.expect_le_expect fun x _ => ?_
      rw [hvconst]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hJ _)) hc.1
      dsimp [r]
      nlinarith [mul_nonneg he (hg x)]
    _ = (𝔼 x, r x * J (x+h)) * c := (Finset.expect_mul ..).symm
    _ ≤ exp (-b) * c := mul_le_mul_of_nonneg_right hOne hc.1
    _ ≤ _ := mul_le_of_le_one_right (exp_nonneg _) hc.2

/-- The normalized mask is a positive sum of degree-one charts. -/
def FirstDegreeMask {N : ℕ} [NeZero N] (b : ℝ) (J : ZMod N → ℝ) : Prop :=
  ∃ (m : ℕ) (W : Fin m → ZMod N → ℝ), (m : ℝ) ≤ exp (2*b) ∧
    (∀ j, Chart 1 N (2*b+3) (W j)) ∧ ∀ x, J x = exp b * ∑ j, W j x

theorem firstDegreeMask_of_affine {N : ℕ} [NeZero N] {b : ℝ} (hb : 2 ≤ b)
    {J : ZMod N → ℝ} (hMask : AffineMask b J) : FirstDegreeMask b J := by
  classical
  obtain ⟨d, W, hCount, hW, hVal⟩ := affineMask_charts hb J hMask
  let e := (Fintype.equivFin (Fin d → Fin 4)).symm
  refine ⟨Fintype.card (Fin d → Fin 4), fun j => W 0 (e j), ?_, fun j => hW 0 (e j), ?_⟩
  · simpa [Fintype.card_pi] using hCount
  · intro x
    rw [Fintype.sum_equiv e _ (fun j => W 0 j x) (fun _ => rfl)]
    simpa only [add_zero] using hVal 0 x

theorem firstDegreeMask_of_chart {N : ℕ} [NeZero N] {b : ℝ} {V : ZMod N → ℝ}
    (hb : 2 ≤ b) (hv : Chart 1 N (2*b+3) V) :
    FirstDegreeMask b (fun x => exp b * V x) := by
  refine ⟨1, fun _ => V, ?_, fun _ => hv, ?_⟩
  · simpa only [Nat.cast_one] using one_le_exp (by linarith : 0 ≤ 2*b)
  · intro x
    simp

private theorem translated_chart_score {N s : ℕ} [NeZero N] {b e R q η : ℝ}
    (hs : 1 ≤ s) (he : 0 ≤ e) (hη : 0 < η) (hη' : η ≤ 1)
    (f g v : ZMod N → ℝ) (hf : ∀ x, f x ≤ exp b) (hg : ∀ x, 0 ≤ g x)
    (hv : Chart s N q v) (hCost : q+2+log (2/η) ≤ R)
    (hUpper : ∀ w, Chart s N R w → (𝔼 x, (f x-g x)*w x) ≤ exp (-R))
    (h : ZMod N) :
    (𝔼 x, (f x-(1+e)*g x)*v (h+x)) ≤ 2*exp (-R) + exp b*(4*η+4/(N:ℝ)) := by
  obtain ⟨u, hu, hvu, hL, hT⟩ := hv.carry_charts (by omega : 0<s) h hη hη'
  obtain ⟨hRange, hMean⟩ := carry_bound N u hu h η hη
  let a (x : ZMod N) := f x-(1+e)*g x
  let err (x : ZMod N) := u (x+h).val - carryLeft u h η x - carryRight u h η x
  have hSigned (w : ZMod N → ℝ) (hw : Chart s N (q+2+log (2/η)) w) :
      (𝔼 x, a x*w x) ≤ exp (-R) := by
    refine (Finset.expect_le_expect fun x _ => mul_le_mul_of_nonneg_right ?_ (hw.mem_Icc x).1).trans
      (hUpper _ (hw.mono hCost))
    dsimp [a]
    nlinarith [mul_nonneg he (hg x)]
  have hErr : (𝔼 x, a x*err x) ≤ exp b*(4*η+4/(N:ℝ)) := by
    calc
      _ ≤ 𝔼 x, exp b * err x := by
        refine Finset.expect_le_expect fun x _ => mul_le_mul_of_nonneg_right ?_ (hRange x).1
        exact (sub_le_self _ (mul_nonneg (by linarith) (hg x))).trans (hf x)
      _ = exp b * (𝔼 x, err x) := (Finset.mul_expect ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hMean (exp_nonneg _)
  calc
    _ = (𝔼 x, a x*carryLeft u h η x) + (𝔼 x, a x*carryRight u h η x) + (𝔼 x, a x*err x) := by
      rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
      exact Finset.expect_congr rfl fun x _ => by rw [hvu, add_comm h x]; dsimp [err, a]; ring
    _ ≤ (exp (-R) + exp (-R)) + exp b*(4*η+4/(N:ℝ)) :=
      add_le_add (add_le_add (hSigned _ hL) (hSigned _ hT)) hErr
    _ = _ := by rw [two_mul]

/-- Positive low-degree mask decomposition suffices for the parent's comparison
at every shift, at a fixed cubic upper budget. -/
theorem translated_comparison_first_degree_mask {N s : ℕ} [NeZero N] {b e : ℝ}
    (hs : 1 ≤ s) (hb : 2 ≤ b) (he : 0 ≤ e) (hN : exp ((b+2)^3) ≤ (N:ℝ))
    (f g J : ZMod N → ℝ) (hf : ∀ x, f x ≤ exp b) (hg : ∀ x, 0 ≤ g x)
    (hMask : FirstDegreeMask b J)
    (hUpper : ∀ v, Chart s N ((b+2)^3) v →
      (𝔼 x, (f x-g x)*v x) ≤ exp (-((b+2)^3))) :
    ∀ h v, Chart (s-1) N b v →
      (𝔼 x, (f x-(1+e)*g x)*J (x+h)*v (h+x)) ≤ exp (-b) := by
  classical
  obtain ⟨m, W, hm, hW, hJ⟩ := hMask
  intro h v hv
  let R := (b+2)^3
  let η := exp (-(6*b+4))
  let q := 3*b+3
  have hη : 0 < η := exp_pos _
  have hη' : η ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hR : 9*b+10 ≤ R := by
    have hb4 : 4 ≤ b+2 := by linarith
    have h := mul_le_mul_of_nonneg_left hb4 (sq_nonneg (b+2))
    dsimp [R]
    rw [pow_succ]
    nlinarith only [h, hb, sq_nonneg b]
  have hlog : log (2/η) ≤ 6*b+5 := by
    rw [log_div (by norm_num) hη.ne', show log η = -(6*b+4) from log_exp _]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hBudget : q+2+log (2/η) ≤ R := by dsimp [q]; linarith
  have hInv : 1/(N : ℝ) ≤ η := by
    rw [one_div, show η = exp (-(6*b+4)) from rfl, exp_neg]
    exact inv_anti₀ (exp_pos _) ((exp_le_exp.mpr (show 6*b+4 ≤ R by linarith)).trans hN)
  have hMeanBound : 4*η+4/(N:ℝ) ≤ 8*η := by
    rw [show (4:ℝ)/N = 4*(1/N) by ring]
    linarith
  let a (x : ZMod N) := f x-(1+e)*g x
  let score (j : Fin m) := 𝔼 x, a x*(W j (h+x)*v (h+x))
  have hScore (j : Fin m) : score j ≤ 2*exp (-R) + exp b*(8*η) := by
    have hProd : Chart s N q (fun x => W j x*v x) :=
      ((hW j).mul_degree_one hs (hv.degree_le (Nat.sub_le ..))).mono (by dsimp [q]; linarith)
    exact (translated_chart_score hs he hη hη' f g _ hf hg hProd hBudget hUpper h).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hMeanBound (exp_nonneg _)))
  have hSum : (𝔼 x, a x*J (x+h)*v (h+x)) = exp b * ∑ j, score j := by
    unfold score
    rw [← Finset.expect_sum_comm, Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [hJ, add_comm x h]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hExpNeg2 : exp (-2) ≤ (1:ℝ)/4 := by
    rw [exp_neg, one_div]
    exact inv_anti₀ (by norm_num) four_le_exp_two
  have hExpNeg4 : exp (-4) ≤ (1:ℝ)/16 := by
    rw [show (-4 : ℝ) = -2 + -2 by norm_num, exp_add, ← pow_two]
    have h := pow_le_pow_left₀ (exp_nonneg _) hExpNeg2 2
    norm_num at h ⊢
    exact h
  have hErrDecay : exp (-(2*b+4))*8 ≤ exp (-b)/2 := by
    calc
      _ ≤ exp (-b + -4)*8 := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by norm_num)
      _ ≤ exp (-b)*((1:ℝ)/16)*8 := by
        rw [exp_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExpNeg4 (exp_nonneg _)) (by norm_num)
      _ = _ := by ring
  have hPatchDecay : 2 * exp (3*b-R) ≤ exp (-b)/2 := by
    have h : exp (3*b-R) ≤ exp (-b)*(1/4) := by
      calc
        _ ≤ exp (-b + -2) := exp_le_exp.mpr (by linarith)
        _ ≤ _ := by rw [exp_add]; exact mul_le_mul_of_nonneg_left hExpNeg2 (exp_nonneg _)
    linarith
  change (𝔼 x, a x*J (x+h)*v (h+x)) ≤ _
  rw [hSum]
  calc
    _ ≤ exp b * ∑ _ : Fin m, (2*exp (-R)+exp b*(8*η)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hScore j) (exp_nonneg _)
    _ = exp b * ((m : ℝ)*(2*exp (-R)+exp b*(8*η))) := by simp [mul_add]
    _ ≤ exp b * (exp (2*b)*(2*exp (-R)+exp b*(8*η))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (by positivity)) (exp_nonneg _)
    _ = 2 * exp (3*b-R) + exp (-(2*b+4))*8 := by
      have hA : exp b * exp (2*b)*exp (-R) = exp (3*b-R) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      have hB : exp b * exp (2*b)*exp b*η = exp (-(2*b+4)) := by
        dsimp [η]
        rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
      rw [← hA, ← hB]
      ring
    _ ≤ exp (-b) := by linarith [hPatchDecay, hErrDecay]

/-- The part of the comparison proved at polynomial budget. -/
def BaseCase {N : ℕ} [NeZero N] (s : ℕ) (b : ℝ) (f J : ZMod N → ℝ) (g : ℝ) : Prop :=
  (s = 1 ∧ -(exp (-(5*b/2))/4) ≤ (𝔼 x, (f x-g))) ∨ FirstDegreeMask b J

end Erdos142A5.Round7


namespace Erdos142A5.Round7

open Erdos142A5 Erdos142A5.Round3 Real Set
open scoped BigOperators

abbrev Target := OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R1_H3_R1.H3

open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R1_H3_R1_H3_R1

theorem remaining_of_parent (target : Target) : H2 := by
  intro inverse s hs e he
  obtain ⟨C, hC, compare⟩ := target inverse s hs e he
  exact ⟨C, hC, fun N _ b hb ho hN f J g hf hJ hg hu _ =>
    compare N b hb ho hN f J g hf hJ hg hu⟩

theorem replacement_first : H1 := by
  intro N _ s b e hs hb he hN f J g hg hf hJ hCase hUpper
  rcases hCase with ⟨rfl, hMean⟩ | hMask
  · have hBudget := pow_le_pow_right₀ (by linarith : 1 ≤ b+2) (by decide : 2 ≤ 3)
    exact translated_degree_one_quadratic_near_mean hb he f (fun _ => g) J (fun _ => hg) hJ hMean
      (fun v hv => (hUpper v (hv.mono hBudget)).trans (exp_le_exp.mpr (neg_le_neg hBudget)))
  · exact ⟨∅, by simp; positivity, fun h _ v hv =>
      translated_comparison_first_degree_mask hs hb he hN f (fun _ => g) J hf (fun _ => hg) hMask hUpper h v hv⟩

theorem replacement_iff : Target ↔ H2 :=
  ⟨remaining_of_parent, OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R1_H3_R1_H3_R1.main replacement_first⟩

end Erdos142A5.Round7

namespace Erdos142A5.Round3

open Real Set Filter
open scoped BigOperators ZMod

/-- A subgroup mask of index `m` has `m` correlation frequencies of modulus
`1/m²`, even when the ambient cyclic group is much larger than `m`. -/
theorem subgroup_correlation_large_spectrum (m n : ℕ) [NeZero (m*n)] (hm : 0 < m) (hn : 0 < n) :
    ∃ H D : Finset (ZMod (m*n)), D.card = m ∧
      ∀ k ∈ D, ‖cyclicFourier (fun x =>
        (((𝔼 h, indicatorMask H h * indicatorMask H (h+x)) : ℝ) : ℂ)) k‖ = (1/(m:ℝ))^2 := by
  classical
  let left (i : Fin n) : ZMod (m*n) := (m * i.val : ℕ)
  let right (j : Fin m) : ZMod (m*n) := (n * j.val : ℕ)
  let H := Finset.univ.image left
  let D := Finset.univ.image right
  have hL (i : Fin n) : (left i).val = m*i.val :=
    ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left i.isLt hm)
  have hR (j : Fin m) : (right j).val = n*j.val :=
    ZMod.val_natCast_of_lt (mul_comm n m ▸ Nat.mul_lt_mul_of_pos_left j.isLt hn)
  have hinjL : Function.Injective left := by
    intro i j h
    apply Fin.ext
    apply Nat.eq_of_mul_eq_mul_left hm
    simpa only [hL] using congrArg ZMod.val h
  have hinjR : Function.Injective right := by
    intro i j h
    apply Fin.ext
    apply Nat.eq_of_mul_eq_mul_left hn
    simpa only [hR] using congrArg ZMod.val h
  have hH : H.card = n := by simp [H, Finset.card_image_of_injective _ hinjL]
  have hD : D.card = m := by simp [D, Finset.card_image_of_injective _ hinjR]
  refine ⟨H, D, hD, ?_⟩
  intro t ht
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
  have hZero (x : ZMod (m*n)) (hx : x ∈ H) : x * right j = 0 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have he : left i * right j = ((m*n : ℕ) : ZMod (m*n)) * (i.val * j.val : ℕ) := by
      dsimp [left, right]
      push_cast
      ring
    rw [he, ZMod.natCast_self, zero_mul]
  let S (x : ZMod (m*n)) : ℂ := indicatorMask H x
  have hCharAt (t : ZMod (m*n)) (hvanish : ∀ x ∈ H, x*t = 0) :
      cyclicFourier S t = ((1/(m:ℝ) : ℝ) : ℂ) := by
    have hMean : (𝔼 x, indicatorMask H x) = 1/(m:ℝ) := by
      unfold indicatorMask
      rw [expect_finsetMask_mul_const, mul_one, hH, Nat.cast_mul]
      field_simp
    calc
      _ = 𝔼 x, S x := by
        unfold cyclicFourier
        apply Finset.expect_congr rfl
        intro x _
        by_cases h : x ∈ H
        · simp [hvanish x h, AddChar.map_zero_eq_one]
        · simp [S, indicatorMask, h]
      _ = _ := by rw [show (𝔼 x, S x) = ((𝔼 x, indicatorMask H x : ℝ) : ℂ) by
                    simp only [S, Complex.ofReal_expect], hMean]
  have hPlus := hCharAt (right j) hZero
  have hMinus := hCharAt (-right j) (fun x hx => by rw [mul_neg, hZero x hx, neg_zero])
  change ‖cyclicFourier (fun x => (((𝔼 h, indicatorMask H h * indicatorMask H (h+x)) : ℝ) : ℂ))
      (right j)‖ = _
  simp only [Complex.ofReal_expect, Complex.ofReal_mul]
  change ‖cyclicFourier (fun x => 𝔼 h, S h * S (h+x)) (right j)‖ = _
  simp only [cyclicFourier_corr, hPlus, hMinus, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1/(m:ℝ)), pow_two]

/-- The cutoff used by Fourier truncation in Round 6 can leave more than
`(b+2)^C` frequencies at every proposed polynomial exponent. -/
theorem no_polynomial_cardinality_for_fourier_cutoff (C : ℕ) (hC : 2 ≤ C) :
    ∃ (N : ℕ) (_ : NeZero N) (b : ℝ) (H : Finset (ZMod N)),
      2 ≤ b ∧ Odd N ∧ exp ((b+2)^C) ≤ (N:ℝ) ∧
      ∀ D : Finset (ZMod N), (D.card : ℝ) ≤ (b+2)^C → ∃ k ∉ D,
        exp (-(10*b)) < ‖cyclicFourier (fun x =>
          (((𝔼 h, indicatorMask H h * indicatorMask H (h+x)) : ℝ) : ℂ)) k‖ := by
  classical
  have he := (tendsto_exp_div_pow_atTop C).eventually_gt_atTop (3 : ℝ)
  obtain ⟨y, hy, hBig⟩ := ((eventually_ge_atTop (4 : ℝ)).and he).exists
  let b := y-2
  let R := y^C
  let m := 2*⌈R⌉₊+1
  let n := 2*⌈exp R⌉₊+1
  have hb : 2 ≤ b := by dsimp [b]; linarith
  have hReq : (b+2)^C = R := by congr 1; dsimp [b]; ring
  have hm : 0 < m := by dsimp [m]; omega
  have hn : 0 < n := by dsimp [n]; omega
  have hR : 3 ≤ R := by
    have h := pow_le_pow_right₀ (by linarith : 1 ≤ y) hC
    dsimp [R]
    nlinarith [sq_nonneg (y-4)]
  have hRm : R < (m : ℝ) := by
    dsimp [m]
    push_cast
    linarith [Nat.le_ceil R]
  have hRm' : (m : ℝ) ≤ 3*R := by
    dsimp [m]
    push_cast
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ R)]
  have hmExp : (m : ℝ) < exp (5*b) := by
    apply hRm'.trans_lt
    refine ((lt_div_iff₀ (by positivity : 0 < y^C)).mp hBig).trans_le ?_
    exact exp_le_exp.mpr (by dsimp [b]; linarith)
  have hNo : Odd (m*n) := by
    have hm' : Odd m := ⟨⌈R⌉₊, rfl⟩
    have hn' : Odd n := ⟨⌈exp R⌉₊, rfl⟩
    exact hm'.mul hn'
  have hNm : exp R ≤ (m*n : ℕ) := by
    have hh : exp R ≤ (n : ℝ) := by
      dsimp [n]
      push_cast
      linarith [Nat.le_ceil (exp R), exp_nonneg R]
    exact hh.trans (by exact_mod_cast Nat.le_mul_of_pos_left n hm)
  let _ : NeZero (m*n) := ⟨Nat.mul_ne_zero hm.ne' hn.ne'⟩
  obtain ⟨H, K, hK, hFourier⟩ := subgroup_correlation_large_spectrum m n hm hn
  refine ⟨m*n, inferInstance, b, H, hb, hNo, hReq ▸ hNm, ?_⟩
  intro D hD
  have hDlt : (D.card : ℝ) < (K.card : ℝ) := by
    rw [hK]
    exact (hReq ▸ hD).trans_lt hRm
  have hNot : ¬ K ⊆ D := by
    intro hSub
    have hCard : (K.card : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast Finset.card_le_card hSub
    exact (not_le_of_gt hDlt) hCard
  obtain ⟨k, hk, hk'⟩ := Finset.not_subset.mp hNot
  refine ⟨k, hk', ?_⟩
  rw [hFourier k hk, show exp (-(10*b)) = (exp (-(5*b)))^2 by
    rw [pow_two, ← exp_add]; congr 1; ring]
  apply (pow_lt_pow_iff_left₀ (exp_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mpr
  rw [exp_neg, one_div]
  exact inv_strictAnti₀ (show (0:ℝ) < m by exact_mod_cast hm) hmExp

end Erdos142A5.Round3


/-- Certificate for the first hypothesis of the proposed replacement. -/
theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R1_H3_R1_H3_R1.H1 :=
  Erdos142A5.Round7.replacement_first
