import OMAReductions.R_mo_490214_R1
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

-- Reduction mo-490214.R1.H1.R2 of step mo-490214.R1.H1
-- Credit: @bravehon8690
-- Analytic route. See the four notes on mo-490214, starting with 2481002.
namespace OMA.R_mo_490214_R1_H1_R2

noncomputable section
open Polynomial OMA.S_mo_490214

/-- Bounded part, amenable to reduction modulo 1000000007. -/
def H1 : Prop := ∀ M N : ℕ, 4 ≤ M → M < N → Even M → Even N → M ≤ 2048 →
    (N ≤ 3*M ∨ (M ≤ 400 ∧ (N ≤ 1000 ∨ N ≤ 4*M))) →
    ∀ x : ℂ, aeval x (Polynomial.bernoulli M - C (_root_.bernoulli M)) = 0 →
    aeval x (Polynomial.bernoulli N - C (_root_.bernoulli N)) = 0 → x = 0 ∨ x = 1

/-- First-pole localization and comparison of integer translates near a double zero. -/
def H2 : Prop := ∀ M N : ℕ, 4 ≤ M → M < N → Even M → Even N → 1000 ≤ N →
    ∀ x : ℂ, aeval x (Polynomial.bernoulli M - C (_root_.bernoulli M)) = 0 →
    aeval x (Polynomial.bernoulli N - C (_root_.bernoulli N)) = 0 → x ≠ 0 → x ≠ 1 →
    let w := 2 * (Real.pi : ℂ) * Complex.I * (x - 1/2)
    (36/100 : ℝ) * N < ‖w‖ ∧ (‖w‖ ≤ (65/100 : ℝ) * N → |w.re| ≤ (9/10 : ℝ) * ‖w‖)

/-- Outer radius bounds on individual zeros. -/
def H3 : Prop := ∀ M : ℕ, 4 ≤ M → Even M → ∀ x : ℂ,
    aeval x (Polynomial.bernoulli M - C (_root_.bernoulli M)) = 0 →
    let w := 2 * (Real.pi : ℂ) * Complex.I * (x - 1/2)
    ‖w‖ < (144/100 : ℝ) * M ∧ (400 ≤ M → ‖w‖ < (108/100 : ℝ) * M) ∧
    (2048 ≤ M → ‖w‖ < (M : ℝ) - 6/5 * Real.sqrt M)

/-- One step of strict decay after subtracting the first pole pair.
The angular restriction covers the smaller of the two normalized radii. -/
def H4 : Prop := ∀ L : ℕ, 2048 ≤ L → Even L → ∀ x : ℂ,
    let w := 2 * (Real.pi : ℂ) * Complex.I * (x - 1/2)
    let E := fun k : ℕ => 2 * (Complex.cosh w + 1) -
      ((2 * (Real.pi : ℂ) * Complex.I)^k / (k.factorial : ℂ)) *
        aeval x (Polynomial.bernoulli k - C (_root_.bernoulli k))
    (36/100 : ℝ) * (L+2 : ℕ) < ‖w‖ →
    ‖w‖ < (L : ℝ) - 6/5 * Real.sqrt L →
    (‖w‖ ≤ (65/100 : ℝ) * (L+2 : ℕ) → |w.re| ≤ (9/10 : ℝ) * ‖w‖) →
    ‖E (L+2)‖ < ‖E L‖

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/901ef54cadf727cd8acc98c3ff6a4290363442ca/reductions/mo-490214.R1.H1.R1.lean#L47-L205 (via LTS Wiki)
-- Endpoint and change-of-variable lemmas below adapted to the complex field.
section

private theorem standard_monic : (X^2*(X-1)^2 : ℚ[X]).Monic := by
  have h : (X-1 : ℚ[X]).Monic := by simpa using (monic_X_sub_C (1:ℚ))
  exact (monic_X.pow _).mul (h.pow _)

private theorem coeff0_rationalP (n : ℕ) : (Polynomial.bernoulli n - C (_root_.bernoulli n)).coeff 0 = 0 := by
  simp [Polynomial.coeff_bernoulli]

private theorem coeff1_rationalP_even (n : ℕ) (hn : 4≤n) (he : Even n) :
    (Polynomial.bernoulli n - C (_root_.bernoulli n)).coeff 1 = 0 := by
  rcases he with ⟨k,hk⟩
  have hodd : Odd (n-1) := ⟨k-1, by omega⟩
  have hb := _root_.bernoulli_eq_zero_of_odd hodd (by omega : 1<n-1)
  simp [Polynomial.coeff_bernoulli, show 1≤n by omega, hb]

private theorem coeff2_rationalP_even_ne (n : ℕ) (hn : 4≤n) (he : Even n) :
    (Polynomial.bernoulli n - C (_root_.bernoulli n)).coeff 2 ≠ 0 := by
  rcases he with ⟨k,hk⟩
  have hForm : n-2 = 2*(k-1) := by omega
  have hb : _root_.bernoulli (n-2) ≠ 0 := by
    rw [hForm]
    exact OMA.R_mo_490214_R1.bernoulli_two_mul_ne_zero (by omega)
  have hc : (n.choose 2 : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : 2≤n)).ne'
  simpa [Polynomial.coeff_bernoulli, show 2≤n by omega] using mul_ne_zero hb hc

private theorem rationalP_even_ne_zero (n : ℕ) (hn : 4≤n) (he : Even n) : (Polynomial.bernoulli n - C (_root_.bernoulli n)) ≠ 0 := by
  intro h
  exact coeff2_rationalP_even_ne n hn he (by simp [h])

private theorem rootMultiplicity_rationalP_zero (n : ℕ) (hn : 4≤n) (he : Even n) :
    (Polynomial.bernoulli n - C (_root_.bernoulli n)).rootMultiplicity 0 = 2 := by
  have hp := rationalP_even_ne_zero n hn he
  have hd2 : X^2 ∣ (Polynomial.bernoulli n - C (_root_.bernoulli n)) := by
    rw [X_pow_dvd_iff]
    intro i hi
    interval_cases i
    · exact coeff0_rationalP n
    · exact coeff1_rationalP_even n hn he
  have lower : 2 ≤ (Polynomial.bernoulli n - C (_root_.bernoulli n)).rootMultiplicity 0 :=
    (le_rootMultiplicity_iff hp).2 (by simpa using hd2)
  have upper : ¬ 3 ≤ (Polynomial.bernoulli n - C (_root_.bernoulli n)).rootMultiplicity 0 := by
    intro h
    have hd3 : X^3 ∣ (Polynomial.bernoulli n - C (_root_.bernoulli n)) := by
      simpa using (le_rootMultiplicity_iff hp).1 h
    exact coeff2_rationalP_even_ne n hn he ((X_pow_dvd_iff.mp hd3) 2 (by decide))
  omega

private theorem rationalP_even_reflect (n : ℕ) (he : Even n) :
    (Polynomial.bernoulli n - C (_root_.bernoulli n)).comp (1-X) = (Polynomial.bernoulli n - C (_root_.bernoulli n)) := by
  have hsgn : (-1 : ℚ[X])^n = 1 := he.neg_one_pow
  simp [sub_comp, Polynomial.bernoulli_comp_one_sub_X, hsgn]

private theorem rootMultiplicity_rationalP_one (n : ℕ) (hn : 4≤n) (he : Even n) :
    (Polynomial.bernoulli n - C (_root_.bernoulli n)).rootMultiplicity 1 = 2 := by
  have hArg : C (-1 : ℚ) * (X : ℚ[X]) + C 1 = 1-X := by
    norm_num
    ring
  have h := rootMultiplicity_comp_C_mul_X_add_C (Polynomial.bernoulli n - C (_root_.bernoulli n))
    (-1 : ℚ) 1 0 (by exact isUnit_one.neg)
  rw [hArg, rationalP_even_reflect n he] at h
  simpa using h.symm.trans (rootMultiplicity_rationalP_zero n hn he)

private theorem standardFactor_dvd_rationalP (n : ℕ) (hn : 4≤n) (he : Even n) :
    (X^2 * (X-1)^2 : ℚ[X]) ∣ (Polynomial.bernoulli n - C (_root_.bernoulli n)) := by
  have hp := rationalP_even_ne_zero n hn he
  have h0 := (le_rootMultiplicity_iff hp).1 (by rw [rootMultiplicity_rationalP_zero n hn he])
  have h1 := (le_rootMultiplicity_iff hp).1 (by rw [rootMultiplicity_rationalP_one n hn he])
  have hc : IsCoprime (X : ℚ[X]) (X-1) := ⟨1,-1, by ring⟩
  exact (hc.pow (m:=2) (n:=2)).mul_dvd (by simpa using h0) (by simpa using h1)

private theorem factor_rationalP_even (n : ℕ) (hn : 4≤n) (he : Even n) :
    (Polynomial.bernoulli n - C (_root_.bernoulli n)) = (X^2 * (X-1)^2 : ℚ[X]) * ((Polynomial.bernoulli n - C (_root_.bernoulli n)) /ₘ (X^2 * (X-1)^2 : ℚ[X])) := by
  have h0 : (Polynomial.bernoulli n - C (_root_.bernoulli n)) %ₘ (X^2 * (X-1)^2 : ℚ[X]) = 0 :=
    (modByMonic_eq_zero_iff_dvd standard_monic).2 (standardFactor_dvd_rationalP n hn he)
  have hT := modByMonic_add_div (Polynomial.bernoulli n - C (_root_.bernoulli n)) (X^2 * (X-1)^2 : ℚ[X])
  rw [h0,zero_add] at hT
  exact hT.symm

/-- Removal of the full forced endpoint factor leaves no rational endpoint root. -/
private theorem rationalRest_endpoint_nonzero {n : ℕ} (hn : 4≤n) (he : Even n)
    (a : ℚ) (ha : a=0 ∨ a=1) : ((Polynomial.bernoulli n - C (_root_.bernoulli n)) /ₘ (X^2 * (X-1)^2 : ℚ[X])).eval a ≠ 0 := by
  let p := (Polynomial.bernoulli n - C (_root_.bernoulli n))
  let q := ((Polynomial.bernoulli n - C (_root_.bernoulli n)) /ₘ (X^2 * (X-1)^2 : ℚ[X]))
  have hfac : p=(X^2 * (X-1)^2 : ℚ[X])*q := factor_rationalP_even n hn he
  have hp : p≠0 := rationalP_even_ne_zero n hn he
  have hp' : (X^2 * (X-1)^2 : ℚ[X])*q≠0 := hfac ▸ hp
  have hq : q≠0 := right_ne_zero_of_mul hp'
  have hroot : p.rootMultiplicity a = 2 := by
    rcases ha with rfl|rfl
    · exact rootMultiplicity_rationalP_zero n hn he
    · exact rootMultiplicity_rationalP_one n hn he
  have hs : 2 ≤ (X^2 * (X-1)^2 : ℚ[X]).rootMultiplicity a := by
    apply (le_rootMultiplicity_iff standard_monic.ne_zero).2
    rcases ha with rfl|rfl
    · simpa [] using (dvd_mul_right ((X : ℚ[X])^2) ((X-1)^2))
    · simpa [] using (dvd_mul_left ((X : ℚ[X])-1)^2 ((X : ℚ[X])^2))
  rw [hfac,rootMultiplicity_mul hp'] at hroot
  have hqmult : q.rootMultiplicity a=0 := by omega
  intro hbad
  have hpos : 0 < q.rootMultiplicity a := (rootMultiplicity_pos hq).2 hbad
  omega

/-- A checked endpoint-only assertion about centered Bernoulli roots yields
coprimality of their rational quotients by the full endpoint factor. -/

private theorem rationalRest_coprime_of_no_extra {M N : ℕ}
    (hM : 4≤M) (hN : 4≤N) (heM : Even M) (heN : Even N)
    (hOnly : ∀ x : ℂ, aeval x (Polynomial.bernoulli M - C (_root_.bernoulli M))=0 →
      aeval x (Polynomial.bernoulli N - C (_root_.bernoulli N))=0 → x=0 ∨ x=1) :
    IsCoprime ((Polynomial.bernoulli M - C (_root_.bernoulli M)) /ₘ (X^2 * (X-1)^2 : ℚ[X])) ((Polynomial.bernoulli N - C (_root_.bernoulli N)) /ₘ (X^2 * (X-1)^2 : ℚ[X])) := by
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ (ℂ) _ _).2
  intro x
  by_contra hbad
  push Not at hbad
  have hE {n : ℕ} (hn : 4≤n) (he : Even n) (hh : (aeval x) ((Polynomial.bernoulli n - C (_root_.bernoulli n)) /ₘ (X^2 * (X-1)^2 : ℚ[X]))=0) :
      (aeval x) (Polynomial.bernoulli n - C (_root_.bernoulli n))=0 := by
    rw [factor_rationalP_even n hn he,map_mul,hh,mul_zero]
  have hroot := hOnly x (hE hM heM hbad.1) (hE hN heN hbad.2)
  have hFail (a : ℚ) (ha : a=0 ∨ a=1)
      (hx : x=(algebraMap ℚ (ℂ)) a) : False := by
    have hz := hbad.1
    rw [hx,aeval_def,eval₂_at_apply] at hz
    exact rationalRest_endpoint_nonzero hM heM a ha
      ((algebraMap ℚ (ℂ)).injective (hz.trans (map_zero _).symm))
  rcases hroot with h0|h1
  · exact hFail 0 (Or.inl rfl) (by simpa only [map_zero] using h0)
  · exact hFail 1 (Or.inr rfl) (by simpa only [map_one] using h1)

private theorem faulhaber_odd_quotient_eq (m : ℕ) (hm : 3≤m) (ho : m%2=1) :
    faulhaber m / faulhaber 3 =
      C (4 / (((m+1 : ℕ) : ℚ))) * ((Polynomial.bernoulli (m+1) - C (_root_.bernoulli (m+1))) /ₘ (X^2 * (X-1)^2 : ℚ[X])).comp (X+1) := by
  have he : Even (m+1) := even_iff_two_dvd.mpr ⟨(m+1)/2,by omega⟩
  have hbase :
      faulhaber m = C (((m + 1 : ℕ) : ℚ)⁻¹) * (Polynomial.bernoulli (m+1) - C (_root_.bernoulli (m+1))).comp (X+1) := by
    rw [faulhaber,sub_comp,C_comp,Polynomial.bernoulli_eval_one,
      OMA.R_mo_490214_R1.bernoulli_eq_bernoulli'_of_ne_one (by omega : m+1≠1)]
  have h3 : faulhaber 3 ≠ 0 := by
    rw [OMA.R_mo_490214_R1.faulhaber_three]
    exact mul_ne_zero (by simp) (mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (pow_ne_zero _ (monic_X_add_C (1:ℚ)).ne_zero))
  have hfac : faulhaber m=faulhaber 3 *
      (C (4 / (((m+1 : ℕ) : ℚ))) * ((Polynomial.bernoulli (m+1) - C (_root_.bernoulli (m+1))) /ₘ (X^2 * (X-1)^2 : ℚ[X])).comp (X+1)) := by
    conv_lhs => rw [hbase,factor_rationalP_even _ (by omega) he]
    rw [mul_comp, mul_comp,
      pow_comp,pow_comp,X_comp,sub_comp,X_comp,one_comp,add_sub_cancel_right,OMA.R_mo_490214_R1.faulhaber_three]
    have hc : C (1/4:ℚ) * C (4 / (((m+1 : ℕ):ℚ))) = C ((((m+1 : ℕ):ℚ))⁻¹) := by
      rw [←map_mul,div_eq_mul_inv]
      congr 1
      ring
    rw [←hc]
    ring
  rw [hfac,mul_div_cancel_left₀ _ h3]

/-- Transfer from the centered rational quotients to the literal registered
Faulhaber quotients via a ring homomorphism and two nonzero scalars. -/
private theorem faulhaber_odd_coprime_of_centered {m n : ℕ} (hm : 3≤m) (hn : 3≤n)
    (hmo : m%2=1) (hno : n%2=1)
    (hcop : IsCoprime ((Polynomial.bernoulli (m+1) - C (_root_.bernoulli (m+1))) /ₘ (X^2 * (X-1)^2 : ℚ[X])) ((Polynomial.bernoulli (n+1) - C (_root_.bernoulli (n+1))) /ₘ (X^2 * (X-1)^2 : ℚ[X]))) :
    IsCoprime (faulhaber m / faulhaber 3) (faulhaber n / faulhaber 3) := by
  rw [faulhaber_odd_quotient_eq _ hm hmo,faulhaber_odd_quotient_eq _ hn hno]
  have hm0 : (4 / (((m+1 : ℕ) : ℚ))) ≠ 0 := by positivity
  have hn0 : (4 / (((n+1 : ℕ) : ℚ))) ≠ 0 := by positivity
  apply (isCoprime_mul_unit_left_left ((hm0.isUnit).map C) _ _).2
  apply (isCoprime_mul_unit_left_right ((hn0.isUnit).map C) _ _).2
  exact hcop.map (Polynomial.compRingHom (X+1))

end

private theorem descend (E : ℕ → ℝ) (M N : ℕ) (h : M < N) (hm : Even M) (hn : Even N)
    (step : ∀ L, M ≤ L → L+2 ≤ N → Even L → E (L+2) < E L) : E N < E M := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hgap : M+2 ≤ N := by
      rcases hm with ⟨i, hi⟩
      rcases hn with ⟨j, hj⟩
      omega
    have hp : Even (N-2) := by
      rcases hn with ⟨j, hj⟩
      exact ⟨j-1, by omega⟩
    have ht := step (N-2) (by omega) (by omega) hp
    rw [Nat.sub_add_cancel (by omega : 2 ≤ N)] at ht
    by_cases he : N-2 = M
    · exact he ▸ ht
    exact ht.trans (ih (N-2) (by omega) (by omega) hp
      (fun L hl hu => step L hl (by omega)))

private theorem radius_mono {m l : ℝ} (hm : 2048 ≤ m) (hl : m ≤ l) :
    m - 6/5 * Real.sqrt m ≤ l - 6/5 * Real.sqrt l := by
  have h1 := Real.sq_sqrt (by linarith : 0 ≤ m)
  have h2 := Real.sq_sqrt (by linarith : 0 ≤ l)
  have h3 := Real.sqrt_le_sqrt hl
  have h4 : 2 ≤ Real.sqrt m := by nlinarith [Real.sqrt_nonneg m]
  nlinarith [mul_nonneg (sub_nonneg.mpr h3)
    (show 0 ≤ Real.sqrt l + Real.sqrt m - 6/5 by linarith)]

private theorem no_extra (hf : H1) (hloc : H2) (hr : H3) (hd : H4)
    (M N : ℕ) (hm : 4 ≤ M) (hmn : M < N) (he : Even M) (he' : Even N)
    (x : ℂ) (hx : aeval x (Polynomial.bernoulli M - C (_root_.bernoulli M)) = 0)
    (hy : aeval x (Polynomial.bernoulli N - C (_root_.bernoulli N)) = 0) :
    x = 0 ∨ x = 1 := by
  by_contra hends
  push Not at hends
  have hsmall (hb : M ≤ 2048) : 3*M < N ∧ (M ≤ 400 → 1000 < N ∧ 4*M < N) := by
    have hh : ¬ (N ≤ 3*M ∨ (M ≤ 400 ∧ (N ≤ 1000 ∨ N ≤ 4*M))) := by
      intro h
      exact (not_or.mpr hends) (hf M N hm hmn he he' hb h x hx hy)
    omega
  have hN : 1000 ≤ N := by
    by_cases hb : M ≤ 2048
    · specialize hsmall hb
      omega
    omega
  let w := 2 * (Real.pi : ℂ) * Complex.I * (x - 1/2)
  obtain ⟨hlo, ha⟩ := hloc M N hm hmn he he' hN x hx hy hends.1 hends.2
  obtain ⟨hup, hmid, htop⟩ := hr M hm he x hx
  have hM : 2048 ≤ M := by
    by_contra hb
    obtain ⟨h3, h4⟩ := hsmall (by omega)
    by_cases h : M ≤ 400
    · have hh : (4:ℝ) * M < N := by exact_mod_cast (h4 h).2
      linarith only [hh, hlo, hup]
    · have hh : (3:ℝ) * M < N := by exact_mod_cast h3
      linarith only [hh, hlo, hmid (by omega)]
  let E := fun k : ℕ => 2 * (Complex.cosh w + 1) -
      ((2 * (Real.pi : ℂ) * Complex.I)^k / (k.factorial : ℂ)) *
        aeval x (Polynomial.bernoulli k - C (_root_.bernoulli k))
  have hs : ‖E N‖ < ‖E M‖ := by
    apply descend (fun k => ‖E k‖) M N hmn he he'
    intro L hl hu hev
    have hcast : ((L+2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hu
    apply hd L (by omega) hev x
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcast (by norm_num)) hlo
    · exact (htop hM).trans_le (radius_mono (by exact_mod_cast hM) (by exact_mod_cast hl))
    · exact fun h => ha (h.trans (mul_le_mul_of_nonneg_left hcast (by norm_num)))
  simp only [E, hx, hy, mul_zero, sub_zero, lt_self_iff_false] at hs

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_490214_R1.H1 := by
  intro hf hloc hr hd m n hm hmn hmo hno
  have heM : Even (m+1) := even_iff_two_dvd.mpr ⟨(m+1)/2,by omega⟩
  have heN : Even (n+1) := even_iff_two_dvd.mpr ⟨(n+1)/2,by omega⟩
  have hM : 4 ≤ m+1 := by omega
  have hN : 4 ≤ n+1 := by omega
  have hMN : m+1 < n+1 := by omega
  apply faulhaber_odd_coprime_of_centered (by omega) (by omega) hmo hno
  exact rationalRest_coprime_of_no_extra hM hN heM heN
    (no_extra hf hloc hr hd (m+1) (n+1) hM hMN heM heN)

end
end OMA.R_mo_490214_R1_H1_R2
