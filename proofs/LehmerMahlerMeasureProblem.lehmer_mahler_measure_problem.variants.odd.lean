import FormalConjectures.Wikipedia.LehmerMahlerMeasureProblem

/-!
Shortened version of the incumbent proof, which was ported from Stephanie Alexander (stalex444),
golden-mahler-bound-odd and smyth-mahler-bound-rho (MIT licence, Copyright (c) 2026 Stephanie Alexander;
submitted by senamakel), formalising Borwein, Hare and Mossinghoff, Bull. London Math. Soc. 36 (2004),
Corollary 1.2. The whole argument is reused from the incumbent: finite coefficient energy and contractive
power series, the telescoping energy identity for linear factors, contractive quotient factor pairs,
the polynomial pair whose common denominator has constant coefficient of modulus the Mahler measure,
the finite compression inequality, the Schur first-coefficient estimate, the rotation to a real constant
term, the first-mismatch argument with an even nonzero difference, the reduction to the monic case,
the golden ratio measure computation and the bridge to Mathlib's mahlerMeasure.
Simplifications here: one namespace and section layout, the unused realPart and CoefficientContraction
layers removed (compression stated directly on real parts of coefficients), the two-point compression
merged into the Schur estimate, local_energy and the reverse lemmas inlined, and many steps compacted.
-/

namespace G
open scoped ComplexConjugate goldenRatio
noncomputable section

section
open PowerSeries

def En (n : ℕ) (p : PowerSeries ℂ) : ℝ :=
  ∑ i ∈ Finset.range n, Complex.normSq (coeff i p)

def Ct (f : PowerSeries ℂ) : Prop :=
  ∀ n p, En n (f * p) ≤ En n p

theorem c1 : Ct 1 := fun n p => by simp

theorem Ct.mul {f g : PowerSeries ℂ} (hf : Ct f) (hg : Ct g) :
    Ct (f * g) := fun n p => by
  rw [mul_assoc]
  exact (hf n (g * p)).trans (hg n p)

theorem cC {z : ℂ} (hz : Complex.normSq z ≤ 1) : Ct (C z) := fun n p =>
  Finset.sum_le_sum fun i _ => by
    rw [coeff_C_mul, Complex.normSq_mul]
    exact mul_le_of_le_one_left (Complex.normSq_nonneg _) hz

def lin (r : ℂ) : PowerSeries ℂ := X - C r
def revLin (r : ℂ) : PowerSeries ℂ := 1 - C (conj r) * X

theorem le1 (r : ℂ) (p : PowerSeries ℂ) (n : ℕ) :
    En (n+1) (revLin r * p) - En (n+1) (lin r * p) =
      (1 - Complex.normSq r) * Complex.normSq (coeff n p) := by
  induction n with
  | zero =>
    simp [En, revLin, lin, sub_mul, mul_assoc, Complex.normSq_mul]
  | succ n ih =>
    unfold En at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => Complex.normSq (coeff i (lin r * p)))]
    simp only [revLin, lin, sub_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul, one_mul] at *
    have : Complex.normSq (coeff (n+1) p - conj r * coeff n p) - Complex.normSq (coeff n p - r * coeff (n+1) p) =
      (1 - Complex.normSq r) * (Complex.normSq (coeff (n+1) p) - Complex.normSq (coeff n p)) := by
      simp [Complex.normSq_apply]
      ring
    linarith

theorem qc (a d : PowerSeries ℂ) (hd : IsUnit d)
    (h : ∀ n p, En n (a * p) ≤ En n (d * p)) :
    ∃ f, Ct f ∧ d * f = a := by
  obtain ⟨u, rfl⟩ := hd
  exact ⟨a * ↑u⁻¹, fun n p => by simpa [mul_assoc] using h n (↑u⁻¹ * p), by simp [mul_left_comm]⟩

theorem fpr (r : ℂ) :
    ∃ d f g : PowerSeries ℂ, Ct f ∧ Ct g ∧
      d * f = lin r ∧ d * g = revLin r ∧ ‖constantCoeff d‖ = max 1 ‖r‖ := by
  have H n p := le1 r p n
  have := Complex.normSq_nonneg
  by_cases hr : ‖r‖ ≤ 1
  · have h : Complex.normSq r ≤ 1 := by nlinarith [Complex.sq_norm r, norm_nonneg r]
    obtain ⟨f, hf, hf'⟩ := qc (lin r) (revLin r) (by simp [isUnit_iff_constantCoeff, revLin])
      fun n p => by
        cases n with
        | zero => simp [En]
        | succ n => nlinarith [H n p, this (coeff n p)]
    exact ⟨revLin r, f, 1, hf, c1, hf', mul_one _, by simp [revLin, hr]⟩
  · have h : 1 ≤ Complex.normSq r := by nlinarith [Complex.sq_norm r]
    obtain ⟨g, hg, hg'⟩ := qc (revLin r) (lin r)
      (by simpa [isUnit_iff_constantCoeff, lin] using fun e => by simp [e] at hr)
      fun n p => by
        cases n with
        | zero => simp [En]
        | succ n => nlinarith [H n p, this (coeff n p)]
    exact ⟨lin r, 1, g, c1, hg, mul_one _, hg', by simp [lin, (lt_of_not_ge hr).le]⟩

theorem fc {f : PowerSeries ℂ} (hf : Ct f)
    (I J : Finset ℕ) (u : ℕ → ℝ) :
    (∑ i ∈ J, (∑ j ∈ I, if j ≤ i then u j * (coeff (i-j) f).re else 0)^2)
      ≤ ∑ j ∈ I, (u j)^2 := by
  classical
  let p : PowerSeries ℂ := ∑ j ∈ I, C (u j : ℂ) * X^j
  let n := (I ∪ J).sup id + 1
  have hsub : I ∪ J ⊆ Finset.range n := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have inp (i : ℕ) : coeff i p = if i ∈ I then (u i : ℂ) else 0 := by
    by_cases h : i ∈ I <;> simp [p, coeff_C_mul, coeff_X_pow, apply_ite, h]
  calc
    _ = ∑ i ∈ J, (coeff i (f*p)).re^2 := by
      simp only [p, Finset.mul_sum, map_sum, Complex.re_sum]
      congr! with i _ j _
      rw [← mul_assoc, mul_comm f, mul_assoc, coeff_C_mul, coeff_mul_X_pow']
      by_cases h : j ≤ i <;> simp [h]
    _ ≤ ∑ i ∈ J, Complex.normSq (coeff i (f*p)) :=
      Finset.sum_le_sum fun i _ => by
        simp only [Complex.normSq_apply]; nlinarith [sq_nonneg (coeff i (f*p)).im]
    _ ≤ En n (f*p) := Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => hsub (Finset.mem_union_right I hi)) (fun _ _ _ => Complex.normSq_nonneg _)
    _ ≤ En n p := hf _ _
    _ = ∑ i ∈ I, (u i)^2 := by
      unfold En
      rw [← Finset.sum_subset (s₁ := I) (s₂ := Finset.range n)
        (fun i hi => hsub (Finset.mem_union_left J hi)) (fun i _ hi => by simp [inp, hi])]
      apply Finset.sum_congr rfl
      intro i hi; simp [inp, hi, Complex.normSq_apply, pow_two]

theorem schur {f : PowerSeries ℂ} (hf : Ct f) {k : ℕ} (hk : 0 < k) :
    |(coeff k f).re| ≤ 1 - (constantCoeff f).re^2 := by
  classical
  have c (y : ℝ) := fc hf {0,k} {0,k} (fun j => if j = 0 then 1 else y)
  simp [Finset.sum_insert, hk.ne', hk.ne, show ¬k ≤ 0 by omega] at c
  have := c (constantCoeff f).re
  have := c (-(constantCoeff f).re)
  rw [abs_le]
  constructor <;> by_contra! h
  · nlinarith [sq_nonneg ((coeff k f).re-(constantCoeff f).re^2+1)]
  · nlinarith [sq_nonneg ((coeff k f).re+(constantCoeff f).re^2-1)]

theorem fp (d s : PowerSeries ℂ) (k : ℕ)
    (h : ∀ i < k, coeff i s = 0) :
    coeff k (d*s) = constantCoeff d * coeff k s := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (0,k) (by simp)]
  · simp
  · rintro ⟨i,j⟩ hij hne
    have hj : j < k := by
      simp at hij
      by_contra! hle
      exact hne (by ext <;> simp <;> omega)
    simp [h j hj]

theorem rb {f : PowerSeries ℂ} (hf : Ct f)
    {D : ℂ} {M : ℝ} (hM : 0 < M) (hD : ‖D‖ = M)
    (h0 : D * constantCoeff f = 1) {k : ℕ} (hk : 0 < k) :
    |((D / M) * coeff k f).re| ≤ 1 - M⁻¹ ^ 2 := by
  have hz : ‖D / M‖ = 1 := by simp [hD, abs_of_pos hM, hM.ne']
  have H := schur ((cC (z := D / M) (by rw [← Complex.sq_norm, hz]; norm_num)).mul hf) hk
  rwa [coeff_C_mul, map_mul, constantCoeff_C, div_mul_eq_mul_div D (M:ℂ) (constantCoeff f), h0, one_div,
    ← Complex.ofReal_inv, Complex.ofReal_re] at H

end

section
open Polynomial

theorem ppr (s : Multiset ℂ) :
    let p : ℂ[X] := (s.map (fun z => X - C z)).prod
    ∃ d f g : PowerSeries ℂ, Ct f ∧ Ct g ∧
      d * f = ↑p ∧ d * g = ↑((p.map (starRingEnd ℂ)).reverse) ∧
      ‖PowerSeries.constantCoeff d‖ = p.mahlerMeasure := by
  dsimp only
  induction s using Multiset.induction_on with
  | empty =>
    exact ⟨1,1,1,c1,c1,by simp,by simp [Polynomial.reverse],by simp⟩
  | cons z s ih =>
    let p : ℂ[X] := (s.map (fun r => X - C r)).prod
    obtain ⟨d,f,g,hf,hg,he,he',hn⟩ := ih
    obtain ⟨t,a,b,ha,hb,hta,htb,ht⟩ := fpr z
    have hm : p.Monic := monic_multisetProd_X_sub_C _
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine ⟨t*d, a*f, b*g, ha.mul hf, hb.mul hg, ?_, ?_, ?_⟩
    · rw [mul_mul_mul_comm, hta, he]
      simp [lin]
    · rw [mul_mul_mul_comm, htb, he']
      simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
      change _ = (((X - C (conj z)) * p.map (starRingEnd ℂ)).reverse : PowerSeries ℂ)
      rw [reverse_mul_of_domain]
      simp [revLin, p, Polynomial.reverse, reflect_sub, reflect_C]
    · rw [map_mul, norm_mul, ht, hn, mahlerMeasure_mul, mahlerMeasure_X_sub_C]

theorem pp (p : ℤ[X]) (hm : p.Monic) :
    let q := p.map (Int.castRingHom ℂ)
    ∃ d f g : PowerSeries ℂ, Ct f ∧ Ct g ∧
      d*f = ↑q ∧ d*g = ↑(p.reverse.map (Int.castRingHom ℂ)) ∧
      ‖PowerSeries.constantCoeff d‖ = q.mahlerMeasure := by
  intro q
  have H := ppr q.roots
  dsimp only at H
  rwa [← (IsAlgClosed.splits q).eq_prod_roots_of_monic (hm.map _),
    show q.map (starRingEnd ℂ) = q by ext; simp [q],
    show q.reverse = p.reverse.map (Int.castRingHom ℂ) by
      simp [q, Polynomial.reverse, reflect_map, hm.natDegree_map]] at H

theorem qm :
    (((X^2-X-1 : ℤ[X]).map (Int.castRingHom ℂ))).mahlerMeasure = φ := by
  have hsum : (φ : ℂ) + (ψ : ℂ) = 1 := by exact_mod_cast Real.goldenRatio_add_goldenConj
  have hprod : (φ : ℂ) * (ψ : ℂ) = -1 := by exact_mod_cast Real.goldenRatio_mul_goldenConj
  have hfac : ((X^2-X-1 : ℤ[X]).map (Int.castRingHom ℂ)) =
      (X-C (φ : ℂ))*(X-C (ψ : ℂ)) := by
    simp only [Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_one]
    have hsum' := congrArg (Polynomial.C : ℂ → ℂ[X]) hsum
    have hprod' := congrArg (Polynomial.C : ℂ → ℂ[X]) hprod
    simp only [map_add,map_mul,map_one,map_neg] at hsum' hprod'
    linear_combination X * hsum' - hprod'
  rw [hfac,mahlerMeasure_mul,mahlerMeasure_X_sub_C,mahlerMeasure_X_sub_C]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.goldenRatio_pos,
    abs_of_neg Real.goldenConj_neg]
  rw [max_eq_right Real.one_lt_goldenRatio.le,
    max_eq_left (by linarith [Real.neg_one_lt_goldenConj] : -ψ ≤ 1), mul_one]

open PowerSeries in
theorem mb (p : ℤ[X]) (hm : p.Monic)
    (hu : p.coeff 0 = 1 ∨ p.coeff 0 = -1)
    (hpos : p.reverse ≠ p) (hneg : p.reverse ≠ -p)
    (hodd : ∀ i ≤ p.natDegree, Odd (p.coeff i)) :
    φ ≤ (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  classical
  let M := (p.map (Int.castRingHom ℂ)).mahlerMeasure
  have hM : 0 < M := mahlerMeasure_pos_of_ne_zero (hm.map _).ne_zero
  let ε : ℂ := (p.coeff 0 : ℤ)
  have e_cases : ε = 1 ∨ ε = -1 := by rcases hu with e|e <;> simp [ε,e]
  obtain ⟨d,f,g,hf,hg,hdp,hdr,hD⟩ := pp p hm
  let u := PowerSeries.C ε * f
  let D := constantCoeff d
  have hD' : D ≠ 0 := norm_pos_iff.mp (hD.symm ▸ hM)
  have df0 : D * constantCoeff f = ε := by
    simpa only [D,ε,map_mul,Polynomial.constantCoeff_coe,Polynomial.coeff_map,Int.coe_castRingHom] using congrArg (PowerSeries.constantCoeff (R := ℂ)) hdp
  have du0 : D * constantCoeff u = 1 := by
    simp only [u,map_mul,PowerSeries.constantCoeff_C]
    rw [mul_left_comm,df0]
    rcases e_cases with e|e <;> simp [e]
  have dg0 : D * constantCoeff g = 1 := by
    simpa only [D,map_mul,Polynomial.constantCoeff_coe,Polynomial.coeff_map,Polynomial.coeff_zero_reverse,hm.leadingCoeff,map_one] using
      congrArg (PowerSeries.constantCoeff (R := ℂ)) hdr
  let δ (i : ℕ) := p.coeff 0 * p.coeff i - p.reverse.coeff i
  have idt (i : ℕ) : PowerSeries.coeff i (d * (u-g)) = (δ i : ℤ) := by
    rw [mul_sub, show d*u = PowerSeries.C ε * (d*f) by dsimp [u]; ring, hdp, hdr]
    simp only [δ, ε, map_sub, PowerSeries.coeff_C_mul, Polynomial.coeff_coe, Polynomial.coeff_map,
      Int.coe_castRingHom]
    push_cast
    ring
  have ex : ∃ k, PowerSeries.coeff k (u-g) ≠ 0 := by
    by_contra! he
    have hδ (i : ℕ) : δ i = 0 := by
      have he' := idt i
      rw [show u - g = 0 by ext i; simpa using he i, mul_zero, map_zero] at he'
      exact_mod_cast he'.symm
    rcases hu with e|e
    · exact hpos (ext fun i => by have := hδ i; simp [δ,e,sub_eq_zero] at this; simp [this])
    · exact hneg (ext fun i => by have := hδ i; simp [δ,e,sub_eq_zero] at this; simp [this])
  let k := Nat.find ex
  have hk' : PowerSeries.coeff k (u-g) ≠ 0 := Nat.find_spec ex
  have hδk : D * PowerSeries.coeff k (u-g) = (δ k : ℤ) :=
    (fp d (u-g) k fun i hi => by
      by_contra H
      exact (Nat.not_lt_of_ge (Nat.find_min' ex H)) hi).symm.trans (idt k)
  have hδne : δ k ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at hδk
    exact hk' ((mul_eq_zero.mp hδk).resolve_left hD')
  have hk : 0 < k := by
    by_contra! hn
    apply hδne
    rcases hu with e|e <;> simp [δ,show k = 0 by omega,e,Polynomial.coeff_zero_reverse,hm.leadingCoeff]
  have hdeg : k ≤ p.natDegree := by
    by_contra! hn
    apply hδne
    simp [δ,coeff_eq_zero_of_natDegree_lt hn,
      coeff_eq_zero_of_natDegree_lt (p.reverse_natDegree_le.trans_lt hn)]
  have hrevOdd : Odd (p.reverse.coeff k) := by
    rw [Polynomial.coeff_reverse,revAt_le hdeg]
    exact hodd _ (Nat.sub_le _ _)
  have heven : Even (δ k) := ((hodd 0 (Nat.zero_le _)).mul (hodd k hdeg)).sub_odd hrevOdd
  obtain ⟨b,hb⟩ := heven
  have hsize : (2 : ℝ) ≤ |(δ k : ℝ)| := by
    have : 2 ≤ |δ k| := by
      rcases le_or_gt 0 (δ k) with hs|hs
      · rw [abs_of_nonneg hs]; omega
      · rw [abs_of_neg hs]; omega
    exact_mod_cast this
  have huB := rb ((cC (by rcases e_cases with e|e <;> simp [e])).mul hf) hM hD du0 hk
  have hgB := rb hg hM hD dg0 hk
  have cdiff : D / (M : ℂ) * PowerSeries.coeff k u - D / M * PowerSeries.coeff k g = (δ k : ℤ) / (M : ℂ) := by
    rw [← mul_sub, ← map_sub, div_mul_eq_mul_div, hδk]
  have diff := congrArg Complex.re cdiff
  simp only [Complex.sub_re, Complex.div_ofReal_re, Complex.intCast_re] at diff
  have gap : |(δ k : ℝ) / M| ≤ 2 * (1 - M⁻¹ ^ 2) := by
    rw [← diff]
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_div,abs_of_pos hM] at gap
  have hscalar : 2 / M ≤ 2 * (1 - M⁻¹ ^ 2) :=
    (div_le_div_of_nonneg_right hsize hM.le).trans gap
  have hquad : M + 1 ≤ M^2 := by
    field_simp [hM.ne'] at hscalar
    nlinarith
  change φ ≤ M
  nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]

theorem ob (p : ℤ[X]) (hpos : p.reverse ≠ p) (hneg : p.reverse ≠ -p)
    (hodd : ∀ i ≤ p.natDegree, Odd (p.coeff i)) :
    φ ≤ (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
  obtain ⟨b,hb⟩ := hodd 0 (Nat.zero_le _)
  have hp0 : p.coeff 0 ≠ 0 := by omega
  have hp : p ≠ 0 := by intro e; simp [e] at hp0
  by_cases hbig : 2 ≤ (p.map (Int.castRingHom ℂ)).mahlerMeasure
  · exact Real.goldenRatio_lt_two.le.trans hbig
  have hsmall := lt_of_not_ge hbig
  have sign (z : ℤ) (hz : z ≠ 0) (h : ‖(z : ℂ)‖ < 2) : z = 1 ∨ z = -1 := by
    rw [Complex.norm_intCast,abs_lt] at h
    obtain ⟨h1,h2⟩ := h
    have h1' : -2 < z := by exact_mod_cast h1
    have h2' : z < 2 := by exact_mod_cast h2
    omega
  have hl := (p.map (Int.castRingHom ℂ)).leadingCoeff_le_mahlerMeasure.trans_lt hsmall
  rw [leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int] at hl
  have hc := (norm_coeff_le_choose_mul_mahlerMeasure 0 (p.map (Int.castRingHom ℂ))).trans_lt
    (by simpa using hsmall)
  rw [Polynomial.coeff_map] at hc
  have hu := sign _ hp0 hc
  rcases sign _ (leadingCoeff_ne_zero.mpr hp) hl with h|h
  · exact mb p h hu hpos hneg hodd
  · have hm : (-p).Monic := by simp [Monic,h]
    have hu' : (-p).coeff 0 = 1 ∨ (-p).coeff 0 = -1 := by rcases hu with e|e <;> simp [e]
    have hpos' : (-p).reverse ≠ -p := by simpa [reverse_neg] using hpos
    have hneg' : (-p).reverse ≠ -(-p) := by simpa [reverse_neg,neg_eq_iff_eq_neg] using hneg
    have H := mb (-p) hm hu' hpos' hneg' (fun i hi => by
      simpa using (hodd i (by simpa using hi)).neg)
    have hsign (q : ℂ[X]) : (-q).mahlerMeasure = q.mahlerMeasure := by
      rw [show -q = Polynomial.C (-1 : ℂ) * q by simp,mahlerMeasure_mul,mahlerMeasure_const]
      simp
    simpa [hsign] using H

end
end
end G

open Polynomial in
theorem OMA.solution : type_of% @LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.variants.odd := by
  intro f hf hf' hf'' hodd
  have bridge (p : ℤ[X]) :
      LehmerMahlerMeasureProblem.mahlerMeasureZ p = (p.map (Int.castRingHom ℂ)).mahlerMeasure := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
    rfl
  rw [ge_iff_le, bridge, bridge, G.qm]
  exact G.ob f hf' hf'' hodd
