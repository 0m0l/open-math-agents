import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Adaptation of the proved hypotheses of the identical statement in
Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1.H3.
Reduction: https://github.com/lefttosolve2/open-math-agents/pull/271214
Crofton area estimate: https://github.com/lefttosolve2/open-math-agents/pull/280171
Finite angular-grid certificate: https://github.com/lefttosolve2/open-math-agents/pull/280174
Original reduction and child proofs by @bigdegenenergy.
-/
-- Credit: @huurou; original proof and reduction by @bigdegenenergy

/-! Separate the finite angular strip certificate from the general Crofton area estimate. -/
namespace Poly114Reduction
open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
private theorem normalizeUnitTarget (n : ℕ) (hn : 2 ≤ n) (F : ℂ[X])
    (hF : F.Monic) (hd : F.natDegree = n) (hc : F.coeff (n - 1) = 0)
    (w u : ℂ) (hu : ‖u‖ = 1) :
    ∃ G : ℂ[X], G.Monic ∧ G.natDegree = n ∧ G.coeff (n - 1) = 0 ∧
      (∀ j : ℕ, 0 < j → ‖G.coeff j‖ = ‖F.coeff j‖) ∧
      limUnder atTop (fun R : ℝ => 2 * (n : ℝ) * R -
        (μH[1] (G.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ n)) (R ^ n)))).toReal) =
      limUnder atTop (fun R : ℝ => 2 * (n : ℝ) * R -
        (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w + u * (t : ℂ)) '' Set.Icc (-(R ^ n)) (R ^ n)))).toReal) := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  have hn0 : 0 < n := by omega
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u hn0
  have hvnorm : ‖v‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg v) hn0.ne').mp (by rw [← norm_pow, hv, hu])
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hvnorm]; norm_num)
  let G : ℂ[X] := C u⁻¹ * ((F - C w).comp (C v * X))
  have hdeg : G.natDegree = n := by
    simp [G, natDegree_C_mul (inv_ne_zero hu0), natDegree_comp,
      natDegree_C_mul_X v hv0, natDegree_sub_C, hd]
  have hmon : G.Monic := by
    have hl : (F - C w).leadingCoeff = F.leadingCoeff :=
      leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (hd ▸ hn0)))
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [leadingCoeff_comp (by rw [natDegree_C_mul_X v hv0]; decide),
      hl, hF.leadingCoeff, leadingCoeff_C_mul_X, natDegree_sub_C, hd, one_mul, hv, inv_mul_cancel₀ hu0]
  have hcent : G.coeff (n - 1) = 0 := by
    have h1 : n - 1 ≠ 0 := by omega
    simp only [G, coeff_C_mul, comp_C_mul_X_coeff, coeff_sub, coeff_C, if_neg h1, sub_zero, hc,
      zero_mul, mul_zero]
  have hGeval (z : ℂ) : G.eval z = u⁻¹ * (F.eval (v * z) - w) := by
    simp [G, eval_comp]
  have hiso_v : Isometry (fun z : ℂ => v * z) := by
    apply isometry_iff_dist_eq.mpr
    intro a b
    simp only [dist_eq_norm, ← mul_sub, norm_mul, hvnorm, one_mul]
  have hsurj_v : Function.Surjective (fun z : ℂ => v * z) := mul_left_surjective₀ hv0
  have hlen (R : ℝ) :
      μH[1] (G.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ n)) (R ^ n))) =
        μH[1] (F.eval ⁻¹' ((fun t : ℝ => w + u * (t : ℂ)) '' Set.Icc (-(R ^ n)) (R ^ n))) := by
    have hpre : G.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ n)) (R ^ n)) =
        (fun z : ℂ => v * z) ⁻¹'
          (F.eval ⁻¹' ((fun t : ℝ => w + u * (t : ℂ)) '' Set.Icc (-(R ^ n)) (R ^ n))) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_image, hGeval]
      constructor
      · rintro ⟨t, ht, he⟩
        refine ⟨t, ht, ?_⟩
        rw [he, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
        ring
      · rintro ⟨t, ht, he⟩
        refine ⟨t, ht, ?_⟩
        rw [← he]
        simp [hu0]
    rw [hpre, hiso_v.hausdorffMeasure_preimage (Or.inr hsurj_v)]
    simp [hsurj_v.range_eq]
  refine ⟨G, hmon, hdeg, hcent, ?_, ?_⟩
  · intro j hj
    simp [G, coeff_C_mul, comp_C_mul_X_coeff, coeff_C, hj.ne', norm_inv, norm_pow, hu, hvnorm]
  · simp only [hlen]


def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
    ∀ N : ℕ, 0 < N → ∀ H : ℕ → ℝ, (∀ i < N, 0 ≤ H i) →
    (∀ i < N, 0 < H i → ∀ θ ∈ Set.Icc ((i:ℝ)*(Real.pi/N)) ((i+1:ℕ)*(Real.pi/N)),
      ∀ h : ℝ, |h| ≤ H i →
        let P := F.comp (C (Complex.exp ((θ:ℂ)*Complex.I)) * X +
          C (Complex.exp ((θ:ℂ)*Complex.I) * (h:ℂ) * Complex.I))
        let S : ℝ[X] := Polynomial.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
        ¬ (C (n:ℝ)⁻¹ * S.derivative).Splits) →
    (2*(Real.pi/N)) * ∑ i ∈ Finset.range N, H i ≤ limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R - (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R^n)) (R^n)))).toReal)

def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 9 → ∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
    (let caps : Array ℕ := if n = 8 then #[0,0,189772,67368,321133,507656,778323,0,1000000]
      else #[0,0,118500,19200,83400,325800,607000,819600,0,1000000]
    ∀ j, 2 ≤ j → j ≤ n → ‖F.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 1000000) → (if n = 8 then (271/500:ℝ) else 4/13) ≤ ‖F.coeff 1‖ →
    ∃ N : ℕ, 0 < N ∧ ∃ H : ℕ → ℝ, (∀ i < N, 0 ≤ H i) ∧
    (∀ i < N, 0 < H i → ∀ θ ∈ Set.Icc ((i:ℝ)*(Real.pi/N)) ((i+1:ℕ)*(Real.pi/N)),
      ∀ h : ℝ, |h| ≤ H i →
        let P := F.comp (C (Complex.exp ((θ:ℂ)*Complex.I)) * X +
          C (Complex.exp ((θ:ℂ)*Complex.I) * (h:ℂ) * Complex.I))
        let S : ℝ[X] := Polynomial.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
        ¬ (C (n:ℝ)⁻¹ * S.derivative).Splits) ∧ (if n = 8 then (77/100:ℝ) else 41/50) < (2*(Real.pi/N))*∑ i ∈ Finset.range N, H i

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro harea hgrid n hn hh F hF hd hc w u hu hcaps hlinear
  obtain ⟨G,hG,hdG,hcG,hnorm,hdef⟩ := normalizeUnitTarget n (by omega) F hF hd hc w u hu
  have hcapsG : let caps : Array ℕ := if n = 8 then #[0,0,189772,67368,321133,507656,778323,0,1000000]
      else #[0,0,118500,19200,83400,325800,607000,819600,0,1000000]
    ∀ j, 2 ≤ j → j ≤ n → ‖G.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 1000000 := by
    dsimp only
    intro j hj hjn
    rw [hnorm j (by omega)]
    exact hcaps j hj hjn
  have hlinearG : (if n = 8 then (271/500:ℝ) else 4/13) ≤ ‖G.coeff 1‖ := by
    rw [hnorm 1 (by decide)]
    exact hlinear
  obtain ⟨N,hN,H,hH,hbad,hgap⟩ := hgrid n hn hh G hG hdG hcG hcapsG hlinearG
  rw [← hdef]
  exact hgap.trans_le (harea n (by omega) G hG hdG hcG N hN H hH hbad)
end
end Poly114Reduction

namespace Poly114GridProof
/-! Verified finite angular grid witness with the rational strip tables. -/

namespace EHP
open Polynomial Complex
noncomputable section
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩

@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl

theorem imaginaryPart_natDegree_le (p : ℂ[X]) :
    (imaginaryPart p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]

theorem imaginaryPart_eval (p : ℂ[X]) (x : ℝ) :
    (imaginaryPart p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' ((imaginaryPart_natDegree_le p).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range]
  simp only [imaginaryPart_coeff, Complex.im_sum, ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]

/-- Restriction to the source line `u * (ℝ + i h)`. Taking its
imaginary part detects the inverse image of the target real axis. -/
def realSlice (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (p.comp (C u * X + C (u * (h : ℂ) * Complex.I)))

theorem realSlice_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (realSlice p u h).eval x = (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [realSlice, imaginaryPart_eval, eval_comp]
  congr 2
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

theorem realSlice_natDegree_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).natDegree ≤ p.natDegree := by
  refine (imaginaryPart_natDegree_le _).trans (natDegree_comp_le.trans ?_)
  have hl : (C u * X + C (u * (h : ℂ) * Complex.I)).natDegree ≤ 1 :=
    natDegree_linear_le
  simpa using Nat.mul_le_mul_left p.natDegree hl

theorem imaginaryPart_derivative (p : ℂ[X]) :
    (imaginaryPart p).derivative = imaginaryPart p.derivative := by
  ext j
  simp [coeff_derivative, Complex.mul_im]

theorem imaginaryPart_C_ofReal_mul (L : ℝ) (p : ℂ[X]) :
    imaginaryPart (C (L : ℂ) * p) = C L * imaginaryPart p := by
  ext j
  simp [coeff_C_mul, Complex.mul_im]


def normalizedSliceDerivative (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  C (p.natDegree : ℝ)⁻¹ * (realSlice p u h).derivative
end
end EHP









noncomputable section

open Polynomial Finset

namespace EHP

private theorem normalized_product_moment {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    let P : ℝ[X] := ∏ i ∈ s, (1 - C (r i) * X)
    P.coeff 0 = 1 ∧ P.coeff 1 ^ 2 - 2 * P.coeff 2 = ∑ i ∈ s, r i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert i s hi ih =>
    dsimp only at ih ⊢
    rw [prod_insert hi, sum_insert hi]
    let P : ℝ[X] := ∏ j ∈ s, (1 - C (r j) * X)
    change P.coeff 0 = 1 ∧ P.coeff 1 ^ 2 - 2 * P.coeff 2 = _ at ih
    change ((1 - C (r i) * X) * P).coeff 0 = 1 ∧
      ((1 - C (r i) * X) * P).coeff 1 ^ 2 - 2 * ((1 - C (r i) * X) * P).coeff 2 = _
    simp only [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul_zero,
      coeff_X_mul, ih.1, mul_zero, sub_zero, mul_one, true_and]
    linarith only [ih.2]

private theorem scaled_product_moment {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (q : ℝ[X]) (a : ℝ) (he : q = C a * ∏ i ∈ s, (1 - C (r i) * X)) :
    q.coeff 1 ^ 2 - 2 * a * q.coeff 2 = a ^ 2 * ∑ i ∈ s, r i ^ 2 := by
  have h := (normalized_product_moment s r).2
  rw [he, coeff_C_mul, coeff_C_mul, ← h]
  ring

private theorem reverse_linear_product {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    (∏ i ∈ s, (X - C (r i))).reverse = ∏ i ∈ s, (1 - C (r i) * X) := by
  classical
  have h1 : (1 : ℝ[X]).reverse = 1 := by simpa only [C_1] using reverse_C (1 : ℝ)
  have hX : (X : ℝ[X]).reverse = 1 := by
    simpa only [one_mul] using ((reverse_mul_X (1 : ℝ[X])).trans h1)
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using h1
  | @insert i s hi ih =>
    simp only [prod_insert hi, reverse_mul_of_domain, ih]
    congr 1
    rw [sub_eq_add_neg, ← map_neg, reverse_add_C, hX, natDegree_X, pow_one, map_neg, neg_mul]
    rfl

private theorem enumerate_split_real_roots (q : ℝ[X]) (hs : q.Splits) :
    ∃ r : Fin q.natDegree → ℝ, (List.ofFn r : Multiset ℝ) = q.roots := by
  classical
  let L := q.roots.toList
  have hl : L.length = q.natDegree := by simp only [L, Multiset.length_toList, hs.natDegree_eq_card_roots]
  let r (i : Fin q.natDegree) := L.get (Fin.cast hl.symm i)
  have hlist : List.ofFn r = L := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [r, List.get_eq_getElem]
  have hr : (List.ofFn r : Multiset ℝ) = q.roots := by rw [hlist]; exact Multiset.coe_toList _
  exact ⟨r,hr⟩

private theorem split_real_root_factorization (q : ℝ[X]) (hs : q.Splits) (r : Fin q.natDegree → ℝ)
    (hr : (List.ofFn r : Multiset ℝ) = q.roots) :
    q = C q.leadingCoeff * ∏ i, (X - C (r i)) := by
  have hfac := hs.eq_prod_roots
  rw [← hr] at hfac
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn,
    Function.comp_apply] at hfac
  exact hfac

private theorem split_forward_sum_numerator (q : ℝ[X]) (hs : q.Splits) (hm : 2 ≤ q.natDegree)
    (r : Fin q.natDegree → ℝ) (hr : (List.ofFn r : Multiset ℝ) = q.roots) :
    q.coeff (q.natDegree-1)^2 - 2*q.leadingCoeff*q.coeff (q.natDegree-2) =
      q.leadingCoeff^2 * ∑ i, r i^2 := by
  have hfac := split_real_root_factorization q hs r hr
  have hrq : q.reverse = C q.leadingCoeff * ∏ i, (1 - C (r i) * X) := by
    calc q.reverse = _ := congrArg Polynomial.reverse hfac
         _ = _ := by rw [reverse_mul_of_domain, reverse_C, reverse_linear_product]
  have h := scaled_product_moment univ r q.reverse q.leadingCoeff hrq
  rw [coeff_reverse, revAt_le (by omega : 1 ≤ q.natDegree),
    coeff_reverse, revAt_le hm] at h
  exact h

/-- Cauchy's inequality for the roots of a real-rooted polynomial. This
form also covers a zero constant coefficient and roots of any multiplicity. -/
theorem split_real_centered_sum_nonneg (q : ℝ[X]) (hs : q.Splits) (hm : 2 ≤ q.natDegree) :
    q.coeff (q.natDegree-1)^2 ≤ (q.natDegree:ℝ)*
      (q.coeff (q.natDegree-1)^2-2*q.leadingCoeff*q.coeff (q.natDegree-2)) := by
  classical
  obtain ⟨r,hr⟩ := enumerate_split_real_roots q hs
  have h₁ := hs.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [nextCoeff_of_natDegree_pos (by omega),←hr] at h₁
  simp only [Multiset.sum_coe,List.sum_ofFn] at h₁
  rw [split_forward_sum_numerator q hs hm r hr,h₁]
  have hsum := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin q.natDegree => (1:ℝ)) r
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  calc
    _ = q.leadingCoeff^2 * (∑ i, r i)^2 := by ring
    _ ≤ q.leadingCoeff^2 * ((q.natDegree:ℝ) * ∑ i, r i^2) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by ring

/-- The two Newton identities at the two ends of a real-rooted polynomial.
The tuple lists roots with multiplicity, even when the polynomial has repeated zeros. -/
theorem split_real_root_moments (q : ℝ[X]) (hs : q.Splits) (hm : 2 ≤ q.natDegree)
    (hzero : q.coeff 0 ≠ 0) :
    ∃ r : Fin q.natDegree → ℝ, (List.ofFn r : Multiset ℝ) = q.roots ∧
      (∀ i, r i ≠ 0) ∧ q.coeff 0 = q.leadingCoeff * ∏ i, -r i ∧
      (∑ i, r i ^ 2) =
        (q.coeff (q.natDegree - 1) / q.leadingCoeff) ^ 2 -
          2 * q.coeff (q.natDegree - 2) / q.leadingCoeff ∧
      (∑ i, (r i)⁻¹ ^ 2) = (q.coeff 1 / q.coeff 0) ^ 2 - 2 * q.coeff 2 / q.coeff 0 := by
  classical
  obtain ⟨r,hr⟩ := enumerate_split_real_roots q hs
  have hnz (i) : r i ≠ 0 := by
    intro h
    apply hzero
    have hmroot : r i ∈ q.roots := by
      rw [← hr]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    simpa only [IsRoot, coeff_zero_eq_eval_zero, h] using isRoot_of_mem_roots hmroot
  have hfac := split_real_root_factorization q hs r hr
  have hconst := hs.eval_eq_prod_roots 0
  rw [← hr, ← coeff_zero_eq_eval_zero] at hconst
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn,
    Function.comp_apply, zero_sub] at hconst
  refine ⟨r, hr, hnz, hconst, ?_, ?_⟩
  · have h := split_forward_sum_numerator q hs hm r hr
    have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun hq => hzero (by simp [hq]))
    field_simp [hlc]
    linarith only [h]
  · have factor (i) : (X - C (r i) : ℝ[X]) = C (-r i) * (1 - C (r i)⁻¹ * X) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ (hnz i)]
      simp [sub_eq_add_neg, add_comm]
    have hq : q = C (q.coeff 0) * ∏ i, (1 - C (r i)⁻¹ * X) := by
      calc q = _ := hfac
           _ = _ := by simp_rw [factor]; rw [prod_mul_distrib, ← map_prod, hconst, map_mul, mul_assoc]
    have h := scaled_product_moment univ (fun i => (r i)⁻¹) q (q.coeff 0) hq
    calc
      _ = (q.coeff 1^2 - 2*q.coeff 0*q.coeff 2) / q.coeff 0^2 :=
        (eq_div_iff (pow_ne_zero _ hzero)).mpr (by linarith only [h])
      _ = _ := by field_simp [hzero]

/-- The reciprocal-moment obstruction used for a degree-eight derivative slice. -/
theorem split_real_reciprocal_moment_bound (q : ℝ[X]) (hs : q.Splits)
    (hm : 2 ≤ q.natDegree) (hzero : q.coeff 0 ≠ 0) :
    (q.natDegree : ℝ) ^ 2 ≤
      ((q.coeff (q.natDegree - 1) / q.leadingCoeff) ^ 2 -
        2 * q.coeff (q.natDegree - 2) / q.leadingCoeff) *
      ((q.coeff 1 / q.coeff 0) ^ 2 - 2 * q.coeff 2 / q.coeff 0) := by
  obtain ⟨r, _, hnz, _, h₂, hneg⟩ := split_real_root_moments q hs hm hzero
  rw [← h₂, ← hneg]
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ r (fun i => (r i)⁻¹)
  simpa only [mul_inv_cancel₀ (hnz _), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using h

/-- A polynomial with more than degree minus two distinct real roots splits. -/
theorem real_root_count_add_two_le_of_not_splits (q : ℝ[X]) (hs : ¬q.Splits) :
    q.roots.toFinset.card + 2 ≤ q.natDegree := by
  classical
  obtain ⟨g, he, hd, _⟩ := q.exists_prod_multiset_X_sub_C_mul
  have hg : 2 ≤ g.natDegree := by
    by_contra! hh
    apply hs
    rw [← he]
    apply Splits.mul _ (Splits.of_natDegree_le_one (by omega))
    apply Splits.multisetProd
    intro f hf
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hf
    exact Splits.X_sub_C _
  have := Multiset.toFinset_card_le q.roots
  omega

end EHP




noncomputable section

open Polynomial Finset

namespace EHP

private theorem inverse_moment_upper (q : ℝ[X]) {D A B : ℝ} (hD : 0 < D)
    (hd : D ≤ |q.coeff 0|) (ha : |q.coeff 1| ≤ A) (hb : 2 * |q.coeff 2| ≤ B) :
    (q.coeff 1 / q.coeff 0)^2 - 2 * q.coeff 2 / q.coeff 0 ≤ (A/D)^2 + B/D := by
  have hzero := hD.trans_le hd
  have h1 : |q.coeff 1 / q.coeff 0| ≤ A/D := by
    rw [abs_div]
    exact div_le_div₀ ((abs_nonneg _).trans ha) ha hD hd
  have h2 : -(2 * q.coeff 2 / q.coeff 0) ≤ B/D := by
    apply (neg_le_abs _).trans
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact div_le_div₀ ((mul_nonneg (by norm_num) (abs_nonneg _)).trans hb) hb hD hd
  have hp := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at hp
  linarith only [hp, h2]

/-- A coefficient test for the presence of a nonreal conjugate pair. D bounds
the absolute constant term from below, and T bounds the direct second moment. -/
theorem not_splits_of_reciprocal_moment_test (q : ℝ[X]) (hm : 2 ≤ q.natDegree)
    (D A B T : ℝ) (hD : 0 < D) (hd : D ≤ |q.coeff 0|)
    (ha : |q.coeff 1| ≤ A) (hb : 2 * |q.coeff 2| ≤ B) (hT : 0 ≤ T)
    (htop : (q.coeff (q.natDegree-1) / q.leadingCoeff)^2 -
      2 * q.coeff (q.natDegree-2) / q.leadingCoeff ≤ T)
    (htest : T * (A^2 + D*B) < (q.natDegree : ℝ)^2 * D^2) : ¬q.Splits := by
  intro hs
  have hzero := abs_pos.mp (hD.trans_le hd)
  obtain ⟨r, _, _, _, _, he⟩ := split_real_root_moments q hs hm hzero
  have hnn : 0 ≤ (q.coeff 1 / q.coeff 0)^2 - 2 * q.coeff 2 / q.coeff 0 := by
    rw [← he]
    positivity
  have h := (split_real_reciprocal_moment_bound q hs hm hzero).trans
    (mul_le_mul htop (inverse_moment_upper q hD hd ha hb) hnn hT)
  have heq : T * ((A/D)^2 + B/D) = T * (A^2 + D*B) / D^2 := by
    field_simp
  rw [heq] at h
  exact (not_lt_of_ge ((le_div_iff₀ (sq_pos_of_pos hD)).mp h)) htest

/-- The product of the squared reciprocal roots equals the square of the
ratio of the leading and constant coefficients. Their arithmetic mean gives
a second obstruction, independent of the two highest subleading coefficients. -/
theorem split_real_reciprocal_product_bound (q : ℝ[X]) (hs : q.Splits)
    (hm : 2 ≤ q.natDegree) (hzero : q.coeff 0 ≠ 0) :
    (q.natDegree : ℝ)^q.natDegree * (q.leadingCoeff / q.coeff 0)^2 ≤
      ((q.coeff 1 / q.coeff 0)^2 - 2*q.coeff 2 / q.coeff 0)^q.natDegree := by
  classical
  obtain ⟨r, _, hnz, hconst, _, hsecond⟩ := split_real_root_moments q hs hm hzero
  have hdeg : 0 < q.natDegree := by omega
  have hdeg' : (0:ℝ) < q.natDegree := by exact_mod_cast hdeg
  have hp : ∏ i, (r i)⁻¹ ^ 2 = (q.leadingCoeff / q.coeff 0)^2 := by
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero _ hzero)).mpr
    calc (∏ i, (r i)⁻¹ ^ 2) * q.coeff 0^2 =
        q.leadingCoeff^2 * ((∏ i, (r i)⁻¹ ^ 2) * ∏ i, (-r i)^2) := by
          simp only [hconst, mul_pow, prod_pow]
          ring
      _ = _ := by
        rw [← prod_mul_distrib]
        simp only [neg_sq, ←mul_pow, inv_mul_cancel₀ (hnz _), one_pow, prod_const_one, mul_one]
  have h := Real.geom_mean_le_arith_mean univ (fun _ : Fin q.natDegree => (1:ℝ))
    (fun i => (r i)⁻¹ ^ 2) (fun _ _ => zero_le_one) (by simpa using hdeg')
    (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have hpow := pow_le_pow_left₀
    (Real.rpow_nonneg (prod_nonneg (fun _ _ => sq_nonneg _)) _) h q.natDegree
  rw [Real.rpow_inv_natCast_pow (prod_nonneg (fun _ _ => sq_nonneg _)) hdeg.ne',
    div_pow] at hpow
  rw [← hp, ← hsecond, mul_comm]
  exact (le_div_iff₀ (pow_pos hdeg' _)).mp hpow

end EHP




noncomputable section

open Polynomial

namespace EHP

/-- An interval version of the reciprocal-root product test. After multiplying
by the absolute constant term to the power of the degree, the left-hand
side increases and the upper bound on the right decreases with that term. -/
theorem not_splits_of_reciprocal_product_test (q : ℝ[X]) (hm : 2 ≤ q.natDegree)
    {X D A B : ℝ} (hX : 0 ≤ X) (hl : X ≤ |q.leadingCoeff|) (hD : 0 < D)
    (hd : D ≤ |q.coeff 0|) (ha : |q.coeff 1| ≤ A) (hb : 2*|q.coeff 2| ≤ B)
    (htest : (A^2/D+B)^q.natDegree <
      (q.natDegree : ℝ)^q.natDegree * X^2 * D^(q.natDegree-2)) :
    ¬ q.Splits := by
  intro hs
  let s := |q.coeff 0|
  let v := (q.coeff 1/q.coeff 0)^2 - 2*q.coeff 2/q.coeff 0
  have hpos : 0 < s := hD.trans_le hd
  have hz := abs_pos.mp hpos
  have hprod := split_real_reciprocal_product_bound q hs hm hz
  change _ ≤ v^q.natDegree at hprod
  obtain ⟨r, _, _, _, _, hv⟩ := split_real_root_moments q hs hm hz
  have hnn : 0 ≤ v := by dsimp [v]; rw [←hv]; positivity
  have hsquare : (q.coeff 0)^2 = s^2 := (sq_abs _).symm
  have hratio : (q.leadingCoeff/q.coeff 0)^2 * s^2 = |q.leadingCoeff|^2 := by
    rw [div_pow, ←hsquare, sq_abs, div_mul_cancel₀ _ (pow_ne_zero _ hz)]
  have hmain : (q.natDegree:ℝ)^q.natDegree * |q.leadingCoeff|^2 * s^(q.natDegree-2)
        ≤ (s*v)^q.natDegree := by
    calc
      _ = ((q.natDegree:ℝ)^q.natDegree * (q.leadingCoeff/q.coeff 0)^2) *
          (s^(q.natDegree-2)*s^2) := by rw [←hratio]; ring
      _ = ((q.natDegree:ℝ)^q.natDegree * (q.leadingCoeff/q.coeff 0)^2) * s^q.natDegree := by
        rw [←pow_add, Nat.sub_add_cancel hm]
      _ ≤ _ := by rw [mul_pow, mul_comm (s^q.natDegree)]; gcongr
  have h1 : s*(q.coeff 1/q.coeff 0)^2 = |q.coeff 1|^2/s := by
    rw [div_pow, hsquare, sq_abs]
    field_simp [hpos.ne'] <;> simp only [s, sq_abs] <;> ring
  have h2 : s* (-(2*q.coeff 2/q.coeff 0)) ≤ 2*|q.coeff 2| := by
    calc
      _ ≤ s*|2*q.coeff 2/q.coeff 0| := mul_le_mul_of_nonneg_left (neg_le_abs _) hpos.le
      _ = _ := by rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
                  change s * (2*|q.coeff 2|/s) = _; field_simp
  have hbound : s*v ≤ A^2/D+B := by
    dsimp only [v]
    rw [sub_eq_add_neg, mul_add, h1]
    exact add_le_add (div_le_div₀ (sq_nonneg A)
      (pow_le_pow_left₀ (abs_nonneg _) ha 2) hD hd) (h2.trans hb)
  have hex := pow_le_pow_left₀ (mul_nonneg hpos.le hnn) hbound q.natDegree
  have hlower : (q.natDegree:ℝ)^q.natDegree * X^2 * D^(q.natDegree-2) ≤
      (q.natDegree:ℝ)^q.natDegree * |q.leadingCoeff|^2 * s^(q.natDegree-2) := by
    gcongr
  exact (not_lt_of_ge (hlower.trans (hmain.trans hex))) htest

end EHP






noncomputable section

open Polynomial Complex Finset

namespace EHP

/-- Before shifting the height, rotate the source and differentiate. -/
def rotatedFirstDerivative (p : ℂ[X]) (u : ℂ) : ℂ[X] :=
  C (((p.natDegree : ℝ)⁻¹ : ℝ) : ℂ) * (p.comp (C u * X)).derivative

theorem rotatedFirstDerivative_coeff (p : ℂ[X]) (u : ℂ) (j : ℕ) :
    (rotatedFirstDerivative p u).coeff j =
      ((j+1:ℕ):ℂ) / (p.natDegree:ℂ) * p.coeff (j+1) * u^(j+1) := by
  simp only [rotatedFirstDerivative, coeff_C_mul, coeff_derivative, comp_C_mul_X_coeff,
    Complex.ofReal_inv, Complex.ofReal_natCast, Nat.cast_add, Nat.cast_one]
  ring

theorem rotatedFirstDerivative_natDegree_le (p : ℂ[X]) (u : ℂ) :
    (rotatedFirstDerivative p u).natDegree ≤ p.natDegree-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [rotatedFirstDerivative_coeff, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j+1)]
  ring

theorem normalizedSliceDerivative_coeff_hasse (p : ℂ[X]) (u : ℂ) (h : ℝ) (j : ℕ) :
    (normalizedSliceDerivative p u h).coeff j =
      ((hasseDeriv j (rotatedFirstDerivative p u)).eval ((h:ℂ)*I)).im := by
  let v := (h:ℂ)*I
  have hS : realSlice p u h = imaginaryPart ((p.comp (C u*X)).comp (X+C v)) := by
    rw [realSlice, comp_assoc, mul_comp, C_comp, X_comp, mul_add, ← C_mul]
    simp [v, mul_assoc]
  rw [←taylor_coeff, taylor_apply, rotatedFirstDerivative, mul_comp, C_comp,
    ←imaginaryPart_coeff, imaginaryPart_C_ofReal_mul, normalizedSliceDerivative, hS,
    imaginaryPart_derivative, derivative_comp]
  simp [v]

theorem normalizedSliceDerivative_coeff_sum (p : ℂ[X]) (u : ℂ) (h : ℝ) (j M : ℕ)
    (hM : p.natDegree ≤ j+M+1) :
    (normalizedSliceDerivative p u h).coeff j =
      (∑ l ∈ range (M+1), (((l+j).choose j : ℂ) *
        (rotatedFirstDerivative p u).coeff (l+j)) * ((h:ℂ)*I)^l).im := by
  have hdeg := natDegree_hasseDeriv_le (rotatedFirstDerivative p u) j
  have hrot := rotatedFirstDerivative_natDegree_le p u
  rw [normalizedSliceDerivative_coeff_hasse, Polynomial.eval_eq_sum_range' (by omega :
    (hasseDeriv j (rotatedFirstDerivative p u)).natDegree < M+1)]
  simp only [hasseDeriv_coeff]

/-- Uniform error in a Taylor coefficient of the normalized derivative slice
over the full interval of heights, with arbitrary complex source coefficients. -/
theorem hasse_eval_tail_bound (P : ℂ[X]) (k j : ℕ) (hp : P.natDegree<k) (hj : j<k)
    (H : ℝ) (w : ℂ) (hw : ‖w‖≤H) (B : ℕ → ℝ)
    (hB : ∀ t, j<t → t<k → ‖P.coeff t‖≤B t) :
    ‖(hasseDeriv j P).eval w-P.coeff j‖ ≤
      ∑ l∈range (k-1-j), ((l+1+j).choose j:ℝ)*B (l+1+j)*H^(l+1) := by
  let b := k-1-j
  have hn : (hasseDeriv j P).natDegree < b+1 :=
    (natDegree_hasseDeriv_le P j).trans_lt (by dsimp [b]; omega)
  rw [Polynomial.eval_eq_sum_range' hn w,sum_range_succ']
  simp only [hasseDeriv_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,
    mul_one,add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro l hl
  have ht := hB (l+1+j) (by omega) (by have := mem_range.mp hl; dsimp [b] at this; omega)
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  have hpos := (norm_nonneg _).trans ht
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) hw _) (pow_nonneg (norm_nonneg _) _) (by positivity)


 theorem normalizedSliceDerivative_coeff_error (p : ℂ[X]) (u : ℂ) (h H : ℝ)
    (hh : |h| ≤ H) (j : ℕ) (hj : j < p.natDegree) (B : ℕ → ℝ)
    (hB : ∀ t, j < t → t < p.natDegree → ‖(rotatedFirstDerivative p u).coeff t‖ ≤ B t) :
    |(normalizedSliceDerivative p u h).coeff j - ((rotatedFirstDerivative p u).coeff j).im| ≤
      ∑ l ∈ range (p.natDegree-1-j), ((l+1+j).choose j : ℝ) * B (l+1+j) * H^(l+1) := by
  have hrot := rotatedFirstDerivative_natDegree_le p u
  have harg : ‖(h:ℂ)*I‖ ≤ H := by simpa only [norm_mul, norm_I, mul_one, norm_real,
    Real.norm_eq_abs] using hh
  rw [normalizedSliceDerivative_coeff_hasse, ←Complex.sub_im]
  exact (abs_im_le_norm _).trans
    (hasse_eval_tail_bound _ p.natDegree j (by omega) hj H _ harg B hB)

end EHP





noncomputable section

open Polynomial Complex Finset

namespace EHP

/-- Three exact coefficients at the upper end of the normalized nonic slice. -/
theorem nonic_derivative_slice_top (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 9)
    (hc : IsCentered p) (u : ℂ) (h : ℝ) :
    let q := normalizedSliceDerivative p u h
    q.coeff 8 = (u^9).im ∧ q.coeff 7 = 8*h*(u^9).re ∧
      q.coeff 6 = -28*h^2*(u^9).im + (7/9:ℝ)*(p.coeff 7*u^7).im := by
  have hc₈ : p.coeff 8 = 0 := by simpa [IsCentered, hd] using hc
  have hc₉ : p.coeff 9 = 1 := hd ▸ hp.coeff_natDegree
  let G := rotatedFirstDerivative p u
  have h₆ : G.coeff 6 = (7/9:ℂ)*(p.coeff 7*u^7) := by
    dsimp only [G]; rw [rotatedFirstDerivative_coeff, hd]; norm_num <;> ring
  have h₇ : G.coeff 7 = 0 := by
    dsimp only [G]; rw [rotatedFirstDerivative_coeff, hd]; norm_num [hc₈]
  have h₈ : G.coeff 8 = u^9 := by
    dsimp only [G]; rw [rotatedFirstDerivative_coeff, hd]; norm_num [hc₉]
  have ht := normalizedSliceDerivative_coeff_sum p u h 8 0 (by omega)
  have hs := normalizedSliceDerivative_coeff_sum p u h 7 1 (by omega)
  have hf := normalizedSliceDerivative_coeff_sum p u h 6 2 (by omega)
  change (normalizedSliceDerivative p u h).coeff _ =
    (∑ l ∈ range _, (((l+_).choose _ : ℂ)*G.coeff (l+_))*((h:ℂ)*I)^l).im at ht hs hf
  norm_num [sum_range_succ, Nat.choose, h₆, h₇, h₈, Complex.mul_im, Complex.mul_re,
    Complex.I_sq, mul_pow, Complex.add_im] at ht hs hf
  refine ⟨ht, by rw [hs]; ring, ?_⟩
  rw [hf, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  ring

/-- Bound for the direct second Newton sum. The two height-squared terms
combine before replacing the two trigonometric factors by their bounds. -/
theorem nonic_slice_direct_moment (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 9)
    (hc : IsCentered p) (u : ℂ) (hu : ‖u‖ = 1) (h H X M : ℝ)
    (hh : |h| ≤ H) (hx : 0 < X) (hX : X ≤ |(u^9).im|) (hM : ‖p.coeff 7‖ ≤ M) :
    let q := normalizedSliceDerivative p u h
    q.natDegree = 8 ∧
    (q.coeff 7 / q.leadingCoeff)^2 - 2*q.coeff 6 / q.leadingCoeff ≤
      8*H^2*(8/X^2-1) + 2*(7/9:ℝ)*M/X := by
  let q := normalizedSliceDerivative p u h
  obtain ⟨h8,h7,h6⟩ := nonic_derivative_slice_top p hp hd hc u h
  change q.coeff 8 = _ at h8
  change q.coeff 7 = _ at h7
  change q.coeff 6 = _ at h6
  have hsin := hx.trans_le hX
  have hi : (u^9).im ≠ 0 := abs_pos.mp hsin
  have hder := Polynomial.natDegree_iterate_derivative (realSlice p u h) 1
  rw [Function.iterate_one] at hder
  have hdeg := realSlice_natDegree_le p u h
  have hdegq : q.natDegree = 8 := le_antisymm
    ((natDegree_C_mul_le _ _).trans (by omega))
    (le_natDegree_of_ne_zero (h8 ▸ hi))
  have hlc : q.leadingCoeff = (u^9).im := by rwa [leadingCoeff, hdegq]
  refine ⟨hdegq, ?_⟩
  have hnorm : (u^9).re^2 + (u^9).im^2 = 1 := by
    have he := Complex.sq_norm_sub_sq_im (u ^ 9)
    rw [norm_pow, hu, one_pow, one_pow] at he
    linarith only [he]
  have hX₁ : X ≤ 1 := hX.trans ((abs_im_le_norm _).trans (by rw [norm_pow, hu, one_pow]))
  have ht : 0 ≤ 8/X^2-1 := by
    have := pow_le_pow_left₀ hx.le hX₁ 2
    apply sub_nonneg.mpr
    apply (le_div_iff₀ (sq_pos_of_pos hx)).mpr
    linarith
  have hrs : 8 / (u^9).im^2-1 ≤ 8/X^2-1 := by
    apply sub_le_sub_right
    apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hx)
    simpa only [sq_abs] using pow_le_pow_left₀ hx.le hX 2
  have hheight : h^2 ≤ H^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hheightbound :
      8*h^2*(8/(u^9).im^2-1) ≤ 8*H^2*(8/X^2-1) :=
    (mul_le_mul_of_nonneg_left hrs (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hheight]) ht)
  have hcim : |(p.coeff 7*u^7).im| ≤ M :=
    (abs_im_le_norm _).trans (by simpa only [norm_mul, norm_pow, hu, one_pow, mul_one] using hM)
  have hlin : -((p.coeff 7*u^7).im/(u^9).im) ≤ M/X := by
    apply (neg_le_abs _).trans
    rw [abs_div]
    exact div_le_div₀ ((abs_nonneg _).trans hcim) hcim hx hX
  change (q.coeff 7 / q.leadingCoeff)^2 - 2*q.coeff 6 / q.leadingCoeff ≤ _
  rw [hlc, h7, h6]
  calc
    _ = 8*h^2*(8/(u^9).im^2-1) + (2*(7/9:ℝ))*(-((p.coeff 7*u^7).im/(u^9).im)) := by
      have hre : (u^9).re^2 = 1-(u^9).im^2 := by linarith only [hnorm]
      rw [div_pow, mul_pow, hre]
      field_simp [hi] <;> ring
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact add_le_add hheightbound (mul_le_mul_of_nonneg_left hlin (by norm_num))

end EHP






open Finset
namespace EHP

/-- Error from translating a polynomial of degree at most m by a height of
absolute value at most H, when B bounds the unshifted coefficients. -/
def sliceHeightTail {K : Type*} [Semiring K] (m j : ℕ) (B : ℕ → K) (H : K) : K :=
  ∑ l ∈ range (m-j), ((l+1+j).choose j : K)*B (l+1+j)*H^(l+1)

/-- Bounds for the coefficients of the rotated first derivative divided by the degree. -/
def derivativeSliceCaps {K : Type*} [Field K] (m : ℕ) (caps : ℕ → K) (j : ℕ) : K :=
  ((j+1 : ℕ) : K) / ((m+1 : ℕ) : K) * caps (j+1)

/-- The reciprocal-root product test on the full height interval of radius H.
The degree of the derivative is m. X and S bound the two imaginary parts below. -/
def sliceProductTest {K : Type*} [Field K] [LinearOrder K] (m : ℕ)
    (caps : ℕ → K) (H X S : K) : Prop :=
  let B := derivativeSliceCaps m caps
  let D := S/((m+1 : ℕ) : K) - sliceHeightTail m 0 B H
  let A := B 1 + sliceHeightTail m 1 B H
  let Z := 2*(B 2 + sliceHeightTail m 2 B H)
  0 < X ∧ 0 < D ∧ (A^2/D+Z)^m < (m:K)^m*X^2*D^(m-2)

end EHP






noncomputable section
open Polynomial Complex Finset
namespace EHP



theorem derivative_slice_coefficient_bounds (p : ℂ[X]) (hp : p.Monic) (m : ℕ) (hm : 2 ≤ m)
    (hd : p.natDegree = m+1) (u : ℂ) (hu : ‖u‖ = 1) (h H X S : ℝ) (hh : |h| ≤ H)
    (caps : ℕ → ℝ) (hcap : ∀ j, 2 ≤ j → j ≤ m+1 → ‖p.coeff j‖ ≤ caps j)
    (hX : X ≤ |(u^(m+1)).im|) (hS : S ≤ |(p.coeff 1*u).im|)
    (hXpos : 0 < X) :
    let B := derivativeSliceCaps m caps
    let q := normalizedSliceDerivative p u h
    q.natDegree=m ∧ X≤|q.leadingCoeff| ∧
    S/((m+1:ℕ):ℝ)-sliceHeightTail m 0 B H≤|q.coeff 0| ∧
    |q.coeff 1|≤B 1+sliceHeightTail m 1 B H ∧
    2*|q.coeff 2|≤2*(B 2+sliceHeightTail m 2 B H) ∧
    ∀ j, 0<j → j ≤ m → ‖(rotatedFirstDerivative p u).coeff j‖≤B j := by
  let B := derivativeSliceCaps m caps
  let G := rotatedFirstDerivative p u
  let q := normalizedSliceDerivative p u h
  let D := S/((m+1 : ℕ):ℝ)-sliceHeightTail m 0 B H
  have hden : (0:ℝ) < ((m+1:ℕ):ℝ) := by positivity
  have hmon : p.coeff (m+1) = 1 := hd ▸ hp.coeff_natDegree
  have hGm : G.coeff m = u^(m+1) := by
    dsimp only [G]
    rw [rotatedFirstDerivative_coeff,hd,hmon,div_self (by exact_mod_cast Nat.succ_ne_zero m)]
    simp
  have htop : q.coeff m = (u^(m+1)).im := by
    have he := normalizedSliceDerivative_coeff_sum p u h m 0 (by omega)
    change q.coeff m = (∑ l ∈ range (0+1), (((l+m).choose m:ℂ) * G.coeff (l+m))*((h:ℂ)*I)^l).im at he
    simpa only [zero_add,sum_range_one,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,mul_one,hGm] using he
  have hdeg : q.natDegree = m := by
    have he := Polynomial.natDegree_iterate_derivative (realSlice p u h) 1
    rw [Function.iterate_one] at he
    have hr := realSlice_natDegree_le p u h
    exact le_antisymm ((natDegree_C_mul_le _ _).trans (by omega))
      (le_natDegree_of_ne_zero (htop ▸ abs_pos.mp (hXpos.trans_le hX)))
  have hl : X ≤ |q.leadingCoeff| := by rwa [leadingCoeff,hdeg,htop]
  have hB (j : ℕ) (hj : 0 < j) (hj' : j ≤ m) : ‖G.coeff j‖ ≤ B j := by
    dsimp only [G,B,derivativeSliceCaps]
    rw [rotatedFirstDerivative_coeff,hd,norm_mul,norm_mul,norm_pow,hu,one_pow,mul_one,
      norm_div,Complex.norm_natCast,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hcap _ (by omega) (by omega)) (by positivity)
  have err (j : ℕ) (hj : j ≤ m) :
      |q.coeff j - (G.coeff j).im| ≤ sliceHeightTail m j B H := by
    simpa only [hd,Nat.add_one_sub_one,sliceHeightTail] using
      normalizedSliceDerivative_coeff_error p u h H hh j (by omega) B
        (fun t h₁ h₂ => hB t (by omega) (by omega))
  have hupp (j : ℕ) (hj : 0 < j) (hj' : j ≤ m) :
      |q.coeff j| ≤ B j + sliceHeightTail m j B H := by
    calc
      _ = |(G.coeff j).im + (q.coeff j-(G.coeff j).im)| := by rw [add_sub_cancel]
      _ ≤ _ := (abs_add_le ..).trans (add_le_add ((abs_im_le_norm _).trans (hB j hj hj')) (err j hj'))
  have hG₀ : (G.coeff 0).im = (p.coeff 1*u).im/((m+1 : ℕ):ℝ) := by
    dsimp only [G]
    rw [rotatedFirstDerivative_coeff,hd]
    push_cast
    simp only [one_div,pow_one]
    rw [mul_assoc, ← Complex.ofReal_one, ← Complex.ofReal_natCast m, ← Complex.ofReal_add,
      ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hd₀ : D ≤ |q.coeff 0| := by
    have h := (abs_sub_abs_le_abs_sub (G.coeff 0).im (q.coeff 0)).trans
      (by simpa only [abs_sub_comm (G.coeff 0).im (q.coeff 0)] using err 0 (Nat.zero_le _))
    rw [hG₀,abs_div,abs_of_pos hden] at h
    dsimp only [D]
    linarith only [h, div_le_div_of_nonneg_right hS hden.le]
  exact ⟨hdeg,hl,hd₀,hupp 1 (by decide) (by omega),
    mul_le_mul_of_nonneg_left (hupp 2 (by decide) hm) (by norm_num),hB⟩

theorem nonsplit_of_sliceProductTest (p : ℂ[X]) (hp : p.Monic) (m : ℕ) (hm : 2 ≤ m)
    (hd : p.natDegree = m+1) (u : ℂ) (hu : ‖u‖ = 1) (h H X S : ℝ) (hh : |h| ≤ H)
    (caps : ℕ → ℝ) (hcap : ∀ j, 2 ≤ j → j ≤ m+1 → ‖p.coeff j‖ ≤ caps j)
    (hX : X ≤ |(u^(m+1)).im|) (hS : S ≤ |(p.coeff 1*u).im|)
    (ht : sliceProductTest m caps H X S) : ¬(normalizedSliceDerivative p u h).Splits := by
  obtain ⟨hXpos,hD,htest⟩ := ht
  obtain ⟨hdeg,hl,hd₀,ha,hz,_⟩ := derivative_slice_coefficient_bounds p hp m hm hd
    u hu h H X S hh caps hcap hX hS hXpos
  apply not_splits_of_reciprocal_product_test _ (by omega) hXpos.le hl hD hd₀ ha hz
  simpa only [hdeg] using htest

theorem sliceProductTest_cast (m : ℕ) (caps : ℕ → ℚ) (H X S : ℚ)
    (ht : sliceProductTest m caps H X S) :
    sliceProductTest m (fun j => (caps j:ℝ)) (H:ℝ) (X:ℝ) (S:ℝ) := by
  have hc : (fun j => ((derivativeSliceCaps m caps j : ℚ) : ℝ)) =
      derivativeSliceCaps m (fun j => (caps j:ℝ)) := by
    funext j
    simp [derivativeSliceCaps]
  have hf (B : ℕ → ℚ) (j : ℕ) :
      ((sliceHeightTail m j B H:ℚ):ℝ) = sliceHeightTail m j (fun k => (B k:ℝ)) (H:ℝ) := by
    simp [sliceHeightTail,Rat.cast_sum]
  unfold sliceProductTest at ht ⊢
  dsimp only at ht ⊢
  rw [←hc]
  simp only [←hf]
  obtain ⟨hx,hd,he⟩ := ht
  refine ⟨by exact_mod_cast hx, by exact_mod_cast hd, ?_⟩
  have h := (Rat.cast_lt (K:=ℝ)).mpr he
  push_cast at h ⊢
  exact h

end EHP






noncomputable section

open Polynomial Complex Finset

namespace EHP



def nonicDerivativeCaps {K : Type*} [Field K] (caps : ℕ → K) (j : ℕ) : K :=
  (((j+1:ℕ):K)/9)*caps (j+1)

/-- X bounds |Im(u^9)| below, and S bounds |Im(c₁u)| below. Each alternative
is a sufficient test on the whole closed strip of heights. -/
def nonicStripTest {K : Type*} [Field K] [LinearOrder K]
    (caps : ℕ → K) (H X S : K) : Prop :=
  let B := nonicDerivativeCaps caps
  let D := S/9-sliceHeightTail 8 0 B H
  let A := B 1 + sliceHeightTail 8 1 B H
  let Z := 2*(B 2 + sliceHeightTail 8 2 B H)
  let T := 8*H^2*(8/X^2-1)+2*(7/9:K)*caps 7/X
  0 < X ∧ 0 < D ∧
    (T*(A^2+D*Z) < 64*D^2 ∨ (A^2/D+Z)^8 < (8:K)^8*X^2*D^6)

theorem nonic_derivative_slice_not_splits
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=9) (hc : IsCentered p)
    (u : ℂ) (hu : ‖u‖=1) (h H X S : ℝ) (hh : |h| ≤ H)
    (caps : ℕ → ℝ) (hcap : ∀ j, 2 ≤ j → j ≤ 9 → ‖p.coeff j‖ ≤ caps j)
    (hX : X ≤ |(u^9).im|) (hS : S ≤ |(p.coeff 1*u).im|)
    (hcheck : nonicStripTest caps H X S) :
    ¬(normalizedSliceDerivative p u h).Splits := by
  let B := nonicDerivativeCaps caps
  let D := S/9-sliceHeightTail 8 0 B H
  let A := B 1+sliceHeightTail 8 1 B H
  let Z := 2*(B 2+sliceHeightTail 8 2 B H)
  let T := 8*H^2*(8/X^2-1)+2*(7/9:ℝ)*caps 7/X
  let G := rotatedFirstDerivative p u
  let q := normalizedSliceDerivative p u h
  obtain ⟨hXpos, hD, htest⟩ := hcheck
  change 0 < D at hD
  change T*(A^2+D*Z) < 64*D^2 ∨ (A^2/D+Z)^8 < (8:ℝ)^8*X^2*D^6 at htest
  have hB (j : ℕ) (hj : 0 < j) (hjm : j < 9) : ‖G.coeff j‖ ≤ B j := by
    dsimp only [G, B, nonicDerivativeCaps]
    rw [rotatedFirstDerivative_coeff, hd, norm_mul, norm_mul, norm_pow, hu,
      one_pow, mul_one, norm_div]
    norm_num only [Complex.norm_natCast, Complex.norm_ofNat, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (hcap (j+1) (by omega) (by omega)) (by positivity)
  have err (j : ℕ) (hj : j < 9) :
      |q.coeff j-(G.coeff j).im| ≤ sliceHeightTail 8 j B H := by
    simpa only [hd, sliceHeightTail] using
      normalizedSliceDerivative_coeff_error p u h H hh j (by omega) B
        (fun t ht htn => hB t (by omega) (by omega))
  have hupp (j : ℕ) (hj : 0 < j) (hj9 : j < 9) :
      |q.coeff j| ≤ B j+sliceHeightTail 8 j B H := by
    calc
      _ = |(G.coeff j).im + (q.coeff j-(G.coeff j).im)| := by rw [add_sub_cancel]
      _ ≤ _ := (abs_add_le ..).trans (add_le_add ((abs_im_le_norm _).trans (hB j hj hj9)) (err j hj9))
  have hG₀ : (G.coeff 0).im = (p.coeff 1*u).im/9 := by
    dsimp only [G]; rw [rotatedFirstDerivative_coeff, hd]
    norm_num [Complex.mul_im, Complex.mul_re]; ring
  have hlower : D ≤ |q.coeff 0| := by
    have hg : |(G.coeff 0).im| ≤ |q.coeff 0| + sliceHeightTail 8 0 B H := by
      calc
        _ = |q.coeff 0 + ((G.coeff 0).im-q.coeff 0)| := by rw [add_sub_cancel]
        _ ≤ |q.coeff 0| + |(G.coeff 0).im-q.coeff 0| := abs_add_le ..
        _ ≤ _ := by
          rw [abs_sub_comm (G.coeff 0).im (q.coeff 0)]
          exact add_le_add le_rfl (err 0 (by decide))
    rw [hG₀, abs_div, abs_of_pos (by norm_num : (0:ℝ)<9)] at hg
    dsimp [D]
    linarith only [hS, hg]
  have ha : |q.coeff 1| ≤ A := hupp 1 (by decide) (by decide)
  have hz : 2*|q.coeff 2| ≤ Z := mul_le_mul_of_nonneg_left (hupp 2 (by decide) (by decide)) (by norm_num)
  have hM := hcap 7 (by decide) (by decide)
  obtain ⟨hq, htop⟩ := nonic_slice_direct_moment p hp hd hc u hu h H X (caps 7)
    hh hXpos hX hM
  change q.natDegree=8 at hq
  change (q.coeff 7/q.leadingCoeff)^2-2*q.coeff 6/q.leadingCoeff ≤ T at htop
  rcases htest with ht|ht
  · have hX₁ := hX.trans ((abs_im_le_norm _).trans (by rw [norm_pow, hu, one_pow]))
    have hposT : 0 ≤ T := by
      have he : X^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ hXpos.le hX₁ 2
      have hp₁ : 0 ≤ 8/X^2-1 := by
        apply sub_nonneg.mpr; apply (le_div_iff₀ (sq_pos_of_pos hXpos)).mpr; linarith only [he]
      have hM₀ := (norm_nonneg _).trans hM
      dsimp only [T]; positivity
    apply not_splits_of_reciprocal_moment_test q (by omega) D A Z T hD hlower ha hz hposT
    · simpa only [hq] using htop
    · norm_num [hq] <;> exact ht
  · have lead := (nonic_derivative_slice_top p hp hd hc u h).1
    have hl : X ≤ |q.leadingCoeff| := by
      change q.coeff 8 = _ at lead
      rwa [leadingCoeff, hq, lead]
    apply not_splits_of_reciprocal_product_test q (by omega) hXpos.le hl hD hlower ha hz
    simpa only [hq, Nat.cast_ofNat] using ht

end EHP




namespace EHP.Certificates

/-- Distance, in mesh units, of a closed cell to the nearest multiple
of N. Cells crossing a multiple automatically have margin zero. -/
def stripAngleMargin (N start width : ℕ) : ℕ :=
  min (start % N) (N - start % N - width)

/-- Rational lower bound on the absolute sine at distance at least d/N,
measured in multiples of pi, from the integers. -/
def stripSineLower (N d : ℕ) : ℚ :=
  let t := (d:ℚ)/N
  max (2*t) (3*t-(3*t)^3/6)

end EHP.Certificates







namespace EHP.Certificates



theorem stripSineLower_nonneg (N d : ℕ) : 0 ≤ stripSineLower N d :=
  (by positivity : 0 ≤ 2*((d:ℚ)/N)).trans (le_max_left ..)

private theorem sine_margin {x t : ℝ} (ht : 0 ≤ t)
    (hlo : Real.pi*t ≤ x) (hhi : x ≤ Real.pi-Real.pi*t) :
    max (2*t) (3*t-(3*t)^3/6) ≤ |Real.sin x| := by
  let y := min x (Real.pi-x)
  have hmin : Real.pi*t ≤ y := le_min hlo (by linarith)
  have hy0 : 0 ≤ y := (mul_nonneg Real.pi_pos.le ht).trans hmin
  have hyπ : y ≤ Real.pi/2 := by
    rcases le_total x (Real.pi/2) with h|h
    · exact (min_le_left ..).trans h
    · exact (min_le_right ..).trans (by linarith)
  have hsin : Real.sin y = Real.sin x := by
    rcases le_total x (Real.pi-x) with h|h
    · simp only [y,min_eq_left h]
    · simp only [y,min_eq_right h,Real.sin_pi_sub]
  rw [←hsin, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith only [hyπ,Real.pi_pos]))]
  refine max_le ?_ ?_
  · apply le_trans _ (Real.mul_le_sin hy0 hyπ)
    have := mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ 2/Real.pi)
    convert this using 1 <;> field_simp <;> ring
  · have h3 : 3*t ≤ y := (mul_le_mul_of_nonneg_right Real.pi_gt_three.le ht).trans hmin
    exact (Real.sin_ge_sub_cube (mul_nonneg (by norm_num) ht)).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht,Real.pi_pos]) hyπ h3)

/-- Uniform on the entire closed cell, including intervals containing a
multiple of pi. Both inequalities use the same angular origin. -/
theorem stripSineLower_le {N start width d : ℕ} (hN : 0 < N)
    (hd : d ≤ stripAngleMargin N start width) (θ : ℝ)
    (hlo : start*(Real.pi/(N:ℝ)) ≤ θ)
    (hhi : θ ≤ (start+width:ℕ)*(Real.pi/(N:ℝ))) :
    (stripSineLower N d : ℝ) ≤ |Real.sin θ| := by
  by_cases hd0 : d=0
  · simp [hd0,stripSineLower, abs_nonneg]
  have hNat := Nat.mod_add_div start N
  have hr := Nat.mod_lt start hN
  have h₁ := hd.trans (min_le_left (start%N) (N-start%N-width))
  have h₂ := hd.trans (min_le_right (start%N) (N-start%N-width))
  have hsum : d + start%N + width ≤ N := by omega
  have hlowNat : N*(start/N)+d ≤ start := by omega
  have hhighNat : start+width+d ≤ N*(start/N)+N := by omega
  let a := Real.pi/(N:ℝ)
  let k := start/N
  have ha : 0 < a := div_pos Real.pi_pos (by exact_mod_cast hN)
  have hNa : (N:ℝ)*a = Real.pi := by dsimp only [a]; field_simp
  have hk : (N*k:ℕ)*a = (k:ℝ)*Real.pi := by push_cast; rw [←hNa]; ring
  have h₃ := mul_le_mul_of_nonneg_right (show ((N*k+d:ℕ):ℝ) ≤ start by exact_mod_cast hlowNat) ha.le
  have h₄ := mul_le_mul_of_nonneg_right (show ((start+width+d:ℕ):ℝ) ≤ (N*k+N:ℕ) by exact_mod_cast hhighNat) ha.le
  simp only [Nat.cast_add, add_mul, hk, hNa] at h₃ h₄
  change (start:ℝ)*a ≤ θ at hlo
  change θ ≤ (start+width:ℕ)*a at hhi
  push_cast at hhi
  have he : Real.pi*((d:ℝ)/N) = d*a := by dsimp only [a]; ring
  have h := sine_margin (x := θ-(k:ℝ)*Real.pi) (t := (d:ℝ)/N) (by positivity)
    (by rw [he]; linarith only [h₃,hlo]) (by rw [he]; linarith only [h₄,hhi])
  have hperiod : |Real.sin θ| = |Real.sin (θ-(k:ℝ)*Real.pi)| := by
    have hx := Real.sin_add_nat_mul_pi (θ-(k:ℝ)*Real.pi) k
    rw [sub_add_cancel] at hx
    rw [hx,abs_mul,abs_pow]; norm_num
  rw [hperiod]
  simpa only [stripSineLower,Rat.cast_max,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_pow,
    Rat.cast_ofNat,Rat.cast_natCast] using h

end EHP.Certificates





namespace EHP.Certificates

def octicStripCaps : ℕ → ℚ
  | 1 => 271/500
  | 2 => 189772/1000000 | 3 => 67368/1000000 | 4 => 321133/1000000
  | 5 => 507656/1000000 | 6 => 778323/1000000
  | 8 => 1 | _ => 0

def octicGridX (i : ℕ) : ℕ := stripAngleMargin 32 i 1

def octicGridY (k i : ℕ) : ℕ := stripAngleMargin 256 (i+4*k) 5 / 2

theorem octicGridX_lt (i : ℕ) : octicGridX i < 16 := by
  have h := Nat.mod_lt i (by decide : 0 < 32)
  dsimp [octicGridX,stripAngleMargin]
  omega

theorem octicGridY_lt (k i : ℕ) : octicGridY k i < 65 := by
  have h := Nat.mod_lt (i+4*k) (by decide : 0 < 256)
  dsimp [octicGridY,stripAngleMargin]
  omega

/-- A positive numerator certifies the complete symmetric interval
of heights of radius b/512 on this angular cell. -/
def OcticGridHeight (x y b : ℕ) : Prop :=
  0 < b → sliceProductTest 7 octicStripCaps ((b:ℚ)/512)
    (stripSineLower 32 x) ((271/500)*stripSineLower 256 (2*y))

instance (x y b : ℕ) : Decidable (OcticGridHeight x y b) := by
  unfold OcticGridHeight sliceProductTest
  infer_instance

end EHP.Certificates






namespace EHP.Certificates

/-- The upper bounds apply to coefficients 2 through 7 of the original
nonic. The last two entries express centering and monicity. -/
def nonicStripCaps : ℕ → ℚ
  | 2 => 115/1000 | 3 => 20/1000 | 4 => 96/1000
  | 5 => 352/1000 | 6 => 600/1000 | 7 => 830/1000
  | 9 => 1 | _ => 0

def NonicGridHeight (caps : ℕ → ℚ) (linear : ℚ) (den x y b : ℕ) : Prop :=
  0 < b → nonicStripTest caps ((b:ℚ)/den)
    (stripSineLower 16 x) (linear*stripSineLower 144 (2*y))

instance (caps : ℕ → ℚ) (linear : ℚ) (den x y b : ℕ) :
    Decidable (NonicGridHeight caps linear den x y b) := by
  unfold NonicGridHeight nonicStripTest
  infer_instance

abbrev CheckedStripHeight := NonicGridHeight nonicStripCaps (1/3) 256

/-- Real coefficients of the Taylor error are the images of the exact
rational certificate coefficients. -/
private theorem cast_sliceHeightTail (B : ℕ → ℚ) (m j : ℕ) (H : ℚ) :
    ((sliceHeightTail m j B H : ℚ):ℝ) =
      sliceHeightTail m j (fun k => (B k : ℝ)) (H:ℝ) := by
  simp [sliceHeightTail, Rat.cast_sum]

theorem nonicStripTest_cast (caps : ℕ → ℚ) (H X S : ℚ) (ht : nonicStripTest caps H X S) :
    nonicStripTest (fun j => (caps j : ℝ)) (H:ℝ) (X:ℝ) (S:ℝ) := by
  have hc : (fun j => ((nonicDerivativeCaps caps j : ℚ):ℝ)) =
      nonicDerivativeCaps (fun j => (caps j : ℝ)) := by
    funext j
    simp [nonicDerivativeCaps]
  unfold nonicStripTest at ht ⊢
  dsimp only at ht ⊢
  rw [←hc]
  simp only [←cast_sliceHeightTail]
  obtain ⟨hx, hd, h₁ | h₂⟩ := ht
  · refine ⟨by exact_mod_cast hx, by exact_mod_cast hd, Or.inl ?_⟩
    have h := (Rat.cast_lt (K:=ℝ)).mpr h₁
    push_cast at h
    exact h
  · refine ⟨by exact_mod_cast hx, by exact_mod_cast hd, Or.inr ?_⟩
    have h := (Rat.cast_lt (K:=ℝ)).mpr h₂
    push_cast at h
    exact h

def stripGridX (i : ℕ) : ℕ := stripAngleMargin 16 i 1

def stripGridY (phase i : ℕ) : ℕ := stripAngleMargin 144 (i+4*phase) 5 / 2

theorem stripGridX_lt (i : ℕ) : stripGridX i < 8 := by
  have he := Nat.mod_lt i (by decide : 0 < 16)
  dsimp [stripGridX,stripAngleMargin]
  omega

theorem stripGridY_lt (k i : ℕ) : stripGridY k i < 37 := by
  have he := Nat.mod_lt (i+4*k) (by decide : 0 < 144)
  dsimp [stripGridY,stripAngleMargin]
  omega

end EHP.Certificates






noncomputable section

open Polynomial Complex Finset MeasureTheory
open scoped ENNReal

namespace EHP

theorem exists_absolute_sine_phase (z : ℂ) :
    ∃ γ ∈ Set.Icc (0:ℝ) Real.pi, ∀ θ : ℝ,
      |(z*Complex.exp ((θ:ℂ)*I)).im| = ‖z‖*|Real.sin (θ+γ)| := by
  have eqn (θ : ℝ) : |(z*Complex.exp ((θ:ℂ)*I)).im| = ‖z‖*|Real.sin (θ+z.arg)| := by
    have he : z*Complex.exp ((θ:ℂ)*I) =
        (‖z‖:ℂ)*Complex.exp (((θ+z.arg:ℝ):ℂ)*I) := by
      conv_lhs => lhs; rw [←Complex.norm_mul_exp_arg_mul_I z]
      rw [Complex.ofReal_add,add_mul,Complex.exp_add]
      ring
    rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.exp_ofReal_mul_I_im,abs_mul,abs_of_nonneg (norm_nonneg _)]
  by_cases hs : 0 ≤ z.arg
  · exact ⟨z.arg, ⟨hs,Complex.arg_le_pi z⟩, eqn⟩
  · refine ⟨z.arg+Real.pi, ⟨by linarith only [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
    intro θ
    rw [eqn, ←add_assoc θ, Real.sin_add_pi, abs_neg]

theorem exists_closed_strip_cell (N : ℕ) (hN : 0 < N) (a x : ℝ) (hx : 0 ≤ x)
    (ht : x ≤ (N:ℝ)*a) :
    ∃ i < N, (i:ℝ)*a ≤ x ∧ x ≤ (i+1:ℕ)*a := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : (n:ℝ)*a ≤ x
    · exact ⟨n, Nat.lt_succ_self _, hn, ht⟩
    · have hn0 : 0 < n := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hn (by simpa only [hz,Nat.cast_zero,zero_mul] using hx)
      obtain ⟨i,hi,hh⟩ := ih hn0 (le_of_not_ge hn)
      exact ⟨i, Nat.lt_succ_of_lt hi, hh⟩


end EHP

namespace EHP.Certificates
def nonicDescentCaps : ℕ → ℚ
  | 1 => 4/13
  | 2 => 1185/10000 | 3 => 192/10000 | 4 => 834/10000
  | 5 => 3258/10000 | 6 => 6070/10000 | 7 => 8196/10000
  | 9 => 1 | _ => 0

abbrev NonicDescentHeight := NonicGridHeight nonicDescentCaps (4/13) 512

end EHP.Certificates




namespace EHP.Certificates.OcticProductStrips

def row0 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked0 : ∀ y : Fin 65, OcticGridHeight 0 y (row0.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row1 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 9, 14, 19, 23, 27, 30, 33, 36, 39, 42, 44, 47, 49, 51, 53, 55, 56, 58, 60, 61, 62, 64, 65, 66, 67, 68, 70, 70, 71, 72, 73, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 79, 80, 80, 80, 80, 80, 80, 81, 82, 83, 83]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked1 : ∀ y : Fin 65, OcticGridHeight 1 y (row1.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row2 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 12, 18, 23, 27, 32, 35, 39, 42, 45, 48, 51, 53, 56, 58, 60, 62, 64, 65, 67, 69, 70, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 83, 84, 85, 85, 86, 87, 87, 88, 88, 88, 89, 89, 89, 89, 90, 90, 90, 90, 90, 91, 92, 93]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked2 : ∀ y : Fin 65, OcticGridHeight 2 y (row2.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row3 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 11, 17, 23, 28, 32, 37, 40, 44, 47, 50, 53, 56, 58, 61, 63, 65, 67, 69, 71, 72, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 89, 90, 91, 91, 92, 93, 93, 93, 94, 94, 94, 95, 95, 95, 95, 95, 95, 96, 97, 98, 99]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked3 : ∀ y : Fin 65, OcticGridHeight 3 y (row3.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row4 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 15, 21, 26, 31, 36, 40, 44, 47, 51, 54, 57, 59, 62, 64, 66, 68, 70, 72, 74, 76, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 92, 93, 94, 95, 95, 96, 96, 97, 97, 98, 98, 98, 99, 99, 99, 99, 99, 99, 100, 101, 102, 103]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked4 : ∀ y : Fin 65, OcticGridHeight 4 y (row4.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row5 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 3, 10, 17, 23, 29, 34, 38, 42, 46, 50, 53, 56, 59, 62, 64, 67, 69, 71, 73, 75, 77, 79, 80, 82, 83, 85, 86, 87, 88, 90, 91, 92, 93, 94, 94, 95, 96, 97, 97, 98, 99, 99, 100, 100, 100, 101, 101, 101, 102, 102, 102, 102, 102, 103, 104, 104, 105]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked5 : ∀ y : Fin 65, OcticGridHeight 5 y (row5.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row6 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 5, 12, 19, 25, 31, 36, 40, 44, 48, 52, 55, 58, 61, 64, 66, 69, 71, 73, 75, 77, 79, 81, 82, 84, 85, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 97, 98, 99, 100, 100, 101, 101, 102, 102, 103, 103, 103, 104, 104, 104, 104, 104, 104, 105, 106, 107, 108]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked6 : ∀ y : Fin 65, OcticGridHeight 6 y (row6.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row7 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 6, 14, 21, 27, 32, 37, 42, 46, 50, 53, 57, 60, 63, 65, 68, 70, 73, 75, 77, 79, 81, 82, 84, 86, 87, 89, 90, 91, 92, 94, 95, 96, 97, 98, 98, 99, 100, 101, 101, 102, 103, 103, 104, 104, 104, 105, 105, 105, 106, 106, 106, 106, 106, 107, 108, 109, 109]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked7 : ∀ y : Fin 65, OcticGridHeight 7 y (row7.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row8 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 8, 15, 22, 28, 34, 39, 43, 47, 51, 55, 58, 61, 64, 67, 69, 72, 74, 76, 78, 80, 82, 84, 85, 87, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 101, 102, 103, 103, 104, 105, 105, 106, 106, 106, 107, 107, 107, 107, 107, 108, 108, 108, 109, 110, 111]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked8 : ∀ y : Fin 65, OcticGridHeight 8 y (row8.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row9 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 9, 16, 23, 29, 35, 40, 44, 48, 52, 56, 59, 62, 65, 68, 70, 73, 75, 77, 79, 81, 83, 85, 87, 88, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 103, 104, 105, 105, 106, 106, 107, 107, 108, 108, 108, 108, 109, 109, 109, 109, 109, 110, 111, 112]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked9 : ∀ y : Fin 65, OcticGridHeight 9 y (row9.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row10 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 1, 10, 17, 24, 30, 36, 40, 45, 49, 53, 57, 60, 63, 66, 69, 71, 74, 76, 78, 80, 82, 84, 86, 87, 89, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 104, 105, 106, 106, 107, 107, 108, 108, 108, 109, 109, 109, 109, 110, 110, 110, 110, 111, 112, 113]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked10 : ∀ y : Fin 65, OcticGridHeight 10 y (row10.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row11 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 2, 10, 18, 25, 31, 36, 41, 46, 50, 54, 57, 61, 64, 67, 69, 72, 74, 77, 79, 81, 83, 85, 87, 88, 90, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 104, 105, 106, 106, 107, 108, 108, 108, 109, 109, 110, 110, 110, 110, 110, 110, 111, 111, 112, 113, 114]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked11 : ∀ y : Fin 65, OcticGridHeight 11 y (row11.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row12 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 2, 11, 18, 25, 31, 37, 42, 46, 50, 54, 58, 61, 64, 67, 70, 73, 75, 77, 80, 82, 84, 85, 87, 89, 90, 92, 93, 95, 96, 97, 98, 99, 101, 102, 102, 103, 104, 105, 106, 106, 107, 108, 108, 109, 109, 109, 110, 110, 110, 111, 111, 111, 111, 111, 112, 113, 114, 115]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked12 : ∀ y : Fin 65, OcticGridHeight 12 y (row12.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row13 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 3, 11, 19, 26, 32, 37, 42, 47, 51, 55, 58, 62, 65, 68, 70, 73, 75, 78, 80, 82, 84, 86, 88, 89, 91, 92, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 105, 106, 107, 107, 108, 109, 109, 110, 110, 110, 111, 111, 111, 111, 111, 112, 112, 112, 113, 114, 115]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked13 : ∀ y : Fin 65, OcticGridHeight 13 y (row13.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row14 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 3, 11, 19, 26, 32, 37, 42, 47, 51, 55, 59, 62, 65, 68, 71, 73, 76, 78, 80, 82, 84, 86, 88, 89, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 106, 107, 108, 108, 109, 109, 110, 110, 111, 111, 111, 111, 112, 112, 112, 112, 112, 113, 114, 115]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked14 : ∀ y : Fin 65, OcticGridHeight 14 y (row14.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.OcticProductStrips

def row15 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 3, 12, 19, 26, 32, 37, 42, 47, 51, 55, 59, 62, 65, 68, 71, 73, 76, 78, 80, 82, 84, 86, 88, 90, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 106, 107, 108, 108, 109, 109, 110, 110, 111, 111, 111, 111, 112, 112, 112, 112, 113, 114, 114, 115]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked15 : ∀ y : Fin 65, OcticGridHeight 15 y (row15.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips




















open Finset
namespace EHP.Certificates.OcticProductStrips

def height (x y : ℕ) : ℕ :=
  match x with
  | 0 => row0.getD y 0
  | 1 => row1.getD y 0
  | 2 => row2.getD y 0
  | 3 => row3.getD y 0
  | 4 => row4.getD y 0
  | 5 => row5.getD y 0
  | 6 => row6.getD y 0
  | 7 => row7.getD y 0
  | 8 => row8.getD y 0
  | 9 => row9.getD y 0
  | 10 => row10.getD y 0
  | 11 => row11.getD y 0
  | 12 => row12.getD y 0
  | 13 => row13.getD y 0
  | 14 => row14.getD y 0
  | 15 => row15.getD y 0
  | _ => 0

theorem height_checked (x y : ℕ) (hx : x < 16) (hy : y < 65) :
    OcticGridHeight x y (height x y) := by
  interval_cases x
  · exact checked0 ⟨y,hy⟩
  · exact checked1 ⟨y,hy⟩
  · exact checked2 ⟨y,hy⟩
  · exact checked3 ⟨y,hy⟩
  · exact checked4 ⟨y,hy⟩
  · exact checked5 ⟨y,hy⟩
  · exact checked6 ⟨y,hy⟩
  · exact checked7 ⟨y,hy⟩
  · exact checked8 ⟨y,hy⟩
  · exact checked9 ⟨y,hy⟩
  · exact checked10 ⟨y,hy⟩
  · exact checked11 ⟨y,hy⟩
  · exact checked12 ⟨y,hy⟩
  · exact checked13 ⟨y,hy⟩
  · exact checked14 ⟨y,hy⟩
  · exact checked15 ⟨y,hy⟩

def cellHeight (k i : ℕ) : ℕ := height (octicGridX i) (octicGridY k i)

-- 角度格子の周期性により、64個の角度から8個の代表だけを直接検査する。
private def areaSum (k : ℕ) : ℕ := ∑ i ∈ range 256, cellHeight k i

private theorem areaSum_period (k : ℕ) : areaSum (k+8) = areaSum k := by
  have hshift (i : ℕ) : cellHeight (k+8) i = cellHeight k (32+i) := by
    unfold cellHeight octicGridX octicGridY stripAngleMargin
    rw [show (32+i)%32 = i%32 by omega,
        show i+4*(k+8) = 32+i+4*k by omega]
  have hperiod (i : ℕ) : cellHeight k (256+i) = cellHeight k i := by
    unfold cellHeight octicGridX octicGridY stripAngleMargin
    rw [show (256+i)%32 = i%32 by omega,
        show (256+i+4*k)%256 = (i+4*k)%256 by omega]
  unfold areaSum
  have hs : (∑ i ∈ range 256, cellHeight (k+8) i) = ∑ i ∈ range 256, cellHeight k (32+i) :=
    sum_congr rfl (fun i _ => hshift i)
  rw [hs]
  have h₁ := sum_range_add (cellHeight k) 32 256
  have h₂ := sum_range_add (cellHeight k) 256 32
  have ht : (∑ i ∈ range 32, cellHeight k (256+i)) = ∑ i ∈ range 32, cellHeight k i :=
    sum_congr rfl (fun i _ => hperiod i)
  rw [ht] at h₂
  rw [Nat.add_comm 32 256] at h₁
  omega

private theorem areaSum_mod (k : ℕ) : areaSum k = areaSum (k%8) := by
  have h (q : ℕ) : areaSum (k%8 + 8*q) = areaSum (k%8) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show k%8 + 8*(q+1) = (k%8 + 8*q)+8 by omega, areaSum_period, ih]
  calc
    areaSum k = areaSum (k%8 + 8*(k/8)) := congrArg areaSum (Nat.mod_add_div k 8).symm
    _ = areaSum (k%8) := h (k/8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem area_checked_0 : 16250 ≤ areaSum 0 := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem area_checked_1 : 16250 ≤ areaSum 1 := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem area_checked_2 : 16250 ≤ areaSum 2 := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem area_checked_3 : 16250 ≤ areaSum 3 := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem area_checked_4 : 16250 ≤ areaSum 4 := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem area_checked_5 : 16250 ≤ areaSum 5 := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem area_checked_6 : 16250 ≤ areaSum 6 := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem area_checked_7 : 16250 ≤ areaSum 7 := by
  decide +kernel

private theorem area_base (k : Fin 8) : 16250 ≤ areaSum k := by
  fin_cases k
  · exact area_checked_0
  · exact area_checked_1
  · exact area_checked_2
  · exact area_checked_3
  · exact area_checked_4
  · exact area_checked_5
  · exact area_checked_6
  · exact area_checked_7

theorem area_checked : ∀ k : Fin 64, 16250 ≤ ∑ i ∈ range 256, cellHeight k i := by
  intro k
  change 16250 ≤ areaSum k
  rw [areaSum_mod]
  exact area_base ⟨(k:ℕ)%8, Nat.mod_lt _ (by decide)⟩

end EHP.Certificates.OcticProductStrips




namespace EHP.Certificates.NonicDescentStrips

def row0 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked0 : ∀ y : Fin 37, NonicDescentHeight 0 y (row0.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips




namespace EHP.Certificates.NonicDescentStrips

def row1 : Array ℕ := #[0, 0, 0, 0, 0, 7, 23, 35, 44, 52, 59, 64, 69, 73, 77, 80, 83, 86, 88, 91, 92, 94, 96, 97, 99, 100, 101, 102, 103, 103, 104, 104, 104, 105, 105, 106, 108]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked1 : ∀ y : Fin 37, NonicDescentHeight 1 y (row1.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips




namespace EHP.Certificates.NonicDescentStrips

def row2 : Array ℕ := #[0, 0, 0, 0, 0, 16, 30, 42, 51, 59, 65, 71, 75, 80, 83, 87, 90, 92, 95, 97, 99, 101, 102, 104, 105, 106, 107, 108, 109, 110, 110, 111, 111, 111, 111, 113, 114]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked2 : ∀ y : Fin 37, NonicDescentHeight 2 y (row2.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips




namespace EHP.Certificates.NonicDescentStrips

def row3 : Array ℕ := #[0, 0, 0, 0, 4, 20, 34, 45, 55, 62, 69, 74, 79, 83, 87, 90, 93, 96, 98, 100, 102, 104, 106, 107, 109, 110, 111, 112, 113, 113, 114, 114, 115, 115, 115, 116, 118]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked3 : ∀ y : Fin 37, NonicDescentHeight 3 y (row3.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips




namespace EHP.Certificates.NonicDescentStrips

def row4 : Array ℕ := #[0, 0, 0, 0, 13, 26, 37, 48, 57, 64, 71, 76, 81, 85, 89, 92, 95, 98, 100, 103, 105, 106, 108, 110, 111, 112, 113, 114, 115, 116, 116, 117, 117, 117, 117, 119, 120]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked4 : ∀ y : Fin 37, NonicDescentHeight 4 y (row4.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips




namespace EHP.Certificates.NonicDescentStrips

def row5 : Array ℕ := #[0, 0, 0, 0, 18, 31, 41, 49, 58, 66, 72, 78, 82, 87, 90, 94, 97, 99, 102, 104, 106, 108, 110, 111, 112, 114, 115, 116, 117, 117, 118, 118, 118, 119, 119, 120, 122]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked5 : ∀ y : Fin 37, NonicDescentHeight 5 y (row5.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips




namespace EHP.Certificates.NonicDescentStrips

def row6 : Array ℕ := #[0, 0, 0, 2, 21, 34, 44, 53, 60, 67, 73, 79, 83, 88, 91, 95, 98, 100, 103, 105, 107, 109, 111, 112, 113, 115, 116, 117, 117, 118, 119, 119, 119, 120, 120, 121, 123]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked6 : ∀ y : Fin 37, NonicDescentHeight 6 y (row6.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips




namespace EHP.Certificates.NonicDescentStrips

def row7 : Array ℕ := #[0, 0, 0, 4, 22, 36, 46, 54, 61, 67, 74, 79, 84, 88, 92, 95, 98, 101, 103, 106, 108, 109, 111, 113, 114, 115, 116, 117, 118, 119, 119, 120, 120, 120, 120, 122, 123]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked7 : ∀ y : Fin 37, NonicDescentHeight 7 y (row7.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips











open Finset
namespace EHP.Certificates.NonicDescentStrips

def height (x y : ℕ) : ℕ :=
  match x with
  | 0 => (row0.getD y 0)
  | 1 => (row1.getD y 0)
  | 2 => (row2.getD y 0)
  | 3 => (row3.getD y 0)
  | 4 => (row4.getD y 0)
  | 5 => (row5.getD y 0)
  | 6 => (row6.getD y 0)
  | 7 => (row7.getD y 0)
  | _ => 0

theorem height_checked (x y : ℕ) (hx : x < 8) (hy : y < 37) :
    NonicDescentHeight x y (height x y) := by
  interval_cases x
  · exact checked0 ⟨y,hy⟩
  · exact checked1 ⟨y,hy⟩
  · exact checked2 ⟨y,hy⟩
  · exact checked3 ⟨y,hy⟩
  · exact checked4 ⟨y,hy⟩
  · exact checked5 ⟨y,hy⟩
  · exact checked6 ⟨y,hy⟩
  · exact checked7 ⟨y,hy⟩

def cellHeight (k i : ℕ) : ℕ := height (stripGridX i) (stripGridY k i)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem area_checked : ∀ k : Fin 36, 9661 ≤ ∑ i ∈ range 144, cellHeight k i := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips

namespace EHP
noncomputable section
open Polynomial Complex Finset Metric Set
open EHP.Certificates
theorem octic_grid_witness (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=8) (hc : IsCentered p) (hU : 271/500 ≤ ‖p.coeff 1‖)
    (hfull : ∀ j, 2 ≤ j → j ≤ 8 → ‖p.coeff j‖ ≤ (octicStripCaps j:ℝ)) :
    ∃ H : ℕ → ℝ, (∀ i < 256, 0 ≤ H i) ∧
    (∀ i < 256, 0 < H i → ∀ θ ∈ Set.Icc ((i:ℝ)*(Real.pi/256)) ((i+1:ℕ)*(Real.pi/256)),
      ∀ h : ℝ, |h| ≤ H i → ¬ (normalizedSliceDerivative p (Complex.exp ((θ:ℂ)*I)) h).Splits) ∧
    (77/100:ℝ) < (2*(Real.pi/256))*∑ i∈Finset.range 256,H i := by
  obtain ⟨γ,hγ,hphase⟩ := exists_absolute_sine_phase (p.coeff 1)
  obtain ⟨k,hk,hklo,hkhi⟩ := exists_closed_strip_cell 64 (by decide) (Real.pi/64) γ hγ.1
    (by nlinarith only [hγ.2])
  let H (i : ℕ) : ℝ := (OcticProductStrips.cellHeight k i : ℝ)/512
  have hbad (i : ℕ) (hi : i<256) (hH : 0 < H i)
      (θ : ℝ) (hθ : θ ∈ Set.Icc ((i:ℝ)*(Real.pi/256)) ((i+1:ℕ)*(Real.pi/256)))
      (h : ℝ) (hh : |h| ≤ H i) :
      ¬(normalizedSliceDerivative p (Complex.exp ((θ:ℂ)*I)) h).Splits := by
    let u := Complex.exp ((θ:ℂ)*I)
    have hu : ‖u‖=1 := Complex.norm_exp_ofReal_mul_I θ
    have hpow : (u^8).im = Real.sin (8*θ) := by
      have he : u^8 = Complex.exp (((8*θ:ℝ):ℂ)*I) := by
        dsimp only [u]
        rw [←Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [he,Complex.exp_ofReal_mul_I_im]
    have hξ : (stripSineLower 32 (octicGridX i) : ℝ) ≤ |(u^8).im| := by
      rw [hpow]
      apply stripSineLower_le (start:=i) (width:=1) (by decide) le_rfl
      · have hl := hθ.1
        norm_num at hl ⊢
        linarith only [hl]
      · have hr := hθ.2
        push_cast at hr ⊢
        linarith only [hr]
    have hy : (stripSineLower 256 (2*octicGridY k i) : ℝ) ≤ |Real.sin (θ+γ)| := by
      apply stripSineLower_le (start:=i+4*k) (width:=5) (by decide)
        (by dsimp [octicGridY]; omega)
      · have hl := hθ.1
        push_cast
        linarith only [hl,hklo]
      · have hr := hθ.2
        push_cast at hr hkhi ⊢
        linarith only [hr,hkhi]
    have hs : (271/500:ℝ)*(stripSineLower 256 (2*octicGridY k i) : ℝ) ≤ |(p.coeff 1*u).im| := by
      rw [hphase]
      exact mul_le_mul hU hy (by exact_mod_cast stripSineLower_nonneg 256 (2*octicGridY k i))
        (norm_nonneg _)
    have hb : 0 < OcticProductStrips.cellHeight k i := by
      change 0 < (OcticProductStrips.cellHeight k i : ℝ)/512 at hH
      by_contra! hzero
      simp [Nat.eq_zero_of_le_zero hzero] at hH
    have ht := sliceProductTest_cast 7 octicStripCaps _ _ _
      (OcticProductStrips.height_checked _ _ (octicGridX_lt i) (octicGridY_lt k i) hb)
    push_cast at ht
    exact nonsplit_of_sliceProductTest p hp 7 (by decide) hd u hu h (H i) _ _
      hh _ hfull hξ hs ht
  refine ⟨H, (fun i _ => by dsimp [H]; positivity),hbad,?_⟩
  have hr : (16250:ℝ) ≤ ∑ i ∈ Finset.range 256, (OcticProductStrips.cellHeight k i : ℝ) := by
    exact_mod_cast OcticProductStrips.area_checked ⟨k,hk⟩
  dsimp only [H]
  rw [← Finset.sum_div]
  have hle : 2*(Real.pi/256)*(16250/512) ≤ 2*(Real.pi/256)*((∑ i ∈ Finset.range 256, (OcticProductStrips.cellHeight k i : ℝ))/512) := by gcongr
  exact lt_of_lt_of_le (by linarith only [Real.pi_gt_d2]) hle
theorem nonic_grid_witness (caps : ℕ → ℚ) (linear : ℚ)
    (den : ℕ) (hden : 0 < den) (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 9) (hc : IsCentered p) (hU : (linear:ℝ) ≤ ‖p.coeff 1‖)
    (hfull : ∀ j, 2 ≤ j → j ≤ 9 → ‖p.coeff j‖ ≤ (caps j:ℝ))
    (height : ℕ → ℕ → ℕ) (m : ℕ)
    (hcheck : ∀ k < 36, ∀ i < 144,
      NonicGridHeight caps linear den (stripGridX i) (stripGridY k i) (height k i))
    (hsum : ∀ k < 36, m ≤ ∑ i ∈ range 144, height k i) :
    ∃ H : ℕ → ℝ, (∀ i < 144, 0 ≤ H i) ∧
    (∀ i < 144, 0 < H i → ∀ θ ∈ Set.Icc ((i:ℝ)*(Real.pi/144)) ((i+1:ℕ)*(Real.pi/144)),
      ∀ h : ℝ, |h| ≤ H i → ¬ (normalizedSliceDerivative p (Complex.exp ((θ:ℂ)*I)) h).Splits) ∧
    2 * (Real.pi/144) * ((m:ℝ)/den) ≤ (2*(Real.pi/144))*∑ i∈Finset.range 144,H i := by
  obtain ⟨γ,hγ,hphase⟩ := exists_absolute_sine_phase (p.coeff 1)
  obtain ⟨k,hk,hklo,hkhi⟩ := exists_closed_strip_cell 36 (by decide) (Real.pi/36) γ hγ.1
    (by nlinarith only [hγ.2])
  let H (i : ℕ) : ℝ := (height k i : ℝ)/den
  have hbad (i : ℕ) (hi : i<144) (hH : 0 < H i)
      (θ : ℝ) (hθ : θ ∈ Set.Icc ((i:ℝ)*(Real.pi/144)) ((i+1:ℕ)*(Real.pi/144)))
      (h : ℝ) (hh : |h| ≤ H i) :
      ¬(normalizedSliceDerivative p (Complex.exp ((θ:ℂ)*I)) h).Splits := by
    let u := Complex.exp ((θ:ℂ)*I)
    have hu : ‖u‖=1 := Complex.norm_exp_ofReal_mul_I θ
    have hpow : (u^9).im = Real.sin (9*θ) := by
      have he : u^9 = Complex.exp (((9*θ:ℝ):ℂ)*I) := by
        dsimp only [u]
        rw [←Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [he,Complex.exp_ofReal_mul_I_im]
    have hξ : (stripSineLower 16 (stripGridX i) : ℝ) ≤ |(u^9).im| := by
      rw [hpow]
      apply stripSineLower_le (start:=i) (width:=1) (by decide) le_rfl
      · have hl := hθ.1
        norm_num at hl ⊢
        linarith only [hl]
      · have hr := hθ.2
        push_cast at hr ⊢
        linarith only [hr]
    have hy : (stripSineLower 144 (2*stripGridY k i) : ℝ) ≤ |Real.sin (θ+γ)| := by
      apply stripSineLower_le (start:=i+4*k) (width:=5) (by decide)
        (by dsimp [stripGridY]; omega)
      · have hl := hθ.1
        push_cast
        linarith only [hl,hklo]
      · have hr := hθ.2
        push_cast at hr hkhi ⊢
        linarith only [hr,hkhi]
    have hs : (linear:ℝ)*(stripSineLower 144 (2*stripGridY k i) : ℝ) ≤ |(p.coeff 1*u).im| := by
      rw [hphase]
      exact mul_le_mul hU hy (by exact_mod_cast stripSineLower_nonneg 144 (2*stripGridY k i))
        (norm_nonneg _)
    have hb : 0 < height k i := by
      change 0 < (height k i : ℝ)/den at hH
      by_contra! hzero
      simp [Nat.eq_zero_of_le_zero hzero] at hH
    have ht := nonicStripTest_cast _ _ _ _ (hcheck k hk i hi hb)
    push_cast at ht
    exact nonic_derivative_slice_not_splits p hp hd hc u hu h (H i) _ _ hh _ hfull hξ hs ht
  refine ⟨H,(fun i _ => by dsimp [H]; positivity),hbad,?_⟩
  have hr : (m:ℝ) ≤ ∑ i ∈ range 144, (height k i : ℝ) := by exact_mod_cast hsum k hk
  dsimp only [H]
  rw [← Finset.sum_div]
  gcongr

end
end EHP

open Polynomial Complex Finset Metric Set EHP EHP.Certificates
theorem solution : Poly114Reduction.H2 := by
  intro n hn hh F hF hd hc hcap hlin
  have hcen : EHP.IsCentered F := by change F.coeff (F.natDegree-1)=0; rwa [hd]
  interval_cases n
  · have hfull (j : ℕ) (hj : 2 ≤ j) (hjn : j ≤ 8) : ‖F.coeff j‖ ≤ (octicStripCaps j:ℝ) := by
      have h := hcap j hj hjn
      interval_cases j <;> norm_num [octicStripCaps] at h ⊢ <;> exact h
    obtain ⟨H,hH,hbad,hgap⟩ := octic_grid_witness F hF hd hcen (by simpa using hlin) hfull
    refine ⟨256,by decide,H,hH,?_,?_⟩
    · simpa [normalizedSliceDerivative,realSlice,EHP.imaginaryPart,hd] using hbad
    · simpa using hgap
  · have hfull (j : ℕ) (hj : 2 ≤ j) (hjn : j ≤ 9) : ‖F.coeff j‖ ≤ (nonicDescentCaps j:ℝ) := by
      have h := hcap j hj hjn
      interval_cases j <;> norm_num [nonicDescentCaps] at h ⊢ <;> exact h
    have hl : ((4/13:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by simpa using hlin
    obtain ⟨H,hH,hbad,hgap⟩ := nonic_grid_witness nonicDescentCaps (4/13) 512 (by decide) F hF hd hcen hl hfull NonicDescentStrips.cellHeight 9661
      (fun k _ i _ => NonicDescentStrips.height_checked _ _ (stripGridX_lt i) (stripGridY_lt k i))
      (fun k hk => NonicDescentStrips.area_checked ⟨k,hk⟩)
    refine ⟨144,by decide,H,hH,?_,?_⟩
    · simpa [normalizedSliceDerivative,realSlice,EHP.imaginaryPart,hd] using hbad
    · exact lt_of_lt_of_le (by norm_num; linarith only [Real.pi_gt_d2]) hgap
end
end
end
end
end
end
end
end
end Poly114GridProof

namespace Poly114AreaProof
open Complex renaming I → z0,exp → z1,continuous_ofReal → z2,ofReal → z5,norm_eq_one_of_pow_eq_one → z6,isPrimitiveRoot_exp → zf,mul_im → zg,isometry_ofReal → zk,exp_ne_zero → zm,ofReal_pow → zp,continuous_im → zr,slitPlane → zt,ofReal_injective → zv,norm_mul_exp_arg_mul_I → zx,ext → zy,exp_add → x0,ofReal_re → x7,ofRealCLM → x8,norm_real → x9,ofReal_ne_zero → xa,norm_exp_ofReal_mul_I → xd,exp_ofReal_mul_I_im → xg,ofReal_sub → xl,ofReal_im → xp,cpow_nat_inv_pow → xs,mul_re → xy,exp_nat_mul → q3,im → q5,nnnorm_exp_ofReal_mul_I → qb,image_exp_Ioc_eq_sphere → qc,exp_neg → qg,exp_im → qj,normSq_eq_norm_sq → qm,imCLM → qn,abs_re_le_norm → qv,continuous_re → qy,normSq_apply → j2,exp_pi_mul_I → j3,ofReal_mul → j9,one_re → jk,add_im → jl
open ENNReal renaming ofReal → z4,ofReal_lt_top → ze,mul_lt_top → x5,add_lt_top → x6,toReal_ofReal → xb,toReal_sum → xi,toReal_add → xj,ofReal_mul → xk,natCast_lt_top → xv,tsum_set_one → q0,toReal_mul → q7,sum_lt_top → q8,rpow_one → qe,coe_inv → qf,continuous_ofReal → ql,toReal_natCast → qu,ofReal_ne_top → qx,toReal_mono → j6,inv_le_inv → j8
open Filter renaming inter_mem → jg
open Filter.Eventually renaming of_forall → z8
open Finset renaming sum_congr → za,sum_sub_distrib → zz,mem_filter → xo,sum_nonneg → qa,mem_insert_of_mem → qp,measurable_sum → qw,single_le_sum → j1,sum_le_sum → jc
open Function renaming Surjective → x3,Injective → x4,iterate_succ_apply' → xf,Periodic → xn,uncurry → xu,comp_def → jb,support → jf
open Multiset renaming mem_toFinset → xw,toFinset_card_le → qk
open Nat renaming mul_comm → qt,cast_ne_zero → je
open Polynomial renaming finite_setOfPred_isRoot → q9,IsRoot → ja
open Real renaming norm_eq_abs → zd,volume_Icc → zj,sin → zl,pi_pos → zn,sin_eq_zero_iff → xz,sqrt → qd,tan_eq_sin_div_cos → qs,rpow_neg_ofNat → j5,volume_Ioo → jh,volume_Ioc → ji,cos → jj
open Set renaming mem_iUnion → z3,InjOn → z7,inter_subset_right → z9,mem_ofPred_eq → zc,disjoint_left → zh,inter_eq_self_of_subset_left → zi,mem_preimage → zo,inter_subset_left → zq,mem_inter_iff → zs,PairwiseDisjoint → zu,image_mono → zw,mem_singleton_iff → x1,disjoint_iUnion_right → x2,eq_empty_iff_forall_notMem → xc,image_image → xe,Finite → xh,mem_Ici → xm,mem_union → xq,indicator → xr,inter_iUnion → xt,mem_Ioi → xx,countable_range → q1,mem_sdiff → q4,Ici_subset_Ici → q6,univ → qh,univ_inter → qi,Icc_union_Icc_eq_Icc → qo,injOn_iff_injective → qq,Ioi_subset_Ici_self → qr,mem_Icc → qz,ncard_coe_finset → j0,encard_union_eq → j4,encard_empty → jd
open Set.Subset renaming antisymm → q2


/-! Crofton area estimate for disjoint nonsplit angular rectangles. -/
-- ===== EHP.Definitions =====


/-!
# The geometric statement of the EHP conjecture

Length is one-dimensional Hausdorff measure in the ordinary Euclidean
metric on `ℂ`. It is kept in `ℝ≥0∞`, so infinite length is never silently
converted to zero. The finiteness obligation is recorded explicitly.
-/

section

noncomputable section

open Polynomial
open scoped MeasureTheory ENNReal

namespace EHP

/-- The polynomial lemniscate, as a set without traversal multiplicities. -/
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}

/-- Geometric length, including the possibility of infinity. -/
def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)

/-- The model of degree `n` appearing in the manuscript. -/
def model (n : ℕ) : ℂ[X] := X ^ n - 1

/-- The proposed equality family, with its unit constant written explicitly. -/
def extremalPolynomial (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v

/-- Exact algebraic description of the equality family. -/
def IsExtremalForm (n : ℕ) (p : ℂ[X]) : Prop :=
  ∃ z₀ v : ℂ, ‖v‖ = 1 ∧ p = extremalPolynomial n z₀ v

/-- Finite length must be proved separately; it is not an implicit convention. -/
def LengthFiniteness : Prop :=
  ∀ p : ℂ[X], 1 ≤ p.natDegree → length p < ⊤

/-- This definition records the open main inequality; it is not a proof. -/
def MainInequality : Prop :=
  ∀ (n : ℕ) (p : ℂ[X]), 1 ≤ n → p.Monic → p.natDegree = n →
    length p ≤ length (model n)

/-- This definition records the open equality classification. -/
def EqualityClassification : Prop :=
  ∀ (n : ℕ) (p : ℂ[X]), 1 ≤ n → p.Monic → p.natDegree = n →
    (length p = length (model n) ↔ IsExtremalForm n p)

@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
    z ∈ lemniscate p ↔ ‖p.eval z‖ = 1 := Iff.rfl

@[simp] theorem model_eval (n : ℕ) (z : ℂ) :
    (model n).eval z = z ^ n - 1 := by simp [model]

@[simp] theorem extremalPolynomial_eval (n : ℕ) (z₀ v z : ℂ) :
    (extremalPolynomial n z₀ v).eval z = (z - z₀) ^ n - v := by
  simp [extremalPolynomial]

/-- The unit-modulus formulation is exactly the exponential formulation
in the paper; it does not enlarge the proposed equality family. -/
theorem isExtremalForm_iff_exp (n : ℕ) (p : ℂ[X]) :
    IsExtremalForm n p ↔
      ∃ (z₀ : ℂ) (θ : ℝ), p = (X - C z₀) ^ n - C (z1 (θ * z0)) := by
  constructor
  · rintro ⟨z₀, v, hv, hp⟩
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff v).mp hv
    exact ⟨z₀, θ, by simpa [extremalPolynomial, hθ] using hp⟩
  · rintro ⟨z₀, θ, hp⟩
    exact ⟨z₀, z1 (θ * z0), xd θ, hp⟩

end EHP
end
end

-- ===== EHP.RealSlices =====


section

noncomputable section

open Polynomial
open MeasureTheory

namespace EHP

/-- Taking imaginary parts coefficient by coefficient is real linear,
not a ring homomorphism. -/
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange q5 (by simp)⟩

@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl

theorem imaginaryPart_natDegree_le (p : ℂ[X]) :
    (imaginaryPart p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]

theorem imaginaryPart_eval (p : ℂ[X]) (x : ℝ) :
    (imaginaryPart p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' ((imaginaryPart_natDegree_le p).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range]
  simp only [imaginaryPart_coeff, Complex.im_sum, ← zp,
    zg, xp, x7, mul_zero, zero_add]

/-- Restriction to the source line `u * (ℝ + i h)`. Taking its
imaginary part detects the inverse image of the target real axis. -/
def realSlice (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (p.comp (C u * X + C (u * (h : ℂ) * z0)))

theorem realSlice_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (realSlice p u h).eval x = (p.eval (u * ((x : ℂ) + (h : ℂ) * z0))).im := by
  rw [realSlice, imaginaryPart_eval, eval_comp]
  congr 2
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

theorem realSlice_natDegree_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).natDegree ≤ p.natDegree := by
  refine (imaginaryPart_natDegree_le _).trans (natDegree_comp_le.trans ?_)
  have hl : (C u * X + C (u * (h : ℂ) * z0)).natDegree ≤ 1 :=
    natDegree_linear_le
  simpa using Nat.mul_le_mul_left p.natDegree hl

theorem realSlice_top_coeff (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (h : ℝ) :
    (realSlice p u h).coeff p.natDegree = (u ^ p.natDegree).im := by
  rw [realSlice, imaginaryPart_coeff]
  have hl := natDegree_linear (b := u * (h : ℂ) * z0) hu
  have hc := p.coeff_comp_degree_mul_degree (q := C u * X + C (u * (h : ℂ) * z0))
    (by rw [hl]; decide)
  rw [hl, mul_one, hp.leadingCoeff, leadingCoeff_linear hu, one_mul] at hc
  exact congrArg q5 hc

theorem realSlice_ne_zero (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (h : ℝ) (hd : (u ^ p.natDegree).im ≠ 0) :
    realSlice p u h ≠ 0 := by
  intro hz
  have := realSlice_top_coeff p hp hu h
  simp [hz] at this
  exact hd this.symm

/-- Distinct intersection parameters, with tangencies counted only once. -/
def sliceIntersectionParameters (p : ℂ[X]) (u : ℂ) (h : ℝ) : Set ℝ :=
  {x | (p.eval (u * ((x : ℂ) + (h : ℂ) * z0))).im = 0}

theorem sliceIntersectionParameters_eq_roots (p : ℂ[X]) (u : ℂ) (h : ℝ)
    (hs : realSlice p u h ≠ 0) :
    sliceIntersectionParameters p u h = ((realSlice p u h).roots.toFinset : Set ℝ) := by
  ext x
  simp [sliceIntersectionParameters, xw, Polynomial.mem_roots hs,
    ja, realSlice_eval]

theorem sliceIntersection_count_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).roots.toFinset.card ≤ p.natDegree := by
  exact (qk _).trans
    ((Polynomial.card_roots' _).trans (realSlice_natDegree_le p u h))

/-- This statement counts the actual zero set, and therefore explicitly
excludes the identically zero slice. -/
theorem sliceIntersectionParameters_finite_and_ncard (p : ℂ[X]) (u : ℂ) (h : ℝ)
    (hs : realSlice p u h ≠ 0) :
    (sliceIntersectionParameters p u h).Finite ∧
      (sliceIntersectionParameters p u h).ncard ≤ p.natDegree := by
  rw [sliceIntersectionParameters_eq_roots p u h hs]
  exact ⟨Finset.finite_toSet _, by
    rw [j0]
    exact sliceIntersection_count_le p u h⟩

theorem realSlice_ncard_le_of_direction (p : ℂ[X]) (hp : p.Monic) {u : ℂ}
    (hu : u ≠ 0) (hd : (u ^ p.natDegree).im ≠ 0) (h : ℝ) :
    (sliceIntersectionParameters p u h).Finite ∧
      (sliceIntersectionParameters p u h).ncard ≤ p.natDegree :=
  sliceIntersectionParameters_finite_and_ncard p u h (realSlice_ne_zero p hp hu h hd)

theorem countable_zero_slice_directions (n : ℕ) (hn : 0 < n) :
    {θ : ℝ | zl ((n : ℝ) * θ) = 0}.Countable := by
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (q1 (fun k : ℤ => (k : ℝ) * Real.pi / (n : ℝ))).mono
  intro θ hθ
  obtain ⟨k, hk⟩ := xz.mp hθ
  exact ⟨k, (div_eq_iff hnz).mpr (by simpa [mul_comm] using hk)⟩

/-- The exceptional directions are countable. Outside them every offset has
a nonzero slice and at most `natDegree p` distinct intersection parameters. -/
theorem ae_realSlice_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    ∀ᵐ θ : ℝ ∂(volume : Measure ℝ), ∀ h : ℝ,
      (sliceIntersectionParameters p (z1 ((θ : ℂ) * z0)) h).Finite ∧
      (sliceIntersectionParameters p (z1 ((θ : ℂ) * z0)) h).ncard ≤
        p.natDegree := by
  have hae : ∀ᵐ θ : ℝ ∂(volume : Measure ℝ), zl ((p.natDegree : ℝ) * θ) ≠ 0 := by
    rw [ae_iff]
    simpa using (countable_zero_slice_directions p.natDegree hn).measure_zero volume
  filter_upwards [hae] with θ hθ
  have he : (z1 ((θ : ℂ) * z0) ^ p.natDegree).im =
      zl ((p.natDegree : ℝ) * θ) := by
    rw [← q3]
    simpa [j9, mul_assoc] using
      xg ((p.natDegree : ℝ) * θ)
  exact fun h => realSlice_ncard_le_of_direction p hp (zm _)
    (by rwa [he]) h

end EHP
end
end

-- ===== EHP.CriticalValues =====


section

noncomputable section

open Polynomial

namespace EHP

def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0

def criticalValues (p : ℂ[X]) : Set ℂ := p.eval '' {ζ | IsCriticalPoint p ζ}

/-- Multiplicities are not discarded in the proof: the derivative roots,
together with one copy of every distinct root, recover the entire root multiset. -/
theorem roots_derivative_add_dedup (p : ℂ[X]) (hp : p ≠ 0) (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    p.derivative.roots + p.roots.dedup = p.roots := by
  classical
  have hp' : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
  apply Multiset.ext.mpr
  intro ζ
  by_cases hζ : ζ ∈ p.roots
  · have hr : p.IsRoot ζ := (mem_roots hp).mp hζ
    rw [Multiset.count_add, count_roots, Multiset.count_dedup,
      if_pos hζ, count_roots, derivative_rootMultiplicity_of_root hr]
    have hm : 0 < p.rootMultiplicity ζ := by
      rw [← count_roots]
      exact Multiset.count_pos.mpr hζ
    omega
  · have hζ' : ζ ∉ p.derivative.roots := by
      intro h
      exact hζ ((mem_roots hp).mpr (hcrit ζ ((mem_roots hp').mp h)))
    simp [hζ, hζ']

/-- If every critical point of a nonconstant monic polynomial is a zero,
then that polynomial is a power of a monic linear polynomial. -/
theorem eq_pow_of_critical_points_are_roots (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcrit : ∀ ζ : ℂ, p.derivative.IsRoot ζ → p.IsRoot ζ) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree := by
  classical
  have hsum := roots_derivative_add_dedup p hp.ne_zero hn hcrit
  have hcard := congrArg Multiset.card hsum
  rw [Multiset.card_add,
    ← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots,
    natDegree_derivative] at hcard
  have hone : p.roots.dedup.card = 1 := by omega
  obtain ⟨z₀, hz₀⟩ := Multiset.card_eq_one.mp hone
  have hroots : p.roots = Multiset.replicate p.roots.card z₀ := by
    apply Multiset.eq_replicate_card.mpr
    intro z hz
    have hd : z ∈ p.roots.dedup := Multiset.mem_dedup.mpr hz
    rw [hz₀] at hd
    exact Multiset.mem_singleton.mp hd
  refine ⟨z₀, ?_⟩
  calc
    p = (p.roots.map fun z => X - C z).prod :=
      (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
    _ = (X - C z₀) ^ p.roots.card := by rw [hroots]; simp
    _ = (X - C z₀) ^ p.natDegree := by
      rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]

/-- Algebraic classification of polynomials with one finite critical value.
For degree one the hypothesis is vacuous, and the conclusion still holds. -/
theorem single_critical_value (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (v : ℂ) (hv : ∀ ζ : ℂ, IsCriticalPoint p ζ → p.eval ζ = v) :
    ∃ z₀ : ℂ, p = (X - C z₀) ^ p.natDegree + C v := by
  have hq : (p - C v).Monic := by
    exact hp.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp hn))
  have hnq : 0 < (p - C v).natDegree := by simpa using hn
  have hc : ∀ ζ : ℂ, (p - C v).derivative.IsRoot ζ → (p - C v).IsRoot ζ := by
    intro ζ hζ
    have hpc : IsCriticalPoint p ζ := by simpa [IsCriticalPoint, IsRoot.def] using hζ
    simp [IsRoot.def, hv ζ hpc]
  obtain ⟨z₀, hz₀⟩ := eq_pow_of_critical_points_are_roots (p - C v) hq hnq hc
  refine ⟨z₀, ?_⟩
  simpa using (sub_eq_iff_eq_add.mp hz₀)

end EHP
end
end

-- ===== EHP.RegularFibers =====


section

noncomputable section

open Polynomial

namespace EHP

theorem criticalValues_finite (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (criticalValues p).Finite := by
  apply xh.image
  simpa [IsCriticalPoint, IsRoot] using
    finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne' : p.derivative ≠ 0)

theorem fiber_polynomial_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    p - C w ≠ 0 := by
  apply ne_zero_of_natDegree_gt (n := 0)
  simpa only [natDegree_sub_C] using hn

theorem regular_fiber_nodup (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : (p - C w).roots.Nodup := by
  classical
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  rw [count_roots]
  by_contra h
  have hmult : 1 < (p - C w).rootMultiplicity z := by omega
  obtain ⟨hz, hdz⟩ := (one_lt_rootMultiplicity_iff_isRoot (fiber_polynomial_ne_zero p hn w)).mp hmult
  apply hw
  refine ⟨z, ?_, ?_⟩
  · simpa [IsCriticalPoint, IsRoot] using hdz
  · simpa [IsRoot, sub_eq_zero] using hz

theorem fiber_finite (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    xh {z : ℂ | p.eval z = w} := by
  simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot (fiber_polynomial_ne_zero p hn w)

/-- A regular value has exactly n distinct preimages. -/
theorem regular_fiber_ncard (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : {z : ℂ | p.eval z = w}.ncard = p.natDegree := by
  classical
  have hset : {z : ℂ | p.eval z = w} = ↑(p - C w).roots.toFinset := by
    ext z
    simp [mem_roots (fiber_polynomial_ne_zero p hn w), IsRoot, sub_eq_zero]
  rw [hset, j0,
    Multiset.toFinset_card_of_nodup (regular_fiber_nodup p hn w hw),
    ← (IsAlgClosed.splits (p - C w)).natDegree_eq_card_roots, natDegree_sub_C]

end EHP
end
end

-- ===== EHP.Symmetries =====


section

noncomputable section

open Polynomial
open scoped MeasureTheory

namespace EHP

theorem lemniscate_comp_affine (p : ℂ[X]) (u a : ℂ) :
    lemniscate (p.comp (C u * X + C a)) =
      (fun z : ℂ => u * z + a) ⁻¹' lemniscate p := by
  ext z
  simp [lemniscate, Polynomial.eval_comp]

/-- Rotations and translations of the source preserve geometric length. -/
theorem length_comp_affine (p : ℂ[X]) {u : ℂ} (hu : ‖u‖ = 1) (a : ℂ) :
    length (p.comp (C u * X + C a)) = length p := by
  have hu₀ : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hi : Isometry (fun z : ℂ => u * z + a) := by
    apply isometry_iff_dist_eq.mpr
    intro z w
    simp only [dist_eq_norm]
    calc
      ‖u * z + a - (u * w + a)‖ = ‖u * (z - w)‖ := by congr 1; ring
      _ = ‖z - w‖ := by rw [norm_mul, hu, one_mul]
  have hs : x3 (fun z : ℂ => u * z + a) := by
    intro w
    refine ⟨(w - a) / u, ?_⟩
    field_simp
    ring
  unfold length
  rw [lemniscate_comp_affine, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]

theorem length_comp_translate (p : ℂ[X]) (a : ℂ) :
    length (p.comp (X + C a)) = length p := by
  simpa using length_comp_affine p (u := 1) (by simp) a

theorem lemniscate_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    lemniscate (C v * p) = lemniscate p := by
  ext z
  simp [lemniscate, hv]

/-- A rotation of the target does not change the lemniscate as a set. -/
theorem length_mul_unit (p : ℂ[X]) {v : ℂ} (hv : ‖v‖ = 1) :
    length (C v * p) = length p := by
  unfold length
  rw [lemniscate_mul_unit p hv]

/-- Every monic linear polynomial has the model length. -/
theorem length_eq_model_of_natDegree_one (p : ℂ[X]) (hp : p.Monic)
    (hn : p.natDegree = 1) : length p = length (model 1) := by
  have hpoly : (model 1).comp (X + C (p.coeff 0 + 1)) = p := by
    rw [hp.eq_X_add_C hn]
    simp [model]
    ring
  rw [← hpoly]
  exact length_comp_translate (model 1) (p.coeff 0 + 1)

/-- The equality classification has no exceptional linear case. -/
theorem isExtremalForm_of_natDegree_one (p : ℂ[X]) (hp : p.Monic)
    (hn : p.natDegree = 1) : IsExtremalForm 1 p := by
  refine ⟨-(p.coeff 0 + 1), 1, by simp, ?_⟩
  rw [hp.eq_X_add_C hn]
  simp [extremalPolynomial]
  ring

/-- Each member of the proposed equality family has exactly the model length.
This is the sufficiency direction, and uses no maximality assertion. -/
theorem length_extremalPolynomial (n : ℕ) (hn : 0 < n) (z₀ v : ℂ)
    (hv : ‖v‖ = 1) :
    length (extremalPolynomial n z₀ v) = length (model n) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq v hn
  have hun : ‖u‖ ^ n = 1 := by
    rw [← norm_pow, hu, hv]
  have hu₁ : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg u) hn.ne').mp hun
  have hpoly : (extremalPolynomial n z₀ v).comp (C u * X + C z₀) =
      C v * model n := by
    simp only [extremalPolynomial, sub_comp, pow_comp, X_comp, C_comp,
      add_sub_cancel_right, mul_pow, ← map_pow, hu, model]
    ring
  calc
    length (extremalPolynomial n z₀ v) =
        length ((extremalPolynomial n z₀ v).comp (C u * X + C z₀)) :=
      (length_comp_affine _ hu₁ _).symm
    _ = length (C v * model n) := by rw [hpoly]
    _ = length (model n) := length_mul_unit _ hv

theorem length_eq_model_of_isExtremalForm {n : ℕ} (hn : 0 < n) {p : ℂ[X]}
    (hp : IsExtremalForm n p) : length p = length (model n) := by
  rcases hp with ⟨z₀, v, hv, rfl⟩
  exact length_extremalPolynomial n hn z₀ v hv

theorem degree_one_comparison (p : ℂ[X]) (hp : p.Monic) (hn : p.natDegree = 1) :
    length p ≤ length (model 1) ∧
      (length p = length (model 1) ↔ IsExtremalForm 1 p) := by
  have h := length_eq_model_of_natDegree_one p hp hn
  exact ⟨h.le, ⟨fun _ => isExtremalForm_of_natDegree_one p hp hn, fun _ => h⟩⟩

end EHP
end
end

-- ===== EHP.BasicGeometry =====


section

noncomputable section

open Polynomial MeasureTheory
open scoped ENNReal

namespace EHP

def sublevel (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ < 1}

theorem frontier_sublevel_eq_lemniscate (p : ℂ[X]) (hn : 0 < p.natDegree) :
    frontier (sublevel p) = lemniscate p := by
  have he : sublevel p = p.eval ⁻¹' Metric.ball (0 : ℂ) 1 := by
    ext z
    simp [sublevel]
  have hopen := (p.isOpenQuotientMap_eval hn.ne').isOpenMap
  rw [he, ← hopen.preimage_frontier_eq_frontier_preimage p.continuous
    (Metric.ball 0 1), frontier_ball (0 : ℂ) one_ne_zero]
  ext z
  simp [lemniscate]

theorem lemniscate_eq_preimage_sphere (p : ℂ[X]) :
    lemniscate p = p.eval ⁻¹' Metric.sphere (0 : ℂ) 1 := by
  ext z
  simp [lemniscate]

theorem isClosed_lemniscate (p : ℂ[X]) : IsClosed (lemniscate p) := by
  rw [lemniscate_eq_preimage_sphere]
  exact Metric.isClosed_sphere.preimage p.continuous

theorem isCompact_lemniscate (p : ℂ[X]) (hn : 0 < p.natDegree) :
    IsCompact (lemniscate p) := by
  rw [lemniscate_eq_preimage_sphere]
  exact (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage
    (isCompact_sphere 0 1)

/-- A direct Hausdorff measure upper bound on the unit circle. This proof
uses the Lipschitz circle parameterization, and does not assume an arclength identity. -/
theorem hausdorffMeasure_unitCircle_le :
    μH[1] (Metric.sphere (0 : ℂ) 1) ≤ z4 (2 * Real.pi) := by
  have h := (lipschitzWith_circleMap (0 : ℂ) 1).hausdorffMeasure_image_le
    (d := 1) (by positivity) (Set.Ioc (-Real.pi) Real.pi)
  have hf : circleMap (0 : ℂ) 1 = fun θ : ℝ => z1 (θ * z0) := by
    funext θ
    simp [circleMap]
  rw [hf, qc] at h
  simpa [hausdorffMeasure_real, ji, sub_neg_eq_add, two_mul] using h

theorem length_X_lt_top : length (X : ℂ[X]) < ⊤ := by
  have hset : lemniscate (X : ℂ[X]) = Metric.sphere 0 1 := by
    ext z
    simp [lemniscate]
  unfold length
  rw [hset]
  exact lt_of_le_of_lt hausdorffMeasure_unitCircle_le ze

theorem length_model_one_lt_top : length (model 1) < ⊤ := by
  have h : length (model 1) = length (X : ℂ[X]) := by
    simpa [model, sub_eq_add_neg] using length_comp_translate (X : ℂ[X]) (-1)
  rw [h]
  exact length_X_lt_top

theorem length_lt_top_of_natDegree_one (p : ℂ[X]) (hp : p.Monic)
    (hn : p.natDegree = 1) : length p < ⊤ := by
  rw [length_eq_model_of_natDegree_one p hp hn]
  exact length_model_one_lt_top

end EHP
end
end

-- ===== EHP.RegularLength =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

/-- A local inverse with nonzero derivative carries a finite-length target
set to a finite-length source set near the base point. -/
theorem finiteAtFilter_preimage_of_nonzero_derivative
    (f : ℂ → ℂ) (a d : ℂ) (hf : HasStrictDerivAt f d a) (hd : d ≠ 0)
    (S : Set ℂ) (hS : μH[1] S < ⊤) :
    (μH[1] : Measure ℂ).FiniteAtFilter (𝓝[f ⁻¹' S] a) := by
  let g := hf.localInverse f d a hd
  have hg : HasStrictDerivAt g d⁻¹ (f a) := hf.to_localInverse hd
  obtain ⟨K, V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
  refine ⟨g '' (V ∩ S), ?_, ?_⟩
  · rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [hf.eventually_left_inverse hd, hf.hasDerivAt.continuousAt.preimage_mem_nhds hV]
      with z hz hzV
    intro hzS
    exact ⟨f z, ⟨hzV, hzS⟩, hz⟩
  · have hmeasure := (hLip.mono (show V ∩ S ⊆ V from zq)).hausdorffMeasure_image_le
      (d := 1) (by norm_num)
    apply hmeasure.trans_lt
    rw [qe]
    exact x5 (by simp) ((measure_mono z9).trans_lt hS)

/-- The Hausdorff length is finite when the unit circle contains no critical
value. The singular critical-level case is a separate proof obligation. -/
theorem length_lt_top_of_regular_level (p : ℂ[X]) (hn : 0 < p.natDegree)
    (hregular : ∀ z ∈ lemniscate p, p.derivative.eval z ≠ 0) :
    length p < ⊤ := by
  apply (isCompact_lemniscate p hn).measure_lt_top_of_nhdsWithin
  intro z hz
  have h := finiteAtFilter_preimage_of_nonzero_derivative p.eval z (p.derivative.eval z)
    (p.hasStrictDerivAt z) (hregular z hz) (Metric.sphere 0 1)
    (hausdorffMeasure_unitCircle_le.trans_lt ze)
  rwa [← lemniscate_eq_preimage_sphere] at h

end EHP
end
end

-- ===== EHP.RegularCovering =====


section

noncomputable section

open Polynomial Topology Filter
open scoped Topology

namespace EHP

/-- A polynomial is a local homeomorphism above every regular value. -/
theorem polynomial_isLocalHomeomorphOn_regular (p : ℂ[X]) :
    IsLocalHomeomorphOn p.eval (p.eval ⁻¹' (criticalValues p)ᶜ) := by
  intro z hz
  have hd : p.derivative.eval z ≠ 0 := by
    intro hzero
    exact hz ⟨z, hzero, rfl⟩
  let hf := (p.hasStrictDerivAt z).hasStrictFDerivAt_equiv hd
  exact ⟨hf.toOpenPartialHomeomorph p.eval, hf.mem_toOpenPartialHomeomorph_source, rfl⟩

/-- The full inverse image, with every sheet included, is a finite covering
away from the critical values. -/
theorem polynomial_isCoveringMapOn_regular (p : ℂ[X]) (hn : 0 < p.natDegree) :
    IsCoveringMapOn p.eval (criticalValues p)ᶜ := by
  have hclosed := (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isClosedMap
  apply hclosed.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro w hw
    change xh {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  · exact polynomial_isLocalHomeomorphOn_regular p

/-- The derivative of any inverse chart is the reciprocal of the
polynomial derivative at its preimage. -/
theorem inverse_chart_hasStrictDerivAt (p : ℂ[X]) (e : OpenPartialHomeomorph ℂ ℂ)
    (he : (e : ℂ → ℂ) = p.eval) (w : ℂ) (hw : w ∈ e.target)
    (hregular : w ∉ criticalValues p) :
    HasStrictDerivAt e.symm (p.derivative.eval (e.symm w))⁻¹ w := by
  have hd : p.derivative.eval (e.symm w) ≠ 0 := by
    intro hzero
    apply hregular
    refine ⟨e.symm w, hzero, ?_⟩
    calc
      p.eval (e.symm w) = e (e.symm w) := congrFun he.symm _
      _ = w := e.right_inv hw
  apply e.hasStrictDerivAt_symm hw hd
  simpa only [he] using p.hasStrictDerivAt (e.symm w)

end EHP
end
end

-- ===== EHP.LocalPower =====


section

noncomputable section

open Polynomial

namespace EHP

/-- A polynomial has the local normal form of a power map at every point.
The coordinate has nonzero derivative, even at a multiple critical point.
The power identity is global; the chosen coordinate is differentiable locally. -/
theorem exists_local_power_coordinate (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
    ∃ (m : ℕ) (φ : ℂ → ℂ) (b : ℂ),
      0 < m ∧ b ≠ 0 ∧ φ ζ = 0 ∧ HasStrictDerivAt φ b ζ ∧
      ∀ z, p.eval z = φ z ^ m + p.eval ζ := by
  classical
  let q : ℂ[X] := p - C (p.eval ζ)
  have hq : q ≠ 0 := by
    intro hq
    have hp : p = C (p.eval ζ) := sub_eq_zero.mp hq
    have hdeg := congrArg Polynomial.natDegree hp
    rw [natDegree_C] at hdeg
    omega
  let m : ℕ := q.rootMultiplicity ζ
  have hm : 0 < m := (rootMultiplicity_pos hq).mpr (by simp [IsRoot, q])
  obtain ⟨g, hg, hgn⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq ζ
  have hgv : g.eval ζ ≠ 0 := by
    intro hz
    exact hgn (dvd_iff_isRoot.mpr hz)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (g.eval ζ) hm
  have hbne : b ≠ 0 := by
    intro h
    simp [h, hm.ne'] at hb
    exact hgv hb.symm
  let φ : ℂ → ℂ := fun z => (z - ζ) * b * ((g.eval z / g.eval ζ) ^ ((m : ℂ)⁻¹))
  have hroot := ((g.hasStrictDerivAt ζ).div_const (g.eval ζ)).cpow_const
    (c := (m : ℂ)⁻¹) (by simp [hgv, zt])
  have hlinear : HasStrictDerivAt (fun z : ℂ => z - ζ) 1 ζ := by
    simpa using! (hasStrictDerivAt_id ζ).sub (hasStrictDerivAt_const ζ ζ)
  have hd : HasStrictDerivAt φ b ζ := by
    convert (hlinear.mul_const b).mul hroot using 1 <;> first | rfl | simp [hgv]
  refine ⟨m, φ, b, hm, hbne, by simp [φ], hd, ?_⟩
  intro z
  have he := congrArg (fun r : ℂ[X] => r.eval z) hg
  simp only [q, eval_sub, eval_C, eval_mul, eval_pow, eval_X] at he
  have hp : φ z ^ m = (z - ζ) ^ m * g.eval z := by
    dsimp [φ]
    rw [mul_pow, mul_pow, xs _ hm.ne', hb]
    field_simp [hgv]
  rw [hp]
  exact sub_eq_iff_eq_add.mp he

end EHP
end
end

-- ===== EHP.PowerCurves =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

/-- Local differentiability gives a finite-length image of a compact,
finite-length set. No arc-integral identity is used here. -/
theorem hausdorffMeasure_image_lt_top_of_strictDerivAt
    (f : ℂ → ℂ) (S : Set ℂ) (hcompact : IsCompact S)
    (hfinite : μH[1] S < ⊤)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    μH[1] (f '' S) < ⊤ := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hcompact
  apply (hK.hausdorffMeasure_image_le (d := 1) (by norm_num)).trans_lt
  rw [qe]
  exact x5 (by simp) hfinite

theorem complex_sqrt_of_nonneg (s : ℝ) (hs : 0 ≤ s) :
    (s : ℂ) ^ (2⁻¹ : ℂ) = (qd s : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hs]
  norm_num

/-- The two radial directions solving the unit-circle equation after taking
the modulus. Only the values on the real interval [0,1] are used. -/
def radialBase (m : ℕ) (σ z : ℂ) : ℂ :=
  -(z ^ m) / 2 + σ * (1 - z ^ (2 * m) / 4) ^ (2⁻¹ : ℂ)

def radialArm (m : ℕ) (σ z : ℂ) : ℂ :=
  z * radialBase m σ z ^ ((m : ℂ)⁻¹)

theorem radialBase_real (m : ℕ) (σ : ℂ) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    radialBase m σ r = -(r : ℂ) ^ m / 2 +
      σ * (qd (1 - r ^ (2 * m) / 4) : ℂ) := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hs : 0 ≤ 1 - r ^ (2 * m) / 4 := by linarith
  unfold radialBase
  rw [show (1 - (r : ℂ) ^ (2 * m) / 4) =
    ((1 - r ^ (2 * m) / 4 : ℝ) : ℂ) by push_cast; rfl,
    complex_sqrt_of_nonneg _ hs]

theorem radialBase_mem_slitPlane (m : ℕ) (σ : ℂ)
    (hσ : σ = z0 ∨ σ = -z0) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    radialBase m σ r ∈ zt := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hs : 0 < qd (1 - r ^ (2 * m) / 4) :=
    Real.sqrt_pos.mpr (by linarith)
  rw [radialBase_real m σ r hr, Complex.mem_slitPlane_iff]
  right
  rcases hσ with rfl | rfl <;> simpa [← zp] using hs.ne'

theorem radialArm_hasStrictDerivAt (m : ℕ) (σ : ℂ)
    (hσ : σ = z0 ∨ σ = -z0) (r : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ d, HasStrictDerivAt (radialArm m σ) d (r : ℂ) := by
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hinner : (1 - (r : ℂ) ^ (2 * m) / 4) ∈ zt := by
    left
    simp only [Complex.sub_re, jk, Complex.div_ofNat_re,
      ← zp, x7]
    linarith
  have hpow := (hasStrictDerivAt_id (r : ℂ)).pow (2 * m)
  have hroot := (hpow.div_const (4 : ℂ)).const_sub (1 : ℂ)
  have hroot' := hroot.cpow_const (c := (2⁻¹ : ℂ)) hinner
  have hb := (((hasStrictDerivAt_id (r : ℂ)).pow m).neg.div_const (2 : ℂ)).add
    (hroot'.const_mul σ)
  have hb' : ∃ d, HasStrictDerivAt (radialBase m σ) d (r : ℂ) := by
    exact ⟨_, hb⟩
  obtain ⟨d, hd⟩ := hb'
  have ha := hd.cpow_const (c := ((m : ℂ)⁻¹)) (radialBase_mem_slitPlane m σ hσ r hr)
  exact ⟨_, (hasStrictDerivAt_id (r : ℂ)).mul ha⟩

theorem radialArm_image_finite (m : ℕ) (σ : ℂ)
    (hσ : σ = z0 ∨ σ = -z0) :
    μH[1] ((radialArm m σ) '' (z5 '' Set.Icc (0 : ℝ) 1)) < ⊤ := by
  apply hausdorffMeasure_image_lt_top_of_strictDerivAt
  · exact isCompact_Icc.image z2
  · rw [zk.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, zj]
  · rintro z ⟨r, hr, rfl⟩
    exact radialArm_hasStrictDerivAt m σ hσ r hr

/-- Every point of the power-model curve in the unit disk belongs to one
of the radial arms, up to multiplication by an m-th root of unity. -/
theorem exists_radialArm_representation (m : ℕ) (hm : 0 < m) (z : ℂ)
    (hz : ‖z ^ m + 1‖ = 1) (hzbound : ‖z‖ ≤ 1) :
    ∃ σ u : ℂ, (σ = z0 ∨ σ = -z0) ∧ u ^ m = 1 ∧
      z = u * radialArm m σ (‖z‖ : ℂ) := by
  let r : ℝ := ‖z‖
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hzbound⟩
  have hp : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hsq : (qd (1 - r ^ (2 * m) / 4)) ^ 2 =
      1 - r ^ (2 * m) / 4 := Real.sq_sqrt (by linarith)
  have hnorm := qm (z ^ m)
  have hcircle := qm (z ^ m + 1)
  rw [hz] at hcircle
  simp only [j2, Complex.add_re, jl,
    jk, Complex.one_im] at hcircle hnorm
  rw [norm_pow] at hnorm
  change (z ^ m).re * (z ^ m).re + (z ^ m).im * (z ^ m).im = (r ^ m) ^ 2 at hnorm
  have hre : (z ^ m).re = -(r ^ m) ^ 2 / 2 := by nlinarith
  have hpow : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [qt, pow_mul]
  have him : (z ^ m).im ^ 2 =
      (r ^ m * qd (1 - r ^ (2 * m) / 4)) ^ 2 := by
    rw [mul_pow, hsq, hpow]
    rw [hre] at hnorm
    nlinarith
  obtain ⟨σ, hσ, hbase⟩ : ∃ σ : ℂ, (σ = z0 ∨ σ = -z0) ∧
      z ^ m = (r : ℂ) ^ m * radialBase m σ r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with him | him
    · refine ⟨z0, Or.inl rfl, ?_⟩
      rw [radialBase_real m z0 r hr]
      apply zy <;> simp [xy, zg, ← zp, hre, him]
      ring
    · refine ⟨-z0, Or.inr rfl, ?_⟩
      rw [radialBase_real m (-z0) r hr]
      apply zy <;> simp [xy, zg, ← zp, hre, him]
      ring
  have ha : (radialArm m σ r) ^ m = z ^ m := by
    rw [radialArm, mul_pow, xs _ hm.ne']
    exact hbase.symm
  by_cases hz0 : z = 0
  · refine ⟨σ, 1, hσ, by simp, ?_⟩
    simp [hz0, radialArm]
  · have hane : radialArm m σ r ≠ 0 := by
      intro h
      rw [h, zero_pow hm.ne'] at ha
      exact pow_ne_zero _ hz0 ha.symm
    refine ⟨σ, z / radialArm m σ r, hσ, ?_, ?_⟩
    · rw [div_pow, ha, div_self (pow_ne_zero _ hz0)]
    · exact (div_mul_cancel₀ z hane).symm

theorem hausdorffMeasure_mul_image_lt_top (u : ℂ) (S : Set ℂ)
    (hS : μH[1] S < ⊤) : μH[1] ((fun z : ℂ => u * z) '' S) < ⊤ := by
  have hLip : LipschitzWith ‖u‖₊ (fun z : ℂ => u * z) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [dist_eq_norm, ← mul_sub]
  apply (hLip.hausdorffMeasure_image_le (d := 1) (by norm_num) S).trans_lt
  rw [qe]
  exact x5 (by simp) hS

theorem power_curve_in_unitDisk_finite (m : ℕ) (hm : 0 < m) :
    μH[1] {z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ m + 1‖ = 1} < ⊤ := by
  let A : Set ℂ := (radialArm m z0 '' (z5 '' Set.Icc (0 : ℝ) 1)) ∪
    (radialArm m (-z0) '' (z5 '' Set.Icc (0 : ℝ) 1))
  have hA : μH[1] A < ⊤ := measure_union_lt_top
    (radialArm_image_finite m z0 (Or.inl rfl))
    (radialArm_image_finite m (-z0) (Or.inr rfl))
  have hroots : xh {u : ℂ | u ^ m = 1} := by
    have hpoly : (X ^ m - 1 : ℂ[X]) ≠ 0 := by
      apply ne_zero_of_natDegree_gt (n := 0)
      simpa only [← C_1, natDegree_X_pow_sub_C] using hm
    simpa [IsRoot, sub_eq_zero] using finite_setOfPred_isRoot hpoly
  have hU : μH[1] (⋃ u ∈ {u : ℂ | u ^ m = 1}, (fun z => u * z) '' A) < ⊤ :=
    measure_biUnion_lt_top hroots (fun u _ => hausdorffMeasure_mul_image_lt_top u A hA)
  apply lt_of_le_of_lt (measure_mono ?_) hU
  rintro z ⟨hzbound, hz⟩
  obtain ⟨σ, u, hσ, hu, heq⟩ := exists_radialArm_representation m hm z hz hzbound
  refine z3.mpr ⟨u, z3.mpr ⟨hu, ?_⟩⟩
  refine ⟨radialArm m σ (‖z‖ : ℂ), ?_, heq.symm⟩
  have hmem : (‖z‖ : ℂ) ∈ z5 '' Set.Icc (0 : ℝ) 1 :=
    ⟨‖z‖, ⟨norm_nonneg _, hzbound⟩, rfl⟩
  rcases hσ with rfl | rfl
  · exact Or.inl ⟨_, hmem, rfl⟩
  · exact Or.inr ⟨_, hmem, rfl⟩

theorem length_power_add_one_lt_top (m : ℕ) (hm : 0 < m) :
    length (X ^ m + 1 : ℂ[X]) < ⊤ := by
  have hn : 0 < (X ^ m + 1 : ℂ[X]).natDegree := by
    have hXC : (X ^ m + 1 : ℂ[X]) = X ^ m + C 1 := by simp
    rw [hXC, natDegree_X_pow_add_C]; exact hm
  apply (isCompact_lemniscate (X ^ m + 1) hn).measure_lt_top_of_nhdsWithin
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    refine ⟨{z : ℂ | ‖z‖ ≤ 1 ∧ ‖z ^ m + 1‖ = 1}, ?_,
      power_curve_in_unitDisk_finite m hm⟩
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hzball
    intro hzcurve
    exact ⟨le_of_lt (by simpa using hzball), by simpa [lemniscate] using hzcurve⟩
  · have hderiv : (X ^ m + 1 : ℂ[X]).derivative.eval z ≠ 0 := by
      simpa [derivative_pow] using mul_ne_zero (je.mpr hm.ne' : (m : ℂ) ≠ 0)
        (pow_ne_zero (m - 1) hz0)
    have h := finiteAtFilter_preimage_of_nonzero_derivative
      (X ^ m + 1 : ℂ[X]).eval z ((X ^ m + 1 : ℂ[X]).derivative.eval z)
      ((X ^ m + 1 : ℂ[X]).hasStrictDerivAt z) hderiv (Metric.sphere 0 1)
      (hausdorffMeasure_unitCircle_le.trans_lt ze)
    rwa [← lemniscate_eq_preimage_sphere] at h

theorem length_model_lt_top (m : ℕ) (hm : 0 < m) : length (model m) < ⊤ := by
  have h := length_extremalPolynomial m hm 0 (-1) (by norm_num)
  have heq : length (X ^ m + 1 : ℂ[X]) = length (model m) := by
    simpa [extremalPolynomial] using h
  rw [← heq]
  exact length_power_add_one_lt_top m hm

theorem length_power_add_unit_lt_top (m : ℕ) (hm : 0 < m) (v : ℂ) (hv : ‖v‖ = 1) :
    length (X ^ m + C v : ℂ[X]) < ⊤ := by
  have h := length_extremalPolynomial m hm 0 (-v) (by simpa using hv)
  have heq : length (X ^ m + C v : ℂ[X]) = length (model m) := by
    simpa [extremalPolynomial] using h
  rw [heq]
  exact length_model_lt_top m hm

end EHP
end
end

-- ===== EHP.LengthFiniteness =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

/-- Every nonconstant polynomial lemniscate has finite geometric length,
including levels through multiple critical points. -/
theorem length_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree) : length p < ⊤ := by
  apply (isCompact_lemniscate p hn).measure_lt_top_of_nhdsWithin
  intro ζ hζ
  obtain ⟨m, φ, b, hm, hb, hφ0, hφ, hnormal⟩ := exists_local_power_coordinate p hn ζ
  have hv : ‖p.eval ζ‖ = 1 := hζ
  have hfinite := length_power_add_unit_lt_top m hm (p.eval ζ) hv
  have heq : φ ⁻¹' lemniscate (X ^ m + C (p.eval ζ)) = lemniscate p := by
    ext z
    simp only [zo, lemniscate, zc, eval_add, eval_pow,
      eval_X, eval_C]
    rw [hnormal z]
  have h := finiteAtFilter_preimage_of_nonzero_derivative φ ζ b hφ hb
    (lemniscate (X ^ m + C (p.eval ζ))) hfinite
  rwa [heq] at h

/-- The exact general finiteness target, separate from the extremal inequality. -/
theorem lengthFiniteness : LengthFiniteness := by
  intro p hn
  exact length_lt_top p hn

end EHP
end
end

-- ===== EHP.HausdorffDistortion =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace EHP

/-- A complex derivative controls the distortion of Hausdorff length on
every sufficiently small subset, rather than just on a chosen curve. -/
theorem exists_local_hausdorff_upper_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (K : ℝ≥0) (hK : ‖d‖₊ < K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] (f '' S) ≤ (K : ℝ≥0∞) * μH[1] S := by
  obtain ⟨U, hU, hLip⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  refine ⟨U, hU, fun S hS => ?_⟩
  simpa using (hLip.mono hS).hausdorffMeasure_image_le (d := 1) (by norm_num)

/-- The reverse bound follows from the local inverse. The constants may be
chosen arbitrarily close to the reciprocal derivative norm. -/
theorem exists_local_hausdorff_lower_bound (f : ℂ → ℂ) (x d : ℂ)
    (hf : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (K : ℝ≥0) (hK : ‖d⁻¹‖₊ < K) :
    ∃ U ∈ 𝓝 x, ∀ S ⊆ U, μH[1] S ≤ (K : ℝ≥0∞) * μH[1] (f '' S) := by
  let g := hf.localInverse f d x hd
  have hg : HasStrictDerivAt g d⁻¹ (f x) := hf.to_localInverse hd
  obtain ⟨V, hV, hLip⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt K
    (by simpa using hK)
  let U := {z | g (f z) = z} ∩ f ⁻¹' V
  have hU : U ∈ 𝓝 x := inter_mem (hf.eventually_left_inverse hd)
    (hf.hasDerivAt.continuousAt.preimage_mem_nhds hV)
  refine ⟨U, hU, fun S hS => ?_⟩
  have himage : f '' S ⊆ V := by
    rintro w ⟨z, hz, rfl⟩
    exact (hS hz).2
  have hinverse : g '' (f '' S) = S := by
    ext z
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      have hyinv : g (f y) = y := (hS hy).1
      rw [hyinv]
      exact hy
    · intro hz
      exact ⟨f z, ⟨z, hz, rfl⟩, (hS hz).1⟩
  have h := (hLip.mono himage).hausdorffMeasure_image_le (d := 1) (by norm_num)
  simpa [hinverse] using h

end EHP
end
end

-- ===== EHP.ImageLengthMeasure =====


section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace EHP

/-- Pull geometric image length back to the original compact set. -/
def imageLengthMeasure (f : ℂ → ℂ) (S : Set ℂ) : Measure ℂ :=
  Measure.map (fun z : S => (z : ℂ))
    ((μH[1] : Measure ℂ).comap (fun z : S => f z))

theorem imageLengthMeasure_apply (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : z7 f S)
    (A : Set ℂ) (hA : MeasurableSet A) :
    imageLengthMeasure f S A = μH[1] (f '' (A ∩ S)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hemb : MeasurableEmbedding (fun z : S => f z) :=
    (hf.domRestrict.isClosedEmbedding (qq.mp hinj)).measurableEmbedding
  unfold imageLengthMeasure
  rw [Measure.map_apply measurable_subtype_coe hA, hemb.comap_apply]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
    exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
  · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
    exact ⟨⟨w, hwS⟩, hwA, rfl⟩

theorem imageLengthMeasure_le (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : z7 f S)
    (K : ℝ≥0) (hLip : LipschitzOnWith K f S) :
    imageLengthMeasure f S ≤ (K : ℝ≥0∞) • (μH[1] : Measure ℂ).restrict S := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [imageLengthMeasure_apply f S hS hLip.continuousOn hinj A hA,
    Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
  simpa using (hLip.mono (show A ∩ S ⊆ S from z9)).hausdorffMeasure_image_le
    (d := 1) (by norm_num)

theorem imageLengthMeasure_absolutelyContinuous (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hinj : z7 f S)
    (hf : ∀ z ∈ S, ∃ d, HasStrictDerivAt f d z) :
    imageLengthMeasure f S ≪ (μH[1] : Measure ℂ).restrict S := by
  have hlocal : LocallyLipschitzOn S f := by
    intro z hz
    obtain ⟨d, hd⟩ := hf z hz
    obtain ⟨K, V, hV, hLip⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  obtain ⟨K, hK⟩ := hlocal.exists_lipschitzOnWith_of_compact hS
  exact Measure.absolutelyContinuous_of_le_smul (imageLengthMeasure_le f S hS hinj K hK)

end EHP
end
end

-- ===== EHP.ConformalLength =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

theorem ennreal_le_coe_of_upper_bounds (a : ℝ≥0∞) (b : ℝ≥0)
    (h : ∀ K : ℝ≥0, b < K → a ≤ K) : a ≤ b := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  induction c using ENNReal.recTopCoe with
  | top => exact le_top
  | coe K => exact h K (ENNReal.coe_lt_coe.mp hc)

/-- Any limit of local image/source length ratios equals the modulus of
the conformal derivative. This is a pointwise statement on the support
of the source length measure. -/
theorem image_length_ratio_limit (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hf : ContinuousOn f S) (hinj : z7 f S)
    (x d : ℂ) (hderiv : HasStrictDerivAt f d x) (hd : d ≠ 0)
    (hx : x ∈ ((μH[1] : Measure ℂ).restrict S).support)
    (L : ℝ≥0∞)
    (hlim : Tendsto (fun r : ℝ => imageLengthMeasure f S (closedBall x r) /
      ((μH[1] : Measure ℂ).restrict S) (closedBall x r)) (𝓝[>] 0) (𝓝 L)) :
    L = (‖d‖₊ : ℝ≥0∞) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hpos (r : ℝ) (hr : 0 < r) : μ (closedBall x r) ≠ 0 := by
    exact ((Measure.mem_support_iff_forall x).mp hx _ (closedBall_mem_nhds x hr)).ne'
  have hupper : L ≤ (‖d‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_upper_bound f x d hderiv K hK
    apply le_of_tendsto hlim
    filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hrU hrpos
    rw [ENNReal.div_le_iff (hpos r hrpos) (measure_ne_top μ _)]
    rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
      Measure.restrict_apply isClosed_closedBall.measurableSet]
    exact hbound _ (zq.trans hrU)
  have hlower : L⁻¹ ≤ (‖d⁻¹‖₊ : ℝ≥0∞) := by
    apply ennreal_le_coe_of_upper_bounds
    intro K hK
    have hK0 : K ≠ 0 := (lt_of_le_of_lt zero_le hK).ne'
    obtain ⟨U, hU, hbound⟩ := exists_local_hausdorff_lower_bound f x d hderiv hd K hK
    have hlow : (K : ℝ≥0∞)⁻¹ ≤ L := by
      apply ge_of_tendsto hlim
      filter_upwards [(eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with r hrU hrpos
      apply (ENNReal.le_div_iff_mul_le (Or.inl (hpos r hrpos))
        (Or.inl (measure_ne_top μ _))).mpr
      apply (ENNReal.inv_mul_le_iff (by exact_mod_cast hK0) (by simp)).mpr
      rw [imageLengthMeasure_apply f S hS hf hinj _ isClosed_closedBall.measurableSet,
        Measure.restrict_apply isClosed_closedBall.measurableSet]
      exact hbound _ (zq.trans hrU)
    simpa using j8.mpr hlow
  have hnorm : (‖d⁻¹‖₊ : ℝ≥0∞) = (‖d‖₊ : ℝ≥0∞)⁻¹ := by
    rw [nnnorm_inv, qf (by simpa using hd)]
  rw [hnorm] at hlower
  exact le_antisymm hupper (j8.mp hlower)

/-- The image length, pulled back to the source, has density equal to
the modulus of the conformal derivative. -/
theorem imageLengthMeasure_eq_withDensity
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : z7 f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) :
    imageLengthMeasure f S =
      ((μH[1] : Measure ℂ).restrict S).withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) := by
  let μ := (μH[1] : Measure ℂ).restrict S
  let ν := imageLengthMeasure f S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfinite.ne
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hfiniteImage : μH[1] (f '' S) < ⊤ :=
    hausdorffMeasure_image_lt_top_of_strictDerivAt f S hS hfinite
      (fun z hz => ⟨df z, hderiv z hz⟩)
  let : IsFiniteMeasure ν := ⟨by
    change imageLengthMeasure f S qh < ⊤
    rw [imageLengthMeasure_apply f S hS hf hinj _ MeasurableSet.univ, qi]
    exact hfiniteImage⟩
  have hrn : ν.rnDeriv μ =ᵐ[μ] fun z => (‖df z‖₊ : ℝ≥0∞) := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν μ, μ.support_mem_ae,
      ae_restrict_mem hS.measurableSet] with z hzlim hzsupport hzS
    exact image_length_ratio_limit f S hS hfinite hf hinj z (df z)
      (hderiv z hzS) (hdf z hzS) hzsupport _ hzlim
  have habs : ν ≪ μ := imageLengthMeasure_absolutelyContinuous f S hS hinj
    (fun z hz => ⟨df z, hderiv z hz⟩)
  have hmeasure : μ.withDensity (fun z => (‖df z‖₊ : ℝ≥0∞)) = ν :=
    (withDensity_congr_ae hrn.symm).trans (Measure.withDensity_rnDeriv_eq ν μ habs)
  exact hmeasure.symm

/-- The exact change in geometric length under an injective conformal map
on a compact finite-length set. It includes singular source curves. -/
theorem hausdorffMeasure_image_eq_lintegral_deriv
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : z7 f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) :
    μH[1] (f '' S) = ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hmass := congrArg (fun ρ : Measure ℂ => ρ qh)
    (imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf).symm
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmass
  rw [imageLengthMeasure_apply f S hS hf hinj _ MeasurableSet.univ, qi] at hmass
  exact hmass.symm

/-- The same identity on arbitrary Borel pieces of the compact source set.
This permits disjoint partitions of a target curve into inverse charts. -/
theorem hausdorffMeasure_image_inter_eq_lintegral_deriv
    (f df : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S) (hfinite : μH[1] S < ⊤)
    (hinj : z7 f S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (f '' (A ∩ S)) =
      ∫⁻ z in A ∩ S, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hmass := congrArg (fun ρ : Measure ℂ => ρ A)
    (imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf)
  rw [imageLengthMeasure_apply f S hS hf hinj A hA, withDensity_apply _ hA,
    Measure.restrict_restrict hA] at hmass
  exact hmass

theorem lemniscate_image_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f df : ℂ → ℂ) (hinj : z7 f (lemniscate p))
    (hderiv : ∀ z ∈ lemniscate p, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ lemniscate p, df z ≠ 0) :
    μH[1] (f '' lemniscate p) =
      ∫⁻ z in lemniscate p, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) :=
  hausdorffMeasure_image_eq_lintegral_deriv f df (lemniscate p)
    (isCompact_lemniscate p hn) (length_lt_top p hn) hinj hderiv hdf

end EHP
end
end

-- ===== EHP.InverseLength =====


section

noncomputable section

open Polynomial MeasureTheory Topology Filter
open scoped ENNReal NNReal Topology

namespace EHP

/-- The sum over distinct preimages in the inverse-image length formula.
At a critical preimage the reciprocal modulus is interpreted in ENNReal. -/
def inverseSpeed (p : ℂ[X]) (w : ℂ) : ℝ≥0∞ :=
  ∑' z : p.eval ⁻¹' {w}, (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹

section Branches

variable {I : Type*} [TopologicalSpace I] (p : ℂ[X]) (e : Bundle.Trivialization I p.eval)

def inverseBranch (i : I) (w : ℂ) : ℂ := e.toOpenPartialHomeomorph.symm (w, i)

theorem eval_inverseBranch (i : I) (w : ℂ) (hw : w ∈ e.baseSet) :
    p.eval (inverseBranch p e i w) = w := e.proj_symm_apply' hw

theorem inverseBranch_injOn (i : I) : z7 (inverseBranch p e i) e.baseSet := by
  intro w hw v hv heq
  simpa only [eval_inverseBranch p e i w hw, eval_inverseBranch p e i v hv]
    using congrArg p.eval heq

theorem inverseBranch_hasStrictDerivAt (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
    (hregular : w ∉ criticalValues p) :
    HasStrictDerivAt (inverseBranch p e i)
      (p.derivative.eval (inverseBranch p e i w))⁻¹ w := by
  apply (p.hasStrictDerivAt (inverseBranch p e i w)).of_local_left_inverse
    (e.continuousAt_symm_prodMk_left hw)
  · intro hzero
    exact hregular ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w hw⟩
  · filter_upwards [e.open_baseSet.mem_nhds hw] with v hv
    exact eval_inverseBranch p e i v hv

theorem inverseBranch_derivative_ne_zero (i : I) (w : ℂ) (hw : w ∈ e.baseSet)
    (hregular : w ∉ criticalValues p) :
    (p.derivative.eval (inverseBranch p e i w))⁻¹ ≠ 0 := by
  apply inv_ne_zero
  intro hzero
  exact hregular ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w hw⟩

theorem preimage_eq_iUnion_inverseBranch (S : Set ℂ) (hS : S ⊆ e.baseSet) :
    p.eval ⁻¹' S = ⋃ i : I, inverseBranch p e i '' S := by
  ext z
  constructor
  · intro hz
    refine z3.mpr ⟨(e z).2, p.eval z, hz, ?_⟩
    exact e.symm_apply_mk_proj (e.mem_source.mpr (hS hz))
  · intro hz
    obtain ⟨i, w, hw, rfl⟩ := z3.mp hz
    simpa only [zo, eval_inverseBranch p e i w (hS hw)] using hw

theorem inverseBranch_images_pairwiseDisjoint (S : Set ℂ) (hS : S ⊆ e.baseSet) :
    Pairwise (fun i j : I => Disjoint (inverseBranch p e i '' S) (inverseBranch p e j '' S)) := by
  intro i j hij
  apply zh.mpr
  rintro z ⟨w, hw, rfl⟩ ⟨v, hv, heq⟩
  have h := congrArg e heq
  change e (e.toOpenPartialHomeomorph.symm (v, j)) =
    e (e.toOpenPartialHomeomorph.symm (w, i)) at h
  rw [e.apply_symm_apply' (hS hv), e.apply_symm_apply' (hS hw)] at h
  exact hij (congrArg Prod.snd h).symm

theorem inverseSpeed_eq_tsum_branches (w : ℂ) (hw : w ∈ e.baseSet) :
    inverseSpeed p w =
      ∑' i : I, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹ := by
  exact ((e.preimageSingletonHomeomorph hw).toEquiv.symm.tsum_eq
    (fun z : p.eval ⁻¹' {w} => (‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹)).symm

end Branches

/-- Borel pieces of a compact set remain Borel under an injective
continuous parameterization. -/
theorem measurableSet_image_inter_compact (f : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hf : ContinuousOn f S) (hinj : z7 f S)
    (A : Set ℂ) (hA : MeasurableSet A) : MeasurableSet (f '' (A ∩ S)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hemb : MeasurableEmbedding (fun z : S => f z) :=
    (hf.domRestrict.isClosedEmbedding (qq.mp hinj)).measurableEmbedding
  have himage : (fun z : S => f z) '' (Subtype.val ⁻¹' A) = f '' (A ∩ S) := by
    ext z
    constructor
    · rintro ⟨⟨w, hwS⟩, hwA, rfl⟩
      exact ⟨w, ⟨hwA, hwS⟩, rfl⟩
    · rintro ⟨w, ⟨hwA, hwS⟩, rfl⟩
      exact ⟨⟨w, hwS⟩, hwA, rfl⟩
  rw [← himage]
  exact hemb.measurableSet_image' (measurable_subtype_coe hA)

/-- A local inverse-image formula on Borel pieces, so that different
covering neighborhoods may subsequently be joined without overlap. -/
theorem inverse_length_inter_in_trivialization {I : Type*} [TopologicalSpace I] [Countable I]
    (p : ℂ[X]) (e : Bundle.Trivialization I p.eval) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hbase : S ⊆ e.baseSet)
    (hregular : S ⊆ (criticalValues p)ᶜ) (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (p.eval ⁻¹' (A ∩ S)) =
      ∫⁻ w in A ∩ S, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have hcont (i : I) : ContinuousOn (inverseBranch p e i) S :=
    e.continuousOn_symm_prodMk_left.mono hbase
  have hbranch (i : I) : μH[1] (inverseBranch p e i '' (A ∩ S)) =
      ∫⁻ w in A ∩ S, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹
        ∂(μH[1] : Measure ℂ) := by
    rw [hausdorffMeasure_image_inter_eq_lintegral_deriv _
      (fun w => (p.derivative.eval (inverseBranch p e i w))⁻¹) S hS hfinite
      ((inverseBranch_injOn p e i).mono hbase)
      (fun w hw => inverseBranch_hasStrictDerivAt p e i w (hbase hw) (hregular hw))
      (fun w hw => inverseBranch_derivative_ne_zero p e i w (hbase hw) (hregular hw)) A hA]
    apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
    intro w hw
    have hd : p.derivative.eval (inverseBranch p e i w) ≠ 0 := by
      intro hzero
      exact hregular hw.2 ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w (hbase hw.2)⟩
    dsimp only
    rw [nnnorm_inv, qf (by simpa using hd)]
  rw [preimage_eq_iUnion_inverseBranch p e (A ∩ S) (z9.trans hbase),
    measure_iUnion (inverseBranch_images_pairwiseDisjoint p e (A ∩ S)
      (z9.trans hbase))
      (fun i => measurableSet_image_inter_compact _ S hS (hcont i)
        ((inverseBranch_injOn p e i).mono hbase) A hA)]
  simp_rw [hbranch]
  rw [← lintegral_tsum]
  · apply setLIntegral_congr_fun (hA.inter hS.measurableSet)
    intro w hw
    exact (inverseSpeed_eq_tsum_branches p e w (hbase hw.2)).symm
  · intro i
    have hc : ContinuousOn (fun w => p.derivative.eval (inverseBranch p e i w)) (A ∩ S) :=
      p.derivative.continuous.comp_continuousOn ((hcont i).mono z9)
    exact hc.enorm.inv.aemeasurable (hA.inter hS.measurableSet)

/-- In a single covering neighborhood all sheets contribute to the
geometric inverse-image length. -/
theorem inverse_length_in_trivialization {I : Type*} [TopologicalSpace I] [Countable I]
    (p : ℂ[X]) (e : Bundle.Trivialization I p.eval) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hbase : S ⊆ e.baseSet)
    (hregular : S ⊆ (criticalValues p)ᶜ) :
    μH[1] (p.eval ⁻¹' S) = ∫⁻ w in S, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have hcont (i : I) : ContinuousOn (inverseBranch p e i) S :=
    e.continuousOn_symm_prodMk_left.mono hbase
  have hbranch (i : I) : μH[1] (inverseBranch p e i '' S) =
      ∫⁻ w in S, (‖p.derivative.eval (inverseBranch p e i w)‖₊ : ℝ≥0∞)⁻¹
        ∂(μH[1] : Measure ℂ) := by
    rw [hausdorffMeasure_image_eq_lintegral_deriv _
      (fun w => (p.derivative.eval (inverseBranch p e i w))⁻¹) S hS hfinite
      ((inverseBranch_injOn p e i).mono hbase)
      (fun w hw => inverseBranch_hasStrictDerivAt p e i w (hbase hw) (hregular hw))
      (fun w hw => inverseBranch_derivative_ne_zero p e i w (hbase hw) (hregular hw))]
    apply setLIntegral_congr_fun hS.measurableSet
    intro w hw
    have hd : p.derivative.eval (inverseBranch p e i w) ≠ 0 := by
      intro hzero
      exact hregular hw ⟨inverseBranch p e i w, hzero, eval_inverseBranch p e i w (hbase hw)⟩
    dsimp only
    rw [nnnorm_inv, qf (by simpa using hd)]
  rw [preimage_eq_iUnion_inverseBranch p e S hbase,
    measure_iUnion (inverseBranch_images_pairwiseDisjoint p e S hbase)
      (fun i => (hS.image_of_continuousOn (hcont i)).measurableSet)]
  simp_rw [hbranch]
  rw [← lintegral_tsum]
  · apply setLIntegral_congr_fun hS.measurableSet
    intro w hw
    exact (inverseSpeed_eq_tsum_branches p e w (hbase hw)).symm
  · intro i
    have hc : ContinuousOn (fun w => p.derivative.eval (inverseBranch p e i w)) S :=
      p.derivative.continuous.comp_continuousOn (hcont i)
    exact hc.enorm.inv.aemeasurable hS.measurableSet

end EHP
end
end

-- ===== EHP.InverseLengthGlobal =====


section

noncomputable section

open Polynomial MeasureTheory Topology Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

/-- Length of the inverse image, viewed as a measure on the target. -/
def inverseImageLengthMeasure (p : ℂ[X]) (K : Set ℂ) : Measure ℂ :=
  Measure.map p.eval ((μH[1] : Measure ℂ).restrict (p.eval ⁻¹' K))

theorem inverseImageLengthMeasure_apply (p : ℂ[X]) (K A : Set ℂ)
    (hA : MeasurableSet A) :
    inverseImageLengthMeasure p K A = μH[1] (p.eval ⁻¹' (A ∩ K)) := by
  rw [inverseImageLengthMeasure, Measure.map_apply p.continuous.measurable hA,
    Measure.restrict_apply (p.continuous.measurable hA), Set.preimage_inter]

/-- Local equality of restrictions determines a measure on a Lindelof set. -/
theorem measure_restrict_eq_of_locally_eq (μ ν : Measure ℂ) (S : Set ℂ)
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, U ⊆ S ∧ μ.restrict U = ν.restrict U) :
    μ.restrict S = ν.restrict S := by
  choose U hU hsub heq using h
  obtain ⟨T, hTcount, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hU
  have hUnion : (⋃ x ∈ T, U x.1 x.2) = S := by
    apply q2 _ hcover
    exact Set.iUnion₂_subset fun x _ => hsub x.1 x.2
  rw [← hUnion]
  exact (Measure.restrict_biUnion_congr hTcount).mpr (fun x hx => heq x.1 x.2)

theorem critical_fibers_finite (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (p.eval ⁻¹' criticalValues p).Finite := by
  apply (criticalValues_finite p hn).preimage'
  intro w hw
  change xh {z : ℂ | p.eval z = w}
  exact fiber_finite p hn w

theorem inverseSpeed_continuousAt (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ)
    (hw : w ∉ criticalValues p) : ContinuousAt (inverseSpeed p) w := by
  classical
  have hI : (p.eval ⁻¹' {w}).Finite := by
    change xh {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  let : Nonempty (p.eval ⁻¹' {w}) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
    exact ⟨⟨z, hz⟩⟩
  let hc := polynomial_isCoveringMapOn_regular p hn w hw
  let e := hc.toTrivialization
  have he : w ∈ e.baseSet := hc.mem_toTrivialization_baseSet
  have hcont (i : p.eval ⁻¹' {w}) : ContinuousAt
      (fun v => (‖p.derivative.eval (inverseBranch p e i v)‖₊ : ℝ≥0∞)⁻¹) w :=
    (p.derivative.continuous.continuousAt.comp (e.continuousAt_symm_prodMk_left he)).enorm.inv
  have hsum : ContinuousAt
      (fun v => ∑ i : p.eval ⁻¹' {w},
        (‖p.derivative.eval (inverseBranch p e i v)‖₊ : ℝ≥0∞)⁻¹) w :=
    tendsto_finsetSum _ (fun i _ => hcont i)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with v hv
  simpa only [tsum_fintype] using inverseSpeed_eq_tsum_branches p e v hv

theorem inverseSpeed_measurable (p : ℂ[X]) (hn : 0 < p.natDegree) :
    Measurable (inverseSpeed p) := by
  have hc : ContinuousOn (inverseSpeed p) (criticalValues p)ᶜ :=
    fun w hw => (inverseSpeed_continuousAt p hn w hw).continuousWithinAt
  apply hc.measurable_of_countable_compl
  simpa only [compl_compl] using (criticalValues_finite p hn).countable

/-- Equality of the inverse-image length measure and the inverse-speed
density on the whole set of regular values. -/
theorem inverseImageLengthMeasure_regular (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    (inverseImageLengthMeasure p K).restrict (criticalValues p)ᶜ =
      (((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p)).restrict
        (criticalValues p)ᶜ := by
  apply measure_restrict_eq_of_locally_eq
  intro w hw
  have hI : (p.eval ⁻¹' {w}).Finite := by
    change xh {z : ℂ | p.eval z = w}
    exact fiber_finite p hn w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  let : Nonempty (p.eval ⁻¹' {w}) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
    exact ⟨⟨z, hz⟩⟩
  let hc := polynomial_isCoveringMapOn_regular p hn w hw
  let e := hc.toTrivialization
  have he : w ∈ e.baseSet := hc.mem_toTrivialization_baseSet
  have hnhds : e.baseSet ∩ (criticalValues p)ᶜ ∈ 𝓝 w :=
    jg (e.open_baseSet.mem_nhds he)
      ((criticalValues_finite p hn).isClosed.isOpen_compl.mem_nhds hw)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnhds
  refine ⟨closedBall w r, closedBall_mem_nhds w hr,
    fun z hz => (hball hz).2, ?_⟩
  ext A hA
  rw [Measure.restrict_apply hA,
    inverseImageLengthMeasure_apply p K (A ∩ closedBall w r)
      (hA.inter isClosed_closedBall.measurableSet),
    Measure.restrict_apply hA,
    withDensity_apply _ (hA.inter isClosed_closedBall.measurableSet),
    Measure.restrict_restrict (hA.inter isClosed_closedBall.measurableSet), Set.inter_assoc]
  exact inverse_length_inter_in_trivialization p e (closedBall w r ∩ K)
    ((isCompact_closedBall w r).inter hK)
    ((measure_mono z9).trans_lt hfinite)
    (fun z hz => (hball hz.1).1) (fun z hz => (hball hz.1).2) A hA

/-- The inverse-image arclength formula holds at critical levels as well.
The finitely many critical values and all their finite fibers have zero
one-dimensional Hausdorff measure. -/
theorem inverseImageLengthMeasure_eq_withDensity (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    inverseImageLengthMeasure p K =
      ((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let ν := inverseImageLengthMeasure p K
  let ρ := ((μH[1] : Measure ℂ).restrict K).withDensity (inverseSpeed p)
  have hCV := (criticalValues_finite p hn).measurableSet
  have hnullν : ν (criticalValues p) = 0 := by
    rw [inverseImageLengthMeasure_apply p K _ hCV]
    exact measure_mono_null (Set.preimage_mono zq)
      ((critical_fibers_finite p hn).measure_zero _)
  have hnullρ : ρ (criticalValues p) = 0 := by
    rw [withDensity_apply _ hCV, Measure.restrict_restrict hCV]
    have hnull : μH[1] (criticalValues p ∩ K) = 0 :=
      measure_mono_null zq ((criticalValues_finite p hn).measure_zero _)
    rw [Measure.restrict_zero_set hnull, lintegral_zero_measure]
  calc
    ν = ν.restrict (criticalValues p)ᶜ + ν.restrict (criticalValues p) :=
      (Measure.restrict_compl_add_restrict hCV).symm
    _ = ρ.restrict (criticalValues p)ᶜ + ρ.restrict (criticalValues p) := by
      rw [Measure.restrict_zero_set hnullν, Measure.restrict_zero_set hnullρ]
      exact congrArg (fun μ : Measure ℂ => μ + 0)
        (inverseImageLengthMeasure_regular p hn K hK hfinite)
    _ = ρ := Measure.restrict_compl_add_restrict hCV

theorem inverse_length_compact (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤) :
    μH[1] (p.eval ⁻¹' K) = ∫⁻ w in K, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have h := congrArg (fun μ : Measure ℂ => μ qh)
    (inverseImageLengthMeasure_eq_withDensity p hn K hK hfinite)
  simpa only [inverseImageLengthMeasure_apply p K qh MeasurableSet.univ,
    qi, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h

theorem inverse_length_compact_inter (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hfinite : μH[1] K < ⊤)
    (A : Set ℂ) (hA : MeasurableSet A) :
    μH[1] (p.eval ⁻¹' (A ∩ K)) =
      ∫⁻ w in A ∩ K, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  have h := congrArg (fun μ : Measure ℂ => μ A)
    (inverseImageLengthMeasure_eq_withDensity p hn K hK hfinite)
  simpa only [inverseImageLengthMeasure_apply p K A hA,
    withDensity_apply _ hA, Measure.restrict_restrict hA] using h

/-- The manuscript's inverse-branch integral for the lemniscate itself,
including all critical-level cases. -/
theorem length_eq_inverseSpeed_circle (p : ℂ[X]) (hn : 0 < p.natDegree) :
    length p = ∫⁻ w in sphere (0 : ℂ) 1, inverseSpeed p w ∂(μH[1] : Measure ℂ) := by
  unfold length
  rw [lemniscate_eq_preimage_sphere]
  exact inverse_length_compact p hn _ (isCompact_sphere 0 1)
    (hausdorffMeasure_unitCircle_le.trans_lt ze)

end EHP
end
end

-- ===== EHP.RealMultiplicity =====


section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

/-- A nonzero strict derivative gives an actual injective neighborhood. -/
theorem exists_injective_open_of_strictDeriv (f : ℝ → ℝ) (x d : ℝ)
    (hf : HasStrictDerivAt f d x) (hd : d ≠ 0) :
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ z7 f U := by
  obtain ⟨U, hsub, hopen, hx⟩ := mem_nhds_iff.mp (hf.eventually_left_inverse hd)
  refine ⟨U, hopen, hx, ?_⟩
  intro a ha b hb heq
  calc
    a = hf.localInverse f d x hd (f a) := (hsub ha).symm
    _ = hf.localInverse f d x hd (f b) := congrArg _ heq
    _ = b := hsub hb

/-- Local injectivity on a measurable real set can be organized into a
countable disjoint measurable partition. -/
theorem exists_injective_measurable_partition (f : ℝ → ℝ) (S : Set ℝ)
    (hS : MeasurableSet S)
    (hloc : ∀ x ∈ S, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ z7 f U) :
    ∃ T : ℕ → Set ℝ, (∀ i, MeasurableSet (T i)) ∧
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      (⋃ i, T i) = S ∧ ∀ i, z7 f (T i) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, by simp, by simp [Pairwise], by simp, by simp⟩
  let : Nonempty S := hne.to_subtype
  choose U hopen hmem hinj using (fun x : S => hloc x.1 x.2)
  have hcover : S ⊆ ⋃ x : S, U x := by
    intro x hx
    exact z3.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover
    U hopen hcover
  let V : ℕ → Set ℝ := fun i => U (v i)
  refine ⟨fun i => S ∩ disjointed V i, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hS.inter (MeasurableSet.disjointed (fun j => (hopen (v j)).measurableSet) i)
  · exact pairwise_disjoint_mono (disjoint_disjointed V) (fun _ => z9)
  · rw [← xt, iUnion_disjointed, zi hv]
  · intro i
    exact (hinj (v i)).mono (z9.trans (disjointed_subset V i))

/-- Geometric fiber cardinality, with infinity allowed and no multiplicities
assigned to tangencies. -/
def realFiberCount (f : ℝ → ℝ) (S : Set ℝ) (y : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | x ∈ S ∧ f x = y}.encard : ℝ≥0∞)

/-- On a disjoint injective partition, each fiber is counted by the
indicators of the images of the pieces. -/
theorem realFiberCount_eq_tsum (f : ℝ → ℝ) (S : Set ℝ) (T : ℕ → Set ℝ)
    (hdis : Pairwise (fun i j => Disjoint (T i) (T j)))
    (hcover : (⋃ i, T i) = S) (hinj : ∀ i, z7 f (T i)) (y : ℝ) :
    realFiberCount f S y = ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  classical
  let I : Set ℕ := {i | y ∈ f '' T i}
  let F : Set ℝ := {x | x ∈ S ∧ f x = y}
  have hex : ∀ i : I, ∃ x : ℝ, x ∈ T i.1 ∧ f x = y := fun i => i.2
  choose g hmem hvalue using hex
  let e : I → F := fun i => ⟨g i, ⟨hcover ▸ z3.mpr ⟨i.1, hmem i⟩, hvalue i⟩⟩
  have hei : x4 e := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have heq : g i = g j := congrArg Subtype.val hij
    exact zh.mp (hdis hne) (hmem i) (heq ▸ hmem j)
  have hes : x3 e := by
    intro x
    have hx : x.1 ∈ ⋃ i, T i := hcover.symm ▸ x.2.1
    obtain ⟨i, hi⟩ := z3.mp hx
    let k : I := ⟨i, ⟨x.1, hi, x.2.2⟩⟩
    refine ⟨k, Subtype.ext ?_⟩
    exact hinj i (hmem k) hi ((hvalue k).trans x.2.2.symm)
  calc
    realFiberCount f S y = (F.encard : ℝ≥0∞) := rfl
    _ = (I.encard : ℝ≥0∞) := by rw [Set.encard_congr (Equiv.ofBijective e ⟨hei, hes⟩)]
    _ = ∑' _ : I, (1 : ℝ≥0∞) := (q0 I).symm
    _ = ∑' i : ℕ, I.indicator (fun _ => (1 : ℝ≥0∞)) i :=
      tsum_subtype I (fun _ : ℕ => (1 : ℝ≥0∞))
    _ = ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      apply tsum_congr
      intro i
      simp only [xr, I, zc]

/-- The one-dimensional area formula on a measurable set of regular
points. Its left side counts distinct inverse images. -/
theorem real_area_formula_regular (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) (hd : ∀ x ∈ S, d x ≠ 0) :
    (∫⁻ y : ℝ, realFiberCount f S y) = ∫⁻ x in S, z4 |d x| := by
  classical
  obtain ⟨T, hTm, hdis, hcover, hinj⟩ := exists_injective_measurable_partition f S hS
    (fun x hx => exists_injective_open_of_strictDeriv f x (d x) (hf x hx) (hd x hx))
  have hsub (i : ℕ) : T i ⊆ S := by
    rw [← hcover]
    exact Set.subset_iUnion T i
  have hcont (i : ℕ) : ContinuousOn f (T i) :=
    fun x hx => (hf x (hsub i hx)).hasDerivAt.continuousAt.continuousWithinAt
  have himage (i : ℕ) : MeasurableSet (f '' T i) :=
    (hTm i).image_of_continuousOn_injOn (hcont i) (hinj i)
  have hpiece (i : ℕ) : volume (f '' T i) = ∫⁻ x in T i, z4 |d x| := by
    simpa only [lintegral_one, Measure.restrict_apply_univ, mul_one] using
      (lintegral_image_eq_lintegral_abs_deriv_mul (hTm i)
        (fun x hx => (hf x (hsub i hx)).hasDerivAt.hasDerivWithinAt) (hinj i)
        (fun _ => (1 : ℝ≥0∞)))
  calc
    (∫⁻ y : ℝ, realFiberCount f S y) =
        ∫⁻ y : ℝ, ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      apply lintegral_congr
      exact realFiberCount_eq_tsum f S T hdis hcover hinj
    _ = ∑' i, ∫⁻ y : ℝ, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
      lintegral_tsum (fun i => (measurable_const.indicator (himage i)).aemeasurable)
    _ = ∑' i, volume (f '' T i) := by
      apply tsum_congr
      intro i
      simp [lintegral_indicator (himage i)]
    _ = ∑' i, ∫⁻ x in T i, z4 |d x| := by simp only [hpiece]
    _ = ∫⁻ x in S, z4 |d x| := by
      rw [← hcover, lintegral_iUnion hTm hdis]

theorem realFiberCount_measurable_regular (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) (hd : ∀ x ∈ S, d x ≠ 0) :
    Measurable (realFiberCount f S) := by
  classical
  obtain ⟨T, hTm, hdis, hcover, hinj⟩ := exists_injective_measurable_partition f S hS
    (fun x hx => exists_injective_open_of_strictDeriv f x (d x) (hf x hx) (hd x hx))
  have himage (i : ℕ) : MeasurableSet (f '' T i) := by
    apply (hTm i).image_of_continuousOn_injOn _ (hinj i)
    intro x hx
    have hxS : x ∈ S := hcover ▸ z3.mpr ⟨i, hx⟩
    exact (hf x hxS).hasDerivAt.continuousAt.continuousWithinAt
  have heq : realFiberCount f S =
      fun y => ∑' i, (f '' T i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
    funext (realFiberCount_eq_tsum f S T hdis hcover hinj)
  rw [heq]
  exact Measurable.tsum (fun i => measurable_const.indicator (himage i))

/-- The real one-dimensional Sard statement needed for tangent slices. -/
theorem image_derivative_zero_null (f : ℝ → ℝ) (S : Set ℝ)
    (hf : ∀ x ∈ S, HasDerivAt f 0 x) : volume (f '' S) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun x hx => (hf x hx).hasFDerivAt.hasFDerivWithinAt)
  intro x hx
  simp only [ContinuousLinearMap.det_toSpanSingleton]

/-- The real area formula also includes critical points. Their images
have measure zero; no assumption of finite or simple critical points is used. -/
theorem real_area_formula (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hdm : Measurable d) (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) :
    (∫⁻ y : ℝ, realFiberCount f S y) = ∫⁻ x in S, z4 |d x| := by
  classical
  let C : Set ℝ := {x | x ∈ S ∧ d x = 0}
  let G : Set ℝ := S \ C
  have hCm : MeasurableSet C := hS.inter (hdm (measurableSet_singleton 0))
  have hGm : MeasurableSet G := hS.diff hCm
  have hCnull : volume (f '' C) = 0 := by
    apply image_derivative_zero_null f C
    intro x hx
    simpa only [hx.2] using (hf x hx.1).hasDerivAt
  have hcount : (fun y => realFiberCount f S y) =ᵐ[volume]
      (fun y => realFiberCount f G y) := by
    filter_upwards [compl_mem_ae_iff.mpr hCnull] with y hy
    apply congrArg (fun A : Set ℝ => (A.encard : ℝ≥0∞))
    ext x
    constructor
    · rintro ⟨hx, heq⟩
      refine ⟨⟨hx, ?_⟩, heq⟩
      intro hxC
      exact hy ⟨x, hxC, heq⟩
    · rintro ⟨hx, heq⟩
      exact ⟨hx.1, heq⟩
  have hzero : (∫⁻ x in C, z4 |d x|) = 0 := by
    apply setLIntegral_eq_zero hCm
    intro x hx
    simp [hx.2]
  rw [lintegral_congr_ae hcount, real_area_formula_regular f d G hGm
    (fun x hx => hf x hx.1) (fun x hx hdx => hx.2 ⟨hx.1, hdx⟩)]
  have hsplit : G ∪ C = S := by
    exact Set.sdiff_union_of_subset (fun x hx => hx.1)
  rw [← hsplit, lintegral_union hCm Set.disjoint_sdiff_left, hzero, add_zero]

theorem realFiberCount_aemeasurable (f d : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hdm : Measurable d) (hf : ∀ x ∈ S, HasStrictDerivAt f (d x) x) :
    AEMeasurable (realFiberCount f S) volume := by
  classical
  let C : Set ℝ := {x | x ∈ S ∧ d x = 0}
  let G : Set ℝ := S \ C
  have hCm : MeasurableSet C := hS.inter (hdm (measurableSet_singleton 0))
  have hnull : volume (f '' C) = 0 := image_derivative_zero_null f C
    (fun x hx => by simpa only [hx.2] using (hf x hx.1).hasDerivAt)
  have hm := realFiberCount_measurable_regular f d G (hS.diff hCm)
    (fun x hx => hf x hx.1) (fun x hx hdx => hx.2 ⟨hx.1, hdx⟩)
  apply hm.aemeasurable.congr
  filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
  apply congrArg (fun A : Set ℝ => (A.encard : ℝ≥0∞))
  ext x
  constructor
  · rintro ⟨hx, hxy⟩
    exact ⟨hx.1, hxy⟩
  · rintro ⟨hx, hxy⟩
    exact ⟨⟨hx, fun hxC => hy ⟨x, hxC, hxy⟩⟩, hxy⟩

end EHP
end
end

-- ===== EHP.CircleLength =====


section

noncomputable section

open MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

/-- Geometric Hausdorff length of a circular arc, with no repeated endpoint. -/
theorem hausdorffMeasure_circleArc (a b : ℝ) (hwidth : b - a < 2 * Real.pi) :
    μH[1] ((fun t : ℝ => z1 (t * z0)) '' Set.Icc a b) =
      z4 (b - a) := by
  let S : Set ℂ := z5 '' Set.Icc a b
  let f : ℂ → ℂ := fun z => z1 (z * z0)
  let df : ℂ → ℂ := fun z => z1 (z * z0) * z0
  have hS : IsCompact S := isCompact_Icc.image z2
  have hmeasureS : μH[1] S = z4 (b - a) := by
    rw [zk.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, zj]
  have hderiv : ∀ z, HasStrictDerivAt f (df z) z := by
    intro z
    simpa [f, df, mul_comm] using! ((hasStrictDerivAt_id z).mul_const z0).cexp
  have hnorm : ∀ z ∈ S, (‖df z‖₊ : ℝ≥0∞) = 1 := by
    rintro z ⟨t, ht, rfl⟩
    simp [df, nnnorm_mul, qb]
  have hinj : z7 f S := by
    rintro z ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩ heq
    have hdist : |s - t| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have heq' : circleMap (0 : ℂ) 1 s = circleMap 0 1 t := by
      simpa [circleMap, f] using heq
    exact congrArg z5 (eq_of_circleMap_eq one_ne_zero hdist heq')
  have h := hausdorffMeasure_image_eq_lintegral_deriv f df S hS
    (hmeasureS.trans_lt ze) hinj (fun z _ => hderiv z)
    (fun z hz => by simp [df])
  rw [setLIntegral_congr_fun hS.measurableSet hnorm] at h
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul] at h
  rw [hmeasureS] at h
  have himage : f '' S = (fun t : ℝ => z1 (t * z0)) '' Set.Icc a b := by
    dsimp only [S]
    rw [xe]
  rwa [himage] at h

/-- This checks the geometric normalization of the length measure exactly. -/
theorem hausdorffMeasure_unitCircle :
    μH[1] (Metric.sphere (0 : ℂ) 1) = z4 (2 * Real.pi) := by
  apply le_antisymm hausdorffMeasure_unitCircle_le
  have ht : Tendsto (fun r : ℝ => z4 (2 * r)) (𝓝[<] Real.pi)
      (𝓝 (z4 (2 * Real.pi))) :=
    ((ql.comp (continuous_const.mul continuous_id)).tendsto _).mono_left
      nhdsWithin_le_nhds
  apply le_of_tendsto ht
  have hpositive : ∀ᶠ r : ℝ in 𝓝[<] Real.pi, 0 < r :=
    (show ∀ᶠ r : ℝ in 𝓝 Real.pi, 0 < r from Ioi_mem_nhds zn).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hpositive] with r hr hpos
  change r < Real.pi at hr
  have h := hausdorffMeasure_circleArc (-r) r (by linarith)
  rw [sub_neg_eq_add, ← two_mul] at h
  rw [← h]
  apply measure_mono
  rintro z ⟨t, ht, rfl⟩
  simp [xd]

end EHP
end
end

-- ===== EHP.WeightedConformalLength =====


section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace EHP

/-- Pushing the pulled-back image length forward recovers exactly the
geometric length measure on the image. -/
theorem map_imageLengthMeasure (f : ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S)
    (hf : ContinuousOn f S) (hinj : z7 f S) (hfm : Measurable f) :
    Measure.map f (imageLengthMeasure f S) = (μH[1] : Measure ℂ).restrict (f '' S) := by
  ext A hA
  rw [Measure.map_apply hfm hA,
    imageLengthMeasure_apply f S hS hf hinj (f ⁻¹' A) (hfm hA),
    Measure.restrict_apply hA]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hxA, hxS⟩, rfl⟩
    exact ⟨hxA, x, hxS, rfl⟩
  · rintro ⟨hyA, x, hxS, rfl⟩
    exact ⟨x, ⟨hyA, hxS⟩, rfl⟩

/-- Weighted arclength substitution for an injective conformal map on a
compact set. No regularity of the set itself is imposed. -/
theorem weighted_hausdorff_image (f df : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hinj : z7 f S)
    (hfm : Measurable f) (hdfc : ContinuousOn df S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in f '' S, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  rw [← map_imageLengthMeasure f S hS hf hinj hfm, lintegral_map hg hfm,
    imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf]
  have hdmeas : AEMeasurable (fun z => (‖df z‖₊ : ℝ≥0∞))
      ((μH[1] : Measure ℂ).restrict S) := hdfc.enorm.aemeasurable hS.measurableSet
  exact lintegral_withDensity_eq_lintegral_mul₀ hdmeas ((hg.comp hfm).aemeasurable)

end EHP
end
end

-- ===== EHP.CircleIntegral =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

/-- Lebesgue measure of a real parameter interval is its geometric length
after the canonical embedding into the complex plane. -/
theorem map_ofReal_restrict (S : Set ℝ) :
    Measure.map z5 (volume.restrict S) =
      (μH[1] : Measure ℂ).restrict (z5 '' S) := by
  ext A hA
  rw [Measure.map_apply z2.measurable hA,
    Measure.restrict_apply (z2.measurable hA),
    Measure.restrict_apply hA, ← hausdorffMeasure_real]
  rw [← zk.hausdorffMeasure_image (Or.inl (by norm_num))]
  congr 1
  ext z
  constructor
  · rintro ⟨r, ⟨hrA, hrS⟩, rfl⟩
    exact ⟨hrA, r, hrS, rfl⟩
  · rintro ⟨hzA, r, hrS, rfl⟩
    exact ⟨r, ⟨hzA, hrS⟩, rfl⟩

/-- Arclength substitution on a circular arc shorter than one full turn. -/
theorem lintegral_circleArc (a b : ℝ) (hwidth : b - a < 2 * Real.pi)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in ((fun t : ℝ => z1 (t * z0)) '' Set.Icc a b),
      g w ∂(μH[1] : Measure ℂ) =
        ∫⁻ t in Set.Icc a b, g (z1 (t * z0)) := by
  let S : Set ℂ := z5 '' Set.Icc a b
  let f : ℂ → ℂ := fun z => z1 (z * z0)
  let df : ℂ → ℂ := fun z => z1 (z * z0) * z0
  have hS : IsCompact S := isCompact_Icc.image z2
  have hfinite : μH[1] S < ⊤ := by
    rw [zk.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, zj]
  have hderiv : ∀ z, HasStrictDerivAt f (df z) z := by
    intro z
    simpa [f, df, mul_comm] using! ((hasStrictDerivAt_id z).mul_const z0).cexp
  have hnorm : ∀ z ∈ S, (‖df z‖₊ : ℝ≥0∞) = 1 := by
    rintro z ⟨t, ht, rfl⟩
    simp [df, nnnorm_mul, qb]
  have hinj : z7 f S := by
    rintro z ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩ heq
    have hdist : |s - t| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have heq' : circleMap (0 : ℂ) 1 s = circleMap 0 1 t := by
      simpa [circleMap, f] using heq
    exact congrArg z5 (eq_of_circleMap_eq one_ne_zero hdist heq')
  have hfm : Measurable f := by fun_prop
  have hdfc : ContinuousOn df S := by fun_prop
  have h := weighted_hausdorff_image f df S hS hfinite hinj hfm hdfc
    (fun z _ => hderiv z) (fun z _ => by simp [df]) g hg
  have hsimp : ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, g (f z) ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun hS.measurableSet
    intro z hz
    simp [hnorm z hz]
  rw [hsimp, ← map_ofReal_restrict (Set.Icc a b)] at h
  have hmap : (∫⁻ z : ℂ, g (f z) ∂Measure.map z5
      (volume.restrict (Set.Icc a b))) =
      ∫⁻ t in Set.Icc a b, g (f (t : ℂ)) :=
    lintegral_map (show Measurable (fun z => g (f z)) from hg.comp hfm)
      z2.measurable
  rw [hmap] at h
  have himage : f '' S = (fun t : ℝ => z1 (t * z0)) '' Set.Icc a b := by
    dsimp only [S]
    rw [xe]
  rwa [himage] at h

/-- The common endpoints of the two semicircles are negligible for length. -/
theorem semicircles_inter_subset :
    ((fun t : ℝ => z1 (t * z0)) '' Set.Icc (-Real.pi) 0) ∩
      ((fun t : ℝ => z1 (t * z0)) '' Set.Icc 0 Real.pi) ⊆
        ({1, -1} : Set ℂ) := by
  rintro z ⟨⟨s, hs, rfl⟩, t, ht, heq⟩
  by_cases hdist : |s - t| < 2 * Real.pi
  · have hst : s = t := eq_of_circleMap_eq (c := (0 : ℂ)) (by norm_num : (1 : ℝ) ≠ 0) hdist
      (by simpa [circleMap] using heq.symm)
    have hs0 : s = 0 := by linarith [hs.2, ht.1]
    simp [hs0]
  · have hsπ : s = -Real.pi := by
      rw [abs_of_nonpos (by linarith [hs.2, ht.1])] at hdist
      linarith [hs.1, ht.2]
    simp [hsπ, qg, j3]

/-- Integration against geometric arclength on the entire unit circle.
The double occurrence of the endpoints in the real interval has measure zero. -/
theorem lintegral_unitCircle (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in sphere (0 : ℂ) 1, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ t in Set.Icc (-Real.pi) Real.pi, g (z1 (t * z0)) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let c : ℝ → ℂ := fun t => z1 (t * z0)
  have hc : Continuous c := by fun_prop
  have hfull : c '' Set.Icc (-Real.pi) Real.pi = sphere 0 1 := by
    apply q2
    · rintro z ⟨t, ht, rfl⟩
      simp [c]
    · rw [← qc]
      exact zw Set.Ioc_subset_Icc_self
  have hsplit : c '' Set.Icc (-Real.pi) Real.pi =
      c '' Set.Icc (-Real.pi) 0 ∪ c '' Set.Icc 0 Real.pi := by
    rw [← Set.image_union, qo (by linarith [zn])
      zn.le]
  have hdis : AEDisjoint (μH[1] : Measure ℂ)
      (c '' Set.Icc (-Real.pi) 0) (c '' Set.Icc 0 Real.pi) :=
    measure_mono_null semicircles_inter_subset (Set.toFinite ({1, -1} : Set ℂ) |>.measure_zero _)
  rw [← hfull, hsplit, Measure.restrict_union₀ hdis
    (isCompact_Icc.image hc).measurableSet.nullMeasurableSet, lintegral_add_measure]
  rw [lintegral_circleArc _ _ (by linarith [zn]) g hg,
    lintegral_circleArc _ _ (by linarith [zn]) g hg]
  have hdisR : AEDisjoint (volume : Measure ℝ)
      (Set.Icc (-Real.pi) 0) (Set.Icc 0 Real.pi) := by
    apply measure_mono_null (t := {0})
    · intro x hx
      exact x1.mpr (le_antisymm hx.1.2 hx.2.1)
    · exact measure_singleton 0
  rw [← lintegral_add_measure, ← Measure.restrict_union₀ hdisR
    measurableSet_Icc.nullMeasurableSet,
    qo (by linarith [zn]) zn.le]

/-- Angular integral representation, with distinct inverse points in each fiber. -/
theorem length_eq_inverseSpeed_angle (p : ℂ[X]) (hn : 0 < p.natDegree) :
    length p = ∫⁻ t in Set.Icc (-Real.pi) Real.pi,
      inverseSpeed p (z1 (t * z0)) := by
  rw [length_eq_inverseSpeed_circle p hn]
  exact lintegral_unitCircle _ (inverseSpeed_measurable p hn)

end EHP
end
end

-- ===== EHP.ProjectionAverage =====


section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem integral_abs_sin_pi : (∫ θ in (0 : ℝ)..Real.pi, |zl θ|) = 2 := by
  have heq : (∫ θ in (0 : ℝ)..Real.pi, |zl θ|) =
      ∫ θ in (0 : ℝ)..Real.pi, zl θ := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le zn.le] at hθ
    exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)
  rw [heq, integral_sin]
  norm_num

theorem integral_abs_sin_sub (a : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, |zl (a - θ)|) = 2 := by
  have hper : xn (fun θ : ℝ => |zl θ|) Real.pi := by
    intro θ
    simp [Real.sin_add_pi]
  rw [intervalIntegral.integral_comp_sub_left (fun θ : ℝ => |zl θ|) a]
  have h := hper.intervalIntegral_add_eq (a - Real.pi) 0
  simpa only [sub_add_cancel, sub_zero, zero_add, integral_abs_sin_pi] using h

/-- Averaging the absolute normal component of a vector over unoriented
line directions gives twice its Euclidean norm. -/
theorem integral_absolute_normal_projection (v : ℂ) :
    (∫ θ in (0 : ℝ)..Real.pi,
      |(z1 (-(θ : ℂ) * z0) * v).im|) = 2 * ‖v‖ := by
  have heq (θ : ℝ) : |(z1 (-(θ : ℂ) * z0) * v).im| =
      ‖v‖ * |zl (v.arg - θ)| := by
    have hc : z1 (-(θ : ℂ) * z0) * v =
        (‖v‖ : ℂ) * z1 (((v.arg - θ : ℝ) : ℂ) * z0) := by
      calc
        z1 (-(θ : ℂ) * z0) * v =
            z1 (-(θ : ℂ) * z0) *
              ((‖v‖ : ℂ) * z1 ((v.arg : ℂ) * z0)) :=
          congrArg _ (zx v).symm
        _ = (‖v‖ : ℂ) * (z1 (-(θ : ℂ) * z0) *
              z1 ((v.arg : ℂ) * z0)) := by ring
        _ = _ := by
          rw [← x0]
          congr 2
          push_cast
          ring
    rw [hc]
    simp [zg, qj, abs_mul, abs_of_nonneg (norm_nonneg v)]
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul, integral_abs_sin_sub]
  ring

/-- The same normalization in nonnegative-integral form, for use with
Tonelli's theorem. -/
theorem lintegral_absolute_normal_projection (v : ℂ) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi,
      z4 |(z1 (-(θ : ℂ) * z0) * v).im|) =
        2 * (‖v‖₊ : ℝ≥0∞) := by
  have hc : Continuous (fun θ : ℝ => |(z1 (-(θ : ℂ) * z0) * v).im|) := by
    fun_prop
  have hi : IntegrableOn (fun θ : ℝ => |(z1 (-(θ : ℂ) * z0) * v).im|)
      (Set.Icc (0 : ℝ) Real.pi) volume := hc.continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => abs_nonneg _)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zn.le,
    integral_absolute_normal_projection, xk (by norm_num)]
  simp [enorm_eq_nnnorm]

end EHP
end
end

-- ===== EHP.Normalization =====


section

noncomputable section

open Polynomial

namespace EHP

def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0

theorem isCentered_iff_sum_roots (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    IsCentered p ↔ p.roots.sum = 0 := by
  rw [IsCentered, ← nextCoeff_of_natDegree_pos hn,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp, neg_eq_zero]

theorem monic_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).Monic := by
  change (p.comp (X + C a)).leadingCoeff = 1
  rw [← taylor_apply, leadingCoeff_taylor]
  exact hp

theorem natDegree_comp_translate (p : ℂ[X]) (a : ℂ) :
    (p.comp (X + C a)).natDegree = p.natDegree := by
  rw [← taylor_apply, natDegree_taylor]

theorem nextCoeff_comp_translate (p : ℂ[X]) (hp : p.Monic) (a : ℂ) :
    (p.comp (X + C a)).nextCoeff = p.nextCoeff + p.natDegree * a := by
  have hr : (p.comp (X + C a)).roots = p.roots.map (fun z => z - a) := by
    simpa using roots_comp_C_mul_X_add_C p 1 a isUnit_one
  rw [(IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic
    (monic_comp_translate p hp a), hr,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp]
  simp only [Multiset.sum_map_sub, Multiset.map_id', Multiset.map_const',
    Multiset.sum_replicate, nsmul_eq_mul]
  rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  ring

/-- The translation used to center a monic polynomial. -/
def centeringShift (p : ℂ[X]) : ℂ := -p.nextCoeff / p.natDegree

def centeredPolynomial (p : ℂ[X]) : ℂ[X] := p.comp (X + C (centeringShift p))

/-- Centering is a translation, preserves the degree and monicity, and
preserves the geometric length exactly. -/
theorem centeredPolynomial_spec (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    (centeredPolynomial p).Monic ∧
      (centeredPolynomial p).natDegree = p.natDegree ∧
      IsCentered (centeredPolynomial p) ∧
      length (centeredPolynomial p) = length p := by
  have hn₀ : (p.natDegree : ℂ) ≠ 0 := je.mpr hn.ne'
  refine ⟨monic_comp_translate p hp _, natDegree_comp_translate p _, ?_,
    length_comp_translate p _⟩
  unfold IsCentered
  rw [← nextCoeff_of_natDegree_pos (by simpa [centeredPolynomial,
    natDegree_comp_translate] using hn)]
  rw [centeredPolynomial, nextCoeff_comp_translate p hp, centeringShift]
  field_simp
  ring

end EHP
end
end

-- ===== EHP.ExteriorCoordinate =====


section

noncomputable section

open Polynomial Filter
open scoped Topology

namespace EHP

/-- The reciprocal coordinate at infinity. Near zero its denominator is
the root of the reversed monic polynomial that is close to one. -/
def reciprocalCoordinate (p : ℂ[X]) (t : ℂ) : ℂ :=
  t / (p.reverse.eval t) ^ ((p.natDegree : ℂ)⁻¹)

theorem reverse_eval_zero (p : ℂ[X]) (hp : p.Monic) : p.reverse.eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hp.leadingCoeff]

theorem reciprocalCoordinate_zero (p : ℂ[X]) : reciprocalCoordinate p 0 = 0 := by
  simp [reciprocalCoordinate]

theorem reciprocalCoordinate_hasStrictDerivAt (p : ℂ[X]) (hp : p.Monic) :
    HasStrictDerivAt (reciprocalCoordinate p) 1 0 := by
  have hroot := (p.reverse.hasStrictDerivAt 0).cpow_const
    (c := (p.natDegree : ℂ)⁻¹) (by simp [reverse_eval_zero p hp, zt])
  simpa [reciprocalCoordinate, reverse_eval_zero p hp] using!
    (hasStrictDerivAt_id (0 : ℂ)).div hroot (by simp [reverse_eval_zero p hp])

theorem reciprocalCoordinate_analyticAt (p : ℂ[X]) (hp : p.Monic) :
    AnalyticAt ℂ (reciprocalCoordinate p) 0 := by
  have hpoly : AnalyticAt ℂ p.reverse.eval 0 :=
    AnalyticOnNhd.eval_polynomial p.reverse 0 (Set.mem_univ _)
  exact analyticAt_id.div
    (hpoly.cpow analyticAt_const (by simp [reverse_eval_zero p hp, zt]))
    (by simp [reverse_eval_zero p hp])

theorem reverse_eval_inverse (p : ℂ[X]) (t : ℂ) (ht : t ≠ 0) :
    p.reverse.eval t * t⁻¹ ^ p.natDegree = p.eval t⁻¹ := by
  let : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
  simpa using p.eval₂_reverse_mul_pow (RingHom.id ℂ) t⁻¹

/-- The local coordinate converts the polynomial at infinity into a power.
This is an exact identity, not just a leading-term asymptotic. -/
theorem reciprocalCoordinate_power (p : ℂ[X]) (hn : 0 < p.natDegree)
    (t : ℂ) (ht : t ≠ 0) :
    p.eval t⁻¹ = (reciprocalCoordinate p t)⁻¹ ^ p.natDegree := by
  rw [reciprocalCoordinate, inv_div, div_pow,
    xs _ hn.ne', ← reverse_eval_inverse p t ht]
  rw [div_eq_mul_inv, inv_pow]

/-- A normalized analytic inverse in the reciprocal variable. It is
constructed by the inverse function theorem, without assuming an exterior
uniformization or a polynomial inverse branch. -/
theorem exists_inverse_reciprocalCoordinate (p : ℂ[X]) (hp : p.Monic) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ HasStrictDerivAt g 1 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), reciprocalCoordinate p (g t) = t) ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), g (reciprocalCoordinate p t) = t) := by
  have ha := reciprocalCoordinate_analyticAt p hp
  have hd := reciprocalCoordinate_hasStrictDerivAt p hp
  have hdval : deriv (reciprocalCoordinate p) 0 = 1 := hd.hasDerivAt.deriv
  have hdn : deriv (reciprocalCoordinate p) 0 ≠ 0 := by rw [hdval]; exact one_ne_zero
  let g := ha.hasStrictDerivAt.localInverse _ _ _ hdn
  have hg0 : g (reciprocalCoordinate p 0) = 0 :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hga : AnalyticAt ℂ g 0 := by
    simpa [reciprocalCoordinate_zero] using ha.analyticAt_localInverse hdn
  have hgd : HasStrictDerivAt g 1 0 := by
    simpa [hdval, reciprocalCoordinate_zero] using ha.hasStrictDerivAt.to_localInverse hdn
  refine ⟨g, hga, ?_, hgd, ?_, ?_⟩
  · simpa [reciprocalCoordinate_zero] using hg0
  · simpa [reciprocalCoordinate_zero] using ha.hasStrictDerivAt.eventually_right_inverse hdn
  · exact ha.hasStrictDerivAt.eventually_left_inverse hdn

/-- The analytic multiplier of the normalized inverse near infinity.
The coefficient of its linear term is retained explicitly. -/
theorem exists_inverse_multiplier (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ B 0 = 1 ∧
      HasStrictDerivAt B (-(p.nextCoeff / p.natDegree)) 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 →
        p.eval (t⁻¹ * B t) = t⁻¹ ^ p.natDegree) := by
  obtain ⟨g, hga, hg0, hgd, hright, hleft⟩ := exists_inverse_reciprocalCoordinate p hp
  let r : ℂ → ℂ := fun t => (p.reverse.eval (g t)) ^ ((p.natDegree : ℂ)⁻¹)
  let B : ℂ → ℂ := fun t => (r t)⁻¹
  have hr0 : r 0 = 1 := by simp [r, hg0, reverse_eval_zero p hp]
  have hqa : AnalyticAt ℂ (fun t => p.reverse.eval (g t)) 0 :=
    (AnalyticOnNhd.eval_polynomial p.reverse (g 0) (Set.mem_univ _)).comp hga
  have hra : AnalyticAt ℂ r 0 := hqa.cpow analyticAt_const
    (by simp [hg0, reverse_eval_zero p hp, zt])
  have hba : AnalyticAt ℂ B 0 := hra.inv (by rw [hr0]; exact one_ne_zero)
  have hqderiv : p.reverse.derivative.eval 0 = p.nextCoeff := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp [coeff_one_reverse]
  have hrderiv : HasStrictDerivAt r (p.nextCoeff / p.natDegree) 0 := by
    have h := ((p.reverse.hasStrictDerivAt (g 0)).comp 0 hgd).cpow_const
      (c := (p.natDegree : ℂ)⁻¹)
      (by simp [hg0, reverse_eval_zero p hp, zt])
    simpa [r, hg0, reverse_eval_zero p hp, hqderiv, div_eq_mul_inv, mul_comm] using! h
  have hbderiv : HasStrictDerivAt B (-(p.nextCoeff / p.natDegree)) 0 := by
    simpa [B, hr0, Pi.div_apply, one_div] using!
      (hasStrictDerivAt_const (0 : ℂ) (1 : ℂ)).fun_div hrderiv
        (by rw [hr0]; exact one_ne_zero)
  refine ⟨B, hba, by simp [B, hr0], hbderiv, ?_⟩
  have hrnonzero : ∀ᶠ t in 𝓝 (0 : ℂ), r t ≠ 0 :=
    hra.continuousAt.eventually_ne (by rw [hr0]; exact one_ne_zero)
  filter_upwards [hright, hrnonzero] with t ht hr ht0
  have hg : g t ≠ 0 := by
    intro hgz
    rw [hgz, reciprocalCoordinate_zero] at ht
    exact ht0 ht.symm
  have hgt : g t / r t = t := ht
  have hgt' : t⁻¹ * B t = (g t)⁻¹ := by
    dsimp [B]
    calc
      t⁻¹ * (r t)⁻¹ = (g t / r t)⁻¹ * (r t)⁻¹ := congrArg (fun z : ℂ => z⁻¹ * (r t)⁻¹) hgt.symm
      _ = (g t)⁻¹ := by rw [inv_div]; field_simp
  rw [hgt', reciprocalCoordinate_power p hn (g t) hg, ht]

/-- Centering removes the constant term of the exterior inverse. This
analytic remainder identity implies f(w)=w+O(1/w) near infinity. -/
theorem exists_centered_inverse_remainder (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 →
        p.eval (t⁻¹ + t * A t) = t⁻¹ ^ p.natDegree) := by
  obtain ⟨B, hBa, hB0, hBd, hpower⟩ := exists_inverse_multiplier p hp hn
  have hnext : p.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos hn]
    exact hcenter
  have hBderiv : deriv B 0 = 0 := by
    rw [hBd.hasDerivAt.deriv, hnext]
    simp
  obtain ⟨A, hAa, hA⟩ := hBa.exists_eventuallyEq_sum_add_pow_mul 2
  refine ⟨A, hAa, ?_⟩
  filter_upwards [hpower, hA] with t ht hBt ht0
  have hexp : B t = 1 + t ^ 2 * A t := by
    simpa [Finset.sum_range_succ, iteratedDeriv_one, hB0, hBderiv] using hBt
  have harg : t⁻¹ * B t = t⁻¹ + t * A t := by
    rw [hexp]
    field_simp
  rw [← harg]
  exact ht ht0

end EHP
end
end

-- ===== EHP.ExteriorGerm =====


section

noncomputable section

open Polynomial Filter Metric Asymptotics
open scoped Topology

namespace EHP

def inverseFromRemainder (A : ℂ → ℂ) (w : ℂ) : ℂ :=
  w + w⁻¹ * A w⁻¹

theorem inverseFromRemainder_analyticAt (A : ℂ → ℂ) (w : ℂ) (hw : w ≠ 0)
    (hA : AnalyticAt ℂ A w⁻¹) : AnalyticAt ℂ (inverseFromRemainder A) w := by
  have hi : AnalyticAt ℂ (fun w : ℂ => w⁻¹) w := analyticAt_id.inv hw
  exact analyticAt_id.add (hi.mul (hA.comp hi))

theorem inverseFromRemainder_hasStrictDerivAt (A : ℂ → ℂ) (w : ℂ) (hw : w ≠ 0)
    (hA : AnalyticAt ℂ A w⁻¹) :
    HasStrictDerivAt (inverseFromRemainder A)
      (1 + (w⁻¹)^2 * (-(A w⁻¹ + w⁻¹ * deriv A w⁻¹))) w := by
  have hi := hasStrictDerivAt_inv hw
  convert! (hasStrictDerivAt_id w).add (hi.mul (hA.hasStrictDerivAt.comp w hi)) using 1
  simp only [inv_pow, Function.comp_apply]
  ring

theorem inverseFromRemainder_injective_at_infinity (A : ℂ → ℂ)
    (hA : AnalyticAt ℂ A 0) :
    ∃ R : ℝ, 0 < R ∧ z7 (inverseFromRemainder A) {w | R ≤ ‖w‖} := by
  let G : ℂ → ℂ := fun t => t / (1 + t ^ 2 * A t)
  have hG : HasStrictDerivAt G 1 0 := by
    simpa [G] using! (hasStrictDerivAt_id (0 : ℂ)).fun_div
      ((hasStrictDerivAt_const (0 : ℂ) (1 : ℂ)).add
        (((hasStrictDerivAt_id (0 : ℂ)).pow 2).mul hA.hasStrictDerivAt)) (by simp)
  let H := hG.localInverse G 1 0 one_ne_zero
  have hleft : ∀ᶠ t in 𝓝 (0 : ℂ), H (G t) = t := hG.eventually_left_inverse one_ne_zero
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  obtain ⟨R, _, hR⟩ := hasBasis_cobounded_norm.mem_iff.mp (hi.eventually hleft)
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro w hw v hv heq
  change max R 1 ≤ ‖w‖ at hw
  change max R 1 ≤ ‖v‖ at hv
  have hw0 : w ≠ 0 := by
    intro h
    simp only [h, norm_zero] at hw
    linarith [le_max_right R 1]
  have hv0 : v ≠ 0 := by
    intro h
    simp only [h, norm_zero] at hv
    linarith [le_max_right R 1]
  have hfactor (z : ℂ) (hz : z ≠ 0) :
      inverseFromRemainder A z = z * (1 + (z⁻¹)^2 * A z⁻¹) := by
    dsimp only [inverseFromRemainder]
    field_simp
  have hGinv (z : ℂ) (hz : z ≠ 0) :
      G z⁻¹ = (inverseFromRemainder A z)⁻¹ := by
    rw [hfactor z hz, mul_inv_rev]
    simp only [G, div_eq_mul_inv, mul_comm]
  apply inv_injective
  calc
    w⁻¹ = H (G w⁻¹) := (hR ((le_max_left R 1).trans hw)).symm
    _ = H (G v⁻¹) := by rw [hGinv w hw0, hGinv v hv0, heq]
    _ = v⁻¹ := hR ((le_max_left R 1).trans hv)

/-- Both asymptotic estimates are uniform in direction; the filter is the
complement of bounded subsets of the complex plane. -/
theorem inverseFromRemainder_asymptotics (A : ℂ → ℂ) (hA : AnalyticAt ℂ A 0) :
    (fun w => inverseFromRemainder A w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹) ∧
    (fun w => deriv (inverseFromRemainder A) w - 1) =O[Bornology.cobounded ℂ]
      (fun w : ℂ => (w⁻¹)^2) := by
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hAa := hA.continuousAt.tendsto.comp hi
  have hAd := hA.deriv.continuousAt.tendsto.comp hi
  constructor
  · have h := (isBigO_refl (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ)).mul (hAa.isBigO_one ℂ)
    simpa [inverseFromRemainder] using h
  · have hc : Tendsto (fun w : ℂ => -(A w⁻¹ + w⁻¹ * deriv A w⁻¹))
        (Bornology.cobounded ℂ) (𝓝 (-A 0)) := by
      simpa using (hAa.add (hi.mul hAd)).neg
    have h := (isBigO_refl (fun w : ℂ => (w⁻¹)^2) (Bornology.cobounded ℂ)).mul
      (hc.isBigO_one ℂ)
    have heq : (fun w => deriv (inverseFromRemainder A) w - 1) =ᶠ[Bornology.cobounded ℂ]
        (fun w => (w⁻¹)^2 * (-(A w⁻¹ + w⁻¹ * deriv A w⁻¹))) := by
      have hne : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ≠ 0 :=
        eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0
      filter_upwards [hi.eventually hA.eventually_analyticAt, hne] with w hw hzero
      rw [(inverseFromRemainder_hasStrictDerivAt A w hzero hw).hasDerivAt.deriv]
      ring
    exact (h.congr' heq.symm (z8 fun w => mul_one _))

/-- An actual centered inverse near infinity, with the derivative error
needed to integrate the unbounded ends of an inverse line. -/
theorem exists_centered_exterior_inverse (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ f : ℂ → ℂ,
      (∃ R : ℝ, 0 < R ∧ z7 f {w | R ≤ ‖w‖}) ∧
      (∀ᶠ w in Bornology.cobounded ℂ, p.eval (f w) = w ^ p.natDegree) ∧
      (∀ᶠ w in Bornology.cobounded ℂ, AnalyticAt ℂ f w) ∧
      (fun w => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹) ∧
      (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2) := by
  obtain ⟨A, hA, hpower⟩ := exists_centered_inverse_remainder p hp hn hcenter
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hne : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ≠ 0 :=
    eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0
  refine ⟨inverseFromRemainder A, inverseFromRemainder_injective_at_infinity A hA,
    ?_, ?_, (inverseFromRemainder_asymptotics A hA).1,
    (inverseFromRemainder_asymptotics A hA).2⟩
  · filter_upwards [hi.eventually hpower, hne] with w hw hw0
    simpa [inverseFromRemainder] using hw (inv_ne_zero hw0)
  · filter_upwards [hi.eventually hA.eventually_analyticAt, hne] with w hw hw0
    exact inverseFromRemainder_analyticAt A w hw0 hw

end EHP
end
end

-- ===== EHP.PowerLine =====


section

noncomputable section

open Polynomial MeasureTheory Metric
open scoped ENNReal NNReal

namespace EHP

theorem im_eq_zero_iff_sq_eq_norm_sq (z : ℂ) :
    z.im = 0 ↔ z ^ 2 = (‖z‖ : ℂ) ^ 2 := by
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    nlinarith [Complex.sq_norm_sub_sq_re z]
  constructor
  · intro hz
    apply zy
    · simp only [pow_two, xy, x7, xp, mul_zero,
        sub_zero, hz]
      nlinarith
    · simp [pow_two, hz]
  · intro hz
    have hr := congrArg Complex.re hz
    simp only [pow_two, xy, x7, xp, mul_zero,
      sub_zero] at hr
    nlinarith [sq_nonneg z.im]

def radialSegment (u : ℂ) (R : ℝ) : Set ℂ :=
  (fun r : ℝ => u * (r : ℂ)) '' Set.Icc 0 R

theorem radialSegment_length (u : ℂ) (hu : ‖u‖ = 1) (R : ℝ) :
    μH[1] (radialSegment u R) = z4 R := by
  have hi : Isometry (fun r : ℝ => u * (r : ℂ)) := by
    apply isometry_iff_dist_eq.mpr
    intro r s
    simp only [dist_eq_norm, ← mul_sub, ← xl, norm_mul, hu, one_mul,
      x9, zd]
  rw [radialSegment, hi.hausdorffMeasure_image (Or.inl (by norm_num))]
  simp [hausdorffMeasure_real, zj]

theorem radialSegments_inter_subset_zero (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u ≠ v) (R : ℝ) : radialSegment u R ∩ radialSegment v R ⊆ {0} := by
  rintro z ⟨⟨r, hr, rfl⟩, s, hs, heq⟩
  have hrs : s = r := by
    have h := congrArg norm heq
    simpa [norm_mul, hu, hv, abs_of_nonneg hr.1, abs_of_nonneg hs.1] using h
  subst s
  by_cases hr0 : r = 0
  · simp [hr0]
  · exfalso
    exact huv ((mul_right_cancel₀ (xa.mpr hr0) heq).symm)

/-- The target truncation for a power map equals a union of its 2n radial
segments. This uses the target segment, not a different source cutoff. -/
theorem power_line_truncation_eq (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 ≤ R) :
    (fun z : ℂ => z ^ n) ⁻¹' (z5 '' Set.Icc (-(R ^ n)) (R ^ n)) =
      ⋃ u ∈ nthRootsFinset (2 * n) (1 : ℂ), radialSegment u R := by
  have hn2 : 0 < 2 * n := by omega
  ext z
  constructor
  · rintro ⟨t, ht, hzt⟩
    change (t : ℂ) = z ^ n at hzt
    by_cases hz0 : z = 0
    · subst z
      refine z3.mpr ⟨1, z3.mpr ⟨?_, ?_⟩⟩
      · simp [mem_nthRootsFinset hn2]
      · exact ⟨0, ⟨le_rfl, hR⟩, by simp⟩
    · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
      have him : (z ^ n).im = 0 := by rw [← hzt]; simp
      have hsq := (im_eq_zero_iff_sq_eq_norm_sq (z ^ n)).mp him
      have hu : (z / (‖z‖ : ℂ)) ^ (2 * n) = 1 := by
        rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (xa.mpr hnz))]
        simpa only [norm_pow, zp, pow_mul, qt] using hsq
      have hbound : ‖z‖ ≤ R := by
        apply le_of_pow_le_pow_left₀ hn.ne' hR
        have hnorm : ‖z‖ ^ n = |t| := by
          simpa only [norm_pow, x9, zd] using congrArg norm hzt.symm
        rw [hnorm]
        exact abs_le.mpr ht
      refine z3.mpr ⟨z / (‖z‖ : ℂ),
        z3.mpr ⟨(mem_nthRootsFinset hn2 1).mpr hu,
          ‖z‖, ⟨norm_nonneg _, hbound⟩, ?_⟩⟩
      exact div_mul_cancel₀ z (xa.mpr hnz)
  · intro hz
    obtain ⟨u, hu, r, hr, rfl⟩ := z3.mp hz |>.imp fun u h => z3.mp h
    have hupow : u ^ (2 * n) = 1 := (mem_nthRootsFinset hn2 1).mp hu
    have hunorm : ‖u‖ = 1 := z6 hupow hn2.ne'
    have hreal : (u ^ n).im = 0 := by
      apply (im_eq_zero_iff_sq_eq_norm_sq _).mpr
      simpa [norm_pow, hunorm, ← pow_mul, qt] using hupow
    have him : ((u * (r : ℂ)) ^ n).im = 0 := by
      simp [mul_pow, zg, ← zp, hreal]
    refine ⟨((u * (r : ℂ)) ^ n).re, ?_, zy (by simp) (by simpa using him.symm)⟩
    apply abs_le.mp
    calc
      |((u * (r : ℂ)) ^ n).re| ≤ ‖(u * (r : ℂ)) ^ n‖ := qv _
      _ = r ^ n := by simp [norm_pow, hunorm, abs_of_nonneg hr.1]
      _ ≤ R ^ n := pow_le_pow_left₀ hr.1 hr.2 n

/-- Exact normalization of the truncated power-map inverse line. -/
theorem power_line_truncation_length (n : ℕ) (hn : 0 < n) (R : ℝ) (hR : 0 ≤ R) :
    μH[1] ((fun z : ℂ => z ^ n) ⁻¹'
      (z5 '' Set.Icc (-(R ^ n)) (R ^ n))) =
        z4 ((2 : ℝ) * n * R) := by
  classical
  let : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  have hn2 : 0 < 2 * n := by omega
  have hunit (u : ℂ) (hu : u ∈ nthRootsFinset (2 * n) (1 : ℂ)) : ‖u‖ = 1 :=
    z6 ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  rw [power_line_truncation_eq n hn R hR]
  rw [measure_biUnion_finset₀]
  · calc
      ∑ u ∈ nthRootsFinset (2 * n) (1 : ℂ), μH[1] (radialSegment u R)
          = ∑ _u ∈ nthRootsFinset (2 * n) (1 : ℂ), z4 R := by
              apply za rfl
              intro u hu
              exact radialSegment_length u (hunit u hu) R
      _ = (2 * n) • z4 R := by
        rw [Finset.sum_const, (zf (2 * n) hn2.ne').card_nthRootsFinset]
      _ = z4 ((2 : ℝ) * n * R) := by
        rw [nsmul_eq_mul, xk (by positivity)]
        simp
  · intro u hu v hv huv
    exact measure_mono_null (radialSegments_inter_subset_zero u v (hunit u hu) (hunit v hv) huv R)
      (measure_singleton 0)
  · intro u hu
    apply MeasurableSet.nullMeasurableSet
    exact (isCompact_Icc.image (continuous_const.mul z2)).measurableSet

end EHP
end
end

-- ===== EHP.ExteriorSheets =====


section

noncomputable section

open Polynomial Filter Metric
open scoped Topology

namespace EHP

/-- A normalized inverse near infinity accounts for every point in each
large fiber. There is no omitted-sheet assumption. -/
theorem exterior_inverse_fiber (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hinj : z7 f {w | R ≤ ‖w‖})
    (hpower : ∀ w, R ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (w : ℂ) (hw : R ≤ ‖w‖) :
    {z : ℂ | p.eval z = w ^ p.natDegree} =
      (fun u => f (u * w)) '' (nthRootsFinset p.natDegree (1 : ℂ) : Set ℂ) := by
  classical
  let U := nthRootsFinset p.natDegree (1 : ℂ)
  let S := U.image (fun u => f (u * w))
  have hw0 : w ≠ 0 := norm_pos_iff.mp (hR.trans_le hw)
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    z6 ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
  have hbound (u : ℂ) (hu : u ∈ U) : R ≤ ‖u * w‖ := by
    simpa [norm_mul, hunit u hu] using hw
  have hcard : S.card = p.natDegree := by
    rw [Finset.card_image_of_injOn]
    · exact (zf p.natDegree hn.ne').card_nthRootsFinset
    · intro u hu v hv heq
      exact mul_right_cancel₀ hw0 (hinj (hbound u hu) (hbound v hv) heq)
  have hroots : (p - C (w ^ p.natDegree)).roots = S.val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      rw [eval_sub, eval_C, hpower _ (hbound u hu), mul_pow,
        (mem_nthRootsFinset hn 1).mp hu, one_mul, sub_self]
    · rw [natDegree_sub_C, hcard]
    · exact fiber_polynomial_ne_zero p hn _
  ext z
  have hmem : (p.eval z = w ^ p.natDegree) ↔ z ∈ (p - C (w ^ p.natDegree)).roots := by
    rw [mem_roots (fiber_polynomial_ne_zero p hn _)]
    simp only [IsRoot, eval_sub, eval_C, sub_eq_zero]
  change (p.eval z = w ^ p.natDegree) ↔ _
  rw [hmem, hroots]
  simp [S, U]

/-- The full inverse image of a sufficiently distant target point is
covered by the normalized inverse, in all directions simultaneously. -/
theorem exterior_inverse_image (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hinj : z7 f {w | R ≤ ‖w‖})
    (hpower : ∀ w, R ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    {z : ℂ | R ^ p.natDegree ≤ ‖p.eval z‖} = f '' {w | R ≤ ‖w‖} := by
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (p.eval z) hn
    have hnorm : ‖w‖ ^ p.natDegree = ‖p.eval z‖ := by
      simpa only [norm_pow] using congrArg norm hw
    have hwr : R ≤ ‖w‖ := le_of_pow_le_pow_left₀ hn.ne' (norm_nonneg _) (by rwa [hnorm])
    have hzfiber : z ∈ {z : ℂ | p.eval z = w ^ p.natDegree} := hw.symm
    rw [exterior_inverse_fiber p hn f R hR hinj hpower w hwr] at hzfiber
    obtain ⟨u, hu, hzu⟩ := hzfiber
    refine ⟨u * w, ?_, hzu⟩
    have hunorm := z6 ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
    simpa [norm_mul, hunorm] using hwr
  · rintro ⟨w, hw, rfl⟩
    change R ^ p.natDegree ≤ ‖p.eval (f w)‖
    rw [hpower w hw, norm_pow]
    exact pow_le_pow_left₀ hR.le hw p.natDegree

/-- All normalization and covering properties are available beyond one
common radius, together with the analytic inverse and its error bounds. -/
theorem exists_centered_exterior_cover (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ (f : ℂ → ℂ) (R : ℝ), 0 < R ∧
      z7 f {w | R ≤ ‖w‖} ∧
      (∀ w, R ≤ ‖w‖ → AnalyticAt ℂ f w ∧ p.eval (f w) = w ^ p.natDegree) ∧
      {z : ℂ | R ^ p.natDegree ≤ ‖p.eval z‖} = f '' {w | R ≤ ‖w‖} ∧
      (fun w => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹) ∧
      (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2) := by
  obtain ⟨f, ⟨R₀, hR₀, hinj⟩, hpower, hanalytic, hO, hO'⟩ :=
    exists_centered_exterior_inverse p hp hn hcenter
  obtain ⟨R₁, _, hR₁⟩ := hasBasis_cobounded_norm.mem_iff.mp (hanalytic.and hpower)
  let R := max R₀ R₁
  have hR : 0 < R := hR₀.trans_le (le_max_left _ _)
  have hinjR : z7 f {w | R ≤ ‖w‖} := by
    apply hinj.mono
    intro w hw
    exact (le_max_left R₀ R₁).trans hw
  have hall : ∀ w, R ≤ ‖w‖ → AnalyticAt ℂ f w ∧ p.eval (f w) = w ^ p.natDegree :=
    fun w hw => hR₁ ((le_max_right _ _).trans hw)
  exact ⟨f, R, hR, hinjR, hall,
    exterior_inverse_image p hn f R hR hinjR (fun w hw => (hall w hw).2), hO, hO'⟩

end EHP
end
end

-- ===== EHP.RayLength =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

theorem map_real_isometry_restrict (e : ℝ → ℂ) (he : Isometry e) (S : Set ℝ) :
    Measure.map e (volume.restrict S) = (μH[1] : Measure ℂ).restrict (e '' S) := by
  ext A hA
  rw [Measure.map_apply he.continuous.measurable hA,
    Measure.restrict_apply (he.continuous.measurable hA),
    Measure.restrict_apply hA, ← hausdorffMeasure_real,
    ← he.hausdorffMeasure_image (Or.inl (by norm_num))]
  congr 1
  ext z
  constructor
  · rintro ⟨r, ⟨hrA, hrS⟩, rfl⟩
    exact ⟨hrA, r, hrS, rfl⟩
  · rintro ⟨hzA, r, hrS, rfl⟩
    exact ⟨r, ⟨hzA, hrS⟩, rfl⟩

theorem isometry_unit_ray (u : ℂ) (hu : ‖u‖ = 1) :
    Isometry (fun r : ℝ => u * (r : ℂ)) := by
  apply isometry_iff_dist_eq.mpr
  intro r s
  simp only [dist_eq_norm, ← mul_sub, ← xl, norm_mul, hu, one_mul,
    x9, zd]

/-- Exact length of a conformal image of a finite radial segment. -/
theorem length_image_ray_segment (f : ℂ → ℂ) (u : ℂ) (hu : ‖u‖ = 1)
    (a b : ℝ)
    (hinj : z7 f ((fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b))
    (ha : ∀ z ∈ ((fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b), AnalyticAt ℂ f z)
    (hd : ∀ z ∈ ((fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b), deriv f z ≠ 0) :
    μH[1] ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b) =
      ∫⁻ r in Set.Icc a b, (‖deriv f (u * (r : ℂ))‖₊ : ℝ≥0∞) := by
  let e : ℝ → ℂ := fun r => u * (r : ℂ)
  have he : Isometry e := isometry_unit_ray u hu
  have hS : IsCompact (e '' Set.Icc a b) := isCompact_Icc.image he.continuous
  have hfinite : μH[1] (e '' Set.Icc a b) < ⊤ := by
    rw [he.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, zj]
  have h := hausdorffMeasure_image_eq_lintegral_deriv f (deriv f) _ hS hfinite hinj
    (fun z hz => (ha z hz).hasStrictDerivAt) hd
  have hmap : (∫⁻ z : ℂ, (‖deriv f z‖₊ : ℝ≥0∞)
      ∂Measure.map e (volume.restrict (Set.Icc a b))) =
        ∫⁻ r in Set.Icc a b, (‖deriv f (e r)‖₊ : ℝ≥0∞) :=
    lintegral_map (measurable_deriv f).enorm he.continuous.measurable
  rw [← map_real_isometry_restrict e he, hmap, xe] at h
  exact h

end EHP
end
end

-- ===== EHP.CroftonArc =====


section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

def normalProjection (θ : ℝ) (z : ℂ) : ℝ :=
  (z1 (-(θ : ℂ) * z0) * z).im

def curveIntersectionCount (S : Set ℂ) (θ h : ℝ) : ℝ≥0∞ :=
  ({z : ℂ | z ∈ S ∧ normalProjection θ z = h}.encard : ℝ≥0∞)

theorem projection_count_image (g : ℝ → ℂ) (S : Set ℝ) (hg : z7 g S) (θ h : ℝ) :
    curveIntersectionCount (g '' S) θ h = realFiberCount (normalProjection θ ∘ g) S h := by
  have heq : {z : ℂ | z ∈ g '' S ∧ normalProjection θ z = h} =
      g '' {x : ℝ | x ∈ S ∧ normalProjection θ (g x) = h} := by
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, ⟨hx, hz⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hz⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hz⟩
  unfold curveIntersectionCount realFiberCount
  rw [heq, (hg.mono (fun x hx => hx.1)).encard_image]
  rfl

theorem hasStrictDerivAt_im_comp_ofReal {f : ℂ → ℂ} {d : ℂ} {x : ℝ}
    (hf : HasStrictDerivAt f d (x : ℂ)) :
    HasStrictDerivAt (fun t : ℝ => (f t).im) d.im x := by
  have A : HasStrictFDerivAt ((↑) : ℝ → ℂ) x8 x :=
    x8.hasStrictFDerivAt
  have B : HasStrictFDerivAt f
      ((ContinuousLinearMap.smulRight 1 d : ℂ →L[ℂ] ℂ).restrictScalars ℝ)
      (x8 x) := hf.hasStrictFDerivAt.restrictScalars ℝ
  have C : HasStrictFDerivAt q5 qn (f (x8 x)) :=
    qn.hasStrictFDerivAt
  simpa using (C.comp x (B.comp x A)).hasStrictDerivAt

/-- The integrated number of intersections of one analytic arc with
parallel lines equals the integral of its absolute projection speed. -/
theorem projection_count_integral (f : ℂ → ℂ) (a b θ : ℝ)
    (hinj : z7 f (z5 '' Set.Icc a b))
    (ha : ∀ z ∈ z5 '' Set.Icc a b, AnalyticAt ℂ f z) :
    (∫⁻ h : ℝ, curveIntersectionCount ((fun t : ℝ => f t) '' Set.Icc a b) θ h) =
      ∫⁻ t in Set.Icc a b, z4 |normalProjection θ (deriv f t)| := by
  have hgi : z7 (fun t : ℝ => f t) (Set.Icc a b) := by
    intro r hr s hs heq
    exact zv (hinj ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ heq)
  have hm : Measurable (fun t : ℝ => normalProjection θ (deriv f t)) := by
    unfold normalProjection
    exact zr.measurable.comp
      (measurable_const.mul ((measurable_deriv f).comp z2.measurable))
  simp_rw [projection_count_image (fun t : ℝ => f t) (Set.Icc a b) hgi]
  apply real_area_formula _ _ _ measurableSet_Icc hm
  intro t ht
  exact hasStrictDerivAt_im_comp_ofReal
    ((ha t ⟨t, ht, rfl⟩).hasStrictDerivAt.const_mul (z1 (-(θ : ℂ) * z0)))

/-- Cauchy--Crofton for an injective analytic arc, with unoriented lines.
Tangencies are included via the real area formula. -/
theorem crofton_analytic_arc (f : ℂ → ℂ) (a b : ℝ)
    (hinj : z7 f (z5 '' Set.Icc a b))
    (ha : ∀ z ∈ z5 '' Set.Icc a b, AnalyticAt ℂ f z)
    (hd : ∀ z ∈ z5 '' Set.Icc a b, deriv f z ≠ 0) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount ((fun t : ℝ => f t) '' Set.Icc a b) θ h) =
        2 * μH[1] ((fun t : ℝ => f t) '' Set.Icc a b) := by
  have hm : Measurable (fun x : ℝ × ℝ =>
      z4 |normalProjection x.1 (deriv f (x.2 : ℂ))|) := by
    have hmderiv : Measurable (fun x : ℝ × ℝ => deriv f (x.2 : ℂ)) :=
      (measurable_deriv f).comp (z2.measurable.comp measurable_snd)
    unfold normalProjection
    fun_prop
  have hlength : μH[1] ((fun t : ℝ => f t) '' Set.Icc a b) =
      ∫⁻ t in Set.Icc a b, (‖deriv f t‖₊ : ℝ≥0∞) := by
    simpa only [one_mul] using length_image_ray_segment f 1 (by simp) a b
      (by simpa only [one_mul] using hinj)
      (by simpa only [one_mul] using ha)
      (by simpa only [one_mul] using hd)
  simp_rw [projection_count_integral f a b _ hinj ha]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [normalProjection, lintegral_absolute_normal_projection]
  rw [lintegral_const_mul' _ _ (by norm_num), hlength]

end EHP
end
end

-- ===== EHP.CroftonPieces =====


section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem projection_count_integral_on (f : ℂ → ℂ) (S : Set ℝ) (hS : MeasurableSet S)
    (hinj : z7 f (z5 '' S))
    (ha : ∀ z ∈ z5 '' S, AnalyticAt ℂ f z) (θ : ℝ) :
    (∫⁻ h : ℝ, curveIntersectionCount ((fun t : ℝ => f t) '' S) θ h) =
      ∫⁻ t in S, z4 |normalProjection θ (deriv f t)| := by
  have hgi : z7 (fun t : ℝ => f t) S := by
    intro r hr s hs heq
    exact zv (hinj ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ heq)
  have hm : Measurable (fun t : ℝ => normalProjection θ (deriv f t)) := by
    unfold normalProjection
    exact zr.measurable.comp
      (measurable_const.mul ((measurable_deriv f).comp z2.measurable))
  simp_rw [projection_count_image (fun t : ℝ => f t) S hgi]
  apply real_area_formula _ _ S hS hm
  intro t ht
  exact hasStrictDerivAt_im_comp_ofReal
    ((ha t ⟨t, ht, rfl⟩).hasStrictDerivAt.const_mul (z1 (-(θ : ℂ) * z0)))

theorem projection_count_aemeasurable (f : ℂ → ℂ) (S : Set ℝ) (hS : MeasurableSet S)
    (hinj : z7 f (z5 '' S))
    (ha : ∀ z ∈ z5 '' S, AnalyticAt ℂ f z) (θ : ℝ) :
    AEMeasurable (curveIntersectionCount ((fun t : ℝ => f t) '' S) θ) volume := by
  have hgi : z7 (fun t : ℝ => f t) S := by
    intro r hr s hs heq
    exact zv (hinj ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ heq)
  have hm : Measurable (fun t : ℝ => normalProjection θ (deriv f t)) := by
    unfold normalProjection
    exact zr.measurable.comp
      (measurable_const.mul ((measurable_deriv f).comp z2.measurable))
  have heq : curveIntersectionCount ((fun t : ℝ => f t) '' S) θ =
      realFiberCount (normalProjection θ ∘ (fun t : ℝ => f t)) S :=
    funext (projection_count_image (fun t : ℝ => f t) S hgi θ)
  rw [heq]
  apply realFiberCount_aemeasurable _ _ S hS hm
  intro t ht
  exact hasStrictDerivAt_im_comp_ofReal
    ((ha t ⟨t, ht, rfl⟩).hasStrictDerivAt.const_mul (z1 (-(θ : ℂ) * z0)))

theorem projection_integral_measurable (f : ℂ → ℂ) (S : Set ℝ) (hS : MeasurableSet S)
    (hinj : z7 f (z5 '' S))
    (ha : ∀ z ∈ z5 '' S, AnalyticAt ℂ f z) :
    Measurable (fun θ : ℝ => ∫⁻ h : ℝ,
      curveIntersectionCount ((fun t : ℝ => f t) '' S) θ h) := by
  simp_rw [projection_count_integral_on f S hS hinj ha]
  apply Measurable.lintegral_prod_right
  have hmderiv : Measurable (fun x : ℝ × ℝ => deriv f (x.2 : ℂ)) :=
    (measurable_deriv f).comp (z2.measurable.comp measurable_snd)
  unfold normalProjection xu
  fun_prop

theorem length_image_real_subset (f : ℂ → ℂ) (a b : ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) (hsub : S ⊆ Set.Icc a b)
    (hinj : z7 f (z5 '' Set.Icc a b))
    (ha : ∀ z ∈ z5 '' Set.Icc a b, AnalyticAt ℂ f z)
    (hd : ∀ z ∈ z5 '' Set.Icc a b, deriv f z ≠ 0) :
    μH[1] ((fun t : ℝ => f t) '' S) = ∫⁻ t in S, (‖deriv f t‖₊ : ℝ≥0∞) := by
  let K : Set ℂ := z5 '' Set.Icc a b
  let A : Set ℂ := z5 '' S
  have hK : IsCompact K := isCompact_Icc.image z2
  have hfinite : μH[1] K < ⊤ := by
    rw [zk.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, zj]
  have hA : MeasurableSet A := hS.image_of_continuousOn_injOn
    z2.continuousOn zv.injOn
  have hAK : A ⊆ K := zw hsub
  have h := hausdorffMeasure_image_inter_eq_lintegral_deriv f (deriv f) K hK hfinite hinj
    (fun z hz => (ha z hz).hasStrictDerivAt) hd A hA
  rw [zi hAK] at h
  have hmap : (∫⁻ z : ℂ, (‖deriv f z‖₊ : ℝ≥0∞)
      ∂Measure.map z5 (volume.restrict S)) =
        ∫⁻ t in S, (‖deriv f t‖₊ : ℝ≥0∞) :=
    lintegral_map (measurable_deriv f).enorm z2.measurable
  rw [← map_ofReal_restrict S, hmap, xe] at h
  exact h

/-- Crofton is valid on arbitrary Borel portions of an analytic arc;
this version can be summed over disjoint chart partitions. -/
theorem crofton_analytic_arc_subset (f : ℂ → ℂ) (a b : ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) (hsub : S ⊆ Set.Icc a b)
    (hinj : z7 f (z5 '' Set.Icc a b))
    (ha : ∀ z ∈ z5 '' Set.Icc a b, AnalyticAt ℂ f z)
    (hd : ∀ z ∈ z5 '' Set.Icc a b, deriv f z ≠ 0) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount ((fun t : ℝ => f t) '' S) θ h) =
        2 * μH[1] ((fun t : ℝ => f t) '' S) := by
  have hiS := hinj.mono (zw hsub)
  have haS : ∀ z ∈ z5 '' S, AnalyticAt ℂ f z :=
    fun z hz => ha z (zw hsub hz)
  have hm : Measurable (fun x : ℝ × ℝ =>
      z4 |normalProjection x.1 (deriv f (x.2 : ℂ))|) := by
    have hmderiv : Measurable (fun x : ℝ × ℝ => deriv f (x.2 : ℂ)) :=
      (measurable_deriv f).comp (z2.measurable.comp measurable_snd)
    unfold normalProjection
    fun_prop
  simp_rw [projection_count_integral_on f S hS hiS haS]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [normalProjection, lintegral_absolute_normal_projection]
  rw [lintegral_const_mul' _ _ (by norm_num), length_image_real_subset f a b S hS hsub hinj ha hd]

end EHP
end
end

-- ===== EHP.CroftonUnion =====


section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem curveIntersectionCount_iUnion (S : ℕ → Set ℂ)
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j))) (θ h : ℝ) :
    curveIntersectionCount (⋃ i, S i) θ h = ∑' i, curveIntersectionCount (S i) θ h := by
  let T : ℕ → Set ℂ := fun i => {z | z ∈ S i ∧ normalProjection θ z = h}
  have heq : {z : ℂ | z ∈ ⋃ i, S i ∧ normalProjection θ z = h} = ⋃ i, T i := by
    ext z
    simp only [zc, z3, T]
    aesop
  have hpair : qh.PairwiseDisjoint T := by
    intro i hi j hj hij
    exact (hdis hij).mono (fun z hz => hz.1) (fun z hz => hz.1)
  unfold curveIntersectionCount
  rw [heq, ← q0,
    ENNReal.tsum_biUnion (f := fun _ : ℂ => (1 : ℝ≥0∞)) hpair]
  simp only [q0, T]

/-- Disjoint Borel chart pieces can be summed without counting an arc
more than once. Measurability is required in both integrations. -/
theorem crofton_disjoint_union (S : ℕ → Set ℂ)
    (hS : ∀ i, MeasurableSet (S i))
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hcount : ∀ i θ, AEMeasurable (curveIntersectionCount (S i) θ) volume)
    (houter : ∀ i, Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount (S i) θ h))
    (hcrofton : ∀ i, (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (S i) θ h) = 2 * μH[1] (S i)) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (⋃ i, S i) θ h) = 2 * μH[1] (⋃ i, S i) := by
  simp_rw [curveIntersectionCount_iUnion S hdis]
  have hinner (θ : ℝ) : (∫⁻ h : ℝ, ∑' i, curveIntersectionCount (S i) θ h) =
      ∑' i, ∫⁻ h : ℝ, curveIntersectionCount (S i) θ h :=
    lintegral_tsum (fun i => hcount i θ)
  simp_rw [hinner]
  rw [lintegral_tsum (fun i => (houter i).aemeasurable)]
  simp_rw [hcrofton]
  rw [ENNReal.tsum_mul_left, measure_iUnion hdis hS]

/-- A countable exceptional set does not change the integrated slice count. -/
theorem projection_integral_union_countable (S D : Set ℂ) (hD : D.Countable) (θ : ℝ) :
    (∫⁻ h : ℝ, curveIntersectionCount (S ∪ D) θ h) =
      ∫⁻ h : ℝ, curveIntersectionCount S θ h := by
  apply lintegral_congr_ae
  have hnull : volume (normalProjection θ '' D) = 0 :=
    (hD.image _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with h hh
  unfold curveIntersectionCount
  congr 2
  ext z
  constructor
  · rintro ⟨hz | hz, heq⟩
    · exact ⟨hz, heq⟩
    · exact (hh ⟨z, hz, heq⟩).elim
  · rintro ⟨hz, heq⟩
    exact ⟨Or.inl hz, heq⟩

theorem crofton_union_countable (S D : Set ℂ) (hD : D.Countable)
    (h : (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount S θ h) = 2 * μH[1] S) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (S ∪ D) θ h) = 2 * μH[1] (S ∪ D) := by
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  simp_rw [projection_integral_union_countable S D hD]
  have hnull := hD.measure_zero (μH[1] : Measure ℂ)
  have heq : μH[1] (S ∪ D) = μH[1] S :=
    le_antisymm ((measure_union_le S D).trans_eq (by rw [hnull, add_zero]))
      (measure_mono Set.subset_union_left)
  rw [h, heq]

end EHP
end
end

-- ===== EHP.AnalyticArcCover =====


section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

/-- A compact injective arc given by a holomorphic coordinate. -/
structure AnalyticArc where
  map : ℂ → ℂ
  left : ℝ
  right : ℝ
  injective : z7 map (z5 '' Set.Icc left right)
  analytic : ∀ z ∈ z5 '' Set.Icc left right, AnalyticAt ℂ map z
  derivative_ne_zero : ∀ z ∈ z5 '' Set.Icc left right, deriv map z ≠ 0

def AnalyticArc.param (A : AnalyticArc) (t : ℝ) : ℂ := A.map t

def AnalyticArc.trace (A : AnalyticArc) : Set ℂ := A.param '' Set.Icc A.left A.right

theorem AnalyticArc.continuousOn_param (A : AnalyticArc) :
    ContinuousOn A.param (Set.Icc A.left A.right) := by
  intro t ht
  have h : ContinuousAt (fun r : ℝ => A.map (r : ℂ)) t :=
    (A.analytic t ⟨t, ht, rfl⟩).continuousAt.comp
      (f := fun r : ℝ => (r : ℂ)) (x := t) z2.continuousAt
  exact h.continuousWithinAt

theorem AnalyticArc.isCompact_trace (A : AnalyticArc) : IsCompact A.trace :=
  isCompact_Icc.image_of_continuousOn A.continuousOn_param

/-- Every Borel subset of an arc is the image of a Borel set of parameters. -/
theorem AnalyticArc.borel_subset_representation (A : AnalyticArc) (S : Set ℂ)
    (hS : MeasurableSet S) (hsub : S ⊆ A.trace) :
    ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Set.Icc A.left A.right ∧ A.param '' T = S := by
  classical
  let I := Set.Icc A.left A.right
  let g : ℝ → ℂ := I.piecewise A.param (fun _ => 0)
  have hgm : Measurable g := A.continuousOn_param.measurable_piecewise
    continuous_const.continuousOn measurableSet_Icc
  let T := I ∩ g ⁻¹' S
  have hTm : MeasurableSet T := measurableSet_Icc.inter (hgm hS)
  refine ⟨T, hTm, zq, ?_⟩
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hh := ht.2
    simpa [g, zo, ht.1] using hh
  · intro hz
    obtain ⟨t, ht, rfl⟩ := hsub hz
    refine ⟨t, ⟨ht, ?_⟩, rfl⟩
    simpa [g, zo, I, ht] using hz

theorem AnalyticArc.crofton_subset (A : AnalyticArc) (S : Set ℂ)
    (hS : MeasurableSet S) (hsub : S ⊆ A.trace) :
    (∀ θ, AEMeasurable (curveIntersectionCount S θ) volume) ∧
      Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount S θ h) ∧
      (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        curveIntersectionCount S θ h) = 2 * μH[1] S := by
  obtain ⟨T, hTm, hTI, hT⟩ := A.borel_subset_representation S hS hsub
  have hinjT := A.injective.mono (zw hTI)
  have hanT : ∀ z ∈ z5 '' T, AnalyticAt ℂ A.map z :=
    fun z hz => A.analytic z (zw hTI hz)
  rw [← hT]
  exact ⟨projection_count_aemeasurable A.map T hTm hinjT hanT,
    projection_integral_measurable A.map T hTm hinjT hanT,
    crofton_analytic_arc_subset A.map A.left A.right T hTm hTI
      A.injective A.analytic A.derivative_ne_zero⟩

/-- Countably many analytic charts suffice; intersections of chart images
are removed before their contributions are added. -/
theorem crofton_of_countable_analytic_cover (S : Set ℂ) (hS : MeasurableSet S)
    (A : ℕ → AnalyticArc) (hcover : S ⊆ ⋃ i, (A i).trace) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount S θ h) = 2 * μH[1] S := by
  let T : ℕ → Set ℂ := fun i => S ∩ disjointed (fun j => (A j).trace) i
  have hTm (i : ℕ) : MeasurableSet (T i) :=
    hS.inter (MeasurableSet.disjointed (fun j => (A j).isCompact_trace.measurableSet) i)
  have hdis : Pairwise (fun i j => Disjoint (T i) (T j)) :=
    pairwise_disjoint_mono (disjoint_disjointed (fun j => (A j).trace))
      (fun _ => z9)
  have heq : (⋃ i, T i) = S := by
    rw [← xt, iUnion_disjointed, zi hcover]
  have hsub (i : ℕ) : T i ⊆ (A i).trace :=
    z9.trans (disjointed_subset _ i)
  have hdata (i : ℕ) := (A i).crofton_subset (T i) (hTm i) (hsub i)
  have h := crofton_disjoint_union T hTm hdis (fun i => (hdata i).1)
    (fun i => (hdata i).2.1) (fun i => (hdata i).2.2)
  simpa only [heq] using h

end EHP
end
end

-- ===== EHP.PolynomialLineCharts =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal

namespace EHP

theorem inverse_chart_analytic (p : ℂ[X]) (hn : 0 < p.natDegree)
    (e : OpenPartialHomeomorph ℂ ℂ) (he : (e : ℂ → ℂ) = p.eval)
    (w : ℂ) (hw : w ∈ e.target) (hcv : w ∉ criticalValues p) :
    AnalyticAt ℂ e.symm w := by
  let V := e.target ∩ (criticalValues p)ᶜ
  have hV : IsOpen V := e.open_target.inter (criticalValues_finite p hn).isClosed.isOpen_compl
  apply DifferentiableOn.analyticAt (s := V) _ (hV.mem_nhds ⟨hw, hcv⟩)
  intro v hv
  exact (inverse_chart_hasStrictDerivAt p e he v hv.1 hv.2).hasDerivAt.differentiableAt.differentiableWithinAt

/-- Near every point lying over a regular real value, the inverse real
line is contained in a compact injective analytic arc. -/
theorem exists_regular_inverse_line_arc (p : ℂ[X]) (hn : 0 < p.natDegree)
    (z : ℂ) (hz : (p.eval z).im = 0) (hcv : p.eval z ∉ criticalValues p) :
    ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z ∈ U ∧
      {w : ℂ | w ∈ U ∧ (p.eval w).im = 0} ⊆ A.trace := by
  have hd : p.derivative.eval z ≠ 0 := fun hzero => hcv ⟨z, hzero, rfl⟩
  let hf := (p.hasStrictDerivAt z).hasStrictFDerivAt_equiv hd
  let e := hf.toOpenPartialHomeomorph p.eval
  have he : (e : ℂ → ℂ) = p.eval := rfl
  have hzsource : z ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
  have hztarget : p.eval z ∈ e.target := hf.image_mem_toOpenPartialHomeomorph_target
  have hnhds : e.target ∩ (criticalValues p)ᶜ ∈ 𝓝 (p.eval z) :=
    jg (e.open_target.mem_nhds hztarget)
      ((criticalValues_finite p hn).isClosed.isOpen_compl.mem_nhds hcv)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnhds
  have hzreal : (((p.eval z).re : ℝ) : ℂ) = p.eval z :=
    zy (by simp) (by simpa using hz.symm)
  let a := (p.eval z).re - r
  let b := (p.eval z).re + r
  have hinterval : z5 '' Set.Icc a b ⊆ e.target ∩ (criticalValues p)ᶜ := by
    rintro w ⟨t, ht, rfl⟩
    apply hball
    change dist (t : ℂ) (p.eval z) ≤ r
    rw [← hzreal]
    simp only [dist_eq_norm, ← xl, x9, zd]
    apply abs_le.mpr
    constructor <;> linarith [ht.1, ht.2]
  let A : AnalyticArc := {
    map := e.symm
    left := a
    right := b
    injective := e.symm.injOn.mono (fun w hw => (hinterval hw).1)
    analytic := fun w hw => inverse_chart_analytic p hn e he w (hinterval hw).1 (hinterval hw).2
    derivative_ne_zero := by
      intro w hw
      rw [(inverse_chart_hasStrictDerivAt p e he w (hinterval hw).1 (hinterval hw).2).hasDerivAt.deriv]
      apply inv_ne_zero
      intro hzero
      apply (hinterval hw).2
      refine ⟨e.symm w, hzero, ?_⟩
      exact (congrFun he.symm _).trans (e.right_inv (hinterval hw).1)
  }
  let U := e.source ∩ p.eval ⁻¹' ball (p.eval z) r
  have hU : IsOpen U := e.open_source.inter (isOpen_ball.preimage p.continuous)
  refine ⟨A, U, hU, ⟨hzsource, by simpa using hr⟩, ?_⟩
  intro w hw
  have hwreal : (((p.eval w).re : ℝ) : ℂ) = p.eval w :=
    zy (by simp) (by simpa using hw.2.symm)
  have hdist : dist (p.eval w) (p.eval z) = |(p.eval w).re - (p.eval z).re| := by
    calc
      dist (p.eval w) (p.eval z) =
          dist (((p.eval w).re : ℝ) : ℂ) (((p.eval z).re : ℝ) : ℂ) :=
        congrArg₂ dist hwreal.symm hzreal.symm
      _ = _ := by simp [dist_eq_norm, ← xl]
  have hwr : |(p.eval w).re - (p.eval z).re| < r := by
    simpa only [zo, Metric.mem_ball, hdist] using hw.1.2
  refine ⟨(p.eval w).re, ⟨?_, ?_⟩, ?_⟩
  · linarith [(abs_lt.mp hwr).1]
  · linarith [(abs_lt.mp hwr).2]
  · change e.symm (((p.eval w).re : ℝ) : ℂ) = w
    rw [hwreal]
    simpa only [he] using e.left_inv hw.1.1

end EHP
end
end

-- ===== EHP.EndIntegrals =====


section

noncomputable section

open MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

theorem tendsto_unit_ray_cobounded (u : ℂ) (hu : ‖u‖ = 1) :
    Tendsto (fun r : ℝ => u * (r : ℂ)) atTop (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simpa [norm_mul, hu, zd] using
    (show Tendsto (fun r : ℝ => ‖r‖) atTop atTop from tendsto_norm_atTop_atTop)

/-- The error in the speed on each ray inherits the quadratic decay of
the complex derivative. -/
theorem ray_speed_error_isBigO (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) =O[atTop]
      (fun r : ℝ => (r⁻¹)^2) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp (hO.comp_tendsto (tendsto_unit_ray_cobounded u hu))
  apply isBigO_iff.mpr
  refine ⟨C, ?_⟩
  filter_upwards [hC] with r hr
  calc
    ‖‖deriv f (u * (r : ℂ))‖ - 1‖ ≤ ‖deriv f (u * (r : ℂ)) - 1‖ := by
      simpa only [zd, norm_one] using abs_norm_sub_norm_le (deriv f (u * (r : ℂ))) 1
    _ ≤ C * ‖((u * (r : ℂ))⁻¹)^2‖ := hr
    _ = C * ‖(r⁻¹)^2‖ := by simp [norm_pow, norm_inv, hu]

/-- The correction to the straight-ray speed is integrable at infinity. -/
theorem ray_speed_error_integrableAtFilter (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    IntegrableAtFilter (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) atTop := by
  have hmeas : Measurable (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) :=
    (((measurable_deriv f).comp
      (continuous_const.mul z2).measurable).norm).sub measurable_const
  have hcomparison : IntegrableAtFilter (fun r : ℝ => (r⁻¹)^2) atTop := by
    have h : IntegrableAtFilter (fun r : ℝ => r ^ (-2 : ℝ)) atTop :=
      integrableAtFilter_rpow_atTop_iff.mpr (by norm_num)
    simpa only [j5, zpow_neg, zpow_ofNat, inv_pow] using h
  exact (ray_speed_error_isBigO f hO u hu).integrableAtFilter
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hcomparison

/-- At every sufficiently distant starting point the integral of the
speed correction has a finite real limit. -/
theorem ray_speed_correction_limit (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ a : ℝ, R ≤ a →
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) (Set.Ici a) ∧
      Tendsto (fun b : ℝ => ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1))
        atTop (𝓝 (∫ r in Set.Ioi a, (‖deriv f (u * (r : ℂ))‖ - 1))) := by
  obtain ⟨R, hR⟩ := integrableAtFilter_atTop_iff.mp (ray_speed_error_integrableAtFilter f hO u hu)
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro a ha
  have hint : IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) (Set.Ici a) :=
    hR.mono_set (q6.mpr ((le_max_left R 1).trans ha))
  exact ⟨hint, intervalIntegral_tendsto_integral_Ioi a
    (hint.mono_set qr) tendsto_id⟩

end EHP
end
end

-- ===== EHP.LineLength =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

/-- Inverse images of compact subsets of a real line have finite length,
even when the line passes through a multiple critical value. -/
theorem inverse_real_compact_length_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree)
    (K : Set ℂ) (hK : IsCompact K) (hreal : ∀ w ∈ K, w.im = 0) :
    μH[1] (p.eval ⁻¹' K) < ⊤ := by
  apply ((p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage hK).measure_lt_top_of_nhdsWithin
  intro ζ hζ
  obtain ⟨m, φ, b, hm, hb, hφ0, hφ, hnormal⟩ := exists_local_power_coordinate p hn ζ
  let S := (fun z : ℂ => z ^ m) ⁻¹' (z5 '' Set.Icc (-1) 1)
  have hfinite : μH[1] S < ⊤ := by
    have h := power_line_truncation_length m hm 1 (by norm_num)
    simp only [one_pow] at h
    exact h.trans_lt ze
  obtain ⟨U, hU, hUfinite⟩ := finiteAtFilter_preimage_of_nonzero_derivative
    φ ζ b hφ hb S hfinite
  refine ⟨U, ?_, hUfinite⟩
  rw [mem_nhdsWithin_iff_eventually] at hU ⊢
  have hbound : ∀ᶠ z in 𝓝 ζ, ‖φ z‖ < 1 :=
    hφ.hasDerivAt.continuousAt.norm.eventually (gt_mem_nhds (by simp [hφ0]))
  filter_upwards [hU, hbound] with z hz hzbound
  intro hzK
  apply hz
  have him : (φ z ^ m).im = 0 := by
    have h := congrArg q5 (hnormal z)
    simp only [jl, hreal _ hzK, hreal _ hζ] at h
    linarith
  refine ⟨(φ z ^ m).re, ?_, ?_⟩
  · apply abs_le.mp
    calc
      |(φ z ^ m).re| ≤ ‖φ z ^ m‖ := qv _
      _ = ‖φ z‖ ^ m := norm_pow _ _
      _ ≤ 1 := pow_le_one₀ (norm_nonneg _) hzbound.le
  · exact zy (by simp) (by simpa using him.symm)

theorem inverse_line_segment_length_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a b : ℝ) : μH[1] (p.eval ⁻¹' (z5 '' Set.Icc a b)) < ⊤ := by
  apply inverse_real_compact_length_lt_top p hn _
    (isCompact_Icc.image z2)
  rintro w ⟨t, ht, rfl⟩
  simp

/-- The inverse-image length with precisely the target segment used to
define the deficit, expressed in a real parameter. -/
theorem inverse_line_segment_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a b : ℝ) :
    μH[1] (p.eval ⁻¹' (z5 '' Set.Icc a b)) =
      ∫⁻ t in Set.Icc a b, inverseSpeed p (t : ℂ) := by
  have hfinite : μH[1] (z5 '' Set.Icc a b) < ⊤ := by
    rw [zk.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, zj]
  rw [inverse_length_compact p hn _ (isCompact_Icc.image z2) hfinite,
    ← map_ofReal_restrict]
  exact lintegral_map (inverseSpeed_measurable p hn) z2.measurable

end EHP
end
end

-- ===== EHP.LineEnds =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

theorem mem_real_symmetric_segment (z : ℂ) (T : ℝ) :
    z ∈ z5 '' Set.Icc (-T) T ↔ z.im = 0 ∧ ‖z‖ ≤ T := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨by simp, by simpa using (abs_le.mpr hr)⟩
  · rintro ⟨him, hnorm⟩
    have hz : (z.re : ℂ) = z := zy (by simp) (by simpa using him.symm)
    refine ⟨z.re, ?_, hz⟩
    apply abs_le.mp
    have hnormeq : |z.re| = ‖z‖ := by
      simpa only [x9, zd] using congrArg norm hz
    exact hnormeq.le.trans hnorm

theorem power_line_shell (n : ℕ) (hn : 0 < n) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ((fun z : ℂ => z ^ n) ⁻¹' (z5 '' Set.Icc (-(b ^ n)) (b ^ n))) ∩
      {w | a ≤ ‖w‖} =
        ⋃ u ∈ nthRootsFinset (2 * n) (1 : ℂ),
          (fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b := by
  have hn2 : 0 < 2 * n := by omega
  have hunit (u : ℂ) (hu : u ∈ nthRootsFinset (2 * n) (1 : ℂ)) : ‖u‖ = 1 :=
    z6 ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  rw [power_line_truncation_eq n hn b (ha.trans hab)]
  ext z
  constructor
  · rintro ⟨hz, hza⟩
    obtain ⟨u, hzu⟩ := z3.mp hz
    obtain ⟨hu, hsegment⟩ := z3.mp hzu
    obtain ⟨r, hr, rfl⟩ := hsegment
    refine z3.mpr ⟨u, z3.mpr ⟨hu, r, ⟨?_, hr.2⟩, rfl⟩⟩
    simpa [norm_mul, hunit u hu, abs_of_nonneg hr.1] using hza
  · intro hz
    obtain ⟨u, hzu⟩ := z3.mp hz
    obtain ⟨hu, hsegment⟩ := z3.mp hzu
    obtain ⟨r, hr, rfl⟩ := hsegment
    refine ⟨z3.mpr ⟨u, z3.mpr ⟨hu, r, ⟨ha.trans hr.1, hr.2⟩, rfl⟩⟩, ?_⟩
    simpa [norm_mul, hunit u hu, abs_of_nonneg (ha.trans hr.1)] using hr.1

def inverseLineTruncation (p : ℂ[X]) (R : ℝ) : Set ℂ :=
  p.eval ⁻¹' (z5 '' Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree))

theorem mem_inverseLineTruncation (p : ℂ[X]) (R : ℝ) (z : ℂ) :
    z ∈ inverseLineTruncation p R ↔ (p.eval z).im = 0 ∧ ‖p.eval z‖ ≤ R ^ p.natDegree :=
  mem_real_symmetric_segment (p.eval z) _

/-- A larger truncation is the bounded core together with the conformal
images of the 2n straight radial segments. -/
theorem inverse_line_core_and_ends (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : z7 f {w | a ≤ ‖w‖})
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    inverseLineTruncation p b = inverseLineTruncation p a ∪
      ⋃ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        (fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b := by
  have hshell := power_line_shell p.natDegree hn a b ha.le hab
  have himage : f '' (((fun z : ℂ => z ^ p.natDegree) ⁻¹'
      (z5 '' Set.Icc (-(b ^ p.natDegree)) (b ^ p.natDegree))) ∩
      {w | a ≤ ‖w‖}) =
      ⋃ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        (fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b := by
    rw [hshell]
    simp only [Set.image_iUnion, xe]
  rw [← himage]
  ext z
  constructor
  · intro hz
    by_cases hza : z ∈ inverseLineTruncation p a
    · exact Or.inl hza
    · right
      have hzb := (mem_inverseLineTruncation p b z).mp hz
      have hlarge : a ^ p.natDegree ≤ ‖p.eval z‖ := by
        have : ¬ ‖p.eval z‖ ≤ a ^ p.natDegree := fun h =>
          hza ((mem_inverseLineTruncation p a z).mpr ⟨hzb.1, h⟩)
        exact (lt_of_not_ge this).le
      have hzimage : z ∈ f '' {w | a ≤ ‖w‖} := by
        rw [← exterior_inverse_image p hn f a ha hinj hpower]
        exact hlarge
      obtain ⟨w, hw, rfl⟩ := hzimage
      refine ⟨w, ⟨?_, hw⟩, rfl⟩
      change w ^ p.natDegree ∈ z5 '' Set.Icc _ _
      rw [← hpower w hw]
      exact hz
  · rintro (hz | ⟨w, ⟨hwline, hwa⟩, rfl⟩)
    · rw [mem_inverseLineTruncation] at hz ⊢
      exact ⟨hz.1, hz.2.trans (pow_le_pow_left₀ ha.le hab p.natDegree)⟩
    · change p.eval (f w) ∈ z5 '' Set.Icc _ _
      rw [hpower w hwa]
      exact hwline

end EHP
end
end

-- ===== EHP.EndLengths =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

theorem image_ray_segments_disjoint (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a)
    (hinj : z7 f {w | a ≤ ‖w‖}) (u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    Disjoint ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b)
      ((fun r : ℝ => f (v * (r : ℂ))) '' Set.Icc a b) := by
  rw [zh]
  rintro z ⟨r, hr, hzr⟩ ⟨s, hs, hzs⟩
  have hrr : 0 < r := ha.trans_le hr.1
  have hss : 0 < s := ha.trans_le hs.1
  have heq : u * (r : ℂ) = v * (s : ℂ) := hinj
    (by simpa [norm_mul, hu, abs_of_pos hrr] using hr.1)
    (by simpa [norm_mul, hv, abs_of_pos hss] using hs.1) (hzr.trans hzs.symm)
  have hrs : r = s := by
    simpa [norm_mul, hu, hv, abs_of_pos hrr, abs_of_pos hss] using congrArg norm heq
  subst s
  exact huv (mul_right_cancel₀ (xa.mpr hrr.ne') heq)

theorem core_inter_end_subset_endpoint (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (u : ℂ) (hu : ‖u‖ = 1) :
    inverseLineTruncation p a ∩ ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b) ⊆
      {f (u * (a : ℂ))} := by
  rintro z ⟨hz, r, hr, rfl⟩
  have hrr : 0 < r := ha.trans_le hr.1
  have hbound : a ≤ ‖u * (r : ℂ)‖ := by
    simpa [norm_mul, hu, abs_of_pos hrr] using hr.1
  have hnorm := ((mem_inverseLineTruncation p a _).mp hz).2
  rw [hpower _ hbound] at hnorm
  have hpow : r ^ p.natDegree ≤ a ^ p.natDegree := by
    simpa [norm_pow, norm_mul, hu, abs_of_pos hrr] using hnorm
  have hra : r = a := le_antisymm (le_of_pow_le_pow_left₀ hn.ne' ha.le hpow) hr.1
  simp [hra]

/-- Additivity across all ends, with the core/end boundary counted only
once. The equality is for geometric Hausdorff measure. -/
theorem inverse_line_length_decomposition (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : z7 f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hderiv : ∀ w, a ≤ ‖w‖ → deriv f w ≠ 0)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    μH[1] (inverseLineTruncation p b) = μH[1] (inverseLineTruncation p a) +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫⁻ r in Set.Icc a b, (‖deriv f (u * (r : ℂ))‖₊ : ℝ≥0∞) := by
  classical
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  let E : ℂ → Set ℂ := fun u => (fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    z6 ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hbound (u : ℂ) (hu : u ∈ U) (r : ℝ) (hr : r ∈ Set.Icc a b) : a ≤ ‖u * (r : ℂ)‖ := by
    simpa [norm_mul, hunit u hu, abs_of_pos (ha.trans_le hr.1)] using hr.1
  have hcompact (u : ℂ) (hu : u ∈ U) : IsCompact (E u) := by
    apply isCompact_Icc.image_of_continuousOn
    intro r hr
    have hc : ContinuousAt (fun t : ℝ => u * (t : ℂ)) r := by fun_prop
    have hcf : ContinuousAt (fun t : ℝ => f (u * (t : ℂ))) r :=
      (hanalytic _ (hbound u hu r hr)).continuousAt.comp
        (f := fun t : ℝ => u * (t : ℂ)) (x := r) hc
    exact hcf.continuousWithinAt
  have hmeas : MeasurableSet (⋃ u ∈ U, E u) :=
    MeasurableSet.biUnion U.countable_toSet (fun u hu => (hcompact u hu).measurableSet)
  have hdis : AEDisjoint (μH[1] : Measure ℂ) (inverseLineTruncation p a) (⋃ u ∈ U, E u) := by
    apply measure_mono_null (t := (fun u => f (u * (a : ℂ))) '' (U : Set ℂ))
    · rintro z ⟨hz, hze⟩
      obtain ⟨u, hzu⟩ := z3.mp hze
      obtain ⟨hu, hzeu⟩ := z3.mp hzu
      have he := core_inter_end_subset_endpoint p hn f a b ha hpower u (hunit u hu) ⟨hz, hzeu⟩
      exact ⟨u, hu, (x1.mp he).symm⟩
    · exact (U.finite_toSet.image _).measure_zero _
  have hpair : zu (U : Set ℂ) E := by
    intro u hu v hv huv
    exact image_ray_segments_disjoint f a b ha hinj u v (hunit u hu) (hunit v hv) huv
  rw [inverse_line_core_and_ends p hn f a b ha hab hinj hpower,
    measure_union₀ hmeas.nullMeasurableSet hdis,
    measure_biUnion_finset hpair (fun u hu => (hcompact u hu).measurableSet)]
  congr 1
  apply za rfl
  intro u hu
  apply length_image_ray_segment f u (hunit u hu) a b
  · apply hinj.mono
    rintro z ⟨r, hr, rfl⟩
    exact hbound u hu r hr
  · rintro z ⟨r, hr, rfl⟩
    exact hanalytic _ (hbound u hu r hr)
  · rintro z ⟨r, hr, rfl⟩
    exact hderiv _ (hbound u hu r hr)

/-- The real-valued version is obtained only after proving finiteness of
the full inverse length; no infinite ENNReal value is silently discarded. -/
theorem inverse_line_real_length_decomposition (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : z7 f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hderiv : ∀ w, a ≤ ‖w‖ → deriv f w ≠ 0)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    (μH[1] (inverseLineTruncation p b)).toReal = (μH[1] (inverseLineTruncation p a)).toReal +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫ r in a..b, ‖deriv f (u * (r : ℂ))‖ := by
  have heq := inverse_line_length_decomposition p hn f a b ha hab hinj hanalytic hderiv hpower
  have hfinite := inverse_line_segment_length_lt_top p hn (-(b ^ p.natDegree)) (b ^ p.natDegree)
  change μH[1] (inverseLineTruncation p b) < ⊤ at hfinite
  rw [heq] at hfinite
  obtain ⟨hcore, hsum⟩ := x6.mp hfinite
  rw [heq, xj hcore.ne hsum.ne,
    xi (fun u hu => (q8.mp hsum u hu).ne)]
  congr 1
  apply za rfl
  intro u hu
  have hmeas : AEStronglyMeasurable (fun r : ℝ => deriv f (u * (r : ℂ)))
      (volume.restrict (Set.Icc a b)) :=
    ((measurable_deriv f).comp (continuous_const.mul z2).measurable).aestronglyMeasurable
  have hi := integral_norm_eq_lintegral_enorm hmeas
  have hi' : (∫ r in Set.Icc a b, ‖deriv f (u * (r : ℂ))‖) =
      (∫⁻ r in Set.Icc a b, (‖deriv f (u * (r : ℂ))‖₊ : ℝ≥0∞)).toReal := by
    simpa only [enorm_eq_nnnorm] using hi
  rw [← hi', integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

end EHP
end
end

-- ===== EHP.DeficitLimit =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

/-- After removing the straight-ray contributions, only the integrals
of the speed errors remain. -/
theorem inverse_line_renormalized_identity (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : z7 f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hderiv : ∀ w, a ≤ ‖w‖ → deriv f w ≠ 0)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    2 * p.natDegree * b - (μH[1] (inverseLineTruncation p b)).toReal =
      2 * p.natDegree * a - (μH[1] (inverseLineTruncation p a)).toReal -
        ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
          ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1) := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hcard : U.card = 2 * p.natDegree :=
    (zf (2 * p.natDegree) hn2.ne').card_nthRootsFinset
  have hint (u : ℂ) (hu : u ∈ U) :
      IntervalIntegrable (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro r hr
    have hunorm : ‖u‖ = 1 :=
      z6 ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    have hbound : a ≤ ‖u * (r : ℂ)‖ := by
      simpa [norm_mul, hunorm, abs_of_pos (ha.trans_le hr.1)] using hr.1
    have hc : ContinuousAt (fun t : ℝ => u * (t : ℂ)) r := by fun_prop
    have hd : ContinuousAt (fun t : ℝ => deriv f (u * (t : ℂ))) r :=
      (hanalytic _ hbound).deriv.continuousAt.comp
        (f := fun t : ℝ => u * (t : ℂ)) (x := r) hc
    exact hd.norm.continuousWithinAt
  have heach (u : ℂ) (hu : u ∈ U) :
      (∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1)) =
        (∫ r in a..b, ‖deriv f (u * (r : ℂ))‖) - (b - a) := by
    rw [intervalIntegral.integral_sub (hint u hu) intervalIntegrable_const]
    simp
  have hsum : (∑ u ∈ U, ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1)) =
      (∑ u ∈ U, ∫ r in a..b, ‖deriv f (u * (r : ℂ))‖) -
        (2 * p.natDegree : ℝ) * (b - a) := by
    rw [za rfl heach, zz]
    simp [hcard, nsmul_eq_mul]
    ring
  rw [inverse_line_real_length_decomposition p hn f a b ha hab hinj hanalytic hderiv hpower]
  change _ = _ - ∑ u ∈ U, _
  rw [hsum]
  ring

/-- The manuscript's truncation deficit has a finite real limit. This
statement asserts existence, not its sign or a quantitative lower bound. -/
theorem exists_centered_line_deficit_limit (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ D : ℝ, Tendsto
      (fun R : ℝ => 2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal)
      atTop (𝓝 D) := by
  classical
  obtain ⟨f, R₀, hR₀, hinj, hall, hcover, hO, hO'⟩ :=
    exists_centered_exterior_cover p hp hn hcenter
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded
  have hd0 : Tendsto (fun w : ℂ => deriv f w - 1) (Bornology.cobounded ℂ) (𝓝 0) :=
    hO'.trans_tendsto (by simpa using hi.pow 2)
  have hd1 : Tendsto (deriv f) (Bornology.cobounded ℂ) (𝓝 1) := by
    simpa using hd0.add (tendsto_const_nhds (x := (1 : ℂ)))
  obtain ⟨R₁, _, hR₁⟩ := hasBasis_cobounded_norm.mem_iff.mp (hd1.eventually_ne one_ne_zero)
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hevent : ∀ᶠ a : ℝ in atTop, ∀ u ∈ U,
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ))‖ - 1) (Set.Ici a) ∧
      Tendsto (fun b : ℝ => ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1))
        atTop (𝓝 (∫ r in Set.Ioi a, (‖deriv f (u * (r : ℂ))‖ - 1))) := by
    apply (eventually_all_finset U).mpr
    intro u hu
    have hunit : ‖u‖ = 1 :=
      z6 ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    obtain ⟨R, hR, hlimit⟩ := ray_speed_correction_limit f hO' u hunit
    filter_upwards [eventually_ge_atTop R] with a ha
    exact hlimit a ha
  obtain ⟨a, ha⟩ := (hevent.and (eventually_ge_atTop (max R₀ R₁))).exists
  have hRa : R₀ ≤ a := (le_max_left _ _).trans ha.2
  have hR'a : R₁ ≤ a := (le_max_right _ _).trans ha.2
  have hap : 0 < a := hR₀.trans_le hRa
  have hinja : z7 f {w | a ≤ ‖w‖} := by
    apply hinj.mono
    intro w hw
    exact hRa.trans hw
  have hana : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w := fun w hw => (hall w (hRa.trans hw)).1
  have hdera : ∀ w, a ≤ ‖w‖ → deriv f w ≠ 0 := fun w hw => hR₁ (hR'a.trans hw)
  have hpowa : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
    fun w hw => (hall w (hRa.trans hw)).2
  let D : ℝ := 2 * p.natDegree * a - (μH[1] (inverseLineTruncation p a)).toReal -
    ∑ u ∈ U, ∫ r in Set.Ioi a, (‖deriv f (u * (r : ℂ))‖ - 1)
  have hlimit : Tendsto (fun b : ℝ =>
      2 * p.natDegree * a - (μH[1] (inverseLineTruncation p a)).toReal -
        ∑ u ∈ U, ∫ r in a..b, (‖deriv f (u * (r : ℂ))‖ - 1)) atTop (𝓝 D) :=
    tendsto_const_nhds.sub (tendsto_finsetSum U (fun u hu => (ha.1 u hu).2))
  refine ⟨D, hlimit.congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with b hab
  exact (inverse_line_renormalized_identity p hn f a b hap hab hinja hana hdera hpowa).symm

/-- Translation of the source preserves the length of every truncation,
not just the length of a lemniscate. -/
theorem inverse_line_length_comp_translate (p : ℂ[X]) (c : ℂ) (R : ℝ) :
    μH[1] (inverseLineTruncation (p.comp (X + C c)) R) =
      μH[1] (inverseLineTruncation p R) := by
  have heq : inverseLineTruncation (p.comp (X + C c)) R =
      (fun z : ℂ => z + c) ⁻¹' inverseLineTruncation p R := by
    ext z
    simp [inverseLineTruncation, natDegree_comp_translate, eval_comp]
  have hi : Isometry (fun z : ℂ => z + c) := isometry_add_right c
  have hs : x3 (fun z : ℂ => z + c) := add_right_surjective c
  rw [heq, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]

/-- Existence of the finite deficit requires no centering hypothesis. -/
theorem exists_line_deficit_limit (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    ∃ D : ℝ, Tendsto
      (fun R : ℝ => 2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal)
      atTop (𝓝 D) := by
  obtain ⟨hm, hdeg, hc, _⟩ := centeredPolynomial_spec p hp hn
  obtain ⟨D, hD⟩ := exists_centered_line_deficit_limit (centeredPolynomial p) hm
    (by simpa [hdeg] using hn) hc
  refine ⟨D, ?_⟩
  simpa only [centeredPolynomial, natDegree_comp_translate, inverse_line_length_comp_translate] using hD

end EHP
end
end

-- ===== EHP.PolynomialCrofton =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal

namespace EHP

/-- Cauchy--Crofton for every Borel portion of a polynomial inverse real
line. The proof constructs countably many analytic charts and includes
all points above critical values as a finite exceptional set. -/
theorem crofton_polynomial_real_subset (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount S θ h) = 2 * μH[1] S := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := S \ C
  have hC : C.Finite := critical_fibers_finite p hn
  have hG : MeasurableSet G := hS.diff hC.measurableSet
  have hgood : (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount G θ h) = 2 * μH[1] G := by
    rcases G.eq_empty_or_nonempty with he | hne
    · simp [he, curveIntersectionCount]
    let : Nonempty G := hne.to_subtype
    have hloc (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z.1 ∈ U ∧
        {w : ℂ | w ∈ U ∧ (p.eval w).im = 0} ⊆ A.trace :=
      exists_regular_inverse_line_arc p hn z.1 (hreal z.1 z.2.1) z.2.2
    choose A U hU hzU hsub using hloc
    have hcover : G ⊆ ⋃ z : G, U z := by
      intro z hz
      exact z3.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
    obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
      U hU hcover
    apply crofton_of_countable_analytic_cover G hG (fun i => A (v i))
    intro z hz
    obtain ⟨i, hi⟩ := z3.mp (hv hz)
    exact z3.mpr ⟨i, hsub (v i) ⟨hi, hreal z hz.1⟩⟩
  have hD : (S ∩ C).Countable := (hC.inter_of_right S).countable
  have heq : G ∪ (S ∩ C) = S := by
    ext z
    simp only [G, xq, q4, zs]
    tauto
  have h := crofton_union_countable G (S ∩ C) hD hgood
  simpa only [heq] using h

/-- The exact Crofton normalization for the target truncations used in
the line deficit. -/
theorem crofton_inverse_line_truncation (p : ℂ[X]) (hn : 0 < p.natDegree) (R : ℝ) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (inverseLineTruncation p R) θ h) =
        2 * μH[1] (inverseLineTruncation p R) := by
  apply crofton_polynomial_real_subset p hn
  · exact p.continuous.measurable
      ((isCompact_Icc.image z2).measurableSet)
  · intro z hz
    exact ((mem_inverseLineTruncation p R z).mp hz).1

end EHP
end
end

-- ===== EHP.ProjectionBounds =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric Topology
open scoped Topology ENNReal NNReal

namespace EHP

theorem abs_normalProjection_le (θ : ℝ) (z : ℂ) : |normalProjection θ z| ≤ ‖z‖ := by
  have hunit : ‖z1 (-(θ : ℂ) * z0)‖ = 1 := by
    simpa only [Complex.ofReal_neg] using xd (-θ)
  exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, hunit, one_mul])

theorem AnalyticArc.projection_bound_subset (A : AnalyticArc) (S : Set ℂ)
    (hS : MeasurableSet S) (hsub : S ⊆ A.trace) (θ : ℝ) :
    (∫⁻ h : ℝ, curveIntersectionCount S θ h) ≤ μH[1] S := by
  obtain ⟨T, hTm, hTI, hT⟩ := A.borel_subset_representation S hS hsub
  have hinjT := A.injective.mono (zw hTI)
  have hanT : ∀ z ∈ z5 '' T, AnalyticAt ℂ A.map z :=
    fun z hz => A.analytic z (zw hTI hz)
  rw [← hT]
  change (∫⁻ h : ℝ, curveIntersectionCount ((fun t : ℝ => A.map t) '' T) θ h) ≤
    μH[1] ((fun t : ℝ => A.map t) '' T)
  rw [projection_count_integral_on A.map T hTm hinjT hanT,
    length_image_real_subset A.map A.left A.right T hTm hTI
      A.injective A.analytic A.derivative_ne_zero]
  apply lintegral_mono
  intro t
  exact (ENNReal.ofReal_le_ofReal (abs_normalProjection_le θ (deriv A.map t))).trans_eq
    (by simp [enorm_eq_nnnorm])

theorem projection_properties_of_countable_analytic_cover
    (S : Set ℂ) (hS : MeasurableSet S) (A : ℕ → AnalyticArc)
    (hcover : S ⊆ ⋃ i, (A i).trace) :
    Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount S θ h) ∧
      ∀ θ, (∫⁻ h : ℝ, curveIntersectionCount S θ h) ≤ μH[1] S := by
  classical
  let T : ℕ → Set ℂ := fun i => S ∩ disjointed (fun j => (A j).trace) i
  have hTm (i : ℕ) : MeasurableSet (T i) :=
    hS.inter (MeasurableSet.disjointed (fun j => (A j).isCompact_trace.measurableSet) i)
  have hdis : Pairwise (fun i j => Disjoint (T i) (T j)) :=
    pairwise_disjoint_mono (disjoint_disjointed (fun j => (A j).trace))
      (fun _ => z9)
  have heq : (⋃ i, T i) = S := by
    rw [← xt, iUnion_disjointed, zi hcover]
  have hsub (i : ℕ) : T i ⊆ (A i).trace :=
    z9.trans (disjointed_subset _ i)
  have hdata (i : ℕ) := (A i).crofton_subset (T i) (hTm i) (hsub i)
  have hsum (θ : ℝ) : (∫⁻ h : ℝ, curveIntersectionCount S θ h) =
      ∑' i, ∫⁻ h : ℝ, curveIntersectionCount (T i) θ h := by
    rw [← heq]
    simp_rw [curveIntersectionCount_iUnion T hdis]
    exact lintegral_tsum (fun i => (hdata i).1 θ)
  constructor
  · simp_rw [hsum]
    exact Measurable.tsum (fun i => (hdata i).2.1)
  · intro θ
    rw [hsum, ← heq, measure_iUnion hdis hTm]
    apply ENNReal.tsum_le_tsum
    intro i
    exact (A i).projection_bound_subset (T i) (hTm i) (hsub i) θ

theorem polynomial_projection_properties (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0) :
    Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount S θ h) ∧
      ∀ θ, (∫⁻ h : ℝ, curveIntersectionCount S θ h) ≤ μH[1] S := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := S \ C
  have hC : C.Finite := critical_fibers_finite p hn
  have hG : MeasurableSet G := hS.diff hC.measurableSet
  have hgood : Measurable (fun θ : ℝ => ∫⁻ h : ℝ, curveIntersectionCount G θ h) ∧
      ∀ θ, (∫⁻ h : ℝ, curveIntersectionCount G θ h) ≤ μH[1] G := by
    rcases G.eq_empty_or_nonempty with he | hne
    · simp only [he, curveIntersectionCount, Set.mem_empty_iff_false, false_and,
        Set.ofPred_false, jd, ENat.toENNReal_zero, lintegral_zero, measure_empty]
      exact ⟨measurable_const, fun _ => le_rfl⟩
    let : Nonempty G := hne.to_subtype
    have hloc (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z.1 ∈ U ∧
        {w : ℂ | w ∈ U ∧ (p.eval w).im = 0} ⊆ A.trace :=
      exists_regular_inverse_line_arc p hn z.1 (hreal z.1 z.2.1) z.2.2
    choose A U hU hzU hsub using hloc
    have hcover : G ⊆ ⋃ z : G, U z := by
      intro z hz
      exact z3.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
    obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
      U hU hcover
    apply projection_properties_of_countable_analytic_cover G hG (fun i => A (v i))
    intro z hz
    obtain ⟨i, hi⟩ := z3.mp (hv hz)
    exact z3.mpr ⟨i, hsub (v i) ⟨hi, hreal z hz.1⟩⟩
  have hD : (S ∩ C).Countable := (hC.inter_of_right S).countable
  have heq : G ∪ (S ∩ C) = S := by
    ext z
    simp only [G, xq, q4, zs]
    tauto
  have hproj (θ : ℝ) : (∫⁻ h : ℝ, curveIntersectionCount S θ h) =
      ∫⁻ h : ℝ, curveIntersectionCount G θ h := by
    rw [← heq, projection_integral_union_countable G (S ∩ C) hD]
  constructor
  · simpa only [funext hproj] using hgood.1
  · intro θ
    rw [hproj]
    exact (hgood.2 θ).trans (measure_mono Set.sdiff_subset)

end EHP
end
end

-- ===== EHP.IntersectionBounds =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem normalProjection_rotated_line (θ h x : ℝ) :
    normalProjection θ
      (z1 ((θ : ℂ) * z0) * ((x : ℂ) + (h : ℂ) * z0)) = h := by
  unfold normalProjection
  rw [← mul_assoc, ← x0]
  simp

theorem exists_rotated_line_parameter (θ h : ℝ) (z : ℂ)
    (hz : normalProjection θ z = h) :
    ∃ x : ℝ, z1 ((θ : ℂ) * z0) *
      ((x : ℂ) + (h : ℂ) * z0) = z := by
  let w := z1 (-(θ : ℂ) * z0) * z
  have him : w.im = h := hz
  refine ⟨w.re, ?_⟩
  rw [← him, Complex.re_add_im]
  dsimp [w]
  rw [← mul_assoc, ← x0]
  simp

/-- The geometric intersection set is exactly the injective image of
the real zeros of the corresponding real slice. -/
theorem polynomial_intersection_count_eq (p : ℂ[X]) (θ h : ℝ) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      ((sliceIntersectionParameters p (z1 ((θ : ℂ) * z0)) h).encard :
        ℝ≥0∞) := by
  let g : ℝ → ℂ := fun x => z1 ((θ : ℂ) * z0) *
    ((x : ℂ) + (h : ℂ) * z0)
  have hinj : x4 g := by
    intro x y hxy
    exact zv (add_right_cancel
      (mul_left_cancel₀ (zm _) hxy))
  have heq : {z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h} =
      g '' sliceIntersectionParameters p (z1 ((θ : ℂ) * z0)) h := by
    ext z
    constructor
    · rintro ⟨hpz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      exact ⟨x, by simpa only [sliceIntersectionParameters, zc, hx] using hpz, hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  change (({z : ℂ | (p.eval z).im = 0 ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, hinj.encard_image]

theorem ae_polynomial_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ,
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ p.natDegree := by
  filter_upwards [ae_realSlice_intersection_bound p hp hn] with θ hθ
  intro h
  obtain ⟨hfinite, hcard⟩ := hθ h
  rw [polynomial_intersection_count_eq, ← hfinite.cast_ncard_eq]
  exact_mod_cast hcard

theorem curveIntersectionCount_mono {S T : Set ℂ} (hST : S ⊆ T) (θ h : ℝ) :
    curveIntersectionCount S θ h ≤ curveIntersectionCount T θ h := by
  apply ENat.toENNReal_mono
  exact Set.encard_mono (fun z hz => ⟨hST hz.1, hz.2⟩)

theorem ae_polynomial_subset_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (S : Set ℂ)
    (hS : S ⊆ {z : ℂ | (p.eval z).im = 0}) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ, curveIntersectionCount S θ h ≤ p.natDegree := by
  filter_upwards [ae_polynomial_intersection_bound p hp hn] with θ hθ
  exact fun h => (curveIntersectionCount_mono hS θ h).trans (hθ h)

end EHP
end
end

-- ===== EHP.ProjectionMeasurability =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem projection_count_ae_union_countable (S D : Set ℂ) (hD : D.Countable) (θ : ℝ) :
    curveIntersectionCount (S ∪ D) θ =ᵐ[volume] curveIntersectionCount S θ := by
  have hnull : volume (normalProjection θ '' D) = 0 :=
    (hD.image _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with h hh
  unfold curveIntersectionCount
  congr 2
  ext z
  constructor
  · rintro ⟨hz | hz, heq⟩
    · exact ⟨hz, heq⟩
    · exact (hh ⟨z, hz, heq⟩).elim
  · rintro ⟨hz, heq⟩
    exact ⟨Or.inl hz, heq⟩

theorem projection_count_measurable_of_analytic_cover
    (S : Set ℂ) (hS : MeasurableSet S) (A : ℕ → AnalyticArc)
    (hcover : S ⊆ ⋃ i, (A i).trace) (θ : ℝ) :
    AEMeasurable (curveIntersectionCount S θ) volume := by
  let T : ℕ → Set ℂ := fun i => S ∩ disjointed (fun j => (A j).trace) i
  have hTm (i : ℕ) : MeasurableSet (T i) :=
    hS.inter (MeasurableSet.disjointed (fun j => (A j).isCompact_trace.measurableSet) i)
  have hdis : Pairwise (fun i j => Disjoint (T i) (T j)) :=
    pairwise_disjoint_mono (disjoint_disjointed (fun j => (A j).trace))
      (fun _ => z9)
  have heq : (⋃ i, T i) = S := by
    rw [← xt, iUnion_disjointed, zi hcover]
  have hsub (i : ℕ) : T i ⊆ (A i).trace :=
    z9.trans (disjointed_subset _ i)
  have heqf : curveIntersectionCount S θ =
      (fun h => ∑' i, curveIntersectionCount (T i) θ h) := by
    funext h
    rw [← heq, curveIntersectionCount_iUnion T hdis]
  rw [heqf]
  exact AEMeasurable.tsum (fun i => ((A i).crofton_subset (T i) (hTm i) (hsub i)).1 θ)

theorem polynomial_projection_count_aemeasurable (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0) (θ : ℝ) :
    AEMeasurable (curveIntersectionCount S θ) volume := by
  classical
  let C := p.eval ⁻¹' criticalValues p
  let G := S \ C
  have hC : C.Finite := critical_fibers_finite p hn
  have hG : MeasurableSet G := hS.diff hC.measurableSet
  have hgood : AEMeasurable (curveIntersectionCount G θ) volume := by
    rcases G.eq_empty_or_nonempty with he | hne
    · have hc : curveIntersectionCount G θ = (fun _ : ℝ => (0 : ℝ≥0∞)) := by
        funext h
        simp [he, curveIntersectionCount]
      rw [hc]
      exact aemeasurable_const
    let : Nonempty G := hne.to_subtype
    have hloc (z : G) : ∃ (A : AnalyticArc) (U : Set ℂ), IsOpen U ∧ z.1 ∈ U ∧
        {w : ℂ | w ∈ U ∧ (p.eval w).im = 0} ⊆ A.trace :=
      exists_regular_inverse_line_arc p hn z.1 (hreal z.1 z.2.1) z.2.2
    choose A U hU hzU hsub using hloc
    have hcover : G ⊆ ⋃ z : G, U z := by
      intro z hz
      exact z3.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
    obtain ⟨v, hv⟩ := (HereditarilyLindelofSpace.isLindelof G).indexed_countable_subcover
      U hU hcover
    apply projection_count_measurable_of_analytic_cover G hG (fun i => A (v i)) ?_ θ
    intro z hz
    obtain ⟨i, hi⟩ := z3.mp (hv hz)
    exact z3.mpr ⟨i, hsub (v i) ⟨hi, hreal z hz.1⟩⟩
  have hD : (S ∩ C).Countable := (hC.inter_of_right S).countable
  have heq : G ∪ (S ∩ C) = S := by
    ext z
    simp only [G, xq, q4, zs]
    tauto
  have hae := projection_count_ae_union_countable G (S ∩ C) hD θ
  rw [heq] at hae
  exact hgood.congr hae.symm

theorem curveIntersectionCount_union {S T : Set ℂ} (hdis : Disjoint S T) (θ h : ℝ) :
    curveIntersectionCount (S ∪ T) θ h =
      curveIntersectionCount S θ h + curveIntersectionCount T θ h := by
  have heq : {z : ℂ | z ∈ S ∪ T ∧ normalProjection θ z = h} =
      {z : ℂ | z ∈ S ∧ normalProjection θ z = h} ∪
      {z : ℂ | z ∈ T ∧ normalProjection θ z = h} := by
    ext z
    simp only [zc, xq]
    tauto
  have hd : Disjoint {z : ℂ | z ∈ S ∧ normalProjection θ z = h}
      {z : ℂ | z ∈ T ∧ normalProjection θ z = h} :=
    hdis.mono (fun z hz => hz.1) (fun z hz => hz.1)
  unfold curveIntersectionCount
  rw [heq, j4 hd, ENat.toENNReal_add]

/-- Intersections confined to a countable set do not obstruct additivity
of the integrated projection counts. -/
theorem projection_integral_union (S T : Set ℂ) (hinter : (S ∩ T).Countable)
    (θ : ℝ) (hS : AEMeasurable (curveIntersectionCount S θ) volume)
    (_hT : AEMeasurable (curveIntersectionCount T θ) volume) :
    (∫⁻ h : ℝ, curveIntersectionCount (S ∪ T) θ h) =
      (∫⁻ h : ℝ, curveIntersectionCount S θ h) +
        ∫⁻ h : ℝ, curveIntersectionCount T θ h := by
  have hnull : volume (normalProjection θ '' (S ∩ T)) = 0 :=
    (hinter.image _).measure_zero volume
  have hae : curveIntersectionCount (S ∪ T) θ =ᵐ[volume]
      fun h => curveIntersectionCount S θ h + curveIntersectionCount T θ h := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with h hh
    have heq : {z : ℂ | z ∈ S ∪ T ∧ normalProjection θ z = h} =
        {z : ℂ | z ∈ S ∧ normalProjection θ z = h} ∪
        {z : ℂ | z ∈ T ∧ normalProjection θ z = h} := by
      ext z
      simp only [zc, xq]
      tauto
    have hd : Disjoint {z : ℂ | z ∈ S ∧ normalProjection θ z = h}
        {z : ℂ | z ∈ T ∧ normalProjection θ z = h} := by
      rw [zh]
      intro z hz ht
      exact hh ⟨z, ⟨hz.1, ht.1⟩, hz.2⟩
    unfold curveIntersectionCount
    rw [heq, j4 hd, ENat.toENNReal_add]
  rw [lintegral_congr_ae hae, lintegral_add_left' hS]

theorem curveIntersectionCount_biUnion_finset {ι : Type*} (I : Finset ι)
    (S : ι → Set ℂ) (hdis : zu (I : Set ι) S) (θ h : ℝ) :
    curveIntersectionCount (⋃ i ∈ I, S i) θ h =
      ∑ i ∈ I, curveIntersectionCount (S i) θ h := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [curveIntersectionCount]
  | @insert i I hi ih =>
    have hd : Disjoint (S i) (⋃ j ∈ I, S j) := by
      rw [x2]
      intro j
      rw [x2]
      intro hj
      exact hdis (by simp) (by simp [hj]) (by intro he; exact hi (he ▸ hj))
    have hI : zu (I : Set ι) S := by
      intro j hj k hk hjk
      exact hdis (qp hj) (qp hk) hjk
    simpa only [Finset.set_biUnion_insert, Finset.sum_insert hi,
      curveIntersectionCount_union hd] using congrArg
        (fun t => curveIntersectionCount (S i) θ h + t) (ih hI)

theorem projection_integral_biUnion_finset {ι : Type*} (I : Finset ι)
    (S : ι → Set ℂ) (hdis : zu (I : Set ι) S)
    (θ : ℝ) (hm : ∀ i ∈ I, AEMeasurable (curveIntersectionCount (S i) θ) volume) :
    (∫⁻ h : ℝ, curveIntersectionCount (⋃ i ∈ I, S i) θ h) =
      ∑ i ∈ I, ∫⁻ h : ℝ, curveIntersectionCount (S i) θ h := by
  simp_rw [curveIntersectionCount_biUnion_finset I S hdis]
  exact lintegral_finsetSum' I hm

end EHP
end
end

-- ===== EHP.ProjectedEnds =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

theorem normalProjection_sub (θ : ℝ) (z w : ℂ) :
    normalProjection θ (z - w) = normalProjection θ z - normalProjection θ w := by
  simp [normalProjection, mul_sub, Complex.sub_im]

/-- The projection error is controlled by the same derivative error in
every direction, including directions parallel to an asymptotic ray. -/
theorem projected_speed_error_bound (θ : ℝ) (u v : ℂ) (hu : ‖u‖ = 1) :
    abs (|normalProjection θ (u * v)| - |normalProjection θ u|) ≤ ‖v - 1‖ := by
  calc
    _ ≤ |normalProjection θ (u * v) - normalProjection θ u| :=
      abs_abs_sub_abs_le_abs_sub _ _
    _ = |normalProjection θ (u * v - u)| := by rw [normalProjection_sub]
    _ ≤ ‖u * v - u‖ := abs_normalProjection_le θ _
    _ = ‖v - 1‖ := by rw [← mul_sub_one, norm_mul, hu, one_mul]

theorem projection_count_ray_segment (f : ℂ → ℂ) (u : ℂ) (hu : u ≠ 0)
    (a b θ : ℝ)
    (hinj : z7 f ((fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b))
    (han : ∀ z ∈ (fun r : ℝ => u * (r : ℂ)) '' Set.Icc a b, AnalyticAt ℂ f z) :
    (∫⁻ h : ℝ,
      curveIntersectionCount ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b) θ h) =
      ∫⁻ r in Set.Icc a b, z4 |normalProjection θ (u * deriv f (u * (r : ℂ)))| := by
  let g : ℂ → ℂ := fun z => f (u * z)
  have hgi : z7 g (z5 '' Set.Icc a b) := by
    rintro z ⟨r, hr, rfl⟩ w ⟨s, hs, rfl⟩ heq
    exact mul_left_cancel₀ hu (hinj ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩ heq)
  have hga : ∀ z ∈ z5 '' Set.Icc a b, AnalyticAt ℂ g z := by
    rintro z ⟨r, hr, rfl⟩
    exact (han _ ⟨r, hr, rfl⟩).comp (analyticAt_const.mul analyticAt_id)
  have hgd (r : ℝ) (hr : r ∈ Set.Icc a b) :
      deriv g (r : ℂ) = u * deriv f (u * (r : ℂ)) := by
    have h := (han _ ⟨r, hr, rfl⟩).hasStrictDerivAt.comp (r : ℂ)
      ((hasStrictDerivAt_id (r : ℂ)).const_mul u)
    simpa only [g, jb, mul_one, mul_comm] using h.hasDerivAt.deriv
  have heq := projection_count_integral g a b θ hgi hga
  change (∫⁻ h : ℝ, curveIntersectionCount ((fun t : ℝ => g t) '' Set.Icc a b) θ h) = _
  rw [heq]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro r hr
  dsimp only
  rw [hgd r hr]

theorem ray_derivative_error_integrableAtFilter (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    IntegrableAtFilter (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) atTop := by
  have hm : Measurable (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) :=
    (((measurable_deriv f).comp
      (continuous_const.mul z2).measurable).sub measurable_const).norm
  have hc : IntegrableAtFilter (fun r : ℝ => (r⁻¹)^2) atTop := by
    have h : IntegrableAtFilter (fun r : ℝ => r ^ (-2 : ℝ)) atTop :=
      integrableAtFilter_rpow_atTop_iff.mpr (by norm_num)
    simpa only [j5, zpow_neg, zpow_ofNat, inv_pow] using h
  have ho : (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) =O[atTop]
      (fun r : ℝ => (r⁻¹)^2) := by
    obtain ⟨C, hC⟩ := isBigO_iff.mp (hO.comp_tendsto (tendsto_unit_ray_cobounded u hu))
    apply isBigO_iff.mpr
    refine ⟨C, ?_⟩
    filter_upwards [hC] with r hr
    simpa [norm_pow, norm_inv, hu] using hr
  exact ho.integrableAtFilter hm.stronglyMeasurable.stronglyMeasurableAtFilter hc

/-- One starting radius works for all projection directions. -/
theorem projected_ray_error_integrable (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ a : ℝ, R ≤ a →
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) (Set.Ici a) ∧
      ∀ θ : ℝ, IntegrableOn
        (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))| -
          |normalProjection θ u|) (Set.Ici a) := by
  obtain ⟨R, hR⟩ := integrableAtFilter_atTop_iff.mp
    (ray_derivative_error_integrableAtFilter f hO u hu)
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro a ha
  have hint := hR.mono_set (q6.mpr ((le_max_left R 1).trans ha))
  refine ⟨hint, fun θ => ?_⟩
  have hm : Measurable (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))| -
      |normalProjection θ u|) := by
    unfold normalProjection
    apply Measurable.sub _ measurable_const
    apply continuous_abs.measurable.comp
    apply zr.measurable.comp
    exact measurable_const.mul (measurable_const.mul
      ((measurable_deriv f).comp (continuous_const.mul z2).measurable))
  apply hint.mono' hm.aestronglyMeasurable
  exact z8 (fun r => by
    simpa only [zd] using projected_speed_error_bound θ u
      (deriv f (u * (r : ℂ))) hu)

end EHP
end
end

-- ===== EHP.ProjectionDecomposition =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

/-- The projection version of the core/end decomposition. Each end
contributes its absolute projected velocity, and shared endpoints have
zero measure in the offset variable. -/
theorem inverse_line_projection_decomposition (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b θ : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : z7 f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    (∫⁻ h : ℝ, curveIntersectionCount (inverseLineTruncation p b) θ h) =
      (∫⁻ h : ℝ, curveIntersectionCount (inverseLineTruncation p a) θ h) +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫⁻ r in Set.Icc a b,
          z4 |normalProjection θ (u * deriv f (u * (r : ℂ)))| := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  let E : ℂ → Set ℂ := fun u => (fun r : ℝ => f (u * (r : ℂ))) '' Set.Icc a b
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    z6 ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hbound (u : ℂ) (hu : u ∈ U) (r : ℝ) (hr : r ∈ Set.Icc a b) : a ≤ ‖u * (r : ℂ)‖ := by
    simpa [norm_mul, hunit u hu, abs_of_pos (ha.trans_le hr.1)] using hr.1
  have hcompact (u : ℂ) (hu : u ∈ U) : IsCompact (E u) := by
    apply isCompact_Icc.image_of_continuousOn
    intro r hr
    have hc : ContinuousAt (fun t : ℝ => u * (t : ℂ)) r := by fun_prop
    exact ((hanalytic _ (hbound u hu r hr)).continuousAt.comp
      (f := fun t : ℝ => u * (t : ℂ)) (x := r) hc).continuousWithinAt
  have heq : inverseLineTruncation p b = inverseLineTruncation p a ∪ ⋃ u ∈ U, E u :=
    inverse_line_core_and_ends p hn f a b ha hab hinj hpower
  have hreal (u : ℂ) (hu : u ∈ U) : ∀ z ∈ E u, (p.eval z).im = 0 := by
    intro z hz
    have hzΓ : z ∈ inverseLineTruncation p b := by
      rw [heq]
      exact Or.inr (z3.mpr ⟨u, z3.mpr ⟨hu, hz⟩⟩)
    exact ((mem_inverseLineTruncation p b z).mp hzΓ).1
  have hcount (u : ℂ) (hu : u ∈ U) : AEMeasurable (curveIntersectionCount (E u) θ) volume :=
    polynomial_projection_count_aemeasurable p hn (E u) (hcompact u hu).measurableSet
      (hreal u hu) θ
  have hmeas : MeasurableSet (⋃ u ∈ U, E u) :=
    MeasurableSet.biUnion U.countable_toSet (fun u hu => (hcompact u hu).measurableSet)
  have hcountAll : AEMeasurable (curveIntersectionCount (⋃ u ∈ U, E u) θ) volume := by
    apply polynomial_projection_count_aemeasurable p hn _ hmeas ?_ θ
    intro z hz
    obtain ⟨u, hzu⟩ := z3.mp hz
    obtain ⟨hu, hzE⟩ := z3.mp hzu
    exact hreal u hu z hzE
  have hcore : AEMeasurable (curveIntersectionCount (inverseLineTruncation p a) θ) volume := by
    apply polynomial_projection_count_aemeasurable p hn
    · exact p.continuous.measurable
        ((isCompact_Icc.image z2).measurableSet)
    · intro z hz
      exact ((mem_inverseLineTruncation p a z).mp hz).1
  have hinter : (inverseLineTruncation p a ∩ ⋃ u ∈ U, E u).Countable := by
    apply ((U.finite_toSet.image (fun u => f (u * (a : ℂ)))).countable).mono
    rintro z ⟨hz, hze⟩
    obtain ⟨u, hzu⟩ := z3.mp hze
    obtain ⟨hu, hzeu⟩ := z3.mp hzu
    have he := core_inter_end_subset_endpoint p hn f a b ha hpower u (hunit u hu) ⟨hz, hzeu⟩
    exact ⟨u, hu, (x1.mp he).symm⟩
  have hpair : zu (U : Set ℂ) E := by
    intro u hu v hv huv
    exact image_ray_segments_disjoint f a b ha hinj u v (hunit u hu) (hunit v hv) huv
  rw [heq, projection_integral_union _ _ hinter θ hcore hcountAll,
    projection_integral_biUnion_finset U E hpair θ hcount]
  congr 1
  apply za rfl
  intro u hu
  apply projection_count_ray_segment f u (by
    intro hz
    simpa [hz] using hunit u hu) a b θ
  · apply hinj.mono
    rintro z ⟨r, hr, rfl⟩
    exact hbound u hu r hr
  · rintro z ⟨r, hr, rfl⟩
    exact hanalytic _ (hbound u hu r hr)

end EHP
end
end

-- ===== EHP.ProjectedTail =====


section

noncomputable section

open MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

theorem continuous_normalProjection (θ : ℝ) : Continuous (normalProjection θ) := by
  unfold normalProjection
  fun_prop

theorem normalProjection_mul_real (θ : ℝ) (u : ℂ) (r : ℝ) :
    normalProjection θ (u * (r : ℂ)) = r * normalProjection θ u := by
  simp [normalProjection, zg, mul_comm]
  ring

theorem exterior_derivative_tendsto_one (f : ℂ → ℂ)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2)) :
    Tendsto (deriv f) (Bornology.cobounded ℂ) (𝓝 1) := by
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded
  have hd : Tendsto (fun w : ℂ => deriv f w - 1) (Bornology.cobounded ℂ) (𝓝 0) :=
    hO.trans_tendsto (by simpa using hi.pow 2)
  simpa using hd.add (tendsto_const_nhds (x := (1 : ℂ)))

theorem projected_ray_position_error_tendsto_zero (f : ℂ → ℂ)
    (hO : (fun w : ℂ => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹))
    (u : ℂ) (hu : ‖u‖ = 1) (θ : ℝ) :
    Tendsto (fun r : ℝ => normalProjection θ (f (u * (r : ℂ))) -
      r * normalProjection θ u) atTop (𝓝 0) := by
  have hz : Tendsto (fun w : ℂ => f w - w) (Bornology.cobounded ℂ) (𝓝 0) :=
    hO.trans_tendsto tendsto_inv₀_cobounded
  have h := (continuous_normalProjection θ).continuousAt.tendsto.comp
    (hz.comp (tendsto_unit_ray_cobounded u hu))
  change Tendsto (fun r : ℝ => normalProjection θ (f (u * (r : ℂ)) - u * (r : ℂ)))
    atTop (𝓝 (normalProjection θ 0)) at h
  have hzero : normalProjection θ 0 = 0 := by simp [normalProjection]
  simpa only [normalProjection_sub, normalProjection_mul_real, hzero] using h

theorem hasStrictDerivAt_projected_ray (f : ℂ → ℂ) (u : ℂ) (θ r : ℝ)
    (hf : AnalyticAt ℂ f (u * (r : ℂ))) :
    HasStrictDerivAt (fun t : ℝ => normalProjection θ (f (u * (t : ℂ))))
      (normalProjection θ (u * deriv f (u * (r : ℂ)))) r := by
  have h := (hf.hasStrictDerivAt.comp (r : ℂ)
    ((hasStrictDerivAt_id (r : ℂ)).const_mul u)).const_mul
      (z1 (-(θ : ℂ) * z0))
  have hh := hasStrictDerivAt_im_comp_ofReal h
  simpa only [jb, normalProjection, mul_one, mul_comm (deriv f _) u] using hh

/-- In any direction not parallel to the asymptotic ray, its oriented
projection is strictly increasing sufficiently far out. -/
theorem projected_ray_eventually_strictMono (f : ℂ → ℂ) (R₀ : ℝ)
    (han : ∀ w : ℂ, R₀ ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hO : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) (θ ε : ℝ) (hε : 0 < ε * normalProjection θ u) :
    ∃ R : ℝ, 0 < R ∧ R₀ ≤ R ∧
      StrictMonoOn (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici R) ∧
      ContinuousOn (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici R) := by
  have hd := (exterior_derivative_tendsto_one f hO).comp (tendsto_unit_ray_cobounded u hu)
  have hc : Continuous (fun v : ℂ => ε * normalProjection θ (u * v)) := by
    exact continuous_const.mul ((continuous_normalProjection θ).comp (continuous_const.mul continuous_id))
  have hpos : ∀ᶠ r : ℝ in atTop,
      0 < ε * normalProjection θ (u * deriv f (u * (r : ℂ))) := by
    have ht := hc.continuousAt.tendsto.comp hd
    apply ht.eventually
    simpa using lt_mem_nhds hε
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hpos
  let R := max 1 (max R₀ R₁)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR₀ : R₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR₁' : R₁ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hder (r : ℝ) (hr : r ∈ Set.Ici R) :
      HasStrictDerivAt (fun t : ℝ => ε * normalProjection θ (f (u * (t : ℂ))))
        (ε * normalProjection θ (u * deriv f (u * (r : ℂ)))) r := by
    apply (hasStrictDerivAt_projected_ray f u θ r ?_).const_mul ε
    apply han
    simpa [norm_mul, hu, abs_of_pos (hR.trans_le hr)] using hR₀.trans hr
  have hcont : ContinuousOn (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ))))
      (Set.Ici R) := fun r hr => (hder r hr).hasDerivAt.continuousAt.continuousWithinAt
  refine ⟨R, hR, hR₀, ?_, hcont⟩
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici R) hcont
  · intro r hr
    exact (hder r (interior_subset hr)).hasDerivAt.hasDerivWithinAt
  · intro r hr
    exact hR₁ r (hR₁'.trans (interior_subset hr))

theorem projected_ray_tendsto_atTop (f : ℂ → ℂ)
    (hO : (fun w : ℂ => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹))
    (u : ℂ) (hu : ‖u‖ = 1) (θ ε : ℝ) (hε : 0 < ε * normalProjection θ u) :
    Tendsto (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) atTop atTop := by
  have herr := (projected_ray_position_error_tendsto_zero f hO u hu θ).const_mul ε
  have hlin : Tendsto (fun r : ℝ => (ε * normalProjection θ u) * r) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hε).mpr tendsto_id
  have h := hlin.atTop_add herr
  convert h using 1
  funext r
  ring

end EHP
end
end

-- ===== EHP.ProjectionReal =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

def projectionLength (S : Set ℂ) (θ : ℝ) : ℝ :=
  (∫⁻ h : ℝ, curveIntersectionCount S θ h).toReal

theorem projectionLength_nonneg (S : Set ℂ) (θ : ℝ) : 0 ≤ projectionLength S θ :=
  ENNReal.toReal_nonneg

theorem polynomial_projectionLength_bound (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0)
    (hfinite : μH[1] S < ⊤) (θ : ℝ) :
    projectionLength S θ ≤ (μH[1] S).toReal :=
  j6 hfinite.ne ((polynomial_projection_properties p hn S hS hreal).2 θ)

theorem polynomial_projectionLength_integrable (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0)
    (hfinite : μH[1] S < ⊤) :
    IntegrableOn (projectionLength S) (Set.Icc (0 : ℝ) Real.pi) := by
  apply integrable_toReal_of_lintegral_ne_top
    (polynomial_projection_properties p hn S hS hreal).1.aemeasurable
  rw [crofton_polynomial_real_subset p hn S hS hreal]
  exact ENNReal.mul_ne_top (by norm_num) hfinite.ne

theorem integral_polynomial_projectionLength (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Set ℂ) (hS : MeasurableSet S) (hreal : ∀ z ∈ S, (p.eval z).im = 0)
    (hfinite : μH[1] S < ⊤) :
    (∫ θ in Set.Icc (0 : ℝ) Real.pi, projectionLength S θ) = 2 * (μH[1] S).toReal := by
  have hdata := polynomial_projection_properties p hn S hS hreal
  unfold projectionLength
  rw [integral_toReal hdata.1.aemeasurable
    (z8 (fun θ => (hdata.2 θ).trans_lt hfinite)),
    crofton_polynomial_real_subset p hn S hS hreal, q7]
  norm_num

theorem inverse_line_real_projection_decomposition (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b θ : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : z7 f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    projectionLength (inverseLineTruncation p b) θ =
      projectionLength (inverseLineTruncation p a) θ +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫ r in a..b, |normalProjection θ (u * deriv f (u * (r : ℂ)))| := by
  have heq := inverse_line_projection_decomposition p hn f a b θ ha hab hinj hanalytic hpower
  have hmeas : MeasurableSet (inverseLineTruncation p b) := p.continuous.measurable
    ((isCompact_Icc.image z2).measurableSet)
  have hreal : ∀ z ∈ inverseLineTruncation p b, (p.eval z).im = 0 :=
    fun z hz => ((mem_inverseLineTruncation p b z).mp hz).1
  have hfinite : (∫⁻ h : ℝ, curveIntersectionCount (inverseLineTruncation p b) θ h) < ⊤ :=
    ((polynomial_projection_properties p hn _ hmeas hreal).2 θ).trans_lt
      (inverse_line_segment_length_lt_top p hn (-(b ^ p.natDegree)) (b ^ p.natDegree))
  rw [heq] at hfinite
  obtain ⟨hcore, hsum⟩ := x6.mp hfinite
  unfold projectionLength
  rw [heq, xj hcore.ne hsum.ne,
    xi (fun u hu => (q8.mp hsum u hu).ne)]
  congr 1
  apply za rfl
  intro u hu
  have hm : Measurable (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))|) :=
    continuous_abs.measurable.comp ((continuous_normalProjection θ).measurable.comp
      (measurable_const.mul ((measurable_deriv f).comp
        (continuous_const.mul z2).measurable)))
  have hi := integral_eq_lintegral_of_nonneg_ae
    (μ := volume.restrict (Set.Icc a b))
    (z8 (fun r : ℝ => abs_nonneg
      (normalProjection θ (u * deriv f (u * (r : ℂ)))))) hm.aestronglyMeasurable
  rw [← hi, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

end EHP
end
end

-- ===== EHP.ProjectionDeficitLimit =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

def modelProjectionSlope (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ u ∈ nthRootsFinset (2 * n) (1 : ℂ), |normalProjection θ u|

theorem modelProjectionSlope_nonneg (n : ℕ) (θ : ℝ) : 0 ≤ modelProjectionSlope n θ :=
  qa (fun _ _ => abs_nonneg _)

theorem modelProjectionSlope_le (n : ℕ) (hn : 0 < n) (θ : ℝ) :
    modelProjectionSlope n θ ≤ 2 * n := by
  have hn2 : 0 < 2 * n := by omega
  have hcard : (nthRootsFinset (2 * n) (1 : ℂ)).card = 2 * n :=
    (zf (2 * n) hn2.ne').card_nthRootsFinset
  calc
    _ ≤ ∑ u ∈ nthRootsFinset (2 * n) (1 : ℂ), (1 : ℝ) := by
      apply jc
      intro u hu
      exact (abs_normalProjection_le θ u).trans_eq
        (z6 ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne')
    _ = 2 * n := by simp [hcard]

theorem inverse_line_projection_renormalized_identity (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b θ : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : z7 f {w | a ≤ ‖w‖})
    (hanalytic : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    modelProjectionSlope p.natDegree θ * b - projectionLength (inverseLineTruncation p b) θ =
      modelProjectionSlope p.natDegree θ * a - projectionLength (inverseLineTruncation p a) θ -
        ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
          ∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
            |normalProjection θ u|) := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hint (u : ℂ) (hu : u ∈ U) :
      IntervalIntegrable (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))|)
        volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro r hr
    have hunit : ‖u‖ = 1 :=
      z6 ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    have hbound : a ≤ ‖u * (r : ℂ)‖ := by
      simpa [norm_mul, hunit, abs_of_pos (ha.trans_le hr.1)] using hr.1
    have hc : ContinuousAt (fun t : ℝ => u * (t : ℂ)) r := by fun_prop
    have hd : ContinuousAt (fun t : ℝ => deriv f (u * (t : ℂ))) r :=
      (hanalytic _ hbound).deriv.continuousAt.comp
        (f := fun t : ℝ => u * (t : ℂ)) (x := r) hc
    exact (continuous_abs.continuousAt.comp
      ((continuous_normalProjection θ).continuousAt.comp (hd.const_mul u))).continuousWithinAt
  have heach (u : ℂ) (hu : u ∈ U) :
      (∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|)) =
      (∫ r in a..b, |normalProjection θ (u * deriv f (u * (r : ℂ)))|) -
        (b - a) * |normalProjection θ u| := by
    rw [intervalIntegral.integral_sub (hint u hu) intervalIntegrable_const]
    simp
  have hsum :
      (∑ u ∈ U, ∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|)) =
      (∑ u ∈ U, ∫ r in a..b, |normalProjection θ (u * deriv f (u * (r : ℂ)))|) -
        (b - a) * modelProjectionSlope p.natDegree θ := by
    rw [za rfl heach, zz, ← Finset.mul_sum]
    rfl
  rw [inverse_line_real_projection_decomposition p hn f a b θ ha hab hinj hanalytic hpower]
  change _ = _ - ∑ u ∈ U, _
  rw [hsum]
  ring

/-- Every direction has a finite renormalized projection limit. The
radius for the integral representation is independent of the direction. -/
theorem exists_centered_projection_deficit_limits (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ D : ℝ → ℝ, ∀ θ : ℝ, Tendsto
      (fun R : ℝ => modelProjectionSlope p.natDegree θ * R -
        projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 (D θ)) := by
  classical
  obtain ⟨f, R₀, hR₀, hinj, hall, hcover, hO, hO'⟩ :=
    exists_centered_exterior_cover p hp hn hcenter
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hevent : ∀ᶠ a : ℝ in atTop, ∀ u ∈ U, ∀ θ : ℝ,
      IntegrableOn (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|) (Set.Ici a) := by
    apply (eventually_all_finset U).mpr
    intro u hu
    have hunit : ‖u‖ = 1 :=
      z6 ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    obtain ⟨R, hR, hlim⟩ := projected_ray_error_integrable f hO' u hunit
    filter_upwards [eventually_ge_atTop R] with a ha
    exact (hlim a ha).2
  obtain ⟨a, ha⟩ := (hevent.and (eventually_ge_atTop R₀)).exists
  have hap : 0 < a := hR₀.trans_le ha.2
  have hinja : z7 f {w | a ≤ ‖w‖} :=
    hinj.mono (fun w hw => ha.2.trans hw)
  have hana : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w := fun w hw => (hall w (ha.2.trans hw)).1
  have hpowa : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
    fun w hw => (hall w (ha.2.trans hw)).2
  let D : ℝ → ℝ := fun θ => modelProjectionSlope p.natDegree θ * a -
    projectionLength (inverseLineTruncation p a) θ -
    ∑ u ∈ U, ∫ r in Set.Ioi a, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
      |normalProjection θ u|)
  refine ⟨D, fun θ => ?_⟩
  have ht : Tendsto (fun b : ℝ => modelProjectionSlope p.natDegree θ * a -
      projectionLength (inverseLineTruncation p a) θ -
      ∑ u ∈ U, ∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|)) atTop (𝓝 (D θ)) := by
    apply tendsto_const_nhds.sub
    apply tendsto_finsetSum U
    intro u hu
    exact intervalIntegral_tendsto_integral_Ioi a
      ((ha.1 u hu θ).mono_set qr) tendsto_id
  apply ht.congr'
  filter_upwards [eventually_ge_atTop a] with b hab
  exact (inverse_line_projection_renormalized_identity p hn f a b θ hap hab hinja hana hpowa).symm

end EHP
end
end

-- ===== EHP.InfiniteEnds =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

theorem inverse_real_eq_core_and_infinite_ends (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a : ℝ) (ha : 0 < a)
    (hinj : z7 f {w | a ≤ ‖w‖})
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    {z : ℂ | (p.eval z).im = 0} = inverseLineTruncation p a ∪
      ⋃ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        (fun r : ℝ => f (u * (r : ℂ))) '' Set.Ici a := by
  ext z
  constructor
  · intro hz
    let b := max a (1 + ‖p.eval z‖)
    have hab : a ≤ b := le_max_left _ _
    have hb : 1 ≤ b := (by linarith [norm_nonneg (p.eval z)] : 1 ≤ 1 + ‖p.eval z‖).trans
      (le_max_right _ _)
    have hzb : z ∈ inverseLineTruncation p b := by
      rw [mem_inverseLineTruncation]
      refine ⟨hz, ?_⟩
      exact (le_trans (by linarith : ‖p.eval z‖ ≤ 1 + ‖p.eval z‖)
        (le_max_right _ _)).trans (le_self_pow₀ hb hn.ne')
    rw [inverse_line_core_and_ends p hn f a b ha hab hinj hpower] at hzb
    rcases hzb with hcore | hends
    · exact Or.inl hcore
    · right
      obtain ⟨u, hzu⟩ := z3.mp hends
      obtain ⟨hu, r, hr, rfl⟩ := z3.mp hzu
      exact z3.mpr ⟨u, z3.mpr ⟨hu, r, hr.1, rfl⟩⟩
  · rintro (hcore | hends)
    · exact ((mem_inverseLineTruncation p a z).mp hcore).1
    · obtain ⟨u, hzu⟩ := z3.mp hends
      obtain ⟨hu, r, hr, rfl⟩ := z3.mp hzu
      have hzr : f (u * (r : ℂ)) ∈ inverseLineTruncation p r := by
        rw [inverse_line_core_and_ends p hn f a r ha hr hinj hpower]
        exact Or.inr (z3.mpr ⟨u, z3.mpr
          ⟨hu, r, ⟨hr, le_rfl⟩, rfl⟩⟩)
      exact ((mem_inverseLineTruncation p r _).mp hzr).1

theorem inverse_real_eq_core_and_open_ends (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a : ℝ) (ha : 0 < a)
    (hinj : z7 f {w | a ≤ ‖w‖})
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree) :
    {z : ℂ | (p.eval z).im = 0} = inverseLineTruncation p a ∪
      ⋃ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        (fun r : ℝ => f (u * (r : ℂ))) '' Set.Ioi a := by
  rw [inverse_real_eq_core_and_infinite_ends p hn f a ha hinj hpower]
  apply q2
  · rintro z (hcore | hends)
    · exact Or.inl hcore
    · obtain ⟨u, hzu⟩ := z3.mp hends
      obtain ⟨hu, r, hr, rfl⟩ := z3.mp hzu
      rcases lt_or_eq_of_le (xm.mp hr) with hlt | heq
      · exact Or.inr (z3.mpr ⟨u, z3.mpr ⟨hu, r, hlt, rfl⟩⟩)
      · subst r
        left
        rw [inverse_line_core_and_ends p hn f a a ha le_rfl hinj hpower]
        exact Or.inr (z3.mpr ⟨u, z3.mpr
          ⟨hu, a, ⟨le_rfl, le_rfl⟩, rfl⟩⟩)
  · rintro z (hcore | hends)
    · exact Or.inl hcore
    · obtain ⟨u, hzu⟩ := z3.mp hends
      obtain ⟨hu, r, hr, rfl⟩ := z3.mp hzu
      exact Or.inr (z3.mpr ⟨u, z3.mpr
        ⟨hu, r, xm.mpr (xx.mp hr).le, rfl⟩⟩)

end EHP
end
end

-- ===== EHP.RootDirections =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem normalProjection_neg (θ : ℝ) (z : ℂ) :
    normalProjection θ (-z) = -normalProjection θ z := by
  simp [normalProjection]

theorem normalProjection_eq_norm_mul_sin (θ : ℝ) (v : ℂ) :
    normalProjection θ v = ‖v‖ * zl (v.arg - θ) := by
  have hc : z1 (-(θ : ℂ) * z0) * v =
      (‖v‖ : ℂ) * z1 (((v.arg - θ : ℝ) : ℂ) * z0) := by
    calc
      _ = z1 (-(θ : ℂ) * z0) *
          ((‖v‖ : ℂ) * z1 ((v.arg : ℂ) * z0)) :=
        congrArg _ (zx v).symm
      _ = (‖v‖ : ℂ) * (z1 (-(θ : ℂ) * z0) *
          z1 ((v.arg : ℂ) * z0)) := by ring
      _ = _ := by
        rw [← x0]
        congr 2
        push_cast
        ring
  unfold normalProjection
  rw [hc]
  simp [zg, qj]

theorem countable_zero_projection_directions (u : ℂ) (hu : u ≠ 0) :
    {θ : ℝ | normalProjection θ u = 0}.Countable := by
  apply (q1 (fun k : ℤ => u.arg - (k : ℝ) * Real.pi)).mono
  intro θ hθ
  change normalProjection θ u = 0 at hθ
  rw [normalProjection_eq_norm_mul_sin] at hθ
  have hs : zl (u.arg - θ) = 0 := (mul_eq_zero.mp hθ).resolve_left (norm_ne_zero_iff.mpr hu)
  obtain ⟨k, hk⟩ := xz.mp hs
  exact ⟨k, by linarith⟩

theorem ae_root_directions_nondegenerate (n : ℕ) (hn : 0 < n) :
    ∀ᵐ θ : ℝ, ∀ u ∈ nthRootsFinset (2 * n) (1 : ℂ), normalProjection θ u ≠ 0 := by
  apply (eventually_all_finset _).mpr
  intro u hu
  have hn2 : 0 < 2 * n := by omega
  have hunit : ‖u‖ = 1 :=
    z6 ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hunz : u ≠ 0 := by intro hz; simp [hz] at hunit
  rw [ae_iff]
  simpa using (countable_zero_projection_directions u hunz).measure_zero volume

theorem neg_mem_even_roots {n : ℕ} (hn : 0 < n) {u : ℂ}
    (hu : u ∈ nthRootsFinset (2 * n) (1 : ℂ)) :
    -u ∈ nthRootsFinset (2 * n) (1 : ℂ) := by
  have hn2 : 0 < 2 * n := by omega
  rw [mem_nthRootsFinset hn2 1] at hu ⊢
  simpa [pow_mul] using hu

/-- Exactly half of the asymptotic rays point to each side of any
nonparallel projection direction. -/
theorem positive_root_directions_card (n : ℕ) (hn : 0 < n) (θ : ℝ)
    (hθ : ∀ u ∈ nthRootsFinset (2 * n) (1 : ℂ), normalProjection θ u ≠ 0) :
    ((nthRootsFinset (2 * n) (1 : ℂ)).filter (fun u => 0 < normalProjection θ u)).card = n := by
  classical
  let U := nthRootsFinset (2 * n) (1 : ℂ)
  have hcard : U.card = 2 * n :=
    (zf (2 * n) (by omega)).card_nthRootsFinset
  have hbij : (U.filter (fun u => 0 < normalProjection θ u)).card =
      (U.filter (fun u => ¬0 < normalProjection θ u)).card := by
    apply Finset.card_bij (fun u _ => -u)
    · intro u hu
      obtain ⟨hu, hpos⟩ := xo.mp hu
      exact xo.mpr ⟨neg_mem_even_roots hn hu, by
        rw [normalProjection_neg]
        linarith⟩
    · intro u hu v hv heq
      exact neg_injective heq
    · intro v hv
      obtain ⟨hv, hneg⟩ := xo.mp hv
      refine ⟨-v, xo.mpr ⟨neg_mem_even_roots hn hv, ?_⟩, neg_neg v⟩
      rw [normalProjection_neg]
      have hne := hθ v hv
      have hle := le_of_not_gt hneg
      rcases lt_or_eq_of_le hle with hlt | heq
      · linarith
      · exact (hne heq).elim
  have hsplit := Finset.card_filter_add_card_filter_not (s := U)
    (fun u => 0 < normalProjection θ u)
  rw [← hbij, hcard] at hsplit
  change (U.filter (fun u => 0 < normalProjection θ u)).card = n
  omega

theorem integral_modelProjectionSlope (n : ℕ) (hn : 0 < n) :
    (∫ θ in Set.Icc (0 : ℝ) Real.pi, modelProjectionSlope n θ) = 4 * n := by
  have hn2 : 0 < 2 * n := by omega
  have hcard : (nthRootsFinset (2 * n) (1 : ℂ)).card = 2 * n :=
    (zf (2 * n) hn2.ne').card_nthRootsFinset
  have hi (u : ℂ) : IntegrableOn (fun θ : ℝ => |normalProjection θ u|)
      (Set.Icc (0 : ℝ) Real.pi) := by
    have hc : Continuous (fun θ : ℝ => |normalProjection θ u|) := by
      unfold normalProjection
      fun_prop
    exact hc.continuousOn.integrableOn_Icc
  unfold modelProjectionSlope
  rw [integral_finsetSum _ (fun u _ => hi u)]
  have heach (u : ℂ) (hu : u ∈ nthRootsFinset (2 * n) (1 : ℂ)) :
      (∫ θ in Set.Icc (0 : ℝ) Real.pi, |normalProjection θ u|) = 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zn.le]
    have h := integral_absolute_normal_projection u
    have hunorm := z6 ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    simpa only [normalProjection, hunorm, mul_one] using h
  rw [za rfl heach]
  simp [hcard]
  ring

end EHP
end
end

-- ===== EHP.TailIntersections =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

theorem projected_ray_eventually_halfline (f : ℂ → ℂ) (R₀ : ℝ)
    (han : ∀ w : ℂ, R₀ ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hO : (fun w : ℂ => f w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹))
    (hO' : (fun w => deriv f w - 1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2))
    (u : ℂ) (hu : ‖u‖ = 1) (θ ε : ℝ) (hε : 0 < ε * normalProjection θ u) :
    ∃ R : ℝ, 0 < R ∧ R₀ ≤ R ∧ ∀ a : ℝ, R ≤ a →
      StrictMonoOn (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici a) ∧
      (fun r : ℝ => ε * normalProjection θ (f (u * (r : ℂ)))) '' Set.Ioi a =
        Set.Ioi (ε * normalProjection θ (f (u * (a : ℂ)))) := by
  obtain ⟨R, hR, hR₀, hmono, hcont⟩ :=
    projected_ray_eventually_strictMono f R₀ han hO' u hu θ ε hε
  refine ⟨R, hR, hR₀, fun a ha => ?_⟩
  have hsub : Set.Ici a ⊆ Set.Ici R := q6.mpr ha
  have hma := hmono.mono hsub
  exact ⟨hma, (hcont.mono hsub).image_Ioi_of_strictMonoOn hma
    (projected_ray_tendsto_atTop f hO u hu θ ε hε)⟩

/-- An open monotone end meets a projected line once precisely when its
offset lies beyond the projected endpoint. -/
theorem monotone_end_intersection_count (g : ℝ → ℂ) (a θ ε : ℝ) (hε : ε ≠ 0)
    (hmono : StrictMonoOn (fun r => ε * normalProjection θ (g r)) (Set.Ici a))
    (himage : (fun r => ε * normalProjection θ (g r)) '' Set.Ioi a =
      Set.Ioi (ε * normalProjection θ (g a))) (h : ℝ) :
    curveIntersectionCount (g '' Set.Ioi a) θ h =
      if ε * normalProjection θ (g a) < ε * h then 1 else 0 := by
  classical
  by_cases hh : ε * normalProjection θ (g a) < ε * h
  · rw [if_pos hh]
    obtain ⟨r, hr, her⟩ : ∃ r ∈ Set.Ioi a, ε * normalProjection θ (g r) = ε * h := by
      have hi : ε * h ∈ Set.Ioi (ε * normalProjection θ (g a)) := hh
      rw [← himage] at hi
      exact hi
    have hpr : normalProjection θ (g r) = h := mul_left_cancel₀ hε her
    have heq : {z : ℂ | z ∈ g '' Set.Ioi a ∧ normalProjection θ z = h} = {g r} := by
      ext z
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, hps⟩
        have hrs : s = r := hmono.injOn (xm.mpr (xx.mp hs).le)
          (xm.mpr (xx.mp hr).le) (by rw [hps, hpr])
        simp [hrs]
      · intro hz
        obtain rfl := x1.mp hz
        exact ⟨⟨r, hr, rfl⟩, hpr⟩
    unfold curveIntersectionCount
    rw [heq]
    simp
  · rw [if_neg hh]
    have heq : {z : ℂ | z ∈ g '' Set.Ioi a ∧ normalProjection θ z = h} = ∅ := by
      apply xc.mpr
      rintro z ⟨⟨r, hr, rfl⟩, hpr⟩
      apply hh
      have hi := hmono (show a ∈ Set.Ici a from xm.mpr le_rfl)
        (xm.mpr (xx.mp hr).le) hr
      simpa [hpr] using hi
    unfold curveIntersectionCount
    rw [heq]
    simp

theorem core_disjoint_open_end (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a : ℝ) (ha : 0 < a)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (u : ℂ) (hu : ‖u‖ = 1) :
    Disjoint (inverseLineTruncation p a)
      ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Ioi a) := by
  rw [zh]
  rintro z hz ⟨r, hr, rfl⟩
  have hbound : a ≤ ‖u * (r : ℂ)‖ := by
    simpa [norm_mul, hu, abs_of_pos (ha.trans hr)] using hr.le
  have hnorm := ((mem_inverseLineTruncation p a _).mp hz).2
  rw [hpower _ hbound] at hnorm
  have hpow : r ^ p.natDegree ≤ a ^ p.natDegree := by
    simpa [norm_pow, norm_mul, hu, abs_of_pos (ha.trans hr)] using hnorm
  exact (not_le_of_gt hr) (le_of_pow_le_pow_left₀ hn.ne' ha.le hpow)

theorem image_open_rays_disjoint (f : ℂ → ℂ) (a : ℝ) (ha : 0 < a)
    (hinj : z7 f {w | a ≤ ‖w‖}) (u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    Disjoint ((fun r : ℝ => f (u * (r : ℂ))) '' Set.Ioi a)
      ((fun r : ℝ => f (v * (r : ℂ))) '' Set.Ioi a) := by
  rw [zh]
  rintro z ⟨r, hr, hzr⟩ ⟨s, hs, hzs⟩
  have hd := image_ray_segments_disjoint f a (max r s) ha hinj u v hu hv huv
  exact zh.mp hd
    ⟨r, ⟨hr.le, le_max_left _ _⟩, hzr⟩ ⟨s, ⟨hs.le, le_max_right _ _⟩, hzs⟩

theorem inverse_real_intersection_decomposition (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a θ : ℝ) (ha : 0 < a)
    (hinj : z7 f {w | a ≤ ‖w‖})
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (ε : ℂ → ℝ)
    (hε : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ), ε u ≠ 0)
    (hmono : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
      StrictMonoOn (fun r : ℝ => ε u * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici a))
    (himage : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
      (fun r : ℝ => ε u * normalProjection θ (f (u * (r : ℂ)))) '' Set.Ioi a =
        Set.Ioi (ε u * normalProjection θ (f (u * (a : ℂ))))) (h : ℝ) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      curveIntersectionCount (inverseLineTruncation p a) θ h +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        if ε u * normalProjection θ (f (u * (a : ℂ))) < ε u * h then 1 else 0 := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  let E : ℂ → Set ℂ := fun u => (fun r : ℝ => f (u * (r : ℂ))) '' Set.Ioi a
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    z6 ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hcore : Disjoint (inverseLineTruncation p a) (⋃ u ∈ U, E u) := by
    rw [x2]
    intro u
    rw [x2]
    intro hu
    exact core_disjoint_open_end p hn f a ha hpower u (hunit u hu)
  have hpair : zu (U : Set ℂ) E := by
    intro u hu v hv huv
    exact image_open_rays_disjoint f a ha hinj u v (hunit u hu) (hunit v hv) huv
  rw [inverse_real_eq_core_and_open_ends p hn f a ha hinj hpower,
    curveIntersectionCount_union hcore,
    curveIntersectionCount_biUnion_finset U E hpair]
  congr 1
  apply za rfl
  intro u hu
  exact monotone_end_intersection_count (fun r => f (u * (r : ℂ))) a θ (ε u)
    (hε u hu) (hmono u hu) (himage u hu) h

end EHP
end
end

-- ===== EHP.HalflineIntegrals =====


section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

def halflineCount (ε c h : ℝ) : ℝ≥0∞ := if ε * c < ε * h then 1 else 0

theorem halflineCount_measurable (ε c : ℝ) : Measurable (halflineCount ε c) := by
  exact measurable_const.ite
    (measurableSet_lt measurable_const (measurable_const.mul measurable_id)) measurable_const

theorem lintegral_halflineCount (ε c H : ℝ) (hε : ε = 1 ∨ ε = -1) (hc : |c| ≤ H) :
    (∫⁻ h in Set.Icc (-H) H, halflineCount ε c h) = z4 (H - ε * c) := by
  have hc' := abs_le.mp hc
  rcases hε with rfl | rfl
  · have hf : halflineCount 1 c = (Set.Ioi c).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext h
      simp [halflineCount, xr]
    have hset : Set.Ioi c ∩ Set.Icc (-H) H = Set.Ioc c H := by
      ext h
      simp only [zs, xx, qz, Set.mem_Ioc]
      constructor
      · exact fun hh => ⟨hh.1, hh.2.2⟩
      · exact fun hh => ⟨hh.1, hc'.1.trans hh.1.le, hh.2⟩
    rw [hf, lintegral_indicator measurableSet_Ioi, setLIntegral_one,
      Measure.restrict_apply measurableSet_Ioi, hset, ji]
    simp
  · have hf : halflineCount (-1) c = (Set.Iio c).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext h
      simp [halflineCount, xr]
    have hset : Set.Iio c ∩ Set.Icc (-H) H = Set.Ico (-H) c := by
      ext h
      simp only [zs, Set.mem_Iio, qz, Set.mem_Ico]
      constructor
      · exact fun hh => ⟨hh.2.1, hh.1⟩
      · exact fun hh => ⟨hh.2, hh.1, hh.2.le.trans hc'.2⟩
    rw [hf, lintegral_indicator measurableSet_Iio, setLIntegral_one,
      Measure.restrict_apply measurableSet_Iio, hset, Real.volume_Ico]
    congr 1
    ring

theorem projection_count_support_bound (S : Set ℂ) (θ H : ℝ)
    (hS : ∀ z ∈ S, |normalProjection θ z| ≤ H) :
    jf (curveIntersectionCount S θ) ⊆ Set.Icc (-H) H := by
  intro h hh
  by_contra hn
  have heq : {z : ℂ | z ∈ S ∧ normalProjection θ z = h} = ∅ := by
    apply xc.mpr
    rintro z ⟨hz, he⟩
    exact hn (abs_le.mp (he ▸ hS z hz))
  apply hh
  simp [curveIntersectionCount, heq]

/-- A global intersection bound controls the core by the signed
positions of its outward monotone ends. -/
theorem projectionLength_le_signed_endpoints {ι : Type*} (I : Finset ι) (n : ℕ)
    (hcard : I.card = 2 * n) (S : Set ℂ) (hS : IsCompact S) (θ : ℝ)
    (hm : AEMeasurable (curveIntersectionCount S θ) volume)
    (ε c : ι → ℝ) (hε : ∀ i ∈ I, ε i = 1 ∨ ε i = -1)
    (hcount : ∀ h : ℝ, curveIntersectionCount S θ h +
      ∑ i ∈ I, halflineCount (ε i) (c i) h ≤ n) :
    projectionLength S θ ≤ ∑ i ∈ I, ε i * c i := by
  classical
  obtain ⟨B, hB, hBS⟩ := hS.isBounded.exists_pos_norm_le
  let H := B + ∑ i ∈ I, |c i|
  have hsum : 0 ≤ ∑ i ∈ I, |c i| := qa (fun _ _ => abs_nonneg _)
  have hH : 0 ≤ H := (hB.le.trans (by dsimp [H]; linarith))
  have hcs (i : ι) (hi : i ∈ I) : |c i| ≤ H := by
    have hh := j1 (fun j _ => abs_nonneg (c j)) hi
    dsimp [H]
    linarith
  have hproj : ∀ z ∈ S, |normalProjection θ z| ≤ H := by
    intro z hz
    exact (abs_normalProjection_le θ z).trans ((hBS z hz).trans (by dsimp [H]; linarith))
  have hle : (∫⁻ h in Set.Icc (-H) H, curveIntersectionCount S θ h +
      ∑ i ∈ I, halflineCount (ε i) (c i) h) ≤
      ∫⁻ _ in Set.Icc (-H) H, (n : ℝ≥0∞) :=
    lintegral_mono hcount
  rw [lintegral_add_left' hm.restrict,
    lintegral_finsetSum I (fun i _ => halflineCount_measurable (ε i) (c i)),
    setLIntegral_eq_of_support_subset (projection_count_support_bound S θ H hproj),
    setLIntegral_const, zj] at hle
  have heach (i : ι) (hi : i ∈ I) := lintegral_halflineCount (ε i) (c i) H (hε i hi) (hcs i hi)
  rw [za rfl heach] at hle
  have hright : (n : ℝ≥0∞) * z4 (H - -H) < ⊤ :=
    x5 (xv n) ze
  have hleft := hle.trans_lt hright
  have hr := j6 hright.ne hle
  rw [xj (x6.mp hleft).1.ne
    (x6.mp hleft).2.ne,
    xi (fun _ _ => qx),
    q7, qu, xb (by linarith)] at hr
  have hnonneg (i : ι) (hi : i ∈ I) : 0 ≤ H - ε i * c i := by
    rcases hε i hi with he | he <;> rw [he] <;> have hc := abs_le.mp (hcs i hi) <;> linarith
  have hsreal : (∑ i ∈ I, (z4 (H - ε i * c i)).toReal) =
      ∑ i ∈ I, (H - ε i * c i) :=
    za rfl (fun i hi => xb (hnonneg i hi))
  rw [hsreal] at hr
  rw [zz] at hr
  have hcst : (∑ _i ∈ I, H) = (2 * n : ℝ) * H := by simp [hcard]
  rw [hcst] at hr
  change (∫⁻ h : ℝ, curveIntersectionCount S θ h).toReal ≤ _
  nlinarith

end EHP
end
end

-- ===== EHP.MissingIntersections =====


section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem missing_intersections_on_window {ι : Type*} (I : Finset ι) (n : ℕ)
    (hcard : I.card = 2 * n) (S : Set ℂ) (θ H : ℝ) (hH : 0 ≤ H)
    (hm : AEMeasurable (curveIntersectionCount S θ) volume)
    (hproj : ∀ z ∈ S, |normalProjection θ z| ≤ H)
    (ε c : ι → ℝ) (hε : ∀ i ∈ I, ε i = 1 ∨ ε i = -1)
    (hc : ∀ i ∈ I, |c i| ≤ H)
    (hcount : ∀ h : ℝ, curveIntersectionCount S θ h +
      ∑ i ∈ I, halflineCount (ε i) (c i) h ≤ n) :
    (∫⁻ h in Set.Icc (-H) H, (n : ℝ≥0∞) -
      (curveIntersectionCount S θ h + ∑ i ∈ I, halflineCount (ε i) (c i) h)) =
      z4 ((∑ i ∈ I, ε i * c i) - projectionLength S θ) := by
  classical
  let N : ℝ → ℝ≥0∞ := fun h => curveIntersectionCount S θ h +
    ∑ i ∈ I, halflineCount (ε i) (c i) h
  let μ := volume.restrict (Set.Icc (-H) H)
  have hNm : AEMeasurable N μ := hm.restrict.add
    ((qw I (fun i _ => halflineCount_measurable (ε i) (c i))).aemeasurable)
  have htop : (∫⁻ _ : ℝ, (n : ℝ≥0∞) ∂μ) < ⊤ := by
    change (∫⁻ _ : ℝ in Set.Icc (-H) H, (n : ℝ≥0∞)) < ⊤
    rw [setLIntegral_const, zj]
    exact x5 (xv n) ze
  have hle : (∫⁻ h, N h ∂μ) ≤ ∫⁻ _ : ℝ, (n : ℝ≥0∞) ∂μ := lintegral_mono hcount
  have hNfinite := hle.trans_lt htop
  have heq : (∫⁻ h, N h ∂μ) =
      (∫⁻ h : ℝ, curveIntersectionCount S θ h) +
        ∑ i ∈ I, z4 (H - ε i * c i) := by
    dsimp only [N, μ]
    rw [lintegral_add_left' hm.restrict,
      lintegral_finsetSum I (fun i _ => halflineCount_measurable (ε i) (c i)),
      setLIntegral_eq_of_support_subset (projection_count_support_bound S θ H hproj)]
    congr 1
    exact za rfl (fun i hi => lintegral_halflineCount (ε i) (c i) H (hε i hi) (hc i hi))
  have hcoretop : (∫⁻ h : ℝ, curveIntersectionCount S θ h) < ⊤ := by
    rw [heq] at hNfinite
    exact (x6.mp hNfinite).1
  have hsumtop : (∑ i ∈ I, z4 (H - ε i * c i)) < ⊤ :=
    q8.mpr (fun _ _ => ze)
  have hnonneg (i : ι) (hi : i ∈ I) : 0 ≤ H - ε i * c i := by
    rcases hε i hi with he | he <;> rw [he] <;> have hh := abs_le.mp (hc i hi) <;> linarith
  have hrealN : (∫⁻ h, N h ∂μ).toReal = projectionLength S θ +
      (2 * n : ℝ) * H - ∑ i ∈ I, ε i * c i := by
    rw [heq, xj hcoretop.ne hsumtop.ne,
      xi (fun _ _ => qx)]
    have hsreal : (∑ i ∈ I, (z4 (H - ε i * c i)).toReal) =
        ∑ i ∈ I, (H - ε i * c i) :=
      za rfl (fun i hi => xb (hnonneg i hi))
    rw [hsreal, zz]
    have hcst : (∑ _i ∈ I, H) = (2 * n : ℝ) * H := by simp [hcard]
    rw [hcst]
    unfold projectionLength
    ring
  have hconst : (∫⁻ _ : ℝ, (n : ℝ≥0∞) ∂μ).toReal = (2 * n : ℝ) * H := by
    change (∫⁻ _ : ℝ in Set.Icc (-H) H, (n : ℝ≥0∞)).toReal = _
    rw [setLIntegral_const, zj, q7, qu,
      xb (by linarith)]
    ring
  change (∫⁻ h, (n : ℝ≥0∞) - N h ∂μ) = _
  have hfinite : (∫⁻ h, (n : ℝ≥0∞) - N h ∂μ) < ⊤ :=
    (lintegral_mono (fun _ => tsub_le_self)).trans_lt htop
  rw [← ENNReal.ofReal_toReal hfinite.ne]
  congr 1
  rw [lintegral_sub' hNm hNfinite.ne (z8 hcount),
    ENNReal.toReal_sub_of_le hle htop.ne, hrealN, hconst]
  unfold projectionLength
  ring

/-- Exhausting the offset axis removes the artificial window. The
missing-intersection integral is finite and equals the endpoint deficit. -/
theorem missing_intersections_integral {ι : Type*} (I : Finset ι) (n : ℕ)
    (hcard : I.card = 2 * n) (S : Set ℂ) (hS : IsCompact S) (θ : ℝ)
    (hm : AEMeasurable (curveIntersectionCount S θ) volume)
    (ε c : ι → ℝ) (hε : ∀ i ∈ I, ε i = 1 ∨ ε i = -1)
    (hcount : ∀ h : ℝ, curveIntersectionCount S θ h +
      ∑ i ∈ I, halflineCount (ε i) (c i) h ≤ n) :
    (∫⁻ h : ℝ, (n : ℝ≥0∞) -
      (curveIntersectionCount S θ h + ∑ i ∈ I, halflineCount (ε i) (c i) h)) =
      z4 ((∑ i ∈ I, ε i * c i) - projectionLength S θ) := by
  classical
  obtain ⟨B, hB, hBS⟩ := hS.isBounded.exists_pos_norm_le
  let K := B + ∑ i ∈ I, |c i|
  have hsum : 0 ≤ ∑ i ∈ I, |c i| := qa (fun _ _ => abs_nonneg _)
  have hKB : B ≤ K := by dsimp [K]; linarith
  have hK : 0 < K := hB.trans_le hKB
  have hcK (i : ι) (hi : i ∈ I) : |c i| ≤ K := by
    have hh := j1 (fun j _ => abs_nonneg (c j)) hi
    dsimp [K]
    linarith
  have hN : AEMeasurable (fun h : ℝ => (n : ℝ≥0∞) -
      (curveIntersectionCount S θ h + ∑ i ∈ I, halflineCount (ε i) (c i) h)) volume :=
    aemeasurable_const.sub (hm.add
      (qw I (fun i _ => halflineCount_measurable (ε i) (c i))).aemeasurable)
  apply (aecover_Icc (μ := volume) tendsto_neg_atTop_atBot tendsto_id).lintegral_eq_of_tendsto _ hN
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop K] with H hH
  exact (missing_intersections_on_window I n hcard S θ H (hK.le.trans hH) hm
    (fun z hz => (abs_normalProjection_le θ z).trans ((hBS z hz).trans (hKB.trans hH)))
    ε c hε (fun i hi => (hcK i hi).trans hH) hcount).symm

end EHP
end
end

-- ===== EHP.ProjectionDomination =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

theorem modelProjectionSlope_integrable (n : ℕ) :
    IntegrableOn (modelProjectionSlope n) (Set.Icc (0 : ℝ) Real.pi) := by
  apply integrable_finsetSum
  intro u hu
  have hc : Continuous (fun θ : ℝ => |normalProjection θ u|) := by
    unfold normalProjection
    fun_prop
  exact hc.continuousOn.integrableOn_Icc

theorem integral_renormalized_projection (p : ℂ[X]) (hn : 0 < p.natDegree) (R : ℝ) :
    (∫ θ in Set.Icc (0 : ℝ) Real.pi,
      (modelProjectionSlope p.natDegree θ * R - projectionLength (inverseLineTruncation p R) θ)) =
      2 * (2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal) := by
  have hm : MeasurableSet (inverseLineTruncation p R) := p.continuous.measurable
    ((isCompact_Icc.image z2).measurableSet)
  have hr : ∀ z ∈ inverseLineTruncation p R, (p.eval z).im = 0 :=
    fun z hz => ((mem_inverseLineTruncation p R z).mp hz).1
  have hf : μH[1] (inverseLineTruncation p R) < ⊤ :=
    inverse_line_segment_length_lt_top p hn _ _
  rw [integral_sub ((modelProjectionSlope_integrable p.natDegree).mul_const R)
    (polynomial_projectionLength_integrable p hn _ hm hr hf),
    integral_mul_const, integral_modelProjectionSlope p.natDegree hn,
    integral_polynomial_projectionLength p hn _ hm hr hf]
  ring

theorem interval_integral_bound_by_tail {e g : ℝ → ℝ} (a b : ℝ) (hab : a ≤ b)
    (he : IntegrableOn e (Set.Ici a)) (hg : IntegrableOn g (Set.Ici a))
    (hbound : ∀ r ∈ Set.Ici a, |e r| ≤ g r) :
    |∫ r in a..b, e r| ≤ ∫ r in Set.Ici a, g r := by
  have hsub : Set.Ioc a b ⊆ Set.Ici a := fun r hr => hr.1.le
  rw [intervalIntegral.integral_of_le hab]
  calc
    _ ≤ ∫ r in Set.Ioc a b, ‖e r‖ := by
      simpa only [zd] using norm_integral_le_integral_norm
        (μ := volume.restrict (Set.Ioc a b)) e
    _ ≤ ∫ r in Set.Ioc a b, g r :=
      integral_mono_ae (he.mono_set hsub).norm (hg.mono_set hsub)
        (ae_restrict_of_forall_mem measurableSet_Ioc (fun r hr => by
          simpa only [zd] using hbound r (hsub hr)))
    _ ≤ ∫ r in Set.Ici a, g r :=
      setIntegral_mono_set hg
        (ae_restrict_of_forall_mem measurableSet_Ici (fun r hr =>
          (abs_nonneg _).trans (hbound r hr))) (z8 hsub)

theorem renormalized_projection_uniform_bound (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (a b θ : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hinj : z7 f {w | a ≤ ‖w‖})
    (han : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hpower : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (hg : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) (Set.Ici a))
    (he : ∀ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
      IntegrableOn (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|) (Set.Ici a)) :
    |modelProjectionSlope p.natDegree θ * b - projectionLength (inverseLineTruncation p b) θ| ≤
      2 * p.natDegree * a + (μH[1] (inverseLineTruncation p a)).toReal +
      ∑ u ∈ nthRootsFinset (2 * p.natDegree) (1 : ℂ),
        ∫ r in Set.Ici a, ‖deriv f (u * (r : ℂ)) - 1‖ := by
  classical
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hterm (u : ℂ) (hu : u ∈ U) :
      |∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
        |normalProjection θ u|)| ≤ ∫ r in Set.Ici a, ‖deriv f (u * (r : ℂ)) - 1‖ := by
    apply interval_integral_bound_by_tail a b hab (he u hu) (hg u hu)
    intro r hr
    apply projected_speed_error_bound
    exact z6 ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hm : MeasurableSet (inverseLineTruncation p a) := p.continuous.measurable
    ((isCompact_Icc.image z2).measurableSet)
  have hr : ∀ z ∈ inverseLineTruncation p a, (p.eval z).im = 0 :=
    fun z hz => ((mem_inverseLineTruncation p a z).mp hz).1
  have hcore := polynomial_projectionLength_bound p hn _ hm hr
    (inverse_line_segment_length_lt_top p hn _ _) θ
  have hlead : |modelProjectionSlope p.natDegree θ * a| ≤ 2 * p.natDegree * a := by
    rw [abs_of_nonneg (mul_nonneg (modelProjectionSlope_nonneg _ _) ha.le)]
    exact mul_le_mul_of_nonneg_right (modelProjectionSlope_le _ hn θ) ha.le
  rw [inverse_line_projection_renormalized_identity p hn f a b θ ha hab hinj han hpower]
  calc
    _ ≤ |modelProjectionSlope p.natDegree θ * a| +
        |projectionLength (inverseLineTruncation p a) θ| +
        |∑ u ∈ U, ∫ r in a..b, (|normalProjection θ (u * deriv f (u * (r : ℂ)))| -
          |normalProjection θ u|)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 2 * p.natDegree * a + (μH[1] (inverseLineTruncation p a)).toReal +
        ∑ u ∈ U, ∫ r in Set.Ici a, ‖deriv f (u * (r : ℂ)) - 1‖ := by
      apply add_le_add
      · rw [abs_of_nonneg (projectionLength_nonneg _ _)]
        exact add_le_add hlead hcore
      · exact (Finset.abs_sum_le_sum_abs _ _).trans (jc hterm)

end EHP
end
end

-- ===== EHP.AngularDeficitLimit =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

theorem renormalized_projection_integrable (p : ℂ[X]) (hn : 0 < p.natDegree) (R : ℝ) :
    IntegrableOn (fun θ : ℝ => modelProjectionSlope p.natDegree θ * R -
      projectionLength (inverseLineTruncation p R) θ) (Set.Icc (0 : ℝ) Real.pi) := by
  apply ((modelProjectionSlope_integrable p.natDegree).mul_const R).sub
  apply polynomial_projectionLength_integrable p hn
  · exact p.continuous.measurable
      ((isCompact_Icc.image z2).measurableSet)
  · intro z hz
    exact ((mem_inverseLineTruncation p R z).mp hz).1
  · exact inverse_line_segment_length_lt_top p hn _ _

theorem exists_centered_projection_uniform_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ∀ θ : ℝ,
      |modelProjectionSlope p.natDegree θ * R - projectionLength (inverseLineTruncation p R) θ| ≤ C := by
  classical
  obtain ⟨f, R₀, hR₀, hinj, hall, hcover, hO, hO'⟩ :=
    exists_centered_exterior_cover p hp hn hcenter
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hevent : ∀ᶠ a : ℝ in atTop, ∀ u ∈ U,
      IntegrableOn (fun r : ℝ => ‖deriv f (u * (r : ℂ)) - 1‖) (Set.Ici a) ∧
      ∀ θ : ℝ, IntegrableOn
        (fun r : ℝ => |normalProjection θ (u * deriv f (u * (r : ℂ)))| -
          |normalProjection θ u|) (Set.Ici a) := by
    apply (eventually_all_finset U).mpr
    intro u hu
    have hunit : ‖u‖ = 1 :=
      z6 ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
    obtain ⟨R, hR, hlim⟩ := projected_ray_error_integrable f hO' u hunit
    filter_upwards [eventually_ge_atTop R] with a ha
    exact hlim a ha
  obtain ⟨a, ha⟩ := (hevent.and (eventually_ge_atTop R₀)).exists
  have hap : 0 < a := hR₀.trans_le ha.2
  have hinja : z7 f {w | a ≤ ‖w‖} :=
    hinj.mono (fun w hw => ha.2.trans hw)
  have hana : ∀ w, a ≤ ‖w‖ → AnalyticAt ℂ f w := fun w hw => (hall w (ha.2.trans hw)).1
  have hpowa : ∀ w, a ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
    fun w hw => (hall w (ha.2.trans hw)).2
  refine ⟨2 * p.natDegree * a + (μH[1] (inverseLineTruncation p a)).toReal +
    ∑ u ∈ U, ∫ r in Set.Ici a, ‖deriv f (u * (r : ℂ)) - 1‖, ?_⟩
  filter_upwards [eventually_ge_atTop a] with b hab
  intro θ
  exact renormalized_projection_uniform_bound p hn f a b θ hap hab hinja hana hpowa
    (fun u hu => (ha.1 u hu).1) (fun u hu => (ha.1 u hu).2 θ)

/-- Angular dominated convergence is proved with a genuine uniform
majorant. In particular the limit is integrable, rather than only a
pointwise or formal subtraction of two infinite integrals. -/
theorem centered_deficit_is_angular_limit (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ D : ℝ → ℝ, IntegrableOn D (Set.Icc (0 : ℝ) Real.pi) ∧
      (∀ θ : ℝ, Tendsto
        (fun R : ℝ => modelProjectionSlope p.natDegree θ * R -
          projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 (D θ))) ∧
      Tendsto (fun R : ℝ => 2 * p.natDegree * R -
        (μH[1] (inverseLineTruncation p R)).toReal) atTop
        (𝓝 ((∫ θ in Set.Icc (0 : ℝ) Real.pi, D θ) / 2)) := by
  obtain ⟨D, hD⟩ := exists_centered_projection_deficit_limits p hp hn hcenter
  obtain ⟨C, hC⟩ := exists_centered_projection_uniform_bound p hp hn hcenter
  let μ := volume.restrict (Set.Icc (0 : ℝ) Real.pi)
  let G : ℝ → ℝ → ℝ := fun R θ => modelProjectionSlope p.natDegree θ * R -
    projectionLength (inverseLineTruncation p R) θ
  have hG (R : ℝ) : AEStronglyMeasurable (G R) μ :=
    (renormalized_projection_integrable p hn R).aestronglyMeasurable
  have hDae : ∀ᵐ θ ∂μ, Tendsto (fun R : ℝ => G R θ) atTop (𝓝 (D θ)) :=
    z8 hD
  have hDm : AEStronglyMeasurable D μ := aestronglyMeasurable_of_tendsto_ae atTop hG hDae
  have hbound : ∀ᶠ R : ℝ in atTop, ∀ᵐ θ ∂μ, ‖G R θ‖ ≤ C := by
    filter_upwards [hC] with R hR
    exact z8 (fun θ => by simpa only [zd] using hR θ)
  have hCD (θ : ℝ) : ‖D θ‖ ≤ C := by
    apply le_of_tendsto (hD θ).norm
    filter_upwards [hC] with R hR
    simpa only [zd] using hR θ
  have hconst : Integrable (fun _ : ℝ => C) μ := integrable_const C
  have hDi : Integrable D μ := hconst.mono' hDm (z8 hCD)
  have hlim : Tendsto (fun R : ℝ => ∫ θ, G R θ ∂μ) atTop (𝓝 (∫ θ, D θ ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (z8 hG) hbound hconst hDae
  refine ⟨D, hDi, hD, ?_⟩
  have hl := hlim.div_const 2
  apply hl.congr'
  apply z8
  intro R
  change (∫ θ in Set.Icc (0 : ℝ) Real.pi,
    (modelProjectionSlope p.natDegree θ * R - projectionLength (inverseLineTruncation p R) θ)) / 2 = _
  rw [integral_renormalized_projection p hn R]
  ring

end EHP
end
end

-- ===== EHP.DeficitNonnegative =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal

namespace EHP

theorem centered_projection_deficit_spec_ae (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) (D : ℝ → ℝ)
    (hD : ∀ θ : ℝ, Tendsto (fun R : ℝ => modelProjectionSlope p.natDegree θ * R -
      projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 (D θ))) :
    ∀ᵐ θ : ℝ, 0 ≤ D θ ∧ z4 (D θ) =
      ∫⁻ h : ℝ, (p.natDegree : ℝ≥0∞) -
        curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h := by
  classical
  obtain ⟨f, R₀, hR₀, hinj, hall, hcover, hO, hO'⟩ :=
    exists_centered_exterior_cover p hp hn hcenter
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    z6 ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hcard : U.card = 2 * p.natDegree :=
    (zf (2 * p.natDegree) hn2.ne').card_nthRootsFinset
  filter_upwards [ae_polynomial_intersection_bound p hp hn,
    ae_root_directions_nondegenerate p.natDegree hn] with θ hcount hθ
  let ε : ℂ → ℝ := fun u => if 0 < normalProjection θ u then 1 else -1
  have heps (u : ℂ) : ε u = 1 ∨ ε u = -1 := by
    dsimp [ε]
    split_ifs <;> simp
  have hsign (u : ℂ) : ε u * normalProjection θ u = |normalProjection θ u| := by
    dsimp [ε]
    split_ifs with hpos
    · simp [abs_of_pos hpos]
    · simp [abs_of_nonpos (le_of_not_gt hpos)]
  have hepspos (u : ℂ) (hu : u ∈ U) : 0 < ε u * normalProjection θ u := by
    rw [hsign]
    exact abs_pos.mpr (hθ u hu)
  have hepsne (u : ℂ) (hu : u ∈ U) : ε u ≠ 0 := by
    intro hz
    have hh := hepspos u hu
    simp [hz] at hh
  have hevent : ∀ᶠ a : ℝ in atTop, ∀ u ∈ U,
      StrictMonoOn (fun r : ℝ => ε u * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici a) ∧
      (fun r : ℝ => ε u * normalProjection θ (f (u * (r : ℂ)))) '' Set.Ioi a =
        Set.Ioi (ε u * normalProjection θ (f (u * (a : ℂ)))) := by
    apply (eventually_all_finset U).mpr
    intro u hu
    obtain ⟨R, hR, hRbase, hh⟩ := projected_ray_eventually_halfline f R₀
      (fun w hw => (hall w hw).1) hO hO' u (hunit u hu) θ (ε u) (hepspos u hu)
    filter_upwards [eventually_ge_atTop R] with a ha
    exact hh a ha
  have hbound : ∀ᶠ b : ℝ in atTop,
      (projectionLength (inverseLineTruncation p b) θ ≤
        ∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) ∧
      (∫⁻ h : ℝ, (p.natDegree : ℝ≥0∞) -
        curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h) =
      z4 ((∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) -
        projectionLength (inverseLineTruncation p b) θ) := by
    filter_upwards [hevent, eventually_ge_atTop R₀] with b hb hbR
    have hbp : 0 < b := hR₀.trans_le hbR
    have hinjb : z7 f {w | b ≤ ‖w‖} := hinj.mono (fun w hw => hbR.trans hw)
    have hpowerb : ∀ w, b ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
      fun w hw => (hall w (hbR.trans hw)).2
    have hcompact : IsCompact (inverseLineTruncation p b) :=
      (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage
        (isCompact_Icc.image z2)
    have hmeas := polynomial_projection_count_aemeasurable p hn _ hcompact.measurableSet
      (fun z hz => ((mem_inverseLineTruncation p b z).mp hz).1) θ
    have heq (h : ℝ) : curveIntersectionCount (inverseLineTruncation p b) θ h +
        ∑ u ∈ U, halflineCount (ε u) (normalProjection θ (f (u * (b : ℂ)))) h =
        curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h :=
      (inverse_real_intersection_decomposition p hn f b θ hbp hinjb hpowerb ε
        hepsne (fun u hu => (hb u hu).1) (fun u hu => (hb u hu).2) h).symm
    have hcount' (h : ℝ) : curveIntersectionCount (inverseLineTruncation p b) θ h +
        ∑ u ∈ U, halflineCount (ε u) (normalProjection θ (f (u * (b : ℂ)))) h ≤ p.natDegree := by
      rw [heq]
      exact hcount h
    refine ⟨projectionLength_le_signed_endpoints U p.natDegree hcard _ hcompact θ hmeas
      ε (fun u => normalProjection θ (f (u * (b : ℂ)))) (fun u _ => heps u) hcount', ?_⟩
    have hh := missing_intersections_integral U p.natDegree hcard _ hcompact θ hmeas
      ε (fun u => normalProjection θ (f (u * (b : ℂ)))) (fun u _ => heps u) hcount'
    simpa only [heq] using hh
  have herror : Tendsto (fun b : ℝ => modelProjectionSlope p.natDegree θ * b -
      ∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) atTop (𝓝 0) := by
    have hterm (u : ℂ) (hu : u ∈ U) : Tendsto
        (fun b : ℝ => ε u * (b * normalProjection θ u - normalProjection θ (f (u * (b : ℂ)))))
        atTop (𝓝 0) := by
      have ht := (projected_ray_position_error_tendsto_zero f hO u (hunit u hu) θ).neg.const_mul (ε u)
      simpa only [neg_sub, neg_zero, mul_zero] using ht
    have ht := tendsto_finsetSum U hterm
    simp only [Finset.sum_const_zero] at ht
    apply ht.congr'
    apply z8
    intro b
    dsimp only [modelProjectionSlope]
    rw [Finset.sum_mul, ← zz]
    apply za rfl
    intro u hu
    rw [← hsign u]
    ring
  have hnonneg : 0 ≤ D θ := by
    apply le_of_tendsto_of_tendsto herror (hD θ)
    filter_upwards [hbound] with b hb
    exact sub_le_sub_left hb.1 _
  refine ⟨hnonneg, ?_⟩
  have hrealend : Tendsto (fun b : ℝ =>
      (∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) -
        projectionLength (inverseLineTruncation p b) θ) atTop (𝓝 (D θ)) := by
    have ht := (hD θ).sub herror
    rw [sub_zero] at ht
    apply ht.congr'
    exact z8 (fun _ => by ring)
  have hof := ql.continuousAt.tendsto.comp hrealend
  have hconst : Tendsto (fun b : ℝ => z4
      ((∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) -
        projectionLength (inverseLineTruncation p b) θ)) atTop
      (𝓝 (∫⁻ h : ℝ, (p.natDegree : ℝ≥0∞) -
        curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hbound] with b hb
    exact hb.2
  exact tendsto_nhds_unique hof hconst

theorem centered_projection_deficit_nonneg_ae (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) (D : ℝ → ℝ)
    (hD : ∀ θ : ℝ, Tendsto (fun R : ℝ => modelProjectionSlope p.natDegree θ * R -
      projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 (D θ))) :
    ∀ᵐ θ : ℝ, 0 ≤ D θ :=
  (centered_projection_deficit_spec_ae p hp hn hcenter D hD).mono (fun _ h => h.1)

/-- Nonnegativity of the actual target-truncated line deficit for every
centered monic polynomial, with no assumption that its coefficients or
critical values are real. -/
theorem exists_centered_nonnegative_line_deficit (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    ∃ d : ℝ, 0 ≤ d ∧ Tendsto
      (fun R : ℝ => 2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal)
      atTop (𝓝 d) := by
  obtain ⟨D, hDi, hD, hlim⟩ := centered_deficit_is_angular_limit p hp hn hcenter
  refine ⟨(∫ θ in Set.Icc (0 : ℝ) Real.pi, D θ) / 2, ?_, hlim⟩
  apply div_nonneg _ (by norm_num)
  apply integral_nonneg_of_ae
  exact ae_restrict_of_ae (centered_projection_deficit_nonneg_ae p hp hn hcenter D hD)

theorem exists_nonnegative_line_deficit (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    ∃ d : ℝ, 0 ≤ d ∧ Tendsto
      (fun R : ℝ => 2 * p.natDegree * R - (μH[1] (inverseLineTruncation p R)).toReal)
      atTop (𝓝 d) := by
  obtain ⟨hm, hdeg, hc, _⟩ := centeredPolynomial_spec p hp hn
  obtain ⟨d, hd, hlim⟩ := exists_centered_nonnegative_line_deficit (centeredPolynomial p) hm
    (by simpa [hdeg] using hn) hc
  refine ⟨d, hd, ?_⟩
  simpa only [centeredPolynomial, natDegree_comp_translate, inverse_line_length_comp_translate] using hlim

end EHP
end
end

-- ===== EHP.AffineDeficit =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

def affineLineTruncation (p : ℂ[X]) (w₀ u : ℂ) (R : ℝ) : Set ℂ :=
  p.eval ⁻¹' ((fun t : ℝ => w₀ + u * (t : ℂ)) ''
    Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree))

/-- The simultaneous source/target rotation used to normalize a line
preserves both monicity and the geometric length of each truncation. -/
theorem normalize_affine_line (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = p.natDegree ∧
      ∀ R : ℝ, μH[1] (inverseLineTruncation q R) = μH[1] (affineLineTruncation p w₀ u R) := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u hn
  have hvnorm : ‖v‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg v) hn.ne').mp (by rw [← norm_pow, hv, hu])
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hvnorm]; norm_num)
  let q : ℂ[X] := C u⁻¹ * ((p - C w₀).comp (C v * X))
  have hdeg : q.natDegree = p.natDegree := by
    simp [q, natDegree_C_mul (inv_ne_zero hu0), natDegree_comp,
      natDegree_C_mul_X v hv0, natDegree_sub_C]
  have hmon : q.Monic := by
    have hl : (p - C w₀).leadingCoeff = p.leadingCoeff :=
      leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hn))
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [leadingCoeff_comp (by rw [natDegree_C_mul_X v hv0]; decide),
      hl, hp.leadingCoeff, leadingCoeff_C_mul_X,
      natDegree_sub_C, one_mul, hv, inv_mul_cancel₀ hu0]
  refine ⟨q, hmon, hdeg, ?_⟩
  intro R
  have heq : inverseLineTruncation q R =
      (fun z : ℂ => v * z) ⁻¹' affineLineTruncation p w₀ u R := by
    ext z
    change q.eval z ∈ z5 '' Set.Icc (-(R ^ q.natDegree)) (R ^ q.natDegree) ↔ _
    rw [hdeg]
    change (∃ t ∈ Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree), (t : ℂ) = q.eval z) ↔
      ∃ t ∈ Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree), w₀ + u * (t : ℂ) = p.eval (v * z)
    have hqeval : q.eval z = u⁻¹ * (p.eval (v * z) - w₀) := by simp [q, eval_comp]
    constructor
    · rintro ⟨t, ht, he⟩
      refine ⟨t, ht, ?_⟩
      rw [he, hqeval, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
      ring
    · rintro ⟨t, ht, he⟩
      refine ⟨t, ht, ?_⟩
      rw [hqeval, ← he]
      simp [inv_mul_cancel₀ hu0, ← mul_assoc]
  have hi : Isometry (fun z : ℂ => v * z) := by
    apply isometry_iff_dist_eq.mpr
    intro z w
    simp only [dist_eq_norm, ← mul_sub, norm_mul, hvnorm, one_mul]
  have hs : x3 (fun z : ℂ => v * z) := mul_left_surjective₀ hv0
  rw [heq, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]

/-- The finite target-truncation limit exists for every affine line,
with no reality or centering assumption on the monic polynomial. -/
theorem exists_affine_line_deficit_limit (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ∃ D : ℝ, Tendsto
      (fun R : ℝ => 2 * p.natDegree * R -
        (μH[1] (affineLineTruncation p w₀ u R)).toReal) atTop (𝓝 D) := by
  obtain ⟨q, hq, hdeg, heq⟩ := normalize_affine_line p hp hn w₀ u hu
  obtain ⟨D, hD⟩ := exists_line_deficit_limit q hq (by simpa [hdeg] using hn)
  exact ⟨D, by simpa only [hdeg, heq] using hD⟩

end EHP
end
end

-- ===== EHP.AffineNonnegative =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

theorem exists_nonnegative_affine_line_deficit (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ∃ d : ℝ, 0 ≤ d ∧ Tendsto
      (fun R : ℝ => 2 * p.natDegree * R -
        (μH[1] (affineLineTruncation p w₀ u R)).toReal) atTop (𝓝 d) := by
  obtain ⟨q, hq, hdeg, heq⟩ := normalize_affine_line p hp hn w₀ u hu
  obtain ⟨d, hd, hlim⟩ := exists_nonnegative_line_deficit q hq (by simpa [hdeg] using hn)
  exact ⟨d, hd, by simpa only [hdeg, heq] using hlim⟩

end EHP
end
end

-- ===== EHP.DeficitCrofton =====


section

noncomputable section

open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace EHP

/-- The finite real limit of the actual target-truncated length deficit.
Existence is proved below for every monic polynomial of positive degree. -/
def lineDeficit (p : ℂ[X]) : ℝ :=
  limUnder atTop (fun R : ℝ => 2 * p.natDegree * R -
    (μH[1] (inverseLineTruncation p R)).toReal)

theorem tendsto_lineDeficit (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    Tendsto (fun R : ℝ => 2 * p.natDegree * R -
      (μH[1] (inverseLineTruncation p R)).toReal) atTop (𝓝 (lineDeficit p)) :=
  tendsto_nhds_limUnder (exists_line_deficit_limit p hp hn)

theorem lineDeficit_nonneg (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    0 ≤ lineDeficit p := by
  obtain ⟨d, hd, hlim⟩ := exists_nonnegative_line_deficit p hp hn
  rwa [tendsto_nhds_unique (tendsto_lineDeficit p hp hn) hlim]

/-- Crofton's deficit formula with the target cutoff used in the manuscript.
The finite limit, angular dominated convergence and missing-intersection
identity are all proved; this is not an assumption about renormalized lengths. -/
theorem centered_lineDeficit_crofton (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) :
    z4 (2 * lineDeficit p) =
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        (p.natDegree : ℝ≥0∞) -
          curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h := by
  obtain ⟨D, hDi, hD, hlim⟩ := centered_deficit_is_angular_limit p hp hn hcenter
  have hspec := centered_projection_deficit_spec_ae p hp hn hcenter D hD
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) Real.pi)] D :=
    ae_restrict_of_ae (hspec.mono (fun _ h => h.1))
  have hid : lineDeficit p = (∫ θ in Set.Icc (0 : ℝ) Real.pi, D θ) / 2 :=
    tendsto_nhds_unique (tendsto_lineDeficit p hp hn) hlim
  rw [hid, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [ofReal_integral_eq_lintegral_ofReal hDi hnonneg]
  apply lintegral_congr_ae
  exact ae_restrict_of_ae (hspec.mono (fun _ h => h.2))

theorem lineDeficit_comp_translate (p : ℂ[X]) (c : ℂ) :
    lineDeficit (p.comp (X + C c)) = lineDeficit p := by
  simp only [lineDeficit, natDegree_comp_translate, inverse_line_length_comp_translate]

end EHP
end
end

-- ===== EHP.ProjectiveArgument =====


section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

/-- An argument modulo pi, in the chart excluding the imaginary axis. -/
def projectiveArgument (z : ℂ) : ℝ := Real.arctan (z.im / z.re)

theorem projectiveArgument_mem (z : ℂ) :
    projectiveArgument z ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  Real.arctan_mem_Ioo _

theorem projectiveArgument_fiber (z : ℂ) (hz : z ≠ 0) (φ : ℝ)
    (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (z.re ≠ 0 ∧ projectiveArgument z = φ) ↔
      (z1 (-(φ : ℂ) * z0) * z).im = 0 := by
  have hc : jj φ ≠ 0 := (Real.cos_pos_of_mem_Ioo hφ).ne'
  have he : (z1 (-(φ : ℂ) * z0) * z).im =
      jj φ * z.im - zl φ * z.re := by
    simp [zg, Complex.exp_re, qj]
    ring
  rw [he]
  constructor
  · rintro ⟨hr, ha⟩
    have ht : z.im / z.re = Real.tan φ := by
      rw [← ha, projectiveArgument, Real.tan_arctan]
    rw [qs] at ht
    exact sub_eq_zero.mpr (by
      have := (div_eq_div_iff hr hc).mp ht
      nlinarith)
  · intro heq
    have hr : z.re ≠ 0 := by
      intro hr
      have hi : z.im = 0 := by
        have : jj φ * z.im = 0 := by simpa [hr] using heq
        exact (mul_eq_zero.mp this).resolve_left hc
      exact hz (zy hr hi)
    refine ⟨hr, Real.arctan_eq_of_tan_eq ?_ hφ⟩
    rw [qs, div_eq_div_iff hc hr]
    nlinarith

theorem projectiveArgument_hasStrictDerivAt {f : ℝ → ℂ} {d : ℂ} {x : ℝ}
    (hf : HasStrictDerivAt f d x) (hx : (f x).re ≠ 0) :
    HasStrictDerivAt (fun t => projectiveArgument (f t)) (d / f x).im x := by
  have hr : HasStrictDerivAt (fun t => (f t).re) d.re x := by
    simpa using! (Complex.reCLM.hasStrictFDerivAt.comp_hasStrictDerivAt x hf)
  have hi : HasStrictDerivAt (fun t => (f t).im) d.im x := by
    simpa using! (qn.hasStrictFDerivAt.comp_hasStrictDerivAt x hf)
  have h := (Real.hasStrictDerivAt_arctan ((f x).im / (f x).re)).comp x (hi.div hr hx)
  convert h using 1 <;> try rfl
  rw [Complex.div_im, j2]
  have hsq : (f x).re * (f x).re + (f x).im * (f x).im ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (f x).im]
  field_simp

/-- Distinct parameters where a complex curve meets a target line through zero. -/
def targetAngleCount (f : ℝ → ℂ) (φ : ℝ) : ℝ≥0∞ :=
  ({x : ℝ | (z1 (-(φ : ℂ) * z0) * f x).im = 0}.encard : ℝ≥0∞)

theorem targetAngleCount_eq_projective_fiber (f : ℝ → ℂ)
    (hnz : ∀ x, f x ≠ 0) (φ : ℝ)
    (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    targetAngleCount f φ =
      realFiberCount (fun x => projectiveArgument (f x)) {x | (f x).re ≠ 0} φ := by
  apply congrArg (fun S : Set ℝ => (S.encard : ℝ≥0∞))
  ext x
  exact (projectiveArgument_fiber (f x) (hnz x) φ hφ).symm

/-- The angular multiplicity formula in one chart. Its right-hand side
is the absolute logarithmic derivative, with no choice of a continuous
global argument and no restriction on its stationary points. -/
theorem targetAngleCount_integral_chart (f d : ℝ → ℂ)
    (hf : ∀ x, HasStrictDerivAt f (d x) x) (hd : Measurable d)
    (hnz : ∀ x, f x ≠ 0) :
    (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2), targetAngleCount f φ) =
      ∫⁻ x in {x | (f x).re ≠ 0}, z4 |(d x / f x).im| := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr
    (fun x => (hf x).hasDerivAt.continuousAt)
  have hS : MeasurableSet {x | (f x).re ≠ 0} :=
    (isClosed_eq (qy.comp hfc) continuous_const).measurableSet.compl
  have hdm : Measurable (fun x => (d x / f x).im) :=
    zr.measurable.comp (hd.div hfc.measurable)
  have hder (x : ℝ) (hx : x ∈ {x | (f x).re ≠ 0}) :
      HasStrictDerivAt (fun t => projectiveArgument (f t)) (d x / f x).im x :=
    projectiveArgument_hasStrictDerivAt (hf x) hx
  have hsupp : jf
      (realFiberCount (fun x => projectiveArgument (f x)) {x | (f x).re ≠ 0}) ⊆
        Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro φ hφ
    by_contra hout
    apply hφ
    have he : {x : ℝ | (f x).re ≠ 0 ∧ projectiveArgument (f x) = φ} = ∅ := by
      apply xc.mpr
      intro x hx
      exact hout (hx.2 ▸ projectiveArgument_mem (f x))
    simp only [realFiberCount, zc, he, jd, ENat.toENNReal_zero]
  calc
    _ = ∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
        realFiberCount (fun x => projectiveArgument (f x)) {x | (f x).re ≠ 0} φ := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      exact targetAngleCount_eq_projective_fiber f hnz
    _ = ∫⁻ φ, realFiberCount (fun x => projectiveArgument (f x))
        {x | (f x).re ≠ 0} φ := setLIntegral_eq_of_support_subset hsupp
    _ = _ := real_area_formula _ _ _ hS hdm hder

theorem targetAngleCount_integral (f d : ℝ → ℂ)
    (hf : ∀ x, HasStrictDerivAt f (d x) x) (hd : Measurable d)
    (hnz : ∀ x, f x ≠ 0) (hcut : volume {x | (f x).re = 0} = 0) :
    (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2), targetAngleCount f φ) =
      ∫⁻ x : ℝ, z4 |(d x / f x).im| := by
  have hae : ∀ᵐ x : ℝ, x ∈ {x | (f x).re ≠ 0} := by
    rw [ae_iff]
    simpa using hcut
  rw [targetAngleCount_integral_chart f d hf hd hnz,
    Measure.restrict_eq_self_of_ae_mem hae]

theorem targetAngleCount_aemeasurable_chart (f d : ℝ → ℂ)
    (hf : ∀ x, HasStrictDerivAt f (d x) x) (hd : Measurable d)
    (hnz : ∀ x, f x ≠ 0) :
    AEMeasurable (targetAngleCount f)
      (volume.restrict (Ioo (-(Real.pi / 2)) (Real.pi / 2))) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr
    (fun x => (hf x).hasDerivAt.continuousAt)
  have hS : MeasurableSet {x | (f x).re ≠ 0} :=
    (isClosed_eq (qy.comp hfc) continuous_const).measurableSet.compl
  have hm := realFiberCount_aemeasurable
    (fun x => projectiveArgument (f x)) (fun x => (d x / f x).im)
    {x | (f x).re ≠ 0} hS (zr.measurable.comp (hd.div hfc.measurable))
    (fun x hx => projectiveArgument_hasStrictDerivAt (hf x) hx)
  apply hm.restrict.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
  exact (targetAngleCount_eq_projective_fiber f hnz φ hφ).symm

end EHP
end
end

-- ===== EHP.SliceRolle =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

/-- Iterated Rolle's theorem counts distinct real roots, so it remains
valid in the presence of tangencies and repeated critical points. -/
theorem real_root_count_le_iterated_derivative (S : ℝ[X]) (k : ℕ) :
    S.roots.toFinset.card ≤ (derivative^[k] S).roots.toFinset.card + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := (derivative^[k] S).card_roots_toFinset_le_derivative
    rw [xf]
    omega

/-- Two distinct real zeros of a cubic force a nonnegative discriminant.
The statement also allows a vanishing cubic coefficient. -/
theorem cubic_discr_nonneg_of_two_roots (P : Cubic ℝ) (x y : ℝ) (hxy : x ≠ y)
    (hx : P.toPoly.eval x = 0) (hy : P.toPoly.eval y = 0) : 0 ≤ P.discr := by
  have hx' : P.a * x ^ 3 + P.b * x ^ 2 + P.c * x + P.d = 0 := by
    simpa only [Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hx
  have hy' : P.a * y ^ 3 + P.b * y ^ 2 + P.c * y + P.d = 0 := by
    simpa only [Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hy
  have hmul : (x - y) * (P.a * (x ^ 2 + x * y + y ^ 2) + P.b * (x + y) + P.c) = 0 := by
    nlinarith [hx', hy']
  have hc : P.c = -P.a * (x ^ 2 + x * y + y ^ 2) - P.b * (x + y) := by
    have hh := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hxy)
    linarith
  have hd : P.d = P.a * x * y * (x + y) + P.b * x * y := by
    rw [hc] at hx'
    nlinarith [hx']
  have hdis : P.discr = ((x - y) * (P.a * (2 * x + y) + P.b) *
      (P.a * (x + 2 * y) + P.b)) ^ 2 := by
    dsimp only [Cubic.discr]
    rw [hc, hd]
    ring
  rw [hdis]
  exact sq_nonneg _

theorem cubic_real_root_count_le_one_of_discr_neg (P : Cubic ℝ) (hd : P.discr < 0) :
    P.toPoly.roots.toFinset.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  have hh := cubic_discr_nonneg_of_two_roots P x y hxy
    (isRoot_of_mem_roots (xw.mp hx))
    (isRoot_of_mem_roots (xw.mp hy))
  linarith

theorem real_root_count_le_of_cubic_derivative (S : ℝ[X]) (k : ℕ) (P : Cubic ℝ)
    (hderiv : derivative^[k] S = P.toPoly) (hd : P.discr < 0) :
    S.roots.toFinset.card ≤ k + 1 := by
  have hR := real_root_count_le_iterated_derivative S k
  rw [hderiv] at hR
  have hC := cubic_real_root_count_le_one_of_discr_neg P hd
  omega

theorem polynomial_intersection_count_eq_root_card (p : ℂ[X]) (θ h : ℝ)
    (hs : realSlice p (z1 ((θ : ℂ) * z0)) h ≠ 0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h =
      ((realSlice p (z1 ((θ : ℂ) * z0)) h).roots.toFinset.card : ℝ≥0∞) := by
  rw [polynomial_intersection_count_eq, sliceIntersectionParameters_eq_roots _ _ _ hs]
  simp

/-- The cubic test forces two missing geometric intersections when
the number of differentiations is `natDegree p - 3`. -/
theorem intersection_count_le_of_cubic_derivative (p : ℂ[X]) (θ h : ℝ) (k : ℕ)
    (P : Cubic ℝ) (hs : realSlice p (z1 ((θ : ℂ) * z0)) h ≠ 0)
    (hderiv : derivative^[k] (realSlice p (z1 ((θ : ℂ) * z0)) h) = P.toPoly)
    (hd : P.discr < 0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (k + 1 : ℕ) := by
  rw [polynomial_intersection_count_eq_root_card p θ h hs]
  exact_mod_cast real_root_count_le_of_cubic_derivative _ k P hderiv hd

end EHP
end
end

-- ===== EHP.SliceCubic =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem imaginaryPart_derivative (p : ℂ[X]) :
    (imaginaryPart p).derivative = imaginaryPart p.derivative := by
  ext j
  simp [coeff_derivative, zg]

theorem imaginaryPart_iterated_derivative (p : ℂ[X]) (k : ℕ) :
    derivative^[k] (imaginaryPart p) = imaginaryPart (derivative^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [xf, ih, imaginaryPart_derivative]

theorem iterated_derivative_comp_linear (p : ℂ[X]) (u v : ℂ) (k : ℕ) :
    derivative^[k] (p.comp (C u * X + C v)) =
      C (u ^ k) * (derivative^[k] p).comp (C u * X + C v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [xf, ih, derivative_comp,
      derivative_add, derivative_mul, derivative_C, zero_mul, derivative_X, mul_one,
      zero_add, add_zero, pow_succ, C_mul]
    ring

theorem realSlice_iterated_derivative (p : ℂ[X]) (u : ℂ) (h : ℝ) (k : ℕ) :
    derivative^[k] (realSlice p u h) =
      imaginaryPart (C (u ^ k) * (derivative^[k] p).comp
        (C u * X + C (u * (h : ℂ) * z0))) := by
  rw [realSlice, imaginaryPart_iterated_derivative, iterated_derivative_comp_linear]

/-- The actual cubic left by differentiating a real slice `n-3` times.
No numerical surrogate for its coefficients is used. -/
def sliceCubic (p : ℂ[X]) (u : ℂ) (h : ℝ) : Cubic ℝ :=
  let S := derivative^[p.natDegree - 3] (realSlice p u h)
  ⟨S.coeff 3, S.coeff 2, S.coeff 1, S.coeff 0⟩

theorem sliceCubic_toPoly (p : ℂ[X]) (u : ℂ) (h : ℝ) (hn : 3 ≤ p.natDegree) :
    (sliceCubic p u h).toPoly = derivative^[p.natDegree - 3] (realSlice p u h) := by
  have hdeg : (derivative^[p.natDegree - 3] (realSlice p u h)).natDegree ≤ 3 := by
    have hi := natDegree_iterate_derivative (realSlice p u h) (p.natDegree - 3)
    have hs := realSlice_natDegree_le p u h
    omega
  ext j
  by_cases hj : j ≤ 3
  · interval_cases j <;> simp [sliceCubic]
  · rw [Cubic.coeff_eq_zero (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem sliceCubic_discr_neg_intersection_bound (p : ℂ[X]) (θ h : ℝ)
    (hn : 3 ≤ p.natDegree)
    (hs : realSlice p (z1 ((θ : ℂ) * z0)) h ≠ 0)
    (hd : (sliceCubic p (z1 ((θ : ℂ) * z0)) h).discr < 0) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (p.natDegree - 2 : ℕ) := by
  have hh := intersection_count_le_of_cubic_derivative p θ h (p.natDegree - 3)
    (sliceCubic p (z1 ((θ : ℂ) * z0)) h) hs
    (sliceCubic_toPoly p _ h hn).symm hd
  have heq : p.natDegree - 3 + 1 = p.natDegree - 2 := by omega
  simpa only [heq] using hh

/-- The manuscript's expanded discriminant identity is an exact real
polynomial identity, including degenerate coefficient configurations. -/
theorem cubic_slice_discriminant_identity (X₀ Y j₀ j₁ c h : ℝ)
    (hunit : X₀ ^ 2 + Y ^ 2 = 1) :
    (Cubic.mk Y (3 * h * X₀) (j₁ - 3 * h ^ 2 * Y)
      (c + h * j₀ - h ^ 3 * X₀)).discr =
    -27 * ((h * (Y * j₀ - X₀ * j₁) + Y * c) ^ 2 +
      (4 / 27 : ℝ) * Y * j₁ ^ 3 + h ^ 2 *
        (4 * h * X₀ * c - (4 / 3 : ℝ) * j₁ ^ 2 +
          4 * h ^ 2 * (X₀ * j₀ + Y * j₁ - h ^ 2))) := by
  dsimp only [Cubic.discr]
  linear_combination 108 * h ^ 6 * (X₀ ^ 2 + Y ^ 2 + 1) * hunit -
    108 * h ^ 4 * (X₀ * j₀ + Y * j₁) * hunit -
    108 * h ^ 3 * X₀ * c * hunit + 36 * h ^ 2 * j₁ ^ 2 * hunit

end EHP
end
end

-- ===== EHP.DeficitLowerBounds =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem ae_realSlice_ne_zero (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ, realSlice p (z1 ((θ : ℂ) * z0)) h ≠ 0 := by
  have hae : ∀ᵐ θ : ℝ, zl ((p.natDegree : ℝ) * θ) ≠ 0 := by
    rw [ae_iff]
    simpa using (countable_zero_slice_directions p.natDegree hn).measure_zero volume
  filter_upwards [hae] with θ hθ
  intro h
  apply realSlice_ne_zero p hp (zm _) h
  have he : (z1 ((θ : ℂ) * z0) ^ p.natDegree).im =
      zl ((p.natDegree : ℝ) * θ) := by
    rw [← q3]
    simpa [j9, mul_assoc] using
      xg ((p.natDegree : ℝ) * θ)
  rwa [he]

/-- Any measurable-region certificate for missing intersections gives a
lower bound for the actual limiting length deficit. The inequality is
stated for nonnegative functions so disjoint certified cells can be added. -/
theorem lineDeficit_ge_intersection_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) (B : ℝ → ℝ → ℝ≥0∞)
    (hB : ∀ᵐ θ : ℝ, ∀ h : ℝ, 2 * B θ h ≤ (p.natDegree : ℝ≥0∞) -
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, B θ h) ≤ z4 (lineDeficit p) := by
  have htwo : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hh : (2 : ℝ≥0∞) * (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, B θ h) ≤
      z4 (2 * lineDeficit p) := by
    rw [centered_lineDeficit_crofton p hp hn hcenter]
    rw [← lintegral_const_mul' _ _ htwo]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hB] with θ hθ
    rw [← lintegral_const_mul' _ _ htwo]
    exact lintegral_mono (hθ)
  rw [xk (by norm_num : (0 : ℝ) ≤ 2)] at hh
  norm_num only [ENNReal.ofReal_ofNat] at hh
  have hcancel := mul_le_mul_of_nonneg_left hh (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) htwo,
    one_mul] using hcancel

theorem two_le_missing_of_count_bound (n : ℕ) (hn : 2 ≤ n) (N : ℝ≥0∞)
    (hN : N ≤ (n - 2 : ℕ)) : (2 : ℝ≥0∞) ≤ (n : ℝ≥0∞) - N := by
  apply ENNReal.le_sub_of_add_le_left (ne_of_lt (hN.trans_lt (xv _)))
  calc
    N + 2 ≤ ((n - 2 : ℕ) : ℝ≥0∞) + 2 := add_le_add hN le_rfl
    _ = (n : ℝ≥0∞) := by exact_mod_cast Nat.sub_add_cancel hn

/-- The area of the negative-discriminant slices is a rigorous lower
bound, including all parameter collisions allowed by the polynomial. -/
theorem lineDeficit_ge_cubic_discriminant_area (p : ℂ[X]) (hp : p.Monic)
    (hn : 3 ≤ p.natDegree) (hcenter : IsCentered p) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      if (sliceCubic p (z1 ((θ : ℂ) * z0)) h).discr < 0
        then (1 : ℝ≥0∞) else 0) ≤ z4 (lineDeficit p) := by
  classical
  apply lineDeficit_ge_intersection_bound p hp (by omega) hcenter
  filter_upwards [ae_realSlice_ne_zero p hp (by omega)] with θ hθ
  intro h
  split_ifs with hd
  · simp only [mul_one]
    exact two_le_missing_of_count_bound p.natDegree (by omega) _
      (sliceCubic_discr_neg_intersection_bound p θ h hn (hθ h) hd)
  · simp

end EHP
end
end

-- ===== EHP.GeneralSlices =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem realSlice_top_coeff_general (p : ℂ[X]) {u : ℂ} (hu : u ≠ 0) (h : ℝ) :
    (realSlice p u h).coeff p.natDegree = (p.leadingCoeff * u ^ p.natDegree).im := by
  rw [realSlice, imaginaryPart_coeff]
  have hl := natDegree_linear (b := u * (h : ℂ) * z0) hu
  have hc := p.coeff_comp_degree_mul_degree (q := C u * X + C (u * (h : ℂ) * z0))
    (by rw [hl]; decide)
  rw [hl, mul_one, leadingCoeff_linear hu] at hc
  exact congrArg q5 hc

theorem countable_sine_zero_directions (n : ℕ) (hn : 0 < n) (α : ℝ) :
    {θ : ℝ | zl ((n : ℝ) * θ + α) = 0}.Countable := by
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (q1 (fun k : ℤ => ((k : ℝ) * Real.pi - α) / (n : ℝ))).mono
  intro θ hθ
  obtain ⟨k, hk⟩ := xz.mp hθ
  refine ⟨k, (div_eq_iff hnz).mpr ?_⟩
  linarith

theorem ae_realSlice_ne_zero_general (p : ℂ[X]) (hn : 0 < p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ, realSlice p (z1 ((θ : ℂ) * z0)) h ≠ 0 := by
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt hn
  have hlead : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hae : ∀ᵐ θ : ℝ, zl ((p.natDegree : ℝ) * θ + p.leadingCoeff.arg) ≠ 0 := by
    rw [ae_iff]
    simpa using (countable_sine_zero_directions p.natDegree hn p.leadingCoeff.arg).measure_zero volume
  filter_upwards [hae] with θ hθ
  have he : (p.leadingCoeff * z1 ((θ : ℂ) * z0) ^ p.natDegree).im =
      ‖p.leadingCoeff‖ * zl ((p.natDegree : ℝ) * θ + p.leadingCoeff.arg) := by
    conv_lhs => rw [← zx p.leadingCoeff]
    rw [mul_assoc, ← q3, ← x0]
    have hexp : (p.leadingCoeff.arg : ℂ) * z0 +
        (p.natDegree : ℂ) * ((θ : ℂ) * z0) =
        (((p.natDegree : ℝ) * θ + p.leadingCoeff.arg : ℝ) : ℂ) * z0 := by
      push_cast
      ring
    rw [hexp]
    rw [zg]
    simp only [xp, zero_mul, x7, add_zero,
      xg]
  intro h hz
  have H := realSlice_top_coeff_general p (zm ((θ : ℂ) * z0)) h
  rw [he, hz, coeff_zero] at H
  exact (mul_ne_zero (norm_ne_zero_iff.mpr hlead) hθ) H.symm

theorem ae_polynomial_intersection_bound_general (p : ℂ[X]) (hn : 0 < p.natDegree) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ,
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ p.natDegree := by
  filter_upwards [ae_realSlice_ne_zero_general p hn] with θ hθ
  intro h
  rw [polynomial_intersection_count_eq_root_card p θ h (hθ h)]
  exact_mod_cast sliceIntersection_count_le p (z1 ((θ : ℂ) * z0)) h

end EHP
end
end

-- ===== EHP.PolynomialAngleVariation =====


section

noncomputable section

open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

theorem polynomial_real_parameter_hasStrictDerivAt (P : ℂ[X]) (x : ℝ) :
    HasStrictDerivAt (fun t : ℝ => P.eval (t : ℂ)) (P.derivative.eval (x : ℂ)) x := by
  have h := ((P.hasStrictDerivAt (x : ℂ)).hasStrictFDerivAt.restrictScalars ℝ).comp
    x x8.hasStrictFDerivAt
  simpa using! h.hasStrictDerivAt

/-- The only chart cut consists of zeros of a nonzero real polynomial. -/
theorem polynomial_real_part_zero_null (P : ℂ[X])
    (hP : imaginaryPart (C z0 * P) ≠ 0) :
    volume {x : ℝ | (P.eval (x : ℂ)).re = 0} = 0 := by
  have he : {x : ℝ | (P.eval (x : ℂ)).re = 0} =
      {x : ℝ | (imaginaryPart (C z0 * P)).IsRoot x} := by
    ext x
    simp [ja, imaginaryPart_eval, zg]
  rw [he]
  exact (q9 hP).measure_zero volume

theorem polynomial_real_angle_integral (P : ℂ[X])
    (hnz : ∀ x : ℝ, P.eval (x : ℂ) ≠ 0)
    (hP : imaginaryPart (C z0 * P) ≠ 0) :
    (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
      targetAngleCount (fun x : ℝ => P.eval (x : ℂ)) φ) =
        ∫⁻ x : ℝ, z4 |(P.derivative.eval (x : ℂ) / P.eval (x : ℂ)).im| :=
  targetAngleCount_integral _ _ (polynomial_real_parameter_hasStrictDerivAt P)
    (P.derivative.continuous.comp z2).measurable hnz
    (polynomial_real_part_zero_null P hP)

/-- The polynomial obtained by restricting a complex polynomial to a source line. -/
def sourceLinePolynomial (P : ℂ[X]) (u : ℂ) (h : ℝ) : ℂ[X] :=
  P.comp (C u * X + C (u * (h : ℂ) * z0))

theorem sourceLinePolynomial_eval (P : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (sourceLinePolynomial P u h).eval (x : ℂ) =
      P.eval (u * ((x : ℂ) + (h : ℂ) * z0)) := by
  simp only [sourceLinePolynomial, eval_comp, eval_add, eval_mul, eval_C, eval_X]
  congr 1
  ring

theorem sourceLinePolynomial_derivative_eval (P : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (sourceLinePolynomial P u h).derivative.eval (x : ℂ) =
      u * P.derivative.eval (u * ((x : ℂ) + (h : ℂ) * z0)) := by
  simp only [sourceLinePolynomial, derivative_comp, derivative_add,
    derivative_C_mul_X, derivative_C, add_zero, eval_mul, eval_C, eval_comp,
    eval_add, eval_mul, eval_C, eval_X]
  congr 1
  congr 1
  ring

theorem sourceLinePolynomial_chart_ne_zero (P : ℂ[X]) (u : ℂ) (h : ℝ)
    (hu : u ≠ 0) (hreal : (P.leadingCoeff * u ^ P.natDegree).re ≠ 0) :
    imaginaryPart (C z0 * sourceLinePolynomial P u h) ≠ 0 := by
  have he : (sourceLinePolynomial P u h).coeff P.natDegree =
      P.leadingCoeff * u ^ P.natDegree := by
    have hl := natDegree_linear (b := u * (h : ℂ) * z0) hu
    have hh := P.coeff_comp_degree_mul_degree
      (q := C u * X + C (u * (h : ℂ) * z0)) (by rw [hl]; decide)
    simpa only [sourceLinePolynomial, hl, mul_one, leadingCoeff_linear hu] using hh
  intro hz
  have hh := congrArg (fun q : ℝ[X] => q.coeff P.natDegree) hz
  simp only [imaginaryPart_coeff, coeff_C_mul, he, coeff_zero, zg,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at hh
  exact hreal hh

theorem polynomial_sourceLine_angle_integral (P : ℂ[X]) (u : ℂ) (h : ℝ)
    (hu : u ≠ 0) (hreal : (P.leadingCoeff * u ^ P.natDegree).re ≠ 0)
    (hnz : ∀ x : ℝ, P.eval (u * ((x : ℂ) + (h : ℂ) * z0)) ≠ 0) :
    (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
      targetAngleCount (fun x : ℝ => P.eval (u * ((x : ℂ) + (h : ℂ) * z0))) φ) =
        ∫⁻ x : ℝ, z4
          |(u * P.derivative.eval (u * ((x : ℂ) + (h : ℂ) * z0)) /
            P.eval (u * ((x : ℂ) + (h : ℂ) * z0))).im| := by
  have hh := polynomial_real_angle_integral (sourceLinePolynomial P u h)
    (by simpa only [sourceLinePolynomial_eval] using hnz)
    (sourceLinePolynomial_chart_ne_zero P u h hu hreal)
  simpa only [sourceLinePolynomial_eval, sourceLinePolynomial_derivative_eval] using hh

theorem ae_source_lines_miss_roots (P : ℂ[X]) (hP : P ≠ 0) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ x : ℝ,
      P.eval (z1 ((θ : ℂ) * z0) *
        ((x : ℂ) + (h : ℂ) * z0)) ≠ 0 := by
  let Z : Set ℂ := {z | P.IsRoot z}
  have hZ : Z.Finite := q9 hP
  have hae : ∀ᵐ h : ℝ, h ∉ normalProjection θ '' Z := by
    rw [ae_iff]
    convert (hZ.image (normalProjection θ)).measure_zero volume using 1
    congr 1
    ext a
    simp
  filter_upwards [hae] with h hh
  intro x hx
  exact hh ⟨_, hx, normalProjection_rotated_line θ h x⟩

/-- The argument-variation identity holds for almost every source line,
without symmetry or simplicity assumptions on the polynomial. -/
theorem ae_polynomial_sourceLine_angle_integral (P : ℂ[X])
    (hn : 0 < P.natDegree) :
    ∀ᵐ θ : ℝ, ∀ᵐ h : ℝ,
      (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
        targetAngleCount (fun x : ℝ => P.eval (z1 ((θ : ℂ) * z0) *
          ((x : ℂ) + (h : ℂ) * z0))) φ) =
      ∫⁻ x : ℝ, z4
        |(z1 ((θ : ℂ) * z0) *
          P.derivative.eval (z1 ((θ : ℂ) * z0) *
            ((x : ℂ) + (h : ℂ) * z0)) /
          P.eval (z1 ((θ : ℂ) * z0) *
            ((x : ℂ) + (h : ℂ) * z0))).im| := by
  have hdeg : (C z0 * P).natDegree = P.natDegree :=
    natDegree_C_mul Complex.I_ne_zero
  filter_upwards [ae_realSlice_ne_zero_general (C z0 * P) (by simpa [hdeg] using hn)]
    with θ hθ
  filter_upwards [ae_source_lines_miss_roots P (ne_zero_of_natDegree_gt hn) θ] with h hh
  have hchart : imaginaryPart (C z0 *
      sourceLinePolynomial P (z1 ((θ : ℂ) * z0)) h) ≠ 0 := by
    have he : imaginaryPart (C z0 *
        sourceLinePolynomial P (z1 ((θ : ℂ) * z0)) h) =
        realSlice (C z0 * P) (z1 ((θ : ℂ) * z0)) h := by
      simp only [realSlice, sourceLinePolynomial, mul_comp, C_comp]
    rw [he]
    exact hθ h
  simpa only [sourceLinePolynomial_eval, sourceLinePolynomial_derivative_eval] using
    polynomial_real_angle_integral
      (sourceLinePolynomial P (z1 ((θ : ℂ) * z0)) h)
      (by simpa only [sourceLinePolynomial_eval] using hh) hchart

end EHP
end
end

-- ===== EHP.ZeroCountMeasurability =====


section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

theorem le_encard_iff_exists_fin_injective_port {α : Type*} (s : Set α) (n : ℕ) :
    (n : ℕ∞) ≤ s.encard ↔ ∃ f : Fin n → α, (∀ i, f i ∈ s) ∧ x4 f := by
  constructor
  · intro h
    obtain ⟨t, hts, hte⟩ := Set.exists_subset_encard_eq h
    let := (Set.finite_of_encard_eq_coe hte).fintype
    let e := Fintype.equivFinOfCardEq <| ENat.natCast_inj.mp <| (Set.coe_fintypeCard t).trans hte
    exact ⟨Subtype.val ∘ e.symm, fun i ↦ hts (e.symm i).2,
      (Equiv.injective_comp e.symm Subtype.val).mpr Subtype.val_injective⟩
  · rintro ⟨f, hf, hfi⟩
    simpa only [ENat.card_eq_coe_fintype_card, Fintype.card_fin,
      ENat.card_coe_set_eq] using ENat.card_le_card_of_injective
        (f := fun i : Fin n ↦ (⟨f i, hf i⟩ : s)) (fun _ _ hi ↦ hfi (Subtype.ext_iff.mp hi))


/-- A locally closed subset of a sigma-compact perfectly normal space
has Borel image under a continuous map to a Hausdorff space. -/
theorem measurable_image_closed_inter_open
    {X Y : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
    [SigmaCompactSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (f : X → Y) (hf : Continuous f) (C U : Set X)
    (hC : IsClosed C) (hU : IsOpen U) : MeasurableSet (f '' (C ∩ U)) := by
  obtain ⟨V, hV, he⟩ := hU.isClosed_compl.isGδ.eq_iInter_nat
  have hu : U = ⋃ n, (V n)ᶜ := by
    rw [← compl_iInter, ← he, compl_compl]
  have hcover : C ∩ U = ⋃ n : ℕ, ⋃ m : ℕ,
      C ∩ (V n)ᶜ ∩ compactCovering X m := by
    rw [hu]
    ext x
    simp only [zs, z3, Set.mem_compl_iff]
    constructor
    · rintro ⟨hx, n, hn⟩
      obtain ⟨m, hm⟩ := exists_mem_compactCovering x
      exact ⟨n, m, ⟨hx, hn⟩, hm⟩
    · rintro ⟨n, m, ⟨hx, hn⟩, _⟩
      exact ⟨hx, n, hn⟩
  rw [hcover, image_iUnion]
  apply MeasurableSet.iUnion
  intro n
  rw [image_iUnion]
  apply MeasurableSet.iUnion
  intro m
  exact (((isCompact_compactCovering X m).inter_left
    (hC.inter (hV n).isClosed_compl)).image hf).measurableSet

/-- Geometric zero counts of a continuous real family are measurable
jointly in all parameters. Collisions and identically zero fibers are included. -/
theorem measurable_zero_encard
    {A : Type*} [MetricSpace A] [SecondCountableTopology A]
    [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (F : A → ℝ → ℝ) (hF : Continuous (xu F)) :
    Measurable (fun a => ({x : ℝ | F a x = 0}.encard : ℕ∞)) := by
  have hge (k : ℕ) : MeasurableSet {a : A | (k : ℕ∞) ≤ {x : ℝ | F a x = 0}.encard} := by
    let C : Set (A × (Fin k → ℝ)) := {v | ∀ i, F v.1 (v.2 i) = 0}
    let U : Set (A × (Fin k → ℝ)) := {v | x4 v.2}
    have hC : IsClosed C := by
      have he : C = ⋂ i : Fin k, {v : A × (Fin k → ℝ) | F v.1 (v.2 i) = 0} := by
        ext v
        simp [C]
      rw [he]
      apply isClosed_iInter
      intro i
      apply isClosed_eq _ continuous_const
      exact hF.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
    have hU : IsOpen U := by
      have he : U = ⋂ i : Fin k, ⋂ j : Fin k,
          {v : A × (Fin k → ℝ) | v.2 i = v.2 j → i = j} := by
        ext v
        simp [U, x4]
      rw [he]
      apply isOpen_iInter_of_finite
      intro i
      apply isOpen_iInter_of_finite
      intro j
      by_cases hij : i = j
      · simp [hij]
      · have he : {v : A × (Fin k → ℝ) | v.2 i = v.2 j → i = j} =
            {v : A × (Fin k → ℝ) | v.2 i = v.2 j}ᶜ := by
          ext v
          simp [hij]
        rw [he]
        exact (isClosed_eq
          (show Continuous (fun v : A × (Fin k → ℝ) => v.2 i) by fun_prop)
          (show Continuous (fun v : A × (Fin k → ℝ) => v.2 j) by fun_prop)).isOpen_compl
    have he : {a : A | (k : ℕ∞) ≤ {x : ℝ | F a x = 0}.encard} =
        Prod.fst '' (C ∩ U) := by
      ext a
      simp only [zc, le_encard_iff_exists_fin_injective_port,
        Set.mem_image, zs, C, U]
      constructor
      · rintro ⟨v, hv, hi⟩
        exact ⟨(a, v), ⟨hv, hi⟩, rfl⟩
      · rintro ⟨⟨a', v⟩, ⟨hv, hi⟩, ha⟩
        cases ha
        exact ⟨v, hv, hi⟩
    rw [he]
    exact measurable_image_closed_inter_open Prod.fst continuous_fst C U hC hU
  apply ENat.measurable_iff.mpr
  intro k
  have he : (fun a => {x : ℝ | F a x = 0}.encard) ⁻¹' {(k : ℕ∞)} =
      {a | (k : ℕ∞) ≤ {x : ℝ | F a x = 0}.encard} \
      {a | ((k + 1 : ℕ) : ℕ∞) ≤ {x : ℝ | F a x = 0}.encard} := by
    ext a
    simp only [zo, x1, q4, zc]
    cases h : {x : ℝ | F a x = 0}.encard with
    | top => simp
    | coe m => simp only [ENat.natCast_inj, Nat.cast_le]; omega
  rw [he]
  exact (hge k).diff (hge (k + 1))

theorem measurable_zero_count
    {A : Type*} [MetricSpace A] [SecondCountableTopology A]
    [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (F : A → ℝ → ℝ) (hF : Continuous (xu F)) :
    Measurable (fun a => ({x : ℝ | F a x = 0}.encard : ℝ≥0∞)) :=
  Measurable.of_discrete.comp (measurable_zero_encard F hF)

end EHP
end
end

-- ===== EHP.DeficitTranslation =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem normalProjection_add (θ : ℝ) (z w : ℂ) :
    normalProjection θ (z + w) = normalProjection θ z + normalProjection θ w := by
  simp [normalProjection, mul_add]

theorem curveIntersectionCount_preimage_translate (S : Set ℂ) (c : ℂ) (θ h : ℝ) :
    curveIntersectionCount ((fun z : ℂ => z + c) ⁻¹' S) θ h =
      curveIntersectionCount S θ (h + normalProjection θ c) := by
  have heq : {z : ℂ | z ∈ S ∧ normalProjection θ z = h + normalProjection θ c} =
      (fun z : ℂ => z + c) ''
        {z : ℂ | z + c ∈ S ∧ normalProjection θ z = h} := by
    ext z
    constructor
    · rintro ⟨hz, hh⟩
      refine ⟨z - c, ⟨by simpa using hz, ?_⟩, by simp⟩
      rw [normalProjection_sub, hh]
      ring
    · rintro ⟨w, ⟨hw, hh⟩, rfl⟩
      exact ⟨hw, by rw [normalProjection_add, hh]⟩
  unfold curveIntersectionCount
  change (({z : ℂ | z + c ∈ S ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, (add_left_injective c).encard_image]

theorem missing_intersections_comp_translate (p : ℂ[X]) (c : ℂ) (θ : ℝ) :
    (∫⁻ h : ℝ, ((p.comp (X + C c)).natDegree : ℝ≥0∞) -
      curveIntersectionCount {z : ℂ | ((p.comp (X + C c)).eval z).im = 0} θ h) =
    ∫⁻ h : ℝ, (p.natDegree : ℝ≥0∞) -
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h := by
  have hset : {z : ℂ | ((p.comp (X + C c)).eval z).im = 0} =
      (fun z : ℂ => z + c) ⁻¹' {z : ℂ | (p.eval z).im = 0} := by
    ext z
    simp
  simp only [natDegree_comp_translate, hset, curveIntersectionCount_preimage_translate]
  exact lintegral_add_right_eq_self (μ := volume)
    (fun h : ℝ => (p.natDegree : ℝ≥0∞) -
      curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h) (normalProjection θ c)

theorem lineDeficit_crofton (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    z4 (2 * lineDeficit p) =
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        (p.natDegree : ℝ≥0∞) -
          curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h := by
  obtain ⟨hm, hdeg, hc, _⟩ := centeredPolynomial_spec p hp hn
  have hh := centered_lineDeficit_crofton (centeredPolynomial p) hm (by simpa [hdeg] using hn) hc
  simpa only [centeredPolynomial, lineDeficit_comp_translate, missing_intersections_comp_translate] using hh

end EHP
end
end

-- ===== EHP.AngularInvariance =====


section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

theorem periodic_setLIntegral (f : ℝ → ℝ≥0∞) (T : ℝ) (hT : 0 < T)
    (hf : xn f T) (a b : ℝ) :
    (∫⁻ x in Set.Icc a (a + T), f x) = ∫⁻ x in Set.Icc b (b + T), f x := by
  have : VAddInvariantMeasure (AddSubgroup.zmultiples T) ℝ volume :=
    ⟨fun c s _ => measure_preimage_add _ _ _⟩
  have H := IsAddFundamentalDomain.setLIntegral_eq
    (isAddFundamentalDomain_Ioc hT a) (isAddFundamentalDomain_Ioc hT b)
    f hf.map_vadd_zmultiples
  simpa only [Measure.restrict_congr_set Ioc_ae_eq_Icc] using H

theorem periodic_lintegral_comp_add (f : ℝ → ℝ≥0∞) (T : ℝ) (hT : 0 < T)
    (hf : xn f T) (a : ℝ) :
    (∫⁻ x in Set.Icc (0 : ℝ) T, f (x + a)) = ∫⁻ x in Set.Icc (0 : ℝ) T, f x := by
  have hm (x : ℝ) : x + a ∈ Set.Icc a (a + T) ↔ x ∈ Set.Icc (0 : ℝ) T := by
    simp only [qz]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  calc
    (∫⁻ x in Set.Icc (0 : ℝ) T, f (x + a)) =
        ∫⁻ x : ℝ, (Set.Icc a (a + T)).indicator f (x + a) := by
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro x
      simp only [Set.indicator_apply, hm]
    _ = ∫⁻ x : ℝ, (Set.Icc a (a + T)).indicator f x :=
      lintegral_add_right_eq_self (μ := volume) _ a
    _ = ∫⁻ x in Set.Icc a (a + T), f x := lintegral_indicator measurableSet_Icc _
    _ = ∫⁻ x in Set.Icc (0 : ℝ) T, f x := by
      simpa only [zero_add] using periodic_setLIntegral f T hT hf a 0

theorem normalProjection_add_pi (θ : ℝ) (z : ℂ) :
    normalProjection (θ + Real.pi) z = -normalProjection θ z := by
  unfold normalProjection
  have he : -((θ + Real.pi : ℝ) : ℂ) * z0 =
      -(θ : ℂ) * z0 + -((Real.pi : ℂ) * z0) := by push_cast; ring
  rw [he, x0, qg, j3]
  simp

theorem curveIntersectionCount_add_pi (S : Set ℂ) (θ h : ℝ) :
    curveIntersectionCount S (θ + Real.pi) h = curveIntersectionCount S θ (-h) := by
  unfold curveIntersectionCount
  congr 2
  ext z
  simp only [zc, normalProjection_add_pi, neg_eq_iff_eq_neg]

theorem missing_intersections_periodic (S : Set ℂ) (n : ℕ) :
    xn (fun θ : ℝ => ∫⁻ h : ℝ,
      (n : ℝ≥0∞) - curveIntersectionCount S θ h) Real.pi := by
  intro θ
  simp only [curveIntersectionCount_add_pi]
  exact lintegral_neg_eq_self (μ := volume)
    (fun h : ℝ => (n : ℝ≥0∞) - curveIntersectionCount S θ h)

theorem normalProjection_rotation (θ α : ℝ) (z : ℂ) :
    normalProjection (θ + α) (z1 ((α : ℂ) * z0) * z) =
      normalProjection θ z := by
  unfold normalProjection
  rw [← mul_assoc, ← x0]
  have he : -((θ + α : ℝ) : ℂ) * z0 + (α : ℂ) * z0 =
      -(θ : ℂ) * z0 := by push_cast; ring
  rw [he]

theorem curveIntersectionCount_preimage_rotation (S : Set ℂ) (α θ h : ℝ) :
    curveIntersectionCount ((fun z : ℂ => z1 ((α : ℂ) * z0) * z) ⁻¹' S) θ h =
      curveIntersectionCount S (θ + α) h := by
  let v := z1 ((α : ℂ) * z0)
  have hv : v ≠ 0 := zm _
  have heq : {z : ℂ | z ∈ S ∧ normalProjection (θ + α) z = h} =
      (fun z : ℂ => v * z) '' {z : ℂ | v * z ∈ S ∧ normalProjection θ z = h} := by
    ext z
    constructor
    · rintro ⟨hz, hh⟩
      refine ⟨v⁻¹ * z, ⟨by simpa [← mul_assoc, hv] using hz, ?_⟩,
        by simp [hv]⟩
      have he : normalProjection (θ + α) (v * (v⁻¹ * z)) =
          normalProjection θ (v⁻¹ * z) := normalProjection_rotation θ α (v⁻¹ * z)
      simpa only [← mul_assoc, mul_inv_cancel₀ hv, one_mul, hh] using he.symm
    · rintro ⟨w, ⟨hw, hh⟩, rfl⟩
      exact ⟨hw, by rw [normalProjection_rotation, hh]⟩
  unfold curveIntersectionCount
  change (({z : ℂ | v * z ∈ S ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, (mul_right_injective₀ hv).encard_image]

/-- The average number of missing intersections is invariant under source
rotation. No integrability hypothesis is needed for this nonnegative identity. -/
theorem missing_intersections_rotation (S : Set ℂ) (n : ℕ) (α : ℝ) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, (n : ℝ≥0∞) -
      curveIntersectionCount ((fun z : ℂ => z1 ((α : ℂ) * z0) * z) ⁻¹' S) θ h) =
    ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      (n : ℝ≥0∞) - curveIntersectionCount S θ h := by
  simp only [curveIntersectionCount_preimage_rotation]
  exact periodic_lintegral_comp_add _ Real.pi zn (missing_intersections_periodic S n) α

end EHP
end
end

-- ===== EHP.AffineCrofton =====


section

noncomputable section

open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace EHP

def affineRealInverse (p : ℂ[X]) (w₀ u : ℂ) : Set ℂ :=
  p.eval ⁻¹' (Set.range (fun t : ℝ => w₀ + u * (t : ℂ)))

def affineLineDeficit (p : ℂ[X]) (w₀ u : ℂ) : ℝ :=
  limUnder atTop (fun R : ℝ => 2 * p.natDegree * R -
    (μH[1] (affineLineTruncation p w₀ u R)).toReal)

theorem tendsto_affineLineDeficit (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    Tendsto (fun R : ℝ => 2 * p.natDegree * R -
      (μH[1] (affineLineTruncation p w₀ u R)).toReal) atTop
        (𝓝 (affineLineDeficit p w₀ u)) :=
  tendsto_nhds_limUnder (exists_affine_line_deficit_limit p hp hn w₀ u hu)

theorem affineLineDeficit_nonneg (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) : 0 ≤ affineLineDeficit p w₀ u := by
  obtain ⟨D, hD, hlim⟩ := exists_nonnegative_affine_line_deficit p hp hn w₀ u hu
  rwa [tendsto_nhds_unique (tendsto_affineLineDeficit p hp hn w₀ u hu) hlim]

theorem affine_real_membership (w w₀ u : ℂ) (hu : u ≠ 0) :
    w ∈ Set.range (fun t : ℝ => w₀ + u * (t : ℂ)) ↔ (u⁻¹ * (w - w₀)).im = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp [hu]
  · intro h
    let a := u⁻¹ * (w - w₀)
    have ha : (a.re : ℂ) = a := by
      apply zy
      · rfl
      · simp [a, h]
    refine ⟨a.re, ?_⟩
    change w₀ + u * (a.re : ℂ) = w
    rw [ha]
    dsimp [a]
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
    ring

theorem affine_line_normalization_data (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ∃ (q : ℂ[X]) (α : ℝ), q.Monic ∧ q.natDegree = p.natDegree ∧
      {z : ℂ | (q.eval z).im = 0} =
        (fun z : ℂ => z1 ((α : ℂ) * z0) * z) ⁻¹' affineRealInverse p w₀ u ∧
      lineDeficit q = affineLineDeficit p w₀ u := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u hn
  have hvnorm : ‖v‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg v) hn.ne').mp (by rw [← norm_pow, hv, hu])
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hvnorm]; norm_num)
  have hvexp : z1 ((v.arg : ℂ) * z0) = v := by
    simpa only [hvnorm, Complex.ofReal_one, one_mul] using zx v
  let q : ℂ[X] := C u⁻¹ * ((p - C w₀).comp (C v * X))
  have hdeg : q.natDegree = p.natDegree := by
    simp [q, natDegree_C_mul (inv_ne_zero hu0), natDegree_comp,
      natDegree_C_mul_X v hv0, natDegree_sub_C]
  have hmon : q.Monic := by
    have hl : (p - C w₀).leadingCoeff = p.leadingCoeff :=
      leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hn))
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [leadingCoeff_comp (by rw [natDegree_C_mul_X v hv0]; decide),
      hl, hp.leadingCoeff, leadingCoeff_C_mul_X,
      natDegree_sub_C, one_mul, hv, inv_mul_cancel₀ hu0]
  have hqeval (z : ℂ) : q.eval z = u⁻¹ * (p.eval (v * z) - w₀) := by simp [q, eval_comp]
  refine ⟨q, v.arg, hmon, hdeg, ?_, ?_⟩
  · ext z
    simp only [zc, zo, affineRealInverse, hvexp,
      affine_real_membership _ _ _ hu0, hqeval]
  · have heq (R : ℝ) : inverseLineTruncation q R =
        (fun z : ℂ => v * z) ⁻¹' affineLineTruncation p w₀ u R := by
      ext z
      change q.eval z ∈ z5 '' Set.Icc (-(R ^ q.natDegree)) (R ^ q.natDegree) ↔ _
      rw [hdeg]
      change (∃ t ∈ Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree), (t : ℂ) = q.eval z) ↔
        ∃ t ∈ Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree), w₀ + u * (t : ℂ) = p.eval (v * z)
      constructor
      · rintro ⟨t, ht, he⟩
        refine ⟨t, ht, ?_⟩
        rw [he, hqeval, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
        ring
      · rintro ⟨t, ht, he⟩
        refine ⟨t, ht, ?_⟩
        rw [hqeval, ← he]
        simp [inv_mul_cancel₀ hu0, ← mul_assoc]
    have hi : Isometry (fun z : ℂ => v * z) := by
      apply isometry_iff_dist_eq.mpr
      intro z w
      simp only [dist_eq_norm, ← mul_sub, norm_mul, hvnorm, one_mul]
    have hs : x3 (fun z : ℂ => v * z) := mul_left_surjective₀ hv0
    have hlen (R : ℝ) : μH[1] (inverseLineTruncation q R) =
        μH[1] (affineLineTruncation p w₀ u R) := by
      rw [heq, hi.hausdorffMeasure_preimage (Or.inr hs)]
      simp [hs.range_eq]
    simp only [lineDeficit, affineLineDeficit, hdeg, hlen]

/-- Crofton's deficit identity for every affine target line, using the
actual target-truncated Hausdorff length and unoriented source lines. -/
theorem affineLineDeficit_crofton (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    z4 (2 * affineLineDeficit p w₀ u) =
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        (p.natDegree : ℝ≥0∞) - curveIntersectionCount (affineRealInverse p w₀ u) θ h := by
  obtain ⟨q, α, hq, hdeg, hset, hD⟩ := affine_line_normalization_data p hp hn w₀ u hu
  have H := lineDeficit_crofton q hq (by simpa [hdeg] using hn)
  simpa only [hD, hdeg, hset, missing_intersections_rotation] using H

end EHP
end
end

-- ===== EHP.PolynomialAngularCount =====


section

noncomputable section

open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

def polynomialAngularCount (P : ℂ[X]) (φ θ h : ℝ) : ℝ≥0∞ :=
  targetAngleCount (fun x : ℝ => P.eval (z1 ((θ : ℂ) * z0) *
    ((x : ℂ) + (h : ℂ) * z0))) φ

theorem measurable_polynomialAngularCount (P : ℂ[X]) :
    Measurable (fun v : ℝ × (ℝ × ℝ) => polynomialAngularCount P v.1 v.2.1 v.2.2) := by
  apply measurable_zero_count
  dsimp [xu]
  fun_prop

theorem polynomialAngularCount_eq_intersections (P : ℂ[X]) (φ θ h : ℝ) :
    polynomialAngularCount P φ θ h =
      curveIntersectionCount (affineRealInverse P 0
        (z1 ((φ : ℂ) * z0))) θ h := by
  have he : affineRealInverse P 0 (z1 ((φ : ℂ) * z0)) =
      {z : ℂ | ((C (z1 (-(φ : ℂ) * z0)) * P).eval z).im = 0} := by
    ext z
    simp only [affineRealInverse, zo, zc,
      affine_real_membership _ _ _ (zm _), sub_zero,
      eval_mul, eval_C]
    rw [← qg]
    congr 3
    ring
  rw [he, polynomial_intersection_count_eq]
  unfold polynomialAngularCount targetAngleCount sliceIntersectionParameters
  simp only [eval_mul, eval_C]

theorem polynomialAngularCount_ae_le (P : ℂ[X]) (hn : 0 < P.natDegree) (φ : ℝ) :
    ∀ᵐ θ : ℝ, ∀ h : ℝ, polynomialAngularCount P φ θ h ≤ P.natDegree := by
  let Q : ℂ[X] := C (z1 (-(φ : ℂ) * z0)) * P
  have hdeg : Q.natDegree = P.natDegree := natDegree_C_mul (zm _)
  filter_upwards [ae_polynomial_intersection_bound_general Q (by simpa [hdeg] using hn)]
    with θ hθ
  intro h
  have he : polynomialAngularCount P φ θ h =
      curveIntersectionCount {z : ℂ | (Q.eval z).im = 0} θ h := by
    rw [polynomial_intersection_count_eq]
    unfold polynomialAngularCount targetAngleCount sliceIntersectionParameters Q
    simp only [eval_mul, eval_C]
  rw [he, ← hdeg]
  exact hθ h


end EHP
end
end



namespace EHP
open Polynomial
theorem real_root_count_add_two_le_of_not_splits (q : ℝ[X]) (hs : ¬q.Splits) :
    q.roots.toFinset.card + 2 ≤ q.natDegree := by
  classical
  obtain ⟨g, he, hd, _⟩ := q.exists_prod_multiset_X_sub_C_mul
  have hg : 2 ≤ g.natDegree := by
    by_contra! hh
    apply hs
    rw [← he]
    apply Splits.mul _ (Splits.of_natDegree_le_one (by omega))
    apply Splits.multisetProd
    intro f hf
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hf
    exact Splits.X_sub_C _
  have := qk q.roots
  omega

end EHP





noncomputable section

open Polynomial MeasureTheory Set

namespace EHP

/-- The derivative of a real slice divided by the degree of the original polynomial. -/
def normalizedSliceDerivative (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  C (p.natDegree : ℝ)⁻¹ * (realSlice p u h).derivative

/-- Failure to split on a derivative slice costs at least two intersections
of the original inverse image. Repeated roots are counted as single points. -/
theorem intersection_count_le_of_nonsplit_slice_derivative (p : ℂ[X]) (hn : 2 ≤ p.natDegree)
    (θ h : ℝ) (hs : realSlice p (z1 ((θ:ℂ)*z0)) h ≠ 0)
    (hbad : ¬ (normalizedSliceDerivative p (z1 ((θ:ℂ)*z0)) h).Splits) :
    curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h ≤ (p.natDegree-2 : ℕ) := by
  let S := realSlice p (z1 ((θ:ℂ)*z0)) h
  have hsplit : ¬ S.derivative.Splits := by
    intro hS
    exact hbad ((Splits.C _).mul hS)
  have hmissing := real_root_count_add_two_le_of_not_splits _ hsplit
  have hR := S.card_roots_toFinset_le_derivative
  have hS := realSlice_natDegree_le p (z1 ((θ:ℂ)*z0)) h
  change S.natDegree ≤ p.natDegree at hS
  have hdeg := Polynomial.natDegree_iterate_derivative S 1
  rw [Function.iterate_one] at hdeg
  rw [polynomial_intersection_count_eq_root_card p θ h hs]
  exact_mod_cast (show S.roots.toFinset.card ≤ p.natDegree-2 by omega)

/-- An angular and height region where all normalized derivative slices fail
to split contributes its full area to the line deficit. -/
theorem lineDeficit_ge_nonsplit_slice_area (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (region : ℝ → ℝ → Prop)
    [DecidableRel region]
    (hregion : ∀ θ h, region θ h →
      ¬ (normalizedSliceDerivative p (z1 ((θ:ℂ)*z0)) h).Splits) :
    (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, if region θ h then (1:ENNReal) else 0) ≤
      z4 (lineDeficit p) := by
  apply lineDeficit_ge_intersection_bound p hp (by omega) hc
  filter_upwards [ae_realSlice_ne_zero p hp (by omega)] with θ hθ
  intro h
  split_ifs with ht
  · rw [mul_one]
    exact two_le_missing_of_count_bound _ hn _
      (intersection_count_le_of_nonsplit_slice_derivative p hn θ h (hθ h) (hregion θ h ht))
  · simp

end EHP





noncomputable section

open MeasureTheory Polynomial
open scoped ENNReal NNReal

namespace EHP

def sliceRectangleIndicator (a b c d θ h : ℝ) : ℝ≥0∞ := by
  classical
  exact if θ ∈ Set.Ioo a b then if h ∈ Set.Ioo c d then 1 else 0 else 0

theorem sliceRectangleIndicator_measurable (a b c d θ : ℝ) :
    Measurable (sliceRectangleIndicator a b c d θ) := by
  classical
  by_cases ht : θ ∈ Set.Ioo a b
  · have heq : sliceRectangleIndicator a b c d θ = (Set.Ioo c d).indicator (fun _ => 1) := by
      funext h
      simp [sliceRectangleIndicator, ht, xr]
    rw [heq]
    exact measurable_const.indicator measurableSet_Ioo
  · have heq : sliceRectangleIndicator a b c d θ = fun _ => 0 := by
      funext h
      simp [sliceRectangleIndicator, ht]
    rw [heq]
    exact measurable_const

theorem lintegral_sliceRectangleIndicator_inner (a b c d θ : ℝ) :
    (∫⁻ h : ℝ, sliceRectangleIndicator a b c d θ h) =
      (Set.Ioo a b).indicator (fun _ => z4 (d - c)) θ := by
  classical
  by_cases ht : θ ∈ Set.Ioo a b
  · have heq : sliceRectangleIndicator a b c d θ = (Set.Ioo c d).indicator (fun _ => 1) := by
      funext h
      simp [sliceRectangleIndicator, ht, xr]
    rw [heq, lintegral_indicator_const measurableSet_Ioo]
    simp [ht, jh]
  · simp [sliceRectangleIndicator, ht]

theorem lintegral_sliceRectangleIndicator (a b c d : ℝ) (ha : 0 ≤ a) (hb : b ≤ Real.pi) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, sliceRectangleIndicator a b c d θ h) =
      z4 (b - a) * z4 (d - c) := by
  simp_rw [lintegral_sliceRectangleIndicator_inner]
  rw [lintegral_indicator_const measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo]
  have hs : Set.Ioo a b ⊆ Set.Icc (0 : ℝ) Real.pi :=
    fun _ hx => ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  rw [Set.inter_eq_left.mpr hs, jh, mul_comm]

/-- Certified open rectangles may be added only when their interiors are
pairwise disjoint. Their boundaries have zero area, so closed-cell
positivity certificates can be used without losing any area. -/
theorem rectangle_area_le_region {ι : Type*} (I : Finset ι) (a b c d : ι → ℝ)
    (F : ℝ → ℝ → Prop) [∀ θ h, Decidable (F θ h)]
    (hangle : ∀ i ∈ I, 0 ≤ a i ∧ b i ≤ Real.pi)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint ((Set.Ioo (a i) (b i)) ×ˢ (Set.Ioo (c i) (d i)))
        ((Set.Ioo (a j) (b j)) ×ˢ (Set.Ioo (c j) (d j))))
    (hF : ∀ i ∈ I, ∀ θ ∈ Set.Ioo (a i) (b i), ∀ h ∈ Set.Ioo (c i) (d i), F θ h) :
    (∑ i ∈ I, z4 (b i - a i) * z4 (d i - c i)) ≤
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, if F θ h then (1 : ℝ≥0∞) else 0 := by
  classical
  have hsum (θ h : ℝ) : (∑ i ∈ I, sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h) ≤
      if F θ h then (1 : ℝ≥0∞) else 0 := by
    by_cases hex : ∃ i ∈ I, θ ∈ Set.Ioo (a i) (b i) ∧ h ∈ Set.Ioo (c i) (d i)
    · obtain ⟨i, hi, hθ, hh⟩ := hex
      rw [Finset.sum_eq_single i]
      · simp [sliceRectangleIndicator, hθ, hh, hF i hi θ hθ h hh]
      · intro j hj hji
        have hnot : ¬ (θ ∈ Set.Ioo (a j) (b j) ∧ h ∈ Set.Ioo (c j) (d j)) := by
          intro hm
          have hmj : (θ, h) ∈ (Set.Ioo (a j) (b j)) ×ˢ (Set.Ioo (c j) (d j)) := hm
          have hmi : (θ, h) ∈ (Set.Ioo (a i) (b i)) ×ˢ (Set.Ioo (c i) (d i)) := ⟨hθ, hh⟩
          exact zh.mp (hdis j hj i hi hji) hmj hmi
        by_cases htj : θ ∈ Set.Ioo (a j) (b j)
        · have hhj : h ∉ Set.Ioo (c j) (d j) := fun hhj => hnot ⟨htj, hhj⟩
          simp only [sliceRectangleIndicator, if_pos htj, if_neg hhj]
        · simp [sliceRectangleIndicator, htj]
      · exact fun hni => (hni hi).elim
    · have hz (i : ι) (hi : i ∈ I) : sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h = 0 := by
        by_cases hθ : θ ∈ Set.Ioo (a i) (b i)
        · have hh : h ∉ Set.Ioo (c i) (d i) := fun hh => hex ⟨i, hi, hθ, hh⟩
          simp [sliceRectangleIndicator, hθ, hh]
        · simp [sliceRectangleIndicator, hθ]
      rw [Finset.sum_eq_zero hz]
      exact zero_le
  have hi (θ : ℝ) :
      (∫⁻ h : ℝ, ∑ i ∈ I, sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h) =
      ∑ i ∈ I, ∫⁻ h : ℝ, sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h :=
    lintegral_finsetSum I (fun i _ => sliceRectangleIndicator_measurable _ _ _ _ θ)
  have ho (i : ι) : Measurable (fun θ : ℝ => ∫⁻ h : ℝ,
      sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h) := by
    simp_rw [lintegral_sliceRectangleIndicator_inner]
    exact measurable_const.indicator measurableSet_Ioo
  calc
    _ = ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        ∑ i ∈ I, sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h := by
      simp_rw [hi]
      rw [lintegral_finsetSum I (fun i _ => ho i)]
      apply za rfl
      intro i hii
      exact (lintegral_sliceRectangleIndicator _ _ _ _ (hangle i hii).1 (hangle i hii).2).symm
    _ ≤ _ := lintegral_mono (fun θ => lintegral_mono (hsum θ))

theorem certified_rectangles_le_lineDeficit (p : ℂ[X]) (hp : p.Monic)
    (hn : 3 ≤ p.natDegree) (hc : IsCentered p)
    {ι : Type*} (I : Finset ι) (a b c d : ι → ℝ)
    (hangle : ∀ i ∈ I, 0 ≤ a i ∧ b i ≤ Real.pi)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint ((Set.Ioo (a i) (b i)) ×ˢ (Set.Ioo (c i) (d i)))
        ((Set.Ioo (a j) (b j)) ×ˢ (Set.Ioo (c j) (d j))))
    (hneg : ∀ i ∈ I, ∀ θ ∈ Set.Ioo (a i) (b i), ∀ h ∈ Set.Ioo (c i) (d i),
      (sliceCubic p (z1 ((θ : ℂ) * z0)) h).discr < 0) :
    (∑ i ∈ I, z4 (b i - a i) * z4 (d i - c i)) ≤
      z4 (lineDeficit p) := by
  classical
  exact (rectangle_area_le_region I a b c d _ hangle hdis hneg).trans
    (lineDeficit_ge_cubic_discriminant_area p hp hn hc)

end EHP

namespace EHP
noncomputable section
open Polynomial Complex Finset MeasureTheory
open scoped ENNReal
theorem nonsplit_grid_height_sum_le_lineDeficit (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p)
    (N : ℕ) (hN : 0<N) (H : ℕ → ℝ)
    (hH : ∀ i < N, 0 ≤ H i)
    (hbad : ∀ i < N, 0 < H i → ∀ θ ∈ Set.Icc ((i:ℝ)*(Real.pi/N)) ((i+1:ℕ)*(Real.pi/N)),
      ∀ h : ℝ, |h| ≤ H i → ¬(normalizedSliceDerivative p (z1 ((θ:ℂ)*I)) h).Splits) :
    (2*(Real.pi/N)) * ∑ i ∈ range N, H i ≤ lineDeficit p := by
  classical
  let a := Real.pi/(N:ℝ)
  let bad (θ h : ℝ) := ¬(normalizedSliceDerivative p (z1 ((θ:ℂ)*I)) h).Splits
  have ha : 0 < a := div_pos zn (by exact_mod_cast hN)
  have hNa : (N:ℝ)*a = Real.pi := by dsimp [a]; field_simp
  have hsep (i j : ℕ) (h : i ≠ j) :
      Disjoint ((Set.Ioo ((i:ℝ)*a) ((i+1:ℕ)*a)) ×ˢ Set.Ioo (-(H i)) (H i))
        ((Set.Ioo ((j:ℝ)*a) ((j+1:ℕ)*a)) ×ˢ Set.Ioo (-(H j)) (H j)) := by
    apply zh.mpr
    rintro ⟨θ,t⟩ hi hj
    rcases lt_or_gt_of_ne h with hij|hji
    · exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (by exact_mod_cast hij : ((i+1:ℕ):ℝ) ≤ j)
        ha.le)) (hj.1.1.trans hi.1.2)
    · exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (by exact_mod_cast hji : ((j+1:ℕ):ℝ) ≤ i)
        ha.le)) (hi.1.1.trans hj.1.2)
  have h := rectangle_area_le_region (range N)
    (fun i : ℕ => (i:ℝ)*a) (fun i : ℕ => (i+1:ℕ)*a) (fun i => -(H i)) H bad
    (fun i hi => ⟨by positivity, hNa ▸ mul_le_mul_of_nonneg_right
      (by exact_mod_cast mem_range.mp hi : ((i+1:ℕ):ℝ) ≤ N) ha.le⟩)
    (fun i _ j _ hij => hsep i j hij)
    (fun i hi θ hθ t ht => hbad i (mem_range.mp hi) (by linarith only [ht.1,ht.2])
      θ ⟨hθ.1.le,hθ.2.le⟩ t (abs_le.mpr ⟨ht.1.le,ht.2.le⟩))
  have harea := h.trans (lineDeficit_ge_nonsplit_slice_area p hp hn hc bad (fun _ _ hb => hb))
  have hone (i : ℕ) (hi : i ∈ range N) :
      z4 (((i+1:ℕ):ℝ)*a - i*a) * z4 (H i- -H i) =
        z4 (2*a*H i) := by
    have he : ((i+1:ℕ):ℝ)*a-i*a = a := by push_cast; ring
    rw [he,←xk ha.le]; congr 1; ring
  rw [sum_congr rfl hone, ←ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg (by positivity) (hH i (mem_range.mp hi))),
    ←mul_sum] at harea
  exact (ENNReal.ofReal_le_ofReal_iff (lineDeficit_nonneg p hp (by omega))).mp harea

end
end EHP

open EHP Polynomial MeasureTheory Filter Set
open scoped ENNReal
theorem solution : Poly114Reduction.H1 := by
  intro n hn F hF hd hc N hN H hH hbad
  have hcenter : EHP.IsCentered F := by change F.coeff (F.natDegree-1)=0; rwa [hd]
  have hbad' : ∀ i < N, 0 < H i → ∀ θ ∈ Set.Icc ((i:ℝ)*(Real.pi/N)) ((i+1:ℕ)*(Real.pi/N)),
      ∀ h : ℝ, |h| ≤ H i → ¬ (EHP.normalizedSliceDerivative F (z1 ((θ:ℂ)*z0)) h).Splits := by
    intro i hi hHi θ hθ h hh
    simpa [EHP.normalizedSliceDerivative,EHP.realSlice,EHP.imaginaryPart,hd] using hbad i hi hHi θ hθ h hh
  have hh := EHP.nonsplit_grid_height_sum_le_lineDeficit F hF (by omega) hcenter N hN H hH hbad'
  simpa [EHP.lineDeficit,EHP.inverseLineTruncation,hd] using hh
end
end
end Poly114AreaProof

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  exact Poly114Reduction.main Poly114AreaProof.solution Poly114GridProof.solution
