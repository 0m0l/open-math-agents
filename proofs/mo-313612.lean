import OMAStatements.S_mo_313612
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

open OMA.S_mo_313612
open Finset
open scoped PowerSeries

namespace OMA.P_mo_313612

/-! ### Section 1: Specializing at r = 1, q = fun _ => 1 -/

def q1 : Fin 1 → ℚ := fun _ => 1

lemma finitePowerInput_q1_zero : finitePowerInput 1 q1 0 = 1 := by
  simp [finitePowerInput, q1]

lemma finitePowerInput_q1_succ (i : ℕ) : finitePowerInput 1 q1 (i + 1) = 0 := by
  simp [finitePowerInput, q1]

lemma powerSumCoeff_q1 (n : ℕ) :
    powerSumCoeff (finitePowerInput 1 q1) n = ((n.factorial : ℕ) : ℚ)⁻¹ := by
  induction n with
  | zero =>
    simp [powerSumCoeff]
  | succ n ih =>
    rw [powerSumCoeff]
    have hsum : ∑ i ∈ range (n + 1),
        finitePowerInput 1 q1 i * powerSumCoeff (finitePowerInput 1 q1) (n - i) =
        powerSumCoeff (finitePowerInput 1 q1) n := by
      rw [Finset.sum_range_succ', finitePowerInput_q1_zero, one_mul, Nat.sub_zero]
      have h0 : ∑ k ∈ range n,
          finitePowerInput 1 q1 (k + 1) * powerSumCoeff (finitePowerInput 1 q1) (n - (k + 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        rw [finitePowerInput_q1_succ, zero_mul]
      rw [h0, zero_add]
    rw [hsum, ih, Nat.factorial_succ, Nat.cast_mul, mul_inv]
    simp

lemma aeval_powerSumCoeff (g : ℕ → ℚ) (n : ℕ) :
    MvPolynomial.aeval g (powerSumCoeff (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ) n) = powerSumCoeff g n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [powerSumCoeff]
    | succ n =>
      conv_lhs => rw [powerSumCoeff]
      conv_rhs => rw [powerSumCoeff]
      rw [map_mul, AlgHom.commutes, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, MvPolynomial.aeval_X, ih _ (Nat.lt_succ_of_le (Nat.sub_le n i))]

lemma map_inverseStirling {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) (c : ℕ → A) (n : ℕ) :
    φ (inverseStirling c n) = inverseStirling (fun k => φ (c k)) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [inverseStirling, WellFounded.fix_eq, inverseStirling, WellFounded.fix_eq]
    rw [map_sub, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, map_natCast]
    congr 1
    exact ih k.1 k.2

noncomputable def aSeq : ℕ → ℚ :=
  inverseStirling fun n => ((n + 1).factorial : ℚ)⁻¹

lemma sum_aSeq_stirling (n : ℕ) :
    ∑ k ∈ range (n + 1), aSeq k * (Nat.stirlingSecond n k : ℚ) = ((n + 1).factorial : ℚ)⁻¹ := by
  have hdef : aSeq n = ((n + 1).factorial : ℚ)⁻¹ -
      ∑ k : Fin n, aSeq k.1 * (Nat.stirlingSecond n k.1 : ℚ) := by
    rw [aSeq, inverseStirling, WellFounded.fix_eq]
  rw [Finset.sum_range_succ, Nat.stirlingSecond_self, Nat.cast_one, mul_one, hdef]
  rw [← Fin.sum_univ_eq_sum_range (fun k => aSeq k * (Nat.stirlingSecond n k : ℚ)) n]
  ring

lemma aeval_universalRowTail_q1 (n : ℕ) :
    MvPolynomial.aeval (finitePowerInput 1 q1) (universalRowTail n) = aSeq n := by
  rw [universalRowTail, aSeq]
  have h := map_inverseStirling (MvPolynomial.aeval (finitePowerInput 1 q1)).toRingHom
    (fun k => PowerSeries.coeff (k + 1) universalGenerator) n
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h.trans (by
    congr 1
    funext k
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, universalGenerator, PowerSeries.coeff_mk]
    rw [aeval_powerSumCoeff, powerSumCoeff_q1])

lemma coeff_complexSpecializedSeries_q1_zero :
    PowerSeries.coeff 0 (complexSpecializedSeries 1 q1) = 1 := by
  simp [complexSpecializedSeries, finiteSpecializedSeries, universalShiftedComplete]

lemma coeff_complexSpecializedSeries_q1_succ (n : ℕ) :
    PowerSeries.coeff (n + 1) (complexSpecializedSeries 1 q1) = (aSeq n : ℂ) := by
  simp only [complexSpecializedSeries, finiteSpecializedSeries, universalShiftedComplete,
    PowerSeries.coeff_map, PowerSeries.coeff_mk, aeval_universalRowTail_q1]
  rfl

/-! ### Section 2: Power series A, C, E = exp - 1, and A.subst E = C -/

noncomputable def seriesA : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => (aSeq n : ℂ) / (n.factorial : ℂ)

noncomputable def seriesC : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => ((n.factorial * (n + 1).factorial : ℕ) : ℂ)⁻¹

noncomputable def seriesE : ℂ⟦X⟧ := PowerSeries.exp ℂ - 1

lemma constantCoeff_seriesE : PowerSeries.constantCoeff seriesE = 0 := by
  simp [seriesE, PowerSeries.constantCoeff_exp]

lemma hasSubst_seriesE : PowerSeries.HasSubst seriesE :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_seriesE

lemma derivative_seriesE : d⁄dX ℂ seriesE = PowerSeries.exp ℂ := by
  simp [seriesE, PowerSeries.derivative_exp]

lemma coeff_seriesE_pow (n k : ℕ) :
    (n.factorial : ℂ) * PowerSeries.coeff n (seriesE ^ k) =
      (k.factorial : ℂ) * (Nat.stirlingSecond n k : ℂ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [Nat.stirlingSecond_zero]
    | succ k =>
      have h0 : PowerSeries.coeff 0 (seriesE ^ (k + 1)) = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_seriesE,
          zero_pow (Nat.succ_ne_zero k)]
      simp [h0, Nat.stirlingSecond_zero_succ]
  | succ n ih =>
    cases k with
    | zero =>
      simp [Nat.stirlingSecond_succ_zero]
    | succ k =>
      have hderiv : d⁄dX ℂ (seriesE ^ (k + 1)) =
          ((k + 1 : ℕ) : ℂ) • (seriesE ^ (k + 1) + seriesE ^ k) := by
        rw [PowerSeries.derivative_pow, derivative_seriesE]
        have hexp : PowerSeries.exp ℂ = seriesE + 1 := by simp [seriesE]
        rw [hexp, Nat.add_sub_cancel, Algebra.smul_def, map_natCast]
        ring
      have hcoeff := congrArg (PowerSeries.coeff n) hderiv
      rw [PowerSeries.coeff_derivative, map_smul, map_add, smul_eq_mul] at hcoeff
      have hmul := congrArg (fun x : ℂ => (n.factorial : ℂ) * x) hcoeff
      have hlhs : (n.factorial : ℂ) * (PowerSeries.coeff (n + 1) (seriesE ^ (k + 1)) * ((n : ℂ) + 1)) =
          ((n + 1).factorial : ℂ) * PowerSeries.coeff (n + 1) (seriesE ^ (k + 1)) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      rw [hlhs] at hmul
      rw [hmul]
      have h1 := ih (k + 1)
      have h2 := ih k
      rw [Nat.factorial_succ] at h1
      rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      push_cast at h1 ⊢
      linear_combination ((k : ℂ) + 1) * h1 + ((k : ℂ) + 1) * h2

lemma coeff_seriesE_pow_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    PowerSeries.coeff n (seriesE ^ k) = 0 := by
  have h1 := coeff_seriesE_pow n k
  rw [Nat.stirlingSecond_eq_zero_of_lt h, Nat.cast_zero, mul_zero] at h1
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (mul_eq_zero.mp h1).resolve_left hfac

lemma subst_seriesA_seriesE : seriesA.subst seriesE = seriesC := by
  ext n
  rw [PowerSeries.coeff_subst' hasSubst_seriesE]
  have hsupp : Function.support (fun d : ℕ => PowerSeries.coeff d seriesA • PowerSeries.coeff n (seriesE ^ d)) ⊆
      (range (n + 1) : Set ℕ) := by
    intro d hd
    simp only [Function.mem_support, ne_eq] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hge
    push_neg at hge
    have h0 := coeff_seriesE_pow_eq_zero_of_lt (Nat.lt_of_succ_le hge)
    exact hd (by simp [h0])
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hterm : ∀ d ∈ range (n + 1),
      PowerSeries.coeff d seriesA • PowerSeries.coeff n (seriesE ^ d) =
      ((aSeq d : ℂ) * (Nat.stirlingSecond n d : ℂ)) / (n.factorial : ℂ) := by
    intro d _
    rw [smul_eq_mul, seriesA, PowerSeries.coeff_mk]
    have hd : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hE := coeff_seriesE_pow n d
    have hE' : PowerSeries.coeff n (seriesE ^ d) =
        ((d.factorial : ℂ) * (Nat.stirlingSecond n d : ℂ)) / (n.factorial : ℂ) := by
      rw [eq_div_iff hn, mul_comm, hE]
    rw [hE']
    field_simp [hd, hn]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hsumC : ∑ d ∈ range (n + 1), (aSeq d : ℂ) * (Nat.stirlingSecond n d : ℂ) =
      (((n + 1).factorial : ℂ))⁻¹ := by
    have hq := sum_aSeq_stirling n
    have hqC := congrArg (algebraMap ℚ ℂ) hq
    simpa [map_sum, map_mul, map_inv₀, map_natCast] using hqC
  rw [hsumC, seriesC, PowerSeries.coeff_mk]
  push_cast
  field_simp [hn, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))]

/-! ### Section 3: Ascending factorial polynomials and P-recurrence from ComplexDFinite -/

noncomputable def ascPoly (c : ℕ) (i : ℕ) : Polynomial ℂ :=
  ∏ r ∈ range i, (Polynomial.X + Polynomial.C ((c + r : ℕ) : ℂ))

lemma eval_ascPoly (c i m : ℕ) :
    (ascPoly c i).eval (m : ℂ) = (((m + c).ascFactorial i : ℕ) : ℂ) := by
  induction i with
  | zero => simp [ascPoly]
  | succ i ih =>
    rw [ascPoly, Finset.prod_range_succ, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, ← ascPoly, ih, Nat.ascFactorial_succ]
    push_cast
    ring

lemma monic_ascPoly (c i : ℕ) : (ascPoly c i).Monic := by
  unfold ascPoly
  apply Polynomial.monic_prod_of_monic
  intro r _
  exact Polynomial.monic_X_add_C _

lemma natDegree_ascPoly (c i : ℕ) : (ascPoly c i).natDegree = i := by
  induction i with
  | zero => simp [ascPoly]
  | succ i ih =>
    rw [ascPoly, Finset.prod_range_succ, ← ascPoly]
    have h1 : (ascPoly c i).Monic := monic_ascPoly c i
    have h2 : (Polynomial.X + Polynomial.C ((c + i : ℕ) : ℂ)).Monic := Polynomial.monic_X_add_C _
    rw [h1.natDegree_mul h2, ih, Polynomial.natDegree_X_add_C]

lemma ascPoly_ne_zero (c i : ℕ) : ascPoly c i ≠ 0 :=
  (monic_ascPoly c i).ne_zero

lemma coeff_ascPoly_self (c i : ℕ) : (ascPoly c i).coeff i = 1 := by
  have h := (monic_ascPoly c i).leadingCoeff
  rwa [Polynomial.leadingCoeff, natDegree_ascPoly] at h

lemma coeff_mul_poly_pow (p : Polynomial ℂ) (f : ℂ⟦X⟧) (K N : ℕ)
    (hp : p.natDegree ≤ K) (hN : K ≤ N) :
    PowerSeries.coeff N ((p : ℂ⟦X⟧) * f) =
      ∑ k ∈ range (K + 1), p.coeff k * PowerSeries.coeff (N - k) f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsplit : ∑ k ∈ range (N + 1), PowerSeries.coeff k (p : ℂ⟦X⟧) * PowerSeries.coeff (N - k) f =
      ∑ k ∈ range (K + 1), PowerSeries.coeff k (p : ℂ⟦X⟧) * PowerSeries.coeff (N - k) f := by
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN))
    intro k hk1 hk2
    simp only [Finset.mem_range] at hk1 hk2
    have hgt : p.natDegree < k := by omega
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  rw [hsplit]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.coeff_coe]

lemma factorial_add_eq (n i : ℕ) : (n + i).factorial = n.factorial * (n + 1).ascFactorial i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, ih, Nat.ascFactorial_succ]
    ring

lemma pRecurrence_of_complexDFinite (h : ComplexDFinite (complexSpecializedSeries 1 q1)) :
    ∃ (M : ℕ) (P : ℕ → Polynomial ℂ), (∃ j₀ ∈ range (M + 1), P j₀ ≠ 0) ∧
      ∀ m : ℕ, ∑ j ∈ range (M + 1), (P j).eval ((m + j : ℕ) : ℂ) * PowerSeries.coeff (m + j) seriesA = 0 := by
  rcases h with ⟨d, p, hpd, hode⟩
  let K : ℕ := (range (d + 1)).sup fun i => (p i).natDegree
  let M : ℕ := K + d
  let S : ℕ → Polynomial ℂ := fun j =>
    ∑ i ∈ range (d + 1), ∑ k ∈ range (K + 1),
      if K - k + i = j then Polynomial.C ((p i).coeff k) * ascPoly (K - k + 2) i else 0
  have hS_rec : ∀ m : ℕ, ∑ j ∈ range (M + 1), (S j).eval (m : ℂ) * (aSeq (m + j) : ℂ) = 0 := by
    intro m
    have hcoeff := congrArg (PowerSeries.coeff (m + K + 1)) hode
    rw [map_zero, map_sum] at hcoeff
    have h1 : ∀ i ∈ range (d + 1),
        PowerSeries.coeff (m + K + 1) ((p i : ℂ⟦X⟧) * (d⁄dX ℂ)^[i] (complexSpecializedSeries 1 q1)) =
        ∑ k ∈ range (K + 1),
          (p i).coeff k * ((ascPoly (K - k + 2) i).eval (m : ℂ) * (aSeq (m + (K - k + i)) : ℂ)) := by
      intro i hi
      have hpi : (p i).natDegree ≤ K := Finset.le_sup (f := fun i => (p i).natDegree) hi
      rw [coeff_mul_poly_pow (p i) _ K (m + K + 1) hpi (by omega)]
      apply Finset.sum_congr rfl
      intro k hk
      have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [PowerSeries.coeff_iterate_derivative]
      have hidx1 : m + K + 1 - k + 1 = m + (K - k + 2) := by omega
      have hidx2 : m + K + 1 - k + i = (m + (K - k + i)) + 1 := by omega
      rw [hidx1, hidx2, coeff_complexSpecializedSeries_q1_succ, eval_ascPoly]
    rw [Finset.sum_congr rfl h1] at hcoeff
    rw [← hcoeff]
    have hlhs : ∑ j ∈ range (M + 1), (S j).eval (m : ℂ) * (aSeq (m + j) : ℂ) =
        ∑ j ∈ range (M + 1), ∑ i ∈ range (d + 1), ∑ k ∈ range (K + 1),
          if K - k + i = j then
            (p i).coeff k * ((ascPoly (K - k + 2) i).eval (m : ℂ) * (aSeq (m + (K - k + i)) : ℂ))
          else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [S, Polynomial.eval_finset_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      split_ifs with hjk
      · subst hjk
        rw [Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]
      · simp
    rw [hlhs, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hk' : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmem : K - k + i ∈ range (M + 1) := by
      simp only [Finset.mem_range, M]
      omega
    rw [Finset.sum_ite_eq _ _ _, if_pos hmem]
  have hS_ne : ∃ j₀ ∈ range (M + 1), S j₀ ≠ 0 := by
    let k₀ := (p d).natDegree
    have hk₀K : k₀ ≤ K := Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_range.mpr (Nat.lt_succ_self d))
    let j₀ := K - k₀ + d
    refine ⟨j₀, Finset.mem_range.mpr (by omega), ?_⟩
    intro hzero
    have hc := congrArg (fun q : Polynomial ℂ => q.coeff d) hzero
    rw [Polynomial.coeff_zero] at hc
    simp only [S, Polynomial.finset_sum_coeff] at hc
    have hsum_val : ∑ i ∈ range (d + 1), ∑ k ∈ range (K + 1),
        (if K - k + i = j₀ then Polynomial.C ((p i).coeff k) * ascPoly (K - k + 2) i else 0).coeff d =
        (p d).coeff k₀ := by
      rw [Finset.sum_eq_single d]
      · rw [Finset.sum_eq_single k₀]
        · rw [if_pos rfl, Polynomial.coeff_C_mul, coeff_ascPoly_self, mul_one]
        · intro k hk hne
          have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [if_neg (by omega), Polynomial.coeff_zero]
        · intro hnot
          exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀K)))
      · intro i hi hne
        apply Finset.sum_eq_zero
        intro k _
        split_ifs
        · rw [Polynomial.coeff_C_mul]
          have hlt : i < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := ascPoly (K - k + 2) i)
            (by rw [natDegree_ascPoly]; exact hlt), mul_zero]
        · simp
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self d)))
    rw [hsum_val] at hc
    exact hpd (Polynomial.leadingCoeff_eq_zero.mp hc)
  let S' : ℕ → Polynomial ℂ := fun j => S j * ascPoly 1 j
  let P : ℕ → Polynomial ℂ := fun j => (S' j).comp (Polynomial.X - Polynomial.C (j : ℂ))
  refine ⟨M, P, ?_, ?_⟩
  · rcases hS_ne with ⟨j₀, hj₀, hSj₀⟩
    refine ⟨j₀, hj₀, ?_⟩
    intro hPz
    have hS'z : S' j₀ = 0 := by
      have hcomp := congrArg (fun q : Polynomial ℂ => q.comp (Polynomial.X + Polynomial.C (j₀ : ℂ))) hPz
      rw [Polynomial.zero_comp, Polynomial.comp_assoc] at hcomp
      have hX : (Polynomial.X - Polynomial.C (j₀ : ℂ)).comp (Polynomial.X + Polynomial.C (j₀ : ℂ)) = Polynomial.X := by
        simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      rw [hX, Polynomial.comp_X] at hcomp
      exact hcomp
    exact mul_ne_zero hSj₀ (ascPoly_ne_zero 1 j₀) hS'z
  · intro m
    have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hrec := hS_rec m
    have hterm : ∀ j ∈ range (M + 1),
        (P j).eval ((m + j : ℕ) : ℂ) * PowerSeries.coeff (m + j) seriesA =
        ((S j).eval (m : ℂ) * (aSeq (m + j) : ℂ)) / (m.factorial : ℂ) := by
      intro j _
      have heval : (P j).eval ((m + j : ℕ) : ℂ) = (S' j).eval (m : ℂ) := by
        simp [P, Polynomial.eval_comp]
      rw [heval, Polynomial.eval_mul, eval_ascPoly, seriesA, PowerSeries.coeff_mk]
      have hfac : (m + j).factorial = m.factorial * (m + 1).ascFactorial j := factorial_add_eq m j
      have hfacC : (((m + j).factorial : ℕ) : ℂ) = (m.factorial : ℂ) * (((m + 1).ascFactorial j : ℕ) : ℂ) := by
        exact_mod_cast hfac
      have hasc_ne : (((m + 1).ascFactorial j : ℕ) : ℂ) ≠ 0 := by
        have hpos : 0 < (m + 1).ascFactorial j := by
          have : 0 < (m + j).factorial := Nat.factorial_pos _
          rw [hfac] at this
          exact Nat.pos_of_mul_pos_left this
        exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
      rw [hfacC]
      field_simp [hm, hasc_ne]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, hrec, zero_div]

/-! ### Section 4: Euler operator theta, substitution u = E(t), and ODE for C(t) in e^t -/

noncomputable def thetaOp : ℂ⟦X⟧ →ₗ[ℂ] ℂ⟦X⟧ where
  toFun F := PowerSeries.X * d⁄dX ℂ F
  map_add' F G := by rw [map_add, mul_add]
  map_smul' c F := by
    rw [(d⁄dX ℂ).map_smul, RingHom.id_apply]
    simp only [Algebra.smul_def]
    ring

lemma coeff_thetaOp (n : ℕ) (F : ℂ⟦X⟧) :
    PowerSeries.coeff n (thetaOp F) = (n : ℂ) * PowerSeries.coeff n F := by
  cases n with
  | zero =>
    simp [thetaOp, PowerSeries.coeff_zero_X_mul]
  | succ n =>
    simp only [thetaOp, LinearMap.coe_mk, AddHom.coe_mk]
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

lemma coeff_thetaOp_pow (k n : ℕ) (F : ℂ⟦X⟧) :
    PowerSeries.coeff n ((thetaOp ^ k) F) = (n : ℂ) ^ k * PowerSeries.coeff n F := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, coeff_thetaOp, ih, pow_succ']
    ring

lemma coeff_aeval_thetaOp (P : Polynomial ℂ) (n : ℕ) (F : ℂ⟦X⟧) :
    PowerSeries.coeff n (Polynomial.aeval thetaOp P F) = P.eval (n : ℂ) * PowerSeries.coeff n F := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, map_add, hp, hq, Polynomial.eval_add, add_mul]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, LinearMap.smul_apply, map_smul, smul_eq_mul,
      coeff_thetaOp_pow, Polynomial.eval_monomial]
    ring

noncomputable def expNeg : ℂ⟦X⟧ := PowerSeries.evalNegHom (PowerSeries.exp ℂ)

lemma exp_mul_expNeg : PowerSeries.exp ℂ * expNeg = 1 :=
  PowerSeries.exp_mul_exp_neg_eq_one

lemma expNeg_mul_exp : expNeg * PowerSeries.exp ℂ = 1 := by
  rw [mul_comm, exp_mul_expNeg]

lemma derivative_expNeg : d⁄dX ℂ expNeg = -expNeg := by
  have h : d⁄dX ℂ (PowerSeries.exp ℂ * expNeg) = 0 := by
    rw [exp_mul_expNeg, PowerSeries.derivative_one]
  rw [Derivation.leibniz, PowerSeries.derivative_exp, smul_eq_mul, smul_eq_mul] at h
  have hmul := congrArg (fun x => expNeg * x) h
  simp only [mul_zero, mul_add] at hmul
  have h1 : expNeg * (PowerSeries.exp ℂ * d⁄dX ℂ expNeg) = d⁄dX ℂ expNeg := by
    rw [← mul_assoc, expNeg_mul_exp, one_mul]
  have h2 : expNeg * (expNeg * PowerSeries.exp ℂ) = expNeg := by
    rw [expNeg_mul_exp, mul_one]
  rw [h1, h2] at hmul
  exact eq_neg_of_add_eq_zero_left hmul

lemma derivative_expNeg_pow (k : ℕ) : d⁄dX ℂ (expNeg ^ k) = -(k : ℂ) • expNeg ^ k := by
  cases k with
  | zero => simp [PowerSeries.derivative_one]
  | succ k =>
    rw [PowerSeries.derivative_pow, derivative_expNeg, Nat.add_sub_cancel]
    rw [neg_smul, Algebra.smul_def, map_natCast, pow_succ]
    ring

noncomputable def opT : ℂ⟦X⟧ →ₗ[ℂ] ℂ⟦X⟧ where
  toFun G := (1 - expNeg) * d⁄dX ℂ G
  map_add' F G := by rw [map_add, mul_add]
  map_smul' c F := by
    rw [(d⁄dX ℂ).map_smul, RingHom.id_apply]
    simp only [Algebra.smul_def]
    ring

lemma subst_thetaOp (F : ℂ⟦X⟧) :
    (thetaOp F).subst seriesE = opT (F.subst seriesE) := by
  simp only [thetaOp, opT, LinearMap.coe_mk, AddHom.coe_mk]
  rw [PowerSeries.subst_mul hasSubst_seriesE, PowerSeries.subst_X hasSubst_seriesE]
  have hchain := PowerSeries.derivative_subst (f := F) hasSubst_seriesE
  rw [derivative_seriesE] at hchain
  have hmul := congrArg (fun x => expNeg * x) hchain
  have hrhs : expNeg * ((d⁄dX ℂ F).subst seriesE * PowerSeries.exp ℂ) = (d⁄dX ℂ F).subst seriesE := by
    calc expNeg * ((d⁄dX ℂ F).subst seriesE * PowerSeries.exp ℂ)
        = (expNeg * PowerSeries.exp ℂ) * (d⁄dX ℂ F).subst seriesE := by ring
      _ = (d⁄dX ℂ F).subst seriesE := by rw [expNeg_mul_exp, one_mul]
  rw [← hrhs, ← hmul, ← mul_assoc]
  congr 1
  simp only [seriesE, sub_mul, one_mul, exp_mul_expNeg]

lemma subst_thetaOp_pow (k : ℕ) (F : ℂ⟦X⟧) :
    ((thetaOp ^ k) F).subst seriesE = (opT ^ k) (F.subst seriesE) := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, subst_thetaOp, ih]

lemma subst_aeval_thetaOp (P : Polynomial ℂ) (F : ℂ⟦X⟧) :
    (Polynomial.aeval thetaOp P F).subst seriesE = Polynomial.aeval opT P (F.subst seriesE) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, PowerSeries.subst_add hasSubst_seriesE, hp, hq,
      map_add, LinearMap.add_apply]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, LinearMap.smul_apply,
      PowerSeries.subst_smul hasSubst_seriesE, subst_thetaOp_pow,
      Polynomial.aeval_monomial, ← Algebra.smul_def, LinearMap.smul_apply]

noncomputable def evalExp (q : Polynomial ℂ) : ℂ⟦X⟧ :=
  Polynomial.aeval (PowerSeries.exp ℂ) q

lemma evalExp_zero : evalExp 0 = 0 := map_zero _
lemma evalExp_one : evalExp 1 = 1 := map_one _
lemma evalExp_add (p q : Polynomial ℂ) : evalExp (p + q) = evalExp p + evalExp q := map_add _ p q
lemma evalExp_sub (p q : Polynomial ℂ) : evalExp (p - q) = evalExp p - evalExp q := map_sub _ p q
lemma evalExp_mul (p q : Polynomial ℂ) : evalExp (p * q) = evalExp p * evalExp q := map_mul _ p q
lemma evalExp_pow (p : Polynomial ℂ) (n : ℕ) : evalExp (p ^ n) = evalExp p ^ n := map_pow _ p n
lemma evalExp_C (c : ℂ) : evalExp (Polynomial.C c) = PowerSeries.C c := by
  simp [evalExp, Algebra.algebraMap_eq_smul_one]
lemma evalExp_X : evalExp Polynomial.X = PowerSeries.exp ℂ := Polynomial.aeval_X _
lemma evalExp_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    evalExp (∑ i ∈ s, f i) = ∑ i ∈ s, evalExp (f i) :=
  map_sum (Polynomial.aeval (PowerSeries.exp ℂ)) f s

lemma derivative_evalExp (q : Polynomial ℂ) :
    d⁄dX ℂ (evalExp q) = evalExp (Polynomial.X * Polynomial.derivative q) := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [evalExp_add, map_add, hp, hr, map_add, mul_add, evalExp_add]
  | monomial k c =>
    rw [evalExp, Polynomial.aeval_monomial, ← Algebra.smul_def, (d⁄dX ℂ).map_smul,
      PowerSeries.derivative_pow, PowerSeries.derivative_exp, Polynomial.derivative_monomial]
    cases k with
    | zero =>
      simp [evalExp]
    | succ k =>
      rw [Nat.add_sub_cancel, Polynomial.X_mul_monomial, evalExp, Polynomial.aeval_monomial,
        Algebra.smul_def, map_mul, map_natCast, pow_succ]
      ring

lemma opT_pow_repr (k : ℕ) :
    ∃ c : ℕ → Polynomial ℂ, c k = (Polynomial.X - 1) ^ k ∧
      ∀ G : ℂ⟦X⟧, PowerSeries.exp ℂ ^ k * (opT ^ k) G =
        ∑ i ∈ range (k + 1), evalExp (c i) * (d⁄dX ℂ)^[i] G := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1, by simp, fun G => by simp [evalExp_one]⟩
  | succ k ih =>
    rcases ih with ⟨c, hck, hrepr⟩
    let c' : ℕ → Polynomial ℂ := fun i =>
      (if i ≤ k then (Polynomial.X - 1) * (Polynomial.X * Polynomial.derivative (c i) -
        Polynomial.C (k : ℂ) * c i) else 0) +
      (if 1 ≤ i ∧ i ≤ k + 1 then (Polynomial.X - 1) * c (i - 1) else 0)
    refine ⟨c', ?_, ?_⟩
    · simp only [c', Nat.not_succ_le_self, ↓reduceIte, zero_add, Nat.succ_le_succ_iff,
        Nat.zero_le, le_refl, and_self, Nat.add_sub_cancel, hck, pow_succ']
    · intro G
      have hG : (opT ^ k) G = expNeg ^ k * ∑ i ∈ range (k + 1), evalExp (c i) * (d⁄dX ℂ)^[i] G := by
        have h := congrArg (fun x => expNeg ^ k * x) (hrepr G)
        rw [← mul_assoc, ← mul_pow, expNeg_mul_exp, one_pow, one_mul] at h
        exact h
      rw [pow_succ' opT, Module.End.mul_apply, hG]
      simp only [opT, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Derivation.leibniz, derivative_expNeg_pow, smul_eq_mul, smul_eq_mul]
      have hstep : PowerSeries.exp ℂ ^ (k + 1) * ((1 - expNeg) *
          (expNeg ^ k * d⁄dX ℂ (∑ i ∈ range (k + 1), evalExp (c i) * (d⁄dX ℂ)^[i] G) +
           (∑ i ∈ range (k + 1), evalExp (c i) * (d⁄dX ℂ)^[i] G) * (-(k : ℂ) • expNeg ^ k))) =
          (PowerSeries.exp ℂ - 1) * (d⁄dX ℂ (∑ i ∈ range (k + 1), evalExp (c i) * (d⁄dX ℂ)^[i] G) -
            (k : ℂ) • (∑ i ∈ range (k + 1), evalExp (c i) * (d⁄dX ℂ)^[i] G)) := by
        have h1 : PowerSeries.exp ℂ ^ (k + 1) * (1 - expNeg) =
            (PowerSeries.exp ℂ - 1) * PowerSeries.exp ℂ ^ k := by
          rw [pow_succ']
          calc PowerSeries.exp ℂ * PowerSeries.exp ℂ ^ k * (1 - expNeg)
              = (PowerSeries.exp ℂ - PowerSeries.exp ℂ * expNeg) * PowerSeries.exp ℂ ^ k := by ring
            _ = (PowerSeries.exp ℂ - 1) * PowerSeries.exp ℂ ^ k := by rw [exp_mul_expNeg]
        rw [← mul_assoc, h1, mul_assoc]
        congr 1
        rw [mul_add, ← mul_assoc, ← mul_pow, exp_mul_expNeg, one_pow, one_mul]
        rw [neg_smul, mul_neg, Algebra.smul_def, Algebra.smul_def]
        have h2 : PowerSeries.exp ℂ ^ k *
            ((∑ i ∈ range (k + 1), evalExp (c i) * (d⁄dX ℂ)^[i] G) *
              ((algebraMap ℂ ℂ⟦X⟧) (k : ℂ) * expNeg ^ k)) =
            (algebraMap ℂ ℂ⟦X⟧) (k : ℂ) * (∑ i ∈ range (k + 1), evalExp (c i) * (d⁄dX ℂ)^[i] G) := by
          calc PowerSeries.exp ℂ ^ k *
                ((∑ i ∈ range (k + 1), evalExp (c i) * (d⁄dX ℂ)^[i] G) *
                  ((algebraMap ℂ ℂ⟦X⟧) (k : ℂ) * expNeg ^ k))
              = (algebraMap ℂ ℂ⟦X⟧) (k : ℂ) * (PowerSeries.exp ℂ * expNeg) ^ k *
                  (∑ i ∈ range (k + 1), evalExp (c i) * (d⁄dX ℂ)^[i] G) := by rw [mul_pow]; ring
            _ = (algebraMap ℂ ℂ⟦X⟧) (k : ℂ) * (∑ i ∈ range (k + 1), evalExp (c i) * (d⁄dX ℂ)^[i] G) := by
                  rw [exp_mul_expNeg, one_pow, mul_one]
        rw [mul_neg, h2, sub_eq_add_neg]
      rw [hstep, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      have hterm : ∀ i ∈ range (k + 1),
          (PowerSeries.exp ℂ - 1) *
            (d⁄dX ℂ (evalExp (c i) * (d⁄dX ℂ)^[i] G) - (k : ℂ) • (evalExp (c i) * (d⁄dX ℂ)^[i] G)) =
          evalExp ((Polynomial.X - 1) * (Polynomial.X * Polynomial.derivative (c i) -
            Polynomial.C (k : ℂ) * c i)) * (d⁄dX ℂ)^[i] G +
          evalExp ((Polynomial.X - 1) * c i) * (d⁄dX ℂ)^[i + 1] G := by
        intro i _
        rw [Derivation.leibniz, derivative_evalExp, smul_eq_mul, smul_eq_mul,
          ← Function.iterate_succ_apply' (d⁄dX ℂ) i G]
        simp only [evalExp_mul, evalExp_sub, evalExp_X, evalExp_one, evalExp_C, Algebra.smul_def]
        have hC : (algebraMap ℂ ℂ⟦X⟧) (k : ℂ) = PowerSeries.C (k : ℂ) := rfl
        rw [hC]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hsum1 : ∑ i ∈ range (k + 1),
          evalExp ((Polynomial.X - 1) * (Polynomial.X * Polynomial.derivative (c i) -
            Polynomial.C (k : ℂ) * c i)) * (d⁄dX ℂ)^[i] G =
          ∑ i ∈ range (k + 2),
            evalExp (if i ≤ k then (Polynomial.X - 1) * (Polynomial.X * Polynomial.derivative (c i) -
              Polynomial.C (k : ℂ) * c i) else 0) * (d⁄dX ℂ)^[i] G := by
        conv_rhs => rw [Finset.sum_range_succ]
        rw [if_neg (Nat.not_succ_le_self k), evalExp_zero, zero_mul, add_zero]
        apply Finset.sum_congr rfl
        intro i hi
        rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      have hsum2 : ∑ i ∈ range (k + 1), evalExp ((Polynomial.X - 1) * c i) * (d⁄dX ℂ)^[i + 1] G =
          ∑ i ∈ range (k + 2),
            evalExp (if 1 ≤ i ∧ i ≤ k + 1 then (Polynomial.X - 1) * c (i - 1) else 0) * (d⁄dX ℂ)^[i] G := by
        conv_rhs => rw [Finset.sum_range_succ']
        rw [if_neg (by omega), evalExp_zero, zero_mul, add_zero]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [if_pos ⟨Nat.succ_le_succ (Nat.zero_le i), Nat.succ_le_succ hi'⟩, Nat.add_sub_cancel]
      rw [hsum1, hsum2, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [c', evalExp_add, add_mul]

lemma kill_exp_rhs (L : ℕ) :
    ∀ (d : ℕ) (B : ℕ → Polynomial ℂ) (R : Polynomial ℂ),
      B d ≠ 0 →
      (∀ k, L ≤ k → R.coeff k = 0) →
      (∑ i ∈ range (d + 1), evalExp (B i) * (d⁄dX ℂ)^[i] seriesC = evalExp R) →
      ∃ (D : ℕ) (Q : ℕ → Polynomial ℂ), Q D ≠ 0 ∧
        ∑ i ∈ range (D + 1), evalExp (Q i) * (d⁄dX ℂ)^[i] seriesC = 0 := by
  induction L with
  | zero =>
    intro d B R hBd hR hEq
    have hR0 : R = 0 := by
      ext k
      exact hR k (Nat.zero_le k)
    rw [hR0, evalExp_zero] at hEq
    exact ⟨d, B, hBd, hEq⟩
  | succ L ih =>
    intro d B R hBd hR hEq
    let B' : ℕ → Polynomial ℂ := fun i =>
      (if i ≤ d then Polynomial.X * Polynomial.derivative (B i) - Polynomial.C (L : ℂ) * B i else 0) +
      (if 1 ≤ i ∧ i ≤ d + 1 then B (i - 1) else 0)
    let R' : Polynomial ℂ := Polynomial.X * Polynomial.derivative R - Polynomial.C (L : ℂ) * R
    have hB'd : B' (d + 1) ≠ 0 := by
      simp only [B', Nat.not_succ_le_self, ↓reduceIte, zero_add, Nat.succ_le_succ_iff,
        Nat.zero_le, le_refl, and_self, Nat.add_sub_cancel]
      exact hBd
    have hR' : ∀ k, L ≤ k → R'.coeff k = 0 := by
      intro k hk
      simp only [R', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero =>
        have hL0 : L = 0 := Nat.le_zero.mp hk
        simp [hL0]
      | succ k =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
        have hge : L < k + 1 ∨ L = k + 1 := lt_or_eq_of_le hk
        rcases hge with hlt | heq
        · rw [hR (k + 1) hlt, mul_zero, zero_mul, sub_zero]
        · rw [heq]
          push_cast
          ring
    have hEq' : ∑ i ∈ range (d + 2), evalExp (B' i) * (d⁄dX ℂ)^[i] seriesC = evalExp R' := by
      have hd1 := congrArg (fun x => d⁄dX ℂ x - (L : ℂ) • x) hEq
      have hrhs : d⁄dX ℂ (evalExp R) - (L : ℂ) • evalExp R = evalExp R' := by
        simp only [R', derivative_evalExp, evalExp_sub, evalExp_mul, evalExp_C, Algebra.smul_def]
        rfl
      rw [hrhs] at hd1
      rw [← hd1, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ i ∈ range (d + 1),
          d⁄dX ℂ (evalExp (B i) * (d⁄dX ℂ)^[i] seriesC) -
            (L : ℂ) • (evalExp (B i) * (d⁄dX ℂ)^[i] seriesC) =
          evalExp (Polynomial.X * Polynomial.derivative (B i) - Polynomial.C (L : ℂ) * B i) *
            (d⁄dX ℂ)^[i] seriesC +
          evalExp (B i) * (d⁄dX ℂ)^[i + 1] seriesC := by
        intro i _
        rw [Derivation.leibniz, derivative_evalExp, smul_eq_mul, smul_eq_mul,
          ← Function.iterate_succ_apply' (d⁄dX ℂ) i seriesC]
        simp only [evalExp_sub, evalExp_mul, evalExp_C, Algebra.smul_def]
        have hC : (algebraMap ℂ ℂ⟦X⟧) (L : ℂ) = PowerSeries.C (L : ℂ) := rfl
        rw [hC]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hsum1 : ∑ i ∈ range (d + 1),
          evalExp (Polynomial.X * Polynomial.derivative (B i) - Polynomial.C (L : ℂ) * B i) *
            (d⁄dX ℂ)^[i] seriesC =
          ∑ i ∈ range (d + 2),
            evalExp (if i ≤ d then Polynomial.X * Polynomial.derivative (B i) -
              Polynomial.C (L : ℂ) * B i else 0) * (d⁄dX ℂ)^[i] seriesC := by
        conv_rhs => rw [Finset.sum_range_succ]
        rw [if_neg (Nat.not_succ_le_self d), evalExp_zero, zero_mul, add_zero]
        apply Finset.sum_congr rfl
        intro i hi
        rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      have hsum2 : ∑ i ∈ range (d + 1), evalExp (B i) * (d⁄dX ℂ)^[i + 1] seriesC =
          ∑ i ∈ range (d + 2),
            evalExp (if 1 ≤ i ∧ i ≤ d + 1 then B (i - 1) else 0) * (d⁄dX ℂ)^[i] seriesC := by
        conv_rhs => rw [Finset.sum_range_succ']
        rw [if_neg (by omega), evalExp_zero, zero_mul, add_zero]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [if_pos ⟨Nat.succ_le_succ (Nat.zero_le i), Nat.succ_le_succ hi'⟩, Nat.add_sub_cancel]
      rw [hsum1, hsum2, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [B', evalExp_add, add_mul]
    exact ih (d + 1) B' R' hB'd hR' hEq'

lemma exp_ode_of_complexDFinite (h : ComplexDFinite (complexSpecializedSeries 1 q1)) :
    ∃ (D : ℕ) (Q : ℕ → Polynomial ℂ), Q D ≠ 0 ∧
      ∑ i ∈ range (D + 1), evalExp (Q i) * (d⁄dX ℂ)^[i] seriesC = 0 := by
  rcases pRecurrence_of_complexDFinite h with ⟨M, P, ⟨j₀, hj₀, hPj₀⟩, hrec⟩
  let W : ℂ⟦X⟧ := ∑ j ∈ range (M + 1), PowerSeries.X ^ (M - j) * Polynomial.aeval thetaOp (P j) seriesA
  have hW_high : ∀ n, M ≤ n → PowerSeries.coeff n W = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + M := ⟨n - M, by omega⟩
    simp only [W, map_sum]
    have hterm : ∀ j ∈ range (M + 1),
        PowerSeries.coeff (m + M) (PowerSeries.X ^ (M - j) * Polynomial.aeval thetaOp (P j) seriesA) =
        (P j).eval ((m + j : ℕ) : ℂ) * PowerSeries.coeff (m + j) seriesA := by
      intro j hj
      have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [PowerSeries.coeff_X_pow_mul']
      have hge : M - j ≤ m + M := by omega
      rw [if_pos hge]
      have hsub : m + M - (M - j) = m + j := by omega
      rw [hsub, coeff_aeval_thetaOp]
    rw [Finset.sum_congr rfl hterm]
    exact hrec m
  have hW_eq : W = ((PowerSeries.trunc M W : Polynomial ℂ) : ℂ⟦X⟧) := by
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hlt
    · rfl
    · exact hW_high n (Nat.le_of_not_lt hlt)
  have hsubstW : ∑ j ∈ range (M + 1), seriesE ^ (M - j) * Polynomial.aeval opT (P j) seriesC =
      evalExp ((PowerSeries.trunc M W).comp (Polynomial.X - 1)) := by
    have hs := congrArg (PowerSeries.subst seriesE) hW_eq
    have hlhs : W.subst seriesE =
        ∑ j ∈ range (M + 1), seriesE ^ (M - j) * Polynomial.aeval opT (P j) seriesC := by
      simp only [W]
      rw [← PowerSeries.coe_substAlgHom hasSubst_seriesE, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [PowerSeries.coe_substAlgHom hasSubst_seriesE,
        PowerSeries.subst_mul hasSubst_seriesE, PowerSeries.subst_pow hasSubst_seriesE,
        PowerSeries.subst_X hasSubst_seriesE, subst_aeval_thetaOp, subst_seriesA_seriesE]
    have hrhs : ((PowerSeries.trunc M W : Polynomial ℂ) : ℂ⟦X⟧).subst seriesE =
        evalExp ((PowerSeries.trunc M W).comp (Polynomial.X - 1)) := by
      rw [PowerSeries.subst_coe hasSubst_seriesE, evalExp, Polynomial.aeval_comp]
      congr 1
      simp [seriesE]
    rw [← hlhs, ← hrhs]
    exact hs
  let N : ℕ := (range (M + 1)).sup fun j => (P j).natDegree
  choose cMat hcMat_top hcMat_eq using opT_pow_repr
  let B : ℕ → Polynomial ℂ := fun i =>
    ∑ j ∈ range (M + 1), (Polynomial.X - 1) ^ (M - j) *
      ∑ k ∈ range (N + 1),
        if i ≤ k then Polynomial.C ((P j).coeff k) * Polynomial.X ^ (N - k) * cMat k i else 0
  let R : Polynomial ℂ := Polynomial.X ^ N * (PowerSeries.trunc M W).comp (Polynomial.X - 1)
  have hBN_ne : B N ≠ 0 := by
    have hBN_eq : B N = (Polynomial.X - 1) ^ N *
        ∑ j ∈ range (M + 1), Polynomial.C ((P j).coeff N) * (Polynomial.X - 1) ^ (M - j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single N]
      · rw [if_pos le_rfl, Nat.sub_self, pow_zero, mul_one, hcMat_top N]
        ring
      · intro k hk hne
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [if_neg (by omega)]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self N)))
    rw [hBN_eq]
    have hX1 : ((Polynomial.X - 1 : Polynomial ℂ) ^ N) ≠ 0 :=
      pow_ne_zero N (Polynomial.monic_X_sub_C 1).ne_zero
    apply mul_ne_zero hX1
    have hmax : ∃ j₁ ∈ range (M + 1), (P j₁).coeff N ≠ 0 := by
      by_cases hN0 : N = 0
      · refine ⟨j₀, hj₀, ?_⟩
        rw [hN0]
        intro h0
        apply hPj₀
        have hdeg : (P j₀).natDegree = 0 := by
          have := Finset.le_sup (f := fun j => (P j).natDegree) hj₀
          omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, map_zero]
      · have hne_range : (range (M + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
        obtain ⟨j₁, hj₁, hj₁_eq⟩ := Finset.exists_mem_eq_sup (range (M + 1)) hne_range
          (fun j => (P j).natDegree)
        refine ⟨j₁, hj₁, ?_⟩
        have hdeg : (P j₁).natDegree = N := hj₁_eq.symm
        have hPj₁ : P j₁ ≠ 0 := by
          intro h0
          rw [h0, Polynomial.natDegree_zero] at hdeg
          exact hN0 hdeg.symm
        rw [← hdeg]
        exact Polynomial.leadingCoeff_ne_zero.mpr hPj₁
    rcases hmax with ⟨j₁, hj₁, hPj₁⟩
    intro hsum0
    have hcomp := congrArg (fun q : Polynomial ℂ => q.comp (Polynomial.X + 1)) hsum0
    rw [Polynomial.zero_comp, Polynomial.sum_comp] at hcomp
    have hsimp : ∑ j ∈ range (M + 1),
        (Polynomial.C ((P j).coeff N) * (Polynomial.X - 1) ^ (M - j)).comp (Polynomial.X + 1) =
        ∑ j ∈ range (M + 1), Polynomial.C ((P j).coeff N) * Polynomial.X ^ (M - j) := by
      apply Finset.sum_congr rfl
      intro j _
      simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.one_comp]
    rw [hsimp] at hcomp
    have hc := congrArg (fun q : Polynomial ℂ => q.coeff (M - j₁)) hcomp
    rw [Polynomial.coeff_zero, Polynomial.finset_sum_coeff] at hc
    have hsingle : ∑ j ∈ range (M + 1),
        (Polynomial.C ((P j).coeff N) * Polynomial.X ^ (M - j)).coeff (M - j₁) =
        (P j₁).coeff N := by
      rw [Finset.sum_eq_single j₁]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro j hj hne
        have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hj₁M : j₁ ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
      · intro hnot
        exact False.elim (hnot hj₁)
    rw [hsingle] at hc
    exact hPj₁ hc
  have hEq : ∑ i ∈ range (N + 1), evalExp (B i) * (d⁄dX ℂ)^[i] seriesC = evalExp R := by
    have hmul := congrArg (fun x => PowerSeries.exp ℂ ^ N * x) hsubstW
    rw [Finset.mul_sum] at hmul
    have hrhs : PowerSeries.exp ℂ ^ N * evalExp ((PowerSeries.trunc M W).comp (Polynomial.X - 1)) =
        evalExp R := by
      simp only [R, evalExp_mul, evalExp_pow, evalExp_X]
    rw [hrhs] at hmul
    rw [← hmul]
    have hinner : ∀ j ∈ range (M + 1),
        PowerSeries.exp ℂ ^ N * (seriesE ^ (M - j) * Polynomial.aeval opT (P j) seriesC) =
        ∑ i ∈ range (N + 1),
          evalExp ((Polynomial.X - 1) ^ (M - j) * ∑ k ∈ range (N + 1),
            if i ≤ k then Polynomial.C ((P j).coeff k) * Polynomial.X ^ (N - k) * cMat k i else 0) *
          (d⁄dX ℂ)^[i] seriesC := by
      intro j hj
      have hPjN : (P j).natDegree ≤ N := Finset.le_sup (f := fun j => (P j).natDegree) hj
      have hPj_sum : P j = ∑ k ∈ range (N + 1), Polynomial.monomial k ((P j).coeff k) := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (P j)]
        have hsub : ∑ k ∈ range ((P j).natDegree + 1), Polynomial.C ((P j).coeff k) * Polynomial.X ^ k =
            ∑ k ∈ range (N + 1), Polynomial.C ((P j).coeff k) * Polynomial.X ^ k := by
          apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hPjN))
          intro k hk1 hk2
          simp only [Finset.mem_range] at hk1 hk2
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
        rw [hsub]
        apply Finset.sum_congr rfl
        intro k _
        rw [Polynomial.C_mul_X_pow_eq_monomial]
      conv_lhs => rw [hPj_sum]
      rw [map_sum, LinearMap.sum_apply, Finset.mul_sum, Finset.mul_sum]
      have hE : seriesE ^ (M - j) = evalExp ((Polynomial.X - 1) ^ (M - j)) := by
        simp [seriesE, evalExp_pow, evalExp_sub, evalExp_X, evalExp_one]
      have hk_term : ∀ k ∈ range (N + 1),
          PowerSeries.exp ℂ ^ N *
            (seriesE ^ (M - j) * (Polynomial.aeval opT (Polynomial.monomial k ((P j).coeff k))) seriesC) =
          ∑ i ∈ range (N + 1),
            evalExp ((Polynomial.X - 1) ^ (M - j) *
              (if i ≤ k then Polynomial.C ((P j).coeff k) * Polynomial.X ^ (N - k) * cMat k i else 0)) *
            (d⁄dX ℂ)^[i] seriesC := by
        intro k hk
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Polynomial.aeval_monomial, ← Algebra.smul_def, LinearMap.smul_apply, Algebra.smul_def]
        have hpow : PowerSeries.exp ℂ ^ N = PowerSeries.exp ℂ ^ (N - k) * PowerSeries.exp ℂ ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkN]
        have hrearr : PowerSeries.exp ℂ ^ N * (seriesE ^ (M - j) *
              ((algebraMap ℂ ℂ⟦X⟧) ((P j).coeff k) * (opT ^ k) seriesC)) =
            evalExp ((Polynomial.X - 1) ^ (M - j) *
              (Polynomial.C ((P j).coeff k) * Polynomial.X ^ (N - k))) *
              (PowerSeries.exp ℂ ^ k * (opT ^ k) seriesC) := by
          rw [hpow, hE]
          simp only [evalExp_mul, evalExp_C, evalExp_pow, evalExp_X]
          change PowerSeries.exp ℂ ^ (N - k) * PowerSeries.exp ℂ ^ k *
            (evalExp (Polynomial.X - 1) ^ (M - j) *
              (PowerSeries.C ((P j).coeff k) * (opT ^ k) seriesC)) = _
          ring
        rw [hrearr, hcMat_eq k seriesC, Finset.mul_sum]
        have hpad : ∑ i ∈ range (k + 1),
            evalExp ((Polynomial.X - 1) ^ (M - j) *
              (Polynomial.C ((P j).coeff k) * Polynomial.X ^ (N - k))) *
              (evalExp (cMat k i) * (d⁄dX ℂ)^[i] seriesC) =
            ∑ i ∈ range (N + 1),
              evalExp ((Polynomial.X - 1) ^ (M - j) *
                (if i ≤ k then Polynomial.C ((P j).coeff k) * Polynomial.X ^ (N - k) * cMat k i else 0)) *
              (d⁄dX ℂ)^[i] seriesC := by
          symm
          rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkN))]
          · apply Finset.sum_congr rfl
            intro i hi
            rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
            simp only [evalExp_mul]
            ring
          · intro i _ hi2
            have hgt : ¬ i ≤ k := fun hle => hi2 (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
            rw [if_neg hgt, mul_zero, evalExp_zero, zero_mul]
        exact hpad
      rw [Finset.sum_congr rfl hk_term, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, evalExp_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [B, evalExp_sum, Finset.sum_mul]
  exact kill_exp_rhs (R.natDegree + 1) N B R hBN_ne
    (fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hk)) hEq

/-! ### Section 5: Bessel ODE for C(t) and reduction to U(t, e^t) C + V(t, e^t) C' = 0 -/

lemma ode_seriesC :
    PowerSeries.X * (d⁄dX ℂ)^[2] seriesC + 2 * d⁄dX ℂ seriesC - seriesC = 0 := by
  ext n
  rw [map_sub, map_add, map_zero,
    show ((2 : ℂ⟦X⟧) * d⁄dX ℂ seriesC) = (2 : ℂ) • d⁄dX ℂ seriesC by rw [Algebra.smul_def, map_ofNat],
    map_smul, smul_eq_mul, PowerSeries.coeff_derivative]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, seriesC, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    norm_num
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_iterate_derivative]
    simp only [seriesC, PowerSeries.coeff_mk, Nat.ascFactorial_succ, Nat.ascFactorial_zero,
      Nat.factorial_succ]
    have h1 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h3 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
    have h4 : ((n + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 2))
    push_cast at h2 h3 h4 ⊢
    have h3' : (2 : ℂ) + (n : ℂ) ≠ 0 := by rw [add_comm]; exact h3
    have h4' : (3 : ℂ) + (n : ℂ) ≠ 0 := by rw [add_comm]; exact h4
    field_simp [h1, h2, h3, h4, h3', h4']
    linear_combination ((2 : ℂ) + (n : ℂ))⁻¹ * mul_inv_cancel₀ h4'

noncomputable def alphaBeta : ℕ → Polynomial ℂ × Polynomial ℂ
  | 0 => (1, 0)
  | i + 1 =>
    let (a, b) := alphaBeta i
    (Polynomial.X * Polynomial.derivative a - Polynomial.C (i : ℂ) * a + b,
     Polynomial.X * Polynomial.derivative b - Polynomial.C ((i + 2 : ℕ) : ℂ) * b + Polynomial.X * a)

noncomputable def alphaPoly (i : ℕ) : Polynomial ℂ := (alphaBeta i).1
noncomputable def betaPoly (i : ℕ) : Polynomial ℂ := (alphaBeta i).2

lemma seriesC_iter_deriv (i : ℕ) :
    PowerSeries.X ^ i * (d⁄dX ℂ)^[i] seriesC =
      (alphaPoly i : ℂ⟦X⟧) * seriesC + (betaPoly i : ℂ⟦X⟧) * d⁄dX ℂ seriesC := by
  induction i with
  | zero =>
    simp [alphaPoly, betaPoly, alphaBeta]
  | succ i ih =>
    have hd := congrArg (d⁄dX ℂ) ih
    rw [Derivation.leibniz, map_add, Derivation.leibniz, Derivation.leibniz] at hd
    rw [PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one] at hd
    rw [PowerSeries.derivative_coe, PowerSeries.derivative_coe] at hd
    simp only [smul_eq_mul] at hd
    have hmul := congrArg (fun x => PowerSeries.X * x) hd
    have hXi : PowerSeries.X * (((d⁄dX ℂ)^[i] seriesC) * ((i : ℂ⟦X⟧) * PowerSeries.X ^ (i - 1))) =
        (i : ℂ⟦X⟧) * (PowerSeries.X ^ i * (d⁄dX ℂ)^[i] seriesC) := by
      cases i with
      | zero => simp
      | succ i =>
        rw [Nat.add_sub_cancel, pow_succ']
        ring
    have hC2 : PowerSeries.X * d⁄dX ℂ (d⁄dX ℂ seriesC) = seriesC - 2 * d⁄dX ℂ seriesC := by
      have h := ode_seriesC
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at h
      exact eq_sub_of_add_eq (sub_eq_zero.mp h)
    rw [mul_add, hXi, ih] at hmul
    rw [← Function.iterate_succ_apply' (d⁄dX ℂ) i seriesC] at hmul
    have hlhs : PowerSeries.X * (PowerSeries.X ^ i * (d⁄dX ℂ)^[i + 1] seriesC) =
        PowerSeries.X ^ (i + 1) * (d⁄dX ℂ)^[i + 1] seriesC := by
      rw [pow_succ']
      ring
    rw [hlhs] at hmul
    have hrhs_C2 : PowerSeries.X * ((betaPoly i : ℂ⟦X⟧) * d⁄dX ℂ (d⁄dX ℂ seriesC)) =
        (betaPoly i : ℂ⟦X⟧) * (seriesC - 2 * d⁄dX ℂ seriesC) := by
      rw [← hC2]
      ring
    simp only [alphaPoly, betaPoly] at hmul hrhs_C2
    simp only [alphaPoly, betaPoly, alphaBeta, Polynomial.coe_add, Polynomial.coe_sub,
      Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_C]
    have hC_i : PowerSeries.C (i : ℂ) = (i : ℂ⟦X⟧) := by simp
    have hC_i2 : PowerSeries.C ((i + 2 : ℕ) : ℂ) = ((i : ℂ⟦X⟧) + 2) := by
      rw [Nat.cast_add, map_add, map_natCast, Nat.cast_ofNat, map_ofNat]
    rw [hC_i, hC_i2]
    linear_combination hmul + hrhs_C2

/-! ### Section 6: Bivariate polynomials ℂ[X][Y], derivation, and algebraic independence of t and e^t -/

noncomputable def evalXY : Polynomial (Polynomial ℂ) →+* ℂ⟦X⟧ :=
  Polynomial.eval₂RingHom (Polynomial.coeToPowerSeries.ringHom) (PowerSeries.exp ℂ)

lemma evalXY_C (p : Polynomial ℂ) : evalXY (Polynomial.C p) = (p : ℂ⟦X⟧) := by
  simp [evalXY]

lemma evalXY_X : evalXY Polynomial.X = PowerSeries.exp ℂ := by
  simp [evalXY]

lemma evalXY_map_C (q : Polynomial ℂ) :
    evalXY (Polynomial.map Polynomial.C q) = evalExp q := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [Polynomial.map_add, map_add, hp, hr, evalExp_add]
  | monomial k c =>
    rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      evalXY_C, evalXY_X, evalExp, Polynomial.aeval_monomial, Polynomial.coe_C]
    rfl

noncomputable def derivXY (P : Polynomial (Polynomial ℂ)) : Polynomial (Polynomial ℂ) :=
  ∑ k ∈ range (P.natDegree + 1),
    Polynomial.monomial k (Polynomial.derivative (P.coeff k) + Polynomial.C (k : ℂ) * P.coeff k)

lemma coeff_derivXY (P : Polynomial (Polynomial ℂ)) (k : ℕ) :
    (derivXY P).coeff k = Polynomial.derivative (P.coeff k) + Polynomial.C (k : ℂ) * P.coeff k := by
  simp only [derivXY, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
  by_cases hk : k ≤ P.natDegree
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hne
      rw [if_neg hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  · rw [Finset.sum_eq_zero]
    · have h0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le hk)
      rw [h0, map_zero, mul_zero, add_zero]
    · intro m hm
      have hm' : m ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [if_neg (by omega)]

lemma derivXY_zero : derivXY 0 = 0 := by
  ext k
  simp [coeff_derivXY]

lemma natDegree_derivXY_le (P : Polynomial (Polynomial ℂ)) :
    (derivXY P).natDegree ≤ P.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_derivXY, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero, mul_zero, add_zero]

lemma derivative_evalXY (P : Polynomial (Polynomial ℂ)) :
    d⁄dX ℂ (evalXY P) = evalXY (derivXY P) := by
  have hP : P = ∑ k ∈ range (P.natDegree + 1), Polynomial.monomial k (P.coeff k) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.C_mul_X_pow_eq_monomial]
  conv_lhs => rw [hP]
  rw [map_sum, map_sum, derivXY, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, evalXY_C, evalXY_X, Derivation.leibniz,
    PowerSeries.derivative_coe, PowerSeries.derivative_pow, PowerSeries.derivative_exp,
    smul_eq_mul, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C]
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel]
    have hC : PowerSeries.C ((k + 1 : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ⟦X⟧) := by simp
    rw [hC, pow_succ]
    ring

lemma deriv_add_nat_mul_ne_zero {p : Polynomial ℂ} (hp : p ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    Polynomial.derivative p + Polynomial.C (k : ℂ) * p ≠ 0 := by
  intro h0
  have hc := congrArg (fun q : Polynomial ℂ => q.coeff p.natDegree) h0
  rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul] at hc
  have hdp : (Polynomial.derivative p).coeff p.natDegree = 0 := by
    by_cases hdeg : p.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.derivative_C, Polynomial.coeff_zero]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_lt (Polynomial.natDegree_derivative_le p) (Nat.pred_lt hdeg)
  rw [hdp, zero_add] at hc
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero hkC (Polynomial.leadingCoeff_ne_zero.mpr hp) hc

lemma coeff_iterate_derivXY_zero (r : ℕ) (P : Polynomial (Polynomial ℂ)) :
    (derivXY^[r] P).coeff 0 = Polynomial.derivative^[r] (P.coeff 0) := by
  induction r generalizing P with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, coeff_derivXY]
    simp

lemma coeff_iterate_derivXY_ne_zero (r k : ℕ) (hk : 1 ≤ k) (P : Polynomial (Polynomial ℂ))
    (hPk : P.coeff k ≠ 0) : (derivXY^[r] P).coeff k ≠ 0 := by
  induction r generalizing P with
  | zero => simpa using hPk
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    rw [coeff_derivXY]
    exact deriv_add_nat_mul_ne_zero hPk hk

lemma natDegree_iterate_derivXY_le (r : ℕ) (P : Polynomial (Polynomial ℂ)) :
    (derivXY^[r] P).natDegree ≤ P.natDegree := by
  induction r generalizing P with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    exact le_trans (ih _) (natDegree_derivXY_le P)

lemma iterate_derivative_evalXY (r : ℕ) (P : Polynomial (Polynomial ℂ)) :
    (d⁄dX ℂ)^[r] (evalXY P) = evalXY (derivXY^[r] P) := by
  induction r generalizing P with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_evalXY, ih]

lemma evalXY_eq_zero_imp (P : Polynomial (Polynomial ℂ)) (h : evalXY P = 0) : P = 0 := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_contra hPne
    cases n with
    | zero =>
      have hP : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn
      rw [hP, evalXY_C] at h
      have h0 : P.coeff 0 = 0 := by
        ext k
        have := congrArg (PowerSeries.coeff k) h
        simpa [Polynomial.coeff_coe] using this
      rw [h0, map_zero] at hP
      exact hPne hP
    | succ n =>
      let r : ℕ := (P.coeff 0).natDegree + 1
      let Q : Polynomial (Polynomial ℂ) := derivXY^[r] P
      have hQeval : evalXY Q = 0 := by
        rw [← iterate_derivative_evalXY, h]
        clear * -
        induction r with
        | zero => rfl
        | succ r ih => rw [Function.iterate_succ_apply', ih, map_zero]
      have hQ0 : Q.coeff 0 = 0 := by
        rw [coeff_iterate_derivXY_zero]
        have hdeg : ∀ m (p : Polynomial ℂ), p.natDegree < m → Polynomial.derivative^[m] p = 0 := by
          intro m
          induction m with
          | zero => intro p hp; exact False.elim (Nat.not_lt_zero _ hp)
          | succ m ihm =>
            intro p hp
            rw [Function.iterate_succ_apply]
            by_cases hp0 : p.natDegree = 0
            · rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, Polynomial.derivative_C]
              clear * -
              induction m with
              | zero => rfl
              | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
            · apply ihm
              exact lt_of_le_of_lt (Polynomial.natDegree_derivative_le p) (by omega)
        exact hdeg r (P.coeff 0) (Nat.lt_succ_self _)
      have hQtop : Q.coeff (n + 1) ≠ 0 := by
        apply coeff_iterate_derivXY_ne_zero r (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
        rw [← hn]
        exact Polynomial.leadingCoeff_ne_zero.mpr hPne
      have hQne : Q ≠ 0 := fun h0 => hQtop (by rw [h0, Polynomial.coeff_zero])
      have hQdeg_le : Q.natDegree ≤ n + 1 := by
        rw [← hn]
        exact natDegree_iterate_derivXY_le r P
      have hQdeg : Q.natDegree = n + 1 :=
        le_antisymm hQdeg_le (Polynomial.le_natDegree_of_ne_zero hQtop)
      let Q₁ : Polynomial (Polynomial ℂ) := Q.divX
      have hQ_eq : Q = Polynomial.X * Q₁ := by
        have := Polynomial.X_mul_divX_add Q
        rw [hQ0, map_zero, add_zero] at this
        exact this.symm
      have hQ₁_ne : Q₁ ≠ 0 := fun h0 => hQne (by rw [hQ_eq, h0, mul_zero])
      have hQ₁_eval : evalXY Q₁ = 0 := by
        rw [hQ_eq, map_mul, evalXY_X] at hQeval
        have hexp_ne : PowerSeries.exp ℂ ≠ 0 := by
          intro h0
          have := congrArg PowerSeries.constantCoeff h0
          simp [PowerSeries.constantCoeff_exp] at this
        exact (mul_eq_zero.mp hQeval).resolve_left hexp_ne
      have hQ₁_deg : Q₁.natDegree < n + 1 := by
        have h1 : Q.natDegree = Q₁.natDegree + 1 := by
          rw [hQ_eq, Polynomial.natDegree_X_mul hQ₁_ne]
        omega
      exact hQ₁_ne (ih Q₁.natDegree hQ₁_deg Q₁ hQ₁_eval rfl)

/-! ### Section 7: Final contradiction via determinant W_det in ℂ[X][Y] -/

lemma no_const_ode_for_seriesC (D : ℕ) (c : ℕ → ℂ) (hc : ∃ i ∈ range (D + 1), c i ≠ 0) :
    ∑ i ∈ range (D + 1), PowerSeries.C (c i) * (d⁄dX ℂ)^[i] seriesC ≠ 0 := by
  intro hzero
  have hS_ne : (Finset.filter (fun i => c i ≠ 0) (range (D + 1))).Nonempty := by
    rcases hc with ⟨i, hi, hci⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  let i₀ := (Finset.filter (fun i => c i ≠ 0) (range (D + 1))).min' hS_ne
  have hi₀_mem : i₀ ∈ Finset.filter (fun i => c i ≠ 0) (range (D + 1)) := Finset.min'_mem _ hS_ne
  have hi₀_range : i₀ ∈ range (D + 1) := (Finset.mem_filter.mp hi₀_mem).1
  have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hi₀_le : i₀ ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀_range)
  have hi₀_min : ∀ i ∈ range (D + 1), i < i₀ → c i = 0 := by
    intro i hi hlt
    by_contra hne
    have hle : i₀ ≤ i := Finset.min'_le (Finset.filter (fun i => c i ≠ 0) (range (D + 1))) i
      (Finset.mem_filter.mpr ⟨hi, hne⟩)
    omega
  let R : Polynomial ℂ := ∑ i ∈ range (D + 1), Polynomial.C (c i) * ascPoly (i + 2) (D - i)
  have hR_ne : R ≠ 0 := by
    intro hR0
    have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff (D - i₀)) hR0
    rw [Polynomial.coeff_zero] at hcoeff
    simp only [R, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul] at hcoeff
    have hsum : ∑ i ∈ range (D + 1), c i * (ascPoly (i + 2) (D - i)).coeff (D - i₀) = c i₀ := by
      rw [Finset.sum_eq_single i₀]
      · rw [coeff_ascPoly_self, mul_one]
      · intro i hi hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [hi₀_min i hi hlt, zero_mul]
        · have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hdeg : (ascPoly (i + 2) (D - i)).natDegree < D - i₀ := by
            rw [natDegree_ascPoly]
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
      · intro hnot
        exact False.elim (hnot hi₀_range)
    rw [hsum] at hcoeff
    exact hci₀ hcoeff
  have hR_root : ∀ n : ℕ, R.eval (n : ℂ) = 0 := by
    intro n
    have hn := congrArg (PowerSeries.coeff n) hzero
    rw [map_zero, map_sum] at hn
    have hfac_ne : ((n.factorial * (n + D + 1).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    have hmul := congrArg (fun x : ℂ => ((n.factorial * (n + D + 1).factorial : ℕ) : ℂ) * x) hn
    rw [mul_zero, Finset.mul_sum] at hmul
    rw [← hmul]
    simp only [R, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, eval_ascPoly]
    apply Finset.sum_congr rfl
    intro i hi
    have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_iterate_derivative, seriesC, PowerSeries.coeff_mk]
    have hfac1 : (n + i).factorial = n.factorial * (n + 1).ascFactorial i := factorial_add_eq n i
    have hfac2 : (n + D + 1).factorial = (n + i + 1).factorial * (n + (i + 2)).ascFactorial (D - i) := by
      have hsub : D = i + (D - i) := (Nat.add_sub_of_le hiD).symm
      generalize hk : D - i = k
      rw [hk] at hsub
      rw [hsub]
      clear hsub hk hiD hi hmul hn
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : n + (i + (k + 1)) + 1 = (n + (i + k) + 1) + 1 := by omega
        rw [h1, Nat.factorial_succ, ih, Nat.ascFactorial_succ]
        have h2 : n + (i + 2) + k = n + (i + k) + 1 + 1 := by omega
        rw [h2]
        ring
    have hfac1C : (((n + i).factorial : ℕ) : ℂ) = (n.factorial : ℂ) * (((n + 1).ascFactorial i : ℕ) : ℂ) := by
      exact_mod_cast hfac1
    have hfac2C : (((n + D + 1).factorial : ℕ) : ℂ) =
        (((n + i + 1).factorial : ℕ) : ℂ) * (((n + (i + 2)).ascFactorial (D - i) : ℕ) : ℂ) := by
      exact_mod_cast hfac2
    have hni_ne : (((n + i).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hni1_ne : (((n + i + 1).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnf_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    rw [hfac2C]
    have hcalc : (n.factorial : ℂ) * (((n + i + 1).factorial : ℂ) * ((n + (i + 2)).ascFactorial (D - i) : ℂ)) *
        (c i * (((n + 1).ascFactorial i : ℂ) * (((n + i).factorial : ℂ) * ((n + i + 1).factorial : ℂ))⁻¹)) =
        c i * ((n + (i + 2)).ascFactorial (D - i) : ℂ) := by
      rw [hfac1C] at hni_ne ⊢
      have hasc_ne : (((n + 1).ascFactorial i : ℕ) : ℂ) ≠ 0 := (mul_ne_zero_iff.mp hni_ne).2
      field_simp [hnf_ne, hasc_ne, hni1_ne]
    exact hcalc.symm
  have hcard : ∀ N : ℕ, N ≤ R.roots.card := by
    intro N
    have hsub : (range N).image (Nat.cast : ℕ → ℂ) ⊆ R.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne]
      exact hR_root n
    calc N = (range N).card := (Finset.card_range N).symm
      _ = ((range N).image (Nat.cast : ℕ → ℂ)).card :=
          (Finset.card_image_of_injective _ Nat.cast_injective).symm
      _ ≤ R.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
  have := hcard (R.roots.card + 1)
  omega

lemma coeff_sq_two_mul_natDegree {R : Type*} [CommRing R] [IsDomain R] (p : Polynomial R) :
    (p ^ 2).coeff (2 * p.natDegree) = (p.coeff p.natDegree) ^ 2 := by
  rw [← Polynomial.natDegree_pow, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_pow]
  rfl

lemma det_poly_ne_zero (U V : Polynomial (Polynomial ℂ)) (hUV : U ≠ 0 ∨ V ≠ 0) :
    Polynomial.C Polynomial.X * U ^ 2 - V ^ 2 +
      Polynomial.C Polynomial.X * (U * derivXY V - derivXY U * V) - 2 * U * V ≠ 0 := by
  intro hW
  by_cases hU0 : U = 0
  · have hV0 : V ≠ 0 := hUV.resolve_left (not_not.mpr hU0)
    rw [hU0, derivXY_zero] at hW
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub,
      zero_mul, sub_zero, add_zero, neg_eq_zero, sq_eq_zero_iff] at hW
    exact hV0 hW
  · by_cases hV0 : V = 0
    · rw [hV0, derivXY_zero] at hW
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero,
        add_zero] at hW
      have hCX : (Polynomial.C Polynomial.X : Polynomial (Polynomial ℂ)) ≠ 0 := by
        simp [Polynomial.X_ne_zero]
      exact mul_ne_zero hCX (pow_ne_zero 2 hU0) hW
    · set m := U.natDegree
      set k := V.natDegree
      have hCX_deg : (Polynomial.C Polynomial.X : Polynomial (Polynomial ℂ)).natDegree = 0 :=
        Polynomial.natDegree_C _
      have hdeg_dU : (derivXY U).natDegree ≤ m := natDegree_derivXY_le U
      have hdeg_dV : (derivXY V).natDegree ≤ k := natDegree_derivXY_le V
      have hdeg_cross : (Polynomial.C Polynomial.X * (U * derivXY V - derivXY U * V) - 2 * U * V).natDegree ≤ m + k := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · refine le_trans (Polynomial.natDegree_mul_le) ?_
          rw [hCX_deg, zero_add]
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
          · exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add_left hdeg_dV m)
          · exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add_right hdeg_dU k)
        · refine le_trans Polynomial.natDegree_mul_le ?_
          have h2U : (2 * U).natDegree ≤ m := by
            calc (2 * U).natDegree ≤ (2 : Polynomial (Polynomial ℂ)).natDegree + U.natDegree :=
                  Polynomial.natDegree_mul_le
              _ = m := by rw [← map_ofNat Polynomial.C 2, Polynomial.natDegree_C, zero_add]
          exact Nat.add_le_add_right h2U k
      rcases lt_trichotomy m k with hlt | heq | hgt
      · have hc := congrArg (fun q : Polynomial (Polynomial ℂ) => q.coeff (2 * k)) hW
        rw [Polynomial.coeff_zero] at hc
        have h1 : (Polynomial.C Polynomial.X * U ^ 2).coeff (2 * k) = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          calc (Polynomial.C Polynomial.X * U ^ 2).natDegree
              ≤ (Polynomial.C Polynomial.X : Polynomial (Polynomial ℂ)).natDegree + (U ^ 2).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 0 + 2 * m := Nat.add_le_add (le_of_eq hCX_deg) (Polynomial.natDegree_pow_le)
            _ < 2 * k := by omega
        have h2 : (Polynomial.C Polynomial.X * (U * derivXY V - derivXY U * V) - 2 * U * V).coeff (2 * k) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hrearr : (Polynomial.C Polynomial.X * U ^ 2 - V ^ 2 +
            Polynomial.C Polynomial.X * (U * derivXY V - derivXY U * V) - 2 * U * V).coeff (2 * k) =
            (Polynomial.C Polynomial.X * U ^ 2).coeff (2 * k) - (V ^ 2).coeff (2 * k) +
            (Polynomial.C Polynomial.X * (U * derivXY V - derivXY U * V) - 2 * U * V).coeff (2 * k) := by
          simp only [Polynomial.coeff_add, Polynomial.coeff_sub]
          ring
        rw [hrearr, h1, h2, zero_sub, add_zero, neg_eq_zero] at hc
        have hV2 : (V ^ 2).coeff (2 * k) = (V.coeff k) ^ 2 := coeff_sq_two_mul_natDegree V
        rw [hV2, sq_eq_zero_iff] at hc
        exact Polynomial.leadingCoeff_ne_zero.mpr hV0 hc
      · have hc := congrArg (fun q : Polynomial (Polynomial ℂ) => q.coeff (2 * m)) hW
        rw [Polynomial.coeff_zero] at hc
        set u := U.coeff m
        set v := V.coeff m
        have hu : u ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hU0
        have hv : v ≠ 0 := by
          have : V.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hV0
          rwa [← heq] at this
        have hcoeff_mul_top : ∀ A B : Polynomial (Polynomial ℂ),
            A.natDegree ≤ m → B.natDegree ≤ m → (A * B).coeff (2 * m) = A.coeff m * B.coeff m := by
          intro A B hA hB
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          rw [Finset.sum_eq_single m]
          · simp [show 2 * m - m = m by omega]
          · intro r hr hne
            rcases lt_or_gt_of_ne hne with hrlt | hrgt
            · have hB0 : B.coeff (2 * m - r) = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              rw [hB0, mul_zero]
            · have hA0 : A.coeff r = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              rw [hA0, zero_mul]
          · intro hnot
            exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
        have hU2 : (U ^ 2).coeff (2 * m) = u ^ 2 := by
          rw [sq, sq, hcoeff_mul_top U U le_rfl le_rfl]
        have hV2 : (V ^ 2).coeff (2 * m) = v ^ 2 := by
          rw [sq, sq, hcoeff_mul_top V V (le_of_eq heq.symm) (le_of_eq heq.symm)]
        have hUdV : (U * derivXY V).coeff (2 * m) = u * (Polynomial.derivative v + Polynomial.C (m : ℂ) * v) := by
          rw [hcoeff_mul_top U (derivXY V) le_rfl (by omega), coeff_derivXY]
        have hdUV : (derivXY U * V).coeff (2 * m) = (Polynomial.derivative u + Polynomial.C (m : ℂ) * u) * v := by
          rw [hcoeff_mul_top (derivXY U) V hdeg_dU (le_of_eq heq.symm), coeff_derivXY]
        have h2UV : (2 * U * V).coeff (2 * m) = 2 * u * v := by
          rw [show (2 : Polynomial (Polynomial ℂ)) * U * V = Polynomial.C 2 * (U * V) by
            rw [map_ofNat, mul_assoc]]
          rw [Polynomial.coeff_C_mul, hcoeff_mul_top U V le_rfl (le_of_eq heq.symm)]
          ring
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul] at hc
        rw [hU2, hV2, hUdV, hdUV, h2UV] at hc
        have hpoly : Polynomial.X * u ^ 2 - v ^ 2 +
            Polynomial.X * (u * Polynomial.derivative v - Polynomial.derivative u * v) - 2 * u * v = 0 := by
          linear_combination hc
        set a := u.natDegree
        set b := v.natDegree
        have hdeg_du : (Polynomial.derivative u).natDegree + 1 ≤ a ∨ Polynomial.derivative u = 0 := by
          by_cases ha : a = 0
          · right
            rw [Polynomial.eq_C_of_natDegree_eq_zero ha, Polynomial.derivative_C]
          · left
            have := Polynomial.natDegree_derivative_le (p := u)
            omega
        have hdeg_dv : (Polynomial.derivative v).natDegree + 1 ≤ b ∨ Polynomial.derivative v = 0 := by
          by_cases hb : b = 0
          · right
            rw [Polynomial.eq_C_of_natDegree_eq_zero hb, Polynomial.derivative_C]
          · left
            have := Polynomial.natDegree_derivative_le (p := v)
            omega
        have hdeg_Xudv : (Polynomial.X * (u * Polynomial.derivative v)).natDegree ≤ a + b := by
          rcases hdeg_dv with h1 | h0
          · calc (Polynomial.X * (u * Polynomial.derivative v)).natDegree
                ≤ Polynomial.X.natDegree + (u * Polynomial.derivative v).natDegree := Polynomial.natDegree_mul_le
              _ ≤ 1 + (a + (Polynomial.derivative v).natDegree) := by
                  rw [Polynomial.natDegree_X]
                  exact Nat.add_le_add_left Polynomial.natDegree_mul_le 1
              _ ≤ a + b := by omega
          · rw [h0, mul_zero, mul_zero, Polynomial.natDegree_zero]
            exact Nat.zero_le _
        have hdeg_Xduv : (Polynomial.X * (Polynomial.derivative u * v)).natDegree ≤ a + b := by
          rcases hdeg_du with h1 | h0
          · calc (Polynomial.X * (Polynomial.derivative u * v)).natDegree
                ≤ Polynomial.X.natDegree + (Polynomial.derivative u * v).natDegree := Polynomial.natDegree_mul_le
              _ ≤ 1 + ((Polynomial.derivative u).natDegree + b) := by
                  rw [Polynomial.natDegree_X]
                  exact Nat.add_le_add_left Polynomial.natDegree_mul_le 1
              _ ≤ a + b := by omega
          · rw [h0, zero_mul, mul_zero, Polynomial.natDegree_zero]
            exact Nat.zero_le _
        have hdeg_2uv : (2 * u * v).natDegree ≤ a + b := by
          calc (2 * u * v).natDegree ≤ (2 * u).natDegree + v.natDegree := Polynomial.natDegree_mul_le
            _ ≤ ((2 : Polynomial ℂ).natDegree + u.natDegree) + b := Nat.add_le_add_right Polynomial.natDegree_mul_le b
            _ = a + b := by rw [← map_ofNat Polynomial.C 2, Polynomial.natDegree_C, zero_add]
        have hdeg_low : (Polynomial.X * (u * Polynomial.derivative v - Polynomial.derivative u * v) - 2 * u * v).natDegree ≤ a + b := by
          rw [mul_sub]
          exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le
            (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_Xudv hdeg_Xduv)) hdeg_2uv)
        by_cases hab : b ≤ a
        · have hc2 := congrArg (fun q : Polynomial ℂ => q.coeff (2 * a + 1)) hpoly
          rw [Polynomial.coeff_zero] at hc2
          have h1 : (v ^ 2).coeff (2 * a + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt Polynomial.natDegree_pow_le (by omega))
          have h2 : (Polynomial.X * (u * Polynomial.derivative v - Polynomial.derivative u * v) - 2 * u * v).coeff (2 * a + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hrearr : (Polynomial.X * u ^ 2 - v ^ 2 +
              Polynomial.X * (u * Polynomial.derivative v - Polynomial.derivative u * v) - 2 * u * v).coeff (2 * a + 1) =
              (Polynomial.X * u ^ 2).coeff (2 * a + 1) - (v ^ 2).coeff (2 * a + 1) +
              (Polynomial.X * (u * Polynomial.derivative v - Polynomial.derivative u * v) - 2 * u * v).coeff (2 * a + 1) := by
            simp only [Polynomial.coeff_add, Polynomial.coeff_sub]
            ring
          rw [hrearr, h1, h2, sub_zero, add_zero, Polynomial.coeff_X_mul,
            coeff_sq_two_mul_natDegree u, sq_eq_zero_iff] at hc2
          exact Polynomial.leadingCoeff_ne_zero.mpr hu hc2
        · have hc2 := congrArg (fun q : Polynomial ℂ => q.coeff (2 * b)) hpoly
          rw [Polynomial.coeff_zero] at hc2
          have h1 : (Polynomial.X * u ^ 2).coeff (2 * b) = 0 := by
            apply Polynomial.coeff_eq_zero_of_natDegree_lt
            calc (Polynomial.X * u ^ 2).natDegree
                ≤ Polynomial.X.natDegree + (u ^ 2).natDegree := Polynomial.natDegree_mul_le
              _ ≤ 1 + 2 * a := Nat.add_le_add (by rw [Polynomial.natDegree_X]) Polynomial.natDegree_pow_le
              _ < 2 * b := by omega
          have h2 : (Polynomial.X * (u * Polynomial.derivative v - Polynomial.derivative u * v) - 2 * u * v).coeff (2 * b) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hrearr : (Polynomial.X * u ^ 2 - v ^ 2 +
              Polynomial.X * (u * Polynomial.derivative v - Polynomial.derivative u * v) - 2 * u * v).coeff (2 * b) =
              (Polynomial.X * u ^ 2).coeff (2 * b) - (v ^ 2).coeff (2 * b) +
              (Polynomial.X * (u * Polynomial.derivative v - Polynomial.derivative u * v) - 2 * u * v).coeff (2 * b) := by
            simp only [Polynomial.coeff_add, Polynomial.coeff_sub]
            ring
          rw [hrearr, h1, h2, zero_sub, add_zero, neg_eq_zero,
            coeff_sq_two_mul_natDegree v, sq_eq_zero_iff] at hc2
          exact Polynomial.leadingCoeff_ne_zero.mpr hv hc2
      · have hc := congrArg (fun q : Polynomial (Polynomial ℂ) => q.coeff (2 * m)) hW
        rw [Polynomial.coeff_zero] at hc
        have h1 : (V ^ 2).coeff (2 * m) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt Polynomial.natDegree_pow_le (by omega))
        have h2 : (Polynomial.C Polynomial.X * (U * derivXY V - derivXY U * V) - 2 * U * V).coeff (2 * m) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hrearr : (Polynomial.C Polynomial.X * U ^ 2 - V ^ 2 +
            Polynomial.C Polynomial.X * (U * derivXY V - derivXY U * V) - 2 * U * V).coeff (2 * m) =
            (Polynomial.C Polynomial.X * U ^ 2).coeff (2 * m) - (V ^ 2).coeff (2 * m) +
            (Polynomial.C Polynomial.X * (U * derivXY V - derivXY U * V) - 2 * U * V).coeff (2 * m) := by
          simp only [Polynomial.coeff_add, Polynomial.coeff_sub]
          ring
        rw [hrearr, h1, h2, sub_zero, add_zero, Polynomial.coeff_C_mul,
          coeff_sq_two_mul_natDegree U] at hc
        have hX_ne : (Polynomial.X : Polynomial ℂ) ≠ 0 := Polynomial.X_ne_zero
        exact mul_ne_zero hX_ne (pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hU0)) hc

theorem not_complexDFinite_q1 : ¬ ComplexDFinite (complexSpecializedSeries 1 q1) := by
  intro h
  rcases exp_ode_of_complexDFinite h with ⟨D, Q, hQD, hode⟩
  let U : Polynomial (Polynomial ℂ) :=
    ∑ i ∈ range (D + 1), Polynomial.map Polynomial.C (Q i) *
      Polynomial.C (Polynomial.X ^ (D - i) * alphaPoly i)
  let V : Polynomial (Polynomial ℂ) :=
    ∑ i ∈ range (D + 1), Polynomial.map Polynomial.C (Q i) *
      Polynomial.C (Polynomial.X ^ (D - i) * betaPoly i)
  have hUV_eq : evalXY U * seriesC + evalXY V * d⁄dX ℂ seriesC = 0 := by
    have hmul := congrArg (fun x => PowerSeries.X ^ D * x) hode
    rw [mul_zero, Finset.mul_sum] at hmul
    rw [← hmul]
    simp only [U, V, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [map_mul, evalXY_map_C, evalXY_C, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
    have hpow : (PowerSeries.X : ℂ⟦X⟧) ^ D = (PowerSeries.X : ℂ⟦X⟧) ^ (D - i) * (PowerSeries.X : ℂ⟦X⟧) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hiD]
    rw [hpow]
    have hC := seriesC_iter_deriv i
    linear_combination -evalExp (Q i) * PowerSeries.X ^ (D - i) * hC
  have hUV_ne : U ≠ 0 ∨ V ≠ 0 := by
    by_contra hboth
    push_neg at hboth
    rcases hboth with ⟨hU0, hV0⟩
    let M_Y : ℕ := (range (D + 1)).sup fun i => (Q i).natDegree
    have hc_ne : ∃ i ∈ range (D + 1), (Q i).coeff M_Y ≠ 0 := by
      by_cases hM0 : M_Y = 0
      · refine ⟨D, Finset.mem_range.mpr (Nat.lt_succ_self D), ?_⟩
        rw [hM0]
        intro h0
        apply hQD
        have hdeg : (Q D).natDegree = 0 := by
          have hle : (Q D).natDegree ≤ M_Y :=
            Finset.le_sup (f := fun i => (Q i).natDegree) (Finset.mem_range.mpr (Nat.lt_succ_self D))
          omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, map_zero]
      · have hne_range : (range (D + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos D)⟩
        obtain ⟨i₁, hi₁, hi₁_eq⟩ := Finset.exists_mem_eq_sup (range (D + 1)) hne_range
          (fun i => (Q i).natDegree)
        refine ⟨i₁, hi₁, ?_⟩
        have hdeg : (Q i₁).natDegree = M_Y := hi₁_eq.symm
        have hQi₁ : Q i₁ ≠ 0 := by
          intro h0
          rw [h0, Polynomial.natDegree_zero] at hdeg
          exact hM0 hdeg.symm
        rw [← hdeg]
        exact Polynomial.leadingCoeff_ne_zero.mpr hQi₁
    have hUcoeff : ∑ i ∈ range (D + 1),
        Polynomial.C ((Q i).coeff M_Y) * (Polynomial.X ^ (D - i) * alphaPoly i) = 0 := by
      have hc := congrArg (fun P : Polynomial (Polynomial ℂ) => P.coeff M_Y) hU0
      rw [Polynomial.coeff_zero] at hc
      simp only [U, Polynomial.finset_sum_coeff, Polynomial.coeff_mul_C, Polynomial.coeff_map] at hc
      exact hc
    have hVcoeff : ∑ i ∈ range (D + 1),
        Polynomial.C ((Q i).coeff M_Y) * (Polynomial.X ^ (D - i) * betaPoly i) = 0 := by
      have hc := congrArg (fun P : Polynomial (Polynomial ℂ) => P.coeff M_Y) hV0
      rw [Polynomial.coeff_zero] at hc
      simp only [V, Polynomial.finset_sum_coeff, Polynomial.coeff_mul_C, Polynomial.coeff_map] at hc
      exact hc
    have hconst_ode : PowerSeries.X ^ D *
        ∑ i ∈ range (D + 1), PowerSeries.C ((Q i).coeff M_Y) * (d⁄dX ℂ)^[i] seriesC = 0 := by
      have hU_ps := congrArg (fun p : Polynomial ℂ => (p : ℂ⟦X⟧) * seriesC) hUcoeff
      have hV_ps := congrArg (fun p : Polynomial ℂ => (p : ℂ⟦X⟧) * d⁄dX ℂ seriesC) hVcoeff
      simp only [Polynomial.coe_zero, zero_mul] at hU_ps hV_ps
      have hsum : (∑ i ∈ range (D + 1),
            ((Polynomial.C ((Q i).coeff M_Y) * (Polynomial.X ^ (D - i) * alphaPoly i) : Polynomial ℂ) : ℂ⟦X⟧) * seriesC) +
          (∑ i ∈ range (D + 1),
            ((Polynomial.C ((Q i).coeff M_Y) * (Polynomial.X ^ (D - i) * betaPoly i) : Polynomial ℂ) : ℂ⟦X⟧) * d⁄dX ℂ seriesC) = 0 := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have hcoe1 : (∑ i ∈ range (D + 1),
              ((Polynomial.C ((Q i).coeff M_Y) * (Polynomial.X ^ (D - i) * alphaPoly i) : Polynomial ℂ) : ℂ⟦X⟧)) =
            ((∑ i ∈ range (D + 1),
              Polynomial.C ((Q i).coeff M_Y) * (Polynomial.X ^ (D - i) * alphaPoly i) : Polynomial ℂ) : ℂ⟦X⟧) := by
          exact (map_sum Polynomial.coeToPowerSeries.ringHom _ _).symm
        have hcoe2 : (∑ i ∈ range (D + 1),
              ((Polynomial.C ((Q i).coeff M_Y) * (Polynomial.X ^ (D - i) * betaPoly i) : Polynomial ℂ) : ℂ⟦X⟧)) =
            ((∑ i ∈ range (D + 1),
              Polynomial.C ((Q i).coeff M_Y) * (Polynomial.X ^ (D - i) * betaPoly i) : Polynomial ℂ) : ℂ⟦X⟧) := by
          exact (map_sum Polynomial.coeToPowerSeries.ringHom _ _).symm
        rw [hcoe1, hcoe2, hU_ps, hV_ps, add_zero]
      rw [← hsum, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : (PowerSeries.X : ℂ⟦X⟧) ^ D = (PowerSeries.X : ℂ⟦X⟧) ^ (D - i) * (PowerSeries.X : ℂ⟦X⟧) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hiD]
      rw [hpow]
      simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
      have hC := seriesC_iter_deriv i
      linear_combination PowerSeries.C ((Q i).coeff M_Y) * PowerSeries.X ^ (D - i) * hC
    have hXD_ne : (PowerSeries.X ^ D : ℂ⟦X⟧) ≠ 0 := by
      intro h0
      have := congrArg (PowerSeries.coeff D) h0
      simp at this
    exact no_const_ode_for_seriesC D (fun i => (Q i).coeff M_Y) hc_ne
      ((mul_eq_zero.mp hconst_ode).resolve_left hXD_ne)
  have hUV_deriv : (PowerSeries.X * evalXY (derivXY U) + evalXY V) * seriesC +
      (PowerSeries.X * evalXY U + PowerSeries.X * evalXY (derivXY V) - 2 * evalXY V) * d⁄dX ℂ seriesC = 0 := by
    have hd := congrArg (d⁄dX ℂ) hUV_eq
    rw [map_zero, map_add, Derivation.leibniz, Derivation.leibniz,
      derivative_evalXY, derivative_evalXY] at hd
    simp only [smul_eq_mul] at hd
    have hmul := congrArg (fun x => PowerSeries.X * x) hd
    rw [mul_zero] at hmul
    have hC2 : PowerSeries.X * d⁄dX ℂ (d⁄dX ℂ seriesC) = seriesC - 2 * d⁄dX ℂ seriesC := by
      have h := ode_seriesC
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at h
      exact eq_sub_of_add_eq (sub_eq_zero.mp h)
    linear_combination hmul - evalXY V * hC2
  let W_det : Polynomial (Polynomial ℂ) :=
    Polynomial.C Polynomial.X * U ^ 2 - V ^ 2 +
      Polynomial.C Polynomial.X * (U * derivXY V - derivXY U * V) - 2 * U * V
  have hW_mul : evalXY W_det * seriesC = 0 := by
    have hW_eval : evalXY W_det =
        PowerSeries.X * evalXY U ^ 2 - evalXY V ^ 2 +
          PowerSeries.X * (evalXY U * evalXY (derivXY V) - evalXY (derivXY U) * evalXY V) -
          2 * evalXY U * evalXY V := by
      simp only [W_det, map_sub, map_add, map_mul, map_pow, evalXY_C, Polynomial.coe_X, map_ofNat]
    rw [hW_eval]
    linear_combination
      (PowerSeries.X * evalXY U + PowerSeries.X * evalXY (derivXY V) - 2 * evalXY V) * hUV_eq -
      evalXY V * hUV_deriv
  have hC_ne : seriesC ≠ 0 := by
    intro h0
    have := congrArg (PowerSeries.coeff 0) h0
    simp [seriesC] at this
  have hW_eval0 : evalXY W_det = 0 := (mul_eq_zero.mp hW_mul).resolve_right hC_ne
  exact det_poly_ne_zero U V hUV_ne (evalXY_eq_zero_imp W_det hW_eval0)

end OMA.P_mo_313612

theorem OMA.solution : type_of% @OMA.S_mo_313612.main := by
  exact ⟨1, OMA.P_mo_313612.q1, OMA.P_mo_313612.not_complexDFinite_q1⟩
