import OMAReductions.R_oeis_a373623_R2_H2_R2
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.RingTheory.Radical.NatInt

/-!
# A373623, a local bound for the second even in a block

Credit: @William7743. Direct proof for H2 of @TheBeems's PR 284147.
Adapted from @Qianfanshuihe's root board notes 2590051, 2590301 and 2590394.
The sieve and upper tail are from our receipt 98466, with source credits
below. The final greedy argument comes from our receipt 98420.

The new middle part counts multiples in a moving interval using a second
moment, then applies the translated two-set sieve to target quotients.
No input from an unmerged module is needed.
-/

section
/-!
# A two-set sieve for the even-position problem in A373623

The single-sieve machinery and harmonic denominator estimate below are
from @marcusbuffett's merged Erdős 950 file (PR 4510) following PR 2609 and
Arend Mellendijk's PrimeNumberTheoremAnd formalization, Apache 2.0.
The new argument partitions the small primes, pairs the two truncated
denominators and proves a bound for unequal interval lengths.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7afe19557ab18c6eafc02c2c26b9274649dfb533/proofs/Erdos950.erdos_950.variants.debruijn_erdos_turan.R1.H2.R1.H1.lean#L17-L529 (via LTS Wiki)
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module aux_results
-/
section
noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset

namespace Aux
theorem sum_over_dvd_ite {α : Type _} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 :=
  by
  rw [←Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]

theorem moebius_inv_dvd_lower_bound (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d:ℤ) else 0) = if l = m then (μ l:ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f:= fun x y => μ x • if l=y then μ l else 0)]
  by_cases hl : l ∣ m
  · rw [if_pos hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [if_pos rfl, smul_eq_mul, ←isMultiplicative_moebius.map_mul_of_coprime,
        hmul]

      apply coprime_of_squarefree_mul; rw [hmul]; exact hm
    · intro d _ hdl; rw [if_neg hdl.symm, smul_zero]
    · intro h; rw[mem_divisors] at h; exfalso; exact h ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩
  · rw [if_neg hl, sum_eq_zero]; intro d hd
    rw [if_neg, smul_zero]
    by_contra h; rw [←h] at hd; exact hl (dvd_of_mem_divisors hd)

theorem moebius_inv_dvd_lower_bound' {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then μ d else 0) = if l = m then μ l else 0 := by
  rw [←moebius_inv_dvd_lower_bound _ _ (Squarefree.squarefree_of_dvd hm hP),
    sum_over_dvd_ite hP.ne_zero hm]
  simp_rw[ite_and, ←sum_filter, filter_comm]

theorem moebius_inv_dvd_lower_bound_real {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  norm_cast
  apply moebius_inv_dvd_lower_bound' hP l m hm

end Aux
end
end

/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module sieve
-/
section
noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

open Finset Real Nat Aux BoundingSieve

namespace SelbergSieve

variable (s : BoundingSieve)

abbrev selbergTerms := BoundingSieve.selbergTerms (s := s)

theorem selbergTerms_apply (d : ℕ) :
    (SelbergSieve.selbergTerms s) d = s.nu d * ∏ p ∈ d.primeFactors, 1/(1 - s.nu p) := by
  simpa only [selbergTerms, one_div] using BoundingSieve.selbergTerms_apply (s := s) d
section UpperBoundSieve

structure UpperBoundSieve where mk ::
  μPlus : ℕ → ℝ
  hμPlus : IsUpperMoebius μPlus

instance ubToμPlus : CoeFun UpperBoundSieve fun _ => ℕ → ℝ where coe ub := ub.μPlus

end UpperBoundSieve

section SieveLemmas

theorem selbergTerms_pos (l : ℕ) (hl : l ∣ s.prodPrimes) : 0 < (SelbergSieve.selbergTerms s) l := by
  exact BoundingSieve.selbergTerms_pos hl
theorem selbergTerms_mult : ArithmeticFunction.IsMultiplicative (SelbergSieve.selbergTerms s) := by
  exact BoundingSieve.selbergTerms_isMultiplicative
theorem conv_selbergTerms_eq_selbergTerms_mul_nu {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (∑ l ∈ divisors s.prodPrimes, if l ∣ d then (SelbergSieve.selbergTerms s) l else 0) = (SelbergSieve.selbergTerms s) d * (s.nu d)⁻¹ := by
  exact BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd
theorem siftedSum_le_mainSum_errSum_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ s.totalMass * mainSum (s := s) μPlus + errSum (s := s) μPlus := by
  apply siftedSum_le_mainSum_errSum_of_upperMoebius _ μPlus.hμPlus

end SieveLemmas

section LambdaSquared

theorem lambdaSquared_mainSum_eq_diag_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (lambdaSquared w) =
      ∑ l ∈ divisors s.prodPrimes,
        1 / (SelbergSieve.selbergTerms s) l * (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * w d else 0) ^ 2 :=
  by simpa only [selbergTerms, one_div] using BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq (s := s) w
end LambdaSquared

end SelbergSieve
end
end

/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module selberg
-/
section
noncomputable section

open scoped BigOperators Classical SelbergSieve ArithmeticFunction.Moebius ArithmeticFunction.omega

open Finset Real Nat SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve

namespace SelbergSieve

variable (s : SelbergSieve)

@[simp]
def selbergBoundingSum : ℝ :=
  ∑ l ∈ divisors s.prodPrimes, if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l else 0

theorem selbergBoundingSum_pos :
    0 < (SelbergSieve.selbergBoundingSum s) := by
  dsimp only [selbergBoundingSum]
  rw [← sum_filter]
  apply sum_pos;
  · intro l hl
    rw [mem_filter, mem_divisors] at hl
    · apply selbergTerms_pos _ _ (hl.1.1)
  · simp_rw [Finset.Nonempty, mem_filter]; use 1
    constructor
    · apply one_mem_divisors.mpr prodPrimes_ne_zero
    rw [cast_one, one_pow]
    exact s.one_le_level

theorem selbergBoundingSum_ne_zero : (SelbergSieve.selbergBoundingSum s) ≠ 0 := by
  apply _root_.ne_of_gt
  exact s.selbergBoundingSum_pos

theorem selbergBoundingSum_nonneg : 0 ≤ (SelbergSieve.selbergBoundingSum s) := _root_.le_of_lt s.selbergBoundingSum_pos

def selbergWeights : ℕ → ℝ := fun d =>
  if d ∣ s.prodPrimes then
    (s.nu d)⁻¹ * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * μ d * (SelbergSieve.selbergBoundingSum s)⁻¹ *
      ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ s.level ∧ m.Coprime d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0
  else 0

theorem selbergWeights_eq_zero_of_not_dvd {d : ℕ} (hd : ¬ d ∣ s.prodPrimes) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  rw [selbergWeights, if_neg hd]

theorem selbergWeights_eq_zero (d : ℕ) (hd : ¬d ^ 2 ≤ s.level) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  dsimp only [selbergWeights]
  split_ifs with h
  · rw [mul_eq_zero_of_right _]
    apply Finset.sum_eq_zero
    refine fun m hm => if_neg ?_
    intro hyp
    have : (d^2:ℝ) ≤ (d*m)^2 := by
      norm_cast;
      refine Nat.pow_le_pow_left ?h 2
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors hm)
    linarith [hyp.1]
  · rfl

theorem selbergWeights_mul_mu_nonneg (d : ℕ) (hdP : d ∣ s.prodPrimes) :
    0 ≤ (SelbergSieve.selbergWeights s) d * μ d := by
  dsimp only [selbergWeights]
  rw [if_pos hdP, mul_assoc]
  trans ((μ d :ℝ)^2 * (s.nu d)⁻¹ * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * (SelbergSieve.selbergBoundingSum s)⁻¹ * ∑ m ∈ divisors s.prodPrimes,
          if (d * m) ^ 2 ≤ s.level ∧ Coprime m d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0)
  swap
  · apply le_of_eq; ring
  refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
  · apply sq_nonneg
  · rw [inv_nonneg]
    exact le_of_lt <| nu_pos_of_dvd_prodPrimes hdP
  · exact le_of_lt <| selbergTerms_pos _ d hdP
  · exact s.selbergBoundingSum_nonneg
  apply sum_nonneg; intro m hm
  split_ifs with h
  · exact le_of_lt <| selbergTerms_pos _ m (dvd_of_mem_divisors hm)
  · rfl

theorem sum_mul_subst (k n : ℕ) {f : ℕ → ℝ} (h : ∀ l, l ∣ n → ¬ k ∣ l → f l = 0) :
      ∑ l ∈ n.divisors, f l
    = ∑ m ∈ n.divisors, if k*m ∣ n then f (k*m) else 0 := by
  by_cases hn: n = 0
  · simp [hn]
  by_cases hkn : k ∣ n
  swap
  · rw [sum_eq_zero, sum_eq_zero]
    · rintro m _
      rw [if_neg]
      rintro h
      apply hkn
      exact (Nat.dvd_mul_right k m).trans h
    · intro l hl; apply h l (dvd_of_mem_divisors hl)
      apply fun hkl => hkn <| hkl.trans (dvd_of_mem_divisors hl)
  trans (∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l=k*m then f l else 0)
  · rw [sum_congr rfl]; intro l hl
    by_cases hkl : k ∣ l
    swap
    · rw [h l (dvd_of_mem_divisors hl) hkl, sum_eq_zero];
      intro m _; rw [ite_id]
    rw [sum_eq_single (l/k)]
    · rw[if_pos]; rw [Nat.mul_div_cancel' hkl]
    · intro m _ hmlk
      apply if_neg; revert hmlk; contrapose!; intro hlkm
      rw [hlkm, mul_comm, Nat.mul_div_cancel];
      apply Nat.pos_of_dvd_of_pos hkn (Nat.pos_of_ne_zero hn)
    · contrapose!; intro _
      rw [mem_divisors]
      exact ⟨Trans.trans (Nat.div_dvd_of_dvd hkl) (dvd_of_mem_divisors hl), hn⟩
  · rw [sum_comm, sum_congr rfl]; intro m _
    split_ifs with hdvd
    · rw [sum_ite_eq_of_mem']
      simp only [mem_divisors, hdvd, ne_eq, hn, not_false_eq_true, and_self]
    · apply sum_eq_zero; intro l hl
      apply if_neg;
      rintro rfl
      simp only [mem_divisors, ne_eq] at hl
      exact hdvd hl.1

theorem selbergWeights_eq_dvds_sum (d : ℕ) :
    s.nu d * (SelbergSieve.selbergWeights s) d =
      (SelbergSieve.selbergBoundingSum s)⁻¹ * μ d *
        ∑ l ∈ divisors s.prodPrimes, if d ∣ l ∧ l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l else 0 := by
  by_cases h_dvd : d ∣ s.prodPrimes
  swap
  · dsimp only [selbergWeights]; rw [if_neg h_dvd]
    rw [sum_eq_zero]
    · ring
    intro l hl; rw [mem_divisors] at hl
    rw [if_neg]; push Not; intro h
    exfalso; exact h_dvd (dvd_trans h hl.left)
  dsimp only [selbergWeights]
  rw [if_pos h_dvd]
  repeat rw [mul_sum]
  
  apply symm
  rw [sum_mul_subst d s.prodPrimes]
  · apply sum_congr rfl
    intro m hm
    rw [mul_ite_zero, ←ite_and, mul_ite_zero, mul_ite_zero]
    apply if_ctx_congr _ _ fun _ => rfl
    · rw [coprime_comm]
      constructor
      · intro h
        push_cast at h
        exact ⟨h.2.2, coprime_of_squarefree_mul
          <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree⟩
      · intro h
        push_cast
        exact ⟨ Coprime.mul_dvd_of_dvd_of_dvd h.2 h_dvd (dvd_of_mem_divisors hm),
          Nat.dvd_mul_right d m, h.1⟩
    · intro h
      trans ((s.nu d)⁻¹ * (s.nu d) * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * μ d / (SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergTerms (s.toBoundingSieve)) m)
      · rw [inv_mul_cancel₀ (nu_ne_zero h_dvd),
          (selbergTerms_mult _).map_mul_of_coprime <| coprime_comm.mp h.2]
        ring
      ring
  · intro l _ hdl
    rw [if_neg, mul_zero]
    push Not; intro h; contradiction

theorem selbergWeights_diagonalisation (l : ℕ) (hl : l ∈ divisors s.prodPrimes) :
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) =
      if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
  calc
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) =
        ∑ d ∈ divisors s.prodPrimes, ∑ k ∈ divisors s.prodPrimes,
          if l ∣ d ∧ d ∣ k ∧ k ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ) else 0 := by
      apply sum_congr rfl; intro d _
      rw [selbergWeights_eq_dvds_sum, ← boole_mul, mul_sum, mul_sum]
      apply sum_congr rfl; intro k _
      rw [mul_ite_zero, ite_zero_mul_ite_zero]
      apply if_ctx_congr Iff.rfl _ (fun _ => rfl);
      intro _; ring
    _ = ∑ k ∈ divisors s.prodPrimes, if k ^ 2 ≤ s.level then
            (∑ d ∈ divisors s.prodPrimes, if l ∣ d ∧ d ∣ k then (μ d:ℝ) else 0) * (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * (SelbergSieve.selbergBoundingSum s)⁻¹
          else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro k _
      apply symm
      rw [← boole_mul, sum_mul, sum_mul, mul_sum, sum_congr rfl]
      intro d _
      rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ←ite_and]
      apply if_ctx_congr _ _ (fun _ => rfl)
      · tauto
      intro _; ring
    _ = if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
      rw [← sum_ite_eq_of_mem' (divisors s.prodPrimes) l (fun _ => if l^2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0) hl]
      apply sum_congr rfl; intro k hk
      rw [Aux.moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l _ (dvd_of_mem_divisors hk),
        ←ite_and, ite_zero_mul, ite_zero_mul, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · rw [and_comm, eq_comm]; apply and_congr_right
        intro heq; rw [heq]
      · intro h; rw [h.1]; ring

def selbergMuPlus : ℕ → ℝ :=
  lambdaSquared (SelbergSieve.selbergWeights s)

theorem weight_one_of_selberg : (SelbergSieve.selbergWeights s) 1 = 1 := by
  dsimp only [selbergWeights]
  rw [if_pos (one_dvd s.prodPrimes), s.nu_mult.left, (selbergTerms_mult _).map_one]
  simp only [inv_one, mul_one, isUnit_one, IsUnit.squarefree, moebius_apply_of_squarefree,
    cardFactors_one, _root_.pow_zero, Int.cast_one, selbergBoundingSum, one_mul,
    coprime_one_right_eq_true, and_true, cast_one]
  rw [inv_mul_cancel₀]
  convert! s.selbergBoundingSum_ne_zero

def selbergUbSieve : UpperBoundSieve :=
  ⟨(SelbergSieve.selbergMuPlus s), BoundingSieve.upperMoebius_lambdaSquared (SelbergSieve.selbergWeights s) (s.weight_one_of_selberg)⟩

theorem mainSum_eq_diag_quad_form :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) =
      ∑ l ∈ divisors s.prodPrimes,
        1 / (SelbergSieve.selbergTerms (s.toBoundingSieve)) l *
          (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) ^ 2 :=
  by apply lambdaSquared_mainSum_eq_diag_quad_form

theorem selberg_bound_simple_mainSum :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) = (SelbergSieve.selbergBoundingSum s)⁻¹ := by
  rw [mainSum_eq_diag_quad_form]
  trans (∑ l ∈ divisors s.prodPrimes, (if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2 else 0))
  · apply sum_congr rfl; intro l hl
    rw [s.selbergWeights_diagonalisation l hl, ite_pow, zero_pow two_ne_zero, mul_ite_zero]
    apply if_congr Iff.rfl _ rfl
    trans (1/(SelbergSieve.selbergTerms (s.toBoundingSieve)) l * (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * (μ l:ℝ)^2  * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2)
    · ring
    norm_cast; rw [moebius_sq_eq_one_of_squarefree <| squarefree_of_mem_divisors_prodPrimes hl]
    rw [one_div_mul_cancel <| _root_.ne_of_gt <| selbergTerms_pos _ l <| dvd_of_mem_divisors hl]
    ring
  conv => {lhs; congr; {skip}; {ext i; rw [← ite_zero_mul]}}
  dsimp only [selbergBoundingSum]
  rw [←sum_mul, sq, ←mul_assoc, mul_inv_cancel₀]
  · ring
  · apply _root_.ne_of_gt; apply selbergBoundingSum_pos

theorem eq_gcd_mul_of_dvd_of_coprime {k d m : ℕ} (hkd : k ∣ d) (hmd : Coprime m d) (hk : k ≠ 0) :
    k = d.gcd (k*m) := by
  obtain ⟨r, hr⟩ := hkd
  have hrdvd : r ∣ d := by use k; rw [mul_comm]; exact hr
  apply symm; rw [hr, Nat.gcd_mul_left, mul_eq_left₀ hk, Nat.gcd_comm]
  apply Coprime.coprime_dvd_right hrdvd hmd

private theorem _helper {k m d : ℕ} (hkd : k ∣ d) (hk : k ∈ divisors s.prodPrimes) (hm : m ∈ divisors s.prodPrimes) :
    k * m ∣ s.prodPrimes ∧ k = Nat.gcd d (k * m) ∧ (k * m) ^ 2 ≤ s.level ↔
    (k * m) ^ 2 ≤ s.level ∧ Coprime m d := by
  constructor
  · intro h
    constructor
    · exact h.2.2
    · obtain ⟨r, hr⟩ := hkd
      rw [hr, Nat.gcd_mul_left, eq_comm, mul_eq_left₀ (by rintro rfl; simp at hk ⊢)] at h
      rw [hr, coprime_comm]; apply Coprime.mul_left
      · apply coprime_of_squarefree_mul <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree
      · exact h.2.1
  · intro h
    constructor
    · apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
      · rw [coprime_comm]; exact Coprime.coprime_dvd_right hkd h.2
      · exact dvd_of_mem_divisors hk
      · exact dvd_of_mem_divisors hm
    constructor
    · exact eq_gcd_mul_of_dvd_of_coprime hkd h.2 (by rintro rfl; simp at hk ⊢)
    · exact h.1

theorem selbergBoundingSum_ge {d : ℕ} (hdP : d ∣ s.prodPrimes) :
    (SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
  calc
  _ = (∑ k ∈ divisors s.prodPrimes, ∑ l ∈ divisors s.prodPrimes, if k = d.gcd l ∧ l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l else 0) := by
    dsimp only [selbergBoundingSum]
    rw [sum_comm, sum_congr rfl]; intro l _
    simp_rw [ite_and]
    rw [sum_ite_eq_of_mem']
    · rw [mem_divisors]
      exact ⟨(Nat.gcd_dvd_left d l).trans (hdP), prodPrimes_ne_zero⟩
  _ = (∑ k ∈ divisors s.prodPrimes,
          if k ∣ d then
            (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * ∑ m ∈ divisors s.prodPrimes, if (k * m) ^ 2 ≤ s.level ∧ m.Coprime d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0
          else 0) := by
    apply sum_congr rfl; intro k hk
    rw [mul_sum]
    split_ifs with hkd
    swap
    · rw [sum_eq_zero]; intro l _
      rw [if_neg]
      push Not; intro h; exfalso
      rw [h] at hkd
      exact hkd <| Nat.gcd_dvd_left d l
    rw [sum_mul_subst k s.prodPrimes, sum_congr rfl]
    · intro m hm
      rw [mul_ite_zero, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · exact_mod_cast s._helper hkd hk hm
      · intro h
        apply (selbergTerms_mult _).map_mul_of_coprime
        rw [gcd_comm]; apply h.2.coprime_dvd_right hkd
    · intro l _ hkl; apply if_neg
      push Not; intro h; exfalso
      rw [h] at hkl; exact hkl (Nat.gcd_dvd_right d l)
  _ ≥ (∑ k ∈ divisors s.prodPrimes, if k ∣ d
          then (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ s.level ∧ m.Coprime d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0
          else 0 ) := by
    apply sum_le_sum; intro k _
    split_ifs with hkd
    swap
    · rfl
    apply mul_le_mul le_rfl _ _ (le_of_lt <| selbergTerms_pos _ k <| hkd.trans hdP)
    · apply sum_le_sum; intro m hm
      split_ifs with h h' h'
      · rfl
      · exfalso; apply h'
        refine ⟨?_, h.2⟩
        · trans ((d*m)^2:ℝ)
          · norm_cast; gcongr
            refine Nat.le_of_dvd ?_ hkd
            apply Nat.pos_of_ne_zero; apply ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
          exact h.1
      · refine le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
      · rfl
    apply sum_nonneg; intro m hm
    split_ifs
    · apply le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
    · rfl
  _ = _ := by
    conv => enter [1, 2, k]; rw [← ite_zero_mul]
    rw [←sum_mul, conv_selbergTerms_eq_selbergTerms_mul_nu _ hdP]
    trans ((SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ)^2 * (s.nu d)⁻¹ * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * (∑ m ∈ divisors s.prodPrimes, if (d*m) ^ 2 ≤ s.level ∧
      Coprime m d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0))
    · rw [mul_inv_cancel₀, ←Int.cast_pow, moebius_sq_eq_one_of_squarefree]
      · ring
      · exact Squarefree.squarefree_of_dvd hdP s.prodPrimes_squarefree
      · exact _root_.ne_of_gt <| s.selbergBoundingSum_pos
    dsimp only [selbergWeights]; rw [if_pos hdP]
    ring

theorem selberg_bound_weights (d : ℕ) : |(SelbergSieve.selbergWeights s) d| ≤ 1 := by
  by_cases hdP : d ∣ s.prodPrimes
  swap
  · rw [s.selbergWeights_eq_zero_of_not_dvd hdP]; simp only [zero_le_one, abs_zero]
  have : 1*(SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
    rw[one_mul]
    exact s.selbergBoundingSum_ge hdP
  replace this : (SelbergSieve.selbergWeights s) d * μ d ≤ 1 := by
    apply le_of_mul_le_mul_of_pos_right this (s.selbergBoundingSum_pos)
  convert this using 1
  rw [← abs_of_nonneg <| s.selbergWeights_mul_mu_nonneg d hdP,
    abs_mul, ←Int.cast_abs, abs_moebius_eq_one_of_squarefree <|
    (s.prodPrimes_squarefree.squarefree_of_dvd hdP), Int.cast_one, mul_one]

end SelbergSieve
end
end

/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk
-/
section
open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
  ArithmeticFunction.omega
open BoundingSieve SelbergSieve

noncomputable section
namespace Sieve

theorem prodDistinctPrimes_squarefree (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  refine Iff.mpr Nat.squarefree_iff_prime_squarefree ?_
  intro p hp; by_contra h_dvd
  by_cases hps : p ∈ s
  · rw [←Finset.mul_prod_erase (a:=p) (h := hps), mul_dvd_mul_iff_left (Nat.Prime.ne_zero hp)]
      at h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd h_dvd
    rw [Finset.mem_erase] at hq
    exact hq.1.1 <| symm <| (Nat.prime_dvd_prime_iff_eq hp (h q hq.1.2)).mp hq.2
  · have : p ∣ ∏ p ∈ s, p := Trans.trans (dvd_mul_right p p) h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd this
    have heq : p = q := by
      rw [←Nat.prime_dvd_prime_iff_eq hp (h q hq.1)]
      exact hq.2
    rw [heq] at hps; exact hps hq.1

theorem primorial_squarefree (n : ℕ) : Squarefree (primorial n) := by
  apply prodDistinctPrimes_squarefree
  simp_rw [Finset.mem_filter];
  exact fun _ h => h.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7afe19557ab18c6eafc02c2c26b9274649dfb533/proofs/Erdos950.erdos_950.variants.debruijn_erdos_turan.R1.H2.R1.H1.lean#L581-L735 (via LTS Wiki)
end Sieve
end
end

/-
Copyright (c) 2024 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk
-/
section
open Sieve SelbergSieve BoundingSieve
open Filter Asymptotics
open scoped Nat ArithmeticFunction BigOperators ArithmeticFunction.zeta ArithmeticFunction.omega

noncomputable section
namespace BrunTitchmarsh

def primeInterSieve (x y z : ℝ) (hz : 1 ≤ z) : SelbergSieve where
  support := Finset.Icc (Nat.ceil x) (Nat.floor (x+y))
  prodPrimes := primorial (Nat.floor z)
  prodPrimes_squarefree := primorial_squarefree _
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  totalMass := y
  nu := (ζ : ArithmeticFunction ℝ).pdiv .id
  nu_mult := by arith_mult
  nu_pos_of_prime := fun p hp _ ↦ by
    simp [if_neg hp.ne_zero, Nat.pos_of_ne_zero hp.ne_zero]
  nu_lt_one_of_prime := fun p hp _ ↦ by
    simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, hp.ne_zero, ↓reduceIte, Nat.cast_one,
      ArithmeticFunction.id_apply, one_div]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast hp.one_lt
  level := z
  one_le_level := hz
theorem Ioc_filter_dvd_eq (d a b : ℕ) (hd : d ≠ 0) :
  Finset.filter (fun x ↦ d ∣ x) (Finset.Ioc a b) =
    Finset.image (fun x ↦ x * d) (Finset.Ioc (a / d) (b / d)) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
  constructor
  · intro hn
    rcases hn with ⟨⟨han, hnb⟩, hd⟩
    refine ⟨n/d, ⟨Nat.div_lt_div_of_lt_of_dvd hd han,
      Nat.div_le_div_right (Nat.le_floor hnb)⟩, Nat.div_mul_cancel hd⟩
  · rintro ⟨r, ⟨ha, ha'⟩, rfl⟩
    refine ⟨⟨(Nat.div_lt_iff_lt_mul (by omega)).mp ha, Nat.mul_le_of_le_div d r b ha'⟩,
      Nat.dvd_mul_left d r⟩

theorem card_Ioc_filter_dvd (d a b : ℕ) (hd : d ≠ 0) :
    (Finset.filter (fun x ↦ d ∣ x) (Finset.Ioc a b)).card =
      b / d - a / d := by
  rw [Ioc_filter_dvd_eq _ _ _ hd, Finset.card_image_of_injective _ <| mul_left_injective₀ hd,
    Nat.card_Ioc]
end BrunTitchmarsh
end
end
open Finset Nat BoundingSieve
open scoped BigOperators ArithmeticFunction
noncomputable section
namespace OMA.IntervalSieve

private lemma sum_lambda_abs (P : ℕ) (w : ℕ → ℝ) :
    (∑ d ∈ P.divisors, |BoundingSieve.lambdaSquared w d|) ≤
      (∑ d ∈ P.divisors, |w d|)^2 := by
  classical
  let term (a b d : ℕ) := if d = a.lcm b then |w a| * |w b| else 0
  calc
    _ ≤ ∑ d ∈ P.divisors, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors, term a b d := by
      apply sum_le_sum
      intro d _
      unfold BoundingSieve.lambdaSquared
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro a _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro b _
      by_cases he : d = a.lcm b <;> simp [term,he,abs_mul]
    _ = ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors, term a b d := by
      apply sum_congr rfl
      intro d hd
      have h := mem_divisors.mp hd
      have hiff (a b : ℕ) : (a ∣ d ∧ b ∣ d ∧ d = a.lcm b) ↔ d = a.lcm b := by
        constructor
        · tauto
        · rintro rfl
          exact ⟨Nat.dvd_lcm_left .., Nat.dvd_lcm_right ..,rfl⟩
      simp_rw [← Nat.divisors_filter_dvd_of_dvd h.2 h.1, sum_filter,term,ite_sum_zero,← ite_and,hiff]
    _ = _ := by
      rw [sum_comm,sq,mul_sum]
      apply sum_congr rfl
      intro a ha
      rw [sum_comm,sum_mul]
      apply sum_congr rfl
      intro b hb
      have hl : a.lcm b ∈ P.divisors := mem_divisors.mpr ⟨Nat.lcm_dvd (dvd_of_mem_divisors ha) (dvd_of_mem_divisors hb),(mem_divisors.mp hb).2⟩
      simp [term,hl,mul_comm]

private lemma sharp_error (s : SelbergSieve) (z : ℕ) (hl : s.level = (z:ℝ)^2)
    (hr : ∀ d ∈ s.prodPrimes.divisors, |s.toBoundingSieve.rem d| ≤ 1) :
    s.toBoundingSieve.errSum s.selbergMuPlus ≤ (z:ℝ)^2 := by
  classical
  have hw : (∑ d ∈ s.prodPrimes.divisors, |s.selbergWeights d|) ≤ z := by
    let D := s.prodPrimes.divisors
    have he : (∑ d ∈ D, |s.selbergWeights d|) = ∑ d ∈ D.filter (· ≤ z), |s.selbergWeights d| := by
      apply (sum_subset (filter_subset _ _) ?_).symm
      intro d hd hnot
      have hdz : z < d := by simpa [hd] using hnot
      rw [s.selbergWeights_eq_zero d (by rw [hl,sq_le_sq₀ (by positivity) (by positivity),Nat.cast_le]; omega),abs_zero]
    change (∑ d ∈ D, |s.selbergWeights d|) ≤ _
    rw [he]
    calc
      _ ≤ ∑ _ ∈ D.filter (· ≤ z), (1:ℝ) := sum_le_sum (fun d _ => s.selberg_bound_weights d)
      _ ≤ ∑ _ ∈ Icc 1 z, (1:ℝ) := sum_le_sum_of_subset_of_nonneg (by
        intro d hd
        obtain ⟨hd,hle⟩ := mem_filter.mp hd
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,hle⟩) (by intros; norm_num)
      _ = _ := by simp
  calc
    _ ≤ ∑ d ∈ s.prodPrimes.divisors, |s.selbergMuPlus d| := by
      unfold BoundingSieve.errSum
      exact sum_le_sum (fun d hd => mul_le_of_le_one_right (abs_nonneg _) (hr d hd))
    _ ≤ (∑ d ∈ s.prodPrimes.divisors, |s.selbergWeights d|)^2 := sum_lambda_abs _ _
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg (fun _ _ => abs_nonneg _)) hw _

private def inter (u N z : ℕ) (hz : 1 ≤ z) : SelbergSieve :=
  { BrunTitchmarsh.primeInterSieve 1 N z (by exact_mod_cast hz) with
    support := Ioc u (u+N)
    level := (z:ℝ)^2
    one_le_level := one_le_pow₀ (by exact_mod_cast hz) }

private lemma nu_eq {u N z : ℕ} (hz : 1 ≤ z) {d : ℕ} (hd : d ≠ 0) :
    (inter u N z hz).nu d = (d:ℝ)⁻¹ := by
  simp [inter,BrunTitchmarsh.primeInterSieve,ArithmeticFunction.pdiv_apply,hd,one_div]

private lemma sharp_rem {u N z : ℕ} (hz : 1 ≤ z) {d : ℕ} (hd : d ≠ 0) :
    |(inter u N z hz).toBoundingSieve.rem d| ≤ 1 := by
  rw [BoundingSieve.rem,nu_eq hz hd]
  have hc : (inter u N z hz).toBoundingSieve.multSum d =
      (((u+N)/d - u/d : ℕ):ℝ) := by
    simp [BoundingSieve.multSum,inter,BrunTitchmarsh.primeInterSieve,
      BrunTitchmarsh.card_Ioc_filter_dvd,hd]
  rw [hc,Nat.cast_sub (Nat.div_le_div_right (by omega))]
  change |(↑((u+N)/d):ℝ) - ↑(u/d) - (d:ℝ)⁻¹ * N| ≤ 1
  have hf (a : ℕ) : ((a/d:ℕ):ℝ) ≤ (a:ℝ)/d ∧ (a:ℝ)/d < ((a/d:ℕ):ℝ)+1 := by
    rw [← Nat.floor_div_eq_div (K:=ℝ)]
    exact ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
  obtain ⟨h1,h2⟩ := hf (u+N)
  obtain ⟨h3,h4⟩ := hf u
  rw [Nat.cast_add,add_div] at h1 h2
  rw [inv_mul_eq_div,abs_le]
  constructor <;> linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7afe19557ab18c6eafc02c2c26b9274649dfb533/proofs/Erdos950.erdos_950.variants.debruijn_erdos_turan.R1.H2.R1.H1.lean#L774-L859 (via LTS Wiki)
end OMA.IntervalSieve
end

namespace OMA.SieveDenominator
open Finset UniqueFactorizationMonoid

lemma fiber (z d : ℕ) (hz : 1 ≤ z) (hd : Squarefree d) :
    ∑ n ∈ (Icc 1 z).filter (fun n => radical n = d), (n : ℝ)⁻¹ ≤ (d.totient : ℝ)⁻¹ := by
  classical
  let D := d ^ z
  let S := (Icc 1 z).filter fun n => radical n = d
  let b := fun n => D / n * d
  have hD : D ≠ 0 := pow_ne_zero _ hd.ne_zero
  have hf : 0 < d.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd.ne_zero)
  have facts (n : ℕ) (hn : n ∈ S) :
      b n ∈ D.divisors ∧ (b n).totient * n = D * d.totient := by
    obtain ⟨hI,hr⟩ := mem_filter.mp hn
    have hLo := (mem_Icc.mp hI).1
    have hHi := (mem_Icc.mp hI).2
    have hnd : n ∣ D := by
      calc n ∣ radical n ^ n := Nat.dvd_radical_pow_self (by omega)
           _ ∣ D := by rw [hr]; exact pow_dvd_pow d hHi
    have hmul := Nat.div_mul_cancel hnd
    have hdn : d ∣ n := hr ▸ radical_dvd_self
    have hb : b n ∣ D := by
      rw [← hmul]
      exact Nat.mul_dvd_mul_left _ hdn
    have hbp : (b n).primeFactors = d.primeFactors := by
      apply Subset.antisymm
      · simpa only [D, Nat.primeFactors_pow d (show z ≠ 0 by omega)] using Nat.primeFactors_mono hb hD
      · exact Nat.primeFactors_mono (dvd_mul_left d (D/n)) (fun e => hD (by simpa [e] using hb))
    have ht : (b n).totient = D / n * d.totient := by
      rw [Nat.totient_eq_div_primeFactors_mul (b n), hbp, Nat.prod_primeFactors_of_squarefree hd,
        Nat.totient_eq_div_primeFactors_mul d, Nat.prod_primeFactors_of_squarefree hd,
        Nat.div_self (Nat.pos_of_ne_zero hd.ne_zero), one_mul]
      simp only [b, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hd.ne_zero)]
    exact ⟨Nat.mem_divisors.mpr ⟨hb,hD⟩, by rw [ht, Nat.mul_right_comm,hmul]⟩
  have inj : Set.InjOn b (S : Set ℕ) := by
    intro i hi j hj he
    have hi' := (facts i hi).2
    have hj' := (facts j hj).2
    rw [he] at hi'
    have hp := (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors (facts j hj).1))
    exact Nat.eq_of_mul_eq_mul_left hp (hi'.trans hj'.symm)
  have sub : S.image b ⊆ D.divisors := by
    rintro _ hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    exact (facts n hn).1
  have bound : ∑ n ∈ S, (b n).totient ≤ D := calc
    _ = ∑ m ∈ S.image b, m.totient := (sum_image inj).symm
    _ ≤ ∑ m ∈ D.divisors, m.totient := sum_le_sum_of_subset sub
    _ = D := Nat.sum_totient D
  have hDR : 0 < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hD
  have hFR : 0 < (d.totient : ℝ) := by exact_mod_cast hf
  change ∑ n ∈ S, (n : ℝ)⁻¹ ≤ _
  calc
    _ = ∑ n ∈ S, ((b n).totient : ℝ) / ((D : ℝ) * d.totient) := by
      apply sum_congr rfl
      intro n hn
      have hn0 : (n : ℝ) ≠ 0 := by
        exact_mod_cast (show n ≠ 0 by have := (mem_Icc.mp (mem_filter.mp hn).1).1; omega)
      have ht : ((b n).totient : ℝ) * n = D * (d.totient : ℝ) := by exact_mod_cast (facts n hn).2
      field_simp
      linarith
    _ = (↑(∑ n ∈ S, (b n).totient) : ℝ) / ((D : ℝ) * d.totient) := by simp [sum_div]
    _ ≤ (D : ℝ) / ((D : ℝ) * d.totient) := by gcongr
    _ = _ := by field_simp

end OMA.SieveDenominator

open Finset UniqueFactorizationMonoid in
lemma OMA.SieveDenominator.log_bound (z : ℕ) (hz : 1 ≤ z) : Real.log ((z : ℝ) + 1) ≤ ∑ d ∈ (Icc 1 z).filter Squarefree, (1 : ℝ)/d.totient := by
  classical
  have maps (n : ℕ) (hn : n ∈ Icc 1 z) : radical n ∈ (Icc 1 z).filter Squarefree := by
    obtain ⟨hn,hnz⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.radical_pos n,
      (Nat.radical_le_self_iff.mpr (by omega)).trans hnz⟩, squarefree_radical⟩
  calc
    _ ≤ (harmonic z : ℝ) := by simpa using log_add_one_le_harmonic z
    _ = ∑ n ∈ Icc 1 z, (n : ℝ)⁻¹ := by simp [harmonic_eq_sum_Icc]
    _ = ∑ d ∈ (Icc 1 z).filter Squarefree, ∑ n ∈ (Icc 1 z).filter (fun n => radical n = d),
        (n : ℝ)⁻¹ := (sum_fiberwise_of_maps_to maps _).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      simpa only [one_div] using OMA.SieveDenominator.fiber z d hz (mem_filter.mp hd).2

namespace OMA.IntervalSieve

open Finset Nat BoundingSieve

noncomputable section

/-- Keep the interval and density function but only remove the primes of P. -/
private def restricted (u N z P : ℕ) (hz : 1 ≤ z) (hp : P ∣ primorial z) :
    SelbergSieve :=
  { inter u N z hz with
    prodPrimes := P
    prodPrimes_squarefree := (Sieve.primorial_squarefree z).squarefree_of_dvd hp
    nu_pos_of_prime := fun p h d =>
      (inter u N z hz).nu_pos_of_prime p h (by
        have eq : (inter u N z hz).prodPrimes = primorial z := by
          simp [inter, BrunTitchmarsh.primeInterSieve]
        rw [eq]
        exact d.trans hp)
    nu_lt_one_of_prime := fun p h d =>
      (inter u N z hz).nu_lt_one_of_prime p h (by
        have eq : (inter u N z hz).prodPrimes = primorial z := by
          simp [inter, BrunTitchmarsh.primeInterSieve]
        rw [eq]
        exact d.trans hp) }

def truncated (P z : ℕ) := P.divisors.filter (· ≤ z)

def G (P z : ℕ) : ℝ := ∑ d ∈ truncated P z, (1 : ℝ) / d.totient

/-- The totient computation adapts the interval denominator from the source below. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7afe19557ab18c6eafc02c2c26b9274649dfb533/proofs/Erdos950.erdos_950.variants.debruijn_erdos_turan.R1.H2.R1.H1.lean#L736-L771 (via LTS Wiki)
private lemma den_restricted {u N z P : ℕ} (hz : 1 ≤ z) (hp : P ∣ primorial z) :
    (restricted u N z P hz hp).selbergBoundingSum = G P z := by
  let s := restricted u N z P hz hp
  have hset : (s.prodPrimes.divisors.filter fun (d : ℕ) => (d:ℝ)^2 ≤ s.level) =
      truncated P z := by
    ext d
    rw [mem_filter, truncated, mem_filter]
    change (d ∈ P.divisors ∧ (d:ℝ)^2 ≤ (z:ℝ)^2) ↔ _
    rw [sq_le_sq₀ (by positivity) (by positivity), Nat.cast_le]
  change s.selbergBoundingSum = _
  rw [SelbergSieve.selbergBoundingSum, ← sum_filter, hset, G]
  apply sum_congr rfl
  intro d hd
  have hpos := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
  rw [SelbergSieve.selbergTerms_apply]
  have nu (m : ℕ) (hm : m ≠ 0) : s.nu m = (m:ℝ)⁻¹ := nu_eq (u := u) (N := N) hz hm
  rw [nu d hpos.ne']
  have hφ : (d.totient:ℝ) = (d:ℝ) * ∏ p ∈ d.primeFactors, (1-(p:ℝ)⁻¹) := by
    have h := congrArg (fun a : ℚ => (a:ℝ)) (Nat.totient_eq_mul_prod_factors d)
    push_cast at h
    exact h
  rw [hφ,one_div,mul_inv]
  congr 1
  rw [← Finset.prod_inv_distrib]
  apply prod_congr rfl
  intro p h
  rw [nu p (Nat.pos_of_mem_primeFactors h).ne', one_div]

/-- Selberg's bound for an arbitrary subset of an interval avoiding P. -/
lemma interval_bound {u N z P : ℕ} (hz : 1 ≤ z) (hp : P ∣ primorial z)
    {U : Finset ℕ} (hu : U ⊆ Ioc u (u+N)) (cop : ∀ a ∈ U, P.Coprime a) :
    0 < G P z ∧ (U.card : ℝ) ≤ (N : ℝ) / G P z + (z : ℝ)^2 := by
  let s := restricted u N z P hz hp
  have den : s.selbergBoundingSum = G P z := den_restricted hz hp
  rw [← den]
  refine ⟨s.selbergBoundingSum_pos, ?_⟩
  have sub : U ⊆ s.support.filter (fun n => Nat.Coprime s.prodPrimes n) :=
    fun a ha => mem_filter.mpr ⟨hu ha,cop a ha⟩
  have count : (U.card : ℝ) ≤ s.toBoundingSieve.siftedSum := by
    change (U.card : ℝ) ≤ ∑ n ∈ s.support, if Nat.Coprime s.prodPrimes n then (1 : ℝ) else 0
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_le_card sub
  have hb := SelbergSieve.siftedSum_le_mainSum_errSum_of_UpperBoundSieve
    s.toBoundingSieve s.selbergUbSieve
  change _ ≤ s.totalMass * s.toBoundingSieve.mainSum s.selbergMuPlus +
    s.toBoundingSieve.errSum s.selbergMuPlus at hb
  rw [s.selberg_bound_simple_mainSum, ← div_eq_mul_inv] at hb
  exact count.trans (hb.trans (add_le_add le_rfl
    (sharp_error s z rfl (fun d hd => sharp_rem (u := u) (N := N) hz
      (Nat.pos_of_mem_divisors hd).ne'))))

/-- Assign each small prime to a set that avoids its multiples. -/
lemma split_primes (z : ℕ) {U V : Finset ℕ}
    (cross : ∀ a ∈ U, ∀ b ∈ V, Nat.Coprime a b) :
    ∃ P Q : ℕ, P*Q = primorial z ∧ (∀ a ∈ U, P.Coprime a) ∧ (∀ b ∈ V, Q.Coprime b) := by
  classical
  let use := fun p : ℕ => ∃ b ∈ V, p ∣ b
  refine ⟨∏ p ∈ z.primesLE.filter use, p,
    ∏ p ∈ z.primesLE.filter (fun p => ¬use p), p, ?_, ?_, ?_⟩
  · rw [primorial_eq_prod_primesLE]
    exact prod_filter_mul_prod_filter_not _ use (fun p => p)
  · intro a ha
    apply Nat.Coprime.prod_left
    intro p hp
    obtain ⟨b,hb,hp⟩ := (mem_filter.mp hp).2
    exact Nat.Coprime.of_dvd_left hp (cross a ha b hb).symm
  · intro b hb
    apply Nat.Coprime.prod_left
    intro p hp
    obtain ⟨mp,np⟩ := mem_filter.mp hp
    exact (Nat.mem_primesLE.mp mp).2.coprime_iff_not_dvd.mpr (fun d => np ⟨b,hb,d⟩)

/-- Factor each squarefree d up to z between P and Q. Its two factors
are still at most z, and their totients multiply. No density hypothesis
on either of the two sets of primes is required. -/
lemma paired_denominators {P Q z : ℕ} (hz : 1 ≤ z) (eq : P*Q = primorial z) :
    Real.log ((z:ℝ) + 1) ≤ G P z * G Q z := by
  classical
  let S := (Icc 1 z).filter Squarefree
  have sqq : Squarefree (P*Q) := eq.symm ▸ Sieve.primorial_squarefree z
  have cp := Nat.coprime_of_squarefree_mul sqq
  have pn : P ≠ 0 := left_ne_zero_of_mul sqq.ne_zero
  have qn : Q ≠ 0 := right_ne_zero_of_mul sqq.ne_zero
  have pair (d : ℕ) (hd : d ∈ S) :
      ∃ w ∈ truncated P z ×ˢ truncated Q z, w.1 * w.2 = d := by
    obtain ⟨h,hs⟩ := mem_filter.mp hd
    obtain ⟨pos,le⟩ := mem_Icc.mp h
    have dv : d ∣ P*Q := by
      rw [eq, ← Nat.prod_primeFactors_of_squarefree hs, primorial_eq_prod_primesLE]
      apply Finset.prod_dvd_prod_of_subset
      intro p hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans le,
        Nat.prime_of_mem_primeFactors hp⟩
    obtain ⟨a,b,dp,dq,ab⟩ := Nat.dvd_mul.mp dv
    have da : a ∣ d := ⟨b,ab.symm⟩
    have db : b ∣ d := by rw [← ab]; exact dvd_mul_left _ _
    refine ⟨(a,b), mem_product.mpr ⟨?_,?_⟩,ab⟩
    · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dp,pn⟩,(Nat.le_of_dvd pos da).trans le⟩
    · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dq,qn⟩,(Nat.le_of_dvd pos db).trans le⟩
  choose! f hf he using pair
  have inj : Set.InjOn f S := by
    intro a ha b hb h
    exact (he a ha).symm.trans (by rw [h]; exact he b hb)
  let w := fun r : ℕ × ℕ => (1 : ℝ) / r.1.totient * (1 / r.2.totient)
  have sub : S.image f ⊆ truncated P z ×ˢ truncated Q z := by
    intro y hy
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
    exact hf d hd
  calc
    _ ≤ ∑ d ∈ S, (1:ℝ)/d.totient := OMA.SieveDenominator.log_bound z hz
    _ = ∑ r ∈ S.image f, w r := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro d hd
      obtain ⟨a,b⟩ := mem_product.mp (hf d hd)
      have c := Nat.Coprime.of_dvd (Nat.mem_divisors.mp (mem_filter.mp a).1).1
        (Nat.mem_divisors.mp (mem_filter.mp b).1).1 cp
      have ht := Nat.totient_mul c
      rw [he d hd] at ht
      simp only [w,ht,Nat.cast_mul,one_div,mul_inv]
    _ ≤ ∑ r ∈ truncated P z ×ˢ truncated Q z, w r :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold w; positivity)
    _ = _ := by rw [sum_product,G,G,sum_mul_sum]

/-- The cutoff z is the integer fourth root. The two estimates are
kept as explicit inequalities, including for small n. -/
lemma log_cutoff {n : ℕ} (hn : 4 ≤ n) :
    ∃ z : ℕ, 1 ≤ z ∧ Real.log n ≤ 4 * Real.log ((z:ℝ)+1) ∧
      (z:ℝ)^2 * (Real.log n)^2 ≤ 16 * n := by
  let z := n.sqrt.sqrt
  have hz : 1 ≤ z := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega))
  have lo : z^4 ≤ n := by
    rw [show z^4 = (z*z)*(z*z) by ring]
    exact (Nat.mul_le_mul (Nat.sqrt_le _) (Nat.sqrt_le _)).trans (Nat.sqrt_le _)
  have hi : n < (z+1)^4 := by
    rw [show (z+1)^4 = ((z+1)*(z+1))*((z+1)*(z+1)) by ring]
    exact Nat.sqrt_lt.mp (Nat.sqrt_lt.mp (Nat.lt_succ_self z))
  have hp : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have l := Real.log_le_log (show 0 < (n:ℝ) by linarith)
    (show (n:ℝ) ≤ ((z:ℝ)+1)^4 by exact_mod_cast hi.le)
  rw [Real.log_pow] at l
  norm_num at l
  refine ⟨z,hz,l,?_⟩
  have ul : Real.log n ≤ 4*(z:ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < (z:ℝ)+1 by positivity)]
  calc
    _ ≤ (z:ℝ)^2 * (4*(z:ℝ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hp) ul _) (by positivity)
    _ = 16 * (z:ℝ)^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast lo) (by norm_num)

end
end OMA.IntervalSieve

end

section
/-!
# A product estimate on translated intervals

This version allows different lengths and arbitrary translations.
There is no density assumption and the two intervals may overlap.
-/

namespace OMA.IntervalSieve

open Finset

private lemma rectangle {m n u v A B t L : ℝ}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hv : 0 ≤ v)
    (um : u ≤ m) (vn : v ≤ n) (ht : 0 ≤ t) (hl : 0 ≤ L)
    (ha : 0 < A) (hb : 0 < B) (left : u ≤ m/A + t) (right : v ≤ n/B + t)
    (logb : L ≤ 4*(A*B)) (em : t*L ≤ 4*m) (en' : t*L ≤ 4*n) :
    u*v*L ≤ 12*m*n := by
  have area : u*v ≤ m/A*(n/B) + t*m + t*n := by
    rcases le_or_gt v t with h | h
    · have main : 0 ≤ m/A*(n/B) := by positivity
      linarith only [main, mul_le_mul um h hv hm, mul_nonneg ht hn]
    · have r1 := mul_le_mul_of_nonneg_right left (sub_nonneg.mpr h.le)
      have r2 := mul_le_mul_of_nonneg_left (show v - t ≤ n/B by linarith)
        (show 0 ≤ m/A by positivity)
      linarith only [r1,r2,mul_le_mul_of_nonneg_left um ht,
        mul_le_mul_of_nonneg_left vn ht,sq_nonneg t]
  have main : m/A*(n/B)*L ≤ 4*m*n := by
    calc
      _ ≤ m/A*(n/B)*(4*(A*B)) := mul_le_mul_of_nonneg_left logb (by positivity)
      _ = _ := by field_simp
  linarith only [main,mul_le_mul_of_nonneg_right area hl,
    mul_le_mul_of_nonneg_right em hn,mul_le_mul_of_nonneg_right en' hm]

theorem translated (a b m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (U V : Finset ℕ)
    (hu : U ⊆ Ioc a (a+m)) (hv : V ⊆ Ioc b (b+n))
    (cross : ∀ u ∈ U, ∀ v ∈ V, Nat.Coprime u v) :
    (U.card:ℝ) * V.card * Real.log (min m n : ℕ) ≤ 12 * (m:ℝ) * n := by
  let r := min m n
  have um : (U.card:ℝ) ≤ m := by
    exact_mod_cast (show U.card ≤ m by simpa using card_le_card hu)
  have vn : (V.card:ℝ) ≤ n := by
    exact_mod_cast (show V.card ≤ n by simpa using card_le_card hv)
  have hr : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from le_min hm hn)
  have hl := Real.log_nonneg hr
  rcases le_or_gt (Real.log r) 4 with small | big
  · calc
      _ ≤ (m:ℝ) * n * Real.log r :=
        mul_le_mul_of_nonneg_right (mul_le_mul um vn (by positivity) (by positivity)) hl
      _ ≤ (m:ℝ) * n * 12 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have h4 : 4 ≤ r := by
    have : (4:ℝ) ≤ r := big.le.trans (Real.log_le_self (by positivity))
    exact_mod_cast this
  obtain ⟨z,hz,logb,err⟩ := log_cutoff h4
  obtain ⟨P,Q,eq,cp,cq⟩ := split_primes z cross
  have hp : P ∣ primorial z := ⟨Q,eq.symm⟩
  have hq : Q ∣ primorial z := by rw [← eq]; exact dvd_mul_left _ _
  obtain ⟨ha,left⟩ := interval_bound hz hp hu cp
  obtain ⟨hb,right⟩ := interval_bound hz hq hv cq
  have bd : (z:ℝ)^2 * Real.log r ≤ 4 * r := by
    have cmp := mul_le_mul_of_nonneg_left big.le
      (show 0 ≤ (z:ℝ)^2 * Real.log r by positivity)
    linarith only [err,cmp]
  have rm : (r:ℝ) ≤ m := by exact_mod_cast (min_le_left m n)
  have rn : (r:ℝ) ≤ n := by exact_mod_cast (min_le_right m n)
  have lb := logb.trans (mul_le_mul_of_nonneg_left (paired_denominators hz eq)
    (show (0:ℝ) ≤ 4 by norm_num))
  exact rectangle (by positivity) (by positivity) (by positivity)
    um vn (by positivity) hl ha hb left right lb (by linarith) (by linarith)

end OMA.IntervalSieve

end

section
/-!
# A linear bound on A373623 while an even value is missing

Adapted from the argument in root note 2590051 by @Qianfanshuihe.
Only odd entries are counted. The incidence estimate works with natural
weights and Cauchy-Schwarz, avoiding reciprocal sums and prime selection.
-/

open Finset OMA.S_oeis_a373623 OMA.R_oeis_a373623_R2

namespace PrefixBound

lemma multiples (s : Finset ℕ) {p M : ℕ} (hp : 0 < p)
    (h : ∀ x ∈ s, 0 < x ∧ p ∣ x ∧ x ≤ M) : p * s.card ≤ M := by
  have H : s.card ≤ (Icc 1 (M / p)).card := by
    apply card_le_card_of_injOn (fun x => x / p)
    · intro x hx
      obtain ⟨hpos,hd,hl⟩ := h x hx
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hpos hd) hp, Nat.div_le_div_right hl⟩
    · intro x hx y hy he
      have e := congrArg (p * ·) (show x / p = y / p from he)
      rwa [Nat.mul_div_cancel' (h x hx).2.1, Nat.mul_div_cancel' (h y hy).2.1] at e
  rw [Nat.card_Icc, Nat.add_sub_cancel] at H
  exact (Nat.mul_le_mul_left p H).trans (Nat.mul_div_le M p)

lemma prefix_mono {i j : ℕ} (h : i ≤ j) : terms i ⊆ terms j := by
  intro x hx
  rcases mem_terms.mp hx with rfl | rfl | ⟨n, hn, rfl⟩
  · exact mem_terms.mpr (.inl rfl)
  · exact mem_terms.mpr (.inr (.inl rfl))
  · exact past (hn.trans h)

lemma target_mem (i : ℕ) : target (terms i) ∈ terms i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [tstep]
    split
    · exact prefix_mono (Nat.le_succ i) ih
    · exact past (Nat.le_succ i)

lemma choose_le {j p w : ℕ} (hp : 1 < p) (ht : p ∣ target (terms j))
    (hw : 0 < w) (hd : p ∣ w) (hn : w ∉ terms j) :
    (terms (j+1)).headD 0 ≤ w :=
  (selected j).2 ⟨hw, hn, hp.trans_le
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hw) (Nat.dvd_gcd hd ht))⟩

noncomputable def v (k : ℕ) := (terms k).headD 0

/-- Until m appears, each odd head is followed by a different number
strictly between 3 and m. -/
lemma after_odd {K m : ℕ} (hm : 4 ≤ m) (he : Even m) (miss : m ∉ terms K) :
    ((range K).filter fun k => Odd (v k)).card ≤ m-4 := by
  have sub : Set.MapsTo (fun k => v (k+1))
      (↑((range K).filter fun k => Odd (v k)) : Set ℕ) (Ico 4 m : Finset ℕ) := by
    intro k hk
    obtain ⟨hk,ho⟩ := mem_filter.mp hk
    have hlt := mem_range.mp hk
    have ht : 2 ∣ target (terms k) := by
      have h := (invariant k).2.2
      have e := Nat.odd_iff.mp ho
      unfold v at e
      apply Nat.dvd_iff_mod_eq_zero.mpr
      omega
    have hm' : m ∉ terms k := by
      intro mem
      apply miss
      rw [mem_terms] at mem ⊢
      rcases mem with a|a|⟨j,hj,h⟩
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr ⟨j,by omega,h⟩)
    have hg : 1 < m.gcd (target (terms k)) := Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ (by omega : 0 < m)) (Nat.dvd_gcd (even_iff_two_dvd.mp he) ht)
    have hle : v (k+1) ≤ m := (selected k).2 ⟨by omega,hm',hg⟩
    have ne : v (k+1) ≠ m := fun e => miss (e ▸ (show v (k+1) ∈ terms K from past (by omega)))
    have h3 : v (k+1) ≠ 3 := by
      intro e
      have h0 : v 0 = 3 := rfl
      have h := v_inj (e.trans h0.symm)
      omega
    have gt : 2 < v (k+1) := head_gt_two _
    exact mem_Ico.mpr ⟨show 4 ≤ v (k+1) by omega,lt_of_le_of_ne hle ne⟩
  have b := card_le_card_of_injOn _ sub (fun _ _ _ _ e => Nat.succ.inj (v_inj e))
  rwa [Nat.card_Ico] at b

variable {X K : ℕ} {E O : Finset ℕ}

def pool (O : Finset ℕ) (X p : ℕ) : Finset ℕ :=
  O.filter fun x => 0 < x ∧ p ∣ x ∧ x ≤ 4*X

def weight (O : Finset ℕ) (X p x : ℕ) : ℕ :=
  if x ∈ pool O X p then p else 0

lemma weight_sum (p : ℕ) (hp : 0 < p) (bound : p ≤ X)
    (force : ∀ t : ℕ, p * (2*t+1) ≤ 4*X → p * (2*t+1) ∈ O) :
    X ≤ ∑ x ∈ O, weight O X p x := by
  have e : O.filter (· ∈ pool O X p) = pool O X p := by
    ext x
    rw [mem_filter]
    exact and_iff_right_of_imp fun h => (mem_filter.mp h).1
  have h : (range (X / p + 1)).card ≤ (pool O X p).card := by
    apply card_le_card_of_injOn (fun t => p * (2*t+1))
    · intro t ht
      have div := mem_range.mp ht
      have u : p*t ≤ X := (Nat.mul_le_mul_left p (show t ≤ X / p by omega)).trans
        (Nat.mul_div_le X p)
      have le : p * (2*t+1) ≤ 4*X := by rw [mul_add, mul_left_comm p, mul_one]; omega
      exact mem_filter.mpr ⟨force t le, by positivity, dvd_mul_right _ _, le⟩
    · intro i _ j _ eq
      have := Nat.eq_of_mul_eq_mul_left hp eq
      omega
  rw [card_range] at h
  simp only [weight, ← sum_filter, e, sum_const, smul_eq_mul]
  rw [mul_comm]
  exact (Nat.lt_mul_div_succ X hp).le.trans (Nat.mul_le_mul_left _ h)

lemma weight_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ∑ x ∈ O, weight O X p x * weight O X q x ≤
      (if q = p then 4*X*p else 0) + 4*X := by
  let A := pool O X p ∩ pool O X q
  have e : O.filter (· ∈ A) = A := by
    ext x
    rw [mem_filter]
    exact and_iff_right_of_imp fun h => (mem_filter.mp (mem_inter.mp h).1).1
  have eq (x : ℕ) : weight O X p x * weight O X q x =
      if x ∈ A then p*q else 0 := by
    by_cases a : x ∈ pool O X p <;> by_cases b : x ∈ pool O X q <;>
      simp [weight, A, a, b]
  simp_rw [eq]
  rw [← sum_filter, e, sum_const, smul_eq_mul, mul_comm A.card]
  by_cases same : q = p
  · rw [if_pos same, mul_assoc]
    have le : q * A.card ≤ 4*X := multiples _ hq.pos fun _ hx =>
      (mem_filter.mp (mem_inter.mp hx).2).2
    exact (Nat.mul_le_mul_left p le).trans (by rw [mul_comm p]; omega)
  · rw [if_neg same, zero_add]
    apply multiples _ (Nat.mul_pos hp.pos hq.pos)
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨pos,hd,le⟩ := (mem_filter.mp a).2
    exact ⟨pos, ((Nat.coprime_primes hp hq).mpr (Ne.symm same)).mul_dvd_of_dvd_of_dvd
      hd (mem_filter.mp b).2.2.1, le⟩

/-- Each label dividing j forces an interval of its odd multiples into O.
Distinct primes cost at most 4X per pair. For equal primes p we pay at
most 4Xp, but there are at most K/p entries per label. -/
lemma incidence (hX : 0 < X) (hK : K ≤ X)
    (h : ∀ j ∈ E, 0 < j ∧ j ≤ K ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ j ∧
        ∀ t : ℕ, p * (2*t+1) ≤ 4*X → p * (2*t+1) ∈ O) :
    X * E.card ≤ 8 * K * O.card := by
  have spec (j : ℕ) (hj : j ∈ E) := (h j hj).2.2
  choose! c hc using spec
  let w := fun j => weight O X (c j)
  have size : E.card ≤ K := by
    have sub : E ⊆ Icc 1 K := fun j hj => mem_Icc.mpr ⟨(h j hj).1,(h j hj).2.1⟩
    simpa using card_le_card sub
  have total : X * E.card ≤ ∑ x ∈ O, ∑ j ∈ E, w j x := by
    rw [sum_comm, mul_comm]
    have hle (j : ℕ) (hj : j ∈ E) : X ≤ ∑ x ∈ O, w j x :=
      weight_sum _ (hc j hj).1.pos
        ((Nat.le_of_dvd (h j hj).1 (hc j hj).2.1).trans ((h j hj).2.1.trans hK))
        (hc j hj).2.2
    simpa using sum_le_sum hle
  have row (i : ℕ) (hi : i ∈ E) :
      ∑ j ∈ E, ∑ x ∈ O, w i x * w j x ≤ 8*X*K := by
    have same : c i * (E.filter fun j => c j = c i).card ≤ K := by
      apply multiples _ (hc i hi).1.pos
      intro j hj
      obtain ⟨hj,eq⟩ := mem_filter.mp hj
      exact ⟨(h j hj).1, eq ▸ (hc j hj).2.1, (h j hj).2.1⟩
    refine (sum_le_sum (fun j hj => weight_pair (O := O) (X := X)
      (hc i hi).1 (hc j hj).1)).trans ?_
    simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]
    rw [mul_comm _ (4*X*c i), mul_assoc (4*X), mul_comm E.card]
    calc
      _ ≤ 4*X*K + 4*X*K := Nat.add_le_add (Nat.mul_le_mul_left _ same) (Nat.mul_le_mul_left _ size)
      _ = _ := by ring
  have energy : ∑ x ∈ O, (∑ i ∈ E, w i x)^2 ≤ E.card * (8*X*K) := by
    simp_rw [sq, sum_mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _i ∈ E, 8*X*K := by
        apply sum_le_sum
        intro i hi
        rw [sum_comm]
        exact row i hi
      _ = _ := by simp
  have cs : (∑ x ∈ O, ∑ j ∈ E, w j x)^2 ≤ O.card * ∑ x ∈ O, (∑ j ∈ E, w j x)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq O (fun _ => (1 : ℕ)) (fun x => ∑ j ∈ E, w j x)
  by_cases he : E.card = 0
  · simp [he]
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hX (Nat.pos_of_ne_zero he))
  calc
    _ = (X * E.card)^2 := (sq _).symm
    _ ≤ _ := Nat.pow_le_pow_left total 2
    _ ≤ _ := cs
    _ ≤ _ := Nat.mul_le_mul_left _ energy
    _ = _ := by ring

noncomputable def odds (k : ℕ) := (terms k).toFinset.filter Odd

variable {k i e p q : ℕ}

lemma odds_count (he : 4 ≤ e) (ee : Even e) (miss : e ∉ terms k) :
    (odds k).card ≤ e := by
  let U := (range k).filter fun j => Odd (v j)
  have hu : U.card ≤ e-4 := after_odd he ee miss
  have sub : odds k ⊆ insert 1 (insert (v k) (U.image v)) := by
    intro z hz
    obtain ⟨mem,odd⟩ := mem_filter.mp hz
    rcases mem_terms.mp (List.mem_toFinset.mp mem) with rfl | rfl | ⟨j,hj,rfl⟩
    · exact mem_insert_self _ _
    · exact False.elim ((by decide : ¬Odd 2) odd)
    apply mem_insert_of_mem
    rcases Nat.eq_or_lt_of_le hj with rfl | lt
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr lt,odd⟩, rfl⟩)
  have := (card_le_card sub).trans (card_insert_le _ _)
  have := card_insert_le (v k) (U.image v)
  have b : (U.image v).card ≤ U.card := card_image_le
  omega

lemma forced {w : ℕ} (hp : 1 < p) (ht : p ∣ target (terms i))
    (hw : 0 < w) (hd : p ∣ w) (hl : w < v (i+1)) : w ∈ terms i := by
  by_contra hn
  exact hl.not_ge (choose_le hp ht hw hd hn)

lemma via_prime (i : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ∣ target (terms i) ∧ q ∣ v (i+1) := by
  obtain ⟨q, prime, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (selected i).1.2.2)
  exact ⟨q,prime,hd.trans (Nat.gcd_dvd_right _ _),hd.trans (Nat.gcd_dvd_left _ _)⟩

/-- There cannot be e+1 distinct forced odd multiples before a missing e. -/
lemma choice_bound (he : 4 ≤ e) (ee : Even e) (miss : e ∉ terms i)
    (hp : p.Prime) (ht : p ∣ target (terms i)) : v (i+1) ≤ p * (2*e+1) := by
  by_cases h2 : p = 2
  · subst p
    have h : v (i+1) ≤ e := choose_le hp.one_lt ht (by omega) (even_iff_two_dvd.mp ee) miss
    omega
  by_contra! high
  have hc : (range (e+1)).card ≤ (odds i).card := by
    apply card_le_card_of_injOn (fun t => p * (2*t+1))
    · intro t ht'
      have lt := mem_range.mp ht'
      have pos := hp.pos
      have hl := (Nat.mul_le_mul_left p (show 2*t+1 ≤ 2*e+1 by omega)).trans_lt high
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr
        (forced hp.one_lt ht (by positivity) (dvd_mul_right _ _) hl),
        (hp.odd_of_ne_two h2).mul ⟨t,rfl⟩⟩
    · intro x _ y _ eq
      have := Nat.eq_of_mul_eq_mul_left hp.pos eq
      omega
  rw [card_range] at hc
  have := odds_count he ee miss
  omega

/-- At its first appearance a prime occurs alongside the selecting
prime. A prime equal to the selecting prime was already present. -/
lemma factor_bound (he : 4 ≤ e) (ee : Even e) (miss : e ∉ terms k)
    (hp : p.Prime) {y : ℕ} (mem : y ∈ terms k) (hd : p ∣ y) : p ≤ 2*e+1 := by
  induction k generalizing y with
  | zero =>
    have h : y = 3 ∨ y = 2 ∨ y = 1 := by simpa [terms] using mem
    have := Nat.le_of_dvd (show 0 < y by omega) hd
    omega
  | succ i ih =>
    have absent : e ∉ terms i := fun h => miss (prefix_mono (Nat.le_succ i) h)
    change y ∈ v (i+1) :: terms i at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨q,hq,qt,qv⟩ := via_prime i
      by_cases eq : q = p
      · exact ih absent (target_mem i) (eq ▸ qt)
      have prod := ((Nat.coprime_primes hq hp).mpr eq).mul_dvd_of_dvd_of_dvd qv hd
      have hl := Nat.le_of_dvd (show 0 < v (i+1) from (selected i).1.1) prod
      exact Nat.le_of_mul_le_mul_left (hl.trans (choice_bound he ee absent hq qt)) hq.pos
    · exact ih absent mem hd

lemma generated {x : ℕ} (hx : 3 < x) (hm : x ∈ terms k) :
    ∃ j < k, v (j+1) = x := by
  rcases mem_terms.mp hm with rfl | rfl | ⟨j,hj,rfl⟩
  · omega
  · omega
  cases j with
  | zero => exact False.elim (by change 3 < 3 at hx; omega)
  | succ j => exact ⟨j,hj,rfl⟩

/-- After an odd output the next target is even. Any subsequent odd
target must have entered strictly after the prefix before that output. -/
lemma new_target {j : ℕ} (hi : Odd (v (i+1))) (h : i < j)
    (hj : Odd (target (terms j))) : target (terms j) ∉ terms i := by
  induction j, h using Nat.le_induction with
  | base =>
    have ne := (invariant (i+1)).2.2
    exact False.elim (ne ((Nat.odd_iff.mp hi).trans (Nat.odd_iff.mp hj).symm))
  | succ j h ih =>
    rw [tstep] at hj ⊢
    split at hj
    · rename_i same
      rw [if_pos same]
      exact ih hj
    · rename_i diff
      rw [if_neg diff]
      cases j with
      | zero => omega
      | succ n => exact fun mem => (selected n).1.2.1 (prefix_mono (show i ≤ n by omega) mem)

lemma distinct_targets {j : ℕ} (hi : Odd (v (i+1))) (hj : Odd (v (j+1)))
    (ti : Odd (target (terms i))) (tj : Odd (target (terms j)))
    (eq : target (terms i) = target (terms j)) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (new_target hi h tj (eq ▸ target_mem i))
  · exact h
  · exact False.elim (new_target hj h ti (eq.symm ▸ target_mem j))

/-- A target divisible by q is q times a number at most K. Excluding
2 and 3 leaves only the two residue classes 1 and 5 modulo 6. -/
lemma target_count {f : ℕ → ℕ} (hq : 0 < q)
    (inj : Set.InjOn f E)
    (cond : ∀ j ∈ E, q ∣ f j ∧ f j ≤ q*K ∧ ¬2 ∣ f j ∧ ¬3 ∣ f j) :
    E.card ≤ (K/6+1)*2 := by
  let u := fun j => f j / q
  have facts (j : ℕ) (hj : j ∈ E) :
      u j ≤ K ∧ (u j % 6 = 1 ∨ u j % 6 = 5) ∧ q * u j = f j := by
    obtain ⟨hd,hb,h2,h3⟩ := cond j hj
    have eq : q * u j = f j := Nat.mul_div_cancel' hd
    have ne (p : ℕ) (hp : ¬p ∣ f j) : u j % p ≠ 0 := by
      intro h
      apply hp
      rw [← eq]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _
    have := ne 2 h2
    have := ne 3 h3
    exact ⟨Nat.le_of_mul_le_mul_left (eq.le.trans hb) hq,by omega,eq⟩
  let T := range (K/6+1) ×ˢ range 2
  have hc : E.card ≤ T.card := by
    apply card_le_card_of_injOn (fun j => (u j / 6, u j % 6 / 3))
    · intro j hj
      obtain ⟨le,_,_⟩ := facts j hj
      exact mem_product.mpr ⟨mem_range.mpr (by dsimp only; omega),
        mem_range.mpr (by dsimp only; omega)⟩
    · intro i hi j hj eq
      obtain ⟨_,ri,ei⟩ := facts i hi
      obtain ⟨_,rj,ej⟩ := facts j hj
      obtain ⟨e1,e2⟩ := Prod.mk.inj eq
      apply inj hi hj
      rw [← ei, ← ej, show u i = u j by omega]
  simpa [T] using hc

def indices (K : ℕ) : Finset ℕ :=
  (range K).filter fun j => Odd j ∧ K < 6*j

lemma many_indices (K : ℕ) : K/2 - (K/12+1) ≤ (indices K).card := by
  rw [← Nat.card_Ico]
  apply card_le_card_of_injOn (fun t => 2*t+1)
  · intro t ht
    obtain ⟨lo,hi⟩ := mem_Ico.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp only; omega), ⟨t,rfl⟩, by dsimp only; omega⟩
  · intro i _ j _ h
    dsimp only at h
    omega

/-- Count the odd qj with K/6 < j < K. If a target omits q, the
selecting prime must divide j and supplies a row of the incidence bound. -/
lemma too_many (he : 4 ≤ e) (ee : Even e) (miss : e ∉ terms k)
    (hq : q.Prime) (oq : Odd q) (large : 1000 ≤ K)
    (hx : 1000*e ≤ X) (kx : K ≤ X)
    (mx : ∀ y ∈ terms k, y ≤ q*K)
    (old : ∀ j ∈ indices K, 4*X < q*j ∧ q*j ∈ terms k) : False := by
  have pick (j : ℕ) (hj : j ∈ indices K) : ∃ i < k, v (i+1) = q*j := by
    obtain ⟨hl,hm⟩ := old j hj
    exact generated (by omega) hm
  choose! idx hi hv using pick
  let f := fun j => target (terms (idx j))
  have out (j : ℕ) (hj : j ∈ indices K) : Odd (v (idx j+1)) := by
    rw [hv j hj]
    exact oq.mul (mem_filter.mp hj).2.1
  have good (j : ℕ) (hj : j ∈ indices K) : Odd (f j) ∧ ¬3 ∣ f j := by
    have small (p : ℕ) (hp : p.Prime) (le : p ≤ 3) (hd : p ∣ f j) : False := by
      have ne : e ∉ terms (idx j) := fun h => miss (prefix_mono (hi j hj).le h)
      have lm := (choice_bound he ee ne hp hd).trans (Nat.mul_le_mul_right _ le)
      rw [hv j hj] at lm
      have := (old j hj).1
      omega
    exact ⟨Nat.not_even_iff_odd.mp (fun h =>
      small 2 Nat.prime_two (by decide) (even_iff_two_dvd.mp h)),
      small 3 Nat.prime_three le_rfl⟩
  let A := (indices K).filter fun j => q ∣ f j
  let B := (indices K).filter fun j => ¬q ∣ f j
  have ca : A.card ≤ (K/6+1)*2 := by
    apply target_count (f := f) hq.pos
    · intro i ai j aj eq
      have a := (mem_filter.mp ai).1
      have b := (mem_filter.mp aj).1
      have ij := distinct_targets (out i a) (out j b) (good i a).1 (good j b).1 eq
      apply Nat.eq_of_mul_eq_mul_left hq.pos
      rw [← hv i a, ← hv j b, ij]
    · intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      have hl := mx _ (prefix_mono (hi j a).le (target_mem _))
      exact ⟨b, hl, fun h => Nat.not_even_iff_odd.mpr (good j a).1 (even_iff_two_dvd.mpr h),
        (good j a).2⟩
  have cb : X * B.card ≤ 8 * K * (odds k).card := by
    apply incidence (by omega) kx
    intro j hj
    obtain ⟨a,b⟩ := mem_filter.mp hj
    obtain ⟨jr,jo,jb⟩ := mem_filter.mp a
    obtain ⟨p,hp,pt,pv⟩ := via_prime (idx j)
    have ne : p ≠ q := fun eq => b (eq ▸ pt)
    rw [hv j a] at pv
    have pj := (hp.dvd_mul.mp pv).resolve_left
      (fun hd => ne ((hq.dvd_iff_eq (ne_of_gt hp.one_lt)).mp hd).symm)
    refine ⟨by omega,(mem_range.mp jr).le,p,hp,pj,?_⟩
    intro t ht
    have lt : p*(2*t+1) < v (idx j+1) := by rw [hv j a]; exact ht.trans_lt (old j a).1
    have pos := hp.pos
    have mem := forced hp.one_lt pt (by positivity) (dvd_mul_right _ _) lt
    have op : Odd p := hp.odd_of_ne_two fun eq =>
      Nat.not_even_iff_odd.mpr jo (even_iff_two_dvd.mpr (eq ▸ pj))
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (prefix_mono (hi j a).le mem),op.mul ⟨t,rfl⟩⟩
  have few : 125 * B.card ≤ K := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*e by omega)
    calc
      _ = (1000*e)*B.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hx
      _ ≤ _ := cb
      _ ≤ 8*K*e := Nat.mul_le_mul_left _ (odds_count he ee miss)
      _ = _ := by ring
  have cover : (indices K).card = A.card + B.card :=
    (card_filter_add_card_filter_not (s := indices K) (fun j => q ∣ f j)).symm
  have := many_indices K
  omega

/-- All entries before a missing even e are at most 24000e. -/
theorem prefix_bound (he : 4 ≤ e) (ee : Even e) (miss : e ∉ terms k) :
    ∀ y ∈ terms k, y ≤ 24000*e := by
  let S := (terms k).toFinset
  have ne : S.Nonempty := ⟨(terms k).headD 0, List.mem_toFinset.mpr (past le_rfl)⟩
  let M := S.max' ne
  have hm : M ∈ terms k := List.mem_toFinset.mp (S.max'_mem ne)
  have bound : ∀ y ∈ terms k, y ≤ M := fun y hy => S.le_max' y (List.mem_toFinset.mpr hy)
  suffices M ≤ 24000*e from fun y hy => (bound y hy).trans this
  by_contra! huge
  obtain ⟨i,hi,hv⟩ := generated (show 3 < M by omega) hm
  obtain ⟨q,hq,ht,hd⟩ := via_prime i
  rw [hv] at hd
  have qle := factor_bound he ee miss hq hm hd
  obtain ⟨K,eq⟩ := hd
  have absent : e ∉ terms i := fun h => miss (prefix_mono hi.le h)
  have lm := choice_bound he ee absent hq ht
  rw [hv, eq] at lm
  have kle := Nat.le_of_mul_le_mul_left lm hq.pos
  have large : 1000 ≤ K := by
    by_contra! h
    have hh : q*K ≤ q*1000 := Nat.mul_le_mul_left _ h.le
    omega
  have oq : Odd q := hq.odd_of_ne_two (by
    intro eq2
    rw [eq2] at eq
    omega)
  let X := M/24
  have hx : 1000*e ≤ X := by unfold X; omega
  refine too_many he ee miss hq oq large hx (by omega)
    (fun y hy => (bound y hy).trans eq.le) ?_
  intro j hj
  obtain ⟨hj,_,lo⟩ := mem_filter.mp hj
  have lt : q*j < v (i+1) := by
    rw [hv, eq]
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hq.pos
  have lower := Nat.mul_lt_mul_of_pos_left lo hq.pos
  rw [mul_left_comm q 6] at lower
  have pos := hq.pos
  have jpos : 0 < j := by omega
  exact ⟨by unfold X; omega, prefix_mono hi.le
    (forced hq.one_lt ht (by positivity) (dvd_mul_right _ _) lt)⟩

end PrefixBound

/-- The linear size hypothesis in the proposed large-prime reduction. -/
theorem A373623_linear_prefix :
    ∃ C : ℕ, ∀ k e : ℕ, 4 ≤ e → Even e → e ∉ terms k →
      ∀ y ∈ terms k, y ≤ C * e :=
  ⟨24000, fun _ _ => PrefixBound.prefix_bound⟩

end

section
/-!
# Few odd entries above a missing even in A373623

Inspired by @Qianfanshuihe's backwards-prefix argument (root note 2590301).
A count of parity changes controls how many high odd entries are lost upon
truncation. The translated two-set sieve replaces the reciprocal-sum and
smooth-number estimates by a direct bound on missing values in a window.
-/

open Finset OMA.S_oeis_a373623 OMA.R_oeis_a373623_R2 PrefixBound

namespace OddTail

noncomputable section

def high (k b : ℕ) := (terms k).toFinset.filter (fun y => b < y ∧ Odd y)

def gaps (k x b : ℕ) := (Ioc x b).filter (fun y => y ∉ terms k)

def holes (k x b : ℕ) := (gaps k x b).filter Even

def credit (k : ℕ) : ℕ := if Even (v k) then 1 else 0

variable {b k i j x r : ℕ}

lemma high_count (hb : 4 ≤ b) (eb : Even b) (miss : b ∉ terms k) :
    (high k b).card ≤ b := by
  have sub : high k b ⊆ odds k := by
    intro y hy
    obtain ⟨a,_,o⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨a,o⟩
  exact (card_le_card sub).trans (odds_count hb eb miss)

lemma eligible (hb : 4 ≤ b) (eb : Even b) (miss : b ∉ terms i)
    (et : Even (target (terms i))) : v (i+1) ≤ b :=
  choose_le (by decide : 1 < 2) (even_iff_two_dvd.mp et) (by omega)
    (even_iff_two_dvd.mp eb) miss

lemma odd_bound (hb : 4 ≤ b) (eb : Even b) (miss : b ∉ terms i)
    (oi : Odd (v i)) : v (i+1) ≤ b := by
  apply eligible hb eb miss
  have h := (invariant i).2.2
  have o : (terms i).headD 0 % 2 = 1 := Nat.odd_iff.mp oi
  exact Nat.even_iff.mpr (by omega)

lemma high_step (i b : ℕ) :
    (high (i+1) b).card ≤ (high i b).card + if b < v (i+1) ∧ Odd (v (i+1)) then 1 else 0 := by
  change (((v (i+1) :: terms i).toFinset).filter _).card ≤ _
  rw [List.toFinset_cons, filter_insert]
  split
  · exact card_insert_le _ _
  · exact le_rfl

lemma holes_mono (hi : i ≤ j) (x b : ℕ) : holes j x b ⊆ holes i x b := by
  intro y hy
  obtain ⟨mem,ev⟩ := mem_filter.mp hy
  obtain ⟨win,g⟩ := mem_filter.mp mem
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨win,fun h => g (prefix_mono hi h)⟩,ev⟩

/-- A new even block consumes one unused even. A large odd output can
only follow an even head. The extra unit records that head. -/
lemma balance (hb : 4 ≤ b) (eb : Even b) (miss : b ∉ terms i)
    (full : ∀ y : ℕ, 4 ≤ y → y ≤ x → Even y → y ∈ terms i) :
    (high (i+1) b).card + (holes (i+1) x b).card + credit (i+1) ≤
      (high i b).card + (holes i x b).card + credit i := by
  have h := high_step i b
  have sub : holes (i+1) x b ⊆ holes i x b := holes_mono (Nat.le_succ i) x b
  have le := card_le_card sub
  have gain (oi : Odd (v i)) (en : Even (v (i+1))) :
      (holes (i+1) x b).card < (holes i x b).card := by
    have upper := odd_bound hb eb miss oi
    have val : 2 < v (i+1) := head_gt_two _
    have par := Nat.even_iff.mp en
    have fresh : v (i+1) ∉ terms i := (selected i).1.2.1
    have gt : x < v (i+1) := by
      by_contra! hl
      exact fresh (full _ (by omega) hl en)
    have mem : v (i+1) ∈ holes i x b :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt,upper⟩,fresh⟩,en⟩
    apply card_lt_card
    refine ⟨sub,fun rev => ?_⟩
    exact (mem_filter.mp (mem_filter.mp (rev mem)).1).2 (past le_rfl)
  unfold credit
  by_cases ei : Even (v i)
  · rw [if_pos ei]
    by_cases en : Even (v (i+1))
    · rw [if_pos en]
      rw [if_neg (fun p => Nat.not_even_iff_odd.mpr p.2 en)] at h
      omega
    · rw [if_neg en]
      split at h <;> omega
  · have oi := Nat.not_even_iff_odd.mp ei
    have lt := odd_bound hb eb miss oi
    rw [if_neg (fun p => lt.not_gt p.1)] at h
    rw [if_neg ei]
    split
    · rename_i en
      have := gain oi en
      omega
    · omega

lemma last_gap (x k : ℕ) (hx : 4 ≤ x) :
    ∃ j ≤ k, (∃ r : ℕ, 4 ≤ r ∧ r ≤ x ∧ Even r ∧ r ∉ terms j) ∧
      (j < k → ∀ y : ℕ, 4 ≤ y → y ≤ x → Even y → y ∈ terms (j+1)) := by
  classical
  let J := (range (k+1)).filter fun i =>
    ∃ r : ℕ, 4 ≤ r ∧ r ≤ x ∧ Even r ∧ r ∉ terms i
  have non : J.Nonempty :=
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega),4,le_rfl,hx,by decide,by decide⟩⟩
  let j := J.max' non
  have je : j ∈ J := J.max'_mem non
  obtain ⟨hl,miss⟩ := mem_filter.mp je
  refine ⟨j,Nat.le_of_lt_succ (mem_range.mp hl),miss,?_⟩
  intro lt y yl yu ye
  by_contra hh
  have after : j+1 ∈ J := mem_filter.mpr
    ⟨mem_range.mpr (by omega),y,yl,yu,ye,hh⟩
  exact (Nat.lt_succ_self j).not_ge (J.le_max' _ after)

lemma loss (hb : 4 ≤ b) (eb : Even b) (miss : b ∉ terms k) (jk : j ≤ k)
    (full : j < k → ∀ y : ℕ, 4 ≤ y → y ≤ x → Even y → y ∈ terms (j+1)) :
    (high k b).card ≤ (high j b).card + (holes j x b).card + 2 := by
  rcases jk.eq_or_lt with rfl | lt
  · omega
  have run (m : ℕ) (jm : j+1 ≤ m) (mk : m ≤ k) :
      (high m b).card + (holes m x b).card + credit m ≤
      (high (j+1) b).card + (holes (j+1) x b).card + credit (j+1) := by
    induction m, jm using Nat.le_induction with
    | base => exact le_rfl
    | succ m ml ih =>
      have a : m ≤ k := by omega
      have ne : b ∉ terms m := fun h => miss (prefix_mono a h)
      have f (y : ℕ) (yl : 4 ≤ y) (yu : y ≤ x) (ye : Even y) : y ∈ terms m :=
        prefix_mono ml (full lt y yl yu ye)
      exact (balance hb eb ne f).trans (ih a)
  have low := run k lt le_rfl
  have old : (holes (j+1) x b).card ≤ (holes j x b).card :=
    card_le_card (holes_mono (Nat.le_succ j) x b)
  have step : (high (j+1) b).card ≤ (high j b).card + 1 := by
    have := high_step j b
    split at this <;> omega
  have cap : credit (j+1) ≤ 1 := by unfold credit; split <;> omega
  omega

lemma gain (ex : Even x) (rx : r ≤ x) (xb : x ≤ b) (j : ℕ) :
    (high j b).card + (b-x)/2 + (holes j x b).card ≤
      (high j r).card + (gaps j x b).card := by
  let W := (Ioc x b).filter Odd
  let G := (gaps j x b).filter Odd
  have count : (b-x)/2 ≤ W.card := by
    rw [← card_range ((b-x)/2)]
    apply card_le_card_of_injOn (fun i => x + 2*i + 1)
    · intro i hi
      have := mem_range.mp hi
      have := Nat.even_iff.mp ex
      change x + 2*i + 1 ∈ W
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,Nat.odd_iff.mpr (by omega)⟩
    · intro i _ m _ eq
      dsimp only at eq
      omega
  have dis : Disjoint (high j b) W := by
    refine disjoint_left.mpr fun y hy hw => ?_
    exact (mem_filter.mp hy).2.1.not_ge (mem_Ioc.mp (mem_filter.mp hw).1).2
  have sub : high j b ∪ W ⊆ high j r ∪ G := by
    intro y hy
    rcases mem_union.mp hy with h | h
    · obtain ⟨mem,gt,o⟩ := mem_filter.mp h
      exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem,by omega,o⟩))
    obtain ⟨win,od⟩ := mem_filter.mp h
    by_cases used : y ∈ terms j
    · exact mem_union.mpr (.inl (mem_filter.mpr
        ⟨List.mem_toFinset.mpr used,rx.trans_lt (mem_Ioc.mp win).1,od⟩))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨win,used⟩,od⟩))
  have merge := (card_le_card sub).trans (card_union_le _ _)
  rw [card_union_of_disjoint dis] at merge
  have parts : (holes j x b).card + G.card = (gaps j x b).card := by
    have eq : G = (gaps j x b).filter (fun y => ¬Even y) := by
      ext y
      simp only [G,mem_filter,Nat.not_even_iff_odd]
    rw [eq]
    exact card_filter_add_card_filter_not _
  omega

/-- Associate each odd entry above b with its selecting odd target. The
targets are distinct. No prime in such a target divides a missing number
in the window, since that would have supplied a smaller eligible choice. -/
lemma labels (hb : 4 ≤ b) (eb : Even b) (miss : b ∉ terms j) (x : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Ioc 0 (0+24000*b) ∧ A.card = (high j b).card ∧
      ∀ t ∈ A, ∀ u ∈ gaps j x b, Nat.Coprime t u := by
  let H := high j b
  have pick (y : ℕ) (hy : y ∈ H) : ∃ i < j, v (i+1) = y := by
    obtain ⟨mem,lt,_⟩ := mem_filter.mp hy
    exact generated (by omega) (List.mem_toFinset.mp mem)
  choose! idx hi he using pick
  let f := fun y => target (terms (idx y))
  have odd (y : ℕ) (hy : y ∈ H) : Odd (v (idx y+1)) ∧ Odd (f y) := by
    obtain ⟨_,lt,o⟩ := mem_filter.mp hy
    refine ⟨by rw [he y hy]; exact o, Nat.not_even_iff_odd.mp fun ev => ?_⟩
    have ne : b ∉ terms (idx y) := fun h => miss (prefix_mono (hi y hy).le h)
    have bd := eligible hb eb ne ev
    rw [he y hy] at bd
    exact lt.not_ge bd
  have inj : Set.InjOn f H := by
    intro y hy z hz eq
    have ij := distinct_targets (odd y hy).1 (odd z hz).1 (odd y hy).2 (odd z hz).2 eq
    rw [← he y hy, ← he z hz, ij]
  refine ⟨H.image f,?_,card_image_iff.mpr inj,?_⟩
  · intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    have lo : 1 < f y := (invariant _).2.1
    have up : f y ≤ 24000*b := prefix_bound hb eb miss _ (prefix_mono (hi y hy).le (target_mem _))
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · intro t ht u hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨win,unused⟩ := mem_filter.mp hu
    obtain ⟨xl,ub⟩ := mem_Ioc.mp win
    have gt := (mem_filter.mp hy).2.1
    apply Nat.Coprime.symm
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra ne
    have pos := Nat.gcd_pos_of_pos_left (f y) (by omega : 0 < u)
    have big : 1 < u.gcd (f y) := by omega
    have vl : v (idx y+1) ≤ u := (selected (idx y)).2
      ⟨by omega,fun m => unused (prefix_mono (hi y hy).le m),big⟩
    rw [he y hy] at vl
    omega

lemma rectangle_bound (hb : 4 ≤ b) (eb : Even b) (miss : b ∉ terms j) (xb : x < b) :
    ((high j b).card:ℝ) * (gaps j x b).card * Real.log (b-x : ℕ) ≤
      288000 * (b:ℝ) * (b-x : ℕ) := by
  obtain ⟨A,sub,hc,cop⟩ := labels hb eb miss x
  have mem : gaps j x b ⊆ Ioc x (x+(b-x)) := by
    rw [Nat.add_sub_of_le xb.le]
    exact filter_subset _ _
  have h := OMA.IntervalSieve.translated 0 x (24000*b) (b-x)
    (by omega) (by omega) _ _ sub mem cop
  rw [hc, min_eq_right (show b-x ≤ 24000*b by omega), Nat.cast_mul] at h
  norm_num at h
  linarith only [h]

/-- Keep the logarithm on the original scale B throughout the descent.
Replacing log d by log B costs at most 8B when H is at most 8d. -/
lemma close_estimate {H h g d B : ℕ} (dp : 1 ≤ d) (db : d ≤ B)
    (hh : H ≤ 2*h) (hg : d ≤ 4*g) (hd : H ≤ 8*d)
    (area : (h:ℝ) * g * Real.log d ≤ 288000 * (B:ℝ) * d) :
    (H:ℝ) * Real.log B ≤ 2304008 * (B:ℝ) := by
  have dp' : (1:ℝ) ≤ d := by exact_mod_cast dp
  have pd : 0 < (d:ℝ) := by linarith
  have pb : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
  have prod : (H:ℝ) * d ≤ 2 * (h:ℝ) * (4 * g) := by
    exact_mod_cast Nat.mul_le_mul hh hg
  have size : (H:ℝ) ≤ 8 * (d:ℝ) := by exact_mod_cast hd
  have core : (H:ℝ) * Real.log d ≤ 2304000 * (B:ℝ) := by
    apply le_of_mul_le_mul_right _ pd
    linarith only [area,mul_le_mul_of_nonneg_right prod (Real.log_nonneg dp')]
  have diff : Real.log B - Real.log d ≤ (B:ℝ)/d := by
    rw [← Real.log_div pb.ne' pd.ne']
    exact Real.log_le_self (by positivity)
  have cost : (H:ℝ) * ((B:ℝ)/d) ≤ 8 * (B:ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ pd]
    linarith only [mul_le_mul_of_nonneg_right size pb.le]
  linarith only [cost,core,mul_le_mul_of_nonneg_left diff (Nat.cast_nonneg H)]

theorem descent (B : ℕ) (hB : 4 ≤ B) :
    ∀ b : ℕ, b ≤ B → 4 ≤ b → Even b → ∀ k : ℕ, b ∉ terms k →
      ((high k b).card:ℝ) * Real.log B ≤ 2304008 * (B:ℝ) := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro bb hb eb k miss
    let H := (high k b).card
    have size : H ≤ b := high_count hb eb miss
    have lg : 0 ≤ Real.log B :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))
    by_cases small : H < 32
    · have hc : ((high k b).card:ℝ) ≤ 32 := by exact_mod_cast small.le
      linarith only [mul_le_mul_of_nonneg_right hc lg, Real.log_le_self (Nat.cast_nonneg B),
        Nat.cast_nonneg B (α := ℝ)]
    let x := b - 2*(H/8)
    have hx : 4 ≤ x := by unfold x; omega
    have xb : x < b := by unfold x; omega
    have ex : Even x := by
      have := Nat.even_iff.mp eb
      apply Nat.even_iff.mpr
      unfold x
      omega
    obtain ⟨j,jk,⟨r,hr,rx,er,unused⟩,full⟩ := last_gap x k hx
    by_cases improve : H ≤ (high j r).card
    · have lt := rx.trans_lt xb
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr improve) lg).trans
        (ih r lt (lt.le.trans bb) hr er j unused)
    have before : b ∉ terms j := fun m => miss (prefix_mono jk m)
    have drop := loss hb eb miss jk full
    have rise := gain ex rx xb.le j
    have width : b-x = 2*(H/8) := by unfold x; omega
    have holes_le : (holes j x b).card ≤ b-x := by
      have sub : holes j x b ⊆ Ioc x b :=
        fun _ hy => (mem_filter.mp (mem_filter.mp hy).1).1
      simpa using card_le_card sub
    have area := rectangle_bound hb eb before xb
    have cmp : 288000 * (b:ℝ) * ((b-x : ℕ):ℝ) ≤ 288000 * (B:ℝ) * ((b-x : ℕ):ℝ) := by
      gcongr
    change H ≤ _ at drop
    change (H:ℝ) * Real.log B ≤ _
    exact close_estimate (by omega) (by omega) (by omega) (by omega) (by omega) (area.trans cmp)

/-- The number of odd entries above a missing even b is O(b/log b). -/
theorem odd_tail (k b : ℕ) (hb : 4 ≤ b) (eb : Even b) (miss : b ∉ terms k) :
    ((high k b).card:ℝ) * Real.log b ≤ 2304008 * (b:ℝ) :=
  descent b hb b le_rfl hb eb k miss

end
end OddTail

end

section
/-!
# Even entries above a missing even in A373623

Count the forced odd multiples after a moving cutoff. As in the earlier
waiting-time proof (LTS receipt 98410), distribute unit mass per choice,
and sum correlations in the order of the output values. A single sentinel
covers the first multiple. The rounding error now costs a constant per
pair of small primes. Large primes are handled by injectivity.
-/

open Finset OMA.S_oeis_a373623 OMA.R_oeis_a373623_R2

namespace EvenTail

variable {b p q M i j : ℕ} {E O P : Finset ℕ} {c : ℕ → ℕ}

def Covers (b : ℕ) (E O : Finset ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ y ∈ E, b < y ∧ Even y ∧ (c y).Prime ∧ Odd (c y) ∧ c y ∣ y ∧
    ∀ x : ℕ, b < x → x < y → Odd x → c y ∣ x → x ∈ O

def pool (b : ℕ) (E O : Finset ℕ) (c : ℕ → ℕ) (p : ℕ) : Finset ℕ :=
  insert 0 (O.filter fun x => b < x ∧ p ∣ x ∧ ∃ y ∈ E, c y = p ∧ x < y)

lemma pos (b : ℕ) (E O : Finset ℕ) (c : ℕ → ℕ) (p : ℕ) :
    0 < (pool b E O c p).card := card_pos.mpr ⟨0,mem_insert_self _ _⟩

lemma pool_sub (p : ℕ) : pool b E O c p ⊆ insert 0 O :=
  insert_subset_insert 0 (filter_subset _ _)

/-- The interval (b,b+D] contains at most D/p + 1 multiples of p. -/
lemma multiple_bound {A : Finset ℕ} {D : ℕ} (hp : 0 < p)
    (h : ∀ x ∈ A, b < x ∧ p ∣ x ∧ x ≤ b+D) :
    p * (A.card - 1) ≤ D := by
  have sub : A ⊆ (Ioc b (b+D)).filter (fun x => p ∣ x) := by
    intro x hx
    obtain ⟨lo,d,up⟩ := h x hx
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,up⟩,d⟩
  have le := card_le_card sub
  rw [BrunTitchmarsh.card_Ioc_filter_dvd p b (b+D) hp.ne'] at le
  by_cases ha : A.card = 0
  · simp [ha]
  have hl' : A.card - 1 + (b/p+1) ≤ (b+D)/p := by omega
  have up := (Nat.mul_le_mul_left p hl').trans (Nat.mul_div_le _ _)
  rw [mul_add] at up
  have := Nat.lt_mul_div_succ b hp
  omega

lemma capacity (H : Covers b E O c) (hi : i ∈ E) :
    i-b ≤ 2*c i * (pool b E O c (c i)).card := by
  obtain ⟨bi,ei,hp,op,di,force⟩ := H i hi
  let p := c i
  have hp0 : 0 < p := hp.pos
  let n := (i-b)/(2*p)
  let A := pool b E O c (c i)
  have hcount : (range n).card ≤ (A.erase 0).card := by
    apply card_le_card_of_injOn (fun t => i - p * (2*t+1))
    · intro t ht
      have h1 : 2*p*(t+1) ≤ i-b :=
        (Nat.mul_le_mul_left (2*p) (show t+1 ≤ n from mem_range.mp ht)).trans (Nat.mul_div_le _ _)
      have h2 : p * (2*t+1) < i-b := by
        calc
          _ < p*(2*(t+1)) := Nat.mul_lt_mul_of_pos_left (by omega) hp0
          _ = 2*p*(t+1) := by ring
          _ ≤ _ := h1
      let x := i - p*(2*t+1)
      have bx : b < x := by unfold x; omega
      have xi : x < i := Nat.sub_lt (by omega) (by positivity)
      have ox : Odd x := by
        have od := Nat.odd_iff.mp (op.mul (show Odd (2*t+1) from ⟨t,rfl⟩))
        have ev := Nat.even_iff.mp ei
        change p*(2*t+1) % 2 = 1 at od
        exact Nat.odd_iff.mpr (by unfold x; omega)
      have dx : c i ∣ x := Nat.dvd_sub di (dvd_mul_right _ _)
      change x ∈ A.erase 0
      exact mem_erase.mpr ⟨by omega,mem_insert.mpr (.inr (mem_filter.mpr
        ⟨force x bx xi ox dx,bx,dx,i,hi,rfl,xi⟩))⟩
    · intro x hx y hy eq
      have ne (t : ℕ) (ht : t ∈ range n) : p*(2*t+1) ≤ i := by
        calc
          _ ≤ p*(2*(t+1)) := Nat.mul_le_mul_left p (by omega)
          _ = 2*p*(t+1) := by ring
          _ ≤ 2*p*n := Nat.mul_le_mul_left _ (mem_range.mp ht)
          _ ≤ i-b := Nat.mul_div_le _ _
          _ ≤ i := Nat.sub_le _ _
      dsimp only at eq
      have hx' := ne x hx
      have hy' := ne y hy
      have := Nat.eq_of_mul_eq_mul_left hp0 (show p*(2*x+1) = p*(2*y+1) by omega)
      omega
  have mem : 0 ∈ A := mem_insert_self _ _
  rw [card_range,card_erase_of_mem mem] at hcount
  have := card_pos.mpr (show A.Nonempty from ⟨0,mem⟩)
  exact (Nat.lt_mul_div_succ (i-b) (show 0 < 2*p by positivity)).le.trans
    (Nat.mul_le_mul_left _ (show n+1 ≤ A.card by omega))

lemma same (H : Covers b E O c) (hi : i ∈ E) :
    (E.filter (fun j => c j = c i)).card ≤ 3 * (pool b E O c (c i)).card := by
  let A := pool b E O c (c i)
  let F := E.filter fun j => c j = c i
  have p := (H i hi).2.2.1.pos
  have h : c i * (F.card - 1) ≤ 2*c i*A.card := by
    apply multiple_bound (b := b) p
    intro j hj
    obtain ⟨hj,eq⟩ := mem_filter.mp hj
    have cap := capacity H hj
    rw [eq] at cap
    exact ⟨(H j hj).1, eq ▸ (H j hj).2.2.2.2.1, by
      change j ≤ b + 2*c i*(pool b E O c (c i)).card
      omega⟩
  rw [mul_comm 2, mul_assoc] at h
  have hl := Nat.le_of_mul_le_mul_left h p
  have ha : 0 < A.card := pos _ _ _ _ _
  change F.card ≤ 3 * A.card
  omega

lemma overlap (H : Covers b E O c) (hi : i ∈ E) (hj : j ∈ E) (ne : c i ≠ c j) :
    (i-b) * ((pool b E O c (c i) ∩ pool b E O c (c j)).card - 2) ≤
      4 * ((pool b E O c (c i)).card * (pool b E O c (c j)).card) := by
  let A := pool b E O c (c i)
  let B := pool b E O c (c j)
  have pi := (H i hi).2.2.1
  have pj := (H j hj).2.2.1
  have cp := (Nat.coprime_primes pj pi).mpr (Ne.symm ne)
  have h : c j * c i * (((A ∩ B).erase 0).card - 1) ≤ 2*c j*B.card := by
    apply multiple_bound (b := b) (Nat.mul_pos pj.pos pi.pos)
    intro z hz
    obtain ⟨nz,m⟩ := mem_erase.mp hz
    obtain ⟨ma,mb⟩ := mem_inter.mp m
    obtain ⟨_,_,da,_⟩ := mem_filter.mp ((mem_insert.mp ma).resolve_left nz)
    obtain ⟨_,gt,db,t,ht,eq,lt⟩ := mem_filter.mp ((mem_insert.mp mb).resolve_left nz)
    have cap := capacity H ht
    rw [eq] at cap
    refine ⟨gt, cp.mul_dvd_of_dvd_of_dvd db da, ?_⟩
    change z ≤ b + 2*c j*(pool b E O c (c j)).card
    omega
  have zero : 0 ∈ A ∩ B := mem_inter.mpr ⟨mem_insert_self _ _,mem_insert_self _ _⟩
  rw [card_erase_of_mem zero, Nat.sub_sub, mul_assoc (c j), mul_comm 2 (c j),
    mul_assoc (c j)] at h
  have bd := Nat.le_of_mul_le_mul_left h pj.pos
  change (i-b) * ((A ∩ B).card - 2) ≤ 4 * (A.card * B.card)
  calc
    _ ≤ (2*c i*A.card) * ((A ∩ B).card - 2) := Nat.mul_le_mul_right _ (capacity H hi)
    _ = 2*A.card * (c i * ((A ∩ B).card - 2)) := by ring
    _ ≤ 2*A.card * (2*B.card) := Nat.mul_le_mul_left _ bd
    _ = _ := by ring

noncomputable def mass (A : Finset ℕ) (z : ℕ) : ℝ :=
  if z ∈ A then 1 / (A.card : ℝ) else 0

lemma mass_one {A : Finset ℕ} (hs : A ⊆ O) (ha : 0 < A.card) :
    ∑ z ∈ O, mass A z = 1 := by
  have e : O.filter (· ∈ A) = A := by ext; simp; exact fun h => hs h
  simp only [mass, ← sum_filter, e, sum_const, nsmul_eq_mul]
  field_simp

lemma mass_pair {A B : Finset ℕ} (ha : A ⊆ O) :
    ∑ z ∈ O, mass A z * mass B z =
      (↑(A ∩ B).card : ℝ) / ((A.card : ℝ) * B.card) := by
  have e : O.filter (· ∈ A ∩ B) = A ∩ B := by
    ext z
    simp only [mem_filter, mem_inter]
    exact and_iff_right_of_imp fun h => ha h.1
  have eq (z : ℕ) : mass A z * mass B z =
      if z ∈ A ∩ B then (1 : ℝ) / ((A.card : ℝ) * B.card) else 0 := by
    by_cases hx : z ∈ A <;> by_cases hy : z ∈ B <;> simp [mass,hx,hy,mul_comm]
  simp_rw [eq]
  rw [← sum_filter, e, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

lemma energy (H : Covers b E O c) (labels : ∀ i ∈ E, c i ∈ P) :
    ∑ z ∈ insert 0 O, (∑ i ∈ E, mass (pool b E O c (c i)) z)^2 ≤
      11 * (E.card : ℝ) + 18 * (P.card : ℝ)^2 := by
  let A := fun i => pool b E O c (c i)
  let W := fun i => (1 : ℝ) / (A i).card
  let D (i j : ℕ) := if c j = c i then W i else 0
  let B (i j : ℕ) := if j ≤ i then (4 : ℝ) / ((i-b : ℕ) : ℝ) else 0
  have pp (i : ℕ) : 0 < ((A i).card : ℝ) := by
    exact_mod_cast (pos b E O c (c i))
  have bd (i j : ℕ) (hi : i ∈ E) (hj : j ∈ E) (hne : c i ≠ c j) :
      (↑(A i ∩ A j).card : ℝ) / ((A i).card * ((A j).card : ℝ)) ≤
        4 / ((i-b : ℕ) : ℝ) + 2 * W i * W j := by
    have hx : (0 : ℝ) < ((i-b : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (H i hi).1
    have hh : (i-b) * (A i ∩ A j).card ≤ 4*((A i).card*(A j).card)+(i-b)*2 := calc
      _ ≤ (i-b) * (((A i ∩ A j).card - 2)+2) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [mul_add]; exact Nat.add_le_add_right (overlap H hi hj hne) _
    have hh' : ((i-b : ℕ) : ℝ) * (A i ∩ A j).card ≤
        4 * (((A i).card : ℝ) * (A j).card) + ((i-b : ℕ) : ℝ)*2 := by exact_mod_cast hh
    unfold W
    have := pp i
    have := pp j
    field_simp
    linarith only [hh']
  have rowD (i : ℕ) (hi : i ∈ E) : ∑ j ∈ E, D i j ≤ 3 := by
    simp only [D, W, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    rw [div_le_iff₀ (pp i)]
    exact_mod_cast same H hi
  have rowB (i : ℕ) (hi : i ∈ E) : ∑ j ∈ E, B i j ≤ 4 := by
    have hx : (0 : ℝ) < ((i-b : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (H i hi).1
    have le : (E.filter fun j => j ≤ i).card ≤ i-b := by
      have sub : E.filter (· ≤ i) ⊆ Ioc b i :=
        fun j hj => mem_Ioc.mpr ⟨(H j (mem_filter.mp hj).1).1,(mem_filter.mp hj).2⟩
      simpa only [Nat.card_Ioc] using card_le_card sub
    simp only [B, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc]
    rw [div_le_iff₀ hx, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by norm_num)
  have rowW : ∑ i ∈ E, W i ≤ (P.card : ℝ) * 3 := by
    have hw (p : ℕ) (_hp : p ∈ P) : ∑ i ∈ E with c i = p, W i ≤ 3 := by
      by_cases he : ∃ i ∈ E, c i = p
      · obtain ⟨i,hi,rfl⟩ := he
        refine le_trans (le_of_eq ?_) (rowD i hi)
        unfold D
        rw [← sum_filter]
        exact sum_congr rfl fun j hj => by simp only [W,A,(mem_filter.mp hj).2]
      · have he' : (E.filter fun j => c j = p) = ∅ := by
          ext j
          simp only [mem_filter, notMem_empty, iff_false]
          exact fun h => he ⟨j,h⟩
        rw [he',sum_empty]
        norm_num
    rw [← sum_fiberwise_of_maps_to labels W]
    simpa using sum_le_sum hw
  have pair (i : ℕ) (hi : i ∈ E) (j : ℕ) (hj : j ∈ E) :
      ∑ z ∈ insert 0 O, mass (A i) z * mass (A j) z ≤
        D i j + B i j + B j i + 2 * W i * W j := by
    rw [mass_pair (show A i ⊆ insert 0 O from pool_sub _)]
    have bn (x y : ℕ) : 0 ≤ B x y := by unfold B; split <;> positivity
    by_cases e : c j = c i
    · have eq : A j = A i := by simp only [A,e]
      rw [eq, inter_self, show D i j = W i from if_pos e]
      have he : ((A i).card : ℝ) / ((A i).card * ((A i).card : ℝ)) = W i := by
        unfold W
        have := pp i
        field_simp
      have wn : 0 ≤ 2 * W i * W j := by unfold W; positivity
      linarith only [he,bn i j,bn j i,wn]
    · rw [show D i j = 0 from if_neg e, zero_add]
      rcases le_total j i with h|h
      · rw [show B i j = 4 / ((i-b : ℕ) : ℝ) from if_pos h]
        linarith only [bd i j hi hj (Ne.symm e),bn j i]
      · rw [show B j i = 4 / ((j-b : ℕ) : ℝ) from if_pos h, inter_comm, mul_comm]
        linarith only [bd j i hj hi e,bn i j]
  have hd : ∑ i ∈ E, ∑ j ∈ E, D i j ≤ (E.card : ℝ) * 3 := by
    simpa using sum_le_sum rowD
  have hb : ∑ i ∈ E, ∑ j ∈ E, B i j ≤ (E.card : ℝ) * 4 := by
    simpa using sum_le_sum rowB
  have hw : ∑ i ∈ E, ∑ j ∈ E, 2 * W i * W j ≤ 18 * (P.card : ℝ)^2 := by
    calc
      _ = 2 * (∑ i ∈ E, W i)^2 := by
        simp only [← Finset.mul_sum,← Finset.sum_mul,sq]
        ring
      _ ≤ 2 * ((P.card : ℝ)*3)^2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (sum_nonneg fun _ _ => by unfold W; positivity) rowW 2) (by norm_num)
      _ = _ := by ring
  change ∑ z ∈ insert 0 O, (∑ i ∈ E, mass (A i) z)^2 ≤ _
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ E, ∑ j ∈ E, (D i j + B i j + B j i + 2 * W i * W j) := by
      apply sum_le_sum
      intro i hi
      rw [sum_comm]
      exact sum_le_sum (pair i hi)
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j => B j i)]
      linarith only [hd,hb,hw]

theorem packing (H : Covers b E O c) (labels : ∀ i ∈ E, c i ∈ P) :
    E.card ≤ 29 * (O.card+1) + P.card^2 := by
  by_cases he : E.card ≤ P.card^2
  · omega
  have hl : (P.card : ℝ)^2 ≤ E.card := by exact_mod_cast le_of_not_ge he
  let f := fun z => ∑ i ∈ E, mass (pool b E O c (c i)) z
  have total : ∑ z ∈ insert 0 O, f z = (E.card : ℝ) := by
    unfold f
    rw [sum_comm]
    have eq (i : ℕ) (_hi : i ∈ E) : ∑ z ∈ insert 0 O, mass (pool b E O c (c i)) z = 1 :=
      mass_one (pool_sub _) (pos _ _ _ _ _)
    simpa using sum_congr (s₂ := E) rfl eq
  have cauchy : (E.card : ℝ)^2 ≤ ((insert 0 O).card : ℝ) * ∑ z ∈ insert 0 O, f z ^ 2 := by
    simpa [total] using sum_mul_sq_le_sq_mul_sq (insert 0 O) (fun _ => (1 : ℝ)) f
  have up : ∑ z ∈ insert 0 O, f z ^ 2 ≤ 29 * (E.card : ℝ) :=
    (energy H labels).trans (by linarith only [hl])
  have h := cauchy.trans (mul_le_mul_of_nonneg_left up (Nat.cast_nonneg _))
  have hp : (0 : ℝ) < E.card := by exact_mod_cast (show 0 < E.card by omega)
  have hr : (E.card : ℝ) ≤ 29 * (insert 0 O).card := by nlinarith only [hp,h]
  have hn : E.card ≤ 29 * (insert 0 O).card := by exact_mod_cast hr
  have := card_insert_le 0 O
  omega

lemma unique_large_factor {x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (bp : M < p ^ 2) (bq : M < q ^ 2) (px : p ∣ x) (qx : q ∣ x)
    (hx : 0 < x) (bound : x ≤ M) : p = q := by
  by_contra h
  have dv := ((Nat.coprime_primes hp hq).mpr h).mul_dvd_of_dvd_of_dvd px qx
  have le := (Nat.le_of_dvd hx dv).trans bound
  rcases le_total p q with l | l
  · rw [sq] at bp
    exact bp.not_ge ((Nat.mul_le_mul_left p l).trans le)
  · rw [sq] at bq
    exact bq.not_ge ((Nat.mul_le_mul_right q l).trans le)

/-- For each large prime at most one entry loses its preceding odd
multiple at the cutoff. The other entries use distinct odd multiples. -/
lemma large (H : Covers b E O c) (big : ∀ i ∈ E, M < c i ^ 2)
    (bound : ∀ i ∈ E, i ≤ M) : E.card ≤ M.primesLE.card + O.card := by
  let near := fun i => i ≤ b + c i
  have easy : (E.filter near).card ≤ M.primesLE.card := by
    apply card_le_card_of_injOn c
    · intro i hi
      obtain ⟨hi,_⟩ := mem_filter.mp hi
      obtain ⟨lt,_,pi,_,dv,_⟩ := H i hi
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by omega) dv).trans (bound i hi),pi⟩
    · have le (i j : ℕ) (hi : i ∈ E.filter near) (hj : j ∈ E.filter near)
          (eq : c i = c j) : i ≤ j := by
        obtain ⟨hi,h⟩ := mem_filter.mp hi
        obtain ⟨hj,_⟩ := mem_filter.mp hj
        have bj := (H j hj).1
        have di := (H i hi).2.2.2.2.1
        have dj := (H j hj).2.2.2.2.1
        rw [eq] at di
        unfold near at h
        by_contra! gt
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) (Nat.dvd_sub di dj)
        omega
      exact fun i hi j hj eq => le_antisymm (le i j hi hj eq) (le j i hj hi eq.symm)
  let f := fun i => i - c i
  have far (i : ℕ) (hi : i ∈ E.filter (fun i => ¬ near i)) :
      b < f i ∧ f i < i ∧ c i ∣ f i ∧ f i ∈ O := by
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    unfold near at hn
    obtain ⟨_,ei,pi,op,di,force⟩ := H i hi
    have lt : b < f i := by unfold f; omega
    have fi : f i < i := Nat.sub_lt (by omega) pi.pos
    have od : Odd (f i) := by
      have := Nat.even_iff.mp ei
      have := Nat.odd_iff.mp op
      exact Nat.odd_iff.mpr (by unfold f; omega)
    have dv : c i ∣ f i := Nat.dvd_sub di (dvd_refl _)
    exact ⟨lt,fi,dv,force _ lt fi od dv⟩
  have hard : (E.filter (fun i => ¬ near i)).card ≤ O.card := by
    apply card_le_card_of_injOn f
    · exact fun i hi => (far i hi).2.2.2
    · intro i hi j hj eq
      obtain ⟨lt,fi,di,_⟩ := far i hi
      obtain ⟨lt',_,dj,_⟩ := far j hj
      have hi' := (mem_filter.mp hi).1
      have hj' := (mem_filter.mp hj).1
      rw [← eq] at dj
      have same := unique_large_factor (H i hi').2.2.1 (H j hj').2.2.1
        (big i hi') (big j hj') di dj (by omega) (fi.le.trans (bound i hi'))
      unfold f at eq lt lt'
      omega
  rw [← card_filter_add_card_filter_not (s := E) near]
  exact Nat.add_le_add easy hard

theorem count (H : Covers b E O c) (bound : ∀ i ∈ E, i ≤ M) :
    E.card ≤ 30 * O.card + 29 + M.primesLE.card +
      (⌊Real.sqrt M⌋₊.primesLE.card)^2 := by
  let small := fun i => c i ^ 2 ≤ M
  have sub {F : Finset ℕ} (hf : F ⊆ E) : Covers b F O c :=
    fun i hi => H i (hf hi)
  have labels : ∀ i ∈ E.filter small, c i ∈ ⌊Real.sqrt M⌋₊.primesLE := by
    intro i hi
    obtain ⟨hi,le⟩ := mem_filter.mp hi
    refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_,(H i hi).2.2.1⟩
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (show c i ^ 2 ≤ M from le)
  have h1 := packing (sub (filter_subset _ _)) labels
  have h2 := large (sub (filter_subset (fun i => ¬ small i) E)) (M := M)
    (fun i hi => lt_of_not_ge (mem_filter.mp hi).2)
    (fun i hi => bound i (mem_filter.mp hi).1)
  rw [← card_filter_add_card_filter_not (s := E) small]
  omega

end EvenTail

end

section
/-!
# Two estimates for the prime labels

A coarse numerical form of Mathlib's Chebyshev bound suffices.
-/

open Finset

namespace EvenTail

lemma prime_count (r : ℝ) (hr : 1 < r) :
    (⌊r⌋₊.primesLE.card : ℝ) * Real.log r ≤ 6 * r := by
  have zr : 0 ≤ r := by linarith
  have lg : 0 < Real.log r := Real.log_pos hr
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have hh := Chebyshev.pi_le_log4_mul_div hr
  rw [Real.log_sqrt zr] at hh
  have step := (le_div_iff₀ (half_pos lg)).mp (sub_le_iff_le_add.mpr hh)
  have aux := Real.log_le_self (Real.sqrt_nonneg r)
  rw [Real.log_sqrt zr] at aux
  have sqr := mul_le_mul_of_nonneg_left aux (Real.sqrt_nonneg r)
  rw [← sq, Real.sq_sqrt zr] at sqr
  rw [Nat.primesLE_card_eq_primeCounting]
  linarith only [step,sqr,mul_le_mul_of_nonneg_right h4 zr]

lemma prime_square (r : ℝ) (hr : 1 < r) :
    (⌊Real.sqrt r⌋₊.primesLE.card : ℝ)^2 * Real.log r ≤ 12*r := by
  have zr : 0 ≤ r := by linarith
  have hs : 1 < Real.sqrt r := by
    nlinarith only [Real.sq_sqrt zr, Real.sqrt_nonneg r, hr]
  have h := prime_count _ hs
  rw [Real.log_sqrt zr] at h
  have small (t : ℕ) : t.primesLE.card ≤ t := by
    have sub : t.primesLE ⊆ Icc 1 t := fun a ha =>
      mem_Icc.mpr ⟨(Nat.mem_primesLE.mp ha).2.pos,(Nat.mem_primesLE.mp ha).1⟩
    simpa using card_le_card sub
  have le : (⌊Real.sqrt r⌋₊.primesLE.card : ℝ) ≤ Real.sqrt r :=
    (Nat.cast_le.mpr (small _)).trans (Nat.floor_le (Real.sqrt_nonneg r))
  have m := mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg (α := ℝ) ⌊Real.sqrt r⌋₊.primesLE.card)
  have s := mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg r)
  rw [← sq,Real.sq_sqrt zr] at s
  linarith only [m,s]

end EvenTail

end

section
/-!
# Uniform upper tail in A373623
-/

open Finset OMA.S_oeis_a373623 OMA.R_oeis_a373623_R2 PrefixBound

namespace EvenTail

lemma tail_count (k b : ℕ) (hb : 4 ≤ b) (eb : Even b) (miss : b ∉ terms k) :
    ((terms k).toFinset.filter (fun y => b < y)).card ≤
      31 * (OddTail.high k b).card + 29 + (24000*b).primesLE.card +
        (⌊Real.sqrt (↑(24000*b : ℕ))⌋₊.primesLE.card)^2 := by
  let T := (terms k).toFinset.filter (fun y => b < y)
  let E := T.filter Even
  let O := OddTail.high k b
  have part : E.card + O.card = T.card := by
    have h : T.filter (fun y => ¬Even y) = O := by
      ext y
      simp only [T,O,OddTail.high,mem_filter,Nat.not_even_iff_odd,and_assoc]
    rw [← h]
    exact card_filter_add_card_filter_not Even
  have pick (y : ℕ) (hy : y ∈ E) :
      ∃ p : ℕ, b < y ∧ Even y ∧ p.Prime ∧ Odd p ∧ p ∣ y ∧
        ∀ x : ℕ, b < x → x < y → Odd x → p ∣ x → x ∈ O := by
    obtain ⟨mem,ev⟩ := mem_filter.mp hy
    obtain ⟨hm,gt⟩ := mem_filter.mp mem
    obtain ⟨j,hj,hv⟩ := generated (by omega) (List.mem_toFinset.mp hm)
    obtain ⟨p,pr,dt,dy⟩ := via_prime j
    have un : b ∉ terms j := fun h => miss (prefix_mono hj.le h)
    have op : Odd p := by
      apply pr.odd_of_ne_two
      intro eq
      rw [eq] at dt
      have := OddTail.eligible hb eb un (even_iff_two_dvd.mpr dt)
      omega
    rw [hv] at dy
    refine ⟨p,gt,ev,pr,op,dy,?_⟩
    intro x bx xy ox dx
    have forced' := forced pr.one_lt dt (by omega) dx (by omega)
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (prefix_mono hj.le forced'),bx,ox⟩
  choose! c hc using pick
  have bd : ∀ i ∈ E, i ≤ 24000*b := fun i hi =>
    prefix_bound hb eb miss i (List.mem_toFinset.mp (mem_filter.mp (mem_filter.mp hi).1).1)
  have le := count (show Covers b E O c from hc) bd
  change T.card ≤ 31 * O.card + _ + _ + _
  omega

theorem tail_bound (k b : ℕ) (hb : 4 ≤ b) (eb : Even b) (miss : b ∉ terms k) :
    (((terms k).toFinset.filter (fun y => b < y)).card : ℝ) * Real.log b ≤
      72000000 * (b : ℝ) := by
  let M : ℕ := 24000*b
  let T := (terms k).toFinset.filter (fun y => b < y)
  let O := OddTail.high k b
  have le : (T.card : ℝ) ≤ 31 * (O.card : ℝ) + 29 + M.primesLE.card +
      (⌊Real.sqrt M⌋₊.primesLE.card : ℝ)^2 := by exact_mod_cast tail_count k b hb eb miss
  have bm : (b : ℝ) ≤ M := by exact_mod_cast (show b ≤ M by unfold M; omega)
  have hb' : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hm := hb'.trans_le bm
  have logle := Real.log_le_log (show (0:ℝ) < b by linarith) bm
  have h1 : (M.primesLE.card : ℝ) * Real.log b ≤ 6 * M := by
    have := prime_count M hm
    rw [Nat.floor_natCast] at this
    exact (mul_le_mul_of_nonneg_left logle (by positivity)).trans this
  have h2 : (⌊Real.sqrt M⌋₊.primesLE.card : ℝ)^2 * Real.log b ≤ 12 * M :=
    (mul_le_mul_of_nonneg_left logle (by positivity)).trans (prime_square M hm)
  have odd : (O.card : ℝ) * Real.log b ≤ 2304008 * (b : ℝ) := OddTail.odd_tail k b hb eb miss
  have eq : (M : ℝ) = 24000*(b : ℝ) := by unfold M; push_cast; rfl
  refine (mul_le_mul_of_nonneg_right le (Real.log_pos hb').le).trans ?_
  linarith only [odd,h1,h2,eq,Real.log_le_self (Nat.cast_nonneg b),hb']

end EvenTail

end

section
/-!
# Primes whose multiples fill a window

Let S contain H entries. For each prime p under consideration, S
contains the whole row of multiples of p in (b,b+d]. If H ≤ d/8,
the sum of d/p is small. Pair overlaps cost d/(pr) plus one per
pair for small primes. For primes above the square root the rows
are disjoint.
-/

open Finset

namespace WindowPrimes

variable {b d p q M : ℕ} {P S : Finset ℕ}

def row (b d p : ℕ) := (Ioc b (b+d)).filter (fun y => p ∣ y)

noncomputable def weight (d p : ℕ) : ℝ := (d:ℝ) / p

noncomputable def total (d : ℕ) (P : Finset ℕ) := ∑ p ∈ P, weight d p

lemma weight_nonneg (d p : ℕ) : 0 ≤ weight d p := by unfold weight; positivity

lemma weight_le (hp : 0 < p) (b d : ℕ) :
    weight d p ≤ ((row b d p).card : ℝ) + 1 := by
  have h : d ≤ ((row b d p).card + 1) * p := by
    unfold row
    rw [BrunTitchmarsh.card_Ioc_filter_dvd _ _ _ hp.ne']
    have le : b / p ≤ (b+d)/p := Nat.div_le_div_right (by omega)
    have mul := Nat.mul_div_le b p
    have up := Nat.lt_mul_div_succ (b+d) hp
    rw [mul_add,mul_one] at up
    rw [mul_comm,mul_add,Nat.mul_sub,mul_one]
    omega
  rw [weight,div_le_iff₀ (by exact_mod_cast hp : (0:ℝ) < p)]
  exact_mod_cast h

lemma card_multiple {A : Finset ℕ} (hp : 0 < p)
    (h : ∀ x ∈ A, b < x ∧ p ∣ x ∧ x ≤ b+d) :
    (A.card : ℝ) ≤ weight d p + 1 := by
  have hl := EvenTail.multiple_bound hp h
  have z : p * A.card ≤ d + p := by
    calc
      _ ≤ p * (A.card - 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [mul_add,mul_one]; omega
  have zr : (p:ℝ) * A.card ≤ d + (p:ℝ) := by exact_mod_cast z
  rw [weight,← sub_le_iff_le_add, le_div_iff₀ (by exact_mod_cast hp : (0:ℝ) < p)]
  linarith only [zr]

lemma weight_sum (pr : ∀ p ∈ P, Nat.Prime p) (b d : ℕ) :
    total d P ≤ (∑ p ∈ P, ((row b d p).card : ℝ)) + P.card := by
  simpa [total,sum_add_distrib] using
    sum_le_sum (s := P) (fun p hp => weight_le (pr p hp).pos b d)

lemma scalar {L W N H D : ℝ} (hl : 0 ≤ L) (hh : 0 ≤ H)
    (hd : 0 < D) (low : 8*H ≤ D) (hw : 0 ≤ W) (bound : W ≤ L + N)
    (second : L^2 ≤ H * (L + N^2 + W^2/D)) :
    W ≤ 5 * (H + N^2 + 1) := by
  have cost : H * (W^2/D) ≤ W^2/8 := by
    rw [← mul_div_assoc, div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_right low (sq_nonneg W)]
  have small : W^2 ≤ 2*L^2 + 2*N^2 := by
    nlinarith only [pow_le_pow_left₀ hw bound 2,sq_nonneg (L-N)]
  have s : L ≤ 4*(H + N^2 + 1) := by
    by_contra! gt
    have h1 : 4*H ≤ L := by linarith only [gt,sq_nonneg N]
    have h2 : 4*N^2 ≤ L := by linarith only [gt,hh]
    have h3 : 1 < L := by linarith only [gt,hh,sq_nonneg N]
    linarith only [second,cost,small,h3,mul_le_mul_of_nonneg_right h1 hl,
      mul_le_mul_of_nonneg_left h2 hh,h2,mul_lt_mul_of_pos_right h3 (show 0 < L by linarith)]
  nlinarith only [s,bound,hh,sq_nonneg (N-1)]

lemma second_moment (hd : 0 < d) (pr : ∀ p ∈ P, Nat.Prime p)
    (rows : ∀ p ∈ P, row b d p ⊆ S) :
    (∑ p ∈ P, ((row b d p).card:ℝ))^2 ≤ (S.card:ℝ) *
      ((∑ p ∈ P, ((row b d p).card:ℝ)) + (P.card:ℝ)^2 + (total d P)^2/d) := by
  let I := fun p x => if x ∈ row b d p then (1:ℝ) else 0
  let f := fun x => ∑ p ∈ P, I p x
  have eq (p : ℕ) (hp : p ∈ P) : ∑ x ∈ S, I p x = ((row b d p).card:ℝ) := by
    have e : S.filter (· ∈ row b d p) = row b d p := by
      ext x
      simp only [mem_filter]
      exact and_iff_right_of_imp fun h => rows p hp h
    simp only [I,← sum_filter,e,sum_const,nsmul_eq_mul,mul_one]
  have sumf : ∑ x ∈ S, f x = ∑ p ∈ P, ((row b d p).card:ℝ) := by
    unfold f
    rw [sum_comm]
    exact sum_congr rfl eq
  have cs : (∑ x ∈ S, f x)^2 ≤ (S.card:ℝ) * ∑ x ∈ S, f x^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f
  rw [sumf] at cs
  refine cs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have pair (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) :
      ∑ x ∈ S, I p x * I q x ≤
        (if q = p then ((row b d p).card:ℝ) else 0) + 1 + weight d p * weight d q/d := by
    have id (x : ℕ) : I p x * I q x =
        if x ∈ row b d p ∩ row b d q then (1:ℝ) else 0 := by
      by_cases ep : x ∈ row b d p <;> by_cases eq : x ∈ row b d q <;> simp [I,ep,eq]
    simp_rw [id]
    have e : S.filter (· ∈ row b d p ∩ row b d q) = row b d p ∩ row b d q := by
      ext x
      rw [mem_filter]
      exact and_iff_right_of_imp fun h => rows p hp (mem_inter.mp h).1
    rw [← sum_filter,e,sum_const,nsmul_eq_mul,mul_one]
    by_cases same : q = p
    · rw [if_pos same,same,inter_self]
      have := weight_nonneg d p
      exact (le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_right (by positivity))
    rw [if_neg same,zero_add,add_comm]
    have pp := (pr p hp).pos
    have pq := (pr q hq).pos
    have cp := (Nat.coprime_primes (pr p hp) (pr q hq)).mpr (Ne.symm same)
    have equal : weight d p * weight d q/d = weight d (p*q) := by
      unfold weight
      rw [Nat.cast_mul]
      field_simp
    rw [equal]
    apply card_multiple (b := b) (Nat.mul_pos pp pq)
    intro x hx
    obtain ⟨l,r⟩ := mem_inter.mp hx
    obtain ⟨hx,dx⟩ := mem_filter.mp l
    exact ⟨(mem_Ioc.mp hx).1,cp.mul_dvd_of_dvd_of_dvd dx (mem_filter.mp r).2,(mem_Ioc.mp hx).2⟩
  unfold f
  simp_rw [sq,sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((if q = p then ((row b d p).card:ℝ) else 0) +
        1 + weight d p * weight d q/d) := by
      apply sum_le_sum
      intro p hp
      rw [sum_comm]
      exact sum_le_sum (pair p hp)
    _ = _ := by
      have diag : ∑ p ∈ P, ∑ q ∈ P, (if q = p then ((row b d p).card:ℝ) else 0) =
          ∑ p ∈ P, ((row b d p).card:ℝ) := by
        apply sum_congr rfl
        intro p hp
        simp [hp]
      simp only [sum_add_distrib,diag,← sum_div,sum_const,nsmul_eq_mul,mul_one]
      rw [total, sum_mul_sum]

lemma small (hd : 0 < d) (pr : ∀ p ∈ P, Nat.Prime p)
    (rows : ∀ p ∈ P, row b d p ⊆ S) (low : 8*S.card ≤ d) :
    total d P ≤ 5 * ((S.card:ℝ) + (P.card:ℝ)^2 + 1) := by
  apply scalar (L := ∑ p ∈ P, ((row b d p).card:ℝ)) (D := d)
  · positivity
  · positivity
  · positivity
  · exact_mod_cast low
  · exact sum_nonneg (fun _ _ => weight_nonneg _ _)
  · exact weight_sum pr b d
  · exact second_moment hd pr rows

lemma large (bd : b+d ≤ M) (pr : ∀ p ∈ P, Nat.Prime p)
    (rows : ∀ p ∈ P, row b d p ⊆ S) (big : ∀ p ∈ P, M < p^2) :
    total d P ≤ (S.card : ℝ) + P.card := by
  have sub : P.biUnion (row b d) ⊆ S := by
    intro y hy
    obtain ⟨p,hp,ht⟩ := mem_biUnion.mp hy
    exact rows p hp ht
  have dis : (↑P : Set ℕ).PairwiseDisjoint (row b d) := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro y yp yq
    obtain ⟨h,dy⟩ := mem_filter.mp yp
    obtain ⟨l,r⟩ := mem_Ioc.mp h
    exact ne (EvenTail.unique_large_factor (pr p hp) (pr q hq) (big p hp) (big q hq)
      dy (mem_filter.mp yq).2 (by omega) (by omega))
  have le := card_le_card sub
  rw [card_biUnion dis] at le
  refine (weight_sum pr b d).trans (add_le_add_left ?_ _)
  exact_mod_cast le

theorem total_bound (hd : 0 < d) (bd : b+d ≤ M) (sub : P ⊆ M.primesLE)
    (rows : ∀ p ∈ P, row b d p ⊆ S) (low : 8*S.card ≤ d) :
    total d P ≤ 6*(S.card:ℝ) + 5*(⌊Real.sqrt M⌋₊.primesLE.card:ℝ)^2 +
      M.primesLE.card + 5 := by
  let A := P.filter fun p => p^2 ≤ M
  let B := P.filter fun p => ¬ p^2 ≤ M
  have pr (p : ℕ) (hp : p ∈ P) := (Nat.mem_primesLE.mp (sub hp)).2
  have a := small hd (P := A) (fun p hp => pr p (mem_filter.mp hp).1)
    (fun p hp => rows p (mem_filter.mp hp).1) low
  have c := large bd (P := B) (fun p hp => pr p (mem_filter.mp hp).1)
    (fun p hp => rows p (mem_filter.mp hp).1) (fun _ hp => lt_of_not_ge (mem_filter.mp hp).2)
  have asub : A ⊆ ⌊Real.sqrt M⌋₊.primesLE := by
    intro p hp
    obtain ⟨mem,le⟩ := mem_filter.mp hp
    refine Nat.mem_primesLE.mpr ⟨Nat.le_floor (Real.le_sqrt_of_sq_le ?_),pr p mem⟩
    exact_mod_cast le
  have bsub : B ⊆ M.primesLE := (filter_subset _ _).trans sub
  have a' := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) A.card)
    (Nat.cast_le.mpr (card_le_card asub)) 2
  have c' := Nat.cast_le (α := ℝ) |>.mpr (card_le_card bsub)
  have part : total d A + total d B = total d P :=
    sum_filter_add_sum_filter_not _ (fun p => p^2 ≤ M) _
  linarith only [part,a,c,a',c']

end WindowPrimes

end

section
/-!
# Testing odd multiples in the next window

Assume the odd multiples y of q in a test interval of length d have
already appeared. Their distinct targets are coprime to all missing
values in the preceding window. If q divides a target, divide it by q
and use the translated interval sieve. Otherwise some active prime
divides y/q, and the preceding second moment controls its frequency.
-/

open Finset

namespace WindowPrimes

variable {b d p q M N : ℕ} {S A : Finset ℕ} {f : ℕ → ℕ}

def tests (b d q : ℕ) := (row (b+d) d q).filter Odd

lemma test_count (hq : q.Prime) (oq : Odd q) (b d : ℕ) :
    (d:ℝ) ≤ 2 * q * (((tests b d q).card:ℝ) + 2) := by
  let R := row (b+d) d q
  let F := R.filter (fun y => ¬Odd y)
  have h : (F.card:ℝ) ≤ weight d (2*q) + 1 := by
    apply card_multiple (b := b+d) (Nat.mul_pos (by decide) hq.pos)
    intro x hx
    obtain ⟨hr,no⟩ := mem_filter.mp hx
    obtain ⟨m,dv⟩ := mem_filter.mp hr
    have cp : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr
      (fun e => Nat.not_even_iff_odd.mpr oq (e ▸ (by decide : Even 2)))
    exact ⟨(mem_Ioc.mp m).1,cp.mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp no)) dv,(mem_Ioc.mp m).2⟩
  have eq : ((tests b d q).card:ℝ) + F.card = R.card := by
    exact_mod_cast (card_filter_add_card_filter_not (s := R) Odd)
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have le : (d:ℝ) ≤ ((R.card:ℝ)+1)*q := (div_le_iff₀ qp).mp (weight_le hq.pos (b+d) d)
  rw [weight, Nat.cast_mul,Nat.cast_ofNat, ← sub_le_iff_le_add,
    le_div_iff₀ (by positivity)] at h
  linarith only [congrArg (fun t : ℝ => t * q) eq,h,le]

/-- A distinct label for every test value. Every small multiple of
a prime dividing the label was forced before the test value appeared. -/
def Labelled (b d M : ℕ) (S A : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  Set.InjOn f A ∧ ∀ y ∈ A, 0 < f y ∧ f y ≤ M ∧
    (∃ p : ℕ, p.Prime ∧ p ∣ f y ∧ p ∣ y) ∧
    ∀ p : ℕ, p.Prime → p ∣ f y → row b d p ⊆ S

def active (b d N : ℕ) (S : Finset ℕ) :=
  N.primesLE.filter (fun p => row b d p ⊆ S)

lemma other (hq : q.Prime) (H : Labelled b d M S A f)
    (sub : A ⊆ row (b+d) d q) (ym : b+d+d ≤ M) (nd : ∀ y ∈ A, ¬q ∣ f y) :
    (q:ℝ) * A.card ≤ total d (active b d (M/q) S) +
      q * ((M/q).primesLE.card : ℝ) := by
  let P := active b d (M/q) S
  let g := fun p => row (b+d) d (p*q)
  have qp := hq.pos
  have cover : A ⊆ P.biUnion g := by
    intro y hy
    obtain ⟨_,_,⟨p,hp,ht,dy⟩,rows⟩ := H.2 y hy
    have ne : p ≠ q := fun eq => nd y hy (eq ▸ ht)
    obtain ⟨mem,dq⟩ := mem_filter.mp (sub hy)
    obtain ⟨lo,hi⟩ := mem_Ioc.mp mem
    have dv := ((Nat.coprime_primes hp hq).mpr ne).mul_dvd_of_dvd_of_dvd dy dq
    have le := (Nat.le_of_dvd (by omega : 0 < y) dv).trans (hi.trans ym)
    have ps : p ∈ P := mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_div_iff_mul_le qp).mpr le,hp⟩,rows p hp ht⟩
    exact mem_biUnion.mpr ⟨p,ps,mem_filter.mpr ⟨mem,dv⟩⟩
  have individual (p : ℕ) (hp : p ∈ P) :
      (q:ℝ) * (g p).card ≤ weight d p + q := by
    have pp := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos
    have h : ((g p).card:ℝ) ≤ weight d (p*q) + 1 := by
      apply card_multiple (b := b+d) (Nat.mul_pos pp qp)
      intro y hy
      obtain ⟨mem,dv⟩ := mem_filter.mp hy
      exact ⟨(mem_Ioc.mp mem).1,dv,(mem_Ioc.mp mem).2⟩
    have eq : (q:ℝ)*weight d (p*q) = weight d p := by
      unfold weight
      rw [Nat.cast_mul]
      field_simp
    linarith only [eq,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q)]
  have le : (A.card:ℝ) ≤ ∑ p ∈ P, ((g p).card:ℝ) := by
    exact_mod_cast (card_le_card cover).trans card_biUnion_le
  have cp : (P.card:ℝ) ≤ (M/q).primesLE.card := by
    exact_mod_cast card_le_card (show P ⊆ (M/q).primesLE from filter_subset _ _)
  refine (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg q)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum individual).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (P.card:ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left cp (Nat.cast_nonneg _))

/-- Removing a shared factor q preserves distinctness of the targets.
Their quotients are coprime to all missing values in the first window. -/
lemma shared (hq : 0 < q) (H : Labelled b d M S A f) (low : 8*S.card ≤ d)
    (hd : 0 < d) (hn : 1 ≤ M/q) (dv : ∀ y ∈ A, q ∣ f y) :
    (A.card:ℝ) * Real.log (min (M/q) d : ℕ) ≤ 24 * ((M/q:ℕ):ℝ) := by
  let g := fun y => f y / q
  let U := A.image g
  let V := Ioc b (b+d) \ S
  have inj : Set.InjOn g A := by
    intro i hi j hj eq
    apply H.1 hi hj
    have a : g i * q = f i := Nat.div_mul_cancel (dv i hi)
    have b : g j * q = f j := Nat.div_mul_cancel (dv j hj)
    rw [eq,b] at a
    exact a.symm
  have sub : U ⊆ Ioc 0 (0 + M/q) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨pos,le,_⟩ := H.2 y hy
    rw [zero_add]
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd pos (dv y hy)) hq,
      Nat.div_le_div_right le⟩
  have cross (u : ℕ) (hu : u ∈ U) (v : ℕ) (hv : v ∈ V) : Nat.Coprime u v := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hv
    apply Nat.Coprime.of_dvd_left (show g y ∣ f y from Nat.div_dvd_of_dvd (dv y hy))
    by_contra h
    obtain ⟨p,hp,ht,dp⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact miss ((H.2 y hy).2.2.2 p hp ht (mem_filter.mpr ⟨mem,dp⟩))
  have dense : d ≤ 2*V.card := by
    have h := card_sdiff_add_card_inter (Ioc b (b+d)) S
    have le : (Ioc b (b+d) ∩ S).card ≤ S.card := card_le_card inter_subset_right
    rw [Nat.card_Ioc] at h
    unfold V
    omega
  have h := OMA.IntervalSieve.translated 0 b (M/q) d hn hd U V sub sdiff_subset cross
  have eq : U.card = A.card := card_image_iff.mpr inj
  rw [eq] at h
  have dense' : (d:ℝ) ≤ 2 * (V.card:ℝ) := by exact_mod_cast dense
  have nn := mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card)
    (Real.log_natCast_nonneg (min (M/q) d))
  apply le_of_mul_le_mul_right _ (show 0 < (d:ℝ) by positivity)
  linarith only [h,mul_le_mul_of_nonneg_left dense' nn]

lemma log_comparison (he : 0 < b) (le : b ≤ N^2) :
    Real.log b ≤ 2 * Real.log N := by
  have h := Real.log_le_log (show (0:ℝ) < b by positivity)
    (show (b:ℝ) ≤ (N:ℝ)^2 by exact_mod_cast le)
  rw [Real.log_pow] at h
  norm_num at h
  exact h

lemma quotient_size (hq : 0 < q) (qm : q^2 ≤ M) (bm : 2*b ≤ M) :
    q ≤ M/q ∧ b ≤ (M/q)^2 := by
  have qn := (Nat.le_div_iff_mul_le hq).mpr (show q*q ≤ M by rwa [← sq])
  have h := Nat.lt_mul_div_succ M hq
  have hl : M < 2*((M/q)*(M/q)) := by
    calc
      M < q*(M/q+1) := h
      _ ≤ (M/q) * (2*(M/q)) := Nat.mul_le_mul qn (by omega)
      _ = _ := by ring
  exact ⟨qn,by rw [sq]; omega⟩

lemma scaled_total {P : Finset ℕ} (hd : 0 < d) (bd : b+d ≤ M) (hb : 4 ≤ b)
    (sub : P ⊆ M.primesLE) (rows : ∀ p ∈ P, row b d p ⊆ S) (low : 8*S.card ≤ d) :
    total d P * Real.log b ≤ 6 * (S.card:ℝ) * Real.log b + 71 * (M:ℝ) := by
  have base := total_bound hd bd sub rows low
  have bm : (b:ℝ) ≤ M := by exact_mod_cast (show b ≤ M by omega)
  have hm : (1:ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have up := Real.log_le_log (show (0:ℝ) < b by positivity) bm
  have x := EvenTail.prime_count M hm
  rw [Nat.floor_natCast] at x
  have y := EvenTail.prime_square M hm
  have logB := (Real.log_le_self (Nat.cast_nonneg b)).trans bm
  linarith only [mul_le_mul_of_nonneg_right base (Real.log_natCast_nonneg b),x,y,logB,
    mul_le_mul_of_nonneg_left up (Nat.cast_nonneg M.primesLE.card),
    mul_le_mul_of_nonneg_left up (sq_nonneg (⌊Real.sqrt M⌋₊.primesLE.card:ℝ))]

lemma restrict {F : Finset ℕ} (H : Labelled b d M S A f) (sub : F ⊆ A) :
    Labelled b d M S F f :=
  ⟨fun _ hi _ hj eq => H.1 (sub hi) (sub hj) eq, fun y hy => H.2 y (sub hy)⟩

/-- A complete interval of odd q-multiples would have to be short. -/
theorem short (hb : 4 ≤ b) (hd : 0 < d) (bd : b ≤ d^2) (ym : b+d+d ≤ M)
    (bm : 2*b ≤ M) (hq : q.Prime) (oq : Odd q) (qm : q^2 ≤ M)
    (H : Labelled b d M S (tests b d q) f) (low : 8*S.card ≤ d) :
    (d:ℝ) * Real.log b ≤ 12 * (S.card:ℝ) * Real.log b + 270 * (M:ℝ) := by
  let N := M/q
  let T := tests b d q
  let A := T.filter fun y => q ∣ f y
  let B := T.filter fun y => ¬ q ∣ f y
  let P := active b d N S
  have hb0 : 0 < b := by omega
  have qp := hq.pos
  have l := Real.log_natCast_nonneg b
  obtain ⟨qn,bn⟩ := quotient_size qp qm bm
  have hn : 1 < N := hq.one_lt.trans_le qn
  have prod : (q:ℝ)*N ≤ M := by exact_mod_cast Nat.mul_div_le M q
  have a : (q:ℝ) * A.card * Real.log b ≤ 48 * (M:ℝ) := by
    have hmin : b ≤ (min N d)^2 := by
      rcases le_total N d with h|h
      · rw [min_eq_left h]; exact bn
      · rw [min_eq_right h]; exact bd
    have hl := log_comparison hb0 hmin
    have le := shared qp (restrict H (show A ⊆ T from filter_subset _ _))
      low hd hn.le (fun _ hy => (mem_filter.mp hy).2)
    have h : (A.card:ℝ)*Real.log b ≤ 48*(N:ℝ) := by
      linarith only [le,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg A.card)]
    linarith only [prod,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q)]
  have lg := log_comparison hb0 (show b ≤ N^2 from bn)
  have rounding : (q:ℝ) * Real.log b ≤ 2*(M:ℝ) := by
    have aux : Real.log b ≤ 2 * (N:ℝ) :=
      lg.trans (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg N)) (by norm_num))
    linarith only [prod,mul_le_mul_of_nonneg_left aux (Nat.cast_nonneg q)]
  have count : (q:ℝ) * N.primesLE.card * Real.log b ≤ 12 * (M:ℝ) := by
    have pc := EvenTail.prime_count N (by exact_mod_cast hn)
    rw [Nat.floor_natCast] at pc
    have h : (N.primesLE.card:ℝ)*Real.log b ≤ 12*(N:ℝ) := by
      linarith only [pc,mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg N.primesLE.card)]
    linarith only [prod,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q)]
  have sub : P ⊆ M.primesLE := by
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact Nat.mem_primesLE.mpr ⟨le.trans (Nat.div_le_self M q),pr⟩
  have ps := scaled_total hd (by omega : b+d ≤ M) hb sub
    (fun _ hp => (mem_filter.mp hp).2) low
  have r := other hq (restrict H (show B ⊆ T from filter_subset _ _))
    ((filter_subset _ _).trans (filter_subset _ _)) ym (fun _ hy => (mem_filter.mp hy).2)
  have c : (q:ℝ) * B.card * Real.log b ≤ 6 * (S.card:ℝ) * Real.log b + 83 * (M:ℝ) := by
    change (q:ℝ) * B.card ≤ total d P + q * (N.primesLE.card:ℝ) at r
    linarith only [mul_le_mul_of_nonneg_right r l,count,ps]
  have eq : (A.card:ℝ) + B.card = T.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := T) (fun y => q ∣ f y)
  have fit := test_count hq oq b d
  change (d:ℝ) ≤ 2 * q * ((T.card:ℝ) + 2) at fit
  rw [← eq] at fit
  linarith only [a,c,rounding,mul_le_mul_of_nonneg_right fit l]

end WindowPrimes

end

section
/-!
# An unused odd multiple within O(b / log b)

Take two windows of equal length after a missing even b. If all odd
q-multiples in the second window have been used, label them by their
selecting targets. The resulting inequality contradicts the choice of
length, uniformly for q up to the square root of the prefix bound.
-/

open Finset OMA.S_oeis_a373623 OMA.R_oeis_a373623_R2 PrefixBound

namespace WindowPrimes

noncomputable section

variable {k b d q M : ℕ}

def above (k b : ℕ) := (terms k).toFinset.filter (fun y => b < y)

lemma labels (hb : 4 ≤ b) (eb : Even b) (miss : b ∉ terms k)
    (bound : ∀ y ∈ terms k, y ≤ M) (old : ∀ y ∈ tests b d q, y ∈ terms k) :
    ∃ f : ℕ → ℕ, Labelled b d M (above k b) (tests b d q) f := by
  let T := tests b d q
  have lt (y : ℕ) (hy : y ∈ T) : b+d < y :=
    (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hy).1).1).1
  have pick (y : ℕ) (hy : y ∈ T) : ∃ i < k, v (i+1) = y :=
    generated (by have := lt y hy; omega) (old y hy)
  choose! idx hi he using pick
  let f := fun y => target (terms (idx y))
  have odd (y : ℕ) (hy : y ∈ T) : Odd (v (idx y+1)) ∧ Odd (f y) := by
    refine ⟨by rw [he y hy]; exact (mem_filter.mp hy).2, Nat.not_even_iff_odd.mp fun ev => ?_⟩
    have ne : b ∉ terms (idx y) := fun h => miss (prefix_mono (hi y hy).le h)
    have bd := OddTail.eligible hb eb ne ev
    rw [he y hy] at bd
    have := lt y hy
    omega
  refine ⟨f,?_,?_⟩
  · intro y hy z hz eq
    have ij := distinct_targets (odd y hy).1 (odd z hz).1 (odd y hy).2 (odd z hz).2 eq
    rw [← he y hy, ← he z hz, ij]
  · intro y hy
    have lo : 1 < f y := (invariant _).2.1
    have up : f y ≤ M := bound _ (prefix_mono (hi y hy).le (target_mem _))
    obtain ⟨p,pr,dt,dy⟩ := via_prime (idx y)
    rw [he y hy] at dy
    refine ⟨by omega,up,⟨p,pr,dt,dy⟩,?_⟩
    intro r hr ht x hx
    obtain ⟨m,dx⟩ := mem_filter.mp hx
    obtain ⟨bx,le⟩ := mem_Ioc.mp m
    have h : x < v (idx y+1) := by rw [he y hy]; exact le.trans_lt (lt y hy)
    have mem := forced hr.one_lt ht (by omega) dx h
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (prefix_mono (hi y hy).le mem),bx⟩

lemma missing_multiple (hb : 4 ≤ b) (eb : Even b) (miss : b ∉ terms k)
    (bound : ∀ y ∈ terms k, y ≤ M) (bd : b ≤ d^2) (hd : 0 < d)
    (ym : b+d+d ≤ M) (bm : 2*b ≤ M)
    (wide : 864000000*(b:ℝ) + 270*(M:ℝ) < d*Real.log b)
    (hq : q.Prime) (oq : Odd q) (qm : q^2 ≤ M) :
    ∃ w : ℕ, 0 < w ∧ Odd w ∧ q ∣ w ∧ w ∉ terms k ∧ w ≤ b+d+d := by
  have old : ¬ ∀ y ∈ tests b d q, y ∈ terms k := by
    intro used
    obtain ⟨f,hf⟩ := labels hb eb miss bound used
    have tail : ((above k b).card:ℝ)*Real.log b ≤ 72000000*(b:ℝ) :=
      EvenTail.tail_bound k b hb eb miss
    have low : 8 * (above k b).card ≤ d := by
      have lp := Real.log_pos (show 1 < (b:ℝ) by exact_mod_cast (show 1 < b by omega))
      have h : 8 * ((above k b).card:ℝ) ≤ d := by
        apply le_of_mul_le_mul_right _ lp
        linarith only [wide,tail,Nat.cast_nonneg (α:=ℝ) M,Nat.cast_nonneg (α:=ℝ) b]
      exact_mod_cast h
    have h := short hb hd bd ym bm hq oq qm hf low
    linarith only [wide,h,tail]
  push Not at old
  obtain ⟨w,hw,un⟩ := old
  obtain ⟨mem,ow⟩ := mem_filter.mp hw
  obtain ⟨m,dw⟩ := mem_filter.mp mem
  obtain ⟨lo,hi⟩ := mem_Ioc.mp m
  exact ⟨w,by omega,ow,dw,un,hi⟩

lemma beyond (bound : ∀ y ∈ terms k, y ≤ M)
    (hq : q.Prime) (oq : Odd q) (qm : q^2 ≤ M) :
    ∃ w : ℕ, 0 < w ∧ Odd w ∧ q ∣ w ∧ w ∉ terms k ∧ w ≤ 3*M := by
  let w := q * (2*(M/q)+1)
  have le : q ≤ M := (Nat.le_self_pow (by decide : 2 ≠ 0) q).trans qm
  have eq : w = 2*(q*(M/q))+q := by unfold w; ring
  have up : w ≤ 3*M := by have := Nat.mul_div_le M q; omega
  have lt : M < w := by
    have h := Nat.lt_mul_div_succ M hq.pos
    rw [mul_add,mul_one] at h
    omega
  exact ⟨w,by omega,oq.mul (show Odd (2*(M/q)+1) from ⟨_,rfl⟩),dvd_mul_right _ _,
    fun h => lt.not_ge (bound _ h),up⟩

lemma pick_length {R : ℝ} (hr : 2 ≤ R) (hb : 4 ≤ b) (big : R+1 ≤ Real.log b) :
    ∃ d : ℕ, 0 < d ∧ d ≤ b ∧ b ≤ d^2 ∧
      R * b < d * Real.log b ∧ (d:ℝ) * Real.log b ≤ (R+1) * b := by
  let L := Real.log b
  let d := ⌊R * b / L⌋₊ + 1
  have lp : 0 < L := by unfold L; linarith
  have bp : (0:ℝ) < b := by positivity
  have rp : 0 < R := by linarith
  have lower : R * b < (d:ℝ) * L := by
    rw [← div_lt_iff₀ lp]
    unfold d
    rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have upper : (d:ℝ) * L ≤ (R+1) * b := by
    have h := (le_div_iff₀ lp).mp
      (Nat.floor_le (show 0 ≤ R * b / L by positivity))
    unfold d
    rw [Nat.cast_add,Nat.cast_one]
    have le : L ≤ b := Real.log_le_self bp.le
    linarith only [h,le]
  have db : d ≤ b := by
    have bd : (d:ℝ) ≤ b := by
      apply le_of_mul_le_mul_right _ lp
      change R+1 ≤ L at big
      linarith only [upper,mul_le_mul_of_nonneg_right big bp.le]
    exact_mod_cast bd
  have bd : b ≤ d^2 := by
    have sqr := Real.sq_sqrt bp.le
    have a := Real.log_le_self (Real.sqrt_nonneg b)
    rw [Real.log_sqrt bp.le] at a
    have z : Real.sqrt b ≤ (d:ℝ) := by
      apply le_of_mul_le_mul_right _ lp
      unfold L at *
      linarith only [lower,mul_le_mul_of_nonneg_right hr bp.le,
        mul_le_mul_of_nonneg_left a (Real.sqrt_nonneg b),sqr]
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg b) z 2
    rw [sqr] at h
    exact_mod_cast h
  exact ⟨d,Nat.succ_pos _,db,bd,lower,upper⟩

theorem available :
    ∀ C : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ k e : ℕ, 4 ≤ e → Even e → e ∉ terms k →
      (∀ y ∈ terms k, y ≤ C * e) →
      ∃ Y : ℕ, e ≤ Y ∧
        (Y : ℝ) * Real.log e ≤ (e : ℝ) * Real.log e + D * (e : ℝ) ∧
        ∀ p : ℕ, p.Prime → Odd p → p ^ 2 ≤ C * e →
          ∃ w : ℕ, 0 < w ∧ Odd w ∧ p ∣ w ∧ w ∉ terms k ∧ w ≤ Y := by
  intro C
  let c := C+3
  let R : ℝ := 864000000 + 270 * c
  let D : ℝ := 3 * c * (R+1)
  have cc : (3:ℝ) ≤ c := by exact_mod_cast (show 3 ≤ c by unfold c; omega)
  have hr : 2 ≤ R := by unfold R; linarith
  have rp : 0 < R := by linarith
  have cp : 0 < (c:ℝ) := by linarith
  refine ⟨D,by unfold D; positivity,?_⟩
  intro k b hb eb miss ub
  let M := c*b
  have le : C*b ≤ M := Nat.mul_le_mul_right _ (show C ≤ c by unfold c; omega)
  have bm : 3*b ≤ M := Nat.mul_le_mul_right _ (show 3 ≤ c by unfold c; omega)
  have eq : (M:ℝ) = (c:ℝ)*b := by unfold M; push_cast; rfl
  have bd : ∀ y ∈ terms k, y ≤ M := fun y hy => (ub y hy).trans le
  by_cases big : R+1 ≤ Real.log b
  · obtain ⟨d,dp,db,bs,wide,up⟩ := pick_length hr hb big
    have dcost : 2*(R+1) ≤ D := by
      unfold D
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine ⟨b+d+d,by omega,?_,?_⟩
    · push_cast
      linarith only [up,mul_le_mul_of_nonneg_right dcost (Nat.cast_nonneg b)]
    · have w : 864000000*(b:ℝ) + 270*(M:ℝ) < d*Real.log b := by
        unfold R at wide
        linarith only [wide,eq]
      exact fun p hp ho hle => missing_multiple hb eb miss bd bs dp (by omega) (by omega)
        w hp ho (hle.trans le)
  · refine ⟨3*M,by omega,?_,fun p hp ho hle => beyond bd hp ho (hle.trans le)⟩
    push_cast
    have aux := mul_le_mul_of_nonneg_left (le_of_not_ge big)
      (show 0 ≤ 3 * (M:ℝ) by positivity)
    unfold D
    rw [eq] at aux ⊢
    linarith only [aux,mul_nonneg (Nat.cast_nonneg b) (Real.log_natCast_nonneg b)]

end
end WindowPrimes

end

section
/-!
# The large-prime exception in A373623

Following @Qianfanshuihe's argument in root board note 2590394, separate
the two size estimates from the greedy history argument. The latter needs
only integer cutoffs. A large prime at the head cannot have any multiple
above the cutoff in its history, since a second large prime cannot divide
such an entry and the head itself is fresh.
-/

namespace LargeSuccessor

open OMA.S_oeis_a373623 OMA.R_oeis_a373623_R2

/-- A prefix omitting an even number has all its values on that scale. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ k e : ℕ, 4 ≤ e → Even e → e ∉ terms k →
    ∀ y ∈ terms k, y ≤ C * e

/-- In a bounded prefix missing e, small odd primes have an unused odd
multiple at most e + O(e / log e), uniformly in the prime. -/
def H2 : Prop :=
  ∀ C : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ k e : ℕ, 4 ≤ e → Even e → e ∉ terms k →
    (∀ y ∈ terms k, y ≤ C * e) →
    ∃ Y : ℕ, e ≤ Y ∧
      (Y : ℝ) * Real.log e ≤ (e : ℝ) * Real.log e + D * (e : ℝ) ∧
      ∀ p : ℕ, p.Prime → Odd p → p ^ 2 ≤ C * e →
        ∃ w : ℕ, 0 < w ∧ Odd w ∧ p ∣ w ∧ w ∉ terms k ∧ w ≤ Y

open PrefixBound (prefix_mono target_mem choose_le)
open EvenTail (unique_large_factor)

lemma prime_target_dvd {x t : ℕ} (ht : t.Prime) (hg : 1 < x.gcd t) : t ∣ x := by
  have e := (ht.dvd_iff_eq (ne_of_gt hg)).mp (Nat.gcd_dvd_right x t)
  exact e.symm ▸ Nat.gcd_dvd_left x t

variable {k e M Y : ℕ}

/-- Any choice above the cutoff must use a large prime target. This
applies both inside the prefix and just after appending e. -/
lemma large_target (ee : Even e) (ep : 0 < e) (ey : e ≤ Y)
    (small : ∀ p : ℕ, p.Prime → Odd p → p ^ 2 ≤ M →
      ∃ w : ℕ, 0 < w ∧ Odd w ∧ p ∣ w ∧ w ∉ terms k ∧ w ≤ Y)
    {j : ℕ} (bound : target (terms j) ≤ M)
    (two : e ∉ terms j ∨ Odd (target (terms j)))
    (olds : ∀ w : ℕ, Odd w → w ∉ terms k → w ∉ terms j)
    (large : Y < (terms (j+1)).headD 0) :
    (target (terms j)).Prime ∧ M < (target (terms j)) ^ 2 ∧
      target (terms j) ∣ (terms (j+1)).headD 0 := by
  have ht := (invariant j).2.1
  have big (p : ℕ) (hp : p.Prime) (hd : p ∣ target (terms j)) : M < p ^ 2 := by
    by_contra! hs
    by_cases h2 : p = 2
    · subst p
      have miss := two.resolve_right fun h => Nat.not_even_iff_odd.mpr h (even_iff_two_dvd.mpr hd)
      exact large.not_ge ((choose_le hp.one_lt hd ep (even_iff_two_dvd.mp ee) miss).trans ey)
    obtain ⟨w, hw, wo, wd, wn, wy⟩ := small p hp (hp.odd_of_ne_two h2) hs
    exact large.not_ge ((choose_le hp.one_lt hd hw wd (olds w wo wn)).trans wy)
  have prime : (target (terms j)).Prime := by
    by_contra h
    have hmin := big _ (Nat.minFac_prime (ne_of_gt ht)) (Nat.minFac_dvd _)
    exact hmin.not_ge ((Nat.minFac_sq_le_self (by omega) h).trans bound)
  exact ⟨prime, big _ prime (dvd_refl _), prime_target_dvd prime (selected j).1.2.2⟩

lemma head_fresh {j : ℕ} (hj : j < k) : (terms k).headD 0 ∉ terms j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact fun h => (selected n).1.2.1 (prefix_mono (show j ≤ n by omega) h)

/-- All multiples in the history of a fresh large prime are small.
A larger entry would have to have that prime as its earlier target. -/
lemma history_bound (hy : 3 ≤ Y) (bound : ∀ y ∈ terms k, y ≤ M)
    (large : ∀ i < k, Y < (terms (i+1)).headD 0 →
      (target (terms i)).Prime ∧ M < (target (terms i)) ^ 2 ∧
      target (terms i) ∣ (terms (i+1)).headD 0)
    {u : ℕ} (head : (terms k).headD 0 = u) (hu : u.Prime) (big : M < u ^ 2)
    {y : ℕ} (hyold : y ∈ terms k) (hd : u ∣ y) : y ≤ Y := by
  by_contra! high
  have by' := bound y hyold
  rcases mem_terms.mp hyold with rfl | rfl | ⟨i, hi, rfl⟩
  · omega
  · omega
  cases i with
  | zero =>
    change Y < 3 at high
    omega
  | succ i =>
    have il : i < k := hi
    obtain ⟨pt, bt, td⟩ := large i il high
    have eu := unique_large_factor hu pt big bt hd td (selected i).1.1 by'
    exact head_fresh il (by rw [head, eu]; exact target_mem i)

/-- A prime beyond the seeds was itself selected using a previous
multiple, different from the prime. That multiple is at least twice it. -/
lemma previous_multiple {u : ℕ} (head : (terms k).headD 0 = u)
    (hu : u.Prime) (h3 : 3 < u) :
    ∃ y ∈ terms k, u ∣ y ∧ 2*u ≤ y := by
  cases k with
  | zero =>
    change 3 = u at head
    omega
  | succ j =>
    have hg := (selected j).1.2.2
    rw [head, Nat.gcd_comm] at hg
    have hd := prime_target_dvd hu hg
    have hm := target_mem j
    refine ⟨_, prefix_mono (Nat.le_succ j) hm, hd, ?_⟩
    by_contra! hlt
    have ne : target (terms j) ≠ 0 := ne_of_gt (lt_trans Nat.zero_lt_one (invariant j).2.1)
    have eq := Nat.eq_of_dvd_of_lt_two_mul ne hd hlt
    exact (selected j).1.2.1 (by rw [head, ← eq]; exact hm)

/-- The integer version of the dichotomy, independent of any logarithmic
estimate. In the exceptional case z is an even multiple of u, at least
4u, and the preceding odd multiple z-u already lies below the cutoff. -/
lemma cutoff {u z : ℕ} (head : (terms k).headD 0 = u)
    (start : (terms (k+1)).headD 0 = e) (succ : (terms (k+2)).headD 0 = z)
    (ou : Odd u) (ee : Even e) (ez : Even z)
    (he : 4 ≤ e) (em : 3*e ≤ M) (ey : e ≤ Y)
    (bound : ∀ y ∈ terms k, y ≤ M)
    (small : ∀ p : ℕ, p.Prime → Odd p → p ^ 2 ≤ M →
      ∃ w : ℕ, 0 < w ∧ Odd w ∧ p ∣ w ∧ w ∉ terms k ∧ w ≤ Y)
    (high : Y < z) :
    u.Prime ∧ M < u ^ 2 ∧ u ∣ z ∧ 4*u ≤ z ∧ z-u ∈ terms k ∧ z-u ≤ Y := by
  have missing : e ∉ terms k := start ▸ (selected k).1.2.1
  have flip : target (terms (k+1)) = u := by
    rw [tstep, start, head, Nat.even_iff.mp ee, Nat.odd_iff.mp ou, if_neg (by decide)]
  have odds (w : ℕ) (wo : Odd w) (wn : w ∉ terms k) : w ∉ terms (k+1) := by
    change w ∉ (terms (k+1)).headD 0 :: terms k
    rw [start, List.mem_cons]
    exact fun h => Nat.not_even_iff_odd.mpr wo ((h.resolve_right wn).symm ▸ ee)
  have bu : target (terms (k+1)) ≤ M := by
    rw [flip, ← head]
    exact bound _ (past le_rfl)
  have h := large_target ee (by omega) ey small bu (.inr (flip.symm ▸ ou)) odds
    (show Y < (terms (k+2)).headD 0 by rwa [succ])
  rw [flip, succ] at h
  obtain ⟨hu, big, uz⟩ := h
  have hist : ∀ y ∈ terms k, u ∣ y → y ≤ Y := by
    intro y hy dy
    refine history_bound (by omega) bound ?_ head hu big hy dy
    intro i hi hit
    have sub := prefix_mono hi.le
    exact large_target ee (by omega) ey small (bound _ (sub (target_mem i)))
      (.inl fun he' => missing (sub he')) (fun _ _ wn hw => wn (sub hw)) hit
  have h3 : 3 < u := by
    by_contra! hle
    have hs : u ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  obtain ⟨y, hy, dy, ly⟩ := previous_multiple head hu h3
  have double := ly.trans (hist y hy dy)
  have four : 4*u ≤ z := by
    obtain ⟨m, hm⟩ := uz
    have hm2 : 2 < m := by
      by_contra! hm2
      have := Nat.mul_le_mul_left u hm2
      omega
    have even := (Nat.even_mul.mp (show Even (u*m) by rwa [← hm])).resolve_left
      (Nat.not_even_iff_odd.mpr ou)
    have := Nat.even_iff.mp even
    rw [hm, mul_comm 4]
    exact Nat.mul_le_mul_left u (by omega)
  have dw := Nat.dvd_sub uz (dvd_refl u)
  have prev : z-u ∈ terms k := by
    by_contra wn
    have ow : Odd (z-u) := by
      have := Nat.odd_iff.mp ou
      have := Nat.even_iff.mp ez
      exact Nat.odd_iff.mpr (by omega)
    have ht : u ∣ target (terms (k+1)) := by rw [flip]
    have hz := choose_le hu.one_lt ht (show 0 < z-u by omega) dw (odds _ ow wn)
    rw [succ] at hz
    omega
  exact ⟨hu, big, uz, four, prev, hist _ prev dw⟩

theorem main : H1 → H2 → OMA.R_oeis_a373623_R2_H2_R2.H2 := by
  rintro ⟨C, hC⟩ h
  obtain ⟨D, hD, windows⟩ := h (C + 3)
  refine ⟨4*D, by positivity, ?_⟩
  intro k u e z logE ou ee ez
  have he : 4 ≤ e := by
    have ht : 2 < e := head_gt_two (k+1)
    have := Nat.even_iff.mp ee
    omega
  have miss : e ∉ terms k := (selected k).1.2.1
  have bound : ∀ y ∈ terms k, y ≤ (C+3)*e := fun y hy =>
    (hC k e he ee miss y hy).trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨Y, ey, size, small⟩ := windows k e he ee miss bound
  have hl : 0 ≤ logE := Real.log_nonneg (by exact_mod_cast (show 1 ≤ e by omega))
  change (Y : ℝ) * logE ≤ (e : ℝ) * logE + D * (e : ℝ) at size
  rcases le_or_gt z Y with low | high
  · left
    have hle : (z : ℝ) ≤ Y := by exact_mod_cast low
    have pos : 0 ≤ D * (e : ℝ) := by positivity
    linarith only [mul_le_mul_of_nonneg_right hle hl, size, pos]
  have em : 3*e ≤ (C+3)*e := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨hu, big, _, four, _, prev⟩ :=
    cutoff (k := k) (u := u) (z := z) rfl rfl rfl ou ee ez he em ey bound small high
  refine Or.inr ⟨hu, by omega, ?_⟩
  have hn : 3*z ≤ 4*Y := by omega
  have hr : 3*(z : ℝ) ≤ 4*(Y : ℝ) := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right hr hl, size]

end LargeSuccessor

end

/-- The second even after an odd satisfies the local bound or the
large-prime alternative from the merged parent reduction. -/
theorem OMA.solution : OMA.R_oeis_a373623_R2_H2_R2.H2 :=
  LargeSuccessor.main A373623_linear_prefix WindowPrimes.available
