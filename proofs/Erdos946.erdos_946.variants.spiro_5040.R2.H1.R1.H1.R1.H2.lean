import OMAReductions.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H1_R1
import Mathlib

section
open Finset Real
open scoped ArithmeticFunction.vonMangoldt
open OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1 (cr ef)
class K_CIS : Prop where
  h : ∀{q:ℕ},1<q→∀χ:DirichletCharacter ℂ q,χ.IsPrimitive→∀a b:ℕ,‖∑h∈Icc a b,χ h‖<√q*log q
end

section
variable [K_CIS]
section
open scoped BigOperators ComplexConjugate
open Metric
namespace BoundedGaps.Maynard
noncomputable section
private def lift (x : UnitAddCircle) : ℝ :=
 AddCircle.equivIco 1 (0 : ℝ) x
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable def zf0
  (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
 ∑ n ∈ Finset.Icc 1 x,
  χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
end BoundedGaps.Maynard
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Complex
private lemma analyticOnNhd_LFunction_of_nontrivial_m2
  {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
  AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) Set.univ :=
 fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
private lemma zcZ0
  {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
  DirichletCharacter.LFunction χ ≠ 0 := by
 intro hzero
 have hz : DirichletCharacter.LFunction χ (2 : ℂ) = 0 := by
  rw [hzero]
  rfl
 exact (χ.LFunction_ne_zero_of_one_le_re (.inl hχ) (by norm_num)) hz
private lemma analyticOrderAt_LFunction_ne_top_m2
  {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (s : ℂ) :
  analyticOrderAt (DirichletCharacter.LFunction χ) s ≠ ⊤ := by
 rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s
  (fun z => analyticOnNhd_LFunction_of_nontrivial_m2 hχ z (Set.mem_univ z))]
 exact zcZ0 hχ
lemma zda0
  {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
  (hχ : χ ≠ 1) {U : Set ℂ} {s : ℂ} (hsU : s ∈ U) :
  MeromorphicOn.divisor (DirichletCharacter.LFunction χ) U s =
   (analyticOrderNatAt (DirichletCharacter.LFunction χ) s : ℤ) := by
 rw [MeromorphicOn.AnalyticOnNhd.divisor_apply
  ((analyticOnNhd_LFunction_of_nontrivial_m2 hχ).mono (Set.subset_univ U)) hsU]
 have hfinite := analyticOrderAt_LFunction_ne_top_m2 hχ s
 rw [← Nat.cast_analyticOrderNatAt hfinite, ENat.map_natCast,
  WithTop.untop₀_coe]
lemma zbx0
  {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
  (hχ : χ ≠ 1) {U : Set ℂ} {s : ℂ} (hsU : s ∈ U) :
  s ∈ (MeromorphicOn.divisor (DirichletCharacter.LFunction χ) U).support ↔
   DirichletCharacter.LFunction χ s = 0 := by
 rw [Function.mem_support,
  MeromorphicOn.AnalyticOnNhd.divisor_apply
   ((analyticOnNhd_LFunction_of_nontrivial_m2 hχ).mono (Set.subset_univ U)) hsU]
 have htop := analyticOrderAt_LFunction_ne_top_m2 hχ s
 lift analyticOrderAt (DirichletCharacter.LFunction χ) s to ℕ using htop
  with n hn
 simp only [ENat.map_natCast, WithTop.untop₀_coe]
 constructor
 ·intro hnInt
  have hnNat : n ≠ 0 := by exact_mod_cast hnInt
  have horder : analyticOrderAt (DirichletCharacter.LFunction χ) s ≠ 0 := by
   rw [← hn]
   exact_mod_cast hnNat
  exact ((DirichletCharacter.differentiable_LFunction hχ).analyticAt s
   |>.analyticOrderAt_ne_zero).mp horder
 ·intro hzero
  have horder : analyticOrderAt (DirichletCharacter.LFunction χ) s ≠ 0 :=
   ((DirichletCharacter.differentiable_LFunction hχ).analyticAt s
    |>.analyticOrderAt_ne_zero).mpr hzero
  rw [← hn] at horder
  exact_mod_cast horder
lemma zbl0
  {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
  (hχ : χ ≠ 1) (U : Set ℂ) :
  0 ≤ MeromorphicOn.divisor (DirichletCharacter.LFunction χ) U :=
 MeromorphicOn.AnalyticOnNhd.divisor_nonneg
  ((analyticOnNhd_LFunction_of_nontrivial_m2 hχ).mono (Set.subset_univ U))
lemma zY0
  {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
  (hχ : χ ≠ 1) (c : ℂ) (R : ℝ) :
  (MeromorphicOn.divisor (DirichletCharacter.LFunction χ)
   (Metric.closedBall c R)).support.Finite :=
 ((analyticOnNhd_LFunction_of_nontrivial_m2 hχ).mono
  (Set.subset_univ (Metric.closedBall c R))).meromorphicOn
   |>.divisor_support_finite_of_subset (isCompact_closedBall c R)
    Set.Subset.rfl
end BoundedGaps.Maynard
end
end
section
noncomputable section
open Complex Set
namespace BoundedGaps.Maynard
noncomputable def zI0
  {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
  (z w : ℂ) : Set ℂ :=
 {rho | rho ∈ Complex.Rectangle z w ∧
  ((chi = 1 ∧ rho = 1) ∨
   ((rho ≠ 1 ∨ chi ≠ 1) ∧
    DirichletCharacter.LFunction chi rho = 0))}
@[simp]
lemma zZ0
  {N : ℕ} [NeZero N] {chi : DirichletCharacter ℂ N}
  {z w rho : ℂ} :
  rho ∈ zI0 chi z w ↔
   rho ∈ Complex.Rectangle z w ∧
    ((chi = 1 ∧ rho = 1) ∨
     ((rho ≠ 1 ∨ chi ≠ 1) ∧
      DirichletCharacter.LFunction chi rho = 0)) :=
 Iff.rfl
lemma zdb0
  {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
  (z w : ℂ) :
  (zI0 chi z w).Finite := by
 have finiteZeros : ∀ (f : ℂ → ℂ),
   Differentiable ℂ f → f ≠ 0 →
   {s | s ∈ Complex.Rectangle z w ∧ f s = 0}.Finite := by
  intro f hf hne
  let U := Complex.Rectangle z w
  have hA : AnalyticOnNhd ℂ f U := fun s _ => hf.analyticAt s
  have hfiniteSupport :
    (MeromorphicOn.divisor f U).support.Finite :=
   hA.meromorphicOn.divisor_support_finite_of_subset
    (isCompact_uIcc.reProdIm isCompact_uIcc) Set.Subset.rfl
  apply hfiniteSupport.subset
  rintro s ⟨hsU, hfs⟩
  have htop : analyticOrderAt f s ≠ ⊤ := by
   rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s
    (fun u => hf.analyticAt u)]
   exact hne
  have horder : analyticOrderAt f s ≠ 0 :=
   (hf.analyticAt s).analyticOrderAt_ne_zero.mpr hfs
  rw [Function.mem_support,
   MeromorphicOn.AnalyticOnNhd.divisor_apply hA hsU]
  lift analyticOrderAt f s to ℕ using htop with n hn
  simp only [ENat.map_natCast, WithTop.untop₀_coe]
  exact_mod_cast horder
 rw [zI0]
 by_cases hchi : chi = 1
 ·subst chi
  let G : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ N
  have hGne : G ≠ 0 := by
   intro hzero
   have hGone : G 1 = 0 := by rw [hzero]; rfl
   exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N hGone
  have hGfinite := finiteZeros G
   (by simpa [G] using
    DirichletCharacter.differentiable_LFunctionTrivChar₁ N)
   hGne
  apply (hGfinite.union (Set.finite_singleton (1 : ℂ))).subset
  rintro rho ⟨hrhoRect, hpole | hzero⟩
  ·exact Set.mem_union_right _ hpole.2
  ·have hrhoOne : rho ≠ 1 := hzero.1.resolve_right (by simp)
   have htrivZero :
     DirichletCharacter.LFunctionTrivChar N rho = 0 :=
    hzero.2
   apply Set.mem_union_left
   refine ⟨hrhoRect, ?_⟩
   dsimp only [G]
   rw [DirichletCharacter.LFunctionTrivChar₁,
    Function.update_of_ne hrhoOne, htrivZero, mul_zero]
 ·have hLne : DirichletCharacter.LFunction chi ≠ 0 := by
   intro hzero
   have htwo : DirichletCharacter.LFunction chi (2 : ℂ) = 0 := by
    rw [hzero]
    rfl
   exact (chi.LFunction_ne_zero_of_one_le_re
    (.inl hchi) (by norm_num)) htwo
  apply (finiteZeros (DirichletCharacter.LFunction chi)
   (DirichletCharacter.differentiable_LFunction hchi) hLne).subset
  rintro rho ⟨hrhoRect, hpole | hzero⟩
  ·exact (hchi hpole.1).elim
  ·exact ⟨hrhoRect, hzero.2⟩
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Complex
private local instance conductorNeZero_m4
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) :
  NeZero chi.conductor :=
 ⟨chi.conductor_ne_zero⟩
noncomputable def zc0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
 ∏ p ∈ q.primeFactors,
  (1 - chi.primitiveCharacter p * (p : ℂ) ^ (-s))
private lemma primitiveCharacter_ne_one_of_ne_one_m4
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  (hchi : chi ≠ 1) :
  chi.primitiveCharacter ≠ 1 := by
 intro hpsi
 apply hchi
 rw [← chi.changeLevel_primitiveCharacter]
 exact (DirichletCharacter.changeLevel_eq_one_iff
  chi.conductor_dvd_level).2 hpsi
lemma zba0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  {s : ℂ} (hguard : chi ≠ 1 ∨ s ≠ 1) :
  DirichletCharacter.LFunction chi s =
   DirichletCharacter.LFunction chi.primitiveCharacter s *
    zc0 chi s := by
 have hprimitiveGuard : chi.primitiveCharacter ≠ 1 ∨ s ≠ 1 :=
  hguard.imp (primitiveCharacter_ne_one_of_ne_one_m4 chi) id
 calc
  DirichletCharacter.LFunction chi s =
    DirichletCharacter.LFunction
     (DirichletCharacter.changeLevel chi.conductor_dvd_level
      chi.primitiveCharacter) s := by
   rw [chi.changeLevel_primitiveCharacter]
  _ = DirichletCharacter.LFunction chi.primitiveCharacter s *
    ∏ p ∈ q.primeFactors,
     (1 - chi.primitiveCharacter p * (p : ℂ) ^ (-s)) :=
   DirichletCharacter.LFunction_changeLevel chi.conductor_dvd_level
    chi.primitiveCharacter hprimitiveGuard
  _ = _ := rfl
private lemma norm_character_mul_cpow_lt_one_m4
  {d : ℕ} (psi : DirichletCharacter ℂ d)
  (p : ℕ) (hp : p.Prime) (s : ℂ) (hs : 0 < s.re) :
  ‖psi p * (p : ℂ) ^ (-s)‖ < 1 := by
 have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
 rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
 calc
  ‖psi p‖ * (p : ℝ) ^ (-s.re) ≤
    1 * (p : ℝ) ^ (-s.re) :=
   mul_le_mul_of_nonneg_right (psi.norm_le_one p)
    (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  _ < 1 := by
   simpa using
    Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hs)
private lemma inducingEulerFactor_ne_zero_of_re_pos_m4
  {d : ℕ} (psi : DirichletCharacter ℂ d)
  (p : ℕ) (hp : p.Prime) (s : ℂ) (hs : 0 < s.re) :
  (1 : ℂ) - psi p * (p : ℂ) ^ (-s) ≠ 0 := by
 intro hzero
 have hw : psi p * (p : ℂ) ^ (-s) = 1 :=
  (sub_eq_zero.mp hzero).symm
 have hnorm := norm_character_mul_cpow_lt_one_m4 psi p hp s hs
 rw [hw, norm_one] at hnorm
 exact (lt_irrefl 1) hnorm
lemma zbm0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  {s : ℂ} (hs : 0 < s.re) :
  zc0 chi s ≠ 0 := by
 rw [zc0, Finset.prod_ne_zero_iff]
 intro p hp
 exact inducingEulerFactor_ne_zero_of_re_pos_m4 chi.primitiveCharacter p
  (Nat.prime_of_mem_primeFactors hp) s hs
private lemma differentiableAt_inducingEulerFactor_m4
  {d : ℕ} (psi : DirichletCharacter ℂ d)
  (p : ℕ) (hp : p.Prime) (s : ℂ) :
  DifferentiableAt ℂ
   (fun z : ℂ => 1 - psi p * (p : ℂ) ^ (-z)) s :=
 ((hasDerivAt_const s (1 : ℂ)).sub
  (((hasDerivAt_neg' s).const_cpow
   (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))).const_mul
    (psi p))).differentiableAt
lemma zQ0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) :
  Differentiable ℂ (zc0 chi) := by
 intro s
 unfold zc0
 exact .fun_finsetProd fun p hp =>
  differentiableAt_inducingEulerFactor_m4 chi.primitiveCharacter p
   (Nat.prime_of_mem_primeFactors hp) s
end BoundedGaps.Maynard
end
end
section
namespace BoundedGaps.Maynard
open Complex Metric
noncomputable section
private lemma zdc0
  {d : ℕ} (psi : DirichletCharacter ℂ d)
  (p : ℕ) (hp : p.Prime) (s : ℂ)
  (hzero : (1 : ℂ) - psi p * (p : ℂ) ^ (-s) = 0) :
  s.re = 0 := by
 have hprod : psi p * (p : ℂ) ^ (-s) = 1 :=
  (sub_eq_zero.mp hzero).symm
 have hpsi : psi p ≠ 0 := by
  intro h
  rw [h, zero_mul] at hprod
  exact zero_ne_one hprod
 have hpUnit : IsUnit (p : ZMod d) :=
  MulChar.apply_ne_zero_iff.mp hpsi
 have hpsiNorm : ‖psi p‖ = 1 := by
  rw [psi.toUnitHom_eq_char' hpUnit]
  exact psi.unit_norm_eq_one hpUnit.unit
 have hnorm := congrArg norm hprod
 rw [norm_mul, hpsiNorm, one_mul, norm_one,
  Complex.norm_natCast_cpow_of_pos hp.pos, neg_re] at hnorm
 have hpow : (p : ℝ) ^ (-s.re) = (p : ℝ) ^ (0 : ℝ) := by
  simpa using hnorm
 have hbasePos : (0 : ℝ) < p := by exact_mod_cast hp.pos
 have hbaseNeOne : (p : ℝ) ≠ 1 := by exact_mod_cast hp.ne_one
 have : -s.re = 0 :=
  (Real.rpow_right_inj hbasePos hbaseNeOne).mp hpow
 linarith
lemma zby0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) {rho : ℂ}
  (hzero : zc0 chi rho = 0) :
  rho.re = 0 := by
 rw [zc0, Finset.prod_eq_zero_iff] at hzero
 obtain ⟨p, hpMem, hpZero⟩ := hzero
 exact zdc0 chi.primitiveCharacter p
  (Nat.prime_of_mem_primeFactors hpMem) rho hpZero
lemma zdd0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) {rho : ℂ} (t : ℝ)
  (hzero : zc0 chi rho = 0)
  (hheight : |rho.im - t| ≤ 1) :
  rho ∈ closedBall ((2 : ℂ) + t * I) 3 := by
 have hre : rho.re = 0 :=
  zby0 chi hzero
 have hx : (rho.re - 2) ^ 2 ≤ (2 : ℝ) ^ 2 := by
  rw [hre]
  norm_num
 have hy : (rho.im - t) ^ 2 ≤ (1 : ℝ) ^ 2 :=
  sq_le_sq.mpr (by simpa using hheight)
 rw [mem_closedBall, Complex.dist_eq, Complex.norm_def, Real.sqrt_le_iff]
 constructor
 ·norm_num
 ·rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re,
   Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
   mul_one, sub_zero, Complex.sub_im, Complex.add_im]
  norm_num
  nlinarith
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
open AddChar Finset
private lemma zde0 {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
  (∑ k : ZMod q, star (ZMod.dft f k) * ZMod.dft f k) =
   (q : ℂ) * ∑ j : ZMod q, star (f j) * f j := by
 classical
 have hstar (x : ZMod q) :
   star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  simpa only [Complex.star_def] using
   (AddChar.map_neg_eq_conj ZMod.stdAddChar x).symm
 simp only [ZMod.dft_apply, smul_eq_mul, star_sum, star_mul]
 simp_rw [hstar]
 simp only [neg_neg]
 simp_rw [Finset.sum_mul, Finset.mul_sum]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro j _
 rw [Finset.sum_comm]
 have hsummand (i k : ZMod q) :
   star (f j) * ZMod.stdAddChar (j * k) *
     (ZMod.stdAddChar (-(i * k)) * f i) =
    (star (f j) * f i) * ZMod.stdAddChar (k * (j - i)) := by
  calc
   _ = (star (f j) * f i) *
     (ZMod.stdAddChar (j * k) * ZMod.stdAddChar (-(i * k))) := by ring
   _ = (star (f j) * f i) *
     ZMod.stdAddChar (j * k + -(i * k)) := by rw [map_add_eq_mul]
   _ = _ := by
    rw [show j * k + -(i * k) = k * (j - i) by ring]
 simp_rw [hsummand, ← Finset.mul_sum]
 simp_rw [AddChar.sum_mulShift (ψ := ZMod.stdAddChar) _
  (ZMod.isPrimitive_stdAddChar q)]
 simp only [sub_eq_zero, ZMod.card, Nat.cast_ite, Nat.cast_zero,
  mul_ite, mul_zero]
 simp [eq_comm]
 ring
lemma zdf0 {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
  (∑ k : ZMod q, ‖ZMod.dft f k‖ ^ 2) =
   (q : ℝ) * ∑ j : ZMod q, ‖f j‖ ^ 2 := by
 have h := zde0 f
 rw [Complex.star_def] at h
 simp_rw [← Complex.normSq_eq_conj_mul_self,
  Complex.normSq_eq_norm_sq] at h
 exact_mod_cast h
lemma zbI0 {q : ℕ} [NeZero q]
  (χ : DirichletCharacter ℂ q) :
  (∑ j : ZMod q, ‖χ j‖ ^ 2) = (Nat.totient q : ℝ) := by
 classical
 calc
  (∑ j : ZMod q, ‖χ j‖ ^ 2) =
    ∑ j : ZMod q, if IsUnit j then 1 else 0 := by
   apply Finset.sum_congr rfl
   intro j _
   by_cases hj : IsUnit j
   ·have hnorm : ‖χ j‖ = 1 := by
     rw [← hj.unit_spec]
     exact χ.unit_norm_eq_one hj.unit
    simp [hj, hnorm]
   ·simp [hj, χ.map_nonunit hj]
  _ = (((Finset.univ : Finset (ZMod q)).filter IsUnit).card : ℝ) := by
   simp
  _ = ((Fintype.card (ZMod q)ˣ : ℕ) : ℝ) := by
   congr 1
   calc
    ((Finset.univ : Finset (ZMod q)).filter IsUnit).card =
      (Finset.univ.map ⟨((↑) : (ZMod q)ˣ → ZMod q),
       Units.val_injective⟩).card := by
     congr 1
     ext j
     simp [IsUnit]
    _ = Fintype.card (ZMod q)ˣ := by simp
  _ = (Nat.totient q : ℝ) := by rw [ZMod.card_units_eq_totient]
lemma zdg0 {q : ℕ} [NeZero q]
  (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
  ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q := by
 have hmassNeg :
   (∑ k : ZMod q, ‖χ⁻¹ (-k)‖ ^ 2) = (Nat.totient q : ℝ) := by
  calc
   _ = ∑ k : ZMod q, ‖χ⁻¹ k‖ ^ 2 :=
    Equiv.sum_comp (Equiv.neg (ZMod q)) (fun k ↦ ‖χ⁻¹ k‖ ^ 2)
   _ = (Nat.totient q : ℝ) := zbI0 χ⁻¹
 have hparseval := zdf0 (f := fun j ↦ χ j)
 simp_rw [hχ.fourierTransform_eq_inv_mul_gaussSum, norm_mul, mul_pow] at hparseval
 rw [← Finset.sum_mul, hmassNeg,
  zbI0 χ] at hparseval
 have htotient : (Nat.totient q : ℝ) ≠ 0 := by
  exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr
   (Nat.pos_of_ne_zero (NeZero.ne q))))
 have hsquare : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := by
  apply mul_left_cancel₀ htotient
  calc
   (Nat.totient q : ℝ) * ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 =
     (q : ℝ) * Nat.totient q := hparseval
   _ = (Nat.totient q : ℝ) * q := by ring
 nlinarith [Real.sq_sqrt (Nat.cast_nonneg q),
  norm_nonneg (gaussSum χ ZMod.stdAddChar), Real.sqrt_nonneg (q : ℝ)]
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex
private lemma zdh0
  {q : ℕ} (chi : DirichletCharacter ℂ q) {s : ℂ}
  (hs : s.re ≤ (1 / 2 : ℝ)) :
  DirichletCharacter.gammaFactor chi⁻¹ (1 - s) ≠ 0 := by
 rcases chi⁻¹.even_or_odd with heven | hodd
 ·rw [heven.gammaFactor_def]
  exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
 ·rw [hodd.gammaFactor_def]
  exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
lemma zbb0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive) :
  ‖DirichletCharacter.rootNumber chi‖ = 1 := by
 have hq0 : q ≠ 0 := NeZero.ne q
 have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
 rw [DirichletCharacter.rootNumber, norm_div, norm_div,
  zdg0 chi hchi, norm_pow,
  Complex.norm_I, one_pow, div_one,
  Complex.norm_natCast_cpow_of_pos hqpos]
 simp [Real.sqrt_eq_rpow, hq0]
lemma zdi0
  {q : ℕ} [NeZero q] (hq : 1 < q)
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  (s : ℂ) (hs : s.re ≤ (1 / 2 : ℝ)) :
  DirichletCharacter.LFunction chi s =
   (q : ℂ) ^ ((1 / 2 : ℂ) - s) *
    DirichletCharacter.rootNumber chi *
    DirichletCharacter.LFunction chi⁻¹ (1 - s) *
    (DirichletCharacter.gammaFactor chi⁻¹ (1 - s) /
     DirichletCharacter.gammaFactor chi s) := by
 have hqne : q ≠ 1 := Nat.ne_of_gt hq
 have hcompleted :
   DirichletCharacter.completedLFunction chi s =
    (q : ℂ) ^ ((1 / 2 : ℂ) - s) *
     DirichletCharacter.rootNumber chi *
     DirichletCharacter.completedLFunction chi⁻¹ (1 - s) := by
  convert hchi.completedLFunction_one_sub (1 - s) using 1 <;> ring_nf
 have hgamma := zdh0 chi hs
 have hreflected :
   DirichletCharacter.completedLFunction chi⁻¹ (1 - s) =
    DirichletCharacter.LFunction chi⁻¹ (1 - s) *
     DirichletCharacter.gammaFactor chi⁻¹ (1 - s) := by
  symm
  exact (eq_div_iff hgamma).mp
   (DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi⁻¹
    (1 - s) (.inr hqne))
 rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi s (.inr hqne),
  hcompleted, hreflected]
 ring
lemma zdj0
  {q : ℕ} [NeZero q] (hq : 1 < q)
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  (s : ℂ) (hs : s.re ≤ (1 / 2 : ℝ)) :
  ‖DirichletCharacter.LFunction chi s‖ =
   (q : ℝ) ^ ((1 : ℝ) / 2 - s.re) *
    ‖DirichletCharacter.LFunction chi⁻¹ (1 - s)‖ *
    ‖DirichletCharacter.gammaFactor chi⁻¹ (1 - s) /
     DirichletCharacter.gammaFactor chi s‖ := by
 rw [zdi0 hq chi hchi s hs,
  norm_mul, norm_mul, norm_mul, zbb0 chi hchi,
  Complex.norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt hq)]
 norm_num
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex
noncomputable section
private local instance conductorNeZero_m8
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) :
  NeZero chi.conductor :=
 ⟨chi.conductor_ne_zero⟩
private lemma zdk0
  {q : ℕ} (chi : DirichletCharacter ℂ q)
  (N : ℕ) {s : ℂ} (hs : s.re = -(N : ℝ) - 1 / 2) :
  DirichletCharacter.gammaFactor chi s ≠ 0 := by
 rcases chi.even_or_odd with heven | hodd
 ·rw [heven.gammaFactor_def, ne_eq, Gammaℝ_eq_zero_iff, not_exists]
  intro n hn
  have hre := congrArg Complex.re hn
  norm_num at hre
  rw [hs] at hre
  have hnat : 2 * N + 1 = 4 * n := by
   exact_mod_cast (by linarith : (2 : ℝ) * N + 1 = 4 * n)
  omega
 ·rw [hodd.gammaFactor_def, ne_eq, Gammaℝ_eq_zero_iff, not_exists]
  intro n hn
  have hre := congrArg Complex.re hn
  norm_num at hre
  rw [hs] at hre
  have hnat : 2 * N = 4 * n + 1 := by
   exact_mod_cast (by linarith : (2 : ℝ) * N = 4 * n + 1)
  omega
private lemma gammaFactor_ne_zero_of_re_pos_m8
  {q : ℕ} (chi : DirichletCharacter ℂ q)
  {s : ℂ} (hs : 0 < s.re) :
  DirichletCharacter.gammaFactor chi s ≠ 0 := by
 rcases chi.even_or_odd with heven | hodd
 ·rw [heven.gammaFactor_def]
  exact Gammaℝ_ne_zero_of_re_pos hs
 ·rw [hodd.gammaFactor_def]
  exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
private lemma zdl0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  (N : ℕ) {s : ℂ} (hs : s.re = -(N : ℝ) - 1 / 2) :
  DirichletCharacter.LFunction chi s ≠ 0 := by
 have hs0 : s ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [zero_re] at hre
  rw [hs] at hre
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith
 have hs1 : s ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [one_re] at hre
  rw [hs] at hre
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith
 have hreflected0 : 1 - s ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm hs1)
 have hreflected1 : 1 - s ≠ 1 := by
  intro h
  apply hs0
  linear_combination -h
 have hgamma : DirichletCharacter.gammaFactor chi s ≠ 0 :=
  zdk0 chi N hs
 have hgammaReflected :
   DirichletCharacter.gammaFactor chi⁻¹ (1 - s) ≠ 0 :=
  gammaFactor_ne_zero_of_re_pos_m8 chi⁻¹ (by
   simp only [sub_re, one_re]
   rw [hs]
   have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
   linarith)
 have hreflectedL :
   DirichletCharacter.LFunction chi⁻¹ (1 - s) ≠ 0 :=
  (chi⁻¹).LFunction_ne_zero_of_one_le_re (.inr hreflected1) (by
   simp only [sub_re, one_re]
   rw [hs]
   have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
   linarith)
 have hreflectedCompleted :
   DirichletCharacter.completedLFunction chi⁻¹ (1 - s) ≠ 0 := by
  have heq :
    DirichletCharacter.completedLFunction chi⁻¹ (1 - s) =
     DirichletCharacter.LFunction chi⁻¹ (1 - s) *
      DirichletCharacter.gammaFactor chi⁻¹ (1 - s) := by
   symm
   exact (eq_div_iff hgammaReflected).mp
    (DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi⁻¹
     (1 - s) (.inl hreflected0))
  rw [heq]
  exact mul_ne_zero hreflectedL hgammaReflected
 have hbase : (q : ℂ) ^ ((1 - s) - 1 / 2) ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr
   (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
 have hroot : DirichletCharacter.rootNumber chi ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [zbb0 chi hchi]
  exact one_ne_zero
 have hcompleted :
   DirichletCharacter.completedLFunction chi s ≠ 0 := by
  have hfun := hchi.completedLFunction_one_sub (1 - s)
  rw [show 1 - (1 - s) = s by ring] at hfun
  rw [hfun]
  exact mul_ne_zero (mul_ne_zero hbase hroot) hreflectedCompleted
 rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi s
  (.inl hs0)]
 exact div_ne_zero hcompleted hgamma
private lemma zdm0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (N : ℕ)
  {s : ℂ} (hs : s.re = -(N : ℝ) - 1 / 2) :
  DirichletCharacter.LFunction chi s ≠ 0 := by
 have hs1 : s ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [one_re] at hre
  rw [hs] at hre
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith
 rw [zba0 chi (.inr hs1)]
 apply mul_ne_zero
 ·exact zdl0
   chi.primitiveCharacter chi.primitiveCharacter_isPrimitive N hs
 ·intro hproduct
  have hre := zby0 chi hproduct
  rw [hs] at hre
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith
lemma zbJ0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  (x : ℝ) (hx : 1 < x) (N : ℕ) (t : ℝ) :
  DirichletCharacter.LFunction chi
    (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + t * I) ≠ 0 ∧
   DirichletCharacter.LFunction chi
    (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I) ≠ 0 := by
 constructor
 ·apply zdm0 chi N
  simp
 ·have hsre :
    ((((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)).re =
     1 + 1 / Real.log x := by
   simp
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hsreGt :
    1 < ((((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)).re := by
   rw [hsre]
   linarith [one_div_pos.mpr hlog]
  apply chi.LFunction_ne_zero_of_one_le_re
  ·refine .inr ?_
   intro hs
   have hre := congrArg Complex.re hs
   simp only [one_re] at hre
   exact (ne_of_gt hsreGt) hre
  ·exact hsreGt.le
end
end BoundedGaps.Maynard
end
section
open Complex LSeries
open scoped ArithmeticFunction.Moebius
namespace BoundedGaps.Maynard
private lemma zbK0
  {q : ℕ} (chi : DirichletCharacter ℂ q) (n : ℕ) :
  ‖chi n * (ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
 rw [norm_mul]
 calc
  ‖chi n‖ * ‖(ArithmeticFunction.moebius n : ℂ)‖
    ≤ 1 * ‖(ArithmeticFunction.moebius n : ℂ)‖ :=
   mul_le_mul_of_nonneg_right (chi.norm_le_one n) (norm_nonneg _)
  _ ≤ 1 * 1 := by
   gcongr
   exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  _ = 1 := one_mul 1
private lemma zdn0
  {q : ℕ} (chi : DirichletCharacter ℂ q) (t : ℝ) :
  ‖LSeries (fun n => chi n * (ArithmeticFunction.moebius n : ℂ))
    (2 + I * t)‖ ≤ (8 : ℝ) / 3 := by
 let s : ℂ := 2 + I * t
 let a : ℕ → ℂ := fun n => chi n * (ArithmeticFunction.moebius n : ℂ)
 have hs : s.re = 2 := by simp [s]
 have ha : LSeriesSummable a s := by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1)
  ·intro n _
   exact zbK0 chi n
  ·simp [hs]
 calc
  ‖LSeries a s‖ ≤ ∑' n, ‖term a s n‖ := norm_tsum_le_tsum_norm ha.norm
  _ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by
   apply Summable.tsum_le_tsum
   ·intro n
    rw [norm_term_eq, hs]
    split_ifs with hn
    ·simp [hn]
    ·change ‖a n‖ / (n : ℝ) ^ (2 : ℝ) ≤ 1 / (n : ℝ) ^ 2
     rw [Real.rpow_two]
     exact div_le_div_of_nonneg_right
      (by simpa [a] using zbK0 chi n)
      (sq_nonneg (n : ℝ))
   ·exact ha.norm
   ·exact hasSum_zeta_two.summable
  _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  _ ≤ (8 : ℝ) / 3 := by nlinarith [Real.pi_le_four, Real.pi_pos]
lemma zbc0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) (t : ℝ) :
  ‖(DirichletCharacter.LFunction chi ((2 : ℂ) + t * I))⁻¹‖ ≤ 3 := by
 let s : ℂ := 2 + t * I
 let a : ℕ → ℂ := fun n => chi n * (ArithmeticFunction.moebius n : ℂ)
 have hs : 1 < s.re := by simp [s]
 have hprod : LSeries (chi ·) s * LSeries a s = 1 := by
  have ha_fun : a = (fun n : ℕ => chi n) *
    (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) := by
   funext n
   rfl
  rw [ha_fun]
  exact DirichletCharacter.LSeries.mul_mu_eq_one chi hs
 rw [DirichletCharacter.LFunction_eq_LSeries chi hs,
  inv_eq_of_mul_eq_one_right hprod]
 have ha : ‖LSeries a s‖ ≤ (8 : ℝ) / 3 := by
  simpa [a, s, mul_comm] using
   zdn0 chi t
 exact ha.trans (by norm_num)
end BoundedGaps.Maynard
end
section
open Asymptotics Complex Filter MeasureTheory Set
open scoped BigOperators Real Topology
namespace BoundedGaps.Maynard
private noncomputable def zp0
  {q : ℕ} (chi : DirichletCharacter ℂ q) (y : ℝ) : ℂ :=
 (Ioi (1 : ℝ)).indicator
  (fun u ↦ ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, chi (k : ZMod q)) y
private lemma zdo0
  {q : ℕ} (chi : DirichletCharacter ℂ q) :
  Measurable (zp0 chi) := by
 apply Measurable.indicator _ measurableSet_Ioi
 exact
  (measurable_of_countable
   (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, chi (k : ZMod q))).comp
   Nat.measurable_floor
private lemma zbL0
  {q : ℕ} (chi : DirichletCharacter ℂ q) (C : ℝ) (hC : 0 ≤ C)
  (hprefix : ∀ n : ℕ,
   ‖∑ k ∈ Finset.Icc 1 n, chi (k : ZMod q)‖ ≤ C)
  (y : ℝ) :
  ‖zp0 chi y‖ ≤ C := by
 by_cases hy : y ∈ Ioi (1 : ℝ)
 ·rw [zp0, indicator_of_mem hy]
  exact hprefix ⌊y⌋₊
 ·rw [zp0, indicator_of_notMem hy, norm_zero]
  exact hC
private lemma zdp0
  {q : ℕ} (chi : DirichletCharacter ℂ q) (C : ℝ) (hC : 0 ≤ C)
  (hprefix : ∀ n : ℕ,
   ‖∑ k ∈ Finset.Icc 1 n, chi (k : ZMod q)‖ ≤ C) :
  LocallyIntegrableOn (zp0 chi) (Ioi 0) := by
 have hnormScale : ‖((C : ℝ) : ℂ)‖ = C := by
  rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
 refine ((locallyIntegrable_const ((C : ℝ) : ℂ)).locallyIntegrableOn
   (Ioi 0)).mono
   (zdo0 chi).aestronglyMeasurable ?_
 filter_upwards with y
 rw [hnormScale]
 exact zbL0 chi C hC hprefix y
private lemma zdq0
  {q : ℕ} (chi : DirichletCharacter ℂ q) (C : ℝ) (hC : 0 ≤ C)
  (hprefix : ∀ n : ℕ,
   ‖∑ k ∈ Finset.Icc 1 n, chi (k : ZMod q)‖ ≤ C) :
  zp0 chi =O[atTop] (fun y : ℝ ↦ y ^ (-(0 : ℝ))) := by
 refine isBigO_iff.mpr ⟨C, Eventually.of_forall fun y ↦ ?_⟩
 simpa using zbL0 chi C hC hprefix y
private lemma zdr0
  {q : ℕ} (chi : DirichletCharacter ℂ q) (b : ℝ) :
  zp0 chi =O[𝓝[>] 0] (fun y : ℝ ↦ y ^ (-b)) := by
 have hlt : ∀ᶠ y : ℝ in 𝓝[>] 0, y < 1 :=
  Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
 refine isBigO_iff.mpr ⟨1, ?_⟩
 filter_upwards [hlt] with y hy
 simp [zp0, not_lt.mpr hy.le]
private lemma zds0
  {q : ℕ} (chi : DirichletCharacter ℂ q) (C : ℝ) (hC : 0 ≤ C)
  (hprefix : ∀ n : ℕ,
   ‖∑ k ∈ Finset.Icc 1 n, chi (k : ZMod q)‖ ≤ C)
  {s : ℂ} (hs : 0 < s.re) :
  DifferentiableAt ℂ (fun w ↦ mellin (zp0 chi) (-w)) s := by
 have hm : DifferentiableAt ℂ (mellin (zp0 chi)) (-s) := by
  refine mellin_differentiableAt_of_isBigO_rpow
   (a := 0) (b := (-s).re - 1)
   (zdp0 chi C hC hprefix)
   (zdq0 chi C hC hprefix) ?_
   (zdr0 chi ((-s).re - 1)) ?_
  ·simpa using (neg_lt_zero.mpr hs)
  ·linarith
 exact hm.comp s differentiableAt_id.neg
private lemma zbM0
  {q : ℕ} (chi : DirichletCharacter ℂ q) (s : ℂ) :
  mellin (zp0 chi) (-s) =
   ∫ y in Ioi (1 : ℝ),
    (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, chi (k : ZMod q)) *
     (y : ℂ) ^ (-(s + 1)) := by
 rw [mellin]
 simp only [smul_eq_mul]
 calc
  (∫ y : ℝ in Ioi 0,
    (y : ℂ) ^ (-s - 1) * zp0 chi y) =
    ∫ y : ℝ in Ioi 0, (Ioi (1 : ℝ)).indicator
     (fun u ↦ (u : ℂ) ^ (-s - 1) *
      ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, chi (k : ZMod q)) y := by
   refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
   by_cases hy : y ∈ Ioi (1 : ℝ)
   ·simp [zp0, hy]
   ·simp [zp0, hy]
  _ = ∫ y : ℝ in Ioi 0 ∩ Ioi 1,
    (y : ℂ) ^ (-s - 1) *
     (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, chi (k : ZMod q)) := by
   rw [setIntegral_indicator measurableSet_Ioi]
  _ = ∫ y : ℝ in Ioi 1,
    (y : ℂ) ^ (-s - 1) *
     (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, chi (k : ZMod q)) := by
   rw [Ioi_inter_Ioi, max_eq_right zero_le_one]
  _ = ∫ y : ℝ in Ioi 1,
    (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, chi (k : ZMod q)) *
     (y : ℂ) ^ (-(s + 1)) := by
   refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
   rw [show -s - 1 = -(s + 1) by ring, mul_comm]
private lemma zdt0
  {q : ℕ} (chi : DirichletCharacter ℂ q) (C : ℝ)
  (hprefix : ∀ n : ℕ,
   ‖∑ k ∈ Finset.Icc 1 n, chi (k : ZMod q)‖ ≤ C) :
  (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, chi (k : ZMod q)) =O[atTop]
   (fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ)) := by
 refine isBigO_iff.mpr ⟨C, Eventually.of_forall fun n ↦ ?_⟩
 simpa using hprefix n
private lemma zdu0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (C : ℝ)
  (hprefix : ∀ n : ℕ,
   ‖∑ k ∈ Finset.Icc 1 n, chi (k : ZMod q)‖ ≤ C)
  {s : ℂ} (hs : 1 < s.re) :
  DirichletCharacter.LFunction chi s =
   s * mellin (zp0 chi) (-s) := by
 calc
  DirichletCharacter.LFunction chi s = LSeries (chi ·) s :=
   DirichletCharacter.LFunction_eq_LSeries chi hs
  _ = s * ∫ y in Ioi (1 : ℝ),
    (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, chi (k : ZMod q)) *
     (y : ℂ) ^ (-(s + 1)) :=
   LSeries_eq_mul_integral (chi ·) (r := 0) le_rfl (zero_lt_one.trans hs)
    (DirichletCharacter.LSeriesSummable_of_one_lt_re chi hs)
    (zdt0 chi C hprefix)
  _ = s * mellin (zp0 chi) (-s) := by
   rw [zbM0]
lemma zdv0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1)
  (C : ℝ)
  (hprefix : ∀ n : ℕ,
   ‖∑ k ∈ Finset.Icc 1 n, chi (k : ZMod q)‖ ≤ C)
  (s : ℂ) (hs : 0 < s.re) :
  DirichletCharacter.LFunction chi s =
   s * ∫ y in Set.Ioi (1 : ℝ),
    (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, chi (k : ZMod q)) *
     (y : ℂ) ^ (-(s + 1)) := by
 have hC : 0 ≤ C := by
  simpa using hprefix 0
 let U : Set ℂ := {w | 0 < w.re}
 have hUOpen : IsOpen U := isOpen_lt continuous_const continuous_re
 have hUPre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
 have hLeft :
   AnalyticOnNhd ℂ (DirichletCharacter.LFunction chi) U :=
  (DirichletCharacter.differentiable_LFunction hchi).differentiableOn.analyticOnNhd hUOpen
 have hRight : AnalyticOnNhd ℂ
   (fun w ↦ w * mellin (zp0 chi) (-w)) U := by
  refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hUOpen
  exact (differentiableAt_id.mul
   (zds0 chi C hC hprefix hw)).differentiableWithinAt
 have hEq : EqOn (DirichletCharacter.LFunction chi)
   (fun w ↦ w * mellin (zp0 chi) (-w)) U := by
  refine hLeft.eqOn_of_preconnected_of_eventuallyEq hRight hUPre
   (show (2 : ℂ) ∈ U by simp [U]) ?_
  refine eventually_of_mem
   ((isOpen_lt continuous_const continuous_re).mem_nhds
    (show 1 < (2 : ℂ).re by norm_num)) ?_
  intro w hw
  exact zdu0 chi C hprefix hw
 rw [hEq hs]
 change s * mellin (zp0 chi) (-s) = _
 rw [zbM0]
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
open Finset
private lemma sum_Ico_inv_eq_harmonic_m11 (n : ℕ) :
  (∑ a ∈ Finset.Ico 1 (n + 1), ((a : ℝ))⁻¹) = (harmonic n : ℝ) := by
 rw [Finset.Ico_add_one_right_eq_Icc]
 simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
noncomputable def zA0
  (a b q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
 ∑ h ∈ Finset.Icc a b, χ h
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
lemma zbN0
  {q : ℕ} (hq : 1 < q)
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  (a b : ℕ) :
  ‖zA0 a b q chi‖ <
   Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
 intros
 apply K_CIS.h <;> assumption
end BoundedGaps.Maynard
end
section
open Asymptotics Complex Filter MeasureTheory Set
open scoped BigOperators Real Topology
namespace BoundedGaps.Maynard
private lemma zbO0 {q : ℕ} (hq : 1 < q) :
  0 < Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
 exact mul_pos
  (Real.sqrt_pos.2 (by exact_mod_cast Nat.zero_lt_of_lt hq))
  (Real.log_pos (by exact_mod_cast hq))
lemma zz0
  {q : ℕ} [NeZero q] (hq : 1 < q)
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive) : chi ≠ 1 := by
 intro heq
 have hc : chi.conductor = 1 :=
  DirichletCharacter.eq_one_iff_conductor_eq_one.mp heq
 have hp : chi.conductor = q := hchi
 omega
lemma zdw0
  {q : ℕ} [NeZero q] (hq : 1 < q)
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  (s : ℂ) (hs : 0 < s.re) :
  DirichletCharacter.LFunction chi s =
   s * ∫ y in Set.Ioi (1 : ℝ),
    zA0 1 ⌊y⌋₊ q chi *
     (y : ℂ) ^ (-(s + 1)) := by
 simpa [zA0] using
  zdv0 chi
   (zz0 hq chi hchi)
   (Real.sqrt (q : ℝ) * Real.log (q : ℝ))
   (fun n ↦ by
    simpa [zA0] using
     (zbN0
      hq chi hchi 1 n).le)
   s hs
private lemma zdx0
  {q : ℕ} (hq : 1 < q)
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  {s : ℂ} (hs : 0 < s.re) :
  ‖∫ y in Ioi (1 : ℝ),
    zA0 1 ⌊y⌋₊ q chi *
     (y : ℂ) ^ (-(s + 1))‖ ≤
   (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) / s.re := by
 have hPower : IntegrableOn
   (fun y : ℝ ↦ y ^ (-(s.re + 1))) (Ioi 1) :=
  integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
 have hScale : 0 ≤ Real.sqrt (q : ℝ) * Real.log (q : ℝ) :=
  (zbO0 hq).le
 have hDom : IntegrableOn
   (fun y : ℝ ↦
    (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) *
     y ^ (-(s.re + 1))) (Ioi 1) :=
  hPower.const_mul _
 have hActualMeasurable : AEStronglyMeasurable
   (fun y : ℝ ↦
    zA0 1 ⌊y⌋₊ q chi *
     (y : ℂ) ^ (-(s + 1))) (volume.restrict (Ioi 1)) := by
  have hPrefix : Measurable
    (fun y : ℝ ↦ zA0 1 ⌊y⌋₊ q chi) :=
   (measurable_of_countable
    (fun n : ℕ ↦ zA0 1 n q chi)).comp
    Nat.measurable_floor
  have hCpow : ContinuousOn
    (fun y : ℝ ↦ (y : ℂ) ^ (-(s + 1))) (Ioi 1) :=
   continuousOn_of_forall_continuousAt fun y hy ↦
    continuousAt_ofReal_cpow_const y (-(s + 1))
     (Or.inr (zero_lt_one.trans hy).ne')
  exact hPrefix.aestronglyMeasurable.mul
   (hCpow.aestronglyMeasurable measurableSet_Ioi)
 have hBound : ∀ᵐ (y : ℝ) ∂volume.restrict (Ioi 1),
   ‖zA0 1 ⌊y⌋₊ q chi *
     (y : ℂ) ^ (-(s + 1))‖ ≤
    (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) *
     y ^ (-(s.re + 1)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [norm_mul,
   Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hy)]
  simp only [neg_re, add_re, one_re]
  exact mul_le_mul_of_nonneg_right
   (zbN0
    hq chi hchi 1 ⌊y⌋₊).le
   (Real.rpow_nonneg (zero_lt_one.trans hy).le _)
 have hActual : IntegrableOn
   (fun y : ℝ ↦
    zA0 1 ⌊y⌋₊ q chi *
     (y : ℂ) ^ (-(s + 1))) (Ioi 1) :=
  hDom.mono' hActualMeasurable hBound
 calc
  ‖∫ y in Ioi (1 : ℝ),
    zA0 1 ⌊y⌋₊ q chi *
     (y : ℂ) ^ (-(s + 1))‖ ≤
    ∫ y in Ioi (1 : ℝ),
     ‖zA0 1 ⌊y⌋₊ q chi *
      (y : ℂ) ^ (-(s + 1))‖ :=
   norm_integral_le_integral_norm _
  _ ≤ ∫ y in Ioi (1 : ℝ),
     (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) *
      y ^ (-(s.re + 1)) :=
   setIntegral_mono_ae_restrict hActual.norm hDom hBound
  _ = (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) *
    ∫ y in Ioi (1 : ℝ), y ^ (-(s.re + 1)) := by
   rw [integral_const_mul]
  _ = (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) / s.re := by
   rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
   field_simp [hs.ne']
   ring
lemma zbP0
  {q : ℕ} [NeZero q] (hq : 1 < q)
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  {sigma t : ℝ} (hsigma_lower : (1 / 2 : ℝ) ≤ sigma)
  (hsigma_upper : sigma ≤ 2) :
  ‖DirichletCharacter.LFunction chi ((sigma : ℂ) + t * I)‖ ≤
   2 * (|t| + 2) * Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
 let s : ℂ := (sigma : ℂ) + t * I
 have hsigma_pos : 0 < sigma := by linarith
 have hsre : s.re = sigma := by simp [s]
 have hspos : 0 < s.re := hsre.symm ▸ hsigma_pos
 have hscale : 0 ≤ Real.sqrt (q : ℝ) * Real.log (q : ℝ) :=
  (zbO0 hq).le
 have hnormS : ‖s‖ ≤ |t| + 2 := by
  calc
   ‖s‖ ≤ ‖(sigma : ℂ)‖ + ‖(t : ℂ) * I‖ := by
    simpa only [s] using norm_add_le (sigma : ℂ) ((t : ℂ) * I)
   _ = |sigma| + |t| := by simp [Real.norm_eq_abs]
   _ = sigma + |t| := by rw [abs_of_nonneg hsigma_pos.le]
   _ ≤ |t| + 2 := by linarith
 have hinv : 1 / sigma ≤ 2 := by
  apply (div_le_iff₀ hsigma_pos).2
  linarith
 have hquot :
   (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) / sigma ≤
    2 * (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) := by
  calc
   (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) / sigma =
     (1 / sigma) *
      (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) := by ring
   _ ≤ 2 * (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) :=
    mul_le_mul_of_nonneg_right hinv hscale
 have hIntegral := zdx0 hq chi hchi hspos
 rw [hsre] at hIntegral
 change ‖DirichletCharacter.LFunction chi s‖ ≤ _
 calc
  ‖DirichletCharacter.LFunction chi s‖ =
    ‖s‖ *
     ‖∫ y in Ioi (1 : ℝ),
      zA0 1 ⌊y⌋₊ q chi *
       (y : ℂ) ^ (-(s + 1))‖ := by
   rw [zdw0 hq chi hchi s hspos,
    norm_mul]
  _ ≤ ‖s‖ *
    ((Real.sqrt (q : ℝ) * Real.log (q : ℝ)) / sigma) :=
   mul_le_mul_of_nonneg_left hIntegral (norm_nonneg s)
  _ ≤ (|t| + 2) *
    ((Real.sqrt (q : ℝ) * Real.log (q : ℝ)) / sigma) :=
   mul_le_mul_of_nonneg_right hnormS
    (div_nonneg hscale hsigma_pos.le)
  _ ≤ (|t| + 2) *
    (2 * (Real.sqrt (q : ℝ) * Real.log (q : ℝ))) :=
   mul_le_mul_of_nonneg_left hquot (by positivity)
  _ = 2 * (|t| + 2) * Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
   ring
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Set MeasureTheory
private lemma zdy0
  (z : ℂ) (n : ℕ) :
  (Complex.Gamma z)⁻¹ =
   (∏ j ∈ Finset.range n, (z + j)) * (Complex.Gamma (z + n))⁻¹ := by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [ih, Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one,
    Finset.prod_range_succ, Nat.cast_succ]
   ring_nf
private lemma zdz0
  (w X : ℂ) (d : ℝ) (hX : 0 < X.re) (hd : 0 < d)
  (hsum : X + (d : ℂ) = w + 11) :
  Complex.Gamma X / Complex.Gamma w =
   (∏ j ∈ Finset.range 11, (w + j)) *
    (Complex.betaIntegral X d / Complex.Gamma d) := by
 have hXd : 0 < (X + (d : ℂ)).re := by simp; linarith
 have hGXd := Complex.Gamma_ne_zero_of_re_pos hXd
 have hGd := Complex.Gamma_ne_zero_of_re_pos
  (show 0 < ((d : ℂ)).re by simpa)
 rw [div_eq_mul_inv, zdy0 w 11]
 have hsum' : w + (11 : ℕ) = X + (d : ℂ) := by simpa using hsum.symm
 rw [hsum', Complex.betaIntegral_eq_Gamma_mul_div X d hX
  (show 0 < ((d : ℂ)).re by simpa)]
 field_simp [hGXd, hGd]
private lemma zdA0
  {u : ℂ} {q : ℝ} (hu : (1 / 4 : ℝ) ≤ u.re)
  (hq : (1 / 2 : ℝ) ≤ q) :
  ‖Complex.betaIntegral u q‖ ≤ 12 := by
 rw [Complex.betaIntegral]
 let f : ℝ → ℂ := fun x =>
  (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ ((q : ℂ) - 1)
 let g : ℝ → ℝ := fun x =>
  2 * x ^ (-(3 / 4 : ℝ)) + 2 * (1 - x) ^ (-(1 / 2 : ℝ))
 have hxpow : IntervalIntegrable (fun x : ℝ => x ^ (-(3 / 4 : ℝ))) volume 0 1 :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num)
 have hhalfpow :
   IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 1 :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num)
 have hsubpow :
   IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
  simpa only [sub_zero, sub_self] using (hhalfpow.comp_sub_left 1).symm
 have hg : IntervalIntegrable g volume 0 1 :=
  (hxpow.const_mul 2).add (hsubpow.const_mul 2)
 have hf : IntervalIntegrable f volume 0 1 :=
  Complex.betaIntegral_convergent
   (lt_of_lt_of_le (by norm_num) hu)
   (show 0 < ((q : ℂ)).re by simp; linarith)
 have hpoint : ∀ x : ℝ, x ∈ Icc 0 1 → ‖f x‖ ≤ g x := by
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx0
  ·have hzero : ‖(0 : ℂ) ^ (u - 1)‖ ≤ 1 := by
    by_cases h : u - 1 = 0
    ·rw [h, Complex.cpow_zero, norm_one]
    ·rw [Complex.zero_cpow h, norm_zero]
     norm_num
   have htwo : ‖(0 : ℂ) ^ (u - 1)‖ ≤ 2 := hzero.trans (by norm_num)
   simpa [f, g] using htwo
  rcases eq_or_ne x 1 with rfl | hx1
  ·have hzero : ‖(0 : ℂ) ^ ((q : ℂ) - 1)‖ ≤ 1 := by
    by_cases h : (q : ℂ) - 1 = 0
    ·rw [h, Complex.cpow_zero, norm_one]
    ·rw [Complex.zero_cpow h, norm_zero]
     norm_num
   have htwo : ‖(0 : ℂ) ^ ((q : ℂ) - 1)‖ ≤ 2 := hzero.trans (by norm_num)
   simpa [f, g] using htwo
  have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  have hxlt : x < 1 := lt_of_le_of_ne hx.2 hx1
  have hsubpos : 0 < 1 - x := sub_pos.mpr hxlt
  dsimp [f]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
  rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by norm_num,
   Complex.norm_cpow_eq_rpow_re_of_pos hsubpos]
  simp only [sub_re, one_re, ofReal_re]
  have hxpow_le : x ^ (u.re - 1) ≤ x ^ (-(3 / 4 : ℝ)) :=
   Real.rpow_le_rpow_of_exponent_ge hxpos hx.2 (by linarith)
  have hsubpow_le :
    (1 - x) ^ (q - 1) ≤ (1 - x) ^ (-(1 / 2 : ℝ)) :=
   Real.rpow_le_rpow_of_exponent_ge hsubpos (sub_le_self 1 hxpos.le) (by linarith)
  have hxnonneg := Real.rpow_nonneg hxpos.le (u.re - 1)
  have hsubnonneg := Real.rpow_nonneg hsubpos.le (q - 1)
  have hbase :
    x ^ (u.re - 1) * (1 - x) ^ (q - 1) ≤
     x ^ (-(3 / 4 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) :=
   mul_le_mul hxpow_le hsubpow_le hsubnonneg
    (Real.rpow_nonneg hxpos.le (-(3 / 4 : ℝ)))
  have hmajor :
    x ^ (-(3 / 4 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) ≤ g x := by
   by_cases hhalf : x ≤ 1 / 2
   ·have hsubhalf : (1 / 2 : ℝ) ≤ 1 - x := by linarith
    have hone :
      (1 - x) ^ (-(1 / 2 : ℝ)) ≤ (1 - x) ^ (-(1 : ℝ)) :=
     Real.rpow_le_rpow_of_exponent_ge hsubpos (sub_le_self 1 hxpos.le) (by norm_num)
    have hinv : (1 - x) ^ (-(1 : ℝ)) ≤ 2 := by
     rw [Real.rpow_neg_one, ← one_div]
     exact (one_div_le hsubpos (by norm_num)).2 hsubhalf
    dsimp [g]
    have hxrp := Real.rpow_nonneg hxpos.le (-(3 / 4 : ℝ))
    have hsrp := Real.rpow_nonneg hsubpos.le (-(1 / 2 : ℝ))
    nlinarith
   ·have hxhalf : (1 / 2 : ℝ) ≤ x := le_of_not_ge hhalf
    have hone :
      x ^ (-(3 / 4 : ℝ)) ≤ x ^ (-(1 : ℝ)) :=
     Real.rpow_le_rpow_of_exponent_ge hxpos hx.2 (by norm_num)
    have hinv : x ^ (-(1 : ℝ)) ≤ 2 := by
     rw [Real.rpow_neg_one, ← one_div]
     exact (one_div_le hxpos (by norm_num)).2 hxhalf
    dsimp [g]
    have hxrp := Real.rpow_nonneg hxpos.le (-(3 / 4 : ℝ))
    have hsrp := Real.rpow_nonneg hsubpos.le (-(1 / 2 : ℝ))
    nlinarith
  exact hbase.trans hmajor
 calc
  _ ≤ ∫ x in (0 : ℝ)..1, ‖f x‖ :=
   intervalIntegral.norm_integral_le_integral_norm (by norm_num)
  _ ≤ ∫ x in (0 : ℝ)..1, g x :=
   intervalIntegral.integral_mono_on (by norm_num) hf.norm hg hpoint
  _ = 12 := by
   dsimp [g]
   rw [intervalIntegral.integral_add (hxpow.const_mul 2) (hsubpow.const_mul 2),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
   have hsub :
     (∫ x in (0 : ℝ)..1, (1 - x) ^ (-(1 / 2 : ℝ))) =
      ∫ x in (0 : ℝ)..1, x ^ (-(1 / 2 : ℝ)) := by
    simpa using intervalIntegral.integral_comp_sub_left
     (a := (0 : ℝ)) (b := 1) (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) 1
   rw [hsub, integral_rpow (Or.inl (by norm_num)),
    integral_rpow (Or.inl (by norm_num))]
   norm_num
private lemma zdB0 :
  ∃ K : ℝ, 0 < K ∧ ∀ d : ℝ, (1 / 2 : ℝ) ≤ d → d ≤ 11 →
   ‖(Complex.Gamma (d : ℂ))⁻¹‖ ≤ K := by
 have hcont : Continuous (fun d : ℝ => ‖(Complex.Gamma (d : ℂ))⁻¹‖) :=
  (Complex.differentiable_one_div_Gamma.continuous.comp
   Complex.continuous_ofReal).norm
 obtain ⟨c, hc⟩ := bddAbove_def.mp
  (IsCompact.bddAbove_image isCompact_Icc hcont.continuousOn)
 let K : ℝ := max c 0 + 1
 refine ⟨K, by dsimp [K]; linarith [le_max_right c 0], ?_⟩
 intro d hd hd11
 have hdmem : d ∈ Icc (1 / 2 : ℝ) 11 := ⟨hd, hd11⟩
 exact (hc _ (mem_image_of_mem _ hdmem)).trans
  (by dsimp [K]; linarith [le_max_left c 0])
private lemma zdC0
  (w : ℂ) (t : ℝ)
  (hwlower : -(5 : ℝ) ≤ w.re) (hwupper : w.re ≤ (3 / 4 : ℝ))
  (hwim : |w.im| = |t| / 2) :
  ‖∏ j ∈ Finset.range 11, (w + j)‖ ≤
   (6 : ℝ) ^ 11 * (|t| + 2) ^ 11 := by
 have hfactor : ∀ j ∈ Finset.range 11,
   ‖w + (j : ℂ)‖ ≤ 6 * (|t| + 2) := by
  intro j hj
  have hjlt : j < 11 := Finset.mem_range.mp hj
  have hjle : j ≤ 10 := Nat.le_pred_of_lt hjlt
  have hjreal : (j : ℝ) ≤ 10 := by exact_mod_cast hjle
  have hjnonneg : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hreabs : |(w + (j : ℂ)).re| ≤ 43 / 4 := by
   rw [add_re, natCast_re]
   apply abs_le.mpr
   constructor <;> linarith
  have himabs : |(w + (j : ℂ)).im| = |t| / 2 := by
   simp only [add_im, natCast_im, add_zero, hwim]
  calc
   ‖w + (j : ℂ)‖ ≤ |(w + (j : ℂ)).re| + |(w + (j : ℂ)).im| :=
    Complex.norm_le_abs_re_add_abs_im _
   _ ≤ 43 / 4 + |t| / 2 := by rw [himabs]; gcongr
   _ ≤ 6 * (|t| + 2) := by nlinarith [abs_nonneg t]
 calc
  ‖∏ j ∈ Finset.range 11, (w + j)‖ ≤
    ∏ j ∈ Finset.range 11, ‖w + (j : ℂ)‖ :=
   Finset.norm_prod_le _ _
  _ ≤ ∏ _j ∈ Finset.range 11, (6 * (|t| + 2)) := by
   exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) hfactor
  _ = (6 * (|t| + 2)) ^ 11 := by simp
  _ = (6 : ℝ) ^ 11 * (|t| + 2) ^ 11 := by ring
private lemma zdD0
  (K : ℝ)
  (hK : ∀ d : ℝ, (1 / 2 : ℝ) ≤ d → d ≤ 11 →
   ‖(Complex.Gamma (d : ℂ))⁻¹‖ ≤ K)
  (a : ℝ) (s : ℂ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
  (hslo : -(10 : ℝ) ≤ s.re) (hshi : s.re ≤ (1 / 2 : ℝ)) :
  ‖Complex.Gamma ((1 - s + (a : ℂ)) / 2) /
    Complex.Gamma ((s + (a : ℂ)) / 2)‖ ≤
   (12 * K * 6 ^ 11) * (|s.im| + 2) ^ 11 := by
 let w : ℂ := ((starRingEnd ℂ) s + (a : ℂ)) / 2
 let X : ℂ := (1 - s + (a : ℂ)) / 2
 let d : ℝ := 21 / 2 + s.re
 have hwlower : -(5 : ℝ) ≤ w.re := by
  rw [show w.re = (s.re + a) / 2 by norm_num [w]]
  linarith
 have hwupper : w.re ≤ (3 / 4 : ℝ) := by
  rw [show w.re = (s.re + a) / 2 by norm_num [w]]
  linarith
 have hwim : |w.im| = |s.im| / 2 := by
  rw [show w.im = -s.im / 2 by norm_num [w], abs_div, abs_neg]
  norm_num
 have hX : (1 / 4 : ℝ) ≤ X.re := by
  rw [show X.re = (1 - s.re + a) / 2 by norm_num [X]]
  linarith
 have hdlo : (1 / 2 : ℝ) ≤ d := by dsimp [d]; linarith
 have hdhi : d ≤ 11 := by dsimp [d]; linarith
 have hsum : X + (d : ℂ) = w + 11 := by
  dsimp [X, d, w]
  apply Complex.ext
  ·norm_num
   ring
  ·norm_num
 have hidentity := zdz0 w X d
  (lt_of_lt_of_le (by norm_num) hX) (lt_of_lt_of_le (by norm_num) hdlo) hsum
 have hwconj : w = (starRingEnd ℂ) ((s + (a : ℂ)) / 2) := by
  dsimp [w]
  rw [map_div₀, map_add, map_ofNat]
  norm_num
 have hdennorm :
   ‖Complex.Gamma ((s + (a : ℂ)) / 2)‖ = ‖Complex.Gamma w‖ := by
  have h := congrArg norm (Complex.Gamma_conj ((s + (a : ℂ)) / 2))
  rw [Complex.norm_conj] at h
  rw [hwconj, h]
 have hquotnorm :
   ‖Complex.Gamma X / Complex.Gamma ((s + (a : ℂ)) / 2)‖ =
    ‖Complex.Gamma X / Complex.Gamma w‖ := by
  simp only [norm_div, hdennorm]
 have hprod := zdC0 w s.im hwlower hwupper hwim
 have hresidual :
   ‖Complex.betaIntegral X d / Complex.Gamma d‖ ≤ 12 * K := by
  rw [div_eq_mul_inv, norm_mul]
  exact mul_le_mul (zdA0 hX hdlo)
   (hK d hdlo hdhi) (norm_nonneg _) (by norm_num)
 rw [show (1 - s + (a : ℂ)) / 2 = X by rfl, hquotnorm, hidentity, norm_mul]
 calc
  _ ≤ ((6 : ℝ) ^ 11 * (|s.im| + 2) ^ 11) * (12 * K) :=
   mul_le_mul hprod hresidual (norm_nonneg _)
    (mul_nonneg (by positivity) (by positivity))
  _ = (12 * K * 6 ^ 11) * (|s.im| + 2) ^ 11 := by ring
private lemma zdE0
  (a : ℝ) (s : ℂ) (hs : s.re ≤ (1 / 2 : ℝ)) :
  ‖Complex.Gammaℝ (1 - s + (a : ℂ)) /
    Complex.Gammaℝ (s + (a : ℂ))‖ ≤
   ‖Complex.Gamma ((1 - s + (a : ℂ)) / 2) /
    Complex.Gamma ((s + (a : ℂ)) / 2)‖ := by
 rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def]
 have hfactor :
   ((Real.pi : ℂ) ^ (-(1 - s + (a : ℂ)) / 2) *
     Complex.Gamma ((1 - s + (a : ℂ)) / 2)) /
    ((Real.pi : ℂ) ^ (-(s + (a : ℂ)) / 2) *
     Complex.Gamma ((s + (a : ℂ)) / 2)) =
   (((Real.pi : ℂ) ^ (-(1 - s + (a : ℂ)) / 2)) /
     ((Real.pi : ℂ) ^ (-(s + (a : ℂ)) / 2))) *
    (Complex.Gamma ((1 - s + (a : ℂ)) / 2) /
     Complex.Gamma ((s + (a : ℂ)) / 2)) := by
  rw [div_eq_mul_inv, mul_inv]
  ring
 rw [hfactor, norm_mul]
 apply mul_le_of_le_one_left (norm_nonneg _)
 rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
  Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, ← Real.rpow_sub Real.pi_pos]
 have hexp :
   (-(1 - s + (a : ℂ)) / 2).re - (-(s + (a : ℂ)) / 2).re =
    s.re - 1 / 2 := by
  norm_num
  ring
 rw [hexp]
 exact Real.rpow_le_one_of_one_le_of_nonpos
  (le_trans (by norm_num) Real.two_le_pi) (by linarith)
private lemma zdF0
  {q : ℕ} {chi : DirichletCharacter ℂ q} (hchi : chi.Even) :
  (chi⁻¹).Even := by
 simp only [DirichletCharacter.Even] at hchi ⊢
 rw [MulChar.inv_apply_eq_inv', hchi, inv_one]
private lemma zdG0
  {q : ℕ} {chi : DirichletCharacter ℂ q} (hchi : chi.Odd) :
  (chi⁻¹).Odd := by
 simp only [DirichletCharacter.Odd] at hchi ⊢
 rw [MulChar.inv_apply_eq_inv', hchi]
 norm_num
lemma zbz0 :
  ∃ C : ℝ, 0 < C ∧
   ∀ (q : ℕ) [NeZero q]
    (chi : DirichletCharacter ℂ q) (s : ℂ),
    -(10 : ℝ) ≤ s.re →
    s.re ≤ (1 / 2 : ℝ) →
    ‖DirichletCharacter.gammaFactor chi⁻¹ (1 - s) /
     DirichletCharacter.gammaFactor chi s‖ ≤
     C * (|s.im| + 2) ^ 11 := by
 obtain ⟨K, hKpos, hK⟩ := zdB0
 let C : ℝ := 12 * K * 6 ^ 11
 refine ⟨C, by dsimp [C]; positivity, ?_⟩
 intro q _ chi s hslo hshi
 have hbound (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
   ‖Complex.Gammaℝ (1 - s + (a : ℂ)) /
     Complex.Gammaℝ (s + (a : ℂ))‖ ≤
    C * (|s.im| + 2) ^ 11 := by
  exact (zdE0 a s hshi).trans
   (zdD0 K hK a s ha0 ha1 hslo hshi)
 rcases chi.even_or_odd with heven | hodd
 ·rw [(zdF0 heven).gammaFactor_def, heven.gammaFactor_def]
  simpa using hbound 0 (by norm_num) (by norm_num)
 ·rw [(zdG0 hodd).gammaFactor_def, hodd.gammaFactor_def]
  convert hbound 1 (by norm_num) (by norm_num) using 1
  all_goals norm_num
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex
lemma zbQ0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) (z : ℂ)
  (hz : (2 : ℝ) ≤ z.re) :
  ‖DirichletCharacter.LFunction chi z‖ ≤ 3 := by
 have hz1 : 1 < z.re := one_lt_two.trans_le hz
 have hsummable : LSeriesSummable (chi ·) z :=
  DirichletCharacter.LSeriesSummable_of_one_lt_re chi hz1
 rw [DirichletCharacter.LFunction_eq_LSeries chi hz1, LSeries]
 calc
  ‖∑' n : ℕ, LSeries.term (chi ·) z n‖ ≤
    ∑' n : ℕ, ‖LSeries.term (chi ·) z n‖ :=
   norm_tsum_le_tsum_norm hsummable.norm
  _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
   apply hsummable.norm.tsum_le_tsum
   ·intro n
    rw [LSeries.norm_term_eq]
    split_ifs with hn
    ·simp
    ·have hn1 : (1 : ℝ) ≤ n := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
     have hpow : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ z.re := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn1 hz
     calc
      ‖chi n‖ / (n : ℝ) ^ z.re ≤ 1 / (n : ℝ) ^ z.re :=
       div_le_div_of_nonneg_right (chi.norm_le_one n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) z.re)
      _ ≤ 1 / (n : ℝ) ^ 2 :=
       one_div_le_one_div_of_le (by positivity) hpow
   ·exact Real.summable_one_div_nat_pow.mpr (by norm_num)
  _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  _ ≤ 3 := by nlinarith [Real.pi_nonneg, Real.pi_le_four]
lemma zdH0 :
  ∃ C : ℝ, 0 < C ∧
   ∀ (q : ℕ) [NeZero q], 1 < q →
    ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
     ∀ s : ℂ, -(10 : ℝ) ≤ s.re → s.re ≤ (1 / 2 : ℝ) →
      ‖DirichletCharacter.LFunction chi s‖ ≤
       C * ((q : ℝ) * (|s.im| + 2)) ^ 12 := by
 obtain ⟨Cgamma, hCgamma, hgamma⟩ :=
  zbz0
 refine ⟨3 * Cgamma, mul_pos (by norm_num) hCgamma, ?_⟩
 intro q _ hq chi hchi s hslo hshi
 have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
 have hq1 : (1 : ℝ) ≤ q := one_le_two.trans hq2
 have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hq1
 have hqpos : (0 : ℝ) < q := zero_lt_one.trans_le hq1
 have hT2 : (2 : ℝ) ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
 have hT1 : (1 : ℝ) ≤ |s.im| + 2 := one_le_two.trans hT2
 have hT0 : (0 : ℝ) ≤ |s.im| + 2 := zero_le_one.trans hT1
 have hchiInv : chi⁻¹.IsPrimitive := by
  rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
  exact hchi
 have hgamma' := hgamma q chi s hslo hshi
 rw [zdj0 hq chi hchi s hshi]
 by_cases hmid : -(1 : ℝ) ≤ s.re
 ·have hreflected := zbP0 hq chi⁻¹ hchiInv
   (sigma := 1 - s.re) (t := -s.im) (by linarith) (by linarith)
  have hreflectArg :
    (((1 - s.re : ℝ) : ℂ) + ((-s.im : ℝ) : ℂ) * I) = 1 - s := by
   apply Complex.ext <;> simp
  rw [hreflectArg] at hreflected
  simp only [abs_neg] at hreflected
  have hqpow :
    (q : ℝ) ^ ((1 : ℝ) / 2 - s.re) ≤ (q : ℝ) ^ (2 : ℕ) := by
   rw [← Real.rpow_natCast]
   exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hsqrt : Real.sqrt (q : ℝ) ≤ q :=
   Real.sqrt_le_self_iff.mpr (Or.inr hq1)
  have hlog : Real.log (q : ℝ) ≤ q :=
   (Real.log_le_sub_one_of_pos hqpos).trans
    (sub_le_self _ zero_le_one)
  have hqpowFour : (q : ℝ) ^ 4 ≤ (q : ℝ) ^ 12 :=
   pow_le_pow_right₀ hq1 (by norm_num)
  calc
   (q : ℝ) ^ ((1 : ℝ) / 2 - s.re) *
      ‖DirichletCharacter.LFunction chi⁻¹ (1 - s)‖ *
     ‖DirichletCharacter.gammaFactor chi⁻¹ (1 - s) /
      DirichletCharacter.gammaFactor chi s‖ ≤
     (q : ℝ) ^ 2 *
       (2 * (|s.im| + 2) * Real.sqrt (q : ℝ) * Real.log (q : ℝ)) *
      (Cgamma * (|s.im| + 2) ^ 11) := by
    gcongr
   _ ≤ (q : ℝ) ^ 2 *
       (2 * (|s.im| + 2) * (q : ℝ) * (q : ℝ)) *
      (Cgamma * (|s.im| + 2) ^ 11) := by
    gcongr
   _ = (2 * Cgamma) * (q : ℝ) ^ 4 * (|s.im| + 2) ^ 12 := by
    ring
   _ ≤ (3 * Cgamma) * (q : ℝ) ^ 12 * (|s.im| + 2) ^ 12 := by
    exact mul_le_mul_of_nonneg_right
     (mul_le_mul (by nlinarith) hqpowFour (pow_nonneg hq0 4)
      (by positivity))
     (pow_nonneg hT0 12)
   _ = (3 * Cgamma) * ((q : ℝ) * (|s.im| + 2)) ^ 12 := by
    rw [mul_pow]
    ring
 ·have hreflected := zbQ0 chi⁻¹ (1 - s) (by
   simp only [sub_re, one_re]
   linarith)
  have hqpow :
    (q : ℝ) ^ ((1 : ℝ) / 2 - s.re) ≤ (q : ℝ) ^ (11 : ℕ) := by
   rw [← Real.rpow_natCast]
   exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hqpowstep : (q : ℝ) ^ 11 ≤ (q : ℝ) ^ 12 := by
   rw [pow_succ]
   exact le_mul_of_one_le_right (pow_nonneg hq0 11) hq1
  have hTpowstep : (|s.im| + 2) ^ 11 ≤ (|s.im| + 2) ^ 12 := by
   rw [pow_succ]
   exact le_mul_of_one_le_right (pow_nonneg hT0 11) hT1
  calc
   (q : ℝ) ^ ((1 : ℝ) / 2 - s.re) *
      ‖DirichletCharacter.LFunction chi⁻¹ (1 - s)‖ *
     ‖DirichletCharacter.gammaFactor chi⁻¹ (1 - s) /
      DirichletCharacter.gammaFactor chi s‖ ≤
     (q : ℝ) ^ 11 * 3 * (Cgamma * (|s.im| + 2) ^ 11) := by
    gcongr
   _ = (3 * Cgamma) * (q : ℝ) ^ 11 * (|s.im| + 2) ^ 11 := by
    ring
   _ ≤ (3 * Cgamma) * (q : ℝ) ^ 12 * (|s.im| + 2) ^ 12 := by
    exact mul_le_mul
     (mul_le_mul_of_nonneg_left hqpowstep (by positivity)) hTpowstep
     (pow_nonneg hT0 11) (by positivity)
   _ = (3 * Cgamma) * ((q : ℝ) * (|s.im| + 2)) ^ 12 := by
    rw [mul_pow]
    ring
private lemma zdI0 (n : ℕ) : (n : ℝ) ≤ 4 ^ n := by
 induction n with
 | zero => norm_num
 | succ n ih =>
   rw [Nat.cast_succ, pow_succ]
   have hone : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
   nlinarith
lemma zdJ0 :
  ∃ A : ℕ, 12 ≤ A ∧
   ∀ (q : ℕ) [NeZero q], 1 < q →
    ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
     ∀ s : ℂ, -(10 : ℝ) ≤ s.re → s.re ≤ (1 / 2 : ℝ) →
      ‖DirichletCharacter.LFunction chi s‖ ≤
       ((q : ℝ) * (|s.im| + 2)) ^ A := by
 obtain ⟨C, _hCpos, hC⟩ :=
  zdH0
 obtain ⟨n : ℕ, hn⟩ := exists_nat_ge C
 refine ⟨n + 12, by omega, ?_⟩
 intro q _ hq chi hchi s hslo hshi
 have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
 have hT2 : (2 : ℝ) ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
 have hbase4 : (4 : ℝ) ≤ (q : ℝ) * (|s.im| + 2) := by
  nlinarith
 have hbase0 : (0 : ℝ) ≤ (q : ℝ) * (|s.im| + 2) :=
  zero_le_four.trans hbase4
 have hCbase : C ≤ ((q : ℝ) * (|s.im| + 2)) ^ n := by
  calc
   C ≤ (n : ℝ) := hn
   _ ≤ 4 ^ n := zdI0 n
   _ ≤ ((q : ℝ) * (|s.im| + 2)) ^ n :=
    pow_le_pow_left₀ (by norm_num) hbase4 n
 calc
  ‖DirichletCharacter.LFunction chi s‖ ≤
    C * ((q : ℝ) * (|s.im| + 2)) ^ 12 :=
   hC q hq chi hchi s hslo hshi
  _ ≤ ((q : ℝ) * (|s.im| + 2)) ^ n *
    ((q : ℝ) * (|s.im| + 2)) ^ 12 :=
   mul_le_mul_of_nonneg_right hCbase (pow_nonneg hbase0 12)
  _ = ((q : ℝ) * (|s.im| + 2)) ^ (n + 12) := by
   rw [pow_add]
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Metric
private lemma zdK0
  (t : ℝ) (z : ℂ)
  (hz : z ∈ sphere ((2 : ℂ) + t * I) 12) :
  -(10 : ℝ) ≤ z.re ∧ z.re ≤ 14 ∧
   |z.im| + 2 ≤ 7 * (|t| + 2) := by
 have hdist : ‖z - ((2 : ℂ) + t * I)‖ = 12 := by
  simpa [mem_sphere, Complex.dist_eq] using hz
 have hre : |z.re - 2| ≤ 12 := by
  calc
   |z.re - 2| = |(z - ((2 : ℂ) + t * I)).re| := by simp
   _ ≤ ‖z - ((2 : ℂ) + t * I)‖ := Complex.abs_re_le_norm _
   _ = 12 := hdist
 have him : |z.im - t| ≤ 12 := by
  calc
   |z.im - t| = |(z - ((2 : ℂ) + t * I)).im| := by simp
   _ ≤ ‖z - ((2 : ℂ) + t * I)‖ := Complex.abs_im_le_norm _
   _ = 12 := hdist
 have hz_im : |z.im| ≤ |t| + 12 := by
  have hadd := abs_add_le (z.im - t) t
  rw [sub_add_cancel] at hadd
  linarith
 constructor
 ·rw [abs_le] at hre
  linarith
 constructor
 ·rw [abs_le] at hre
  linarith
 ·linarith [abs_nonneg t]
lemma zdL0 :
  ∃ E : ℕ, 36 ≤ E ∧
   ∀ (q : ℕ) [NeZero q], 1 < q →
    ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
     ∀ (t : ℝ) (z : ℂ),
      z ∈ sphere ((2 : ℂ) + t * I) 12 →
       ‖DirichletCharacter.LFunction chi z‖ ≤
        ((q : ℝ) * (|t| + 2)) ^ E := by
 obtain ⟨A, hA, hstrip⟩ := zdJ0
 refine ⟨3 * A, by omega, ?_⟩
 intro q _ hq chi hchi t z hz
 obtain ⟨hzlo, _hzhi, hzheight⟩ := zdK0 t z hz
 let B : ℝ := (q : ℝ) * (|t| + 2)
 have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
 have hq1 : (1 : ℝ) ≤ q := one_le_two.trans hq2
 have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hq1
 have hqpos : (0 : ℝ) < q := zero_lt_one.trans_le hq1
 have hT2 : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
 have hT1 : (1 : ℝ) ≤ |t| + 2 := one_le_two.trans hT2
 have hB4 : (4 : ℝ) ≤ B := by
  dsimp [B]
  nlinarith
 have hB1 : (1 : ℝ) ≤ B := by linarith
 have hB0 : (0 : ℝ) ≤ B := zero_le_one.trans hB1
 have hqB : (q : ℝ) ≤ B := by
  calc
   (q : ℝ) = (q : ℝ) * 1 := by ring
   _ ≤ (q : ℝ) * (|t| + 2) :=
    mul_le_mul_of_nonneg_left hT1 hq0
   _ = B := rfl
 by_cases hleft : z.re ≤ (1 / 2 : ℝ)
 ·have hzT0 : (0 : ℝ) ≤ |z.im| + 2 := by positivity
  have hlocal : (q : ℝ) * (|z.im| + 2) ≤ B ^ 3 := by
   calc
    (q : ℝ) * (|z.im| + 2) ≤
      (q : ℝ) * (7 * (|t| + 2)) :=
     mul_le_mul_of_nonneg_left hzheight hq0
    _ = 7 * B := by simp [B]; ring
    _ ≤ B ^ 2 * B := by
     apply mul_le_mul_of_nonneg_right _ hB0
     nlinarith [sq_nonneg B]
    _ = B ^ 3 := by ring
  calc
   ‖DirichletCharacter.LFunction chi z‖ ≤
     ((q : ℝ) * (|z.im| + 2)) ^ A :=
    hstrip q hq chi hchi z hzlo hleft
   _ ≤ (B ^ 3) ^ A :=
    pow_le_pow_left₀ (mul_nonneg hq0 hzT0) hlocal A
   _ = B ^ (3 * A) := by rw [pow_mul]
 ·have hhalf : (1 / 2 : ℝ) ≤ z.re := le_of_not_ge hleft
  by_cases hcentral : z.re ≤ 2
  ·have hcentralBound := zbP0 hq chi hchi
     (sigma := z.re) (t := z.im) hhalf hcentral
   have hzarg : (((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * I) = z := by
    apply Complex.ext <;> simp
   rw [hzarg] at hcentralBound
   have hsqrt : Real.sqrt (q : ℝ) ≤ q :=
    Real.sqrt_le_self_iff.mpr (Or.inr hq1)
   have hlog : Real.log (q : ℝ) ≤ q :=
    (Real.log_le_sub_one_of_pos hqpos).trans
     (sub_le_self _ zero_le_one)
   have h14 : (14 : ℝ) ≤ B ^ 2 := by
    nlinarith [sq_nonneg B]
   have hcentralPower :
     2 * (|z.im| + 2) * Real.sqrt (q : ℝ) * Real.log (q : ℝ) ≤
      B ^ 4 := by
    calc
     2 * (|z.im| + 2) * Real.sqrt (q : ℝ) * Real.log (q : ℝ) ≤
       2 * (7 * (|t| + 2)) * (q : ℝ) * (q : ℝ) := by
      gcongr
     _ = 14 * (q : ℝ) * B := by simp [B]; ring
     _ ≤ 14 * B * B := by gcongr
     _ = 14 * B ^ 2 := by ring
     _ ≤ B ^ 2 * B ^ 2 :=
      mul_le_mul_of_nonneg_right h14 (sq_nonneg B)
     _ = B ^ 4 := by ring
   calc
    ‖DirichletCharacter.LFunction chi z‖ ≤
      2 * (|z.im| + 2) * Real.sqrt (q : ℝ) * Real.log (q : ℝ) :=
     hcentralBound
    _ ≤ B ^ 4 := hcentralPower
    _ ≤ B ^ (3 * A) :=
     pow_le_pow_right₀ hB1 (by omega)
  ·have hfar : (2 : ℝ) ≤ z.re := le_of_not_ge hcentral
   have hfarBound := zbQ0 chi z hfar
   have hBpow : B ≤ B ^ (3 * A) := by
    calc
     B = B ^ 1 := by simp
     _ ≤ B ^ (3 * A) := pow_le_pow_right₀ hB1 (by omega)
   exact hfarBound.trans (le_trans (by linarith) hBpow)
lemma zbR0 :
  ∃ A : ℕ, 37 ≤ A ∧
   ∀ (q : ℕ) [NeZero q], 1 < q →
    ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
     ∀ (t : ℝ) (z : ℂ),
      z ∈ sphere ((2 : ℂ) + t * I) 12 →
       ‖DirichletCharacter.LFunction chi z‖ ≤
        Real.exp
          ((A : ℝ) * Real.log ((q : ℝ) * (|t| + 2))) *
         ‖DirichletCharacter.LFunction chi ((2 : ℂ) + t * I)‖ := by
 obtain ⟨E, hE, habsolute⟩ :=
  zdL0
 refine ⟨E + 1, by omega, ?_⟩
 intro q _ hq chi hchi t z hz
 let c : ℂ := (2 : ℂ) + t * I
 let B : ℝ := (q : ℝ) * (|t| + 2)
 have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
 have hT2 : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
 have hB4 : (4 : ℝ) ≤ B := by
  dsimp [B]
  nlinarith
 have hBpos : (0 : ℝ) < B := zero_lt_four.trans_le hB4
 have hc : DirichletCharacter.LFunction chi c ≠ 0 := by
  have hc_re : 1 < c.re := by simp [c]
  rw [DirichletCharacter.LFunction_eq_LSeries chi hc_re]
  exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re chi hc_re
 have hinv : ‖(DirichletCharacter.LFunction chi c)⁻¹‖ ≤ 3 := by
  simpa [c] using zbc0 chi t
 have hone_center :
   (1 : ℝ) ≤ 3 * ‖DirichletCharacter.LFunction chi c‖ := by
  calc
   (1 : ℝ) = ‖(DirichletCharacter.LFunction chi c)⁻¹ *
     DirichletCharacter.LFunction chi c‖ := by
    rw [inv_mul_cancel₀ hc, norm_one]
   _ = ‖(DirichletCharacter.LFunction chi c)⁻¹‖ *
     ‖DirichletCharacter.LFunction chi c‖ := norm_mul _ _
   _ ≤ 3 * ‖DirichletCharacter.LFunction chi c‖ :=
    mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
 have hone_base_center :
   (1 : ℝ) ≤ B * ‖DirichletCharacter.LFunction chi c‖ := by
  exact hone_center.trans
   (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
 have habs : ‖DirichletCharacter.LFunction chi z‖ ≤ B ^ E := by
  simpa [B, c] using habsolute q hq chi hchi t z hz
 have hexp :
   Real.exp (((E + 1 : ℕ) : ℝ) * Real.log B) = B ^ (E + 1) := by
  rw [Real.exp_nat_mul, Real.exp_log hBpos]
 calc
  ‖DirichletCharacter.LFunction chi z‖ ≤ B ^ E := habs
  _ = B ^ E * 1 := by ring
  _ ≤ B ^ E * (B * ‖DirichletCharacter.LFunction chi c‖) :=
   mul_le_mul_of_nonneg_left hone_base_center (pow_nonneg hBpos.le E)
  _ = B ^ (E + 1) * ‖DirichletCharacter.LFunction chi c‖ := by
   rw [pow_succ]
   ring
  _ = Real.exp (((E + 1 : ℕ) : ℝ) * Real.log B) *
    ‖DirichletCharacter.LFunction chi c‖ := by rw [hexp]
  _ = Real.exp
     (((E + 1 : ℕ) : ℝ) *
      Real.log ((q : ℝ) * (|t| + 2))) *
    ‖DirichletCharacter.LFunction chi ((2 : ℂ) + t * I)‖ := by
   rfl
end BoundedGaps.Maynard
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology
private noncomputable def zx0 (u : ℝ) : ℂ :=
 (Ioi (1 : ℝ)).indicator (fun x : ℝ => ((Int.fract x : ℝ) : ℂ)) u
private noncomputable def zJ0 (s : ℂ) : ℂ :=
 mellin zx0 (-s)
private lemma zdM0 :
  Measurable zx0 := by
 exact (Complex.continuous_ofReal.measurable.comp measurable_fract).indicator
  measurableSet_Ioi
private lemma zbS0 (u : ℝ) :
  ‖zx0 u‖ ≤ 1 := by
 by_cases hu : 1 < u
 ·simpa [zx0, hu, Complex.norm_real, Real.norm_eq_abs,
   Int.abs_fract] using
   (Int.fract_lt_one u).le
 ·simp [zx0, hu]
private lemma zbT0 :
  LocallyIntegrable zx0 := by
 refine (locallyIntegrable_const (1 : ℂ)).mono
  zdM0.aestronglyMeasurable ?_
 filter_upwards with u
 simpa using zbS0 u
private lemma zbU0 :
  zx0 =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
 refine isBigO_iff.mpr ⟨1, Eventually.of_forall fun u => ?_⟩
 simpa using zbS0 u
private lemma zbV0 (b : ℝ) :
  zx0 =O[𝓝[>] 0] (fun u : ℝ => u ^ (-b)) := by
 have hsmall : ∀ᶠ u : ℝ in 𝓝[>] 0, u < 1 :=
  Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
 refine isBigO_iff.mpr ⟨1, ?_⟩
 filter_upwards [hsmall] with u hu
 simp [zx0, not_lt.mpr hu.le]
private lemma zbW0
  {s : ℂ} (hs : 0 < s.re) :
  MellinConvergent zx0 (-s) := by
 refine mellinConvergent_of_isBigO_rpow
  (a := 0) (b := (-s).re - 1)
  (zbT0.locallyIntegrableOn (Ioi 0))
  (by simpa using zbU0) ?_
  (zbV0 ((-s).re - 1)) ?_
 ·simpa using hs
 ·linarith
private lemma zdN0
  {s : ℂ} (hs : 0 < s.re) :
  DifferentiableAt ℂ zJ0 s := by
 have hMellin : DifferentiableAt ℂ (mellin zx0) (-s) := by
  refine mellin_differentiableAt_of_isBigO_rpow
   (a := 0) (b := (-s).re - 1)
   (zbT0.locallyIntegrableOn (Ioi 0))
   (by simpa using zbU0) ?_
   (zbV0 ((-s).re - 1)) ?_
  ·simpa using hs
  ·linarith
 exact hMellin.comp s differentiableAt_id.neg
private lemma zbn0 (s : ℂ) :
  zJ0 s =
   ∫ u in Ioi (1 : ℝ),
    (((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))) := by
 rw [zJ0, mellin]
 simp only [smul_eq_mul]
 calc
  (∫ u : ℝ in Ioi 0,
    (u : ℂ) ^ (-s - 1) * zx0 u) =
    ∫ u : ℝ in Ioi 0, (Ioi (1 : ℝ)).indicator
     (fun x : ℝ =>
      (x : ℂ) ^ (-s - 1) * ((Int.fract x : ℝ) : ℂ)) u := by
   refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
   by_cases hu : 1 < u <;> simp [zx0, hu]
  _ = ∫ u : ℝ in Ioi (0 : ℝ) ∩ Ioi 1,
    (u : ℂ) ^ (-s - 1) * ((Int.fract u : ℝ) : ℂ) := by
   rw [setIntegral_indicator measurableSet_Ioi]
  _ = ∫ u : ℝ in Ioi 1,
    (u : ℂ) ^ (-s - 1) * ((Int.fract u : ℝ) : ℂ) := by
   rw [Ioi_inter_Ioi, max_eq_right zero_le_one]
  _ = ∫ u : ℝ in Ioi 1,
    ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) := by
   refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
   rw [show -s - 1 = -(s + 1) by ring, mul_comm]
private lemma zdO0
  {s : ℂ} (hs : 0 < s.re) :
  ‖zJ0 s‖ ≤ 1 / s.re := by
 rw [zbn0]
 have hmajorant : IntegrableOn
   (fun u : ℝ => u ^ (-(s.re + 1))) (Ioi 1) :=
  integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
 have hconvergent := zbW0 hs
 rw [MellinConvergent] at hconvergent
 have hrestricted :=
  hconvergent.mono_set (Ioi_subset_Ioi zero_le_one)
 have hintegrable : IntegrableOn
   (fun u : ℝ =>
    ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)))
   (Ioi 1) := by
  refine hrestricted.congr_fun ?_ measurableSet_Ioi
  intro u hu
  simp only [smul_eq_mul]
  rw [zx0, indicator_of_mem hu, mul_comm]
  congr 1
  ring_nf
 have hbound : ∀ᵐ (u : ℝ) ∂volume.restrict (Ioi 1),
   ‖((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖ ≤
    u ^ (-(s.re + 1)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul,
   Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hu)]
  simp only [neg_re, add_re, one_re, Complex.norm_real, Real.norm_eq_abs,
   Int.abs_fract]
  exact mul_le_of_le_one_left
   (Real.rpow_nonneg (zero_lt_one.trans hu).le _)
   (Int.fract_lt_one u).le
 calc
  ‖∫ u : ℝ in Ioi 1,
    ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖ ≤
    ∫ u : ℝ in Ioi 1,
     ‖((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖ :=
   norm_integral_le_integral_norm _
  _ ≤ ∫ u : ℝ in Ioi 1, u ^ (-(s.re + 1)) :=
   setIntegral_mono_ae_restrict hintegrable.norm hmajorant hbound
  _ = 1 / s.re := by
   rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
   field_simp [hs.ne']
   ring
private lemma zdP0 :
  (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ)) =O[atTop]
   (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
 simpa [Nat.card_Icc] using
  (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)
private lemma zdQ0
  {s : ℂ} (hs : 1 < s.re) :
  riemannZeta s = s / (s - 1) - s * zJ0 s := by
 have hseries :
   riemannZeta s =
    s * ∫ u : ℝ in Ioi 1,
     (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, (1 : ℂ)) *
      (u : ℂ) ^ (-(s + 1)) := by
  have h := LSeries_eq_mul_integral_of_nonneg
   (fun _ : ℕ => (1 : ℝ)) (r := 1) zero_le_one hs
   zdP0 (fun _ => zero_le_one)
  calc
   riemannZeta s = LSeries (1 : ℕ → ℂ) s :=
    (LSeries_one_eq_riemannZeta hs).symm
   _ = LSeries (fun _ : ℕ => ((1 : ℝ) : ℂ)) s := by
    apply LSeries_congr
    simp
   _ = s * ∫ u : ℝ in Ioi 1,
     (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, (1 : ℂ)) *
      (u : ℂ) ^ (-(s + 1)) := by simpa using h
 have hfloor :
   (∫ u : ℝ in Ioi 1,
     (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, (1 : ℂ)) *
      (u : ℂ) ^ (-(s + 1))) =
    ∫ u : ℝ in Ioi 1,
     ((u : ℂ) - ((Int.fract u : ℝ) : ℂ)) *
      (u : ℂ) ^ (-(s + 1)) := by
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : 0 ≤ u := (zero_lt_one.trans hu).le
  have hfloorReal : (⌊u⌋₊ : ℝ) = u - Int.fract u := by
   rw [natCast_floor_eq_intCast_floor hu0]
   linarith [Int.floor_add_fract u]
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
   Nat.add_sub_cancel, mul_one]
  rw [← Complex.ofReal_natCast, hfloorReal, Complex.ofReal_sub]
 rw [hfloor] at hseries
 have hpure : IntegrableOn
   (fun u : ℝ => (u : ℂ) ^ (-s)) (Ioi 1) :=
  integrableOn_Ioi_cpow_of_lt (by simpa using hs) zero_lt_one
 have hfrac : IntegrableOn
   (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) *
    (u : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  have hconv := zbW0 (zero_lt_one.trans hs)
  rw [MellinConvergent] at hconv
  have hrestrict := hconv.mono_set (Ioi_subset_Ioi zero_le_one)
  refine hrestrict.congr_fun ?_ measurableSet_Ioi
  intro u hu
  simp only [smul_eq_mul]
  rw [zx0, indicator_of_mem hu, mul_comm]
  congr 1
  ring_nf
 have hpoint : ∀ u ∈ Ioi (1 : ℝ),
   ((u : ℂ) - ((Int.fract u : ℝ) : ℂ)) *
     (u : ℂ) ^ (-(s + 1)) =
    (u : ℂ) ^ (-s) -
     ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) := by
  intro u hu
  rw [sub_mul]
  congr 2
  have hu0 : (u : ℂ) ≠ 0 :=
   Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hu).ne'
  calc
   (u : ℂ) * (u : ℂ) ^ (-(s + 1)) =
     (u : ℂ) ^ 1 * (u : ℂ) ^ (-(s + 1)) := by rw [cpow_one]
   _ = (u : ℂ) ^ (1 + -(s + 1)) := (cpow_add _ _ hu0).symm
   _ = (u : ℂ) ^ (-s) := by congr 1; ring
 have hintegral :
   (∫ u : ℝ in Ioi 1,
     ((u : ℂ) - ((Int.fract u : ℝ) : ℂ)) *
      (u : ℂ) ^ (-(s + 1))) =
    (∫ u : ℝ in Ioi 1, (u : ℂ) ^ (-s)) -
     ∫ u : ℝ in Ioi 1,
      ((Int.fract u : ℝ) : ℂ) *
       (u : ℂ) ^ (-(s + 1)) := by
  rw [← integral_sub hpure hfrac]
  exact setIntegral_congr_fun measurableSet_Ioi hpoint
 rw [hintegral,
  integral_Ioi_cpow_of_lt (by simpa using hs) zero_lt_one,
  Complex.ofReal_one, one_cpow, ← zbn0] at hseries
 have hpole : -1 / (-s + 1) = 1 / (s - 1) := by
  rw [show -s + 1 = -(s - 1) by ring, div_neg]
  ring
 calc
  riemannZeta s = s * (-1 / (-s + 1) - zJ0 s) := hseries
  _ = s / (s - 1) - s * zJ0 s := by
   rw [hpole]
   ring
lemma riemannZeta₁_eq_abelIntegral
  (s : ℂ) (hs : 0 < s.re) :
  riemannZeta₁ s =
   s - s * (s - 1) *
    ∫ u in Set.Ioi (1 : ℝ),
     (((Int.fract u : ℝ) : ℂ) *
      (u : ℂ) ^ (-(s + 1))) := by
 let U : Set ℂ := {z | 0 < z.re}
 let rhs : ℂ → ℂ := fun z =>
  z - z * (z - 1) * zJ0 z
 have hUopen : IsOpen U := isOpen_lt continuous_const continuous_re
 have hleft : AnalyticOnNhd ℂ riemannZeta₁ U :=
  differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hUopen
 have hright : AnalyticOnNhd ℂ rhs U := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUopen
  exact (differentiableAt_id.sub
   ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
    (zdN0 hz))).differentiableWithinAt
 have heq : Set.EqOn riemannZeta₁ rhs U := by
  refine hleft.eqOn_of_preconnected_of_eventuallyEq hright
   (convex_halfSpace_re_gt 0).isPreconnected
   (show (2 : ℂ) ∈ U by simp [U]) ?_
  refine eventually_of_mem
   ((isOpen_lt continuous_const continuous_re).mem_nhds
    (show 1 < (2 : ℂ).re by norm_num)) ?_
  intro z hz
  have hz1 : z ≠ 1 := by
   intro h
   subst z
   norm_num at hz
  have hfactor : riemannZeta₁ z = (z - 1) * riemannZeta z := by
   rw [riemannZeta_eq_inv_sub_mul hz1]
   field_simp
  rw [hfactor, zdQ0 hz]
  dsimp [rhs]
  field_simp
 rw [heq hs]
 dsimp [rhs]
 rw [zbn0]
lemma norm_riemannZeta₁_le_abel
  (s : ℂ) (hs : 0 < s.re) :
  ‖riemannZeta₁ s‖ ≤
   ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re := by
 rw [riemannZeta₁_eq_abelIntegral s hs,
  ← zbn0]
 calc
  ‖s - s * (s - 1) * zJ0 s‖ ≤
    ‖s‖ + ‖s * (s - 1) * zJ0 s‖ := norm_sub_le _ _
  _ = ‖s‖ + ‖s‖ * ‖s - 1‖ * ‖zJ0 s‖ := by
   rw [norm_mul, norm_mul]
  _ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ * (1 / s.re) := by
   gcongr
   exact zdO0 hs
  _ = ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re := by ring
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Complex Metric Set
private lemma zbX0 :
  (1 : DirichletCharacter ℂ 1).Even := by
 rw [DirichletCharacter.Even]
 exact map_one _
lemma riemannZeta₁_eq_reflection_of_re_le
  (s : ℂ) (hs0 : s ≠ 0) (hs : s.re ≤ (1 / 2 : ℝ)) :
  riemannZeta₁ s =
   (1 - s) / s * riemannZeta₁ (1 - s) *
    (DirichletCharacter.gammaFactor
      (1 : DirichletCharacter ℂ 1) (1 - s) /
     DirichletCharacter.gammaFactor
      (1 : DirichletCharacter ℂ 1) s) := by
 have hs1 : s ≠ 1 := by
  intro h
  subst s
  norm_num at hs
 have hreflect0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
 have hGammaReflect : Gammaℝ (1 - s) ≠ 0 :=
  Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
 have hGammaR :
   riemannZeta₁ s =
    (1 - s) / s * riemannZeta₁ (1 - s) *
     (Gammaℝ (1 - s) / Gammaℝ s) := by
  by_cases hGamma : Gammaℝ s = 0
  ·obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hGamma
   have hn0 : n ≠ 0 := by
    intro hn0
    subst n
    simp at hn
    exact hs0 hn
   obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
   have hzeta : riemannZeta (-(2 * ((k + 1 : ℕ) : ℂ))) = 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using
     riemannZeta_neg_two_mul_nat_add_one k
   have harg1 : -(2 * ((k + 1 : ℕ) : ℂ)) ≠ 1 := by
    intro h
    have hreal := congrArg Complex.re h
    norm_num at hreal
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
   have hsub : -(2 * ((k + 1 : ℕ) : ℂ)) - 1 ≠ 0 :=
    sub_ne_zero.mpr harg1
   have hfactor := riemannZeta_eq_inv_sub_mul harg1
   rw [hzeta] at hfactor
   have hinv : (-(2 * ((k + 1 : ℕ) : ℂ)) - 1)⁻¹ ≠ 0 :=
    inv_ne_zero hsub
   have hzeta1 : riemannZeta₁ (-(2 * ((k + 1 : ℕ) : ℂ))) = 0 :=
    (mul_eq_zero.mp hfactor.symm).resolve_left hinv
   have hden : Gammaℝ (-(2 * ((k + 1 : ℕ) : ℂ))) = 0 := by
    simpa [hn] using hGamma
   rw [hn, hzeta1, hden]
   simp
  ·have hreflected :
     completedRiemannZeta (1 - s) =
      riemannZeta (1 - s) * Gammaℝ (1 - s) := by
    symm
    exact (eq_div_iff hGammaReflect).mp
     (riemannZeta_def_of_ne_zero hreflect0)
   have hzeta :
     riemannZeta s =
      riemannZeta (1 - s) * Gammaℝ (1 - s) / Gammaℝ s := by
    rw [riemannZeta_def_of_ne_zero hs0,
     ← completedRiemannZeta_one_sub s, hreflected]
   have hreg : riemannZeta₁ s = (s - 1) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hs1]
    field_simp
   have hreflect1 : 1 - s ≠ 1 := by
    intro h
    apply hs0
    linear_combination -h
   have hregReflect :
     riemannZeta₁ (1 - s) =
      ((1 - s) - 1) * riemannZeta (1 - s) := by
    rw [riemannZeta_eq_inv_sub_mul hreflect1]
    field_simp
   rw [hreg, hzeta, hregReflect]
   field_simp [hs0, hGamma]
   ring
 rw [zbX0.gammaFactor_def, zbX0.gammaFactor_def]
 exact hGammaR
private lemma zdR0
  (t : ℝ) (z : ℂ)
  (hz : z ∈ sphere ((2 : ℂ) + t * I) 4) :
  -(2 : ℝ) ≤ z.re ∧ z.re ≤ 6 ∧
   |z.im| + 2 ≤ 3 * (|t| + 2) ∧
    ‖z‖ ≤ 3 * (|t| + 2) := by
 have hdist : ‖z - ((2 : ℂ) + t * I)‖ = 4 := by
  simpa [mem_sphere, Complex.dist_eq] using hz
 have hre : |z.re - 2| ≤ 4 := by
  calc
   |z.re - 2| = |(z - ((2 : ℂ) + t * I)).re| := by simp
   _ ≤ ‖z - ((2 : ℂ) + t * I)‖ := Complex.abs_re_le_norm _
   _ = 4 := hdist
 have him : |z.im - t| ≤ 4 := by
  calc
   |z.im - t| = |(z - ((2 : ℂ) + t * I)).im| := by simp
   _ ≤ ‖z - ((2 : ℂ) + t * I)‖ := Complex.abs_im_le_norm _
   _ = 4 := hdist
 have hzIm : |z.im| ≤ |t| + 4 := by
  calc
   |z.im| = |(z.im - t) + t| := by rw [sub_add_cancel]
   _ ≤ |z.im - t| + |t| := abs_add_le _ _
   _ ≤ 4 + |t| := by linarith
   _ = |t| + 4 := by ring
 have hcenter : ‖(2 : ℂ) + t * I‖ ≤ 2 + |t| := by
  calc
   ‖(2 : ℂ) + t * I‖ ≤ ‖(2 : ℂ)‖ + ‖t * I‖ := norm_add_le _ _
   _ = 2 + |t| := by simp [Real.norm_eq_abs]
 have hnorm : ‖z‖ ≤ |t| + 6 := by
  calc
   ‖z‖ = ‖(z - ((2 : ℂ) + t * I)) + ((2 : ℂ) + t * I)‖ := by ring_nf
   _ ≤ ‖z - ((2 : ℂ) + t * I)‖ + ‖(2 : ℂ) + t * I‖ :=
    norm_add_le _ _
   _ ≤ 4 + (2 + |t|) := add_le_add (le_of_eq hdist) hcenter
   _ = |t| + 6 := by ring
 constructor
 ·rw [abs_le] at hre
  linarith
 constructor
 ·rw [abs_le] at hre
  linarith
 constructor
 ·linarith [abs_nonneg t]
 ·linarith [abs_nonneg t]
private lemma exists_pos_norm_riemannZeta₁_closedBall_one_le :
  ∃ C : ℝ, 0 < C ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
   ‖riemannZeta₁ z‖ ≤ C := by
 have hball : IsCompact (closedBall (0 : ℂ) 1) :=
  isCompact_closedBall (0 : ℂ) 1
 obtain ⟨C, hC⟩ := hball.exists_bound_of_continuousOn
  differentiable_riemannZeta₁.continuous.continuousOn
 refine ⟨max C 0 + 1, by linarith [le_max_right C 0], ?_⟩
 intro z hz
 exact (hC z hz).trans (by linarith [le_max_left C 0])
private lemma zdS0 (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by
 induction n with
 | zero => norm_num
 | succ n ih =>
   rw [Nat.cast_succ, pow_succ]
   have hone : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
   nlinarith
lemma exists_nat_norm_riemannZeta₁_radiusFourSphere_le :
  ∃ E : ℕ, 1 ≤ E ∧
   ∀ (t : ℝ) (z : ℂ),
    z ∈ sphere ((2 : ℂ) + t * I) 4 →
     ‖riemannZeta₁ z‖ ≤ (|t| + 2) ^ E := by
 obtain ⟨Ccompact, hCcompact, hcompact⟩ :=
  exists_pos_norm_riemannZeta₁_closedBall_one_le
 obtain ⟨Cgamma, hCgamma, hgamma⟩ :=
  zbz0
 let K : ℝ := max Ccompact (4 * Cgamma * 3 ^ 11)
 obtain ⟨n : ℕ, hn⟩ := exists_nat_ge K
 refine ⟨n + 19, by omega, ?_⟩
 intro t z hz
 obtain ⟨hzlo, hzhi, hzheight, hznorm⟩ :=
  zdR0 t z hz
 let T : ℝ := |t| + 2
 have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg t]
 have hT1 : (1 : ℝ) ≤ T := one_le_two.trans hT2
 have hT0 : (0 : ℝ) ≤ T := zero_le_one.trans hT1
 have hzsub : ‖z - 1‖ ≤ 4 * T := by
  calc
   ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
   _ ≤ 3 * T + 1 := add_le_add (by simpa [T] using hznorm) (by norm_num)
   _ ≤ 4 * T := by linarith
 have hKpow : K ≤ T ^ n := by
  calc
   K ≤ (n : ℝ) := hn
   _ ≤ 2 ^ n := zdS0 n
   _ ≤ T ^ n := pow_le_pow_left₀ (by norm_num) hT2 n
 by_cases hright : (1 / 2 : ℝ) ≤ z.re
 ·have habel := norm_riemannZeta₁_le_abel z (by linarith)
  have hrightBound : ‖riemannZeta₁ z‖ ≤ T ^ 7 := by
   calc
    ‖riemannZeta₁ z‖ ≤ ‖z‖ + ‖z‖ * ‖z - 1‖ / z.re := habel
    _ ≤ 3 * T + (3 * T) * (4 * T) / (1 / 2 : ℝ) := by
     gcongr
    _ = 3 * T + 24 * T ^ 2 := by ring
    _ ≤ T ^ 7 := by
     have hT5 : (32 : ℝ) ≤ T ^ 5 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT2 5
      norm_num at h
      exact h
     have hT7 : 32 * T ^ 2 ≤ T ^ 7 := by
      calc
       32 * T ^ 2 ≤ T ^ 5 * T ^ 2 :=
        mul_le_mul_of_nonneg_right hT5 (sq_nonneg T)
       _ = T ^ 7 := by ring
     nlinarith [sq_nonneg T]
  exact hrightBound.trans (pow_le_pow_right₀ hT1 (by omega))
 ·have hzleft : z.re ≤ (1 / 2 : ℝ) := le_of_not_ge hright
  by_cases hzsmall : ‖z‖ ≤ 1
  ·have hzball : z ∈ closedBall (0 : ℂ) 1 := by
    simpa [mem_closedBall, dist_zero_right] using hzsmall
   have hC : Ccompact ≤ K := le_max_left _ _
   calc
    ‖riemannZeta₁ z‖ ≤ Ccompact := hcompact z hzball
    _ ≤ K := hC
    _ ≤ T ^ n := hKpow
    _ ≤ T ^ (n + 19) := pow_le_pow_right₀ hT1 (by omega)
  ·have hz0 : z ≠ 0 := by
    intro h
    subst z
    simp at hzsmall
   have hreflect := riemannZeta₁_eq_reflection_of_re_le z hz0 hzleft
   have hreflectRe : (1 / 2 : ℝ) ≤ (1 - z).re := by simp; linarith
   have hreflectNorm : ‖1 - z‖ ≤ 4 * T := by
    calc
     ‖1 - z‖ = ‖z - 1‖ := by
      rw [show 1 - z = -(z - 1) by ring, norm_neg]
     _ ≤ 4 * T := hzsub
   have hreflectSub : ‖(1 - z) - 1‖ ≤ 3 * T := by
    simpa only [sub_sub_cancel_left, norm_neg] using
     (show ‖z‖ ≤ 3 * T by simpa [T] using hznorm)
   have hreflectAbel := norm_riemannZeta₁_le_abel (1 - z) (by linarith)
   have hreflectBound : ‖riemannZeta₁ (1 - z)‖ ≤ T ^ 7 := by
    calc
     ‖riemannZeta₁ (1 - z)‖ ≤
       ‖1 - z‖ + ‖1 - z‖ * ‖(1 - z) - 1‖ / (1 - z).re :=
      hreflectAbel
     _ ≤ 4 * T + (4 * T) * (3 * T) / (1 / 2 : ℝ) := by
      gcongr
     _ = 4 * T + 24 * T ^ 2 := by ring
     _ ≤ T ^ 7 := by
      have hT5 : (32 : ℝ) ≤ T ^ 5 := by
       have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT2 5
       norm_num at h
       exact h
      have hT7 : 32 * T ^ 2 ≤ T ^ 7 := by
       calc
        32 * T ^ 2 ≤ T ^ 5 * T ^ 2 :=
         mul_le_mul_of_nonneg_right hT5 (sq_nonneg T)
        _ = T ^ 7 := by ring
      nlinarith [sq_nonneg T]
   have hratio : ‖(1 - z) / z‖ ≤ 4 * T := by
    rw [norm_div]
    have hzOne : (1 : ℝ) ≤ ‖z‖ := le_of_not_ge hzsmall
    exact (div_le_iff₀ (norm_pos_iff.mpr hz0)).2 (by
     calc
      ‖1 - z‖ ≤ 4 * T := hreflectNorm
      _ ≤ 4 * T * ‖z‖ := by
       exact le_mul_of_one_le_right (by positivity) hzOne)
   have hgamma' := hgamma 1 (1 : DirichletCharacter ℂ 1) z
    (by linarith) hzleft
   have hgammaBound :
     ‖DirichletCharacter.gammaFactor
        (1 : DirichletCharacter ℂ 1)⁻¹ (1 - z) /
       DirichletCharacter.gammaFactor
        (1 : DirichletCharacter ℂ 1) z‖ ≤
      Cgamma * (3 * T) ^ 11 := by
    exact hgamma'.trans (mul_le_mul_of_nonneg_left
     (pow_le_pow_left₀ (by positivity) (by simpa [T] using hzheight) 11)
     hCgamma.le)
   have hinvOne : (1 : DirichletCharacter ℂ 1)⁻¹ = 1 := inv_one
   rw [hinvOne] at hgammaBound
   rw [hreflect, norm_mul, norm_mul]
   calc
    ‖(1 - z) / z‖ * ‖riemannZeta₁ (1 - z)‖ *
       ‖DirichletCharacter.gammaFactor
         (1 : DirichletCharacter ℂ 1) (1 - z) /
        DirichletCharacter.gammaFactor
         (1 : DirichletCharacter ℂ 1) z‖ ≤
      (4 * T) * T ^ 7 * (Cgamma * (3 * T) ^ 11) := by
     gcongr
    _ = (4 * Cgamma * 3 ^ 11) * T ^ 19 := by ring
    _ ≤ K * T ^ 19 :=
     mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hT0 19)
    _ ≤ T ^ n * T ^ 19 :=
     mul_le_mul_of_nonneg_right hKpow (pow_nonneg hT0 19)
    _ = T ^ (n + 19) := by rw [pow_add]
lemma exists_nat_norm_riemannZeta₁_radiusFourSphere_le_exp_mul_center :
  ∃ A : ℕ, 1 ≤ A ∧
   ∀ (t : ℝ) (z : ℂ),
    z ∈ sphere ((2 : ℂ) + t * I) 4 →
     ‖riemannZeta₁ z‖ ≤
      Real.exp ((A : ℝ) * Real.log (|t| + 2)) *
       ‖riemannZeta₁ ((2 : ℂ) + t * I)‖ := by
 obtain ⟨E, hE, habsolute⟩ :=
  exists_nat_norm_riemannZeta₁_radiusFourSphere_le
 refine ⟨E + 2, by omega, ?_⟩
 intro t z hz
 let c : ℂ := (2 : ℂ) + t * I
 let T : ℝ := |t| + 2
 have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg t]
 have hTpos : 0 < T := zero_lt_two.trans_le hT2
 have hc1 : c ≠ 1 := by intro h; have := congrArg Complex.re h; simp [c] at this
 have hzeta : riemannZeta c ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re (by simp [c])
 have hcenter : riemannZeta₁ c = (c - 1) * riemannZeta c := by
  rw [riemannZeta_eq_inv_sub_mul hc1]
  field_simp
 have hcsubNorm : (1 : ℝ) ≤ ‖c - 1‖ := by
  rw [show c - 1 = (1 : ℂ) + t * I by dsimp [c]; ring]
  have hre := Complex.abs_re_le_norm ((1 : ℂ) + t * I)
  simpa using hre
 have hcsubInv : ‖(c - 1)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  exact inv_le_one₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hc1)) |>.2 hcsubNorm
 have hzetaInv : ‖(riemannZeta c)⁻¹‖ ≤ 3 := by
  have h := zbc0
   (1 : DirichletCharacter ℂ 1) t
  simpa [DirichletCharacter.LFunction_modOne_eq, c] using h
 have hcenterInv : ‖(riemannZeta₁ c)⁻¹‖ ≤ 3 := by
  rw [hcenter, mul_inv_rev, norm_mul]
  nlinarith [mul_le_mul hcsubInv hzetaInv (norm_nonneg _)
   (by norm_num : (0 : ℝ) ≤ 1)]
 have hcenterNe : riemannZeta₁ c ≠ 0 := by
  rw [hcenter]
  exact mul_ne_zero (sub_ne_zero.mpr hc1) hzeta
 have honeCenter : (1 : ℝ) ≤ 3 * ‖riemannZeta₁ c‖ := by
  calc
   (1 : ℝ) = ‖(riemannZeta₁ c)⁻¹ * riemannZeta₁ c‖ := by
    rw [inv_mul_cancel₀ hcenterNe, norm_one]
   _ = ‖(riemannZeta₁ c)⁻¹‖ * ‖riemannZeta₁ c‖ := norm_mul _ _
   _ ≤ 3 * ‖riemannZeta₁ c‖ :=
    mul_le_mul_of_nonneg_right hcenterInv (norm_nonneg _)
 have hTcenter : (1 : ℝ) ≤ T ^ 2 * ‖riemannZeta₁ c‖ := by
  exact honeCenter.trans (mul_le_mul_of_nonneg_right
   (by nlinarith [sq_nonneg T]) (norm_nonneg _))
 have habs : ‖riemannZeta₁ z‖ ≤ T ^ E := by
  simpa [T, c] using habsolute t z (by simpa [c] using hz)
 have hexp : Real.exp (((E + 2 : ℕ) : ℝ) * Real.log T) = T ^ (E + 2) := by
  rw [Real.exp_nat_mul, Real.exp_log hTpos]
 calc
  ‖riemannZeta₁ z‖ ≤ T ^ E := habs
  _ = T ^ E * 1 := by ring
  _ ≤ T ^ E * (T ^ 2 * ‖riemannZeta₁ c‖) :=
   mul_le_mul_of_nonneg_left hTcenter (pow_nonneg hTpos.le E)
  _ = T ^ (E + 2) * ‖riemannZeta₁ c‖ := by rw [pow_add]; ring
  _ = Real.exp (((E + 2 : ℕ) : ℝ) * Real.log T) *
    ‖riemannZeta₁ c‖ := by rw [hexp]
  _ = Real.exp (((E + 2 : ℕ) : ℝ) * Real.log (|t| + 2)) *
    ‖riemannZeta₁ ((2 : ℂ) + t * I)‖ := rfl
end BoundedGaps.Maynard
end
end
section
namespace BoundedGaps.Maynard
open Complex Metric Set
noncomputable section
lemma zbo0 :
  ∃ A : ℕ, 37 ≤ A ∧
   ∀ (q : ℕ) [NeZero q], 1 < q →
    ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
     ∀ t : ℝ,
      ((∑ᶠ rho : ℂ,
        MeromorphicOn.divisor
         (DirichletCharacter.LFunction chi)
         (closedBall ((2 : ℂ) + t * I) 6) rho : ℤ) : ℝ) ≤
       2 * (A : ℝ) *
        Real.log ((q : ℝ) * (|t| + 2)) := by
 obtain ⟨A, hA, hgrowth⟩ :=
  zbR0
 refine ⟨A, hA, ?_⟩
 intro q _ hq chi hchi t
 let c : ℂ := (2 : ℂ) + t * I
 let B : ℝ := (q : ℝ) * (|t| + 2)
 let K : ℝ := (A : ℝ) * Real.log B
 let M : ℝ :=
  Real.exp K * ‖DirichletCharacter.LFunction chi c‖
 have hq2 : (2 : ℝ) ≤ q := by
  exact_mod_cast hq
 have hT2 : (2 : ℝ) ≤ |t| + 2 := by
  linarith [abs_nonneg t]
 have hB4 : (4 : ℝ) ≤ B := by
  dsimp [B]
  nlinarith
 have hBpos : 0 < B := zero_lt_four.trans_le hB4
 have hB1 : 1 ≤ B := by linarith
 have hc : DirichletCharacter.LFunction chi c ≠ 0 := by
  have hc_re : 1 < c.re := by simp [c]
  rw [DirichletCharacter.LFunction_eq_LSeries chi hc_re]
  exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re chi hc_re
 have hinv : ‖(DirichletCharacter.LFunction chi c)⁻¹‖ ≤ 3 := by
  simpa [c] using zbc0 chi t
 have hone_center :
   (1 : ℝ) ≤ 3 * ‖DirichletCharacter.LFunction chi c‖ := by
  calc
   (1 : ℝ) = ‖(DirichletCharacter.LFunction chi c)⁻¹ *
     DirichletCharacter.LFunction chi c‖ := by
    rw [inv_mul_cancel₀ hc, norm_one]
   _ = ‖(DirichletCharacter.LFunction chi c)⁻¹‖ *
     ‖DirichletCharacter.LFunction chi c‖ := norm_mul _ _
   _ ≤ 3 * ‖DirichletCharacter.LFunction chi c‖ :=
    mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
 have hBexp : B ≤ Real.exp K := by
  have hexp : Real.exp K = B ^ A := by
   dsimp [K]
   rw [Real.exp_nat_mul, Real.exp_log hBpos]
  rw [hexp]
  calc
   B = B ^ 1 := by ring
   _ ≤ B ^ A := pow_le_pow_right₀ hB1 (by omega)
 have hM : 1 ≤ M := by
  calc
   (1 : ℝ) ≤ 3 * ‖DirichletCharacter.LFunction chi c‖ :=
    hone_center
   _ ≤ B * ‖DirichletCharacter.LFunction chi c‖ := by
    gcongr
    linarith
   _ ≤ Real.exp K * ‖DirichletCharacter.LFunction chi c‖ :=
    mul_le_mul_of_nonneg_right hBexp (norm_nonneg _)
   _ = M := rfl
 have hf : AnalyticOnNhd ℂ
   (DirichletCharacter.LFunction chi) (closedBall c |(12 : ℝ)|) :=
  fun z _ =>
   (DirichletCharacter.differentiable_LFunction
    (zz0 hq chi hchi)).analyticAt z
 have hbound : ∀ z ∈ sphere c |(12 : ℝ)|,
   ‖DirichletCharacter.LFunction chi z‖ ≤ M := by
  intro z hz
  simpa [M, K, B, c] using
   hgrowth q hq chi hchi t z (by simpa using hz)
 have hjensen := hf.sum_divisor_le
  (r := (6 : ℝ)) (R := (12 : ℝ)) (M := M)
  (by norm_num) (by norm_num) hM hc hbound
 rw [show |(6 : ℝ)| = 6 by norm_num] at hjensen
 norm_num at hjensen
 have hratio :
   M / ‖DirichletCharacter.LFunction chi c‖ = Real.exp K := by
  dsimp [M]
  exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hc)
 have hKnonneg : 0 ≤ K :=
  mul_nonneg (Nat.cast_nonneg A) (Real.log_nonneg hB1)
 have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]
 have hquot : K / Real.log 2 ≤ 2 * K := by
  apply (div_le_iff₀ (lt_trans (by norm_num) hlog2)).2
  nlinarith
 calc
  ((∑ᶠ rho : ℂ,
    MeromorphicOn.divisor
     (DirichletCharacter.LFunction chi)
     (closedBall ((2 : ℂ) + t * I) 6) rho : ℤ) : ℝ) ≤
    Real.log (M / ‖DirichletCharacter.LFunction chi c‖) /
     Real.log 2 := by
      simpa [c] using hjensen
  _ = K / Real.log 2 := by rw [hratio, Real.log_exp]
  _ ≤ 2 * K := hquot
  _ = 2 * (A : ℝ) *
    Real.log ((q : ℝ) * (|t| + 2)) := by
   simp [K, B]
   ring
lemma exists_nat_finsum_divisor_riemannZeta₁_radiusThree_le :
  ∃ A : ℕ, 1 ≤ A ∧
   ∀ t : ℝ,
    ((∑ᶠ rho : ℂ,
      MeromorphicOn.divisor riemannZeta₁
       (closedBall ((2 : ℂ) + t * I) 3) rho : ℤ) : ℝ) ≤
     12 * (A : ℝ) * Real.log (|t| + 2) := by
 obtain ⟨A, hA, hgrowth⟩ :=
  exists_nat_norm_riemannZeta₁_radiusFourSphere_le_exp_mul_center
 refine ⟨A, hA, ?_⟩
 intro t
 let c : ℂ := (2 : ℂ) + t * I
 let T : ℝ := |t| + 2
 let K : ℝ := (A : ℝ) * Real.log T
 let M : ℝ := 3 * Real.exp K * ‖riemannZeta₁ c‖
 have hT2 : (2 : ℝ) ≤ T := by
  dsimp [T]
  linarith [abs_nonneg t]
 have hT1 : 1 ≤ T := by linarith
 have hc1 : c ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  simp [c] at hre
 have hzeta : riemannZeta c ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re (by simp [c])
 have hcenter : riemannZeta₁ c = (c - 1) * riemannZeta c := by
  rw [riemannZeta_eq_inv_sub_mul hc1]
  field_simp
 have hcsubNorm : (1 : ℝ) ≤ ‖c - 1‖ := by
  rw [show c - 1 = (1 : ℂ) + t * I by dsimp [c]; ring]
  have hre := Complex.abs_re_le_norm ((1 : ℂ) + t * I)
  simpa using hre
 have hcsubInv : ‖(c - 1)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  exact inv_le_one₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hc1)) |>.2
   hcsubNorm
 have hzetaInv : ‖(riemannZeta c)⁻¹‖ ≤ 3 := by
  have h := zbc0
   (1 : DirichletCharacter ℂ 1) t
  simpa [DirichletCharacter.LFunction_modOne_eq, c] using h
 have hcenterInv : ‖(riemannZeta₁ c)⁻¹‖ ≤ 3 := by
  rw [hcenter, mul_inv_rev, norm_mul]
  nlinarith [mul_le_mul hcsubInv hzetaInv (norm_nonneg _)
   (by norm_num : (0 : ℝ) ≤ 1)]
 have hc : riemannZeta₁ c ≠ 0 := by
  rw [hcenter]
  exact mul_ne_zero (sub_ne_zero.mpr hc1) hzeta
 have honeCenter : (1 : ℝ) ≤ 3 * ‖riemannZeta₁ c‖ := by
  calc
   (1 : ℝ) = ‖(riemannZeta₁ c)⁻¹ * riemannZeta₁ c‖ := by
    rw [inv_mul_cancel₀ hc, norm_one]
   _ = ‖(riemannZeta₁ c)⁻¹‖ * ‖riemannZeta₁ c‖ := norm_mul _ _
   _ ≤ 3 * ‖riemannZeta₁ c‖ :=
    mul_le_mul_of_nonneg_right hcenterInv (norm_nonneg _)
 have hKnonneg : 0 ≤ K :=
  mul_nonneg (Nat.cast_nonneg A) (Real.log_nonneg hT1)
 have hexp1 : 1 ≤ Real.exp K := by
  simpa using Real.exp_monotone hKnonneg
 have hthree : (3 : ℝ) ≤ 3 * Real.exp K := by nlinarith
 have hM : 1 ≤ M := by
  calc
   (1 : ℝ) ≤ 3 * ‖riemannZeta₁ c‖ := honeCenter
   _ ≤ (3 * Real.exp K) * ‖riemannZeta₁ c‖ :=
    mul_le_mul_of_nonneg_right hthree (norm_nonneg _)
   _ = M := by ring
 have hf : AnalyticOnNhd ℂ riemannZeta₁
   (closedBall c |(4 : ℝ)|) :=
  fun z _ => differentiable_riemannZeta₁.analyticAt z
 have hbound : ∀ z ∈ sphere c |(4 : ℝ)|,
   ‖riemannZeta₁ z‖ ≤ M := by
  intro z hz
  calc
   ‖riemannZeta₁ z‖ ≤ Real.exp K * ‖riemannZeta₁ c‖ := by
    simpa [K, T, c] using hgrowth t z (by simpa using hz)
   _ ≤ (3 * Real.exp K) * ‖riemannZeta₁ c‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith [Real.exp_pos K]
   _ = M := by ring
 have hjensen := hf.sum_divisor_le
  (r := (3 : ℝ)) (R := (4 : ℝ)) (M := M)
  (by norm_num) (by norm_num) hM hc hbound
 rw [show |(3 : ℝ)| = 3 by norm_num] at hjensen
 norm_num at hjensen
 have hratio : M / ‖riemannZeta₁ c‖ = 3 * Real.exp K := by
  dsimp [M]
  exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hc)
 have hlogRatio :
   Real.log (M / ‖riemannZeta₁ c‖) = Real.log 3 + K := by
  rw [hratio, Real.log_mul (by norm_num : (3 : ℝ) ≠ 0)
   (Real.exp_ne_zero K), Real.log_exp]
 have hlog43 : (1 / 4 : ℝ) < Real.log ((4 : ℝ) / 3) := by
  rw [Real.log_div (by norm_num : (4 : ℝ) ≠ 0)
   (by norm_num : (3 : ℝ) ≠ 0), Real.log_four_eq]
  nlinarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
 have hquot :
   (Real.log 3 + K) / Real.log ((4 : ℝ) / 3) ≤
    4 * (Real.log 3 + K) := by
  have hsum0 : 0 ≤ Real.log 3 + K :=
   add_nonneg (Real.log_nonneg (by norm_num)) hKnonneg
  apply (div_le_iff₀ (lt_trans (by norm_num) hlog43)).2
  nlinarith
 have hlog3 : Real.log 3 ≤ 2 * K := by
  have hlogT : Real.log 2 ≤ Real.log T :=
   Real.log_le_log (by norm_num) hT2
  have hlog2K : Real.log 2 ≤ K := by
   calc
    Real.log 2 ≤ Real.log T := hlogT
    _ ≤ (A : ℝ) * Real.log T := by
     have hlogT0 := Real.log_nonneg hT1
     have hAreal : (1 : ℝ) ≤ A := by exact_mod_cast hA
     nlinarith
    _ = K := rfl
  nlinarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
 calc
  ((∑ᶠ rho : ℂ,
    MeromorphicOn.divisor riemannZeta₁
     (closedBall ((2 : ℂ) + t * I) 3) rho : ℤ) : ℝ) ≤
    Real.log (M / ‖riemannZeta₁ c‖) /
     Real.log ((4 : ℝ) / 3) := by
      simpa [c] using hjensen
  _ = (Real.log 3 + K) / Real.log ((4 : ℝ) / 3) := by
   rw [hlogRatio]
  _ ≤ 4 * (Real.log 3 + K) := hquot
  _ ≤ 12 * K := by nlinarith
  _ = 12 * (A : ℝ) * Real.log (|t| + 2) := by
   simp [K, T]
   ring
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
noncomputable section
private lemma zdT0
  {α : Type*} (f : α → ℤ) (hf : (Function.support f).Finite)
  (hone : ∀ x ∈ Function.support f, 1 ≤ f x) :
  ((Function.support f).ncard : ℝ) ≤
   ((∑ᶠ x : α, f x : ℤ) : ℝ) := by
 have hInt : ((Function.support f).ncard : ℤ) ≤ ∑ᶠ x : α, f x := by
  rw [Set.ncard_eq_toFinset_card _ hf]
  rw [finsum_eq_sum_of_support_subset f (s := hf.toFinset)]
  ·simpa using
    (Finset.card_nsmul_le_sum hf.toFinset f (1 : ℤ)
     (fun x hx => hone x (by simpa using hx)))
  ·intro x hx
   simpa using hx
 exact_mod_cast hInt
lemma zbA0
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : 𝕜 → E} {K : Set 𝕜}
  (hf : AnalyticOnNhd 𝕜 f K) (hK : IsCompact K) :
  ((MeromorphicOn.divisor f K).support.ncard : ℝ) ≤
   ((∑ᶠ z : 𝕜, MeromorphicOn.divisor f K z : ℤ) : ℝ) := by
 let D : 𝕜 → ℤ := MeromorphicOn.divisor f K
 have hfinite : (Function.support D).Finite := by
  simpa [D] using
   hf.meromorphicOn.divisor_support_finite_of_subset hK Set.Subset.rfl
 have hone : ∀ z ∈ Function.support D, 1 ≤ D z := by
  intro z hz
  have hne : D z ≠ 0 := Function.mem_support.mp hz
  have hnonneg : 0 ≤ D z := by
   exact (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf) z
  omega
 simpa [D] using zdT0 D hfinite hone
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Metric Set
noncomputable section
lemma zdU0 :
  ∃ A : ℕ, 37 ≤ A ∧
   ∀ (q : ℕ) [NeZero q], 1 < q →
    ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
     ∀ t : ℝ,
      ((MeromorphicOn.divisor
        (DirichletCharacter.LFunction chi)
        (closedBall ((2 : ℂ) + t * I) 6)).support.ncard : ℝ) ≤
       2 * (A : ℝ) *
        Real.log ((q : ℝ) * (|t| + 2)) := by
 obtain ⟨A, hA, hmass⟩ :=
  zbo0
 refine ⟨A, hA, ?_⟩
 intro q _ hq chi hchi t
 let U : Set ℂ := closedBall ((2 : ℂ) + t * I) 6
 have hchiOne : chi ≠ 1 := zz0 hq chi hchi
 have hanalytic : AnalyticOnNhd ℂ
   (DirichletCharacter.LFunction chi) U :=
  fun z _ =>
   (DirichletCharacter.differentiable_LFunction hchiOne).analyticAt z
 calc
  ((MeromorphicOn.divisor
    (DirichletCharacter.LFunction chi)
    (closedBall ((2 : ℂ) + t * I) 6)).support.ncard : ℝ) ≤
   ((∑ᶠ rho : ℂ,
    MeromorphicOn.divisor (DirichletCharacter.LFunction chi) U rho : ℤ) : ℝ) := by
   simpa [U] using zbA0 hanalytic
    (isCompact_closedBall ((2 : ℂ) + t * I) 6)
  _ ≤ 2 * (A : ℝ) * Real.log ((q : ℝ) * (|t| + 2)) := by
   simpa [U] using hmass q hq chi hchi t
lemma exists_nat_ncard_support_divisor_riemannZeta₁_radiusThree_le :
  ∃ A : ℕ, 1 ≤ A ∧
   ∀ t : ℝ,
    ((MeromorphicOn.divisor riemannZeta₁
      (closedBall ((2 : ℂ) + t * I) 3)).support.ncard : ℝ) ≤
     12 * (A : ℝ) * Real.log (|t| + 2) := by
 obtain ⟨A, hA, hmass⟩ :=
  exists_nat_finsum_divisor_riemannZeta₁_radiusThree_le
 refine ⟨A, hA, ?_⟩
 intro t
 let U : Set ℂ := closedBall ((2 : ℂ) + t * I) 3
 have hanalytic : AnalyticOnNhd ℂ riemannZeta₁ U :=
  fun z _ => differentiable_riemannZeta₁.analyticAt z
 calc
  ((MeromorphicOn.divisor riemannZeta₁
    (closedBall ((2 : ℂ) + t * I) 3)).support.ncard : ℝ) ≤
   ((∑ᶠ rho : ℂ,
    MeromorphicOn.divisor riemannZeta₁ U rho : ℤ) : ℝ) := by
   simpa [U] using zbA0 hanalytic
    (isCompact_closedBall ((2 : ℂ) + t * I) 3)
  _ ≤ 12 * (A : ℝ) * Real.log (|t| + 2) := by
   simpa [U] using hmass t
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Metric
noncomputable section
private lemma zbY0
  {d : ℕ} (psi : DirichletCharacter ℂ d)
  (p : ℕ) (hp : p.Prime) (t : ℝ) :
  (3 / 4 : ℝ) ≤
   ‖(1 : ℂ) - psi p * (p : ℂ) ^
    (-((2 : ℂ) + t * I))‖ := by
 let w : ℂ := psi p * (p : ℂ) ^ (-((2 : ℂ) + t * I))
 change (3 / 4 : ℝ) ≤ ‖(1 : ℂ) - w‖
 have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
 have hpow : (p : ℝ) ^ (-2 : ℝ) ≤ (1 / 4 : ℝ) := by
  calc
   (p : ℝ) ^ (-2 : ℝ) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
   _ = (1 / 4 : ℝ) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_two]
    norm_num
 have hterm : ‖w‖ ≤ (1 / 4 : ℝ) := by
  dsimp only [w]
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
  calc
   ‖psi p‖ * (p : ℝ) ^ (-((2 : ℂ) + t * I).re) ≤
     1 * (p : ℝ) ^ (-((2 : ℂ) + t * I).re) :=
    mul_le_mul_of_nonneg_right (psi.norm_le_one p)
     (Real.rpow_nonneg (Nat.cast_nonneg p) _)
   _ = (p : ℝ) ^ (-2 : ℝ) := by simp
   _ ≤ (1 / 4 : ℝ) := hpow
 have hreverse : (1 : ℝ) - ‖w‖ ≤ ‖(1 : ℂ) - w‖ := by
  simpa using norm_sub_norm_le (1 : ℂ) w
 linarith
private lemma zdV0
  {d : ℕ} (psi : DirichletCharacter ℂ d)
  (p : ℕ) (hp : p.Prime) (t : ℝ) {z : ℂ}
  (hz : z ∈ sphere ((2 : ℂ) + t * I) 4) :
  ‖(1 : ℂ) - psi p * (p : ℂ) ^ (-z)‖ ≤
   (p : ℝ) ^ 3 *
    ‖(1 : ℂ) - psi p * (p : ℂ) ^
     (-((2 : ℂ) + t * I))‖ := by
 let c : ℂ := (2 : ℂ) + t * I
 have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
 have hp1 : (1 : ℝ) ≤ p := one_le_two.trans hp2
 have hreAbs : |z.re - 2| ≤ 4 := by
  calc
   |z.re - 2| = |(z - c).re| := by simp [c]
   _ ≤ ‖z - c‖ := Complex.abs_re_le_norm _
   _ = dist z c := by rw [Complex.dist_eq]
   _ = 4 := mem_sphere.mp hz
 have hzre : -2 ≤ z.re := by
  have hneg := neg_abs_le (z.re - 2)
  linarith
 have hpow : (p : ℝ) ^ (-z.re) ≤ (p : ℝ) ^ (2 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
 have hterm : ‖psi p * (p : ℂ) ^ (-z)‖ ≤ (p : ℝ) ^ 2 := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
  calc
   ‖psi p‖ * (p : ℝ) ^ (-z.re) ≤
     1 * (p : ℝ) ^ (-z.re) :=
    mul_le_mul_of_nonneg_right (psi.norm_le_one p)
     (Real.rpow_nonneg (Nat.cast_nonneg p) _)
   _ ≤ (p : ℝ) ^ (2 : ℝ) := by simpa using hpow
   _ = (p : ℝ) ^ 2 := Real.rpow_two _
 have hpSq4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
 have hpoly : (1 : ℝ) + (p : ℝ) ^ 2 ≤
   (3 / 4 : ℝ) * (p : ℝ) ^ 3 := by
  calc
   (1 : ℝ) + (p : ℝ) ^ 2 ≤ (5 / 4 : ℝ) * (p : ℝ) ^ 2 := by
    nlinarith
   _ ≤ ((3 / 4 : ℝ) * (p : ℝ)) * (p : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
   _ = (3 / 4 : ℝ) * (p : ℝ) ^ 3 := by ring
 have hcenter := zbY0
  psi p hp t
 calc
  ‖(1 : ℂ) - psi p * (p : ℂ) ^ (-z)‖ ≤
    ‖(1 : ℂ)‖ + ‖psi p * (p : ℂ) ^ (-z)‖ := norm_sub_le _ _
  _ ≤ (1 : ℝ) + (p : ℝ) ^ 2 := by
   norm_num
   simpa [norm_mul] using hterm
  _ ≤ (3 / 4 : ℝ) * (p : ℝ) ^ 3 := hpoly
  _ ≤ (p : ℝ) ^ 3 *
    ‖(1 : ℂ) - psi p * (p : ℂ) ^
     (-((2 : ℂ) + t * I))‖ := by
   simpa [mul_comm] using
    mul_le_mul_of_nonneg_left hcenter (pow_nonneg (Nat.cast_nonneg p) 3)
lemma zdW0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (t : ℝ) :
  ((∑ᶠ rho : ℂ,
    MeromorphicOn.divisor (zc0 chi)
     (closedBall ((2 : ℂ) + t * I) 3) rho : ℤ) : ℝ) ≤
   12 * Real.log (q : ℝ) := by
 let c : ℂ := (2 : ℂ) + t * I
 let Q : ℝ := ∏ p ∈ q.primeFactors, (p : ℝ) ^ 3
 let M : ℝ := Q * ‖zc0 chi c‖
 have hc : zc0 chi c ≠ 0 := by
  apply zbm0 chi
  simp [c]
 have hM_eq : M = ∏ p ∈ q.primeFactors,
   (p : ℝ) ^ 3 *
    ‖(1 : ℂ) - chi.primitiveCharacter p *
     (p : ℂ) ^ (-c)‖ := by
  simp only [M, Q, zc0, norm_prod]
  rw [Finset.prod_mul_distrib]
 have hM : 1 ≤ M := by
  rw [hM_eq]
  apply Finset.one_le_prod
  intro p hp
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpPrime.two_le
  have hp3 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
   have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hp2 3
   norm_num at h ⊢
   exact h
  have hcenter : (3 / 4 : ℝ) ≤
    ‖(1 : ℂ) - chi.primitiveCharacter p *
     (p : ℂ) ^ (-c)‖ := by
   simpa [c] using zbY0
    chi.primitiveCharacter p hpPrime t
  have hmul := mul_le_mul hp3 hcenter
   (by norm_num : (0 : ℝ) ≤ 3 / 4) (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 3)
  nlinarith
 have hf : AnalyticOnNhd ℂ (zc0 chi)
   (closedBall c |(4 : ℝ)|) :=
  fun z _ => (zQ0 chi).analyticAt z
 have hbound : ∀ z ∈ sphere c |(4 : ℝ)|,
   ‖zc0 chi z‖ ≤ M := by
  intro z hz
  rw [hM_eq]
  simp only [zc0, norm_prod]
  apply Finset.prod_le_prod
  ·intro p hp
   exact norm_nonneg _
  ·intro p hp
   exact zdV0
    chi.primitiveCharacter p (Nat.prime_of_mem_primeFactors hp) t
     (by simpa [c] using hz)
 have hjensen := hf.sum_divisor_le
  (r := (3 : ℝ)) (R := (4 : ℝ)) (M := M)
  (by norm_num) (by norm_num) hM hc hbound
 rw [show |(3 : ℝ)| = 3 by norm_num] at hjensen
 norm_num at hjensen
 have hratio : M / ‖zc0 chi c‖ = Q := by
  dsimp [M]
  exact mul_div_cancel_right₀ Q (norm_ne_zero_iff.mpr hc)
 let S : ℝ := ∑ p ∈ q.primeFactors, Real.log p
 have hSnonneg : 0 ≤ S := by
  dsimp [S]
  exact Finset.sum_nonneg fun p hp =>
   Real.log_nonneg (by exact_mod_cast
    (Nat.prime_of_mem_primeFactors hp).one_le)
 have hlogQ : Real.log Q = 3 * S := by
  dsimp [Q, S]
  rw [Finset.prod_pow, Real.log_pow, Real.log_prod]
  ·ring
  ·intro p hp
   exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
 have hSle : S ≤ Real.log (q : ℝ) := by
  let P : ℕ := ∏ p ∈ q.primeFactors, p
  have hPpos : 0 < P := by
   dsimp [P]
   exact Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).pos
  have hPle : P ≤ q :=
   Nat.le_of_dvd (NeZero.pos q)
    (by simpa [P] using Nat.prod_primeFactors_dvd q)
  have hcast : (P : ℝ) =
    ∏ p ∈ q.primeFactors, (p : ℝ) := by
   simp [P]
  have hlogProd :
    Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) = S := by
   dsimp [S]
   rw [Real.log_prod]
   intro p hp
   exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [← hlogProd, ← hcast]
  exact Real.log_le_log (by exact_mod_cast hPpos)
   (by exact_mod_cast hPle)
 have hlogQnonneg : 0 ≤ Real.log Q := by
  rw [hlogQ]
  positivity
 have hlog43 : (1 / 4 : ℝ) < Real.log ((4 : ℝ) / 3) := by
  rw [Real.log_div (by norm_num : (4 : ℝ) ≠ 0)
   (by norm_num : (3 : ℝ) ≠ 0), Real.log_four_eq]
  nlinarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
 have hquot :
   Real.log Q / Real.log ((4 : ℝ) / 3) ≤ 4 * Real.log Q := by
  apply (div_le_iff₀ (lt_trans (by norm_num) hlog43)).2
  nlinarith
 calc
  ((∑ᶠ rho : ℂ,
    MeromorphicOn.divisor (zc0 chi)
     (closedBall ((2 : ℂ) + t * I) 3) rho : ℤ) : ℝ) ≤
    Real.log (M / ‖zc0 chi c‖) /
     Real.log ((4 : ℝ) / 3) := by
   simpa [c] using hjensen
  _ = Real.log Q / Real.log ((4 : ℝ) / 3) := by rw [hratio]
  _ ≤ 4 * Real.log Q := hquot
  _ = 12 * S := by rw [hlogQ]; ring
  _ ≤ 12 * Real.log (q : ℝ) := by linarith
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Metric
noncomputable section
lemma zdX0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (t : ℝ) :
  ((MeromorphicOn.divisor (zc0 chi)
    (closedBall ((2 : ℂ) + t * I) 3)).support.ncard : ℝ) ≤
   12 * Real.log (q : ℝ) := by
 let K : Set ℂ := closedBall ((2 : ℂ) + t * I) 3
 have hanalytic : AnalyticOnNhd ℂ (zc0 chi) K :=
  fun z _ => (zQ0 chi).analyticAt z
 calc
  ((MeromorphicOn.divisor (zc0 chi)
    (closedBall ((2 : ℂ) + t * I) 3)).support.ncard : ℝ) ≤
    ((∑ᶠ z : ℂ,
     MeromorphicOn.divisor (zc0 chi) K z : ℤ) : ℝ) := by
   simpa [K] using zbA0 hanalytic
    (isCompact_closedBall ((2 : ℂ) + t * I) 3)
  _ ≤ 12 * Real.log (q : ℝ) := by
   simpa [K] using
    zdW0 chi t
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Metric
noncomputable section
noncomputable def zM0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (t : ℝ) : Set ℝ :=
 {gamma |
  zc0 chi ((gamma : ℂ) * I) = 0 ∧
   |gamma - t| ≤ 1}
private lemma zdY0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) {U : Set ℂ} {s : ℂ} (hsU : s ∈ U) :
  s ∈ (MeromorphicOn.divisor (zc0 chi) U).support ↔
   zc0 chi s = 0 := by
 have hA : AnalyticOnNhd ℂ (zc0 chi) U :=
  fun z _ => (zQ0 chi).analyticAt z
 have htop : analyticOrderAt (zc0 chi) s ≠ ⊤ := by
  rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s
   (fun z => (zQ0 chi).analyticAt z)]
  intro hzeroFunction
  have hzeroTwo : zc0 chi (2 : ℂ) = 0 := by
   rw [hzeroFunction]
   rfl
  exact (zbm0 chi (by norm_num)) hzeroTwo
 rw [Function.mem_support,
  MeromorphicOn.AnalyticOnNhd.divisor_apply hA hsU]
 lift analyticOrderAt (zc0 chi) s to ℕ using htop
  with n hn
 simp only [ENat.map_natCast, WithTop.untop₀_coe]
 constructor
 ·intro hnInt
  have hnNat : n ≠ 0 := by exact_mod_cast hnInt
  have horder : analyticOrderAt (zc0 chi) s ≠ 0 := by
   rw [← hn]
   exact_mod_cast hnNat
  exact ((zQ0 chi).analyticAt s
   |>.analyticOrderAt_ne_zero).mp horder
 ·intro hzero
  have horder : analyticOrderAt (zc0 chi) s ≠ 0 :=
   ((zQ0 chi).analyticAt s
    |>.analyticOrderAt_ne_zero).mpr hzero
  rw [← hn] at horder
  exact_mod_cast horder
private lemma zbZ0 :
  Function.Injective (fun gamma : ℝ => (gamma : ℂ) * I) := by
 intro gamma delta h
 have him := congrArg Complex.im h
 simpa using him
private lemma zca0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (t : ℝ) :
  Set.MapsTo (fun gamma : ℝ => (gamma : ℂ) * I)
   (zM0 chi t)
   (MeromorphicOn.divisor (zc0 chi)
    (closedBall ((2 : ℂ) + t * I) 3)).support := by
 intro gamma hgamma
 rcases hgamma with ⟨hzero, hheight⟩
 have hmem : (gamma : ℂ) * I ∈ closedBall ((2 : ℂ) + t * I) 3 :=
  zdd0 chi t hzero
   (by simpa using hheight)
 exact (zdY0 chi hmem).2 hzero
private lemma zcb0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (t : ℝ) :
  (MeromorphicOn.divisor (zc0 chi)
   (closedBall ((2 : ℂ) + t * I) 3)).support.Finite := by
 have hA : AnalyticOnNhd ℂ (zc0 chi)
   (closedBall ((2 : ℂ) + t * I) 3) :=
  fun z _ => (zQ0 chi).analyticAt z
 exact hA.meromorphicOn.divisor_support_finite_of_subset
  (isCompact_closedBall ((2 : ℂ) + t * I) 3) Set.Subset.rfl
lemma zdZ0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (t : ℝ) :
  (zM0 chi t).Finite :=
 Set.Finite.of_injOn
  (zca0 chi t)
  zbZ0.injOn
  (zcb0 chi t)
lemma zea0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (t : ℝ) :
  ((zM0 chi t).ncard : ℝ) ≤
   12 * Real.log (q : ℝ) := by
 have hnat :
   (zM0 chi t).ncard ≤
    (MeromorphicOn.divisor (zc0 chi)
     (closedBall ((2 : ℂ) + t * I) 3)).support.ncard :=
  Set.ncard_le_ncard_of_injOn
   (fun gamma : ℝ => (gamma : ℂ) * I)
   (zca0 chi t)
   zbZ0.injOn
   (zcb0 chi t)
 have hreal :
   ((zM0 chi t).ncard : ℝ) ≤
    ((MeromorphicOn.divisor (zc0 chi)
     (closedBall ((2 : ℂ) + t * I) 3)).support.ncard : ℝ) := by
  exact_mod_cast hnat
 exact hreal.trans
  (zdX0 chi t)
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Metric Set
noncomputable section
private local instance conductorNeZero_m26
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) :
  NeZero chi.conductor :=
 ⟨chi.conductor_ne_zero⟩
private local instance zhx0 (q : ℕ) :
  DecidableEq (DirichletCharacter ℂ q) :=
 Classical.decEq _
noncomputable def zV0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (t : ℝ) : Set ℝ :=
 if chi = 1 then
  Complex.im ''
   (MeromorphicOn.divisor riemannZeta₁
    (closedBall ((2 : ℂ) + t * I) 3)).support
 else
  Complex.im ''
   (MeromorphicOn.divisor
    (DirichletCharacter.LFunction chi.primitiveCharacter)
    (closedBall ((2 : ℂ) + t * I) 6)).support
noncomputable def zR0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (t : ℝ) : Set ℝ :=
 zV0 chi t ∪
  zM0 chi t
noncomputable def zB0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (T : ℝ) : Set ℝ :=
 let m := T + 1 / 2
 zR0 chi m ∪
  (fun gamma : ℝ => -gamma) '' zR0 chi (-m)
private lemma primitiveCharacter_ne_one_of_ne_one_m26
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  (hchi : chi ≠ 1) :
  chi.primitiveCharacter ≠ 1 := by
 intro hpsi
 apply hchi
 rw [← chi.changeLevel_primitiveCharacter]
 exact (DirichletCharacter.changeLevel_eq_one_iff
  chi.conductor_dvd_level).2 hpsi
private lemma zeb0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (t : ℝ) :
  (zV0 chi t).Finite := by
 rw [zV0]
 split_ifs with hchi
 ·apply Set.Finite.image
  have hA : AnalyticOnNhd ℂ riemannZeta₁
    (closedBall ((2 : ℂ) + t * I) 3) :=
   fun z _ => differentiable_riemannZeta₁.analyticAt z
  exact hA.meromorphicOn.divisor_support_finite_of_subset
   (isCompact_closedBall ((2 : ℂ) + t * I) 3) Set.Subset.rfl
 ·exact Set.Finite.image Complex.im
   (zY0
    (primitiveCharacter_ne_one_of_ne_one_m26 chi hchi)
    ((2 : ℂ) + t * I) 6)
private lemma zcc0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (t : ℝ) :
  (zR0 chi t).Finite :=
 (zeb0 chi t).union
  (zdZ0 chi t)
lemma zec0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (T : ℝ) :
  (zB0 chi T).Finite := by
 rw [zB0]
 exact (zcc0 chi (T + 1 / 2)).union
  ((zcc0 chi (-(T + 1 / 2))).image
   (fun gamma : ℝ => -gamma))
private lemma zcd0 (s t : Set ℝ) :
  ((s ∪ t).ncard : ℝ) ≤ (s.ncard : ℝ) + (t.ncard : ℝ) := by
 exact_mod_cast Set.ncard_union_le s t
private lemma zce0
  {q : ℕ} [NeZero q]
  (r : ℝ) (hr : 0 < r) (hrq : r ≤ (q : ℝ))
  (T : ℝ) (hT : 2 ≤ T) :
  Real.log (r * (|T + 1 / 2| + 2)) ≤
   2 * Real.log ((q : ℝ) * (T + 2)) := by
 have hq : (1 : ℝ) ≤ q := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
 have hq0 : (0 : ℝ) ≤ q :=
  (show (0 : ℝ) ≤ 1 by norm_num).trans hq
 have hm : 0 ≤ T + 1 / 2 := by linarith
 have harg : 0 < r * (|T + 1 / 2| + 2) := by positivity
 have hle : r * (|T + 1 / 2| + 2) ≤
   ((q : ℝ) * (T + 2)) ^ 2 := by
  rw [abs_of_nonneg hm]
  have hmid : T + 1 / 2 + 2 ≤ (T + 2) ^ 2 := by
   nlinarith [sq_nonneg T]
  have hqq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
   nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq)]
  calc
   r * (T + 1 / 2 + 2) ≤ (q : ℝ) * (T + 1 / 2 + 2) :=
    mul_le_mul_of_nonneg_right hrq (by linarith)
   _ ≤ (q : ℝ) * (T + 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hmid hq0
   _ ≤ (q : ℝ) ^ 2 * (T + 2) ^ 2 :=
    mul_le_mul_of_nonneg_right hqq (sq_nonneg (T + 2))
   _ = ((q : ℝ) * (T + 2)) ^ 2 := by ring
 calc
  Real.log (r * (|T + 1 / 2| + 2)) ≤
    Real.log (((q : ℝ) * (T + 2)) ^ 2) :=
   Real.log_le_log harg hle
  _ = 2 * Real.log ((q : ℝ) * (T + 2)) := by
   rw [Real.log_pow]
   norm_num
private lemma zed0
  {q : ℕ} [NeZero q]
  (T : ℝ) (hT : 2 ≤ T) :
  Real.log (q : ℝ) ≤ Real.log ((q : ℝ) * (T + 2)) := by
 have hq : (0 : ℝ) < q := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
 apply Real.log_le_log hq
 nlinarith [mul_nonneg hq.le (show 0 ≤ T + 1 by linarith)]
private lemma zcf0
  {AL AZ A : ℕ}
  (hAL : 37 ≤ AL)
  (hprimitive :
   ∀ (d : ℕ) [NeZero d], 1 < d →
    ∀ (psi : DirichletCharacter ℂ d), psi.IsPrimitive →
     ∀ t : ℝ,
      ((MeromorphicOn.divisor
        (DirichletCharacter.LFunction psi)
        (closedBall ((2 : ℂ) + t * I) 6)).support.ncard : ℝ) ≤
       2 * (AL : ℝ) *
        Real.log ((d : ℝ) * (|t| + 2)))
  (hzeta :
   ∀ t : ℝ,
    ((MeromorphicOn.divisor riemannZeta₁
      (closedBall ((2 : ℂ) + t * I) 3)).support.ncard : ℝ) ≤
     12 * (AZ : ℝ) * Real.log (|t| + 2))
  (hALA : AL ≤ A) (hAZA : AZ ≤ A)
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (T t : ℝ)
  (hT : 2 ≤ T) (ht : |t| = T + 1 / 2) :
  ((zR0 chi t).ncard : ℝ) ≤
   36 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by
 let L := Real.log ((q : ℝ) * (T + 2))
 have hq : (1 : ℝ) ≤ q := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
 have hLpos : 0 < L := by
  apply Real.log_pos
  nlinarith [mul_le_mul_of_nonneg_left
   (show (4 : ℝ) ≤ T + 2 by linarith) (show (0 : ℝ) ≤ q by positivity)]
 have hAone : 1 ≤ A := hAL.trans hALA |>.trans' (by omega)
 have hproduct :
   ((zM0 chi t).ncard : ℝ) ≤
    12 * (A : ℝ) * L := by
  calc
   ((zM0 chi t).ncard : ℝ) ≤
     12 * Real.log (q : ℝ) :=
    zea0 chi t
   _ ≤ 12 * L := by
    exact mul_le_mul_of_nonneg_left
     (zed0 T hT) (by norm_num)
   _ ≤ 12 * (A : ℝ) * L := by
    have hAreal : (1 : ℝ) ≤ A := by exact_mod_cast hAone
    nlinarith [mul_le_mul_of_nonneg_right hAreal hLpos.le]
 have hbase :
   ((zV0 chi t).ncard : ℝ) ≤
    24 * (A : ℝ) * L := by
  rw [zV0]
  split_ifs with hchi
  ·let S := (MeromorphicOn.divisor riemannZeta₁
     (closedBall ((2 : ℂ) + t * I) 3)).support
   have hSfinite : S.Finite := by
    have hAnalytic : AnalyticOnNhd ℂ riemannZeta₁
      (closedBall ((2 : ℂ) + t * I) 3) :=
     fun z _ => differentiable_riemannZeta₁.analyticAt z
    exact hAnalytic.meromorphicOn.divisor_support_finite_of_subset
     (isCompact_closedBall ((2 : ℂ) + t * I) 3) Set.Subset.rfl
   have himage : ((Complex.im '' S).ncard : ℝ) ≤ (S.ncard : ℝ) := by
    exact_mod_cast Set.ncard_image_le hSfinite
   have hlog : Real.log (|t| + 2) ≤ 2 * L := by
    rw [ht]
    have hscale :=
     zce0 (q := q) 1 (by norm_num) hq T hT
    rw [abs_of_nonneg (show 0 ≤ T + 1 / 2 by linarith)] at hscale
    simpa [L] using hscale
   have hAZreal : (AZ : ℝ) ≤ A := by exact_mod_cast hAZA
   calc
    ((Complex.im '' S).ncard : ℝ) ≤ (S.ncard : ℝ) := himage
    _ ≤ 12 * (AZ : ℝ) * Real.log (|t| + 2) := by
     simpa [S] using hzeta t
    _ ≤ 24 * (A : ℝ) * L := by
     have hlogNonneg : 0 ≤ Real.log (|t| + 2) := by
      apply Real.log_nonneg
      linarith [abs_nonneg t]
     nlinarith [mul_le_mul hAZreal hlog hlogNonneg
      (by positivity : (0 : ℝ) ≤ A)]
  ·let d := chi.conductor
   let : NeZero d := ⟨chi.conductor_ne_zero⟩
   have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
   have hdne : d ≠ 1 := by
    intro hd
    exact hchi (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hd)
   have hd : 1 < d := by omega
   let S := (MeromorphicOn.divisor
     (DirichletCharacter.LFunction chi.primitiveCharacter)
     (closedBall ((2 : ℂ) + t * I) 6)).support
   have hpsi : chi.primitiveCharacter ≠ 1 :=
    primitiveCharacter_ne_one_of_ne_one_m26 chi hchi
   have hSfinite : S.Finite := by
    simpa [S] using zY0 hpsi
     ((2 : ℂ) + t * I) 6
   have himage : ((Complex.im '' S).ncard : ℝ) ≤ (S.ncard : ℝ) := by
    exact_mod_cast Set.ncard_image_le hSfinite
   have hdqNat : d ≤ q :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q))
     chi.conductor_dvd_level
   have hdq : (d : ℝ) ≤ q := by exact_mod_cast hdqNat
   have hlog : Real.log ((d : ℝ) * (|t| + 2)) ≤ 2 * L := by
    rw [ht]
    have hscale := zce0 (q := q)
     (d : ℝ) (by exact_mod_cast hdpos) hdq T hT
    rw [abs_of_nonneg (show 0 ≤ T + 1 / 2 by linarith)] at hscale
    simpa [L] using hscale
   have hALreal : (AL : ℝ) ≤ A := by exact_mod_cast hALA
   calc
    ((Complex.im '' S).ncard : ℝ) ≤ (S.ncard : ℝ) := himage
    _ ≤ 2 * (AL : ℝ) * Real.log ((d : ℝ) * (|t| + 2)) := by
     simpa [S, d] using hprimitive d hd chi.primitiveCharacter
      chi.primitiveCharacter_isPrimitive t
    _ ≤ 24 * (A : ℝ) * L := by
     have hlogNonneg :
       0 ≤ Real.log ((d : ℝ) * (|t| + 2)) := by
      apply Real.log_nonneg
      have hdOne : (1 : ℝ) ≤ d := by exact_mod_cast hd.le
      nlinarith [mul_le_mul_of_nonneg_left
       (show (1 : ℝ) ≤ |t| + 2 by linarith [abs_nonneg t])
       (by positivity : (0 : ℝ) ≤ d)]
     nlinarith [mul_le_mul hALreal hlog hlogNonneg
      (by positivity : (0 : ℝ) ≤ A)]
 have hunion := zcd0
  (zV0 chi t)
  (zM0 chi t)
 rw [← zR0] at hunion
 nlinarith
lemma zee0 :
  ∃ A : ℕ, 37 ≤ A ∧
   ∀ (q : ℕ) [NeZero q]
    (chi : DirichletCharacter ℂ q) (T : ℝ),
     2 ≤ T →
      ((zB0 chi T).ncard : ℝ) ≤
       72 * (A : ℝ) *
        Real.log ((q : ℝ) * (T + 2)) := by
 obtain ⟨AL, hAL, hprimitive⟩ :=
  zdU0
 obtain ⟨AZ, _, hzeta⟩ :=
  exists_nat_ncard_support_divisor_riemannZeta₁_radiusThree_le
 let A := max AL AZ
 refine ⟨A, hAL.trans (Nat.le_max_left AL AZ), ?_⟩
 intro q _ chi T hT
 let m := T + 1 / 2
 let P := zR0 chi m
 let N := zR0 chi (-m)
 have hP : (P.ncard : ℝ) ≤
   36 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by
  apply zcf0 hAL hprimitive hzeta
   (Nat.le_max_left AL AZ) (Nat.le_max_right AL AZ) chi T m hT
  change |T + 1 / 2| = T + 1 / 2
  rw [abs_of_nonneg (by linarith)]
 have hN : (N.ncard : ℝ) ≤
   36 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by
  apply zcf0 hAL hprimitive hzeta
   (Nat.le_max_left AL AZ) (Nat.le_max_right AL AZ) chi T (-m) hT
  change |-(T + 1 / 2)| = T + 1 / 2
  rw [abs_neg, abs_of_nonneg (by linarith)]
 have hneg :
   ((((fun gamma : ℝ => -gamma) '' N).ncard : ℕ) : ℝ) =
    (N.ncard : ℝ) := by
  rw [Set.ncard_image_of_injective N]
  intro x y hxy
  linarith
 have hunion := zcd0 P ((fun gamma : ℝ => -gamma) '' N)
 rw [hneg] at hunion
 change ((zB0 chi T).ncard : ℝ) ≤ _
 simpa [zB0, m, P, N] using
  hunion.trans (by linarith)
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Set
noncomputable section
private lemma zef0
  (S : Set ℝ) (hS : S.Finite) (T : ℝ) :
  ∃ T' : ℝ, T' ∈ Icc T (T + 1) ∧
   ∀ gamma ∈ S,
    1 / (2 * ((S.ncard : ℝ) + 1)) ≤ |T' - gamma| := by
 classical
 let n := S.ncard
 let delta : ℝ := 1 / ((n : ℝ) + 1)
 let radius : ℝ := delta / 2
 let grid : Fin (n + 1) → ℝ := fun i => T + (i : ℝ) * delta
 have hdelta : 0 < delta := by
  dsimp [delta]
  positivity
 have hradius :
   1 / (2 * ((S.ncard : ℝ) + 1)) = radius := by
  dsimp [radius, delta, n]
  field_simp
 have hgrid_mem (i : Fin (n + 1)) : grid i ∈ Icc T (T + 1) := by
  have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
  have hiReal : (i.val : ℝ) ≤ n := by exact_mod_cast hi
  constructor
  ·dsimp [grid]
   have hmul : 0 ≤ (i.val : ℝ) * delta :=
    mul_nonneg (Nat.cast_nonneg _) hdelta.le
   linarith
  ·have hmul : (i.val : ℝ) * delta ≤ 1 := by
    calc
     (i.val : ℝ) * delta ≤ (n : ℝ) * delta :=
      mul_le_mul_of_nonneg_right hiReal hdelta.le
     _ ≤ ((n : ℝ) + 1) * delta := by
      gcongr
      norm_num
     _ = 1 := by
      dsimp [delta]
      field_simp
   dsimp [grid]
   linarith
 by_contra! h
 have hnear : ∀ i : Fin (n + 1), ∃ gamma : S,
   |grid i - (gamma : ℝ)| < radius := by
  intro i
  obtain ⟨gamma, hgamma, hi⟩ := h (grid i) (hgrid_mem i)
  exact ⟨⟨gamma, hgamma⟩, by simpa [hradius] using hi⟩
 let f : Fin (n + 1) → S := fun i => Classical.choose (hnear i)
 have hf_near (i : Fin (n + 1)) :
   |grid i - (f i : ℝ)| < radius :=
  Classical.choose_spec (hnear i)
 let := hS.fintype
 have hcard : Fintype.card S < Fintype.card (Fin (n + 1)) := by
  simp only [Set.fintypeCard_eq_ncard, Fintype.card_fin]
  dsimp [n]
  omega
 obtain ⟨i, j, hij, hfij⟩ :=
  Fintype.exists_ne_map_eq_of_card_lt f hcard
 have hsep_lt {i j : Fin (n + 1)} (hij : i < j) :
   delta ≤ |grid i - grid j| := by
  have hijNat : i.val + 1 ≤ j.val := Nat.succ_le_iff.mpr hij
  have hijReal : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
   exact_mod_cast hijNat
  have horder : grid i ≤ grid j := by
   dsimp [grid]
   gcongr
   exact_mod_cast hij.le
  rw [abs_of_nonpos (sub_nonpos.mpr horder)]
  dsimp [grid]
  nlinarith [hdelta]
 have hsep : delta ≤ |grid i - grid j| := by
  rcases lt_or_gt_of_ne hij with hij' | hji'
  ·exact hsep_lt hij'
  ·simpa [abs_sub_comm] using hsep_lt hji'
 have hclose : |grid i - grid j| < radius + radius := calc
  |grid i - grid j| =
    |(grid i - (f i : ℝ)) + ((f j : ℝ) - grid j)| := by
     have hfij' : (f i : ℝ) = (f j : ℝ) :=
      congrArg Subtype.val hfij
     rw [hfij']
     congr 1
     ring
  _ ≤ |grid i - (f i : ℝ)| + |(f j : ℝ) - grid j| :=
   abs_add_le _ _
  _ < radius + radius :=
   add_lt_add (hf_near i) (by simpa [abs_sub_comm] using hf_near j)
 have htwo : radius + radius = delta := by
  dsimp [radius]
  ring
 rw [htwo] at hclose
 exact (not_lt_of_ge hsep) hclose
lemma zeg0 :
  ∃ C : ℕ, 2 ≤ C ∧
   ∀ (q : ℕ) [NeZero q]
    (chi : DirichletCharacter ℂ q) (T : ℝ),
     2 ≤ T →
      ∃ T' : ℝ, T' ∈ Icc T (T + 1) ∧
       ∀ gamma ∈ zB0 chi T,
        1 / ((C : ℝ) *
          Real.log ((q : ℝ) * (T + 2))) ≤
         |T' - gamma| := by
 obtain ⟨A, hA, hcount⟩ :=
  zee0
 refine ⟨146 * A, by omega, ?_⟩
 intro q _ chi T hT
 let S := zB0 chi T
 let L := Real.log ((q : ℝ) * (T + 2))
 obtain ⟨T', hT'mem, hclear⟩ :=
  zef0 S
   (zec0 chi T) T
 refine ⟨T', hT'mem, ?_⟩
 intro gamma hgamma
 change gamma ∈ S at hgamma
 change 1 / (((146 * A : ℕ) : ℝ) * L) ≤ |T' - gamma|
 have hq : (1 : ℝ) ≤ q := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
 have hscale : (4 : ℝ) ≤ (q : ℝ) * (T + 2) := by
  nlinarith [mul_le_mul hq (show (4 : ℝ) ≤ T + 2 by linarith)
   (by norm_num : (0 : ℝ) ≤ 4) (by positivity : (0 : ℝ) ≤ q)]
 have hlogFour : (1 : ℝ) < Real.log 4 := by
  rw [Real.log_four_eq]
  nlinarith [Real.log_two_gt_d9]
 have hLone : (1 : ℝ) ≤ L := by
  have hlogScale : Real.log 4 ≤ L := by
   dsimp [L]
   exact Real.log_le_log (by norm_num) hscale
  exact hlogFour.le.trans hlogScale
 have hcount' : (S.ncard : ℝ) ≤ 72 * (A : ℝ) * L := by
  simpa [S, L] using hcount q chi T hT
 have hAreal : (1 : ℝ) ≤ A := by exact_mod_cast (by omega : 1 ≤ A)
 have hAL : (1 : ℝ) ≤ (A : ℝ) * L := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hAreal) (zero_le_one.trans hLone)]
 have hden' :
   2 * ((S.ncard : ℝ) + 1) ≤ 146 * (A : ℝ) * L := by
  nlinarith
 have hden :
   2 * ((S.ncard : ℝ) + 1) ≤ (((146 * A : ℕ) : ℝ) * L) := by
  simpa using hden'
 exact (one_div_le_one_div_of_le (by positivity) hden).trans
  (hclear gamma hgamma)
end
end BoundedGaps.Maynard
end
section
open Filter Function Metric Set
open scoped Topology
namespace BoundedGaps.Maynard
noncomputable section
private noncomputable def zq0
  (f : ℂ -> ℂ) (c : ℂ) (R : ℝ) : Function.locallyFinsuppWithin
   (closedBall c (2 * R)) ℤ :=
 MeromorphicOn.divisor f (closedBall c (2 * R))
private noncomputable def zi0
  (f : ℂ -> ℂ) (c : ℂ) (R : ℝ) : ℂ -> ℂ :=
 ∏ᶠ rho : ℂ, (fun z => z - rho) ^ zq0 f c R rho
private noncomputable def zr0
  (f : ℂ -> ℂ) (c : ℂ) (R : ℝ) : ℂ -> ℂ :=
 (zi0 f c R)⁻¹ * f
private noncomputable def zw0
  (f : ℂ -> ℂ) (c : ℂ) (R : ℝ) : ℂ -> ℂ :=
 toMeromorphicNFOn (zr0 f c R)
  (closedBall c (4 * R))
private lemma zbB0
  (f : ℂ -> ℂ) (c : ℂ) (R : ℝ) :
  (zq0 f c R).support.Finite :=
 (zq0 f c R).finiteSupport (isCompact_closedBall c (2 * R))
private lemma zbC0
  {f : ℂ -> ℂ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
  (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0)
  {z : ℂ} (hz : z ∈ closedBall c R) :
  analyticOrderAt f z ≠ ⊤ := by
 have hc_mem : c ∈ closedBall c R := mem_closedBall_self hR
 apply hf.analyticOrderAt_ne_top_of_isPreconnected
  (convex_closedBall c R).isPreconnected hc_mem hz
 rw [(hf c hc_mem).analyticOrderAt_eq_zero.mpr hc]
 exact WithTop.zero_ne_top
private lemma zbp0
  {f : ℂ -> ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
  (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
  {z : ℂ} (hz : z ∈ closedBall c (2 * R)) :
  zq0 f c R z = (analyticOrderNatAt f z : ℤ) := by
 have hf_inner : AnalyticOnNhd ℂ f (closedBall c (2 * R)) :=
  hf.mono (closedBall_subset_closedBall (by linarith))
 have hfinite := zbC0 (by positivity)
  hf_inner hc hz
 rw [zq0, MeromorphicOn.AnalyticOnNhd.divisor_apply hf_inner hz,
  ← Nat.cast_analyticOrderNatAt hfinite, ENat.map_natCast, WithTop.untop₀_coe]
private lemma zcg0
  {f : ℂ -> ℂ} {c : ℂ} {R : ℝ}
  (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) :
  0 ≤ zq0 f c R := by
 exact MeromorphicOn.AnalyticOnNhd.divisor_nonneg
  (hf.mono (closedBall_subset_closedBall (by linarith)))
private lemma zch0
  (f : ℂ -> ℂ) (c : ℂ) (R : ℝ) :
  Meromorphic (zi0 f c R) := by
 simpa [zi0] using
  (Function.FactorizedRational.meromorphicNFOn_univ
   (zq0 f c R)).meromorphicOn
private lemma zbq0
  {f : ℂ -> ℂ} {c : ℂ} {R : ℝ}
  (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) :
  MeromorphicOn (zr0 f c R) (closedBall c (4 * R)) := by
 exact (zch0 f c R).meromorphicOn.inv.mul
  hf.meromorphicOn
private lemma zci0
  {f : ℂ -> ℂ} {c z : ℂ} {R : ℝ}
  (hfz : AnalyticAt ℂ f z) :
  meromorphicOrderAt (zr0 f c R) z =
   -(zq0 f c R z : WithTop ℤ) +
    (analyticOrderAt f z).map (↑) := by
 rw [zr0,
  meromorphicOrderAt_mul
   ((zch0 f c R z).inv) hfz.meromorphicAt,
  meromorphicOrderAt_inv,
  zi0,
  Function.FactorizedRational.meromorphicOrderAt_eq
   (zq0 f c R) (zbB0 f c R),
  hfz.meromorphicOrderAt_eq]
private lemma zcj0
  {f : ℂ -> ℂ} {c z : ℂ} {R : ℝ} (hR : 0 < R)
  (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
  (hz : z ∈ closedBall c (2 * R)) :
  meromorphicOrderAt (zr0 f c R) z = 0 := by
 have hz_outer : z ∈ closedBall c (4 * R) :=
  closedBall_subset_closedBall (by linarith) hz
 have hfinite := zbC0 (by positivity) hf hc hz_outer
 rw [zci0 (hf z hz_outer),
  zbp0 hR hf hc hz,
  ← Nat.cast_analyticOrderNatAt hfinite, ENat.map_natCast]
 simp
private lemma zeh0
  {f : ℂ -> ℂ} {c z : ℂ} {R : ℝ} (hR : 0 < R)
  (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
  (hz : z ∈ closedBall c (4 * R)) :
  0 ≤ meromorphicOrderAt (zr0 f c R) z := by
 by_cases hz_inner : z ∈ closedBall c (2 * R)
 ·rw [zcj0 hR hf hc hz_inner]
 ·have hfinite := zbC0 (by positivity) hf hc hz
  rw [zci0 (hf z hz),
   zq0, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz_inner,
   ← Nat.cast_analyticOrderNatAt hfinite, ENat.map_natCast]
  simp only [WithTop.coe_zero, neg_zero, zero_add]
  exact_mod_cast Nat.zero_le (analyticOrderNatAt f z)
private lemma zck0
  {f : ℂ -> ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
  (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0) :
  AnalyticOnNhd ℂ (zw0 f c R) (closedBall c (4 * R)) := by
 intro z hz
 have hraw := zbq0 hf
 have hnf := meromorphicNFOn_toMeromorphicNFOn
  (zr0 f c R) (closedBall c (4 * R)) hz
 unfold zw0
 rw [← hnf.meromorphicOrderAt_nonneg_iff_analyticAt,
  meromorphicOrderAt_toMeromorphicNFOn hraw hz]
 exact zeh0 hR hf hc hz
private lemma zei0
  {f : ℂ -> ℂ} {c z : ℂ} {R : ℝ} (hR : 0 < R)
  (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
  (hz : z ∈ closedBall c (2 * R)) :
  zw0 f c R z ≠ 0 := by
 have hz_outer : z ∈ closedBall c (4 * R) :=
  closedBall_subset_closedBall (by linarith) hz
 have hraw := zbq0 hf
 have hnf := meromorphicNFOn_toMeromorphicNFOn
  (zr0 f c R) (closedBall c (4 * R)) hz_outer
 unfold zw0
 rw [← hnf.meromorphicOrderAt_eq_zero_iff,
  meromorphicOrderAt_toMeromorphicNFOn hraw hz_outer]
 exact zcj0 hR hf hc hz
private lemma zbD0
  {f : ℂ -> ℂ} {c z : ℂ} {R : ℝ}
  (hz : zq0 f c R z = 0) :
  zi0 f c R z ≠ 0 := by
 simpa [zi0] using
  (Function.FactorizedRational.ne_zero (d := zq0 f c R) hz)
private lemma zcl0
  {f : ℂ -> ℂ} {c z : ℂ} {R : ℝ} (hR : 0 < R)
  (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R)))
  (hz : z ∈ closedBall c (4 * R))
  (hPz : zi0 f c R z ≠ 0) :
  zw0 f c R z = zr0 f c R z := by
 have hraw := zbq0 hf
 have hP_analytic : AnalyticAt ℂ (zi0 f c R) z := by
  unfold zi0
  exact Function.FactorizedRational.analyticAt
   (zcg0 hR hf z)
 have hraw_nf : MeromorphicNFAt (zr0 f c R) z := by
  apply AnalyticAt.meromorphicNFAt
  unfold zr0
  exact (hP_analytic.inv hPz).mul (hf z hz)
 rw [zw0,
  toMeromorphicNFOn_eq_toMeromorphicNFAt hraw hz,
  toMeromorphicNFAt_eq_self.2 hraw_nf]
private lemma zej0
  {f : ℂ -> ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
  (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0) :
  zq0 f c R c = 0 := by
 rw [zbp0 hR hf hc (by simp [hR.le])]
 have horder := (hf c (by simp [hR.le])).analyticOrderAt_eq_zero.mpr hc
 simp [analyticOrderNatAt, horder]
private lemma zek0
  {f : ℂ -> ℂ} {c z : ℂ} {R : ℝ} (hR : 0 < R)
  (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
  (hz : z ∈ closedBall c (2 * R)) (hfz : f z ≠ 0) :
  zq0 f c R z = 0 := by
 rw [zbp0 hR hf hc hz]
 have hz_outer : z ∈ closedBall c (4 * R) :=
  closedBall_subset_closedBall (by linarith) hz
 have horder := (hf z hz_outer).analyticOrderAt_eq_zero.mpr hfz
 simp [analyticOrderNatAt, horder]
private lemma zel0
  {f : ℂ -> ℂ} {c w : ℂ} {R : ℝ} (hR : 0 < R)
  (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
  (hw : w ∈ sphere c (4 * R)) :
  ‖zi0 f c R c‖ ≤ ‖zi0 f c R w‖ := by
 let D := zq0 f c R
 have hD : D.support.Finite := zbB0 f c R
 have hmul (x : ℂ) : (fun rho => (x - rho) ^ D rho).mulSupport ⊆ hD.toFinset := by
  intro rho hrho
  apply hD.mem_toFinset.mpr
  intro hzero
  simp [hzero] at hrho
 rw [zi0, Function.FactorizedRational.finprod_eq_fun hD]
 change ‖∏ᶠ rho : ℂ, (c - rho) ^ D rho‖ ≤
  ‖∏ᶠ rho : ℂ, (w - rho) ^ D rho‖
 rw [finprod_eq_prod_of_mulSupport_subset _ (hmul c),
  finprod_eq_prod_of_mulSupport_subset _ (hmul w), norm_prod, norm_prod]
 apply Finset.prod_le_prod
 ·intro rho hrho
  exact norm_nonneg _
 ·intro rho hrho
  have hrho_support : rho ∈ D.support := hD.mem_toFinset.mp hrho
  have hrho_inner : rho ∈ closedBall c (2 * R) := D.supportWithinDomain hrho_support
  have hrho_dist : dist rho c ≤ 2 * R := mem_closedBall.mp hrho_inner
  have hbase : ‖c - rho‖ ≤ ‖w - rho‖ := by
   have htriangle := dist_triangle w rho c
   rw [mem_sphere] at hw
   rw [hw] at htriangle
   calc
    ‖c - rho‖ = dist rho c := by
     rw [dist_eq_norm]
     simpa only [neg_sub] using (norm_neg (c - rho)).symm
    _ ≤ 2 * R := hrho_dist
    _ ≤ dist w rho := by linarith [htriangle, hrho_dist]
    _ = ‖w - rho‖ := dist_eq_norm w rho
  rw [zbp0 hR hf hc hrho_inner]
  simp only [zpow_natCast, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hbase _
private lemma zem0
  {f : ℂ -> ℂ} {c w : ℂ} {R M : ℝ} (hR : 0 < R)
  (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
  (hbound : ∀ z ∈ sphere c (4 * R),
   ‖f z‖ ≤ Real.exp M * ‖f c‖)
  (hw : w ∈ sphere c (4 * R)) :
  ‖zw0 f c R w‖ ≤
   Real.exp M * ‖zw0 f c R c‖ := by
 have hc_outer : c ∈ closedBall c (4 * R) := by simp [hR.le]
 have hw_outer : w ∈ closedBall c (4 * R) := sphere_subset_closedBall hw
 have hw_not_inner : w ∉ closedBall c (2 * R) := by
  intro hw_inner
  have hw_dist := mem_sphere.mp hw
  have hw_inner_dist := mem_closedBall.mp hw_inner
  linarith
 have hDc := zej0 hR hf hc
 have hDw : zq0 f c R w = 0 := by
  unfold zq0
  exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hw_not_inner
 have hPc := zbD0 hDc
 have hPw := zbD0 hDw
 rw [zcl0 hR hf hw_outer hPw,
  zcl0 hR hf hc_outer hPc]
 simp only [zr0, Pi.mul_apply, Pi.inv_apply, norm_mul, norm_inv]
 have hPnorm := zel0 hR hf hc hw
 have hPinv : ‖zi0 f c R w‖⁻¹ ≤
   ‖zi0 f c R c‖⁻¹ := by
  exact (inv_le_inv₀ (norm_pos_iff.mpr hPw) (norm_pos_iff.mpr hPc)).2 hPnorm
 calc
  ‖zi0 f c R w‖⁻¹ * ‖f w‖
    ≤ ‖zi0 f c R w‖⁻¹ *
      (Real.exp M * ‖f c‖) :=
   mul_le_mul_of_nonneg_left (hbound w hw) (inv_nonneg.mpr (norm_nonneg _))
  _ ≤ ‖zi0 f c R c‖⁻¹ *
     (Real.exp M * ‖f c‖) :=
   mul_le_mul_of_nonneg_right hPinv (mul_nonneg (Real.exp_pos M).le (norm_nonneg _))
  _ = Real.exp M *
     (‖zi0 f c R c‖⁻¹ * ‖f c‖) := by ring
private lemma zen0
  {f : ℂ -> ℂ} {c z : ℂ} {R M : ℝ} (hR : 0 < R)
  (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
  (hbound : ∀ w ∈ sphere c (4 * R),
   ‖f w‖ ≤ Real.exp M * ‖f c‖)
  (hz : z ∈ closedBall c (4 * R)) :
  ‖zw0 f c R z‖ ≤
   Real.exp M * ‖zw0 f c R c‖ := by
 have h4R : 4 * R ≠ 0 := by positivity
 apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
  ((zck0 hR hf hc).differentiableOn.diffContOnCl_ball
   (by rfl))
 ·intro w hw
  apply zem0 hR hf hc hbound
  simpa [frontier_ball c h4R] using hw
 ·simpa [closure_ball c h4R] using hz
private lemma zcm0
  {f : ℂ -> ℂ} {c s : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
  (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
  (hbound : ∀ z ∈ sphere c (4 * R), ‖f z‖ ≤ Real.exp M * ‖f c‖)
  (hs : s ∈ closedBall c R) :
  ‖logDeriv (zw0 f c R) s‖ ≤ 16 * M / R := by
 let G := zw0 f c R
 have hG : AnalyticOnNhd ℂ G (closedBall c (4 * R)) :=
  zck0 hR hf hc
 have hGne {z : ℂ} (hz : z ∈ closedBall c (2 * R)) : G z ≠ 0 :=
  zei0 hR hf hc hz
 have hlogDiff : DifferentiableOn ℂ (logDeriv G) (ball c (2 * R)) := by
  intro z hz
  have hz' : z ∈ closedBall c (2 * R) := mem_closedBall.mpr (mem_ball.mp hz).le
  have hz'' : z ∈ closedBall c (4 * R) :=
   closedBall_subset_closedBall (by linarith) hz'
  exact (by
   simpa [logDeriv] using ((hG z hz'').deriv.div (hG z hz'') (hGne hz'))
   : AnalyticAt ℂ (logDeriv G) z).differentiableAt.differentiableWithinAt
 obtain ⟨H, hHc, hH⟩ := hlogDiff.isExactOn_ball.with_val_at c 0
 have hHDiff : DifferentiableOn ℂ H (ball c (2 * R)) :=
  fun z hz => (hH z hz).differentiableAt.differentiableWithinAt
 have hc_ball : c ∈ ball c (2 * R) := mem_ball_self (by positivity)
 have hGDiff : DifferentiableOn ℂ G (ball c (2 * R)) := by
  intro z hz
  exact (hG z (closedBall_subset_closedBall (by linarith)
   (mem_closedBall.mpr (mem_ball.mp hz).le))).differentiableAt.differentiableWithinAt
 have hEDiff : DifferentiableOn ℂ (Complex.exp ∘ H) (ball c (2 * R)) := by
  intro z hz
  exact (Complex.differentiableAt_exp.comp z
   (hH z hz).differentiableAt).differentiableWithinAt
 have hlogEq : EqOn (logDeriv (Complex.exp ∘ H)) (logDeriv G) (ball c (2 * R)) := by
  intro z hz
  rw [logDeriv_comp Complex.differentiableAt_exp (hH z hz).differentiableAt]
  simp only [logDeriv_apply, (Complex.hasDerivAt_exp _).deriv,
   div_self (Complex.exp_ne_zero _), one_mul, (hH z hz).deriv]
 obtain ⟨a, ha, hEq⟩ := (logDeriv_eqOn_iff hEDiff hGDiff isOpen_ball
  (convex_ball c (2 * R)).isPreconnected (fun z hz => hGne
   (mem_closedBall.mpr (mem_ball.mp hz).le))
  (fun z _ => Complex.exp_ne_zero (H z))).mp hlogEq
 have hGc : G c ≠ 0 := hGne (by simp [hR.le])
 have ha_eq : a = (G c)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simpa [hHc, smul_eq_mul] using (hEq hc_ball).symm
 have hHre {z : ℂ} (hz : z ∈ ball c (2 * R)) : (H z).re ≤ M := by
  have hz_outer : z ∈ closedBall c (4 * R) :=
   closedBall_subset_closedBall (by linarith)
    (mem_closedBall.mpr (mem_ball.mp hz).le)
  have hmax := zen0 hR hf hc hbound hz_outer
  have hexp : ‖Complex.exp (H z)‖ ≤ Real.exp M := by
   change ‖(Complex.exp ∘ H) z‖ ≤ Real.exp M
   rw [hEq hz, ha_eq]
   simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
   calc
    ‖G c‖⁻¹ * ‖G z‖ ≤ ‖G c‖⁻¹ * (Real.exp M * ‖G c‖) :=
     mul_le_mul_of_nonneg_left hmax (inv_nonneg.mpr (norm_nonneg _))
    _ = Real.exp M := by field_simp
  rw [Complex.norm_exp] at hexp
  exact Real.exp_le_exp.mp hexp
 have hHbound {w : ℂ} (hw : w ∈ sphere s (R / 2)) : ‖H w‖ ≤ 6 * M := by
  have hws : dist w s = R / 2 := mem_sphere.mp hw
  have hsc : dist s c ≤ R := by simpa [dist_comm] using mem_closedBall.mp hs
  have hwc : ‖w - c‖ ≤ 3 * R / 2 := by
   rw [← dist_eq_norm]
   linarith [dist_triangle w s c]
  have huc : w - c ∈ ball (0 : ℂ) (2 * R) := by
   rw [mem_ball_zero_iff]
   linarith
  have hBC := Complex.borelCaratheodory_zero hM (f := fun u => H (c + u)) (R := 2 * R)
   (by
    intro u hu
    have hcu : c + u ∈ ball c (2 * R) := by
     simpa [mem_ball, dist_eq_norm] using hu
    exact ((hH (c + u) hcu).differentiableAt.comp u
     (by fun_prop)).differentiableWithinAt)
   (by
    intro u hu
    have hcu : c + u ∈ ball c (2 * R) := by
     simpa [mem_ball, dist_eq_norm] using hu
    exact hHre hcu)
   (by positivity) huc (by simpa using hHc)
  have hden : 0 < 2 * R - ‖w - c‖ := by linarith
  calc
   ‖H w‖ = ‖H (c + (w - c))‖ := by ring_nf
   _ ≤ 2 * M * ‖w - c‖ / (2 * R - ‖w - c‖) := hBC
   _ ≤ 6 * M := by
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg hM.le (norm_nonneg (w - c))]
 have hclosure : closedBall s (R / 2) ⊆ ball c (2 * R) := by
  intro w hw
  have hws : dist w s ≤ R / 2 := mem_closedBall.mp hw
  have hsc : dist s c ≤ R := by simpa [dist_comm] using mem_closedBall.mp hs
  exact mem_ball.mpr (by linarith [dist_triangle w s c])
 have hCauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
  (by positivity : 0 < R / 2)
  (hHDiff.diffContOnCl_ball hclosure)
  (fun w hw => hHbound hw)
 rw [(hH s (hclosure (mem_closedBall_self (by positivity)))).deriv] at hCauchy
 calc
  ‖logDeriv G s‖ ≤ 6 * M / (R / 2) := hCauchy
  _ ≤ 16 * M / R := by
   field_simp
   nlinarith
private lemma zeo0
  {D : ℂ -> ℤ} (hD : D.support.Finite) {s : ℂ} (hs : D s = 0) :
  logDeriv (∏ᶠ rho : ℂ, (fun z => z - rho) ^ D rho) s =
   ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho) := by
 have hmul : (fun rho : ℂ => (fun z : ℂ => z - rho) ^ D rho).mulSupport ⊆
   hD.toFinset := by
  rw [Function.FactorizedRational.mulSupport]
  exact hD.coe_toFinset.ge
 rw [finprod_eq_prod_of_mulSupport_subset _ hmul]
 have hprod : (∏ rho ∈ hD.toFinset, (fun z : ℂ => z - rho) ^ D rho) =
   fun z => ∏ rho ∈ hD.toFinset, (z - rho) ^ D rho := by ext z; simp
 rw [hprod, logDeriv_prod]
 ·rw [finsum_eq_sum_of_support_subset]
  ·apply Finset.sum_congr rfl
   intro rho _
   rw [logDeriv_fun_zpow (by fun_prop)]
   simp [logDeriv_apply, div_eq_mul_inv]
  ·intro rho hrho
   apply hD.mem_toFinset.mpr
   intro hzero
   simp [hzero] at hrho
 ·intro rho hrho
  have hrho := Function.mem_support.mp (hD.mem_toFinset.mp hrho)
  exact zpow_ne_zero _ (sub_ne_zero.mpr (fun h => hrho (h ▸ hs)))
 ·intro rho hrho
  have hrho := Function.mem_support.mp (hD.mem_toFinset.mp hrho)
  exact (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z - rho) s).zpow
   (.inl (sub_ne_zero.mpr (fun h => hrho (h ▸ hs))))
private lemma zep0
  {f : ℂ -> ℂ} {c s : ℂ} {R : ℝ} (hR : 0 < R)
  (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
  (hs : s ∈ closedBall c R) (hfs : f s ≠ 0) :
  logDeriv (zw0 f c R) s = logDeriv f s -
   ∑ᶠ rho : ℂ, ((zq0 f c R rho : ℤ) : ℂ) / (s - rho) := by
 have hs_inner : s ∈ closedBall c (2 * R) :=
  closedBall_subset_closedBall (by linarith) hs
 have hs_outer : s ∈ closedBall c (4 * R) :=
  closedBall_subset_closedBall (by linarith) hs
 have hDs := zek0 hR hf hc hs_inner hfs
 have hPs := zbD0 hDs
 have hPa : AnalyticAt ℂ (zi0 f c R) s := by
  unfold zi0
  exact Function.FactorizedRational.analyticAt (zcg0 hR hf s)
 have hrawa : AnalyticAt ℂ (zr0 f c R) s := by
  unfold zr0
  exact (hPa.inv hPs).mul (hf s hs_outer)
 have hraw := zbq0 hf
 have heq : zw0 f c R =ᶠ[nhds s] zr0 f c R := by
  simpa [zw0, toMeromorphicNFAt_eq_self.2 hrawa.meromorphicNFAt] using
   toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hraw hs_outer
 have hlogeq : logDeriv (zw0 f c R) s =
   logDeriv (zr0 f c R) s := by
  simp only [logDeriv_apply]
  rw [heq.deriv_eq, heq.self_of_nhds]
 rw [hlogeq]
 have hrawfun : zr0 f c R =
   fun z => f z / zi0 f c R z := by
  funext z
  simp [zr0, div_eq_mul_inv, mul_comm]
 rw [hrawfun, logDeriv_div s hfs hPs (hf s hs_outer).differentiableAt
  hPa.differentiableAt]
 rw [zi0, zeo0
  (zbB0 f c R) hDs]
lemma zcn0
  {f : ℂ → ℂ} {c s : ℂ} {R M : ℝ}
  (hR : 0 < R) (hM : 0 ≤ M)
  (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R)))
  (hc : f c ≠ 0)
  (hbound : ∀ z ∈ sphere c (4 * R),
   ‖f z‖ ≤ Real.exp M * ‖f c‖)
  (hs : s ∈ closedBall c R) (hfs : f s ≠ 0) :
  ‖logDeriv f s - ∑ᶠ rho : ℂ,
   ((MeromorphicOn.divisor f (closedBall c (2 * R))) rho : ℂ) /
    (s - rho)‖ ≤ 16 * M / R := by
 have hid := zep0 hR hf hc hs hfs
 rw [zq0] at hid
 rw [← hid]
 rcases hM.eq_or_lt with rfl | hM
 ·simp only [mul_zero, zero_div]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hεR : 0 < ε * R / 16 := by positivity
  have hb : ∀ z ∈ sphere c (4 * R),
    ‖f z‖ ≤ Real.exp (ε * R / 16) * ‖f c‖ := by
   intro z hz
   exact (hbound z hz).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr hεR.le) (norm_nonneg _))
  have he := zcm0 hR hεR hf hc hb hs
  exact he.trans_eq (by field_simp [hR.ne']; ring)
 ·exact zcm0 hR hM hf hc hbound hs
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Metric
noncomputable section
lemma zco0
  {q : ℕ} [NeZero q] (hq : 1 < q)
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  (t : ℝ) (rho : ℂ) :
  MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
    (closedBall ((2 : ℂ) + t * I) 6) rho =
   ((if dist rho ((2 : ℂ) + t * I) ≤ 6 then
     analyticOrderNatAt (DirichletCharacter.LFunction chi) rho
    else 0 : ℕ) : ℤ) := by
 have hchi_ne := zz0 hq chi hchi
 by_cases hrho : dist rho ((2 : ℂ) + t * I) ≤ 6
 ·rw [if_pos hrho,
   zda0 hchi_ne
    (mem_closedBall.mpr hrho)]
 ·rw [if_neg hrho,
   Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _
    (by simpa [mem_closedBall] using hrho)]
  norm_cast
lemma zcp0 :
  ∃ A : ℕ, 37 ≤ A ∧
   ∀ (q : ℕ) [NeZero q], 1 < q →
    ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
     ∀ (t : ℝ) (s : ℂ),
      s ∈ closedBall ((2 : ℂ) + t * I) 3 →
       DirichletCharacter.LFunction chi s ≠ 0 →
        ‖logDeriv (DirichletCharacter.LFunction chi) s -
          ∑ᶠ rho : ℂ,
           ((MeromorphicOn.divisor
            (DirichletCharacter.LFunction chi)
            (closedBall ((2 : ℂ) + t * I) 6)) rho : ℂ) /
             (s - rho)‖ ≤
         16 * ((A : ℝ) *
          Real.log ((q : ℝ) * (|t| + 2))) / 3 := by
 obtain ⟨A, hA, hgrowth⟩ :=
  zbR0
 refine ⟨A, hA, ?_⟩
 intro q _ hq chi hchi t s hs hLs
 let c : ℂ := (2 : ℂ) + t * I
 let B : ℝ := (q : ℝ) * (|t| + 2)
 let M : ℝ := (A : ℝ) * Real.log B
 have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
 have hT2 : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
 have hB4 : (4 : ℝ) ≤ B := by
  dsimp [B]
  nlinarith
 have hM : 0 ≤ M := by
  exact mul_nonneg (Nat.cast_nonneg A) (Real.log_nonneg (by linarith))
 have hchi_ne : chi ≠ 1 := zz0 hq chi hchi
 have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction chi)
   (closedBall c (4 * (3 : ℝ))) :=
  fun z _ => (DirichletCharacter.differentiable_LFunction hchi_ne).analyticAt z
 have hc : DirichletCharacter.LFunction chi c ≠ 0 := by
  have hc_re : 1 < c.re := by simp [c]
  rw [DirichletCharacter.LFunction_eq_LSeries chi hc_re]
  exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re chi hc_re
 have hbound : ∀ z ∈ sphere c (4 * (3 : ℝ)),
   ‖DirichletCharacter.LFunction chi z‖ ≤
    Real.exp M * ‖DirichletCharacter.LFunction chi c‖ := by
  intro z hz
  norm_num at hz
  simpa [c, M, B] using
   hgrowth q hq chi hchi t z (by simpa [c] using hz)
 have hfixed := zcn0
  (f := DirichletCharacter.LFunction chi) (c := c) (s := s)
  (R := (3 : ℝ)) (M := M) (by norm_num) hM hf hc hbound
  (by simpa [c] using hs) hLs
 rw [show (2 : ℝ) * 3 = 6 by norm_num] at hfixed
 simpa [c, M, B] using hfixed
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Metric
noncomputable section
lemma zeq0
  {q : ℕ} [NeZero q] (hq : 1 < q)
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  {rho : ℂ} (hzero : DirichletCharacter.LFunction chi rho = 0) :
  rho.re < 1 := by
 by_contra hrho
 exact (chi.LFunction_ne_zero_of_one_le_re
  (.inl (zz0 hq chi hchi))
  (le_of_not_gt hrho)) hzero
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Metric
noncomputable section
def zN0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (rho : ℂ) : Prop :=
 1 < q ∧ chi.IsPrimitive ∧
  DirichletCharacter.completedLFunction chi rho = 0
private lemma gammaFactor_ne_zero_of_re_pos_m31
  {q : ℕ} (chi : DirichletCharacter ℂ q) {rho : ℂ}
  (hrho : 0 < rho.re) :
  DirichletCharacter.gammaFactor chi rho ≠ 0 := by
 rcases chi.even_or_odd with heven | hodd
 ·rw [heven.gammaFactor_def]
  exact Gammaℝ_ne_zero_of_re_pos hrho
 ·rw [hodd.gammaFactor_def]
  exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
lemma zN0.zer0
  {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q} {rho : ℂ}
  (hrho : zN0 chi rho) :
  DirichletCharacter.LFunction chi rho = 0 := by
 rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi rho
  (.inr (Nat.ne_of_gt hrho.1)), hrho.2.2, zero_div]
lemma zN0.re_pos
  {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q} {rho : ℂ}
  (hrho : zN0 chi rho) :
  0 < rho.re := by
 by_contra hrhoRe
 have hchi_ne : chi ≠ 1 :=
  zz0 hrho.1 chi hrho.2.1
 have hq0 : (q : ℂ) ≠ 0 := by
  exact_mod_cast NeZero.ne q
 have hroot : DirichletCharacter.rootNumber chi ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [zbb0 chi hrho.2.1]
  exact one_ne_zero
 have hfun := hrho.2.1.completedLFunction_one_sub (1 - rho)
 have hinvzero :
   DirichletCharacter.completedLFunction chi⁻¹ (1 - rho) = 0 := by
  rw [show 1 - (1 - rho) = rho by ring] at hfun
  rw [show 1 - rho - 1 / 2 = 1 / 2 - rho by ring] at hfun
  have hpow : (q : ℂ) ^ ((1 / 2 : ℂ) - rho) ≠ 0 :=
   Complex.cpow_ne_zero_iff.mpr (.inl hq0)
  exact (mul_eq_zero.mp (hfun.symm.trans hrho.2.2)).resolve_left
   (mul_ne_zero hpow hroot)
 have hLzero : DirichletCharacter.LFunction chi⁻¹ (1 - rho) = 0 := by
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi⁻¹
   (1 - rho) (.inr (Nat.ne_of_gt hrho.1)), hinvzero, zero_div]
 exact ((chi⁻¹).LFunction_ne_zero_of_one_le_re
  (.inl (inv_ne_one.mpr hchi_ne)) (by simp; linarith)) hLzero
lemma zN0.re_lt_one
  {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q} {rho : ℂ}
  (hrho : zN0 chi rho) :
  rho.re < 1 :=
 zeq0 hrho.1 chi hrho.2.1
  hrho.zer0
lemma zN0.zbd0
  {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q} {rho : ℂ}
  (hrho : zN0 chi rho)
  {t : ℝ} (hheight : |rho.im - t| ≤ 1) :
  dist rho ((2 : ℂ) + t * I) ≤ 6 := by
 have hre0 : 0 ≤ rho.re := hrho.re_pos.le
 have hre1 : rho.re < 1 := hrho.re_lt_one
 have hxabs : |rho.re - 2| ≤ (2 : ℝ) := by
  rw [abs_le]
  constructor <;> linarith
 have hx : (rho.re - 2) ^ 2 ≤ (2 : ℝ) ^ 2 :=
  sq_le_sq.mpr (by simpa using hxabs)
 have hy : (rho.im - t) ^ 2 ≤ (1 : ℝ) ^ 2 :=
  sq_le_sq.mpr (by simpa using hheight)
 rw [Complex.dist_eq, Complex.norm_def, Real.sqrt_le_iff]
 constructor
 ·norm_num
 ·rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re,
   Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
   mul_one, sub_zero, Complex.sub_im, Complex.add_im]
  norm_num
  nlinarith
end
end BoundedGaps.Maynard
end
section
noncomputable section
namespace BoundedGaps.Maynard
open ArithmeticFunction Set
lemma zes0
  {sigma : ℝ} (hsigma : 1 < sigma) :
  (((∑' n : ℕ,
   ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma) : ℝ) : ℂ) =
   -logDeriv riemannZeta (sigma : ℂ) := by
 rw [logDeriv_apply, ← neg_div,
  ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
   (s := (sigma : ℂ)) (by simpa using hsigma)]
 rw [LSeries, Complex.ofReal_tsum]
 apply tsum_congr
 intro n
 by_cases hn : n = 0
 ·subst n
  simp
 ·rw [LSeries.term_of_ne_zero hn]
  push_cast
  rw [Complex.ofReal_cpow (Nat.cast_nonneg n) sigma]
  norm_cast
lemma zet0 :
  ∃ C : ℝ, 0 < C ∧ ∀ sigma : ℝ, 1 < sigma → sigma < 2 →
   (∑' n : ℕ,
    ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma) <
    (sigma - 1)⁻¹ + C := by
 have hzeta1 {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
   riemannZeta₁ (x : ℂ) ≠ 0 := by
  by_cases h : x = 1
  ·subst x
   simp
  ·have hx' : 1 < x := lt_of_le_of_ne hx.1 (Ne.symm h)
   intro hz
   have hzeta := riemannZeta_ne_zero_of_one_lt_re
    (s := (x : ℂ)) (by simpa using hx')
   rw [riemannZeta_eq_inv_sub_mul (by exact_mod_cast h), hz, mul_zero] at hzeta
   exact hzeta rfl
 have hcont : ContinuousOn
   (fun x : ℝ =>
    ‖deriv riemannZeta₁ (x : ℂ) / riemannZeta₁ (x : ℂ)‖)
   (Icc (1 : ℝ) 2) :=
  (ContinuousOn.div
   (differentiable_riemannZeta₁.deriv.continuous.comp
    Complex.continuous_ofReal |>.continuousOn)
   (differentiable_riemannZeta₁.continuous.comp
    Complex.continuous_ofReal |>.continuousOn)
   (fun x hx => hzeta1 hx)).norm
 obtain ⟨c, hc⟩ := bddAbove_def.mp
  (IsCompact.bddAbove_image isCompact_Icc hcont)
 let C : ℝ := max c 0 + 1
 have hC : 0 < C := by
  dsimp [C]
  linarith [le_max_right c 0]
 refine ⟨C, hC, ?_⟩
 intro sigma hsigma hsigma_two
 have hsigma_icc : sigma ∈ Icc (1 : ℝ) 2 :=
  ⟨hsigma.le, hsigma_two.le⟩
 have hresidual :
   ‖deriv riemannZeta₁ (sigma : ℂ) /
     riemannZeta₁ (sigma : ℂ)‖ ≤ max c 0 :=
  (hc _ (mem_image_of_mem _ hsigma_icc)).trans (le_max_left _ _)
 have hzeta1_sigma := hzeta1 hsigma_icc
 have hsigma_ne : (sigma : ℂ) ≠ 1 := by
  exact_mod_cast ne_of_gt hsigma
 have hsub_ne : (sigma : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hsigma_ne
 have hzeta_sigma := riemannZeta_ne_zero_of_one_lt_re
  (s := (sigma : ℂ)) (by simpa using hsigma)
 have hlog :
   deriv riemannZeta (sigma : ℂ) / riemannZeta (sigma : ℂ) =
    -((sigma : ℂ) - 1)⁻¹ +
     deriv riemannZeta₁ (sigma : ℂ) / riemannZeta₁ (sigma : ℂ) := by
  rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hsigma_ne,
   riemannZeta_eq_inv_sub_mul hsigma_ne]
  field_simp
 have hsum_nonneg :
   0 ≤ ∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ sigma :=
  tsum_nonneg fun n => div_nonneg vonMangoldt_nonneg
   (Real.rpow_nonneg (Nat.cast_nonneg n) _)
 calc
  (∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ sigma) =
    ‖((∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ sigma : ℝ) : ℂ)‖ := by
   rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsum_nonneg]
  _ = ‖-logDeriv riemannZeta (sigma : ℂ)‖ := by
   rw [zes0 hsigma]
  _ = ‖((sigma : ℂ) - 1)⁻¹ -
     deriv riemannZeta₁ (sigma : ℂ) / riemannZeta₁ (sigma : ℂ)‖ := by
   rw [logDeriv_apply, hlog]
   ring_nf
  _ ≤ ‖((sigma : ℂ) - 1)⁻¹‖ +
     ‖deriv riemannZeta₁ (sigma : ℂ) / riemannZeta₁ (sigma : ℂ)‖ :=
   norm_sub_le _ _
  _ = (sigma - 1)⁻¹ +
     ‖deriv riemannZeta₁ (sigma : ℂ) / riemannZeta₁ (sigma : ℂ)‖ := by
   have hcast : ((sigma : ℂ) - 1)⁻¹ =
     (((sigma - 1)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
   rw [hcast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (sub_pos.mpr hsigma))]
  _ ≤ (sigma - 1)⁻¹ + max c 0 := add_le_add (le_refl _) hresidual
  _ < (sigma - 1)⁻¹ + C := by
   dsimp [C]
   linarith
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open ArithmeticFunction Complex
lemma zeu0
  {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
  {s : ℂ} (hs : 1 < s.re) :
  -logDeriv (DirichletCharacter.LFunction chi) s =
   -logDeriv (LSeries (fun n : ℕ => chi n)) s := by
 rw [logDeriv_apply,
  DirichletCharacter.deriv_LFunction_eq_deriv_LSeries chi hs,
  DirichletCharacter.LFunction_eq_LSeries chi hs, ← logDeriv_apply]
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Complex
private lemma zev0
  (p : ℕ) (hp : p.Prime) (s : ℂ) (hs : 0 < s.re) :
  ‖(p : ℂ) ^ (-s)‖ < 1 := by
 have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
 rw [Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
 exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hs)
private lemma zew0
  (p : ℕ) (hp : p.Prime) (s : ℂ) (hs : 0 < s.re) :
  (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := by
 intro hzero
 have hpow : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hzero).symm
 have hnorm := zev0 p hp s hs
 rw [hpow, norm_one] at hnorm
 exact (lt_irrefl 1) hnorm
private lemma zex0
  (q : ℕ) (s : ℂ) (hs : 0 < s.re) :
  (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) ≠ 0 := by
 rw [Finset.prod_ne_zero_iff]
 intro p hp
 exact zew0 p
  (Nat.prime_of_mem_primeFactors hp) s hs
lemma zey0
  {q : ℕ} [NeZero q] {rho : ℂ}
  (hrho : 0 < rho.re) (hrho_one : rho ≠ 1) :
  DirichletCharacter.LFunction
    (1 : DirichletCharacter ℂ q) rho = 0 ↔
   riemannZeta rho = 0 := by
 have hproduct :
   (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-rho))) ≠ 0 :=
  zex0 q rho hrho
 change DirichletCharacter.LFunctionTrivChar q rho = 0 ↔ _
 rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hrho_one,
  mul_eq_zero]
 simp only [hproduct, false_or]
end BoundedGaps.Maynard
end
end
section
namespace BoundedGaps.Maynard
open Complex Metric Set
noncomputable section
private local instance conductorNeZero_m35
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) :
  NeZero chi.conductor :=
 ⟨chi.conductor_ne_zero⟩
private lemma zcq0
  {q : ℕ} (chi : DirichletCharacter ℂ q) {rho : ℂ}
  (him : rho.im ≠ 0) :
  DirichletCharacter.gammaFactor chi rho ≠ 0 := by
 rcases chi.even_or_odd with heven | hodd
 ·rw [heven.gammaFactor_def, ne_eq, Gammaℝ_eq_zero_iff, not_exists]
  intro n hn
  have himEq := congrArg Complex.im hn
  norm_num at himEq
  exact him himEq
 ·rw [hodd.gammaFactor_def, ne_eq, Gammaℝ_eq_zero_iff, not_exists]
  intro n hn
  have himEq := congrArg Complex.im hn
  norm_num at himEq
  exact him himEq
private lemma zez0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  {rho : ℂ} (him : rho.im ≠ 0)
  (hzero : DirichletCharacter.LFunction chi rho = 0) :
  0 < rho.re := by
 by_contra hre
 have hre0 : rho.re ≤ 0 := le_of_not_gt hre
 have hrho0 : rho ≠ 0 := by
  intro hrho
  apply him
  rw [hrho]
  rfl
 have hrho1 : rho ≠ 1 := by
  intro hrho
  apply him
  rw [hrho]
  rfl
 have hgamma : DirichletCharacter.gammaFactor chi rho ≠ 0 :=
  zcq0 chi him
 have hcompleted :
   DirichletCharacter.completedLFunction chi rho = 0 := by
  have hquot := DirichletCharacter.LFunction_eq_completed_div_gammaFactor
   chi rho (.inl hrho0)
  rw [hzero] at hquot
  exact (div_eq_zero_iff.mp hquot.symm).resolve_right hgamma
 have hfun := hchi.completedLFunction_one_sub (1 - rho)
 have hbase : (q : ℂ) ^ ((1 - rho) - 1 / 2) ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
 have hroot : DirichletCharacter.rootNumber chi ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [zbb0 chi hchi]
  exact one_ne_zero
 have hreflectedCompleted :
   DirichletCharacter.completedLFunction chi⁻¹ (1 - rho) = 0 := by
  rw [show 1 - (1 - rho) = rho by ring, hcompleted] at hfun
  exact (mul_eq_zero.mp hfun.symm).resolve_left (mul_ne_zero hbase hroot)
 have hreflectedL :
   DirichletCharacter.LFunction chi⁻¹ (1 - rho) = 0 := by
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi⁻¹
   (1 - rho) (.inl (sub_ne_zero.mpr (Ne.symm hrho1))),
   hreflectedCompleted, zero_div]
 have hreflectedGuard : chi⁻¹ ≠ 1 ∨ (1 - rho) ≠ 1 := by
  refine .inr ?_
  intro h
  apply hrho0
  linear_combination -h
 exact (chi⁻¹).LFunction_ne_zero_of_one_le_re hreflectedGuard
  (by simp; linarith) hreflectedL
private lemma zeA0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) {rho : ℂ}
  (him : rho.im ≠ 0)
  (hzero : DirichletCharacter.LFunction chi rho = 0) :
  rho.re < 1 := by
 by_contra hre
 have hguard : chi ≠ 1 ∨ rho ≠ 1 := by
  refine .inr ?_
  intro hrho
  apply him
  rw [hrho]
  rfl
 exact chi.LFunction_ne_zero_of_one_le_re hguard (le_of_not_gt hre) hzero
private lemma zeB0
  {q : ℕ} [NeZero q] (hq : 1 < q)
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  {rho : ℂ} (him : rho.im ≠ 0)
  (hzero : DirichletCharacter.LFunction chi rho = 0) :
  zN0 chi rho := by
 refine ⟨hq, hchi, ?_⟩
 have hgamma : DirichletCharacter.gammaFactor chi rho ≠ 0 :=
  zcq0 chi him
 have hquot := DirichletCharacter.LFunction_eq_completed_div_gammaFactor
  chi rho (.inr (Nat.ne_of_gt hq))
 rw [hzero] at hquot
 exact (div_eq_zero_iff.mp hquot.symm).resolve_right hgamma
private lemma zeC0
  {U : Set ℂ} {rho : ℂ} (hrhoU : rho ∈ U)
  (hzero : riemannZeta₁ rho = 0) :
  rho ∈ (MeromorphicOn.divisor riemannZeta₁ U).support := by
 have hA : AnalyticOnNhd ℂ riemannZeta₁ U :=
  fun z _ => differentiable_riemannZeta₁.analyticAt z
 have htop : analyticOrderAt riemannZeta₁ rho ≠ ⊤ := by
  rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero rho
   (fun z => differentiable_riemannZeta₁.analyticAt z)]
  intro hzeroFunction
  have hone := congrFun hzeroFunction 1
  rw [riemannZeta₁_one] at hone
  exact one_ne_zero hone
 rw [Function.mem_support,
  MeromorphicOn.AnalyticOnNhd.divisor_apply hA hrhoU]
 lift analyticOrderAt riemannZeta₁ rho to ℕ using htop with n hn
 simp only [ENat.map_natCast, WithTop.untop₀_coe]
 have horder : analyticOrderAt riemannZeta₁ rho ≠ 0 :=
  (differentiable_riemannZeta₁.analyticAt rho
   |>.analyticOrderAt_ne_zero).mpr hzero
 rw [← hn] at horder
 exact_mod_cast horder
private lemma zeD0
  {rho : ℂ} (hzero : riemannZeta rho = 0) :
  riemannZeta₁ rho = 0 := by
 have hrho1 : rho ≠ 1 := by
  intro h
  subst rho
  exact riemannZeta_one_ne_zero hzero
 have hfactor := riemannZeta_eq_inv_sub_mul hrho1
 rw [hzero] at hfactor
 exact (mul_eq_zero.mp hfactor.symm).resolve_left
  (inv_ne_zero (sub_ne_zero.mpr hrho1))
private lemma zeE0
  {rho : ℂ} {t : ℝ}
  (hre0 : 0 < rho.re) (hre1 : rho.re < 1)
  (hheight : |rho.im - t| ≤ 1) :
  rho ∈ closedBall ((2 : ℂ) + t * I) 3 := by
 have hx : (rho.re - 2) ^ 2 ≤ (2 : ℝ) ^ 2 := by
  nlinarith
 have hy : (rho.im - t) ^ 2 ≤ (1 : ℝ) ^ 2 :=
  sq_le_sq.mpr (by simpa using hheight)
 rw [mem_closedBall, Complex.dist_eq, Complex.norm_def, Real.sqrt_le_iff]
 constructor
 ·norm_num
 ·rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re,
   Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
   mul_one, sub_zero, Complex.sub_im, Complex.add_im]
  norm_num
  nlinarith
private lemma zcr0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) {rho : ℂ} (t : ℝ)
  (hguard : rho ≠ 1 ∨ chi ≠ 1)
  (hzero : DirichletCharacter.LFunction chi rho = 0)
  (him : rho.im ≠ 0) (hheight : |rho.im - t| ≤ 1) :
  rho.im ∈ zR0 chi t := by
 have hzeroOriginal := hzero
 rw [zba0 chi
  hguard.symm] at hzero
 rcases mul_eq_zero.mp hzero with hbase | hproduct
 ·apply Set.mem_union_left
  rw [zV0]
  split_ifs with hchi
  ·subst chi
   refine ⟨rho, ?_, rfl⟩
   have hre0 := zez0
    (1 : DirichletCharacter ℂ q).primitiveCharacter
     (1 : DirichletCharacter ℂ q).primitiveCharacter_isPrimitive him hbase
   have hre1 := zeA0
    (1 : DirichletCharacter ℂ q).primitiveCharacter him hbase
   apply zeC0
    (zeE0 hre0 hre1 hheight)
   apply zeD0
   exact (zey0
    hre0 (by
     intro hrho
     apply him
     rw [hrho]
     rfl)).mp hzeroOriginal
  ·refine ⟨rho, ?_, rfl⟩
   have hprimitiveNe : chi.primitiveCharacter ≠ 1 := by
    intro hp
    apply hchi
    rw [← chi.changeLevel_primitiveCharacter, hp]
    exact DirichletCharacter.changeLevel_one chi.conductor_dvd_level
   have hd : 1 < chi.conductor := by
    have hd0 := chi.conductor_ne_zero
    have hd1 : chi.conductor ≠ 1 := by
     intro hd
     exact hchi (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hd)
    omega
   have hnontrivial :=
    zeB0
     hd chi.primitiveCharacter chi.primitiveCharacter_isPrimitive him hbase
   apply (zbx0 hprimitiveNe ?_).2 hbase
   exact mem_closedBall.mpr
    (hnontrivial.zbd0 hheight)
 ·apply Set.mem_union_right
  refine ⟨?_, hheight⟩
  have hre := zby0 chi hproduct
  have hrho : rho = (rho.im : ℂ) * I := by
   apply Complex.ext
   ·simp [hre]
   ·simp
  rw [hrho] at hproduct
  exact hproduct
lemma zcs0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  (T : ℝ) (hT : 2 ≤ T) {rho : ℂ}
  (hguard : rho ≠ 1 ∨ chi ≠ 1)
  (hzero : DirichletCharacter.LFunction chi rho = 0) :
  (|rho.im - (T + 1 / 2)| ≤ 1 →
   rho.im ∈ zB0 chi T) ∧
  (|rho.im + (T + 1 / 2)| ≤ 1 →
   -rho.im ∈ zB0 chi T) := by
 constructor
 ·intro hheight
  have him : rho.im ≠ 0 := by
   intro him
   rw [him, zero_sub, abs_neg,
    abs_of_nonneg (by linarith [hT])] at hheight
   linarith [hT]
  rw [zB0]
  apply Set.mem_union_left
  exact zcr0
   chi (T + 1 / 2) hguard hzero him hheight
 ·intro hheight
  have him : rho.im ≠ 0 := by
   intro him
   rw [him, zero_add, abs_of_nonneg (by linarith [hT])] at hheight
   linarith [hT]
  rw [zB0]
  apply Set.mem_union_right
  refine ⟨rho.im, ?_, rfl⟩
  apply zcr0
   chi (-(T + 1 / 2)) hguard hzero him
  simpa only [sub_neg_eq_add] using hheight
lemma zeF0 :
  ∃ C : ℕ, 2 ≤ C ∧
   ∀ (q : ℕ) [NeZero q]
    (chi : DirichletCharacter ℂ q) (T : ℝ),
     2 ≤ T →
      ∃ T' : ℝ, T' ∈ Icc T (T + 1) ∧
       ∀ rho : ℂ,
        (rho ≠ 1 ∨ chi ≠ 1) →
         DirichletCharacter.LFunction chi rho = 0 →
          (1 / ((C : ℝ) *
            Real.log ((q : ℝ) * (T + 2))) ≤
           |T' - rho.im|) ∧
          (1 / ((C : ℝ) *
            Real.log ((q : ℝ) * (T + 2))) ≤
           |T' + rho.im|) := by
 obtain ⟨C, hC, hselect⟩ :=
  zeg0
 refine ⟨C, hC, ?_⟩
 intro q _ chi T hT
 obtain ⟨T', hT', hclear⟩ := hselect q chi T hT
 refine ⟨T', hT', ?_⟩
 let L := Real.log ((q : ℝ) * (T + 2))
 let delta := 1 / ((C : ℝ) * L)
 have hq : (1 : ℝ) ≤ q := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
 have hscale : (4 : ℝ) ≤ (q : ℝ) * (T + 2) := by
  nlinarith [mul_le_mul hq (show (4 : ℝ) ≤ T + 2 by linarith)
   (by norm_num : (0 : ℝ) ≤ 4) (by positivity : (0 : ℝ) ≤ q)]
 have hlogFour : (1 : ℝ) < Real.log 4 := by
  rw [Real.log_four_eq]
  nlinarith [Real.log_two_gt_d9]
 have hLone : (1 : ℝ) ≤ L := by
  have hlogScale : Real.log 4 ≤ L := by
   dsimp [L]
   exact Real.log_le_log (by norm_num) hscale
  exact hlogFour.le.trans hlogScale
 have hCreal : (2 : ℝ) ≤ C := by exact_mod_cast hC
 have hden : (2 : ℝ) ≤ (C : ℝ) * L := by
  nlinarith [mul_le_mul hCreal hLone (by norm_num : (0 : ℝ) ≤ 1)
   (by positivity : (0 : ℝ) ≤ C)]
 have hdeltaHalf : delta ≤ 1 / 2 := by
  dsimp [delta]
  exact one_div_le_one_div_of_le (by norm_num) hden
 intro rho hguard hzero
 constructor
 ·by_contra hdistance
  have hlt : |T' - rho.im| < delta := lt_of_not_ge hdistance
  have hmid : |T' - (T + 1 / 2)| ≤ 1 / 2 := by
   rw [abs_le]
   constructor <;> linarith [hT'.1, hT'.2]
  have hheight : |rho.im - (T + 1 / 2)| ≤ 1 := by
   have htri : |rho.im - (T + 1 / 2)| ≤
     |rho.im - T'| + |T' - (T + 1 / 2)| := by
    calc
     |rho.im - (T + 1 / 2)| =
       |(rho.im - T') + (T' - (T + 1 / 2))| := by ring_nf
     _ ≤ _ := abs_add_le _ _
   have hlt' : |rho.im - T'| < 1 / 2 := by
    have := hlt.trans_le hdeltaHalf
    simpa only [abs_sub_comm] using this
   linarith
  have hbad : rho.im ∈ zB0 chi T :=
   (zcs0
    chi T hT hguard hzero).1 hheight
  exact (not_lt_of_ge (by simpa [delta, L] using hclear rho.im hbad)) hlt
 ·by_contra hdistance
  have hlt : |T' + rho.im| < delta := lt_of_not_ge hdistance
  have hmid : |(T + 1 / 2) - T'| ≤ 1 / 2 := by
   rw [abs_le]
   constructor <;> linarith [hT'.1, hT'.2]
  have hheight : |rho.im + (T + 1 / 2)| ≤ 1 := by
   have htri : |rho.im + (T + 1 / 2)| ≤
     |rho.im + T'| + |(T + 1 / 2) - T'| := by
    calc
     |rho.im + (T + 1 / 2)| =
       |(rho.im + T') + ((T + 1 / 2) - T')| := by ring_nf
     _ ≤ _ := abs_add_le _ _
   have hlt' : |rho.im + T'| < 1 / 2 := by
    have := hlt.trans_le hdeltaHalf
    simpa only [add_comm] using this
   linarith
  have hbad : -rho.im ∈ zB0 chi T :=
   (zcs0
    chi T hT hguard hzero).2 hheight
  exact (not_lt_of_ge (by
   simpa only [sub_neg_eq_add, delta, L] using hclear (-rho.im) hbad)) hlt
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Set
noncomputable section
theorem
  zeG0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  {x T U : ℝ} (N C : ℕ)
  (hx : 1 < x) (hT : 2 ≤ T) (hU : U ∈ Set.Icc T (T + 1))
  (hC : 2 ≤ C)
  (hclear : ∀ rho : ℂ,
   (rho ≠ 1 ∨ chi ≠ 1) →
    DirichletCharacter.LFunction chi rho = 0 →
     (1 / ((C : ℝ) * Real.log ((q : ℝ) * (T + 2))) ≤
       |U - rho.im|) ∧
     (1 / ((C : ℝ) * Real.log ((q : ℝ) * (T + 2))) ≤
       |U + rho.im|)) :
  zI0 chi
    (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) - U * Complex.I)
    (((1 + 1 / Real.log x : ℝ) : ℂ) + U * Complex.I) ⊆
   interior (Complex.Rectangle
    (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) - U * Complex.I)
    (((1 + 1 / Real.log x : ℝ) : ℂ) + U * Complex.I)) := by
 have hUpos : 0 < U := by linarith [hT, hU.1]
 have himEdges : -U ≤ U := by linarith
 have hlogx : 0 < Real.log x := Real.log_pos hx
 have hreEdges : -(N : ℝ) - 1 / 2 ≤ 1 + 1 / Real.log x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith [one_div_pos.mpr hlogx]
 have hq : (1 : ℝ) ≤ q := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
 have hscale : (1 : ℝ) < (q : ℝ) * (T + 2) := by
  have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hq
  nlinarith [mul_le_mul hq (show (4 : ℝ) ≤ T + 2 by linarith)
   (by norm_num : (0 : ℝ) ≤ 4) hq0]
 have hlogScale : 0 < Real.log ((q : ℝ) * (T + 2)) :=
  Real.log_pos hscale
 have hCreal : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
 have hdelta :
   0 < 1 / ((C : ℝ) * Real.log ((q : ℝ) * (T + 2))) :=
  one_div_pos.mpr (mul_pos hCreal hlogScale)
 intro rho hrho
 rw [zZ0] at hrho
 have hrect := hrho.1
 rw [Complex.Rectangle, Complex.mem_reProdIm] at hrect
 norm_num at hrect
 have hreEdges' : -(N : ℝ) - 1 / 2 ≤ 1 + (Real.log x)⁻¹ := by
  simpa only [one_div] using hreEdges
 rw [uIcc_of_le hreEdges', uIcc_of_le himEdges] at hrect
 have hrealNe : rho.re ≠ -(N : ℝ) - 1 / 2 ∧
   rho.re ≠ 1 + 1 / Real.log x := by
  rcases hrho.2 with hpole | hzero
  ·rcases hpole with ⟨_, rfl⟩
   constructor
   ·have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    norm_num
    linarith
   ·intro h
    have hinv : 0 < 1 / Real.log x := one_div_pos.mpr hlogx
    change (1 : ℝ) = 1 + 1 / Real.log x at h
    linarith
  ·have hvert := zbJ0
     chi x hx N rho.im
   constructor
   ·intro hre
    apply hvert.1
    have hrhoEq :
      (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + rho.im * I) = rho := by
     apply Complex.ext
     ·simpa using hre.symm
     ·simp
    rw [hrhoEq]
    exact hzero.2
   ·intro hre
    apply hvert.2
    have hrhoEq :
      (((1 + 1 / Real.log x : ℝ) : ℂ) + rho.im * I) = rho := by
     apply Complex.ext
     ·simpa using hre.symm
     ·simp
    rw [hrhoEq]
    exact hzero.2
 have himNe : rho.im ≠ -U ∧ rho.im ≠ U := by
  rcases hrho.2 with hpole | hzero
  ·rcases hpole with ⟨_, rfl⟩
   constructor <;> norm_num <;> linarith
  ·have hc := hclear rho hzero.1 hzero.2
   constructor
   ·intro him
    rw [him, add_neg_cancel, abs_zero] at hc
    linarith [hc.2]
   ·intro him
    rw [him, sub_self, abs_zero] at hc
    linarith [hc.1]
 have hright : rho.re ≤ 1 + 1 / Real.log x := by
  simpa only [one_div] using hrect.1.2
 have hcoordinates :
   rho.re ∈ Ioo (-(N : ℝ) - 1 / 2) (1 + 1 / Real.log x) ∧
    rho.im ∈ Ioo (-U) U := by
  exact ⟨⟨lt_of_le_of_ne hrect.1.1 hrealNe.1.symm,
    lt_of_le_of_ne hright hrealNe.2⟩,
   ⟨lt_of_le_of_ne hrect.2.1 himNe.1.symm,
    lt_of_le_of_ne hrect.2.2 himNe.2⟩⟩
 rw [Complex.Rectangle, Complex.interior_reProdIm]
 norm_num
 rw [uIcc_of_le hreEdges', uIcc_of_le himEdges,
  interior_Icc, interior_Icc, Complex.mem_reProdIm]
 simpa only [one_div] using hcoordinates
end
end BoundedGaps.Maynard
end
section
noncomputable section
open Set
namespace BoundedGaps.Maynard
noncomputable def zb0 (x : ℝ) (rho : ℂ) : ℂ :=
 dslope (fun s : ℂ => Complex.exp (s * (Real.log x : ℂ))) 0 rho
@[simp]
lemma zeH0 (x : ℝ) :
  zb0 x 0 = (Real.log x : ℂ) := by
 rw [zb0, dslope_same]
 rw [Complex.exp_eq_exp_ℂ]
 change deriv (fun s : ℂ => NormedSpace.exp (s • (Real.log x : ℂ))) 0 = _
 rw [(hasDerivAt_exp_smul_const (Real.log x : ℂ) (0 : ℂ)).deriv]
 simp
lemma zS0
  {x : ℝ} (hx : 0 < x) {rho : ℂ} (hrho : rho ≠ 0) :
  zb0 x rho =
   ((x : ℂ) ^ rho - 1) / rho := by
 rw [zb0, dslope_of_ne _ hrho]
 simp only [slope, sub_zero, vsub_eq_sub, smul_eq_mul]
 rw [zero_mul, Complex.exp_zero]
 rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')]
 rw [← Complex.ofReal_log hx.le, div_eq_mul_inv]
 ring_nf
lemma zO0 (x : ℝ) :
  Differentiable ℂ (zb0 x) := by
 rw [← differentiableOn_univ]
 exact (Complex.differentiableOn_dslope Filter.univ_mem).2 <| by
  rw [Complex.exp_eq_exp_ℂ]
  simpa only [smul_eq_mul] using
   (differentiable_exp_smul_const ℂ (Real.log x : ℂ)).differentiableOn
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Filter Set
open scoped Topology
private lemma zeI0
  {rho z : ℂ} {g : ℂ -> ℂ} (m : ℕ)
  (hz : z ≠ rho) (hg0 : g z ≠ 0) (hg : DifferentiableAt ℂ g z) :
  logDeriv (fun w : ℂ => (w - rho) ^ m * g w) z =
   (m : ℂ) / (z - rho) + logDeriv g z := by
 rw [logDeriv_mul (f := fun w : ℂ => (w - rho) ^ m) (g := g) z
  (pow_ne_zero m (sub_ne_zero.mpr hz)) hg0 (by fun_prop) hg]
 rw [show (fun w : ℂ => (w - rho) ^ m) =
  Function.comp (fun w => w ^ m) (fun w => w - rho) by rfl]
 rw [logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]
 simp only [deriv_sub_const, deriv_id'', mul_one]
lemma AnalyticAt.zeJ0
  {f : ℂ -> ℂ} {rho : ℂ} (hf : AnalyticAt ℂ f rho)
  (hfinite : analyticOrderAt f rho ≠ ⊤) :
  ∃ g : ℂ -> ℂ,
   AnalyticAt ℂ g rho ∧ g rho ≠ 0 ∧
   ∀ᶠ z in 𝓝[≠] rho,
    logDeriv f z =
     (analyticOrderNatAt f rho : ℂ) / (z - rho) + logDeriv g z := by
 obtain ⟨g, hg, hg0, hfactor⟩ := hf.analyticOrderAt_ne_top.mp hfinite
 have hfactor' :
   f =ᶠ[𝓝 rho] fun z =>
    (z - rho) ^ analyticOrderNatAt f rho * g z := by
  simpa [smul_eq_mul] using hfactor
 have hderiv := hfactor'.deriv
 have hg_ne : ∀ᶠ z in 𝓝 rho, g z ≠ 0 :=
  hg.continuousAt.eventually_ne hg0
 have hg_diff : ∀ᶠ z in 𝓝 rho, DifferentiableAt ℂ g z :=
  hg.eventually_analyticAt.mono fun _ h => h.differentiableAt
 refine ⟨g, hg, hg0, ?_⟩
 filter_upwards [hfactor'.filter_mono nhdsWithin_le_nhds,
  hderiv.filter_mono nhdsWithin_le_nhds,
  hg_ne.filter_mono nhdsWithin_le_nhds,
  hg_diff.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
  with z hvalue hderiv hgne hgdiff hz
 rw [logDeriv_apply, hderiv, hvalue, ← logDeriv_apply]
 exact zeI0 _ (by simpa using hz) hgne hgdiff
lemma AnalyticAt.zct0
  {f : ℂ -> ℂ} {rho : ℂ} (hf : AnalyticAt ℂ f rho)
  (hfinite : analyticOrderAt f rho ≠ ⊤) :
  Tendsto (fun z => (z - rho) * logDeriv f z) (𝓝[≠] rho)
   (𝓝 (analyticOrderNatAt f rho : ℂ)) := by
 obtain ⟨g, hg, hg0, hexpansion⟩ :=
  BoundedGaps.Maynard.AnalyticAt.zeJ0
   hf hfinite
 have hlog : ContinuousAt (logDeriv g) rho :=
  hg.deriv.continuousAt.div hg.continuousAt hg0
 have hsub : Tendsto (fun z : ℂ => z - rho) (𝓝[≠] rho) (𝓝 0) := by
  have h :=
   (show ContinuousAt (fun z : ℂ => z - rho) rho by fun_prop).tendsto
    |>.mono_left (show 𝓝[≠] rho ≤ 𝓝 rho from nhdsWithin_le_nhds)
  simpa using h
 have hrem :
   Tendsto (fun z => (z - rho) * logDeriv g z) (𝓝[≠] rho) (𝓝 0) := by
  simpa using hsub.mul (hlog.tendsto.mono_left nhdsWithin_le_nhds)
 apply Tendsto.congr'
  (hexpansion.and self_mem_nhdsWithin |>.mono fun z hz => by
   have hne : z - rho ≠ 0 := sub_ne_zero.mpr (by simpa using hz.2)
   rw [hz.1, mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ hne])
 simpa using tendsto_const_nhds.add hrem
private lemma analyticOnNhd_LFunction_of_nontrivial_m38
  {N : ℕ} [NeZero N] {chi : DirichletCharacter ℂ N} (hchi : chi ≠ 1) :
  AnalyticOnNhd ℂ (DirichletCharacter.LFunction chi) Set.univ :=
 fun z _ => (DirichletCharacter.differentiable_LFunction hchi).analyticAt z
private lemma analyticOrderAt_LFunction_ne_top_m38
  {N : ℕ} [NeZero N] {chi : DirichletCharacter ℂ N}
  (hchi : chi ≠ 1) (rho : ℂ) :
  analyticOrderAt (DirichletCharacter.LFunction chi) rho ≠ ⊤ := by
 rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero rho
  (fun z => analyticOnNhd_LFunction_of_nontrivial_m38 hchi z (Set.mem_univ z))]
 intro hzero
 have htwo : DirichletCharacter.LFunction chi (2 : ℂ) = 0 := by
  rw [hzero]
  rfl
 have htwo_ne : DirichletCharacter.LFunction chi (2 : ℂ) ≠ 0 := by
  rw [DirichletCharacter.LFunction_eq_LSeries chi (by norm_num)]
  exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re chi (by norm_num)
 exact htwo_ne htwo
lemma zeK0
  {N : ℕ} [NeZero N] {chi : DirichletCharacter ℂ N}
  (hchi : chi ≠ 1) (rho : ℂ) :
  Tendsto
   (fun z => (z - rho) *
    logDeriv (DirichletCharacter.LFunction chi) z)
   (𝓝[≠] rho)
   (𝓝 (analyticOrderNatAt
    (DirichletCharacter.LFunction chi) rho : ℂ)) :=
 BoundedGaps.Maynard.AnalyticAt.zct0
  ((DirichletCharacter.differentiable_LFunction hchi).analyticAt rho)
  (analyticOrderAt_LFunction_ne_top_m38 hchi rho)
end BoundedGaps.Maynard
end
end
section
noncomputable section
open Filter Set
open scoped Topology
namespace BoundedGaps.Maynard
noncomputable def za0
  {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
  (x : ℝ) (s : ℂ) : ℂ :=
 -logDeriv (DirichletCharacter.LFunction chi) s *
  zb0 x s
noncomputable def zT0
  {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
  (x : ℝ) (rho : ℂ) : ℂ :=
 -(analyticOrderNatAt (DirichletCharacter.LFunction chi) rho : ℂ) *
  zb0 x rho
@[simp]
lemma zeL0
  {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N) (x : ℝ) :
  zT0 chi x 0 =
   -(analyticOrderNatAt
     (DirichletCharacter.LFunction chi) 0 : ℂ) *
    (Real.log x : ℂ) := by
 simp [zT0]
lemma zeM0
  {N : ℕ} [NeZero N] {chi : DirichletCharacter ℂ N}
  (hchi : chi ≠ 1) (x : ℝ) (rho : ℂ) :
  Tendsto
   (fun s => (s - rho) * za0 chi x s)
   (𝓝[≠] rho)
   (𝓝 (zT0 chi x rho)) := by
 have hkernel : Tendsto
   (zb0 x) (𝓝[≠] rho)
   (𝓝 (zb0 x rho)) :=
  (zO0 x).continuous
   |>.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
 have hlimit :=
  (zeK0 hchi rho).neg.mul hkernel
 rw [zT0]
 exact hlimit.congr' (Filter.Eventually.of_forall fun s => by
  simp only [za0]
  ring)
lemma zbr0
  {N : ℕ} [NeZero N] {chi : DirichletCharacter ℂ N}
  (hchi : chi ≠ 1) (x : ℝ) {s : ℂ}
  (hs : DirichletCharacter.LFunction chi s ≠ 0) :
  DifferentiableAt ℂ (za0 chi x) s := by
 have hL : AnalyticAt ℂ (DirichletCharacter.LFunction chi) s :=
  (DirichletCharacter.differentiable_LFunction hchi).analyticAt s
 have hLog : AnalyticAt ℂ
   (logDeriv (DirichletCharacter.LFunction chi)) s := by
  change AnalyticAt ℂ
   (fun z => deriv (DirichletCharacter.LFunction chi) z /
    DirichletCharacter.LFunction chi z) s
  exact hL.deriv.div hL hs
 exact hLog.differentiableAt.neg.mul
  (zO0 x s)
end BoundedGaps.Maynard
end
end
section
noncomputable section
open Filter Set
open scoped Topology
namespace BoundedGaps.Maynard
noncomputable def zbk0
  (x : ℝ) : ℂ :=
 zb0 x 1
lemma zeN0
  {x : ℝ} (hx : 0 < x) :
  zbk0 x = (x : ℂ) - 1 := by
 simpa [zbk0] using
  (zS0
   hx (rho := (1 : ℂ)) one_ne_zero)
lemma zeO0
  {N : ℕ} [NeZero N] :
  Tendsto
   (fun s => (s - 1) *
    (-logDeriv (DirichletCharacter.LFunction
     (1 : DirichletCharacter ℂ N)) s))
   (nhdsWithin (1 : ℂ) {1}ᶜ)
   (𝓝 1) := by
 let L : ℂ → ℂ :=
  DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)
 let G : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ N
 have hGdiff : Differentiable ℂ G := by
  simpa [G] using DirichletCharacter.differentiable_LFunctionTrivChar₁ N
 have hGone : G 1 ≠ 0 := by
  simpa [G] using
   DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N
 have hGreg : Tendsto (fun s => logDeriv G s) (𝓝 (1 : ℂ))
   (𝓝 (logDeriv G 1)) := by
  have hderiv : Continuous (deriv G) :=
   hGdiff.contDiff.continuous_deriv le_rfl
  change Tendsto (deriv G / G) (𝓝 (1 : ℂ))
   (𝓝 ((deriv G / G) 1))
  exact (hderiv.continuousAt.div
   hGdiff.continuous.continuousAt hGone).tendsto
 have hGregNeg : Tendsto (fun s => -logDeriv G s) (𝓝 (1 : ℂ))
   (𝓝 (-logDeriv G 1)) :=
  hGreg.neg
 have hzero : Tendsto (fun s : ℂ => s - 1)
   (nhdsWithin (1 : ℂ) {1}ᶜ) (𝓝 0) := by
  have hid : Tendsto (fun s : ℂ => s)
    (nhdsWithin (1 : ℂ) {1}ᶜ) (𝓝 1) :=
   tendsto_id.mono_left nhdsWithin_le_nhds
  have hone : Tendsto (fun _ : ℂ => (1 : ℂ))
    (nhdsWithin (1 : ℂ) {1}ᶜ) (𝓝 1) :=
   tendsto_const_nhds
  simpa using hid.sub hone
 have hlimit : Tendsto
   (fun s => (s - 1) * (-logDeriv G s) + 1)
   (nhdsWithin (1 : ℂ) {1}ᶜ) (𝓝 1) := by
  simpa using
   (hzero.mul (hGregNeg.mono_left nhdsWithin_le_nhds)).add
    tendsto_const_nhds
 have hGne : ∀ᶠ s in 𝓝 (1 : ℂ), G s ≠ 0 :=
  hGdiff.continuous.continuousAt.eventually_ne hGone
 refine hlimit.congr' ?_
 filter_upwards [self_mem_nhdsWithin,
  hGne.filter_mono nhdsWithin_le_nhds] with s hs hGs
 have hsOne : s ≠ 1 := by simpa using hs
 have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hsOne
 have hregularized : G s = (s - 1) * L s := by
  dsimp only [G, L]
  rw [DirichletCharacter.LFunctionTrivChar₁,
   Function.update_of_ne hsOne]
 have hL : L s ≠ 0 := by
  intro hzeroL
  rw [hzeroL, mul_zero] at hregularized
  exact hGs hregularized
 have hderivRegularized :
   deriv G s = (s - 1) * deriv L s + L s := by
  simpa [G, L] using
   DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one N hsOne
 have hrelation :
   -logDeriv L s = -logDeriv G s + 1 / (s - 1) := by
  rw [logDeriv_apply, logDeriv_apply, hderivRegularized,
   hregularized]
  field_simp [hsub, hL]
  ring
 rw [hrelation]
 field_simp [hsub]
lemma zeP0
  {N : ℕ} [NeZero N] (x : ℝ) :
  Tendsto
   (fun s => (s - 1) *
    za0
     (1 : DirichletCharacter ℂ N) x s)
   (nhdsWithin (1 : ℂ) {1}ᶜ)
   (𝓝 (zbk0 x)) := by
 have hkernel : Tendsto
   (zb0 x)
   (nhdsWithin (1 : ℂ) {1}ᶜ)
   (𝓝 (zb0 x 1)) :=
  (zO0 x).continuous
   |>.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
 simpa [za0,
  zbk0, mul_assoc] using
  (zeO0
   (N := N)).mul hkernel
end BoundedGaps.Maynard
end
end
section
noncomputable section
open Filter Set
open scoped Topology
namespace BoundedGaps.Maynard
lemma zbs0
  {N : ℕ} [NeZero N] (x : ℝ) {s : ℂ} (hsOne : s ≠ 1)
  (hs : DirichletCharacter.LFunction
   (1 : DirichletCharacter ℂ N) s ≠ 0) :
  DifferentiableAt ℂ
   (za0
    (1 : DirichletCharacter ℂ N) x) s := by
 have hLDiff : DifferentiableOn ℂ
   (DirichletCharacter.LFunction
    (1 : DirichletCharacter ℂ N)) ({1}ᶜ : Set ℂ) := by
  intro z hz
  exact (DirichletCharacter.differentiableAt_LFunction
   (1 : DirichletCharacter ℂ N) z
    (.inl (by simpa using hz))).differentiableWithinAt
 have hL : AnalyticAt ℂ
   (DirichletCharacter.LFunction
    (1 : DirichletCharacter ℂ N)) s :=
  (hLDiff.analyticOnNhd isOpen_compl_singleton) s (by simpa)
 have hLog : AnalyticAt ℂ
   (logDeriv (DirichletCharacter.LFunction
    (1 : DirichletCharacter ℂ N))) s := by
  change AnalyticAt ℂ
   (fun z => deriv (DirichletCharacter.LFunction
     (1 : DirichletCharacter ℂ N)) z /
    DirichletCharacter.LFunction
     (1 : DirichletCharacter ℂ N) z) s
  exact hL.deriv.div hL hs
 exact hLog.differentiableAt.neg.mul
  (zO0 x s)
end BoundedGaps.Maynard
end
end
section
noncomputable section
open Filter Set
open scoped Topology
namespace BoundedGaps.Maynard
lemma zeQ0
  {N : ℕ} [NeZero N] (x : ℝ) (rho : ℂ) (hrho : rho ≠ 1) :
  Tendsto
   (fun s => (s - rho) *
    za0
     (1 : DirichletCharacter ℂ N) x s)
   (𝓝[≠] rho)
   (𝓝 (zT0
    (1 : DirichletCharacter ℂ N) x rho)) := by
 let L : ℂ → ℂ :=
  DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)
 have hL : AnalyticOnNhd ℂ L ({1}ᶜ : Set ℂ) := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_)
   isOpen_compl_singleton
  exact (DirichletCharacter.differentiableAt_LFunction
   (1 : DirichletCharacter ℂ N) z
    (.inl (by simpa using hz))).differentiableWithinAt
 have htwoMem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
 have hrhoMem : rho ∈ ({1}ᶜ : Set ℂ) := by simpa
 have htwo : L (2 : ℂ) ≠ 0 := by
  dsimp only [L]
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re
   (1 : DirichletCharacter ℂ N) (.inr (by norm_num)) (by norm_num)
 have htwoFinite : analyticOrderAt L (2 : ℂ) ≠ ⊤ := by
  rw [(hL 2 htwoMem).analyticOrderAt_eq_zero.mpr htwo]
  exact WithTop.zero_ne_top
 have hfinite : analyticOrderAt L rho ≠ ⊤ :=
  hL.analyticOrderAt_ne_top_of_isPreconnected
   (isConnected_compl_singleton_of_one_lt_rank
    (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 1).isPreconnected
   htwoMem hrhoMem htwoFinite
 have hlog : Tendsto
   (fun s => (s - rho) * logDeriv L s)
   (𝓝[≠] rho)
   (𝓝 (analyticOrderNatAt L rho : ℂ)) :=
  BoundedGaps.Maynard.AnalyticAt.zct0
   (hL rho hrhoMem) hfinite
 have hkernel : Tendsto
   (zb0 x) (𝓝[≠] rho)
   (𝓝 (zb0 x rho)) :=
  (zO0 x).continuous
   |>.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
 have hlimit := hlog.neg.mul hkernel
 rw [zT0]
 exact hlimit.congr' (Filter.Eventually.of_forall fun s => by
  dsimp only [L]
  simp only [za0]
  ring)
end BoundedGaps.Maynard
end
end
section
namespace BoundedGaps.Maynard
open Complex Metric Set
open scoped Topology
noncomputable section
noncomputable def zt0
  {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
  (x : ℝ) (rho : ℂ) : ℂ := by
 classical
 exact if chi = 1 ∧ rho = 1 then
   zbk0 x
  else
   zT0 chi x rho
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Metric Set
open scoped BigOperators Topology
noncomputable section
noncomputable def zy0
  {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
  (z w : ℂ) : Finset ℂ :=
 (zdb0 chi z w).toFinset
@[simp]
lemma zbe0
  {N : ℕ} [NeZero N] {chi : DirichletCharacter ℂ N}
  {z w rho : ℂ} :
  rho ∈ zy0 chi z w ↔
   rho ∈ zI0 chi z w := by
 simp [zy0]
end
end BoundedGaps.Maynard
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Complex Filter
open scoped Topology
private local instance conductorNeZero_m46
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) :
  NeZero chi.conductor :=
 ⟨chi.conductor_ne_zero⟩
private lemma primitiveCharacter_ne_one_of_ne_one_m46
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  (hchi : chi ≠ 1) :
  chi.primitiveCharacter ≠ 1 := by
 intro hpsi
 apply hchi
 rw [← chi.changeLevel_primitiveCharacter]
 exact (DirichletCharacter.changeLevel_eq_one_iff
  chi.conductor_dvd_level).2 hpsi
private lemma norm_character_mul_cpow_lt_one_m46
  {d : ℕ} (psi : DirichletCharacter ℂ d)
  (p : ℕ) (hp : p.Prime) (s : ℂ) (hs : 0 < s.re) :
  ‖psi p * (p : ℂ) ^ (-s)‖ < 1 := by
 have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
 rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
 calc
  ‖psi p‖ * (p : ℝ) ^ (-s.re) ≤
    1 * (p : ℝ) ^ (-s.re) :=
   mul_le_mul_of_nonneg_right (psi.norm_le_one p)
    (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  _ < 1 := by
   simpa using
    Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hs)
private lemma inducingEulerFactor_ne_zero_of_re_pos_m46
  {d : ℕ} (psi : DirichletCharacter ℂ d)
  (p : ℕ) (hp : p.Prime) (s : ℂ) (hs : 0 < s.re) :
  (1 : ℂ) - psi p * (p : ℂ) ^ (-s) ≠ 0 := by
 intro hzero
 have hw : psi p * (p : ℂ) ^ (-s) = 1 :=
  (sub_eq_zero.mp hzero).symm
 have hnorm := norm_character_mul_cpow_lt_one_m46 psi p hp s hs
 rw [hw, norm_one] at hnorm
 exact (lt_irrefl 1) hnorm
private lemma differentiableAt_inducingEulerFactor_m46
  {d : ℕ} (psi : DirichletCharacter ℂ d)
  (p : ℕ) (hp : p.Prime) (s : ℂ) :
  DifferentiableAt ℂ
   (fun z : ℂ => 1 - psi p * (p : ℂ) ^ (-z)) s :=
 ((hasDerivAt_const s (1 : ℂ)).sub
  (((hasDerivAt_neg' s).const_cpow
   (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))).const_mul
    (psi p))).differentiableAt
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Complex Filter Set
open scoped BigOperators Topology
private local instance conductorNeZero_m47
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) :
  NeZero chi.conductor :=
 ⟨chi.conductor_ne_zero⟩
private lemma primitiveCharacter_ne_one_of_ne_one_m47
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  (hchi : chi ≠ 1) :
  chi.primitiveCharacter ≠ 1 := by
 intro hpsi
 apply hchi
 rw [← chi.changeLevel_primitiveCharacter]
 exact (DirichletCharacter.changeLevel_eq_one_iff
  chi.conductor_dvd_level).2 hpsi
def zK0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (rho : ℂ) : Prop :=
 DirichletCharacter.LFunction chi rho = 0 ∧
  0 < rho.re ∧ rho.re < 1
lemma zeR0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (rho : ℂ) :
  zK0 chi rho ↔
   zK0 chi.primitiveCharacter rho := by
 by_cases hrhoOne : rho = 1
 ·subst rho
  simp [zK0]
 ·constructor
  ·rintro ⟨hzero, hre0, hre1⟩
   have hfactor :=
    zba0 chi
     (.inr hrhoOne)
   rw [hfactor] at hzero
   exact ⟨(mul_eq_zero.mp hzero).resolve_right
    (zbm0 chi hre0), hre0, hre1⟩
  ·rintro ⟨hzero, hre0, hre1⟩
   refine ⟨?_, hre0, hre1⟩
   rw [zba0 chi
    (.inr hrhoOne), hzero, zero_mul]
theorem
  zeS0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) {rho : ℂ}
  (hguard : chi ≠ 1 ∨ rho ≠ 1) (hrho : 0 < rho.re) :
  analyticOrderNatAt (DirichletCharacter.LFunction chi) rho =
   analyticOrderNatAt
    (DirichletCharacter.LFunction chi.primitiveCharacter) rho := by
 let P : ℂ → ℂ := zc0 chi
 have heq : DirichletCharacter.LFunction chi =ᶠ[𝓝 rho]
   fun z => DirichletCharacter.LFunction chi.primitiveCharacter z * P z := by
  rcases hguard with hchi | hrhoOne
  ·exact Eventually.of_forall fun z => by
    simpa [P] using
     zba0 chi
      (.inl hchi)
  ·filter_upwards [eventually_ne_nhds hrhoOne] with z hz
   simpa [P] using
    zba0 chi
     (.inr hz)
 have hprimitiveGuard : rho ≠ 1 ∨ chi.primitiveCharacter ≠ 1 := by
  rcases hguard with hchi | hrhoOne
  ·exact .inr (primitiveCharacter_ne_one_of_ne_one_m47 chi hchi)
  ·exact .inl hrhoOne
 have hprimitive : AnalyticAt ℂ
   (DirichletCharacter.LFunction chi.primitiveCharacter) rho := by
  rcases hprimitiveGuard with hrhoOne | hpsi
  ·have hdiff : DifferentiableOn ℂ
     (DirichletCharacter.LFunction chi.primitiveCharacter) ({1}ᶜ : Set ℂ) := by
    intro z hz
    exact (DirichletCharacter.differentiableAt_LFunction
     chi.primitiveCharacter z (.inl (by simpa using hz))).differentiableWithinAt
   exact hdiff.analyticAt
    (isOpen_compl_singleton.mem_nhds (by simpa using hrhoOne))
  ·exact (DirichletCharacter.differentiable_LFunction hpsi).analyticAt rho
 have hP : AnalyticAt ℂ P rho := by
  simpa [P] using (zQ0 chi).analyticAt rho
 have hPne : P rho ≠ 0 := by
  simpa [P] using zbm0 chi hrho
 have horder :
   analyticOrderAt (DirichletCharacter.LFunction chi) rho =
    analyticOrderAt
     (DirichletCharacter.LFunction chi.primitiveCharacter) rho := by
  calc
   analyticOrderAt (DirichletCharacter.LFunction chi) rho =
     analyticOrderAt
      (fun z =>
       DirichletCharacter.LFunction chi.primitiveCharacter z * P z)
       rho :=
    analyticOrderAt_congr heq
   _ = analyticOrderAt
      (DirichletCharacter.LFunction chi.primitiveCharacter) rho +
     analyticOrderAt P rho :=
    analyticOrderAt_mul hprimitive hP
   _ = analyticOrderAt
      (DirichletCharacter.LFunction chi.primitiveCharacter) rho := by
    rw [hP.analyticOrderAt_eq_zero.mpr hPne, add_zero]
 exact congrArg ENat.toNat horder
noncomputable def zC0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (T : ℝ) : Finset ℂ := by
 classical
 exact (zy0 chi
  ((0 : ℂ) - |T| * I) ((1 : ℂ) + |T| * I)).filter
   (zK0 chi)
@[simp]
lemma zG0
  {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
  {T : ℝ} {rho : ℂ} :
  rho ∈ zC0 chi T ↔
   zK0 chi rho ∧
    |rho.im| ≤ |T| := by
 classical
 rw [zC0, Finset.mem_filter,
  zbe0,
  zZ0]
 constructor
 ·rintro ⟨⟨hrect, _⟩, hzero⟩
  rw [Complex.Rectangle, Complex.mem_reProdIm] at hrect
  norm_num at hrect
  exact ⟨hzero, (abs_le.mpr hrect.2)⟩
 ·rintro ⟨hzero, hheight⟩
  have hrhoOne : rho ≠ 1 := by
   intro hrho
   have hre := congrArg Complex.re hrho
   simp only [one_re] at hre
   exact (lt_irrefl 1) (hre ▸ hzero.2.2)
  refine ⟨⟨?_, Or.inr ⟨Or.inl hrhoOne, hzero.1⟩⟩, hzero⟩
  rw [Complex.Rectangle, Complex.mem_reProdIm]
  norm_num
  exact ⟨⟨hzero.2.1.le, hzero.2.2.le⟩, abs_le.mp hheight⟩
lemma zeT0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (T : ℝ) :
  zC0 chi T =
   zC0 chi.primitiveCharacter T := by
 classical
 ext rho
 rw [zG0,
  zG0,
  zeR0]
noncomputable def zh0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (x T : ℝ) : ℂ :=
 ∑ rho ∈ zC0 chi T,
  (analyticOrderNatAt
   (DirichletCharacter.LFunction chi) rho : ℂ) *
    zb0 x rho
lemma zeU0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (x T : ℝ) :
  zh0 chi x T =
   zh0 chi.primitiveCharacter x T := by
 classical
 rw [zh0,
  zh0,
  zeT0 chi T]
 apply Finset.sum_congr rfl
 intro rho hrho
 have hzero :=
  (zG0.mp hrho).1
 have hrhoOne : rho ≠ 1 := by
  intro hrho
  have hre := congrArg Complex.re hrho
  simp only [one_re] at hre
  exact (lt_irrefl 1) (hre ▸ hzero.2.2)
 rw [zeS0
  chi (.inr hrhoOne) hzero.2.1]
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Complex Filter Set
open scoped Topology
private lemma zcu0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  {rho : ℂ} (hright : rho.re ≤ 0)
  (hzero : DirichletCharacter.LFunction chi rho = 0) :
  DirichletCharacter.gammaFactor chi rho = 0 := by
 by_contra hgamma
 have hrelationGuard : rho ≠ 0 ∨ q ≠ 1 := by
  by_cases hrho : rho = 0
  ·right
   intro hq
   subst q
   rw [hrho, DirichletCharacter.LFunction_modOne_eq,
    riemannZeta_zero] at hzero
   norm_num at hzero
  ·exact .inl hrho
 have hcompleted :
   DirichletCharacter.completedLFunction chi rho = 0 := by
  have hquot := DirichletCharacter.LFunction_eq_completed_div_gammaFactor
   chi rho hrelationGuard
  rw [hzero] at hquot
  exact (div_eq_zero_iff.mp hquot.symm).resolve_right hgamma
 have hqzero : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
 have hbase : (q : ℂ) ^ ((1 - rho) - 1 / 2) ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl hqzero)
 have hroot : DirichletCharacter.rootNumber chi ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [zbb0 chi hchi]
  exact one_ne_zero
 have hfun := hchi.completedLFunction_one_sub (1 - rho)
 have hreflectedCompleted :
   DirichletCharacter.completedLFunction chi⁻¹ (1 - rho) = 0 := by
  rw [show 1 - (1 - rho) = rho by ring, hcompleted] at hfun
  exact (mul_eq_zero.mp hfun.symm).resolve_left (mul_ne_zero hbase hroot)
 have hrhoOne : rho ≠ 1 := by
  intro hrho
  have hre := congrArg Complex.re hrho
  norm_num at hre
  linarith
 have hreflectedL :
   DirichletCharacter.LFunction chi⁻¹ (1 - rho) = 0 := by
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi⁻¹
   (1 - rho) (.inl (sub_ne_zero.mpr (Ne.symm hrhoOne))),
   hreflectedCompleted, zero_div]
 have hreflectedGuard : chi⁻¹ ≠ 1 ∨ (1 - rho) ≠ 1 := by
  by_cases hrho : rho = 0
  ·left
   apply inv_ne_one.mpr
   have hq : 1 < q := by
    have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hqne : q ≠ 1 := hrelationGuard.resolve_left (not_ne_iff.mpr hrho)
    omega
   exact zz0 hq chi hchi
  ·right
   intro h
   apply hrho
   linear_combination -h
 exact (chi⁻¹).LFunction_ne_zero_of_one_le_re hreflectedGuard
  (by simp; linarith) hreflectedL
theorem
  zbf0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  (t : ℝ) {rho : ℂ}
  (hzero : DirichletCharacter.LFunction chi rho = 0) :
  (1 / 2 : ℝ) ≤
   ‖(((-1 / 2 : ℝ) : ℂ) + t * Complex.I) - rho‖ := by
 by_contra hsep
 rw [not_le] at hsep
 let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + t * I
 have hreNorm : |(-1 / 2 : ℝ) - rho.re| ≤ ‖s - rho‖ := by
  have h := Complex.abs_re_le_norm (s - rho)
  simpa [s] using h
 have hreAbs : |(-1 / 2 : ℝ) - rho.re| < 1 / 2 :=
  hreNorm.trans_lt (by simpa [s] using hsep)
 rw [abs_lt] at hreAbs
 have hrhoLower : (-1 : ℝ) < rho.re := by linarith [hreAbs.1]
 have hrhoUpper : rho.re < 0 := by linarith [hreAbs.2]
 have hgamma := zcu0
  chi hchi hrhoUpper.le hzero
 rcases chi.even_or_odd with heven | hodd
 ·rw [heven.gammaFactor_def, Gammaℝ_eq_zero_iff] at hgamma
  obtain ⟨n, hn⟩ := hgamma
  have hre := congrArg Complex.re hn
  norm_num at hre
  have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  by_cases hnzero : n = 0
  ·subst n
   norm_num at hre
   linarith
  ·have hnOne : (1 : ℝ) ≤ n := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hnzero
   linarith
 ·rw [hodd.gammaFactor_def, Gammaℝ_eq_zero_iff] at hgamma
  obtain ⟨n, hn⟩ := hgamma
  have hre := congrArg Complex.re hn
  norm_num at hre
  have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith
theorem
  zcv0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  {rho : ℂ} (hleft : -(1 / 2 : ℝ) < rho.re)
  (hright : rho.re ≤ 0) :
  DirichletCharacter.LFunction chi rho = 0 ↔
   rho = 0 ∧ chi ≠ 1 ∧ chi.Even := by
 constructor
 ·intro hzero
  have hgamma := zcu0
   chi hchi hright hzero
  rcases chi.even_or_odd with heven | hodd
  ·have hrho : rho = 0 := by
    rw [heven.gammaFactor_def, Gammaℝ_eq_zero_iff] at hgamma
    obtain ⟨n, hn⟩ := hgamma
    by_cases hnzero : n = 0
    ·subst n
     simpa using hn
    ·have hnOne : (1 : ℝ) ≤ n := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hnzero)
     have hre := congrArg Complex.re hn
     norm_num at hre
     have hrhoLe : rho.re ≤ -2 := by
      rw [hre]
      linarith [hnOne]
     linarith
   refine ⟨hrho, ?_, heven⟩
   intro hchiOne
   have hconductorOne : chi.conductor = 1 :=
    DirichletCharacter.eq_one_iff_conductor_eq_one.mp hchiOne
   have hconductorLevel : chi.conductor = q := hchi
   have hq : q = 1 := hconductorLevel.symm.trans hconductorOne
   subst q
   rw [hrho, DirichletCharacter.LFunction_modOne_eq,
    riemannZeta_zero] at hzero
   norm_num at hzero
  ·rw [hodd.gammaFactor_def, Gammaℝ_eq_zero_iff] at hgamma
   obtain ⟨n, hn⟩ := hgamma
   have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
   have hre := congrArg Complex.re hn
   norm_num at hre
   linarith
 ·rintro ⟨rfl, hchi, heven⟩
  have hq : q ≠ 1 := fun hq => hchi (chi.level_one' hq)
  change ZMod.LFunction chi 0 = 0
  rw [ZMod.LFunction_apply_zero_of_even heven.to_fun, chi.map_zero' hq,
   neg_zero, zero_div]
lemma zeV0
  {q : ℕ} [NeZero q] (hq : 1 < q)
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  (heven : chi.Even) :
  analyticOrderNatAt (DirichletCharacter.LFunction chi) 0 = 1 := by
 let L : ℂ → ℂ := DirichletCharacter.LFunction chi
 let A : ℂ → ℂ := fun s =>
  (q : ℂ) ^ ((1 - s) - 1 / 2) *
   DirichletCharacter.rootNumber chi *
    DirichletCharacter.completedLFunction chi⁻¹ (1 - s)
 have hqne : q ≠ 1 := Nat.ne_of_gt hq
 have hchiNe : chi ≠ 1 := zz0 hq chi hchi
 have hinvNe : chi⁻¹ ≠ 1 := inv_ne_one.mpr hchiNe
 have hqzero : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
 have hroot : DirichletCharacter.rootNumber chi ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [zbb0 chi hchi]
  exact one_ne_zero
 have hcompletedOne :
   DirichletCharacter.completedLFunction chi⁻¹ 1 ≠ 0 := by
  intro hzero
  have hrelation :=
   DirichletCharacter.LFunction_eq_completed_div_gammaFactor
    chi⁻¹ 1 (.inr hqne)
  rw [hzero, zero_div] at hrelation
  exact (DirichletCharacter.LFunction_apply_one_ne_zero hinvNe) hrelation
 have hAZero : A 0 ≠ 0 := by
  dsimp only [A]
  simpa using
   (mul_ne_zero
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hqzero)) hroot)
    hcompletedOne)
 have hAContinuous : ContinuousAt A 0 := by
  have hpow : ContinuousAt
    (fun s : ℂ => (q : ℂ) ^ ((1 - s) - 1 / 2)) 0 :=
   (by
    change ContinuousAt
     ((fun z : ℂ => (q : ℂ) ^ z) ∘
      (fun s : ℂ => (1 - s) - 1 / 2)) 0
    exact (continuousAt_const_cpow hqzero).comp (by fun_prop))
  have hcompleted : ContinuousAt
    (fun s : ℂ =>
     DirichletCharacter.completedLFunction chi⁻¹ (1 - s)) 0 :=
   (by
    change ContinuousAt
     (DirichletCharacter.completedLFunction chi⁻¹ ∘
      (fun s : ℂ => 1 - s)) 0
    exact
     ((DirichletCharacter.differentiable_completedLFunction hinvNe).continuous
      |>.continuousAt).comp (by fun_prop))
  exact (hpow.mul continuousAt_const).mul hcompleted
 have hLZero : L 0 = 0 := by
  change ZMod.LFunction chi 0 = 0
  rw [ZMod.LFunction_apply_zero_of_even heven.to_fun, chi.map_zero' hqne,
   neg_zero, zero_div]
 have hratio : Tendsto (fun s => A s / (s * Gammaℝ s))
   (nhdsWithin 0 {0}ᶜ) (nhds (A 0 / 2)) :=
  (hAContinuous.tendsto.mono_left nhdsWithin_le_nhds).div
   Gammaℝ_residue_zero two_ne_zero
 have hslope : Tendsto
   (fun t : ℂ => t⁻¹ • (L (0 + t) - L 0))
   (nhdsWithin 0 {0}ᶜ) (nhds (A 0 / 2)) := by
  apply hratio.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htZero : t ≠ 0 := by simpa using ht
  have hcompleted :
    DirichletCharacter.completedLFunction chi t = A t := by
   have hfun := hchi.completedLFunction_one_sub (1 - t)
   rw [show 1 - (1 - t) = t by ring] at hfun
   simpa only [A] using hfun
  rw [zero_add, hLZero, sub_zero, smul_eq_mul]
  change A t / (t * Gammaℝ t) = t⁻¹ * L t
  rw [show L t = DirichletCharacter.LFunction chi t by rfl,
   DirichletCharacter.LFunction_eq_completed_div_gammaFactor
    chi t (.inr hqne), heven.gammaFactor_def, hcompleted]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
 have hderiv : HasDerivAt L (A 0 / 2) 0 :=
  hasDerivAt_iff_tendsto_slope_zero.mpr hslope
 have hLAnalytic : AnalyticAt ℂ L 0 :=
  (DirichletCharacter.differentiable_LFunction hchiNe).analyticAt 0
 have horder : analyticOrderAt L 0 = 1 :=
  hLAnalytic.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hLZero (by
   rw [hderiv.deriv]
   exact div_ne_zero hAZero two_ne_zero)
 change (analyticOrderAt L 0).toNat = 1
 rw [horder]
 rfl
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Complex Set
open scoped BigOperators
noncomputable local instance zhy0
  (p : Prop) : Decidable p :=
 Classical.propDecidable p
noncomputable def zU0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  (x T : ℝ) : Finset ℂ :=
 zy0 chi
  ((-(1 / 2 : ℝ) : ℂ) - |T| * Complex.I)
  (((1 + 1 / Real.log x : ℝ) : ℂ) + |T| * Complex.I)
theorem
  zeW0
  {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
  (hchi : chi.IsPrimitive) {x T : ℝ} (hx : 1 < x) {rho : ℂ} :
  rho ∈ zU0
    chi x T ↔
   (chi = 1 ∧ rho = 1) ∨
    (zK0 chi rho ∧
     |rho.im| ≤ |T|) ∨
    (rho = 0 ∧ chi ≠ 1 ∧ chi.Even) := by
 classical
 rw [zU0,
  zbe0,
  zZ0]
 have hlog : 0 < Real.log x := Real.log_pos hx
 have hright : 1 < 1 + 1 / Real.log x := by
  linarith [one_div_pos.mpr hlog]
 have hright' : 1 < 1 + (Real.log x)⁻¹ := by
  simpa [one_div] using hright
 have hedges : -(1 / 2 : ℝ) < 1 + 1 / Real.log x := by
  linarith
 have hedges' : -(1 / 2 : ℝ) ≤ 1 + (Real.log x)⁻¹ := by
  simpa [one_div] using hedges.le
 constructor
 ·rintro ⟨hrect, hpole | hzero⟩
  ·exact .inl hpole
  rw [Complex.Rectangle, Complex.mem_reProdIm] at hrect
  norm_num at hrect
  rw [uIcc_of_le hedges'] at hrect
  have hheight : |rho.im| ≤ |T| := abs_le.mpr hrect.2
  by_cases hre : 0 < rho.re
  ·have hreOne : rho.re < 1 := by
    by_contra hnot
    have hone : 1 ≤ rho.re := le_of_not_gt hnot
    have hguard : chi ≠ 1 ∨ rho ≠ 1 := hzero.1.symm
    exact (chi.LFunction_ne_zero_of_one_le_re hguard hone) hzero.2
   exact .inr (.inl ⟨⟨hzero.2, hre, hreOne⟩, hheight⟩)
  ·have hreNonpos : rho.re ≤ 0 := le_of_not_gt hre
   have hleft : -(1 / 2 : ℝ) < rho.re := by
    rcases hrect.1.1.lt_or_eq with hlt | heq
    ·exact hlt
    ·exfalso
     have hboundary :=
      (zbJ0
       chi x hx 0 rho.im).1
     apply hboundary
     have hrhoEq :
       (((-((0 : ℕ) : ℝ) - 1 / 2 : ℝ) : ℂ) +
        rho.im * I) = rho := by
      apply Complex.ext
      ·simpa using heq
      ·simp
     rw [hrhoEq]
     exact hzero.2
   exact .inr (.inr
    ((zcv0
     chi hchi hleft hreNonpos).mp hzero.2))
 ·intro hrhs
  rw [Complex.Rectangle, Complex.mem_reProdIm]
  norm_num
  rw [uIcc_of_le hedges']
  rcases hrhs with hpole | hnontriv | horigin
  ·rcases hpole with ⟨rfl, rfl⟩
   exact ⟨⟨⟨by norm_num, hright'.le⟩, by simp⟩, .inl ⟨rfl, rfl⟩⟩
  ·rcases hnontriv with ⟨⟨hzero, hre0, hre1⟩, hheight⟩
   have hrhoOne : rho ≠ 1 := by
    intro hrho
    have hre := congrArg Complex.re hrho
    norm_num at hre
    linarith
   exact ⟨⟨⟨by linarith, by linarith⟩, abs_le.mp hheight⟩,
    .inr ⟨.inl hrhoOne, hzero⟩⟩
  ·rcases horigin with ⟨rfl, hchiNe, heven⟩
   have hzero :=
    (zcv0
     chi hchi (by norm_num) (by norm_num)).mpr
      ⟨rfl, hchiNe, heven⟩
   exact ⟨⟨⟨by norm_num, by
    simpa using (show (0 : ℝ) ≤ 1 by norm_num).trans hright'.le⟩, by simp⟩,
    .inr ⟨.inr hchiNe, hzero⟩⟩
theorem
  zeX0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  (hchi : chi.IsPrimitive) (x T : ℝ) (hx : 1 < x) :
  zU0 chi x T =
   ((if chi = 1 then {1} else ∅) ∪
    zC0 chi T) ∪
   (if chi ≠ 1 ∧ chi.Even then {0} else ∅) := by
 classical
 ext rho
 rw [zeW0
  hchi hx]
 simp only [Finset.mem_union,
  zG0]
 by_cases hchiOne : chi = 1
 ·subst chi
  simp
 ·by_cases heven : chi.Even
  ·simp [hchiOne, heven, and_comm]
  ·simp [hchiOne, heven]
private lemma zbE0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) (x T : ℝ) :
  (∑ rho ∈ zC0 chi T,
   zt0 chi x rho) =
    -zh0 chi x T := by
 classical
 rw [zh0, ← Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl
 intro rho hrho
 have hzero :=
  (zG0.mp hrho).1
 have hrhoOne : rho ≠ 1 := by
  intro hrho
  have hre := congrArg Complex.re hrho
  norm_num at hre
  linarith [hzero.2.2]
 simp [zt0, hrhoOne,
  zT0]
theorem
  zeY0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  (hchi : chi.IsPrimitive) (x T : ℝ) (hx : 1 < x) :
  (∑ rho ∈
    zU0 chi x T,
   zt0 chi x rho) =
   (if chi = 1 then (x : ℂ) - 1 else 0) -
    zh0 chi x T -
     (if chi ≠ 1 ∧ chi.Even then (Real.log x : ℂ) else 0) := by
 classical
 rw [zeX0
  chi hchi x T hx]
 by_cases hchiOne : chi = 1
 ·subst chi
  have horigin : ¬((1 : DirichletCharacter ℂ q) ≠ 1 ∧
    (1 : DirichletCharacter ℂ q).Even) := fun h => h.1 rfl
  have hdisjoint : Disjoint ({1} : Finset ℂ)
    (zC0
     (1 : DirichletCharacter ℂ q) T) := by
   rw [Finset.disjoint_left]
   intro rho hrhoOne hrho
   simp only [Finset.mem_singleton] at hrhoOne
   subst rho
   have hzero :=
    (zG0.mp hrho).1
   norm_num [zK0] at hzero
  simp only [if_true, if_neg horigin, Finset.union_empty]
  rw [Finset.sum_union hdisjoint,
   zbE0]
  rw [Finset.sum_singleton,
   zt0,
   if_pos ⟨rfl, rfl⟩,
   zeN0
    (x := x) (zero_lt_one.trans hx)]
  ring
 ·by_cases heven : chi.Even
  ·have hq : 1 < q := by
    have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hqne : q ≠ 1 := fun hq => hchiOne (chi.level_one' hq)
    omega
   have hdisjoint : Disjoint
     (zC0 chi T)
     ({0} : Finset ℂ) := by
    rw [Finset.disjoint_left]
    intro rho hrho hrhoZero
    simp only [Finset.mem_singleton] at hrhoZero
    subst rho
    have hzero :=
     (zG0.mp hrho).1
    norm_num [zK0] at hzero
   have horigin : chi ≠ 1 ∧ chi.Even := ⟨hchiOne, heven⟩
   simp only [if_neg hchiOne, if_pos horigin, Finset.empty_union]
   rw [Finset.sum_union hdisjoint,
    zbE0]
   rw [Finset.sum_singleton,
    zt0,
    if_neg (by simp [hchiOne]),
    zeL0,
    zeV0
     hq chi hchi heven]
   norm_num
   ring
  ·have horigin : ¬(chi ≠ 1 ∧ chi.Even) := fun h => heven h.2
   simp only [if_neg hchiOne, if_neg horigin, Finset.empty_union,
    Finset.union_empty]
   simpa using
    (zbE0 chi x T)
end BoundedGaps.Maynard
end
end
section
namespace BoundedGaps.Maynard
open Complex Metric Set
noncomputable section
theorem
  zeZ0
  {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
  (x : ℝ) {z w s : ℂ} (hsRect : s ∈ Complex.Rectangle z w)
  (hsNot :
   s ∉ zI0 chi z w) :
  DifferentiableAt ℂ (za0 chi x) s := by
 by_cases hchi : chi = 1
 ·subst chi
  have hsOne : s ≠ 1 := by
   intro hs
   apply hsNot
   exact
    zZ0.mpr
     ⟨hsRect, Or.inl ⟨rfl, hs⟩⟩
  have hsL : DirichletCharacter.LFunction
    (1 : DirichletCharacter ℂ N) s ≠ 0 := by
   intro hsZero
   apply hsNot
   exact
    zZ0.mpr
     ⟨hsRect, Or.inr ⟨Or.inl hsOne, hsZero⟩⟩
  exact
   zbs0
    x hsOne hsL
 ·have hsL : DirichletCharacter.LFunction chi s ≠ 0 := by
   intro hsZero
   apply hsNot
   exact
    zZ0.mpr
     ⟨hsRect, Or.inr ⟨Or.inr hchi, hsZero⟩⟩
  exact
   zbr0
    hchi x hsL
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Asymptotics Complex Filter Function Set
open scoped BigOperators Topology
noncomputable section
private noncomputable def zW0
  (P : Finset ℂ) (c : ℂ → ℂ) (s : ℂ) : ℂ :=
 ∑ rho ∈ P, c rho / (s - rho)
private noncomputable def zL0
  (P : Finset ℂ) (g : ℂ → ℂ) (s : ℂ) : ℂ :=
 if s ∈ P then limUnder (𝓝[≠] s) g else g s
private lemma zfa0
  {g : ℂ → ℂ} {rho : ℂ}
  (h : Tendsto (fun s => (s - rho) * g s) (𝓝[≠] rho) (𝓝 0)) :
  (fun s => g s - g rho) =o[𝓝[≠] rho] fun s => (s - rho)⁻¹ := by
 have hsub : Tendsto (fun s => (s - rho) * (g s - g rho))
   (𝓝[≠] rho) (𝓝 0) := by
  have hzero : Tendsto (fun s : ℂ => s - rho) (𝓝[≠] rho) (𝓝 0) := by
   have hfull : Tendsto (fun s : ℂ => s - rho) (𝓝 rho) (𝓝 (rho - rho)) :=
    (continuousAt_id.sub
     (continuousAt_const : ContinuousAt (fun _ : ℂ => rho) rho)).tendsto
   simpa using hfull.mono_left nhdsWithin_le_nhds
  have hconst : Tendsto (fun s : ℂ => (s - rho) * g rho)
    (𝓝[≠] rho) (𝓝 0) := by
   simpa using hzero.mul tendsto_const_nhds
  simpa only [mul_sub, sub_zero] using h.sub hconst
 apply Asymptotics.isLittleO_of_tendsto'
 ·filter_upwards [self_mem_nhdsWithin] with s hs
  intro hinv
  have hsrho : s - rho ≠ 0 := sub_ne_zero.mpr (by simpa using hs)
  exact (inv_ne_zero hsrho hinv).elim
 ·simpa only [div_eq_mul_inv, inv_inv, mul_comm] using hsub
private lemma zfb0
  {g : ℂ → ℂ} {U : Set ℂ} {rho : ℂ} (hrho : U ∈ 𝓝 rho)
  (hd : DifferentiableOn ℂ g (U \ {rho}))
  (h : Tendsto (fun s => (s - rho) * g s) (𝓝[≠] rho) (𝓝 0)) :
  DifferentiableOn ℂ
   (update g rho (limUnder (𝓝[≠] rho) g)) U :=
 Complex.differentiableOn_update_limUnder_of_isLittleO hrho hd
  (zfa0 h)
private lemma zfc0
  (P : Finset ℂ) (g : ℂ → ℂ) (U : Set ℂ)
  (hP : ∀ rho ∈ P, rho ∈ interior U)
  (hd : ∀ s ∈ U, s ∉ P → DifferentiableAt ℂ g s)
  (hrem : ∀ rho ∈ P,
   Tendsto (fun s => (s - rho) * g s) (𝓝[≠] rho) (𝓝 0)) :
  DifferentiableOn ℂ (zL0 P g) U := by
 classical
 intro rho hrhoU
 by_cases hrhoP : rho ∈ P
 ·let V : Set ℂ :=
   interior U ∩ ((P.erase rho : Finset ℂ) : Set ℂ)ᶜ
  have hEraseNhd : ((P.erase rho : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 rho :=
   (P.erase rho).finite_toSet.isClosed.compl_mem_nhds (by simp)
  have hV : V ∈ 𝓝 rho :=
   inter_mem (isOpen_interior.mem_nhds (hP rho hrhoP)) hEraseNhd
  have hdV : DifferentiableOn ℂ g (V \ {rho}) := by
   intro s hs
   apply (hd s (interior_subset hs.1.1) ?_).differentiableWithinAt
   intro hsP
   have hsrho : s ≠ rho := by simpa using hs.2
   exact hs.1.2 (by simpa [Finset.mem_erase, hsrho] using hsP)
  have hUpdate : DifferentiableAt ℂ
    (update g rho (limUnder (𝓝[≠] rho) g)) rho :=
   (zfb0
    hV hdV (hrem rho hrhoP)).differentiableAt hV
  have heq : zL0 P g =ᶠ[𝓝 rho]
    update g rho (limUnder (𝓝[≠] rho) g) := by
   filter_upwards [hEraseNhd] with s hs
   by_cases hsrho : s = rho
   ·subst s
    simp [zL0, hrhoP]
   ·have hsNotP : s ∉ P := by
     intro hsP
     exact hs (by simpa [Finset.mem_erase, hsrho] using hsP)
    simp [zL0, hsNotP, Function.update_of_ne hsrho]
  exact (hUpdate.congr_of_eventuallyEq heq).differentiableWithinAt
 ·have hPcompl : ((P : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 rho :=
   P.finite_toSet.isClosed.compl_mem_nhds (by simpa)
  have heq : zL0 P g =ᶠ[𝓝 rho] g := by
   filter_upwards [hPcompl] with s hs
   simp [zL0, show s ∉ P by simpa using hs]
  exact ((hd rho hrhoU hrhoP).congr_of_eventuallyEq heq).differentiableWithinAt
private lemma zfd0
  (P : Finset ℂ) (c : ℂ → ℂ) {rho : ℂ} (hrho : rho ∈ P) :
  Tendsto (fun s => (s - rho) * zW0 P c s)
   (𝓝[≠] rho) (𝓝 (c rho)) := by
 classical
 have hzero : Tendsto (fun s : ℂ => s - rho) (𝓝[≠] rho) (𝓝 0) := by
  have hfull : Tendsto (fun s : ℂ => s - rho) (𝓝 rho) (𝓝 (rho - rho)) :=
   (continuousAt_id.sub
    (continuousAt_const : ContinuousAt (fun _ : ℂ => rho) rho)).tendsto
  simpa using hfull.mono_left nhdsWithin_le_nhds
 have hother : Tendsto
   (fun s => ∑ q ∈ P.erase rho, c q / (s - q)) (𝓝[≠] rho)
   (𝓝 (∑ q ∈ P.erase rho, c q / (rho - q))) := by
  apply tendsto_finsetSum
  intro q hq
  have hrhoq : rho - q ≠ 0 :=
   sub_ne_zero.mpr (Finset.mem_erase.mp hq).1.symm
  exact ((continuousAt_const.div
   (continuousAt_id.sub continuousAt_const) hrhoq).tendsto).mono_left
    nhdsWithin_le_nhds
 have hrhoTerm : Tendsto
   (fun s : ℂ => (s - rho) * (c rho / (s - rho)))
   (𝓝[≠] rho) (𝓝 (c rho)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsrho : s - rho ≠ 0 := sub_ne_zero.mpr (by simpa using hs)
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hsrho]
 have htotal : Tendsto
   (fun s => (s - rho) * (c rho / (s - rho)) +
    (s - rho) * ∑ q ∈ P.erase rho, c q / (s - q))
   (𝓝[≠] rho) (𝓝 (c rho)) := by
  simpa only [add_zero, zero_mul] using hrhoTerm.add (hzero.mul hother)
 apply htotal.congr'
 filter_upwards [self_mem_nhdsWithin] with s hs
 rw [zW0,
  ← Finset.add_sum_erase P (fun q => c q / (s - q)) hrho, mul_add]
private lemma zfe0
  (P : Finset ℂ) (c : ℂ → ℂ) (f : ℂ → ℂ) (U : Set ℂ)
  (hP : ∀ rho ∈ P, rho ∈ interior U)
  (hd : ∀ s ∈ U, s ∉ P → DifferentiableAt ℂ f s)
  (hres : ∀ rho ∈ P,
   Tendsto (fun s => (s - rho) * f s) (𝓝[≠] rho) (𝓝 (c rho))) :
  DifferentiableOn ℂ
   (zL0 P
    (fun s => f s - zW0 P c s)) U := by
 classical
 apply zfc0 P
   (fun s => f s - zW0 P c s) U hP
 ·intro s hsU hsP
  apply (hd s hsU hsP).sub
  apply DifferentiableAt.fun_sum
  intro rho hrho
  exact (differentiableAt_const (c rho)).div
   (differentiableAt_id.sub_const rho)
   (sub_ne_zero.mpr fun h => hsP (h ▸ hrho))
 ·intro rho hrho
  have hf := hres rho hrho
  have hs := zfd0 P c hrho
  simpa only [mul_sub, sub_self] using hf.sub hs
private theorem
  zff0
  {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
  (x : ℝ) (rho : ℂ) :
  Tendsto
   (fun s => (s - rho) * za0 chi x s)
   (𝓝[≠] rho)
   (𝓝 (zt0 chi x rho)) := by
 by_cases hchi : chi = 1
 ·subst chi
  by_cases hrho : rho = 1
  ·subst rho
   simpa [zt0] using
    (zeP0
     (N := N) x)
  ·simpa [zt0, hrho] using
    (zeQ0
     (N := N) x rho hrho)
 ·simpa [zt0, hchi] using
   (zeM0 hchi x rho)
theorem
  zfg0
  {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
  (x : ℝ) (z w : ℂ)
  (hinside :
   zI0 chi z w ⊆
    interior (Complex.Rectangle z w)) :
  ∃ F : ℂ → ℂ,
   DifferentiableOn ℂ F (Complex.Rectangle z w) ∧
   Set.EqOn F
    (fun s =>
     za0 chi x s -
      ∑ rho ∈
       zy0 chi z w,
       zt0 chi x rho /
        (s - rho))
    ((zy0 chi z w :
     Set ℂ)ᶜ) := by
 classical
 let P := zy0 chi z w
 let g : ℂ → ℂ := fun s =>
  za0 chi x s -
   zW0 P
    (zt0 chi x) s
 refine ⟨zL0 P g, ?_, ?_⟩
 ·change DifferentiableOn ℂ
   (zL0 P (fun s =>
    za0 chi x s -
     zW0 P
      (zt0 chi x) s))
   (Complex.Rectangle z w)
  apply zfe0
  ·intro rho hrho
   apply hinside
   exact
    zbe0.mp hrho
  ·intro s hsRect hsP
   apply
    zeZ0
     chi x hsRect
   intro hsCandidate
   exact hsP
    (zbe0.mpr
     hsCandidate)
  ·intro rho _hrho
   exact
    zff0
     chi x rho
 ·intro s hs
  have hsP : s ∉ P := by
   change s ∉
    zy0 chi z w
   exact hs
  simp [zL0, g, zW0, P, hsP]
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex MeasureTheory intervalIntegral
noncomputable section
lemma zcw0
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (f : ℂ → E) (z w p : ℂ) :
  Complex.wedgeIntegral z w (fun s => f (s - p)) =
   Complex.wedgeIntegral (z - p) (w - p) f := by
 simp_rw [Complex.wedgeIntegral, sub_re, sub_im,
  ← intervalIntegral.integral_comp_sub_right]
 apply congrArg₂ (· + ·)
 ·apply intervalIntegral.integral_congr
  intro t _
  apply congrArg f
  apply Complex.ext <;> simp
 ·apply congrArg (Complex.I • ·)
  apply intervalIntegral.integral_congr
  intro t _
  apply congrArg f
  apply Complex.ext <;> simp
private lemma zbg0 (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
  x ^ 2 + y ^ 2 ≠ 0 := by
 positivity
private lemma inv_add_mul_I (x y : ℝ) :
  ((x : ℂ) + (y : ℂ) * I)⁻¹ =
   ((x : ℂ) - I * (y : ℂ)) / (x ^ 2 + y ^ 2 : ℝ) := by
 rw [Complex.inv_def, div_eq_mul_inv]
 congr 1
 ·simp [map_add, map_mul]
  ring
 ·simp [Complex.normSq]
  ring
private lemma zfh0 {a b y : ℝ} (hy : y ≠ 0) :
  ∫ x in a..b, x / (x ^ 2 + y ^ 2) =
   Real.log (b ^ 2 + y ^ 2) / 2 -
    Real.log (a ^ 2 + y ^ 2) / 2 := by
 let F : ℝ → ℝ := fun x => Real.log (x ^ 2 + y ^ 2) / 2
 have hF : ∀ x : ℝ, HasDerivAt F (x / (x ^ 2 + y ^ 2)) x := by
  intro x
  have hbase :
    HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * x) x := by
   simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
  convert! (hbase.log (zbg0 x hy)).div_const 2 using 1
  field_simp
 have hderiv : deriv F = fun x => x / (x ^ 2 + y ^ 2) :=
  funext fun x => (hF x).deriv
 rw [← hderiv, intervalIntegral.integral_deriv_eq_sub
  (fun x _ => (hF x).differentiableAt)]
 rw [hderiv]
 exact
  (continuous_id.div (continuous_id.pow 2 |>.add continuous_const)
   (fun x => zbg0 x hy)).intervalIntegrable _ _
private lemma zfi0 {a b y : ℝ} (hy : y ≠ 0) :
  ∫ x in a..b, y / (x ^ 2 + y ^ 2) =
   Real.arctan (b / y) - Real.arctan (a / y) := by
 let F : ℝ → ℝ := fun x => Real.arctan (x / y)
 have hF : ∀ x : ℝ, HasDerivAt F (y / (x ^ 2 + y ^ 2)) x := by
  intro x
  have hquot : HasDerivAt (fun t : ℝ => t / y) (1 / y) x := by
   simpa using hasDerivAt_id x |>.div_const y
  convert! (Real.hasDerivAt_arctan (x / y)).comp x hquot using 1
  field_simp [hy, zbg0 x hy]
  ring
 have hderiv : deriv F = fun x => y / (x ^ 2 + y ^ 2) :=
  funext fun x => (hF x).deriv
 rw [← hderiv, intervalIntegral.integral_deriv_eq_sub
  (fun x _ => (hF x).differentiableAt)]
 rw [hderiv]
 exact
  (continuous_const.div (continuous_id.pow 2 |>.add continuous_const)
   (fun x => zbg0 x hy)).intervalIntegrable _ _
private lemma zbF0 {a b y : ℝ} (hy : y ≠ 0) (c : ℂ) :
  ∫ x : ℝ in a..b, c / (x + y * I) =
   c * (Real.log (b ^ 2 + y ^ 2) / 2 -
    Real.log (a ^ 2 + y ^ 2) / 2) -
   c * I * (Real.arctan (b / y) - Real.arctan (a / y)) := by
 have hpoint (x : ℝ) :
   c / (x + y * I) =
    c * (x / (x ^ 2 + y ^ 2) : ℝ) -
     c * I * (y / (x ^ 2 + y ^ 2) : ℝ) := by
  rw [div_eq_mul_inv, inv_add_mul_I]
  push_cast
  ring
 have hdenom : Continuous fun x : ℝ => x ^ 2 + y ^ 2 :=
  continuous_id.pow 2 |>.add continuous_const
 have hxReal : Continuous fun x : ℝ => x / (x ^ 2 + y ^ 2) :=
  continuous_id.div hdenom (fun x => zbg0 x hy)
 have hyReal : Continuous fun x : ℝ => y / (x ^ 2 + y ^ 2) :=
  continuous_const.div hdenom (fun x => zbg0 x hy)
 have hx : IntervalIntegrable
   (fun x : ℝ => c * (x / (x ^ 2 + y ^ 2) : ℝ)) volume a b :=
  (continuous_const.mul (continuous_ofReal.comp hxReal)).intervalIntegrable _ _
 have hyi : IntervalIntegrable
   (fun x : ℝ => c * I * (y / (x ^ 2 + y ^ 2) : ℝ)) volume a b :=
  ((continuous_const.mul continuous_const).mul
   (continuous_ofReal.comp hyReal)).intervalIntegrable _ _
 rw [intervalIntegral.integral_congr (fun x _ => hpoint x),
  intervalIntegral.integral_sub hx hyi]
 simp_rw [intervalIntegral.integral_const_mul,
  intervalIntegral.integral_ofReal, zfh0 hy,
  zfi0 hy]
 push_cast
 rfl
private lemma zfj0 (x y : ℝ) (c : ℂ) :
  I * (c / (x + y * I)) = c / (y + (-x) * I) := by
 have hrotate : (y : ℂ) + -(x : ℂ) * I =
   -I * ((x : ℂ) + (y : ℂ) * I) := by
  apply Complex.ext <;> simp
 change I * (c / ((x : ℂ) + (y : ℂ) * I)) =
  c / ((y : ℂ) + -(x : ℂ) * I)
 rw [hrotate]
 simp [div_eq_mul_inv]
 ring
private lemma zcx0
  {a b x : ℝ} (hx : x ≠ 0) (c : ℂ) :
  I * (∫ y : ℝ in a..b, c / (x + y * I)) =
   c * (Real.log (b ^ 2 + (-x) ^ 2) / 2 -
    Real.log (a ^ 2 + (-x) ^ 2) / 2) -
   c * I * (Real.arctan (b / (-x)) - Real.arctan (a / (-x))) := by
 rw [← intervalIntegral.integral_const_mul]
 calc
  (∫ y : ℝ in a..b, I * (c / (x + y * I))) =
    ∫ y : ℝ in a..b, c / (y + (-x) * I) :=
   intervalIntegral.integral_congr fun y _ => zfj0 x y c
  _ = _ := by
   simpa using
    (zbF0 (a := a) (b := b)
     (neg_ne_zero.mpr hx) c)
private lemma zcy0 {x y : ℝ}
  (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x / y < 0) :
  Real.arctan (y / -x) = Real.pi / 2 + Real.arctan (x / y) := by
 have hratio : y / x = (x / y)⁻¹ := by
  field_simp [hx, hy]
 calc
  Real.arctan (y / -x) = -Real.arctan (y / x) := by
   rw [div_neg, Real.arctan_neg]
  _ = -Real.arctan ((x / y)⁻¹) := by rw [hratio]
  _ = Real.pi / 2 + Real.arctan (x / y) := by
   rw [Real.arctan_inv_of_neg hxy]
   ring
private lemma zcz0 {x y : ℝ}
  (hx : x ≠ 0) (hy : y ≠ 0) (hxy : 0 < x / y) :
  Real.arctan (y / -x) = -Real.pi / 2 + Real.arctan (x / y) := by
 have hratio : y / x = (x / y)⁻¹ := by
  field_simp [hx, hy]
 calc
  Real.arctan (y / -x) = -Real.arctan (y / x) := by
   rw [div_neg, Real.arctan_neg]
  _ = -Real.arctan ((x / y)⁻¹) := by rw [hratio]
  _ = -Real.pi / 2 + Real.arctan (x / y) := by
   rw [Real.arctan_inv_of_pos hxy]
   ring
private lemma zfk0
  (z w c : ℂ)
  (hzRe : z.re < 0) (hwRe : 0 < w.re)
  (hzIm : z.im < 0) (hwIm : 0 < w.im) :
  Complex.wedgeIntegral z w (fun s => c / s) +
    Complex.wedgeIntegral w z (fun s => c / s) =
   2 * Real.pi * I * c := by
 rw [Complex.wedgeIntegral_add_wedgeIntegral_eq]
 simp only [smul_eq_mul]
 rw [zbF0 hzIm.ne c,
  zbF0 hwIm.ne' c,
  zcx0 hwRe.ne' c,
  zcx0 hzRe.ne c]
 have h₁ := zcy0
  hwRe.ne' hzIm.ne (div_neg_of_pos_of_neg hwRe hzIm)
 have h₂ := zcz0
  hwRe.ne' hwIm.ne' (div_pos hwRe hwIm)
 have h₃ := zcz0
  hzRe.ne hzIm.ne (div_pos_of_neg_of_neg hzRe hzIm)
 have h₄ := zcy0
  hzRe.ne hwIm.ne' (div_neg_of_neg_of_pos hzRe hwIm)
 rw [h₁, h₂, h₃, h₄]
 push_cast
 ring_nf
lemma zcA0
  (z w p c : ℂ)
  (hzRe : z.re < p.re) (hpRe : p.re < w.re)
  (hzIm : z.im < p.im) (hpIm : p.im < w.im) :
  Complex.wedgeIntegral z w (fun s => c / (s - p)) +
    Complex.wedgeIntegral w z (fun s => c / (s - p)) =
   2 * Real.pi * I * c := by
 rw [zcw0 (fun s => c / s) z w p,
  zcw0 (fun s => c / s) w z p]
 apply zfk0
 ·simpa using sub_neg.mpr hzRe
 ·simpa using sub_pos.mpr hpRe
 ·simpa using sub_neg.mpr hzIm
 ·simpa using sub_pos.mpr hpIm
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex MeasureTheory
open scoped BigOperators
noncomputable section
private lemma continuous_horizontal_principal_part_m53
  (c p : ℂ) (y : ℝ) (hy : y ≠ p.im) :
  Continuous (fun x : ℝ => c / ((x : ℂ) + y * I - p)) := by
 apply Continuous.div continuous_const
  ((continuous_ofReal.add (continuous_const.mul continuous_const)).sub
   continuous_const)
 intro x
 change ((x : ℂ) + (y : ℂ) * I - p) ≠ 0
 apply sub_ne_zero.mpr
 intro h
 have him := congrArg Complex.im h
 apply hy
 simpa using him
private lemma continuous_vertical_principal_part_m53
  (c p : ℂ) (x : ℝ) (hx : x ≠ p.re) :
  Continuous (fun y : ℝ => c / ((x : ℂ) + y * I - p)) := by
 apply Continuous.div continuous_const
  ((continuous_const.add (continuous_ofReal.mul continuous_const)).sub
   continuous_const)
 intro y
 change ((x : ℂ) + (y : ℂ) * I - p) ≠ 0
 apply sub_ne_zero.mpr
 intro h
 have hre := congrArg Complex.re h
 apply hx
 simpa using hre
theorem
  zfl0
  (z w : ℂ) (P : Finset ℂ) (c : ℂ → ℂ)
  (hP : ∀ p ∈ P,
   z.re < p.re ∧ p.re < w.re ∧ z.im < p.im ∧ p.im < w.im) :
  Complex.wedgeIntegral z w (fun s => ∑ p ∈ P, c p / (s - p)) +
    Complex.wedgeIntegral w z (fun s => ∑ p ∈ P, c p / (s - p)) =
   (2 * Real.pi * I) * ∑ p ∈ P, c p := by
 classical
 have hbottom : ∀ p ∈ P,
   IntervalIntegrable
    (fun x : ℝ => c p / ((x : ℂ) + z.im * I - p)) volume z.re w.re := by
  intro p hp
  exact (continuous_horizontal_principal_part_m53 (c p) p z.im
   (ne_of_lt (hP p hp).2.2.1)).intervalIntegrable _ _
 have htop : ∀ p ∈ P,
   IntervalIntegrable
    (fun x : ℝ => c p / ((x : ℂ) + w.im * I - p)) volume w.re z.re := by
  intro p hp
  exact (continuous_horizontal_principal_part_m53 (c p) p w.im
   (ne_of_gt (hP p hp).2.2.2)).intervalIntegrable _ _
 have hright : ∀ p ∈ P,
   IntervalIntegrable
    (fun y : ℝ => c p / ((w.re : ℂ) + y * I - p)) volume z.im w.im := by
  intro p hp
  exact (continuous_vertical_principal_part_m53 (c p) p w.re
   (ne_of_gt (hP p hp).2.1)).intervalIntegrable _ _
 have hleft : ∀ p ∈ P,
   IntervalIntegrable
    (fun y : ℝ => c p / ((z.re : ℂ) + y * I - p)) volume w.im z.im := by
  intro p hp
  exact (continuous_vertical_principal_part_m53 (c p) p z.re
   (ne_of_lt (hP p hp).1)).intervalIntegrable _ _
 have hzw :
   Complex.wedgeIntegral z w (fun s => ∑ p ∈ P, c p / (s - p)) =
    ∑ p ∈ P, Complex.wedgeIntegral z w (fun s => c p / (s - p)) := by
  simp only [Complex.wedgeIntegral]
  rw [intervalIntegral.integral_finsetSum hbottom,
   intervalIntegral.integral_finsetSum hright]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
 have hwz :
   Complex.wedgeIntegral w z (fun s => ∑ p ∈ P, c p / (s - p)) =
    ∑ p ∈ P, Complex.wedgeIntegral w z (fun s => c p / (s - p)) := by
  simp only [Complex.wedgeIntegral]
  rw [intervalIntegral.integral_finsetSum htop,
   intervalIntegral.integral_finsetSum hleft]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
 rw [hzw, hwz, ← Finset.sum_add_distrib]
 calc
  (∑ p ∈ P, (Complex.wedgeIntegral z w (fun s => c p / (s - p)) +
    Complex.wedgeIntegral w z (fun s => c p / (s - p)))) =
    ∑ p ∈ P, (2 * Real.pi * I) * c p := by
   apply Finset.sum_congr rfl
   intro p hp
   exact zcA0 z w p (c p)
    (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2.1 (hP p hp).2.2.2
  _ = (2 * Real.pi * I) * ∑ p ∈ P, c p := by
   rw [Finset.mul_sum]
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex MeasureTheory Set
open scoped BigOperators Interval
noncomputable section
private lemma continuous_horizontal_principal_part_m54
  (c p : ℂ) (y : ℝ) (hy : y ≠ p.im) :
  Continuous (fun t : ℝ => c / ((t : ℂ) + y * I - p)) := by
 apply Continuous.div continuous_const
  ((continuous_ofReal.add (continuous_const.mul continuous_const)).sub
   continuous_const)
 intro t
 change ((t : ℂ) + (y : ℂ) * I - p) ≠ 0
 apply sub_ne_zero.mpr
 intro h
 have him := congrArg Complex.im h
 apply hy
 simpa using him
private lemma continuous_vertical_principal_part_m54
  (c p : ℂ) (x : ℝ) (hx : x ≠ p.re) :
  Continuous (fun t : ℝ => c / ((x : ℂ) + t * I - p)) := by
 apply Continuous.div continuous_const
  ((continuous_const.add (continuous_ofReal.mul continuous_const)).sub
   continuous_const)
 intro t
 change ((x : ℂ) + (t : ℂ) * I - p) ≠ 0
 apply sub_ne_zero.mpr
 intro h
 have hre := congrArg Complex.re h
 apply hx
 simpa using hre
private lemma zcB0
  {F : ℂ → ℂ} {z w : ℂ}
  (hF : ContinuousOn F (Complex.Rectangle z w))
  {y : ℝ} (hy : y ∈ [[z.im, w.im]]) :
  IntervalIntegrable (fun t : ℝ => F ((t : ℂ) + y * I))
   volume z.re w.re := by
 apply ContinuousOn.intervalIntegrable
 apply hF.comp
 ·fun_prop
 ·intro t ht
  simpa [Complex.Rectangle, Complex.mem_reProdIm] using And.intro ht hy
private lemma zcC0
  {F : ℂ → ℂ} {z w : ℂ}
  (hF : ContinuousOn F (Complex.Rectangle z w))
  {x : ℝ} (hx : x ∈ [[z.re, w.re]]) :
  IntervalIntegrable (fun t : ℝ => F ((x : ℂ) + t * I))
   volume z.im w.im := by
 apply ContinuousOn.intervalIntegrable
 apply hF.comp
 ·fun_prop
 ·intro t ht
  simpa [Complex.Rectangle, Complex.mem_reProdIm] using And.intro hx ht
private lemma zcD0
  (P : Finset ℂ) (c : ℂ → ℂ) (y a b : ℝ)
  (hy : ∀ p ∈ P, y ≠ p.im) :
  IntervalIntegrable
   (fun t : ℝ => ∑ p ∈ P, c p / ((t : ℂ) + y * I - p))
   volume a b := by
 rw [← Finset.sum_fn]
 apply IntervalIntegrable.sum P
 intro p hp
 exact (continuous_horizontal_principal_part_m54 (c p) p y
  (hy p hp)).intervalIntegrable a b
private lemma zcE0
  (P : Finset ℂ) (c : ℂ → ℂ) (x a b : ℝ)
  (hx : ∀ p ∈ P, x ≠ p.re) :
  IntervalIntegrable
   (fun t : ℝ => ∑ p ∈ P, c p / ((x : ℂ) + t * I - p))
   volume a b := by
 rw [← Finset.sum_fn]
 apply IntervalIntegrable.sum P
 intro p hp
 exact (continuous_vertical_principal_part_m54 (c p) p x
  (hx p hp)).intervalIntegrable a b
theorem
  zfm0
  {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
  (x : ℝ) (z w : ℂ)
  (hP : ∀ rho ∈
   zy0 chi z w,
    z.re < rho.re ∧ rho.re < w.re ∧
     z.im < rho.im ∧ rho.im < w.im) :
  Complex.wedgeIntegral z w
     (za0 chi x) +
    Complex.wedgeIntegral w z
     (za0 chi x) =
   (2 * Real.pi * Complex.I) *
    ∑ rho ∈
     zy0 chi z w,
     zt0 chi x rho := by
 classical
 let P := zy0 chi z w
 let c : ℂ → ℂ := zt0 chi x
 let f : ℂ → ℂ := za0 chi x
 let G : ℂ → ℂ := fun s => ∑ rho ∈ P, c rho / (s - rho)
 change ∀ rho ∈ P,
  z.re < rho.re ∧ rho.re < w.re ∧
   z.im < rho.im ∧ rho.im < w.im at hP
 change Complex.wedgeIntegral z w f + Complex.wedgeIntegral w z f =
  (2 * Real.pi * I) * ∑ rho ∈ P, c rho
 have hinside :
   zI0 chi z w ⊆
    interior (Complex.Rectangle z w) := by
  intro rho hrho
  have hrhoP : rho ∈ P := by
   change rho ∈
    zy0 chi z w
   exact zbe0.mpr hrho
  have hrhoPosition := hP rho hrhoP
  have hre : z.re ≤ w.re :=
   (hrhoPosition.1.trans hrhoPosition.2.1).le
  have him : z.im ≤ w.im :=
   (hrhoPosition.2.2.1.trans hrhoPosition.2.2.2).le
  rw [Complex.Rectangle, Complex.interior_reProdIm,
   uIcc_of_le hre, uIcc_of_le him, interior_Icc, interior_Icc,
   Complex.mem_reProdIm]
  exact ⟨⟨hrhoPosition.1, hrhoPosition.2.1⟩,
   ⟨hrhoPosition.2.2.1, hrhoPosition.2.2.2⟩⟩
 obtain ⟨F, hF, hEq⟩ :=
  zfg0
   chi x z w hinside
 change Set.EqOn F (fun s => f s - G s) ((P : Set ℂ)ᶜ) at hEq
 have hFbottom :
   IntervalIntegrable (fun t : ℝ => F ((t : ℂ) + z.im * I))
    volume z.re w.re :=
  zcB0
   (y := z.im) hF.continuousOn left_mem_uIcc
 have hFtop :
   IntervalIntegrable (fun t : ℝ => F ((t : ℂ) + w.im * I))
    volume w.re z.re :=
  (zcB0
   (y := w.im) hF.continuousOn right_mem_uIcc).symm
 have hFright :
   IntervalIntegrable (fun t : ℝ => F ((w.re : ℂ) + t * I))
    volume z.im w.im :=
  zcC0
   (x := w.re) hF.continuousOn right_mem_uIcc
 have hFleft :
   IntervalIntegrable (fun t : ℝ => F ((z.re : ℂ) + t * I))
    volume w.im z.im :=
  (zcC0
   (x := z.re) hF.continuousOn left_mem_uIcc).symm
 have hGbottom :
   IntervalIntegrable (fun t : ℝ => G ((t : ℂ) + z.im * I))
    volume z.re w.re := by
  apply zcD0 P c
  intro rho hrho
  exact ne_of_lt (hP rho hrho).2.2.1
 have hGtop :
   IntervalIntegrable (fun t : ℝ => G ((t : ℂ) + w.im * I))
    volume w.re z.re := by
  apply zcD0 P c
  intro rho hrho
  exact ne_of_gt (hP rho hrho).2.2.2
 have hGright :
   IntervalIntegrable (fun t : ℝ => G ((w.re : ℂ) + t * I))
    volume z.im w.im := by
  apply zcE0 P c
  intro rho hrho
  exact ne_of_gt (hP rho hrho).2.1
 have hGleft :
   IntervalIntegrable (fun t : ℝ => G ((z.re : ℂ) + t * I))
    volume w.im z.im := by
  apply zcE0 P c
  intro rho hrho
  exact ne_of_lt (hP rho hrho).1
 have hnotBottom (t : ℝ) : ((t : ℂ) + z.im * I) ∉ P := by
  intro ht
  simpa using (hP _ ht).2.2.1
 have hnotTop (t : ℝ) : ((t : ℂ) + w.im * I) ∉ P := by
  intro ht
  simpa using (hP _ ht).2.2.2
 have hnotRight (t : ℝ) : ((w.re : ℂ) + t * I) ∉ P := by
  intro ht
  simpa using (hP _ ht).2.1
 have hnotLeft (t : ℝ) : ((z.re : ℂ) + t * I) ∉ P := by
  intro ht
  simpa using (hP _ ht).1
 have hdecomp {s : ℂ} (hs : s ∉ P) : f s = F s + G s := by
  have hs' : s ∈ ((P : Set ℂ)ᶜ) := hs
  exact eq_add_of_sub_eq (hEq hs').symm
 have hbottom :
   (∫ t : ℝ in z.re..w.re, f ((t : ℂ) + z.im * I)) =
    ∫ t : ℝ in z.re..w.re,
     F ((t : ℂ) + z.im * I) + G ((t : ℂ) + z.im * I) := by
  apply intervalIntegral.integral_congr
  intro t _ht
  exact hdecomp (hnotBottom t)
 have htop :
   (∫ t : ℝ in w.re..z.re, f ((t : ℂ) + w.im * I)) =
    ∫ t : ℝ in w.re..z.re,
     F ((t : ℂ) + w.im * I) + G ((t : ℂ) + w.im * I) := by
  apply intervalIntegral.integral_congr
  intro t _ht
  exact hdecomp (hnotTop t)
 have hright :
   (∫ t : ℝ in z.im..w.im, f ((w.re : ℂ) + t * I)) =
    ∫ t : ℝ in z.im..w.im,
     F ((w.re : ℂ) + t * I) + G ((w.re : ℂ) + t * I) := by
  apply intervalIntegral.integral_congr
  intro t _ht
  exact hdecomp (hnotRight t)
 have hleft :
   (∫ t : ℝ in w.im..z.im, f ((z.re : ℂ) + t * I)) =
    ∫ t : ℝ in w.im..z.im,
     F ((z.re : ℂ) + t * I) + G ((z.re : ℂ) + t * I) := by
  apply intervalIntegral.integral_congr
  intro t _ht
  exact hdecomp (hnotLeft t)
 have hzw : Complex.wedgeIntegral z w f =
   Complex.wedgeIntegral z w F + Complex.wedgeIntegral z w G := by
  simp only [Complex.wedgeIntegral]
  rw [hbottom, hright,
   intervalIntegral.integral_add hFbottom hGbottom,
   intervalIntegral.integral_add hFright hGright]
  simp only [smul_add]
  abel
 have hwz : Complex.wedgeIntegral w z f =
   Complex.wedgeIntegral w z F + Complex.wedgeIntegral w z G := by
  simp only [Complex.wedgeIntegral]
  rw [htop, hleft,
   intervalIntegral.integral_add hFtop hGtop,
   intervalIntegral.integral_add hFleft hGleft]
  simp only [smul_add]
  abel
 have hFzero :
   Complex.wedgeIntegral z w F + Complex.wedgeIntegral w z F = 0 := by
  have hconservative := hF.isConservativeOn z w (fun _ hs => hs)
  rw [hconservative]
  simp
 have hGsum :
   Complex.wedgeIntegral z w G + Complex.wedgeIntegral w z G =
    (2 * Real.pi * I) * ∑ rho ∈ P, c rho := by
  simpa [G] using
   zfl0
    z w P c hP
 calc
  Complex.wedgeIntegral z w f + Complex.wedgeIntegral w z f =
    (Complex.wedgeIntegral z w F + Complex.wedgeIntegral z w G) +
     (Complex.wedgeIntegral w z F + Complex.wedgeIntegral w z G) := by
   rw [hzw, hwz]
  _ = (Complex.wedgeIntegral z w F + Complex.wedgeIntegral w z F) +
    (Complex.wedgeIntegral z w G + Complex.wedgeIntegral w z G) := by
   abel
  _ = (2 * Real.pi * I) * ∑ rho ∈ P, c rho := by
   rw [hFzero, hGsum, zero_add]
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Set
open scoped BigOperators Interval
noncomputable section
noncomputable def zD0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  (x U : ℝ) : ℂ :=
 (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
  ∫ t in -U..U,
   za0 chi x
    (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)
noncomputable def zbh0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  (x U : ℝ) : ℂ :=
 (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
  (I * (∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
     za0 chi x
      ((sigma : ℂ) - U * I)) -
   I * (∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
     za0 chi x
      ((sigma : ℂ) + U * I)) +
   (∫ t in -U..U,
    za0 chi x
     (((-1 / 2 : ℝ) : ℂ) + t * I)))
lemma zfn0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  {x U : ℝ} (hx : 1 < x) (hU : 0 < U)
  (hinside : zI0 chi
    (((-1 / 2 : ℝ) : ℂ) - U * I)
    (((1 + 1 / Real.log x : ℝ) : ℂ) + U * I) ⊆
   interior (Complex.Rectangle
    (((-1 / 2 : ℝ) : ℂ) - U * I)
    (((1 + 1 / Real.log x : ℝ) : ℂ) + U * I))) :
  zD0 chi x U =
   (∑ rho ∈
     zU0 chi x U,
    zt0 chi x rho) +
   zbh0 chi x U := by
 classical
 let z : ℂ := ((-1 / 2 : ℝ) : ℂ) - U * I
 let w : ℂ := ((1 + 1 / Real.log x : ℝ) : ℂ) + U * I
 let F : ℂ → ℂ := za0 chi x
 let S : ℂ :=
  ∑ rho ∈ zy0 chi z w,
   zt0 chi x rho
 let lower : ℂ :=
  ∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
   F ((sigma : ℂ) - U * I)
 let upper : ℂ :=
  ∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
   F ((sigma : ℂ) + U * I)
 let right : ℂ :=
  ∫ t in -U..U,
   F (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)
 let left : ℂ :=
  ∫ t in -U..U, F (((-1 / 2 : ℝ) : ℂ) + t * I)
 have hlog : 0 < Real.log x := Real.log_pos hx
 have hinvLog : 0 < (Real.log x)⁻¹ := inv_pos.mpr hlog
 have hzwRe : z.re ≤ w.re := by
  dsimp [z, w]
  norm_num
  linarith
 have hzwIm : z.im ≤ w.im := by
  dsimp [z, w]
  norm_num
  linarith
 have hposition : ∀ rho ∈
   zy0 chi z w,
   z.re < rho.re ∧ rho.re < w.re ∧
    z.im < rho.im ∧ rho.im < w.im := by
  intro rho hrho
  have hrhoSet : rho ∈ zI0 chi z w :=
   zbe0.mp hrho
  have hrhoInterior := hinside hrhoSet
  rw [Complex.Rectangle, Complex.interior_reProdIm,
   uIcc_of_le hzwRe, uIcc_of_le hzwIm, interior_Icc, interior_Icc,
   Complex.mem_reProdIm] at hrhoInterior
  exact ⟨hrhoInterior.1.1, hrhoInterior.1.2,
   hrhoInterior.2.1, hrhoInterior.2.2⟩
 have hboundary :=
  zfm0
   chi x z w hposition
 change Complex.wedgeIntegral z w F + Complex.wedgeIntegral w z F =
  (2 * Real.pi * I) * S at hboundary
 rw [Complex.wedgeIntegral_add_wedgeIntegral_eq] at hboundary
 have hboundary' :
   lower - upper + I * right - I * left =
    (2 * Real.pi * I) * S := by
  simpa [lower, upper, right, left, z, w, ofReal_neg,
   sub_eq_add_neg] using hboundary
 have hIright :
   I * right = (2 * Real.pi * I) * S - lower + upper + I * left := by
  linear_combination hboundary'
 have hmainMul :
   -I * ((2 * Real.pi * I) * S) =
    ((2 * Real.pi : ℝ) : ℂ) * S := by
  calc
   _ = (-I * I) * (((2 * Real.pi : ℝ) : ℂ) * S) := by
    push_cast
    ring
   _ = _ := by rw [neg_mul, I_mul_I]; simp
 have hleftMul : -I * (I * left) = left := by
  rw [← mul_assoc, neg_mul, I_mul_I]
  simp
 have hright :
   right = ((2 * Real.pi : ℝ) : ℂ) * S +
    I * lower - I * upper + left := by
  calc
   _ = -I * (I * right) := by
    rw [← mul_assoc, neg_mul, I_mul_I]
    simp
   _ = -I * ((2 * Real.pi * I) * S - lower + upper + I * left) := by
    rw [hIright]
   _ = _ := by
    rw [mul_add, mul_add, mul_sub]
    rw [hmainMul, hleftMul]
    ring
 have htwoPi : (((2 * Real.pi : ℝ) : ℂ)) ≠ 0 := by
  exact_mod_cast Real.two_pi_pos.ne'
 have hfinset :
   zy0 chi z w =
    zU0 chi x U := by
  simp [z, w, zU0,
   abs_of_pos hU]
  norm_num
 rw [zD0,
  zbh0]
 change (((2 * Real.pi : ℝ) : ℂ)⁻¹) * right = _
 rw [hright]
 rw [← hfinset]
 change _ = S + (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
  (I * lower - I * upper + left)
 field_simp [htwoPi]
 ring
lemma zfo0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  {x U A C E : ℝ} (hC : 2 ≤ C) (hE : 0 ≤ E)
  (hlower : ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
    za0 chi x
     ((sigma : ℂ) - U * I)‖ ≤ 640 * A * C * E)
  (hupper : ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
    za0 chi x
     ((sigma : ℂ) + U * I)‖ ≤ 640 * A * C * E)
  (hleft : ‖∫ t in -U..U,
    za0 chi x
     (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤ 720 * A * E) :
  ‖zbh0 chi x U‖ ≤
   1640 * A * C * E := by
 let lower : ℂ :=
  ∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
   za0 chi x ((sigma : ℂ) - U * I)
 let upper : ℂ :=
  ∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
   za0 chi x ((sigma : ℂ) + U * I)
 let left : ℂ :=
  ∫ t in -U..U,
   za0 chi x
    (((-1 / 2 : ℝ) : ℂ) + t * I)
 change ‖lower‖ ≤ 640 * A * C * E at hlower
 change ‖upper‖ ≤ 640 * A * C * E at hupper
 change ‖left‖ ≤ 720 * A * E at hleft
 have hAE : 0 ≤ A * E := by
  rcases hE.eq_or_lt with hEzero | hEpos
  ·rw [← hEzero]
   simp
  ·have hnonneg : 0 ≤ 720 * A * E := (norm_nonneg left).trans hleft
   nlinarith
 have htwoAE_le : 2 * (A * E) ≤ C * (A * E) :=
  mul_le_mul_of_nonneg_right hC hAE
 have hinvNorm : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
   abs_of_pos Real.two_pi_pos]
  exact inv_le_one_of_one_le₀ (by nlinarith [Real.one_le_pi_div_two])
 have hremainderNorm :
   ‖I * lower - I * upper + left‖ ≤
    ‖lower‖ + ‖upper‖ + ‖left‖ := by
  calc
   ‖I * lower - I * upper + left‖ ≤
     ‖I * lower - I * upper‖ + ‖left‖ := norm_add_le _ _
   _ ≤ (‖I * lower‖ + ‖I * upper‖) + ‖left‖ := by
    gcongr
    exact norm_sub_le _ _
   _ = ‖lower‖ + ‖upper‖ + ‖left‖ := by simp
 have hproduct :
   ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ *
     ‖I * lower - I * upper + left‖ ≤
    1640 * A * C * E := by
  calc
   ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ *
    ‖I * lower - I * upper + left‖ ≤
    1 * ‖I * lower - I * upper + left‖ :=
    mul_le_mul_of_nonneg_right hinvNorm (norm_nonneg _)
   _ ≤ ‖lower‖ + ‖upper‖ + ‖left‖ := by
    simpa using hremainderNorm
   _ ≤ (640 * A * C * E) + (640 * A * C * E) + 720 * A * E := by
    gcongr
   _ ≤ 1640 * A * C * E := by
    nlinarith
 simpa [zbh0,
  lower, upper, left, norm_mul] using hproduct
end
end BoundedGaps.Maynard
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Complex
open scoped BigOperators
noncomputable local instance zhz0
  (p : Prop) : Decidable p :=
 Classical.propDecidable p
noncomputable def zg0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  (x T : ℝ) : ℂ :=
 (if chi = 1 then (x : ℂ) else 0) -
  zh0 chi x T
noncomputable def zE0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
 if chi = 1 then -1
 else if chi.Even then -(Real.log x : ℂ) else 0
def zd0
  (x : ℝ) (q : ℕ) (T : ℝ) : ℝ :=
 x * Real.log (x * (q : ℝ)) ^ 2 / T
theorem
  zfp0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  (hchi : chi.IsPrimitive) (x T : ℝ) (hx : 1 < x) :
  (∑ rho ∈
    zU0 chi x T,
   zt0 chi x rho) =
   zg0 chi x T +
    zE0 chi x := by
 rw [zeY0
  chi hchi x T hx]
 classical
 by_cases hchiOne : chi = 1
 ·simp [zg0,
   zE0, hchiOne]
  ring
 ·by_cases heven : chi.Even
  ·simp [zg0,
    zE0, hchiOne, heven]
   ring
  ·simp [zg0,
    zE0, hchiOne, heven]
private lemma zfq0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  {x : ℝ} (hx : 1 < x) :
  ‖zE0 chi x‖ =
   if chi = 1 then 1 else if chi.Even then Real.log x else 0 := by
 classical
 have hlog : 0 < Real.log x := Real.log_pos hx
 by_cases hchiOne : chi = 1
 ·simp [zE0, hchiOne]
 ·by_cases heven : chi.Even
  ·simp [zE0,
    hchiOne, heven, Complex.norm_real, abs_of_pos hlog]
  ·simp [zE0,
    hchiOne, heven]
lemma zfr0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  {x : ℝ} (hx : 2 ≤ x) :
  ‖zE0 chi x‖ ≤
   2 * Real.log x := by
 have hxone : 1 < x := lt_of_lt_of_le one_lt_two hx
 rw [zfq0 chi hxone]
 have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos
   (show (0 : ℝ) < 2 by norm_num)
  norm_num at h ⊢
  exact h
 have hlogmono : Real.log 2 ≤ Real.log x :=
  Real.log_le_log (by norm_num) hx
 have hone : (1 : ℝ) ≤ 2 * Real.log x := by linarith
 have hlog : 0 ≤ Real.log x := (Real.log_pos hxone).le
 classical
 by_cases hchiOne : chi = 1
 ·simp [hchiOne, hone]
 ·by_cases heven : chi.Even
  ·simp only [if_neg hchiOne, if_pos heven]
   linarith
  ·simp [hchiOne, heven, hlog]
theorem
  zfs0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  {x T : ℝ} (hT : 2 ≤ T) (hTx : T ≤ x) :
  ‖zE0 chi x‖ ≤
   4 * zd0 x q T := by
 have hx : 2 ≤ x := hT.trans hTx
 have hxpos : 0 < x := zero_lt_two.trans_le hx
 have hTpos : 0 < T := zero_lt_two.trans_le hT
 have hq : (1 : ℝ) ≤ q := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
 have hxqx : x ≤ x * (q : ℝ) := by
  simpa using mul_le_mul_of_nonneg_left hq hxpos.le
 have hlogxProduct : Real.log x ≤ Real.log (x * (q : ℝ)) :=
  Real.log_le_log hxpos hxqx
 have hlogProductHalf : (1 / 2 : ℝ) ≤
   Real.log (x * (q : ℝ)) := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
   have h := Real.one_sub_inv_le_log_of_pos
    (show (0 : ℝ) < 2 by norm_num)
   norm_num at h ⊢
   exact h
  have hlogTwoX : Real.log 2 ≤ Real.log x :=
   Real.log_le_log (by norm_num) hx
  linarith
 have hxT : 1 ≤ x / T :=
  (le_div_iff₀ hTpos).2 (by simpa using hTx)
 have hlogxLeSquare :
   2 * Real.log x ≤ 4 * Real.log (x * (q : ℝ)) ^ 2 := by
  have hlinear : 2 * Real.log x ≤
    2 * Real.log (x * (q : ℝ)) := by linarith
  have hsquare : 2 * Real.log (x * (q : ℝ)) ≤
    4 * Real.log (x * (q : ℝ)) ^ 2 := by
   nlinarith [sq_nonneg (Real.log (x * (q : ℝ)) - 1 / 2)]
  exact hlinear.trans hsquare
 calc
  ‖zE0 chi x‖ ≤
    2 * Real.log x :=
   zfr0
    chi hx
  _ ≤ 4 * Real.log (x * (q : ℝ)) ^ 2 := hlogxLeSquare
  _ ≤ 4 * zd0 x q T := by
   rw [zd0, div_eq_mul_inv, mul_assoc]
   have hratio : 1 ≤ x * T⁻¹ := by
    simpa [div_eq_mul_inv] using hxT
   nlinarith [sq_nonneg (Real.log (x * (q : ℝ)))]
end BoundedGaps.Maynard
end
end
section
noncomputable section
open scoped Interval
namespace BoundedGaps.Maynard
lemma zcF0
  {x sigma t T : ℝ} (hx : 0 < x) (hT : 0 < T) (ht : T ≤ |t|) :
  ‖zb0 x
    ((sigma : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (x ^ sigma + 1) / T := by
 let s : ℂ := (sigma : ℂ) + (t : ℂ) * Complex.I
 have hTnorm : T ≤ ‖s‖ := by
  calc
   T ≤ |t| := ht
   _ = |s.im| := by simp [s]
   _ ≤ ‖s‖ := Complex.abs_im_le_norm s
 have hs : s ≠ 0 := by
  intro hs
  rw [hs, norm_zero] at hTnorm
  linarith
 rw [show (sigma : ℂ) + (t : ℂ) * Complex.I = s by rfl,
  zS0 hx hs,
  Complex.norm_div]
 have hnum : ‖(x : ℂ) ^ s - 1‖ ≤ x ^ sigma + 1 := by
  calc
   ‖(x : ℂ) ^ s - 1‖ ≤ ‖(x : ℂ) ^ s‖ + ‖1‖ := norm_sub_le _ _
   _ = x ^ sigma + 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp [s]
 calc
  ‖(x : ℂ) ^ s - 1‖ / ‖s‖ ≤ (x ^ sigma + 1) / ‖s‖ := by
   exact div_le_div_of_nonneg_right hnum (norm_nonneg s)
  _ ≤ (x ^ sigma + 1) / T := by
   exact div_le_div_of_nonneg_left (by positivity) hT hTnorm
lemma zft0
  {x sigma t T : ℝ} (hx : 2 ≤ x)
  (hsigma : sigma ≤ 1 + 1 / Real.log x)
  (hT : 0 < T) (ht : T ≤ |t|) :
  ‖zb0 x
    ((sigma : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 4 * x / T := by
 have hxpos : 0 < x := by linarith
 have hxone : 1 ≤ x := by linarith
 have hxne : x ≠ 1 := by linarith
 have hpow : x ^ sigma ≤ x ^ (1 + 1 / Real.log x) :=
  Real.rpow_le_rpow_of_exponent_le hxone hsigma
 have hnum : x ^ sigma + 1 ≤ 4 * x := by
  calc
   x ^ sigma + 1 ≤ x ^ (1 + 1 / Real.log x) + 1 :=
    add_le_add hpow le_rfl
   _ = x * Real.exp 1 + 1 := by
    rw [Real.rpow_add hxpos, Real.rpow_one, one_div,
     Real.rpow_inv_log hxpos hxne]
   _ ≤ x * 3 + x := by
    exact add_le_add
     (mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hxpos.le) hxone
   _ = 4 * x := by ring
 refine (zcF0 hxpos hT ht).trans ?_
 exact div_le_div_of_nonneg_right hnum hT.le
lemma zbt0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  {x a b t T K : ℝ} (hx : 2 ≤ x) (hab : a ≤ b)
  (hb : b ≤ 1 + 1 / Real.log x) (hT : 0 < T) (ht : T ≤ |t|)
  (hK : 0 ≤ K)
  (hIntegrable : IntervalIntegrable
   (fun r : ℝ => za0 chi x
    ((r : ℂ) + (t : ℂ) * Complex.I)) MeasureTheory.volume a b)
  (hLogDeriv : ∀ r ∈ Set.Icc a b,
   ‖logDeriv (DirichletCharacter.LFunction chi)
    ((r : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K) :
  ‖∫ r in a..b,
    za0 chi x
     ((r : ℂ) + (t : ℂ) * Complex.I)‖ ≤
   (4 * K * x / T) * (b - a) := by
 have hpoint : ∀ r ∈ Set.Icc a b,
   ‖za0 chi x
    ((r : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 4 * K * x / T := by
  intro r hr
  have hrUpper : r ≤ 1 + 1 / Real.log x := hr.2.trans hb
  have hkernel :=
   zft0
    hx hrUpper hT ht
  have hlog := hLogDeriv r hr
  rw [za0, norm_mul, norm_neg]
  calc
   ‖logDeriv (DirichletCharacter.LFunction chi)
     ((r : ℂ) + (t : ℂ) * Complex.I)‖ *
     ‖zb0 x
      ((r : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K * (4 * x / T) :=
    mul_le_mul hlog hkernel (norm_nonneg _) hK
   _ = 4 * K * x / T := by ring
 calc
  ‖∫ r in a..b,
    za0 chi x
     ((r : ℂ) + (t : ℂ) * Complex.I)‖ ≤
    ∫ r in a..b,
     ‖za0 chi x
      ((r : ℂ) + (t : ℂ) * Complex.I)‖ :=
   intervalIntegral.norm_integral_le_integral_norm hab
  _ ≤ ∫ _r in a..b, 4 * K * x / T :=
   intervalIntegral.integral_mono_on hab hIntegrable.norm
    intervalIntegrable_const hpoint
  _ = (4 * K * x / T) * (b - a) := by
   rw [intervalIntegral.integral_const]
   simp [smul_eq_mul]
   ring
end BoundedGaps.Maynard
end
end
section
namespace BoundedGaps.Maynard
open Complex Metric Set
open scoped BigOperators
noncomputable section
noncomputable def zl0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  (T U : ℝ) : Finset ℂ :=
 zC0 chi U \
  zC0 chi T
@[simp] theorem zcG0
  {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
  {T U : ℝ} (hT : 0 ≤ T) (hTU : T ≤ U) {rho : ℂ} :
  rho ∈ zl0 chi T U ↔
   zK0 chi rho ∧
    T < |rho.im| ∧ |rho.im| ≤ U := by
 rw [zl0, Finset.mem_sdiff,
  zG0,
  zG0,
  abs_of_nonneg hT, abs_of_nonneg (hT.trans hTU)]
 constructor
 ·rintro ⟨⟨hzero, hupper⟩, hnotLower⟩
  refine ⟨hzero, ?_, hupper⟩
  by_contra hlower
  exact hnotLower ⟨hzero, le_of_not_gt hlower⟩
 ·rintro ⟨hzero, hlower, hupper⟩
  refine ⟨⟨hzero, hupper⟩, ?_⟩
  rintro ⟨_, hlower'⟩
  exact (not_lt_of_ge hlower') hlower
lemma zfu0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  (x : ℝ) {T U : ℝ} (hT : 0 ≤ T) (hTU : T ≤ U) :
  zh0 chi x U -
    zh0 chi x T =
   ∑ rho ∈ zl0 chi T U,
    (analyticOrderNatAt
     (DirichletCharacter.LFunction chi) rho : ℂ) *
      zb0 x rho := by
 have hsubset :
   zC0 chi T ⊆
    zC0 chi U := by
  intro rho hrho
  rw [zG0] at hrho ⊢
  refine ⟨hrho.1, ?_⟩
  rw [abs_of_nonneg (hT.trans hTU)]
  have hrhoT : |rho.im| ≤ T := by
   simpa [abs_of_nonneg hT] using hrho.2
  exact hrhoT.trans hTU
 rw [zh0,
  zh0,
  zl0]
 exact (Finset.sum_sdiff_eq_sub hsubset).symm
lemma zK0.zbd0
  {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
  {rho : ℂ} (hrho : zK0 chi rho)
  {t : ℝ} (hheight : |rho.im - t| ≤ 1) :
  dist rho ((2 : ℂ) + t * Complex.I) ≤ 6 := by
 have hxabs : |rho.re - 2| ≤ (2 : ℝ) := by
  rw [abs_le]
  constructor <;> linarith [hrho.2.1, hrho.2.2]
 have hx : (rho.re - 2) ^ 2 ≤ (2 : ℝ) ^ 2 :=
  sq_le_sq.mpr (by simpa using hxabs)
 have hy : (rho.im - t) ^ 2 ≤ (1 : ℝ) ^ 2 :=
  sq_le_sq.mpr (by simpa using hheight)
 rw [Complex.dist_eq, Complex.norm_def, Real.sqrt_le_iff]
 constructor
 ·norm_num
 ·rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re,
   Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
   mul_one, sub_zero, Complex.sub_im, Complex.add_im]
  norm_num
  nlinarith
lemma zfv0
  {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
  {x T U : ℝ} (hx : 2 ≤ x) (hT : 2 ≤ T) {rho : ℂ}
  (hrho : rho ∈
   zl0 chi T U) :
  ‖zb0 x rho‖ ≤ 2 * x / T := by
 have hrhoU := (Finset.mem_sdiff.mp hrho).1
 have hzero :=
  (zG0.mp hrhoU).1
 have hheight : T ≤ |rho.im| := by
  have hrhoT := (Finset.mem_sdiff.mp hrho).2
  by_contra hnot
  apply hrhoT
  rw [zG0,
   abs_of_nonneg (show 0 ≤ T by linarith)]
  exact ⟨hzero, le_of_not_ge hnot⟩
 have hkernel :
   ‖zb0 x rho‖ ≤
    (x ^ rho.re + 1) / T := by
  simpa only [Complex.re_add_im] using
   (zcF0
    (x := x) (sigma := rho.re) (t := rho.im) (T := T)
    (by linarith) (by linarith) hheight)
 have hpow : x ^ rho.re ≤ x := by
  calc
   x ^ rho.re ≤ x ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hzero.2.2.le
   _ = x := Real.rpow_one x
 have hnum : x ^ rho.re + 1 ≤ 2 * x := by
  linarith [show (1 : ℝ) ≤ x by linarith]
 exact hkernel.trans
  (div_le_div_of_nonneg_right hnum (show 0 ≤ T by linarith))
theorem
  zfw0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  {x T U : ℝ} (hx : 2 ≤ x) (hT : 2 ≤ T)
  (hU : U ∈ Set.Icc T (T + 1)) :
  ‖zh0 chi x U -
    zh0 chi x T‖ ≤
   (2 * x / T) *
    ∑ rho ∈ zl0 chi T U,
     (analyticOrderNatAt
      (DirichletCharacter.LFunction chi) rho : ℝ) := by
 rw [zfu0
  chi x (show 0 ≤ T by linarith) hU.1]
 calc
  ‖∑ rho ∈ zl0 chi T U,
    (analyticOrderNatAt
     (DirichletCharacter.LFunction chi) rho : ℂ) *
      zb0 x rho‖ ≤
    ∑ rho ∈ zl0 chi T U,
     ‖(analyticOrderNatAt
      (DirichletCharacter.LFunction chi) rho : ℂ) *
       zb0 x rho‖ := norm_sum_le _ _
  _ ≤ ∑ rho ∈ zl0 chi T U,
    (analyticOrderNatAt
     (DirichletCharacter.LFunction chi) rho : ℝ) *
      (2 * x / T) := by
   apply Finset.sum_le_sum
   intro rho hrho
   rw [norm_mul, Complex.norm_natCast]
   exact mul_le_mul_of_nonneg_left
    (zfv0
     hx hT hrho) (Nat.cast_nonneg _)
  _ = (2 * x / T) *
    ∑ rho ∈ zl0 chi T U,
     (analyticOrderNatAt
      (DirichletCharacter.LFunction chi) rho : ℝ) := by
   rw [← Finset.sum_mul]
   ring
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
noncomputable section
lemma zcH0
  {α : Type*} (S : Finset α) (m : α → ℕ)
  (D₁ D₂ : α → ℤ)
  (hD₁finite : D₁.support.Finite) (hD₂finite : D₂.support.Finite)
  (hD₁nonneg : 0 ≤ D₁) (hD₂nonneg : 0 ≤ D₂)
  (hm : ∀ a ∈ S, (m a : ℤ) ≤ D₁ a + D₂ a) :
  (∑ a ∈ S, (m a : ℝ)) ≤
   ((∑ᶠ a, D₁ a : ℤ) : ℝ) + ((∑ᶠ a, D₂ a : ℤ) : ℝ) := by
 classical
 let K := (S ∪ hD₁finite.toFinset) ∪ hD₂finite.toFinset
 have hSK : S ⊆ K := by
  intro a ha
  simp [K, ha]
 have hD₁support : D₁.support ⊆ K := by
  intro a ha
  exact Finset.mem_union.mpr (.inl
   (Finset.mem_union.mpr (.inr (hD₁finite.mem_toFinset.mpr ha))))
 have hD₂support : D₂.support ⊆ K := by
  intro a ha
  exact Finset.mem_union.mpr (.inr (hD₂finite.mem_toFinset.mpr ha))
 have hInt : (∑ a ∈ S, (m a : ℤ)) ≤
   (∑ᶠ a, D₁ a : ℤ) + ∑ᶠ a, D₂ a := by
  calc
   (∑ a ∈ S, (m a : ℤ)) ≤
     ∑ a ∈ S, (D₁ a + D₂ a) := by
    apply Finset.sum_le_sum
    intro a ha
    exact hm a ha
   _ ≤ ∑ a ∈ K, (D₁ a + D₂ a) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hSK
    intro a _ _
    exact add_nonneg (hD₁nonneg a) (hD₂nonneg a)
   _ = (∑ a ∈ K, D₁ a) + ∑ a ∈ K, D₂ a := by
    rw [Finset.sum_add_distrib]
   _ = (∑ᶠ a, D₁ a : ℤ) + ∑ᶠ a, D₂ a := by
    rw [finsum_eq_sum_of_support_subset D₁ hD₁support,
     finsum_eq_sum_of_support_subset D₂ hD₂support]
 exact_mod_cast hInt
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Metric Set
open scoped BigOperators
noncomputable section
theorem
  zfx0 :
  ∃ A : ℕ, 37 ≤ A ∧
   ∀ (q : ℕ) [NeZero q], 1 < q →
    ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
     ∀ (T U : ℝ), 2 ≤ T → U ∈ Set.Icc T (T + 1) →
      (∑ rho ∈
        zl0 chi T U,
       (analyticOrderNatAt
        (DirichletCharacter.LFunction chi) rho : ℝ)) ≤
       4 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by
 obtain ⟨A, hA, hmass⟩ :=
  zbo0
 refine ⟨A, hA, ?_⟩
 intro q _ hq chi hchi T U hT hU
 let Dplus : ℂ → ℤ :=
  MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
   (closedBall ((2 : ℂ) + T * I) 6)
 let Dminus : ℂ → ℤ :=
  MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
   (closedBall ((2 : ℂ) + ((-T : ℝ) : ℂ) * I) 6)
 have hchiNe : chi ≠ 1 := zz0 hq chi hchi
 have hDplusFinite : Dplus.support.Finite := by
  simpa [Dplus] using zY0
   hchiNe ((2 : ℂ) + T * I) 6
 have hDminusFinite : Dminus.support.Finite := by
  simpa [Dminus] using zY0
   hchiNe ((2 : ℂ) + ((-T : ℝ) : ℂ) * I) 6
 have hDplusNonneg : 0 ≤ Dplus := by
  intro rho
  exact (zbl0 hchiNe
   (closedBall ((2 : ℂ) + T * I) 6)) rho
 have hDminusNonneg : 0 ≤ Dminus := by
  intro rho
  exact (zbl0 hchiNe
   (closedBall ((2 : ℂ) + ((-T : ℝ) : ℂ) * I) 6)) rho
 have hcoeff : ∀ rho ∈
   zl0 chi T U,
   (analyticOrderNatAt
     (DirichletCharacter.LFunction chi) rho : ℤ) ≤
    Dplus rho + Dminus rho := by
  intro rho hrho
  obtain ⟨hzero, hlower, hupper⟩ :=
   (zcG0
    (show 0 ≤ T by linarith) hU.1).mp hrho
  by_cases him : 0 ≤ rho.im
  ·rw [abs_of_nonneg him] at hlower hupper
   have hheight : |rho.im - T| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hU.2]
   have hdisk := hzero.zbd0 hheight
   have hDplus : Dplus rho =
     (analyticOrderNatAt
      (DirichletCharacter.LFunction chi) rho : ℤ) := by
    have happly := zco0 hq chi hchi T rho
    rw [if_pos hdisk] at happly
    simpa [Dplus] using happly
   rw [hDplus]
   exact le_add_of_nonneg_right (hDminusNonneg rho)
  ·have himNonpos : rho.im ≤ 0 := le_of_not_ge him
   rw [abs_of_nonpos himNonpos] at hlower hupper
   have hheight : |rho.im - (-T)| ≤ 1 := by
    rw [sub_neg_eq_add, abs_le]
    constructor <;> linarith [hU.2]
   have hdisk := hzero.zbd0 hheight
   have hDminus : Dminus rho =
     (analyticOrderNatAt
      (DirichletCharacter.LFunction chi) rho : ℤ) := by
    have happly := zco0 hq chi hchi (-T) rho
    rw [if_pos hdisk] at happly
    simpa [Dminus] using happly
   rw [hDminus]
   exact le_add_of_nonneg_left (hDplusNonneg rho)
 have hsubmass := zcH0
  (zl0 chi T U)
  (fun rho => analyticOrderNatAt
   (DirichletCharacter.LFunction chi) rho)
  Dplus Dminus hDplusFinite hDminusFinite
  hDplusNonneg hDminusNonneg hcoeff
 have hplus : ((∑ᶠ rho, Dplus rho : ℤ) : ℝ) ≤
   2 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by
  simpa [Dplus, abs_of_nonneg (show 0 ≤ T by linarith)] using
   hmass q hq chi hchi T
 have hminus : ((∑ᶠ rho, Dminus rho : ℤ) : ℝ) ≤
   2 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by
  simpa [Dminus, abs_of_nonneg (show 0 ≤ T by linarith)] using
   hmass q hq chi hchi (-T)
 calc
  (∑ rho ∈ zl0 chi T U,
    (analyticOrderNatAt
     (DirichletCharacter.LFunction chi) rho : ℝ)) ≤
    ((∑ᶠ rho, Dplus rho : ℤ) : ℝ) +
     ((∑ᶠ rho, Dminus rho : ℤ) : ℝ) := hsubmass
  _ ≤ 2 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) +
    2 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) :=
   add_le_add hplus hminus
  _ = 4 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by ring
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Metric Set
noncomputable section
private lemma zfy0
  (t : ℝ) (z : ℂ)
  (hz : z ∈ sphere ((2 : ℂ) + t * I) 12) :
  -(10 : ℝ) ≤ z.re ∧ z.re ≤ 14 ∧
   |z.im| + 2 ≤ 7 * (|t| + 2) ∧
    ‖z‖ ≤ 7 * (|t| + 2) := by
 have hdist : ‖z - ((2 : ℂ) + t * I)‖ = 12 := by
  simpa [mem_sphere, Complex.dist_eq] using hz
 have hre : |z.re - 2| ≤ 12 := by
  calc
   |z.re - 2| = |(z - ((2 : ℂ) + t * I)).re| := by simp
   _ ≤ ‖z - ((2 : ℂ) + t * I)‖ := Complex.abs_re_le_norm _
   _ = 12 := hdist
 have him : |z.im - t| ≤ 12 := by
  calc
   |z.im - t| = |(z - ((2 : ℂ) + t * I)).im| := by simp
   _ ≤ ‖z - ((2 : ℂ) + t * I)‖ := Complex.abs_im_le_norm _
   _ = 12 := hdist
 have hzIm : |z.im| ≤ |t| + 12 := by
  calc
   |z.im| = |(z.im - t) + t| := by rw [sub_add_cancel]
   _ ≤ |z.im - t| + |t| := abs_add_le _ _
   _ ≤ 12 + |t| := by linarith
   _ = |t| + 12 := by ring
 have hcenter : ‖(2 : ℂ) + t * I‖ ≤ 2 + |t| := by
  calc
   ‖(2 : ℂ) + t * I‖ ≤ ‖(2 : ℂ)‖ + ‖t * I‖ := norm_add_le _ _
   _ = 2 + |t| := by simp [Real.norm_eq_abs]
 have hnorm : ‖z‖ ≤ |t| + 14 := by
  calc
   ‖z‖ = ‖(z - ((2 : ℂ) + t * I)) + ((2 : ℂ) + t * I)‖ := by ring_nf
   _ ≤ ‖z - ((2 : ℂ) + t * I)‖ + ‖(2 : ℂ) + t * I‖ :=
    norm_add_le _ _
   _ ≤ 12 + (2 + |t|) := add_le_add (le_of_eq hdist) hcenter
   _ = |t| + 14 := by ring
 constructor
 ·rw [abs_le] at hre
  linarith
 constructor
 ·rw [abs_le] at hre
  linarith
 constructor
 ·linarith [abs_nonneg t]
 ·linarith [abs_nonneg t]
private lemma exists_pos_norm_riemannZeta₁_closedBall_one_le_radiusTwelve :
  ∃ C : ℝ, 0 < C ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
   ‖riemannZeta₁ z‖ ≤ C := by
 have hball : IsCompact (closedBall (0 : ℂ) 1) :=
  isCompact_closedBall (0 : ℂ) 1
 obtain ⟨C, hC⟩ := hball.exists_bound_of_continuousOn
  differentiable_riemannZeta₁.continuous.continuousOn
 refine ⟨max C 0 + 1, by linarith [le_max_right C 0], ?_⟩
 intro z hz
 exact (hC z hz).trans (by linarith [le_max_left C 0])
private lemma zfz0 (n : ℕ) :
  (n : ℝ) ≤ 2 ^ n := by
 induction n with
 | zero => norm_num
 | succ n ih =>
   rw [Nat.cast_succ, pow_succ]
   have hone : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
   nlinarith
lemma exists_nat_norm_riemannZeta₁_radiusTwelveSphere_le :
  ∃ E : ℕ, 1 ≤ E ∧
   ∀ (t : ℝ) (z : ℂ),
    z ∈ sphere ((2 : ℂ) + t * I) 12 →
     ‖riemannZeta₁ z‖ ≤ (|t| + 2) ^ E := by
 obtain ⟨Ccompact, _hCcompact, hcompact⟩ :=
  exists_pos_norm_riemannZeta₁_closedBall_one_le_radiusTwelve
 obtain ⟨Cgamma, hCgamma, hgamma⟩ :=
  zbz0
 let K : ℝ := max Ccompact (8 * Cgamma * 7 ^ 11)
 obtain ⟨n : ℕ, hn⟩ := exists_nat_ge K
 refine ⟨n + 21, by omega, ?_⟩
 intro t z hz
 obtain ⟨hzlo, _hzhi, hzheight, hznorm⟩ :=
  zfy0 t z hz
 let T : ℝ := |t| + 2
 have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg t]
 have hT1 : (1 : ℝ) ≤ T := one_le_two.trans hT2
 have hT0 : (0 : ℝ) ≤ T := zero_le_one.trans hT1
 have hzsub : ‖z - 1‖ ≤ 8 * T := by
  calc
   ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
   _ ≤ 7 * T + 1 := add_le_add (by simpa [T] using hznorm) (by norm_num)
   _ ≤ 8 * T := by linarith
 have hKpow : K ≤ T ^ n := by
  calc
   K ≤ (n : ℝ) := hn
   _ ≤ 2 ^ n := zfz0 n
   _ ≤ T ^ n := pow_le_pow_left₀ (by norm_num) hT2 n
 have h120 : (120 : ℝ) ≤ T ^ 7 := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT2 7
  norm_num at h ⊢
  linarith
 by_cases hright : (1 / 2 : ℝ) ≤ z.re
 ·have habel := norm_riemannZeta₁_le_abel z (by linarith)
  have hrightBound : ‖riemannZeta₁ z‖ ≤ T ^ 9 := by
   calc
    ‖riemannZeta₁ z‖ ≤ ‖z‖ + ‖z‖ * ‖z - 1‖ / z.re := habel
    _ ≤ 7 * T + (7 * T) * (8 * T) / (1 / 2 : ℝ) := by gcongr
    _ = 7 * T + 112 * T ^ 2 := by ring
    _ ≤ 120 * T ^ 2 := by nlinarith [sq_nonneg T]
    _ ≤ T ^ 7 * T ^ 2 :=
     mul_le_mul_of_nonneg_right h120 (sq_nonneg T)
    _ = T ^ 9 := by ring
  exact hrightBound.trans (pow_le_pow_right₀ hT1 (by omega))
 ·have hzleft : z.re ≤ (1 / 2 : ℝ) := le_of_not_ge hright
  by_cases hzsmall : ‖z‖ ≤ 1
  ·have hzball : z ∈ closedBall (0 : ℂ) 1 := by
    simpa [mem_closedBall, dist_zero_right] using hzsmall
   calc
    ‖riemannZeta₁ z‖ ≤ Ccompact := hcompact z hzball
    _ ≤ K := le_max_left _ _
    _ ≤ T ^ n := hKpow
    _ ≤ T ^ (n + 21) := pow_le_pow_right₀ hT1 (by omega)
  ·have hz0 : z ≠ 0 := by
    intro h
    subst z
    simp at hzsmall
   have hreflect := riemannZeta₁_eq_reflection_of_re_le z hz0 hzleft
   have hreflectNorm : ‖1 - z‖ ≤ 8 * T := by
    rw [show 1 - z = -(z - 1) by ring, norm_neg]
    exact hzsub
   have hreflectSub : ‖(1 - z) - 1‖ ≤ 7 * T := by
    simpa only [sub_sub_cancel_left, norm_neg] using
     (show ‖z‖ ≤ 7 * T by simpa [T] using hznorm)
   have hreflectAbel :=
    norm_riemannZeta₁_le_abel (1 - z) (by simp; linarith)
   have hreflectBound : ‖riemannZeta₁ (1 - z)‖ ≤ T ^ 9 := by
    calc
     ‖riemannZeta₁ (1 - z)‖ ≤
       ‖1 - z‖ + ‖1 - z‖ * ‖(1 - z) - 1‖ / (1 - z).re :=
      hreflectAbel
     _ ≤ 8 * T + (8 * T) * (7 * T) / (1 / 2 : ℝ) := by
      gcongr
      ·simp
       linarith
     _ = 8 * T + 112 * T ^ 2 := by ring
     _ ≤ 120 * T ^ 2 := by nlinarith [sq_nonneg T]
     _ ≤ T ^ 7 * T ^ 2 :=
      mul_le_mul_of_nonneg_right h120 (sq_nonneg T)
     _ = T ^ 9 := by ring
   have hratio : ‖(1 - z) / z‖ ≤ 8 * T := by
    rw [norm_div]
    have hzOne : (1 : ℝ) ≤ ‖z‖ := le_of_not_ge hzsmall
    exact (div_le_iff₀ (norm_pos_iff.mpr hz0)).2 (by
     calc
      ‖1 - z‖ ≤ 8 * T := hreflectNorm
      _ ≤ 8 * T * ‖z‖ :=
       le_mul_of_one_le_right (by positivity) hzOne)
   have hgamma' := hgamma 1 (1 : DirichletCharacter ℂ 1) z hzlo hzleft
   have hgammaBound :
     ‖DirichletCharacter.gammaFactor
        (1 : DirichletCharacter ℂ 1)⁻¹ (1 - z) /
       DirichletCharacter.gammaFactor
        (1 : DirichletCharacter ℂ 1) z‖ ≤
      Cgamma * (7 * T) ^ 11 := by
    exact hgamma'.trans (mul_le_mul_of_nonneg_left
     (pow_le_pow_left₀ (by positivity)
      (by simpa [T] using hzheight) 11) hCgamma.le)
   have hinvOne : (1 : DirichletCharacter ℂ 1)⁻¹ = 1 := inv_one
   rw [hinvOne] at hgammaBound
   rw [hreflect, norm_mul, norm_mul]
   calc
    ‖(1 - z) / z‖ * ‖riemannZeta₁ (1 - z)‖ *
       ‖DirichletCharacter.gammaFactor
          (1 : DirichletCharacter ℂ 1) (1 - z) /
        DirichletCharacter.gammaFactor
          (1 : DirichletCharacter ℂ 1) z‖ ≤
      (8 * T) * T ^ 9 * (Cgamma * (7 * T) ^ 11) := by gcongr
    _ = (8 * Cgamma * 7 ^ 11) * T ^ 21 := by ring
    _ ≤ K * T ^ 21 :=
     mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hT0 21)
    _ ≤ T ^ n * T ^ 21 :=
     mul_le_mul_of_nonneg_right hKpow (pow_nonneg hT0 21)
    _ = T ^ (n + 21) := by rw [pow_add]
lemma exists_nat_norm_riemannZeta₁_radiusTwelveSphere_le_exp_mul_center :
  ∃ A : ℕ, 37 ≤ A ∧
   ∀ (t : ℝ) (z : ℂ),
    z ∈ sphere ((2 : ℂ) + t * I) 12 →
     ‖riemannZeta₁ z‖ ≤
      Real.exp ((A : ℝ) * Real.log (|t| + 2)) *
       ‖riemannZeta₁ ((2 : ℂ) + t * I)‖ := by
 obtain ⟨E, _hE, habsolute⟩ :=
  exists_nat_norm_riemannZeta₁_radiusTwelveSphere_le
 let A := max 37 (E + 2)
 refine ⟨A, Nat.le_max_left 37 (E + 2), ?_⟩
 intro t z hz
 let c : ℂ := (2 : ℂ) + t * I
 let T : ℝ := |t| + 2
 have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg t]
 have hTpos : 0 < T := zero_lt_two.trans_le hT2
 have hc1 : c ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  simp [c] at this
 have hzeta : riemannZeta c ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re (by simp [c])
 have hcenter : riemannZeta₁ c = (c - 1) * riemannZeta c := by
  rw [riemannZeta_eq_inv_sub_mul hc1]
  field_simp
 have hcsubNorm : (1 : ℝ) ≤ ‖c - 1‖ := by
  rw [show c - 1 = (1 : ℂ) + t * I by dsimp [c]; ring]
  simpa using Complex.abs_re_le_norm ((1 : ℂ) + t * I)
 have hcsubInv : ‖(c - 1)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  exact inv_le_one₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hc1)) |>.2 hcsubNorm
 have hzetaInv : ‖(riemannZeta c)⁻¹‖ ≤ 3 := by
  have h := zbc0
   (1 : DirichletCharacter ℂ 1) t
  simpa [DirichletCharacter.LFunction_modOne_eq, c] using h
 have hcenterInv : ‖(riemannZeta₁ c)⁻¹‖ ≤ 3 := by
  rw [hcenter, mul_inv_rev, norm_mul]
  nlinarith [mul_le_mul hcsubInv hzetaInv (norm_nonneg _)
   (by norm_num : (0 : ℝ) ≤ 1)]
 have hcenterNe : riemannZeta₁ c ≠ 0 := by
  rw [hcenter]
  exact mul_ne_zero (sub_ne_zero.mpr hc1) hzeta
 have honeCenter : (1 : ℝ) ≤ 3 * ‖riemannZeta₁ c‖ := by
  calc
   (1 : ℝ) = ‖(riemannZeta₁ c)⁻¹ * riemannZeta₁ c‖ := by
    rw [inv_mul_cancel₀ hcenterNe, norm_one]
   _ = ‖(riemannZeta₁ c)⁻¹‖ * ‖riemannZeta₁ c‖ := norm_mul _ _
   _ ≤ 3 * ‖riemannZeta₁ c‖ :=
    mul_le_mul_of_nonneg_right hcenterInv (norm_nonneg _)
 have hTcenter : (1 : ℝ) ≤ T ^ 2 * ‖riemannZeta₁ c‖ := by
  exact honeCenter.trans (mul_le_mul_of_nonneg_right
   (by nlinarith [sq_nonneg T]) (norm_nonneg _))
 have habs : ‖riemannZeta₁ z‖ ≤ T ^ E := by
  simpa [T, c] using habsolute t z (by simpa [c] using hz)
 have hEA : E + 2 ≤ A := Nat.le_max_right 37 (E + 2)
 have hpowEA : T ^ (E + 2) ≤ T ^ A :=
  pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ T) hEA
 have hexp : Real.exp ((A : ℝ) * Real.log T) = T ^ A := by
  rw [Real.exp_nat_mul, Real.exp_log hTpos]
 calc
  ‖riemannZeta₁ z‖ ≤ T ^ E := habs
  _ = T ^ E * 1 := by ring
  _ ≤ T ^ E * (T ^ 2 * ‖riemannZeta₁ c‖) :=
   mul_le_mul_of_nonneg_left hTcenter (pow_nonneg hTpos.le E)
  _ = T ^ (E + 2) * ‖riemannZeta₁ c‖ := by rw [pow_add]; ring
  _ ≤ T ^ A * ‖riemannZeta₁ c‖ :=
   mul_le_mul_of_nonneg_right hpowEA (norm_nonneg _)
  _ = Real.exp ((A : ℝ) * Real.log T) * ‖riemannZeta₁ c‖ := by rw [hexp]
  _ = Real.exp ((A : ℝ) * Real.log (|t| + 2)) *
    ‖riemannZeta₁ ((2 : ℂ) + t * I)‖ := rfl
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Metric Set
noncomputable section
private lemma analyticOnNhd_riemannZeta₁_fixedDisk :
  AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
 fun z _ => differentiable_riemannZeta₁.analyticAt z
private lemma analyticOrderAt_riemannZeta₁_ne_top_fixedDisk (s : ℂ) :
  analyticOrderAt riemannZeta₁ s ≠ ⊤ := by
 rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s
  (fun z => analyticOnNhd_riemannZeta₁_fixedDisk z (mem_univ z))]
 intro hzero
 have hone := congrFun hzero 1
 rw [riemannZeta₁_one] at hone
 exact one_ne_zero hone
lemma divisor_riemannZeta₁_apply_eq_analyticOrderNatAt
  {U : Set ℂ} {s : ℂ} (hsU : s ∈ U) :
  MeromorphicOn.divisor riemannZeta₁ U s =
   (analyticOrderNatAt riemannZeta₁ s : ℤ) := by
 rw [MeromorphicOn.AnalyticOnNhd.divisor_apply
  (analyticOnNhd_riemannZeta₁_fixedDisk.mono (Set.subset_univ U)) hsU]
 have hfinite := analyticOrderAt_riemannZeta₁_ne_top_fixedDisk s
 rw [← Nat.cast_analyticOrderNatAt hfinite, ENat.map_natCast,
  WithTop.untop₀_coe]
lemma mem_support_divisor_riemannZeta₁_iff
  {U : Set ℂ} {s : ℂ} (hsU : s ∈ U) :
  s ∈ (MeromorphicOn.divisor riemannZeta₁ U).support ↔
   riemannZeta₁ s = 0 := by
 rw [Function.mem_support,
  MeromorphicOn.AnalyticOnNhd.divisor_apply
   (analyticOnNhd_riemannZeta₁_fixedDisk.mono (Set.subset_univ U)) hsU]
 have htop := analyticOrderAt_riemannZeta₁_ne_top_fixedDisk s
 lift analyticOrderAt riemannZeta₁ s to ℕ using htop with n hn
 simp only [ENat.map_natCast, WithTop.untop₀_coe]
 constructor
 ·intro hnInt
  have hnNat : n ≠ 0 := by exact_mod_cast hnInt
  have horder : analyticOrderAt riemannZeta₁ s ≠ 0 := by
   rw [← hn]
   exact_mod_cast hnNat
  exact (differentiable_riemannZeta₁.analyticAt s
   |>.analyticOrderAt_ne_zero).mp horder
 ·intro hzero
  have horder : analyticOrderAt riemannZeta₁ s ≠ 0 :=
   (differentiable_riemannZeta₁.analyticAt s
    |>.analyticOrderAt_ne_zero).mpr hzero
  rw [← hn] at horder
  exact_mod_cast horder
lemma divisor_riemannZeta₁_nonneg (U : Set ℂ) :
  0 ≤ MeromorphicOn.divisor riemannZeta₁ U :=
 MeromorphicOn.AnalyticOnNhd.divisor_nonneg
  (analyticOnNhd_riemannZeta₁_fixedDisk.mono (Set.subset_univ U))
lemma divisor_riemannZeta₁_closedBall_support_finite (c : ℂ) (R : ℝ) :
  (MeromorphicOn.divisor riemannZeta₁
   (closedBall c R)).support.Finite :=
 (analyticOnNhd_riemannZeta₁_fixedDisk.mono
   (Set.subset_univ (closedBall c R))).meromorphicOn
  |>.divisor_support_finite_of_subset (isCompact_closedBall c R)
   Set.Subset.rfl
lemma zcI0
  (s : ℂ) (hsOne : s ≠ 1) (hsZero : riemannZeta s ≠ 0) :
  -logDeriv riemannZeta s =
   (s - 1)⁻¹ - logDeriv riemannZeta₁ s := by
 have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hsOne
 have hzetaOne : riemannZeta₁ s ≠ 0 := by
  intro hzero
  have hfactor := riemannZeta_eq_inv_sub_mul hsOne
  rw [hzero, mul_zero] at hfactor
  exact hsZero hfactor
 rw [logDeriv_apply, logDeriv_apply,
  deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hsOne,
  riemannZeta_eq_inv_sub_mul hsOne]
 field_simp [hsub, hzetaOne]
 ring
theorem
  exists_nat_norm_logDeriv_riemannZeta₁_sub_radiusSix_divisor_finsum_le :
  ∃ A : ℕ, 37 ≤ A ∧
   ∀ (t : ℝ) (s : ℂ),
    s ∈ closedBall ((2 : ℂ) + t * I) 3 →
     riemannZeta₁ s ≠ 0 →
      ‖logDeriv riemannZeta₁ s -
        ∑ᶠ rho : ℂ,
         ((MeromorphicOn.divisor riemannZeta₁
          (closedBall ((2 : ℂ) + t * I) 6)) rho : ℂ) /
           (s - rho)‖ ≤
       16 * ((A : ℝ) * Real.log (|t| + 2)) / 3 := by
 obtain ⟨A, hA, hgrowth⟩ :=
  exists_nat_norm_riemannZeta₁_radiusTwelveSphere_le_exp_mul_center
 refine ⟨A, hA, ?_⟩
 intro t s hs hfs
 let c : ℂ := (2 : ℂ) + t * I
 let T : ℝ := |t| + 2
 let M : ℝ := (A : ℝ) * Real.log T
 have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg t]
 have hM : 0 ≤ M :=
  mul_nonneg (Nat.cast_nonneg A) (Real.log_nonneg (by linarith))
 have hf : AnalyticOnNhd ℂ riemannZeta₁ (closedBall c (4 * (3 : ℝ))) :=
  analyticOnNhd_riemannZeta₁_fixedDisk.mono
   (Set.subset_univ (closedBall c (4 * (3 : ℝ))))
 have hcOne : c ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  simp [c] at hre
 have hzeta : riemannZeta c ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re (by simp [c])
 have hc : riemannZeta₁ c ≠ 0 := by
  intro hzero
  have hfactor := riemannZeta_eq_inv_sub_mul hcOne
  rw [hzero, mul_zero] at hfactor
  exact hzeta hfactor
 have hbound : ∀ z ∈ sphere c (4 * (3 : ℝ)),
   ‖riemannZeta₁ z‖ ≤ Real.exp M * ‖riemannZeta₁ c‖ := by
  intro z hz
  norm_num at hz
  simpa [c, M, T] using hgrowth t z (by simpa [c] using hz)
 have hfixed := zcn0
  (f := riemannZeta₁) (c := c) (s := s) (R := (3 : ℝ)) (M := M)
  (by norm_num) hM hf hc hbound (by simpa [c] using hs) hfs
 rw [show (2 : ℝ) * 3 = 6 by norm_num] at hfixed
 simpa [M, T, mul_assoc] using hfixed
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Metric Set
noncomputable section
lemma exists_nat_finsum_divisor_riemannZeta₁_radiusSix_le :
  ∃ A : ℕ, 37 ≤ A ∧
   ∀ t : ℝ,
    ((∑ᶠ rho : ℂ,
      MeromorphicOn.divisor riemannZeta₁
       (closedBall ((2 : ℂ) + t * I) 6) rho : ℤ) : ℝ) ≤
     2 * (A : ℝ) * Real.log (|t| + 2) := by
 obtain ⟨A, hA, hgrowth⟩ :=
  exists_nat_norm_riemannZeta₁_radiusTwelveSphere_le_exp_mul_center
 refine ⟨A, hA, ?_⟩
 intro t
 let c : ℂ := (2 : ℂ) + t * I
 let T : ℝ := |t| + 2
 let K : ℝ := (A : ℝ) * Real.log T
 let M : ℝ := Real.exp K * ‖riemannZeta₁ c‖
 have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg t]
 have hT1 : (1 : ℝ) ≤ T := by linarith
 have hcOne : c ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  simp [c] at hre
 have hzeta : riemannZeta c ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re (by simp [c])
 have hcenter : riemannZeta₁ c = (c - 1) * riemannZeta c := by
  rw [riemannZeta_eq_inv_sub_mul hcOne]
  field_simp
 have hcsubNorm : (1 : ℝ) ≤ ‖c - 1‖ := by
  rw [show c - 1 = (1 : ℂ) + t * I by dsimp [c]; ring]
  simpa using Complex.abs_re_le_norm ((1 : ℂ) + t * I)
 have hcsubInv : ‖(c - 1)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  exact inv_le_one₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hcOne)) |>.2
   hcsubNorm
 have hzetaInv : ‖(riemannZeta c)⁻¹‖ ≤ 3 := by
  have h := zbc0
   (1 : DirichletCharacter ℂ 1) t
  simpa [DirichletCharacter.LFunction_modOne_eq, c] using h
 have hcenterInv : ‖(riemannZeta₁ c)⁻¹‖ ≤ 3 := by
  rw [hcenter, mul_inv_rev, norm_mul]
  nlinarith [mul_le_mul hcsubInv hzetaInv (norm_nonneg _)
   (by norm_num : (0 : ℝ) ≤ 1)]
 have hc : riemannZeta₁ c ≠ 0 := by
  rw [hcenter]
  exact mul_ne_zero (sub_ne_zero.mpr hcOne) hzeta
 have honeCenter : (1 : ℝ) ≤ 3 * ‖riemannZeta₁ c‖ := by
  calc
   (1 : ℝ) = ‖(riemannZeta₁ c)⁻¹ * riemannZeta₁ c‖ := by
    rw [inv_mul_cancel₀ hc, norm_one]
   _ = ‖(riemannZeta₁ c)⁻¹‖ * ‖riemannZeta₁ c‖ := norm_mul _ _
   _ ≤ 3 * ‖riemannZeta₁ c‖ :=
    mul_le_mul_of_nonneg_right hcenterInv (norm_nonneg _)
 have hKnonneg : 0 ≤ K :=
  mul_nonneg (Nat.cast_nonneg A) (Real.log_nonneg hT1)
 have hexp : Real.exp K = T ^ A := by
  dsimp [K]
  rw [Real.exp_nat_mul, Real.exp_log (by linarith : 0 < T)]
 have hthreeExp : (3 : ℝ) ≤ Real.exp K := by
  rw [hexp]
  have h2A : (2 : ℝ) ^ 2 ≤ T ^ A := by
   calc
    (2 : ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by norm_num) hT2 2
    _ ≤ T ^ A := pow_le_pow_right₀ hT1 (by omega)
  norm_num at h2A ⊢
  linarith
 have hM : 1 ≤ M := by
  calc
   (1 : ℝ) ≤ 3 * ‖riemannZeta₁ c‖ := honeCenter
   _ ≤ Real.exp K * ‖riemannZeta₁ c‖ :=
    mul_le_mul_of_nonneg_right hthreeExp (norm_nonneg _)
   _ = M := rfl
 have hf : AnalyticOnNhd ℂ riemannZeta₁ (closedBall c |(12 : ℝ)|) :=
  fun z _ => differentiable_riemannZeta₁.analyticAt z
 have hbound : ∀ z ∈ sphere c |(12 : ℝ)|, ‖riemannZeta₁ z‖ ≤ M := by
  intro z hz
  simpa [M, K, T, c] using hgrowth t z (by simpa using hz)
 have hjensen := hf.sum_divisor_le
  (r := (6 : ℝ)) (R := (12 : ℝ)) (M := M)
  (by norm_num) (by norm_num) hM hc hbound
 rw [show |(6 : ℝ)| = 6 by norm_num] at hjensen
 norm_num at hjensen
 have hratio : M / ‖riemannZeta₁ c‖ = Real.exp K := by
  dsimp [M]
  exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hc)
 have hquot : K / Real.log 2 ≤ 2 * K := by
  apply (div_le_iff₀ (by positivity : 0 < Real.log 2)).2
  nlinarith [Real.log_two_gt_d9]
 calc
  ((∑ᶠ rho : ℂ,
    MeromorphicOn.divisor riemannZeta₁
     (closedBall ((2 : ℂ) + t * I) 6) rho : ℤ) : ℝ) ≤
    Real.log (M / ‖riemannZeta₁ c‖) / Real.log 2 := by
     simpa [c] using hjensen
  _ = K / Real.log 2 := by rw [hratio, Real.log_exp]
  _ ≤ 2 * K := hquot
  _ = 2 * (A : ℝ) * Real.log (|t| + 2) := by
   simp [K, T]
   ring
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Filter Metric Set
open scoped BigOperators Topology
noncomputable section
lemma analyticOrderNatAt_LFunction_modOne_eq_riemannZeta₁_of_ne_one
  {rho : ℂ} (hrho : rho ≠ 1) :
  analyticOrderNatAt
    (DirichletCharacter.LFunction
     (1 : DirichletCharacter ℂ 1)) rho =
   analyticOrderNatAt riemannZeta₁ rho := by
 rw [DirichletCharacter.LFunction_modOne_eq]
 have heq : riemannZeta₁ =ᶠ[𝓝 rho]
   fun s => (s - 1) * riemannZeta s := by
  filter_upwards [eventually_ne_nhds hrho] with s hs
  rw [riemannZeta_eq_inv_sub_mul hs]
  field_simp [sub_ne_zero.mpr hs]
 have hlinear : AnalyticAt ℂ (fun s : ℂ => s - 1) rho := by fun_prop
 have hzeta : AnalyticAt ℂ riemannZeta rho :=
  analyticOn_riemannZeta rho (by simpa using hrho)
 have horder :
   analyticOrderAt riemannZeta₁ rho =
    analyticOrderAt riemannZeta rho := by
  calc
   analyticOrderAt riemannZeta₁ rho =
     analyticOrderAt (fun s => (s - 1) * riemannZeta s) rho :=
    analyticOrderAt_congr heq
   _ = analyticOrderAt (fun s : ℂ => s - 1) rho +
     analyticOrderAt riemannZeta rho :=
    analyticOrderAt_mul hlinear hzeta
   _ = 0 + analyticOrderAt riemannZeta rho := by
    rw [hlinear.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hrho)]
   _ = analyticOrderAt riemannZeta rho := zero_add _
 exact congrArg ENat.toNat horder.symm
theorem
  zfA0 :
  ∃ A : ℕ, 37 ≤ A ∧
   ∀ (T U : ℝ), 2 ≤ T → U ∈ Set.Icc T (T + 1) →
    (∑ rho ∈ zl0
      (1 : DirichletCharacter ℂ 1) T U,
     (analyticOrderNatAt
      (DirichletCharacter.LFunction
       (1 : DirichletCharacter ℂ 1)) rho : ℝ)) ≤
     4 * (A : ℝ) * Real.log (T + 2) := by
 obtain ⟨A, hA, hmass⟩ :=
  exists_nat_finsum_divisor_riemannZeta₁_radiusSix_le
 refine ⟨A, hA, ?_⟩
 intro T U hT hU
 let Dplus : ℂ → ℤ :=
  MeromorphicOn.divisor riemannZeta₁
   (closedBall ((2 : ℂ) + T * I) 6)
 let Dminus : ℂ → ℤ :=
  MeromorphicOn.divisor riemannZeta₁
   (closedBall ((2 : ℂ) + ((-T : ℝ) : ℂ) * I) 6)
 have hDplusFinite : Dplus.support.Finite := by
  simpa [Dplus] using divisor_riemannZeta₁_closedBall_support_finite
   ((2 : ℂ) + T * I) 6
 have hDminusFinite : Dminus.support.Finite := by
  simpa [Dminus] using divisor_riemannZeta₁_closedBall_support_finite
   ((2 : ℂ) + ((-T : ℝ) : ℂ) * I) 6
 have hDplusNonneg : 0 ≤ Dplus := by
  intro rho
  exact (divisor_riemannZeta₁_nonneg
   (closedBall ((2 : ℂ) + T * I) 6)) rho
 have hDminusNonneg : 0 ≤ Dminus := by
  intro rho
  exact (divisor_riemannZeta₁_nonneg
   (closedBall ((2 : ℂ) + ((-T : ℝ) : ℂ) * I) 6)) rho
 have hcoeff : ∀ rho ∈ zl0
   (1 : DirichletCharacter ℂ 1) T U,
   (analyticOrderNatAt
     (DirichletCharacter.LFunction
      (1 : DirichletCharacter ℂ 1)) rho : ℤ) ≤
    Dplus rho + Dminus rho := by
  intro rho hrho
  obtain ⟨hzero, hlower, hupper⟩ :=
   (zcG0
    (show 0 ≤ T by linarith) hU.1).mp hrho
  have hrhoOne : rho ≠ 1 := by
   intro hrho
   have hre := congrArg Complex.re hrho
   norm_num at hre
   linarith [hzero.2.2]
  have horder :=
   analyticOrderNatAt_LFunction_modOne_eq_riemannZeta₁_of_ne_one hrhoOne
  by_cases him : 0 ≤ rho.im
  ·rw [abs_of_nonneg him] at hlower hupper
   have hheight : |rho.im - T| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hU.2]
   have hdisk := hzero.zbd0 hheight
   have hDplus : Dplus rho =
     (analyticOrderNatAt riemannZeta₁ rho : ℤ) := by
    dsimp [Dplus]
    exact divisor_riemannZeta₁_apply_eq_analyticOrderNatAt
     (mem_closedBall.mpr hdisk)
   rw [horder, hDplus]
   exact le_add_of_nonneg_right (hDminusNonneg rho)
  ·have himNonpos : rho.im ≤ 0 := le_of_not_ge him
   rw [abs_of_nonpos himNonpos] at hlower hupper
   have hheight : |rho.im - (-T)| ≤ 1 := by
    rw [sub_neg_eq_add, abs_le]
    constructor <;> linarith [hU.2]
   have hdisk := hzero.zbd0 hheight
   have hDminus : Dminus rho =
     (analyticOrderNatAt riemannZeta₁ rho : ℤ) := by
    dsimp [Dminus]
    exact divisor_riemannZeta₁_apply_eq_analyticOrderNatAt
     (mem_closedBall.mpr hdisk)
   rw [horder, hDminus]
   exact le_add_of_nonneg_left (hDplusNonneg rho)
 have hsubmass := zcH0
  (zl0
   (1 : DirichletCharacter ℂ 1) T U)
  (fun rho => analyticOrderNatAt
   (DirichletCharacter.LFunction
    (1 : DirichletCharacter ℂ 1)) rho)
  Dplus Dminus hDplusFinite hDminusFinite
  hDplusNonneg hDminusNonneg hcoeff
 have hplus : ((∑ᶠ rho, Dplus rho : ℤ) : ℝ) ≤
   2 * (A : ℝ) * Real.log (T + 2) := by
  simpa [Dplus, abs_of_nonneg (show 0 ≤ T by linarith)] using hmass T
 have hminus : ((∑ᶠ rho, Dminus rho : ℤ) : ℝ) ≤
   2 * (A : ℝ) * Real.log (T + 2) := by
  simpa [Dminus, abs_of_nonneg (show 0 ≤ T by linarith)] using hmass (-T)
 calc
  (∑ rho ∈ zl0
    (1 : DirichletCharacter ℂ 1) T U,
   (analyticOrderNatAt
    (DirichletCharacter.LFunction
     (1 : DirichletCharacter ℂ 1)) rho : ℝ)) ≤
    ((∑ᶠ rho, Dplus rho : ℤ) : ℝ) +
     ((∑ᶠ rho, Dminus rho : ℤ) : ℝ) := hsubmass
  _ ≤ 2 * (A : ℝ) * Real.log (T + 2) +
    2 * (A : ℝ) * Real.log (T + 2) := add_le_add hplus hminus
  _ = 4 * (A : ℝ) * Real.log (T + 2) := by ring
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Set
open scoped BigOperators
noncomputable section
theorem
  zfB0 :
  ∃ A : ℕ, 37 ≤ A ∧
   ∀ (q : ℕ) [NeZero q]
    (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
     ∀ (T U : ℝ), 2 ≤ T → U ∈ Set.Icc T (T + 1) →
      (∑ rho ∈
        zl0 chi T U,
       (analyticOrderNatAt
        (DirichletCharacter.LFunction chi) rho : ℝ)) ≤
       4 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by
 obtain ⟨Ap, hAp, hprimitive⟩ :=
  zfx0
 obtain ⟨Az, hAz, hzeta⟩ :=
  zfA0
 let A := max Ap Az
 refine ⟨A, hAp.trans (Nat.le_max_left Ap Az), ?_⟩
 intro q _ chi hchi T U hT hU
 have hlogNonneg : 0 ≤ Real.log ((q : ℝ) * (T + 2)) := by
  apply Real.log_nonneg
  have hq : (1 : ℝ) ≤ q := by
   exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  nlinarith [mul_le_mul hq
   (show (1 : ℝ) ≤ T + 2 by linarith)
   (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ q)]
 by_cases hqOne : q = 1
 ·subst q
  have hchiOne : chi = (1 : DirichletCharacter ℂ 1) :=
   Subsingleton.elim _ _
  subst chi
  have hz := hzeta T U hT hU
  have hAzA : (Az : ℝ) ≤ A := by
   exact_mod_cast Nat.le_max_right Ap Az
  simpa only [Nat.cast_one, one_mul] using
   hz.trans (by nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T + 2)])
 ·have hq : 1 < q := by
   have hqpos := Nat.pos_of_ne_zero (NeZero.ne q)
   omega
  have hp := hprimitive q hq chi hchi T U hT hU
  have hApA : (Ap : ℝ) ≤ A := by
   exact_mod_cast Nat.le_max_left Ap Az
  exact hp.trans (by nlinarith)
theorem
  zfC0 :
  ∃ A : ℕ, 37 ≤ A ∧
   ∀ (q : ℕ) [NeZero q]
    (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
     ∀ (x T U : ℝ), 2 ≤ T → T ≤ x →
      U ∈ Set.Icc T (T + 1) →
       ‖zh0 chi x U -
         zh0 chi x T‖ ≤
        32 * (A : ℝ) *
         zd0 x q T := by
 obtain ⟨A, hA, hmass⟩ :=
  zfB0
 refine ⟨A, hA, ?_⟩
 intro q _ chi hchi x T U hT hTx hU
 let L : ℝ := Real.log ((q : ℝ) * x)
 let M : ℝ := Real.log ((q : ℝ) * (T + 2))
 have hx : 2 ≤ x := hT.trans hTx
 have hxpos : 0 < x := by linarith
 have hTpos : 0 < T := by linarith
 have hq : (1 : ℝ) ≤ q := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
 have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hq
 have hqxPos : 0 < (q : ℝ) * x := mul_pos (by linarith) hxpos
 have hT2xSq : T + 2 ≤ x ^ 2 := by
  have hproduct : 0 ≤ (x - 2) * (x + 1) :=
   mul_nonneg (sub_nonneg.mpr hx) (by linarith)
  nlinarith
 have hqSq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
  nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq)]
 have hscale : (q : ℝ) * (T + 2) ≤ ((q : ℝ) * x) ^ 2 := by
  calc
   (q : ℝ) * (T + 2) ≤ (q : ℝ) * x ^ 2 :=
    mul_le_mul_of_nonneg_left hT2xSq hq0
   _ ≤ (q : ℝ) ^ 2 * x ^ 2 :=
    mul_le_mul_of_nonneg_right hqSq (sq_nonneg x)
   _ = ((q : ℝ) * x) ^ 2 := by ring_nf
 have hMle : M ≤ 2 * L := by
  dsimp [M, L]
  calc
   Real.log ((q : ℝ) * (T + 2)) ≤
     Real.log (((q : ℝ) * x) ^ 2) :=
    Real.log_le_log (mul_pos (by linarith) (by linarith)) hscale
   _ = 2 * Real.log ((q : ℝ) * x) := by
    rw [Real.log_pow]
    norm_num
 have hLhalf : (1 / 2 : ℝ) ≤ L := by
  have htwo : (2 : ℝ) ≤ (q : ℝ) * x := by
   nlinarith [mul_le_mul hq hx (by norm_num : (0 : ℝ) ≤ 2) hq0]
  have hhalfTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
   have h := Real.one_sub_inv_le_log_of_pos
    (show (0 : ℝ) < 2 by norm_num)
   norm_num at h ⊢
   exact h
  exact hhalfTwo.trans (by
   simpa [L] using Real.log_le_log (by norm_num) htwo)
 have hL0 : 0 ≤ L := by linarith
 have hMfour : M ≤ 4 * L ^ 2 := by
  have hLlinear : L ≤ 2 * L ^ 2 := by
   nlinarith [sq_nonneg (L - 1 / 2)]
  linarith
 have hkernel :=
  zfw0
   chi hx hT hU
 have hshell := hmass q chi hchi T U hT hU
 have hfactor : 0 ≤ 2 * x / T := by positivity
 calc
  ‖zh0 chi x U -
    zh0 chi x T‖ ≤
    (2 * x / T) *
     (∑ rho ∈ zl0 chi T U,
      (analyticOrderNatAt
       (DirichletCharacter.LFunction chi) rho : ℝ)) := hkernel
  _ ≤ (2 * x / T) *
    (4 * (A : ℝ) * M) :=
   mul_le_mul_of_nonneg_left (by simpa [M] using hshell) hfactor
  _ = 8 * ((A : ℝ) * x / T) * M := by ring_nf
  _ ≤ 8 * ((A : ℝ) * x / T) * (4 * L ^ 2) := by
   exact mul_le_mul_of_nonneg_left hMfour (by positivity)
  _ = 32 * (A : ℝ) *
    zd0 x q T := by
   rw [zd0]
   dsimp [L]
   ring_nf
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Set
noncomputable section
lemma zbu0
  (D : ℂ → ℤ) (hfinite : D.support.Finite) (hnonneg : 0 ≤ D)
  {s : ℂ} {delta : ℝ} (hdelta : 0 < delta)
  (hsep : ∀ rho ∈ D.support, delta ≤ ‖s - rho‖) :
  ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
   ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) / delta := by
 classical
 let S := hfinite.toFinset
 have htermSupport :
   Function.support (fun rho : ℂ => (D rho : ℂ) / (s - rho)) ⊆ S := by
  intro rho hrho
  apply hfinite.mem_toFinset.mpr
  rw [Function.mem_support] at hrho ⊢
  intro hDrho
  exact hrho (by simp [hDrho])
 have hDsupport : Function.support D ⊆ S := by
  intro rho hrho
  exact hfinite.mem_toFinset.mpr hrho
 rw [finsum_eq_sum_of_support_subset _ htermSupport]
 calc
  ‖∑ rho ∈ S, (D rho : ℂ) / (s - rho)‖ ≤
    ∑ rho ∈ S, ‖(D rho : ℂ) / (s - rho)‖ := norm_sum_le _ _
  _ ≤ ∑ rho ∈ S, (D rho : ℝ) / delta := by
   apply Finset.sum_le_sum
   intro rho hrho
   have hrhoSupport : rho ∈ D.support := hfinite.mem_toFinset.mp hrho
   have hDrho : 0 ≤ D rho := hnonneg rho
   have hDrhoReal : (0 : ℝ) ≤ D rho := by exact_mod_cast hDrho
   rw [norm_div, Complex.norm_intCast, abs_of_nonneg hDrhoReal]
   exact div_le_div_of_nonneg_left hDrhoReal hdelta
    (hsep rho hrhoSupport)
  _ = (∑ rho ∈ S, (D rho : ℝ)) / delta := by
   rw [Finset.sum_div]
  _ = ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) / delta := by
   rw [finsum_eq_sum_of_support_subset D hDsupport]
   push_cast
   rfl
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex MeasureTheory Metric Set
open scoped Interval
noncomputable section
lemma zbG0
  {q : ℕ} [NeZero q] {T : ℝ} (hT : 2 ≤ T) :
  (1 : ℝ) ≤ Real.log ((q : ℝ) * (T + 2)) := by
 have hq : (1 : ℝ) ≤ q := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
 have hscale : (4 : ℝ) ≤ (q : ℝ) * (T + 2) := by
  nlinarith [mul_le_mul hq (show (4 : ℝ) ≤ T + 2 by linarith)
   (by norm_num : (0 : ℝ) ≤ 4) (by positivity : (0 : ℝ) ≤ q)]
 have hlogFour : (1 : ℝ) < Real.log 4 := by
  rw [Real.log_four_eq]
  nlinarith [Real.log_two_gt_d9]
 exact hlogFour.le.trans (Real.log_le_log (by norm_num) hscale)
private lemma zfD0
  {q : ℕ} [NeZero q] {T U : ℝ} (hT : 2 ≤ T)
  (hU : U ∈ Icc T (T + 1)) :
  Real.log ((q : ℝ) * (|U| + 2)) ≤
   2 * Real.log ((q : ℝ) * (T + 2)) := by
 have hq : (1 : ℝ) ≤ q := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
 have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hq
 have hU0 : 0 ≤ U := by linarith [hT, hU.1]
 have hargPos : 0 < (q : ℝ) * (|U| + 2) := by positivity
 have hheight : U + 2 ≤ (T + 2) ^ 2 := by
  nlinarith [hU.2, sq_nonneg T]
 have hlevel : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
  nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq)]
 have hscale : (q : ℝ) * (|U| + 2) ≤
   ((q : ℝ) * (T + 2)) ^ 2 := by
  rw [abs_of_nonneg hU0]
  calc
   (q : ℝ) * (U + 2) ≤ (q : ℝ) * (T + 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hheight hq0
   _ ≤ (q : ℝ) ^ 2 * (T + 2) ^ 2 :=
    mul_le_mul_of_nonneg_right hlevel (sq_nonneg (T + 2))
   _ = ((q : ℝ) * (T + 2)) ^ 2 := by ring
 calc
  Real.log ((q : ℝ) * (|U| + 2)) ≤
    Real.log (((q : ℝ) * (T + 2)) ^ 2) :=
   Real.log_le_log hargPos hscale
  _ = 2 * Real.log ((q : ℝ) * (T + 2)) := by
   rw [Real.log_pow]
   norm_num
lemma zfE0 :
  ∃ A : ℕ, 37 ≤ A ∧
   ∀ C : ℕ, 2 ≤ C →
    ∀ (q : ℕ) [NeZero q], 1 < q →
     ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
      ∀ (T U sigma : ℝ), 2 ≤ T →
       U ∈ Icc T (T + 1) →
        -1 ≤ sigma → sigma ≤ 3 →
         (∀ rho : ℂ,
          (rho ≠ 1 ∨ chi ≠ 1) →
           DirichletCharacter.LFunction chi rho = 0 →
            (1 / ((C : ℝ) *
              Real.log ((q : ℝ) * (T + 2))) ≤
             |U - rho.im|) ∧
            (1 / ((C : ℝ) *
              Real.log ((q : ℝ) * (T + 2))) ≤
             |U + rho.im|)) →
          ‖logDeriv (DirichletCharacter.LFunction chi)
            ((sigma : ℂ) + U * I)‖ ≤
           10 * (A : ℝ) * C *
            Real.log ((q : ℝ) * (T + 2)) ^ 2 ∧
          ‖logDeriv (DirichletCharacter.LFunction chi)
            ((sigma : ℂ) - U * I)‖ ≤
           10 * (A : ℝ) * C *
            Real.log ((q : ℝ) * (T + 2)) ^ 2 := by
 obtain ⟨Af, hAf, hfixed⟩ :=
  zcp0
 obtain ⟨Ad, _hAd, hmass⟩ :=
  zbo0
 let A := max Af Ad
 refine ⟨A, hAf.trans (Nat.le_max_left Af Ad), ?_⟩
 intro C hC q _ hq chi hchi T U sigma hT hU hsigmaLower
  hsigmaUpper hclear
 let L : ℝ := Real.log ((q : ℝ) * (T + 2))
 let delta : ℝ := 1 / ((C : ℝ) * L)
 have hLone : (1 : ℝ) ≤ L := by
  simpa [L] using zbG0 (q := q) hT
 have hL0 : 0 ≤ L := zero_le_one.trans hLone
 have hCreal : (2 : ℝ) ≤ C := by exact_mod_cast hC
 have hC0 : (0 : ℝ) ≤ C := by positivity
 have hCLpos : 0 < (C : ℝ) * L :=
  mul_pos (by linarith) (by linarith)
 have hdelta : 0 < delta := by
  exact one_div_pos.mpr hCLpos
 have hchiNe : chi ≠ 1 := zz0 hq chi hchi
 have hU0 : 0 ≤ U := by linarith [hT, hU.1]
 have hheightLog : Real.log ((q : ℝ) * (|U| + 2)) ≤ 2 * L := by
  simpa [L] using zfD0 (q := q) hT hU
 have hAfA : Af ≤ A := Nat.le_max_left Af Ad
 have hAdA : Ad ≤ A := Nat.le_max_right Af Ad
 have hAfAReal : (Af : ℝ) ≤ A := by exact_mod_cast hAfA
 have hAdAReal : (Ad : ℝ) ≤ A := by exact_mod_cast hAdA
 have hA0 : (0 : ℝ) ≤ A := by positivity
 have hbound : ∀ (t : ℝ), |t| = U →
   (∀ rho : ℂ, DirichletCharacter.LFunction chi rho = 0 →
    delta ≤ |t - rho.im|) →
   ∀ (r : ℝ), -1 ≤ r → r ≤ 3 →
    ‖logDeriv (DirichletCharacter.LFunction chi)
      ((r : ℂ) + t * I)‖ ≤
     10 * (A : ℝ) * C * L ^ 2 := by
  intro t htAbs hclearSigned r hrLower hrUpper
  let s : ℂ := (r : ℂ) + t * I
  let D : ℂ → ℤ :=
   MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
    (closedBall ((2 : ℂ) + t * I) 6)
  have hlogt : Real.log ((q : ℝ) * (|t| + 2)) ≤ 2 * L := by
   simpa [htAbs, abs_of_nonneg hU0] using hheightLog
  have hlogt0 : 0 ≤ Real.log ((q : ℝ) * (|t| + 2)) := by
   apply Real.log_nonneg
   have hqOne : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
   nlinarith [mul_le_mul hqOne
    (show (1 : ℝ) ≤ |t| + 2 by linarith [abs_nonneg t])
    (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ q)]
  have hsDisk : s ∈ closedBall ((2 : ℂ) + t * I) 3 := by
   rw [mem_closedBall, Complex.dist_eq]
   have hsSub : s - ((2 : ℂ) + t * I) = ((r - 2 : ℝ) : ℂ) := by
    dsimp [s]
    push_cast
    ring
   rw [hsSub, Complex.norm_real, Real.norm_eq_abs, abs_le]
   constructor <;> linarith
  have hsNonzero : DirichletCharacter.LFunction chi s ≠ 0 := by
   intro hsZero
   have hsep := hclearSigned s hsZero
   have hsim : s.im = t := by simp [s]
   rw [hsim, sub_self, abs_zero] at hsep
   linarith
  have hresidual0 := hfixed q hq chi hchi t s hsDisk hsNonzero
  have hprodResidual :
    (Af : ℝ) * Real.log ((q : ℝ) * (|t| + 2)) ≤
     (A : ℝ) * (2 * L) :=
   mul_le_mul hAfAReal hlogt hlogt0 hA0
  have hresidual :
    ‖logDeriv (DirichletCharacter.LFunction chi) s -
      ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
     32 * (A : ℝ) * L / 3 := by
   calc
    ‖logDeriv (DirichletCharacter.LFunction chi) s -
      ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
      16 * ((Af : ℝ) *
       Real.log ((q : ℝ) * (|t| + 2))) / 3 := by
     simpa [D] using hresidual0
    _ ≤ 16 * ((A : ℝ) * (2 * L)) / 3 := by
     exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprodResidual (by norm_num)) (by norm_num)
    _ = 32 * (A : ℝ) * L / 3 := by ring
  have hDfinite : D.support.Finite := by
   simpa [D] using zY0 hchiNe
    ((2 : ℂ) + t * I) 6
  have hDnonneg : 0 ≤ D := by
   intro rho
   exact (zbl0 hchiNe
    (closedBall ((2 : ℂ) + t * I) 6)) rho
  have hDsep : ∀ rho ∈ D.support, delta ≤ ‖s - rho‖ := by
   intro rho hrho
   have hrhoDisk : rho ∈ closedBall ((2 : ℂ) + t * I) 6 := by
    exact (MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
     (closedBall ((2 : ℂ) + t * I) 6)).supportWithinDomain
      (by simpa [D] using hrho)
   have hrhoZero : DirichletCharacter.LFunction chi rho = 0 :=
    (zbx0 hchiNe hrhoDisk).1 (by
     simpa [D] using hrho)
   calc
    delta ≤ |t - rho.im| := hclearSigned rho hrhoZero
    _ = |(s - rho).im| := by simp [s]
    _ ≤ ‖s - rho‖ := Complex.abs_im_le_norm _
  have hsum0 := zbu0 D hDfinite hDnonneg
   hdelta hDsep
  have hmass0 := hmass q hq chi hchi t
  have hprodMass :
    (Ad : ℝ) * Real.log ((q : ℝ) * (|t| + 2)) ≤
     (A : ℝ) * (2 * L) :=
   mul_le_mul hAdAReal hlogt hlogt0 hA0
  have hmassBound :
    ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) ≤ 4 * (A : ℝ) * L := by
   calc
    ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) ≤
      2 * (Ad : ℝ) * Real.log ((q : ℝ) * (|t| + 2)) := by
     simpa [D] using hmass0
    _ ≤ 2 * ((A : ℝ) * (2 * L)) := by nlinarith
    _ = 4 * (A : ℝ) * L := by ring
  have hsum :
    ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
     4 * (A : ℝ) * C * L ^ 2 := by
   calc
    ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
      ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) / delta := hsum0
    _ ≤ (4 * (A : ℝ) * L) / delta :=
     div_le_div_of_nonneg_right hmassBound hdelta.le
    _ = 4 * (A : ℝ) * C * L ^ 2 := by
     dsimp [delta]
     field_simp
  have hCLtwo : (2 : ℝ) ≤ (C : ℝ) * L := by
   nlinarith [mul_le_mul hCreal hLone (by norm_num : (0 : ℝ) ≤ 1) hC0]
  have hAL0 : 0 ≤ (A : ℝ) * L := mul_nonneg hA0 hL0
  have hscaleProduct :
    2 * ((A : ℝ) * L) ≤ ((C : ℝ) * L) * ((A : ℝ) * L) :=
   mul_le_mul_of_nonneg_right hCLtwo hAL0
  calc
   ‖logDeriv (DirichletCharacter.LFunction chi) s‖ =
     ‖(logDeriv (DirichletCharacter.LFunction chi) s -
       ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)) +
      ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := by ring_nf
   _ ≤ ‖logDeriv (DirichletCharacter.LFunction chi) s -
       ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ +
      ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := norm_add_le _ _
   _ ≤ 32 * (A : ℝ) * L / 3 +
      4 * (A : ℝ) * C * L ^ 2 := add_le_add hresidual hsum
   _ ≤ 10 * (A : ℝ) * C * L ^ 2 := by
    nlinarith [hscaleProduct]
 constructor
 ·exact hbound U (abs_of_nonneg hU0)
   (fun rho hrho => (hclear rho (Or.inr hchiNe) hrho).1)
   sigma hsigmaLower hsigmaUpper
 ·have hlower := hbound (-U) (by rw [abs_neg, abs_of_nonneg hU0])
    (fun rho hrho => by
     have hc := (hclear rho (Or.inr hchiNe) hrho).2
     convert hc using 1
     rw [show -U - rho.im = -(U + rho.im) by ring, abs_neg])
    sigma hsigmaLower hsigmaUpper
  simpa [L, sub_eq_add_neg] using hlower
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex MeasureTheory Set
open scoped Interval
noncomputable section
theorem
  zfF0
  {C q : ℕ} [NeZero q] (hC : 2 ≤ C) (hq : 1 < q)
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  {T U : ℝ} (hT : 2 ≤ T) (_hU : U ∈ Icc T (T + 1))
  (hclear : ∀ rho : ℂ,
   (rho ≠ 1 ∨ chi ≠ 1) →
    DirichletCharacter.LFunction chi rho = 0 →
     (1 / ((C : ℝ) * Real.log ((q : ℝ) * (T + 2))) ≤
      |U - rho.im|) ∧
     (1 / ((C : ℝ) * Real.log ((q : ℝ) * (T + 2))) ≤
      |U + rho.im|))
  {x : ℝ} (_hx : 2 ≤ x) :
  IntervalIntegrable
    (fun sigma : ℝ =>
     za0 chi x
      ((sigma : ℂ) + U * I))
    volume (-1 / 2) (1 + 1 / Real.log x) ∧
   IntervalIntegrable
    (fun sigma : ℝ =>
     za0 chi x
      ((sigma : ℂ) - U * I))
    volume (-1 / 2) (1 + 1 / Real.log x) := by
 let L : ℝ := Real.log ((q : ℝ) * (T + 2))
 let delta : ℝ := 1 / ((C : ℝ) * L)
 have hLone : (1 : ℝ) ≤ L := by
  simpa [L] using zbG0 (q := q) hT
 have hCreal : (2 : ℝ) ≤ C := by exact_mod_cast hC
 have hdelta : 0 < delta := by
  exact one_div_pos.mpr (mul_pos (by linarith) (by linarith))
 have hchiNe : chi ≠ 1 := zz0 hq chi hchi
 have hupperNonzero : ∀ sigma : ℝ,
   DirichletCharacter.LFunction chi ((sigma : ℂ) + U * I) ≠ 0 := by
  intro sigma hsZero
  have hc := (hclear ((sigma : ℂ) + U * I) (Or.inr hchiNe) hsZero).1
  have hfalse : delta ≤ 0 := by simpa [delta, L] using hc
  linarith
 have hlowerNonzero : ∀ sigma : ℝ,
   DirichletCharacter.LFunction chi ((sigma : ℂ) - U * I) ≠ 0 := by
  intro sigma hsZero
  have hc := (hclear ((sigma : ℂ) - U * I) (Or.inr hchiNe) hsZero).2
  have hfalse : delta ≤ 0 := by simpa [delta, L] using hc
  linarith
 have hupperPath : Continuous (fun sigma : ℝ => (sigma : ℂ) + U * I) :=
  Complex.continuous_ofReal.add continuous_const
 have hlowerPath : Continuous (fun sigma : ℝ => (sigma : ℂ) - U * I) :=
  Complex.continuous_ofReal.sub continuous_const
 have hupperContinuous : Continuous (fun sigma : ℝ =>
   za0 chi x ((sigma : ℂ) + U * I)) := by
  rw [continuous_iff_continuousAt]
  intro sigma
  have hdiff :=
   zbr0
    hchiNe x (hupperNonzero sigma)
  have hpathAt : ContinuousAt
    (fun r : ℝ => (r : ℂ) + U * I) sigma := hupperPath.continuousAt
  have hcomp := hdiff.continuousAt.comp
   (f := fun r : ℝ => (r : ℂ) + U * I) hpathAt
  change ContinuousAt
   (za0 chi x ∘
    fun r : ℝ => (r : ℂ) + U * I) sigma
  exact hcomp
 have hlowerContinuous : Continuous (fun sigma : ℝ =>
   za0 chi x ((sigma : ℂ) - U * I)) := by
  rw [continuous_iff_continuousAt]
  intro sigma
  have hdiff :=
   zbr0
    hchiNe x (hlowerNonzero sigma)
  have hpathAt : ContinuousAt
    (fun r : ℝ => (r : ℂ) - U * I) sigma := hlowerPath.continuousAt
  have hcomp := hdiff.continuousAt.comp
   (f := fun r : ℝ => (r : ℂ) - U * I) hpathAt
  change ContinuousAt
   (za0 chi x ∘
    fun r : ℝ => (r : ℂ) - U * I) sigma
  exact hcomp
 exact ⟨hupperContinuous.intervalIntegrable _ _,
  hlowerContinuous.intervalIntegrable _ _⟩
theorem
  zfG0 :
  ∃ A : ℕ, 37 ≤ A ∧
   ∀ C : ℕ, 2 ≤ C →
    ∀ (q : ℕ) [NeZero q], 1 < q →
     ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
      ∀ (x T U : ℝ), 2 ≤ T → T ≤ x →
       U ∈ Icc T (T + 1) →
        (∀ rho : ℂ,
         (rho ≠ 1 ∨ chi ≠ 1) →
          DirichletCharacter.LFunction chi rho = 0 →
           (1 / ((C : ℝ) *
             Real.log ((q : ℝ) * (T + 2))) ≤
            |U - rho.im|) ∧
           (1 / ((C : ℝ) *
             Real.log ((q : ℝ) * (T + 2))) ≤
            |U + rho.im|)) →
         ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
           za0 chi x
            ((sigma : ℂ) + U * I)‖ ≤
          640 * (A : ℝ) * C * x *
           Real.log ((q : ℝ) * x) ^ 2 / T ∧
         ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
           za0 chi x
            ((sigma : ℂ) - U * I)‖ ≤
          640 * (A : ℝ) * C * x *
           Real.log ((q : ℝ) * x) ^ 2 / T := by
 obtain ⟨A, hA, hpointwise⟩ :=
  zfE0
 refine ⟨A, hA, ?_⟩
 intro C hC q _ hq chi hchi x T U hT hTx hU hclear
 let a : ℝ := -1 / 2
 let b : ℝ := 1 + 1 / Real.log x
 let L : ℝ := Real.log ((q : ℝ) * (T + 2))
 let Q : ℝ := Real.log ((q : ℝ) * x)
 let K : ℝ := 10 * (A : ℝ) * C * L ^ 2
 have hx : 2 ≤ x := hT.trans hTx
 have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
 have hab : a ≤ b := by
  dsimp [a, b]
  linarith [one_div_pos.mpr hlogx]
 have hlogHalf : (1 / 2 : ℝ) < Real.log x := by
  have hlogTwo : Real.log 2 ≤ Real.log x :=
   Real.log_le_log (by norm_num) hx
  nlinarith [Real.log_two_gt_d9]
 have hinvLog : 1 / Real.log x ≤ 2 := by
  apply (div_le_iff₀ hlogx).2
  nlinarith
 have hbThree : b ≤ 3 := by
  dsimp [b]
  linarith
 have hlength : b - a ≤ 4 := by
  dsimp [a]
  linarith
 have hTpos : 0 < T := by linarith
 have hU0 : 0 ≤ U := by linarith [hT, hU.1]
 have htUpper : T ≤ |U| := by simpa [abs_of_nonneg hU0] using hU.1
 have htLower : T ≤ |-U| := by simpa [abs_neg] using htUpper
 have hLone : (1 : ℝ) ≤ L := by
  simpa [L] using zbG0 (q := q) hT
 have hL0 : 0 ≤ L := zero_le_one.trans hLone
 have hK0 : 0 ≤ K := by
  dsimp [K]
  positivity
 have hintegrable :=
  zfF0
   hC hq chi hchi hT hU hclear hx
 have hupperLog : ∀ r ∈ Icc a b,
   ‖logDeriv (DirichletCharacter.LFunction chi)
     ((r : ℂ) + U * I)‖ ≤ K := by
  intro r hr
  have hp := hpointwise C hC q hq chi hchi T U r hT hU
   (by dsimp [a] at hr; linarith [hr.1])
   (hr.2.trans hbThree) hclear
  simpa [K, L] using hp.1
 have hlowerLog : ∀ r ∈ Icc a b,
   ‖logDeriv (DirichletCharacter.LFunction chi)
     ((r : ℂ) + ((-U : ℝ) : ℂ) * I)‖ ≤ K := by
  intro r hr
  have hp := hpointwise C hC q hq chi hchi T U r hT hU
   (by dsimp [a] at hr; linarith [hr.1])
   (hr.2.trans hbThree) hclear
  simpa [K, L, sub_eq_add_neg] using hp.2
 have hlowerIntegrable : IntervalIntegrable
   (fun r : ℝ => za0 chi x
    ((r : ℂ) + ((-U : ℝ) : ℂ) * I)) volume a b := by
  simpa [a, b, sub_eq_add_neg] using hintegrable.2
 have hupperRaw :=
  zbt0
   chi (x := x) (a := a) (b := b) (t := U) (T := T) (K := K)
   hx hab (by simp [b]) hTpos htUpper hK0
   (by simpa [a, b] using hintegrable.1) hupperLog
 have hlowerRaw :=
  zbt0
   chi (x := x) (a := a) (b := b) (t := -U) (T := T) (K := K)
   hx hab (by simp [b]) hTpos htLower hK0 hlowerIntegrable hlowerLog
 have hqTwo : (2 : ℝ) ≤ q := by exact_mod_cast hq
 have hq0 : (0 : ℝ) ≤ q := by positivity
 have hsourceArg : (4 : ℝ) ≤ (q : ℝ) * x := by nlinarith
 have hQ0 : 0 ≤ Q := by
  dsimp [Q]
  exact Real.log_nonneg (by linarith)
 have hbaseArgPos : 0 < (q : ℝ) * (T + 2) := by positivity
 have hargFirst : (q : ℝ) * (T + 2) ≤ 2 * ((q : ℝ) * x) := by
  have hheight : T + 2 ≤ 2 * x := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hheight hq0]
 have hargSecond : 2 * ((q : ℝ) * x) ≤ ((q : ℝ) * x) ^ 2 := by
  nlinarith [hsourceArg, sq_nonneg ((q : ℝ) * x - 2)]
 have hLQ : L ≤ 2 * Q := by
  calc
   L = Real.log ((q : ℝ) * (T + 2)) := rfl
   _ ≤ Real.log (((q : ℝ) * x) ^ 2) :=
    Real.log_le_log hbaseArgPos (hargFirst.trans hargSecond)
   _ = 2 * Q := by
    rw [Real.log_pow]
    simp [Q]
 have hLsq : L ^ 2 ≤ 4 * Q ^ 2 := by
  calc
   L ^ 2 ≤ (2 * Q) ^ 2 := pow_le_pow_left₀ hL0 hLQ 2
   _ = 4 * Q ^ 2 := by ring
 have hselectedUpper :
   ‖∫ r in a..b, za0 chi x
     ((r : ℂ) + U * I)‖ ≤
    160 * (A : ℝ) * C * x * L ^ 2 / T := by
  calc
   ‖∫ r in a..b, za0 chi x
     ((r : ℂ) + U * I)‖ ≤ (4 * K * x / T) * (b - a) := hupperRaw
   _ ≤ (4 * K * x / T) * 4 :=
    mul_le_mul_of_nonneg_left hlength (by positivity)
   _ = 160 * (A : ℝ) * C * x * L ^ 2 / T := by
    simp [K]
    ring
 have hselectedLower :
   ‖∫ r in a..b, za0 chi x
     ((r : ℂ) + ((-U : ℝ) : ℂ) * I)‖ ≤
    160 * (A : ℝ) * C * x * L ^ 2 / T := by
  calc
   ‖∫ r in a..b, za0 chi x
     ((r : ℂ) + ((-U : ℝ) : ℂ) * I)‖ ≤
      (4 * K * x / T) * (b - a) := hlowerRaw
   _ ≤ (4 * K * x / T) * 4 :=
    mul_le_mul_of_nonneg_left hlength (by positivity)
   _ = 160 * (A : ℝ) * C * x * L ^ 2 / T := by
    simp [K]
    ring
 have hcoefficient : 0 ≤ 160 * (A : ℝ) * C * x := by positivity
 have hsourceNumerator :
   160 * (A : ℝ) * C * x * L ^ 2 ≤
    640 * (A : ℝ) * C * x * Q ^ 2 := by
  calc
   160 * (A : ℝ) * C * x * L ^ 2 ≤
     (160 * (A : ℝ) * C * x) * (4 * Q ^ 2) :=
    mul_le_mul_of_nonneg_left hLsq hcoefficient
   _ = 640 * (A : ℝ) * C * x * Q ^ 2 := by ring
 constructor
 ·have hfinal := hselectedUpper.trans
   (div_le_div_of_nonneg_right hsourceNumerator hTpos.le)
  simpa [a, b, L, Q] using hfinal
 ·have hfinal := hselectedLower.trans
   (div_le_div_of_nonneg_right hsourceNumerator hTpos.le)
  simpa [a, b, L, Q, sub_eq_add_neg] using hfinal
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex MeasureTheory Set
open scoped Interval
noncomputable section
lemma zfH0
  {x t : ℝ} (hx : 2 ≤ x) :
  ‖zb0 x
    (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤
   6 / (|t| + 1) := by
 let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + t * I
 have hxpos : 0 < x := by linarith
 have hxone : (1 : ℝ) ≤ x := by linarith
 have hs : s ≠ 0 := by
  intro hsZero
  have hre := congrArg Complex.re hsZero
  norm_num [s] at hre
 rw [show (((-1 / 2 : ℝ) : ℂ) + t * I) = s by rfl,
  zS0 hxpos hs,
  norm_div]
 have hpow : x ^ (-1 / 2 : ℝ) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hxone (by norm_num)
 have hnum : ‖(x : ℂ) ^ s - 1‖ ≤ 2 := by
  calc
   ‖(x : ℂ) ^ s - 1‖ ≤ ‖(x : ℂ) ^ s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
   _ = x ^ (-1 / 2 : ℝ) + 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    simp [s]
   _ ≤ 2 := by linarith
 have hhalf : (1 / 2 : ℝ) ≤ ‖s‖ := by
  calc
   (1 / 2 : ℝ) = |s.re| := by norm_num [s]
   _ ≤ ‖s‖ := Complex.abs_re_le_norm s
 have htNorm : |t| ≤ ‖s‖ := by
  calc
   |t| = |s.im| := by simp [s]
   _ ≤ ‖s‖ := Complex.abs_im_le_norm s
 have hscale : |t| + 1 ≤ 3 * ‖s‖ := by nlinarith
 have hsNormPos : 0 < ‖s‖ := norm_pos_iff.mpr hs
 have hheightPos : 0 < |t| + 1 := by linarith [abs_nonneg t]
 calc
  ‖(x : ℂ) ^ s - 1‖ / ‖s‖ ≤ 2 / ‖s‖ :=
   div_le_div_of_nonneg_right hnum hsNormPos.le
  _ ≤ 6 / (|t| + 1) := by
   apply (div_le_div_iff₀ hsNormPos hheightPos).2
   nlinarith
lemma zfI0
  {U : ℝ} (hU : 0 ≤ U) :
  (∫ t in -U..U, (|t| + 1)⁻¹) =
   2 * Real.log (U + 1) := by
 let w : ℝ → ℝ := fun t => (|t| + 1)⁻¹
 have hwContinuous : Continuous w := by
  dsimp [w]
  exact (continuous_abs.add continuous_const).inv₀ (fun t => by
   have ht : 0 < |t| + 1 := by linarith [abs_nonneg t]
   exact ht.ne')
 have hpos : (∫ t in 0..U, w t) = Real.log (U + 1) := by
  rw [intervalIntegral.integral_congr (f := w)
   (g := fun t : ℝ => (t + 1)⁻¹)]
  ·rw [intervalIntegral.integral_comp_add_right (fun t : ℝ => t⁻¹) 1,
    integral_inv_of_pos (by norm_num) (by linarith)]
   simp
  ·intro t ht
   rw [uIcc_of_le hU] at ht
   simp [w, abs_of_nonneg ht.1]
 have hneg : (∫ t in -U..0, w t) = ∫ t in 0..U, w t := by
  calc
   (∫ t in -U..0, w t) = ∫ t in 0..U, w (-t) := by
    symm
    simpa only [neg_zero] using intervalIntegral.integral_comp_neg
     (a := 0) (b := U) w
   _ = ∫ t in 0..U, w t := by
    apply intervalIntegral.integral_congr
    intro t _ht
    simp [w]
 rw [← intervalIntegral.integral_add_adjacent_intervals
   (hwContinuous.intervalIntegrable (-U) 0)
   (hwContinuous.intervalIntegrable 0 U),
  hneg, hpos]
 ring
lemma zcJ0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  {x U K : ℝ} (hx : 2 ≤ x) (hU : 0 ≤ U) (hK : 0 ≤ K)
  (hIntegrable : IntervalIntegrable
   (fun t : ℝ => za0 chi x
    (((-1 / 2 : ℝ) : ℂ) + t * Complex.I))
   MeasureTheory.volume (-U) U)
  (hLogDeriv : ∀ t ∈ Set.Icc (-U) U,
   ‖logDeriv (DirichletCharacter.LFunction chi)
    (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤ K) :
  ‖∫ t in -U..U,
    za0 chi x
     (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤
   12 * K * Real.log (U + 1) := by
 let w : ℝ → ℝ := fun t => (|t| + 1)⁻¹
 let g : ℝ → ℝ := fun t => 6 * K * w t
 have hab : -U ≤ U := by linarith
 have hwContinuous : Continuous w := by
  dsimp [w]
  exact (continuous_abs.add continuous_const).inv₀ (fun t => by
   have ht : 0 < |t| + 1 := by linarith [abs_nonneg t]
   exact ht.ne')
 have hgIntegrable : IntervalIntegrable g volume (-U) U :=
  (continuous_const.mul hwContinuous).intervalIntegrable _ _
 have hpoint : ∀ t ∈ Icc (-U) U,
   ‖za0 chi x
    (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤ g t := by
  intro t ht
  have hlog := hLogDeriv t ht
  have hkernel := zfH0
   (x := x) (t := t) hx
  rw [za0, norm_mul, norm_neg]
  calc
   ‖logDeriv (DirichletCharacter.LFunction chi)
     (((-1 / 2 : ℝ) : ℂ) + t * I)‖ *
     ‖zb0 x
      (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
    K * (6 / (|t| + 1)) :=
     mul_le_mul hlog hkernel (norm_nonneg _) hK
   _ = g t := by simp [g, w, div_eq_mul_inv]; ring
 calc
  ‖∫ t in -U..U,
    za0 chi x
     (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
    ∫ t in -U..U,
     ‖za0 chi x
      (((-1 / 2 : ℝ) : ℂ) + t * I)‖ :=
   intervalIntegral.norm_integral_le_integral_norm hab
  _ ≤ ∫ t in -U..U, g t :=
   intervalIntegral.integral_mono_on hab hIntegrable.norm
    hgIntegrable hpoint
  _ = 12 * K * Real.log (U + 1) := by
   rw [show (∫ t in -U..U, g t) =
     6 * K * ∫ t in -U..U, (|t| + 1)⁻¹ by
    simp only [g, w, intervalIntegral.integral_const_mul],
    zfI0 hU]
   ring
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex MeasureTheory Metric Set
open scoped Interval
noncomputable section
lemma zfJ0 :
  ∃ A : ℕ, 37 ≤ A ∧
   ∀ (q : ℕ) [NeZero q], 1 < q →
    ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
     ∀ t : ℝ,
      ‖logDeriv (DirichletCharacter.LFunction chi)
       (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤
       10 * (A : ℝ) *
        Real.log ((q : ℝ) * (|t| + 2)) := by
 obtain ⟨Af, hAf, hfixed⟩ :=
  zcp0
 obtain ⟨Ad, _hAd, hmass⟩ :=
  zbo0
 let A := max Af Ad
 refine ⟨A, hAf.trans (Nat.le_max_left Af Ad), ?_⟩
 intro q _ hq chi hchi t
 let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + t * I
 let D : ℂ → ℤ :=
  MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
   (closedBall ((2 : ℂ) + t * I) 6)
 let L : ℝ := Real.log ((q : ℝ) * (|t| + 2))
 have hqTwo : (2 : ℝ) ≤ q := by exact_mod_cast hq
 have hscaleFour : (4 : ℝ) ≤ (q : ℝ) * (|t| + 2) := by
  nlinarith [mul_le_mul hqTwo
   (show (2 : ℝ) ≤ |t| + 2 by linarith [abs_nonneg t])
   (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ q)]
 have hL0 : 0 ≤ L := by
  dsimp [L]
  exact Real.log_nonneg (by linarith)
 have hsDisk : s ∈ closedBall ((2 : ℂ) + t * I) 3 := by
  rw [mem_closedBall, Complex.dist_eq]
  have hsSub : s - ((2 : ℂ) + t * I) = ((-5 / 2 : ℝ) : ℂ) := by
   dsimp [s]
   push_cast
   ring
  rw [hsSub, Complex.norm_real, Real.norm_eq_abs]
  norm_num
 have hsNonzero : DirichletCharacter.LFunction chi s ≠ 0 := by
  intro hsZero
  have hsep :=
   zbf0
    chi hchi t hsZero
  rw [show (((-1 / 2 : ℝ) : ℂ) + t * I) = s by rfl,
   sub_self, norm_zero] at hsep
  norm_num at hsep
 have hAfAReal : (Af : ℝ) ≤ A := by
  exact_mod_cast Nat.le_max_left Af Ad
 have hAdAReal : (Ad : ℝ) ≤ A := by
  exact_mod_cast Nat.le_max_right Af Ad
 have hA0 : (0 : ℝ) ≤ A := by positivity
 have hresidual0 := hfixed q hq chi hchi t s hsDisk hsNonzero
 have hresidual :
   ‖logDeriv (DirichletCharacter.LFunction chi) s -
     ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
    16 * ((A : ℝ) * L) / 3 := by
  calc
   _ ≤ 16 * ((Af : ℝ) * L) / 3 := by
    simpa [D, L] using hresidual0
   _ ≤ 16 * ((A : ℝ) * L) / 3 := by
    gcongr
 have hchiNe : chi ≠ 1 := zz0 hq chi hchi
 have hDfinite : D.support.Finite := by
  simpa [D] using zY0 hchiNe
   ((2 : ℂ) + t * I) 6
 have hDnonneg : 0 ≤ D := by
  intro rho
  exact (zbl0 hchiNe
   (closedBall ((2 : ℂ) + t * I) 6)) rho
 have hDsep : ∀ rho ∈ D.support, (1 / 2 : ℝ) ≤ ‖s - rho‖ := by
  intro rho hrho
  have hrhoDisk : rho ∈ closedBall ((2 : ℂ) + t * I) 6 :=
   (MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
    (closedBall ((2 : ℂ) + t * I) 6)).supportWithinDomain
     (by simpa [D] using hrho)
  have hrhoZero : DirichletCharacter.LFunction chi rho = 0 :=
   (zbx0 hchiNe hrhoDisk).1
    (by simpa [D] using hrho)
  simpa [s] using
   zbf0
    chi hchi t hrhoZero
 have hsum0 := zbu0 D hDfinite hDnonneg
  (show (0 : ℝ) < 1 / 2 by norm_num) hDsep
 have hmass0 := hmass q hq chi hchi t
 have hmassA : ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) ≤
   2 * (A : ℝ) * L := by
  calc
   _ ≤ 2 * (Ad : ℝ) * L := by simpa [D, L] using hmass0
   _ ≤ 2 * (A : ℝ) * L := by gcongr
 have hsum : ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
   4 * (A : ℝ) * L := by
  calc
   _ ≤ ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) / (1 / 2) := hsum0
   _ ≤ (2 * (A : ℝ) * L) / (1 / 2) := by gcongr
   _ = 4 * (A : ℝ) * L := by ring
 calc
  ‖logDeriv (DirichletCharacter.LFunction chi) s‖ =
    ‖(logDeriv (DirichletCharacter.LFunction chi) s -
      ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)) +
     ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := by ring_nf
  _ ≤ ‖logDeriv (DirichletCharacter.LFunction chi) s -
      ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ +
     ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := norm_add_le _ _
  _ ≤ 16 * ((A : ℝ) * L) / 3 + 4 * (A : ℝ) * L :=
   add_le_add hresidual hsum
  _ ≤ 10 * (A : ℝ) * L := by
   nlinarith [mul_nonneg hA0 hL0]
  _ = 10 * (A : ℝ) *
    Real.log ((q : ℝ) * (|t| + 2)) := rfl
lemma zfK0
  {q : ℕ} [NeZero q] (hq : 1 < q)
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  (x U : ℝ) :
  IntervalIntegrable
   (fun t : ℝ => za0 chi x
    (((-1 / 2 : ℝ) : ℂ) + t * Complex.I))
   MeasureTheory.volume (-U) U := by
 have hchiNe : chi ≠ 1 := zz0 hq chi hchi
 have hnonzero : ∀ t : ℝ, DirichletCharacter.LFunction chi
   (((-1 / 2 : ℝ) : ℂ) + t * I) ≠ 0 := by
  intro t htZero
  have hsep :=
   zbf0
    chi hchi t htZero
  rw [sub_self, norm_zero] at hsep
  norm_num at hsep
 have hpath : Continuous (fun t : ℝ => ((-1 / 2 : ℝ) : ℂ) + t * I) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
 have hcontinuous : Continuous (fun t : ℝ =>
   za0 chi x
    (((-1 / 2 : ℝ) : ℂ) + t * I)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hdiff := zbr0
   hchiNe x (hnonzero t)
  have hcomp := hdiff.continuousAt.comp
   (f := fun r : ℝ => ((-1 / 2 : ℝ) : ℂ) + r * I)
   hpath.continuousAt
  change ContinuousAt
   (za0 chi x ∘
    fun r : ℝ => ((-1 / 2 : ℝ) : ℂ) + r * I) t
  exact hcomp
 exact hcontinuous.intervalIntegrable _ _
theorem
  zfL0 :
  ∃ A : ℕ, 37 ≤ A ∧
   ∀ (q : ℕ) [NeZero q], 1 < q →
    ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
     ∀ (x T U : ℝ), 2 ≤ T → T ≤ x →
      U ∈ Set.Icc T (T + 1) →
       ‖∫ t in -U..U,
         za0 chi x
          (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤
        720 * (A : ℝ) * x *
         Real.log ((q : ℝ) * x) ^ 2 / T := by
 obtain ⟨A, hA, hpointwise⟩ :=
  zfJ0
 refine ⟨A, hA, ?_⟩
 intro q _ hq chi hchi x T U hT hTx hU
 let L : ℝ := Real.log ((q : ℝ) * (U + 2))
 let R : ℝ := Real.log (U + 1)
 let Q : ℝ := Real.log ((q : ℝ) * x)
 let K : ℝ := 10 * (A : ℝ) * L
 have hx : 2 ≤ x := hT.trans hTx
 have hU0 : 0 ≤ U := by linarith [hT, hU.1]
 have hqOne : (1 : ℝ) ≤ q := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
 have hqTwo : (2 : ℝ) ≤ q := by exact_mod_cast hq
 have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hqOne
 have hA0 : (0 : ℝ) ≤ A := by positivity
 have hL0 : 0 ≤ L := by
  dsimp [L]
  apply Real.log_nonneg
  nlinarith [mul_le_mul hqOne
   (show (1 : ℝ) ≤ U + 2 by linarith)
   (by norm_num : (0 : ℝ) ≤ 1) hq0]
 have hR0 : 0 ≤ R := by
  dsimp [R]
  exact Real.log_nonneg (by linarith)
 have hK0 : 0 ≤ K := by
  dsimp [K]
  positivity
 have hintegrable :=
  zfK0
   hq chi hchi x U
 have hlogBound : ∀ t ∈ Icc (-U) U,
   ‖logDeriv (DirichletCharacter.LFunction chi)
    (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤ K := by
  intro t ht
  have htAbs : |t| ≤ U := abs_le.mpr ht
  have hargPos : 0 < (q : ℝ) * (|t| + 2) := by positivity
  have harg : (q : ℝ) * (|t| + 2) ≤ (q : ℝ) * (U + 2) :=
   mul_le_mul_of_nonneg_left (by linarith) hq0
  have hlog : Real.log ((q : ℝ) * (|t| + 2)) ≤ L := by
   dsimp [L]
   exact Real.log_le_log hargPos harg
  have hp := hpointwise q hq chi hchi t
  calc
   _ ≤ 10 * (A : ℝ) * Real.log ((q : ℝ) * (|t| + 2)) := hp
   _ ≤ 10 * (A : ℝ) * L := by gcongr
   _ = K := rfl
 have hraw :=
  zcJ0
   chi hx hU0 hK0 hintegrable hlogBound
 have hxpos : 0 < x := by linarith
 have hxPlusThree : x + 3 ≤ x ^ 3 := by
  have hxSq : (3 : ℝ) ≤ x ^ 2 := by
   nlinarith [mul_nonneg (sub_nonneg.mpr hx)
    (show (0 : ℝ) ≤ x + 2 by linarith)]
  have hmul : 0 ≤ x * (x ^ 2 - 3) :=
   mul_nonneg hxpos.le (sub_nonneg.mpr hxSq)
  nlinarith
 have hxPlusTwo : x + 2 ≤ x ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx)
   (show (0 : ℝ) ≤ x + 1 by linarith)]
 have hqSq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
  nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hqOne)]
 have hqCubeStep : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := by
  have hmul : 0 ≤ (q : ℝ) ^ 2 * ((q : ℝ) - 1) :=
   mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hqOne)
  nlinarith
 have hqCube : (q : ℝ) ≤ (q : ℝ) ^ 3 := hqSq.trans hqCubeStep
 have hUxOne : U ≤ x + 1 := by
  calc
   U ≤ T + 1 := hU.2
   _ ≤ x + 1 := by linarith
 have hleftArg : (q : ℝ) * (U + 2) ≤
   ((q : ℝ) * x) ^ 3 := by
  calc
   (q : ℝ) * (U + 2) ≤ (q : ℝ) * (x + 3) := by
    exact mul_le_mul_of_nonneg_left (by linarith) hq0
   _ ≤ (q : ℝ) * x ^ 3 :=
    mul_le_mul_of_nonneg_left hxPlusThree hq0
   _ ≤ (q : ℝ) ^ 3 * x ^ 3 :=
    mul_le_mul_of_nonneg_right hqCube (by positivity)
   _ = ((q : ℝ) * x) ^ 3 := by ring
 have hrightArg : U + 1 ≤ ((q : ℝ) * x) ^ 2 := by
  have hxqx : x ≤ (q : ℝ) * x := by
   calc
    x = 1 * x := by ring
    _ ≤ (q : ℝ) * x := mul_le_mul_of_nonneg_right hqOne hxpos.le
  calc
   U + 1 ≤ x + 2 := by linarith
   _ ≤ x ^ 2 := hxPlusTwo
   _ ≤ ((q : ℝ) * x) ^ 2 := pow_le_pow_left₀ hxpos.le hxqx 2
 have hqxFour : (4 : ℝ) ≤ (q : ℝ) * x := by
  nlinarith [mul_le_mul hqTwo hx (by norm_num : (0 : ℝ) ≤ 2) hq0]
 have hQ0 : 0 ≤ Q := by
  dsimp [Q]
  exact Real.log_nonneg (by linarith)
 have hLQ : L ≤ 3 * Q := by
  calc
   L = Real.log ((q : ℝ) * (U + 2)) := rfl
   _ ≤ Real.log (((q : ℝ) * x) ^ 3) :=
    Real.log_le_log (by positivity) hleftArg
   _ = 3 * Q := by rw [Real.log_pow]; simp [Q]
 have hRQ : R ≤ 2 * Q := by
  calc
   R = Real.log (U + 1) := rfl
   _ ≤ Real.log (((q : ℝ) * x) ^ 2) :=
    Real.log_le_log (by linarith) hrightArg
   _ = 2 * Q := by rw [Real.log_pow]; simp [Q]
 have hLR : L * R ≤ 6 * Q ^ 2 := by
  calc
   L * R ≤ (3 * Q) * (2 * Q) :=
    mul_le_mul hLQ hRQ hR0 (by positivity)
   _ = 6 * Q ^ 2 := by ring
 have hsource :
   ‖∫ t in -U..U, za0 chi x
     (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
    720 * (A : ℝ) * Q ^ 2 := by
  calc
   _ ≤ 12 * K * R := by simpa [R] using hraw
   _ = (120 * (A : ℝ)) * (L * R) := by simp [K]; ring
   _ ≤ (120 * (A : ℝ)) * (6 * Q ^ 2) :=
    mul_le_mul_of_nonneg_left hLR (by positivity)
   _ = 720 * (A : ℝ) * Q ^ 2 := by ring
 have hTpos : 0 < T := by linarith
 have hratio : (1 : ℝ) ≤ x / T :=
  (le_div_iff₀ hTpos).2 (by simpa using hTx)
 calc
  _ ≤ 720 * (A : ℝ) * Q ^ 2 := hsource
  _ ≤ (720 * (A : ℝ) * Q ^ 2) * (x / T) :=
   le_mul_of_one_le_right (by positivity) hratio
  _ = 720 * (A : ℝ) * x *
    Real.log ((q : ℝ) * x) ^ 2 / T := by simp [Q]; ring
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Metric Set
noncomputable section
lemma zbH0
  {T : ℝ} (hT : 2 ≤ T) :
  (1 : ℝ) ≤ Real.log (T + 2) := by
 have hscale : (4 : ℝ) ≤ T + 2 := by linarith
 have hlogFour : (1 : ℝ) < Real.log 4 := by
  rw [Real.log_four_eq]
  nlinarith [Real.log_two_gt_d9]
 exact hlogFour.le.trans (Real.log_le_log (by norm_num) hscale)
private lemma zfM0
  {T U : ℝ} (hT : 2 ≤ T) (hU : U ∈ Icc T (T + 1)) :
  Real.log (|U| + 2) ≤ 2 * Real.log (T + 2) := by
 have hU0 : 0 ≤ U := by linarith [hT, hU.1]
 have hheight : U + 2 ≤ (T + 2) ^ 2 := by
  nlinarith [hU.2, sq_nonneg T]
 calc
  Real.log (|U| + 2) ≤ Real.log ((T + 2) ^ 2) := by
   rw [abs_of_nonneg hU0]
   exact Real.log_le_log (by linarith) hheight
  _ = 2 * Real.log (T + 2) := by
   rw [Real.log_pow]
   norm_num
lemma zfN0 :
  ∃ A : ℕ, 37 ≤ A ∧
   ∀ C : ℕ, 2 ≤ C →
    ∀ (T U sigma : ℝ), 2 ≤ T →
     U ∈ Icc T (T + 1) →
      -1 ≤ sigma → sigma ≤ 3 →
       (∀ rho : ℂ,
        (rho ≠ 1 ∨ (1 : DirichletCharacter ℂ 1) ≠ 1) →
         DirichletCharacter.LFunction
           (1 : DirichletCharacter ℂ 1) rho = 0 →
          (1 / ((C : ℝ) * Real.log (T + 2)) ≤
           |U - rho.im|) ∧
          (1 / ((C : ℝ) * Real.log (T + 2)) ≤
           |U + rho.im|)) →
        ‖logDeriv (DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ 1))
          ((sigma : ℂ) + U * I)‖ ≤
         10 * (A : ℝ) * C * Real.log (T + 2) ^ 2 ∧
        ‖logDeriv (DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ 1))
          ((sigma : ℂ) - U * I)‖ ≤
         10 * (A : ℝ) * C * Real.log (T + 2) ^ 2 := by
 obtain ⟨Af, hAf, hfixed⟩ :=
  exists_nat_norm_logDeriv_riemannZeta₁_sub_radiusSix_divisor_finsum_le
 obtain ⟨Ad, _hAd, hmass⟩ :=
  exists_nat_finsum_divisor_riemannZeta₁_radiusSix_le
 let A := max Af Ad
 refine ⟨A, hAf.trans (Nat.le_max_left Af Ad), ?_⟩
 intro C hC T U sigma hT hU hsigmaLower hsigmaUpper hclear
 let L : ℝ := Real.log (T + 2)
 let delta : ℝ := 1 / ((C : ℝ) * L)
 have hLone : (1 : ℝ) ≤ L := by
  simpa [L] using zbH0 hT
 have hL0 : 0 ≤ L := zero_le_one.trans hLone
 have hCreal : (2 : ℝ) ≤ C := by exact_mod_cast hC
 have hC0 : (0 : ℝ) ≤ C := by positivity
 have hdelta : 0 < delta :=
  one_div_pos.mpr (mul_pos (by linarith) (by linarith))
 have hU0 : 0 ≤ U := by linarith [hT, hU.1]
 have hheightLog : Real.log (|U| + 2) ≤ 2 * L := by
  simpa [L] using zfM0 hT hU
 have hAfA : Af ≤ A := Nat.le_max_left Af Ad
 have hAdA : Ad ≤ A := Nat.le_max_right Af Ad
 have hAfAReal : (Af : ℝ) ≤ A := by exact_mod_cast hAfA
 have hAdAReal : (Ad : ℝ) ≤ A := by exact_mod_cast hAdA
 have hA37 : 37 ≤ A := hAf.trans hAfA
 have hA0 : (0 : ℝ) ≤ A := by positivity
 have hbound : ∀ (t : ℝ), |t| = U →
   (∀ rho : ℂ, riemannZeta rho = 0 → rho ≠ 1 →
    delta ≤ |t - rho.im|) →
   ∀ (r : ℝ), -1 ≤ r → r ≤ 3 →
    ‖logDeriv riemannZeta ((r : ℂ) + t * I)‖ ≤
     10 * (A : ℝ) * C * L ^ 2 := by
  intro t htAbs hclearSigned r hrLower hrUpper
  let s : ℂ := (r : ℂ) + t * I
  let D : ℂ → ℤ := MeromorphicOn.divisor riemannZeta₁
   (closedBall ((2 : ℂ) + t * I) 6)
  have hlogt : Real.log (|t| + 2) ≤ 2 * L := by
   simpa [htAbs, abs_of_nonneg hU0] using hheightLog
  have hlogt0 : 0 ≤ Real.log (|t| + 2) :=
   Real.log_nonneg (by linarith [abs_nonneg t])
  have hsDisk : s ∈ closedBall ((2 : ℂ) + t * I) 3 := by
   rw [mem_closedBall, Complex.dist_eq]
   have hsSub : s - ((2 : ℂ) + t * I) = ((r - 2 : ℝ) : ℂ) := by
    dsimp [s]
    push_cast
    ring
   rw [hsSub, Complex.norm_real, Real.norm_eq_abs, abs_le]
   constructor
   ·linarith
   ·linarith
  have hsOne : s ≠ 1 := by
   intro hsEq
   have him := congrArg Complex.im hsEq
   simp [s] at him
   have ht0 : 0 < |t| := by
    rw [htAbs]
    linarith [hT, hU.1]
   exact (abs_pos.mp ht0) him
  have hsZeta : riemannZeta s ≠ 0 := by
   intro hsZero
   have hsep := hclearSigned s hsZero hsOne
   have hsim : s.im = t := by simp [s]
   rw [hsim, sub_self, abs_zero] at hsep
   linarith
  have hsZetaOne : riemannZeta₁ s ≠ 0 := by
   intro hsZero
   have hfactor := riemannZeta_eq_inv_sub_mul hsOne
   rw [hsZero, mul_zero] at hfactor
   exact hsZeta hfactor
  have hresidual0 := hfixed t s hsDisk hsZetaOne
  have hprodResidual :
    (Af : ℝ) * Real.log (|t| + 2) ≤ (A : ℝ) * (2 * L) :=
   mul_le_mul hAfAReal hlogt hlogt0 hA0
  have hresidual :
    ‖logDeriv riemannZeta₁ s -
      ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
     32 * (A : ℝ) * L / 3 := by
   calc
    _ ≤ 16 * ((Af : ℝ) * Real.log (|t| + 2)) / 3 := by
     simpa [D] using hresidual0
    _ ≤ 16 * ((A : ℝ) * (2 * L)) / 3 := by
     exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprodResidual (by norm_num))
      (by norm_num)
    _ = 32 * (A : ℝ) * L / 3 := by ring
  have hDfinite : D.support.Finite := by
   simpa [D] using divisor_riemannZeta₁_closedBall_support_finite
    ((2 : ℂ) + t * I) 6
  have hDnonneg : 0 ≤ D := by
   intro rho
   exact (divisor_riemannZeta₁_nonneg
    (closedBall ((2 : ℂ) + t * I) 6)) rho
  have hDsep : ∀ rho ∈ D.support, delta ≤ ‖s - rho‖ := by
   intro rho hrho
   have hrhoDisk : rho ∈ closedBall ((2 : ℂ) + t * I) 6 :=
    (MeromorphicOn.divisor riemannZeta₁
     (closedBall ((2 : ℂ) + t * I) 6)).supportWithinDomain
      (by simpa [D] using hrho)
   have hrhoReg : riemannZeta₁ rho = 0 :=
    (mem_support_divisor_riemannZeta₁_iff hrhoDisk).1
     (by simpa [D] using hrho)
   have hrhoOne : rho ≠ 1 := by
    intro h
    subst rho
    rw [riemannZeta₁_one] at hrhoReg
    exact one_ne_zero hrhoReg
   have hrhoZero : riemannZeta rho = 0 := by
    have hfactor := riemannZeta_eq_inv_sub_mul hrhoOne
    rw [hrhoReg, mul_zero] at hfactor
    exact hfactor
   calc
    delta ≤ |t - rho.im| := hclearSigned rho hrhoZero hrhoOne
    _ = |(s - rho).im| := by simp [s]
    _ ≤ ‖s - rho‖ := Complex.abs_im_le_norm _
  have hsum0 := zbu0
   D hDfinite hDnonneg hdelta hDsep
  have hmass0 := hmass t
  have hprodMass :
    (Ad : ℝ) * Real.log (|t| + 2) ≤ (A : ℝ) * (2 * L) :=
   mul_le_mul hAdAReal hlogt hlogt0 hA0
  have hmassBound : ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) ≤
    4 * (A : ℝ) * L := by
   calc
    _ ≤ 2 * (Ad : ℝ) * Real.log (|t| + 2) := by
     simpa [D] using hmass0
    _ ≤ 2 * ((A : ℝ) * (2 * L)) := by nlinarith
    _ = 4 * (A : ℝ) * L := by ring
  have hsum : ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
    4 * (A : ℝ) * C * L ^ 2 := by
   calc
    _ ≤ ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) / delta := hsum0
    _ ≤ (4 * (A : ℝ) * L) / delta :=
     div_le_div_of_nonneg_right hmassBound hdelta.le
    _ = 4 * (A : ℝ) * C * L ^ 2 := by
     dsimp [delta]
     field_simp
  have hTnorm : 2 ≤ ‖s - 1‖ := by
   calc
    2 ≤ |t| := by simpa [htAbs] using hT.trans hU.1
    _ = |(s - 1).im| := by simp [s]
    _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
  have hpole : ‖(s - 1)⁻¹‖ ≤ 1 / 2 := by
   rw [norm_inv]
   simpa [one_div] using
    one_div_le_one_div_of_le (by norm_num) hTnorm
  have hrelation :=
   zcI0
    s hsOne hsZeta
  have hCLtwo : (2 : ℝ) ≤ (C : ℝ) * L := by
   nlinarith [mul_le_mul hCreal hLone
    (by norm_num : (0 : ℝ) ≤ 1) hC0]
  have hAL0 : 0 ≤ (A : ℝ) * L := mul_nonneg hA0 hL0
  have hscaleProduct : 2 * ((A : ℝ) * L) ≤
    ((C : ℝ) * L) * ((A : ℝ) * L) :=
   mul_le_mul_of_nonneg_right hCLtwo hAL0
  have hhalf : (1 / 2 : ℝ) ≤
    (2 / 3) * (A : ℝ) * C * L ^ 2 := by
   have hAreal : (37 : ℝ) ≤ A := by exact_mod_cast hA37
   nlinarith [mul_le_mul hCreal hLone
    (by norm_num : (0 : ℝ) ≤ 1) hC0]
  have hregularTotal : ‖logDeriv riemannZeta₁ s‖ ≤
    ‖logDeriv riemannZeta₁ s -
     ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ +
    ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := by
   calc
    ‖logDeriv riemannZeta₁ s‖ =
      ‖(logDeriv riemannZeta₁ s -
        ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)) +
       ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
  calc
   ‖logDeriv riemannZeta s‖ =
     ‖logDeriv riemannZeta₁ s - (s - 1)⁻¹‖ := by
    have heq : logDeriv riemannZeta s =
      logDeriv riemannZeta₁ s - (s - 1)⁻¹ := by
     linear_combination -hrelation
    rw [heq]
   _ ≤ ‖logDeriv riemannZeta₁ s‖ + ‖(s - 1)⁻¹‖ := norm_sub_le _ _
   _ ≤ (‖logDeriv riemannZeta₁ s -
      ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ +
     ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖) +
      ‖(s - 1)⁻¹‖ := add_le_add hregularTotal le_rfl
   _ ≤ 32 * (A : ℝ) * L / 3 +
     4 * (A : ℝ) * C * L ^ 2 + 1 / 2 :=
    add_le_add (add_le_add hresidual hsum) hpole
   _ ≤ 10 * (A : ℝ) * C * L ^ 2 := by
    nlinarith [hscaleProduct, hhalf]
 constructor
 ·have hu := hbound U (abs_of_nonneg hU0)
    (fun rho hrho hrhoOne =>
     (hclear rho (Or.inl hrhoOne) (by simpa using hrho)).1)
    sigma hsigmaLower hsigmaUpper
  simpa [L, DirichletCharacter.LFunction_modOne_eq] using hu
 ·have hl := hbound (-U) (by rw [abs_neg, abs_of_nonneg hU0])
    (fun rho hrho hrhoOne => by
     have hc :=
      (hclear rho (Or.inl hrhoOne) (by simpa using hrho)).2
     convert hc using 1
     rw [show -U - rho.im = -(U + rho.im) by ring, abs_neg])
    sigma hsigmaLower hsigmaUpper
  simpa [L, sub_eq_add_neg, DirichletCharacter.LFunction_modOne_eq]
   using hl
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex MeasureTheory Set
open scoped Interval
noncomputable section
lemma zfO0
  {C : ℕ} (hC : 2 ≤ C) {T U : ℝ} (hT : 2 ≤ T)
  (hU : U ∈ Icc T (T + 1))
  (hclear : ∀ rho : ℂ,
   (rho ≠ 1 ∨ (1 : DirichletCharacter ℂ 1) ≠ 1) →
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) rho = 0 →
     (1 / ((C : ℝ) * Real.log (T + 2)) ≤ |U - rho.im|) ∧
     (1 / ((C : ℝ) * Real.log (T + 2)) ≤ |U + rho.im|))
  {x : ℝ} (_hx : 2 ≤ x) :
  IntervalIntegrable
    (fun sigma : ℝ => za0
     (1 : DirichletCharacter ℂ 1) x ((sigma : ℂ) + U * I))
    volume (-1 / 2) (1 + 1 / Real.log x) ∧
   IntervalIntegrable
    (fun sigma : ℝ => za0
     (1 : DirichletCharacter ℂ 1) x ((sigma : ℂ) - U * I))
    volume (-1 / 2) (1 + 1 / Real.log x) := by
 let L : ℝ := Real.log (T + 2)
 let delta : ℝ := 1 / ((C : ℝ) * L)
 have hLone : (1 : ℝ) ≤ L := by
  simpa [L] using zbH0 hT
 have hCreal : (2 : ℝ) ≤ C := by exact_mod_cast hC
 have hdelta : 0 < delta :=
  one_div_pos.mpr (mul_pos (by linarith) (by linarith))
 have hUpos : 0 < U := by linarith [hT, hU.1]
 have hupperOne : ∀ sigma : ℝ, ((sigma : ℂ) + U * I) ≠ 1 := by
  intro sigma hs
  have him := congrArg Complex.im hs
  simp at him
  linarith
 have hlowerOne : ∀ sigma : ℝ, ((sigma : ℂ) - U * I) ≠ 1 := by
  intro sigma hs
  have him := congrArg Complex.im hs
  simp at him
  linarith
 have hupperNonzero : ∀ sigma : ℝ,
   DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)
    ((sigma : ℂ) + U * I) ≠ 0 := by
  intro sigma hsZero
  have hc := (hclear ((sigma : ℂ) + U * I)
   (Or.inl (hupperOne sigma)) hsZero).1
  have hfalse : delta ≤ 0 := by simpa [delta, L] using hc
  linarith
 have hlowerNonzero : ∀ sigma : ℝ,
   DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)
    ((sigma : ℂ) - U * I) ≠ 0 := by
  intro sigma hsZero
  have hc := (hclear ((sigma : ℂ) - U * I)
   (Or.inl (hlowerOne sigma)) hsZero).2
  have hfalse : delta ≤ 0 := by simpa [delta, L] using hc
  linarith
 have hupperPath : Continuous (fun sigma : ℝ => (sigma : ℂ) + U * I) :=
  Complex.continuous_ofReal.add continuous_const
 have hlowerPath : Continuous (fun sigma : ℝ => (sigma : ℂ) - U * I) :=
  Complex.continuous_ofReal.sub continuous_const
 have hupperContinuous : Continuous (fun sigma : ℝ =>
   za0 (1 : DirichletCharacter ℂ 1) x
    ((sigma : ℂ) + U * I)) := by
  rw [continuous_iff_continuousAt]
  intro sigma
  have hdiff :=
   zbs0
    x (hupperOne sigma) (hupperNonzero sigma)
  have hcomp := hdiff.continuousAt.comp
   (f := fun r : ℝ => (r : ℂ) + U * I) hupperPath.continuousAt
  change ContinuousAt
   (za0
    (1 : DirichletCharacter ℂ 1) x ∘
     fun r : ℝ => (r : ℂ) + U * I) sigma
  exact hcomp
 have hlowerContinuous : Continuous (fun sigma : ℝ =>
   za0 (1 : DirichletCharacter ℂ 1) x
    ((sigma : ℂ) - U * I)) := by
  rw [continuous_iff_continuousAt]
  intro sigma
  have hdiff :=
   zbs0
    x (hlowerOne sigma) (hlowerNonzero sigma)
  have hcomp := hdiff.continuousAt.comp
   (f := fun r : ℝ => (r : ℂ) - U * I) hlowerPath.continuousAt
  change ContinuousAt
   (za0
    (1 : DirichletCharacter ℂ 1) x ∘
     fun r : ℝ => (r : ℂ) - U * I) sigma
  exact hcomp
 exact ⟨hupperContinuous.intervalIntegrable _ _,
  hlowerContinuous.intervalIntegrable _ _⟩
theorem
  zfP0 :
  ∃ A : ℕ, 37 ≤ A ∧
   ∀ C : ℕ, 2 ≤ C →
    ∀ (x T U : ℝ), 2 ≤ T → T ≤ x →
     U ∈ Icc T (T + 1) →
      (∀ rho : ℂ,
       (rho ≠ 1 ∨ (1 : DirichletCharacter ℂ 1) ≠ 1) →
        DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ 1) rho = 0 →
         (1 / ((C : ℝ) * Real.log (T + 2)) ≤
          |U - rho.im|) ∧
         (1 / ((C : ℝ) * Real.log (T + 2)) ≤
          |U + rho.im|)) →
       ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
         za0
          (1 : DirichletCharacter ℂ 1) x
          ((sigma : ℂ) + U * I)‖ ≤
        640 * (A : ℝ) * C * x * Real.log x ^ 2 / T ∧
       ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
         za0
          (1 : DirichletCharacter ℂ 1) x
          ((sigma : ℂ) - U * I)‖ ≤
        640 * (A : ℝ) * C * x * Real.log x ^ 2 / T := by
 obtain ⟨A, hA, hpointwise⟩ :=
  zfN0
 refine ⟨A, hA, ?_⟩
 intro C hC x T U hT hTx hU hclear
 let a : ℝ := -1 / 2
 let b : ℝ := 1 + 1 / Real.log x
 let L : ℝ := Real.log (T + 2)
 let Q : ℝ := Real.log x
 let K : ℝ := 10 * (A : ℝ) * C * L ^ 2
 have hx : 2 ≤ x := hT.trans hTx
 have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
 have hab : a ≤ b := by
  dsimp [a, b]
  linarith [one_div_pos.mpr hlogx]
 have hlogHalf : (1 / 2 : ℝ) < Real.log x := by
  have hlogTwo : Real.log 2 ≤ Real.log x :=
   Real.log_le_log (by norm_num) hx
  nlinarith [Real.log_two_gt_d9]
 have hinvLog : 1 / Real.log x ≤ 2 := by
  apply (div_le_iff₀ hlogx).2
  nlinarith
 have hbThree : b ≤ 3 := by dsimp [b]; linarith
 have hlength : b - a ≤ 4 := by dsimp [a]; linarith
 have hTpos : 0 < T := by linarith
 have hU0 : 0 ≤ U := by linarith [hT, hU.1]
 have htUpper : T ≤ |U| := by
  simpa [abs_of_nonneg hU0] using hU.1
 have htLower : T ≤ |-U| := by simpa [abs_neg] using htUpper
 have hLone : (1 : ℝ) ≤ L := by
  simpa [L] using zbH0 hT
 have hK0 : 0 ≤ K := by dsimp [K]; positivity
 have hintegrable :=
  zfO0
   hC hT hU hclear hx
 have hupperLog : ∀ r ∈ Icc a b,
   ‖logDeriv (DirichletCharacter.LFunction
    (1 : DirichletCharacter ℂ 1)) ((r : ℂ) + U * I)‖ ≤ K := by
  intro r hr
  have hp := hpointwise C hC T U r hT hU
   (by dsimp [a] at hr; linarith [hr.1])
   (hr.2.trans hbThree) hclear
  simpa [K, L] using hp.1
 have hlowerLog : ∀ r ∈ Icc a b,
   ‖logDeriv (DirichletCharacter.LFunction
    (1 : DirichletCharacter ℂ 1))
     ((r : ℂ) + ((-U : ℝ) : ℂ) * I)‖ ≤ K := by
  intro r hr
  have hp := hpointwise C hC T U r hT hU
   (by dsimp [a] at hr; linarith [hr.1])
   (hr.2.trans hbThree) hclear
  simpa [K, L, sub_eq_add_neg] using hp.2
 have hlowerIntegrable : IntervalIntegrable
   (fun r : ℝ => za0
    (1 : DirichletCharacter ℂ 1) x
     ((r : ℂ) + ((-U : ℝ) : ℂ) * I)) volume a b := by
  simpa [a, b, sub_eq_add_neg] using hintegrable.2
 have hupperRaw :=
  zbt0
   (1 : DirichletCharacter ℂ 1)
   (x := x) (a := a) (b := b) (t := U) (T := T) (K := K)
   hx hab (by simp [b]) hTpos htUpper hK0
   (by simpa [a, b] using hintegrable.1) hupperLog
 have hlowerRaw :=
  zbt0
   (1 : DirichletCharacter ℂ 1)
   (x := x) (a := a) (b := b) (t := -U) (T := T) (K := K)
   hx hab (by simp [b]) hTpos htLower hK0 hlowerIntegrable hlowerLog
 have hL0 : 0 ≤ L := zero_le_one.trans hLone
 have hargPos : 0 < T + 2 := by linarith
 have harg : T + 2 ≤ x ^ 2 := by
  have hxpoly : x + 2 ≤ x ^ 2 := by
   nlinarith [mul_nonneg (sub_nonneg.mpr hx)
    (by linarith : 0 ≤ x + 1)]
  nlinarith
 have hLQ : L ≤ 2 * Q := by
  calc
   L = Real.log (T + 2) := rfl
   _ ≤ Real.log (x ^ 2) := Real.log_le_log hargPos harg
   _ = 2 * Q := by rw [Real.log_pow]; simp [Q]
 have hLsq : L ^ 2 ≤ 4 * Q ^ 2 := by
  calc
   L ^ 2 ≤ (2 * Q) ^ 2 := pow_le_pow_left₀ hL0 hLQ 2
   _ = 4 * Q ^ 2 := by ring
 have hselectedUpper :
   ‖∫ r in a..b, za0
     (1 : DirichletCharacter ℂ 1) x ((r : ℂ) + U * I)‖ ≤
    160 * (A : ℝ) * C * x * L ^ 2 / T := by
  calc
   _ ≤ (4 * K * x / T) * (b - a) := hupperRaw
   _ ≤ (4 * K * x / T) * 4 :=
    mul_le_mul_of_nonneg_left hlength (by positivity)
   _ = 160 * (A : ℝ) * C * x * L ^ 2 / T := by
    simp [K]
    ring
 have hselectedLower :
   ‖∫ r in a..b, za0
     (1 : DirichletCharacter ℂ 1) x
      ((r : ℂ) + ((-U : ℝ) : ℂ) * I)‖ ≤
    160 * (A : ℝ) * C * x * L ^ 2 / T := by
  calc
   _ ≤ (4 * K * x / T) * (b - a) := hlowerRaw
   _ ≤ (4 * K * x / T) * 4 :=
    mul_le_mul_of_nonneg_left hlength (by positivity)
   _ = 160 * (A : ℝ) * C * x * L ^ 2 / T := by
    simp [K]
    ring
 have hcoefficient : 0 ≤ 160 * (A : ℝ) * C * x := by positivity
 have hsourceNumerator :
   160 * (A : ℝ) * C * x * L ^ 2 ≤
    640 * (A : ℝ) * C * x * Q ^ 2 := by
  calc
   _ ≤ (160 * (A : ℝ) * C * x) * (4 * Q ^ 2) :=
    mul_le_mul_of_nonneg_left hLsq hcoefficient
   _ = 640 * (A : ℝ) * C * x * Q ^ 2 := by ring
 constructor
 ·have hfinal := hselectedUpper.trans
   (div_le_div_of_nonneg_right hsourceNumerator hTpos.le)
  simpa [a, b, L, Q] using hfinal
 ·have hfinal := hselectedLower.trans
   (div_le_div_of_nonneg_right hsourceNumerator hTpos.le)
  simpa [a, b, L, Q, sub_eq_add_neg] using hfinal
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex MeasureTheory Metric Set
open scoped Interval
noncomputable section
lemma zfQ0 :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ t : ℝ,
        ‖logDeriv (DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ 1))
            (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤
          10 * (A : ℝ) * Real.log (|t| + 2) := by
  obtain ⟨Af, hAf, hfixed⟩ :=
    exists_nat_norm_logDeriv_riemannZeta₁_sub_radiusSix_divisor_finsum_le
  obtain ⟨Ad, _hAd, hmass⟩ :=
    exists_nat_finsum_divisor_riemannZeta₁_radiusSix_le
  let A := max Af Ad
  refine ⟨A, hAf.trans (Nat.le_max_left Af Ad), ?_⟩
  intro t
  let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + t * I
  let D : ℂ → ℤ := MeromorphicOn.divisor riemannZeta₁
    (closedBall ((2 : ℂ) + t * I) 6)
  let L : ℝ := Real.log (|t| + 2)
  have hL0 : 0 ≤ L := by
    dsimp [L]
    exact Real.log_nonneg (by linarith [abs_nonneg t])
  have hsDisk : s ∈ closedBall ((2 : ℂ) + t * I) 3 := by
    rw [mem_closedBall, Complex.dist_eq]
    have hsSub : s - ((2 : ℂ) + t * I) = ((-5 / 2 : ℝ) : ℂ) := by
      dsimp [s]
      push_cast
      ring
    rw [hsSub, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hsOne : s ≠ 1 := by
    intro hsEq
    have hre := congrArg Complex.re hsEq
    norm_num [s] at hre
  have hsZeta : riemannZeta s ≠ 0 := by
    intro hsZero
    have hsep :=
      zbf0
        (1 : DirichletCharacter ℂ 1)
        DirichletCharacter.isPrimitive_one_level_one t (by
          simpa [DirichletCharacter.LFunction_modOne_eq] using hsZero)
    rw [show (((-1 / 2 : ℝ) : ℂ) + t * I) = s by rfl,
      sub_self, norm_zero] at hsep
    norm_num at hsep
  have hsZetaOne : riemannZeta₁ s ≠ 0 := by
    intro hsZero
    have hfactor := riemannZeta_eq_inv_sub_mul hsOne
    rw [hsZero, mul_zero] at hfactor
    exact hsZeta hfactor
  have hAfAReal : (Af : ℝ) ≤ A := by
    exact_mod_cast Nat.le_max_left Af Ad
  have hAdAReal : (Ad : ℝ) ≤ A := by
    exact_mod_cast Nat.le_max_right Af Ad
  have hA37 : 37 ≤ A := hAf.trans (Nat.le_max_left Af Ad)
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have hresidual0 := hfixed t s hsDisk hsZetaOne
  have hresidual :
      ‖logDeriv riemannZeta₁ s -
          ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
        16 * ((A : ℝ) * L) / 3 := by
    calc
      _ ≤ 16 * ((Af : ℝ) * L) / 3 := by
        simpa [D, L] using hresidual0
      _ ≤ 16 * ((A : ℝ) * L) / 3 := by gcongr
  have hDfinite : D.support.Finite := by
    simpa [D] using divisor_riemannZeta₁_closedBall_support_finite
      ((2 : ℂ) + t * I) 6
  have hDnonneg : 0 ≤ D := by
    intro rho
    exact (divisor_riemannZeta₁_nonneg
      (closedBall ((2 : ℂ) + t * I) 6)) rho
  have hDsep : ∀ rho ∈ D.support, (1 / 2 : ℝ) ≤ ‖s - rho‖ := by
    intro rho hrho
    have hrhoDisk : rho ∈ closedBall ((2 : ℂ) + t * I) 6 :=
      (MeromorphicOn.divisor riemannZeta₁
        (closedBall ((2 : ℂ) + t * I) 6)).supportWithinDomain
          (by simpa [D] using hrho)
    have hrhoReg : riemannZeta₁ rho = 0 :=
      (mem_support_divisor_riemannZeta₁_iff hrhoDisk).1
        (by simpa [D] using hrho)
    have hrhoOne : rho ≠ 1 := by
      intro hrhoEq
      subst rho
      rw [riemannZeta₁_one] at hrhoReg
      exact one_ne_zero hrhoReg
    have hrhoZeta : riemannZeta rho = 0 := by
      have hfactor := riemannZeta_eq_inv_sub_mul hrhoOne
      rw [hrhoReg, mul_zero] at hfactor
      exact hfactor
    simpa [s, DirichletCharacter.LFunction_modOne_eq] using
      zbf0
        (1 : DirichletCharacter ℂ 1)
        DirichletCharacter.isPrimitive_one_level_one t (by
          simpa [DirichletCharacter.LFunction_modOne_eq] using hrhoZeta)
  have hsum0 := zbu0 D hDfinite hDnonneg
    (show (0 : ℝ) < 1 / 2 by norm_num) hDsep
  have hmass0 := hmass t
  have hmassA : ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) ≤
      2 * (A : ℝ) * L := by
    calc
      _ ≤ 2 * (Ad : ℝ) * L := by simpa [D, L] using hmass0
      _ ≤ 2 * (A : ℝ) * L := by gcongr
  have hsum : ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
      4 * (A : ℝ) * L := by
    calc
      _ ≤ ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) / (1 / 2) := hsum0
      _ ≤ (2 * (A : ℝ) * L) / (1 / 2) := by gcongr
      _ = 4 * (A : ℝ) * L := by ring
  have hregular : ‖logDeriv riemannZeta₁ s‖ ≤
      16 * ((A : ℝ) * L) / 3 + 4 * (A : ℝ) * L := by
    calc
      ‖logDeriv riemannZeta₁ s‖ =
          ‖(logDeriv riemannZeta₁ s -
              ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)) +
            ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := by ring_nf
      _ ≤ ‖logDeriv riemannZeta₁ s -
              ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ +
            ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hresidual hsum
  have hsPoleNorm : (3 / 2 : ℝ) ≤ ‖s - 1‖ := by
    calc
      (3 / 2 : ℝ) = |(s - 1).re| := by norm_num [s]
      _ ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
  have hpole : ‖(s - 1)⁻¹‖ ≤ 2 / 3 := by
    rw [norm_inv]
    calc
      ‖s - 1‖⁻¹ ≤ (3 / 2 : ℝ)⁻¹ :=
        by simpa [one_div] using
          one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 2)
            hsPoleNorm
      _ = 2 / 3 := by norm_num
  have hrelation :=
    zcI0
      s hsOne hsZeta
  have hlogTwo : Real.log 2 ≤ L := by
    dsimp [L]
    exact Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hLhalf : (1 / 2 : ℝ) ≤ L := by
    nlinarith [Real.log_two_gt_d9]
  have hAreal : (37 : ℝ) ≤ A := by exact_mod_cast hA37
  have hALone : (1 : ℝ) ≤ (A : ℝ) * L := by nlinarith
  have hzetaBound : ‖logDeriv riemannZeta s‖ ≤
      10 * (A : ℝ) * L := by
    have heq : logDeriv riemannZeta s =
        logDeriv riemannZeta₁ s - (s - 1)⁻¹ := by
      linear_combination -hrelation
    rw [heq]
    calc
      ‖logDeriv riemannZeta₁ s - (s - 1)⁻¹‖ ≤
          ‖logDeriv riemannZeta₁ s‖ + ‖(s - 1)⁻¹‖ := norm_sub_le _ _
      _ ≤ (16 * ((A : ℝ) * L) / 3 + 4 * (A : ℝ) * L) +
          2 / 3 := add_le_add hregular hpole
      _ ≤ 10 * (A : ℝ) * L := by nlinarith
  simpa [s, L, DirichletCharacter.LFunction_modOne_eq] using hzetaBound
lemma zfR0
  (x U : ℝ) :
  IntervalIntegrable
   (fun t : ℝ => za0
    (1 : DirichletCharacter ℂ 1) x
     (((-1 / 2 : ℝ) : ℂ) + t * Complex.I))
   MeasureTheory.volume (-U) U := by
 have hone : ∀ t : ℝ, (((-1 / 2 : ℝ) : ℂ) + t * I) ≠ 1 := by
  intro t ht
  have hre := congrArg Complex.re ht
  norm_num at hre
 have hnonzero : ∀ t : ℝ,
   DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)
    (((-1 / 2 : ℝ) : ℂ) + t * I) ≠ 0 := by
  intro t htZero
  have hsep :=
   zbf0
    (1 : DirichletCharacter ℂ 1)
    DirichletCharacter.isPrimitive_one_level_one t htZero
  rw [sub_self, norm_zero] at hsep
  norm_num at hsep
 have hpath : Continuous (fun t : ℝ => ((-1 / 2 : ℝ) : ℂ) + t * I) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
 have hcontinuous : Continuous (fun t : ℝ =>
   za0 (1 : DirichletCharacter ℂ 1) x
    (((-1 / 2 : ℝ) : ℂ) + t * I)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hdiff :=
   zbs0
    x (hone t) (hnonzero t)
  have hcomp := hdiff.continuousAt.comp
   (f := fun r : ℝ => ((-1 / 2 : ℝ) : ℂ) + r * I)
   hpath.continuousAt
  change ContinuousAt
   (za0
    (1 : DirichletCharacter ℂ 1) x ∘
     fun r : ℝ => ((-1 / 2 : ℝ) : ℂ) + r * I) t
  exact hcomp
 exact hcontinuous.intervalIntegrable _ _
theorem
  zfS0 :
  ∃ A : ℕ, 37 ≤ A ∧
   ∀ (x T U : ℝ), 2 ≤ T → T ≤ x →
    U ∈ Set.Icc T (T + 1) →
     ‖∫ t in -U..U,
       za0
        (1 : DirichletCharacter ℂ 1) x
         (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤
      720 * (A : ℝ) * x * Real.log x ^ 2 / T := by
 obtain ⟨A, hA, hpointwise⟩ :=
  zfQ0
 refine ⟨A, hA, ?_⟩
 intro x T U hT hTx hU
 let L : ℝ := Real.log (U + 2)
 let R : ℝ := Real.log (U + 1)
 let Q : ℝ := Real.log x
 let K : ℝ := 10 * (A : ℝ) * L
 have hx : 2 ≤ x := hT.trans hTx
 have hU0 : 0 ≤ U := by linarith [hT, hU.1]
 have hL0 : 0 ≤ L := by
  dsimp [L]
  exact Real.log_nonneg (by linarith)
 have hR0 : 0 ≤ R := by
  dsimp [R]
  exact Real.log_nonneg (by linarith)
 have hK0 : 0 ≤ K := by dsimp [K]; positivity
 have hintegrable :=
  zfR0 x U
 have hlogBound : ∀ t ∈ Icc (-U) U,
   ‖logDeriv (DirichletCharacter.LFunction
    (1 : DirichletCharacter ℂ 1))
     (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤ K := by
  intro t ht
  have htAbs : |t| ≤ U := abs_le.mpr ht
  have hlog : Real.log (|t| + 2) ≤ L := by
   dsimp [L]
   exact Real.log_le_log (by positivity) (by linarith)
  have hp := hpointwise t
  calc
   _ ≤ 10 * (A : ℝ) * Real.log (|t| + 2) := hp
   _ ≤ 10 * (A : ℝ) * L := by gcongr
   _ = K := rfl
 have hraw :=
  zcJ0
   (1 : DirichletCharacter ℂ 1) hx hU0 hK0 hintegrable hlogBound
 have hxpos : 0 < x := by linarith
 have hxPlusThree : x + 3 ≤ x ^ 3 := by
  have hxSq : (3 : ℝ) ≤ x ^ 2 := by
   nlinarith [mul_nonneg (sub_nonneg.mpr hx)
    (show (0 : ℝ) ≤ x + 2 by linarith)]
  have hmul : 0 ≤ x * (x ^ 2 - 3) :=
   mul_nonneg hxpos.le (sub_nonneg.mpr hxSq)
  nlinarith
 have hxPlusTwo : x + 2 ≤ x ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx)
   (show (0 : ℝ) ≤ x + 1 by linarith)]
 have hUxOne : U ≤ x + 1 := by
  calc
   U ≤ T + 1 := hU.2
   _ ≤ x + 1 := by linarith
 have hleftArg : U + 2 ≤ x ^ 3 :=
  (by linarith : U + 2 ≤ x + 3).trans hxPlusThree
 have hrightArg : U + 1 ≤ x ^ 2 :=
  (by linarith : U + 1 ≤ x + 2).trans hxPlusTwo
 have hQ0 : 0 ≤ Q := by
  dsimp [Q]
  exact Real.log_nonneg (by linarith)
 have hLQ : L ≤ 3 * Q := by
  calc
   L = Real.log (U + 2) := rfl
   _ ≤ Real.log (x ^ 3) := Real.log_le_log (by linarith) hleftArg
   _ = 3 * Q := by rw [Real.log_pow]; simp [Q]
 have hRQ : R ≤ 2 * Q := by
  calc
   R = Real.log (U + 1) := rfl
   _ ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) hrightArg
   _ = 2 * Q := by rw [Real.log_pow]; simp [Q]
 have hLR : L * R ≤ 6 * Q ^ 2 := by
  calc
   L * R ≤ (3 * Q) * (2 * Q) :=
    mul_le_mul hLQ hRQ hR0 (by positivity)
   _ = 6 * Q ^ 2 := by ring
 have hsource :
   ‖∫ t in -U..U,
     za0
      (1 : DirichletCharacter ℂ 1) x
       (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
    720 * (A : ℝ) * Q ^ 2 := by
  calc
   _ ≤ 12 * K * R := by simpa [R] using hraw
   _ = (120 * (A : ℝ)) * (L * R) := by simp [K]; ring
   _ ≤ (120 * (A : ℝ)) * (6 * Q ^ 2) :=
    mul_le_mul_of_nonneg_left hLR (by positivity)
   _ = 720 * (A : ℝ) * Q ^ 2 := by ring
 have hTpos : 0 < T := by linarith
 have hratio : (1 : ℝ) ≤ x / T :=
  (le_div_iff₀ hTpos).2 (by simpa using hTx)
 calc
  _ ≤ 720 * (A : ℝ) * Q ^ 2 := hsource
  _ ≤ (720 * (A : ℝ) * Q ^ 2) * (x / T) :=
   le_mul_of_one_le_right (by positivity) hratio
  _ = 720 * (A : ℝ) * x * Real.log x ^ 2 / T := by simp [Q]; ring
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Set
open scoped BigOperators Interval
noncomputable section
theorem
  zfT0 :
  ∃ A : ℕ, 37 ≤ A ∧
   ∃ C : ℕ, 2 ≤ C ∧
    ∀ (q : ℕ) [NeZero q]
     (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
      ∀ T : ℝ, 2 ≤ T →
       ∃ U : ℝ, U ∈ Set.Icc T (T + 1) ∧
        (∀ rho : ℂ,
         (rho ≠ 1 ∨ chi ≠ 1) →
          DirichletCharacter.LFunction chi rho = 0 →
           (1 / ((C : ℝ) *
             Real.log ((q : ℝ) * (T + 2))) ≤
            |U - rho.im|) ∧
           (1 / ((C : ℝ) *
             Real.log ((q : ℝ) * (T + 2))) ≤
            |U + rho.im|)) ∧
        ∀ x : ℝ, T ≤ x →
         ‖zD0 chi x U -
           zg0 chi x T‖ ≤
          1700 * (A : ℝ) * C *
           zd0 x q T := by
 obtain ⟨Aph, hAph, hprimitiveHorizontal⟩ :=
  zfG0
 obtain ⟨Azh, hAzh, hzetaHorizontal⟩ :=
  zfP0
 obtain ⟨Apl, hApl, hprimitiveLeft⟩ :=
  zfL0
 obtain ⟨Azl, hAzl, hzetaLeft⟩ :=
  zfS0
 obtain ⟨As, hAs, hshell⟩ :=
  zfC0
 obtain ⟨C, hC, hselect⟩ :=
  zeF0
 let A := Aph + Azh + Apl + Azl + As
 have hA : 37 ≤ A := by
  dsimp [A]
  omega
 have hAphA : Aph ≤ A := by dsimp [A]; omega
 have hAzhA : Azh ≤ A := by dsimp [A]; omega
 have hAplA : Apl ≤ A := by dsimp [A]; omega
 have hAzlA : Azl ≤ A := by dsimp [A]; omega
 have hAsA : As ≤ A := by dsimp [A]; omega
 refine ⟨A, hA, C, hC, ?_⟩
 intro q _ chi hchi T hT
 obtain ⟨U, hU, hclear⟩ := hselect q chi T hT
 refine ⟨U, hU, hclear, ?_⟩
 intro x hTx
 let E := zd0 x q T
 have hx : 2 ≤ x := hT.trans hTx
 have hxone : 1 < x := one_lt_two.trans_le hx
 have hTpos : 0 < T := zero_lt_two.trans_le hT
 have hUpos : 0 < U := by linarith [hT, hU.1]
 have hCReal : (2 : ℝ) ≤ C := by exact_mod_cast hC
 have hCNonneg : (0 : ℝ) ≤ C := by linarith
 have hE : 0 ≤ E := by
  dsimp [E, zd0]
  positivity
 have hscaleWithC :
   ∀ (Ai : ℕ), Ai ≤ A → ∀ K : ℝ, 0 ≤ K →
    K * (Ai : ℝ) * C * E ≤ K * (A : ℝ) * C * E := by
  intro Ai hAi K hK
  apply mul_le_mul_of_nonneg_right _ hE
  apply mul_le_mul_of_nonneg_right _ hCNonneg
  apply mul_le_mul_of_nonneg_left _ hK
  exact_mod_cast hAi
 have hscaleWithoutC :
   ∀ (Ai : ℕ), Ai ≤ A → ∀ K : ℝ, 0 ≤ K →
    K * (Ai : ℝ) * E ≤ K * (A : ℝ) * E := by
  intro Ai hAi K hK
  apply mul_le_mul_of_nonneg_right _ hE
  apply mul_le_mul_of_nonneg_left _ hK
  exact_mod_cast hAi
 have hinside :
   zI0 chi
     (((-1 / 2 : ℝ) : ℂ) - U * I)
     (((1 + 1 / Real.log x : ℝ) : ℂ) + U * I) ⊆
    interior (Complex.Rectangle
     (((-1 / 2 : ℝ) : ℂ) - U * I)
     (((1 + 1 / Real.log x : ℝ) : ℂ) + U * I)) := by
  convert
   zeG0
    chi 0 C hxone hT hU hC hclear using 1 <;> norm_num
 have hcontour :=
  zfn0
   chi hxone hUpos hinside
 have hcandidates :=
  zfp0
   chi hchi x U hxone
 have hcorrection :=
  zfs0
   chi hT hTx
 have hshellRaw := hshell q chi hchi x T U hT hTx hU
 have hedgeBounds :
   (‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
     za0 chi x
      ((sigma : ℂ) + U * I)‖ ≤
     640 * (A : ℝ) * C * E) ∧
   (‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
     za0 chi x
      ((sigma : ℂ) - U * I)‖ ≤
     640 * (A : ℝ) * C * E) ∧
   ‖∫ t in -U..U,
     za0 chi x
      (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
    720 * (A : ℝ) * E := by
  by_cases hqOne : q = 1
  ·subst q
   have hchiOne : chi = (1 : DirichletCharacter ℂ 1) :=
    Subsingleton.elim _ _
   subst chi
   have hclearOne : ∀ rho : ℂ,
     (rho ≠ 1 ∨ (1 : DirichletCharacter ℂ 1) ≠ 1) →
      DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ 1) rho = 0 →
       (1 / ((C : ℝ) * Real.log (T + 2)) ≤
        |U - rho.im|) ∧
       (1 / ((C : ℝ) * Real.log (T + 2)) ≤
        |U + rho.im|) := by
    simpa using hclear
   have hh := hzetaHorizontal C hC x T U hT hTx hU hclearOne
   have hl := hzetaLeft x T U hT hTx hU
   have hhUpper :
     ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
       za0
        (1 : DirichletCharacter ℂ 1) x
        ((sigma : ℂ) + U * I)‖ ≤
      640 * (Azh : ℝ) * C * E := by
    calc
     _ ≤ 640 * (Azh : ℝ) * C * x * Real.log x ^ 2 / T := hh.1
     _ = 640 * (Azh : ℝ) * C * E := by
      dsimp [E, zd0]
      ring_nf
   have hhLower :
     ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
       za0
        (1 : DirichletCharacter ℂ 1) x
        ((sigma : ℂ) - U * I)‖ ≤
      640 * (Azh : ℝ) * C * E := by
    calc
     _ ≤ 640 * (Azh : ℝ) * C * x * Real.log x ^ 2 / T := hh.2
     _ = 640 * (Azh : ℝ) * C * E := by
      dsimp [E, zd0]
      ring_nf
   have hlBound :
     ‖∫ t in -U..U,
       za0
        (1 : DirichletCharacter ℂ 1) x
        (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
      720 * (Azl : ℝ) * E := by
    calc
     _ ≤ 720 * (Azl : ℝ) * x * Real.log x ^ 2 / T := hl
     _ = 720 * (Azl : ℝ) * E := by
      dsimp [E, zd0]
      ring_nf
   exact ⟨hhUpper.trans (hscaleWithC Azh hAzhA 640 (by norm_num)),
    hhLower.trans (hscaleWithC Azh hAzhA 640 (by norm_num)),
    hlBound.trans (hscaleWithoutC Azl hAzlA 720 (by norm_num))⟩
  ·have hq : 1 < q := by
    have hqpos := Nat.pos_of_ne_zero (NeZero.ne q)
    omega
   have hh :=
    hprimitiveHorizontal C hC q hq chi hchi x T U hT hTx hU hclear
   have hl := hprimitiveLeft q hq chi hchi x T U hT hTx hU
   have hlogEq :
     Real.log ((q : ℝ) * x) = Real.log (x * (q : ℝ)) := by
    rw [mul_comm]
   have hhUpper :
     ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
       za0 chi x
        ((sigma : ℂ) + U * I)‖ ≤
      640 * (Aph : ℝ) * C * E := by
    calc
     _ ≤ 640 * (Aph : ℝ) * C * x *
       Real.log ((q : ℝ) * x) ^ 2 / T := hh.1
     _ = 640 * (Aph : ℝ) * C * E := by
      rw [hlogEq]
      dsimp [E, zd0]
      ring_nf
   have hhLower :
     ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
       za0 chi x
        ((sigma : ℂ) - U * I)‖ ≤
      640 * (Aph : ℝ) * C * E := by
    calc
     _ ≤ 640 * (Aph : ℝ) * C * x *
       Real.log ((q : ℝ) * x) ^ 2 / T := hh.2
     _ = 640 * (Aph : ℝ) * C * E := by
      rw [hlogEq]
      dsimp [E, zd0]
      ring_nf
   have hlBound :
     ‖∫ t in -U..U,
       za0 chi x
        (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
      720 * (Apl : ℝ) * E := by
    calc
     _ ≤ 720 * (Apl : ℝ) * x *
       Real.log ((q : ℝ) * x) ^ 2 / T := hl
     _ = 720 * (Apl : ℝ) * E := by
      rw [hlogEq]
      dsimp [E, zd0]
      ring_nf
   exact ⟨hhUpper.trans (hscaleWithC Aph hAphA 640 (by norm_num)),
    hhLower.trans (hscaleWithC Aph hAphA 640 (by norm_num)),
    hlBound.trans (hscaleWithoutC Apl hAplA 720 (by norm_num))⟩
 have hremainder :=
  zfo0
   chi hCReal hE hedgeBounds.2.1 hedgeBounds.1 hedgeBounds.2.2
 have hshellBound :
   ‖zh0 chi x U -
     zh0 chi x T‖ ≤
    32 * (A : ℝ) * E := by
  exact hshellRaw.trans (hscaleWithoutC As hAsA 32 (by norm_num))
 have hmainDifference :
   ‖zg0 chi x U -
     zg0 chi x T‖ =
    ‖zh0 chi x U -
     zh0 chi x T‖ := by
  have heq :
    zg0 chi x U -
      zg0 chi x T =
     -(zh0 chi x U -
      zh0 chi x T) := by
   simp only [zg0]
   ring_nf
  rw [heq, norm_neg]
 have hdecomp :
   zD0 chi x U -
     zg0 chi x T =
    zbh0 chi x U +
     zE0 chi x +
     (zg0 chi x U -
      zg0 chi x T) := by
  rw [hcontour, hcandidates]
  ring_nf
 rw [hdecomp]
 calc
  _ ≤ ‖zbh0 chi x U‖ +
     ‖zE0 chi x‖ +
     ‖zg0 chi x U -
      zg0 chi x T‖ := norm_add₃_le
  _ ≤ 1640 * (A : ℝ) * C * E + 4 * E + 32 * (A : ℝ) * E := by
   rw [hmainDifference]
   gcongr
  _ ≤ 1700 * (A : ℝ) * C * E := by
   have hAReal : (37 : ℝ) ≤ A := by exact_mod_cast hA
   have hANonneg : (0 : ℝ) ≤ A := by linarith
   have hAE : 0 ≤ (A : ℝ) * E := mul_nonneg hANonneg hE
   nlinarith [mul_nonneg (sub_nonneg.mpr hCReal) hAE,
    mul_nonneg (sub_nonneg.mpr hAReal) hE]
  _ = 1700 * (A : ℝ) * C *
    zd0 x q T := by rfl
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex MeasureTheory
open scoped Interval
noncomputable section
noncomputable def ze0
  (y alpha U : ℝ) : ℂ :=
 (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
  ∫ t in -U..U,
   (y : ℂ) ^ ((alpha : ℂ) + t * I) /
    ((alpha : ℂ) + t * I)
def zj0 (x n : ℕ) : ℝ :=
 if n = 0 then 0
 else if n < x then 1
 else if n = x then 1 / 2
 else 0
@[simp]
lemma zcK0
  {x n : ℕ} (hn : 0 < n) (hnx : n < x) :
  zj0 x n = 1 := by
 simp [zj0, hn.ne', hnx]
@[simp]
lemma zfU0 {x : ℕ} (hx : 0 < x) :
  zj0 x x = 1 / 2 := by
 simp [zj0, hx.ne']
@[simp]
lemma zcL0
  {x n : ℕ} (hxn : x < n) :
  zj0 x n = 0 := by
 have hn : n ≠ 0 := (Nat.zero_lt_of_lt hxn).ne'
 simp [zj0, hn,
  Nat.not_lt.mpr hxn.le, hxn.ne']
private lemma zfV0
  {alpha : ℝ} (halpha : 0 < alpha) :
  Continuous fun t : ℝ =>
   (1 : ℂ) / ((alpha : ℂ) + t * I) := by
 apply continuous_const.div₀
 ·fun_prop
 ·intro t ht
  have hre := congrArg Complex.re ht
  simp at hre
  exact halpha.ne' hre
private lemma zfW0
  {alpha U : ℝ} (halpha : 0 < alpha) :
  (∫ t in -U..U, (1 : ℂ) / ((alpha : ℂ) + t * I)) =
   ((2 * Real.arctan (U / alpha) : ℝ) : ℂ) := by
 let g : ℝ → ℂ := fun t => (1 : ℂ) / ((alpha : ℂ) + t * I)
 have hg : Continuous g := by
  simpa [g] using zfV0 halpha
 have hgInt : IntervalIntegrable g volume (-U) U :=
  hg.intervalIntegrable _ _
 have hrePoint (t : ℝ) :
   (g t).re = alpha / (alpha ^ 2 + t ^ 2) := by
  simp [g, Complex.normSq_apply]
  congr 1; ring
 have himPoint (t : ℝ) : (g (-t)).im = -(g t).im := by
  simp [g, Complex.normSq_apply]
  ring
 have hre :
   (∫ t in -U..U, g t).re = 2 * Real.arctan (U / alpha) := by
  calc
   (∫ t in -U..U, g t).re = ∫ t in -U..U, (g t).re :=
    (intervalIntegral.intervalIntegral_re hgInt).symm
   _ = ∫ t in -U..U, alpha / (alpha ^ 2 + t ^ 2) := by
    apply intervalIntegral.integral_congr
    intro t _
    exact hrePoint t
   _ = Real.arctan (U / alpha) -
     Real.arctan ((-U) / alpha) :=
    integral_div_sq_add_sq
   _ = 2 * Real.arctan (U / alpha) := by
    rw [show (-U) / alpha = -(U / alpha) by ring,
     Real.arctan_neg]
    ring
 have him : (∫ t in -U..U, g t).im = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg
   (fun t : ℝ => (g t).im) (a := -U) (b := U)
  have hsame :
    (∫ t in -U..U, (g (-t)).im) =
     ∫ t in -U..U, (g t).im := by
   simpa using hcomp
  have hneg :
    (∫ t in -U..U, (g (-t)).im) =
     -(∫ t in -U..U, (g t).im) := by
   simp_rw [himPoint]
   exact intervalIntegral.integral_neg
  have hzero : (∫ t in -U..U, (g t).im) = 0 := by
   linarith
  calc
   (∫ t in -U..U, g t).im = ∫ t in -U..U, (g t).im :=
    (intervalIntegral.intervalIntegral_im hgInt).symm
   _ = 0 := hzero
 change (∫ t in -U..U, g t) =
  ((2 * Real.arctan (U / alpha) : ℝ) : ℂ)
 apply Complex.ext
 ·rw [Complex.ofReal_re]; exact hre
 ·rw [Complex.ofReal_im]; exact him
lemma zfX0
  {alpha U : ℝ} (halpha : 0 < alpha) :
  ze0 1 alpha U =
   ((Real.arctan (U / alpha) / Real.pi : ℝ) : ℂ) := by
 rw [ze0]
 have hfun :
   (∫ t in -U..U,
    ((1 : ℝ) : ℂ) ^ ((alpha : ℂ) + t * I) /
     ((alpha : ℂ) + t * I)) =
    ∫ t in -U..U, (1 : ℂ) / ((alpha : ℂ) + t * I) := by
  apply intervalIntegral.integral_congr
  intro t _
  simp
 rw [hfun, zfW0 halpha]
 push_cast
 field_simp [Real.pi_ne_zero]
private lemma zfY0 {z : ℝ} (hz : 0 ≤ z) :
  Real.arctan z ≤ z := by
 have h := intervalIntegral.integral_mono_on hz
  (intervalIntegral.intervalIntegrable_inv_one_add_sq (a := 0) (b := z))
  (show IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 z by
   exact intervalIntegrable_const)
  (fun t _ => inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t]))
 simpa using h
lemma zcM0
  {alpha U : ℝ} (halpha : 0 < alpha) (hU : 0 < U) :
  ‖ze0 1 alpha U - (1 / 2 : ℂ)‖ ≤
   alpha / (Real.pi * U) := by
 rw [zfX0 halpha]
 rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
  ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
 have hratio : 0 < U / alpha := div_pos hU halpha
 have hnonpos :
   Real.arctan (U / alpha) / Real.pi - 1 / 2 ≤ 0 := by
  rw [sub_nonpos, div_le_iff₀ Real.pi_pos]
  nlinarith [Real.arctan_lt_pi_div_two (U / alpha)]
 rw [abs_of_nonpos hnonpos]
 have hinv : (U / alpha)⁻¹ = alpha / U := by
  field_simp
 have hidentity :
   -(Real.arctan (U / alpha) / Real.pi - 1 / 2) =
    Real.arctan (alpha / U) / Real.pi := by
  rw [← hinv, Real.arctan_inv_of_pos hratio]
  field_simp [Real.pi_ne_zero]
  ring
 rw [hidentity]
 calc
  Real.arctan (alpha / U) / Real.pi ≤
    (alpha / U) / Real.pi := by
   exact div_le_div_of_nonneg_right
    (zfY0 (div_nonneg halpha.le hU.le))
    Real.pi_pos.le
  _ = alpha / (Real.pi * U) := by field_simp
end
end BoundedGaps.Maynard
end
section
open MeasureTheory Set
open scoped Interval
namespace BoundedGaps.Maynard
noncomputable section
private def zu0 (u t : ℝ) : ℝ :=
 Real.exp (-u * t) * Real.sin u
private def zH0 (X t : ℝ) : ℝ :=
 Real.exp (-X * t) * (Real.cos X + t * Real.sin X) / (1 + t ^ 2)
private lemma zfZ0 (X t : ℝ) :
  |Real.cos X + t * Real.sin X| ≤ Real.sqrt (1 + t ^ 2) := by
 apply Real.abs_le_sqrt
 nlinarith [sq_nonneg (t * Real.cos X - Real.sin X), Real.cos_sq_add_sin_sq X]
private lemma zcN0 (X t : ℝ) :
  ‖zH0 X t‖ ≤ Real.exp (-X * t) := by
 have hden : 0 < 1 + t ^ 2 := by positivity
 have hsqrt : Real.sqrt (1 + t ^ 2) ≤ 1 + t ^ 2 := by
  rw [Real.sqrt_le_left hden.le]
  nlinarith [sq_nonneg t]
 rw [zH0, Real.norm_eq_abs, abs_div, abs_mul,
  abs_of_pos (Real.exp_pos _), abs_of_pos hden]
 calc
  Real.exp (-X * t) * |Real.cos X + t * Real.sin X| / (1 + t ^ 2)
    ≤ Real.exp (-X * t) * Real.sqrt (1 + t ^ 2) / (1 + t ^ 2) := by
     gcongr
     exact zfZ0 X t
  _ ≤ Real.exp (-X * t) * (1 + t ^ 2) / (1 + t ^ 2) := by gcongr
  _ = Real.exp (-X * t) := by field_simp
private lemma zcO0 {X : ℝ} (hX : 0 < X) :
  IntegrableOn (zH0 X) (Ioi 0) := by
 refine (integrableOn_exp_mul_Ioi (a := -X) (by linarith) 0).mono' ?_ ?_
 ·unfold zH0
  exact ((by fun_prop : Continuous fun t : ℝ ↦
    Real.exp (-X * t) * (Real.cos X + t * Real.sin X)).div
   (by fun_prop : Continuous fun t : ℝ ↦ 1 + t ^ 2)
   (fun t ↦ by positivity)).aestronglyMeasurable
 filter_upwards with t
 exact zcN0 X t
private lemma zga0 {u : ℝ} (hu : 0 < u) :
  ∫ t in Ioi 0, zu0 u t = Real.sinc u := by
 unfold zu0
 rw [integral_mul_const, integral_exp_mul_Ioi (a := -u) (by linarith)]
 rw [Real.sinc_of_ne_zero hu.ne']
 simp
 field_simp
private lemma zgb0 {u : ℝ} (hu : 0 < u) :
  ∫ t in Ioi 0, ‖zu0 u t‖ ≤ 1 := by
 calc
  ∫ t in Ioi 0, ‖zu0 u t‖ =
    (∫ t in Ioi 0, Real.exp (-u * t)) * |Real.sin u| := by
     unfold zu0
     simp_rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
     rw [integral_mul_const]
  _ = |Real.sin u| / u := by
   rw [integral_exp_mul_Ioi (a := -u) (by linarith)]
   simp
   field_simp
  _ ≤ 1 := by
   rw [div_le_one hu]
   simpa [abs_of_pos hu] using (Real.abs_sin_le_abs : |Real.sin u| ≤ |u|)
private lemma zgc0 (X : ℝ) :
  Integrable (Function.uncurry zu0)
   ((volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioi 0))) := by
 have hmeas : AEStronglyMeasurable (Function.uncurry zu0)
   ((volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioi 0))) := by
  unfold zu0 Function.uncurry
  fun_prop
 rw [integrable_prod_iff hmeas]
 constructor
 ·filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu0 : 0 < u := hu.1
  simpa [zu0] using
   (integrableOn_exp_mul_Ioi (a := -u) (by linarith) 0).mul_const (Real.sin u)
 ·refine (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono'
   hmeas.norm.integral_prod_right' ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact zgb0 hu.1
private lemma zgd0 (t u : ℝ) :
  HasDerivAt
   (fun v : ℝ ↦
    -Real.exp (-v * t) * (Real.cos v + t * Real.sin v) / (1 + t ^ 2))
   (zu0 u t) u := by
 have hden : 1 + t ^ 2 ≠ 0 := by positivity
 have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (-v * t))
   (-t * Real.exp (-u * t)) u := by
  simpa only [Pi.neg_apply, id_eq, mul_neg, neg_mul, one_mul, mul_one, mul_comm] using
   ((hasDerivAt_id u).neg.mul_const t).exp
 have htrig : HasDerivAt (fun v : ℝ ↦ Real.cos v + t * Real.sin v)
   (-Real.sin u + t * Real.cos u) u :=
  (Real.hasDerivAt_cos u).add ((Real.hasDerivAt_sin u).const_mul t)
 have hvalue :
   -((-t * Real.exp (-u * t)) * (Real.cos u + t * Real.sin u) +
     Real.exp (-u * t) * (-Real.sin u + t * Real.cos u)) / (1 + t ^ 2) =
    zu0 u t := by
  unfold zu0
  field_simp [hden]
  ring_nf
 exact (by
  simpa only [Pi.mul_apply, Pi.neg_apply, Pi.div_apply, neg_mul] using
   ((hexp.mul htrig).neg.div_const (1 + t ^ 2)).congr_deriv hvalue)
private lemma zge0 (X t : ℝ) :
  ∫ u in (0 : ℝ)..X, zu0 u t =
   (1 - Real.exp (-X * t) * (Real.cos X + t * Real.sin X)) / (1 + t ^ 2) := by
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
  (fun u _ ↦ zgd0 t u)
  (Continuous.intervalIntegrable (by unfold zu0; fun_prop) 0 X)]
 simp only [Real.exp_zero, Real.cos_zero, Real.sin_zero, neg_zero, zero_mul]
 ring
private lemma zgf0 {X : ℝ} (hX : 0 < X) :
  ∫ u in (0 : ℝ)..X, Real.sinc u =
   Real.pi / 2 - ∫ t in Ioi 0, zH0 X t := by
 have hprod := zgc0 X
 have hprod' : Integrable (Function.uncurry zu0)
   ((volume.restrict (uIoc 0 X)).prod (volume.restrict (Ioi 0))) := by
  simpa [uIoc_of_le hX.le] using hprod
 have hswap := MeasureTheory.intervalIntegral_integral_swap hprod'
 have hleft :
   (∫ u in (0 : ℝ)..X, ∫ t in Ioi 0, zu0 u t) =
    ∫ u in (0 : ℝ)..X, Real.sinc u := by
  apply intervalIntegral.integral_congr_Ioo_of_le hX.le
  intro u hu
  exact zga0 hu.1
 have hright :
   (∫ t in Ioi 0, ∫ u in (0 : ℝ)..X, zu0 u t) =
    Real.pi / 2 - ∫ t in Ioi 0, zH0 X t := by
  simp_rw [zge0]
  have hbase : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (Ioi 0) :=
   integrable_inv_one_add_sq.integrableOn
  have hrem := zcO0 hX
  rw [show (fun t : ℝ ↦
     (1 - Real.exp (-X * t) * (Real.cos X + t * Real.sin X)) / (1 + t ^ 2)) =
    (fun t ↦ (1 + t ^ 2)⁻¹ - zH0 X t) by
     funext t
     rw [zH0]
     ring]
  rw [integral_sub hbase hrem, integral_Ioi_inv_one_add_sq]
  simp
 rw [← hleft, hswap, hright]
lemma zcP0
  {X : ℝ} (hX : 0 < X) :
  |(∫ u in (0 : ℝ)..X, Real.sinc u) - Real.pi / 2| ≤ X ^ (-1 : ℤ) := by
 rw [zgf0 hX]
 have hrem := zcO0 hX
 calc
  |(Real.pi / 2 - ∫ t in Ioi 0, zH0 X t) - Real.pi / 2| =
    |∫ t in Ioi 0, zH0 X t| := by ring_nf; simp
  _ ≤ ∫ t in Ioi 0, ‖zH0 X t‖ :=
   by
    simpa only [Real.norm_eq_abs] using
     (norm_integral_le_integral_norm
      (zH0 X) (μ := volume.restrict (Ioi 0)))
  _ ≤ ∫ t in Ioi 0, Real.exp (-X * t) := by
   exact integral_mono_ae hrem.norm
    (integrableOn_exp_mul_Ioi (a := -X) (by linarith) 0)
    (ae_of_all _ fun t ↦ zcN0 X t)
  _ = X ^ (-1 : ℤ) := by
   rw [integral_exp_mul_Ioi (a := -X) (by linarith)]
   simp [zpow_neg]
lemma zgg0
  {X : ℝ} (hX : X ≠ 0) :
  |(∫ u in (0 : ℝ)..X, Real.sinc u) -
   Real.sign X * (Real.pi / 2)| ≤ |X| ^ (-1 : ℤ) := by
 rcases lt_or_gt_of_ne hX with hXneg | hXpos
 ·have h := zcP0 (X := -X) (by linarith)
  have hneg : (∫ u in (0 : ℝ)..(-X), Real.sinc u) =
    -(∫ u in (0 : ℝ)..X, Real.sinc u) := by
   calc
    (∫ u in (0 : ℝ)..(-X), Real.sinc u) =
      ∫ u in (0 : ℝ)..(-X), Real.sinc (-u) := by
       apply intervalIntegral.integral_congr
       intro u _
       exact (Real.sinc_neg u).symm
    _ = ∫ u in X..(0 : ℝ), Real.sinc u := by
     simpa using (intervalIntegral.integral_comp_neg Real.sinc
      (a := (0 : ℝ)) (b := -X))
    _ = -(∫ u in (0 : ℝ)..X, Real.sinc u) :=
     intervalIntegral.integral_symm 0 X
  rw [hneg] at h
  have habs :
    |-(∫ u in (0 : ℝ)..X, Real.sinc u) - Real.pi / 2| =
     |(∫ u in (0 : ℝ)..X, Real.sinc u) + Real.pi / 2| := by
   rw [show -(∫ u in (0 : ℝ)..X, Real.sinc u) - Real.pi / 2 =
    -((∫ u in (0 : ℝ)..X, Real.sinc u) + Real.pi / 2) by ring, abs_neg]
  rw [habs] at h
  simpa [Real.sign_of_neg hXneg, abs_of_neg hXneg, zpow_neg] using h
 ·simpa [Real.sign_of_pos hXpos, abs_of_pos hXpos] using
   zcP0 hXpos
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex MeasureTheory Set
open scoped Interval
noncomputable section
private lemma zgh0
  {y t : ℝ} (hy : 0 < y) :
  zb0 y ((t : ℂ) * I) =
   ∫ u in (0 : ℝ)..Real.log y,
    Complex.exp (((t : ℂ) * I) * (u : ℂ)) := by
 by_cases ht : t = 0
 ·subst t
  simp [zeH0]
 ·have htI : (t : ℂ) * I ≠ 0 :=
   mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) I_ne_zero
  rw [zS0 hy htI,
   integral_exp_mul_complex htI]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
   ← Complex.ofReal_log hy.le]
  simp
  ring_nf
private lemma zgi0
  (U u : ℝ) :
  (∫ t in -U..U,
   Complex.exp (((t : ℂ) * I) * (u : ℂ))) =
   ((2 * U * Real.sinc (U * u) : ℝ) : ℂ) := by
 by_cases hu : u = 0
 ·subst u
  simp
  ring
 have hchange := intervalIntegral.integral_comp_mul_left
  (f := fun v : ℝ => Complex.exp ((v : ℂ) * I)) hu
  (a := -U) (b := U)
 have hpoint (t : ℝ) :
   Complex.exp (((t : ℂ) * I) * (u : ℂ)) =
    Complex.exp (((u * t : ℝ) : ℂ) * I) := by
  congr 1
  push_cast
  ring
 calc
  (∫ t in -U..U,
    Complex.exp (((t : ℂ) * I) * (u : ℂ))) =
    ∫ t in -U..U,
     Complex.exp (((u * t : ℝ) : ℂ) * I) := by
   apply intervalIntegral.integral_congr
   intro t _
   exact hpoint t
  _ = (u : ℂ)⁻¹ *
    ∫ v in u * (-U)..u * U,
     Complex.exp ((v : ℂ) * I) := by
   simpa [smul_eq_mul] using hchange
  _ = (u : ℂ)⁻¹ *
    ∫ v in -(U * u)..(U * u),
     Complex.exp ((v : ℂ) * I) := by
   congr 2 <;> ring
  _ = (u : ℂ)⁻¹ *
    ((2 * (U * u) * Real.sinc (U * u) : ℝ) : ℂ) := by
   rw [integral_exp_mul_I_eq_sinc]
   congr 1
   push_cast
   ring
  _ = ((2 * U * Real.sinc (U * u) : ℝ) : ℂ) := by
   push_cast
   field_simp [Complex.ofReal_ne_zero.mpr hu]
private lemma zgj0
  {y U : ℝ} (hy : 0 < y) (hU : 0 < U) :
  (∫ t in -U..U,
   zb0 y ((t : ℂ) * I)) =
   ((2 : ℝ) : ℂ) *
    (∫ u in (0 : ℝ)..(U * Real.log y), Real.sinc u) := by
 let L := Real.log y
 let F : ℝ → ℝ → ℂ := fun t u =>
  Complex.exp (((t : ℂ) * I) * (u : ℂ))
 have hcont : ContinuousOn F.uncurry
   (uIcc (-U) U ×ˢ uIcc 0 L) := by
  apply Continuous.continuousOn
  fun_prop
 have hIntegrable : IntegrableOn F.uncurry
   (uIoc (-U) U ×ˢ uIoc 0 L) := by
  exact (ContinuousOn.integrableOn_compact
   (isCompact_uIcc.prod isCompact_uIcc) hcont).mono_set
    (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
 have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap
  (F := F) hIntegrable
 calc
  (∫ t in -U..U,
    zb0 y ((t : ℂ) * I)) =
    ∫ t in -U..U, ∫ u in (0 : ℝ)..L, F t u := by
   apply intervalIntegral.integral_congr
   intro t _
   simpa [F, L] using zgh0
    (y := y) (t := t) hy
  _ = ∫ u in (0 : ℝ)..L, ∫ t in -U..U, F t u := hswap
  _ = ∫ u in (0 : ℝ)..L,
    ((2 * U * Real.sinc (U * u) : ℝ) : ℂ) := by
   apply intervalIntegral.integral_congr
   intro u _
   exact zgi0 U u
  _ = ((2 * U : ℝ) : ℂ) *
    (∫ u in (0 : ℝ)..L, (Real.sinc (U * u) : ℂ)) := by
   rw [← intervalIntegral.integral_const_mul]
   apply intervalIntegral.integral_congr
   intro u _
   push_cast
   ring
  _ = ((2 * U : ℝ) : ℂ) *
    ((U : ℂ)⁻¹ *
     ∫ u in (0 : ℝ)..(U * L), (Real.sinc u : ℂ)) := by
   rw [intervalIntegral.integral_comp_mul_left
    (fun u : ℝ => (Real.sinc u : ℂ)) hU.ne']
   simp
  _ = ((2 : ℝ) : ℂ) *
    (∫ u in (0 : ℝ)..(U * Real.log y), Real.sinc u) := by
   rw [← intervalIntegral.integral_ofReal]
   dsimp [L]
   push_cast
   field_simp [Complex.ofReal_ne_zero.mpr hU.ne']
private lemma norm_dirichletExplicitFormulaKernel_horizontal_le_m77
  {y r t U : ℝ} (hy : 0 < y) (hyUpper : y ≤ 2)
  (hr : 0 ≤ r) (hrUpper : r ≤ 2) (hU : 0 < U)
  (hUt : U ≤ |t|) :
  ‖zb0 y ((r : ℂ) + t * I)‖ ≤ 5 / U := by
 have hs : (r : ℂ) + t * I ≠ 0 := by
  intro hs
  have him := congrArg Complex.im hs
  simp at him
  subst t
  simp at hUt
  linarith
 have hden : U ≤ ‖(r : ℂ) + t * I‖ := by
  calc
   U ≤ |t| := hUt
   _ = |((r : ℂ) + t * I).im| := by simp
   _ ≤ ‖(r : ℂ) + t * I‖ := Complex.abs_im_le_norm _
 have hpow :
   ‖(y : ℂ) ^ ((r : ℂ) + t * I)‖ ≤ 4 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
   mul_zero, zero_mul, sub_zero, add_zero]
  calc
   y ^ r ≤ (2 : ℝ) ^ r := Real.rpow_le_rpow hy.le hyUpper hr
   _ ≤ (2 : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two hrUpper
   _ = 4 := by norm_num
 rw [zS0 hy hs,
  norm_div]
 have hdenPos : 0 < ‖(r : ℂ) + t * I‖ := hU.trans_le hden
 calc
  ‖(y : ℂ) ^ ((r : ℂ) + t * I) - 1‖ /
    ‖(r : ℂ) + t * I‖ ≤
    (‖(y : ℂ) ^ ((r : ℂ) + t * I)‖ + 1) /
     ‖(r : ℂ) + t * I‖ := by
   gcongr
   simpa using norm_sub_le
    ((y : ℂ) ^ ((r : ℂ) + t * I)) 1
  _ ≤ 5 / ‖(r : ℂ) + t * I‖ := by
   apply div_le_div_of_nonneg_right ?_ hdenPos.le
   linarith
  _ ≤ 5 / U := div_le_div_of_nonneg_left (by norm_num) hU hden
private lemma zgk0
  {y alpha U : ℝ} (hyLower : 1 / 2 ≤ y) (hyUpper : y ≤ 2)
  (halpha : 0 < alpha) (halphaUpper : alpha ≤ 2)
  (hU : 0 < U) :
  ‖(∫ t in -U..U,
    zb0 y ((alpha : ℂ) + t * I)) -
   ∫ t in -U..U,
    zb0 y ((t : ℂ) * I)‖ ≤
   10 * alpha / U := by
 have hy : 0 < y := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hyLower
 let bottom : ℂ := ∫ r in (0 : ℝ)..alpha,
  zb0 y ((r : ℂ) - U * I)
 let top : ℂ := ∫ r in (0 : ℝ)..alpha,
  zb0 y ((r : ℂ) + U * I)
 let right : ℂ := ∫ t in -U..U,
  zb0 y ((alpha : ℂ) + t * I)
 let left : ℂ := ∫ t in -U..U,
  zb0 y ((t : ℂ) * I)
 have hboundary :=
  Complex.integral_boundary_rect_eq_zero_of_differentiableOn
   (zb0 y)
   (Complex.mk 0 (-U)) (Complex.mk alpha U)
   (zO0 y).differentiableOn
 have hboundary' : bottom - top + I * right - I * left = 0 := by
  simpa [bottom, top, right, left, smul_eq_mul, mul_comm,
   sub_eq_add_neg] using hboundary
 have hsolve : I * (right - left) = top - bottom := by
  linear_combination hboundary'
 have hnorm : ‖right - left‖ ≤ ‖top‖ + ‖bottom‖ := by
  calc
   ‖right - left‖ = ‖I * (right - left)‖ := by simp
   _ = ‖top - bottom‖ := by rw [hsolve]
   _ ≤ ‖top‖ + ‖bottom‖ := norm_sub_le _ _
 have htop : ‖top‖ ≤ 5 * alpha / U := by
  dsimp [top]
  calc
   ‖∫ r in (0 : ℝ)..alpha,
     zb0 y ((r : ℂ) + U * I)‖ ≤
     (5 / U) * |alpha - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (by
     intro r hr
     rw [uIoc_of_le halpha.le] at hr
     exact norm_dirichletExplicitFormulaKernel_horizontal_le_m77
      hy hyUpper hr.1.le (hr.2.trans halphaUpper) hU (le_abs_self U))
   _ = 5 * alpha / U := by rw [sub_zero, abs_of_pos halpha]; ring
 have hbottom : ‖bottom‖ ≤ 5 * alpha / U := by
  dsimp [bottom]
  calc
   ‖∫ r in (0 : ℝ)..alpha,
     zb0 y ((r : ℂ) - U * I)‖ ≤
     (5 / U) * |alpha - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (by
     intro r hr
     rw [uIoc_of_le halpha.le] at hr
     have hbound :=
      norm_dirichletExplicitFormulaKernel_horizontal_le_m77
       (y := y) (r := r) (t := -U) hy hyUpper hr.1.le
        (hr.2.trans halphaUpper) hU
         (by simpa only [abs_neg] using le_abs_self U)
     have heq : (r : ℂ) - U * I = (r : ℂ) + ((-U : ℝ) : ℂ) * I := by
      push_cast
      ring
     rw [heq]
     exact hbound)
   _ = 5 * alpha / U := by rw [sub_zero, abs_of_pos halpha]; ring
 change ‖right - left‖ ≤ 10 * alpha / U
 exact hnorm.trans <| calc
  ‖top‖ + ‖bottom‖ ≤
    5 * alpha / U + 5 * alpha / U := add_le_add htop hbottom
  _ = 10 * alpha / U := by ring
private lemma zgl0
  {y alpha U : ℝ} (hy : 0 < y) (halpha : 0 < alpha) :
  ze0 y alpha U =
   (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
    (∫ t in -U..U,
     zb0 y ((alpha : ℂ) + t * I)) +
   ze0 1 alpha U := by
 let R : ℝ → ℂ := fun t =>
  zb0 y ((alpha : ℂ) + t * I)
 let P : ℝ → ℂ := fun t => (1 : ℂ) / ((alpha : ℂ) + t * I)
 have hR : Continuous R :=
  (zO0 y).continuous.comp
   (by fun_prop)
 have hP : Continuous P := by
  apply continuous_const.div₀
  ·fun_prop
  ·intro t ht
   have hre := congrArg Complex.re ht
   simp at hre
   exact halpha.ne' hre
 rw [ze0, ze0]
 have hpoint (t : ℝ) :
   (y : ℂ) ^ ((alpha : ℂ) + t * I) /
     ((alpha : ℂ) + t * I) = R t + P t := by
  have hs : (alpha : ℂ) + t * I ≠ 0 := by
   intro hs
   have hre := congrArg Complex.re hs
   simp at hre
   exact halpha.ne' hre
  dsimp [R, P]
  rw [zS0 hy hs]
  field_simp
  ring
 have hone (t : ℝ) :
   ((1 : ℝ) : ℂ) ^ ((alpha : ℂ) + t * I) /
     ((alpha : ℂ) + t * I) = P t := by simp [P]
 rw [intervalIntegral.integral_congr (fun t _ => hpoint t),
  intervalIntegral.integral_add
   (hR.intervalIntegrable _ _) (hP.intervalIntegrable _ _),
  intervalIntegral.integral_congr (fun t _ => hone t)]
 ring
lemma zgm0
  {y alpha U : ℝ}
  (hyLower : 1 / 2 ≤ y) (hyUpper : y ≤ 2)
  (halpha : 0 < alpha) (halphaUpper : alpha ≤ 2)
  (hU : 0 < U) :
  ‖ze0 y alpha U -
   (((1 / 2 +
    (∫ u in (0 : ℝ)..(U * Real.log y), Real.sinc u) /
     Real.pi : ℝ)) : ℂ)‖ ≤
   20 / (Real.pi * U) := by
 have hy : 0 < y := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hyLower
 let right : ℂ := ∫ t in -U..U,
  zb0 y ((alpha : ℂ) + t * I)
 let left : ℂ := ∫ t in -U..U,
  zb0 y ((t : ℂ) * I)
 let S : ℝ := ∫ u in (0 : ℝ)..(U * Real.log y), Real.sinc u
 let c : ℂ := (((2 * Real.pi : ℝ) : ℂ)⁻¹)
 have hdiff : ‖right - left‖ ≤ 10 * alpha / U := by
  exact zgk0
   hyLower hyUpper halpha halphaUpper hU
 have hleft : left = ((2 : ℝ) : ℂ) * (S : ℂ) := by
  exact zgj0 hy hU
 have hsplit :
   ze0 y alpha U =
    c * right + ze0 1 alpha U := by
  exact zgl0 hy halpha
 have hc : ‖c‖ = 1 / (2 * Real.pi) := by
  dsimp [c]
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
   abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  norm_num
 have hsinc : c * left = ((S / Real.pi : ℝ) : ℂ) := by
  rw [hleft]
  dsimp [c]
  push_cast
  field_simp [Real.pi_ne_zero]
 have hendpoint := zcM0 halpha hU
 rw [hsplit]
 have hrewrite :
   c * right + ze0 1 alpha U -
     (((1 / 2 + S / Real.pi : ℝ)) : ℂ) =
    c * (right - left) +
     (ze0 1 alpha U - (1 / 2 : ℂ)) := by
  rw [mul_sub, hsinc]
  push_cast
  ring
 change ‖c * right + ze0 1 alpha U -
   (((1 / 2 + S / Real.pi : ℝ)) : ℂ)‖ ≤ _
 rw [hrewrite]
 calc
  ‖c * (right - left) +
    (ze0 1 alpha U - (1 / 2 : ℂ))‖ ≤
    ‖c‖ * ‖right - left‖ +
     ‖ze0 1 alpha U - (1 / 2 : ℂ)‖ := by
   simpa [norm_mul] using norm_add_le
    (c * (right - left))
    (ze0 1 alpha U - (1 / 2 : ℂ))
  _ ≤ (1 / (2 * Real.pi)) * (10 * alpha / U) +
     alpha / (Real.pi * U) := add_le_add
   (mul_le_mul_of_nonneg_left hdiff (by positivity) |>.trans_eq (by rw [hc]))
   hendpoint
  _ ≤ 20 / (Real.pi * U) := by
   field_simp [Real.pi_ne_zero, hU.ne']
   nlinarith
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex MeasureTheory
open scoped Interval
noncomputable section
private lemma zgn0
  {A : ℝ} (hA : A ≠ 0) :
  |1 / 2 +
    (∫ u in (0 : ℝ)..A, Real.sinc u) / Real.pi -
     (if 0 < A then 1 else 0)| ≤
   min 1 (1 / |A|) := by
 let S : ℝ := ∫ u in (0 : ℝ)..A, Real.sinc u
 have hAabs : 0 < |A| := abs_pos.mpr hA
 by_cases hlarge : 1 ≤ |A|
 ·rw [min_eq_right ((div_le_one hAabs).2 hlarge)]
  have htail :=
   zgg0 hA
  by_cases hApos : 0 < A
  ·rw [if_pos hApos, Real.sign_of_pos hApos] at *
   have htailS : |S - Real.pi / 2| ≤ |A| ^ (-1 : ℤ) := by
    simpa [S] using htail
   calc
    |1 / 2 + S / Real.pi - 1| =
      |S - Real.pi / 2| / Real.pi := by
     rw [show 1 / 2 + S / Real.pi - 1 =
       (S - Real.pi / 2) / Real.pi by
      field_simp [Real.pi_ne_zero]
      ring,
      abs_div, abs_of_pos Real.pi_pos]
    _ ≤ (|A| ^ (-1 : ℤ)) / Real.pi :=
     div_le_div_of_nonneg_right htailS Real.pi_pos.le
    _ ≤ 1 / |A| := by
     rw [zpow_neg_one]
     have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
     have hinv : 0 ≤ |A|⁻¹ := inv_nonneg.mpr hAabs.le
     rw [one_div]
     exact (div_le_iff₀ Real.pi_pos).2
      (by simpa using mul_le_mul_of_nonneg_left hpi hinv)
  ·have hAneg : A < 0 := lt_of_le_of_ne (le_of_not_gt hApos) hA
   rw [if_neg hApos, Real.sign_of_neg hAneg] at *
   have htailS : |S + Real.pi / 2| ≤ |A| ^ (-1 : ℤ) := by
    simpa [S] using htail
   calc
    |1 / 2 + S / Real.pi - 0| =
      |S + Real.pi / 2| / Real.pi := by
     rw [show 1 / 2 + S / Real.pi - 0 =
       (S + Real.pi / 2) / Real.pi by
      field_simp [Real.pi_ne_zero]
      ring,
      abs_div, abs_of_pos Real.pi_pos]
    _ ≤ (|A| ^ (-1 : ℤ)) / Real.pi :=
     div_le_div_of_nonneg_right htailS Real.pi_pos.le
    _ ≤ 1 / |A| := by
     rw [zpow_neg_one]
     have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
     have hinv : 0 ≤ |A|⁻¹ := inv_nonneg.mpr hAabs.le
     rw [one_div]
     exact (div_le_iff₀ Real.pi_pos).2
      (by simpa using mul_le_mul_of_nonneg_left hpi hinv)
 ·have hsmall : |A| ≤ 1 := le_of_not_ge hlarge
  rw [min_eq_left]
  ·have hS : |S| ≤ |A| := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
     (a := (0 : ℝ)) (b := A) (C := (1 : ℝ)) (f := Real.sinc)
     (fun u _ => by
      simpa [Real.norm_eq_abs] using Real.abs_sinc_le_one u)
    simpa [S, Real.norm_eq_abs] using hbound
   have hInvPi : 1 / Real.pi ≤ 1 / 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
   have hStep :
     |(1 / 2 : ℝ) - (if 0 < A then 1 else 0)| = 1 / 2 := by
    split_ifs <;> norm_num
   calc
    |1 / 2 + S / Real.pi - (if 0 < A then 1 else 0)| =
      |((1 / 2 : ℝ) - (if 0 < A then 1 else 0)) +
       S / Real.pi| := by congr 1; ring
    _ ≤ |(1 / 2 : ℝ) - (if 0 < A then 1 else 0)| +
      |S / Real.pi| := abs_add_le _ _
    _ = 1 / 2 + |S| / Real.pi := by
     rw [hStep, abs_div, abs_of_pos Real.pi_pos]
    _ ≤ 1 / 2 + 1 / Real.pi := by
     gcongr
     exact hS.trans hsmall
    _ ≤ 1 := by linarith
  ·exact (one_le_div hAabs).2 hsmall
private lemma zgo0
  {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
  (hyUpper : y < 2 * x) (hne : x ≠ y) :
  1 / |Real.log (x / y)| ≤ 2 * x / |x - y| := by
 by_cases hxy : x < y
 ·have hratio : 0 < y / x := div_pos hy hx
  have hratioInv : (y / x)⁻¹ = x / y := by field_simp
  have hlower := Real.one_sub_inv_le_log_of_pos hratio
  rw [hratioInv] at hlower
  have hrewrite : 1 - x / y = (y - x) / y := by field_simp
  rw [hrewrite] at hlower
  have hlogInv : Real.log (y / x) = -Real.log (x / y) := by
   rw [show y / x = (x / y)⁻¹ by field_simp, Real.log_inv]
  rw [hlogInv] at hlower
  have hlogNeg : Real.log (x / y) < 0 :=
   Real.log_neg (div_pos hx hy) ((div_lt_one hy).2 hxy)
  have hdiff : 0 < y - x := sub_pos.mpr hxy
  rw [abs_of_neg hlogNeg, abs_of_neg (sub_neg.mpr hxy)]
  have hrecip :
    1 / (-Real.log (x / y)) ≤ y / (y - x) := by
   have hbase : 0 < (y - x) / y := div_pos hdiff hy
   calc
    1 / (-Real.log (x / y)) ≤ 1 / ((y - x) / y) :=
     one_div_le_one_div_of_le hbase hlower
    _ = y / (y - x) := by field_simp
  calc
   1 / -Real.log (x / y) ≤ y / (y - x) := hrecip
   _ ≤ 2 * x / (y - x) := by
    exact div_le_div_of_nonneg_right hyUpper.le hdiff.le
   _ = 2 * x / -(x - y) := by congr 1; ring
 ·have hyx : y < x := lt_of_le_of_ne (le_of_not_gt hxy) hne.symm
  have hratio : 0 < x / y := div_pos hx hy
  have hlower := Real.one_sub_inv_le_log_of_pos hratio
  have hrewrite : 1 - (x / y)⁻¹ = (x - y) / x := by field_simp
  rw [hrewrite] at hlower
  have hlogPos : 0 < Real.log (x / y) :=
   Real.log_pos ((one_lt_div hy).2 hyx)
  have hdiff : 0 < x - y := sub_pos.mpr hyx
  rw [abs_of_pos hlogPos, abs_of_pos hdiff]
  calc
   1 / Real.log (x / y) ≤ 1 / ((x - y) / x) :=
    one_div_le_one_div_of_le (div_pos hdiff hx) hlower
   _ = x / (x - y) := by field_simp
   _ ≤ 2 * x / (x - y) := by
    exact div_le_div_of_nonneg_right (by linarith) hdiff.le
private lemma zgp0
  {x y U : ℝ} (hx : 0 < x) (hy : 0 < y)
  (hyUpper : y < 2 * x) (hne : x ≠ y) (hU : 0 < U) :
  min 1 (1 / (U * |Real.log (x / y)|)) ≤
   min 1 (2 * x / (U * |x - y|)) := by
 apply min_le_min_left
 have hbase := zgo0 hx hy hyUpper hne
 have hlog : Real.log (x / y) ≠ 0 :=
  Real.log_ne_zero_of_pos_of_ne_one (div_pos hx hy) (by
   intro hratio
   apply hne
   exact (div_eq_one_iff_eq hy.ne').mp hratio)
 have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hne
 calc
  1 / (U * |Real.log (x / y)|) =
    (1 / |Real.log (x / y)|) / U := by
   field_simp [hU.ne', hlog]
  _ ≤ (2 * x / |x - y|) / U :=
   div_le_div_of_nonneg_right hbase hU.le
  _ = 2 * x / (U * |x - y|) := by
   field_simp [hU.ne', hdiff]
lemma zgq0
  {x n : ℕ} {alpha U : ℝ}
  (hx : 0 < x) (hn : 0 < n)
  (hLower : (x : ℝ) / 2 < (n : ℝ))
  (hUpper : (n : ℝ) < 2 * x) (hne : n ≠ x)
  (halpha : 0 < alpha) (halphaUpper : alpha ≤ 2)
  (hU : 0 < U) :
  ‖ze0 ((x : ℝ) / n) alpha U -
   (zj0 x n : ℂ)‖ ≤
   min 1 (2 * (x : ℝ) /
    (U * |(x : ℝ) - n|)) + 20 / (Real.pi * U) := by
 have hxR : (0 : ℝ) < x := by exact_mod_cast hx
 have hnR : (0 : ℝ) < n := by exact_mod_cast hn
 let y : ℝ := (x : ℝ) / n
 have hy : 0 < y := div_pos hxR hnR
 have hyLower : (1 / 2 : ℝ) ≤ y := by
  dsimp [y]
  rw [le_div_iff₀ hnR]
  nlinarith
 have hyUpper : y ≤ 2 := by
  dsimp [y]
  rw [div_le_iff₀ hnR]
  nlinarith
 have hxy : (x : ℝ) ≠ (n : ℝ) := by exact_mod_cast hne.symm
 have hyOne : y ≠ 1 := by
  intro hyOne
  apply hxy
  exact (div_eq_one_iff_eq hnR.ne').mp hyOne
 have hlog : Real.log y ≠ 0 :=
  Real.log_ne_zero_of_pos_of_ne_one hy hyOne
 have hA : U * Real.log y ≠ 0 := mul_ne_zero hU.ne' hlog
 let S : ℝ := ∫ u in (0 : ℝ)..(U * Real.log y), Real.sinc u
 let approx : ℂ := ((1 / 2 + S / Real.pi : ℝ) : ℂ)
 have hcentral :
   ‖ze0 y alpha U - approx‖ ≤
    20 / (Real.pi * U) := by
  exact zgm0
   hyLower hyUpper halpha halphaUpper hU
 have hstepRaw := zgn0 hA
 change |1 / 2 + S / Real.pi -
   (if 0 < U * Real.log y then 1 else 0)| ≤
  min 1 (1 / |U * Real.log y|) at hstepRaw
 have hweight :
   (if 0 < U * Real.log y then (1 : ℝ) else 0) =
    zj0 x n := by
  rcases lt_or_gt_of_ne hne with hnx | hxn
  ·have hyOneLt : 1 < y := by
    dsimp [y]
    rw [lt_div_iff₀ hnR]
    have hnxR : (n : ℝ) < x := by exact_mod_cast hnx
    simpa using hnxR
   have hApos : 0 < U * Real.log y :=
    mul_pos hU (Real.log_pos hyOneLt)
   rw [if_pos hApos,
    zcK0 hn hnx]
  ·have hyLtOne : y < 1 := by
    dsimp [y]
    exact (div_lt_one hnR).2 (by exact_mod_cast hxn)
   have hAneg : U * Real.log y < 0 :=
    mul_neg_of_pos_of_neg hU (Real.log_neg hy hyLtOne)
   rw [if_neg hAneg.not_gt,
    zcL0 hxn]
 have hstep :
   ‖approx - (zj0 x n : ℂ)‖ ≤
    min 1 (1 / (U * |Real.log y|)) := by
  rw [hweight, abs_mul, abs_of_pos hU] at hstepRaw
  dsimp [approx]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hstepRaw
 have hdistance :
   min 1 (1 / (U * |Real.log y|)) ≤
    min 1 (2 * (x : ℝ) / (U * |(x : ℝ) - n|)) := by
  dsimp [y]
  exact zgp0 hxR hnR hUpper hxy hU
 change ‖ze0 y alpha U -
  (zj0 x n : ℂ)‖ ≤ _
 calc
  ‖ze0 y alpha U -
    (zj0 x n : ℂ)‖ =
    ‖(ze0 y alpha U - approx) +
     (approx - (zj0 x n : ℂ))‖ := by
   congr 1
   ring
  _ ≤ ‖ze0 y alpha U - approx‖ +
    ‖approx - (zj0 x n : ℂ)‖ :=
   norm_add_le _ _
  _ ≤ 20 / (Real.pi * U) +
    min 1 (1 / (U * |Real.log y|)) := add_le_add hcentral hstep
  _ ≤ 20 / (Real.pi * U) +
    min 1 (2 * (x : ℝ) / (U * |(x : ℝ) - n|)) :=
   add_le_add_right hdistance _
  _ = min 1 (2 * (x : ℝ) / (U * |(x : ℝ) - n|)) +
    20 / (Real.pi * U) := add_comm _ _
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Filter MeasureTheory Set
open scoped Interval
noncomputable section
private noncomputable def zv0
  (y : ℝ) (s : ℂ) : ℂ :=
 (y : ℂ) ^ s / s
private lemma zgr0
  {y alpha R U : ℝ} (hy : 0 < y) (halpha : 0 < alpha)
  (halphaR : alpha ≤ R) :
  DifferentiableOn ℂ (zv0 y)
   ([[alpha, R]] ×ℂ [[-U, U]]) := by
 apply DifferentiableOn.fun_div
 ·exact (differentiable_id.const_cpow
   (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).differentiableOn
 ·exact differentiableOn_id
 ·intro s hs
  rw [Complex.mem_reProdIm, uIcc_of_le halphaR] at hs
  intro hsZero
  have hre := congrArg Complex.re hsZero
  simp at hre
  linarith [hs.1.1]
private lemma zcQ0
  {y alpha R U t : ℝ} (hy : 0 < y) (hyOne : y < 1)
  (halphaR : alpha ≤ R) (hU : 0 < U) (hUt : U ≤ |t|) :
  ‖∫ r in alpha..R,
   zv0 y ((r : ℂ) + t * I)‖ ≤
   y ^ alpha / (U * (-Real.log y)) := by
 have hlog : Real.log y < 0 := Real.log_neg hy hyOne
 let g : ℝ → ℝ := fun r => y ^ r / U
 have hg : Continuous g :=
  (Real.continuous_const_rpow hy.ne').div_const U
 have hpoint (r : ℝ) :
   ‖zv0 y ((r : ℂ) + t * I)‖ ≤ g r := by
  rw [zv0, norm_div,
   Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
   mul_zero, zero_mul, sub_zero, add_zero]
  have hden : U ≤ ‖(r : ℂ) + t * I‖ := by
   calc
    U ≤ |t| := hUt
    _ = |((r : ℂ) + t * I).im| := by simp
    _ ≤ ‖(r : ℂ) + t * I‖ := Complex.abs_im_le_norm _
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le r) hU hden
 have hderiv (r : ℝ) :
   HasDerivAt (fun u : ℝ => y ^ u / (U * Real.log y)) (g r) r := by
  have hraw := (Real.hasStrictDerivAt_const_rpow hy r).hasDerivAt
   |>.div_const (U * Real.log y)
  have hcoeff :
    y ^ r * Real.log y / (U * Real.log y) = y ^ r / U := by
   field_simp [hU.ne', hlog.ne]
  simpa [g, hcoeff] using hraw
 have hgInt : IntervalIntegrable g volume alpha R :=
  hg.intervalIntegrable _ _
 calc
  ‖∫ r in alpha..R,
    zv0 y ((r : ℂ) + t * I)‖ ≤
    ∫ r in alpha..R, g r :=
   intervalIntegral.norm_integral_le_of_norm_le halphaR
    (Eventually.of_forall fun r _ => hpoint r) hgInt
  _ = y ^ R / (U * Real.log y) -
    y ^ alpha / (U * Real.log y) :=
   intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hderiv r) hgInt
  _ = (y ^ alpha - y ^ R) / (U * (-Real.log y)) := by ring
  _ ≤ y ^ alpha / (U * (-Real.log y)) := by
   have hden : 0 < U * (-Real.log y) := mul_pos hU (neg_pos.mpr hlog)
   exact div_le_div_of_nonneg_right
    (by linarith [Real.rpow_nonneg hy.le R]) hden.le
private lemma zgs0
  {y alpha R U : ℝ} (hy : 0 < y) (halpha : 0 < alpha)
  (halphaR : alpha ≤ R) :
  ‖∫ t in -U..U,
   zv0 y ((R : ℂ) + t * I)‖ ≤
   (y ^ R / alpha) * (2 * |U|) := by
 change ‖∫ t in -U..U,
   (y : ℂ) ^ ((R : ℂ) + t * I) / ((R : ℂ) + t * I)‖ ≤
  (y ^ R / alpha) * (2 * |U|)
 calc
  ‖∫ t in -U..U,
    (y : ℂ) ^ ((R : ℂ) + t * I) / ((R : ℂ) + t * I)‖ ≤
    (y ^ R / alpha) * |U - (-U)| :=
   intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -U) (b := U) (C := y ^ R / alpha) (by
    intro t _
    change ‖(y : ℂ) ^ ((R : ℂ) + t * I) /
     ((R : ℂ) + t * I)‖ ≤ y ^ R / alpha
    rw [norm_div,
     Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
     mul_zero, zero_mul, sub_zero, add_zero]
    have hden : alpha ≤ ‖(R : ℂ) + t * I‖ := by
     calc
      alpha ≤ R := halphaR
      _ = |((R : ℂ) + t * I).re| := by
       simp [abs_of_nonneg (halpha.le.trans halphaR)]
      _ ≤ ‖(R : ℂ) + t * I‖ := Complex.abs_re_le_norm _
    exact div_le_div_of_nonneg_left
     (Real.rpow_nonneg hy.le R) halpha hden)
  _ = (y ^ R / alpha) * (2 * |U|) := by
   rw [show |U - (-U)| = 2 * |U| by
    rw [show U - (-U) = 2 * U by ring, abs_mul]
    norm_num]
private lemma zgt0
  {y alpha U : ℝ} (hy : 0 < y) (hyOne : y < 1)
  (halpha : 0 < alpha) (hU : 0 < U) :
  ‖∫ t in -U..U,
   zv0 y ((alpha : ℂ) + t * I)‖ ≤
   2 * (y ^ alpha / (U * (-Real.log y))) := by
 let H : ℝ := y ^ alpha / (U * (-Real.log y))
 have hfinite (R : ℝ) (halphaR : alpha ≤ R) :
   ‖∫ t in -U..U,
    zv0 y ((alpha : ℂ) + t * I)‖ ≤
    2 * H + (y ^ R / alpha) * (2 * U) := by
  let bottom : ℂ := ∫ r in alpha..R,
   zv0 y ((r : ℂ) - U * I)
  let top : ℂ := ∫ r in alpha..R,
   zv0 y ((r : ℂ) + U * I)
  let right : ℂ := ∫ t in -U..U,
   zv0 y ((R : ℂ) + t * I)
  let left : ℂ := ∫ t in -U..U,
   zv0 y ((alpha : ℂ) + t * I)
  have hboundary :=
   Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (zv0 y)
    (Complex.mk alpha (-U)) (Complex.mk R U)
    (zgr0
     hy halpha halphaR)
  have hboundary' : bottom - top + I * right - I * left = 0 := by
   simpa [bottom, top, right, left, smul_eq_mul, mul_comm,
    sub_eq_add_neg] using hboundary
  have hsolve : I * left = bottom - top + I * right := by
   linear_combination -hboundary'
  have hnorm : ‖left‖ ≤ ‖bottom‖ + ‖top‖ + ‖right‖ := by
   calc
    ‖left‖ = ‖I * left‖ := by simp
    _ = ‖bottom - top + I * right‖ := by rw [hsolve]
    _ ≤ ‖bottom - top‖ + ‖I * right‖ := norm_add_le _ _
    _ ≤ (‖bottom‖ + ‖top‖) + ‖right‖ := by
     gcongr
     ·exact norm_sub_le _ _
     ·simp
  have hbottom : ‖bottom‖ ≤ H := by
   dsimp [bottom, H]
   have hbound := zcQ0
    (y := y) (alpha := alpha) (R := R) (U := U) (t := -U)
    hy hyOne halphaR hU (by simp [abs_of_pos hU])
   convert hbound using 1
   ·apply congrArg norm
    apply intervalIntegral.integral_congr
    intro r _
    apply congrArg (zv0 y)
    push_cast
    ring
  have htop : ‖top‖ ≤ H := by
   exact zcQ0
    hy hyOne halphaR hU (le_abs_self U)
  have hright : ‖right‖ ≤ (y ^ R / alpha) * (2 * U) := by
   simpa [abs_of_pos hU] using
    zgs0
     (U := U) hy halpha halphaR
  change ‖left‖ ≤ 2 * H + (y ^ R / alpha) * (2 * U)
  exact hnorm.trans <| calc
   ‖bottom‖ + ‖top‖ + ‖right‖ ≤
     H + H + (y ^ R / alpha) * (2 * U) :=
    add_le_add (add_le_add hbottom htop) hright
   _ = 2 * H + (y ^ R / alpha) * (2 * U) := by ring
 have hyLimit : Tendsto (fun R : ℝ => y ^ R) atTop (nhds 0) :=
  tendsto_rpow_atTop_of_base_lt_one y (by linarith) hyOne
 have hlimit : Tendsto
   (fun R : ℝ => 2 * H + (y ^ R / alpha) * (2 * U))
   atTop (nhds (2 * H)) := by
  simpa using tendsto_const_nhds.add
   ((hyLimit.div_const alpha).mul_const (2 * U))
 exact ge_of_tendsto hlimit <|
  (eventually_ge_atTop alpha).mono fun R hR => hfinite R hR
private lemma zgu0 :
  (1 : ℝ) < Real.pi * Real.log 2 := by
 have hmul :
   (3 : ℝ) * 0.6931471803 < Real.pi * Real.log 2 :=
  mul_lt_mul Real.pi_gt_three Real.log_two_gt_d9.le
   (by norm_num) Real.pi_pos.le
 exact (by norm_num : (1 : ℝ) < 3 * 0.6931471803).trans hmul
lemma zgv0
  {y alpha U : ℝ} (hy : 0 < y) (hyUpper : y ≤ 1 / 2)
  (halpha : 0 < alpha) (hU : 0 < U) :
  ‖ze0 y alpha U‖ ≤ y ^ alpha / U := by
 have hyOne : y < 1 := hyUpper.trans_lt (by norm_num)
 have hlog : Real.log y < 0 := Real.log_neg hy hyOne
 have hraw := zgt0
  hy hyOne halpha hU
 rw [ze0, norm_mul]
 change ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹)‖ *
   ‖∫ t in -U..U,
    zv0 y ((alpha : ℂ) + t * I)‖ ≤
  y ^ alpha / U
 rw [norm_inv, Complex.norm_real,
  Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
 have hsharp :
   (1 / (2 * Real.pi)) *
    ‖∫ t in -U..U,
     zv0 y ((alpha : ℂ) + t * I)‖ ≤
    y ^ alpha / (Real.pi * U * (-Real.log y)) := by
  calc
   (1 / (2 * Real.pi)) *
     ‖∫ t in -U..U,
      zv0 y ((alpha : ℂ) + t * I)‖ ≤
     (1 / (2 * Real.pi)) *
      (2 * (y ^ alpha / (U * (-Real.log y)))) :=
    mul_le_mul_of_nonneg_left hraw (by positivity)
   _ = y ^ alpha / (Real.pi * U * (-Real.log y)) := by
    field_simp [Real.pi_ne_zero, hU.ne', hlog.ne]
 have hfactor : (2 * Real.pi)⁻¹ = 1 / (2 * Real.pi) := by
  simp [div_eq_mul_inv]
 rw [hfactor]
 apply hsharp.trans
 have hlogHalf : Real.log y ≤ -Real.log 2 := by
  calc
   Real.log y ≤ Real.log (1 / 2 : ℝ) :=
    Real.log_le_log hy hyUpper
   _ = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
     Real.log_inv]
 have hden : U ≤ Real.pi * U * (-Real.log y) := by
  calc
   U = U * 1 := by ring
   _ ≤ U * (Real.pi * Real.log 2) :=
    mul_le_mul_of_nonneg_left zgu0.le hU.le
   _ ≤ U * (Real.pi * (-Real.log y)) := by
    gcongr
    linarith
   _ = Real.pi * U * (-Real.log y) := by ring
 exact div_le_div_of_nonneg_left
  (Real.rpow_nonneg hy.le alpha) hU hden
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Filter MeasureTheory Set
open scoped Interval
noncomputable section
private noncomputable def zm0
  (y : ℝ) (s : ℂ) : ℂ :=
 (y : ℂ) ^ s / s
private lemma zgw0
  {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : s ≠ 0) :
  zm0 y s =
   zb0 y s + 1 / s := by
 rw [zm0,
  zS0 hy hs]
 field_simp
 ring
private lemma zbv0
  {y a b : ℝ} (hy : 0 < y) (g : ℝ → ℂ)
  (hg : Continuous g) (hgZero : ∀ t, g t ≠ 0) :
  (∫ t in a..b, zm0 y (g t)) =
   (∫ t in a..b, zb0 y (g t)) +
    ∫ t in a..b, 1 / g t := by
 have hkernel : Continuous fun t : ℝ =>
   zb0 y (g t) :=
  (zO0 y).continuous.comp hg
 have hinv : Continuous fun t : ℝ => (1 : ℂ) / g t := by
  apply continuous_const.div₀ hg
  intro t ht
  exact (hgZero t ht).elim
 rw [intervalIntegral.integral_congr (fun t _ =>
   zgw0 hy (hgZero t)),
  intervalIntegral.integral_add
   (hkernel.intervalIntegrable _ _) (hinv.intervalIntegrable _ _)]
private lemma zcR0
  {y alpha R U t : ℝ} (hy : 0 < y) (hyOne : 1 < y)
  (horder : -R ≤ alpha) (hU : 0 < U) (hUt : U ≤ |t|) :
  ‖∫ r in -R..alpha,
   zm0 y ((r : ℂ) + t * I)‖ ≤
   y ^ alpha / (U * Real.log y) := by
 have hlog : 0 < Real.log y := Real.log_pos hyOne
 let g : ℝ → ℝ := fun r => y ^ r / U
 have hg : Continuous g :=
  (Real.continuous_const_rpow hy.ne').div_const U
 have hpoint (r : ℝ) :
   ‖zm0 y ((r : ℂ) + t * I)‖ ≤ g r := by
  rw [zm0, norm_div,
   Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
   mul_zero, zero_mul, sub_zero, add_zero]
  have hden : U ≤ ‖(r : ℂ) + t * I‖ := by
   calc
    U ≤ |t| := hUt
    _ = |((r : ℂ) + t * I).im| := by simp
    _ ≤ ‖(r : ℂ) + t * I‖ := Complex.abs_im_le_norm _
  exact div_le_div_of_nonneg_left
   (Real.rpow_nonneg hy.le r) hU hden
 have hderiv (r : ℝ) :
   HasDerivAt (fun u : ℝ => y ^ u / (U * Real.log y)) (g r) r := by
  have hraw := (Real.hasStrictDerivAt_const_rpow hy r).hasDerivAt
   |>.div_const (U * Real.log y)
  have hcoeff :
    y ^ r * Real.log y / (U * Real.log y) = y ^ r / U := by
   field_simp [hU.ne', hlog.ne']
  simpa [g, hcoeff] using hraw
 have hgInt : IntervalIntegrable g volume (-R) alpha :=
  hg.intervalIntegrable _ _
 calc
  ‖∫ r in -R..alpha,
    zm0 y ((r : ℂ) + t * I)‖ ≤
    ∫ r in -R..alpha, g r :=
   intervalIntegral.norm_integral_le_of_norm_le horder
    (Eventually.of_forall fun r _ => hpoint r) hgInt
  _ = y ^ alpha / (U * Real.log y) -
    y ^ (-R) / (U * Real.log y) :=
   intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hderiv r) hgInt
  _ ≤ y ^ alpha / (U * Real.log y) := by
   have hden : 0 < U * Real.log y := mul_pos hU hlog
   exact sub_le_self _ (div_nonneg
    (Real.rpow_nonneg hy.le (-R)) hden.le)
private lemma zgx0
  {y alpha R U : ℝ} (hy : 0 < y) (halpha : 0 < alpha)
  (halphaR : alpha ≤ R) :
  ‖∫ t in -U..U,
   zm0 y (((-R : ℝ) : ℂ) + t * I)‖ ≤
   (y ^ (-R) / alpha) * (2 * |U|) := by
 change ‖∫ t in -U..U,
   (y : ℂ) ^ (((-R : ℝ) : ℂ) + t * I) /
    (((-R : ℝ) : ℂ) + t * I)‖ ≤
  (y ^ (-R) / alpha) * (2 * |U|)
 calc
  ‖∫ t in -U..U,
    (y : ℂ) ^ (((-R : ℝ) : ℂ) + t * I) /
     (((-R : ℝ) : ℂ) + t * I)‖ ≤
    (y ^ (-R) / alpha) * |U - (-U)| :=
   intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -U) (b := U) (C := y ^ (-R) / alpha) (by
    intro t _
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
     mul_zero, zero_mul, sub_zero, add_zero]
    have hden : alpha ≤ ‖(((-R : ℝ) : ℂ) + t * I)‖ := by
     calc
      alpha ≤ R := halphaR
      _ = |(((-R : ℝ) : ℂ) + t * I).re| := by
       simp [abs_of_nonneg (halpha.le.trans halphaR)]
      _ ≤ ‖(((-R : ℝ) : ℂ) + t * I)‖ := Complex.abs_re_le_norm _
    exact div_le_div_of_nonneg_left
     (Real.rpow_nonneg hy.le (-R)) halpha hden)
  _ = (y ^ (-R) / alpha) * (2 * |U|) := by
   rw [show |U - (-U)| = 2 * |U| by
    rw [show U - (-U) = 2 * U by ring, abs_mul]
    norm_num]
private lemma zgy0
  {y alpha U : ℝ} (hy : 0 < y) (hyOne : 1 < y)
  (halpha : 0 < alpha) (hU : 0 < U) :
  ‖(∫ t in -U..U,
    zm0 y ((alpha : ℂ) + t * I)) -
   ((2 * Real.pi : ℝ) : ℂ)‖ ≤
   2 * (y ^ alpha / (U * Real.log y)) := by
 let H : ℝ := y ^ alpha / (U * Real.log y)
 have hfinite (R : ℝ) (halphaR : alpha ≤ R) :
   ‖(∫ t in -U..U,
     zm0 y ((alpha : ℂ) + t * I)) -
    ((2 * Real.pi : ℝ) : ℂ)‖ ≤
    2 * H + (y ^ (-R) / alpha) * (2 * U) := by
  let bottom : ℂ := ∫ r in -R..alpha,
   zm0 y ((r : ℂ) - U * I)
  let top : ℂ := ∫ r in -R..alpha,
   zm0 y ((r : ℂ) + U * I)
  let right : ℂ := ∫ t in -U..U,
   zm0 y ((alpha : ℂ) + t * I)
  let left : ℂ := ∫ t in -U..U,
   zm0 y (((-R : ℝ) : ℂ) + t * I)
  have hRpos : 0 < R := halpha.trans_le halphaR
  have hbottomSplit : bottom =
    (∫ r in -R..alpha,
     zb0 y ((r : ℂ) - U * I)) +
    ∫ r in -R..alpha, 1 / ((r : ℂ) - U * I) := by
   dsimp [bottom]
   exact zbv0 hy
    (fun r : ℝ => (r : ℂ) - U * I) (by fun_prop) (fun r hr => by
     have him := congrArg Complex.im hr
     simp at him
     exact hU.ne' him)
  have htopSplit : top =
    (∫ r in -R..alpha,
     zb0 y ((r : ℂ) + U * I)) +
    ∫ r in -R..alpha, 1 / ((r : ℂ) + U * I) := by
   dsimp [top]
   exact zbv0 hy
    (fun r : ℝ => (r : ℂ) + U * I) (by fun_prop) (fun r hr => by
     have him := congrArg Complex.im hr
     simp at him
     exact hU.ne' him)
  have hrightSplit : right =
    (∫ t in -U..U,
     zb0 y ((alpha : ℂ) + t * I)) +
    ∫ t in -U..U, 1 / ((alpha : ℂ) + t * I) := by
   dsimp [right]
   exact zbv0 hy
    (fun t : ℝ => (alpha : ℂ) + t * I) (by fun_prop) (fun t ht => by
     have hre := congrArg Complex.re ht
     simp at hre
     exact halpha.ne' hre)
  have hleftSplit : left =
    (∫ t in -U..U,
     zb0 y (((-R : ℝ) : ℂ) + t * I)) +
    ∫ t in -U..U, 1 / (((-R : ℝ) : ℂ) + t * I) := by
   dsimp [left]
   exact zbv0 hy
    (fun t : ℝ => (((-R : ℝ) : ℂ) + t * I)) (by fun_prop)
     (fun t ht => by
      have hre := congrArg Complex.re ht
      simp at hre
      exact hRpos.ne' hre)
  have hregularized :=
   Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (zb0 y)
    (Complex.mk (-R) (-U)) (Complex.mk alpha U)
    (zO0 y).differentiableOn
  have hregularized' :
    (∫ r in -R..alpha,
     zb0 y ((r : ℂ) - U * I)) -
    (∫ r in -R..alpha,
     zb0 y ((r : ℂ) + U * I)) +
    I * (∫ t in -U..U,
     zb0 y ((alpha : ℂ) + t * I)) -
    I * (∫ t in -U..U,
     zb0 y (((-R : ℝ) : ℂ) + t * I)) = 0 := by
   simpa [smul_eq_mul, sub_eq_add_neg] using hregularized
  have hpoleWedge :=
   zcA0
    (Complex.mk (-R) (-U)) (Complex.mk alpha U) 0 1
    (by simp; linarith) (by simpa using halpha)
    (by simpa using hU) (by simpa using hU)
  rw [Complex.wedgeIntegral_add_wedgeIntegral_eq] at hpoleWedge
  have hpole :
    (∫ r in -R..alpha, 1 / ((r : ℂ) - U * I)) -
    (∫ r in -R..alpha, 1 / ((r : ℂ) + U * I)) +
    I * (∫ t in -U..U, 1 / ((alpha : ℂ) + t * I)) -
    I * (∫ t in -U..U, 1 / (((-R : ℝ) : ℂ) + t * I)) =
     2 * Real.pi * I := by
   simpa [smul_eq_mul, sub_eq_add_neg] using hpoleWedge
  have hboundary :
    bottom - top + I * right - I * left = 2 * Real.pi * I := by
   rw [hbottomSplit, htopSplit, hrightSplit, hleftSplit]
   linear_combination hregularized' + hpole
  have hsolve :
    I * (right - ((2 * Real.pi : ℝ) : ℂ)) =
     top - bottom + I * left := by
   calc
    I * (right - ((2 * Real.pi : ℝ) : ℂ)) =
      I * right - 2 * Real.pi * I := by
     push_cast
     ring
    _ = top - bottom + I * left := by
     linear_combination hboundary
  have hnorm :
    ‖right - ((2 * Real.pi : ℝ) : ℂ)‖ ≤
     ‖top‖ + ‖bottom‖ + ‖left‖ := by
   calc
    ‖right - ((2 * Real.pi : ℝ) : ℂ)‖ =
      ‖I * (right - ((2 * Real.pi : ℝ) : ℂ))‖ := by simp
    _ = ‖top - bottom + I * left‖ := by rw [hsolve]
    _ ≤ ‖top - bottom‖ + ‖I * left‖ := norm_add_le _ _
    _ ≤ (‖top‖ + ‖bottom‖) + ‖left‖ := by
     gcongr
     ·exact norm_sub_le _ _
     ·simp
  have horder : -R ≤ alpha := by linarith
  have hbottom : ‖bottom‖ ≤ H := by
   dsimp [bottom, H]
   have hbound := zcR0
    (y := y) (alpha := alpha) (R := R) (U := U) (t := -U)
    hy hyOne horder hU (by simp [abs_of_pos hU])
   convert hbound using 1
   apply congrArg norm
   apply intervalIntegral.integral_congr
   intro r _
   apply congrArg (zm0 y)
   push_cast
   ring
  have htop : ‖top‖ ≤ H := by
   exact zcR0
    hy hyOne horder hU (le_abs_self U)
  have hleft : ‖left‖ ≤ (y ^ (-R) / alpha) * (2 * U) := by
   simpa [left, abs_of_pos hU] using
    zgx0
     (U := U) hy halpha halphaR
  change ‖right - ((2 * Real.pi : ℝ) : ℂ)‖ ≤
   2 * H + (y ^ (-R) / alpha) * (2 * U)
  exact hnorm.trans <| calc
   ‖top‖ + ‖bottom‖ + ‖left‖ ≤
     H + H + (y ^ (-R) / alpha) * (2 * U) :=
    add_le_add (add_le_add htop hbottom) hleft
   _ = 2 * H + (y ^ (-R) / alpha) * (2 * U) := by ring
 have hyLimit : Tendsto (fun R : ℝ => y ^ (-R)) atTop (nhds 0) := by
  simpa [Function.comp_def] using
   (tendsto_rpow_atBot_of_base_gt_one y hyOne).comp
    tendsto_neg_atTop_atBot
 have hlimit : Tendsto
   (fun R : ℝ => 2 * H + (y ^ (-R) / alpha) * (2 * U))
   atTop (nhds (2 * H)) := by
  simpa using tendsto_const_nhds.add
   ((hyLimit.div_const alpha).mul_const (2 * U))
 exact ge_of_tendsto hlimit <|
  (eventually_ge_atTop alpha).mono fun R hR => hfinite R hR
lemma zgz0
  {y alpha U : ℝ} (hyLower : 2 ≤ y)
  (halpha : 0 < alpha) (hU : 0 < U) :
  ‖ze0 y alpha U - 1‖ ≤ y ^ alpha / U := by
 have hy : 0 < y := (by norm_num : (0 : ℝ) < 2).trans_le hyLower
 have hyOne : 1 < y := (by norm_num : (1 : ℝ) < 2).trans_le hyLower
 have hlog : 0 < Real.log y := Real.log_pos hyOne
 have hraw := zgy0
  hy hyOne halpha hU
 rw [ze0]
 change ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹) *
   (∫ t in -U..U,
    zm0 y ((alpha : ℂ) + t * I)) - 1‖ ≤
  y ^ alpha / U
 have hscale :
   (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
    ((2 * Real.pi : ℝ) : ℂ) = 1 := by
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
   (mul_ne_zero (by norm_num) Real.pi_ne_zero))
 have hnormalize :
   (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
     (∫ t in -U..U,
      zm0 y ((alpha : ℂ) + t * I)) - 1 =
    (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
     ((∫ t in -U..U,
      zm0 y ((alpha : ℂ) + t * I)) -
       ((2 * Real.pi : ℝ) : ℂ)) := by
  rw [mul_sub, hscale]
 rw [hnormalize, norm_mul, norm_inv, Complex.norm_real,
  Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
 have hsharp :
   (1 / (2 * Real.pi)) *
     ‖(∫ t in -U..U,
       zm0 y ((alpha : ℂ) + t * I)) -
      ((2 * Real.pi : ℝ) : ℂ)‖ ≤
    y ^ alpha / (Real.pi * U * Real.log y) := by
  calc
   (1 / (2 * Real.pi)) *
     ‖(∫ t in -U..U,
       zm0 y ((alpha : ℂ) + t * I)) -
      ((2 * Real.pi : ℝ) : ℂ)‖ ≤
     (1 / (2 * Real.pi)) *
      (2 * (y ^ alpha / (U * Real.log y))) :=
    mul_le_mul_of_nonneg_left hraw (by positivity)
   _ = y ^ alpha / (Real.pi * U * Real.log y) := by
    field_simp [Real.pi_ne_zero, hU.ne', hlog.ne']
 have hfactor : (2 * Real.pi)⁻¹ = 1 / (2 * Real.pi) := by
  simp [div_eq_mul_inv]
 rw [hfactor]
 apply hsharp.trans
 have hlogTwo : Real.log 2 ≤ Real.log y :=
  Real.log_le_log (by norm_num) hyLower
 have hpiLogTwo : (1 : ℝ) ≤ Real.pi * Real.log 2 := by
  have hmul :
    (3 : ℝ) * 0.6931471803 < Real.pi * Real.log 2 :=
   mul_lt_mul Real.pi_gt_three Real.log_two_gt_d9.le
    (by norm_num) Real.pi_pos.le
  exact ((by norm_num : (1 : ℝ) < 3 * 0.6931471803).trans hmul).le
 have hden : U ≤ Real.pi * U * Real.log y := by
  calc
   U = U * 1 := by ring
   _ ≤ U * (Real.pi * Real.log 2) :=
    mul_le_mul_of_nonneg_left hpiLogTwo hU.le
   _ ≤ U * (Real.pi * Real.log y) := by gcongr
   _ = Real.pi * U * Real.log y := by ring
 exact div_le_div_of_nonneg_left
  (Real.rpow_nonneg hy.le alpha) hU hden
lemma zcS0
  {x n : ℕ} {alpha U : ℝ}
  (hx : 0 < x) (hn : 0 < n)
  (hOuter : (n : ℝ) ≤ (x : ℝ) / 2 ∨
   2 * x ≤ (n : ℝ))
  (halpha : 0 < alpha) (hU : 0 < U) :
  ‖ze0 ((x : ℝ) / n) alpha U -
   (zj0 x n : ℂ)‖ ≤
   (((x : ℝ) / n) ^ alpha) / U := by
 have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
 have hxReal : (0 : ℝ) < x := by exact_mod_cast hx
 rcases hOuter with hLower | hUpper
 ·have hnx : n < x := by
   exact_mod_cast (show (n : ℝ) < x by linarith)
  have hyLower : (2 : ℝ) ≤ (x : ℝ) / n := by
   rw [le_div_iff₀ hnReal]
   linarith
  rw [zcK0 hn hnx]
  simpa using zgz0
   hyLower halpha hU
 ·have hxn : x < n := by
   exact_mod_cast (show (x : ℝ) < n by linarith)
  have hy : (0 : ℝ) < (x : ℝ) / n := div_pos hxReal hnReal
  have hyUpper : (x : ℝ) / n ≤ 1 / 2 := by
   rw [div_le_iff₀ hnReal]
   linarith
  rw [zcL0 hxn]
  simpa using zgv0
   hy hyUpper halpha hU
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex
noncomputable section
noncomputable def zk0
  (x : ℕ) (U : ℝ) (n : ℕ) : ℝ :=
 if 0 < n ∧ (x : ℝ) / 2 < (n : ℝ) ∧
   (n : ℝ) < 2 * x ∧ n ≠ x then
  min 1 (2 * (x : ℝ) /
   (U * |(x : ℝ) - n|))
 else 0
@[simp]
lemma zhA0 (x : ℕ) (U : ℝ) :
  zk0 x U x = 0 := by
 simp [zk0]
private lemma zgA0
  {x n : ℕ} {alpha : ℝ}
  (hx : 0 < x) (hn : 0 < n)
  (hUpper : (n : ℝ) < 2 * x)
  (halpha : 0 < alpha) (halphaUpper : alpha ≤ 2) :
  (1 / 4 : ℝ) ≤ ((x : ℝ) / n) ^ alpha := by
 have hxR : (0 : ℝ) < x := by exact_mod_cast hx
 have hnR : (0 : ℝ) < n := by exact_mod_cast hn
 let y : ℝ := (x : ℝ) / n
 have hy : 0 < y := div_pos hxR hnR
 have hyLower : (1 / 2 : ℝ) ≤ y := by
  dsimp [y]
  rw [le_div_iff₀ hnR]
  nlinarith
 by_cases hyOne : y ≤ 1
 ·have hsquare : (1 / 4 : ℝ) ≤ y ^ (2 : ℕ) := by
   nlinarith
  have hsquareReal : (1 / 4 : ℝ) ≤ y ^ (2 : ℝ) := by
   simpa [Real.rpow_two] using hsquare
  have hpower : y ^ (2 : ℝ) ≤ y ^ alpha :=
   Real.rpow_le_rpow_of_exponent_ge hy hyOne halphaUpper
  simpa [y] using hsquareReal.trans hpower
 ·have hone : (1 : ℝ) ≤ y := le_of_not_ge hyOne
  have hpower : (1 : ℝ) ≤ y ^ alpha :=
   Real.one_le_rpow hone halpha.le
  dsimp [y] at hpower ⊢
  linarith
private lemma zgB0
  {x n : ℕ} {alpha U : ℝ}
  (hx : 0 < x) (hn : 0 < n)
  (hUpper : (n : ℝ) < 2 * x)
  (halpha : 0 < alpha) (halphaUpper : alpha ≤ 2)
  (hU : 0 < U) :
  20 / (Real.pi * U) ≤
   32 * (((x : ℝ) / n) ^ alpha) / U := by
 have hquarter := zgA0 hx hn hUpper
  halpha halphaUpper
 have hpi : 20 / Real.pi ≤ (8 : ℝ) := by
  rw [div_le_iff₀ Real.pi_pos]
  nlinarith [Real.pi_gt_three]
 have hpow :
   20 / Real.pi ≤ 32 * (((x : ℝ) / n) ^ alpha) := by
  nlinarith
 calc
  20 / (Real.pi * U) = (20 / Real.pi) / U := by ring
  _ ≤ (32 * (((x : ℝ) / n) ^ alpha)) / U :=
   div_le_div_of_nonneg_right hpow hU.le
private lemma zgC0
  {alpha U : ℝ} (halphaUpper : alpha ≤ 2) (hU : 0 < U) :
  alpha / (Real.pi * U) ≤ 32 / U := by
 have hpi : alpha / Real.pi ≤ (32 : ℝ) := by
  rw [div_le_iff₀ Real.pi_pos]
  nlinarith [Real.pi_gt_three]
 calc
  alpha / (Real.pi * U) = (alpha / Real.pi) / U := by ring
  _ ≤ 32 / U := div_le_div_of_nonneg_right hpi hU.le
lemma zgD0
  {x n : ℕ} {alpha U : ℝ}
  (hx : 0 < x) (hn : 0 < n)
  (halpha : 0 < alpha) (halphaUpper : alpha ≤ 2)
  (hU : 0 < U) :
  ‖ze0 ((x : ℝ) / n) alpha U -
   (zj0 x n : ℂ)‖ ≤
   zk0 x U n +
    32 * (((x : ℝ) / n) ^ alpha) / U := by
 by_cases hne : n = x
 ·subst n
  have hxR0 : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have hendpoint :=
   zcM0 halpha hU
  have hbound := zgC0 halphaUpper hU
  simpa [zfU0 hx, hxR0] using
   hendpoint.trans hbound
 ·by_cases hLower : (x : ℝ) / 2 < (n : ℝ)
  ·by_cases hUpper : (n : ℝ) < 2 * x
   ·have hcentral :=
     zgq0
      hx hn hLower hUpper hne halpha halphaUpper hU
    rw [zk0,
     if_pos ⟨hn, hLower, hUpper, hne⟩]
    exact hcentral.trans <| add_le_add (le_refl _)
     (zgB0 hx hn hUpper
      halpha halphaUpper hU)
   ·have hOuter :
     (n : ℝ) ≤ (x : ℝ) / 2 ∨ 2 * x ≤ (n : ℝ) :=
     Or.inr (le_of_not_gt hUpper)
    have houter :=
     zcS0
      hx hn hOuter halpha hU
    rw [zk0, if_neg (by
     intro h
     exact hUpper h.2.2.1)]
    have hyNonneg : (0 : ℝ) ≤ ((x : ℝ) / n) ^ alpha :=
     Real.rpow_nonneg (div_nonneg (by positivity) (by positivity)) _
    exact houter.trans (by
     simp only [zero_add]
     have hfactor : (1 : ℝ) ≤ 32 := by norm_num
     calc
      ((x : ℝ) / n) ^ alpha / U =
        1 * (((x : ℝ) / n) ^ alpha / U) := by ring
      _ ≤ 32 * (((x : ℝ) / n) ^ alpha / U) :=
       mul_le_mul_of_nonneg_right hfactor
        (div_nonneg hyNonneg hU.le)
      _ = 32 * ((x : ℝ) / n) ^ alpha / U := by ring)
  ·have hOuter :
    (n : ℝ) ≤ (x : ℝ) / 2 ∨ 2 * x ≤ (n : ℝ) :=
    Or.inl (le_of_not_gt hLower)
   have houter :=
    zcS0
     hx hn hOuter halpha hU
   rw [zk0, if_neg (by
    intro h
    exact hLower h.2.1)]
   have hyNonneg : (0 : ℝ) ≤ ((x : ℝ) / n) ^ alpha :=
    Real.rpow_nonneg (div_nonneg (by positivity) (by positivity)) _
   exact houter.trans (by
    simp only [zero_add]
    have hfactor : (1 : ℝ) ≤ 32 := by norm_num
    calc
     ((x : ℝ) / n) ^ alpha / U =
       1 * (((x : ℝ) / n) ^ alpha / U) := by ring
     _ ≤ 32 * (((x : ℝ) / n) ^ alpha / U) :=
      mul_le_mul_of_nonneg_right hfactor
       (div_nonneg hyNonneg hU.le)
     _ = 32 * ((x : ℝ) / n) ^ alpha / U := by ring)
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex MeasureTheory
noncomputable section
noncomputable def zF0
  (a : ℕ → ℂ) (x : ℕ) : ℂ :=
 (∑ n ∈ Finset.Ico 1 x, a n) + (1 / 2 : ℂ) * a x
noncomputable def zP0
  (a : ℕ → ℂ) (x : ℕ) (U : ℝ) : ℝ :=
 ∑' n : ℕ, ‖a n‖ * zk0 x U n
noncomputable def zn0
  (a : ℕ → ℂ) (alpha : ℝ) : ℝ :=
 ∑' n : ℕ, ‖LSeries.term a (alpha : ℂ) n‖
noncomputable def zs0
  (a : ℕ → ℂ) (y alpha U : ℝ) : ℂ :=
 (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
  ∫ t in -U..U,
   LSeries a ((alpha : ℂ) + t * I) *
    (y : ℂ) ^ ((alpha : ℂ) + t * I) /
     ((alpha : ℂ) + t * I)
private lemma cpow_div_of_pos_m82
  {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
  ((x / y : ℝ) : ℂ) ^ s = (x : ℂ) ^ s / (y : ℂ) ^ s := by
 rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hx.ne' hy.ne')),
  Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
  Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'), ← Complex.exp_sub]
 congr 1
 rw [← sub_mul]
 congr 1
 rw [← Complex.ofReal_log (div_nonneg hx.le hy.le),
  Real.log_div hx.ne' hy.ne', Complex.ofReal_sub,
  Complex.ofReal_log hx.le, Complex.ofReal_log hy.le]
private lemma zgE0
  {a : ℕ → ℂ} {x : ℕ} {alpha : ℝ}
  (hx : 0 < x) (halpha : 0 < alpha) (n : ℕ) (t : ℝ) :
  ‖LSeries.term a ((alpha : ℂ) + t * I) n *
    (x : ℂ) ^ ((alpha : ℂ) + t * I) /
     ((alpha : ℂ) + t * I)‖ ≤
   ‖LSeries.term a (alpha : ℂ) n‖ * ((x : ℝ) ^ alpha / alpha) := by
 let s : ℂ := (alpha : ℂ) + t * I
 have hxR : (0 : ℝ) < x := by exact_mod_cast hx
 have hsRe : s.re = alpha := by simp [s]
 have hsNorm : alpha ≤ ‖s‖ := by
  have h := Complex.abs_re_le_norm s
  simpa [hsRe, abs_of_pos halpha] using h
 have hsNormPos : 0 < ‖s‖ := halpha.trans_le hsNorm
 have hterm : ‖LSeries.term a s n‖ = ‖LSeries.term a (alpha : ℂ) n‖ := by
  simp only [LSeries.norm_term_eq, hsRe, Complex.ofReal_re]
 have hxPow : ‖(x : ℂ) ^ s‖ = (x : ℝ) ^ alpha := by
  simpa [hsRe] using Complex.norm_cpow_eq_rpow_re_of_pos hxR s
 have hpowNonneg : 0 ≤ (x : ℝ) ^ alpha := Real.rpow_nonneg hxR.le _
 have hdiv : (x : ℝ) ^ alpha / ‖s‖ ≤ (x : ℝ) ^ alpha / alpha :=
  div_le_div_of_nonneg_left hpowNonneg halpha hsNorm
 change ‖LSeries.term a s n * (x : ℂ) ^ s / s‖ ≤ _
 rw [norm_div, norm_mul, hterm, hxPow]
 calc
  ‖LSeries.term a (alpha : ℂ) n‖ * (x : ℝ) ^ alpha / ‖s‖ =
    ‖LSeries.term a (alpha : ℂ) n‖ *
     ((x : ℝ) ^ alpha / ‖s‖) := by ring
  _ ≤ ‖LSeries.term a (alpha : ℂ) n‖ *
     ((x : ℝ) ^ alpha / alpha) :=
   mul_le_mul_of_nonneg_left hdiv (norm_nonneg _)
private lemma zgF0
  {a : ℕ → ℂ} {x n : ℕ} {alpha U : ℝ}
  (hx : 0 < x) (hn : 0 < n) :
  (∫ t in -U..U,
   LSeries.term a ((alpha : ℂ) + t * I) n *
    (x : ℂ) ^ ((alpha : ℂ) + t * I) /
     ((alpha : ℂ) + t * I)) =
   a n * (∫ t in -U..U,
    (((x : ℝ) / n : ℝ) : ℂ) ^ ((alpha : ℂ) + t * I) /
     ((alpha : ℂ) + t * I)) := by
 have hxR : (0 : ℝ) < x := by exact_mod_cast hx
 have hnR : (0 : ℝ) < n := by exact_mod_cast hn
 rw [← intervalIntegral.integral_const_mul]
 apply intervalIntegral.integral_congr
 intro t _
 change LSeries.term a ((alpha : ℂ) + t * I) n *
   (x : ℂ) ^ ((alpha : ℂ) + t * I) /
    ((alpha : ℂ) + t * I) =
  a n * ((((x : ℝ) / n : ℝ) : ℂ) ^ ((alpha : ℂ) + t * I) /
   ((alpha : ℂ) + t * I))
 rw [LSeries.term_of_ne_zero hn.ne', cpow_div_of_pos_m82 hxR hnR]
 simp only [Complex.ofReal_natCast]
 ring
private lemma zgG0
  {a : ℕ → ℂ} {x : ℕ} {alpha U : ℝ}
  (hsum : LSeriesSummable a (alpha : ℂ))
  (hx : 0 < x) (halpha : 0 < alpha) :
  HasSum (fun n : ℕ => if n = 0 then 0 else
   a n * ze0 ((x : ℝ) / n) alpha U)
    (zs0 a x alpha U) := by
 let F : ℕ → ℝ → ℂ := fun n t =>
  LSeries.term a ((alpha : ℂ) + t * I) n *
   (x : ℂ) ^ ((alpha : ℂ) + t * I) /
    ((alpha : ℂ) + t * I)
 let G : ℝ → ℂ := fun t =>
  LSeries a ((alpha : ℂ) + t * I) *
   (x : ℂ) ^ ((alpha : ℂ) + t * I) /
    ((alpha : ℂ) + t * I)
 let bound : ℕ → ℝ → ℝ := fun n _ =>
  ‖LSeries.term a (alpha : ℂ) n‖ * ((x : ℝ) ^ alpha / alpha)
 have hnorm : Summable fun n : ℕ => ‖LSeries.term a (alpha : ℂ) n‖ := hsum.norm
 have hboundSummable : Summable fun n : ℕ =>
   ‖LSeries.term a (alpha : ℂ) n‖ * ((x : ℝ) ^ alpha / alpha) :=
  hnorm.mul_right _
 have hinterchange : HasSum (fun n : ℕ => ∫ t in -U..U, F n t)
   (∫ t in -U..U, G t) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
  ·intro n
   rcases eq_or_ne n 0 with rfl | hn
   ·simpa [F] using
     (continuous_const.aestronglyMeasurable :
      AEStronglyMeasurable (fun _ : ℝ => (0 : ℂ))).restrict
   ·have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hxR : (0 : ℝ) < x := by exact_mod_cast hx
    have hs : Continuous fun t : ℝ => (alpha : ℂ) + t * I := by fun_prop
    have hsne : ∀ t : ℝ, (alpha : ℂ) + t * I ≠ 0 := by
     intro t ht
     have hre := congrArg Complex.re ht
     simp at hre
     linarith
    have hnPow : Continuous fun t : ℝ =>
      (n : ℂ) ^ ((alpha : ℂ) + t * I) := by
     exact continuous_const.cpow hs fun _ => by
      simpa only [← Complex.ofReal_natCast] using
       Complex.ofReal_mem_slitPlane.mpr hnR
    have hnPowNe : ∀ t : ℝ,
      (n : ℂ) ^ ((alpha : ℂ) + t * I) ≠ 0 := by
     intro t
     exact Complex.cpow_ne_zero_iff.mpr <| Or.inl <|
      Nat.cast_ne_zero.mpr hn
    have hxPow : Continuous fun t : ℝ =>
      (x : ℂ) ^ ((alpha : ℂ) + t * I) := by
     exact continuous_const.cpow hs fun _ => by
      simpa only [← Complex.ofReal_natCast] using
       Complex.ofReal_mem_slitPlane.mpr hxR
    have hterm : Continuous fun t : ℝ =>
      a n / (n : ℂ) ^ ((alpha : ℂ) + t * I) :=
     continuous_const.div hnPow hnPowNe
    exact (show Continuous (F n) by
     simp only [F, LSeries.term_of_ne_zero hn]
     exact (hterm.mul hxPow).div hs hsne).aestronglyMeasurable
  ·intro n
   exact ae_of_all _ fun t _ => zgE0 hx halpha n t
  ·exact ae_of_all _ fun _ _ => hboundSummable
  ·simpa only [bound, tsum_mul_right] using
    (intervalIntegrable_const : IntervalIntegrable
     (fun _ : ℝ =>
      (∑' n : ℕ, ‖LSeries.term a (alpha : ℂ) n‖) *
       ((x : ℝ) ^ alpha / alpha)) volume (-U) U)
  ·exact ae_of_all _ fun t _ => by
    have htSum : LSeriesSummable a ((alpha : ℂ) + t * I) :=
     hsum.of_re_le_re (by simp)
    let K : ℂ := (x : ℂ) ^ ((alpha : ℂ) + t * I) /
     ((alpha : ℂ) + t * I)
    have hG : G t = LSeries a ((alpha : ℂ) + t * I) * K := by
     dsimp [G, K]
     ring
    rw [hG]
    exact (htSum.LSeriesHasSum.mul_right K).congr_fun fun n => by
     dsimp [F, K]
     ring
 have hscaled := hinterchange.mul_left (((2 * Real.pi : ℝ) : ℂ)⁻¹)
 rw [zs0]
 refine hscaled.congr_fun ?_
 intro n
 rcases eq_or_ne n 0 with rfl | hn
 ·simp [F]
 ·rw [if_neg hn]
  rw [zgF0 hx (Nat.pos_of_ne_zero hn)]
  rw [ze0]
  ring
private lemma zgH0
  {a : ℕ → ℂ} {x : ℕ} (hx : 0 < x) :
  (∑' n : ℕ, if n = 0 then 0 else
   a n * (zj0 x n : ℂ)) =
    zF0 a x := by
 rw [tsum_eq_sum (s := Finset.Ico 1 (x + 1)) (by
  intro n hn
  have hnot : ¬(1 ≤ n ∧ n < x + 1) := by
   simpa only [Finset.mem_Ico] using hn
  by_cases hnZero : n = 0
  ·simp [hnZero]
  ·have hnx : x < n := by omega
   simp [hnZero, zj0,
    not_lt_of_ge hnx.le, ne_of_gt hnx])]
 rw [Finset.sum_Ico_succ_top (Nat.one_le_iff_ne_zero.mpr hx.ne')]
 rw [zF0]
 congr 1
 ·apply Finset.sum_congr rfl
  intro n hn
  have hmem := Finset.mem_Ico.mp hn
  have hnZero : n ≠ 0 := by omega
  simp [zj0, hnZero, hmem.2]
 ·simp [zj0, hx.ne']
  ring
private lemma zgI0
  (a : ℕ → ℂ) (x : ℕ) (U : ℝ) :
  Summable fun n : ℕ => ‖a n‖ * zk0 x U n := by
 refine summable_of_ne_finset_zero (s := Finset.range (2 * x)) ?_
 intro n hn
 have hnLower : 2 * x ≤ n := by simpa using hn
 have hnLowerR : (2 : ℝ) * x ≤ n := by exact_mod_cast hnLower
 rw [zk0, if_neg]
 ·simp
 ·intro h
  exact (not_lt_of_ge hnLowerR) h.2.2.1
private lemma zgJ0
  {a : ℕ → ℂ} {x n : ℕ} {alpha U : ℝ} (hn : 0 < n) :
  ‖a n‖ * (32 * (((x : ℝ) / n) ^ alpha) / U) =
   (32 * (x : ℝ) ^ alpha / U) *
    ‖LSeries.term a (alpha : ℂ) n‖ := by
 rw [LSeries.norm_term_eq, if_neg hn.ne', Complex.ofReal_re,
  Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
 ring
lemma zcT0
  {a : ℕ → ℂ} {y alpha U : ℝ}
  (hsum : LSeriesSummable a (alpha : ℂ))
  (hy : 0 < y) (halpha : 0 < alpha) :
  IntervalIntegrable
   (fun t : ℝ =>
    LSeries a ((alpha : ℂ) + t * I) *
     (y : ℂ) ^ ((alpha : ℂ) + t * I) /
      ((alpha : ℂ) + t * I))
   volume (-U) U := by
 let s : ℝ → ℂ := fun t => (alpha : ℂ) + t * I
 have hs : Continuous s := by fun_prop
 have hsne (t : ℝ) : s t ≠ 0 := by
  intro ht
  have hre := congrArg Complex.re ht
  simp [s] at hre
  exact halpha.ne' hre
 have htermContinuous (n : ℕ) :
   Continuous fun t : ℝ => LSeries.term a (s t) n := by
  rcases eq_or_ne n 0 with rfl | hn
  ·simpa using
    (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))
  ·have hnReal : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
   have hpow : Continuous fun t : ℝ => (n : ℂ) ^ s t := by
    exact continuous_const.cpow hs fun _ => by
     simpa only [← Complex.ofReal_natCast] using
      Complex.ofReal_mem_slitPlane.mpr hnReal
   have hpowNe (t : ℝ) : (n : ℂ) ^ s t ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr <| Or.inl <|
     Nat.cast_ne_zero.mpr hn
   simp only [LSeries.term_of_ne_zero hn]
   exact continuous_const.div hpow hpowNe
 have hLMeasurable : AEStronglyMeasurable
   (fun t : ℝ => LSeries a (s t))
   (volume.restrict (Set.uIoc (-U) U)) := by
  have hmeas : AEMeasurable
    (fun t : ℝ => ∑' n : ℕ, LSeries.term a (s t) n)
    (volume.restrict (Set.uIoc (-U) U)) :=
   AEMeasurable.tsum fun n => (htermContinuous n).aemeasurable
  simpa only [LSeries] using hmeas.aestronglyMeasurable
 have hyPow : Continuous fun t : ℝ => (y : ℂ) ^ s t := by
  exact continuous_const.cpow hs fun _ =>
   Complex.ofReal_mem_slitPlane.mpr hy
 have hscalar : Continuous fun t : ℝ => (y : ℂ) ^ s t / s t :=
  hyPow.div hs hsne
 have hintegrandMeasurable : AEStronglyMeasurable
   (fun t : ℝ => LSeries a (s t) * (y : ℂ) ^ s t / s t)
   (volume.restrict (Set.uIoc (-U) U)) := by
  convert hLMeasurable.mul hscalar.aestronglyMeasurable using 1
  ext t
  simp only [Pi.mul_apply]
  ring
 let M : ℝ :=
  zn0 a alpha * (y ^ alpha / alpha)
 have hmassNonneg : 0 ≤ zn0 a alpha :=
  tsum_nonneg fun _ => norm_nonneg _
 have hbound (t : ℝ) :
   ‖LSeries a (s t) * (y : ℂ) ^ s t / s t‖ ≤ M := by
  have hsRe : (s t).re = alpha := by simp [s]
  have hline : LSeriesSummable a (s t) :=
   hsum.of_re_le_re (by simp [s])
  have hL : ‖LSeries a (s t)‖ ≤
    zn0 a alpha := by
   calc
    ‖LSeries a (s t)‖ ≤ ∑' n : ℕ, ‖LSeries.term a (s t) n‖ :=
     norm_tsum_le_tsum_norm hline.norm
    _ = zn0 a alpha := by
     rw [zn0]
     apply tsum_congr
     intro n
     simp only [LSeries.norm_term_eq, hsRe, Complex.ofReal_re]
  have hsNorm : alpha ≤ ‖s t‖ := by
   have h := Complex.abs_re_le_norm (s t)
   simpa [hsRe, abs_of_pos halpha] using h
  have hyNorm : ‖(y : ℂ) ^ s t / s t‖ ≤ y ^ alpha / alpha := by
   rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy, hsRe]
   exact div_le_div_of_nonneg_left
    (Real.rpow_nonneg hy.le alpha) halpha hsNorm
  rw [show LSeries a (s t) * (y : ℂ) ^ s t / s t =
    LSeries a (s t) * ((y : ℂ) ^ s t / s t) by ring,
   norm_mul]
  dsimp [M]
  calc
   ‖LSeries a (s t)‖ * ‖(y : ℂ) ^ s t / s t‖ ≤
     zn0 a alpha *
      ‖(y : ℂ) ^ s t / s t‖ :=
    mul_le_mul_of_nonneg_right hL (norm_nonneg _)
   _ ≤ zn0 a alpha *
     (y ^ alpha / alpha) :=
    mul_le_mul_of_nonneg_left hyNorm hmassNonneg
 change IntervalIntegrable
  (fun t : ℝ => LSeries a (s t) * (y : ℂ) ^ s t / s t)
  volume (-U) U
 exact intervalIntegrable_const.mono_fun' hintegrandMeasurable
  (ae_restrict_of_forall_mem measurableSet_uIoc fun t _ => hbound t)
lemma zcU0
  {a : ℕ → ℂ} {x : ℕ} {alpha U : ℝ}
  (hsum : LSeriesSummable a (alpha : ℂ))
  (hx : 0 < x) (halpha : 0 < alpha)
  (halphaUpper : alpha ≤ 2) (hU : 0 < U) :
  ‖zF0 a x -
   zs0 a x alpha U‖ ≤
   zP0 a x U +
    (32 * (x : ℝ) ^ alpha / U) *
     zn0 a alpha := by
 let weighted : ℕ → ℂ := fun n => if n = 0 then 0 else
  a n * (zj0 x n : ℂ)
 let kernel : ℕ → ℂ := fun n => if n = 0 then 0 else
  a n * ze0 ((x : ℝ) / n) alpha U
 let majorant : ℕ → ℝ := fun n =>
  ‖a n‖ * zk0 x U n +
   (32 * (x : ℝ) ^ alpha / U) *
    ‖LSeries.term a (alpha : ℂ) n‖
 have hweighted : Summable weighted := by
  refine summable_of_ne_finset_zero (s := Finset.Ico 1 (x + 1)) ?_
  intro n hn
  have hnot : ¬(1 ≤ n ∧ n < x + 1) := by
   simpa only [Finset.mem_Ico] using hn
  by_cases hnZero : n = 0
  ·simp [weighted, hnZero]
  ·have hnx : x < n := by omega
   simp [weighted, hnZero, zj0,
    not_lt_of_ge hnx.le, ne_of_gt hnx]
 have hkernelHasSum : HasSum kernel (zs0 a x alpha U) := by
  simpa only [kernel] using zgG0 hsum hx halpha
 have hnear := zgI0 a x U
 have hcoefficient : Summable fun n : ℕ =>
   (32 * (x : ℝ) ^ alpha / U) *
    ‖LSeries.term a (alpha : ℂ) n‖ :=
  hsum.norm.mul_left _
 have hmajorant : Summable majorant := hnear.add hcoefficient
 have hterm : ∀ n : ℕ, ‖weighted n - kernel n‖ ≤ majorant n := by
  intro n
  dsimp [weighted, kernel, majorant]
  rcases eq_or_ne n 0 with rfl | hn
  ·simp [zk0]
  ·have hnPos := Nat.pos_of_ne_zero hn
   simp only [if_neg hn]
   have hscalar := zgD0
    hx hnPos halpha halphaUpper hU
   have hmul := mul_le_mul_of_nonneg_left hscalar (norm_nonneg (a n))
   rw [← norm_mul, mul_sub, norm_sub_rev] at hmul
   calc
    ‖a n * (zj0 x n : ℂ) -
      a n * ze0 ((x : ℝ) / n) alpha U‖
      ≤ ‖a n‖ * (zk0 x U n +
        32 * (((x : ℝ) / n) ^ alpha) / U) := hmul
    _ = ‖a n‖ * zk0 x U n +
      (32 * (x : ℝ) ^ alpha / U) *
       ‖LSeries.term a (alpha : ℂ) n‖ := by
     rw [mul_add, zgJ0 hnPos]
 have herrorNorm : Summable fun n : ℕ => ‖weighted n - kernel n‖ :=
  hmajorant.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
 have hstar : ∑' n : ℕ, weighted n = zF0 a x := by
  simpa only [weighted] using zgH0 (a := a) hx
 calc
  ‖zF0 a x -
    zs0 a x alpha U‖ =
    ‖∑' n : ℕ, (weighted n - kernel n)‖ := by
   rw [← hstar, ← hkernelHasSum.tsum_eq,
    hweighted.tsum_sub hkernelHasSum.summable]
  _ ≤ ∑' n : ℕ, ‖weighted n - kernel n‖ :=
   norm_tsum_le_tsum_norm herrorNorm
  _ ≤ ∑' n : ℕ, majorant n :=
   herrorNorm.tsum_le_tsum hterm hmajorant
  _ = zP0 a x U +
    (32 * (x : ℝ) ^ alpha / U) *
     zn0 a alpha := by
   rw [hnear.tsum_add hcoefficient, tsum_mul_left]
   rfl
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex
noncomputable section
private lemma sum_Ico_inv_eq_harmonic_m83 (n : ℕ) :
  (∑ a ∈ Finset.Ico 1 (n + 1), ((a : ℝ))⁻¹) =
   (harmonic n : ℝ) := by
 rw [Finset.Ico_add_one_right_eq_Icc]
 simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
  Rat.cast_natCast]
private lemma zgK0 (x : ℕ) :
  (∑ n ∈ Finset.Ico 1 x,
   |(x : ℝ) - n|⁻¹) = (harmonic (x - 1) : ℝ) := by
 have hreflect := Finset.sum_Ico_reflect
  (fun k : ℕ => ((k : ℝ))⁻¹) 1
  (m := x) (n := x) (by omega)
 have hb1 : x + 1 - x = 1 := by omega
 have hb2 : x + 1 - 1 = x := by omega
 rw [hb1, hb2] at hreflect
 calc
  (∑ n ∈ Finset.Ico 1 x, |(x : ℝ) - n|⁻¹) =
    ∑ n ∈ Finset.Ico 1 x, (((x - n : ℕ) : ℝ))⁻¹ := by
   apply Finset.sum_congr rfl
   intro n hn
   have hnx := (Finset.mem_Ico.mp hn).2.le
   have hnonneg : (0 : ℝ) ≤ (x : ℝ) - n :=
    sub_nonneg.mpr (by exact_mod_cast hnx)
   rw [abs_of_nonneg hnonneg, Nat.cast_sub hnx]
  _ = ∑ k ∈ Finset.Ico 1 x, ((k : ℝ))⁻¹ := hreflect
  _ = (harmonic (x - 1) : ℝ) := by
   by_cases hx : x = 0
   ·simp [hx]
   have hxid : (x - 1) + 1 = x := by omega
   simpa [hxid] using sum_Ico_inv_eq_harmonic_m83 (x - 1)
private lemma zgL0 (x : ℕ) :
  (∑ n ∈ Finset.Ico (x + 1) (2 * x),
   |(x : ℝ) - n|⁻¹) = (harmonic (x - 1) : ℝ) := by
 by_cases hx : x = 0
 ·simp [hx]
 have hsum :
   (∑ n ∈ Finset.Ico (x + 1) (2 * x),
    (((n - x : ℕ) : ℝ))⁻¹) =
    ∑ k ∈ Finset.Ico 1 x, ((k : ℝ))⁻¹ := by
  refine Finset.sum_bij'
   (fun n _ => n - x) (fun k _ => x + k) ?_ ?_ ?_ ?_ ?_
  ·intro n hn
   have h := Finset.mem_Ico.mp hn
   exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  ·intro k hk
   have h := Finset.mem_Ico.mp hk
   exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  ·intro n hn
   have h := Finset.mem_Ico.mp hn
   omega
  ·intro k hk
   omega
  ·intro n hn
   rfl
 calc
  (∑ n ∈ Finset.Ico (x + 1) (2 * x),
    |(x : ℝ) - n|⁻¹) =
    ∑ n ∈ Finset.Ico (x + 1) (2 * x),
     (((n - x : ℕ) : ℝ))⁻¹ := by
   apply Finset.sum_congr rfl
   intro n hn
   have hxn := (Finset.mem_Ico.mp hn).1
   have hxle : x ≤ n := by omega
   have hnonpos : (x : ℝ) - n ≤ 0 :=
    sub_nonpos.mpr (by exact_mod_cast hxle)
   rw [abs_of_nonpos hnonpos, neg_sub, Nat.cast_sub hxle]
  _ = ∑ k ∈ Finset.Ico 1 x, ((k : ℝ))⁻¹ := hsum
  _ = (harmonic (x - 1) : ℝ) := by
   have hxid : (x - 1) + 1 = x := by omega
   simpa [hxid] using sum_Ico_inv_eq_harmonic_m83 (x - 1)
private lemma zgM0
  (x : ℕ) :
  (∑' n : ℕ,
   if 0 < n ∧ (n : ℝ) < 2 * x ∧ n ≠ x then
    |(x : ℝ) - n|⁻¹ else 0) ≤
   2 * (harmonic x : ℝ) := by
 rw [tsum_eq_sum (s := Finset.Ico 1 (2 * x)) (by
  intro n hn
  have hnOut : n < 1 ∨ 2 * x ≤ n := by
   simp only [Finset.mem_Ico] at hn
   omega
  split_ifs with h
  ·rcases hnOut with hnLow | hnHigh
   ·omega
   ·have hnHighReal : 2 * (x : ℝ) ≤ n := by
     exact_mod_cast hnHigh
    have hnot : ¬ (n : ℝ) < 2 * x := not_lt.mpr hnHighReal
    exact (hnot h.2.1).elim
  ·rfl)]
 rw [← Finset.sum_filter]
 let S := (Finset.Ico 1 (2 * x)).filter fun n => n ≠ x
 have hfilter :
   (Finset.Ico 1 (2 * x)).filter
     (fun n : ℕ => 0 < n ∧ (n : ℝ) < 2 * x ∧ n ≠ x) = S := by
  ext n
  simp only [S, Finset.mem_filter, Finset.mem_Ico]
  constructor
  ·intro h
   exact ⟨h.1, h.2.2.2⟩
  ·intro h
   have hnPos : 0 < n := by omega
   have hnUpper : (n : ℝ) < 2 * x := by exact_mod_cast h.1.2
   exact ⟨h.1, hnPos, hnUpper, h.2⟩
 have hsplit : S = Finset.Ico 1 x ∪ Finset.Ico (x + 1) (2 * x) := by
  ext n
  simp only [S, Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
  omega
 rw [hfilter, hsplit, Finset.sum_union]
 ·rw [zgK0, zgL0]
  have hmono : (harmonic (x - 1) : ℝ) ≤ (harmonic x : ℝ) := by
   by_cases hx : x = 0
   ·simp [hx]
   have hxid : x = (x - 1) + 1 := by omega
   have hharmonic :
     harmonic x = harmonic (x - 1) + ((x : ℚ))⁻¹ := by
    calc
     harmonic x = harmonic ((x - 1) + 1) := congrArg harmonic hxid
     _ = harmonic (x - 1) + (((x - 1 + 1 : ℕ) : ℚ))⁻¹ :=
      harmonic_succ (x - 1)
     _ = harmonic (x - 1) + ((x : ℚ))⁻¹ := by rw [← hxid]
   rw [hharmonic, Rat.cast_add]
   exact le_add_of_nonneg_right (by positivity)
  linarith
 ·simp only [Finset.disjoint_left, Finset.mem_Ico]
  omega
private lemma zgN0
  {x : ℕ} (hx : 4 ≤ x) :
  (1 : ℝ) ≤ Real.log x := by
 have hlogTwo : (1 / 2 : ℝ) < Real.log 2 :=
  (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans
   Real.log_two_gt_d9
 calc
  (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
  _ = Real.log 4 := Real.log_four_eq.symm
  _ ≤ Real.log (x : ℝ) := by
   exact Real.log_le_log (by norm_num) (by exact_mod_cast hx)
private lemma zgO0
  (a : ℕ → ℂ) (x : ℕ) (U : ℝ) :
  Summable fun n : ℕ => ‖a n‖ * zk0 x U n := by
 refine summable_of_ne_finset_zero (s := Finset.range (2 * x)) ?_
 intro n hn
 have hnLower : 2 * x ≤ n := by simpa using hn
 rw [zk0, if_neg]
 ·simp
 ·intro h
  have hnLowerReal : 2 * (x : ℝ) ≤ n := by exact_mod_cast hnLower
  exact (not_lt_of_ge hnLowerReal) h.2.2.1
private lemma zgP0 (x : ℕ) :
  Summable fun n : ℕ =>
   if 0 < n ∧ (n : ℝ) < 2 * x ∧ n ≠ x then
    |(x : ℝ) - n|⁻¹ else 0 := by
 refine summable_of_ne_finset_zero (s := Finset.Ico 1 (2 * x)) ?_
 intro n hn
 rw [if_neg]
 intro h
 apply hn
 exact Finset.mem_Ico.mpr ⟨h.1, by exact_mod_cast h.2.1⟩
lemma zgQ0
  {q : ℕ} (chi : DirichletCharacter ℂ q)
  {x : ℕ} {U : ℝ} (hx : 4 ≤ x) (hU : 0 < U) :
  zP0
    ((fun n : ℕ => chi n) *
     fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) x U ≤
   32 * (x : ℝ) * Real.log x ^ 2 / U := by
 let a : ℕ → ℂ :=
  (fun n : ℕ => chi n) *
   fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
 let r : ℕ → ℝ := fun n =>
  if 0 < n ∧ (n : ℝ) < 2 * x ∧ n ≠ x then
   |(x : ℝ) - n|⁻¹ else 0
 let K : ℝ := 4 * (x : ℝ) * Real.log x / U
 have hxPos : 0 < x := by omega
 have hxReal : (0 : ℝ) < x := by exact_mod_cast hxPos
 have hlogOne := zgN0 hx
 have hK : 0 ≤ K := by
  dsimp [K]
  positivity
 have hpoint (n : ℕ) :
   ‖a n‖ * zk0 x U n ≤ K * r n := by
  rw [zk0]
  split_ifs with hn
  ·have hnPosReal : (0 : ℝ) < n := by exact_mod_cast hn.1
   have hnUpper : (n : ℝ) ≤ 2 * x := hn.2.2.1.le
   have hlogn : Real.log n ≤ Real.log (2 * (x : ℝ)) :=
    Real.log_le_log hnPosReal hnUpper
   have hlogTwoLe : Real.log 2 ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ x by omega))
   have hlogTwoX : Real.log (2 * (x : ℝ)) ≤
     2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hxReal.ne']
    linarith
   have hcoeff : ‖a n‖ ≤ 2 * Real.log x := by
    calc
     ‖a n‖ = ‖chi n‖ * ArithmeticFunction.vonMangoldt n := by
      simp only [a, Pi.mul_apply, norm_mul]
      rw [Complex.norm_of_nonneg
       ArithmeticFunction.vonMangoldt_nonneg]
     _ ≤ ArithmeticFunction.vonMangoldt n := by
      simpa using mul_le_mul_of_nonneg_right
       (chi.norm_le_one (n : ZMod q))
       ArithmeticFunction.vonMangoldt_nonneg
     _ ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
     _ ≤ Real.log (2 * (x : ℝ)) := hlogn
     _ ≤ 2 * Real.log x := hlogTwoX
   have hcastNe : (x : ℝ) ≠ (n : ℝ) := by
    exact_mod_cast hn.2.2.2.symm
   have habs : 0 < |(x : ℝ) - n| :=
    abs_pos.mpr (sub_ne_zero.mpr hcastNe)
   have hnearNonneg :
     0 ≤ min 1 (2 * (x : ℝ) /
      (U * |(x : ℝ) - n|)) := by
    exact le_min (by norm_num)
     (div_nonneg (by positivity) (mul_nonneg hU.le habs.le))
   have hnear :
     min 1 (2 * (x : ℝ) /
       (U * |(x : ℝ) - n|)) ≤
      2 * (x : ℝ) / (U * |(x : ℝ) - n|) :=
    min_le_right _ _
   have hr : r n = |(x : ℝ) - n|⁻¹ := by
    dsimp [r]
    rw [if_pos ⟨hn.1, hn.2.2.1, hn.2.2.2⟩]
   rw [hr]
   calc
    ‖a n‖ * min 1 (2 * (x : ℝ) /
      (U * |(x : ℝ) - n|)) ≤
      (2 * Real.log x) * min 1 (2 * (x : ℝ) /
       (U * |(x : ℝ) - n|)) :=
     mul_le_mul_of_nonneg_right hcoeff hnearNonneg
    _ ≤ (2 * Real.log x) *
      (2 * (x : ℝ) / (U * |(x : ℝ) - n|)) :=
     mul_le_mul_of_nonneg_left hnear (by positivity)
    _ = K * |(x : ℝ) - n|⁻¹ := by
     dsimp [K]
     field_simp [hU.ne', habs.ne']
     ring
  ·simp only [mul_zero]
   exact mul_nonneg hK (by
    dsimp [r]
    split_ifs
    ·positivity
    ·rfl)
 have hleft := zgO0 a x U
 have hright : Summable fun n : ℕ => K * r n :=
  (zgP0 x).mul_left K
 have hrBound : (∑' n : ℕ, r n) ≤ 2 * (harmonic x : ℝ) := by
  simpa [r] using zgM0 x
 have hHarmonic : (harmonic x : ℝ) ≤ 2 * Real.log x := by
  have hraw : (harmonic x : ℝ) ≤ 1 + Real.log x :=
   harmonic_le_one_add_log x
  linarith
 change (∑' n : ℕ, ‖a n‖ * zk0 x U n) ≤ _
 calc
  (∑' n : ℕ, ‖a n‖ * zk0 x U n) ≤
    ∑' n : ℕ, K * r n :=
   hleft.tsum_le_tsum hpoint hright
  _ = K * ∑' n : ℕ, r n := tsum_mul_left
  _ ≤ K * (2 * (harmonic x : ℝ)) :=
   mul_le_mul_of_nonneg_left hrBound hK
  _ ≤ K * (4 * Real.log x) := by
   apply mul_le_mul_of_nonneg_left _ hK
   linarith
  _ = 16 * (x : ℝ) * Real.log x ^ 2 / U := by
   dsimp [K]
   ring
  _ ≤ 32 * (x : ℝ) * Real.log x ^ 2 / U := by
   have hbase : 0 ≤ (x : ℝ) * Real.log x ^ 2 / U := by positivity
   calc
    16 * (x : ℝ) * Real.log x ^ 2 / U =
      16 * ((x : ℝ) * Real.log x ^ 2 / U) := by ring
    _ ≤ 32 * ((x : ℝ) * Real.log x ^ 2 / U) :=
     mul_le_mul_of_nonneg_right (by norm_num) hbase
    _ = 32 * (x : ℝ) * Real.log x ^ 2 / U := by ring
private lemma zgR0
  {q : ℕ} (chi : DirichletCharacter ℂ q)
  {sigma : ℝ} (hsigma : 1 < sigma) :
  zn0
    ((fun n : ℕ => chi n) *
     fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) sigma ≤
   ∑' n : ℕ,
    ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma := by
 let f : ℕ → ℂ :=
  (fun n : ℕ => chi n) *
   fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
 let g : ℕ → ℂ :=
  fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
 have hf : LSeriesSummable f (sigma : ℂ) := by
  simpa [f] using
   DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi hsigma
 have hg : LSeriesSummable g (sigma : ℂ) := by
  simpa [g] using
   ArithmeticFunction.LSeriesSummable_vonMangoldt hsigma
 have hcoeff (n : ℕ) : ‖f n‖ ≤ ‖g n‖ := by
  simp only [f, g, Pi.mul_apply, norm_mul]
  exact (mul_le_mul_of_nonneg_right
   (chi.norm_le_one (n : ZMod q)) (norm_nonneg _)).trans_eq
    (one_mul _)
 have hterm (n : ℕ) :
   ‖LSeries.term f (sigma : ℂ) n‖ ≤
    ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma := by
  calc
   ‖LSeries.term f (sigma : ℂ) n‖ ≤
     ‖LSeries.term g (sigma : ℂ) n‖ :=
    LSeries.norm_term_le _ (hcoeff n)
   _ = ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma := by
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    ·simp [hn]
    ·simp only [hn, if_false, g, Complex.ofReal_re]
     rw [Complex.norm_of_nonneg
      ArithmeticFunction.vonMangoldt_nonneg]
 have hpositive : Summable fun n : ℕ =>
   ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma := by
  exact hg.norm.congr fun n => by
   symm
   rw [LSeries.norm_term_eq]
   by_cases hn : n = 0
   ·simp [hn]
   ·simp only [hn, if_false, g, Complex.ofReal_re]
    rw [Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
 exact hf.norm.tsum_le_tsum hterm hpositive
theorem
  zgS0 :
  ∃ B : ℕ, 1 ≤ B ∧
   ∀ {q : ℕ} (chi : DirichletCharacter ℂ q)
    {x : ℕ}, 4 ≤ x →
     zn0
       ((fun n : ℕ => chi n) *
        fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
       (1 + 1 / Real.log x) ≤
      B * Real.log x := by
 rcases zet0 with
  ⟨C, hC, hsource⟩
 let B : ℕ := ⌈C⌉₊ + 2
 refine ⟨B, by simp [B], ?_⟩
 intro q chi x hx
 have hxPos : 0 < x := by omega
 have hxReal : (0 : ℝ) < x := by exact_mod_cast hxPos
 have hlogTwo : (1 / 2 : ℝ) < Real.log 2 :=
  (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans
   Real.log_two_gt_d9
 have hlogStrict : (1 : ℝ) < Real.log x := by
  calc
   (1 : ℝ) < 2 * Real.log 2 := by linarith
   _ = Real.log 4 := Real.log_four_eq.symm
   _ ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hx)
 let sigma : ℝ := 1 + 1 / Real.log x
 have hsigmaOne : 1 < sigma := by
  dsimp [sigma]
  have : 0 < 1 / Real.log x := by positivity
  linarith
 have hsigmaTwo : sigma < 2 := by
  have hinv : 1 / Real.log x < 1 :=
   (div_lt_one (by linarith : 0 < Real.log x)).2 hlogStrict
  dsimp [sigma]
  linarith
 have hmass :=
  zgR0 chi hsigmaOne
 have hraw := hsource sigma hsigmaOne hsigmaTwo
 have hinverse : (sigma - 1)⁻¹ = Real.log x := by
  dsimp [sigma]
  field_simp [ne_of_gt (show 0 < Real.log x by linarith)]
  ring
 rw [hinverse] at hraw
 have hceil : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
 have hlogOne : (1 : ℝ) ≤ Real.log x := hlogStrict.le
 have hprod :
   0 ≤ ((⌈C⌉₊ : ℝ) + 1) * (Real.log x - 1) :=
  mul_nonneg (by positivity) (sub_nonneg.mpr hlogOne)
 change zn0
   ((fun n : ℕ => chi n) *
    fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) sigma ≤ _
 calc
  zn0
    ((fun n : ℕ => chi n) *
     fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) sigma ≤
    ∑' n : ℕ,
     ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma := hmass
  _ ≤ Real.log x + C := hraw.le
  _ ≤ (B : ℝ) * Real.log x := by
   dsimp [B]
   push_cast
   nlinarith
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex MeasureTheory Set
open scoped Interval
noncomputable section
private noncomputable def zo0
  {q : ℕ} (chi : DirichletCharacter ℂ q) : ℕ → ℂ :=
 (fun n : ℕ => chi n) *
  fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
private lemma zgT0 {x : ℝ} (hx : 1 < x) :
  1 < 1 + 1 / Real.log x := by
 have hlog : 0 < Real.log x := Real.log_pos hx
 have : 0 < 1 / Real.log x := by positivity
 linarith
theorem
  zgU0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  {x U : ℝ} (hx : 1 < x) :
  zD0 chi x U =
   zs0
     ((fun n : ℕ => chi n) *
      fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
     x (1 + 1 / Real.log x) U -
    zs0
     ((fun n : ℕ => chi n) *
      fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
     1 (1 + 1 / Real.log x) U := by
 let alpha : ℝ := 1 + 1 / Real.log x
 let a : ℕ → ℂ := zo0 chi
 have hxPos : 0 < x := zero_lt_one.trans hx
 have halphaOne : 1 < alpha := zgT0 hx
 have halpha : 0 < alpha := zero_lt_one.trans halphaOne
 have hsum : LSeriesSummable a (alpha : ℂ) := by
  simpa [a, zo0] using
   DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi halphaOne
 have hpoint (t : ℝ) :
   za0 chi x
     ((alpha : ℂ) + t * I) =
    LSeries a ((alpha : ℂ) + t * I) *
      (x : ℂ) ^ ((alpha : ℂ) + t * I) /
       ((alpha : ℂ) + t * I) -
     LSeries a ((alpha : ℂ) + t * I) *
      (1 : ℂ) ^ ((alpha : ℂ) + t * I) /
       ((alpha : ℂ) + t * I) := by
  let s : ℂ := (alpha : ℂ) + t * I
  have hsRe : s.re = alpha := by simp [s]
  have hs : 1 < s.re := by simpa [hsRe] using halphaOne
  have hsNe : s ≠ 0 := by
   intro hsZero
   have hre := congrArg Complex.re hsZero
   simp [s] at hre
   linarith
  have hlogDeriv :
    -logDeriv (DirichletCharacter.LFunction chi) s = LSeries a s := by
   rw [zeu0 chi hs,
    logDeriv_apply, ← neg_div,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq chi hs]
   rfl
  rw [za0, hlogDeriv,
   zS0 hxPos hsNe]
  dsimp [a, s]
  simp only [one_cpow]
  ring
 have hxInt := zcT0
  (U := U) hsum hxPos halpha
 have hOneInt := zcT0
  (U := U) hsum (by norm_num : (0 : ℝ) < 1) halpha
 have hOneInt' : IntervalIntegrable
   (fun t : ℝ =>
    LSeries a ((alpha : ℂ) + t * I) *
     (1 : ℂ) ^ ((alpha : ℂ) + t * I) /
      ((alpha : ℂ) + t * I)) volume (-U) U := by
  simpa using hOneInt
 have hintegral :
   (∫ t in -U..U,
    za0 chi x
     ((alpha : ℂ) + t * I)) =
    (∫ t in -U..U,
     LSeries a ((alpha : ℂ) + t * I) *
      (x : ℂ) ^ ((alpha : ℂ) + t * I) /
       ((alpha : ℂ) + t * I)) -
    ∫ t in -U..U,
     LSeries a ((alpha : ℂ) + t * I) *
      (1 : ℂ) ^ ((alpha : ℂ) + t * I) /
       ((alpha : ℂ) + t * I) := by
  rw [← intervalIntegral.integral_sub hxInt hOneInt']
  exact intervalIntegral.integral_congr fun t _ => hpoint t
 rw [zD0,
  zs0, zs0]
 change (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
    (∫ t in -U..U,
     za0 chi x
      ((alpha : ℂ) + t * I)) =
   (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
     (∫ t in -U..U,
      LSeries a ((alpha : ℂ) + t * I) *
       (x : ℂ) ^ ((alpha : ℂ) + t * I) /
        ((alpha : ℂ) + t * I)) -
    (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
     (∫ t in -U..U,
      LSeries a ((alpha : ℂ) + t * I) *
       (1 : ℂ) ^ ((alpha : ℂ) + t * I) /
        ((alpha : ℂ) + t * I))
 rw [hintegral]
 ring
private lemma zgV0
  {q x : ℕ} (chi : DirichletCharacter ℂ q) (hx : 0 < x) :
  zf0 x q chi =
   zF0 (zo0 chi) x +
    (1 / 2 : ℂ) * zo0 chi x := by
 rw [zf0, zF0]
 rw [← Finset.Ico_add_one_right_eq_Icc]
 rw [Finset.sum_Ico_succ_top (Nat.one_le_iff_ne_zero.mpr hx.ne')]
 simp only [zo0, Pi.mul_apply]
 ring
@[simp]
private lemma zhB0
  {q : ℕ} (chi : DirichletCharacter ℂ q) :
  zF0 (zo0 chi) 1 = 0 := by
 simp [zF0, zo0,
  ArithmeticFunction.vonMangoldt_apply_one]
@[simp]
private lemma zhC0
  {q : ℕ} (chi : DirichletCharacter ℂ q) (U : ℝ) :
  zP0 (zo0 chi) 1 U = 0 := by
 rw [zP0]
 have hzero :
   (fun n : ℕ => ‖zo0 chi n‖ *
    zk0 1 U n) = fun _ => 0 := by
  funext n
  rw [zk0]
  split_ifs with h
  ·norm_num at h
   have hnUpper : n ≤ 1 := by exact_mod_cast h.2.2.1
   have hn : n = 1 := by omega
   exact (h.2.2.2 hn).elim
  ·simp
 rw [hzero, tsum_zero]
private lemma zgW0
  {x : ℝ} (hx : 1 < x) :
  x ^ (1 + 1 / Real.log x) ≤ 3 * x := by
 have hxPos : 0 < x := zero_lt_one.trans hx
 have hxNe : x ≠ 1 := hx.ne'
 rw [Real.rpow_add hxPos, Real.rpow_one, one_div,
  Real.rpow_inv_log hxPos hxNe]
 nlinarith [Real.exp_one_lt_three]
private lemma zgX0
  {q x : ℕ} (chi : DirichletCharacter ℂ q) :
  ‖(1 / 2 : ℂ) * zo0 chi x‖ ≤ Real.log x := by
 have hcoeff : ‖zo0 chi x‖ ≤
   ArithmeticFunction.vonMangoldt x := by
  simp only [zo0, Pi.mul_apply, norm_mul]
  rw [Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  simpa using mul_le_mul_of_nonneg_right
   (chi.norm_le_one (x : ZMod q))
   ArithmeticFunction.vonMangoldt_nonneg
 calc
  ‖(1 / 2 : ℂ) * zo0 chi x‖ =
    (1 / 2 : ℝ) * ‖zo0 chi x‖ := by
   rw [norm_mul, norm_div, norm_one]
   norm_num
  _ ≤ ArithmeticFunction.vonMangoldt x := by
   have hv : 0 ≤ ArithmeticFunction.vonMangoldt x :=
    ArithmeticFunction.vonMangoldt_nonneg
   calc
    (1 / 2 : ℝ) * ‖zo0 chi x‖ ≤
      (1 / 2 : ℝ) * ArithmeticFunction.vonMangoldt x :=
     mul_le_mul_of_nonneg_left hcoeff (by norm_num)
    _ ≤ ArithmeticFunction.vonMangoldt x := by nlinarith
  _ ≤ Real.log x := ArithmeticFunction.vonMangoldt_le_log
theorem
  zgY0 :
  ∃ P : ℕ, 1 ≤ P ∧
   ∀ (q : ℕ) [NeZero q]
    (chi : DirichletCharacter ℂ q)
    (x : ℕ) (U : ℝ),
     4 ≤ x → 2 ≤ U →
      ‖zf0 x q chi -
       zD0 chi x U‖ ≤
       P * ((x : ℝ) * Real.log x ^ 2 / U + Real.log x) := by
 rcases zgS0 with
  ⟨B, hB, hmass⟩
 let P : ℕ := 128 * (B + 1)
 refine ⟨P, by dsimp [P]; omega, ?_⟩
 intro q _ chi x U hx hU
 let a : ℕ → ℂ := zo0 chi
 let alpha : ℝ := 1 + 1 / Real.log x
 let A : ℝ := (x : ℝ) * Real.log x ^ 2 / U
 let L : ℝ := Real.log x
 have hxPos : 0 < x := by omega
 have hxReal : (0 : ℝ) < x := by exact_mod_cast hxPos
 have hxOne : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
 have hlogOne : (1 : ℝ) ≤ L := by
  dsimp [L]
  have hlogTwo : (1 / 2 : ℝ) < Real.log 2 :=
   (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans
    Real.log_two_gt_d9
  calc
   (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
   _ = Real.log 4 := Real.log_four_eq.symm
   _ ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hx)
 have hlogPos : 0 < L := zero_lt_one.trans_le hlogOne
 have halphaOne : 1 < alpha := by
  dsimp [alpha, L] at *
  have : 0 < 1 / Real.log x := by positivity
  linarith
 have halpha : 0 < alpha := zero_lt_one.trans halphaOne
 have halphaTwo : alpha ≤ 2 := by
  dsimp [alpha, L] at *
  have hinv : 1 / Real.log x ≤ 1 :=
   (div_le_one hlogPos).2 hlogOne
  linarith
 have hUPos : 0 < U := zero_lt_two.trans_le hU
 have hsum : LSeriesSummable a (alpha : ℂ) := by
  simpa [a, zo0] using
   DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi halphaOne
 have hmassBound : zn0 a alpha ≤ B * L := by
  simpa [a, alpha, L, zo0] using hmass chi hx
 have hmassNonneg : 0 ≤ zn0 a alpha :=
  tsum_nonneg fun _ => norm_nonneg _
 have hnearBound : zP0 a x U ≤ 32 * A := by
  have hnear :=
   zgQ0 chi hx hUPos
  change zP0 a x U ≤ 32 * A
  calc
   zP0 a x U ≤
     32 * (x : ℝ) * Real.log x ^ 2 / U := by
    simpa [a, zo0] using hnear
   _ = 32 * A := by dsimp [A]; ring
 have hxPerron := zcU0
  hsum hxPos halpha halphaTwo hUPos
 have hxPow : (x : ℝ) ^ alpha ≤ 3 * x := by
  simpa [alpha] using zgW0 hxOne
 have hfactor : 32 * (x : ℝ) ^ alpha / U ≤ 96 * x / U := by
  exact div_le_div_of_nonneg_right
   (by nlinarith [hxPow]) hUPos.le
 have hLsq : L ≤ L ^ 2 := by nlinarith
 have hmassTerm :
   (32 * (x : ℝ) ^ alpha / U) *
     zn0 a alpha ≤
    96 * B * A := by
  calc
   (32 * (x : ℝ) ^ alpha / U) *
     zn0 a alpha ≤
     (96 * (x : ℝ) / U) * (B * L) :=
    mul_le_mul hfactor hmassBound hmassNonneg (by positivity)
   _ = 96 * B * ((x : ℝ) * L / U) := by ring
   _ ≤ 96 * B * ((x : ℝ) * L ^ 2 / U) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_right
     (mul_le_mul_of_nonneg_left hLsq hxReal.le) hUPos.le
   _ = 96 * B * A := by rfl
 have hxError :
   ‖zF0 a x -
     zs0 a x alpha U‖ ≤
    (32 + 96 * B) * A := by
  exact hxPerron.trans <| calc
   zP0 a x U +
     (32 * (x : ℝ) ^ alpha / U) *
      zn0 a alpha ≤
     32 * A + 96 * B * A := add_le_add hnearBound hmassTerm
   _ = (32 + 96 * B) * A := by ring
 have hbasePerron := zcU0
  (x := 1) hsum one_pos halpha halphaTwo hUPos
 have hbaseError :
   ‖zs0 a 1 alpha U‖ ≤ 16 * B * L := by
  have hfactorOne : (32 : ℝ) / U ≤ 16 := by
   rw [div_le_iff₀ hUPos]
   nlinarith
  have hraw :
    ‖zs0 a 1 alpha U‖ ≤
     (32 / U) * zn0 a alpha := by
   simpa [a, Real.one_rpow] using hbasePerron
  exact hraw.trans <| calc
   (32 / U) * zn0 a alpha ≤
     16 * (B * L) :=
    mul_le_mul hfactorOne hmassBound hmassNonneg (by norm_num)
   _ = 16 * B * L := by ring
 have hstar := zgV0 chi hxPos
 have hright :=
  zgU0
   (U := U) chi hxOne
 have hendpoint := zgX0 (x := x) chi
 have hdecomp :
   zf0 x q chi -
     zD0 chi x U =
    (1 / 2 : ℂ) * a x +
     (zF0 a x -
      zs0 a x alpha U) +
     zs0 a 1 alpha U := by
  rw [hright, hstar]
  dsimp [a, alpha, zo0]
  ring
 have hA : 0 ≤ A := by dsimp [A, L]; positivity
 have hcoeffA : (32 : ℝ) + 96 * B ≤ P := by
  dsimp [P]
  push_cast
  nlinarith [show (1 : ℝ) ≤ B by exact_mod_cast hB]
 have hcoeffL : (1 : ℝ) + 16 * B ≤ P := by
  dsimp [P]
  push_cast
  nlinarith [show (1 : ℝ) ≤ B by exact_mod_cast hB]
 rw [hdecomp]
 calc
  ‖(1 / 2 : ℂ) * a x +
    (zF0 a x -
     zs0 a x alpha U) +
    zs0 a 1 alpha U‖ ≤
   ‖(1 / 2 : ℂ) * a x‖ +
    ‖zF0 a x -
     zs0 a x alpha U‖ +
    ‖zs0 a 1 alpha U‖ := by
   exact (norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) (le_refl _))
  _ ≤ L + (32 + 96 * B) * A + 16 * B * L :=
   add_le_add (add_le_add (by simpa [a, L] using hendpoint) hxError)
    hbaseError
  _ = (32 + 96 * B) * A + (1 + 16 * B) * L := by ring
  _ ≤ P * A + P * L :=
   add_le_add (mul_le_mul_of_nonneg_right hcoeffA hA)
    (mul_le_mul_of_nonneg_right hcoeffL hlogPos.le)
  _ = (P : ℝ) *
    ((x : ℝ) * Real.log x ^ 2 / U + Real.log x) := by
   dsimp [A, L]
   ring
theorem
  zgZ0 :
  ∃ P : ℕ, 1 ≤ P ∧
   ∀ (q : ℕ) [NeZero q]
    (chi : DirichletCharacter ℂ q)
    (x : ℕ) (T U : ℝ),
     4 ≤ x → 2 ≤ T → T ≤ x → U ∈ Set.Icc T (T + 1) →
      ‖zf0 x q chi -
       zD0 chi x U‖ ≤
       P * zd0 x q T := by
 rcases
   zgY0
  with ⟨P, hP, hraw⟩
 refine ⟨2 * P, by omega, ?_⟩
 intro q _ chi x T U hx hT hTx hU
 have hUtwo : 2 ≤ U := hT.trans hU.1
 have hrawBound := hraw q chi x U hx hUtwo
 have hxPos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
 have hTPos : 0 < T := zero_lt_two.trans_le hT
 have hUPos : 0 < U := hTPos.trans_le hU.1
 have hqOne : (1 : ℝ) ≤ q := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
 have hxProduct : (x : ℝ) ≤ (x : ℝ) * q := by
  simpa using mul_le_mul_of_nonneg_left hqOne hxPos.le
 have hlog : Real.log x ≤ Real.log ((x : ℝ) * q) :=
  Real.log_le_log hxPos hxProduct
 have hlogOne : (1 : ℝ) ≤ Real.log x := by
  have hlogTwo : (1 / 2 : ℝ) < Real.log 2 :=
   (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans
    Real.log_two_gt_d9
  calc
   (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
   _ = Real.log 4 := Real.log_four_eq.symm
   _ ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hx)
 have hlogProductOne :
   (1 : ℝ) ≤ Real.log ((x : ℝ) * q) := hlogOne.trans hlog
 have hlogSq : Real.log x ^ 2 ≤
   Real.log ((x : ℝ) * q) ^ 2 := by
  nlinarith
 let E : ℝ := zd0 x q T
 have hE : 0 ≤ E := by
  dsimp [E, zd0]
  positivity
 have hreciprocal :
   (x : ℝ) * Real.log x ^ 2 / U ≤ E := by
  calc
   (x : ℝ) * Real.log x ^ 2 / U ≤
     (x : ℝ) * Real.log x ^ 2 / T :=
    div_le_div_of_nonneg_left (by positivity) hTPos hU.1
   _ ≤ (x : ℝ) * Real.log ((x : ℝ) * q) ^ 2 / T :=
    div_le_div_of_nonneg_right
     (mul_le_mul_of_nonneg_left hlogSq hxPos.le) hTPos.le
   _ = E := by rfl
 have hstandalone : Real.log x ≤ E := by
  have hxT : (1 : ℝ) ≤ (x : ℝ) / T :=
   (le_div_iff₀ hTPos).2 (by simpa using hTx)
  have hlogLeSquare : Real.log x ≤
    Real.log ((x : ℝ) * q) ^ 2 := by
   nlinarith
  calc
   Real.log x ≤ Real.log ((x : ℝ) * q) ^ 2 := hlogLeSquare
   _ = 1 * Real.log ((x : ℝ) * q) ^ 2 := by ring
   _ ≤ ((x : ℝ) / T) *
     Real.log ((x : ℝ) * q) ^ 2 :=
    mul_le_mul_of_nonneg_right hxT (sq_nonneg _)
   _ = E := by
    dsimp [E, zd0]
    ring
 exact hrawBound.trans <| calc
  (P : ℝ) *
    ((x : ℝ) * Real.log x ^ 2 / U + Real.log x) ≤
    (P : ℝ) * (E + E) :=
   mul_le_mul_of_nonneg_left (add_le_add hreciprocal hstandalone)
    (by positivity)
  _ = ((2 * P : ℕ) : ℝ) * E := by
   push_cast
   ring
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Set
noncomputable section
theorem
  zha0 :
  ∃ K : ℕ, 1 ≤ K ∧
   ∀ (q : ℕ) [NeZero q]
    (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
     ∀ T : ℝ, 2 ≤ T →
      ∀ x : ℕ, 4 ≤ x → T ≤ (x : ℝ) →
       ‖zf0 x q chi -
         zg0 chi (x : ℝ) T‖ ≤
        (K : ℝ) *
         zd0 (x : ℝ) q T := by
 obtain ⟨A, hA, C, hC, hcontour⟩ :=
  zfT0
 obtain ⟨P, hP, hperron⟩ :=
  zgZ0
 let K : ℕ := P + 1700 * A * C
 refine ⟨K, by dsimp [K]; omega, ?_⟩
 intro q _ chi hchi T hT
 obtain ⟨U, hU, _, hcontourU⟩ := hcontour q chi hchi T hT
 intro x hx hTx
 have hperronU := hperron q chi x T U hx hT hTx hU
 have hcontourX := hcontourU (x : ℝ) hTx
 let E : ℝ := zd0 (x : ℝ) q T
 calc
  ‖zf0 x q chi -
     zg0 chi (x : ℝ) T‖ =
    ‖(zf0 x q chi -
      zD0 chi (x : ℝ) U) +
     (zD0 chi (x : ℝ) U -
      zg0 chi (x : ℝ) T)‖ := by
   congr 1
   ring
  _ ≤ ‖zf0 x q chi -
      zD0 chi (x : ℝ) U‖ +
     ‖zD0 chi (x : ℝ) U -
      zg0 chi (x : ℝ) T‖ :=
   norm_add_le _ _
  _ ≤ (P : ℝ) * E + 1700 * (A : ℝ) * C * E :=
   add_le_add hperronU hcontourX
  _ = (K : ℝ) *
    zd0 (x : ℝ) q T := by
   dsimp [K, E]
   push_cast
   ring
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable def zbi0
  (x q r : ℕ) (χ : DirichletCharacter ℂ r) : ℂ :=
 ∑ n ∈ Finset.Icc 1 x with Nat.Coprime n q,
  χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
lemma zhb0
  {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ}
  (hn : Nat.Coprime n q) :
  χ n = χ.primitiveCharacter n := by
 have hi : IsCoprime (n : ℤ) (q : ℤ) :=
  Nat.isCoprime_iff_coprime.mpr hn
 have h := χ.primitiveCharacter_apply_of_isCoprime hi
 simpa using h.symm
lemma zcV0
  (x q r : ℕ) (χ : DirichletCharacter ℂ r) :
  zf0 x r χ =
   zbi0 x q r χ +
    ∑ n ∈ Finset.Icc 1 x with ¬Nat.Coprime n q,
     χ n * (ArithmeticFunction.vonMangoldt n : ℂ) := by
 rw [zf0, zbi0]
 exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
lemma zhc0
  (x q : ℕ) (χ : DirichletCharacter ℂ q) :
  (∑ n ∈ Finset.Icc 1 x with ¬Nat.Coprime n q,
   χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) = 0 := by
 apply Finset.sum_eq_zero
 intro n hn
 have hn_not_coprime : ¬Nat.Coprime n q := (Finset.mem_filter.mp hn).2
 have hn_nonunit : ¬IsUnit (n : ZMod q) := by
  rw [ZMod.isUnit_iff_coprime]
  exact hn_not_coprime
 rw [MulChar.map_nonunit χ hn_nonunit, zero_mul]
lemma zhd0
  (x q : ℕ) (χ : DirichletCharacter ℂ q) :
  zf0 x q χ = zbi0 x q q χ := by
 rw [zcV0,
  zhc0, add_zero]
lemma zhe0
  {x q : ℕ} (χ : DirichletCharacter ℂ q) :
  zbi0 x q q χ =
   zbi0 x q χ.conductor χ.primitiveCharacter := by
 unfold zbi0
 apply Finset.sum_congr rfl
 intro n hn
 have hn_coprime : Nat.Coprime n q := (Finset.mem_filter.mp hn).2
 rw [zhb0 χ hn_coprime]
lemma zhf0
  (x q : ℕ) (χ : DirichletCharacter ℂ q) :
  zf0 x χ.conductor χ.primitiveCharacter =
   zf0 x q χ +
    ∑ n ∈ Finset.Icc 1 x with ¬Nat.Coprime n q,
     χ.primitiveCharacter n *
      (ArithmeticFunction.vonMangoldt n : ℂ) := by
 rw [zcV0]
 rw [← zhe0 χ]
 rw [← zhd0]
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable def zX0
  (x q r : ℕ) (χ : DirichletCharacter ℂ r) : ℂ :=
 ∑ n ∈ Finset.Icc 1 x with IsPrimePow n ∧ ¬Nat.Coprime n q,
  χ n * (Real.log (n.minFac : ℝ) : ℂ)
lemma zhg0
  (x q r : ℕ) (χ : DirichletCharacter ℂ r) :
  (∑ n ∈ Finset.Icc 1 x with ¬Nat.Coprime n q,
   χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) =
   zX0 x q r χ := by
 unfold zX0
 rw [Finset.sum_filter, Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro n hn
 by_cases hpp : IsPrimePow n
 ·simp only [ArithmeticFunction.vonMangoldt_apply, if_pos hpp]
  by_cases hcop : Nat.Coprime n q
  ·simp [hcop, hpp]
  ·simp [hcop, hpp]
 ·simp only [ArithmeticFunction.vonMangoldt_apply, if_neg hpp]
  simp [hpp]
lemma zcW0
  {n q : ℕ} (hn : IsPrimePow n) (hnot : ¬Nat.Coprime n q) :
  n.minFac ∣ q := by
 obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
 have hnotp : ¬Nat.Coprime p q := by
  intro hcp
  apply hnot
  exact (Nat.coprime_pow_left_iff hk p q).2 hcp
 have hpdvd : p ∣ q := by
  by_contra hpdvd
  exact hnotp (hp.coprime_iff_not_dvd.mpr hpdvd)
 rw [hp.pow_minFac hk.ne']
 exact hpdvd
lemma zhh0
  {n q : ℕ} (hn : IsPrimePow n) :
  ¬Nat.Coprime n q ↔ n.minFac ∣ q := by
 constructor
 ·exact zcW0 hn
 ·intro hdiv hcop
  have hmin_coprime : Nat.Coprime n.minFac q :=
   hcop.coprime_dvd_left (Nat.minFac_dvd n)
  exact (Nat.minFac_prime hn.ne_one).coprime_iff_not_dvd.mp hmin_coprime hdiv
lemma zhi0
  (x q : ℕ) (χ : DirichletCharacter ℂ q) :
  zf0 x χ.conductor χ.primitiveCharacter =
   zf0 x q χ +
    zX0 x q χ.conductor χ.primitiveCharacter := by
 rw [zhf0]
 rw [zhg0]
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable def zbj0 (x q : ℕ) : ℝ :=
 ∑ n ∈ Finset.Icc 1 x with IsPrimePow n ∧ ¬Nat.Coprime n q,
  Real.log (n.minFac : ℝ)
def zbw0 (x q : ℕ) : Finset (ℕ × ℕ) :=
 (q.primeFactors ×ˢ Finset.Icc 1 x).filter fun pk => pk.1 ^ pk.2 ≤ x
lemma zhj0
  {x q : ℕ} (hq : q ≠ 0) :
  zbj0 x q =
   ∑ pk ∈ zbw0 x q,
    Real.log (pk.1 : ℝ) := by
 rw [zbj0, zbw0]
 apply Finset.sum_bij
   (fun n _ => (n.minFac, n.factorization n.minFac))
 ·intro n hn
  rcases Finset.mem_filter.mp hn with ⟨hnx, hpp, hncop⟩
  have hnx_bounds : 1 ≤ n ∧ n ≤ x := Finset.mem_Icc.mp hnx
  have hp : Nat.Prime n.minFac := Nat.minFac_prime hpp.ne_one
  have hk : 0 < n.factorization n.minFac := by
   rw [pos_iff_ne_zero]
   intro hkzero
   apply hpp.ne_one
   simpa [hkzero] using hpp.minFac_pow_factorization_eq.symm
  have hpow := hpp.minFac_pow_factorization_eq
  rw [Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨Nat.mem_primeFactors.mpr
    ⟨hp, zcW0 hpp hncop, hq⟩,
   Finset.mem_Icc.mpr
    ⟨hk, (Nat.lt_pow_self hp.one_lt).le.trans
     (hpow.trans_le hnx_bounds.2)⟩⟩,
   hpow.trans_le hnx_bounds.2⟩
 ·intro n₁ hn₁ n₂ hn₂ hpair
  have hpp₁ : IsPrimePow n₁ := (Finset.mem_filter.mp hn₁).2.1
  have hpp₂ : IsPrimePow n₂ := (Finset.mem_filter.mp hn₂).2.1
  have hpow₁ := hpp₁.minFac_pow_factorization_eq
  have hpow₂ := hpp₂.minFac_pow_factorization_eq
  calc
   n₁ = n₁.minFac ^ n₁.factorization n₁.minFac := hpow₁.symm
   _ = n₂.minFac ^ n₂.factorization n₂.minFac :=
    congrArg (fun z : ℕ × ℕ => z.1 ^ z.2) hpair
   _ = n₂ := hpow₂
 ·rintro ⟨p, k⟩ hpk
  rcases Finset.mem_filter.mp hpk with ⟨hprod, hpow⟩
  rcases Finset.mem_product.mp hprod with ⟨hpq, hkx⟩
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpq
  have hpdvd : p ∣ q := Nat.dvd_of_mem_primeFactors hpq
  have hk : 0 < k := (Finset.mem_Icc.mp hkx).1
  have hpp : IsPrimePow (p ^ k) :=
   (isPrimePow_nat_iff (p ^ k)).mpr ⟨p, k, hp, hk, rfl⟩
  have hncop : ¬Nat.Coprime (p ^ k) q := by
   rw [zhh0 hpp,
    hp.pow_minFac hk.ne']
   exact hpdvd
  have hone : 1 ≤ p ^ k := one_le_pow₀ hp.one_le
  have hnmem : p ^ k ∈
    (Finset.Icc 1 x).filter
     (fun n => IsPrimePow n ∧ ¬Nat.Coprime n q) :=
   Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hone, hpow⟩, hpp, hncop⟩
  refine ⟨p ^ k, hnmem, ?_⟩
  simp [hp.pow_minFac hk.ne', hp.factorization_pow]
 ·intro n hn
  rfl
lemma zhk0
  {x p : ℕ} (hx : 2 ≤ x) (hp : Nat.Prime p) :
  (∑ k ∈ Finset.Icc 1 x with p ^ k ≤ x,
   Real.log (p : ℝ)) ≤ Real.log (x : ℝ) := by
 have hx0 : x ≠ 0 := by omega
 have hfilter :
   (Finset.Icc 1 x).filter (fun k => p ^ k ≤ x) =
    Finset.Icc 1 (p.log x) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  ·rintro ⟨⟨hk1, _⟩, hpow⟩
   exact ⟨hk1, Nat.le_log_of_pow_le hp.one_lt hpow⟩
  ·rintro ⟨hk1, hklog⟩
   have hpow : p ^ k ≤ x :=
    (Nat.le_log_iff_pow_le hp.one_lt hx0).mp hklog
   have hkx : k ≤ x :=
    (Nat.lt_pow_self hp.one_lt).le.trans hpow
   exact ⟨⟨hk1, hkx⟩, hpow⟩
 rw [hfilter]
 simp only [Finset.sum_const, nsmul_eq_mul]
 have hlogp : 0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast hp.one_lt)
 have hnatlog : (p.log x : ℝ) ≤ Real.log (x : ℝ) / Real.log (p : ℝ) := by
  simpa [Real.logb] using Real.natLog_le_logb x p
 have hmul := mul_le_mul_of_nonneg_right hnatlog hlogp.le
 field_simp [hlogp.ne'] at hmul
 simpa [Nat.cast_ofNat] using hmul
lemma zhl0
  {x q : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q) :
  zbj0 x q ≤
   Real.log (x : ℝ) * (q.primeFactors.card : ℝ) := by
 have hq0 : q ≠ 0 := by omega
 rw [zhj0 hq0]
 calc
  (∑ pk ∈ zbw0 x q,
    Real.log (pk.1 : ℝ)) =
    ∑ p ∈ q.primeFactors,
     ∑ k ∈ Finset.Icc 1 x with p ^ k ≤ x,
      Real.log (p : ℝ) := by
   simp only [zbw0, Finset.sum_filter,
    Finset.sum_product]
  _ ≤ ∑ p ∈ q.primeFactors, Real.log (x : ℝ) := by
   apply Finset.sum_le_sum
   intro p hpq
   exact zhk0 hx
    (Nat.prime_of_mem_primeFactors hpq)
  _ = Real.log (x : ℝ) * (q.primeFactors.card : ℝ) := by
   simp [Finset.sum_const, mul_comm]
lemma zhm0
  {q : ℕ} (hq : 1 ≤ q) :
  (q.primeFactors.card : ℝ) ≤ 2 * Real.log (q : ℝ) := by
 have hq0 : q ≠ 0 := by omega
 have htwo_prod : 2 ^ q.primeFactors.card ≤
   ∏ p ∈ q.primeFactors, p := by
  apply Finset.pow_card_le_prod
  intro p hpq
  exact (Nat.prime_of_mem_primeFactors hpq).two_le
 have hprod_q : (∏ p ∈ q.primeFactors, p) ≤ q :=
  Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
 have hpow_q : 2 ^ q.primeFactors.card ≤ q := htwo_prod.trans hprod_q
 have hlog_le : Real.log ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤
   Real.log (q : ℝ) := by
  apply Real.log_le_log
  ·positivity
  ·exact_mod_cast hpow_q
 rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog_le
 have hhalf_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at h ⊢
  exact h
 have hcard_half : (q.primeFactors.card : ℝ) * (1 / 2) ≤
   (q.primeFactors.card : ℝ) * Real.log 2 :=
  mul_le_mul_of_nonneg_left hhalf_log_two (by positivity)
 nlinarith
lemma zhn0
  (x q r : ℕ) (χ : DirichletCharacter ℂ r) :
  ‖zX0 x q r χ‖ ≤
   zbj0 x q := by
 unfold zX0 zbj0
 calc
  ‖∑ n ∈ Finset.Icc 1 x with IsPrimePow n ∧ ¬Nat.Coprime n q,
    χ n * (Real.log (n.minFac : ℝ) : ℂ)‖ ≤
    ∑ n ∈ Finset.Icc 1 x with IsPrimePow n ∧ ¬Nat.Coprime n q,
     ‖χ n * (Real.log (n.minFac : ℝ) : ℂ)‖ := by
   apply norm_sum_le
  _ ≤ ∑ n ∈ Finset.Icc 1 x with IsPrimePow n ∧ ¬Nat.Coprime n q,
    Real.log (n.minFac : ℝ) := by
   apply Finset.sum_le_sum
   intro n hn
   rw [norm_mul]
   have hχ : ‖χ (n : ZMod r)‖ ≤ 1 :=
    DirichletCharacter.norm_le_one χ (n : ZMod r)
   have hlog : 0 ≤ Real.log (n.minFac : ℝ) :=
    Real.log_natCast_nonneg _
   have hnormlog : ‖(Real.log (n.minFac : ℝ) : ℂ)‖ =
     Real.log (n.minFac : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
   rw [hnormlog]
   simpa using (mul_le_mul_of_nonneg_right hχ hlog)
lemma zho0
  {x q r : ℕ} (χ : DirichletCharacter ℂ r)
  (hx : 2 ≤ x) (hq : 1 ≤ q) :
  ‖zX0 x q r χ‖ ≤
   (Real.log ((q * x : ℕ) : ℝ)) ^ 2 := by
 have hlogx : 0 ≤ Real.log (x : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
 have hcard := zhm0 hq
 have hcard_mul :
   Real.log (x : ℝ) * (q.primeFactors.card : ℝ) ≤
    Real.log (x : ℝ) * (2 * Real.log (q : ℝ)) :=
  mul_le_mul_of_nonneg_left hcard hlogx
 have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
 have hx0 : (x : ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
 calc
  ‖zX0 x q r χ‖ ≤
    zbj0 x q :=
   zhn0 x q r χ
  _ ≤ Real.log (x : ℝ) * (q.primeFactors.card : ℝ) :=
   zhl0 hx hq
  _ ≤ Real.log (x : ℝ) * (2 * Real.log (q : ℝ)) := hcard_mul
  _ ≤ (Real.log (q : ℝ) + Real.log (x : ℝ)) ^ 2 := by
   nlinarith [sq_nonneg (Real.log (q : ℝ) - Real.log (x : ℝ))]
  _ = (Real.log ((q * x : ℕ) : ℝ)) ^ 2 := by
   rw [Nat.cast_mul, Real.log_mul hq0 hx0]
lemma zhp0
  {x q : ℕ} (χ : DirichletCharacter ℂ q)
  (hx : 2 ≤ x) (hq : 1 ≤ q) :
  ‖zf0 x χ.conductor χ.primitiveCharacter -
    zf0 x q χ‖ ≤
   (Real.log ((q * x : ℕ) : ℝ)) ^ 2 := by
 rw [zhi0]
 simpa using
  zho0 χ.primitiveCharacter hx hq
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex
noncomputable section
private local instance conductorNeZero_m89
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) :
  NeZero chi.conductor :=
 ⟨chi.conductor_ne_zero⟩
lemma zhq0
  {q : ℕ} [NeZero q]
  (chi : DirichletCharacter ℂ q) (x T : ℝ) :
  zg0 chi x T =
   zg0
    chi.primitiveCharacter x T := by
 classical
 have hprincipal : chi = 1 ↔ chi.primitiveCharacter = 1 := by
  constructor
  ·intro hchi
   subst chi
   exact DirichletCharacter.primitiveCharacter_one
  ·intro hprimitive
   rw [← chi.changeLevel_primitiveCharacter]
   exact (DirichletCharacter.changeLevel_eq_one_iff
    chi.conductor_dvd_level).2 hprimitive
 rw [zg0,
  zg0,
  zeU0 chi x T]
 congr 1
 convert if_congr hprincipal rfl rfl
theorem
  exists_nat_norm_twistedChebyshevSum_sub_dirichletExplicitFormulaMainZeroTerms_le :
  ∃ K : ℕ, 1 ≤ K ∧
   ∀ (q : ℕ) [NeZero q]
    (chi : DirichletCharacter ℂ q),
     ∀ T : ℝ, 2 ≤ T →
      ∀ x : ℕ, 4 ≤ x → T ≤ (x : ℝ) →
       ‖zf0 x q chi -
         zg0 chi (x : ℝ) T‖ ≤
        (K : ℝ) *
         zd0 (x : ℝ) q T := by
 obtain ⟨P, hP, hprimitive⟩ :=
  zha0
 let K : ℕ := P + 1
 refine ⟨K, by dsimp [K]; omega, ?_⟩
 intro q _ chi T hT x hx hTx
 have hTpos : 0 < T := zero_lt_two.trans_le hT
 have hxposNat : 0 < x := by omega
 have hxpos : (0 : ℝ) < x := by exact_mod_cast hxposNat
 have hxone : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
 have hqoneNat : 1 ≤ q := NeZero.pos q
 have hqone : (1 : ℝ) ≤ q := by exact_mod_cast hqoneNat
 have hdposNat : 0 < chi.conductor :=
  Nat.pos_of_ne_zero chi.conductor_ne_zero
 have hdone : (1 : ℝ) ≤ chi.conductor := by
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr chi.conductor_ne_zero)
 have hdqNat : chi.conductor ≤ q :=
  Nat.le_of_dvd (NeZero.pos q) chi.conductor_dvd_level
 have hdq : (chi.conductor : ℝ) ≤ q := by exact_mod_cast hdqNat
 have hproduct :
   (x : ℝ) * chi.conductor ≤ (x : ℝ) * q :=
  mul_le_mul_of_nonneg_left hdq hxpos.le
 have hlogProduct :
   Real.log ((x : ℝ) * chi.conductor) ≤
    Real.log ((x : ℝ) * q) :=
  Real.log_le_log
   (mul_pos hxpos (by exact_mod_cast hdposNat)) hproduct
 have hlogConductor :
   0 ≤ Real.log ((x : ℝ) * chi.conductor) :=
  Real.log_nonneg (one_le_mul_of_one_le_of_one_le hxone hdone)
 have hlogLevel : 0 ≤ Real.log ((x : ℝ) * q) :=
  Real.log_nonneg (one_le_mul_of_one_le_of_one_le hxone hqone)
 have hlogSquare :
   Real.log ((x : ℝ) * chi.conductor) ^ 2 ≤
    Real.log ((x : ℝ) * q) ^ 2 :=
  (sq_le_sq₀ hlogConductor hlogLevel).2 hlogProduct
 have hscale :
   zd0 (x : ℝ) chi.conductor T ≤
    zd0 (x : ℝ) q T := by
  rw [zd0,
   zd0]
  apply (div_le_div_iff_of_pos_right hTpos).2
  exact mul_le_mul_of_nonneg_left hlogSquare hxpos.le
 have hxdiv : (1 : ℝ) ≤ (x : ℝ) / T :=
  (le_div_iff₀ hTpos).2 (by simpa using hTx)
 have hcorrectionScale :
   Real.log ((q * x : ℕ) : ℝ) ^ 2 ≤
    zd0 (x : ℝ) q T := by
  calc
   Real.log ((q * x : ℕ) : ℝ) ^ 2 =
     Real.log ((x : ℝ) * q) ^ 2 := by
    rw [Nat.cast_mul, mul_comm]
   _ ≤ Real.log ((x : ℝ) * q) ^ 2 * ((x : ℝ) / T) := by
    simpa only [mul_one] using
     mul_le_mul_of_nonneg_left hxdiv
      (sq_nonneg (Real.log ((x : ℝ) * q)))
   _ = zd0 (x : ℝ) q T := by
    rw [zd0]
    ring
 have hcorrection :
   ‖zf0 x q chi -
     zf0 x chi.conductor chi.primitiveCharacter‖ ≤
    Real.log ((q * x : ℕ) : ℝ) ^ 2 := by
  simpa only [norm_sub_rev] using
   zhp0
    (x := x) chi (by omega) hqoneNat
 have hprimitiveBound :=
  hprimitive chi.conductor chi.primitiveCharacter
   chi.primitiveCharacter_isPrimitive T hT x hx hTx
 have hmain :=
  zhq0
   chi (x : ℝ) T
 calc
  ‖zf0 x q chi -
     zg0 chi (x : ℝ) T‖ =
    ‖(zf0 x q chi -
      zf0 x chi.conductor chi.primitiveCharacter) +
     (zf0 x chi.conductor chi.primitiveCharacter -
      zg0
       chi.primitiveCharacter (x : ℝ) T)‖ := by
   rw [hmain]
   congr 1
   ring
  _ ≤ ‖zf0 x q chi -
      zf0 x chi.conductor chi.primitiveCharacter‖ +
     ‖zf0 x chi.conductor chi.primitiveCharacter -
      zg0
       chi.primitiveCharacter (x : ℝ) T‖ :=
   norm_add_le _ _
  _ ≤ Real.log ((q * x : ℕ) : ℝ) ^ 2 +
     (P : ℝ) *
      zd0
       (x : ℝ) chi.conductor T :=
   add_le_add hcorrection hprimitiveBound
  _ ≤ zd0 (x : ℝ) q T +
     (P : ℝ) * zd0 (x : ℝ) q T :=
   add_le_add hcorrectionScale
    (mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg P))
  _ = (K : ℝ) *
    zd0 (x : ℝ) q T := by
   dsimp [K]
   push_cast
   ring
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex Set
open scoped BigOperators
noncomputable section
private local instance conductorNeZero_m90
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) :
  NeZero chi.conductor :=
 ⟨chi.conductor_ne_zero⟩
end
end BoundedGaps.Maynard
end
section
noncomputable section
open Complex MeasureTheory
namespace BoundedGaps.Maynard
private lemma cpow_div_of_pos_m91
  {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
  ((x / y : ℝ) : ℂ) ^ s = (x : ℂ) ^ s / (y : ℂ) ^ s := by
 rw [Complex.cpow_def_of_ne_zero
   (Complex.ofReal_ne_zero.mpr (div_ne_zero hx.ne' hy.ne')),
  Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
  Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
  ← Complex.exp_sub]
 congr 1
 rw [← sub_mul]
 congr 1
 rw [← Complex.ofReal_log (div_nonneg hx.le hy.le),
  Real.log_div hx.ne' hy.ne', Complex.ofReal_sub,
  Complex.ofReal_log hx.le, Complex.ofReal_log hy.le]
end BoundedGaps.Maynard
end
end
section
noncomputable section
open Complex Set MeasureTheory Filter
open scoped ContDiff Topology
namespace BoundedGaps.Maynard
private noncomputable def zhr0 : ContDiffBump (1 / 2 : ℝ) :=
 ⟨1 / 2, 3 / 2, by norm_num, by norm_num⟩
noncomputable def zcX0 : ℝ → ℝ := zhr0
private noncomputable def zhs0 : ℝ → ℂ :=
 fun y => zcX0 y
noncomputable def zht0 (s : ℂ) : ℂ :=
 mellin zhs0 s
noncomputable def zhu0 : ℝ → ℂ :=
 fun y => ((deriv zcX0) y : ℂ)
noncomputable def zhv0 (s : ℂ) : ℂ :=
 mellin zhu0 (s + 1)
noncomputable def zhw0 (s : ℂ) : ℂ :=
 -zhv0 s / s
structure zhD0 where
 Phi : ℂ → ℂ
 zhE0 : ∀ {s : ℂ}, 0 < s.re → Phi s = zht0 s
 zhF0 : ∀ s, Phi s = zhw0 s
 meromorphic : MeromorphicOn Phi Set.univ
 zhG0 : ∀ {s : ℂ}, s ≠ 0 → AnalyticAt ℂ Phi s
 residue_one : Tendsto (fun s => s * Phi s) (𝓝[≠] 0) (𝓝 1)
 zhH0 : ∀ (A : ℕ), 1 ≤ A →
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
   ‖Phi ((-1 : ℂ) + t * I)‖ ≤ C / (1 + |t|) ^ A
end BoundedGaps.Maynard
end
end
section
namespace BoundedGaps.Maynard
open Complex MeasureTheory Set
open scoped Interval
noncomputable section
private lemma continuous_horizontal_principal_part_m93
  (c p : ℂ) (y : ℝ) (hy : y ≠ p.im) :
  Continuous (fun t : ℝ => c / ((t : ℂ) + y * I - p)) := by
 apply Continuous.div continuous_const
  ((continuous_ofReal.add (continuous_const.mul continuous_const)).sub
   continuous_const)
 intro t
 apply sub_ne_zero.mpr
 intro h
 apply hy
 simpa using congrArg Complex.im h
private lemma continuous_vertical_principal_part_m93
  (c p : ℂ) (x : ℝ) (hx : x ≠ p.re) :
  Continuous (fun t : ℝ => c / ((x : ℂ) + t * I - p)) := by
 apply Continuous.div continuous_const
  ((continuous_const.add (continuous_ofReal.mul continuous_const)).sub
   continuous_const)
 intro t
 apply sub_ne_zero.mpr
 intro h
 apply hx
 simpa using congrArg Complex.re h
end
end BoundedGaps.Maynard
end
section
noncomputable section
open Complex Set
namespace BoundedGaps.Maynard
structure zhI0 where
 modulus : ℕ
 modulus_gt_one : 1 < modulus
 character : DirichletCharacter ℂ modulus
 isPrimitive : character.IsPrimitive
 ne_one : character ≠ 1
 sq_eq_one : character ^ 2 = 1
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open scoped BigOperators
local instance propDecidable (p : Prop) : Decidable p := Classical.propDecidable p
end BoundedGaps.Maynard
end
end
section
namespace BoundedGaps.Maynard
open MeasureTheory Set
open scoped BigOperators
noncomputable section
variable {k : ℕ}
def zcY0 (k : ℕ) (m : Fin k) := {i : Fin k // i ≠ m}
instance zcY0.fintype (k : ℕ) (m : Fin k) :
  Fintype (zcY0 k m) :=
 by
  classical
  exact Fintype.subtype (Finset.univ.filter (fun i => i ≠ m)) (by simp)
end
end BoundedGaps.Maynard
end
section
namespace Erdos964
def L (a : ℕ) (x : ℕ) : ℕ := a * x + 1
end Erdos964
end

end

theorem OMA.solution : OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H1_R1.H2
  intro h0
  haveI : K_CIS := ⟨h0⟩
  have h := BoundedGaps.Maynard.exists_nat_norm_twistedChebyshevSum_sub_dirichletExplicitFormulaMainZeroTerms_le
  unfold BoundedGaps.Maynard.zf0 BoundedGaps.Maynard.zg0 BoundedGaps.Maynard.zd0 BoundedGaps.Maynard.zh0 BoundedGaps.Maynard.zC0 BoundedGaps.Maynard.zb0 BoundedGaps.Maynard.zy0 BoundedGaps.Maynard.zK0 BoundedGaps.Maynard.zI0 at h
  convert h using 30
