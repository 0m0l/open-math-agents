import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Conditional zero-free estimates for complex Dirichlet L-functions. -/
-- Credit: @ZJU-LAPUTA
-- Adapted Apache-2.0 Lean material from Bombieri-Vinogradov in Lean 0.1.4,
-- PrimeNumberTheoremAnd, and Robin1984. The common inputs are explicit premises.
namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
def psiCharacterSum (y q : Nat) (chi : DirichletCharacter Complex q) : Complex :=
  ∑ n ∈ Icc 1 y,
    (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod q)
end BombieriVinogradov.VaughanMeanValue
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
noncomputable def symmetricCompletedLFunction {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  (N : ℂ) ^ (s / 2) * chi.completedLFunction s
theorem differentiable_symmetricCompletedLFunction {N : ℕ} [NeZero N]
    {chi : DirichletCharacter ℂ N} (hchi : Ne chi 1) :
    Differentiable ℂ (symmetricCompletedLFunction chi) := by
  have hN : Ne (N : ℂ) 0 := by exact_mod_cast NeZero.ne N
  have hpower : Differentiable ℂ (fun s : ℂ ↦ (N : ℂ) ^ (s / 2)) :=
    (differentiable_id.div_const 2).const_cpow (.inl hN)
  exact hpower.mul (chi.differentiable_completedLFunction hchi)
end BombieriVinogradov.SiegelWalfisz
end
section
section
open Filter Topology Set
namespace MeromorphicOn
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {U K : Set 𝕜} {z : 𝕜}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
lemma divisor_support_inter_compact_finite (f : 𝕜 → E) {U K : Set 𝕜}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    (K ∩ (MeromorphicOn.divisor f U).support).Finite := by
  classical
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have hloc :
      ∀ x ∈ K, ∃ V : Set 𝕜, V ∈ 𝓝 x ∧ Set.Finite (V ∩ D.support) := by
    intro x hxK
    rcases D.supportLocallyFiniteWithinDomain x (hKU hxK) with ⟨V, hV, hfin⟩
    exact ⟨V, hV, hfin⟩
  choose V hVnhds hVfin using hloc
  rcases hK.elim_nhds_subcover' (U := fun x hx => V x hx) (hU := fun x hx => hVnhds x hx) with
    ⟨t, ht⟩
  have hsub :
      K ∩ D.support ⊆ ⋃ x ∈ t, (V (x : 𝕜) x.2 ∩ D.support) := by
    intro y hy
    rcases hy with ⟨hyK, hyS⟩
    have hycov : y ∈ ⋃ x ∈ t, V (x : 𝕜) x.2 := ht hyK
    rcases Set.mem_iUnion.1 hycov with ⟨x, hycov'⟩
    rcases Set.mem_iUnion.1 hycov' with ⟨hxT, hyV⟩
    refine Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ?_⟩
    exact ⟨hxT, ⟨hyV, hyS⟩⟩
  have hfinU : Set.Finite (⋃ x ∈ t, (V (x : 𝕜) x.2 ∩ D.support)) := by
    classical
    refine (t.finite_toSet).biUnion ?_
    intro x hx
    simpa using (hVfin (x : 𝕜) x.2)
  exact hfinU.subset hsub
end MeromorphicOn
end
end
section
section
open Set
namespace Complex.Hadamard
def divisorZeroIndex (f : ℂ → ℂ) (U : Set ℂ) : Type :=
  Σ z : ℂ, Fin (Int.toNat (MeromorphicOn.divisor f U z))
abbrev divisorZeroIndex₀ (f : ℂ → ℂ) (U : Set ℂ) : Type :=
  {p : divisorZeroIndex f U // p.1 ≠ 0}
abbrev divisorZeroIndex₀_val {f : ℂ → ℂ} {U : Set ℂ} (p : divisorZeroIndex₀ f U) : ℂ :=
  p.1.1
@[simp]
lemma divisorZeroIndex₀_val_ne_zero {f : ℂ → ℂ} {U : Set ℂ} (p : divisorZeroIndex₀ f U) :
    divisorZeroIndex₀_val p ≠ 0 := p.2
@[simp]
lemma divisorZeroIndex₀_val_mem_divisor_support {f : ℂ → ℂ} {U : Set ℂ}
    (p : divisorZeroIndex₀ f U) :
    MeromorphicOn.divisor f U (divisorZeroIndex₀_val p) ≠ 0 := by
  have hn :
      Int.toNat (MeromorphicOn.divisor f U (divisorZeroIndex₀_val p)) ≠ 0 := by
    intro h0
    have q0 : Fin 0 := by
      simpa [divisorZeroIndex₀_val, h0] using p.1.2
    exact Fin.elim0 q0
  intro hdiv
  have : Int.toNat (MeromorphicOn.divisor f U (divisorZeroIndex₀_val p)) = 0 := by
    simp [hdiv]
  exact hn this
end Complex.Hadamard
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
abbrev SymmetricCompletedZeroIndex
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N) :=
  Complex.Hadamard.divisorZeroIndex₀
    (symmetricCompletedLFunction chi) (Set.univ : Set Complex)
end BombieriVinogradov.SiegelWalfisz
end
section
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
lemma finite_divisorZeroIndex₀_subtype_norm_le {f : ℂ → ℂ} {U : Set ℂ} (B : ℝ)
    (hBU : Metric.closedBall (0 : ℂ) B ⊆ U) :
    Finite {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ B} := by
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have hK : IsCompact (Metric.closedBall (0 : ℂ) B) := isCompact_closedBall _ _
  have hpts0 : ((Metric.closedBall (0 : ℂ) B) ∩ D.support).Finite :=
    MeromorphicOn.divisor_support_inter_compact_finite (f := f) (U := U)
      (K := Metric.closedBall (0 : ℂ) B) hK hBU
  set pts : Set ℂ := ((Metric.closedBall (0 : ℂ) B) ∩ D.support) \ {0}
  have hpts : pts.Finite := hpts0.sdiff
  letI : Fintype pts := hpts.fintype
  let T : Type := Σ z : pts, Fin (Int.toNat (D z.1))
  haveI : Finite T := by infer_instance
  let F :
      {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ B} → T := fun p =>
    ⟨⟨divisorZeroIndex₀_val p.1, by
        have hball : divisorZeroIndex₀_val p.1 ∈ Metric.closedBall (0 : ℂ) B := by
          simpa [Metric.mem_closedBall, dist_zero_right] using p.2
        have hsupport : divisorZeroIndex₀_val p.1 ∈ D.support := by
          have hne_toNat :
              Int.toNat (MeromorphicOn.divisor f U (divisorZeroIndex₀_val p.1)) ≠ 0 := by
            intro h0
            have hpfin :
                Fin (Int.toNat (MeromorphicOn.divisor f U (divisorZeroIndex₀_val p.1))) := by
              simpa [D] using p.1.1.2
            have : Fin 0 := by simpa [h0] using hpfin
            exact Fin.elim0 this
          have hne_D : D (divisorZeroIndex₀_val p.1) ≠ 0 := by
            intro hD0
            apply hne_toNat
            simp [D, hD0]
          simp [D, Function.locallyFinsuppWithin.support, Function.support]
        have hne0 : divisorZeroIndex₀_val p.1 ≠ 0 := divisorZeroIndex₀_val_ne_zero p.1
        exact ⟨⟨hball, hsupport⟩, by simp [Set.mem_singleton_iff]⟩⟩,
      p.1.1.2⟩
  refine Finite.of_injective F ?_
  intro p q hpq
  apply Subtype.ext
  apply Subtype.ext
  have h' := (Sigma.mk.inj_iff.1 hpq)
  have hz : divisorZeroIndex₀_val p.1 = divisorZeroIndex₀_val q.1 := congrArg Subtype.val h'.1
  apply (Sigma.mk.inj_iff).2
  refine ⟨hz, ?_⟩
  exact h'.2
lemma divisorZeroIndex₀_norm_le_finite {f : ℂ → ℂ} {U : Set ℂ} (B : ℝ)
    (hBU : Metric.closedBall (0 : ℂ) B ⊆ U) :
    ({p : divisorZeroIndex₀ f U | ‖divisorZeroIndex₀_val p‖ ≤ B} : Set _).Finite := by
  let s : Set (divisorZeroIndex₀ f U) := {p | ‖divisorZeroIndex₀_val p‖ ≤ B}
  haveI : Finite (↥s) :=
    finite_divisorZeroIndex₀_subtype_norm_le (f := f) (U := U) B hBU
  exact Set.toFinite s
end Complex.Hadamard
end
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.SiegelWalfisz
def characterChebyshevSum {N : Nat} (x : Nat)
    (chi : DirichletCharacter Complex N) : Complex :=
  BombieriVinogradov.VaughanMeanValue.psiCharacterSum x N chi
def criticalStripZeroSet {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (T : Real) :
    Set (SymmetricCompletedZeroIndex chi) :=
  {p | 0 < (Complex.Hadamard.divisorZeroIndex₀_val p).re ∧
    (Complex.Hadamard.divisorZeroIndex₀_val p).re < 1 ∧
    |(Complex.Hadamard.divisorZeroIndex₀_val p).im| < T}
theorem criticalStripZeroSet_finite {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (T : Real) :
    (criticalStripZeroSet chi T).Finite := by
  apply (Complex.Hadamard.divisorZeroIndex₀_norm_le_finite
    (f := symmetricCompletedLFunction chi)
    (U := (Set.univ : Set Complex)) (B := |T| + 2) (by simp)).subset
  intro p hp
  rcases hp with ⟨hpRePos, hpReLt, hpIm⟩
  have hTPos : 0 < T := (abs_nonneg _).trans_lt hpIm
  have hpReAbs : |(Complex.Hadamard.divisorZeroIndex₀_val p).re| ≤ 1 := by
    rw [abs_of_pos hpRePos]
    exact hpReLt.le
  have hpImAbs : |(Complex.Hadamard.divisorZeroIndex₀_val p).im| ≤ |T| := by
    rw [abs_of_pos hTPos]
    exact hpIm.le
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
def criticalStripZeroTruncation {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (T : Real) :
    Finset (SymmetricCompletedZeroIndex chi) :=
  (criticalStripZeroSet_finite chi T).toFinset
@[simp]
theorem mem_criticalStripZeroTruncation_iff
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T : Real} {p : SymmetricCompletedZeroIndex chi} :
    p ∈ criticalStripZeroTruncation chi T ↔
      0 < (Complex.Hadamard.divisorZeroIndex₀_val p).re ∧
      (Complex.Hadamard.divisorZeroIndex₀_val p).re < 1 ∧
      |(Complex.Hadamard.divisorZeroIndex₀_val p).im| < T := by
  simp [criticalStripZeroTruncation, criticalStripZeroSet]
def IsExceptionalZero {N : Nat} [NeZero N]
    (c : Real) (chi : DirichletCharacter Complex N) (rho : Complex) : Prop :=
  chi.LFunction rho = 0 ∧ rho.im = 0 ∧ 0 < rho.re ∧ rho.re < 1 ∧
    1 - c / Real.log N < rho.re
def IsExceptionalZeroChoice {N : Nat} [NeZero N]
    (c : Real) (chi : DirichletCharacter Complex N) : Option Complex -> Prop
  | none => ¬ exists rho : Complex, IsExceptionalZero c chi rho
  | some rho => IsExceptionalZero c chi rho
def IsRetainedZero (exceptional : Option Complex) (rho : Complex) : Prop :=
  match exceptional with
  | none => True
  | some beta => rho ≠ beta ∧ rho ≠ 1 - beta
def truncatedCriticalZeroSum {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (x : Nat) (T : Real)
    (exceptional : Option Complex) : Complex := by
  classical
  exact ∑ p ∈ (criticalStripZeroTruncation chi T).filter fun p =>
        IsRetainedZero exceptional (Complex.Hadamard.divisorZeroIndex₀_val p),
      (x : Complex) ^ (Complex.Hadamard.divisorZeroIndex₀_val p) /
        Complex.Hadamard.divisorZeroIndex₀_val p
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
open Finset
namespace BombieriVinogradov.SiegelWalfisz
def retainedCriticalZeroIndices {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (T : Real)
    (exceptional : Option Complex) : Finset (SymmetricCompletedZeroIndex chi) := by
  classical
  exact (criticalStripZeroTruncation chi T).filter fun p =>
    IsRetainedZero exceptional (Complex.Hadamard.divisorZeroIndex₀_val p)
def retainedCriticalZeroValues {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (T : Real)
    (exceptional : Option Complex) : Finset Complex := by
  classical
  exact (retainedCriticalZeroIndices chi T exceptional).image
    Complex.Hadamard.divisorZeroIndex₀_val
@[simp]
theorem mem_retainedCriticalZeroIndices_iff
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T : Real} {exceptional : Option Complex}
    {p : SymmetricCompletedZeroIndex chi} :
    p ∈ retainedCriticalZeroIndices chi T exceptional ↔
      p ∈ criticalStripZeroTruncation chi T ∧
        IsRetainedZero exceptional (Complex.Hadamard.divisorZeroIndex₀_val p) := by
  simp [retainedCriticalZeroIndices]
theorem ne_zero_of_mem_retainedCriticalZeroValues
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T : Real} {exceptional : Option Complex} {rho : Complex}
    (hrho : rho ∈ retainedCriticalZeroValues chi T exceptional) : Ne rho 0 := by
  classical
  have hWitness := Finset.mem_image.mp hrho
  let p := hWitness.choose
  have hpValue : Complex.Hadamard.divisorZeroIndex₀_val p = rho :=
    hWitness.choose_spec.2
  intro hrhoZero
  exact Complex.Hadamard.divisorZeroIndex₀_val_ne_zero p
    (hpValue.trans hrhoZero)
theorem truncatedCriticalZeroSum_eq_sum_retainedCriticalZeroIndices
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (T : Real) (exceptional : Option Complex) :
    truncatedCriticalZeroSum chi x T exceptional =
      ∑ p ∈ retainedCriticalZeroIndices chi T exceptional,
        (x : Complex) ^ (Complex.Hadamard.divisorZeroIndex₀_val p) /
          Complex.Hadamard.divisorZeroIndex₀_val p := by
  rfl
end BombieriVinogradov.SiegelWalfisz
end
end
section
namespace BombieriVinogradov
theorem DirichletCharacter.inv_ne_one_of_ne_one
    {N : Nat} {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) : chi⁻¹ ≠ 1 := by
  intro hInverse
  apply hchi
  calc
    chi = (chi⁻¹)⁻¹ := by simp
    _ = (1 : DirichletCharacter Complex N)⁻¹ := congrArg Inv.inv hInverse
    _ = 1 := by simp
end BombieriVinogradov
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem Complex.differentiableAt_Gammaℝ_of_re_pos
    {s : Complex} (hs : 0 < s.re) :
    DifferentiableAt Complex Complex.Gammaℝ s := by
  unfold Complex.Gammaℝ
  apply DifferentiableAt.mul
  · exact ((differentiable_id.neg.div_const 2).const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt
  · apply (Complex.differentiableAt_Gamma (s / 2) ?_).comp s
      ((differentiable_id.div_const (2 : Complex)).differentiableAt)
    intro m hPole
    have hPositive : 0 < (s / 2).re := by
      rw [Complex.div_ofNat_re]
      exact div_pos hs (by norm_num)
    have hNonpositive : (s / 2).re ≤ 0 := by
      rw [hPole]
      simp
    linarith
theorem DirichletCharacter.gammaFactor_ne_zero_of_re_pos
    {N : Nat} (chi : DirichletCharacter Complex N) {s : Complex}
    (hs : 0 < s.re) : chi.gammaFactor s ≠ 0 := by
  rcases chi.even_or_odd with hEven | hOdd
  · rw [hEven.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [hOdd.gammaFactor_def]
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp
    linarith
theorem DirichletCharacter.differentiableAt_gammaFactor_of_re_pos
    {N : Nat} (chi : DirichletCharacter Complex N) {s : Complex}
    (hs : 0 < s.re) : DifferentiableAt Complex chi.gammaFactor s := by
  rcases chi.even_or_odd with hEven | hOdd
  · have hFunction : chi.gammaFactor = Complex.Gammaℝ := by
      funext z
      exact hEven.gammaFactor_def z
    rw [hFunction]
    exact Complex.differentiableAt_Gammaℝ_of_re_pos hs
  · have hFunction : chi.gammaFactor = fun z => Complex.Gammaℝ (z + 1) := by
      funext z
      exact hOdd.gammaFactor_def z
    rw [hFunction]
    apply (Complex.differentiableAt_Gammaℝ_of_re_pos (s := s + 1) ?_).comp s
      ((differentiable_id.add_const (1 : Complex)).differentiableAt)
    simp
    linarith
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem DirichletCharacter.completedLFunction_eq_LFunction_mul_gammaFactor_of_re_pos
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {s : Complex} (hs : 0 < s.re) :
    chi.completedLFunction s = chi.LFunction s * chi.gammaFactor s := by
  have hsNeZero : s ≠ 0 := by
    intro hsZero
    subst s
    norm_num at hs
  have hGammaNe :=
    DirichletCharacter.gammaFactor_ne_zero_of_re_pos chi hs
  exact ((eq_div_iff hGammaNe).mp
    (chi.LFunction_eq_completed_div_gammaFactor s (.inl hsNeZero))).symm
theorem DirichletCharacter.completedLFunction_eq_LFunction_mul_gammaFactor_of_one_lt_re
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {s : Complex} (hs : 1 < s.re) :
    chi.completedLFunction s = chi.LFunction s * chi.gammaFactor s :=
  DirichletCharacter.completedLFunction_eq_LFunction_mul_gammaFactor_of_re_pos
    chi (lt_trans zero_lt_one hs)
end BombieriVinogradov.SiegelWalfisz
end
section
open scoped ComplexConjugate
namespace BombieriVinogradov
theorem DirichletCharacter.conj_apply_eq_inv_apply
    {N : Nat} (chi : DirichletCharacter Complex N) (a : ZMod N) :
    conj (chi a) = chi⁻¹ a := by
  simpa [RCLike.star_def] using MulChar.star_apply' chi a
theorem DirichletCharacter.Even.inv
    {N : Nat} {chi : DirichletCharacter Complex N}
    (hEven : DirichletCharacter.Even chi) :
    DirichletCharacter.Even chi⁻¹ := by
  rw [DirichletCharacter.Even, MulChar.inv_apply_eq_inv', hEven]
  simp
theorem DirichletCharacter.Odd.inv
    {N : Nat} {chi : DirichletCharacter Complex N}
    (hOdd : DirichletCharacter.Odd chi) :
    DirichletCharacter.Odd chi⁻¹ := by
  rw [DirichletCharacter.Odd, MulChar.inv_apply_eq_inv', hOdd]
  simp
theorem Complex.conj_natCast_cpow_conj
    (n : Nat) (s : Complex) :
    conj ((n : Complex) ^ conj s) = (n : Complex) ^ s := by
  have hArg : Complex.arg (n : Complex) ≠ Real.pi := by
    rw [Complex.natCast_arg]
    exact Real.pi_ne_zero.symm
  simpa using congrArg conj (Complex.cpow_conj (n : Complex) s hArg)
theorem DirichletCharacter.conj_LSeries_conj_eq_inv_LSeries
    {N : Nat} (chi : DirichletCharacter Complex N) (s : Complex) :
    conj (LSeries (chi ·) (conj s)) =
      LSeries (chi⁻¹ ·) s := by
  rw [LSeries, LSeries, RCLike.conj_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    rw [map_div₀ (starRingEnd Complex),
      DirichletCharacter.conj_apply_eq_inv_apply,
      Complex.conj_natCast_cpow_conj]
end BombieriVinogradov
end
section
open scoped ComplexConjugate
namespace BombieriVinogradov.SiegelWalfisz
theorem Complex.Gammaℝ_conj (s : Complex) :
    Complex.Gammaℝ (conj s) = conj (Complex.Gammaℝ s) := by
  have hArg : Complex.arg (Real.pi : Complex) ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_ne_zero.symm
  have hPow := Complex.cpow_conj (Real.pi : Complex) (-s / 2) hArg
  have hGamma := Complex.Gamma_conj (s / 2)
  simp only [map_neg, map_div₀, map_ofNat] at hPow hGamma
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul]
  congr 1
  · simpa using hPow
theorem DirichletCharacter.gammaFactor_inv_eq_conj_conj
    {N : Nat} (chi : DirichletCharacter Complex N) (s : Complex) :
    chi⁻¹.gammaFactor s = conj (chi.gammaFactor (conj s)) := by
  rcases chi.even_or_odd with hEven | hOdd
  · have hEvenInv : DirichletCharacter.Even chi⁻¹ :=
      BombieriVinogradov.DirichletCharacter.Even.inv hEven
    rw [hEvenInv.gammaFactor_def, hEven.gammaFactor_def]
    simpa using Complex.Gammaℝ_conj (conj s)
  · have hOddInv : DirichletCharacter.Odd chi⁻¹ :=
      BombieriVinogradov.DirichletCharacter.Odd.inv hOdd
    rw [hOddInv.gammaFactor_def, hOdd.gammaFactor_def]
    simpa using Complex.Gammaℝ_conj (conj s + 1)
end BombieriVinogradov.SiegelWalfisz
end
section
open scoped ComplexConjugate
namespace BombieriVinogradov.SiegelWalfisz
theorem DirichletCharacter.LFunction_inv_eq_conj_conj
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (s : Complex) :
    chi⁻¹.LFunction s = conj (chi.LFunction (conj s)) := by
  have hInverseNe : chi⁻¹ ≠ 1 :=
    BombieriVinogradov.DirichletCharacter.inv_ne_one_of_ne_one hchi
  let g : Complex -> Complex := conj ∘ chi.LFunction ∘ conj
  have hDifferentiableG : Differentiable Complex g := by
    intro z
    have hAtConj : DifferentiableAt Complex chi.LFunction (conj z) :=
      (chi.differentiable_LFunction hchi).differentiableAt
    simpa [g] using hAtConj.conj_conj
  have hAnalyticInv :
      AnalyticOnNhd Complex chi⁻¹.LFunction (Set.univ : Set Complex) :=
    (chi⁻¹.differentiable_LFunction hInverseNe).differentiableOn.analyticOnNhd
      isOpen_univ
  have hAnalyticG : AnalyticOnNhd Complex g (Set.univ : Set Complex) :=
    hDifferentiableG.differentiableOn.analyticOnNhd isOpen_univ
  have hRightHalfPlane : {z : Complex | 1 < z.re} ∈ nhds (2 : Complex) :=
    (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  have hEventually : chi⁻¹.LFunction =ᶠ[nhds (2 : Complex)] g := by
    filter_upwards [hRightHalfPlane] with z hz
    have hzConj : 1 < (conj z).re := by simpa using hz
    change chi⁻¹.LFunction z = conj (chi.LFunction (conj z))
    rw [chi⁻¹.LFunction_eq_LSeries hz,
      chi.LFunction_eq_LSeries hzConj]
    exact (BombieriVinogradov.DirichletCharacter.conj_LSeries_conj_eq_inv_LSeries
      chi z).symm
  have hFunctions : chi⁻¹.LFunction = g :=
    AnalyticOnNhd.eq_of_eventuallyEq hAnalyticInv hAnalyticG hEventually
  simpa [g] using congrFun hFunctions s
end BombieriVinogradov.SiegelWalfisz
end
section
open scoped ComplexConjugate
namespace BombieriVinogradov.SiegelWalfisz
theorem symmetricCompletedLFunction_inv_eq_conj_conj
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (s : Complex) :
    symmetricCompletedLFunction chi⁻¹ s =
      conj (symmetricCompletedLFunction chi (conj s)) := by
  have hInverseNe : chi⁻¹ ≠ 1 :=
    BombieriVinogradov.DirichletCharacter.inv_ne_one_of_ne_one hchi
  let g : Complex -> Complex :=
    conj ∘ symmetricCompletedLFunction chi ∘ conj
  have hDifferentiableG : Differentiable Complex g := by
    intro z
    have hAtConj :
        DifferentiableAt Complex (symmetricCompletedLFunction chi) (conj z) :=
      (differentiable_symmetricCompletedLFunction hchi).differentiableAt
    simpa [g] using hAtConj.conj_conj
  have hAnalyticInv :
      AnalyticOnNhd Complex (symmetricCompletedLFunction chi⁻¹)
        (Set.univ : Set Complex) :=
    (differentiable_symmetricCompletedLFunction hInverseNe).differentiableOn.analyticOnNhd
      isOpen_univ
  have hAnalyticG : AnalyticOnNhd Complex g (Set.univ : Set Complex) :=
    hDifferentiableG.differentiableOn.analyticOnNhd isOpen_univ
  have hRightHalfPlane : {z : Complex | 1 < z.re} ∈ nhds (2 : Complex) :=
    (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  have hEventually :
      symmetricCompletedLFunction chi⁻¹ =ᶠ[nhds (2 : Complex)] g := by
    filter_upwards [hRightHalfPlane] with z hz
    have hzConj : 1 < (conj z).re := by simpa using hz
    have hPower :
        conj ((N : Complex) ^ (conj z / 2)) = (N : Complex) ^ (z / 2) := by
      simpa only [map_div₀, map_ofNat] using
        (Complex.conj_natCast_cpow_conj N (z / 2))
    have hLFunction :=
      DirichletCharacter.LFunction_inv_eq_conj_conj hchi z
    have hGammaFactor :=
      DirichletCharacter.gammaFactor_inv_eq_conj_conj chi z
    change symmetricCompletedLFunction chi⁻¹ z =
      conj (symmetricCompletedLFunction chi (conj z))
    rw [symmetricCompletedLFunction, symmetricCompletedLFunction,
      DirichletCharacter.completedLFunction_eq_LFunction_mul_gammaFactor_of_one_lt_re
        chi⁻¹ hz,
      DirichletCharacter.completedLFunction_eq_LFunction_mul_gammaFactor_of_one_lt_re
        chi hzConj]
    change (N : Complex) ^ (z / 2) *
        (chi⁻¹.LFunction z * chi⁻¹.gammaFactor z) =
      conj ((N : Complex) ^ (conj z / 2) *
        (chi.LFunction (conj z) * chi.gammaFactor (conj z)))
    rw [map_mul, map_mul, hPower, ← hLFunction, ← hGammaFactor]
  have hFunctions : symmetricCompletedLFunction chi⁻¹ = g :=
    AnalyticOnNhd.eq_of_eventuallyEq hAnalyticInv hAnalyticG hEventually
  simpa [g] using congrFun hFunctions s
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem symmetricCompletedLFunction_one_sub {N : ℕ} [NeZero N]
    {chi : DirichletCharacter ℂ N} (hchi : DirichletCharacter.IsPrimitive chi)
    (s : ℂ) :
    symmetricCompletedLFunction chi (1 - s) =
      chi.rootNumber * symmetricCompletedLFunction chi⁻¹ s := by
  have hN : Ne (N : ℂ) 0 := by exact_mod_cast NeZero.ne N
  have hpower :
      (N : ℂ) ^ ((1 - s) / 2) * (N : ℂ) ^ (s - 1 / 2) =
        (N : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ hN]
    congr 1
    ring
  rw [symmetricCompletedLFunction,
    hchi.completedLFunction_one_sub]
  change (N : ℂ) ^ ((1 - s) / 2) *
      ((N : ℂ) ^ (s - 1 / 2) * chi.rootNumber *
        chi⁻¹.completedLFunction s) =
    chi.rootNumber *
      ((N : ℂ) ^ (s / 2) * chi⁻¹.completedLFunction s)
  calc
    (N : ℂ) ^ ((1 - s) / 2) *
        ((N : ℂ) ^ (s - 1 / 2) * chi.rootNumber *
          chi⁻¹.completedLFunction s) =
      ((N : ℂ) ^ ((1 - s) / 2) *
        (N : ℂ) ^ (s - 1 / 2)) * chi.rootNumber *
          chi⁻¹.completedLFunction s := by ring
    _ = (N : ℂ) ^ (s / 2) * chi.rootNumber *
          chi⁻¹.completedLFunction s := by rw [hpower]
    _ = chi.rootNumber *
        ((N : ℂ) ^ (s / 2) * chi⁻¹.completedLFunction s) := by ring
end BombieriVinogradov.SiegelWalfisz
end
section
section
noncomputable section
open Set
open scoped Topology BigOperators
namespace Complex.Hadamard
lemma divisor_univ_eq_analyticOrderNatAt_int {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    MeromorphicOn.divisor f (Set.univ : Set ℂ) z = (analyticOrderNatAt f z : ℤ) := by
  have hmero : MeromorphicOn f (Set.univ : Set ℂ) := by
    intro w hw
    exact (Differentiable.analyticAt (f := f) hf w).meromorphicAt
  simp only
    [MeromorphicOn.divisor_apply hmero (by simp : z ∈ (Set.univ : Set ℂ)), analyticOrderNatAt]
  have han : AnalyticAt ℂ f z := Differentiable.analyticAt (f := f) hf z
  cases h : analyticOrderAt f z with
  | top =>
      simp [han.meromorphicOrderAt_eq, h]
  | coe n =>
      simp [han.meromorphicOrderAt_eq, h]
theorem divisorZeroIndex₀_fiber_finite (f : ℂ → ℂ) (z₀ : ℂ) :
    ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | divisorZeroIndex₀_val p = z₀} :
      Set _).Finite := by
  have hsub :
      ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | divisorZeroIndex₀_val p = z₀} : Set _)
        ⊆ ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ ‖z₀‖} :
          Set _) := by
    intro p hp
    have : divisorZeroIndex₀_val p = z₀ := hp
    simp [this]
  have hfin :
      ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ ‖z₀‖} :
        Set _).Finite := by
    have : Metric.closedBall (0 : ℂ) ‖z₀‖ ⊆ (Set.univ : Set ℂ) := by simp
    simpa using (divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ))
      (B := ‖z₀‖) this)
  exact hfin.subset hsub
def divisorZeroIndex₀_fiberFinset (f : ℂ → ℂ) (z₀ : ℂ) :
    Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) :=
  (divisorZeroIndex₀_fiber_finite (f := f) z₀).toFinset
@[simp]
lemma mem_divisorZeroIndex₀_fiberFinset (f : ℂ → ℂ) (z₀ : ℂ)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) :
    p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀ ↔ divisorZeroIndex₀_val p = z₀ := by
  simp [divisorZeroIndex₀_fiberFinset]
lemma divisorZeroIndex₀_fiberFinset_card_eq_toNat_divisor (f : ℂ → ℂ) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    (divisorZeroIndex₀_fiberFinset (f := f) z₀).card =
      Int.toNat (MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀) := by
  let S : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := {p | divisorZeroIndex₀_val p = z₀}
  have hS : S.Finite := divisorZeroIndex₀_fiber_finite (f := f) z₀
  set n : ℕ := Int.toNat (MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀)
  have hcard : Nat.card S = n := by
    classical
    haveI : Fintype S := hS.fintype
    let e : S ≃ Fin n :=
      { toFun := by
          intro x
          rcases x with ⟨p, hp⟩
          rcases p with ⟨⟨z, q⟩, hz⟩
          have hzEq : z = z₀ := by simpa [divisorZeroIndex₀_val] using! hp
          subst hzEq
          simpa [n] using q
        invFun := by
          intro q
          refine ⟨⟨⟨z₀, ?_⟩, hz₀⟩, ?_⟩
          · simpa [n] using q
          · simp [S, divisorZeroIndex₀_val]
        left_inv := by
          rintro ⟨p, hp⟩
          rcases p with ⟨⟨z, q⟩, hz⟩
          have hzEq : z = z₀ := by simpa [divisorZeroIndex₀_val] using! hp
          subst hzEq
          (ext; rfl)
        right_inv := by
          intro q
          rfl }
    have h := Nat.card_congr (α := S) (β := Fin n) e
    simpa using (h.trans (by simp))
  have hSncard : S.ncard = n := by
    simpa [Nat.card_coe_set_eq] using hcard
  have hto : hS.toFinset = divisorZeroIndex₀_fiberFinset (f := f) z₀ := by
    rfl
  have htoFinset : S.ncard = (divisorZeroIndex₀_fiberFinset (f := f) z₀).card := by
    have h' : S.ncard = hS.toFinset.card := Set.ncard_eq_toFinset_card S hS
    simpa [hto] using h'
  exact htoFinset.symm.trans hSncard
lemma divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    (divisorZeroIndex₀_fiberFinset (f := f) z₀).card = analyticOrderNatAt f z₀ := by
  have hdiv :
      MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀ = (analyticOrderNatAt f z₀ : ℤ) :=
    divisor_univ_eq_analyticOrderNatAt_int (f := f) hf z₀
  have htoNat : Int.toNat (MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀) =
    analyticOrderNatAt f z₀ := by
    simp [hdiv]
  exact (divisorZeroIndex₀_fiberFinset_card_eq_toNat_divisor (f := f) (z₀ := z₀) hz₀).trans htoNat
end Complex.Hadamard
end
end
end
section
section
namespace Complex.Hadamard
open scoped Topology
open Set
lemma analyticOrderAt_ne_top_of_exists_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0) :
    ∀ z : ℂ, analyticOrderAt f z ≠ ⊤ := by
  rcases hnot with ⟨z1, hz1⟩
  have hf_an : AnalyticOnNhd ℂ f (Set.univ : Set ℂ) := by
    intro z hz
    exact (Differentiable.analyticAt (f := f) hf z)
  have hz1_not_top : analyticOrderAt f z1 ≠ ⊤ := by
    have : analyticOrderAt f z1 = 0 :=
      (hf.analyticAt z1).analyticOrderAt_eq_zero.2 hz1
    simp [this]
  intro z
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (hf := hf_an)
    (U := (Set.univ : Set ℂ)) (x := z1) (y := z) (by simpa using isPreconnected_univ)
    (by simp) (by simp) hz1_not_top
end Hadamard
end Complex
end
section
namespace BombieriVinogradov
theorem primitive_gaussSum_stdAddChar_ne_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    gaussSum chi ZMod.stdAddChar ≠ 0 := by
  intro hGauss
  have hFourierZero : ZMod.dft (fun x : ZMod N => chi x) = 0 := by
    funext k
    rw [hPrimitive.fourierTransform_eq_inv_mul_gaussSum, hGauss, mul_zero]
    rfl
  have hDouble := ZMod.dft_dft (fun x : ZMod N => chi x)
  rw [hFourierZero] at hDouble
  have hAt := congrFun hDouble (-1 : ZMod N)
  have hNCast : (N : Complex) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hZero : (N : Complex) = 0 := by
    simpa using hAt.symm
  exact hNCast hZero
end BombieriVinogradov
end
section
namespace BombieriVinogradov
theorem primitive_rootNumber_ne_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    chi.rootNumber ≠ 0 := by
  have hNCast : (N : Complex) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hNCpow : (N : Complex) ^ (1 / 2 : Complex) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl hNCast)
  rw [DirichletCharacter.rootNumber]
  exact div_ne_zero
    (div_ne_zero (primitive_gaussSum_stdAddChar_ne_zero hPrimitive)
      (pow_ne_zero _ Complex.I_ne_zero))
    hNCpow
end BombieriVinogradov
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem symmetricCompletedLFunction_one_ne_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) :
    symmetricCompletedLFunction chi 1 ≠ 0 := by
  have hNNeOne : N ≠ 1 := by
    intro hN
    exact hchi (chi.level_one' hN)
  have hGammaNe : chi.gammaFactor 1 ≠ 0 := by
    rcases chi.even_or_odd with hEven | hOdd
    · rw [hEven.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
    · rw [hOdd.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have hCompleted : chi.completedLFunction 1 =
      chi.LFunction 1 * chi.gammaFactor 1 := by
    exact ((eq_div_iff hGammaNe).mp
      (chi.LFunction_eq_completed_div_gammaFactor 1 (.inr hNNeOne))).symm
  have hLFunction : chi.LFunction 1 ≠ 0 :=
    chi.LFunction_ne_zero_of_one_le_re (.inl hchi) (by norm_num)
  rw [symmetricCompletedLFunction, hCompleted]
  apply mul_ne_zero
  · have hNCast : (N : Complex) ≠ 0 := by exact_mod_cast NeZero.ne N
    exact Complex.cpow_ne_zero_iff.mpr (.inl hNCast)
  · exact mul_ne_zero hLFunction hGammaNe
theorem symmetricCompletedLFunction_zero_ne_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    symmetricCompletedLFunction chi 0 ≠ 0 := by
  have hInverseNe : chi⁻¹ ≠ 1 := by
    intro hInverse
    apply hchi
    calc
      chi = (chi⁻¹)⁻¹ := by simp
      _ = (1 : DirichletCharacter Complex N)⁻¹ := congrArg Inv.inv hInverse
      _ = 1 := by simp
  have hFunctional :
      symmetricCompletedLFunction chi 0 =
        chi.rootNumber * symmetricCompletedLFunction chi⁻¹ 1 := by
    simpa using symmetricCompletedLFunction_one_sub hPrimitive (1 : Complex)
  rw [hFunctional]
  exact mul_ne_zero (BombieriVinogradov.primitive_rootNumber_ne_zero hPrimitive)
    (symmetricCompletedLFunction_one_ne_zero hInverseNe)
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem symmetricCompletedLFunction_ne_zero_of_one_le_re
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) {s : Complex} (hs : 1 <= s.re) :
    symmetricCompletedLFunction chi s ≠ 0 := by
  have hsPos : 0 < s.re := lt_of_lt_of_le zero_lt_one hs
  have hNCast : (N : Complex) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hPower : (N : Complex) ^ (s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl hNCast)
  have hLFunction : chi.LFunction s ≠ 0 :=
    chi.LFunction_ne_zero_of_one_le_re (.inl hchi) hs
  have hGamma : chi.gammaFactor s ≠ 0 :=
    DirichletCharacter.gammaFactor_ne_zero_of_re_pos chi hsPos
  rw [symmetricCompletedLFunction,
    DirichletCharacter.completedLFunction_eq_LFunction_mul_gammaFactor_of_re_pos
      chi hsPos]
  exact mul_ne_zero hPower (mul_ne_zero hLFunction hGamma)
theorem symmetricCompletedLFunction_one_sub_conj
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (s : Complex) :
    symmetricCompletedLFunction chi (1 - (starRingEnd Complex) s) =
      chi.rootNumber *
        (starRingEnd Complex) (symmetricCompletedLFunction chi s) := by
  rw [symmetricCompletedLFunction_one_sub hPrimitive]
  rw [symmetricCompletedLFunction_inv_eq_conj_conj hchi]
  simp only [Complex.conj_conj]
end BombieriVinogradov.SiegelWalfisz
end
section
open ArithmeticFunction hiding log
namespace BombieriVinogradov.SiegelWalfisz
theorem neg_logDeriv_LFunction_eq_twist_vonMangoldt {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    -deriv chi.LFunction s / chi.LFunction s = LSeries ((fun n : ℕ => chi (n : ZMod N)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s := by
  rw [chi.deriv_LFunction_eq_deriv_LSeries hs,
    chi.LFunction_eq_LSeries hs]
  exact (chi.LSeries_twist_vonMangoldt_eq hs).symm
end BombieriVinogradov.SiegelWalfisz
end
section
open ArithmeticFunction hiding log
open Complex
open scoped ComplexOrder
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_neg_logDeriv_LFunction_le_zeta_re
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {s : Complex} (hs : 1 < s.re) :
    norm (-deriv chi.LFunction s / chi.LFunction s) <=
      norm (-deriv riemannZeta (s.re : Complex) /
        riemannZeta (s.re : Complex)) := by
  let twisted : Nat -> Complex :=
    fun n => chi n * (vonMangoldt n : Complex)
  let untwisted : Nat -> Complex :=
    fun n => (vonMangoldt n : Complex)
  have hsReal : 1 < ((s.re : Real) : Complex).re := by simpa
  have hZetaIdentity :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hsReal
  rw [neg_logDeriv_LFunction_eq_twist_vonMangoldt chi hs,
    hZetaIdentity.symm]
  change norm (LSeries twisted s) <=
    norm (LSeries untwisted (s.re : Complex))
  have hCharacterSeries :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi hs
  change LSeriesSummable twisted s at hCharacterSeries
  have hZeta := ArithmeticFunction.LSeriesSummable_vonMangoldt hsReal
  change LSeriesSummable untwisted (s.re : Complex) at hZeta
  have hZetaNonneg : forall n : Nat,
      0 <= LSeries.term untwisted (s.re : Complex) n := by
    intro n
    apply LSeries.term_nonneg
    simp only [untwisted]
    norm_cast
    exact ArithmeticFunction.vonMangoldt_nonneg
  have hCoefficient : forall n : Nat,
      norm (twisted n) <= norm (untwisted n) := by
    intro n
    simp only [twisted, untwisted, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (chi.norm_le_one (n : ZMod N))
  have hTerm : forall n : Nat,
      norm (LSeries.term twisted s n) <=
        norm (LSeries.term untwisted (s.re : Complex) n) := by
    intro n
    calc
      norm (LSeries.term twisted s n) <=
          norm (LSeries.term untwisted s n) :=
        LSeries.norm_term_le s (hCoefficient n)
      _ = norm (LSeries.term untwisted (s.re : Complex) n) := by
        rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
        simp
  have hZetaNorm :
      tsum (fun n : Nat =>
        norm (LSeries.term untwisted (s.re : Complex) n)) =
        norm (tsum (fun n : Nat =>
          LSeries.term untwisted (s.re : Complex) n)) := by
    have hPointwise : forall n : Nat,
        norm (LSeries.term untwisted (s.re : Complex) n) =
          (LSeries.term untwisted (s.re : Complex) n).re := by
      intro n
      exact (Complex.re_eq_norm.mpr (hZetaNonneg n)).symm
    calc
      tsum (fun n : Nat =>
          norm (LSeries.term untwisted (s.re : Complex) n)) =
          tsum (fun n : Nat =>
            (LSeries.term untwisted (s.re : Complex) n).re) :=
        tsum_congr hPointwise
      _ = (tsum (fun n : Nat =>
          LSeries.term untwisted (s.re : Complex) n)).re :=
        (Complex.re_tsum hZeta).symm
      _ = norm (tsum (fun n : Nat =>
          LSeries.term untwisted (s.re : Complex) n)) := by
        apply Complex.re_eq_norm.mpr
        apply tsum_nonneg
        exact hZetaNonneg
  unfold LSeries
  calc
    norm (tsum (fun n : Nat => LSeries.term twisted s n)) <=
        tsum (fun n : Nat => norm (LSeries.term twisted s n)) :=
      norm_tsum_le_tsum_norm hCharacterSeries.norm
    _ <= tsum (fun n : Nat =>
        norm (LSeries.term untwisted (s.re : Complex) n)) :=
      hCharacterSeries.norm.tsum_le_tsum hTerm hZeta.norm
    _ = norm (tsum (fun n : Nat =>
        LSeries.term untwisted (s.re : Complex) n)) := hZetaNorm
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem logDeriv_Gammaℝ_eq_digamma
    {s : Complex} (hs : 0 < s.re) :
    logDeriv Complex.Gammaℝ s =
      -(Real.log Real.pi : Complex) / 2 +
        (1 / 2 : Complex) * Complex.digamma (s / 2) := by
  let power : Complex -> Complex := fun z => (Real.pi : Complex) ^ (-z / 2)
  let gamma : Complex -> Complex := fun z => Complex.Gamma (z / 2)
  have hPowerNe : power s ≠ 0 := by
    simp [power, Real.pi_ne_zero]
  have hPowerDifferentiable : DifferentiableAt Complex power s := by
    exact ((differentiable_id.neg.div_const 2).const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt
  have hHalfRe : 0 < (s / 2).re := by
    rw [Complex.div_ofNat_re]
    exact div_pos hs (by norm_num)
  have hGammaNe : gamma s ≠ 0 := by
    exact Complex.Gamma_ne_zero_of_re_pos hHalfRe
  have hGammaBaseDifferentiable :
      DifferentiableAt Complex Complex.Gamma (s / 2) := by
    apply Complex.differentiableAt_Gamma (s / 2)
    intro m hPole
    have hNonpositive : (s / 2).re ≤ 0 := by
      rw [hPole]
      simp
    linarith
  have hGammaDifferentiable : DifferentiableAt Complex gamma s :=
    hGammaBaseDifferentiable.comp s
      ((differentiable_id.div_const (2 : Complex)).differentiableAt)
  have hProduct : Complex.Gammaℝ = fun z => power z * gamma z := by
    funext z
    exact Complex.Gammaℝ_def z
  have hSplit :
      logDeriv Complex.Gammaℝ s = logDeriv power s + logDeriv gamma s := by
    rw [hProduct]
    exact logDeriv_mul s hPowerNe hGammaNe
      hPowerDifferentiable hGammaDifferentiable
  have hPower :
      logDeriv power s = -(Real.log Real.pi : Complex) / 2 := by
    rw [logDeriv_apply,
      Complex.deriv_const_cpow
        (f := fun z : Complex => -z / 2) (by fun_prop)]
    simp [power, Real.pi_ne_zero, Complex.ofReal_log Real.pi_pos.le]
    ring
  have hGamma :
      logDeriv gamma s = (1 / 2 : Complex) * Complex.digamma (s / 2) := by
    have hComp :=
      logDeriv_comp
        (f := Complex.Gamma) (g := fun z : Complex => z / 2) (x := s)
        hGammaBaseDifferentiable
        ((differentiable_id.div_const (2 : Complex)).differentiableAt)
    change logDeriv (Complex.Gamma ∘ fun z : Complex => z / 2) s = _
    rw [hComp, ← Complex.digamma_def]
    simp
    ring
  rw [hSplit, hPower, hGamma]
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem logDeriv_gammaFactor_of_even
    {N : Nat} {chi : DirichletCharacter Complex N}
    (hEven : DirichletCharacter.Even chi) {s : Complex} (hs : 0 < s.re) :
    logDeriv chi.gammaFactor s =
      -(Real.log Real.pi : Complex) / 2 +
        (1 / 2 : Complex) * Complex.digamma (s / 2) := by
  have hFunction : chi.gammaFactor = Complex.Gammaℝ := by
    funext z
    exact hEven.gammaFactor_def z
  rw [hFunction]
  exact logDeriv_Gammaℝ_eq_digamma hs
theorem logDeriv_gammaFactor_of_odd
    {N : Nat} {chi : DirichletCharacter Complex N}
    (hOdd : DirichletCharacter.Odd chi) {s : Complex} (hs : 0 < s.re) :
    logDeriv chi.gammaFactor s =
      -(Real.log Real.pi : Complex) / 2 +
        (1 / 2 : Complex) * Complex.digamma ((s + 1) / 2) := by
  have hShiftPositive : 0 < (s + 1).re := by
    simp
    linarith
  have hFunction : chi.gammaFactor =
      Complex.Gammaℝ ∘ fun z : Complex => z + 1 := by
    funext z
    exact hOdd.gammaFactor_def z
  rw [hFunction]
  have hComp :=
    logDeriv_comp
      (f := Complex.Gammaℝ) (g := fun z : Complex => z + 1) (x := s)
      (Complex.differentiableAt_Gammaℝ_of_re_pos hShiftPositive)
      ((differentiable_id.add_const (1 : Complex)).differentiableAt)
  rw [hComp, logDeriv_Gammaℝ_eq_digamma hShiftPositive]
  simp
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_logDeriv_gammaFactor_le_log_of_formula
    {N : Nat} {chi : DirichletCharacter Complex N} {s z : Complex}
    {D : Real} (hDPos : 0 < D)
    (hFormula :
      logDeriv chi.gammaFactor s =
        -(Real.log Real.pi : Complex) / 2 +
          (1 / 2 : Complex) * Complex.digamma z)
    (hDigamma :
      ‖Complex.digamma z‖ ≤ D * Real.log (|s.im| + 2)) :
    0 < Real.log Real.pi / Real.log 2 + D ∧
      ‖logDeriv chi.gammaFactor s‖ ≤
        (Real.log Real.pi / Real.log 2 + D) *
          Real.log (|s.im| + 2) := by
  have hLogPi : 0 < Real.log Real.pi :=
    Real.log_pos ((by norm_num : (1 : Real) < 3).trans Real.pi_gt_three)
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply And.intro
  · positivity
  · have hLogTwoLe : Real.log 2 ≤ Real.log (|s.im| + 2) := by
      apply Real.log_le_log (by norm_num)
      linarith [abs_nonneg s.im]
    have hPiAbsorb :
        Real.log Real.pi ≤
          (Real.log Real.pi / Real.log 2) * Real.log (|s.im| + 2) := by
      calc
        Real.log Real.pi =
            (Real.log Real.pi / Real.log 2) * Real.log 2 := by
          field_simp
        _ ≤ (Real.log Real.pi / Real.log 2) *
            Real.log (|s.im| + 2) := by
          exact mul_le_mul_of_nonneg_left hLogTwoLe
            (div_nonneg hLogPi.le hLogTwo.le)
    have hPiTerm :
        ‖-(Real.log Real.pi : Complex) / 2‖ ≤ Real.log Real.pi := by
      simp [abs_of_pos hLogPi]
      linarith
    have hHalfTerm :
        ‖(1 / 2 : Complex) * Complex.digamma z‖ ≤
          ‖Complex.digamma z‖ := by
      rw [norm_mul]
      norm_num
      nlinarith [norm_nonneg (Complex.digamma z)]
    rw [hFormula]
    calc
      ‖-(Real.log Real.pi : Complex) / 2 +
          (1 / 2 : Complex) * Complex.digamma z‖ ≤
          ‖-(Real.log Real.pi : Complex) / 2‖ +
            ‖(1 / 2 : Complex) * Complex.digamma z‖ :=
        norm_add_le _ _
      _ ≤ Real.log Real.pi + ‖Complex.digamma z‖ :=
        add_le_add hPiTerm hHalfTerm
      _ ≤ Real.log Real.pi + D * Real.log (|s.im| + 2) :=
        add_le_add le_rfl hDigamma
      _ ≤ (Real.log Real.pi / Real.log 2) *
          Real.log (|s.im| + 2) + D * Real.log (|s.im| + 2) :=
        add_le_add hPiAbsorb le_rfl
      _ = (Real.log Real.pi / Real.log 2 + D) *
          Real.log (|s.im| + 2) := by ring
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem log_abs_im_div_two_add_two_le (s : Complex) :
    Real.log (|(s / 2).im| + 2) ≤ Real.log (|s.im| + 2) := by
  apply Real.log_le_log
  · positivity
  · rw [Complex.div_ofNat_im, abs_div]
    norm_num
theorem log_abs_im_add_one_div_two_add_two_le (s : Complex) :
    Real.log (|((s + 1) / 2).im| + 2) ≤ Real.log (|s.im| + 2) := by
  have hIm : ((s + 1) / 2).im = (s / 2).im := by
    simp
  rw [hIm]
  exact log_abs_im_div_two_add_two_le s
end BombieriVinogradov.SiegelWalfisz
end
section
section
open Filter Topology Finset Nat
namespace Complex
lemma norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, norm_natCast]
  push_cast
  ring
lemma sum_inv_natCast_add_one (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℂ) + 1)⁻¹ = ((harmonic n : ℚ) : ℂ) := by
  rw [harmonic]
  push_cast
  rfl
lemma sum_inv_natCast_add_one_real (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℝ) + 1)⁻¹ = ((harmonic n : ℚ) : ℝ) := by
  rw [harmonic]
  push_cast
  rfl
lemma inv_add_one_sub_inv_eq {z : ℂ} {m : ℕ} (hzm : z + m ≠ 0) :
    ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹ = (z - 1) * (((m : ℂ) + 1) * (z + m))⁻¹ := by
  have hm : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  field_simp
  ring
lemma norm_inv_add_one_sub_inv_le {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {z : ℂ}
    (hza : a ≤ z.re) (hzR : ‖z‖ ≤ R) (m : ℕ) :
    ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖ ≤ (R + 1) / (a * ((m : ℝ) + 1) ^ 2) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hR0 : (0 : ℝ) ≤ R := le_trans (norm_nonneg z) hzR
  have hrepos : 0 < (z + m).re := by
    rw [add_re, natCast_re]
    linarith
  have hzm : z + m ≠ 0 := fun h => by simp [h] at hrepos
  have hnorm_zm : a * ((m : ℝ) + 1) ≤ ‖z + m‖ := by
    have h1 : (z + m).re ≤ ‖z + m‖ := re_le_norm _
    rw [add_re, natCast_re] at h1
    nlinarith
  have hz1 : ‖z - 1‖ ≤ R + 1 := le_trans (norm_sub_le z 1) (by rw [norm_one]; linarith)
  rw [inv_add_one_sub_inv_eq hzm, norm_mul, norm_inv, norm_mul, norm_natCast_add_one,
    ← div_eq_mul_inv]
  calc ‖z - 1‖ / (((m : ℝ) + 1) * ‖z + m‖)
      ≤ (R + 1) / (((m : ℝ) + 1) * (a * ((m : ℝ) + 1))) := by
        gcongr
    _ = (R + 1) / (a * ((m : ℝ) + 1) ^ 2) := by ring_nf
lemma norm_inv_add_one_sub_inv_le' {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {z : ℂ}
    (hza : a ≤ z.re) (m : ℕ) :
    ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖ ≤ 2 / (a * ((m : ℝ) + 1)) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnorm_zm : a * ((m : ℝ) + 1) ≤ ‖z + m‖ := by
    have h1 : (z + m).re ≤ ‖z + m‖ := re_le_norm _
    rw [add_re, natCast_re] at h1
    nlinarith
  have hinv : ((m : ℝ) + 1)⁻¹ ≤ (a * ((m : ℝ) + 1))⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hinv2 : ‖z + m‖⁻¹ ≤ (a * ((m : ℝ) + 1))⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hnorm_zm
  calc ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖
      ≤ ‖((m : ℂ) + 1)⁻¹‖ + ‖(z + m)⁻¹‖ := norm_sub_le _ _
    _ = ((m : ℝ) + 1)⁻¹ + ‖z + m‖⁻¹ := by
        rw [norm_inv, norm_inv, norm_natCast_add_one]
    _ ≤ 2 / (a * ((m : ℝ) + 1)) := by
        rw [div_eq_mul_inv]
        linarith
lemma summable_one_div_natCast_add_one_sq :
    Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) := by
  have h := Real.summable_one_div_nat_pow.mpr (one_lt_two : (1 : ℕ) < 2)
  exact ((summable_nat_add_iff 1).mpr h).congr fun n => by push_cast; ring
lemma hasSum_sub_succ_of_tendsto_zero {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E] {a : ℕ → E} (h0 : Tendsto a atTop (𝓝 0))
    (hs : Summable fun n => a n - a (n + 1)) :
    HasSum (fun n => a n - a (n + 1)) (a 0) := by
  have h1 : Tendsto (fun n => ∑ i ∈ Finset.range n, (a i - a (i + 1))) atTop (𝓝 (a 0)) := by
    have he : ∀ n, ∑ i ∈ Finset.range n, (a i - a (i + 1)) = a 0 - a n :=
      fun n => Finset.sum_range_sub' a n
    simp only [he]
    simpa using tendsto_const_nhds.sub h0
  have h2 := hs.hasSum
  rwa [tendsto_nhds_unique h2.tendsto_sum_nat h1] at h2
lemma tsum_one_div_natCast_add_add_one_sq_le {N : ℕ} (hN : 1 ≤ N) :
    ∑' i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 ≤ (N : ℝ)⁻¹ := by
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos : ∀ i : ℕ, (0 : ℝ) < (i : ℝ) + N := fun i => by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  set u : ℕ → ℝ := fun i => ((i : ℝ) + N)⁻¹ with hu_def
  have h0 : Tendsto u atTop (𝓝 0) := by
    apply Filter.Tendsto.inv_tendsto_atTop
    exact tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hdiff : ∀ i : ℕ, u i - u (i + 1) = (((i : ℝ) + N) * ((i : ℝ) + 1 + N))⁻¹ := by
    intro i
    simp only [hu_def]
    have h1 : ((i : ℝ) + N) ≠ 0 := (hpos i).ne'
    have h2 : ((i : ℝ) + 1 + N) ≠ 0 := by
      have := hpos i
      intro h
      linarith
    push_cast
    rw [inv_sub_inv h1 h2]
    have e1 : (i : ℝ) + 1 + N - ((i : ℝ) + N) = 1 := by ring
    rw [e1, one_div]
  have hsumu : Summable (fun i : ℕ => u i - u (i + 1)) := by
    apply Summable.of_nonneg_of_le (f := fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 2) ?_ ?_
      summable_one_div_natCast_add_one_sq
    · intro i
      rw [hdiff i]
      positivity
    · intro i
      rw [hdiff i, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      nlinarith
  have htel := hasSum_sub_succ_of_tendsto_zero h0 hsumu
  have hu0 : u 0 = (N : ℝ)⁻¹ := by
    simp only [hu_def]
    norm_num
  have hsumL : Summable (fun i : ℕ => 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2) :=
    (summable_nat_add_iff N).mpr summable_one_div_natCast_add_one_sq
  have hcomp : ∀ i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 ≤ u i - u (i + 1) := by
    intro i
    rw [hdiff i, ← one_div]
    have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h4 : (0 : ℝ) < ((i : ℝ) + N) * ((i : ℝ) + 1 + N) := by
      have := hpos i
      nlinarith
    push_cast
    apply one_div_le_one_div_of_le h4
    nlinarith
  calc ∑' i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2
      ≤ ∑' i : ℕ, (u i - u (i + 1)) := hsumL.tsum_le_tsum hcomp htel.summable
    _ = u 0 := htel.tsum_eq
    _ = (N : ℝ)⁻¹ := hu0
noncomputable def logGammaSeq (z : ℂ) (n : ℕ) : ℂ :=
  z * (Real.log n : ℂ) + (Real.log (n !) : ℂ) - ∑ m ∈ Finset.range (n + 1), log (z + m)
lemma logGammaSeq_succ_sub {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    logGammaSeq z (n + 1) - logGammaSeq z n
      = z * ((Real.log ((n : ℝ) + 1) - Real.log n : ℝ) : ℂ) - log (1 + z / ((n : ℂ) + 1)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnC : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hx : 1 + z / ((n : ℂ) + 1) ≠ 0 := by
    intro h
    have hzval : z = -((n : ℂ) + 1) := by
      field_simp at h
      linear_combination h
    rw [hzval] at hz
    simp only [neg_re, add_re, natCast_re, one_re] at hz
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hfacC : (Real.log ((n + 1)!) : ℂ)
      = (Real.log ((n : ℝ) + 1) : ℂ) + (Real.log (n !) : ℂ) := by
    have hfac : Real.log (((n + 1)! : ℕ) : ℝ)
        = Real.log ((n : ℝ) + 1) + Real.log ((n ! : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      rw [Real.log_mul (by positivity) (by exact_mod_cast n.factorial_ne_zero)]
    rw [← ofReal_add]
    exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) hfac
  have hlog : log (z + ((n + 1 : ℕ) : ℂ))
      = (Real.log ((n : ℝ) + 1) : ℂ) + log (1 + z / ((n : ℂ) + 1)) := by
    have hxx : ((((n : ℝ) + 1) : ℝ) : ℂ) * (1 + z / ((n : ℂ) + 1)) = z + ((n + 1 : ℕ) : ℂ) := by
      push_cast
      field_simp
      ring
    rw [← hxx, log_ofReal_mul hn1 hx]
  unfold logGammaSeq
  rw [Finset.sum_range_succ, hfacC, hlog]
  push_cast
  ring
lemma cauchySeq_logGammaSeq {z : ℂ} (hz : 0 < z.re) : CauchySeq (logGammaSeq z) := by
  apply cauchySeq_of_summable_dist
  apply Summable.of_norm_bounded_eventually_nat
    (g := fun n => (2 * ‖z‖ + ‖z‖ ^ 2) * (1 / ((n : ℝ) + 1) ^ 2))
    (summable_one_div_natCast_add_one_sq.mul_left _)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈2 * ‖z‖⌉₊] with n hn1 hn2
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : 2 * ‖z‖ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn2)
  have hw : ‖z / ((n : ℂ) + 1)‖ = ‖z‖ / ((n : ℝ) + 1) := by
    rw [norm_div, norm_natCast_add_one]
  have hw2 : ‖z / ((n : ℂ) + 1)‖ ≤ 1 / 2 := by
    rw [hw, div_le_iff₀ (by positivity)]
    linarith
  simp only [Nat.succ_eq_add_one]
  rw [Real.norm_of_nonneg dist_nonneg, dist_eq_norm, ← norm_neg, neg_sub,
    logGammaSeq_succ_sub hz n]
  have key : z * ((Real.log ((n : ℝ) + 1) - Real.log n : ℝ) : ℂ) - log (1 + z / ((n : ℂ) + 1))
      = z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
        + (z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1))) := by
    push_cast
    ring
  rw [key]
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog_est : |Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹|
      ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
    have hdiv : Real.log ((n : ℝ) + 1) - Real.log n = Real.log (((n : ℝ) + 1) / n) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have l1 : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
      rw [hdiv]
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
      have he : ((n : ℝ) + 1) / n - 1 = 1 / n := by
        field_simp
        ring
      linarith
    have l2 : ((n : ℝ) + 1)⁻¹ ≤ Real.log ((n : ℝ) + 1) - Real.log n := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) by positivity)
      rw [Real.log_div hn0.ne' (by positivity)] at h
      have he : (n : ℝ) / ((n : ℝ) + 1) - 1 = -((n : ℝ) + 1)⁻¹ := by
        field_simp
        ring
      rw [he] at h
      linarith
    have hcomp : 1 / (n : ℝ) - ((n : ℝ) + 1)⁻¹ ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
      have he : 1 / (n : ℝ) - ((n : ℝ) + 1)⁻¹ = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
        field_simp
        ring
      rw [he, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [abs_le]
    constructor
    · have : (0 : ℝ) ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by positivity
      linarith
    · linarith
  calc ‖z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
        + (z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1)))‖
      ≤ ‖z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)‖
        + ‖z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1))‖ := norm_add_le _ _
    _ ≤ ‖z‖ * (2 * (1 / ((n : ℝ) + 1) ^ 2)) + ‖z‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
        apply _root_.add_le_add
        · rw [norm_mul, norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hlog_est (norm_nonneg z)
        · have hlt : ‖z / ((n : ℂ) + 1)‖ < 1 := lt_of_le_of_lt hw2 (by norm_num)
          have hb := norm_log_one_add_sub_self_le hlt
          rw [← norm_neg, neg_sub]
          calc ‖log (1 + z / ((n : ℂ) + 1)) - z / ((n : ℂ) + 1)‖
              ≤ ‖z / ((n : ℂ) + 1)‖ ^ 2 * (1 - ‖z / ((n : ℂ) + 1)‖)⁻¹ / 2 := hb
            _ ≤ ‖z / ((n : ℂ) + 1)‖ ^ 2 * 2 / 2 := by
                have h2 : (1 - ‖z / ((n : ℂ) + 1)‖)⁻¹ ≤ 2 := by
                  rw [← one_div]
                  have h3 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2)
                    (by linarith : (1 : ℝ) / 2 ≤ 1 - ‖z / ((n : ℂ) + 1)‖)
                  simpa using h3
                gcongr
            _ = ‖z / ((n : ℂ) + 1)‖ ^ 2 := by ring
            _ = ‖z‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
                rw [hw, div_pow]
                ring
    _ = (2 * ‖z‖ + ‖z‖ ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by ring
lemma exp_logGammaSeq {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    exp (logGammaSeq z n) = GammaSeq z n := by
  have hne : ∀ m : ℕ, z + (m : ℂ) ≠ 0 := by
    intro m h
    have hpos : 0 < (z + (m : ℂ)).re := by
      rw [add_re, natCast_re]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    simp [h] at hpos
  unfold logGammaSeq GammaSeq
  rw [exp_sub, exp_add, exp_sum]
  congr 1
  · congr 1
    · rw [natCast_log, cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), mul_comm z (log (n : ℂ))]
    · rw [natCast_log, exp_log (by exact_mod_cast n.factorial_ne_zero)]
  · exact Finset.prod_congr rfl fun m _ => exp_log (hne m)
lemma hasSum_digamma_of_re_pos {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasSum (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)
      (digamma z₀ + Real.eulerMascheroniConstant) := by
  set a : ℝ := min (z₀.re / 2) 1 with ha_def
  set R : ℝ := ‖z₀‖ + 1 with hR_def
  have ha : 0 < a := lt_min (by linarith) one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  set s : Set ℂ := {w : ℂ | a < w.re} ∩ {w : ℂ | ‖w‖ < R} with hs_def
  have hs_open : IsOpen s :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have haz : a < z₀.re := by
    rw [ha_def]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hz₀R : ‖z₀‖ < R := by rw [hR_def]; linarith
  have hz₀s : z₀ ∈ s := ⟨haz, hz₀R⟩
  have hmem : ∀ w ∈ s, a ≤ w.re ∧ ‖w‖ ≤ R := fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩
  have hre_pos : ∀ w ∈ s, 0 < w.re := fun w hw => lt_trans ha hw.1
  have hu : Summable (fun m : ℕ => (R + 1) / (a * ((m : ℝ) + 1) ^ 2)) := by
    refine (summable_one_div_natCast_add_one_sq.mul_left ((R + 1) / a)).congr fun m => ?_
    rw [mul_one_div, div_div]
  have hM : TendstoUniformlyOn
      (fun (N : ℕ) (w : ℂ) => ∑ m ∈ Finset.range N, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹))
      (fun (w : ℂ) => ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s :=
    tendstoUniformlyOn_tsum_nat hu fun m w hw =>
      norm_inv_add_one_sub_inv_le ha ha1 (hmem w hw).1 (hmem w hw).2 m
  have hM1 : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) => ∑ m ∈ Finset.range (n + 1), (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹))
      (fun (w : ℂ) => ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s := by
    intro u hu'
    exact (tendsto_add_atTop_nat 1).eventually (hM u hu')
  have hcR : Tendsto (fun n : ℕ => Real.log n - (harmonic n : ℝ) - ((n : ℝ) + 1)⁻¹) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    have h1 : Tendsto (fun n : ℕ => Real.log n - (harmonic n : ℝ)) atTop
        (𝓝 (-Real.eulerMascheroniConstant)) :=
      Real.tendsto_harmonic_sub_log.neg.congr fun n => by ring
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      apply Filter.Tendsto.inv_tendsto_atTop
      exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa using h1.sub h2
  have hcC : Tendsto (fun n : ℕ => ((Real.log n - (harmonic n : ℝ) - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ))
      atTop (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
    have h := (continuous_ofReal.tendsto (-Real.eulerMascheroniConstant)).comp hcR
    have hval : ((-Real.eulerMascheroniConstant : ℝ) : ℂ) = -(Real.eulerMascheroniConstant : ℂ) := by
      push_cast
      ring
    rw [← hval]
    exact h
  have hcU := hcC.tendstoUniformlyOn_const s
  have hF' : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) => (Real.log n : ℂ) - ∑ m ∈ Finset.range (n + 1), (w + m)⁻¹)
      (fun (w : ℂ) => -(Real.eulerMascheroniConstant : ℂ)
        + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s := by
    have hadd := hcU.add hM1
    refine hadd.congr ?_
    filter_upwards with n
    intro w hw
    simp only [Pi.add_apply]
    rw [Finset.sum_sub_distrib, sum_inv_natCast_add_one (n + 1)]
    push_cast [harmonic_succ]
    ring
  have hderiv : ∀ n : ℕ, ∀ x : ℂ, x ∈ s →
      HasDerivAt (fun w => logGammaSeq w n)
        ((Real.log n : ℂ) - ∑ m ∈ Finset.range (n + 1), (x + m)⁻¹) x := by
    intro n x hx
    have hre : 0 < x.re := hre_pos x hx
    have h1 : HasDerivAt (fun w : ℂ => w * (Real.log n : ℂ) + (Real.log (n !) : ℂ))
        ((Real.log n : ℂ)) x := (hasDerivAt_mul_const _).add_const _
    have h2 : HasDerivAt (fun w : ℂ => ∑ m ∈ Finset.range (n + 1), log (w + m))
        (∑ m ∈ Finset.range (n + 1), (x + m)⁻¹) x := by
      apply HasDerivAt.fun_sum
        (A := fun (m : ℕ) (w : ℂ) => log (w + m)) (A' := fun m : ℕ => (x + m)⁻¹)
      intro m _
      have hmem : x + (m : ℂ) ∈ slitPlane := by
        rw [mem_slitPlane_iff]
        left
        rw [add_re, natCast_re]
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      have hinner : HasDerivAt (fun w : ℂ => w + (m : ℂ)) 1 x := (hasDerivAt_id x).add_const _
      simpa using! (hasDerivAt_log hmem).comp x hinner
    simpa only [logGammaSeq] using! h1.sub h2
  have hptw : ∀ x : ℂ, x ∈ s →
      Tendsto (fun n => logGammaSeq x n) atTop (𝓝 (limUnder atTop (logGammaSeq x))) :=
    fun x hx => (cauchySeq_logGammaSeq (hre_pos x hx)).tendsto_limUnder
  have hkey : HasDerivAt (fun w => limUnder atTop (logGammaSeq w))
      (-(Real.eulerMascheroniConstant : ℂ)
        + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)) z₀ :=
    hasDerivAt_of_tendstoUniformlyOn hs_open hF'
      (Filter.Eventually.of_forall fun n x hx => hderiv n x hx) hptw hz₀s
  have hEq : ∀ w ∈ s, exp (limUnder atTop (logGammaSeq w)) = Gamma w := by
    intro w hw
    have h2 := (continuous_exp.tendsto _).comp (hptw w hw)
    have h3 : Tendsto (fun n => GammaSeq w n) atTop
        (𝓝 (exp (limUnder atTop (logGammaSeq w)))) := by
      apply h2.congr'
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact exp_logGammaSeq (hre_pos w hw) hn
    exact tendsto_nhds_unique h3 (GammaSeq_tendsto_Gamma w)
  have hGd : HasDerivAt Gamma (Gamma z₀ * (-(Real.eulerMascheroniConstant : ℂ)
      + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹))) z₀ := by
    have hexp := hkey.cexp
    rw [hEq z₀ hz₀s] at hexp
    exact hexp.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hs_open.mem_nhds hz₀s) fun w hw => (hEq w hw).symm)
  have hne : ∀ m : ℕ, z₀ ≠ -(m : ℂ) := by
    intro m h
    rw [h] at hz₀
    simp only [neg_re, natCast_re] at hz₀
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hdig : digamma z₀ = -(Real.eulerMascheroniConstant : ℂ)
      + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹) := by
    rw [digamma_def, logDeriv_apply, hGd.deriv, mul_div_cancel_left₀ _ (Gamma_ne_zero hne)]
  have hsm : Summable (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹) :=
    Summable.of_norm_bounded hu fun m =>
      norm_inv_add_one_sub_inv_le ha ha1 haz.le hz₀R.le m
  have ht : ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)
      = digamma z₀ + Real.eulerMascheroniConstant := by
    rw [hdig]
    ring
  exact ht ▸ hsm.hasSum
theorem hasSum_digamma {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))
      (digamma z + Real.eulerMascheroniConstant) := by
  suffices h : HasSum (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹)
      (digamma z + Real.eulerMascheroniConstant) by
    have e : (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))
        = fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹ := by
      funext m
      rw [one_div, one_div, add_comm (m : ℂ) z]
    rw [e]
    exact h
  obtain ⟨N, hN⟩ : ∃ N : ℕ, -(N : ℝ) < z.re :=
    ⟨⌈-z.re⌉₊ + 1, by have := Nat.le_ceil (-z.re); push_cast; linarith⟩
  induction N generalizing z with
  | zero =>
    apply hasSum_digamma_of_re_pos
    simpa using hN
  | succ N ih =>
    by_cases hcase : -(N : ℝ) < z.re
    · exact ih hz hcase
    ·
      have hz1 : ∀ n : ℕ, z + 1 ≠ -(n : ℂ) := by
        intro n hcon
        apply hz (n + 1)
        push_cast
        linear_combination hcon
      have hre1 : -(N : ℝ) < (z + 1).re := by
        rw [add_re, one_re]
        push_cast at hN
        linarith
      have hih := ih hz1 hre1
      rw [digamma_apply_add_one z hz] at hih
      have hzm : ∀ n : ℕ, z + (n : ℂ) ≠ 0 := fun n hcon => hz n (by linear_combination hcon)
      have hnorm_lb : ∀ n : ℕ, (n : ℝ) - ‖z‖ ≤ ‖z + n‖ := by
        intro n
        have h := norm_sub_norm_le (n : ℂ) (-z)
        rw [sub_neg_eq_add, norm_neg, norm_natCast] at h
        rw [show z + (n : ℂ) = (n : ℂ) + z from add_comm _ _]
        exact h
      have ha0 : Tendsto (fun n : ℕ => (z + (n : ℂ))⁻¹) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [norm_inv]
        apply Filter.Tendsto.inv_tendsto_atTop
        apply tendsto_atTop_mono hnorm_lb
        have h := tendsto_atTop_add_const_right atTop (-‖z‖) tendsto_natCast_atTop_atTop
        exact h.congr fun n => by ring
      have hts : Summable (fun n : ℕ => (z + (n : ℂ))⁻¹ - (z + ((n + 1 : ℕ) : ℂ))⁻¹) := by
        apply Summable.of_norm_bounded_eventually_nat
          (g := fun n : ℕ => 4 * (1 / ((n : ℝ) + 1) ^ 2))
          (summable_one_div_natCast_add_one_sq.mul_left _)
        filter_upwards [eventually_ge_atTop ⌈2 * ‖z‖ + 1⌉₊] with n hn
        have hnR : 2 * ‖z‖ + 1 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
        have hz0 : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
        have hb1 : ((n : ℝ) + 1) / 2 ≤ ‖z + n‖ := le_trans (by linarith) (hnorm_lb n)
        have hb2 : ((n : ℝ) + 1) / 2 ≤ ‖z + ((n + 1 : ℕ) : ℂ)‖ := by
          refine le_trans ?_ (hnorm_lb (n + 1))
          push_cast
          linarith
        have hid : (z + (n : ℂ))⁻¹ - (z + ((n + 1 : ℕ) : ℂ))⁻¹
            = ((z + n) * (z + ((n + 1 : ℕ) : ℂ)))⁻¹ := by
          have h1 := hzm n
          have h2 := hzm (n + 1)
          field_simp
          push_cast
          ring
        rw [hid, norm_inv, norm_mul,
          show (4 : ℝ) * (1 / ((n : ℝ) + 1) ^ 2)
            = ((((n : ℝ) + 1) / 2) * (((n : ℝ) + 1) / 2))⁻¹ by field_simp; ring]
        gcongr
      have htel := hasSum_sub_succ_of_tendsto_zero ha0 hts
      simp only [Nat.cast_zero, add_zero] at htel
      have hfin := hih.sub htel
      have e2 : (fun n : ℕ => (((n : ℂ) + 1)⁻¹ - (z + 1 + n)⁻¹)
            - ((z + (n : ℂ))⁻¹ - (z + ((n + 1 : ℕ) : ℂ))⁻¹))
          = fun n : ℕ => ((n : ℂ) + 1)⁻¹ - (z + n)⁻¹ := by
        funext n
        push_cast
        ring
      rw [e2] at hfin
      convert! hfin using 1
      ring
set_option maxHeartbeats 1200000 in
theorem exists_norm_digamma_le_log {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖digamma z‖ ≤ C * Real.log (|z.im| + 2) := by
  set c : ℝ := min a 1 with hc_def
  have hc : 0 < c := lt_min ha one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set D : ℝ := |Real.eulerMascheroniConstant| + 2 / c + (|b| + 2) / c with hD_def
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D / Real.log 2 + 2 / c, ?_, fun z hza hzb => ?_⟩
  · have h1 : 0 ≤ D / Real.log 2 := div_nonneg hD0 hlog2.le
    have h2 : 0 < 2 / c := by positivity
    linarith
  have hre : 0 < z.re := lt_of_lt_of_le ha hza
  have hzc : c ≤ z.re := le_trans (min_le_left _ _) hza
  have hb0 : 0 < b := lt_of_lt_of_le hre hzb
  have hpoles : ∀ n : ℕ, z ≠ -(n : ℂ) := by
    intro n h
    rw [h] at hre
    simp only [neg_re, natCast_re] at hre
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hsum : HasSum (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - (z + n)⁻¹)
      (digamma z + Real.eulerMascheroniConstant) := by
    have h := hasSum_digamma hpoles
    have e : (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))
        = fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹ := by
      funext m
      rw [one_div, one_div, add_comm (m : ℂ) z]
    rwa [e] at h
  set N : ℕ := ⌈|z.im|⌉₊ + 1 with hN_def
  have him0 : (0 : ℝ) ≤ |z.im| := abs_nonneg _
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNim : |z.im| ≤ (N : ℝ) := by
    rw [hN_def]
    push_cast
    have := Nat.le_ceil |z.im|
    linarith
  have hNle : (N : ℝ) ≤ |z.im| + 2 := by
    rw [hN_def]
    push_cast
    have := Nat.ceil_lt_add_one him0
    linarith
  set L : ℝ := Real.log (|z.im| + 2) with hL_def
  have hL2 : Real.log 2 ≤ L := by
    rw [hL_def]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hmaj : Summable (fun m : ℕ => (‖z‖ + 1) / (c * ((m : ℝ) + 1) ^ 2)) := by
    refine (summable_one_div_natCast_add_one_sq.mul_left ((‖z‖ + 1) / c)).congr fun m => ?_
    rw [mul_one_div, div_div]
  have hnormsum : Summable (fun n : ℕ => ‖((n : ℂ) + 1)⁻¹ - (z + n)⁻¹‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (fun n => norm_inv_add_one_sub_inv_le hc hc1 hzc (le_refl ‖z‖) n) hmaj
  have hhead : ∑ n ∈ Finset.range N, ‖((n : ℂ) + 1)⁻¹ - (z + n)⁻¹‖
      ≤ 2 / c + 2 / c * L := by
    calc ∑ n ∈ Finset.range N, ‖((n : ℂ) + 1)⁻¹ - (z + n)⁻¹‖
        ≤ ∑ n ∈ Finset.range N, 2 / (c * ((n : ℝ) + 1)) :=
          Finset.sum_le_sum fun n _ => norm_inv_add_one_sub_inv_le' hc hc1 hzc n
      _ = 2 / c * ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ => by rw [← div_div, div_eq_mul_inv]
      _ = 2 / c * ((harmonic N : ℚ) : ℝ) := by rw [sum_inv_natCast_add_one_real]
      _ ≤ 2 / c * (1 + Real.log N) :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)
      _ ≤ 2 / c * (1 + L) := by
          have h3 : Real.log N ≤ L := by
            rw [hL_def]
            exact Real.log_le_log hNpos hNle
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 / c + 2 / c * L := by ring
  have hshift_norm : Summable (fun i : ℕ => ‖(((i + N : ℕ) : ℂ) + 1)⁻¹ - (z + (i + N : ℕ))⁻¹‖) :=
    (summable_nat_add_iff N).mpr hnormsum
  have hshift_maj : Summable (fun i : ℕ => (‖z‖ + 1) / (c * (((i + N : ℕ) : ℝ) + 1) ^ 2)) :=
    (summable_nat_add_iff N).mpr hmaj
  have htail : ‖∑' i : ℕ, ((((i + N : ℕ) : ℂ) + 1)⁻¹ - (z + (i + N : ℕ))⁻¹)‖
      ≤ (b + 2) / c := by
    have hz_norm : ‖z‖ ≤ b + |z.im| := by
      have h1 : ‖z‖ ≤ |z.re| + |z.im| := norm_le_abs_re_add_abs_im z
      have h2 : |z.re| = z.re := abs_of_pos hre
      linarith
    have hN_key : ‖z‖ + 1 ≤ (b + 2) * (N : ℝ) := by
      have h1 : b * 1 ≤ b * (N : ℝ) := mul_le_mul_of_nonneg_left hN1R hb0.le
      have h2 : (b + 2) * (N : ℝ) = b * N + 2 * N := by ring
      rw [h2]
      linarith
    calc ‖∑' i : ℕ, ((((i + N : ℕ) : ℂ) + 1)⁻¹ - (z + (i + N : ℕ))⁻¹)‖
        ≤ ∑' i : ℕ, ‖(((i + N : ℕ) : ℂ) + 1)⁻¹ - (z + (i + N : ℕ))⁻¹‖ :=
          norm_tsum_le_tsum_norm hshift_norm
      _ ≤ ∑' i : ℕ, (‖z‖ + 1) / (c * (((i + N : ℕ) : ℝ) + 1) ^ 2) :=
          hshift_norm.tsum_le_tsum
            (fun i => norm_inv_add_one_sub_inv_le hc hc1 hzc (le_refl ‖z‖) (i + N)) hshift_maj
      _ = (‖z‖ + 1) / c * ∑' i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 := by
          rw [← tsum_mul_left]
          exact tsum_congr fun i => by rw [mul_one_div, div_div]
      _ ≤ (‖z‖ + 1) / c * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (tsum_one_div_natCast_add_add_one_sq_le hN1)
            (by positivity)
      _ = ((‖z‖ + 1) * (N : ℝ)⁻¹) / c := by ring
      _ ≤ (b + 2) / c := by
          have h2 : (‖z‖ + 1) * (N : ℝ)⁻¹ ≤ b + 2 := by
            rw [← div_eq_mul_inv, div_le_iff₀ hNpos]
            linarith
          gcongr
  have hsplit : (∑ n ∈ Finset.range N, (((n : ℂ) + 1)⁻¹ - (z + n)⁻¹))
      + ∑' i : ℕ, ((((i + N : ℕ) : ℂ) + 1)⁻¹ - (z + (i + N : ℕ))⁻¹)
      = ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + n)⁻¹) :=
    hsum.summable.sum_add_tsum_nat_add N
  have h5 : ‖∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + n)⁻¹)‖
      ≤ (2 / c + 2 / c * L) + (b + 2) / c := by
    rw [← hsplit]
    refine le_trans (norm_add_le _ _) ?_
    exact _root_.add_le_add (le_trans (norm_sum_le _ _) hhead) htail
  have hdig_eq : digamma z = (∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + n)⁻¹))
      - (Real.eulerMascheroniConstant : ℂ) := by
    rw [hsum.tsum_eq]
    ring
  have h7 : ‖digamma z‖
      ≤ |Real.eulerMascheroniConstant| + ((2 / c + 2 / c * L) + (b + 2) / c) := by
    rw [hdig_eq]
    refine le_trans (norm_sub_le _ _) ?_
    have h8 : ‖((Real.eulerMascheroniConstant : ℝ) : ℂ)‖ = |Real.eulerMascheroniConstant| := by
      rw [norm_real, Real.norm_eq_abs]
    rw [h8]
    linarith [h5]
  have habs : D ≤ D / Real.log 2 * L := by
    calc D = D / Real.log 2 * Real.log 2 := by field_simp
      _ ≤ D / Real.log 2 * L :=
          mul_le_mul_of_nonneg_left hL2 (div_nonneg hD0 hlog2.le)
  have hb_abs : (b + 2) / c ≤ (|b| + 2) / c := by
    gcongr
    exact le_abs_self b
  have hexpand : (D / Real.log 2 + 2 / c) * L = D / Real.log 2 * L + 2 / c * L := by ring
  rw [hexpand]
  linarith [h7, habs, hb_abs]
end Complex
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_logDeriv_gammaFactor_le_log_of_even :
    exists C : Real, 0 < C ∧
      forall {N : Nat} {chi : DirichletCharacter Complex N},
        DirichletCharacter.Even chi ->
          forall {s : Complex}, 1 < s.re -> s.re ≤ 2 ->
            ‖logDeriv chi.gammaFactor s‖ ≤
              C * Real.log (|s.im| + 2) := by
  obtain ⟨D, hDPos, hD⟩ :=
    Complex.exists_norm_digamma_le_log
      (a := (1 : Real) / 2) (b := 1) (by norm_num)
  let C : Real := Real.log Real.pi / Real.log 2 + D
  have hLogPi : 0 < Real.log Real.pi :=
    Real.log_pos ((by norm_num : (1 : Real) < 3).trans Real.pi_gt_three)
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCPos : 0 < C := by
    dsimp [C]
    positivity
  refine Exists.intro C (And.intro hCPos ?_)
  intro N chi hEven s hsLower hsUpper
  have hPositive : 0 < s.re := lt_trans zero_lt_one hsLower
  have hArgumentLower : (1 : Real) / 2 ≤ (s / 2).re := by
    rw [Complex.div_ofNat_re]
    linarith
  have hArgumentUpper : (s / 2).re ≤ 1 := by
    rw [Complex.div_ofNat_re]
    linarith
  have hDigamma := hD (s / 2) hArgumentLower hArgumentUpper
  have hDigammaLog :
      ‖Complex.digamma (s / 2)‖ ≤
        D * Real.log (|s.im| + 2) :=
    hDigamma.trans
      (mul_le_mul_of_nonneg_left
        (log_abs_im_div_two_add_two_le s) hDPos.le)
  have hCore :=
    norm_logDeriv_gammaFactor_le_log_of_formula hDPos
      (logDeriv_gammaFactor_of_even hEven hPositive) hDigammaLog
  exact hCore.2
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_logDeriv_gammaFactor_le_log_of_odd :
    exists C : Real, 0 < C ∧
      forall {N : Nat} {chi : DirichletCharacter Complex N},
        DirichletCharacter.Odd chi ->
          forall {s : Complex}, 1 < s.re -> s.re ≤ 2 ->
            ‖logDeriv chi.gammaFactor s‖ ≤
              C * Real.log (|s.im| + 2) := by
  obtain ⟨D, hDPos, hD⟩ :=
    Complex.exists_norm_digamma_le_log
      (a := 1) (b := (3 : Real) / 2) (by norm_num)
  let C : Real := Real.log Real.pi / Real.log 2 + D
  have hLogPi : 0 < Real.log Real.pi :=
    Real.log_pos ((by norm_num : (1 : Real) < 3).trans Real.pi_gt_three)
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCPos : 0 < C := by
    dsimp [C]
    positivity
  refine Exists.intro C (And.intro hCPos ?_)
  intro N chi hOdd s hsLower hsUpper
  have hPositive : 0 < s.re := lt_trans zero_lt_one hsLower
  have hArgumentLower : 1 ≤ ((s + 1) / 2).re := by
    rw [Complex.div_ofNat_re, Complex.add_re]
    norm_num
    linarith
  have hArgumentUpper : ((s + 1) / 2).re ≤ (3 : Real) / 2 := by
    rw [Complex.div_ofNat_re, Complex.add_re]
    norm_num
    linarith
  have hDigamma := hD ((s + 1) / 2) hArgumentLower hArgumentUpper
  have hDigammaLog :
      ‖Complex.digamma ((s + 1) / 2)‖ ≤
        D * Real.log (|s.im| + 2) :=
    hDigamma.trans
      (mul_le_mul_of_nonneg_left
        (log_abs_im_add_one_div_two_add_two_le s) hDPos.le)
  have hCore :=
    norm_logDeriv_gammaFactor_le_log_of_formula hDPos
      (logDeriv_gammaFactor_of_odd hOdd hPositive) hDigammaLog
  exact hCore.2
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_logDeriv_gammaFactor_le_log :
    exists C : Real, 0 < C ∧
      forall {N : Nat} (chi : DirichletCharacter Complex N) {s : Complex},
        1 < s.re -> s.re ≤ 2 ->
          ‖logDeriv chi.gammaFactor s‖ ≤
            C * Real.log (|s.im| + 2) := by
  obtain ⟨Ceven, hCevenPos, hCeven⟩ :=
    exists_norm_logDeriv_gammaFactor_le_log_of_even
  obtain ⟨Codd, hCoddPos, hCodd⟩ :=
    exists_norm_logDeriv_gammaFactor_le_log_of_odd
  refine Exists.intro (Ceven + Codd) (And.intro (add_pos hCevenPos hCoddPos) ?_)
  intro N chi s hsLower hsUpper
  have hLogNonneg : 0 ≤ Real.log (|s.im| + 2) := by
    apply Real.log_nonneg
    linarith [abs_nonneg s.im]
  rcases chi.even_or_odd with hEven | hOdd
  · calc
      ‖logDeriv chi.gammaFactor s‖ ≤
          Ceven * Real.log (|s.im| + 2) :=
        hCeven hEven hsLower hsUpper
      _ ≤ (Ceven + Codd) * Real.log (|s.im| + 2) :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right hCoddPos.le) hLogNonneg
  · calc
      ‖logDeriv chi.gammaFactor s‖ ≤
          Codd * Real.log (|s.im| + 2) :=
        hCodd hOdd hsLower hsUpper
      _ ≤ (Ceven + Codd) * Real.log (|s.im| + 2) :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hCevenPos.le) hLogNonneg
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem logDeriv_symmetricCompletedLFunction_one_sub
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (s : Complex) :
    logDeriv (symmetricCompletedLFunction chi) (1 - s) =
      -logDeriv (symmetricCompletedLFunction chi⁻¹) s := by
  have hFunction :
      (fun w : Complex => symmetricCompletedLFunction chi (1 - w)) =
        fun w : Complex =>
          chi.rootNumber * symmetricCompletedLFunction chi⁻¹ w := by
    funext w
    exact symmetricCompletedLFunction_one_sub hPrimitive w
  have hLeft :
      logDeriv (fun w : Complex => symmetricCompletedLFunction chi (1 - w)) s =
        -logDeriv (symmetricCompletedLFunction chi) (1 - s) := by
    have hComp := logDeriv_comp
      (f := symmetricCompletedLFunction chi)
      (g := fun w : Complex => 1 - w)
      (x := s)
      ((differentiable_symmetricCompletedLFunction hchi).differentiableAt)
      (by fun_prop)
    simpa [Function.comp_def] using hComp
  have hRight :
      logDeriv
          (fun w : Complex =>
            chi.rootNumber * symmetricCompletedLFunction chi⁻¹ w) s =
        logDeriv (symmetricCompletedLFunction chi⁻¹) s :=
    logDeriv_const_mul s chi.rootNumber
      (BombieriVinogradov.primitive_rootNumber_ne_zero hPrimitive)
  have hLogDerivEquality :
      logDeriv (fun w : Complex => symmetricCompletedLFunction chi (1 - w)) s =
        logDeriv
          (fun w : Complex =>
            chi.rootNumber * symmetricCompletedLFunction chi⁻¹ w) s :=
    congrArg (fun f : Complex -> Complex => logDeriv f s) hFunction
  calc
    logDeriv (symmetricCompletedLFunction chi) (1 - s) =
        -logDeriv
          (fun w : Complex => symmetricCompletedLFunction chi (1 - w)) s := by
      rw [hLeft]
      ring
    _ = -logDeriv
          (fun w : Complex =>
            chi.rootNumber * symmetricCompletedLFunction chi⁻¹ w) s := by
      rw [hLogDerivEquality]
    _ = -logDeriv (symmetricCompletedLFunction chi⁻¹) s := by
      rw [hRight]
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem analyticOrderNatAt_symmetricCompletedLFunction_one_sub
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (s : Complex) :
    analyticOrderNatAt (symmetricCompletedLFunction chi) (1 - s) =
      analyticOrderNatAt (symmetricCompletedLFunction chi⁻¹) s := by
  let reflect : Complex -> Complex := fun w => 1 - w
  have hReflectAnalytic : AnalyticAt Complex reflect s := by
    fun_prop
  have hReflectDeriv : deriv reflect s ≠ 0 := by
    simp [reflect]
  have hCompositionOrder :=
    analyticOrderAt_comp_of_deriv_ne_zero
      (f := symmetricCompletedLFunction chi) (g := reflect) (z₀ := s)
      hReflectAnalytic hReflectDeriv
  have hCompositionOrderNat :
      analyticOrderNatAt
          (fun w : Complex => symmetricCompletedLFunction chi (1 - w)) s =
        analyticOrderNatAt (symmetricCompletedLFunction chi) (1 - s) := by
    simpa [analyticOrderNatAt, reflect, Function.comp_def] using
      congrArg ENat.toNat hCompositionOrder
  have hInverseNe : chi⁻¹ ≠ 1 :=
    BombieriVinogradov.DirichletCharacter.inv_ne_one_of_ne_one hchi
  have hInverseAnalytic :
      AnalyticAt Complex (symmetricCompletedLFunction chi⁻¹) s :=
    (differentiable_symmetricCompletedLFunction hInverseNe).analyticAt s
  have hRootNe := BombieriVinogradov.primitive_rootNumber_ne_zero hPrimitive
  have hRootOrder :
      analyticOrderAt (fun _w : Complex => chi.rootNumber) s = 0 :=
    analyticAt_const.analyticOrderAt_eq_zero.mpr hRootNe
  have hProductOrder :
      analyticOrderAt
          (fun w : Complex =>
            chi.rootNumber * symmetricCompletedLFunction chi⁻¹ w) s =
        analyticOrderAt (symmetricCompletedLFunction chi⁻¹) s := by
    change analyticOrderAt
        ((fun _w : Complex => chi.rootNumber) *
          symmetricCompletedLFunction chi⁻¹) s = _
    rw [analyticOrderAt_mul analyticAt_const hInverseAnalytic, hRootOrder, zero_add]
  have hProductOrderNat :
      analyticOrderNatAt
          (fun w : Complex =>
            chi.rootNumber * symmetricCompletedLFunction chi⁻¹ w) s =
        analyticOrderNatAt (symmetricCompletedLFunction chi⁻¹) s := by
    simpa [analyticOrderNatAt] using congrArg ENat.toNat hProductOrder
  have hFunctions :
      (fun w : Complex => symmetricCompletedLFunction chi (1 - w)) =
        fun w : Complex =>
          chi.rootNumber * symmetricCompletedLFunction chi⁻¹ w := by
    funext w
    exact symmetricCompletedLFunction_one_sub hPrimitive w
  calc
    analyticOrderNatAt (symmetricCompletedLFunction chi) (1 - s) =
        analyticOrderNatAt
          (fun w : Complex => symmetricCompletedLFunction chi (1 - w)) s :=
      hCompositionOrderNat.symm
    _ = analyticOrderNatAt
          (fun w : Complex =>
            chi.rootNumber * symmetricCompletedLFunction chi⁻¹ w) s := by
      rw [hFunctions]
    _ = analyticOrderNatAt (symmetricCompletedLFunction chi⁻¹) s :=
      hProductOrderNat
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem logDeriv_symmetricNormalization
    {N : Nat} [NeZero N] (s : Complex) :
    logDeriv (fun z : Complex => (N : Complex) ^ (z / 2)) s =
      (Real.log N : Complex) / 2 := by
  have hN : (N : Complex) ≠ 0 := by
    exact_mod_cast NeZero.ne N
  rw [logDeriv_apply,
    Complex.deriv_const_cpow (f := fun z : Complex => z / 2) (by fun_prop)]
  simp [hN, Complex.natCast_log]
  ring
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem logDeriv_symmetricCompletedLFunction_eq_three_factors
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) {s : Complex} (hs : 1 < s.re) :
    logDeriv (symmetricCompletedLFunction chi) s =
      (Real.log N : Complex) / 2 +
        (logDeriv chi.LFunction s + logDeriv chi.gammaFactor s) := by
  have hPositive : 0 < s.re := lt_trans zero_lt_one hs
  have hHalfPlane : {z : Complex | 0 < z.re} ∈ nhds s :=
    (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hPositive
  have hEventually :
      symmetricCompletedLFunction chi =ᶠ[nhds s]
        fun z : Complex =>
          (N : Complex) ^ (z / 2) *
            (chi.LFunction z * chi.gammaFactor z) := by
    filter_upwards [hHalfPlane] with z hz
    rw [symmetricCompletedLFunction,
      DirichletCharacter.completedLFunction_eq_LFunction_mul_gammaFactor_of_re_pos
        chi hz]
  have hCongruent :
      logDeriv (symmetricCompletedLFunction chi) s =
        logDeriv
          (fun z : Complex =>
            (N : Complex) ^ (z / 2) *
              (chi.LFunction z * chi.gammaFactor z)) s :=
    (logDeriv_congr_nhds hEventually).self_of_nhds
  have hN : (N : Complex) ≠ 0 := by
    exact_mod_cast NeZero.ne N
  have hNormalizationNe : (N : Complex) ^ (s / 2) ≠ 0 := by
    simp [hN]
  have hNormalizationDifferentiable :
      DifferentiableAt Complex (fun z : Complex => (N : Complex) ^ (z / 2)) s :=
    ((differentiable_id.div_const (2 : Complex)).const_cpow (.inl hN)).differentiableAt
  have hLFunctionNe : chi.LFunction s ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re
      chi (.inl hchi) hs.le
  have hLFunctionDifferentiable :
      DifferentiableAt Complex chi.LFunction s :=
    DirichletCharacter.differentiableAt_LFunction chi s (.inr hchi)
  have hGammaNe : chi.gammaFactor s ≠ 0 :=
    DirichletCharacter.gammaFactor_ne_zero_of_re_pos chi hPositive
  have hGammaDifferentiable : DifferentiableAt Complex chi.gammaFactor s :=
    DirichletCharacter.differentiableAt_gammaFactor_of_re_pos chi hPositive
  have hProductNe : chi.LFunction s * chi.gammaFactor s ≠ 0 :=
    mul_ne_zero hLFunctionNe hGammaNe
  have hOuter :=
    logDeriv_mul s hNormalizationNe hProductNe
      hNormalizationDifferentiable
      (hLFunctionDifferentiable.mul hGammaDifferentiable)
  have hInner :=
    logDeriv_mul s hLFunctionNe hGammaNe
      hLFunctionDifferentiable hGammaDifferentiable
  calc
    logDeriv (symmetricCompletedLFunction chi) s =
        logDeriv
          (fun z : Complex =>
            (N : Complex) ^ (z / 2) *
              (chi.LFunction z * chi.gammaFactor z)) s := hCongruent
    _ = logDeriv (fun z : Complex => (N : Complex) ^ (z / 2)) s +
        logDeriv (fun z : Complex => chi.LFunction z * chi.gammaFactor z) s :=
      hOuter
    _ = (Real.log N : Complex) / 2 +
        (logDeriv chi.LFunction s + logDeriv chi.gammaFactor s) := by
      rw [hInner, logDeriv_symmetricNormalization]
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov
theorem exists_divisorZeroIndex₀_val_eq_of_apply_eq_zero
    {f : Complex → Complex} (hf : Differentiable Complex f)
    (hnot : exists w : Complex, f w ≠ 0) {z : Complex}
    (hz : z ≠ 0) (hfz : f z = 0) :
    exists p : Complex.Hadamard.divisorZeroIndex₀ f (Set.univ : Set Complex),
      Complex.Hadamard.divisorZeroIndex₀_val p = z := by
  have hnotTop : analyticOrderAt f z ≠ ⊤ :=
    Complex.Hadamard.analyticOrderAt_ne_top_of_exists_ne_zero hf hnot z
  have hOrderNe : analyticOrderNatAt f z ≠ 0 := by
    intro hOrder
    have hENat : (analyticOrderNatAt f z : ENat) = 0 := by
      simp [hOrder]
    have hOrderZero : analyticOrderAt f z = 0 := by
      have hCast : (analyticOrderNatAt f z : ENat) = analyticOrderAt f z :=
        Nat.cast_analyticOrderNatAt (f := f) (z₀ := z) hnotTop
      simpa [hCast] using hENat
    have hAnalytic : AnalyticAt Complex f z :=
      Differentiable.analyticAt (f := f) hf z
    exact ((hAnalytic.analyticOrderAt_eq_zero).1 hOrderZero) hfz
  have hCardPos :
      0 < (Complex.Hadamard.divisorZeroIndex₀_fiberFinset (f := f) z).card := by
    have hCard :=
      Complex.Hadamard.divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt
        (hf := hf) (z₀ := z) hz
    have hOrderPos : 0 < analyticOrderNatAt f z := Nat.pos_of_ne_zero hOrderNe
    simpa [hCard] using hOrderPos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hCardPos
  exact Exists.intro p
    ((Complex.Hadamard.mem_divisorZeroIndex₀_fiberFinset
      (f := f) (z₀ := z) p).1 hp)
end BombieriVinogradov
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_completedZeroIndex_of_LFunction_eq_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {s : Complex} (hs : 0 < s.re)
    (hzero : chi.LFunction s = 0) :
    exists p : SymmetricCompletedZeroIndex chi,
      Complex.Hadamard.divisorZeroIndex₀_val p = s := by
  have hCompleted :=
    DirichletCharacter.completedLFunction_eq_LFunction_mul_gammaFactor_of_re_pos
      chi hs
  rw [hzero, zero_mul] at hCompleted
  have hSymmetric : symmetricCompletedLFunction chi s = 0 := by
    rw [symmetricCompletedLFunction, hCompleted, mul_zero]
  have hsNe : s ≠ 0 := by
    intro hsZero
    rw [hsZero] at hs
    norm_num at hs
  have hEntire := differentiable_symmetricCompletedLFunction hchi
  have hNonzero : exists w : Complex,
      symmetricCompletedLFunction chi w ≠ 0 :=
    Exists.intro 0
      (symmetricCompletedLFunction_zero_ne_zero hchi hPrimitive)
  exact BombieriVinogradov.exists_divisorZeroIndex₀_val_eq_of_apply_eq_zero
    hEntire hNonzero hsNe hSymmetric
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_mem_criticalStripZeroTruncation_of_LFunction_eq_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {s : Complex} (hsPos : 0 < s.re) (hsLt : s.re < 1)
    {T : Real} (hsHeight : |s.im| < T) (hzero : chi.LFunction s = 0) :
    exists p, p ∈ criticalStripZeroTruncation chi T ∧
      Complex.Hadamard.divisorZeroIndex₀_val p = s := by
  obtain ⟨p, hp⟩ :=
    exists_completedZeroIndex_of_LFunction_eq_zero
      hchi hPrimitive hsPos hzero
  refine Exists.intro p (And.intro ?_ hp)
  rw [mem_criticalStripZeroTruncation_iff, hp]
  exact And.intro hsPos (And.intro hsLt hsHeight)
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.DirichletCharacter
theorem inv_eq_self_of_sq_eq_one {N : Nat} [NeZero N]
    (chi : _root_.DirichletCharacter Complex N) (hchi : chi ^ 2 = 1) :
    chi⁻¹ = chi := by
  have hProduct : chi * chi = 1 := by
    simpa [pow_two] using hchi
  exact (eq_inv_of_mul_eq_one_left hProduct).symm
end BombieriVinogradov.DirichletCharacter
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem analyticOrderNatAt_symmetricCompletedLFunction_eq_LFunction
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) {s : Complex} (hs : 0 < s.re) :
    analyticOrderNatAt (symmetricCompletedLFunction chi) s =
      analyticOrderNatAt chi.LFunction s := by
  have hHalfPlane : {z : Complex | 0 < z.re} ∈ nhds s :=
    (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hs
  have hEventually :
      symmetricCompletedLFunction chi =ᶠ[nhds s]
        fun z : Complex =>
          (N : Complex) ^ (z / 2) *
            (chi.LFunction z * chi.gammaFactor z) := by
    filter_upwards [hHalfPlane] with z hz
    rw [symmetricCompletedLFunction,
      DirichletCharacter.completedLFunction_eq_LFunction_mul_gammaFactor_of_re_pos
        chi hz]
  have hN : (N : Complex) ≠ 0 := by
    exact_mod_cast NeZero.ne N
  have hNormalizationAnalytic :
      AnalyticAt Complex (fun z : Complex => (N : Complex) ^ (z / 2)) s :=
    ((differentiable_id.div_const (2 : Complex)).const_cpow (.inl hN)).analyticAt s
  have hLFunctionAnalytic : AnalyticAt Complex chi.LFunction s :=
    (DirichletCharacter.differentiable_LFunction hchi).analyticAt s
  have hGammaAnalytic : AnalyticAt Complex chi.gammaFactor s := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hHalfPlane] with z hz
    exact DirichletCharacter.differentiableAt_gammaFactor_of_re_pos chi hz
  have hNormalizationNe : (N : Complex) ^ (s / 2) ≠ 0 := by
    simp [hN]
  have hGammaNe : chi.gammaFactor s ≠ 0 :=
    DirichletCharacter.gammaFactor_ne_zero_of_re_pos chi hs
  have hNormalizationOrder :
      analyticOrderAt (fun z : Complex => (N : Complex) ^ (z / 2)) s = 0 :=
    hNormalizationAnalytic.analyticOrderAt_eq_zero.mpr hNormalizationNe
  have hGammaOrder : analyticOrderAt chi.gammaFactor s = 0 :=
    hGammaAnalytic.analyticOrderAt_eq_zero.mpr hGammaNe
  have hProductOrder :
      analyticOrderAt
          (fun z : Complex =>
            (N : Complex) ^ (z / 2) *
              (chi.LFunction z * chi.gammaFactor z)) s =
        analyticOrderAt chi.LFunction s := by
    change analyticOrderAt
        ((fun z : Complex => (N : Complex) ^ (z / 2)) *
          (chi.LFunction * chi.gammaFactor)) s = _
    rw [analyticOrderAt_mul hNormalizationAnalytic
      (hLFunctionAnalytic.mul hGammaAnalytic)]
    rw [analyticOrderAt_mul hLFunctionAnalytic hGammaAnalytic]
    rw [hNormalizationOrder, hGammaOrder, zero_add, add_zero]
  have hProductOrderNat :
      analyticOrderNatAt
          (fun z : Complex =>
            (N : Complex) ^ (z / 2) *
              (chi.LFunction z * chi.gammaFactor z)) s =
        analyticOrderNatAt chi.LFunction s := by
    simpa [analyticOrderNatAt] using congrArg ENat.toNat hProductOrder
  have hCompletedOrderNat :
      analyticOrderNatAt (symmetricCompletedLFunction chi) s =
        analyticOrderNatAt
          (fun z : Complex =>
            (N : Complex) ^ (z / 2) *
              (chi.LFunction z * chi.gammaFactor z)) s := by
    simpa [analyticOrderNatAt] using
      congrArg ENat.toNat (analyticOrderAt_congr hEventually)
  exact hCompletedOrderNat.trans hProductOrderNat
end BombieriVinogradov.SiegelWalfisz
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem analyticOrderNatAt_LFunction_one_sub_of_quadratic
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (hSquare : chi ^ 2 = 1) {beta : Complex}
    (hBetaPos : 0 < beta.re) (hBetaLt : beta.re < 1) :
    analyticOrderNatAt chi.LFunction (1 - beta) =
      analyticOrderNatAt chi.LFunction beta := by
  have hReflectPos : 0 < (1 - beta).re := by
    change 0 < 1 - beta.re
    linarith
  have hOrderSymmetry :=
    analyticOrderNatAt_symmetricCompletedLFunction_one_sub
      hchi hPrimitive beta
  have hInvSelf :=
    BombieriVinogradov.DirichletCharacter.inv_eq_self_of_sq_eq_one
      chi hSquare
  rw [hInvSelf] at hOrderSymmetry
  calc
    analyticOrderNatAt chi.LFunction (1 - beta) =
        analyticOrderNatAt (symmetricCompletedLFunction chi) (1 - beta) :=
      (analyticOrderNatAt_symmetricCompletedLFunction_eq_LFunction
        hchi hReflectPos).symm
    _ = analyticOrderNatAt (symmetricCompletedLFunction chi) beta :=
      hOrderSymmetry
    _ = analyticOrderNatAt chi.LFunction beta :=
      analyticOrderNatAt_symmetricCompletedLFunction_eq_LFunction
        hchi hBetaPos
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def exceptionalZeroValues : Option Complex -> Finset Complex
  | none => {}
  | some beta => {beta, 1 - beta}
@[simp]
theorem mem_exceptionalZeroValues_iff
    {exceptional : Option Complex} {rho : Complex} :
    Membership.mem (exceptionalZeroValues exceptional) rho <->
      Not (IsRetainedZero exceptional rho) := by
  cases exceptional with
  | none =>
    simp [exceptionalZeroValues, IsRetainedZero]
  | some beta =>
    simp only [exceptionalZeroValues, Finset.mem_insert,
      Finset.mem_singleton, IsRetainedZero]
    tauto
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def explicitFormulaIntegrand {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (x : Nat) (s : Complex) : Complex :=
  logDeriv chi.LFunction s * (-((x : Complex) ^ s / s))
end BombieriVinogradov.SiegelWalfisz
end
end
section
section
open Complex Set Topology
open scoped Interval
variable {z w : ℂ} {c : ℝ}
namespace Rectangle
end Rectangle
def RectangleBorder (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]
lemma mem_Rect {z w : ℂ} (zRe_lt_wRe : z.re ≤ w.re) (zIm_lt_wIm : z.im ≤ w.im) (p : ℂ) :
    p ∈ Rectangle z w ↔
      z.re ≤ p.re ∧ p.re ≤ w.re ∧ z.im ≤ p.im ∧ p.im ≤ w.im := by
  rw [Rectangle, uIcc_of_le zRe_lt_wRe, uIcc_of_le zIm_lt_wIm]
  exact and_assoc
lemma rectangleBorder_subset_rectangle (z w : ℂ) : RectangleBorder z w ⊆ Rectangle z w := by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h := hx
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩
lemma rectangleBorder_disjoint_singleton {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder, Set.mem_union, not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2, fun hc ↦ h.1 hc.1⟩, fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩
lemma rectangle_mem_nhds_iff {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (Set.uIoo z.re w.re) ×ℂ (Set.uIoo z.im w.im) := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, Complex.interior_reProdIm, uIoo, uIcc,
    interior_Icc]
lemma mapsTo_rectangle_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp, by simp [hx]⟩
lemma mapsTo_rectangle_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp, by simp [hx]⟩
lemma mapsTo_rectangle_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp [hx], by simp⟩
lemma mapsTo_rectangle_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp [hx], by simp⟩
lemma mapsTo_rectangleBorder_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]
lemma mapsTo_rectangleBorder_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]
lemma mapsTo_rectangleBorder_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]
lemma mapsTo_rectangleBorder_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]
end
end
section
section
open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}
noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)
noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)
noncomputable def HIntegral' (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    (1 / (2 * π * I)) • HIntegral f x₁ x₂ y
noncomputable def VIntegral' (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    (1 / (2 * π * I)) • VIntegral f x y₁ y₂
lemma HIntegral_symm :
    HIntegral f x₁ x₂ y = -HIntegral f x₂ x₁ y := integral_symm _ _
noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im
noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * π * I)) • RectangleIntegral f z w
abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s
theorem HolomorphicOn.vanishesOnRectangle [CompleteSpace E]
    {U : Set ℂ} (f_holo : HolomorphicOn f U)
    (hU : Rectangle z w ⊆ U) :
    RectangleIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)
theorem RectangleIntegral_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral f z w = RectangleIntegral g z w := by
  unfold RectangleIntegral VIntegral
  congrm ?_ - ?_ + I • ?_ - I • ?_
  all_goals refine integral_congr fun _ _ ↦ h ?_
  · exact Or.inl <| Or.inl <| Or.inl ⟨by simpa, by simp⟩
  · exact Or.inl <| Or.inr ⟨by simpa, by simp⟩
  · exact Or.inr ⟨by simp, by simpa⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨by simp, by simpa⟩
theorem RectangleIntegral'_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral' f z w = RectangleIntegral' g z w := by
  rw [RectangleIntegral', RectangleIntegral_congr h]
def RectangleBorderIntegrable (f : ℂ → E) (z w : ℂ) : Prop :=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im
theorem RectangleBorderIntegrable.add {f g : ℂ → E}
    (hf : RectangleBorderIntegrable f z w) (hg : RectangleBorderIntegrable g z w) :
    RectangleIntegral (f + g) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  have h₁ := intervalIntegral.integral_add hf.1 hg.1
  have h₂ := intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃ := intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄ := intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  module
omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorder_integrable (hf : ContinuousOn f (RectangleBorder z w)) :
    RectangleBorderIntegrable f z w :=
  ⟨(hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_re z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_re z w)).intervalIntegrable⟩
omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderIntegrable (hf : ContinuousOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w :=
  ContinuousOn.rectangleBorder_integrable (hf.mono (rectangleBorder_subset_rectangle z w))
theorem HolomorphicOn.rectangleBorderIntegrable (hf : HolomorphicOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w := hf.continuousOn.rectangleBorderIntegrable
theorem RectangleIntegral.translate (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral (fun s => f (s - p)) z w = RectangleIntegral f (z - p) (w - p) := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]
theorem RectangleIntegral.translate' (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral' (fun s => f (s - p)) z w = RectangleIntegral' f (z - p) (w - p) := by
  simp_rw [RectangleIntegral', RectangleIntegral.translate]
lemma Complex.inv_re_add_im : (x + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_def, div_eq_mul_inv]
  congr <;> simp [conj_ofReal, normSq] <;> ring
lemma sq_add_sq_ne_zero (hy : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  linarith [sq_nonneg x, sq_pos_iff.mpr hy]
lemma continuous_self_div_sq_add_sq (hy : y ≠ 0) :
    Continuous fun x => x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const) (fun _ => sq_add_sq_ne_zero hy)
lemma integral_self_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
    Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let f (x : ℝ) : ℝ := Real.log (x ^ 2 + y ^ 2) / 2
  have e1 {x} := HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
  have e2 {x} : HasDerivAt f (x / (x ^ 2 + y ^ 2)) x := by
    convert! (e1.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have e3 : deriv f = fun x => x / (x ^ 2 + y ^ 2) := funext (fun _ => e2.deriv)
  have e4 : Continuous (deriv f) := by simpa only [e3] using continuous_self_div_sq_add_sq hy
  simp_rw [← e2.deriv]
  exact integral_deriv_eq_sub (fun _ _ => e2.differentiableAt) (e4.intervalIntegrable _ _)
lemma integral_const_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) = Real.arctan (x₂ / y) - Real.arctan (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right, ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  exact integral_congr fun x _ => by
    field_simp
    ring
lemma integral_const_div_self_add_im (hy : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
    A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2) -
    A * I * (Real.arctan (x₂ / y) - Real.arctan (x₁ / y)) := by
  have e1 {x : ℝ} : A / (x + y * I) = A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2) := by
    ring_nf
    simp_rw [inv_re_add_im]
    ring
  have e2 : IntervalIntegrable (fun x ↦ A * x / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul (continuous_ofReal.comp (continuous_self_div_sq_add_sq hy))
  have e3 : IntervalIntegrable (fun x ↦ A * I * y / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) (fun x => ?_)
    norm_cast
    exact sq_add_sq_ne_zero hy
  simp_rw [integral_congr (fun _ _ => e1), integral_sub e2 e3, mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_self_div_sq_add_sq hy, integral_const_div_sq_add_sq hy]
lemma integral_const_div_re_add_self (hx : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
    A / I * (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 - Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
    A / I * I * (Real.arctan (y₂ / -x) - Real.arctan (y₁ / -x)) := by
  have l1 {y : ℝ} : A / (x + y * I) = A / I / (y + ↑(-x) * I) := by
    have e1 : x + y * I ≠ 0 := by
      contrapose! hx
      simpa using congr_arg re hx
    have e2 : y + I * ↑(-x) ≠ 0 := by
      contrapose! hx
      simpa using congr_arg im hx
    field_simp [*]
    push_cast
    ring_nf
    simp
  have l2 : -x ≠ 0 := by rwa [neg_ne_zero]
  simp_rw [l1, integral_const_div_self_add_im l2]
lemma ResidueTheoremAtOrigin' {z w c : ℂ}
    (h1 : z.re < 0) (h2 : z.im < 0) (h3 : 0 < w.re) (h4 : 0 < w.im) :
    RectangleIntegral (fun s => c / s) z w = 2 * I * π * c := by
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  rw [integral_const_div_re_add_self h1.ne, integral_const_div_re_add_self h3.ne.symm]
  rw [integral_const_div_self_add_im h2.ne, integral_const_div_self_add_im h4.ne.symm]
  have l1 : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have l3 := arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4 : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have l6 := arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
  have r1 : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have r3 := arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
  have r4 : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have r6 := arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
  ring_nf
  simp only [one_div, inv_I, mul_neg, neg_mul, I_sq, neg_neg, arctan_neg, ofReal_neg,
    sub_neg_eq_add]
  rw [l1, l3, l4, l6, r1, r3, r4, r6]
  ring_nf
  simp only [I_sq, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_div, ofReal_neg, ofReal_one]
  ring_nf
theorem ResidueTheoremInRectangle
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) :
    RectangleIntegral' (fun s => c / (s - p)) z w = c := by
  simp only [rectangle_mem_nhds_iff, uIoo_of_le zRe_le_wRe, uIoo_of_le zIm_le_wIm,
    mem_reProdIm, mem_Ioo] at pInRectInterior
  rw [RectangleIntegral.translate', RectangleIntegral']
  have : 1 / (2 * ↑π * I) * (2 * I * ↑π * c) = c := by
    field_simp
  rwa [ResidueTheoremAtOrigin']
  all_goals simp [*]
def HasSimplePolesOn (f : ℂ → ℂ) (s : Set ℂ) : Prop :=
  ∀ z ∈ s, (-1 : ℤ) ≤ meromorphicOrderAt f z
noncomputable def residue (f : ℂ → ℂ) (z₀ : ℂ) : ℂ :=
  Filter.limUnder (nhdsWithin z₀ {z₀}ᶜ) (fun z ↦ (z - z₀) * f z)
noncomputable def sumResiduesIn (f : ℂ → ℂ) (S : Set ℂ) : ℂ :=
  ∑' z : S, residue f z
lemma residue_eq_of_tendsto {f : ℂ → ℂ} {p c : ℂ}
    (h : Filter.Tendsto (fun z ↦ (z - p) * f z) (nhdsWithin p {p}ᶜ) (nhds c)) :
    residue f p = c := by
  unfold residue
  exact h.limUnder_eq
lemma simplePole_sub_residue_isBigO_one {f : ℂ → ℂ} {p : ℂ}
    (hf : MeromorphicAt f p) (hord : meromorphicOrderAt f p = (-1 : ℤ)) :
    (f - (fun z ↦ residue f p / (z - p))) =O[nhdsWithin p {p}ᶜ] (1 : ℂ → ℂ) := by
  obtain ⟨g, hg_analytic, hg_ne, hg_eq⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hord
  have hres : residue f p = g p :=
    residue_eq_of_tendsto (hg_analytic.continuousAt.continuousWithinAt.tendsto.congr'
      (show (fun z ↦ (z - p) * f z) =ᶠ[nhdsWithin p {p}ᶜ] g from by
        filter_upwards [hg_eq, self_mem_nhdsWithin] with z hz hz_ne
        simp [hz, sub_ne_zero.mpr hz_ne]).symm)
  have hdslope : (fun z ↦ (z - p)⁻¹ * (g z - g p)) =O[nhdsWithin p {p}ᶜ] (1 : ℂ → ℂ) := by
    have hcont : ContinuousAt (dslope g p) p :=
      continuousAt_dslope_same.2 hg_analytic.differentiableAt
    have hbig : dslope g p =O[nhds p] (1 : ℂ → ℂ) :=
      hcont.norm.isBoundedUnder_le.isBigO_one ℂ
    have hbig_ne : dslope g p =O[nhdsWithin p {p}ᶜ] (1 : ℂ → ℂ) :=
      IsBigO.mono hbig inf_le_left
    simpa [slope] using! hbig_ne.congr' (dslope_eventuallyEq_slope_nhdsNE (f := g) (a := p)) .rfl
  refine hdslope.congr' ?_ .rfl
  filter_upwards [hg_eq, self_mem_nhdsWithin] with z hz hz_ne
  simp [hz, hres, div_eq_mul_inv, sub_eq_add_neg]; ring
private lemma intervalIntegral_congr_ae_of_codiscreteWithin_along_path
    {f g : ℂ → ℂ} {R : Set ℂ}
    (heq : {s : ℂ | f s = g s} ∈ Filter.codiscreteWithin R)
    {a b : ℝ} {p : ℝ → ℂ}
    (hp_an : AnalyticOnNhd ℝ p (Set.uIcc a b))
    (hp_nonconst : ∀ x ∈ Set.uIcc a b, ¬Filter.EventuallyConst p (nhds x))
    (hp_maps : Set.MapsTo p (Set.uIcc a b) R) :
    ∫ x in a..b, f (p x) = ∫ x in a..b, g (p x) := by
  refine intervalIntegral.integral_congr_ae_restrict (μ := volume) ?_
  apply ae_restrict_le_codiscreteWithin measurableSet_uIoc
  change {x : ℝ | f (p x) = g (p x)} ∈ Filter.codiscreteWithin (Set.uIoc a b)
  simpa [Set.preimage] using Filter.codiscreteWithin_mono Set.uIoc_subset_uIcc
    (hp_an.preimage_mem_codiscreteWithin hp_nonconst
      (Filter.codiscreteWithin_mono
        (by intro s hs; rcases hs with ⟨x, hx, rfl⟩; exact hp_maps hx) heq))
private lemma meromorphicOrderAt_eq_neg_one_of_simplePole
    {f : ℂ → ℂ} {U : Set ℂ} {p : ℂ}
    (hpU : p ∈ U)
    (hf_simple : HasSimplePolesOn f U)
    (hpneg : meromorphicOrderAt f p < 0) :
    meromorphicOrderAt f p = (-1 : ℤ) := by
  lift meromorphicOrderAt f p to ℤ using hpneg.ne_top with n hn
  have hsimple : (-1 : ℤ) ≤ n := WithTop.coe_le_coe.mp (hn ▸ hf_simple p hpU)
  have hneg : n < 0 := by exact_mod_cast hpneg
  have hn1 : n = -1 := by omega
  simp [hn1]
private lemma residue_toMeromorphicNFOn_eq_residue
    {f : ℂ → ℂ} {U : Set ℂ} {p : ℂ}
    (hpU : p ∈ U)
    (hf_mero : MeromorphicOn f U)
    (hf_simple : HasSimplePolesOn f U)
    (hpneg : meromorphicOrderAt f p < 0) :
    residue (toMeromorphicNFOn f U) p = residue f p := by
  have hmero : MeromorphicAt f p := hf_mero p hpU
  have h_exists : ∃ c, Filter.Tendsto (fun z : ℂ ↦ (z - p) * f z) (nhdsWithin p ({p}ᶜ)) (nhds c) := by
    have hmul_mero : MeromorphicAt (fun z : ℂ ↦ (z - p) * f z) p :=
      (by fun_prop : MeromorphicAt (fun z : ℂ ↦ z - p) p).mul hmero
    have hmul_nonneg : 0 ≤ meromorphicOrderAt (fun z : ℂ ↦ (z - p) * f z) p := by
      change 0 ≤ meromorphicOrderAt ((fun z ↦ z - p) * f) p
      rw [meromorphicOrderAt_mul (by fun_prop : MeromorphicAt (fun z : ℂ ↦ z - p) p) hmero,
        meromorphicOrderAt_id_sub_const,
        meromorphicOrderAt_eq_neg_one_of_simplePole hpU hf_simple hpneg]
      norm_num
    exact tendsto_nhds_of_meromorphicOrderAt_nonneg hmul_mero hmul_nonneg
  have h_tendsto : Filter.Tendsto (fun z : ℂ ↦ (z - p) * f z) (nhdsWithin p ({p}ᶜ)) (nhds (residue f p)) := by
    simpa [residue] using tendsto_nhds_limUnder h_exists
  have h_eq :
      (fun z ↦ (z - p) * toMeromorphicNFOn f U z) =ᶠ[nhdsWithin p ({p}ᶜ)]
        (fun z ↦ (z - p) * f z) := by
    filter_upwards [hf_mero.toMeromorphicNFOn_eq_self_on_nhdsNE hpU] with z hz
    simp [hz]
  exact residue_eq_of_tendsto
    (h_tendsto.congr' h_eq.symm)
private lemma horizontalPath_not_eventuallyConst (h : ℝ) (x : ℝ) :
    ¬Filter.EventuallyConst (fun r : ℝ ↦ (r : ℂ) + (h : ℂ) * Complex.I) (nhds x) := by
  intro hc
  obtain ⟨c, hc⟩ := Filter.eventuallyConst_iff_exists_eventuallyEq.1 hc
  have hpath : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + (h : ℂ) * Complex.I) 1 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((h : ℂ) * Complex.I)
  have hconst : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + (h : ℂ) * Complex.I) 0 x :=
    (hasDerivAt_const x c).congr_of_eventuallyEq hc
  exact one_ne_zero (hpath.unique hconst)
lemma verticalPath_not_eventuallyConst (r : ℝ) (x : ℝ) :
    ¬Filter.EventuallyConst (fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * Complex.I) (nhds x) := by
  intro hc
  obtain ⟨c, hc⟩ := Filter.eventuallyConst_iff_exists_eventuallyEq.1 hc
  have hpath : HasDerivAt (fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * Complex.I) Complex.I x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I).const_add (r : ℂ)
  have hconst : HasDerivAt (fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * Complex.I) 0 x :=
    (hasDerivAt_const x c).congr_of_eventuallyEq hc
  exact Complex.I_ne_zero (hpath.unique hconst)
private lemma HIntegral_congr_codiscreteWithin {f g : ℂ → ℂ} {R : Set ℂ} {a b c : ℝ}
    (h_eq : {s : ℂ | f s = g s} ∈ Filter.codiscreteWithin R)
    (hmaps : ∀ x ∈ Set.uIcc a b, (↑x + ↑c * Complex.I) ∈ R) :
    HIntegral f a b c = HIntegral g a b c := by
  unfold HIntegral
  exact intervalIntegral_congr_ae_of_codiscreteWithin_along_path h_eq
    (by intro x _; exact (Complex.ofRealCLM.analyticAt x).add analyticAt_const)
    (fun x _ ↦ horizontalPath_not_eventuallyConst c x) hmaps
private lemma VIntegral_congr_codiscreteWithin {f g : ℂ → ℂ} {R : Set ℂ} {c a b : ℝ}
    (h_eq : {s : ℂ | f s = g s} ∈ Filter.codiscreteWithin R)
    (hmaps : ∀ y ∈ Set.uIcc a b, (↑c + ↑y * Complex.I) ∈ R) :
    VIntegral f c a b = VIntegral g c a b := by
  unfold VIntegral; simp only [smul_eq_mul]; congr 1
  exact intervalIntegral_congr_ae_of_codiscreteWithin_along_path h_eq
    (by intro y _; exact analyticAt_const.add ((Complex.ofRealCLM.analyticAt y).mul analyticAt_const))
    (fun x _ ↦ verticalPath_not_eventuallyConst c x) hmaps
private lemma rectangleIntegral'_toMeromorphicNFOn_eq {f : ℂ → ℂ} {z w : ℂ}
    (f_mero : MeromorphicOn f (Rectangle z w)) :
    RectangleIntegral' f z w = RectangleIntegral' (toMeromorphicNFOn f (Rectangle z w)) z w := by
  classical
  let R : Set ℂ := Rectangle z w
  let fNF : ℂ → ℂ := toMeromorphicNFOn f R
  have h_eq : {s : ℂ | f s = fNF s} ∈ Filter.codiscreteWithin R := by
    simpa [Filter.EventuallyEq, Filter.Eventually, fNF] using
      (toMeromorphicNFOn_eqOn_codiscrete (f := f) (U := R) f_mero)
  have hbot := HIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_left_im z w)
  have htop := HIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_right_im z w)
  have hright := VIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_right_re z w)
  have hleft := VIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_left_re z w)
  unfold RectangleIntegral'; congr 1; unfold RectangleIntegral
  rw [hbot, htop, hright, hleft]
private lemma principalPart_meromorphicOn {R : Set ℂ} {polesFin : Finset ℂ} {c : ℂ → ℂ} :
    MeromorphicOn (fun s ↦ ∑ p ∈ polesFin, c p / (s - p)) R := by
  intro x _
  refine MeromorphicAt.fun_sum (G := fun p s ↦ c p / (s - p)) ?_
  intro p _
  exact (analyticAt_const.meromorphicAt.div
    ((analyticAt_id.sub analyticAt_const).meromorphicAt))
private lemma sub_principalPart_analyticAt_of_not_mem_poles
    {f : ℂ → ℂ} {polesFin : Finset ℂ} {x : ℂ}
    (h_nf : MeromorphicNFAt f x)
    (hxnp : x ∉ polesFin)
    (hxneg : 0 ≤ meromorphicOrderAt f x) :
    AnalyticAt ℂ (f - fun s ↦ ∑ p ∈ polesFin, residue f p / (s - p)) x := by
  have h_f_analytic : AnalyticAt ℂ f x :=
    h_nf.meromorphicOrderAt_nonneg_iff_analyticAt.1 hxneg
  have h_principal_analytic : AnalyticAt ℂ (fun s ↦ ∑ p ∈ polesFin, residue f p / (s - p)) x := by
    refine Finset.analyticAt_fun_sum polesFin ?_
    intro p hp
    have hxp : x ≠ p := by
      intro heq
      subst heq
      exact hxnp hp
    have : AnalyticAt ℂ (fun z : ℂ ↦ residue f p / (z - p)) x := by
      fun_prop (disch := exact sub_ne_zero.mpr hxp)
    simpa using this
  exact h_f_analytic.sub h_principal_analytic
private lemma meromorphicOrderAt_sub_principalPart_nonneg
    {f : ℂ → ℂ} {polesFin : Finset ℂ} {p : ℂ}
    (hpFin : p ∈ polesFin)
    (h_mero : MeromorphicAt f p)
    (h_ord : meromorphicOrderAt f p = -1) :
    0 ≤ meromorphicOrderAt (f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) p := by
  have hcore : (f - fun z ↦ residue f p / (z - p)) =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) := by
    exact simplePole_sub_residue_isBigO_one h_mero h_ord
  let rest : ℂ → ℂ := fun z ↦ ∑ q ∈ polesFin.erase p, residue f q / (z - q)
  have hrest_cont : ContinuousAt rest p := by
    dsimp [rest]
    refine tendsto_finsetSum _ (fun q hq ↦ ?_)
    have hpq : p - q ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hq).1.symm
    have h_cont : ContinuousAt (fun z : ℂ ↦ residue f q / (z - q)) p := by
      fun_prop (disch := exact hpq)
    exact h_cont
  have hrest : rest =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) := by
    have hbig : rest =O[nhds p] (1 : ℂ → ℂ) :=
      hrest_cont.norm.isBoundedUnder_le.isBigO_one ℂ
    exact IsBigO.mono hbig inf_le_left
  have hraw_big : (f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) := by
    have htmp : (fun z : ℂ ↦ (f z - residue f p / (z - p)) - rest z) =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) :=
      hcore.sub hrest
    have hdecomp : (f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) =
        (fun z : ℂ ↦ (f z - residue f p / (z - p)) - rest z) := by
      funext z
      dsimp [rest]
      rw [← Finset.add_sum_erase (s := polesFin) (f := fun q ↦ residue f q / (z - q)) hpFin]
      simp [sub_eq_add_neg, add_assoc, add_comm]
    simpa [hdecomp, rest] using htmp
  by_contra hneg
  have hnorm : Filter.Tendsto (fun z : ℂ ↦ ‖(f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) z‖) (nhdsWithin p ({p}ᶜ)) Filter.atTop := by
    rw [tendsto_norm_atTop_iff_cobounded]
    exact tendsto_cobounded_of_meromorphicOrderAt_neg (not_le.mp hneg)
  exact (Filter.not_isBoundedUnder_of_tendsto_atTop hnorm) hraw_big.isBoundedUnder_le
private lemma holoPart_holomorphicOn {f : ℂ → ℂ} {z w : ℂ}
    (f_mero : MeromorphicOn f (Rectangle z w))
    (f_simple_poles : HasSimplePolesOn f (Rectangle z w))
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite) :
    HolomorphicOn (toMeromorphicNFOn (toMeromorphicNFOn f (Rectangle z w) -
      fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) (Rectangle z w)) (Rectangle z w) := by
  classical
  let R := Rectangle z w
  let poles := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin := f_poles_finite.toFinset
  let fNF := toMeromorphicNFOn f R
  let principalPart := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  let holoPart := toMeromorphicNFOn (fNF - principalPart) R
  have h_fNF_mero : MeromorphicOn fNF R := by
    simpa [fNF] using
      (meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R)).meromorphicOn
  have h_principalPart_mero : MeromorphicOn principalPart R := principalPart_meromorphicOn
  have h_raw_mero : MeromorphicOn (fNF - principalPart) R := h_fNF_mero.sub h_principalPart_mero
  intro x hx
  have h_raw_nonneg : 0 ≤ meromorphicOrderAt (fNF - principalPart) x := by
    by_cases hxp : x ∈ poles
    · have hpFin : x ∈ polesFin := by simpa [polesFin, poles] using hxp
      have hord : meromorphicOrderAt f x = (-1 : ℤ) :=
        meromorphicOrderAt_eq_neg_one_of_simplePole hxp.1 f_simple_poles hxp.2
      have hordNF : meromorphicOrderAt fNF x = (-1 : ℤ) := by
        rw [show meromorphicOrderAt fNF x = meromorphicOrderAt f x by
          simpa [fNF] using
            (meromorphicOrderAt_toMeromorphicNFOn (f := f) (U := R) f_mero hxp.1)]
        exact hord
      exact meromorphicOrderAt_sub_principalPart_nonneg hpFin (h_fNF_mero x hxp.1) hordNF
    · have hxnp : x ∉ polesFin := by
        intro h
        exact hxp (by simpa [polesFin, poles] using h)
      have h_fNF_nonneg : 0 ≤ meromorphicOrderAt fNF x := by
        rw [show meromorphicOrderAt fNF x = meromorphicOrderAt f x by
          simpa [fNF] using
            (meromorphicOrderAt_toMeromorphicNFOn (f := f) (U := R) f_mero hx)]
        exact le_of_not_gt fun hxneg => hxp ⟨hx, hxneg⟩
      have h_fNF_nf : MeromorphicNFAt fNF x := by
        simpa [fNF] using
          (meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R) hx)
      exact (sub_principalPart_analyticAt_of_not_mem_poles h_fNF_nf hxnp h_fNF_nonneg).meromorphicOrderAt_nonneg
  have h_nf : MeromorphicNFAt holoPart x := by
    simpa [holoPart] using
      (meromorphicNFOn_toMeromorphicNFOn (f := fNF - principalPart) (U := R) hx)
  have h_ord :
      meromorphicOrderAt holoPart x = meromorphicOrderAt (fNF - principalPart) x := by
    simpa [holoPart] using
      (meromorphicOrderAt_toMeromorphicNFOn (f := fNF - principalPart) (U := R) h_raw_mero hx)
  exact (h_nf.meromorphicOrderAt_nonneg_iff_analyticAt.1 (h_ord.symm ▸ h_raw_nonneg)).differentiableAt.differentiableWithinAt
private lemma principalPart_borderIntegrable {f : ℂ → ℂ} {z w : ℂ}
    (f_no_poles_boundary : Disjoint (RectangleBorder z w) {z | meromorphicOrderAt f z < 0})
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite) :
    RectangleBorderIntegrable (fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) z w := by
  classical
  let R := Rectangle z w
  let poles := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin := f_poles_finite.toFinset
  let fNF := toMeromorphicNFOn f R
  let principalPart := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  refine ContinuousOn.rectangleBorder_integrable ?_
  refine continuousOn_finsetSum _ ?_
  intro p hp s hs
  have hsp : s ≠ p := fun hsp => Set.disjoint_right.mp f_no_poles_boundary
    ((by simpa [polesFin, poles] using hp : p ∈ poles).2) (hsp ▸ hs)
  have : ContinuousAt (fun z : ℂ ↦ residue fNF p / (z - p)) s := by
    fun_prop (disch := exact sub_ne_zero.mpr hsp)
  exact this.continuousWithinAt
private lemma rectangle_mem_nhds_of_interior {z w p : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (hpR : p ∈ Rectangle z w) (hpnot : p ∉ RectangleBorder z w) :
    Rectangle z w ∈ nhds p := by
  rw [mem_Rect zRe_le_wRe zIm_le_wIm] at hpR
  have hp_re_left : z.re < p.re :=
    lt_of_le_of_ne hpR.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.2.2.1, hpR.2.2.2, zIm_le_wIm, mem_reProdIm])
  have hp_re_right : p.re < w.re :=
    lt_of_le_of_ne hpR.2.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.2.2.1, hpR.2.2.2, zIm_le_wIm, mem_reProdIm])
  have hp_im_left : z.im < p.im :=
    lt_of_le_of_ne hpR.2.2.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.1, hpR.2.1, zRe_le_wRe, mem_reProdIm])
  have hp_im_right : p.im < w.im :=
    lt_of_le_of_ne hpR.2.2.2 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.1, hpR.2.1, zRe_le_wRe, mem_reProdIm])
  rw [rectangle_mem_nhds_iff, mem_reProdIm, Set.uIoo_of_le zRe_le_wRe, Set.uIoo_of_le zIm_le_wIm]
  exact ⟨⟨hp_re_left, hp_re_right⟩, ⟨hp_im_left, hp_im_right⟩⟩
private lemma sum_div_rectangleBorderIntegrable {z w : ℂ} {S : Finset ℂ}
    (hS_disjoint : Disjoint (RectangleBorder z w) S) (c : ℂ → ℂ) :
    RectangleBorderIntegrable (fun s ↦ ∑ p ∈ S, c p / (s - p)) z w := by
  refine ContinuousOn.rectangleBorder_integrable ?_
  refine continuousOn_finsetSum _ ?_
  intro p hp s hs
  have hsp : s ≠ p := fun hsp => Set.disjoint_right.mp hS_disjoint hp (hsp ▸ hs)
  have : ContinuousAt (fun z : ℂ ↦ c p / (z - p)) s := by
    fun_prop (disch := exact sub_ne_zero.mpr hsp)
  exact this.continuousWithinAt
private lemma rectangleIntegral'_sum_div_sub {z w : ℂ} (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    {S : Finset ℂ} (hS_subset : (S : Set ℂ) ⊆ Rectangle z w)
    (hS_disjoint : Disjoint (RectangleBorder z w) S)
    (c : ℂ → ℂ) :
    RectangleIntegral' (fun s ↦ ∑ p ∈ S, c p / (s - p)) z w = ∑ p ∈ S, c p := by
  classical
  have h_partial_border : ∀ (S' : Finset ℂ), S' ⊆ S → RectangleBorderIntegrable (fun s ↦ ∑ p ∈ S', c p / (s - p)) z w := by
    intro S' hS'
    exact sum_div_rectangleBorderIntegrable (Disjoint.mono_right hS' hS_disjoint) c
  have h_term_integral : ∀ {p : ℂ}, p ∈ S → RectangleIntegral' (fun s ↦ c p / (s - p)) z w = c p :=
    fun {p} hp => ResidueTheoremInRectangle zRe_le_wRe zIm_le_wIm
      (rectangle_mem_nhds_of_interior zRe_le_wRe zIm_le_wIm
        (hS_subset hp) (Set.disjoint_right.mp hS_disjoint hp))
  have h_partial_integral :
      ∀ (S' : Finset ℂ), S' ⊆ S →
        RectangleIntegral' (fun s ↦ ∑ p ∈ S', c p / (s - p)) z w =
          ∑ p ∈ S', c p := by
    intro S' hS'
    revert hS'
    refine Finset.induction_on S' ?_ ?_
    · intro _
      simp [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral]
    · intro a S' ha ih hS'
      obtain ⟨haFin, hSsub⟩ := Finset.insert_subset_iff.mp hS'
      have hterm_border :
          RectangleBorderIntegrable (fun s ↦ c a / (s - a)) z w :=
        by simpa using h_partial_border ({a} : Finset ℂ) (Finset.singleton_subset_iff.mpr haFin)
      have hfun :
          (fun s ↦ ∑ p ∈ insert a S', c p / (s - p)) =
            (fun s ↦ c a / (s - a)) +
              (fun s ↦ ∑ p ∈ S', c p / (s - p)) := by
        funext s; simp [Finset.sum_insert, ha]
      have h_add_primed :
          RectangleIntegral' ((fun s ↦ c a / (s - a)) + (fun s ↦ ∑ p ∈ S', c p / (s - p))) z w =
            RectangleIntegral' (fun s ↦ c a / (s - a)) z w +
              RectangleIntegral' (fun s ↦ ∑ p ∈ S', c p / (s - p)) z w := by
        unfold RectangleIntegral'
        rw [RectangleBorderIntegrable.add hterm_border (h_partial_border S' hSsub), smul_add]
      rw [hfun, h_add_primed, h_term_integral haFin, ih hSsub, Finset.sum_insert ha]
  exact h_partial_integral S (by intro p hp; exact hp)
private lemma toMeromorphicNFOn_add_integral {f : ℂ → ℂ} {z w : ℂ}
    (f_mero : MeromorphicOn f (Rectangle z w))
    (f_no_poles_boundary : Disjoint (RectangleBorder z w) {z | meromorphicOrderAt f z < 0})
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite)
    (f_simple_poles : HasSimplePolesOn f (Rectangle z w)) :
    RectangleIntegral' (toMeromorphicNFOn f (Rectangle z w)) z w =
      RectangleIntegral' (toMeromorphicNFOn (toMeromorphicNFOn f (Rectangle z w) -
        fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) (Rectangle z w)) z w +
      RectangleIntegral' (fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) z w := by
  let R : Set ℂ := Rectangle z w
  let poles : Set ℂ := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin : Finset ℂ := f_poles_finite.toFinset
  let fNF : ℂ → ℂ := toMeromorphicNFOn f R
  let principalPart : ℂ → ℂ := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  let holoPart : ℂ → ℂ := toMeromorphicNFOn (fNF - principalPart) R
  have h_holoPart_border : RectangleBorderIntegrable holoPart z w :=
    (holoPart_holomorphicOn f_mero f_simple_poles f_poles_finite).rectangleBorderIntegrable
  have h_fNF_eq :
      Set.EqOn fNF (holoPart + principalPart) (RectangleBorder z w) := by
    intro s hs
    have hsR : s ∈ R := rectangleBorder_subset_rectangle z w hs
    have hsnp : s ∉ poles := fun hsp => Set.disjoint_right.mp f_no_poles_boundary hsp.2 hs
    have hraw_analytic : AnalyticAt ℂ (fNF - principalPart) s := by
      have h_fNF_nonneg : 0 ≤ meromorphicOrderAt fNF s := by
        rw [show meromorphicOrderAt fNF s = meromorphicOrderAt f s by
          simpa [fNF] using
            (meromorphicOrderAt_toMeromorphicNFOn (f := f) (U := R) f_mero hsR)]
        exact le_of_not_gt fun hsneg => hsnp ⟨hsR, hsneg⟩
      exact sub_principalPart_analyticAt_of_not_mem_poles
        (by simpa [fNF] using meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R) hsR)
        (fun h => hsnp (by simpa [polesFin, poles] using h))
        h_fNF_nonneg
    have hs_eq : holoPart s = (fNF - principalPart) s := by
      rw [show holoPart = toMeromorphicNFOn (fNF - principalPart) R by rfl]
      have h_fNF_mero : MeromorphicOn fNF R := by
        simpa [fNF] using (meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R)).meromorphicOn
      have hf_sub_mero : MeromorphicOn (fNF - principalPart) R :=
        h_fNF_mero.sub principalPart_meromorphicOn
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (f := fNF - principalPart) (U := R) hf_sub_mero hsR]
      exact congr_fun (toMeromorphicNFAt_eq_self.2 hraw_analytic.meromorphicNFAt) s
    calc
      fNF s = (fNF - principalPart) s + principalPart s := by simp
      _ = holoPart s + principalPart s := by rw [← hs_eq]
  rw [RectangleIntegral'_congr h_fNF_eq, RectangleIntegral',
    RectangleBorderIntegrable.add h_holoPart_border
      (principalPart_borderIntegrable f_no_poles_boundary f_poles_finite), smul_add]
lemma RectangleIntegral'_eq_sumResiduesIn {f : ℂ → ℂ} {z w : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (f_mero : MeromorphicOn f (Rectangle z w))
    (f_no_poles_boundary : Disjoint (RectangleBorder z w) {z | meromorphicOrderAt f z < 0})
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite)
    (f_simple_poles : HasSimplePolesOn f (Rectangle z w)) :
    RectangleIntegral' f z w = sumResiduesIn f (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}) := by
  let R : Set ℂ := Rectangle z w
  let poles : Set ℂ := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin : Finset ℂ := f_poles_finite.toFinset
  let fNF : ℂ → ℂ := toMeromorphicNFOn f R
  let principalPart : ℂ → ℂ := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  let holoPart : ℂ → ℂ := toMeromorphicNFOn (fNF - principalPart) R
  have h_residue_congr : sumResiduesIn f poles = sumResiduesIn fNF poles := by
    rw [sumResiduesIn, sumResiduesIn]
    apply tsum_congr
    intro p
    exact (residue_toMeromorphicNFOn_eq_residue p.2.1 f_mero f_simple_poles p.2.2).symm
  have h_principalPart_integral : RectangleIntegral' principalPart z w = sumResiduesIn fNF poles := by
    have h_sum : RectangleIntegral' principalPart z w = ∑ p ∈ polesFin, residue fNF p := by
      apply rectangleIntegral'_sum_div_sub zRe_le_wRe zIm_le_wIm
      · intro p hp
        dsimp [polesFin, poles, R] at hp
        simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hp
        exact hp.1
      · exact Disjoint.mono_right (by rw [f_poles_finite.coe_toFinset]; exact Set.inter_subset_right) f_no_poles_boundary
    rw [h_sum]
    have h_eq_poles : poles = ↑polesFin := by
      dsimp [poles, polesFin, R]
      exact f_poles_finite.coe_toFinset.symm
    rw [sumResiduesIn, h_eq_poles,
      tsum_fintype (f := fun p : (polesFin : Set ℂ) => residue fNF p),
      ← Finset.sum_coe_sort polesFin]; rfl
  calc
    RectangleIntegral' f z w = RectangleIntegral' fNF z w := rectangleIntegral'_toMeromorphicNFOn_eq f_mero
    _ = RectangleIntegral' holoPart z w + RectangleIntegral' principalPart z w :=
      toMeromorphicNFOn_add_integral f_mero f_no_poles_boundary f_poles_finite f_simple_poles
    _ = 0 + sumResiduesIn fNF poles := by
      rw [h_principalPart_integral]
      rw [RectangleIntegral',
        (holoPart_holomorphicOn f_mero f_simple_poles f_poles_finite).vanishesOnRectangle subset_rfl]
      simp
    _ = sumResiduesIn fNF poles := by simp
    _ = sumResiduesIn f poles := h_residue_congr.symm
lemma residue_eq_zero_of_not_pole_of_meromorphicAt {F : ℂ → ℂ} {s : ℂ}
    (hs_mero : MeromorphicAt F s) (hs_not_pole : 0 ≤ meromorphicOrderAt F s) :
    residue F s = 0 := by
  apply residue_eq_of_tendsto
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hs_mero hs_not_pole
  have hsub : Filter.Tendsto (fun z : ℂ ↦ z - s) (nhdsWithin s {s}ᶜ) (nhds 0) :=
    tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  simpa using hsub.mul hc
lemma sumResiduesIn_inter_eq_of_set_eq {F : ℂ → ℂ} {Rn S2 P : Set ℂ}
    (h_set_eq : Rn ∩ P = S2 ∩ P)
    (h_residue_zero : ∀ s ∈ S2, s ∉ P → residue F s = 0) :
    sumResiduesIn F (Rn ∩ P) = sumResiduesIn F S2 := by
  rw [sumResiduesIn, sumResiduesIn, tsum_subtype, tsum_subtype]
  apply tsum_congr
  intro s
  by_cases hs_S2 : s ∈ S2
  · by_cases hs_pole : s ∈ P
    · have hs_rect_pole : s ∈ Rn ∩ P := h_set_eq.symm ▸ ⟨hs_S2, hs_pole⟩
      simp [hs_S2, hs_rect_pole]
    · have hs_not_rect_pole : s ∉ Rn ∩ P := fun hs => hs_pole hs.2
      have hres0 : residue F s = 0 := h_residue_zero s hs_S2 hs_pole
      simp [hs_S2, hs_not_rect_pole, hres0]
  · have hs_not_rect_pole : s ∉ Rn ∩ P := fun hs => hs_S2 (h_set_eq ▸ hs).1
    simp [hs_S2, hs_not_rect_pole]
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def perronKernelIntegrand (y : Real) (s : Complex) : Complex :=
  (y : Complex) ^ s / s
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem perronKernelIntegrand_eq_exp {y : Real} (hy : 0 < y) (s : Complex) :
    perronKernelIntegrand y s =
      Complex.exp ((Real.log y : Complex) * s) / s := by
  rw [perronKernelIntegrand,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')]
  rw [Complex.ofReal_log hy.le]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem meromorphic_explicitFormulaKernel (x : Nat) (hx : 0 < x) :
    Meromorphic (fun s : Complex => -((x : Complex) ^ s / s)) := by
  have hxReal : 0 < (x : Real) := by exact_mod_cast hx
  have hEq :
      (fun s : Complex => -((x : Complex) ^ s / s)) =
        fun s : Complex =>
          -(Complex.exp ((Real.log (x : Real) : Complex) * s) / s) := by
    funext s
    rw [show ((x : Complex) ^ s / s) =
      perronKernelIntegrand (x : Real) s by rfl]
    rw [perronKernelIntegrand_eq_exp hxReal s]
  rw [hEq]
  have hNumDiff : Differentiable Complex
      (fun s : Complex =>
        Complex.exp ((Real.log (x : Real) : Complex) * s)) := by
    fun_prop
  have hNum : Meromorphic
      (fun s : Complex =>
        Complex.exp ((Real.log (x : Real) : Complex) * s)) := by
    intro s
    exact (hNumDiff.analyticAt s).meromorphicAt
  have hDenDiff : Differentiable Complex (fun s : Complex => s) := by
    fun_prop
  have hDen : Meromorphic (fun s : Complex => s) := by
    intro s
    exact (hDenDiff.analyticAt s).meromorphicAt
  exact (hNum.div hDen).neg
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem meromorphic_logDeriv_LFunction
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) : Meromorphic (logDeriv chi.LFunction) := by
  apply Meromorphic.logDeriv
  intro s
  exact ((DirichletCharacter.differentiable_LFunction hchi).analyticAt s).meromorphicAt
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem meromorphic_explicitFormulaIntegrand
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 0 < x) :
    Meromorphic (explicitFormulaIntegrand chi x) := by
  exact (meromorphic_logDeriv_LFunction hchi).mul
    (meromorphic_explicitFormulaKernel x hx)
theorem meromorphicOn_explicitFormulaIntegrand
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 0 < x) (U : Set Complex) :
    MeromorphicOn (explicitFormulaIntegrand chi x) U :=
  (meromorphic_explicitFormulaIntegrand hchi x hx).meromorphicOn
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def lFunctionOriginMultiplicity
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N) : Nat :=
  analyticOrderNatAt chi.LFunction 0
def lFunctionOriginLogDerivativeRemainder
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (s : Complex) : Complex :=
  logDeriv chi.LFunction s - (lFunctionOriginMultiplicity chi : Complex) / s
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def originDoublePoleCorrection
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (s : Complex) : Complex :=
  (lFunctionOriginMultiplicity chi : Complex) / s ^ 2
def regularizedExplicitFormulaIntegrand
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (s : Complex) : Complex :=
  explicitFormulaIntegrand chi x s + originDoublePoleCorrection chi s
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem meromorphic_LFunction_of_ne_one
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) : Meromorphic chi.LFunction := by
  intro s
  exact ((DirichletCharacter.differentiable_LFunction hchi).analyticAt s).meromorphicAt
theorem meromorphicOrderAt_LFunction_ne_top
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (s : Complex) :
    Ne (meromorphicOrderAt chi.LFunction s) (Top.top : WithTop Int) := by
  have hMero := meromorphic_LFunction_of_ne_one hchi
  apply (hMero.exists_meromorphicOrderAt_ne_top_iff_forall).mp
  refine Exists.intro (2 : Complex) ?_
  apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hMero 2)).mpr
  have hValue : Ne (chi.LFunction (2 : Complex)) 0 :=
    chi.LFunction_ne_zero_of_one_le_re (Or.inl hchi) (by norm_num)
  have hContinuous : ContinuousAt chi.LFunction (2 : Complex) :=
    (DirichletCharacter.differentiable_LFunction hchi).continuous.continuousAt
  exact (ContinuousAt.eventually_ne hContinuous hValue).filter_mono inf_le_left
end BombieriVinogradov.SiegelWalfisz
end
end
section
section
open Complex Filter Topology Set BigOperators Asymptotics
open scoped Interval
noncomputable section
lemma logDeriv_sub_principal_isBigO_one_of_meromorphicOrderAt
    {f : ℂ → ℂ} {p : ℂ} {n : ℤ}
    (hf : MeromorphicAt f p)
    (hord : meromorphicOrderAt f p = (n : WithTop ℤ)) :
    (logDeriv f - fun s : ℂ => (n : ℂ) / (s - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
  obtain ⟨g, hg_analytic, hg_ne, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hord
  let F : ℂ → ℂ := fun s => (s - p) ^ n * g s
  have hfg_ne : f =ᶠ[𝓝[≠] p] F := by
    filter_upwards [hfg] with s hs
    simpa [F, smul_eq_mul] using hs
  have hderiv_ne : deriv f =ᶠ[𝓝[≠] p] deriv F := hfg_ne.nhdsNE_deriv
  have hg_nonzero_ne : ∀ᶠ s in 𝓝[≠] p, g s ≠ 0 := by
    exact (hg_analytic.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hg_ne
      |>.filter_mono nhdsWithin_le_nhds
  have hg_analytic_ne : ∀ᶠ s in 𝓝[≠] p, AnalyticAt ℂ g s := by
    exact hg_analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds
  have hlog_eq :
      (logDeriv f - fun s : ℂ => (n : ℂ) / (s - p)) =ᶠ[𝓝[≠] p] logDeriv g := by
    filter_upwards [hfg_ne, hderiv_ne, self_mem_nhdsWithin, hg_nonzero_ne, hg_analytic_ne]
      with s hfs hderiv hs_ne hgs_ne hgs_analytic
    have hpow_ne : (s - p) ^ n ≠ 0 := zpow_ne_zero n (sub_ne_zero.mpr hs_ne)
    have hdiff_pow : DifferentiableAt ℂ (fun z : ℂ => (z - p) ^ n) s := by
      exact ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z - p) s)).zpow
        (Or.inl (sub_ne_zero.mpr hs_ne))
    have hlogF :
        logDeriv F s =
          logDeriv (fun z : ℂ => (z - p) ^ n) s + logDeriv g s := by
      exact logDeriv_mul (f := fun z : ℂ => (z - p) ^ n) (g := g) s
        hpow_ne hgs_ne hdiff_pow hgs_analytic.differentiableAt
    have hlogpow : logDeriv (fun z : ℂ => (z - p) ^ n) s = (n : ℂ) / (s - p) := by
      rw [logDeriv_fun_zpow (f := fun z : ℂ => z - p) (x := s) (by fun_prop) n]
      simp [logDeriv_apply, div_eq_mul_inv]
    simp only [Pi.sub_apply]
    calc
      logDeriv f s - (n : ℂ) / (s - p)
          = logDeriv F s - (n : ℂ) / (s - p) := by
            simp [logDeriv_apply, hfs, hderiv]
      _ = logDeriv g s := by
            rw [hlogF, hlogpow]
            ring
  have hderiv_bounded : deriv g =O[𝓝 p] (1 : ℂ → ℂ) :=
    hg_analytic.deriv.continuousAt.norm.isBoundedUnder_le.isBigO_one ℂ
  have hinv_bounded : g⁻¹ =O[𝓝 p] (1 : ℂ → ℂ) :=
    (hg_analytic.continuousAt.inv₀ hg_ne).norm.isBoundedUnder_le.isBigO_one ℂ
  have hlog_bounded : logDeriv g =O[𝓝 p] (1 : ℂ → ℂ) := by
    have hmul_bounded :
        (deriv g * g⁻¹) =O[𝓝 p] ((1 : ℂ → ℂ) * (1 : ℂ → ℂ)) :=
      Asymptotics.IsBigO.mul hderiv_bounded hinv_bounded
    have hmul_bounded' :
        (fun x => deriv g x * (g x)⁻¹) =O[𝓝 p] (1 : ℂ → ℂ) := by
      refine hmul_bounded.congr ?_ ?_
      · intro x
        rfl
      · intro x
        simp
    change (fun x => deriv g x / g x) =O[𝓝 p] (1 : ℂ → ℂ)
    simpa only [div_eq_mul_inv] using hmul_bounded'
  exact hlog_eq.trans_isBigO (hlog_bounded.mono nhdsWithin_le_nhds)
private lemma meromorphicOrderAt_nonneg_of_isBigO_one
    {f : ℂ → ℂ} {p : ℂ} (_hf : MeromorphicAt f p)
    (hO : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    0 ≤ meromorphicOrderAt f p := by
  by_contra hnonneg
  have hneg : meromorphicOrderAt f p < 0 := lt_of_not_ge hnonneg
  have hnorm :
      Tendsto (fun z : ℂ => ‖f z‖) (𝓝[≠] p) Filter.atTop := by
    rw [tendsto_norm_atTop_iff_cobounded]
    exact tendsto_cobounded_of_meromorphicOrderAt_neg hneg
  exact (Filter.not_isBoundedUnder_of_tendsto_atTop hnorm) hO.isBoundedUnder_le
private lemma meromorphicOrderAt_eq_neg_one_of_sub_principal_isBigO_one
    {f : ℂ → ℂ} {p c : ℂ}
    (hf : MeromorphicAt f p) (hc : c ≠ 0)
    (h : (f - fun z : ℂ => c / (z - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    meromorphicOrderAt f p = (-1 : ℤ) := by
  let principal : ℂ → ℂ := fun z => c / (z - p)
  let rem : ℂ → ℂ := f - principal
  have hconst_mero : MeromorphicAt (fun _ : ℂ => c) p := MeromorphicAt.const c p
  have hlin_mero : MeromorphicAt (fun z : ℂ => z - p) p := by fun_prop
  have hprincipal_mero : MeromorphicAt principal p := hconst_mero.div hlin_mero
  have hrem_mero : MeromorphicAt rem p := hf.sub hprincipal_mero
  have hrem_nonneg : 0 ≤ meromorphicOrderAt rem p :=
    meromorphicOrderAt_nonneg_of_isBigO_one hrem_mero (by simpa [rem, principal] using h)
  have hprincipal_order : meromorphicOrderAt principal p = (-1 : ℤ) := by
    dsimp [principal]
    change meromorphicOrderAt ((fun _ : ℂ => c) / fun z : ℂ => z - p) p = (-1 : ℤ)
    rw [meromorphicOrderAt_div hconst_mero hlin_mero, meromorphicOrderAt_const,
      if_neg hc, meromorphicOrderAt_id_sub_const]
    norm_num
  have hlt : meromorphicOrderAt principal p < meromorphicOrderAt rem p := by
    rw [hprincipal_order]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by norm_num : (-1 : ℤ) < 0)) hrem_nonneg
  have hsum_order :
      meromorphicOrderAt (principal + rem) p = meromorphicOrderAt principal p :=
    meromorphicOrderAt_add_eq_left_of_lt hrem_mero hlt
  have hcongr : f =ᶠ[𝓝[≠] p] principal + rem := by
    filter_upwards with z
    dsimp [principal, rem]
    ring
  calc
    meromorphicOrderAt f p = meromorphicOrderAt (principal + rem) p :=
      meromorphicOrderAt_congr hcongr
    _ = meromorphicOrderAt principal p := hsum_order
    _ = (-1 : ℤ) := hprincipal_order
private lemma logDeriv_meromorphicOrderAt_nonneg_of_order_zero
    {f : ℂ → ℂ} {p : ℂ}
    (hf : MeromorphicAt f p) (hlog : MeromorphicAt (logDeriv f) p)
    (hord : meromorphicOrderAt f p = (0 : WithTop ℤ)) :
    0 ≤ meromorphicOrderAt (logDeriv f) p := by
  have hO :=
    logDeriv_sub_principal_isBigO_one_of_meromorphicOrderAt hf hord
  have hO' : logDeriv f =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
    exact hO.congr_left (by intro z; simp)
  exact meromorphicOrderAt_nonneg_of_isBigO_one hlog hO'
private lemma logDeriv_meromorphicOrderAt_eq_neg_one_of_order_ne_zero
    {f : ℂ → ℂ} {p : ℂ} {n : ℤ}
    (hf : MeromorphicAt f p) (hlog : MeromorphicAt (logDeriv f) p)
    (hord : meromorphicOrderAt f p = (n : WithTop ℤ)) (hn : n ≠ 0) :
    meromorphicOrderAt (logDeriv f) p = (-1 : ℤ) := by
  have hO :=
    logDeriv_sub_principal_isBigO_one_of_meromorphicOrderAt hf hord
  exact meromorphicOrderAt_eq_neg_one_of_sub_principal_isBigO_one hlog
    (by exact_mod_cast hn) hO
theorem logDeriv_hasSimplePolesOn_of_meromorphicOrderAt_ne_top
    {f : ℂ → ℂ} {R : Set ℂ}
    (hf : MeromorphicOn f R) (hlog : MeromorphicOn (logDeriv f) R)
    (hfinite_order : ∀ p ∈ R, meromorphicOrderAt f p ≠ ⊤) :
    HasSimplePolesOn (logDeriv f) R := by
  intro p hpR
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (hfinite_order p hpR)
  by_cases hn0 : n = 0
  · have hord0 : meromorphicOrderAt f p = (0 : WithTop ℤ) := by
      simpa [hn0] using hn.symm
    have hnonneg :=
      logDeriv_meromorphicOrderAt_nonneg_of_order_zero (hf p hpR) (hlog p hpR) hord0
    exact le_trans (WithTop.coe_le_coe.2 (by norm_num : (-1 : ℤ) ≤ 0)) hnonneg
  · have hneg_one :=
      logDeriv_meromorphicOrderAt_eq_neg_one_of_order_ne_zero (hf p hpR) (hlog p hpR)
        hn.symm hn0
    rw [hneg_one]
lemma divisor_support_rectangle_finite (f : ℂ → ℂ) (z w : ℂ) :
    (MeromorphicOn.divisor f (Rectangle z w)).support.Finite := by
  let R : Set ℂ := Rectangle z w
  let D := MeromorphicOn.divisor f R
  have hR_compact : IsCompact R := by
    exact IsCompact.reProdIm isCompact_uIcc isCompact_uIcc
  have hfinite_inter :
      (R ∩ D.support).Finite :=
    MeromorphicOn.divisor_support_inter_compact_finite (f := f) (U := R) (K := R)
      hR_compact subset_rfl
  simpa [Set.inter_eq_right.mpr D.supportWithinDomain] using hfinite_inter
end
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem hasSimplePolesOn_logDeriv_LFunction
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (U : Set Complex) :
    HasSimplePolesOn (logDeriv chi.LFunction) U :=
  logDeriv_hasSimplePolesOn_of_meromorphicOrderAt_ne_top
    (meromorphic_LFunction_of_ne_one hchi).meromorphicOn
    (meromorphic_logDeriv_LFunction hchi).meromorphicOn
    (fun p _ => meromorphicOrderAt_LFunction_ne_top hchi p)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem hasSimplePolesOn_explicitFormulaIntegrand_away_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 0 < x) (U : Set Complex)
    (hzero : Not (Membership.mem U 0)) :
    HasSimplePolesOn (explicitFormulaIntegrand chi x) U := by
  have hLog := hasSimplePolesOn_logDeriv_LFunction hchi U
  intro z hz
  have hz0 : Ne z 0 := by
    intro hzEq
    apply hzero
    rw [hzEq] at hz
    exact hz
  have hxC : Ne (x : Complex) 0 := by
    exact_mod_cast hx.ne'
  have hPowAnalytic :
      AnalyticAt Complex (fun s : Complex => (x : Complex) ^ s) z := by
    simp_rw [Complex.cpow_def_of_ne_zero hxC]
    fun_prop
  have hKernelAnalytic :
      AnalyticAt Complex (fun s : Complex => -((x : Complex) ^ s / s)) z := by
    exact (hPowAnalytic.div (by fun_prop) hz0).neg
  have hKernelNe : Ne (-((x : Complex) ^ z / z)) 0 := by
    exact neg_ne_zero.mpr
      (div_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hxC)) hz0)
  have hEq :
      explicitFormulaIntegrand chi x =
        (fun s : Complex => -((x : Complex) ^ s / s)) *
          logDeriv chi.LFunction := by
    funext s
    simp only [explicitFormulaIntegrand, Pi.mul_apply]
    exact mul_comm _ _
  rw [hEq, meromorphicOrderAt_mul_of_ne_zero hKernelAnalytic hKernelNe]
  exact hLog z hz
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem residue_regularizedExplicitFormulaIntegrand_eq_of_ne_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 0 < x)
    {rho : Complex} (hrho : Ne rho 0) :
    residue (regularizedExplicitFormulaIntegrand chi x) rho =
      residue (explicitFormulaIntegrand chi x) rho := by
  let f : Complex -> Complex := explicitFormulaIntegrand chi x
  have hf : MeromorphicAt f rho := by
    simpa [f] using meromorphic_explicitFormulaIntegrand hchi x hx rho
  have hSimple : HasSimplePolesOn f ({rho} : Set Complex) := by
    simpa [f] using
      hasSimplePolesOn_explicitFormulaIntegrand_away_zero
        hchi x hx ({rho} : Set Complex) (by simpa using hrho.symm)
  have hOrder : (-1 : WithTop Int) <= meromorphicOrderAt f rho :=
    hSimple rho (by simp)
  have hLinear : MeromorphicAt (fun z : Complex => z - rho) rho := by
    fun_prop
  have hProduct : MeromorphicAt (fun z : Complex => (z - rho) * f z) rho :=
    hLinear.mul hf
  have hProductOrder :
      0 <= meromorphicOrderAt (fun z : Complex => (z - rho) * f z) rho := by
    change 0 <= meromorphicOrderAt ((fun z : Complex => z - rho) * f) rho
    rw [meromorphicOrderAt_mul hLinear hf, meromorphicOrderAt_id_sub_const]
    have hadd := add_le_add_left hOrder (1 : WithTop Int)
    simpa [add_comm] using hadd
  have hOriginalExists :
      exists c, Filter.Tendsto (fun z : Complex => (z - rho) * f z)
        (nhdsWithin rho (Compl.compl ({rho} : Set Complex))) (nhds c) :=
    tendsto_nhds_of_meromorphicOrderAt_nonneg hProduct hProductOrder
  have hOriginalTendsto :
      Filter.Tendsto (fun z : Complex => (z - rho) * f z)
        (nhdsWithin rho (Compl.compl ({rho} : Set Complex)))
        (nhds (residue f rho)) := by
    simpa [residue] using tendsto_nhds_limUnder hOriginalExists
  have hCorrectionContinuous :
      ContinuousAt (originDoublePoleCorrection chi) rho := by
    unfold originDoublePoleCorrection
    exact continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hrho)
  have hSubTendsto :
      Filter.Tendsto (fun z : Complex => z - rho)
        (nhdsWithin rho (Compl.compl ({rho} : Set Complex))) (nhds 0) :=
    tendsto_sub_nhds_zero_iff.mpr
      (Filter.tendsto_id.mono_left nhdsWithin_le_nhds)
  have hCorrectionTendsto :
      Filter.Tendsto
        (fun z : Complex => (z - rho) * originDoublePoleCorrection chi z)
        (nhdsWithin rho (Compl.compl ({rho} : Set Complex))) (nhds 0) := by
    simpa using
      hSubTendsto.mul
        (hCorrectionContinuous.tendsto.mono_left nhdsWithin_le_nhds)
  apply residue_eq_of_tendsto
  have hSum := hOriginalTendsto.add hCorrectionTendsto
  simpa [regularizedExplicitFormulaIntegrand, f, mul_add] using hSum
end BombieriVinogradov.SiegelWalfisz
end
end
section
section
namespace Kadiri
open Complex Filter MeasureTheory
open Asymptotics
open scoped Topology Interval
noncomputable section
private lemma tendsto_mul_self_of_sub_principal_isBigO_one_m2
    {f : ℂ → ℂ} {p c : ℂ}
    (h : (f - fun z : ℂ => c / (z - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    Tendsto (fun z : ℂ => (z - p) * f z) (𝓝[≠] p) (𝓝 c) := by
  have hp_tendsto :
      Tendsto (fun z : ℂ => z - p) (𝓝[≠] p) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hp_small :
      (fun z : ℂ => z - p) =o[𝓝[≠] p] (1 : ℂ → ℂ) :=
    (isLittleO_one_iff ℂ).2 hp_tendsto
  have hrem_tendsto :
      Tendsto
        (fun z : ℂ => (z - p) * ((f - fun w : ℂ => c / (w - p)) z))
        (𝓝[≠] p) (𝓝 0) := by
    simpa using hp_small.mul_isBigO h
  have hprincipal_eventually :
      (fun z : ℂ => (z - p) * (c / (z - p))) =ᶠ[𝓝[≠] p]
        fun _ : ℂ => c := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    field_simp [sub_ne_zero.mpr hz]
  have hprincipal_tendsto :
      Tendsto (fun z : ℂ => (z - p) * (c / (z - p))) (𝓝[≠] p) (𝓝 c) :=
    tendsto_const_nhds.congr' hprincipal_eventually.symm
  have hsum_tendsto :
      Tendsto
        (fun z : ℂ =>
          (z - p) * (c / (z - p))
            + (z - p) * ((f - fun w : ℂ => c / (w - p)) z))
        (𝓝[≠] p) (𝓝 (c + 0)) :=
    hprincipal_tendsto.add hrem_tendsto
  have hcongr :
      (fun z : ℂ => (z - p) * f z) =ᶠ[𝓝[≠] p]
        fun z : ℂ =>
          (z - p) * (c / (z - p))
            + (z - p) * ((f - fun w : ℂ => c / (w - p)) z) := by
    filter_upwards with z
    simp [Pi.sub_apply]
    ring
  simpa using hsum_tendsto.congr' hcongr.symm
lemma residue_mul_eq_of_sub_principal_isBigO_one
    {f Ψ : ℂ → ℂ} {p c : ℂ}
    (h : (f - fun z : ℂ => c / (z - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ))
    (hΨ : ContinuousAt Ψ p) :
    residue (fun z : ℂ => f z * Ψ z) p = c * Ψ p := by
  refine residue_eq_of_tendsto ?_
  have hf := tendsto_mul_self_of_sub_principal_isBigO_one_m2 h
  have hprod := hf.mul hΨ.continuousWithinAt.tendsto
  have hcongr :
      (fun z : ℂ => (z - p) * (f z * Ψ z)) =ᶠ[𝓝[≠] p]
        fun z : ℂ => ((z - p) * f z) * Ψ z := by
    filter_upwards with z
    ring
  simpa [mul_assoc] using hprod.congr' hcongr.symm
end
end Kadiri
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem residue_explicitFormulaIntegrand
    {N x : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hx : 0 < x) {rho : Complex} (hrho : Ne rho 0) :
    residue (explicitFormulaIntegrand chi x) rho =
      -((analyticOrderNatAt chi.LFunction rho : Nat) : Complex) *
        ((x : Complex) ^ rho / rho) := by
  have hAnalyticAll : forall z : Complex, AnalyticAt Complex chi.LFunction z :=
    (DirichletCharacter.differentiable_LFunction hchi).analyticAt
  have hLFunctionNeZero : Ne chi.LFunction 0 := by
    intro hzero
    have hone : chi.LFunction 1 = 0 := by
      simpa using congrFun hzero 1
    exact DirichletCharacter.LFunction_apply_one_ne_zero hchi hone
  have hOrderFinite : Ne (analyticOrderAt chi.LFunction rho) (⊤ : ENat) := by
    intro hTop
    exact hLFunctionNeZero
      ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero rho hAnalyticAll).mp hTop)
  let n : Int := analyticOrderNatAt chi.LFunction rho
  have hOrder : meromorphicOrderAt chi.LFunction rho = (n : WithTop Int) := by
    rw [(hAnalyticAll rho).meromorphicOrderAt_eq]
    rw [← Nat.cast_analyticOrderNatAt hOrderFinite]
    simp [n]
  have hxComplex : Ne (x : Complex) 0 := by
    exact_mod_cast Nat.ne_of_gt hx
  have hxCpow : ContinuousAt (fun s : Complex => (x : Complex) ^ s) rho :=
    (differentiable_id.const_cpow (Or.inl hxComplex)).continuous.continuousAt
  have hCofactor :
      ContinuousAt (fun s : Complex => -((x : Complex) ^ s / s)) rho :=
    (hxCpow.div continuousAt_id hrho).neg
  have hPrincipal :=
    logDeriv_sub_principal_isBigO_one_of_meromorphicOrderAt
      (hAnalyticAll rho).meromorphicAt hOrder
  have hResidue :=
    Kadiri.residue_mul_eq_of_sub_principal_isBigO_one hPrincipal hCofactor
  change residue (fun z =>
      logDeriv chi.LFunction z * (-((x : Complex) ^ z / z))) rho = _
  simpa [n] using hResidue
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem residue_regularizedExplicitFormulaIntegrand_exceptionalZero
    {N x : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hx : 0 < x) {c : Real} {beta : Complex}
    (hExceptional : IsExceptionalZero c chi beta)
    (hSimple : analyticOrderNatAt chi.LFunction beta = 1) :
    residue (regularizedExplicitFormulaIntegrand chi x) beta =
      -((x : Complex) ^ beta / beta) := by
  have hBetaNe : Ne beta 0 := by
    intro hBetaZero
    have hReZero : beta.re = 0 := by
      simpa using congrArg Complex.re hBetaZero
    linarith [hExceptional.2.2.1]
  calc
    residue (regularizedExplicitFormulaIntegrand chi x) beta =
        residue (explicitFormulaIntegrand chi x) beta :=
      residue_regularizedExplicitFormulaIntegrand_eq_of_ne_zero
        hchi x hx hBetaNe
    _ = -((analyticOrderNatAt chi.LFunction beta : Nat) : Complex) *
          ((x : Complex) ^ beta / beta) :=
      residue_explicitFormulaIntegrand hchi hx hBetaNe
    _ = -((x : Complex) ^ beta / beta) := by
      rw [hSimple]
      norm_num
theorem residue_regularizedExplicitFormulaIntegrand_exceptionalReflection
    {N x : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (hSquare : chi ^ 2 = 1) (hx : 0 < x) {c : Real} {beta : Complex}
    (hExceptional : IsExceptionalZero c chi beta)
    (hSimple : analyticOrderNatAt chi.LFunction beta = 1) :
    residue (regularizedExplicitFormulaIntegrand chi x) (1 - beta) =
      -((x : Complex) ^ (1 - beta) / (1 - beta)) := by
  have hBetaPos : 0 < beta.re := hExceptional.2.2.1
  have hBetaLt : beta.re < 1 := hExceptional.2.2.2.1
  have hReflectNe : Ne (1 - beta) 0 := by
    intro hReflectZero
    have hReZero : (1 - beta).re = 0 := by
      simpa using congrArg Complex.re hReflectZero
    change 1 - beta.re = 0 at hReZero
    linarith
  have hReflectSimple :
      analyticOrderNatAt chi.LFunction (1 - beta) = 1 :=
    (analyticOrderNatAt_LFunction_one_sub_of_quadratic
      hchi hPrimitive hSquare hBetaPos hBetaLt).trans hSimple
  calc
    residue (regularizedExplicitFormulaIntegrand chi x) (1 - beta) =
        residue (explicitFormulaIntegrand chi x) (1 - beta) :=
      residue_regularizedExplicitFormulaIntegrand_eq_of_ne_zero
        hchi x hx hReflectNe
    _ = -((analyticOrderNatAt chi.LFunction (1 - beta) : Nat) : Complex) *
          ((x : Complex) ^ (1 - beta) / (1 - beta)) :=
      residue_explicitFormulaIntegrand hchi hx hReflectNe
    _ = -((x : Complex) ^ (1 - beta) / (1 - beta)) := by
      rw [hReflectSimple]
      norm_num
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem sum_residue_regularizedExplicitFormulaIntegrand_exceptionalZeroValues_some
    {N x : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (hSquare : chi ^ 2 = 1) (hx : 0 < x) {c : Real} {beta : Complex}
    (hExceptional : IsExceptionalZero c chi beta)
    (hSimple : analyticOrderNatAt chi.LFunction beta = 1)
    (hDistinct : Ne beta (1 - beta)) :
    Finset.sum (exceptionalZeroValues (some beta))
        (fun rho => residue (regularizedExplicitFormulaIntegrand chi x) rho) =
      -((x : Complex) ^ beta / beta) +
        -((x : Complex) ^ (1 - beta) / (1 - beta)) := by
  unfold exceptionalZeroValues
  rw [Finset.sum_insert (by simpa using hDistinct)]
  rw [Finset.sum_singleton]
  rw [residue_regularizedExplicitFormulaIntegrand_exceptionalZero
    hchi hx hExceptional hSimple]
  rw [residue_regularizedExplicitFormulaIntegrand_exceptionalReflection
    hchi hPrimitive hSquare hx hExceptional hSimple]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem retainedCriticalZeroFiber_card_eq_analyticOrderNatAt
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) {T : Real} {exceptional : Option Complex}
    {rho : Complex} (hrho : rho ∈ retainedCriticalZeroValues chi T exceptional) :
    ((retainedCriticalZeroIndices chi T exceptional).filter fun p =>
        Complex.Hadamard.divisorZeroIndex₀_val p = rho).card =
      analyticOrderNatAt chi.LFunction rho := by
  classical
  have hWitness := Finset.mem_image.mp hrho
  let p := hWitness.choose
  have hp : p ∈ retainedCriticalZeroIndices chi T exceptional :=
    hWitness.choose_spec.1
  have hpValue : Complex.Hadamard.divisorZeroIndex₀_val p = rho :=
    hWitness.choose_spec.2
  have hpData := mem_retainedCriticalZeroIndices_iff.mp hp
  have hrhoStrip :
      0 < rho.re ∧ rho.re < 1 ∧ |rho.im| < T := by
    simpa [hpValue] using
      (mem_criticalStripZeroTruncation_iff.mp hpData.1)
  have hrhoRetained : IsRetainedZero exceptional rho := by
    simpa [hpValue] using hpData.2
  have hrhoNe := ne_zero_of_mem_retainedCriticalZeroValues hrho
  have hFiber :
      (retainedCriticalZeroIndices chi T exceptional).filter (fun q =>
          Complex.Hadamard.divisorZeroIndex₀_val q = rho) =
        Complex.Hadamard.divisorZeroIndex₀_fiberFinset
          (symmetricCompletedLFunction chi) rho := by
    apply Finset.ext
    intro q
    rw [Finset.mem_filter, mem_retainedCriticalZeroIndices_iff,
      Complex.Hadamard.mem_divisorZeroIndex₀_fiberFinset]
    constructor
    · intro hq
      exact hq.2
    · intro hqValue
      have hqTruncated : q ∈ criticalStripZeroTruncation chi T := by
        rw [mem_criticalStripZeroTruncation_iff, hqValue]
        exact hrhoStrip
      have hqRetained :
          IsRetainedZero exceptional
            (Complex.Hadamard.divisorZeroIndex₀_val q) := by
        simpa [hqValue] using hrhoRetained
      exact And.intro (And.intro hqTruncated hqRetained) hqValue
  rw [hFiber]
  calc
    (Complex.Hadamard.divisorZeroIndex₀_fiberFinset
        (symmetricCompletedLFunction chi) rho).card =
        analyticOrderNatAt (symmetricCompletedLFunction chi) rho :=
      Complex.Hadamard.divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt
        (differentiable_symmetricCompletedLFunction hchi) hrhoNe
    _ = analyticOrderNatAt chi.LFunction rho :=
      analyticOrderNatAt_symmetricCompletedLFunction_eq_LFunction hchi hrhoStrip.1
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.SiegelWalfisz
theorem sum_residue_explicitFormulaIntegrand_retainedCriticalZeroValues
    {N x : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hx : 0 < x) (T : Real)
    (exceptional : Option Complex) :
    ∑ rho ∈ retainedCriticalZeroValues chi T exceptional,
        residue (explicitFormulaIntegrand chi x) rho =
      -truncatedCriticalZeroSum chi x T exceptional := by
  classical
  let indices := retainedCriticalZeroIndices chi T exceptional
  let values := retainedCriticalZeroValues chi T exceptional
  let zeroTerm : Complex -> Complex := fun rho => (x : Complex) ^ rho / rho
  have hMaps : forall p, p ∈ indices ->
      Complex.Hadamard.divisorZeroIndex₀_val p ∈ values := by
    intro p hp
    exact Finset.mem_image.mpr (Exists.intro p (And.intro hp rfl))
  have hFiberTerm : forall rho, rho ∈ values ->
      ∑ p ∈ indices with Complex.Hadamard.divisorZeroIndex₀_val p = rho,
          zeroTerm (Complex.Hadamard.divisorZeroIndex₀_val p) =
        (analyticOrderNatAt chi.LFunction rho : Complex) * zeroTerm rho := by
    intro rho hrho
    calc
      (∑ p ∈ indices with Complex.Hadamard.divisorZeroIndex₀_val p = rho,
          zeroTerm (Complex.Hadamard.divisorZeroIndex₀_val p)) =
          ∑ _p ∈ indices.filter (fun p =>
              Complex.Hadamard.divisorZeroIndex₀_val p = rho),
            zeroTerm rho := by
        apply Finset.sum_congr rfl
        intro p hp
        have hpValue := (Finset.mem_filter.mp hp).2
        rw [hpValue]
      _ = ((indices.filter fun p =>
              Complex.Hadamard.divisorZeroIndex₀_val p = rho).card : Complex) *
            zeroTerm rho := by
        simp
      _ = (analyticOrderNatAt chi.LFunction rho : Complex) * zeroTerm rho := by
        rw [retainedCriticalZeroFiber_card_eq_analyticOrderNatAt hchi]
        exact hrho
  have hGrouped :
      ∑ rho ∈ values,
          (analyticOrderNatAt chi.LFunction rho : Complex) * zeroTerm rho =
        ∑ p ∈ indices, zeroTerm (Complex.Hadamard.divisorZeroIndex₀_val p) := by
    calc
      (∑ rho ∈ values,
          (analyticOrderNatAt chi.LFunction rho : Complex) * zeroTerm rho) =
          ∑ rho ∈ values,
            ∑ p ∈ indices with Complex.Hadamard.divisorZeroIndex₀_val p = rho,
              zeroTerm (Complex.Hadamard.divisorZeroIndex₀_val p) := by
        apply Finset.sum_congr rfl
        intro rho hrho
        exact (hFiberTerm rho hrho).symm
      _ = ∑ p ∈ indices,
          zeroTerm (Complex.Hadamard.divisorZeroIndex₀_val p) :=
        Finset.sum_fiberwise_of_maps_to hMaps
          (fun p => zeroTerm (Complex.Hadamard.divisorZeroIndex₀_val p))
  change ∑ rho ∈ values, residue (explicitFormulaIntegrand chi x) rho = _
  calc
    (∑ rho ∈ values, residue (explicitFormulaIntegrand chi x) rho) =
        ∑ rho ∈ values,
          -((analyticOrderNatAt chi.LFunction rho : Nat) : Complex) *
            zeroTerm rho := by
      apply Finset.sum_congr rfl
      intro rho hrho
      simpa [zeroTerm] using
        residue_explicitFormulaIntegrand hchi hx
          (ne_zero_of_mem_retainedCriticalZeroValues hrho)
    _ = -(∑ rho ∈ values,
          (analyticOrderNatAt chi.LFunction rho : Complex) * zeroTerm rho) := by
      simp
    _ = -(∑ p ∈ indices,
          zeroTerm (Complex.Hadamard.divisorZeroIndex₀_val p)) := by
      rw [hGrouped]
    _ = -truncatedCriticalZeroSum chi x T exceptional := by
      rw [truncatedCriticalZeroSum_eq_sum_retainedCriticalZeroIndices]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem sum_residue_regularizedExplicitFormulaIntegrand_retainedCriticalZeroValues
    {N x : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hx : 0 < x) (T : Real)
    (exceptional : Option Complex) :
    Finset.sum (retainedCriticalZeroValues chi T exceptional)
        (fun rho => residue (regularizedExplicitFormulaIntegrand chi x) rho) =
      -truncatedCriticalZeroSum chi x T exceptional := by
  calc
    Finset.sum (retainedCriticalZeroValues chi T exceptional)
        (fun rho => residue (regularizedExplicitFormulaIntegrand chi x) rho) =
        Finset.sum (retainedCriticalZeroValues chi T exceptional)
          (fun rho => residue (explicitFormulaIntegrand chi x) rho) := by
      apply Finset.sum_congr rfl
      intro rho hrho
      exact residue_regularizedExplicitFormulaIntegrand_eq_of_ne_zero
        hchi x hx (ne_zero_of_mem_retainedCriticalZeroValues hrho)
    _ = -truncatedCriticalZeroSum chi x T exceptional := by
      simpa only using
        sum_residue_explicitFormulaIntegrand_retainedCriticalZeroValues
          hchi hx T exceptional
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem isRetainedZero_of_mem_retainedCriticalZeroValues
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T : Real} {exceptional : Option Complex} {rho : Complex}
    (hrho : Membership.mem
      (retainedCriticalZeroValues chi T exceptional) rho) :
    IsRetainedZero exceptional rho := by
  have hWitness := Finset.mem_image.mp hrho
  have hValue := hWitness.choose_spec.2
  have hRetained :=
    (mem_retainedCriticalZeroIndices_iff.mp hWitness.choose_spec.1).2
  rw [hValue] at hRetained
  exact hRetained
theorem disjoint_retainedCriticalZeroValues_exceptionalZeroValues
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (T : Real) (exceptional : Option Complex) :
    Disjoint (retainedCriticalZeroValues chi T exceptional)
      (exceptionalZeroValues exceptional) := by
  rw [Finset.disjoint_left]
  intro rho hRetained hExceptional
  exact (mem_exceptionalZeroValues_iff.mp hExceptional)
    (isRetainedZero_of_mem_retainedCriticalZeroValues hRetained)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def centeredExceptionalResidueSum
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (exceptional : Option Complex) : Complex :=
  Finset.sum (exceptionalZeroValues exceptional)
      (fun rho => residue (regularizedExplicitFormulaIntegrand chi x) rho) -
    Finset.sum (exceptionalZeroValues exceptional)
      (fun rho => residue (regularizedExplicitFormulaIntegrand chi 1) rho)
theorem centeredExceptionalResidueSum_none
    {N x : Nat} [NeZero N] (chi : DirichletCharacter Complex N) :
    centeredExceptionalResidueSum chi x none = 0 := by
  simp [centeredExceptionalResidueSum, exceptionalZeroValues]
theorem centeredExceptionalResidueSum_some
    {N x : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (hSquare : chi ^ 2 = 1) (hx : 0 < x) {c : Real} {beta : Complex}
    (hExceptional : IsExceptionalZero c chi beta)
    (hSimple : analyticOrderNatAt chi.LFunction beta = 1)
    (hDistinct : Ne beta (1 - beta)) :
    centeredExceptionalResidueSum chi x (some beta) =
      -(((x : Complex) ^ beta - 1) / beta) +
        -(((x : Complex) ^ (1 - beta) - 1) / (1 - beta)) := by
  unfold centeredExceptionalResidueSum
  rw [sum_residue_regularizedExplicitFormulaIntegrand_exceptionalZeroValues_some
    hchi hPrimitive hSquare hx hExceptional hSimple hDistinct]
  rw [sum_residue_regularizedExplicitFormulaIntegrand_exceptionalZeroValues_some
    hchi hPrimitive hSquare (by norm_num) hExceptional hSimple hDistinct]
  simp
  ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def centeredTruncatedCriticalZeroSum {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (x : Nat) (T : Real)
    (exceptional : Option Complex) : Complex :=
  truncatedCriticalZeroSum chi x T exceptional -
    truncatedCriticalZeroSum chi 1 T exceptional
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def twistedMangoldtSequence {N : Nat}
    (chi : DirichletCharacter Complex N) (n : Nat) : Complex :=
  chi n * (ArithmeticFunction.vonMangoldt n : Complex)
def explicitFormulaVerticalIntegral {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (x : Nat) (c T : Real) : Complex :=
  VIntegral' (explicitFormulaIntegrand chi x) c (-T) T
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.SiegelWalfisz
def characterChebyshevHalfSum {N : Nat}
    (x : Nat) (chi : DirichletCharacter Complex N) : Complex :=
  (Finset.sum (Finset.Ico 1 x) (twistedMangoldtSequence chi)) +
    (1 / 2 : Complex) * twistedMangoldtSequence chi x
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.SiegelWalfisz
theorem characterChebyshevHalfSum_eq_characterChebyshevSum_sub
    {N x : Nat} (chi : DirichletCharacter Complex N) (hx : 0 < x) :
    characterChebyshevHalfSum x chi =
      characterChebyshevSum x chi -
        (1 / 2 : Complex) * twistedMangoldtSequence chi x := by
  have hFull : characterChebyshevSum x chi =
      Finset.sum (Finset.Icc 1 x) (twistedMangoldtSequence chi) := by
    unfold characterChebyshevSum
    unfold BombieriVinogradov.VaughanMeanValue.psiCharacterSum
    apply Finset.sum_congr rfl
    intro n _
    unfold twistedMangoldtSequence
    ring
  have hxMem : Membership.mem (Finset.Icc 1 x) x :=
    Finset.mem_Icc.mpr (And.intro hx (le_refl x))
  have hDecomp := Finset.sum_erase_add (Finset.Icc 1 x)
    (twistedMangoldtSequence chi) hxMem
  rw [Finset.Icc_erase_right] at hDecomp
  unfold characterChebyshevHalfSum
  rw [hFull]
  rw [<- hDecomp]
  ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_twistedMangoldtSequence_le_vonMangoldt
    {N : Nat} (chi : DirichletCharacter Complex N) (n : Nat) :
    norm (twistedMangoldtSequence chi n) <= ArithmeticFunction.vonMangoldt n := by
  unfold twistedMangoldtSequence
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
    (chi.norm_le_one n)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def optimizedPerronLine (x : Nat) : Real :=
  1 + 1 / Real.log (x : Real)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem one_le_log_natCast {x : Nat} (hx : 2 < x) :
    (1 : Real) <= Real.log (x : Real) := by
  have hLogThree := Real.le_log_one_add_of_nonneg
    (x := (2 : Real)) (by norm_num)
  norm_num at hLogThree
  have hxThree : (3 : Real) <= (x : Real) := by exact_mod_cast hx
  exact hLogThree.trans (Real.log_le_log (by norm_num) hxThree)
theorem optimizedPerronLine_gt_one {x : Nat} (hx : 2 < x) :
    1 < optimizedPerronLine x := by
  have hLogPos : 0 < Real.log (x : Real) :=
    lt_of_lt_of_le zero_lt_one (one_le_log_natCast hx)
  have hInvPos : 0 < 1 / Real.log (x : Real) := by positivity
  unfold optimizedPerronLine
  linarith
theorem optimizedPerronLine_le_two {x : Nat} (hx : 2 < x) :
    optimizedPerronLine x <= 2 := by
  have hLog := one_le_log_natCast hx
  have hInv : 1 / Real.log (x : Real) <= 1 := by
    have h := one_div_le_one_div_of_le zero_lt_one hLog
    norm_num at h
    simpa only [one_div] using h
  unfold optimizedPerronLine
  linarith
end BombieriVinogradov.SiegelWalfisz
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem one_le_log_level_mul_argument
    {N x : Nat} (hN : 3 <= N) (hx : 2 < x) :
    (1 : Real) <= Real.log ((N * x : Nat) : Real) := by
  have hNine : 3 * 3 <= N * x :=
    Nat.mul_le_mul hN (Nat.succ_le_iff.mpr hx)
  exact one_le_log_natCast
    (lt_of_lt_of_le (by norm_num) hNine)
theorem log_level_le_log_level_mul_argument
    {N x : Nat} (hN : 3 <= N) (hx : 2 < x) :
    Real.log N <= Real.log ((N * x : Nat) : Real) := by
  have hxOne : 1 <= x :=
    le_trans (by norm_num) (Nat.le_of_lt hx)
  have hNat : N <= N * x := by
    calc
      N = N * 1 := by simp
      _ <= N * x := Nat.mul_le_mul_left N hxOne
  have hNPos : 0 < (N : Real) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hN)
  exact Real.log_le_log hNPos ((Nat.cast_le).2 hNat)
theorem log_argument_le_log_level_mul_argument
    {N x : Nat} (hN : 3 <= N) (hx : 2 < x) :
    Real.log x <= Real.log ((N * x : Nat) : Real) := by
  have hNOne : 1 <= N := le_trans (by norm_num) hN
  have hNat : x <= N * x := by
    calc
      x = 1 * x := by simp
      _ <= N * x := Nat.mul_le_mul_right x hNOne
  have hxPos : 0 < (x : Real) :=
    Nat.cast_pos.mpr (lt_trans (by norm_num) hx)
  exact Real.log_le_log hxPos ((Nat.cast_le).2 hNat)
theorem log_height_add_three_le_log_level_mul_argument
    {N x : Nat} (hN : 3 <= N) (hx : 2 < x)
    {T : Real} (hT : 2 <= T) (hTx : T <= x) :
    Real.log (T + 3) <= Real.log ((N * x : Nat) : Real) := by
  have hxThree : (3 : Real) <= (x : Real) := by
    exact (Nat.cast_le).2 (Nat.succ_le_iff.mpr hx)
  have hTThreeLeTwoX : T + 3 <= 2 * (x : Real) := by
    linarith
  have hTwoLeNReal : (2 : Real) <= (N : Real) := by
    exact (Nat.cast_le).2 (le_trans (by norm_num) hN)
  have hTwoXLeNX :
      2 * (x : Real) <= (N : Real) * (x : Real) :=
    mul_le_mul_of_nonneg_right hTwoLeNReal (Nat.cast_nonneg x)
  have hArgLe : T + 3 <= ((N * x : Nat) : Real) := by
    rw [Nat.cast_mul]
    exact hTThreeLeTwoX.trans hTwoXLeNX
  exact Real.log_le_log (by linarith) hArgLe
end BombieriVinogradov.SiegelWalfisz
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_half_mul_twistedMangoldtSequence_le_sourceScale
    {N x : Nat} (chi : DirichletCharacter Complex N)
    (hN : 3 <= N) (hx : 2 < x)
    {T : Real} (hT : 2 <= T) (hTx : T <= x) :
    norm ((1 / 2 : Complex) * twistedMangoldtSequence chi x) <=
      (x : Real) / T *
        (Real.log ((N * x : Nat) : Real)) ^ 2 := by
  let L := Real.log ((N * x : Nat) : Real)
  have hLOne : 1 <= L := by
    simpa [L] using one_le_log_level_mul_argument hN hx
  have hLNonneg : 0 <= L := zero_le_one.trans hLOne
  have hLSqProduct : 0 <= (L - 1) * L :=
    mul_nonneg (sub_nonneg.mpr hLOne) hLNonneg
  have hLSq : L <= L ^ 2 := by
    nlinarith
  have hLogX : Real.log x <= L := by
    simpa [L] using log_argument_le_log_level_mul_argument hN hx
  have hLambda :
      norm (twistedMangoldtSequence chi x) <= Real.log x :=
    (norm_twistedMangoldtSequence_le_vonMangoldt chi x).trans
      ArithmeticFunction.vonMangoldt_le_log
  have hHalf :
      norm ((1 / 2 : Complex) * twistedMangoldtSequence chi x) <=
        (1 / 2 : Real) * Real.log x := by
    calc
      norm ((1 / 2 : Complex) * twistedMangoldtSequence chi x) =
          (1 / 2 : Real) * norm (twistedMangoldtSequence chi x) := by
        rw [norm_mul]
        norm_num
      _ <= (1 / 2 : Real) * Real.log x :=
        mul_le_mul_of_nonneg_left hLambda (by positivity)
  have hHalfSq : (1 / 2 : Real) * Real.log x <= L ^ 2 := by
    nlinarith
  have hTPos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hRatioRaw : T / T <= (x : Real) / T :=
    (div_le_div_iff_of_pos_right hTPos).2 hTx
  have hRatioOne : 1 <= (x : Real) / T := by
    simpa [ne_of_gt hTPos] using hRatioRaw
  calc
    norm ((1 / 2 : Complex) * twistedMangoldtSequence chi x) <=
        (1 / 2 : Real) * Real.log x :=
      hHalf
    _ <= L ^ 2 :=
      hHalfSq
    _ <= (x : Real) / T * L ^ 2 := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hRatioOne (sq_nonneg L)
    _ = (x : Real) / T *
        (Real.log ((N * x : Nat) : Real)) ^ 2 := by
      rfl
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
open Filter
theorem tendsto_self_mul_gammaFactor_zero_of_even
    {N : Nat} {chi : DirichletCharacter Complex N}
    (hEven : DirichletCharacter.Even chi) :
    Filter.Tendsto (fun s : Complex => s * chi.gammaFactor s)
      (nhdsWithin 0 (Compl.compl ({0} : Set Complex))) (nhds 2) := by
  have hGamma :
      Filter.Tendsto
        (fun z : Complex => z / 2 * Complex.Gamma (z / 2))
        (nhdsWithin 0 (Compl.compl ({0} : Set Complex))) (nhds 1) := by
    refine Complex.tendsto_self_mul_Gamma_nhds_zero.comp ?_
    rw [tendsto_nhdsWithin_iff,
      (by simp : nhds (0 : Complex) = nhds (0 / 2))]
    exact And.intro
      ((tendsto_id.div_const _).mono_left nhdsWithin_le_nhds)
      (eventually_of_mem self_mem_nhdsWithin
        (fun x hx => div_ne_zero hx two_ne_zero))
  have hPower :
      Filter.Tendsto
        (fun s : Complex => 2 * (Real.pi : Complex) ^ (-s / 2))
        (nhdsWithin 0 (Compl.compl ({0} : Set Complex))) (nhds 2) := by
    rw [(by simp :
      nhds (2 : Complex) =
        nhds (2 * (Real.pi : Complex) ^ (-(0 : Complex) / 2)))]
    refine Filter.Tendsto.mono_left
      (ContinuousAt.tendsto ?_) nhdsWithin_le_nhds
    exact continuousAt_const.mul
      ((continuousAt_const_cpow
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)).comp (by fun_prop))
  have hProduct := hPower.mul hGamma
  have hTwo : (2 : Complex) * 1 = 2 := by ring
  rw [hTwo] at hProduct
  convert hProduct using 2 with z
  rw [DirichletCharacter.gammaFactor, if_pos hEven]
  change z * ((Real.pi : Complex) ^ (-z / 2) *
    Complex.Gamma (z / 2)) = _
  ring_nf
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
open Filter
theorem deriv_LFunction_zero_ne_zero_of_even
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (hEven : DirichletCharacter.Even chi) :
    Ne (deriv chi.LFunction 0) 0 := by
  have hNNeOne : Ne N 1 := by
    intro hN
    exact hchi (chi.level_one' hN)
  have hLZero : chi.LFunction 0 = 0 := by
    rw [DirichletCharacter.LFunction]
    rw [ZMod.LFunction_apply_zero_of_even hEven.to_fun]
    rw [chi.map_zero' hNNeOne]
    simp
  have hCompletedNe : Ne (chi.completedLFunction 0) 0 := by
    have hSymmetric :=
      symmetricCompletedLFunction_zero_ne_zero hchi hPrimitive
    simpa [symmetricCompletedLFunction] using hSymmetric
  have hCompletedTendsto :
      Filter.Tendsto chi.completedLFunction
        (nhdsWithin 0 (Compl.compl ({0} : Set Complex)))
        (nhds (chi.completedLFunction 0)) := by
    exact
      (DirichletCharacter.differentiableAt_completedLFunction chi 0
        (Or.inr hNNeOne) (Or.inr hchi)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
  have hGammaTendsto :=
    tendsto_self_mul_gammaFactor_zero_of_even hEven
  have hQuotientTendsto :
      Filter.Tendsto
        (fun s : Complex =>
          chi.completedLFunction s / (s * chi.gammaFactor s))
        (nhdsWithin 0 (Compl.compl ({0} : Set Complex)))
        (nhds (chi.completedLFunction 0 / 2)) :=
    hCompletedTendsto.div hGammaTendsto (by norm_num)
  have hDifferentiable :=
    DirichletCharacter.differentiable_LFunction hchi
  have hDerivativeTendsto :
      Filter.Tendsto (fun s : Complex => chi.LFunction s / s)
        (nhdsWithin 0 (Compl.compl ({0} : Set Complex)))
        (nhds (deriv chi.LFunction 0)) := by
    simpa only [zero_add, hLZero, sub_zero, smul_eq_mul,
      div_eq_mul_inv, mul_comm] using
        (hDifferentiable.differentiableAt
          (x := (0 : Complex))).hasDerivAt.tendsto_slope_zero
  have hSlopeEq :
      Filter.EventuallyEq
        (nhdsWithin 0 (Compl.compl ({0} : Set Complex)))
        (fun s : Complex => chi.LFunction s / s)
        (fun s : Complex =>
          chi.completedLFunction s / (s * chi.gammaFactor s)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor
      chi s (Or.inl hs)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hDerivativeAsQuotient :
      Filter.Tendsto
        (fun s : Complex =>
          chi.completedLFunction s / (s * chi.gammaFactor s))
        (nhdsWithin 0 (Compl.compl ({0} : Set Complex)))
        (nhds (deriv chi.LFunction 0)) :=
    hDerivativeTendsto.congr' hSlopeEq
  have hDerivativeEq :
      deriv chi.LFunction 0 = chi.completedLFunction 0 / 2 :=
    tendsto_nhds_unique hDerivativeAsQuotient hQuotientTendsto
  rw [hDerivativeEq]
  exact div_ne_zero hCompletedNe (by norm_num)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem LFunction_zero_ne_zero_of_odd
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (hOdd : DirichletCharacter.Odd chi) :
    Ne (chi.LFunction 0) 0 := by
  have hNNeOne : Ne N 1 := by
    intro hN
    exact hchi (chi.level_one' hN)
  have hCompletedNe : Ne (chi.completedLFunction 0) 0 := by
    have hSymmetric :=
      symmetricCompletedLFunction_zero_ne_zero hchi hPrimitive
    simpa [symmetricCompletedLFunction] using hSymmetric
  have hGammaPowerNe :
      Ne ((Real.pi : Complex) ^
        (-((0 : Complex) + 1) / 2)) 0 :=
    Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hGammaValueNe :
      Ne (Complex.Gamma (((0 : Complex) + 1) / 2)) 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hGammaNe : Ne (chi.gammaFactor 0) 0 := by
    rw [DirichletCharacter.gammaFactor, if_neg hOdd.not_even]
    change Ne
      ((Real.pi : Complex) ^ (-((0 : Complex) + 1) / 2) *
        Complex.Gamma (((0 : Complex) + 1) / 2)) 0
    exact mul_ne_zero hGammaPowerNe hGammaValueNe
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor
    chi 0 (Or.inr hNNeOne)]
  exact div_ne_zero hCompletedNe hGammaNe
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem lFunctionOriginMultiplicity_le_one
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    lFunctionOriginMultiplicity chi <= 1 := by
  have hNNeOne : Ne N 1 := by
    intro hN
    exact hchi (chi.level_one' hN)
  have hAnalytic : AnalyticAt Complex chi.LFunction 0 :=
    (DirichletCharacter.differentiable_LFunction hchi).analyticAt 0
  cases chi.even_or_odd with
  | inl hEven =>
      have hLZero : chi.LFunction 0 = 0 := by
        rw [DirichletCharacter.LFunction]
        rw [ZMod.LFunction_apply_zero_of_even hEven.to_fun]
        rw [chi.map_zero' hNNeOne]
        simp
      have hDerivative :=
        deriv_LFunction_zero_ne_zero_of_even hchi hPrimitive hEven
      have hOrder : analyticOrderAt chi.LFunction 0 = 1 :=
        hAnalytic.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
          hLZero hDerivative
      unfold lFunctionOriginMultiplicity analyticOrderNatAt
      rw [hOrder]
      simp
  | inr hOdd =>
      have hNonzero :=
        LFunction_zero_ne_zero_of_odd hchi hPrimitive hOdd
      have hOrder : analyticOrderAt chi.LFunction 0 = 0 :=
        hAnalytic.analyticOrderAt_eq_zero.mpr hNonzero
      unfold lFunctionOriginMultiplicity analyticOrderNatAt
      rw [hOrder]
      simp
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_originMultiplicity_mul_log_le_sourceScale
    {N x : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (hN : 3 <= N) (hx : 2 < x)
    {T : Real} (hT : 2 <= T) (hTx : T <= x) :
    norm
        ((lFunctionOriginMultiplicity chi : Complex) *
          Complex.log (x : Complex)) <=
      (x : Real) / T *
        (Real.log ((N * x : Nat) : Real)) ^ 2 := by
  let L := Real.log ((N * x : Nat) : Real)
  have hMultiplicity :=
    lFunctionOriginMultiplicity_le_one hchi hPrimitive
  have hMultiplicityReal :
      (lFunctionOriginMultiplicity chi : Real) <= 1 :=
    by
      have hRaw :
          (lFunctionOriginMultiplicity chi : Real) <= ((1 : Nat) : Real) :=
        (Nat.cast_le).2 hMultiplicity
      simpa only [Nat.cast_one] using hRaw
  have hMultiplicityNorm :
      norm (lFunctionOriginMultiplicity chi : Complex) <= 1 := by
    simpa using hMultiplicityReal
  have hxOneNat : 1 <= x :=
    le_trans (by norm_num) (Nat.le_of_lt hx)
  have hxOneReal : (1 : Real) <= (x : Real) :=
    by
      have hRaw : ((1 : Nat) : Real) <= (x : Real) :=
        (Nat.cast_le).2 hxOneNat
      simpa only [Nat.cast_one] using hRaw
  have hxNonneg : 0 <= (x : Real) := zero_le_one.trans hxOneReal
  have hLogXNonneg : 0 <= Real.log x :=
    Real.log_nonneg hxOneReal
  have hLogNorm :
      norm (Complex.log (x : Complex)) = Real.log x := by
    rw [show (x : Complex) = ((x : Real) : Complex) by norm_num]
    rw [Eq.symm (Complex.ofReal_log hxNonneg)]
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hLogXNonneg]
  have hOrigin :
      norm
          ((lFunctionOriginMultiplicity chi : Complex) *
            Complex.log (x : Complex)) <=
        Real.log x := by
    rw [norm_mul, hLogNorm]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hMultiplicityNorm hLogXNonneg
  have hLOne : 1 <= L := by
    simpa [L] using one_le_log_level_mul_argument hN hx
  have hLNonneg : 0 <= L := zero_le_one.trans hLOne
  have hLSqProduct : 0 <= (L - 1) * L :=
    mul_nonneg (sub_nonneg.mpr hLOne) hLNonneg
  have hLSq : L <= L ^ 2 := by
    nlinarith
  have hLogX : Real.log x <= L := by
    simpa [L] using log_argument_le_log_level_mul_argument hN hx
  have hTPos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hRatioRaw : T / T <= (x : Real) / T :=
    (div_le_div_iff_of_pos_right hTPos).2 hTx
  have hRatioOne : 1 <= (x : Real) / T := by
    simpa [ne_of_gt hTPos] using hRatioRaw
  calc
    norm
        ((lFunctionOriginMultiplicity chi : Complex) *
          Complex.log (x : Complex)) <=
      Real.log x :=
      hOrigin
    _ <= L ^ 2 :=
      hLogX.trans hLSq
    _ <= (x : Real) / T * L ^ 2 := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hRatioOne (sq_nonneg L)
    _ = (x : Real) / T *
        (Real.log ((N * x : Nat) : Real)) ^ 2 := by
      rfl
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def centeredExplicitFormulaBottomBoundaryIntegral
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (U c T : Real) : Complex :=
  HIntegral' (explicitFormulaIntegrand chi x) c (-U) (-T) -
    HIntegral' (explicitFormulaIntegrand chi 1) c (-U) (-T)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def centeredExplicitFormulaLeftBoundaryIntegral
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (U T : Real) : Complex :=
  VIntegral' (explicitFormulaIntegrand chi x) (-U) (-T) T -
    VIntegral' (explicitFormulaIntegrand chi 1) (-U) (-T) T
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def centeredExplicitFormulaTopBoundaryIntegral
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (U c T : Real) : Complex :=
  HIntegral' (explicitFormulaIntegrand chi x) (-U) c T -
    HIntegral' (explicitFormulaIntegrand chi 1) (-U) c T
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def centeredExplicitFormulaVerticalIntegral
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (c T : Real) : Complex :=
  explicitFormulaVerticalIntegral chi x c T -
    explicitFormulaVerticalIntegral chi 1 c T
end BombieriVinogradov.SiegelWalfisz
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
noncomputable def zeroHeightLogScale (N : Nat) (T : Real) : Real :=
  Real.log N + Real.log (T + 3) + 1
end BombieriVinogradov.SiegelWalfisz
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
structure SelectedHeightContourData
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (T C : Real) (exceptional : Option Complex) where
  height : Real
  height_lower : T <= height
  height_upper : height <= T + 1
  contour_identity :
    centeredExplicitFormulaVerticalIntegral chi x
        (optimizedPerronLine x) height =
      (-(lFunctionOriginMultiplicity chi : Complex) *
          Complex.log (x : Complex) +
        (-centeredTruncatedCriticalZeroSum chi x height exceptional +
          centeredExceptionalResidueSum chi x exceptional)) +
        (centeredExplicitFormulaBottomBoundaryIntegral chi x
            ((1 : Real) / 2) (optimizedPerronLine x) height +
          centeredExplicitFormulaLeftBoundaryIntegral chi x
            ((1 : Real) / 2) height +
          centeredExplicitFormulaTopBoundaryIntegral chi x
            ((1 : Real) / 2) (optimizedPerronLine x) height)
  top_bound :
    norm (centeredExplicitFormulaTopBoundaryIntegral chi x
        ((1 : Real) / 2) (optimizedPerronLine x) height) <=
      (1 / (2 * Real.pi)) *
        ((C * (zeroHeightLogScale N T) ^ 2) *
          (4 * (x : Real) / abs height) *
            abs (optimizedPerronLine x - (-(1 : Real) / 2)))
  bottom_bound :
    norm (centeredExplicitFormulaBottomBoundaryIntegral chi x
        ((1 : Real) / 2) (optimizedPerronLine x) height) <=
      (1 / (2 * Real.pi)) *
        ((C * (zeroHeightLogScale N T) ^ 2) *
          (4 * (x : Real) / abs (-height)) *
            abs ((-(1 : Real) / 2) - optimizedPerronLine x))
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
structure SelectedHeightResidualData
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (T CHeight CResidual : Real)
    (exceptional : Option Complex) where
  contour : SelectedHeightContourData chi x T CHeight exceptional
  residual_bound :
    norm
        (characterChebyshevHalfSum x chi +
          (lFunctionOriginMultiplicity chi : Complex) *
            Complex.log (x : Complex) +
          centeredTruncatedCriticalZeroSum chi x contour.height exceptional -
          centeredExceptionalResidueSum chi x exceptional) <=
      CResidual *
        ((x : Real) / T *
          (Real.log ((N * x : Nat) : Real)) ^ 2)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_centeredFormulaResidual_le
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {x : Nat} {T C : Real} {exceptional : Option Complex}
    (data : SelectedHeightContourData chi x T C exceptional)
    {P B : Real}
    (hPerron :
      norm (centeredExplicitFormulaVerticalIntegral chi x
        (optimizedPerronLine x) data.height -
          characterChebyshevHalfSum x chi) <= P)
    (hBoundary :
      norm
        (centeredExplicitFormulaBottomBoundaryIntegral chi x
            ((1 : Real) / 2) (optimizedPerronLine x) data.height +
          centeredExplicitFormulaLeftBoundaryIntegral chi x
            ((1 : Real) / 2) data.height +
          centeredExplicitFormulaTopBoundaryIntegral chi x
            ((1 : Real) / 2) (optimizedPerronLine x) data.height) <= B) :
    norm
        (characterChebyshevHalfSum x chi +
          (lFunctionOriginMultiplicity chi : Complex) *
            Complex.log (x : Complex) +
          centeredTruncatedCriticalZeroSum chi x data.height exceptional -
          centeredExceptionalResidueSum chi x exceptional) <=
      P + B := by
  have hIdentity :
      characterChebyshevHalfSum x chi +
          (lFunctionOriginMultiplicity chi : Complex) *
            Complex.log (x : Complex) +
          centeredTruncatedCriticalZeroSum chi x data.height exceptional -
          centeredExceptionalResidueSum chi x exceptional =
        -(centeredExplicitFormulaVerticalIntegral chi x
            (optimizedPerronLine x) data.height -
          characterChebyshevHalfSum x chi) +
        (centeredExplicitFormulaBottomBoundaryIntegral chi x
            ((1 : Real) / 2) (optimizedPerronLine x) data.height +
          centeredExplicitFormulaLeftBoundaryIntegral chi x
            ((1 : Real) / 2) data.height +
          centeredExplicitFormulaTopBoundaryIntegral chi x
            ((1 : Real) / 2) (optimizedPerronLine x) data.height) := by
    rw [data.contour_identity]
    ring
  rw [hIdentity]
  calc
    norm
        (-(centeredExplicitFormulaVerticalIntegral chi x
            (optimizedPerronLine x) data.height -
          characterChebyshevHalfSum x chi) +
        (centeredExplicitFormulaBottomBoundaryIntegral chi x
            ((1 : Real) / 2) (optimizedPerronLine x) data.height +
          centeredExplicitFormulaLeftBoundaryIntegral chi x
            ((1 : Real) / 2) data.height +
          centeredExplicitFormulaTopBoundaryIntegral chi x
            ((1 : Real) / 2) (optimizedPerronLine x) data.height)) <=
      norm (-(centeredExplicitFormulaVerticalIntegral chi x
          (optimizedPerronLine x) data.height -
        characterChebyshevHalfSum x chi)) +
      norm
        (centeredExplicitFormulaBottomBoundaryIntegral chi x
            ((1 : Real) / 2) (optimizedPerronLine x) data.height +
          centeredExplicitFormulaLeftBoundaryIntegral chi x
            ((1 : Real) / 2) data.height +
          centeredExplicitFormulaTopBoundaryIntegral chi x
            ((1 : Real) / 2) (optimizedPerronLine x) data.height) :=
      norm_add_le _ _
    _ =
      norm (centeredExplicitFormulaVerticalIntegral chi x
          (optimizedPerronLine x) data.height -
        characterChebyshevHalfSum x chi) +
      norm
        (centeredExplicitFormulaBottomBoundaryIntegral chi x
            ((1 : Real) / 2) (optimizedPerronLine x) data.height +
          centeredExplicitFormulaLeftBoundaryIntegral chi x
            ((1 : Real) / 2) data.height +
          centeredExplicitFormulaTopBoundaryIntegral chi x
            ((1 : Real) / 2) (optimizedPerronLine x) data.height) := by
      rw [norm_neg]
    _ <= P + B := add_le_add hPerron hBoundary
end BombieriVinogradov.SiegelWalfisz
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_centered_cpow_kernel_left_line_le
    (x : Nat) (hx : 1 <= x) {s : Complex}
    (hsRe : s.re = -(1 : Real) / 2) :
    norm (((x : Complex) ^ s - 1) / s) <=
      6 / (abs s.im + 1) := by
  have hxPos : 0 < x := Nat.zero_lt_of_lt hx
  have hxReal : (1 : Real) <= (x : Real) := Nat.one_le_cast.mpr hx
  have hPower :
      norm ((x : Complex) ^ s) <= 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hxPos s, hsRe]
    exact Real.rpow_le_one_of_one_le_of_nonpos hxReal (by norm_num)
  have hNumerator :
      norm ((x : Complex) ^ s - 1) <= 2 := by
    calc
      norm ((x : Complex) ^ s - 1) <=
          norm ((x : Complex) ^ s) + norm (1 : Complex) :=
        norm_sub_le _ _
      _ <= 1 + 1 := add_le_add hPower (by norm_num)
      _ = 2 := by norm_num
  have hReNorm : (1 : Real) / 2 <= norm s := by
    calc
      (1 : Real) / 2 = abs s.re := by rw [hsRe]; norm_num
      _ <= norm s := Complex.abs_re_le_norm s
  have hImNorm : abs s.im <= norm s := Complex.abs_im_le_norm s
  have hNormPos : 0 < norm s := by linarith
  have hScaleNorm : abs s.im + 1 <= 3 * norm s := by
    linarith
  have hThirdPos : 0 < (abs s.im + 1) / 3 := by positivity
  have hThirdLe : (abs s.im + 1) / 3 <= norm s := by
    linarith
  have hInv :
      1 / norm s <= 1 / ((abs s.im + 1) / 3) :=
    one_div_le_one_div_of_le hThirdPos hThirdLe
  rw [norm_div]
  calc
    norm ((x : Complex) ^ s - 1) / norm s <=
        2 / norm s :=
      div_le_div_of_nonneg_right hNumerator (norm_nonneg s)
    _ = 2 * (1 / norm s) := by ring
    _ <= 2 * (1 / ((abs s.im + 1) / 3)) :=
      mul_le_mul_of_nonneg_left hInv (by norm_num)
    _ = 6 / (abs s.im + 1) := by
      field_simp
      norm_num
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem DirichletCharacter.gammaFactor_ne_zero_of_neg_one_lt_re_of_ne_zero
    {N : Nat} (chi : DirichletCharacter Complex N) {s : Complex}
    (hs : -1 < s.re) (hs0 : Ne s 0) :
    Ne (chi.gammaFactor s) 0 := by
  cases chi.even_or_odd with
  | inl hEven =>
    rw [DirichletCharacter.gammaFactor, if_pos hEven]
    change Ne
      ((Real.pi : Complex) ^ (-s / 2) * Complex.Gamma (s / 2)) 0
    have hPower : Ne ((Real.pi : Complex) ^ (-s / 2)) 0 :=
      Complex.cpow_ne_zero_iff.mpr
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hGamma : Ne (Complex.Gamma (s / 2)) 0 := by
      apply Complex.Gamma_ne_zero
      intro n hn
      have hEq : s = -(2 * (n : Complex)) := by
        calc
          s = (s / 2) * 2 := by ring
          _ = (-(n : Complex)) * 2 := by rw [hn]
          _ = -(2 * (n : Complex)) := by ring
      cases n with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, neg_zero] at hEq
        exact hs0 hEq
      | succ n =>
        have hRe : s.re <= -2 := by
          rw [hEq]
          norm_num [Complex.mul_re]
        linarith
    exact mul_ne_zero hPower hGamma
  | inr hOdd =>
    rw [DirichletCharacter.gammaFactor, if_neg hOdd.not_even]
    change Ne
      ((Real.pi : Complex) ^ (-(s + 1) / 2) *
        Complex.Gamma ((s + 1) / 2)) 0
    have hPower : Ne ((Real.pi : Complex) ^ (-(s + 1) / 2)) 0 :=
      Complex.cpow_ne_zero_iff.mpr
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hGamma : Ne (Complex.Gamma ((s + 1) / 2)) 0 := by
      apply Complex.Gamma_ne_zero
      intro n hn
      have hPositive : 0 < ((s + 1) / 2).re := by
        rw [Complex.div_ofNat_re]
        simp only [Complex.add_re, Complex.one_re]
        linarith
      rw [hn] at hPositive
      have hNonpositive : (-(n : Complex)).re <= 0 := by norm_num
      exact (not_lt_of_ge hNonpositive) hPositive
    exact mul_ne_zero hPower hGamma
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem half_ne_neg_nat_of_neg_one_lt_re_of_ne_zero
    {s : Complex} (hs : -1 < s.re) (hs0 : Ne s 0) (m : Nat) :
    Ne (s / 2) (-(m : Complex)) := by
  intro hPole
  have hEq : s = -(2 * (m : Complex)) := by
    calc
      s = (s / 2) * 2 := by ring
      _ = (-(m : Complex)) * 2 := by rw [hPole]
      _ = -(2 * (m : Complex)) := by ring
  cases m with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, neg_zero] at hEq
    exact hs0 hEq
  | succ m =>
    have hRe : s.re <= -2 := by
      rw [hEq]
      norm_num [Complex.mul_re]
    linarith
theorem Gamma_half_ne_zero_of_neg_one_lt_re_of_ne_zero
    {s : Complex} (hs : -1 < s.re) (hs0 : Ne s 0) :
    Ne (Complex.Gamma (s / 2)) 0 := by
  apply Complex.Gamma_ne_zero
  exact half_ne_neg_nat_of_neg_one_lt_re_of_ne_zero hs hs0
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_digamma_half_le_log_of_re_eq_neg_one_half :
    exists C : Real, And (0 < C)
      (forall {s : Complex}, s.re = -(1 : Real) / 2 ->
        norm (Complex.digamma (s / 2)) <=
          C * Real.log (abs s.im + 2)) := by
  choose D hDPos hD using
    Complex.exists_norm_digamma_le_log
      (a := (3 : Real) / 4) (b := (3 : Real) / 4) (by norm_num)
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : Real := D + 4 / Real.log 2
  have hCPos : 0 < C := by
    dsimp [C]
    positivity
  refine Exists.intro C (And.intro hCPos ?_)
  intro s hsRe
  have hsRange : -1 < s.re := by
    rw [hsRe]
    norm_num
  have hs0 : Ne s 0 := by
    intro hsZero
    rw [hsZero] at hsRe
    norm_num at hsRe
  have hRecurrence :=
    Complex.digamma_apply_add_one (s / 2)
      (half_ne_neg_nat_of_neg_one_lt_re_of_ne_zero hsRange hs0)
  have hShift : s / 2 + 1 = (s + 2) / 2 := by ring
  rw [hShift] at hRecurrence
  have hIdentity :
      Complex.digamma (s / 2) =
        Complex.digamma ((s + 2) / 2) - Inv.inv (s / 2) := by
    rw [hRecurrence]
    ring
  have hShiftRe : ((s + 2) / 2).re = (3 : Real) / 4 := by
    rw [Complex.div_ofNat_re, Complex.add_re, hsRe]
    norm_num
  have hShiftedDigamma :=
    hD ((s + 2) / 2) (by rw [hShiftRe]) (by rw [hShiftRe])
  have hScale :
      Real.log (abs ((s + 2) / 2).im + 2) <=
        Real.log (abs s.im + 2) := by
    simpa using log_abs_im_div_two_add_two_le s
  have hShiftedDigammaLog :
      norm (Complex.digamma ((s + 2) / 2)) <=
        D * Real.log (abs s.im + 2) :=
    hShiftedDigamma.trans
      (mul_le_mul_of_nonneg_left hScale hDPos.le)
  have hHalfRe : (s / 2).re = -(1 : Real) / 4 := by
    rw [Complex.div_ofNat_re, hsRe]
    norm_num
  have hNormLower : (1 : Real) / 4 <= norm (s / 2) := by
    calc
      (1 : Real) / 4 = abs (s / 2).re := by
        rw [hHalfRe]
        norm_num
      _ <= norm (s / 2) := Complex.abs_re_le_norm _
  have hInv : norm (Inv.inv (s / 2)) <= (4 : Real) := by
    rw [norm_inv]
    have hReciprocal :
        1 / norm (s / 2) <= 1 / ((1 : Real) / 4) :=
      one_div_le_one_div_of_le (by norm_num) hNormLower
    have hQuarter : 1 / ((1 : Real) / 4) = 4 := by norm_num
    rw [hQuarter] at hReciprocal
    simpa only [one_div] using hReciprocal
  have hLogLower : Real.log 2 <= Real.log (abs s.im + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have hFourAbsorb :
      (4 : Real) <=
        (4 / Real.log 2) * Real.log (abs s.im + 2) := by
    calc
      (4 : Real) = (4 / Real.log 2) * Real.log 2 := by
        field_simp
      _ <= (4 / Real.log 2) * Real.log (abs s.im + 2) :=
        mul_le_mul_of_nonneg_left hLogLower
          (div_nonneg (by norm_num) hLogTwo.le)
  rw [hIdentity]
  calc
    norm (Complex.digamma ((s + 2) / 2) - Inv.inv (s / 2)) <=
        norm (Complex.digamma ((s + 2) / 2)) + norm (Inv.inv (s / 2)) :=
      norm_sub_le _ _
    _ <= D * Real.log (abs s.im + 2) + 4 :=
      add_le_add hShiftedDigammaLog hInv
    _ <= D * Real.log (abs s.im + 2) +
        (4 / Real.log 2) * Real.log (abs s.im + 2) :=
      add_le_add le_rfl hFourAbsorb
    _ = C * Real.log (abs s.im + 2) := by
      dsimp [C]
      ring
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem logDeriv_pi_cpow_mul_Gamma_half_add
    {shift s : Complex}
    (hGammaNe : Ne (Complex.Gamma ((s + shift) / 2)) 0)
    (hGammaDifferentiable :
      DifferentiableAt Complex Complex.Gamma ((s + shift) / 2)) :
    logDeriv
        (fun z : Complex =>
          (Real.pi : Complex) ^ (-(z + shift) / 2) *
            Complex.Gamma ((z + shift) / 2)) s =
      -(Real.log Real.pi : Complex) / 2 +
        (1 / 2 : Complex) * Complex.digamma ((s + shift) / 2) := by
  let power : Complex -> Complex :=
    fun z => (Real.pi : Complex) ^ (-(z + shift) / 2)
  let gamma : Complex -> Complex :=
    fun z => Complex.Gamma ((z + shift) / 2)
  have hPowerNe : Ne (power s) 0 := by
    simp [power, Real.pi_ne_zero]
  have hPowerDifferentiable : DifferentiableAt Complex power s := by
    exact (((differentiable_id.add_const shift).neg.div_const 2).const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt
  have hGammaDifferentiableAt : DifferentiableAt Complex gamma s :=
    hGammaDifferentiable.comp s
      (((differentiable_id.add_const shift).div_const
        (2 : Complex)).differentiableAt)
  have hSplit :
      logDeriv (fun z : Complex => power z * gamma z) s =
        logDeriv power s + logDeriv gamma s :=
    logDeriv_mul s hPowerNe hGammaNe
      hPowerDifferentiable hGammaDifferentiableAt
  have hPower :
      logDeriv power s = -(Real.log Real.pi : Complex) / 2 := by
    rw [logDeriv_apply,
      Complex.deriv_const_cpow
        (f := fun z : Complex => -(z + shift) / 2) (by fun_prop)]
    simp [power, Real.pi_ne_zero, Complex.ofReal_log Real.pi_pos.le]
    ring
  have hGamma :
      logDeriv gamma s =
        (1 / 2 : Complex) * Complex.digamma ((s + shift) / 2) := by
    have hComp :=
      logDeriv_comp
        (f := Complex.Gamma)
        (g := fun z : Complex => (z + shift) / 2)
        (x := s)
        hGammaDifferentiable
        (((differentiable_id.add_const shift).div_const
          (2 : Complex)).differentiableAt)
    change logDeriv
      (Function.comp Complex.Gamma (fun z : Complex => (z + shift) / 2)) s = _
    rw [hComp, Complex.digamma_def]
    simp
    ring
  change logDeriv (fun z : Complex => power z * gamma z) s = _
  rw [hSplit, hPower, hGamma]
theorem logDeriv_gammaFactor_of_even_of_neg_one_lt_re_of_ne_zero
    {N : Nat} {chi : DirichletCharacter Complex N}
    (hEven : DirichletCharacter.Even chi) {s : Complex}
    (hs : -1 < s.re) (hs0 : Ne s 0) :
    logDeriv chi.gammaFactor s =
      -(Real.log Real.pi : Complex) / 2 +
        (1 / 2 : Complex) * Complex.digamma (s / 2) := by
  unfold DirichletCharacter.gammaFactor
  simp only [if_pos hEven]
  change logDeriv
    (fun z : Complex =>
      (Real.pi : Complex) ^ (-z / 2) * Complex.Gamma (z / 2)) s = _
  have hGammaNe :=
    Gamma_half_ne_zero_of_neg_one_lt_re_of_ne_zero hs hs0
  have hGammaDifferentiable :
      DifferentiableAt Complex Complex.Gamma (s / 2) :=
    Complex.differentiableAt_Gamma (s / 2)
      (half_ne_neg_nat_of_neg_one_lt_re_of_ne_zero hs hs0)
  have hIdentity :=
    logDeriv_pi_cpow_mul_Gamma_half_add
      (shift := 0) (s := s)
      (by simpa only [add_zero] using hGammaNe)
      (by simpa only [add_zero] using hGammaDifferentiable)
  simpa only [add_zero] using hIdentity
theorem logDeriv_gammaFactor_of_odd_of_neg_one_lt_re
    {N : Nat} {chi : DirichletCharacter Complex N}
    (hOdd : DirichletCharacter.Odd chi) {s : Complex}
    (hs : -1 < s.re) :
    logDeriv chi.gammaFactor s =
      -(Real.log Real.pi : Complex) / 2 +
        (1 / 2 : Complex) * Complex.digamma ((s + 1) / 2) := by
  have hArgumentPositive : 0 < ((s + 1) / 2).re := by
    rw [Complex.div_ofNat_re]
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hGammaNe : Ne (Complex.Gamma ((s + 1) / 2)) 0 :=
    Complex.Gamma_ne_zero_of_re_pos hArgumentPositive
  have hGammaDifferentiable :
      DifferentiableAt Complex Complex.Gamma ((s + 1) / 2) := by
    apply Complex.differentiableAt_Gamma
    intro m hPole
    have hNonpositive : (-(m : Complex)).re <= 0 := by norm_num
    rw [hPole] at hArgumentPositive
    exact (not_lt_of_ge hNonpositive) hArgumentPositive
  unfold DirichletCharacter.gammaFactor
  simp only [if_neg hOdd.not_even]
  change logDeriv
    (fun z : Complex =>
      (Real.pi : Complex) ^ (-(z + 1) / 2) *
        Complex.Gamma ((z + 1) / 2)) s = _
  exact logDeriv_pi_cpow_mul_Gamma_half_add
    (shift := 1) (s := s) hGammaNe hGammaDifferentiable
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_logDeriv_gammaFactor_left_line_le_log_of_even :
    exists C : Real, And (0 < C)
      (forall {N : Nat} {chi : DirichletCharacter Complex N},
        DirichletCharacter.Even chi ->
          forall {s : Complex}, s.re = -(1 : Real) / 2 ->
            norm (logDeriv chi.gammaFactor s) <=
              C * Real.log (abs s.im + 2)) := by
  choose D hDPos hD using
    exists_norm_digamma_half_le_log_of_re_eq_neg_one_half
  let C : Real := Real.log Real.pi / Real.log 2 + D
  have hLogPi : 0 < Real.log Real.pi :=
    Real.log_pos ((by norm_num : (1 : Real) < 3).trans Real.pi_gt_three)
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCPos : 0 < C := by
    dsimp [C]
    positivity
  refine Exists.intro C (And.intro hCPos ?_)
  intro N chi hEven s hsRe
  have hsRange : -1 < s.re := by
    rw [hsRe]
    norm_num
  have hs0 : Ne s 0 := by
    intro hsZero
    rw [hsZero] at hsRe
    norm_num at hsRe
  have hCore :=
    norm_logDeriv_gammaFactor_le_log_of_formula hDPos
      (logDeriv_gammaFactor_of_even_of_neg_one_lt_re_of_ne_zero
        hEven hsRange hs0)
      (hD hsRe)
  exact hCore.2
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_digamma_add_one_half_le_log_of_re_eq_neg_one_half :
    exists C : Real, And (0 < C)
      (forall {s : Complex}, s.re = -(1 : Real) / 2 ->
        norm (Complex.digamma ((s + 1) / 2)) <=
          C * Real.log (abs s.im + 2)) := by
  choose C hCPos hC using
    Complex.exists_norm_digamma_le_log
      (a := (1 : Real) / 4) (b := (1 : Real) / 4) (by norm_num)
  refine Exists.intro C (And.intro hCPos ?_)
  intro s hsRe
  have hArgumentRe : ((s + 1) / 2).re = (1 : Real) / 4 := by
    rw [Complex.div_ofNat_re, Complex.add_re, hsRe]
    norm_num
  have hDigamma :=
    hC ((s + 1) / 2) (by rw [hArgumentRe]) (by rw [hArgumentRe])
  exact hDigamma.trans
    (mul_le_mul_of_nonneg_left
      (log_abs_im_add_one_div_two_add_two_le s) hCPos.le)
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_logDeriv_gammaFactor_left_line_le_log_of_odd :
    exists C : Real, And (0 < C)
      (forall {N : Nat} {chi : DirichletCharacter Complex N},
        DirichletCharacter.Odd chi ->
          forall {s : Complex}, s.re = -(1 : Real) / 2 ->
            norm (logDeriv chi.gammaFactor s) <=
              C * Real.log (abs s.im + 2)) := by
  choose D hDPos hD using
    exists_norm_digamma_add_one_half_le_log_of_re_eq_neg_one_half
  let C : Real := Real.log Real.pi / Real.log 2 + D
  have hLogPi : 0 < Real.log Real.pi :=
    Real.log_pos ((by norm_num : (1 : Real) < 3).trans Real.pi_gt_three)
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCPos : 0 < C := by
    dsimp [C]
    positivity
  refine Exists.intro C (And.intro hCPos ?_)
  intro N chi hOdd s hsRe
  have hsRange : -1 < s.re := by
    rw [hsRe]
    norm_num
  have hCore :=
    norm_logDeriv_gammaFactor_le_log_of_formula hDPos
      (logDeriv_gammaFactor_of_odd_of_neg_one_lt_re hOdd hsRange)
      (hD hsRe)
  exact hCore.2
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_logDeriv_gammaFactor_left_line_le_log :
    exists C : Real, And (0 < C)
      (forall {N : Nat} (chi : DirichletCharacter Complex N) {s : Complex},
        s.re = -(1 : Real) / 2 ->
          norm (logDeriv chi.gammaFactor s) <=
            C * Real.log (abs s.im + 2)) := by
  choose Ceven hCevenPos hCeven using
    exists_norm_logDeriv_gammaFactor_left_line_le_log_of_even
  choose Codd hCoddPos hCodd using
    exists_norm_logDeriv_gammaFactor_left_line_le_log_of_odd
  refine Exists.intro (Ceven + Codd)
    (And.intro (add_pos hCevenPos hCoddPos) ?_)
  intro N chi s hsRe
  have hLogNonneg : 0 <= Real.log (abs s.im + 2) := by
    apply Real.log_nonneg
    linarith [abs_nonneg s.im]
  cases chi.even_or_odd with
  | inl hEven =>
    calc
      norm (logDeriv chi.gammaFactor s) <=
          Ceven * Real.log (abs s.im + 2) :=
        hCeven hEven hsRe
      _ <= (Ceven + Codd) * Real.log (abs s.im + 2) :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right hCoddPos.le) hLogNonneg
  | inr hOdd =>
    calc
      norm (logDeriv chi.gammaFactor s) <=
          Codd * Real.log (abs s.im + 2) :=
        hCodd hOdd hsRe
      _ <= (Ceven + Codd) * Real.log (abs s.im + 2) :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hCevenPos.le) hLogNonneg
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem logDeriv_symmetricCompletedLFunction_eq_three_factors_of_regular
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) {s : Complex}
    (hLFunctionNe : Ne (chi.LFunction s) 0)
    (hGammaNe : Ne (chi.gammaFactor s) 0)
    (hGammaDifferentiable :
      DifferentiableAt Complex chi.gammaFactor s) :
    logDeriv (symmetricCompletedLFunction chi) s =
      (Real.log N : Complex) / 2 +
        (logDeriv chi.LFunction s + logDeriv chi.gammaFactor s) := by
  have hNNeOne : Ne N 1 := by
    intro hN
    exact hchi (chi.level_one' hN)
  have hCompletedValue :=
    chi.LFunction_eq_completed_div_gammaFactor s (Or.inr hNNeOne)
  have hCompletedNe : Ne (chi.completedLFunction s) 0 := by
    intro hCompletedZero
    apply hLFunctionNe
    rw [hCompletedValue, hCompletedZero]
    simp
  have hLFunctionDifferentiable :
      DifferentiableAt Complex chi.LFunction s :=
    DirichletCharacter.differentiableAt_LFunction chi s (Or.inr hchi)
  have hCompletedDifferentiable :
      DifferentiableAt Complex chi.completedLFunction s :=
    (chi.differentiable_completedLFunction hchi).differentiableAt
  have hLFunctionAsQuotient :
      chi.LFunction = fun z : Complex =>
        chi.completedLFunction z / chi.gammaFactor z := by
    funext z
    exact chi.LFunction_eq_completed_div_gammaFactor z (Or.inr hNNeOne)
  have hLFunctionLogDerivative :
      logDeriv chi.LFunction s =
        logDeriv chi.completedLFunction s -
          logDeriv chi.gammaFactor s := by
    rw [hLFunctionAsQuotient]
    exact logDeriv_div s hCompletedNe hGammaNe
      hCompletedDifferentiable hGammaDifferentiable
  have hNCast : Ne (N : Complex) 0 := by
    norm_num [NeZero.ne N]
  have hNormalizationNe :
      Ne ((N : Complex) ^ (s / 2)) 0 := by
    simp [hNCast]
  have hNormalizationDifferentiable :
      DifferentiableAt Complex
        (fun z : Complex => (N : Complex) ^ (z / 2)) s :=
    ((differentiable_id.div_const (2 : Complex)).const_cpow
      (.inl hNCast)).differentiableAt
  have hOuter :=
    logDeriv_mul s hNormalizationNe hCompletedNe
      hNormalizationDifferentiable hCompletedDifferentiable
  calc
    logDeriv (symmetricCompletedLFunction chi) s =
        logDeriv (fun z : Complex => (N : Complex) ^ (z / 2)) s +
          logDeriv chi.completedLFunction s := by
      exact hOuter
    _ = (Real.log N : Complex) / 2 +
        logDeriv chi.completedLFunction s := by
      rw [logDeriv_symmetricNormalization]
    _ = (Real.log N : Complex) / 2 +
        (logDeriv chi.LFunction s + logDeriv chi.gammaFactor s) := by
      rw [hLFunctionLogDerivative]
      ring
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem DirichletCharacter.differentiableAt_gammaFactor_of_neg_one_lt_re_of_ne_zero
    {N : Nat} (chi : DirichletCharacter Complex N) {s : Complex}
    (hs : -1 < s.re) (hs0 : Ne s 0) :
    DifferentiableAt Complex chi.gammaFactor s := by
  cases chi.even_or_odd with
  | inl hEven =>
    unfold DirichletCharacter.gammaFactor
    simp only [if_pos hEven]
    refine DifferentiableAt.mul ?_ ?_
    exact ((differentiable_id.neg.div_const 2).const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt
    apply (Complex.differentiableAt_Gamma (s / 2) ?_).comp s
      ((differentiable_id.div_const (2 : Complex)).differentiableAt)
    intro m hPole
    have hEq : s = -(2 * (m : Complex)) := by
      calc
        s = (s / 2) * 2 := by ring
        _ = (-(m : Complex)) * 2 := by rw [hPole]
        _ = -(2 * (m : Complex)) := by ring
    cases m with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, neg_zero] at hEq
      exact hs0 hEq
    | succ m =>
      have hRe : s.re <= -2 := by
        rw [hEq]
        norm_num [Complex.mul_re]
      linarith
  | inr hOdd =>
    unfold DirichletCharacter.gammaFactor
    simp only [if_neg hOdd.not_even]
    refine DifferentiableAt.mul ?_ ?_
    exact (((differentiable_id.add_const (1 : Complex)).neg.div_const 2).const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt
    apply (Complex.differentiableAt_Gamma ((s + 1) / 2) ?_).comp s
      (((differentiable_id.add_const (1 : Complex)).div_const
        (2 : Complex)).differentiableAt)
    intro m hPole
    have hPositive : 0 < ((s + 1) / 2).re := by
      rw [Complex.div_ofNat_re]
      simp only [Complex.add_re, Complex.one_re]
      linarith
    rw [hPole] at hPositive
    have hNonpositive : (-(m : Complex)).re <= 0 := by norm_num
    exact (not_lt_of_ge hNonpositive) hPositive
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem re_pos_of_LFunction_eq_zero_of_neg_one_lt_re
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {s : Complex} (hsLower : -1 < s.re) (hs0 : Ne s 0)
    (hzero : chi.LFunction s = 0) :
    0 < s.re := by
  have hGammaNe : Ne (chi.gammaFactor s) 0 :=
    DirichletCharacter.gammaFactor_ne_zero_of_neg_one_lt_re_of_ne_zero
      chi hsLower hs0
  have hCompletedProduct :
      chi.completedLFunction s = chi.LFunction s * chi.gammaFactor s := by
    exact ((eq_div_iff hGammaNe).mp
      (chi.LFunction_eq_completed_div_gammaFactor s (Or.inl hs0))).symm
  have hSymmetricZero : symmetricCompletedLFunction chi s = 0 := by
    rw [symmetricCompletedLFunction, hCompletedProduct, hzero]
    simp
  by_contra hnot
  have hReflectedRe :
      1 <= (1 - (starRingEnd Complex) s).re := by
    have hConjRe : ((starRingEnd Complex) s).re = s.re := by simp
    rw [Complex.sub_re, hConjRe]
    norm_num
    linarith
  have hReflectedZero :
      symmetricCompletedLFunction chi
        (1 - (starRingEnd Complex) s) = 0 := by
    rw [symmetricCompletedLFunction_one_sub_conj hchi hPrimitive,
      hSymmetricZero, map_zero, mul_zero]
  exact symmetricCompletedLFunction_ne_zero_of_one_le_re
    hchi hReflectedRe hReflectedZero
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem logDeriv_LFunction_left_line_eq_reflected
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {s : Complex} (hsRe : s.re = -(1 : Real) / 2) :
    logDeriv chi.LFunction s =
      -(Real.log N : Complex) -
        logDeriv (Inv.inv chi).LFunction (1 - s) -
        logDeriv (Inv.inv chi).gammaFactor (1 - s) -
        logDeriv chi.gammaFactor s := by
  have hsRange : -1 < s.re := by
    rw [hsRe]
    norm_num
  have hs0 : Ne s 0 := by
    intro hsZero
    rw [hsZero] at hsRe
    norm_num at hsRe
  have hLFunctionNe : Ne (chi.LFunction s) 0 := by
    intro hZero
    have hPositive :=
      re_pos_of_LFunction_eq_zero_of_neg_one_lt_re
        hchi hPrimitive hsRange hs0 hZero
    rw [hsRe] at hPositive
    norm_num at hPositive
  have hGammaNe : Ne (chi.gammaFactor s) 0 :=
    DirichletCharacter.gammaFactor_ne_zero_of_neg_one_lt_re_of_ne_zero
      chi hsRange hs0
  have hGammaDifferentiable :
      DifferentiableAt Complex chi.gammaFactor s :=
    DirichletCharacter.differentiableAt_gammaFactor_of_neg_one_lt_re_of_ne_zero
      chi hsRange hs0
  have hLeft :=
    logDeriv_symmetricCompletedLFunction_eq_three_factors_of_regular
      hchi hLFunctionNe hGammaNe hGammaDifferentiable
  have hInvNe : Ne (Inv.inv chi) 1 :=
    BombieriVinogradov.DirichletCharacter.inv_ne_one_of_ne_one hchi
  have hRightRe : 1 < (1 - s).re := by
    rw [Complex.sub_re, hsRe]
    norm_num
  have hRight :=
    logDeriv_symmetricCompletedLFunction_eq_three_factors
      hInvNe hRightRe
  have hReflectionRaw :=
    logDeriv_symmetricCompletedLFunction_one_sub
      hchi hPrimitive (1 - s)
  have hReflection :
      logDeriv (symmetricCompletedLFunction chi) s =
        -logDeriv (symmetricCompletedLFunction (Inv.inv chi)) (1 - s) := by
    simpa using hReflectionRaw
  rw [hLeft, hRight] at hReflection
  linear_combination hReflection
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_logDeriv_LFunction_le_log_of_re_eq_three_halves :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N]
        (chi : DirichletCharacter Complex N) {s : Complex},
          s.re = (3 : Real) / 2 ->
            norm (logDeriv chi.LFunction s) <=
              C * Real.log (abs s.im + 2)) := by
  let Z : Real :=
    norm (-deriv riemannZeta ((3 : Complex) / 2) /
      riemannZeta ((3 : Complex) / 2))
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : Real := Z / Real.log 2 + 1
  have hCPos : 0 < C := by
    dsimp [C]
    positivity
  refine Exists.intro C (And.intro hCPos ?_)
  intro N inst chi s hsRe
  have hsRight : 1 < s.re := by
    rw [hsRe]
    norm_num
  have hMajorant := norm_neg_logDeriv_LFunction_le_zeta_re chi hsRight
  have hRaw : norm (logDeriv chi.LFunction s) <= Z := by
    rw [logDeriv_apply]
    rw [hsRe] at hMajorant
    simpa [Z] using hMajorant
  have hLogLower : Real.log 2 <= Real.log (abs s.im + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have hZAbsorb :
      Z <= (Z / Real.log 2) * Real.log (abs s.im + 2) := by
    calc
      Z = (Z / Real.log 2) * Real.log 2 := by
        field_simp
      _ <= (Z / Real.log 2) * Real.log (abs s.im + 2) :=
        mul_le_mul_of_nonneg_left hLogLower
          (div_nonneg (norm_nonneg _) hLogTwo.le)
  have hLogNonneg : 0 <= Real.log (abs s.im + 2) :=
    Real.log_nonneg (by linarith [abs_nonneg s.im])
  calc
    norm (logDeriv chi.LFunction s) <= Z := hRaw
    _ <= (Z / Real.log 2) * Real.log (abs s.im + 2) := hZAbsorb
    _ <= C * Real.log (abs s.im + 2) := by
      apply mul_le_mul_of_nonneg_right
      exact le_add_of_nonneg_right (by norm_num)
      exact hLogNonneg
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_logDeriv_LFunction_left_line_le :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N]
        {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall {s : Complex}, s.re = -(1 : Real) / 2 ->
              norm (logDeriv chi.LFunction s) <=
                abs (Real.log N) +
                  C * Real.log (abs s.im + 2)) := by
  choose CRightL hCRightLPos hRightL using
    exists_norm_logDeriv_LFunction_le_log_of_re_eq_three_halves
  choose CRightGamma hCRightGammaPos hRightGamma using
    exists_norm_logDeriv_gammaFactor_le_log
  choose CLeftGamma hCLeftGammaPos hLeftGamma using
    exists_norm_logDeriv_gammaFactor_left_line_le_log
  let C : Real := CRightL + CRightGamma + CLeftGamma
  have hCPos : 0 < C := by
    dsimp [C]
    positivity
  refine Exists.intro C (And.intro hCPos ?_)
  intro N inst chi hchi hPrimitive s hsRe
  have hReflection :=
    logDeriv_LFunction_left_line_eq_reflected hchi hPrimitive hsRe
  have hRightRe : (1 - s).re = (3 : Real) / 2 := by
    rw [Complex.sub_re, hsRe]
    norm_num
  have hRightLAt := hRightL (Inv.inv chi) hRightRe
  have hRightLAtScale :
      norm (logDeriv (Inv.inv chi).LFunction (1 - s)) <=
        CRightL * Real.log (abs s.im + 2) := by
    simpa using hRightLAt
  have hRightGammaAt :=
    hRightGamma (Inv.inv chi)
      (by rw [hRightRe]; norm_num)
      (by rw [hRightRe]; norm_num)
  have hRightGammaAtScale :
      norm (logDeriv (Inv.inv chi).gammaFactor (1 - s)) <=
        CRightGamma * Real.log (abs s.im + 2) := by
    simpa using hRightGammaAt
  have hLeftGammaAt := hLeftGamma chi hsRe
  rw [hReflection]
  calc
    norm
        (-((Real.log (N : Real) : Real) : Complex) -
          logDeriv (Inv.inv chi).LFunction (1 - s) -
          logDeriv (Inv.inv chi).gammaFactor (1 - s) -
          logDeriv chi.gammaFactor s) <=
        ((norm (-((Real.log (N : Real) : Real) : Complex)) +
          norm (logDeriv (Inv.inv chi).LFunction (1 - s))) +
          norm (logDeriv (Inv.inv chi).gammaFactor (1 - s))) +
          norm (logDeriv chi.gammaFactor s) := by
      calc
        norm
            (-((Real.log (N : Real) : Real) : Complex) -
              logDeriv (Inv.inv chi).LFunction (1 - s) -
              logDeriv (Inv.inv chi).gammaFactor (1 - s) -
              logDeriv chi.gammaFactor s) <=
            norm
                (-((Real.log (N : Real) : Real) : Complex) -
                  logDeriv (Inv.inv chi).LFunction (1 - s) -
                  logDeriv (Inv.inv chi).gammaFactor (1 - s)) +
              norm (logDeriv chi.gammaFactor s) :=
          norm_sub_le _ _
        _ <=
            (norm
                (-((Real.log (N : Real) : Real) : Complex) -
                  logDeriv (Inv.inv chi).LFunction (1 - s)) +
              norm (logDeriv (Inv.inv chi).gammaFactor (1 - s))) +
              norm (logDeriv chi.gammaFactor s) :=
          add_le_add (norm_sub_le _ _) (le_refl _)
        _ <=
            ((norm (-((Real.log (N : Real) : Real) : Complex)) +
              norm (logDeriv (Inv.inv chi).LFunction (1 - s))) +
              norm (logDeriv (Inv.inv chi).gammaFactor (1 - s))) +
              norm (logDeriv chi.gammaFactor s) :=
          add_le_add
            (add_le_add (norm_sub_le _ _) (le_refl _))
            (le_refl _)
    _ <=
        ((abs (Real.log N) +
          CRightL * Real.log (abs s.im + 2)) +
          CRightGamma * Real.log (abs s.im + 2)) +
          CLeftGamma * Real.log (abs s.im + 2) := by
      apply add_le_add
      apply add_le_add
      apply add_le_add
      exact le_of_eq (by
        simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs])
      exact hRightLAtScale
      exact hRightGammaAtScale
      exact hLeftGammaAt
    _ = abs (Real.log N) + C * Real.log (abs s.im + 2) := by
      dsimp [C]
      ring
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_centered_explicitFormulaIntegrand_left_line_le :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N]
        {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall {x : Nat}, 1 <= x ->
              forall {s : Complex}, s.re = -(1 : Real) / 2 ->
                norm (explicitFormulaIntegrand chi x s -
                    explicitFormulaIntegrand chi 1 s) <=
                  (abs (Real.log N) +
                      C * Real.log (abs s.im + 2)) *
                    (6 / (abs s.im + 1))) := by
  choose C hCPos hLFunction using
    exists_norm_logDeriv_LFunction_left_line_le
  refine Exists.intro C (And.intro hCPos ?_)
  intro N inst chi hchi hPrimitive x hx s hsRe
  have hLFunctionAt := hLFunction hchi hPrimitive hsRe
  have hLBoundNonneg :
      0 <= abs (Real.log N) +
          C * Real.log (abs s.im + 2) :=
    (norm_nonneg (logDeriv chi.LFunction s)).trans hLFunctionAt
  have hKernel :=
    norm_centered_cpow_kernel_left_line_le x hx hsRe
  have hIdentity :
      explicitFormulaIntegrand chi x s -
          explicitFormulaIntegrand chi 1 s =
        logDeriv chi.LFunction s *
          (-(((x : Complex) ^ s - 1) / s)) := by
    simp [explicitFormulaIntegrand]
    ring
  rw [hIdentity, norm_mul, norm_neg]
  exact mul_le_mul hLFunctionAt hKernel
    (norm_nonneg _) hLBoundNonneg
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem LFunction_ne_zero_of_re_eq_neg_one_half
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {s : Complex} (hsRe : s.re = -(1 : Real) / 2) :
    Ne (chi.LFunction s) 0 := by
  have hsRange : -1 < s.re := by
    rw [hsRe]
    norm_num
  have hs0 : Ne s 0 := by
    intro hsZero
    rw [hsZero] at hsRe
    norm_num at hsRe
  intro hZero
  have hPositive :=
    re_pos_of_LFunction_eq_zero_of_neg_one_lt_re
      hchi hPrimitive hsRange hs0 hZero
  rw [hsRe] at hPositive
  norm_num at hPositive
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem continuous_explicitFormulaIntegrand_left_line
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (x : Nat) (hx : 0 < x) :
    Continuous (fun t : Real =>
      explicitFormulaIntegrand chi x
        (((-(1 : Real) / 2 : Real) : Complex) +
          (t : Complex) * Complex.I)) := by
  let path : Real -> Complex := fun t =>
    (((-(1 : Real) / 2 : Real) : Complex) +
      (t : Complex) * Complex.I)
  have hPath : Continuous path := by
    dsimp [path]
    fun_prop
  have hPathRe :
      forall t : Real, (path t).re = -(1 : Real) / 2 := by
    intro t
    dsimp [path]
    simp
  have hPathNe : forall t : Real, Ne (path t) 0 := by
    intro t ht
    have htRe := congrArg Complex.re ht
    rw [hPathRe t] at htRe
    norm_num at htRe
  have hLFunctionDifferentiable :=
    DirichletCharacter.differentiable_LFunction hchi
  have hLFunctionContinuous : Continuous chi.LFunction :=
    hLFunctionDifferentiable.continuous
  have hDerivContinuous : Continuous (deriv chi.LFunction) :=
    hLFunctionDifferentiable.contDiff.continuous_deriv (le_refl 1)
  have hLogDerivPath :
      Continuous (fun t : Real => logDeriv chi.LFunction (path t)) := by
    simp_rw [logDeriv_apply]
    exact (hDerivContinuous.comp hPath).div
      (hLFunctionContinuous.comp hPath)
      (fun t =>
        LFunction_ne_zero_of_re_eq_neg_one_half
          hchi hPrimitive (hPathRe t))
  have hxNe : Ne (x : Complex) 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hx)
  have hPowerContinuous :
      Continuous (fun s : Complex => (x : Complex) ^ s) :=
    continuous_iff_continuousAt.mpr
      (fun _ => continuousAt_const_cpow hxNe)
  change Continuous (fun t : Real =>
    logDeriv chi.LFunction (path t) *
      (-((x : Complex) ^ path t / path t)))
  exact hLogDerivPath.mul
    ((hPowerContinuous.comp hPath).div hPath hPathNe).neg
theorem intervalIntegrable_explicitFormulaIntegrand_left_line
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (x : Nat) (hx : 0 < x) (T : Real) :
    IntervalIntegrable
      (fun t : Real =>
        explicitFormulaIntegrand chi x
          (((-(1 : Real) / 2 : Real) : Complex) +
            (t : Complex) * Complex.I))
      MeasureTheory.volume (-T) T :=
  (continuous_explicitFormulaIntegrand_left_line
    hchi hPrimitive x hx).intervalIntegrable _ _
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.RealAnalysis
theorem continuous_log_weight_div_abs_add_one
    (A C : Real) :
    Continuous (fun t : Real =>
      (A + C * Real.log (abs t + 2)) *
        (6 / (abs t + 1))) := by
  have hAbsOne : Continuous (fun t : Real => abs t + 1) :=
    continuous_abs.add continuous_const
  have hAbsTwo : Continuous (fun t : Real => abs t + 2) :=
    continuous_abs.add continuous_const
  have hSixReciprocal :
      Continuous (fun t : Real => 6 / (abs t + 1)) :=
    continuous_const.div hAbsOne (fun t => by positivity)
  have hLog : Continuous (fun t : Real => Real.log (abs t + 2)) :=
    hAbsTwo.log (fun t => by positivity)
  exact (continuous_const.add (continuous_const.mul hLog)).mul
    hSixReciprocal
theorem intervalIntegrable_log_weight_div_abs_add_one
    (A C T : Real) :
    IntervalIntegrable
      (fun t : Real =>
        (A + C * Real.log (abs t + 2)) *
          (6 / (abs t + 1)))
      MeasureTheory.volume (-T) T :=
  (continuous_log_weight_div_abs_add_one A C).intervalIntegrable _ _
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem intervalIntegral_one_div_abs_add_one
    (T : Real) (hT : 0 <= T) :
    intervalIntegral (fun t : Real => 1 / (abs t + 1))
        (-T) T MeasureTheory.volume =
      2 * Real.log (T + 1) := by
  let f : Real -> Real := fun t => 1 / (abs t + 1)
  have hfContinuous : Continuous f := by
    dsimp [f]
    exact continuous_const.div (continuous_abs.add continuous_const)
      (fun t => by positivity)
  have hfNeg : IntervalIntegrable f MeasureTheory.volume (-T) 0 :=
    hfContinuous.intervalIntegrable _ _
  have hfPos : IntervalIntegrable f MeasureTheory.volume 0 T :=
    hfContinuous.intervalIntegrable _ _
  have hSplit :
      intervalIntegral f (-T) T MeasureTheory.volume =
        intervalIntegral f (-T) 0 MeasureTheory.volume +
          intervalIntegral f 0 T MeasureTheory.volume :=
    (intervalIntegral.integral_add_adjacent_intervals hfNeg hfPos).symm
  have hNegEq :
      intervalIntegral f (-T) 0 MeasureTheory.volume =
        intervalIntegral f 0 T MeasureTheory.volume := by
    have hComp :=
      intervalIntegral.integral_comp_neg
        (f := f) (a := 0) (b := T)
    simpa [f] using hComp.symm
  have hPos :
      intervalIntegral f 0 T MeasureTheory.volume =
        Real.log (T + 1) := by
    have hShift :=
      intervalIntegral.integral_comp_add_right
        (f := fun u : Real => u ^ (-1 : Int))
        (a := 0) (b := T) 1
    have hInv :=
      integral_inv_of_pos
        (a := (1 : Real)) (b := T + 1)
        (by norm_num) (by linarith)
    calc
      intervalIntegral f 0 T MeasureTheory.volume =
          intervalIntegral (fun t : Real => (t + 1) ^ (-1 : Int))
            0 T MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht0 : 0 <= t := by
          rw [Set.uIcc_of_le hT] at ht
          exact ht.1
        simp [abs_of_nonneg ht0]
      _ = intervalIntegral (fun u : Real => u ^ (-1 : Int))
            1 (T + 1) MeasureTheory.volume := by
        simpa only [zero_add] using hShift
      _ = Real.log ((T + 1) / 1) := by
        simpa only [zpow_neg_one] using hInv
      _ = Real.log (T + 1) := by simp
  rw [hSplit, hNegEq, hPos]
  ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem intervalIntegral_log_weight_div_abs_add_one_le
    (A C T : Real) (hC : 0 <= C) (hT : 0 <= T) :
    intervalIntegral
        (fun t : Real =>
          (A + C * Real.log (abs t + 2)) *
            (6 / (abs t + 1)))
        (-T) T MeasureTheory.volume <=
      12 * (A + C * Real.log (T + 2)) *
        Real.log (T + 1) := by
  let f : Real -> Real := fun t =>
    (A + C * Real.log (abs t + 2)) *
      (6 / (abs t + 1))
  let K : Real := A + C * Real.log (T + 2)
  let g : Real -> Real := fun t => K * (6 / (abs t + 1))
  have hfIntegrable :
      IntervalIntegrable f MeasureTheory.volume (-T) T := by
    exact intervalIntegrable_log_weight_div_abs_add_one A C T
  have hgIntegrable :
      IntervalIntegrable g MeasureTheory.volume (-T) T := by
    simpa [g, K] using
      intervalIntegrable_log_weight_div_abs_add_one K 0 T
  have hPointwise :
      forall t : Real, (Set.Icc (-T) T) t -> f t <= g t := by
    intro t ht
    have htAbs : abs t <= T := abs_le.mpr (And.intro ht.1 ht.2)
    have hLogBound :
        Real.log (abs t + 2) <= Real.log (T + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hWeight :
        A + C * Real.log (abs t + 2) <= K := by
      dsimp [K]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hLogBound hC) A
    have hKernelNonneg : 0 <= 6 / (abs t + 1) := by positivity
    dsimp [f, g]
    exact mul_le_mul_of_nonneg_right hWeight hKernelNonneg
  have hMono :
      intervalIntegral f (-T) T MeasureTheory.volume <=
        intervalIntegral g (-T) T MeasureTheory.volume :=
    intervalIntegral.integral_mono_on (by linarith)
      hfIntegrable hgIntegrable hPointwise
  calc
    intervalIntegral
        (fun t : Real =>
          (A + C * Real.log (abs t + 2)) *
            (6 / (abs t + 1)))
        (-T) T MeasureTheory.volume =
      intervalIntegral f (-T) T MeasureTheory.volume := by rfl
    _ <= intervalIntegral g (-T) T MeasureTheory.volume := hMono
    _ = K * intervalIntegral
          (fun t : Real => 6 / (abs t + 1))
          (-T) T MeasureTheory.volume := by
      dsimp [g]
      rw [intervalIntegral.integral_const_mul]
    _ = K * (6 * intervalIntegral
          (fun t : Real => 1 / (abs t + 1))
          (-T) T MeasureTheory.volume) := by
      congr 1
      rw [show (fun t : Real => 6 / (abs t + 1)) =
          fun t : Real => 6 * (1 / (abs t + 1)) by
        funext t
        ring]
      rw [intervalIntegral.integral_const_mul]
    _ = 12 * (A + C * Real.log (T + 2)) *
        Real.log (T + 1) := by
      rw [intervalIntegral_one_div_abs_add_one T hT]
      dsimp [K]
      ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_centered_left_boundary_integral_le :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N]
        {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall {x : Nat}, 1 <= x ->
              forall {T : Real}, 0 <= T ->
                norm
                    (centeredExplicitFormulaLeftBoundaryIntegral
                      chi x ((1 : Real) / 2) T) <=
                  (6 / Real.pi) *
                    (abs (Real.log N) +
                      C * Real.log (T + 2)) *
                    Real.log (T + 1)) := by
  choose C hCPos hPointwise using
    exists_norm_centered_explicitFormulaIntegrand_left_line_le
  refine Exists.intro C (And.intro hCPos ?_)
  intro N inst chi hchi hPrimitive x hx T hT
  let path : Real -> Complex := fun t =>
    (((-(1 : Real) / 2 : Real) : Complex) +
      (t : Complex) * Complex.I)
  let centered : Real -> Complex := fun t =>
    explicitFormulaIntegrand chi x (path t) -
      explicitFormulaIntegrand chi 1 (path t)
  let majorant : Real -> Real := fun t =>
    (abs (Real.log N) + C * Real.log (abs t + 2)) *
      (6 / (abs t + 1))
  have hxPos : 0 < x := Nat.zero_lt_of_lt hx
  have hIntX :
      IntervalIntegrable
        (fun t : Real => explicitFormulaIntegrand chi x (path t))
        MeasureTheory.volume (-T) T := by
    simpa [path] using
      intervalIntegrable_explicitFormulaIntegrand_left_line
        hchi hPrimitive x hxPos T
  have hIntOne :
      IntervalIntegrable
        (fun t : Real => explicitFormulaIntegrand chi 1 (path t))
        MeasureTheory.volume (-T) T := by
    simpa [path] using
      intervalIntegrable_explicitFormulaIntegrand_left_line
        hchi hPrimitive 1 (by norm_num) T
  have hMajorantIntegrable :
      IntervalIntegrable majorant MeasureTheory.volume (-T) T := by
    simpa [majorant] using
      BombieriVinogradov.RealAnalysis.intervalIntegrable_log_weight_div_abs_add_one
        (abs (Real.log N)) C T
  have hPointwiseAt :
      forall t : Real, norm (centered t) <= majorant t := by
    intro t
    have hsRe : (path t).re = -(1 : Real) / 2 := by
      dsimp [path]
      simp
    simpa [centered, majorant, path] using
      hPointwise hchi hPrimitive hx hsRe
  have hIntervalNorm :
      norm
          (intervalIntegral centered (-T) T MeasureTheory.volume) <=
        intervalIntegral majorant (-T) T MeasureTheory.volume := by
    exact intervalIntegral.norm_integral_le_of_norm_le
      (by linarith)
      (Filter.Eventually.of_forall (fun t _ => hPointwiseAt t))
      hMajorantIntegrable
  have hMajorantBound :
      intervalIntegral majorant (-T) T MeasureTheory.volume <=
        12 *
          (abs (Real.log N) + C * Real.log (T + 2)) *
          Real.log (T + 1) := by
    simpa [majorant] using
      BombieriVinogradov.RealAnalysis.intervalIntegral_log_weight_div_abs_add_one_le
        (abs (Real.log N)) C T hCPos.le hT
  have hBoundaryIdentity :
      centeredExplicitFormulaLeftBoundaryIntegral
          chi x ((1 : Real) / 2) T =
        (1 / (2 * (Real.pi : Complex) * Complex.I)) *
          Complex.I *
          intervalIntegral centered (-T) T MeasureTheory.volume := by
    unfold centeredExplicitFormulaLeftBoundaryIntegral
    simp only [VIntegral', VIntegral, smul_eq_mul]
    rw [intervalIntegral.integral_sub hIntX hIntOne]
    dsimp [centered, path]
    ring_nf
  have hNormFactor :
      norm (1 / (2 * (Real.pi : Complex) * Complex.I)) *
          norm Complex.I =
        1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, norm_mul]
    simp [Complex.norm_I, abs_of_pos Real.pi_pos]
  calc
    norm
        (centeredExplicitFormulaLeftBoundaryIntegral
          chi x ((1 : Real) / 2) T) =
      (1 / (2 * Real.pi)) *
        norm (intervalIntegral centered (-T) T MeasureTheory.volume) := by
      rw [hBoundaryIdentity, norm_mul, norm_mul, hNormFactor]
    _ <= (1 / (2 * Real.pi)) *
        intervalIntegral majorant (-T) T MeasureTheory.volume :=
      mul_le_mul_of_nonneg_left hIntervalNorm (by positivity)
    _ <= (1 / (2 * Real.pi)) *
        (12 *
          (abs (Real.log N) + C * Real.log (T + 2)) *
          Real.log (T + 1)) :=
      mul_le_mul_of_nonneg_left hMajorantBound (by positivity)
    _ = (6 / Real.pi) *
        (abs (Real.log N) + C * Real.log (T + 2)) *
        Real.log (T + 1) := by
      field_simp [ne_of_gt Real.pi_pos]
      ring
end BombieriVinogradov.SiegelWalfisz
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_selectedHeight_boundary_sum_le :
    exists CLeft : Real, And (0 < CLeft)
      (forall {N : Nat} [NeZero N]
        {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall {x : Nat}, 2 < x ->
              forall {T C : Real}, 2 <= T ->
                forall {exceptional : Option Complex},
                  forall data :
                    SelectedHeightContourData chi x T C exceptional,
      norm
          (centeredExplicitFormulaBottomBoundaryIntegral chi x
              ((1 : Real) / 2) (optimizedPerronLine x) data.height +
            centeredExplicitFormulaLeftBoundaryIntegral chi x
              ((1 : Real) / 2) data.height +
            centeredExplicitFormulaTopBoundaryIntegral chi x
              ((1 : Real) / 2) (optimizedPerronLine x) data.height) <=
        (1 / (2 * Real.pi)) *
            ((C * (zeroHeightLogScale N T) ^ 2) *
              (4 * (x : Real) / abs (-data.height)) *
                abs ((-(1 : Real) / 2) - optimizedPerronLine x)) +
          (6 / Real.pi) *
            (abs (Real.log N) + CLeft * Real.log (data.height + 2)) *
              Real.log (data.height + 1) +
          (1 / (2 * Real.pi)) *
            ((C * (zeroHeightLogScale N T) ^ 2) *
              (4 * (x : Real) / abs data.height) *
                abs (optimizedPerronLine x - (-(1 : Real) / 2)))) := by
  choose CLeft hCLeftPos hLeft using
    exists_norm_centered_left_boundary_integral_le
  refine Exists.intro CLeft (And.intro hCLeftPos ?_)
  intro N inst chi hchi hPrimitive x hx T C hT exceptional data
  have hxOne : 1 <= x :=
    le_trans (by norm_num) (Nat.le_of_lt hx)
  have hHeightNonneg : 0 <= data.height := by
    linarith [data.height_lower]
  have hLeftBound :
      norm (centeredExplicitFormulaLeftBoundaryIntegral chi x
        ((1 : Real) / 2) data.height) <=
          (6 / Real.pi) *
            (abs (Real.log N) + CLeft * Real.log (data.height + 2)) *
              Real.log (data.height + 1) :=
    hLeft hchi hPrimitive hxOne hHeightNonneg
  calc
    norm
        (centeredExplicitFormulaBottomBoundaryIntegral chi x
            ((1 : Real) / 2) (optimizedPerronLine x) data.height +
          centeredExplicitFormulaLeftBoundaryIntegral chi x
            ((1 : Real) / 2) data.height +
          centeredExplicitFormulaTopBoundaryIntegral chi x
            ((1 : Real) / 2) (optimizedPerronLine x) data.height) <=
      norm
          (centeredExplicitFormulaBottomBoundaryIntegral chi x
              ((1 : Real) / 2) (optimizedPerronLine x) data.height +
            centeredExplicitFormulaLeftBoundaryIntegral chi x
              ((1 : Real) / 2) data.height) +
        norm (centeredExplicitFormulaTopBoundaryIntegral chi x
          ((1 : Real) / 2) (optimizedPerronLine x) data.height) :=
      norm_add_le _ _
    _ <=
      (norm (centeredExplicitFormulaBottomBoundaryIntegral chi x
          ((1 : Real) / 2) (optimizedPerronLine x) data.height) +
        norm (centeredExplicitFormulaLeftBoundaryIntegral chi x
          ((1 : Real) / 2) data.height)) +
        norm (centeredExplicitFormulaTopBoundaryIntegral chi x
          ((1 : Real) / 2) (optimizedPerronLine x) data.height) :=
      add_le_add (norm_add_le _ _) le_rfl
    _ <= _ :=
      add_le_add (add_le_add data.bottom_bound hLeftBound) data.top_bound
end BombieriVinogradov.SiegelWalfisz
end
end
section
namespace BombieriVinogradov.RealAnalysis
theorem normalized_horizontal_product_le
    {C Z2 X H W T L2 : Real}
    (hC : 0 <= C) (hX : 0 <= X)
    (hT : 0 < T) (hTH : T <= H)
    (hZ : Z2 <= 9 * L2) (hL2 : 0 <= L2)
    (hW0 : 0 <= W) (hW : W <= 3) :
    (1 / (2 * Real.pi)) * ((C * Z2) * (4 * X / H) * W) <=
      (54 / Real.pi) * C * (X / T * L2) := by
  have hH : 0 < H := hT.trans_le hTH
  have hPiFactorNonneg : 0 <= 1 / (2 * Real.pi) := by positivity
  have hCZ :
      C * Z2 <= C * (9 * L2) :=
    mul_le_mul_of_nonneg_left hZ hC
  have hHeight :
      4 * X / H <= 4 * X / T :=
    div_le_div_of_nonneg_left
      (mul_nonneg (by norm_num) hX) hT hTH
  have hLowerHeight : 0 <= 4 * X / H :=
    div_nonneg (mul_nonneg (by norm_num) hX) hH.le
  have hUpperScale : 0 <= C * (9 * L2) :=
    mul_nonneg hC (mul_nonneg (by norm_num) hL2)
  have hUpperHeight : 0 <= 4 * X / T :=
    div_nonneg (mul_nonneg (by norm_num) hX) hT.le
  have hTwoFactors :
      (C * Z2) * (4 * X / H) <=
        (C * (9 * L2)) * (4 * X / T) := by
    apply (mul_le_mul_of_nonneg_right hCZ hLowerHeight).trans
    exact mul_le_mul_of_nonneg_left hHeight hUpperScale
  have hUpperTwoFactors :
      0 <= (C * (9 * L2)) * (4 * X / T) :=
    mul_nonneg hUpperScale hUpperHeight
  have hThreeFactors :
      (C * Z2) * (4 * X / H) * W <=
        (C * (9 * L2)) * (4 * X / T) * 3 := by
    apply (mul_le_mul_of_nonneg_right hTwoFactors hW0).trans
    exact mul_le_mul_of_nonneg_left hW hUpperTwoFactors
  calc
    (1 / (2 * Real.pi)) * ((C * Z2) * (4 * X / H) * W) <=
        (1 / (2 * Real.pi)) *
          ((C * (9 * L2)) * (4 * X / T) * 3) :=
      mul_le_mul_of_nonneg_left hThreeFactors hPiFactorNonneg
    _ = (54 / Real.pi) * C * (X / T * L2) := by ring
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.RealAnalysis
theorem abs_eq_self_of_two_le_of_le
    {T Tprime : Real} (hT : 2 <= T) (hLower : T <= Tprime) :
    abs Tprime = Tprime := by
  exact abs_of_nonneg
    ((by norm_num : (0 : Real) <= 2).trans (hT.trans hLower))
theorem abs_neg_eq_self_of_two_le_of_le
    {T Tprime : Real} (hT : 2 <= T) (hLower : T <= Tprime) :
    abs (-Tprime) = Tprime := by
  rw [abs_neg]
  exact abs_eq_self_of_two_le_of_le hT hLower
end BombieriVinogradov.RealAnalysis
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem abs_optimizedPerronLine_sub_neg_half_le_three
    {x : Nat} (hx : 2 < x) :
    abs (optimizedPerronLine x - (-(1 : Real) / 2)) <= 3 := by
  have hNonneg :
      0 <= optimizedPerronLine x - (-(1 : Real) / 2) := by
    linarith [optimizedPerronLine_gt_one hx]
  rw [abs_of_nonneg hNonneg]
  linarith [optimizedPerronLine_le_two hx]
theorem abs_neg_half_sub_optimizedPerronLine_le_three
    {x : Nat} (hx : 2 < x) :
    abs ((-(1 : Real) / 2) - optimizedPerronLine x) <= 3 := by
  have hNeg :
      (-(1 : Real) / 2) - optimizedPerronLine x =
        -(optimizedPerronLine x - (-(1 : Real) / 2)) := by
    ring
  rw [hNeg, abs_neg]
  exact abs_optimizedPerronLine_sub_neg_half_le_three hx
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem selectedHeight_scale_data
    {N : Nat} [NeZero N] (hN : 3 <= N)
    {T Tprime : Real} (hT : 2 <= T)
    (hLower : T <= Tprime) (hUpper : Tprime <= T + 1) :
    And (1 <= zeroHeightLogScale N T)
      (And (2 <= abs Tprime)
        (Real.log N + Real.log (abs Tprime + 2) <=
          zeroHeightLogScale N T)) := by
  have hNOneNat : 1 < N :=
    lt_of_lt_of_le (by norm_num) hN
  have hNOneRealRaw : ((1 : Nat) : Real) < (N : Real) :=
    (Nat.cast_lt).2 hNOneNat
  have hNOneReal : (1 : Real) < (N : Real) := by
    simpa using hNOneRealRaw
  have hLogNPos : 0 < Real.log N :=
    Real.log_pos hNOneReal
  have hTArgOne : (1 : Real) < T + 3 := by
    linarith
  have hLogTPos : 0 < Real.log (T + 3) :=
    Real.log_pos hTArgOne
  have hScaleOne : 1 <= zeroHeightLogScale N T := by
    dsimp [zeroHeightLogScale]
    linarith
  have hTprimeNonneg : 0 <= Tprime := by
    linarith
  have hAbsTprime : abs Tprime = Tprime :=
    abs_of_nonneg hTprimeNonneg
  have hAbsTprimeLower : 2 <= abs Tprime := by
    rw [hAbsTprime]
    exact hT.trans hLower
  have hCurrentArgPos : 0 < abs Tprime + 2 := by
    linarith [abs_nonneg Tprime]
  have hCurrentArgLe : abs Tprime + 2 <= T + 3 := by
    rw [hAbsTprime]
    linarith
  have hCurrentLogLe :
      Real.log (abs Tprime + 2) <= Real.log (T + 3) :=
    Real.log_le_log hCurrentArgPos hCurrentArgLe
  refine And.intro hScaleOne (And.intro hAbsTprimeLower ?_)
  dsimp [zeroHeightLogScale]
  linarith
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem zeroHeightLogScale_le_three_mul_sourceLog
    {N x : Nat} (hN : 3 <= N) (hx : 2 < x)
    {T : Real} (hT : 2 <= T) (hTx : T <= x) :
    zeroHeightLogScale N T <=
      3 * Real.log ((N * x : Nat) : Real) := by
  have hLogN :=
    log_level_le_log_level_mul_argument hN hx
  have hLogT :=
    log_height_add_three_le_log_level_mul_argument hN hx hT hTx
  have hLogOne :=
    one_le_log_level_mul_argument hN hx
  unfold zeroHeightLogScale
  linarith
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem zeroHeightLogScale_sq_le_nine_mul_sourceLog_sq
    {N x : Nat} [NeZero N] (hN : 3 <= N) (hx : 2 < x)
    {T : Real} (hT : 2 <= T) (hTx : T <= x) :
    (zeroHeightLogScale N T) ^ 2 <=
      9 * (Real.log ((N * x : Nat) : Real)) ^ 2 := by
  let Z := zeroHeightLogScale N T
  let L := Real.log ((N * x : Nat) : Real)
  have hZNonneg : 0 <= Z := by
    have hScale :=
      selectedHeight_scale_data
        (N := N) hN hT (Tprime := T) (le_refl T) (by linarith)
    exact zero_le_one.trans hScale.1
  have hLNonneg : 0 <= L := by
    exact zero_le_one.trans
      (by
        simpa [L] using one_le_log_level_mul_argument hN hx)
  have hBound : Z <= 3 * L := by
    simpa [Z, L] using
      zeroHeightLogScale_le_three_mul_sourceLog hN hx hT hTx
  have hProductNonneg :
      0 <= (3 * L - Z) * (3 * L + Z) :=
    mul_nonneg (sub_nonneg.mpr hBound)
      (add_nonneg (mul_nonneg (by norm_num) hLNonneg) hZNonneg)
  dsimp [Z, L] at *
  nlinarith
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem topHorizontalMajorant_le_sourceScale
    {N x : Nat} [NeZero N] {C : Real} (hC : 0 <= C)
    (hN : 3 <= N) (hx : 2 < x)
    {T Tprime : Real} (hT : 2 <= T) (hTx : T <= x)
    (hLower : T <= Tprime) :
    (1 / (2 * Real.pi)) *
        ((C * (zeroHeightLogScale N T) ^ 2) *
          (4 * (x : Real) / abs Tprime) *
            abs (optimizedPerronLine x - (-(1 : Real) / 2))) <=
      (54 / Real.pi) * C *
        ((x : Real) / T *
          (Real.log ((N * x : Nat) : Real)) ^ 2) := by
  have hTPos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hHeight : T <= abs Tprime := by
    rw [BombieriVinogradov.RealAnalysis.abs_eq_self_of_two_le_of_le
      hT hLower]
    exact hLower
  exact BombieriVinogradov.RealAnalysis.normalized_horizontal_product_le
    hC (Nat.cast_nonneg x) hTPos hHeight
    (zeroHeightLogScale_sq_le_nine_mul_sourceLog_sq
      hN hx hT hTx)
    (sq_nonneg _)
    (abs_nonneg _)
    (abs_optimizedPerronLine_sub_neg_half_le_three hx)
theorem bottomHorizontalMajorant_le_sourceScale
    {N x : Nat} [NeZero N] {C : Real} (hC : 0 <= C)
    (hN : 3 <= N) (hx : 2 < x)
    {T Tprime : Real} (hT : 2 <= T) (hTx : T <= x)
    (hLower : T <= Tprime) :
    (1 / (2 * Real.pi)) *
        ((C * (zeroHeightLogScale N T) ^ 2) *
          (4 * (x : Real) / abs (-Tprime)) *
            abs ((-(1 : Real) / 2) - optimizedPerronLine x)) <=
      (54 / Real.pi) * C *
        ((x : Real) / T *
          (Real.log ((N * x : Nat) : Real)) ^ 2) := by
  have hTPos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hHeight : T <= abs (-Tprime) := by
    rw [BombieriVinogradov.RealAnalysis.abs_neg_eq_self_of_two_le_of_le
      hT hLower]
    exact hLower
  exact BombieriVinogradov.RealAnalysis.normalized_horizontal_product_le
    hC (Nat.cast_nonneg x) hTPos hHeight
    (zeroHeightLogScale_sq_le_nine_mul_sourceLog_sq
      hN hx hT hTx)
    (sq_nonneg _)
    (abs_nonneg _)
    (abs_neg_half_sub_optimizedPerronLine_le_three hx)
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem abs_log_level_le_log_level_mul_argument
    {N x : Nat} (hN : 3 <= N) (hx : 2 < x) :
    abs (Real.log N) <= Real.log ((N * x : Nat) : Real) := by
  have hNOne : (1 : Real) <= (N : Real) :=
    (Nat.one_le_cast).mpr (le_trans (by norm_num) hN)
  rw [abs_of_nonneg (Real.log_nonneg hNOne)]
  exact log_level_le_log_level_mul_argument hN hx
theorem log_selectedHeight_add_two_le_log_level_mul_argument
    {N x : Nat} (hN : 3 <= N) (hx : 2 < x)
    {T Tprime : Real} (hT : 2 <= T)
    (hLower : T <= Tprime) (hUpper : Tprime <= T + 1)
    (hTx : T <= x) :
    Real.log (Tprime + 2) <=
      Real.log ((N * x : Nat) : Real) := by
  have hLocal :
      Real.log (Tprime + 2) <= Real.log (T + 3) :=
    Real.log_le_log (by linarith) (by linarith)
  exact hLocal.trans
    (log_height_add_three_le_log_level_mul_argument hN hx hT hTx)
theorem log_selectedHeight_add_one_le_log_level_mul_argument
    {N x : Nat} (hN : 3 <= N) (hx : 2 < x)
    {T Tprime : Real} (hT : 2 <= T)
    (hLower : T <= Tprime) (hUpper : Tprime <= T + 1)
    (hTx : T <= x) :
    Real.log (Tprime + 1) <=
      Real.log ((N * x : Nat) : Real) := by
  have hLocal :
      Real.log (Tprime + 1) <= Real.log (T + 3) :=
    Real.log_le_log (by linarith) (by linarith)
  exact hLocal.trans
    (log_height_add_three_le_log_level_mul_argument hN hx hT hTx)
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem leftBoundaryMajorant_le_sourceScale
    {N x : Nat} {CLeft : Real} (hCLeft : 0 <= CLeft)
    (hN : 3 <= N) (hx : 2 < x)
    {T Tprime : Real} (hT : 2 <= T) (hTx : T <= x)
    (hLower : T <= Tprime) (hUpper : Tprime <= T + 1) :
    (6 / Real.pi) *
        (abs (Real.log N) + CLeft * Real.log (Tprime + 2)) *
          Real.log (Tprime + 1) <=
      (6 / Real.pi) * (1 + CLeft) *
        ((x : Real) / T *
          (Real.log ((N * x : Nat) : Real)) ^ 2) := by
  let L := Real.log ((N * x : Nat) : Real)
  have hLOne : 1 <= L := by
    simpa [L] using one_le_log_level_mul_argument hN hx
  have hLNonneg : 0 <= L := zero_le_one.trans hLOne
  have hLevel :
      abs (Real.log N) <= L := by
    simpa [L] using abs_log_level_le_log_level_mul_argument hN hx
  have hHeightTwo :
      Real.log (Tprime + 2) <= L := by
    simpa [L] using
      log_selectedHeight_add_two_le_log_level_mul_argument
        hN hx hT hLower hUpper hTx
  have hHeightOne :
      Real.log (Tprime + 1) <= L := by
    simpa [L] using
      log_selectedHeight_add_one_le_log_level_mul_argument
        hN hx hT hLower hUpper hTx
  have hHeightTwoNonneg : 0 <= Real.log (Tprime + 2) :=
    Real.log_nonneg (by linarith)
  have hHeightOneNonneg : 0 <= Real.log (Tprime + 1) :=
    Real.log_nonneg (by linarith)
  have hFirst :
      abs (Real.log N) + CLeft * Real.log (Tprime + 2) <=
        (1 + CLeft) * L := by
    calc
      abs (Real.log N) + CLeft * Real.log (Tprime + 2) <=
          L + CLeft * L :=
        add_le_add hLevel
          (mul_le_mul_of_nonneg_left hHeightTwo hCLeft)
      _ = (1 + CLeft) * L := by ring
  have hUpperFirstNonneg : 0 <= (1 + CLeft) * L :=
    mul_nonneg (by linarith) hLNonneg
  have hLogProduct :
      (abs (Real.log N) + CLeft * Real.log (Tprime + 2)) *
          Real.log (Tprime + 1) <=
        (1 + CLeft) * L * L := by
    apply
      (mul_le_mul_of_nonneg_right hFirst hHeightOneNonneg).trans
    exact mul_le_mul_of_nonneg_left hHeightOne hUpperFirstNonneg
  have hPiFactorNonneg : 0 <= 6 / Real.pi := by positivity
  have hBoundaryLog :
      (6 / Real.pi) *
          ((abs (Real.log N) + CLeft * Real.log (Tprime + 2)) *
            Real.log (Tprime + 1)) <=
        (6 / Real.pi) * ((1 + CLeft) * L * L) :=
    mul_le_mul_of_nonneg_left hLogProduct hPiFactorNonneg
  have hTPos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hRatioRaw : T / T <= (x : Real) / T :=
    (div_le_div_iff_of_pos_right hTPos).2 hTx
  have hRatioOne : 1 <= (x : Real) / T := by
    simpa [ne_of_gt hTPos] using hRatioRaw
  have hAbsorb :
      L ^ 2 <= (x : Real) / T * L ^ 2 := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hRatioOne (sq_nonneg L)
  calc
    (6 / Real.pi) *
        (abs (Real.log N) + CLeft * Real.log (Tprime + 2)) *
          Real.log (Tprime + 1) =
      (6 / Real.pi) *
        ((abs (Real.log N) + CLeft * Real.log (Tprime + 2)) *
          Real.log (Tprime + 1)) := by ring
    _ <= (6 / Real.pi) * ((1 + CLeft) * L * L) :=
      hBoundaryLog
    _ = (6 / Real.pi) * (1 + CLeft) * L ^ 2 := by
      ring
    _ <= (6 / Real.pi) * (1 + CLeft) *
        ((x : Real) / T * L ^ 2) := by
      have hCoeff : 0 <= (6 / Real.pi) * (1 + CLeft) :=
        mul_nonneg hPiFactorNonneg (by linarith)
      apply mul_le_mul_of_nonneg_left hAbsorb hCoeff
    _ = (6 / Real.pi) * (1 + CLeft) *
        ((x : Real) / T *
          (Real.log ((N * x : Nat) : Real)) ^ 2) := by
      rfl
end BombieriVinogradov.SiegelWalfisz
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_selectedHeight_boundary_sum_le_sourceScale :
    exists CLeft : Real, And (0 < CLeft)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall {x : Nat}, 2 < x ->
              forall {T C : Real}, 0 <= C -> 2 <= T -> T <= x ->
                forall {exceptional : Option Complex},
                  forall data :
                    SelectedHeightContourData chi x T C exceptional,
      norm
          (centeredExplicitFormulaBottomBoundaryIntegral chi x
              ((1 : Real) / 2) (optimizedPerronLine x) data.height +
            centeredExplicitFormulaLeftBoundaryIntegral chi x
              ((1 : Real) / 2) data.height +
            centeredExplicitFormulaTopBoundaryIntegral chi x
              ((1 : Real) / 2) (optimizedPerronLine x) data.height) <=
        ((108 / Real.pi) * C + (6 / Real.pi) * (1 + CLeft)) *
          ((x : Real) / T *
            (Real.log ((N * x : Nat) : Real)) ^ 2)) := by
  choose CLeft hCLeftPos hBoundary using
    exists_norm_selectedHeight_boundary_sum_le
  refine Exists.intro CLeft (And.intro hCLeftPos ?_)
  intro N inst hN chi hchi hPrimitive x hx
    T C hC hT hTx exceptional data
  let A : Real :=
    (x : Real) / T * (Real.log ((N * x : Nat) : Real)) ^ 2
  have hExact :=
    hBoundary (N := N) (chi := chi) hchi hPrimitive
      (x := x) hx (T := T) (C := C) hT
      (exceptional := exceptional) data
  have hBottom :
      (1 / (2 * Real.pi)) *
          ((C * (zeroHeightLogScale N T) ^ 2) *
            (4 * (x : Real) / abs (-data.height)) *
              abs ((-(1 : Real) / 2) - optimizedPerronLine x)) <=
        (54 / Real.pi) * C * A := by
    simpa [A] using
      bottomHorizontalMajorant_le_sourceScale
        hC hN hx hT hTx data.height_lower
  have hLeft :
      (6 / Real.pi) *
          (abs (Real.log N) + CLeft * Real.log (data.height + 2)) *
            Real.log (data.height + 1) <=
        (6 / Real.pi) * (1 + CLeft) * A := by
    simpa [A] using
      leftBoundaryMajorant_le_sourceScale hCLeftPos.le
        hN hx hT hTx data.height_lower data.height_upper
  have hTop :
      (1 / (2 * Real.pi)) *
          ((C * (zeroHeightLogScale N T) ^ 2) *
            (4 * (x : Real) / abs data.height) *
              abs (optimizedPerronLine x - (-(1 : Real) / 2))) <=
        (54 / Real.pi) * C * A := by
    simpa [A] using
      topHorizontalMajorant_le_sourceScale
        hC hN hx hT hTx data.height_lower
  calc
    norm
        (centeredExplicitFormulaBottomBoundaryIntegral chi x
            ((1 : Real) / 2) (optimizedPerronLine x) data.height +
          centeredExplicitFormulaLeftBoundaryIntegral chi x
            ((1 : Real) / 2) data.height +
          centeredExplicitFormulaTopBoundaryIntegral chi x
            ((1 : Real) / 2) (optimizedPerronLine x) data.height) <=
      (1 / (2 * Real.pi)) *
          ((C * (zeroHeightLogScale N T) ^ 2) *
            (4 * (x : Real) / abs (-data.height)) *
              abs ((-(1 : Real) / 2) - optimizedPerronLine x)) +
        (6 / Real.pi) *
          (abs (Real.log N) + CLeft * Real.log (data.height + 2)) *
            Real.log (data.height + 1) +
        (1 / (2 * Real.pi)) *
          ((C * (zeroHeightLogScale N T) ^ 2) *
            (4 * (x : Real) / abs data.height) *
              abs (optimizedPerronLine x - (-(1 : Real) / 2))) :=
      hExact
    _ <= (54 / Real.pi) * C * A +
        (6 / Real.pi) * (1 + CLeft) * A +
        (54 / Real.pi) * C * A :=
      add_le_add (add_le_add hBottom hLeft) hTop
    _ = ((108 / Real.pi) * C +
          (6 / Real.pi) * (1 + CLeft)) * A := by
      ring
    _ = ((108 / Real.pi) * C +
          (6 / Real.pi) * (1 + CLeft)) *
        ((x : Real) / T *
          (Real.log ((N * x : Nat) : Real)) ^ 2) := by
      rfl
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def explicitFormulaContourLowerLeft (U T : Real) : Complex :=
  Complex.mk (-U) (-T)
def explicitFormulaContourUpperRight (c T : Real) : Complex :=
  Complex.mk c T
def explicitFormulaBrokenBoundaryIntegral (f : Complex -> Complex)
    (U c T : Real) : Complex :=
  HIntegral' f c (-U) (-T) +
    VIntegral' f (-U) (-T) T +
    HIntegral' f (-U) c T
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def centeredExplicitFormulaBrokenBoundaryIntegral
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (U c T : Real) : Complex :=
  explicitFormulaBrokenBoundaryIntegral (explicitFormulaIntegrand chi x) U c T -
    explicitFormulaBrokenBoundaryIntegral (explicitFormulaIntegrand chi 1) U c T
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def centeredRegularizedContourResidueSum
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (U c T : Real) : Complex :=
  sumResiduesIn (regularizedExplicitFormulaIntegrand chi x)
      (Set.inter
        (Complex.Rectangle (explicitFormulaContourLowerLeft U T)
          (explicitFormulaContourUpperRight c T))
        {rho | meromorphicOrderAt
          (regularizedExplicitFormulaIntegrand chi x) rho < 0}) -
    sumResiduesIn (regularizedExplicitFormulaIntegrand chi 1)
      (Set.inter
        (Complex.Rectangle (explicitFormulaContourLowerLeft U T)
          (explicitFormulaContourUpperRight c T))
        {rho | meromorphicOrderAt
          (regularizedExplicitFormulaIntegrand chi 1) rho < 0})
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem VIntegral'_eq_rectangle_add_brokenBoundary
    (f : Complex -> Complex) (U c T : Real) :
    VIntegral' f c (-T) T =
      RectangleIntegral' f (explicitFormulaContourLowerLeft U T)
          (explicitFormulaContourUpperRight c T) +
        explicitFormulaBrokenBoundaryIntegral f U c T := by
  simp only [explicitFormulaContourLowerLeft,
    explicitFormulaContourUpperRight,
    explicitFormulaBrokenBoundaryIntegral, RectangleIntegral',
    RectangleIntegral, HIntegral', VIntegral']
  have hsym : HIntegral f c (-U) (-T) =
      -HIntegral f (-U) c (-T) := HIntegral_symm
  rw [hsym]
  ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem rectangleBorderIntegrable_originDoublePoleCorrection
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (z w : Complex)
    (hzero : Not (Membership.mem (RectangleBorder z w) 0)) :
    RectangleBorderIntegrable (originDoublePoleCorrection chi) z w := by
  have hcont : ContinuousOn (originDoublePoleCorrection chi)
      (RectangleBorder z w) := by
    change ContinuousOn
      (fun s : Complex => (lFunctionOriginMultiplicity chi : Complex) / s ^ 2)
      (RectangleBorder z w)
    exact
      continuousOn_const.div (continuousOn_id.pow 2)
        (fun s hs => pow_ne_zero 2 (by
          intro hs0
          apply hzero
          simpa [hs0] using hs))
  exact hcont.rectangleBorder_integrable
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
open scoped Interval
namespace BombieriVinogradov.ComplexAnalysis
private lemma horizontalAntiderivative_hasDerivAt
    (c : Complex) (y t : Real)
    (hne : Ne ((t : Complex) + (y : Complex) * Complex.I) 0) :
    HasDerivAt
      (fun r : Real =>
        (-c) * Inv.inv ((r : Complex) + (y : Complex) * Complex.I))
      (c / ((t : Complex) + (y : Complex) * Complex.I) ^ 2) t := by
  have hpath : HasDerivAt
      (fun r : Real => (r : Complex) + (y : Complex) * Complex.I) 1 t := by
    simpa using
      (Complex.ofRealCLM.hasDerivAt (x := t)).add_const
        ((y : Complex) * Complex.I)
  simpa [div_eq_mul_inv] using
    HasDerivAt.const_mul (-c) (hpath.inv hne)
private lemma horizontalIntegral_div_sq
    (c : Complex) (a b y : Real)
    (hne : forall t, Set.uIcc a b t ->
      Ne ((t : Complex) + (y : Complex) * Complex.I) 0) :
    HIntegral (fun s : Complex => c / s ^ 2) a b y =
      -c / ((b : Complex) + (y : Complex) * Complex.I) -
        (-c / ((a : Complex) + (y : Complex) * Complex.I)) := by
  have hpath_cont : Continuous
      (fun t : Real => (t : Complex) + (y : Complex) * Complex.I) := by
    fun_prop
  have hint : IntervalIntegrable
      (fun t : Real => c / ((t : Complex) + (y : Complex) * Complex.I) ^ 2)
      MeasureTheory.volume a b :=
    (continuousOn_const.div (hpath_cont.continuousOn.pow 2)
      (fun t ht => pow_ne_zero 2 (hne t ht))).intervalIntegrable
  unfold HIntegral
  simpa [div_eq_mul_inv] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : Real =>
        (-c) * Inv.inv ((t : Complex) + (y : Complex) * Complex.I))
      (fun t ht => horizontalAntiderivative_hasDerivAt c y t (hne t ht)) hint
private lemma verticalAntiderivative_hasDerivAt
    (c : Complex) (x t : Real)
    (hne : Ne ((x : Complex) + (t : Complex) * Complex.I) 0) :
    HasDerivAt
      (fun r : Real =>
        (Complex.I * c) *
          Inv.inv ((x : Complex) + (r : Complex) * Complex.I))
      (c / ((x : Complex) + (t : Complex) * Complex.I) ^ 2) t := by
  have hpath : HasDerivAt
      (fun r : Real => (x : Complex) + (r : Complex) * Complex.I)
      Complex.I t := by
    simpa using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add
        (x : Complex)
  have hcoef :
      (Complex.I * c) *
          (-Complex.I / ((x : Complex) + (t : Complex) * Complex.I) ^ 2) =
        c / ((x : Complex) + (t : Complex) * Complex.I) ^ 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc
      Complex.I * c *
          (-Complex.I *
            Inv.inv (((x : Complex) + (t : Complex) * Complex.I) ^ 2)) =
        -(Complex.I * Complex.I) * c *
          Inv.inv (((x : Complex) + (t : Complex) * Complex.I) ^ 2) := by
            ring
      _ = c * Inv.inv (((x : Complex) + (t : Complex) * Complex.I) ^ 2) := by
        rw [Complex.I_mul_I]
        ring
  simpa using
    (HasDerivAt.const_mul (Complex.I * c) (hpath.inv hne)).congr_deriv hcoef
private lemma verticalIntegral_div_sq
    (c : Complex) (x a b : Real)
    (hne : forall t, Set.uIcc a b t ->
      Ne ((x : Complex) + (t : Complex) * Complex.I) 0) :
    VIntegral (fun s : Complex => c / s ^ 2) x a b =
      -c / ((x : Complex) + (b : Complex) * Complex.I) -
        (-c / ((x : Complex) + (a : Complex) * Complex.I)) := by
  have hpath_cont : Continuous
      (fun t : Real => (x : Complex) + (t : Complex) * Complex.I) := by
    fun_prop
  have hint : IntervalIntegrable
      (fun t : Real => c / ((x : Complex) + (t : Complex) * Complex.I) ^ 2)
      MeasureTheory.volume a b :=
    (continuousOn_const.div (hpath_cont.continuousOn.pow 2)
      (fun t ht => pow_ne_zero 2 (hne t ht))).intervalIntegrable
  have hftc :
      intervalIntegral (fun t : Real =>
        c / ((x : Complex) + (t : Complex) * Complex.I) ^ 2) a b
        MeasureTheory.volume =
        (Complex.I * c) *
            Inv.inv ((x : Complex) + (b : Complex) * Complex.I) -
          (Complex.I * c) *
            Inv.inv ((x : Complex) + (a : Complex) * Complex.I) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : Real =>
        (Complex.I * c) *
          Inv.inv ((x : Complex) + (t : Complex) * Complex.I))
      (fun t ht => verticalAntiderivative_hasDerivAt c x t (hne t ht)) hint
  unfold VIntegral
  rw [hftc]
  simp only [smul_eq_mul]
  have hI : forall u : Complex,
      Complex.I * (Complex.I * u) = -u := by
    intro u
    calc
      Complex.I * (Complex.I * u) =
          (Complex.I * Complex.I) * u :=
        (mul_assoc Complex.I Complex.I u).symm
      _ = -u := by
        rw [Complex.I_mul_I]
        ring
  have hII : forall u v : Complex,
      Complex.I * (Complex.I * u * v) = -(u * v) := by
    intro u v
    calc
      Complex.I * (Complex.I * u * v) =
          Complex.I * (Complex.I * (u * v)) := by
        ring
      _ = -(u * v) := hI (u * v)
  rw [mul_sub, hII, hII]
  simp [div_eq_mul_inv]
theorem rectangleIntegral'_div_sq_eq_zero
    (c z w : Complex)
    (hzero : Not (Membership.mem (RectangleBorder z w) 0)) :
    RectangleIntegral' (fun s : Complex => c / s ^ 2) z w = 0 := by
  have hbottom : forall t, Set.uIcc z.re w.re t ->
      Ne ((t : Complex) + (z.im : Complex) * Complex.I) 0 := by
    intro t ht heq
    apply hzero
    simpa [heq] using mapsTo_rectangleBorder_left_im z w ht
  have htop : forall t, Set.uIcc z.re w.re t ->
      Ne ((t : Complex) + (w.im : Complex) * Complex.I) 0 := by
    intro t ht heq
    apply hzero
    simpa [heq] using mapsTo_rectangleBorder_right_im z w ht
  have hright : forall t, Set.uIcc z.im w.im t ->
      Ne ((w.re : Complex) + (t : Complex) * Complex.I) 0 := by
    intro t ht heq
    apply hzero
    simpa [heq] using mapsTo_rectangleBorder_right_re z w ht
  have hleft : forall t, Set.uIcc z.im w.im t ->
      Ne ((z.re : Complex) + (t : Complex) * Complex.I) 0 := by
    intro t ht heq
    apply hzero
    simpa [heq] using mapsTo_rectangleBorder_left_re z w ht
  rw [RectangleIntegral', RectangleIntegral,
    horizontalIntegral_div_sq c z.re w.re z.im hbottom,
    horizontalIntegral_div_sq c z.re w.re w.im htop,
    verticalIntegral_div_sq c w.re z.im w.im hright,
    verticalIntegral_div_sq c z.re z.im w.im hleft]
  simp only [smul_eq_mul]
  ring
end BombieriVinogradov.ComplexAnalysis
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem rectangleIntegral'_originDoublePoleCorrection_eq_zero
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (z w : Complex)
    (hzero : Not (Membership.mem (RectangleBorder z w) 0)) :
    RectangleIntegral' (originDoublePoleCorrection chi) z w = 0 := by
  change RectangleIntegral'
    (fun s : Complex => (lFunctionOriginMultiplicity chi : Complex) / s ^ 2)
    z w = 0
  exact
    BombieriVinogradov.ComplexAnalysis.rectangleIntegral'_div_sq_eq_zero
      (lFunctionOriginMultiplicity chi : Complex) z w hzero
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem rectangleIntegral'_regularizedExplicitFormulaIntegrand_eq
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (z w : Complex)
    (horiginal :
      RectangleBorderIntegrable (explicitFormulaIntegrand chi x) z w)
    (hzero : Not (Membership.mem (RectangleBorder z w) 0)) :
    RectangleIntegral' (regularizedExplicitFormulaIntegrand chi x) z w =
      RectangleIntegral' (explicitFormulaIntegrand chi x) z w := by
  have hcorrectionBorder :=
    rectangleBorderIntegrable_originDoublePoleCorrection chi z w hzero
  have hcorrectionIntegral :=
    rectangleIntegral'_originDoublePoleCorrection_eq_zero chi z w hzero
  have hadd :
      RectangleIntegral'
          ((explicitFormulaIntegrand chi x) + originDoublePoleCorrection chi)
          z w =
        RectangleIntegral' (explicitFormulaIntegrand chi x) z w +
          RectangleIntegral' (originDoublePoleCorrection chi) z w := by
    unfold RectangleIntegral'
    rw [horiginal.add hcorrectionBorder, smul_add]
  change RectangleIntegral'
      ((explicitFormulaIntegrand chi x) + originDoublePoleCorrection chi)
      z w = RectangleIntegral' (explicitFormulaIntegrand chi x) z w
  rw [hadd, hcorrectionIntegral, add_zero]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem meromorphic_originDoublePoleCorrection
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N) :
    Meromorphic (originDoublePoleCorrection chi) := by
  intro s
  unfold originDoublePoleCorrection
  exact (MeromorphicAt.const
    (lFunctionOriginMultiplicity chi : Complex) s).div (by fun_prop)
theorem meromorphic_regularizedExplicitFormulaIntegrand
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 0 < x) :
    Meromorphic (regularizedExplicitFormulaIntegrand chi x) := by
  exact (meromorphic_explicitFormulaIntegrand hchi x hx).add
    (meromorphic_originDoublePoleCorrection chi)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem disjoint_regularizedExplicitFormulaIntegrand_poles_boundary
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 0 < x) (z w : Complex)
    (horiginal : Disjoint (RectangleBorder z w)
      {p | meromorphicOrderAt (explicitFormulaIntegrand chi x) p < 0})
    (hzero : Not (Membership.mem (RectangleBorder z w) 0)) :
    Disjoint (RectangleBorder z w)
      {p | meromorphicOrderAt
        (regularizedExplicitFormulaIntegrand chi x) p < 0} := by
  rw [Set.disjoint_left]
  intro p hpBorder hpRegularizedPole
  have hpNe : Ne p 0 := by
    intro hpZero
    apply hzero
    simpa [hpZero] using hpBorder
  have hOriginalNonneg :
      0 <= meromorphicOrderAt (explicitFormulaIntegrand chi x) p := by
    apply le_of_not_gt
    intro hpOriginalPole
    exact Set.disjoint_left.mp horiginal hpBorder hpOriginalPole
  have hCorrectionAnalytic :
      AnalyticAt Complex (originDoublePoleCorrection chi) p := by
    unfold originDoublePoleCorrection
    exact (analyticAt_const
      (v := (lFunctionOriginMultiplicity chi : Complex)) (x := p)).div
        (by fun_prop) (pow_ne_zero 2 hpNe)
  have hCorrectionNonneg :
      0 <= meromorphicOrderAt (originDoublePoleCorrection chi) p :=
    hCorrectionAnalytic.meromorphicOrderAt_nonneg
  have hSumNonneg :
      0 <= meromorphicOrderAt
        (explicitFormulaIntegrand chi x + originDoublePoleCorrection chi) p :=
    (le_min hOriginalNonneg hCorrectionNonneg).trans
      (meromorphicOrderAt_add
        (meromorphic_explicitFormulaIntegrand hchi x hx p)
        hCorrectionAnalytic.meromorphicAt)
  apply (not_lt_of_ge hSumNonneg)
  exact hpRegularizedPole
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.ComplexAnalysis
theorem finite_polesIn_rectangle (f : Complex -> Complex) (z w : Complex)
    (hMero : MeromorphicOn f (Complex.Rectangle z w)) :
    (Set.inter (Complex.Rectangle z w)
      {p | meromorphicOrderAt f p < 0}).Finite := by
  have hSupport :
      (MeromorphicOn.divisor f (Complex.Rectangle z w)).support.Finite :=
    divisor_support_rectangle_finite f z w
  refine hSupport.subset ?_
  intro p hp
  have hpRect := hp.1
  have hpPole : meromorphicOrderAt f p < 0 := by exact hp.2
  simp only [Function.mem_support, ne_eq]
  rw [MeromorphicOn.divisor_apply hMero hpRect]
  change Ne (WithTop.untopD 0 (meromorphicOrderAt f p)) 0
  intro hzero
  rcases WithTop.untopD_eq_self_iff.mp hzero with hOrder | hTop
  case inl => exact (ne_of_lt hpPole) hOrder
  case inr =>
    rw [hTop] at hpPole
    exact (not_lt_of_ge le_top) hpPole
end BombieriVinogradov.ComplexAnalysis
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem finite_regularizedExplicitFormulaIntegrand_polesInRectangle
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 0 < x) (z w : Complex) :
    (Set.inter (Complex.Rectangle z w)
      {p | meromorphicOrderAt
        (regularizedExplicitFormulaIntegrand chi x) p < 0}).Finite :=
  BombieriVinogradov.ComplexAnalysis.finite_polesIn_rectangle
    (regularizedExplicitFormulaIntegrand chi x) z w
    (meromorphic_regularizedExplicitFormulaIntegrand hchi x hx).meromorphicOn
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def originCpowDifferenceQuotient (x : Nat) (s : Complex) : Complex :=
  ((x : Complex) ^ s - 1) / s
theorem meromorphic_originCpowDifferenceQuotient
    (x : Nat) (hx : 0 < x) :
    Meromorphic (originCpowDifferenceQuotient x) := by
  have hxC : Ne (x : Complex) 0 := by
    exact_mod_cast hx.ne'
  intro s
  have hPow :
      AnalyticAt Complex (fun z : Complex => (x : Complex) ^ z) s := by
    simp_rw [Complex.cpow_def_of_ne_zero hxC]
    fun_prop
  have hNum :
      MeromorphicAt (fun z : Complex => (x : Complex) ^ z - 1) s :=
    (hPow.sub (by fun_prop)).meromorphicAt
  have hDen : MeromorphicAt (fun z : Complex => z) s := by
    fun_prop
  exact hNum.div hDen
theorem tendsto_originCpowDifferenceQuotient_zero
    (x : Nat) (hx : 0 < x) :
    Filter.Tendsto (originCpowDifferenceQuotient x)
      (nhdsWithin 0 (Set.compl ({0} : Set Complex)))
      (nhds (Complex.log (x : Complex))) := by
  have hxC : Ne (x : Complex) 0 := by
    exact_mod_cast hx.ne'
  have hDeriv :
      HasDerivAt (fun z : Complex => (x : Complex) ^ z)
        (Complex.log (x : Complex)) 0 := by
    simpa using
      (Complex.hasStrictDerivAt_const_cpow
        (x := (x : Complex)) (y := (0 : Complex)) (Or.inl hxC)).hasDerivAt
  have hFunction :
      originCpowDifferenceQuotient x =
        slope (fun z : Complex => (x : Complex) ^ z) 0 := by
    funext z
    simp [originCpowDifferenceQuotient, slope, smul_eq_mul, div_eq_mul_inv,
      mul_comm]
  rw [hFunction]
  exact hDeriv.tendsto_slope
theorem meromorphicOrderAt_originCpowDifferenceQuotient_zero_nonneg
    (x : Nat) (hx : 0 < x) :
    0 <= meromorphicOrderAt (originCpowDifferenceQuotient x) 0 := by
  apply (tendsto_nhds_iff_meromorphicOrderAt_nonneg
    (meromorphic_originCpowDifferenceQuotient x hx 0)).mp
  exact Exists.intro (Complex.log (x : Complex))
    (tendsto_originCpowDifferenceQuotient_zero x hx)
end BombieriVinogradov.SiegelWalfisz
end
end
section
namespace BombieriVinogradov.ComplexAnalysis
theorem meromorphicOrderAt_nonneg_of_isBigO_one
    {f : Complex -> Complex} {p : Complex}
    (_hf : MeromorphicAt f p)
    (hO : f =O[nhdsWithin p (Compl.compl ({p} : Set Complex))]
      (1 : Complex -> Complex)) :
    0 <= meromorphicOrderAt f p := by
  let _ : Filter.NeBot
      (nhdsWithin p (Compl.compl ({p} : Set Complex))) :=
    NormedField.nhdsNE_neBot p
  by_contra hnonneg
  have hneg : meromorphicOrderAt f p < 0 := lt_of_not_ge hnonneg
  have hnorm :
      Filter.Tendsto (fun z : Complex => norm (f z))
        (nhdsWithin p (Compl.compl ({p} : Set Complex))) Filter.atTop := by
    rw [tendsto_norm_atTop_iff_cobounded]
    exact tendsto_cobounded_of_meromorphicOrderAt_neg hneg
  exact (Filter.not_isBoundedUnder_of_tendsto_atTop hnorm)
    hO.isBoundedUnder_le
end BombieriVinogradov.ComplexAnalysis
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem meromorphicAt_lFunctionOriginLogDerivativeRemainder
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) :
    MeromorphicAt (lFunctionOriginLogDerivativeRemainder chi) 0 := by
  unfold lFunctionOriginLogDerivativeRemainder
  apply (meromorphic_logDeriv_LFunction hchi 0).sub
  exact (MeromorphicAt.const
    (lFunctionOriginMultiplicity chi : Complex) 0).div (by fun_prop)
theorem meromorphicOrderAt_lFunctionOriginLogDerivativeRemainder_nonneg
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) :
    0 <= meromorphicOrderAt
      (lFunctionOriginLogDerivativeRemainder chi) 0 := by
  have hAnalytic : AnalyticAt Complex chi.LFunction 0 :=
    (DirichletCharacter.differentiable_LFunction hchi).analyticAt 0
  have hOrderFinite :
      Ne (analyticOrderAt chi.LFunction 0) (Top.top : ENat) := by
    intro hTop
    have hMerOrderTop :
        meromorphicOrderAt chi.LFunction 0 = (Top.top : WithTop Int) := by
      simpa [hTop] using hAnalytic.meromorphicOrderAt_eq
    exact meromorphicOrderAt_LFunction_ne_top hchi 0 hMerOrderTop
  let n : Int := lFunctionOriginMultiplicity chi
  have hOrder :
      meromorphicOrderAt chi.LFunction 0 = (n : WithTop Int) := by
    rw [hAnalytic.meromorphicOrderAt_eq]
    rw [Eq.symm (Nat.cast_analyticOrderNatAt hOrderFinite)]
    simp [n, lFunctionOriginMultiplicity]
  have hBigO :=
    logDeriv_sub_principal_isBigO_one_of_meromorphicOrderAt
      hAnalytic.meromorphicAt hOrder
  apply BombieriVinogradov.ComplexAnalysis.meromorphicOrderAt_nonneg_of_isBigO_one
      (meromorphicAt_lFunctionOriginLogDerivativeRemainder hchi)
  change
    (logDeriv chi.LFunction - fun s : Complex =>
      (lFunctionOriginMultiplicity chi : Complex) / s) =O[
        nhdsWithin 0 (Compl.compl ({0} : Set Complex))]
      (1 : Complex -> Complex)
  simpa [lFunctionOriginLogDerivativeRemainder, n] using hBigO
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem neg_one_le_meromorphicOrderAt_regularizedExplicitFormulaIntegrand_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 0 < x) :
    ((-1 : Int) : WithTop Int) <=
      meromorphicOrderAt (regularizedExplicitFormulaIntegrand chi x) 0 := by
  let g : Complex -> Complex := fun s => (x : Complex) ^ s
  let r : Complex -> Complex := lFunctionOriginLogDerivativeRemainder chi
  let q : Complex -> Complex := originCpowDifferenceQuotient x
  let n : Complex := (lFunctionOriginMultiplicity chi : Complex)
  let first : Complex -> Complex := fun s => -(g s * r s)
  let second : Complex -> Complex := fun s => -(n * q s)
  let model : Complex -> Complex := first + second
  let scaled : Complex -> Complex := fun s =>
    s * regularizedExplicitFormulaIntegrand chi x s
  have hxC : Ne (x : Complex) 0 := by
    exact_mod_cast hx.ne'
  have hGAnalytic : AnalyticAt Complex g 0 := by
    dsimp [g]
    simp_rw [Complex.cpow_def_of_ne_zero hxC]
    fun_prop
  have hGNe : Ne (g 0) 0 := by
    simp [g]
  have hRemainderMero : MeromorphicAt r 0 := by
    exact meromorphicAt_lFunctionOriginLogDerivativeRemainder hchi
  have hRemainderOrder : 0 <= meromorphicOrderAt r 0 := by
    exact meromorphicOrderAt_lFunctionOriginLogDerivativeRemainder_nonneg hchi
  have hQMero : MeromorphicAt q 0 := by
    exact meromorphic_originCpowDifferenceQuotient x hx 0
  have hQOrder : 0 <= meromorphicOrderAt q 0 := by
    exact meromorphicOrderAt_originCpowDifferenceQuotient_zero_nonneg x hx
  have hFirstMero : MeromorphicAt first 0 := by
    exact (hGAnalytic.meromorphicAt.mul hRemainderMero).neg
  have hFirstOrder : 0 <= meromorphicOrderAt first 0 := by
    rw [show first = -(g * r) by rfl,
      Eq.symm (meromorphicOrderAt_neg (x := 0) (f := g * r)),
      meromorphicOrderAt_mul_of_ne_zero hGAnalytic hGNe]
    exact hRemainderOrder
  have hSecondMero : MeromorphicAt second 0 := by
    exact ((MeromorphicAt.const n 0).mul hQMero).neg
  have hSecondOrder : 0 <= meromorphicOrderAt second 0 := by
    have hConstOrder :
        0 <= meromorphicOrderAt (fun _ : Complex => n) 0 :=
      (analyticAt_const (v := n) (x := 0)).meromorphicOrderAt_nonneg
    rw [show second = -((fun _ : Complex => n) * q) by rfl,
      Eq.symm (meromorphicOrderAt_neg
        (x := 0) (f := (fun _ : Complex => n) * q)),
      meromorphicOrderAt_mul (MeromorphicAt.const n 0) hQMero]
    exact add_nonneg hConstOrder hQOrder
  have hModelOrder : 0 <= meromorphicOrderAt model 0 := by
    exact (le_min hFirstOrder hSecondOrder).trans
      (meromorphicOrderAt_add hFirstMero hSecondMero)
  have hEq : Filter.EventuallyEq
      (nhdsWithin 0 (Compl.compl ({0} : Set Complex))) scaled model := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : Ne s 0 := by
      intro hsEq
      apply hs
      simp [hsEq]
    dsimp [scaled, model, first, second, g, r, q, n,
      regularizedExplicitFormulaIntegrand, originDoublePoleCorrection,
      lFunctionOriginLogDerivativeRemainder,
      originCpowDifferenceQuotient, explicitFormulaIntegrand]
    field_simp
    ring
  have hScaledOrder : 0 <= meromorphicOrderAt scaled 0 := by
    rw [meromorphicOrderAt_congr hEq]
    exact hModelOrder
  have hRegMero :
      MeromorphicAt (regularizedExplicitFormulaIntegrand chi x) 0 :=
    meromorphic_regularizedExplicitFormulaIntegrand hchi x hx 0
  have hIdOrder :
      meromorphicOrderAt (fun s : Complex => s) 0 = 1 := by
    change meromorphicOrderAt (id : Complex -> Complex) 0 = 1
    exact meromorphicOrderAt_id
  have hOrderEq :
      meromorphicOrderAt scaled 0 =
        1 + meromorphicOrderAt
          (regularizedExplicitFormulaIntegrand chi x) 0 := by
    rw [show scaled = (fun s : Complex => s) *
      regularizedExplicitFormulaIntegrand chi x by rfl,
      meromorphicOrderAt_mul (by fun_prop) hRegMero,
      hIdOrder]
  rw [hOrderEq] at hScaledOrder
  by_cases hTop :
      meromorphicOrderAt (regularizedExplicitFormulaIntegrand chi x) 0 =
        (Top.top : WithTop Int)
  case pos =>
    rw [hTop]
    exact le_top
  case neg =>
    lift meromorphicOrderAt
      (regularizedExplicitFormulaIntegrand chi x) 0 to Int using hTop
        with orderValue hOrderValue
    have hIntScaled : (0 : Int) <= 1 + orderValue := by
      exact_mod_cast hScaledOrder
    have hIntGoal : (-1 : Int) <= orderValue := by
      omega
    exact_mod_cast hIntGoal
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem neg_one_le_meromorphicOrderAt_regularizedExplicitFormulaIntegrand_of_ne_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 0 < x)
    {z : Complex} (hz : Ne z 0) :
    ((-1 : Int) : WithTop Int) <=
      meromorphicOrderAt (regularizedExplicitFormulaIntegrand chi x) z := by
  have hZeroNotMem :
      Not (Membership.mem ({z} : Set Complex) 0) := by
    simp [Ne.symm hz]
  have hOriginal :
      ((-1 : Int) : WithTop Int) <=
        meromorphicOrderAt (explicitFormulaIntegrand chi x) z :=
    hasSimplePolesOn_explicitFormulaIntegrand_away_zero
      hchi x hx ({z} : Set Complex) hZeroNotMem z (by simp)
  have hCorrectionAnalytic :
      AnalyticAt Complex (originDoublePoleCorrection chi) z := by
    unfold originDoublePoleCorrection
    exact (analyticAt_const
      (v := (lFunctionOriginMultiplicity chi : Complex)) (x := z)).div
        (by fun_prop) (pow_ne_zero 2 hz)
  have hCorrectionSimple :
      ((-1 : Int) : WithTop Int) <=
        meromorphicOrderAt (originDoublePoleCorrection chi) z := by
    have hNegOneLeZero :
        ((-1 : Int) : WithTop Int) <= ((0 : Int) : WithTop Int) :=
      WithTop.coe_le_coe.mpr (by omega)
    exact hNegOneLeZero.trans
      hCorrectionAnalytic.meromorphicOrderAt_nonneg
  change ((-1 : Int) : WithTop Int) <=
    meromorphicOrderAt
      (explicitFormulaIntegrand chi x + originDoublePoleCorrection chi) z
  exact (le_min hOriginal hCorrectionSimple).trans
    (meromorphicOrderAt_add
      (meromorphic_explicitFormulaIntegrand hchi x hx z)
      hCorrectionAnalytic.meromorphicAt)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem hasSimplePolesOn_regularizedExplicitFormulaIntegrand
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 0 < x) (U : Set Complex) :
    HasSimplePolesOn (regularizedExplicitFormulaIntegrand chi x) U := by
  intro z _hz
  by_cases hz : z = 0
  case pos =>
    subst z
    exact neg_one_le_meromorphicOrderAt_regularizedExplicitFormulaIntegrand_zero
      hchi x hx
  case neg =>
    exact neg_one_le_meromorphicOrderAt_regularizedExplicitFormulaIntegrand_of_ne_zero
      hchi x hx hz
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem rectangleIntegral'_regularizedExplicitFormulaIntegrand_eq_sumResiduesIn
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 0 < x) (z w : Complex)
    (hre : z.re <= w.re) (him : z.im <= w.im)
    (horiginal : Disjoint (RectangleBorder z w)
      {p | meromorphicOrderAt (explicitFormulaIntegrand chi x) p < 0})
    (hzero : Not (Membership.mem (RectangleBorder z w) 0)) :
    RectangleIntegral' (regularizedExplicitFormulaIntegrand chi x) z w =
      sumResiduesIn (regularizedExplicitFormulaIntegrand chi x)
        (Set.inter (Complex.Rectangle z w)
          {p | meromorphicOrderAt
            (regularizedExplicitFormulaIntegrand chi x) p < 0}) :=
  RectangleIntegral'_eq_sumResiduesIn hre him
    (meromorphic_regularizedExplicitFormulaIntegrand hchi x hx).meromorphicOn
    (disjoint_regularizedExplicitFormulaIntegrand_poles_boundary
      hchi x hx z w horiginal hzero)
    (finite_regularizedExplicitFormulaIntegrand_polesInRectangle
      hchi x hx z w)
    (hasSimplePolesOn_regularizedExplicitFormulaIntegrand
      hchi x hx (Complex.Rectangle z w))
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
private theorem horizontalPath_not_eventuallyConst_m2
    (h x : Real) :
    Not (Filter.EventuallyConst
      (fun r : Real => (r : Complex) + (h : Complex) * Complex.I) (nhds x)) := by
  intro hc
  have hex := Filter.eventuallyConst_iff_exists_eventuallyEq.mp hc
  choose c hc using hex
  have hpath :
      HasDerivAt (fun r : Real => (r : Complex) + (h : Complex) * Complex.I) 1 x := by
    simpa using
      (Complex.ofRealCLM.hasDerivAt (x := x)).add_const
        ((h : Complex) * Complex.I)
  have hconst :
      HasDerivAt (fun r : Real => (r : Complex) + (h : Complex) * Complex.I) 0 x :=
    (hasDerivAt_const x c).congr_of_eventuallyEq hc
  exact one_ne_zero (hpath.unique hconst)
private theorem intervalIntegrable_of_codiscreteWithin_along_path
    {f g : Complex -> Complex} {R : Set Complex}
    (heq : Membership.mem (Filter.codiscreteWithin R)
      {s : Complex | f s = g s})
    {a b : Real} {p : Real -> Complex}
    (hpAnalytic : AnalyticOnNhd Real p (Set.uIcc a b))
    (hpNonconst :
      forall x, Membership.mem (Set.uIcc a b) x ->
        Not (Filter.EventuallyConst p (nhds x)))
    (hpMaps : Set.MapsTo p (Set.uIcc a b) R)
    (hg : IntervalIntegrable (fun x => g (p x)) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => f (p x)) MeasureTheory.volume a b := by
  apply hg.congr_ae
  apply ae_restrict_le_codiscreteWithin measurableSet_uIoc
  change Membership.mem (Filter.codiscreteWithin (Set.uIoc a b))
    {x : Real | g (p x) = f (p x)}
  have hpull : Membership.mem (Filter.codiscreteWithin (Set.uIoc a b))
      {x : Real | f (p x) = g (p x)} := by
    change Membership.mem (Filter.codiscreteWithin (Set.uIoc a b))
      (Set.preimage p {s : Complex | f s = g s})
    exact Filter.codiscreteWithin_mono Set.uIoc_subset_uIcc
      (hpAnalytic.preimage_mem_codiscreteWithin hpNonconst
        (Filter.codiscreteWithin_mono
          (by
            intro s hs
            choose t ht hts using hs
            subst s
            exact hpMaps ht)
          heq))
  filter_upwards [hpull] with t ht
  exact ht.symm
theorem rectangleBorderIntegrable_explicitFormulaIntegrand
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 0 < x) (z w : Complex)
    (hpoles : Disjoint (RectangleBorder z w)
      {p | meromorphicOrderAt (explicitFormulaIntegrand chi x) p < 0}) :
    RectangleBorderIntegrable (explicitFormulaIntegrand chi x) z w := by
  let R : Set Complex := Complex.Rectangle z w
  let f : Complex -> Complex := explicitFormulaIntegrand chi x
  let fNF : Complex -> Complex := toMeromorphicNFOn f R
  have hfMeromorphic : MeromorphicOn f R := by
    simpa [f, R] using meromorphicOn_explicitFormulaIntegrand hchi x hx R
  have hfNF : MeromorphicNFOn fNF R := by
    simpa [fNF] using meromorphicNFOn_toMeromorphicNFOn f R
  have hfNFAnalytic : AnalyticOnNhd Complex fNF (RectangleBorder z w) := by
    intro p hpBorder
    have hpR : Membership.mem R p := by
      exact rectangleBorder_subset_rectangle z w hpBorder
    apply (hfNF hpR).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [show meromorphicOrderAt fNF p = meromorphicOrderAt f p by
      simpa [fNF] using meromorphicOrderAt_toMeromorphicNFOn hfMeromorphic hpR]
    apply le_of_not_gt
    intro hpPole
    exact Set.disjoint_left.mp hpoles hpBorder (by simpa [f] using hpPole)
  have hfNFIntegrable : RectangleBorderIntegrable fNF z w :=
    hfNFAnalytic.continuousOn.rectangleBorder_integrable
  have heq : Membership.mem (Filter.codiscreteWithin R)
      {s : Complex | f s = fNF s} := by
    simpa [Filter.EventuallyEq, Filter.Eventually, fNF] using
      (toMeromorphicNFOn_eqOn_codiscrete (f := f) (U := R) hfMeromorphic)
  have hBottom : IntervalIntegrable
      (fun t : Real => f ((t : Complex) + (z.im : Complex) * Complex.I))
      MeasureTheory.volume z.re w.re :=
    intervalIntegrable_of_codiscreteWithin_along_path heq
      (by
        intro t _
        exact (Complex.ofRealCLM.analyticAt t).add analyticAt_const)
      (fun t _ => horizontalPath_not_eventuallyConst_m2 z.im t)
      (by simpa [R] using mapsTo_rectangle_left_im z w)
      hfNFIntegrable.1
  have hTop : IntervalIntegrable
      (fun t : Real => f ((t : Complex) + (w.im : Complex) * Complex.I))
      MeasureTheory.volume z.re w.re :=
    intervalIntegrable_of_codiscreteWithin_along_path heq
      (by
        intro t _
        exact (Complex.ofRealCLM.analyticAt t).add analyticAt_const)
      (fun t _ => horizontalPath_not_eventuallyConst_m2 w.im t)
      (by simpa [R] using mapsTo_rectangle_right_im z w)
      hfNFIntegrable.2.1
  have hRight : IntervalIntegrable
      (fun t : Real => f ((w.re : Complex) + (t : Complex) * Complex.I))
      MeasureTheory.volume z.im w.im :=
    intervalIntegrable_of_codiscreteWithin_along_path heq
      (by
        intro t _
        exact analyticAt_const.add
          ((Complex.ofRealCLM.analyticAt t).mul analyticAt_const))
      (fun t _ => verticalPath_not_eventuallyConst w.re t)
      (by simpa [R] using mapsTo_rectangle_right_re z w)
      hfNFIntegrable.2.2.1
  have hLeft : IntervalIntegrable
      (fun t : Real => f ((z.re : Complex) + (t : Complex) * Complex.I))
      MeasureTheory.volume z.im w.im :=
    intervalIntegrable_of_codiscreteWithin_along_path heq
      (by
        intro t _
        exact analyticAt_const.add
          ((Complex.ofRealCLM.analyticAt t).mul analyticAt_const))
      (fun t _ => verticalPath_not_eventuallyConst z.re t)
      (by simpa [R] using mapsTo_rectangle_left_re z w)
      hfNFIntegrable.2.2.2
  exact And.intro hBottom (And.intro hTop (And.intro hRight hLeft))
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem rectangleIntegral'_explicitFormulaIntegrand_eq_sumResiduesIn_regularized
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 0 < x) (z w : Complex)
    (hre : z.re <= w.re) (him : z.im <= w.im)
    (hpoles : Disjoint (RectangleBorder z w)
      {p | meromorphicOrderAt (explicitFormulaIntegrand chi x) p < 0})
    (hzero : Not (Membership.mem (RectangleBorder z w) 0)) :
    RectangleIntegral' (explicitFormulaIntegrand chi x) z w =
      sumResiduesIn (regularizedExplicitFormulaIntegrand chi x)
        (Set.inter (Complex.Rectangle z w)
          {p | meromorphicOrderAt
            (regularizedExplicitFormulaIntegrand chi x) p < 0}) := by
  have hBorder :
      RectangleBorderIntegrable (explicitFormulaIntegrand chi x) z w :=
    rectangleBorderIntegrable_explicitFormulaIntegrand
      hchi x hx z w hpoles
  calc
    RectangleIntegral' (explicitFormulaIntegrand chi x) z w =
        RectangleIntegral' (regularizedExplicitFormulaIntegrand chi x) z w :=
      (rectangleIntegral'_regularizedExplicitFormulaIntegrand_eq
        chi x z w hBorder hzero).symm
    _ = sumResiduesIn (regularizedExplicitFormulaIntegrand chi x)
        (Set.inter (Complex.Rectangle z w)
          {p | meromorphicOrderAt
            (regularizedExplicitFormulaIntegrand chi x) p < 0}) :=
      rectangleIntegral'_regularizedExplicitFormulaIntegrand_eq_sumResiduesIn
        hchi x hx z w hre him hpoles hzero
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem centeredExplicitFormulaVerticalIntegral_eq_residue_add_boundary
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 0 < x) (U c T : Real)
    (hre : (explicitFormulaContourLowerLeft U T).re <=
      (explicitFormulaContourUpperRight c T).re)
    (him : (explicitFormulaContourLowerLeft U T).im <=
      (explicitFormulaContourUpperRight c T).im)
    (hpolesX : Disjoint
      (RectangleBorder (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T))
      {rho | meromorphicOrderAt (explicitFormulaIntegrand chi x) rho < 0})
    (hpolesOne : Disjoint
      (RectangleBorder (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T))
      {rho | meromorphicOrderAt (explicitFormulaIntegrand chi 1) rho < 0})
    (hzero : Not ((RectangleBorder (explicitFormulaContourLowerLeft U T)
      (explicitFormulaContourUpperRight c T)) 0)) :
    centeredExplicitFormulaVerticalIntegral chi x c T =
      centeredRegularizedContourResidueSum chi x U c T +
        centeredExplicitFormulaBrokenBoundaryIntegral chi x U c T := by
  unfold centeredExplicitFormulaVerticalIntegral
  unfold explicitFormulaVerticalIntegral
  rw [VIntegral'_eq_rectangle_add_brokenBoundary
    (explicitFormulaIntegrand chi x) U c T]
  rw [VIntegral'_eq_rectangle_add_brokenBoundary
    (explicitFormulaIntegrand chi 1) U c T]
  rw [rectangleIntegral'_explicitFormulaIntegrand_eq_sumResiduesIn_regularized
    hchi x hx (explicitFormulaContourLowerLeft U T)
    (explicitFormulaContourUpperRight c T) hre him hpolesX hzero]
  rw [rectangleIntegral'_explicitFormulaIntegrand_eq_sumResiduesIn_regularized
    hchi 1 (by norm_num) (explicitFormulaContourLowerLeft U T)
    (explicitFormulaContourUpperRight c T) hre him hpolesOne hzero]
  unfold centeredRegularizedContourResidueSum
  unfold centeredExplicitFormulaBrokenBoundaryIntegral
  ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem LFunction_ne_zero_on_optimizedExplicitFormulaContourBorder
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {x : Nat} (hx : 2 < x) {T : Real}
    (hTop : forall {s : Complex},
      s.im = T -> -(1 : Real) / 2 <= s.re -> s.re <= 2 ->
        Ne (chi.LFunction s) 0)
    (hBottom : forall {s : Complex},
      s.im = -T -> -(1 : Real) / 2 <= s.re -> s.re <= 2 ->
        Ne (chi.LFunction s) 0)
    (p : Complex)
    (hp : (RectangleBorder
      (explicitFormulaContourLowerLeft ((1 : Real) / 2) T)
      (explicitFormulaContourUpperRight (optimizedPerronLine x) T)) p) :
    Ne (chi.LFunction p) 0 := by
  have hLineLower :
      -((1 : Real) / 2) <= optimizedPerronLine x := by
    linarith [optimizedPerronLine_gt_one hx]
  have hLineUpper : optimizedPerronLine x <= 2 :=
    optimizedPerronLine_le_two hx
  simp only [RectangleBorder, explicitFormulaContourLowerLeft,
    explicitFormulaContourUpperRight] at hp
  exact Or.elim hp
    (fun hThree => Or.elim hThree
      (fun hTwo => Or.elim hTwo
        (fun hBottomCase => by
          have hReMem := hBottomCase.1
          rw [Set.mem_preimage, Set.uIcc_of_le hLineLower] at hReMem
          have hImMem := hBottomCase.2
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hImMem
          have hIm : p.im = -T := by
            exact hImMem
          exact hBottom hIm (by simpa only [neg_div] using hReMem.1)
            (hReMem.2.trans hLineUpper))
        (fun hLeftCase => by
          have hReMem := hLeftCase.1
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hReMem
          have hRe : p.re = -(1 : Real) / 2 := by
            simpa only [neg_div] using hReMem
          exact
            LFunction_ne_zero_of_re_eq_neg_one_half
              hchi hPrimitive hRe))
      (fun hTopCase => by
        have hReMem := hTopCase.1
        rw [Set.mem_preimage, Set.uIcc_of_le hLineLower] at hReMem
        have hImMem := hTopCase.2
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hImMem
        have hIm : p.im = T := by
          exact hImMem
        exact hTop hIm (by simpa only [neg_div] using hReMem.1)
          (hReMem.2.trans hLineUpper)))
    (fun hRightCase => by
      have hReMem := hRightCase.1
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hReMem
      have hRe : p.re = optimizedPerronLine x := by
        exact hReMem
      exact
        chi.LFunction_ne_zero_of_one_le_re (Or.inl hchi)
          (by
            rw [hRe]
            exact (optimizedPerronLine_gt_one hx).le))
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem zero_not_mem_optimizedExplicitFormulaContourBorder
    {x : Nat} (hx : 2 < x) {T : Real} (hT : 0 < T) :
    Not ((RectangleBorder
      (explicitFormulaContourLowerLeft ((1 : Real) / 2) T)
      (explicitFormulaContourUpperRight (optimizedPerronLine x) T)) 0) := by
  have hDisjoint : Disjoint
      (RectangleBorder
        (explicitFormulaContourLowerLeft ((1 : Real) / 2) T)
        (explicitFormulaContourUpperRight (optimizedPerronLine x) T))
      {0} := by
    apply rectangleBorder_disjoint_singleton
    dsimp [explicitFormulaContourLowerLeft,
      explicitFormulaContourUpperRight]
    exact And.intro (by norm_num)
      (And.intro
        (ne_of_lt (zero_lt_one.trans (optimizedPerronLine_gt_one hx)))
        (And.intro
          (Ne.symm (neg_ne_zero.mpr (ne_of_gt hT)))
          (ne_of_lt hT)))
  intro hBorder
  exact Set.disjoint_left.mp hDisjoint hBorder rfl
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem LFunction_eq_zero_of_explicitFormulaIntegrand_pole
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 0 < x)
    {rho : Complex} (hrho : Ne rho 0)
    (hpole : meromorphicOrderAt
      (explicitFormulaIntegrand chi x) rho < 0) :
    chi.LFunction rho = 0 := by
  by_contra hLNe
  have hLAnalytic : AnalyticAt Complex chi.LFunction rho :=
    (DirichletCharacter.differentiable_LFunction hchi).analyticAt rho
  have hLogAnalytic : AnalyticAt Complex (logDeriv chi.LFunction) rho := by
    unfold logDeriv
    exact hLAnalytic.deriv.div hLAnalytic hLNe
  have hxC : Ne (x : Complex) 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hx)
  have hPowAnalytic :
      AnalyticAt Complex (fun s : Complex => (x : Complex) ^ s) rho := by
    simp_rw [Complex.cpow_def_of_ne_zero hxC]
    fun_prop
  have hKernelAnalytic :
      AnalyticAt Complex (fun s : Complex => -((x : Complex) ^ s / s)) rho :=
    (hPowAnalytic.div (by fun_prop) hrho).neg
  have hOriginalAnalytic :
      AnalyticAt Complex (explicitFormulaIntegrand chi x) rho := by
    unfold explicitFormulaIntegrand
    exact hLogAnalytic.mul hKernelAnalytic
  exact (not_lt_of_ge hOriginalAnalytic.meromorphicOrderAt_nonneg) hpole
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem disjoint_explicitFormulaIntegrand_poles_boundary_of_LFunction_ne_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 0 < x) (z w : Complex)
    (hzero : Not ((RectangleBorder z w) 0))
    (hLFunction : forall p : Complex,
      (RectangleBorder z w) p -> Ne (chi.LFunction p) 0) :
    Disjoint (RectangleBorder z w)
      {p | meromorphicOrderAt (explicitFormulaIntegrand chi x) p < 0} := by
  rw [Set.disjoint_left]
  intro p hpBorder hpPole
  have hpNe : Ne p 0 := by
    intro hpZero
    apply hzero
    change (RectangleBorder z w) p at hpBorder
    rw [hpZero] at hpBorder
    exact hpBorder
  have hLZero : chi.LFunction p = 0 :=
    LFunction_eq_zero_of_explicitFormulaIntegrand_pole
      hchi x hx hpNe hpPole
  exact (hLFunction p hpBorder) hLZero
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem centeredExplicitFormulaVerticalIntegral_eq_residue_add_boundary_optimized
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {x : Nat} (hx : 2 < x) {T : Real} (hT : 0 < T)
    (hTop : forall {s : Complex},
      s.im = T -> -(1 : Real) / 2 <= s.re -> s.re <= 2 ->
        Ne (chi.LFunction s) 0)
    (hBottom : forall {s : Complex},
      s.im = -T -> -(1 : Real) / 2 <= s.re -> s.re <= 2 ->
        Ne (chi.LFunction s) 0) :
    centeredExplicitFormulaVerticalIntegral chi x
        (optimizedPerronLine x) T =
      centeredRegularizedContourResidueSum chi x ((1 : Real) / 2)
          (optimizedPerronLine x) T +
        centeredExplicitFormulaBrokenBoundaryIntegral chi x
          ((1 : Real) / 2) (optimizedPerronLine x) T := by
  let z := explicitFormulaContourLowerLeft ((1 : Real) / 2) T
  let w := explicitFormulaContourUpperRight (optimizedPerronLine x) T
  have hZero : Not ((RectangleBorder z w) 0) := by
    simpa [z, w] using
      zero_not_mem_optimizedExplicitFormulaContourBorder hx hT
  have hBorderNonzero : forall p : Complex,
      (RectangleBorder z w) p -> Ne (chi.LFunction p) 0 := by
    intro p hp
    exact LFunction_ne_zero_on_optimizedExplicitFormulaContourBorder
      hchi hPrimitive hx hTop hBottom p (by simpa [z, w] using hp)
  have hxPos : 0 < x := Nat.zero_lt_of_lt hx
  have hPolesX : Disjoint (RectangleBorder z w)
      {p | meromorphicOrderAt (explicitFormulaIntegrand chi x) p < 0} :=
    disjoint_explicitFormulaIntegrand_poles_boundary_of_LFunction_ne_zero
      hchi x hxPos z w hZero hBorderNonzero
  have hPolesOne : Disjoint (RectangleBorder z w)
      {p | meromorphicOrderAt (explicitFormulaIntegrand chi 1) p < 0} :=
    disjoint_explicitFormulaIntegrand_poles_boundary_of_LFunction_ne_zero
      hchi 1 (by norm_num) z w hZero hBorderNonzero
  have hRe : z.re <= w.re := by
    dsimp [z, w, explicitFormulaContourLowerLeft,
      explicitFormulaContourUpperRight]
    linarith [optimizedPerronLine_gt_one hx]
  have hIm : z.im <= w.im := by
    dsimp [z, w, explicitFormulaContourLowerLeft,
      explicitFormulaContourUpperRight]
    linarith
  simpa [z, w] using
    centeredExplicitFormulaVerticalIntegral_eq_residue_add_boundary
      hchi x hxPos ((1 : Real) / 2) (optimizedPerronLine x) T
        hRe hIm hPolesX hPolesOne hZero
end BombieriVinogradov.SiegelWalfisz
end
section
noncomputable section
namespace BombieriVinogradov.ComplexAnalysis
theorem sumResiduesIn_finset (f : Complex -> Complex)
    (s : Finset Complex) :
    sumResiduesIn f (s : Set Complex) =
      Finset.sum s (fun z => residue f z) := by
  classical
  unfold sumResiduesIn
  let _ : Fintype (s : Set Complex) :=
    Set.Finite.fintype (Set.toFinite _)
  rw [tsum_fintype]
  rw [<- Finset.sum_subtype s (by intro z; simp)]
end BombieriVinogradov.ComplexAnalysis
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem ne_zero_of_mem_exceptionalZeroValues
    {N : Nat} [NeZero N] {c : Real}
    {chi : DirichletCharacter Complex N} {exceptional : Option Complex}
    (hChoice : IsExceptionalZeroChoice c chi exceptional)
    {rho : Complex}
    (hrho : Membership.mem (exceptionalZeroValues exceptional) rho) :
    Ne rho 0 := by
  cases exceptional with
  | none =>
    simp [exceptionalZeroValues] at hrho
  | some beta =>
    change IsExceptionalZero c chi beta at hChoice
    simp only [exceptionalZeroValues, Finset.mem_insert,
      Finset.mem_singleton] at hrho
    exact Or.elim hrho
      (fun hrhoBeta => by
        subst rho
        intro hbetaZero
        have hReZero : beta.re = 0 := by
          simpa using congrArg Complex.re hbetaZero
        linarith [hChoice.2.2.1])
      (fun hrhoReflect => by
        subst rho
        intro hReflectZero
        have hReZero : (1 - beta).re = 0 := by
          simpa using congrArg Complex.re hReflectZero
        change 1 - beta.re = 0 at hReZero
        linarith [hChoice.2.2.2.1])
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def explicitFormulaResidueCandidateValues {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (T : Real)
    (exceptional : Option Complex) : Finset Complex :=
  insert 0
    (Union.union (retainedCriticalZeroValues chi T exceptional)
      (exceptionalZeroValues exceptional))
@[simp]
theorem mem_explicitFormulaResidueCandidateValues_iff
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T : Real} {exceptional : Option Complex} {rho : Complex} :
    Membership.mem
        (explicitFormulaResidueCandidateValues chi T exceptional) rho <->
      Or (rho = 0)
        (Or
          (Membership.mem (retainedCriticalZeroValues chi T exceptional) rho)
          (Membership.mem (exceptionalZeroValues exceptional) rho)) := by
  simp only [explicitFormulaResidueCandidateValues, Finset.mem_insert,
    Finset.mem_union]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem sum_explicitFormulaResidueCandidateValues
    {N : Nat} [NeZero N] {c : Real}
    {chi : DirichletCharacter Complex N} {T : Real}
    {exceptional : Option Complex}
    (hChoice : IsExceptionalZeroChoice c chi exceptional)
    (f : Complex -> Complex) :
    Finset.sum (explicitFormulaResidueCandidateValues chi T exceptional) f =
      f 0 +
        (Finset.sum (retainedCriticalZeroValues chi T exceptional) f +
          Finset.sum (exceptionalZeroValues exceptional) f) := by
  classical
  have hZeroNotUnion : Not (Membership.mem
      (Union.union (retainedCriticalZeroValues chi T exceptional)
        (exceptionalZeroValues exceptional)) 0) := by
    intro hZero
    exact Or.elim (Finset.mem_union.mp hZero)
      (fun hRetained =>
        ne_zero_of_mem_retainedCriticalZeroValues hRetained rfl)
      (fun hExceptional =>
        ne_zero_of_mem_exceptionalZeroValues hChoice hExceptional rfl)
  unfold explicitFormulaResidueCandidateValues
  rw [Finset.sum_insert hZeroNotUnion]
  rw [Finset.sum_union
    (disjoint_retainedCriticalZeroValues_exceptionalZeroValues
      chi T exceptional)]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def lFunctionOriginLogDerivativeRemainderValue
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N) : Complex :=
  Filter.limUnder (nhdsWithin 0 (Compl.compl ({0} : Set Complex)))
    (lFunctionOriginLogDerivativeRemainder chi)
theorem tendsto_lFunctionOriginLogDerivativeRemainder_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) :
    Filter.Tendsto (lFunctionOriginLogDerivativeRemainder chi)
      (nhdsWithin 0 (Compl.compl ({0} : Set Complex)))
      (nhds (lFunctionOriginLogDerivativeRemainderValue chi)) := by
  have hex :
      exists c, Filter.Tendsto (lFunctionOriginLogDerivativeRemainder chi)
        (nhdsWithin 0 (Compl.compl ({0} : Set Complex))) (nhds c) :=
    tendsto_nhds_of_meromorphicOrderAt_nonneg
      (meromorphicAt_lFunctionOriginLogDerivativeRemainder hchi)
      (meromorphicOrderAt_lFunctionOriginLogDerivativeRemainder_nonneg hchi)
  simpa [lFunctionOriginLogDerivativeRemainderValue] using
    tendsto_nhds_limUnder hex
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem mul_regularizedExplicitFormulaIntegrand_eq_of_ne_zero
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) {s : Complex} (hs : Ne s 0) :
    s * regularizedExplicitFormulaIntegrand chi x s =
      -((x : Complex) ^ s * lFunctionOriginLogDerivativeRemainder chi s) -
        (lFunctionOriginMultiplicity chi : Complex) *
          originCpowDifferenceQuotient x s := by
  unfold regularizedExplicitFormulaIntegrand originDoublePoleCorrection
    lFunctionOriginLogDerivativeRemainder originCpowDifferenceQuotient
    explicitFormulaIntegrand
  field_simp
  ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem residue_regularizedExplicitFormulaIntegrand_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 0 < x) :
    residue (regularizedExplicitFormulaIntegrand chi x) 0 =
      -lFunctionOriginLogDerivativeRemainderValue chi -
        (lFunctionOriginMultiplicity chi : Complex) *
          Complex.log (x : Complex) := by
  let punctured := nhdsWithin 0 (Compl.compl ({0} : Set Complex))
  have hxC : Ne (x : Complex) 0 := by
    exact_mod_cast hx.ne'
  have hPowAnalytic :
      AnalyticAt Complex (fun s : Complex => (x : Complex) ^ s) 0 := by
    simp_rw [Complex.cpow_def_of_ne_zero hxC]
    fun_prop
  have hPow :
      Filter.Tendsto (fun s : Complex => (x : Complex) ^ s) punctured
        (nhds 1) := by
    simpa [punctured] using
      hPowAnalytic.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hRemainder :
      Filter.Tendsto (lFunctionOriginLogDerivativeRemainder chi) punctured
        (nhds (lFunctionOriginLogDerivativeRemainderValue chi)) := by
    simpa [punctured] using
      tendsto_lFunctionOriginLogDerivativeRemainder_zero hchi
  have hCompl : Set.compl ({0} : Set Complex) =
      Compl.compl ({0} : Set Complex) := by
    ext z
    rfl
  have hQuotient :
      Filter.Tendsto (originCpowDifferenceQuotient x) punctured
        (nhds (Complex.log (x : Complex))) := by
    simpa [punctured, hCompl] using
      tendsto_originCpowDifferenceQuotient_zero x hx
  have hModel :
      Filter.Tendsto
        (fun s : Complex =>
          -((x : Complex) ^ s * lFunctionOriginLogDerivativeRemainder chi s) -
            (lFunctionOriginMultiplicity chi : Complex) *
              originCpowDifferenceQuotient x s)
        punctured
        (nhds (-lFunctionOriginLogDerivativeRemainderValue chi -
          (lFunctionOriginMultiplicity chi : Complex) *
            Complex.log (x : Complex))) := by
    have hFirst := (hPow.mul hRemainder).neg
    have hSecond :
        Filter.Tendsto
          (fun s : Complex =>
            (lFunctionOriginMultiplicity chi : Complex) *
              originCpowDifferenceQuotient x s)
          punctured
          (nhds ((lFunctionOriginMultiplicity chi : Complex) *
            Complex.log (x : Complex))) :=
      Filter.Tendsto.mul tendsto_const_nhds hQuotient
    simpa using hFirst.sub hSecond
  have hEq : Filter.EventuallyEq punctured
      (fun s : Complex =>
        (s - 0) * regularizedExplicitFormulaIntegrand chi x s)
      (fun s : Complex =>
        -((x : Complex) ^ s * lFunctionOriginLogDerivativeRemainder chi s) -
          (lFunctionOriginMultiplicity chi : Complex) *
            originCpowDifferenceQuotient x s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : Ne s 0 := by
      intro hsEq
      apply hs
      simp [hsEq]
    simpa using
      mul_regularizedExplicitFormulaIntegrand_eq_of_ne_zero chi x hs0
  apply residue_eq_of_tendsto
  exact hModel.congr' hEq.symm
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem mem_explicitFormulaContour_of_mem_residueCandidateValues
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {c0 U c T : Real} {exceptional : Option Complex}
    (hU : 0 <= U) (hc : 1 <= c) (hT : 0 < T)
    (hChoice : IsExceptionalZeroChoice c0 chi exceptional)
    {rho : Complex}
    (hrho : Membership.mem
      (explicitFormulaResidueCandidateValues chi T exceptional) rho) :
    Membership.mem
      (Complex.Rectangle (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T)) rho := by
  have hCornersRe :
      (explicitFormulaContourLowerLeft U T).re <=
        (explicitFormulaContourUpperRight c T).re := by
    simpa [explicitFormulaContourLowerLeft,
      explicitFormulaContourUpperRight] using
        (show -U <= c by linarith)
  have hCornersIm :
      (explicitFormulaContourLowerLeft U T).im <=
        (explicitFormulaContourUpperRight c T).im := by
    simpa [explicitFormulaContourLowerLeft,
      explicitFormulaContourUpperRight] using
        (show -T <= T by linarith)
  have hStrip : forall z : Complex,
      0 <= z.re -> z.re <= 1 -> abs z.im < T ->
      Membership.mem
        (Complex.Rectangle (explicitFormulaContourLowerLeft U T)
          (explicitFormulaContourUpperRight c T)) z := by
    intro z hzReNonneg hzReLe hzIm
    apply (mem_Rect hCornersRe hCornersIm z).mpr
    have hzImBounds := abs_lt.mp hzIm
    exact And.intro
      (by
        simpa [explicitFormulaContourLowerLeft] using
          (show -U <= z.re by linarith))
      (And.intro
        (by
          simpa [explicitFormulaContourUpperRight] using
            (show z.re <= c by linarith))
        (And.intro
          (by
            simpa [explicitFormulaContourLowerLeft] using hzImBounds.1.le)
          (by
            simpa [explicitFormulaContourUpperRight] using hzImBounds.2.le)))
  rw [mem_explicitFormulaResidueCandidateValues_iff] at hrho
  exact Or.elim hrho
    (fun hzero => by
      subst rho
      exact hStrip 0 (by norm_num) (by norm_num) (by simpa using hT))
    (fun hrest =>
      Or.elim hrest
        (fun hretained => by
          have hWitness := Finset.mem_image.mp hretained
          let p := hWitness.choose
          have hpRetained := hWitness.choose_spec.1
          have hpValue := hWitness.choose_spec.2
          have hpCritical :
              Membership.mem (criticalStripZeroTruncation chi T) p :=
            (mem_retainedCriticalZeroIndices_iff.mp hpRetained).1
          have hpStrip := mem_criticalStripZeroTruncation_iff.mp hpCritical
          rw [<- hpValue]
          exact hStrip _ hpStrip.1.le hpStrip.2.1.le hpStrip.2.2)
        (fun hexceptional => by
          cases exceptional with
          | none =>
            simp [exceptionalZeroValues] at hexceptional
          | some beta =>
            change IsExceptionalZero c0 chi beta at hChoice
            simp only [exceptionalZeroValues, Finset.mem_insert,
              Finset.mem_singleton] at hexceptional
            exact Or.elim hexceptional
              (fun hrhoBeta => by
                subst rho
                exact hStrip beta hChoice.2.2.1.le
                  hChoice.2.2.2.1.le
                  (by
                    rw [hChoice.2.1, abs_zero]
                    exact hT))
              (fun hrhoReflect => by
                subst rho
                exact hStrip (1 - beta)
                  (by
                    change 0 <= 1 - beta.re
                    linarith [hChoice.2.2.2.1])
                  (by
                    change 1 - beta.re <= 1
                    linarith [hChoice.2.2.1])
                  (by simpa [hChoice.2.1] using hT))))
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem neg_one_lt_re_and_abs_im_lt_of_mem_explicitFormulaContour
    (U c T : Real) (hU : U < 1) (hT : 0 < T) (hRe : -U <= c)
    {rho : Complex}
    (hrhoRect : Membership.mem
      (Complex.Rectangle (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T)) rho)
    (hrhoBorder : Not (Membership.mem
      (RectangleBorder (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T)) rho)) :
    And (-1 < rho.re) (abs rho.im < T) := by
  have hCornersRe :
      (explicitFormulaContourLowerLeft U T).re <=
        (explicitFormulaContourUpperRight c T).re := by
    simpa [explicitFormulaContourLowerLeft,
      explicitFormulaContourUpperRight] using hRe
  have hCornersIm :
      (explicitFormulaContourLowerLeft U T).im <=
        (explicitFormulaContourUpperRight c T).im := by
    change -T <= T
    linarith
  have hcoords :=
    (mem_Rect hCornersRe hCornersIm rho).mp hrhoRect
  have hLeft : -U <= rho.re := by
    simpa [explicitFormulaContourLowerLeft] using hcoords.1
  have hLower : -1 < rho.re := by linarith
  have hImBounds : And (-T <= rho.im) (rho.im <= T) := by
    exact And.intro
      (by simpa [explicitFormulaContourLowerLeft] using hcoords.2.2.1)
      (by simpa [explicitFormulaContourUpperRight] using hcoords.2.2.2)
  have hReMem : Membership.mem
      (Set.uIcc (explicitFormulaContourLowerLeft U T).re
        (explicitFormulaContourUpperRight c T).re) rho.re := by
    rw [Set.uIcc_of_le hCornersRe]
    exact And.intro hcoords.1 hcoords.2.1
  have hBottomNe : Ne rho.im (-T) := by
    intro hEq
    apply hrhoBorder
    rw [RectangleBorder]
    apply Or.inl
    apply Or.inl
    apply Or.inl
    apply And.intro hReMem
    have hBottomEq :
        rho.im = (explicitFormulaContourLowerLeft U T).im := by
      simpa [explicitFormulaContourLowerLeft] using hEq
    exact Set.mem_singleton_iff.mpr hBottomEq
  have hTopNe : Ne rho.im T := by
    intro hEq
    apply hrhoBorder
    rw [RectangleBorder]
    apply Or.inl
    apply Or.inr
    apply And.intro hReMem
    have hTopEq :
        rho.im = (explicitFormulaContourUpperRight c T).im := by
      simpa [explicitFormulaContourUpperRight] using hEq
    exact Set.mem_singleton_iff.mpr hTopEq
  have hImLower : -T < rho.im :=
    lt_of_le_of_ne hImBounds.1 (Ne.symm hBottomNe)
  have hImUpper : rho.im < T :=
    lt_of_le_of_ne hImBounds.2 hTopNe
  exact And.intro hLower (abs_lt.mpr (And.intro hImLower hImUpper))
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem LFunction_eq_zero_of_regularizedExplicitFormulaIntegrand_pole
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 0 < x)
    {rho : Complex} (hrho : Ne rho 0)
    (hpole : meromorphicOrderAt
      (regularizedExplicitFormulaIntegrand chi x) rho < 0) :
    chi.LFunction rho = 0 := by
  by_contra hLNe
  have hLAnalytic : AnalyticAt Complex chi.LFunction rho :=
    (DirichletCharacter.differentiable_LFunction hchi).analyticAt rho
  have hLogAnalytic : AnalyticAt Complex (logDeriv chi.LFunction) rho := by
    unfold logDeriv
    exact hLAnalytic.deriv.div hLAnalytic hLNe
  have hxC : Ne (x : Complex) 0 := by
    exact_mod_cast hx.ne'
  have hPowAnalytic :
      AnalyticAt Complex (fun s : Complex => (x : Complex) ^ s) rho := by
    simp_rw [Complex.cpow_def_of_ne_zero hxC]
    fun_prop
  have hKernelAnalytic :
      AnalyticAt Complex (fun s : Complex => -((x : Complex) ^ s / s)) rho :=
    (hPowAnalytic.div (by fun_prop) hrho).neg
  have hOriginalAnalytic :
      AnalyticAt Complex (explicitFormulaIntegrand chi x) rho := by
    unfold explicitFormulaIntegrand
    exact hLogAnalytic.mul hKernelAnalytic
  have hCorrectionAnalytic :
      AnalyticAt Complex (originDoublePoleCorrection chi) rho := by
    unfold originDoublePoleCorrection
    exact (analyticAt_const
      (v := (lFunctionOriginMultiplicity chi : Complex)) (x := rho)).div
        (by fun_prop) (pow_ne_zero 2 hrho)
  have hRegularizedAnalytic :
      AnalyticAt Complex (regularizedExplicitFormulaIntegrand chi x) rho := by
    unfold regularizedExplicitFormulaIntegrand
    exact hOriginalAnalytic.add hCorrectionAnalytic
  exact (not_lt_of_ge hRegularizedAnalytic.meromorphicOrderAt_nonneg) hpole
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem re_pos_of_regularizedExplicitFormulaIntegrand_pole
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (x : Nat) (hx : 0 < x) {rho : Complex}
    (hrho : Ne rho 0) (hLower : -1 < rho.re)
    (hpole : meromorphicOrderAt
      (regularizedExplicitFormulaIntegrand chi x) rho < 0) :
    0 < rho.re := by
  apply re_pos_of_LFunction_eq_zero_of_neg_one_lt_re
    hchi hPrimitive hLower hrho
  exact LFunction_eq_zero_of_regularizedExplicitFormulaIntegrand_pole
    hchi x hx hrho hpole
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem re_lt_one_of_regularizedExplicitFormulaIntegrand_pole
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 0 < x)
    {rho : Complex} (hrho : Ne rho 0)
    (hpole : meromorphicOrderAt
      (regularizedExplicitFormulaIntegrand chi x) rho < 0) :
    rho.re < 1 := by
  have hzero : chi.LFunction rho = 0 :=
    LFunction_eq_zero_of_regularizedExplicitFormulaIntegrand_pole
      hchi x hx hrho hpole
  by_contra hnot
  have hone : 1 <= rho.re := le_of_not_gt hnot
  exact (chi.LFunction_ne_zero_of_one_le_re (Or.inl hchi) hone) hzero
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem re_mem_Ioo_of_regularizedExplicitFormulaIntegrand_pole
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (x : Nat) (hx : 0 < x) {rho : Complex}
    (hrho : Ne rho 0) (hLower : -1 < rho.re)
    (hpole : meromorphicOrderAt
      (regularizedExplicitFormulaIntegrand chi x) rho < 0) :
    Membership.mem (Set.Ioo 0 1) rho.re := by
  apply Set.mem_Ioo.mpr
  exact And.intro
    (re_pos_of_regularizedExplicitFormulaIntegrand_pole
      hchi hPrimitive x hx hrho hLower hpole)
    (re_lt_one_of_regularizedExplicitFormulaIntegrand_pole
      hchi x hx hrho hpole)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem mem_retainedCriticalZeroValues_of_regularized_pole
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (x : Nat) (hx : 0 < x) (U c T : Real)
    (hU : U < 1) (hT : 0 < T) (hRe : -U <= c)
    (exceptional : Option Complex) {rho : Complex} (hrho : Ne rho 0)
    (hRetained : IsRetainedZero exceptional rho)
    (hrhoRect : Membership.mem
      (Complex.Rectangle (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T)) rho)
    (hrhoBorder : Not (Membership.mem
      (RectangleBorder (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T)) rho))
    (hpole : meromorphicOrderAt
      (regularizedExplicitFormulaIntegrand chi x) rho < 0) :
    Membership.mem (retainedCriticalZeroValues chi T exceptional) rho := by
  have hGeometry :=
    neg_one_lt_re_and_abs_im_lt_of_mem_explicitFormulaContour
      U c T hU hT hRe hrhoRect hrhoBorder
  have hStrip :=
    re_mem_Ioo_of_regularizedExplicitFormulaIntegrand_pole
      hchi hPrimitive x hx hrho hGeometry.1 hpole
  have hZero :=
    LFunction_eq_zero_of_regularizedExplicitFormulaIntegrand_pole
      hchi x hx hrho hpole
  have hIndex :=
    exists_mem_criticalStripZeroTruncation_of_LFunction_eq_zero
      hchi hPrimitive hStrip.1 hStrip.2 hGeometry.2 hZero
  let p := hIndex.choose
  have hp := hIndex.choose_spec
  unfold retainedCriticalZeroValues
  apply Finset.mem_image.mpr
  apply Exists.intro p
  exact And.intro
    (by
      rw [mem_retainedCriticalZeroIndices_iff]
      rw [hp.2]
      exact And.intro hp.1 hRetained)
    hp.2
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem mem_residueCandidateValues_of_regularized_pole
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (x : Nat) (hx : 0 < x) (U c T : Real)
    (hU : U < 1) (hT : 0 < T) (hRe : -U <= c)
    (exceptional : Option Complex) {rho : Complex}
    (hrhoRect : Membership.mem
      (Complex.Rectangle (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T)) rho)
    (hrhoBorder : Not (Membership.mem
      (RectangleBorder (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T)) rho))
    (hpole : meromorphicOrderAt
      (regularizedExplicitFormulaIntegrand chi x) rho < 0) :
    Membership.mem
      (explicitFormulaResidueCandidateValues chi T exceptional) rho := by
  rw [mem_explicitFormulaResidueCandidateValues_iff]
  by_cases hrhoZero : rho = 0
  case pos =>
    exact Or.inl hrhoZero
  case neg =>
    by_cases hRetained : IsRetainedZero exceptional rho
    case pos =>
      apply Or.inr
      apply Or.inl
      exact mem_retainedCriticalZeroValues_of_regularized_pole
        hchi hPrimitive x hx U c T hU hT hRe exceptional hrhoZero
        hRetained hrhoRect hrhoBorder hpole
    case neg =>
      apply Or.inr
      apply Or.inr
      exact mem_exceptionalZeroValues_iff.mpr hRetained
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem inter_regularizedPoleSet_eq_candidateValues_inter
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (x : Nat) (hx : 0 < x) (c0 U c T : Real)
    (hUNonneg : 0 <= U) (hULt : U < 1) (hc : 1 <= c) (hT : 0 < T)
    (exceptional : Option Complex)
    (hChoice : IsExceptionalZeroChoice c0 chi exceptional)
    (horiginal : Disjoint
      (RectangleBorder (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T))
      {rho | meromorphicOrderAt (explicitFormulaIntegrand chi x) rho < 0})
    (hzero : Not (Membership.mem
      (RectangleBorder (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T)) 0)) :
    Set.inter
      (Complex.Rectangle (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T))
      {rho | meromorphicOrderAt
        (regularizedExplicitFormulaIntegrand chi x) rho < 0} =
    Set.inter
      (explicitFormulaResidueCandidateValues chi T exceptional : Set Complex)
      {rho | meromorphicOrderAt
        (regularizedExplicitFormulaIntegrand chi x) rho < 0} := by
  have hRe : -U <= c := by linarith
  have hBoundary : Disjoint
      (RectangleBorder (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T))
      {rho | meromorphicOrderAt
        (regularizedExplicitFormulaIntegrand chi x) rho < 0} :=
    disjoint_regularizedExplicitFormulaIntegrand_poles_boundary
      hchi x hx (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T) horiginal hzero
  apply Set.ext
  intro rho
  exact Iff.intro
    (fun hrho => by
      have hrhoBorder : Not (Membership.mem
          (RectangleBorder (explicitFormulaContourLowerLeft U T)
            (explicitFormulaContourUpperRight c T)) rho) := by
        intro hOnBorder
        exact Set.disjoint_left.mp hBoundary hOnBorder hrho.2
      exact And.intro
        (mem_residueCandidateValues_of_regularized_pole
          hchi hPrimitive x hx U c T hULt hT hRe exceptional
          hrho.1 hrhoBorder hrho.2)
        hrho.2)
    (fun hrho =>
      And.intro
        (mem_explicitFormulaContour_of_mem_residueCandidateValues
          hUNonneg hc hT hChoice hrho.1)
        hrho.2)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem sumResiduesIn_regularizedContour_eq_candidateValues
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (x : Nat) (hx : 0 < x) (c0 U c T : Real)
    (hUNonneg : 0 <= U) (hULt : U < 1) (hc : 1 <= c) (hT : 0 < T)
    (exceptional : Option Complex)
    (hChoice : IsExceptionalZeroChoice c0 chi exceptional)
    (horiginal : Disjoint
      (RectangleBorder (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T))
      {rho | meromorphicOrderAt (explicitFormulaIntegrand chi x) rho < 0})
    (hzero : Not (Membership.mem
      (RectangleBorder (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T)) 0)) :
    sumResiduesIn (regularizedExplicitFormulaIntegrand chi x)
      (Set.inter
        (Complex.Rectangle (explicitFormulaContourLowerLeft U T)
          (explicitFormulaContourUpperRight c T))
        {rho | meromorphicOrderAt
          (regularizedExplicitFormulaIntegrand chi x) rho < 0}) =
    sumResiduesIn (regularizedExplicitFormulaIntegrand chi x)
      (explicitFormulaResidueCandidateValues chi T exceptional : Set Complex) := by
  exact sumResiduesIn_inter_eq_of_set_eq
    (inter_regularizedPoleSet_eq_candidateValues_inter
      hchi hPrimitive x hx c0 U c T hUNonneg hULt hc hT exceptional
      hChoice horiginal hzero)
    (fun rho _ hrhoNotPole =>
      residue_eq_zero_of_not_pole_of_meromorphicAt
        (meromorphic_regularizedExplicitFormulaIntegrand hchi x hx rho)
        (le_of_not_gt hrhoNotPole))
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem sumResiduesIn_regularizedContour_eq_decomposed
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (x : Nat) (hx : 0 < x) (c0 U c T : Real)
    (hUNonneg : 0 <= U) (hULt : U < 1) (hc : 1 <= c) (hT : 0 < T)
    (exceptional : Option Complex)
    (hChoice : IsExceptionalZeroChoice c0 chi exceptional)
    (horiginal : Disjoint
      (RectangleBorder (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T))
      {rho | meromorphicOrderAt (explicitFormulaIntegrand chi x) rho < 0})
    (hzero : Not (Membership.mem
      (RectangleBorder (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T)) 0)) :
    sumResiduesIn (regularizedExplicitFormulaIntegrand chi x)
      (Set.inter
        (Complex.Rectangle (explicitFormulaContourLowerLeft U T)
          (explicitFormulaContourUpperRight c T))
        {rho | meromorphicOrderAt
          (regularizedExplicitFormulaIntegrand chi x) rho < 0}) =
    (-lFunctionOriginLogDerivativeRemainderValue chi -
        (lFunctionOriginMultiplicity chi : Complex) *
          Complex.log (x : Complex)) +
      (-truncatedCriticalZeroSum chi x T exceptional +
        Finset.sum (exceptionalZeroValues exceptional)
          (fun rho => residue
            (regularizedExplicitFormulaIntegrand chi x) rho)) := by
  calc
    sumResiduesIn (regularizedExplicitFormulaIntegrand chi x)
        (Set.inter
          (Complex.Rectangle (explicitFormulaContourLowerLeft U T)
            (explicitFormulaContourUpperRight c T))
          {rho | meromorphicOrderAt
            (regularizedExplicitFormulaIntegrand chi x) rho < 0}) =
        sumResiduesIn (regularizedExplicitFormulaIntegrand chi x)
          (explicitFormulaResidueCandidateValues chi T exceptional :
            Set Complex) :=
      sumResiduesIn_regularizedContour_eq_candidateValues
        hchi hPrimitive x hx c0 U c T hUNonneg hULt hc hT exceptional
        hChoice horiginal hzero
    _ = Finset.sum (explicitFormulaResidueCandidateValues chi T exceptional)
          (fun rho => residue
            (regularizedExplicitFormulaIntegrand chi x) rho) :=
      BombieriVinogradov.ComplexAnalysis.sumResiduesIn_finset _ _
    _ = residue (regularizedExplicitFormulaIntegrand chi x) 0 +
          (Finset.sum (retainedCriticalZeroValues chi T exceptional)
              (fun rho => residue
                (regularizedExplicitFormulaIntegrand chi x) rho) +
            Finset.sum (exceptionalZeroValues exceptional)
              (fun rho => residue
                (regularizedExplicitFormulaIntegrand chi x) rho)) :=
      sum_explicitFormulaResidueCandidateValues hChoice _
    _ = (-lFunctionOriginLogDerivativeRemainderValue chi -
            (lFunctionOriginMultiplicity chi : Complex) *
              Complex.log (x : Complex)) +
          (-truncatedCriticalZeroSum chi x T exceptional +
            Finset.sum (exceptionalZeroValues exceptional)
              (fun rho => residue
                (regularizedExplicitFormulaIntegrand chi x) rho)) := by
      rw [residue_regularizedExplicitFormulaIntegrand_zero hchi x hx]
      rw [sum_residue_regularizedExplicitFormulaIntegrand_retainedCriticalZeroValues
        hchi hx T exceptional]
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem centeredRegularizedContourResidueSum_eq_decomposed
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (x : Nat) (hx : 0 < x) (c0 U c T : Real)
    (hUNonneg : 0 <= U) (hULt : U < 1) (hc : 1 <= c) (hT : 0 < T)
    (exceptional : Option Complex)
    (hChoice : IsExceptionalZeroChoice c0 chi exceptional)
    (horiginalX : Disjoint
      (RectangleBorder (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T))
      {rho | meromorphicOrderAt (explicitFormulaIntegrand chi x) rho < 0})
    (horiginalOne : Disjoint
      (RectangleBorder (explicitFormulaContourLowerLeft U T)
        (explicitFormulaContourUpperRight c T))
      {rho | meromorphicOrderAt (explicitFormulaIntegrand chi 1) rho < 0})
    (hzero : Not ((RectangleBorder (explicitFormulaContourLowerLeft U T)
      (explicitFormulaContourUpperRight c T)) 0)) :
    centeredRegularizedContourResidueSum chi x U c T =
      -(lFunctionOriginMultiplicity chi : Complex) *
          Complex.log (x : Complex) +
        (-centeredTruncatedCriticalZeroSum chi x T exceptional +
          centeredExceptionalResidueSum chi x exceptional) := by
  unfold centeredRegularizedContourResidueSum
  rw [sumResiduesIn_regularizedContour_eq_decomposed
    hchi hPrimitive x hx c0 U c T hUNonneg hULt hc hT exceptional
    hChoice horiginalX hzero]
  rw [sumResiduesIn_regularizedContour_eq_decomposed
    hchi hPrimitive 1 (by norm_num) c0 U c T hUNonneg hULt hc hT exceptional
    hChoice horiginalOne hzero]
  unfold centeredTruncatedCriticalZeroSum centeredExceptionalResidueSum
  simp
  ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem centeredRegularizedContourResidueSum_eq_decomposed_optimized
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {x : Nat} (hx : 2 < x) {T : Real} (hT : 0 < T)
    (c0 : Real) (exceptional : Option Complex)
    (hChoice : IsExceptionalZeroChoice c0 chi exceptional)
    (hTop : forall {s : Complex},
      s.im = T -> -(1 : Real) / 2 <= s.re -> s.re <= 2 ->
        Ne (chi.LFunction s) 0)
    (hBottom : forall {s : Complex},
      s.im = -T -> -(1 : Real) / 2 <= s.re -> s.re <= 2 ->
        Ne (chi.LFunction s) 0) :
    centeredRegularizedContourResidueSum chi x ((1 : Real) / 2)
        (optimizedPerronLine x) T =
      -(lFunctionOriginMultiplicity chi : Complex) *
          Complex.log (x : Complex) +
        (-centeredTruncatedCriticalZeroSum chi x T exceptional +
          centeredExceptionalResidueSum chi x exceptional) := by
  let z := explicitFormulaContourLowerLeft ((1 : Real) / 2) T
  let w := explicitFormulaContourUpperRight (optimizedPerronLine x) T
  have hZero : Not ((RectangleBorder z w) 0) := by
    simpa [z, w] using
      zero_not_mem_optimizedExplicitFormulaContourBorder hx hT
  have hBorderNonzero : forall p : Complex,
      (RectangleBorder z w) p -> Ne (chi.LFunction p) 0 := by
    intro p hp
    exact LFunction_ne_zero_on_optimizedExplicitFormulaContourBorder
      hchi hPrimitive hx hTop hBottom p (by simpa [z, w] using hp)
  have hxPos : 0 < x := Nat.zero_lt_of_lt hx
  have hPolesX : Disjoint (RectangleBorder z w)
      {p | meromorphicOrderAt (explicitFormulaIntegrand chi x) p < 0} :=
    disjoint_explicitFormulaIntegrand_poles_boundary_of_LFunction_ne_zero
      hchi x hxPos z w hZero hBorderNonzero
  have hPolesOne : Disjoint (RectangleBorder z w)
      {p | meromorphicOrderAt (explicitFormulaIntegrand chi 1) p < 0} :=
    disjoint_explicitFormulaIntegrand_poles_boundary_of_LFunction_ne_zero
      hchi 1 (by norm_num) z w hZero hBorderNonzero
  have hLine : 1 <= optimizedPerronLine x :=
    (optimizedPerronLine_gt_one hx).le
  simpa [z, w] using
    centeredRegularizedContourResidueSum_eq_decomposed
      hchi hPrimitive x hxPos c0 ((1 : Real) / 2)
        (optimizedPerronLine x) T (by norm_num) (by norm_num)
        hLine hT exceptional hChoice hPolesX hPolesOne hZero
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem centeredBrokenBoundaryIntegral_eq_segments
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (U c T : Real) :
    centeredExplicitFormulaBrokenBoundaryIntegral chi x U c T =
      centeredExplicitFormulaBottomBoundaryIntegral chi x U c T +
        centeredExplicitFormulaLeftBoundaryIntegral chi x U T +
          centeredExplicitFormulaTopBoundaryIntegral chi x U c T := by
  unfold centeredExplicitFormulaBrokenBoundaryIntegral
  unfold explicitFormulaBrokenBoundaryIntegral
  unfold centeredExplicitFormulaBottomBoundaryIntegral
  unfold centeredExplicitFormulaLeftBoundaryIntegral
  unfold centeredExplicitFormulaTopBoundaryIntegral
  ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem centeredExplicitFormulaVerticalIntegral_eq_decomposed_optimized
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {x : Nat} (hx : 2 < x) {T : Real} (hT : 0 < T)
    (c0 : Real) (exceptional : Option Complex)
    (hChoice : IsExceptionalZeroChoice c0 chi exceptional)
    (hTop : forall {s : Complex},
      s.im = T -> -(1 : Real) / 2 <= s.re -> s.re <= 2 ->
        Ne (chi.LFunction s) 0)
    (hBottom : forall {s : Complex},
      s.im = -T -> -(1 : Real) / 2 <= s.re -> s.re <= 2 ->
        Ne (chi.LFunction s) 0) :
    centeredExplicitFormulaVerticalIntegral chi x
        (optimizedPerronLine x) T =
      (-(lFunctionOriginMultiplicity chi : Complex) *
          Complex.log (x : Complex) +
        (-centeredTruncatedCriticalZeroSum chi x T exceptional +
          centeredExceptionalResidueSum chi x exceptional)) +
        (centeredExplicitFormulaBottomBoundaryIntegral chi x
            ((1 : Real) / 2) (optimizedPerronLine x) T +
          centeredExplicitFormulaLeftBoundaryIntegral chi x
            ((1 : Real) / 2) T +
          centeredExplicitFormulaTopBoundaryIntegral chi x
            ((1 : Real) / 2) (optimizedPerronLine x) T) := by
  rw [centeredExplicitFormulaVerticalIntegral_eq_residue_add_boundary_optimized
    hchi hPrimitive hx hT hTop hBottom]
  rw [centeredRegularizedContourResidueSum_eq_decomposed_optimized
    hchi hPrimitive hx hT c0 exceptional hChoice hTop hBottom]
  rw [centeredBrokenBoundaryIntegral_eq_segments]
end BombieriVinogradov.SiegelWalfisz
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem continuousOn_explicitFormulaIntegrand_horizontal
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 0 < x)
    {a b T : Real} (hT : Ne T 0)
    (hNonzero : forall u : Real, Set.uIcc a b u ->
      Ne (chi.LFunction
        ((u : Complex) + (T : Complex) * Complex.I)) 0) :
    ContinuousOn
      (fun u : Real => explicitFormulaIntegrand chi x
        ((u : Complex) + (T : Complex) * Complex.I))
      (Set.uIcc a b) := by
  let path : Real -> Complex := fun u =>
    (u : Complex) + (T : Complex) * Complex.I
  have hPath : Continuous path := by
    dsimp [path]
    fun_prop
  have hPathNe : forall u : Real, Ne (path u) 0 := by
    intro u hzero
    have hImag := congrArg Complex.im hzero
    dsimp [path] at hImag
    simp at hImag
    exact hT hImag
  have hLFunctionDifferentiable : Differentiable Complex chi.LFunction :=
    DirichletCharacter.differentiable_LFunction hchi
  have hLFunctionContinuous : Continuous chi.LFunction :=
    hLFunctionDifferentiable.continuous
  have hDerivContinuous : Continuous (deriv chi.LFunction) :=
    hLFunctionDifferentiable.contDiff.continuous_deriv (le_refl 1)
  have hxNe : Ne (x : Complex) 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hx)
  have hPowerContinuous :
      Continuous (fun s : Complex => (x : Complex) ^ s) :=
    continuous_iff_continuousAt.mpr
      (fun _ => continuousAt_const_cpow hxNe)
  intro u hu
  have hLogDerivAt :
      ContinuousAt (fun v : Real => logDeriv chi.LFunction (path v)) u := by
    simp_rw [logDeriv_apply]
    exact
      (hDerivContinuous.comp hPath).continuousAt.div
        (hLFunctionContinuous.comp hPath).continuousAt
        (by simpa [path] using hNonzero u hu)
  change ContinuousWithinAt
    (fun v : Real => logDeriv chi.LFunction (path v) *
      (-((x : Complex) ^ path v / path v)))
    (Set.uIcc a b) u
  exact
    (hLogDerivAt.mul
      ((hPowerContinuous.comp hPath).div hPath hPathNe).neg.continuousAt).continuousWithinAt
theorem intervalIntegrable_explicitFormulaIntegrand_horizontal
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 0 < x)
    {a b T : Real} (hT : Ne T 0)
    (hNonzero : forall u : Real, Set.uIcc a b u ->
      Ne (chi.LFunction
        ((u : Complex) + (T : Complex) * Complex.I)) 0) :
    IntervalIntegrable
      (fun u : Real => explicitFormulaIntegrand chi x
        ((u : Complex) + (T : Complex) * Complex.I))
      MeasureTheory.volume a b :=
  (continuousOn_explicitFormulaIntegrand_horizontal
    hchi x hx hT hNonzero).intervalIntegrable
end BombieriVinogradov.SiegelWalfisz
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem rpow_optimizedPerronLine_eq {x : Nat} (hx : 2 < x) :
    (x : Real) ^ optimizedPerronLine x =
      (x : Real) * Real.exp 1 := by
  have hxPos : 0 < x := lt_trans zero_lt_two hx
  have hxReal : 0 < (x : Real) := by exact_mod_cast hxPos
  have hxNeOne : Ne (x : Real) 1 := by
    have hxThree : (3 : Real) <= (x : Real) := by exact_mod_cast hx
    linarith
  unfold optimizedPerronLine
  rw [Real.rpow_add hxReal, Real.rpow_one, one_div]
  rw [Real.rpow_inv_log hxReal hxNeOne]
end BombieriVinogradov.SiegelWalfisz
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_centered_cpow_kernel_horizontal_le
    (x : Nat) (hx : 2 < x) {s : Complex}
    (hsRe : s.re <= optimizedPerronLine x)
    (hsIm : 0 < abs s.im) :
    norm (((x : Complex) ^ s - 1) / s) <=
      4 * (x : Real) / abs s.im := by
  have hxPos : 0 < x := lt_trans (by norm_num) hx
  have hxOne : 1 <= x :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hxPos)
  have hxReal : (1 : Real) <= (x : Real) := Nat.one_le_cast.mpr hxOne
  have hPower :
      norm ((x : Complex) ^ s) <= 3 * (x : Real) := by
    rw [Complex.norm_natCast_cpow_of_pos hxPos s]
    calc
      (x : Real) ^ s.re <=
          (x : Real) ^ optimizedPerronLine x :=
        Real.rpow_le_rpow_of_exponent_le hxReal hsRe
      _ = (x : Real) * Real.exp 1 :=
        rpow_optimizedPerronLine_eq hx
      _ <= (x : Real) * 3 :=
        mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (Nat.cast_nonneg x)
      _ = 3 * (x : Real) := by ac_rfl
  have hNumerator :
      norm ((x : Complex) ^ s - 1) <= 4 * (x : Real) := by
    calc
      norm ((x : Complex) ^ s - 1) <=
          norm ((x : Complex) ^ s) + norm (1 : Complex) :=
        norm_sub_le _ _
      _ <= 3 * (x : Real) + 1 :=
        add_le_add hPower (by norm_num)
      _ <= 4 * (x : Real) := by linarith
  have hImNorm : abs s.im <= norm s := Complex.abs_im_le_norm s
  rw [norm_div]
  calc
    norm ((x : Complex) ^ s - 1) / norm s <=
        (4 * (x : Real)) / norm s :=
      div_le_div_of_nonneg_right hNumerator (norm_nonneg s)
    _ <= 4 * (x : Real) / abs s.im :=
      div_le_div_of_nonneg_left (by positivity) hsIm hImNorm
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem explicitFormulaIntegrand_sub_one_eq
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (s : Complex) :
    explicitFormulaIntegrand chi x s -
        explicitFormulaIntegrand chi 1 s =
      logDeriv chi.LFunction s *
        (-(((x : Complex) ^ s - 1) / s)) := by
  simp [explicitFormulaIntegrand]
  ring
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_explicitFormulaIntegrand_sub_one_le
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (hx : 2 < x) {s : Complex}
    (hsRe : s.re <= optimizedPerronLine x)
    (hsIm : 0 < abs s.im) {B : Real}
    (hLog : norm (logDeriv chi.LFunction s) <= B) :
    norm (explicitFormulaIntegrand chi x s -
        explicitFormulaIntegrand chi 1 s) <=
      B * (4 * (x : Real) / abs s.im) := by
  have hKernel := norm_centered_cpow_kernel_horizontal_le x hx hsRe hsIm
  have hB : 0 <= B := (norm_nonneg _).trans hLog
  rw [explicitFormulaIntegrand_sub_one_eq, norm_mul, norm_neg]
  exact mul_le_mul hLog hKernel (norm_nonneg _) hB
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_explicitFormulaHorizontalIntegral_sub_one_le
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 2 < x)
    {a b T B : Real} (hT : 0 < abs T)
    (hRe : forall u : Real, Set.uIcc a b u ->
      u <= optimizedPerronLine x)
    (hNonzero : forall u : Real, Set.uIcc a b u ->
      Ne (chi.LFunction
        ((u : Complex) + (T : Complex) * Complex.I)) 0)
    (hLog : forall u : Real, Set.uIcc a b u ->
      norm (logDeriv chi.LFunction
        ((u : Complex) + (T : Complex) * Complex.I)) <= B) :
    norm
        (HIntegral' (explicitFormulaIntegrand chi x) a b T -
          HIntegral' (explicitFormulaIntegrand chi 1) a b T) <=
      (1 / (2 * Real.pi)) *
        (B * (4 * (x : Real) / abs T) * abs (b - a)) := by
  let path : Real -> Complex := fun u =>
    (u : Complex) + (T : Complex) * Complex.I
  let centered : Real -> Complex := fun u =>
    explicitFormulaIntegrand chi x (path u) -
      explicitFormulaIntegrand chi 1 (path u)
  let majorant : Real :=
    B * (4 * (x : Real) / abs T)
  have hxPos : 0 < x := lt_trans (by norm_num) hx
  have hTNe : Ne T 0 := abs_pos.mp hT
  have hIntX :
      IntervalIntegrable
        (fun u : Real => explicitFormulaIntegrand chi x (path u))
        MeasureTheory.volume a b := by
    simpa [path] using
      intervalIntegrable_explicitFormulaIntegrand_horizontal
        hchi x hxPos hTNe hNonzero
  have hIntOne :
      IntervalIntegrable
        (fun u : Real => explicitFormulaIntegrand chi 1 (path u))
        MeasureTheory.volume a b := by
    simpa [path] using
      intervalIntegrable_explicitFormulaIntegrand_horizontal
        hchi 1 (by norm_num) hTNe hNonzero
  have hPointwise :
      forall u : Real, Set.uIcc a b u ->
        norm (centered u) <= majorant := by
    intro u hu
    have hsRe : (path u).re <= optimizedPerronLine x := by
      simpa [path] using hRe u hu
    have hsIm : 0 < abs (path u).im := by
      simpa [path] using hT
    simpa [centered, majorant, path] using
      norm_explicitFormulaIntegrand_sub_one_le
        chi x hx hsRe hsIm (hLog u hu)
  have hIntegralNorm :
      norm (intervalIntegral centered a b MeasureTheory.volume) <=
        majorant * abs (b - a) := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    simpa [centered] using
      hPointwise u (Set.uIoc_subset_uIcc hu)
  have hIntegralIdentity :
      HIntegral' (explicitFormulaIntegrand chi x) a b T -
          HIntegral' (explicitFormulaIntegrand chi 1) a b T =
        (1 / (2 * (Real.pi : Complex) * Complex.I)) *
          intervalIntegral centered a b MeasureTheory.volume := by
    simp only [HIntegral', HIntegral, smul_eq_mul]
    rw [intervalIntegral.integral_sub hIntX hIntOne]
    dsimp [centered, path]
    ring_nf
  have hNormFactor :
      norm (1 / (2 * (Real.pi : Complex) * Complex.I)) =
        1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, norm_mul]
    simp [Complex.norm_I, abs_of_pos Real.pi_pos]
  calc
    norm
        (HIntegral' (explicitFormulaIntegrand chi x) a b T -
          HIntegral' (explicitFormulaIntegrand chi 1) a b T) =
      (1 / (2 * Real.pi)) *
        norm (intervalIntegral centered a b MeasureTheory.volume) := by
      rw [hIntegralIdentity, norm_mul, hNormFactor]
    _ <= (1 / (2 * Real.pi)) *
        (majorant * abs (b - a)) :=
      mul_le_mul_of_nonneg_left hIntegralNorm (by positivity)
    _ = (1 / (2 * Real.pi)) *
        (B * (4 * (x : Real) / abs T) * abs (b - a)) := by
      rfl
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_centeredExplicitFormulaBottomBoundaryIntegral_le
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 2 < x)
    {T B : Real} (hT : 0 < T)
    (hNonzero : forall u : Real,
      Set.uIcc (optimizedPerronLine x) (-(1 : Real) / 2) u ->
        Ne (chi.LFunction
          ((u : Complex) + ((-T : Real) : Complex) * Complex.I)) 0)
    (hLog : forall u : Real,
      Set.uIcc (optimizedPerronLine x) (-(1 : Real) / 2) u ->
        norm (logDeriv chi.LFunction
          ((u : Complex) + ((-T : Real) : Complex) * Complex.I)) <= B) :
    norm (centeredExplicitFormulaBottomBoundaryIntegral chi x
      ((1 : Real) / 2) (optimizedPerronLine x) T) <=
      (1 / (2 * Real.pi)) *
        (B * (4 * (x : Real) / abs (-T)) *
          abs ((-(1 : Real) / 2) - optimizedPerronLine x)) := by
  have hLineLower :
      -(1 : Real) / 2 <= optimizedPerronLine x := by
    linarith [optimizedPerronLine_gt_one hx]
  have hRe : forall u : Real,
      Set.uIcc (optimizedPerronLine x) (-(1 : Real) / 2) u ->
        u <= optimizedPerronLine x := by
    intro u hu
    rw [Set.uIcc_comm] at hu
    have huBounds :
        Set.Icc (-(1 : Real) / 2) (optimizedPerronLine x) u := by
      simpa [Set.uIcc_of_le hLineLower] using hu
    exact huBounds.2
  have hEndpoint :
      -(1 : Real) / 2 = -((1 : Real) / 2) := by
    ring
  have hGeneric :=
    norm_explicitFormulaHorizontalIntegral_sub_one_le
      hchi x hx (by simpa using abs_pos.mpr (ne_of_gt hT))
      hRe hNonzero hLog
  rw [hEndpoint] at hGeneric
  rw [hEndpoint]
  simpa only [centeredExplicitFormulaBottomBoundaryIntegral] using
    hGeneric
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_centeredExplicitFormulaTopBoundaryIntegral_le
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (x : Nat) (hx : 2 < x)
    {T B : Real} (hT : 0 < T)
    (hNonzero : forall u : Real,
      Set.uIcc (-(1 : Real) / 2) (optimizedPerronLine x) u ->
        Ne (chi.LFunction
          ((u : Complex) + (T : Complex) * Complex.I)) 0)
    (hLog : forall u : Real,
      Set.uIcc (-(1 : Real) / 2) (optimizedPerronLine x) u ->
        norm (logDeriv chi.LFunction
          ((u : Complex) + (T : Complex) * Complex.I)) <= B) :
    norm (centeredExplicitFormulaTopBoundaryIntegral chi x
      ((1 : Real) / 2) (optimizedPerronLine x) T) <=
      (1 / (2 * Real.pi)) *
        (B * (4 * (x : Real) / abs T) *
          abs (optimizedPerronLine x - (-(1 : Real) / 2))) := by
  have hLineLower :
      -(1 : Real) / 2 <= optimizedPerronLine x := by
    linarith [optimizedPerronLine_gt_one hx]
  have hRe : forall u : Real,
      Set.uIcc (-(1 : Real) / 2) (optimizedPerronLine x) u ->
        u <= optimizedPerronLine x := by
    intro u hu
    have huBounds :
        Set.Icc (-(1 : Real) / 2) (optimizedPerronLine x) u := by
      simpa [Set.uIcc_of_le hLineLower] using hu
    exact huBounds.2
  have hEndpoint :
      -(1 : Real) / 2 = -((1 : Real) / 2) := by
    ring
  have hGeneric :=
    norm_explicitFormulaHorizontalIntegral_sub_one_le
      hchi x hx (abs_pos.mpr (ne_of_gt hT)) hRe hNonzero hLog
  rw [hEndpoint] at hGeneric
  rw [hEndpoint]
  simpa only [centeredExplicitFormulaTopBoundaryIntegral] using
    hGeneric
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem mem_optimizedHorizontalStrip_bounds
    {x : Nat} (hx : 2 < x) {u : Real}
    (hu : Set.uIcc (-(1 : Real) / 2) (optimizedPerronLine x) u) :
    And (-(1 : Real) / 2 <= u) (u <= 2) := by
  have hLineLower :
      -(1 : Real) / 2 <= optimizedPerronLine x := by
    linarith [optimizedPerronLine_gt_one hx]
  have huBounds :
      Set.Icc (-(1 : Real) / 2) (optimizedPerronLine x) u := by
    simpa [Set.uIcc_of_le hLineLower] using hu
  exact And.intro huBounds.1
    (huBounds.2.trans (optimizedPerronLine_le_two hx))
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem centeredHorizontalBoundary_bounds_of_LFunction_data
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) {x : Nat} (hx : 2 < x)
    {T B : Real} (hT : 0 < T)
    (hTop : forall {s : Complex},
      s.im = T -> -(1 : Real) / 2 <= s.re -> s.re <= 2 ->
        And (Ne (chi.LFunction s) 0)
          (norm (logDeriv chi.LFunction s) <= B))
    (hBottom : forall {s : Complex},
      s.im = -T -> -(1 : Real) / 2 <= s.re -> s.re <= 2 ->
        And (Ne (chi.LFunction s) 0)
          (norm (logDeriv chi.LFunction s) <= B)) :
    And
      (norm (centeredExplicitFormulaTopBoundaryIntegral chi x
          ((1 : Real) / 2) (optimizedPerronLine x) T) <=
        (1 / (2 * Real.pi)) *
          (B * (4 * (x : Real) / abs T) *
            abs (optimizedPerronLine x - (-(1 : Real) / 2))))
      (norm (centeredExplicitFormulaBottomBoundaryIntegral chi x
          ((1 : Real) / 2) (optimizedPerronLine x) T) <=
        (1 / (2 * Real.pi)) *
          (B * (4 * (x : Real) / abs (-T)) *
            abs ((-(1 : Real) / 2) - optimizedPerronLine x))) := by
  have hTopPoint : forall u : Real,
      Set.uIcc (-(1 : Real) / 2) (optimizedPerronLine x) u ->
        And (Ne (chi.LFunction
          ((u : Complex) + (T : Complex) * Complex.I)) 0)
          (norm (logDeriv chi.LFunction
            ((u : Complex) + (T : Complex) * Complex.I)) <= B) := by
    intro u hu
    have huBounds := mem_optimizedHorizontalStrip_bounds hx hu
    exact hTop (by simp) (by simpa using huBounds.1)
      (by simpa using huBounds.2)
  have hBottomPoint : forall u : Real,
      Set.uIcc (optimizedPerronLine x) (-(1 : Real) / 2) u ->
        And (Ne (chi.LFunction
          ((u : Complex) + ((-T : Real) : Complex) * Complex.I)) 0)
          (norm (logDeriv chi.LFunction
            ((u : Complex) + ((-T : Real) : Complex) * Complex.I)) <= B) := by
    intro u hu
    rw [Set.uIcc_comm] at hu
    have huBounds := mem_optimizedHorizontalStrip_bounds hx hu
    exact hBottom (by simp) (by simpa using huBounds.1)
      (by simpa using huBounds.2)
  have hTopBound :
      norm (centeredExplicitFormulaTopBoundaryIntegral chi x
        ((1 : Real) / 2) (optimizedPerronLine x) T) <=
          (1 / (2 * Real.pi)) *
            (B * (4 * (x : Real) / abs T) *
              abs (optimizedPerronLine x - (-(1 : Real) / 2))) :=
    norm_centeredExplicitFormulaTopBoundaryIntegral_le
      hchi x hx hT (fun u hu => (hTopPoint u hu).1)
        (fun u hu => (hTopPoint u hu).2)
  have hBottomBound :
      norm (centeredExplicitFormulaBottomBoundaryIntegral chi x
        ((1 : Real) / 2) (optimizedPerronLine x) T) <=
          (1 / (2 * Real.pi)) *
            (B * (4 * (x : Real) / abs (-T)) *
              abs ((-(1 : Real) / 2) - optimizedPerronLine x)) :=
    norm_centeredExplicitFormulaBottomBoundaryIntegral_le
      hchi x hx hT (fun u hu => (hBottomPoint u hu).1)
        (fun u hu => (hBottomPoint u hu).2)
  exact And.intro hTopBound hBottomBound
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
class SelectedHeightBound : Prop where
  bound :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall T : Real, 2 <= T ->
              exists Tprime : Real, And (T <= Tprime)
                (And (Tprime <= T + 1)
                  (And
                    (forall {s : Complex},
                      s.im = Tprime ->
                      -(1 : Real) / 2 <= s.re ->
                      s.re <= 2 ->
                        And (Ne (chi.LFunction s) 0)
                          (norm (logDeriv chi.LFunction s) <=
                            C * (zeroHeightLogScale N T) ^ 2))
                    (forall {s : Complex},
                      s.im = -Tprime ->
                      -(1 : Real) / 2 <= s.re ->
                      s.re <= 2 ->
                        And (Ne (chi.LFunction s) 0)
                          (norm (logDeriv chi.LFunction s) <=
                            C * (zeroHeightLogScale N T) ^ 2)))))
section
variable [h2Height : BombieriVinogradov.SiegelWalfisz.SelectedHeightBound]
include h2Height
theorem exists_goodTwoSidedHeight_logDeriv_LFunction_le_sq :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall T : Real, 2 <= T ->
              exists Tprime : Real, And (T <= Tprime)
                (And (Tprime <= T + 1)
                  (And
                    (forall {s : Complex},
                      s.im = Tprime ->
                      -(1 : Real) / 2 <= s.re ->
                      s.re <= 2 ->
                        And (Ne (chi.LFunction s) 0)
                          (norm (logDeriv chi.LFunction s) <=
                            C * (zeroHeightLogScale N T) ^ 2))
                    (forall {s : Complex},
                      s.im = -Tprime ->
                      -(1 : Real) / 2 <= s.re ->
                      s.re <= 2 ->
                        And (Ne (chi.LFunction s) 0)
                          (norm (logDeriv chi.LFunction s) <=
                            C * (zeroHeightLogScale N T) ^ 2))))) := h2Height.bound
end
end BombieriVinogradov.SiegelWalfisz
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Height : BombieriVinogradov.SiegelWalfisz.SelectedHeightBound]
include h2Height
theorem exists_selectedHeightContourData :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall x : Nat, 2 < x ->
              forall T : Real, 2 <= T ->
                forall c0 : Real, forall exceptional : Option Complex,
                  IsExceptionalZeroChoice c0 chi exceptional ->
                    Nonempty
                      (SelectedHeightContourData chi x T C exceptional)) := by
  choose C hCPos hGood using
    exists_goodTwoSidedHeight_logDeriv_LFunction_le_sq
  refine Exists.intro C (And.intro hCPos ?_)
  intro N inst hN chi hchi hPrimitive x hx T hT c0 exceptional hChoice
  choose Tprime hTprimeLower hTprimeUpper hTop hBottom using
    hGood hN hchi hPrimitive T hT
  have hTprimePos : 0 < Tprime := by
    linarith
  have hIdentity :=
    centeredExplicitFormulaVerticalIntegral_eq_decomposed_optimized
      hchi hPrimitive hx hTprimePos c0 exceptional hChoice
        (fun hs hLower hUpper => (hTop hs hLower hUpper).1)
        (fun hs hLower hUpper => (hBottom hs hLower hUpper).1)
  have hBounds :=
    centeredHorizontalBoundary_bounds_of_LFunction_data
      hchi hx hTprimePos hTop hBottom
  exact Nonempty.intro {
    height := Tprime
    height_lower := hTprimeLower
    height_upper := hTprimeUpper
    contour_identity := hIdentity
    top_bound := hBounds.1
    bottom_bound := hBounds.2
  }
end
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
class VerticalPerronEstimate : Prop where
  bound :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall chi : DirichletCharacter Complex N,
          forall {x : Nat}, 2 < x ->
            forall {T Tprime : Real}, 2 <= T -> T <= x ->
              T <= Tprime ->
                norm
                    (centeredExplicitFormulaVerticalIntegral chi x
                        (optimizedPerronLine x) Tprime -
                      characterChebyshevHalfSum x chi) <=
                  C * ((x : Real) / T *
                    (Real.log ((N * x : Nat) : Real)) ^ 2))
section
variable [h2Perron : BombieriVinogradov.SiegelWalfisz.VerticalPerronEstimate]
include h2Perron
theorem exists_norm_centeredVerticalIntegral_sub_halfSum_le_sourceScale :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall chi : DirichletCharacter Complex N,
          forall {x : Nat}, 2 < x ->
            forall {T Tprime : Real}, 2 <= T -> T <= x ->
              T <= Tprime ->
                norm
                    (centeredExplicitFormulaVerticalIntegral chi x
                        (optimizedPerronLine x) Tprime -
                      characterChebyshevHalfSum x chi) <=
                  C * ((x : Real) / T *
                    (Real.log ((N * x : Nat) : Real)) ^ 2)) := h2Perron.bound
end
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Height : BombieriVinogradov.SiegelWalfisz.SelectedHeightBound]
variable [h2Perron : BombieriVinogradov.SiegelWalfisz.VerticalPerronEstimate]
include h2Height h2Perron
theorem exists_selectedHeightResidualData_sourceScale :
    exists CHeight CResidual : Real,
      And (0 < CHeight) (And (0 < CResidual)
        (forall {N : Nat} [NeZero N], 3 <= N ->
          forall {chi : DirichletCharacter Complex N},
            Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
              forall {x : Nat}, 2 < x ->
                forall {T : Real}, 2 <= T -> T <= x ->
                  forall {c0 : Real} {exceptional : Option Complex},
                    IsExceptionalZeroChoice c0 chi exceptional ->
                      Nonempty
                        (SelectedHeightResidualData chi x T
                          CHeight CResidual exceptional))) := by
  choose CHeight hCHeightPos hData using
    exists_selectedHeightContourData
  choose CLeft hCLeftPos hBoundary using
    exists_norm_selectedHeight_boundary_sum_le_sourceScale
  choose CPerron hCPerronPos hPerron using
    exists_norm_centeredVerticalIntegral_sub_halfSum_le_sourceScale
  let CResidual : Real :=
    CPerron +
      ((108 / Real.pi) * CHeight +
        (6 / Real.pi) * (1 + CLeft))
  have hCResidualPos : 0 < CResidual := by
    dsimp [CResidual]
    positivity
  refine Exists.intro CHeight
    (Exists.intro CResidual
      (And.intro hCHeightPos (And.intro hCResidualPos ?_)))
  intro N inst hN chi hchi hPrimitive x hx
    T hT hTx c0 exceptional hChoice
  let data : SelectedHeightContourData chi x T CHeight exceptional :=
    Classical.choice
      (hData hN hchi hPrimitive x hx T hT c0 exceptional hChoice)
  have hPerronData :=
    hPerron hN chi hx hT hTx data.height_lower
  have hBoundaryData :=
    hBoundary hN hchi hPrimitive hx hCHeightPos.le
      hT hTx data
  have hCombined :=
    norm_centeredFormulaResidual_le data hPerronData hBoundaryData
  refine Nonempty.intro {
    contour := data
    residual_bound := ?_
  }
  simpa [CResidual, add_mul] using hCombined
end
end BombieriVinogradov.SiegelWalfisz
end
end

open Finset Real BombieriVinogradov.SiegelWalfisz
open scoped Classical Interval

private theorem identifyRetained {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (t : ℝ) (e : Option ℂ) (S : Finset (SymmetricCompletedZeroIndex χ))
    (h : ∀ p, p∈S ↔ let z := p.1.1; (0<z.re ∧ z.re<1 ∧ abs z.im<t) ∧
       match e with | none => True | some b => z≠b ∧ z≠1-b) :
    S = retainedCriticalZeroIndices χ t e := by
  ext p
  simpa only [mem_retainedCriticalZeroIndices_iff, mem_criticalStripZeroTruncation_iff,
    Complex.Hadamard.divisorZeroIndex₀_val, IsRetainedZero] using h p

private theorem sumCentered {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x : ℕ) (t : ℝ) (e : Option ℂ) : centeredTruncatedCriticalZeroSum χ x t e =
      ∑ p ∈ retainedCriticalZeroIndices χ t e, ((x:ℂ)^p.1.1-1)/p.1.1 := by
  unfold centeredTruncatedCriticalZeroSum
  simp only [truncatedCriticalZeroSum_eq_sum_retainedCriticalZeroIndices,
    ← sum_sub_distrib, Complex.Hadamard.divisorZeroIndex₀_val, Nat.cast_one,
    Complex.one_cpow, sub_div]

private theorem removeCenteredTerms {q x : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : 3≤q) (hχ : χ≠1) (hPrim : DirichletCharacter.IsPrimitive χ) (hx : 2<x)
    {t : ℝ} (ht : 2≤t) (htx : t≤x) {C : ℝ} {S W : ℂ}
    (hBound : ‖characterChebyshevHalfSum x χ
      +(lFunctionOriginMultiplicity χ:ℂ)*Complex.log x+S-W‖ ≤ C*((x:ℝ)/t*(log ((q*x:ℕ):ℝ))^2)) :
    ‖characterChebyshevSum x χ+S-W‖ ≤ (C+2)*((x:ℝ)/t*(log ((q*x:ℕ):ℝ))^2) := by
  let half := (1/2:ℂ)*twistedMangoldtSequence χ x
  let origin := (lFunctionOriginMultiplicity χ:ℂ)*Complex.log x
  have hHalf := norm_half_mul_twistedMangoldtSequence_le_sourceScale χ hq hx ht htx
  have hOrigin := norm_originMultiplicity_mul_log_le_sourceScale hχ hPrim hq hx ht htx
  have eq : characterChebyshevSum x χ+S-W =
      (characterChebyshevHalfSum x χ+origin+S-W)+half-origin := by
    rw [characterChebyshevHalfSum_eq_characterChebyshevSum_sub χ (by omega)]
    simp only [half]
    ring
  rw [eq]
  calc
    _ ≤ ‖characterChebyshevHalfSum x χ+origin+S-W‖+‖half‖+‖origin‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      simpa only [add_mul,two_mul,add_assoc] using add_le_add (add_le_add hBound hHalf) hOrigin

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H3_R1.H3 := by
  dsimp only [OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H3_R1.H3]
  intro hHeight hPerron
  letI : SelectedHeightBound := ⟨by
    obtain ⟨C,hC,h⟩ := hHeight
    refine ⟨C,hC,?_⟩
    intro q inst hq χ hχ hPrim t ht
    obtain ⟨u,htu,hu,hU⟩ := h ⟨hq,hχ,hPrim⟩ t ht
    have hu0 : 0≤u := by linarith
    refine ⟨u,htu,hu,?_,?_⟩
    · intro s hs hleft hright
      exact hU s (by rw [hs,abs_of_nonneg hu0]) hleft hright
    · intro s hs hleft hright
      exact hU s (by rw [hs,abs_neg,abs_of_nonneg hu0]) hleft hright⟩
  letI : VerticalPerronEstimate := ⟨hPerron⟩
  obtain ⟨CHeight,C,hHeightPos,hC,h⟩ := BombieriVinogradov.SiegelWalfisz.exists_selectedHeightResidualData_sourceScale
  refine ⟨C+2,by linarith,?_⟩
  intro q inst χ hχ x hx t ht htx c e hE
  have hChoice : IsExceptionalZeroChoice c χ e := by
    cases e with
    | none => exact hE
    | some b => exact hE.1
  obtain ⟨data⟩ := h hχ.1 hχ.2.1 hχ.2.2 hx ht htx hChoice
  refine ⟨data.contour.height,data.contour.height_lower,data.contour.height_upper,?_⟩
  intro S hS
  rw [identifyRetained data.contour.height e S hS]
  have hBound := removeCenteredTerms hχ.1 hχ.2.1 hχ.2.2 hx ht htx data.residual_bound
  rw [sumCentered] at hBound
  cases e with
  | none =>
    rw [centeredExceptionalResidueSum_none] at hBound
    exact hBound
  | some b =>
    rw [centeredExceptionalResidueSum_some hχ.2.1 hχ.2.2 hE.2.1 (by omega : 0<x)
      hE.1 hE.2.2.1 hE.2.2.2] at hBound
    exact hBound

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
