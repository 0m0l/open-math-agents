import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Conditional zero-free estimates for complex Dirichlet L-functions. -/
-- Credit: @ZJU-LAPUTA
-- Adapted Apache-2.0 Lean material from Bombieri-Vinogradov in Lean 0.1.4,
-- PrimeNumberTheoremAnd, and Robin1984. The common inputs are explicit premises.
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
open scoped BigOperators
namespace Real
lemma pow_div_one_sub_le_two_mul {r : ℝ} (hr : 0 ≤ r) (hrhalf : r ≤ 1 / 2) (m : ℕ) :
    r ^ (m + 1) / (1 - r) ≤ 2 * r ^ (m + 1) := by
  have hpow : 0 ≤ r ^ (m + 1) := pow_nonneg hr _
  have hhalf' : (1 / 2 : ℝ) ≤ 1 - r := by linarith
  calc
    r ^ (m + 1) / (1 - r) ≤ r ^ (m + 1) / (1 / 2 : ℝ) := by
      exact div_le_div_of_nonneg_left hpow (by positivity) hhalf'
    _ = 2 * r ^ (m + 1) := by ring
end Real
namespace Complex
open scoped BigOperators in
lemma neg_log_one_sub_eq_tsum {z : ℂ} (hz : ‖z‖ < 1) :
    -log (1 - z) = ∑' n : ℕ, z ^ (n + 1) / (n + 1) := by
  have h := hasSum_taylorSeries_neg_log hz
  rw [← h.tsum_eq, h.summable.tsum_eq_zero_add]
  simp only [pow_zero, Nat.cast_zero, div_zero, zero_add, Nat.cast_add, Nat.cast_one]
noncomputable
def partialLogSum (m : ℕ) (z : ℂ) : ℂ :=
  -logTaylor (m + 1) (-z)
@[simp]
lemma partialLogSum_zero (z : ℂ) : partialLogSum 0 z = 0 := by
  simp [partialLogSum, logTaylor_succ, logTaylor_zero]
lemma logTaylor_succ_neg (n : ℕ) (z : ℂ) :
    logTaylor (n + 1) (-z) = logTaylor n (-z) - z ^ n / n := by
  rw [logTaylor_succ, Pi.add_apply]
  have hsign : (-1 : ℂ) ^ (n + 1) * (-z) ^ n = -z ^ n := by
    have hzpow : (-z) ^ n = (((-1 : ℂ) * z) ^ n) := by simp
    rw [hzpow, mul_pow, ← mul_assoc, ← pow_add]
    have hpow : (-1 : ℂ) ^ (n + 1 + n) = (-1 : ℂ) := by
      rw [show n + 1 + n = 2 * n + 1 by omega, pow_add, pow_mul]
      norm_num
    rw [hpow]
    ring
  rw [show (-1 : ℂ) ^ (n + 1) * (-z) ^ n / n = -(z ^ n / n) by
    rw [hsign]
    ring]
  abel
lemma logTaylor_neg_eq_neg_sum (m : ℕ) (z : ℂ) :
    logTaylor (m + 1) (-z) = -∑ k ∈ Finset.range m, z ^ (k + 1) / (k + 1) := by
  induction m with
  | zero =>
      simp [logTaylor_succ, logTaylor_zero]
  | succ m hm =>
      rw [logTaylor_succ_neg, hm, Finset.sum_range_succ]
      have hcast : ((m + 1 : ℕ) : ℂ) = (1 + (m : ℂ)) := by
        simp [Nat.cast_add, Nat.cast_one, add_comm]
      rw [hcast]
      ring_nf
lemma partialLogSum_eq_sum (m : ℕ) (z : ℂ) :
    partialLogSum m z = ∑ k ∈ Finset.range m, z ^ (k + 1) / (k + 1) := by
  simpa [partialLogSum] using congrArg Neg.neg (logTaylor_neg_eq_neg_sum m z)
lemma hasDerivAt_partialLogSum (m : ℕ) (z : ℂ) :
    HasDerivAt (partialLogSum m) (∑ j ∈ Finset.range m, z ^ j) z := by
  cases m with
  | zero =>
      have hzero : partialLogSum 0 = fun _ : ℂ ↦ (0 : ℂ) := by
        funext w
        exact partialLogSum_zero w
      simpa [hzero] using (hasDerivAt_const z (c := (0 : ℂ)))
  | succ m =>
      have hsum :
          (∑ j ∈ Finset.range (m + 1), z ^ j) =
            ∑ j ∈ Finset.range (m + 1), (-1) ^ j * (-z) ^ j := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        symm
        calc
          (-1 : ℂ) ^ j * (-z) ^ j = (-1 : ℂ) ^ j * (((-1 : ℂ) * z) ^ j) := by simp
          _ = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * z ^ j := by rw [mul_pow]; ring
          _ = z ^ j := by
                rw [← pow_add, show j + j = 2 * j by omega, pow_mul]
                norm_num
      rw [hsum]
      simpa [partialLogSum] using!
        (((hasDerivAt_logTaylor (m + 1) (-z)).comp z (hasDerivAt_neg z)).neg)
lemma differentiable_partialLogSum (m : ℕ) :
    Differentiable ℂ (fun z : ℂ => partialLogSum m z) := by
  intro z
  exact (hasDerivAt_partialLogSum m z).differentiableAt
noncomputable
def logTail (m : ℕ) (z : ℂ) : ℂ :=
  ∑' k, z ^ (m + 1 + k) / (m + 1 + k)
lemma summable_logTail {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    Summable (fun k => z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)) := by
  have h_geom : Summable (fun k : ℕ => ‖z‖ ^ k) :=
    summable_geometric_of_lt_one (norm_nonneg z) hz
  refine Summable.of_norm_bounded (g := fun k => ‖z‖ ^ k) h_geom ?_
  intro k
  rw [norm_div, norm_pow]
  have h1 : (1 : ℝ) ≤ (m + 1 + k : ℝ) := by
    have : (0 : ℝ) ≤ (m + k : ℝ) := by positivity
    nlinarith
  have hnorm : ‖(↑m + 1 + ↑k : ℂ)‖ = (m + 1 + k : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
      (Complex.norm_natCast (m + 1 + k))
  rw [hnorm]
  calc
    ‖z‖ ^ (m + 1 + k) / (m + 1 + k : ℝ) ≤ ‖z‖ ^ (m + 1 + k) := by
      exact div_le_self (pow_nonneg (norm_nonneg z) _) h1
    _ = ‖z‖ ^ (m + 1) * ‖z‖ ^ k := by rw [pow_add]
    _ ≤ 1 * ‖z‖ ^ k := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg z) k)
          exact pow_le_one₀ (norm_nonneg z) (le_of_lt hz)
    _ = ‖z‖ ^ k := one_mul _
lemma norm_logTail_le {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    ‖logTail m z‖ ≤ ‖z‖ ^ (m + 1) / (1 - ‖z‖) := by
  dsimp only [logTail]
  have h_rhs_summable : Summable (fun k => ‖z‖ ^ (m + 1 + k)) := by
    simpa [pow_add] using
      (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (‖z‖ ^ (m + 1))
  have h_norm_summable : Summable (fun k => ‖z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ h_rhs_summable
    intro k
    rw [norm_div, norm_pow]
    have hnorm : ‖(↑m + 1 + ↑k : ℂ)‖ = (m + 1 + k : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
        (Complex.norm_natCast (m + 1 + k))
    rw [hnorm]
    have hm : 1 ≤ (m + 1 + k : ℝ) := by
      have : (0 : ℝ) ≤ (m + k : ℝ) := by positivity
      nlinarith
    exact div_le_self (pow_nonneg (norm_nonneg z) _) hm
  calc
    ‖∑' k, z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)‖
        ≤ ∑' k, ‖z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)‖ :=
          norm_tsum_le_tsum_norm h_norm_summable
    _ ≤ ∑' k, ‖z‖ ^ (m + 1 + k) := by
          refine h_norm_summable.tsum_le_tsum ?_ h_rhs_summable
          intro k
          rw [norm_div, norm_pow]
          have hm : 1 ≤ (m + 1 + k : ℝ) := by
            have : (0 : ℝ) ≤ (m + k : ℝ) := by positivity
            nlinarith
          have hnorm : ‖(↑m + 1 + ↑k : ℂ)‖ = (m + 1 + k : ℝ) := by
            simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
              (Complex.norm_natCast (m + 1 + k))
          rw [hnorm]
          exact div_le_self (pow_nonneg (norm_nonneg z) _) hm
    _ = ‖z‖ ^ (m + 1) / (1 - ‖z‖) := by
          have h_eq :
              (fun k => ‖z‖ ^ (m + 1 + k)) = fun k => ‖z‖ ^ (m + 1) * ‖z‖ ^ k := by
            ext k
            rw [pow_add]
          rw [h_eq, tsum_mul_left]
          have h_geom := hasSum_geometric_of_lt_one (norm_nonneg z) hz
          rw [h_geom.tsum_eq, div_eq_mul_inv]
lemma norm_logTail_le_two_mul_norm_pow {z : ℂ} (hz : ‖z‖ < 1) (hzhalf : ‖z‖ ≤ 1 / 2) (m : ℕ) :
    ‖logTail m z‖ ≤ 2 * ‖z‖ ^ (m + 1) :=
  (norm_logTail_le hz m).trans (Real.pow_div_one_sub_le_two_mul (norm_nonneg z) hzhalf m)
lemma neg_log_one_sub_eq_partialLogSum_add_logTail {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    -log (1 - z) = partialLogSum m z + logTail m z := by
  let f : ℕ → ℂ := fun k ↦ z ^ (k + 1) / ((k : ℂ) + 1)
  have h_summable : Summable f := by
    simpa [f, Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
      (summable_logTail hz 0)
  have h_decomp := h_summable.sum_add_tsum_nat_add m
  rw [neg_log_one_sub_eq_tsum hz, partialLogSum_eq_sum, ← h_decomp]
  congr 1
  dsimp only [logTail]
  refine tsum_congr fun k ↦ ?_
  simp only [f, Nat.cast_add]
  ring_nf
end Complex
end
end
section
section
noncomputable section
open scoped BigOperators
open Set
namespace Complex
def weierstrassFactor (m : ℕ) (z : ℂ) : ℂ :=
  (1 - z) * exp (partialLogSum m z)
@[simp]
lemma weierstrassFactor_at_one (m : ℕ) : weierstrassFactor m 1 = 0 := by
  simp [weierstrassFactor]
lemma differentiable_weierstrassFactor (m : ℕ) :
    Differentiable ℂ (fun z : ℂ => weierstrassFactor m z) := by
  simpa [weierstrassFactor] using!
    ((differentiable_const (c := (1 : ℂ))).sub differentiable_id).mul
      (differentiable_exp.comp (differentiable_partialLogSum m))
lemma weierstrassFactor_eq_exp_neg_tail (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (hz1 : z ≠ 1) :
    weierstrassFactor m z = exp (-logTail m z) := by
  unfold weierstrassFactor
  have hz_ne_1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  rw [← exp_log hz_ne_1, ← Complex.exp_add]
  have hsum : log (1 - z) + partialLogSum m z = -logTail m z := by
    have hdecomp := neg_log_one_sub_eq_partialLogSum_add_logTail hz m
    calc
      log (1 - z) + partialLogSum m z
          = log (1 - z) + (partialLogSum m z + logTail m z) - logTail m z := by ring
      _ = log (1 - z) + (-log (1 - z)) - logTail m z := by rw [hdecomp]
      _ = -logTail m z := by ring
  simp [hsum]
theorem weierstrassFactor_sub_one_pow_bound {m : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖weierstrassFactor m z - 1‖ ≤ 4 * ‖z‖ ^ (m + 1) := by
  by_cases hm : m = 0
  · subst hm
    have hmain : ‖(1 - z) - 1‖ ≤ 4 * ‖z‖ ^ 1 := by
      have h : (1 - z) - 1 = -z := by ring
      calc
        ‖(1 - z) - 1‖ = ‖-z‖ := by simp [h]
        _ = ‖z‖ := norm_neg z
        _ = ‖z‖ ^ 1 := by simp
        _ ≤ 4 * ‖z‖ ^ 1 := by nlinarith [pow_nonneg (norm_nonneg z) 1]
    simpa [weierstrassFactor] using hmain
  · have hz_lt : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
    by_cases hz1 : z = 1
    · exfalso; rw [hz1] at hz; norm_num at hz
    have h_eq : weierstrassFactor m z = exp (-logTail m z) :=
      weierstrassFactor_eq_exp_neg_tail m hz_lt hz1
    rw [h_eq]
    have h_tail_bound := norm_logTail_le_two_mul_norm_pow hz_lt hz m
    have hw_le_one : ‖-logTail m z‖ ≤ 1 := by
      simp only [norm_neg]
      have : ‖logTail m z‖ ≤ 1 := by
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
        have h2 : 2 ≤ m + 1 := by
          exact Nat.succ_le_succ (Nat.succ_le_iff.2 hm_pos)
        have hpow : (‖z‖ ^ (m + 1)) ≤ (‖z‖ ^ 2) := by
          have hz1' : ‖z‖ ≤ 1 := by nlinarith [hz]
          have hz0' : 0 ≤ ‖z‖ := norm_nonneg z
          exact pow_le_pow_of_le_one hz0' hz1' h2
        have hmul : 2 * ‖z‖ ^ (m + 1) ≤ 2 * ‖z‖ ^ 2 := by gcongr
        have hsq : 2 * ‖z‖ ^ 2 ≤ 1 := by
          have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
          have hz_sq : ‖z‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hz0 hz 2
          nlinarith
        exact (h_tail_bound.trans hmul).trans hsq
      linarith
    have h_exp_sub_one : ‖exp (-logTail m z) - 1‖ ≤ 2 * ‖-logTail m z‖ :=
      Complex.norm_exp_sub_one_le hw_le_one
    simp only [norm_neg] at h_exp_sub_one
    calc
      ‖exp (-logTail m z) - 1‖ ≤ 2 * ‖logTail m z‖ := h_exp_sub_one
      _ ≤ 2 * (2 * ‖z‖ ^ (m + 1)) := by gcongr
      _ = 4 * ‖z‖ ^ (m + 1) := by ring
end Complex
end
end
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
noncomputable def divisorCanonicalProduct (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ) (z : ℂ) : ℂ :=
  ∏' p : divisorZeroIndex₀ f U, weierstrassFactor m (z / divisorZeroIndex₀_val p)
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
lemma norm_div_le_half_of_norm_le_of_two_mul_lt {z a : ℂ} {R : ℝ}
    (hR : 0 < R) (hz : ‖z‖ ≤ R) (ha : (2 * R : ℝ) < ‖a‖) :
    ‖z / a‖ ≤ (1 / 2 : ℝ) := by
  have h2R_pos : 0 < (2 * R : ℝ) := by nlinarith [hR]
  have hinv : ‖a‖⁻¹ < (2 * R)⁻¹ := by
    simpa [one_div] using one_div_lt_one_div_of_lt h2R_pos ha
  have hmul_le : ‖z‖ * ‖a‖⁻¹ ≤ R * ‖a‖⁻¹ :=
    mul_le_mul_of_nonneg_right hz (inv_nonneg.2 (norm_nonneg a))
  have hmul_lt : R * ‖a‖⁻¹ < R * (2 * R)⁻¹ :=
    mul_lt_mul_of_pos_left hinv hR
  have hRhalf : R * (2 * R)⁻¹ = (1 / 2 : ℝ) := by
    have hRne : (R : ℝ) ≠ 0 := hR.ne'
    rw [show R * (2 * R)⁻¹ = R / (2 * R) by simp [div_eq_mul_inv]]
    field_simp [hRne]
  have hnorm : ‖z / a‖ = ‖z‖ * ‖a‖⁻¹ := by
    simp [div_eq_mul_inv]
  exact le_of_lt <| by
    calc
      ‖z / a‖ = ‖z‖ * ‖a‖⁻¹ := hnorm
      _ ≤ R * ‖a‖⁻¹ := hmul_le
      _ < R * (2 * R)⁻¹ := hmul_lt
      _ = (1 / 2 : ℝ) := hRhalf
theorem summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq
    {f : ℂ → ℂ} {z : ℂ}
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)))
    (hz : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), z ≠ divisorZeroIndex₀_val p) :
    Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) := by
  let R : ℝ := max ‖z‖ 1
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hzle : ‖z‖ ≤ R := le_max_left _ _
  let u : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p => (2 * R) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ))
  have hu : Summable u := h_sum.mul_left (2 * R)
  refine hu.of_norm_bounded_eventually ?_
  have h_big :
      ∀ᶠ p : divisorZeroIndex₀ f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖divisorZeroIndex₀_val p‖ := by
    have hfin :
        ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤
          2 * R} : Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact divisorZeroIndex₀_norm_le_finite
        (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := hfin.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖divisorZeroIndex₀_val p‖ ≤ 2 * R := by simpa using hp
    exact lt_of_not_ge this
  filter_upwards [h_big] with p hp
  let a : ℂ := divisorZeroIndex₀_val p
  have ha0 : a ≠ 0 := divisorZeroIndex₀_val_ne_zero p
  have hza0 : z - a ≠ 0 := sub_ne_zero.mpr (hz p)
  have hterm : 1 / (z - a) + 1 / a = z / (a * (z - a)) := by
    field_simp [ha0, hza0]
    ring
  have htri : ‖a‖ ≤ ‖z‖ + ‖z - a‖ := by
    have hraw : ‖a‖ ≤ ‖z‖ + ‖a - z‖ := by
      have h := norm_add_le z (a - z)
      simpa [a, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h
    simpa [norm_sub_rev] using hraw
  have hza_lower : ‖a‖ / 2 ≤ ‖z - a‖ := by
    nlinarith [htri, hzle, hp]
  have hnorm : ‖1 / (z - a) + 1 / a‖ ≤ (2 * R) * (‖a‖⁻¹ ^ (2 : ℕ)) := by
    rw [hterm, norm_div, norm_mul]
    have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have hza_norm_pos : 0 < ‖z - a‖ := norm_pos_iff.mpr hza0
    rw [div_eq_mul_inv]
    calc
      ‖z‖ * (‖a‖ * ‖z - a‖)⁻¹
          = ‖z‖ * ‖a‖⁻¹ * ‖z - a‖⁻¹ := by
              field_simp [ha_norm_pos.ne', hza_norm_pos.ne']
      _ ≤ R * ‖a‖⁻¹ * ‖z - a‖⁻¹ := by
              gcongr
      _ ≤ R * ‖a‖⁻¹ * (2 * ‖a‖⁻¹) := by
              gcongr
              have hhalf_pos : 0 < ‖a‖ / 2 := by positivity
              have hinv : ‖z - a‖⁻¹ ≤ (‖a‖ / 2)⁻¹ := by
                simpa [one_div] using one_div_le_one_div_of_le hhalf_pos hza_lower
              have hhalf_inv : (‖a‖ / 2)⁻¹ = 2 * ‖a‖⁻¹ := by field_simp [ha_norm_pos.ne']
              simpa [hhalf_inv] using hinv
      _ = (2 * R) * (‖a‖⁻¹ ^ (2 : ℕ)) := by ring
  simpa [u, a] using hnorm
theorem hasProdUniformlyOn_divisorCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ) {K : Set ℂ} (hK : IsCompact K)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    HasProdUniformlyOn
      (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
        weierstrassFactor m (z / divisorZeroIndex₀_val p))
      (divisorCanonicalProduct m f (Set.univ : Set ℂ)) K := by
  rcases (isBounded_iff_forall_norm_le.1 hK.isBounded) with ⟨R0, hR0⟩
  set R : ℝ := max R0 1
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hnormK : ∀ z ∈ K, ‖z‖ ≤ R := fun z hzK => le_trans (hR0 z hzK) (le_max_left _ _)
  let g : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ :=
    fun p z => weierstrassFactor m (z / divisorZeroIndex₀_val p) - 1
  let u : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p => (4 * R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))
  have hu : Summable u := h_sum.mul_left (4 * R ^ (m + 1))
  have h_big :
      ∀ᶠ p : divisorZeroIndex₀ f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖divisorZeroIndex₀_val p‖ := by
    have hfin :
        ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ 2 * R} :
            Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := hfin.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖divisorZeroIndex₀_val p‖ ≤ 2 * R := by simpa using hp
    exact lt_of_not_ge this
  have hBound :
      ∀ᶠ p in Filter.cofinite, ∀ z ∈ K, ‖g p z‖ ≤ u p := by
    filter_upwards [h_big] with p hp z hzK
    have hzle : ‖z‖ ≤ R := hnormK z hzK
    have hz_div : ‖z / divisorZeroIndex₀_val p‖ ≤ (1 / 2 : ℝ) := by
      exact norm_div_le_half_of_norm_le_of_two_mul_lt hRpos hzle hp
    have hE :
        ‖weierstrassFactor m (z / divisorZeroIndex₀_val p) - 1‖ ≤
          4 * ‖z / divisorZeroIndex₀_val p‖ ^ (m + 1) :=
      weierstrassFactor_sub_one_pow_bound (m := m) (z := z / divisorZeroIndex₀_val p) hz_div
    have hz_pow :
        ‖z / divisorZeroIndex₀_val p‖ ^ (m + 1) ≤
          (R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
      have : ‖z / divisorZeroIndex₀_val p‖ = ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := by
        simp [div_eq_mul_inv]
      rw [this]
      have : (‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹) ^ (m + 1) =
          ‖z‖ ^ (m + 1) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
        simp [mul_pow]
      rw [this]
      have hzle_pow : ‖z‖ ^ (m + 1) ≤ R ^ (m + 1) :=
        pow_le_pow_left₀ (norm_nonneg z) hzle (m + 1)
      gcongr
    dsimp [g, u]
    nlinarith [hE, hz_pow]
  have hcts : ∀ p, ContinuousOn (g p) K := by
    intro p
    have hcontE : Continuous (fun z : ℂ => weierstrassFactor m z) :=
      (differentiable_weierstrassFactor m).continuous
    have hdiv : Continuous fun z : ℂ => z / divisorZeroIndex₀_val p := by
      simpa [div_eq_mul_inv] using! (continuous_id.mul continuous_const)
    have hcont : Continuous fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p) :=
      hcontE.comp hdiv
    simpa only [g] using hcont.continuousOn.fun_sub continuous_const.continuousOn
  have hprod :
      HasProdUniformlyOn (fun p z ↦ 1 + g p z) (fun z ↦ ∏' p, (1 + g p z)) K := by
    simpa using
      Summable.hasProdUniformlyOn_one_add (f := g) (u := u) (K := K) hK hu hBound hcts
  simpa [g, divisorCanonicalProduct, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    using! hprod
theorem hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    HasProdLocallyUniformlyOn
      (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
        weierstrassFactor m (z / divisorZeroIndex₀_val p))
      (divisorCanonicalProduct m f (Set.univ : Set ℂ))
      (Set.univ : Set ℂ) := by
  refine hasProdLocallyUniformlyOn_of_forall_compact
      (f := fun p z => weierstrassFactor m (z / divisorZeroIndex₀_val p))
      (g := divisorCanonicalProduct m f (Set.univ : Set ℂ))
      (s := (Set.univ : Set ℂ)) isOpen_univ ?_
  intro K hKU hK
  simpa using
    (hasProdUniformlyOn_divisorCanonicalProduct_univ (m := m) (f := f) (K := K) hK h_sum)
end Complex.Hadamard
end
end
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.SiegelWalfisz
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
@[simp]
theorem mem_retainedCriticalZeroIndices_iff
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T : Real} {exceptional : Option Complex}
    {p : SymmetricCompletedZeroIndex chi} :
    p ∈ retainedCriticalZeroIndices chi T exceptional ↔
      p ∈ criticalStripZeroTruncation chi T ∧
        IsRetainedZero exceptional (Complex.Hadamard.divisorZeroIndex₀_val p) := by
  simp [retainedCriticalZeroIndices]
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
open Finset
namespace BombieriVinogradov
theorem sum_character_range_modulus_eq_zero {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) :
    ∑ n ∈ range N, chi n = 0 := by
  calc
    ∑ n ∈ range N, chi n = ∑ a : ZMod N, chi a := by
      refine Finset.sum_bij (s := range N) (t := univ)
        (f := fun n : ℕ => chi n) (g := fun a : ZMod N => chi a)
        (fun n _hn => (n : ZMod N)) ?_ ?_ ?_ ?_
      · intro n hn
        simp
      · intro a ha b hb hab
        have hval := congrArg ZMod.val hab
        simpa [ZMod.val_natCast_of_lt (mem_range.mp ha),
          ZMod.val_natCast_of_lt (mem_range.mp hb)] using hval
      · intro a ha
        exact ⟨a.val, mem_range.mpr a.val_lt, a.natCast_zmod_val⟩
      · intro n hn
        rfl
    _ = 0 := chi.sum_eq_zero_of_ne_one hchi
end BombieriVinogradov
end
section
open Finset
namespace BombieriVinogradov
theorem sum_character_range_eq_sum_mod {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) (n : ℕ) :
    ∑ k ∈ range n, chi k = ∑ k ∈ range (n % N), chi k := by
  have hfull : ∀ q : ℕ, ∑ k ∈ range (q * N), chi k = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
        simpa using sum_character_range_modulus_eq_zero chi hchi
  have hn : n = (n / N) * N + n % N := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod n N).symm
  nth_rewrite 1 [hn]
  rw [Finset.sum_range_add, hfull, zero_add]
  exact Finset.sum_congr rfl fun k _hk => by simp
end BombieriVinogradov
end
section
open Finset MeasureTheory Set
namespace BombieriVinogradov
noncomputable def characterAbelIntegral {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  s * ∫ t in Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : ℂ) ^ (-(s + 1))
end BombieriVinogradov
end
section
open Filter Finset Set
namespace BombieriVinogradov
theorem characterAbelKernel_hasDerivAt {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) {t : Real} (ht : 1 < t) (s : Complex) :
    HasDerivAt
      (fun z : Complex => (∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(z + 1)))
      (-((Real.log t : Real) : Complex) *
        ((∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s + 1)))) s := by
  have htPos : 0 < t := zero_lt_one.trans ht
  have htZero : Not ((t : Complex) = 0) :=
    Complex.ofReal_ne_zero.mpr htPos.ne'
  have hExponent : HasDerivAt (fun z : Complex => -(z + 1)) (-1) s := by
    have hRaw := ((hasDerivAt_id' s).add_const 1).neg
    exact hRaw.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hPower := hExponent.const_cpow (Or.inl htZero)
  have hProduct := hPower.const_smul (∑ k ∈ Icc 1 ⌊t⌋₊, chi k)
  convert hProduct using 1 <;> try rfl
  rw [Complex.ofReal_log htPos.le]
  ring
end BombieriVinogradov
end
section
open Finset
namespace BombieriVinogradov
theorem norm_sum_character_Icc_le_modulus {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) (n : ℕ) :
    ‖(∑ k ∈ Icc 1 n, chi k)‖ ≤ (N : ℝ) := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hchi (Subsingleton.elim _ _)
  have hzero : chi 0 = 0 := chi.map_zero' hN
  have hIcc : (∑ k ∈ Icc 1 n, chi k) = ∑ k ∈ range (n + 1), chi k := by
    rw [Nat.range_succ_eq_Icc_zero]
    symm
    rw [← insert_Icc_add_one_left_eq_Icc n.zero_le, sum_insert (by simp)]
    simp [hzero]
  have hRange (m : ℕ) : ‖(∑ k ∈ range m, chi k)‖ ≤ (N : ℝ) := by
    rw [sum_character_range_eq_sum_mod chi hchi]
    calc
      ‖(∑ k ∈ range (m % N), chi k)‖ ≤ ∑ k ∈ range (m % N), ‖chi k‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _k ∈ range (m % N), (1 : ℝ) := by
        exact Finset.sum_le_sum fun k _hk => chi.norm_le_one k
      _ = (m % N : ℕ) := by simp
      _ ≤ (N : ℝ) := by
        exact_mod_cast (Nat.mod_lt m (NeZero.pos N)).le
  rw [hIcc]
  exact hRange (n + 1)
end BombieriVinogradov
end
section
open Finset Set
namespace BombieriVinogradov
theorem norm_characterAbelKernelDerivative_le {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (hchi : chi ≠ 1)
    {s0 z : Complex} (hz : z ∈ Metric.ball s0 (s0.re / 2))
    {t : Real} (ht : 1 < t) :
    ‖-((Real.log t : Real) : Complex) *
        ((∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(z + 1)))‖ ≤
      (N : Real) * (Real.log t * t ^ (-(s0.re / 2 + 1))) := by
  have hDist : ‖z - s0‖ < s0.re / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hReAbs : |z.re - s0.re| ≤ ‖z - s0‖ := by
    simpa using Complex.abs_re_le_norm (z - s0)
  have hReLower : s0.re / 2 < z.re := by
    have hAbsLt : |z.re - s0.re| < s0.re / 2 := lt_of_le_of_lt hReAbs hDist
    linarith [(abs_lt.mp hAbsLt).1]
  have htPos : 0 < t := zero_lt_one.trans ht
  have htOne : 1 ≤ t := ht.le
  have hLogNonneg : 0 ≤ Real.log t := Real.log_nonneg htOne
  have hPower : ‖(t : Complex) ^ (-(z + 1))‖ ≤
      t ^ (-(s0.re / 2 + 1)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos htPos]
    apply Real.rpow_le_rpow_of_exponent_le htOne
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
    linarith
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hLogNonneg, norm_mul]
  calc
    Real.log t *
          (‖∑ k ∈ Icc 1 ⌊t⌋₊, chi k‖ * ‖(t : Complex) ^ (-(z + 1))‖) ≤
        Real.log t * ((N : Real) * t ^ (-(s0.re / 2 + 1))) := by
      gcongr
      exact norm_sum_character_Icc_le_modulus chi hchi ⌊t⌋₊
    _ = (N : Real) * (Real.log t * t ^ (-(s0.re / 2 + 1))) := by ring
end BombieriVinogradov
end
section
open Asymptotics Filter MeasureTheory Set
namespace BombieriVinogradov
theorem integrableOn_log_mul_rpow_neg_add_one {sigma : Real} (hsigma : 0 < sigma) :
    IntegrableOn (fun t : Real => Real.log t * t ^ (-(sigma + 1))) (Ioi 1) := by
  have hsigmaHalf : 0 < sigma / 2 := half_pos hsigma
  have hLog : Real.log =O[atTop] fun t : Real => t ^ (sigma / 2) :=
    (isLittleO_log_rpow_atTop hsigmaHalf).isBigO
  have hPower : (fun t : Real => t ^ (-(sigma + 1))) =O[atTop]
      fun t : Real => t ^ (-(sigma + 1)) :=
    isBigO_refl _ _
  have hMajorant : (fun t : Real => Real.log t * t ^ (-(sigma + 1))) =O[atTop]
      fun t : Real => t ^ (-(sigma / 2 + 1)) := by
    simpa using!
      IsBigO.mul_atTop_rpow_of_isBigO_rpow (sigma / 2) (-(sigma + 1))
        (-(sigma / 2 + 1)) hLog hPower (by linarith)
  have hIntegrable : IntegrableAtFilter (fun t : Real => t ^ (-(sigma / 2 + 1))) atTop := by
    rw [integrableAtFilter_rpow_atTop_iff]
    linarith
  have hContinuous : ContinuousOn
      (fun t : Real => Real.log t * t ^ (-(sigma + 1))) (Ici 1) := by
    intro t ht
    have htPos : 0 < t := zero_lt_one.trans_le ht
    exact ((Real.continuousAt_log htPos.ne').mul
      (Real.continuousAt_rpow_const _ _ (Or.inl htPos.ne'))).continuousWithinAt
  have hIntegrableIci :=
    (hContinuous.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop
      hMajorant hIntegrable
  exact hIntegrableIci.mono_set Ioi_subset_Ici_self
end BombieriVinogradov
end
section
open MeasureTheory Set
namespace BombieriVinogradov
theorem integrableOn_characterAbelDerivativeMajorant {N : Nat} {s0 : Complex}
    (hs0 : 0 < s0.re) :
    IntegrableOn
      (fun t : Real => (N : Real) * (Real.log t * t ^ (-(s0.re / 2 + 1)))) (Ioi 1) := by
  exact (integrableOn_log_mul_rpow_neg_add_one (half_pos hs0)).const_mul (N : Real)
end BombieriVinogradov
end
section
open MeasureTheory Set
namespace BombieriVinogradov
theorem locallyIntegrableOn_ofReal_cpow_neg_add_one (s : Complex) :
    LocallyIntegrableOn (fun t : Real => (t : Complex) ^ (-(s + 1))) (Ici 1) := by
  have hContinuous : ContinuousOn
      (fun t : Real => (t : Complex) ^ (-(s + 1))) (Ici 1) := by
    intro t ht
    exact (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (zero_lt_one.trans_le ht).ne')).continuousWithinAt
  exact hContinuous.locallyIntegrableOn measurableSet_Ici
end BombieriVinogradov
end
section
open Finset MeasureTheory Set
namespace BombieriVinogradov
theorem characterAbelKernel_locallyIntegrableOn {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (s : Complex) :
    LocallyIntegrableOn
      (fun t : Real => (∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s + 1)))
      (Ici 1) := by
  have hLocal := locallyIntegrableOn_mul_sum_Icc (fun n : Nat => chi n)
    (a := 1) (m := 1) zero_le_one (locallyIntegrableOn_ofReal_cpow_neg_add_one s)
  simpa only [mul_comm] using hLocal
end BombieriVinogradov
end
section
open Finset MeasureTheory Set
namespace BombieriVinogradov
theorem characterAbelKernel_aestronglyMeasurable {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (s : Complex) :
    AEStronglyMeasurable
      (fun t : Real => (∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s + 1)))
      (volume.restrict (Ioi 1)) := by
  exact ((characterAbelKernel_locallyIntegrableOn chi s).mono_set
    Ioi_subset_Ici_self).aestronglyMeasurable
end BombieriVinogradov
end
section
open Finset MeasureTheory Set
namespace BombieriVinogradov
theorem characterAbelKernelDerivative_aestronglyMeasurable
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N) (s : Complex) :
    AEStronglyMeasurable
      (fun t : Real => -((Real.log t : Real) : Complex) *
        ((∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s + 1))))
      (volume.restrict (Ioi 1)) := by
  have hRealLogOn : ContinuousOn (fun t : Real => Real.log t) (Ioi 1) := by
    apply Real.continuousOn_log.mono
    intro t ht
    exact Set.mem_compl_singleton_iff.mpr (zero_lt_one.trans ht).ne'
  have hRealLog : AEStronglyMeasurable (fun t : Real => Real.log t)
      (volume.restrict (Ioi 1)) :=
    hRealLogOn.aestronglyMeasurable measurableSet_Ioi
  have hLog : AEStronglyMeasurable
      (fun t : Real => ((Real.log t : Real) : Complex))
      (volume.restrict (Ioi 1)) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hRealLog
  exact hLog.neg.mul (characterAbelKernel_aestronglyMeasurable chi s)
end BombieriVinogradov
end
section
open Asymptotics Filter Finset
namespace BombieriVinogradov
theorem characterPartialSum_isBigO_one {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) :
    (fun n : ℕ => ∑ k ∈ Icc 1 n, chi k) =O[atTop] fun _n : ℕ => (1 : ℝ) := by
  refine IsBigO.of_bound (N : ℝ) (Filter.Eventually.of_forall fun n => ?_)
  simpa using norm_sum_character_Icc_le_modulus chi hchi n
theorem characterPartialSum_isBigO_rpow_zero {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) :
    (fun n : ℕ => ∑ k ∈ Icc 1 n, chi k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
  simpa using characterPartialSum_isBigO_one chi hchi
end BombieriVinogradov
end
section
open Filter MeasureTheory
namespace BombieriVinogradov
theorem integrableAtFilter_rpow_neg_add_one_re {s : ℂ} (hs : 0 < s.re) :
    IntegrableAtFilter (fun t : ℝ => t ^ (-(s + 1).re)) atTop := by
  refine integrableAtFilter_rpow_atTop_iff.mpr ?_
  simp only [Complex.add_re, Complex.one_re]
  linarith
end BombieriVinogradov
end
section
open Asymptotics Filter Finset MeasureTheory Set
namespace BombieriVinogradov
theorem characterAbelKernel_integrableOn {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (hchi : chi ≠ 1)
    {s : Complex} (hs : 0 < s.re) :
    IntegrableOn
      (fun t : Real => (∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s + 1)))
      (Ioi 1) := by
  have hMajorant :
      (fun t : Real => (∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s + 1))) =O[atTop]
        fun t : Real => t ^ (-(s + 1).re) := by
    refine IsBigO.of_bound (N : Real) ?_
    filter_upwards [eventually_gt_atTop (1 : Real)] with t ht
    have htPos : 0 < t := zero_lt_one.trans ht
    have hPowerNonneg : 0 ≤ t ^ (-(s + 1).re) := Real.rpow_nonneg htPos.le _
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htPos,
      Real.norm_of_nonneg hPowerNonneg]
    exact mul_le_mul_of_nonneg_right
      (norm_sum_character_Icc_le_modulus chi hchi ⌊t⌋₊) hPowerNonneg
  have hIntegrableIci :=
    (characterAbelKernel_locallyIntegrableOn chi s).integrableOn_of_isBigO_atTop
      hMajorant (integrableAtFilter_rpow_neg_add_one_re hs)
  exact hIntegrableIci.mono_set Ioi_subset_Ici_self
end BombieriVinogradov
end
section
open Filter Finset MeasureTheory Set Topology
namespace BombieriVinogradov
theorem characterAbelKernelIntegral_hasDerivAt {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (hchi : chi ≠ 1)
    {s0 : Complex} (hs0 : 0 < s0.re) :
    HasDerivAt
      (fun z : Complex => ∫ t in Ioi (1 : Real),
        (∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(z + 1)))
      (∫ t in Ioi (1 : Real), -((Real.log t : Real) : Complex) *
        ((∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s0 + 1)))) s0 := by
  let F : Complex → Real → Complex := fun z t =>
    (∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(z + 1))
  let F' : Complex → Real → Complex := fun z t =>
    -((Real.log t : Real) : Complex) *
      ((∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(z + 1)))
  let bound : Real → Real := fun t =>
    (N : Real) * (Real.log t * t ^ (-(s0.re / 2 + 1)))
  have hNeighborhood : Metric.ball s0 (s0.re / 2) ∈ 𝓝 s0 :=
    Metric.ball_mem_nhds s0 (half_pos hs0)
  have hFMeasurable : ∀ᶠ z in 𝓝 s0,
      AEStronglyMeasurable (F z) (volume.restrict (Ioi (1 : Real))) := by
    exact Eventually.of_forall fun z => characterAbelKernel_aestronglyMeasurable chi z
  have hFIntegrable : Integrable (F s0) (volume.restrict (Ioi (1 : Real))) := by
    exact characterAbelKernel_integrableOn chi hchi hs0
  have hF'DerivativeMeasurable : AEStronglyMeasurable (F' s0)
      (volume.restrict (Ioi (1 : Real))) := by
    exact characterAbelKernelDerivative_aestronglyMeasurable chi s0
  have hBound : ∀ᵐ t ∂volume.restrict (Ioi (1 : Real)),
      ∀ z ∈ Metric.ball s0 (s0.re / 2), ‖F' z t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    exact norm_characterAbelKernelDerivative_le chi hchi hz (mem_Ioi.mp ht)
  have hBoundIntegrable : Integrable bound (volume.restrict (Ioi (1 : Real))) := by
    exact integrableOn_characterAbelDerivativeMajorant (N := N) hs0
  have hDerivative : ∀ᵐ t ∂volume.restrict (Ioi (1 : Real)),
      ∀ z ∈ Metric.ball s0 (s0.re / 2), HasDerivAt (fun w : Complex => F w t) (F' z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z _hz
    exact characterAbelKernel_hasDerivAt chi (mem_Ioi.mp ht) z
  have hMain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := bound) hNeighborhood hFMeasurable
    hFIntegrable hF'DerivativeMeasurable hBound hBoundIntegrable hDerivative
  simpa [F, F', bound] using hMain.2
end BombieriVinogradov
end
section
namespace BombieriVinogradov
theorem characterAbelIntegral_differentiableAt {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (hchi : chi ≠ 1)
    {s : Complex} (hs : 0 < s.re) :
    DifferentiableAt Complex (characterAbelIntegral chi) s := by
  unfold characterAbelIntegral
  exact (hasDerivAt_id' s).differentiableAt.mul
    (characterAbelKernelIntegral_hasDerivAt chi hchi hs).differentiableAt
end BombieriVinogradov
end
section
namespace BombieriVinogradov
theorem characterAbelIntegral_analyticOnNhd {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (hchi : chi ≠ 1) :
    AnalyticOnNhd Complex (characterAbelIntegral chi) {s : Complex | 0 < s.re} := by
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) ?_
  · exact (characterAbelIntegral_differentiableAt chi hchi hs).differentiableWithinAt
  · exact isOpen_lt continuous_const Complex.continuous_re
end BombieriVinogradov
end
section
namespace BombieriVinogradov
theorem characterAbelIntegral_eq_LFunction_of_one_lt_re {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    characterAbelIntegral chi s = ZMod.LFunction chi s := by
  rw [characterAbelIntegral, ZMod.LFunction_eq_LSeries chi hs]
  symm
  exact LSeries_eq_mul_integral (fun n : ℕ => chi n) (r := 0) (by positivity)
    (by linarith) (ZMod.LSeriesSummable_of_one_lt_re chi hs)
    (characterPartialSum_isBigO_rpow_zero chi hchi)
end BombieriVinogradov
end
section
open Filter Set Topology
namespace BombieriVinogradov
theorem characterAbelIntegral_eq_LFunction {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (hchi : chi ≠ 1)
    {s : Complex} (hs : 0 < s.re) :
    characterAbelIntegral chi s = ZMod.LFunction chi s := by
  let U : Set Complex := {z : Complex | 0 < z.re}
  have hUOpen : IsOpen U := by
    exact Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  have hAbel : AnalyticOnNhd Complex (characterAbelIntegral chi) U := by
    exact characterAbelIntegral_analyticOnNhd chi hchi
  have hLFunction : AnalyticOnNhd Complex (ZMod.LFunction chi) U := by
    refine DifferentiableOn.analyticOnNhd (fun z _hz => ?_) hUOpen
    exact (ZMod.differentiableAt_LFunction chi z
      (Or.inr (chi.sum_eq_zero_of_ne_one hchi))).differentiableWithinAt
  have hUPreconnected : IsPreconnected U := by
    exact (convex_halfSpace_re_gt 0).isPreconnected
  have hTwoMem : (2 : Complex) ∈ U := by
    norm_num [U]
  have hAgreementNeighborhood :
      {z : Complex | 1 < z.re} ∈ 𝓝 (2 : Complex) :=
    (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  have hAgreement : characterAbelIntegral chi =ᶠ[𝓝 (2 : Complex)] ZMod.LFunction chi :=
    eventually_of_mem hAgreementNeighborhood fun z hz =>
      characterAbelIntegral_eq_LFunction_of_one_lt_re chi hchi hz
  exact hAbel.eqOn_of_preconnected_of_eventuallyEq hLFunction hUPreconnected
    hTwoMem hAgreement hs
end BombieriVinogradov
end
section
open MeasureTheory Set
namespace BombieriVinogradov
theorem integral_Ioi_rpow_neg_add_one {sigma : Real} (hsigma : 0 < sigma) :
    ∫ t : Real in Ioi 1, t ^ (-(sigma + 1)) = 1 / sigma := by
  rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
  have hDenominator : -(sigma + 1) + 1 = -sigma := by ring
  rw [hDenominator]
  field_simp [hsigma.ne']
end BombieriVinogradov
end
section
open Filter Finset MeasureTheory Set
namespace BombieriVinogradov
theorem norm_characterAbelKernelIntegral_le {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (hchi : chi ≠ 1)
    {s : Complex} (hs : 0 < s.re) :
    ‖∫ t in Ioi (1 : Real),
        (∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s + 1))‖ ≤
      (N : Real) / s.re := by
  have hRpowIntegrable : IntegrableOn
      (fun t : Real => t ^ (-(s.re + 1))) (Ioi 1) := by
    exact (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)
  have hMajorantIntegrable : IntegrableOn
      (fun t : Real => (N : Real) * t ^ (-(s.re + 1))) (Ioi 1) :=
    hRpowIntegrable.const_mul (N : Real)
  have hNormBound : ∀ᵐ t : Real ∂volume.restrict (Ioi (1 : Real)),
      ‖(∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s + 1))‖ ≤
        (N : Real) * t ^ (-(s.re + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htPos : 0 < t := zero_lt_one.trans ht
    have hPowerNonneg : 0 ≤ t ^ (-(s.re + 1)) := Real.rpow_nonneg htPos.le _
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htPos]
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_right
      (norm_sum_character_Icc_le_modulus chi hchi ⌊t⌋₊) hPowerNonneg
  calc
    ‖∫ t in Ioi (1 : Real),
        (∑ k ∈ Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s + 1))‖ ≤
        ∫ t in Ioi (1 : Real), (N : Real) * t ^ (-(s.re + 1)) :=
      norm_integral_le_of_norm_le hMajorantIntegrable hNormBound
    _ = (N : Real) * (1 / s.re) := by
      rw [integral_const_mul, integral_Ioi_rpow_neg_add_one hs]
    _ = (N : Real) / s.re := by ring
end BombieriVinogradov
end
section
namespace BombieriVinogradov
theorem norm_LFunction_le_two_mul_modulus_mul_norm {N : Nat} [NeZero N]
    (chi : DirichletCharacter Complex N) (hchi : chi ≠ 1)
    {s : Complex} (hs : (1 : Real) / 2 ≤ s.re) :
    ‖ZMod.LFunction chi s‖ ≤ 2 * (N : Real) * ‖s‖ := by
  have hsPos : 0 < s.re := by linarith
  have hTwoRe : 1 ≤ 2 * s.re := by linarith
  have hRatio : (N : Real) / s.re ≤ 2 * (N : Real) := by
    apply (div_le_iff₀ hsPos).2
    calc
      (N : Real) = (N : Real) * 1 := by ring
      _ ≤ (N : Real) * (2 * s.re) :=
        mul_le_mul_of_nonneg_left hTwoRe (Nat.cast_nonneg N)
      _ = (2 * (N : Real)) * s.re := by ring
  rw [← characterAbelIntegral_eq_LFunction chi hchi hsPos, characterAbelIntegral, norm_mul]
  calc
    ‖s‖ * ‖∫ t in Set.Ioi (1 : Real),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, chi k) * (t : Complex) ^ (-(s + 1))‖ ≤
        ‖s‖ * ((N : Real) / s.re) :=
      mul_le_mul_of_nonneg_left (norm_characterAbelKernelIntegral_le chi hchi hsPos)
        (norm_nonneg s)
    _ ≤ ‖s‖ * (2 * (N : Real)) := mul_le_mul_of_nonneg_left hRatio (norm_nonneg s)
    _ = 2 * (N : Real) * ‖s‖ := by ring
end BombieriVinogradov
end
section
section
open Real Complex Set MeasureTheory
noncomputable section
namespace Real
namespace Gamma
theorem le_one_of_mem_Icc {x : ℝ} (hlo : 1 ≤ x) (hhi : x ≤ 2) : Gamma x ≤ 1 := by
  have h_convex := Real.convexOn_Gamma
  have h1 : Gamma 1 = 1 := Gamma_one
  have h2 : Gamma 2 = 1 := Gamma_two
  let t := 2 - x
  have ht_nonneg : 0 ≤ t := by linarith
  have hx_conv : x = t * 1 + (1 - t) * 2 := by field_simp [t]; ring
  have := h_convex.2 (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
    ht_nonneg (by linarith : 0 ≤ 1 - t) (by ring : t + (1 - t) = 1)
  rw [smul_eq_mul, smul_eq_mul] at this
  calc
    Gamma x = Gamma (t * 1 + (1 - t) * 2) := by rw [hx_conv]
    _ ≤ t * Gamma 1 + (1 - t) * Gamma 2 := this
    _ = 1 := by rw [h1, h2]; ring
end Gamma
end Real
namespace Complex
namespace Gamma
theorem norm_le_Gamma_re {z : ℂ} (hz : 0 < z.re) : ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Gamma_eq_integral hz, Real.Gamma_eq_integral hz]
  have h_norm_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖((-t).exp : ℂ) * (t : ℂ) ^ (z - 1)‖ = Real.exp (-t) * t ^ (z.re - 1) := by
    intro t ht
    have hcpow : ‖(t : ℂ) ^ (z - 1)‖ = t ^ (z.re - 1) := by
      simpa using norm_cpow_eq_rpow_re_of_pos ht (z - 1)
    simp [norm_exp, hcpow]
  calc
    ‖GammaIntegral z‖
        ≤ ∫ t in Set.Ioi (0 : ℝ), ‖((-t).exp : ℂ) * (t : ℂ) ^ (z - 1)‖ := by
          unfold GammaIntegral
          exact norm_integral_le_integral_norm _
    _ = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (z.re - 1) := by
          exact setIntegral_congr_fun measurableSet_Ioi h_norm_eq
theorem norm_le_one {z : ℂ} (hlo : 1 ≤ z.re) (hhi : z.re ≤ 2) : ‖Gamma z‖ ≤ 1 := by
  have hz_pos : 0 < z.re := by linarith
  calc
    ‖Gamma z‖ ≤ Real.Gamma z.re := norm_le_Gamma_re hz_pos
    _ ≤ 1 := Real.Gamma.le_one_of_mem_Icc hlo hhi
end Gamma
end Complex
end
end
end
section
section
open Complex
open scoped Topology BigOperators
namespace Stirling.GammaAux
lemma norm_sub_real_le {s : ℂ} {a : ℝ} (ha_pos : 0 < a) (ha_lt : a < s.re) : ‖s - a‖ ≤ ‖s‖ := by
  have h_sq : (s.re - a) ^ 2 ≤ s.re ^ 2 := by nlinarith
  have h1 : Complex.normSq (s - a) ≤ Complex.normSq s := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
               Complex.sub_im, Complex.ofReal_im, sub_zero]
    linarith [sq_nonneg s.im]
  calc
    ‖s - a‖ = Real.sqrt (Complex.normSq (s - a)) := by
      rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ ≤ Real.sqrt (Complex.normSq s) := Real.sqrt_le_sqrt h1
    _ = ‖s‖ := by
      rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
lemma norm_shift_le {s : ℂ} {k : ℕ} (hk : (k : ℝ) + 1 < s.re) : ‖s - 1 - k‖ ≤ ‖s‖ := by
  have ha_pos : (0 : ℝ) < 1 + k := by linarith
  have ha_lt : (1 : ℝ) + k < s.re := by linarith
  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
    norm_sub_real_le (s := s) (a := (1 + k : ℝ)) ha_pos ha_lt
lemma prod_norm_le_pow {s : ℂ} {m : ℕ} (h : ∀ k < m, (k : ℝ) + 1 < s.re) :
    ‖∏ k ∈ Finset.range m, (s - 1 - k)‖ ≤ ‖s‖ ^ m := by
  calc ‖∏ k ∈ Finset.range m, (s - 1 - k)‖
      = ∏ k ∈ Finset.range m, ‖s - 1 - k‖ := norm_prod _ _
    _ ≤ ∏ _k ∈ Finset.range m, ‖s‖ := by
        apply Finset.prod_le_prod (fun k _ => norm_nonneg _)
        intro k hk; exact norm_shift_le (h k (Finset.mem_range.mp hk))
    _ = ‖s‖ ^ m := by rw [Finset.prod_const, Finset.card_range]
lemma Gamma_iterate {s : ℂ} {n : ℕ} (hs : ∀ k < n, s - 1 - k ≠ 0) :
    Complex.Gamma s = Complex.Gamma (s - n) * ∏ k ∈ Finset.range n, (s - 1 - k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h_prev : ∀ k < m, s - 1 - k ≠ 0 := fun k hk => hs k (Nat.lt_succ_of_lt hk)
    have h_curr : s - 1 - m ≠ 0 := hs m (Nat.lt_succ_self m)
    have h_func : Complex.Gamma (s - m) = (s - m - 1) * Complex.Gamma (s - m - 1) := by
      have h_ne : s - ↑m - 1 ≠ 0 := by convert h_curr using 1; ring
      have := Complex.Gamma_add_one (s - m - 1) h_ne
      simp only [sub_add_cancel] at this
      exact this
    have h_cast : s - ↑(m + 1) = s - m - 1 := by simp only [Nat.cast_add, Nat.cast_one]; ring
    have h_prod_eq : (s - m - 1) * ∏ k ∈ Finset.range m, (s - 1 - k) =
        ∏ k ∈ Finset.range (m + 1), (s - 1 - k) := by
      rw [Finset.prod_range_succ]; ring
    calc
      Complex.Gamma s
          = Complex.Gamma (s - m) * ∏ k ∈ Finset.range m, (s - 1 - k) := ih h_prev
      _ = (s - m - 1) * Complex.Gamma (s - m - 1)
            * ∏ k ∈ Finset.range m, (s - 1 - k) := by
          rw [h_func]
      _ = Complex.Gamma (s - m - 1) *
            ((s - m - 1) * ∏ k ∈ Finset.range m, (s - 1 - k)) := by
          ring
      _ = Complex.Gamma (s - m - 1) * ∏ k ∈ Finset.range (m + 1), (s - 1 - k) := by
          rw [h_prod_eq]
      _ = Complex.Gamma (s - ↑(m + 1)) * ∏ k ∈ Finset.range (m + 1), (s - 1 - k) := by
          rw [← h_cast]
end Stirling.GammaAux
end
end
section
section
noncomputable section
open Complex Real Set Metric
namespace Real.Stirling
lemma log_one_add_ge_log_two {x : ℝ} (hx : 1 ≤ x) :
    Real.log 2 ≤ Real.log (1 + x) := by
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have hle : (2 : ℝ) ≤ 1 + x := by linarith
  exact Real.log_le_log h₂ hle
lemma log_two_le_mul_log_one_add {x : ℝ} (hx : 1 ≤ x) :
    Real.log 2 ≤ x * Real.log (1 + x) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog2_le := log_one_add_ge_log_two hx
  have hx_mul : x * Real.log 2 ≤ x * Real.log (1 + x) :=
    mul_le_mul_of_nonneg_left hlog2_le (by linarith)
  have hx_ge : Real.log 2 ≤ x * Real.log 2 := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hx hlog2_pos.le
  exact le_trans hx_ge hx_mul
lemma log_three_le_coef_mul_log_one_add {x : ℝ} (hx : 1 ≤ x) :
    Real.log 3 ≤ (Real.log 3 / Real.log 2) * Real.log (1 + x) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have hcoef_nonneg : 0 ≤ Real.log 3 / Real.log 2 := div_nonneg hlog3_pos.le hlog2_pos.le
  have hscaled :
      (Real.log 3 / Real.log 2) * Real.log 2 ≤
        (Real.log 3 / Real.log 2) * Real.log (1 + x) :=
    mul_le_mul_of_nonneg_left (log_one_add_ge_log_two hx) hcoef_nonneg
  simpa [div_mul_cancel₀ _ hlog2_ne] using hscaled
noncomputable def half_shift_log_constant : ℝ :=
  (3 / 2 : ℝ) * (Real.log 3 / Real.log 2 + 1)
lemma half_shift_log_constant_pos : 0 < half_shift_log_constant := by
  have hthree : 0 < (3 / 2 : ℝ) := by norm_num
  have hcoef : 0 < Real.log 3 / Real.log 2 + 1 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    have hcoef_nonneg : 0 ≤ Real.log 3 / Real.log 2 :=
      div_nonneg hlog3_pos.le hlog2_pos.le
    linarith
  simpa [half_shift_log_constant] using mul_pos hthree hcoef
end Real.Stirling
namespace Complex.Gamma
open Real
lemma norm_add_one_le_two_mul_norm {s : ℂ} (hs : 1 ≤ ‖s‖) :
    ‖s + 1‖ ≤ 2 * ‖s‖ := by
  have h1 : ‖s + 1‖ ≤ ‖s‖ + 1 := by simpa using norm_add_le s (1 : ℂ)
  nlinarith [h1, hs]
lemma norm_div_two_add_one_le_three_halves_mul {s : ℂ} (hs : 1 ≤ ‖s‖) :
    ‖s / 2 + 1‖ ≤ (3 / 2) * ‖s‖ := by
  have h1 : ‖s / 2 + 1‖ ≤ ‖s / 2‖ + 1 := by simpa using norm_add_le (s / 2) (1 : ℂ)
  have h1' : ‖s / 2 + 1‖ ≤ ‖s‖ / 2 + 1 := by simpa using h1
  nlinarith [h1', hs]
lemma log_one_add_norm_add_one_le {s : ℂ} (hs : 1 ≤ ‖s‖) :
    Real.log (1 + ‖s + 1‖) ≤ Real.log 2 + Real.log (1 + ‖s‖) := by
  have hpos : 0 < (1 + ‖s + 1‖ : ℝ) := by linarith [norm_nonneg (s + 1)]
  have hle : (1 + ‖s + 1‖ : ℝ) ≤ 2 * (1 + ‖s‖) := by
    have hn : ‖s + 1‖ ≤ ‖s‖ + 1 := by simpa using norm_add_le s (1 : ℂ)
    nlinarith [hn, hs]
  have hlog' : Real.log (1 + ‖s + 1‖) ≤ Real.log (2 * (1 + ‖s‖)) :=
    Real.log_le_log hpos (by linarith)
  have hmul : Real.log (2 * (1 + ‖s‖)) = Real.log 2 + Real.log (1 + ‖s‖) := by
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    have h1 : (1 + ‖s‖ : ℝ) ≠ 0 := by linarith [norm_nonneg s]
    simpa [mul_assoc] using Real.log_mul h2 h1
  simpa [hmul] using hlog'
lemma log_one_add_norm_div_two_add_one_le {s : ℂ} (hs : 1 ≤ ‖s‖) :
    Real.log (1 + ‖s / 2 + 1‖) ≤ Real.log 3 + Real.log (1 + ‖s‖) := by
  have hpos : 0 < (1 + ‖s / 2 + 1‖ : ℝ) := by linarith [norm_nonneg (s / 2 + 1)]
  have hle : (1 + ‖s / 2 + 1‖ : ℝ) ≤ 3 * (1 + ‖s‖) := by
    nlinarith [norm_div_two_add_one_le_three_halves_mul hs]
  have hlog' : Real.log (1 + ‖s / 2 + 1‖) ≤ Real.log (3 * (1 + ‖s‖)) :=
    Real.log_le_log hpos (by linarith)
  have hmul : Real.log (3 * (1 + ‖s‖)) = Real.log 3 + Real.log (1 + ‖s‖) := by
    have h3 : (3 : ℝ) ≠ 0 := by norm_num
    have h1 : (1 + ‖s‖ : ℝ) ≠ 0 := by linarith [norm_nonneg s]
    simpa [mul_assoc] using Real.log_mul h3 h1
  simpa [hmul] using hlog'
lemma norm_mul_log_shift_add_one_bound {s : ℂ} (hs : 1 ≤ ‖s‖) :
    ‖s + 1‖ * Real.log (1 + ‖s + 1‖) ≤ 4 * (‖s‖ * Real.log (1 + ‖s‖)) := by
  have hlog2_le := Real.Stirling.log_one_add_ge_log_two hs
  have hlog_add_le : Real.log (1 + ‖s + 1‖) ≤ 2 * Real.log (1 + ‖s‖) := by
    nlinarith [log_one_add_norm_add_one_le hs, hlog2_le]
  have hlog_nonneg : 0 ≤ Real.log (1 + ‖s + 1‖) :=
    Real.log_nonneg (by linarith [norm_nonneg (s + 1)])
  calc
    ‖s + 1‖ * Real.log (1 + ‖s + 1‖)
        ≤ (2 * ‖s‖) * Real.log (1 + ‖s + 1‖) :=
          mul_le_mul_of_nonneg_right (norm_add_one_le_two_mul_norm hs) hlog_nonneg
    _ ≤ (2 * ‖s‖) * (2 * Real.log (1 + ‖s‖)) :=
          mul_le_mul_of_nonneg_left hlog_add_le (by positivity)
    _ = 4 * (‖s‖ * Real.log (1 + ‖s‖)) := by ring
lemma norm_mul_log_shift_half_bound {s : ℂ} (hs : 1 ≤ ‖s‖) :
    ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖) ≤
      Real.Stirling.half_shift_log_constant * (‖s‖ * Real.log (1 + ‖s‖)) := by
  have hlog_nonneg : 0 ≤ Real.log (1 + ‖s / 2 + 1‖) :=
    Real.log_nonneg (by linarith [norm_nonneg (s / 2 + 1)])
  have hlog_w' :
      Real.log (1 + ‖s / 2 + 1‖) ≤
        (Real.log 3 / Real.log 2 + 1) * Real.log (1 + ‖s‖) := by
    nlinarith [log_one_add_norm_div_two_add_one_le hs,
      Real.Stirling.log_three_le_coef_mul_log_one_add hs]
  calc
    ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)
        ≤ ((3 / 2 : ℝ) * ‖s‖) * Real.log (1 + ‖s / 2 + 1‖) :=
          mul_le_mul_of_nonneg_right (norm_div_two_add_one_le_three_halves_mul hs) hlog_nonneg
    _ ≤ Real.Stirling.half_shift_log_constant * (‖s‖ * Real.log (1 + ‖s‖)) := by
      have hstep2 :
          ((3 / 2 : ℝ) * ‖s‖) * Real.log (1 + ‖s / 2 + 1‖) ≤
            ((3 / 2 : ℝ) * ‖s‖) * ((Real.log 3 / Real.log 2 + 1) * Real.log (1 + ‖s‖)) :=
        mul_le_mul_of_nonneg_left hlog_w' (by positivity)
      have hEq :
          ((3 / 2 : ℝ) * ‖s‖) * ((Real.log 3 / Real.log 2 + 1) * Real.log (1 + ‖s‖)) =
            Real.Stirling.half_shift_log_constant * (‖s‖ * Real.log (1 + ‖s‖)) := by
        simp [Real.Stirling.half_shift_log_constant, mul_assoc, mul_left_comm, mul_comm]
      exact le_trans hstep2 (by simp [hEq])
lemma norm_Gamma_le_two_mul_norm_Gamma_add_one {z : ℂ} (hz : z ≠ 0) (hz_lb : (1 / 2 : ℝ) ≤ ‖z‖) :
    ‖Gamma z‖ ≤ 2 * ‖Gamma (z + 1)‖ := by
  have hfunc := Gamma_add_one z hz
  have hnorm_mul : ‖Gamma (z + 1)‖ = ‖z‖ * ‖Gamma z‖ := by
    calc
      ‖Gamma (z + 1)‖ = ‖z * Gamma z‖ := by simp [hfunc]
      _ = ‖z‖ * ‖Gamma z‖ := by simp
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz_lb
  have hz_ne : ‖z‖ ≠ 0 := ne_of_gt hz_pos
  have h_inv : 1 / ‖z‖ ≤ (2 : ℝ) := by
    have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
    simpa using one_div_le_one_div_of_le hhalf_pos hz_lb
  have : ‖Gamma z‖ = ‖Gamma (z + 1)‖ / ‖z‖ := by
    calc
      ‖Gamma z‖ = (‖z‖ * ‖Gamma z‖) / ‖z‖ := by field_simp [hz_ne]
      _ = ‖Gamma (z + 1)‖ / ‖z‖ := by simp [hnorm_mul]
  rw [this, div_eq_mul_inv]
  have :
      (‖Gamma (z + 1)‖ : ℝ) * (1 / ‖z‖) ≤ ‖Gamma (z + 1)‖ * 2 :=
    mul_le_mul_of_nonneg_left h_inv (norm_nonneg _)
  simpa [mul_assoc, mul_left_comm, mul_comm] using this
theorem norm_bound_re_ge_one :
    ∃ C : ℝ, 0 < C ∧
      ∀ s : ℂ, 1 ≤ s.re →
        ‖Gamma s‖ ≤ C * (1 + ‖s‖) ^ (‖s‖ + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  intro s hs_re
  classical
  by_cases hs_small : s.re < 2
  ·
    have hΓ : ‖Gamma s‖ ≤ 1 := Complex.Gamma.norm_le_one hs_re
      (le_of_lt hs_small)
    have hpow : (1 : ℝ) ≤ (1 + ‖s‖) ^ (‖s‖ + 1) := by
      have hbase : (1 : ℝ) ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
      have hexp : (0 : ℝ) ≤ ‖s‖ + 1 := by linarith [norm_nonneg s]
      have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hbase hexp
      simpa [Real.one_rpow] using h
    simpa [one_mul] using le_trans hΓ hpow
  ·
    have hs_ge_two : 2 ≤ s.re := le_of_not_gt hs_small
    let m : ℕ := ⌊s.re⌋₊ - 1
    have h_floor_ge2 : 2 ≤ ⌊s.re⌋₊ := Nat.le_floor (by exact_mod_cast hs_ge_two)
    have h_floor_le : (⌊s.re⌋₊ : ℝ) ≤ s.re := Nat.floor_le (by linarith : (0 : ℝ) ≤ s.re)
    have h_floor_gt : s.re < (⌊s.re⌋₊ : ℝ) + 1 := by
      simpa using (Nat.lt_floor_add_one s.re)
    have hm_eq : (m : ℝ) = (⌊s.re⌋₊ : ℝ) - 1 := by
      have : (1 : ℕ) ≤ ⌊s.re⌋₊ := by omega
      simp [m, Nat.cast_sub this, Nat.cast_one]
    have hm_pos : 0 < m := by simp [m]; omega
    have h_re_lo : 1 ≤ (s - (m : ℂ)).re := by
      simp [sub_re, hm_eq]
      linarith [h_floor_le]
    have h_re_hi : (s - (m : ℂ)).re < 2 := by
      simp [sub_re, hm_eq]
      linarith [h_floor_gt]
    have h_k_bound : ∀ k < m, (k : ℝ) + 1 < s.re := by
      intro k hk
      calc (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Nat.lt_iff_add_one_le.mp hk)
        _ = (⌊s.re⌋₊ : ℝ) - 1 := hm_eq
        _ < (⌊s.re⌋₊ : ℝ) := by linarith
        _ ≤ s.re := h_floor_le
    have prod_norm_le_pow :
        ‖∏ k ∈ Finset.range m, (s - 1 - (k : ℂ))‖ ≤ ‖s‖ ^ m := by
      simpa using Stirling.GammaAux.prod_norm_le_pow (s := s) (m := m) h_k_bound
    have Gamma_iterate :
        Gamma s = Gamma (s - (m : ℂ)) * ∏ k ∈ Finset.range m, (s - 1 - (k : ℂ)) := by
      have hs_nonzero : ∀ k < m, s - 1 - (k : ℂ) ≠ 0 := by
        intro k hk hk0
        have : (s - 1 - (k : ℂ)).re = 0 := by simp [hk0]
        have hk' : (k : ℝ) + 1 < s.re := h_k_bound k hk
        simp [Complex.sub_re] at this
        linarith
      simpa using Stirling.GammaAux.Gamma_iterate (s := s) (n := m) hs_nonzero
    have h_gamma_base : ‖Gamma (s - (m : ℂ))‖ ≤ 1 :=
      Complex.Gamma.norm_le_one h_re_lo (le_of_lt h_re_hi)
    have hΓ_le_pow : ‖Gamma s‖ ≤ ‖s‖ ^ m := by
      calc
        ‖Gamma s‖ =
            ‖Gamma (s - (m : ℂ)) * ∏ k ∈ Finset.range m, (s - 1 - (k : ℂ))‖ := by
              simp [Gamma_iterate]
        _ =
            ‖Gamma (s - (m : ℂ))‖ *
              ‖∏ k ∈ Finset.range m, (s - 1 - (k : ℂ))‖ := by
              simp
        _ ≤ 1 * ‖s‖ ^ m :=
            mul_le_mul h_gamma_base prod_norm_le_pow (norm_nonneg _) (by norm_num)
        _ = ‖s‖ ^ m := by ring
    have hm_le_norm : (m : ℝ) ≤ ‖s‖ := by
      have hm_le_floor : m ≤ ⌊s.re⌋₊ := Nat.sub_le _ _
      have hm_le_re : (m : ℝ) ≤ s.re := by
        have h_floor_le' : (⌊s.re⌋₊ : ℝ) ≤ s.re :=
          Nat.floor_le (by linarith : (0 : ℝ) ≤ s.re)
        exact le_trans (by exact_mod_cast hm_le_floor) h_floor_le'
      exact le_trans hm_le_re (Complex.re_le_norm s)
    have hpow_le : ‖s‖ ^ m ≤ (1 + ‖s‖) ^ (‖s‖ + 1) := by
      have hx0 : (0 : ℝ) ≤ ‖s‖ := norm_nonneg _
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.cast_nonneg m)
      have hbase_le : ‖s‖ ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
      have h1 : (‖s‖ : ℝ) ^ m = (‖s‖ : ℝ) ^ (m : ℝ) := by
        simp [Real.rpow_natCast]
      have h2 : (‖s‖ : ℝ) ^ (m : ℝ) ≤ (1 + ‖s‖) ^ (m : ℝ) :=
        Real.rpow_le_rpow hx0 hbase_le hm0
      have hbase1 : (1 : ℝ) ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
      have hm_le : (m : ℝ) ≤ ‖s‖ + 1 := by linarith [hm_le_norm]
      have h3 : (1 + ‖s‖) ^ (m : ℝ) ≤ (1 + ‖s‖) ^ (‖s‖ + 1) :=
        Real.rpow_le_rpow_of_exponent_le hbase1 hm_le
      calc
        ‖s‖ ^ m = (‖s‖ : ℝ) ^ (m : ℝ) := h1
        _ ≤ (1 + ‖s‖) ^ (m : ℝ) := h2
        _ ≤ (1 + ‖s‖) ^ (‖s‖ + 1) := h3
    have : ‖Gamma s‖ ≤ (1 + ‖s‖) ^ (‖s‖ + 1) := le_trans hΓ_le_pow hpow_le
    simpa [one_mul] using this
theorem stirling_bound_re_ge_zero :
    ∃ C : ℝ, 0 < C ∧
      ∀ s : ℂ, 0 ≤ s.re → 1 ≤ ‖s‖ →
        ‖Gamma s‖ ≤ Real.exp (C * ‖s‖ * Real.log (1 + ‖s‖)) := by
  classical
  rcases norm_bound_re_ge_one with ⟨C₁, hC₁_pos, hC₁⟩
  have hlog2_pos : 0 < Real.log 2 := by
    have : (1 : ℝ) < 2 := by norm_num
    exact Real.log_pos this
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  let K : ℝ := |Real.log C₁| + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ |Real.log C₁| := abs_nonneg _
    linarith [K]
  have hC₁_exp : C₁ ≤ Real.exp K := by
    have hlog : Real.log C₁ ≤ |Real.log C₁| + 1 := by
      have : Real.log C₁ ≤ |Real.log C₁| := le_abs_self _
      linarith
    have h := Real.exp_le_exp.mpr hlog
    simpa [K, Real.exp_log hC₁_pos] using h
  let Cbase : ℝ := K / Real.log 2 + 2
  have hCbase_pos : 0 < Cbase := by
    have hK_div_nonneg : 0 ≤ K / Real.log 2 := div_nonneg hK_pos.le hlog2_pos.le
    linarith [Cbase, hK_div_nonneg]
  let C : ℝ := 4 * Cbase
  refine ⟨C, by nlinarith [hCbase_pos], ?_⟩
  have h_re_ge_one :
      ∀ z : ℂ, 1 ≤ z.re →
        ‖Gamma z‖ ≤ Real.exp (Cbase * ‖z‖ * Real.log (1 + ‖z‖)) := by
    intro z hz_re
    have hz_norm : (1 : ℝ) ≤ ‖z‖ := le_trans hz_re (Complex.re_le_norm z)
    have hx_pos : 0 < (1 + ‖z‖ : ℝ) := by linarith [norm_nonneg z]
    have hL_nonneg : 0 ≤ Real.log (1 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
    have hlog2_le_log : Real.log 2 ≤ Real.log (1 + ‖z‖) :=
      Real.Stirling.log_one_add_ge_log_two hz_norm
    have hlog2_le : Real.log 2 ≤ ‖z‖ * Real.log (1 + ‖z‖) := by
      have hx_mul : ‖z‖ * Real.log 2 ≤ ‖z‖ * Real.log (1 + ‖z‖) :=
        mul_le_mul_of_nonneg_left hlog2_le_log (by linarith)
      have hx_ge : Real.log 2 ≤ ‖z‖ * Real.log 2 := by
        have := mul_le_mul_of_nonneg_right hz_norm hlog2_pos.le
        simpa [one_mul] using this
      exact le_trans hx_ge hx_mul
    have hcoef_nonneg : 0 ≤ K / Real.log 2 := div_nonneg hK_pos.le hlog2_pos.le
    have hscaled :
        (K / Real.log 2) * Real.log 2 ≤ (K / Real.log 2) * (‖z‖ * Real.log (1 + ‖z‖)) :=
      mul_le_mul_of_nonneg_left hlog2_le hcoef_nonneg
    have hK_le : K ≤ (K / Real.log 2) * (‖z‖ * Real.log (1 + ‖z‖)) := by
      have : (K / Real.log 2) * Real.log 2 = K := by field_simp [hlog2_ne]
      simpa [this] using hscaled
    have hlin :
        Real.log (1 + ‖z‖) * (‖z‖ + 1) ≤
          2 * (‖z‖ * Real.log (1 + ‖z‖)) := by
      have hz_le : ‖z‖ + 1 ≤ 2 * ‖z‖ := by linarith [hz_norm]
      have hmul :
          Real.log (1 + ‖z‖) * (‖z‖ + 1) ≤
            Real.log (1 + ‖z‖) * (2 * ‖z‖) :=
        mul_le_mul_of_nonneg_left hz_le hL_nonneg
      simpa [mul_assoc, mul_left_comm, mul_comm, two_mul] using hmul
    have hpoly : ‖Gamma z‖ ≤ C₁ * (1 + ‖z‖) ^ (‖z‖ + 1) := hC₁ z hz_re
    have hnonneg_rpow : 0 ≤ (1 + ‖z‖) ^ (‖z‖ + 1) :=
      Real.rpow_nonneg (by linarith [norm_nonneg z]) _
    have hmul :
        C₁ * (1 + ‖z‖) ^ (‖z‖ + 1) ≤
          Real.exp K * (1 + ‖z‖) ^ (‖z‖ + 1) :=
      mul_le_mul_of_nonneg_right hC₁_exp hnonneg_rpow
    have hrpow :
        (1 + ‖z‖) ^ (‖z‖ + 1) =
          Real.exp (Real.log (1 + ‖z‖) * (‖z‖ + 1)) := by
      simp [Real.rpow_def_of_pos hx_pos, mul_comm]
    have hexp1 :
        C₁ * (1 + ‖z‖) ^ (‖z‖ + 1) ≤
          Real.exp (K + Real.log (1 + ‖z‖) * (‖z‖ + 1)) := by
      calc
        C₁ * (1 + ‖z‖) ^ (‖z‖ + 1)
            ≤ Real.exp K * (1 + ‖z‖) ^ (‖z‖ + 1) := hmul
        _ = Real.exp K * Real.exp (Real.log (1 + ‖z‖) * (‖z‖ + 1)) := by simp [hrpow]
        _ = Real.exp (K + Real.log (1 + ‖z‖) * (‖z‖ + 1)) := by
              simp [Real.exp_add]
    have hexp2 :
        Real.exp (K + Real.log (1 + ‖z‖) * (‖z‖ + 1))
          ≤ Real.exp (Cbase * (‖z‖ * Real.log (1 + ‖z‖))) := by
      apply Real.exp_le_exp.mpr
      have hsum :
          K + Real.log (1 + ‖z‖) * (‖z‖ + 1)
            ≤ (K / Real.log 2 + 2) * (‖z‖ * Real.log (1 + ‖z‖)) := by
        have hK_term : K ≤ (K / Real.log 2) * (‖z‖ * Real.log (1 + ‖z‖)) := by
          simpa [mul_assoc] using hK_le
        have h2_term :
            Real.log (1 + ‖z‖) * (‖z‖ + 1) ≤ 2 * (‖z‖ * Real.log (1 + ‖z‖)) := hlin
        have :
            K + Real.log (1 + ‖z‖) * (‖z‖ + 1) ≤
              (K / Real.log 2) * (‖z‖ * Real.log (1 + ‖z‖)) +
                2 * (‖z‖ * Real.log (1 + ‖z‖)) := by
          nlinarith [hK_term, h2_term]
        simpa [Cbase, add_mul, mul_add, two_mul, mul_assoc, mul_left_comm, mul_comm] using this
      simpa [Cbase, mul_assoc] using hsum
    have hexp3 :
        Real.exp (Cbase * (‖z‖ * Real.log (1 + ‖z‖)))
          = Real.exp (Cbase * ‖z‖ * Real.log (1 + ‖z‖)) := by ring_nf
    have : ‖Gamma z‖ ≤ Real.exp (Cbase * ‖z‖ * Real.log (1 + ‖z‖)) :=
      le_trans hpoly (le_trans hexp1 (le_trans hexp2 (by simp [hexp3] )))
    simpa [mul_assoc] using this
  intro s hs_re hs_norm
  have hs0 : s ≠ 0 := (norm_pos_iff).1 (lt_of_lt_of_le (by norm_num) hs_norm)
  by_cases hs_ge_one : 1 ≤ s.re
  · have h1 := h_re_ge_one s hs_ge_one
    have hmul_nonneg : 0 ≤ ‖s‖ * Real.log (1 + ‖s‖) := by
      have : 0 ≤ Real.log (1 + ‖s‖) := Real.log_nonneg (by linarith [norm_nonneg s])
      exact mul_nonneg (norm_nonneg _) this
    have hC_le : Cbase * (‖s‖ * Real.log (1 + ‖s‖)) ≤ C * (‖s‖ * Real.log (1 + ‖s‖)) := by
      have : Cbase ≤ C := by simp [C, le_mul_of_one_le_left, hCbase_pos.le]
      exact mul_le_mul_of_nonneg_right this hmul_nonneg
    have h2 : Real.exp (Cbase * ‖s‖ * Real.log (1 + ‖s‖))
        ≤ Real.exp (C * ‖s‖ * Real.log (1 + ‖s‖)) := by
      apply Real.exp_le_exp.mpr
      have hleft : Cbase * ‖s‖ * Real.log (1 + ‖s‖) = Cbase * (‖s‖ * Real.log (1 + ‖s‖)) := by ring
      have hright : C * ‖s‖ * Real.log (1 + ‖s‖) = C * (‖s‖ * Real.log (1 + ‖s‖)) := by ring
      simpa [hleft, hright] using hC_le
    exact le_trans h1 h2
  · have hs_lt_one : s.re < 1 := lt_of_not_ge hs_ge_one
    have hnorm_eq : ‖Gamma s‖ = ‖Gamma (s + 1)‖ / ‖s‖ := by
      have h := Complex.Gamma_add_one s hs0
      have hn : ‖Gamma (s + 1)‖ = ‖s‖ * ‖Gamma s‖ := by
        calc
          ‖Gamma (s + 1)‖ = ‖s * Gamma s‖ := by simp [h]
          _ = ‖s‖ * ‖Gamma s‖ := by simp
      have hs_norm_ne : ‖s‖ ≠ 0 := (norm_ne_zero_iff).2 hs0
      calc
        ‖Gamma s‖ = (‖s‖ * ‖Gamma s‖) / ‖s‖ := by field_simp [hs_norm_ne]
        _ = ‖Gamma (s + 1)‖ / ‖s‖ := by simp [hn]
    have hdiv : ‖Gamma s‖ ≤ ‖Gamma (s + 1)‖ := by
      rw [hnorm_eq]
      exact div_le_self (norm_nonneg _) hs_norm
    have hs1 : (1 : ℝ) ≤ (s + 1).re := by
      simp [Complex.add_re]
      linarith [hs_re]
    have hG1 : ‖Gamma (s + 1)‖ ≤ Real.exp (C * ‖s‖ * Real.log (1 + ‖s‖)) := by
      have h0 := h_re_ge_one (s + 1) hs1
      have hshift := norm_mul_log_shift_add_one_bound hs_norm
      have hC_nonneg : 0 ≤ Cbase := le_of_lt hCbase_pos
      have hCshift :
          Cbase * (‖s + 1‖ * Real.log (1 + ‖s + 1‖)) ≤ C * (‖s‖ * Real.log (1 + ‖s‖)) := by
        calc
          Cbase * (‖s + 1‖ * Real.log (1 + ‖s + 1‖))
              ≤ Cbase * (4 * (‖s‖ * Real.log (1 + ‖s‖))) := by
                    exact mul_le_mul_of_nonneg_left hshift hC_nonneg
          _ = C * (‖s‖ * Real.log (1 + ‖s‖)) := by simp [C, mul_assoc, mul_left_comm, mul_comm]
      have h0' :
          Cbase * ‖s + 1‖ * Real.log (1 + ‖s + 1‖) =
            Cbase * (‖s + 1‖ * Real.log (1 + ‖s + 1‖)) := by
        ring
      have h1' :
          C * ‖s‖ * Real.log (1 + ‖s‖) =
            C * (‖s‖ * Real.log (1 + ‖s‖)) := by
        ring
      exact le_trans h0 (by
        apply Real.exp_le_exp.mpr
        simpa [h0', h1'] using hCshift)
    exact le_trans hdiv hG1
theorem half_bound_re_ge_zero :
    ∃ C : ℝ, 0 < C ∧
      ∀ s : ℂ, 0 ≤ s.re → 1 ≤ ‖s‖ →
        ‖Gamma (s / 2)‖ ≤ Real.exp (C * ‖s‖ * Real.log (1 + ‖s‖)) := by
  classical
  rcases stirling_bound_re_ge_zero with ⟨C₀, hC₀_pos, hC₀⟩
  let A : ℝ := Real.Stirling.half_shift_log_constant
  have hA_pos := Real.Stirling.half_shift_log_constant_pos
  let C : ℝ := 1 + C₀ * A
  refine ⟨C, by nlinarith [hC₀_pos, hA_pos], ?_⟩
  intro s hs_re hs_norm
  have hs0 : s ≠ 0 := (norm_pos_iff).1 (lt_of_lt_of_le (by norm_num) hs_norm)
  have hs2_neq : s / 2 ≠ 0 := div_ne_zero hs0 (by norm_num : (2 : ℂ) ≠ 0)
  have hs2_lb : (1 / 2 : ℝ) ≤ ‖s / 2‖ := by
    simpa using (show (1 / 2 : ℝ) ≤ ‖s‖ / 2 by nlinarith)
  have hdiv := norm_Gamma_le_two_mul_norm_Gamma_add_one hs2_neq hs2_lb
  have hz_re : 0 ≤ (s / 2 + 1).re := by simp [Complex.add_re]; linarith
  have hz_norm : (1 : ℝ) ≤ ‖s / 2 + 1‖ := by
    have : (1 : ℝ) ≤ (s / 2 + 1).re := by simp [Complex.add_re]; linarith
    exact le_trans this (Complex.re_le_norm (s / 2 + 1))
  have hΓz :
      ‖Gamma (s / 2 + 1)‖ ≤
        Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)) :=
    hC₀ (s / 2 + 1) hz_re hz_norm
  have hprod_w :
      ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖) ≤ A * (‖s‖ * Real.log (1 + ‖s‖)) := by
    simpa [A] using norm_mul_log_shift_half_bound hs_norm
  have hlog2_le_xlog := Real.Stirling.log_two_le_mul_log_one_add hs_norm
  have hmain :
      ‖Gamma (s / 2)‖ ≤ Real.exp (C * ‖s‖ * Real.log (1 + ‖s‖)) := by
    have htmp :
        ‖Gamma (s / 2)‖ ≤
          2 * Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)) :=
      le_trans hdiv (mul_le_mul_of_nonneg_left hΓz (by norm_num))
    have htmp' :
        2 * Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖))
          = Real.exp (Real.log 2 + C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)) := by
      have htwo : Real.exp (Real.log 2) = (2 : ℝ) := by
        have : (0 : ℝ) < 2 := by norm_num
        simp [Real.exp_log this]
      calc
        2 * Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖))
            = Real.exp (Real.log 2) *
                Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)) := by
                simp [htwo, mul_assoc]
        _ = Real.exp (Real.log 2 + C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)) := by
              simp [Real.exp_add]
    refine le_trans htmp (by
      have hexp_le :
          Real.log 2 + C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)
            ≤ C * (‖s‖ * Real.log (1 + ‖s‖)) := by
        have hC0_nonneg : 0 ≤ C₀ := le_of_lt hC₀_pos
        have hA_term :
            C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖) ≤
              (C₀ * A) * (‖s‖ * Real.log (1 + ‖s‖)) := by
          have := mul_le_mul_of_nonneg_left hprod_w hC0_nonneg
          simpa [mul_assoc, mul_left_comm, mul_comm] using this
        have hlog2_term : Real.log 2 ≤ 1 * (‖s‖ * Real.log (1 + ‖s‖)) := by
          simpa using hlog2_le_xlog
        nlinarith [hA_term, hlog2_term, C]
      have h_exp :
          Real.exp (Real.log 2 + C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖))
            ≤ Real.exp (C * (‖s‖ * Real.log (1 + ‖s‖))) :=
        Real.exp_le_exp.mpr hexp_le
      have :
          2 * Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖))
            ≤ Real.exp (C * (‖s‖ * Real.log (1 + ‖s‖))) := by
        calc
          2 * Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖))
              = Real.exp (Real.log 2 + C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)) := htmp'
          _ ≤ Real.exp (C * (‖s‖ * Real.log (1 + ‖s‖))) := h_exp
      simpa [mul_assoc] using this)
  simpa [mul_assoc] using hmain
end Complex.Gamma
namespace Complex.Gammaℝ.Stirling
open Real
lemma norm_cpow_pi_neg_half_le_one {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpi_pos]
  have h_re : (-s / 2).re = -s.re / 2 := by simp [Complex.neg_re]
  rw [h_re]
  have h_exp : -s.re / 2 ≤ 0 := by linarith
  have hpi_gt_1 : (1 : ℝ) < Real.pi := by
    calc (1 : ℝ) < 3 := by norm_num
      _ < Real.pi := Real.pi_gt_three
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hpi_gt_1) h_exp
theorem bound_re_ge_zero :
    ∃ C : ℝ, 0 < C ∧
      ∀ s : ℂ, 0 ≤ s.re → 1 ≤ ‖s‖ →
        ‖Complex.Gammaℝ s‖ ≤ Real.exp (C * ‖s‖ * Real.log (1 + ‖s‖)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := Complex.Gamma.half_bound_re_ge_zero
  refine ⟨C₁ + 2, by linarith, ?_⟩
  intro s hs_re hs_norm
  have hdef : Complex.Gammaℝ s = (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := by
    simp [Complex.Gammaℝ_def]
  have hΓ : ‖Complex.Gamma (s / 2)‖ ≤ Real.exp (C₁ * ‖s‖ * Real.log (1 + ‖s‖)) :=
    hC₁ s hs_re hs_norm
  have hpi : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := norm_cpow_pi_neg_half_le_one hs_re
  have h1 : ‖Complex.Gammaℝ s‖ ≤ ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖ := by
    rw [hdef]; exact norm_mul_le _ _
  have h2 : ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖
        ≤ Real.exp (C₁ * ‖s‖ * Real.log (1 + ‖s‖)) := by
    calc ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖
        ≤ 1 * ‖Complex.Gamma (s / 2)‖ := mul_le_mul_of_nonneg_right hpi (norm_nonneg _)
      _ = ‖Complex.Gamma (s / 2)‖ := by ring
      _ ≤ Real.exp (C₁ * ‖s‖ * Real.log (1 + ‖s‖)) := hΓ
  have hlog_nonneg : 0 ≤ Real.log (1 + ‖s‖) := Real.log_nonneg (by linarith [norm_nonneg s])
  have hnorm_nonneg : 0 ≤ ‖s‖ := norm_nonneg _
  have hC_le : C₁ * ‖s‖ * Real.log (1 + ‖s‖) ≤ (C₁ + 2) * ‖s‖ * Real.log (1 + ‖s‖) := by
    apply mul_le_mul_of_nonneg_right _ hlog_nonneg
    apply mul_le_mul_of_nonneg_right _ hnorm_nonneg
    linarith
  exact le_trans (le_trans h1 h2) (Real.exp_le_exp.mpr hC_le)
end Complex.Gammaℝ.Stirling
end
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem exists_norm_gammaFactor_le_exp_growth :
    exists C : Real, 0 < C ∧
      forall {N : Nat} (chi : DirichletCharacter Complex N) {s : Complex},
        (1 : Real) / 2 ≤ s.re -> 1 ≤ ‖s‖ ->
          ‖chi.gammaFactor s‖ ≤
            Real.exp (C * (2 + ‖s‖) * Real.log (2 + ‖s‖)) := by
  obtain ⟨C, hCPos, hC⟩ := Complex.Gammaℝ.Stirling.bound_re_ge_zero
  refine ⟨C, hCPos, ?_⟩
  intro N chi s hsRe hsNorm
  have hLogNonneg : 0 ≤ Real.log (2 + ‖s‖) :=
    Real.log_nonneg (by linarith [norm_nonneg s])
  rcases chi.even_or_odd with hEven | hOdd
  · rw [hEven.gammaFactor_def]
    have hGamma := hC s (by linarith) hsNorm
    apply hGamma.trans
    apply Real.exp_le_exp.mpr
    have hNormLe : ‖s‖ ≤ 2 + ‖s‖ := by linarith
    have hLogLe : Real.log (1 + ‖s‖) ≤ Real.log (2 + ‖s‖) := by
      apply Real.log_le_log
      · positivity
      · linarith
    have hLogSmallNonneg : 0 ≤ Real.log (1 + ‖s‖) :=
      Real.log_nonneg (by linarith [norm_nonneg s])
    have hFirst : C * ‖s‖ * Real.log (1 + ‖s‖) ≤
        C * (2 + ‖s‖) * Real.log (1 + ‖s‖) := by
      gcongr
    exact hFirst.trans (by gcongr)
  · rw [hOdd.gammaFactor_def]
    have hShiftRe : 0 ≤ (s + 1).re := by simp; linarith
    have hShiftNorm : 1 ≤ ‖s + 1‖ := by
      have hReLe : (s + 1).re ≤ ‖s + 1‖ :=
        le_trans (le_abs_self _) (Complex.abs_re_le_norm (s + 1))
      simp at hReLe
      linarith
    have hGamma := hC (s + 1) hShiftRe hShiftNorm
    apply hGamma.trans
    apply Real.exp_le_exp.mpr
    have hNormLe : ‖s + 1‖ ≤ 2 + ‖s‖ := by
      calc
        ‖s + 1‖ ≤ ‖s‖ + ‖(1 : Complex)‖ := norm_add_le _ _
        _ ≤ 2 + ‖s‖ := by simp; linarith
    have hOneNormLe : 1 + ‖s + 1‖ ≤ 2 + ‖s‖ := by
      have h := norm_add_le s (1 : Complex)
      simp only [norm_one] at h
      linarith
    have hLogLe : Real.log (1 + ‖s + 1‖) ≤ Real.log (2 + ‖s‖) := by
      apply Real.log_le_log
      · positivity
      · exact hOneNormLe
    have hLogSmallNonneg : 0 ≤ Real.log (1 + ‖s + 1‖) :=
      Real.log_nonneg (by linarith [norm_nonneg (s + 1)])
    have hFirst : C * ‖s + 1‖ * Real.log (1 + ‖s + 1‖) ≤
        C * (2 + ‖s‖) * Real.log (1 + ‖s + 1‖) := by
      gcongr
    exact hFirst.trans (by gcongr)
end BombieriVinogradov.SiegelWalfisz
end
section
section
namespace Real
theorem le_exp_self (x : ℝ) : x ≤ exp x :=
  le_trans (by linarith : x ≤ x + 1) (add_one_le_exp x)
end Real
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem symmetricCompletedLFunction_rightHalfPlane_order_bound
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N) (hchi : chi ≠ 1) :
    forall epsilon : Real, 0 < epsilon ->
      exists C : Real, 0 < C ∧ forall s : Complex,
        (1 : Real) / 2 ≤ s.re -> 1 ≤ ‖s‖ ->
          ‖symmetricCompletedLFunction chi s‖ ≤
            Real.exp (C * (2 + ‖s‖) ^ (1 + epsilon)) := by
  intro epsilon hEpsilon
  obtain ⟨Cgamma, hCgammaPos, hGamma⟩ := exists_norm_gammaFactor_le_exp_growth
  have hNPosNat : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNPos : 0 < (N : Real) := by exact_mod_cast hNPosNat
  have hNOne : 1 ≤ (N : Real) := by exact_mod_cast hNPosNat
  have hLogNNonneg : 0 ≤ Real.log (N : Real) := Real.log_nonneg hNOne
  let C : Real := Real.log (N : Real) + 2 * (N : Real) + Cgamma / epsilon + 1
  have hCPos : 0 < C := by
    dsimp [C]
    have hRatioPos : 0 < Cgamma / epsilon := div_pos hCgammaPos hEpsilon
    positivity
  refine ⟨C, hCPos, ?_⟩
  intro s hsRe hsNorm
  let R : Real := 2 + ‖s‖
  have hRPos : 0 < R := by dsimp [R]; positivity
  have hROne : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg s]
  have hExponentNonneg : 0 ≤ (1 + epsilon : Real) := by linarith
  have hRLePow : R ≤ R ^ (1 + epsilon) := by
    have hPower := Real.rpow_le_rpow_of_exponent_le hROne
      (show (1 : Real) ≤ 1 + epsilon by linarith)
    simpa [Real.rpow_one] using hPower
  have hCpow : ‖(N : Complex) ^ (s / 2)‖ ≤
      Real.exp (Real.log (N : Real) * R) := by
    change ‖((N : Real) : Complex) ^ (s / 2)‖ ≤
      Real.exp (Real.log (N : Real) * R)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hNPos,
      Real.rpow_def_of_pos hNPos]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hLogNNonneg
    have hReLeNorm : s.re ≤ ‖s‖ :=
      le_trans (le_abs_self _) (Complex.abs_re_le_norm s)
    have hHalfRe : (s / 2).re = s.re / 2 := by simp
    rw [hHalfRe]
    dsimp [R]
    linarith
  have hLFunction : ‖chi.LFunction s‖ ≤
      Real.exp ((2 * (N : Real)) * R) := by
    have hL := BombieriVinogradov.norm_LFunction_le_two_mul_modulus_mul_norm
      chi hchi hsRe
    apply hL.trans
    have hLinear : 2 * (N : Real) * ‖s‖ ≤ 2 * (N : Real) * R := by
      gcongr
      dsimp [R]
      linarith
    exact hLinear.trans (Real.le_exp_self _)
  have hGammaFactor : ‖chi.gammaFactor s‖ ≤
      Real.exp (Cgamma * R * Real.log R) := by
    simpa [R] using hGamma chi hsRe hsNorm
  have hGammaFactorNe : chi.gammaFactor s ≠ 0 := by
    rcases chi.even_or_odd with hEven | hOdd
    · rw [hEven.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
    · rw [hOdd.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hCompleted : chi.completedLFunction s =
      chi.LFunction s * chi.gammaFactor s := by
    have hNNeOne : N ≠ 1 := by
      intro hN
      exact hchi (chi.level_one' hN)
    exact ((eq_div_iff hGammaFactorNe).mp
      (chi.LFunction_eq_completed_div_gammaFactor s (.inr hNNeOne))).symm
  have hRaw : ‖symmetricCompletedLFunction chi s‖ ≤
      Real.exp (Real.log (N : Real) * R) *
        (Real.exp ((2 * (N : Real)) * R) *
          Real.exp (Cgamma * R * Real.log R)) := by
    rw [symmetricCompletedLFunction, hCompleted, norm_mul, norm_mul]
    exact mul_le_mul hCpow
      (mul_le_mul hLFunction hGammaFactor (norm_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Real.exp_pos _).le
  have hRawExp : ‖symmetricCompletedLFunction chi s‖ ≤
      Real.exp ((Real.log (N : Real) + 2 * (N : Real)) * R +
        Cgamma * R * Real.log R) := by
    apply hRaw.trans_eq
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hLog : Real.log R ≤ R ^ epsilon / epsilon :=
    Real.log_le_rpow_div hRPos.le hEpsilon
  have hRLog : R * Real.log R ≤ (1 / epsilon) * R ^ (1 + epsilon) := by
    have hStep := mul_le_mul_of_nonneg_left hLog hRPos.le
    calc
      R * Real.log R ≤ R * (R ^ epsilon / epsilon) := hStep
      _ = (1 / epsilon) * R ^ (1 + epsilon) := by
        rw [Real.rpow_add hRPos]
        simp [Real.rpow_one]
        field_simp [hEpsilon.ne']
  have hMainExponent :
      (Real.log (N : Real) + 2 * (N : Real)) * R +
          Cgamma * R * Real.log R ≤
        C * R ^ (1 + epsilon) := by
    have hLinearCoeff : 0 ≤ Real.log (N : Real) + 2 * (N : Real) := by positivity
    have hLinear : (Real.log (N : Real) + 2 * (N : Real)) * R ≤
        (Real.log (N : Real) + 2 * (N : Real)) * R ^ (1 + epsilon) :=
      mul_le_mul_of_nonneg_left hRLePow hLinearCoeff
    have hGammaPower : Cgamma * (R * Real.log R) ≤
        (Cgamma / epsilon) * R ^ (1 + epsilon) := by
      have hStep := mul_le_mul_of_nonneg_left hRLog hCgammaPos.le
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hStep
    calc
      (Real.log (N : Real) + 2 * (N : Real)) * R +
          Cgamma * R * Real.log R ≤
        (Real.log (N : Real) + 2 * (N : Real)) * R ^ (1 + epsilon) +
          (Cgamma / epsilon) * R ^ (1 + epsilon) := by
            exact add_le_add hLinear (by simpa [mul_assoc] using hGammaPower)
      _ = (Real.log (N : Real) + 2 * (N : Real) + Cgamma / epsilon) *
          R ^ (1 + epsilon) := by ring
      _ ≤ C * R ^ (1 + epsilon) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hRPos.le _)
        dsimp [C]
        linarith
  exact hRawExp.trans (Real.exp_le_exp.mpr hMainExponent)
end BombieriVinogradov.SiegelWalfisz
end
section
section
namespace Complex
lemma exists_norm_bound_on_closedBall {f : ℂ → ℂ} {R : ℝ}
    (hcont : ContinuousOn f (Metric.closedBall (0 : ℂ) R)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ M := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun z hz => ?_⟩
  exact (hM z (Metric.mem_closedBall.mpr (by simpa using hz))).trans (le_max_left _ _)
end Complex
end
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
theorem divisorCanonicalProduct_eq_zero_of_exists
    (m : ℕ) (f : ℂ → ℂ) (z : ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (h0 : ∃ p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
      weierstrassFactor m (z / divisorZeroIndex₀_val p) = 0) :
    divisorCanonicalProduct m f (Set.univ : Set ℂ) z = 0 := by
  have hloc :
      HasProdLocallyUniformlyOn
        (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (w : ℂ) =>
          weierstrassFactor m (w / divisorZeroIndex₀_val p))
        (divisorCanonicalProduct m f (Set.univ : Set ℂ))
        (Set.univ : Set ℂ) :=
    hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum
  have hprod :
      HasProd (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
          weierstrassFactor m (z / divisorZeroIndex₀_val p))
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) :=
    hloc.hasProd (by simp : z ∈ (Set.univ : Set ℂ))
  have hzero :
      HasProd (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
          weierstrassFactor m (z / divisorZeroIndex₀_val p))
        0 := by
    refine hasProd_zero_of_exists_eq_zero (L := (SummationFilter.unconditional
      (divisorZeroIndex₀ f (Set.univ : Set ℂ)))) ?_
    rcases h0 with ⟨p, hp⟩
    exact ⟨p, hp⟩
  exact (hprod.unique hzero)
theorem divisorCanonicalProduct_eq_zero_at_index
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) :
    divisorCanonicalProduct m f (Set.univ : Set ℂ) (divisorZeroIndex₀_val p) = 0 := by
  refine divisorCanonicalProduct_eq_zero_of_exists (m := m) (f := f)
    (z := divisorZeroIndex₀_val p) h_sum ?_
  refine ⟨p, ?_⟩
  have hp0 : divisorZeroIndex₀_val p ≠ 0 := p.property
  simp [weierstrassFactor_at_one]
end Hadamard
end Complex
end
section
section
open Filter Function MeromorphicOn Metric Real Set
namespace Function.locallyFinsuppWithin
variable {E : Type*} [NormedAddCommGroup E]
lemma norm_le_abs_of_mem_toClosedBall_support {D : locallyFinsupp E ℤ} {r : ℝ} {z : E}
    (hz : z ∈ (toClosedBall r D).support) : ‖z‖ ≤ |r| := by
  have hz_ball : z ∈ closedBall (0 : E) |r| := (toClosedBall r D).supportWithinDomain hz
  simpa [mem_closedBall, dist_zero_right] using hz_ball
lemma toClosedBall_eval_eq_of_norm_le_abs {D : locallyFinsupp E ℤ} {r : ℝ} {z : E}
    (hz : ‖z‖ ≤ |r|) : toClosedBall r D z = D z := by
  have hz_ball : z ∈ closedBall (0 : E) |r| := by
    simpa [mem_closedBall, dist_zero_right] using hz
  simpa using toClosedBall_eval_within (f := D) hz_ball
lemma mem_toClosedBall_support_of_mem_support_of_norm_le_abs
    {D : locallyFinsupp E ℤ} {r : ℝ} {z : E} (hzD : z ∈ D.support) (hzR : ‖z‖ ≤ |r|) :
    z ∈ (toClosedBall r D).support := by
  rw [Function.mem_support]
  rw [toClosedBall_eval_eq_of_norm_le_abs hzR]
  rwa [Function.mem_support] at hzD
lemma mem_support_of_mem_toClosedBall_support {D : locallyFinsupp E ℤ} {r : ℝ} {z : E}
    (hz : z ∈ (toClosedBall r D).support) : z ∈ D.support := by
  have hnorm : ‖z‖ ≤ |r| := norm_le_abs_of_mem_toClosedBall_support hz
  rw [Function.mem_support] at hz ⊢
  rw [toClosedBall_eval_eq_of_norm_le_abs hnorm] at hz
  exact hz
noncomputable def massClosedBall₀ {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (D : locallyFinsupp E ℤ) (R : ℝ) : ℝ := by
  classical
  exact
    (((finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).toFinset).filter
      (fun z => z ≠ (0 : E))).sum fun z => (D z : ℝ)
end Function.locallyFinsuppWithin
namespace Function.locallyFinsuppWithin
theorem logCounting_divisor_eq_circleAverage_sub_const_of_differentiable
    {R : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hR : R ≠ 0) :
    logCounting (divisor f ⊤) R =
      circleAverage (log ‖f ·‖) 0 R - log ‖meromorphicTrailingCoeffAt f 0‖ := by
  have hmero : Meromorphic f := fun z => (hf.analyticAt z).meromorphicAt
  simpa [top_eq_univ] using
    logCounting_divisor_eq_circleAverage_sub_const (f := f) hmero hR
end Function.locallyFinsuppWithin
end
end
section
section
namespace Real
theorem log_one_add_exp_le_add_log_two {x : ℝ} (hx : 0 ≤ x) :
    log (1 + exp x) ≤ x + log 2 := by
  have hexp_one : (1 : ℝ) ≤ exp x := by
    simpa using (one_le_exp_iff.2 hx)
  have hadd : 1 + exp x ≤ 2 * exp x := by linarith
  have hlog : log (1 + exp x) ≤ log (2 * exp x) :=
    log_le_log (by positivity) hadd
  calc
    log (1 + exp x) ≤ log (2 * exp x) := hlog
    _ = log 2 + x := by simp [log_mul, add_comm]
    _ = x + log 2 := by ring
theorem log_one_add_le_add_log_two_of_le_exp {x y : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hxy : y ≤ exp x) :
    log (1 + y) ≤ x + log 2 := by
  have hpos : 0 < (1 : ℝ) + y := by linarith
  have hle : (1 : ℝ) + y ≤ 1 + exp x := by linarith
  exact (log_le_log hpos hle).trans (log_one_add_exp_le_add_log_two hx)
end Real
end
end
section
section
namespace Real
variable {α E : Type*} [SeminormedAddCommGroup E]
theorem log_norm_le_log_one_add_norm (w : E) :
    Real.log ‖w‖ ≤ Real.log (1 + ‖w‖) := by
  by_cases h0 : ‖w‖ = 0
  · simp [h0]
  · have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm h0)
    exact Real.log_le_log hpos (by linarith [norm_nonneg w])
variable {F : Type*} [NormedAddCommGroup F]
theorem log_nonneg_mul_inv_norm_of_norm_le {z : F} {r : ℝ} (hz : ‖z‖ ≤ r) :
    0 ≤ Real.log (r * ‖z‖⁻¹) := by
  by_cases hz0 : z = 0
  · simp [hz0]
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have : (1 : ℝ) ≤ r * ‖z‖⁻¹ := by
      have : (1 : ℝ) ≤ r / ‖z‖ := (one_le_div hzpos).2 hz
      simpa [div_eq_mul_inv] using this
    exact Real.log_nonneg this
theorem log_two_le_log_two_mul_mul_inv_norm_of_norm_le {z : F} {R : ℝ} (hz0 : z ≠ 0)
    (hz : ‖z‖ ≤ R) :
    Real.log 2 ≤ Real.log ((2 * R) * ‖z‖⁻¹) := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hRdiv : (1 : ℝ) ≤ R / ‖z‖ := (one_le_div hzpos).2 hz
  have hle2 : (2 : ℝ) ≤ (2 * R) * ‖z‖⁻¹ := by
    have : (2 : ℝ) ≤ 2 * (R / ‖z‖) := by nlinarith
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  exact Real.log_le_log (by norm_num) hle2
theorem log_growth_of_norm_le_exp_mul_rpow
    {f : α → E} {r : α → ℝ} {C τ : ℝ} (hC : 0 < C) (hτ : 0 ≤ τ)
    (hr : ∀ x, 1 ≤ r x) (hbound : ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ τ)) :
    ∃ C' > 0, ∀ x, Real.log (1 + ‖f x‖) ≤ C' * (r x) ^ τ := by
  refine ⟨C + Real.log 2, by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith, ?_⟩
  intro x
  have hX : (1 : ℝ) ≤ (r x) ^ τ := Real.one_le_rpow (hr x) hτ
  have hB : 0 ≤ C * (r x) ^ τ :=
    mul_nonneg hC.le (Real.rpow_nonneg (le_trans zero_le_one (hr x)) _)
  have hlog :
      Real.log (1 + ‖f x‖) ≤ C * (r x) ^ τ + Real.log 2 :=
    Real.log_one_add_le_add_log_two_of_le_exp (norm_nonneg _) hB (hbound x)
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith [hlog, hX, hlog2_nonneg]
theorem exp_mul_rpow_le_exp_mul_rpow_of_le_mul
    {A B x y τ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hτ : 0 ≤ τ) (hxy : x ≤ B * y) : Real.exp (A * x ^ τ) ≤ Real.exp ((A * B ^ τ) * y ^ τ) := by
  refine Real.exp_le_exp.2 ?_
  have hpow : x ^ τ ≤ (B * y) ^ τ := Real.rpow_le_rpow hx hxy hτ
  have hsplit : (B * y) ^ τ = B ^ τ * y ^ τ := by
    simpa using (Real.mul_rpow (x := B) (y := y) (z := τ) hB hy)
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hpow.trans_eq hsplit) hA
theorem exists_between_self_and_floor_add_one_same_floor {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ τ : ℝ, ρ < τ ∧ τ < (Nat.floor ρ + 1 : ℝ) ∧ 0 ≤ τ ∧ Nat.floor τ = Nat.floor ρ := by
  set m : ℕ := Nat.floor ρ
  set τ : ℝ := (ρ + (m + 1 : ℝ)) / 2
  have hm : ρ < (m + 1 : ℝ) := by simpa [m] using Nat.lt_floor_add_one (a := ρ)
  have hτ : ρ < τ := by dsimp [τ]; linarith
  have hτ_lt : τ < (m + 1 : ℝ) := by dsimp [τ]; linarith
  have hτ_nonneg : 0 ≤ τ := le_trans hρ (le_of_lt hτ)
  have hfloorτ : Nat.floor τ = m := by
    have hm_le_τ : (m : ℝ) ≤ τ := le_trans (Nat.floor_le hρ) (le_of_lt hτ)
    have hτ_lt_m1 : τ < (m : ℝ) + 1 := by simpa [add_assoc, add_comm, add_left_comm] using hτ_lt
    exact (Nat.floor_eq_iff hτ_nonneg).2 ⟨hm_le_τ, hτ_lt_m1⟩
  exact ⟨τ, hτ, by simpa [m] using hτ_lt, hτ_nonneg, by simpa [m] using hfloorτ⟩
open Metric Complex
theorem log_norm_le_of_log_one_add_growth_on_sphere {f : ℂ → ℂ} {C ρ R : ℝ}
    (hC : ∀ z : ℂ, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) |R|) : log ‖f z‖ ≤ C * (1 + |R|) ^ ρ := by
  have hz_norm : ‖z‖ = |R| := by
    simpa [mem_sphere, dist_zero_right] using hz
  simpa [hz_norm] using le_trans (log_norm_le_log_one_add_norm (f z)) (hC z)
end Real
end
end
section
section
open Filter Function MeromorphicOn Metric Real Set
namespace Function.locallyFinsuppWithin
theorem logCounting_divisor_le_of_log_growth {f : ℂ → ℂ} {ρ C : ℝ} (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {R : ℝ} (hR0 : 0 < R) :
    logCounting (divisor f (Set.univ : Set ℂ)) R
      ≤ C * (1 + |R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
  have hR : R ≠ 0 := ne_of_gt hR0
  have hEq :=
    logCounting_divisor_eq_circleAverage_sub_const_of_differentiable (f := f) hf hR
  have hf_sphere : MeromorphicOn f (sphere (0 : ℂ) |R|) := by
    intro z hz
    exact (hf.analyticAt z).meromorphicAt
  have hInt : CircleIntegrable (fun z : ℂ => log ‖f z‖) 0 R :=
    MeromorphicOn.circleIntegrable_log_norm hf_sphere
  have hbound_circle : ∀ z ∈ sphere (0 : ℂ) |R|,
      log ‖f z‖ ≤ C * (1 + |R|) ^ ρ := by
    intro z hz
    exact log_norm_le_of_log_one_add_growth_on_sphere hC hz
  have hCircleAvg_le :
      circleAverage (fun z : ℂ => log ‖f z‖) 0 R ≤ C * (1 + |R|) ^ ρ :=
    circleAverage_mono_on_of_le_circle (c := (0 : ℂ)) (R := R)
      (f := fun z => log ‖f z‖) hInt hbound_circle
  calc
    logCounting (divisor f (Set.univ : Set ℂ)) R
        = circleAverage (fun z : ℂ => log ‖f z‖) 0 R
            - log ‖meromorphicTrailingCoeffAt f 0‖ := by
            simpa [top_eq_univ] using hEq
    _ ≤ circleAverage (fun z : ℂ => log ‖f z‖) 0 R
          + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
          have :
              -log ‖meromorphicTrailingCoeffAt f 0‖
                ≤ |log ‖meromorphicTrailingCoeffAt f 0‖| :=
            neg_le_abs (log ‖meromorphicTrailingCoeffAt f 0‖)
          linarith
    _ ≤ C * (1 + |R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
          nlinarith [hCircleAvg_le]
variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
theorem log_two_mul_massClosedBall₀_le_logCounting {D : locallyFinsupp E ℤ} (hDnonneg : 0 ≤ D)
    {R : ℝ} (hR : 1 ≤ R) :
    (log 2) * massClosedBall₀ D R ≤ logCounting D (2 * R) := by
  classical
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hR
  set r : ℝ := 2 * R
  have hrpos : 0 < r := by dsimp [r]; nlinarith
  let Dr := toClosedBall r D
  have hDr_fin : Set.Finite Dr.support := Dr.finiteSupport (isCompact_closedBall (0 : E) |r|)
  let F : Finset E := hDr_fin.toFinset
  let SR : Finset E :=
    (finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).toFinset
  let S : Finset E := SR.filter fun z => z ≠ (0 : E)
  have hS_sub : S ⊆ F := by
    intro z hzS
    have hz_mem_SR : z ∈ SR := (Finset.mem_filter.1 hzS).1
    have hzR : z ∈ (toClosedBall R D).support := by
      exact (finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).mem_toFinset.1
        hz_mem_SR
    have hz_norm_le_R : ‖z‖ ≤ R := by
      have := norm_le_abs_of_mem_toClosedBall_support hzR
      simpa [abs_of_pos hR0] using this
    have hz_norm_le_r : ‖z‖ ≤ |r| := by
      have : ‖z‖ ≤ r := le_trans hz_norm_le_R (by dsimp [r]; nlinarith)
      simpa [abs_of_pos hrpos] using this
    have hzD : z ∈ D.support := mem_support_of_mem_toClosedBall_support hzR
    have : z ∈ Dr.support := by
      simpa [Dr] using
        mem_toClosedBall_support_of_mem_support_of_norm_le_abs (D := D) (r := r) hzD hz_norm_le_r
    exact hDr_fin.mem_toFinset.2 this
  have hlogCounting :
      logCounting D r
        = (F.sum fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) + (D 0 : ℝ) * log r := by
    have hsupp : Function.support (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) ⊆ F := by
      intro z hz
      have : Dr z ≠ 0 := by
        by_contra h0
        simp [Function.mem_support, h0] at hz
      have : z ∈ Dr.support := by simpa [Function.mem_support] using this
      exact hDr_fin.mem_toFinset.2 this
    simp [logCounting, Dr, r,
      finsum_eq_sum_of_support_subset (f := fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) (s := F) hsupp]
  have hsum_le :
      (log 2) * (S.sum fun z => (D z : ℝ))
        ≤ F.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) := by
    have hterm_nonneg : ∀ z ∈ F, 0 ≤ (Dr z : ℝ) * log (r * ‖z‖⁻¹) := by
      intro z hzF
      have hz_sup : z ∈ Dr.support := hDr_fin.mem_toFinset.1 hzF
      have hDz : 0 ≤ Dr z := by
        have hDz' : 0 ≤ D z := hDnonneg z
        have hDrz : Dr z = D z :=
          toClosedBall_eval_eq_of_norm_le_abs (norm_le_abs_of_mem_toClosedBall_support hz_sup)
        simpa [hDrz] using hDz'
      have hlog : 0 ≤ log (r * ‖z‖⁻¹) := by
        have hzle : ‖z‖ ≤ r := by
          have hnorm := norm_le_abs_of_mem_toClosedBall_support hz_sup
          simpa [abs_of_pos hrpos] using hnorm
        exact log_nonneg_mul_inv_norm_of_norm_le hzle
      exact mul_nonneg (by exact_mod_cast hDz) hlog
    have hsumSF :
        S.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹))
          ≤ F.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub (by
        intro z hzF _; exact hterm_nonneg z hzF)
    have hterm_ge : ∀ z ∈ S, (log 2) * (D z : ℝ) ≤ (Dr z : ℝ) * log (r * ‖z‖⁻¹) := by
      intro z hzS
      have hz0 : z ≠ (0 : E) := (Finset.mem_filter.1 hzS).2
      have hz_norm_le_R : ‖z‖ ≤ R := by
        have hz_mem_SR : z ∈ SR := (Finset.mem_filter.1 hzS).1
        have hzRsup : z ∈ (toClosedBall R D).support := by
          exact (finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).mem_toFinset.1
            hz_mem_SR
        have hnorm := norm_le_abs_of_mem_toClosedBall_support hzRsup
        simpa [abs_of_pos hR0] using hnorm
      have hlog_le : log 2 ≤ log (r * ‖z‖⁻¹) := by
        simpa [r] using log_two_le_log_two_mul_mul_inv_norm_of_norm_le hz0 hz_norm_le_R
      have hDz_nonneg : 0 ≤ D z := hDnonneg z
      have hz_in_ballr : z ∈ closedBall (0 : E) |r| := by
        have : ‖z‖ ≤ r := le_trans hz_norm_le_R (by dsimp [r]; nlinarith)
        simpa [mem_closedBall, dist_zero_right, abs_of_pos hrpos] using this
      have hDrz : Dr z = D z := by
        have hz_norm_le : ‖z‖ ≤ |r| := by
          simpa [mem_closedBall, dist_zero_right] using hz_in_ballr
        simpa [Dr] using toClosedBall_eval_eq_of_norm_le_abs (D := D) (r := r) (z := z) hz_norm_le
      have : (log 2) * (D z : ℝ) ≤ (log (r * ‖z‖⁻¹)) * (D z : ℝ) :=
        mul_le_mul_of_nonneg_right hlog_le (by exact_mod_cast hDz_nonneg)
      simpa [hDrz, mul_assoc, mul_left_comm, mul_comm] using this
    calc
      (log 2) * (S.sum fun z => (D z : ℝ))
          = S.sum (fun z => (log 2) * (D z : ℝ)) := by simp [Finset.mul_sum]
      _ ≤ S.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) :=
        Finset.sum_le_sum fun z hz => hterm_ge z hz
      _ ≤ F.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) := hsumSF
  have hcenter_nonneg : 0 ≤ (D 0 : ℝ) * log r := by
    have hD0 : 0 ≤ D 0 := hDnonneg 0
    have hlogr : 0 ≤ log r := log_nonneg (by nlinarith [hR])
    exact mul_nonneg (by exact_mod_cast hD0) hlogr
  have : (log 2) * (S.sum fun z => (D z : ℝ)) ≤ logCounting D r := by
    rw [hlogCounting]
    nlinarith [hsum_le, hcenter_nonneg]
  simpa [massClosedBall₀, r, S, SR] using this
theorem massClosedBall₀_divisor_le_of_log_growth {f : ℂ → ℂ} {ρ C : ℝ}
    (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {R : ℝ} (hR : 1 ≤ R) :
    massClosedBall₀ (divisor f (Set.univ : Set ℂ)) R
      ≤ (C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖|) / log 2 := by
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hR
  have hlog2pos : 0 < log 2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have hlow :
      (log 2) * massClosedBall₀ (divisor f (Set.univ : Set ℂ)) R
        ≤ logCounting (divisor f (Set.univ : Set ℂ)) (2 * R) :=
    log_two_mul_massClosedBall₀_le_logCounting
      (D := divisor f (Set.univ : Set ℂ))
      (MeromorphicOn.AnalyticOnNhd.divisor_nonneg
        (hf.differentiableOn.analyticOnNhd isOpen_univ)) hR
  have hupp :
      logCounting (divisor f (Set.univ : Set ℂ)) (2 * R)
        ≤ C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
    have h2R0 : 0 < 2 * R := by nlinarith [hR0]
    simpa using logCounting_divisor_le_of_log_growth (f := f) (ρ := ρ) (C := C) hf hC
      (R := 2 * R) h2R0
  have hmul :
      (log 2) * massClosedBall₀ (divisor f (Set.univ : Set ℂ)) R
        ≤ C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| :=
    hlow.trans hupp
  have hmul' :
      massClosedBall₀ (divisor f (Set.univ : Set ℂ)) R * log 2
        ≤ C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  exact (le_div_iff₀ hlog2pos).2 hmul'
end Function.locallyFinsuppWithin
end
end
section
section
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem Differentiable.divisor_nonneg {f : ℂ → E} (hf : Differentiable ℂ f) :
    0 ≤ MeromorphicOn.divisor f (univ : Set ℂ) :=
  MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hf.differentiableOn.analyticOnNhd isOpen_univ)
end
end
section
section
noncomputable section
open scoped BigOperators
open Filter
namespace Real
lemma two_pow_floor_logb_le {x : ℝ} (hx : 1 ≤ x) :
    (2 : ℝ) ^ (⌊Real.logb 2 x⌋₊ : ℝ) ≤ x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx
  have hlog_nonneg : 0 ≤ Real.logb 2 x :=
    Real.logb_nonneg (b := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2) hx
  have hfloor_le : (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.logb 2 x := by
    simpa using (Nat.floor_le hlog_nonneg)
  exact (Real.le_logb_iff_rpow_le (b := (2 : ℝ))
    (x := (⌊Real.logb 2 x⌋₊ : ℝ)) (y := x)
    (by norm_num : (1 : ℝ) < 2) hx0).1 hfloor_le
lemma lt_two_pow_floor_logb_add_one {x : ℝ} (hx : 1 ≤ x) :
    x < (2 : ℝ) ^ ((⌊Real.logb 2 x⌋₊ : ℝ) + 1) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx
  have hlt : Real.logb 2 x < (⌊Real.logb 2 x⌋₊ : ℝ) + 1 := by
    simpa using (Nat.lt_floor_add_one (Real.logb 2 x))
  exact (Real.logb_lt_iff_lt_rpow (b := (2 : ℝ)) (x := x)
    (y := (⌊Real.logb 2 x⌋₊ : ℝ) + 1)
    (by norm_num : (1 : ℝ) < 2) hx0).1 hlt
lemma dyadicShell_lower_bound {r0 x : ℝ} {k : ℕ} (hr0 : 0 < r0) (hx : r0 ≤ x)
    (hk : ⌊Real.logb 2 (x / r0)⌋₊ = k) :
    r0 * (2 : ℝ) ^ (k : ℝ) ≤ x := by
  have hr0ne : r0 ≠ 0 := ne_of_gt hr0
  have hx1 : (1 : ℝ) ≤ x / r0 := by
    have : r0 / r0 ≤ x / r0 := div_le_div_of_nonneg_right hx hr0.le
    simpa [hr0ne] using this
  have hle : (2 : ℝ) ^ (k : ℝ) ≤ x / r0 := by
    have := Real.two_pow_floor_logb_le (x := x / r0) hx1
    simpa [hk] using this
  have := mul_le_mul_of_nonneg_left hle hr0.le
  have hxEq : r0 * (x / r0) = x := by
    field_simp [hr0ne]
  simpa [mul_assoc, hxEq] using this
lemma dyadicShell_upper_bound {r0 x : ℝ} {k : ℕ} (hr0 : 0 < r0) (hx : r0 ≤ x)
    (hk : ⌊Real.logb 2 (x / r0)⌋₊ = k) :
    x ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1) := by
  have hr0ne : r0 ≠ 0 := ne_of_gt hr0
  have hx1 : (1 : ℝ) ≤ x / r0 := by
    have : r0 / r0 ≤ x / r0 := div_le_div_of_nonneg_right hx hr0.le
    simpa [hr0ne] using this
  have hlt : x / r0 < (2 : ℝ) ^ ((k : ℝ) + 1) := by
    have := Real.lt_two_pow_floor_logb_add_one (x := x / r0) hx1
    simpa [hk] using this
  have := mul_lt_mul_of_pos_left hlt hr0
  have hxEq : r0 * (x / r0) = x := by
    field_simp [hr0ne]
  exact le_of_lt (by simpa [mul_assoc, hxEq] using this)
lemma exists_nat_le_two_pow (A : ℝ) :
    ∃ k0 : ℕ, ∀ n ≥ k0, A ≤ (2 : ℝ) ^ n := by
  have htend : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2)
  exact eventually_atTop.1 ((tendsto_atTop.1 htend) A)
lemma one_le_dyadicRadius_succ_of_inv_le_two_pow
    {r0 : ℝ} {k0 kk : ℕ} (hr0 : 0 < r0)
    (hk0 : ∀ n ≥ k0, (1 / r0 : ℝ) ≤ (2 : ℝ) ^ n) (hkk : k0 ≤ kk + 1) :
    (1 : ℝ) ≤ r0 * (2 : ℝ) ^ ((kk : ℝ) + 1) := by
  have hr0ne : r0 ≠ 0 := ne_of_gt hr0
  have hpow_nat : (1 / r0 : ℝ) ≤ (2 : ℝ) ^ (kk + 1) := hk0 (kk + 1) hkk
  have hpow_rpow : (1 / r0 : ℝ) ≤ (2 : ℝ) ^ ((kk : ℝ) + 1) := by
    have hcast : (2 : ℝ) ^ ((kk : ℝ) + 1) = (2 : ℝ) ^ (kk + 1) := by
      calc
        (2 : ℝ) ^ ((kk : ℝ) + 1) = (2 : ℝ) ^ ((kk + 1 : ℕ) : ℝ) := by
          simp [Nat.cast_add, Nat.cast_one]
        _ = (2 : ℝ) ^ (kk + 1) := by
          simpa using (Real.rpow_natCast (2 : ℝ) (kk + 1))
    simpa [hcast] using hpow_nat
  have : (r0 * (1 / r0) : ℝ) ≤ r0 * (2 : ℝ) ^ ((kk : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hpow_rpow hr0.le
  simpa [one_div, hr0ne, mul_assoc] using this
lemma one_add_abs_two_mul_dyadicRadius_rpow_le {r0 ρ : ℝ} (k : ℕ)
    (hr0 : 0 < r0) (hρ : 0 ≤ ρ) :
    (1 + |2 * (r0 * (2 : ℝ) ^ ((k : ℝ) + 1))|) ^ ρ
      ≤ (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
  let Rk : ℝ := r0 * (2 : ℝ) ^ ((k : ℝ) + 1)
  have hRk' : |2 * Rk| = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := by
    have hnonneg : 0 ≤ (2 : ℝ) * Rk := by
      have : 0 ≤ Rk := by
        dsimp [Rk]
        exact mul_nonneg hr0.le (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
      nlinarith
    have hmul : (2 : ℝ) * Rk = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := by
      dsimp [Rk]
      calc
        (2 : ℝ) * (r0 * (2 : ℝ) ^ ((k : ℝ) + 1))
            = (2 * r0) * (2 : ℝ) ^ ((k : ℝ) + 1) := by ring
        _ = (2 * r0) * ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (1 : ℝ)) := by
              simp [Real.rpow_add, mul_assoc]
        _ = (2 * r0) * ((2 : ℝ) ^ (k : ℝ) * 2) := by simp [Real.rpow_one]
        _ = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := by ring
    calc
      |2 * Rk| = 2 * Rk := abs_of_nonneg hnonneg
      _ = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := hmul
  have hbase :
      (1 + |2 * Rk|) ≤ (1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℕ) := by
        simpa using (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ (2 : ℝ)))
      simpa [Real.rpow_natCast] using this
    have habs :
        1 + |2 * Rk| ≤ (2 : ℝ) ^ (k : ℝ) + (4 * r0) * (2 : ℝ) ^ (k : ℝ) := by
      rw [hRk']
      simpa [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using
        (add_le_add_right h1 ((4 * r0) * (2 : ℝ) ^ (k : ℝ)))
    have hfac :
        (2 : ℝ) ^ (k : ℝ) + (4 * r0) * (2 : ℝ) ^ (k : ℝ)
          = (1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ) := by
      ring
    exact habs.trans (le_of_eq hfac)
  have hRnonneg : 0 ≤ (1 + |2 * Rk|) := by linarith [abs_nonneg (2 * Rk)]
  have :
      (1 + |2 * Rk|) ^ ρ ≤ ((1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ)) ^ ρ :=
    Real.rpow_le_rpow hRnonneg hbase hρ
  have hsplit :
      ((1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ)) ^ ρ
        = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ (k : ℝ)) ^ ρ := by
    have h1 : 0 ≤ (1 + 4 * r0) := by nlinarith [hr0.le]
    have h2 : 0 ≤ (2 : ℝ) ^ (k : ℝ) :=
      le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
    simpa using (Real.mul_rpow h1 h2 (z := ρ))
  have hpow : ((2 : ℝ) ^ (k : ℝ)) ^ ρ = ((2 : ℝ) ^ ρ) ^ k := by
    have h2nonneg : (0 : ℝ) ≤ 2 := by norm_num
    calc
      ((2 : ℝ) ^ (k : ℝ)) ^ ρ = (2 : ℝ) ^ ((k : ℝ) * ρ) := by
        simp [Real.rpow_mul]
      _ = ((2 : ℝ) ^ ρ) ^ (k : ℝ) := by
        simpa [mul_comm] using
          (Real.rpow_mul (x := (2 : ℝ)) (y := ρ) (z := (k : ℝ)) h2nonneg)
      _ = ((2 : ℝ) ^ ρ) ^ k := by
        simp [Real.rpow_natCast]
  calc
    (1 + |2 * (r0 * (2 : ℝ) ^ ((k : ℝ) + 1))|) ^ ρ
        = (1 + |2 * Rk|) ^ ρ := by rfl
    _ ≤ ((1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ)) ^ ρ := this
    _ = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ (k : ℝ)) ^ ρ := hsplit
    _ = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
      simpa [mul_assoc] using congrArg (fun t => (1 + 4 * r0) ^ ρ * t) hpow
lemma tsum_inv_rpow_le_card_mul_of_lower_bound {α : Type*} [Fintype α] {a : α → ℝ}
    {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) (ha_nonneg : ∀ x, 0 ≤ a x)
    (ha_lower : ∀ x, R ≤ a x) :
    (∑' x : α, (a x)⁻¹ ^ τ) ≤ (Fintype.card α : ℝ) * (R⁻¹ ^ τ) := by
  have hsum_le :
      (∑ x : α, (a x)⁻¹ ^ τ) ≤ ∑ _x : α, R⁻¹ ^ τ := by
    refine Finset.sum_le_sum ?_
    intro x _hx
    have hinv : (a x)⁻¹ ≤ R⁻¹ := by
      simpa using (inv_anti₀ hR (ha_lower x))
    exact Real.rpow_le_rpow (inv_nonneg.2 (ha_nonneg x)) hinv hτ.le
  simpa [tsum_fintype, Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum_le
lemma inv_dyadicRadius_rpow_eq (r0 τ : ℝ) (k : ℕ) (hr0 : 0 ≤ r0) :
    (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ =
      (r0⁻¹ : ℝ) ^ τ * ((2 : ℝ) ^ (-τ)) ^ k := by
  have h2k_nonneg : 0 ≤ (2 : ℝ) ^ (k : ℝ) :=
    le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
  calc
    (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ =
        (r0 * (2 : ℝ) ^ (k : ℝ)) ^ (-τ) := by
      simpa using (Real.rpow_neg_eq_inv_rpow (r0 * (2 : ℝ) ^ (k : ℝ)) τ).symm
    _ = r0 ^ (-τ) * (((2 : ℝ) ^ (k : ℝ)) ^ (-τ)) := by
      simpa using (Real.mul_rpow hr0 h2k_nonneg (z := -τ))
    _ = (r0⁻¹ : ℝ) ^ τ * ((2 : ℝ) ^ (-τ)) ^ k := by
      have hr0' : r0 ^ (-τ) = (r0⁻¹ : ℝ) ^ τ := by
        simp [Real.rpow_neg_eq_inv_rpow]
      have h2' : ((2 : ℝ) ^ (k : ℝ)) ^ (-τ) = ((2 : ℝ) ^ (-τ)) ^ k := by
        have h2nonneg : (0 : ℝ) ≤ (2 : ℝ) := by norm_num
        calc
          ((2 : ℝ) ^ (k : ℝ)) ^ (-τ) = (2 : ℝ) ^ ((k : ℝ) * (-τ)) := by
            exact (Real.rpow_mul (x := (2 : ℝ)) (y := (k : ℝ)) (z := -τ)
              h2nonneg).symm
          _ = (2 : ℝ) ^ ((-τ) * (k : ℝ)) := by ring_nf
          _ = ((2 : ℝ) ^ (-τ)) ^ (k : ℝ) := by
            exact Real.rpow_mul (x := (2 : ℝ)) (y := -τ) (z := (k : ℝ)) h2nonneg
          _ = ((2 : ℝ) ^ (-τ)) ^ k := by
            simp [Real.rpow_natCast]
      calc
        r0 ^ (-τ) * (((2 : ℝ) ^ (k : ℝ)) ^ (-τ))
            = (r0⁻¹ : ℝ) ^ τ * (((2 : ℝ) ^ (k : ℝ)) ^ (-τ)) := by
              rw [hr0']
        _ = (r0⁻¹ : ℝ) ^ τ * ((2 : ℝ) ^ (-τ)) ^ k := by
              rw [h2']
lemma two_rpow_sub_eq_mul_neg (ρ τ : ℝ) :
    (2 : ℝ) ^ (ρ - τ) = (2 : ℝ) ^ ρ * (2 : ℝ) ^ (-τ) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  calc
    (2 : ℝ) ^ (ρ - τ) = (2 : ℝ) ^ (ρ + (-τ)) := by ring_nf
    _ = (2 : ℝ) ^ ρ * (2 : ℝ) ^ (-τ) := by
      simp [Real.rpow_add h2pos]
lemma two_rpow_sub_pow_eq_mul_pow (ρ τ : ℝ) (k : ℕ) :
    ((2 : ℝ) ^ (ρ - τ)) ^ k =
      ((2 : ℝ) ^ ρ) ^ k * (((2 : ℝ) ^ (-τ)) ^ k) := by
  simp [two_rpow_sub_eq_mul_neg, mul_pow]
lemma dyadic_growth_inv_term_eq (C L M r0 ρ τ : ℝ) (k : ℕ) (hr0 : 0 ≤ r0) :
    ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) *
        ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
      = (((C / L) * M) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (ρ - τ)) ^ k := by
  have hrk_inv :
      (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ =
        (r0⁻¹ : ℝ) ^ τ * (((2 : ℝ) ^ (-τ)) ^ k) :=
    inv_dyadicRadius_rpow_eq r0 τ k hr0
  rw [hrk_inv, two_rpow_sub_pow_eq_mul_pow]
  ac_rfl
lemma dyadic_trailing_inv_term_le (C L r0 τ : ℝ) (k : ℕ) (hr0 : 0 ≤ r0) :
    (C / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
      ≤ (((C / L) + 1) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (-τ)) ^ k := by
  rw [inv_dyadicRadius_rpow_eq r0 τ k hr0]
  have hcoeff : C / L ≤ C / L + 1 := by linarith
  have hr0Inv_nonneg : 0 ≤ (r0⁻¹ : ℝ) ^ τ :=
    Real.rpow_nonneg (inv_nonneg.2 hr0) _
  have hmul :
      (C / L) * ((r0⁻¹ : ℝ) ^ τ)
        ≤ ((C / L) + 1) * ((r0⁻¹ : ℝ) ^ τ) :=
    mul_le_mul_of_nonneg_right hcoeff hr0Inv_nonneg
  have hqpow_nonneg : 0 ≤ ((2 : ℝ) ^ (-τ)) ^ k :=
    pow_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)) _
  have := mul_le_mul_of_nonneg_right hmul hqpow_nonneg
  simpa [mul_assoc, mul_left_comm, mul_comm] using this
lemma dyadic_growth_mass_mul_inv_le_geometric {C L M X T Ctrail r0 ρ τ : ℝ} {k : ℕ}
    (hL : 0 < L) (hC : 0 ≤ C) (hr0 : 0 ≤ r0)
    (hX : X ≤ M * ((2 : ℝ) ^ ρ) ^ k)
    (hT : T ≤ ((C * X + Ctrail) / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)) :
    T ≤ (((C / L) * M) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (ρ - τ)) ^ k
        + (((Ctrail / L) + 1) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (-τ)) ^ k := by
  have hmul : C * X ≤ C * (M * ((2 : ℝ) ^ ρ) ^ k) :=
    mul_le_mul_of_nonneg_left hX hC
  have hnum : C * X + Ctrail ≤ C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail :=
    add_le_add hmul le_rfl
  have hdiv :
      (C * X + Ctrail) / L ≤ (C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail) / L :=
    div_le_div_of_nonneg_right hnum hL.le
  have h2k_nonneg : 0 ≤ (2 : ℝ) ^ (k : ℝ) :=
    le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (k : ℝ))
  have hrk_nonneg : 0 ≤ r0 * (2 : ℝ) ^ (k : ℝ) :=
    mul_nonneg hr0 h2k_nonneg
  have hfactor_nonneg : 0 ≤ ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ) :=
    Real.rpow_nonneg (inv_nonneg.2 hrk_nonneg) τ
  have hmul' :=
    mul_le_mul_of_nonneg_right hdiv hfactor_nonneg
  have hdecomp :
      ((C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail) / L) *
          ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
        =
        ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) *
            ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
          + ((Ctrail / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)) := by
    let Y : ℝ := (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ
    have :
        ((C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail) / L) * Y
          = ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) * Y
            + ((Ctrail / L) * Y) := by
      ring
    simpa [Y]
  have hpre :
      T ≤ ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) *
            ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
          + ((Ctrail / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)) :=
    hT.trans (hmul'.trans_eq hdecomp)
  have hA := le_of_eq (dyadic_growth_inv_term_eq C L M r0 ρ τ k hr0)
  have hB := dyadic_trailing_inv_term_le Ctrail L r0 τ k hr0
  exact hpre.trans (by
    simpa [mul_assoc, mul_left_comm, mul_comm] using add_le_add hA hB)
lemma two_geometric_shift_add (A B q qσ : ℝ) (k k0 : ℕ) :
    A * q ^ (k + k0) + B * qσ ^ (k + k0)
      = (A * q ^ k0) * q ^ k + (B * qσ ^ k0) * qσ ^ k := by
  rw [pow_add, pow_add]
  ac_rfl
end Real
end
end
end
section
section
noncomputable section
open Filter Topology Set Complex
open scoped BigOperators Topology
namespace Complex.Hadamard
open scoped Real
noncomputable def divisorMassClosedBall₀ (f : ℂ → ℂ) (R : ℝ) : ℝ :=
  Function.locallyFinsuppWithin.massClosedBall₀ (MeromorphicOn.divisor f (Set.univ : Set ℂ)) R
lemma divisorMassClosedBall₀_le_of_growth {f : ℂ → ℂ} {ρ C : ℝ}
    (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ)
    {R : ℝ} (hR : 1 ≤ R) :
    divisorMassClosedBall₀ f R
      ≤ (C * (1 + |2 * R|) ^ ρ + |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) /
          Real.log 2 := by
  simpa [divisorMassClosedBall₀] using
    (Function.locallyFinsuppWithin.massClosedBall₀_divisor_le_of_log_growth
      (f := f) (ρ := ρ) (C := C) hf hC hR)
lemma exists_r0_le_norm_divisorZeroIndex₀_val {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0) :
    ∃ r0 : ℝ, 0 < r0 ∧
      ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), r0 ≤ ‖divisorZeroIndex₀_val p‖ := by
  classical
  set U : Set ℂ := (Set.univ : Set ℂ)
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have hDnonneg : 0 ≤ D := by
    simpa [D, U] using (Differentiable.divisor_nonneg (f := f) hf)
  have hzero : ∀ p : divisorZeroIndex₀ f U, f (divisorZeroIndex₀_val p) = 0 := by
    intro p
    set z : ℂ := divisorZeroIndex₀_val p
    have hneTop : meromorphicOrderAt f z ≠ ⊤ := by
      have hzAnal : AnalyticAt ℂ f z := hf.analyticAt z
      have hzA : analyticOrderAt f z ≠ ⊤ :=
        analyticOrderAt_ne_top_of_exists_ne_zero (f := f) (hf := hf) hnot (z := z)
      intro htop
      have hm : meromorphicOrderAt f z = (analyticOrderAt f z).map (↑) :=
        hzAnal.meromorphicOrderAt_eq (𝕜 := ℂ)
      cases h : analyticOrderAt f z with
      | top =>
          exact hzA (by simp [h])
      | coe n =>
          have : (analyticOrderAt f z).map (↑) ≠ (⊤ : WithTop ℤ) := by
            simp [h]
          exact this (by simpa [hm] using htop)
    have hmon : MeromorphicOn f U := by
      intro w hw; exact (hf.analyticAt w).meromorphicAt
    have hdiv : MeromorphicOn.divisor f U z = (meromorphicOrderAt f z).untop₀ := by
      simpa [U] using (MeromorphicOn.divisor_apply (f := f) (U := U) (z := z) hmon (by aesop))
    have hDz : MeromorphicOn.divisor f U z ≠ 0 := by
      have hzsup : z ∈ (MeromorphicOn.divisor f U).support := by
        simp [z]
      simpa [Function.mem_support] using hzsup
    have hposZ : (0 : ℤ) < (meromorphicOrderAt f z).untop₀ := by
      have hge0 : 0 ≤ (meromorphicOrderAt f z).untop₀ := by
        have : 0 ≤ MeromorphicOn.divisor f U z := by
          simpa [D, U, z] using hDnonneg z
        simpa [hdiv] using this
      have hne0 : (meromorphicOrderAt f z).untop₀ ≠ 0 := by
        simpa [hdiv] using hDz
      exact lt_of_le_of_ne hge0 (by simpa [eq_comm] using hne0)
    have hpos : (0 : WithTop ℤ) < meromorphicOrderAt f z := by
      have : (0 : WithTop ℤ) < ((meromorphicOrderAt f z).untop₀ : WithTop ℤ) :=
        WithTop.coe_lt_coe.2 hposZ
      simpa [WithTop.coe_untop₀_of_ne_top hneTop] using this
    have htend0 : Tendsto f (𝓝[≠] z) (𝓝 (0 : ℂ)) :=
      tendsto_zero_of_meromorphicOrderAt_pos (f := f) (x := z) hpos
    have hcontz : ContinuousAt f z := (hf z).continuousAt
    have htendz : Tendsto f (𝓝[≠] z) (𝓝 (f z)) :=
      (hcontz.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z))
    exact tendsto_nhds_unique htendz htend0
  by_cases h0 : f 0 = 0
  · have hD0 : D 0 ≠ 0 := by
      have hmero0 : MeromorphicAt f (0 : ℂ) := (hf.analyticAt 0).meromorphicAt
      have hneTop0 : meromorphicOrderAt f (0 : ℂ) ≠ ⊤ := by
        have hA0 : analyticOrderAt f (0 : ℂ) ≠ ⊤ :=
          analyticOrderAt_ne_top_of_exists_ne_zero (f := f) (hf := hf) hnot (z := 0)
        intro htop
        have hm : meromorphicOrderAt f (0 : ℂ) = (analyticOrderAt f (0 : ℂ)).map (↑) :=
          (hf.analyticAt 0).meromorphicOrderAt_eq (𝕜 := ℂ)
        cases h : analyticOrderAt f (0 : ℂ) with
        | top => exact absurd h hA0
        | coe n =>
            have : (analyticOrderAt f (0 : ℂ)).map (↑) ≠ (⊤ : WithTop ℤ) := by
              simp [h]
            exact this (by simpa [hm] using htop)
      have htend0 : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        have hcont0 : ContinuousAt f (0 : ℂ) := (hf 0).continuousAt
        have : Tendsto f (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by simpa [h0] using hcont0.tendsto
        exact this.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 (0 : ℂ))
      have hpos0 : (0 : WithTop ℤ) < meromorphicOrderAt f (0 : ℂ) :=
        (tendsto_zero_iff_meromorphicOrderAt_pos hmero0).1 htend0
      have hpos0' : (0 : ℤ) < (meromorphicOrderAt f (0 : ℂ)).untop₀ := by
        have : (0 : WithTop ℤ) < ((meromorphicOrderAt f (0 : ℂ)).untop₀ : WithTop ℤ) := by
          simpa [WithTop.coe_untop₀_of_ne_top hneTop0] using hpos0
        simpa using (WithTop.coe_lt_coe.1 this)
      have hdiv0 : D 0 = (meromorphicOrderAt f (0 : ℂ)).untop₀ := by
        have hmon : MeromorphicOn f U := by
          intro w hw; exact (hf.analyticAt w).meromorphicAt
        simpa [D, U] using
          (MeromorphicOn.divisor_apply (f := f) (U := U) (z := (0 : ℂ))
            hmon (by aesop))
      exact by
        have : (meromorphicOrderAt f (0 : ℂ)).untop₀ ≠ 0 := ne_of_gt hpos0'
        simpa [hdiv0] using this
    have hmem0 : (0 : ℂ) ∈ D.support := by
      simp [Function.mem_support, hD0]
    have hdisc : IsDiscrete D.support := by
      simpa [D] using (D.discreteSupport)
    rcases Metric.exists_ball_inter_eq_singleton_of_mem_discrete hdisc hmem0 with ⟨r0, hr0pos, hr0⟩
    refine ⟨r0, hr0pos, ?_⟩
    intro p
    have hp : divisorZeroIndex₀_val p ∈ D.support := by
      simp [D, divisorZeroIndex₀_val_mem_divisor_support (f := f) (U := U) p]
    have hnotBall : divisorZeroIndex₀_val p ∉ Metric.ball (0 : ℂ) r0 := by
      intro hball
      have : divisorZeroIndex₀_val p ∈ Metric.ball (0 : ℂ) r0 ∩ D.support := ⟨hball, hp⟩
      have : divisorZeroIndex₀_val p ∈ ({(0 : ℂ)} : Set ℂ) := by simp [hr0] at this
      have : divisorZeroIndex₀_val p = 0 := by simp [Set.mem_singleton_iff] at this
      exact (divisorZeroIndex₀_val_ne_zero p) this
    have : r0 ≤ ‖divisorZeroIndex₀_val p‖ := by
      have : ¬ ‖divisorZeroIndex₀_val p‖ < r0 := by
        intro hlt
        exact hnotBall (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
      exact le_of_not_gt this
    exact this
  · have hcont0 : ContinuousAt f (0 : ℂ) := (hf 0).continuousAt
    have hne : ∀ᶠ z in 𝓝 (0 : ℂ), f z ≠ 0 := hcont0.eventually_ne h0
    rcases Metric.mem_nhds_iff.1 hne with ⟨r0, hr0pos, hr0⟩
    refine ⟨r0, hr0pos, ?_⟩
    intro p
    have : ¬ ‖divisorZeroIndex₀_val p‖ < r0 := by
      intro hlt
      have hzball : divisorZeroIndex₀_val p ∈ Metric.ball (0 : ℂ) r0 := by
        simpa [Metric.mem_ball, dist_zero_right] using hlt
      have : f (divisorZeroIndex₀_val p) ≠ 0 := hr0 hzball
      exact this (hzero p)
    exact le_of_not_gt this
open scoped BigOperators
lemma card_ball_le_divisorMassClosedBall₀
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R : ℝ} (hR : 0 < R) :
    (Nat.card {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) // ‖divisorZeroIndex₀_val p‖ ≤ R} : ℝ)
      ≤ divisorMassClosedBall₀ f R := by
  set U : Set ℂ := (Set.univ : Set ℂ)
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  haveI :
      Fintype {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} := by
    have : Finite {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} := by
      have : Metric.closedBall (0 : ℂ) R ⊆ U := by simp [U]
      simpa using (finite_divisorZeroIndex₀_subtype_norm_le (f := f) (U := U) (B := R) this)
    exact Fintype.ofFinite _
  have hDnonneg : 0 ≤ D := by
    simpa [D, U] using (Differentiable.divisor_nonneg (f := f) hf)
  let SR : Finset ℂ :=
    (Function.locallyFinsuppWithin.finiteSupport (Function.locallyFinsuppWithin.toClosedBall R D)
          (isCompact_closedBall (0 : ℂ) |R|)).toFinset
  let S : Finset ℂ := SR.filter fun z : ℂ => z ≠ 0
  let T : Type :=
    Σ z : S, Fin (Int.toNat (D z.1))
  let φ :
      {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} → T := fun p =>
    let z0 : ℂ := divisorZeroIndex₀_val p.1
    have hz0_memSR : z0 ∈ SR := by
      have hz0_norm : ‖z0‖ ≤ |R| := by
        have : ‖z0‖ ≤ R := p.2
        simpa [abs_of_pos hR] using this
      have hz0_support : z0 ∈ (Function.locallyFinsuppWithin.toClosedBall R D).support := by
        have hz0_suppD : z0 ∈ D.support := by
          simp [z0, D]
        exact Function.locallyFinsuppWithin.mem_toClosedBall_support_of_mem_support_of_norm_le_abs
          hz0_suppD hz0_norm
      exact (Set.Finite.mem_toFinset
        (Function.locallyFinsuppWithin.finiteSupport
          (Function.locallyFinsuppWithin.toClosedBall R D)
            (isCompact_closedBall (0 : ℂ) |R|))).2 hz0_support
    have hz0_ne0 : z0 ≠ 0 := divisorZeroIndex₀_val_ne_zero p.1
    have hz0_memS : z0 ∈ S := Finset.mem_filter.2 ⟨hz0_memSR, hz0_ne0⟩
    ⟨⟨z0, hz0_memS⟩, by
        simpa [z0, divisorZeroIndex₀_val, D] using p.1.1.2⟩
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    have hσ := (Sigma.mk.inj_iff).1 hpq
    have hzS : (φ p).1 = (φ q).1 := hσ.1
    have hz : divisorZeroIndex₀_val p.1 = divisorZeroIndex₀_val q.1 := by
      simpa [φ] using congrArg Subtype.val hzS
    apply Subtype.ext
    apply Subtype.ext
    apply Sigma.ext
    · exact hz
    · simpa [φ] using hσ.2
  have hcard_le :
      Fintype.card {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} ≤ Fintype.card T :=
    Fintype.card_le_of_injective φ hφ_inj
  have hT_card :
      (Fintype.card T : ℝ) =
        (S.sum fun z : ℂ => (Int.toNat (D z) : ℝ)) := by
    have hNat :
        Fintype.card T = ∑ z : S, Int.toNat (D z.1) := by
      have h1 :
          Fintype.card T = ∑ z : S, Fintype.card (Fin (Int.toNat (D z.1))) := by
        change Fintype.card (Sigma (fun z : S => Fin (Int.toNat (D z.1))))
            = ∑ z : S, Fintype.card (Fin (Int.toNat (D z.1)))
        exact (Fintype.card_sigma (ι := S) (α := fun z : S => Fin (Int.toNat (D z.1))))
      simpa using h1
    have hR :
        (Fintype.card T : ℝ) = ∑ z : S, (Int.toNat (D z.1) : ℝ) := by
      exact_mod_cast hNat
    have hR' :
        (Fintype.card T : ℝ) = S.attach.sum (fun z : S => (Int.toNat (D z.1) : ℝ)) := by
      simpa [Finset.univ_eq_attach] using hR
    calc
      (Fintype.card T : ℝ) = S.attach.sum (fun z : S => (Int.toNat (D z.1) : ℝ)) := hR'
      _ = S.sum (fun z : ℂ => (Int.toNat (D z) : ℝ)) := by
            simpa using (Finset.sum_attach (s := S) (f := fun z : ℂ => (Int.toNat (D z) : ℝ)))
  have htoNat_le : ∀ z ∈ S, (Int.toNat (D z) : ℝ) ≤ (D z : ℝ) := by
    intro z hz
    have hDz_nonneg : 0 ≤ D z := by simpa [D] using hDnonneg z
    have hEqZ : ((Int.toNat (D z) : ℕ) : ℤ) = D z := by
      simpa using (Int.toNat_of_nonneg hDz_nonneg)
    have hEqR : (Int.toNat (D z) : ℝ) = (D z : ℝ) := by
      exact_mod_cast hEqZ
    exact le_of_eq hEqR
  calc
    (Nat.card {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} : ℝ)
        = (Fintype.card {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} : ℝ) := by
          simp [Nat.card_eq_fintype_card]
    _ ≤ (Fintype.card T : ℝ) := by exact_mod_cast hcard_le
    _ = S.sum (fun z : ℂ => (Int.toNat (D z) : ℝ)) := hT_card
    _ ≤ S.sum (fun z : ℂ => (D z : ℝ)) := by
      refine Finset.sum_le_sum ?_
      intro z hz
      exact htoNat_le z hz
    _ = divisorMassClosedBall₀ f R := by
      rfl
lemma card_subtype_le_divisorMassClosedBall₀_of_norm_le
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {s : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ))} [Fintype s]
    {R : ℝ} (hR : 0 < R) (hs : ∀ p : s, ‖divisorZeroIndex₀_val p.1‖ ≤ R) :
    (Fintype.card s : ℝ) ≤ divisorMassClosedBall₀ f R := by
  let Aball : Type :=
    {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) // ‖divisorZeroIndex₀_val p‖ ≤ R}
  haveI : Fintype Aball := by
    have : Finite Aball := by
      have : Metric.closedBall (0 : ℂ) R ⊆ (Set.univ : Set ℂ) := by simp
      simpa [Aball] using
        (finite_divisorZeroIndex₀_subtype_norm_le (f := f) (U := (Set.univ : Set ℂ))
          (B := R) this)
    exact Fintype.ofFinite _
  have hinj : Function.Injective (fun p : s => (⟨p.1, hs p⟩ : Aball)) := by
    intro p q hpq
    apply Subtype.ext
    exact congrArg (fun x : Aball => x.1) hpq
  have hcard_le : Fintype.card s ≤ Fintype.card Aball :=
    Fintype.card_le_of_injective _ hinj
  have hAball : (Nat.card Aball : ℝ) ≤ divisorMassClosedBall₀ f R := by
    simpa [Aball] using card_ball_le_divisorMassClosedBall₀ (f := f) hf hR
  calc
    (Fintype.card s : ℝ) ≤ (Fintype.card Aball : ℝ) := by exact_mod_cast hcard_le
    _ = (Nat.card Aball : ℝ) := by simp [Nat.card_eq_fintype_card]
    _ ≤ divisorMassClosedBall₀ f R := hAball
lemma divisorZeroIndex₀_dyadicShell_upper_bound
    {f : ℂ → ℂ} {r0 : ℝ}
    (hr0pos : 0 < r0)
    (hr0 : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), r0 ≤ ‖divisorZeroIndex₀_val p‖)
    {k : ℕ} {p : divisorZeroIndex₀ f (Set.univ : Set ℂ)}
    (hp : ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊ = k) :
    ‖divisorZeroIndex₀_val p‖ ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1) := by
  exact Real.dyadicShell_upper_bound (r0 := r0) (x := ‖divisorZeroIndex₀_val p‖)
    hr0pos (hr0 p) hp
lemma divisorZeroIndex₀_dyadicShell_lower_bound
    {f : ℂ → ℂ} {r0 : ℝ}
    (hr0pos : 0 < r0)
    (hr0 : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), r0 ≤ ‖divisorZeroIndex₀_val p‖)
    {k : ℕ} {p : divisorZeroIndex₀ f (Set.univ : Set ℂ)}
    (hp : ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊ = k) :
    r0 * (2 : ℝ) ^ (k : ℝ) ≤ ‖divisorZeroIndex₀_val p‖ := by
  exact Real.dyadicShell_lower_bound (r0 := r0) (x := ‖divisorZeroIndex₀_val p‖)
    hr0pos (hr0 p) hp
lemma finite_divisorZeroIndex₀_dyadicShell
    {f : ℂ → ℂ} {r0 : ℝ}
    (hr0pos : 0 < r0)
    (hr0 : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), r0 ≤ ‖divisorZeroIndex₀_val p‖)
    (k : ℕ) :
    ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
      ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊ = k} : Set _).Finite := by
  have hsub :
      {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
        ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊ = k} ⊆
        {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
          ‖divisorZeroIndex₀_val p‖ ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1)} := by
    intro p hp
    exact divisorZeroIndex₀_dyadicShell_upper_bound hr0pos hr0 hp
  have hfin :
      ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
        ‖divisorZeroIndex₀_val p‖ ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1)} : Set _).Finite := by
    have :
        Metric.closedBall (0 : ℂ) (r0 * (2 : ℝ) ^ ((k : ℝ) + 1)) ⊆
          (Set.univ : Set ℂ) := by
      simp
    simpa using
      (divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ))
        (B := r0 * (2 : ℝ) ^ ((k : ℝ) + 1)) this)
  exact hfin.subset hsub
lemma tsum_divisorZeroIndex₀_dyadicShell_inv_rpow_le_geometric_of_growth
    {f : ℂ → ℂ} {ρ τ r0 Cgrow : ℝ}
    (hρ : 0 ≤ ρ) (hτpos : 0 < τ) (hf : Differentiable ℂ f)
    (hCgrow_pos : 0 < Cgrow)
    (hCgrow : ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ Cgrow * (1 + ‖z‖) ^ ρ)
    (hr0pos : 0 < r0)
    (hr0 : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
      r0 ≤ ‖divisorZeroIndex₀_val p‖)
    (k : ℕ) (hk_ge_one : 1 ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1)) :
    let kfun : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℕ :=
      fun p => ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊
    let S : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := {p | kfun p = k}
    let Ctrail : ℝ := |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    let A : ℝ := ((Cgrow / Real.log 2) * (1 + 4 * r0) ^ ρ) * (r0⁻¹) ^ τ
    let B : ℝ := ((Ctrail / Real.log 2) + 1) * (r0⁻¹) ^ τ
    let q : ℝ := (2 : ℝ) ^ (ρ - τ)
    let qσ : ℝ := (2 : ℝ) ^ (-τ)
    (∑' p : S, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ) ≤ A * q ^ k + B * qσ ^ k := by
  classical
  intro kfun S Ctrail A B q qσ
  let rk : ℝ := r0 * (2 : ℝ) ^ (k : ℝ)
  let Rk : ℝ := r0 * (2 : ℝ) ^ ((k : ℝ) + 1)
  have hrk_pos : 0 < rk := mul_pos hr0pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hrk0 : 0 ≤ rk := le_of_lt hrk_pos
  haveI : Finite S := by
    simpa [S, kfun] using (finite_divisorZeroIndex₀_dyadicShell
      (f := f) hr0pos hr0 k).to_subtype
  haveI : Fintype S := Fintype.ofFinite S
  have hk_upper : ∀ p : S, ‖divisorZeroIndex₀_val p.1‖ ≤ Rk := by
    intro p
    have hk' : kfun p.1 = k := p.2
    simpa [Rk, kfun] using
      divisorZeroIndex₀_dyadicShell_upper_bound (f := f) hr0pos hr0 hk'
  have hk_lower : ∀ p : S, rk ≤ ‖divisorZeroIndex₀_val p.1‖ := by
    intro p
    have hk' : kfun p.1 = k := p.2
    simpa [rk, kfun] using
      divisorZeroIndex₀_dyadicShell_lower_bound (f := f) hr0pos hr0 hk'
  have htsum_le :
      (∑' p : S, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ)
        ≤ (Fintype.card S : ℝ) * (rk⁻¹ ^ τ) := by
    exact Real.tsum_inv_rpow_le_card_mul_of_lower_bound
      (a := fun p : S => ‖divisorZeroIndex₀_val p.1‖)
      hrk_pos hτpos (fun _ => norm_nonneg _) hk_lower
  have hmass_le_growth :
      divisorMassClosedBall₀ f Rk
        ≤ (Cgrow * (1 + |2 * Rk|) ^ ρ + Ctrail) / (Real.log 2) := by
    simpa [Ctrail, Rk] using
      (divisorMassClosedBall₀_le_of_growth (f := f) (ρ := ρ) (C := Cgrow) hf hCgrow
        (R := Rk) hk_ge_one)
  have hcard_le_mass :
      (Fintype.card S : ℝ) ≤ divisorMassClosedBall₀ f Rk := by
    have hRk_pos : 0 < Rk := lt_of_lt_of_le (by norm_num) hk_ge_one
    exact card_subtype_le_divisorMassClosedBall₀_of_norm_le (f := f) hf hRk_pos hk_upper
  have htsum' :
      (∑' p : S, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ)
        ≤ ((Cgrow * (1 + |2 * Rk|) ^ ρ + Ctrail) / (Real.log 2)) * (rk⁻¹ ^ τ) := by
    have hcard_le_growth :
        (Fintype.card S : ℝ) ≤
          (Cgrow * (1 + |2 * Rk|) ^ ρ + Ctrail) / (Real.log 2) :=
      le_trans hcard_le_mass hmass_le_growth
    exact le_trans htsum_le <|
      mul_le_mul_of_nonneg_right hcard_le_growth (Real.rpow_nonneg (inv_nonneg.2 hrk0) τ)
  have hpow_bound :
      (1 + |2 * Rk|) ^ ρ ≤ (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
    simpa [Rk] using
      Real.one_add_abs_two_mul_dyadicRadius_rpow_le (r0 := r0) (ρ := ρ) k hr0pos hρ
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  simpa [A, B, q, qσ, rk, Ctrail, mul_assoc, mul_left_comm, mul_comm] using
    Real.dyadic_growth_mass_mul_inv_le_geometric
      (C := Cgrow) (L := Real.log 2) (M := (1 + 4 * r0) ^ ρ)
      (X := (1 + |2 * Rk|) ^ ρ)
      (T := ∑' p : S, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ)
      (Ctrail := Ctrail) (r0 := r0) (ρ := ρ) (τ := τ) (k := k)
      hlog2pos hCgrow_pos.le hr0pos.le hpow_bound
      (by simpa [rk] using htsum')
theorem summable_norm_inv_rpow_divisorZeroIndex₀_of_growth {f : ℂ → ℂ} {ρ τ : ℝ}
    (hρ : 0 ≤ ρ) (hτ : ρ < τ) (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) := by
  rcases hgrowth with ⟨Cgrow, hCgrow_pos, hCgrow⟩
  have hτpos : 0 < τ := lt_of_le_of_lt hρ hτ
  rcases exists_r0_le_norm_divisorZeroIndex₀_val (f := f) hf hnot with ⟨r0, hr0pos, hr0⟩
  have hr0ne : (r0 : ℝ) ≠ 0 := ne_of_gt hr0pos
  let kfun : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℕ :=
    fun p => ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊
  let S : ℕ → Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)) :=
    fun k => {p | kfun p = k}
  have hS : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), ∃! k : ℕ, p ∈ S k := by
    intro p
    refine ⟨kfun p, ?_, ?_⟩
    · simp [S]
    · intro k hk
      simpa [S] using hk.symm
  have hnonneg : 0 ≤ fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ := by
    intro p
    exact Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _
  have hSk_summable : ∀ k : ℕ, Summable fun p : S k => ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ := by
    intro k
    haveI : Finite (S k) := by
      simpa [S, kfun] using (finite_divisorZeroIndex₀_dyadicShell
        (f := f) hr0pos hr0 k).to_subtype
    exact Summable.of_finite
  have hshell_summable :
      Summable fun k : ℕ => ∑' p : S k, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ := by
    let q : ℝ := (2 : ℝ) ^ (ρ - τ)
    let qσ : ℝ := (2 : ℝ) ^ (-τ)
    have hq_nonneg : 0 ≤ q := le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
    have hq_lt_one : q < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (x := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2)
        (sub_neg.2 hτ)
    have hqσ_nonneg : 0 ≤ qσ := le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
    have hqσ_lt_one : qσ < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (x := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2)
        (by simpa using (neg_neg_of_pos hτpos))
    have hgeom_q : Summable (fun k : ℕ => q ^ k) :=
      summable_geometric_of_lt_one hq_nonneg hq_lt_one
    have hgeom_qσ : Summable (fun k : ℕ => qσ ^ k) :=
      summable_geometric_of_lt_one hqσ_nonneg hqσ_lt_one
    let Ctrail : ℝ := |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    let A : ℝ := ((Cgrow / Real.log 2) * (1 + 4 * r0) ^ ρ) * (r0⁻¹) ^ τ
    let B : ℝ := ((Ctrail / Real.log 2) + 1) * (r0⁻¹) ^ τ
    rcases Real.exists_nat_le_two_pow (1 / r0) with ⟨k0, hk0⟩
    let A0 : ℝ := A * q ^ k0
    let B0 : ℝ := B * qσ ^ k0
    have hmajor : Summable (fun k : ℕ => A0 * q ^ k + B0 * qσ ^ k) :=
      (hgeom_q.mul_left A0).add (hgeom_qσ.mul_left B0)
    have hshell_summable_shift :
        Summable fun k : ℕ => ∑' p : S (k + k0), ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ := by
      refine hmajor.of_nonneg_of_le
        (fun k => by
          have : ∀ p : S (k + k0), 0 ≤ ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ := by
            intro p; exact Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _
          exact tsum_nonneg this)
        (fun k => by
          let kk : ℕ := k + k0
          let Rk : ℝ := r0 * (2 : ℝ) ^ ((kk : ℝ) + 1)
          have hRk_ge_one : (1 : ℝ) ≤ Rk := by
            have hkk : k0 ≤ kk + 1 := by
              simp [kk, Nat.add_assoc, Nat.add_comm]
            simpa [Rk] using
              Real.one_le_dyadicRadius_succ_of_inv_le_two_pow hr0pos hk0 hkk
          have hmain :
              (∑' p : S kk, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ) ≤ A * q ^ kk + B * qσ ^ kk := by
            simpa [S, kfun, Ctrail, A, B, q, qσ] using
              tsum_divisorZeroIndex₀_dyadicShell_inv_rpow_le_geometric_of_growth
                (f := f) (ρ := ρ) (τ := τ) hρ hτpos hf hCgrow_pos hCgrow hr0pos hr0 kk hRk_ge_one
          have : A * q ^ kk + B * qσ ^ kk = A0 * q ^ k + B0 * qσ ^ k := by
            simpa [A0, B0, kk] using Real.two_geometric_shift_add A B q qσ k k0
          simpa [kk] using (hmain.trans_eq this)
        )
    exact (summable_nat_add_iff k0).1 hshell_summable_shift
  have hpart :=
    (summable_partition (f := fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
        ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) hnonneg (s := S) hS)
  exact (hpart.2 ⟨hSk_summable, hshell_summable⟩)
theorem summable_norm_inv_pow_divisorZeroIndex₀_of_growth {f : ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (Nat.floor ρ + 1)) := by
  have hτ : ρ < (Nat.floor ρ + 1 : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (a := ρ))
  have hs :=
    summable_norm_inv_rpow_divisorZeroIndex₀_of_growth (f := f) (ρ := ρ)
      (τ := (Nat.floor ρ + 1 : ℝ)) hρ hτ hf hnot hgrowth
  exact hs.congr fun p => by
    have hcast : ((Nat.floor ρ : ℝ) + 1) = ((Nat.floor ρ + 1 : ℕ) : ℝ) := by
      norm_num
    rw [hcast, Real.rpow_natCast]
end Complex.Hadamard
end
end
end
section
section
noncomputable section
open Set Filter Asymptotics
open scoped Topology BigOperators
namespace Complex.Hadamard
def EntireOfOrderAtMost (ρ : ℝ) (f : ℂ → ℂ) : Prop :=
    Differentiable ℂ f ∧ ∀ ε : ℝ, 0 < ε →
  ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε))
namespace EntireOfOrderAtMost
theorem differentiable {ρ : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f) :
    Differentiable ℂ f :=
  h.1
theorem exists_bound {ρ ε : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε)) :=
  h.2 ε hε
theorem exists_log_growth {ρ τ : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f)
    (hτ : ρ < τ) (hτ_nonneg : 0 ≤ τ) :
    ∃ C' > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C' * (1 + ‖z‖) ^ τ := by
  rcases h.exists_bound (sub_pos.2 hτ) with ⟨C, hCpos, hC⟩
  have hnorm : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) := by
    intro z
    simpa [sub_add_cancel] using (hC z)
  exact Real.log_growth_of_norm_le_exp_mul_rpow (f := f)
    (r := fun z : ℂ => 1 + ‖z‖) hCpos hτ_nonneg
    (fun z => by linarith [norm_nonneg z]) hnorm
theorem summable_norm_inv_pow_divisorZeroIndex₀ {ρ : ℝ} {f : ℂ → ℂ}
    (h : EntireOfOrderAtMost ρ f) (hρ : 0 ≤ ρ) (hnot : ∃ z : ℂ, f z ≠ 0) :
    Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (Nat.floor ρ + 1)) := by
  rcases Real.exists_between_self_and_floor_add_one_same_floor hρ with
    ⟨τ, hτ, _hτ_lt, hτ_nonneg, hfloorτ⟩
  have hgrowthτ :
      ∃ C' > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C' * (1 + ‖z‖) ^ τ :=
    h.exists_log_growth hτ hτ_nonneg
  have hsummable :=
    summable_norm_inv_pow_divisorZeroIndex₀_of_growth
      (f := f) (ρ := τ) hτ_nonneg h.differentiable hnot hgrowthτ
  simpa [hfloorτ] using hsummable
end EntireOfOrderAtMost
class HadamardBound : Prop where
  bound {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hnot : ∃ z : ℂ, f z ≠ 0)
    (horder : EntireOfOrderAtMost ρ f) :
    ∃ (P : Polynomial ℂ),
      P.degree ≤ Nat.floor ρ ∧
      ∀ z : ℂ,
        f z =
          Complex.exp (Polynomial.eval z P) *
            z ^ (analyticOrderNatAt f 0) *
            divisorCanonicalProduct (Nat.floor ρ) f (Set.univ : Set ℂ) z
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem hadamard_factorization_of_order {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hnot : ∃ z : ℂ, f z ≠ 0)
    (horder : EntireOfOrderAtMost ρ f) :
    ∃ (P : Polynomial ℂ),
      P.degree ≤ Nat.floor ρ ∧
      ∀ z : ℂ,
        f z =
          Complex.exp (Polynomial.eval z P) *
            z ^ (analyticOrderNatAt f 0) *
            divisorCanonicalProduct (Nat.floor ρ) f (Set.univ : Set ℂ) z := h2Hadamard.bound hρ hnot horder
end
end Complex.Hadamard
end
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem symmetricCompletedLFunction_entireOfOrderAtMost_one
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    Complex.Hadamard.EntireOfOrderAtMost (1 : Real)
      (symmetricCompletedLFunction chi) := by
  refine ⟨differentiable_symmetricCompletedLFunction hchi, ?_⟩
  intro epsilon hEpsilon
  have hInverseNe : chi⁻¹ ≠ 1 := by
    intro hInverse
    apply hchi
    calc
      chi = (chi⁻¹)⁻¹ := by simp
      _ = (1 : DirichletCharacter Complex N)⁻¹ := congrArg Inv.inv hInverse
      _ = 1 := by simp
  obtain ⟨Cchi, hCchiPos, hRightChi⟩ :=
    symmetricCompletedLFunction_rightHalfPlane_order_bound chi hchi epsilon hEpsilon
  obtain ⟨Cinv, hCinvPos, hRightInv⟩ :=
    symmetricCompletedLFunction_rightHalfPlane_order_bound chi⁻¹ hInverseNe epsilon hEpsilon
  have hContinuous : ContinuousOn (symmetricCompletedLFunction chi)
      (Metric.closedBall (0 : Complex) 4) :=
    (differentiable_symmetricCompletedLFunction hchi).continuous.continuousOn
  obtain ⟨M, hMNonneg, hM⟩ := Complex.exists_norm_bound_on_closedBall hContinuous
  let exponent : Real := 1 + epsilon
  let scale : Real := (3 : Real) ^ exponent
  let C : Real := M + 1 + ‖chi.rootNumber‖ +
    scale * max Cchi Cinv + 1
  have hExponentNonneg : 0 ≤ exponent := by dsimp [exponent]; linarith
  have hScaleNonneg : 0 ≤ scale := by dsimp [scale]; positivity
  have hCPos : 0 < C := by
    dsimp [C]
    have hMaxPos : 0 < max Cchi Cinv := lt_of_lt_of_le hCchiPos (le_max_left _ _)
    positivity
  refine ⟨C, hCPos, ?_⟩
  intro z
  let base : Real := 1 + ‖z‖
  have hBaseOne : 1 ≤ base := by dsimp [base]; linarith [norm_nonneg z]
  have hBaseNonneg : 0 ≤ base := zero_le_one.trans hBaseOne
  have hBasePowerOne : 1 ≤ base ^ exponent :=
    Real.one_le_rpow hBaseOne hExponentNonneg
  by_cases hSmall : ‖z‖ ≤ 4
  · have hBound := hM z hSmall
    have hMLeC : M ≤ C := by
      have hMaxNonneg : 0 ≤ max Cchi Cinv :=
        (le_max_left Cchi Cinv).trans' hCchiPos.le
      have hScaledNonneg : 0 ≤ scale * max Cchi Cinv :=
        mul_nonneg hScaleNonneg hMaxNonneg
      dsimp [C]
      nlinarith [norm_nonneg chi.rootNumber]
    have hCNonneg : 0 ≤ C := hCPos.le
    have hCLePower : C ≤ C * base ^ exponent := by
      have h := mul_le_mul_of_nonneg_left hBasePowerOne hCNonneg
      simpa using h
    exact hBound.trans hMLeC |>.trans hCLePower |>.trans (Real.le_exp_self _)
  · have hLarge : 1 ≤ ‖z‖ := by linarith
    by_cases hRight : (1 : Real) / 2 ≤ z.re
    · have hBound := hRightChi z hRight hLarge
      have hRadius : 2 + ‖z‖ ≤ 3 * base := by
        dsimp [base]
        nlinarith [norm_nonneg z]
      have hScaleBound :
          Real.exp (Cchi * (2 + ‖z‖) ^ exponent) ≤
            Real.exp ((Cchi * (3 : Real) ^ exponent) * base ^ exponent) :=
        Real.exp_mul_rpow_le_exp_mul_rpow_of_le_mul hCchiPos.le (by norm_num)
          (by positivity) hBaseNonneg hExponentNonneg hRadius
      have hCoeff : Cchi * (3 : Real) ^ exponent ≤ C := by
        have hMax : Cchi ≤ max Cchi Cinv := le_max_left _ _
        have hScaled : scale * Cchi ≤ scale * max Cchi Cinv :=
          mul_le_mul_of_nonneg_left hMax hScaleNonneg
        dsimp [C, scale]
        nlinarith [hScaled, hMNonneg, norm_nonneg chi.rootNumber]
      have hFinalExponent :
          (Cchi * (3 : Real) ^ exponent) * base ^ exponent ≤
            C * base ^ exponent :=
        mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg hBaseNonneg _)
      exact hBound.trans hScaleBound |>.trans
        (Real.exp_le_exp.mpr hFinalExponent)
    · have hLeft : z.re < (1 : Real) / 2 := lt_of_not_ge hRight
      let w : Complex := 1 - z
      have hwRe : (1 : Real) / 2 ≤ w.re := by
        dsimp [w]
        linarith
      have hzNormLe : ‖z‖ ≤ ‖w‖ + 1 := by
        have hzIdentity : z = 1 - w := by dsimp [w]; ring
        rw [hzIdentity]
        calc
          ‖1 - w‖ ≤ ‖(1 : Complex)‖ + ‖w‖ := norm_sub_le _ _
          _ = ‖w‖ + 1 := by norm_num; ring
      have hwNorm : 1 ≤ ‖w‖ := by linarith
      have hBoundInv := hRightInv w hwRe hwNorm
      have hwNormUpper : ‖w‖ ≤ 1 + ‖z‖ := by
        dsimp [w]
        calc
          ‖1 - z‖ ≤ ‖(1 : Complex)‖ + ‖z‖ := norm_sub_le _ _
          _ = 1 + ‖z‖ := by norm_num
      have hRadius : 2 + ‖w‖ ≤ 3 * base := by
        dsimp [base]
        nlinarith [norm_nonneg z, hwNormUpper]
      have hScaleBound :
          Real.exp (Cinv * (2 + ‖w‖) ^ exponent) ≤
            Real.exp ((Cinv * (3 : Real) ^ exponent) * base ^ exponent) :=
        Real.exp_mul_rpow_le_exp_mul_rpow_of_le_mul hCinvPos.le (by norm_num)
          (by positivity) hBaseNonneg hExponentNonneg hRadius
      have hFunctional := symmetricCompletedLFunction_one_sub hPrimitive w
      have hOneSub : 1 - w = z := by dsimp [w]; ring
      rw [hOneSub] at hFunctional
      have hRootExp : ‖chi.rootNumber‖ ≤ Real.exp ‖chi.rootNumber‖ :=
        Real.le_exp_self _
      have hCombined : ‖symmetricCompletedLFunction chi z‖ ≤
          Real.exp (‖chi.rootNumber‖ +
            (Cinv * (3 : Real) ^ exponent) * base ^ exponent) := by
        rw [hFunctional, norm_mul]
        calc
          ‖chi.rootNumber‖ * ‖symmetricCompletedLFunction chi⁻¹ w‖ ≤
              ‖chi.rootNumber‖ *
                Real.exp (Cinv * (2 + ‖w‖) ^ exponent) :=
            mul_le_mul_of_nonneg_left hBoundInv (norm_nonneg _)
          _ ≤ Real.exp ‖chi.rootNumber‖ *
                Real.exp ((Cinv * (3 : Real) ^ exponent) * base ^ exponent) :=
            mul_le_mul hRootExp hScaleBound (Real.exp_pos _).le (Real.exp_pos _).le
          _ = Real.exp (‖chi.rootNumber‖ +
                (Cinv * (3 : Real) ^ exponent) * base ^ exponent) := by
            rw [Real.exp_add]
      have hCoeff : ‖chi.rootNumber‖ +
          Cinv * (3 : Real) ^ exponent ≤ C := by
        have hMax : Cinv ≤ max Cchi Cinv := le_max_right _ _
        have hScaled : scale * Cinv ≤ scale * max Cchi Cinv :=
          mul_le_mul_of_nonneg_left hMax hScaleNonneg
        dsimp [C, scale]
        nlinarith [hScaled, hMNonneg]
      have hRootToPower : ‖chi.rootNumber‖ ≤
          ‖chi.rootNumber‖ * base ^ exponent := by
        have h := mul_le_mul_of_nonneg_left hBasePowerOne (norm_nonneg chi.rootNumber)
        simpa using h
      have hExponentBound : ‖chi.rootNumber‖ +
            (Cinv * (3 : Real) ^ exponent) * base ^ exponent ≤
          C * base ^ exponent := by
        calc
          ‖chi.rootNumber‖ +
              (Cinv * (3 : Real) ^ exponent) * base ^ exponent ≤
            ‖chi.rootNumber‖ * base ^ exponent +
              (Cinv * (3 : Real) ^ exponent) * base ^ exponent :=
            add_le_add hRootToPower (le_refl _)
          _ = (‖chi.rootNumber‖ + Cinv * (3 : Real) ^ exponent) *
              base ^ exponent := by ring
          _ ≤ C * base ^ exponent :=
            mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg hBaseNonneg _)
      exact hCombined.trans (Real.exp_le_exp.mpr hExponentBound)
end BombieriVinogradov.SiegelWalfisz
end
section
open Set
namespace BombieriVinogradov.SiegelWalfisz
theorem symmetricCompletedLFunction_two_ne_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) :
    symmetricCompletedLFunction chi 2 ≠ 0 := by
  have hNNeOne : N ≠ 1 := by
    intro hN
    exact hchi (chi.level_one' hN)
  have hGammaNe : chi.gammaFactor 2 ≠ 0 := by
    rcases chi.even_or_odd with hEven | hOdd
    · rw [hEven.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
    · rw [hOdd.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have hCompleted : chi.completedLFunction 2 =
      chi.LFunction 2 * chi.gammaFactor 2 := by
    exact ((eq_div_iff hGammaNe).mp
      (chi.LFunction_eq_completed_div_gammaFactor 2 (.inr hNNeOne))).symm
  have hLFunction : chi.LFunction 2 ≠ 0 :=
    chi.LFunction_ne_zero_of_one_le_re (.inl hchi) (by norm_num)
  rw [symmetricCompletedLFunction, hCompleted]
  apply mul_ne_zero
  · have hNCast : (N : Complex) ≠ 0 := by exact_mod_cast NeZero.ne N
    simpa using hNCast
  · exact mul_ne_zero hLFunction hGammaNe
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem symmetricCompletedLFunction_hadamard_factorization
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    exists P : Polynomial Complex,
      P.degree ≤ 1 ∧ forall z : Complex,
        symmetricCompletedLFunction chi z =
          Complex.exp (Polynomial.eval z P) *
            z ^ (analyticOrderNatAt (symmetricCompletedLFunction chi) 0) *
            Complex.Hadamard.divisorCanonicalProduct 1
              (symmetricCompletedLFunction chi) (Set.univ : Set Complex) z := by
  obtain ⟨P, hDegree, hFactorization⟩ :=
    Complex.Hadamard.hadamard_factorization_of_order
      (f := symmetricCompletedLFunction chi) (ρ := (1 : Real))
      (by norm_num) ⟨2, symmetricCompletedLFunction_two_ne_zero hchi⟩
      (symmetricCompletedLFunction_entireOfOrderAtMost_one hchi hPrimitive)
  have hFloor : Nat.floor (1 : Real) = 1 := by norm_num
  rw [hFloor] at hDegree hFactorization
  exact ⟨P, hDegree, hFactorization⟩
end
end BombieriVinogradov.SiegelWalfisz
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
theorem analyticOrderNatAt_symmetricCompletedLFunction_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    analyticOrderNatAt (symmetricCompletedLFunction chi) 0 = 0 := by
  rw [analyticOrderNatAt,
    analyticOrderAt_eq_zero.mpr (.inr
      (symmetricCompletedLFunction_zero_ne_zero hchi hPrimitive))]
  rfl
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem symmetricCompletedLFunction_hadamard_factorization_no_monomial
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    exists P : Polynomial Complex,
      P.degree ≤ 1 ∧ forall z : Complex,
        symmetricCompletedLFunction chi z =
          Complex.exp (Polynomial.eval z P) *
            Complex.Hadamard.divisorCanonicalProduct 1
              (symmetricCompletedLFunction chi) (Set.univ : Set Complex) z := by
  obtain ⟨P, hDegree, hFactorization⟩ :=
    symmetricCompletedLFunction_hadamard_factorization hchi hPrimitive
  refine ⟨P, hDegree, ?_⟩
  intro z
  simpa [analyticOrderNatAt_symmetricCompletedLFunction_zero hchi hPrimitive,
    mul_assoc] using hFactorization z
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem summable_symmetricCompletedLFunction_divisorZeroIndex₀_norm_inv_sq
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    Summable
      (fun p : Complex.Hadamard.divisorZeroIndex₀
          (symmetricCompletedLFunction chi) (Set.univ : Set Complex) =>
        ‖Complex.Hadamard.divisorZeroIndex₀_val p‖⁻¹ ^ (2 : Nat)) := by
  simpa using
    (Complex.Hadamard.EntireOfOrderAtMost.summable_norm_inv_pow_divisorZeroIndex₀
      (ρ := (1 : Real))
      (symmetricCompletedLFunction_entireOfOrderAtMost_one hchi hPrimitive)
      (by norm_num)
      (Exists.intro 2 (symmetricCompletedLFunction_two_ne_zero hchi)))
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem symmetricCompletedLFunction_divisorZeroIndex₀_apply_eq_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (p : SymmetricCompletedZeroIndex chi) :
    symmetricCompletedLFunction chi
        (Complex.Hadamard.divisorZeroIndex₀_val p) = 0 := by
  have hProductAtIndex :=
    Complex.Hadamard.divisorCanonicalProduct_eq_zero_at_index
      1 (symmetricCompletedLFunction chi)
      (summable_symmetricCompletedLFunction_divisorZeroIndex₀_norm_inv_sq
        hchi hPrimitive) p
  choose P _hDegree hFactorization using
    symmetricCompletedLFunction_hadamard_factorization_no_monomial hchi hPrimitive
  have hValue :=
    hFactorization (Complex.Hadamard.divisorZeroIndex₀_val p)
  rw [hProductAtIndex, mul_zero] at hValue
  exact hValue
end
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
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem symmetricCompletedLFunction_divisorZeroIndex₀_re_mem_Ioo
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (p : SymmetricCompletedZeroIndex chi) :
    (Complex.Hadamard.divisorZeroIndex₀_val p).re ∈ Set.Ioo 0 1 := by
  let rho := Complex.Hadamard.divisorZeroIndex₀_val p
  have hZero : symmetricCompletedLFunction chi rho = 0 :=
    symmetricCompletedLFunction_divisorZeroIndex₀_apply_eq_zero
      hchi hPrimitive p
  have hUpper : rho.re < 1 := by
    by_contra hNot
    exact symmetricCompletedLFunction_ne_zero_of_one_le_re
      hchi (le_of_not_gt hNot) hZero
  have hLower : 0 < rho.re := by
    by_contra hNot
    have hReflectedRe : 1 <= (1 - (starRingEnd Complex) rho).re := by
      have hConjRe : ((starRingEnd Complex) rho).re = rho.re := by simp
      rw [Complex.sub_re, hConjRe]
      norm_num
      linarith
    have hReflectedZero :
        symmetricCompletedLFunction chi (1 - (starRingEnd Complex) rho) = 0 := by
      rw [symmetricCompletedLFunction_one_sub_conj hchi hPrimitive, hZero,
        map_zero, mul_zero]
    exact symmetricCompletedLFunction_ne_zero_of_one_le_re
      hchi hReflectedRe hReflectedZero
  exact Set.mem_Ioo.mpr (And.intro hLower hUpper)
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
def symmetricCompletedZeroValue
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (p : SymmetricCompletedZeroIndex chi) : Complex :=
  p.1.1
theorem symmetricCompletedZeroValue_apply_eq_zero
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (p : SymmetricCompletedZeroIndex chi) :
    symmetricCompletedLFunction chi (symmetricCompletedZeroValue p) = 0 := by
  have hEntire := differentiable_symmetricCompletedLFunction hchi
  by_contra hValue
  have hAnalytic : AnalyticAt Complex (symmetricCompletedLFunction chi)
      (symmetricCompletedZeroValue p) :=
    Differentiable.analyticAt hEntire _
  have hOrderZero :
      analyticOrderAt (symmetricCompletedLFunction chi)
          (symmetricCompletedZeroValue p) = 0 :=
    (hAnalytic.analyticOrderAt_eq_zero).2 hValue
  have hAnalyticOn :
      AnalyticOnNhd Complex (symmetricCompletedLFunction chi)
        (Set.univ : Set Complex) :=
    hEntire.differentiableOn.analyticOnNhd isOpen_univ
  have hMeromorphic :
      MeromorphicOn (symmetricCompletedLFunction chi) (Set.univ : Set Complex) :=
    hAnalyticOn.meromorphicOn
  have hDivisor :=
    hMeromorphic.divisor_apply (Set.mem_univ (symmetricCompletedZeroValue p))
  rw [hAnalytic.meromorphicOrderAt_eq, hOrderZero] at hDivisor
  simp at hDivisor
  have hEmpty : Fin 0 := by
    have hp := p.1.2
    change Fin (Int.toNat
      (MeromorphicOn.divisor (symmetricCompletedLFunction chi)
        (Set.univ : Set Complex) (symmetricCompletedZeroValue p))) at hp
    rw [hDivisor] at hp
    simpa using hp
  exact Fin.elim0 hEmpty
theorem symmetricCompletedZeroValue_re_mem_Ioo
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (p : SymmetricCompletedZeroIndex chi) :
    Set.Ioo 0 1 (symmetricCompletedZeroValue p).re := by
  let rho : Complex := symmetricCompletedZeroValue p
  have hZero : symmetricCompletedLFunction chi rho = 0 :=
    symmetricCompletedZeroValue_apply_eq_zero hchi p
  have hUpper : rho.re < 1 := by
    by_contra hNot
    exact symmetricCompletedLFunction_ne_zero_of_one_le_re
      hchi (le_of_not_gt hNot) hZero
  have hLower : 0 < rho.re := by
    by_contra hNot
    have hReflectedRe : 1 <=
        (1 - (starRingEnd Complex) rho).re := by
      have hConjRe : ((starRingEnd Complex) rho).re = rho.re := by
        simp
      rw [Complex.sub_re, hConjRe]
      norm_num
      linarith
    have hReflectedZero :
        symmetricCompletedLFunction chi
            (1 - (starRingEnd Complex) rho) = 0 := by
      rw [symmetricCompletedLFunction_one_sub_conj hchi hPrimitive,
        hZero, map_zero, mul_zero]
    exact symmetricCompletedLFunction_ne_zero_of_one_le_re
      hchi hReflectedRe hReflectedZero
  exact Set.mem_Ioo.mpr (And.intro hLower hUpper)
end BombieriVinogradov.SiegelWalfisz
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def retainedCriticalZeroBand
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (T : Real) (exceptional : Option Complex) (k : Nat) :
    Finset (SymmetricCompletedZeroIndex chi) := by
  classical
  exact (retainedCriticalZeroIndices chi T exceptional).filter fun p =>
    And ((k : Real) <= abs (symmetricCompletedZeroValue p).im)
      (abs (symmetricCompletedZeroValue p).im <
        ((k + 1 : Nat) : Real))
@[simp]
theorem mem_retainedCriticalZeroBand_iff
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T : Real} {exceptional : Option Complex} {k : Nat}
    {p : SymmetricCompletedZeroIndex chi} :
    (retainedCriticalZeroBand chi T exceptional k :
      Set (SymmetricCompletedZeroIndex chi)) p <->
      And
        ((retainedCriticalZeroIndices chi T exceptional :
          Set (SymmetricCompletedZeroIndex chi)) p)
        (And ((k : Real) <= abs (symmetricCompletedZeroValue p).im)
          (abs (symmetricCompletedZeroValue p).im <
            ((k + 1 : Nat) : Real))) := by
  classical
  unfold retainedCriticalZeroBand
  have hForward :
      ((retainedCriticalZeroIndices chi T exceptional).filter
        (fun q => And ((k : Real) <=
          abs (symmetricCompletedZeroValue q).im)
          (abs (symmetricCompletedZeroValue q).im <
            ((k + 1 : Nat) : Real))) :
        Set (SymmetricCompletedZeroIndex chi)) p ->
      And
        ((retainedCriticalZeroIndices chi T exceptional :
          Set (SymmetricCompletedZeroIndex chi)) p)
        (And ((k : Real) <= abs (symmetricCompletedZeroValue p).im)
          (abs (symmetricCompletedZeroValue p).im <
            ((k + 1 : Nat) : Real))) :=
    fun hp => Finset.mem_filter.mp hp
  have hBackward :
      And
        ((retainedCriticalZeroIndices chi T exceptional :
          Set (SymmetricCompletedZeroIndex chi)) p)
        (And ((k : Real) <= abs (symmetricCompletedZeroValue p).im)
          (abs (symmetricCompletedZeroValue p).im <
            ((k + 1 : Nat) : Real))) ->
      ((retainedCriticalZeroIndices chi T exceptional).filter
        (fun q => And ((k : Real) <=
          abs (symmetricCompletedZeroValue q).im)
          (abs (symmetricCompletedZeroValue q).im <
            ((k + 1 : Nat) : Real))) :
        Set (SymmetricCompletedZeroIndex chi)) p :=
    fun hp => Finset.mem_filter.mpr hp
  exact Iff.intro hForward hBackward
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def retainedCriticalZeroBandIndex
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (p : SymmetricCompletedZeroIndex chi) : Nat :=
  Nat.floor (abs (symmetricCompletedZeroValue p).im)
theorem mem_retainedCriticalZeroBand_bandIndex
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T : Real} {exceptional : Option Complex}
    {p : SymmetricCompletedZeroIndex chi}
    (hp : (retainedCriticalZeroIndices chi T exceptional :
      Set (SymmetricCompletedZeroIndex chi)) p) :
    (retainedCriticalZeroBand chi T exceptional
      (retainedCriticalZeroBandIndex p) :
        Set (SymmetricCompletedZeroIndex chi)) p := by
  apply mem_retainedCriticalZeroBand_iff.mpr
  have hLower :
      ((Nat.floor (abs (symmetricCompletedZeroValue p).im) : Nat) : Real) <=
        abs (symmetricCompletedZeroValue p).im :=
    Nat.floor_le (abs_nonneg (symmetricCompletedZeroValue p).im)
  have hUpper :
      abs (symmetricCompletedZeroValue p).im <
        ((Nat.floor (abs (symmetricCompletedZeroValue p).im) : Nat) : Real) +
          1 :=
    Nat.lt_floor_add_one _
  exact And.intro hp
    (And.intro
      (by simpa [retainedCriticalZeroBandIndex] using hLower)
      (by simpa [retainedCriticalZeroBandIndex] using hUpper))
theorem retainedCriticalZeroBandIndex_lt_ceil
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T : Real} (hT : 0 < T) {exceptional : Option Complex}
    {p : SymmetricCompletedZeroIndex chi}
    (hp : (retainedCriticalZeroIndices chi T exceptional :
      Set (SymmetricCompletedZeroIndex chi)) p) :
    retainedCriticalZeroBandIndex p < Nat.ceil T := by
  have hpData :=
    (mem_retainedCriticalZeroIndices_iff (p := p)).mp hp
  have hpStrip :=
    mem_criticalStripZeroTruncation_iff.mp hpData.1
  have hHeight :
      abs (symmetricCompletedZeroValue p).im < T := by
    simpa [symmetricCompletedZeroValue] using hpStrip.2.2
  simpa [retainedCriticalZeroBandIndex] using
    Nat.floor_lt_ceil_of_lt_of_pos hHeight hT
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem filter_retainedCriticalZeroIndices_bandIndex_eq
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (T : Real) (exceptional : Option Complex) (k : Nat) :
    (retainedCriticalZeroIndices chi T exceptional).filter
        (fun p => retainedCriticalZeroBandIndex p = k) =
      retainedCriticalZeroBand chi T exceptional k := by
  classical
  apply Finset.ext
  intro p
  rw [Finset.mem_filter]
  exact Iff.intro
    (fun hp => by
      have hpSet :
          (retainedCriticalZeroIndices chi T exceptional :
            Set (SymmetricCompletedZeroIndex chi)) p := hp.1
      have hCanonical := mem_retainedCriticalZeroBand_bandIndex hpSet
      have hCanonicalData :=
        (mem_retainedCriticalZeroBand_iff).mp hCanonical
      unfold retainedCriticalZeroBand
      exact Finset.mem_filter.mpr
        (And.intro hp.1 (by simpa [hp.2] using hCanonicalData.2)))
    (fun hp => by
      unfold retainedCriticalZeroBand at hp
      have hData := Finset.mem_filter.mp hp
      have hIndex : retainedCriticalZeroBandIndex p = k := by
        unfold retainedCriticalZeroBandIndex
        apply (Nat.floor_eq_iff
          (abs_nonneg (symmetricCompletedZeroValue p).im)).2
        exact And.intro hData.2.1
          (by
            simpa only [Nat.cast_add, Nat.cast_one] using hData.2.2)
      exact And.intro hData.1 hIndex)
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem sum_retainedCriticalZeroBands_eq
    {M : Type} [AddCommMonoid M]
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T : Real} (hT : 0 < T) (exceptional : Option Complex)
    (f : SymmetricCompletedZeroIndex chi -> M) :
    Finset.sum (Finset.range (Nat.ceil T)) (fun k =>
        Finset.sum (retainedCriticalZeroBand chi T exceptional k) f) =
      Finset.sum (retainedCriticalZeroIndices chi T exceptional) f := by
  classical
  calc
    Finset.sum (Finset.range (Nat.ceil T)) (fun k =>
        Finset.sum (retainedCriticalZeroBand chi T exceptional k) f) =
      Finset.sum (Finset.range (Nat.ceil T)) (fun k =>
        Finset.sum ((retainedCriticalZeroIndices chi T exceptional).filter
          (fun p => retainedCriticalZeroBandIndex p = k)) f) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [filter_retainedCriticalZeroIndices_bandIndex_eq]
    _ = Finset.sum (retainedCriticalZeroIndices chi T exceptional) f := by
      apply Finset.sum_fiberwise_of_maps_to
      intro p hp
      apply Finset.mem_range.mpr
      have hpSet :
          (retainedCriticalZeroIndices chi T exceptional :
            Set (SymmetricCompletedZeroIndex chi)) p := hp
      exact retainedCriticalZeroBandIndex_lt_ceil hT hpSet
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem sum_norm_one_div_retainedCriticalZeroIndices_eq_bands
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T : Real} (hT : 0 < T) (exceptional : Option Complex) :
    Finset.sum (retainedCriticalZeroIndices chi T exceptional)
        (fun p => norm (1 / symmetricCompletedZeroValue p)) =
      Finset.sum (retainedCriticalZeroBand chi T exceptional 0)
          (fun p => norm (1 / symmetricCompletedZeroValue p)) +
        Finset.sum (Finset.Ico 1 (Nat.ceil T)) (fun k =>
          Finset.sum (retainedCriticalZeroBand chi T exceptional k)
            (fun p => norm (1 / symmetricCompletedZeroValue p))) := by
  classical
  let f : SymmetricCompletedZeroIndex chi -> Real := fun p =>
    norm (1 / symmetricCompletedZeroValue p)
  let g : Nat -> Real := fun k =>
    Finset.sum (retainedCriticalZeroBand chi T exceptional k) f
  have hBands :
      Finset.sum (Finset.range (Nat.ceil T)) g =
        Finset.sum (retainedCriticalZeroIndices chi T exceptional) f := by
    exact sum_retainedCriticalZeroBands_eq hT exceptional f
  have hCeilPos : 0 < Nat.ceil T := (Nat.ceil_pos).2 hT
  calc
    Finset.sum (retainedCriticalZeroIndices chi T exceptional)
        (fun p => norm (1 / symmetricCompletedZeroValue p)) =
      Finset.sum (Finset.range (Nat.ceil T)) g := by
        simpa only [f] using hBands.symm
    _ = Finset.sum (Finset.Ico 0 (Nat.ceil T)) g := by
      rw [Finset.range_eq_Ico]
    _ = g 0 + Finset.sum (Finset.Ico 1 (Nat.ceil T)) g := by
      simpa using Finset.sum_eq_sum_Ico_succ_bot hCeilPos g
    _ = Finset.sum (retainedCriticalZeroBand chi T exceptional 0)
          (fun p => norm (1 / symmetricCompletedZeroValue p)) +
        Finset.sum (Finset.Ico 1 (Nat.ceil T)) (fun k =>
          Finset.sum (retainedCriticalZeroBand chi T exceptional k)
            (fun p => norm (1 / symmetricCompletedZeroValue p))) := by
      rfl
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.RealAnalysis
theorem sum_one_div_Ico_le_harmonic (K : Nat) :
    Finset.sum (Finset.Ico 1 K) (fun k : Nat => 1 / (k : Real)) <=
      (harmonic K : Real) := by
  calc
    Finset.sum (Finset.Ico 1 K) (fun k : Nat => 1 / (k : Real)) <=
        Finset.sum (Finset.Icc 1 K) (fun k : Nat => 1 / (k : Real)) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk =>
          have hkData := Finset.mem_Ico.mp hk
          Finset.mem_Icc.mpr
            (And.intro hkData.1 (Nat.le_of_lt hkData.2)))
        (fun k hk hnot =>
          one_div_nonneg.mpr (Nat.cast_nonneg k))
    _ = (harmonic K : Real) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
end BombieriVinogradov.RealAnalysis
end
end
section
noncomputable section
namespace BombieriVinogradov.RealAnalysis
theorem sum_log_add_div_Ico_le_mul_harmonic
    {L : Real} (hL : 0 <= L) (K : Nat) :
    Finset.sum (Finset.Ico 1 K) (fun k : Nat =>
        (L + Real.log ((k : Real) + 2)) / (k : Real)) <=
      (L + Real.log ((K : Real) + 2)) * (harmonic K : Real) := by
  have hKNonneg : 0 <= (K : Real) := Nat.cast_nonneg K
  have hLogEndpointNonneg :
      0 <= Real.log ((K : Real) + 2) :=
    Real.log_nonneg (by linarith)
  have hScaleNonneg : 0 <= L + Real.log ((K : Real) + 2) := by
    linarith
  calc
    Finset.sum (Finset.Ico 1 K) (fun k : Nat =>
        (L + Real.log ((k : Real) + 2)) / (k : Real)) <=
      Finset.sum (Finset.Ico 1 K) (fun k : Nat =>
        (L + Real.log ((K : Real) + 2)) * (1 / (k : Real))) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkData := Finset.mem_Ico.mp hk
      have hkLeNat : k <= K := Nat.le_of_lt hkData.2
      have hkLeReal : (k : Real) <= (K : Real) :=
        (Nat.cast_le).2 hkLeNat
      have hkNonneg : 0 <= (k : Real) := Nat.cast_nonneg k
      have hKArgPos : 0 < (k : Real) + 2 := by
        linarith
      have hArgLe : (k : Real) + 2 <= (K : Real) + 2 := by
        linarith
      have hLogLe :
          Real.log ((k : Real) + 2) <=
            Real.log ((K : Real) + 2) :=
        Real.log_le_log hKArgPos hArgLe
      have hNumerator :
          L + Real.log ((k : Real) + 2) <=
            L + Real.log ((K : Real) + 2) := by
        linarith
      have hkNat : 0 < k := Nat.zero_lt_of_lt hkData.1
      have hkReal : 0 < (k : Real) := (Nat.cast_pos).2 hkNat
      have hDiv :
          (L + Real.log ((k : Real) + 2)) / (k : Real) <=
            (L + Real.log ((K : Real) + 2)) / (k : Real) :=
        div_le_div_of_nonneg_right hNumerator (le_of_lt hkReal)
      calc
        (L + Real.log ((k : Real) + 2)) / (k : Real) <=
            (L + Real.log ((K : Real) + 2)) / (k : Real) := hDiv
        _ = (L + Real.log ((K : Real) + 2)) *
            (1 / (k : Real)) := by ring
    _ = (L + Real.log ((K : Real) + 2)) *
        Finset.sum (Finset.Ico 1 K) (fun k : Nat => 1 / (k : Real)) := by
      rw [Finset.mul_sum]
    _ <= (L + Real.log ((K : Real) + 2)) * (harmonic K : Real) :=
      mul_le_mul_of_nonneg_left (sum_one_div_Ico_le_harmonic K)
        hScaleNonneg
end BombieriVinogradov.RealAnalysis
end
end
section
noncomputable section
namespace BombieriVinogradov.RealAnalysis
theorem sum_log_add_div_Ico_le_sq
    {L : Real} (hL : 1 <= L) (K : Nat) :
    Finset.sum (Finset.Ico 1 K) (fun k : Nat =>
        (L + Real.log ((k : Real) + 2)) / (k : Real)) <=
      (L + Real.log ((K : Real) + 2)) ^ 2 := by
  have hLNonneg : 0 <= L := le_trans (by norm_num) hL
  have hFreeze := sum_log_add_div_Ico_le_mul_harmonic hLNonneg K
  rcases eq_or_ne K 0 with hZero | hNonzero
  case inl =>
    subst K
    simpa using sq_nonneg (L + Real.log (2 : Real))
  case inr =>
    have hKPosNat : 0 < K := Nat.pos_of_ne_zero hNonzero
    have hKPos : 0 < (K : Real) := (Nat.cast_pos).2 hKPosNat
    have hKLe : (K : Real) <= (K : Real) + 2 := by linarith
    have hLogKLe :
        Real.log (K : Real) <= Real.log ((K : Real) + 2) :=
      Real.log_le_log hKPos hKLe
    have hKNonneg : 0 <= (K : Real) := le_of_lt hKPos
    have hLogEndpointNonneg :
        0 <= Real.log ((K : Real) + 2) :=
      Real.log_nonneg (by linarith)
    have hScaleNonneg :
        0 <= L + Real.log ((K : Real) + 2) := by linarith
    have hHarmonic :
        (harmonic K : Real) <= 1 + Real.log (K : Real) :=
      harmonic_le_one_add_log K
    have hHarmonicLe :
        (harmonic K : Real) <= L + Real.log ((K : Real) + 2) := by
      linarith
    calc
      Finset.sum (Finset.Ico 1 K) (fun k : Nat =>
          (L + Real.log ((k : Real) + 2)) / (k : Real)) <=
        (L + Real.log ((K : Real) + 2)) * (harmonic K : Real) := hFreeze
      _ <= (L + Real.log ((K : Real) + 2)) *
          (L + Real.log ((K : Real) + 2)) :=
        mul_le_mul_of_nonneg_left hHarmonicLe hScaleNonneg
      _ = (L + Real.log ((K : Real) + 2)) ^ 2 := by ring
end BombieriVinogradov.RealAnalysis
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem sum_scaled_log_add_div_Ico_le_sq
    {C : Real} (hC : 0 <= C)
    {N : Nat} (hN : 3 <= N) (K : Nat) :
    Finset.sum (Finset.Ico 1 K) (fun k : Nat =>
        C * (Real.log N + Real.log ((k : Real) + 2)) / (k : Real)) <=
      C * (Real.log N + Real.log ((K : Real) + 2)) ^ 2 := by
  have hThreeReal : (3 : Real) <= (N : Real) := (Nat.cast_le).2 hN
  have hOneLeLogThree : (1 : Real) <= Real.log 3 := by
    have h := Real.le_log_one_add_of_nonneg
      (x := (2 : Real)) (by norm_num)
    norm_num at h
    exact h
  have hLogThreeLeLogN : Real.log 3 <= Real.log N :=
    Real.log_le_log (by norm_num) hThreeReal
  have hOneLeLogN : (1 : Real) <= Real.log N :=
    hOneLeLogThree.trans hLogThreeLeLogN
  have hCore :
      Finset.sum (Finset.Ico 1 K) (fun k : Nat =>
          (Real.log N + Real.log ((k : Real) + 2)) / (k : Real)) <=
        (Real.log N + Real.log ((K : Real) + 2)) ^ 2 :=
    BombieriVinogradov.RealAnalysis.sum_log_add_div_Ico_le_sq
      hOneLeLogN K
  have hRewrite :
      Finset.sum (Finset.Ico 1 K) (fun k : Nat =>
          C * (Real.log N + Real.log ((k : Real) + 2)) / (k : Real)) =
        C * Finset.sum (Finset.Ico 1 K) (fun k : Nat =>
          (Real.log N + Real.log ((k : Real) + 2)) / (k : Real)) := by
    calc
      Finset.sum (Finset.Ico 1 K) (fun k : Nat =>
          C * (Real.log N + Real.log ((k : Real) + 2)) / (k : Real)) =
        Finset.sum (Finset.Ico 1 K) (fun k : Nat =>
          C * ((Real.log N + Real.log ((k : Real) + 2)) / (k : Real))) := by
        exact Finset.sum_congr rfl (fun k hk => by ring)
      _ = C * Finset.sum (Finset.Ico 1 K) (fun k : Nat =>
          (Real.log N + Real.log ((k : Real) + 2)) / (k : Real)) := by
        rw [Finset.mul_sum]
  rw [hRewrite]
  exact mul_le_mul_of_nonneg_left hCore hC
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.RealAnalysis
theorem log_nat_add_two_sq_le_four_mul_endpoint_sq
    {N K : Nat} (hN : 3 <= N) (hK : 1 <= K) :
    (Real.log N + 2) ^ 2 <=
      4 * (Real.log N + Real.log ((K : Real) + 2)) ^ 2 := by
  have hOneLeLogThree : (1 : Real) <= Real.log 3 := by
    have h := Real.le_log_one_add_of_nonneg
      (x := (2 : Real)) (by norm_num)
    norm_num at h
    exact h
  have hThreeLeN : (3 : Real) <= (N : Real) := (Nat.cast_le).2 hN
  have hOneLeLogN : (1 : Real) <= Real.log N :=
    hOneLeLogThree.trans (Real.log_le_log (by norm_num) hThreeLeN)
  have hThreeNat : 3 <= K + 2 := by
    have h := Nat.add_le_add_right hK 2
    norm_num at h
    exact h
  have hThreeCast : (3 : Real) <= ((K + 2 : Nat) : Real) :=
    (Nat.cast_le).2 hThreeNat
  have hThreeLeKAddTwo : (3 : Real) <= (K : Real) + 2 := by
    norm_num at hThreeCast
    exact hThreeCast
  have hOneLeLogKAddTwo :
      (1 : Real) <= Real.log ((K : Real) + 2) :=
    hOneLeLogThree.trans
      (Real.log_le_log (by norm_num) hThreeLeKAddTwo)
  have hLeftNonneg : 0 <= Real.log N + 2 := by
    linarith
  have hLinear :
      Real.log N + 2 <=
        2 * (Real.log N + Real.log ((K : Real) + 2)) := by
    linarith
  have hNeg :
      -(2 * (Real.log N + Real.log ((K : Real) + 2))) <=
        Real.log N + 2 := by
    linarith
  have hSquare := sq_le_sq' hNeg hLinear
  calc
    (Real.log N + 2) ^ 2 <=
        (2 * (Real.log N + Real.log ((K : Real) + 2))) ^ 2 := hSquare
    _ = 4 * (Real.log N + Real.log ((K : Real) + 2)) ^ 2 := by
      ring
end BombieriVinogradov.RealAnalysis
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem sum_norm_one_div_retainedCriticalZeroIndices_le
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T : Real} (hT : 0 < T) (exceptional : Option Complex)
    {C0 C1 : Real} (hC0 : 0 <= C0) (hC1 : 0 <= C1)
    (hN : 3 <= N)
    (hZero :
      Finset.sum (retainedCriticalZeroBand chi T exceptional 0)
          (fun p => norm (1 / symmetricCompletedZeroValue p)) <=
        C0 * (Real.log N + 2) ^ 2)
    (hPositive : forall k : Nat, 1 <= k ->
      Finset.sum (retainedCriticalZeroBand chi T exceptional k)
          (fun p => norm (1 / symmetricCompletedZeroValue p)) <=
        C1 * (Real.log N + Real.log ((k : Real) + 2)) / (k : Real)) :
    Finset.sum (retainedCriticalZeroIndices chi T exceptional)
        (fun p => norm (1 / symmetricCompletedZeroValue p)) <=
      (4 * C0 + C1) *
        (Real.log N + Real.log (((Nat.ceil T : Nat) : Real) + 2)) ^ 2 := by
  have hCeilPos : 0 < Nat.ceil T := (Nat.ceil_pos).2 hT
  have hCeil : 1 <= Nat.ceil T := hCeilPos
  have hLowScale :=
    BombieriVinogradov.RealAnalysis.log_nat_add_two_sq_le_four_mul_endpoint_sq
      hN hCeil
  have hLow :
      Finset.sum (retainedCriticalZeroBand chi T exceptional 0)
          (fun p => norm (1 / symmetricCompletedZeroValue p)) <=
        4 * C0 *
          (Real.log N + Real.log (((Nat.ceil T : Nat) : Real) + 2)) ^ 2 := by
    calc
      Finset.sum (retainedCriticalZeroBand chi T exceptional 0)
          (fun p => norm (1 / symmetricCompletedZeroValue p)) <=
        C0 * (Real.log N + 2) ^ 2 := hZero
      _ <= C0 * (4 *
          (Real.log N + Real.log (((Nat.ceil T : Nat) : Real) + 2)) ^ 2) :=
        mul_le_mul_of_nonneg_left hLowScale hC0
      _ = 4 * C0 *
          (Real.log N + Real.log (((Nat.ceil T : Nat) : Real) + 2)) ^ 2 := by
        ring
  have hPositiveSum :
      Finset.sum (Finset.Ico 1 (Nat.ceil T)) (fun k =>
          Finset.sum (retainedCriticalZeroBand chi T exceptional k)
            (fun p => norm (1 / symmetricCompletedZeroValue p))) <=
        Finset.sum (Finset.Ico 1 (Nat.ceil T)) (fun k : Nat =>
          C1 * (Real.log N + Real.log ((k : Real) + 2)) / (k : Real)) := by
    apply Finset.sum_le_sum
    intro k hk
    exact hPositive k (Finset.mem_Ico.mp hk).1
  have hHarmonic :=
    sum_scaled_log_add_div_Ico_le_sq hC1 hN (Nat.ceil T)
  rw [sum_norm_one_div_retainedCriticalZeroIndices_eq_bands hT exceptional]
  calc
    Finset.sum (retainedCriticalZeroBand chi T exceptional 0)
          (fun p => norm (1 / symmetricCompletedZeroValue p)) +
        Finset.sum (Finset.Ico 1 (Nat.ceil T)) (fun k =>
          Finset.sum (retainedCriticalZeroBand chi T exceptional k)
            (fun p => norm (1 / symmetricCompletedZeroValue p))) <=
      4 * C0 *
          (Real.log N + Real.log (((Nat.ceil T : Nat) : Real) + 2)) ^ 2 +
        Finset.sum (Finset.Ico 1 (Nat.ceil T)) (fun k : Nat =>
          C1 * (Real.log N + Real.log ((k : Real) + 2)) / (k : Real)) :=
      add_le_add hLow hPositiveSum
    _ <= 4 * C0 *
          (Real.log N + Real.log (((Nat.ceil T : Nat) : Real) + 2)) ^ 2 +
        C1 *
          (Real.log N + Real.log (((Nat.ceil T : Nat) : Real) + 2)) ^ 2 :=
      add_le_add le_rfl hHarmonic
    _ = (4 * C0 + C1) *
        (Real.log N + Real.log (((Nat.ceil T : Nat) : Real) + 2)) ^ 2 := by
      ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
def zeroHeightWindow
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (T : Real) : Set (SymmetricCompletedZeroIndex chi) :=
  {p | abs (T - (symmetricCompletedZeroValue p).im) < 1}
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem mem_pos_or_neg_zeroHeightWindow_of_mem_retainedCriticalZeroBand
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T : Real} {exceptional : Option Complex} {k : Nat}
    {p : SymmetricCompletedZeroIndex chi}
    (hp : (retainedCriticalZeroBand chi T exceptional k :
      Set (SymmetricCompletedZeroIndex chi)) p) :
    Or
      ((zeroHeightWindow (chi := chi) (k : Real)) p)
      ((zeroHeightWindow (chi := chi) (-(k : Real))) p) := by
  have hBand := mem_retainedCriticalZeroBand_iff.mp hp
  have hLower :
      (k : Real) <= abs (symmetricCompletedZeroValue p).im :=
    hBand.2.1
  have hUpper :
      abs (symmetricCompletedZeroValue p).im <
        ((k + 1 : Nat) : Real) :=
    hBand.2.2
  rw [Nat.cast_add, Nat.cast_one] at hUpper
  by_cases hIm : 0 <= (symmetricCompletedZeroValue p).im
  case pos =>
    apply Or.inl
    change abs ((k : Real) - (symmetricCompletedZeroValue p).im) < 1
    rw [abs_of_nonneg hIm] at hLower hUpper
    rw [abs_of_nonpos (sub_nonpos.mpr hLower)]
    linarith
  case neg =>
    apply Or.inr
    change abs (-(k : Real) - (symmetricCompletedZeroValue p).im) < 1
    have hImNeg : (symmetricCompletedZeroValue p).im < 0 :=
      lt_of_not_ge hIm
    rw [abs_of_neg hImNeg] at hLower hUpper
    have hExpressionNonneg :
        0 <= -(k : Real) - (symmetricCompletedZeroValue p).im := by
      linarith
    rw [abs_of_nonneg hExpressionNonneg]
    linarith
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.ComplexAnalysis
theorem one_div_vertical_gap_sq_le_zeroKernel_re
    {T : Real} {rho : Complex}
    (hrhoLower : 0 < rho.re) (hrhoUpper : rho.re < 1) :
    1 / (4 * (1 + (T - rho.im) ^ 2)) <=
      (1 / (((2 : Real) : Complex) +
        (T : Complex) * Complex.I - rho)).re := by
  have haOne : 1 <= 2 - rho.re := by
    linarith
  have haTwo : 2 - rho.re <= 2 := by
    linarith
  have haPos : 0 < 2 - rho.re := lt_of_lt_of_le (by norm_num) haOne
  have hDenPos :
      0 < (2 - rho.re) ^ 2 + (T - rho.im) ^ 2 := by
    nlinarith [sq_nonneg (T - rho.im)]
  have hDenNonneg :
      0 <= (2 - rho.re) ^ 2 + (T - rho.im) ^ 2 := hDenPos.le
  have hDenUpper :
      (2 - rho.re) ^ 2 + (T - rho.im) ^ 2 <=
        4 * (1 + (T - rho.im) ^ 2) := by
    have hASq : (2 - rho.re) ^ 2 <= 4 := by
      nlinarith [mul_nonneg haPos.le (sub_nonneg.mpr haTwo)]
    nlinarith [sq_nonneg (T - rho.im)]
  have hOneDiv :
      (1 / (((2 : Real) : Complex) +
        (T : Complex) * Complex.I - rho) : Complex) =
        Inv.inv (((2 : Real) : Complex) +
          (T : Complex) * Complex.I - rho) := by
    rw [one_div]
  rw [hOneDiv, Complex.inv_re, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re,
    Complex.mul_re, Complex.mul_im, Complex.I_re, mul_zero, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.sub_im, Complex.add_im, zero_add]
  calc
    1 / (4 * (1 + (T - rho.im) ^ 2)) <=
        1 / ((2 - rho.re) * (2 - rho.re) +
          (T - rho.im) * (T - rho.im)) :=
      one_div_le_one_div_of_le (by simpa [pow_two] using hDenPos)
        (by simpa [pow_two] using hDenUpper)
    _ <= (2 - rho.re) /
        ((2 - rho.re) * (2 - rho.re) +
          (T - rho.im) * (T - rho.im)) :=
      div_le_div_of_nonneg_right haOne
        (by simpa [pow_two] using hDenNonneg)
end BombieriVinogradov.ComplexAnalysis
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem summable_symmetricCompletedLFunction_logDerivTerms_divisorZeroIndex₀
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {z : Complex}
    (hz : forall p : Complex.Hadamard.divisorZeroIndex₀
        (symmetricCompletedLFunction chi) (Set.univ : Set Complex),
      z ≠ Complex.Hadamard.divisorZeroIndex₀_val p) :
    Summable
      (fun p : Complex.Hadamard.divisorZeroIndex₀
          (symmetricCompletedLFunction chi) (Set.univ : Set Complex) =>
        1 / (z - Complex.Hadamard.divisorZeroIndex₀_val p) +
          1 / Complex.Hadamard.divisorZeroIndex₀_val p) :=
  Complex.Hadamard.summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq
    (summable_symmetricCompletedLFunction_divisorZeroIndex₀_norm_inv_sq hchi hPrimitive) hz
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem symmetricCompletedLFunction_divisorZeroIndex₀_inv_re_nonneg
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (p : SymmetricCompletedZeroIndex chi) :
    0 <= (1 / Complex.Hadamard.divisorZeroIndex₀_val p).re := by
  let rho := Complex.Hadamard.divisorZeroIndex₀_val p
  have hRe : 0 < rho.re :=
    (symmetricCompletedLFunction_divisorZeroIndex₀_re_mem_Ioo
      hchi hPrimitive p).1
  have hNormSq : 0 < Complex.normSq rho :=
    Complex.normSq_pos.mpr p.property
  rw [one_div, Complex.inv_re]
  exact div_nonneg hRe.le hNormSq.le
end
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem symmetricCompletedLFunction_divisorZeroIndex₀_inv_re_le_norm_inv_sq
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (p : SymmetricCompletedZeroIndex chi) :
    (1 / Complex.Hadamard.divisorZeroIndex₀_val p).re <=
      ‖Complex.Hadamard.divisorZeroIndex₀_val p‖⁻¹ ^ (2 : Nat) := by
  let rho := Complex.Hadamard.divisorZeroIndex₀_val p
  have hRe : rho.re < 1 :=
    (symmetricCompletedLFunction_divisorZeroIndex₀_re_mem_Ioo
      hchi hPrimitive p).2
  have hNormSq : 0 < Complex.normSq rho :=
    Complex.normSq_pos.mpr p.property
  rw [one_div, Complex.inv_re]
  calc
    rho.re / Complex.normSq rho <= 1 / Complex.normSq rho :=
      (div_le_div_iff_of_pos_right hNormSq).2 hRe.le
    _ = ‖rho‖⁻¹ ^ (2 : Nat) := by
      rw [Complex.normSq_eq_norm_sq]
      simp [one_div]
end
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem summable_symmetricCompletedLFunction_divisorZeroIndex₀_inv_re
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    Summable
      (fun p : SymmetricCompletedZeroIndex chi =>
        (1 / Complex.Hadamard.divisorZeroIndex₀_val p).re) :=
  Summable.of_nonneg_of_le
    (symmetricCompletedLFunction_divisorZeroIndex₀_inv_re_nonneg
      hchi hPrimitive)
    (symmetricCompletedLFunction_divisorZeroIndex₀_inv_re_le_norm_inv_sq
      hchi hPrimitive)
    (summable_symmetricCompletedLFunction_divisorZeroIndex₀_norm_inv_sq
      hchi hPrimitive)
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem summable_symmetricCompletedLFunction_zeroKernel_re
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {s : Complex} (hs : 1 < s.re) :
    Summable
      (fun p : SymmetricCompletedZeroIndex chi =>
        (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p)).re) := by
  have hAway : forall p : SymmetricCompletedZeroIndex chi,
      s ≠ Complex.Hadamard.divisorZeroIndex₀_val p := by
    intro p hEqual
    have hUpper :=
      (symmetricCompletedLFunction_divisorZeroIndex₀_re_mem_Ioo
        hchi hPrimitive p).2
    rw [← hEqual] at hUpper
    linarith
  have hCombined :=
    summable_symmetricCompletedLFunction_logDerivTerms_divisorZeroIndex₀
      hchi hPrimitive hAway
  have hCombinedRe :
      Summable
        (fun p : SymmetricCompletedZeroIndex chi =>
          (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p) +
            1 / Complex.Hadamard.divisorZeroIndex₀_val p).re) := by
    have hMapped := Complex.reCLM.summable hCombined
    exact hMapped.congr (fun p => by rfl)
  have hReciprocalRe :=
    summable_symmetricCompletedLFunction_divisorZeroIndex₀_inv_re
      hchi hPrimitive
  have hDifference := hCombinedRe.sub hReciprocalRe
  exact hDifference.congr (fun p => by
    simp)
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem summable_zero_vertical_weight
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (T : Real) :
    Summable (fun p : SymmetricCompletedZeroIndex chi =>
      1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2)) := by
  let s : Complex := ((2 : Real) : Complex) +
    (T : Complex) * Complex.I
  have hsRight : 1 < s.re := by
    dsimp [s]
    simp [Complex.mul_re]
  have hKernelSummable :
      Summable (fun p : SymmetricCompletedZeroIndex chi =>
        (1 / (s - symmetricCompletedZeroValue p)).re) := by
    simpa [symmetricCompletedZeroValue] using
      summable_symmetricCompletedLFunction_zeroKernel_re
        hchi hPrimitive hsRight
  have hWeightNonneg : forall p : SymmetricCompletedZeroIndex chi,
      0 <= 1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2) := by
    intro p
    exact div_nonneg (by norm_num)
      (by nlinarith [sq_nonneg (T - (symmetricCompletedZeroValue p).im)])
  have hWeightPointwise : forall p : SymmetricCompletedZeroIndex chi,
      1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2) <=
        4 * (1 / (s - symmetricCompletedZeroValue p)).re := by
    intro p
    have hStrip : Set.Ioo 0 1 (symmetricCompletedZeroValue p).re :=
      symmetricCompletedZeroValue_re_mem_Ioo hchi hPrimitive p
    have hKernel :=
      BombieriVinogradov.ComplexAnalysis.one_div_vertical_gap_sq_le_zeroKernel_re
        (T := T) hStrip.1 hStrip.2
    rw [show s = ((2 : Real) : Complex) +
        (T : Complex) * Complex.I by rfl]
    calc
      1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2) =
        4 * (1 / (4 *
          (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2))) := by
          field_simp
      _ <= 4 * (1 /
          (((2 : Real) : Complex) + (T : Complex) * Complex.I -
            symmetricCompletedZeroValue p)).re :=
        mul_le_mul_of_nonneg_left hKernel (by norm_num)
  exact Summable.of_nonneg_of_le hWeightNonneg hWeightPointwise
    (hKernelSummable.mul_left 4)
end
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
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem symmetricCompletedLFunction_one_ne_divisorZeroIndex₀_val
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (p : Complex.Hadamard.divisorZeroIndex₀
      (symmetricCompletedLFunction chi) (Set.univ : Set Complex)) :
    (1 : Complex) ≠ Complex.Hadamard.divisorZeroIndex₀_val p := by
  intro hOne
  have hProductAtIndex :=
    Complex.Hadamard.divisorCanonicalProduct_eq_zero_at_index
      1 (symmetricCompletedLFunction chi)
      (summable_symmetricCompletedLFunction_divisorZeroIndex₀_norm_inv_sq
        hchi hPrimitive) p
  rw [← hOne] at hProductAtIndex
  choose P _hDegree hFactorization using
    symmetricCompletedLFunction_hadamard_factorization_no_monomial hchi hPrimitive
  have hFunctionOne := hFactorization 1
  rw [hProductAtIndex, mul_zero] at hFunctionOne
  exact symmetricCompletedLFunction_one_ne_zero hchi hFunctionOne
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.ComplexAnalysis
private theorem hasDerivAt_doubleConjugate
    {f : Complex -> Complex} {f' z : Complex}
    (hf : HasDerivAt f f' ((starRingEnd Complex) z)) :
    HasDerivAt
      (fun w : Complex => (starRingEnd Complex) (f ((starRingEnd Complex) w)))
      ((starRingEnd Complex) f') z := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have hConjTendsto : Filter.Tendsto (starRingEnd Complex)
      (nhdsWithin z {z}ᶜ)
      (nhdsWithin ((starRingEnd Complex) z) {(starRingEnd Complex) z}ᶜ) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (Complex.continuous_conj.tendsto z).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      intro hEqual
      apply hw
      have := congrArg (starRingEnd Complex) hEqual
      simpa [Complex.conj_conj] using this
  have hComposition :=
    (Complex.continuous_conj.tendsto f').comp (hf.comp hConjTendsto)
  refine Filter.Tendsto.congr (fun u => ?_) hComposition
  simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub,
    Complex.conj_conj]
theorem AnalyticAt.conj_conj
    {f : Complex -> Complex} {z : Complex}
    (hf : AnalyticAt Complex f ((starRingEnd Complex) z)) :
    AnalyticAt Complex
      (fun w : Complex => (starRingEnd Complex) (f ((starRingEnd Complex) w))) z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hf ⊢
  have hConj : Filter.Tendsto (starRingEnd Complex)
      (nhds z) (nhds ((starRingEnd Complex) z)) :=
    Complex.continuous_conj.tendsto z
  filter_upwards [hConj.eventually hf] with w hw
  exact (hasDerivAt_doubleConjugate hw.hasDerivAt).differentiableAt
theorem AnalyticAt.analyticOrderAt_conj_conj
    {f : Complex -> Complex} {z : Complex}
    (hf : AnalyticAt Complex f ((starRingEnd Complex) z)) :
    analyticOrderAt
        (fun w : Complex => (starRingEnd Complex) (f ((starRingEnd Complex) w))) z =
      analyticOrderAt f ((starRingEnd Complex) z) := by
  have hConjugateAnalytic :=
    BombieriVinogradov.ComplexAnalysis.AnalyticAt.conj_conj hf
  have hConj : Filter.Tendsto (starRingEnd Complex)
      (nhds z) (nhds ((starRingEnd Complex) z)) :=
    Complex.continuous_conj.tendsto z
  cases hOrder : analyticOrderAt f ((starRingEnd Complex) z) with
  | top =>
      rw [analyticOrderAt_eq_top] at hOrder ⊢
      filter_upwards [hConj.eventually hOrder] with w hw
      rw [hw, map_zero]
  | coe n =>
      rw [hf.analyticOrderAt_eq_natCast] at hOrder
      choose g hg hgZero hFactorization using hOrder
      rw [hConjugateAnalytic.analyticOrderAt_eq_natCast]
      refine Exists.intro
        (fun w : Complex => (starRingEnd Complex) (g ((starRingEnd Complex) w))) ?_
      refine And.intro
        (BombieriVinogradov.ComplexAnalysis.AnalyticAt.conj_conj hg)
        (And.intro ?_ ?_)
      · intro hZero
        apply hgZero
        have := congrArg (starRingEnd Complex) hZero
        simpa [Complex.conj_conj] using this
      · filter_upwards [hConj.eventually hFactorization] with w hw
        rw [hw]
        simp only [smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj]
theorem AnalyticAt.analyticOrderNatAt_conj_conj
    {f : Complex -> Complex} {z : Complex}
    (hf : AnalyticAt Complex f ((starRingEnd Complex) z)) :
    analyticOrderNatAt
        (fun w : Complex => (starRingEnd Complex) (f ((starRingEnd Complex) w))) z =
      analyticOrderNatAt f ((starRingEnd Complex) z) := by
  simpa [analyticOrderNatAt] using congrArg ENat.toNat
    (BombieriVinogradov.ComplexAnalysis.AnalyticAt.analyticOrderAt_conj_conj hf)
end BombieriVinogradov.ComplexAnalysis
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem analyticOrderNatAt_symmetricCompletedLFunction_inv_conj
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (rho : Complex) :
    analyticOrderNatAt (symmetricCompletedLFunction chi⁻¹)
        ((starRingEnd Complex) rho) =
      analyticOrderNatAt (symmetricCompletedLFunction chi) rho := by
  have hAnalytic :
      AnalyticAt Complex (symmetricCompletedLFunction chi) rho :=
    (differentiable_symmetricCompletedLFunction hchi).analyticAt rho
  have hOrder :=
    BombieriVinogradov.ComplexAnalysis.AnalyticAt.analyticOrderNatAt_conj_conj
        (f := symmetricCompletedLFunction chi)
        (z := (starRingEnd Complex) rho)
        (by simpa [Complex.conj_conj] using hAnalytic)
  have hFunctions :
      (fun w : Complex =>
        (starRingEnd Complex)
          (symmetricCompletedLFunction chi ((starRingEnd Complex) w))) =
        symmetricCompletedLFunction chi⁻¹ := by
    funext w
    exact (symmetricCompletedLFunction_inv_eq_conj_conj hchi w).symm
  rw [hFunctions, Complex.conj_conj] at hOrder
  exact hOrder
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
theorem analyticOrderNatAt_symmetricCompletedLFunction_one_sub_conj
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (rho : Complex) :
    analyticOrderNatAt (symmetricCompletedLFunction chi)
        (1 - (starRingEnd Complex) rho) =
      analyticOrderNatAt (symmetricCompletedLFunction chi) rho := by
  calc
    analyticOrderNatAt (symmetricCompletedLFunction chi)
        (1 - (starRingEnd Complex) rho) =
      analyticOrderNatAt (symmetricCompletedLFunction chi⁻¹)
        ((starRingEnd Complex) rho) :=
      analyticOrderNatAt_symmetricCompletedLFunction_one_sub
        hchi hPrimitive ((starRingEnd Complex) rho)
    _ = analyticOrderNatAt (symmetricCompletedLFunction chi) rho :=
      analyticOrderNatAt_symmetricCompletedLFunction_inv_conj hchi rho
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem symmetricCompletedLFunction_divisorMultiplicity_one_sub_conj
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (rho : Complex) :
    Int.toNat
        (MeromorphicOn.divisor (symmetricCompletedLFunction chi)
          (Set.univ : Set Complex) (1 - (starRingEnd Complex) rho)) =
      Int.toNat
        (MeromorphicOn.divisor (symmetricCompletedLFunction chi)
          (Set.univ : Set Complex) rho) := by
  rw [Complex.Hadamard.divisor_univ_eq_analyticOrderNatAt_int
      (differentiable_symmetricCompletedLFunction hchi),
    Complex.Hadamard.divisor_univ_eq_analyticOrderNatAt_int
      (differentiable_symmetricCompletedLFunction hchi)]
  simp only [Int.toNat_natCast]
  exact analyticOrderNatAt_symmetricCompletedLFunction_one_sub_conj
    hchi hPrimitive rho
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
noncomputable def symmetricCompletedZeroReflection
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi) :
    SymmetricCompletedZeroIndex chi -> SymmetricCompletedZeroIndex chi :=
  fun p =>
    let rho := Complex.Hadamard.divisorZeroIndex₀_val p
    have hCount :
        Int.toNat
            (MeromorphicOn.divisor (symmetricCompletedLFunction chi)
              (Set.univ : Set Complex) (1 - (starRingEnd Complex) rho)) =
          Int.toNat
            (MeromorphicOn.divisor (symmetricCompletedLFunction chi)
              (Set.univ : Set Complex) rho) :=
      symmetricCompletedLFunction_divisorMultiplicity_one_sub_conj
        hchi hPrimitive rho
    have hOne : (1 : Complex) ≠ rho :=
      symmetricCompletedLFunction_one_ne_divisorZeroIndex₀_val
        hchi hPrimitive p
    have hNonzero : 1 - (starRingEnd Complex) rho ≠ 0 := by
      intro hZero
      have hReflected := congrArg (starRingEnd Complex) hZero
      have hOneEq : (1 : Complex) = rho := by
        have : (1 : Complex) - rho = 0 := by
          simpa only [map_sub, map_one, map_zero, Complex.conj_conj] using hReflected
        exact sub_eq_zero.mp this
      exact hOne hOneEq
    Subtype.mk
      (Sigma.mk (1 - (starRingEnd Complex) rho)
        (Fin.cast hCount.symm p.1.2))
      hNonzero
end
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
@[simp]
theorem symmetricCompletedZeroReflection_val
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (p : SymmetricCompletedZeroIndex chi) :
    Complex.Hadamard.divisorZeroIndex₀_val
        (symmetricCompletedZeroReflection hchi hPrimitive p) =
      1 - (starRingEnd Complex)
        (Complex.Hadamard.divisorZeroIndex₀_val p) := by
  rfl
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
class SelectableZeroBound : Prop where
  bound :
    exists A : Real, 0 < A ∧
      forall {N : Nat} [NeZero N], 3 ≤ N ->
        forall {chi : DirichletCharacter Complex N},
          chi ≠ 1 -> DirichletCharacter.IsPrimitive chi ->
            forall {s : Complex}, 1 < s.re -> s.re ≤ 2 ->
              forall selected : Set (SymmetricCompletedZeroIndex chi),
                -(logDeriv chi.LFunction s).re ≤
                  -(∑' p : selected,
                    (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p.1)).re) +
                    A * (Real.log N + Real.log (|s.im| + 2))
section
variable [h2Selectable : BombieriVinogradov.SiegelWalfisz.SelectableZeroBound]
include h2Selectable
theorem exists_primitive_selectableZero_logDeriv_bound :
    exists A : Real, 0 < A ∧
      forall {N : Nat} [NeZero N], 3 ≤ N ->
        forall {chi : DirichletCharacter Complex N},
          chi ≠ 1 -> DirichletCharacter.IsPrimitive chi ->
            forall {s : Complex}, 1 < s.re -> s.re ≤ 2 ->
              forall selected : Set (SymmetricCompletedZeroIndex chi),
                -(logDeriv chi.LFunction s).re ≤
                  -(∑' p : selected,
                    (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p.1)).re) +
                    A * (Real.log N + Real.log (|s.im| + 2)) := h2Selectable.bound
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Selectable : BombieriVinogradov.SiegelWalfisz.SelectableZeroBound]
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Selectable h2Hadamard
theorem exists_tsum_zero_vertical_weight_le :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall T : Real,
              (tsum fun p : SymmetricCompletedZeroIndex chi =>
                1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2)) <=
                C * (Real.log N + Real.log (abs T + 2))) := by
  choose A hAPos hSelectable using
    exists_primitive_selectableZero_logDeriv_bound
  let Z : Real :=
    norm (-deriv riemannZeta (((2 : Real) : Complex)) /
      riemannZeta (((2 : Real) : Complex)))
  let D : Real := Real.log 3
  let C : Real := 4 * (A + Z / D)
  have hDPos : 0 < D := by
    dsimp [D]
    exact Real.log_pos (by norm_num)
  have hZNonneg : 0 <= Z := by
    dsimp [Z]
    exact norm_nonneg _
  have hZDivNonneg : 0 <= Z / D :=
    div_nonneg hZNonneg hDPos.le
  have hCPos : 0 < C := by
    dsimp [C]
    nlinarith
  refine Exists.intro C (And.intro hCPos ?_)
  intro N inst hN chi hchi hPrimitive T
  let s : Complex := ((2 : Real) : Complex) +
    (T : Complex) * Complex.I
  let L : Real := Real.log N + Real.log (abs T + 2)
  have hsRe : s.re = 2 := by
    simp [s, Complex.mul_re]
  have hsIm : s.im = T := by
    simp [s, Complex.mul_im]
  have hsRight : 1 < s.re := by
    rw [hsRe]
    norm_num
  have hsUpper : s.re <= 2 := hsRe.le
  have hSelectableAt :=
    hSelectable hN hchi hPrimitive hsRight hsUpper
      (Set.univ : Set (SymmetricCompletedZeroIndex chi))
  have hSelectableFull :
      -(logDeriv chi.LFunction s).re <=
        -(tsum fun p : SymmetricCompletedZeroIndex chi =>
          (1 / (s - symmetricCompletedZeroValue p)).re) +
          A * L := by
    have hSelectableAscii :
        -(logDeriv chi.LFunction s).re <=
          -(tsum fun p :
              (Set.univ : Set (SymmetricCompletedZeroIndex chi)) =>
            (1 / (s - symmetricCompletedZeroValue p.1)).re) +
            A * L := by
      simpa [symmetricCompletedZeroValue, L, hsIm] using hSelectableAt
    have hUnivKernel :
        (tsum fun p :
            (Set.univ : Set (SymmetricCompletedZeroIndex chi)) =>
          (1 / (s - symmetricCompletedZeroValue p.1)).re) =
          tsum fun p : SymmetricCompletedZeroIndex chi =>
            (1 / (s - symmetricCompletedZeroValue p)).re := by
      simpa using
        (tsum_subtype
          (Set.univ : Set (SymmetricCompletedZeroIndex chi))
          (fun p : SymmetricCompletedZeroIndex chi =>
            (1 / (s - symmetricCompletedZeroValue p)).re))
    rw [hUnivKernel] at hSelectableAscii
    exact hSelectableAscii
  have hRight :=
    norm_neg_logDeriv_LFunction_le_zeta_re chi hsRight
  have hLogNorm : norm (logDeriv chi.LFunction s) <= Z := by
    rw [logDeriv_apply]
    rw [hsRe] at hRight
    simpa [Z] using hRight
  have hLogRe : (logDeriv chi.LFunction s).re <= Z :=
    (Complex.re_le_norm _).trans hLogNorm
  have hKernelSummable :
      Summable (fun p : SymmetricCompletedZeroIndex chi =>
        (1 / (s - symmetricCompletedZeroValue p)).re) := by
    simpa [symmetricCompletedZeroValue] using
      summable_symmetricCompletedLFunction_zeroKernel_re
        hchi hPrimitive hsRight
  have hWeightNonneg : forall p : SymmetricCompletedZeroIndex chi,
      0 <= 1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2) := by
    intro p
    exact div_nonneg (by norm_num)
      (by nlinarith [sq_nonneg (T - (symmetricCompletedZeroValue p).im)])
  have hWeightPointwise : forall p : SymmetricCompletedZeroIndex chi,
      1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2) <=
        4 * (1 / (s - symmetricCompletedZeroValue p)).re := by
    intro p
    have hStrip : Set.Ioo 0 1 (symmetricCompletedZeroValue p).re :=
      symmetricCompletedZeroValue_re_mem_Ioo hchi hPrimitive p
    have hKernel :=
      BombieriVinogradov.ComplexAnalysis.one_div_vertical_gap_sq_le_zeroKernel_re
        (T := T) hStrip.1 hStrip.2
    rw [show s = ((2 : Real) : Complex) +
        (T : Complex) * Complex.I by rfl]
    calc
      1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2) =
        4 * (1 / (4 *
          (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2))) := by
          field_simp
      _ <= 4 * (1 /
          (((2 : Real) : Complex) + (T : Complex) * Complex.I -
            symmetricCompletedZeroValue p)).re :=
        mul_le_mul_of_nonneg_left hKernel (by norm_num)
  have hScaledKernelSummable :
      Summable (fun p : SymmetricCompletedZeroIndex chi =>
        4 * (1 / (s - symmetricCompletedZeroValue p)).re) :=
    hKernelSummable.mul_left 4
  have hWeightSummable :
      Summable (fun p : SymmetricCompletedZeroIndex chi =>
        1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2)) :=
    Summable.of_nonneg_of_le hWeightNonneg hWeightPointwise
      hScaledKernelSummable
  have hWeightLeKernel :
      (tsum fun p : SymmetricCompletedZeroIndex chi =>
        1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2)) <=
        4 * (tsum fun p : SymmetricCompletedZeroIndex chi =>
          (1 / (s - symmetricCompletedZeroValue p)).re) := by
    calc
      (tsum fun p : SymmetricCompletedZeroIndex chi =>
          1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2)) <=
        tsum (fun p : SymmetricCompletedZeroIndex chi =>
          4 * (1 / (s - symmetricCompletedZeroValue p)).re) :=
        hWeightSummable.tsum_le_tsum hWeightPointwise
          hScaledKernelSummable
      _ = 4 * (tsum fun p : SymmetricCompletedZeroIndex chi =>
          (1 / (s - symmetricCompletedZeroValue p)).re) :=
        hKernelSummable.tsum_mul_left 4
  have hKernelUpper :
      (tsum fun p : SymmetricCompletedZeroIndex chi =>
        (1 / (s - symmetricCompletedZeroValue p)).re) <=
        Z + A * L := by
    linarith
  have hRaw :
      (tsum fun p : SymmetricCompletedZeroIndex chi =>
        1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2)) <=
        4 * (Z + A * L) :=
    hWeightLeKernel.trans
      (mul_le_mul_of_nonneg_left hKernelUpper (by norm_num))
  have hLogNLower : Real.log 3 <= Real.log N := by
    apply Real.log_le_log (by norm_num)
    exact Nat.cast_le.mpr hN
  have hLogHeightNonneg : 0 <= Real.log (abs T + 2) :=
    Real.log_nonneg (by linarith [abs_nonneg T])
  have hDLeL : D <= L := by
    dsimp [D, L]
    linarith
  have hZAbsorb : Z <= (Z / D) * L := by
    calc
      Z = (Z / D) * D := by
        field_simp [ne_of_gt hDPos]
      _ <= (Z / D) * L :=
        mul_le_mul_of_nonneg_left hDLeL hZDivNonneg
  calc
    (tsum fun p : SymmetricCompletedZeroIndex chi =>
        1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2)) <=
      4 * (Z + A * L) := hRaw
    _ <= 4 * ((Z / D) * L + A * L) := by
      nlinarith
    _ = C * (Real.log N + Real.log (abs T + 2)) := by
      dsimp [C, L]
      ring
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem one_half_le_zero_vertical_weight_of_lt
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T : Real} {p : SymmetricCompletedZeroIndex chi}
    (hp : abs (T - (symmetricCompletedZeroValue p).im) < 1) :
    (1 : Real) / 2 <=
      1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2) := by
  have hSq : (T - (symmetricCompletedZeroValue p).im) ^ 2 < 1 := by
    have hSqAbs :
        (T - (symmetricCompletedZeroValue p).im) ^ 2 < (1 : Real) ^ 2 :=
      (sq_lt_sq).2 (by simpa using hp)
    simpa using hSqAbs
  have hDenPos :
      0 < 1 + (T - (symmetricCompletedZeroValue p).im) ^ 2 := by
    nlinarith [sq_nonneg (T - (symmetricCompletedZeroValue p).im)]
  have hDenLe :
      1 + (T - (symmetricCompletedZeroValue p).im) ^ 2 <= 2 := by
    linarith
  exact one_div_le_one_div_of_le hDenPos hDenLe
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem finite_zeroHeightWindow
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (T : Real) :
    Set.Finite (zeroHeightWindow (chi := chi) T) := by
  let weight : SymmetricCompletedZeroIndex chi -> Real := fun p =>
    1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2)
  have hSummable : Summable weight := by
    simpa [weight] using
      summable_zero_vertical_weight hchi hPrimitive T
  have hEventually :
      Filter.Eventually (fun p => weight p < (1 : Real) / 2)
        Filter.cofinite :=
    hSummable.tendsto_cofinite_zero.eventually_lt_const (by norm_num)
  have hLargeFinite :
      Set.Finite {p | Not (weight p < (1 : Real) / 2)} :=
    Filter.eventually_cofinite.mp hEventually
  refine hLargeFinite.subset ?_
  intro p hp
  change abs (T - (symmetricCompletedZeroValue p).im) < 1 at hp
  change Not (weight p < (1 : Real) / 2)
  exact not_lt_of_ge
    (by
      simpa [weight] using
        one_half_le_zero_vertical_weight_of_lt hp)
end
section
variable [h2Selectable : BombieriVinogradov.SiegelWalfisz.SelectableZeroBound]
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Selectable h2Hadamard
theorem exists_ncard_zeroHeightWindow_le :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall T : Real,
              And (Set.Finite (zeroHeightWindow (chi := chi) T))
                (((zeroHeightWindow (chi := chi) T).ncard : Real) <=
                  C * (Real.log N + Real.log (abs T + 2)))) := by
  choose C hCPos hBound using exists_tsum_zero_vertical_weight_le
  refine Exists.intro (2 * C) (And.intro (by nlinarith) ?_)
  intro N inst hN chi hchi hPrimitive T
  have hFinite : Set.Finite (zeroHeightWindow (chi := chi) T) :=
    finite_zeroHeightWindow hchi hPrimitive T
  refine And.intro hFinite ?_
  let weight : SymmetricCompletedZeroIndex chi -> Real := fun p =>
    1 / (1 + (T - (symmetricCompletedZeroValue p).im) ^ 2)
  have hSummable : Summable weight := by
    simpa [weight] using
      summable_zero_vertical_weight hchi hPrimitive T
  have hWeightNonneg : forall p : SymmetricCompletedZeroIndex chi,
      0 <= weight p := by
    intro p
    exact div_nonneg (by norm_num)
      (by nlinarith [sq_nonneg (T - (symmetricCompletedZeroValue p).im)])
  have hCardHalf :
      ((zeroHeightWindow (chi := chi) T).ncard : Real) / 2 <=
        Finset.sum hFinite.toFinset weight := by
    rw [Set.ncard_eq_toFinset_card _ hFinite]
    calc
      (hFinite.toFinset.card : Real) / 2 =
          Finset.sum hFinite.toFinset (fun _ => (1 : Real) / 2) := by
        simp [div_eq_mul_inv]
      _ <= Finset.sum hFinite.toFinset weight :=
        Finset.sum_le_sum (fun p hp => by
          have hpWindow := (hFinite.mem_toFinset).mp hp
          change abs (T - (symmetricCompletedZeroValue p).im) < 1
            at hpWindow
          simpa [weight] using
            one_half_le_zero_vertical_weight_of_lt hpWindow)
  have hFiniteSumLeTsum :
      Finset.sum hFinite.toFinset weight <= tsum weight :=
    Summable.sum_le_tsum hFinite.toFinset
      (fun p _ => hWeightNonneg p) hSummable
  have hCountLeTsum :
      ((zeroHeightWindow (chi := chi) T).ncard : Real) / 2 <=
        tsum weight :=
    hCardHalf.trans hFiniteSumLeTsum
  have hTsumBound :
      tsum weight <= C * (Real.log N + Real.log (abs T + 2)) := by
    simpa [weight] using hBound hN hchi hPrimitive T
  nlinarith [hCountLeTsum.trans hTsumBound]
end
end BombieriVinogradov.SiegelWalfisz
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem card_retainedCriticalZeroBand_le_two_windows
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (T : Real) (exceptional : Option Complex) (k : Nat) :
    (retainedCriticalZeroBand chi T exceptional k).card <=
      (zeroHeightWindow (chi := chi) (k : Real)).ncard +
        (zeroHeightWindow (chi := chi) (-(k : Real))).ncard := by
  let band := retainedCriticalZeroBand chi T exceptional k
  let pos : Set (SymmetricCompletedZeroIndex chi) :=
    zeroHeightWindow (chi := chi) (k : Real)
  let neg : Set (SymmetricCompletedZeroIndex chi) :=
    zeroHeightWindow (chi := chi) (-(k : Real))
  let combined : Set (SymmetricCompletedZeroIndex chi) :=
    Set.union pos neg
  have hPosFinite : Set.Finite pos := by
    simpa [pos] using
      finite_zeroHeightWindow hchi hPrimitive (k : Real)
  have hNegFinite : Set.Finite neg := by
    simpa [neg] using
      finite_zeroHeightWindow hchi hPrimitive (-(k : Real))
  have hCombinedFinite : Set.Finite combined := by
    dsimp [combined]
    exact hPosFinite.union hNegFinite
  have hSubset :
      forall p,
        (band : Set (SymmetricCompletedZeroIndex chi)) p ->
          combined p := by
    intro p hp
    change Or (pos p) (neg p)
    simpa [band, pos, neg] using
      mem_pos_or_neg_zeroHeightWindow_of_mem_retainedCriticalZeroBand hp
  have hBandNcard :
      (band : Set (SymmetricCompletedZeroIndex chi)).ncard <=
        combined.ncard :=
    Set.ncard_le_ncard hSubset hCombinedFinite
  have hCard : band.card <= combined.ncard := by
    simpa only [Set.ncard_coe_finset] using hBandNcard
  have hUnion : combined.ncard <= pos.ncard + neg.ncard := by
    dsimp [combined]
    exact Set.ncard_union_le pos neg
  simpa [band, pos, neg] using hCard.trans hUnion
end
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Selectable : BombieriVinogradov.SiegelWalfisz.SelectableZeroBound]
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Selectable h2Hadamard
theorem exists_card_retainedCriticalZeroBand_le :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall (T : Real) (exceptional : Option Complex) (k : Nat),
              ((retainedCriticalZeroBand chi T exceptional k).card : Real) <=
                C * (Real.log N + Real.log ((k : Real) + 2))) := by
  choose C hCPos hCount using exists_ncard_zeroHeightWindow_le
  refine Exists.intro (2 * C) (And.intro (mul_pos (by norm_num) hCPos) ?_)
  intro N inst hN chi hchi hPrimitive T exceptional k
  have hCardNat :
      (retainedCriticalZeroBand chi T exceptional k).card <=
        (zeroHeightWindow (chi := chi) (k : Real)).ncard +
          (zeroHeightWindow (chi := chi) (-(k : Real))).ncard :=
    card_retainedCriticalZeroBand_le_two_windows
      hchi hPrimitive T exceptional k
  have hCardReal :
      ((retainedCriticalZeroBand chi T exceptional k).card : Real) <=
        ((zeroHeightWindow (chi := chi) (k : Real)).ncard : Real) +
          ((zeroHeightWindow (chi := chi) (-(k : Real))).ncard : Real) := by
    simpa only [Nat.cast_add] using
      ((Nat.cast_le).2 hCardNat)
  have hkNonneg : 0 <= (k : Real) := Nat.cast_nonneg k
  have hPosBound :
      ((zeroHeightWindow (chi := chi) (k : Real)).ncard : Real) <=
        C * (Real.log N + Real.log ((k : Real) + 2)) := by
    simpa [abs_of_nonneg hkNonneg] using
      (hCount hN hchi hPrimitive (k : Real)).2
  have hNegBound :
      ((zeroHeightWindow (chi := chi) (-(k : Real))).ncard : Real) <=
        C * (Real.log N + Real.log ((k : Real) + 2)) := by
    simpa [abs_neg, abs_of_nonneg hkNonneg] using
      (hCount hN hchi hPrimitive (-(k : Real))).2
  nlinarith
end
end BombieriVinogradov.SiegelWalfisz
end
end
section
namespace BombieriVinogradov.ComplexAnalysis
theorem norm_one_div_le_scale_div_of_re_gap
    {c L : Real} (hc : 0 < c) (hL : 0 < L)
    {rho : Complex} (hGap : c / L <= rho.re) :
    norm (1 / rho) <= L / c := by
  have hNormLower : c / L <= norm rho :=
    hGap.trans
      ((le_abs_self rho.re).trans (Complex.abs_re_le_norm rho))
  have hReciprocal : 1 / norm rho <= 1 / (c / L) :=
    one_div_le_one_div_of_le (div_pos hc hL) hNormLower
  have hNormOne : norm (1 : Complex) = 1 := by
    simpa using
      Complex.norm_of_nonneg (show 0 <= (1 : Real) by norm_num)
  calc
    norm (1 / rho) = 1 / norm rho := by
      rw [Complex.norm_div, hNormOne]
    _ <= 1 / (c / L) := hReciprocal
    _ = L / c := one_div_div c L
end BombieriVinogradov.ComplexAnalysis
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem LFunction_eq_zero_of_mem_criticalStripZeroTruncation
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hchi : chi ≠ 1) (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {T : Real} {p : SymmetricCompletedZeroIndex chi}
    (hp : p ∈ criticalStripZeroTruncation chi T) :
    chi.LFunction (Complex.Hadamard.divisorZeroIndex₀_val p) = 0 := by
  have hpStrip := mem_criticalStripZeroTruncation_iff.mp hp
  have hpRePos : 0 < (Complex.Hadamard.divisorZeroIndex₀_val p).re :=
    hpStrip.1
  have hCompleted :=
    symmetricCompletedLFunction_divisorZeroIndex₀_apply_eq_zero
      hchi hPrimitive p
  have hProduct :=
    DirichletCharacter.completedLFunction_eq_LFunction_mul_gammaFactor_of_re_pos
      chi hpRePos
  rw [symmetricCompletedLFunction, hProduct] at hCompleted
  have hN : (N : Complex) ≠ 0 := by
    exact_mod_cast NeZero.ne N
  have hNormalizationNe :
      (N : Complex) ^ ((Complex.Hadamard.divisorZeroIndex₀_val p) / 2) ≠ 0 := by
    simp [hN]
  have hGammaNe :
      chi.gammaFactor (Complex.Hadamard.divisorZeroIndex₀_val p) ≠ 0 :=
    DirichletCharacter.gammaFactor_ne_zero_of_re_pos chi hpRePos
  have hInnerZero := (mul_eq_zero.mp hCompleted).resolve_left hNormalizationNe
  exact (mul_eq_zero.mp hInnerZero).resolve_right hGammaNe
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem isRetainedZero_one_sub_conj
    {c : Real} {N : Nat} [NeZero N]
    {chi : DirichletCharacter Complex N}
    {exceptional : Option Complex}
    (hChoice : IsExceptionalZeroChoice c chi exceptional)
    {rho : Complex} (hRetained : IsRetainedZero exceptional rho) :
    IsRetainedZero exceptional
      (1 - (starRingEnd Complex) rho) := by
  cases exceptional
  case none =>
    trivial
  case some beta =>
    change IsExceptionalZero c chi beta at hChoice
    change And (Ne rho beta) (Ne rho (1 - beta)) at hRetained
    change And
      (Ne (1 - (starRingEnd Complex) rho) beta)
      (Ne (1 - (starRingEnd Complex) rho) (1 - beta))
    have hBetaConj : (starRingEnd Complex) beta = beta := by
      apply Complex.ext <;> simp [hChoice.2.1]
    have hBetaReflect :
        1 - (starRingEnd Complex) beta = 1 - beta := by
      rw [hBetaConj]
    have hReflectInvolutive (z : Complex) :
        1 - (starRingEnd Complex)
            (1 - (starRingEnd Complex) z) = z := by
      simp only [map_sub, map_one, Complex.conj_conj,
        sub_sub_cancel]
    have hFirst :
        Ne (1 - (starRingEnd Complex) rho) beta := by
      intro hEq
      apply hRetained.2
      calc
        rho = 1 - (starRingEnd Complex)
            (1 - (starRingEnd Complex) rho) :=
          (hReflectInvolutive rho).symm
        _ = 1 - (starRingEnd Complex) beta := by rw [hEq]
        _ = 1 - beta := hBetaReflect
    have hSecond :
        Ne (1 - (starRingEnd Complex) rho) (1 - beta) := by
      intro hEq
      apply hRetained.1
      have hReflectedEq :
          1 - (starRingEnd Complex) rho =
            1 - (starRingEnd Complex) beta :=
        hEq.trans hBetaReflect.symm
      calc
        rho = 1 - (starRingEnd Complex)
            (1 - (starRingEnd Complex) rho) :=
          (hReflectInvolutive rho).symm
        _ = 1 - (starRingEnd Complex)
            (1 - (starRingEnd Complex) beta) := by
          rw [hReflectedEq]
        _ = beta := hReflectInvolutive beta
    exact And.intro hFirst hSecond
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem symmetricCompletedZeroReflection_mem_retainedCriticalZeroIndices
    {c : Real} {N : Nat} [NeZero N]
    {chi : DirichletCharacter Complex N}
    (hchi : Ne chi 1)
    (hPrimitive : DirichletCharacter.IsPrimitive chi)
    {exceptional : Option Complex}
    (hChoice : IsExceptionalZeroChoice c chi exceptional)
    {T : Real} {p : SymmetricCompletedZeroIndex chi}
    (hp : (retainedCriticalZeroIndices chi T exceptional :
      Set (SymmetricCompletedZeroIndex chi)) p) :
    (retainedCriticalZeroIndices chi T exceptional :
      Set (SymmetricCompletedZeroIndex chi))
        (symmetricCompletedZeroReflection hchi hPrimitive p) := by
  have hpData :=
    (mem_retainedCriticalZeroIndices_iff (p := p)).mp hp
  have hpStrip :
      And (0 < (symmetricCompletedZeroValue p).re)
        (And ((symmetricCompletedZeroValue p).re < 1)
          (abs (symmetricCompletedZeroValue p).im < T)) := by
    simpa [symmetricCompletedZeroValue] using
      (mem_criticalStripZeroTruncation_iff.mp hpData.1)
  have hpRetained :
      IsRetainedZero exceptional (symmetricCompletedZeroValue p) := by
    simpa [symmetricCompletedZeroValue] using hpData.2
  have hReflectedValue :
      symmetricCompletedZeroValue
          (symmetricCompletedZeroReflection hchi hPrimitive p) =
        1 - (starRingEnd Complex) (symmetricCompletedZeroValue p) := by
    exact symmetricCompletedZeroReflection_val hchi hPrimitive p
  have hReflectedRe :
      (1 - (starRingEnd Complex)
        (symmetricCompletedZeroValue p)).re =
          1 - (symmetricCompletedZeroValue p).re := by
    simp
  have hReflectedIm :
      (1 - (starRingEnd Complex)
        (symmetricCompletedZeroValue p)).im =
          (symmetricCompletedZeroValue p).im := by
    simp
  have hReflectedStrip :
      And
        (0 < (symmetricCompletedZeroValue
          (symmetricCompletedZeroReflection hchi hPrimitive p)).re)
        (And
          ((symmetricCompletedZeroValue
            (symmetricCompletedZeroReflection hchi hPrimitive p)).re < 1)
          (abs (symmetricCompletedZeroValue
            (symmetricCompletedZeroReflection hchi hPrimitive p)).im < T)) := by
    rw [hReflectedValue, hReflectedRe, hReflectedIm]
    exact And.intro (by linarith [hpStrip.2.1])
      (And.intro (by linarith [hpStrip.1]) hpStrip.2.2)
  have hReflectedRetained :
      IsRetainedZero exceptional
        (symmetricCompletedZeroValue
          (symmetricCompletedZeroReflection hchi hPrimitive p)) := by
    rw [hReflectedValue]
    exact isRetainedZero_one_sub_conj hChoice hpRetained
  have hCriticalMembership :
      (criticalStripZeroTruncation chi T :
        Set (SymmetricCompletedZeroIndex chi))
          (symmetricCompletedZeroReflection hchi hPrimitive p) :=
    (mem_criticalStripZeroTruncation_iff
      (p := symmetricCompletedZeroReflection hchi hPrimitive p)).mpr
        (by simpa [symmetricCompletedZeroValue] using hReflectedStrip)
  exact (mem_retainedCriticalZeroIndices_iff
    (p := symmetricCompletedZeroReflection hchi hPrimitive p)).mpr
      (And.intro hCriticalMembership
        (by simpa [symmetricCompletedZeroValue] using
          hReflectedRetained))
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem retainedLFunctionZero_gap_from_one
    {c : Real} (hc : 0 < c)
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hN : 3 <= N)
    (hRegularGap : forall s : Complex,
      0 < s.re -> chi.LFunction s = 0 ->
        Or (Ne (chi ^ 2) 1) (Ne s.im 0) ->
          c / (Real.log N + Real.log (abs s.im + 2)) <=
            1 - s.re)
    (hRealUnique : forall s t : Complex,
      0 < s.re -> 0 < t.re ->
        chi.LFunction s = 0 -> chi.LFunction t = 0 ->
          s.im = 0 -> t.im = 0 ->
            1 - s.re <= c / Real.log N ->
              1 - t.re <= c / Real.log N -> s = t)
    {exceptional : Option Complex}
    (hChoice : IsExceptionalZeroChoice c chi exceptional)
    {rho : Complex} (hrhoZero : chi.LFunction rho = 0)
    (hrhoPos : 0 < rho.re) (hrhoLt : rho.re < 1)
    (hrhoRetained : IsRetainedZero exceptional rho) :
    c / (Real.log N + Real.log (abs rho.im + 2)) <=
      1 - rho.re := by
  by_cases hRegular : Or (Ne (chi ^ 2) 1) (Ne rho.im 0)
  case pos =>
    exact hRegularGap rho hrhoPos hrhoZero hRegular
  case neg =>
    have hNotRegular := not_or.mp hRegular
    have hIm : rho.im = 0 :=
      not_ne_iff.mp hNotRegular.2
    have hThreeReal : (3 : Real) <= (N : Real) :=
      (Nat.cast_le).2 hN
    have hLogThreePos : 0 < Real.log (3 : Real) :=
      Real.log_pos (by norm_num)
    have hLogNLower : Real.log (3 : Real) <= Real.log N :=
      Real.log_le_log (by norm_num) hThreeReal
    have hLogNPos : 0 < Real.log N :=
      hLogThreePos.trans_le hLogNLower
    have hGapLogN :
        c / Real.log N <= 1 - rho.re := by
      apply le_of_not_gt
      intro hTooClose
      have hExceptional : IsExceptionalZero c chi rho :=
        And.intro hrhoZero
          (And.intro hIm
            (And.intro hrhoPos
              (And.intro hrhoLt (by linarith))))
      cases exceptional
      case none =>
        change Not (Exists fun z : Complex =>
          IsExceptionalZero c chi z) at hChoice
        exact hChoice (Exists.intro rho hExceptional)
      case some beta =>
        change IsExceptionalZero c chi beta at hChoice
        change And (Ne rho beta) (Ne rho (1 - beta)) at hrhoRetained
        have hrhoGap : 1 - rho.re <= c / Real.log N :=
          hTooClose.le
        have hbetaGap : 1 - beta.re <= c / Real.log N := by
          linarith [hChoice.2.2.2.2]
        have hEq := hRealUnique rho beta
          hrhoPos hChoice.2.2.1 hrhoZero hChoice.1
          hIm hChoice.2.1 hrhoGap hbetaGap
        exact hrhoRetained.1 hEq
    have hLogHeightNonneg :
        0 <= Real.log (abs rho.im + 2) := by
      apply Real.log_nonneg
      linarith [abs_nonneg rho.im]
    have hScale :
        c / (Real.log N + Real.log (abs rho.im + 2)) <=
          c / Real.log N :=
      div_le_div_of_nonneg_left hc.le hLogNPos
        (le_add_of_nonneg_right hLogHeightNonneg)
    exact hScale.trans hGapLogN
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem retainedCriticalZero_re_gap
    {c : Real} (hc : 0 < c)
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hN : 3 <= N) (hchi : Ne chi 1)
    (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (hRegularGap : forall s : Complex,
      0 < s.re -> chi.LFunction s = 0 ->
        Or (Ne (chi ^ 2) 1) (Ne s.im 0) ->
          c / (Real.log N + Real.log (abs s.im + 2)) <=
            1 - s.re)
    (hRealUnique : forall s t : Complex,
      0 < s.re -> 0 < t.re ->
        chi.LFunction s = 0 -> chi.LFunction t = 0 ->
          s.im = 0 -> t.im = 0 ->
            1 - s.re <= c / Real.log N ->
              1 - t.re <= c / Real.log N -> s = t)
    {exceptional : Option Complex}
    (hChoice : IsExceptionalZeroChoice c chi exceptional)
    {T : Real} {p : SymmetricCompletedZeroIndex chi}
    (hp : (retainedCriticalZeroIndices chi T exceptional :
      Set (SymmetricCompletedZeroIndex chi)) p) :
    c / (Real.log N +
      Real.log (abs (symmetricCompletedZeroValue p).im + 2)) <=
        (symmetricCompletedZeroValue p).re := by
  let pReflected : SymmetricCompletedZeroIndex chi :=
    symmetricCompletedZeroReflection hchi hPrimitive p
  have hpReflected :
      (retainedCriticalZeroIndices chi T exceptional :
        Set (SymmetricCompletedZeroIndex chi)) pReflected := by
    dsimp [pReflected]
    exact symmetricCompletedZeroReflection_mem_retainedCriticalZeroIndices
      hchi hPrimitive hChoice hp
  have hpReflectedData :=
    (mem_retainedCriticalZeroIndices_iff
      (p := pReflected)).mp hpReflected
  have hpReflectedStrip :
      And (0 < (symmetricCompletedZeroValue pReflected).re)
        ((symmetricCompletedZeroValue pReflected).re < 1) := by
    have hRaw :=
      mem_criticalStripZeroTruncation_iff.mp hpReflectedData.1
    exact And.intro hRaw.1 hRaw.2.1
  have hpReflectedZero :
      chi.LFunction (symmetricCompletedZeroValue pReflected) = 0 := by
    simpa [symmetricCompletedZeroValue] using
      LFunction_eq_zero_of_mem_criticalStripZeroTruncation
        hchi hPrimitive hpReflectedData.1
  have hpReflectedRetained :
      IsRetainedZero exceptional
        (symmetricCompletedZeroValue pReflected) := by
    simpa [symmetricCompletedZeroValue] using hpReflectedData.2
  have hRight := retainedLFunctionZero_gap_from_one
    hc hN hRegularGap hRealUnique hChoice
      hpReflectedZero hpReflectedStrip.1 hpReflectedStrip.2
        hpReflectedRetained
  have hReflectedValue :
      symmetricCompletedZeroValue pReflected =
        1 - (starRingEnd Complex) (symmetricCompletedZeroValue p) := by
    dsimp [pReflected]
    exact symmetricCompletedZeroReflection_val hchi hPrimitive p
  simpa [hReflectedValue] using hRight
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem norm_one_div_retainedCriticalZero_le
    {c : Real} (hc : 0 < c)
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hN : 3 <= N) (hchi : Ne chi 1)
    (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (hRegularGap : forall s : Complex,
      0 < s.re -> chi.LFunction s = 0 ->
        Or (Ne (chi ^ 2) 1) (Ne s.im 0) ->
          c / (Real.log N + Real.log (abs s.im + 2)) <=
            1 - s.re)
    (hRealUnique : forall s t : Complex,
      0 < s.re -> 0 < t.re ->
        chi.LFunction s = 0 -> chi.LFunction t = 0 ->
          s.im = 0 -> t.im = 0 ->
            1 - s.re <= c / Real.log N ->
              1 - t.re <= c / Real.log N -> s = t)
    {exceptional : Option Complex}
    (hChoice : IsExceptionalZeroChoice c chi exceptional)
    {T : Real} {p : SymmetricCompletedZeroIndex chi}
    (hp : (retainedCriticalZeroIndices chi T exceptional :
      Set (SymmetricCompletedZeroIndex chi)) p) :
    norm (1 / symmetricCompletedZeroValue p) <=
      (Real.log N +
        Real.log (abs (symmetricCompletedZeroValue p).im + 2)) / c := by
  let L : Real := Real.log N +
    Real.log (abs (symmetricCompletedZeroValue p).im + 2)
  have hThreeReal : (3 : Real) <= (N : Real) :=
    (Nat.cast_le).2 hN
  have hLogThreePos : 0 < Real.log (3 : Real) :=
    Real.log_pos (by norm_num)
  have hLogNLower : Real.log (3 : Real) <= Real.log N :=
    Real.log_le_log (by norm_num) hThreeReal
  have hLogNPos : 0 < Real.log N :=
    hLogThreePos.trans_le hLogNLower
  have hLogHeightNonneg :
      0 <= Real.log (abs (symmetricCompletedZeroValue p).im + 2) := by
    apply Real.log_nonneg
    linarith [abs_nonneg (symmetricCompletedZeroValue p).im]
  have hLPos : 0 < L := by
    dsimp [L]
    linarith
  have hGap := retainedCriticalZero_re_gap
    hc hN hchi hPrimitive hRegularGap hRealUnique hChoice hp
  have hBound :
      norm (1 / symmetricCompletedZeroValue p) <= L / c :=
    BombieriVinogradov.ComplexAnalysis.norm_one_div_le_scale_div_of_re_gap
      hc hLPos
        (by simpa [L] using hGap)
  simpa [L] using hBound
end
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem norm_one_div_retainedCriticalZeroBand_zero_le
    {c : Real} (hc : 0 < c)
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hN : 3 <= N) (hchi : Ne chi 1)
    (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (hRegularGap : forall s : Complex,
      0 < s.re -> chi.LFunction s = 0 ->
        Or (Ne (chi ^ 2) 1) (Ne s.im 0) ->
          c / (Real.log N + Real.log (abs s.im + 2)) <=
            1 - s.re)
    (hRealUnique : forall s t : Complex,
      0 < s.re -> 0 < t.re ->
        chi.LFunction s = 0 -> chi.LFunction t = 0 ->
          s.im = 0 -> t.im = 0 ->
            1 - s.re <= c / Real.log N ->
              1 - t.re <= c / Real.log N -> s = t)
    {exceptional : Option Complex}
    (hChoice : IsExceptionalZeroChoice c chi exceptional)
    {T : Real} {p : SymmetricCompletedZeroIndex chi}
    (hp : (retainedCriticalZeroBand chi T exceptional 0 :
      Set (SymmetricCompletedZeroIndex chi)) p) :
    norm (1 / symmetricCompletedZeroValue p) <=
      (Real.log N + Real.log 3) / c := by
  have hBand := (mem_retainedCriticalZeroBand_iff).mp hp
  have hBase :
      norm (1 / symmetricCompletedZeroValue p) <=
        (Real.log N +
          Real.log (abs (symmetricCompletedZeroValue p).im + 2)) / c :=
    norm_one_div_retainedCriticalZero_le hc hN hchi hPrimitive
      hRegularGap hRealUnique hChoice hBand.1
  have hAbsLtOne :
      abs (symmetricCompletedZeroValue p).im < 1 := by
    simpa using hBand.2.2
  have hArgPos :
      0 < abs (symmetricCompletedZeroValue p).im + 2 := by
    linarith [abs_nonneg (symmetricCompletedZeroValue p).im]
  have hArgLeThree :
      abs (symmetricCompletedZeroValue p).im + 2 <= 3 := by
    linarith
  have hLogHeight :
      Real.log (abs (symmetricCompletedZeroValue p).im + 2) <=
        Real.log 3 :=
    Real.log_le_log hArgPos hArgLeThree
  have hNumerator :
      Real.log N +
          Real.log (abs (symmetricCompletedZeroValue p).im + 2) <=
        Real.log N + Real.log 3 := by
    simpa [add_comm] using add_le_add_left hLogHeight (Real.log N)
  exact hBase.trans
    (div_le_div_of_nonneg_right hNumerator (le_of_lt hc))
end
end BombieriVinogradov.SiegelWalfisz
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Hadamard
theorem sum_norm_one_div_retainedCriticalZeroBand_zero_le
    {c A : Real} (hc : 0 < c) (hA : 0 < A)
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    (hN : 3 <= N) (hchi : Ne chi 1)
    (hPrimitive : DirichletCharacter.IsPrimitive chi)
    (hRegularGap : forall s : Complex,
      0 < s.re -> chi.LFunction s = 0 ->
        Or (Ne (chi ^ 2) 1) (Ne s.im 0) ->
          c / (Real.log N + Real.log (abs s.im + 2)) <= 1 - s.re)
    (hRealUnique : forall s t : Complex,
      0 < s.re -> 0 < t.re ->
        chi.LFunction s = 0 -> chi.LFunction t = 0 ->
          s.im = 0 -> t.im = 0 ->
            1 - s.re <= c / Real.log N ->
              1 - t.re <= c / Real.log N -> s = t)
    {exceptional : Option Complex}
    (hChoice : IsExceptionalZeroChoice c chi exceptional)
    (T : Real)
    (hCard : ((retainedCriticalZeroBand chi T exceptional 0).card : Real) <=
      A * (Real.log N + Real.log 2)) :
    Finset.sum (retainedCriticalZeroBand chi T exceptional 0)
        (fun p => norm (1 / symmetricCompletedZeroValue p)) <=
      (A / c) * (Real.log N + 2) ^ 2 := by
  let band := retainedCriticalZeroBand chi T exceptional 0
  let M := (Real.log N + Real.log 3) / c
  have hThreeReal : (3 : Real) <= (N : Real) :=
    (Nat.cast_le).2 hN
  have hOneReal : (1 : Real) <= (N : Real) :=
    by linarith
  have hLogNNonneg : 0 <= Real.log N :=
    Real.log_nonneg hOneReal
  have hLogThreeNonneg : 0 <= Real.log (3 : Real) :=
    Real.log_nonneg (by norm_num)
  have hMNonneg : 0 <= M := by
    dsimp [M]
    exact div_nonneg (add_nonneg hLogNNonneg hLogThreeNonneg)
      (le_of_lt hc)
  have hSumNsmul := Finset.sum_le_card_nsmul band
    (fun p => norm (1 / symmetricCompletedZeroValue p)) M
    (by
      intro p hp
      dsimp [M]
      have hpBand :
          (retainedCriticalZeroBand chi T exceptional 0 :
            Set (SymmetricCompletedZeroIndex chi)) p := hp
      exact norm_one_div_retainedCriticalZeroBand_zero_le (T := T)
        hc hN hchi hPrimitive hRegularGap hRealUnique hChoice
        hpBand)
  have hSum :
      Finset.sum band (fun p => norm (1 / symmetricCompletedZeroValue p)) <=
        (band.card : Real) * M := by
    simpa only [nsmul_eq_mul] using hSumNsmul
  have hLogTwoLeTwo : Real.log (2 : Real) <= 2 := by
    have h := Real.log_le_sub_one_of_pos
      (show 0 < (2 : Real) by norm_num)
    norm_num at h
    linarith
  have hLogThreeLeTwo : Real.log (3 : Real) <= 2 := by
    have h := Real.log_le_sub_one_of_pos
      (show 0 < (3 : Real) by norm_num)
    norm_num at h
    exact h
  have hFactorTwo :
      Real.log N + Real.log 2 <= Real.log N + 2 := by linarith
  have hFactorThree :
      Real.log N + Real.log 3 <= Real.log N + 2 := by linarith
  have hScaleNonneg : 0 <= Real.log N + 2 := by linarith
  have hCardLe : (band.card : Real) <= A * (Real.log N + 2) := by
    apply (show (band.card : Real) <=
      A * (Real.log N + Real.log 2) by simpa [band] using hCard).trans
    exact mul_le_mul_of_nonneg_left hFactorTwo (le_of_lt hA)
  have hMLe : M <= (Real.log N + 2) / c := by
    dsimp [M]
    exact div_le_div_of_nonneg_right hFactorThree (le_of_lt hc)
  calc
    Finset.sum band (fun p => norm (1 / symmetricCompletedZeroValue p)) <=
        (band.card : Real) * M := hSum
    _ <= (A * (Real.log N + 2)) * M :=
      mul_le_mul_of_nonneg_right hCardLe hMNonneg
    _ <= (A * (Real.log N + 2)) * ((Real.log N + 2) / c) :=
      mul_le_mul_of_nonneg_left hMLe
        (mul_nonneg (le_of_lt hA) hScaleNonneg)
    _ = (A / c) * (Real.log N + 2) ^ 2 := by ring
end
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Selectable : BombieriVinogradov.SiegelWalfisz.SelectableZeroBound]
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Selectable h2Hadamard
theorem exists_sum_norm_one_div_retainedCriticalZeroBand_zero_le
    {c : Real} (hc : 0 < c) :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
          (forall s : Complex,
            0 < s.re -> chi.LFunction s = 0 ->
              Or (Ne (chi ^ 2) 1) (Ne s.im 0) ->
                c / (Real.log N + Real.log (abs s.im + 2)) <=
                  1 - s.re) ->
          (forall s t : Complex,
            0 < s.re -> 0 < t.re ->
              chi.LFunction s = 0 -> chi.LFunction t = 0 ->
                s.im = 0 -> t.im = 0 ->
                  1 - s.re <= c / Real.log N ->
                    1 - t.re <= c / Real.log N -> s = t) ->
          forall (exceptional : Option Complex),
            IsExceptionalZeroChoice c chi exceptional ->
              forall T : Real,
                Finset.sum (retainedCriticalZeroBand chi T exceptional 0)
                    (fun p => norm (1 / symmetricCompletedZeroValue p)) <=
                  C * (Real.log N + 2) ^ 2) := by
  choose A hAPos hCard using exists_card_retainedCriticalZeroBand_le
  refine Exists.intro (A / c) (And.intro (div_pos hAPos hc) ?_)
  intro N inst hN chi hchi hPrimitive hRegularGap hRealUnique
    exceptional hChoice T
  apply sum_norm_one_div_retainedCriticalZeroBand_zero_le
    hc hAPos hN hchi hPrimitive hRegularGap hRealUnique hChoice T
  simpa using hCard hN hchi hPrimitive T exceptional 0
end
end BombieriVinogradov.SiegelWalfisz
end
end
section
namespace BombieriVinogradov.ComplexAnalysis
theorem norm_one_div_le_one_div_of_le_abs_im
    {a : Real} (ha : 0 < a) {rho : Complex}
    (hGap : a <= abs rho.im) :
    norm (1 / rho) <= 1 / a := by
  have hNorm : a <= norm rho :=
    hGap.trans (Complex.abs_im_le_norm rho)
  have hReciprocal : 1 / norm rho <= 1 / a :=
    one_div_le_one_div_of_le ha hNorm
  have hNormInverse : norm (1 / rho) = 1 / norm rho := by
    simpa only [one_div] using (norm_inv rho)
  rw [hNormInverse]
  exact hReciprocal
end BombieriVinogradov.ComplexAnalysis
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_one_div_retainedCriticalZeroBand_le_one_div
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T : Real} {exceptional : Option Complex} {k : Nat}
    {p : SymmetricCompletedZeroIndex chi}
    (hk : 1 <= k)
    (hp : (retainedCriticalZeroBand chi T exceptional k :
      Set (SymmetricCompletedZeroIndex chi)) p) :
    norm (1 / symmetricCompletedZeroValue p) <= 1 / (k : Real) := by
  have hkNat : 0 < k := Nat.zero_lt_of_lt hk
  have hkReal : 0 < (k : Real) := (Nat.cast_pos).2 hkNat
  have hBand :
      (k : Real) <= abs (symmetricCompletedZeroValue p).im :=
    ((mem_retainedCriticalZeroBand_iff).mp hp).2.1
  exact
    BombieriVinogradov.ComplexAnalysis.norm_one_div_le_one_div_of_le_abs_im
      hkReal hBand
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Selectable : BombieriVinogradov.SiegelWalfisz.SelectableZeroBound]
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Selectable h2Hadamard
theorem exists_sum_norm_one_div_retainedCriticalZeroBand_le :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall (T : Real) (exceptional : Option Complex) (k : Nat),
              1 <= k ->
                Finset.sum (retainedCriticalZeroBand chi T exceptional k)
                    (fun p => norm (1 / symmetricCompletedZeroValue p)) <=
                  C * (Real.log N + Real.log ((k : Real) + 2)) /
                    (k : Real)) := by
  choose C hCPos hCard using exists_card_retainedCriticalZeroBand_le
  refine Exists.intro C (And.intro hCPos ?_)
  intro N inst hN chi hchi hPrimitive T exceptional k hk
  let band := retainedCriticalZeroBand chi T exceptional k
  have hkNat : 0 < k := Nat.zero_lt_of_lt hk
  have hkReal : 0 < (k : Real) := (Nat.cast_pos).2 hkNat
  have hInvNonneg : 0 <= 1 / (k : Real) :=
    le_of_lt ((one_div_pos).2 hkReal)
  have hSumNsmul := Finset.sum_le_card_nsmul band
    (fun p => norm (1 / symmetricCompletedZeroValue p)) (1 / (k : Real))
    (by
      intro p hp
      have hpBand :
          (retainedCriticalZeroBand chi T exceptional k :
            Set (SymmetricCompletedZeroIndex chi)) p := hp
      exact norm_one_div_retainedCriticalZeroBand_le_one_div hk hpBand)
  have hSum :
      Finset.sum band (fun p => norm (1 / symmetricCompletedZeroValue p)) <=
        (band.card : Real) * (1 / (k : Real)) := by
    simpa only [nsmul_eq_mul] using hSumNsmul
  have hCardBound :
      (band.card : Real) <=
        C * (Real.log N + Real.log ((k : Real) + 2)) := by
    simpa [band] using hCard hN hchi hPrimitive T exceptional k
  calc
    Finset.sum band (fun p => norm (1 / symmetricCompletedZeroValue p)) <=
        (band.card : Real) * (1 / (k : Real)) := hSum
    _ <= (C * (Real.log N + Real.log ((k : Real) + 2))) *
        (1 / (k : Real)) :=
      mul_le_mul_of_nonneg_right hCardBound hInvNonneg
    _ = C * (Real.log N + Real.log ((k : Real) + 2)) /
        (k : Real) := by ring
end
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Selectable : BombieriVinogradov.SiegelWalfisz.SelectableZeroBound]
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Selectable h2Hadamard
theorem exists_sum_norm_one_div_retainedCriticalZeroIndices_le
    {c : Real} (hc : 0 < c) :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
          (forall s : Complex,
            0 < s.re -> chi.LFunction s = 0 ->
              Or (Ne (chi ^ 2) 1) (Ne s.im 0) ->
                c / (Real.log N + Real.log (abs s.im + 2)) <=
                  1 - s.re) ->
          (forall s t : Complex,
            0 < s.re -> 0 < t.re ->
              chi.LFunction s = 0 -> chi.LFunction t = 0 ->
                s.im = 0 -> t.im = 0 ->
                  1 - s.re <= c / Real.log N ->
                    1 - t.re <= c / Real.log N -> s = t) ->
          forall (exceptional : Option Complex),
            IsExceptionalZeroChoice c chi exceptional ->
              forall T : Real, 0 < T ->
                Finset.sum (retainedCriticalZeroIndices chi T exceptional)
                    (fun p => norm (1 / symmetricCompletedZeroValue p)) <=
                  C *
                    (Real.log N +
                      Real.log (((Nat.ceil T : Nat) : Real) + 2)) ^ 2) := by
  choose C0 hC0Pos hLow using
    exists_sum_norm_one_div_retainedCriticalZeroBand_zero_le hc
  choose C1 hC1Pos hPositive using
    exists_sum_norm_one_div_retainedCriticalZeroBand_le
  refine Exists.intro (4 * C0 + C1) (And.intro (by positivity) ?_)
  intro N inst hN chi hchi hPrimitive hRegularGap hRealUnique
    exceptional hChoice T hT
  apply sum_norm_one_div_retainedCriticalZeroIndices_le
    hT exceptional (le_of_lt hC0Pos) (le_of_lt hC1Pos) hN
  exact hLow hN hchi hPrimitive hRegularGap hRealUnique
    exceptional hChoice T
  intro k hk
  exact hPositive hN hchi hPrimitive T exceptional k hk
end
end BombieriVinogradov.SiegelWalfisz
end
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem truncatedCriticalZeroSum_eq_sum_symmetricCompletedZeroValue
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) (T : Real) (exceptional : Option Complex) :
    truncatedCriticalZeroSum chi x T exceptional =
      Finset.sum (retainedCriticalZeroIndices chi T exceptional)
        (fun p =>
          (x : Complex) ^ symmetricCompletedZeroValue p /
            symmetricCompletedZeroValue p) := by
  simpa [symmetricCompletedZeroValue] using
    truncatedCriticalZeroSum_eq_sum_retainedCriticalZeroIndices
      chi x T exceptional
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
namespace BombieriVinogradov.SiegelWalfisz
noncomputable def zeroHeightLogScale (N : Nat) (T : Real) : Real :=
  Real.log N + Real.log (T + 3) + 1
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
section
variable [h2Selectable : BombieriVinogradov.SiegelWalfisz.SelectableZeroBound]
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Selectable h2Hadamard
theorem exists_twoSidedZeroHeightDenominator_le :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall T : Real, 2 <= T ->
              2 *
                  ((((zeroHeightWindow (chi := chi) (T + 1 / 2)).ncard +
                    (zeroHeightWindow (chi := chi) (-(T + 1 / 2))).ncard :
                      Nat) : Real) + 2) <=
                C * zeroHeightLogScale N T) := by
  choose C0 hC0Pos hCount using exists_ncard_zeroHeightWindow_le
  let C : Real := 4 * C0 + 4
  have hCPos : 0 < C := by
    dsimp [C]
    linarith
  refine Exists.intro C (And.intro hCPos ?_)
  intro N inst hN chi hchi hPrimitive T hT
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
  let L : Real := zeroHeightLogScale N T
  have hScaleOne : 1 <= L := by
    dsimp [L, zeroHeightLogScale]
    linarith
  have hCenterArgPos : 0 < abs (T + 1 / 2) + 2 := by
    positivity
  have hCenterArgLe : abs (T + 1 / 2) + 2 <= T + 3 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hCenterLogLe :
      Real.log (abs (T + 1 / 2) + 2) <= Real.log (T + 3) :=
    Real.log_le_log hCenterArgPos hCenterArgLe
  have hBaseLeScale :
      Real.log N + Real.log (abs (T + 1 / 2) + 2) <= L := by
    dsimp [L, zeroHeightLogScale]
    linarith
  have hPosCountRaw :
      ((zeroHeightWindow (chi := chi) (T + 1 / 2)).ncard : Real) <=
        C0 * (Real.log N + Real.log (abs (T + 1 / 2) + 2)) :=
    (hCount hN hchi hPrimitive (T + 1 / 2)).2
  have hPosCountScale :
      ((zeroHeightWindow (chi := chi) (T + 1 / 2)).ncard : Real) <=
        C0 * L :=
    hPosCountRaw.trans
      (mul_le_mul_of_nonneg_left hBaseLeScale hC0Pos.le)
  have hNegCountRaw :
      ((zeroHeightWindow (chi := chi) (-(T + 1 / 2))).ncard : Real) <=
        C0 *
          (Real.log N + Real.log (abs (-(T + 1 / 2)) + 2)) :=
    (hCount hN hchi hPrimitive (-(T + 1 / 2))).2
  have hNegBaseLeScale :
      Real.log N + Real.log (abs (-(T + 1 / 2)) + 2) <= L := by
    simpa only [abs_neg] using hBaseLeScale
  have hNegCountScale :
      ((zeroHeightWindow (chi := chi) (-(T + 1 / 2))).ncard : Real) <=
        C0 * L :=
    hNegCountRaw.trans
      (mul_le_mul_of_nonneg_left hNegBaseLeScale hC0Pos.le)
  have hCombinedCountScale :
      (((zeroHeightWindow (chi := chi) (T + 1 / 2)).ncard +
          (zeroHeightWindow (chi := chi) (-(T + 1 / 2))).ncard : Nat) :
        Real) <= 2 * C0 * L := by
    rw [Nat.cast_add]
    linarith
  dsimp [C]
  nlinarith
end
end BombieriVinogradov.SiegelWalfisz
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
def retainedCriticalZeroCutoffDifference
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (T Tprime : Real) (exceptional : Option Complex) :
    Finset (SymmetricCompletedZeroIndex chi) := by
  classical
  exact (retainedCriticalZeroIndices chi Tprime exceptional).filter fun p =>
    Not ((retainedCriticalZeroIndices chi T exceptional :
      Set (SymmetricCompletedZeroIndex chi)) p)
@[simp]
theorem mem_retainedCriticalZeroCutoffDifference_iff
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T Tprime : Real} {exceptional : Option Complex}
    {p : SymmetricCompletedZeroIndex chi} :
    (retainedCriticalZeroCutoffDifference chi T Tprime exceptional :
        Set (SymmetricCompletedZeroIndex chi)) p <->
      And
        ((retainedCriticalZeroIndices chi Tprime exceptional :
          Set (SymmetricCompletedZeroIndex chi)) p)
        (Not ((retainedCriticalZeroIndices chi T exceptional :
          Set (SymmetricCompletedZeroIndex chi)) p)) := by
  classical
  unfold retainedCriticalZeroCutoffDifference
  have hForward :
      ((retainedCriticalZeroIndices chi Tprime exceptional).filter
          (fun q => Not ((retainedCriticalZeroIndices chi T exceptional :
            Set (SymmetricCompletedZeroIndex chi)) q)) :
        Set (SymmetricCompletedZeroIndex chi)) p ->
        And
          ((retainedCriticalZeroIndices chi Tprime exceptional :
            Set (SymmetricCompletedZeroIndex chi)) p)
          (Not ((retainedCriticalZeroIndices chi T exceptional :
            Set (SymmetricCompletedZeroIndex chi)) p)) :=
    fun hp => Finset.mem_filter.mp hp
  have hBackward :
      And
          ((retainedCriticalZeroIndices chi Tprime exceptional :
            Set (SymmetricCompletedZeroIndex chi)) p)
          (Not ((retainedCriticalZeroIndices chi T exceptional :
            Set (SymmetricCompletedZeroIndex chi)) p)) ->
        ((retainedCriticalZeroIndices chi Tprime exceptional).filter
          (fun q => Not ((retainedCriticalZeroIndices chi T exceptional :
            Set (SymmetricCompletedZeroIndex chi)) q)) :
          Set (SymmetricCompletedZeroIndex chi)) p :=
    fun hp => Finset.mem_filter.mpr hp
  exact Iff.intro hForward hBackward
end BombieriVinogradov.SiegelWalfisz
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem criticalStripZeroTruncation_mono
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T Tprime : Real} (hCutoff : T <= Tprime) :
    criticalStripZeroTruncation chi T <=
      criticalStripZeroTruncation chi Tprime := by
  intro p hp
  rw [mem_criticalStripZeroTruncation_iff] at hp
  rw [mem_criticalStripZeroTruncation_iff]
  exact And.intro hp.1
    (And.intro hp.2.1 (lt_of_lt_of_le hp.2.2 hCutoff))
theorem retainedCriticalZeroIndices_mono
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T Tprime : Real} (hCutoff : T <= Tprime)
    (exceptional : Option Complex) :
    retainedCriticalZeroIndices chi T exceptional <=
      retainedCriticalZeroIndices chi Tprime exceptional := by
  intro p hp
  rw [mem_retainedCriticalZeroIndices_iff] at hp
  rw [mem_retainedCriticalZeroIndices_iff]
  exact And.intro (criticalStripZeroTruncation_mono hCutoff hp.1) hp.2
end BombieriVinogradov.SiegelWalfisz
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
theorem centeredTruncatedCriticalZeroSum_sub_eq_sum_cutoffDifference
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (x : Nat) {T Tprime : Real} (hCutoff : T <= Tprime)
    (exceptional : Option Complex) :
    centeredTruncatedCriticalZeroSum chi x Tprime exceptional -
        centeredTruncatedCriticalZeroSum chi x T exceptional =
      Finset.sum
        (retainedCriticalZeroCutoffDifference chi T Tprime exceptional)
        (fun p =>
          ((x : Complex) ^ symmetricCompletedZeroValue p - 1) /
            symmetricCompletedZeroValue p) := by
  classical
  let small := retainedCriticalZeroIndices chi T exceptional
  let large := retainedCriticalZeroIndices chi Tprime exceptional
  let diff := retainedCriticalZeroCutoffDifference chi T Tprime exceptional
  let rho : SymmetricCompletedZeroIndex chi -> Complex :=
    fun p => symmetricCompletedZeroValue p
  let fx : SymmetricCompletedZeroIndex chi -> Complex :=
    fun p => (x : Complex) ^ rho p / rho p
  let fone : SymmetricCompletedZeroIndex chi -> Complex :=
    fun p => (1 : Complex) ^ rho p / rho p
  let centered : SymmetricCompletedZeroIndex chi -> Complex :=
    fun p => ((x : Complex) ^ rho p - 1) / rho p
  have hSubset : small <= large := by
    simpa [small, large] using
      retainedCriticalZeroIndices_mono hCutoff exceptional
  have hDiff : large \ small = diff := by
    apply Finset.ext
    intro p
    rw [Finset.mem_sdiff]
    change
      And
          ((retainedCriticalZeroIndices chi Tprime exceptional :
            Set (SymmetricCompletedZeroIndex chi)) p)
          (Not ((retainedCriticalZeroIndices chi T exceptional :
            Set (SymmetricCompletedZeroIndex chi)) p)) <->
        (retainedCriticalZeroCutoffDifference chi T Tprime exceptional :
          Set (SymmetricCompletedZeroIndex chi)) p
    exact mem_retainedCriticalZeroCutoffDifference_iff.symm
  have hDifferenceSum
      (f : SymmetricCompletedZeroIndex chi -> Complex) :
      Finset.sum large f - Finset.sum small f =
        Finset.sum diff f := by
    have hSum :
        Finset.sum (large \ small) f + Finset.sum small f =
          Finset.sum large f :=
      Finset.sum_sdiff hSubset
    calc
      Finset.sum large f - Finset.sum small f =
          (Finset.sum (large \ small) f + Finset.sum small f) -
            Finset.sum small f := by rw [hSum]
      _ = Finset.sum (large \ small) f := by ring
      _ = Finset.sum diff f := by rw [hDiff]
  have hLargeX :
      truncatedCriticalZeroSum chi x Tprime exceptional =
        Finset.sum large fx := by
    simpa [large, fx, rho] using
      truncatedCriticalZeroSum_eq_sum_symmetricCompletedZeroValue
        chi x Tprime exceptional
  have hSmallX :
      truncatedCriticalZeroSum chi x T exceptional =
        Finset.sum small fx := by
    simpa [small, fx, rho] using
      truncatedCriticalZeroSum_eq_sum_symmetricCompletedZeroValue
        chi x T exceptional
  have hLargeOne :
      truncatedCriticalZeroSum chi 1 Tprime exceptional =
        Finset.sum large fone := by
    simpa [large, fone, rho] using
      truncatedCriticalZeroSum_eq_sum_symmetricCompletedZeroValue
        chi 1 Tprime exceptional
  have hSmallOne :
      truncatedCriticalZeroSum chi 1 T exceptional =
        Finset.sum small fone := by
    simpa [small, fone, rho] using
      truncatedCriticalZeroSum_eq_sum_symmetricCompletedZeroValue
        chi 1 T exceptional
  have hCenteredTerm (p : SymmetricCompletedZeroIndex chi) :
      centered p = fx p - fone p := by
    simp [centered, fx, fone, rho]
    ring
  have hCenteredSum :
      Finset.sum diff centered =
        Finset.sum diff fx - Finset.sum diff fone := by
    calc
      Finset.sum diff centered =
          Finset.sum diff (fun p => fx p - fone p) :=
        Finset.sum_congr rfl fun p hp => hCenteredTerm p
      _ = Finset.sum diff fx - Finset.sum diff fone := by
        simpa only using (Finset.sum_sub_distrib (s := diff) fx fone)
  unfold centeredTruncatedCriticalZeroSum
  rw [hLargeX, hSmallX, hLargeOne, hSmallOne]
  change
    (Finset.sum large fx - Finset.sum large fone) -
        (Finset.sum small fx - Finset.sum small fone) =
      Finset.sum diff centered
  rw [hCenteredSum, (hDifferenceSum fx).symm, (hDifferenceSum fone).symm]
  ring
end BombieriVinogradov.SiegelWalfisz
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem abs_im_bounds_of_mem_retainedCriticalZeroCutoffDifference
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T Tprime : Real} {exceptional : Option Complex}
    {p : SymmetricCompletedZeroIndex chi}
    (hp :
      (retainedCriticalZeroCutoffDifference chi T Tprime exceptional :
        Set (SymmetricCompletedZeroIndex chi)) p) :
    And
      (T <= abs (symmetricCompletedZeroValue p).im)
      (abs (symmetricCompletedZeroValue p).im < Tprime) := by
  have hpDifference :=
    mem_retainedCriticalZeroCutoffDifference_iff.mp hp
  have hpLarge := mem_retainedCriticalZeroIndices_iff.mp hpDifference.1
  have hpStrip := mem_criticalStripZeroTruncation_iff.mp hpLarge.1
  have hpStripASCII :
      And
        (0 < (symmetricCompletedZeroValue p).re)
        (And
          ((symmetricCompletedZeroValue p).re < 1)
          (abs (symmetricCompletedZeroValue p).im < Tprime)) := by
    simpa [symmetricCompletedZeroValue] using hpStrip
  have hLower : T <= abs (symmetricCompletedZeroValue p).im := by
    apply le_of_not_gt
    intro hBelow
    apply hpDifference.2
    have hCriticalSmall :=
      (mem_criticalStripZeroTruncation_iff
        (chi := chi) (T := T) (p := p)).mpr (by
          simpa [symmetricCompletedZeroValue] using
            And.intro hpStripASCII.1
              (And.intro hpStripASCII.2.1 hBelow))
    have hRetainedSmall :=
      (mem_retainedCriticalZeroIndices_iff
        (chi := chi) (T := T) (exceptional := exceptional) (p := p)).mpr
          (And.intro hCriticalSmall hpLarge.2)
    exact hRetainedSmall
  exact And.intro hLower hpStripASCII.2.2
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_centeredZeroTerm_of_mem_cutoffDifference_le
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {x : Nat} (hx : 2 < x) {T Tprime : Real} (hT : 2 <= T)
    {exceptional : Option Complex}
    {p : SymmetricCompletedZeroIndex chi}
    (hp :
      (retainedCriticalZeroCutoffDifference chi T Tprime exceptional :
        Set (SymmetricCompletedZeroIndex chi)) p) :
    norm
        (((x : Complex) ^ symmetricCompletedZeroValue p - 1) /
          symmetricCompletedZeroValue p) <=
      4 * (x : Real) / T := by
  have hpDifference :=
    mem_retainedCriticalZeroCutoffDifference_iff.mp hp
  have hpRetained :=
    mem_retainedCriticalZeroIndices_iff.mp hpDifference.1
  have hpStrip :=
    mem_criticalStripZeroTruncation_iff.mp hpRetained.1
  have hpReLt :
      (symmetricCompletedZeroValue p).re < 1 := by
    simpa [symmetricCompletedZeroValue] using hpStrip.2.1
  have hpReLine :
      (symmetricCompletedZeroValue p).re <=
        optimizedPerronLine x :=
    (hpReLt.trans (optimizedPerronLine_gt_one hx)).le
  have hBounds :=
    abs_im_bounds_of_mem_retainedCriticalZeroCutoffDifference hp
  have hTPos : 0 < T := by linarith
  have hImPos :
      0 < abs (symmetricCompletedZeroValue p).im :=
    hTPos.trans_le hBounds.1
  have hKernel :=
    norm_centered_cpow_kernel_horizontal_le
      x hx hpReLine hImPos
  have hNumerator : 0 <= 4 * (x : Real) := by positivity
  have hDenominator :
      4 * (x : Real) / abs (symmetricCompletedZeroValue p).im <=
        4 * (x : Real) / T :=
    div_le_div_of_nonneg_left hNumerator hTPos hBounds.1
  exact hKernel.trans hDenominator
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem norm_centeredTruncatedCriticalZeroSum_sub_le_card_mul
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {x : Nat} (hx : 2 < x) {T Tprime : Real}
    (hT : 2 <= T) (hCutoff : T <= Tprime)
    (exceptional : Option Complex) :
    norm
        (centeredTruncatedCriticalZeroSum chi x Tprime exceptional -
          centeredTruncatedCriticalZeroSum chi x T exceptional) <=
      ((retainedCriticalZeroCutoffDifference
          chi T Tprime exceptional).card : Real) *
        (4 * (x : Real) / T) := by
  let diff :=
    retainedCriticalZeroCutoffDifference chi T Tprime exceptional
  let term : SymmetricCompletedZeroIndex chi -> Complex :=
    fun p =>
      ((x : Complex) ^ symmetricCompletedZeroValue p - 1) /
        symmetricCompletedZeroValue p
  rw [
    centeredTruncatedCriticalZeroSum_sub_eq_sum_cutoffDifference
      chi x hCutoff exceptional
  ]
  change
    norm (Finset.sum diff term) <=
      (diff.card : Real) * (4 * (x : Real) / T)
  calc
    norm (Finset.sum diff term) <=
        Finset.sum diff (fun p => norm (term p)) :=
      norm_sum_le diff term
    _ <= Finset.sum diff (fun _ => 4 * (x : Real) / T) :=
      Finset.sum_le_sum (fun p hp => by
        have hpSet :
            (diff : Set (SymmetricCompletedZeroIndex chi)) p := hp
        simpa [diff, term] using
          norm_centeredZeroTerm_of_mem_cutoffDifference_le
            (x := x) hx (T := T) (Tprime := Tprime) hT
            (exceptional := exceptional) hpSet)
    _ = (diff.card : Real) * (4 * (x : Real) / T) := by
      simp
end BombieriVinogradov.SiegelWalfisz
end
section
namespace BombieriVinogradov.SiegelWalfisz
theorem mem_zeroHeightWindow_or_neg_of_mem_cutoffDifference
    {N : Nat} [NeZero N] {chi : DirichletCharacter Complex N}
    {T Tprime : Real} {exceptional : Option Complex}
    (hTop : Tprime <= T + 1)
    {p : SymmetricCompletedZeroIndex chi}
    (hp :
      (retainedCriticalZeroCutoffDifference chi T Tprime exceptional :
        Set (SymmetricCompletedZeroIndex chi)) p) :
    Or
      (zeroHeightWindow (chi := chi) (T + 1 / 2) p)
      (zeroHeightWindow (chi := chi) (-(T + 1 / 2)) p) := by
  let y := (symmetricCompletedZeroValue p).im
  have hBoundsY :
      And (T <= abs y) (abs y < Tprime) := by
    simpa [y] using
      abs_im_bounds_of_mem_retainedCriticalZeroCutoffDifference hp
  have hUpperAbs : abs y < T + 1 :=
    lt_of_lt_of_le hBoundsY.2 hTop
  exact Or.elim (le_total 0 y)
    (fun hy => by
      have hLower : T <= y := by
        simpa [abs_of_nonneg hy] using hBoundsY.1
      have hUpper : y < T + 1 := by
        simpa [abs_of_nonneg hy] using hUpperAbs
      apply Or.inl
      change abs ((T + 1 / 2) - y) < 1
      exact (abs_lt).2
        (And.intro (by linarith) (by linarith)))
    (fun hy => by
      have hLower : T <= -y := by
        simpa [abs_of_nonpos hy] using hBoundsY.1
      have hUpper : -y < T + 1 := by
        simpa [abs_of_nonpos hy] using hUpperAbs
      apply Or.inr
      change abs (-(T + 1 / 2) - y) < 1
      exact (abs_lt).2
        (And.intro (by linarith) (by linarith)))
end BombieriVinogradov.SiegelWalfisz
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Selectable : BombieriVinogradov.SiegelWalfisz.SelectableZeroBound]
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Selectable h2Hadamard
theorem exists_card_retainedCriticalZeroCutoffDifference_le :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall {T Tprime : Real}, 2 <= T -> Tprime <= T + 1 ->
              forall exceptional : Option Complex,
                ((retainedCriticalZeroCutoffDifference
                    chi T Tprime exceptional).card : Real) <=
                  C * zeroHeightLogScale N T) := by
  choose C hCPos hTwoSided using
    exists_twoSidedZeroHeightDenominator_le
  refine Exists.intro C (And.intro hCPos ?_)
  intro N inst hN chi hchi hPrimitive T Tprime hT hTop exceptional
  let diff :=
    retainedCriticalZeroCutoffDifference chi T Tprime exceptional
  let pos : Set (SymmetricCompletedZeroIndex chi) :=
    zeroHeightWindow (chi := chi) (T + 1 / 2)
  let neg : Set (SymmetricCompletedZeroIndex chi) :=
    zeroHeightWindow (chi := chi) (-(T + 1 / 2))
  let combined : Set (SymmetricCompletedZeroIndex chi) :=
    Set.union pos neg
  have hPosFinite : Set.Finite pos := by
    simpa [pos] using
      finite_zeroHeightWindow hchi hPrimitive (T + 1 / 2)
  have hNegFinite : Set.Finite neg := by
    simpa [neg] using
      finite_zeroHeightWindow hchi hPrimitive (-(T + 1 / 2))
  have hCombinedFinite : Set.Finite combined := by
    dsimp [combined]
    exact hPosFinite.union hNegFinite
  have hDifferenceSubset :
      forall p, (diff : Set (SymmetricCompletedZeroIndex chi)) p ->
        combined p := by
    intro p hp
    change Or (pos p) (neg p)
    simpa [diff, pos, neg] using
      mem_zeroHeightWindow_or_neg_of_mem_cutoffDifference hTop hp
  have hDifferenceNcard :
      (diff : Set (SymmetricCompletedZeroIndex chi)).ncard <=
        combined.ncard :=
    Set.ncard_le_ncard hDifferenceSubset hCombinedFinite
  have hCardNat : diff.card <= combined.ncard := by
    simpa only [Set.ncard_coe_finset] using hDifferenceNcard
  have hUnionNcard :
      combined.ncard <= pos.ncard + neg.ncard := by
    dsimp [combined]
    exact Set.ncard_union_le pos neg
  have hCast :
      (diff.card : Real) <= ((pos.ncard + neg.ncard : Nat) : Real) :=
    (Nat.cast_le).2 (hCardNat.trans hUnionNcard)
  have hTwoSidedBound :
      2 * (((pos.ncard + neg.ncard : Nat) : Real) + 2) <=
        C * zeroHeightLogScale N T := by
    simpa [pos, neg] using hTwoSided hN hchi hPrimitive T hT
  have hCombinedNonneg :
      0 <= ((pos.ncard + neg.ncard : Nat) : Real) :=
    Nat.cast_nonneg _
  have hCombinedBound :
      ((pos.ncard + neg.ncard : Nat) : Real) <=
        C * zeroHeightLogScale N T := by
    linarith
  exact hCast.trans hCombinedBound
end
end BombieriVinogradov.SiegelWalfisz
end
end
section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Selectable : BombieriVinogradov.SiegelWalfisz.SelectableZeroBound]
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Selectable h2Hadamard
theorem exists_norm_centeredTruncatedCriticalZeroSum_cutoffTransfer_le :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall {x : Nat}, 2 < x ->
              forall {T Tprime : Real}, 2 <= T -> T <= Tprime ->
                Tprime <= T + 1 ->
                  forall exceptional : Option Complex,
                    norm
                        (centeredTruncatedCriticalZeroSum
                            chi x Tprime exceptional -
                          centeredTruncatedCriticalZeroSum
                            chi x T exceptional) <=
                      C * ((x : Real) / T * zeroHeightLogScale N T)) := by
  choose C0 hC0Pos hCard using
    exists_card_retainedCriticalZeroCutoffDifference_le
  refine Exists.intro (4 * C0) (And.intro (by positivity) ?_)
  intro N inst hN chi hchi hPrimitive x hx
    T Tprime hT hCutoff hTop exceptional
  have hCount :=
    hCard hN hchi hPrimitive (T := T) (Tprime := Tprime)
      hT hTop exceptional
  have hSum :=
    norm_centeredTruncatedCriticalZeroSum_sub_le_card_mul
      chi hx hT hCutoff exceptional
  have hTPos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hMajorantNonneg : 0 <= 4 * (x : Real) / T := by positivity
  have hProduct :=
    mul_le_mul_of_nonneg_right hCount hMajorantNonneg
  calc
    norm
          (centeredTruncatedCriticalZeroSum chi x Tprime exceptional -
            centeredTruncatedCriticalZeroSum chi x T exceptional) <=
        ((retainedCriticalZeroCutoffDifference
            chi T Tprime exceptional).card : Real) *
          (4 * (x : Real) / T) :=
      hSum
    _ <= (C0 * zeroHeightLogScale N T) *
          (4 * (x : Real) / T) :=
      hProduct
    _ = (4 * C0) * ((x : Real) / T * zeroHeightLogScale N T) := by
      ring
end
end BombieriVinogradov.SiegelWalfisz
end
section
noncomputable section
namespace BombieriVinogradov.SiegelWalfisz
section
variable [h2Selectable : BombieriVinogradov.SiegelWalfisz.SelectableZeroBound]
variable [h2Hadamard : Complex.Hadamard.HadamardBound]
include h2Selectable h2Hadamard
theorem exists_norm_centeredTruncatedCriticalZeroSum_cutoffTransfer_le_sourceScale :
    exists C : Real, And (0 < C)
      (forall {N : Nat} [NeZero N], 3 <= N ->
        forall {chi : DirichletCharacter Complex N},
          Ne chi 1 -> DirichletCharacter.IsPrimitive chi ->
            forall {x : Nat}, 2 < x ->
              forall {T Tprime : Real}, 2 <= T -> T <= x ->
                T <= Tprime -> Tprime <= T + 1 ->
                  forall exceptional : Option Complex,
                    norm
                        (centeredTruncatedCriticalZeroSum
                            chi x Tprime exceptional -
                          centeredTruncatedCriticalZeroSum
                            chi x T exceptional) <=
                      C * ((x : Real) / T *
                        (Real.log ((N * x : Nat) : Real)) ^ 2)) := by
  choose C0 hC0Pos hTransfer using
    exists_norm_centeredTruncatedCriticalZeroSum_cutoffTransfer_le
  refine Exists.intro (3 * C0) (And.intro (by positivity) ?_)
  intro N inst hN chi hchi hPrimitive x hx
    T Tprime hT hTx hLower hUpper exceptional
  let L := Real.log ((N * x : Nat) : Real)
  have hLOne : 1 <= L := by
    simpa [L] using one_le_log_level_mul_argument hN hx
  have hLNonneg : 0 <= L := zero_le_one.trans hLOne
  have hLSqProduct : 0 <= (L - 1) * L :=
    mul_nonneg (sub_nonneg.mpr hLOne) hLNonneg
  have hLSq : L <= L ^ 2 := by
    nlinarith
  have hZeroHeight :=
    zeroHeightLogScale_le_three_mul_sourceLog hN hx hT hTx
  have hZeroHeightSq :
      zeroHeightLogScale N T <= 3 * L ^ 2 := by
    exact hZeroHeight.trans
      (mul_le_mul_of_nonneg_left hLSq (by positivity))
  have hTNonneg : 0 <= T :=
    le_trans (by positivity) hT
  have hRatioNonneg : 0 <= (x : Real) / T :=
    div_nonneg (Nat.cast_nonneg x) hTNonneg
  have hScaled :
      (x : Real) / T * zeroHeightLogScale N T <=
        (x : Real) / T * (3 * L ^ 2) :=
    mul_le_mul_of_nonneg_left hZeroHeightSq hRatioNonneg
  have hRaw :=
    hTransfer hN hchi hPrimitive hx hT hLower hUpper exceptional
  calc
    norm
        (centeredTruncatedCriticalZeroSum chi x Tprime exceptional -
          centeredTruncatedCriticalZeroSum chi x T exceptional) <=
      C0 * ((x : Real) / T * zeroHeightLogScale N T) :=
      hRaw
    _ <= C0 * ((x : Real) / T * (3 * L ^ 2)) :=
      mul_le_mul_of_nonneg_left hScaled hC0Pos.le
    _ = (3 * C0) * ((x : Real) / T *
        (Real.log ((N * x : Nat) : Real)) ^ 2) := by
      dsimp [L]
      ring
end
end BombieriVinogradov.SiegelWalfisz
end
end

open Finset Real
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

private theorem exactRetained {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (t : ℝ) (e : Option ℂ) (p : SymmetricCompletedZeroIndex χ) :
    p ∈ retainedCriticalZeroIndices χ t e ↔
      let z := p.1.1; (0<z.re ∧ z.re<1 ∧ abs z.im<t) ∧
        match e with | none => True | some b => z≠b ∧ z≠1-b := by
  simp only [mem_retainedCriticalZeroIndices_iff, mem_criticalStripZeroTruncation_iff,
    Complex.Hadamard.divisorZeroIndex₀_val, IsRetainedZero]

private theorem identifyRetained {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (t : ℝ) (e : Option ℂ) (S : Finset (SymmetricCompletedZeroIndex χ))
    (h : ∀ p, p∈S ↔ let z := p.1.1; (0<z.re ∧ z.re<1 ∧ abs z.im<t) ∧
       match e with | none => True | some b => z≠b ∧ z≠1-b) :
    S = retainedCriticalZeroIndices χ t e := by
  exact Finset.ext fun p => (h p).trans (exactRetained t e p).symm

private theorem sumCentered {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x : ℕ) (t : ℝ) (e : Option ℂ) : centeredTruncatedCriticalZeroSum χ x t e =
      ∑ p ∈ retainedCriticalZeroIndices χ t e, ((x:ℂ)^p.1.1-1)/p.1.1 := by
  unfold centeredTruncatedCriticalZeroSum
  simp only [truncatedCriticalZeroSum_eq_sum_retainedCriticalZeroIndices,
    ← sum_sub_distrib, Complex.Hadamard.divisorZeroIndex₀_val, Nat.cast_one,
    Complex.one_cpow, sub_div]

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H3_R1.H2 := by
  try dsimp only
  intro hHad hSelect
  letI : Complex.Hadamard.HadamardBound := ⟨by
    intro f r hr hn horder
    exact hHad f r hr hn horder.1 horder.2⟩
  letI : SelectableZeroBound := ⟨by
    obtain ⟨A,hA,h⟩ := hSelect
    refine ⟨A,hA,?_⟩
    intro q inst hq χ hχ hP s hs h2 S
    exact h (q := q) (χ := χ) ⟨hq,hχ,hP⟩ hs h2 S⟩
  obtain ⟨A,hA,hCut⟩ := BombieriVinogradov.SiegelWalfisz.exists_norm_centeredTruncatedCriticalZeroSum_cutoffTransfer_le_sourceScale
  refine ⟨A,hA,?_⟩
  intro c hc
  obtain ⟨B,hB,hBand⟩ := BombieriVinogradov.SiegelWalfisz.exists_sum_norm_one_div_retainedCriticalZeroIndices_le hc
  refine ⟨B,hB,?_⟩
  intro q inst χ hχ e t
  refine ⟨retainedCriticalZeroIndices χ t e,?_,?_,?_⟩
  · exact exactRetained t e
  · intro x u U hx ht htx htu hu hU
    rw [identifyRetained u e U hU]
    have h := hCut hχ.1 hχ.2.1 hχ.2.2 hx ht htx htu hu e
    rw [sumCentered χ x u e, sumCentered χ x t e] at h
    exact h
  · try dsimp only
    intro hGap hUnique hE ht
    have hChoice : IsExceptionalZeroChoice c χ e := by
      cases e with
      | none =>
        refine fun ⟨z,hz,hreal,hpos,hlt,hw⟩ => hE ⟨z,⟨⟨hpos,hz⟩,hreal⟩,hlt,hw⟩
      | some z => exact ⟨hE.1.1.2,hE.1.2,hE.1.1.1,hE.2.1,hE.2.2⟩
    have hUni : ∀ z w : ℂ, 0<z.re → 0<w.re → χ.LFunction z=0 → χ.LFunction w=0 →
        z.im=0 → w.im=0 → 1-z.re≤c/log q → 1-w.re≤c/log q → z=w := by
      intro z w hz hw hzeroZ hzeroW hzI hwI hzNear hwNear
      exact hUnique z w ⟨⟨⟨hz,hzeroZ⟩,hzI⟩,hzNear⟩ ⟨⟨⟨hw,hzeroW⟩,hwI⟩,hwNear⟩
    exact hBand hχ.1 hχ.2.1 hχ.2.2 (fun z hPos hZero => hGap z ⟨hPos,hZero⟩) hUni e hChoice t ht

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
