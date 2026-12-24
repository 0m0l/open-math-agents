import OMAReductions.R_Hilbert5_hilbert_fifth_problem_R2
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Proof of `Hilbert5.hilbert_fifth_problem.R2.H3` (Cartan Automatic Analyticity)

We prove that every continuous group endomorphism `α : L →* L` of a finite-dimensional
real-analytic Lie group `L` modeled on `EuclideanSpace ℝ (Fin n)` is real-analytic
(`ContMDiff (𝓡 n) (𝓡 n) ω α`), completely from scratch without Lie algebras or
Campbell-Baker-Hausdorff:

1. Construct the local exponential map directly as a `FormalMultilinearSeries`
   `expSeries q` via `FormalMultilinearSeries.comp` and `continuousMultilinearCurryRightEquiv'`,
   prove positive convergence radius via Poeschel finite-sum induction, and verify the
   flow ODE using `FormalMultilinearSeries.derivSeries_apply_diag` and `HasFPowerSeriesAt.comp`.
2. Express local group multiplication `m` and its right infinitesimal generator `L_op`
   in chart coordinates around `1 : L`, proving analyticity and the associativity
   differential identity `D₂ m(x, y) ∘ L_op(y) = L_op(m(x, y))`.
3. Use Gronwall uniqueness (`dist_le_of_trajectories_ODE_of_mem`) to prove local
   additivity of `exp_loc`, extend globally to `expFull : E → L` via `(expG (v / N)) ^ N`,
   and obtain analytic 1-parameter subgroups `t ↦ expFull (t • v)` plus an injective ball.
4. Prove uniqueness of continuous 1-parameter subgroups (`η t = expFull (t • w)`)
   by dyadic halving inside the injective ball.
5. Use coordinates of the second kind `Ψ x = ∏_i expFull (x i • e_i)`: `Ψ` is real-analytic
   with `fderiv (e ∘ Ψ) 0 = id` and therefore has a real-analytic local inverse via
   `OpenPartialHomeomorph.analyticAt_symm'`, while `α (Ψ x) = ∏_i expFull (x i • w_i)` is
   manifestly real-analytic; hence `α` is real-analytic at `1` and by left translation everywhere.
-/

-- Credit: @walterreade

open Set Topology Filter TopologicalSpace Finset
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace OMA.P_Hilbert5_R2_H3

-- ============================================================================
-- Section 1: Real-Analytic Exponential Power Series for Autonomous Linear-in-v ODE
-- ============================================================================

section ExpSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Recursive formal multilinear series solving `d/dt exp(t • v) = L(exp(t • v)) v`,
where `q` is the formal power series of `L : E → (E →L[ℝ] E)` at `0`. -/
def expSeries (q : FormalMultilinearSeries ℝ E (E →L[ℝ] E)) :
    FormalMultilinearSeries ℝ E E
  | 0 => 0
  | m + 1 =>
    ((m + 1 : ℝ)⁻¹) •
      (continuousMultilinearCurryRightEquiv' ℝ m E E).symm
        (∑ c : Composition m,
          (q c.length).compAlongComposition
            (fun k => if _ : k ≤ m then expSeries q k else 0) c)

lemma expSeries_zero (q : FormalMultilinearSeries ℝ E (E →L[ℝ] E)) :
    expSeries q 0 = 0 := by
  rw [expSeries]

lemma expSeries_succ (q : FormalMultilinearSeries ℝ E (E →L[ℝ] E)) (m : ℕ) :
    expSeries q (m + 1) =
      ((m + 1 : ℝ)⁻¹) •
        (continuousMultilinearCurryRightEquiv' ℝ m E E).symm ((q.comp (expSeries q)) m) := by
  rw [expSeries]
  congr 2
  dsimp only [FormalMultilinearSeries.comp, FormalMultilinearSeries.compAlongComposition]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine ContinuousMultilinearMap.ext fun v => ?_
  simp only [ContinuousMultilinearMap.compAlongComposition_apply]
  exact congr_arg (q c.length) (funext fun i => by
    show (if _ : c.blocksFun i ≤ m then expSeries q (c.blocksFun i) else 0) (v ∘ c.embedding i) =
      expSeries q (c.blocksFun i) (v ∘ c.embedding i)
    simp [c.blocksFun_le i])

lemma expSeries_succ_apply_const (q : FormalMultilinearSeries ℝ E (E →L[ℝ] E)) (m : ℕ) (v : E) :
    expSeries q (m + 1) (fun _ => v) =
      ((m + 1 : ℝ)⁻¹) • (((q.comp (expSeries q)) m (fun _ => v)) v) := by
  rw [expSeries_succ]
  simp only [smul_apply, continuousMultilinearCurryRightEquiv_symm_apply']
  rfl

lemma expSeries_one_apply (q : FormalMultilinearSeries ℝ E (E →L[ℝ] E)) (v : Fin 1 → E) :
    expSeries q 1 v = (q 0 (fun _ => 0)) (v 0) := by
  rw [expSeries_succ q 0]
  simp only [Nat.cast_zero, zero_add, inv_one, one_smul,
    continuousMultilinearCurryRightEquiv_symm_apply', FormalMultilinearSeries.comp_coeff_zero']
  rfl

lemma expSeries_one_eq_id (q : FormalMultilinearSeries ℝ E (E →L[ℝ] E))
    (hq0 : q 0 (fun _ => 0) = ContinuousLinearMap.id ℝ E) :
    expSeries q 1 = (continuousMultilinearCurryFin1 ℝ E E).symm (ContinuousLinearMap.id ℝ E) := by
  ext v
  rw [expSeries_one_apply, hq0]
  simp

/-- Combinatorial Poeschel sum bound relating compositions of sizes `1..n` to powers of a finite sum. -/
lemma comp_sum_bound (n : ℕ) (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) {r a : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) :
    ∑ m ∈ Finset.Ico 1 (n + 1),
        a ^ m * ∑ c : Composition m, r ^ c.length * ∏ j, p (c.blocksFun j) ≤
      ∑ j ∈ Finset.Ico 1 (n + 1), r ^ j * (∑ k ∈ Finset.Ico 1 (n + 1), a ^ k * p k) ^ j := by
  calc
    ∑ m ∈ Finset.Ico 1 (n + 1),
        a ^ m * ∑ c : Composition m, r ^ c.length * ∏ j, p (c.blocksFun j)
      = ∑ m ∈ Finset.Ico 1 (n + 1),
          ∑ c : Composition m, ∏ j, r * (a ^ c.blocksFun j * p (c.blocksFun j)) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
          Composition.sum_blocksFun, Finset.prod_const, Finset.card_fin]
        ring
    _ ≤ ∑ d ∈ FormalMultilinearSeries.compPartialSumTarget 1 (n + 1) (n + 1),
          ∏ j : Fin d.2.length, r * (a ^ d.2.blocksFun j * p (d.2.blocksFun j)) := by
        rw [Finset.sum_sigma']
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · rintro ⟨m, c⟩ hmc
          simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_univ, and_true] at hmc
          rw [FormalMultilinearSeries.mem_compPartialSumTarget_iff]
          exact ⟨c.length_pos_of_pos (by omega), c.length_le.trans_lt hmc.2,
            fun j => (c.blocksFun_le j).trans_lt hmc.2⟩
        · intro x _ _
          exact Finset.prod_nonneg fun j _ => by positivity [hp (x.2.blocksFun j)]
    _ = ∑ e ∈ FormalMultilinearSeries.compPartialSumSource 1 (n + 1) (n + 1),
          ∏ j : Fin e.1, r * (a ^ e.2 j * p (e.2 j)) := by
        symm
        apply FormalMultilinearSeries.compChangeOfVariables_sum
        rintro ⟨k, blocksFun⟩ H
        have K : (FormalMultilinearSeries.compChangeOfVariables 1 (n + 1) (n + 1) ⟨k, blocksFun⟩ H).2.length = k := by
          simp
        congr 2 <;> try rw [K]
        rw [Fin.heq_fun_iff K.symm]
        intro j
        rw [FormalMultilinearSeries.compChangeOfVariables_blocksFun]
    _ = ∑ j ∈ Finset.Ico 1 (n + 1), r ^ j * (∑ k ∈ Finset.Ico 1 (n + 1), a ^ k * p k) ^ j := by
        rw [FormalMultilinearSeries.compPartialSumSource,
          ← Finset.sum_sigma' (Finset.Ico 1 (n + 1))
            (fun k : ℕ => (Fintype.piFinset fun _ : Fin k => Finset.Ico 1 (n + 1) : Finset (Fin k → ℕ)))
            (fun _ e => ∏ j, r * (a ^ e j * p (e j)))]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [← @MultilinearMap.mkPiAlgebra_apply ℝ (Fin j) _ ℝ]
        simp only [← MultilinearMap.map_sum_finset (MultilinearMap.mkPiAlgebra ℝ (Fin j) ℝ)
          fun _ (m : ℕ) => r * (a ^ m * p m)]
        simp [← Finset.mul_sum, mul_pow]

/-- If `q` has positive radius of convergence, then `expSeries q` has positive radius of convergence. -/
lemma expSeries_radius_pos (q : FormalMultilinearSeries ℝ E (E →L[ℝ] E))
    (hq : 0 < q.radius) :
    0 < (expSeries q).radius := by
  obtain ⟨ρ, hρ_pos, hρ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hq
  have hρ_pos' : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ_pos
  have hsum := q.summable_norm_mul_pow hρ_lt
  -- Obtain a uniform upper bound D > 0 on ‖q k‖ * ρ^k
  have hbdd : ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, ‖q k‖ * (ρ : ℝ) ^ k ≤ D := by
    refine ⟨(∑' k, ‖q k‖ * (ρ : ℝ) ^ k) + 1, ?_, fun k => ?_⟩
    · have h0 : 0 ≤ ∑' k, ‖q k‖ * (ρ : ℝ) ^ k := tsum_nonneg fun k => by positivity
      linarith
    · have hle := hsum.le_tsum k (fun j _ => by positivity)
      linarith
  obtain ⟨D, hD_pos, hD⟩ := hbdd
  let r : ℝ := (ρ : ℝ)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hρ_pos'
  have hq_bound : ∀ k : ℕ, ‖q k‖ ≤ D * r ^ k := by
    intro k
    have h1 := hD k
    have hpow : (0 : ℝ) < (ρ : ℝ) ^ k := pow_pos hρ_pos' k
    calc ‖q k‖ = (‖q k‖ * (ρ : ℝ) ^ k) * ((ρ : ℝ) ^ k)⁻¹ := by
          rw [mul_inv_cancel_right₀ hpow.ne']
      _ ≤ D * ((ρ : ℝ) ^ k)⁻¹ := by gcongr
      _ = D * r ^ k := by rw [inv_pow]
  let a : ℝ := (4 * D * r)⁻¹
  have ha_pos : 0 < a := by positivity
  let Q : ℕ → ℝ := fun k => ‖expSeries q k‖
  have hQ_nonneg : ∀ k, 0 ≤ Q k := fun k => norm_nonneg _
  have hQ1 : Q 1 ≤ D := by
    have h1 : expSeries q 1 =
        (continuousMultilinearCurryRightEquiv' ℝ 0 E E).symm ((q.comp (expSeries q)) 0) := by
      rw [expSeries_succ q 0]; simp
    have hnorm : Q 1 = ‖(q.comp (expSeries q)) 0‖ := by
      dsimp only [Q]; rw [h1, LinearIsometryEquiv.norm_map]
    rw [hnorm]
    have hcomp0 : (q.comp (expSeries q)) 0 = q 0 :=
      FormalMultilinearSeries.comp_coeff_zero'' q (expSeries q)
    rw [hcomp0]
    simpa using hq_bound 0
  have hQ_step : ∀ m : ℕ, 1 ≤ m →
      Q (m + 1) ≤ D * ∑ c : Composition m, r ^ c.length * ∏ j, Q (c.blocksFun j) := by
    intro m hm
    have h1 : Q (m + 1) = (m + 1 : ℝ)⁻¹ * ‖(q.comp (expSeries q)) m‖ := by
      dsimp only [Q]
      rw [expSeries_succ q m, norm_smul, Real.norm_of_nonneg (by positivity),
        LinearIsometryEquiv.norm_map]
    rw [h1]
    have hinv_le : (m + 1 : ℝ)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]; linarith
    have hcomp_def : (q.comp (expSeries q)) m = ∑ c : Composition m, q.compAlongComposition (expSeries q) c := rfl
    let term : Composition m → (E [×m]→L[ℝ] (E →L[ℝ] E)) := fun c => q.compAlongComposition (expSeries q) c
    calc (m + 1 : ℝ)⁻¹ * ‖(q.comp (expSeries q)) m‖
        ≤ 1 * ‖(q.comp (expSeries q)) m‖ := by gcongr
      _ = ‖∑ c : Composition m, term c‖ := by
          rw [one_mul, hcomp_def]
      _ ≤ ∑ c : Composition m, ‖term c‖ := norm_sum_le Finset.univ term
      _ ≤ ∑ c : Composition m, ‖q c.length‖ * ∏ j, Q (c.blocksFun j) := by
          refine Finset.sum_le_sum fun c _ => q.compAlongComposition_norm (expSeries q) c
      _ ≤ ∑ c : Composition m, (D * r ^ c.length) * ∏ j, Q (c.blocksFun j) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have hprod : 0 ≤ ∏ j, Q (c.blocksFun j) := Finset.prod_nonneg fun j _ => hQ_nonneg _
          exact mul_le_mul_of_nonneg_right (hq_bound c.length) hprod
      _ = D * ∑ c : Composition m, r ^ c.length * ∏ j, Q (c.blocksFun j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
  -- Poeschel induction: S n = ∑_{k=1}^n a^k Q_k ≤ 2 * a * D for all n
  let S : ℕ → ℝ := fun n => ∑ k ∈ Finset.Ico 1 (n + 1), a ^ k * Q k
  have hS_bound : ∀ n : ℕ, S n ≤ 2 * a * D := by
    intro n
    induction n with
    | zero =>
      simp only [S, Finset.Ico_self, Finset.sum_empty]
      positivity
    | succ n ih =>
      have hsplit : S (n + 1) = a * Q 1 + ∑ m ∈ Finset.Ico 1 (n + 1), a ^ (m + 1) * Q (m + 1) := by
        dsimp only [S]
        have h1 : Finset.Ico 1 (n + 2) = insert 1 (Finset.Ico 2 (n + 2)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp), pow_one]
        congr 1
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro m hm; refine ⟨m + 1, ?_, by omega⟩; simp only [Finset.mem_Ico] at hm ⊢; omega
        · intro k hk; simp only [Finset.mem_Ico] at hk; rw [Nat.sub_add_cancel (by omega)]
      have hterm1 : a * Q 1 ≤ a * D := mul_le_mul_of_nonneg_left hQ1 ha_pos.le
      have hterm2 : ∑ m ∈ Finset.Ico 1 (n + 1), a ^ (m + 1) * Q (m + 1) ≤
          a * D * ∑ j ∈ Finset.Ico 1 (n + 1), (r * S n) ^ j := by
        calc ∑ m ∈ Finset.Ico 1 (n + 1), a ^ (m + 1) * Q (m + 1)
            ≤ ∑ m ∈ Finset.Ico 1 (n + 1),
                a ^ (m + 1) * (D * ∑ c : Composition m, r ^ c.length * ∏ j, Q (c.blocksFun j)) := by
              refine Finset.sum_le_sum fun m hm => ?_
              rw [Finset.mem_Ico] at hm
              exact mul_le_mul_of_nonneg_left (hQ_step m hm.1) (pow_nonneg ha_pos.le _)
          _ = a * D * ∑ m ∈ Finset.Ico 1 (n + 1),
                a ^ m * ∑ c : Composition m, r ^ c.length * ∏ j, Q (c.blocksFun j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => by rw [pow_succ']; ring
          _ ≤ a * D * ∑ j ∈ Finset.Ico 1 (n + 1), r ^ j * (S n) ^ j := by
              exact mul_le_mul_of_nonneg_left (comp_sum_bound n Q hQ_nonneg hr_pos.le ha_pos.le) (by positivity)
          _ = a * D * ∑ j ∈ Finset.Ico 1 (n + 1), (r * S n) ^ j := by
              congr 1; refine Finset.sum_congr rfl fun j _ => (mul_pow r (S n) j).symm
      have hrS : r * S n ≤ 1 / 2 := by
        calc r * S n ≤ r * (2 * a * D) := mul_le_mul_of_nonneg_left ih hr_pos.le
          _ = 1 / 2 := by
              dsimp only [a]
              field_simp [hD_pos.ne', hr_pos.ne']
              ring
      have hrS_nonneg : 0 ≤ r * S n :=
        mul_nonneg hr_pos.le (Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg ha_pos.le k) (hQ_nonneg k))
      have hgeom : ∑ j ∈ Finset.Ico 1 (n + 1), (r * S n) ^ j ≤ 1 := by
        have h1 : ∑ j ∈ Finset.Ico 1 (n + 1), (r * S n) ^ j ≤
            ∑ j ∈ Finset.Ico 1 (n + 1), (1 / 2 : ℝ) ^ j :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ hrS_nonneg hrS j
        have h2 : ∑ j ∈ Finset.Ico 1 (n + 1), (1 / 2 : ℝ) ^ j = 1 - (1 / 2 : ℝ) ^ n := by
          clear h1 hrS hrS_nonneg hterm1 hterm2 hsplit ih
          induction n with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_Ico_succ_top (by omega), ihm, pow_succ]
            ring
        have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
        linarith
      calc S (n + 1) ≤ a * D + a * D * ∑ j ∈ Finset.Ico 1 (n + 1), (r * S n) ^ j := by linarith
        _ ≤ a * D + a * D * 1 := by nlinarith [mul_pos ha_pos hD_pos]
        _ = 2 * a * D := by ring
  -- Deduce positive radius via le_radius_of_bound
  let a_nn : ℝ≥0 := ⟨a, ha_pos.le⟩
  have hle_rad : (a_nn : ℝ≥0∞) ≤ (expSeries q).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound (expSeries q) (2 * a * D) (r := a_nn) fun k => ?_
    change Q k * a ^ k ≤ 2 * a * D
    rcases k with _ | k
    · simp only [Q, expSeries_zero, norm_zero, pow_zero, mul_one]; positivity
    · have hmem : k + 1 ∈ Finset.Ico 1 (k + 2) := by simp
      have hsingle : a ^ (k + 1) * Q (k + 1) ≤ S (k + 1) :=
        Finset.single_le_sum (fun j _ => mul_nonneg (pow_nonneg ha_pos.le j) (hQ_nonneg j)) hmem
      have hbound := hS_bound (k + 1)
      linarith
  have ha_nn_pos : (0 : ℝ≥0∞) < (a_nn : ℝ≥0∞) := by
    exact_mod_cast (show (0 : ℝ≥0) < a_nn from ha_pos)
  exact ha_nn_pos.trans_le hle_rad

/-- The sum `exp_loc := (expSeries q).sum` satisfies the ODE
`d/dt exp_loc(t • v) = L(exp_loc(t • v)) v` on a neighborhood of `0`. -/
lemma hasDerivAt_expSeries_sum [CompleteSpace E]
    {L : E → E →L[ℝ] E} {q : FormalMultilinearSeries ℝ E (E →L[ℝ] E)}
    (hL : HasFPowerSeriesAt L q 0) :
    ∃ r : ℝ, 0 < r ∧
      (∀ v : E, ‖v‖ < r → HasDerivAt (fun t : ℝ => (expSeries q).sum (t • v))
        (L ((expSeries q).sum v) v) 1) ∧
      (∀ v : E, ∀ t : ℝ, ‖t • v‖ < r →
        HasDerivAt (fun s : ℝ => (expSeries q).sum (s • v))
          (L ((expSeries q).sum (t • v)) v) t) := by
  let p := expSeries q
  have hp_rad : 0 < p.radius := expSeries_radius_pos q hL.radius_pos
  have hp_series : HasFPowerSeriesOnBall p.sum p 0 p.radius := p.hasFPowerSeriesOnBall hp_rad
  have hp_at : HasFPowerSeriesAt p.sum p 0 := hp_series.hasFPowerSeriesAt
  have hp0 : p.sum 0 = 0 := by
    simpa [FormalMultilinearSeries.sum, p, expSeries_zero] using (hp_series.coeff_zero (fun _ => 0)).symm
  have hcomp_at : HasFPowerSeriesAt (L ∘ p.sum) (q.comp p) 0 := by
    have hL' : HasFPowerSeriesAt L q (p.sum 0) := by rwa [hp0]
    exact hL'.comp hp_at
  obtain ⟨r₁, hr₁⟩ := hcomp_at
  have hr_min_pos : 0 < min p.radius r₁ := lt_min hp_rad hr₁.r_pos
  obtain ⟨ρ, hρ_pos, hρ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr_min_pos
  have hρ_pos' : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ_pos
  have hρ_p : (ρ : ℝ≥0∞) < p.radius := hρ_lt.trans_le (min_le_left _ _)
  have hρ_r1 : (ρ : ℝ≥0∞) < r₁ := hρ_lt.trans_le (min_le_right _ _)
  have hderiv_main : ∀ v : E, ∀ t : ℝ, ‖t • v‖ < (ρ : ℝ) →
      HasDerivAt (fun s : ℝ => p.sum (s • v)) (L (p.sum (t • v)) v) t := by
    intro v t htv
    have htv_lt_ρ : ‖t • v‖ₑ < (ρ : ℝ≥0∞) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos').mpr htv
    have htv_enorm : ‖t • v‖ₑ < p.radius := htv_lt_ρ.trans hρ_p
    have htv_ball : t • v ∈ Metric.eball (0 : E) r₁ := by
      rw [Metric.mem_eball, edist_zero_right]
      exact htv_lt_ρ.trans hρ_r1
    have hfderiv : HasFDerivAt p.sum (p.derivSeries.sum (t • v)) (t • v) :=
      p.hasFDerivAt_sum htv_enorm
    have hline : HasDerivAt (fun s : ℝ => s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    have hchain : HasDerivAt (p.sum ∘ fun s : ℝ => s • v) ((p.derivSeries.sum (t • v)) v) t :=
      hfderiv.comp_hasDerivAt t hline
    -- Show (p.derivSeries.sum (t • v)) v = L (p.sum (t • v)) v
    have hsum_eq : (p.derivSeries.sum (t • v)) v = L (p.sum (t • v)) v := by
      have hds_rad : ‖t • v‖ₑ < p.derivSeries.radius :=
        htv_enorm.trans_le p.radius_le_radius_derivSeries
      have hds_summ : Summable fun m => p.derivSeries m (fun _ => t • v) :=
        p.derivSeries.summable (by simpa [Metric.mem_eball, edist_zero_right] using hds_rad)
      have hcomp_summ : Summable fun m => (q.comp p) m (fun _ => t • v) :=
        (hr₁.hasSum htv_ball).summable
      have hL_eq : L (p.sum (t • v)) = (q.comp p).sum (t • v) := by
        simpa [Function.comp] using hr₁.sum htv_ball
      rw [hL_eq]
      dsimp only [FormalMultilinearSeries.sum]
      change (ContinuousLinearMap.apply ℝ E v) (∑' m, p.derivSeries m (fun _ => t • v)) =
        (ContinuousLinearMap.apply ℝ E v) (∑' m, (q.comp p) m (fun _ => t • v))
      rw [(ContinuousLinearMap.apply ℝ E v).map_tsum hds_summ,
        (ContinuousLinearMap.apply ℝ E v).map_tsum hcomp_summ]
      congr 1
      funext m
      change (p.derivSeries m (fun _ => t • v)) v = ((q.comp p) m (fun _ => t • v)) v
      have h1 : p.derivSeries m (fun _ => t • v) = t ^ m • p.derivSeries m (fun _ => v) := by
        have := (p.derivSeries m).map_smul_univ (fun _ : Fin m => t) (fun _ : Fin m => v)
        simpa [Finset.prod_const, Finset.card_fin] using this
      have h2 : (q.comp p) m (fun _ => t • v) = t ^ m • (q.comp p) m (fun _ => v) := by
        have := ((q.comp p) m).map_smul_univ (fun _ : Fin m => t) (fun _ : Fin m => v)
        simpa [Finset.prod_const, Finset.card_fin] using this
      rw [h1, h2, smul_apply, smul_apply, p.derivSeries_apply_diag m v]
      dsimp only [p]
      rw [expSeries_succ_apply_const q m v, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
    rwa [hsum_eq] at hchain
  exact ⟨(ρ : ℝ), hρ_pos', fun v hv => by simpa using hderiv_main v 1 (by simpa using hv), hderiv_main⟩

end ExpSeries

-- ============================================================================
-- Section 2: Local Real-Analytic Group Coordinates around 1 ∈ L
-- ============================================================================

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

section LocalLieCoords

lemma extChartAt_coe_eq {n : ℕ} {L : Type} [TopologicalSpace L] [ChartedSpace (E n) L] (x : L) :
    (extChartAt (𝓡 n) x : L → E n) = chartAt (E n) x := by
  ext y; simp [extChartAt]

lemma extChartAt_symm_eq {n : ℕ} {L : Type} [TopologicalSpace L] [ChartedSpace (E n) L] (x : L) :
    ((extChartAt (𝓡 n) x).symm : E n → L) = (chartAt (E n) x).symm := by
  ext y; simp [extChartAt]

lemma extChartAt_self_coe_eq {n : ℕ} (x : E n) :
    (extChartAt (𝓡 n) x : E n → E n) = id := by
  ext y; simp [extChartAt, chartAt_self_eq]

lemma extChartAt_self_symm_eq {n : ℕ} (x : E n) :
    ((extChartAt (𝓡 n) x).symm : E n → E n) = id := by
  ext y; simp [extChartAt, chartAt_self_eq]

/-- Local chart multiplication centered at `0` in `E n`. -/
def localMul {n : ℕ} (L : Type) [Group L] [TopologicalSpace L]
    [ChartedSpace (E n) L] (p : E n × E n) : E n :=
  let e := chartAt (E n) (1 : L)
  let x₀ := e 1
  e (e.symm (p.1 + x₀) * e.symm (p.2 + x₀)) - x₀

/-- Infinitesimal generator of right translation in centered chart coordinates. -/
def localGen {n : ℕ} (L : Type) [Group L] [TopologicalSpace L]
    [ChartedSpace (E n) L] (x : E n) : E n →L[ℝ] E n :=
  (fderiv ℝ (localMul (n := n) L) (x, 0)).comp (ContinuousLinearMap.inr ℝ (E n) (E n))

variable {n : ℕ} {L : Type} [Group L] [TopologicalSpace L]
  [ChartedSpace (E n) L] [LieGroup (𝓡 n) ω L]

lemma localMul_analytic : AnalyticAt ℝ (localMul (n := n) L) (0, 0) := by
  let e := chartAt (E n) (1 : L)
  let x₀ := e 1
  have hmul : ContMDiffAt ((𝓡 n).prod (𝓡 n)) (𝓡 n) ω (fun p : L × L => p.1 * p.2) (1, 1) :=
    (contMDiff_mul (I := 𝓡 n) (n := ω) (G := L)).contMDiffAt
  rw [contMDiffAt_iff] at hmul
  have hcd : ContDiffAt ℝ ω (fun q : E n × E n => e (e.symm q.1 * e.symm q.2)) (x₀, x₀) := by
    have h1 := hmul.2
    have hrange : Set.range ((𝓡 n).prod (𝓡 n)) = Set.univ := by
      rw [← modelWithCornersSelf_prod]; simp [modelWithCornersSelf_coe]
    rw [hrange, contDiffWithinAt_univ, extChartAt_prod] at h1
    simp only [mul_one, PartialEquiv.prod_coe, PartialEquiv.prod_coe_symm,
      extChartAt_coe_eq, extChartAt_symm_eq] at h1
    exact h1
  have hshift : ContDiffAt ℝ ω (fun p : E n × E n => (p.1 + x₀, p.2 + x₀)) (0, 0) :=
    (contDiffAt_fst.add contDiffAt_const).prodMk (contDiffAt_snd.add contDiffAt_const)
  have hcomp : ContDiffAt ℝ ω (fun p : E n × E n => e (e.symm (p.1 + x₀) * e.symm (p.2 + x₀))) (0, 0) := by
    have h1 : (0 + x₀, 0 + x₀) = (x₀, x₀) := by simp
    rw [← h1] at hcd
    exact ContDiffAt.comp (g := fun q : E n × E n => e (e.symm q.1 * e.symm q.2))
      (f := fun p : E n × E n => (p.1 + x₀, p.2 + x₀)) (0, 0) hcd hshift
  exact (hcomp.sub contDiffAt_const).analyticAt

lemma localGen_analytic : AnalyticAt ℝ (localGen (n := n) L) 0 := by
  have hf : AnalyticAt ℝ (fderiv ℝ (localMul (n := n) L)) (0, 0) :=
    (localMul_analytic (n := n) (L := L)).fderiv
  have hpair : AnalyticAt ℝ (fun x : E n => (x, (0 : E n))) 0 :=
    analyticAt_id.prod analyticAt_const
  have hcomp : AnalyticAt ℝ (fun x : E n => fderiv ℝ (localMul (n := n) L) (x, 0)) 0 :=
    hf.comp_of_eq hpair rfl
  let post : (E n × E n →L[ℝ] E n) →L[ℝ] (E n →L[ℝ] E n) :=
    (ContinuousLinearMap.compL ℝ (E n) (E n × E n) (E n)).flip
      (ContinuousLinearMap.inr ℝ (E n) (E n))
  exact (post.analyticAt _).comp hcomp

lemma local_mul_props :
    let e := chartAt (E n) (1 : L)
    let x₀ := e 1
    let m := localMul (n := n) L
    let L_op := localGen (n := n) L
    L_op 0 = ContinuousLinearMap.id ℝ (E n) ∧
    fderiv ℝ m (0, 0) = ContinuousLinearMap.fst ℝ (E n) (E n) + ContinuousLinearMap.snd ℝ (E n) (E n) ∧
    ∃ (R R₁ R₂ : ℝ) (K : ℝ≥0),
      0 < R₂ ∧ R₂ ≤ R₁ ∧ R₁ ≤ R ∧
      (∀ x ∈ Metric.ball (0 : E n) R, x + x₀ ∈ e.target) ∧
      (∀ x ∈ Metric.ball (0 : E n) R, m (x, 0) = x ∧ m (0, x) = x) ∧
      (∀ x ∈ Metric.ball (0 : E n) R₁, ∀ y ∈ Metric.ball (0 : E n) R₁,
        e.symm (x + x₀) * e.symm (y + x₀) ∈ e.source ∧
        m (x, y) ∈ Metric.ball (0 : E n) R ∧
        e.symm (x + x₀) * e.symm (y + x₀) = e.symm (m (x, y) + x₀)) ∧
      (∀ x ∈ Metric.ball (0 : E n) R₂, ∀ y ∈ Metric.ball (0 : E n) R₂,
        DifferentiableAt ℝ m (x, y) ∧
        ((fderiv ℝ m (x, y)).comp (ContinuousLinearMap.inr ℝ (E n) (E n))).comp (L_op y) =
          L_op (m (x, y))) ∧
      LipschitzOnWith K L_op (Metric.closedBall (0 : E n) R₂) := by
  have : ContinuousMul L := continuousMul_of_contMDiffMul (𝓡 n) ω
  let e := chartAt (E n) (1 : L)
  let x₀ := e 1
  let m := localMul (n := n) L
  let L_op := localGen (n := n) L
  have h1_src : (1 : L) ∈ e.source := mem_chart_source (E n) (1 : L)
  have hx₀_tgt : x₀ ∈ e.target := e.map_source h1_src
  have he_symm_x₀ : e.symm x₀ = 1 := e.left_inv h1_src
  obtain ⟨R, hR_pos, hR_ball⟩ := Metric.isOpen_iff.mp e.open_target x₀ hx₀_tgt
  have hball_tgt : ∀ x ∈ Metric.ball (0 : E n) R, x + x₀ ∈ e.target := by
    intro x hx
    apply hR_ball
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hm_unit : ∀ x ∈ Metric.ball (0 : E n) R, m (x, 0) = x ∧ m (0, x) = x := by
    intro x hx
    have hxt := hball_tgt x hx
    constructor
    · dsimp only [m, localMul]
      rw [zero_add, he_symm_x₀, mul_one, e.right_inv hxt, add_sub_cancel_right]
    · dsimp only [m, localMul]
      rw [zero_add, he_symm_x₀, one_mul, e.right_inv hxt, add_sub_cancel_right]
  have hm_anal : AnalyticAt ℝ m (0, 0) := localMul_analytic
  have hL_anal : AnalyticAt ℝ L_op 0 := localGen_analytic
  have hm_diff0 : DifferentiableAt ℝ m (0, 0) := hm_anal.differentiableAt
  have hL0 : L_op 0 = ContinuousLinearMap.id ℝ (E n) := by
    have h1 : HasFDerivAt (fun y : E n => m (0, y)) (ContinuousLinearMap.id ℝ (E n)) 0 := by
      refine (hasFDerivAt_id (0 : E n)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : E n) hR_pos] with y hy
      exact (hm_unit y hy).2
    have h2 : HasFDerivAt (fun y : E n => m (0, y)) (L_op 0) 0 := by
      have hinr : HasFDerivAt (fun y : E n => ((0 : E n), y)) (ContinuousLinearMap.inr ℝ (E n) (E n)) 0 :=
        (hasFDerivAt_const (0 : E n) 0).prodMk (hasFDerivAt_id 0)
      exact hm_diff0.hasFDerivAt.comp 0 hinr
    exact h2.unique h1
  have hfderiv_m0 :
      fderiv ℝ m (0, 0) = ContinuousLinearMap.fst ℝ (E n) (E n) + ContinuousLinearMap.snd ℝ (E n) (E n) := by
    have hl : (fderiv ℝ m (0, 0)).comp (ContinuousLinearMap.inl ℝ (E n) (E n)) =
        ContinuousLinearMap.id ℝ (E n) := by
      have h1 : HasFDerivAt (fun x : E n => m (x, 0)) (ContinuousLinearMap.id ℝ (E n)) 0 := by
        refine (hasFDerivAt_id (0 : E n)).congr_of_eventuallyEq ?_
        filter_upwards [Metric.ball_mem_nhds (0 : E n) hR_pos] with x hx
        exact (hm_unit x hx).1
      have h2 : HasFDerivAt (fun x : E n => m (x, 0))
          ((fderiv ℝ m (0, 0)).comp (ContinuousLinearMap.inl ℝ (E n) (E n))) 0 := by
        have hinl : HasFDerivAt (fun x : E n => (x, (0 : E n)))
            (ContinuousLinearMap.inl ℝ (E n) (E n)) (0 : E n) :=
          (hasFDerivAt_id (0 : E n)).prodMk (hasFDerivAt_const (0 : E n) (0 : E n))
        exact HasFDerivAt.comp (g := m) (f := fun x : E n => (x, (0 : E n))) (0 : E n)
          hm_diff0.hasFDerivAt hinl
      exact h2.unique h1
    refine ContinuousLinearMap.ext fun p => ?_
    rcases p with ⟨u, v⟩
    have hdecomp : (u, v) = ContinuousLinearMap.inl ℝ (E n) (E n) u +
        ContinuousLinearMap.inr ℝ (E n) (E n) v := by
      ext <;> simp
    conv_lhs => rw [hdecomp]
    rw [map_add]
    have h1 := congr_arg (fun f => f u) hl
    have h2 := congr_arg (fun f => f v) hL0
    simpa [L_op, localGen] using congr_arg₂ (· + ·) h1 h2
  -- Pick R₁ ≤ R so that e.symm (x + x₀) * e.symm (y + x₀) ∈ e.source and m (x, y) ∈ ball 0 R
  have hmul_cont : ContinuousAt (fun p : E n × E n => e.symm (p.1 + x₀) * e.symm (p.2 + x₀)) (0, 0) := by
    have hsymm : ContinuousAt (fun x : E n => e.symm (x + x₀)) 0 := by
      have hadd : ContinuousAt (fun x : E n => x + x₀) 0 := continuousAt_id.add continuousAt_const
      have h1 : ContinuousAt e.symm ((0 : E n) + x₀) := by
        rw [zero_add]; exact e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds hx₀_tgt)
      exact ContinuousAt.comp (f := fun x : E n => x + x₀) h1 hadd
    have hf1 : ContinuousAt (fun p : E n × E n => e.symm (p.1 + x₀)) (0, 0) :=
      ContinuousAt.comp (g := fun x : E n => e.symm (x + x₀)) (f := Prod.fst) hsymm continuousAt_fst
    have hf2 : ContinuousAt (fun p : E n × E n => e.symm (p.2 + x₀)) (0, 0) :=
      ContinuousAt.comp (g := fun x : E n => e.symm (x + x₀)) (f := Prod.snd) hsymm continuousAt_snd
    exact hf1.mul hf2
  have hU_nhds : (fun p : E n × E n => e.symm (p.1 + x₀) * e.symm (p.2 + x₀)) ⁻¹'
      (e.source ∩ e ⁻¹' Metric.ball x₀ R) ∈ 𝓝 ((0 : E n), (0 : E n)) := by
    have hopen : IsOpen (e.source ∩ e ⁻¹' Metric.ball x₀ R) :=
      e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hmem : e.symm ((0 : E n) + x₀) * e.symm ((0 : E n) + x₀) ∈
        e.source ∩ e ⁻¹' Metric.ball x₀ R := by
      rw [zero_add, he_symm_x₀, mul_one]
      exact ⟨h1_src, by simp [x₀, hR_pos]⟩
    exact hmul_cont.preimage_mem_nhds (hopen.mem_nhds hmem)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let R₁ : ℝ := min R r₁
  have hR₁_pos : 0 < R₁ := lt_min hR_pos hr₁_pos
  have hR₁_le : R₁ ≤ R := min_le_left _ _
  have hR₁_props : ∀ x ∈ Metric.ball (0 : E n) R₁, ∀ y ∈ Metric.ball (0 : E n) R₁,
      e.symm (x + x₀) * e.symm (y + x₀) ∈ e.source ∧
      m (x, y) ∈ Metric.ball (0 : E n) R ∧
      e.symm (x + x₀) * e.symm (y + x₀) = e.symm (m (x, y) + x₀) := by
    intro x hx y hy
    have hmem_ball : (x, y) ∈ Metric.ball ((0 : E n), (0 : E n)) r₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(Metric.mem_ball.mp hx).trans_le (min_le_right _ _),
        (Metric.mem_ball.mp hy).trans_le (min_le_right _ _)⟩
    have ⟨hsrc, hball⟩ := hr₁_sub hmem_ball
    refine ⟨hsrc, ?_, ?_⟩
    · simp only [Metric.mem_ball, dist_eq_norm, sub_zero, m, localMul]
      simpa [Metric.mem_ball, dist_eq_norm] using hball
    · dsimp only [m, localMul]
      rw [sub_add_cancel, e.left_inv hsrc]
  -- Pick R₂ ≤ R₁ so that m is analytic on ball 0 R₂ × ball 0 R₂, maps into ball 0 R₁, and L_op is Lipschitz on closedBall 0 R₂
  obtain ⟨r_m, hr_m_pos, hm_on⟩ := hm_anal.exists_ball_analyticOnNhd
  obtain ⟨K, s_L, hs_L_nhds, hL_lip⟩ := hL_anal.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨r_L, hr_L_pos, hr_L_sub⟩ := Metric.mem_nhds_iff.mp hs_L_nhds
  have hm_cont0 : ContinuousAt m (0, 0) := hm_anal.continuousAt
  have hm_pre : m ⁻¹' Metric.ball (0 : E n) (min R₁ r_m) ∈ 𝓝 ((0 : E n), (0 : E n)) := by
    refine hm_cont0.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ?_)
    have h00 : m (0, 0) = 0 := (hm_unit 0 (Metric.mem_ball_self hR_pos)).1
    rw [h00]; exact Metric.mem_ball_self (lt_min hR₁_pos hr_m_pos)
  obtain ⟨r_a, hr_a_pos, hr_a_sub⟩ := Metric.mem_nhds_iff.mp hm_pre
  let R₂ : ℝ := min (min R₁ r_m) (min (r_L / 2) r_a)
  have hR₂_pos : 0 < R₂ := lt_min (lt_min hR₁_pos hr_m_pos) (lt_min (half_pos hr_L_pos) hr_a_pos)
  have hR₂_le_R₁ : R₂ ≤ R₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hR₂_diff_gen : ∀ x ∈ Metric.ball (0 : E n) R₂, ∀ y ∈ Metric.ball (0 : E n) R₂,
      DifferentiableAt ℝ m (x, y) ∧
      ((fderiv ℝ m (x, y)).comp (ContinuousLinearMap.inr ℝ (E n) (E n))).comp (L_op y) =
        L_op (m (x, y)) := by
    intro x hx y hy
    have hxy_rm : (x, y) ∈ Metric.ball ((0 : E n), (0 : E n)) r_m := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(Metric.mem_ball.mp hx).trans_le ((min_le_left _ _).trans (min_le_right _ _)),
        (Metric.mem_ball.mp hy).trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
    have hdiff_xy : DifferentiableAt ℝ m (x, y) := (hm_on (x, y) hxy_rm).differentiableAt
    have hdiff_y0 : DifferentiableAt ℝ m (y, 0) := by
      apply (hm_on (y, 0) _).differentiableAt
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(Metric.mem_ball.mp hy).trans_le ((min_le_left _ _).trans (min_le_right _ _)),
        by simpa using hr_m_pos⟩
    have hxy_ra : (x, y) ∈ Metric.ball ((0 : E n), (0 : E n)) r_a := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(Metric.mem_ball.mp hx).trans_le ((min_le_right _ _).trans (min_le_right _ _)),
        (Metric.mem_ball.mp hy).trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hmxy_min : m (x, y) ∈ Metric.ball (0 : E n) (min R₁ r_m) := hr_a_sub hxy_ra
    have hmxy_R₁ : m (x, y) ∈ Metric.ball (0 : E n) R₁ :=
      Metric.ball_subset_ball (min_le_left _ _) hmxy_min
    have hdiff_mxy0 : DifferentiableAt ℝ m (m (x, y), 0) := by
      apply (hm_on (m (x, y), 0) _).differentiableAt
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(Metric.mem_ball.mp hmxy_min).trans_le (min_le_right _ _), by simpa using hr_m_pos⟩
    -- Associativity for h near 0: m (x, m (y, h)) = m (m (x, y), h)
    have hassoc : (fun h : E n => m (x, m (y, h))) =ᶠ[𝓝 0] (fun h : E n => m (m (x, y), h)) := by
      have hy_R₁ : y ∈ Metric.ball (0 : E n) R₁ := Metric.ball_subset_ball hR₂_le_R₁ hy
      have hx_R₁ : x ∈ Metric.ball (0 : E n) R₁ := Metric.ball_subset_ball hR₂_le_R₁ hx
      have hmy0 : m (y, 0) = y := (hm_unit y (Metric.ball_subset_ball hR₁_le hy_R₁)).1
      have hcont_my : ContinuousAt (fun h : E n => m (y, h)) 0 :=
        (hdiff_y0.continuousAt).comp (continuousAt_const.prodMk continuousAt_id)
      have hmy_pre : (fun h : E n => m (y, h)) ⁻¹' Metric.ball (0 : E n) R₁ ∈ 𝓝 (0 : E n) := by
        refine hcont_my.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ?_)
        rwa [hmy0]
      filter_upwards [Metric.ball_mem_nhds (0 : E n) hR₁_pos, hmy_pre] with h hh hmyh
      have h1 := (hR₁_props x hx_R₁ y hy_R₁).2.2
      have h2 := (hR₁_props y hy_R₁ h hh).2.2
      have h3 := (hR₁_props x hx_R₁ (m (y, h)) hmyh).2.2
      have h4 := (hR₁_props (m (x, y)) hmxy_R₁ h hh).2.2
      have heq_L : e.symm (m (x, m (y, h)) + x₀) = e.symm (m (m (x, y), h) + x₀) := by
        rw [← h3, ← h2, ← mul_assoc, h1, h4]
      have hmem1 := hball_tgt _ (hR₁_props x hx_R₁ (m (y, h)) hmyh).2.1
      have hmem2 := hball_tgt _ (hR₁_props (m (x, y)) hmxy_R₁ h hh).2.1
      have heq_E := congr_arg e heq_L
      rw [e.right_inv hmem1, e.right_inv hmem2] at heq_E
      exact add_right_cancel heq_E
    refine ⟨hdiff_xy, ?_⟩
    have hfd1 : HasFDerivAt (fun h : E n => m (x, m (y, h)))
        (((fderiv ℝ m (x, y)).comp (ContinuousLinearMap.inr ℝ (E n) (E n))).comp (L_op y)) 0 := by
      have hinner : HasFDerivAt (fun h : E n => m (y, h)) (L_op y) 0 :=
        hdiff_y0.hasFDerivAt.comp 0 ((hasFDerivAt_const y 0).prodMk (hasFDerivAt_id 0))
      have houter : HasFDerivAt (fun z : E n => m (x, z))
          ((fderiv ℝ m (x, y)).comp (ContinuousLinearMap.inr ℝ (E n) (E n))) (m (y, 0)) := by
        have hmy0 : m (y, 0) = y := (hm_unit y (Metric.ball_subset_ball (hR₂_le_R₁.trans hR₁_le) hy)).1
        rw [hmy0]
        exact hdiff_xy.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
      exact houter.comp 0 hinner
    have hfd2 : HasFDerivAt (fun h : E n => m (m (x, y), h)) (L_op (m (x, y))) 0 :=
      hdiff_mxy0.hasFDerivAt.comp 0 ((hasFDerivAt_const (m (x, y)) 0).prodMk (hasFDerivAt_id 0))
    exact (hfd1.congr_of_eventuallyEq hassoc.symm).unique hfd2
  have hL_lip_R₂ : LipschitzOnWith K L_op (Metric.closedBall (0 : E n) R₂) := by
    refine hL_lip.mono (fun x hx => hr_L_sub ?_)
    have hle : R₂ ≤ r_L / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hx' : dist x 0 ≤ R₂ := Metric.mem_closedBall.mp hx
    rw [Metric.mem_ball]; linarith
  exact ⟨hL0, hfderiv_m0, R, R₁, R₂, K, hR₂_pos, hR₂_le_R₁, hR₁_le,
    hball_tgt, hm_unit, hR₁_props, hR₂_diff_gen, hL_lip_R₂⟩

end LocalLieCoords

-- ============================================================================
-- Section 3: Global Analytic Exponential Map & Local Injectivity
-- ============================================================================

section GlobalExp

variable {n : ℕ} {L : Type} [Group L] [TopologicalSpace L]
  [ChartedSpace (E n) L] [LieGroup (𝓡 n) ω L]

lemma exists_local_exp_add :
    let e := chartAt (E n) (1 : L)
    let x₀ := e 1
    ∃ (expG : E n → L) (r₂ : ℝ),
      0 < r₂ ∧
      expG 0 = 1 ∧
      (∀ (v : E n) (s t : ℝ), (|s| + |t|) * ‖v‖ < r₂ →
        expG ((s + t) • v) = expG (s • v) * expG (t • v)) ∧
      ContinuousAt expG 0 ∧
      AnalyticAt ℝ (fun v : E n => e (expG v) - x₀) 0 ∧
      HasFDerivAt (fun v : E n => e (expG v) - x₀) (ContinuousLinearMap.id ℝ (E n)) 0 ∧
      Set.InjOn expG (Metric.ball (0 : E n) r₂) ∧
      expG '' Metric.ball (0 : E n) (r₂ / 2) ∈ 𝓝 (1 : L) := by
  have : ContinuousMul L := continuousMul_of_contMDiffMul (𝓡 n) ω
  let e := chartAt (E n) (1 : L)
  let x₀ := e 1
  let m := localMul (n := n) L
  let L_op := localGen (n := n) L
  have h1_src : (1 : L) ∈ e.source := mem_chart_source (E n) (1 : L)
  have he_symm_x₀ : e.symm x₀ = 1 := e.left_inv h1_src
  obtain ⟨hL0, _, R, R₁, R₂, K, hR₂_pos, hR₂_le_R₁, hR₁_le,
    hball_tgt, hm_unit, hR₁_props, hR₂_diff_gen, hL_lip⟩ := local_mul_props (n := n) (L := L)
  obtain ⟨q, hq⟩ := localGen_analytic (n := n) (L := L)
  have hq0 : q 0 (fun _ => 0) = ContinuousLinearMap.id ℝ (E n) := by
    have := hq.coeff_zero (fun _ => 0)
    simpa [hL0] using this
  let p := expSeries q
  have hp_rad : 0 < p.radius := expSeries_radius_pos q hq.radius_pos
  have hp_ball : HasFPowerSeriesOnBall p.sum p 0 p.radius := p.hasFPowerSeriesOnBall hp_rad
  have hp_anal : AnalyticAt ℝ p.sum 0 := hp_ball.hasFPowerSeriesAt.analyticAt
  have hp0 : p.sum 0 = 0 := by
    simpa [FormalMultilinearSeries.sum, p, expSeries_zero] using (hp_ball.coeff_zero (fun _ => 0)).symm
  have hp_sderiv : HasStrictFDerivAt p.sum (ContinuousLinearMap.id ℝ (E n)) 0 := by
    have h := hp_ball.hasFPowerSeriesAt.hasStrictFDerivAt
    dsimp only [p] at h ⊢
    rwa [expSeries_one_eq_id q hq0, LinearIsometryEquiv.apply_symm_apply] at h
  obtain ⟨r_ode, hr_ode_pos, _, hderiv_exp⟩ := hasDerivAt_expSeries_sum hq
  have hp_cont0 : ContinuousAt p.sum 0 := hp_anal.continuousAt
  have hm_cont0 : ContinuousAt m (0, 0) := (localMul_analytic (n := n) (L := L)).continuousAt
  have hm00 : m (0, 0) = 0 := (hm_unit 0 (Metric.mem_ball_self (hR₂_pos.trans_le (hR₂_le_R₁.trans hR₁_le)))).1
  obtain ⟨r_m0, hr_m0_pos, hr_m0_sub⟩ :=
    Metric.mem_nhds_iff.mp (hm_cont0.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (s := Metric.ball (0 : E n) R₂)
        (by rw [hm00]; exact Metric.mem_ball_self hR₂_pos)))
  have hrc_pos_target : 0 < min (R₂ / 2) r_m0 := lt_min (half_pos hR₂_pos) hr_m0_pos
  obtain ⟨r_c, hr_c_pos, hr_c_sub⟩ :=
    Metric.mem_nhds_iff.mp (hp_cont0.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (s := Metric.ball (0 : E n) (min (R₂ / 2) r_m0))
        (by rw [hp0]; exact Metric.mem_ball_self hrc_pos_target)))
  -- Local inverse of p.sum around 0 via HasStrictFDerivAt.toOpenPartialHomeomorph
  let φ_inv : OpenPartialHomeomorph (E n) (E n) :=
    (hp_sderiv.toOpenPartialHomeomorph p.sum (f' := ContinuousLinearEquiv.refl ℝ (E n)))
  have h0_src : (0 : E n) ∈ φ_inv.source := hp_sderiv.mem_toOpenPartialHomeomorph_source
  obtain ⟨r_loc, hr_loc_pos, hr_loc_sub⟩ :=
    Metric.mem_nhds_iff.mp (φ_inv.open_source.mem_nhds h0_src)
  let r₂ : ℝ := min (min r_ode r_c) r_loc
  have hr₂_pos : 0 < r₂ := lt_min (lt_min hr_ode_pos hr_c_pos) hr_loc_pos
  have hr₂_ode : r₂ ≤ r_ode := (min_le_left _ _).trans (min_le_left _ _)
  have hr₂_c : r₂ ≤ r_c := (min_le_left _ _).trans (min_le_right _ _)
  have hr₂_loc : r₂ ≤ r_loc := min_le_right _ _
  have hp_in_R₂ : ∀ u : E n, ‖u‖ < r₂ → p.sum u ∈ Metric.ball (0 : E n) R₂ := by
    intro u hu
    have hmem : u ∈ Metric.ball (0 : E n) r_c := by
      rw [Metric.mem_ball, dist_zero_right]; exact hu.trans_le hr₂_c
    exact Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hR₂_pos.le)) (hr_c_sub hmem)
  have hp_in_rm0 : ∀ u : E n, ‖u‖ < r₂ → p.sum u ∈ Metric.ball (0 : E n) r_m0 := by
    intro u hu
    have hmem : u ∈ Metric.ball (0 : E n) r_c := by
      rw [Metric.mem_ball, dist_zero_right]; exact hu.trans_le hr₂_c
    exact Metric.ball_subset_ball (min_le_right _ _) (hr_c_sub hmem)
  -- Local additivity of p.sum along rays: if ‖s • v‖, ‖t • v‖, ‖(s+t) • v‖ < r₂ (via (|s|+|t|)*‖v‖ < r₂)
  -- then p.sum ((s + t) • v) = m (p.sum (s • v), p.sum (t • v))
  have hp_add_local : ∀ (v : E n) (s t : ℝ), (|s| + |t|) * ‖v‖ < r₂ →
      p.sum ((s + t) • v) = m (p.sum (s • v), p.sum (t • v)) := by
    intro v s t hst
    have hsv : ‖s • v‖ < r₂ := by
      rw [norm_smul, Real.norm_eq_abs]
      have : 0 ≤ |t| * ‖v‖ := by positivity
      linarith
    have htv_bound : ∀ u ∈ Set.Icc (0 : ℝ) |t|, ‖u • v‖ < r₂ := by
      intro u hu
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
      have h1 : u * ‖v‖ ≤ |t| * ‖v‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg v)
      have h2 : 0 ≤ |s| * ‖v‖ := by positivity
      linarith
    have hsv_u_bound : ∀ u ∈ Set.Icc (0 : ℝ) |t|, ‖(s + u) • v‖ < r₂ ∧ ‖(s - u) • v‖ < r₂ := by
      intro u hu
      constructor
      · rw [norm_smul, Real.norm_eq_abs]
        have h1 : |s + u| ≤ |s| + |t| := (abs_add_le s u).trans (by rw [abs_of_nonneg hu.1]; linarith [hu.2])
        have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
        linarith
      · rw [norm_smul, Real.norm_eq_abs]
        have h1 : |s - u| ≤ |s| + |t| := by
          calc |s - u| = |s + (-u)| := by rw [sub_eq_add_neg]
            _ ≤ |s| + |-u| := abs_add_le _ _
            _ = |s| + u := by rw [abs_neg, abs_of_nonneg hu.1]
            _ ≤ |s| + |t| := by linarith [hu.2]
        have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
        linarith
    -- Helper: for any w with (|s| + T) * ‖w‖ < r₂ and T ≥ 0, f(u) = p.sum ((s + u) • w) = m (p.sum (s • w), p.sum (u • w)) on [0, T]
    have hpos_case : ∀ (w : E n) (s₀ T : ℝ), 0 ≤ T → (|s₀| + T) * ‖w‖ < r₂ →
        p.sum ((s₀ + T) • w) = m (p.sum (s₀ • w), p.sum (T • w)) := by
      intro w s₀ T hT hbound
      let f : ℝ → E n := fun u => p.sum ((s₀ + u) • w)
      let g : ℝ → E n := fun u => m (p.sum (s₀ • w), p.sum (u • w))
      have hs₀_lt : ‖s₀ • w‖ < r₂ := by
        rw [norm_smul, Real.norm_eq_abs]
        have : 0 ≤ T * ‖w‖ := by positivity
        linarith
      have hu_lt : ∀ u ∈ Set.Icc (0 : ℝ) T, ‖u • w‖ < r₂ ∧ ‖(s₀ + u) • w‖ < r₂ := by
        intro u hu
        constructor
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
          have h1 : u * ‖w‖ ≤ T * ‖w‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg w)
          have h2 : 0 ≤ |s₀| * ‖w‖ := by positivity
          linarith
        · rw [norm_smul, Real.norm_eq_abs]
          have h1 : |s₀ + u| ≤ |s₀| + T := (abs_add_le s₀ u).trans (by rw [abs_of_nonneg hu.1]; linarith [hu.2])
          have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
          linarith
      have hvf : ∀ u ∈ Set.Icc (0 : ℝ) T, HasDerivAt f (L_op (f u) w) u := by
        intro u hu
        have hlt : ‖(s₀ + u) • w‖ < r_ode := (hu_lt u hu).2.trans_le hr₂_ode
        have h1 := hderiv_exp w (s₀ + u) hlt
        have h2 : HasDerivAt (fun x : ℝ => s₀ + x) 1 u := (hasDerivAt_id u).const_add s₀
        have hcomp := h1.scomp u h2
        rw [one_smul] at hcomp
        exact hcomp
      have hvg : ∀ u ∈ Set.Icc (0 : ℝ) T, HasDerivAt g (L_op (g u) w) u := by
        intro u hu
        have hu_r₂ := (hu_lt u hu).1
        have hinner : HasDerivAt (fun x : ℝ => p.sum (x • w)) (L_op (p.sum (u • w)) w) u :=
          hderiv_exp w u (hu_r₂.trans_le hr₂_ode)
        have hdiff_gen := hR₂_diff_gen (p.sum (s₀ • w)) (hp_in_R₂ _ hs₀_lt) (p.sum (u • w)) (hp_in_R₂ _ hu_r₂)
        have houter : HasFDerivAt (fun z : E n => m (p.sum (s₀ • w), z))
            ((fderiv ℝ m (p.sum (s₀ • w), p.sum (u • w))).comp (ContinuousLinearMap.inr ℝ (E n) (E n)))
            (p.sum (u • w)) :=
          hdiff_gen.1.hasFDerivAt.comp _ ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
        have hcomp := houter.comp_hasDerivAt u hinner
        have hval : ((fderiv ℝ m (p.sum (s₀ • w), p.sum (u • w))).comp (ContinuousLinearMap.inr ℝ (E n) (E n)))
            (L_op (p.sum (u • w)) w) = L_op (g u) w := by
          simpa [g] using congr_arg (fun T => T w) hdiff_gen.2
        rwa [hval] at hcomp
      have hlip_v : LipschitzOnWith (K * ‖w‖₊) (fun y : E n => L_op y w) (Metric.closedBall (0 : E n) R₂) := by
        intro y₁ hy₁ y₂ hy₂
        have h1 := hL_lip hy₁ hy₂
        rw [edist_dist, edist_dist] at h1 ⊢
        have h2 : dist (L_op y₁ w) (L_op y₂ w) ≤ dist (L_op y₁) (L_op y₂) * ‖w‖ := by
          rw [dist_eq_norm, dist_eq_norm, ← sub_apply]
          exact ContinuousLinearMap.le_opNorm (L_op y₁ - L_op y₂) w
        have h3 : ENNReal.ofReal (dist (L_op y₁ w) (L_op y₂ w)) ≤
            ENNReal.ofReal (dist (L_op y₁) (L_op y₂) * ‖w‖) := ENNReal.ofReal_le_ofReal h2
        rw [ENNReal.ofReal_mul (dist_nonneg), ofReal_norm, enorm_eq_nnnorm] at h3
        calc ENNReal.ofReal (dist (L_op y₁ w) (L_op y₂ w))
            ≤ ENNReal.ofReal (dist (L_op y₁) (L_op y₂)) * (‖w‖₊ : ℝ≥0∞) := h3
          _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal (dist y₁ y₂) * (‖w‖₊ : ℝ≥0∞) := by gcongr
          _ = ↑(K * ‖w‖₊) * ENNReal.ofReal (dist y₁ y₂) := by push_cast; ring
      have hf_mem : ∀ u ∈ Set.Ico (0 : ℝ) T, f u ∈ Metric.closedBall (0 : E n) R₂ := fun u hu =>
        Metric.ball_subset_closedBall (hp_in_R₂ _ (hu_lt u ⟨hu.1, hu.2.le⟩).2)
      have hg_mem : ∀ u ∈ Set.Ico (0 : ℝ) T, g u ∈ Metric.closedBall (0 : E n) R₂ := by
        intro u hu
        have hpair : (p.sum (s₀ • w), p.sum (u • w)) ∈ Metric.ball ((0 : E n), (0 : E n)) r_m0 := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨Metric.mem_ball.mp (hp_in_rm0 _ hs₀_lt),
            Metric.mem_ball.mp (hp_in_rm0 _ (hu_lt u ⟨hu.1, hu.2.le⟩).1)⟩
        exact Metric.ball_subset_closedBall (hr_m0_sub hpair)
      have hf_cont : ContinuousOn f (Set.Icc 0 T) := fun u hu => (hvf u hu).continuousAt.continuousWithinAt
      have hg_cont : ContinuousOn g (Set.Icc 0 T) := fun u hu => (hvg u hu).continuousAt.continuousWithinAt
      have h0_eq : dist (f 0) (g 0) ≤ 0 := by
        have hfg0 : f 0 = g 0 := by
          dsimp only [f, g, m]
          rw [add_zero, zero_smul, hp0,
            (hm_unit (p.sum (s₀ • w)) (Metric.ball_subset_ball (hR₂_le_R₁.trans hR₁_le) (hp_in_R₂ _ hs₀_lt))).1]
        rw [hfg0, dist_self]
      have hgron := dist_le_of_trajectories_ODE_of_mem
        (v := fun _ y => L_op y w) (s := fun _ => Metric.closedBall (0 : E n) R₂)
        (fun _ _ => hlip_v) hf_cont (fun u hu => (hvf u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt) hf_mem
        hg_cont (fun u hu => (hvg u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt) hg_mem h0_eq T ⟨hT, le_rfl⟩
      rw [zero_mul] at hgron
      exact dist_le_zero.mp hgron
    rcases le_total 0 t with ht_nonneg | ht_nonpos
    · exact hpos_case v s t ht_nonneg (by rwa [abs_of_nonneg ht_nonneg] at hst)
    · have h := hpos_case (-v) (-s) (-t) (by linarith) (by
        rw [abs_neg, norm_neg]
        simpa [abs_of_nonpos ht_nonpos] using hst)
      have h1 : (-s + -t) • (-v) = (s + t) • v := by rw [smul_neg, ← neg_smul]; congr 1; ring
      have h2 : (-s) • (-v) = s • v := by rw [smul_neg, neg_smul, neg_neg]
      have h3 : (-t) • (-v) = t • v := by rw [smul_neg, neg_smul, neg_neg]
      rwa [h1, h2, h3] at h
  -- Local group exponential map expG v := e.symm (p.sum v + x₀)
  let expG : E n → L := fun v => e.symm (p.sum v + x₀)
  have hexpG0 : expG 0 = 1 := by simp [expG, hp0, he_symm_x₀]
  have hexpG_add : ∀ (v : E n) (s t : ℝ), (|s| + |t|) * ‖v‖ < r₂ →
      expG ((s + t) • v) = expG (s • v) * expG (t • v) := by
    intro v s t hst
    have hsv : ‖s • v‖ < r₂ := by
      rw [norm_smul, Real.norm_eq_abs]
      have : 0 ≤ |t| * ‖v‖ := by positivity
      linarith
    have htv : ‖t • v‖ < r₂ := by
      rw [norm_smul, Real.norm_eq_abs]
      have : 0 ≤ |s| * ‖v‖ := by positivity
      linarith
    dsimp only [expG]
    rw [hp_add_local v s t hst]
    exact (hR₁_props _ (Metric.ball_subset_ball hR₂_le_R₁ (hp_in_R₂ _ hsv))
      _ (Metric.ball_subset_ball hR₂_le_R₁ (hp_in_R₂ _ htv))).2.2.symm
  have hexpG_cont0 : ContinuousAt expG 0 := by
    have hadd : ContinuousAt (fun u : E n => p.sum u + x₀) 0 := hp_cont0.add continuousAt_const
    have he_s : ContinuousAt e.symm (p.sum 0 + x₀) := by
      rw [hp0, zero_add]
      exact e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds (e.map_source h1_src))
    exact ContinuousAt.comp (f := fun u : E n => p.sum u + x₀) he_s hadd
  have he_expG_eq : (fun v : E n => e (expG v) - x₀) =ᶠ[𝓝 0] p.sum := by
    filter_upwards [Metric.ball_mem_nhds (0 : E n) hr₂_pos] with v hv
    have hv' : ‖v‖ < r₂ := by simpa [Metric.mem_ball, dist_zero_right] using hv
    dsimp only [expG]
    have hmem := hball_tgt _ (Metric.ball_subset_ball (hR₂_le_R₁.trans hR₁_le) (hp_in_R₂ v hv'))
    rw [e.right_inv hmem, add_sub_cancel_right]
  have hexpG_anal : AnalyticAt ℝ (fun v : E n => e (expG v) - x₀) 0 :=
    hp_anal.congr he_expG_eq.symm
  have hexpG_fderiv : HasFDerivAt (fun v : E n => e (expG v) - x₀) (ContinuousLinearMap.id ℝ (E n)) 0 :=
    hp_sderiv.hasFDerivAt.congr_of_eventuallyEq he_expG_eq
  have hφ_coe : (φ_inv : E n → E n) = p.sum :=
    hp_sderiv.toOpenPartialHomeomorph_coe
  have hexpG_inj : Set.InjOn expG (Metric.ball (0 : E n) r₂) := by
    intro u hu v hv heq
    have hu' : ‖u‖ < r₂ := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have hv' : ‖v‖ < r₂ := by simpa [Metric.mem_ball, dist_zero_right] using hv
    dsimp only [expG] at heq
    have hp_eq : p.sum u = p.sum v := by
      have h1 := congr_arg e heq
      rw [e.right_inv (hball_tgt _ (Metric.ball_subset_ball (hR₂_le_R₁.trans hR₁_le) (hp_in_R₂ u hu'))),
        e.right_inv (hball_tgt _ (Metric.ball_subset_ball (hR₂_le_R₁.trans hR₁_le) (hp_in_R₂ v hv')))] at h1
      exact add_right_cancel h1
    have hu_src : u ∈ φ_inv.source := hr_loc_sub (Metric.ball_subset_ball hr₂_loc hu)
    have hv_src : v ∈ φ_inv.source := hr_loc_sub (Metric.ball_subset_ball hr₂_loc hv)
    exact φ_inv.injOn hu_src hv_src (by rw [hφ_coe]; exact hp_eq)
  have hexpG_nhds : expG '' Metric.ball (0 : E n) (r₂ / 2) ∈ 𝓝 (1 : L) := by
    have hsub_src : Metric.ball (0 : E n) (r₂ / 2) ⊆ φ_inv.source :=
      (Metric.ball_subset_ball ((half_le_self hr₂_pos.le).trans hr₂_loc)).trans hr_loc_sub
    have hopen_img : IsOpen (p.sum '' Metric.ball (0 : E n) (r₂ / 2)) := by
      have heq : p.sum '' Metric.ball (0 : E n) (r₂ / 2) = φ_inv '' Metric.ball (0 : E n) (r₂ / 2) := by
        rw [hφ_coe]
      rw [heq]
      exact φ_inv.isOpen_image_of_subset_source Metric.isOpen_ball hsub_src
    have hopen_shift : IsOpen ((fun z : E n => z + x₀) '' (p.sum '' Metric.ball (0 : E n) (r₂ / 2))) :=
      (Homeomorph.addRight x₀).isOpenMap _ hopen_img
    have hsub_tgt : (fun z : E n => z + x₀) '' (p.sum '' Metric.ball (0 : E n) (r₂ / 2)) ⊆ e.target := by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hu' : ‖u‖ < r₂ := by
        have := Metric.mem_ball.mp hu; rw [dist_zero_right] at this; linarith
      exact hball_tgt _ (Metric.ball_subset_ball (hR₂_le_R₁.trans hR₁_le) (hp_in_R₂ u hu'))
    have hopen_L : IsOpen (e.symm '' ((fun z : E n => z + x₀) '' (p.sum '' Metric.ball (0 : E n) (r₂ / 2)))) :=
      e.symm.isOpen_image_of_subset_source hopen_shift hsub_tgt
    have heq_img : expG '' Metric.ball (0 : E n) (r₂ / 2) =
        e.symm '' ((fun z : E n => z + x₀) '' (p.sum '' Metric.ball (0 : E n) (r₂ / 2))) := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨p.sum u + x₀, ⟨p.sum u, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
        exact ⟨u, hu, rfl⟩
    rw [heq_img]
    exact hopen_L.mem_nhds ⟨0 + x₀, ⟨0, ⟨0, Metric.mem_ball_self (half_pos hr₂_pos), hp0⟩, rfl⟩, by simp [he_symm_x₀]⟩
  exact ⟨expG, r₂, hr₂_pos, hexpG0, hexpG_add, hexpG_cont0, hexpG_anal, hexpG_fderiv, hexpG_inj, hexpG_nhds⟩

lemma exists_global_exp :
    let e := chartAt (E n) (1 : L)
    let x₀ := e 1
    ∃ (expFull : E n → L) (r_inj : ℝ),
      0 < r_inj ∧
      expFull 0 = 1 ∧
      (∀ (v : E n) (s t : ℝ), expFull ((s + t) • v) = expFull (s • v) * expFull (t • v)) ∧
      (∀ v : E n, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ω (fun t : ℝ => expFull (t • v))) ∧
      AnalyticAt ℝ (fun v : E n => e (expFull v) - x₀) 0 ∧
      HasFDerivAt (fun v : E n => e (expFull v) - x₀) (ContinuousLinearMap.id ℝ (E n)) 0 ∧
      Set.InjOn expFull (Metric.ball (0 : E n) r_inj) ∧
      expFull '' Metric.ball (0 : E n) (r_inj / 2) ∈ 𝓝 (1 : L) := by
  let e := chartAt (E n) (1 : L)
  let x₀ := e 1
  obtain ⟨expG, r₂, hr₂_pos, hexpG0, hexpG_add, hexpG_cont0, hexpG_anal, hexpG_fderiv,
    hexpG_inj, hexpG_nhds⟩ := exists_local_exp_add (n := n) (L := L)
  have hexpG_nsmul : ∀ (k : ℕ) (u : E n), (k : ℝ) * ‖u‖ < r₂ → expG ((k : ℝ) • u) = (expG u) ^ k := by
    intro k
    induction k with
    | zero => intro u _; simp [hexpG0]
    | succ k ih =>
      intro u hu
      have hk_lt : (k : ℝ) * ‖u‖ < r₂ := by
        have : 0 ≤ ‖u‖ := norm_nonneg u
        push_cast at hu; linarith
      have hadd := hexpG_add u (k : ℝ) 1 (by
        rw [abs_of_nonneg (Nat.cast_nonneg k), abs_one]
        simpa [Nat.cast_add, Nat.cast_one] using hu)
      rw [Nat.cast_add, Nat.cast_one, hadd, ih u hk_lt, one_smul, pow_succ]
  -- Global exponential map expFull : E n → L
  let expFull : E n → L := fun v =>
    let N : ℕ := ⌊‖v‖ / r₂⌋₊ + 1
    (expG ((N : ℝ)⁻¹ • v)) ^ N
  have hexpFull_eq_pow : ∀ (v : E n) (N : ℕ), 0 < N → ‖v‖ / (N : ℝ) < r₂ →
      expFull v = (expG ((N : ℝ)⁻¹ • v)) ^ N := by
    intro v N hN hNv
    let N₀ : ℕ := ⌊‖v‖ / r₂⌋₊ + 1
    have hN₀_pos : 0 < N₀ := Nat.succ_pos _
    have hN₀_real : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀_pos
    have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN₀_lt : ‖v‖ / (N₀ : ℝ) < r₂ := by
      rw [div_lt_iff₀ hN₀_real]
      have hfl := Nat.lt_floor_add_one (‖v‖ / r₂)
      have hmul := (div_lt_iff₀ hr₂_pos).mp hfl
      simpa [N₀, mul_comm] using hmul
    let u : E n := ((N₀ * N : ℕ) : ℝ)⁻¹ • v
    have hN_u : (N : ℝ) * ‖u‖ < r₂ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      push_cast
      have : (N : ℝ) * (((N₀ : ℝ) * (N : ℝ))⁻¹ * ‖v‖) = ‖v‖ / (N₀ : ℝ) := by
        field_simp [hN_real.ne', hN₀_real.ne']
      linarith
    have hN₀_u : (N₀ : ℝ) * ‖u‖ < r₂ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      push_cast
      have : (N₀ : ℝ) * (((N₀ : ℝ) * (N : ℝ))⁻¹ * ‖v‖) = ‖v‖ / (N : ℝ) := by
        field_simp [hN_real.ne', hN₀_real.ne']
      linarith
    have h1 : (N₀ : ℝ)⁻¹ • v = (N : ℝ) • u := by
      dsimp only [u]; rw [smul_smul]; congr 1; push_cast; field_simp [hN_real.ne', hN₀_real.ne']
    have h2 : (N : ℝ)⁻¹ • v = (N₀ : ℝ) • u := by
      dsimp only [u]; rw [smul_smul]; congr 1; push_cast; field_simp [hN_real.ne', hN₀_real.ne']
    dsimp only [expFull]
    change (expG ((N₀ : ℝ)⁻¹ • v)) ^ N₀ = (expG ((N : ℝ)⁻¹ • v)) ^ N
    rw [h1, h2, hexpG_nsmul N u hN_u, hexpG_nsmul N₀ u hN₀_u, ← pow_mul, ← pow_mul, mul_comm]
  have hexpFull_local : ∀ v : E n, ‖v‖ < r₂ → expFull v = expG v := by
    intro v hv
    have h := hexpFull_eq_pow v 1 one_pos (by simpa using hv)
    simpa using h
  have hexpFull0 : expFull 0 = 1 := by
    rw [hexpFull_local 0 (by simpa using hr₂_pos), hexpG0]
  have hexpFull_add : ∀ (v : E n) (s t : ℝ),
      expFull ((s + t) • v) = expFull (s • v) * expFull (t • v) := by
    intro v s t
    let N : ℕ := ⌊(|s| + |t|) * ‖v‖ / r₂⌋₊ + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hN_lt : (|s| + |t|) * ‖v‖ / (N : ℝ) < r₂ := by
      rw [div_lt_iff₀ hN_real]
      have hfl := Nat.lt_floor_add_one ((|s| + |t|) * ‖v‖ / r₂)
      have hmul := (div_lt_iff₀ hr₂_pos).mp hfl
      simpa [N, mul_comm] using hmul
    have hs_lt : ‖s • v‖ / (N : ℝ) < r₂ := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |s| * ‖v‖ ≤ (|s| + |t|) * ‖v‖ := by nlinarith [abs_nonneg t, norm_nonneg v]
      exact (div_le_div_of_nonneg_right h1 hN_real.le).trans_lt hN_lt
    have ht_lt : ‖t • v‖ / (N : ℝ) < r₂ := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |t| * ‖v‖ ≤ (|s| + |t|) * ‖v‖ := by nlinarith [abs_nonneg s, norm_nonneg v]
      exact (div_le_div_of_nonneg_right h1 hN_real.le).trans_lt hN_lt
    have hst_lt : ‖(s + t) • v‖ / (N : ℝ) < r₂ := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |s + t| * ‖v‖ ≤ (|s| + |t|) * ‖v‖ := mul_le_mul_of_nonneg_right (abs_add_le s t) (norm_nonneg v)
      exact (div_le_div_of_nonneg_right h1 hN_real.le).trans_lt hN_lt
    rw [hexpFull_eq_pow ((s + t) • v) N hN_pos hst_lt,
      hexpFull_eq_pow (s • v) N hN_pos hs_lt,
      hexpFull_eq_pow (t • v) N hN_pos ht_lt]
    have hstep_bound : (|s / (N : ℝ)| + |t / (N : ℝ)|) * ‖v‖ < r₂ := by
      rw [abs_div, abs_div, abs_of_pos hN_real]
      have : (|s| / (N : ℝ) + |t| / (N : ℝ)) * ‖v‖ = (|s| + |t|) * ‖v‖ / (N : ℝ) := by ring
      linarith
    have hcomm : Commute (expG ((s / (N : ℝ)) • v)) (expG ((t / (N : ℝ)) • v)) := by
      dsimp only [Commute, SemiconjBy]
      rw [← hexpG_add v (s / N) (t / N) hstep_bound,
        ← hexpG_add v (t / N) (s / N) (by linarith), add_comm]
    have heq1 : (N : ℝ)⁻¹ • ((s + t) • v) = (s / (N : ℝ) + t / (N : ℝ)) • v := by
      rw [smul_smul]; congr 1; ring
    have heq2 : (N : ℝ)⁻¹ • (s • v) = (s / (N : ℝ)) • v := by
      rw [smul_smul]; congr 1; ring
    have heq3 : (N : ℝ)⁻¹ • (t • v) = (t / (N : ℝ)) • v := by
      rw [smul_smul]; congr 1; ring
    rw [heq1, heq2, heq3, hexpG_add v (s / N) (t / N) hstep_bound, hcomm.mul_pow]
  have hexpFull_ev_eq : expFull =ᶠ[𝓝 (0 : E n)] expG := by
    filter_upwards [Metric.ball_mem_nhds (0 : E n) hr₂_pos] with v hv
    exact hexpFull_local v (by simpa [Metric.mem_ball, dist_zero_right] using hv)
  have he_expFull_eq : (fun v : E n => e (expFull v) - x₀) =ᶠ[𝓝 0] (fun v : E n => e (expG v) - x₀) :=
    hexpFull_ev_eq.mono fun v hv => by dsimp only; rw [hv]
  have hexp_anal : AnalyticAt ℝ (fun v : E n => e (expFull v) - x₀) 0 :=
    hexpG_anal.congr he_expFull_eq.symm
  have hexp_fderiv : HasFDerivAt (fun v : E n => e (expFull v) - x₀) (ContinuousLinearMap.id ℝ (E n)) 0 :=
    hexpG_fderiv.congr_of_eventuallyEq he_expFull_eq
  -- Analyticity of every 1-parameter subgroup t ↦ expFull (t • v) on all of ℝ
  have hexpFull_contMDiff : ∀ v : E n, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ω (fun t : ℝ => expFull (t • v)) := by
    intro v
    have hAt0 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ω (fun t : ℝ => expFull (t • v)) 0 := by
      have hline : ContDiffAt ℝ ω (fun t : ℝ => t • v) 0 :=
        contDiffAt_id.smul contDiffAt_const
      have hcomp_anal : AnalyticAt ℝ (fun t : ℝ => e (expFull (t • v)) - x₀) 0 :=
        hexp_anal.comp_of_eq hline.analyticAt (by simp)
      have hcomp_e : ContDiffAt ℝ ω (fun t : ℝ => e (expFull (t • v))) 0 := by
        have h1 : ContDiffAt ℝ ω (fun t : ℝ => (e (expFull (t • v)) - x₀) + x₀) 0 :=
          (hcomp_anal.add (analyticAt_const (v := x₀))).contDiffAt
        simpa [sub_add_cancel] using h1
      have hcont0 : ContinuousAt (fun t : ℝ => expFull (t • v)) 0 := by
        have hsmul : ContinuousAt (fun t : ℝ => t • v) 0 := continuousAt_id.smul continuousAt_const
        have h1 : ContinuousAt (fun t : ℝ => expG (t • v)) 0 := by
          have h0 : ContinuousAt expG ((0 : ℝ) • v) := by simpa using hexpG_cont0
          exact ContinuousAt.comp (f := fun t : ℝ => t • v) h0 hsmul
        refine h1.congr ?_
        have hball_pre : (fun t : ℝ => t • v) ⁻¹' Metric.ball (0 : E n) r₂ ∈ 𝓝 (0 : ℝ) :=
          hsmul.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simpa using hr₂_pos))
        filter_upwards [hball_pre] with t ht
        exact (hexpFull_local (t • v) (by simpa [Metric.mem_ball, dist_zero_right] using ht)).symm
      rw [contMDiffAt_iff]
      refine ⟨hcont0, ?_⟩
      have hrange : Set.range 𝓘(ℝ, ℝ) = Set.univ := by simp [modelWithCornersSelf_coe]
      have hself_symm : ((extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).symm : ℝ → ℝ) = id := by
        ext y; simp [extChartAt, chartAt_self_eq]
      have hself_zero : extChartAt 𝓘(ℝ, ℝ) (0 : ℝ) 0 = 0 := by
        simp [extChartAt, chartAt_self_eq]
      rw [hrange, contDiffWithinAt_univ, zero_smul, hexpFull0, extChartAt_coe_eq,
        hself_symm, hself_zero]
      exact hcomp_e
    intro t₀
    have hfun : (fun t : ℝ => expFull (t • v)) =
        fun t => expFull (t₀ • v) * expFull ((t - t₀) • v) := by
      funext t; rw [← hexpFull_add, add_sub_cancel]
    rw [hfun]
    have hshift : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ω (fun t : ℝ => t - t₀) t₀ := by
      rw [contMDiffAt_iff_contDiffAt]
      exact contDiffAt_id.sub contDiffAt_const
    have hcomp1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ω (fun t : ℝ => expFull ((t - t₀) • v)) t₀ :=
      hAt0.comp_of_eq hshift (sub_self t₀)
    exact (contMDiff_mul_left (I := 𝓡 n) (n := ω) (a := expFull (t₀ • v))).contMDiffAt.comp t₀ hcomp1
  have hexp_inj : Set.InjOn expFull (Metric.ball (0 : E n) r₂) := by
    intro u hu v hv heq
    have hu' : ‖u‖ < r₂ := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have hv' : ‖v‖ < r₂ := by simpa [Metric.mem_ball, dist_zero_right] using hv
    rw [hexpFull_local u hu', hexpFull_local v hv'] at heq
    exact hexpG_inj hu hv heq
  have hexp_nhds : expFull '' Metric.ball (0 : E n) (r₂ / 2) ∈ 𝓝 (1 : L) := by
    have heq : expFull '' Metric.ball (0 : E n) (r₂ / 2) = expG '' Metric.ball (0 : E n) (r₂ / 2) := by
      refine Set.image_congr fun u hu => ?_
      have hu' : ‖u‖ < r₂ := by
        have := Metric.mem_ball.mp hu; rw [dist_zero_right] at this; linarith
      exact hexpFull_local u hu'
    rwa [heq]
  exact ⟨expFull, r₂, hr₂_pos, hexpFull0, hexpFull_add, hexpFull_contMDiff,
    hexp_anal, hexp_fderiv, hexp_inj, hexp_nhds⟩

end GlobalExp

-- ============================================================================
-- Section 4: Uniqueness of Continuous 1-Parameter Subgroups via Dyadic Halving
-- ============================================================================

section OneParamUniqueness

variable {n : ℕ} {L : Type} [Group L] [TopologicalSpace L] [T2Space L]

lemma exists_generator_of_continuous_oneParam
    (expFull : E n → L) {r_inj : ℝ} (hr_pos : 0 < r_inj)
    (hexp0 : expFull 0 = 1)
    (hexp_add : ∀ (v : E n) (s t : ℝ), expFull ((s + t) • v) = expFull (s • v) * expFull (t • v))
    (hexp_cont : ∀ v : E n, Continuous (fun t : ℝ => expFull (t • v)))
    (hexp_inj : Set.InjOn expFull (Metric.ball (0 : E n) r_inj))
    (hexp_nhds : expFull '' Metric.ball (0 : E n) (r_inj / 2) ∈ 𝓝 (1 : L))
    (η : ℝ → L) (hη0 : η 0 = 1) (hη_add : ∀ s t : ℝ, η (s + t) = η s * η t)
    (hη_cont : Continuous η) :
    ∃ w : E n, ∀ t : ℝ, η t = expFull (t • w) := by
  have hpre : η ⁻¹' (expFull '' Metric.ball (0 : E n) (r_inj / 2)) ∈ 𝓝 (0 : ℝ) := by
    have h1 : ContinuousAt η 0 := hη_cont.continuousAt
    exact h1.preimage_mem_nhds (by rwa [hη0])
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hpre
  let δ₀ : ℝ := δ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hδ_pos
  have hδ₀_lt : δ₀ < δ := half_lt_self hδ_pos
  have hmem_k : ∀ k : ℕ, ∃ v ∈ Metric.ball (0 : E n) (r_inj / 2), expFull v = η (δ₀ / (2 : ℝ) ^ k) := by
    intro k
    have ht_ball : δ₀ / (2 : ℝ) ^ k ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have h2 : δ₀ / (2 : ℝ) ^ k ≤ δ₀ := div_le_self hδ₀_pos.le h1
      linarith
    exact hδ_sub ht_ball
  choose v hv_ball hv_eq using hmem_k
  have hv_half : ∀ k : ℕ, (2 : ℝ) • v (k + 1) = v k := by
    intro k
    have h2v_ball : (2 : ℝ) • v (k + 1) ∈ Metric.ball (0 : E n) r_inj := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have h1 : ‖v (k + 1)‖ < r_inj / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hv_ball (k + 1)
      linarith
    have hvk_ball : v k ∈ Metric.ball (0 : E n) r_inj :=
      Metric.ball_subset_ball (half_le_self hr_pos.le) (hv_ball k)
    apply hexp_inj h2v_ball hvk_ball
    have hsum : (2 : ℝ) • v (k + 1) = (1 + 1 : ℝ) • v (k + 1) := by norm_num
    rw [hsum, hexp_add, one_smul, hv_eq (k + 1), ← hη_add]
    have hdiv : δ₀ / (2 : ℝ) ^ (k + 1) + δ₀ / (2 : ℝ) ^ (k + 1) = δ₀ / (2 : ℝ) ^ k := by
      rw [pow_succ]; ring
    rw [hdiv, hv_eq k]
  have hv_formula : ∀ k : ℕ, v k = ((2 : ℝ) ^ k)⁻¹ • v 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hv_half k
      rw [ih] at h1
      have h2 := congr_arg (fun x : E n => ((2 : ℝ)⁻¹) • x) h1
      simp only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at h2
      rw [h2, pow_succ', mul_inv]
  let w : E n := δ₀⁻¹ • v 0
  have hdyad_pos : ∀ k : ℕ, η (δ₀ / (2 : ℝ) ^ k) = expFull ((δ₀ / (2 : ℝ) ^ k) • w) := by
    intro k
    rw [← hv_eq k, hv_formula k]
    congr 1
    dsimp only [w]
    rw [smul_smul]
    congr 1
    field_simp [hδ₀_pos.ne']
  -- Extend to integer multiples m * (δ₀ / 2^k)
  have hη_zpow : ∀ (x : ℝ) (m : ℤ), η ((m : ℝ) * x) = (η x) ^ m := by
    intro x m
    have hη_neg : ∀ y, η (-y) = (η y)⁻¹ := fun y => by
      have h := hη_add (-y) y; rw [neg_add_cancel, hη0] at h
      exact eq_inv_of_mul_eq_one_left h.symm
    have hη_nat : ∀ k : ℕ, η ((k : ℝ) * x) = (η x) ^ k := fun k => by
      induction k with
      | zero => simp [hη0]
      | succ k ih => push_cast; rw [add_mul, one_mul, hη_add, ih, pow_succ]
    rcases m with m | m
    · simpa using hη_nat m
    · rw [Int.cast_negSucc, neg_mul, hη_neg, zpow_negSucc]
      congr 1; exact_mod_cast hη_nat (m + 1)
  have hexp_zpow : ∀ (x : ℝ) (m : ℤ), expFull (((m : ℝ) * x) • w) = (expFull (x • w)) ^ m := by
    intro x m
    have hexp_neg : ∀ y : ℝ, expFull ((-y) • w) = (expFull (y • w))⁻¹ := fun y => by
      have h := hexp_add w (-y) y; rw [neg_add_cancel, zero_smul, hexp0] at h
      exact eq_inv_of_mul_eq_one_left h.symm
    have hexp_nat : ∀ k : ℕ, expFull (((k : ℝ) * x) • w) = (expFull (x • w)) ^ k := fun k => by
      induction k with
      | zero => simp [hexp0]
      | succ k ih => push_cast; rw [add_mul, one_mul, hexp_add, ih, pow_succ]
    rcases m with m | m
    · simpa using hexp_nat m
    · rw [Int.cast_negSucc, neg_mul, hexp_neg, zpow_negSucc]
      congr 1; exact_mod_cast hexp_nat (m + 1)
  have hdyad_all : ∀ (k : ℕ) (m : ℤ), η ((m : ℝ) * (δ₀ / (2 : ℝ) ^ k)) =
      expFull (((m : ℝ) * (δ₀ / (2 : ℝ) ^ k)) • w) := by
    intro k m
    rw [hη_zpow, hexp_zpow, hdyad_pos k]
  -- By density of {m * (δ₀ / 2^k)} in ℝ and T2Space L, η t = expFull (t • w) for all t ∈ ℝ
  refine ⟨w, fun t => ?_⟩
  let seq : ℕ → ℝ := fun k => (⌊t * (2 : ℝ) ^ k / δ₀⌋ : ℝ) * (δ₀ / (2 : ℝ) ^ k)
  have hseq_lim : Filter.Tendsto seq Filter.atTop (𝓝 t) := by
    have hlo : ∀ k : ℕ, t - δ₀ / (2 : ℝ) ^ k ≤ seq k := by
      intro k
      have hpos : (0 : ℝ) < δ₀ / (2 : ℝ) ^ k := by positivity
      have hlt := Int.sub_one_lt_floor (t * (2 : ℝ) ^ k / δ₀)
      have hmul := mul_le_mul_of_nonneg_right hlt.le hpos.le
      have hlhs : (t * (2 : ℝ) ^ k / δ₀ - 1) * (δ₀ / (2 : ℝ) ^ k) = t - δ₀ / (2 : ℝ) ^ k := by
        field_simp [hδ₀_pos.ne']
      linarith
    have hhi : ∀ k : ℕ, seq k ≤ t := by
      intro k
      have hpos : (0 : ℝ) < δ₀ / (2 : ℝ) ^ k := by positivity
      have hle := Int.floor_le (t * (2 : ℝ) ^ k / δ₀)
      have hmul := mul_le_mul_of_nonneg_right hle hpos.le
      have hrhs : (t * (2 : ℝ) ^ k / δ₀) * (δ₀ / (2 : ℝ) ^ k) = t := by
        field_simp [hδ₀_pos.ne']
      linarith
    have hzero : Filter.Tendsto (fun k : ℕ => δ₀ / (2 : ℝ) ^ k) Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h2 := tendsto_const_nhds (x := δ₀).mul h1
      rw [mul_zero] at h2
      refine h2.congr fun k => by rw [one_div, inv_pow, div_eq_mul_inv]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlo hhi
    simpa using tendsto_const_nhds.sub hzero
  have h1 : Filter.Tendsto (fun k => η (seq k)) Filter.atTop (𝓝 (η t)) :=
    hη_cont.continuousAt.tendsto.comp hseq_lim
  have h2 : Filter.Tendsto (fun k => expFull ((seq k) • w)) Filter.atTop (𝓝 (expFull (t • w))) :=
    (hexp_cont w).continuousAt.tendsto.comp hseq_lim
  have heq_seq : (fun k => η (seq k)) = fun k => expFull ((seq k) • w) :=
    funext fun k => hdyad_all k ⌊t * (2 : ℝ) ^ k / δ₀⌋
  rw [heq_seq] at h1
  exact tendsto_nhds_unique h1 h2

end OneParamUniqueness

-- ============================================================================
-- Section 5: Coordinates of the Second Kind & Cartan Automatic Analyticity
-- ============================================================================

section CartanAnalyticity

/-- A real-analytic 1-parameter subgroup `t ↦ expFull (t • v)` composed with any coordinate
projection `x ↦ x i` is `ContMDiff (𝓡 n) (𝓡 n) ω`. -/
lemma contMDiff_coord_exp {n : ℕ} {L : Type} [TopologicalSpace L] [ChartedSpace (E n) L]
    (expFull : E n → L)
    (hexp_cd : ∀ v : E n, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ω (fun t : ℝ => expFull (t • v)))
    (i : Fin n) (v : E n) :
    ContMDiff (𝓡 n) (𝓡 n) ω (fun x : E n => expFull ((x i) • v)) := by
  have hproj : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ω (fun x : E n => x i) := by
    rw [contMDiff_iff_contDiff]
    let proj_i : E n →L[ℝ] ℝ := EuclideanSpace.proj i
    exact proj_i.contDiff
  exact (hexp_cd v).comp hproj

/-- Finite product of analytic coordinate 1-parameter curves is analytic. -/
lemma contMDiff_list_prod_exp {n : ℕ} {L : Type} [Group L] [TopologicalSpace L]
    [ChartedSpace (E n) L] [LieGroup (𝓡 n) ω L]
    (expFull : E n → L)
    (hexp_cd : ∀ v : E n, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ω (fun t : ℝ => expFull (t • v)))
    (v : Fin n → E n) (l : List (Fin n)) :
    ContMDiff (𝓡 n) (𝓡 n) ω (fun x : E n => (l.map (fun i => expFull ((x i) • v i))).prod) := by
  induction l with
  | nil =>
    simpa using contMDiff_const (I := 𝓡 n) (I' := 𝓡 n) (n := ω) (c := (1 : L))
  | cons i tl ih =>
    have hmul := (contMDiff_coord_exp expFull hexp_cd i (v i)).mul ih
    simpa [List.map_cons, List.prod_cons, Pi.mul_def] using hmul

/-- Cartan's automatic analyticity: every continuous group endomorphism of an `n`-dimensional
real-analytic Lie group is real-analytic. -/
theorem contMDiff_of_continuous_monoidHom {n : ℕ} {L : Type} [Group L] [TopologicalSpace L]
    [T2Space L] [ChartedSpace (E n) L] [LieGroup (𝓡 n) ω L]
    (α : L →* L) (hα : Continuous α) :
    ContMDiff (𝓡 n) (𝓡 n) ω α := by
  have : ContinuousMul L := continuousMul_of_contMDiffMul (𝓡 n) ω
  let e := chartAt (E n) (1 : L)
  let x₀ := e 1
  let m := localMul (n := n) L
  have h1_src : (1 : L) ∈ e.source := mem_chart_source (E n) (1 : L)
  have he_symm_x₀ : e.symm x₀ = 1 := e.left_inv h1_src
  obtain ⟨_, hfderiv_m0, R, R₁, R₂, _, hR₂_pos, hR₂_le_R₁, hR₁_le,
    hball_tgt, hm_unit, hR₁_props, _, _⟩ := local_mul_props (n := n) (L := L)
  obtain ⟨expFull, r_inj, hr_inj_pos, hexp0, hexp_add, hexp_cd, hexp_anal, hexp_fderiv,
    hexp_inj, hexp_nhds⟩ := exists_global_exp (n := n) (L := L)
  -- Standard basis of E n
  let b : Fin n → E n := fun i => EuclideanSpace.single i (1 : ℝ)
  let proj : Fin n → (E n →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i
  -- For each i : Fin n, α (expFull (t • b i)) is a continuous 1-parameter subgroup,
  -- hence equals expFull (t • w i) for some w i : E n!
  have hw_ex : ∀ i : Fin n, ∃ w : E n, ∀ t : ℝ, α (expFull (t • b i)) = expFull (t • w) := by
    intro i
    refine exists_generator_of_continuous_oneParam expFull hr_inj_pos hexp0 hexp_add
      (fun v => (hexp_cd v).continuous) hexp_inj hexp_nhds
      (fun t => α (expFull (t • b i)))
      (by rw [zero_smul, hexp0, map_one])
      (fun s t => by rw [hexp_add, map_mul])
      (hα.comp (hexp_cd (b i)).continuous)
  choose w hw using hw_ex
  -- Coordinates of the second kind Ψ and its α-image Ψ_α
  let Ψ : E n → L := fun x => ((List.finRange n).map (fun i => expFull ((x i) • b i))).prod
  let Ψ_α : E n → L := fun x => ((List.finRange n).map (fun i => expFull ((x i) • w i))).prod
  have hα_Ψ : ∀ x : E n, α (Ψ x) = Ψ_α x := by
    intro x
    dsimp only [Ψ, Ψ_α]
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => hw i (x i)
  have hΨ_cd : ContMDiff (𝓡 n) (𝓡 n) ω Ψ := contMDiff_list_prod_exp expFull hexp_cd b (List.finRange n)
  have hΨ_α_cd : ContMDiff (𝓡 n) (𝓡 n) ω Ψ_α := contMDiff_list_prod_exp expFull hexp_cd w (List.finRange n)
  have hΨ0 : Ψ 0 = 1 := by
    dsimp only [Ψ]
    have : ∀ l : List (Fin n), (l.map (fun i => expFull (((0 : E n) i) • b i))).prod = 1 := fun l => by
      induction l with
      | nil => rfl
      | cons i tl ih => simp [hexp0]
    exact this (List.finRange n)
  have hΨ_α0 : Ψ_α 0 = 1 := by rw [← hα_Ψ 0, hΨ0, map_one]
  -- Chart representations ψ_loc, ψ_α_loc of Ψ, Ψ_α around 0
  let ψ_loc : E n → E n := fun x => e (Ψ x) - x₀
  let ψ_α_loc : E n → E n := fun x => e (Ψ_α x) - x₀
  have hψ_loc_anal : AnalyticAt ℝ ψ_loc 0 := by
    have h1 := (hΨ_cd.contMDiffAt (x := (0 : E n)))
    rw [contMDiffAt_iff] at h1
    have hrange : Set.range (𝓡 n) = Set.univ := by simp [modelWithCornersSelf_coe]
    have hcd : ContDiffAt ℝ ω (fun x : E n => e (Ψ x)) 0 := by
      have h2 := h1.2
      rw [hrange, contDiffWithinAt_univ, hΨ0, extChartAt_coe_eq,
        extChartAt_self_coe_eq, extChartAt_self_symm_eq] at h2
      exact h2
    exact (hcd.sub contDiffAt_const).analyticAt
  have hψ_α_loc_anal : AnalyticAt ℝ ψ_α_loc 0 := by
    have h1 := (hΨ_α_cd.contMDiffAt (x := (0 : E n)))
    rw [contMDiffAt_iff] at h1
    have hrange : Set.range (𝓡 n) = Set.univ := by simp [modelWithCornersSelf_coe]
    have hcd : ContDiffAt ℝ ω (fun x : E n => e (Ψ_α x)) 0 := by
      have h2 := h1.2
      rw [hrange, contDiffWithinAt_univ, hΨ_α0, extChartAt_coe_eq,
        extChartAt_self_coe_eq, extChartAt_self_symm_eq] at h2
      exact h2
    exact (hcd.sub contDiffAt_const).analyticAt
  -- Compute HasFDerivAt ψ_loc id 0 by induction on lists!
  have hlist_fderiv : ∀ l : List (Fin n),
      let f_l : E n → L := fun x => (l.map (fun i => expFull ((x i) • b i))).prod
      f_l 0 = 1 ∧
      ContinuousAt f_l 0 ∧
      HasFDerivAt (fun x : E n => e (f_l x) - x₀)
        ((l.map (fun i => (proj i).smulRight (b i))).sum) 0 := by
    intro l
    induction l with
    | nil =>
      refine ⟨rfl, continuousAt_const, ?_⟩
      simpa [x₀, e] using hasFDerivAt_const (0 : E n) (0 : E n)
    | cons i tl ih =>
      obtain ⟨htl0, htl_cont, htl_fd⟩ := ih
      let g_i : E n → L := fun x => expFull ((x i) • b i)
      let f_tl : E n → L := fun x => (tl.map (fun j => expFull ((x j) • b j))).prod
      change f_tl 0 = 1 at htl0
      change ContinuousAt f_tl 0 at htl_cont
      change HasFDerivAt (fun x : E n => e (f_tl x) - x₀)
        ((tl.map (fun j => (proj j).smulRight (b j))).sum) 0 at htl_fd
      have hgi0 : g_i 0 = 1 := by simp [g_i, hexp0]
      have hgi_cont : ContinuousAt g_i 0 :=
        ((hexp_cd (b i)).continuous.comp (proj i).continuous).continuousAt
      have hgi_fd : HasFDerivAt (fun x : E n => e (g_i x) - x₀)
          ((proj i).smulRight (b i)) 0 := by
        let lin_i : E n →L[ℝ] E n := (proj i).smulRight (b i)
        have h0 : HasFDerivAt (fun v : E n => e (expFull v) - x₀)
            (ContinuousLinearMap.id ℝ (E n)) (lin_i 0) := by
          simpa using hexp_fderiv
        have hcomp := HasFDerivAt.comp (g := fun v : E n => e (expFull v) - x₀)
          (f := fun x : E n => lin_i x) (0 : E n) h0 (lin_i.hasFDerivAt (x := (0 : E n)))
        have hcomp' : HasFDerivAt (fun x : E n => e (g_i x) - x₀)
            ((ContinuousLinearMap.id ℝ (E n)).comp lin_i) 0 := hcomp
        rwa [ContinuousLinearMap.id_comp] at hcomp'
      -- Near 0, e (g_i x * f_tl x) - x₀ = m (e (g_i x) - x₀, e (f_tl x) - x₀)
      have hev_eq : (fun x : E n => e (g_i x * f_tl x) - x₀) =ᶠ[𝓝 0]
          fun x : E n => m (e (g_i x) - x₀, e (f_tl x) - x₀) := by
        have hopen_e : IsOpen (e.source ∩ e ⁻¹' Metric.ball x₀ R₁) :=
          e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
        have h1_mem : (1 : L) ∈ e.source ∩ e ⁻¹' Metric.ball x₀ R₁ :=
          ⟨h1_src, by simp [x₀, hR₂_pos.trans_le hR₂_le_R₁]⟩
        have hg_nhds : g_i ⁻¹' (e.source ∩ e ⁻¹' Metric.ball x₀ R₁) ∈ 𝓝 (0 : E n) :=
          hgi_cont.preimage_mem_nhds (by rw [hgi0]; exact hopen_e.mem_nhds h1_mem)
        have htl_nhds : f_tl ⁻¹' (e.source ∩ e ⁻¹' Metric.ball x₀ R₁) ∈ 𝓝 (0 : E n) :=
          htl_cont.preimage_mem_nhds (by rw [htl0]; exact hopen_e.mem_nhds h1_mem)
        filter_upwards [hg_nhds, htl_nhds] with x ⟨hg_src, _⟩ ⟨htl_src, _⟩
        dsimp only [m, localMul]
        rw [sub_add_cancel, sub_add_cancel, e.left_inv hg_src, e.left_inv htl_src]
      have hm_fd0 : HasFDerivAt m
          (ContinuousLinearMap.fst ℝ (E n) (E n) + ContinuousLinearMap.snd ℝ (E n) (E n)) (0, 0) := by
        rw [← hfderiv_m0]
        exact (localMul_analytic (n := n) (L := L)).differentiableAt.hasFDerivAt
      have hpair_fd : HasFDerivAt (fun x : E n => (e (g_i x) - x₀, e (f_tl x) - x₀))
          (((proj i).smulRight (b i)).prod
            ((tl.map (fun j => (proj j).smulRight (b j))).sum)) 0 :=
        hgi_fd.prodMk htl_fd
      have hpair0 : (e (g_i 0) - x₀, e (f_tl 0) - x₀) = (0, 0) := by
        simp [hgi0, htl0, x₀, e]
      have hm_fd0' : HasFDerivAt m
          (ContinuousLinearMap.fst ℝ (E n) (E n) + ContinuousLinearMap.snd ℝ (E n) (E n))
          (e (g_i 0) - x₀, e (f_tl 0) - x₀) := by
        rwa [hpair0]
      have hcomp_fd := (hm_fd0'.comp (0 : E n) hpair_fd).congr_of_eventuallyEq hev_eq
      have hderiv_eq : (ContinuousLinearMap.fst ℝ (E n) (E n) + ContinuousLinearMap.snd ℝ (E n) (E n)).comp
          (((proj i).smulRight (b i)).prod ((tl.map (fun j => (proj j).smulRight (b j))).sum)) =
          ((i :: tl).map (fun j => (proj j).smulRight (b j))).sum := by
        refine ContinuousLinearMap.ext fun v => ?_
        simp [List.map_cons, List.sum_cons]
      rw [hderiv_eq] at hcomp_fd
      refine ⟨?_, ?_, ?_⟩
      · change g_i 0 * f_tl 0 = 1
        rw [hgi0, htl0, mul_one]
      · change ContinuousAt (fun x : E n => g_i x * f_tl x) 0
        exact hgi_cont.mul htl_cont
      · exact hcomp_fd
  have hψ_fderiv : HasFDerivAt ψ_loc (ContinuousLinearMap.id ℝ (E n)) 0 := by
    have h := (hlist_fderiv (List.finRange n)).2.2
    convert h using 1
    refine ContinuousLinearMap.ext fun v => ?_
    have happly : ∀ l : List (E n →L[ℝ] E n), (l.sum) v = (l.map (fun f => f v)).sum := fun l => by
      induction l with
      | nil => simp
      | cons f tl ih => simp [ih]
    rw [ContinuousLinearMap.id_apply, happly, List.map_map]
    have hmap : List.map ((fun f : E n →L[ℝ] E n => f v) ∘ fun i => (proj i).smulRight (b i)) (List.finRange n) =
        (List.finRange n).map (fun i : Fin n => (v i) • b i) := by
      refine List.map_congr_left fun i _ => ?_
      simp [proj]
    rw [hmap, ← Fin.sum_univ_def]
    ext j
    simp [b, Pi.single_apply, Finset.sum_apply]
  have hψ_sderiv : HasStrictFDerivAt ψ_loc (ContinuousLinearMap.id ℝ (E n)) 0 := by
    have h := hψ_loc_anal.hasStrictFDerivAt
    rwa [hψ_fderiv.fderiv] at h
  -- Invert ψ_loc analytically via OpenPartialHomeomorph.analyticAt_symm'
  let Φ : OpenPartialHomeomorph (E n) (E n) :=
    hψ_sderiv.toOpenPartialHomeomorph ψ_loc (f' := ContinuousLinearEquiv.refl ℝ (E n))
  have h0_Φ_src : (0 : E n) ∈ Φ.source := hψ_sderiv.mem_toOpenPartialHomeomorph_source
  have hΦ0 : Φ 0 = 0 := by
    change ψ_loc 0 = 0
    simp [ψ_loc, hΨ0, x₀, e]
  have hΦ_anal : AnalyticAt ℝ Φ 0 :=
    hψ_loc_anal.congr (by rfl)
  have hΦ_fderiv : fderiv ℝ Φ 0 = (ContinuousLinearEquiv.refl ℝ (E n) : E n →L[ℝ] E n) := by
    change fderiv ℝ ψ_loc 0 = ContinuousLinearMap.id ℝ (E n)
    exact hψ_fderiv.fderiv
  have hΦ_symm_anal : AnalyticAt ℝ Φ.symm 0 := by
    have h := Φ.analyticAt_symm' (i := ContinuousLinearEquiv.refl ℝ (E n)) h0_Φ_src hΦ_anal hΦ_fderiv
    rwa [hΦ0] at h
  have hΦ_symm0 : Φ.symm 0 = 0 := by
    calc Φ.symm 0 = Φ.symm (Φ 0) := by rw [hΦ0]
      _ = 0 := Φ.left_inv h0_Φ_src
  -- Show e (α (e.symm (y + x₀))) - x₀ = ψ_α_loc (Φ.symm y) for y near 0!
  have hα_local_eq : (fun y : E n => e (α (e.symm (y + x₀))) - x₀) =ᶠ[𝓝 0]
      fun y : E n => ψ_α_loc (Φ.symm y) := by
    have hΦ_tgt_nhds : Φ.target ∈ 𝓝 (0 : E n) := by
      rw [← hΦ0]; exact Φ.open_target.mem_nhds (Φ.map_source h0_Φ_src)
    have hΨ_src_nhds : (fun y : E n => Ψ (Φ.symm y)) ⁻¹' e.source ∈ 𝓝 (0 : E n) := by
      have hcont : ContinuousAt (fun y : E n => Ψ (Φ.symm y)) 0 :=
        hΨ_cd.continuous.continuousAt.comp_of_eq hΦ_symm_anal.continuousAt hΦ_symm0
      exact hcont.preimage_mem_nhds (by rw [hΦ_symm0, hΨ0]; exact e.open_source.mem_nhds h1_src)
    filter_upwards [hΦ_tgt_nhds, hΨ_src_nhds] with y hy_tgt hy_src
    have hΨ_eq : Ψ (Φ.symm y) = e.symm (y + x₀) := by
      have h1 : Φ (Φ.symm y) = y := Φ.right_inv hy_tgt
      have h2 : e (Ψ (Φ.symm y)) - x₀ = y := h1
      have h3 : e (Ψ (Φ.symm y)) = y + x₀ := eq_add_of_sub_eq h2
      rw [← h3, e.left_inv hy_src]
    rw [← hΨ_eq, hα_Ψ]
  have hα_local_anal : AnalyticAt ℝ (fun y : E n => e (α (e.symm (y + x₀))) - x₀) 0 :=
    (hψ_α_loc_anal.comp_of_eq hΦ_symm_anal hΦ_symm0).congr hα_local_eq.symm
  -- Deduce ContMDiffAt (𝓡 n) (𝓡 n) ω α 1
  have hα_at1 : ContMDiffAt (𝓡 n) (𝓡 n) ω α 1 := by
    rw [contMDiffAt_iff]
    refine ⟨hα.continuousAt, ?_⟩
    have hrange : Set.range (𝓡 n) = Set.univ := by simp [modelWithCornersSelf_coe]
    rw [hrange, contDiffWithinAt_univ, map_one, extChartAt_coe_eq, extChartAt_symm_eq]
    have h1 : ContDiffAt ℝ ω (fun y : E n => e (α (e.symm (y + x₀)))) 0 := by
      have h : ContDiffAt ℝ ω (fun y : E n => (e (α (e.symm (y + x₀))) - x₀) + x₀) 0 :=
        (hα_local_anal.add (analyticAt_const (v := x₀))).contDiffAt
      simpa [sub_add_cancel] using h
    have hsub : ContDiffAt ℝ ω (fun z : E n => z - x₀) x₀ :=
      contDiffAt_id.sub contDiffAt_const
    have hcomp : ContDiffAt ℝ ω (fun z : E n => e (α (e.symm z))) x₀ := by
      have h1' : ContDiffAt ℝ ω (fun y : E n => e (α (e.symm (y + x₀)))) (x₀ - x₀) := by
        rwa [sub_self]
      have h2 : ContDiffAt ℝ ω (fun z : E n => e (α (e.symm ((z - x₀) + x₀)))) x₀ :=
        ContDiffAt.comp (g := fun y : E n => e (α (e.symm (y + x₀))))
          (f := fun z : E n => z - x₀) x₀ h1' hsub
      simpa [sub_add_cancel] using h2
    exact hcomp
  -- Translate to every g : L via α x = α g * α (g⁻¹ * x)
  intro g
  have hfun : (α : L → L) = fun x => α g * α (g⁻¹ * x) := by
    funext x; rw [← map_mul, mul_inv_cancel_left]
  rw [hfun]
  have hleft_inv : ContMDiffAt (𝓡 n) (𝓡 n) ω (fun x : L => g⁻¹ * x) g :=
    (contMDiff_mul_left (I := 𝓡 n) (n := ω) (a := g⁻¹)).contMDiffAt
  have hα_at_inv : ContMDiffAt (𝓡 n) (𝓡 n) ω α (g⁻¹ * g) := by
    rwa [inv_mul_cancel]
  exact (contMDiff_mul_left (I := 𝓡 n) (n := ω) (a := α g)).contMDiffAt.comp g
    (hα_at_inv.comp g hleft_inv)

end CartanAnalyticity

end OMA.P_Hilbert5_R2_H3

theorem OMA.solution : OMA.R_Hilbert5_hilbert_fifth_problem_R2.H3 := by
  intro n _ L _ _ _ _ _ _ α hα
  exact OMA.P_Hilbert5_R2_H3.contMDiff_of_continuous_monoidHom α hα
