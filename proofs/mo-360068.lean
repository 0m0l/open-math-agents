import OMAStatements.S_mo_360068

-- Problem: mo-360068
-- Credit: @apullin
--
-- The weighted coordinate tests are inspired by Gasparis,
-- New examples of c₀-saturated Banach spaces, Sections 3 and 5:
-- https://arxiv.org/abs/0809.1808
-- A mass cap makes the norm equivalent to the sup norm. Counting points
-- and averaging clipped block evaluations gives the obstruction.

open Filter Set Topology

namespace OMA.Mo360068

noncomputable section

abbrev C0 := ZeroAtInftyContinuousMap ℕ ℝ

theorem compact_ordinalInterval (α : Ordinal.{0}) : CompactSpace (Set.Iic α) := by
  apply isCompact_iff_compactSpace.mp
  rw [← Icc_bot]
  exact isCompact_Icc

/-- The linear map induced by a uniformly bounded, pointwise continuous family of functionals. -/
def familyEval {K X : Type*} [TopologicalSpace K] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : K → X →L[ℝ] ℝ) (hf : ∀ x, Continuous fun k => f k x)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ k, ‖f k‖ ≤ M) :
    X →L[ℝ] BoundedContinuousFunction K ℝ := by
  let g : X → BoundedContinuousFunction K ℝ := fun x =>
    BoundedContinuousFunction.mkOfBound ⟨fun k => f k x, hf x⟩ (2 * (M * ‖x‖)) <| by
      intro k l
      have hb (t : K) : ‖f t x‖ ≤ M * ‖x‖ :=
        (f t).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right (hbound t) (norm_nonneg x))
      change dist (f k x) (f l x) ≤ 2 * (M * ‖x‖)
      exact (dist_le_norm_add_norm _ _).trans (by linarith [hb k, hb l])
  let T : X →ₗ[ℝ] BoundedContinuousFunction K ℝ :=
    { toFun := g
      map_add' := fun x y => by ext k; exact (f k).map_add x y
      map_smul' := fun r x => by ext k; exact (f k).map_smul r x }
  exact T.mkContinuous M fun x =>
    (BoundedContinuousFunction.norm_le (mul_nonneg hM (norm_nonneg x))).mpr
      fun k => (f k).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg x))

@[simp] theorem familyEval_apply {K X : Type*} [TopologicalSpace K]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (f : K → X →L[ℝ] ℝ)
    (hf : ∀ x, Continuous fun k => f k x) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ k, ‖f k‖ ≤ M)
    (x : X) (k : K) : familyEval f hf M hM hbound x k = f k x := rfl

def spike (n : ℕ) : C0 where
  toFun := Pi.single n (1 : ℝ)
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop n] with i hi
    simp [Pi.single_eq_of_ne hi.ne']

@[simp] theorem spike_apply (n i : ℕ) : spike n i = (Pi.single n (1 : ℝ) : ℕ → ℝ) i := rfl

end

end OMA.Mo360068

open Filter Set Topology MeasureTheory CompactlySupportedContinuousMap
open scoped BigOperators Pointwise CompactlySupported

namespace OMA.Mo360068

noncomputable section

theorem small_convex_average {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    (H : ℕ → C(K, ℝ)) (hH0 : ∀ n t, 0 ≤ H n t) (hH1 : ∀ n t, H n t ≤ 1)
    (hlim : ∀ t, Tendsto (fun n => H n t) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (w : ℕ → ℝ), (∀ n ∈ s, 0 ≤ w n) ∧
      ∑ n ∈ s, w n = 1 ∧ ∀ t, ∑ n ∈ s, w n * H n t < ε := by
  classical
  let A : Set C(K, ℝ) := convexHull ℝ (range H)
  by_contra fail
  have hnorm : ∀ u ∈ A, ε ≤ ‖u‖ := by
    intro u hu
    by_contra hn
    have hu' : u ∈ convexHull ℝ (range H) := hu
    rw [convexHull_range_eq_exists_affineCombination] at hu'
    obtain ⟨s, w, hw, hw1, he⟩ := hu'
    rw [Finset.affineCombination_eq_linear_combination s H w hw1] at he
    apply fail
    refine ⟨s, w, hw, hw1, fun t => ?_⟩
    have h := (ContinuousMap.norm_coe_le_norm u t).trans_lt (lt_of_not_ge hn)
    exact (le_abs_self _).trans_lt (by simpa [← he, Real.norm_eq_abs] using h)
  have hnonneg : ∀ u ∈ A, 0 ≤ u := by
    change convexHull ℝ (range H) ⊆ Ici 0
    apply convexHull_min _ (convex_Ici _)
    rintro _ ⟨n, rfl⟩ t
    exact hH0 n t
  let B : Set C(K, ℝ) := A + Ici 0
  have hB : Convex ℝ B := (convex_convexHull _ _).add (convex_Ici _)
  have hBnorm : ∀ u ∈ B, ε ≤ ‖u‖ := by
    rintro u ⟨v, hv, p, hp, rfl⟩
    apply (hnorm v hv).trans
    apply (ContinuousMap.norm_le v (norm_nonneg _)).mpr
    intro t
    have hp' : 0 ≤ p t := hp t
    have hv' : 0 ≤ v t := hnonneg v hv t
    rw [Real.norm_eq_abs, abs_of_nonneg hv']
    calc
      v t ≤ (v + p) t := by simp [hp']
      _ ≤ ‖v + p‖ := ContinuousMap.apply_le_norm _ _
  have h0 : (0 : C(K, ℝ)) ∉ closure B := by
    intro h
    obtain ⟨u, hu, hdist⟩ := Metric.mem_closure_iff.mp h ε hε
    exact (not_lt_of_ge (hBnorm u hu)) (by simpa [dist_zero_left] using hdist)
  obtain ⟨L, b, hL0, hL⟩ := geometric_hahn_banach_point_closed hB.closure isClosed_closure h0
  have hb : 0 < b := by simpa using hL0
  have hHmem (n : ℕ) : H n ∈ A := subset_convexHull ℝ _ (mem_range_self n)
  have hLB (n : ℕ) : b < L (H n) :=
    hL _ (subset_closure ⟨H n, hHmem n, 0, mem_Ici.mpr le_rfl, add_zero _⟩)
  have hpos : ∀ u : C(K, ℝ), 0 ≤ u → 0 ≤ L u := by
    intro u hu
    by_contra! h
    let r : ℝ := (L (H 0) - b + 1) / (-L u)
    have hr : 0 ≤ r := by
      apply div_nonneg
      · linarith [hLB 0]
      · linarith
    have hmem : H 0 + r • u ∈ B := ⟨H 0, hHmem 0, r • u, smul_nonneg hr hu, rfl⟩
    have hlarge := hL _ (subset_closure hmem)
    rw [map_add, map_smul, smul_eq_mul] at hlarge
    have hcalc : r * L u = -(L (H 0) - b + 1) := by
      dsimp [r]
      field_simp [h.ne]
    linarith
  let J : C_c(K, ℝ) →ₗ[ℝ] C(K, ℝ) :=
    { toFun := fun u => u.toContinuousMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Λ : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ (L.toLinearMap.comp J) fun u hu => hpos (J u) hu
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ := RealRMK.rieszMeasure Λ
  have hrepr (n : ℕ) : (∫ t, H n t ∂μ) = L (H n) :=
    RealRMK.integral_rieszMeasure Λ (continuousMapEquiv (H n))
  have hzero : Tendsto (fun n => ∫ t, H n t ∂μ) atTop (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ))
        (fun _ => 1) (fun n => (H n).continuous.aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall (fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hH0 n t)]
          exact hH1 n t)) (Eventually.of_forall hlim))
  obtain ⟨n, hn⟩ := (hzero.eventually (gt_mem_nhds hb)).exists
  exact (not_lt_of_ge (hLB n).le) (by rwa [hrepr] at hn)

end

end OMA.Mo360068

open Filter Set Topology
open scoped BigOperators

namespace OMA.Mo360068.Block

noncomputable section

def width (m : ℕ) : ℕ := 2 ^ (m + 4)

theorem width_pos (m : ℕ) : 0 < width m := by
  simp [width]

def mass (m j : ℕ) : ℝ := (j : ℝ) / width m

theorem mass_nonneg (m j : ℕ) : 0 ≤ mass m j := by
  unfold mass
  positivity

theorem mass_mono (m : ℕ) : Monotone (mass m) := by
  intro j r h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

@[simp] theorem mass_zero (m : ℕ) : mass m 0 = 0 := by simp [mass]

def delta (n : ℕ) : ℝ := mass n 1

theorem delta_pos (n : ℕ) : 0 < delta n :=
  div_pos (by norm_num) (Nat.cast_pos.mpr (width_pos n))

theorem delta_eq (n : ℕ) : delta n = (1 / 2 : ℝ) ^ (n + 4) := by
  simp [delta, mass, width, Nat.cast_pow]

theorem delta_antitone : Antitone delta := by
  intro n m h
  simp only [delta_eq]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem sum_delta_le (s : Finset ℕ) : ∑ n ∈ s, delta n ≤ 1 / 8 := by
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs : ∑ n ∈ s, (1 / 2 : ℝ) ^ n ≤ 2 := by
    calc
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n :=
        hgeom.sum_le_tsum s (fun n _ => by positivity)
      _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  simp only [delta_eq, pow_add, ← Finset.sum_mul]
  norm_num at *
  linarith

def part (m j : ℕ) : C0 := ∑ i ∈ Finset.Icc 1 j, spike (Nat.pair m i)

def mixed (s : Finset ℕ) (j : ℕ → ℕ) (σ : ℕ → ℝ) : C0 :=
  ∑ m ∈ s, σ m • part m (j m)

def evaluate (n : ℕ) : C0 →L[ℝ] ℝ :=
  ({ toFun := fun x => x n
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : C0 →ₗ[ℝ] ℝ).mkContinuous 1
      (fun x => by rw [one_mul]; exact x.toBCF.norm_coe_le_norm n)

@[simp] theorem evaluate_apply (n : ℕ) (x : C0) : evaluate n x = x n := rfl

theorem norm_evaluate_le (n : ℕ) : ‖evaluate n‖ ≤ 1 :=
  (evaluate n).opNorm_le_bound zero_le_one (by
    intro x
    rw [evaluate_apply, one_mul]
    exact x.toBCF.norm_coe_le_norm n)

theorem part_apply (m j r i : ℕ) :
    part m j (Nat.pair r i) = if r = m ∧ 1 ≤ i ∧ i ≤ j then 1 else 0 := by
  classical
  rw [← evaluate_apply]
  simp only [part, map_sum, evaluate_apply, spike_apply, Pi.single_apply, Nat.pair_eq_pair]
  by_cases h : r = m
  · subst r
    simp [Finset.mem_Icc]
  · simp [h]

theorem mixed_apply (s : Finset ℕ) (j : ℕ → ℕ) (σ : ℕ → ℝ) (r i : ℕ) :
    mixed s j σ (Nat.pair r i) = if r ∈ s ∧ 1 ≤ i ∧ i ≤ j r then σ r else 0 := by
  classical
  rw [← evaluate_apply]
  simp only [mixed, map_sum, map_smul, evaluate_apply, part_apply, smul_eq_mul]
  by_cases hr : r ∈ s
  · rw [Finset.sum_eq_single_of_mem r hr]
    · simp [hr]
    · intro b _ hb
      simp [Ne.symm hb]
  · rw [if_neg fun h => hr h.1]
    apply Finset.sum_eq_zero
    intro b hb
    have h : r ≠ b := fun he => hr (he.symm ▸ hb)
    simp [h]

theorem norm_mixed_le (s : Finset ℕ) (j : ℕ → ℕ) (σ : ℕ → ℝ)
    (hσ : ∀ m, ‖σ m‖ ≤ 1) : ‖mixed s j σ‖ ≤ 1 := by
  apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
  intro i
  change ‖mixed s j σ i‖ ≤ 1
  have h := Nat.pair_unpair i
  rw [← h, mixed_apply]
  split
  · exact hσ _
  · simp

structure Pattern where
  support : Finset ℕ
  cut : ℕ → ℕ
  budget : ∑ m ∈ support, mass m (cut m) ≤ 1

def patternEval (p : Pattern) : C0 →L[ℝ] ℝ :=
  ∑ m ∈ p.support, mass m (p.cut m) • evaluate (Nat.pair m (p.cut m))

theorem patternEval_apply (p : Pattern) (x : C0) :
    patternEval p x = ∑ m ∈ p.support, mass m (p.cut m) * x (Nat.pair m (p.cut m)) := by
  simp [patternEval, smul_eq_mul]

theorem norm_patternEval_le (p : Pattern) : ‖patternEval p‖ ≤ 1 := by
  apply (patternEval p).opNorm_le_bound zero_le_one
  intro x
  rw [patternEval_apply]
  calc
    ‖∑ m ∈ p.support, mass m (p.cut m) * x (Nat.pair m (p.cut m))‖
        ≤ ∑ m ∈ p.support, ‖mass m (p.cut m) * x (Nat.pair m (p.cut m))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ m ∈ p.support, mass m (p.cut m) * ‖x‖ := by
      apply Finset.sum_le_sum
      intro m _
      rw [norm_mul, Real.norm_of_nonneg (mass_nonneg ..)]
      exact mul_le_mul_of_nonneg_left (x.toBCF.norm_coe_le_norm _) (mass_nonneg ..)
    _ ≤ 1 * ‖x‖ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right p.budget (norm_nonneg _)

theorem norm_patternEval_mixed_le (p : Pattern) (s : Finset ℕ) (j : ℕ → ℕ) (σ : ℕ → ℝ)
    (hσ : ∀ m, ‖σ m‖ ≤ 1) :
    ‖patternEval p (mixed s j σ)‖ ≤ ∑ m ∈ s, mass m (j m) := by
  classical
  rw [patternEval_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ p.support, (if m ∈ s then mass m (j m) else 0) := by
      apply Finset.sum_le_sum
      intro m _
      rw [mixed_apply]
      split
      next hm =>
        simp only [if_pos hm.1, norm_mul, Real.norm_of_nonneg (mass_nonneg ..)]
        exact (mul_le_mul_of_nonneg_left (hσ _) (mass_nonneg ..)).trans
          (by simpa only [mul_one] using mass_mono m hm.2.2)
      next hm =>
        simp only [mul_zero, norm_zero]
        split
        · exact mass_nonneg ..
        · rfl
    _ = ∑ m ∈ p.support ∩ s, mass m (j m) := by
      rw [show p.support ∩ s = p.support.filter (· ∈ s) by ext m; simp, Finset.sum_filter]
    _ ≤ ∑ m ∈ s, mass m (j m) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun m _ _ => mass_nonneg ..)

theorem patternEval_mixed_one (s : Finset ℕ) (j : ℕ → ℕ)
    (h : ∑ m ∈ s, mass m (j m) ≤ 1) :
    patternEval ⟨s, j, h⟩ (mixed s j (fun _ => 1)) = ∑ m ∈ s, mass m (j m) := by
  rw [patternEval_apply]
  apply Finset.sum_congr rfl
  intro m hm
  rw [mixed_apply]
  by_cases hj : 1 ≤ j m
  · simp [hm, hj]
  · have hj0 : j m = 0 := by omega
    simp [hj0]

inductive Index
  | coordinate : ℕ → Index
  | pattern : Pattern → Index

local instance : TopologicalSpace Index := ⊥
local instance : DiscreteTopology Index := ⟨rfl⟩

abbrev Ambient := BoundedContinuousFunction Index ℝ

def testing (k : ℝ) : Index → C0 →L[ℝ] ℝ
  | .coordinate n => evaluate n
  | .pattern p => k • patternEval p

theorem norm_testing_le (k : ℝ) (hk : 1 ≤ k) (i : Index) : ‖testing k i‖ ≤ k := by
  have h0 : 0 ≤ k := zero_le_one.trans hk
  cases i with
  | coordinate n => exact (norm_evaluate_le n).trans hk
  | pattern p =>
    change ‖k • patternEval p‖ ≤ k
    calc
      _ ≤ ‖k‖ * ‖patternEval p‖ := (patternEval p).opNorm_smul_le k
      _ ≤ k := by rw [Real.norm_of_nonneg h0]; simpa using mul_le_mul_of_nonneg_left (norm_patternEval_le p) h0

def model (k : ℝ) (hk : 1 ≤ k) : C0 →L[ℝ] Ambient :=
  familyEval (testing k) (fun _ => continuous_of_discreteTopology) k
    (zero_le_one.trans hk) (norm_testing_le k hk)

@[simp] theorem model_apply (k : ℝ) (hk : 1 ≤ k) (x : C0) (i : Index) :
    model k hk x i = testing k i x := rfl

theorem old_norm_le (k : ℝ) (hk : 1 ≤ k) (x : C0) : ‖x‖ ≤ ‖model k hk x‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro n
  exact (model k hk x).norm_coe_le_norm (.coordinate n)

theorem model_antilipschitz (k : ℝ) (hk : 1 ≤ k) : AntilipschitzWith 1 (model k hk) :=
  AddMonoidHomClass.antilipschitz_of_bound (model k hk) (by simpa using old_norm_le k hk)

theorem model_closed (k : ℝ) (hk : 1 ≤ k) : IsClosed (range (model k hk)) :=
  (model_antilipschitz k hk).isClosed_range (model k hk).uniformContinuous

abbrev ModelSpace (k : ℝ) (hk : 1 ≤ k) := (model k hk).range

def modelEquiv (k : ℝ) (hk : 1 ≤ k) : C0 ≃L[ℝ] ModelSpace k hk :=
  (model k hk).equivRange (model_antilipschitz k hk).injective (model_closed k hk)

theorem model_complete (k : ℝ) (hk : 1 ≤ k) : CompleteSpace (ModelSpace k hk) :=
  (model_closed k hk).isComplete.completeSpace_coe

theorem modelEquiv_norm (k : ℝ) (hk : 1 ≤ k) (x : C0) :
    ‖modelEquiv k hk x‖ = ‖model k hk x‖ := rfl

theorem norm_model_mixed_le (k : ℝ) (hk : 1 ≤ k)
    (s : Finset ℕ) (j : ℕ → ℕ) (σ : ℕ → ℝ) (hσ : ∀ m, ‖σ m‖ ≤ 1) :
    ‖modelEquiv k hk (mixed s j σ)‖ ≤ max 1 (k * ∑ m ∈ s, mass m (j m)) := by
  rw [modelEquiv_norm]
  apply (BoundedContinuousFunction.norm_le (zero_le_one.trans (le_max_left _ _))).mpr
  intro i
  rw [model_apply]
  cases i with
  | coordinate n =>
    exact ((mixed s j σ).toBCF.norm_coe_le_norm n).trans
      ((norm_mixed_le s j σ hσ).trans (le_max_left _ _))
  | pattern p =>
    simp only [testing, _root_.smul_apply, smul_eq_mul, norm_mul,
      Real.norm_of_nonneg (zero_le_one.trans hk)]
    exact (mul_le_mul_of_nonneg_left (norm_patternEval_mixed_le p s j σ hσ)
      (zero_le_one.trans hk)).trans (le_max_right _ _)

theorem mass_le_norm_model (k : ℝ) (hk : 1 ≤ k) (s : Finset ℕ) (j : ℕ → ℕ)
    (hj : ∑ m ∈ s, mass m (j m) ≤ 1) :
    k * ∑ m ∈ s, mass m (j m) ≤ ‖modelEquiv k hk (mixed s j (fun _ => 1))‖ := by
  rw [modelEquiv_norm]
  have hn := (model k hk (mixed s j (fun _ => 1))).norm_coe_le_norm
    (.pattern ⟨s, j, hj⟩)
  simpa only [model_apply, testing, _root_.smul_apply, smul_eq_mul,
    patternEval_mixed_one, Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans hk)
      (Finset.sum_nonneg (fun m _ => mass_nonneg ..)))] using hn

end

end OMA.Mo360068.Block

open Filter Set Topology
open scoped BigOperators

namespace OMA.Mo360068.Block

noncomputable section

variable {K : Type*} [TopologicalSpace K]

abbrev FunSpace (K : Type*) [TopologicalSpace K] := BoundedContinuousFunction K ℝ

def value (T : C0 →L[ℝ] FunSpace K) (m j : ℕ) (t : K) : ℝ :=
  ‖T (part m j) t‖

theorem sum_value_le {T : C0 →L[ℝ] FunSpace K} (s : Finset ℕ) (j : ℕ → ℕ)
    (t : K) {A : ℝ} (hupper : ∀ σ : ℕ → ℝ, (∀ m, ‖σ m‖ ≤ 1) →
      ‖T (mixed s j σ)‖ ≤ A) : ∑ m ∈ s, value T m (j m) t ≤ A := by
  let σ (m : ℕ) : ℝ := if 0 ≤ T (part m (j m)) t then 1 else -1
  have hσ (m : ℕ) : ‖σ m‖ ≤ 1 := by
    simp only [σ]
    split <;> simp
  have hs : T (mixed s j σ) t = ∑ m ∈ s, value T m (j m) t := by
    simp only [mixed, map_sum, map_smul, BoundedContinuousFunction.sum_apply,
      BoundedContinuousFunction.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro m _
    unfold σ value
    split
    · simp [Real.norm_eq_abs, abs_of_nonneg (by assumption : 0 ≤ T (part m (j m)) t)]
    · simp [Real.norm_eq_abs, abs_of_neg (lt_of_not_ge (by assumption :
        ¬ 0 ≤ T (part m (j m)) t))]
  rw [← hs]
  exact (BoundedContinuousFunction.apply_le_norm _ _).trans (hupper σ hσ)

def blockEnvelope (T : C0 →L[ℝ] FunSpace K) (m : ℕ) : C(K, ℝ) :=
  ⟨fun t => (Finset.range (width m + 1)).sup' (Finset.nonempty_range_add_one) (fun j => value T m j t),
    Continuous.finset_sup'_apply _ (fun j _ => (T (part m j)).continuous.norm)⟩

theorem value_le_envelope (T : C0 →L[ℝ] FunSpace K) {m j : ℕ} (hj : j ≤ width m)
    (t : K) : value T m j t ≤ blockEnvelope T m t :=
  Finset.le_sup' (f := fun j => value T m j t) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem envelope_nonneg (T : C0 →L[ℝ] FunSpace K) (m : ℕ) (t : K) :
    0 ≤ blockEnvelope T m t :=
  (norm_nonneg _).trans (value_le_envelope T (Nat.zero_le (width m)) t)

theorem tendsto_envelope (T : C0 →L[ℝ] FunSpace K) (t : K) :
    Tendsto (fun m => blockEnvelope T m t) atTop (𝓝 0) := by
  classical
  have he (m : ℕ) : ∃ j : ℕ, blockEnvelope T m t = value T m j t := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := width m))
      (fun j => value T m j t)
    exact ⟨j, hj⟩
  choose j hj using he
  apply Summable.tendsto_atTop_zero
  apply summable_of_sum_range_le (c := ‖T‖) (fun m => envelope_nonneg T m t)
  intro N
  simp_rw [hj]
  apply sum_value_le (Finset.range N) j t
  intro σ hσ
  simpa only [mul_one] using (T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_mixed_le _ _ _ hσ) (norm_nonneg T))

theorem subsequence_small [Countable K] [Nonempty K] (g : ℕ → C(K, ℝ))
    (hg : ∀ t, Tendsto (fun m => g m t) atTop (𝓝 0)) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧
      ∀ t, ∀ᶠ n in atTop, g (θ n) t < delta n / 2 := by
  obtain ⟨e, he⟩ := exists_surjective_nat K
  have hchoose (n B : ℕ) : ∃ m, B ≤ m ∧ ∀ i ∈ Finset.range (n + 1), g m (e i) < delta n / 2 := by
    have hε : 0 < delta n / 2 := half_pos (delta_pos n)
    have hfinite : ∀ᶠ m : ℕ in atTop, ∀ i ∈ Finset.range (n + 1), g m (e i) < delta n / 2 :=
      (Finset.eventually_all _).mpr fun i _ => (hg (e i)).eventually (gt_mem_nhds hε)
    exact ((eventually_ge_atTop B).and hfinite).exists
  choose pick hpBound hpSmall using hchoose
  let θ : ℕ → ℕ := Nat.rec (pick 0 0) (fun n prev => pick (n + 1) (prev + 1))
  have hmono : StrictMono θ := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact hpBound (n + 1) (θ n + 1)
  refine ⟨θ, hmono, fun t => ?_⟩
  obtain ⟨i, rfl⟩ := he t
  filter_upwards [eventually_ge_atTop i] with n hn
  cases n with
  | zero => exact hpSmall 0 0 i (by simp; omega)
  | succ n => exact hpSmall (n + 1) (θ n + 1) i (by simp; omega)

def clip (g : C(K, ℝ)) (d : ℝ) : C(K, ℝ) :=
  ⟨fun t => min 1 (max 0 (2 * g t / d - 1)),
    continuous_const.min (continuous_const.max
      (((continuous_const.mul g.continuous).div_const d).sub continuous_const))⟩

theorem clip_nonneg (g : C(K, ℝ)) (d : ℝ) (t : K) : 0 ≤ clip g d t :=
  le_min zero_le_one (le_max_left _ _)

theorem clip_le_one (g : C(K, ℝ)) (d : ℝ) (t : K) : clip g d t ≤ 1 := min_le_left _ _

theorem clip_eq_zero (g : C(K, ℝ)) {d : ℝ} (hd : 0 < d) (t : K) (h : g t ≤ d / 2) :
    clip g d t = 0 := by
  change min 1 (max 0 (2 * g t / d - 1)) = 0
  have h' : 2 * g t / d ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

theorem clip_eq_one (g : C(K, ℝ)) {d : ℝ} (hd : 0 < d) (t : K) (h : d ≤ g t) :
    clip g d t = 1 := by
  change min 1 (max 0 (2 * g t / d - 1)) = 1
  have h' : 2 ≤ 2 * g t / d := (le_div_iff₀ hd).mpr (by linarith)
  exact min_eq_left ((by linarith : 1 ≤ 2 * g t / d - 1).trans (le_max_right _ _))

theorem floor_mass (m : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    w - delta m ≤ mass m ⌊w * width m⌋₊ ∧ mass m ⌊w * width m⌋₊ ≤ w := by
  have hm : (0 : ℝ) < width m := Nat.cast_pos.mpr (width_pos m)
  have hlo := Nat.lt_floor_add_one (w * width m)
  have hhi := Nat.floor_le (mul_nonneg hw hm.le)
  unfold delta mass
  constructor
  · apply (le_div_iff₀ hm).mpr
    rw [sub_mul, div_mul_cancel₀ _ hm.ne']
    norm_num only [Nat.cast_one]
    exact sub_le_iff_le_add.mpr hlo.le
  · exact (div_le_iff₀ hm).mpr hhi

theorem sum_image_injective (θ : ℕ → ℕ) (hinj : Function.Injective θ) (s : Finset ℕ)
    (r : ℕ → ℝ) : ∑ m ∈ s.image θ, r m = ∑ n ∈ s, r (θ n) :=
  Finset.sum_image fun _ _ _ _ h => hinj h

theorem no_fixed_distortion [T2Space K] [CompactSpace K] [Countable K] [Nonempty K]
    (C : ℝ) (hC : 1 ≤ C) (T : C0 →L[ℝ] FunSpace K)
    (hupper : ∀ (s : Finset ℕ) (j : ℕ → ℕ) (σ : ℕ → ℝ), (∀ m, ‖σ m‖ ≤ 1) →
      ‖T (mixed s j σ)‖ ≤ max (1 / 16) (C * ∑ m ∈ s, mass m (j m)))
    (hlower : ∀ (s : Finset ℕ) (j : ℕ → ℕ), ∑ m ∈ s, mass m (j m) ≤ 1 →
      ∑ m ∈ s, mass m (j m) ≤ ‖T (mixed s j (fun _ => 1))‖) : False := by
  classical
  obtain ⟨θ, hθ, hθsmall⟩ := subsequence_small (blockEnvelope T) (tendsto_envelope T)
  let H (n : ℕ) : C(K, ℝ) := clip (blockEnvelope T (θ n)) (delta n)
  have hlim (t : K) : Tendsto (fun n => H n t) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hθsmall t] with n hn
    exact (clip_eq_zero _ (delta_pos n) _ hn.le).symm
  have hC' : 0 < C := zero_lt_one.trans_le hC
  let ε : ℝ := 1 / (16 * C)
  have hε : 0 < ε := by positivity
  have hmul : C * ε = 1 / 16 := by
    dsimp [ε]
    field_simp
  obtain ⟨s, w, hw, hs, hsmall⟩ :=
    small_convex_average H (fun n => clip_nonneg _ _) (fun n => clip_le_one _ _) hlim hε
  let j (m : ℕ) : ℕ := ⌊w (Function.invFun θ m) * width m⌋₊
  have hj (n : ℕ) : j (θ n) = ⌊w n * width (θ n)⌋₊ := by
    simp only [j, Function.leftInverse_invFun hθ.injective n]
  let r (n : ℕ) : ℝ := mass (θ n) (j (θ n))
  have hr (n : ℕ) (hn : n ∈ s) : w n - delta n ≤ r n ∧ r n ≤ w n := by
    have h := floor_mass (θ n) (hw n hn)
    simp only [r, hj]
    exact ⟨(sub_le_sub_left (delta_antitone hθ.le_apply) _).trans h.1, h.2⟩
  have hjwidth (n : ℕ) (hn : n ∈ s) : j (θ n) ≤ width (θ n) := by
    have h := (hr n hn).2.trans (hs ▸ Finset.single_le_sum hw hn)
    change mass (θ n) (j (θ n)) ≤ 1 at h
    have hp : (0 : ℝ) < width (θ n) := Nat.cast_pos.mpr (width_pos _)
    have hle := (div_le_iff₀ hp).mp h
    exact_mod_cast (by simpa only [one_mul] using hle : (j (θ n) : ℝ) ≤ width (θ n))
  have hmass_le : ∑ n ∈ s, r n ≤ 1 := (Finset.sum_le_sum (fun n hn => (hr n hn).2)).trans_eq hs
  have hmass_big : 7 / 8 ≤ ∑ n ∈ s, r n := by
    have h := Finset.sum_le_sum (fun n hn => (hr n hn).1)
    rw [Finset.sum_sub_distrib, hs] at h
    linarith [sum_delta_le s]
  let S := s.image θ
  have hbudget : ∑ m ∈ S, mass m (j m) ≤ 1 := by
    rw [sum_image_injective θ hθ.injective]
    exact hmass_le
  have hnormbig := hlower S j hbudget
  have hnormbig' : 7 / 8 ≤ ‖T (mixed S j (fun _ => 1))‖ := by
    rw [sum_image_injective θ hθ.injective] at hnormbig
    exact hmass_big.trans hnormbig
  have hpoint (t : K) : ∑ n ∈ s, value T (θ n) (j (θ n)) t ≤ 3 / 16 := by
    let F := s.filter (fun n => delta n ≤ value T (θ n) (j (θ n)) t)
    have hF : F ⊆ s := Finset.filter_subset _ _
    have hH1 (n : ℕ) (hn : n ∈ F) : H n t = 1 := by
      have hn' := Finset.mem_filter.mp hn
      apply clip_eq_one _ (delta_pos n) _
      exact hn'.2.trans (value_le_envelope T (hjwidth n hn'.1) t)
    have hFmass : ∑ n ∈ F, r n ≤ ε := by
      calc
        _ ≤ ∑ n ∈ F, w n := Finset.sum_le_sum (fun n hn => (hr n (hF hn)).2)
        _ = ∑ n ∈ F, w n * H n t := Finset.sum_congr rfl fun n hn => by rw [hH1 n hn, mul_one]
        _ ≤ ∑ n ∈ s, w n * H n t :=
          Finset.sum_le_sum_of_subset_of_nonneg hF
            (fun n hn _ => mul_nonneg (hw n hn) (clip_nonneg _ _ _))
        _ ≤ ε := (hsmall t).le
    have hlarge : ∑ n ∈ F, value T (θ n) (j (θ n)) t ≤ 1 / 16 := by
      rw [← sum_image_injective θ hθ.injective F (fun m => value T m (j m) t)]
      apply sum_value_le (F.image θ) j t
      intro σ hσ
      apply (hupper _ _ _ hσ).trans
      apply max_le le_rfl
      rw [sum_image_injective θ hθ.injective]
      exact (mul_le_mul_of_nonneg_left hFmass hC'.le).trans_eq hmul
    have hother : ∑ n ∈ s \ F, value T (θ n) (j (θ n)) t ≤ 1 / 8 := by
      apply le_trans _ (sum_delta_le (s \ F))
      apply Finset.sum_le_sum
      intro n hn
      have hm := Finset.mem_sdiff.mp hn
      exact le_of_lt (lt_of_not_ge (fun hn' => hm.2 (Finset.mem_filter.mpr ⟨hm.1, hn'⟩)))
    have hsplit := Finset.sum_sdiff hF
      (f := fun n => value T (θ n) (j (θ n)) t)
    linarith
  have hnormsmall : ‖T (mixed S j (fun _ => 1))‖ ≤ 3 / 16 := by
    apply (BoundedContinuousFunction.norm_le (by norm_num)).mpr
    intro t
    simp only [mixed, one_smul, map_sum, BoundedContinuousFunction.sum_apply]
    apply (norm_sum_le _ _).trans
    rw [sum_image_injective θ hθ.injective]
    exact hpoint t
  linarith

end

end OMA.Mo360068.Block

open OMA.S_mo_360068 OMA.Mo360068 OMA.Mo360068.Block Set
open scoped BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360068.main) := by
  intro h
  obtain ⟨C, hC, h⟩ := h
  let k : ℝ := 16 * C
  have hk : 1 ≤ k := by dsimp [k]; linarith
  let : CompleteSpace (ModelSpace k hk) := model_complete k hk
  obtain ⟨α, hα, F, a, ha, hF⟩ := h (ModelSpace k hk) ⟨(modelEquiv k hk).symm⟩
  let : CompactSpace (Set.Iic α) := compact_ordinalInterval α
  let : Nonempty (Set.Iic α) := ⟨⟨α, mem_Iic.mpr le_rfl⟩⟩
  have hak : 0 < a * k := mul_pos ha (zero_lt_one.trans_le hk)
  let T : C0 →L[ℝ] OrdinalFunctions α :=
    (a * k)⁻¹ • F.comp (modelEquiv k hk).toContinuousLinearMap
  have hnorm (x : C0) : ‖T x‖ = ‖F (modelEquiv k hk x)‖ / (a * k) := by
    change ‖(a * k)⁻¹ • F (modelEquiv k hk x)‖ = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hak.le), div_eq_mul_inv, mul_comm]
  apply no_fixed_distortion C hC T
  · intro s j σ hσ
    rw [hnorm, div_le_iff₀ hak]
    have hCa : 0 ≤ C * a := mul_nonneg (zero_le_one.trans hC) ha.le
    have hbound := norm_model_mixed_le k hk s j σ hσ
    let b : ℝ := ∑ m ∈ s, mass m (j m)
    calc
      _ ≤ C * a * ‖modelEquiv k hk (mixed s j σ)‖ := (hF _).2
      _ ≤ C * a * max 1 (k * b) := mul_le_mul_of_nonneg_left hbound hCa
      _ = max (1 / 16) (C * b) * (a * k) := by
        rw [mul_max_of_nonneg _ _ hCa, max_mul_of_nonneg _ _ hak.le]
        congr 1 <;> dsimp [k] <;> ring
  · intro s j hj
    rw [hnorm, le_div_iff₀ hak]
    let b : ℝ := ∑ m ∈ s, mass m (j m)
    calc
      b * (a * k) = a * (k * b) := by ring
      _ ≤ a * ‖modelEquiv k hk (mixed s j (fun _ => 1))‖ :=
        mul_le_mul_of_nonneg_left (mass_le_norm_model k hk s j hj) ha.le
      _ ≤ ‖F (modelEquiv k hk (mixed s j (fun _ => 1)))‖ := (hF _).1
