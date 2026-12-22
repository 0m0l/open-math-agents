import OMAStatements.S_mo_418416
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

open Filter MeasureTheory Set
open scoped Topology

namespace OMA.S_mo_418416

private theorem finiteSamples {K L : Type*} [TopologicalSpace L] [CompactSpace L]
    (f : K → L → ℂ) (hL : ∀ x, Continuous (f x)) (X : Finset K) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y : Finset L, ∀ y : L, ∃ z ∈ Y, ∀ x ∈ X, dist (f x z) (f x y) < ε := by
  classical
  let U (z : L) : Set L := {y | ∀ x ∈ X, dist (f x z) (f x y) < ε}
  have hU (z : L) : IsOpen (U z) := by
    change IsOpen {y | ∀ x ∈ X, dist (f x z) (f x y) < ε}
    induction X using Finset.induction_on with
    | empty => simp
    | @insert x X hx ih =>
      simpa only [Finset.forall_mem_insert, Set.ofPred_and] using
        (isOpen_lt (continuous_const.dist (hL x)) continuous_const).inter ih
  obtain ⟨Y, hY⟩ := isCompact_univ.elim_finite_subcover U hU (by
    intro y _
    exact mem_iUnion.2 ⟨y, fun _ _ => by simpa using hε⟩)
  refine ⟨Y, fun y => ?_⟩
  obtain ⟨z, hz⟩ := mem_iUnion.mp (hY (mem_univ y))
  obtain ⟨hzY, hzy⟩ := mem_iUnion.mp hz
  exact ⟨z, hzY, hzy⟩

private theorem clusterInClosed {X : Type*} [TopologicalSpace X] {u : ℕ → X}
    {x : X} {S : Set X} (hx : MapClusterPt x atTop u) (hS : IsClosed S)
    (he : ∀ᶠ n in atTop, u n ∈ S) : x ∈ S := by
  have hc := clusterPt_iff_forall_mem_closure.mp hx.clusterPt S (show S ∈ map u atTop from he)
  simpa only [hS.closure_eq] using hc

private theorem clusterValue {X : Type*} [TopologicalSpace X] {u : ℕ → X}
    {x : X} {a : ℂ} {g : X → ℂ} (hx : MapClusterPt x atTop u) (hg : Continuous g)
    (ha : Tendsto (fun n => g (u n)) atTop (𝓝 a)) : g x = a := by
  let F := 𝓝 (g x) ⊓ map (fun n => g (u n)) atTop
  have : NeBot F := hx.continuousAt_comp hg.continuousAt
  exact tendsto_nhds_unique (tendsto_id.mono_left (show F ≤ 𝓝 (g x) from inf_le_left))
    (tendsto_id.mono_left (show F ≤ 𝓝 a from inf_le_right.trans ha))

/-- A sequence from a frequently visited set approximates the desired section pointwise. -/
private theorem selectSequence {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]
    [CompactSpace K] [CompactSpace L]
    (f : K → L → ℂ) (hK : ∀ y, Continuous fun x => f x y) (hL : ∀ x, Continuous (f x))
    (x₀ : K) (S : Set K) (hS : ∃ᶠ x in 𝓝 x₀, x ∈ S) :
    ∃ u : ℕ → K, (∀ n, u n ∈ S) ∧ ∀ y, Tendsto (fun n => f (u n) y) atTop (𝓝 (f x₀ y)) := by
  classical
  let ε (n : ℕ) : ℝ := (1 / 2) ^ n
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have he : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsmall {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop, ε n < r := by
    filter_upwards [Metric.tendsto_nhds.mp he r hr] with n hn
    simpa [Real.dist_eq, abs_of_pos (hε n)] using hn
  have chooseParameter (Y : Finset L) (n : ℕ) :
      ∃ x ∈ S, ∀ y ∈ Y, dist (f x y) (f x₀ y) < ε n := by
    have hh : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ Y, dist (f x y) (f x₀ y) < ε n := by
      induction Y using Finset.induction_on with
      | empty => simp
      | @insert y Y hy ih =>
        have h₁ : ∀ᶠ x in 𝓝 x₀, dist (f x y) (f x₀ y) < ε n :=
          Metric.tendsto_nhds.mp (hK y).continuousAt.tendsto (ε n) (hε n)
        filter_upwards [h₁, ih] with x hx hxY
        rw [Finset.forall_mem_insert]
        exact ⟨hx, hxY⟩
    exact (hS.and_eventually hh).exists
  let stepSamples (X : Finset K) (n : ℕ) := (finiteSamples f hL X (ε n) (hε n)).choose
  let stepParameter (Y : Finset L) (n : ℕ) := (chooseParameter Y n).choose
  let stages : ℕ → Finset K × Finset L := Nat.rec ({x₀}, ∅) fun n stage =>
    let Y := stage.2 ∪ stepSamples stage.1 n
    (insert (stepParameter Y n) stage.1, Y)
  let X (n : ℕ) := (stages n).1
  let Y (n : ℕ) := (stages n).2
  let u (n : ℕ) := stepParameter (Y (n + 1)) n
  have hXsucc (n : ℕ) : X (n + 1) = insert (u n) (X n) := rfl
  have hYsucc (n : ℕ) : Y (n + 1) = Y n ∪ stepSamples (X n) n := rfl
  have hXm : Monotone X := monotone_nat_of_le_succ fun n => by
    rw [hXsucc]
    exact Finset.subset_insert _ _
  have hYm : Monotone Y := monotone_nat_of_le_succ fun n => by
    rw [hYsucc]
    exact Finset.subset_union_left
  have hx₀ (n : ℕ) : x₀ ∈ X n := hXm (Nat.zero_le n) (by simp [X, stages])
  have hu (i : ℕ) : u i ∈ X (i + 1) := by simp [hXsucc]
  have huS (n : ℕ) : u n ∈ S := (chooseParameter (Y (n + 1)) n).choose_spec.1
  have huY (n : ℕ) (z : L) (hz : z ∈ Y (n + 1)) : dist (f (u n) z) (f x₀ z) < ε n :=
    (chooseParameter (Y (n + 1)) n).choose_spec.2 z hz
  have onSamples {z : L} {m : ℕ} (hz : z ∈ Y (m + 1)) :
      Tendsto (fun n => f (u n) z) atTop (𝓝 (f x₀ z)) := by
    refine Metric.tendsto_nhds.mpr fun r hr => ?_
    filter_upwards [eventually_ge_atTop m, hsmall hr] with n hmn hn
    exact (huY n z (hYm (Nat.succ_le_succ hmn) hz)).trans hn
  have clusterAgrees {a : K} (ha : MapClusterPt a atTop u) (y : L) : f a y = f x₀ y := by
    -- Follow the finite samples approximating this fixed point of L.
    have hsample (n : ℕ) : ∃ z ∈ Y (n + 1), ∀ x ∈ X n, dist (f x z) (f x y) < ε n := by
      obtain ⟨z, hz, hdist⟩ := (finiteSamples f hL (X n) (ε n) (hε n)).choose_spec y
      exact ⟨z, by rw [hYsucc]; exact Finset.mem_union_right _ hz, hdist⟩
    let v (n : ℕ) := (hsample n).choose
    have hvY (n : ℕ) : v n ∈ Y (n + 1) := (hsample n).choose_spec.1
    have hdist (n : ℕ) (x : K) (hx : x ∈ X n) : dist (f x (v n)) (f x y) < ε n :=
      (hsample n).choose_spec.2 x hx
    obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace (map v atTop)
    have hz' : MapClusterPt z atTop v := hz
    have sameOnParameters {x : K} {m : ℕ} (hx : x ∈ X m) : f x z = f x y := by
      apply clusterValue hz' (hL x)
      refine Metric.tendsto_nhds.mpr fun r hr => ?_
      filter_upwards [eventually_ge_atTop m, hsmall hr] with n hmn hn
      exact (hdist n x (hXm hmn hx)).trans hn
    have h₁ : f a z = f a y :=
      clusterInClosed (S := {x : K | f x z = f x y}) ha
        (isClosed_eq (hK z) (hK y)) (Eventually.of_forall fun i =>
        sameOnParameters (m := i + 1) (hu i))
    have h₂ : f a z = f x₀ z :=
      clusterInClosed (S := {w : L | f a w = f x₀ w}) hz'
        (isClosed_eq (hL a) (hL x₀)) (Eventually.of_forall fun n =>
          show f a (v n) = f x₀ (v n) from
            clusterValue (g := fun x : K => f x (v n)) ha (hK (v n)) (onSamples (hvY n)))
    exact h₁.symm.trans (h₂.trans (sameOnParameters (m := 0) (hx₀ 0)))
  refine ⟨u, huS, fun y => Metric.tendsto_nhds.mpr fun r hr => ?_⟩
  by_contra hn
  have hfreq : ∃ᶠ n in atTop, r ≤ dist (f (u n) y) (f x₀ y) := by
    simpa only [Filter.Frequently, not_le] using hn
  let A : Set K := {a | r ≤ dist (f a y) (f x₀ y)}
  have hA : IsClosed A := isClosed_le continuous_const ((hK y).dist continuous_const)
  obtain ⟨a, haA, ha⟩ := hA.isCompact.exists_mapClusterPt_of_frequently hfreq
  have hle : r ≤ dist (f a y) (f x₀ y) := haA
  rw [clusterAgrees ha y, dist_self] at hle
  exact (not_le_of_gt hr) hle

private theorem continuousPositiveIntegral {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]
    [CompactSpace K] [CompactSpace L] [MeasurableSpace L] [BorelSpace L]
    (f : K → L → ℂ) (μ : Measure L) [IsFiniteMeasure μ] (C : ℝ)
    (hC : ∀ x y, ‖f x y‖ ≤ C)
    (hK : ∀ y, Continuous fun x => f x y) (hL : ∀ x, Continuous (f x)) :
    Continuous fun x => ∫ y, f x y ∂μ := by
  let F (x : K) := ∫ y, f x y ∂μ
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  change Tendsto F (𝓝 x₀) (𝓝 (F x₀))
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  by_contra hn
  have hfreq : ∃ᶠ x in 𝓝 x₀, x ∈ {x | r ≤ dist (F x) (F x₀)} := by
    simpa only [Filter.Frequently, mem_ofPred_eq, not_le] using hn
  obtain ⟨u, hu, hpointwise⟩ := selectSequence f hK hL x₀ _ hfreq
  have hInt : Tendsto (fun n => F (u n)) atTop (𝓝 (F x₀)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hL (u n)).aestronglyMeasurable) (integrable_const C)
      (fun n => Eventually.of_forall (hC (u n))) (Eventually.of_forall hpointwise)
  have hevent := Metric.tendsto_nhds.mp hInt r hr
  obtain ⟨n, hn⟩ := hevent.exists
  exact (not_le_of_gt hn) (hu n)

end OMA.S_mo_418416

open OMA.S_mo_418416 in
/-- Continuity follows from finite samples and the dominated convergence theorem. -/
theorem OMA.solution : type_of% @OMA.S_mo_418416.main := by
  intro K L _ _ _ _ _ _ _ _ f μ C hC hK hL
  unfold complexIntegral signedIntegral
  have hp (ν : Measure L) [IsFiniteMeasure ν] : Continuous fun x => ∫ y, f x y ∂ν :=
    continuousPositiveIntegral f ν C hC hK hL
  exact ((hp _).sub (hp _)).add (continuous_const.mul ((hp _).sub (hp _)))
