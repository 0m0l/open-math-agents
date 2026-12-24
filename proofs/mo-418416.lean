import OMAStatements.S_mo_418416
import Mathlib.Analysis.SpecificLimits.Basic

open OMA.S_mo_418416
open MeasureTheory Filter Set Topology

namespace OMA.P_mo_418416

lemma limit_of_bound (a : ℂ) (v : ℕ → ℂ) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (hv : ∀ᶠ n in atTop, dist (v n) a < e n) :
    Tendsto v atTop (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [hv, (tendsto_order.mp he).2 δ hδ] with n hn hn'
  exact hn.trans hn'

lemma cluster_eq {X : Type*} [TopologicalSpace X] {u : ℕ → X} {p : X}
    (hp : MapClusterPt p atTop u) {g : X → ℂ} (hg : Continuous g)
    {a : ℂ} (ha : Tendsto (fun n => g (u n)) atTop (𝓝 a)) : g p = a := by
  have hc := hp.tendsto_comp hg.continuousAt.tendsto
  exact tendsto_nhds_unique' hc
    (tendsto_id.mono_left inf_le_left)
    (tendsto_id.mono_left (inf_le_right.trans ha))

lemma seq_detect {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]
    [CompactSpace K] [CompactSpace L] (f : K → L → ℂ)
    (hx : ∀ y, Continuous fun x => f x y) (hy : ∀ x, Continuous (f x))
    (x : K) (S : Set K) (hs : x ∈ closure S) :
    ∃ u : ℕ → K, (∀ n, u n ∈ S) ∧
      ∀ y, Tendsto (fun n => f (u n) y) atTop (𝓝 (f x y)) := by
  classical
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ep (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have et : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have chooseX (B : Finset L) (n : ℕ) :
      ∃ p ∈ S, ∀ y ∈ B, dist (f p y) (f x y) < e n := by
    have H : ∀ᶠ p in 𝓝 x, ∀ y ∈ B, dist (f p y) (f x y) < e n :=
      B.eventually_all.mpr fun y _ => Metric.continuousAt_iff'.mp (hx y).continuousAt _ (ep n)
    exact ((mem_closure_iff_frequently.mp hs).and_eventually H).exists
  have chooseY (A : Finset K) (n : ℕ) :
      ∃ B : Finset L, ∀ y : L, ∃ z ∈ B, ∀ p ∈ A, dist (f p z) (f p y) < e n := by
    let U (z : L) : Set L := {y | ∀ p ∈ A, dist (f p y) (f p z) < e n}
    have hU (z : L) : U z ∈ 𝓝 z :=
      A.eventually_all.mpr fun p _ => Metric.continuousAt_iff'.mp (hy p).continuousAt _ (ep n)
    obtain ⟨B, hB⟩ := finite_cover_nhds hU
    refine ⟨B, fun y => ?_⟩
    have hh : y ∈ ⋃ z ∈ B, U z := by rw [hB]; trivial
    simp only [mem_iUnion] at hh
    obtain ⟨z, hz, hzy⟩ := hh
    exact ⟨z, hz, fun p hp => by rw [dist_comm]; exact hzy p hp⟩
  choose X hXS hXB using chooseX
  choose Y hY using chooseY
  let s : ℕ → Finset K × Finset L := Nat.rec ({x}, ∅)
    (fun n t => (insert (X t.2 n) t.1, t.2 ∪ Y t.1 n))
  let u (n : ℕ) := X (s n).2 n
  have hstep (n : ℕ) :
      s (n+1) = (insert (u n) (s n).1, (s n).2 ∪ Y (s n).1 n) := rfl
  have hA : Monotone (fun n => (s n).1) := monotone_nat_of_le_succ fun n => by
    rw [hstep]; exact Finset.subset_insert _ _
  have hB : Monotone (fun n => (s n).2) := monotone_nat_of_le_succ fun n => by
    rw [hstep]; exact Finset.subset_union_left
  have huA (n : ℕ) : u n ∈ (s (n+1)).1 := by rw [hstep]; simp
  have hxA (n : ℕ) : x ∈ (s n).1 := hA (Nat.zero_le n) (by change x ∈ ({x} : Finset K); simp)
  have hYB (n : ℕ) : Y (s n).1 n ⊆ (s (n+1)).2 := by
    rw [hstep]; exact Finset.subset_union_right
  have hc (p : K) (hp : MapClusterPt p atTop u) (y : L) : f p y = f x y := by
    have hsample (n : ℕ) (z : L) (hz : z ∈ Y (s n).1 n) : f p z = f x z := by
      apply cluster_eq hp (hx z)
      apply limit_of_bound _ _ e et
      filter_upwards [eventually_ge_atTop (n+1)] with m hm
      exact hXB (s m).2 m z (hB hm (hYB n hz))
    choose v hv hv' using fun n => hY (s n).1 n y
    obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace (map v atTop)
    have hz' : MapClusterPt z atTop v := hz
    have hxy : f x z = f x y := by
      apply cluster_eq hz' (hy x)
      exact limit_of_bound _ _ e et (Eventually.of_forall fun n => hv' n x (hxA n))
    have huy (i : ℕ) : f (u i) z = f (u i) y := by
      apply cluster_eq hz' (hy (u i))
      apply limit_of_bound _ _ e et
      filter_upwards [eventually_ge_atTop (i+1)] with n hn
      exact hv' n (u i) (hA hn (huA i))
    have hpz : f p z = f p y :=
      (isClosed_eq (hx z) (hx y)).mem_of_mapClusterPt hp (Eventually.of_forall huy)
    have hpx : f p z = f x z :=
      (isClosed_eq (hy p) (hy x)).mem_of_mapClusterPt hz'
        (Eventually.of_forall fun n => hsample n (v n) (hv n))
    exact hpz.symm.trans (hpx.trans hxy)
  refine ⟨u, fun n => hXS _ _, fun y => Metric.tendsto_nhds.mpr fun δ hδ => ?_⟩
  by_contra h
  have hf : ∃ᶠ n in atTop, u n ∈ {p : K | δ ≤ dist (f p y) (f x y)} := by
    simpa only [mem_setOf_eq, not_lt] using not_eventually.mp h
  obtain ⟨p, hp, hp'⟩ := (isClosed_le continuous_const
    ((hx y).dist continuous_const)).isCompact.exists_mapClusterPt_of_frequently hf
  change δ ≤ dist (f p y) (f x y) at hp
  rw [hc p hp' y, dist_self] at hp
  linarith

lemma integral_cont {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]
    [CompactSpace K] [CompactSpace L] [MeasurableSpace L] [BorelSpace L]
    (f : K → L → ℂ) (C : ℝ) (hb : ∀ x y, ‖f x y‖ ≤ C)
    (hx : ∀ y, Continuous fun x => f x y) (hy : ∀ x, Continuous (f x))
    (μ : Measure L) [IsFiniteMeasure μ] :
    Continuous fun x => ∫ y, f x y ∂μ := by
  let g (x : K) := ∫ y, f x y ∂μ
  change Continuous g
  refine Metric.continuous_iff'.mpr fun x δ hδ => ?_
  by_contra h
  have hs : x ∈ closure {p : K | δ ≤ dist (g p) (g x)} := by
    apply mem_closure_iff_frequently.mpr
    simpa only [mem_setOf_eq, not_lt] using not_eventually.mp h
  obtain ⟨u, hu, hlim⟩ := seq_detect f hx hy x _ hs
  have ht : Tendsto (fun n => g (u n)) atTop (𝓝 (g x)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hy (u n)).aestronglyMeasurable) (integrable_const C)
      (fun n => Eventually.of_forall (hb (u n))) (Eventually.of_forall hlim)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp ht δ hδ).exists
  exact (not_lt_of_ge (hu n)) hn

end OMA.P_mo_418416

open OMA.P_mo_418416

theorem OMA.solution : type_of% @OMA.S_mo_418416.main := by
  intro K L _ _ _ _ _ _ _ _ f μ C hb hx hy
  unfold complexIntegral signedIntegral
  exact ((integral_cont f C hb hx hy _).sub (integral_cont f C hb hx hy _)).add
    (continuous_const.mul ((integral_cont f C hb hx hy _).sub (integral_cont f C hb hx hy _)))
