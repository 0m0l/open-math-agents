import OMAStatements.S_mo_257697

-- Credit: @bigdegenenergy
namespace OMA.R_mo_257697_R1

open OMA.S_mo_257697
open Filter Topology

-- Homothetic shrinkers have a quantitative diameter collapse, without a prior bound.
def H1 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X]
    (A : Atlas n X) (T : ℝ) (g : ℝ → X → Coefficients n),
    SmoothAtlas A → 0 < T →
    (∀ t ∈ Set.Ico 0 T, ∀ a u, u ∈ (A a).target →
      g t a u = (1 - t / T) • g 0 a u) →
    ∀ (Y : ℝ → Type) [∀ t, MetricSpace (Y t)] [∀ t, CompactSpace (Y t)],
    (∀ t ∈ Set.Ico 0 T, IntrinsicDistance A (g t) (Y t)) →
    ∀ t ∈ Set.Ico 0 T, Metric.diam (Set.univ : Set (Y t)) ≤
      4 * Real.sqrt (1 - t / T) * Metric.diam (Set.univ : Set (Y 0))

-- The open remainder consists of finite-maximal flows without the common scaling law.
def H2 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (A : Atlas n X) (T : ℝ) (g : ℝ → X → Coefficients n),
    SmoothAtlas A → 0 < T → MaximalAt A T g →
    (¬ ∀ t ∈ Set.Ico 0 T, ∀ a u, u ∈ (A a).target →
      g t a u = (1 - t / T) • g 0 a u) →
    ∀ (Y : ℝ → Type) [∀ t, MetricSpace (Y t)] [∀ t, CompactSpace (Y t)] [∀ t, Nonempty (Y t)],
    (∀ t ∈ Set.Ico 0 T, IntrinsicDistance A (g t) (Y t)) →
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z) (_ : Nonempty Z),
      Tendsto (fun t => GromovHausdorff.ghDist (Y t) Z) (𝓝[<] T) (𝓝 0)

lemma gh_point_le_diam (V : Type) [MetricSpace V] [CompactSpace V] [Nonempty V] :
    GromovHausdorff.ghDist V Unit ≤ Metric.diam (Set.univ : Set V) := by
  classical
  let p : V := Classical.choice inferInstance
  let f : Unit → V := fun _ => p
  have hf : Isometry f := by
    intro a b
    cases a
    cases b
    simp
  apply (GromovHausdorff.ghDist_le_hausdorffDist (isometry_id (α := V)) hf).trans
  rw [Set.range_id]
  apply Metric.hausdorffDist_le_of_mem_dist
  · exact Metric.diam_nonneg
  · intro x hx
    exact ⟨p, ⟨(), rfl⟩, Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x) (Set.mem_univ p)⟩
  · intro x hx
    exact ⟨x, Set.mem_univ x, by simpa using (Metric.diam_nonneg (s := (Set.univ : Set V)))⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_257697.main := by
  intro h1 h2
  have allFlows : LimitQuestion false := by
    intro n X _ _ _ _ A T g hA hT hmax Y _ _ _ hY _
    by_cases hs : ∀ t ∈ Set.Ico 0 T, ∀ a u, u ∈ (A a).target →
        g t a u = (1 - t / T) • g 0 a u
    · have hd := h1 n X A T g hA hT hs Y hY
      refine ⟨Unit, inferInstance, inferInstance, inferInstance, ?_⟩
      have hcont : Continuous (fun t : ℝ =>
          4 * Real.sqrt (1 - t / T) * Metric.diam (Set.univ : Set (Y 0))) := by
        fun_prop
      have hlim : Tendsto (fun t : ℝ =>
          4 * Real.sqrt (1 - t / T) * Metric.diam (Set.univ : Set (Y 0))) (𝓝[<] T) (𝓝 0) := by
        simpa only [div_self (ne_of_gt hT), sub_self, Real.sqrt_zero, mul_zero, zero_mul] using
          (hcont.continuousAt (x := T)).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Iio T))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun t => by
          change 0 ≤ GromovHausdorff.ghDist (Y t) Unit
          unfold GromovHausdorff.ghDist
          exact dist_nonneg) ?_
      have hev : ∀ᶠ t in 𝓝[<] T, t ∈ Set.Ico 0 T := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT),
          self_mem_nhdsWithin (s := Set.Iio T)] with t ht ht'
        exact ⟨le_of_lt ht, ht'⟩
      filter_upwards [hev] with t ht
      exact (gh_point_le_diam (Y t)).trans (hd t ht)
    · exact h2 n X A T g hA hT hmax hs Y hY
  refine ⟨allFlows, ?_⟩
  intro n X _ _ _ _ A T g hA hT hm Y _ _ _ hY _
  exact allFlows n X A T g hA hT hm Y hY (by simp)

-- A bound valid on all sufficiently short pairs propagates by exact bisection.
private lemma midpoint_extend {V W : Type} [MetricSpace V] [MetricSpace W]
    (f : V → W) (C δ : ℝ) (hδ : 0 < δ)
    (hm : ∀ x y : V, ∃ z : V, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2)
    (hl : ∀ x y : V, dist x y < δ → dist (f x) (f y) ≤ C * dist x y) :
    ∀ x y : V, dist (f x) (f y) ≤ C * dist x y := by
  have step : ∀ k : ℕ, ∀ x y : V, dist x y < δ * 2 ^ k →
      dist (f x) (f y) ≤ C * dist x y := by
    intro k
    induction k with
    | zero => simpa using hl
    | succ k ih =>
      intro x y hxy
      obtain ⟨z, hxz, hzy⟩ := hm x y
      have hh : dist x y / 2 < δ * 2 ^ k := by
        rw [pow_succ, ← mul_assoc] at hxy
        linarith
      calc
        dist (f x) (f y) ≤ dist (f x) (f z) + dist (f z) (f y) := dist_triangle ..
        _ ≤ C * dist x z + C * dist z y := add_le_add
          (ih x z (hxz ▸ hh)) (ih z y (hzy ▸ hh))
        _ = C * dist x y := by rw [hxz, hzy]; ring
  intro x y
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (dist x y / δ) (by norm_num : (1 : ℝ) < 2)
  exact step k x y (by simpa [mul_comm] using (div_lt_iff₀ hδ).mp hk)

-- The local chart comparisons use the same chart and center at both times.
theorem homothetic_diameter : H1 := by
  classical
  intro n X _ A T g hA hT hs Y _ _ hY t ht
  obtain ⟨hm, F, hF⟩ := hY 0 ⟨le_rfl, hT⟩
  obtain ⟨_, G, hG⟩ := hY t ht
  let c : ℝ := 1 - t / T
  have hc : 0 ≤ c := sub_nonneg.mpr ((div_le_iff₀ hT).2 (by simpa using ht.2.le))
  have hlocal (x : Y 0) : ∃ U : Set (Y 0), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U,
        dist (G (F.symm y)) (G (F.symm z)) ≤ 4 * Real.sqrt c * dist y z := by
    let a := F.symm x
    have ha := hA.1 a
    obtain ⟨U, hU, hUa, _, hcompU⟩ := hF a a ha 1 one_pos
    obtain ⟨V, hV, hVa, _, hcompV⟩ := hG a a ha 1 one_pos
    refine ⟨F.symm ⁻¹' (U ∩ V), (hU.inter hV).preimage F.symm.continuous,
      ⟨hUa, hVa⟩, ?_⟩
    intro y hy z hz
    have hy' : F.symm y ∈ U ∩ V := hy
    have hz' : F.symm z ∈ U ∩ V := hz
    have h0 := (hcompU _ hy'.1 _ hz'.1).2
    have ht' := (hcompV _ hy'.2 _ hz'.2).1
    let v := A a (F.symm y) - A a (F.symm z)
    have hn : normAt (g t a) (A a a) v = Real.sqrt c * normAt (g 0 a) (A a a) v := by
      have he : g t a (A a a) = c • g 0 a (A a a) := hs t ht a _ ((A a).map_source ha)
      rw [normAt, normAt, ← Real.sqrt_mul hc]
      simp only [he, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    change normAt (g 0 a) (A a a) v ≤ _ at h0
    change _ ≤ (1 + (1 : ℝ)) * normAt (g t a) (A a a) v at ht'
    rw [F.apply_symm_apply, F.apply_symm_apply] at h0
    rw [hn] at ht'
    calc
      _ ≤ (1 + (1 : ℝ)) * (Real.sqrt c * normAt (g 0 a) (A a a) v) := ht'
      _ ≤ (1 + (1 : ℝ)) * (Real.sqrt c * ((1 + (1 : ℝ)) * dist y z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg c)) (by norm_num)
      _ = _ := by ring
  choose U hU hUx hbound using hlocal
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU (by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, hUx x⟩)
  have hglobal := midpoint_extend (fun x => G (F.symm x)) (4 * Real.sqrt c) δ hδ hm (by
    intro x y hxy
    obtain ⟨i, hi⟩ := hball x (Set.mem_univ x)
    exact hbound i x (hi (Metric.mem_ball_self hδ)) y (hi (by
      rw [Metric.mem_ball, dist_comm]
      exact hxy)))
  refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
  intro x _ y _
  obtain ⟨x', rfl⟩ := (G.surjective.comp F.symm.surjective) x
  obtain ⟨y', rfl⟩ := (G.surjective.comp F.symm.surjective) y
  exact (hglobal x' y').trans (mul_le_mul_of_nonneg_left
    (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x') (Set.mem_univ y'))
    (by positivity))

end OMA.R_mo_257697_R1
