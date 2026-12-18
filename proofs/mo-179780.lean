import OMAStatements.S_mo_179780

open Filter Set
open scoped OnePoint Topology

-- Compact subsets meet finitely many slices, and finite unions of slices are compact.
private theorem eventually_coclosedCompact_sigma_iff {X : ℕ → Type*}
    [∀ n, TopologicalSpace (X n)] [∀ n, CompactSpace (X n)] [∀ n, T2Space (X n)]
    {p : (Σ n, X n) → Prop} :
    (∀ᶠ z in coclosedCompact (Σ n, X n), p z) ↔
      ∃ N : ℕ, ∀ n ≥ N, ∀ x : X n, p ⟨n, x⟩ := by
  rw [hasBasis_coclosedCompact.eventually_iff]
  constructor
  · rintro ⟨K, ⟨_, hK⟩, h⟩
    have hfst : Continuous (Sigma.fst : (Σ n, X n) → ℕ) :=
      continuous_sigma fun _ => continuous_const
    have hfinite : (Sigma.fst '' K).Finite := isCompact_iff_finite.mp (hK.image hfst)
    obtain ⟨M, hM⟩ := hfinite.bddAbove
    refine ⟨M + 1, fun n hn x => h (x := ⟨n, x⟩) ?_⟩
    intro hx
    have hnM : n ≤ M := hM (mem_image_of_mem Sigma.fst hx)
    exact Nat.not_succ_le_self M (hn.trans hnM)
  · rintro ⟨N, h⟩
    let K : Set (Σ n, X n) := (Iio N).sigma (fun _ => univ)
    have hK : IsCompact K := Set.isCompact_sigma (Iio N).toFinite fun _ _ => isCompact_univ
    refine ⟨K, ⟨hK.isClosed, hK⟩, ?_⟩
    rintro ⟨n, x⟩ hx
    exact h n (by simpa [K, not_lt] using hx) x

private theorem exists_slice_extension {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    (f : X → ℂ) {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C) :
    ∃ g : C(StoneCech X, ℂ), ∀ x, g (stoneCechUnit x) = f x := by
  let K := Metric.closedBall (0 : ℂ) C
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) C)
  let g : X → K := fun x => ⟨f x, by simpa [K, Metric.mem_closedBall] using hf x⟩
  have hg : Continuous g := continuous_of_discreteTopology
  refine ⟨⟨fun x => ↑(stoneCechExtend hg x),
    continuous_subtype_val.comp (continuous_stoneCechExtend hg)⟩, ?_⟩
  intro x
  change (↑(stoneCechExtend hg (stoneCechUnit x)) : ℂ) = f x
  rw [stoneCechExtend_stoneCechUnit]

theorem OMA.solution : type_of% @OMA.S_mo_179780.main := by
  classical
  intro slice _ _ f
  constructor
  · rintro ⟨⟨C, _, hbound⟩, htail⟩
    choose G hG using fun n =>
      exists_slice_extension (fun x : slice n => f ⟨n, x⟩) (fun x => hbound ⟨n, x⟩)
    let g : C((Σ n, StoneCech (slice n)), ℂ) :=
      ⟨fun z => G z.1 z.2, continuous_sigma fun n => (G n).continuous⟩
    have hlim : Tendsto g (coclosedCompact _) (𝓝 (0 : ℂ)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      simp only [dist_zero_right]
      apply eventually_coclosedCompact_sigma_iff.mpr
      obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn x => ?_⟩
      change ‖G n x‖ < ε
      refine lt_of_le_of_lt ?_ (half_lt_self hε)
      refine denseRange_stoneCechUnit.induction_on x
        (isClosed_le (G n).continuous.norm continuous_const) ?_
      intro y
      rw [hG]
      exact (hN n hn y).le
    let F := OnePoint.continuousMapMk g 0 hlim
    refine ⟨F, ⟨rfl, hG⟩, ?_⟩
    intro H hH
    ext z
    induction z using OnePoint.rec with
    | infty => exact hH.1
    | coe z =>
      obtain ⟨n, x⟩ := z
      let incl (y : StoneCech (slice n)) : OnePoint (Σ n, StoneCech (slice n)) :=
        ↑(⟨n, y⟩ : Σ n, StoneCech (slice n))
      have hcont : Continuous incl := OnePoint.continuous_coe.comp continuous_sigmaMk
      have heq : (H ∘ incl) = (F ∘ incl) := by
        apply stoneCech_hom_ext (H.continuous.comp hcont) (F.continuous.comp hcont)
        funext y
        exact (hH.2 n y).trans (hG n y).symm
      exact congrFun heq x
  · rintro ⟨F, ⟨hzero, hrestrict⟩, _⟩
    constructor
    · refine ⟨‖F‖, norm_nonneg _, ?_⟩
      rintro ⟨n, x⟩
      rw [← hrestrict n x]
      exact F.norm_coe_le_norm _
    · intro ε hε
      -- adapted from `cofinite_of_continuous_at_infty` in proofs/mo-430097.lean
      have hlim : Tendsto (fun z : Σ n, StoneCech (slice n) => F ↑z)
          (coclosedCompact _) (𝓝 (0 : ℂ)) := by
        rw [← hzero]
        exact F.continuous.continuousAt.tendsto.comp OnePoint.tendsto_coe_infty
      have hevent : ∀ᶠ z : (Σ n, StoneCech (slice n)) in coclosedCompact _, ‖F ↑z‖ < ε := by
        simpa only [dist_zero_right] using Metric.tendsto_nhds.mp hlim ε hε
      obtain ⟨N, hN⟩ := eventually_coclosedCompact_sigma_iff.mp hevent
      refine ⟨N, fun n hn x => ?_⟩
      simpa only [hrestrict] using hN n hn (stoneCechUnit x)
