import OMAStatements.S_mo_185741

-- Problem: Are convolution algebras ever topologically noetherian? (mo-185741)
-- Credit: @ciinob

private lemma compactSpace_powerSeries_zmod2 :
    letI := OMA.S_mo_185741.coeffTopology
    CompactSpace (PowerSeries (ZMod 2)) := by
  let _ := OMA.S_mo_185741.coeffTopology
  let e : PowerSeries (ZMod 2) ≃ (ℕ → ZMod 2) :=
    { toFun := fun f n => PowerSeries.coeff n f
      invFun := PowerSeries.mk
      left_inv := fun f => by ext n; simp
      right_inv := fun c => by funext n; simp }
  have hind : Topology.IsInducing e := ⟨rfl⟩
  rw [← isCompact_univ_iff, hind.isCompact_iff]
  rw [Set.image_univ, e.range_eq_univ]
  exact isCompact_univ

theorem OMA.solution : type_of% @OMA.S_mo_185741.main := by
  let _ : TopologicalSpace (PowerSeries (ZMod 2)) := OMA.S_mo_185741.coeffTopology
  intro M _ _ _ _ _ _ hs N hN
  have : CompactSpace (PowerSeries (ZMod 2)) := compactSpace_powerSeries_zmod2
  obtain ⟨s, hs⟩ := hs
  let Φ : (s → PowerSeries (ZMod 2)) → M := fun c => ∑ x : s, c x • (x : M)
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum Finset.univ fun x _ => (continuous_apply x).smul continuous_const
  have hrange : Set.range Φ = (Submodule.span (PowerSeries (ZMod 2)) (↑s : Set M) : Set M) := by
    ext y
    constructor
    · rintro ⟨c, rfl⟩
      exact Submodule.sum_mem _ fun x _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span x.2)
    · intro hy
      obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hy
      refine ⟨fun x => f x.1, ?_⟩
      change ∑ x : s, f x.1 • (x : M) = y
      rw [Finset.sum_coe_sort s (fun a => f a • a)]
      exact hf
  have hcomp : IsCompact (Submodule.span (PowerSeries (ZMod 2)) (↑s : Set M) : Set M) := by
    rw [← hrange, ← Set.image_univ]
    exact isCompact_univ.image hΦ_cont
  have hspan_univ : (Submodule.span (PowerSeries (ZMod 2)) (↑s : Set M) : Set M) = Set.univ := by
    rw [← hcomp.isClosed.closure_eq, hs]
  have htop : Submodule.span (PowerSeries (ZMod 2)) (↑s : Set M) = ⊤ :=
    SetLike.ext' hspan_univ
  have : Module.Finite (PowerSeries (ZMod 2)) M := ⟨⟨s, htop⟩⟩
  have : IsNoetherian (PowerSeries (ZMod 2)) M :=
    isNoetherian_of_isNoetherianRing_of_finite (PowerSeries (ZMod 2)) M
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian N
  exact ⟨t, by rw [ht, hN.closure_eq]⟩
