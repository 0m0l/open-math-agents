import OMAStatements.S_mo_289408

open OMA.S_mo_289408

theorem OMA.key {Z B : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : Z →ₗᵢ[ℝ] B) {n : ℕ} (L : Fin n → B)
    (hF : ∀ (z : Z) (c : Fin n → ℝ), e z = ∑ i, c i • L i → z = 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ (z : Z) (c : Fin n → ℝ), ‖z‖ ≤ D * ‖e z - ∑ i, c i • L i‖ := by
  let F := Submodule.span ℝ (Set.range L)
  have : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ (Set.finite_range L)
  let E := LinearMap.range e.toLinearMap
  have : IsClosed (E : Set B) := e.isometry.isClosedEmbedding.isClosed_range
  let h : F →ₗ[ℝ] (B ⧸ E) := E.mkQ ∘ₗ F.subtype
  have hinj : Function.Injective h := by
    refine (injective_iff_map_eq_zero h).2 fun g hg => ?_
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero E).1 hg
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 g.2
    obtain rfl := hF z c (hz.trans hc.symm)
    exact Subtype.ext (hz.symm.trans (map_zero _))
  obtain ⟨K, -, hK⟩ := h.injective_iff_antilipschitz.mp hinj
  refine ⟨1 + K, by positivity, fun z c => ?_⟩
  set g := ∑ i, c i • L i
  have hg : g ∈ F :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h1 : ‖g‖ ≤ K * ‖h ⟨g, hg⟩‖ := hK.le_mul_norm (map_zero h) ⟨g, hg⟩
  have h2 : h ⟨g, hg⟩ = E.mkQ (g - e z) :=
    (Submodule.Quotient.eq E).2 (show g - (g - e z) ∈ E by rw [sub_sub_cancel]; exact ⟨z, rfl⟩)
  have h3 : ‖h ⟨g, hg⟩‖ ≤ ‖e z - g‖ := by
    rw [h2, norm_sub_rev]
    exact Submodule.Quotient.norm_mk_le _ _
  have h5 := norm_le_norm_sub_add (e z) g
  rw [e.norm_map] at h5
  nlinarith [K.2]

theorem OMA.gen {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (e : Z →ₗᵢ[ℝ] StrongDual ℝ V) {n : ℕ}
    (S : V →L[ℝ] (Fin n → ℝ)) (hsep : ∀ z, (∀ f, S f = 0 → e z f = 0) → z = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ∃ f, S f = 0 ∧ ‖f‖ ≤ 1 ∧ ‖z‖ ≤ C * ‖e z f‖ := by
  let K := LinearMap.ker S.toLinearMap
  let L := fun i => (ContinuousLinearMap.proj (R := ℝ) i).comp S
  have hL : ∀ ψ : StrongDual ℝ V, (∀ f ∈ K, ψ f = 0) → ∃ c : Fin n → ℝ, ψ = ∑ i, c i • L i := by
    intro ψ hψ
    have : ψ.toLinearMap ∈ Submodule.span ℝ (Set.range fun i => (L i).toLinearMap) := by
      refine mem_span_of_iInf_ker_le_ker fun f hf => ?_
      simp only [Submodule.mem_iInf] at hf
      exact hψ f (funext hf)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
    exact ⟨c, ContinuousLinearMap.coe_injective (by simpa using hc.symm)⟩
  obtain ⟨D, hD0, hD⟩ := OMA.key e L fun z c h => hsep z fun f hf => by
    have : ∀ i, L i f = 0 := congrFun hf
    simp [h, this]
  refine ⟨2 * D, by positivity, fun z => ?_⟩
  obtain rfl | hz := eq_or_ne z 0
  · exact ⟨0, by simp⟩
  let g := (e z).comp K.subtypeL
  obtain ⟨φ, hφ, hn⟩ := exists_extension_norm_eq K g
  obtain ⟨c, hc⟩ := hL (e z - φ) fun f hf => sub_eq_zero.2 (hφ ⟨f, hf⟩).symm
  have h1 : ‖z‖ ≤ D * ‖g‖ := by
    simpa [← hc, hn] using hD z c
  have h2 : 0 < ‖g‖ := by
    refine (norm_nonneg g).lt_of_ne fun h => hz (norm_le_zero_iff.1 ?_)
    simpa [← h] using h1
  obtain ⟨f, hf, h3⟩ := g.exists_lt_apply_of_lt_opNorm (half_lt_self h2)
  refine ⟨f, f.2, hf.le, ?_⟩
  change ‖g‖ / 2 < ‖e z f‖ at h3
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_289408.main := by
  intro X _ _ _ Y _ n T hsep
  exact OMA.gen (NormedSpace.inclusionInDoubleDualLi ℝ)
    (T.comp ((ContinuousLinearMap.compL ℝ X (X ⧸ Y) ℝ).flip Y.mkQL)) hsep
