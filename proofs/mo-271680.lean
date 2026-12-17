import OMAStatements.S_mo_271680

open Filter Set Topology MeasureTheory
open scoped Pointwise BoundedContinuousFunction

namespace OMA.P_mo_271680

section LinearAlgebra

universe v
variable {H : Type*} [Group H]

/-- A commuting family of linear involutions on a nontrivial finite-dimensional real vector space
admits a common nonzero eigenvector with eigenvalues in `{1, -1}`. -/
private lemma exists_simultaneous_eigenvector
    (hcomm : ∀ a b : H, a * b = b * a)
    (hsq : ∀ a : H, a * a = 1)
    {V : Type v} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    (ρ : H →* (V →ₗ[ℝ] V)) :
    ∃ v : V, v ≠ 0 ∧ ∀ g : H, ρ g v = v ∨ ρ g v = -v := by
  classical
  have hmain : ∀ n : ℕ, ∀ (W : Type v) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W],
      Module.finrank ℝ W = n → Nontrivial W →
      ∀ (σ : H →* (W →ₗ[ℝ] W)),
        ∃ v : W, v ≠ 0 ∧ ∀ g : H, σ g v = v ∨ σ g v = -v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ _ _ hfin hnt σ
      by_cases hall : ∀ g : H, (∀ v : W, σ g v = v) ∨ (∀ v : W, σ g v = -v)
      · obtain ⟨v, hv⟩ := exists_ne (0 : W)
        refine ⟨v, hv, fun g => ?_⟩
        rcases hall g with h1 | h2
        · exact Or.inl (h1 v)
        · exact Or.inr (h2 v)
      · push Not at hall
        obtain ⟨g₀, ⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩ := hall
        let K : Submodule ℝ W := LinearMap.ker (σ g₀ - LinearMap.id)
        have hsq_op : ∀ g : H, ∀ w : W, σ g (σ g w) = w := by
          intro g w
          have := congr_arg (fun f : W →ₗ[ℝ] W => f w) (show σ g * σ g = 1 by
            rw [← map_mul, hsq g, map_one])
          simpa [Module.End.mul_apply] using this
        have hcomm_op : ∀ a b : H, ∀ w : W, σ a (σ b w) = σ b (σ a w) := by
          intro a b w
          have := congr_arg (fun f : W →ₗ[ℝ] W => f w) (show σ a * σ b = σ b * σ a by
            rw [← map_mul, ← map_mul, hcomm a b])
          simpa [Module.End.mul_apply] using this
        have hK_nt : Nontrivial K := by
          refine ⟨⟨⟨v₂ + σ g₀ v₂, ?_⟩, 0, ?_⟩⟩
          · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_add, hsq_op]
            abel
          · intro heq
            have h0 : v₂ + σ g₀ v₂ = 0 := congr_arg Subtype.val heq
            exact hv₂ (eq_neg_of_add_eq_zero_right h0)
        have hK_ne_top : K ≠ ⊤ := by
          intro htop
          have hv1K : v₁ ∈ K := htop.symm ▸ Submodule.mem_top
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv1K
          exact hv₁ hv1K
        have hK_lt : Module.finrank ℝ K < n := by
          rw [← hfin]
          exact Submodule.finrank_lt hK_ne_top
        have hK_inv : ∀ g : H, ∀ w : W, w ∈ K → σ g w ∈ K := by
          intro g w hw
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hw ⊢
          rw [hcomm_op g₀ g w, hw]
        let σK : H →* (K →ₗ[ℝ] K) :=
          { toFun := fun g => (σ g).restrict (fun w hw => hK_inv g w hw)
            map_one' := by ext ⟨w, hw⟩; simp
            map_mul' := fun a b => by ext ⟨w, hw⟩; simp [Module.End.mul_apply] }
        obtain ⟨⟨v, hvK⟩, hv0, hv_eig⟩ := ih (Module.finrank ℝ K) hK_lt K rfl hK_nt σK
        refine ⟨v, fun h => hv0 (Subtype.ext h), fun g => ?_⟩
        rcases hv_eig g with h1 | h2
        · exact Or.inl (congr_arg Subtype.val h1)
        · exact Or.inr (congr_arg Subtype.val h2)
  exact hmain (Module.finrank ℝ V) V rfl inferInstance ρ

end LinearAlgebra

section CompactExponentTwo

universe u

private lemma unif_left_mul {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] (f : C(H, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : H), ∀ u ∈ U, ∀ z : H, |f (u * z) - f z| < ε := by
  have hcont : Continuous (fun p : H × H => f (p.1 * p.2)) := f.continuous.comp continuous_mul
  have hex : ∀ z : H, ∃ U V : Set H, (1 : H) ∈ U ∧ IsOpen U ∧ z ∈ V ∧ IsOpen V ∧
      ∀ u ∈ U, ∀ w ∈ V, |f (u * w) - f z| < ε / 2 := by
    intro z
    have h1 : (fun p : H × H => f (p.1 * p.2)) ⁻¹' Metric.ball (f z) (ε / 2) ∈ 𝓝 ((1 : H), z) := by
      have hopen : IsOpen ((fun p : H × H => f (p.1 * p.2)) ⁻¹' Metric.ball (f z) (ε / 2)) :=
        Metric.isOpen_ball.preimage hcont
      refine hopen.mem_nhds ?_
      simp [Metric.mem_ball, half_pos hε]
    rw [nhds_prod_eq, Filter.mem_prod_iff] at h1
    obtain ⟨U₀, hU₀, V₀, hV₀, hsub⟩ := h1
    obtain ⟨U, hUU₀, hUopen, h1U⟩ := mem_nhds_iff.1 hU₀
    obtain ⟨V, hVV₀, hVopen, hzV⟩ := mem_nhds_iff.1 hV₀
    refine ⟨U, V, h1U, hUopen, hzV, hVopen, fun u hu w hw => ?_⟩
    have := hsub (show (u, w) ∈ U₀ ×ˢ V₀ from ⟨hUU₀ hu, hVV₀ hw⟩)
    simpa [Metric.mem_ball, Real.dist_eq] using this
  choose U V h1U hUopen hzV hVopen hbound using hex
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hVopen (fun z _ => Set.mem_iUnion.2 ⟨z, hzV z⟩)
  refine ⟨⋂ z ∈ s, U z, ?_, ?_⟩
  · exact (isOpen_biInter_finset fun z _ => hUopen z).mem_nhds (by simp [h1U])
  · intro u hu w
    have hw_cov : w ∈ ⋃ z ∈ s, V z := hs (Set.mem_univ w)
    obtain ⟨z, hzs, hwV⟩ := Set.mem_iUnion₂.1 hw_cov
    have huU : u ∈ U z := (Set.mem_iInter₂.1 hu) z hzs
    have h1 : |f (u * w) - f z| < ε / 2 := hbound z u huU w hwV
    have h2 : |f w - f z| < ε / 2 := by simpa using hbound z 1 (h1U z) w hwV
    calc |f (u * w) - f w| = |(f (u * w) - f z) - (f w - f z)| := by ring_nf
      _ ≤ |f (u * w) - f z| + |f w - f z| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

/-- Fubini's theorem for a continuous kernel on a compact Hausdorff space with a Borel probability
measure, proved via Stone-Weierstrass without requiring second countability. -/
private lemma continuous_fubini
    {H : Type u} [TopologicalSpace H] [CompactSpace H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [IsProbabilityMeasure μ]
    (K : C(H × H, ℝ)) (φ ψ : H →ᵇ ℝ)
    (hcontK1 : Continuous (fun x => ∫ y, K (x, y) * φ y ∂μ))
    (hcontK2 : Continuous (fun y => ∫ x, K (x, y) * ψ x ∂μ)) :
    ∫ x, (∫ y, K (x, y) * φ y ∂μ) * ψ x ∂μ = ∫ y, φ y * (∫ x, K (x, y) * ψ x ∂μ) ∂μ := by
  have hμ_univ : μ Set.univ = 1 := measure_univ
  have hint_cont : ∀ {g : H → ℝ}, Continuous g → Integrable g μ :=
    fun hg => hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let S_elem : Set C(H × H, ℝ) :=
    { M | ∃ a b : C(H, ℝ), M = a.comp ContinuousMap.fst * b.comp ContinuousMap.snd }
  let A : Subalgebra ℝ C(H × H, ℝ) :=
    { Submodule.span ℝ S_elem with
      one_mem' := Submodule.subset_span (show (1 : C(H × H, ℝ)) ∈ S_elem from ⟨1, 1, by ext p; simp⟩)
      mul_mem' := by
        intro K₁ K₂ hK₁ hK₂
        induction hK₁ using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨a₁, b₁, rfl⟩ := hx
          induction hK₂ using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨a₂, b₂, rfl⟩ := hy
            exact Submodule.subset_span
              (show _ ∈ S_elem from ⟨a₁ * a₂, b₁ * b₂, by ext p; simp; ring⟩)
          | zero => simp
          | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
          | smul r y _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
        | zero => simp
        | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
        | smul r x _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih
      algebraMap_mem' := fun r =>
        Submodule.subset_span
          (show _ ∈ S_elem from ⟨ContinuousMap.const H r, 1, by ext p; simp⟩) }
  have hA_sep : A.SeparatesPoints := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hne
    by_cases hx : x₁ ≠ x₂
    · obtain ⟨a, ha₁, ha₂, _⟩ := exists_continuous_zero_one_of_isClosed
        (isClosed_singleton (x := x₁)) (isClosed_singleton (x := x₂))
        (Set.disjoint_singleton.2 hx)
      let g : C(H × H, ℝ) := a.comp ContinuousMap.fst * (1 : C(H, ℝ)).comp ContinuousMap.snd
      have hgA : g ∈ A := Submodule.subset_span (show g ∈ S_elem from ⟨a, 1, rfl⟩)
      refine ⟨g, ⟨g, hgA, rfl⟩, ?_⟩
      have h1 : a x₁ = 0 := by simpa using ha₁ (Set.mem_singleton x₁)
      have h2 : a x₂ = 1 := by simpa using ha₂ (Set.mem_singleton x₂)
      simp [g, h1, h2]
    · push Not at hx
      have hy : y₁ ≠ y₂ := fun hy => hne (Prod.ext hx hy)
      obtain ⟨b, hb₁, hb₂, _⟩ := exists_continuous_zero_one_of_isClosed
        (isClosed_singleton (x := y₁)) (isClosed_singleton (x := y₂))
        (Set.disjoint_singleton.2 hy)
      let g : C(H × H, ℝ) := (1 : C(H, ℝ)).comp ContinuousMap.fst * b.comp ContinuousMap.snd
      have hgA : g ∈ A := Submodule.subset_span (show g ∈ S_elem from ⟨1, b, rfl⟩)
      refine ⟨g, ⟨g, hgA, rfl⟩, ?_⟩
      have h1 : b y₁ = 0 := by simpa using hb₁ (Set.mem_singleton y₁)
      have h2 : b y₂ = 1 := by simpa using hb₂ (Set.mem_singleton y₂)
      simp [g, h1, h2]
  have hA_cont1 : ∀ M : C(H × H, ℝ), M ∈ A → Continuous (fun x => ∫ y, M (x, y) * φ y ∂μ) := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem M' hM' =>
      obtain ⟨a, b, rfl⟩ := hM'
      have : (fun x => ∫ y, (a x * b y) * φ y ∂μ) = fun x => a x * ∫ y, b y * φ y ∂μ := by
        ext x
        have : (fun y => a x * b y * φ y) = fun y => a x * (b y * φ y) := by ext y; ring
        rw [this, integral_const_mul]
      change Continuous (fun x => ∫ y, (a x * b y) * φ y ∂μ)
      rw [this]; exact a.continuous.mul continuous_const
    | zero => simpa using continuous_const
    | add M₁ M₂ _ _ ih₁ ih₂ =>
      have : (fun x => ∫ y, (M₁ + M₂) (x, y) * φ y ∂μ) =
          fun x => (∫ y, M₁ (x, y) * φ y ∂μ) + (∫ y, M₂ (x, y) * φ y ∂μ) := by
        ext x
        simp only [ContinuousMap.coe_add, Pi.add_apply, add_mul]
        exact integral_add
          (hint_cont (g := fun y => M₁ (x, y) * φ y)
            ((M₁.continuous.comp (continuous_const.prodMk continuous_id)).mul φ.continuous))
          (hint_cont (g := fun y => M₂ (x, y) * φ y)
            ((M₂.continuous.comp (continuous_const.prodMk continuous_id)).mul φ.continuous))
      rw [this]; exact ih₁.add ih₂
    | smul r M' _ ih =>
      have : (fun x => ∫ y, (r • M') (x, y) * φ y ∂μ) =
          fun x => r * ∫ y, M' (x, y) * φ y ∂μ := by
        ext x
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
        exact integral_const_mul r _
      rw [this]; exact continuous_const.mul ih
  have hA_cont2 : ∀ M : C(H × H, ℝ), M ∈ A → Continuous (fun y => ∫ x, M (x, y) * ψ x ∂μ) := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem M' hM' =>
      obtain ⟨a, b, rfl⟩ := hM'
      have : (fun y => ∫ x, (a x * b y) * ψ x ∂μ) = fun y => b y * ∫ x, a x * ψ x ∂μ := by
        ext y
        have : (fun x => a x * b y * ψ x) = fun x => b y * (a x * ψ x) := by ext x; ring
        rw [this, integral_const_mul]
      change Continuous (fun y => ∫ x, (a x * b y) * ψ x ∂μ)
      rw [this]; exact b.continuous.mul continuous_const
    | zero => simpa using continuous_const
    | add M₁ M₂ _ _ ih₁ ih₂ =>
      have : (fun y => ∫ x, (M₁ + M₂) (x, y) * ψ x ∂μ) =
          fun y => (∫ x, M₁ (x, y) * ψ x ∂μ) + (∫ x, M₂ (x, y) * ψ x ∂μ) := by
        ext y
        simp only [ContinuousMap.coe_add, Pi.add_apply, add_mul]
        exact integral_add
          (hint_cont (g := fun x => M₁ (x, y) * ψ x)
            ((M₁.continuous.comp (continuous_id.prodMk continuous_const)).mul ψ.continuous))
          (hint_cont (g := fun x => M₂ (x, y) * ψ x)
            ((M₂.continuous.comp (continuous_id.prodMk continuous_const)).mul ψ.continuous))
      rw [this]; exact ih₁.add ih₂
    | smul r M' _ ih =>
      have : (fun y => ∫ x, (r • M') (x, y) * ψ x ∂μ) =
          fun y => r * ∫ x, M' (x, y) * ψ x ∂μ := by
        ext y
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
        exact integral_const_mul r _
      rw [this]; exact continuous_const.mul ih
  have hFubini_A : ∀ M : C(H × H, ℝ), M ∈ A →
      ∫ x, (∫ y, M (x, y) * φ y ∂μ) * ψ x ∂μ = ∫ y, φ y * (∫ x, M (x, y) * ψ x ∂μ) ∂μ := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem M' hM' =>
      obtain ⟨a, b, rfl⟩ := hM'
      have hL : (fun x => (∫ y, (a x * b y) * φ y ∂μ) * ψ x) =
          fun x => (∫ y, b y * φ y ∂μ) * (a x * ψ x) := by
        ext x
        have : (fun y => a x * b y * φ y) = fun y => a x * (b y * φ y) := by ext y; ring
        rw [this, integral_const_mul]; ring
      have hR : (fun y => φ y * ∫ x, (a x * b y) * ψ x ∂μ) =
          fun y => (∫ x, a x * ψ x ∂μ) * (b y * φ y) := by
        ext y
        have : (fun x => a x * b y * ψ x) = fun x => b y * (a x * ψ x) := by ext x; ring
        rw [this, integral_const_mul]; ring
      change ∫ x, (∫ y, (a x * b y) * φ y ∂μ) * ψ x ∂μ =
        ∫ y, φ y * (∫ x, (a x * b y) * ψ x ∂μ) ∂μ
      rw [hL, hR, integral_const_mul, integral_const_mul, mul_comm]
    | zero => simp
    | add M₁ M₂ hM₁ hM₂ ih₁ ih₂ =>
      have hL : (fun x => (∫ y, (M₁ + M₂) (x, y) * φ y ∂μ) * ψ x) =
          fun x => (∫ y, M₁ (x, y) * φ y ∂μ) * ψ x + (∫ y, M₂ (x, y) * φ y ∂μ) * ψ x := by
        ext x
        simp only [ContinuousMap.coe_add, Pi.add_apply, add_mul]
        rw [integral_add
          (hint_cont (g := fun y => M₁ (x, y) * φ y)
            ((M₁.continuous.comp (continuous_const.prodMk continuous_id)).mul φ.continuous))
          (hint_cont (g := fun y => M₂ (x, y) * φ y)
            ((M₂.continuous.comp (continuous_const.prodMk continuous_id)).mul φ.continuous)),
          add_mul]
      have hR : (fun y => φ y * ∫ x, (M₁ + M₂) (x, y) * ψ x ∂μ) =
          fun y => φ y * (∫ x, M₁ (x, y) * ψ x ∂μ) + φ y * (∫ x, M₂ (x, y) * ψ x ∂μ) := by
        ext y
        simp only [ContinuousMap.coe_add, Pi.add_apply, add_mul]
        rw [integral_add
          (hint_cont (g := fun x => M₁ (x, y) * ψ x)
            ((M₁.continuous.comp (continuous_id.prodMk continuous_const)).mul ψ.continuous))
          (hint_cont (g := fun x => M₂ (x, y) * ψ x)
            ((M₂.continuous.comp (continuous_id.prodMk continuous_const)).mul ψ.continuous)),
          mul_add]
      rw [hL, hR,
        integral_add
          (hint_cont (g := fun x => (∫ y, M₁ (x, y) * φ y ∂μ) * ψ x) ((hA_cont1 M₁ hM₁).mul ψ.continuous))
          (hint_cont (g := fun x => (∫ y, M₂ (x, y) * φ y ∂μ) * ψ x) ((hA_cont1 M₂ hM₂).mul ψ.continuous)),
        integral_add
          (hint_cont (g := fun y => φ y * ∫ x, M₁ (x, y) * ψ x ∂μ) (φ.continuous.mul (hA_cont2 M₁ hM₁)))
          (hint_cont (g := fun y => φ y * ∫ x, M₂ (x, y) * ψ x ∂μ) (φ.continuous.mul (hA_cont2 M₂ hM₂))),
        ih₁, ih₂]
    | smul r M' _ ih =>
      have hL : (fun x => (∫ y, (r • M') (x, y) * φ y ∂μ) * ψ x) =
          fun x => r * ((∫ y, M' (x, y) * φ y ∂μ) * ψ x) := by
        ext x
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_const_mul]; ring
      have hR : (fun y => φ y * ∫ x, (r • M') (x, y) * ψ x ∂μ) =
          fun y => r * (φ y * ∫ x, M' (x, y) * ψ x ∂μ) := by
        ext y
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_const_mul]; ring
      rw [hL, hR, integral_const_mul, integral_const_mul, ih]
  apply eq_of_abs_sub_le_all
  intro ε hε
  let C := ‖φ‖ * ‖ψ‖ + 1
  have hCpos : 0 < C := by positivity
  obtain ⟨⟨P, hPA⟩, hPclose⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    A hA_sep K K.continuous (ε / (2 * C)) (div_pos hε (by positivity))
  have hPbound : ∀ x y : H, |P (x, y) - K (x, y)| < ε / (2 * C) := fun x y => by
    simpa [Real.norm_eq_abs] using hPclose (x, y)
  have hdiff1 : |∫ x, (∫ y, K (x, y) * φ y ∂μ) * ψ x ∂μ -
      ∫ x, (∫ y, P (x, y) * φ y ∂μ) * ψ x ∂μ| ≤ ε / (2 * C) * (‖φ‖ * ‖ψ‖) := by
    have hiK : Integrable (fun x => (∫ y, K (x, y) * φ y ∂μ) * ψ x) μ :=
      hint_cont (hcontK1.mul ψ.continuous)
    have hiP : Integrable (fun x => (∫ y, P (x, y) * φ y ∂μ) * ψ x) μ :=
      hint_cont ((hA_cont1 P hPA).mul ψ.continuous)
    rw [← integral_sub hiK hiP]
    calc |∫ x, ((∫ y, K (x, y) * φ y ∂μ) * ψ x - (∫ y, P (x, y) * φ y ∂μ) * ψ x) ∂μ|
        ≤ ∫ x, |(∫ y, K (x, y) * φ y ∂μ) * ψ x - (∫ y, P (x, y) * φ y ∂μ) * ψ x| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _x, ε / (2 * C) * (‖φ‖ * ‖ψ‖) ∂μ := by
          refine integral_mono (hiK.sub hiP).abs (integrable_const _) fun x => ?_
          have hiKx : Integrable (fun y => K (x, y) * φ y) μ :=
            hint_cont ((K.continuous.comp (continuous_const.prodMk continuous_id)).mul φ.continuous)
          have hiPx : Integrable (fun y => P (x, y) * φ y) μ :=
            hint_cont ((P.continuous.comp (continuous_const.prodMk continuous_id)).mul φ.continuous)
          rw [← sub_mul, abs_mul, ← integral_sub hiKx hiPx]
          have hinner : |∫ y, (K (x, y) * φ y - P (x, y) * φ y) ∂μ| ≤ ε / (2 * C) * ‖φ‖ := by
            calc |∫ y, (K (x, y) * φ y - P (x, y) * φ y) ∂μ|
                ≤ ∫ y, |K (x, y) * φ y - P (x, y) * φ y| ∂μ := abs_integral_le_integral_abs
              _ ≤ ∫ _y, ε / (2 * C) * ‖φ‖ ∂μ := by
                  refine integral_mono (hiKx.sub hiPx).abs (integrable_const _) fun y => ?_
                  rw [← sub_mul, abs_mul, abs_sub_comm]
                  exact mul_le_mul (le_of_lt (hPbound x y))
                    (by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm y)
                    (abs_nonneg _) (by positivity)
              _ = ε / (2 * C) * ‖φ‖ := by simp [Measure.real, hμ_univ]
          have hmul := mul_le_mul hinner
            (by simpa [Real.norm_eq_abs] using ψ.norm_coe_le_norm x)
            (abs_nonneg _) (by positivity)
          linarith
      _ = ε / (2 * C) * (‖φ‖ * ‖ψ‖) := by simp [Measure.real, hμ_univ]
  have hdiff2 : |∫ y, φ y * (∫ x, P (x, y) * ψ x ∂μ) ∂μ -
      ∫ y, φ y * (∫ x, K (x, y) * ψ x ∂μ) ∂μ| ≤ ε / (2 * C) * (‖φ‖ * ‖ψ‖) := by
    have hiP2 : Integrable (fun y => φ y * ∫ x, P (x, y) * ψ x ∂μ) μ :=
      hint_cont (φ.continuous.mul (hA_cont2 P hPA))
    have hiK2 : Integrable (fun y => φ y * ∫ x, K (x, y) * ψ x ∂μ) μ :=
      hint_cont (φ.continuous.mul hcontK2)
    rw [← integral_sub hiP2 hiK2]
    calc |∫ y, (φ y * (∫ x, P (x, y) * ψ x ∂μ) - φ y * (∫ x, K (x, y) * ψ x ∂μ)) ∂μ|
        ≤ ∫ y, |φ y * (∫ x, P (x, y) * ψ x ∂μ) - φ y * (∫ x, K (x, y) * ψ x ∂μ)| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _y, ε / (2 * C) * (‖φ‖ * ‖ψ‖) ∂μ := by
          refine integral_mono (hiP2.sub hiK2).abs (integrable_const _) fun y => ?_
          have hiPy : Integrable (fun x => P (x, y) * ψ x) μ :=
            hint_cont ((P.continuous.comp (continuous_id.prodMk continuous_const)).mul ψ.continuous)
          have hiKy : Integrable (fun x => K (x, y) * ψ x) μ :=
            hint_cont ((K.continuous.comp (continuous_id.prodMk continuous_const)).mul ψ.continuous)
          rw [← mul_sub, abs_mul, ← integral_sub hiPy hiKy]
          have hinner : |∫ x, (P (x, y) * ψ x - K (x, y) * ψ x) ∂μ| ≤ ε / (2 * C) * ‖ψ‖ := by
            calc |∫ x, (P (x, y) * ψ x - K (x, y) * ψ x) ∂μ|
                ≤ ∫ x, |P (x, y) * ψ x - K (x, y) * ψ x| ∂μ := abs_integral_le_integral_abs
              _ ≤ ∫ _x, ε / (2 * C) * ‖ψ‖ ∂μ := by
                  refine integral_mono (hiPy.sub hiKy).abs (integrable_const _) fun x => ?_
                  rw [← sub_mul, abs_mul]
                  exact mul_le_mul (le_of_lt (hPbound x y))
                    (by simpa [Real.norm_eq_abs] using ψ.norm_coe_le_norm x)
                    (abs_nonneg _) (by positivity)
              _ = ε / (2 * C) * ‖ψ‖ := by simp [Measure.real, hμ_univ]
          have hmul := mul_le_mul
            (by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm y)
            hinner (abs_nonneg _) (norm_nonneg φ)
          linarith
      _ = ε / (2 * C) * (‖φ‖ * ‖ψ‖) := by simp [Measure.real, hμ_univ]
  have hPeq := hFubini_A P hPA
  calc |∫ x, (∫ y, K (x, y) * φ y ∂μ) * ψ x ∂μ - ∫ y, φ y * (∫ x, K (x, y) * ψ x ∂μ) ∂μ|
      = |(∫ x, (∫ y, K (x, y) * φ y ∂μ) * ψ x ∂μ - ∫ x, (∫ y, P (x, y) * φ y ∂μ) * ψ x ∂μ) +
          (∫ y, φ y * (∫ x, P (x, y) * ψ x ∂μ) ∂μ - ∫ y, φ y * (∫ x, K (x, y) * ψ x ∂μ) ∂μ)| := by
          rw [hPeq]; ring_nf
    _ ≤ |∫ x, (∫ y, K (x, y) * φ y ∂μ) * ψ x ∂μ - ∫ x, (∫ y, P (x, y) * φ y ∂μ) * ψ x ∂μ| +
          |∫ y, φ y * (∫ x, P (x, y) * ψ x ∂μ) ∂μ - ∫ y, φ y * (∫ x, K (x, y) * ψ x ∂μ) ∂μ| :=
          abs_add_le _ _
    _ ≤ ε / (2 * C) * (‖φ‖ * ‖ψ‖) + ε / (2 * C) * (‖φ‖ * ‖ψ‖) := add_le_add hdiff1 hdiff2
    _ = ε * ((‖φ‖ * ‖ψ‖) / C) := by field_simp [hCpos.ne']; ring
    _ ≤ ε * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hε)
          rw [div_le_one hCpos]
          linarith
    _ = ε := mul_one ε

set_option maxHeartbeats 800000 in
/-- Every compact Hausdorff abelian topological group of exponent 2 has continuous homomorphisms
to `ℤˣ` (with discrete topology) separating points. -/
private lemma exists_continuous_hom_units_int
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H]
    (hcomm : ∀ a b : H, a * b = b * a)
    (hsq : ∀ a : H, a * a = 1)
    (x₀ : H) (hx₀ : x₀ ≠ 1) :
    ∃ χ : H →* ℤˣ, (∀ s : Set ℤˣ, IsOpen (χ ⁻¹' s)) ∧ χ x₀ = -1 := by
  classical
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts H :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ : Measure H := Measure.haarMeasure K₀
  have _ : Measure.IsHaarMeasure μ := Measure.isHaarMeasure_haarMeasure K₀
  have _ : Measure.IsMulLeftInvariant μ := Measure.isMulLeftInvariant_haarMeasure K₀
  have hμ_univ : μ Set.univ = 1 := Measure.haarMeasure_self
  have _ : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hint_cont : ∀ {φ : H → ℝ}, Continuous φ → Integrable φ μ :=
    fun hφ => hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_left : ∀ (g : H) (φ : H → ℝ), Continuous φ → ∫ y, φ (g * y) ∂μ = ∫ y, φ y ∂μ := by
    intro g φ hφ
    have hmap : Measure.map (fun y => g * y) μ = μ :=
      Measure.IsMulLeftInvariant.map_mul_left_eq_self g
    have hm : AEMeasurable (fun y : H => g * y) μ := (continuous_const_mul g).measurable.aemeasurable
    have hφm : AEStronglyMeasurable φ (Measure.map (fun y => g * y) μ) := by
      rw [hmap]; exact hφ.aestronglyMeasurable
    have := MeasureTheory.integral_map hm hφm
    rw [hmap] at this
    exact this.symm
  -- Anti-symmetric continuous function `f : H →ᵇ ℝ`
  obtain ⟨g₀, hg₀_x₀, hg₀_one, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x₀)) (isClosed_singleton (x := (1 : H)))
    (Set.disjoint_singleton.2 hx₀)
  let f : H →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => g₀ x - g₀ (x₀ * x),
      g₀.continuous.sub (g₀.continuous.comp (continuous_const_mul x₀))⟩
  have hf_one : f 1 = 1 := by
    show g₀ 1 - g₀ (x₀ * 1) = 1
    have h1 : g₀ 1 = 1 := by simpa using hg₀_one (Set.mem_singleton (1 : H))
    have h0 : g₀ x₀ = 0 := by simpa using hg₀_x₀ (Set.mem_singleton x₀)
    rw [mul_one, h1, h0, sub_zero]
  have hf_anti : ∀ x : H, f (x₀ * x) = - f x := by
    intro x
    show g₀ (x₀ * x) - g₀ (x₀ * (x₀ * x)) = -(g₀ x - g₀ (x₀ * x))
    rw [← mul_assoc, hsq x₀, one_mul]
    ring
  -- L² inner product on `H →ᵇ ℝ`
  let ip : (H →ᵇ ℝ) → (H →ᵇ ℝ) → ℝ := fun φ ψ => ∫ x, φ x * ψ x ∂μ
  have hip_symm : ∀ φ ψ, ip φ ψ = ip ψ φ := fun φ ψ => by
    simp only [ip, mul_comm]
  have hip_nonneg : ∀ φ, 0 ≤ ip φ φ := fun φ =>
    integral_nonneg fun x => mul_self_nonneg (φ x)
  have hip_add_left : ∀ φ₁ φ₂ ψ, ip (φ₁ + φ₂) ψ = ip φ₁ ψ + ip φ₂ ψ := by
    intro φ₁ φ₂ ψ
    simp only [ip, BoundedContinuousFunction.coe_add, Pi.add_apply, add_mul]
    exact integral_add (hint_cont (φ := fun x => φ₁ x * ψ x) (φ₁.continuous.mul ψ.continuous))
      (hint_cont (φ := fun x => φ₂ x * ψ x) (φ₂.continuous.mul ψ.continuous))
  have hip_sub_left : ∀ φ₁ φ₂ ψ, ip (φ₁ - φ₂) ψ = ip φ₁ ψ - ip φ₂ ψ := by
    intro φ₁ φ₂ ψ
    simp only [ip, BoundedContinuousFunction.coe_sub, Pi.sub_apply, sub_mul]
    exact integral_sub (hint_cont (φ := fun x => φ₁ x * ψ x) (φ₁.continuous.mul ψ.continuous))
      (hint_cont (φ := fun x => φ₂ x * ψ x) (φ₂.continuous.mul ψ.continuous))
  have hip_smul_left : ∀ (c : ℝ) (φ ψ), ip (c • φ) ψ = c * ip φ ψ := by
    intro c φ ψ
    simp only [ip, BoundedContinuousFunction.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul c _
  have hip_smul_right : ∀ (c : ℝ) (φ ψ), ip φ (c • ψ) = c * ip φ ψ := fun c φ ψ => by
    rw [hip_symm, hip_smul_left, hip_symm]
  have hip_eq_zero : ∀ φ, ip φ φ = 0 → φ = 0 := by
    intro φ h0
    ext x
    by_contra hne
    have hpos : 0 < φ x * φ x := mul_self_pos.2 hne
    have hopen : IsOpen { y : H | φ x * φ x / 2 < φ y * φ y } :=
      isOpen_lt continuous_const (φ.continuous.mul φ.continuous)
    have hmem : x ∈ { y : H | φ x * φ x / 2 < φ y * φ y } := by
      simp [half_lt_self hpos]
    have hμpos : 0 < μ { y : H | φ x * φ x / 2 < φ y * φ y } :=
      hopen.measure_pos μ ⟨x, hmem⟩
    have hle : (φ x * φ x / 2) * (μ { y : H | φ x * φ x / 2 < φ y * φ y }).toReal ≤ ip φ φ := by
      have hset_meas : MeasurableSet { y : H | φ x * φ x / 2 < φ y * φ y } := hopen.measurableSet
      have h1 : ∫ y in { y : H | φ x * φ x / 2 < φ y * φ y }, (φ x * φ x / 2) ∂μ ≤
          ∫ y in { y : H | φ x * φ x / 2 < φ y * φ y }, φ y * φ y ∂μ := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
          ((hint_cont (φ := fun y => φ y * φ y) (φ.continuous.mul φ.continuous)).integrableOn)
          hset_meas fun y hy => le_of_lt hy
      have h2 : ∫ y in { y : H | φ x * φ x / 2 < φ y * φ y }, φ y * φ y ∂μ ≤ ip φ φ :=
        setIntegral_le_integral (hint_cont (φ := fun y => φ y * φ y) (φ.continuous.mul φ.continuous))
          (Eventually.of_forall fun y => mul_self_nonneg (φ y))
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real] at h1
      exact h1.trans h2
    have htoReal_pos : 0 < (μ { y : H | φ x * φ x / 2 < φ y * φ y }).toReal :=
      ENNReal.toReal_pos hμpos.ne' (measure_ne_top μ _)
    linarith [mul_pos (half_pos hpos) htoReal_pos]
  have hip_le_norm_sq : ∀ φ : H →ᵇ ℝ, ip φ φ ≤ ‖φ‖ ^ 2 := by
    intro φ
    have hle : ∫ x, φ x * φ x ∂μ ≤ ∫ _x, ‖φ‖ ^ 2 ∂μ := by
      refine integral_mono (hint_cont (φ := fun x => φ x * φ x) (φ.continuous.mul φ.continuous))
        (integrable_const _) fun x => ?_
      rw [← sq]
      calc (φ x) ^ 2 = |φ x| ^ 2 := (sq_abs _).symm
        _ ≤ ‖φ‖ ^ 2 := sq_le_sq' (by linarith [abs_nonneg (φ x), norm_nonneg φ])
          (by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm x)
    simpa [Measure.real, hμ_univ] using hle
  have hip_abs_le : ∀ φ : H →ᵇ ℝ, ∫ x, |φ x| ∂μ ≤ Real.sqrt (ip φ φ) := by
    intro φ
    have hnonneg : 0 ≤ ∫ x, |φ x| ∂μ := integral_nonneg fun x => abs_nonneg (φ x)
    rw [← Real.sqrt_sq hnonneg]
    apply Real.sqrt_le_sqrt
    have hq : ∀ t : ℝ, 0 ≤ ∫ x, (|φ x| + t) ^ 2 ∂μ :=
      fun t => integral_nonneg fun x => sq_nonneg _
    have hexp : ∀ t : ℝ, ∫ x, (|φ x| + t) ^ 2 ∂μ = ip φ φ + 2 * t * (∫ x, |φ x| ∂μ) + t ^ 2 := by
      intro t
      have h1 : (fun x => (|φ x| + t) ^ 2) = fun x => φ x * φ x + (2 * t * |φ x| + t ^ 2) := by
        ext x; rw [add_sq, sq_abs, sq]; ring
      rw [h1]
      have hi1 : Integrable (fun x => φ x * φ x) μ := hint_cont (φ.continuous.mul φ.continuous)
      have hi2 : Integrable (fun x => 2 * t * |φ x|) μ := hint_cont (φ.continuous.abs.const_mul (2 * t))
      have hi3 : Integrable (fun _ : H => t ^ 2) μ := integrable_const _
      have hi23 : Integrable (fun x => 2 * t * |φ x| + t ^ 2) μ := hi2.add hi3
      rw [integral_add hi1 hi23, integral_add hi2 hi3, integral_const_mul, integral_const]
      simp [ip, Measure.real, hμ_univ]
      ring
    have hspec := hq (-(∫ x, |φ x| ∂μ))
    rw [hexp] at hspec
    linarith
  -- Convolution operator `T`
  have hT_cont : ∀ φ : H →ᵇ ℝ, Continuous (fun x : H => ∫ y, f (x * y) * φ y ∂μ) := by
    intro φ
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let B := ∫ y, |φ y| ∂μ + 1
    have hBpos : 0 < B := by
      have h0 : 0 ≤ ∫ y, |φ y| ∂μ := integral_nonneg fun y => abs_nonneg (φ y)
      linarith
    obtain ⟨U, hU, hUbound⟩ := unif_left_mul f.toContinuousMap (div_pos hε hBpos)
    have hnhds : (fun z : H => z * x⁻¹) ⁻¹' U ∈ 𝓝 x := by
      have ht : Tendsto (fun z : H => z * x⁻¹) (𝓝 x) (𝓝 (x * x⁻¹)) :=
        (continuous_mul_const x⁻¹).continuousAt
      rw [mul_inv_cancel] at ht
      exact ht hU
    filter_upwards [hnhds] with z hz
    have hiz : Integrable (fun y => f (z * y) * φ y) μ :=
      hint_cont ((f.continuous.comp (continuous_const_mul z)).mul φ.continuous)
    have hix : Integrable (fun y => f (x * y) * φ y) μ :=
      hint_cont ((f.continuous.comp (continuous_const_mul x)).mul φ.continuous)
    rw [Real.dist_eq, ← integral_sub hiz hix]
    calc |∫ y, (f (z * y) * φ y - f (x * y) * φ y) ∂μ|
        ≤ ∫ y, |f (z * y) * φ y - f (x * y) * φ y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ y, (ε / B) * |φ y| ∂μ := by
          refine integral_mono (hiz.sub hix).abs (hint_cont (φ.continuous.abs.const_mul (ε / B))) fun y => ?_
          rw [← sub_mul, abs_mul]
          have hzx : z * y = (z * x⁻¹) * (x * y) := by group
          rw [hzx]
          exact mul_le_mul_of_nonneg_right (le_of_lt (hUbound (z * x⁻¹) hz (x * y))) (abs_nonneg _)
      _ = (ε / B) * ∫ y, |φ y| ∂μ := integral_const_mul _ _
      _ < (ε / B) * B := mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hBpos)
      _ = ε := div_mul_cancel₀ ε hBpos.ne'
  let Tfun : (H →ᵇ ℝ) → (H →ᵇ ℝ) := fun φ =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x => ∫ y, f (x * y) * φ y ∂μ, hT_cont φ⟩
  let T : (H →ᵇ ℝ) →ₗ[ℝ] (H →ᵇ ℝ) :=
    { toFun := Tfun
      map_add' := fun φ₁ φ₂ => by
        ext x
        simp only [Tfun, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
          BoundedContinuousFunction.coe_add, Pi.add_apply, mul_add]
        exact integral_add
          (hint_cont (φ := fun y => f (x * y) * φ₁ y) ((f.continuous.comp (continuous_const_mul x)).mul φ₁.continuous))
          (hint_cont (φ := fun y => f (x * y) * φ₂ y) ((f.continuous.comp (continuous_const_mul x)).mul φ₂.continuous))
      map_smul' := fun c φ => by
        ext x
        simp only [Tfun, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
          BoundedContinuousFunction.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h1 : (fun y => f (x * y) * (c * φ y)) = fun y => c * (f (x * y) * φ y) := by
          ext y; ring
        rw [h1, integral_const_mul] }
  have hT_apply : ∀ φ x, (T φ) x = ∫ y, f (x * y) * φ y ∂μ := fun _ _ => rfl
  have hT_point_bound : ∀ φ x, |(T φ) x| ≤ ‖f‖ * Real.sqrt (ip φ φ) := by
    intro φ x
    rw [hT_apply]
    calc |∫ y, f (x * y) * φ y ∂μ|
        ≤ ∫ y, |f (x * y) * φ y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ y, ‖f‖ * |φ y| ∂μ := by
          refine integral_mono
            (hint_cont (φ := fun y => |f (x * y) * φ y|) ((f.continuous.comp (continuous_const_mul x)).mul φ.continuous).abs)
            (hint_cont (φ := fun y => ‖f‖ * |φ y|) (φ.continuous.abs.const_mul ‖f‖)) fun y => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (x * y))
            (abs_nonneg _)
      _ = ‖f‖ * ∫ y, |φ y| ∂μ := integral_const_mul _ _
      _ ≤ ‖f‖ * Real.sqrt (ip φ φ) := mul_le_mul_of_nonneg_left (hip_abs_le φ) (norm_nonneg f)
  have hT_norm_le : ∀ φ, ‖T φ‖ ≤ ‖f‖ * ‖φ‖ := by
    intro φ
    rw [BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg f) (norm_nonneg φ))]
    intro x
    rw [Real.norm_eq_abs]
    calc |(T φ) x| ≤ ‖f‖ * Real.sqrt (ip φ φ) := hT_point_bound φ x
      _ ≤ ‖f‖ * Real.sqrt (‖φ‖ ^ 2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hip_le_norm_sq φ)) (norm_nonneg f)
      _ = ‖f‖ * ‖φ‖ := by rw [Real.sqrt_sq (norm_nonneg φ)]
  have hT_cont_op : Continuous T := (T.mkContinuous ‖f‖ hT_norm_le).continuous
  -- Compactness of closure of image of L² unit ball via Arzelà-Ascoli
  let S : Set (H →ᵇ ℝ) := { ψ | ∃ φ : H →ᵇ ℝ, ip φ φ ≤ 1 ∧ ψ = T φ }
  have hS_compact : IsCompact (closure S) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-‖f‖) ‖f‖) isCompact_Icc S ?_ ?_
    · rintro ψ x ⟨φ, hφ, rfl⟩
      have h1 : |(T φ) x| ≤ ‖f‖ := by
        calc |(T φ) x| ≤ ‖f‖ * Real.sqrt (ip φ φ) := hT_point_bound φ x
          _ ≤ ‖f‖ * Real.sqrt 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hφ) (norm_nonneg f)
          _ = ‖f‖ := by simp
      exact abs_le.1 h1
    · rw [Equicontinuous]
      intro x
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      obtain ⟨U, hU, hUbound⟩ := unif_left_mul f.toContinuousMap (half_pos hε)
      have hnhds : (fun z : H => z * x⁻¹) ⁻¹' U ∈ 𝓝 x := by
        have ht : Tendsto (fun z : H => z * x⁻¹) (𝓝 x) (𝓝 (x * x⁻¹)) :=
          (continuous_mul_const x⁻¹).continuousAt
        rw [mul_inv_cancel] at ht
        exact ht hU
      filter_upwards [hnhds] with z hz
      rintro ⟨ψ, ⟨φ, hφ, rfl⟩⟩
      have hiz : Integrable (fun y => f (z * y) * φ y) μ :=
        hint_cont ((f.continuous.comp (continuous_const_mul z)).mul φ.continuous)
      have hix : Integrable (fun y => f (x * y) * φ y) μ :=
        hint_cont ((f.continuous.comp (continuous_const_mul x)).mul φ.continuous)
      rw [dist_comm, Real.dist_eq, hT_apply, hT_apply, ← integral_sub hiz hix]
      calc |∫ y, (f (z * y) * φ y - f (x * y) * φ y) ∂μ|
          ≤ ∫ y, |f (z * y) * φ y - f (x * y) * φ y| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ y, (ε / 2) * |φ y| ∂μ := by
            refine integral_mono (hiz.sub hix).abs
              (hint_cont (φ := fun y => (ε / 2) * |φ y|) (φ.continuous.abs.const_mul (ε / 2))) fun y => ?_
            rw [← sub_mul, abs_mul]
            have hzx : z * y = (z * x⁻¹) * (x * y) := by group
            rw [hzx]
            exact mul_le_mul_of_nonneg_right (le_of_lt (hUbound (z * x⁻¹) hz (x * y))) (abs_nonneg _)
        _ = (ε / 2) * ∫ y, |φ y| ∂μ := integral_const_mul _ _
        _ ≤ (ε / 2) * Real.sqrt (ip φ φ) := mul_le_mul_of_nonneg_left (hip_abs_le φ) (le_of_lt (half_pos hε))
        _ ≤ (ε / 2) * Real.sqrt 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hφ) (le_of_lt (half_pos hε))
        _ = ε / 2 := by simp
        _ < ε := half_lt_self hε
  -- Symmetry of `T` with respect to `ip`
  have hip_T_symm : ∀ φ ψ : H →ᵇ ℝ, ip (T φ) ψ = ip φ (T ψ) := by
    intro φ ψ
    let K : C(H × H, ℝ) := ⟨fun p => f (p.1 * p.2), f.continuous.comp continuous_mul⟩
    have hcontK2 : Continuous (fun y => ∫ x, K (x, y) * ψ x ∂μ) := by
      have : (fun y => ∫ x, K (x, y) * ψ x ∂μ) = fun y => ∫ x, f (y * x) * ψ x ∂μ := by
        ext y; congr 1; ext x; simp [K, hcomm x y]
      rw [this]; exact hT_cont ψ
    have hFub := continuous_fubini μ K φ ψ (hT_cont φ) hcontK2
    simpa [ip, hT_apply, K, hcomm] using hFub
  -- Left-translation action `L g` and its commutation/anti-commutation with `T`
  let L : H →* ((H →ᵇ ℝ) →ₗ[ℝ] (H →ᵇ ℝ)) :=
    { toFun := fun g =>
        { toFun := fun φ => BoundedContinuousFunction.mkOfCompact
            ⟨fun x => φ (g * x), φ.continuous.comp (continuous_const_mul g)⟩
          map_add' := fun φ₁ φ₂ => by ext x; rfl
          map_smul' := fun c φ => by ext x; rfl }
      map_one' := by ext φ x; simp [BoundedContinuousFunction.mkOfCompact_apply]
      map_mul' := fun a b => by
        ext φ x
        simp [Module.End.mul_apply, BoundedContinuousFunction.mkOfCompact_apply, mul_assoc, hcomm a b] }
  have hL_apply : ∀ g φ x, (L g φ) x = φ (g * x) := fun _ _ _ => rfl
  have hT_L_comm : ∀ g φ, T (L g φ) = L g (T φ) := by
    intro g φ
    ext x
    rw [hT_apply, hL_apply, hT_apply]
    simp only [hL_apply]
    have hsub := hint_left g (fun y => f (x * y) * φ (g * y))
      ((f.continuous.comp (continuous_const_mul x)).mul (φ.continuous.comp (continuous_const_mul g)))
    rw [← hsub]
    congr 1; ext y
    have h1 : g * (g * y) = y := by rw [← mul_assoc, hsq g, one_mul]
    have h2 : x * (g * y) = g * x * y := by rw [← mul_assoc, hcomm x g]
    rw [h1, h2]
  have hL_x₀_T : ∀ φ, L x₀ (T φ) = - T φ := by
    intro φ
    ext x
    rw [hL_apply, BoundedContinuousFunction.coe_neg, Pi.neg_apply, hT_apply, hT_apply, ← integral_neg]
    congr 1; ext y
    rw [mul_assoc, hf_anti (x * y), neg_mul]
  -- Maximize Rayleigh quotient `ip (T φ) (T φ)` on `{φ | ip φ φ ≤ 1}`
  let R : Set ℝ := { r : ℝ | ∃ φ : H →ᵇ ℝ, ip φ φ ≤ 1 ∧ r = ip (T φ) (T φ) }
  have hR_nonempty : R.Nonempty := ⟨0, 0, by simp [ip], by simp [ip]⟩
  have hR_bdd : BddAbove R := by
    refine ⟨‖f‖ ^ 2, ?_⟩
    rintro r ⟨φ, hφ, rfl⟩
    have hnorm : ‖T φ‖ ≤ ‖f‖ := by
      rw [BoundedContinuousFunction.norm_le (norm_nonneg f)]
      intro x
      rw [Real.norm_eq_abs]
      calc |(T φ) x| ≤ ‖f‖ * Real.sqrt (ip φ φ) := hT_point_bound φ x
        _ ≤ ‖f‖ * Real.sqrt 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hφ) (norm_nonneg f)
        _ = ‖f‖ := by simp
    calc ip (T φ) (T φ) ≤ ‖T φ‖ ^ 2 := hip_le_norm_sq (T φ)
      _ ≤ ‖f‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (T φ), norm_nonneg f]) hnorm
  let M : ℝ := sSup R
  have hf_ne_zero : f ≠ 0 := by
    intro h0
    have := congr_arg (fun φ : H →ᵇ ℝ => φ 1) h0
    simp [hf_one] at this
  have hip_f_pos : 0 < ip f f :=
    lt_of_le_of_ne (hip_nonneg f) (fun h => hf_ne_zero (hip_eq_zero f h.symm))
  have hTf_ne_zero : T f ≠ 0 := by
    intro h0
    have h1 : (T f) 1 = 0 := congr_arg (fun φ : H →ᵇ ℝ => φ 1) h0
    rw [hT_apply] at h1
    simp only [one_mul] at h1
    exact hip_f_pos.ne' h1
  have hip_Tf_pos : 0 < ip (T f) (T f) :=
    lt_of_le_of_ne (hip_nonneg (T f)) (fun h => hTf_ne_zero (hip_eq_zero (T f) h.symm))
  have hM_pos : 0 < M := by
    let φ₀ : H →ᵇ ℝ := (Real.sqrt (ip f f))⁻¹ • f
    have hφ₀_ip : ip φ₀ φ₀ = 1 := by
      dsimp only [φ₀]
      rw [hip_smul_left, hip_smul_right]
      calc (Real.sqrt (ip f f))⁻¹ * ((Real.sqrt (ip f f))⁻¹ * ip f f)
          = (Real.sqrt (ip f f) * Real.sqrt (ip f f))⁻¹ * ip f f := by ring
        _ = (ip f f)⁻¹ * ip f f := by rw [Real.mul_self_sqrt (le_of_lt hip_f_pos)]
        _ = 1 := inv_mul_cancel₀ hip_f_pos.ne'
    have hmem : ip (T φ₀) (T φ₀) ∈ R := ⟨φ₀, le_of_eq hφ₀_ip, rfl⟩
    have hval_pos : 0 < ip (T φ₀) (T φ₀) := by
      have hTφ₀ : T φ₀ = (Real.sqrt (ip f f))⁻¹ • T f := map_smul T _ f
      rw [hTφ₀, hip_smul_left, hip_smul_right]
      have hsq_pos : 0 < Real.sqrt (ip f f) := Real.sqrt_pos.2 hip_f_pos
      positivity
    exact lt_of_lt_of_le hval_pos (le_csSup hR_bdd hmem)
  have hM_bound : ∀ φ : H →ᵇ ℝ, ip (T φ) (T φ) ≤ M * ip φ φ := by
    intro φ
    by_cases h0 : ip φ φ = 0
    · have hφ0 : φ = 0 := hip_eq_zero φ h0
      subst hφ0
      simp [ip]
    · have hpos : 0 < ip φ φ := lt_of_le_of_ne (hip_nonneg φ) (Ne.symm h0)
      let u : H →ᵇ ℝ := (Real.sqrt (ip φ φ))⁻¹ • φ
      have hu_ip : ip u u = 1 := by
        dsimp only [u]
        rw [hip_smul_left, hip_smul_right]
        calc (Real.sqrt (ip φ φ))⁻¹ * ((Real.sqrt (ip φ φ))⁻¹ * ip φ φ)
            = (Real.sqrt (ip φ φ) * Real.sqrt (ip φ φ))⁻¹ * ip φ φ := by ring
          _ = (ip φ φ)⁻¹ * ip φ φ := by rw [Real.mul_self_sqrt (le_of_lt hpos)]
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      have hleM : ip (T u) (T u) ≤ M := le_csSup hR_bdd ⟨u, le_of_eq hu_ip, rfl⟩
      have hTu : T u = (Real.sqrt (ip φ φ))⁻¹ • T φ := map_smul T _ φ
      rw [hTu, hip_smul_left, hip_smul_right] at hleM
      have hmul := mul_le_mul_of_nonneg_right hleM (le_of_lt hpos)
      have hsimp : (Real.sqrt (ip φ φ))⁻¹ * ((Real.sqrt (ip φ φ))⁻¹ * ip (T φ) (T φ)) * ip φ φ =
          ip (T φ) (T φ) := by
        calc (Real.sqrt (ip φ φ))⁻¹ * ((Real.sqrt (ip φ φ))⁻¹ * ip (T φ) (T φ)) * ip φ φ
            = ((Real.sqrt (ip φ φ) * Real.sqrt (ip φ φ))⁻¹ * ip φ φ) * ip (T φ) (T φ) := by ring
          _ = ((ip φ φ)⁻¹ * ip φ φ) * ip (T φ) (T φ) := by rw [Real.mul_self_sqrt (le_of_lt hpos)]
          _ = ip (T φ) (T φ) := by rw [inv_mul_cancel₀ hpos.ne', one_mul]
      linarith
  -- Maximizing sequence and extraction of nonzero eigenvector `ψ` of `T²`
  have hex_seq : ∀ n : ℕ, ∃ φ : H →ᵇ ℝ, ip φ φ ≤ 1 ∧ M - 1 / ((n : ℝ) + 1) < ip (T φ) (T φ) := by
    intro n
    have hlt : M - 1 / ((n : ℝ) + 1) < sSup R := by
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨r, hrR, hlt_r⟩ := exists_lt_of_lt_csSup hR_nonempty hlt
    obtain ⟨φ, hφ, rfl⟩ := hrR
    exact ⟨φ, hφ, hlt_r⟩
  choose φseq hφseq_le hφseq_gt using hex_seq
  have hTseq_mem : ∀ n : ℕ, T (φseq n) ∈ closure S :=
    fun n => subset_closure ⟨φseq n, hφseq_le n, rfl⟩
  obtain ⟨ψ, _hψ_mem, σ, hσ_mono, hσ_tendsto⟩ := hS_compact.tendsto_subseq hTseq_mem
  have hip_cont_diag : Continuous (fun ξ : H →ᵇ ℝ => ip ξ ξ) := by
    rw [continuous_iff_continuousAt]
    intro ξ
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hB : 0 < 2 * ‖ξ‖ + 1 := by positivity
    refine ⟨min 1 (ε / (2 * ‖ξ‖ + 1)), lt_min zero_lt_one (div_pos hε hB), ?_⟩
    intro η hη
    have h1 : ‖η - ξ‖ < 1 := lt_of_lt_of_le (by simpa [dist_eq_norm] using hη) (min_le_left _ _)
    have h2 : ‖η - ξ‖ < ε / (2 * ‖ξ‖ + 1) :=
      lt_of_lt_of_le (by simpa [dist_eq_norm] using hη) (min_le_right _ _)
    have hdiff : ip η η - ip ξ ξ = ip (η - ξ) (η + ξ) := by
      rw [hip_sub_left, hip_symm η (η + ξ), hip_add_left, hip_symm ξ (η + ξ), hip_add_left,
        hip_symm η ξ]
      ring
    rw [Real.dist_eq, hdiff]
    have hnorm_sum : ‖η + ξ‖ ≤ 2 * ‖ξ‖ + 1 := by
      have : ‖η‖ ≤ ‖ξ‖ + 1 := by
        calc ‖η‖ = ‖(η - ξ) + ξ‖ := by abel_nf
          _ ≤ ‖η - ξ‖ + ‖ξ‖ := norm_add_le _ _
          _ ≤ 1 + ‖ξ‖ := by linarith
          _ = ‖ξ‖ + 1 := add_comm _ _
      calc ‖η + ξ‖ ≤ ‖η‖ + ‖ξ‖ := norm_add_le _ _
        _ ≤ (‖ξ‖ + 1) + ‖ξ‖ := by linarith
        _ = 2 * ‖ξ‖ + 1 := by ring
    have habs : |ip (η - ξ) (η + ξ)| ≤ ‖η - ξ‖ * ‖η + ξ‖ := by
      calc |∫ x, (η - ξ) x * (η + ξ) x ∂μ|
          ≤ ∫ x, |(η - ξ) x * (η + ξ) x| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _x, ‖η - ξ‖ * ‖η + ξ‖ ∂μ := by
            refine integral_mono
              (hint_cont (φ := fun x => |(η - ξ) x * (η + ξ) x|) ((η - ξ).continuous.mul (η + ξ).continuous).abs)
              (integrable_const _) fun x => ?_
            rw [abs_mul]
            exact mul_le_mul (by simpa [Real.norm_eq_abs] using (η - ξ).norm_coe_le_norm x)
              (by simpa [Real.norm_eq_abs] using (η + ξ).norm_coe_le_norm x)
              (abs_nonneg _) (norm_nonneg _)
        _ = ‖η - ξ‖ * ‖η + ξ‖ := by simp [Measure.real, hμ_univ]
    calc |ip (η - ξ) (η + ξ)| ≤ ‖η - ξ‖ * ‖η + ξ‖ := habs
      _ ≤ ‖η - ξ‖ * (2 * ‖ξ‖ + 1) := mul_le_mul_of_nonneg_left hnorm_sum (norm_nonneg _)
      _ < (ε / (2 * ‖ξ‖ + 1)) * (2 * ‖ξ‖ + 1) := mul_lt_mul_of_pos_right h2 hB
      _ = ε := div_mul_cancel₀ ε hB.ne'
  have hval_tendsto : Tendsto (fun k => ip (T (φseq (σ k))) (T (φseq (σ k)))) atTop (𝓝 M) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k : ℕ => M - 1 / ((σ k : ℝ) + 1)) (h := fun _ => M) ?_ tendsto_const_nhds ?_ ?_
    · have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((σ k : ℝ) + 1)) atTop (𝓝 0) := by
        have hσ_inf : Tendsto (fun k : ℕ => (σ k : ℝ) + 1) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp hσ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop hσ_inf
      simpa using tendsto_const_nhds.sub h1
    · intro k; exact le_of_lt (hφseq_gt (σ k))
    · intro k; exact le_csSup hR_bdd ⟨φseq (σ k), hφseq_le (σ k), rfl⟩
  have hip_ψ : ip ψ ψ = M :=
    tendsto_nhds_unique (hip_cont_diag.continuousAt.tendsto.comp hσ_tendsto) hval_tendsto
  have hψ_ne_zero : ψ ≠ 0 := by
    intro h0; subst h0; simp [ip] at hip_ψ; linarith
  have hψ_eig : T (T ψ) = M • ψ := by
    have hdiff_tendsto : Tendsto (fun k => ip (T (T (T (φseq (σ k)))) - M • T (φseq (σ k)))
        (T (T (T (φseq (σ k)))) - M • T (φseq (σ k)))) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun k => M * (M * (M - ip (T (φseq (σ k))) (T (φseq (σ k))))))
        (fun k => hip_nonneg _) (fun k => ?_) ?_
      · let φ := φseq (σ k)
        have hstep1 : ip (T (T (T φ) - M • φ)) (T (T (T φ) - M • φ)) ≤
            M * ip (T (T φ) - M • φ) (T (T φ) - M • φ) := hM_bound (T (T φ) - M • φ)
        have hlin : T (T (T φ) - M • φ) = T (T (T φ)) - M • T φ := by
          rw [map_sub, map_smul]
        rw [hlin] at hstep1
        have hexp : ip (T (T φ) - M • φ) (T (T φ) - M • φ) =
            ip (T (T φ)) (T (T φ)) - 2 * M * ip (T φ) (T φ) + M ^ 2 * ip φ φ := by
          have hip_sub_right : ∀ a b c, ip a (b - c) = ip a b - ip a c := fun a b c => by
            rw [hip_symm, hip_sub_left, hip_symm b a, hip_symm c a]
          rw [hip_sub_left, hip_sub_right, hip_sub_right,
            hip_smul_right, hip_smul_left, hip_smul_left, hip_smul_right,
            hip_T_symm (T φ) φ, hip_symm φ (T (T φ)), hip_T_symm (T φ) φ]
          ring
        have hle1 : ip (T (T φ)) (T (T φ)) ≤ M * ip (T φ) (T φ) := hM_bound (T φ)
        have hle2 : M ^ 2 * ip φ φ ≤ M ^ 2 := by
          nlinarith [hφseq_le (σ k), sq_nonneg M]
        have hstep2 : ip (T (T φ) - M • φ) (T (T φ) - M • φ) ≤ M * (M - ip (T φ) (T φ)) := by
          nlinarith [hexp, hle1, hle2]
        exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (le_of_lt hM_pos))
      · have : Tendsto (fun k => M * (M * (M - ip (T (φseq (σ k))) (T (φseq (σ k)))))) atTop
            (𝓝 (M * (M * (M - M)))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_const_nhds.sub hval_tendsto))
        simpa using this
    have hcont_res : Continuous (fun ξ : H →ᵇ ℝ => T (T ξ) - M • ξ) :=
      (hT_cont_op.comp hT_cont_op).sub (continuous_const_smul M)
    have hres_tendsto : Tendsto (fun k => ip (T (T (T (φseq (σ k)))) - M • T (φseq (σ k)))
        (T (T (T (φseq (σ k)))) - M • T (φseq (σ k)))) atTop
        (𝓝 (ip (T (T ψ) - M • ψ) (T (T ψ) - M • ψ))) :=
      (hip_cont_diag.comp hcont_res).continuousAt.tendsto.comp hσ_tendsto
    have hzero : ip (T (T ψ) - M • ψ) (T (T ψ) - M • ψ) = 0 :=
      tendsto_nhds_unique hres_tendsto hdiff_tendsto
    exact sub_eq_zero.1 (hip_eq_zero _ hzero)
  -- Finite-dimensionality of eigenspace `E = ker(T² - M·id)`
  let E : Submodule ℝ (H →ᵇ ℝ) := LinearMap.ker (T.comp T - M • LinearMap.id)
  have hE_mem : ∀ η : H →ᵇ ℝ, η ∈ E ↔ T (T η) = M • η := by
    intro η
    simp [E, LinearMap.mem_ker, sub_eq_zero]
  have _ : Nontrivial E := ⟨⟨⟨ψ, (hE_mem ψ).2 hψ_eig⟩, 0, fun h => hψ_ne_zero (congr_arg Subtype.val h)⟩⟩
  have hE_closed : IsClosed (E : Set (H →ᵇ ℝ)) := by
    have hcont_op : Continuous (fun ξ : H →ᵇ ℝ => T (T ξ) - M • ξ) :=
      (hT_cont_op.comp hT_cont_op).sub (continuous_const_smul M)
    have hset : (E : Set (H →ᵇ ℝ)) = (fun ξ : H →ᵇ ℝ => T (T ξ) - M • ξ) ⁻¹' {0} := by
      ext ξ; simp [hE_mem, sub_eq_zero]
    rw [hset]
    exact isClosed_singleton.preimage hcont_op
  have _ : FiniteDimensional ℝ E := by
    refine FiniteDimensional.of_isCompact_closedBall₀ (V := E) ℝ zero_lt_one ?_
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    let c : ℝ := M⁻¹ * Real.sqrt M
    have hc_compact : IsCompact ((fun ξ : H →ᵇ ℝ => c • ξ) '' closure S) :=
      hS_compact.image (continuous_const_smul c)
    refine hc_compact.of_isClosed_subset ?_ ?_
    · convert hE_closed.inter Metric.isClosed_closedBall using 1
      ext ξ
      simp only [Set.mem_image, Metric.mem_closedBall, Set.mem_inter_iff, SetLike.mem_coe]
      constructor
      · rintro ⟨⟨η, hη⟩, hnorm, rfl⟩
        exact ⟨hη, by rw [Subtype.dist_eq] at hnorm; exact hnorm⟩
      · rintro ⟨hη, hnorm⟩
        exact ⟨⟨ξ, hη⟩, by rw [Subtype.dist_eq]; exact hnorm, rfl⟩
    · rintro ξ ⟨⟨η, hη⟩, hnorm, rfl⟩
      have hη_eig : T (T η) = M • η := (hE_mem η).1 hη
      have hη_norm : ‖η‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, Subtype.dist_eq, dist_zero_right] using hnorm
      have hip_η : ip η η ≤ 1 := by
        calc ip η η ≤ ‖η‖ ^ 2 := hip_le_norm_sq η
          _ ≤ 1 ^ 2 := sq_le_sq' (by linarith [norm_nonneg η]) hη_norm
          _ = 1 := one_pow 2
      have hip_Tη : ip (T η) (T η) ≤ M := by
        calc ip (T η) (T η) ≤ M * ip η η := hM_bound η
          _ ≤ M * 1 := mul_le_mul_of_nonneg_left hip_η (le_of_lt hM_pos)
          _ = M := mul_one M
      let u : H →ᵇ ℝ := (Real.sqrt M)⁻¹ • T η
      have hu_ip : ip u u ≤ 1 := by
        dsimp only [u]
        rw [hip_smul_left, hip_smul_right]
        calc (Real.sqrt M)⁻¹ * ((Real.sqrt M)⁻¹ * ip (T η) (T η))
            = (Real.sqrt M * Real.sqrt M)⁻¹ * ip (T η) (T η) := by ring
          _ = M⁻¹ * ip (T η) (T η) := by rw [Real.mul_self_sqrt (le_of_lt hM_pos)]
          _ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hip_Tη (inv_nonneg.2 (le_of_lt hM_pos))
          _ = 1 := inv_mul_cancel₀ hM_pos.ne'
      refine ⟨T u, subset_closure ⟨u, hu_ip, rfl⟩, ?_⟩
      dsimp only
      have hTu : T u = (Real.sqrt M)⁻¹ • T (T η) := map_smul T _ (T η)
      rw [hTu, hη_eig, smul_smul, smul_smul]
      have hcoef : c * (Real.sqrt M)⁻¹ * M = 1 := by
        have hsq_pos : 0 < Real.sqrt M := Real.sqrt_pos.2 hM_pos
        dsimp only [c]
        field_simp [hM_pos.ne', hsq_pos.ne']
      rw [hcoef, one_smul]
  -- Restrict `L` to `E` and extract a simultaneous eigenvector
  have hE_inv : ∀ g : H, ∀ η : H →ᵇ ℝ, η ∈ E → L g η ∈ E := by
    intro g η hη
    rw [hE_mem] at hη ⊢
    rw [hT_L_comm, hT_L_comm, hη, map_smul]
  let L_E : H →* (E →ₗ[ℝ] E) :=
    { toFun := fun g => (L g).restrict (fun η hη => hE_inv g η hη)
      map_one' := by ext ⟨η, hη⟩; simp
      map_mul' := fun a b => by ext ⟨η, hη⟩; simp [Module.End.mul_apply] }
  obtain ⟨⟨η, hηE⟩, hη0, hη_eig⟩ := exists_simultaneous_eigenvector (V := E) hcomm hsq L_E
  have hη_ne : η ≠ 0 := fun h => hη0 (Subtype.ext h)
  have hL_η : ∀ g : H, L g η = η ∨ L g η = -η := fun g => by
    rcases hη_eig g with h1 | h2
    · exact Or.inl (congr_arg Subtype.val h1)
    · exact Or.inr (congr_arg Subtype.val h2)
  have hL_x₀_η : L x₀ η = -η := by
    have hη_eq : η = M⁻¹ • T (T η) := by
      rw [(hE_mem η).1 hηE, smul_smul, inv_mul_cancel₀ hM_pos.ne', one_smul]
    calc L x₀ η = L x₀ (M⁻¹ • T (T η)) := by rw [← hη_eq]
      _ = M⁻¹ • L x₀ (T (T η)) := map_smul _ _ _
      _ = M⁻¹ • (- T (T η)) := by rw [hL_x₀_T]
      _ = -(M⁻¹ • T (T η)) := smul_neg _ _
      _ = -η := by rw [← hη_eq]
  -- Build the continuous character `χ : H →* ℤˣ`
  have hη_ne_neg : η ≠ -η := by
    intro heq
    have : (2 : ℝ) • η = 0 := by
      ext x
      have hx := congr_arg (fun ξ : H →ᵇ ℝ => ξ x) heq
      simp at hx ⊢
      linarith
    have : η = 0 := (smul_eq_zero.1 this).resolve_left (by norm_num)
    exact hη_ne this
  let χfun : H → ℤˣ := fun g => if L g η = η then 1 else -1
  have hχ_spec : ∀ g : H, L g η = ((χfun g : ℤ) : ℝ) • η := by
    intro g
    dsimp only [χfun]
    split_ifs with h
    · simpa using h
    · have hneg : L g η = -η := (hL_η g).resolve_left h
      rw [hneg]
      ext x
      simp
  have hex_y : ∃ y₀ : H, η y₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hη_ne (by ext x; exact hall x)
  obtain ⟨y₀, hy₀⟩ := hex_y
  let χ : H →* ℤˣ :=
    { toFun := χfun
      map_one' := by simp [χfun]
      map_mul' := fun a b => by
        have h1 : L (a * b) η = ((χfun (a * b) : ℤ) : ℝ) • η := hχ_spec (a * b)
        have h2 : L (a * b) η = (((χfun a * χfun b : ℤˣ) : ℤ) : ℝ) • η := by
          rw [map_mul, Module.End.mul_apply, hχ_spec b, map_smul, hχ_spec a, smul_smul]
          push_cast
          ring_nf
        have h12 : (((χfun (a * b) : ℤ) : ℝ) • η) y₀ =
            ((((χfun a * χfun b : ℤˣ) : ℤ) : ℝ) • η) y₀ :=
          congr_arg (fun ξ : H →ᵇ ℝ => ξ y₀) (h1.symm.trans h2)
        have hcoef : ((χfun (a * b) : ℤ) : ℝ) = (((χfun a * χfun b : ℤˣ) : ℤ) : ℝ) :=
          mul_right_cancel₀ hy₀ (by simpa using h12)
        exact Units.ext (Int.cast_injective (α := ℝ) hcoef) }
  have hχ_x₀ : χ x₀ = -1 := by
    change (if L x₀ η = η then (1 : ℤˣ) else -1) = -1
    rw [if_neg]
    rw [hL_x₀_η]
    exact hη_ne_neg.symm
  have hχ_open : ∀ s : Set ℤˣ, IsOpen (χ ⁻¹' s) := by
    have hval : ∀ g : H, ((χ g : ℤ) : ℝ) = η (g * y₀) / η y₀ := by
      intro g
      have h1 : η (g * y₀) = ((χfun g : ℤ) : ℝ) * η y₀ := by
        simpa [hL_apply] using congr_arg (fun ξ : H →ᵇ ℝ => ξ y₀) (hχ_spec g)
      change ((χfun g : ℤ) : ℝ) = η (g * y₀) / η y₀
      rw [h1, mul_div_cancel_right₀ _ hy₀]
    have hcont_val : Continuous (fun g : H => ((χ g : ℤ) : ℝ)) := by
      have : (fun g : H => ((χ g : ℤ) : ℝ)) = fun g : H => η (g * y₀) / η y₀ := funext hval
      rw [this]
      exact (η.continuous.comp (continuous_mul_const y₀)).div_const (η y₀)
    intro s
    have hpre : χ ⁻¹' s =
        (if (1 : ℤˣ) ∈ s then (fun g => ((χ g : ℤ) : ℝ)) ⁻¹' Set.Ioi 0 else ∅) ∪
        (if (-1 : ℤˣ) ∈ s then (fun g => ((χ g : ℤ) : ℝ)) ⁻¹' Set.Iio 0 else ∅) := by
      ext g
      rcases Int.units_eq_one_or (χ g) with h1 | hm1
      · simp [h1]
      · simp [hm1]
    rw [hpre]
    refine IsOpen.union ?_ ?_
    · split_ifs
      · exact isOpen_Ioi.preimage hcont_val
      · exact isOpen_empty
    · split_ifs
      · exact isOpen_Iio.preimage hcont_val
      · exact isOpen_empty
  exact ⟨χ, hχ_open, hχ_x₀⟩

end CompactExponentTwo

section Counterexample

universe u

/-- Discrete copy of `ℤˣ` so it has unambiguous compact/T2/group-topology instances. -/
private def DUnits : Type := ℤˣ

private instance : CommGroup DUnits := inferInstanceAs (CommGroup ℤˣ)
private instance : DecidableEq DUnits := inferInstanceAs (DecidableEq ℤˣ)
private instance : Finite DUnits := inferInstanceAs (Finite ℤˣ)
private instance : TopologicalSpace DUnits := ⊥
private instance : DiscreteTopology DUnits := ⟨rfl⟩
private instance : CompactSpace DUnits := Finite.compactSpace
private instance : T2Space DUnits := inferInstance
private instance : IsTopologicalGroup DUnits :=
  { continuous_mul := continuous_of_discreteTopology
    continuous_inv := continuous_of_discreteTopology }

private def dunitsEquiv : DUnits ≃* ℤˣ := MulEquiv.refl ℤˣ

/-- The underlying group `∏ k : ℕ, (Fin (2 ^ k) → DUnits)`, lifted to universe `u`,
equipped with the compact product topology. -/
private structure CompactG : Type u where
  val : ULift.{u} (∀ k : ℕ, Fin (2 ^ k) → DUnits)

private instance : CommGroup CompactG.{u} where
  mul a b := ⟨a.val * b.val⟩
  one := ⟨1⟩
  inv a := ⟨a.val⁻¹⟩
  mul_assoc a b c := by cases a; cases b; cases c; exact congrArg CompactG.mk (mul_assoc _ _ _)
  one_mul a := by cases a; exact congrArg CompactG.mk (one_mul _)
  mul_one a := by cases a; exact congrArg CompactG.mk (mul_one _)
  inv_mul_cancel a := by cases a; exact congrArg CompactG.mk (inv_mul_cancel _)
  mul_comm a b := by cases a; cases b; exact congrArg CompactG.mk (mul_comm _ _)

private instance : TopologicalSpace CompactG.{u} :=
  TopologicalSpace.induced (fun x : CompactG.{u} => x.val.down) inferInstance

private def compactGEquiv : CompactG.{u} ≃ₜ (∀ k : ℕ, Fin (2 ^ k) → DUnits) where
  toFun x := x.val.down
  invFun f := ⟨ULift.up f⟩
  left_inv := fun ⟨⟨_⟩⟩ => rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

private instance : CompactSpace CompactG.{u} := compactGEquiv.symm.compactSpace
private instance : T2Space CompactG.{u} := compactGEquiv.isEmbedding.t2Space
private instance : IsTopologicalGroup CompactG.{u} where
  continuous_mul := continuous_induced_rng.2 <|
    continuous_mul.comp ((compactGEquiv.continuous.comp continuous_fst).prodMk
      (compactGEquiv.continuous.comp continuous_snd))
  continuous_inv := continuous_induced_rng.2 <| continuous_inv.comp compactGEquiv.continuous

/-- Same abstract group equipped with the strictly finer block-density topology `τ`. -/
private structure FineG : Type u where
  val : ULift.{u} (∀ k : ℕ, Fin (2 ^ k) → DUnits)

private lemma fineG_ext {a b : FineG.{u}} (h : a.val.down = b.val.down) : a = b := by
  cases a; cases b; exact congrArg FineG.mk (ULift.ext _ _ h)

private instance : CommGroup FineG.{u} where
  mul a b := ⟨a.val * b.val⟩
  one := ⟨1⟩
  inv a := ⟨a.val⁻¹⟩
  mul_assoc a b c := by cases a; cases b; cases c; exact congrArg FineG.mk (mul_assoc _ _ _)
  one_mul a := by cases a; exact congrArg FineG.mk (one_mul _)
  mul_one a := by cases a; exact congrArg FineG.mk (mul_one _)
  inv_mul_cancel a := by cases a; exact congrArg FineG.mk (inv_mul_cancel _)
  mul_comm a b := by cases a; cases b; exact congrArg FineG.mk (mul_comm _ _)

private def toCompact : FineG.{u} →* CompactG.{u} where
  toFun x := ⟨x.val⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private def ofCompact : CompactG.{u} →* FineG.{u} where
  toFun x := ⟨x.val⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma toCompact_ofCompact (x : CompactG.{u}) : toCompact (ofCompact x) = x := rfl
private lemma ofCompact_toCompact (x : FineG.{u}) : ofCompact (toCompact x) = x := rfl
private lemma toCompact_injective : Function.Injective (toCompact : FineG.{u} → CompactG.{u}) :=
  fun x y h => by rw [← ofCompact_toCompact x, ← ofCompact_toCompact y, h]

private def supportCard (x : FineG.{u}) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (2 ^ k) => x.val.down k i ≠ 1).card

private def ballSet (m : ℕ) : Set FineG.{u} :=
  { x | ∀ k : ℕ, 2 ^ m * supportCard x k ≤ 2 ^ k }

private lemma fineG_sq (x : FineG.{u}) : x * x = 1 := by
  apply fineG_ext
  funext k i
  rcases Int.units_eq_one_or (dunitsEquiv (x.val.down k i)) with h | h
  · have h' : x.val.down k i = 1 := dunitsEquiv.injective (by simpa using h)
    show x.val.down k i * x.val.down k i = 1
    rw [h', mul_one]
  · have h' : dunitsEquiv (x.val.down k i * x.val.down k i) = 1 := by rw [map_mul, h]; decide
    exact dunitsEquiv.injective h'

private lemma fineG_inv (x : FineG.{u}) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right (fineG_sq x)

private lemma supportCard_one (k : ℕ) : supportCard (1 : FineG.{u}) k = 0 := by
  simp [supportCard]
  intro i
  rfl

private lemma supportCard_mul_le (x y : FineG.{u}) (k : ℕ) :
    supportCard (x * y) k ≤ supportCard x k + supportCard y k := by
  unfold supportCard
  calc (Finset.univ.filter fun i : Fin (2 ^ k) => (x * y).val.down k i ≠ 1).card
      ≤ ((Finset.univ.filter fun i : Fin (2 ^ k) => x.val.down k i ≠ 1) ∪
          (Finset.univ.filter fun i : Fin (2 ^ k) => y.val.down k i ≠ 1)).card := by
        refine Finset.card_le_card fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
        by_contra h
        push Not at h
        apply hi
        show x.val.down k i * y.val.down k i = 1
        rw [h.1, h.2, mul_one]
    _ ≤ _ := Finset.card_union_le _ _

private lemma ballSet_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    (ballSet m₂ : Set FineG.{u}) ⊆ ballSet m₁ := by
  intro x hx k
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h)).trans (hx k)

private def gfb : GroupFilterBasis FineG.{u} :=
  groupFilterBasisOfComm
    (Set.range (ballSet.{u}))
    ⟨ballSet 0, 0, rfl⟩
    (by
      rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
      exact ⟨ballSet (max m₁ m₂), ⟨max m₁ m₂, rfl⟩,
        Set.subset_inter (ballSet_mono (le_max_left _ _)) (ballSet_mono (le_max_right _ _))⟩)
    (by
      rintro _ ⟨m, rfl⟩ k
      simp [supportCard_one])
    (by
      rintro _ ⟨m, rfl⟩
      refine ⟨ballSet (m + 1), ⟨m + 1, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, y, hy, rfl⟩ k
      have h1 := hx k
      have h2 := hy k
      have h3 := supportCard_mul_le x y k
      have hmul : 2 * (2 ^ m * supportCard (x * y) k) ≤ 2 * 2 ^ k := by
        calc 2 * (2 ^ m * supportCard (x * y) k)
            = 2 ^ (m + 1) * supportCard (x * y) k := by rw [pow_succ']; ring
          _ ≤ 2 ^ (m + 1) * (supportCard x k + supportCard y k) := Nat.mul_le_mul_left _ h3
          _ = 2 ^ (m + 1) * supportCard x k + 2 ^ (m + 1) * supportCard y k := mul_add _ _ _
          _ ≤ 2 ^ k + 2 ^ k := add_le_add h1 h2
          _ = 2 * 2 ^ k := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by norm_num))
    (by
      rintro _ ⟨m, rfl⟩
      refine ⟨ballSet m, ⟨m, rfl⟩, ?_⟩
      intro x hx
      simpa [fineG_inv] using hx)

private instance : TopologicalSpace FineG.{u} := gfb.topology
private instance : IsTopologicalGroup FineG.{u} := gfb.isTopologicalGroup

private lemma continuous_toCompact : Continuous (toCompact : FineG.{u} → CompactG.{u}) := by
  rw [continuous_induced_rng]
  refine continuous_pi fun k => continuous_pi fun i => ?_
  rw [continuous_discrete_rng]
  intro v
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rw [(gfb.nhds_hasBasis x).mem_iff]
  refine ⟨ballSet (k + 1), ⟨k + 1, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hyk : y.val.down k i = 1 := by
    by_contra hne
    have hcard : 1 ≤ supportCard y k := by
      unfold supportCard
      exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩⟩
    have hle := hy k
    have h2 : 2 ^ (k + 1) ≤ 2 ^ k := by
      calc 2 ^ (k + 1) = 2 ^ (k + 1) * 1 := (mul_one _).symm
        _ ≤ 2 ^ (k + 1) * supportCard y k := Nat.mul_le_mul_left _ hcard
        _ ≤ 2 ^ k := hle
    have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
    rw [pow_succ'] at h2
    omega
  show x.val.down k i * y.val.down k i = v
  rw [hyk, mul_one]
  exact hx

private lemma isClosed_image_ballSet (m : ℕ) :
    IsClosed ((toCompact : FineG.{u} → CompactG.{u}) '' ballSet m) := by
  have hset : ((toCompact : FineG.{u} → CompactG.{u}) '' ballSet m) =
      ⋂ k : ℕ, (fun x : CompactG.{u} => x.val.down k) ⁻¹'
        { f : Fin (2 ^ k) → DUnits |
          2 ^ m * (Finset.univ.filter fun i => f i ≠ 1).card ≤ 2 ^ k } := by
    ext x
    simp only [Set.mem_image, ballSet, supportCard, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩ k
      exact hy k
    · intro hx
      exact ⟨ofCompact x, hx, rfl⟩
  rw [hset]
  refine isClosed_iInter fun k => ?_
  have hcont_k : Continuous (fun x : CompactG.{u} => x.val.down k) :=
    (continuous_apply k).comp compactGEquiv.continuous
  exact (isClosed_discrete _).preimage hcont_k

/-- Splitting lemma: any element vanishing on coordinates `k < m` is a product of `2 ^ m`
elements of `ballSet m`. -/
private lemma mem_closure_ballSet_of_vanish {m : ℕ} (x : FineG.{u})
    (hx : ∀ k < m, x.val.down k = 1) :
    ∃ y : Fin (2 ^ m) → FineG.{u}, (∀ r, y r ∈ ballSet m) ∧ ∏ r : Fin (2 ^ m), y r = x := by
  let y : Fin (2 ^ m) → FineG.{u} := fun r =>
    ⟨ULift.up fun k i => if m ≤ k ∧ i.val % 2 ^ m = r.val then x.val.down k i else 1⟩
  refine ⟨y, ?_, ?_⟩
  · intro r k
    by_cases hkm : m ≤ k
    · have hcard : supportCard (y r) k ≤ 2 ^ (k - m) := by
        unfold supportCard
        have hsub : (Finset.univ.filter fun i : Fin (2 ^ k) => (y r).val.down k i ≠ 1) ⊆
            (Finset.univ.filter fun i : Fin (2 ^ k) => i.val % 2 ^ m = r.val) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, y] at hi ⊢
          by_contra hne
          apply hi
          simp [hne]
        refine (Finset.card_le_card hsub).trans ?_
        let f : Fin (2 ^ (k - m)) → Fin (2 ^ k) := fun j =>
          ⟨j.val * 2 ^ m + r.val, by
            have h1 : j.val + 1 ≤ 2 ^ (k - m) := j.isLt
            have h2 : (j.val + 1) * 2 ^ m ≤ 2 ^ (k - m) * 2 ^ m := Nat.mul_le_mul_right _ h1
            have h3 : 2 ^ (k - m) * 2 ^ m = 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hkm]
            calc j.val * 2 ^ m + r.val < j.val * 2 ^ m + 2 ^ m := Nat.add_lt_add_left r.isLt _
              _ = (j.val + 1) * 2 ^ m := by ring
              _ ≤ 2 ^ (k - m) * 2 ^ m := h2
              _ = 2 ^ k := h3⟩
        have hsurj : (Finset.univ.filter fun i : Fin (2 ^ k) => i.val % 2 ^ m = r.val) ⊆
            Finset.univ.image f := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine Finset.mem_image.2 ⟨⟨i.val / 2 ^ m, ?_⟩, Finset.mem_univ _, ?_⟩
          · have hpow : 2 ^ k = 2 ^ (k - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hkm]
            have hlt : i.val < 2 ^ (k - m) * 2 ^ m := hpow ▸ i.isLt
            exact Nat.div_lt_of_lt_mul (by linarith)
          · apply Fin.ext
            dsimp [f]
            have := Nat.div_add_mod i.val (2 ^ m)
            rw [hi] at this
            linarith
        exact (Finset.card_le_card hsurj).trans (Finset.card_image_le.trans (by simp))
      calc 2 ^ m * supportCard (y r) k ≤ 2 ^ m * 2 ^ (k - m) := Nat.mul_le_mul_left _ hcard
        _ = 2 ^ k := by rw [← pow_add, Nat.add_sub_of_le hkm]
    · have h0 : supportCard (y r) k = 0 := by
        unfold supportCard
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        simp [y, hkm]
      simp [h0]
  · apply fineG_ext
    funext k i
    have hprod : ∀ s : Finset (Fin (2 ^ m)),
        (∏ r ∈ s, y r).val.down k i = ∏ r ∈ s, (y r).val.down k i := by
      intro s
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        show (y a).val.down k i * (∏ r ∈ s, y r).val.down k i = _
        rw [ih]
    rw [hprod Finset.univ]
    by_cases hkm : m ≤ k
    · let r₀ : Fin (2 ^ m) := ⟨i.val % 2 ^ m, Nat.mod_lt _ (pow_pos (by norm_num) m)⟩
      rw [Finset.prod_eq_single r₀]
      · simp [y, hkm, r₀]
      · intro r _ hr
        have hne : i.val % 2 ^ m ≠ r.val := fun heq => hr (Fin.ext heq.symm)
        simp [y, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · push Not at hkm
      have hxk : x.val.down k i = 1 := congr_fun (hx k hkm) i
      rw [hxk]
      refine Finset.prod_eq_one fun r _ => ?_
      simp [y, not_le.2 hkm]

private lemma fineG_complete : OMA.S_mo_271680.IsCompleteGroup FineG.{u} := by
  intro F hFne hFcauchy
  have hFmap_ne : (Filter.map (toCompact : FineG.{u} → CompactG.{u}) F).NeBot :=
    hFne.map _
  obtain ⟨c₀, -, hc₀⟩ := isCompact_univ.exists_clusterPt (f := Filter.map toCompact F) (by simp)
  refine ⟨ofCompact c₀, ?_⟩
  rw [(gfb.nhds_hasBasis (ofCompact c₀)).ge_iff]
  rintro _ ⟨m, rfl⟩
  have hBm : ballSet m ∈ 𝓝 (1 : FineG.{u}) := gfb.mem_nhds_one ⟨m, rfl⟩
  obtain ⟨A, hAF, hAcauchy⟩ := hFcauchy _ hBm
  refine Filter.mem_of_superset hAF fun a ha => ?_
  have hAsub : toCompact '' A ⊆ (fun y : CompactG.{u} => toCompact a * y) '' (toCompact '' ballSet m) := by
    rintro _ ⟨b, hb, rfl⟩
    refine ⟨toCompact (a⁻¹ * b), ⟨a⁻¹ * b, hAcauchy a ha b hb, rfl⟩, ?_⟩
    dsimp only
    rw [← map_mul, mul_inv_cancel_left]
  have hclosed : IsClosed ((fun y : CompactG.{u} => toCompact a * y) '' (toCompact '' ballSet m)) :=
    (Homeomorph.mulLeft (toCompact a)).isClosed_image.2 (isClosed_image_ballSet m)
  have hc₀_mem : c₀ ∈ (fun y : CompactG.{u} => toCompact a * y) '' (toCompact '' ballSet m) := by
    have hcl : c₀ ∈ closure ((fun y : CompactG.{u} => toCompact a * y) '' (toCompact '' ballSet m)) := by
      rw [mem_closure_iff_clusterPt]
      exact hc₀.mono (Filter.le_principal_iff.2 (Filter.mem_of_superset (Filter.image_mem_map hAF) hAsub))
    rwa [hclosed.closure_eq] at hcl
  obtain ⟨_, ⟨b, hb, rfl⟩, hax⟩ := hc₀_mem
  refine ⟨b, hb, ?_⟩
  apply toCompact_injective
  rw [map_mul, toCompact_ofCompact, ← hax, mul_assoc, ← map_mul, fineG_sq, map_one, mul_one]

private lemma fineG_bohrCompact : OMA.S_mo_271680.BohrCompact FineG.{u} := by
  refine ⟨?_, ?_⟩
  · exact ⟨CompactG.{u}, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      toCompact, continuous_toCompact, toCompact_injective⟩
  · intro K _ _ _ _ _ h hcont
    let Hsub : Subgroup K := h.range.topologicalClosure
    have hH_closed : IsClosed (Hsub : Set K) := Subgroup.isClosed_topologicalClosure _
    have _ : CompactSpace Hsub := isCompact_iff_compactSpace.1 hH_closed.isCompact
    have hdense : Dense { x : Hsub | (x : K) ∈ h.range } := by
      intro ⟨x, hx⟩
      rw [mem_closure_iff_nhds]
      intro U hU
      rw [nhds_induced] at hU
      obtain ⟨V, hV, hVsub⟩ := hU
      obtain ⟨y, hyV, hyrange⟩ := mem_closure_iff_nhds.1 hx V hV
      exact ⟨⟨y, subset_closure hyrange⟩, hVsub hyV, hyrange⟩
    have hH_comm : ∀ a b : Hsub, a * b = b * a := by
      have heq_on : Set.EqOn (fun p : Hsub × Hsub => p.1 * p.2) (fun p : Hsub × Hsub => p.2 * p.1)
          ({ x : Hsub | (x : K) ∈ h.range } ×ˢ { x : Hsub | (x : K) ∈ h.range }) := by
        rintro ⟨⟨a, _⟩, ⟨b, _⟩⟩ ⟨⟨ga, rfl⟩, ⟨gb, rfl⟩⟩
        apply Subtype.ext
        change h ga * h gb = h gb * h ga
        rw [← map_mul, ← map_mul, mul_comm]
      have hfun := Continuous.ext_on (hdense.prod hdense) continuous_mul
        (continuous_mul.comp continuous_swap) heq_on
      intro a b
      exact congr_fun hfun (a, b)
    have hH_sq : ∀ a : Hsub, a * a = 1 := by
      have heq_on : Set.EqOn (fun a : Hsub => a * a) (fun _ : Hsub => (1 : Hsub))
          { x : Hsub | (x : K) ∈ h.range } := by
        rintro ⟨a, _⟩ ⟨ga, rfl⟩
        apply Subtype.ext
        change h ga * h ga = 1
        rw [← map_mul, fineG_sq, map_one]
      have hfun := Continuous.ext_on hdense (continuous_id.mul continuous_id)
        continuous_const heq_on
      intro a
      exact congr_fun hfun a
    -- Embed `Hsub` into `∏ χ, DUnits` via continuous homomorphisms `Hsub →* DUnits`
    let I := { χ : Hsub →* DUnits // Continuous χ }
    let Φ : Hsub → (I → DUnits) := fun x χ => χ.1 x
    have hΦ_cont : Continuous Φ := continuous_pi fun χ => χ.2
    have hΦ_inj : Function.Injective Φ := by
      intro a b hab
      by_contra hne
      have hne1 : a * b⁻¹ ≠ 1 := fun h1 => hne (mul_inv_eq_one.1 h1)
      obtain ⟨χ₀, hχopen, hχne⟩ :=
        exists_continuous_hom_units_int hH_comm hH_sq (a * b⁻¹) hne1
      let χ : Hsub →* DUnits := dunitsEquiv.symm.toMonoidHom.comp χ₀
      have hχcont : Continuous χ := continuous_def.2 fun s _ => by
        change IsOpen (χ₀ ⁻¹' (dunitsEquiv.symm ⁻¹' s))
        exact hχopen _
      have heq_ab : χ a = χ b := congr_fun hab ⟨χ, hχcont⟩
      have h1 : χ (a * b⁻¹) = 1 := by rw [map_mul, map_inv, heq_ab, mul_inv_cancel]
      have h1' : χ₀ (a * b⁻¹) = 1 := dunitsEquiv.symm.injective h1
      rw [hχne] at h1'
      exact absurd h1' (by decide)
    have hΦ_emb : Topology.IsInducing Φ := (hΦ_cont.isClosedEmbedding hΦ_inj).isInducing
    -- Factor `h` through `CompactG` via `hC : CompactG →* Hsub`
    let hF : FineG.{u} →* Hsub :=
      { toFun := fun g => ⟨h g, subset_closure ⟨g, rfl⟩⟩
        map_one' := Subtype.ext h.map_one
        map_mul' := fun a b => Subtype.ext (h.map_mul a b) }
    let hC : CompactG.{u} →* Hsub := hF.comp ofCompact
    have hhC_cont : Continuous hC := by
      rw [hΦ_emb.continuous_iff]
      refine continuous_pi fun ⟨χ, hχcont⟩ => ?_
      let ψF : FineG.{u} →* DUnits := χ.comp hF
      have hψF_cont : Continuous ψF := hχcont.comp (hcont.subtype_mk _)
      have hker_nhds : ψF ⁻¹' {1} ∈ 𝓝 (1 : FineG.{u}) :=
        ((isOpen_discrete _).preimage hψF_cont).mem_nhds (by simp)
      rw [gfb.nhds_one_hasBasis.mem_iff] at hker_nhds
      obtain ⟨_, ⟨m, rfl⟩, hBm_sub⟩ := hker_nhds
      have hvanish : ∀ x : FineG.{u}, (∀ k < m, x.val.down k = 1) → ψF x = 1 := by
        intro x hx
        obtain ⟨y, hyB, hyprod⟩ := mem_closure_ballSet_of_vanish x hx
        rw [← hyprod, map_prod]
        exact Finset.prod_eq_one fun r _ => hBm_sub (hyB r)
      change Continuous (fun c : CompactG.{u} => χ (hC c))
      rw [continuous_discrete_rng]
      intro v
      rw [isOpen_iff_mem_nhds]
      intro c hc
      let U : Set CompactG.{u} :=
        ⋂ k ∈ Finset.range m, (fun z : CompactG.{u} => z.val.down k) ⁻¹' {c.val.down k}
      have hU_open : IsOpen U := by
        refine isOpen_biInter_finset fun k _ => ?_
        have hcont_k : Continuous (fun z : CompactG.{u} => z.val.down k) :=
          (continuous_apply k).comp compactGEquiv.continuous
        exact (isOpen_discrete _).preimage hcont_k
      refine Filter.mem_of_superset (hU_open.mem_nhds (by simp [U])) fun z hz => ?_
      have hzk : ∀ k < m, (ofCompact c⁻¹ * ofCompact z).val.down k = 1 := by
        intro k hk
        have hzck : z.val.down k = c.val.down k := by
          simpa using (Set.mem_iInter₂.1 hz) k (Finset.mem_range.2 hk)
        funext i
        show (c.val.down k i)⁻¹ * z.val.down k i = 1
        rw [hzck, inv_mul_cancel]
      have hdiff : ψF (ofCompact c⁻¹ * ofCompact z) = 1 := hvanish _ hzk
      have heq_cz : χ (hC z) = χ (hC c) := by
        have : (χ (hC c))⁻¹ * χ (hC z) = 1 := by
          simpa [ψF, hC, map_mul, map_inv] using hdiff
        exact (inv_mul_eq_one.1 this).symm
      show χ (hC z) = v
      rw [heq_cz]
      exact hc
    have hrange : Set.range h = Set.range (fun c : CompactG.{u} => (hC c : K)) := by
      ext y
      simp only [Set.mem_range]
      constructor
      · rintro ⟨g, rfl⟩; exact ⟨toCompact g, rfl⟩
      · rintro ⟨c, rfl⟩; exact ⟨ofCompact c, rfl⟩
    rw [hrange]
    exact isCompact_range (continuous_subtype_val.comp hhC_cont)

private lemma fineG_not_compact : ¬ CompactSpace FineG.{u} := by
  intro hcomp
  let e : FineG.{u} ≃ CompactG.{u} :=
    { toFun := toCompact
      invFun := ofCompact
      left_inv := ofCompact_toCompact
      right_inv := toCompact_ofCompact }
  let hhomeo : FineG.{u} ≃ₜ CompactG.{u} :=
    Continuous.homeoOfEquivCompactToT2 (f := e) continuous_toCompact
  have hB1_nhds : toCompact '' ballSet 1 ∈ 𝓝 (1 : CompactG.{u}) := by
    have hB1 : ballSet 1 ∈ 𝓝 (1 : FineG.{u}) := gfb.mem_nhds_one ⟨1, rfl⟩
    have hmap : Filter.map toCompact (𝓝 1) = 𝓝 (1 : CompactG.{u}) := hhomeo.map_nhds_eq 1
    rw [← hmap]
    exact Filter.image_mem_map hB1
  rw [nhds_induced, Filter.mem_comap] at hB1_nhds
  obtain ⟨W, hW, hWsub⟩ := hB1_nhds
  rw [nhds_pi, Filter.mem_pi'] at hW
  obtain ⟨s, t, ht, htsub⟩ := hW
  let n : ℕ := s.sup id + 1
  have hn_not_mem : n ∉ s := by
    intro hmem
    have : n ≤ s.sup id := Finset.le_sup (f := id) hmem
    omega
  let negOne : DUnits := dunitsEquiv.symm (-1)
  have hnegOne_ne : negOne ≠ 1 := by
    intro h
    have := congr_arg dunitsEquiv h
    simp [negOne] at this
  let cbad : CompactG.{u} :=
    ⟨ULift.up fun k _ => if k = n then negOne else 1⟩
  have hcbad_in : cbad ∈ toCompact '' ballSet 1 := by
    refine hWsub (htsub fun k hk => ?_)
    have hkn : k ≠ n := fun heq => hn_not_mem (heq ▸ hk)
    have h1 : cbad.val.down k = (1 : CompactG.{u}).val.down k := by
      funext i; simp [cbad, hkn]; rfl
    dsimp only
    rw [h1]
    exact mem_of_mem_nhds (ht k)
  obtain ⟨xbad, hxbad_in, hxbad_eq⟩ := hcbad_in
  have hcontra := hxbad_in n
  have hcard_n : supportCard xbad n = 2 ^ n := by
    unfold supportCard
    have : (Finset.univ.filter fun i : Fin (2 ^ n) => xbad.val.down n i ≠ 1) = Finset.univ := by
      ext i
      have hval : xbad.val.down n i = cbad.val.down n i := by
        rw [← hxbad_eq]; rfl
      simp [hval, cbad, hnegOne_ne]
    rw [this, Finset.card_univ, Fintype.card_fin]
  rw [hcard_n] at hcontra
  have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
  omega

end Counterexample

end OMA.P_mo_271680

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271680.main) := by
  intro hmain
  exact OMA.P_mo_271680.fineG_not_compact
    (hmain OMA.P_mo_271680.FineG OMA.P_mo_271680.fineG_complete OMA.P_mo_271680.fineG_bohrCompact)
