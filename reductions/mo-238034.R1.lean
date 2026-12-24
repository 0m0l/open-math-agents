import OMAStatements.S_mo_238034

-- Problem: Number of critical points of a smooth function
-- Upstream: formal-conjectures statements/mo-238034.lean:0 (declaration OMA.S_mo_238034.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)
-- Reduction to three steps.
-- H1: a homotopy four-sphere which stays non-standard after removing a point.
--     CAUTION: H1 rests on a claim that is not independently verified (as of 23 December 2026):
--     Theorem 1.1(3) of the OpenAI manuscript Exotic four-spheres detected by Khovanov homology
--     (4 December 2026). The known Lean proofs that an exotic four-sphere exists do not give H1.
-- H2: the theorem of Whitehead that a finite simplicial complex with contractible realisation is
--     joined to a point by elementary expansions and collapses (the Whitehead group of the trivial
--     group is zero).
-- H3: a homotopy four-sphere without a point is contractible.
-- Everything else is proved below from Mathlib:
-- * the strong Reeb theorem: a smooth function with at most two critical points, degenerate or not,
--   forces the punctured manifold to be the standard Euclidean space;
-- * the stable disc theorem from H2: a smooth compact contractible domain in a Euclidean space,
--   multiplied by a disc of large dimension with rounded corners, is carried onto the standard ball
--   by a diffeomorphism of the ambient space (thickenings of nerves of families of convex sets);
-- * the construction, from the stable disc theorem and H3, of a Morse function on the product with
--   a Euclidean space, quadratic at infinity, with at most two critical points.

open scoped ContDiff Manifold Topology NNReal
open Set Filter Function

namespace OMA.R_mo_238034_R1

/-- Step 1. There is a closed smooth homotopy four-sphere which does not become diffeomorphic to
the standard four-space after removing a point. -/
def H1 : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
    (_ : CompactSpace M) (_ : ChartedSpace (S_mo_238034.Euclidean 4) M)
    (_ : IsManifold (𝓘(ℝ, S_mo_238034.Euclidean 4)) ∞ M),
    Nonempty (ContinuousMap.HomotopyEquiv M (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) ∧
      ∀ q : M, IsEmpty (Diffeomorph (𝓘(ℝ, S_mo_238034.Euclidean 4)) (𝓘(ℝ, S_mo_238034.Euclidean 4))
        (⟨{q}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens M) (S_mo_238034.Euclidean 4) ∞)

/-- Step 2. The theorem of Whitehead for the trivial group. A finite abstract simplicial complex
`K` (vertices are natural numbers) with contractible geometric realisation is joined to the point
`{{0}}` by a chain of elementary expansions and collapses. An elementary expansion adds a simplex
`σ` together with its free face `σ.erase a`. -/
def H2 : Prop :=
  ∀ K : Finset (Finset ℕ), (∀ s ∈ K, s.Nonempty) →
    (∀ s ∈ K, ∀ t ⊆ s, t.Nonempty → t ∈ K) →
    ContractibleSpace {y : ℕ → ℝ | (∀ i, 0 ≤ y i) ∧
      ∃ s ∈ K, (∀ i ∉ s, y i = 0) ∧ ∑ i ∈ s, y i = 1} →
    Relation.EqvGen (fun K K' : Finset (Finset ℕ) =>
      (∀ s ∈ K, s.Nonempty) ∧ (∀ s ∈ K, ∀ t ⊆ s, t.Nonempty → t ∈ K) ∧
      ∃ σ a, a ∈ σ ∧ (σ.erase a).Nonempty ∧ σ ∉ K ∧ σ.erase a ∉ K ∧
        (∀ t ⊆ σ, t.Nonempty → t ≠ σ → t ≠ σ.erase a → t ∈ K) ∧
        K' = insert σ (insert (σ.erase a) K)) K {{0}}

/-- Step 3. A closed smooth homotopy four-sphere becomes contractible after removing a point. -/
def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M],
    Nonempty (ContinuousMap.HomotopyEquiv M (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) →
      ∀ q : M, ContractibleSpace ({q}ᶜ : Set M)

section Perturb
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A small smooth perturbation of the identity is a diffeomorphism. -/
lemma exists_diffeo_of_small {w : E → E} (hw : ContDiff ℝ ∞ w)
    (hb : ∀ x, ‖fderiv ℝ w x‖ ≤ 1 / 2) :
    ∃ h : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ∀ x, h x = x + w x := by
  have hlip : LipschitzWith (1 / 2 : ℝ≥0) w := by
    refine lipschitzWith_of_nnnorm_fderiv_le (hw.differentiable (by simp)) (fun x => ?_)
    have := hb x
    rw [← NNReal.coe_le_coe]
    simpa using this
  have happ : ApproximatesLinearOn (fun x => x + w x)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ (1 / 2 : ℝ≥0) := by
    intro x _ y _
    have h1 := hlip.norm_sub_le x y
    have h2 : x + w x - (y + w y) - ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (x - y)
        = w x - w y := by
      simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.coe_id', id_eq]
      abel
    rw [h2]
    exact h1
  have hc : Subsingleton E ∨ (1 / 2 : ℝ≥0) <
      ‖((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · right
      have : ‖((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E →L[ℝ] E)‖₊ = 1 := by
        rw [← NNReal.coe_inj]
        simp
      rw [this]
      norm_num
  let H : E ≃ₜ E := happ.toHomeomorph _ hc
  have hH : ∀ x, H x = x + w x := fun x => rfl
  have hHs : ContDiff ℝ ∞ (H : E → E) := by
    have : (H : E → E) = fun x => x + w x := funext hH
    rw [this]
    exact contDiff_id.add hw
  have hd : ∀ x, ∃ T : E ≃L[ℝ] E, HasFDerivAt H (T : E →L[ℝ] E) x := by
    intro x
    have hlt : ‖fderiv ℝ w x‖ < ‖((1 : (E →L[ℝ] E)ˣ)⁻¹ : (E →L[ℝ] E)ˣ).val‖⁻¹ ∨ Subsingleton E := by
      rcases subsingleton_or_nontrivial E with h | h
      · exact Or.inr h
      · left
        have := hb x
        simp
        linarith
    rcases hlt with hlt | hss
    · refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ E (Units.add 1 (fderiv ℝ w x) hlt), ?_⟩
      have h1 : HasFDerivAt (fun x => x + w x) (ContinuousLinearMap.id ℝ E + fderiv ℝ w x) x :=
        (hasFDerivAt_id x).add (hw.differentiable (by simp) x).hasFDerivAt
      have h2 : ((ContinuousLinearEquiv.unitsEquiv ℝ E (Units.add 1 (fderiv ℝ w x) hlt) : E ≃L[ℝ] E)
          : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + fderiv ℝ w x := by
        ext v
        simp
      rw [h2]
      exact h1
    · refine ⟨ContinuousLinearEquiv.refl ℝ E, ?_⟩
      have : (H : E → E) = id := funext fun y => Subsingleton.elim _ _
      rw [this]
      exact hasFDerivAt_id x
  choose T hT using hd
  refine ⟨{ toEquiv := H.toEquiv
            contMDiff_toFun := hHs.contMDiff
            contMDiff_invFun := (H.contDiff_symm hT hHs).contMDiff }, hH⟩

end Perturb

section Transfer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]

/-- A diffeomorphism of the model space supported in a compact part of a chart extends by the
identity to a diffeomorphism of the manifold. -/
lemma exists_transfer (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target)
    (h : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) {K : Set E} (hK : IsCompact K) (hKt : K ⊆ e.target)
    (hid : ∀ y, y ∉ K → h y = y) :
    ∃ H : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
      (∀ x ∈ e.source, H x = e.symm (h (e x))) ∧ (∀ x, x ∉ e.symm '' K → H x = x) := by
  classical
  let φ : (E → E) → M → M := fun g x => if x ∈ e.source then e.symm (g (e x)) else x
  have φ1 : ∀ g x, x ∈ e.source → φ g x = e.symm (g (e x)) := fun g x hx => if_pos hx
  have φ2 : ∀ g : E → E, (∀ y, y ∉ K → g y = y) → ∀ x, x ∉ e.symm '' K → φ g x = x := by
    intro g hg x hx
    by_cases hxs : x ∈ e.source
    · rw [φ1 g x hxs, hg, e.left_inv hxs]
      intro hxK
      exact hx ⟨e x, hxK, e.left_inv hxs⟩
    · exact if_neg hxs
  have hcl : IsClosed (e.symm '' K) :=
    (hK.image_of_continuousOn (e.continuousOn_symm.mono hKt)).isClosed
  have φ3 : ∀ g : E → E, ContDiff ℝ ∞ g → (∀ y, y ∉ K → g y = y) →
      (∀ y ∈ K, g y ∈ K) → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (φ g) := by
    intro g hg hgid hgK x
    by_cases hx : x ∈ e.symm '' K
    · have hxs : x ∈ e.source := by
        obtain ⟨y, hy, rfl⟩ := hx
        exact e.map_target (hKt hy)
      have hmaps : MapsTo (fun x => g (e x)) e.source e.target := by
        intro z hz
        by_cases hzK : e z ∈ K
        · exact hKt (hgK _ hzK)
        · show g (e z) ∈ e.target
          rw [hgid _ hzK]
          exact e.map_source hz
      have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x => e.symm (g (e x))) e.source :=
        he'.comp (hg.contMDiff.comp_contMDiffOn he) hmaps
      have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (φ g) e.source :=
        h1.congr (fun z hz => φ1 g z hz)
      exact h2.contMDiffAt (e.open_source.mem_nhds hxs)
    · have h1 : φ g =ᶠ[𝓝 x] id := by
        filter_upwards [hcl.isOpen_compl.mem_nhds hx] with z hz
        exact φ2 g hgid z hz
      exact contMDiffAt_id.congr_of_eventuallyEq h1
  have hK1 : ∀ y ∈ K, h y ∈ K := by
    intro y hy
    by_contra hn
    have h1 := hid _ hn
    have h2 := h.injective h1
    exact hn (h2.symm ▸ hy)
  have hid' : ∀ y, y ∉ K → h.symm y = y := by
    intro y hy
    have h1 := hid y hy
    calc h.symm y = h.symm (h y) := by rw [h1]
      _ = y := h.symm_apply_apply y
  have hK2 : ∀ y ∈ K, h.symm y ∈ K := by
    intro y hy
    by_contra hn
    have h1 := hid' _ hn
    have h2 := h.symm.injective h1
    exact hn (h2.symm ▸ hy)
  have hinv : ∀ g g' : E → E, (∀ y, g' (g y) = y) → (∀ y, y ∉ K → g y = y) →
      (∀ y ∈ K, g y ∈ K) → ∀ x, φ g' (φ g x) = x := by
    intro g g' hgg hgid hgK x
    by_cases hxs : x ∈ e.source
    · have ht : g (e x) ∈ e.target := by
        by_cases hzK : e x ∈ K
        · exact hKt (hgK _ hzK)
        · rw [hgid _ hzK]
          exact e.map_source hxs
      rw [φ1 g x hxs, φ1 g' _ (e.map_target ht), e.right_inv ht, hgg, e.left_inv hxs]
    · have h1 : φ g x = x := if_neg hxs
      rw [h1]
      exact if_neg hxs
  refine ⟨{ toFun := φ h
            invFun := φ h.symm
            left_inv := hinv h h.symm h.symm_apply_apply hid hK1
            right_inv := hinv h.symm h h.apply_symm_apply hid' hK2
            contMDiff_toFun := φ3 h h.contMDiff.contDiff hid hK1
            contMDiff_invFun := φ3 h.symm h.symm.contMDiff.contDiff hid' hK2 }, ?_, ?_⟩
  · exact fun x hx => φ1 h x hx
  · exact fun x hx => φ2 h hid x hx

end Transfer
section Descent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First order Taylor estimate with a Lipschitz derivative. -/
lemma taylor_le {G : E → ℝ} (hG : Differentiable ℝ G) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x y, ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ L * ‖x - y‖) (y v : E) :
    G (y + v) - G y ≤ fderiv ℝ G y v + L * ‖v‖ * ‖v‖ := by
  have hconv : Convex ℝ (Metric.closedBall y ‖v‖) := convex_closedBall y ‖v‖
  have h1 := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := G) (f' := fderiv ℝ G)
    (φ := fderiv ℝ G y) (C := L * ‖v‖) (x := y) (y := y + v)
    (fun x _ => (hG x).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx => (hL x y).trans (by
      have : ‖x - y‖ ≤ ‖v‖ := by simpa [dist_eq_norm] using hx
      gcongr))
    (Metric.mem_closedBall_self (norm_nonneg v)) (by simp)
  have h2 : y + v - y = v := by abel
  rw [h2] at h1
  have h3 := (abs_le.mp (by simpa [Real.norm_eq_abs] using h1)).2
  linarith

variable [FiniteDimensional ℝ E]

/-- The Riesz map as a continuous linear map. -/
lemma exists_riesz : ∃ T : (E →L[ℝ] ℝ) →L[ℝ] E,
    (∀ l : E →L[ℝ] ℝ, l (T l) = ‖l‖ * ‖l‖) ∧ ∀ l : E →L[ℝ] ℝ, ‖T l‖ = ‖l‖ := by
  refine ⟨LinearMap.mkContinuous
    { toFun := fun l => (InnerProductSpace.toDual ℝ E).symm l
      map_add' := fun l m => map_add _ l m
      map_smul' := fun c l => by
        simp } 1
      (fun l => by
        have h : ‖(InnerProductSpace.toDual ℝ E).symm l‖ = ‖l‖ :=
          (InnerProductSpace.toDual ℝ E).symm.norm_map l
        rw [one_mul]
        exact h.le), ?_, ?_⟩
  · intro l
    have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
      (x := (InnerProductSpace.toDual ℝ E).symm l) (y := l)
    have h2 : ‖(InnerProductSpace.toDual ℝ E).symm l‖ = ‖l‖ :=
      (InnerProductSpace.toDual ℝ E).symm.norm_map l
    calc l ((InnerProductSpace.toDual ℝ E).symm l)
        = inner ℝ ((InnerProductSpace.toDual ℝ E).symm l) ((InnerProductSpace.toDual ℝ E).symm l) :=
          h1.symm
      _ = ‖l‖ * ‖l‖ := by rw [real_inner_self_eq_norm_mul_norm, h2]
  · intro l
    exact (InnerProductSpace.toDual ℝ E).symm.norm_map l

/-- The derivative of a compactly supported smooth map is bounded. -/
lemma exists_fderiv_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {w : X → Y} (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) : ∃ C, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ w x‖ ≤ C := by
  have h1 : Continuous (fderiv ℝ w) := hw.continuous_fderiv (by simp)
  have h2 : HasCompactSupport (fderiv ℝ w) := hc.fderiv (𝕜 := ℝ)
  obtain ⟨C, hC⟩ := h2.exists_bound_of_continuous h1
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩
/-- Descent diffeomorphism for a compactly supported function on the model space. -/
lemma exists_descent_global {G χ : E → ℝ} (hGs : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (hχs : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1) :
    ∃ h : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      (∀ y, h y = y ↔ (χ y = 0 ∨ fderiv ℝ G y = 0)) ∧ (∀ y, h y = y ∨ G (h y) < G y) := by
  -- the derivative of G is Lipschitz
  have hG' : ContDiff ℝ ∞ (fderiv ℝ G) := hGs.fderiv_right (by simp)
  have hGc' : HasCompactSupport (fderiv ℝ G) := hGc.fderiv (𝕜 := ℝ)
  obtain ⟨L, hL0, hL⟩ := exists_fderiv_bound hG' hGc'
  have hLip : ∀ x y, ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ L * ‖x - y‖ := by
    intro x y
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
      (fun z _ => hG'.differentiable (by simp) z) (fun z _ => hL z) convex_univ
      (mem_univ y) (mem_univ x)
  obtain ⟨T, hT, hTn⟩ := exists_riesz (E := E)
  obtain ⟨V, hV⟩ : ∃ V : E → E, V = fun y => -(χ y • T (fderiv ℝ G y)) := ⟨_, rfl⟩
  have hVs : ContDiff ℝ ∞ V := by
    rw [hV]
    exact (hχs.smul (T.contDiff.comp hG')).neg
  have hVc : HasCompactSupport V := by
    have h1 : HasCompactSupport (fun y => χ y • T (fderiv ℝ G y)) := hχc.smul_right
    rw [hV]
    exact h1.neg
  obtain ⟨C, hC0, hC⟩ := exists_fderiv_bound hVs hVc
  obtain ⟨ε, hε, hεC, hεL⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * C ≤ 1 / 2 ∧ ε * L < 1 := by
    refine ⟨1 / (2 * (C + L + 1)), by positivity, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
  obtain ⟨h, hh⟩ := exists_diffeo_of_small (w := fun y => ε • V y) (contDiff_const.smul hVs)
    (fun x => by
      rw [fderiv_fun_const_smul (hVs.differentiable (by simp) x), norm_smul, Real.norm_eq_abs,
        abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left (hC x) hε.le).trans hεC)
  have hfix : ∀ y, h y = y ↔ (χ y = 0 ∨ fderiv ℝ G y = 0) := by
    intro y
    rw [hh]
    constructor
    · intro h1
      have h2 : ε • V y = 0 := by simpa using h1
      have h3 : V y = 0 := (smul_eq_zero.mp h2).resolve_left hε.ne'
      have h4 : χ y • T (fderiv ℝ G y) = 0 := by simpa [hV] using h3
      rcases smul_eq_zero.mp h4 with h5 | h5
      · exact Or.inl h5
      · right
        rw [← norm_eq_zero, ← hTn, h5, norm_zero]
    · rintro (h1 | h1) <;> simp [hV, h1]
  refine ⟨h, hfix, ?_⟩
  intro y
  by_cases hy0 : h y = y
  · exact Or.inl hy0
  right
  have h1 := hy0
  rw [hfix, not_or] at h1
  obtain ⟨hχ, hd⟩ := h1
  rw [hh]
  have h2 := taylor_le (hGs.differentiable (by simp)) hL0 hLip y (ε • V y)
  have hχp : 0 < χ y := lt_of_le_of_ne (hχ0 y) (Ne.symm hχ)
  have hn : 0 < ‖fderiv ℝ G y‖ := norm_pos_iff.mpr hd
  have h3 : fderiv ℝ G y (ε • V y) = -(ε * χ y * (‖fderiv ℝ G y‖ * ‖fderiv ℝ G y‖)) := by
    simp only [hV, map_smul, map_neg, hT, smul_eq_mul]
    ring
  have h4 : ‖ε • V y‖ = ε * χ y * ‖fderiv ℝ G y‖ := by
    simp only [hV, norm_smul, norm_neg, hTn, Real.norm_eq_abs, abs_of_pos hε, abs_of_pos hχp]
    ring
  rw [h3, h4] at h2
  have h5 : L * (ε * χ y * ‖fderiv ℝ G y‖) * (ε * χ y * ‖fderiv ℝ G y‖)
      = (ε * L * χ y) * (ε * χ y * (‖fderiv ℝ G y‖ * ‖fderiv ℝ G y‖)) := by ring
  have h6 : ε * L * χ y < 1 := by
    have h61 : 0 ≤ ε * L := by positivity
    have h62 := hχ1 y
    nlinarith
  have h7 : 0 < ε * χ y * (‖fderiv ℝ G y‖ * ‖fderiv ℝ G y‖) := by positivity
  rw [h5] at h2
  nlinarith

/-- Cutting off a function defined on an open set. -/
lemma exists_cutoff {U : Set E} (hU : IsOpen U) {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g U)
    {a : E} {R : ℝ} (hR : 0 < R) (hRU : Metric.closedBall a (3 * R) ⊆ U) :
    ∃ G : E → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      ∀ y ∈ Metric.closedBall a (2 * R), G y = g y := by
  obtain ⟨χ, hχ⟩ : ∃ χ : ContDiffBump a, χ.rIn = 2 * R ∧ χ.rOut = 3 * R :=
    ⟨⟨2 * R, 3 * R, by linarith, by linarith⟩, rfl, rfl⟩
  refine ⟨fun y => χ y * g y, ?_, χ.hasCompactSupport.mul_right, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · exact χ.contDiff.contDiffAt.mul (hg.contDiffAt (hU.mem_nhds hy))
    · have hy' : y ∉ tsupport χ := by
        rw [χ.tsupport_eq, hχ.2]
        exact fun h => hy (hRU h)
      have h0 : (fun y => χ y * g y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy'] with z hz
        have : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [this]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · intro y hy
    have : χ y = 1 := χ.one_of_mem_closedBall (by rw [hχ.1]; exact hy)
    simp [this]

/-- Local descent diffeomorphism in the model space. -/
lemma exists_descent_model {U : Set E} (hU : IsOpen U) {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g U)
    {a : E} (ha : a ∈ U) :
    ∃ (h : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (K W : Set E), IsCompact K ∧ K ⊆ U ∧ IsOpen W ∧ a ∈ W ∧
      (∀ y, y ∉ K → h y = y) ∧
      (∀ y ∈ U, h y = y ∨ g (h y) < g y) ∧
      (∀ y ∈ U, fderiv ℝ g y = 0 → h y = y) ∧
      (∀ y ∈ W, fderiv ℝ g y ≠ 0 → h y ≠ y) := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU a ha
  obtain ⟨R, hR, hRr⟩ : ∃ R : ℝ, 0 < R ∧ 3 * R < r := ⟨r / 4, by linarith, by linarith⟩
  have hRU : Metric.closedBall a (3 * R) ⊆ U :=
    (Metric.closedBall_subset_ball hRr).trans hrU
  obtain ⟨G, hGs, hGc, hGg⟩ := exists_cutoff hU hg hR hRU
  have hGd : ∀ y ∈ Metric.ball a (2 * R), fderiv ℝ G y = fderiv ℝ g y := by
    intro y hy
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    exact hGg z (Metric.ball_subset_closedBall hz)
  obtain ⟨χ, hχ⟩ : ∃ χ : ContDiffBump a, χ.rIn = R / 2 ∧ χ.rOut = R :=
    ⟨⟨R / 2, R, by linarith, by linarith⟩, rfl, rfl⟩
  obtain ⟨h, hfix, hdec⟩ := exists_descent_global hGs hGc χ.contDiff χ.hasCompactSupport
    (fun _ => χ.nonneg) (fun _ => χ.le_one)
  have hmem : ∀ y, χ y ≠ 0 → y ∈ Metric.ball a R := by
    intro y hy
    by_contra hn
    exact hy (χ.zero_of_le_dist (by rw [hχ.2]; simpa using hn))
  have hout : ∀ y, y ∉ Metric.closedBall a R → h y = y := by
    intro y hy
    rw [hfix]
    left
    by_contra hn
    exact hy (Metric.ball_subset_closedBall (hmem y hn))
  have hKK : ∀ y ∈ Metric.closedBall a R, h y ∈ Metric.closedBall a R := by
    intro y hy
    by_contra hn
    have h1 := h.injective (hout _ hn)
    exact hn (h1.symm ▸ hy)
  refine ⟨h, Metric.closedBall a R, Metric.ball a (R / 2), isCompact_closedBall a R,
    (Metric.closedBall_subset_closedBall (by linarith)).trans hRU, Metric.isOpen_ball,
    Metric.mem_ball_self (by linarith), hout, ?_, ?_, ?_⟩
  · intro y _
    by_cases hyK : y ∈ Metric.closedBall a R
    · have h2R : Metric.closedBall a R ⊆ Metric.closedBall a (2 * R) :=
        Metric.closedBall_subset_closedBall (by linarith)
      rw [← hGg y (h2R hyK), ← hGg (h y) (h2R (hKK y hyK))]
      exact hdec y
    · exact Or.inl (hout y hyK)
  · intro y _ hy
    rw [hfix]
    by_cases hχ0 : χ y = 0
    · exact Or.inl hχ0
    · right
      rw [hGd y (Metric.ball_subset_ball (by linarith) (hmem y hχ0)), hy]
  · intro y hy hd hn
    rw [hfix] at hn
    rcases hn with hn | hn
    · have : χ y = 1 := χ.one_of_mem_closedBall (by
        rw [hχ.1]; exact Metric.ball_subset_closedBall hy)
      rw [this] at hn
      exact one_ne_zero hn
    · rw [hGd y (Metric.ball_subset_ball (by linarith) hy)] at hn
      exact hd hn

end Descent
section ManifoldDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

omit [FiniteDimensional ℝ E] in
/-- Critical points are detected in any smooth chart. -/
lemma mfderiv_eq_zero_iff_chart {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target) {x : M} (hx : x ∈ e.source) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x = 0 ↔ fderiv ℝ (f ∘ e.symm) (e x) = 0 := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x) :=
    (he'.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e x :=
    (he.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have h3 : ∀ z, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f z := fun z =>
    hf.contMDiffAt.mdifferentiableAt (by simp)
  constructor
  · intro h
    have h4 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (e.symm (e x)) 0 := by
      have h5 := (h3 (e.symm (e x))).hasMFDerivAt
      have h6 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (e.symm (e x)) = 0 := by
        rw [e.left_inv hx]
        exact h
      rwa [h6] at h5
    have h7 := h4.comp (e x) h1.hasMFDerivAt
    have h8 := h7.mfderiv
    rw [mfderiv_eq_fderiv] at h8
    rw [h8]
    exact ContinuousLinearMap.zero_comp _
  · intro h
    have h4 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (f ∘ e.symm) (e x) 0 := by
      have h5 := ((h3 (e.symm (e x))).comp (e x) h1).hasMFDerivAt
      rw [mfderiv_eq_fderiv] at h5
      rwa [h] at h5
    have h5 : f =ᶠ[𝓝 x] (f ∘ e.symm) ∘ e := by
      filter_upwards [e.open_source.mem_nhds hx] with z hz
      simp [e.left_inv hz]
    have h7 := h4.comp x h2.hasMFDerivAt
    rw [h5.mfderiv_eq, h7.mfderiv]
    exact ContinuousLinearMap.zero_comp _

variable [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Local descent diffeomorphism on the manifold. -/
lemma exists_descent_local {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (x₀ : M) :
    ∃ (H : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (W : Set M), IsOpen W ∧ x₀ ∈ W ∧
      (∀ x, H x = x ∨ f (H x) < f x) ∧
      (∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x = 0 → H x = x) ∧
      (∀ x ∈ W, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x ≠ 0 → H x ≠ x) := by
  obtain ⟨e, hxe, he, he'⟩ : ∃ e : OpenPartialHomeomorph M E, x₀ ∈ e.source ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target :=
    ⟨chartAt E x₀, mem_chart_source E x₀, contMDiffOn_chart, contMDiffOn_chart_symm⟩
  have hg : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target :=
    (hf.comp_contMDiffOn he').contDiffOn
  obtain ⟨h, K, W, hK, hKU, hW, haW, hout, hdec, hcrit, hne⟩ :=
    exists_descent_model e.open_target hg (e.map_source hxe)
  obtain ⟨H, hH1, hH2⟩ := exists_transfer e he he' h hK hKU hout
  have hns : ∀ x, x ∉ e.source → H x = x := by
    intro x hx
    apply hH2
    rintro ⟨y, hy, rfl⟩
    exact hx (e.map_target (hKU hy))
  have hht : ∀ y ∈ e.target, h y ∈ e.target := by
    intro y hy
    by_cases hyK : h y ∈ K
    · exact hKU hyK
    · have h1 : h y = y := h.injective (hout _ hyK)
      rw [h1]
      exact hy
  refine ⟨H, e.source ∩ e ⁻¹' W, e.isOpen_inter_preimage hW, ⟨hxe, haW⟩, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ e.source
    · rw [hH1 x hx]
      rcases hdec (e x) (e.map_source hx) with h1 | h1
      · left
        rw [h1, e.left_inv hx]
      · right
        simpa [e.left_inv hx] using h1
    · exact Or.inl (hns x hx)
  · intro x hx
    by_cases hxs : x ∈ e.source
    · rw [hH1 x hxs, hcrit (e x) (e.map_source hxs)
        ((mfderiv_eq_zero_iff_chart hf e he he' hxs).mp hx), e.left_inv hxs]
    · exact hns x hxs
  · rintro x ⟨hxs, hxW⟩ hx heq
    have h1 : fderiv ℝ (f ∘ e.symm) (e x) ≠ 0 := fun h0 =>
      hx ((mfderiv_eq_zero_iff_chart hf e he he' hxs).mpr h0)
    apply hne (e x) hxW h1
    rw [hH1 x hxs] at heq
    have h2 := congrArg e heq
    rwa [e.right_inv (hht _ (e.map_source hxs))] at h2

/-- On a compact manifold there is a diffeomorphism which strictly decreases a given smooth
function away from its critical points. -/
lemma exists_descent [CompactSpace M] {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) :
    ∃ Ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
      (∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x = 0 → Ψ x = x) ∧
      (∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x ≠ 0 → f (Ψ x) < f x) := by
  classical
  choose H W hW hxW h1 h2 h3 using fun x₀ => exists_descent_local hf x₀
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover W (fun x => (hW x).mem_nhds (hxW x))
  have key : ∀ s : Finset M, ∃ Ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
      (∀ x, Ψ x = x ∨ f (Ψ x) < f x) ∧
      (∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x = 0 → Ψ x = x) ∧
      (∀ i ∈ s, ∀ x ∈ W i, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x ≠ 0 → Ψ x ≠ x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Diffeomorph.refl _ M ∞, fun x => Or.inl rfl, fun x _ => rfl, by simp⟩
    | insert a s ha ih =>
      obtain ⟨Ψ, k1, k2, k3⟩ := ih
      have hle : ∀ x, f (H a x) ≤ f x := by
        intro x
        rcases h1 a x with h | h
        · rw [h]
        · exact h.le
      refine ⟨Ψ.trans (H a), ?_, ?_, ?_⟩
      · intro x
        show H a (Ψ x) = x ∨ f (H a (Ψ x)) < f x
        rcases k1 x with h | h
        · rw [h]
          exact h1 a x
        · exact Or.inr ((hle _).trans_lt h)
      · intro x hx
        show H a (Ψ x) = x
        rw [k2 x hx, h2 a x hx]
      · intro i hi x hxi hx
        show H a (Ψ x) ≠ x
        rcases k1 x with h | h
        · rw [h]
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact h3 i x hxi hx
          · exact absurd h (k3 i hi x hxi hx)
        · intro heq
          have h4 := (hle (Ψ x)).trans_lt h
          rw [heq] at h4
          exact lt_irrefl _ h4
  obtain ⟨Ψ, k1, k2, k3⟩ := key t
  refine ⟨Ψ, k2, ?_⟩
  intro x hx
  have hxt : x ∈ ⋃ i ∈ t, W i := by
    rw [ht]
    trivial
  simp only [mem_iUnion] at hxt
  obtain ⟨i, hi, hxi⟩ := hxt
  exact (k1 x).resolve_left (k3 i hi x hxi hx)

end ManifoldDescent
section Germ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth germ at the origin tangent to the identity extends to a diffeomorphism supported in
an arbitrarily small ball. -/
lemma exists_germ_extension {k : E → E} {U : Set E} (hU : IsOpen U) (h0U : (0 : E) ∈ U)
    (hk : ContDiffOn ℝ ∞ k U) (hk0 : k 0 = 0)
    (hkd : HasFDerivAt k (ContinuousLinearMap.id ℝ E) 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ h : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      (∀ᶠ y in 𝓝 (0 : E), h y = k y) ∧ (∀ y, y ∉ Metric.closedBall (0 : E) ρ → h y = y) := by
  obtain ⟨χ, hχ⟩ : ∃ χ : ContDiffBump (0 : E), χ.rIn = 1 ∧ χ.rOut = 2 :=
    ⟨⟨1, 2, by norm_num, by norm_num⟩, rfl, rfl⟩
  have hχs : ContDiff ℝ ∞ (χ : E → ℝ) := χ.contDiff
  obtain ⟨C, hC0, hC⟩ := exists_fderiv_bound hχs χ.hasCompactSupport
  obtain ⟨u, hu⟩ : ∃ u : E → E, u = fun z => k z - z := ⟨_, rfl⟩
  have hus : ContDiffOn ℝ ∞ u U := by
    rw [hu]
    exact hk.sub contDiffOn_id
  have hu0 : u 0 = 0 := by simp [hu, hk0]
  have hud0 : fderiv ℝ u 0 = 0 := by
    have h1 : HasFDerivAt u (ContinuousLinearMap.id ℝ E - ContinuousLinearMap.id ℝ E) 0 := by
      rw [hu]
      exact hkd.sub (hasFDerivAt_id 0)
    rw [h1.fderiv, sub_self]
  have hudc : ContinuousAt (fderiv ℝ u) 0 :=
    ((hus.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds h0U))
  obtain ⟨η, hη, hηC⟩ : ∃ η : ℝ, 0 < η ∧ (2 * C + 1) * η ≤ 1 / 2 := by
    refine ⟨1 / (2 * (2 * C + 1)), by positivity, ?_⟩
    have h1 : 0 < 2 * C + 1 := by linarith
    apply le_of_eq
    field_simp
  have hev : ∀ᶠ z in 𝓝 (0 : E), z ∈ U ∧ ‖fderiv ℝ u z‖ ≤ η := by
    have h1 : ∀ᶠ z in 𝓝 (0 : E), ‖fderiv ℝ u z‖ < η := by
      have h2 := hudc.norm
      rw [ContinuousAt, hud0, norm_zero] at h2
      exact h2.eventually (gt_mem_nhds hη)
    filter_upwards [hU.mem_nhds h0U, h1] with z hz1 hz2
    exact ⟨hz1, hz2.le⟩
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.mp hev
  obtain ⟨δ, hδ, hδr, hδρ⟩ : ∃ δ : ℝ, 0 < δ ∧ 3 * δ < r ∧ 2 * δ ≤ ρ := by
    refine ⟨min (r / 4) (ρ / 2), by positivity, ?_, ?_⟩
    · have := min_le_left (r / 4) (ρ / 2)
      linarith
    · have := min_le_right (r / 4) (ρ / 2)
      linarith
  have hball : ∀ z ∈ Metric.ball (0 : E) (3 * δ), z ∈ U ∧ ‖fderiv ℝ u z‖ ≤ η := fun z hz =>
    hrb z (Metric.ball_subset_ball hδr.le hz)
  have hubd : ∀ z ∈ Metric.ball (0 : E) (3 * δ), ‖u z‖ ≤ η * ‖z‖ := by
    intro z hz
    have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := u)
      (s := Metric.ball (0 : E) (3 * δ)) (C := η) (x := 0) (y := z)
      (fun w hw => (hus.contDiffAt (hU.mem_nhds (hball w hw).1)).differentiableAt (by simp))
      (fun w hw => (hball w hw).2) (convex_ball _ _)
      (Metric.mem_ball_self (by linarith)) hz
    simpa [hu0] using h1
  obtain ⟨c, hc⟩ : ∃ c : E → ℝ, c = fun z => χ (δ⁻¹ • z) := ⟨_, rfl⟩
  have hcs : ContDiff ℝ ∞ c := by
    rw [hc]
    exact hχs.comp (contDiff_const_smul δ⁻¹)
  have hc1 : ∀ z, ‖c z‖ ≤ 1 := by
    intro z
    rw [hc, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
    exact χ.le_one
  have hcd : ∀ z, ‖fderiv ℝ c z‖ ≤ C * δ⁻¹ := by
    intro z
    have h1 : HasFDerivAt c ((fderiv ℝ χ (δ⁻¹ • z)).comp (δ⁻¹ • ContinuousLinearMap.id ℝ E)) z := by
      rw [hc]
      exact ((hχs.differentiable (by simp) (δ⁻¹ • z)).hasFDerivAt).comp z
        ((hasFDerivAt_id z).const_smul δ⁻¹)
    rw [h1.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h2 : ‖δ⁻¹ • ContinuousLinearMap.id ℝ E‖ ≤ δ⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]
      have h3 : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have h4 : 0 < δ⁻¹ := inv_pos.mpr hδ
      nlinarith
    exact mul_le_mul (hC _) h2 (norm_nonneg _) hC0
  have hcz : ∀ z, 2 * δ ≤ ‖z‖ → c z = 0 := by
    intro z hz
    rw [hc]
    apply χ.zero_of_le_dist
    rw [hχ.2, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ),
      le_inv_mul_iff₀ hδ]
    linarith
  have hco : ∀ z, ‖z‖ ≤ δ → c z = 1 := by
    intro z hz
    rw [hc]
    apply χ.one_of_mem_closedBall
    rw [hχ.1, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ),
      inv_mul_le_iff₀ hδ]
    linarith
  obtain ⟨w, hw⟩ : ∃ w : E → E, w = fun z => c z • u z := ⟨_, rfl⟩
  have hw0 : ∀ z, 2 * δ < ‖z‖ → w =ᶠ[𝓝 z] fun _ => 0 := by
    intro z hz
    have h1 : IsOpen {y : E | 2 * δ < ‖y‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [h1.mem_nhds hz] with y hy
    simp [hw, hcz y (le_of_lt hy)]
  have hwU : ∀ z, ‖z‖ ≤ 2 * δ → z ∈ Metric.ball (0 : E) (3 * δ) := by
    intro z hz
    rw [mem_ball_zero_iff]
    linarith
  have hws : ContDiff ℝ ∞ w := by
    rw [contDiff_iff_contDiffAt]
    intro z
    rcases le_or_gt ‖z‖ (2 * δ) with hz | hz
    · rw [hw]
      exact hcs.contDiffAt.smul (hus.contDiffAt (hU.mem_nhds (hball z (hwU z hz)).1))
    · exact contDiffAt_const.congr_of_eventuallyEq (hw0 z hz)
  have hwd : ∀ z, ‖fderiv ℝ w z‖ ≤ 1 / 2 := by
    intro z
    rcases le_or_gt ‖z‖ (2 * δ) with hz | hz
    · have hzb := hwU z hz
      have h1 : HasFDerivAt u (fderiv ℝ u z) z :=
        ((hus.contDiffAt (hU.mem_nhds (hball z hzb).1)).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt c (fderiv ℝ c z) z := (hcs.differentiable (by simp) z).hasFDerivAt
      have h3 : HasFDerivAt w (c z • fderiv ℝ u z + (fderiv ℝ c z).smulRight (u z)) z := by
        rw [hw]
        exact h2.smul h1
      rw [h3.fderiv]
      have h4 : ‖c z • fderiv ℝ u z‖ ≤ η := by
        rw [norm_smul]
        have h5 := (hball z hzb).2
        have h6 := hc1 z
        have h7 := norm_nonneg (c z)
        have h8 := norm_nonneg (fderiv ℝ u z)
        nlinarith
      have h9 : ‖(fderiv ℝ c z).smulRight (u z)‖ ≤ 2 * C * η := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        have h10 : ‖u z‖ ≤ η * (2 * δ) := (hubd z hzb).trans (by gcongr)
        calc ‖fderiv ℝ c z‖ * ‖u z‖ ≤ (C * δ⁻¹) * (η * (2 * δ)) :=
              mul_le_mul (hcd z) h10 (norm_nonneg _) (by positivity)
          _ = 2 * C * η := by field_simp
      calc ‖c z • fderiv ℝ u z + (fderiv ℝ c z).smulRight (u z)‖
          ≤ η + 2 * C * η := (norm_add_le _ _).trans (add_le_add h4 h9)
        _ = (2 * C + 1) * η := by ring
        _ ≤ 1 / 2 := hηC
    · rw [(hw0 z hz).fderiv_eq]
      simp
  obtain ⟨h, hh⟩ := exists_diffeo_of_small hws hwd
  refine ⟨h, ?_, ?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds (0 : E) hδ] with y hy
    rw [hh, hw]
    simp [hco y (by simpa using hy), hu]
  · intro y hy
    have h1 : 2 * δ ≤ ‖y‖ := by
      have : ρ < ‖y‖ := by simpa using hy
      linarith
    rw [hh, hw]
    simp [hcz y h1]

/-- Radial shrinking diffeomorphisms of the model space. -/
lemma exists_shrink {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (ε : ℝ) (s : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E), 0 < ε ∧ ε < ε₀ ∧
      (∀ y, ‖y‖ ≤ 1 → s y = ε • y) ∧ (∀ y, y ∉ Metric.closedBall (0 : E) 2 → s y = y) := by
  obtain ⟨χ, hχ⟩ : ∃ χ : ContDiffBump (0 : E), χ.rIn = 1 ∧ χ.rOut = 2 :=
    ⟨⟨1, 2, by norm_num, by norm_num⟩, rfl, rfl⟩
  have hχs : ContDiff ℝ ∞ (χ : E → ℝ) := χ.contDiff
  obtain ⟨V, hV⟩ : ∃ V : E → E, V = fun y => χ y • y := ⟨_, rfl⟩
  have hVs : ContDiff ℝ ∞ V := by
    rw [hV]
    exact hχs.smul contDiff_id
  have hVc : HasCompactSupport V := by
    rw [hV]
    exact χ.hasCompactSupport.smul_right
  obtain ⟨C, hC0, hC⟩ := exists_fderiv_bound hVs hVc
  obtain ⟨c, hc, hc1, hcC⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ c * C ≤ 1 / 2 := by
    refine ⟨1 / (2 * (C + 1)), by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
  obtain ⟨σ, hσ⟩ := exists_diffeo_of_small (w := fun y => (-c) • V y) (contDiff_const.smul hVs)
    (fun x => by
      rw [fderiv_fun_const_smul (hVs.differentiable (by simp) x), norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos hc]
      exact (mul_le_mul_of_nonneg_left (hC x) hc.le).trans hcC)
  have hσ1 : ∀ y, ‖y‖ ≤ 1 → σ y = (1 - c) • y := by
    intro y hy
    have : χ y = 1 := χ.one_of_mem_closedBall (by rw [hχ.1]; simpa using hy)
    rw [hσ, hV]
    simp only [this, one_smul]
    module
  have hσ2 : ∀ y, y ∉ Metric.closedBall (0 : E) 2 → σ y = y := by
    intro y hy
    have : χ y = 0 := χ.zero_of_le_dist (by
      rw [hχ.2]
      have : 2 < ‖y‖ := by simpa using hy
      simpa using this.le)
    rw [hσ, hV]
    simp [this]
  have hc0 : 0 < 1 - c := by linarith
  have key : ∀ n : ℕ, ∃ s : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      (∀ y, ‖y‖ ≤ 1 → s y = (1 - c) ^ n • y) ∧
      (∀ y, y ∉ Metric.closedBall (0 : E) 2 → s y = y) := by
    intro n
    induction n with
    | zero =>
      exact ⟨Diffeomorph.refl _ E ∞, fun y _ => by simp, fun y _ => rfl⟩
    | succ n ih =>
      obtain ⟨s, h1, h2⟩ := ih
      refine ⟨s.trans σ, ?_, ?_⟩
      · intro y hy
        show σ (s y) = _
        have h3 : ‖(1 - c) ^ n • y‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hc0 n)]
          have h4 : (1 - c) ^ n ≤ 1 := pow_le_one₀ hc0.le (by linarith)
          have h5 : 0 < (1 - c) ^ n := pow_pos hc0 n
          have h6 := norm_nonneg y
          nlinarith
        rw [h1 y hy, hσ1 _ h3, smul_smul, pow_succ, mul_comm]
      · intro y hy
        show σ (s y) = y
        rw [h2 y hy, hσ2 y hy]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε₀ (show 1 - c < 1 by linarith)
  obtain ⟨s, h1, h2⟩ := key n
  exact ⟨(1 - c) ^ n, s, pow_pos hc0 n, hn, h1, h2⟩

end Germ
section Dynamics
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- A smooth chart centred at a point, avoiding another point, whose target contains the closed
ball of radius two. -/
lemma exists_centred_chart {p q : M} (hpq : p ≠ q) :
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ q ∉ e.source ∧ e p = 0 ∧
      Metric.closedBall (0 : E) 2 ⊆ e.target ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target := by
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : OpenPartialHomeomorph M E,
      e₁ = (chartAt E p).restrOpen {q}ᶜ isOpen_compl_singleton := ⟨_, rfl⟩
  have hs : e₁.source = (chartAt E p).source ∩ {q}ᶜ := by rw [he₁]; rfl
  have hp1 : p ∈ e₁.source := by
    rw [hs]
    exact ⟨mem_chart_source E p, hpq⟩
  have hq1 : q ∉ e₁.source := by
    rw [hs]
    exact fun h => h.2 rfl
  have hts : e₁.target ⊆ (chartAt E p).target := by
    intro y hy
    have h1 := e₁.map_target hy
    rw [hs] at h1
    have h2 : e₁ (e₁.symm y) = y := e₁.right_inv hy
    have h3 : (chartAt E p) (e₁.symm y) = y := by
      rw [he₁] at h2 ⊢
      exact h2
    rw [← h3]
    exact (chartAt E p).map_source h1.1
  have hsm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e₁ e₁.source := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E p) (chartAt E p).source :=
      contMDiffOn_chart
    have h2 : (e₁ : M → E) = chartAt E p := by rw [he₁]; rfl
    rw [h2]
    exact h1.mono (by rw [hs]; exact inter_subset_left)
  have hsm' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e₁.symm e₁.target := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E p).symm (chartAt E p).target :=
      contMDiffOn_chart_symm
    have h2 : (e₁.symm : E → M) = (chartAt E p).symm := by rw [he₁]; rfl
    rw [h2]
    exact h1.mono hts
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.mp e₁.open_target (e₁ p) (e₁.map_source hp1)
  -- the affine normalisation
  let A : E ≃ₜ E :=
    { toFun := fun y => (4 / r) • (y - e₁ p)
      invFun := fun y => e₁ p + (r / 4) • y
      left_inv := fun y => by
        simp only [smul_smul]
        rw [show r / 4 * (4 / r) = 1 by field_simp]
        simp
      right_inv := fun y => by
        simp only [add_sub_cancel_left, smul_smul]
        rw [show 4 / r * (r / 4) = 1 by field_simp]
        simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hA : ∀ y, A y = (4 / r) • (y - e₁ p) := fun _ => rfl
  have hA' : ∀ y, A.symm y = e₁ p + (r / 4) • y := fun _ => rfl
  have hAs : ContDiff ℝ ∞ (A : E → E) := by
    show ContDiff ℝ ∞ fun y => (4 / r) • (y - e₁ p)
    fun_prop
  have hAs' : ContDiff ℝ ∞ (A.symm : E → E) := by
    show ContDiff ℝ ∞ fun y => e₁ p + (r / 4) • y
    fun_prop
  refine ⟨e₁.transHomeomorph A, hp1, hq1, ?_, ?_, ?_, ?_⟩
  · show A (e₁ p) = 0
    simp [hA]
  · intro y hy
    show A.symm y ∈ e₁.target
    apply hrb
    have h1 : ‖y‖ ≤ 2 := by simpa using hy
    rw [hA', mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    nlinarith
  · exact hAs.contMDiff.comp_contMDiffOn hsm
  · have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun y => e₁.symm (A.symm y))
        (A.symm ⁻¹' e₁.target) :=
      hsm'.comp hAs'.contMDiff.contMDiffOn (fun y hy => hy)
    exact h1

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Iterates of a diffeomorphism are diffeomorphisms. -/
lemma exists_iterate (Ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (n : ℕ) :
    ∃ G : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, ∀ x, G x = Ψ^[n] x := by
  induction n with
  | zero => exact ⟨Diffeomorph.refl _ M ∞, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨G, hG⟩ := ih
    refine ⟨G.trans Ψ, fun x => ?_⟩
    rw [iterate_succ_apply', ← hG]
    rfl

/-- Uniform descent: sublevel sets below the maximum are eventually pushed near the minimum. -/
lemma uniform_descent {X : Type*} [TopologicalSpace X] [CompactSpace X] {f : X → ℝ}
    (hf : Continuous f) {Ψ : X → X} (hΨ : Continuous Ψ) {p q : X}
    (hle : ∀ x, f (Ψ x) ≤ f x) (hlt : ∀ x, x ≠ p → x ≠ q → f (Ψ x) < f x)
    {c m : ℝ} (hc : c < f q) (hm : f p < m) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ x, f x ≤ c → f (Ψ^[n] x) < m := by
  have hanti : ∀ x n, f (Ψ^[n + 1] x) ≤ f (Ψ^[n] x) := by
    intro x n
    rw [iterate_succ_apply']
    exact hle _
  have hanti' : ∀ x, Antitone fun n => f (Ψ^[n] x) := fun x => antitone_nat_of_succ_le (hanti x)
  have hS : IsCompact {x | m ≤ f x ∧ f x ≤ c} :=
    ((isClosed_le continuous_const hf).inter (isClosed_le hf continuous_const)).isCompact
  obtain ⟨δ, hδ, hδS⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x, m ≤ f x → f x ≤ c → f (Ψ x) + δ ≤ f x := by
    rcases {x | m ≤ f x ∧ f x ≤ c}.eq_empty_or_nonempty with hE | hE
    · refine ⟨1, one_pos, fun x h1 h2 => ?_⟩
      have : x ∈ {x | m ≤ f x ∧ f x ≤ c} := ⟨h1, h2⟩
      rw [hE] at this
      exact absurd this (notMem_empty x)
    · obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hE
        (f := fun x => f x - f (Ψ x)) ((hf.sub (hf.comp hΨ)).continuousOn)
      refine ⟨f x₀ - f (Ψ x₀), ?_, fun x h1 h2 => ?_⟩
      · have h3 : x₀ ≠ p := by
          rintro rfl
          exact absurd hx₀.1 (not_le.mpr hm)
        have h4 : x₀ ≠ q := by
          rintro rfl
          exact absurd hx₀.2 (not_le.mpr hc)
        linarith [hlt x₀ h3 h4]
      · have h5 := hmin (show x ∈ {x | m ≤ f x ∧ f x ≤ c} from ⟨h1, h2⟩)
        simp only [mem_ofPred_eq] at h5
        linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((c - m) / δ)
  refine ⟨N, fun n hn x hx => ?_⟩
  refine lt_of_le_of_lt (hanti' x hn) ?_
  by_contra hcon
  push Not at hcon
  have h1 : ∀ i : ℕ, i ≤ N → f (Ψ^[i] x) + i * δ ≤ f x := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h2 := ih (by omega)
      have h3 : m ≤ f (Ψ^[i] x) := hcon.trans (hanti' x (by omega : i ≤ N))
      have h4 : f (Ψ^[i] x) ≤ c := (hanti' x (Nat.zero_le i)).trans hx
      have h5 := hδS _ h3 h4
      rw [iterate_succ_apply']
      push_cast
      linarith
  have h2 := h1 N le_rfl
  have h3 : c - m < N * δ := by
    rwa [div_lt_iff₀ hδ] at hN
  have h4 : m ≤ f (Ψ^[N] x) := hcon
  linarith

end Dynamics
section Linearise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The coordinate expression of a diffeomorphism fixing the centre of a chart has an invertible
derivative there. -/
lemma exists_linear_part (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target)
    {p : M} (hp : p ∈ e.source) (hp0 : e p = 0)
    (G : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (hG : G p = p) :
    ∃ (A : E ≃L[ℝ] E) (U : Set E), IsOpen U ∧ (0 : E) ∈ U ∧ U ⊆ e.target ∧
      (∀ y ∈ U, G.symm (e.symm y) ∈ e.source) ∧
      ContDiffOn ℝ ∞ (fun y => A (e (G.symm (e.symm y)))) U ∧
      HasFDerivAt (fun y => A (e (G.symm (e.symm y)))) (ContinuousLinearMap.id ℝ E) 0 := by
  have h0t : (0 : E) ∈ e.target := hp0 ▸ e.map_source hp
  have hs0 : e.symm 0 = p := by rw [← hp0, e.left_inv hp]
  -- general fact about coordinate expressions
  have key : ∀ F : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, F p = p →
      ∃ U : Set E, IsOpen U ∧ (0 : E) ∈ U ∧ U ⊆ e.target ∧ (∀ y ∈ U, F (e.symm y) ∈ e.source) ∧
        ContDiffOn ℝ ∞ (fun y => e (F (e.symm y))) U := by
    intro F hF
    have hc : ContinuousOn (fun y => F (e.symm y)) e.target :=
      F.continuous.comp_continuousOn e.continuousOn_symm
    refine ⟨e.target ∩ (fun y => F (e.symm y)) ⁻¹' e.source,
      hc.isOpen_inter_preimage e.open_target e.open_source, ⟨h0t, ?_⟩, inter_subset_left,
      fun y hy => hy.2, ?_⟩
    · show F (e.symm 0) ∈ e.source
      rw [hs0, hF]
      exact hp
    · have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun y => F (e.symm y))
          (e.target ∩ (fun y => F (e.symm y)) ⁻¹' e.source) :=
        F.contMDiff.comp_contMDiffOn (he'.mono inter_subset_left)
      exact (he.comp h1 (fun y hy => hy.2)).contDiffOn
  have hG' : G.symm p = p := by
    calc G.symm p = G.symm (G p) := by rw [hG]
      _ = p := G.symm_apply_apply p
  obtain ⟨U₁, hU₁, h01, hU₁t, hU₁s, hs₁⟩ := key G hG
  obtain ⟨U₂, hU₂, h02, hU₂t, hU₂s, hs₂⟩ := key G.symm hG'
  obtain ⟨g, hg⟩ : ∃ g : E → E, g = fun y => e (G (e.symm y)) := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : E → E, g' = fun y => e (G.symm (e.symm y)) := ⟨_, rfl⟩
  have hg0 : g 0 = 0 := by simp [hg, hs0, hG, hp0]
  have hg'0 : g' 0 = 0 := by simp [hg', hs0, hG', hp0]
  have hd : HasFDerivAt g (fderiv ℝ g 0) 0 := by
    have h1 : ContDiffAt ℝ ∞ g 0 := by
      rw [hg]
      exact hs₁.contDiffAt (hU₁.mem_nhds h01)
    exact (h1.differentiableAt (by simp)).hasFDerivAt
  have hd' : HasFDerivAt g' (fderiv ℝ g' 0) 0 := by
    have h1 : ContDiffAt ℝ ∞ g' 0 := by
      rw [hg']
      exact hs₂.contDiffAt (hU₂.mem_nhds h02)
    exact (h1.differentiableAt (by simp)).hasFDerivAt
  have hcomp1 : (fderiv ℝ g' 0).comp (fderiv ℝ g 0) = ContinuousLinearMap.id ℝ E := by
    have h1 : HasFDerivAt (g' ∘ g) ((fderiv ℝ g' 0).comp (fderiv ℝ g 0)) 0 := by
      apply HasFDerivAt.comp
      · rw [hg0]
        exact hd'
      · exact hd
    have h2 : (g' ∘ g) =ᶠ[𝓝 0] id := by
      filter_upwards [hU₁.mem_nhds h01] with y hy
      simp only [comp_apply, hg, hg', id]
      rw [e.left_inv (hU₁s y hy), G.symm_apply_apply, e.right_inv (hU₁t hy)]
    exact h1.unique ((hasFDerivAt_id (0 : E)).congr_of_eventuallyEq h2)
  have hcomp2 : (fderiv ℝ g 0).comp (fderiv ℝ g' 0) = ContinuousLinearMap.id ℝ E := by
    have h1 : HasFDerivAt (g ∘ g') ((fderiv ℝ g 0).comp (fderiv ℝ g' 0)) 0 := by
      apply HasFDerivAt.comp
      · rw [hg'0]
        exact hd
      · exact hd'
    have h2 : (g ∘ g') =ᶠ[𝓝 0] id := by
      filter_upwards [hU₂.mem_nhds h02] with y hy
      simp only [comp_apply, hg, hg', id]
      rw [e.left_inv (hU₂s y hy), G.apply_symm_apply, e.right_inv (hU₂t hy)]
    exact h1.unique ((hasFDerivAt_id (0 : E)).congr_of_eventuallyEq h2)
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ g 0) (fderiv ℝ g' 0)
    (fun v => by simpa using DFunLike.congr_fun hcomp1 v)
    (fun v => by simpa using DFunLike.congr_fun hcomp2 v)
  have hA : (A : E →L[ℝ] E) = fderiv ℝ g 0 := by
    ext v
    rfl
  refine ⟨A, U₂, hU₂, h02, hU₂t, hU₂s, A.contDiff.comp_contDiffOn hs₂, ?_⟩
  have h1 : HasFDerivAt (fun y => A (g' y)) ((A : E →L[ℝ] E).comp (fderiv ℝ g' 0)) 0 :=
    (A : E →L[ℝ] E).hasFDerivAt.comp 0 hd'
  rw [hA, hcomp2, hg'] at h1
  exact h1

/-- A diffeomorphism contracting towards the centre of a chart can be made linear there without
losing the contraction property. -/
lemma exists_linearised (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target)
    {p q : M} (hp : p ∈ e.source) (hq : q ∉ e.source) (hp0 : e p = 0)
    (hball : Metric.closedBall (0 : E) 2 ⊆ e.target)
    (G : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (hG : G p = p) (hGq : G q = q)
    (hG2 : ∀ y ∈ Metric.closedBall (0 : E) 2, G (e.symm y) ∈ e.source ∧ ‖e (G (e.symm y))‖ < 1)
    (hGn : ∀ x, x ≠ q → ∃ n : ℕ, G^[n] x ∈ e.source ∧ ‖e (G^[n] x)‖ < 1) :
    ∃ (T : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (Λ : E ≃L[ℝ] E), T q = q ∧ (∀ y, ‖Λ y‖ ≤ ‖y‖ / 2) ∧
      (∀ y, ‖y‖ ≤ 1 → T (e.symm y) = e.symm (Λ y)) ∧
      (∀ x, x ≠ q → ∃ n : ℕ, T^[n] x ∈ e.source ∧ ‖e (T^[n] x)‖ < 1) := by
  obtain ⟨A, U, hU, h0U, hUt, hUs, hks, hkd⟩ := exists_linear_part e he he' hp hp0 G hG
  have hs0 : e.symm 0 = p := by rw [← hp0, e.left_inv hp]
  have hG' : G.symm p = p := by
    calc G.symm p = G.symm (G p) := by rw [hG]
      _ = p := G.symm_apply_apply p
  -- the correction near the fixed point
  obtain ⟨h, hh1, hh2⟩ := exists_germ_extension hU h0U hks (by simp [hs0, hG', hp0]) hkd
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hhb : ∀ y, ‖y‖ < 1 → ‖h y‖ < 1 := by
    intro y hy
    by_cases hyb : h y ∈ Metric.closedBall (0 : E) (1 / 2)
    · have h1 : ‖h y‖ ≤ 1 / 2 := by simpa using hyb
      linarith
    · have h1 : h y = y := h.injective (hh2 _ hyb)
      rw [h1]
      exact hy
  have h12 : Metric.closedBall (0 : E) (1 / 2) ⊆ e.target :=
    (Metric.closedBall_subset_closedBall (by norm_num)).trans hball
  obtain ⟨H, hH1, hH2⟩ := exists_transfer e he he' h (isCompact_closedBall (0 : E) (1 / 2)) h12 hh2
  have hHb : ∀ z ∈ e.source, ‖e z‖ < 1 → H z ∈ e.source ∧ ‖e (H z)‖ < 1 := by
    intro z hz hz1
    have h1 : h (e z) ∈ e.target := by
      apply hball
      have := hhb _ hz1
      simp only [mem_closedBall_zero_iff]
      linarith
    rw [hH1 z hz]
    refine ⟨e.map_target h1, ?_⟩
    rw [e.right_inv h1]
    exact hhb _ hz1
  have hHo : ∀ z, ¬ (z ∈ e.source ∧ ‖e z‖ < 1) → H z = z := by
    intro z hz
    apply hH2
    rintro ⟨y, hy, rfl⟩
    apply hz
    refine ⟨e.map_target (h12 hy), ?_⟩
    rw [e.right_inv (h12 hy)]
    have : ‖y‖ ≤ 1 / 2 := by simpa using hy
    linarith
  -- the scale at which the germ identity holds
  have hgc : ContinuousAt (fun y => e (G (e.symm y))) 0 := by
    have h1 : ContinuousAt e.symm 0 := e.continuousAt_symm (hp0 ▸ e.map_source hp)
    have h2 : ContinuousAt (fun y => G (e.symm y)) 0 := G.continuous.continuousAt.comp h1
    have h3 : ContinuousAt e (G (e.symm 0)) := by
      rw [hs0, hG]
      exact e.continuousAt hp
    exact ContinuousAt.comp (f := fun y => G (e.symm y)) h3 h2
  have hev : ∀ᶠ y in 𝓝 (0 : E), h (e (G (e.symm y)))
      = A (e (G.symm (e.symm (e (G (e.symm y)))))) := by
    have h1 : e (G (e.symm 0)) = 0 := by rw [hs0, hG, hp0]
    have h2 := hgc.tendsto
    rw [h1] at h2
    exact h2.eventually hh1
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff_ball.mp hev
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 < a ∧ ∀ y, ‖A y‖ ≤ a * ‖y‖ := by
    refine ⟨‖(A : E →L[ℝ] E)‖ + 1, by positivity, fun y => ?_⟩
    have h1 := (A : E →L[ℝ] E).le_opNorm y
    have h2 : ‖(A : E →L[ℝ] E) y‖ = ‖A y‖ := rfl
    have h3 := norm_nonneg y
    nlinarith
  obtain ⟨ε, s, hε, hεlt, hs1, hs2⟩ := exists_shrink (E := E)
    (show 0 < min δ (1 / (2 * a)) by positivity)
  have hεδ : ε < δ := hεlt.trans_le (min_le_left _ _)
  have hεa : ε * a ≤ 1 / 2 := by
    have h1 := hεlt.le.trans (min_le_right δ (1 / (2 * a)))
    calc ε * a ≤ 1 / (2 * a) * a := by gcongr
      _ = 1 / 2 := by field_simp
  obtain ⟨S, hS1, hS2⟩ := exists_transfer e he he' s (isCompact_closedBall (0 : E) 2) hball hs2
  have hsb : ∀ y ∈ Metric.closedBall (0 : E) 2, s y ∈ Metric.closedBall (0 : E) 2 := by
    intro y hy
    by_contra hn
    have h1 : s y = y := s.injective (hs2 _ hn)
    exact hn (h1.symm ▸ hy)
  let Λ : E ≃L[ℝ] E := (ContinuousLinearEquiv.smulLeft (Units.mk0 ε hε.ne') : E ≃L[ℝ] E).trans A
  have hΛ : ∀ y, Λ y = A (ε • y) := fun _ => rfl
  refine ⟨S.trans (G.trans H), Λ, ?_, ?_, ?_, ?_⟩
  · show H (G (S q)) = q
    have h1 : S q = q := by
      apply hS2
      rintro ⟨y, hy, rfl⟩
      exact hq (e.map_target (hball hy))
    rw [h1, hGq]
    exact hHo q (fun h => hq h.1)
  · intro y
    rw [hΛ]
    refine (ha _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    have := norm_nonneg y
    nlinarith
  · intro y hy
    show H (G (S (e.symm y))) = e.symm (Λ y)
    have hy2 : y ∈ Metric.closedBall (0 : E) 2 := by
      simp only [mem_closedBall_zero_iff]
      linarith
    have hyt := hball hy2
    have h1 : S (e.symm y) = e.symm (ε • y) := by
      rw [hS1 _ (e.map_target hyt), e.right_inv hyt, hs1 y hy]
    have h2 : ‖ε • y‖ < δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      have := norm_nonneg y
      nlinarith
    have h3 : ε • y ∈ Metric.closedBall (0 : E) 2 := by
      have h4 := hsb y hy2
      rwa [hs1 y hy] at h4
    obtain ⟨h5, h6⟩ := hG2 _ h3
    rw [h1, hH1 _ h5, hδb (ε • y) (by simpa using h2), e.left_inv h5, G.symm_apply_apply,
      e.right_inv (hball h3), hΛ]
  · have hSo : ∀ x, x ∉ e.symm '' Metric.closedBall (0 : E) 2 → S x = x := hS2
    have hin : ∀ x ∈ e.symm '' Metric.closedBall (0 : E) 2,
        H (G (S x)) ∈ e.source ∧ ‖e (H (G (S x)))‖ < 1 := by
      rintro x ⟨y, hy, rfl⟩
      have hyt := hball hy
      rw [hS1 _ (e.map_target hyt), e.right_inv hyt]
      obtain ⟨h5, h6⟩ := hG2 _ (hsb y hy)
      exact hHb _ h5 h6
    have main : ∀ n x, (G^[n] x ∈ e.source ∧ ‖e (G^[n] x)‖ < 1) →
        ∃ m : ℕ, (S.trans (G.trans H))^[m] x ∈ e.source ∧
          ‖e ((S.trans (G.trans H))^[m] x)‖ < 1 := by
      intro n
      induction n with
      | zero => exact fun x hx => ⟨0, hx⟩
      | succ n ih =>
        intro x hx
        by_cases hxD : x ∈ e.symm '' Metric.closedBall (0 : E) 2
        · exact ⟨1, hin x hxD⟩
        · by_cases hGx : G x ∈ e.source ∧ ‖e (G x)‖ < 1
          · refine ⟨1, ?_⟩
            show H (G (S x)) ∈ e.source ∧ ‖e (H (G (S x)))‖ < 1
            rw [hSo x hxD]
            exact hHb _ hGx.1 hGx.2
          · rw [iterate_succ_apply] at hx
            obtain ⟨m, hm⟩ := ih (G x) hx
            refine ⟨m + 1, ?_⟩
            have h1 : (S.trans (G.trans H)) x = G x := by
              show H (G (S x)) = G x
              rw [hSo x hxD]
              exact hHo _ hGx
            rw [iterate_succ_apply, h1]
            exact hm
    intro x hx
    obtain ⟨n, hn⟩ := hGn x hx
    exact main n x hn

end Linearise
section Final
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]

omit [FiniteDimensional ℝ E] in
/-- Iterates of a smooth self-map of the model space are smooth. -/
lemma contDiff_iterate' {F : E → E} (hF : ContDiff ℝ ∞ F) (n : ℕ) : ContDiff ℝ ∞ (F^[n]) := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih =>
    rw [iterate_succ]
    exact ih.comp hF

omit [FiniteDimensional ℝ E] in
/-- The complement of the repelling fixed point of a diffeomorphism which is a linear contraction
near its attracting fixed point is diffeomorphic to the model space. -/
lemma exists_diffeo_compl (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target)
    {q : M} (hq : q ∉ e.source) (hball : Metric.closedBall (0 : E) 2 ⊆ e.target)
    (T : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (Λ : E ≃L[ℝ] E) (hTq : T q = q)
    (hΛ : ∀ y, ‖Λ y‖ ≤ ‖y‖ / 2)
    (hT : ∀ y, ‖y‖ ≤ 1 → T (e.symm y) = e.symm (Λ y))
    (hTn : ∀ x, x ≠ q → ∃ n : ℕ, T^[n] x ∈ e.source ∧ ‖e (T^[n] x)‖ < 1) :
    Nonempty ((⟨{q}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens M)
      ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) := by
  classical
  have ht1 : ∀ y : E, ‖y‖ < 1 → y ∈ e.target := by
    intro y hy
    apply hball
    simp only [mem_closedBall_zero_iff]
    linarith
  have hstep : ∀ z, z ∈ e.source → ‖e z‖ < 1 →
      (T z ∈ e.source ∧ ‖e (T z)‖ < 1) ∧ e (T z) = Λ (e z) := by
    intro z hz hz1
    have h1 : T z = e.symm (Λ (e z)) := by
      rw [← hT _ hz1.le, e.left_inv hz]
    have h2 : ‖Λ (e z)‖ < 1 := by
      have := hΛ (e z)
      have := norm_nonneg (e z)
      linarith
    have h3 : e (T z) = Λ (e z) := by rw [h1, e.right_inv (ht1 _ h2)]
    refine ⟨⟨?_, ?_⟩, h3⟩
    · rw [h1]
      exact e.map_target (ht1 _ h2)
    · rw [h3]
      exact h2
  have hTnq : ∀ n : ℕ, T^[n] q = q := fun n => iterate_fixed hTq n
  -- the forward map
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ → M → E, θ = fun n x => Λ.symm^[n] (e (T^[n] x)) := ⟨_, rfl⟩
  have hθc : ∀ x n m, n ≤ m → T^[n] x ∈ e.source ∧ ‖e (T^[n] x)‖ < 1 →
      (T^[m] x ∈ e.source ∧ ‖e (T^[m] x)‖ < 1) ∧ θ m x = θ n x := by
    intro x n m hnm hn
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨hn, rfl⟩
    | succ m _ ih =>
      obtain ⟨⟨h1, h2⟩, h3⟩ := ih
      obtain ⟨h4, h5⟩ := hstep _ h1 h2
      refine ⟨by rw [iterate_succ_apply']; exact h4, ?_⟩
      rw [← h3, hθ]
      simp only
      rw [iterate_succ_apply' T, h5, iterate_succ_apply, Λ.symm_apply_apply]
  have hex1 : ∀ x, ∃ n : ℕ, x ≠ q → T^[n] x ∈ e.source ∧ ‖e (T^[n] x)‖ < 1 := by
    intro x
    by_cases hx : x = q
    · exact ⟨0, fun h => absurd hx h⟩
    · obtain ⟨n, hn⟩ := hTn x hx
      exact ⟨n, fun _ => hn⟩
  choose N hN using hex1
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : M → E, Θ = fun x => θ (N x) x := ⟨_, rfl⟩
  have hΘn : ∀ x n, T^[n] x ∈ e.source ∧ ‖e (T^[n] x)‖ < 1 → Θ x = θ n x := by
    intro x n hn
    have hx : x ≠ q := by
      rintro rfl
      rw [hTnq] at hn
      exact hq hn.1
    rw [hΘ]
    rcases le_total (N x) n with h | h
    · exact ((hθc x _ _ h (hN x hx)).2).symm
    · exact (hθc x _ _ h hn).2
  -- the backward map
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℕ → E → M, ξ = fun n v => T.symm^[n] (e.symm (Λ^[n] v)) := ⟨_, rfl⟩
  have hξc : ∀ v n m, n ≤ m → ‖Λ^[n] v‖ < 1 → ‖Λ^[m] v‖ < 1 ∧ ξ m v = ξ n v := by
    intro v n m hnm hn
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨hn, rfl⟩
    | succ m _ ih =>
      obtain ⟨h1, h2⟩ := ih
      have h3 : ‖Λ (Λ^[m] v)‖ < 1 := by
        have := hΛ (Λ^[m] v)
        have := norm_nonneg (Λ^[m] v)
        linarith
      refine ⟨by rw [iterate_succ_apply']; exact h3, ?_⟩
      rw [← h2, hξ]
      simp only
      rw [iterate_succ_apply' Λ, ← hT _ h1.le, iterate_succ_apply, T.symm_apply_apply]
  have hex2 : ∀ v : E, ∃ n : ℕ, ‖Λ^[n] v‖ < 1 := by
    intro v
    have h1 : ∀ n : ℕ, ‖Λ^[n] v‖ ≤ (1 / 2 : ℝ) ^ n * ‖v‖ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply', pow_succ]
        have := hΛ (Λ^[n] v)
        linarith
    have h2 : 0 < 1 / (‖v‖ + 1) := by positivity
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h2 (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨n, (h1 n).trans_lt ?_⟩
    have h3 : 0 ≤ ‖v‖ := norm_nonneg v
    have h4 : 0 < ‖v‖ + 1 := by linarith
    calc (1 / 2 : ℝ) ^ n * ‖v‖ ≤ 1 / (‖v‖ + 1) * ‖v‖ := by gcongr
      _ < 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_lt_one h4]
        linarith
  choose K hK using hex2
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : E → M, Ξ = fun v => ξ (K v) v := ⟨_, rfl⟩
  have hΞn : ∀ v n, ‖Λ^[n] v‖ < 1 → Ξ v = ξ n v := by
    intro v n hn
    rw [hΞ]
    rcases le_total (K v) n with h | h
    · exact ((hξc v _ _ h (hK v)).2).symm
    · exact (hξc v _ _ h hn).2
  -- iterates of T and its inverse
  have hTT : ∀ n x, T^[n] (T.symm^[n] x) = x := fun n x =>
    (LeftInverse.iterate (f := T.symm) (g := T) T.apply_symm_apply n) x
  have hTT' : ∀ n x, T.symm^[n] (T^[n] x) = x := fun n x =>
    (LeftInverse.iterate (f := T) (g := T.symm) T.symm_apply_apply n) x
  have hLL : ∀ n v, Λ^[n] (Λ.symm^[n] v) = v := fun n v =>
    (LeftInverse.iterate (f := Λ.symm) (g := Λ) Λ.apply_symm_apply n) v
  have hLL' : ∀ n v, Λ.symm^[n] (Λ^[n] v) = v := fun n v =>
    (LeftInverse.iterate (f := Λ) (g := Λ.symm) Λ.symm_apply_apply n) v
  have hTΞ : ∀ v, T^[K v] (Ξ v) ∈ e.source ∧ e (T^[K v] (Ξ v)) = Λ^[K v] v := by
    intro v
    have h1 := ht1 _ (hK v)
    have h2 : T^[K v] (Ξ v) = e.symm (Λ^[K v] v) := by
      rw [hΞ, hξ]
      exact hTT _ _
    rw [h2]
    exact ⟨e.map_target h1, e.right_inv h1⟩
  have hΞq : ∀ v, Ξ v ≠ q := by
    intro v hv
    have h1 := (hTΞ v).1
    rw [hv, hTnq] at h1
    exact hq h1
  have hΘΞ : ∀ v, Θ (Ξ v) = v := by
    intro v
    obtain ⟨h1, h2⟩ := hTΞ v
    rw [hΘn (Ξ v) (K v) ⟨h1, by rw [h2]; exact hK v⟩, hθ]
    simp only
    rw [h2, hLL']
  have hΞΘ : ∀ x, x ≠ q → Ξ (Θ x) = x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hN x hx
    have h3 : Λ^[N x] (Θ x) = e (T^[N x] x) := by
      rw [hΘ, hθ]
      exact hLL _ _
    rw [hΞn (Θ x) (N x) (by rw [h3]; exact h2), hξ]
    simp only
    rw [h3, e.left_inv h1, hTT']
  -- smoothness of the forward map
  have hBo : IsOpen {z | z ∈ e.source ∧ ‖e z‖ < 1} := by
    have h1 : IsOpen (e.source ∩ e ⁻¹' Metric.ball (0 : E) 1) :=
      e.isOpen_inter_preimage Metric.isOpen_ball
    convert h1 using 1
    ext z
    simp
  have hΘs : ∀ x, x ≠ q → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Θ x := by
    intro x hx
    obtain ⟨F, hF⟩ := exists_iterate T (N x)
    have hF' : (F : M → M) = T^[N x] := funext hF
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (θ (N x)) x := by
      have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e (F x) := by
        rw [hF]
        exact he.contMDiffAt (e.open_source.mem_nhds (hN x hx).1)
      have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z => e (F z)) x :=
        ContMDiffAt.comp x h2 F.contMDiffAt
      have h4 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z => Λ.symm^[N x] (e (F z))) x :=
        ContMDiffAt.comp x (contDiff_iterate' Λ.symm.contDiff (N x)).contMDiff.contMDiffAt h3
      rw [hF'] at h4
      rw [hθ]
      exact h4
    apply h1.congr_of_eventuallyEq
    have h5 : IsOpen (F ⁻¹' {z | z ∈ e.source ∧ ‖e z‖ < 1}) := hBo.preimage F.continuous
    have h6 : x ∈ F ⁻¹' {z | z ∈ e.source ∧ ‖e z‖ < 1} := by
      show F x ∈ e.source ∧ ‖e (F x)‖ < 1
      rw [hF]
      exact hN x hx
    filter_upwards [h5.mem_nhds h6] with z hz
    apply hΘn z (N x)
    have h7 : F z ∈ e.source ∧ ‖e (F z)‖ < 1 := hz
    rwa [hF] at h7
  -- smoothness of the backward map
  have hΞs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Ξ := by
    intro v
    obtain ⟨F, hF⟩ := exists_iterate T.symm (K v)
    have hF' : (F : M → M) = T.symm^[K v] := funext hF
    have hLs : ContDiff ℝ ∞ (Λ^[K v]) := contDiff_iterate' Λ.contDiff (K v)
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (ξ (K v)) v := by
      have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm (Λ^[K v] v) :=
        he'.contMDiffAt (e.open_target.mem_nhds (ht1 _ (hK v)))
      have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z => e.symm (Λ^[K v] z)) v :=
        ContMDiffAt.comp v h2 hLs.contMDiff.contMDiffAt
      have h4 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z => F (e.symm (Λ^[K v] z))) v :=
        ContMDiffAt.comp v F.contMDiffAt h3
      rw [hF'] at h4
      rw [hξ]
      exact h4
    apply h1.congr_of_eventuallyEq
    have h5 : IsOpen {z | ‖Λ^[K v] z‖ < 1} := isOpen_lt hLs.continuous.norm continuous_const
    filter_upwards [h5.mem_nhds (hK v)] with z hz
    exact hΞn z (K v) hz
  refine ⟨{ toFun := fun x => Θ x.1
            invFun := fun v => ⟨Ξ v, hΞq v⟩
            left_inv := fun x => Subtype.ext (hΞΘ x.1 x.2)
            right_inv := fun v => hΘΞ v
            contMDiff_toFun := fun x => contMDiffAt_subtype_iff.mpr (hΘs x.1 x.2)
            contMDiff_invFun := ?_ }⟩
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact hΞs

end Final
section Reeb
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A nonempty manifold of positive dimension is infinite. -/
lemma infinite_of_charted [Nontrivial E] [Nonempty M] : Infinite M := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  obtain ⟨x⟩ := ‹Nonempty M›
  have h1 : (chartAt E x).target.Infinite := by
    have : (𝓝[≠] (chartAt E x x)).NeBot := Module.punctured_nhds_neBot ℝ E _
    exact infinite_of_mem_nhds (chartAt E x x)
      ((chartAt E x).open_target.mem_nhds (mem_chart_target E x))
  have h2 : ((chartAt E x).symm '' (chartAt E x).target).Infinite :=
    h1.image (chartAt E x).symm.injOn
  exact h2 (Set.toFinite _)

variable [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A global minimum is a critical point. -/
lemma mfderiv_eq_zero_of_min {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) {p : M}
    (hp : ∀ x, f p ≤ f x) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p = 0 := by
  rw [mfderiv_eq_zero_iff_chart hf (chartAt E p) contMDiffOn_chart contMDiffOn_chart_symm
    (mem_chart_source E p)]
  apply IsLocalMin.fderiv_eq_zero
  refine Filter.Eventually.of_forall fun y => ?_
  simp only [comp_apply]
  rw [(chartAt E p).left_inv (mem_chart_source E p)]
  exact hp _

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A global maximum is a critical point. -/
lemma mfderiv_eq_zero_of_max {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) {p : M}
    (hp : ∀ x, f x ≤ f p) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p = 0 := by
  rw [mfderiv_eq_zero_iff_chart hf (chartAt E p) contMDiffOn_chart contMDiffOn_chart_symm
    (mem_chart_source E p)]
  apply IsLocalMax.fderiv_eq_zero
  refine Filter.Eventually.of_forall fun y => ?_
  simp only [comp_apply]
  rw [(chartAt E p).left_inv (mem_chart_source E p)]
  exact hp _

/-- Strong form of the Reeb theorem: a closed manifold carrying a smooth function with at most two
critical points, degenerate or not, is diffeomorphic to the model space after removing a point. -/
theorem reeb [CompactSpace M] [Nontrivial E] [Nonempty M] {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hc : {x | mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x = 0}.encard ≤ 2) :
    ∃ q : M, Nonempty ((⟨{q}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens M)
      ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) := by
  have hfc : Continuous f := hf.continuous
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := M)) hfc.continuousOn
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := M)) hfc.continuousOn
  replace hp : ∀ x, f p ≤ f x := fun x => hp (mem_univ x)
  replace hq : ∀ x, f x ≤ f q := fun x => hq (mem_univ x)
  have hpc := mfderiv_eq_zero_of_min hf hp
  have hqc := mfderiv_eq_zero_of_max hf hq
  have hlt : f p < f q := by
    refine lt_of_le_of_ne (hp q) fun heq => ?_
    have h1 : {x | mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x = 0} = univ := by
      ext x
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      apply mfderiv_eq_zero_of_min hf
      intro y
      have h2 := hq x
      have h3 := hp y
      linarith
    rw [h1] at hc
    have : Infinite M := infinite_of_charted (E := E)
    rw [Set.infinite_univ.encard_eq] at hc
    exact absurd hc (by decide)
  have hpq : p ≠ q := by
    rintro rfl
    exact lt_irrefl _ hlt
  have hcrit : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x = 0 → x = p ∨ x = q := by
    have hsub : ({p, q} : Set M) ⊆ {x | mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x = 0} := by
      rintro x (rfl | rfl)
      · exact hpc
      · exact hqc
    have h1 := (Set.toFinite ({p, q} : Set M)).eq_of_subset_of_encard_le hsub
      (by rw [Set.encard_pair hpq]; exact hc)
    intro x hx
    have h2 : x ∈ ({p, q} : Set M) := by
      rw [h1]
      exact hx
    simpa using h2
  have hpmin : ∀ x, x ≠ p → f p < f x := by
    intro x hx
    refine lt_of_le_of_ne (hp x) fun heq => ?_
    rcases hcrit x (mfderiv_eq_zero_of_min hf fun y => heq ▸ hp y) with h | h
    · exact hx h
    · rw [h] at heq
      exact hlt.ne heq
  have hqmax : ∀ x, x ≠ q → f x < f q := by
    intro x hx
    refine lt_of_le_of_ne (hq x) fun heq => ?_
    rcases hcrit x (mfderiv_eq_zero_of_max hf fun y => heq ▸ hq y) with h | h
    · rw [h] at heq
      exact hlt.ne heq
    · exact hx h
  -- the descent diffeomorphism
  obtain ⟨Ψ, hΨ1, hΨ2⟩ := exists_descent hf
  have hΨle : ∀ x, f (Ψ x) ≤ f x := by
    intro x
    by_cases hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x = 0
    · rw [hΨ1 x hx]
    · exact (hΨ2 x hx).le
  have hΨlt : ∀ x, x ≠ p → x ≠ q → f (Ψ x) < f x := fun x h1 h2 =>
    hΨ2 x fun h => (hcrit x h).elim h1 h2
  obtain ⟨e, hpe, hqe, hp0, hball, he, he'⟩ := exists_centred_chart (E := E) hpq
  have hBo : IsOpen {z | z ∈ e.source ∧ ‖e z‖ < 1} := by
    have h1 : IsOpen (e.source ∩ e ⁻¹' Metric.ball (0 : E) 1) :=
      e.isOpen_inter_preimage Metric.isOpen_ball
    convert h1 using 1
    ext z
    simp
  obtain ⟨m, hm, hmB⟩ : ∃ m, f p < m ∧ ∀ z, f z < m → z ∈ e.source ∧ ‖e z‖ < 1 := by
    rcases ({z | z ∈ e.source ∧ ‖e z‖ < 1}ᶜ).eq_empty_or_nonempty with hE | hE
    · refine ⟨f p + 1, by linarith, fun z _ => ?_⟩
      have h1 : z ∉ {z | z ∈ e.source ∧ ‖e z‖ < 1}ᶜ := by
        rw [hE]
        exact notMem_empty z
      exact not_not.mp h1
    · obtain ⟨x₀, hx₀, hmin⟩ := hBo.isClosed_compl.isCompact.exists_isMinOn hE hfc.continuousOn
      refine ⟨f x₀, hpmin x₀ ?_, fun z hz => ?_⟩
      · rintro rfl
        exact hx₀ ⟨hpe, by rw [hp0]; simp⟩
      · by_contra hcon
        exact absurd (hmin (show z ∈ {z | z ∈ e.source ∧ ‖e z‖ < 1}ᶜ from hcon)) (not_le.mpr hz)
  obtain ⟨c, hcq, hcD⟩ : ∃ c, c < f q ∧ ∀ y ∈ Metric.closedBall (0 : E) 2, f (e.symm y) ≤ c := by
    have h1 : IsCompact (e.symm '' Metric.closedBall (0 : E) 2) :=
      (isCompact_closedBall (0 : E) 2).image_of_continuousOn (e.continuousOn_symm.mono hball)
    have h2 : (e.symm '' Metric.closedBall (0 : E) 2).Nonempty :=
      ⟨e.symm 0, 0, by simp, rfl⟩
    obtain ⟨x₁, ⟨y₁, hy₁, rfl⟩, hmax⟩ := h1.exists_isMaxOn h2 hfc.continuousOn
    refine ⟨f (e.symm y₁), hqmax _ ?_, fun y hy => hmax ⟨y, hy, rfl⟩⟩
    intro h
    exact hqe (h ▸ e.map_target (hball hy₁))
  obtain ⟨N, hN⟩ := uniform_descent hfc Ψ.continuous hΨle hΨlt hcq hm
  obtain ⟨G, hG⟩ := exists_iterate Ψ (N + 1)
  have hG' : (G : M → M) = Ψ^[N + 1] := funext hG
  have hGp : G p = p := by
    rw [hG]
    exact iterate_fixed (hΨ1 p hpc) _
  have hGq : G q = q := by
    rw [hG]
    exact iterate_fixed (hΨ1 q hqc) _
  have hG2 : ∀ y ∈ Metric.closedBall (0 : E) 2,
      G (e.symm y) ∈ e.source ∧ ‖e (G (e.symm y))‖ < 1 := by
    intro y hy
    apply hmB
    rw [hG]
    exact hN (N + 1) (by omega) _ (hcD y hy)
  have hGn : ∀ x, x ≠ q → ∃ n : ℕ, G^[n] x ∈ e.source ∧ ‖e (G^[n] x)‖ < 1 := by
    intro x hx
    obtain ⟨N', hN'⟩ := uniform_descent hfc Ψ.continuous hΨle hΨlt (hqmax x hx) hm
    refine ⟨N', hmB _ ?_⟩
    rw [hG', ← iterate_mul]
    exact hN' _ (Nat.le_mul_of_pos_left N' (Nat.succ_pos N)) x le_rfl
  obtain ⟨T, Λ, h1, h2, h3, h4⟩ :=
    exists_linearised e he he' hpe hqe hp0 hball G hGp hGq hG2 hGn
  exact ⟨q, exists_diffeo_compl e he he' hqe hball T Λ h1 h2 h3 h4⟩

end Reeb

section Exterior
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- A smooth function on the manifold which equals `1 - ‖e x‖ ^ 2` near a chart ball and is
negative far away. -/
lemma exists_height [T2Space M] (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source)
    (hball : Metric.closedBall (0 : E) 2 ⊆ e.target) :
    ∃ p : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ p ∧ (∀ x, -3 ≤ p x) ∧ (∀ x, p x ≤ 1) ∧
      (∀ x ∈ e.source, ‖e x‖ < 3 / 2 → p x = 1 - ‖e x‖ ^ 2) ∧
      (∀ x, 0 ≤ p x → x ∈ e.source ∧ ‖e x‖ ≤ 1) := by
  classical
  let χ : ContDiffBump (0 : E) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
  let h : E → ℝ := fun y => χ y * (4 - ‖y‖ ^ 2)
  have hhs : ContDiff ℝ ∞ h := χ.contDiff.mul (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hh0 : ∀ y, 2 ≤ ‖y‖ → h y = 0 := by
    intro y hy
    have : χ y = 0 := χ.zero_of_le_dist (by simpa [χ] using hy)
    simp [h, this]
  have hhn : ∀ y, 0 ≤ h y := by
    intro y
    by_cases hy : 2 ≤ ‖y‖
    · rw [hh0 y hy]
    · push Not at hy
      have : ‖y‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg y]
      exact mul_nonneg χ.nonneg (by linarith)
  have hh4 : ∀ y, h y ≤ 4 := by
    intro y
    by_cases hy : 2 ≤ ‖y‖
    · rw [hh0 y hy]; norm_num
    · push Not at hy
      have h1 : ‖y‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg y]
      have h2 : χ y ≤ 1 := χ.le_one
      have h3 : 0 ≤ χ y := χ.nonneg
      have h4 : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
      show χ y * (4 - ‖y‖ ^ 2) ≤ 4
      nlinarith
  let p : M → ℝ := fun x => -3 + if x ∈ e.source then h (e x) else 0
  have hK : IsClosed (e.symm '' Metric.closedBall (0 : E) 2) :=
    ((isCompact_closedBall (0 : E) 2).image_of_continuousOn
      (e.continuousOn_symm.mono hball)).isClosed
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ e.source
    · have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => -3 + h (e x)) x := by
        have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e x := he.contMDiffAt (e.open_source.mem_nhds hx)
        have h3 : ContDiff ℝ ∞ (fun y => -3 + h y) := contDiff_const.add hhs
        exact (h3.contMDiff.contMDiffAt (x := e x)).comp x h2
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hx] with z hz
      simp [p, hz]
    · have hxK : x ∉ e.symm '' Metric.closedBall (0 : E) 2 := by
        rintro ⟨y, hy, rfl⟩
        exact hx (e.map_target (hball hy))
      refine (contMDiffAt_const (c := (-3 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hxK] with z hz
      by_cases hzs : z ∈ e.source
      · have : 2 ≤ ‖e z‖ := by
          by_contra hlt
          push Not at hlt
          exact hz ⟨e z, by simpa using hlt.le, e.left_inv hzs⟩
        simp [p, hzs, hh0 _ this]
      · simp [p, hzs]
  · intro x
    by_cases hx : x ∈ e.source
    · simp only [p, hx, if_true]; linarith [hhn (e x)]
    · simp [p, hx]
  · intro x
    by_cases hx : x ∈ e.source
    · simp only [p, hx, if_true]; linarith [hh4 (e x)]
    · simp only [p, hx, if_false]; norm_num
  · intro x hx hlt
    have : χ (e x) = 1 := χ.one_of_mem_closedBall (by simpa [χ] using hlt.le)
    simp only [p, hx, if_true, h, this]; ring
  · intro x hp
    by_cases hx : x ∈ e.source
    · refine ⟨hx, ?_⟩
      simp only [p, hx, if_true] at hp
      by_contra hlt
      push Not at hlt
      by_cases h2 : 2 ≤ ‖e x‖
      · rw [hh0 _ h2] at hp; norm_num at hp
      · push Not at h2
        have h1 : 1 < ‖e x‖ ^ 2 := by nlinarith
        have h3 : ‖e x‖ ^ 2 < 4 := by nlinarith
        have h4 : χ (e x) ≤ 1 := χ.le_one
        have h5 : 0 ≤ χ (e x) := χ.nonneg
        have h6 : h (e x) = χ (e x) * (4 - ‖e x‖ ^ 2) := rfl
        nlinarith
    · simp only [p, hx, if_false] at hp; norm_num at hp

omit [ChartedSpace E M] in
/-- The puncture retracts onto the complement of a chart ball. -/
lemma exists_retraction [T2Space M] (e : OpenPartialHomeomorph M E)
    (hball : Metric.closedBall (0 : E) 2 ⊆ e.target) {q : M} (hq : q ∈ e.source) (hq0 : e q = 0) :
    ∃ ρ : C(({q}ᶜ : Set M), M), (∀ x, ρ x ∈ e.source → 1 ≤ ‖e (ρ x)‖) ∧
      ∀ x : ({q}ᶜ : Set M), (x.1 ∈ e.source → 1 ≤ ‖e x.1‖) → ρ x = x.1 := by
  classical
  let r : M → M := fun x => if x ∈ e.source then e.symm (max 1 ‖e x‖⁻¹ • e x) else x
  have hK : IsClosed (e.symm '' Metric.closedBall (0 : E) 1) :=
    ((isCompact_closedBall (0 : E) 1).image_of_continuousOn
      (e.continuousOn_symm.mono ((Metric.closedBall_subset_closedBall (by norm_num)).trans
        hball))).isClosed
  have hne : ∀ x ∈ e.source, x ≠ q → e x ≠ 0 := by
    intro x hx hxq h0
    exact hxq (e.injOn hx hq (h0.trans hq0.symm))
  have hfix : ∀ x, (x ∈ e.source → 1 ≤ ‖e x‖) → r x = x := by
    intro x hx
    by_cases hs : x ∈ e.source
    · have h1 : ‖e x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hx hs)
      simp only [r, hs, if_true, max_eq_left h1, one_smul]
      exact e.left_inv hs
    · simp [r, hs]
  have hsmall : ∀ x ∈ e.source, x ≠ q → ‖e x‖ ≤ 1 → ‖max 1 ‖e x‖⁻¹ • e x‖ = 1 := by
    intro x hx hxq hle
    have h0 : 0 < ‖e x‖ := norm_pos_iff.mpr (hne x hx hxq)
    have h1 : 1 ≤ ‖e x‖⁻¹ := (one_le_inv₀ h0).mpr hle
    rw [max_eq_right h1, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  have htar : ∀ x ∈ e.source, x ≠ q → max 1 ‖e x‖⁻¹ • e x ∈ e.target := by
    intro x hx hxq
    by_cases hle : ‖e x‖ ≤ 1
    · exact hball (by simp [hsmall x hx hxq hle])
    · push Not at hle
      have h1 : ‖e x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hle.le
      rw [max_eq_left h1, one_smul]
      exact e.map_source hx
  have hcont : ∀ x, x ≠ q → ContinuousAt r x := by
    intro x hxq
    by_cases hs : x ∈ e.source
    · have h1 : ContinuousAt (fun z => e.symm (max 1 ‖e z‖⁻¹ • e z)) x := by
        have h2 : ContinuousAt e x := e.continuousAt hs
        have h3 : ContinuousAt (fun z => max 1 ‖e z‖⁻¹ • e z) x :=
          (continuousAt_const.max (h2.norm.inv₀ (norm_ne_zero_iff.mpr (hne x hs hxq)))).smul h2
        exact ContinuousAt.comp (f := fun z => max 1 ‖e z‖⁻¹ • e z)
          (e.continuousAt_symm (htar x hs hxq)) h3
      refine h1.congr ?_
      filter_upwards [e.open_source.mem_nhds hs] with z hz
      simp [r, hz]
    · have hxK : x ∉ e.symm '' Metric.closedBall (0 : E) 1 := by
        rintro ⟨y, hy, rfl⟩
        exact hs (e.map_target (hball (Metric.closedBall_subset_closedBall (by norm_num) hy)))
      refine continuousAt_id.congr ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hxK] with z hz
      refine (hfix z fun hzs => ?_).symm
      by_contra hlt
      push Not at hlt
      exact hz ⟨e z, by simpa using hlt.le, e.left_inv hzs⟩
  refine ⟨⟨fun x => r x.1, ?_⟩, ?_, ?_⟩
  · exact continuous_iff_continuousAt.mpr fun x =>
      ContinuousAt.comp (f := Subtype.val) (hcont x.1 x.2) continuousAt_subtype_val
  · intro x hx
    have hx' : r x.1 ∈ e.source := hx
    show 1 ≤ ‖e (r x.1)‖
    by_cases hs : x.1 ∈ e.source
    · by_cases hle : ‖e x.1‖ ≤ 1
      · have : e (r x.1) = max 1 ‖e x.1‖⁻¹ • e x.1 := by
          simp only [r, hs, if_true]
          exact e.right_inv (htar x.1 hs x.2)
        rw [this, hsmall x.1 hs x.2 hle]
      · push Not at hle
        rw [hfix x.1 fun _ => hle.le]
        exact hle.le
    · have : r x.1 = x.1 := by simp [r, hs]
      rw [this] at hx'
      exact absurd hx' hs
  · intro x hx
    exact hfix x.1 hx

/-- The sublevel set used as a thickening of the exterior of a chart ball is contractible. -/
lemma contractible_thickening [T2Space M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : OpenPartialHomeomorph M E)
    (hball : Metric.closedBall (0 : E) 2 ⊆ e.target) {q : M} (hq : q ∈ e.source) (hq0 : e q = 0)
    (hc : ContractibleSpace ({q}ᶜ : Set M)) {p : M → ℝ}
    (hp1 : ∀ x ∈ e.source, ‖e x‖ < 3 / 2 → p x = 1 - ‖e x‖ ^ 2)
    (hp2 : ∀ x, 0 ≤ p x → x ∈ e.source ∧ ‖e x‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ContractibleSpace {z : M × V | δ * p z.1 + ‖z.2‖ ^ 2 ≤ 0} := by
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_retraction e hball hq hq0
  have hle : ∀ x, p x ≤ 0 → x ∈ e.source → 1 ≤ ‖e x‖ := by
    intro x hx hs
    by_contra hlt
    push Not at hlt
    have := hp1 x hs (by linarith)
    nlinarith [norm_nonneg (e x)]
  have hge : ∀ x, (x ∈ e.source → 1 ≤ ‖e x‖) → p x ≤ 0 := by
    intro x hx
    by_contra hlt
    push Not at hlt
    obtain ⟨hs, h1⟩ := hp2 x hlt.le
    have h2 := hx hs
    have h3 : ‖e x‖ = 1 := le_antisymm h1 h2
    have := hp1 x hs (by rw [h3]; norm_num)
    rw [h3] at this
    linarith
  set W : Set (M × V) := {z : M × V | δ * p z.1 + ‖z.2‖ ^ 2 ≤ 0} with hW
  have hWp : ∀ z : W, p z.1.1 ≤ 0 := by
    intro z
    have h1 : δ * p z.1.1 + ‖z.1.2‖ ^ 2 ≤ 0 := z.2
    by_contra hlt
    push Not at hlt
    have := mul_pos hδ hlt
    nlinarith [sq_nonneg ‖z.1.2‖]
  have hWq : ∀ z : W, z.1.1 ∈ ({q}ᶜ : Set M) := by
    intro z hz
    have hz' : z.1.1 = q := hz
    have h1 := hWp z
    rw [hz', hp1 q hq (by rw [hq0]; simp), hq0] at h1
    norm_num at h1
  let π : C(W, ({q}ᶜ : Set M)) :=
    ⟨fun z => ⟨z.1.1, hWq z⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  have hjm : ∀ x : ({q}ᶜ : Set M), ((ρ x, 0) : M × V) ∈ W := by
    intro x
    have : p (ρ x) ≤ 0 := hge _ (hρ1 x)
    show δ * p (ρ x) + ‖(0 : V)‖ ^ 2 ≤ 0
    rw [norm_zero]
    nlinarith
  let j : C(({q}ᶜ : Set M), W) :=
    ⟨fun x => ⟨(ρ x, 0), hjm x⟩, (ρ.continuous.prodMk continuous_const).subtype_mk hjm⟩
  have hj : (ContinuousMap.id W).Homotopic (j.comp π) := by
    refine ⟨⟨⟨fun s => ⟨(s.2.1.1, (1 - (s.1 : ℝ)) • s.2.1.2), ?_⟩, ?_⟩, ?_, ?_⟩⟩
    · have h1 : δ * p s.2.1.1 + ‖s.2.1.2‖ ^ 2 ≤ 0 := s.2.2
      have h2 : ‖(1 - (s.1 : ℝ)) • s.2.1.2‖ ≤ ‖s.2.1.2‖ := by
        rw [norm_smul]
        have h3 : ‖1 - (s.1 : ℝ)‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [s.1.2.1, s.1.2.2]
        nlinarith [norm_nonneg s.2.1.2]
      have h4 : ‖(1 - (s.1 : ℝ)) • s.2.1.2‖ ^ 2 ≤ ‖s.2.1.2‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
      show δ * p s.2.1.1 + ‖(1 - (s.1 : ℝ)) • s.2.1.2‖ ^ 2 ≤ 0
      linarith
    · refine Continuous.subtype_mk ?_ _
      fun_prop
    · intro z
      apply Subtype.ext
      simp
    · intro z
      apply Subtype.ext
      have : ρ (π z) = z.1.1 := hρ2 (π z) (hle _ (hWp z))
      simp [j, this]
  rw [contractible_iff_id_nullhomotopic]
  have hid : (ContinuousMap.id ({q}ᶜ : Set M)).Nullhomotopic :=
    (contractible_iff_id_nullhomotopic _).mp hc
  obtain ⟨c, hcc⟩ := hid
  refine ⟨j c, hj.trans ?_⟩
  have h1 : (j.comp ((ContinuousMap.id ({q}ᶜ : Set M)).comp π)).Homotopic
      (j.comp ((ContinuousMap.const _ c).comp π)) :=
    (ContinuousMap.Homotopic.refl j).comp (hcc.comp (ContinuousMap.Homotopic.refl π))
  have h2 : j.comp ((ContinuousMap.id ({q}ᶜ : Set M)).comp π) = j.comp π := by
    ext z <;> rfl
  have h3 : j.comp ((ContinuousMap.const _ c).comp π) = ContinuousMap.const _ (j c) := by
    ext z <;> rfl
  rw [h2, h3] at h1
  exact h1

end Exterior

section Transport

/-- Transport of a family of injective linear maps along a homotopy of projections. -/
lemma exists_transport {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : K × ℝ → (V →L[ℝ] V)) (hP : Continuous P) (hPP : ∀ z w, P z (P z w) = P z w)
    (B : V →L[ℝ] F) (hB : ∀ x w, P (x, 1) w = w → B w = 0 → w = 0) :
    ∃ A : K → (V →L[ℝ] F), Continuous A ∧ ∀ x w, P (x, 0) w = w → A x w = 0 → w = 0 := by
  -- uniform continuity in the parameter
  obtain ⟨δ, hδ, hδP⟩ : ∃ δ > 0, ∀ x : K, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |s - t| < δ → ‖P (x, s) - P (x, t)‖ < 1 := by
    let Q : C(ℝ, C(K, V →L[ℝ] V)) :=
      ⟨fun t => ⟨fun x => P (x, t), by fun_prop⟩,
        ContinuousMap.continuous_of_continuous_uncurry _ (by
          show Continuous fun z : ℝ × K => P (z.2, z.1)
          fun_prop)⟩
    obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1)
      (c := fun t0 : ℝ => {t | dist (Q t) (Q t0) < 1 / 2}) isCompact_Icc
      (fun t0 => isOpen_lt (Q.continuous.dist continuous_const) continuous_const)
      (fun t _ => mem_iUnion.mpr ⟨t, by
        show dist (Q t) (Q t) < 1 / 2
        rw [dist_self]; norm_num⟩)
    refine ⟨δ, hδ, fun x s hs t ht hst => ?_⟩
    obtain ⟨t0, ht0⟩ := h s hs
    have h1 : dist (Q s) (Q t0) < 1 / 2 := ht0 (Metric.mem_ball_self hδ)
    have h1' : dist (Q t) (Q t0) < 1 / 2 := ht0 (by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]; exact hst)
    have h2 : dist (Q s x) (Q t0 x) ≤ dist (Q s) (Q t0) := ContinuousMap.dist_apply_le_dist x
    have h2' : dist (Q t x) (Q t0 x) ≤ dist (Q t) (Q t0) := ContinuousMap.dist_apply_le_dist x
    have h3 : dist (Q s x) (Q t x) ≤ dist (Q s x) (Q t0 x) + dist (Q t x) (Q t0 x) :=
      dist_triangle_right _ _ _
    rw [← dist_eq_norm]
    have h4 : dist (Q s x) (Q t x) < 1 := by linarith
    exact h4
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have key : ∀ j : ℕ, j ≤ N → ∃ A : K → (V →L[ℝ] F), Continuous A ∧
      ∀ x w, P (x, 1 - j / N) w = w → A x w = 0 → w = 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨fun _ => B, continuous_const, fun x w h1 h2 => hB x w (by simpa using h1) h2⟩
    | succ j ih =>
      intro hj
      obtain ⟨A, hA, hA'⟩ := ih (by omega)
      refine ⟨fun x => (A x).comp (P (x, 1 - j / N)), ?_, ?_⟩
      · exact hA.clm_comp (hP.comp (by fun_prop))
      · intro x w h1 h2
        have h3 : P (x, 1 - j / N) w = 0 := hA' x _ (hPP _ _) h2
        have hj1 : ((j + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hj
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        push_cast at hj1 h1
        have e1 : (1 : ℝ) - (j + 1) / N ∈ Icc (0 : ℝ) 1 := by
          constructor
          · rw [sub_nonneg, div_le_one hN0]; exact hj1
          · have : 0 ≤ ((j : ℝ) + 1) / N := by positivity
            linarith
        have e2 : (1 : ℝ) - j / N ∈ Icc (0 : ℝ) 1 := by
          constructor
          · rw [sub_nonneg, div_le_one hN0]; linarith
          · have : 0 ≤ (j : ℝ) / N := by positivity
            linarith
        have e3 : |(1 - ((j : ℝ) + 1) / N) - (1 - j / N)| < δ := by
          have : (1 - ((j : ℝ) + 1) / N) - (1 - j / N) = -(1 / N) := by field_simp; ring
          rw [this, abs_neg, abs_of_pos (by positivity)]
          rw [div_lt_iff₀ hN0]
          rw [div_lt_iff₀ hδ] at hN
          linarith
        have h4 := hδP x _ e1 _ e2 e3
        by_contra hw
        have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
        have h5 : ‖w‖ ≤ ‖P (x, 1 - ((j : ℝ) + 1) / N) - P (x, 1 - j / N)‖ * ‖w‖ := by
          have := (P (x, 1 - ((j : ℝ) + 1) / N) - P (x, 1 - j / N)).le_opNorm w
          rwa [ContinuousLinearMap.sub_apply, h1, h3, sub_zero] at this
        nlinarith
  obtain ⟨A, hA, hA'⟩ := key N le_rfl
  refine ⟨A, hA, fun x w h1 h2 => hA' x w ?_ h2⟩
  rw [div_self hN0.ne', sub_self]
  exact h1

end Transport

section Projection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The orthogonal projection onto the range of an injective linear map, by a formula. -/
lemma starProjection_range_eq (D : E →L[ℝ] V) (hD : Injective D) :
    (LinearMap.range (D : E →ₗ[ℝ] V)).starProjection =
      D.comp ((ContinuousLinearMap.inverse ((ContinuousLinearMap.adjoint D).comp D)).comp
        (ContinuousLinearMap.adjoint D)) := by
  have hinj : Injective ((ContinuousLinearMap.adjoint D).comp D) := by
    intro a b hab
    have h1 : (ContinuousLinearMap.adjoint D) (D (a - b)) = 0 := by
      have : (ContinuousLinearMap.adjoint D) (D a) = (ContinuousLinearMap.adjoint D) (D b) := hab
      rw [map_sub, map_sub, this, sub_self]
    have h2 : inner ℝ (D (a - b)) (D (a - b)) = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, h1, inner_zero_left]
    have h3 : D (a - b) = 0 := inner_self_eq_zero.mp h2
    have h4 : a - b = 0 := hD (by rw [h3, map_zero])
    exact sub_eq_zero.mp h4
  let e0 : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo
    (((ContinuousLinearMap.adjoint D).comp D : E →L[ℝ] E) : E →ₗ[ℝ] E) hinj).toContinuousLinearEquiv
  have he0 : (e0 : E →L[ℝ] E) = (ContinuousLinearMap.adjoint D).comp D := by
    ext x; rfl
  have hinv : ∀ u, ((ContinuousLinearMap.adjoint D).comp D)
      (ContinuousLinearMap.inverse ((ContinuousLinearMap.adjoint D).comp D) u) = u := by
    intro u
    rw [← he0, ContinuousLinearMap.inverse_equiv]
    exact e0.apply_symm_apply u
  ext w
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact ⟨_, rfl⟩
  · rw [Submodule.mem_orthogonal]
    rintro _ ⟨u, rfl⟩
    show inner ℝ (D u) (w - D _) = 0
    rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.adjoint_inner_right]
    exact sub_eq_zero.mpr (congrArg (inner ℝ u) (hinv ((ContinuousLinearMap.adjoint D) w)).symm)

/-- The orthogonal projection onto the range depends continuously on an injective linear map. -/
lemma continuousAt_starProjection_range {X : Type*} [TopologicalSpace X] {D : X → (E →L[ℝ] V)}
    {x : X} (hD : ContinuousAt D x) (hinj : ∀ᶠ y in 𝓝 x, Injective (D y)) :
    ContinuousAt (fun y => (LinearMap.range (D y : E →ₗ[ℝ] V)).starProjection) x := by
  have h1 : ContinuousAt (fun y => (D y).comp
      ((ContinuousLinearMap.inverse ((ContinuousLinearMap.adjoint (D y)).comp (D y))).comp
        (ContinuousLinearMap.adjoint (D y)))) x := by
    have h2 : ContinuousAt (fun y => ContinuousLinearMap.adjoint (D y)) x :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := V)).continuous.continuousAt.comp hD
    have h3 : ContinuousAt (fun y => (ContinuousLinearMap.adjoint (D y)).comp (D y)) x :=
      h2.clm_comp hD
    have h4 : ContinuousAt (ContinuousLinearMap.inverse : (E →L[ℝ] E) → (E →L[ℝ] E))
        ((ContinuousLinearMap.adjoint (D x)).comp (D x)) := by
      have hinjx : Injective (D x) := hinj.self_of_nhds
      have hinj' : Injective ((ContinuousLinearMap.adjoint (D x)).comp (D x)) := by
        intro a b hab
        have h1 : (ContinuousLinearMap.adjoint (D x)) (D x (a - b)) = 0 := by
          have : (ContinuousLinearMap.adjoint (D x)) (D x a) =
            (ContinuousLinearMap.adjoint (D x)) (D x b) := hab
          rw [map_sub, map_sub, this, sub_self]
        have h2 : inner ℝ (D x (a - b)) (D x (a - b)) = 0 := by
          rw [← ContinuousLinearMap.adjoint_inner_left, h1, inner_zero_left]
        have h3 : D x (a - b) = 0 := inner_self_eq_zero.mp h2
        have h4 : a - b = 0 := hinjx (by rw [h3, map_zero])
        exact sub_eq_zero.mp h4
      let e0 : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo
        (((ContinuousLinearMap.adjoint (D x)).comp (D x) : E →L[ℝ] E) : E →ₗ[ℝ] E)
          hinj').toContinuousLinearEquiv
      have he0 : (e0 : E →L[ℝ] E) = (ContinuousLinearMap.adjoint (D x)).comp (D x) := by
        ext x; rfl
      rw [← he0]
      exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) e0).continuousAt
    exact hD.clm_comp ((ContinuousAt.comp
      (f := fun y => (ContinuousLinearMap.adjoint (D y)).comp (D y)) h4 h3).clm_comp h2)
  refine h1.congr ?_
  filter_upwards [hinj] with y hy
  exact (starProjection_range_eq (D y) hy).symm

end Projection

section Chart
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] (I : ModelWithCorners ℝ E' H')
  [I.Boundaryless] [IsManifold I ∞ N]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

include I in
lemma mdiffAt_comp_chart_symm {g : N → F} {x₀ x : N} (hx : x ∈ (extChartAt I x₀).source)
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g x) :
    DifferentiableAt ℝ (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x) := by
  have : IsManifold I 1 N := IsManifold.of_le (n := ∞) (by simp)
  have h1 : MDifferentiableAt 𝓘(ℝ, E') I (extChartAt I x₀).symm (extChartAt I x₀ x) := by
    have := mdifferentiableWithinAt_extChartAt_symm (I := I) ((extChartAt I x₀).map_source hx)
    rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at this
  have h2 : MDifferentiableAt I 𝓘(ℝ, F) g ((extChartAt I x₀).symm (extChartAt I x₀ x)) := by
    rwa [(extChartAt I x₀).left_inv hx]
  exact (h2.comp _ h1).differentiableAt

include I in
/-- The derivative on the manifold is the derivative in a chart followed by an isomorphism. -/
lemma mfderiv_chart {g : N → F} {x₀ x : N} (hx : x ∈ (extChartAt I x₀).source)
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g x) (ξ : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, F) g x ξ = fderiv ℝ (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x)
      (mfderiv I 𝓘(ℝ, E') (extChartAt I x₀) x ξ) := by
  have : IsManifold I 1 N := IsManifold.of_le (n := ∞) (by simp)
  have h0 := mdiffAt_comp_chart_symm I hx hg
  have h1 : g =ᶠ[𝓝 x] (g ∘ (extChartAt I x₀).symm) ∘ (extChartAt I x₀) := by
    filter_upwards [(isOpen_extChartAt_source (I := I) x₀).mem_nhds hx] with z hz
    show g z = g ((extChartAt I x₀).symm (extChartAt I x₀ z))
    rw [(extChartAt I x₀).left_inv hz]
  have h2 : MDifferentiableAt I 𝓘(ℝ, E') (extChartAt I x₀) x :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (I := I)])
  have h3 := h0.hasFDerivAt.hasMFDerivAt.comp x h2.hasMFDerivAt
  have h4 := h3.mfderiv
  rw [h1.mfderiv_eq, h4]
  rfl

include I in
lemma mfderiv_chart_bijective {x₀ x : N} (hx : x ∈ (extChartAt I x₀).source) :
    Bijective (mfderiv I 𝓘(ℝ, E') (extChartAt I x₀) x) := by
  have : IsManifold I 1 N := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨T, hT⟩ := isInvertible_mfderiv_extChartAt (I := I) hx
  rw [← hT]
  exact T.bijective

include I in
lemma mfderiv_injective_iff_chart {g : N → F} {x₀ x : N} (hx : x ∈ (extChartAt I x₀).source)
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g x) :
    Injective (mfderiv I 𝓘(ℝ, F) g x) ↔
      Injective (fderiv ℝ (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x)) := by
  have hb := mfderiv_chart_bijective I hx
  have he : (mfderiv I 𝓘(ℝ, F) g x : TangentSpace I x → F) =
      (fderiv ℝ (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x)) ∘
        (mfderiv I 𝓘(ℝ, E') (extChartAt I x₀) x) := funext fun ξ => mfderiv_chart I hx hg ξ
  constructor
  · intro h
    have h' : Injective ((fderiv ℝ (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x)) ∘
        (mfderiv I 𝓘(ℝ, E') (extChartAt I x₀) x)) := by rw [← he]; exact h
    exact (Injective.of_comp_iff' _ hb).mp h'
  · intro h
    have : Injective (mfderiv I 𝓘(ℝ, F) g x : TangentSpace I x → F) := by
      rw [he]; exact h.comp hb.1
    exact this

include I in
lemma mfderiv_surjective_iff_chart {g : N → F} {x₀ x : N} (hx : x ∈ (extChartAt I x₀).source)
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g x) :
    Surjective (mfderiv I 𝓘(ℝ, F) g x) ↔
      Surjective (fderiv ℝ (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x)) := by
  have hb := mfderiv_chart_bijective I hx
  have he : (mfderiv I 𝓘(ℝ, F) g x : TangentSpace I x → F) =
      (fderiv ℝ (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x)) ∘
        (mfderiv I 𝓘(ℝ, E') (extChartAt I x₀) x) := funext fun ξ => mfderiv_chart I hx hg ξ
  constructor
  · intro h
    have h' : Surjective ((fderiv ℝ (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x)) ∘
        (mfderiv I 𝓘(ℝ, E') (extChartAt I x₀) x)) := by rw [← he]; exact h
    exact Surjective.of_comp h'
  · intro h
    have : Surjective (mfderiv I 𝓘(ℝ, F) g x : TangentSpace I x → F) := by
      rw [he]; exact h.comp hb.2
    exact this

include I in
lemma mfderiv_eq_zero_iff_extChart {g : N → F} {x₀ x : N} (hx : x ∈ (extChartAt I x₀).source)
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g x) :
    mfderiv I 𝓘(ℝ, F) g x = 0 ↔
      fderiv ℝ (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x) = 0 := by
  have hb := mfderiv_chart_bijective I hx
  constructor
  · intro h
    ext v
    obtain ⟨ξ, rfl⟩ := hb.2 v
    rw [← mfderiv_chart I hx hg ξ, h]
    rfl
  · intro h
    ext ξ
    rw [mfderiv_chart I hx hg ξ, h]
    rfl

include I in
/-- Smooth functions are smooth in charts. -/
lemma contDiffAt_comp_chart_symm {g : N → F} {x₀ x : N} (hx : x ∈ (extChartAt I x₀).source)
    (hg : ContMDiffAt I 𝓘(ℝ, F) ∞ g x) :
    ContDiffAt ℝ ∞ (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x) := by
  have h1 : ContMDiffAt 𝓘(ℝ, E') I ∞ (extChartAt I x₀).symm (extChartAt I x₀ x) := by
    have h2 := contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀
    exact h2.contMDiffAt ((isOpen_extChartAt_target (I := I) x₀).mem_nhds
      ((extChartAt I x₀).map_source hx))
  have h2 : ContMDiffAt I 𝓘(ℝ, F) ∞ g ((extChartAt I x₀).symm (extChartAt I x₀ x)) := by
    rwa [(extChartAt I x₀).left_inv hx]
  exact (h2.comp _ h1).contDiffAt

end Chart

section Trivialisation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The orthogonal projection onto the tangent space of an immersed manifold is continuous. -/
lemma continuous_tangent_projection {i : M → V} (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ i)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) i x)) :
    ∃ P : M → (V →L[ℝ] V), Continuous P ∧ (∀ x w, P x (P x w) = P x w) ∧
      ∀ x w, P x w = w ↔ ∃ ξ : TangentSpace 𝓘(ℝ, E) x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) i x ξ = w := by
  let T : ∀ x : M, Submodule ℝ V := fun x =>
    LinearMap.range ((show E →L[ℝ] V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) i x : E →L[ℝ] V) : E →ₗ[ℝ] V)
  have hmd : ∀ x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) i x := fun x =>
    hi.contMDiffAt.mdifferentiableAt (by simp)
  refine ⟨fun x => (T x).starProjection, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x₀
    let D : M → (E →L[ℝ] V) := fun x =>
      fderiv ℝ (i ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (extChartAt 𝓘(ℝ, E) x₀ x)
    have hs : ∀ᶠ x in 𝓝 x₀, x ∈ (extChartAt 𝓘(ℝ, E) x₀).source :=
      extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀
    have hD : ContinuousAt D x₀ := by
      have h1 := contDiffAt_comp_chart_symm 𝓘(ℝ, E) (mem_extChartAt_source (I := 𝓘(ℝ, E)) x₀)
        (hi.contMDiffAt (x := x₀))
      have h2 : ContinuousAt (fderiv ℝ (i ∘ (extChartAt 𝓘(ℝ, E) x₀).symm))
          (extChartAt 𝓘(ℝ, E) x₀ x₀) :=
        (h1.fderiv_right (m := 0) (by simp)).continuousAt
      exact ContinuousAt.comp (f := extChartAt 𝓘(ℝ, E) x₀) h2 (continuousAt_extChartAt x₀)
    have hDi : ∀ᶠ x in 𝓝 x₀, Injective (D x) := by
      filter_upwards [hs] with x hx
      exact (mfderiv_injective_iff_chart 𝓘(ℝ, E) hx (hmd x)).mp (hinj x)
    refine (continuousAt_starProjection_range hD hDi).congr ?_
    filter_upwards [hs] with x hx
    have hT : LinearMap.range (D x : E →ₗ[ℝ] V) = T x := by
      have hb := mfderiv_chart_bijective 𝓘(ℝ, E) hx
      ext w
      constructor
      · rintro ⟨v, rfl⟩
        obtain ⟨ξ, rfl⟩ := hb.2 v
        exact ⟨ξ, mfderiv_chart 𝓘(ℝ, E) hx (hmd x) ξ⟩
      · rintro ⟨ξ, rfl⟩
        exact ⟨mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x ξ,
          (mfderiv_chart 𝓘(ℝ, E) hx (hmd x) ξ).symm⟩
    have hcongr : ∀ (S S' : Submodule ℝ V) [S.HasOrthogonalProjection]
        [S'.HasOrthogonalProjection], S = S' → S.starProjection = S'.starProjection := by
      intro S S' _ _ h
      subst h
      rfl
    exact hcongr _ _ hT
  · intro x w
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  · intro x w
    show (T x).starProjection w = w ↔ _
    rw [Submodule.starProjection_eq_self_iff]
    exact Iff.rfl

/-- Over a closed subset of a contractible set the tangent bundle has a trivialisation which is
the restriction of a smooth family of linear maps on the ambient space. -/
lemma exists_trivialisation [CompactSpace M] [T2Space M] {i : M → V}
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ i)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) i x)) {U C : Set M}
    (hU : ContractibleSpace U) (hCU : C ⊆ U) (hC : IsClosed C) :
    ∃ A : M → (V →L[ℝ] E), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] E) ∞ A ∧
      ∀ x ∈ C, ∀ ξ : TangentSpace 𝓘(ℝ, E) x,
        A x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) i x ξ) = 0 → ξ = 0 := by
  classical
  obtain ⟨P, hP, hPP, hPT⟩ := continuous_tangent_projection hi hinj
  obtain ⟨c, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic U).mp hU
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  let Q : C × ℝ → (V →L[ℝ] V) := fun z =>
    P (H (projIcc 0 1 zero_le_one z.2, ⟨z.1.1, hCU z.1.2⟩)).1
  have hQ : Continuous Q := by
    refine hP.comp (continuous_subtype_val.comp (H.continuous.comp ?_))
    exact (continuous_projIcc.comp continuous_snd).prodMk
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _)
  -- a left inverse at the centre
  obtain ⟨B, hB⟩ : ∃ B : V →L[ℝ] E, ∀ ξ : TangentSpace 𝓘(ℝ, E) c.1,
      B (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) i c.1 ξ) = ξ := by
    let D : E →ₗ[ℝ] V :=
      ((show E →L[ℝ] V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) i c.1 : E →L[ℝ] V) : E →ₗ[ℝ] V)
    obtain ⟨L, hL⟩ := D.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hinj c.1))
    exact ⟨LinearMap.toContinuousLinearMap L, fun ξ => LinearMap.congr_fun hL ξ⟩
  obtain ⟨A₀, hA₀, hA₀i⟩ := exists_transport Q hQ (fun z w => hPP _ w) B (by
    intro x w h1 h2
    have h3 : Q (x, 1) = P c.1 := by
      have : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := by rw [projIcc_right]; rfl
      show P (H (projIcc 0 1 zero_le_one 1, ⟨x.1, hCU x.2⟩)).1 = P c.1
      rw [this, H.apply_one]
      rfl
    rw [h3, hPT] at h1
    obtain ⟨ξ, rfl⟩ := h1
    rw [hB] at h2
    rw [h2]
    exact (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) i c.1).map_zero)
  have hA₀i' : ∀ (x : C) w, P x.1 w = w → A₀ x w = 0 → w = 0 := by
    intro x w h1 h2
    refine hA₀i x w ?_ h2
    have : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := by rw [projIcc_left]; rfl
    show P (H (projIcc 0 1 zero_le_one 0, ⟨x.1, hCU x.2⟩)).1 w = w
    rw [this, H.apply_zero]
    exact h1
  -- a uniform lower bound
  obtain ⟨r, hr, hrb⟩ : ∃ r > 0, ∀ (x : C) w, P x.1 w = w → r * ‖w‖ ≤ ‖A₀ x w‖ := by
    let φ : C × Metric.sphere (0 : V) 1 → ℝ := fun z => ‖A₀ z.1 z.2.1‖ + ‖P z.1.1 z.2.1 - z.2.1‖
    have hφ : Continuous φ := by
      have h1 : Continuous fun z : C × Metric.sphere (0 : V) 1 => A₀ z.1 z.2.1 :=
        (hA₀.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)
      have h2 : Continuous fun z : C × Metric.sphere (0 : V) 1 => P z.1.1 z.2.1 :=
        (hP.comp (continuous_subtype_val.comp continuous_fst)).clm_apply
          (continuous_subtype_val.comp continuous_snd)
      exact h1.norm.add (h2.sub (continuous_subtype_val.comp continuous_snd)).norm
    have hφ0 : ∀ z, 0 < φ z := by
      intro z
      by_contra hle
      push Not at hle
      have h1 : ‖A₀ z.1 z.2.1‖ = 0 := by
        have h2 : φ z = ‖A₀ z.1 z.2.1‖ + ‖P z.1.1 z.2.1 - z.2.1‖ := rfl
        have := norm_nonneg (P z.1.1 z.2.1 - z.2.1)
        have := norm_nonneg (A₀ z.1 z.2.1)
        linarith
      have h3 : ‖P z.1.1 z.2.1 - z.2.1‖ = 0 := by
        have h2 : φ z = ‖A₀ z.1 z.2.1‖ + ‖P z.1.1 z.2.1 - z.2.1‖ := rfl
        have := norm_nonneg (P z.1.1 z.2.1 - z.2.1)
        linarith
      have h4 := hA₀i' z.1 z.2.1 (sub_eq_zero.mp (norm_eq_zero.mp h3)) (norm_eq_zero.mp h1)
      have h5 : ‖z.2.1‖ = 1 := by simpa using z.2.2
      rw [h4, norm_zero] at h5
      exact zero_ne_one h5
    obtain ⟨r, hr, hrz⟩ : ∃ r > 0, ∀ z, r ≤ φ z := by
      rcases isEmpty_or_nonempty (C × Metric.sphere (0 : V) 1) with he | he
      · exact ⟨1, one_pos, fun z => he.elim z⟩
      · obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hφ.continuousOn
        exact ⟨φ z₀, hφ0 z₀, fun z => hz₀ (mem_univ z)⟩
    refine ⟨r, hr, fun x w hw => ?_⟩
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hu : ‖‖w‖⁻¹ • w‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']
      have h1 := hrz (x, ⟨‖w‖⁻¹ • w, by simpa using hu⟩)
      have h2 : φ (x, ⟨‖w‖⁻¹ • w, by simpa using hu⟩) = ‖w‖⁻¹ * ‖A₀ x w‖ := by
        show ‖A₀ x (‖w‖⁻¹ • w)‖ + ‖P x.1 (‖w‖⁻¹ • w) - ‖w‖⁻¹ • w‖ = _
        rw [map_smul, map_smul, hw, sub_self, norm_zero, add_zero, norm_smul, norm_inv, norm_norm]
      rw [h2, inv_mul_eq_div, le_div_iff₀ hwn] at h1
      exact h1
  -- smoothing
  let A₁ : M → (V →L[ℝ] E) := fun x => if h : x ∈ C then A₀ ⟨x, h⟩ else 0
  have hA₁ : ContinuousOn A₁ C := by
    rw [continuousOn_iff_continuous_restrict]
    refine hA₀.congr fun x => ?_
    show A₀ x = A₁ x.1
    simp [A₁]
  let t : M → Set (V →L[ℝ] E) := fun x => if x ∈ C then Metric.ball (A₁ x) r else univ
  obtain ⟨A, hA⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞))
    𝓘(ℝ, E) (t := t) (by
      intro x
      by_cases hx : x ∈ C
      · simp only [t, hx, if_true]; exact convex_ball _ _
      · simp only [t, hx, if_false]; exact convex_univ) (by
      intro x
      by_cases hx : x ∈ C
      · refine ⟨A₁ x, ?_⟩
        have h1 : ∀ᶠ y in 𝓝[C] x, dist (A₁ y) (A₁ x) < r :=
          (hA₁ x hx).eventually (Metric.ball_mem_nhds (A₁ x) hr)
        filter_upwards [eventually_nhdsWithin_iff.mp h1] with y hy
        by_cases hyC : y ∈ C
        · simp only [t, hyC, if_true]
          rw [Metric.mem_ball, dist_comm]
          exact hy hyC
        · simp only [t, hyC, if_false]; trivial
      · refine ⟨0, ?_⟩
        filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy
        have hyC : y ∉ C := hy
        simp only [t, hyC, if_false]; trivial)
  refine ⟨A, A.contMDiff, fun x hx ξ hξ => ?_⟩
  set w : V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) i x ξ with hw
  have hw0 : w = 0 := by
    by_contra hne
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hne
    have h1 := hA x
    simp only [t, hx, if_true, Metric.mem_ball] at h1
    have h2 : A₁ x = A₀ ⟨x, hx⟩ := by simp [A₁, hx]
    have h3 := hrb ⟨x, hx⟩ w ((hPT x w).mpr ⟨ξ, rfl⟩)
    have h4 : A₀ ⟨x, hx⟩ w = (A₀ ⟨x, hx⟩ - A x) w := by
      rw [ContinuousLinearMap.sub_apply, hξ, sub_zero]
    rw [h4] at h3
    have h5 := (A₀ ⟨x, hx⟩ - A x).le_opNorm w
    rw [h2, dist_comm, dist_eq_norm] at h1
    nlinarith
  have : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) i x ξ = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) i x 0 := by
    rw [(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) i x).map_zero]
    exact hw0
  exact hinj x this

end Trivialisation

section Push
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
variable {H' : Type*} [TopologicalSpace H']
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] (I : ModelWithCorners ℝ E' H')
  [I.Boundaryless] [IsManifold I ∞ N]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

include I in
/-- The inverse function theorem for a map from a manifold to a vector space. -/
lemma exists_smooth_section {f : N → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) {w : N}
    (hb : Bijective (mfderiv I 𝓘(ℝ, F) f w)) :
    ∃ s : F → N, ContMDiffAt 𝓘(ℝ, F) I ∞ s (f w) ∧ s (f w) = w ∧ ∀ᶠ z in 𝓝 (f w), f (s z) = z := by
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  have hw := mem_extChartAt_source (I := I) w
  have hmd : MDifferentiableAt I 𝓘(ℝ, F) f w := hf.contMDiffAt.mdifferentiableAt (by simp)
  set k : E' → F := f ∘ (extChartAt I w).symm with hk
  have hks : ContDiffAt ℝ ∞ k (extChartAt I w w) := contDiffAt_comp_chart_symm I hw hf.contMDiffAt
  have hkb : Bijective (fderiv ℝ k (extChartAt I w w)) :=
    ⟨(mfderiv_injective_iff_chart I hw hmd).mp hb.1, (mfderiv_surjective_iff_chart I hw hmd).mp hb.2⟩
  let D : E' ≃L[ℝ] F := (LinearEquiv.ofBijective
    (fderiv ℝ k (extChartAt I w w) : E' →ₗ[ℝ] F) hkb).toContinuousLinearEquiv
  have hD : HasFDerivAt k (D : E' →L[ℝ] F) (extChartAt I w w) := by
    have h1 := (hks.differentiableAt (by simp)).hasFDerivAt
    have h2 : (D : E' →L[ℝ] F) = fderiv ℝ k (extChartAt I w w) := by ext v; rfl
    rwa [h2]
  have hkw : k (extChartAt I w w) = f w := by
    show f ((extChartAt I w).symm (extChartAt I w w)) = f w
    rw [(extChartAt I w).left_inv hw]
  let ℓ : F → E' := hks.localInverse hD (by simp)
  have hℓs : ContDiffAt ℝ ∞ ℓ (f w) := by
    have := hks.to_localInverse hD (by simp)
    rwa [hkw] at this
  have hℓw : ℓ (f w) = extChartAt I w w := by
    have := hks.localInverse_apply_image hD (by simp)
    rwa [hkw] at this
  have hℓr : ∀ᶠ z in 𝓝 (f w), k (ℓ z) = z := by
    have := (hks.hasStrictFDerivAt' hD (by simp)).eventually_right_inverse
    rwa [hkw] at this
  refine ⟨(extChartAt I w).symm ∘ ℓ, ?_, ?_, hℓr⟩
  · have h1 : ContMDiffAt 𝓘(ℝ, E') I ∞ (extChartAt I w).symm (ℓ (f w)) := by
      rw [hℓw]
      exact (contMDiffOn_extChartAt_symm (I := I) (n := ∞) w).contMDiffAt
        ((isOpen_extChartAt_target (I := I) w).mem_nhds ((extChartAt I w).map_source hw))
    exact h1.comp _ hℓs.contMDiffAt
  · show (extChartAt I w).symm (ℓ (f w)) = w
    rw [hℓw, (extChartAt I w).left_inv hw]

include I in
/-- A smooth function with compact sublevel set can be transported by an open embedding. -/
lemma exists_push {f : N → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) {U : Set N} (hU : IsOpen U)
    (hinj : InjOn f U) (hb : ∀ w ∈ U, Bijective (mfderiv I 𝓘(ℝ, F) f w)) {G : N → ℝ}
    (hG : ContMDiff I 𝓘(ℝ, ℝ) ∞ G) (hK : IsCompact {w | G w ≤ 0}) (hKU : {w | G w ≤ 0} ⊆ U) :
    ∃ g : F → ℝ, ContDiff ℝ ∞ g ∧ {z | g z ≤ 0} = f '' {w | G w ≤ 0} ∧
      ∀ w, G w ≤ 0 → ∀ᶠ w' in 𝓝 w, g (f w') = G w' := by
  classical
  have hfc : Continuous f := hf.continuous
  -- images of open subsets of U are open
  have hopen : IsOpen (f '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨s, hs, hsw, hsr⟩ := exists_smooth_section I hf (hb w hw)
    have h1 : ∀ᶠ z in 𝓝 (f w), s z ∈ U := by
      have h2 : ContinuousAt s (f w) := hs.continuousAt
      exact h2.eventually_mem (by rw [hsw]; exact hU.mem_nhds hw)
    filter_upwards [h1, hsr] with z hz1 hz2
    exact ⟨s z, hz1, hz2⟩
  rcases isEmpty_or_nonempty N with hN | hN
  · refine ⟨fun _ => 1, contDiff_const, ?_, fun w => (hN.false w).elim⟩
    ext z
    constructor
    · intro hz
      have : (1 : ℝ) ≤ 0 := hz
      linarith
    · rintro ⟨w, -, -⟩
      exact (hN.false w).elim
  let σ : F → N := invFunOn f U
  have hσ : ∀ w ∈ U, σ (f w) = w := fun w hw => hinj.leftInvOn_invFunOn hw
  have hGσ : ∀ z ∈ f '' U, ContDiffAt ℝ ∞ (G ∘ σ) z := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨s, hs, hsw, hsr⟩ := exists_smooth_section I hf (hb w hw)
    have h1 : ∀ᶠ z in 𝓝 (f w), s z ∈ U := by
      have h2 : ContinuousAt s (f w) := hs.continuousAt
      exact h2.eventually_mem (by rw [hsw]; exact hU.mem_nhds hw)
    have h3 : ContDiffAt ℝ ∞ (G ∘ s) (f w) :=
      ((hG.contMDiffAt (x := s (f w))).comp _ hs).contDiffAt
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [h1, hsr] with z hz1 hz2
    show G (σ z) = G (s z)
    rw [← hσ (s z) hz1, hz2]
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between (hK.image hfc) hopen (image_mono hKU)
  obtain ⟨ζ, hζ1, hζ0, hζ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    𝓘(ℝ, F) (hK.image hfc).isClosed hKK'
  have hζs : ContDiff ℝ ∞ ζ := ζ.contMDiff.contDiff
  refine ⟨fun z => ζ z * (G ∘ σ) z + (1 - ζ z), ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ f '' U
    · exact (hζs.contDiffAt.mul (hGσ z hz)).add (contDiffAt_const.sub hζs.contDiffAt)
    · have hzK : z ∉ K' := fun h => hz (hK'U h)
      refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds hzK] with y hy
      rw [hζ0 y hy]; ring
  · ext z
    constructor
    · intro hz
      have hz' : ζ z * (G ∘ σ) z + (1 - ζ z) ≤ 0 := hz
      have hzK : z ∈ K' := by
        by_contra h
        rw [hζ0 z h] at hz'
        linarith
      obtain ⟨w, hw, rfl⟩ := hK'U hzK
      refine ⟨w, ?_, rfl⟩
      show G w ≤ 0
      by_contra hlt
      push Not at hlt
      have h1 : (G ∘ σ) (f w) = G w := congrArg G (hσ w hw)
      rw [h1] at hz'
      have h2 := (hζ (f w)).1
      have h3 := (hζ (f w)).2
      rcases h2.eq_or_lt with h4 | h4
      · rw [← h4] at hz'; linarith
      · have := mul_pos h4 hlt
        linarith
    · rintro ⟨w, hw, rfl⟩
      have h1 : (G ∘ σ) (f w) = G w := congrArg G (hσ w (hKU hw))
      have h2 : ζ (f w) = 1 := hζ1.self_of_nhdsSet _ (mem_image_of_mem f hw)
      show ζ (f w) * (G ∘ σ) (f w) + (1 - ζ (f w)) ≤ 0
      rw [h1, h2]
      have : G w ≤ 0 := hw
      linarith
  · intro w hw
    have h1 : ∀ᶠ z in 𝓝 (f w), ζ z = 1 :=
      hζ1.filter_mono (nhds_le_nhdsSet (mem_image_of_mem f hw))
    filter_upwards [hfc.continuousAt.eventually h1, hU.mem_nhds (hKU hw)] with w' h2 h3
    have h4 : (G ∘ σ) (f w') = G w' := congrArg G (hσ w' h3)
    rw [h4, h2]
    ring

end Push

section Hessian
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
variable {H' : Type*} [TopologicalSpace H']
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] (I : ModelWithCorners ℝ E' H')
  [I.Boundaryless] [IsManifold I ∞ N]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

include I in
/-- A function which is a nondegenerate quadratic form in local coordinates has a nondegenerate
Hessian. -/
lemma nondegenerate_of_quadratic {F : N → ℝ} {z : N} {Ψ : N → W}
    (hΨ : ContMDiffAt I 𝓘(ℝ, W) ∞ Ψ z) (hΨz : Ψ z = 0)
    (hb : Bijective (mfderiv I 𝓘(ℝ, W) Ψ z)) (B : W →L[ℝ] W →L[ℝ] ℝ)
    (hB : ∀ a, (∀ b, B a b + B b a = 0) → a = 0) (c : ℝ)
    (hF : ∀ᶠ w in 𝓝 z, F w = c + B (Ψ w) (Ψ w)) :
    S_mo_238034.hasNondegenerateHessian I F z := by
  have hz := mem_extChartAt_source (I := I) z
  have hmd : MDifferentiableAt I 𝓘(ℝ, W) Ψ z := hΨ.mdifferentiableAt (by simp)
  show Injective (fderiv ℝ (fderiv ℝ (F ∘ (extChartAt I z).symm)) (extChartAt I z z))
  set y₀ := extChartAt I z z with hy₀
  set k : E' → W := Ψ ∘ (extChartAt I z).symm with hk
  have hks : ContDiffAt ℝ ∞ k y₀ := contDiffAt_comp_chart_symm I hz hΨ
  have hki : Injective (fderiv ℝ k y₀) := (mfderiv_injective_iff_chart I hz hmd).mp hb.1
  have hkj : Surjective (fderiv ℝ k y₀) := (mfderiv_surjective_iff_chart I hz hmd).mp hb.2
  have hk0 : k y₀ = 0 := by
    show Ψ ((extChartAt I z).symm (extChartAt I z z)) = 0
    rw [(extChartAt I z).left_inv hz, hΨz]
  let B' : W →L[ℝ] W →L[ℝ] ℝ := B + B.flip
  have hFk : (F ∘ (extChartAt I z).symm) =ᶠ[𝓝 y₀] fun y => c + B (k y) (k y) := by
    have h1 : ContinuousAt (extChartAt I z).symm y₀ := continuousAt_extChartAt_symm z
    have h2 : (extChartAt I z).symm y₀ = z := (extChartAt I z).left_inv hz
    have h3 := h1.eventually (by rw [h2]; exact hF)
    filter_upwards [h3] with y hy
    exact hy
  have hd1 : fderiv ℝ (F ∘ (extChartAt I z).symm) =ᶠ[𝓝 y₀]
      fun y => (B' (k y)).comp (fderiv ℝ k y) := by
    have h1 : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℝ k y := by
      have := (hks.of_le (m := 1) (by simp)).eventually (by simp)
      filter_upwards [this] with y hy
      exact hy.differentiableAt (by simp)
    filter_upwards [hFk.eventuallyEq_nhds, h1] with y hy1 hy2
    rw [hy1.fderiv_eq]
    have h3 : HasFDerivAt k (fderiv ℝ k y) y := hy2.hasFDerivAt
    have h4 : HasFDerivAt (fun y => B (k y)) (B.comp (fderiv ℝ k y)) y :=
      B.hasFDerivAt.comp y h3
    have h5 := (h4.clm_apply h3).const_add c
    rw [h5.fderiv]
    ext v
    simp [B', add_comm]
  have hd2 : HasFDerivAt (fderiv ℝ k) (fderiv ℝ (fderiv ℝ k) y₀) y₀ :=
    ((hks.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt k (fderiv ℝ k y₀) y₀ := (hks.differentiableAt (by simp)).hasFDerivAt
  have h4 : HasFDerivAt (fun y => B' (k y)) (B'.comp (fderiv ℝ k y₀)) y₀ :=
    B'.hasFDerivAt.comp y₀ h3
  have h5 := h4.clm_comp hd2
  rw [hd1.fderiv_eq, h5.fderiv]
  have key : ∀ v w, ((ContinuousLinearMap.compL ℝ E' W ℝ (B' (k y₀))).comp
        (fderiv ℝ (fderiv ℝ k) y₀) +
      ((ContinuousLinearMap.compL ℝ E' W ℝ).flip (fderiv ℝ k y₀)).comp
        (B'.comp (fderiv ℝ k y₀))) v w = B' (fderiv ℝ k y₀ v) (fderiv ℝ k y₀ w) := by
    intro v w
    simp [hk0]
  intro v v' hvv
  have h6 : fderiv ℝ k y₀ (v - v') = 0 := by
    apply hB
    intro b
    obtain ⟨w, rfl⟩ := hkj b
    have h7 := congrArg (fun T : E' →L[ℝ] ℝ => T w) hvv
    have h8 : B' (fderiv ℝ k y₀ v) (fderiv ℝ k y₀ w) = B' (fderiv ℝ k y₀ v') (fderiv ℝ k y₀ w) := by
      rw [← key, ← key]
      exact h7
    have h9 : B' (fderiv ℝ k y₀ (v - v')) (fderiv ℝ k y₀ w) = 0 := by
      rw [map_sub, map_sub, ContinuousLinearMap.sub_apply, h8, sub_self]
    simpa [B'] using h9
  have h7 : v - v' = 0 := hki (by rw [h6, map_zero])
  exact sub_eq_zero.mp h7

end Hessian

section Glue

/-- A smooth cut-off primitive: zero on the left, a translation on the right. -/
lemma exists_theta : ∃ (Θ : ℝ → ℝ) (c : ℝ), ContDiff ℝ ∞ Θ ∧
    (∀ s, 0 ≤ deriv Θ s ∧ deriv Θ s ≤ 1) ∧ (∀ s ≤ 0, Θ s = 0) ∧ ∀ s, 1 ≤ s → Θ s = s + c := by
  let Θ : ℝ → ℝ := fun s => ∫ x in (0 : ℝ)..s, Real.smoothTransition x
  have hc : Continuous Real.smoothTransition := Real.smoothTransition.continuous
  have hd : ∀ s, HasDerivAt Θ (Real.smoothTransition s) s := fun s =>
    (hc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hd' : deriv Θ = Real.smoothTransition := funext fun s => (hd s).deriv
  refine ⟨Θ, Θ 1 - 1, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_infty_iff_deriv]
    refine ⟨fun s => (hd s).differentiableAt, ?_⟩
    rw [hd']
    exact Real.smoothTransition.contDiff
  · intro s
    rw [hd']
    exact ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  · intro s hs
    show ∫ x in (0 : ℝ)..s, Real.smoothTransition x = 0
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx
      rw [uIcc_of_ge hs] at hx
      exact Real.smoothTransition.zero_of_nonpos hx.2
  · intro s hs
    have h1 : Θ s - Θ 1 = ∫ x in (1 : ℝ)..s, Real.smoothTransition x :=
      intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)
    have h2 : ∫ x in (1 : ℝ)..s, Real.smoothTransition x = s - 1 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
      · simp
      · intro x hx
        rw [uIcc_of_le hs] at hx
        exact Real.smoothTransition.one_of_one_le hx.1
    linarith

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

lemma eventually_pos_along {f : E' → ℝ} {L : E' →L[ℝ] ℝ} {y X : E'} (hf : HasFDerivAt f L y)
    (hy : f y = 0) (hX : 0 < L X) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f (y + t • X) := by
  have h1 := (hf.hasLineDerivAt X).tendsto_slope_zero_right
  have h2 := h1.eventually (lt_mem_nhds hX)
  filter_upwards [h2, self_mem_nhdsWithin] with t ht ht0
  rw [hy, sub_zero, smul_eq_mul] at ht
  have h3 : (0 : ℝ) < t := ht0
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr h3)).mp ht

/-- Two functions with the same zero set and signs have a common increasing direction. -/
lemma common_direction {f h : E' → ℝ} {L L' : E' →L[ℝ] ℝ} {y : E'} (hf : HasFDerivAt f L y)
    (hh : HasFDerivAt h L' y) (hfy : f y = 0) (hhy : h y = 0) (hL : L ≠ 0) (hL' : L' ≠ 0)
    (hs : ∀ᶠ w in 𝓝 y, (f w ≤ 0 ↔ h w ≤ 0)) : ∃ X, 0 < L X ∧ 0 < L' X := by
  have hex : ∀ T : E' →L[ℝ] ℝ, T ≠ 0 → ∃ X, 0 < T X := by
    intro T hT
    obtain ⟨v, hv⟩ : ∃ v, T v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hT (by ext v; simpa using hcon v)
    rcases lt_or_gt_of_ne hv with h1 | h1
    · exact ⟨-v, by rw [map_neg]; linarith⟩
    · exact ⟨v, h1⟩
  have key : ∀ (f h : E' → ℝ) (L L' : E' →L[ℝ] ℝ), HasFDerivAt f L y → HasFDerivAt h L' y →
      f y = 0 → h y = 0 → (∀ᶠ w in 𝓝 y, (f w ≤ 0 ↔ h w ≤ 0)) → ∀ X, 0 < L X → 0 ≤ L' X := by
    intro f h L L' hf hh hfy hhy hs X hX
    by_contra hlt
    push Not at hlt
    have h1 := eventually_pos_along hf hfy hX
    have h2 := eventually_pos_along (f := fun w => -h w) (X := X) hh.neg (by simp [hhy])
      (by rw [ContinuousLinearMap.neg_apply]; linarith)
    have h3 : Tendsto (fun t : ℝ => y + t • X) (𝓝[>] 0) (𝓝 y) := by
      have h4 : ContinuousAt (fun t : ℝ => y + t • X) 0 := by fun_prop
      have h5 := h4.tendsto
      simp only [zero_smul, add_zero] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht1, ht2, ht3⟩ := (h1.and (h2.and (h3.eventually hs))).exists
    have := ht3.mpr (by linarith)
    linarith
  obtain ⟨X₁, h1⟩ := hex L hL
  obtain ⟨X₂, h2⟩ := hex L' hL'
  have h3 := key f h L L' hf hh hfy hhy hs X₁ h1
  have h4 := key h f L' L hh hf hhy hfy (hs.mono fun w hw => hw.symm) X₂ h2
  refine ⟨X₁ + X₂, ?_, ?_⟩
  · rw [map_add]; linarith
  · rw [map_add]; linarith

variable {H' : Type*} [TopologicalSpace H']
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] (I : ModelWithCorners ℝ E' H')
  [I.Boundaryless] [IsManifold I ∞ N]

include I in
lemma eventually_regular {f h : N → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) {z : N} (hfz : f z = 0) (hhz : h z = 0)
    (hdf : mfderiv I 𝓘(ℝ, ℝ) f z ≠ 0) (hdh : mfderiv I 𝓘(ℝ, ℝ) h z ≠ 0)
    (hs : ∀ᶠ w in 𝓝 z, (f w ≤ 0 ↔ h w ≤ 0)) :
    ∀ᶠ w in 𝓝 z, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b →
      mfderiv I 𝓘(ℝ, ℝ) (fun x => a * f x + b * h x) w ≠ 0 := by
  have hz := mem_extChartAt_source (I := I) z
  have hmf : ∀ w, MDifferentiableAt I 𝓘(ℝ, ℝ) f w := fun w =>
    hf.contMDiffAt.mdifferentiableAt (by simp)
  have hmh : ∀ w, MDifferentiableAt I 𝓘(ℝ, ℝ) h w := fun w =>
    hh.contMDiffAt.mdifferentiableAt (by simp)
  set y₀ := extChartAt I z z with hy₀
  set f' : E' → ℝ := f ∘ (extChartAt I z).symm with hf'
  set h' : E' → ℝ := h ∘ (extChartAt I z).symm with hh'
  have hfs : ContDiffAt ℝ ∞ f' y₀ := contDiffAt_comp_chart_symm I hz hf.contMDiffAt
  have hhs : ContDiffAt ℝ ∞ h' y₀ := contDiffAt_comp_chart_symm I hz hh.contMDiffAt
  have hback : (extChartAt I z).symm y₀ = z := (extChartAt I z).left_inv hz
  obtain ⟨X, hX1, hX2⟩ := common_direction (hfs.differentiableAt (by simp)).hasFDerivAt
    (hhs.differentiableAt (by simp)).hasFDerivAt
    (show f ((extChartAt I z).symm y₀) = 0 by rw [hback, hfz])
    (show h ((extChartAt I z).symm y₀) = 0 by rw [hback, hhz])
    (fun h0 => hdf ((mfderiv_eq_zero_iff_extChart I hz (hmf z)).mpr h0))
    (fun h0 => hdh ((mfderiv_eq_zero_iff_extChart I hz (hmh z)).mpr h0)) (by
      have h1 : ContinuousAt (extChartAt I z).symm y₀ := continuousAt_extChartAt_symm z
      have h3 := h1.eventually (by rw [hback]; exact hs)
      filter_upwards [h3] with y hy
      exact hy)
  have h1 : ∀ᶠ y in 𝓝 y₀, 0 < fderiv ℝ f' y X := by
    have h2 : ContinuousAt (fun y => fderiv ℝ f' y X) y₀ :=
      ((hfs.fderiv_right (m := ∞) (by simp)).continuousAt).clm_apply continuousAt_const
    exact h2.eventually (lt_mem_nhds hX1)
  have h2 : ∀ᶠ y in 𝓝 y₀, 0 < fderiv ℝ h' y X := by
    have h2 : ContinuousAt (fun y => fderiv ℝ h' y X) y₀ :=
      ((hhs.fderiv_right (m := ∞) (by simp)).continuousAt).clm_apply continuousAt_const
    exact h2.eventually (lt_mem_nhds hX2)
  have h3 : ContinuousAt (extChartAt I z) z := continuousAt_extChartAt z
  filter_upwards [h3.eventually h1, h3.eventually h2, extChartAt_source_mem_nhds (I := I) z]
    with w hw1 hw2 hw3
  intro a b ha hb hab h0
  have hm : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x => a * f x + b * h x) w := by
    have h4 : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => a * f x + b * h x) :=
      (contMDiff_const.mul hf).add (contMDiff_const.mul hh)
    exact h4.contMDiffAt.mdifferentiableAt (by simp)
  have h5 := (mfderiv_eq_zero_iff_extChart I hw3 hm).mp h0
  have h6 : HasFDerivAt ((fun x => a * f x + b * h x) ∘ (extChartAt I z).symm)
      (a • fderiv ℝ f' (extChartAt I z w) + b • fderiv ℝ h' (extChartAt I z w))
      (extChartAt I z w) := by
    have h7 : HasFDerivAt f' (fderiv ℝ f' (extChartAt I z w)) (extChartAt I z w) :=
      (mdiffAt_comp_chart_symm I hw3 (hmf w)).hasFDerivAt
    have h8 : HasFDerivAt h' (fderiv ℝ h' (extChartAt I z w)) (extChartAt I z w) :=
      (mdiffAt_comp_chart_symm I hw3 (hmh w)).hasFDerivAt
    exact (h7.const_mul a).add (h8.const_mul b)
  rw [h6.fderiv] at h5
  have h9 := congrArg (fun T : E' →L[ℝ] ℝ => T X) h5
  have h10 : a * fderiv ℝ f' (extChartAt I z w) X + b * fderiv ℝ h' (extChartAt I z w) X = 0 := h9
  rcases ha.eq_or_lt with h11 | h11
  · rw [← h11] at h10 hab
    have := mul_pos (by linarith : 0 < b) hw2
    linarith
  · have := mul_pos h11 hw1
    have := mul_nonneg hb hw2.le
    linarith

end Glue

section GlueTheorem
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
variable {H' : Type*} [TopologicalSpace H']
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] (I : ModelWithCorners ℝ E' H')
  [I.Boundaryless] [IsManifold I ∞ N]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

include I in
lemma mfderiv_eq_zero_of_localMax {f : N → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {z : N}
    (hz : ∀ᶠ w in 𝓝 z, f w ≤ f z) : mfderiv I 𝓘(ℝ, ℝ) f z = 0 := by
  have hs := mem_extChartAt_source (I := I) z
  rw [mfderiv_eq_zero_iff_extChart I hs (hf.contMDiffAt.mdifferentiableAt (by simp))]
  apply IsLocalMax.fderiv_eq_zero
  have h1 : ContinuousAt (extChartAt I z).symm (extChartAt I z z) := continuousAt_extChartAt_symm z
  have h2 : (extChartAt I z).symm (extChartAt I z z) = z := (extChartAt I z).left_inv hs
  have h3 := h1.eventually (by rw [h2]; exact hz)
  filter_upwards [h3] with y hy
  show f ((extChartAt I z).symm y) ≤ f ((extChartAt I z).symm (extChartAt I z z))
  rw [h2]
  exact hy

include I in
/-- The squared norm of a submersion is critical only where the map vanishes. -/
lemma eq_zero_of_mfderiv_norm_sq {Ψ : N → W} (hΨ : ContMDiff I 𝓘(ℝ, W) ∞ Ψ) {z : N}
    (hb : Surjective (mfderiv I 𝓘(ℝ, W) Ψ z))
    (h0 : mfderiv I 𝓘(ℝ, ℝ) (fun w => ‖Ψ w‖ ^ 2 - 1) z = 0) : Ψ z = 0 := by
  have hs := mem_extChartAt_source (I := I) z
  have hm : MDifferentiableAt I 𝓘(ℝ, W) Ψ z := hΨ.contMDiffAt.mdifferentiableAt (by simp)
  have hm' : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun w => ‖Ψ w‖ ^ 2 - 1) z := by
    have h1 : ContDiff ℝ ∞ (fun a : W => ‖a‖ ^ 2 - 1) := (contDiff_norm_sq ℝ).sub contDiff_const
    exact (h1.contMDiff.comp hΨ).contMDiffAt.mdifferentiableAt (by simp)
  have h1 := (mfderiv_eq_zero_iff_extChart I hs hm').mp h0
  have h2 := (mfderiv_surjective_iff_chart I hs hm).mp hb
  set y₀ := extChartAt I z z with hy₀
  set k : E' → W := Ψ ∘ (extChartAt I z).symm with hk
  have hback : (extChartAt I z).symm y₀ = z := (extChartAt I z).left_inv hs
  have h3 : HasFDerivAt k (fderiv ℝ k y₀) y₀ := (mdiffAt_comp_chart_symm I hs hm).hasFDerivAt
  have h4 : HasFDerivAt (fun y => ‖k y‖ ^ 2 - 1)
      ((2 • innerSL ℝ (k y₀)).comp (fderiv ℝ k y₀)) y₀ :=
    HasFDerivAt.comp y₀ (((hasStrictFDerivAt_norm_sq (k y₀)).hasFDerivAt).sub_const 1) h3
  have h5 : fderiv ℝ ((fun w => ‖Ψ w‖ ^ 2 - 1) ∘ (extChartAt I z).symm) y₀ =
      (2 • innerSL ℝ (k y₀)).comp (fderiv ℝ k y₀) := h4.fderiv
  rw [h5] at h1
  obtain ⟨v, hv⟩ := h2 (k y₀)
  have h6 := congrArg (fun T : E' →L[ℝ] ℝ => T v) h1
  have h7 : (2 • innerSL ℝ (k y₀)) (fderiv ℝ k y₀ v) = 0 := h6
  rw [hv, two_smul, ContinuousLinearMap.add_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq] at h7
  have h8 : ‖k y₀‖ ^ 2 = 0 := by linarith
  have h9 : k y₀ = 0 := norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp h8)
  have h10 : Ψ ((extChartAt I z).symm y₀) = 0 := h9
  rwa [hback] at h10
include I in
/-- A function can be modified inside a compact sublevel set, on which another function gives
the structure of a ball, so that only one critical point remains there. -/
theorem exists_glue {f : N → ℝ} {Ψ : N → W} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hΨ : ContMDiff I 𝓘(ℝ, W) ∞ Ψ) (hK : IsCompact {z | f z ≤ 0})
    (hreg : ∀ z, f z = 0 → mfderiv I 𝓘(ℝ, ℝ) f z ≠ 0)
    (hΨs : ∀ z, f z ≤ 0 → ∀ᶠ w in 𝓝 z, (‖Ψ w‖ ≤ 1 ↔ f w ≤ 0))
    (hΨb : ∀ z, f z ≤ 0 → Bijective (mfderiv I 𝓘(ℝ, W) Ψ z)) :
    ∃ F : N → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧ (∀ z, 0 ≤ f z → F z = f z) ∧
      ∀ z, f z ≤ 0 → mfderiv I 𝓘(ℝ, ℝ) F z = 0 →
        Ψ z = 0 ∧ S_mo_238034.hasNondegenerateHessian I F z := by
  classical
  obtain ⟨Θ, c₀, hΘ, hΘd, hΘ0, hΘ1⟩ := exists_theta
  set h : N → ℝ := fun w => ‖Ψ w‖ ^ 2 - 1 with hh
  have hhs : ContMDiff I 𝓘(ℝ, ℝ) ∞ h := by
    have h1 : ContDiff ℝ ∞ (fun a : W => ‖a‖ ^ 2 - 1) := (contDiff_norm_sq ℝ).sub contDiff_const
    exact h1.contMDiff.comp hΨ
  have hh1 : ∀ w, -1 ≤ h w := fun w => by
    have := sq_nonneg ‖Ψ w‖
    show -1 ≤ ‖Ψ w‖ ^ 2 - 1
    linarith
  have hhle : ∀ w, h w ≤ 0 ↔ ‖Ψ w‖ ≤ 1 := fun w => by
    show ‖Ψ w‖ ^ 2 - 1 ≤ 0 ↔ _
    constructor
    · intro h1
      nlinarith [norm_nonneg (Ψ w)]
    · intro h1
      nlinarith [norm_nonneg (Ψ w)]
  have hhW : ∀ w, f w ≤ 0 → h w ≤ 0 := fun w hw =>
    (hhle w).mpr ((hΨs w hw).self_of_nhds.mpr hw)
  have hhb : ∀ z, f z = 0 → h z = 0 := by
    intro z hz
    refine le_antisymm (hhW z hz.le) ?_
    by_contra hlt
    push Not at hlt
    apply hreg z hz
    apply mfderiv_eq_zero_of_localMax I hf
    filter_upwards [hhs.continuous.continuousAt.eventually (gt_mem_nhds hlt), hΨs z hz.le]
      with w hw1 hw2
    rw [hz]
    exact hw2.mp ((hhle w).mp hw1.le)
  have hhd : ∀ z, f z = 0 → mfderiv I 𝓘(ℝ, ℝ) h z ≠ 0 := by
    intro z hz h0
    have h1 := eq_zero_of_mfderiv_norm_sq I hΨ (hΨb z hz.le).2 h0
    have h3 : ‖Ψ z‖ ^ 2 - 1 = 0 := hhb z hz
    rw [h1, norm_zero] at h3
    norm_num at h3
  -- the good region
  let D : Set N := {w | ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b →
      mfderiv I 𝓘(ℝ, ℝ) (fun x => a * f x + b * h x) w ≠ 0}
  have hDb : ∀ z, f z = 0 → z ∈ interior D := by
    intro z hz
    rw [mem_interior_iff_mem_nhds]
    refine eventually_regular I hf hhs hz (hhb z hz) (hreg z hz) (hhd z hz) ?_
    filter_upwards [hΨs z hz.le] with w hw
    rw [hhle, hw]
  obtain ⟨δ, hδ, hδf⟩ : ∃ δ > 0, ∀ z, f z ≤ 0 → z ∉ interior D → f z ≤ -δ := by
    have hK1 : IsCompact ({z | f z ≤ 0} ∩ (interior D)ᶜ) := hK.inter_right isOpen_interior.isClosed_compl
    rcases ({z | f z ≤ 0} ∩ (interior D)ᶜ).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun z h1 h2 => ?_⟩
      have : z ∈ ({z | f z ≤ 0} ∩ (interior D)ᶜ) := ⟨h1, h2⟩
      rw [he] at this
      exact this.elim
    · obtain ⟨z₀, hz₀, hmax⟩ := hK1.exists_isMaxOn hne hf.continuous.continuousOn
      have h1 : f z₀ ≤ 0 := hz₀.1
      have h2 : f z₀ ≠ 0 := fun h3 => hz₀.2 (hDb z₀ h3)
      refine ⟨-f z₀, by
        have := lt_of_le_of_ne h1 h2
        linarith, fun z h3 h4 => ?_⟩
      have := hmax (show z ∈ {z | f z ≤ 0} ∩ (interior D)ᶜ from ⟨h3, h4⟩)
      have h5 : f z ≤ f z₀ := this
      linarith
  -- the modified function
  let S : N → ℝ := fun w => (δ / 4 * h w - δ / 4 - f w) / (δ / 4)
  have hSs : ContMDiff I 𝓘(ℝ, ℝ) ∞ S := by
    have h1 : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun w => (δ / 4 * h w - δ / 4 - f w) * (δ / 4)⁻¹) :=
      (((contMDiff_const.mul hhs).sub contMDiff_const).sub hf).mul contMDiff_const
    exact h1
  let G : N → ℝ := fun w => f w + δ / 4 * Θ (S w)
  have hGs : ContMDiff I 𝓘(ℝ, ℝ) ∞ G :=
    hf.add (contMDiff_const.mul (hΘ.contMDiff.comp hSs))
  have hG0 : ∀ w, f w ≤ 0 → -(δ / 4) ≤ f w → G w = f w := by
    intro w h1 h2
    have h3 : S w ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
      have := hhW w h1
      nlinarith
    show f w + δ / 4 * Θ (S w) = f w
    rw [hΘ0 _ h3]; ring
  let F : N → ℝ := fun w => if f w ≤ 0 then G w else f w
  have hFf : ∀ w, -(δ / 4) ≤ f w → F w = f w := by
    intro w hw
    by_cases h1 : f w ≤ 0
    · show (if f w ≤ 0 then G w else f w) = f w
      rw [if_pos h1, hG0 w h1 hw]
    · show (if f w ≤ 0 then G w else f w) = f w
      rw [if_neg h1]
  have hFf' : ∀ z, 0 ≤ f z → F =ᶠ[𝓝 z] f := by
    intro z hz
    filter_upwards [hf.continuous.continuousAt.eventually
      (lt_mem_nhds (show -(δ / 4) < f z by linarith))] with w hw
    exact hFf w hw.le
  have hFG : ∀ z, f z < 0 → F =ᶠ[𝓝 z] G := by
    intro z hz
    filter_upwards [hf.continuous.continuousAt.eventually (gt_mem_nhds hz)] with w hw
    show (if f w ≤ 0 then G w else f w) = G w
    rw [if_pos hw.le]
  refine ⟨F, ?_, fun z hz => (hFf' z hz).self_of_nhds, ?_⟩
  · intro z
    rcases lt_or_ge (f z) 0 with h1 | h1
    · exact hGs.contMDiffAt.congr_of_eventuallyEq (hFG z h1)
    · exact hf.contMDiffAt.congr_of_eventuallyEq (hFf' z h1)
  · intro z hz hcrit
    rcases hz.eq_or_lt with h0 | hneg
    · rw [(hFf' z h0.ge).mfderiv_eq] at hcrit
      exact absurd hcrit (hreg z h0)
    · by_cases hzD : z ∈ interior D
      · -- in the good region there are no critical points
        exfalso
        have hzD' : z ∈ D := interior_subset hzD
        have ha := (hΘd (S z)).1
        have ha' := (hΘd (S z)).2
        refine hzD' (1 - deriv Θ (S z)) (δ / 4 * deriv Θ (S z)) (by linarith) (by positivity) ?_ ?_
        · rcases ha.eq_or_lt with h1 | h1
          · rw [← h1]; norm_num
          · have : 0 < δ / 4 * deriv Θ (S z) := by positivity
            linarith
        · have hzs := mem_extChartAt_source (I := I) z
          have hm : MDifferentiableAt I 𝓘(ℝ, ℝ)
              (fun x => (1 - deriv Θ (S z)) * f x + (δ / 4 * deriv Θ (S z)) * h x) z := by
            have h4 : ContMDiff I 𝓘(ℝ, ℝ) ∞
                (fun x => (1 - deriv Θ (S z)) * f x + (δ / 4 * deriv Θ (S z)) * h x) :=
              (contMDiff_const.mul hf).add (contMDiff_const.mul hhs)
            exact h4.contMDiffAt.mdifferentiableAt (by simp)
          rw [mfderiv_eq_zero_iff_extChart I hzs hm]
          have hcrit' : mfderiv I 𝓘(ℝ, ℝ) G z = 0 := by
            rw [← (hFG z hneg).mfderiv_eq]
            exact hcrit
          have hcrit₂ := (mfderiv_eq_zero_iff_extChart I hzs
            (hGs.contMDiffAt.mdifferentiableAt (by simp))).mp hcrit'
          rw [← hcrit₂]
          set y₀ := extChartAt I z z with hy₀
          have hfd : HasFDerivAt (f ∘ (extChartAt I z).symm)
              (fderiv ℝ (f ∘ (extChartAt I z).symm) y₀) y₀ :=
            (mdiffAt_comp_chart_symm I hzs (hf.contMDiffAt.mdifferentiableAt (by simp))).hasFDerivAt
          have hhd' : HasFDerivAt (h ∘ (extChartAt I z).symm)
              (fderiv ℝ (h ∘ (extChartAt I z).symm) y₀) y₀ :=
            (mdiffAt_comp_chart_symm I hzs (hhs.contMDiffAt.mdifferentiableAt (by simp))).hasFDerivAt
          have hback : (extChartAt I z).symm y₀ = z := (extChartAt I z).left_inv hzs
          have hSd := (((hhd'.const_mul (δ / 4)).sub_const (δ / 4)).sub hfd).mul_const (δ / 4)⁻¹
          have hΘ' : HasDerivAt Θ (deriv Θ (S z)) (S ((extChartAt I z).symm y₀)) := by
            rw [hback]
            exact (hΘ.differentiable (by simp) _).hasDerivAt
          have hcomp := hΘ'.comp_hasFDerivAt y₀ (f := S ∘ (extChartAt I z).symm) hSd
          have hGd := hfd.add (hcomp.const_mul (δ / 4))
          have hL := (hfd.const_mul (1 - deriv Θ (S z))).add
            (hhd'.const_mul (δ / 4 * deriv Θ (S z)))
          have e1 : fderiv ℝ (G ∘ (extChartAt I z).symm) y₀ = _ := hGd.fderiv
          have e2 : fderiv ℝ ((fun x => (1 - deriv Θ (S z)) * f x +
            (δ / 4 * deriv Θ (S z)) * h x) ∘ (extChartAt I z).symm) y₀ = _ := hL.fderiv
          rw [e1, e2]
          ext v
          simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.sub_apply, smul_eq_mul]
          field_simp
          ring
      · -- deep inside the function is a multiple of the squared norm
        have hzδ := hδf z hz hzD
        have hS1 : 1 < S z := by
          show 1 < (δ / 4 * h z - δ / 4 - f z) / (δ / 4)
          rw [lt_div_iff₀ (by linarith)]
          have := hh1 z
          nlinarith
        have hFq : ∀ᶠ w in 𝓝 z, F w = (-(δ / 4) + δ / 4 * c₀ - δ / 4) + δ / 4 * ‖Ψ w‖ ^ 2 := by
          filter_upwards [hFG z hneg, hSs.continuous.continuousAt.eventually (lt_mem_nhds hS1)]
            with w h1 h2
          rw [h1]
          show f w + δ / 4 * Θ (S w) = _
          rw [hΘ1 _ h2.le]
          have h3 : δ / 4 * S w = δ / 4 * h w - δ / 4 - f w := by
            show δ / 4 * ((δ / 4 * h w - δ / 4 - f w) / (δ / 4)) = _
            field_simp
          have h4 : h w = ‖Ψ w‖ ^ 2 - 1 := rfl
          rw [mul_add, h3, h4]
          ring
        have hΨz : Ψ z = 0 := by
          have h1 : F =ᶠ[𝓝 z] fun w => (0 : ℝ) * f w + δ / 4 * h w + (δ / 4 * c₀ - δ / 4) := by
            filter_upwards [hFq] with w hw
            rw [hw]
            show _ = 0 * f w + δ / 4 * (‖Ψ w‖ ^ 2 - 1) + (δ / 4 * c₀ - δ / 4)
            ring
          have hmh : MDifferentiableAt I 𝓘(ℝ, ℝ) h z := hhs.contMDiffAt.mdifferentiableAt (by simp)
          have h3 : mfderiv I 𝓘(ℝ, ℝ) h z = 0 := by
            have hzs := mem_extChartAt_source (I := I) z
            rw [mfderiv_eq_zero_iff_extChart I hzs hmh]
            have hmF : MDifferentiableAt I 𝓘(ℝ, ℝ) F z :=
              (hGs.contMDiffAt.congr_of_eventuallyEq (hFG z hneg)).mdifferentiableAt (by simp)
            rw [mfderiv_eq_zero_iff_extChart I hzs hmF] at hcrit
            have hhd' : HasFDerivAt (h ∘ (extChartAt I z).symm)
                (fderiv ℝ (h ∘ (extChartAt I z).symm) (extChartAt I z z)) (extChartAt I z z) :=
              (mdiffAt_comp_chart_symm I hzs hmh).hasFDerivAt
            have hback : (extChartAt I z).symm (extChartAt I z z) = z :=
              (extChartAt I z).left_inv hzs
            have h4 : (F ∘ (extChartAt I z).symm) =ᶠ[𝓝 (extChartAt I z z)]
                fun y => δ / 4 * (h ∘ (extChartAt I z).symm) y + (δ / 4 * c₀ - δ / 4) := by
              have h5 : ContinuousAt (extChartAt I z).symm (extChartAt I z z) :=
                continuousAt_extChartAt_symm z
              have h6 := h5.eventually (by rw [hback]; exact h1)
              filter_upwards [h6] with y hy
              show F ((extChartAt I z).symm y) = _
              rw [hy]
              simp
            rw [h4.fderiv_eq, ((hhd'.const_mul (δ / 4)).add_const _).fderiv] at hcrit
            rcases smul_eq_zero.mp hcrit with h7 | h7
            · linarith
            · exact h7
          exact eq_zero_of_mfderiv_norm_sq I hΨ (hΨb z hz).2 h3
        refine ⟨hΨz, ?_⟩
        refine nondegenerate_of_quadratic I (Ψ := Ψ) hΨ.contMDiffAt hΨz (hΨb z hz)
          ((δ / 4) • innerSL ℝ) ?_ (-(δ / 4) + δ / 4 * c₀ - δ / 4) ?_
        · intro a hab
          have h1 := hab a
          have h1' : δ / 4 * inner ℝ a a + δ / 4 * inner ℝ a a = 0 := h1
          rw [real_inner_self_eq_norm_sq] at h1'
          have h2 : ‖a‖ ^ 2 = 0 := by
            have h3 : δ / 2 * ‖a‖ ^ 2 = 0 := by linarith
            rcases mul_eq_zero.mp h3 with h4 | h4
            · linarith
            · exact h4
          exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp h2)
        · filter_upwards [hFq] with w hw
          rw [hw]
          show _ = (-(δ / 4) + δ / 4 * c₀ - δ / 4) + δ / 4 * inner ℝ (Ψ w) (Ψ w)
          rw [real_inner_self_eq_norm_sq]

end GlueTheorem

section LocalInj
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
variable {H' : Type*} [TopologicalSpace H']
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] (I : ModelWithCorners ℝ E' H')
  [I.Boundaryless] [IsManifold I ∞ N]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

include I in
/-- Being a local diffeomorphism is an open condition. -/
lemma eventually_bijective {f : N → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) {w : N}
    (hb : Bijective (mfderiv I 𝓘(ℝ, F) f w)) :
    (∀ᶠ w' in 𝓝 w, Bijective (mfderiv I 𝓘(ℝ, F) f w')) ∧ ∃ u ∈ 𝓝 w, InjOn f u := by
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  have hw := mem_extChartAt_source (I := I) w
  have hmd : ∀ w, MDifferentiableAt I 𝓘(ℝ, F) f w := fun w =>
    hf.contMDiffAt.mdifferentiableAt (by simp)
  set k : E' → F := f ∘ (extChartAt I w).symm with hk
  have hks : ContDiffAt ℝ ∞ k (extChartAt I w w) := contDiffAt_comp_chart_symm I hw hf.contMDiffAt
  have hkb : Bijective (fderiv ℝ k (extChartAt I w w)) :=
    ⟨(mfderiv_injective_iff_chart I hw (hmd w)).mp hb.1,
      (mfderiv_surjective_iff_chart I hw (hmd w)).mp hb.2⟩
  let D : E' ≃L[ℝ] F := (LinearEquiv.ofBijective
    (fderiv ℝ k (extChartAt I w w) : E' →ₗ[ℝ] F) hkb).toContinuousLinearEquiv
  have hDe : (D : E' →L[ℝ] F) = fderiv ℝ k (extChartAt I w w) := by ext v; rfl
  have hD : HasFDerivAt k (D : E' →L[ℝ] F) (extChartAt I w w) := by
    have h1 := (hks.differentiableAt (by simp)).hasFDerivAt
    rwa [hDe]
  have hsrc := extChartAt_source_mem_nhds (I := I) w
  constructor
  · have h1 : ContinuousAt (fderiv ℝ k) (extChartAt I w w) :=
      (hks.fderiv_right (m := ∞) (by simp)).continuousAt
    have h2 : ∀ᶠ y in 𝓝 (extChartAt I w w), fderiv ℝ k y ∈
        range ((↑) : (E' ≃L[ℝ] F) → (E' →L[ℝ] F)) :=
      h1.eventually (by rw [← hDe]; exact ContinuousLinearEquiv.nhds D)
    filter_upwards [(continuousAt_extChartAt (I := I) w).eventually h2, hsrc] with w' h3 h4
    obtain ⟨T, hT⟩ := h3
    refine ⟨(mfderiv_injective_iff_chart I h4 (hmd w')).mpr ?_,
      (mfderiv_surjective_iff_chart I h4 (hmd w')).mpr ?_⟩
    · show Injective (fderiv ℝ k (extChartAt I w w'))
      rw [← hT]; exact T.injective
    · show Surjective (fderiv ℝ k (extChartAt I w w'))
      rw [← hT]; exact T.surjective
  · let P := hks.toOpenPartialHomeomorph k hD (by simp)
    have h1 : P.source ∈ 𝓝 (extChartAt I w w) :=
      P.open_source.mem_nhds (hks.mem_toOpenPartialHomeomorph_source hD (by simp))
    refine ⟨(extChartAt I w).source ∩ (extChartAt I w) ⁻¹' P.source,
      Filter.inter_mem hsrc ((continuousAt_extChartAt (I := I) w).preimage_mem_nhds h1), ?_⟩
    rintro a ⟨ha1, ha2⟩ b ⟨hb1, hb2⟩ hab
    have h2 : k (extChartAt I w a) = k (extChartAt I w b) := by
      show f ((extChartAt I w).symm (extChartAt I w a)) = f ((extChartAt I w).symm (extChartAt I w b))
      rw [(extChartAt I w).left_inv ha1, (extChartAt I w).left_inv hb1, hab]
    exact (extChartAt I w).injOn ha1 hb1 (P.injOn ha2 hb2 h2)

end LocalInj

section Embedding
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma comp_prod_chart_symm {F : Type*} (g : M × V → F) (z : M × V) :
    g ∘ (extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, V)) z).symm =
      fun y : E × V => g ((extChartAt 𝓘(ℝ, E) z.1).symm y.1, y.2) := by
  rw [extChartAt_prod]
  rfl

lemma prod_chart_apply (z w : M × V) :
    extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, V)) z w = (extChartAt 𝓘(ℝ, E) z.1 w.1, w.2) := by
  rw [extChartAt_prod]
  rfl

variable [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- The product of a compact set, over which the tangent bundle is trivialised, with a small
disc embeds in a vector space of the same dimension. -/
lemma exists_embedding_nhd {i : M → V} (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ i)
    (hinj : Injective i) {A : M → (V →L[ℝ] E)}
    (hA : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] E) ∞ A) {C : Set M} (hC : IsCompact C)
    (hdi : ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) i x))
    (hAC : ∀ x ∈ C, ∀ ξ : TangentSpace 𝓘(ℝ, E) x,
      A x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) i x ξ) = 0 → ξ = 0) :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, V × E) ∞
      (fun z : M × V => (i z.1 + z.2, A z.1 z.2)) ∧
    ∃ U : Set (M × V), IsOpen U ∧ C ×ˢ {(0 : V)} ⊆ U ∧
      InjOn (fun z : M × V => (i z.1 + z.2, A z.1 z.2)) U ∧
      ∀ w ∈ U, Bijective (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, V × E)
        (fun z : M × V => (i z.1 + z.2, A z.1 z.2)) w) := by
  have hf : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, V × E) ∞
      (fun z : M × V => (i z.1 + z.2, A z.1 z.2)) := by
    have h1 : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ (fun z : M × V => i z.1 + z.2) :=
      (hi.comp contMDiff_fst).add contMDiff_snd
    have h2 : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, E) ∞ (fun z : M × V => A z.1 z.2) :=
      (hA.comp contMDiff_fst).clm_apply contMDiff_snd
    exact h1.prodMk_space h2
  refine ⟨hf, ?_⟩
  have hbij : ∀ z ∈ C ×ˢ {(0 : V)}, Bijective (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, V × E)
        (fun z : M × V => (i z.1 + z.2, A z.1 z.2)) z) := by
    rintro ⟨x, v₀⟩ ⟨hx, hv₀⟩
    have hv₀' : v₀ = 0 := hv₀
    subst hv₀'
    have hx' : x ∈ C := hx
    have hz := mem_extChartAt_source (I := 𝓘(ℝ, E).prod 𝓘(ℝ, V)) ((x, 0) : M × V)
    have hxs := mem_extChartAt_source (I := 𝓘(ℝ, E)) x
    have hm : MDifferentiableAt (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, V × E)
        (fun z : M × V => (i z.1 + z.2, A z.1 z.2)) (x, 0) :=
      hf.contMDiffAt.mdifferentiableAt (by simp)
    have hinjd : Injective (fderiv ℝ ((fun z : M × V => (i z.1 + z.2, A z.1 z.2)) ∘
        (extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, V)) ((x, 0) : M × V)).symm)
        (extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, V)) ((x, 0) : M × V) (x, 0))) := by
      rw [comp_prod_chart_symm, prod_chart_apply]
      set φ := extChartAt 𝓘(ℝ, E) x with hφ
      have hback : φ.symm (φ x) = x := φ.left_inv hxs
      have hmi : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) i x := hi.contMDiffAt.mdifferentiableAt (by simp)
      have h1 : HasFDerivAt (i ∘ φ.symm) (fderiv ℝ (i ∘ φ.symm) (φ x)) (φ x) :=
        (mdiffAt_comp_chart_symm 𝓘(ℝ, E) hxs hmi).hasFDerivAt
      have h2 : HasFDerivAt (A ∘ φ.symm) (fderiv ℝ (A ∘ φ.symm) (φ x)) (φ x) :=
        (mdiffAt_comp_chart_symm 𝓘(ℝ, E) hxs
          (hA.contMDiffAt.mdifferentiableAt (by simp))).hasFDerivAt
      have h1' : HasFDerivAt (fun y : E × V => i (φ.symm y.1) + y.2)
          ((fderiv ℝ (i ∘ φ.symm) (φ x)).comp (ContinuousLinearMap.fst ℝ E V) +
            ContinuousLinearMap.snd ℝ E V) (φ x, 0) :=
        (HasFDerivAt.comp ((φ x, 0) : E × V) (g := i ∘ φ.symm) h1 hasFDerivAt_fst).add hasFDerivAt_snd
      have h2' : HasFDerivAt (fun y : E × V => A (φ.symm y.1))
          ((fderiv ℝ (A ∘ φ.symm) (φ x)).comp (ContinuousLinearMap.fst ℝ E V)) (φ x, 0) :=
        HasFDerivAt.comp ((φ x, 0) : E × V) (g := A ∘ φ.symm) h2 hasFDerivAt_fst
      have h3 := h2'.clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := V) (p := (φ x, 0)))
      have h4 := h1'.prodMk h3
      have h5 := h4.fderiv
      rw [h5]
      rw [injective_iff_map_eq_zero]
      rintro ⟨η, v⟩ hηv
      have h6 : fderiv ℝ (i ∘ φ.symm) (φ x) η + v = 0 := congrArg Prod.fst hηv
      have h7 : A (φ.symm (φ x)) v + (fderiv ℝ (A ∘ φ.symm) (φ x) η) 0 = 0 :=
        congrArg Prod.snd hηv
      rw [hback, map_zero, add_zero] at h7
      obtain ⟨ξ, rfl⟩ := (mfderiv_chart_bijective 𝓘(ℝ, E) hxs).2 η
      have h8 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) i x ξ = fderiv ℝ (i ∘ φ.symm) (φ x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x ξ) := mfderiv_chart 𝓘(ℝ, E) hxs hmi ξ
      have h9 : (show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) i x ξ) = -v :=
        h8.trans (eq_neg_of_add_eq_zero_left h6)
      have h10 : A x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) i x ξ) = 0 := by
        have h9' : A x (-v) = 0 := by rw [map_neg, h7, neg_zero]
        exact (congrArg (A x) h9).trans h9'
      have h11 := hAC x hx' ξ h10
      have h12 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x ξ : E) = 0 := by
        rw [h11]
        exact (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x).map_zero
      have h13 : v = 0 := by
        have h14 : fderiv ℝ (i ∘ φ.symm) (φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x ξ) = 0 :=
          (congrArg (fderiv ℝ (i ∘ φ.symm) (φ x)) h12).trans (fderiv ℝ (i ∘ φ.symm) (φ x)).map_zero
        have h15 := h6
        rw [h14, zero_add] at h15
        exact h15
      exact Prod.ext h12 h13
    refine ⟨(mfderiv_injective_iff_chart _ hz hm).mpr hinjd,
      (mfderiv_surjective_iff_chart _ hz hm).mpr ?_⟩
    have hdim : Module.finrank ℝ (E × V) = Module.finrank ℝ (V × E) := by
      rw [Module.finrank_prod, Module.finrank_prod, add_comm]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (fderiv ℝ
      ((fun z : M × V => (i z.1 + z.2, A z.1 z.2)) ∘
        (extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, V)) ((x, 0) : M × V)).symm)
        (extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, V)) ((x, 0) : M × V) (x, 0)) :
          E × V →ₗ[ℝ] V × E)) hdim).mp hinjd
  have hloc := fun z hz => eventually_bijective _ hf (hbij z hz)
  have hcomp : IsCompact (C ×ˢ {(0 : V)}) := hC.prod isCompact_singleton
  obtain ⟨t, ht, htinj⟩ := InjOn.exists_mem_nhdsSet (f := fun z : M × V => (i z.1 + z.2, A z.1 z.2))
    (s := C ×ˢ {(0 : V)}) (by
      rintro ⟨x, v⟩ ⟨-, hv⟩ ⟨x', v'⟩ ⟨-, hv'⟩ h
      have hv1 : v = 0 := hv
      have hv2 : v' = 0 := hv'
      subst hv1; subst hv2
      have h1 : i x + 0 = i x' + 0 := congrArg Prod.fst h
      rw [add_zero, add_zero] at h1
      rw [hinj h1]) hcomp (fun z _ => hf.continuous.continuousAt) (fun z hz => (hloc z hz).2)
  have hbn : {w | Bijective (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, V × E)
        (fun z : M × V => (i z.1 + z.2, A z.1 z.2)) w)} ∈ 𝓝ˢ (C ×ˢ {(0 : V)}) := by
    rw [mem_nhdsSet_iff_forall]
    exact fun z hz => (hloc z hz).1
  obtain ⟨U, hU, hCU, hUs⟩ := mem_nhdsSet_iff_exists.mp (Filter.inter_mem ht hbn)
  exact ⟨U, hU, hCU, htinj.mono fun w hw => (hUs hw).1, fun w hw => (hUs hw).2⟩

end Embedding

section Model
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma exists_beta : ∃ (β : ℝ → ℝ) (C : ℝ), ContDiff ℝ ∞ β ∧ 0 ≤ C ∧ (∀ s, |deriv β s| ≤ C) ∧
    (∀ s, 0 ≤ s → s ≤ 1 → β s = 1) ∧ (∀ s, 2 ≤ s → β s = 0) ∧ ∀ s, 0 ≤ β s ∧ β s ≤ 1 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have h1 : ContDiff ℝ ∞ χ := χ.contDiff
  have h2 : Continuous (deriv χ) := h1.continuous_deriv (by simp)
  have h3 : HasCompactSupport (deriv χ) := χ.hasCompactSupport.deriv
  obtain ⟨C, hC⟩ := h2.bounded_above_of_compact_support h3
  refine ⟨χ, C, h1, (norm_nonneg _).trans (hC 0), fun s => by simpa [Real.norm_eq_abs] using hC s,
    fun s h0 h1 => ?_, fun s hs => ?_, fun s => ⟨χ.nonneg, χ.le_one⟩⟩
  · apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg h0]
    exact h1
  · apply χ.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
    exact hs

/-- Critical points of the model function. -/
lemma crit_model {p : M → ℝ} (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ p) (hp3 : ∀ x, |p x| ≤ 3)
    {β : ℝ → ℝ} {C d : ℝ} (hβ : ContDiff ℝ ∞ β) (hC : ∀ s, |deriv β s| ≤ C) (hβ0 : β 0 = 1)
    (hd : 0 < d) (hdC : 3 * d * C < 1) :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ) ∞
      (fun z : M × V => ‖z.2‖ ^ 2 + d * p z.1 * β (‖z.2‖ ^ 2)) ∧
    ∀ z : M × V, mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ)
      (fun z : M × V => ‖z.2‖ ^ 2 + d * p z.1 * β (‖z.2‖ ^ 2)) z = 0 →
        z.2 = 0 ∧ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) p z.1 = 0 := by
  have hs : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ) ∞
      (fun z : M × V => ‖z.2‖ ^ 2 + d * p z.1 * β (‖z.2‖ ^ 2)) := by
    have h1 : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ) ∞ (fun z : M × V => ‖z.2‖ ^ 2) :=
      (contDiff_norm_sq ℝ).contMDiff.comp contMDiff_snd
    have h2 : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ) ∞ (fun z : M × V => d * p z.1) :=
      contMDiff_const.mul (hp.comp contMDiff_fst)
    exact h1.add (h2.mul (hβ.contMDiff.comp h1))
  refine ⟨hs, ?_⟩
  rintro ⟨x, u⟩ hz
  have hzs := mem_extChartAt_source (I := 𝓘(ℝ, E).prod 𝓘(ℝ, V)) ((x, u) : M × V)
  have hxs := mem_extChartAt_source (I := 𝓘(ℝ, E)) x
  rw [mfderiv_eq_zero_iff_extChart _ hzs (hs.contMDiffAt.mdifferentiableAt (by simp)),
    comp_prod_chart_symm, prod_chart_apply] at hz
  set φ := extChartAt 𝓘(ℝ, E) x with hφ
  have hback : φ.symm (φ x) = x := φ.left_inv hxs
  have hmp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) p x := hp.contMDiffAt.mdifferentiableAt (by simp)
  have h1 : HasFDerivAt (p ∘ φ.symm) (fderiv ℝ (p ∘ φ.symm) (φ x)) (φ x) :=
    (mdiffAt_comp_chart_symm 𝓘(ℝ, E) hxs hmp).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E × V => d * p (φ.symm y.1))
      (d • (fderiv ℝ (p ∘ φ.symm) (φ x)).comp (ContinuousLinearMap.fst ℝ E V)) (φ x, u) :=
    (HasFDerivAt.comp ((φ x, u) : E × V) (g := p ∘ φ.symm) h1 hasFDerivAt_fst).const_mul d
  have h3 : HasFDerivAt (fun y : E × V => ‖y.2‖ ^ 2)
      ((2 • innerSL ℝ u).comp (ContinuousLinearMap.snd ℝ E V)) (φ x, u) :=
    HasFDerivAt.comp ((φ x, u) : E × V) (g := fun a : V => ‖a‖ ^ 2)
      (hasStrictFDerivAt_norm_sq u).hasFDerivAt hasFDerivAt_snd
  have h4 : HasDerivAt β (deriv β (‖u‖ ^ 2)) (‖u‖ ^ 2) :=
    (hβ.differentiable (by simp) _).hasDerivAt
  have h5 := h4.comp_hasFDerivAt ((φ x, u) : E × V) (f := fun y : E × V => ‖y.2‖ ^ 2) h3
  have h6 := (h3.add (h2.mul h5)).fderiv
  have h7 : fderiv ℝ (fun y : E × V => ‖y.2‖ ^ 2 + d * p (φ.symm y.1) * β (‖y.2‖ ^ 2)) (φ x, u) =
    _ := h6
  rw [h7] at hz
  have hev : ∀ (η : E) (v : V), 2 * inner ℝ u v + (d * p x * (deriv β (‖u‖ ^ 2) *
      (2 * inner ℝ u v)) + β (‖u‖ ^ 2) * (d * fderiv ℝ (p ∘ φ.symm) (φ x) η)) = 0 := by
    intro η v
    have h8 := congrArg (fun T : E × V →L[ℝ] ℝ => T (η, v)) hz
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      two_smul, innerSL_apply_apply, smul_eq_mul, Function.comp_apply, hback,
      ContinuousLinearMap.zero_apply] at h8
    linarith
  have hu : u = 0 := by
    have h8 := hev 0 u
    rw [map_zero, mul_zero, mul_zero, add_zero, real_inner_self_eq_norm_sq] at h8
    have h9 : ‖u‖ ^ 2 * (1 + d * p x * deriv β (‖u‖ ^ 2)) = 0 := by linarith
    have h10 : 0 < 1 + d * p x * deriv β (‖u‖ ^ 2) := by
      have h11 : |d * p x * deriv β (‖u‖ ^ 2)| ≤ d * 3 * C := by
        rw [abs_mul, abs_mul, abs_of_pos hd]
        have := hp3 x
        have := hC (‖u‖ ^ 2)
        have h12 : d * |p x| ≤ d * 3 := by nlinarith
        have h13 : 0 ≤ d * |p x| := by positivity
        calc d * |p x| * |deriv β (‖u‖ ^ 2)| ≤ (d * 3) * |deriv β (‖u‖ ^ 2)| :=
              mul_le_mul_of_nonneg_right h12 (abs_nonneg _)
          _ ≤ d * 3 * C := by
              apply mul_le_mul_of_nonneg_left (hC _); positivity
      have := neg_abs_le (d * p x * deriv β (‖u‖ ^ 2))
      linarith
    rcases mul_eq_zero.mp h9 with h11 | h11
    · exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp h11)
    · linarith
  refine ⟨hu, ?_⟩
  show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) p x = 0
  rw [mfderiv_eq_zero_iff_extChart 𝓘(ℝ, E) hxs hmp]
  ext η
  have h8 := hev η 0
  rw [inner_zero_right, mul_zero, mul_zero, mul_zero, zero_add, zero_add, hu, norm_zero,
    zero_pow two_ne_zero, hβ0, one_mul] at h8
  rcases mul_eq_zero.mp h8 with h9 | h9
  · linarith
  · exact h9

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The critical point of the height function. -/
lemma crit_height {p : M → ℝ} (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ p) (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target) {q : M} (hq : q ∈ e.source)
    (hq0 : e q = 0) (hp1 : ∀ x ∈ e.source, ‖e x‖ < 3 / 2 → p x = 1 - ‖e x‖ ^ 2)
    (hp2 : ∀ x, 0 ≤ p x → x ∈ e.source ∧ ‖e x‖ ≤ 1) {x : M} (hx : 0 ≤ p x)
    (hcrit : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) p x = 0) : x = q := by
  obtain ⟨hxs, hx1⟩ := hp2 x hx
  rw [mfderiv_eq_zero_iff_chart hp e he he' hxs] at hcrit
  have h1 : (p ∘ e.symm) =ᶠ[𝓝 (e x)] fun y => 1 - ‖y‖ ^ 2 := by
    have h2 : ∀ᶠ y : E in 𝓝 (e x), ‖y‖ < 3 / 2 :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [h2, e.open_target.mem_nhds (e.map_source hxs)] with y hy1 hy2
    show p (e.symm y) = _
    rw [hp1 _ (e.map_target hy2) (by rw [e.right_inv hy2]; exact hy1), e.right_inv hy2]
  rw [h1.fderiv_eq] at hcrit
  have h3 : HasFDerivAt (fun y : E => 1 - ‖y‖ ^ 2) (-(2 • innerSL ℝ (e x))) (e x) :=
    ((hasStrictFDerivAt_norm_sq (e x)).hasFDerivAt).const_sub 1
  rw [h3.fderiv] at hcrit
  have h4 := congrArg (fun T : E →L[ℝ] ℝ => T (e x)) hcrit
  simp only [ContinuousLinearMap.neg_apply, two_smul, ContinuousLinearMap.add_apply,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, ContinuousLinearMap.zero_apply] at h4
  have h5 : ‖e x‖ ^ 2 = 0 := by linarith
  have h6 : e x = 0 := norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp h5)
  exact e.injOn hxs hq (h6.trans hq0.symm)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- The derivative of the stabilised embedding is bijective. -/
lemma bijective_stabilise {V' F₁ F₂ F₃ : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [FiniteDimensional ℝ V'] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    [FiniteDimensional ℝ F₃] {f₁ : M × V → F₁}
    (hf₁ : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, F₁) ∞ f₁) {Φ : F₁ × F₂ → F₃} {Φi : F₃ → F₁ × F₂}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦi : ContDiff ℝ ∞ Φi) (hl : LeftInverse Φi Φ) (π₁ : V' →L[ℝ] V)
    (π₂ : V' →L[ℝ] F₂) (hπ : ∀ u, π₁ u = 0 → π₂ u = 0 → u = 0)
    (hdim : Module.finrank ℝ (E × V') = Module.finrank ℝ F₃) {z : M × V'}
    (hb : Injective (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, F₁) f₁ (z.1, π₁ z.2))) :
    Bijective (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, V')) 𝓘(ℝ, F₃)
      (fun z : M × V' => Φ (f₁ (z.1, π₁ z.2), π₂ z.2)) z) := by
  obtain ⟨x, u⟩ := z
  have hzs := mem_extChartAt_source (I := 𝓘(ℝ, E).prod 𝓘(ℝ, V')) ((x, u) : M × V')
  have hzs' := mem_extChartAt_source (I := 𝓘(ℝ, E).prod 𝓘(ℝ, V)) ((x, π₁ u) : M × V)
  have hs : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V')) 𝓘(ℝ, F₃) ∞
      (fun z : M × V' => Φ (f₁ (z.1, π₁ z.2), π₂ z.2)) := by
    have h1 : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V')) 𝓘(ℝ, V) ∞ (fun z : M × V' => π₁ z.2) :=
      π₁.contDiff.contMDiff.comp contMDiff_snd
    have h2 : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V')) 𝓘(ℝ, F₂) ∞ (fun z : M × V' => π₂ z.2) :=
      π₂.contDiff.contMDiff.comp contMDiff_snd
    have h3 : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V')) 𝓘(ℝ, F₁) ∞ (fun z : M × V' => f₁ (z.1, π₁ z.2)) :=
      hf₁.comp (contMDiff_fst.prodMk h1)
    exact hΦ.contMDiff.comp (h3.prodMk_space h2)
  have hm := hs.contMDiffAt (x := (x, u)) |>.mdifferentiableAt (by simp)
  have hm₁ := hf₁.contMDiffAt (x := (x, π₁ u)) |>.mdifferentiableAt (by simp)
  have hinj : Injective (fderiv ℝ ((fun z : M × V' => Φ (f₁ (z.1, π₁ z.2), π₂ z.2)) ∘
      (extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, V')) ((x, u) : M × V')).symm)
      (extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, V')) ((x, u) : M × V') (x, u))) := by
    have hb' := (mfderiv_injective_iff_chart _ hzs' hm₁).mp hb
    have hd1 := (mdiffAt_comp_chart_symm _ hzs' hm₁).hasFDerivAt
    rw [comp_prod_chart_symm, prod_chart_apply] at hb' hd1 ⊢
    set φ := extChartAt 𝓘(ℝ, E) x with hφ
    set D₁ := fderiv ℝ (fun y : E × V => f₁ (φ.symm y.1, y.2)) (φ x, π₁ u) with hD₁
    have h1 : HasFDerivAt (fun y : E × V' => (y.1, π₁ y.2))
        ((ContinuousLinearMap.fst ℝ E V').prod (π₁.comp (ContinuousLinearMap.snd ℝ E V')))
        (φ x, u) := ((ContinuousLinearMap.fst ℝ E V').prod
          (π₁.comp (ContinuousLinearMap.snd ℝ E V'))).hasFDerivAt
    have h2 : HasFDerivAt (fun y : E × V' => f₁ (φ.symm y.1, π₁ y.2))
        (D₁.comp ((ContinuousLinearMap.fst ℝ E V').prod
          (π₁.comp (ContinuousLinearMap.snd ℝ E V')))) (φ x, u) :=
      HasFDerivAt.comp ((φ x, u) : E × V') (g := fun y : E × V => f₁ (φ.symm y.1, y.2)) hd1 h1
    have h3 : HasFDerivAt (fun y : E × V' => π₂ y.2) (π₂.comp (ContinuousLinearMap.snd ℝ E V'))
        (φ x, u) := (π₂.comp (ContinuousLinearMap.snd ℝ E V')).hasFDerivAt
    have h4 : HasFDerivAt Φ (fderiv ℝ Φ (f₁ (φ.symm (φ x), π₁ u), π₂ u))
        (f₁ (φ.symm (φ x), π₁ u), π₂ u) := (hΦ.differentiable (by simp) _).hasFDerivAt
    have h5 := HasFDerivAt.comp ((φ x, u) : E × V') h4 (h2.prodMk h3)
    have h6 : fderiv ℝ (fun y : E × V' => Φ (f₁ (φ.symm y.1, π₁ y.2), π₂ y.2)) (φ x, u) = _ :=
      h5.fderiv
    rw [h6]
    have hΦinj : Injective (fderiv ℝ Φ (f₁ (φ.symm (φ x), π₁ u), π₂ u)) := by
      have h7 : HasFDerivAt Φi (fderiv ℝ Φi (Φ (f₁ (φ.symm (φ x), π₁ u), π₂ u)))
          (Φ (f₁ (φ.symm (φ x), π₁ u), π₂ u)) := (hΦi.differentiable (by simp) _).hasFDerivAt
      have h8 := HasFDerivAt.comp _ h7 h4
      have h9 : Φi ∘ Φ = id := funext hl
      rw [h9] at h8
      have h10 := h8.unique (hasFDerivAt_id _)
      intro a b hab
      have h11 := congrArg (fun T : F₁ × F₂ →L[ℝ] F₁ × F₂ => T a) h10
      have h12 := congrArg (fun T : F₁ × F₂ →L[ℝ] F₁ × F₂ => T b) h10
      have h11' : fderiv ℝ Φi (Φ (f₁ (φ.symm (φ x), π₁ u), π₂ u))
        (fderiv ℝ Φ (f₁ (φ.symm (φ x), π₁ u), π₂ u) a) = a := h11
      have h12' : fderiv ℝ Φi (Φ (f₁ (φ.symm (φ x), π₁ u), π₂ u))
        (fderiv ℝ Φ (f₁ (φ.symm (φ x), π₁ u), π₂ u) b) = b := h12
      rw [← h11', ← h12', hab]
    rw [injective_iff_map_eq_zero]
    rintro ⟨η, v⟩ hηv
    have h7 : fderiv ℝ Φ (f₁ (φ.symm (φ x), π₁ u), π₂ u) (D₁ (η, π₁ v), π₂ v) = 0 := hηv
    have h8 : ((D₁ (η, π₁ v), π₂ v) : F₁ × F₂) = 0 := hΦinj (h7.trans (map_zero _).symm)
    have h9 : D₁ (η, π₁ v) = 0 := congrArg Prod.fst h8
    have h10 : π₂ v = 0 := congrArg Prod.snd h8
    have h11 : ((η, π₁ v) : E × V) = 0 := hb' (h9.trans (map_zero _).symm)
    have h12 : η = 0 := congrArg Prod.fst h11
    have h13 : π₁ v = 0 := congrArg Prod.snd h11
    exact Prod.ext h12 (hπ v h13 h10)
  refine ⟨(mfderiv_injective_iff_chart _ hzs hm).mpr hinj,
    (mfderiv_surjective_iff_chart _ hzs hm).mpr ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (fderiv ℝ
    ((fun z : M × V' => Φ (f₁ (z.1, π₁ z.2), π₂ z.2)) ∘
      (extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, V')) ((x, u) : M × V')).symm)
      (extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, V')) ((x, u) : M × V') (x, u)) :
        E × V' →ₗ[ℝ] F₃)) hdim).mp hinj

end Model

section Assembly

/-- The orthogonal splitting of a Euclidean space. -/
lemma exists_split (k j : ℕ) :
    ∃ (π₁ : EuclideanSpace ℝ (Fin (k + j)) →L[ℝ] EuclideanSpace ℝ (Fin k))
      (π₂ : EuclideanSpace ℝ (Fin (k + j)) →L[ℝ] EuclideanSpace ℝ (Fin j)),
      ∀ u, ‖u‖ ^ 2 = ‖π₁ u‖ ^ 2 + ‖π₂ u‖ ^ 2 := by
  let π₁ : EuclideanSpace ℝ (Fin (k + j)) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    { toFun := fun u => WithLp.toLp 2 (fun i => u (Fin.castAdd j i))
      map_add' := fun u v => by ext i; simp
      map_smul' := fun c u => by ext i; simp }
  let π₂ : EuclideanSpace ℝ (Fin (k + j)) →ₗ[ℝ] EuclideanSpace ℝ (Fin j) :=
    { toFun := fun u => WithLp.toLp 2 (fun i => u (Fin.natAdd k i))
      map_add' := fun u v => by ext i; simp
      map_smul' := fun c u => by ext i; simp }
  refine ⟨LinearMap.toContinuousLinearMap π₁, LinearMap.toContinuousLinearMap π₂, fun u => ?_⟩
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_add]
  rfl

lemma exists_small_constant {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ 3 * d < 1 ∧ 3 * d * C < 1 ∧ 3 * d < r ^ 2 := by
  have h1 : 0 < 1 / (6 * (C + 1)) := by positivity
  have h2 : 0 < r ^ 2 / 6 := by positivity
  refine ⟨min (1 / 6) (min (1 / (6 * (C + 1))) (r ^ 2 / 6)),
    lt_min (by norm_num) (lt_min h1 h2), ?_, ?_, ?_⟩
  · have := min_le_left (1 / 6 : ℝ) (min (1 / (6 * (C + 1))) (r ^ 2 / 6))
    linarith
  · have h3 : min (1 / 6 : ℝ) (min (1 / (6 * (C + 1))) (r ^ 2 / 6)) ≤ 1 / (6 * (C + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h4 : 1 / (6 * (C + 1)) * (6 * (C + 1)) = 1 := by field_simp
    set a := 1 / (6 * (C + 1)) with ha
    set d := min (1 / 6 : ℝ) (min a (r ^ 2 / 6)) with hd
    have h5 : d * C ≤ a * C := mul_le_mul_of_nonneg_right h3 hC
    nlinarith
  · have h3 : min (1 / 6 : ℝ) (min (1 / (6 * (C + 1))) (r ^ 2 / 6)) ≤ r ^ 2 / 6 :=
      (min_le_right _ _).trans (min_le_right _ _)
    nlinarith

/-- A thickening of the exterior of a chart ball as a smooth compact domain of Euclidean space. -/
lemma exists_euclidean_model {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M]
    {q : M} (hc : ContractibleSpace ({q}ᶜ : Set M))
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)))
    (he : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      e.symm e.target)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2 ⊆ e.target)
    (hq : q ∈ e.source) (hq0 : e q = 0) {p : M → ℝ}
    (hp : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) ∞ p) (hp3 : ∀ x, |p x| ≤ 3)
    (hp1 : ∀ x ∈ e.source, ‖e x‖ < 3 / 2 → p x = 1 - ‖e x‖ ^ 2)
    (hp2 : ∀ x, 0 ≤ p x → x ∈ e.source ∧ ‖e x‖ ≤ 1) {C : ℝ} (hC : 0 ≤ C) :
    ∃ (k n : ℕ) (d : ℝ) (f : M × EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
      (g : EuclideanSpace ℝ (Fin n) → ℝ) (U : Set (M × EuclideanSpace ℝ (Fin k))),
      0 < d ∧ 3 * d < 1 ∧ 3 * d * C < 1 ∧ n = 4 + k ∧
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f ∧
      ContDiff ℝ ∞ g ∧ IsCompact {v | g v ≤ 0} ∧ (∀ v, g v = 0 → fderiv ℝ g v ≠ 0) ∧
      ContractibleSpace {v | g v ≤ 0} ∧ InjOn f U ∧
      (∀ w ∈ U, Bijective (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin k))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f w)) ∧
      (∀ w, d * p w.1 + ‖w.2‖ ^ 2 ≤ 0 → w ∈ U) ∧
      (∀ w, d * p w.1 + ‖w.2‖ ^ 2 ≤ 0 →
        ∀ᶠ w' in 𝓝 w, g (f w') = d * p w'.1 + ‖w'.2‖ ^ 2) := by
  classical
  obtain ⟨k, i, hi, hicl, hdi⟩ := exists_embedding_euclidean_of_compact
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := M)
  have hCcl : IsClosed {x : M | p x ≤ 0} := isClosed_le hp.continuous continuous_const
  have hpq : p q = 1 := by
    rw [hp1 q hq (by rw [hq0, norm_zero]; norm_num), hq0, norm_zero]; norm_num
  have hCU : {x : M | p x ≤ 0} ⊆ ({q}ᶜ : Set M) := by
    intro x hx hxq
    have hxq' : x = q := hxq
    have h1 : p x ≤ 0 := hx
    rw [hxq', hpq] at h1
    norm_num at h1
  obtain ⟨A, hA, hAC⟩ := exists_trivialisation hi hdi hc hCU hCcl
  obtain ⟨hfs, U, hUo, hCU0, hUinj, hUb⟩ :=
    exists_embedding_nhd hi hicl.injective hA hCcl.isCompact hdi hAC
  obtain ⟨S, T, hS, hT, hCS, h0T, hST⟩ := generalized_tube_lemma hCcl.isCompact
    (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin k)))) hUo hCU0
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.mp hT 0 (h0T (mem_singleton _))
  obtain ⟨d, hd, hd1, hd2, hd3⟩ := exists_small_constant hC hr
  have hneg : ∀ w : M × EuclideanSpace ℝ (Fin k), d * p w.1 + ‖w.2‖ ^ 2 ≤ 0 →
      p w.1 ≤ 0 ∧ ‖w.2‖ < r := by
    intro w hw
    have h1 : p w.1 ≤ 0 := by
      by_contra hlt
      push Not at hlt
      have := mul_pos hd hlt
      nlinarith [sq_nonneg ‖w.2‖]
    refine ⟨h1, ?_⟩
    have h2 : -3 ≤ p w.1 := by have := neg_abs_le (p w.1); linarith [hp3 w.1]
    have h3 : ‖w.2‖ ^ 2 < r ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hr.le h3
  have hKU : ∀ w : M × EuclideanSpace ℝ (Fin k), d * p w.1 + ‖w.2‖ ^ 2 ≤ 0 → w ∈ U := by
    intro w hw
    obtain ⟨h1, h2⟩ := hneg w hw
    exact hST ⟨hCS h1, hrT (by simpa using h2)⟩
  obtain ⟨hG', hGcrit⟩ := crit_model (V := EuclideanSpace ℝ (Fin k)) hp hp3 (β := fun _ => (1 : ℝ))
    (C := 0) contDiff_const (fun s => by simp) rfl hd (by simp)
  have hGeq : (fun z : M × EuclideanSpace ℝ (Fin k) => ‖z.2‖ ^ 2 + d * p z.1 * (1 : ℝ)) =
      fun z => d * p z.1 + ‖z.2‖ ^ 2 := by
    funext z; ring
  rw [hGeq] at hG' hGcrit
  have hK : IsCompact {w : M × EuclideanSpace ℝ (Fin k) | d * p w.1 + ‖w.2‖ ^ 2 ≤ 0} := by
    refine IsCompact.of_isClosed_subset (isCompact_univ.prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) r))
      (isClosed_le hG'.continuous continuous_const) ?_
    intro w hw
    exact ⟨mem_univ _, by simpa using (hneg w hw).2.le⟩
  let L : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 4)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (4 + k)) := ContinuousLinearEquiv.ofFinrankEq (by
        rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
          finrank_euclideanSpace_fin]; omega)
  let f₀ : M × EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 4) :=
    fun z => (i z.1 + z.2, A z.1 z.2)
  let f : M × EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (4 + k)) := fun z => L (f₀ z)
  have hf : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (4 + k))) ∞ f := L.contDiff.contMDiff.comp hfs
  have hfinj : InjOn f U := fun a ha b hb hab => hUinj ha hb (L.injective hab)
  have hfb : ∀ w ∈ U, Bijective (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin k))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 + k))) f w) := by
    intro w hw
    have h1 := (hfs.contMDiffAt (x := w)).mdifferentiableAt (by simp) |>.hasMFDerivAt
    let Lc : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 4)) →L[ℝ]
      EuclideanSpace ℝ (Fin (4 + k)) := L.toContinuousLinearMap
    have h2 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 4))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (4 + k))) Lc (f₀ w) Lc := Lc.hasFDerivAt.hasMFDerivAt
    have h3 := HasMFDerivAt.comp w h2 h1
    have h4 : mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin k))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 + k))) f w = _ := h3.mfderiv
    rw [h4]
    exact L.bijective.comp (hUb w hw)
  obtain ⟨g, hg, hgK, hgG⟩ := exists_push (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod
    𝓘(ℝ, EuclideanSpace ℝ (Fin k))) hf hUo hfinj hfb hG' hK hKU
  refine ⟨k, 4 + k, d, f, g, U, hd, hd1, hd2, rfl, hf, hg, ?_, ?_, ?_, hfinj, hfb, hKU, hgG⟩
  · rw [hgK]
    exact hK.image hf.continuous
  · intro v hv hcrit
    have h1 : v ∈ {z | g z ≤ 0} := hv.le
    rw [hgK] at h1
    obtain ⟨w, hw, rfl⟩ := h1
    have h2 := hgG w hw
    have h3 : d * p w.1 + ‖w.2‖ ^ 2 = 0 := h2.self_of_nhds.symm.trans hv
    have h4 := (hf.contMDiffAt (x := w)).mdifferentiableAt (by simp) |>.hasMFDerivAt
    have h5 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 + k))) 𝓘(ℝ, ℝ) g (f w)
        (0 : EuclideanSpace ℝ (Fin (4 + k)) →L[ℝ] ℝ) := by
      have h6 : HasFDerivAt g (fderiv ℝ g (f w)) (f w) :=
        (hg.differentiable (by simp) _).hasFDerivAt
      rw [hcrit] at h6
      exact h6.hasMFDerivAt
    have h6 := HasMFDerivAt.comp w h5 h4
    have h7 : HasMFDerivAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        𝓘(ℝ, ℝ) (fun z : M × EuclideanSpace ℝ (Fin k) => d * p z.1 + ‖z.2‖ ^ 2) w _ :=
      h6.congr_of_eventuallyEq (h2.mono fun z hz => hz.symm)
    have h8 : mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        𝓘(ℝ, ℝ) (fun z : M × EuclideanSpace ℝ (Fin k) => d * p z.1 + ‖z.2‖ ^ 2) w = 0 := by
      rw [h7.mfderiv]
      exact ContinuousLinearMap.zero_comp _
    obtain ⟨h9, h10⟩ := hGcrit w h8
    rw [h9, norm_zero] at h3
    have h11 : p w.1 = 0 := by
      have : d * p w.1 = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hd.ne'
      · exact h
    have h12 := crit_height hp e he he' hq hq0 hp1 hp2 h11.ge h10
    rw [h12, hpq] at h11
    norm_num at h11
  · have h1 : ContractibleSpace {w : M × EuclideanSpace ℝ (Fin k) |
        d * p w.1 + ‖w.2‖ ^ 2 ≤ 0} :=
      contractible_thickening e hball hq hq0 hc hp1 hp2 hd
    have h2 : CompactSpace {w : M × EuclideanSpace ℝ (Fin k) | d * p w.1 + ‖w.2‖ ^ 2 ≤ 0} :=
      isCompact_iff_compactSpace.mp hK
    rw [hgK]
    let eqv := Equiv.Set.imageOfInjOn f
      {w : M × EuclideanSpace ℝ (Fin k) | d * p w.1 + ‖w.2‖ ^ 2 ≤ 0} (hfinj.mono hKU)
    have h3 : Continuous eqv :=
      (hf.continuous.comp continuous_subtype_val).subtype_mk _
    exact (Continuous.homeoOfEquivCompactToT2 h3).symm.contractibleSpace

end Assembly

section TwoCritical

/-- The morsification: a homotopy four-sphere times a Euclidean space carries a Morse function
which is quadratic at infinity and has at most two critical points. -/
lemma exists_two_critical (hdisc : ∀ (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ g →
      IsCompact {v | g v ≤ 0} → (∀ v, g v = 0 → fderiv ℝ g v ≠ 0) → ContractibleSpace {v | g v ≤ 0} →
      ∃ (j : ℕ)
        (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin (n + j)))
        (Ψ : EuclideanSpace ℝ (Fin (n + j)) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin j)),
        ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧ LeftInverse Ψ Φ ∧ RightInverse Ψ Φ ∧
          ∀ z, ‖Φ z‖ ≤ 1 ↔ g z.1 + ‖z.2‖ ^ 2 ≤ 0) {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M] {q : M}
    (hc : ContractibleSpace ({q}ᶜ : Set M)) :
    ∃ (K : ℕ) (F : M × EuclideanSpace ℝ (Fin K) → ℝ),
      S_mo_238034.isMorse
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin K))) F ∧
      S_mo_238034.quadraticAtInfinity F ∧
      (S_mo_238034.criticalPoints
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin K))) F).encard ≤ 2 := by
  classical
  obtain ⟨⟨q', hq'⟩⟩ : Nonempty ({q}ᶜ : Set M) := inferInstance
  have hne : q ≠ q' := fun h => hq' h.symm
  obtain ⟨e, hq, -, hq0, hball, he, he'⟩ :=
    exists_centred_chart (E := EuclideanSpace ℝ (Fin 4)) hne
  obtain ⟨p, hp, hpl, hpu, hp1, hp2⟩ := exists_height e he hball
  have hp3 : ∀ x, |p x| ≤ 3 := fun x => abs_le.mpr ⟨hpl x, (hpu x).trans (by norm_num)⟩
  have hpq : p q = 1 := by
    rw [hp1 q hq (by rw [hq0, norm_zero]; norm_num), hq0, norm_zero]; norm_num
  obtain ⟨β, C, hβ, hC0, hC, hβ1, hβ2, hβ01⟩ := exists_beta
  obtain ⟨k, n, d, f, g, U, hd, hd1, hd2, hn, hf, hg, hgK, hgreg, hgc, hinj, hbij, hKU, hgG⟩ :=
    exists_euclidean_model hc e he he' hball hq hq0 hp hp3 hp1 hp2 hC0
  obtain ⟨j, Φ, Φi, hΦ, hΦi, hl, -, hΦ1⟩ := hdisc n g hg hgK hgreg hgc
  obtain ⟨π₁, π₂, hπ⟩ := exists_split k j
  have hπ0 : ∀ u, π₁ u = 0 → π₂ u = 0 → u = 0 := by
    intro u h1 h2
    have h3 := hπ u
    rw [h1, h2, norm_zero, norm_zero] at h3
    have h4 : ‖u‖ ^ 2 = 0 := by rw [h3]; norm_num
    exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp h4)
  obtain ⟨hGs, hGcrit⟩ := crit_model (V := EuclideanSpace ℝ (Fin (k + j))) hp hp3 hβ hC
    (hβ1 0 le_rfl zero_le_one) hd hd2
  set G : M × EuclideanSpace ℝ (Fin (k + j)) → ℝ :=
    fun z => ‖z.2‖ ^ 2 + d * p z.1 * β (‖z.2‖ ^ 2) with hG
  set I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + j))) with hI
  let Ψ : M × EuclideanSpace ℝ (Fin (k + j)) → EuclideanSpace ℝ (Fin (n + j)) :=
    fun z => Φ (f (z.1, π₁ z.2), π₂ z.2)
  -- the smooth map `Ψ`
  have hstabm : ContMDiff I (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) ∞
      (fun z : M × EuclideanSpace ℝ (Fin (k + j)) => (z.1, π₁ z.2)) :=
    contMDiff_fst.prodMk (π₁.contDiff.contMDiff.comp contMDiff_snd)
  have hΨ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + j))) ∞ Ψ := by
    have h2 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) ∞
        (fun z : M × EuclideanSpace ℝ (Fin (k + j)) => π₂ z.2) :=
      π₂.contDiff.contMDiff.comp contMDiff_snd
    exact hΦ.contMDiff.comp ((hf.comp hstabm).prodMk_space h2)
  -- size of the sublevel set
  have hsmall : ∀ z, G z ≤ 0 → ‖z.2‖ ^ 2 < 1 ∧ d * p z.1 + ‖z.2‖ ^ 2 ≤ 0 := by
    intro z hz
    have h1 : ‖z.2‖ ^ 2 + d * p z.1 * β (‖z.2‖ ^ 2) ≤ 0 := hz
    have h2 : ‖z.2‖ ^ 2 < 1 := by
      have h3 : -(3 * d) ≤ d * p z.1 * β (‖z.2‖ ^ 2) := by
        obtain ⟨h4, h5⟩ := hβ01 (‖z.2‖ ^ 2)
        have h6 := hpl z.1
        have h7 : -(3 * d) ≤ d * p z.1 := by nlinarith
        rcases le_total 0 (d * p z.1) with h8 | h8
        · have := mul_nonneg h8 h4
          nlinarith
        · nlinarith
      linarith
    refine ⟨h2, ?_⟩
    rw [hβ1 _ (sq_nonneg _) h2.le, mul_one] at h1
    linarith
  have hloc : ∀ z : M × EuclideanSpace ℝ (Fin (k + j)), ‖z.2‖ ^ 2 < 1 →
      ∀ᶠ w in 𝓝 z, G w = d * p w.1 + ‖w.2‖ ^ 2 := by
    intro z hz
    have h1 : Continuous fun w : M × EuclideanSpace ℝ (Fin (k + j)) => ‖w.2‖ ^ 2 := by fun_prop
    filter_upwards [h1.continuousAt.eventually (gt_mem_nhds hz)] with w hw
    show ‖w.2‖ ^ 2 + d * p w.1 * β (‖w.2‖ ^ 2) = _
    rw [hβ1 _ (sq_nonneg _) hw.le, mul_one, add_comm]
  have hstab0 : ∀ z, G z ≤ 0 → d * p z.1 + ‖π₁ z.2‖ ^ 2 ≤ 0 := by
    intro z hz
    have h1 := (hsmall z hz).2
    rw [hπ z.2] at h1
    nlinarith [sq_nonneg ‖π₂ z.2‖]
  have hstab : ∀ z, G z ≤ 0 → ∀ᶠ w in 𝓝 z, g (f (w.1, π₁ w.2)) + ‖π₂ w.2‖ ^ 2 = G w := by
    intro z hz
    have h1 := hgG (z.1, π₁ z.2) (hstab0 z hz)
    have h2 : ContinuousAt (fun w : M × EuclideanSpace ℝ (Fin (k + j)) => (w.1, π₁ w.2)) z :=
      hstabm.continuous.continuousAt
    filter_upwards [h2.eventually h1, hloc z (hsmall z hz).1] with w hw1 hw2
    rw [hw2, hw1, hπ w.2]
    ring
  have hΨs : ∀ z, G z ≤ 0 → ∀ᶠ w in 𝓝 z, (‖Ψ w‖ ≤ 1 ↔ G w ≤ 0) := by
    intro z hz
    filter_upwards [hstab z hz] with w hw
    rw [← hw]
    exact hΦ1 (f (w.1, π₁ w.2), π₂ w.2)
  have hΨb : ∀ z, G z ≤ 0 →
      Bijective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + j))) Ψ z) := by
    intro z hz
    refine bijective_stabilise hf hΦ hΦi hl π₁ π₂ hπ0 ?_
      (hbij _ (hKU (z.1, π₁ z.2) (hstab0 z hz))).1
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
    omega
  -- critical points of the model
  have hGq : ∀ z, 0 ≤ G z → mfderiv I 𝓘(ℝ, ℝ) G z = 0 → z = (q, 0) := by
    intro z hz hcrit
    obtain ⟨h1, h2⟩ := hGcrit z hcrit
    have h3 : G z = d * p z.1 := by
      show ‖z.2‖ ^ 2 + d * p z.1 * β (‖z.2‖ ^ 2) = _
      rw [h1, norm_zero, zero_pow two_ne_zero, hβ1 0 le_rfl zero_le_one]; ring
    have h4 : 0 ≤ p z.1 := by
      rw [h3] at hz
      exact nonneg_of_mul_nonneg_right hz hd
    exact Prod.ext (crit_height hp e he he' hq hq0 hp1 hp2 h4 h2) h1
  have hGq1 : G (q, 0) = d := by
    show ‖(0 : EuclideanSpace ℝ (Fin (k + j)))‖ ^ 2 +
      d * p q * β (‖(0 : EuclideanSpace ℝ (Fin (k + j)))‖ ^ 2) = d
    rw [norm_zero, zero_pow two_ne_zero, hβ1 0 le_rfl zero_le_one, hpq]; ring
  have hreg : ∀ z, G z = 0 → mfderiv I 𝓘(ℝ, ℝ) G z ≠ 0 := by
    intro z hz hcrit
    have h1 := hGq z hz.ge hcrit
    rw [h1, hGq1] at hz
    exact hd.ne' hz
  have hK : IsCompact {z | G z ≤ 0} := by
    refine IsCompact.of_isClosed_subset (isCompact_univ.prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (k + j))) 1))
      (isClosed_le hGs.continuous continuous_const) ?_
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    have h1 := (hsmall z hz).1
    have h2 : ‖z.2‖ < 1 := by
      by_contra hlt
      push Not at hlt
      nlinarith
    simpa using h2.le
  obtain ⟨F, hF, hFout, hFin⟩ := exists_glue I hGs hΨ hK hreg hΨs hΨb
  -- behaviour outside the domain
  have hout : ∀ z, 0 < G z → ∀ᶠ w in 𝓝 z, F w = G w := by
    intro z hz
    filter_upwards [hGs.continuous.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    exact hFout w hw.le
  have hcritout : ∀ z, 0 < G z → mfderiv I 𝓘(ℝ, ℝ) F z = 0 → z = (q, 0) := by
    intro z hz hcrit
    refine hGq z hz.le ?_
    have h1 : F =ᶠ[𝓝 z] G := hout z hz
    rw [h1.mfderiv_eq] at hcrit
    exact hcrit
  refine ⟨k + j, F, ⟨hF, ?_⟩, ?_, ?_⟩
  · intro z hz
    have hz' : mfderiv I 𝓘(ℝ, ℝ) F z = 0 := hz
    rcases le_or_gt (G z) 0 with h1 | h1
    · exact (hFin z h1 hz').2
    · have h2 := hcritout z h1 hz'
      subst h2
      let Ψ₀ : M × EuclideanSpace ℝ (Fin (k + j)) →
        EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin (k + j)) := fun w => (e w.1, w.2)
      have h3 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ e q :=
        he.contMDiffAt (e.open_source.mem_nhds hq)
      have h4 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin (k + j))) ∞
          Ψ₀ (q, 0) := by
        have h5 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
            (fun w : M × EuclideanSpace ℝ (Fin (k + j)) => e w.1) (q, 0) :=
          ContMDiffAt.comp (q, (0 : EuclideanSpace ℝ (Fin (k + j)))) h3 contMDiffAt_fst
        exact h5.prodMk_space contMDiffAt_snd
      have h5 : Bijective (mfderiv I
          𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin (k + j))) Ψ₀ (q, 0)) := by
        have h6 : e.MDifferentiable 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) :=
          ⟨he.mdifferentiableOn (by simp), he'.mdifferentiableOn (by simp)⟩
        have h7 := h6.mfderiv_bijective hq
        have h8 := (h3.mdifferentiableAt (by simp)).hasMFDerivAt
        have h9 := HasMFDerivAt.comp (q, (0 : EuclideanSpace ℝ (Fin (k + j)))) h8
          (hasMFDerivAt_fst (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
            (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + j)))) (q, (0 : EuclideanSpace ℝ (Fin (k + j)))))
        have h10 : HasMFDerivAt I
            𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin (k + j))) Ψ₀ (q, 0)
            (ContinuousLinearMap.prod ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
              𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) e q).comp (ContinuousLinearMap.fst ℝ
                (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin (k + j)))))
              (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4))
                (EuclideanSpace ℝ (Fin (k + j))))) := by
          rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
          exact HasMFDerivAt.prodMk h9 (hasMFDerivAt_snd (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
            (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + j)))) (q, (0 : EuclideanSpace ℝ (Fin (k + j)))))
        have h11 : mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin (k + j)))
          Ψ₀ (q, 0) = _ := h10.mfderiv
        rw [h11]
        constructor
        · rintro ⟨a, b⟩ ⟨a', b'⟩ hab
          have h12 := congrArg Prod.fst hab
          have h13 : b = b' := congrArg Prod.snd hab
          have h14 : a = a' := h7.1 h12
          rw [h13, h14]
        · rintro ⟨a, b⟩
          obtain ⟨a', ha'⟩ := h7.2 a
          exact ⟨(a', b), Prod.ext ha' rfl⟩
      let B : (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin (k + j))) →L[ℝ]
          (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin (k + j))) →L[ℝ] ℝ :=
        (-d) • (innerSL ℝ).bilinearComp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin (k + j))))
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin (k + j))))
          + (innerSL ℝ).bilinearComp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin (k + j))))
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin (k + j))))
      have hBe : ∀ a b, B a b = -d * inner ℝ a.1 b.1 + inner ℝ a.2 b.2 := fun a b => rfl
      refine nondegenerate_of_quadratic I h4 (Prod.ext hq0 rfl) h5 B ?_ d ?_
      · intro a ha
        have h6 := ha (-a.1, a.2)
        rw [hBe, hBe] at h6
        simp only [inner_neg_left, inner_neg_right, real_inner_self_eq_norm_sq] at h6
        have h7 : 0 ≤ ‖a.1‖ ^ 2 := sq_nonneg _
        have h8 : 0 ≤ ‖a.2‖ ^ 2 := sq_nonneg _
        have h9 : 0 ≤ d * ‖a.1‖ ^ 2 := mul_nonneg hd.le h7
        have h10 : ‖a.2‖ ^ 2 = 0 := by nlinarith
        have h11 : d * ‖a.1‖ ^ 2 = 0 := by nlinarith
        have h12 : ‖a.1‖ ^ 2 = 0 := by
          rcases mul_eq_zero.mp h11 with h | h
          · exact absurd h hd.ne'
          · exact h
        exact Prod.ext (norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp h12))
          (norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp h10))
      · have h6 : ∀ᶠ w : M × EuclideanSpace ℝ (Fin (k + j)) in 𝓝 (q, 0), w.1 ∈ e.source :=
          continuousAt_fst.eventually (e.open_source.mem_nhds hq)
        have h7 : ∀ᶠ w : M × EuclideanSpace ℝ (Fin (k + j)) in 𝓝 (q, 0), ‖e w.1‖ < 3 / 2 := by
          have h8 : ContinuousAt (fun w : M × EuclideanSpace ℝ (Fin (k + j)) => ‖e w.1‖) (q, 0) :=
            (ContinuousAt.comp (f := Prod.fst) (x := (q, (0 : EuclideanSpace ℝ (Fin (k + j)))))
              (e.continuousAt hq) continuousAt_fst).norm
          refine h8.eventually (gt_mem_nhds ?_)
          show ‖e q‖ < 3 / 2
          rw [hq0, norm_zero]; norm_num
        filter_upwards [hout _ h1, hloc (q, 0) (by simp), h6, h7] with w hw1 hw2 hw3 hw4
        rw [hw1, hw2, hBe, hp1 _ hw3 hw4]
        show d * (1 - ‖e w.1‖ ^ 2) + ‖w.2‖ ^ 2 = d + (-d * inner ℝ (e w.1) (e w.1) +
          inner ℝ w.2 w.2)
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        ring
  · refine ⟨LinearMap.BilinMap.toQuadraticMap (innerₗ (EuclideanSpace ℝ (Fin (k + j)))), 2, ?_,
      by norm_num, ?_⟩
    · rw [LinearMap.BilinMap.polarBilin_toQuadraticMap]
      constructor
      · intro a ha
        have h1 := ha a
        have h2 : inner ℝ a a + inner ℝ a a = 0 := h1
        have h3 : inner ℝ a a = 0 := by linarith
        exact inner_self_eq_zero.mp h3
      · intro a ha
        have h1 := ha a
        have h2 : inner ℝ a a + inner ℝ a a = 0 := h1
        have h3 : inner ℝ a a = 0 := by linarith
        exact inner_self_eq_zero.mp h3
    · intro x v hv
      have h1 : 2 ≤ ‖v‖ ^ 2 := by nlinarith
      have h2 : G (x, v) = ‖v‖ ^ 2 := by
        show ‖v‖ ^ 2 + d * p x * β (‖v‖ ^ 2) = _
        rw [hβ2 _ h1, mul_zero, add_zero]
      rw [hFout (x, v) (by rw [h2]; positivity), h2]
      exact (real_inner_self_eq_norm_sq v).symm
  · have h1 : S_mo_238034.criticalPoints I F ⊆
        {((q, 0) : M × EuclideanSpace ℝ (Fin (k + j)))} ∪ {z | G z ≤ 0 ∧ Ψ z = 0} := by
      intro z hz
      have hz' : mfderiv I 𝓘(ℝ, ℝ) F z = 0 := hz
      rcases le_or_gt (G z) 0 with h2 | h2
      · exact Or.inr ⟨h2, (hFin z h2 hz').1⟩
      · exact Or.inl (hcritout z h2 hz')
    have h2 : {z | G z ≤ 0 ∧ Ψ z = 0}.encard ≤ 1 := by
      rw [Set.encard_le_one_iff]
      rintro a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
      have h3 : (f (a.1, π₁ a.2), π₂ a.2) = (f (b.1, π₁ b.2), π₂ b.2) :=
        hl.injective (ha0.trans hb0.symm)
      have h4 := hinj (hKU (a.1, π₁ a.2) (hstab0 a ha)) (hKU (b.1, π₁ b.2) (hstab0 b hb))
        (Prod.ext_iff.mp h3).1
      have h5 : π₂ a.2 = π₂ b.2 := (Prod.ext_iff.mp h3).2
      have h6 : a.1 = b.1 := (Prod.ext_iff.mp h4).1
      have h7 : π₁ a.2 = π₁ b.2 := (Prod.ext_iff.mp h4).2
      have h8 : a.2 - b.2 = 0 := hπ0 _ (by rw [map_sub, h7, sub_self])
        (by rw [map_sub, h5, sub_self])
      exact Prod.ext h6 (sub_eq_zero.mp h8)
    calc (S_mo_238034.criticalPoints I F).encard
        ≤ ({((q, 0) : M × EuclideanSpace ℝ (Fin (k + j)))} ∪ {z | G z ≤ 0 ∧ Ψ z = 0}).encard :=
          Set.encard_le_encard h1
      _ ≤ _ := Set.encard_union_le _ _
      _ ≤ 1 + 1 := add_le_add (by rw [Set.encard_singleton]) h2
      _ = 2 := one_add_one_eq_two

end TwoCritical

section Implicit
variable {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']

/-- A smooth map which is injective on a compact set and has invertible derivatives there has a
smooth inverse on a neighbourhood. -/
lemma exists_inverse_nhds {f : W → W'} (hf : ContDiff ℝ ∞ f) {C : Set W} (hC : IsCompact C)
    (hinj : InjOn f C) (hb : ∀ w ∈ C, Bijective (fderiv ℝ f w)) :
    ∃ (U : Set W) (σ : W' → W), IsOpen U ∧ C ⊆ U ∧ IsOpen (f '' U) ∧
      ContDiffOn ℝ ∞ σ (f '' U) ∧ ∀ w ∈ U, σ (f w) = w := by
  classical
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hloc : ∀ w, Bijective (fderiv ℝ f w) → ∃ e : OpenPartialHomeomorph W W', w ∈ e.source ∧
      (∀ x, e x = f x) ∧ ContDiffAt ℝ ∞ e.symm (f w) := by
    intro w hw
    let D : W ≃L[ℝ] W' := (LinearEquiv.ofBijective
      (fderiv ℝ f w : W →ₗ[ℝ] W') hw).toContinuousLinearEquiv
    have hD : HasFDerivAt f (D : W →L[ℝ] W') w := by
      have h1 := (hf.differentiable (by simp) w).hasFDerivAt
      have h2 : (D : W →L[ℝ] W') = fderiv ℝ f w := by ext v; rfl
      rwa [h2]
    exact ⟨hf.contDiffAt.toOpenPartialHomeomorph f hD (by simp),
      hf.contDiffAt.mem_toOpenPartialHomeomorph_source hD (by simp), fun x => rfl,
      hf.contDiffAt.to_localInverse hD (by simp)⟩
  have hopen : IsOpen {w | Bijective (fderiv ℝ f w)} := by
    have h1 := (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := W) (F := W')).preimage
      (hf.continuous_fderiv (by simp))
    convert h1 using 1
    ext w
    constructor
    · intro hw
      exact ⟨(LinearEquiv.ofBijective (fderiv ℝ f w : W →ₗ[ℝ] W') hw).toContinuousLinearEquiv,
        by ext v; rfl⟩
    · rintro ⟨D, hD⟩
      show Bijective (fderiv ℝ f w)
      rw [← hD]
      exact D.bijective
  obtain ⟨t, ht, htinj⟩ := hinj.exists_mem_nhdsSet hC (fun x _ => hf.continuous.continuousAt)
    (fun x hx => by
      obtain ⟨e, he, hef, -⟩ := hloc x (hb x hx)
      refine ⟨e.source, e.open_source.mem_nhds he, fun y hy z hz hyz => ?_⟩
      exact e.injOn hy hz (by rw [hef, hef]; exact hyz))
  set U : Set W := interior t ∩ {w | Bijective (fderiv ℝ f w)} with hU
  have hUo : IsOpen U := isOpen_interior.inter hopen
  have hCU : C ⊆ U := fun x hx => ⟨subset_interior_iff_mem_nhdsSet.mpr ht hx, hb x hx⟩
  have hUinj : InjOn f U := htinj.mono (inter_subset_left.trans interior_subset)
  let σ : W' → W := Function.invFunOn f U
  have hσ : ∀ w ∈ U, σ (f w) = w := fun w hw => hUinj.leftInvOn_invFunOn hw
  have key : ∀ w ∈ U, f '' U ∈ 𝓝 (f w) ∧ ContDiffAt ℝ ∞ σ (f w) := by
    intro w hw
    obtain ⟨e, he, hef, hes⟩ := hloc w hw.2
    have h1 : e.symm (f w) = w := by rw [← hef]; exact e.left_inv he
    have h2 : ∀ᶠ y in 𝓝 (f w), e.symm y ∈ U ∧ f (e.symm y) = y := by
      have h3 : ∀ᶠ y in 𝓝 (f w), e.symm y ∈ U := by
        apply hes.continuousAt.eventually
        rw [h1]
        exact hUo.mem_nhds hw
      have h4 : ∀ᶠ y in 𝓝 (f w), y ∈ e.target := by
        have h5 : f w ∈ e.target := by rw [← hef]; exact e.map_source he
        exact e.open_target.mem_nhds h5
      filter_upwards [h3, h4] with y hy1 hy2
      exact ⟨hy1, by rw [← hef]; exact e.right_inv hy2⟩
    refine ⟨?_, hes.congr_of_eventuallyEq ?_⟩
    · filter_upwards [h2] with y hy
      exact ⟨e.symm y, hy.1, hy.2⟩
    · filter_upwards [h2] with y hy
      have h6 := hσ _ hy.1
      rwa [hy.2] at h6
  refine ⟨U, σ, hUo, hCU, ?_, ?_, hσ⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨w, hw, rfl⟩
    exact (key w hw).1
  · rintro _ ⟨w, hw, rfl⟩
    exact (key w hw).2.contDiffWithinAt

/-- The implicit function theorem near a compact set of zeros. -/
lemma exists_implicit {ψ : W × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {C : Set W} (hC : IsCompact C)
    (h0 : ∀ p ∈ C, ψ (p, 0) = 0) (h1 : ∀ p ∈ C, fderiv ℝ ψ (p, 0) (0, 1) ≠ 0) :
    ∃ (O : Set W) (u : W → ℝ), IsOpen O ∧ C ⊆ O ∧ ContDiffOn ℝ ∞ u O ∧ (∀ p ∈ C, u p = 0) ∧
      ∀ p ∈ O, ψ (p, u p) = 0 := by
  let f : W × ℝ → W × ℝ := fun z => (z.1, ψ z)
  have hf : ContDiff ℝ ∞ f := contDiff_fst.prodMk hψ
  have hfC : ∀ p ∈ C, f (p, 0) = (p, 0) := fun p hp => by
    show (p, ψ (p, 0)) = (p, 0)
    rw [h0 p hp]
  have hb : ∀ w ∈ C ×ˢ {(0 : ℝ)}, Bijective (fderiv ℝ f w) := by
    rintro ⟨p, τ⟩ ⟨hp, hτ⟩
    have hτ' : τ = 0 := hτ
    subst hτ'
    have hp' : p ∈ C := hp
    have h2 : HasFDerivAt f ((ContinuousLinearMap.fst ℝ W ℝ).prod (fderiv ℝ ψ (p, 0))) (p, 0) :=
      hasFDerivAt_fst.prodMk (hψ.differentiable (by simp) _).hasFDerivAt
    rw [h2.fderiv]
    have hinj : Injective ((ContinuousLinearMap.fst ℝ W ℝ).prod (fderiv ℝ ψ (p, 0))) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨q, σ⟩ hq
      have h3 : q = 0 := congrArg Prod.fst hq
      have h4 : fderiv ℝ ψ (p, 0) (q, σ) = 0 := congrArg Prod.snd hq
      have h5 : ((q, σ) : W × ℝ) = σ • ((0 : W), (1 : ℝ)) := by
        rw [h3]; simp
      rw [h5, map_smul, smul_eq_mul] at h4
      rcases mul_eq_zero.mp h4 with h6 | h6
      · rw [h3, h6]; rfl
      · exact absurd h6 (h1 p hp')
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (((ContinuousLinearMap.fst ℝ W ℝ).prod
      (fderiv ℝ ψ (p, 0))) : W × ℝ →ₗ[ℝ] W × ℝ))).mp hinj⟩
  have hinj : InjOn f (C ×ˢ {(0 : ℝ)}) := by
    rintro ⟨p, τ⟩ ⟨hp, hτ⟩ ⟨p', τ'⟩ ⟨hp', hτ'⟩ h
    have h2 : τ = 0 := hτ
    have h3 : τ' = 0 := hτ'
    have h4 : p = p' := congrArg Prod.fst h
    rw [h2, h3, h4]
  obtain ⟨U, σ, hU, hCU, hfU, hσs, hσ⟩ :=
    exists_inverse_nhds hf (hC.prod isCompact_singleton) hinj hb
  have hmem : ∀ p ∈ C, ((p, 0) : W × ℝ) ∈ U := fun p hp => hCU ⟨hp, rfl⟩
  refine ⟨(fun p => ((p, 0) : W × ℝ)) ⁻¹' (f '' U), fun p => (σ (p, 0)).2, ?_, ?_, ?_, ?_, ?_⟩
  · exact hfU.preimage (by fun_prop)
  · intro p hp
    exact ⟨(p, 0), hmem p hp, hfC p hp⟩
  · have h2 : ContDiffOn ℝ ∞ (fun p : W => ((p, 0) : W × ℝ))
        ((fun p => ((p, 0) : W × ℝ)) ⁻¹' (f '' U)) :=
      (contDiff_id.prodMk contDiff_const).contDiffOn
    exact contDiff_snd.comp_contDiffOn (hσs.comp h2 fun p hp => hp)
  · intro p hp
    have h2 := hσ _ (hmem p hp)
    rw [hfC p hp] at h2
    show (σ (p, 0)).2 = 0
    rw [h2]
  · rintro p ⟨⟨p', τ⟩, hz, hzp⟩
    have h2 : p' = p := congrArg Prod.fst hzp
    have h3 : ψ (p', τ) = 0 := congrArg Prod.snd hzp
    have h4 := hσ _ hz
    rw [hzp] at h4
    show ψ (p, (σ (p, 0)).2) = 0
    rw [h4, ← h2]
    exact h3

end Implicit

section Isotopy
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A regular sublevel set does not change under a small change of the function. -/
lemma sublevel_local {a k : V → ℝ} (ha : ContDiff ℝ ∞ a) (hk : ContDiff ℝ ∞ k) {R : ℝ}
    (haR : ∀ v, R ≤ ‖v‖ → 0 < a v) (hreg : ∀ v, a v = 0 → fderiv ℝ a v ≠ 0) :
    ∃ ε > 0, ∀ s : ℝ, |s| < ε → (∀ v, R ≤ ‖v‖ → 0 < a v + s * k v) →
      ∃ Φ : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V, ∀ v, a v ≤ 0 ↔ a (Φ v) + s * k (Φ v) ≤ 0 := by
  classical
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨T, hT, -⟩ := exists_riesz (E := V)
  have hda : ContDiff ℝ ∞ (fderiv ℝ a) := ha.fderiv_right (by simp)
  let Y : V → V := fun v => T (fderiv ℝ a v)
  have hY : ContDiff ℝ ∞ Y := T.contDiff.comp hda
  -- the zero set and its neighbourhoods
  have hZc : IsClosed {v | a v = 0} := isClosed_eq ha.continuous continuous_const
  have hZb : {v | a v = 0} ⊆ Metric.ball (0 : V) R := by
    intro v hv
    by_contra hlt
    have h1 : R ≤ ‖v‖ := by simpa using hlt
    exact (haR v h1).ne' hv
  have hZ : IsCompact {v | a v = 0} :=
    (isCompact_closedBall (0 : V) R).of_isClosed_subset hZc (hZb.trans Metric.ball_subset_closedBall)
  have hNo : IsOpen ({v | fderiv ℝ a v ≠ 0} ∩ Metric.ball (0 : V) R) :=
    (isOpen_ne_fun hda.continuous continuous_const).inter Metric.isOpen_ball
  obtain ⟨Z', hZ', hZZ', hZ'N⟩ := exists_compact_between hZ hNo fun v hv => ⟨hreg v hv, hZb hv⟩
  obtain ⟨Z₁, hZ₁, hZZ₁, hZ₁Z'⟩ := exists_compact_between hZ isOpen_interior hZZ'
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, V)
    hZc hZZ₁
  have hχs : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  obtain ⟨N₁, hN₁o, hZN₁, hN₁⟩ := mem_nhdsSet_iff_exists.mp hχ1
  have hN₁Z₁ : N₁ ⊆ Z₁ := by
    intro v hv
    by_contra hlt
    have h1 : χ v = 1 := hN₁ hv
    rw [hχ0 v hlt] at h1
    norm_num at h1
  have hZ₁R : ∀ v ∈ Z₁, ‖v‖ < R := fun v hv => by
    simpa using (hZ'N (interior_subset (hZ₁Z' hv))).2
  -- the implicit function
  let ψ : (ℝ × V) × ℝ → ℝ := fun z =>
    a (z.1.2 + z.2 • Y z.1.2) + z.1.1 * k (z.1.2 + z.2 • Y z.1.2) - a z.1.2
  have hψ : ContDiff ℝ ∞ ψ := by
    have h1 : ContDiff ℝ ∞ (fun z : (ℝ × V) × ℝ => z.1.2 + z.2 • Y z.1.2) :=
      (contDiff_snd.comp contDiff_fst).add
        (contDiff_snd.smul (hY.comp (contDiff_snd.comp contDiff_fst)))
    exact ((ha.comp h1).add ((contDiff_fst.comp contDiff_fst).mul (hk.comp h1))).sub
      (ha.comp (contDiff_snd.comp contDiff_fst))
  obtain ⟨O, u, hO, hCO, hu, hu0, huψ⟩ := exists_implicit hψ
    (C := {(0 : ℝ)} ×ˢ Z') (isCompact_singleton.prod hZ') (by
      rintro ⟨s, v⟩ ⟨hs, hv⟩
      have hs' : s = 0 := hs
      subst hs'
      show a (v + (0 : ℝ) • Y v) + 0 * k (v + (0 : ℝ) • Y v) - a v = 0
      rw [zero_smul, add_zero]; ring) (by
      rintro ⟨s, v⟩ ⟨hs, hv⟩
      have hs' : s = 0 := hs
      subst hs'
      have hv' : v ∈ Z' := hv
      have h1 : HasDerivAt (fun τ : ℝ => (((0 : ℝ), v), τ)) (((0 : ℝ), (0 : V)), (1 : ℝ)) 0 :=
        (hasDerivAt_const (0 : ℝ) ((0 : ℝ), v)).prodMk (hasDerivAt_id 0)
      have h2 := ((hψ.differentiable (by simp) (((0 : ℝ), v), 0)).hasFDerivAt).comp_hasDerivAt
        (0 : ℝ) h1
      have h3 : HasDerivAt (fun τ : ℝ => a (v + τ • Y v)) (fderiv ℝ a v (Y v)) 0 := by
        have h4 : HasDerivAt (fun τ : ℝ => v + τ • Y v) (Y v) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Y v)).const_add v
        have h5 : HasFDerivAt a (fderiv ℝ a v) (v + (0 : ℝ) • Y v) := by
          rw [zero_smul, add_zero]
          exact (ha.differentiable (by simp) v).hasFDerivAt
        exact h5.comp_hasDerivAt (0 : ℝ) h4
      have h6 : HasDerivAt (fun τ : ℝ => ψ (((0 : ℝ), v), τ)) (fderiv ℝ a v (Y v)) 0 := by
        have h7 := h3.sub_const (a v)
        refine h7.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
        show a (v + τ • Y v) + 0 * k (v + τ • Y v) - a v = a (v + τ • Y v) - a v
        ring
      have h8 := h2.unique h6
      have h9 : fderiv ℝ ψ (((0 : ℝ), v), 0) ((0 : ℝ × V), (1 : ℝ)) = fderiv ℝ a v (Y v) := h8
      rw [h9]
      have h10 : fderiv ℝ a v (Y v) = ‖fderiv ℝ a v‖ * ‖fderiv ℝ a v‖ := hT _
      rw [h10]
      exact mul_ne_zero (norm_ne_zero_iff.mpr (hZ'N hv').1) (norm_ne_zero_iff.mpr (hZ'N hv').1))
  -- the displacement
  let w : ℝ × V → V := fun p => (χ p.2 * u p) • Y p.2
  have hw : ContDiffOn ℝ ∞ w O :=
    ((hχs.comp contDiff_snd).contDiffOn.mul hu).smul (hY.comp contDiff_snd).contDiffOn
  let D : ℝ × V → (V →L[ℝ] V) := fun p => (fderiv ℝ w p).comp (ContinuousLinearMap.inr ℝ ℝ V)
  have hD : ContinuousOn D O :=
    (hw.continuousOn_fderiv_of_isOpen hO (by simp)).clm_comp continuousOn_const
  have hDs : ∀ p ∈ O, HasFDerivAt (fun v => w (p.1, v)) (D p) p.2 := by
    rintro ⟨s, v⟩ hp
    have h1 : HasFDerivAt w (fderiv ℝ w (s, v)) (s, v) :=
      ((hw.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun v' : V => ((s, v') : ℝ × V)) (ContinuousLinearMap.inr ℝ ℝ V) v :=
      hasFDerivAt_prodMk_right s v
    exact HasFDerivAt.comp v h1 h2
  have hw0 : ∀ v ∈ Z₁, w (0, v) = 0 ∧ D (0, v) = 0 := by
    intro v hv
    have hv' : v ∈ interior Z' := hZ₁Z' hv
    have h1 : ∀ v' ∈ Z', w (0, v') = 0 := by
      intro v' hv'
      show (χ v' * u (0, v')) • Y v' = 0
      rw [hu0 (0, v') ⟨rfl, hv'⟩, mul_zero, zero_smul]
    refine ⟨h1 v (interior_subset hv'), ?_⟩
    have h2 := hDs (0, v) (hCO ⟨rfl, interior_subset hv'⟩)
    have h3 : HasFDerivAt (fun v' => w (0, v')) (0 : V →L[ℝ] V) v := by
      refine (hasFDerivAt_const (0 : V) v).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_interior.mem_nhds hv'] with v' hv'
      exact h1 v' (interior_subset hv')
    exact h2.unique h3
  -- lower bounds away from the zero set
  obtain ⟨c, hc, hca⟩ : ∃ c > 0, ∀ v ∈ Metric.closedBall (0 : V) R \ N₁, c ≤ |a v| := by
    obtain ⟨c, hc, hca⟩ := ((isCompact_closedBall (0 : V) R).diff hN₁o).exists_forall_le'
      (f := fun v => |a v|) (a := 0) ha.continuous.abs.continuousOn (by
        rintro v ⟨-, hv⟩
        exact abs_pos.mpr fun h => hv (hZN₁ h))
    exact ⟨c, hc, hca⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ v ∈ Metric.closedBall (0 : V) R, ‖k v‖ ≤ B :=
    (isCompact_closedBall (0 : V) R).exists_bound_of_continuousOn hk.continuous.continuousOn
  -- the good set of parameters
  let good : Set (ℝ × V) := {p | p ∈ O ∧ ‖D p‖ < 1 / 2 ∧
    |a (p.2 + w p) + p.1 * k (p.2 + w p) - a p.2| < c}
  have hgood : IsOpen good := by
    have h1 : ContinuousOn (fun p : ℝ × V =>
        (‖D p‖, |a (p.2 + w p) + p.1 * k (p.2 + w p) - a p.2|)) O := by
      have h2 : ContinuousOn (fun p : ℝ × V => p.2 + w p) O :=
        continuous_snd.continuousOn.add hw.continuousOn
      exact hD.norm.prodMk ((((ha.continuous.comp_continuousOn h2).add
        (continuous_fst.continuousOn.mul (hk.continuous.comp_continuousOn h2))).sub
        (ha.continuous.comp continuous_snd).continuousOn).abs)
    have h3 := h1.isOpen_inter_preimage hO ((isOpen_Iio (a := (1 / 2 : ℝ))).prod
      (isOpen_Iio (a := c)))
    exact h3
  have hgood0 : {(0 : ℝ)} ×ˢ Z₁ ⊆ good := by
    rintro ⟨s, v⟩ ⟨hs, hv⟩
    have hs' : s = 0 := hs
    subst hs'
    obtain ⟨h1, h2⟩ := hw0 v hv
    refine ⟨hCO ⟨rfl, interior_subset (hZ₁Z' hv)⟩, ?_, ?_⟩
    · rw [h2, norm_zero]; norm_num
    · show |a (v + w (0, v)) + 0 * k (v + w (0, v)) - a v| < c
      rw [h1, add_zero, zero_mul, add_zero, sub_self, abs_zero]
      exact hc
  obtain ⟨A, S, hA, hS, h0A, hZS, hAS⟩ := generalized_tube_lemma isCompact_singleton hZ₁ hgood hgood0
  obtain ⟨ε₁, hε₁, hεA⟩ := Metric.isOpen_iff.mp hA 0 (h0A rfl)
  have hB0 : 0 ≤ |B| := abs_nonneg B
  refine ⟨min ε₁ (c / (|B| + 1)), lt_min hε₁ (by positivity), fun s hs hsR => ?_⟩
  have hsg : ∀ v ∈ Z₁, (s, v) ∈ good := fun v hv =>
    hAS ⟨hεA (by simpa using hs.trans_le (min_le_left _ _)), hZS hv⟩
  have hsk : ∀ v, ‖v‖ ≤ R → |s * k v| < c := by
    intro v hv
    have h1 : |k v| ≤ |B| := (hB v (by simpa using hv)).trans (le_abs_self B)
    have h2 : |s| < c / (|B| + 1) := hs.trans_le (min_le_right _ _)
    have h3 : |s| * (|B| + 1) < c := by rwa [lt_div_iff₀ (by positivity)] at h2
    rw [abs_mul]
    nlinarith [abs_nonneg s, abs_nonneg (k v)]
  have hwout : ∀ v ∉ Z₁, w (s, v) = 0 := by
    intro v hv
    show (χ v * u (s, v)) • Y v = 0
    rw [hχ0 v hv, zero_mul, zero_smul]
  have hwev : ∀ v ∉ Z₁, (fun v' => w (s, v')) =ᶠ[𝓝 v] fun _ => 0 := by
    intro v hv
    filter_upwards [hZ₁.isClosed.isOpen_compl.mem_nhds hv] with v' hv'
    exact hwout v' hv'
  have hws : ContDiff ℝ ∞ (fun v => w (s, v)) := by
    rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : v ∈ Z₁
    · have h1 : ContDiffAt ℝ ∞ w (s, v) := hw.contDiffAt (hO.mem_nhds (hsg v hv).1)
      exact ContDiffAt.comp v h1 (contDiff_const.prodMk contDiff_id).contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq (hwev v hv)
  have hwb : ∀ v, ‖fderiv ℝ (fun v => w (s, v)) v‖ ≤ 1 / 2 := by
    intro v
    by_cases hv : v ∈ Z₁
    · rw [(hDs (s, v) (hsg v hv).1).fderiv]
      exact (hsg v hv).2.1.le
    · rw [(hwev v hv).fderiv_eq]
      simp
  obtain ⟨Φ, hΦ⟩ := exists_diffeo_of_small hws hwb
  refine ⟨Φ, fun v => ?_⟩
  rw [hΦ v]
  by_cases hvN : v ∈ N₁
  · have h1 : ψ ((s, v), u (s, v)) = 0 := huψ (s, v) (hsg v (hN₁Z₁ hvN)).1
    have h2 : w (s, v) = u (s, v) • Y v := by
      show (χ v * u (s, v)) • Y v = _
      rw [show χ v = 1 from hN₁ hvN, one_mul]
    have h3 : a (v + u (s, v) • Y v) + s * k (v + u (s, v) • Y v) - a v = 0 := h1
    rw [h2]
    constructor <;> intro h <;> linarith
  · rcases lt_or_ge ‖v‖ R with hvR | hvR
    · have h1 : c ≤ |a v| := hca v ⟨by simpa using hvR.le, hvN⟩
      have h2 : |a (v + w (s, v)) + s * k (v + w (s, v)) - a v| < c := by
        by_cases hv : v ∈ Z₁
        · exact (hsg v hv).2.2
        · rw [hwout v hv, add_zero]
          have := hsk v hvR.le
          have h3 : a v + s * k v - a v = s * k v := by ring
          rwa [h3]
      have h3 := h2.trans_le h1
      rcases le_or_gt (a v) 0 with h4 | h4
      · rw [abs_of_nonpos h4] at h3
        have := (abs_lt.mp h3).2
        exact ⟨fun _ => by linarith, fun _ => h4⟩
      · rw [abs_of_pos h4] at h3
        have := (abs_lt.mp h3).1
        exact ⟨fun h => absurd h (not_le.mpr h4), fun h => by linarith⟩
    · have hv : v ∉ Z₁ := fun hv => (hZ₁R v hv).not_ge hvR
      rw [hwout v hv, add_zero]
      exact ⟨fun h => absurd h (not_le.mpr (haR v hvR)),
        fun h => absurd h (not_le.mpr (hsR v hvR))⟩

/-- A path of functions with regular zero sets does not change the sublevel set. -/
lemma sublevel_isotopy {f₀ f₁ : V → ℝ} (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) {R : ℝ}
    (hR : ∀ v, R ≤ ‖v‖ → 0 < f₀ v ∧ 0 < f₁ v)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, (1 - s) * f₀ v + s * f₁ v = 0 →
      ∃ X, 0 < fderiv ℝ f₀ v X ∧ 0 < fderiv ℝ f₁ v X) :
    ∃ Φ : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V, ∀ v, f₀ v ≤ 0 ↔ f₁ (Φ v) ≤ 0 := by
  let h : ℝ → V → ℝ := fun s v => (1 - s) * f₀ v + s * f₁ v
  have hh : ∀ s, ContDiff ℝ ∞ (h s) := fun s =>
    (contDiff_const.mul h₀).add (contDiff_const.mul h₁)
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, 0 < x → 0 < y → 0 < (1 - s) * x + s * y := by
    intro s hs x y hx hy
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0]; linarith
    · have h1 : 0 < s * y := mul_pos h0 hy
      have h2 : 0 ≤ (1 - s) * x := mul_nonneg (by linarith [hs.2]) hx.le
      linarith
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, h s v = 0 → fderiv ℝ (h s) v ≠ 0 := by
    intro s hs v hv h0
    obtain ⟨X, hX0, hX1⟩ := hreg s hs v hv
    have h2 : HasFDerivAt (h s) ((1 - s) • fderiv ℝ f₀ v + s • fderiv ℝ f₁ v) v :=
      ((h₀.differentiable (by simp) v).hasFDerivAt.const_mul (1 - s)).add
        ((h₁.differentiable (by simp) v).hasFDerivAt.const_mul s)
    rw [h2.fderiv] at h0
    have h3 := congrArg (fun L : V →L[ℝ] ℝ => L X) h0
    have h4 : (1 - s) * fderiv ℝ f₀ v X + s * fderiv ℝ f₁ v X = 0 := h3
    exact (hpos s hs _ _ hX0 hX1).ne' h4
  have key : ∃ Φ : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V, ∀ v, h 0 v ≤ 0 ↔ h 1 (Φ v) ≤ 0 := by
    refine (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).induction₂
      (fun s t => ∃ Φ : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V, ∀ v, h s v ≤ 0 ↔ h t (Φ v) ≤ 0)
      ?_ ?_ ?_ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    · intro s hs
      obtain ⟨ε, hε, hloc⟩ := sublevel_local (hh s) (h₁.sub h₀) (R := R)
        (fun v hv => hpos s hs _ _ (hR v hv).1 (hR v hv).2) (hd s hs)
      have h1 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] s, t ∈ Metric.ball s ε :=
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hε)
      filter_upwards [h1, self_mem_nhdsWithin] with t ht ht'
      have h2 : ∀ v, h s v + (t - s) * (f₁ v - f₀ v) = h t v := by
        intro v
        show (1 - s) * f₀ v + s * f₁ v + (t - s) * (f₁ v - f₀ v) = (1 - t) * f₀ v + t * f₁ v
        ring
      obtain ⟨Φ, hΦ⟩ := hloc (t - s) (by simpa [Real.dist_eq] using ht) (fun v hv => by
        show 0 < h s v + (t - s) * (f₁ v - f₀ v)
        rw [h2]
        exact hpos t ht' _ _ (hR v hv).1 (hR v hv).2)
      refine ⟨Φ, fun v => ?_⟩
      rw [← h2]
      exact hΦ v
    · rintro s t r - - - ⟨Φ, hΦ⟩ ⟨Ψ, hΨ⟩
      exact ⟨Φ.trans Ψ, fun v => (hΦ v).trans (hΨ (Φ v))⟩
    · rintro s t - - ⟨Φ, hΦ⟩
      refine ⟨Φ.symm, fun v => ?_⟩
      have h1 := hΦ (Φ.symm v)
      rw [Φ.apply_symm_apply] at h1
      exact h1.symm
  obtain ⟨Φ, hΦ⟩ := key
  refine ⟨Φ, fun v => ?_⟩
  have h1 := hΦ v
  have h2 : ∀ v, h 0 v = f₀ v := fun v => by
    show (1 - 0) * f₀ v + 0 * f₁ v = f₀ v
    ring
  have h3 : ∀ v, h 1 v = f₁ v := fun v => by
    show (1 - 1) * f₀ v + 1 * f₁ v = f₁ v
    ring
  rwa [h2, h3] at h1

end Isotopy

section Smoothing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open MeasureTheory in
/-- Smoothing by averaging keeps bounds and growth rates. -/
lemma exists_smoothing {f : V → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ f' : V → ℝ, ContDiff ℝ ∞ f' ∧
      (∀ v c, (∀ u ∈ Metric.ball v ε, c ≤ f u) → c ≤ f' v) ∧
      (∀ v c, (∀ u ∈ Metric.ball v ε, f u ≤ c) → f' v ≤ c) ∧
      ∀ v X c, (∀ u ∈ Metric.ball v ε, ∀ t : ℝ, 0 ≤ t → t ≤ ε → f u + c * t ≤ f (u + t • X)) →
        c ≤ fderiv ℝ f' v X := by
  classical
  borelize V
  let μ : Measure V := Measure.addHaar
  let φ : ContDiffBump (0 : V) := ⟨ε / 2, ε, by positivity, by linarith⟩
  let ψ : V → ℝ := φ.normed μ
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x => φ.nonneg_normed x
  have hψ1 : ∫ x, ψ x ∂μ = 1 := φ.integral_normed
  have hψc : HasCompactSupport ψ := φ.hasCompactSupport_normed
  have hψs : ContDiff ℝ ∞ ψ := φ.contDiff_normed
  have hψb : ∀ x, x ∉ Metric.ball (0 : V) ε → ψ x = 0 := by
    intro x hx
    have h1 : support ψ = Metric.ball (0 : V) ε := φ.support_normed_eq
    by_contra h2
    exact hx (h1 ▸ h2)
  have hint : ∀ h : V → ℝ, Continuous h → Integrable (fun x => ψ x * h x) μ := by
    intro h hh
    exact (hψs.continuous.mul hh).integrable_of_hasCompactSupport hψc.mul_right
  have hcont : ∀ v, Continuous fun x => f (v - x) := fun v => hf.comp (continuous_const.sub continuous_id)
  let f' : V → ℝ := fun v => ∫ x, ψ x * f (v - x) ∂μ
  have hsm : ContDiff ℝ ∞ f' := by
    have h1 := hψc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (n := ⊤) hψs
      (hf.locallyIntegrable (μ := μ))
    exact h1
  have hball : ∀ v x, x ∈ Metric.ball (0 : V) ε → v - x ∈ Metric.ball v ε := by
    intro v x hx
    simpa [dist_eq_norm] using hx
  refine ⟨f', hsm, ?_, ?_, ?_⟩
  · intro v c hc
    have h1 : ∫ x, ψ x * c ∂μ ≤ ∫ x, ψ x * f (v - x) ∂μ := by
      refine integral_mono (hint _ continuous_const) (hint _ (hcont v)) fun x => ?_
      by_cases hx : x ∈ Metric.ball (0 : V) ε
      · exact mul_le_mul_of_nonneg_left (hc _ (hball v x hx)) (hψ0 x)
      · simp [hψb x hx]
    rw [integral_mul_const, hψ1, one_mul] at h1
    exact h1
  · intro v c hc
    have h1 : ∫ x, ψ x * f (v - x) ∂μ ≤ ∫ x, ψ x * c ∂μ := by
      refine integral_mono (hint _ (hcont v)) (hint _ continuous_const) fun x => ?_
      by_cases hx : x ∈ Metric.ball (0 : V) ε
      · exact mul_le_mul_of_nonneg_left (hc _ (hball v x hx)) (hψ0 x)
      · simp [hψb x hx]
    rw [integral_mul_const, hψ1, one_mul] at h1
    exact h1
  · intro v X c hc
    have h1 : ∀ t : ℝ, 0 ≤ t → t ≤ ε → f' v + c * t ≤ f' (v + t • X) := by
      intro t ht0 ht1
      have h2 : ∫ x, ψ x * (f (v - x) + c * t) ∂μ ≤ ∫ x, ψ x * f (v + t • X - x) ∂μ := by
        refine integral_mono (hint _ ((hcont v).add continuous_const)) (hint _ (hcont _)) fun x => ?_
        by_cases hx : x ∈ Metric.ball (0 : V) ε
        · have h3 := hc _ (hball v x hx) t ht0 ht1
          have h4 : v - x + t • X = v + t • X - x := by abel
          rw [h4] at h3
          exact mul_le_mul_of_nonneg_left h3 (hψ0 x)
        · simp [hψb x hx]
      have h5 : ∫ x, ψ x * (f (v - x) + c * t) ∂μ = f' v + c * t := by
        have h6 : ∀ x, ψ x * (f (v - x) + c * t) = ψ x * f (v - x) + ψ x * (c * t) := fun x => by ring
        simp_rw [h6]
        rw [integral_add (hint _ (hcont v)) (hint _ continuous_const), integral_mul_const, hψ1, one_mul]
      rw [h5] at h2
      exact h2
    have h7 : HasDerivAt (fun t : ℝ => f' (v + t • X)) (fderiv ℝ f' v X) 0 := by
      have h8 : HasDerivAt (fun t : ℝ => v + t • X) X 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add v
      have h9 : HasFDerivAt f' (fderiv ℝ f' v) (v + (0 : ℝ) • X) := by
        rw [zero_smul, add_zero]
        exact (hsm.differentiable (by simp) v).hasFDerivAt
      exact h9.comp_hasDerivAt (0 : ℝ) h8
    have h10 := h7.tendsto_slope_zero_right
    refine ge_of_tendsto h10 ?_
    have h11 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < ε := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)
    filter_upwards [h11, self_mem_nhdsWithin] with t ht1 ht0
    have ht0' : 0 < t := ht0
    have h12 := h1 t ht0'.le ht1.le
    rw [zero_add, zero_smul, add_zero, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ ht0']
    linarith

/-- A function with positive derivative in a direction grows along that direction. -/
lemma growth_of_fderiv_pos {f : V → ℝ} (hf : ContDiff ℝ ∞ f) {v X : V} (hX : 0 < fderiv ℝ f v X) :
    ∃ δ > 0, ∃ c > 0, ∀ u ∈ Metric.ball v δ, ∀ t : ℝ, 0 ≤ t → t ≤ δ →
      f u + c * t ≤ f (u + t • X) := by
  have hd : Continuous fun u => fderiv ℝ f u X :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  set c := fderiv ℝ f v X / 2 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨η, hη, hηc⟩ := Metric.eventually_nhds_iff_ball.mp
    (hd.continuousAt.eventually (lt_mem_nhds (show c < fderiv ℝ f v X by linarith)))
  refine ⟨η / (2 * (1 + ‖X‖)), by positivity, c, hc0, fun u hu t ht0 ht1 => ?_⟩
  have hδ : η / (2 * (1 + ‖X‖)) * (1 + ‖X‖) = η / 2 := by
    field_simp
  have hmem : ∀ s ∈ Icc (0 : ℝ) t, u + s • X ∈ Metric.ball v η := by
    intro s hs
    rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
    have h1 : u + s • X - v = (u - v) + s • X := by abel
    rw [h1]
    calc ‖(u - v) + s • X‖ ≤ ‖u - v‖ + ‖s • X‖ := norm_add_le _ _
      _ = ‖u - v‖ + s * ‖X‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      _ ≤ η / (2 * (1 + ‖X‖)) + η / (2 * (1 + ‖X‖)) * ‖X‖ := by
          have h2 : s ≤ η / (2 * (1 + ‖X‖)) := hs.2.trans ht1
          have h3 : s * ‖X‖ ≤ η / (2 * (1 + ‖X‖)) * ‖X‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
          linarith
      _ = η / 2 := by rw [← hδ]; ring
      _ < η := by linarith
  have hder : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (u + s • X)) (fderiv ℝ f (u + s • X) X) s := by
    intro s
    have h8 : HasDerivAt (fun t : ℝ => u + t • X) X s := by
      simpa using ((hasDerivAt_id s).smul_const X).const_add u
    exact ((hf.differentiable (by simp) (u + s • X)).hasFDerivAt).comp_hasDerivAt s h8
  have h4 := (convex_Icc (0 : ℝ) t).mul_sub_le_image_sub_of_le_deriv (f := fun s : ℝ => f (u + s • X))
    (C := c) (fun s _ => (hder s).continuousAt.continuousWithinAt)
    (fun s _ => (hder s).differentiableAt.differentiableWithinAt) (fun s hs => by
      rw [(hder s).deriv]
      exact (hηc _ (hmem s (interior_subset hs))).le) 0 (left_mem_Icc.mpr ht0) t
    (right_mem_Icc.mpr ht0) ht0
  simp only [zero_smul, add_zero, sub_zero] at h4
  linarith

end Smoothing

section Relation
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Two functions with common directions of growth have equivalent smoothings. -/
lemma isotopic_of_near {f g : V → ℝ} (hf : Continuous f) (hg : Continuous g) {R c₀ : ℝ}
    (hc₀ : 0 < c₀) (hfar : ∀ v, R ≤ ‖v‖ → c₀ ≤ f v ∧ c₀ ≤ g v)
    (hdir : ∀ v, min (f v) (g v) ≤ 0 → 0 ≤ max (f v) (g v) → ∃ X : V, ∃ δ > 0, ∃ c > 0,
      ∀ u ∈ Metric.ball v δ, ∀ t : ℝ, 0 ≤ t → t ≤ δ →
        f u + c * t ≤ f (u + t • X) ∧ g u + c * t ≤ g (u + t • X)) :
    ∃ ε > 0, ∀ f' g' : V → ℝ, ContDiff ℝ ∞ f' → ContDiff ℝ ∞ g' →
      (∀ v c, (∀ u ∈ Metric.ball v ε, c ≤ f u) → c ≤ f' v) →
      (∀ v c, (∀ u ∈ Metric.ball v ε, f u ≤ c) → f' v ≤ c) →
      (∀ v X c, (∀ u ∈ Metric.ball v ε, ∀ t : ℝ, 0 ≤ t → t ≤ ε → f u + c * t ≤ f (u + t • X)) →
        c ≤ fderiv ℝ f' v X) →
      (∀ v c, (∀ u ∈ Metric.ball v ε, c ≤ g u) → c ≤ g' v) →
      (∀ v c, (∀ u ∈ Metric.ball v ε, g u ≤ c) → g' v ≤ c) →
      (∀ v X c, (∀ u ∈ Metric.ball v ε, ∀ t : ℝ, 0 ≤ t → t ≤ ε → g u + c * t ≤ g (u + t • X)) →
        c ≤ fderiv ℝ g' v X) →
      ∃ Φ : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V, ∀ v, f' v ≤ 0 ↔ g' (Φ v) ≤ 0 := by
  classical
  have hmin : Continuous fun v => min (f v) (g v) := hf.min hg
  have hmax : Continuous fun v => max (f v) (g v) := hf.max hg
  set Q : Set V := {v | min (f v) (g v) ≤ 0} ∩ {v | 0 ≤ max (f v) (g v)} with hQdef
  have hQ : IsCompact Q := by
    refine (isCompact_closedBall (0 : V) R).of_isClosed_subset
      ((isClosed_le hmin continuous_const).inter (isClosed_le continuous_const hmax)) ?_
    rintro v ⟨hv, -⟩
    by_contra hlt
    have h1 : R ≤ ‖v‖ := by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hlt
      exact hlt.le
    have h2 : c₀ ≤ min (f v) (g v) := le_min (hfar v h1).1 (hfar v h1).2
    have h3 : min (f v) (g v) ≤ 0 := hv
    linarith
  obtain ⟨δ, hδ, hgr⟩ : ∃ δ > 0, ∀ v ∈ Q, ∃ X : V, ∃ c > 0,
      ∀ u ∈ Metric.ball v δ, ∀ t : ℝ, 0 ≤ t → t ≤ δ →
        f u + c * t ≤ f (u + t • X) ∧ g u + c * t ≤ g (u + t • X) := by
    refine hQ.induction_on (p := fun s => ∃ δ > 0, ∀ v ∈ s, ∃ X : V, ∃ c > 0,
      ∀ u ∈ Metric.ball v δ, ∀ t : ℝ, 0 ≤ t → t ≤ δ →
        f u + c * t ≤ f (u + t • X) ∧ g u + c * t ≤ g (u + t • X)) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, fun v hv => absurd hv (notMem_empty v)⟩
    · rintro s t hst ⟨δ, hδ, h⟩
      exact ⟨δ, hδ, fun v hv => h v (hst hv)⟩
    · rintro s t ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩
      refine ⟨min δ δ', lt_min hδ hδ', ?_⟩
      rintro v (hv | hv)
      · obtain ⟨X, c, hc, hX⟩ := h v hv
        exact ⟨X, c, hc, fun u hu t ht0 ht1 => hX u (Metric.ball_subset_ball (min_le_left _ _) hu) t
          ht0 (ht1.trans (min_le_left _ _))⟩
      · obtain ⟨X, c, hc, hX⟩ := h' v hv
        exact ⟨X, c, hc, fun u hu t ht0 ht1 => hX u (Metric.ball_subset_ball (min_le_right _ _) hu) t
          ht0 (ht1.trans (min_le_right _ _))⟩
    · rintro v ⟨hv1, hv2⟩
      obtain ⟨X, δ, hδ, c, hc, hX⟩ := hdir v hv1 hv2
      refine ⟨Metric.ball v (δ / 2), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds v (by positivity)),
        δ / 2, by positivity, fun v' hv' => ⟨X, c, hc, fun u hu t ht0 ht1 => hX u ?_ t ht0
          (by linarith)⟩⟩
      rw [Metric.mem_ball] at hu hv' ⊢
      linarith [dist_triangle u v' v]
  set P : Set V := Metric.closedBall (0 : V) (R + 1) \ Metric.thickening (δ / 2) Q with hP
  have hPc : IsCompact P := (isCompact_closedBall (0 : V) (R + 1)).diff Metric.isOpen_thickening
  obtain ⟨c₁, hc₁, hm⟩ : ∃ c₁ > 0, ∀ v ∈ P, c₁ ≤ max (min (f v) (g v)) (-(max (f v) (g v))) := by
    obtain ⟨c₁, hc₁, h⟩ := hPc.exists_forall_le'
      (f := fun v => max (min (f v) (g v)) (-(max (f v) (g v)))) (a := 0)
      (hmin.max hmax.neg).continuousOn (by
        rintro v ⟨-, hv⟩
        by_contra hlt
        push Not at hlt
        have h1 := max_le_iff.mp hlt
        exact hv (Metric.self_subset_thickening (by positivity) Q ⟨h1.1, by
          show 0 ≤ max (f v) (g v)
          linarith [h1.2]⟩))
    exact ⟨c₁, hc₁, h⟩
  have huc : ∀ h : V → ℝ, Continuous h → ∃ η > 0, η ≤ 1 ∧ ∀ v ∈ Metric.closedBall (0 : V) (R + 1),
      ∀ u ∈ Metric.ball v η, |h u - h v| ≤ c₁ / 2 := by
    intro h hh
    have h1 := (isCompact_closedBall (0 : V) (R + 2)).uniformContinuousOn_of_continuous hh.continuousOn
    obtain ⟨η, hη, h2⟩ := Metric.uniformContinuousOn_iff.mp h1 (c₁ / 2) (by positivity)
    refine ⟨min η 1, lt_min hη one_pos, min_le_right _ _, fun v hv u hu => ?_⟩
    have hu1 : dist u v < η := lt_of_lt_of_le hu (min_le_left _ _)
    have hu2 : dist u v < 1 := lt_of_lt_of_le hu (min_le_right _ _)
    rw [Metric.mem_closedBall] at hv
    have h3 := h2 u (by rw [Metric.mem_closedBall]; linarith [dist_triangle u v 0]) v
      (by rw [Metric.mem_closedBall]; linarith) hu1
    rw [Real.dist_eq] at h3
    exact h3.le
  obtain ⟨η₁, hη₁, hη₁1, hu₁⟩ := huc f hf
  obtain ⟨η₂, hη₂, hη₂1, hu₂⟩ := huc g hg
  refine ⟨min (δ / 2) (min η₁ η₂), lt_min (by positivity) (lt_min hη₁ hη₂), ?_⟩
  intro f' g' hf' hg' f1 f2 f3 g1 g2 g3
  set ε := min (δ / 2) (min η₁ η₂) with hεdef
  have hε1 : ε ≤ δ / 2 := min_le_left _ _
  have hε2 : ε ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ η₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hout : ∀ v, R + 1 ≤ ‖v‖ → 0 < f' v ∧ 0 < g' v := by
    intro v hv
    have h1 : ∀ u ∈ Metric.ball v ε, R ≤ ‖u‖ := by
      intro u hu
      rw [Metric.mem_ball, dist_eq_norm] at hu
      have h2 : ‖v‖ ≤ ‖u‖ + ‖u - v‖ := by
        have := norm_sub_norm_le v u
        rw [norm_sub_rev] at this
        linarith
      linarith
    exact ⟨hc₀.trans_le (f1 v c₀ fun u hu => (hfar u (h1 u hu)).1),
      hc₀.trans_le (g1 v c₀ fun u hu => (hfar u (h1 u hu)).2)⟩
  have hcomb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, 0 < x → 0 < y → 0 < (1 - s) * x + s * y := by
    intro s hs x y hx hy
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0]; linarith
    · have h1 : 0 < s * y := mul_pos h0 hy
      have h2 : 0 ≤ (1 - s) * x := mul_nonneg (by linarith [hs.2]) hx.le
      linarith
  refine sublevel_isotopy hf' hg' (R := R + 1) hout fun s hs v hv => ?_
  by_cases hvQ : v ∈ Metric.thickening (δ / 2) Q
  · obtain ⟨q, hq, hvq⟩ := Metric.mem_thickening_iff.mp hvQ
    obtain ⟨X, c, hc, hX⟩ := hgr q hq
    have h1 : ∀ u ∈ Metric.ball v ε, ∀ t : ℝ, 0 ≤ t → t ≤ ε →
        f u + c * t ≤ f (u + t • X) ∧ g u + c * t ≤ g (u + t • X) := by
      intro u hu t ht0 ht1
      refine hX u ?_ t ht0 (by linarith)
      rw [Metric.mem_ball] at hu ⊢
      linarith [dist_triangle u v q]
    exact ⟨X, hc.trans_le (f3 v X c fun u hu t ht0 ht1 => (h1 u hu t ht0 ht1).1),
      hc.trans_le (g3 v X c fun u hu t ht0 ht1 => (h1 u hu t ht0 ht1).2)⟩
  · exfalso
    rcases le_or_gt (R + 1) ‖v‖ with hvR | hvR
    · exact (hcomb s hs _ _ (hout v hvR).1 (hout v hvR).2).ne' hv
    · have hvB : v ∈ Metric.closedBall (0 : V) (R + 1) := by simpa using hvR.le
      have hu1 : ∀ u ∈ Metric.ball v ε, |f u - f v| ≤ c₁ / 2 := fun u hu =>
        hu₁ v hvB u (Metric.ball_subset_ball hε2 hu)
      have hu2 : ∀ u ∈ Metric.ball v ε, |g u - g v| ≤ c₁ / 2 := fun u hu =>
        hu₂ v hvB u (Metric.ball_subset_ball hε3 hu)
      rcases le_max_iff.mp (hm v ⟨hvB, hvQ⟩) with h1 | h1
      · have h2 := le_min_iff.mp h1
        have h3 : c₁ / 2 ≤ f' v := f1 v _ fun u hu => by linarith [(abs_le.mp (hu1 u hu)).1, h2.1]
        have h4 : c₁ / 2 ≤ g' v := g1 v _ fun u hu => by linarith [(abs_le.mp (hu2 u hu)).1, h2.2]
        exact (hcomb s hs _ _ (by linarith) (by linarith)).ne' hv
      · have h2 := max_le_iff.mp (show max (f v) (g v) ≤ -c₁ by linarith)
        have h3 : f' v ≤ -(c₁ / 2) := f2 v _ fun u hu => by linarith [(abs_le.mp (hu1 u hu)).2, h2.1]
        have h4 : g' v ≤ -(c₁ / 2) := g2 v _ fun u hu => by linarith [(abs_le.mp (hu2 u hu)).2, h2.2]
        have h5 := hcomb s hs (-f' v) (-g' v) (by linarith) (by linarith)
        have h6 : (1 - s) * -f' v + s * -g' v = -((1 - s) * f' v + s * g' v) := by ring
        rw [h6, hv] at h5
        simp at h5

/-- The equivalence relation generated by common directions of growth. -/
lemma exists_relation : ∃ Rel : (V → ℝ) → (V → ℝ) → Prop,
    (∀ f g, Rel f g → Rel g f) ∧ (∀ f g h, Rel f g → Rel g h → Rel f h) ∧
    (∀ f g : V → ℝ, Continuous f → Continuous g → ∀ R c₀ : ℝ, 0 < c₀ →
      (∀ v, R ≤ ‖v‖ → c₀ ≤ f v ∧ c₀ ≤ g v) →
      (∀ v, min (f v) (g v) ≤ 0 → 0 ≤ max (f v) (g v) → ∃ X : V, ∃ δ > 0, ∃ c > 0,
        ∀ u ∈ Metric.ball v δ, ∀ t : ℝ, 0 ≤ t → t ≤ δ →
          f u + c * t ≤ f (u + t • X) ∧ g u + c * t ≤ g (u + t • X)) → Rel f g) ∧
    (∀ f g, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → Rel f g →
      ∃ Φ : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V, ∀ v, f v ≤ 0 ↔ g (Φ v) ≤ 0) ∧
    ∀ f g, ContDiff ℝ ∞ f → Rel f g → ∀ ε > 0,
      ∃ (Φ : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V) (S : Set V), (∀ v, f v ≤ 0 ↔ Φ v ∈ S) ∧
        (∀ v, (∀ u ∈ Metric.ball v ε, g u ≤ 0) → v ∈ S) ∧
        ∀ v ∈ S, ∀ c > 0, ∃ u ∈ Metric.ball v ε, g u < c := by
  have hself : ∀ (f : V → ℝ), ContDiff ℝ ∞ f → ∀ ε > 0,
      (∀ v c, (∀ u ∈ Metric.ball v ε, c ≤ f u) → c ≤ f v) ∧
      (∀ v c, (∀ u ∈ Metric.ball v ε, f u ≤ c) → f v ≤ c) ∧
      ∀ v X c, (∀ u ∈ Metric.ball v ε, ∀ t : ℝ, 0 ≤ t → t ≤ ε → f u + c * t ≤ f (u + t • X)) →
        c ≤ fderiv ℝ f v X := by
    intro f hf ε hε
    refine ⟨fun v c h => h v (Metric.mem_ball_self hε), fun v c h => h v (Metric.mem_ball_self hε),
      fun v X c hc => ?_⟩
    have h7 : HasDerivAt (fun t : ℝ => f (v + t • X)) (fderiv ℝ f v X) 0 := by
      have h8 : HasDerivAt (fun t : ℝ => v + t • X) X 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add v
      have h9 : HasFDerivAt f (fderiv ℝ f v) (v + (0 : ℝ) • X) := by
        rw [zero_smul, add_zero]
        exact (hf.differentiable (by simp) v).hasFDerivAt
      exact h9.comp_hasDerivAt (0 : ℝ) h8
    refine ge_of_tendsto h7.tendsto_slope_zero_right ?_
    have h11 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < ε := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)
    filter_upwards [h11, self_mem_nhdsWithin] with t ht1 ht0
    have ht0' : 0 < t := ht0
    have h12 := hc v (Metric.mem_ball_self hε) t ht0'.le ht1.le
    rw [zero_add, zero_smul, add_zero, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ ht0']
    linarith
  refine ⟨fun f g => Continuous f ∧ Continuous g ∧ ∃ ε > 0, ∀ f' g' : V → ℝ, ContDiff ℝ ∞ f' →
      ContDiff ℝ ∞ g' →
      (∀ v c, (∀ u ∈ Metric.ball v ε, c ≤ f u) → c ≤ f' v) →
      (∀ v c, (∀ u ∈ Metric.ball v ε, f u ≤ c) → f' v ≤ c) →
      (∀ v X c, (∀ u ∈ Metric.ball v ε, ∀ t : ℝ, 0 ≤ t → t ≤ ε → f u + c * t ≤ f (u + t • X)) →
        c ≤ fderiv ℝ f' v X) →
      (∀ v c, (∀ u ∈ Metric.ball v ε, c ≤ g u) → c ≤ g' v) →
      (∀ v c, (∀ u ∈ Metric.ball v ε, g u ≤ c) → g' v ≤ c) →
      (∀ v X c, (∀ u ∈ Metric.ball v ε, ∀ t : ℝ, 0 ≤ t → t ≤ ε → g u + c * t ≤ g (u + t • X)) →
        c ≤ fderiv ℝ g' v X) →
      ∃ Φ : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V, ∀ v, f' v ≤ 0 ↔ g' (Φ v) ≤ 0, ?_, ?_, ?_, ?_, ?_⟩
  · rintro f g ⟨hf, hg, ε, hε, h⟩
    refine ⟨hg, hf, ε, hε, fun g' f' hg' hf' g1 g2 g3 f1 f2 f3 => ?_⟩
    obtain ⟨Φ, hΦ⟩ := h f' g' hf' hg' f1 f2 f3 g1 g2 g3
    refine ⟨Φ.symm, fun v => ?_⟩
    have h1 := hΦ (Φ.symm v)
    rw [Φ.apply_symm_apply] at h1
    exact h1.symm
  · rintro f g h ⟨hf, hg, ε, hε, H⟩ ⟨-, hh, ε', hε', H'⟩
    refine ⟨hf, hh, min ε ε', lt_min hε hε', fun f' h' hf' hh' f1 f2 f3 h1 h2 h3 => ?_⟩
    obtain ⟨g', hg', g1, g2, g3⟩ := exists_smoothing hg (lt_min hε hε')
    have b1 : ∀ v : V, Metric.ball v (min ε ε') ⊆ Metric.ball v ε := fun v =>
      Metric.ball_subset_ball (min_le_left _ _)
    have b2 : ∀ v : V, Metric.ball v (min ε ε') ⊆ Metric.ball v ε' := fun v =>
      Metric.ball_subset_ball (min_le_right _ _)
    obtain ⟨Φ, hΦ⟩ := H f' g' hf' hg' (fun v c hc => f1 v c fun u hu => hc u (b1 v hu))
      (fun v c hc => f2 v c fun u hu => hc u (b1 v hu))
      (fun v X c hc => f3 v X c fun u hu t ht0 ht1 => hc u (b1 v hu) t ht0
        (ht1.trans (min_le_left _ _)))
      (fun v c hc => g1 v c fun u hu => hc u (b1 v hu))
      (fun v c hc => g2 v c fun u hu => hc u (b1 v hu))
      (fun v X c hc => g3 v X c fun u hu t ht0 ht1 => hc u (b1 v hu) t ht0
        (ht1.trans (min_le_left _ _)))
    obtain ⟨Ψ, hΨ⟩ := H' g' h' hg' hh' (fun v c hc => g1 v c fun u hu => hc u (b2 v hu))
      (fun v c hc => g2 v c fun u hu => hc u (b2 v hu))
      (fun v X c hc => g3 v X c fun u hu t ht0 ht1 => hc u (b2 v hu) t ht0
        (ht1.trans (min_le_right _ _)))
      (fun v c hc => h1 v c fun u hu => hc u (b2 v hu))
      (fun v c hc => h2 v c fun u hu => hc u (b2 v hu))
      (fun v X c hc => h3 v X c fun u hu t ht0 ht1 => hc u (b2 v hu) t ht0
        (ht1.trans (min_le_right _ _)))
    exact ⟨Φ.trans Ψ, fun v => (hΦ v).trans (hΨ (Φ v))⟩
  · intro f g hf hg R c₀ hc₀ hfar hdir
    exact ⟨hf, hg, isotopic_of_near hf hg hc₀ hfar hdir⟩
  · rintro f g hf hg ⟨-, -, ε, hε, h⟩
    obtain ⟨f1, f2, f3⟩ := hself f hf ε hε
    obtain ⟨g1, g2, g3⟩ := hself g hg ε hε
    exact h f g hf hg f1 f2 f3 g1 g2 g3
  · rintro f g hf ⟨-, hg, ε, hε, h⟩ ε' hε'
    obtain ⟨f1, f2, f3⟩ := hself f hf ε hε
    obtain ⟨g', hg', g1, g2, g3⟩ := exists_smoothing hg (lt_min hε hε')
    have b1 : ∀ v : V, Metric.ball v (min ε ε') ⊆ Metric.ball v ε := fun v =>
      Metric.ball_subset_ball (min_le_left _ _)
    have b2 : ∀ v : V, Metric.ball v (min ε ε') ⊆ Metric.ball v ε' := fun v =>
      Metric.ball_subset_ball (min_le_right _ _)
    obtain ⟨Φ, hΦ⟩ := h f g' hf hg' f1 f2 f3 (fun v c hc => g1 v c fun u hu => hc u (b1 v hu))
      (fun v c hc => g2 v c fun u hu => hc u (b1 v hu))
      (fun v X c hc => g3 v X c fun u hu t ht0 ht1 => hc u (b1 v hu) t ht0
        (ht1.trans (min_le_left _ _)))
    refine ⟨Φ, {v | g' v ≤ 0}, hΦ, fun v hv => g2 v 0 fun u hu => hv u (b2 v hu), fun v hv c hc => ?_⟩
    by_contra hcon
    push Not at hcon
    have h1 : c ≤ g' v := g1 v c fun u hu => hcon u (b2 v hu)
    have h2 : g' v ≤ 0 := hv
    linarith

end Relation

section Families
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The distance to a convex set is convex. -/
lemma infDist_convex {C : Set V} (hne : C.Nonempty) (hc : IsCompact C) (hconv : Convex ℝ C)
    (x y : V) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Metric.infDist ((1 - s) • x + s • y) C ≤
      (1 - s) * Metric.infDist x C + s * Metric.infDist y C := by
  obtain ⟨p, hp, hxp⟩ := hc.exists_infDist_eq_dist hne x
  obtain ⟨q, hq, hyq⟩ := hc.exists_infDist_eq_dist hne y
  have h1 : (1 - s) • p + s • q ∈ C := hconv hp hq (by linarith) hs0 (by ring)
  refine (Metric.infDist_le_dist_of_mem h1).trans ?_
  rw [hxp, hyq, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have h2 : (1 - s) • x + s • y - ((1 - s) • p + s • q) = (1 - s) • (x - p) + s • (y - q) := by
    rw [smul_sub, smul_sub]; abel
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs0,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s)]

omit [FiniteDimensional ℝ V] in
lemma infDist_iUnion_le {ι : Type*} {C : ι → Set V} (hne : ∀ i, (C i).Nonempty) (v : V) (i : ι) :
    Metric.infDist v (⋃ i, C i) ≤ Metric.infDist v (C i) :=
  Metric.infDist_le_infDist_of_subset (subset_iUnion C i) (hne i)

omit [FiniteDimensional ℝ V] in
lemma exists_infDist_iUnion {ι : Type*} [Finite ι] [Nonempty ι] {C : ι → Set V}
    (hne : ∀ i, (C i).Nonempty) (hc : ∀ i, IsCompact (C i)) (v : V) :
    ∃ i, Metric.infDist v (C i) = Metric.infDist v (⋃ i, C i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨y, hy, hvy⟩ := (isCompact_iUnion hc).exists_infDist_eq_dist
    ((hne i₀).mono (subset_iUnion C i₀)) v
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  exact ⟨i, le_antisymm (hvy ▸ Metric.infDist_le_dist_of_mem hi) (infDist_iUnion_le hne v i)⟩

omit [FiniteDimensional ℝ V] in
/-- The distance to a union of convex sets grows along `v - a` if `a` is closer than `v` to
every nearest set. -/
lemma growth_infDist {ι : Type*} [Finite ι] [Nonempty ι] {C : ι → Set V}
    (hne : ∀ i, (C i).Nonempty) (hc : ∀ i, IsCompact (C i)) (hconv : ∀ i, Convex ℝ (C i)) {v a : V}
    (h : ∀ i, Metric.infDist v (C i) ≤ Metric.infDist v (⋃ i, C i) →
      Metric.infDist a (C i) < Metric.infDist v (C i)) :
    ∃ δ > 0, ∃ c > 0, ∀ u ∈ Metric.ball v δ, ∀ t : ℝ, 0 ≤ t → t ≤ δ →
      Metric.infDist u (⋃ i, C i) + c * t ≤ Metric.infDist (u + t • (v - a)) (⋃ i, C i) := by
  have h1 : ∀ i, ∃ η > 0, (Metric.infDist v (C i) ≤ Metric.infDist v (⋃ i, C i) →
      Metric.infDist a (C i) + η ≤ Metric.infDist v (C i)) ∧
      (Metric.infDist v (⋃ i, C i) < Metric.infDist v (C i) →
        Metric.infDist v (⋃ i, C i) + η ≤ Metric.infDist v (C i)) := by
    intro i
    rcases le_or_gt (Metric.infDist v (C i)) (Metric.infDist v (⋃ i, C i)) with h2 | h2
    · exact ⟨Metric.infDist v (C i) - Metric.infDist a (C i), sub_pos.mpr (h i h2),
        fun _ => by linarith, fun h3 => absurd h2 (not_le.mpr h3)⟩
    · exact ⟨Metric.infDist v (C i) - Metric.infDist v (⋃ i, C i), sub_pos.mpr h2,
        fun h3 => absurd h2 (not_lt.mpr h3), fun _ => by linarith⟩
  choose η hη hη1 hη2 using h1
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min η
  set e := η i₀ with he
  have he0 : 0 < e := hη i₀
  set X := v - a with hX
  have hX0 := norm_nonneg X
  refine ⟨e / (4 * (1 + ‖X‖ + e)), by positivity, e / 2, by positivity, fun u hu t ht0 ht1 => ?_⟩
  set δ := e / (4 * (1 + ‖X‖ + e)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδe : δ * (4 * (1 + ‖X‖ + e)) = e := by
    rw [hδ]; field_simp
  have huv : dist u v < δ := hu
  obtain ⟨i, hi⟩ := exists_infDist_iUnion hne hc (u + t • X)
  rw [← hi]
  rcases le_or_gt (Metric.infDist v (C i)) (Metric.infDist v (⋃ i, C i)) with h2 | h2
  · have h3 := hη1 i h2
    have h4 := hi₀ i
    have h5 : Metric.infDist (u - X) (C i) ≤ Metric.infDist a (C i) + dist u v := by
      have h6 : dist (u - X) a = dist u v := by
        rw [dist_eq_norm, dist_eq_norm, hX]; congr 1; abel
      rw [← h6]
      exact Metric.infDist_le_infDist_add_dist
    have h7 : Metric.infDist v (C i) ≤ Metric.infDist u (C i) + dist u v := by
      rw [dist_comm]
      exact Metric.infDist_le_infDist_add_dist
    have h8 := infDist_convex (hne i) (hc i) (hconv i) (u - X) (u + t • X) (s := 1 / (1 + t))
      (by positivity) (by rw [div_le_one (by positivity)]; linarith)
    have h9 : (1 - 1 / (1 + t)) • (u - X) + (1 / (1 + t)) • (u + t • X) = u := by
      have h10 : (1 : ℝ) + t ≠ 0 := by positivity
      have h11 : (1 - 1 / (1 + t)) = t / (1 + t) := by field_simp; ring
      rw [h11, smul_sub, smul_add, smul_smul]
      have h12 : 1 / (1 + t) * t = t / (1 + t) := by ring
      rw [h12]
      have h13 : (t / (1 + t)) • u - (t / (1 + t)) • X + ((1 / (1 + t)) • u + (t / (1 + t)) • X) =
        (t / (1 + t) + 1 / (1 + t)) • u := by rw [add_smul]; abel
      rw [h13]
      have h14 : t / (1 + t) + 1 / (1 + t) = 1 := by field_simp; ring
      rw [h14, one_smul]
    rw [h9] at h8
    have h15 : (1 + t) * Metric.infDist u (C i) ≤
        t * Metric.infDist (u - X) (C i) + Metric.infDist (u + t • X) (C i) := by
      have h16 : (1 + t) * ((1 - 1 / (1 + t)) * Metric.infDist (u - X) (C i) +
          1 / (1 + t) * Metric.infDist (u + t • X) (C i)) =
          t * Metric.infDist (u - X) (C i) + Metric.infDist (u + t • X) (C i) := by
        have h10 : (1 : ℝ) + t ≠ 0 := by positivity
        field_simp
        ring
      rw [← h16]
      exact mul_le_mul_of_nonneg_left h8 (by positivity)
    have h17 : δ * 4 ≤ e := by nlinarith
    have h18 : e / 2 ≤ Metric.infDist u (C i) - Metric.infDist (u - X) (C i) := by linarith
    have h19 := mul_le_mul_of_nonneg_left h18 ht0
    have h20 := infDist_iUnion_le hne u i
    nlinarith
  · have h3 := hη2 i h2
    have h4 := hi₀ i
    have h5 : Metric.infDist v (C i) ≤ Metric.infDist (u + t • X) (C i) + dist v (u + t • X) :=
      Metric.infDist_le_infDist_add_dist
    have h6 : dist v (u + t • X) ≤ δ + δ * ‖X‖ := by
      rw [dist_comm, dist_eq_norm]
      have h7 : u + t • X - v = (u - v) + t • X := by abel
      rw [h7]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      rw [dist_eq_norm] at huv
      exact add_le_add huv.le (mul_le_mul_of_nonneg_right ht1 hX0)
    have h7 : Metric.infDist u (⋃ i, C i) ≤ Metric.infDist v (⋃ i, C i) + dist u v :=
      Metric.infDist_le_infDist_add_dist
    have h8 : e / 2 * t ≤ e * δ := by nlinarith
    nlinarith

/-- A finite family of compact sets has a Lebesgue number for its nerve. -/
lemma exists_lebesgue {ι : Type*} [Finite ι] {C : ι → Set V} (hne : ∀ i, (C i).Nonempty)
    (hc : ∀ i, IsCompact (C i)) :
    ∃ r₀ > 0, ∀ (J : Set ι) (v : V), (∀ i ∈ J, Metric.infDist v (C i) ≤ r₀) →
      ∃ a, ∀ i ∈ J, a ∈ C i := by
  classical
  have h1 : ∀ J : Set ι, ∃ r₀ > 0, ∀ v : V, (∀ i ∈ J, Metric.infDist v (C i) ≤ r₀) →
      ∃ a, ∀ i ∈ J, a ∈ C i := by
    intro J
    by_cases hJ : ∃ a, ∀ i ∈ J, a ∈ C i
    · exact ⟨1, one_pos, fun _ _ => hJ⟩
    · by_contra hcon
      push Not at hcon
      have h2 : J.Nonempty := by
        by_contra h3
        rw [not_nonempty_iff_eq_empty] at h3
        exact hJ ⟨0, by simp [h3]⟩
      obtain ⟨i₀, hi₀⟩ := h2
      have h4 : ∀ n : ℕ, ∃ v : V, ∀ i ∈ J, Metric.infDist v (C i) ≤ 1 / ((n : ℝ) + 1) := by
        intro n
        obtain ⟨v, hv, -⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
        exact ⟨v, hv⟩
      choose v hv using h4
      have h5 : ∀ n, v n ∈ Metric.cthickening 1 (C i₀) := by
        intro n
        obtain ⟨y, hy, hvy⟩ := (hc i₀).exists_infDist_eq_dist (hne i₀) (v n)
        refine Metric.mem_cthickening_of_dist_le (v n) y 1 (C i₀) hy ?_
        rw [← hvy]
        refine (hv n i₀ hi₀).trans ?_
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      obtain ⟨w, -, φ, hφ, hw⟩ := ((hc i₀).cthickening (r := 1)).tendsto_subseq h5
      refine hJ ⟨w, fun i hi => ?_⟩
      have h6 : Tendsto (fun n => Metric.infDist (v (φ n)) (C i)) atTop
          (𝓝 (Metric.infDist w (C i))) :=
        ((Metric.continuous_infDist_pt (C i)).tendsto w).comp hw
      have h7 : Tendsto (fun n => 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      have h8 : Metric.infDist w (C i) ≤ 0 := le_of_tendsto_of_tendsto' h6 h7 fun n => hv (φ n) i hi
      exact ((hc i).isClosed.mem_iff_infDist_zero (hne i)).mpr
        (le_antisymm h8 Metric.infDist_nonneg)
  choose r hr hr1 using h1
  obtain ⟨J₀, hJ₀⟩ := Finite.exists_min r
  exact ⟨r J₀, hr J₀, fun J v hv => hr1 J v fun i hi => (hv i hi).trans (hJ₀ J)⟩

variable {Rel : (V → ℝ) → (V → ℝ) → Prop}

/-- Close families with the same nerve have equivalent thickenings. -/
lemma rel_of_close
    (hNb : ∀ f g : V → ℝ, Continuous f → Continuous g → ∀ R c₀ : ℝ, 0 < c₀ →
      (∀ v, R ≤ ‖v‖ → c₀ ≤ f v ∧ c₀ ≤ g v) →
      (∀ v, min (f v) (g v) ≤ 0 → 0 ≤ max (f v) (g v) → ∃ X : V, ∃ δ > 0, ∃ c > 0,
        ∀ u ∈ Metric.ball v δ, ∀ t : ℝ, 0 ≤ t → t ≤ δ →
          f u + c * t ≤ f (u + t • X) ∧ g u + c * t ≤ g (u + t • X)) → Rel f g)
    {ι : Type*} [Finite ι] [Nonempty ι] {C C' : ι → Set V}
    (hne : ∀ i, (C i).Nonempty) (hc : ∀ i, IsCompact (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (hne' : ∀ i, (C' i).Nonempty) (hc' : ∀ i, IsCompact (C' i)) (hconv' : ∀ i, Convex ℝ (C' i))
    {ε r₀ r r' : ℝ} (hε : 0 < ε)
    (hd : ∀ i v, |Metric.infDist v (C i) - Metric.infDist v (C' i)| ≤ ε)
    (hL : ∀ (J : Set ι) (v : V), (∀ i ∈ J, Metric.infDist v (C i) ≤ r₀) → ∃ a, ∀ i ∈ J, a ∈ C i)
    (h1 : 4 * ε ≤ r) (h2 : r ≤ r₀ - 4 * ε) (h1' : 4 * ε ≤ r') (h2' : r' ≤ r₀ - 4 * ε) :
    Rel (fun v => Metric.infDist v (⋃ i, C i) - r) (fun v => Metric.infDist v (⋃ i, C' i) - r') := by
  have hdd : ∀ v, |Metric.infDist v (⋃ i, C i) - Metric.infDist v (⋃ i, C' i)| ≤ ε := by
    intro v
    obtain ⟨i, hi⟩ := exists_infDist_iUnion hne hc v
    obtain ⟨j, hj⟩ := exists_infDist_iUnion hne' hc' v
    have h3 := infDist_iUnion_le hne v j
    have h4 := infDist_iUnion_le hne' v i
    have h5 := abs_le.mp (hd i v)
    have h6 := abs_le.mp (hd j v)
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨B, hB⟩ := (isCompact_iUnion hc).isBounded.subset_closedBall (0 : V)
  refine hNb _ _ ((Metric.continuous_infDist_pt _).sub continuous_const)
    ((Metric.continuous_infDist_pt _).sub continuous_const) (B + r + r' + ε + 1) 1 one_pos ?_ ?_
  · intro v hv
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨y, hy, hvy⟩ := (isCompact_iUnion hc).exists_infDist_eq_dist
      ((hne i₀).mono (subset_iUnion C i₀)) v
    have h3 : ‖y‖ ≤ B := by simpa using hB hy
    have h4 : ‖v‖ - ‖y‖ ≤ dist v y := by rw [dist_eq_norm]; exact norm_sub_norm_le v y
    have h5 := abs_le.mp (hdd v)
    constructor <;> linarith
  · intro v hmin hmax
    have h3 : Metric.infDist v (⋃ i, C i) ≤ r₀ - 3 * ε ∧
        Metric.infDist v (⋃ i, C' i) ≤ r₀ - 3 * ε := by
      have h5 := abs_le.mp (hdd v)
      rcases min_le_iff.mp hmin with h6 | h6 <;> constructor <;> linarith
    have h4 : 3 * ε ≤ Metric.infDist v (⋃ i, C i) ∧ 3 * ε ≤ Metric.infDist v (⋃ i, C' i) := by
      have h5 := abs_le.mp (hdd v)
      rcases le_max_iff.mp hmax with h6 | h6 <;> constructor <;> linarith
    obtain ⟨a, ha⟩ := hL {i | Metric.infDist v (C i) ≤ r₀} v fun i hi => hi
    have h7 : ∀ i, Metric.infDist v (C i) ≤ r₀ → Metric.infDist a (C i) = 0 := fun i hi =>
      Metric.infDist_zero_of_mem (ha i hi)
    obtain ⟨δ, hδ, c, hc0, hg⟩ := growth_infDist hne hc hconv (v := v) (a := a) (by
      intro i hi
      rw [h7 i (by linarith)]
      linarith [infDist_iUnion_le hne v i])
    obtain ⟨δ', hδ', c', hc0', hg'⟩ := growth_infDist hne' hc' hconv' (v := v) (a := a) (by
      intro i hi
      have h8 := abs_le.mp (hd i v)
      have h9 := h7 i (by linarith)
      have h10 := abs_le.mp (hd i a)
      linarith [infDist_iUnion_le hne' v i])
    refine ⟨v - a, min δ δ', lt_min hδ hδ', min c c', lt_min hc0 hc0', fun u hu t ht0 ht1 => ⟨?_, ?_⟩⟩
    · have h8 := hg u (Metric.ball_subset_ball (min_le_left _ _) hu) t ht0
        (ht1.trans (min_le_left _ _))
      have h9 : min c c' * t ≤ c * t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht0
      linarith
    · have h8 := hg' u (Metric.ball_subset_ball (min_le_right _ _) hu) t ht0
        (ht1.trans (min_le_right _ _))
      have h9 : min c c' * t ≤ c' * t := mul_le_mul_of_nonneg_right (min_le_right _ _) ht0
      linarith

/-- A path of families with constant nerve does not change the thickening of the union. -/
lemma rel_of_path (htrans : ∀ f g h, Rel f g → Rel g h → Rel f h) (hsymm : ∀ f g, Rel f g → Rel g f)
    (hNb : ∀ f g : V → ℝ, Continuous f → Continuous g → ∀ R c₀ : ℝ, 0 < c₀ →
      (∀ v, R ≤ ‖v‖ → c₀ ≤ f v ∧ c₀ ≤ g v) →
      (∀ v, min (f v) (g v) ≤ 0 → 0 ≤ max (f v) (g v) → ∃ X : V, ∃ δ > 0, ∃ c > 0,
        ∀ u ∈ Metric.ball v δ, ∀ t : ℝ, 0 ≤ t → t ≤ δ →
          f u + c * t ≤ f (u + t • X) ∧ g u + c * t ≤ g (u + t • X)) → Rel f g)
    {ι : Type*} [Finite ι] [Nonempty ι] {C : ℝ → ι → Set V}
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (C t i).Nonempty)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, IsCompact (C t i))
    (hconv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, Convex ℝ (C t i))
    (hcont : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ t' in 𝓝[Icc (0 : ℝ) 1] t, ∀ i v,
      |Metric.infDist v (C t i) - Metric.infDist v (C t' i)| ≤ ε)
    (hnerve : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, ∀ J : Set ι,
      (∃ a, ∀ i ∈ J, a ∈ C t i) → ∃ a, ∀ i ∈ J, a ∈ C t' i) :
    ∃ r₁ > 0, ∀ r r' : ℝ, 0 < r → r < r₁ → 0 < r' → r' < r₁ →
      Rel (fun v => Metric.infDist v (⋃ i, C 0 i) - r)
        (fun v => Metric.infDist v (⋃ i, C 1 i) - r') := by
  have hsame : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r₀ : ℝ,
      (∀ (J : Set ι) (v : V), (∀ i ∈ J, Metric.infDist v (C t i) ≤ r₀) →
        ∃ a, ∀ i ∈ J, a ∈ C t i) → ∀ r r' : ℝ, 0 < r → r < r₀ → 0 < r' → r' < r₀ →
      Rel (fun v => Metric.infDist v (⋃ i, C t i) - r)
        (fun v => Metric.infDist v (⋃ i, C t i) - r') := by
    intro t ht r₀ hL r r' h1 h2 h3 h4
    set ε := min (min r r') (min (r₀ - r) (r₀ - r')) / 4 with hε
    have h5 : 0 < min (min r r') (min (r₀ - r) (r₀ - r')) :=
      lt_min (lt_min h1 h3) (lt_min (by linarith) (by linarith))
    have h6 : 4 * ε = min (min r r') (min (r₀ - r) (r₀ - r')) := by rw [hε]; ring
    have h7 : 4 * ε ≤ r := h6 ▸ (min_le_left _ _).trans (min_le_left _ _)
    have h8 : 4 * ε ≤ r' := h6 ▸ (min_le_left _ _).trans (min_le_right _ _)
    have h9 : 4 * ε ≤ r₀ - r := h6 ▸ (min_le_right _ _).trans (min_le_left _ _)
    have h10 : 4 * ε ≤ r₀ - r' := h6 ▸ (min_le_right _ _).trans (min_le_right _ _)
    refine rel_of_close hNb (hne t ht) (hc t ht) (hconv t ht) (hne t ht) (hc t ht) (hconv t ht)
      (ε := ε) (by positivity) (fun i v => ?_) hL h7 (by linarith) h8 (by linarith)
    rw [sub_self, abs_zero]
    positivity
  refine (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).induction₂
    (fun s t => ∃ r₁ > 0, ∀ r r' : ℝ, 0 < r → r < r₁ → 0 < r' → r' < r₁ →
      Rel (fun v => Metric.infDist v (⋃ i, C s i) - r)
        (fun v => Metric.infDist v (⋃ i, C t i) - r')) ?_ ?_ ?_ ⟨le_rfl, zero_le_one⟩
        ⟨zero_le_one, le_rfl⟩
  · intro t ht
    obtain ⟨r₀, hr₀, hL⟩ := exists_lebesgue (hne t ht) (hc t ht)
    filter_upwards [hcont t ht (r₀ / 16) (by positivity), self_mem_nhdsWithin] with t' hcl ht'
    refine ⟨r₀ / 2, by positivity, fun r r' h1 h2 h3 h4 => ?_⟩
    have hL' : ∀ (J : Set ι) (v : V), (∀ i ∈ J, Metric.infDist v (C t' i) ≤ 3 * r₀ / 4) →
        ∃ a, ∀ i ∈ J, a ∈ C t' i := by
      intro J v hv
      refine hnerve t ht t' ht' J (hL J v fun i hi => ?_)
      have h5 := abs_le.mp (hcl i v)
      have h6 := hv i hi
      linarith
    refine htrans _ _ _ (hsame t ht r₀ hL r (r₀ / 2) h1 (by linarith) (by positivity) (by linarith))
      (htrans _ _ _ (rel_of_close hNb (hne t ht) (hc t ht) (hconv t ht) (hne t' ht') (hc t' ht')
        (hconv t' ht') (ε := r₀ / 16) (r₀ := r₀) (r := r₀ / 2) (r' := r₀ / 2) (by positivity) hcl hL
        (by linarith) (by linarith) (by linarith) (by linarith))
      (hsame t' ht' (3 * r₀ / 4) hL' (r₀ / 2) r' (by positivity) (by linarith) h3 (by linarith)))
  · rintro s t u - - - ⟨r₁, hr₁, h⟩ ⟨r₂, hr₂, h'⟩
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun r r' h1 h2 h3 h4 => ?_⟩
    have h5 : 0 < min r₁ r₂ := lt_min hr₁ hr₂
    have h6 : min r₁ r₂ / 2 < min r₁ r₂ := by linarith
    exact htrans _ _ _ (h r (min r₁ r₂ / 2) h1 (h2.trans_le (min_le_left _ _)) (by positivity)
      (h6.trans_le (min_le_left _ _)))
      (h' (min r₁ r₂ / 2) r' (by positivity) (h6.trans_le (min_le_right _ _)) h3
        (h4.trans_le (min_le_right _ _)))
  · rintro s t - - ⟨r₁, hr₁, h⟩
    exact ⟨r₁, hr₁, fun r r' h1 h2 h3 h4 => hsymm _ _ (h r' r h3 h4 h1 h2)⟩

end Families

section Simplices

/-- The coordinate description of a simplex gives a compact set. -/
lemma isCompact_simplex (N : ℕ) (s : Finset ℕ) :
    IsCompact {y : EuclideanSpace ℝ (Fin N) |
      (∀ i, 0 ≤ y i) ∧ (∀ i : Fin N, (i : ℕ) ∉ s → y i = 0) ∧ ∑ i, y i = 1} := by
  have hcoord : ∀ i : Fin N, Continuous fun y : EuclideanSpace ℝ (Fin N) => y i := fun i => by
    fun_prop
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine IsClosed.inter (s₁ := {y : EuclideanSpace ℝ (Fin N) | ∀ i, 0 ≤ y i}) ?_
      (IsClosed.inter (s₁ := {y : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, (i : ℕ) ∉ s → y i = 0})
        ?_ ?_)
    · simp only [setOf_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (hcoord i)
    · simp only [setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (hcoord i) continuous_const
    · exact isClosed_eq (continuous_finset_sum _ fun i _ => hcoord i) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin N))) (r := 1)).subset ?_
    rintro y ⟨h0, -, h1⟩
    have h2 : ‖y‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, ← h1]
      refine Finset.sum_le_sum fun i _ => ?_
      have h3 : y i ≤ 1 := by
        rw [← h1]
        exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [h0 i]
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg y]

lemma convex_simplex (N : ℕ) (s : Finset ℕ) :
    Convex ℝ {y : EuclideanSpace ℝ (Fin N) |
      (∀ i, 0 ≤ y i) ∧ (∀ i : Fin N, (i : ℕ) ∉ s → y i = 0) ∧ ∑ i, y i = 1} := by
  rintro x ⟨x0, x1, x2⟩ y ⟨y0, y1, y2⟩ a b ha hb hab
  refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
  · show 0 ≤ a * x i + b * y i
    have := x0 i; have := y0 i
    positivity
  · show a * x i + b * y i = 0
    rw [x1 i hi, y1 i hi]; ring
  · show ∑ i, (a * x i + b * y i) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, x2, y2]
    linarith

lemma single_mem_simplex {N : ℕ} {s : Finset ℕ} (i : Fin N) (hi : (i : ℕ) ∈ s) :
    EuclideanSpace.single i (1 : ℝ) ∈ {y : EuclideanSpace ℝ (Fin N) |
      (∀ i, 0 ≤ y i) ∧ (∀ i : Fin N, (i : ℕ) ∉ s → y i = 0) ∧ ∑ i, y i = 1} := by
  refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
  · rw [EuclideanSpace.single_apply]
    split_ifs <;> norm_num
  · rw [EuclideanSpace.single_apply, if_neg]
    rintro rfl
    exact hj hi
  · simp [EuclideanSpace.single_apply]

lemma exists_pos_of_sum {N : ℕ} {y : EuclideanSpace ℝ (Fin N)} (h0 : ∀ i, 0 ≤ y i)
    (h1 : ∑ i, y i = 1) : ∃ i, 0 < y i := by
  by_contra hcon
  push Not at hcon
  have h2 : ∑ i, y i ≤ 0 := Finset.sum_nonpos fun i _ => hcon i
  linarith

lemma abs_infDist_sub_le {V : Type*} [NormedAddCommGroup V] {A B : Set V} (hA : A.Nonempty)
    (hAc : IsCompact A) (hB : B.Nonempty) (hBc : IsCompact B) {δ : ℝ}
    (h1 : ∀ y ∈ A, ∃ y' ∈ B, dist y y' ≤ δ) (h2 : ∀ y ∈ B, ∃ y' ∈ A, dist y y' ≤ δ) (w : V) :
    |Metric.infDist w A - Metric.infDist w B| ≤ δ := by
  obtain ⟨p, hp, hwp⟩ := hAc.exists_infDist_eq_dist hA w
  obtain ⟨q, hq, hwq⟩ := hBc.exists_infDist_eq_dist hB w
  obtain ⟨p', hp', hpp'⟩ := h1 p hp
  obtain ⟨q', hq', hqq'⟩ := h2 q hq
  have h3 := Metric.infDist_le_dist_of_mem (x := w) hp'
  have h4 := Metric.infDist_le_dist_of_mem (x := w) hq'
  have h5 := dist_triangle w p p'
  have h6 := dist_triangle w q q'
  rw [abs_le]
  constructor <;> linarith

/-- An elementary collapse does not change the thickening of a complex. -/
lemma rel_collapse {N : ℕ} {Rel : (EuclideanSpace ℝ (Fin N) → ℝ) →
      (EuclideanSpace ℝ (Fin N) → ℝ) → Prop}
    (htrans : ∀ f g h, Rel f g → Rel g h → Rel f h) (hsymm : ∀ f g, Rel f g → Rel g f)
    (hNb : ∀ f g : EuclideanSpace ℝ (Fin N) → ℝ, Continuous f → Continuous g → ∀ R c₀ : ℝ, 0 < c₀ →
      (∀ v, R ≤ ‖v‖ → c₀ ≤ f v ∧ c₀ ≤ g v) →
      (∀ v, min (f v) (g v) ≤ 0 → 0 ≤ max (f v) (g v) → ∃ X : EuclideanSpace ℝ (Fin N),
        ∃ δ > 0, ∃ c > 0, ∀ u ∈ Metric.ball v δ, ∀ t : ℝ, 0 ≤ t → t ≤ δ →
          f u + c * t ≤ f (u + t • X) ∧ g u + c * t ≤ g (u + t • X)) → Rel f g)
    {K : Finset (Finset ℕ)} (hK : ∀ s ∈ K, s.Nonempty)
    (hKd : ∀ s ∈ K, ∀ t ⊆ s, t.Nonempty → t ∈ K) {σ : Finset ℕ} {a : ℕ} (ha : a ∈ σ)
    (hτ : (σ.erase a).Nonempty) (hτK : σ.erase a ∉ K)
    (hσ : ∀ t ⊆ σ, t.Nonempty → t ≠ σ → t ≠ σ.erase a → t ∈ K)
    (hN : ∀ s ∈ K, ∀ i ∈ s, i < N) (hσN : ∀ i ∈ σ, i < N) :
    ∃ r₁ > 0, ∀ r r' : ℝ, 0 < r → r < r₁ → 0 < r' → r' < r₁ →
      Rel (fun v => Metric.infDist v (⋃ s ∈ insert σ (insert (σ.erase a) K),
          {y : EuclideanSpace ℝ (Fin N) |
            (∀ i, 0 ≤ y i) ∧ (∀ i : Fin N, (i : ℕ) ∉ s → y i = 0) ∧ ∑ i, y i = 1}) - r)
        (fun v => Metric.infDist v (⋃ s ∈ K, {y : EuclideanSpace ℝ (Fin N) |
            (∀ i, 0 ≤ y i) ∧ (∀ i : Fin N, (i : ℕ) ∉ s → y i = 0) ∧ ∑ i, y i = 1}) - r') := by
  classical
  let Δ : Finset ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun s => {y |
    (∀ i, 0 ≤ y i) ∧ (∀ i : Fin N, (i : ℕ) ∉ s → y i = 0) ∧ ∑ i, y i = 1}
  let a' : Fin N := ⟨a, hσN a ha⟩
  let χ : Fin N → ℝ := fun i => if (i : ℕ) ∈ σ.erase a then 1 else 0
  let k : ℝ := ∑ i, χ i
  have hχ0 : ∀ i, 0 ≤ χ i := fun i => by
    show 0 ≤ (if (i : ℕ) ∈ σ.erase a then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  obtain ⟨v₀, hv₀⟩ := hτ
  let v₀' : Fin N := ⟨v₀, hσN v₀ (Finset.mem_of_mem_erase hv₀)⟩
  have hk : 1 ≤ k := by
    have h1 : χ v₀' = 1 := if_pos hv₀
    rw [← h1]
    exact Finset.single_le_sum (fun j _ => hχ0 j) (Finset.mem_univ v₀')
  let P : ℝ → Fin N → Set (EuclideanSpace ℝ (Fin N)) := fun t v =>
    Δ σ ∩ ({y | ∀ i : Fin N, (i : ℕ) ∈ σ.erase a → y v ≤ y i} ∩ {y | k * y v ≤ 1 - t})
  have hcoord : ∀ i : Fin N, Continuous fun y : EuclideanSpace ℝ (Fin N) => y i := fun i => by
    fun_prop
  have hPc : ∀ t v, IsCompact (P t v) := by
    intro t v
    refine (isCompact_simplex N σ).inter_right (IsClosed.inter ?_ ?_)
    · simp only [setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le (hcoord v) (hcoord i)
    · exact isClosed_le (continuous_const.mul (hcoord v)) continuous_const
  have hPconv : ∀ t v, Convex ℝ (P t v) := by
    intro t v
    refine (convex_simplex N σ).inter (Convex.inter ?_ ?_)
    · rintro x hx y hy p q hp hq hpq i hi
      show p * x v + q * y v ≤ p * x i + q * y i
      exact add_le_add (mul_le_mul_of_nonneg_left (hx i hi) hp)
        (mul_le_mul_of_nonneg_left (hy i hi) hq)
    · rintro x hx y hy p q hp hq hpq
      have hx' : k * x v ≤ 1 - t := hx
      have hy' : k * y v ≤ 1 - t := hy
      show k * (p * x v + q * y v) ≤ 1 - t
      have h1 := mul_le_mul_of_nonneg_left hx' hp
      have h2 := mul_le_mul_of_nonneg_left hy' hq
      have h3 : p * (1 - t) + q * (1 - t) = 1 - t := by rw [← add_mul, hpq, one_mul]
      nlinarith
  have hsingle : ∀ i : Fin N, (i : ℕ) ∈ σ → ∀ v : Fin N, i ≠ v → ∀ t ≤ (1 : ℝ),
      EuclideanSpace.single i (1 : ℝ) ∈ P t v := by
    intro i hi v hiv t ht
    have h1 := single_mem_simplex (N := N) i hi
    have h2 : EuclideanSpace.single i (1 : ℝ) v = 0 := by
      rw [EuclideanSpace.single_apply, if_neg hiv.symm]
    refine ⟨h1, fun j _ => ?_, ?_⟩
    · rw [h2]; exact h1.1 j
    · show k * EuclideanSpace.single i (1 : ℝ) v ≤ 1 - t
      rw [h2, mul_zero]; linarith
  have haτ : ∀ v : Fin N, (v : ℕ) ∈ σ.erase a → a' ≠ v := by
    rintro v hv rfl
    exact Finset.notMem_erase a σ hv
  let ι := {s // s ∈ K} ⊕ {v : Fin N // (v : ℕ) ∈ σ.erase a}
  have hι : Nonempty ι := ⟨Sum.inr ⟨v₀', hv₀⟩⟩
  let C : ℝ → ι → Set (EuclideanSpace ℝ (Fin N)) := fun t j =>
    Sum.elim (fun s => Δ s.1) (fun v => P t v.1) j
  have hCne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, (C t j).Nonempty := by
    rintro t ht (⟨s, hs⟩ | ⟨v, hv⟩)
    · obtain ⟨i, hi⟩ := hK s hs
      exact ⟨_, single_mem_simplex (N := N) ⟨i, hN s hs i hi⟩ hi⟩
    · exact ⟨_, hsingle a' ha v (haτ v hv) t ht.2⟩
  have hCc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, IsCompact (C t j) := by
    rintro t ht (⟨s, hs⟩ | ⟨v, hv⟩)
    · exact isCompact_simplex N s
    · exact hPc t v
  have hCconv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, Convex ℝ (C t j) := by
    rintro t ht (⟨s, hs⟩ | ⟨v, hv⟩)
    · exact convex_simplex N s
    · exact hPconv t v
  -- moving the family
  let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i => (if i = a' then k else 0) - χ i)
  have hmove : ∀ v : Fin N, (v : ℕ) ∈ σ.erase a → ∀ t t' : ℝ, ∀ y ∈ P t v,
      t' ≤ 1 → ∃ y' ∈ P t' v, dist y y' ≤ |t - t'| * ‖u‖ := by
    rintro v hv t t' y ⟨⟨y0, y1, y2⟩, hy3, hy4⟩ ht'
    have hy4' : k * y v ≤ 1 - t := hy4
    have hy3' : ∀ i : Fin N, (i : ℕ) ∈ σ.erase a → y v ≤ y i := hy3
    have hk0 : 0 < k := by linarith
    set d := max 0 (y v - (1 - t') / k) with hd
    have hd0 : 0 ≤ d := le_max_left _ _
    have hd1 : y v - (1 - t') / k ≤ d := le_max_right _ _
    have hdv : d ≤ y v := by
      refine max_le (y0 v) ?_
      have : 0 ≤ (1 - t') / k := div_nonneg (by linarith) hk0.le
      linarith
    have hdt : d ≤ |t - t'| := by
      refine max_le (abs_nonneg _) ?_
      have h1 : y v ≤ (1 - t) / k := by rw [le_div_iff₀ hk0]; linarith
      have h2 : (1 - t) / k - (1 - t') / k = (t' - t) / k := by ring
      have h3 : (t' - t) / k ≤ |t - t'| := by
        rw [div_le_iff₀ hk0]
        have h4 : t' - t ≤ |t - t'| := by rw [abs_sub_comm]; exact le_abs_self _
        nlinarith [abs_nonneg (t - t')]
      linarith
    have hval : ∀ i, (y + d • u) i = y i + d * ((if i = a' then k else 0) - χ i) := fun i => rfl
    have hvala : ∀ i : Fin N, (i : ℕ) ∈ σ.erase a → (y + d • u) i = y i - d := by
      intro i hi
      rw [hval, if_neg (haτ i hi).symm]
      have : χ i = 1 := if_pos hi
      rw [this]; ring
    have hvalb : ∀ i : Fin N, (i : ℕ) ∉ σ.erase a → y i ≤ (y + d • u) i := by
      intro i hi
      rw [hval]
      have : χ i = 0 := if_neg hi
      rw [this, sub_zero]
      split_ifs
      · nlinarith
      · linarith
    refine ⟨y + d • u, ⟨⟨fun i => ?_, fun i hi => ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · by_cases hi : (i : ℕ) ∈ σ.erase a
      · rw [hvala i hi]; linarith [hy3' i hi]
      · exact (y0 i).trans (hvalb i hi)
    · have h1 : i ≠ a' := by
        rintro rfl
        exact hi ha
      have h2 : χ i = 0 := if_neg fun h => hi (Finset.mem_of_mem_erase h)
      rw [hval, if_neg h1, h2, y1 i hi]; ring
    · simp_rw [hval]
      rw [Finset.sum_add_distrib, y2, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_ite_eq' Finset.univ a' fun _ => k, if_pos (Finset.mem_univ _)]
      show 1 + d * (k - k) = 1
      ring
    · intro i hi
      rw [hvala v hv, hvala i hi]
      linarith [hy3' i hi]
    · show k * (y + d • u) v ≤ 1 - t'
      rw [hvala v hv]
      have h1 : y v - d ≤ (1 - t') / k := by linarith
      rw [le_div_iff₀ hk0] at h1
      linarith
    · rw [dist_eq_norm]
      have h1 : y - (y + d • u) = -(d • u) := by abel
      rw [h1, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd0]
      exact mul_le_mul_of_nonneg_right hdt (norm_nonneg _)
  have hCcont : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ t' in 𝓝[Icc (0 : ℝ) 1] t, ∀ j v,
      |Metric.infDist v (C t j) - Metric.infDist v (C t' j)| ≤ ε := by
    intro t ht ε hε
    have h1 : ∀ᶠ t' in 𝓝[Icc (0 : ℝ) 1] t, |t - t'| * ‖u‖ < ε := by
      have h2 : ContinuousAt (fun t' : ℝ => |t - t'| * ‖u‖) t := by fun_prop
      have h3 : (fun t' : ℝ => |t - t'| * ‖u‖) t < ε := by simpa using hε
      exact mem_nhdsWithin_of_mem_nhds (h2.eventually (gt_mem_nhds h3))
    filter_upwards [h1, self_mem_nhdsWithin] with t' h2 ht'
    rintro (⟨s, hs⟩ | ⟨v, hv⟩) w
    · show |Metric.infDist w (Δ s) - Metric.infDist w (Δ s)| ≤ ε
      rw [sub_self, abs_zero]; exact hε.le
    · refine (abs_infDist_sub_le (hCne t ht (Sum.inr ⟨v, hv⟩)) (hPc t v)
        (hCne t' ht' (Sum.inr ⟨v, hv⟩)) (hPc t' v) (hmove v hv t t' · · ht'.2)
        (fun y hy => ?_) w).trans h2.le
      rw [abs_sub_comm]
      exact hmove v hv t' t y hy ht.2
  have hCnerve : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, ∀ J : Set ι,
      (∃ y, ∀ j ∈ J, y ∈ C t j) → ∃ y, ∀ j ∈ J, y ∈ C t' j := by
    rintro t ht t' ht' J ⟨y, hy⟩
    by_cases hJ : ∃ s, Sum.inl s ∈ J
    · obtain ⟨⟨s₀, hs₀⟩, hs₀J⟩ := hJ
      have hys₀ : y ∈ Δ s₀ := hy _ hs₀J
      obtain ⟨i, hi⟩ := exists_pos_of_sum hys₀.1 hys₀.2.2
      refine ⟨EuclideanSpace.single i 1, ?_⟩
      rintro (⟨s, hs⟩ | ⟨v, hv⟩) hj
      · have hys : y ∈ Δ s := hy _ hj
        refine single_mem_simplex (N := N) i ?_
        by_contra hcon
        exact hi.ne' (hys.2.1 i hcon)
      · have hyv : y ∈ P t v := hy _ hj
        obtain ⟨hyσ, hyv1, -⟩ := hyv
        have hyv1' : ∀ i : Fin N, (i : ℕ) ∈ σ.erase a → y v ≤ y i := hyv1
        refine hsingle i ?_ v ?_ t' ht'.2
        · by_contra hcon
          exact hi.ne' (hyσ.2.1 i hcon)
        · rintro rfl
          refine hτK (hKd s₀ hs₀ _ (fun j hj => ?_) ⟨v₀, hv₀⟩)
          by_contra hcon
          have h1 := hyv1' ⟨j, hσN j (Finset.mem_of_mem_erase hj)⟩ hj
          rw [hys₀.2.1 ⟨j, hσN j (Finset.mem_of_mem_erase hj)⟩ hcon] at h1
          linarith
    · refine ⟨EuclideanSpace.single a' 1, ?_⟩
      rintro (s | ⟨v, hv⟩) hj
      · exact absurd ⟨s, hj⟩ hJ
      · exact hsingle a' ha v (haτ v hv) t' ht'.2
  obtain ⟨r₁, hr₁, h⟩ := rel_of_path htrans hsymm hNb hCne hCc hCconv hCcont hCnerve
  have hU0 : (⋃ j, C 0 j) = ⋃ s ∈ insert σ (insert (σ.erase a) K), Δ s := by
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨⟨s, hs⟩ | ⟨v, hv⟩, hy⟩
      · exact ⟨s, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs), hy⟩
      · exact ⟨σ, Finset.mem_insert_self _ _, hy.1⟩
    · rintro ⟨s, hs, hy⟩
      have hσcase : y ∈ Δ σ → ∃ j, y ∈ C 0 j := by
        intro hy
        obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image
          (Finset.univ.filter fun i : Fin N => (i : ℕ) ∈ σ.erase a) (fun i => y i)
          ⟨v₀', by simpa using hv₀⟩
        have hv' : (v : ℕ) ∈ σ.erase a := (Finset.mem_filter.mp hv).2
        have hmin' : ∀ i : Fin N, (i : ℕ) ∈ σ.erase a → y v ≤ y i := fun i hi =>
          hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
        refine ⟨Sum.inr ⟨v, hv'⟩, hy, hmin', ?_⟩
        show (∑ i, χ i) * y v ≤ 1 - 0
        rw [Finset.sum_mul, sub_zero, ← hy.2.2]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : (i : ℕ) ∈ σ.erase a
        · have : χ i = 1 := if_pos hi
          rw [this, one_mul]; exact hmin' i hi
        · have : χ i = 0 := if_neg hi
          rw [this, zero_mul]; exact hy.1 i
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact hσcase hy
      · rcases Finset.mem_insert.mp hs with rfl | hs
        · exact hσcase ⟨hy.1, fun i hi => hy.2.1 i fun h => hi (Finset.mem_of_mem_erase h), hy.2.2⟩
        · exact ⟨Sum.inl ⟨s, hs⟩, hy⟩
  have hU1 : (⋃ j, C 1 j) = ⋃ s ∈ K, Δ s := by
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨⟨s, hs⟩ | ⟨v, hv⟩, hy⟩
      · exact ⟨s, hs, hy⟩
      · obtain ⟨hyσ, hyv1, hyv2⟩ := hy
        have h1 : k * y v ≤ 1 - 1 := hyv2
        have h2 : y v = 0 := le_antisymm (by nlinarith [hyσ.1 v]) (hyσ.1 v)
        have hvσ := Finset.mem_of_mem_erase hv
        have hva : a ∈ σ.erase (v : ℕ) := Finset.mem_erase.mpr
          ⟨fun h => haτ v hv (Fin.ext h), ha⟩
        refine ⟨σ.erase (v : ℕ), hσ _ (Finset.erase_subset _ _) ⟨a, hva⟩ (fun h => ?_) (fun h => ?_),
          hyσ.1, fun i hi => ?_, hyσ.2.2⟩
        · rw [← h] at hvσ
          exact Finset.notMem_erase _ _ hvσ
        · rw [h] at hva
          exact Finset.notMem_erase _ _ hva
        · by_cases hiv : i = v
          · rw [hiv]; exact h2
          · exact hyσ.2.1 i fun h => hi (Finset.mem_erase.mpr ⟨fun h' => hiv (Fin.ext h'), h⟩)
    · rintro ⟨s, hs, hy⟩
      exact ⟨Sum.inl ⟨s, hs⟩, hy⟩
  refine ⟨r₁, hr₁, fun r r' h1 h2 h3 h4 => ?_⟩
  have h5 := h r r' h1 h2 h3 h4
  rw [hU0, hU1] at h5
  exact h5

end Simplices

section Nerve

/-- Two families in complementary subspaces with the same nerve have equivalent thickenings. -/
lemma rel_of_same_nerve {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {Rel : (V → ℝ) → (V → ℝ) → Prop}
    (htrans : ∀ f g h, Rel f g → Rel g h → Rel f h) (hsymm : ∀ f g, Rel f g → Rel g f)
    (hNb : ∀ f g : V → ℝ, Continuous f → Continuous g → ∀ R c₀ : ℝ, 0 < c₀ →
      (∀ v, R ≤ ‖v‖ → c₀ ≤ f v ∧ c₀ ≤ g v) →
      (∀ v, min (f v) (g v) ≤ 0 → 0 ≤ max (f v) (g v) → ∃ X : V, ∃ δ > 0, ∃ c > 0,
        ∀ u ∈ Metric.ball v δ, ∀ t : ℝ, 0 ≤ t → t ≤ δ →
          f u + c * t ≤ f (u + t • X) ∧ g u + c * t ≤ g (u + t • X)) → Rel f g)
    {ι : Type*} [Finite ι] [Nonempty ι] {B D : ι → Set V}
    (hBne : ∀ i, (B i).Nonempty) (hBc : ∀ i, IsCompact (B i)) (hBconv : ∀ i, Convex ℝ (B i))
    (hDne : ∀ i, (D i).Nonempty) (hDc : ∀ i, IsCompact (D i)) (hDconv : ∀ i, Convex ℝ (D i))
    (P : V →ₗ[ℝ] V) (hPB : ∀ i, ∀ b ∈ B i, P b = b) (hPD : ∀ i, ∀ d ∈ D i, P d = 0)
    (hBD : ∀ J : Set ι, (∃ a, ∀ i ∈ J, a ∈ B i) ↔ ∃ a, ∀ i ∈ J, a ∈ D i) :
    ∃ r₁ > 0, ∀ r r' : ℝ, 0 < r → r < r₁ → 0 < r' → r' < r₁ →
      Rel (fun v => Metric.infDist v (⋃ i, B i) - r) (fun v => Metric.infDist v (⋃ i, D i) - r') := by
  let E : ℝ → ι → Set V := fun t i => (fun p : V × V => (1 - t) • p.1 + t • p.2) '' (B i ×ˢ D i)
  have hEne : ∀ t i, (E t i).Nonempty := fun t i => ((hBne i).prod (hDne i)).image _
  have hEc : ∀ t i, IsCompact (E t i) := fun t i =>
    ((hBc i).prod (hDc i)).image (by fun_prop)
  have hEconv : ∀ t i, Convex ℝ (E t i) := by
    rintro t i _ ⟨⟨b, d⟩, ⟨hb, hd⟩, rfl⟩ _ ⟨⟨b', d'⟩, ⟨hb', hd'⟩, rfl⟩ p q hp hq hpq
    refine ⟨(p • b + q • b', p • d + q • d'), ⟨hBconv i hb hb' hp hq hpq, hDconv i hd hd' hp hq hpq⟩, ?_⟩
    show (1 - t) • (p • b + q • b') + t • (p • d + q • d') =
      p • ((1 - t) • b + t • d) + q • ((1 - t) • b' + t • d')
    module
  obtain ⟨m₁, hm₁⟩ := (isCompact_iUnion hBc).isBounded.subset_closedBall (0 : V)
  obtain ⟨m₂, hm₂⟩ := (isCompact_iUnion hDc).isBounded.subset_closedBall (0 : V)
  have hmove : ∀ t t' i, ∀ y ∈ E t i, ∃ y' ∈ E t' i, dist y y' ≤ |t - t'| * (m₁ + m₂) := by
    rintro t t' i _ ⟨⟨b, d⟩, ⟨hb, hd⟩, rfl⟩
    refine ⟨_, ⟨(b, d), ⟨hb, hd⟩, rfl⟩, ?_⟩
    have h1 : ‖b‖ ≤ m₁ := by simpa using hm₁ (mem_iUnion.mpr ⟨i, hb⟩)
    have h2 : ‖d‖ ≤ m₂ := by simpa using hm₂ (mem_iUnion.mpr ⟨i, hd⟩)
    rw [dist_eq_norm]
    have h3 : (1 - t) • b + t • d - ((1 - t') • b + t' • d) = (t - t') • (d - b) := by module
    show ‖(1 - t) • b + t • d - ((1 - t') • b + t' • d)‖ ≤ _
    rw [h3, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    linarith [norm_sub_le d b]
  have hcont : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ t' in 𝓝[Icc (0 : ℝ) 1] t, ∀ i v,
      |Metric.infDist v (E t i) - Metric.infDist v (E t' i)| ≤ ε := by
    intro t ht ε hε
    have h1 : ∀ᶠ t' in 𝓝[Icc (0 : ℝ) 1] t, |t - t'| * (m₁ + m₂) < ε := by
      have h2 : ContinuousAt (fun t' : ℝ => |t - t'| * (m₁ + m₂)) t := by fun_prop
      have h3 : (fun t' : ℝ => |t - t'| * (m₁ + m₂)) t < ε := by simpa using hε
      exact mem_nhdsWithin_of_mem_nhds (h2.eventually (gt_mem_nhds h3))
    filter_upwards [h1] with t' h2 i v
    refine (abs_infDist_sub_le (hEne t i) (hEc t i) (hEne t' i) (hEc t' i) (hmove t t' i)
      (fun y hy => ?_) v).trans h2.le
    rw [abs_sub_comm]
    exact hmove t' t i y hy
  have hE0 : ∀ i, E 0 i = B i := by
    intro i
    ext y
    constructor
    · rintro ⟨⟨b, d⟩, ⟨hb, hd⟩, rfl⟩
      simpa using hb
    · intro hy
      obtain ⟨d, hd⟩ := hDne i
      exact ⟨(y, d), ⟨hy, hd⟩, by simp⟩
  have hE1 : ∀ i, E 1 i = D i := by
    intro i
    ext y
    constructor
    · rintro ⟨⟨b, d⟩, ⟨hb, hd⟩, rfl⟩
      simpa using hd
    · intro hy
      obtain ⟨b, hb⟩ := hBne i
      exact ⟨(b, y), ⟨hb, hy⟩, by simp⟩
  have hnerve : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, ∀ J : Set ι,
      (∃ a, ∀ i ∈ J, a ∈ E t i) → ∃ a, ∀ i ∈ J, a ∈ E t' i := by
    rintro t ht t' - J ⟨y, hy⟩
    have h1 : ∃ a, ∀ i ∈ J, a ∈ B i := by
      rcases eq_or_lt_of_le ht.2 with h2 | h2
      · exact (hBD J).mpr ⟨y, fun i hi => by rw [← hE1 i, ← h2]; exact hy i hi⟩
      · refine ⟨(1 - t)⁻¹ • P y, fun i hi => ?_⟩
        obtain ⟨⟨b, d⟩, ⟨hb, hd⟩, hbd⟩ := hy i hi
        have h3 : (1 - t) • b + t • d = y := hbd
        have h4 : P y = (1 - t) • b := by
          rw [← h3, map_add, map_smul, map_smul, hPB i b hb, hPD i d hd, smul_zero, add_zero]
        rw [h4, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
        exact hb
    obtain ⟨b, hb⟩ := h1
    obtain ⟨d, hd⟩ := (hBD J).mp ⟨b, hb⟩
    exact ⟨_, fun i hi => ⟨(b, d), ⟨hb i hi, hd i hi⟩, rfl⟩⟩
  have h := rel_of_path htrans hsymm hNb (C := E) (fun t _ => hEne t) (fun t _ => hEc t)
    (fun t _ => hEconv t) hcont hnerve
  simp_rw [hE0, hE1] at h
  exact h

/-- The thickening of a union of convex sets in the first coordinates is equivalent to the
thickening of a complex. -/
lemma rel_nerve {N n m : ℕ} {Rel : (EuclideanSpace ℝ (Fin N) → ℝ) →
      (EuclideanSpace ℝ (Fin N) → ℝ) → Prop}
    (htrans : ∀ f g h, Rel f g → Rel g h → Rel f h) (hsymm : ∀ f g, Rel f g → Rel g f)
    (hNb : ∀ f g : EuclideanSpace ℝ (Fin N) → ℝ, Continuous f → Continuous g → ∀ R c₀ : ℝ, 0 < c₀ →
      (∀ v, R ≤ ‖v‖ → c₀ ≤ f v ∧ c₀ ≤ g v) →
      (∀ v, min (f v) (g v) ≤ 0 → 0 ≤ max (f v) (g v) → ∃ X : EuclideanSpace ℝ (Fin N),
        ∃ δ > 0, ∃ c > 0, ∀ u ∈ Metric.ball v δ, ∀ t : ℝ, 0 ≤ t → t ≤ δ →
          f u + c * t ≤ f (u + t • X) ∧ g u + c * t ≤ g (u + t • X)) → Rel f g)
    (hm : 0 < m) {B : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    (hBne : ∀ i, (B i).Nonempty) (hBc : ∀ i, IsCompact (B i)) (hBconv : ∀ i, Convex ℝ (B i))
    (hBn : ∀ i, ∀ b ∈ B i, ∀ j : Fin N, n ≤ (j : ℕ) → b j = 0)
    {K₀ : Finset (Finset (Fin m))}
    (hK₀ : ∀ J, J ∈ K₀ ↔ J.Nonempty ∧ ∃ a, ∀ i ∈ J, a ∈ B i)
    {enc : Finset (Fin m) → ℕ} (henc : Injective enc) (hencn : ∀ J, n ≤ enc J)
    (hencN : ∀ J, enc J < N) {K₁ : Finset (Finset ℕ)}
    (hK₁ : ∀ s, s ∈ K₁ ↔ ∃ A ⊆ K₀, A.Nonempty ∧ (∃ i, ∀ J ∈ A, i ∈ J) ∧ s = A.image enc) :
    ∃ r₁ > 0, ∀ r r' : ℝ, 0 < r → r < r₁ → 0 < r' → r' < r₁ →
      Rel (fun v => Metric.infDist v (⋃ i, B i) - r)
        (fun v => Metric.infDist v (⋃ s ∈ K₁, {y : EuclideanSpace ℝ (Fin N) |
            (∀ i, 0 ≤ y i) ∧ (∀ i : Fin N, (i : ℕ) ∉ s → y i = 0) ∧ ∑ i, y i = 1}) - r') := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let Δ : Finset ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun s => {y |
    (∀ i, 0 ≤ y i) ∧ (∀ i : Fin N, (i : ℕ) ∉ s → y i = 0) ∧ ∑ i, y i = 1}
  let A : Fin m → Finset (Finset (Fin m)) := fun i => K₀.filter fun J => i ∈ J
  have hA : ∀ i J, J ∈ A i ↔ J ∈ K₀ ∧ i ∈ J := fun i J => Finset.mem_filter
  have hsing : ∀ i, {i} ∈ A i := fun i => (hA i _).mpr ⟨(hK₀ _).mpr ⟨Finset.singleton_nonempty i, by
    obtain ⟨b, hb⟩ := hBne i
    exact ⟨b, fun j hj => by rw [Finset.mem_singleton.mp hj]; exact hb⟩⟩, Finset.mem_singleton_self i⟩
  let D : Fin m → Set (EuclideanSpace ℝ (Fin N)) := fun i => Δ ((A i).image enc)
  have hDne : ∀ i, (D i).Nonempty := fun i =>
    ⟨_, single_mem_simplex (N := N) ⟨enc {i}, hencN _⟩ (Finset.mem_image_of_mem enc (hsing i))⟩
  let P : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun y => WithLp.toLp 2 (fun j => if (j : ℕ) < n then y j else 0)
      map_add' := fun x y => by
        ext j
        by_cases hj : (j : ℕ) < n <;> simp [hj]
      map_smul' := fun c y => by
        ext j
        by_cases hj : (j : ℕ) < n <;> simp [hj] }
  have hP : ∀ y j, P y j = if (j : ℕ) < n then y j else 0 := fun y j => rfl
  obtain ⟨r₁, hr₁, h⟩ := rel_of_same_nerve htrans hsymm hNb hBne hBc hBconv hDne
    (fun i => isCompact_simplex N _) (fun i => convex_simplex N _) P (by
      intro i b hb
      ext j
      rw [hP]
      split_ifs with hj
      · rfl
      · exact (hBn i b hb j (not_lt.mp hj)).symm) (by
      intro i d hd
      ext j
      rw [hP]
      split_ifs with hj
      · refine hd.2.1 j fun hjA => ?_
        obtain ⟨J, -, hJ⟩ := Finset.mem_image.mp hjA
        have := hencn J
        omega
      · rfl) (by
      intro J
      by_cases hJ : J.Nonempty
      · constructor
        · rintro ⟨a, ha⟩
          have h1 : J.toFinset ∈ K₀ := (hK₀ _).mpr ⟨by simpa using hJ, a, fun i hi => ha i (by simpa using hi)⟩
          refine ⟨EuclideanSpace.single ⟨enc J.toFinset, hencN _⟩ 1, fun i hi => ?_⟩
          exact single_mem_simplex (N := N) _ (Finset.mem_image_of_mem enc
            ((hA i _).mpr ⟨h1, by simpa using hi⟩))
        · rintro ⟨y, hy⟩
          obtain ⟨i₀, hi₀⟩ := hJ
          obtain ⟨j, hj⟩ := exists_pos_of_sum (hy i₀ hi₀).1 (hy i₀ hi₀).2.2
          have h1 : ∀ i ∈ J, ∃ Q ∈ A i, enc Q = j := by
            intro i hi
            by_contra hcon
            exact hj.ne' ((hy i hi).2.1 j fun hjA => hcon (Finset.mem_image.mp hjA))
          obtain ⟨Q, hQ, hQj⟩ := h1 i₀ hi₀
          obtain ⟨a, ha⟩ := ((hK₀ Q).mp ((hA i₀ Q).mp hQ).1).2
          refine ⟨a, fun i hi => ha i ?_⟩
          obtain ⟨Q', hQ', hQ'j⟩ := h1 i hi
          have h2 : Q' = Q := henc (hQ'j.trans hQj.symm)
          rw [← h2]
          exact ((hA i Q').mp hQ').2
      · rw [not_nonempty_iff_eq_empty] at hJ
        subst hJ
        exact ⟨fun _ => ⟨0, by simp⟩, fun _ => ⟨0, by simp⟩⟩)
  have hU : (⋃ i, D i) = ⋃ s ∈ K₁, Δ s := by
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hy⟩
      exact ⟨(A i).image enc, (hK₁ _).mpr ⟨A i, Finset.filter_subset _ _, ⟨_, hsing i⟩,
        ⟨i, fun J hJ => ((hA i J).mp hJ).2⟩, rfl⟩, hy⟩
    · rintro ⟨s, hs, hy⟩
      obtain ⟨A', hA', -, ⟨i, hi⟩, rfl⟩ := (hK₁ s).mp hs
      refine ⟨i, hy.1, fun j hj => hy.2.1 j fun hjA => hj ?_, hy.2.2⟩
      obtain ⟨J, hJ, hJj⟩ := Finset.mem_image.mp hjA
      exact Finset.mem_image.mpr ⟨J, (hA i J).mpr ⟨hA' hJ, hi J hJ⟩, hJj⟩
  refine ⟨r₁, hr₁, fun r r' h1 h2 h3 h4 => ?_⟩
  have h5 := h r r' h1 h2 h3 h4
  rw [hU] at h5
  exact h5

end Nerve

section Net
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A defining function of a compact domain may be taken equal to one far away. -/
lemma exists_normalised {g : W → ℝ} (hg : ContDiff ℝ ∞ g) (hT : IsCompact {v | g v ≤ 0})
    (hreg : ∀ v, g v = 0 → fderiv ℝ g v ≠ 0) :
    ∃ g' : W → ℝ, ContDiff ℝ ∞ g' ∧ (∀ v, g v ≤ 0 → g' v = g v) ∧ (∀ v, g' v ≤ 0 → g v ≤ 0) ∧
      (∀ v, g' v = 0 → fderiv ℝ g' v ≠ 0) ∧ HasCompactSupport fun v => 1 - g' v := by
  obtain ⟨Z, hZ, hTZ⟩ := exists_compact_superset hT
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, W)
    hT.isClosed hTZ
  have hχs : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  have hχT : ∀ v, g v ≤ 0 → ∀ᶠ w in 𝓝 v, χ w = 1 := fun v hv =>
    (Filter.eventually_iff_exists_mem.mpr ⟨_, mem_nhdsSet_iff_forall.mp hχ1 v hv, fun _ h => h⟩)
  have h1 : ∀ v, 0 ≤ χ v ∧ χ v ≤ 1 := fun v => ⟨(hχI v).1, (hχI v).2⟩
  have hle : ∀ v, 1 - χ v * (1 - g v) ≤ 0 → g v ≤ 0 := by
    intro v hv
    by_contra hcon
    push Not at hcon
    rcases eq_or_lt_of_le (h1 v).1 with h2 | h2
    · rw [← h2] at hv; linarith
    · have h3 := mul_pos h2 hcon
      nlinarith [(h1 v).2]
  refine ⟨fun v => 1 - χ v * (1 - g v), contDiff_const.sub (hχs.mul (contDiff_const.sub hg)),
    fun v hv => ?_, hle, fun v hv => ?_, ?_⟩
  · show 1 - χ v * (1 - g v) = g v
    rw [(hχT v hv).self_of_nhds]; ring
  · have h2 : g v ≤ 0 := hle v (le_of_eq hv)
    have h3 : (fun v => 1 - χ v * (1 - g v)) =ᶠ[𝓝 v] g := by
      filter_upwards [hχT v h2] with w hw
      rw [hw]; ring
    rw [h3.fderiv_eq]
    refine hreg v ?_
    rw [← h3.self_of_nhds]
    exact hv
  · refine HasCompactSupport.intro hZ fun v hv => ?_
    show 1 - (1 - χ v * (1 - g v)) = 0
    rw [hχ0 v hv]; ring

/-- A fine net in the domain sees the gradient of the defining function. -/
lemma exists_net {g : W → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport fun v => 1 - g v)
    (hreg : ∀ v, g v = 0 → fderiv ℝ g v ≠ 0) (hne : ∃ v, g v ≤ 0) :
    ∃ (c ρ : ℝ) (m : ℕ) (x : Fin m → W), 0 < c ∧ c ≤ 1 / 2 ∧ 0 < ρ ∧ 0 < m ∧ (∀ i, g (x i) ≤ 0) ∧
      (∀ v, 0 ≤ g v → g v ≤ c → fderiv ℝ g v ≠ 0) ∧
      (∀ v i, (∀ k, dist v (x i) ≤ dist v (x k)) → g v ≤ c → ρ < dist v (x i) →
        0 < fderiv ℝ g v (v - x i)) ∧
      ∀ v i, (∀ k, dist v (x i) ≤ dist v (x k)) → c ≤ g v → dist v (x i) ≤ 2 * ρ →
        0 < fderiv ℝ g v (v - x i) ∧ ρ < dist v (x i) := by
  classical
  obtain ⟨Y, hY1, hY2⟩ := exists_riesz (E := W)
  have hsub : ∀ b < (1 : ℝ), IsCompact {v | g v ≤ b} := by
    intro b hb
    refine hc.isCompact.of_isClosed_subset (isClosed_le hg.continuous continuous_const) fun v hv => ?_
    refine subset_tsupport _ fun h => ?_
    have h1 : 1 - g v = 0 := h
    have h2 : g v ≤ b := hv
    linarith
  have hk : ContDiff ℝ ∞ fun v => 1 - g v := contDiff_const.sub hg
  have hdk : ∀ v, fderiv ℝ (fun v => 1 - g v) v = -fderiv ℝ g v := fun v => fderiv_const_sub 1
  have hdkc : HasCompactSupport (fderiv ℝ fun v => 1 - g v) := hc.fderiv ℝ
  have hdks : ContDiff ℝ ∞ (fderiv ℝ fun v => 1 - g v) := hk.fderiv_right (by simp)
  obtain ⟨L, hL⟩ := hdks.lipschitzWith_of_hasCompactSupport hdkc (by simp)
  obtain ⟨M, hM⟩ := hdks.continuous.bounded_above_of_compact_support hdkc
  have hM' : ∀ v, ‖fderiv ℝ g v‖ ≤ M := fun v => by
    have := hM v
    rwa [hdk, norm_neg] at this
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0)
  have hL' : ∀ x y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ L * ‖x - y‖ := by
    intro x y
    have h1 := hL.norm_sub_le x y
    rw [hdk, hdk] at h1
    have h2 : -fderiv ℝ g x - -fderiv ℝ g y = -(fderiv ℝ g x - fderiv ℝ g y) := by abel
    rwa [h2, norm_neg] at h1
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hup : ∀ v h, g (v + h) - g v ≤ fderiv ℝ g v h + L * ‖h‖ * ‖h‖ := fun v h =>
    taylor_le hgd hL0 hL' v h
  have hlow : ∀ v x, g v - g x - L * dist v x ^ 2 ≤ fderiv ℝ g v (v - x) := by
    intro v x
    have h1 := taylor_le (G := fun v => -g v) hgd.neg hL0 (fun x y => by
      have h2 : ∀ z, fderiv ℝ (fun v => -g v) z = -fderiv ℝ g z := fun z => fderiv_fun_neg
      rw [h2, h2]
      have h3 : -fderiv ℝ g x - -fderiv ℝ g y = -(fderiv ℝ g x - fderiv ℝ g y) := by abel
      rw [h3, norm_neg]
      exact hL' x y) v (x - v)
    have h2 : fderiv ℝ (fun v => -g v) v = -fderiv ℝ g v := fderiv_fun_neg
    rw [h2, add_sub_cancel] at h1
    have h3 : (-fderiv ℝ g v) (x - v) = fderiv ℝ g v (v - x) := by
      rw [ContinuousLinearMap.neg_apply, ← map_neg, neg_sub]
    rw [h3] at h1
    have h4 : ‖x - v‖ = dist v x := by rw [dist_comm, dist_eq_norm]
    rw [h4] at h1
    nlinarith
  -- the gradient bound
  obtain ⟨q, hq, hqF⟩ : ∃ q > 0, ∀ v ∈ {v | g v ≤ 1 / 2} ∩ {v | 0 ≤ g v},
      q ≤ max (g v) ‖fderiv ℝ g v‖ := by
    obtain ⟨q, hq, h⟩ := ((hsub (1 / 2) (by norm_num)).inter_right
      (isClosed_le continuous_const hg.continuous)).exists_forall_le'
      (f := fun v => max (g v) ‖fderiv ℝ g v‖) (a := 0)
      (hg.continuous.max (hg.continuous_fderiv (by simp)).norm).continuousOn (by
        rintro v ⟨-, hv⟩
        rcases eq_or_lt_of_le (show 0 ≤ g v from hv) with h0 | h0
        · exact lt_max_of_lt_right (norm_pos_iff.mpr (hreg v h0.symm))
        · exact lt_max_of_lt_left h0)
    exact ⟨q, hq, h⟩
  set c := min (1 / 2) (min (q / 2) (q ^ 2 / (10 * (L + 1)))) with hcdef
  have hc0 : 0 < c := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hc1 : c ≤ 1 / 2 := min_le_left _ _
  have hc2 : c ≤ q / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c * (10 * (L + 1)) ≤ q ^ 2 := by
    have : c ≤ q ^ 2 / (10 * (L + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hgrad : ∀ v, 0 ≤ g v → g v ≤ c → q ≤ ‖fderiv ℝ g v‖ := by
    intro v h0 h1
    rcases le_max_iff.mp (hqF v ⟨h1.trans hc1, h0⟩) with h2 | h2
    · linarith
    · exact h2
  set ρ := min 1 (c / (M + 4 * L + 1)) with hρdef
  have hρ0 : 0 < ρ := lt_min one_pos (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρ2 : (M + 4 * L) * ρ < c := by
    have h1 : ρ ≤ c / (M + 4 * L + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨t, htT, htf, htc⟩ := (hsub 0 one_pos).finite_cover_balls (e := ρ / 4) (by positivity)
  have : Finite t := htf
  have : Nonempty t := by
    obtain ⟨v, hv⟩ := hne
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.mp (htc hv)
    exact ⟨⟨x, hx⟩⟩
  obtain ⟨m, ⟨eq⟩⟩ := Finite.exists_equiv_fin t
  let x : Fin m → W := fun i => (eq.symm i).1
  have hxT : ∀ i, g (x i) ≤ 0 := fun i => htT (eq.symm i).2
  have hxc : ∀ v, g v ≤ 0 → ∃ i, dist v (x i) < ρ / 4 := by
    intro v hv
    obtain ⟨y, hy, hvy⟩ := mem_iUnion₂.mp (htc hv)
    refine ⟨eq ⟨y, hy⟩, ?_⟩
    show dist v (eq.symm (eq ⟨y, hy⟩)).1 < ρ / 4
    rw [eq.symm_apply_apply]
    exact hvy
  have hm : 0 < m := by
    obtain ⟨v, hv⟩ := hne
    obtain ⟨i, -⟩ := hxc v hv
    exact i.pos
  refine ⟨c, ρ, m, x, hc0, hc1, hρ0, hm, hxT, fun v h0 h1 h2 => ?_, fun v i hmin h1 h2 => ?_,
    fun v i hmin h1 h2 => ?_⟩
  · have h3 := hgrad v h0 h1
    rw [h2, norm_zero] at h3
    linarith
  · have hγ : 0 < g v := by
      by_contra hcon
      push Not at hcon
      obtain ⟨k, hk⟩ := hxc v hcon
      linarith [hmin k]
    set γ := g v with hγdef
    set p := ‖fderiv ℝ g v‖ with hp
    have hqp : q ≤ p := hgrad v hγ.le h1
    have hp0 : 0 < p := hq.trans_le hqp
    set τ := 2 * γ / p with hτ
    have hτ0 : 0 < τ := by positivity
    have hτp : τ * p = 2 * γ := by rw [hτ]; field_simp
    let h := -(τ / p) • Y (fderiv ℝ g v)
    have hh : ‖h‖ = τ := by
      show ‖-(τ / p) • Y (fderiv ℝ g v)‖ = τ
      rw [norm_smul, hY2, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      show τ / p * p = τ
      field_simp
    have hhg : fderiv ℝ g v h = -(2 * γ) := by
      show fderiv ℝ g v (-(τ / p) • Y (fderiv ℝ g v)) = _
      rw [map_smul, hY1, smul_eq_mul]
      show -(τ / p) * (p * p) = _
      rw [← hτp]; field_simp
    have hLγ : L * γ * 9 < q ^ 2 := by nlinarith
    have hq2 : q ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hq.le hqp 2
    have hyT : g (v + h) ≤ 0 := by
      have h3 := hup v h
      rw [hhg, hh] at h3
      have h4 : L * τ * τ ≤ γ := by
        refine le_of_mul_le_mul_right ?_ (show 0 < p ^ 2 by positivity)
        have h5 : L * τ * τ * p ^ 2 = L * (τ * p) ^ 2 := by ring
        rw [h5, hτp]
        nlinarith
      linarith
    obtain ⟨k, hk⟩ := hxc _ hyT
    have h3 : dist v (x k) ≤ τ + ρ / 4 := by
      have h4 := dist_triangle v (v + h) (x k)
      have h5 : dist v (v + h) = τ := by
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hh]
      linarith
    have h4 : dist v (x i) ≤ τ + ρ / 4 := (hmin k).trans h3
    have h5 : dist v (x i) * q ≤ 3 * γ := by
      have h6 : dist v (x i) ≤ 3 / 2 * τ := by linarith
      have h7 : dist v (x i) * q ≤ 3 / 2 * τ * p :=
        mul_le_mul h6 hqp hq.le (by positivity)
      nlinarith
    have h6 : L * dist v (x i) ^ 2 < γ := by
      refine lt_of_mul_lt_mul_right ?_ (sq_nonneg q)
      have h7 : (dist v (x i) * q) ^ 2 ≤ (3 * γ) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg dist_nonneg hq.le) h5 2
      have h8 : L * dist v (x i) ^ 2 * q ^ 2 = L * (dist v (x i) * q) ^ 2 := by ring
      rw [h8]
      nlinarith [mul_le_mul_of_nonneg_left h7 hL0]
    have h7 := hlow v (x i)
    linarith [hxT i]
  · have hD0 : 0 ≤ dist v (x i) := dist_nonneg
    constructor
    · have h3 := hlow v (x i)
      have h4 : dist v (x i) ^ 2 ≤ 4 * ρ := by nlinarith
      have h5 : L * dist v (x i) ^ 2 ≤ L * (4 * ρ) := mul_le_mul_of_nonneg_left h4 hL0
      have h6 : 0 ≤ M * ρ := by positivity
      linarith [hxT i]
    · by_contra hcon
      push Not at hcon
      have h3 := hup (x i) (v - x i)
      rw [add_sub_cancel, ← dist_eq_norm] at h3
      have h4 : fderiv ℝ g (x i) (v - x i) ≤ M * ρ := by
        refine (le_abs_self _).trans ?_
        rw [← Real.norm_eq_abs]
        refine ((fderiv ℝ g (x i)).le_opNorm _).trans ?_
        rw [← dist_eq_norm]
        exact mul_le_mul (hM' _) hcon hD0 hM0
      have h5 : L * dist v (x i) * dist v (x i) ≤ L * ρ := by
        have h6 : dist v (x i) * dist v (x i) ≤ ρ := by nlinarith
        nlinarith
      have h6 : 0 ≤ L * ρ := by positivity
      linarith [hxT i]

lemma infDist_closedBall_eq (v x : W) {ρ : ℝ} (hρ : 0 < ρ) :
    Metric.infDist v (Metric.closedBall x ρ) = max 0 (dist v x - ρ) := by
  have hne : (Metric.closedBall x ρ).Nonempty := ⟨x, Metric.mem_closedBall_self hρ.le⟩
  refine le_antisymm ?_ (max_le Metric.infDist_nonneg ?_)
  · rcases le_or_gt (dist v x) ρ with h | h
    · rw [Metric.infDist_zero_of_mem (Metric.mem_closedBall.mpr h)]
      exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      have hd : 0 < dist v x := hρ.trans h
      have h1 : x + (ρ / dist v x) • (v - x) ∈ Metric.closedBall x ρ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
        have : ρ / dist v x * dist v x = ρ := by field_simp
        rw [this]
      refine (Metric.infDist_le_dist_of_mem h1).trans ?_
      rw [dist_eq_norm]
      have h2 : v - (x + (ρ / dist v x) • (v - x)) = (1 - ρ / dist v x) • (v - x) := by
        rw [sub_smul, one_smul]; abel
      have h3 : ρ / dist v x ≤ 1 := (div_le_one hd).mpr h.le
      rw [h2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), ← dist_eq_norm]
      have : (1 - ρ / dist v x) * dist v x = dist v x - ρ := by field_simp
      rw [this]
  · obtain ⟨y, hy, hvy⟩ := (isCompact_closedBall x ρ).exists_infDist_eq_dist hne v
    rw [hvy]
    have h1 := dist_triangle v y x
    rw [Metric.mem_closedBall] at hy
    linarith

end Net

section Start

/-- The orthogonal splitting of a Euclidean space with its inclusions. -/
lemma exists_split_incl (n j : ℕ) :
    ∃ (π₁ : EuclideanSpace ℝ (Fin (n + j)) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (π₂ : EuclideanSpace ℝ (Fin (n + j)) →L[ℝ] EuclideanSpace ℝ (Fin j))
      (ι₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + j)))
      (ι₂ : EuclideanSpace ℝ (Fin j) →L[ℝ] EuclideanSpace ℝ (Fin (n + j))),
      (∀ u, ‖u‖ ^ 2 = ‖π₁ u‖ ^ 2 + ‖π₂ u‖ ^ 2) ∧ (∀ w, π₁ (ι₁ w) = w) ∧ (∀ w, π₂ (ι₁ w) = 0) ∧
      (∀ w, π₁ (ι₂ w) = 0) ∧ (∀ w, π₂ (ι₂ w) = w) ∧
      ∀ w (i : Fin (n + j)), n ≤ (i : ℕ) → ι₁ w i = 0 := by
  let π₁ : EuclideanSpace ℝ (Fin (n + j)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun u => WithLp.toLp 2 (fun i => u (Fin.castAdd j i))
      map_add' := fun u v => by ext i; simp
      map_smul' := fun c u => by ext i; simp }
  let π₂ : EuclideanSpace ℝ (Fin (n + j)) →ₗ[ℝ] EuclideanSpace ℝ (Fin j) :=
    { toFun := fun u => WithLp.toLp 2 (fun i => u (Fin.natAdd n i))
      map_add' := fun u v => by ext i; simp
      map_smul' := fun c u => by ext i; simp }
  let ι₁ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + j)) :=
    { toFun := fun w => WithLp.toLp 2 (Fin.addCases (fun i => w i) (fun _ => 0))
      map_add' := fun u v => by
        ext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
      map_smul' := fun c u => by
        ext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp }
  let ι₂ : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + j)) :=
    { toFun := fun w => WithLp.toLp 2 (Fin.addCases (fun _ => 0) (fun i => w i))
      map_add' := fun u v => by
        ext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
      map_smul' := fun c u => by
        ext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp }
  refine ⟨LinearMap.toContinuousLinearMap π₁, LinearMap.toContinuousLinearMap π₂,
    LinearMap.toContinuousLinearMap ι₁, LinearMap.toContinuousLinearMap ι₂, fun u => ?_, fun w => ?_,
    fun w => ?_, fun w => ?_, fun w => ?_, fun w i => ?_⟩
  · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_add]
    rfl
  · ext i
    show (Fin.addCases (fun i => w i) (fun _ => 0) (Fin.castAdd j i) : ℝ) = w i
    simp
  · ext i
    show (Fin.addCases (fun i => w i) (fun _ => 0) (Fin.natAdd n i) : ℝ) = 0
    simp
  · ext i
    show (Fin.addCases (fun _ => 0) (fun i => w i) (Fin.castAdd j i) : ℝ) = 0
    simp
  · ext i
    show (Fin.addCases (fun _ => 0) (fun i => w i) (Fin.natAdd n i) : ℝ) = w i
    simp
  · refine Fin.addCases (fun i hi => ?_) (fun i hi => ?_) i
    · have h1 := i.2
      have h2 : ((Fin.castAdd j i : Fin (n + j)) : ℕ) = i := rfl
      omega
    · show (Fin.addCases (fun i => w i) (fun _ => 0) (Fin.natAdd n i) : ℝ) = 0
      simp

variable {V W Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- The stabilised domain is equivalent to the thickening of a union of balls. -/
lemma rel_start {π₁ : V →L[ℝ] W} {π₂ : V →L[ℝ] Z} {ι₁ : W →L[ℝ] V}
    (hπ : ∀ u, ‖u‖ ^ 2 = ‖π₁ u‖ ^ 2 + ‖π₂ u‖ ^ 2) (hι1 : ∀ w, π₁ (ι₁ w) = w)
    (hι2 : ∀ w, π₂ (ι₁ w) = 0) {Rel : (V → ℝ) → (V → ℝ) → Prop}
    (htrans : ∀ f g h, Rel f g → Rel g h → Rel f h)
    (hNb : ∀ f g : V → ℝ, Continuous f → Continuous g → ∀ R c₀ : ℝ, 0 < c₀ →
      (∀ v, R ≤ ‖v‖ → c₀ ≤ f v ∧ c₀ ≤ g v) →
      (∀ v, min (f v) (g v) ≤ 0 → 0 ≤ max (f v) (g v) → ∃ X : V, ∃ δ > 0, ∃ c > 0,
        ∀ u ∈ Metric.ball v δ, ∀ t : ℝ, 0 ≤ t → t ≤ δ →
          f u + c * t ≤ f (u + t • X) ∧ g u + c * t ≤ g (u + t • X)) → Rel f g)
    {g : W → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport fun v => 1 - g v) {c ρ : ℝ} {m : ℕ}
    {x : Fin m → W} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (hρ : 0 < ρ) (hm : 0 < m)
    (hA : ∀ v, 0 ≤ g v → g v ≤ c → fderiv ℝ g v ≠ 0)
    (hB : ∀ v i, (∀ k, dist v (x i) ≤ dist v (x k)) → g v ≤ c → ρ < dist v (x i) →
      0 < fderiv ℝ g v (v - x i))
    (hC : ∀ v i, (∀ k, dist v (x i) ≤ dist v (x k)) → c ≤ g v → dist v (x i) ≤ 2 * ρ →
      0 < fderiv ℝ g v (v - x i) ∧ ρ < dist v (x i)) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ ρ) :
    Rel (fun u => g (π₁ u) + ‖π₂ u‖ ^ 2)
      (fun u => Metric.infDist u (⋃ i, ι₁ '' Metric.closedBall (x i) ρ) - r) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hGs : ContDiff ℝ ∞ fun u => g (π₁ u) + ‖π₂ u‖ ^ 2 :=
    (hg.comp π₁.contDiff).add ((contDiff_norm_sq ℝ).comp π₂.contDiff)
  have hGd : ∀ u X, fderiv ℝ (fun u => g (π₁ u) + ‖π₂ u‖ ^ 2) u X =
      fderiv ℝ g (π₁ u) (π₁ X) + 2 * inner ℝ (π₂ u) (π₂ X) := by
    intro u X
    have h1 : HasFDerivAt (fun u => g (π₁ u)) ((fderiv ℝ g (π₁ u)).comp π₁) u :=
      ((hg.differentiable (by simp) (π₁ u)).hasFDerivAt).comp u π₁.hasFDerivAt
    have h2 : HasFDerivAt (fun u => ‖π₂ u‖ ^ 2) ((2 • innerSL ℝ (π₂ u)).comp π₂) u :=
      HasFDerivAt.comp u (g := fun a : Z => ‖a‖ ^ 2)
        (hasStrictFDerivAt_norm_sq (π₂ u)).hasFDerivAt π₂.hasFDerivAt
    have h3 : HasFDerivAt (fun u => g (π₁ u) + ‖π₂ u‖ ^ 2)
        ((fderiv ℝ g (π₁ u)).comp π₁ + (2 • innerSL ℝ (π₂ u)).comp π₂) u := h1.add h2
    rw [h3.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, two_smul,
      innerSL_apply_apply]
    ring
  have hdist : ∀ u w, dist u (ι₁ w) ^ 2 = dist (π₁ u) w ^ 2 + ‖π₂ u‖ ^ 2 := by
    intro u w
    rw [dist_eq_norm, dist_eq_norm, hπ, map_sub, map_sub, hι1, hι2, sub_zero]
  have hflat : ∀ u, π₂ u = 0 → ι₁ (π₁ u) = u := by
    intro u hu
    have h1 := hdist u (π₁ u)
    rw [hu, dist_self, norm_zero, zero_pow two_ne_zero, add_zero] at h1
    exact (dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)).symm
  have hiso : Isometry ι₁ := by
    refine AddMonoidHomClass.isometry_of_norm ι₁ fun w => ?_
    have h1 := hπ (ι₁ w)
    rw [hι1, hι2, norm_zero, zero_pow two_ne_zero, add_zero] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1
  let B : Fin m → Set V := fun i => ι₁ '' Metric.closedBall (x i) ρ
  have hBne : ∀ i, (B i).Nonempty := fun i => ⟨_, ⟨x i, Metric.mem_closedBall_self hρ.le, rfl⟩⟩
  have hBc : ∀ i, IsCompact (B i) := fun i => (isCompact_closedBall _ _).image ι₁.continuous
  have hBconv : ∀ i, Convex ℝ (B i) := fun i =>
    (convex_closedBall (x i) ρ).linear_image (ι₁ : W →ₗ[ℝ] V)
  have hφ : ∀ i v, Metric.infDist (ι₁ v) (B i) = max 0 (dist v (x i) - ρ) := fun i v => by
    rw [Metric.infDist_image hiso, infDist_closedBall_eq v (x i) hρ]
  have hdc : Continuous fun u => Metric.infDist u (⋃ i, B i) - r :=
    (Metric.continuous_infDist_pt _).sub continuous_const
  -- far away
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, ∀ u : V, R₁ ≤ ‖u‖ → 1 ≤ g (π₁ u) + ‖π₂ u‖ ^ 2 := by
    obtain ⟨M, hM⟩ := (continuous_const.sub hg.continuous).bounded_above_of_compact_support hgc
    obtain ⟨R₀, hR₀⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : W)
    refine ⟨|R₀| + |M| + 1, fun u hu => ?_⟩
    have h1 : 1 - g (π₁ u) ≤ M := (le_abs_self _).trans (hM (π₁ u))
    rcases le_or_gt M (‖π₂ u‖ ^ 2) with h2 | h2
    · linarith
    · have h3 : R₀ < ‖π₁ u‖ := by
        by_contra hcon
        push Not at hcon
        have h4 : ‖π₁ u‖ ≤ |R₀| := hcon.trans (le_abs_self _)
        have h5 : ‖π₁ u‖ ^ 2 ≤ |R₀| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
        have h6 : (|R₀| + |M| + 1) ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
        have h7 := hπ u
        have h8 := le_abs_self M
        nlinarith [abs_nonneg R₀, abs_nonneg M, mul_nonneg (abs_nonneg R₀) (abs_nonneg M)]
      have h4 : 1 - g (π₁ u) = 0 := by
        by_contra hcon
        have h5 := hR₀ (subset_tsupport _ hcon)
        rw [Metric.mem_closedBall, dist_zero_right] at h5
        linarith
      nlinarith [sq_nonneg ‖π₂ u‖]
  -- growth of the smooth function
  have hup : ∀ u, π₂ u ≠ 0 → 0 < fderiv ℝ (fun u => g (π₁ u) + ‖π₂ u‖ ^ 2) u (u - ι₁ (π₁ u)) := by
    intro u hu
    have h1 : π₁ (u - ι₁ (π₁ u)) = 0 := by rw [map_sub, hι1, sub_self]
    have h2 : π₂ (u - ι₁ (π₁ u)) = π₂ u := by rw [map_sub, hι2, sub_zero]
    rw [hGd, h1, h2, map_zero, zero_add, real_inner_self_eq_norm_sq]
    have := norm_pos_iff.mpr hu
    positivity
  have step1 : Rel (fun u => g (π₁ u) + ‖π₂ u‖ ^ 2) (fun u => g (π₁ u) + ‖π₂ u‖ ^ 2 - c) := by
    refine hNb _ _ hGs.continuous (hGs.continuous.sub continuous_const) R₁ (1 / 2) (by norm_num)
      (fun u hu => ⟨by linarith [hR₁ u hu], by linarith [hR₁ u hu]⟩) fun u hmin hmax => ?_
    have h1 : 0 ≤ g (π₁ u) + ‖π₂ u‖ ^ 2 := by
      rcases le_max_iff.mp hmax with h | h <;> linarith
    have h2 : g (π₁ u) + ‖π₂ u‖ ^ 2 ≤ c := by
      rcases min_le_iff.mp hmin with h | h <;> linarith
    obtain ⟨X, hX⟩ : ∃ X, 0 < fderiv ℝ (fun u => g (π₁ u) + ‖π₂ u‖ ^ 2) u X := by
      by_cases hu : π₂ u = 0
      · rw [hu, norm_zero, zero_pow two_ne_zero, add_zero] at h1 h2
        obtain ⟨T, hT, -⟩ := exists_riesz (E := W)
        refine ⟨ι₁ (T (fderiv ℝ g (π₁ u))), ?_⟩
        rw [hGd, hι1, hT, hu, inner_zero_left, mul_zero, add_zero]
        have := norm_pos_iff.mpr (hA _ h1 h2)
        positivity
      · exact ⟨_, hup u hu⟩
    obtain ⟨δ, hδ, c', hc', h3⟩ := growth_of_fderiv_pos hGs hX
    refine ⟨X, δ, hδ, c', hc', fun u' hu' t ht0 ht1 => ⟨h3 u' hu' t ht0 ht1, ?_⟩⟩
    have h4 : g (π₁ u') + ‖π₂ u'‖ ^ 2 + c' * t ≤ g (π₁ (u' + t • X)) + ‖π₂ (u' + t • X)‖ ^ 2 :=
      h3 u' hu' t ht0 ht1
    show g (π₁ u') + ‖π₂ u'‖ ^ 2 - c + c' * t ≤ g (π₁ (u' + t • X)) + ‖π₂ (u' + t • X)‖ ^ 2 - c
    linarith
  refine htrans _ _ _ step1 ?_
  obtain ⟨R₂, hR₂⟩ := (isCompact_iUnion hBc).isBounded.subset_closedBall (0 : V)
  refine hNb _ _ (hGs.continuous.sub continuous_const) hdc (max R₁ (R₂ + r + 1)) (1 / 2) (by norm_num)
    (fun u hu => ⟨by linarith [hR₁ u ((le_max_left _ _).trans hu)], ?_⟩) fun u hmin hmax => ?_
  · obtain ⟨y, hy, huy⟩ := (isCompact_iUnion hBc).exists_infDist_eq_dist
      ((hBne ⟨0, hm⟩).mono (subset_iUnion B _)) u
    have h3 : ‖y‖ ≤ R₂ := by simpa using hR₂ hy
    have h4 : ‖u‖ - ‖y‖ ≤ dist u y := by rw [dist_eq_norm]; exact norm_sub_norm_le u y
    have h5 := (le_max_right R₁ (R₂ + r + 1)).trans hu
    show 1 / 2 ≤ Metric.infDist u (⋃ i, B i) - r
    linarith
  · have hmin' : min (g (π₁ u) + ‖π₂ u‖ ^ 2 - c) (Metric.infDist u (⋃ i, B i) - r) ≤ 0 := hmin
    have hmax' : 0 ≤ max (g (π₁ u) + ‖π₂ u‖ ^ 2 - c) (Metric.infDist u (⋃ i, B i) - r) := hmax
    have hcomb : ∀ a : V, 0 < fderiv ℝ (fun u => g (π₁ u) + ‖π₂ u‖ ^ 2) u (u - a) →
        (∀ i, Metric.infDist u (B i) ≤ Metric.infDist u (⋃ i, B i) →
          Metric.infDist a (B i) < Metric.infDist u (B i)) →
        ∃ X : V, ∃ δ > 0, ∃ c' > 0, ∀ u' ∈ Metric.ball u δ, ∀ t : ℝ, 0 ≤ t → t ≤ δ →
          g (π₁ u') + ‖π₂ u'‖ ^ 2 - c + c' * t ≤
            g (π₁ (u' + t • X)) + ‖π₂ (u' + t • X)‖ ^ 2 - c ∧
          Metric.infDist u' (⋃ i, B i) - r + c' * t ≤
            Metric.infDist (u' + t • X) (⋃ i, B i) - r := by
      intro a h1 h2
      obtain ⟨δ, hδ, c₁, hc₁, h3⟩ := growth_of_fderiv_pos hGs h1
      obtain ⟨δ', hδ', c₂, hc₂, h4⟩ := growth_infDist hBne hBc hBconv h2
      refine ⟨u - a, min δ δ', lt_min hδ hδ', min c₁ c₂, lt_min hc₁ hc₂,
        fun u' hu' t ht0 ht1 => ⟨?_, ?_⟩⟩
      · have h5 : g (π₁ u') + ‖π₂ u'‖ ^ 2 + c₁ * t ≤
            g (π₁ (u' + t • (u - a))) + ‖π₂ (u' + t • (u - a))‖ ^ 2 :=
          h3 u' (Metric.ball_subset_ball (min_le_left _ _) hu') t ht0 (ht1.trans (min_le_left _ _))
        have h6 : min c₁ c₂ * t ≤ c₁ * t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht0
        linarith
      · have h5 := h4 u' (Metric.ball_subset_ball (min_le_right _ _) hu') t ht0
          (ht1.trans (min_le_right _ _))
        have h6 : min c₁ c₂ * t ≤ c₂ * t := mul_le_mul_of_nonneg_right (min_le_right _ _) ht0
        linarith
    by_cases hu : π₂ u = 0
    · set v := π₁ u with hv
      have huv : ι₁ v = u := hflat u hu
      have hG : g v + ‖π₂ u‖ ^ 2 = g v := by rw [hu, norm_zero, zero_pow two_ne_zero, add_zero]
      rw [hG] at hmin' hmax'
      have hφu : ∀ i, Metric.infDist u (B i) = max 0 (dist v (x i) - ρ) := fun i => by
        rw [← huv]; exact hφ i v
      obtain ⟨q, hq⟩ := Finite.exists_min fun i => dist v (x i)
      have hqρ : ρ < dist v (x q) := by
        by_contra hcon
        push Not at hcon
        have h1 : Metric.infDist u (⋃ i, B i) ≤ 0 := by
          refine (infDist_iUnion_le hBne u q).trans ?_
          rw [hφu]
          exact max_le le_rfl (by linarith)
        have h2 : c ≤ g v := by
          rcases le_max_iff.mp hmax' with h | h <;> linarith
        exact absurd (hC v q hq h2 (by linarith)).2 (not_lt.mpr hcon)
      have hpos : ∀ i, ρ < dist v (x i) := fun i => hqρ.trans_le (hq i)
      have hφu' : ∀ i, Metric.infDist u (B i) = dist v (x i) - ρ := fun i => by
        rw [hφu, max_eq_right (by linarith [hpos i])]
      have hnear : ∀ i, Metric.infDist u (B i) ≤ Metric.infDist u (⋃ i, B i) →
          0 < fderiv ℝ g v (v - x i) := by
        intro i hi
        have h1 : ∀ k, dist v (x i) ≤ dist v (x k) := fun k => by
          have h2 := hi.trans (infDist_iUnion_le hBne u k)
          rw [hφu', hφu'] at h2
          linarith
        rcases le_or_gt (g v) c with h2 | h2
        · exact hB v i h1 h2 (hpos i)
        · have h3 : Metric.infDist u (⋃ i, B i) ≤ r := by
            rcases min_le_iff.mp hmin' with h | h <;> linarith
          rw [hφu'] at hi
          exact (hC v i h1 h2.le (by linarith)).1
      let Y : W := (InnerProductSpace.toDual ℝ W).symm (fderiv ℝ g v)
      have hY : ∀ z, inner ℝ Y z = fderiv ℝ g v z := fun z => InnerProductSpace.toDual_symm_apply
      have hYpos : 0 < fderiv ℝ g v Y := by
        obtain ⟨i, hi⟩ := exists_infDist_iUnion hBne hBc u
        have h1 := hnear i hi.le
        rw [← hY, real_inner_self_eq_norm_sq]
        have h2 : Y ≠ 0 := by
          intro h0
          rw [← hY, h0, inner_zero_left] at h1
          exact lt_irrefl _ h1
        have := norm_pos_iff.mpr h2
        positivity
      have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ i, Metric.infDist u (B i) ≤ Metric.infDist u (⋃ i, B i) →
          Metric.infDist (ι₁ (v - s • Y)) (B i) < Metric.infDist u (B i) := by
        rw [eventually_all]
        intro i
        by_cases hi : Metric.infDist u (B i) ≤ Metric.infDist u (⋃ i, B i)
        · have h1 := hnear i hi
          have h2 : ∀ᶠ s : ℝ in 𝓝[>] 0, s < 2 * fderiv ℝ g v (v - x i) / (‖Y‖ ^ 2 + 1) :=
            mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
          filter_upwards [h2, self_mem_nhdsWithin] with s hs hs0 _
          have hs0' : 0 < s := hs0
          rw [lt_div_iff₀ (by positivity)] at hs
          rw [hφ, hφu']
          refine max_lt (by linarith [hpos i]) ?_
          have h3 : dist (v - s • Y) (x i) < dist v (x i) := by
            refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
            rw [dist_eq_norm, dist_eq_norm]
            have h4 : v - s • Y - x i = (v - x i) - s • Y := by abel
            rw [h4, norm_sub_sq_real, inner_smul_right, real_inner_comm, hY, norm_smul,
              Real.norm_eq_abs, abs_of_pos hs0', mul_pow]
            nlinarith
          linarith
        · exact Eventually.of_forall fun s h => absurd h hi
      obtain ⟨s, hs, hs0⟩ := (hev.and self_mem_nhdsWithin).exists
      have hs0' : 0 < s := hs0
      refine hcomb (ι₁ (v - s • Y)) ?_ hs
      rw [hGd, hu, inner_zero_left, mul_zero, add_zero, map_sub, hι1, ← hv, sub_sub_cancel, map_smul,
        smul_eq_mul]
      exact mul_pos hs0' hYpos
    · refine hcomb (ι₁ (π₁ u)) (hup u hu) fun i _ => ?_
      obtain ⟨y, ⟨w, hw, rfl⟩, huy⟩ := (hBc i).exists_infDist_eq_dist (hBne i) u
      rw [huy]
      refine lt_of_le_of_lt (Metric.infDist_le_dist_of_mem ⟨w, hw, rfl⟩) ?_
      refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
      rw [hdist, hdist, hι1, hι2, norm_zero, zero_pow two_ne_zero, add_zero]
      have := norm_pos_iff.mpr hu
      have h1 : 0 < ‖π₂ u‖ ^ 2 := by positivity
      linarith

/-- A space homotopically dominated by a contractible space is contractible. -/
lemma contractible_of_dominated {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] (p : C(X, Y)) (j : C(Y, X))
    (h : (ContinuousMap.id X).Homotopic (j.comp p)) : ContractibleSpace X := by
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨y, hy⟩ := (contractible_iff_id_nullhomotopic Y).mp inferInstance
  refine ⟨j y, h.trans ?_⟩
  have h1 : (j.comp ((ContinuousMap.id Y).comp p)).Homotopic
      (j.comp ((ContinuousMap.const Y y).comp p)) :=
    (ContinuousMap.Homotopic.refl j).comp (hy.comp (ContinuousMap.Homotopic.refl p))
  have h2 : j.comp ((ContinuousMap.id Y).comp p) = j.comp p := by ext z; rfl
  have h3 : j.comp ((ContinuousMap.const Y y).comp p) = ContinuousMap.const X (j y) := by ext z; rfl
  rwa [h2, h3] at h1

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ Z] in
lemma contractible_sublevel {π₁ : V →L[ℝ] W} {π₂ : V →L[ℝ] Z} {ι₁ : W →L[ℝ] V}
    (hι1 : ∀ w, π₁ (ι₁ w) = w) (hι2 : ∀ w, π₂ (ι₁ w) = 0) {g : W → ℝ}
    (hT : ContractibleSpace {v | g v ≤ 0}) :
    ContractibleSpace {u | g (π₁ u) + ‖π₂ u‖ ^ 2 ≤ 0} := by
  let p : C({u | g (π₁ u) + ‖π₂ u‖ ^ 2 ≤ 0}, {v | g v ≤ 0}) :=
    ⟨fun u => ⟨π₁ u.1, by
      have h1 : g (π₁ u.1) + ‖π₂ u.1‖ ^ 2 ≤ 0 := u.2
      show g (π₁ u.1) ≤ 0
      nlinarith [sq_nonneg ‖π₂ u.1‖]⟩, by fun_prop⟩
  let j : C({v | g v ≤ 0}, {u | g (π₁ u) + ‖π₂ u‖ ^ 2 ≤ 0}) :=
    ⟨fun v => ⟨ι₁ v.1, by
      have h1 : g v.1 ≤ 0 := v.2
      show g (π₁ (ι₁ v.1)) + ‖π₂ (ι₁ v.1)‖ ^ 2 ≤ 0
      rw [hι1, hι2, norm_zero]
      linarith⟩, by fun_prop⟩
  refine contractible_of_dominated p j ?_
  refine ⟨⟨⟨fun s => ⟨ι₁ (π₁ s.2.1) + (1 - (s.1 : ℝ)) • (s.2.1 - ι₁ (π₁ s.2.1)), ?_⟩, ?_⟩, ?_, ?_⟩⟩
  · have h1 : g (π₁ s.2.1) + ‖π₂ s.2.1‖ ^ 2 ≤ 0 := s.2.2
    show g (π₁ (ι₁ (π₁ s.2.1) + (1 - (s.1 : ℝ)) • (s.2.1 - ι₁ (π₁ s.2.1)))) +
      ‖π₂ (ι₁ (π₁ s.2.1) + (1 - (s.1 : ℝ)) • (s.2.1 - ι₁ (π₁ s.2.1)))‖ ^ 2 ≤ 0
    rw [map_add, map_smul, map_sub, hι1, sub_self, smul_zero, add_zero, map_add, map_smul, map_sub,
      hι2, sub_zero, zero_add]
    have h2 : ‖(1 - (s.1 : ℝ)) • π₂ s.2.1‖ ≤ ‖π₂ s.2.1‖ := by
      rw [norm_smul]
      have h3 : ‖1 - (s.1 : ℝ)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [s.1.2.1, s.1.2.2]
      nlinarith [norm_nonneg (π₂ s.2.1)]
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith
  · refine Continuous.subtype_mk ?_ _
    fun_prop
  · intro z
    apply Subtype.ext
    simp
  · intro z
    apply Subtype.ext
    simp [p, j]

end Start

section Realisation

/-- A neighbourhood of the geometric realisation of a finite complex dominates it. -/
lemma contractible_realisation {N : ℕ} {K : Finset (Finset ℕ)} (hN : ∀ s ∈ K, ∀ i ∈ s, i < N)
    (hne : (⋃ s ∈ K, {y : EuclideanSpace ℝ (Fin N) | (∀ i, 0 ≤ y i) ∧
      (∀ i : Fin N, (i : ℕ) ∉ s → y i = 0) ∧ ∑ i, y i = 1}).Nonempty)
    {S : Set (EuclideanSpace ℝ (Fin N))} (hS : ContractibleSpace S)
    (h1 : (⋃ s ∈ K, {y : EuclideanSpace ℝ (Fin N) | (∀ i, 0 ≤ y i) ∧
      (∀ i : Fin N, (i : ℕ) ∉ s → y i = 0) ∧ ∑ i, y i = 1}) ⊆ S) {η : ℝ} (hη0 : 0 < η)
    (hη : 2 * N * η < 1)
    (h2 : ∀ v ∈ S, Metric.infDist v (⋃ s ∈ K, {y : EuclideanSpace ℝ (Fin N) | (∀ i, 0 ≤ y i) ∧
      (∀ i : Fin N, (i : ℕ) ∉ s → y i = 0) ∧ ∑ i, y i = 1}) ≤ η) :
    ContractibleSpace {y : ℕ → ℝ | (∀ i, 0 ≤ y i) ∧
      ∃ s ∈ K, (∀ i ∉ s, y i = 0) ∧ ∑ i ∈ s, y i = 1} := by
  classical
  -- every point of the neighbourhood is close to a simplex
  have key : ∀ v ∈ S, ∃ s ∈ K, (∀ i : Fin N, (i : ℕ) ∉ s → v i ≤ η) ∧
      1 - 2 * N * η ≤ ∑ i, (v i - η) := by
    intro v hv
    have hc : IsCompact (⋃ s ∈ K, {y : EuclideanSpace ℝ (Fin N) | (∀ i, 0 ≤ y i) ∧
      (∀ i : Fin N, (i : ℕ) ∉ s → y i = 0) ∧ ∑ i, y i = 1}) :=
      K.isCompact_biUnion fun s _ => isCompact_simplex N s
    obtain ⟨z, hz, hvz⟩ := hc.exists_infDist_eq_dist hne v
    have h3 : dist v z ≤ η := hvz ▸ h2 v hv
    simp only [mem_iUnion] at hz
    obtain ⟨s, hs, hz0, hz1, hz2⟩ := hz
    have h4 : ∀ i, |v i - z i| ≤ η := fun i => by
      have h5 : ‖(v - z) i‖ ≤ ‖v - z‖ := PiLp.norm_apply_le (v - z) i
      rw [← dist_eq_norm] at h5
      exact h5.trans h3
    refine ⟨s, hs, fun i hi => ?_, ?_⟩
    · have h5 := (abs_le.mp (h4 i)).2
      rw [hz1 i hi] at h5
      linarith
    · calc 1 - 2 * N * η = ∑ i : Fin N, (z i - 2 * η) := by
            rw [Finset.sum_sub_distrib, hz2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            ring
        _ ≤ ∑ i, (v i - η) := Finset.sum_le_sum fun i _ => by
            have h5 := (abs_le.mp (h4 i)).1
            linarith
  let μ : EuclideanSpace ℝ (Fin N) → ℕ → ℝ :=
    fun v i => if h : i < N then max (v ⟨i, h⟩ - η) 0 else 0
  let σ : EuclideanSpace ℝ (Fin N) → ℝ := fun v => ∑ i : Fin N, max (v i - η) 0
  have hsum : ∀ (f : ℕ → ℝ), ∀ s ∈ K, (∀ i ∉ s, f i = 0) → ∑ i : Fin N, f i = ∑ i ∈ s, f i := by
    intro f s hs hf
    rw [← Finset.sum_range (fun i => f i)]
    refine (Finset.sum_subset (fun i hi => Finset.mem_range.mpr (hN s hs i hi)) ?_).symm
    intro i _ hi
    exact hf i hi
  have hσ : ∀ v ∈ S, 0 < σ v := by
    intro v hv
    obtain ⟨s, -, -, h4⟩ := key v hv
    have h5 : ∑ i, (v i - η) ≤ σ v := Finset.sum_le_sum fun i _ => le_max_left _ _
    linarith
  have hμ0 : ∀ v i, 0 ≤ μ v i := by
    intro v i
    by_cases h : i < N
    · simp only [μ, h, dif_pos]; exact le_max_right _ _
    · simp only [μ, h, dif_neg, not_false_eq_true]; exact le_rfl
  have hμσ : ∀ v, ∑ i : Fin N, μ v i = σ v := by
    intro v
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [μ, i.2, dif_pos]
  have hmem : ∀ v ∈ S, ∀ s ∈ K, (∀ i : Fin N, (i : ℕ) ∉ s → v i ≤ η) →
      (∀ i ∉ s, μ v i / σ v = 0) ∧ ∑ i ∈ s, μ v i / σ v = 1 := by
    intro v hv s hs hvs
    have h3 : ∀ i ∉ s, μ v i = 0 := by
      intro i hi
      by_cases h : i < N
      · simp only [μ, h, dif_pos]
        exact max_eq_right (by linarith [hvs ⟨i, h⟩ hi])
      · simp only [μ, h, dif_neg, not_false_eq_true]
    refine ⟨fun i hi => by rw [h3 i hi, zero_div], ?_⟩
    rw [← Finset.sum_div, ← hsum _ s hs h3, hμσ, div_self (hσ v hv).ne']
  have hμc : ∀ i, Continuous fun v => μ v i := by
    intro i
    by_cases h : i < N
    · simp only [μ, h, dif_pos]
      fun_prop
    · simp only [μ, h, dif_neg, not_false_eq_true]
      exact continuous_const
  have hσc : Continuous σ := by
    refine continuous_finset_sum _ fun i _ => ?_
    fun_prop
  let P : Set (ℕ → ℝ) := {y : ℕ → ℝ | (∀ i, 0 ≤ y i) ∧
      ∃ s ∈ K, (∀ i ∉ s, y i = 0) ∧ ∑ i ∈ s, y i = 1}
  have hbmem : ∀ y ∈ P, (WithLp.toLp 2 (fun i : Fin N => y i) : EuclideanSpace ℝ (Fin N)) ∈ S := by
    rintro y ⟨hy0, s, hs, hy1, hy2⟩
    refine h1 (mem_iUnion₂.mpr ⟨s, hs, fun i => hy0 i, fun i hi => hy1 i hi, ?_⟩)
    show ∑ i : Fin N, y i = 1
    rw [hsum y s hs hy1, hy2]
  let a : C(S, P) :=
    ⟨fun v => ⟨fun i => μ v.1 i / σ v.1, fun i => div_nonneg (hμ0 _ _) (hσ v.1 v.2).le, by
        obtain ⟨s, hs, h4, -⟩ := key v.1 v.2
        exact ⟨s, hs, hmem v.1 v.2 s hs h4⟩⟩, by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      exact ((hμc i).comp continuous_subtype_val).div (hσc.comp continuous_subtype_val)
        fun v => (hσ v.1 v.2).ne'⟩
  let b : C(P, S) :=
    ⟨fun y => ⟨WithLp.toLp 2 (fun i : Fin N => y.1 i), hbmem y.1 y.2⟩, by
      refine Continuous.subtype_mk ?_ _
      refine (PiLp.continuous_toLp 2 _).comp ?_
      exact continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val⟩
  have hab : ∀ y : P, ∀ s ∈ K, (∀ i ∉ s, y.1 i = 0) →
      (∀ i ∉ s, (a (b y)).1 i = 0) ∧ ∑ i ∈ s, (a (b y)).1 i = 1 := by
    intro y s hs hys
    refine hmem (b y).1 (b y).2 s hs fun i hi => ?_
    show y.1 i ≤ η
    rw [hys i hi]
    exact hη0.le
  refine contractible_of_dominated (X := P) b a ?_
  refine ⟨⟨⟨fun z => ⟨fun i => (1 - (z.1 : ℝ)) * z.2.1 i + (z.1 : ℝ) * (a (b z.2)).1 i, ?_, ?_⟩, ?_⟩,
    ?_, ?_⟩⟩
  · intro i
    have h3 : 0 ≤ 1 - (z.1 : ℝ) := by linarith [z.1.2.2]
    exact add_nonneg (mul_nonneg h3 (z.2.2.1 i)) (mul_nonneg z.1.2.1 ((a (b z.2)).2.1 i))
  · obtain ⟨-, s, hs, hy1, hy2⟩ := z.2.2
    obtain ⟨h3, h4⟩ := hab z.2 s hs hy1
    refine ⟨s, hs, fun i hi => ?_, ?_⟩
    · show (1 - (z.1 : ℝ)) * z.2.1 i + (z.1 : ℝ) * (a (b z.2)).1 i = 0
      rw [hy1 i hi, h3 i hi]; ring
    · show ∑ i ∈ s, ((1 - (z.1 : ℝ)) * z.2.1 i + (z.1 : ℝ) * (a (b z.2)).1 i) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hy2, h4]; ring
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h3 : Continuous fun z : unitInterval × P => z.2.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have h4 : Continuous fun z : unitInterval × P => (a (b z.2)).1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp
        (a.continuous.comp (b.continuous.comp continuous_snd)))
    have h5 : Continuous fun z : unitInterval × P => (z.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h5).mul h3).add (h5.mul h4)
  · intro y
    apply Subtype.ext
    funext i
    show (1 - ((0 : unitInterval) : ℝ)) * y.1 i + ((0 : unitInterval) : ℝ) * (a (b y)).1 i = y.1 i
    simp
  · intro y
    apply Subtype.ext
    funext i
    show (1 - ((1 : unitInterval) : ℝ)) * y.1 i + ((1 : unitInterval) : ℝ) * (a (b y)).1 i =
      (a (b y)).1 i
    simp

end Realisation

section Assembly

/-- Complexes related by elementary expansions have equivalent thickenings. -/
lemma rel_chain {K K' : Finset (Finset ℕ)}
    (h : Relation.EqvGen (fun K K' : Finset (Finset ℕ) =>
      (∀ s ∈ K, s.Nonempty) ∧ (∀ s ∈ K, ∀ t ⊆ s, t.Nonempty → t ∈ K) ∧
      ∃ σ a, a ∈ σ ∧ (σ.erase a).Nonempty ∧ σ ∉ K ∧ σ.erase a ∉ K ∧
        (∀ t ⊆ σ, t.Nonempty → t ≠ σ → t ≠ σ.erase a → t ∈ K) ∧
        K' = insert σ (insert (σ.erase a) K)) K K') :
    K = K' ∨ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ Rel : (EuclideanSpace ℝ (Fin N) → ℝ) →
        (EuclideanSpace ℝ (Fin N) → ℝ) → Prop,
      (∀ f g h, Rel f g → Rel g h → Rel f h) → (∀ f g, Rel f g → Rel g f) →
      (∀ f g : EuclideanSpace ℝ (Fin N) → ℝ, Continuous f → Continuous g → ∀ R c₀ : ℝ, 0 < c₀ →
        (∀ v, R ≤ ‖v‖ → c₀ ≤ f v ∧ c₀ ≤ g v) →
        (∀ v, min (f v) (g v) ≤ 0 → 0 ≤ max (f v) (g v) → ∃ X : EuclideanSpace ℝ (Fin N),
          ∃ δ > 0, ∃ c > 0, ∀ u ∈ Metric.ball v δ, ∀ t : ℝ, 0 ≤ t → t ≤ δ →
            f u + c * t ≤ f (u + t • X) ∧ g u + c * t ≤ g (u + t • X)) → Rel f g) →
      ∃ r₁ > 0, ∀ r r' : ℝ, 0 < r → r < r₁ → 0 < r' → r' < r₁ →
        Rel (fun v => Metric.infDist v (⋃ s ∈ K, {y : EuclideanSpace ℝ (Fin N) |
            (∀ i, 0 ≤ y i) ∧ (∀ i : Fin N, (i : ℕ) ∉ s → y i = 0) ∧ ∑ i, y i = 1}) - r)
          (fun v => Metric.infDist v (⋃ s ∈ K', {y : EuclideanSpace ℝ (Fin N) |
            (∀ i, 0 ≤ y i) ∧ (∀ i : Fin N, (i : ℕ) ∉ s → y i = 0) ∧ ∑ i, y i = 1}) - r') := by
  classical
  induction h with
  | rel K K' h =>
    obtain ⟨hK, hKd, σ, a, ha, hτ, hσK, hτK, hσ, rfl⟩ := h
    right
    refine ⟨σ.sup id + K.sup (fun s => s.sup id) + 1, fun N hN Rel htrans hsymm hNb => ?_⟩
    obtain ⟨r₁, hr₁, h1⟩ := rel_collapse htrans hsymm hNb hK hKd ha hτ hτK hσ
      (fun s hs i hi => by
        have h2 : i ≤ s.sup id := Finset.le_sup (f := id) hi
        have h3 : s.sup id ≤ K.sup (fun s => s.sup id) :=
          Finset.le_sup (f := fun s : Finset ℕ => s.sup id) hs
        omega)
      (fun i hi => by
        have h2 : i ≤ σ.sup id := Finset.le_sup (f := id) hi
        omega)
    exact ⟨r₁, hr₁, fun r r' h0 h2 h3 h4 => hsymm _ _ (h1 r' r h3 h4 h0 h2)⟩
  | refl K => exact Or.inl rfl
  | symm K K' _ ih =>
    rcases ih with ih | ⟨N₀, ih⟩
    · exact Or.inl ih.symm
    · right
      refine ⟨N₀, fun N hN Rel h1 h2 h3 => ?_⟩
      obtain ⟨r₁, hr₁, h4⟩ := ih N hN Rel h1 h2 h3
      exact ⟨r₁, hr₁, fun r r' a b c d => h2 _ _ (h4 r' r c d a b)⟩
  | trans K K' K'' _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | ⟨N₁, ih₁⟩
    · exact ih₂
    · rcases ih₂ with rfl | ⟨N₂, ih₂⟩
      · exact Or.inr ⟨N₁, ih₁⟩
      · right
        refine ⟨max N₁ N₂, fun N hN Rel h1 h2 h3 => ?_⟩
        obtain ⟨r₁, hr₁, h4⟩ := ih₁ N ((le_max_left _ _).trans hN) Rel h1 h2 h3
        obtain ⟨r₂, hr₂, h5⟩ := ih₂ N ((le_max_right _ _).trans hN) Rel h1 h2 h3
        have hm : 0 < min r₁ r₂ := lt_min hr₁ hr₂
        refine ⟨min r₁ r₂, hm, fun r r' a b c d => ?_⟩
        exact h1 _ _ _ (h4 r (min r₁ r₂ / 2) a (b.trans_le (min_le_left _ _)) (half_pos hm)
          ((half_lt_self hm).trans_le (min_le_left _ _)))
          (h5 (min r₁ r₂ / 2) r' (half_pos hm) ((half_lt_self hm).trans_le (min_le_right _ _)) c
          (d.trans_le (min_le_right _ _)))

/-- The barycentric subdivision of the nerve of a family of balls. -/
lemma exists_nerve_complex {n m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ)
    (hm : 0 < m) :
    ∃ (enc : Finset (Fin m) → ℕ) (K₀ : Finset (Finset (Fin m))) (K₁ : Finset (Finset ℕ)) (N₁ : ℕ),
      Injective enc ∧ (∀ J, n ≤ enc J) ∧ (∀ J, enc J < N₁) ∧
      (∀ J, J ∈ K₀ ↔ J.Nonempty ∧ ∃ a, ∀ i ∈ J, a ∈ Metric.closedBall (x i) ρ) ∧
      (∀ s, s ∈ K₁ ↔ ∃ A ⊆ K₀, A.Nonempty ∧ (∃ i, ∀ J ∈ A, i ∈ J) ∧ s = A.image enc) ∧
      (∀ s ∈ K₁, s.Nonempty) ∧ (∀ s ∈ K₁, ∀ t ⊆ s, t.Nonempty → t ∈ K₁) ∧
      (∀ s ∈ K₁, ∀ i ∈ s, i < N₁) ∧ K₁.Nonempty := by
  classical
  let enc : Finset (Fin m) → ℕ := fun J => n + (Fintype.equivFin (Finset (Fin m)) J : ℕ)
  let K₀ : Finset (Finset (Fin m)) := Finset.univ.filter fun J =>
    J.Nonempty ∧ ∃ a, ∀ i ∈ J, a ∈ Metric.closedBall (x i) ρ
  let K₁ : Finset (Finset ℕ) := (K₀.powerset.filter fun A =>
    A.Nonempty ∧ ∃ i, ∀ J ∈ A, i ∈ J).image fun A => A.image enc
  have henc : Injective enc := by
    intro J J' h
    have h1 : n + (Fintype.equivFin (Finset (Fin m)) J : ℕ) =
      n + (Fintype.equivFin (Finset (Fin m)) J' : ℕ) := h
    exact (Fintype.equivFin _).injective (Fin.ext (by omega))
  have hencN : ∀ J, enc J < n + Fintype.card (Finset (Fin m)) := fun J => by
    have h1 := (Fintype.equivFin (Finset (Fin m)) J).2
    show n + _ < _
    omega
  have hK₀ : ∀ J, J ∈ K₀ ↔ J.Nonempty ∧ ∃ a, ∀ i ∈ J, a ∈ Metric.closedBall (x i) ρ := fun J => by
    simp only [K₀, Finset.mem_filter, Finset.mem_univ, true_and]
  have hK₁ : ∀ s, s ∈ K₁ ↔ ∃ A ⊆ K₀, A.Nonempty ∧ (∃ i, ∀ J ∈ A, i ∈ J) ∧ s = A.image enc := by
    intro s
    simp only [K₁, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨A, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨A, h1, h2, h3, rfl⟩
    · rintro ⟨A, h1, h2, h3, rfl⟩
      exact ⟨A, ⟨h1, h2, h3⟩, rfl⟩
  refine ⟨enc, K₀, K₁, n + Fintype.card (Finset (Fin m)), henc, fun J => Nat.le_add_right _ _, hencN,
    hK₀, hK₁, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨A, -, h2, -, rfl⟩ := (hK₁ s).mp hs
    exact h2.image _
  · intro s hs t ht htn
    obtain ⟨A, h1, -, ⟨i, hi⟩, rfl⟩ := (hK₁ s).mp hs
    refine (hK₁ t).mpr ⟨A.filter fun J => enc J ∈ t, (Finset.filter_subset _ _).trans h1, ?_,
      ⟨i, fun J hJ => hi J (Finset.mem_filter.mp hJ).1⟩, ?_⟩
    · obtain ⟨k, hk⟩ := htn
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp (ht hk)
      exact ⟨J, Finset.mem_filter.mpr ⟨hJ, hk⟩⟩
    · ext k
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hk
        obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp (ht hk)
        exact ⟨J, ⟨hJ, hk⟩, rfl⟩
      · rintro ⟨J, ⟨-, hJ⟩, rfl⟩
        exact hJ
  · intro s hs i hi
    obtain ⟨A, -, -, -, rfl⟩ := (hK₁ s).mp hs
    obtain ⟨J, -, rfl⟩ := Finset.mem_image.mp hi
    exact hencN J
  · refine ⟨({{⟨0, hm⟩}} : Finset (Finset (Fin m))).image enc, (hK₁ _).mpr ⟨{{⟨0, hm⟩}}, ?_, ?_, ?_, rfl⟩⟩
    · intro J hJ
      rw [Finset.mem_singleton] at hJ
      subst hJ
      refine (hK₀ _).mpr ⟨Finset.singleton_nonempty _, x ⟨0, hm⟩, fun i hi => ?_⟩
      rw [Finset.mem_singleton] at hi
      subst hi
      exact Metric.mem_closedBall_self hρ.le
    · exact Finset.singleton_nonempty _
    · refine ⟨⟨0, hm⟩, fun J hJ => ?_⟩
      rw [Finset.mem_singleton] at hJ
      subst hJ
      exact Finset.mem_singleton_self _

/-- The stabilised domain is equivalent to the thickening of the subdivided nerve. -/
lemma rel_model {n j m : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport fun v => 1 - g v) {c ρ : ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (hρ : 0 < ρ) (hm : 0 < m)
    (hA : ∀ v, 0 ≤ g v → g v ≤ c → fderiv ℝ g v ≠ 0)
    (hB : ∀ v i, (∀ k, dist v (x i) ≤ dist v (x k)) → g v ≤ c → ρ < dist v (x i) →
      0 < fderiv ℝ g v (v - x i))
    (hC : ∀ v i, (∀ k, dist v (x i) ≤ dist v (x k)) → c ≤ g v → dist v (x i) ≤ 2 * ρ →
      0 < fderiv ℝ g v (v - x i) ∧ ρ < dist v (x i))
    {enc : Finset (Fin m) → ℕ} {K₀ : Finset (Finset (Fin m))} {K₁ : Finset (Finset ℕ)}
    (henc : Injective enc) (hencn : ∀ J, n ≤ enc J) (hencN : ∀ J, enc J < n + j)
    (hK₀ : ∀ J, J ∈ K₀ ↔ J.Nonempty ∧ ∃ a, ∀ i ∈ J, a ∈ Metric.closedBall (x i) ρ)
    (hK₁ : ∀ s, s ∈ K₁ ↔ ∃ A ⊆ K₀, A.Nonempty ∧ (∃ i, ∀ J ∈ A, i ∈ J) ∧ s = A.image enc)
    {π₁ : EuclideanSpace ℝ (Fin (n + j)) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {π₂ : EuclideanSpace ℝ (Fin (n + j)) →L[ℝ] EuclideanSpace ℝ (Fin j)}
    {ι₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + j))}
    (hπ : ∀ u, ‖u‖ ^ 2 = ‖π₁ u‖ ^ 2 + ‖π₂ u‖ ^ 2) (hι1 : ∀ w, π₁ (ι₁ w) = w)
    (hι2 : ∀ w, π₂ (ι₁ w) = 0) (hι3 : ∀ w (i : Fin (n + j)), n ≤ (i : ℕ) → ι₁ w i = 0)
    {Rel : (EuclideanSpace ℝ (Fin (n + j)) → ℝ) → (EuclideanSpace ℝ (Fin (n + j)) → ℝ) → Prop}
    (htrans : ∀ f g h, Rel f g → Rel g h → Rel f h) (hsymm : ∀ f g, Rel f g → Rel g f)
    (hNb : ∀ f g : EuclideanSpace ℝ (Fin (n + j)) → ℝ, Continuous f → Continuous g →
      ∀ R c₀ : ℝ, 0 < c₀ → (∀ v, R ≤ ‖v‖ → c₀ ≤ f v ∧ c₀ ≤ g v) →
      (∀ v, min (f v) (g v) ≤ 0 → 0 ≤ max (f v) (g v) → ∃ X : EuclideanSpace ℝ (Fin (n + j)),
        ∃ δ > 0, ∃ c > 0, ∀ u ∈ Metric.ball v δ, ∀ t : ℝ, 0 ≤ t → t ≤ δ →
          f u + c * t ≤ f (u + t • X) ∧ g u + c * t ≤ g (u + t • X)) → Rel f g) :
    ∃ r₁ > 0, ∀ r' : ℝ, 0 < r' → r' < r₁ → Rel (fun u => g (π₁ u) + ‖π₂ u‖ ^ 2)
      (fun v => Metric.infDist v (⋃ s ∈ K₁, {y : EuclideanSpace ℝ (Fin (n + j)) |
        (∀ i, 0 ≤ y i) ∧ (∀ i : Fin (n + j), (i : ℕ) ∉ s → y i = 0) ∧ ∑ i, y i = 1}) - r') := by
  classical
  have hK₀' : ∀ J, J ∈ K₀ ↔ J.Nonempty ∧ ∃ a, ∀ i ∈ J, a ∈ ι₁ '' Metric.closedBall (x i) ρ := by
    intro J
    rw [hK₀]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨a, ha⟩
      exact ⟨ι₁ a, fun i hi => ⟨a, ha i hi, rfl⟩⟩
    · rintro ⟨a, ha⟩
      refine ⟨π₁ a, fun i hi => ?_⟩
      obtain ⟨w, hw, rfl⟩ := ha i hi
      rwa [hι1]
  obtain ⟨r₁, hr₁, h1⟩ := rel_nerve (n := n) htrans hsymm hNb hm
    (B := fun i => ι₁ '' Metric.closedBall (x i) ρ)
    (fun i => ⟨_, ⟨x i, Metric.mem_closedBall_self hρ.le, rfl⟩⟩)
    (fun i => (isCompact_closedBall _ _).image ι₁.continuous)
    (fun i => (convex_closedBall (x i) ρ).linear_image
      (ι₁ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + j))))
    (by
      rintro i b ⟨w, -, rfl⟩ k hk
      exact hι3 w k hk) hK₀' henc hencn hencN hK₁
  have hm' : 0 < min ρ (r₁ / 2) := lt_min hρ (half_pos hr₁)
  refine ⟨r₁, hr₁, fun r' h0 h2 => htrans _ _ _
    (rel_start hπ hι1 hι2 htrans hNb hg hgc hc0 hc1 hρ hm hA hB hC hm' (min_le_left _ _))
    (h1 (min ρ (r₁ / 2)) r' hm' ((min_le_right _ _).trans_lt (half_lt_self hr₁)) h0 h2)⟩

end Assembly

section Whitehead

/-- The thickening of a point is a round ball. -/
lemma rel_point {N : ℕ} (hN : 0 < N) {Rel : (EuclideanSpace ℝ (Fin N) → ℝ) →
      (EuclideanSpace ℝ (Fin N) → ℝ) → Prop}
    (hNb : ∀ f g : EuclideanSpace ℝ (Fin N) → ℝ, Continuous f → Continuous g → ∀ R c₀ : ℝ, 0 < c₀ →
      (∀ v, R ≤ ‖v‖ → c₀ ≤ f v ∧ c₀ ≤ g v) →
      (∀ v, min (f v) (g v) ≤ 0 → 0 ≤ max (f v) (g v) → ∃ X : EuclideanSpace ℝ (Fin N),
        ∃ δ > 0, ∃ c > 0, ∀ u ∈ Metric.ball v δ, ∀ t : ℝ, 0 ≤ t → t ≤ δ →
          f u + c * t ≤ f (u + t • X) ∧ g u + c * t ≤ g (u + t • X)) → Rel f g) :
    ∃ e₀ : EuclideanSpace ℝ (Fin N), ∀ r : ℝ, 0 < r →
      Rel (fun v => Metric.infDist v (⋃ s ∈ ({{0}} : Finset (Finset ℕ)),
        {y : EuclideanSpace ℝ (Fin N) | (∀ i, 0 ≤ y i) ∧ (∀ i : Fin N, (i : ℕ) ∉ s → y i = 0) ∧
          ∑ i, y i = 1}) - r) (fun v => ‖v - e₀‖ ^ 2 - r ^ 2) := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
  have hset : (⋃ s ∈ ({{0}} : Finset (Finset ℕ)),
      {y : EuclideanSpace ℝ (Fin N) | (∀ i, 0 ≤ y i) ∧ (∀ i : Fin N, (i : ℕ) ∉ s → y i = 0) ∧
        ∑ i, y i = 1}) = ⋃ _ : Unit, {e₀} := by
    rw [iUnion_const]
    ext y
    simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, mem_singleton_iff]
    constructor
    · rintro ⟨-, h1, h2⟩
      have h3 : ∀ i : Fin N, i ≠ ⟨0, hN⟩ → y i = 0 := fun i hi =>
        h1 i fun h => hi (Fin.ext h)
      have h4 : y ⟨0, hN⟩ = 1 := by
        rw [← h2]
        exact (Finset.sum_eq_single _ (fun i _ hi => h3 i hi)
          fun h => absurd (Finset.mem_univ _) h).symm
      ext i
      by_cases hi : i = ⟨0, hN⟩
      · subst hi
        rw [h4]
        simp [e₀]
      · rw [h3 i hi]
        simp [e₀, hi]
    · rintro rfl
      have h := single_mem_simplex (⟨0, hN⟩ : Fin N) (Finset.mem_singleton_self 0)
      exact ⟨h.1, fun i hi => h.2.1 i fun hh => hi (Finset.mem_singleton.mp hh), h.2.2⟩
  refine ⟨e₀, fun r hr => ?_⟩
  rw [hset]
  have hd : ∀ v, Metric.infDist v (⋃ _ : Unit, {e₀}) = ‖v - e₀‖ := fun v => by
    rw [iUnion_const, Metric.infDist_singleton, dist_eq_norm]
  have hs : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin N) => ‖v - e₀‖ ^ 2 - r ^ 2 :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const
  refine hNb _ _ ((Metric.continuous_infDist_pt _).sub continuous_const) hs.continuous
    (‖e₀‖ + r + 1) (min 1 (r + 1)) (by positivity) (fun v hv => ?_) fun v hmin hmax => ?_
  · have h1 : ‖v‖ - ‖e₀‖ ≤ ‖v - e₀‖ := norm_sub_norm_le v e₀
    have h2 : r + 1 ≤ ‖v - e₀‖ := by linarith
    constructor
    · show min 1 (r + 1) ≤ Metric.infDist v (⋃ _ : Unit, {e₀}) - r
      rw [hd]
      exact (min_le_left _ _).trans (by linarith)
    · show min 1 (r + 1) ≤ ‖v - e₀‖ ^ 2 - r ^ 2
      refine (min_le_left _ _).trans ?_
      nlinarith
  · have hmin' : min (Metric.infDist v (⋃ _ : Unit, {e₀}) - r) (‖v - e₀‖ ^ 2 - r ^ 2) ≤ 0 := hmin
    have hmax' : 0 ≤ max (Metric.infDist v (⋃ _ : Unit, {e₀}) - r) (‖v - e₀‖ ^ 2 - r ^ 2) := hmax
    rw [hd] at hmin' hmax'
    have h1 : r ≤ ‖v - e₀‖ := by
      rcases le_max_iff.mp hmax' with h | h
      · linarith
      · by_contra hlt
        push Not at hlt
        nlinarith [norm_nonneg (v - e₀)]
    have h2 : 0 < ‖v - e₀‖ := hr.trans_le h1
    have h3 : 0 < fderiv ℝ (fun v : EuclideanSpace ℝ (Fin N) => ‖v - e₀‖ ^ 2 - r ^ 2) v (v - e₀) := by
      have h4 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin N) => ‖v - e₀‖ ^ 2)
          ((2 • innerSL ℝ (v - e₀)).comp (ContinuousLinearMap.id ℝ _)) v :=
        HasFDerivAt.comp v (g := fun a : EuclideanSpace ℝ (Fin N) => ‖a‖ ^ 2)
          (hasStrictFDerivAt_norm_sq (v - e₀)).hasFDerivAt ((hasFDerivAt_id v).sub_const e₀)
      have h5 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin N) => ‖v - e₀‖ ^ 2 - r ^ 2)
          ((2 • innerSL ℝ (v - e₀)).comp (ContinuousLinearMap.id ℝ _)) v := h4.sub_const (r ^ 2)
      rw [h5.fderiv]
      simp only [ContinuousLinearMap.comp_apply, two_smul, ContinuousLinearMap.add_apply,
        innerSL_apply_apply, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
      positivity
    obtain ⟨δ, hδ, c₁, hc₁, h4⟩ := growth_of_fderiv_pos hs h3
    obtain ⟨δ', hδ', c₂, hc₂, h5⟩ := growth_infDist (ι := Unit) (C := fun _ => {e₀}) (v := v) (a := e₀)
      (fun _ => singleton_nonempty _) (fun _ => isCompact_singleton) (fun _ => convex_singleton _)
      (fun _ _ => by
        rw [Metric.infDist_singleton, Metric.infDist_singleton, dist_self, dist_eq_norm]
        exact h2)
    refine ⟨v - e₀, min δ δ', lt_min hδ hδ', min c₁ c₂, lt_min hc₁ hc₂,
      fun u hu t ht0 ht1 => ⟨?_, ?_⟩⟩
    · have h6 := h5 u (Metric.ball_subset_ball (min_le_right _ _) hu) t ht0
        (ht1.trans (min_le_right _ _))
      have h7 : min c₁ c₂ * t ≤ c₂ * t := mul_le_mul_of_nonneg_right (min_le_right _ _) ht0
      show Metric.infDist u (⋃ _ : Unit, {e₀}) - r + min c₁ c₂ * t ≤
        Metric.infDist (u + t • (v - e₀)) (⋃ _ : Unit, {e₀}) - r
      linarith
    · have h6 : ‖u - e₀‖ ^ 2 - r ^ 2 + c₁ * t ≤ ‖u + t • (v - e₀) - e₀‖ ^ 2 - r ^ 2 :=
        h4 u (Metric.ball_subset_ball (min_le_left _ _) hu) t ht0 (ht1.trans (min_le_left _ _))
      have h7 : min c₁ c₂ * t ≤ c₁ * t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht0
      show ‖u - e₀‖ ^ 2 - r ^ 2 + min c₁ c₂ * t ≤ ‖u + t • (v - e₀) - e₀‖ ^ 2 - r ^ 2
      linarith

/-- The realisation of the subdivided nerve is contractible. -/
lemma contractible_nerve {n m : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport fun v => 1 - g v) (hT : ContractibleSpace {v | g v ≤ 0}) {c ρ : ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin n)} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (hρ : 0 < ρ) (hm : 0 < m)
    (hA : ∀ v, 0 ≤ g v → g v ≤ c → fderiv ℝ g v ≠ 0)
    (hB : ∀ v i, (∀ k, dist v (x i) ≤ dist v (x k)) → g v ≤ c → ρ < dist v (x i) →
      0 < fderiv ℝ g v (v - x i))
    (hC : ∀ v i, (∀ k, dist v (x i) ≤ dist v (x k)) → c ≤ g v → dist v (x i) ≤ 2 * ρ →
      0 < fderiv ℝ g v (v - x i) ∧ ρ < dist v (x i))
    {enc : Finset (Fin m) → ℕ} {K₀ : Finset (Finset (Fin m))} {K₁ : Finset (Finset ℕ)} {N₁ : ℕ}
    (henc : Injective enc) (hencn : ∀ J, n ≤ enc J) (hencN : ∀ J, enc J < N₁)
    (hK₀ : ∀ J, J ∈ K₀ ↔ J.Nonempty ∧ ∃ a, ∀ i ∈ J, a ∈ Metric.closedBall (x i) ρ)
    (hK₁ : ∀ s, s ∈ K₁ ↔ ∃ A ⊆ K₀, A.Nonempty ∧ (∃ i, ∀ J ∈ A, i ∈ J) ∧ s = A.image enc)
    (hKn : ∀ s ∈ K₁, s.Nonempty) (hKN : ∀ s ∈ K₁, ∀ i ∈ s, i < N₁) (hKne : K₁.Nonempty) :
    ContractibleSpace {y : ℕ → ℝ | (∀ i, 0 ≤ y i) ∧
      ∃ s ∈ K₁, (∀ i ∉ s, y i = 0) ∧ ∑ i ∈ s, y i = 1} := by
  classical
  obtain ⟨π₁, π₂, ι₁, ι₂, hπ, h1, h2, -, -, h5⟩ := exists_split_incl n N₁
  obtain ⟨Rel, hsymm, htrans, hNb, -, happ⟩ :=
    exists_relation (V := EuclideanSpace ℝ (Fin (n + N₁)))
  obtain ⟨r₁, hr₁, hrel⟩ := rel_model hg hgc hc0 hc1 hρ hm hA hB hC henc hencn
    (fun J => (hencN J).trans_le (Nat.le_add_left _ _)) hK₀ hK₁ hπ h1 h2 h5 htrans hsymm hNb
  have hGs : ContDiff ℝ ∞ fun u => g (π₁ u) + ‖π₂ u‖ ^ 2 :=
    (hg.comp π₁.contDiff).add ((contDiff_norm_sq ℝ).comp π₂.contDiff)
  have hG : ContractibleSpace {u | g (π₁ u) + ‖π₂ u‖ ^ 2 ≤ 0} := contractible_sublevel h1 h2 hT
  have hN0 : (0 : ℝ) ≤ ((n + N₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  set η : ℝ := min r₁ (1 / (2 * (((n + N₁ : ℕ) : ℝ) + 1))) with hη
  have hη0 : 0 < η := lt_min hr₁ (by positivity)
  have hηr : η ≤ r₁ := min_le_left _ _
  have hη1 : 2 * ((n + N₁ : ℕ) : ℝ) * η < 1 := by
    have h6 : η ≤ 1 / (2 * (((n + N₁ : ℕ) : ℝ) + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h6
    nlinarith
  obtain ⟨Φ, S, hS1, hS2, hS3⟩ := happ _ _ hGs
    (hrel (η / 3) (by positivity) (by linarith)) (η / 3)
    (by positivity)
  have hG' : ContractibleSpace {u // g (π₁ u) + ‖π₂ u‖ ^ 2 ≤ 0} := hG
  have hS : ContractibleSpace S :=
    (Homeomorph.subtype (p := fun u => g (π₁ u) + ‖π₂ u‖ ^ 2 ≤ 0) (q := fun u => u ∈ S)
      Φ.toHomeomorph hS1).symm.contractibleSpace
  have hne : (⋃ s ∈ K₁, {y : EuclideanSpace ℝ (Fin (n + N₁)) | (∀ i, 0 ≤ y i) ∧
      (∀ i : Fin (n + N₁), (i : ℕ) ∉ s → y i = 0) ∧ ∑ i, y i = 1}).Nonempty := by
    obtain ⟨s, hs⟩ := hKne
    obtain ⟨k, hk⟩ := hKn s hs
    exact ⟨_, mem_iUnion₂.mpr ⟨s, hs, single_mem_simplex
      (⟨k, (hKN s hs k hk).trans_le (Nat.le_add_left _ _)⟩ : Fin (n + N₁)) hk⟩⟩
  refine contractible_realisation (N := n + N₁)
    (fun s hs i hi => (hKN s hs i hi).trans_le (Nat.le_add_left _ _)) hne hS (fun v hv => ?_) hη0 hη1
    (fun v hv => ?_)
  · refine hS2 v fun u hu => ?_
    have h6 : dist u v < η / 3 := hu
    have h7 := (Metric.infDist_le_dist_of_mem (x := u) hv).trans h6.le
    linarith
  · obtain ⟨u, hu, hu'⟩ := hS3 v hv (η / 3) (by positivity)
    have h6 : dist v u < η / 3 := by rw [dist_comm]; exact hu
    have h7 := Metric.infDist_le_infDist_add_dist (s := ⋃ s ∈ K₁,
      {y : EuclideanSpace ℝ (Fin (n + N₁)) | (∀ i, 0 ≤ y i) ∧
        (∀ i : Fin (n + N₁), (i : ℕ) ∉ s → y i = 0) ∧ ∑ i, y i = 1}) (x := v) (y := u)
    linarith

/-- The stable disc theorem follows from the theorem of Whitehead on contractible complexes. -/
theorem disc_of_whitehead
    (hW : ∀ K : Finset (Finset ℕ), (∀ s ∈ K, s.Nonempty) →
      (∀ s ∈ K, ∀ t ⊆ s, t.Nonempty → t ∈ K) →
      ContractibleSpace {y : ℕ → ℝ | (∀ i, 0 ≤ y i) ∧
        ∃ s ∈ K, (∀ i ∉ s, y i = 0) ∧ ∑ i ∈ s, y i = 1} →
      Relation.EqvGen (fun K K' : Finset (Finset ℕ) =>
        (∀ s ∈ K, s.Nonempty) ∧ (∀ s ∈ K, ∀ t ⊆ s, t.Nonempty → t ∈ K) ∧
        ∃ σ a, a ∈ σ ∧ (σ.erase a).Nonempty ∧ σ ∉ K ∧ σ.erase a ∉ K ∧
          (∀ t ⊆ σ, t.Nonempty → t ≠ σ → t ≠ σ.erase a → t ∈ K) ∧
          K' = insert σ (insert (σ.erase a) K)) K {{0}})
    (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : ContDiff ℝ ∞ g)
    (hT : IsCompact {v | g v ≤ 0}) (hreg : ∀ v, g v = 0 → fderiv ℝ g v ≠ 0)
    (hcon : ContractibleSpace {v | g v ≤ 0}) :
    ∃ (j : ℕ) (Φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin (n + j)))
      (Ψ : EuclideanSpace ℝ (Fin (n + j)) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin j)),
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧ LeftInverse Ψ Φ ∧ RightInverse Ψ Φ ∧
      ∀ z, ‖Φ z‖ ≤ 1 ↔ g z.1 + ‖z.2‖ ^ 2 ≤ 0 := by
  classical
  obtain ⟨g', hg', hgg', hg'g, hreg', hgc⟩ := exists_normalised hg hT hreg
  have hset : {v | g' v ≤ 0} = {v | g v ≤ 0} := by
    ext v
    exact ⟨hg'g v, fun h => (hgg' v h).trans_le h⟩
  have hcon' : ContractibleSpace {v | g' v ≤ 0} := by rw [hset]; exact hcon
  have hne : ∃ v, g' v ≤ 0 := by
    obtain ⟨v⟩ : Nonempty {v | g' v ≤ 0} := inferInstance
    exact ⟨v.1, v.2⟩
  obtain ⟨c, ρ, m, x, hc0, hc1, hρ, hm, -, hA, hB, hC⟩ := exists_net hg' hgc hreg' hne
  obtain ⟨enc, K₀, K₁, N₁, henc, hencn, hencN, hK₀, hK₁, hKn, hKd, hKN, hKne⟩ :=
    exists_nerve_complex x hρ hm
  have hE := hW K₁ hKn hKd (contractible_nerve hg' hgc hcon' hc0 hc1 hρ hm hA hB hC henc hencn hencN
    hK₀ hK₁ hKn hKN hKne)
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, ∀ N ≥ N₂, ∀ Rel : (EuclideanSpace ℝ (Fin N) → ℝ) →
        (EuclideanSpace ℝ (Fin N) → ℝ) → Prop,
      (∀ f g h, Rel f g → Rel g h → Rel f h) → (∀ f g, Rel f g → Rel g f) →
      (∀ f g : EuclideanSpace ℝ (Fin N) → ℝ, Continuous f → Continuous g → ∀ R c₀ : ℝ, 0 < c₀ →
        (∀ v, R ≤ ‖v‖ → c₀ ≤ f v ∧ c₀ ≤ g v) →
        (∀ v, min (f v) (g v) ≤ 0 → 0 ≤ max (f v) (g v) → ∃ X : EuclideanSpace ℝ (Fin N),
          ∃ δ > 0, ∃ c > 0, ∀ u ∈ Metric.ball v δ, ∀ t : ℝ, 0 ≤ t → t ≤ δ →
            f u + c * t ≤ f (u + t • X) ∧ g u + c * t ≤ g (u + t • X)) → Rel f g) →
      ∀ G : EuclideanSpace ℝ (Fin N) → ℝ, (∃ r₁ > 0, ∀ r' : ℝ, 0 < r' → r' < r₁ → Rel G
        (fun v => Metric.infDist v (⋃ s ∈ K₁, {y : EuclideanSpace ℝ (Fin N) |
          (∀ i, 0 ≤ y i) ∧ (∀ i : Fin N, (i : ℕ) ∉ s → y i = 0) ∧ ∑ i, y i = 1}) - r')) →
      ∃ r₁ > 0, ∀ r' : ℝ, 0 < r' → r' < r₁ → Rel G
        (fun v => Metric.infDist v (⋃ s ∈ ({{0}} : Finset (Finset ℕ)),
          {y : EuclideanSpace ℝ (Fin N) |
          (∀ i, 0 ≤ y i) ∧ (∀ i : Fin N, (i : ℕ) ∉ s → y i = 0) ∧ ∑ i, y i = 1}) - r') := by
    rcases rel_chain hE with h | ⟨N₀, h⟩
    · subst h
      exact ⟨0, fun N _ Rel _ _ _ G hG => hG⟩
    · refine ⟨N₀, fun N hN Rel htrans hsymm hNb G hG => ?_⟩
      obtain ⟨r₁, hr₁, h1⟩ := h N hN Rel htrans hsymm hNb
      obtain ⟨r₂, hr₂, h2⟩ := hG
      have hm : 0 < min r₁ r₂ := lt_min hr₁ hr₂
      exact ⟨r₁, hr₁, fun r' h3 h4 => htrans _ _ _
        (h2 (min r₁ r₂ / 2) (half_pos hm) ((half_lt_self hm).trans_le (min_le_right _ _)))
        (h1 (min r₁ r₂ / 2) r' (half_pos hm) ((half_lt_self hm).trans_le (min_le_left _ _)) h3 h4)⟩
  let j : ℕ := N₁ + N₂ + 1
  obtain ⟨π₁, π₂, ι₁, ι₂, hπ, h1, h2, h3, h4, h5⟩ := exists_split_incl n j
  obtain ⟨Rel, hsymm, htrans, hNb, hdiff, -⟩ :=
    exists_relation (V := EuclideanSpace ℝ (Fin (n + j)))
  obtain ⟨r₁, hr₁, hrel⟩ := hN₂ (n + j) (by simp only [j]; omega) Rel htrans hsymm hNb _
    (rel_model hg' hgc hc0 hc1 hρ hm hA hB hC henc hencn
      (fun J => (hencN J).trans_le (by simp only [j]; omega)) hK₀ hK₁ hπ h1 h2 h5 htrans hsymm hNb)
  obtain ⟨e₀, he₀⟩ := rel_point (N := n + j) (by simp only [j]; omega) hNb
  set r : ℝ := r₁ / 2 with hr
  have hr0 : 0 < r := half_pos hr₁
  have hGs : ContDiff ℝ ∞ fun u => g' (π₁ u) + ‖π₂ u‖ ^ 2 :=
    (hg'.comp π₁.contDiff).add ((contDiff_norm_sq ℝ).comp π₂.contDiff)
  have hs : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin (n + j)) => ‖v - e₀‖ ^ 2 - r ^ 2 :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const
  obtain ⟨Θ, hΘ⟩ := hdiff _ _ hGs hs
    (htrans _ _ _ (hrel r hr0 (half_lt_self hr₁)) (he₀ r hr0))
  have hsplit : ∀ u, ι₁ (π₁ u) + ι₂ (π₂ u) = u := by
    intro u
    have h6 := hπ (ι₁ (π₁ u) + ι₂ (π₂ u) - u)
    have h7 : π₁ (ι₁ (π₁ u) + ι₂ (π₂ u) - u) = 0 := by
      rw [map_sub, map_add, h1, h3, add_zero, sub_self]
    have h8 : π₂ (ι₁ (π₁ u) + ι₂ (π₂ u) - u) = 0 := by
      rw [map_sub, map_add, h2, h4, zero_add, sub_self]
    rw [h7, h8, norm_zero, norm_zero, zero_pow two_ne_zero, add_zero] at h6
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h6))
  have hGg : ∀ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin j),
      g' z.1 + ‖z.2‖ ^ 2 ≤ 0 ↔ g z.1 + ‖z.2‖ ^ 2 ≤ 0 := by
    intro z
    have h6 : 0 ≤ ‖z.2‖ ^ 2 := sq_nonneg _
    constructor
    · intro h
      rwa [hgg' z.1 (hg'g z.1 (by linarith))] at h
    · intro h
      rwa [hgg' z.1 (by linarith)]
  refine ⟨j, fun z => r⁻¹ • (Θ (ι₁ z.1 + ι₂ z.2) - e₀),
    fun y => (π₁ (Θ.symm (e₀ + r • y)), π₂ (Θ.symm (e₀ + r • y))), ?_, ?_, ?_, ?_, ?_⟩
  · have h6 : ContDiff ℝ ∞ Θ := Θ.contMDiff.contDiff
    have h7 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin j) =>
        ι₁ z.1 + ι₂ z.2 := (ι₁.contDiff.comp contDiff_fst).add (ι₂.contDiff.comp contDiff_snd)
    exact ((h6.comp h7).sub contDiff_const).const_smul r⁻¹
  · have h6 : ContDiff ℝ ∞ Θ.symm := Θ.symm.contMDiff.contDiff
    have h7 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (n + j)) => e₀ + r • y :=
      contDiff_const.add (contDiff_id.const_smul r)
    exact (π₁.contDiff.comp (h6.comp h7)).prodMk (π₂.contDiff.comp (h6.comp h7))
  · intro z
    have h6 : e₀ + r • r⁻¹ • (Θ (ι₁ z.1 + ι₂ z.2) - e₀) = Θ (ι₁ z.1 + ι₂ z.2) := by
      rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, add_sub_cancel]
    show (π₁ (Θ.symm (e₀ + r • r⁻¹ • (Θ (ι₁ z.1 + ι₂ z.2) - e₀))),
      π₂ (Θ.symm (e₀ + r • r⁻¹ • (Θ (ι₁ z.1 + ι₂ z.2) - e₀)))) = z
    rw [h6, Θ.symm_apply_apply, map_add, map_add, h1, h2, h3, h4, add_zero, zero_add]
  · intro y
    show r⁻¹ • (Θ (ι₁ (π₁ (Θ.symm (e₀ + r • y))) + ι₂ (π₂ (Θ.symm (e₀ + r • y)))) - e₀) = y
    rw [hsplit, Θ.apply_symm_apply, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr0.ne',
      one_smul]
  · intro z
    rw [← hGg]
    have h6 := hΘ (ι₁ z.1 + ι₂ z.2)
    rw [map_add, map_add, h1, h2, h3, h4, add_zero, zero_add] at h6
    rw [h6]
    show ‖r⁻¹ • (Θ (ι₁ z.1 + ι₂ z.2) - e₀)‖ ≤ 1 ↔ ‖Θ (ι₁ z.1 + ι₂ z.2) - e₀‖ ^ 2 - r ^ 2 ≤ 0
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr0, inv_mul_le_iff₀ hr0, mul_one,
      sub_nonpos]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr0.le two_ne_zero).symm

end Whitehead

open OMA.S_mo_238034 in
/-- **Main theorem of the reduction.** -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_238034.main := by
  rintro ⟨M, i1, i2, i3, i4, i5, i6, hS, hne⟩ h2 h3
  have hM : Nonempty M := by
    obtain ⟨h⟩ := hS
    have h1 : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    exact ⟨h.invFun ⟨h1.some, h1.some_mem⟩⟩
  obtain ⟨q₀⟩ := hM
  obtain ⟨k, F, hF1, hF2, hF3⟩ := exists_two_critical (disc_of_whitehead h2) (h3 M hS q₀)
  refine ⟨4, M, i1, i2, i3, i4, i5, i6, 2, k, F, hF1, hF2, hF3, fun f hf => ?_⟩
  by_contra hcon
  have hc : (criticalPoints (𝓘(ℝ, Euclidean 4)) f).encard ≤ 2 := not_lt.mp hcon
  have hM' : Nonempty M := ⟨q₀⟩
  have hE : Nontrivial (Euclidean 4) := by
    refine ⟨⟨0, EuclideanSpace.single 0 1, fun h => ?_⟩⟩
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
    simp at this
  obtain ⟨q, ⟨Φ⟩⟩ := reeb hf hc
  exact (hne q).false Φ

end OMA.R_mo_238034_R1
