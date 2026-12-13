import OMAStatements.S_mo_387378

-- Problem: Computing (relative) cohomology classes on quotient (vector) space via Hodge theorem
-- Upstream: formal-conjectures statements/mo-387378.lean:0 (declaration OMA.S_mo_387378.main)
-- Credit: @YevhenDiachenko0 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof. Write `Pᵢ` for the orthogonal projection onto `(Wᵢ)ᗮ`. It vanishes on `Wᵢ`, and
`v - Pᵢ v ∈ Wᵢ` because `(Wᵢ)ᗮᗮ = Wᵢ` in finite dimension.
* `phi`: `Pᵢ` descends to `Vᵢ/Wᵢ` (`liftQ`). It is injective since its kernel is `Wᵢ`, and
  surjective since it fixes `(Wᵢ)ᗮ`.
* Compatibility with `mapQ`: `Q(v - Pᵢ v) ∈ Wᵢ₊₁`, which the projection kills.
* Adjoint: `Q† y ⊥ Wᵢ` when `y ⊥ Wᵢ₊₁` (because `Q Wᵢ ⊆ Wᵢ₊₁`); then compare inner products.
* `d ∘ d = 0` follows from `Q ∘ Q = 0` and `Q Wᵢ₊₁ ⊆ Wᵢ₊₂`.
* Hodge: put `R = range p` and `y = x - proj_R x`. Then `y ⊥ R` gives `p† y = 0`, and
  `d y = d x - d (p z) = 0`, so `Δ y = 0`. Conversely `⟪Δ y, y⟫ = ‖d y‖² + ‖p† y‖²`, so a
  harmonic `y'` has `p† y' = 0`, that is `y' ⊥ R`. Two such representatives differ by an
  element of `R ∩ Rᗮ = 0`.
-/

namespace OMA.Aux387378

open OMA.S_mo_387378

variable {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]

lemma proj_eq_zero_of_mem {i : ℕ} (W : Submodule ℂ (V i)) {v : V i} (hv : v ∈ W) :
    Wᗮ.orthogonalProjectionOnto v = 0 :=
  (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := Wᗮ)).mpr (Submodule.le_orthogonal_orthogonal W hv)

lemma sub_proj_mem {i : ℕ} (W : Submodule ℂ (V i)) (v : V i) :
    v - (Wᗮ.orthogonalProjectionOnto v : V i) ∈ W := by
  have h := Submodule.sub_starProjection_mem_orthogonal (K := Wᗮ) v
  rw [Submodule.orthogonal_orthogonal] at h
  exact h

/-- The identification of `V i ⧸ W i` with `(W i)ᗮ` by orthogonal projection. -/
noncomputable def phi (W : ∀ i, Submodule ℂ (V i)) (i : ℕ) : (V i ⧸ W i) ≃ₗ[ℂ] (W i)ᗮ :=
  LinearEquiv.ofBijective
    ((W i).liftQ ((W i)ᗮ.orthogonalProjectionOnto : V i →ₗ[ℂ] (W i)ᗮ)
      (fun v hv => LinearMap.mem_ker.mpr (proj_eq_zero_of_mem (W i) hv)))
    ⟨by
      rw [← LinearMap.ker_eq_bot]
      apply Submodule.ker_liftQ_eq_bot
      intro v hv
      have h := (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := (W i)ᗮ)).mp
        (LinearMap.mem_ker.mp hv)
      rwa [Submodule.orthogonal_orthogonal] at h,
     fun y => ⟨(W i).mkQ (y : V i), Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y⟩⟩

lemma phi_map (Q : ∀ i, V i →ₗ[ℂ] V (i + 1)) (W : ∀ i, Submodule ℂ (V i))
    (hW : ∀ i, W i ≤ (W (i + 1)).comap (Q i)) (i : ℕ) (x : V i ⧸ W i) :
    phi W (i + 1) ((W i).mapQ (W (i + 1)) (Q i) (hW i) x) = compressedDiff Q W i (phi W i x) := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
  change (W (i + 1))ᗮ.orthogonalProjectionOnto (Q i v) =
    (W (i + 1))ᗮ.orthogonalProjectionOnto (Q i ((W i)ᗮ.orthogonalProjectionOnto v : V i))
  have h1 : Q i v - Q i ((W i)ᗮ.orthogonalProjectionOnto v : V i) ∈ W (i + 1) := by
    rw [← map_sub]
    exact hW i (sub_proj_mem (W i) v)
  have h2 := proj_eq_zero_of_mem (W (i + 1)) h1
  rwa [map_sub, sub_eq_zero] at h2

lemma adj_eq (Q : ∀ i, V i →ₗ[ℂ] V (i + 1)) (W : ∀ i, Submodule ℂ (V i))
    (hW : ∀ i, W i ≤ (W (i + 1)).comap (Q i)) (i : ℕ) (y : (W (i + 1))ᗮ) :
    ((compressedDiff Q W i).adjoint y : V i) = (Q i).adjoint (y : V (i + 1)) := by
  have hz : (Q i).adjoint (y : V (i + 1)) ∈ (W i)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [LinearMap.adjoint_inner_right]
    exact Submodule.inner_right_of_mem_orthogonal (hW i hw) y.2
  have h : (compressedDiff Q W i).adjoint y = ⟨(Q i).adjoint (y : V (i + 1)), hz⟩ := by
    apply ext_inner_right ℂ
    intro x
    rw [LinearMap.adjoint_inner_left]
    simp only [compressedDiff, LinearMap.comp_apply, Submodule.coe_subtype,
      ContinuousLinearMap.coe_coe]
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, Submodule.coe_inner,
      LinearMap.adjoint_inner_left]
  rw [h]

lemma comp_zero' (Q : ∀ i, V i →ₗ[ℂ] V (i + 1)) (W : ∀ i, Submodule ℂ (V i))
    (hQ : ∀ i, Q (i + 1) ∘ₗ Q i = 0)
    (hW : ∀ i, W i ≤ (W (i + 1)).comap (Q i)) (i : ℕ) :
    compressedDiff Q W i ∘ₗ incomingDiff Q W i = 0 := by
  cases i with
  | zero => simp [incomingDiff]
  | succ i =>
    show compressedDiff Q W (i + 1) ∘ₗ compressedDiff Q W i = 0
    apply LinearMap.ext
    intro x
    change compressedDiff Q W (i + 1) (compressedDiff Q W i x) = 0
    simp only [compressedDiff, LinearMap.comp_apply, Submodule.coe_subtype,
      ContinuousLinearMap.coe_coe]
    have h1 := sub_proj_mem (W (i + 1)) (Q i (x : V i))
    have h2 := hW (i + 1) h1
    rw [Submodule.mem_comap, map_sub,
      show Q (i + 1) (Q i (x : V i)) = 0 from LinearMap.congr_fun (hQ i) (x : V i),
      zero_sub, neg_mem_iff] at h2
    exact proj_eq_zero_of_mem _ h2

lemma hodge (Q : ∀ i, V i →ₗ[ℂ] V (i + 1)) (W : ∀ i, Submodule ℂ (V i))
    (hQ : ∀ i, Q (i + 1) ∘ₗ Q i = 0)
    (hW : ∀ i, W i ≤ (W (i + 1)).comap (Q i)) (i : ℕ) (x : (W i)ᗮ)
    (hx : compressedDiff Q W i x = 0) :
    ∃! y : (W i)ᗮ, laplacian Q W i y = 0 ∧ x - y ∈ (incomingDiff Q W i).range := by
  set d := compressedDiff Q W i with hd
  set p := incomingDiff Q W i with hp
  set R := LinearMap.range p with hR
  have hdp : ∀ z, d (p z) = 0 := fun z => LinearMap.congr_fun (comp_zero' Q W hQ hW i) z
  have hlap : ∀ y, laplacian Q W i y = d.adjoint (d y) + p (p.adjoint y) := fun y => rfl
  have hpadj : ∀ y, y ∈ Rᗮ → p.adjoint y = 0 := by
    intro y hy
    apply ext_inner_right ℂ
    intro v
    rw [LinearMap.adjoint_inner_left, inner_zero_left]
    exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self p v) hy
  have hmemR : ∀ y, p.adjoint y = 0 → y ∈ Rᗮ := by
    intro y hy
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨z, rfl⟩
    rw [← LinearMap.adjoint_inner_right, hy, inner_zero_right]
  have hharm : ∀ y, laplacian Q W i y = 0 → p.adjoint y = 0 := by
    intro y hy
    have h1 : inner ℂ (laplacian Q W i y) y = 0 := by rw [hy, inner_zero_left]
    rw [hlap, inner_add_left, LinearMap.adjoint_inner_left,
      ← LinearMap.adjoint_inner_right p (p.adjoint y) y,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2' : ((‖d y‖ ^ 2 + ‖p.adjoint y‖ ^ 2 : ℝ) : ℂ) = 0 := by push_cast; exact h1
    have h2 : ‖d y‖ ^ 2 + ‖p.adjoint y‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp h2'
    have h3 : ‖p.adjoint y‖ = 0 := by
      nlinarith [sq_nonneg ‖d y‖, sq_nonneg ‖p.adjoint y‖, norm_nonneg (p.adjoint y)]
    exact norm_eq_zero.mp h3
  have hsR : R.starProjection x ∈ R := Submodule.starProjection_apply_mem R x
  have hy0R : x - R.starProjection x ∈ Rᗮ := Submodule.sub_starProjection_mem_orthogonal (K := R) x
  refine ⟨x - R.starProjection x, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨z, hz⟩ := hsR
    have hdy : d (x - R.starProjection x) = 0 := by
      rw [map_sub, hx, ← hz, hdp, sub_zero]
    rw [hlap, hdy, hpadj _ hy0R, map_zero, map_zero, add_zero]
  · rw [sub_sub_cancel]
    exact hsR
  · rintro y' ⟨hy'1, hy'2⟩
    have hy'R : y' ∈ Rᗮ := hmemR _ (hharm _ hy'1)
    have hdiffR : (x - R.starProjection x) - y' ∈ R := by
      have e : (x - R.starProjection x) - y' = (x - y') - R.starProjection x := by abel
      rw [e]
      exact R.sub_mem hy'2 hsR
    have hdiffR' : (x - R.starProjection x) - y' ∈ Rᗮ := Rᗮ.sub_mem hy0R hy'R
    have h := Submodule.inner_right_of_mem_orthogonal hdiffR hdiffR'
    rw [inner_self_eq_zero, sub_eq_zero] at h
    exact h.symm

end OMA.Aux387378

open OMA.S_mo_387378 OMA.Aux387378 in
theorem OMA.solution : type_of% @OMA.S_mo_387378.main := by
  intro V _ _ _ Q W hQ hW
  exact ⟨phi W, fun i x => rfl, fun i x => phi_map Q W hW i x, fun i y => adj_eq Q W hW i y,
    fun i => comp_zero' Q W hQ hW i, fun i x hx => hodge Q W hQ hW i x hx⟩
