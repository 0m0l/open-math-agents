import OMAStatements.S_wp_voronoi_diagram

/-!
Voronoi's conjecture on parallelohedra — R1 Reduction

Source: https://en.wikipedia.org/wiki/Voronoi_diagram
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

This reduction establishes unconditional geometric, affine-equivariance, and low-dimensional
results for polytopal translation tilings and decomposes Voronoi's conjecture in dimension `d ≥ 2`
into the Venkov-McMullen lattice-tiling theorem and the lattice Voronoi conjecture:
1. Dirichlet-Voronoi cell foundations: `zero_mem_voronoi`, `neg_mem_voronoi`, and `convex_voronoi`
   proving that `{x | ∀ l ∈ Submodule.span ℤ (Set.range b), ‖x‖ ≤ ‖x - l‖}` contains `0`, is
   centrally symmetric, and is convex (an intersection of closed half-spaces `2 * ⟪x, l⟫ ≤ ‖l‖^2`).
2. Translation-set normalization and affine-automorphism equivariance:
   - `tiling_nonempty` and `normalize_zero_mem_tiling`: every translation-tiling set `T` is
     nonempty, and translating `T` by `-t₀` (`t₀ ∈ T`) produces a translation tiling `T'` of the
     same polytope `P` with `0 ∈ T'`.
   - `affineEquiv_tiling`: translation tilings commute with every affine automorphism
     `L : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)` via `L.linear '' T` and
     `AffineEquiv.toHomeomorphOfFiniteDimensional`.
3. Complete unconditional proofs for `d = 0` (`voronoi_dim_zero`) and `d = 1` (`voronoi_dim_one`)
   for arbitrary non-lattice translation sets `T`.
4. Two-stage Venkov-McMullen (`H1`) + Lattice Voronoi (`H2`) decomposition for `2 ≤ d`:
   - `H1`: McMullen's theorem (Mathematika 27, 1980) reducing normalized general translation
     tilings (`0 ∈ T`) of convex polytopes in `ℝ^d` (`2 ≤ d`) to lattice tilings
     `Submodule.span ℤ (Set.range b₀)`.
   - `H2`: Lattice Voronoi conjecture in `ℝ^d` (`2 ≤ d`).
-/

namespace OMA.R_wp_voronoi_diagram_R1

open Set

private lemma zero_mem_voronoi {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      {x | ∀ l ∈ Submodule.span ℤ (range b), ‖x‖ ≤ ‖x - l‖} := by
  intro l _
  rw [norm_zero]
  exact norm_nonneg _

private lemma neg_mem_voronoi {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ {y | ∀ l ∈ Submodule.span ℤ (range b), ‖y‖ ≤ ‖y - l‖}) :
    -x ∈ {y | ∀ l ∈ Submodule.span ℤ (range b), ‖y‖ ≤ ‖y - l‖} := by
  intro l hl
  have hnl : -l ∈ Submodule.span ℤ (range b) := neg_mem hl
  have hstep := hx (-l) hnl
  have hnorm_eq : ‖x - (-l)‖ = ‖-x - l‖ := by
    rw [sub_neg_eq_add, ← norm_neg (x + l)]
    exact congr_arg norm (by abel)
  rw [norm_neg, ← hnorm_eq]
  exact hstep

private lemma norm_le_norm_sub_iff {d : ℕ}
    (x l : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ ‖x - l‖ ↔ 2 * inner ℝ x l ≤ ‖l‖ ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg x) (norm_nonneg (x - l)), norm_sub_sq_real]
  constructor <;> intro h <;> linarith

private lemma convex_voronoi {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) |
      ∀ l ∈ Submodule.span ℤ (range b), ‖x‖ ≤ ‖x - l‖} := by
  intro x hx y hy u v hu hv huv l hl
  rw [norm_le_norm_sub_iff]
  have hxl : 2 * inner ℝ x l ≤ ‖l‖ ^ 2 := (norm_le_norm_sub_iff x l).mp (hx l hl)
  have hyl : 2 * inner ℝ y l ≤ ‖l‖ ^ 2 := (norm_le_norm_sub_iff y l).mp (hy l hl)
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  nlinarith

private lemma tiling_nonempty {d : ℕ} {P T : Set (EuclideanSpace ℝ (Fin d))}
    (hcov : (⋃ t ∈ T, (fun x => t + x) '' P) = univ) :
    T.Nonempty ∧ P.Nonempty := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ ⋃ t ∈ T, (fun x => t + x) '' P := by
    rw [hcov]
    trivial
  rcases mem_iUnion₂.mp h0 with ⟨t₀, ht₀, x₀, hx₀, _⟩
  exact ⟨⟨t₀, ht₀⟩, ⟨x₀, hx₀⟩⟩

private lemma normalize_zero_mem_tiling {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (htile : ∃ T : Set (EuclideanSpace ℝ (Fin d)),
      (⋃ t ∈ T, (fun x => t + x) '' P) = univ ∧
      ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
        Disjoint (interior ((fun x => t + x) '' P)) (interior ((fun x => t' + x) '' P))) :
    ∃ T' : Set (EuclideanSpace ℝ (Fin d)),
      (0 : EuclideanSpace ℝ (Fin d)) ∈ T' ∧
      (⋃ t ∈ T', (fun x => t + x) '' P) = univ ∧
      ∀ t ∈ T', ∀ t' ∈ T', t ≠ t' →
        Disjoint (interior ((fun x => t + x) '' P)) (interior ((fun x => t' + x) '' P)) := by
  rcases htile with ⟨T, hcov, hdisj⟩
  rcases (tiling_nonempty hcov).1 with ⟨t₀, ht₀⟩
  refine ⟨(fun t => t - t₀) '' T, ⟨t₀, ht₀, sub_self t₀⟩, ?_, ?_⟩
  · ext y
    simp only [mem_iUnion, mem_image, mem_univ, iff_true]
    have hy : t₀ + y ∈ ⋃ t ∈ T, (fun x => t + x) '' P := by
      rw [hcov]
      trivial
    rcases mem_iUnion₂.mp hy with ⟨t, ht, x, hx, htx⟩
    dsimp only at htx
    refine ⟨t - t₀, ⟨t, ht, rfl⟩, x, hx, ?_⟩
    rw [sub_add_eq_add_sub, htx, add_sub_cancel_left]
  · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hne
    have ht12 : t₁ ≠ t₂ := fun heq => hne (congr_arg (· - t₀) heq)
    let hshift : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
      Homeomorph.addLeft (-t₀)
    have himg : ∀ t : EuclideanSpace ℝ (Fin d),
        (fun x => t - t₀ + x) '' P = hshift '' ((fun x => t + x) '' P) := by
      intro t
      ext z
      simp only [hshift, Homeomorph.coe_addLeft, mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨t + x, ⟨x, hx, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by abel⟩
    rw [himg t₁, himg t₂, ← hshift.image_interior, ← hshift.image_interior]
    exact disjoint_image_of_injective hshift.injective (hdisj t₁ ht₁ t₂ ht₂ ht12)

private lemma affineEquiv_tiling {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    {P T : Set (EuclideanSpace ℝ (Fin d))}
    (hcov : (⋃ t ∈ T, (fun x => t + x) '' P) = univ)
    (hdisj : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
      Disjoint (interior ((fun x => t + x) '' P)) (interior ((fun x => t' + x) '' P))) :
    (⋃ s ∈ L.linear '' T, (fun y => s + y) '' (L '' P)) = univ ∧
      ∀ s ∈ L.linear '' T, ∀ s' ∈ L.linear '' T, s ≠ s' →
        Disjoint (interior ((fun y => s + y) '' (L '' P)))
          (interior ((fun y => s' + y) '' (L '' P))) := by
  have hcomm : ∀ t : EuclideanSpace ℝ (Fin d),
      (fun y => L.linear t + y) '' (L '' P) = L '' ((fun x => t + x) '' P) := by
    intro t
    ext z
    simp only [mem_image]
    have hvadd : ∀ x : EuclideanSpace ℝ (Fin d), L (t + x) = L.linear t + L x := by
      intro x
      simpa [vadd_eq_add] using L.map_vadd x t
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨t + x, ⟨x, hx, rfl⟩, hvadd x⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨L x, ⟨x, hx, rfl⟩, (hvadd x).symm⟩
  refine ⟨?_, ?_⟩
  · ext z
    simp only [mem_iUnion, mem_image, mem_univ, iff_true]
    have hz : L.symm z ∈ ⋃ t ∈ T, (fun x => t + x) '' P := by
      rw [hcov]
      trivial
    rcases mem_iUnion₂.mp hz with ⟨t, ht, x, hx, htx⟩
    dsimp only at htx
    refine ⟨L.linear t, ⟨t, ht, rfl⟩, L x, ⟨x, hx, rfl⟩, ?_⟩
    have hvadd : L (t + x) = L.linear t + L x := by
      simpa [vadd_eq_add] using L.map_vadd x t
    rw [← hvadd, htx, L.apply_symm_apply]
  · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hne
    have ht12 : t₁ ≠ t₂ := fun heq => hne (congr_arg L.linear heq)
    let hhomeo : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
      (AffineEquiv.toContinuousAffineEquiv L).toHomeomorph
    have hint_eq : ∀ S : Set (EuclideanSpace ℝ (Fin d)),
        interior (L '' S) = L '' interior S := by
      intro S
      have hcoe : (hhomeo : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = L := rfl
      rw [← hcoe, ← hhomeo.image_interior]
    rw [hcomm t₁, hcomm t₂, hint_eq, hint_eq]
    exact disjoint_image_of_injective L.injective (hdisj t₁ ht₁ t₂ ht₂ ht12)

private lemma voronoi_dim_zero (F : Finset (EuclideanSpace ℝ (Fin 0)))
    (hint : (interior (convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin 0))))).Nonempty) :
    ∃ (A : EuclideanSpace ℝ (Fin 0) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 0))
      (b : Module.Basis (Fin 0) ℝ (EuclideanSpace ℝ (Fin 0))),
      A '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin 0))) =
        {x | ∀ l ∈ Submodule.span ℤ (range b), ‖x‖ ≤ ‖x - l‖} := by
  refine ⟨AffineEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0)),
    Module.Basis.empty (EuclideanSpace ℝ (Fin 0)), ?_⟩
  rcases hint with ⟨x₀, hx₀⟩
  have hx₀_mem : x₀ ∈ convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin 0))) := interior_subset hx₀
  ext x
  simp only [AffineEquiv.coe_refl, image_id, mem_ofPred_eq]
  constructor
  · intro _ l _
    rw [Subsingleton.elim x 0, Subsingleton.elim l 0, sub_zero]
  · intro _
    rwa [Subsingleton.elim x x₀]

private lemma norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = |x 0| := by
  have hx : x = (x 0) • EuclideanSpace.single 0 (1 : ℝ) := by
    ext i
    fin_cases i
    simp [EuclideanSpace.single]
  have h1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
  conv_lhs => rw [hx]
  rw [norm_smul, h1, mul_one, Real.norm_eq_abs]

private lemma voronoi_dim_one (F : Finset (EuclideanSpace ℝ (Fin 1)))
    (hint : (interior (convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin 1))))).Nonempty) :
    ∃ (A : EuclideanSpace ℝ (Fin 1) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 1))
      (b : Module.Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1))),
      A '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin 1))) =
        {x | ∀ l ∈ Submodule.span ℤ (range b), ‖x‖ ≤ ‖x - l‖} := by
  let P : Set (EuclideanSpace ℝ (Fin 1)) := convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin 1)))
  have hP_ne : P.Nonempty := hint.mono interior_subset
  have hF_ne : F.Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp hP_ne)
  let F₀ : Finset ℝ := F.image (fun x : EuclideanSpace ℝ (Fin 1) => x 0)
  have hF₀_ne : F₀.Nonempty := hF_ne.image _
  let α : ℝ := F₀.min' hF₀_ne
  let β : ℝ := F₀.max' hF₀_ne
  rcases Finset.mem_image.mp (Finset.min'_mem F₀ hF₀_ne) with ⟨xmin, hxmin_F, hxmin_eq⟩
  rcases Finset.mem_image.mp (Finset.max'_mem F₀ hF₀_ne) with ⟨xmax, hxmax_F, hxmax_eq⟩
  have hP_sub : P ⊆ {x : EuclideanSpace ℝ (Fin 1) | α ≤ x 0 ∧ x 0 ≤ β} := by
    refine convexHull_min ?_ ?_
    · intro z hz
      have hz0 : z 0 ∈ F₀ := Finset.mem_image.mpr ⟨z, hz, rfl⟩
      exact ⟨Finset.min'_le F₀ (z 0) hz0, Finset.le_max' F₀ (z 0) hz0⟩
    · intro x hx y hy u v hu hv huv
      have hcoord : (u • x + v • y) 0 = u * x 0 + v * y 0 := rfl
      rw [mem_ofPred_eq, hcoord]
      rcases hx with ⟨hx1, hx2⟩
      rcases hy with ⟨hy1, hy2⟩
      refine ⟨?_, ?_⟩
      · calc α = (u + v) * α := by rw [huv, one_mul]
          _ = u * α + v * α := by ring
          _ ≤ u * x 0 + v * y 0 :=
            add_le_add (mul_le_mul_of_nonneg_left hx1 hu) (mul_le_mul_of_nonneg_left hy1 hv)
      · calc u * x 0 + v * y 0 ≤ u * β + v * β :=
            add_le_add (mul_le_mul_of_nonneg_left hx2 hu) (mul_le_mul_of_nonneg_left hy2 hv)
          _ = (u + v) * β := by ring
          _ = β := by rw [huv, one_mul]
  have hα_lt_β : α < β := by
    by_contra hnot
    rcases hint with ⟨y, hy⟩
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy) with ⟨ε, hε, hball⟩
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have hp_mem : y + (ε / 2) • e₀ ∈ P := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀_norm,
        mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
    have hm_mem : y - (ε / 2) • e₀ ∈ P := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he₀_norm,
        mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
    have hp_le := (hP_sub hp_mem).2
    have hm_ge := (hP_sub hm_mem).1
    have hp_c : (y + (ε / 2) • e₀) 0 = y 0 + ε / 2 := by
      simp [e₀, EuclideanSpace.single]
    have hm_c : (y - (ε / 2) • e₀) 0 = y 0 - ε / 2 := by
      simp [e₀, EuclideanSpace.single]
    rw [hp_c] at hp_le
    rw [hm_c] at hm_ge
    linarith
  have hP_eq : P = {x : EuclideanSpace ℝ (Fin 1) | α ≤ x 0 ∧ x 0 ≤ β} := by
    apply Subset.antisymm hP_sub
    intro x ⟨hx1, hx2⟩
    let t : ℝ := (x 0 - α) / (β - α)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have h1t : 0 ≤ 1 - t := by
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hx_comb : (1 - t) • xmin + t • xmax = x := by
      ext i
      fin_cases i
      change (1 - t) * xmin 0 + t * xmax 0 = x 0
      rw [hxmin_eq, hxmax_eq]
      have hne : β - α ≠ 0 := by linarith
      dsimp [t]
      field_simp [hne]
      ring
    rw [← hx_comb]
    exact (convex_convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin 1))))
      (subset_convexHull ℝ _ hxmin_F) (subset_convexHull ℝ _ hxmax_F) h1t ht0 (by ring)
  let L : ℝ := β - α
  have hL : 0 < L := sub_pos.mpr hα_lt_β
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let mid : EuclideanSpace ℝ (Fin 1) := ((α + β) / 2) • e₀
  let A : EuclideanSpace ℝ (Fin 1) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 1)) (-mid)
  let linScale : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun v => L • v
      invFun := fun v => L⁻¹ • v
      map_add' := fun u v => smul_add L u v
      map_smul' := fun c v => smul_comm L c v
      left_inv := fun v => inv_smul_smul₀ hL.ne' v
      right_inv := fun v => smul_inv_smul₀ hL.ne' v }
  let b : Module.Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.map linScale
  have hb0_coord : (b 0) 0 = L := by
    change (L • (EuclideanSpace.basisFun (Fin 1) ℝ 0)) 0 = L
    rw [EuclideanSpace.basisFun_apply]
    simp [EuclideanSpace.single]
  have hrange_b : range b = {b 0} := by
    ext v
    simp only [mem_range, mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ => by fin_cases i; exact hi.symm, fun hv => ⟨0, hv.symm⟩⟩
  refine ⟨A, b, ?_⟩
  change A '' P = {x | ∀ l ∈ Submodule.span ℤ (range b), ‖x‖ ≤ ‖x - l‖}
  rw [hrange_b]
  ext y
  simp only [mem_image, mem_ofPred_eq]
  have hy_AP : (∃ x ∈ P, A x = y) ↔ |y 0| ≤ L / 2 := by
    rw [hP_eq, abs_le]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      have hcoord : (A x) 0 = x 0 - (α + β) / 2 := by
        simp [A, mid, e₀, AffineEquiv.constVAdd_apply, vadd_eq_add,
          EuclideanSpace.single]
        ring
      rw [hcoord]
      dsimp [L]
      constructor <;> linarith
    · rintro ⟨hy1, hy2⟩
      refine ⟨mid + y, ?_, ?_⟩
      · have hcoord : (mid + y) 0 = (α + β) / 2 + y 0 := by
          simp [mid, e₀, EuclideanSpace.single]
        rw [mem_ofPred_eq, hcoord]
        dsimp [L] at hy1 hy2
        constructor <;> linarith
      · simp [A, AffineEquiv.constVAdd_apply, vadd_eq_add]
  rw [hy_AP]
  constructor
  · intro hy_le l hl
    rcases Submodule.mem_span_singleton.mp hl with ⟨m, rfl⟩
    rw [norm_fin_one y, norm_fin_one (y - m • b 0)]
    have hl_coord : (y - m • b 0) 0 = y 0 - (m : ℝ) * L := by
      rw [ ← Int.cast_smul_eq_zsmul ℝ m (b 0)]
      change y 0 - (m : ℝ) * (b 0) 0 = y 0 - (m : ℝ) * L
      rw [hb0_coord]
    rw [hl_coord]
    by_cases hm0 : m = 0
    · simp [hm0]
    · have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by
        have h1z : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
        have hcast : ((1 : ℤ) : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast h1z
        simpa [Int.cast_abs] using hcast
      have hmL : L ≤ |(m : ℝ) * L| := by
        rw [abs_mul, abs_of_pos hL]
        nlinarith
      have htri : |(m : ℝ) * L| - |y 0| ≤ |y 0 - (m : ℝ) * L| := by
        rw [abs_sub_comm]
        exact abs_sub_abs_le_abs_sub ((m : ℝ) * L) (y 0)
      linarith
  · intro hvor
    have hb_mem : b 0 ∈ Submodule.span ℤ ({b 0} : Set (EuclideanSpace ℝ (Fin 1))) :=
      Submodule.subset_span rfl
    have h1 := hvor (b 0) hb_mem
    have h2 := hvor (-b 0) (neg_mem hb_mem)
    rw [norm_fin_one y, norm_fin_one (y - b 0)] at h1
    rw [norm_fin_one y, norm_fin_one (y - (-b 0))] at h2
    have hc1 : (y - b 0) 0 = y 0 - L := by
      change y 0 - (b 0) 0 = y 0 - L
      rw [hb0_coord]
    have hc2 : (y - (-b 0)) 0 = y 0 + L := by
      change y 0 - -(b 0) 0 = y 0 + L
      rw [hb0_coord]
      ring
    rw [hc1, ← sq_le_sq] at h1
    rw [hc2, ← sq_le_sq] at h2
    rw [abs_le]
    constructor <;> nlinarith

/-- McMullen's lattice-tiling theorem (Mathematika 27, 1980): every convex polytope in `ℝ^d`
(`2 ≤ d`) with nonempty interior that tiles `ℝ^d` by a normalized translation set (`0 ∈ T`)
also tiles `ℝ^d` by a lattice `Submodule.span ℤ (Set.range b₀)`. -/
def H1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (F : Finset (EuclideanSpace ℝ (Fin d))),
    (interior (convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
    (∃ T : Set (EuclideanSpace ℝ (Fin d)),
        (0 : EuclideanSpace ℝ (Fin d)) ∈ T ∧
        (⋃ t ∈ T, (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) = univ ∧
        ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
          Disjoint (interior ((fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))
            (interior ((fun x => t' + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))) →
    ∃ b₀ : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      (⋃ t ∈ (Submodule.span ℤ (range b₀) : Set (EuclideanSpace ℝ (Fin d))),
          (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) = univ ∧
      ∀ t ∈ Submodule.span ℤ (range b₀),
        ∀ t' ∈ Submodule.span ℤ (range b₀), t ≠ t' →
          Disjoint (interior ((fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))
            (interior ((fun x => t' + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))

/-- Lattice Voronoi conjecture in dimensions `2 ≤ d`: every convex polytope with nonempty interior
that tiles `ℝ^d` by a lattice `Submodule.span ℤ (Set.range b₀)` is an affine image of the
Dirichlet-Voronoi cell of some basis `b`. -/
def H2 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (F : Finset (EuclideanSpace ℝ (Fin d))),
    (interior (convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
    (∃ b₀ : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
        (⋃ t ∈ (Submodule.span ℤ (range b₀) : Set (EuclideanSpace ℝ (Fin d))),
            (fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) = univ ∧
        ∀ t ∈ Submodule.span ℤ (range b₀),
          ∀ t' ∈ Submodule.span ℤ (range b₀), t ≠ t' →
            Disjoint (interior ((fun x => t + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))
              (interior ((fun x => t' + x) '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))))) →
    ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      A '' convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
        {x | ∀ l ∈ Submodule.span ℤ (range b), ‖x‖ ≤ ‖x - l‖}

theorem main :
    H1 → H2 → type_of% @OMA.S_wp_voronoi_diagram.main := by
  intro h1 h2 d F P hint htile
  by_cases hd2 : 2 ≤ d
  · have hnorm := normalize_zero_mem_tiling htile
    exact h2 d hd2 F hint (h1 d hd2 F hint hnorm)
  · have hd_le : d ≤ 1 := Nat.lt_succ_iff.mp (not_le.mp hd2)
    interval_cases d
    · exact voronoi_dim_zero F hint
    · exact voronoi_dim_one F hint

end OMA.R_wp_voronoi_diagram_R1
