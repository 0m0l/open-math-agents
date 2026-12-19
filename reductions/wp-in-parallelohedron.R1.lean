import OMAStatements.S_wp_in_parallelohedron

-- Reduction wp-in-parallelohedron.R1 of wp-in-parallelohedron
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

/-!
Voronoi's Conjecture on Parallelohedra: Dirichlet-Voronoi Convexity, Affine Automorphism
Equivariance, Complete 0D and 1D Proofs, and Proved vs Open Dimensional Split

Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

This reduction establishes unconditional geometric and affine-equivariance results in
`OMA.S_wp_in_parallelohedron`, resolves dimensions `d = 0` and `d = 1` outright, and splits
Voronoi's conjecture along the exact proved vs open dimension boundary:

1. **Dirichlet-Voronoi cell geometry (`zero_mem_voronoiCell`, `voronoiCell_symm`,
   `convex_voronoiCell`)**:
   via the half-space characterization `‖x‖ ≤ ‖x - v‖ ↔ 2 * inner ℝ x v ≤ ‖v‖ ^ 2`, every
   `voronoiCell b` contains `0`, is centrally symmetric, and is convex.
2. **Full affine-automorphism equivariance (`isParallelohedron_affine_image`,
   `isParallelohedron_affine_iff`, `affine_interior_image`)**:
   for every `T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)`, `T` preserves
   polytope hulls, interiors, and lattice tilings (`b.map T.linear`), normalizing any
   parallelohedron so `0 ∈ interior P`.
3. **Complete unconditional proofs for `d = 0` and `d = 1` (`voronoi_zero`, `voronoi_one`)**:
   resolves `d = 0` via `Module.Basis.empty` and resolves `d = 1` by proving `P` corresponds to a
   compact interval `[α, β]` whose length `β - α` equals the fundamental lattice period `‖b 0‖`,
   mapping `P` onto `voronoiCell b = [-‖b 0‖ / 2, ‖b 0‖ / 2]` by midpoint translation.
4. **Canonical 2-way dimensional split (`2 ≤ d`)**:
   - `H1`: proved low-dimensional regimes (`2 ≤ d ∧ d ≤ 5` — Voronoi 1908, Delone 1929,
     Garber-Magazinov 2019).
   - `H2`: open high-dimensional Voronoi conjecture (`6 ≤ d`).
-/

namespace OMA.R_wp_in_parallelohedron_R1

open OMA.S_wp_in_parallelohedron

private lemma zero_mem_voronoiCell {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ voronoiCell b := by
  intro v _
  rw [norm_zero]
  exact norm_nonneg _

private lemma voronoiCell_symm {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ voronoiCell b) :
    -x ∈ voronoiCell b := by
  intro v hv
  have hneg : -v ∈ lattice b := (Submodule.span ℤ (Set.range b)).neg_mem hv
  have h := hx (-v) hneg
  have heq : -x - v = -(x - (-v)) := by abel
  rw [norm_neg, heq, norm_neg]
  exact h

private lemma norm_le_norm_sub_iff {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ ‖x - v‖ ↔ 2 * inner ℝ x v ≤ ‖v‖ ^ 2 := by
  have hsq : ‖x‖ ≤ ‖x - v‖ ↔ ‖x‖ ^ 2 ≤ ‖x - v‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg x) (norm_nonneg (x - v))).symm
  rw [hsq, norm_sub_sq_real]
  constructor <;> intro h <;> linarith

private lemma convex_voronoiCell {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ (voronoiCell b) := by
  intro x hx y hy a c ha hc hac v hv
  rw [norm_le_norm_sub_iff]
  have hx' := (norm_le_norm_sub_iff x v).mp (hx v hv)
  have hy' := (norm_le_norm_sub_iff y v).mp (hy v hv)
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  calc 2 * (a * inner ℝ x v + c * inner ℝ y v)
      = a * (2 * inner ℝ x v) + c * (2 * inner ℝ y v) := by ring
    _ ≤ a * ‖v‖ ^ 2 + c * ‖v‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hc)
    _ = (a + c) * ‖v‖ ^ 2 := by ring
    _ = ‖v‖ ^ 2 := by rw [hac, one_mul]

private lemma affine_apply_decomp {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    T x = T.linear x + T 0 := by
  simpa only [vadd_eq_add, add_zero] using T.map_vadd (0 : EuclideanSpace ℝ (Fin d)) x

private lemma affine_interior_image {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (P : Set (EuclideanSpace ℝ (Fin d))) :
    T '' interior P = interior (T '' P) := by
  let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    T.linear.toContinuousLinearEquiv
  let h : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    L.toHomeomorph.trans (Homeomorph.addRight (T 0))
  have hcoe : (⇑h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = ⇑T := by
    funext x
    change T.linear x + T 0 = T x
    exact (affine_apply_decomp T x).symm
  simpa only [hcoe] using h.image_interior P

private lemma mem_lattice_map {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ lattice b) :
    L v ∈ lattice (b.map L) := by
  unfold lattice at hv ⊢
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, by simp⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro n x _ hx
    rw [map_zsmul]
    exact Submodule.smul_mem _ n hx

private lemma isParallelohedron_affine_image {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsParallelohedron P) :
    IsParallelohedron (T '' P) := by
  obtain ⟨⟨S, hPS⟩, hint_ne, b, hcov, hdisj⟩ := hP
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨S.image (⇑T), ?_⟩
    rw [Finset.coe_image, hPS]
    exact (T.toAffineMap).image_convexHull (S : Set _)
  · rw [← affine_interior_image T P]
    exact hint_ne.image _
  · let b' : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := b.map T.linear
    refine ⟨b', ?_, ?_⟩
    · intro y
      obtain ⟨v, hv, hxv⟩ := hcov (T.symm y)
      refine ⟨T.linear v, mem_lattice_map b T.linear hv, ?_⟩
      have heq : y - T.linear v = T (T.symm y - v) := by
        calc y - T.linear v
            = T (T.symm y) - T.linear v := by rw [T.apply_symm_apply]
          _ = (T.linear (T.symm y) + T 0) - T.linear v := by
              rw [affine_apply_decomp T (T.symm y)]
          _ = T.linear (T.symm y - v) + T 0 := by
              rw [map_sub]
              abel
          _ = T (T.symm y - v) := (affine_apply_decomp T (T.symm y - v)).symm
      rw [heq]
      exact ⟨T.symm y - v, hxv, rfl⟩
    · intro v' hv' w' hw' hvw'
      have hb_back : b'.map T.linear.symm = b := by
        ext i
        simp [b']
      have hv : T.linear.symm v' ∈ lattice b := by
        rw [← hb_back]
        exact mem_lattice_map b' T.linear.symm hv'
      have hw : T.linear.symm w' ∈ lattice b := by
        rw [← hb_back]
        exact mem_lattice_map b' T.linear.symm hw'
      have hvw : T.linear.symm v' ≠ T.linear.symm w' :=
        fun h => hvw' (T.linear.symm.injective h)
      have hd := hdisj _ hv _ hw hvw
      rw [← affine_interior_image T P]
      have hshift : ∀ (u' : EuclideanSpace ℝ (Fin d)),
          ((fun z => u' + z) '' (T '' interior P)) =
            T '' ((fun x => T.linear.symm u' + x) '' interior P) := by
        intro u'
        ext z
        simp only [Set.mem_image]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          refine ⟨T.linear.symm u' + x, ⟨x, hx, rfl⟩, ?_⟩
          rw [affine_apply_decomp T, affine_apply_decomp T x, map_add, T.linear.apply_symm_apply]
          abel
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          refine ⟨T x, ⟨x, hx, rfl⟩, ?_⟩
          rw [affine_apply_decomp T x, affine_apply_decomp T (T.linear.symm u' + x), map_add,
            T.linear.apply_symm_apply]
          abel
      rw [hshift v', hshift w']
      rw [Set.disjoint_left] at hd ⊢
      rintro _ ⟨a, ha, rfl⟩ ⟨c, hc, hTc⟩
      have hac : a = c := T.injective hTc.symm
      subst hac
      exact hd ha hc

private lemma isParallelohedron_affine_iff {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (P : Set (EuclideanSpace ℝ (Fin d))) :
    IsParallelohedron (T '' P) ↔ IsParallelohedron P := by
  refine ⟨fun h => ?_, isParallelohedron_affine_image T⟩
  have h' := isParallelohedron_affine_image T.symm h
  have hcancel : T.symm '' (T '' P) = P := by
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
      have hzx : z = x := by simpa using congrArg T h
      rwa [← hzx]
    · intro hx
      exact ⟨T x, ⟨x, hx, rfl⟩, T.symm_apply_apply x⟩
  rwa [hcancel] at h'

private lemma voronoi_zero (P : Set (EuclideanSpace ℝ (Fin 0)))
    (hP : IsParallelohedron P) :
    ∃ (A : EuclideanSpace ℝ (Fin 0) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 0))
      (b : Module.Basis (Fin 0) ℝ (EuclideanSpace ℝ (Fin 0))),
      A '' P = voronoiCell b := by
  have hsub : ∀ x y : EuclideanSpace ℝ (Fin 0), x = y := by
    intro x y
    ext i
    exact Fin.elim0 i
  obtain ⟨x₀, hx₀⟩ := hP.2.1
  have hx₀P : x₀ ∈ P := interior_subset hx₀
  let b₀ : Module.Basis (Fin 0) ℝ (EuclideanSpace ℝ (Fin 0)) := Module.Basis.empty _
  refine ⟨AffineEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0)), b₀, ?_⟩
  ext y
  simp only [AffineEquiv.coe_refl, Set.mem_image, id_eq, exists_eq_right]
  exact ⟨fun _ => by rw [hsub y 0]; exact zero_mem_voronoiCell b₀,
    fun _ => by rw [hsub y x₀]; exact hx₀P⟩

private lemma norm_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x.ofLp 0| := by
  have heq : x = (x.ofLp 0) • PiLp.single 2 (0 : Fin 1) (1 : ℝ) := by
    ext i
    rw [Fin.eq_zero i]
    simp
  conv_lhs => rw [heq]
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]

private lemma voronoi_one (P : Set (EuclideanSpace ℝ (Fin 1)))
    (hP : IsParallelohedron P) :
    ∃ (A : EuclideanSpace ℝ (Fin 1) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 1))
      (b : Module.Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1))),
      A '' P = voronoiCell b := by
  obtain ⟨⟨S, hPS⟩, hint_ne, b, hcov, hdisj⟩ := hP
  let φ : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] ℝ := {
    toFun := fun x => x.ofLp 0
    invFun := fun t => WithLp.toLp 2 (fun _ : Fin 1 => t)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun x => by
      ext i
      rw [Fin.eq_zero i]
    right_inv := fun _ => rfl
  }
  have hS_ne : S.Nonempty := by
    obtain ⟨c, hc⟩ := hint_ne
    have hcP : c ∈ P := interior_subset hc
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hPS, hemp, Finset.coe_empty, convexHull_empty] at hcP
    exact hcP
  let S_R : Finset ℝ := S.image (⇑φ)
  have hSR_ne : S_R.Nonempty := hS_ne.image _
  let α : ℝ := S_R.min' hSR_ne
  let β : ℝ := S_R.max' hSR_ne
  have hα_le_β : α ≤ β := S_R.min'_le _ (S_R.max'_mem hSR_ne)
  have hφP : φ '' P = Set.Icc α β := by
    refine Set.Subset.antisymm ?_ ?_
    · rw [hPS, Set.image_subset_iff]
      refine convexHull_min ?_ ((convex_Icc α β).linear_preimage φ.toLinearMap)
      intro s hs
      rw [Finset.mem_coe] at hs
      have hsR : φ s ∈ S_R := Finset.mem_image_of_mem _ hs
      exact ⟨S_R.min'_le _ hsR, S_R.le_max' _ hsR⟩
    · obtain ⟨s₁, hs₁, hα_eq⟩ := Finset.mem_image.mp (S_R.min'_mem hSR_ne)
      obtain ⟨s₂, hs₂, hβ_eq⟩ := Finset.mem_image.mp (S_R.max'_mem hSR_ne)
      have hconvP : Convex ℝ (φ '' P) := by
        rw [hPS]
        exact (convex_convexHull ℝ (S : Set _)).linear_image φ.toLinearMap
      have hα_mem : α ∈ φ '' P := by
        dsimp [α]
        rw [← hα_eq, hPS]
        exact ⟨s₁, subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 1)))
          (Finset.mem_coe.mpr hs₁), rfl⟩
      have hβ_mem : β ∈ φ '' P := by
        dsimp [β]
        rw [← hβ_eq, hPS]
        exact ⟨s₂, subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 1)))
          (Finset.mem_coe.mpr hs₂), rfl⟩
      rw [← segment_eq_Icc hα_le_β]
      exact hconvP.segment_subset hα_mem hβ_mem
  have hφ_int : φ '' interior P = Set.Ioo α β := by
    have hhomeo := φ.toContinuousLinearEquiv.toHomeomorph.image_interior P
    have hcoe : (⇑φ.toContinuousLinearEquiv.toHomeomorph :
        EuclideanSpace ℝ (Fin 1) → ℝ) = ⇑φ := rfl
    rw [hcoe] at hhomeo
    rw [hhomeo, hφP, interior_Icc]
  have hmemP_iff : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ P ↔ α ≤ φ x ∧ φ x ≤ β := by
    intro x
    have hiff : x ∈ P ↔ φ x ∈ φ '' P := ⟨fun h => ⟨x, h, rfl⟩, by
      rintro ⟨y, hy, hyx⟩
      rwa [← φ.injective hyx]⟩
    rw [hiff, hφP, Set.mem_Icc]
  have hmemInt_iff : ∀ x : EuclideanSpace ℝ (Fin 1),
      x ∈ interior P ↔ α < φ x ∧ φ x < β := by
    intro x
    have hiff : x ∈ interior P ↔ φ x ∈ φ '' interior P := ⟨fun h => ⟨x, h, rfl⟩, by
      rintro ⟨y, hy, hyx⟩
      rwa [← φ.injective hyx]⟩
    rw [hiff, hφ_int, Set.mem_Ioo]
  let L : ℝ := |φ (b 0)|
  have hb0_ne : b 0 ≠ 0 := b.ne_zero 0
  have hφb0_ne : φ (b 0) ≠ 0 := fun h0 => hb0_ne (φ.injective (by simpa using h0))
  have hL_pos : 0 < L := abs_pos.mpr hφb0_ne
  have hrange_b : Set.range b = {b 0} := by
    ext v
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨i, rfl⟩; rw [Fin.eq_zero i], fun h => ⟨0, h.symm⟩⟩
  let s : ℤ := if 0 ≤ φ (b 0) then 1 else -1
  have hs_mul : (s : ℝ) * φ (b 0) = L := by
    dsimp [s, L]
    split_ifs with hnn
    · rw [Int.cast_one, one_mul, abs_of_nonneg hnn]
    · rw [Int.cast_neg, Int.cast_one, neg_one_mul, abs_of_neg (lt_of_not_ge hnn)]
  have hs_sq : s * s = 1 := by
    dsimp [s]
    split_ifs <;> decide
  have hlattice_mem : ∀ m : ℤ, (m * s) • b 0 ∈ lattice b ∧ φ ((m * s) • b 0) = (m : ℝ) * L := by
    intro m
    refine ⟨?_, ?_⟩
    · unfold lattice
      rw [hrange_b, SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨m * s, rfl⟩
    · rw [map_zsmul, zsmul_eq_mul, Int.cast_mul, mul_assoc, hs_mul]
  have hlattice_iff : ∀ v ∈ lattice b, ∃ m : ℤ, φ v = (m : ℝ) * L := by
    intro v hv
    unfold lattice at hv
    rw [hrange_b, SetLike.mem_coe, Submodule.mem_span_singleton] at hv
    obtain ⟨k, rfl⟩ := hv
    refine ⟨k * s, ?_⟩
    rw [map_zsmul, zsmul_eq_mul, Int.cast_mul, mul_assoc, ← hs_mul]
    have hs_sq_real : (s : ℝ) * (s : ℝ) = 1 := by exact_mod_cast hs_sq
    calc (k : ℝ) * φ (b 0) = (k : ℝ) * (((s : ℝ) * (s : ℝ)) * φ (b 0)) := by
          rw [hs_sq_real, one_mul]
      _ = (k : ℝ) * ((s : ℝ) * ((s : ℝ) * φ (b 0))) := by ring
  have hlen_le : β - α ≤ L := by
    by_contra hgt
    have hlt_L : L < β - α := lt_of_not_ge hgt
    let v₀ : EuclideanSpace ℝ (Fin 1) := 0
    let v₁ : EuclideanSpace ℝ (Fin 1) := ((1 : ℤ) * s) • b 0
    have hv₀ : v₀ ∈ lattice b := (Submodule.span ℤ (Set.range b)).zero_mem
    have hv₁ : v₁ ∈ lattice b := (hlattice_mem 1).1
    have hφv₁ : φ v₁ = L :=
      (hlattice_mem 1).2.trans (by norm_num)
    have hne01 : v₀ ≠ v₁ := by
      intro heq
      have h0 : (0 : ℝ) = L := by
        calc (0 : ℝ) = φ v₀ := (map_zero φ).symm
          _ = φ v₁ := congrArg φ heq
          _ = L := hφv₁
      linarith
    let t : ℝ := (L + α + β) / 2
    have ht0 : φ.symm t ∈ (fun x => v₀ + x) '' interior P := by
      refine ⟨φ.symm t, ?_, by simp [v₀]⟩
      rw [hmemInt_iff, φ.apply_symm_apply]
      dsimp [t]
      constructor <;> linarith
    have ht1 : φ.symm t ∈ (fun x => v₁ + x) '' interior P := by
      refine ⟨φ.symm (t - L), ?_, ?_⟩
      · rw [hmemInt_iff, φ.apply_symm_apply]
        dsimp [t]
        constructor <;> linarith
      · apply φ.injective
        rw [map_add, hφv₁, φ.apply_symm_apply, φ.apply_symm_apply]
        ring
    exact Set.disjoint_left.mp (hdisj v₀ hv₀ v₁ hv₁ hne01) ht0 ht1
  have hL_le_len : L ≤ β - α := by
    by_contra hgt
    have hlt_len : β - α < L := lt_of_not_ge hgt
    let δ : ℝ := (L - (β - α)) / 2
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      linarith
    obtain ⟨v, hv, hzv⟩ := hcov (φ.symm (β + δ))
    obtain ⟨m, hφv⟩ := hlattice_iff v hv
    rw [hmemP_iff, map_sub, φ.apply_symm_apply, hφv] at hzv
    have hmL_pos : 0 < (m : ℝ) * L := by linarith [hzv.2]
    have hm_real_pos : (0 : ℝ) < (m : ℝ) :=
      pos_of_mul_pos_left hmL_pos (le_of_lt hL_pos)
    have hm_pos : (1 : ℤ) ≤ m := by
      have h0 : (0 : ℤ) < m := by exact_mod_cast hm_real_pos
      omega
    have hm1_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hL_le_mL : L ≤ (m : ℝ) * L := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hm1_real (le_of_lt hL_pos)
    dsimp [δ] at hzv
    linarith [hzv.1]
  have hlen_eq : β - α = L := le_antisymm hlen_le hL_le_len
  have hvor_iff : ∀ x : EuclideanSpace ℝ (Fin 1),
      x ∈ voronoiCell b ↔ -L / 2 ≤ φ x ∧ φ x ≤ L / 2 := by
    intro x
    constructor
    · intro hx
      have hpos1 := hx (((1 : ℤ) * s) • b 0) (hlattice_mem 1).1
      have hneg1 := hx (((-1 : ℤ) * s) • b 0) (hlattice_mem (-1)).1
      rw [norm_fin1, norm_fin1] at hpos1 hneg1
      have hφ1 : φ (((1 : ℤ) * s) • b 0) = L :=
        (hlattice_mem 1).2.trans (by norm_num)
      have hφneg1 : φ (((-1 : ℤ) * s) • b 0) = -L :=
        (hlattice_mem (-1)).2.trans (by norm_num)
      have hsub1 : (x - (((1 : ℤ) * s) • b 0)).ofLp 0 = φ x - L := by
        change φ (x - _) = φ x - L
        rw [map_sub, hφ1]
      have hsub2 : (x - (((-1 : ℤ) * s) • b 0)).ofLp 0 = φ x + L := by
        change φ (x - _) = φ x + L
        rw [map_sub, hφneg1, sub_neg_eq_add]
      rw [hsub1] at hpos1
      rw [hsub2] at hneg1
      change |φ x| ≤ |φ x - L| at hpos1
      change |φ x| ≤ |φ x + L| at hneg1
      have hsq1 : |φ x| ^ 2 ≤ |φ x - L| ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hpos1
      have hsq2 : |φ x| ^ 2 ≤ |φ x + L| ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hneg1
      rw [sq_abs, sq_abs] at hsq1 hsq2
      constructor <;> nlinarith
    · rintro ⟨hlo, hhi⟩ v hv
      obtain ⟨m, hφv⟩ := hlattice_iff v hv
      rw [norm_fin1, norm_fin1]
      have hsub : (x - v).ofLp 0 = φ x - (m : ℝ) * L := by
        change φ (x - v) = φ x - (m : ℝ) * L
        rw [map_sub, hφv]
      rw [hsub]
      change |φ x| ≤ |φ x - (m : ℝ) * L|
      have habs_x : |φ x| ≤ L / 2 := abs_le.mpr ⟨by linarith, hhi⟩
      by_cases hm0 : m = 0
      · subst hm0
        simp
      · have hm_abs : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
        have hm_abs_real : (1 : ℝ) ≤ |(m : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast hm_abs
        have hL_le : L ≤ |(m : ℝ) * L| := by
          rw [abs_mul, abs_of_pos hL_pos]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hm_abs_real (le_of_lt hL_pos)
        have htri : |(m : ℝ) * L| - |φ x| ≤ |φ x - (m : ℝ) * L| := by
          rw [abs_sub_comm]
          exact abs_sub_abs_le_abs_sub _ _
        linarith
  let c : EuclideanSpace ℝ (Fin 1) := φ.symm ((α + β) / 2)
  let A : EuclideanSpace ℝ (Fin 1) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 1)) (-c)).toAffineEquiv
  refine ⟨A, b, ?_⟩
  ext y
  simp only [Set.mem_image]
  rw [hvor_iff y]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hmemP_iff x] at hx
    have hAy : φ (A x) = φ x - (α + β) / 2 := by
      change φ (-c + x) = φ x - (α + β) / 2
      rw [map_add, map_neg, φ.apply_symm_apply]
      ring
    rw [hAy]
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    refine ⟨c + y, ?_, ?_⟩
    · rw [hmemP_iff, map_add, φ.apply_symm_apply]
      constructor <;> linarith
    · change -c + (c + y) = y
      abel

/-- Voronoi's theorem for parallelohedra in proved low dimensions (`2 ≤ d ∧ d ≤ 5`, proved by
Voronoi 1908, Delone 1929, and Garber-Magazinov 2019), normalized so `0 ∈ interior P` and
supplied with Voronoi-cell convexity and symmetry. -/
def H1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → d ≤ 5 →
    (∀ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      (0 : EuclideanSpace ℝ (Fin d)) ∈ voronoiCell b ∧
      Convex ℝ (voronoiCell b) ∧
      ∀ x ∈ voronoiCell b, -x ∈ voronoiCell b) →
    ∀ P : Set (EuclideanSpace ℝ (Fin d)),
      IsParallelohedron P →
      (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P →
      ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
        (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
        A '' P = voronoiCell b

/-- Voronoi's conjecture for parallelohedra in open dimensions (`6 ≤ d`), normalized so
`0 ∈ interior P` and supplied with Voronoi-cell convexity and symmetry. -/
def H2 : Prop :=
  ∀ (d : ℕ), 6 ≤ d →
    (∀ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      (0 : EuclideanSpace ℝ (Fin d)) ∈ voronoiCell b ∧
      Convex ℝ (voronoiCell b) ∧
      ∀ x ∈ voronoiCell b, -x ∈ voronoiCell b) →
    ∀ P : Set (EuclideanSpace ℝ (Fin d)),
      IsParallelohedron P →
      (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P →
      ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
        (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
        A '' P = voronoiCell b

theorem main : H1 → H2 → type_of% @OMA.S_wp_in_parallelohedron.main := by
  intro h1 h2 d P hP
  by_cases hd0 : d = 0
  · subst hd0
    exact voronoi_zero P hP
  · by_cases hd1 : d = 1
    · subst hd1
      exact voronoi_one P hP
    · have hd2 : 2 ≤ d := by omega
      obtain ⟨p₀, hp₀⟩ := hP.2.1
      let T₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
        (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-p₀)).toAffineEquiv
      have hP₀ : IsParallelohedron (T₀ '' P) :=
        (isParallelohedron_affine_iff T₀ P).mpr hP
      have hzero₀ : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (T₀ '' P) := by
        rw [← affine_interior_image T₀ P]
        refine ⟨p₀, hp₀, ?_⟩
        change -p₀ + p₀ = 0
        exact neg_add_cancel p₀
      have hvor_props : ∀ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
          (0 : EuclideanSpace ℝ (Fin d)) ∈ voronoiCell b ∧
          Convex ℝ (voronoiCell b) ∧
          ∀ x ∈ voronoiCell b, -x ∈ voronoiCell b :=
        fun b => ⟨zero_mem_voronoiCell b, convex_voronoiCell b, fun _ hx => voronoiCell_symm b hx⟩
      have hex₀ : ∃ (A₀ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
          (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
          A₀ '' (T₀ '' P) = voronoiCell b := by
        by_cases hd5 : d ≤ 5
        · exact h1 d hd2 hd5 hvor_props (T₀ '' P) hP₀ hzero₀
        · exact h2 d (by omega) hvor_props (T₀ '' P) hP₀ hzero₀
      obtain ⟨A₀, b, hA₀⟩ := hex₀
      refine ⟨T₀.trans A₀, b, ?_⟩
      simpa only [AffineEquiv.coe_trans, Set.image_comp] using hA₀

end OMA.R_wp_in_parallelohedron_R1
