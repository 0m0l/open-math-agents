import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Equivariant chains on a representation sphere

Source: https://mathoverflow.net/questions/381140
-/

namespace OMA.S_mo_381140

open CategoryTheory Limits
open scoped ZeroObject

/-- The orientation character `g ↦ sign(det(ρ g))` of a finite-dimensional real representation
`ρ : G → GL(V)`, valued in `ℤˣ = {±1}`. -/
noncomputable def orientationChar {G : Type} [Group G] {V : Type}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ G V) : G →* ℤˣ where
  toFun g := if 0 < LinearMap.det (ρ g) then 1 else -1
  map_one' := by simp
  map_mul' g h := by
    have hg : LinearMap.det (ρ g) ≠ 0 := by
      intro h0
      have h1 : LinearMap.det (ρ g) * LinearMap.det (ρ g⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    have hh : LinearMap.det (ρ h) ≠ 0 := by
      intro h0
      have h1 : LinearMap.det (ρ h) * LinearMap.det (ρ h⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    rw [map_mul, map_mul]
    rcases lt_or_gt_of_ne hg with hgn | hgp <;> rcases lt_or_gt_of_ne hh with hhn | hhp
    · have hpos : 0 < LinearMap.det (ρ g) * LinearMap.det (ρ h) := mul_pos_of_neg_of_neg hgn hhn
      simp [hpos, not_lt.mpr hgn.le, not_lt.mpr hhn.le]
    · have hneg : LinearMap.det (ρ g) * LinearMap.det (ρ h) < 0 := mul_neg_of_neg_of_pos hgn hhp
      simp [not_lt.mpr hneg.le, not_lt.mpr hgn.le, hhp]
    · have hneg : LinearMap.det (ρ g) * LinearMap.det (ρ h) < 0 := mul_neg_of_pos_of_neg hgp hhn
      simp [not_lt.mpr hneg.le, hgp, not_lt.mpr hhn.le]
    · have hpos : 0 < LinearMap.det (ρ g) * LinearMap.det (ρ h) := mul_pos hgp hhp
      simp [hpos, hgp, hhp]

/-- The integral orientation representation `ℤ^{det V}` of `G`, where `g` acts on `ℤ` by
multiplication by `sign(det(ρ g)) ∈ {±1}`. -/
noncomputable def orientationRep {G : Type} [Group G] {V : Type}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ G V) : Rep.{0} ℤ G :=
  Rep.of (X := ℤ)
    { toFun := fun g => (orientationChar ρ g : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
      map_one' := by
        apply LinearMap.ext
        intro x
        simp
      map_mul' := fun g h => by
        apply LinearMap.ext
        intro x
        simp [map_mul, mul_smul] }

/-- Continuous extension of `ρ g : V ≃ₗ[ℝ] V` to a homeomorphism of the representation sphere
`S^V = OnePoint V` fixing the basepoint `OnePoint.infty`. -/
noncomputable def repSphereHomeo {G : Type} [Group G] {V : Type}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ G V) (g : G) : OnePoint V ≃ₜ OnePoint V :=
  let e : V ≃ₜ V :=
    { toFun := ρ g
      invFun := ρ g⁻¹
      left_inv := fun v => by
        change (ρ g⁻¹ * ρ g) v = v
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      right_inv := fun v => by
        change (ρ g * ρ g⁻¹) v = v
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      continuous_toFun := (ρ g).continuous_of_finiteDimensional
      continuous_invFun := (ρ g⁻¹).continuous_of_finiteDimensional }
  { toFun := OnePoint.map e
    invFun := OnePoint.map e.symm
    left_inv := fun x => by
      cases x with
      | infty => rfl
      | coe v => simp
    right_inv := fun x => by
      cases x with
      | infty => rfl
      | coe v => simp
    continuous_toFun := by
      rw [continuous_def]
      intro s hs
      rw [OnePoint.isOpen_def] at hs ⊢
      have hpre : ((↑) : V → OnePoint V) ⁻¹' (OnePoint.map e ⁻¹' s) =
          e ⁻¹' (((↑) : V → OnePoint V) ⁻¹' s) := by
        ext v; simp
      refine ⟨fun hinf => ?_, ?_⟩
      · have himg : e ⁻¹' (((↑) : V → OnePoint V) ⁻¹' s)ᶜ =
            e.symm '' (((↑) : V → OnePoint V) ⁻¹' s)ᶜ := by
          ext v
          constructor
          · intro hv
            exact ⟨e v, hv, e.symm_apply_apply v⟩
          · rintro ⟨w, hw, rfl⟩
            simpa using hw
        rw [hpre, ← Set.preimage_compl, himg]
        exact (hs.1 (by simpa using hinf)).image e.symm.continuous
      · rw [hpre]
        exact hs.2.preimage e.continuous
    continuous_invFun := by
      rw [continuous_def]
      intro s hs
      rw [OnePoint.isOpen_def] at hs ⊢
      have hpre : ((↑) : V → OnePoint V) ⁻¹' (OnePoint.map e.symm ⁻¹' s) =
          e.symm ⁻¹' (((↑) : V → OnePoint V) ⁻¹' s) := by
        ext v; simp
      refine ⟨fun hinf => ?_, ?_⟩
      · have himg : e.symm ⁻¹' (((↑) : V → OnePoint V) ⁻¹' s)ᶜ =
            e '' (((↑) : V → OnePoint V) ⁻¹' s)ᶜ := by
          ext v
          constructor
          · intro hv
            exact ⟨e.symm v, hv, e.apply_symm_apply v⟩
          · rintro ⟨w, hw, rfl⟩
            simpa using hw
        rw [hpre, ← Set.preimage_compl, himg]
        exact (hs.1 (by simpa using hinf)).image e.continuous
      · rw [hpre]
        exact hs.2.preimage e.symm.continuous }

/-- The degree-1 cellular representation `ℤ[e_+, e_-]` in the tom Dieck `G`-CW structure on
`(S^V, ∞)` for a 1-dimensional real representation `V`, where `g ∈ G` fixes the two 1-cells
`(0, +∞)` and `(-∞, 0)` when `det(ρ g) > 0` and swaps them when `det(ρ g) < 0`. -/
noncomputable def cell1Rep {G : Type} [Group G] {V : Type}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ G V) : Rep.{0} ℤ G :=
  Rep.of (X := ℤ × ℤ)
    { toFun := fun g =>
        if orientationChar ρ g = 1 then (LinearMap.id : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ)
        else
          { toFun := fun p : ℤ × ℤ => (p.2, p.1)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      map_one' := by
        apply LinearMap.ext
        intro p
        simp
      map_mul' := fun g h => by
        apply LinearMap.ext
        intro p
        have hg := Int.units_eq_one_or (orientationChar ρ g)
        have hh := Int.units_eq_one_or (orientationChar ρ h)
        rcases hg with hg | hg <;> rcases hh with hh | hh <;>
          simp [map_mul, hg, hh] }

/-- The `G`-equivariant cellular boundary map `∂₁ : ℤ[e_+, e_-] → ℤ[v₀]` sending
`(a, b) ↦ a + b` in the reduced cellular chain complex of `(S^V, ∞)`. -/
noncomputable def cellDiff1D {G : Type} [Group G] {V : Type}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ G V) : cell1Rep ρ ⟶ Rep.trivial ℤ G ℤ :=
  Rep.ofHom
    ⟨{ toFun := fun p : ℤ × ℤ => p.1 + p.2
       map_add' := fun p q => by dsimp; omega
       map_smul' := fun r p => by dsimp; ring }, fun g => by
      apply LinearMap.ext
      intro p
      by_cases h : orientationChar ρ g = 1
      · simp [h]
      · simp [h]
        omega⟩

/-- The tom Dieck `G`-CW reduced cellular chain complex `C_*(S^V, ∞)` for a 1-dimensional real
representation `V`, reindexed cohomologically (`C^{-n} = C_n`) as a `CochainComplex (Rep ℤ G) ℤ`. -/
noncomputable def cellComplex1D {G : Type} [Group G] {V : Type}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ G V) : CochainComplex (Rep.{0} ℤ G) ℤ where
  X i := if i = -1 then cell1Rep ρ else if i = 0 then Rep.trivial ℤ G ℤ else 0
  d i j :=
    if h : i = -1 ∧ j = 0 then
      eqToHom (by rw [if_pos h.1]) ≫ cellDiff1D ρ ≫
        eqToHom (by rw [if_neg (by omega), if_pos h.2])
    else 0
  shape i j hij := by
    dsimp [ComplexShape.up] at hij
    rw [dif_neg]
    rintro ⟨rfl, rfl⟩
    exact hij rfl
  d_comp_d' i j k _ _ := by
    by_cases h1 : i = -1 ∧ j = 0
    · rcases h1 with ⟨rfl, rfl⟩
      simp
    · rw [dif_neg h1, zero_comp]

/-- Characterization of the reduced equivariant chain complex `C_*(S^V, ∞)` of a representation
sphere `S^V = OnePoint V` in the derived category `DerivedCategory (Rep ℤ G)`:
(1) `ρ` induces a continuous `G`-action on `S^V = OnePoint V` fixing `∞`;
(2) any complex of `G`-representations whose homology is concentrated in homological degree
`dim V` (cohomological degree `-dim V`) with `H_{dim V} ≅ ℤ^{det V}` is isomorphic in
`DerivedCategory (Rep ℤ G)` to `Σ^{dim V} ℤ^{det V}`, and this representation is uniquely
determined up to isomorphism;
(3) when `dim V = 1`, the explicit tom Dieck `G`-CW reduced cellular chain complex `cellComplex1D ρ`
is unconditionally isomorphic in `DerivedCategory (Rep ℤ G)` to `Σ^1 ℤ^{det V}`. -/
theorem main :
    ∀ {G : Type} [Group G] [HasDerivedCategory (Rep.{0} ℤ G)]
      {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
      (ρ : Representation ℝ G V),
      ((∀ g : G, repSphereHomeo ρ g OnePoint.infty = OnePoint.infty) ∧
       (∀ x : OnePoint V, repSphereHomeo ρ 1 x = x) ∧
       (∀ g h : G, ∀ x : OnePoint V,
         repSphereHomeo ρ (g * h) x = repSphereHomeo ρ g (repSphereHomeo ρ h x))) ∧
      (∀ (C : CochainComplex (Rep.{0} ℤ G) ℤ),
        (∀ i : ℤ, i ≠ -(Module.finrank ℝ V : ℤ) → IsZero (C.homology i)) →
        Nonempty (C.homology (-(Module.finrank ℝ V : ℤ)) ≅ orientationRep ρ) →
        Nonempty (DerivedCategory.Q.obj C ≅
          (DerivedCategory.singleFunctor (Rep.{0} ℤ G) (-(Module.finrank ℝ V : ℤ))).obj
            (orientationRep ρ)) ∧
        (∀ M : Rep.{0} ℤ G,
          Nonempty ((DerivedCategory.singleFunctor (Rep.{0} ℤ G)
            (-(Module.finrank ℝ V : ℤ))).obj M ≅ DerivedCategory.Q.obj C) →
          Nonempty (M ≅ orientationRep ρ))) ∧
      (Module.finrank ℝ V = 1 →
        Nonempty (DerivedCategory.Q.obj (cellComplex1D ρ) ≅
          (DerivedCategory.singleFunctor (Rep.{0} ℤ G) (-(Module.finrank ℝ V : ℤ))).obj
            (orientationRep ρ))) := by
  sorry

end OMA.S_mo_381140
