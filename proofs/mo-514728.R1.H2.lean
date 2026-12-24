import OMAReductions.R_mo_514728_R1
import Mathlib

-- Step mo-514728.R1.H2: hypothesis H2 of reduction mo-514728.R1.
-- H2 := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (c : Fin n → Fin n → Fin n → K) (x : Fin n → K),
--   (∀ i k, c i i k = 0) → (∀ i j k, -(c j i k) = c i j k) → (Jacobi in coordinates) → x ≠ 0 →
--   x ∈ span K (brackets) → ∃ m A, (∑ i, x i • A i) ≠ 0 ∧ ∀ i j, (∑ k, c i j k • A k) = A i * A j - A j * A i
-- Route: the structure-constant Lie algebra on Fin n → K, faithful representation from the vendored Ado theorem
-- (proofs/mo-514728.lean, a fully proved root, root lines 3–3927 vendored verbatim; the root final theorem OMA.solution and its
-- OMAStatements import are dropped). Tail: Lie ring/algebra instances on the structure-constant space, Jacobi via
-- coordinate reorderings, then LinearMap.toMatrix' of the representation on basis vectors.


local instance (priority := 100) {A : Type*} [Ring A] : LieRing A :=
  LieRing.ofAssociativeRing

-- Source: https://github.com/facebookresearch/atlas-lean/blob/6e37b8fc3ffc9330ca9d955e7108d166171c3ef9/MathlibExt/Algebra/Lie/LeviDecomposition.lean
-- Adapted to Mathlib v4.33.1 from Atlas Lean (Copyright (c) Meta Platforms, Inc. and affiliates.
-- All rights reserved. Licensed under Apache 2.0 as described in the upstream LICENSE).
namespace MathlibExt.Algebra.Lie.LandmarkWanted

open LieAlgebra

private theorem levi_repr_eq_dual
    {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Finite ι] [DecidableEq ι] {B : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) (b : Module.Basis ι K V) (x : V) (i : ι) :
    b.repr x i = B (B.dualBasis hB b i) x := by
  let _ := Fintype.ofFinite ι
  conv_rhs => rw [← b.sum_repr x]
  rw [map_sum]
  simp_rw [map_smul]
  simp_rw [LinearMap.BilinForm.apply_dualBasis_left hB b]
  simp

private noncomputable def leviTraceKernel
    {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M] : LieIdeal K L where
  __ := LinearMap.ker (LieModule.traceForm K L M)
  lie_mem := by
    intro x y hy
    change LieModule.traceForm K L M ⁅x, y⁆ = 0
    ext z
    rw [LieModule.traceForm_apply_lie_apply']
    have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hy) (⁅x, z⁆ : L)
    simpa using h

private theorem leviTraceKernel_isSolvable
    {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] [Module.Finite K M] [LieModule.IsFaithful K L M] :
    LieAlgebra.IsSolvable (leviTraceKernel (K := K) (L := L) (M := M)) := by
  let I := leviTraceKernel (K := K) (L := L) (M := M)
  change LieAlgebra.IsSolvable I
  have htf : LieModule.traceForm K I M = 0 := by
    ext x y
    change LieModule.traceForm K L M x.1 y.1 = 0
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp x.2) y
  let D' := LieAlgebra.derivedSeries K I 1
  have hnil : LieModule.IsNilpotent D' M :=
    LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero htf
  let D : LieIdeal K L := ⁅I, I⁆
  have hnil' (x : D) : IsNilpotent (LieModule.toEnd K D M x) := by
    have hxI : x.1 ∈ I := LieSubmodule.lie_le_left I I x.2
    have hxD' : (⟨x.1, hxI⟩ : I) ∈ LieAlgebra.derivedSeries K I 1 := by
      rw [LieIdeal.derivedSeries_eq_derivedSeriesOfIdeal_comap]
      exact x.2
    let x' : D' := ⟨⟨x.1, hxI⟩, hxD'⟩
    have hx := (LieModule.isNilpotent_iff_forall' (R := K)).mp hnil x'
    change IsNilpotent (LieModule.toEnd K L M x.1)
    change IsNilpotent (LieModule.toEnd K L M x'.1.1) at hx
    simpa [x'] using hx
  let φ := LieModule.toEnd K D M
  have hrange : LieRing.IsNilpotent φ.range := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := K) (L := φ.range)]
    rintro ⟨_, ⟨x, rfl⟩⟩
    apply LieAlgebra.isNilpotent_ad_of_isNilpotent
    exact hnil' x
  let _ : LieRing.IsNilpotent φ.range := hrange
  have hφ : Function.Injective φ.rangeRestrict := by
    intro x y hxy
    apply Subtype.ext
    apply LieModule.IsFaithful.injective_toEnd (R := K) (L := L) (M := M)
    exact congr_arg Subtype.val hxy
  have hD : LieRing.IsNilpotent D := hφ.lieAlgebra_isNilpotent
  let _ : LieRing.IsNilpotent D := hD
  let _ : LieAlgebra.IsSolvable D := inferInstance
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable K D
  rw [LieIdeal.derivedSeries_eq_bot_iff (R := K) (L := L) D] at hk
  change LieAlgebra.derivedSeriesOfIdeal K L k ⁅I, I⁆ = ⊥ at hk
  refine LieAlgebra.IsSolvable.mk (R := K) (L := I) (k := k + 1) ?_
  rw [LieIdeal.derivedSeries_eq_bot_iff (R := K) (L := L) I]
  rwa [LieAlgebra.derivedSeriesOfIdeal_add, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero]

private theorem levi_traceForm_nondegenerate
    {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [LieAlgebra.IsSemisimple K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M] [LieModule.IsFaithful K L M] :
    (LieModule.traceForm K L M).Nondegenerate := by
  let I := leviTraceKernel (K := K) (L := L) (M := M)
  have hsolv : LieAlgebra.IsSolvable I := leviTraceKernel_isSolvable
  let _ : LieAlgebra.IsSolvable I := hsolv
  have hI : I = ⊥ := LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable I
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot]
  change (I : Submodule K L) = ⊥
  exact congr_arg LieSubmodule.toSubmodule hI

private noncomputable def leviCasimir
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] [Module.Free K M] [Module.Finite K M]
    (hβ : (LieModule.traceForm K L M).Nondegenerate) : Module.End K M := by
  classical
  let b := Module.Free.chooseBasis K L
  exact ∑ i, LieModule.toEnd K L M (b i) *
    LieModule.toEnd K L M ((LieModule.traceForm K L M).dualBasis hβ b i)

private theorem levi_trace_casimir
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] [Module.Free K M] [Module.Finite K M]
    (hβ : (LieModule.traceForm K L M).Nondegenerate) :
    LinearMap.trace K M (leviCasimir hβ) = (Module.finrank K L : K) := by
  classical
  let b := Module.Free.chooseBasis K L
  change LinearMap.trace K M (∑ i, LieModule.toEnd K L M (b i) *
    LieModule.toEnd K L M ((LieModule.traceForm K L M).dualBasis hβ b i)) = _
  rw [map_sum]
  simp_rw [Module.End.mul_eq_comp]
  simp_rw [← LieModule.traceForm_apply_apply]
  simp_rw [LinearMap.BilinForm.apply_dualBasis_right hβ
    (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K L M)) b]
  simp [Module.finrank_eq_card_basis b]

private theorem levi_lie_dualBasis
    {K L M ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Fintype ι] [DecidableEq ι]
    (hβ : (LieModule.traceForm K L M).Nondegenerate)
    (b : Module.Basis ι K L) (x : L) (i : ι) :
    ⁅x, (LieModule.traceForm K L M).dualBasis hβ b i⁆ =
      -∑ j, b.repr ⁅x, b j⁆ i •
        (LieModule.traceForm K L M).dualBasis hβ b j := by
  let d := (LieModule.traceForm K L M).dualBasis hβ b
  apply d.repr.injective
  ext j
  rw [LinearMap.BilinForm.dualBasis_repr_apply]
  rw [LieModule.traceForm_apply_lie_apply']
  rw [← levi_repr_eq_dual hβ b ⁅x, b j⁆ i]
  simp [d, Finsupp.single_apply]

private theorem levi_casimir_commute
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] [Module.Free K M] [Module.Finite K M]
    (hβ : (LieModule.traceForm K L M).Nondegenerate) (x : L) :
    Commute (leviCasimir hβ) (LieModule.toEnd K L M x) := by
  classical
  let b := Module.Free.chooseBasis K L
  let d := (LieModule.traceForm K L M).dualBasis hβ b
  let ρ := LieModule.toEnd K L M
  change Commute (∑ i, ρ (b i) * ρ (d i)) (ρ x)
  rw [commute_iff_eq]
  rw [← sub_eq_zero]
  calc
    (∑ i, ρ (b i) * ρ (d i)) * ρ x - ρ x * (∑ i, ρ (b i) * ρ (d i)) =
        -(∑ i, (ρ ⁅x, b i⁆ * ρ (d i) + ρ (b i) * ρ ⁅x, d i⁆)) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [LieHom.map_lie ρ, LieHom.map_lie ρ, Ring.lie_def, Ring.lie_def]
          noncomm_ring
    _ = 0 := by
      have hxb (i) : ρ ⁅x, b i⁆ =
          ∑ j, b.repr ⁅x, b i⁆ j • ρ (b j) := by
        conv_lhs => rw [← b.sum_repr ⁅x, b i⁆]
        rw [map_sum]
        simp_rw [map_smul]
      have hxd (i) : ρ ⁅x, d i⁆ =
          -∑ j, b.repr ⁅x, b j⁆ i • ρ (d j) := by
        rw [levi_lie_dualBasis hβ b x i]
        rw [map_neg, map_sum]
        simp_rw [map_smul]
        rfl
      rw [Finset.sum_add_distrib]
      simp_rw [hxb, hxd]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        mul_neg, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      simp

private theorem levi_casimir_range_le
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] [Module.Free K M] [Module.Finite K M]
    (hβ : (LieModule.traceForm K L M).Nondegenerate) (W : Submodule K M)
    (hW : ∀ (x : L) (m : M), LieModule.toEnd K L M x m ∈ W) :
    LinearMap.range (leviCasimir hβ) ≤ W := by
  classical
  rintro _ ⟨m, rfl⟩
  let b := Module.Free.chooseBasis K L
  let d := (LieModule.traceForm K L M).dualBasis hβ b
  change (∑ i, LieModule.toEnd K L M (b i) * LieModule.toEnd K L M (d i)) m ∈ W
  rw [LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  rw [Module.End.mul_apply]
  exact hW (b i) _

private theorem levi_isKilling_killingCompl
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [LieAlgebra.IsSemisimple K L] (I : LieIdeal K L) :
    LieAlgebra.IsKilling K I.killingCompl := by
  let _ : LieAlgebra.IsKilling K L := inferInstance
  let H := I.killingCompl
  have hcompl : IsCompl I H := I.isCompl_killingCompl
  have hB := LieAlgebra.IsKilling.killingForm_nondegenerate K L
  have hrefl := (LieModule.traceForm_isSymm K L L).isRefl
  have horth : (killingForm K L).orthogonal H.toSubmodule = I.toSubmodule := by
    change (killingForm K L).orthogonal
      ((killingForm K L).orthogonal I.toSubmodule) = I.toSubmodule
    exact LinearMap.BilinForm.orthogonal_orthogonal hB hrefl I.toSubmodule
  have hdisj : Disjoint H.toSubmodule
      ((killingForm K L).orthogonal H.toSubmodule) := by
    rw [horth]
    exact LieSubmodule.disjoint_toSubmodule.mpr hcompl.disjoint.symm
  have hres : ((killingForm K L).restrict H.toSubmodule).Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal
      (killingForm K L) hrefl hdisj
  have hk : (killingForm K H).Nondegenerate := by
    rw [LieIdeal.killingForm_eq]
    exact hres
  refine LieAlgebra.IsKilling.mk ?_
  rw [eq_bot_iff]
  intro x hx
  rw [LieSubmodule.mem_bot]
  apply hk.2 x
  intro y
  exact (LieIdeal.mem_killingCompl K H ⊤).mp hx y (LieSubmodule.mem_top y)

private theorem levi_isFaithful_killingCompl_ker
    {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [LieAlgebra.IsSemisimple K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] :
    LieModule.IsFaithful K (LieModule.ker K L M).killingCompl M := by
  let I := LieModule.ker K L M
  let H := I.killingCompl
  let _ : LieAlgebra.IsKilling K L := inferInstance
  have hcompl : IsCompl I H := I.isCompl_killingCompl
  refine ⟨?_⟩
  intro x y hxy
  apply Subtype.ext
  change LieModule.toEnd K L M x.1 = LieModule.toEnd K L M y.1 at hxy
  have hker : x.1 - y.1 ∈ I := by
    change LieModule.toEnd K L M (x.1 - y.1) = 0
    rw [map_sub, sub_eq_zero]
    exact hxy
  have hH : x.1 - y.1 ∈ H := H.sub_mem x.2 y.2
  have hz : x.1 - y.1 ∈ I ⊓ H := ⟨hker, hH⟩
  rw [hcompl.inf_eq_bot] at hz
  change x.1 - y.1 = 0 at hz
  exact sub_eq_zero.mp hz

private theorem levi_lie_top_eq_top
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieAlgebra.IsSemisimple K L] :
    ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ = ⊤ := by
  apply top_unique
  calc
    (⊤ : LieIdeal K L) = sSup {I : LieIdeal K L | IsAtom I} :=
      LieAlgebra.IsSemisimple.sSup_atoms_eq_top.symm
    _ ≤ ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ := by
      apply sSup_le
      intro I hI
      rw [← lie_eq_self_of_isAtom_of_nonabelian I hI
        (LieAlgebra.IsSemisimple.non_abelian_of_isAtom I hI)]
      exact LieSubmodule.mono_lie le_top le_top

private theorem levi_codim_one_action_mem
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieAlgebra.IsSemisimple K L] [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [Module.Finite K M]
    (W : LieSubmodule K L M) (hW : Module.finrank K (M ⧸ W) = 1) :
    ∀ (x : L) (m : M), ⁅x, m⁆ ∈ W := by
  let Q := M ⧸ W
  have hendcomm (f g : Module.End K Q) : Commute f g := by
    obtain ⟨a, ha, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hW f
    obtain ⟨b, hb, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hW g
    rw [ha, hb]
    ext q
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
    rw [mul_comm]
  have hbracket (x y : L) : LieModule.toEnd K L Q ⁅x, y⁆ = 0 := by
    rw [LieHom.map_lie, Ring.lie_def, (hendcomm _ _).eq, sub_self]
  have hle : ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ ≤ LieModule.ker K L Q := by
    rw [LieSubmodule.lie_le_iff]
    intro x _ y _
    change LieModule.toEnd K L Q ⁅x, y⁆ = 0
    exact hbracket x y
  have hker : LieModule.ker K L Q = ⊤ := by
    apply top_unique
    rw [← levi_lie_top_eq_top]
    exact hle
  intro x m
  apply (LieSubmodule.Quotient.mk_eq_zero W).mp
  rw [LieModuleHom.map_lie]
  have hx : x ∈ LieModule.ker K L Q := by
    rw [hker]
    exact LieSubmodule.mem_top x
  change LieModule.toEnd K L Q x ((LieSubmodule.Quotient.mk' W) m) = 0
  change LieModule.toEnd K L Q x = 0 at hx
  rw [hx]
  rfl

private theorem levi_exists_isCompl_of_trivial_action
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (htriv : ∀ (x : L) (m : M), ⁅x, m⁆ = 0) (W : LieSubmodule K L M) :
    ∃ U : LieSubmodule K L M, IsCompl W U := by
  obtain ⟨U, hU⟩ := W.toSubmodule.exists_isCompl
  let U' : LieSubmodule K L M :=
    { __ := U
      lie_mem := by
        intro x m _
        rw [htriv]
        exact zero_mem U }
  exact ⟨U', LieSubmodule.isCompl_toSubmodule.mp hU⟩

private def leviZeroFitting
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (c : Module.End K M)
    (hc : ∀ x : L, Commute c (LieModule.toEnd K L M x)) : LieSubmodule K L M where
  __ := c.maxGenEigenspace 0
  lie_mem := by
    intro x m hm
    exact Module.End.mapsTo_maxGenEigenspace_of_comm (hc x) 0 hm

private theorem levi_finrank_quotient_comap
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M] (V W : LieSubmodule K L M) (hVW : V ⊔ W = ⊤) :
    Module.finrank K (V ⧸ W.comap V.incl) = Module.finrank K (M ⧸ W) := by
  change Module.finrank K (V ⧸ (W.comap V.incl).toSubmodule) =
    Module.finrank K (M ⧸ W.toSubmodule)
  let f : V →ₗ[K] M ⧸ W := W.toSubmodule.mkQ.comp V.toSubmodule.subtype
  have hker : LinearMap.ker f = (W.comap V.incl).toSubmodule := by
    ext v
    simp [f]
  have hsurj : Function.Surjective f := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ m =>
      have hm : m ∈ V ⊔ W := by
        rw [hVW]
        exact LieSubmodule.mem_top m
      rw [LieSubmodule.mem_sup] at hm
      obtain ⟨v, hv, w, hw, rfl⟩ := hm
      refine ⟨⟨v, hv⟩, ?_⟩
      change LieSubmodule.Quotient.mk (N := W) v =
        LieSubmodule.Quotient.mk (N := W) (v + w)
      apply (Submodule.Quotient.eq W.toSubmodule).2
      have hw' : w ∈ W.toSubmodule := hw
      simpa only [sub_add_cancel_left, neg_mem_iff] using hw'
  calc
    Module.finrank K (V ⧸ (W.comap V.incl).toSubmodule) =
        Module.finrank K (V ⧸ LinearMap.ker f) := by rw [hker]
    _ = Module.finrank K (LinearMap.range f) := f.quotKerEquivRange.finrank_eq
    _ = Module.finrank K (M ⧸ W) := by
      exact (LinearEquiv.ofTop (LinearMap.range f)
        (LinearMap.range_eq_top.mpr hsurj)).finrank_eq

private theorem levi_isCompl_map_of_isCompl_comap
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (V W : LieSubmodule K L M) (hVW : V ⊔ W = ⊤)
    (U : LieSubmodule K L V) (hU : IsCompl (W.comap V.incl) U) :
    IsCompl W (U.map V.incl) := by
  constructor
  · rw [disjoint_iff]
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxW, hxU⟩ := hx
    change x ∈ U.toSubmodule.map V.toSubmodule.subtype at hxU
    rw [Submodule.mem_map] at hxU
    obtain ⟨u, hu, rfl⟩ := hxU
    have huW : u ∈ W.comap V.incl := hxW
    have hu0 : u ∈ (W.comap V.incl) ⊓ U := ⟨huW, hu⟩
    rw [hU.inf_eq_bot] at hu0
    change u = 0 at hu0
    change (u.1 : M) = 0
    exact congr_arg Subtype.val hu0
  · rw [codisjoint_iff]
    apply top_unique
    intro x _
    have hx : x ∈ V ⊔ W := by
      rw [hVW]
      exact LieSubmodule.mem_top x
    rw [LieSubmodule.mem_sup] at hx
    obtain ⟨v, hv, w, hw, rfl⟩ := hx
    let v' : V := ⟨v, hv⟩
    have hv' : v' ∈ (W.comap V.incl) ⊔ U := by
      rw [hU.sup_eq_top]
      exact LieSubmodule.mem_top v'
    rw [LieSubmodule.mem_sup] at hv'
    obtain ⟨a, ha, b, hb, hab⟩ := hv'
    rw [LieSubmodule.mem_sup]
    refine ⟨a.1 + w, W.add_mem ha hw, b.1, ?_, ?_⟩
    · exact LieSubmodule.mem_map_of_mem hb
    · apply_fun Subtype.val at hab
      dsimp [v'] at hab
      rw [← hab]
      abel

private theorem levi_codim_one_complement_aux
    (n : ℕ) {K L M : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [Module.Finite K L] [LieAlgebra.IsSemisimple K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M] (W : LieSubmodule K L M)
    (hquot : Module.finrank K (M ⧸ W) = 1) (_hlt : Module.finrank K W < n) :
    ∃ U : LieSubmodule K L M, IsCompl W U := by
  classical
  let I := LieModule.ker K L M
  let H := I.killingCompl
  let _ : LieAlgebra.IsKilling K L := inferInstance
  have hcompl : IsCompl I H := I.isCompl_killingCompl
  have hHkilling : LieAlgebra.IsKilling K H := levi_isKilling_killingCompl I
  let _ : LieAlgebra.IsKilling K H := hHkilling
  let _ : LieAlgebra.IsSemisimple K H := inferInstance
  by_cases hH0 : Module.finrank K H = 0
  · have hHbot : H = ⊥ := by
      rw [← LieSubmodule.toSubmodule_inj]
      exact Submodule.finrank_eq_zero.mp hH0
    have hItop : I = ⊤ := by
      have hs := hcompl.sup_eq_top
      rwa [hHbot, sup_bot_eq] at hs
    apply levi_exists_isCompl_of_trivial_action (W := W)
    intro x m
    have hx : x ∈ I := by
      rw [hItop]
      exact LieSubmodule.mem_top x
    change LieModule.toEnd K L M x = 0 at hx
    change LieModule.toEnd K L M x m = 0
    rw [hx]
    rfl
  · have hfaithful : LieModule.IsFaithful K H M :=
      levi_isFaithful_killingCompl_ker
    let _ : LieModule.IsFaithful K H M := hfaithful
    have hβ : (LieModule.traceForm K H M).Nondegenerate :=
      levi_traceForm_nondegenerate
    let c := leviCasimir hβ
    have hcL (x : L) : Commute c (LieModule.toEnd K L M x) := by
      have hx : x ∈ I ⊔ H := by
        rw [hcompl.sup_eq_top]
        exact LieSubmodule.mem_top x
      rw [LieSubmodule.mem_sup] at hx
      obtain ⟨i, hi, h, hh, rfl⟩ := hx
      have hi0 : LieModule.toEnd K L M i = 0 := by
        exact hi
      have hch := levi_casimir_commute hβ (⟨h, hh⟩ : H)
      change Commute c (LieModule.toEnd K L M h) at hch
      rw [map_add, hi0, zero_add]
      exact hch
    let V := leviZeroFitting c hcL
    let P := ⨅ k : ℕ, LinearMap.range (c ^ k)
    have hV : V.toSubmodule = ⨆ k : ℕ, LinearMap.ker (c ^ k) := by
      change c.maxGenEigenspace 0 = _
      rw [← Module.End.iSup_genEigenspace_eq]
      simp_rw [Module.End.genEigenspace_zero_nat]
    have hVP : IsCompl V.toSubmodule P := by
      rw [hV]
      exact LinearMap.isCompl_iSup_ker_pow_iInf_range_pow c
    have haction := levi_codim_one_action_mem W hquot
    have hcW : LinearMap.range c ≤ W.toSubmodule := by
      apply levi_casimir_range_le hβ W.toSubmodule
      intro x m
      exact haction x.1 m
    have hPW : P ≤ W.toSubmodule := by
      calc
        P ≤ LinearMap.range (c ^ 1) := iInf_le _ 1
        _ = LinearMap.range c := by rw [pow_one]
        _ ≤ W.toSubmodule := hcW
    have hPne : P ≠ ⊥ := by
      intro hP
      have hVtop : V.toSubmodule = ⊤ := by
        have hs := hVP.sup_eq_top
        rwa [hP, sup_bot_eq] at hs
      have hpoint : ∀ m : M, ∃ k : ℕ, (c ^ k) m = 0 := by
        intro m
        have hm : m ∈ c.maxGenEigenspace 0 := by
          change m ∈ V.toSubmodule
          rw [hVtop]
          exact Submodule.mem_top
        simpa using (Module.End.mem_maxGenEigenspace c 0 m).mp hm
      have hnil : IsNilpotent c :=
        ((LinearMap.charpoly_nilpotent_tfae c).out 2 0).mp hpoint
      have htrace0 : LinearMap.trace K M c = 0 :=
        (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
      rw [levi_trace_casimir hβ] at htrace0
      exact (Nat.cast_ne_zero.mpr hH0) htrace0
    have hVWsub : V.toSubmodule ⊔ W.toSubmodule = ⊤ := by
      apply top_unique
      rw [← hVP.sup_eq_top]
      exact sup_le_sup le_rfl hPW
    have hVW : V ⊔ W = ⊤ := by
      rw [← LieSubmodule.toSubmodule_inj]
      exact hVWsub
    have hInfLt : V.toSubmodule ⊓ W.toSubmodule < W.toSubmodule := by
      refine lt_of_le_of_ne inf_le_right ?_
      intro heq
      have hWV : W.toSubmodule ≤ V.toSubmodule := by
        rw [← heq]
        exact inf_le_left
      have hPV : P ≤ V.toSubmodule := hPW.trans hWV
      apply hPne
      rw [← le_bot_iff, ← hVP.inf_eq_bot]
      exact le_inf hPV le_rfl
    let W' := W.comap V.incl
    have hmapW' : W'.map V.incl = V ⊓ W := by
      ext x
      constructor
      · intro hx
        rw [LieSubmodule.mem_map] at hx
        obtain ⟨w, hw, rfl⟩ := hx
        exact ⟨w.2, hw⟩
      · rintro ⟨hxV, hxW⟩
        exact LieSubmodule.mem_map_of_mem (m := (⟨x, hxV⟩ : V)) hxW
    have hfinW' : Module.finrank K W' = Module.finrank K ↑(V ⊓ W) := by
      rw [← hmapW']
      exact (LieSubmodule.equivMapOfInjective W' V.injective_incl).toLinearEquiv.finrank_eq
    have hlt' : Module.finrank K W' < Module.finrank K W := by
      rw [hfinW']
      exact Submodule.finrank_lt_finrank_of_lt hInfLt
    have hquot' : Module.finrank K (V ⧸ W') = 1 := by
      rw [levi_finrank_quotient_comap V W hVW]
      exact hquot
    obtain ⟨U, hU⟩ := levi_codim_one_complement_aux (Module.finrank K W) W' hquot' hlt'
    exact ⟨U.map V.incl, levi_isCompl_map_of_isCompl_comap V W hVW U hU⟩
termination_by n
decreasing_by exact _hlt

private theorem levi_codim_one_complement
    {K L M : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [Module.Finite K L] [LieAlgebra.IsSemisimple K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M] (W : LieSubmodule K L M)
    (hquot : Module.finrank K (M ⧸ W) = 1) :
    ∃ U : LieSubmodule K L M, IsCompl W U :=
  levi_codim_one_complement_aux (Module.finrank K W + 1) W hquot (Nat.lt_succ_self _)

private def leviHomVanishing
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (W : LieSubmodule K L M) : LieSubmodule K L (M →ₗ[K] W) where
  carrier := {f | ∀ w : W, f w = 0}
  zero_mem' w := rfl
  add_mem' {f g} hf hg w := by rw [LinearMap.add_apply, hf, hg, add_zero]
  smul_mem' a f hf w := by rw [LinearMap.smul_apply, hf, smul_zero]
  lie_mem := by
    intro x f hf w
    rw [LieHom.lie_apply]
    rw [hf, lie_zero]
    have hfw := hf (⟨⁅x, w.1⁆, W.lie_mem w.2⟩ : W)
    simpa using hfw

/-- Let `K` be a commutative ring, `L` a Lie algebra over `K`, `M` an `L`-module over `K`
and `W` a Lie submodule of `M`. If a linear map `f : M →ₗ[K] W` acts on `W` as
multiplication by a scalar `a`, then `⁅x, f⁆` vanishes on `W` for every `x : L`. -/
private theorem levi_lie_mem_HomVanishing_of_scalar
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (W : LieSubmodule K L M) {f : M →ₗ[K] W} {a : K} (hf : ∀ w : W, f w = a • w)
    (x : L) : ⁅x, f⁆ ∈ leviHomVanishing W := by
  intro w
  change ⁅x, f w⁆ - f (↑(⁅x, w⁆) : M) = 0
  rw [hf w, hf (⁅x, w⁆), lie_smul, sub_self]

private def leviHomScalarMaps
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (W : LieSubmodule K L M) : LieSubmodule K L (M →ₗ[K] W) where
  carrier := {f | ∃ a : K, ∀ w : W, f w = a • w}
  zero_mem' := ⟨0, fun w ↦ by simp⟩
  add_mem' {f g} := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, fun w ↦ ?_⟩
    rw [LinearMap.add_apply, ha, hb, add_smul]
  smul_mem' c f := by
    rintro ⟨a, ha⟩
    refine ⟨c * a, fun w ↦ ?_⟩
    rw [LinearMap.smul_apply, ha, mul_smul]
  lie_mem := by
    intro x f hf
    obtain ⟨a, ha⟩ := hf
    exact ⟨0, fun w ↦ by
      simpa only [zero_smul] using levi_lie_mem_HomVanishing_of_scalar W ha x w⟩

private theorem levi_scalar_unique
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (W : LieSubmodule K L M) (hW : W ≠ ⊥) {a b : K}
    (h : ∀ w : W, a • w = b • w) : a = b := by
  have hWsub : W.toSubmodule ≠ ⊥ := by
    intro h
    apply hW
    rw [← LieSubmodule.toSubmodule_inj]
    exact h
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWsub
  have hab : a • w = b • w := congrArg Subtype.val (h ⟨w, hw⟩)
  have hz : (a - b) • w = 0 := by rw [sub_smul, hab, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hw0)

private noncomputable def leviHomScalar
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (W : LieSubmodule K L M) (hW : W ≠ ⊥) :
    leviHomScalarMaps W →ₗ[K] K where
  toFun f := Classical.choose f.2
  map_add' f g := by
    apply levi_scalar_unique W hW
    intro w
    calc
      Classical.choose (f + g).property • w = (f + g : M →ₗ[K] W) w :=
        (Classical.choose_spec (f + g).property w).symm
      _ = f.1 w + g.1 w := rfl
      _ = Classical.choose f.property • w + Classical.choose g.property • w := by
        rw [Classical.choose_spec f.property w, Classical.choose_spec g.property w]
      _ = (Classical.choose f.property + Classical.choose g.property) • w :=
        (add_smul _ _ _).symm
  map_smul' c f := by
    apply levi_scalar_unique W hW
    intro w
    calc
      Classical.choose (c • f).property • w = (c • f : M →ₗ[K] W) w :=
        (Classical.choose_spec (c • f).property w).symm
      _ = c • f.1 w := rfl
      _ = c • (Classical.choose f.property • w) := by
        rw [Classical.choose_spec f.property w]
      _ = (c * Classical.choose f.property) • w := (mul_smul _ _ _).symm

private theorem leviHomScalar_apply
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (W : LieSubmodule K L M) (hW : W ≠ ⊥)
    (f : leviHomScalarMaps W) (w : W) :
    f.1 w = leviHomScalar W hW f • w :=
  Classical.choose_spec f.2 w

private theorem leviHomScalar_ker
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (W : LieSubmodule K L M) (hW : W ≠ ⊥) :
    LinearMap.ker (leviHomScalar W hW) =
      (leviHomVanishing W).toSubmodule.comap
        (leviHomScalarMaps W).toSubmodule.subtype := by
  ext f
  constructor
  · intro hf
    change leviHomScalar W hW f = 0 at hf
    change ∀ w : W, f.1 w = 0
    intro w
    rw [leviHomScalar_apply W hW f w, hf, zero_smul]
  · intro hf
    change leviHomScalar W hW f = 0
    apply levi_scalar_unique W hW
    intro w
    rw [zero_smul]
    exact (leviHomScalar_apply W hW f w).symm.trans (hf w)

private theorem leviHomScalar_surjective
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (W : LieSubmodule K L M) (hW : W ≠ ⊥) :
    Function.Surjective (leviHomScalar W hW) := by
  obtain ⟨Q, hQ⟩ := W.toSubmodule.exists_isCompl
  let p : M →ₗ[K] W := W.toSubmodule.projectionOnto Q hQ
  have hp (w : W) : p w = w := by
    exact Submodule.projectionOnto_apply_left hQ w
  let pv : leviHomScalarMaps W :=
    ⟨p, 1, fun w ↦ by rw [hp, one_smul]⟩
  have hpv : leviHomScalar W hW pv = 1 := by
    apply levi_scalar_unique W hW
    intro w
    rw [one_smul]
    exact (leviHomScalar_apply W hW pv w).symm.trans (hp w)
  intro a
  refine ⟨a • pv, ?_⟩
  rw [LinearMap.map_smul, hpv, smul_eq_mul, mul_one]

private theorem leviHomScalarMaps_quotient_finrank
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M] (W : LieSubmodule K L M) (hW : W ≠ ⊥) :
    Module.finrank K
        (leviHomScalarMaps W ⧸
          (leviHomVanishing W).comap (leviHomScalarMaps W).incl) = 1 := by
  let s := leviHomScalar W hW
  have hsKer : LinearMap.ker s =
      ((leviHomVanishing W).comap (leviHomScalarMaps W).incl).toSubmodule := by
    exact leviHomScalar_ker W hW
  have hsRange : LinearMap.range s = ⊤ :=
    LinearMap.range_eq_top.mpr (leviHomScalar_surjective W hW)
  change Module.finrank K
      (leviHomScalarMaps W ⧸
        ((leviHomVanishing W).comap (leviHomScalarMaps W).incl).toSubmodule) = 1
  rw [← hsKer, s.quotKerEquivRange.finrank_eq, hsRange]
  rw [finrank_top]
  exact Module.finrank_self K

private theorem levi_lie_mem_HomVanishing_of_mem_scalarMaps
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (W : LieSubmodule K L M) (f : leviHomScalarMaps W) (x : L) :
    ⁅x, (f.1 : M →ₗ[K] W)⁆ ∈ leviHomVanishing W := by
  obtain ⟨a, ha⟩ := f.2
  exact levi_lie_mem_HomVanishing_of_scalar W ha x

/-- Weyl's complete reducibility theorem for finite-dimensional modules over a
semisimple Lie algebra in characteristic zero. -/
theorem _root_.LieModule.exists_isCompl_of_isSemisimple
    {K L M : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [Module.Finite K L] [LieAlgebra.IsSemisimple K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M] (W : LieSubmodule K L M) :
    ∃ U : LieSubmodule K L M, IsCompl W U := by
  by_cases hW : W = ⊥
  · subst W
    exact ⟨⊤, isCompl_bot_top⟩
  let V := leviHomScalarMaps W
  let Z := (leviHomVanishing W).comap V.incl
  have hfin : Module.finrank K (V ⧸ Z) = 1 :=
    leviHomScalarMaps_quotient_finrank W hW
  obtain ⟨T, hT⟩ := levi_codim_one_complement Z hfin
  obtain ⟨pv, hpvScalar⟩ := leviHomScalar_surjective W hW 1
  have hpvMem : pv ∈ Z ⊔ T := by
    rw [hT.sup_eq_top]
    trivial
  rw [LieSubmodule.mem_sup] at hpvMem
  obtain ⟨z, hz, t, ht, hzt⟩ := hpvMem
  have hzScalar : leviHomScalar W hW z = 0 := by
    have hzKer : z ∈ LinearMap.ker (leviHomScalar W hW) := by
      rw [leviHomScalar_ker W hW]
      exact hz
    exact hzKer
  have htScalar : leviHomScalar W hW t = 1 := by
    have h := congrArg (fun f : V ↦ leviHomScalar W hW f) hzt
    rw [LinearMap.map_add, hzScalar, zero_add, hpvScalar] at h
    exact h
  have htApply (w : W) : t.1 w = w := by
    rw [leviHomScalar_apply W hW t w, htScalar, one_smul]
  have htInvariant (x : L) : ⁅x, (t.1 : M →ₗ[K] W)⁆ = 0 := by
    have hxZ : ⁅x, t⁆ ∈ Z := by
      exact levi_lie_mem_HomVanishing_of_mem_scalarMaps W t x
    have hxT : ⁅x, t⁆ ∈ T := T.lie_mem ht
    have hxBot : ⁅x, t⁆ ∈ (⊥ : LieSubmodule K L V) := by
      rw [← hT.inf_eq_bot]
      exact ⟨hxZ, hxT⟩
    have hxZero : ⁅x, t⁆ = 0 := by simpa using hxBot
    exact congrArg Subtype.val hxZero
  let U : LieSubmodule K L M :=
    { carrier := {m | t.1 m = 0}
      zero_mem' := LinearMap.map_zero t.1
      add_mem' := by
        intro a b ha hb
        change t.1 (a + b) = 0
        rw [LinearMap.map_add, ha, hb, add_zero]
      smul_mem' := by
        intro a m hm
        change t.1 (a • m) = 0
        rw [LinearMap.map_smul, hm, smul_zero]
      lie_mem := by
        intro x m hm
        have h := congrArg (fun f : M →ₗ[K] W ↦ f m) (htInvariant x)
        rw [LieHom.lie_apply, hm, lie_zero, zero_sub] at h
        exact neg_eq_zero.mp h }
  refine ⟨U, ?_⟩
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    intro m hm
    have htm : t.1 m = 0 := hm.2
    have hrest := htApply (⟨m, hm.1⟩ : W)
    have hm0 : m = 0 := by
      have h := congrArg Subtype.val hrest
      rw [htm] at h
      exact h.symm
    change m = 0
    exact hm0
  · rw [codisjoint_iff, eq_top_iff]
    intro m _
    rw [LieSubmodule.mem_sup]
    refine ⟨(t.1 m).1, (t.1 m).2, m - (t.1 m).1, ?_, ?_⟩
    · change t.1 (m - (t.1 m).1) = 0
      rw [LinearMap.map_sub, htApply (t.1 m), sub_self]
    · abel

private noncomputable def leviFactorAction
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (I : LieIdeal K L) (hI : ∀ x ∈ I, ∀ m : M, ⁅x, m⁆ = 0) :
    (L ⧸ I) →ₗ⁅K⁆ Module.End K M := by
  let f := LieModule.toEnd K L M
  have hker : I.toSubmodule ≤ LinearMap.ker (f : L →ₗ[K] Module.End K M) := by
    intro x hx
    rw [LinearMap.mem_ker]
    ext m
    exact hI x hx m
  exact
    { I.toSubmodule.liftQ (f : L →ₗ[K] Module.End K M) hker with
      map_lie' := by
        intro x y
        induction x using Submodule.Quotient.induction_on with
        | _ x =>
          induction y using Submodule.Quotient.induction_on with
          | _ y =>
            rw [← LieSubmodule.Quotient.mk_bracket]
            change f ⁅x, y⁆ = ⁅f x, f y⁆
            exact f.map_lie x y }

private noncomputable abbrev leviFactorLieRingModule
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (I : LieIdeal K L) (hI : ∀ x ∈ I, ∀ m : M, ⁅x, m⁆ = 0) :
    LieRingModule (L ⧸ I) M :=
  LieRingModule.compLieHom M (leviFactorAction I hI)

private theorem leviFactorLieModule
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (I : LieIdeal K L) (hI : ∀ x ∈ I, ∀ m : M, ⁅x, m⁆ = 0) :
    @LieModule K (L ⧸ I) M _ _ _ _ _ (leviFactorLieRingModule I hI) :=
  LieModule.compLieHom M (leviFactorAction I hI)

private theorem leviFactorAction_mk
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (I : LieIdeal K L) (hI : ∀ x ∈ I, ∀ m : M, ⁅x, m⁆ = 0)
    (x : L) (m : M) :
    leviFactorAction I hI (LieSubmodule.Quotient.mk x) m = ⁅x, m⁆ := by
  rfl

private noncomputable def leviFactorSubmodule
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (I : LieIdeal K L) (hI : ∀ x ∈ I, ∀ m : M, ⁅x, m⁆ = 0)
    (W : LieSubmodule K L M) :
    letI := leviFactorLieRingModule I hI
    LieSubmodule K (L ⧸ I) M := by
  letI := leviFactorLieRingModule I hI
  exact
    { W.toSubmodule with
      lie_mem := by
        intro x m hm
        induction x using Submodule.Quotient.induction_on with
        | _ x =>
          change leviFactorAction I hI (LieSubmodule.Quotient.mk x) m ∈ W
          rw [leviFactorAction_mk I hI]
          exact W.lie_mem hm }

private noncomputable def leviUnfactorSubmodule
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (I : LieIdeal K L) (hI : ∀ x ∈ I, ∀ m : M, ⁅x, m⁆ = 0) :
    letI := leviFactorLieRingModule I hI
    LieSubmodule K (L ⧸ I) M → LieSubmodule K L M := by
  letI := leviFactorLieRingModule I hI
  intro W
  exact
    { W.toSubmodule with
      lie_mem := by
        intro x m hm
        rw [← leviFactorAction_mk I hI]
        exact W.lie_mem hm }

private theorem levi_factor_exists_isCompl
    {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] (I : LieIdeal K L)
    [LieAlgebra.IsSemisimple K (L ⧸ I)]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M]
    (hI : ∀ x ∈ I, ∀ m : M, ⁅x, m⁆ = 0) (W : LieSubmodule K L M) :
    ∃ U : LieSubmodule K L M, IsCompl W U := by
  let _ := leviFactorLieRingModule I hI
  let _ := leviFactorLieModule I hI
  obtain ⟨U, hU⟩ :=
    LieModule.exists_isCompl_of_isSemisimple (leviFactorSubmodule I hI W)
  refine ⟨leviUnfactorSubmodule I hI U, ?_⟩
  rw [← LieSubmodule.isCompl_toSubmodule] at hU ⊢
  exact hU

private def leviQuotientMk
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) : L →ₗ⁅K⁆ L ⧸ I :=
  { (LieSubmodule.Quotient.mk' I : L →ₗ[K] L ⧸ I) with
    map_lie' := by
      intro x y
      change LieSubmodule.Quotient.mk ⁅x, y⁆ =
        ⁅LieSubmodule.Quotient.mk x, LieSubmodule.Quotient.mk y⁆
      exact LieSubmodule.Quotient.mk_bracket I x y }

@[simp] private theorem leviQuotientMk_apply
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (x : L) :
    leviQuotientMk I x = LieSubmodule.Quotient.mk x := by
  rfl

private theorem leviQuotientMk_surjective
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) : Function.Surjective (leviQuotientMk I) := by
  intro y
  obtain ⟨x, hx⟩ := LieSubmodule.Quotient.surjective_mk' I y
  exact ⟨x, (leviQuotientMk_apply I x).trans hx⟩

@[simp] private theorem leviQuotientMk_ker
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) : (leviQuotientMk I).ker = I := by
  ext x
  rw [LieHom.mem_ker, leviQuotientMk_apply]
  exact LieSubmodule.Quotient.mk_eq_zero (N := I)

private theorem levi_isSolvable_of_ker_quotient
    {K L L' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (f : L →ₗ⁅K⁆ L')
    (hf : Function.Surjective f) [LieAlgebra.IsSolvable f.ker]
    [LieAlgebra.IsSolvable L'] : LieAlgebra.IsSolvable L := by
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable K L'
  obtain ⟨l, hl⟩ := LieAlgebra.IsSolvable.solvable K f.ker
  apply LieAlgebra.IsSolvable.mk (R := K) (L := L) (k := l + k)
  change LieAlgebra.derivedSeriesOfIdeal K L (l + k) ⊤ = ⊥
  rw [LieAlgebra.derivedSeriesOfIdeal_add]
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hl
  apply le_bot_iff.mp
  rw [← hl]
  apply LieAlgebra.derivedSeriesOfIdeal_mono
  rw [← LieIdeal.map_eq_bot_iff]
  rw [LieIdeal.derivedSeries_map_eq k hf, hk]

private def leviComapMap
    {K L L' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (f : L →ₗ⁅K⁆ L') (J : LieIdeal K L') :
    J.comap f →ₗ⁅K⁆ J where
  toFun x := ⟨f x.1, x.2⟩
  map_add' x y := Subtype.ext (f.map_add x.1 y.1)
  map_smul' c x := Subtype.ext (f.map_smul c x.1)
  map_lie' := by
    intro x y
    apply Subtype.ext
    exact f.map_lie x.1 y.1

private theorem leviComapMap_surjective
    {K L L' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (f : L →ₗ⁅K⁆ L')
    (hf : Function.Surjective f) (J : LieIdeal K L') :
    Function.Surjective (leviComapMap f J) := by
  intro y
  obtain ⟨x, hx⟩ := hf y
  have hxJ : x ∈ J.comap f := by
    change f x ∈ J
    rw [hx]
    exact y.2
  refine ⟨⟨x, hxJ⟩, ?_⟩
  apply Subtype.ext
  exact hx

private def leviComapMapKerToKer
    {K L L' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (f : L →ₗ⁅K⁆ L') (J : LieIdeal K L') :
    (leviComapMap f J).ker →ₗ⁅K⁆ f.ker where
  toFun x := ⟨x.1.1, by
    rw [LieHom.mem_ker]
    have hx : leviComapMap f J x.1 = 0 := LieHom.mem_ker.mp x.2
    have h := congrArg Subtype.val hx
    exact h⟩
  map_add' x y := Subtype.ext rfl
  map_smul' c x := Subtype.ext rfl
  map_lie' := by
    intro x y
    apply Subtype.ext
    rfl

private theorem leviComapMapKerToKer_injective
    {K L L' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (f : L →ₗ⁅K⁆ L') (J : LieIdeal K L') :
    Function.Injective (leviComapMapKerToKer f J) := by
  intro x y h
  have hxy := congrArg (fun z : f.ker ↦ z.1) h
  change x.1.1 = y.1.1 at hxy
  exact Subtype.ext (Subtype.ext hxy)

private theorem levi_isSolvable_comap
    {K L L' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (f : L →ₗ⁅K⁆ L')
    (hf : Function.Surjective f) [LieAlgebra.IsSolvable f.ker]
    (J : LieIdeal K L') [LieAlgebra.IsSolvable J] :
    LieAlgebra.IsSolvable (J.comap f) := by
  let q := leviComapMap f J
  have _ : LieAlgebra.IsSolvable q.ker :=
    (leviComapMapKerToKer_injective f J).lieAlgebra_isSolvable
  exact levi_isSolvable_of_ker_quotient q (leviComapMap_surjective f hf J)

private def leviMapRestrict
    {K L L' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (f : L →ₗ⁅K⁆ L') (I : LieIdeal K L) :
    I →ₗ⁅K⁆ I.map f where
  toFun x := ⟨f x.1, LieIdeal.mem_map x.2⟩
  map_add' x y := Subtype.ext (f.map_add x.1 y.1)
  map_smul' c x := Subtype.ext (f.map_smul c x.1)
  map_lie' := by
    intro x y
    apply Subtype.ext
    exact f.map_lie x.1 y.1

private theorem leviMapRestrict_surjective
    {K L L' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (f : L →ₗ⁅K⁆ L')
    (hf : Function.Surjective f) (I : LieIdeal K L) :
    Function.Surjective (leviMapRestrict f I) := by
  intro y
  obtain ⟨x, hx⟩ := LieIdeal.mem_map_of_surjective hf y.2
  refine ⟨x, ?_⟩
  exact Subtype.ext hx

private theorem levi_isSolvable_map
    {K L L' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (f : L →ₗ⁅K⁆ L')
    (hf : Function.Surjective f) (I : LieIdeal K L)
    [LieAlgebra.IsSolvable I] : LieAlgebra.IsSolvable (I.map f) :=
  (leviMapRestrict_surjective f hf I).lieAlgebra_isSolvable

private theorem levi_radical_quotient
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] (I : LieIdeal K L)
    (hI : I ≤ LieAlgebra.radical K L) :
    (LieAlgebra.radical K L).map (leviQuotientMk I) =
      LieAlgebra.radical K (L ⧸ I) := by
  let q := leviQuotientMk I
  have hq : Function.Surjective q := leviQuotientMk_surjective I
  apply le_antisymm
  · rw [← LieIdeal.solvable_iff_le_radical]
    exact levi_isSolvable_map q hq (LieAlgebra.radical K L)
  · change LieAlgebra.radical K (L ⧸ I) ≤
      (LieAlgebra.radical K L).map q
    have hmapComap :
        ((LieAlgebra.radical K (L ⧸ I)).comap q).map q =
          LieAlgebra.radical K (L ⧸ I) := by
      rw [LieIdeal.map_comap_eq (q.isIdealMorphism_of_surjective hq)]
      rw [q.idealRange_eq_top_of_surjective hq, top_inf_eq]
    rw [← hmapComap]
    apply LieIdeal.map_mono
    rw [← LieIdeal.solvable_iff_le_radical]
    have hker : q.ker = I := leviQuotientMk_ker I
    have _ : LieAlgebra.IsSolvable q.ker := by
      rw [hker]
      exact LieAlgebra.le_solvable_ideal_solvable hI inferInstance
    exact levi_isSolvable_comap q hq (LieAlgebra.radical K (L ⧸ I))

private theorem levi_radical_quotient_radical_eq_bot
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] :
    LieAlgebra.radical K (L ⧸ LieAlgebra.radical K L) = ⊥ := by
  rw [← levi_radical_quotient (LieAlgebra.radical K L) le_rfl]
  rw [LieIdeal.map_eq_bot_iff, leviQuotientMk_ker]

private theorem levi_quotient_radical_isSemisimple
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] :
    LieAlgebra.IsSemisimple K (L ⧸ LieAlgebra.radical K L) := by
  let _ : LieAlgebra.HasTrivialRadical K (L ⧸ LieAlgebra.radical K L) :=
    ⟨levi_radical_quotient_radical_eq_bot⟩
  exact inferInstance

private theorem levi_split_central_kernel
    {K L G : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [Module.Finite K L]
    [LieRing G] [LieAlgebra K G] [Module.Finite K G]
    [LieAlgebra.IsSemisimple K G] (q : L →ₗ⁅K⁆ G)
    (hq : Function.Surjective q)
    (hcentral : ∀ x ∈ q.ker, ∀ y : L, ⁅x, y⁆ = 0) :
    ∃ S : LieSubalgebra K L, LieAlgebra.IsSemisimple K S ∧
      ((q.ker : Submodule K L) + (S : Submodule K L) = ⊤) ∧
      ((q.ker : Submodule K L) ⊓ (S : Submodule K L) = ⊥) := by
  let rangeIncl : q.range →ₗ⁅K⁆ G := q.range.incl
  have hRangeIncl : Function.Bijective rangeIncl := by
    constructor
    · intro x y h
      exact Subtype.ext h
    · intro y
      obtain ⟨x, rfl⟩ := hq y
      exact ⟨⟨q x, LieHom.mem_range_self q x⟩, rfl⟩
  let eRange : q.range ≃ₗ⁅K⁆ G := LieEquiv.ofBijective rangeIncl hRangeIncl
  let eQuot : (L ⧸ q.ker) ≃ₗ⁅K⁆ G := q.quotKerEquivRange.trans eRange
  let _ : LieAlgebra.IsKilling K (L ⧸ q.ker) :=
    LieAlgebra.isKilling_of_equiv eQuot.symm
  let _ : LieAlgebra.IsSemisimple K (L ⧸ q.ker) := inferInstance
  have hkerAction : ∀ x ∈ q.ker, ∀ y : L, ⁅x, y⁆ = 0 := hcentral
  obtain ⟨U, hU⟩ :=
    levi_factor_exists_isCompl q.ker hkerAction (q.ker : LieSubmodule K L L)
  let qU : U →ₗ⁅K⁆ G := q.comp (LieSubalgebra.incl (LieIdeal.toLieSubalgebra K L U))
  have hqUInjective : Function.Injective qU := by
    intro x y hxy
    apply Subtype.ext
    have hdiffKer : x.1 - y.1 ∈ q.ker := by
      rw [LieHom.mem_ker]
      rw [map_sub]
      change qU x - qU y = 0
      rw [hxy, sub_self]
    have hdiffU : x.1 - y.1 ∈ U := U.sub_mem x.2 y.2
    have hdiffBot : x.1 - y.1 ∈ (⊥ : LieSubmodule K L L) := by
      rw [← hU.inf_eq_bot]
      exact ⟨hdiffKer, hdiffU⟩
    have hdiff : x.1 - y.1 = 0 := by simpa using hdiffBot
    exact sub_eq_zero.mp hdiff
  have hqUSurjective : Function.Surjective qU := by
    intro y
    obtain ⟨x, hx⟩ := hq y
    have hxSup : x ∈ q.ker ⊔ U := by
      rw [hU.sup_eq_top]
      trivial
    rw [LieSubmodule.mem_sup] at hxSup
    obtain ⟨z, hz, u, hu, hzu⟩ := hxSup
    refine ⟨⟨u, hu⟩, ?_⟩
    change q u = y
    have hz0 : q z = 0 := LieHom.mem_ker.mp hz
    calc
      q u = q (z + u) := by rw [map_add, hz0, zero_add]
      _ = q x := congrArg q hzu
      _ = y := hx
  let eU : U ≃ₗ⁅K⁆ G := LieEquiv.ofBijective qU ⟨hqUInjective, hqUSurjective⟩
  let _ : LieAlgebra.IsKilling K U := LieAlgebra.isKilling_of_equiv eU.symm
  let _ : LieAlgebra.IsSemisimple K U := inferInstance
  let S := LieIdeal.toLieSubalgebra K L U
  let UtoS : U →ₗ⁅K⁆ S :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := by
        intro x y
        apply Subtype.ext
        rfl }
  have hUtoS : Function.Bijective UtoS := by
    constructor
    · intro x y h
      have h' := congrArg (fun z : S ↦ z.1) h
      change x.1 = y.1 at h'
      exact Subtype.ext h'
    · intro y
      refine ⟨⟨y.1, y.2⟩, ?_⟩
      apply Subtype.ext
      rfl
  let eUS : U ≃ₗ⁅K⁆ S := LieEquiv.ofBijective UtoS hUtoS
  let _ : LieAlgebra.IsKilling K S := LieAlgebra.isKilling_of_equiv eUS
  let _ : LieAlgebra.IsSemisimple K S := inferInstance
  refine ⟨S, inferInstance, ?_, ?_⟩
  · rw [← LieSubmodule.isCompl_toSubmodule] at hU
    exact hU.sup_eq_top
  · rw [← LieSubmodule.isCompl_toSubmodule] at hU
    exact hU.inf_eq_bot

private theorem levi_abelian_radical_map
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] :
    let R := LieAlgebra.radical K L
    let V := leviHomScalarMaps (L := L) R
    let P : LieSubmodule K L V := ⁅R, ⊤⁆
    ∃ f : V, (∀ r : R, f.1 r = r) ∧ (∀ x : L, ⁅x, f⁆ ∈ P) := by
  let R := LieAlgebra.radical K L
  let V := leviHomScalarMaps (L := L) R
  let Z := (leviHomVanishing R).comap V.incl
  let P : LieSubmodule K L V := ⁅R, ⊤⁆
  have hPZ : P ≤ Z := by
    rw [LieSubmodule.lie_le_iff]
    intro x hx f _
    exact levi_lie_mem_HomVanishing_of_mem_scalarMaps R f x
  let Wbar := Z.map (LieSubmodule.Quotient.mk' P)
  have hRaction : ∀ x ∈ R, ∀ m : V ⧸ P, ⁅x, m⁆ = 0 := by
    intro x hx m
    induction m using Submodule.Quotient.induction_on with
    | _ f =>
      change LieSubmodule.Quotient.mk' P ⁅x, f⁆ = 0
      rw [LieSubmodule.Quotient.mk_eq_zero]
      exact LieSubmodule.lie_mem_lie hx (LieSubmodule.mem_top f)
  let _ : LieAlgebra.IsSemisimple K (L ⧸ R) :=
    levi_quotient_radical_isSemisimple
  obtain ⟨C, hC⟩ := levi_factor_exists_isCompl R hRaction Wbar
  obtain ⟨Q, hQ⟩ := R.toSubmodule.exists_isCompl
  let p : L →ₗ[K] R := R.toSubmodule.projectionOnto Q hQ
  have hp (r : R) : p r = r := Submodule.projectionOnto_apply_left hQ r
  let pv : V := ⟨p, 1, fun r ↦ by rw [hp, one_smul]⟩
  let pvbar : V ⧸ P := LieSubmodule.Quotient.mk' P pv
  have hpvbar : pvbar ∈ Wbar ⊔ C := by
    rw [hC.sup_eq_top]
    trivial
  rw [LieSubmodule.mem_sup] at hpvbar
  obtain ⟨z, hz, c, hc, hzc⟩ := hpvbar
  rw [LieSubmodule.mem_map] at hz
  obtain ⟨z₀, hz₀, hz₀eq⟩ := hz
  let f : V := pv - z₀
  have hfbar : LieSubmodule.Quotient.mk' P f = c := by
    change LieSubmodule.Quotient.mk' P (pv - z₀) = c
    rw [map_sub, hz₀eq]
    change pvbar - z = c
    rw [← hzc]
    abel
  have hfApply (r : R) : f.1 r = r := by
    change (pv.1 - z₀.1) r = r
    rw [LinearMap.sub_apply, hp]
    have hz₀r : z₀.1 r = 0 := hz₀ r
    rw [hz₀r, sub_zero]
  refine ⟨f, hfApply, ?_⟩
  intro x
  have hxcC : ⁅x, c⁆ ∈ C := C.lie_mem hc
  have hxcW : ⁅x, c⁆ ∈ Wbar := by
    rw [← hfbar, ← LieModuleHom.map_lie]
    exact LieSubmodule.mem_map_of_mem
      (levi_lie_mem_HomVanishing_of_mem_scalarMaps R f x)
  have hxcBot : ⁅x, c⁆ ∈ (⊥ : LieSubmodule K L (V ⧸ P)) := by
    rw [← hC.inf_eq_bot]
    exact ⟨hxcW, hxcC⟩
  have hxcZero : ⁅x, c⁆ = 0 := by simpa using hxcBot
  rw [← LieSubmodule.Quotient.mk_eq_zero]
  rw [LieModuleHom.map_lie, hfbar, hxcZero]

private def leviTheta
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (f : leviHomScalarMaps (L := L) I) :
    I →ₗ[K] leviHomScalarMaps I where
  toFun x := ⁅(x.1 : L), f⁆
  map_add' x y := by rw [Submodule.coe_add, add_lie]
  map_smul' a x := by
    change ⁅((a • x).1 : L), f⁆ = (RingHom.id K) a • ⁅(x.1 : L), f⁆
    rw [RingHom.id_apply, SetLike.val_smul, smul_lie]

private theorem levi_lie_le_range_theta
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (hI : IsLieAbelian I)
    (f : leviHomScalarMaps (L := L) I) (hf : ∀ r : I, f.1 r = r) :
    (⁅I, (⊤ : LieSubmodule K L (leviHomScalarMaps I))⁆ :
        LieSubmodule K L (leviHomScalarMaps I)).toSubmodule ≤
      LinearMap.range (leviTheta I f) := by
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span]
  rw [Submodule.span_le]
  rintro g ⟨r, v, rfl⟩
  obtain ⟨a, ha⟩ := v.1.2
  refine ⟨a • r, ?_⟩
  apply Subtype.ext
  ext y
  change
    ((⁅((a • r).1 : L), (f.1 : L →ₗ[K] I)⁆ : L →ₗ[K] I) y : L) =
      ((⁅(r.1 : L), (v.1.1 : L →ₗ[K] I)⁆ : L →ₗ[K] I) y : L)
  rw [LieHom.lie_apply, LieHom.lie_apply]
  change
    ⁅(a • r : I).1, (f.1 y).1⁆ - (f.1 ⁅(a • r : I).1, y⁆).1 =
      ⁅r.1, (v.1.1 y).1⁆ - (v.1.1 ⁅r.1, y⁆).1
  have hry : ⁅r.1, y⁆ ∈ I := lie_mem_left K L I r.1 y r.2
  have hary : ⁅(a • r : I).1, y⁆ ∈ I :=
    lie_mem_left K L I (a • r).1 y (a • r).2
  have hrv : ⁅r.1, (v.1.1 y).1⁆ = 0 :=
    congrArg Subtype.val (hI.trivial r (v.1.1 y))
  have harf : ⁅(a • r : I).1, (f.1 y).1⁆ = 0 :=
    congrArg Subtype.val (hI.trivial (a • r) (f.1 y))
  rw [hrv, harf, zero_sub, zero_sub]
  have hv := congrArg Subtype.val (ha (⟨⁅r.1, y⁆, hry⟩ : I))
  have hfv := congrArg Subtype.val (hf (⟨⁅(a • r : I).1, y⁆, hary⟩ : I))
  rw [hv, hfv]
  simp only [SetLike.val_smul, smul_lie]

private def leviStabilizer
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (f : leviHomScalarMaps (L := L) I) :
    LieSubalgebra K L where
  carrier := {x | ⁅x, f⁆ = 0}
  zero_mem' := by
    change ⁅0, f⁆ = 0
    rw [zero_lie]
  add_mem' {x y} hx hy := by
    change ⁅x + y, f⁆ = 0
    rw [add_lie, hx, hy, add_zero]
  smul_mem' a x hx := by
    change ⁅a • x, f⁆ = 0
    rw [smul_lie, hx, smul_zero]
  lie_mem' := by
    intro x y hx hy
    change ⁅⁅x, y⁆, f⁆ = 0
    rw [lie_lie, hx, hy]
    simp

/-- Over a field of characteristic zero, if `T` is a semisimple Lie subalgebra of a Lie subalgebra
`H` of a finite-dimensional Lie algebra `L`, then its image `T.map H.incl` in `L` is semisimple. -/
private theorem levi_isSemisimple_map_incl
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] {H : LieSubalgebra K L} (T : LieSubalgebra K H)
    (hT : LieAlgebra.IsSemisimple K T) :
    LieAlgebra.IsSemisimple K (T.map H.incl) := by
  have hHincl : Function.Injective H.incl := Subtype.val_injective
  let eTS : T ≃ₗ⁅K⁆ T.map H.incl := LieSubalgebra.equivMapOfInjective H.incl T hHincl
  let _ : LieAlgebra.IsKilling K T := inferInstance
  let _ : LieAlgebra.IsKilling K (T.map H.incl) := LieAlgebra.isKilling_of_equiv eTS
  infer_instance

private theorem levi_exists_of_abelian_radical
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] (hR : IsLieAbelian (LieAlgebra.radical K L)) :
    ∃ S : LieSubalgebra K L, LieAlgebra.IsSemisimple K S ∧
      ((LieAlgebra.radical K L : Submodule K L) + (S : Submodule K L) = ⊤) ∧
      ((LieAlgebra.radical K L : Submodule K L) ⊓ (S : Submodule K L) = ⊥) := by
  let R := LieAlgebra.radical K L
  let V := leviHomScalarMaps (L := L) R
  let P : LieSubmodule K L V := ⁅R, ⊤⁆
  obtain ⟨f, hf, hfP⟩ := levi_abelian_radical_map (K := K) (L := L)
  have hPrange : P.toSubmodule ≤ LinearMap.range (leviTheta R f) :=
    levi_lie_le_range_theta R hR f hf
  let H := leviStabilizer R f
  have hRH : (R : Submodule K L) + (H : Submodule K L) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hxP : ⁅x, f⁆ ∈ P := hfP x
    obtain ⟨r, hr⟩ := hPrange hxP
    rw [Submodule.add_eq_sup, Submodule.mem_sup]
    refine ⟨r.1, r.2, x - r.1, ?_, ?_⟩
    · change ⁅x - r.1, f⁆ = 0
      rw [sub_lie]
      change ⁅r.1, f⁆ = ⁅x, f⁆ at hr
      rw [hr, sub_self]
    · abel
  let q := leviQuotientMk R
  let qH : H →ₗ⁅K⁆ L ⧸ R := q.comp H.incl
  have hqH : Function.Surjective qH := by
    intro y
    obtain ⟨x, hx⟩ := leviQuotientMk_surjective R y
    have hxTop : x ∈ (R : Submodule K L) + (H : Submodule K L) := by
      rw [hRH]
      trivial
    rw [Submodule.add_eq_sup, Submodule.mem_sup] at hxTop
    obtain ⟨r, hr, h, hh, hrh⟩ := hxTop
    refine ⟨⟨h, hh⟩, ?_⟩
    change q h = y
    have hqr : q r = 0 := by
      rw [← LieHom.mem_ker, leviQuotientMk_ker]
      exact hr
    calc
      q h = q (r + h) := by rw [map_add, hqr, zero_add]
      _ = q x := congrArg q hrh
      _ = y := hx
  have hcentral : ∀ x ∈ qH.ker, ∀ y : H, ⁅x, y⁆ = 0 := by
    intro x hx y
    have hxq : q x.1 = 0 := by
      exact LieHom.mem_ker.mp hx
    have hxR : x.1 ∈ R := by
      rw [← leviQuotientMk_ker R, LieHom.mem_ker]
      exact hxq
    have hxStab : ⁅x.1, f⁆ = 0 := x.2
    have hmap := congrArg Subtype.val hxStab
    have heval := congrArg (fun g : L →ₗ[K] R ↦ g y.1) hmap
    change ⁅x.1, f.1 y.1⁆ - f.1 ⁅x.1, y.1⁆ = 0 at heval
    have hab : ⁅(⟨x.1, hxR⟩ : R), f.1 y.1⁆ = 0 :=
      hR.trivial ⟨x.1, hxR⟩ (f.1 y.1)
    have hab' : ⁅x.1, f.1 y.1⁆ = 0 := hab
    rw [hab', zero_sub] at heval
    have hfxy : f.1 ⁅x.1, y.1⁆ = 0 := neg_eq_zero.mp heval
    have hxyR : ⁅x.1, y.1⁆ ∈ R := lie_mem_left K L R x.1 y.1 hxR
    have hfix := hf (⟨⁅x.1, y.1⁆, hxyR⟩ : R)
    apply Subtype.ext
    have hzero := congrArg Subtype.val hfxy
    have hfix' := congrArg Subtype.val hfix
    rw [hfix'] at hzero
    exact hzero
  let _ : LieAlgebra.IsSemisimple K (L ⧸ R) :=
    levi_quotient_radical_isSemisimple
  obtain ⟨T, hTsemi, hTsum, hTinf⟩ :=
    levi_split_central_kernel qH hqH hcentral
  let S := T.map H.incl
  refine ⟨S, levi_isSemisimple_map_incl T hTsemi, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    have hxTop : x ∈ (R : Submodule K L) + (H : Submodule K L) := by
      rw [hRH]
      trivial
    rw [Submodule.add_eq_sup, Submodule.mem_sup] at hxTop
    obtain ⟨r, hr, h, hh, hrh⟩ := hxTop
    have hhTop : (⟨h, hh⟩ : H) ∈
        (qH.ker : Submodule K H) + (T : Submodule K H) := by
      rw [hTsum]
      trivial
    rw [Submodule.add_eq_sup, Submodule.mem_sup] at hhTop
    obtain ⟨z, hz, t, ht, hzt⟩ := hhTop
    change x ∈ (R : Submodule K L) + (S : Submodule K L)
    rw [Submodule.add_eq_sup, Submodule.mem_sup]
    refine ⟨r + z.1, R.add_mem hr ?_, t.1, ?_, ?_⟩
    · have hzq : q z.1 = 0 := LieHom.mem_ker.mp hz
      have hzker : z.1 ∈ (leviQuotientMk R).ker := LieHom.mem_ker.mpr hzq
      change z.1 ∈ R
      rwa [leviQuotientMk_ker] at hzker
    · exact (LieSubalgebra.mem_map H.incl T t.1).mpr ⟨t, ht, rfl⟩
    · have hhval : z.1 + t.1 = h := congrArg Subtype.val hzt
      rw [← hrh, ← hhval]
      abel
  · rw [eq_bot_iff]
    intro x hx
    obtain ⟨t, ht, htval⟩ := (LieSubalgebra.mem_map H.incl T x).mp hx.2
    have htR : t.1 ∈ R := by
      change H.incl t ∈ R
      rw [htval]
      exact hx.1
    have htKer : t ∈ qH.ker := by
      rw [LieHom.mem_ker]
      change q t.1 = 0
      rw [← LieHom.mem_ker, leviQuotientMk_ker]
      exact htR
    have htBot : t ∈ (⊥ : Submodule K H) := by
      rw [← hTinf]
      exact ⟨htKer, ht⟩
    have htZero : t = 0 := by simpa using htBot
    change x = 0
    rw [← htval, htZero, map_zero]

private def leviSubalgebraComapMap
    {K L G : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing G] [LieAlgebra K G] (q : L →ₗ⁅K⁆ G) (T : LieSubalgebra K G) :
    T.comap q →ₗ⁅K⁆ T where
  toFun x := ⟨q x.1, x.2⟩
  map_add' x y := Subtype.ext (q.map_add x.1 y.1)
  map_smul' a x := Subtype.ext (q.map_smul a x.1)
  map_lie' := by
    intro x y
    apply Subtype.ext
    exact q.map_lie x.1 y.1

private theorem leviSubalgebraComapMap_surjective
    {K L G : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing G] [LieAlgebra K G] (q : L →ₗ⁅K⁆ G)
    (hq : Function.Surjective q) (T : LieSubalgebra K G) :
    Function.Surjective (leviSubalgebraComapMap q T) := by
  intro y
  obtain ⟨x, hx⟩ := hq y
  have hxT : x ∈ T.comap q := by
    change q x ∈ T
    rw [hx]
    exact y.2
  refine ⟨⟨x, hxT⟩, ?_⟩
  apply Subtype.ext
  exact hx

private def leviSubalgebraComapKerToKer
    {K L G : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing G] [LieAlgebra K G] (q : L →ₗ⁅K⁆ G) (T : LieSubalgebra K G) :
    (leviSubalgebraComapMap q T).ker →ₗ⁅K⁆ q.ker where
  toFun x := ⟨x.1.1, by
    rw [LieHom.mem_ker]
    have hx : leviSubalgebraComapMap q T x.1 = 0 := LieHom.mem_ker.mp x.2
    exact congrArg Subtype.val hx⟩
  map_add' x y := Subtype.ext rfl
  map_smul' a x := Subtype.ext rfl
  map_lie' := by
    intro x y
    apply Subtype.ext
    rfl

private theorem leviSubalgebraComapKerToKer_injective
    {K L G : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing G] [LieAlgebra K G] (q : L →ₗ⁅K⁆ G) (T : LieSubalgebra K G) :
    Function.Injective (leviSubalgebraComapKerToKer q T) := by
  intro x y h
  have hxy := congrArg (fun z : q.ker ↦ z.1) h
  change x.1.1 = y.1.1 at hxy
  exact Subtype.ext (Subtype.ext hxy)

private theorem levi_radical_comap_semisimple
    {K L G : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [Module.Finite K L]
    [LieRing G] [LieAlgebra K G] [Module.Finite K G] (q : L →ₗ⁅K⁆ G)
    (hq : Function.Surjective q) (T : LieSubalgebra K G)
    [LieAlgebra.IsSemisimple K T] [LieAlgebra.IsSolvable q.ker] :
    LieAlgebra.radical K (T.comap q) = (leviSubalgebraComapMap q T).ker := by
  let qT := leviSubalgebraComapMap q T
  have hqT : Function.Surjective qT := leviSubalgebraComapMap_surjective q hq T
  have _ : LieAlgebra.IsSolvable qT.ker :=
    (leviSubalgebraComapKerToKer_injective q T).lieAlgebra_isSolvable
  apply le_antisymm
  · rw [← LieIdeal.map_eq_bot_iff]
    have hsolv : LieAlgebra.IsSolvable ((LieAlgebra.radical K (T.comap q)).map qT) :=
      levi_isSolvable_map qT hqT (LieAlgebra.radical K (T.comap q))
    have hle : (LieAlgebra.radical K (T.comap q)).map qT ≤
        LieAlgebra.radical K T :=
      (LieIdeal.solvable_iff_le_radical (R := K) (L := T) _).mp hsolv
    simpa using hle
  · exact (LieIdeal.solvable_iff_le_radical (R := K) (L := T.comap q) _).mp inferInstance

private theorem levi_derived_radical_lt
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L]
    (hR : ¬ IsLieAbelian (LieAlgebra.radical K L)) :
    ⁅LieAlgebra.radical K L, LieAlgebra.radical K L⁆ <
      LieAlgebra.radical K L := by
  let R := LieAlgebra.radical K L
  let D : LieIdeal K L := ⁅R, R⁆
  have hRne : R ≠ ⊥ := by
    intro h
    apply hR
    rw [show LieAlgebra.radical K L = ⊥ from h]
    infer_instance
  let _ : Nontrivial R :=
    (LieSubmodule.nontrivial_iff_ne_bot K L L).mpr hRne
  have hder : LieAlgebra.derivedSeries K R 1 < ⊤ :=
    LieAlgebra.derivedSeries_lt_top_of_solvable K R
  have hDle : D ≤ R := LieSubmodule.lie_le_left R R
  refine lt_of_le_of_ne hDle ?_
  intro hEq
  change D = R at hEq
  have htop : LieAlgebra.derivedSeries K R 1 = ⊤ := by
    rw [LieIdeal.derivedSeries_eq_derivedSeriesOfIdeal_comap]
    change D.comap R.incl = ⊤
    rw [hEq]
    exact LieIdeal.comap_incl_self R
  exact hder.ne htop

private theorem levi_quotient_derived_radical_abelian
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] :
    let R := LieAlgebra.radical K L
    let D : LieIdeal K L := ⁅R, R⁆
    IsLieAbelian (LieAlgebra.radical K (L ⧸ D)) := by
  dsimp only
  let R := LieAlgebra.radical K L
  let D : LieIdeal K L := ⁅R, R⁆
  let q := leviQuotientMk D
  have hq : Function.Surjective q := leviQuotientMk_surjective D
  have hDle : D ≤ R := LieSubmodule.lie_le_left R R
  have hrad : R.map q = LieAlgebra.radical K (L ⧸ D) :=
    levi_radical_quotient D hDle
  rw [← hrad]
  refine ⟨?_⟩
  intro x y
  obtain ⟨rx, hrx⟩ := LieIdeal.mem_map_of_surjective hq x.2
  obtain ⟨ry, hry⟩ := LieIdeal.mem_map_of_surjective hq y.2
  apply Subtype.ext
  change ⁅x.1, y.1⁆ = 0
  rw [← hrx, ← hry, ← q.map_lie]
  have hbr : ⁅rx.1, ry.1⁆ ∈ D := LieSubmodule.lie_mem_lie rx.2 ry.2
  rw [← LieHom.mem_ker, leviQuotientMk_ker]
  exact hbr

private theorem levi_decomposition_aux
    (n : ℕ) {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [Module.Finite K L]
    (hDim : Module.finrank K (LieAlgebra.radical K L) < n) :
    ∃ S : LieSubalgebra K L, LieAlgebra.IsSemisimple K S ∧
      ((LieAlgebra.radical K L : Submodule K L) + (S : Submodule K L) = ⊤) ∧
      ((LieAlgebra.radical K L : Submodule K L) ⊓ (S : Submodule K L) = ⊥) := by
  induction n generalizing L with
  | zero => omega
  | succ n ih =>
    let R := LieAlgebra.radical K L
    by_cases hRabelian : IsLieAbelian R
    · exact levi_exists_of_abelian_radical hRabelian
    · let D : LieIdeal K L := ⁅R, R⁆
      let q := leviQuotientMk D
      have hq : Function.Surjective q := leviQuotientMk_surjective D
      have hDle : D ≤ R := LieSubmodule.lie_le_left R R
      have hDlt : D < R := levi_derived_radical_lt hRabelian
      have hDfin : Module.finrank K D < Module.finrank K R :=
        Submodule.finrank_lt_finrank_of_lt hDlt
      have hQabelian : IsLieAbelian (LieAlgebra.radical K (L ⧸ D)) :=
        levi_quotient_derived_radical_abelian
      obtain ⟨T, hTsemi, hTsum, hTinf⟩ :=
        levi_exists_of_abelian_radical hQabelian
      let L₁ := T.comap q
      let qT := leviSubalgebraComapMap q T
      have hqT : Function.Surjective qT :=
        leviSubalgebraComapMap_surjective q hq T
      have _ : LieAlgebra.IsSemisimple K T := hTsemi
      have _ : LieAlgebra.IsSolvable q.ker := by
        rw [leviQuotientMk_ker]
        exact LieAlgebra.le_solvable_ideal_solvable hDle inferInstance
      have hRad₁ : LieAlgebra.radical K L₁ = qT.ker :=
        levi_radical_comap_semisimple q hq T
      have hFinKer : Module.finrank K qT.ker ≤ Module.finrank K q.ker :=
        LinearMap.finrank_le_finrank_of_injective
          (leviSubalgebraComapKerToKer_injective q T)
      have hFinRad₁ : Module.finrank K (LieAlgebra.radical K L₁) < n := by
        have hRle : Module.finrank K R ≤ n := Nat.lt_succ_iff.mp hDim
        have hkerD : Module.finrank K q.ker = Module.finrank K D := by
          rw [leviQuotientMk_ker]
        rw [hRad₁]
        calc
          Module.finrank K qT.ker ≤ Module.finrank K q.ker := hFinKer
          _ = Module.finrank K D := hkerD
          _ < Module.finrank K R := hDfin
          _ ≤ n := hRle
      obtain ⟨S₁, hS₁semi, hS₁sum, hS₁inf⟩ := ih hFinRad₁
      let S := S₁.map L₁.incl
      have hRadQ : R.map q = LieAlgebra.radical K (L ⧸ D) :=
        levi_radical_quotient D hDle
      refine ⟨S, levi_isSemisimple_map_incl S₁ hS₁semi, ?_, ?_⟩
      · rw [eq_top_iff]
        intro x _
        have hxQ : q x ∈
            (LieAlgebra.radical K (L ⧸ D) : Submodule K (L ⧸ D)) +
              (T : Submodule K (L ⧸ D)) := by
          rw [hTsum]
          trivial
        rw [Submodule.add_eq_sup, Submodule.mem_sup] at hxQ
        obtain ⟨a, ha, t, ht, hat⟩ := hxQ
        have haMap : a ∈ R.map q := by
          rw [hRadQ]
          exact ha
        obtain ⟨r, hr⟩ := LieIdeal.mem_map_of_surjective hq haMap
        have hxt : q (x - r.1) = t := by
          rw [map_sub, hr]
          rw [← hat]
          abel
        let l₁ : L₁ := ⟨x - r.1, by
          change q (x - r.1) ∈ T
          rw [hxt]
          exact ht⟩
        have hl₁Top : l₁ ∈
            (LieAlgebra.radical K L₁ : Submodule K L₁) +
              (S₁ : Submodule K L₁) := by
          rw [hS₁sum]
          trivial
        rw [Submodule.add_eq_sup, Submodule.mem_sup] at hl₁Top
        obtain ⟨z, hz, s, hs, hzs⟩ := hl₁Top
        have hzKer : z ∈ qT.ker := by
          rw [← hRad₁]
          exact hz
        have hzR : z.1 ∈ R := by
          have hzqT := LieHom.mem_ker.mp hzKer
          have hzq := congrArg Subtype.val hzqT
          change q z.1 = 0 at hzq
          have hzD : z.1 ∈ D := by
            rw [← leviQuotientMk_ker D, LieHom.mem_ker]
            exact hzq
          exact hDle hzD
        change x ∈ (R : Submodule K L) + (S : Submodule K L)
        rw [Submodule.add_eq_sup, Submodule.mem_sup]
        refine ⟨r.1 + z.1, R.add_mem r.2 hzR, s.1, ?_, ?_⟩
        · exact (LieSubalgebra.mem_map L₁.incl S₁ s.1).mpr ⟨s, hs, rfl⟩
        · have hl₁val : z.1 + s.1 = x - r.1 := congrArg Subtype.val hzs
          calc
            r.1 + z.1 + s.1 = r.1 + (z.1 + s.1) := by abel
            _ = r.1 + (x - r.1) := by rw [hl₁val]
            _ = x := by abel
      · rw [eq_bot_iff]
        intro x hx
        obtain ⟨s, hs, hsx⟩ := (LieSubalgebra.mem_map L₁.incl S₁ x).mp hx.2
        have hsR : s.1 ∈ R := by
          have hsval : s.1 = x := hsx
          rw [hsval]
          exact hx.1
        have hqsR : q s.1 ∈ LieAlgebra.radical K (L ⧸ D) := by
          rw [← hRadQ]
          exact LieIdeal.mem_map hsR
        have hqsT : q s.1 ∈ T := s.2
        have hqsBot : q s.1 ∈ (⊥ : Submodule K (L ⧸ D)) := by
          rw [← hTinf]
          exact ⟨hqsR, hqsT⟩
        have hqsZero : q s.1 = 0 := by simpa using hqsBot
        have hsKer : s ∈ qT.ker := by
          rw [LieHom.mem_ker]
          apply Subtype.ext
          exact hqsZero
        have hsRad : s ∈ LieAlgebra.radical K L₁ := by
          rw [hRad₁]
          exact hsKer
        have hsBot : s ∈ (⊥ : Submodule K L₁) := by
          rw [← hS₁inf]
          exact ⟨hsRad, hs⟩
        have hsZero : s = 0 := by simpa using hsBot
        change x = 0
        rw [← hsx, hsZero, map_zero]

/--
**Levi decomposition.** Let $L$ be a finite-dimensional Lie algebra over a field $K$ of
characteristic zero, and let $\operatorname{rad}(L)$ be its radical, the largest solvable ideal
of $L$. Then there is a semisimple Lie subalgebra $S$ of $L$ (a Levi factor) such that
$L = \operatorname{rad}(L) \oplus S$ as $K$-vector spaces, that is,
$\operatorname{rad}(L) + S = L$ and $\operatorname{rad}(L) \cap S = 0$.

Proves `Wanted` entry `levi_decomposition`.

Proof: Weyl's complete reducibility theorem is proved with the trace-form Casimir operator. The
Levi factor is then constructed for an abelian radical and the general case follows by induction
through the derived ideal of the radical.

Source: E. E. Levi, Atti Accad. Sci.
Torino 1905 and A. I. Malcev, Izv. Akad. Nauk SSSR 1945; Bourbaki, Lie I; Lean states K-module
direct sum form over char-zero fields.
-/
theorem levi_decomposition
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] :
    ∃ (S : LieSubalgebra K L), LieAlgebra.IsSemisimple K S ∧
      (↑(LieAlgebra.radical K L) + (S : Submodule K L) = (⊤ : Submodule K L)) ∧
      (↑(LieAlgebra.radical K L) ⊓ (S : Submodule K L) = (⊥ : Submodule K L)) := by
  exact levi_decomposition_aux
    (Module.finrank K (LieAlgebra.radical K L) + 1) (Nat.lt_succ_self _)

end MathlibExt.Algebra.Lie.LandmarkWanted

-- Source: https://github.com/facebookresearch/atlas-lean/blob/6e37b8fc3ffc9330ca9d955e7108d166171c3ef9/MathlibExt/Algebra/Lie/Ado.lean
-- Adapted to Mathlib v4.33.1 from Atlas Lean (Copyright (c) Meta Platforms, Inc. and affiliates.
-- All rights reserved. Licensed under Apache 2.0 as described in the upstream LICENSE).
namespace MathlibExt.Algebra.Lie.LandmarkWanted

private theorem ado_transport_fin
    {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (ρ : L →ₗ⁅K⁆ Module.End K V) (hρ : Function.Injective ρ) :
    ∃ (n : ℕ) (ρ' : L →ₗ⁅K⁆ Module.End K (Fin n → K)),
      Function.Injective ρ' := by
  let _ : Module.Free K V := Module.Free.of_divisionRing K V
  let e := (Module.finBasis K V).equivFun
  refine ⟨Module.finrank K V, e.lieConj.comp ρ, ?_⟩
  exact e.lieConj.injective.comp hρ

private def adoDirectSum
    {K L V W : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ : L →ₗ⁅K⁆ Module.End K V) (σ : L →ₗ⁅K⁆ Module.End K W) :
    L →ₗ⁅K⁆ Module.End K (V × W) :=
  (LinearMap.prodMapAlgHom K V W).toLieHom.comp (ρ.prod σ)

private theorem adoDirectSum_eq_zero_iff
    {K L V W : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ : L →ₗ⁅K⁆ Module.End K V) (σ : L →ₗ⁅K⁆ Module.End K W) (x : L) :
    adoDirectSum ρ σ x = 0 ↔ ρ x = 0 ∧ σ x = 0 := by
  constructor
  · intro h
    constructor
    · ext v
      exact congrArg Prod.fst (LinearMap.congr_fun h (v, 0))
    · ext w
      exact congrArg Prod.snd (LinearMap.congr_fun h (0, w))
  · rintro ⟨hρ, hσ⟩
    change (ρ x).prodMap (σ x) = 0
    rw [hρ, hσ]
    exact LinearMap.prodMap_zero

private def adoAbelianShearLinear
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] :
    L →ₗ[K] Module.End K (L × K) where
  toFun x :=
    { toFun := fun p => (p.2 • x, 0)
      map_add' := by
        intro p q
        ext <;> simp [add_smul]
      map_smul' := by
        intro c p
        ext <;> simp [mul_smul] }
  map_add' x y := by
    ext p <;> simp [smul_add]
  map_smul' c x := by
    ext p <;> simp [smul_smul, mul_comm]

private def adoAbelianShear
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [IsLieAbelian L] :
    L →ₗ⁅K⁆ Module.End K (L × K) where
  toLinearMap := adoAbelianShearLinear
  map_lie' := by
    intro x y
    rw [trivial_lie_zero L L]
    ext p <;> simp [adoAbelianShearLinear, Module.End.lie_apply]

private theorem adoAbelianShear_injective
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [IsLieAbelian L] :
    Function.Injective (adoAbelianShear (K := K) (L := L)) := by
  intro x y h
  have hxy := LinearMap.congr_fun h (0, 1)
  simpa [adoAbelianShear, adoAbelianShearLinear] using congrArg Prod.fst hxy

private theorem adoAbelianShear_mul_eq_zero
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [IsLieAbelian L]
    (x y : L) :
    adoAbelianShear (K := K) x * adoAbelianShear (K := K) y = 0 := by
  ext p <;> simp [adoAbelianShear, adoAbelianShearLinear, Module.End.mul_apply]

private theorem ado_faithful_of_faithful_on_center
    {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V]
    (ρ : L →ₗ⁅K⁆ Module.End K V)
    (hρ : ∀ x : L, x ∈ LieAlgebra.center K L → ρ x = 0 → x = 0) :
    Function.Injective (adoDirectSum ρ (LieModule.toEnd K L L)) := by
  intro x y hxy
  have hzero : adoDirectSum ρ (LieModule.toEnd K L L) (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  obtain ⟨hρzero, hadzero⟩ :=
    (adoDirectSum_eq_zero_iff ρ (LieModule.toEnd K L L) (x - y)).mp hzero
  have hcenter : x - y ∈ LieAlgebra.center K L := by
    rw [← LieAlgebra.self_module_ker_eq_center K L]
    rw [LieModule.mem_ker]
    intro z
    have hz := LinearMap.congr_fun hadzero z
    simpa only [LieModule.toEnd_apply_apply, LinearMap.zero_apply] using hz
  exact sub_eq_zero.mp (hρ (x - y) hcenter hρzero)

private def adoLieDerivationToSquareZero
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L L) :
    L →ₗ⁅K⁆ TrivSqZeroExt (UniversalEnvelopingAlgebra K L)
      (UniversalEnvelopingAlgebra K L) where
  toLinearMap := (UniversalEnvelopingAlgebra.ι K).toLinearMap.prod
    ((UniversalEnvelopingAlgebra.ι K).toLinearMap.comp D.toLinearMap)
  map_lie' := by
    intro x y
    apply TrivSqZeroExt.ext
    · exact LieHom.map_lie (UniversalEnvelopingAlgebra.ι K) x y
    · change UniversalEnvelopingAlgebra.ι K (D ⁅x, y⁆) =
        (UniversalEnvelopingAlgebra.ι K x * UniversalEnvelopingAlgebra.ι K (D y) +
          UniversalEnvelopingAlgebra.ι K (D x) * UniversalEnvelopingAlgebra.ι K y) -
        (UniversalEnvelopingAlgebra.ι K y * UniversalEnvelopingAlgebra.ι K (D x) +
          UniversalEnvelopingAlgebra.ι K (D y) * UniversalEnvelopingAlgebra.ι K x)
      rw [D.apply_lie_eq_add, map_add, LieHom.map_lie, LieHom.map_lie]
      simp only [Ring.lie_def]
      noncomm_ring

private def adoUniversalLift
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L L) :
    UniversalEnvelopingAlgebra K L →ₐ[K]
      TrivSqZeroExt (UniversalEnvelopingAlgebra K L)
        (UniversalEnvelopingAlgebra K L) :=
  UniversalEnvelopingAlgebra.lift K (adoLieDerivationToSquareZero D)

private theorem adoUniversalLift_fst
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L L) (u : UniversalEnvelopingAlgebra K L) :
    (adoUniversalLift D u).fst = u := by
  let f := (TrivSqZeroExt.fstHom K (UniversalEnvelopingAlgebra K L)
    (UniversalEnvelopingAlgebra K L)).comp (adoUniversalLift D)
  have hf : f = AlgHom.id K (UniversalEnvelopingAlgebra K L) := by
    apply UniversalEnvelopingAlgebra.hom_ext K
    ext x
    change (adoUniversalLift D (UniversalEnvelopingAlgebra.ι K x)).fst =
      UniversalEnvelopingAlgebra.ι K x
    rw [adoUniversalLift, UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  exact DFunLike.congr_fun hf u

private def adoExtendDerivation
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L L) :
    UniversalEnvelopingAlgebra K L →ₗ[K] UniversalEnvelopingAlgebra K L :=
  (LinearMap.snd K (UniversalEnvelopingAlgebra K L)
    (UniversalEnvelopingAlgebra K L)).comp (adoUniversalLift D).toLinearMap

private theorem adoExtendDerivation_ι
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L L) (x : L) :
    adoExtendDerivation D (UniversalEnvelopingAlgebra.ι K x) =
      UniversalEnvelopingAlgebra.ι K (D x) := by
  change (adoUniversalLift D (UniversalEnvelopingAlgebra.ι K x)).snd = _
  rw [adoUniversalLift, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

private theorem adoExtendDerivation_mul
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L L) (u v : UniversalEnvelopingAlgebra K L) :
    adoExtendDerivation D (u * v) =
      u * adoExtendDerivation D v + adoExtendDerivation D u * v := by
  change (adoUniversalLift D (u * v)).snd = _
  rw [map_mul, TrivSqZeroExt.snd_mul, adoUniversalLift_fst,
    adoUniversalLift_fst]
  rfl

private def adoDerivationToSquareZero
    {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (d : A →ₗ[K] A) (hd : ∀ u v, d (u * v) = u * d v + d u * v) :
    A →ₐ[K] TrivSqZeroExt A A := by
  have hd1 : d 1 = 0 := by
    have h := hd 1 1
    simp only [one_mul, mul_one] at h
    have h' := congrArg (fun z => z - d 1) h
    simpa using h'.symm
  exact
    { toFun := fun u => (u, d u)
      map_one' := by
        apply TrivSqZeroExt.ext
        · rfl
        · exact hd1
      map_mul' := by
        intro u v
        apply TrivSqZeroExt.ext
        · rfl
        · exact hd u v
      map_zero' := by
        apply TrivSqZeroExt.ext <;> simp
      map_add' := by
        intro u v
        apply TrivSqZeroExt.ext
        · rfl
        · exact d.map_add u v
      commutes' := by
        intro c
        rw [TrivSqZeroExt.algebraMap_eq_inl']
        apply TrivSqZeroExt.ext
        · rfl
        · simpa [Algebra.smul_def, hd1] using d.map_smul c 1 }

private theorem ado_derivation_ext
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (d e : UniversalEnvelopingAlgebra K L →ₗ[K] UniversalEnvelopingAlgebra K L)
    (hd : ∀ u v, d (u * v) = u * d v + d u * v)
    (he : ∀ u v, e (u * v) = u * e v + e u * v)
    (hι : ∀ x, d (UniversalEnvelopingAlgebra.ι K x) =
      e (UniversalEnvelopingAlgebra.ι K x)) : d = e := by
  let fd := adoDerivationToSquareZero d hd
  let fe := adoDerivationToSquareZero e he
  have hfe : fd = fe := by
    apply UniversalEnvelopingAlgebra.hom_ext K
    ext x
    · rfl
    · exact hι x
  apply LinearMap.ext
  intro u
  exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hfe u)

private theorem adoExtendDerivation_add
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (D E : LieDerivation K L L) :
    adoExtendDerivation (D + E) = adoExtendDerivation D + adoExtendDerivation E := by
  apply ado_derivation_ext
  · exact adoExtendDerivation_mul (D + E)
  · intro u v
    simp only [LinearMap.add_apply, adoExtendDerivation_mul]
    noncomm_ring
  · intro x
    change adoExtendDerivation (D + E) (UniversalEnvelopingAlgebra.ι K x) =
      adoExtendDerivation D (UniversalEnvelopingAlgebra.ι K x) +
        adoExtendDerivation E (UniversalEnvelopingAlgebra.ι K x)
    rw [adoExtendDerivation_ι, adoExtendDerivation_ι, adoExtendDerivation_ι]
    simp

private theorem adoExtendDerivation_smul
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (c : K) (D : LieDerivation K L L) :
    adoExtendDerivation (c • D) = c • adoExtendDerivation D := by
  apply ado_derivation_ext
  · exact adoExtendDerivation_mul (c • D)
  · intro u v
    simp only [LinearMap.smul_apply, adoExtendDerivation_mul, smul_add,
      mul_smul_comm, smul_mul_assoc]
  · intro x
    change adoExtendDerivation (c • D) (UniversalEnvelopingAlgebra.ι K x) =
      c • adoExtendDerivation D (UniversalEnvelopingAlgebra.ι K x)
    rw [adoExtendDerivation_ι, adoExtendDerivation_ι]
    simp

private theorem adoExtendDerivation_lie
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (D E : LieDerivation K L L) :
    adoExtendDerivation ⁅D, E⁆ = ⁅adoExtendDerivation D, adoExtendDerivation E⁆ := by
  apply ado_derivation_ext
  · exact adoExtendDerivation_mul ⁅D, E⁆
  · intro u v
    change adoExtendDerivation D (adoExtendDerivation E (u * v)) -
        adoExtendDerivation E (adoExtendDerivation D (u * v)) =
      u * (adoExtendDerivation D (adoExtendDerivation E v) -
        adoExtendDerivation E (adoExtendDerivation D v)) +
      (adoExtendDerivation D (adoExtendDerivation E u) -
        adoExtendDerivation E (adoExtendDerivation D u)) * v
    simp only [adoExtendDerivation_mul, map_add]
    noncomm_ring
  · intro x
    change adoExtendDerivation ⁅D, E⁆ (UniversalEnvelopingAlgebra.ι K x) =
      adoExtendDerivation D
          (adoExtendDerivation E (UniversalEnvelopingAlgebra.ι K x)) -
        adoExtendDerivation E
          (adoExtendDerivation D (UniversalEnvelopingAlgebra.ι K x))
    rw [adoExtendDerivation_ι, adoExtendDerivation_ι, adoExtendDerivation_ι,
      adoExtendDerivation_ι, adoExtendDerivation_ι, LieDerivation.lie_apply, map_sub]

private def adoExtendDerivationHom
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] :
    LieDerivation K L L →ₗ⁅K⁆
      Module.End K (UniversalEnvelopingAlgebra K L) where
  toLinearMap :=
    { toFun := adoExtendDerivation
      map_add' := adoExtendDerivation_add
      map_smul' := adoExtendDerivation_smul }
  map_lie' := fun {D E} => adoExtendDerivation_lie D E

private def adoIdealAd
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) : L →ₗ⁅K⁆ LieDerivation K I I where
  toLinearMap :=
    { toFun := fun x =>
        { toLinearMap := LieModule.toEnd K L I x
          leibniz' := by
            intro y z
            apply Subtype.ext
            change ⁅x, ⁅y.1, z.1⁆⁆ = ⁅y.1, ⁅x, z.1⁆⁆ - ⁅z.1, ⁅x, y.1⁆⁆
            rw [sub_eq_add_neg, ← lie_skew z.1 ⁅x, y.1⁆, lie_lie x y.1 z.1]
            abel }
      map_add' := by
        intro x y
        ext z
        simp
      map_smul' := by
        intro c x
        ext z
        simp }
  map_lie' := by
    intro x y
    ext z
    exact lie_lie x y z.1

private def adoLeftRegularLie
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] :
    L →ₗ⁅K⁆ Module.End K (UniversalEnvelopingAlgebra K L) :=
  (Algebra.lmul K (UniversalEnvelopingAlgebra K L)).toLieHom.comp
    (UniversalEnvelopingAlgebra.ι K)

private def adoSemidirectRepresentation
    {K I H : Type*} [Field K] [LieRing I] [LieAlgebra K I]
    [LieRing H] [LieAlgebra K H] (ψ : H →ₗ⁅K⁆ LieDerivation K I I) :
    (I ⋊⁅ψ⁆ H) →ₗ⁅K⁆ Module.End K (UniversalEnvelopingAlgebra K I) where
  toLinearMap :=
    (adoLeftRegularLie (K := K) (L := I)).toLinearMap.comp
        (LieAlgebra.SemiDirectSum.projl ψ) +
      ((adoExtendDerivationHom (K := K) (L := I)).comp ψ).toLinearMap.comp
        (LieAlgebra.SemiDirectSum.projr ψ).toLinearMap
  map_lie' := by
    intro x y
    ext u
    change
      UniversalEnvelopingAlgebra.ι K
            (⁅x.left, y.left⁆ + ψ x.right y.left - ψ y.right x.left) * u +
          adoExtendDerivation (ψ ⁅x.right, y.right⁆) u =
        (UniversalEnvelopingAlgebra.ι K x.left *
              (UniversalEnvelopingAlgebra.ι K y.left * u +
                adoExtendDerivation (ψ y.right) u) +
            adoExtendDerivation (ψ x.right)
              (UniversalEnvelopingAlgebra.ι K y.left * u +
                adoExtendDerivation (ψ y.right) u)) -
          (UniversalEnvelopingAlgebra.ι K y.left *
              (UniversalEnvelopingAlgebra.ι K x.left * u +
                adoExtendDerivation (ψ x.right) u) +
            adoExtendDerivation (ψ y.right)
              (UniversalEnvelopingAlgebra.ι K x.left * u +
                adoExtendDerivation (ψ x.right) u))
    rw [LieHom.map_lie ψ]
    have hlie := LinearMap.congr_fun
      (adoExtendDerivation_lie (ψ x.right) (ψ y.right)) u
    change adoExtendDerivation ⁅ψ x.right, ψ y.right⁆ u =
      adoExtendDerivation (ψ x.right) (adoExtendDerivation (ψ y.right) u) -
        adoExtendDerivation (ψ y.right) (adoExtendDerivation (ψ x.right) u) at hlie
    rw [hlie]
    simp only [map_add, map_sub, LieHom.map_lie, adoExtendDerivation_mul,
      adoExtendDerivation_ι, Ring.lie_def]
    noncomm_ring

private abbrev adoUEA
    (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L] :=
  UniversalEnvelopingAlgebra K L

private noncomputable def adoWord
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    {d : ℕ} (b : Module.Basis (Fin d) K L) (w : List (Fin d)) : adoUEA K L :=
  (w.map fun i => UniversalEnvelopingAlgebra.ι K (b i)).prod

@[simp] private theorem adoWord_nil
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    {d : ℕ} (b : Module.Basis (Fin d) K L) : adoWord b [] = 1 := rfl

@[simp] private theorem adoWord_cons
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    {d : ℕ} (b : Module.Basis (Fin d) K L) (i : Fin d) (w : List (Fin d)) :
    adoWord b (i :: w) = UniversalEnvelopingAlgebra.ι K (b i) * adoWord b w := rfl

private theorem adoWord_append
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    {d : ℕ} (b : Module.Basis (Fin d) K L) (u v : List (Fin d)) :
    adoWord b (u ++ v) = adoWord b u * adoWord b v := by
  simp [adoWord, List.map_append]

private def adoWordsLt
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    {d : ℕ} (b : Module.Basis (Fin d) K L) (n : ℕ) : Set (adoUEA K L) :=
  {u | ∃ w : List (Fin d), w.length < n ∧ adoWord b w = u}

private theorem adoWord_mem_wordsLt
    {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    {d : ℕ} (b : Module.Basis (Fin d) K L) {w : List (Fin d)} {n : ℕ}
    (hw : w.length < n) : adoWord b w ∈ adoWordsLt b n :=
  ⟨w, hw, rfl⟩

private theorem adoMul_word_mem_span_wordsLt
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {d : ℕ} (b : Module.Basis (Fin d) K L) {u : adoUEA K L} {n : ℕ}
    (hu : u ∈ Submodule.span K (adoWordsLt b n)) (v : List (Fin d)) :
    u * adoWord b v ∈ Submodule.span K (adoWordsLt b (n + v.length)) := by
  refine Submodule.span_induction (p := fun u _ =>
      u * adoWord b v ∈ Submodule.span K (adoWordsLt b (n + v.length))) ?_ ?_ ?_ ?_ hu
  · intro u hu
    obtain ⟨w, hw, rfl⟩ := hu
    rw [← adoWord_append]
    apply Submodule.subset_span
    exact adoWord_mem_wordsLt b (by simp; omega)
  · simp
  · intro x y _ _ hx hy
    simpa [add_mul] using Submodule.add_mem _ hx hy
  · intro c x _ hx
    simpa [Algebra.smul_mul_assoc] using Submodule.smul_mem
      (Submodule.span K (adoWordsLt b (n + v.length))) c hx

private theorem adoWord_mul_mem_span_wordsLt
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {d : ℕ} (b : Module.Basis (Fin d) K L) (v : List (Fin d))
    {u : adoUEA K L} {n : ℕ} (hu : u ∈ Submodule.span K (adoWordsLt b n)) :
    adoWord b v * u ∈ Submodule.span K (adoWordsLt b (v.length + n)) := by
  refine Submodule.span_induction (p := fun u _ =>
      adoWord b v * u ∈ Submodule.span K (adoWordsLt b (v.length + n))) ?_ ?_ ?_ ?_ hu
  · intro u hu
    obtain ⟨w, hw, rfl⟩ := hu
    rw [← adoWord_append]
    apply Submodule.subset_span
    exact adoWord_mem_wordsLt b (by simp; omega)
  · simp
  · intro x y _ _ hx hy
    simpa [mul_add] using Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [Algebra.mul_smul_comm]
    exact Submodule.smul_mem _ c hx

private theorem adoIota_mem_span_wordsLt
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {d : ℕ} (b : Module.Basis (Fin d) K L) (x : L) :
    UniversalEnvelopingAlgebra.ι K x ∈ Submodule.span K (adoWordsLt b 2) := by
  rw [← b.sum_repr x]
  simp only [map_sum, map_smul]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  apply Submodule.subset_span
  simpa [adoWord] using adoWord_mem_wordsLt b (w := [i]) (n := 2) (by simp)

private theorem adoWord_sub_word_mem_span_wordsLt_of_perm
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {d : ℕ} (b : Module.Basis (Fin d) K L) {u v : List (Fin d)} (h : u.Perm v) :
    adoWord b u - adoWord b v ∈ Submodule.span K (adoWordsLt b u.length) := by
  induction h with
  | nil => simp
  | cons i h ih =>
      rw [adoWord_cons, adoWord_cons, ← mul_sub]
      have hm := adoWord_mul_mem_span_wordsLt b [i] ih
      simpa [Nat.add_comm] using hm
  | swap i j w =>
      simp only [adoWord_cons]
      rw [← mul_assoc, ← mul_assoc, ← sub_mul]
      have hrel :
          UniversalEnvelopingAlgebra.ι K (b j) * UniversalEnvelopingAlgebra.ι K (b i) -
              UniversalEnvelopingAlgebra.ι K (b i) * UniversalEnvelopingAlgebra.ι K (b j) =
            UniversalEnvelopingAlgebra.ι K ⁅b j, b i⁆ := by
        simpa only [Ring.lie_def] using
          (LieHom.map_lie (UniversalEnvelopingAlgebra.ι K) (b j) (b i)).symm
      rw [hrel]
      have hi := adoIota_mem_span_wordsLt b ⁅b j, b i⁆
      have hm := adoMul_word_mem_span_wordsLt b hi w
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hm
  | trans h₁ h₂ ih₁ ih₂ =>
      have hsum := Submodule.add_mem _ ih₁ (by simpa [h₁.length_eq] using ih₂)
      rw [sub_add_sub_cancel] at hsum
      exact hsum

private theorem adoExists_replicate_perm {d B : ℕ} [NeZero d] (w : List (Fin d))
    (h : d * B ≤ w.length) :
    ∃ i : Fin d, ∃ rest, w.Perm (List.replicate B i ++ rest) := by
  let v : List.Vector (Fin d) w.length := ⟨w, rfl⟩
  obtain ⟨i, hi⟩ := Fintype.exists_le_card_fiber_of_mul_le_card
    (fun j : Fin w.length => v.get j) (by simpa using h)
  have hicount : B ≤ w.count i := by
    rw [Fin.card_filter_univ_eq_vector_get_eq_count i v] at hi
    simpa [v] using hi
  have hsub : (List.replicate B i).Sublist w :=
    List.replicate_sublist_iff.mpr hicount
  obtain ⟨rest, hperm⟩ := hsub.exists_perm_append
  exact ⟨i, rest, hperm⟩

private def adoModWords
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {d : ℕ} (Q : Ideal (adoUEA K L)) (b : Module.Basis (Fin d) K L) (n : ℕ) :
    Submodule K (adoUEA K L) :=
  (Q : Submodule (adoUEA K L) (adoUEA K L)).restrictScalars K ⊔
    Submodule.span K (adoWordsLt b n)

private theorem adoModWords_mul_word
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {d : ℕ} (Q : Ideal (adoUEA K L)) [Q.IsTwoSided]
    (b : Module.Basis (Fin d) K L) {u : adoUEA K L} {n : ℕ}
    (hu : u ∈ adoModWords Q b n) (v : List (Fin d)) :
    u * adoWord b v ∈ adoModWords Q b (n + v.length) := by
  obtain ⟨q, hq, s, hs, rfl⟩ := Submodule.mem_sup.mp hu
  rw [add_mul]
  apply Submodule.add_mem
  · apply Submodule.mem_sup_left
    exact Q.mul_mem_right _ hq
  · apply Submodule.mem_sup_right
    exact adoMul_word_mem_span_wordsLt b hs v

private theorem adoLong_word_mem_modWords
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {d B : ℕ} [NeZero d] (Q : Ideal (adoUEA K L)) [Q.IsTwoSided]
    (b : Module.Basis (Fin d) K L)
    (hpow : ∀ i : Fin d,
      (UniversalEnvelopingAlgebra.ι K (b i)) ^ B ∈ adoModWords Q b B)
    (w : List (Fin d)) (hw : d * B ≤ w.length) :
    adoWord b w ∈ adoModWords Q b w.length := by
  obtain ⟨i, rest, hperm⟩ := adoExists_replicate_perm w hw
  let block := List.replicate B i ++ rest
  have hlen : block.length = w.length := hperm.length_eq.symm
  have hdiff : adoWord b w - adoWord b block ∈ adoModWords Q b w.length := by
    apply Submodule.mem_sup_right
    exact adoWord_sub_word_mem_span_wordsLt_of_perm b hperm
  have hblock : adoWord b block ∈ adoModWords Q b w.length := by
    have hm := adoModWords_mul_word Q b (hpow i) rest
    have hword : adoWord b block =
        (UniversalEnvelopingAlgebra.ι K (b i)) ^ B * adoWord b rest := by
      simp [block, adoWord]
    rw [hword]
    have hsum : B + rest.length = w.length := by simpa [block] using hlen
    rw [hsum] at hm
    exact hm
  have heq : adoWord b w = (adoWord b w - adoWord b block) + adoWord b block := by abel
  rw [heq]
  exact Submodule.add_mem _ hdiff hblock

private theorem adoWord_mem_bounded_modWords
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {d B : ℕ} [NeZero d] (Q : Ideal (adoUEA K L)) [Q.IsTwoSided]
    (b : Module.Basis (Fin d) K L)
    (hpow : ∀ i : Fin d,
      (UniversalEnvelopingAlgebra.ι K (b i)) ^ B ∈ adoModWords Q b B)
    (w : List (Fin d)) : adoWord b w ∈ adoModWords Q b (d * B) := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
      by_cases hw : w.length < d * B
      · apply Submodule.mem_sup_right
        exact Submodule.subset_span (adoWord_mem_wordsLt b hw)
      · have hlong := adoLong_word_mem_modWords Q b hpow w (Nat.le_of_not_gt hw)
        obtain ⟨q, hq, s, hs, hqs⟩ := Submodule.mem_sup.mp hlong
        rw [← hqs]
        apply Submodule.add_mem
        · exact Submodule.mem_sup_left hq
        · refine Submodule.span_induction (p := fun s _ => s ∈ adoModWords Q b (d * B))
            ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _)
            (fun c _ _ h => Submodule.smul_mem _ c h) hs
          rintro u ⟨v, hv, rfl⟩
          exact ih v.length (by simpa [hlen] using hv) v rfl

private noncomputable def adoAllWords
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {d : ℕ} (b : Module.Basis (Fin d) K L) : Set (adoUEA K L) :=
  Set.range (adoWord b)

private theorem adoWord_mem_span_allWords
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {d : ℕ} (b : Module.Basis (Fin d) K L) (w : List (Fin d)) :
    adoWord b w ∈ Submodule.span K (adoAllWords b) :=
  Submodule.subset_span ⟨w, rfl⟩

private theorem adoSpan_allWords_mul
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {d : ℕ} (b : Module.Basis (Fin d) K L) {u v : adoUEA K L}
    (hu : u ∈ Submodule.span K (adoAllWords b))
    (hv : v ∈ Submodule.span K (adoAllWords b)) :
    u * v ∈ Submodule.span K (adoAllWords b) := by
  refine Submodule.span_induction (p := fun u _ =>
      u * v ∈ Submodule.span K (adoAllWords b)) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨w, rfl⟩
    refine Submodule.span_induction (p := fun v _ =>
        adoWord b w * v ∈ Submodule.span K (adoAllWords b)) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨z, rfl⟩
      rw [← adoWord_append]
      exact adoWord_mem_span_allWords b (w ++ z)
    · simp
    · intro x y _ _ hx hy
      simpa [mul_add] using Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [Algebra.mul_smul_comm]
      exact Submodule.smul_mem _ c hx
  · simp
  · intro x y _ _ hx hy
    simpa [add_mul] using Submodule.add_mem _ hx hy
  · intro c x _ hx
    simpa [Algebra.smul_mul_assoc] using Submodule.smul_mem
      (Submodule.span K (adoAllWords b)) c hx

private theorem adoIota_mem_span_allWords
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {d : ℕ} (b : Module.Basis (Fin d) K L) (x : L) :
    UniversalEnvelopingAlgebra.ι K x ∈ Submodule.span K (adoAllWords b) := by
  rw [← b.sum_repr x]
  simp only [map_sum, map_smul]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  simpa [adoWord] using adoWord_mem_span_allWords b [i]

private theorem adoUEA_mem_span_allWords
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {d : ℕ} (b : Module.Basis (Fin d) K L) (u : adoUEA K L) :
    u ∈ Submodule.span K (adoAllWords b) := by
  obtain ⟨t, ht⟩ := RingCon.mkₐ_surjective (α := K)
    (UniversalEnvelopingAlgebra.ringCon K L) u
  subst u
  change UniversalEnvelopingAlgebra.mkAlgHom K L t ∈ Submodule.span K (adoAllWords b)
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
      change algebraMap K (adoUEA K L) r ∈ Submodule.span K (adoAllWords b)
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (by simpa using adoWord_mem_span_allWords b [])
  | ι x => exact adoIota_mem_span_allWords b x
  | mul x y hx hy => exact adoSpan_allWords_mul b hx hy
  | add x y hx hy => exact Submodule.add_mem _ hx hy

private theorem adoUEA_mem_bounded_modWords
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {d B : ℕ} [NeZero d] (Q : Ideal (adoUEA K L)) [Q.IsTwoSided]
    (b : Module.Basis (Fin d) K L)
    (hpow : ∀ i : Fin d,
      (UniversalEnvelopingAlgebra.ι K (b i)) ^ B ∈ adoModWords Q b B)
    (u : adoUEA K L) : u ∈ adoModWords Q b (d * B) := by
  refine Submodule.span_induction (p := fun u _ => u ∈ adoModWords Q b (d * B))
    ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _)
    (fun c _ _ h => Submodule.smul_mem _ c h) (adoUEA_mem_span_allWords b u)
  rintro _ ⟨w, rfl⟩
  exact adoWord_mem_bounded_modWords Q b hpow w

private theorem adoWordsLt_finite
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {d : ℕ} (b : Module.Basis (Fin d) K L) (n : ℕ) :
    (adoWordsLt b n).Finite := by
  have h := (List.finite_length_lt (Fin d) n).image (adoWord b)
  apply h.subset
  rintro u ⟨w, hw, rfl⟩
  exact ⟨w, hw, rfl⟩

private theorem adoQuotient_finite_of_power_relations
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {d B : ℕ} (Q : Ideal (adoUEA K L)) [Q.IsTwoSided]
    (b : Module.Basis (Fin d) K L)
    (hpow : ∀ i : Fin d,
      (UniversalEnvelopingAlgebra.ι K (b i)) ^ B ∈ adoModWords Q b B) :
    Module.Finite K (adoUEA K L ⧸
      (Q : Submodule (adoUEA K L) (adoUEA K L)).restrictScalars K) := by
  let qK := (Q : Submodule (adoUEA K L) (adoUEA K L)).restrictScalars K
  by_cases hd : d = 0
  · subst d
    have hall : adoAllWords b = {1} := by
      ext u
      constructor
      · rintro ⟨w, rfl⟩
        have hw : w = [] := Subsingleton.elim w []
        subst w
        simp
      · rintro (rfl)
        exact ⟨[], by simp⟩
    let S := Submodule.span K (adoAllWords b)
    have hS : S = ⊤ := by
      apply top_unique
      intro u _
      exact adoUEA_mem_span_allWords b u
    let _ : Module.Finite K S := Module.Finite.span_of_finite K (by
      rw [hall]
      exact Set.finite_singleton 1)
    have hsurj : Function.Surjective S.subtype := by
      intro u
      refine ⟨⟨u, ?_⟩, rfl⟩
      rw [hS]
      exact Submodule.mem_top
    let _ : Module.Finite K (adoUEA K L) :=
      Module.Finite.of_surjective S.subtype hsurj
    exact Module.Finite.of_surjective qK.mkQ
      (Submodule.Quotient.mk_surjective qK)
  · let _ : NeZero d := ⟨hd⟩
    let S := Submodule.span K (adoWordsLt b (d * B))
    let f : S →ₗ[K] adoUEA K L ⧸ qK := qK.mkQ.comp S.subtype
    let _ : Module.Finite K S :=
      Module.Finite.span_of_finite K (adoWordsLt_finite b (d * B))
    apply Module.Finite.of_surjective f
    intro z
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective qK z
    have hu := adoUEA_mem_bounded_modWords Q b hpow u
    obtain ⟨q, hq, s, hs, hqs⟩ := Submodule.mem_sup.mp hu
    refine ⟨⟨s, hs⟩, ?_⟩
    apply (Submodule.Quotient.eq qK).mpr
    change s - u ∈ qK
    rw [← hqs]
    simpa using qK.neg_mem hq

private theorem adoUEA_lift_preserves
    {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    (W : LieSubmodule K L V) (u : adoUEA K L) {v : V} (hv : v ∈ W) :
    UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L V) u v ∈ W := by
  let φ := UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L V)
  obtain ⟨t, ht⟩ := RingCon.mkₐ_surjective (α := K)
    (UniversalEnvelopingAlgebra.ringCon K L) u
  subst u
  change φ (UniversalEnvelopingAlgebra.mkAlgHom K L t) v ∈ W
  revert v
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
      intro v hv
      simpa using W.smul_mem r hv
  | ι x =>
      intro v hv
      simpa [φ] using W.lie_mem hv
  | mul x y hx hy =>
      intro v hv
      rw [map_mul, map_mul, Module.End.mul_apply]
      change φ (UniversalEnvelopingAlgebra.mkAlgHom K L x)
          (φ (UniversalEnvelopingAlgebra.mkAlgHom K L y) v) ∈ W
      exact hx (hy hv)
  | add x y hx hy =>
      intro v hv
      rw [map_add, map_add]
      simpa using W.add_mem (hx hv) (hy hv)

private theorem adoTwoSidedSpan_lowers_lcs
    {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    (I : LieIdeal K L) (S : Set (adoUEA K L))
    (hS : ∀ s ∈ S, ∀ j v, v ∈ I.lcs V j →
      UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L V) s v ∈
        I.lcs V (j + 1))
    {t : adoUEA K L} (ht : t ∈ TwoSidedIdeal.span S) (j : ℕ) {v : V}
    (hv : v ∈ I.lcs V j) :
    UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L V) t v ∈
      I.lcs V (j + 1) := by
  let φ := UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L V)
  refine TwoSidedIdeal.span_induction (p := fun t _ =>
      ∀ j v, v ∈ I.lcs V j → φ t v ∈ I.lcs V (j + 1))
      ?_ ?_ ?_ ?_ ?_ ?_ ht j v hv
  · intro s hs
    exact hS s hs
  · simp
  · intro x y _ _ hx hy j v hv
    simpa using (I.lcs V (j + 1)).add_mem (hx j v hv) (hy j v hv)
  · intro x _ hx j v hv
    simpa using (I.lcs V (j + 1)).neg_mem (hx j v hv)
  · intro a x _ hx j v hv
    rw [map_mul, Module.End.mul_apply]
    change φ a (φ x v) ∈ I.lcs V (j + 1)
    exact adoUEA_lift_preserves (I.lcs V (j + 1)) a (hx j v hv)
  · intro b x _ hx j v hv
    rw [map_mul, Module.End.mul_apply]
    change φ x (φ b v) ∈ I.lcs V (j + 1)
    exact hx j (φ b v) (adoUEA_lift_preserves (I.lcs V j) b hv)

private theorem adoIdealPower_lowers_lcs
    {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    (I : LieIdeal K L) (S : Set (adoUEA K L))
    (hS : ∀ s ∈ S, ∀ j v, v ∈ I.lcs V j →
      UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L V) s v ∈
        I.lcs V (j + 1))
    (k j : ℕ) {t : adoUEA K L}
    (ht : t ∈ (TwoSidedIdeal.span S).asIdeal ^ k) {v : V}
    (hv : v ∈ I.lcs V j) :
    UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L V) t v ∈
      I.lcs V (j + k) := by
  let φ := UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L V)
  induction k generalizing t j v with
  | zero =>
      simpa using adoUEA_lift_preserves (I.lcs V j) t hv
  | succ k ih =>
      rw [Ideal.IsTwoSided.pow_succ] at ht
      refine Submodule.mul_induction_on ht ?_ ?_
      · intro x hx y hy
        rw [map_mul, Module.End.mul_apply]
        change φ x (φ y v) ∈ I.lcs V (j + (k + 1))
        have hyv := ih j hy hv
        have hxv := adoTwoSidedSpan_lowers_lcs I S hS
          (TwoSidedIdeal.mem_asIdeal.mp hx) (j + k) hyv
        simpa [Nat.add_assoc] using hxv
      · intro x y hx hy
        simpa using (I.lcs V (j + (k + 1))).add_mem hx hy

private theorem adoIdealPower_le_ker_lift
    {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    (I : LieIdeal K L) (S : Set (adoUEA K L))
    (hS : ∀ s ∈ S, ∀ j v, v ∈ I.lcs V j →
      UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L V) s v ∈
        I.lcs V (j + 1))
    (k : ℕ) (hk : I.lcs V k = ⊥) :
    (((TwoSidedIdeal.span S).asIdeal ^ k : Ideal (adoUEA K L)) :
      Submodule (adoUEA K L) (adoUEA K L)).restrictScalars K ≤
        LinearMap.ker (UniversalEnvelopingAlgebra.lift K
          (LieModule.toEnd K L V)).toLinearMap := by
  intro t ht
  rw [LinearMap.mem_ker]
  ext v
  rw [LinearMap.zero_apply]
  have h := adoIdealPower_lowers_lcs I S hS k 0 ht (v := v)
    (by simp [LieIdeal.lcs_zero])
  simpa [hk] using h

private theorem adoDerivation_pow_mul_eq_zero
    {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (d : Module.End K A) (hd : ∀ x y, d (x * y) = x * d y + d x * y)
    {x y : A} {a b : ℕ} (hx : (d ^ a) x = 0) (hy : (d ^ b) y = 0) :
    (d ^ (a + b)) (x * y) = 0 := by
  induction h : a + b using Nat.strong_induction_on generalizing a b x y with
  | h n ih =>
      subst n
      obtain rfl | a := a
      · have hx0 : x = 0 := by simpa using hx
        subst x
        simp
      obtain rfl | b := b
      · have hy0 : y = 0 := by simpa using hy
        subst y
        simp
      have hdx : (d ^ a) (d x) = 0 := by
        simpa [pow_succ, Module.End.mul_apply] using hx
      have hdy : (d ^ b) (d y) = 0 := by
        simpa [pow_succ, Module.End.mul_apply] using hy
      have h₁ : (d ^ (a.succ + b)) (x * d y) = 0 :=
        ih (a.succ + b) (by omega) (a := a.succ) (b := b) hx hdy rfl
      have h₂ : (d ^ (a + b.succ)) (d x * y) = 0 :=
        ih (a + b.succ) (by omega) (a := a) (b := b.succ) hdx hy rfl
      have h₁' : (d ^ (a + b + 1)) (x * d y) = 0 := by
        rw [show a + b + 1 = a.succ + b by omega]
        exact h₁
      have h₂' : (d ^ (a + b + 1)) (d x * y) = 0 := by
        rw [show a + b + 1 = a + b.succ by omega]
        exact h₂
      rw [show a.succ + b.succ = (a + b + 1) + 1 by omega,
        pow_succ, Module.End.mul_apply, hd, map_add]
      rw [h₁', h₂', add_zero]

private theorem adoDerivation_locallyNilpotent_add
    {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (d : Module.End K A) {x y : A}
    (hx : ∃ n, (d ^ n) x = 0) (hy : ∃ n, (d ^ n) y = 0) :
    ∃ n, (d ^ n) (x + y) = 0 := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a + b, ?_⟩
  rw [map_add]
  have hax : (d ^ (a + b)) x = 0 := by
    rw [show a + b = b + a by omega, pow_add, Module.End.mul_apply, ha, map_zero]
  have hby : (d ^ (a + b)) y = 0 := by
    rw [pow_add, Module.End.mul_apply, hb, map_zero]
  rw [hax, hby, add_zero]

private theorem adoDerivation_locallyNilpotent_mul
    {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (d : Module.End K A) (hd : ∀ x y, d (x * y) = x * d y + d x * y)
    {x y : A} (hx : ∃ n, (d ^ n) x = 0) (hy : ∃ n, (d ^ n) y = 0) :
    ∃ n, (d ^ n) (x * y) = 0 := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a + b, adoDerivation_pow_mul_eq_zero d hd ha hb⟩

private theorem adoUEA_derivation_locallyNilpotent
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (D : Module.End K L) (d : Module.End K (adoUEA K L))
    (hd : ∀ u v, d (u * v) = u * d v + d u * v)
    (hι : ∀ x, d (UniversalEnvelopingAlgebra.ι K x) =
      UniversalEnvelopingAlgebra.ι K (D x))
    (hD : IsNilpotent D) (u : adoUEA K L) :
    ∃ n, (d ^ n) u = 0 := by
  have hd1 : d 1 = 0 := by
    have h := hd 1 1
    simp only [one_mul, mul_one] at h
    have h' := congrArg (fun z => z - d 1) h
    simpa using h'.symm
  have hscalar (c : K) : d (algebraMap K (adoUEA K L) c) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hd1, smul_zero]
  have hιpow (n : ℕ) (x : L) :
      (d ^ n) (UniversalEnvelopingAlgebra.ι K x) =
        UniversalEnvelopingAlgebra.ι K ((D ^ n) x) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, Module.End.mul_apply, hι, pow_succ,
          Module.End.mul_apply]
        exact ih (D x)
  obtain ⟨r, hr⟩ := hD
  obtain ⟨t, ht⟩ := RingCon.mkₐ_surjective (α := K)
    (UniversalEnvelopingAlgebra.ringCon K L) u
  subst u
  change ∃ n, (d ^ n) (UniversalEnvelopingAlgebra.mkAlgHom K L t) = 0
  induction t using TensorAlgebra.induction with
  | algebraMap c =>
      refine ⟨1, ?_⟩
      change d (algebraMap K (adoUEA K L) c) = 0
      exact hscalar c
  | ι x =>
      refine ⟨r, ?_⟩
      change (d ^ r) (UniversalEnvelopingAlgebra.ι K x) = 0
      rw [hιpow, LinearMap.congr_fun hr x, LinearMap.zero_apply, map_zero]
  | mul x y hx hy =>
      rw [map_mul]
      exact adoDerivation_locallyNilpotent_mul d hd hx hy
  | add x y hx hy =>
      rw [map_add]
      exact adoDerivation_locallyNilpotent_add d hx hy

private theorem adoEnd_isNilpotent_of_locallyNilpotent
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [Module.Finite K M]
    (f : Module.End K M) (hlocal : ∀ x, ∃ n, (f ^ n) x = 0) :
    IsNilpotent f := by
  classical
  obtain ⟨m, s, hs⟩ := Module.Finite.exists_fin (R := K) (M := M)
  choose e he using fun i : Fin m => hlocal (s i)
  let N := ∑ i : Fin m, e i
  have hei (i : Fin m) : e i ≤ N := by
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hkill (i : Fin m) : (f ^ N) (s i) = 0 := by
    have hi := hei i
    rw [show N = (N - e i) + e i by omega, pow_add, Module.End.mul_apply,
      he i, map_zero]
  refine ⟨N, LinearMap.ker_eq_top.mp ?_⟩
  apply top_unique
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change (f ^ N) (s i) = 0
  exact hkill i

private theorem adoUEA_derivation_mem_ideal
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (d : Module.End K (adoUEA K L))
    (hd : ∀ u v, d (u * v) = u * d v + d u * v)
    (T : Ideal (adoUEA K L)) [T.IsTwoSided]
    (hι : ∀ x, d (UniversalEnvelopingAlgebra.ι K x) ∈ T)
    (u : adoUEA K L) : d u ∈ T := by
  have hd1 : d 1 = 0 := by
    have h := hd 1 1
    simp only [one_mul, mul_one] at h
    have h' := congrArg (fun z => z - d 1) h
    simpa using h'.symm
  obtain ⟨t, ht⟩ := RingCon.mkₐ_surjective (α := K)
    (UniversalEnvelopingAlgebra.ringCon K L) u
  subst u
  change d (UniversalEnvelopingAlgebra.mkAlgHom K L t) ∈ T
  induction t using TensorAlgebra.induction with
  | algebraMap c =>
      change d (algebraMap K (adoUEA K L) c) ∈ T
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hd1, smul_zero]
      exact T.zero_mem
  | ι x => exact hι x
  | mul x y hx hy =>
      rw [map_mul, hd]
      exact T.add_mem (T.mul_mem_left _ hy) (T.mul_mem_right _ hx)
  | add x y hx hy =>
      rw [map_add, map_add]
      exact T.add_mem hx hy

private theorem adoUEA_derivation_preserves_idealPower
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (d : Module.End K (adoUEA K L))
    (hd : ∀ u v, d (u * v) = u * d v + d u * v)
    (T : Ideal (adoUEA K L)) [T.IsTwoSided]
    (hT : ∀ u, d u ∈ T) (k : ℕ) {u : adoUEA K L} (hu : u ∈ T ^ k) :
    d u ∈ T ^ k := by
  induction k generalizing u with
  | zero =>
      rw [Submodule.pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
  | succ k ih =>
      rw [Ideal.IsTwoSided.pow_succ] at hu ⊢
      refine Submodule.mul_induction_on hu ?_ ?_
      · intro x hx y hy
        rw [hd]
        exact Submodule.add_mem _
          (Submodule.mul_mem_mul hx (ih hy))
          (Submodule.mul_mem_mul (hT x) hy)
      · intro x y hx hy
        simpa using Submodule.add_mem _ hx hy

private theorem adoQuotient_end_isNilpotent
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (d : Module.End K M) (P : Submodule K M) (hP : P ≤ P.comap d)
    [Module.Finite K (M ⧸ P)]
    (hlocal : ∀ x, ∃ n, (d ^ n) x = 0) :
    IsNilpotent (P.mapQ P d hP) := by
  apply adoEnd_isNilpotent_of_locallyNilpotent
  intro q
  induction q using Quotient.inductionOn' with
  | _ x =>
      obtain ⟨n, hn⟩ := hlocal x
      refine ⟨n, ?_⟩
      rw [← P.mapQ_pow]
      change (Submodule.Quotient.mk ((d ^ n) x) : M ⧸ P) = 0
      rw [hn]
      rfl

private def adoQuotientRepresentation
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M]
    (ρ : L →ₗ⁅K⁆ Module.End K M) (P : Submodule K M)
    (hP : ∀ x, P ≤ P.comap (ρ x)) :
    L →ₗ⁅K⁆ Module.End K (M ⧸ P) where
  toLinearMap :=
    { toFun := fun x => P.mapQ P (ρ x) (hP x)
      map_add' := by
        intro x y
        ext m
        change (Submodule.Quotient.mk (ρ (x + y) m) : M ⧸ P) =
          Submodule.Quotient.mk (ρ x m) + Submodule.Quotient.mk (ρ y m)
        simp
      map_smul' := by
        intro c x
        ext m
        change (Submodule.Quotient.mk (ρ (c • x) m) : M ⧸ P) =
          c • Submodule.Quotient.mk (ρ x m)
        simp }
  map_lie' := by
    intro x y
    ext m
    change (Submodule.Quotient.mk (ρ ⁅x, y⁆ m) : M ⧸ P) =
      Submodule.Quotient.mk (ρ x (ρ y m)) -
        Submodule.Quotient.mk (ρ y (ρ x m))
    rw [LieHom.map_lie ρ]
    change Submodule.Quotient.mk ((ρ x (ρ y m)) - (ρ y (ρ x m))) = _
    rfl

private noncomputable def adoSemidirectEquivOfIsCompl
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (I : LieIdeal K L) (H : LieSubalgebra K L)
    (hc : IsCompl I.toSubmodule H.toSubmodule) :
    (I ⋊⁅(adoIdealAd I).comp H.incl⁆ H) ≃ₗ⁅K⁆ L where
  __ := (LieAlgebra.SemiDirectSum.toProdl ((adoIdealAd I).comp H.incl)).trans
    (I.toSubmodule.prodEquivOfIsCompl H.toSubmodule hc)
  map_lie' := by
    intro x y
    change
      (⁅(x.left : L), (y.left : L)⁆ + ⁅(x.right : L), (y.left : L)⁆ -
          ⁅(y.right : L), (x.left : L)⁆ : L) + ⁅(x.right : L), (y.right : L)⁆ =
        ⁅(x.left : L) + x.right, (y.left : L) + y.right⁆
    simp only [lie_add, add_lie]
    have hskew : -⁅(y.right : L), (x.left : L)⁆ =
        ⁅(x.left : L), (y.right : L)⁆ := by
      rw [lie_skew]
    rw [sub_eq_add_neg, hskew]
    abel

private theorem adoEnd_isNilpotent_of_restrict_quotient
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (f : Module.End K M) (P : Submodule K M) (hP : P ≤ P.comap f)
    (hres : IsNilpotent (f.restrict hP))
    (hquot : IsNilpotent (P.mapQ P f hP)) : IsNilpotent f := by
  obtain ⟨a, ha⟩ := hquot
  obtain ⟨b, hb⟩ := hres
  refine ⟨a + b, ?_⟩
  ext m
  have hfam : (f ^ a) m ∈ P := by
    have hz := LinearMap.congr_fun ha (Submodule.Quotient.mk m)
    rw [LinearMap.zero_apply, ← P.mapQ_pow, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero] at hz
    exact hz
  have hb' := LinearMap.congr_fun hb ⟨(f ^ a) m, hfam⟩
  rw [Module.End.pow_restrict, LinearMap.zero_apply] at hb'
  change (f ^ (a + b)) m = 0
  rw [show a + b = b + a by omega, pow_add, Module.End.mul_apply]
  exact congrArg Subtype.val hb'

private theorem adoLieModule_isNilpotent_of_submodule_quotient
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M] (P : LieSubmodule K L M)
    (hP : LieModule.IsNilpotent L P)
    (hquot : LieModule.IsNilpotent L (M ⧸ P)) :
    LieModule.IsNilpotent L M := by
  rw [LieModule.isNilpotent_iff_forall' (R := K)] at hP hquot ⊢
  intro x
  let f := LieModule.toEnd K L M x
  let hf : P.toSubmodule ≤ P.toSubmodule.comap f := fun _ hm => P.lie_mem hm
  exact adoEnd_isNilpotent_of_restrict_quotient f P.toSubmodule hf
    (hP x) (hquot x)

private theorem adoNilpotent_of_codim_one_extension
    {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [Module.Finite K M]
    (A : LieIdeal K L) (h : L)
    (hdecomp : ∀ x : L, ∃ a : A, ∃ c : K, x = a.1 + c • h)
    (hA : LieModule.IsNilpotent A M)
    (hh : IsNilpotent (LieModule.toEnd K L M h)) :
    LieModule.IsNilpotent L M := by
  classical
  by_cases hM : Subsingleton M
  · let _ : Subsingleton M := hM
    infer_instance
  · let _ : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM
    let F : LieSubmodule K L M := A.lcs M 1
    have hFne : F ≠ ⊤ := by
      intro hF
      obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff K A M).mp hA
      have hk' : A.lcs M k = ⊥ := by
        rw [← LieSubmodule.toSubmodule_inj, LieIdeal.coe_lcs_eq, hk]
        rfl
      have hall : ∀ n, A.lcs M n = ⊤ := by
        intro n
        induction n with
        | zero => simp [LieIdeal.lcs_zero]
        | succ n ih =>
            rw [show n + 1 = n.succ by rfl, LieIdeal.lcs_succ, ih]
            simpa [F] using hF
      have := (hall k).symm.trans hk'
      exact bot_ne_top this.symm
    have hfin : Module.finrank K F < Module.finrank K M :=
      Submodule.finrank_lt (by
        intro htop
        apply hFne
        rw [← LieSubmodule.toSubmodule_inj]
        exact htop)
    have hAF : LieModule.IsNilpotent A F := by
      rw [LieModule.isNilpotent_iff_forall' (R := K)] at hA ⊢
      intro a
      exact Module.End.isNilpotent.restrict
        (fun _ hm => F.lie_mem hm) (hA a)
    have hhF : IsNilpotent (LieModule.toEnd K L F h) := by
      exact Module.End.isNilpotent.restrict (fun _ hm => F.lie_mem hm) hh
    have hFL : LieModule.IsNilpotent L F :=
      adoNilpotent_of_codim_one_extension A h hdecomp hAF hhF
    have hpres : F.toSubmodule ≤
        F.toSubmodule.comap (LieModule.toEnd K L M h) := fun _ hm => F.lie_mem hm
    have hhquot : IsNilpotent (LieModule.toEnd K L (M ⧸ F) h) := by
      exact Module.End.IsNilpotent.mapQ hpres hh
    have hquot : LieModule.IsNilpotent L (M ⧸ F) := by
      rw [LieModule.isNilpotent_iff_forall' (R := K)]
      intro x
      obtain ⟨a, c, rfl⟩ := hdecomp x
      have ha0 : LieModule.toEnd K L (M ⧸ F) a.1 = 0 := by
        ext q
        induction q using Quotient.inductionOn' with
        | _ m =>
            rw [LinearMap.zero_apply]
            change (Submodule.Quotient.mk ⁅a.1, m⁆ : M ⧸ F) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            change ⁅a.1, m⁆ ∈ F
            rw [show F = ⁅A, (⊤ : LieSubmodule K L M)⁆ from by
              simp [F, LieIdeal.lcs_succ]]
            exact LieSubmodule.lie_mem_lie a.2 (LieSubmodule.mem_top m)
      rw [map_add, map_smul, ha0, zero_add]
      exact hhquot.smul c
    exact adoLieModule_isNilpotent_of_submodule_quotient F hFL hquot
termination_by Module.finrank K M
decreasing_by exact hfin

open LieAlgebra
open scoped TensorProduct

private def adoRestrictIdeal
    {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (N : LieSubmodule K L M) (I : LieIdeal K L) : LieSubmodule K I M where
  carrier := N
  add_mem' := N.add_mem'
  zero_mem' := N.zero_mem'
  smul_mem' := N.smul_mem'
  lie_mem hm := N.lie_mem hm

private abbrev adoCommutatorIdeal
    {K G : Type*} [CommRing K] [LieRing G] [LieAlgebra K G]
    (I : LieIdeal K G) : LieIdeal K G :=
  ⁅(⊤ : LieIdeal K G), I⁆

private theorem adoCommutator_weightSpace_le_maxTriv
    {K G M : Type*} [Field K] [CharZero K] [LieRing G] [LieAlgebra K G]
    [AddCommGroup M] [Module K M] [LieRingModule G M] [LieModule K G M]
    [Module.Finite K M]
    (I : LieIdeal K G) (χ : Module.Dual K I) :
    adoRestrictIdeal (LieModule.weightSpaceOfIsLieTower K M χ) (adoCommutatorIdeal I) ≤
      LieModule.maxTrivSubmodule K (adoCommutatorIdeal I) M := by
  intro m hm
  rw [LieModule.mem_maxTrivSubmodule]
  intro x
  change m ∈ LieModule.weightSpace M χ at hm
  have hm' : ∀ a : I, ⁅a.1, m⁆ = χ a • m := by
    simpa [LieModule.mem_weightSpace] using hm
  have hzm (z : G) : ⁅z, m⁆ ∈ LieModule.weightSpace M χ := by
    exact (LieModule.weightSpaceOfIsLieTower K M χ).lie_mem hm
  have hgenerator (z : G) (a : I) : ⁅⁅z, a.1⁆, m⁆ = 0 := by
    rw [lie_lie, hm' a, lie_smul]
    have ha : ⁅a.1, ⁅z, m⁆⁆ = χ a • ⁅z, m⁆ := by
      exact (LieModule.mem_weightSpace χ _).mp (hzm z) a
    rw [ha, sub_self]
  let f : G →ₗ[K] M :=
    (LinearMap.applyₗ (R := K) m).comp (LieModule.toEnd K G M).toLinearMap
  have hle : (adoCommutatorIdeal I : Submodule K G) ≤ LinearMap.ker f := by
    rw [show (adoCommutatorIdeal I : Submodule K G) =
        Submodule.span K {y | ∃ (z : (⊤ : LieIdeal K G)) (a : I), ⁅z.1, a.1⁆ = y} from
      LieSubmodule.lieIdeal_oper_eq_linear_span (I : LieSubmodule K G G)
        (⊤ : LieIdeal K G)]
    apply Submodule.span_le.mpr
    rintro y ⟨z, a, rfl⟩
    exact hgenerator z.1 a
  have hxker := hle x.2
  change f x.1 = 0 at hxker
  simpa [f, LieModule.toEnd_apply_apply] using hxker

private theorem adoCommutator_acts_nilpotently_algClosed
    (K G M : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing G] [LieAlgebra K G]
    [AddCommGroup M] [Module K M] [LieRingModule G M] [LieModule K G M]
    [Module.Finite K M] (I : LieIdeal K G) [LieAlgebra.IsSolvable I] :
    LieModule.IsNilpotent (adoCommutatorIdeal I) M := by
  classical
  by_cases hM : Subsingleton M
  · let _ : Subsingleton M := hM
    infer_instance
  · let _ : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM
    obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable K I M
    let W : LieSubmodule K G M := LieModule.weightSpaceOfIsLieTower K M χ
    by_cases hW : W = ⊤
    · have htop : LieModule.maxTrivSubmodule K (adoCommutatorIdeal I) M = ⊤ := by
        rw [← top_le_iff]
        intro m hm
        apply adoCommutator_weightSpace_le_maxTriv I χ
        change m ∈ W
        rw [hW]
        exact LieSubmodule.mem_top m
      let _ : LieModule.IsTrivial (adoCommutatorIdeal I) M :=
        (LieModule.isTrivial_iff_max_triv_eq_top K (adoCommutatorIdeal I) M).mpr htop
      infer_instance
    · have hfin : Module.finrank K (M ⧸ W) < Module.finrank K M := by
        rw [← Submodule.finrank_quotient_add_finrank W.toSubmodule]
        exact Nat.lt_add_of_pos_right
          ((Module.finrank_pos_iff_of_free K W).mpr hχ)
      have hquot : LieModule.IsNilpotent (adoCommutatorIdeal I) (M ⧸ W) :=
        adoCommutator_acts_nilpotently_algClosed K G (M ⧸ W) I
      apply LieModule.nilpotentOfNilpotentQuotient K (adoCommutatorIdeal I) M
          (N := adoRestrictIdeal W (adoCommutatorIdeal I))
      · exact adoCommutator_weightSpace_le_maxTriv (M := M) I χ
      · exact hquot
termination_by Module.finrank K M
decreasing_by exact hfin

private theorem adoCommutator_acts_nilpotently
    {K G M : Type*} [Field K] [CharZero K]
    [LieRing G] [LieAlgebra K G]
    [AddCommGroup M] [Module K M] [LieRingModule G M] [LieModule K G M]
    [Module.Finite K M] (I : LieIdeal K G) [LieAlgebra.IsSolvable I] :
    LieModule.IsNilpotent (adoCommutatorIdeal I) M := by
  set A := AlgebraicClosure (FractionRing K)
  have _i : FaithfulSMul K A := FaithfulSMul.trans K (FractionRing K) A
  let IA : LieIdeal A (A ⊗[K] G) := I.baseChange A
  let _ : LieAlgebra.IsSolvable IA := by
    obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable K I
    apply LieAlgebra.IsSolvable.mk (R := A)
    rw [LieIdeal.derivedSeries_eq_bot_iff,
      LieAlgebra.derivedSeriesOfIdeal_baseChange]
    · have hk' : LieAlgebra.derivedSeriesOfIdeal K G k I = ⊥ :=
        (I.derivedSeries_eq_bot_iff k).mp hk
      rw [hk', LieSubmodule.baseChange_bot]
  have nilp_ext : LieModule.IsNilpotent
      (adoCommutatorIdeal IA) (A ⊗[K] M) :=
    adoCommutator_acts_nilpotently_algClosed A (A ⊗[K] G) (A ⊗[K] M) IA
  rw [LieModule.isNilpotent_iff_forall' (R := K)]
  rw [LieModule.isNilpotent_iff_forall' (R := A)] at nilp_ext
  intro ⟨x, hx⟩
  have hx_ext : 1 ⊗ₜ[K] x ∈ adoCommutatorIdeal IA := by
    have hIA : adoCommutatorIdeal IA = (adoCommutatorIdeal I).baseChange A := by
      dsimp [IA, adoCommutatorIdeal]
      rw [LieSubmodule.lie_baseChange, LieSubmodule.baseChange_top]
    rw [hIA]
    exact LieSubmodule.tmul_mem_baseChange_of_mem 1 hx
  have hbc_inj : Function.Injective (Module.End.baseChangeHom K A M) :=
    LinearMap.baseChangeHom_injective K M A
  have aux : (LieModule.toEnd K (adoCommutatorIdeal I) M ⟨x, hx⟩).baseChangeHom K A M =
      (LieModule.toEnd K G M x).baseChange A := rfl
  rw [← IsNilpotent.map_iff hbc_inj, aux, ← LieModule.toEnd_baseChange]
  exact nilp_ext ⟨_, hx_ext⟩

private theorem adoCommutator_isNilpotent
    {K G : Type*} [Field K] [CharZero K]
    [LieRing G] [LieAlgebra K G] [Module.Finite K G]
    (I : LieIdeal K G) [LieAlgebra.IsSolvable I] :
    LieRing.IsNilpotent (↑(⁅(⊤ : LieIdeal K G), I⁆ : LieIdeal K G)) := by
  rw [LieAlgebra.isNilpotent_iff_forall (R := K)]
  intro x
  apply LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad
    (adoCommutatorIdeal I : LieSubalgebra K G)
  exact (LieModule.isNilpotent_iff_forall' (R := K)).mp
    (adoCommutator_acts_nilpotently (M := G) I) x

private def adoQuotientLieHom
    {K B : Type*} [CommRing K] [LieRing B] [LieAlgebra K B]
    (C : LieIdeal K B) : B →ₗ⁅K⁆ B ⧸ C where
  toLinearMap := C.toSubmodule.mkQ
  map_lie' := by intros; rfl

private theorem adoAdd_center_isNilpotent
    {K G : Type*} [Field K] [LieRing G] [LieAlgebra K G]
    (J : LieIdeal K G) [LieRing.IsNilpotent J] :
    LieRing.IsNilpotent (J + LieAlgebra.center K G : LieIdeal K G) := by
  let B : LieIdeal K G := J + LieAlgebra.center K G
  let C : LieIdeal K B := (LieAlgebra.center K G).comap B.incl
  have hC : C ≤ LieAlgebra.center K B := by
    intro z hz
    rw [LieModule.mem_maxTrivSubmodule]
    intro b
    apply Subtype.ext
    change ⁅(b.1 : G), (z.1 : G)⁆ = 0
    have hzG : (z.1 : G) ∈ LieAlgebra.center K G := hz
    exact (LieModule.mem_maxTrivSubmodule K G G (z.1 : G)).mp hzG b.1
  apply LieAlgebra.nilpotent_of_nilpotent_quotient hC
  let f : J →ₗ⁅K⁆ B ⧸ C :=
    (adoQuotientLieHom C).comp (LieIdeal.inclusion (show J ≤ B from le_sup_left))
  refine Function.Surjective.lieAlgebra_isNilpotent (f := f) ?_
  intro q
  induction q using Quotient.inductionOn' with
  | _ b =>
      have hb : (b.1 : G) ∈ J.toSubmodule ⊔ (LieAlgebra.center K G).toSubmodule := b.2
      obtain ⟨j, hj, z, hz, hjz⟩ := Submodule.mem_sup.mp hb
      refine ⟨⟨j, hj⟩, ?_⟩
      apply (Submodule.Quotient.eq C.toSubmodule).mpr
      have hjB : j ∈ B := Submodule.mem_sup_left hj
      let jb : B := ⟨j, hjB⟩
      change jb - b ∈ C
      change (j - b.1 : G) ∈ LieAlgebra.center K G
      rw [← hjz]
      simpa using (LieAlgebra.center K G).neg_mem hz

private theorem ado_transport_fin_nilpotent
    {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (ρ : L →ₗ⁅K⁆ Module.End K V) (hρ : Function.Injective ρ)
    (hnil : ∀ x, IsNilpotent (ρ x)) :
    ∃ (n : ℕ) (ρ' : L →ₗ⁅K⁆ Module.End K (Fin n → K)),
      Function.Injective ρ' ∧ ∀ x, IsNilpotent (ρ' x) := by
  let _ : Module.Free K V := Module.Free.of_divisionRing K V
  let e := (Module.finBasis K V).equivFun
  refine ⟨Module.finrank K V, e.lieConj.comp ρ,
    e.lieConj.injective.comp hρ, ?_⟩
  intro x
  obtain ⟨k, hk⟩ := hnil x
  refine ⟨k, ?_⟩
  change (e.conjAlgEquiv K (ρ x)) ^ k = 0
  rw [← map_pow, hk, map_zero]

private theorem ado_transport_fin_nilpotent_on
    {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (N : LieIdeal K L)
    (ρ : L →ₗ⁅K⁆ Module.End K V) (hρ : Function.Injective ρ)
    (hnil : ∀ x : N, IsNilpotent (ρ x.1)) :
    ∃ (n : ℕ) (ρ' : L →ₗ⁅K⁆ Module.End K (Fin n → K)),
      Function.Injective ρ' ∧ ∀ x : N, IsNilpotent (ρ' x.1) := by
  let _ : Module.Free K V := Module.Free.of_divisionRing K V
  let e := (Module.finBasis K V).equivFun
  refine ⟨Module.finrank K V, e.lieConj.comp ρ,
    e.lieConj.injective.comp hρ, ?_⟩
  intro x
  obtain ⟨k, hk⟩ := hnil x
  refine ⟨k, ?_⟩
  change (e.conjAlgEquiv K (ρ x.1)) ^ k = 0
  rw [← map_pow, hk, map_zero]

private theorem adoDirectSum_isNilpotent
    {K L V W : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ : L →ₗ⁅K⁆ Module.End K V) (σ : L →ₗ⁅K⁆ Module.End K W)
    {x : L} (hρ : IsNilpotent (ρ x)) (hσ : IsNilpotent (σ x)) :
    IsNilpotent (adoDirectSum ρ σ x) := by
  obtain ⟨a, ha⟩ := hρ
  obtain ⟨b, hb⟩ := hσ
  refine ⟨a + b, ?_⟩
  have ha' : ρ x ^ (a + b) = 0 := by
    rw [pow_add, ha, zero_mul]
  have hb' : σ x ^ (a + b) = 0 := by
    rw [pow_add, hb, mul_zero]
  change ((LinearMap.prodMapAlgHom K V W) (ρ x, σ x)) ^ (a + b) = 0
  rw [← map_pow]
  have hp : (ρ x, σ x) ^ (a + b) = 0 := by
    ext <;> simp [ha', hb']
  rw [hp, map_zero]

private def adoLineSubalgebra
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (h : L) :
    LieSubalgebra K L where
  toSubmodule := K ∙ h
  lie_mem' := by
    intro x y hx hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp

private theorem adoLine_isLieAbelian
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (h : L) :
    IsLieAbelian (adoLineSubalgebra (K := K) h) := by
  constructor
  intro x y
  apply Subtype.ext
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.2
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp y.2
  change ⁅(x : L), (y : L)⁆ = 0
  rw [← ha, ← hb]
  simp

private theorem adoCoatom_decomp
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (A : LieIdeal K L) (hA : IsCoatom A.toSubmodule) (h : L) (hh : h ∉ A) :
    ∀ x : L, ∃ a : A, ∃ c : K, x = a.1 + c • h := by
  intro x
  have hc : IsCompl A.toSubmodule (K ∙ h) :=
    Submodule.isCompl_span_singleton_of_isCoatom_of_notMem hA hh
  obtain ⟨a, z, ha, hz, rfl⟩ :=
    Submodule.codisjoint_iff_exists_add_eq.mp hc.codisjoint x
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨⟨a, ha⟩, c, rfl⟩

private theorem adoSemidirectRepresentation_preserves_ideal
    {K I H : Type*} [Field K] [LieRing I] [LieAlgebra K I]
    [LieRing H] [LieAlgebra K H] (ψ : H →ₗ⁅K⁆ LieDerivation K I I)
    (Q : Ideal (adoUEA K I)) [Q.IsTwoSided]
    (hQ : ∀ h u, u ∈ Q → adoExtendDerivation (ψ h) u ∈ Q) (x : I ⋊⁅ψ⁆ H) :
    (Q : Submodule (adoUEA K I) (adoUEA K I)).restrictScalars K ≤
      ((Q : Submodule (adoUEA K I) (adoUEA K I)).restrictScalars K).comap
        (adoSemidirectRepresentation ψ x) := by
  intro u hu
  change UniversalEnvelopingAlgebra.ι K x.left * u +
      adoExtendDerivation (ψ x.right) u ∈ Q
  exact Q.add_mem (Q.mul_mem_left _ hu) (hQ x.right u hu)

private theorem adoSemidirectQuotient_faithful_left
    {K I H V : Type*} [Field K] [LieRing I] [LieAlgebra K I]
    [LieRing H] [LieAlgebra K H]
    [AddCommGroup V] [Module K V]
    (ψ : H →ₗ⁅K⁆ LieDerivation K I I)
    (ρ : I →ₗ⁅K⁆ Module.End K V) (hρ : Function.Injective ρ)
    (Q : Ideal (adoUEA K I)) [Q.IsTwoSided]
    (hQker :
      (Q : Submodule (adoUEA K I) (adoUEA K I)).restrictScalars K ≤
        LinearMap.ker (UniversalEnvelopingAlgebra.lift K ρ).toLinearMap)
    (hQ : ∀ h u, u ∈ Q → adoExtendDerivation (ψ h) u ∈ Q)
    (a : I)
    (ha : adoQuotientRepresentation (adoSemidirectRepresentation ψ)
      ((Q : Submodule (adoUEA K I) (adoUEA K I)).restrictScalars K)
      (adoSemidirectRepresentation_preserves_ideal ψ Q hQ) ⟨a, 0⟩ = 0) :
    a = 0 := by
  let qK := (Q : Submodule (adoUEA K I) (adoUEA K I)).restrictScalars K
  have ha1 := LinearMap.congr_fun ha (Submodule.Quotient.mk (1 : adoUEA K I))
  have hDz : adoExtendDerivation (ψ (0 : H)) = 0 := by
    change adoExtendDerivationHom (ψ 0) = 0
    rw [map_zero, map_zero]
  have hrep : adoSemidirectRepresentation ψ (⟨a, 0⟩ : I ⋊⁅ψ⁆ H)
      (1 : adoUEA K I) = UniversalEnvelopingAlgebra.ι K a := by
    change UniversalEnvelopingAlgebra.ι K a * 1 +
      adoExtendDerivation (ψ 0) 1 = _
    rw [hDz]
    simp
  have hiota : UniversalEnvelopingAlgebra.ι K a ∈ Q := by
    rw [LinearMap.zero_apply] at ha1
    change (Submodule.Quotient.mk
      (adoSemidirectRepresentation ψ (⟨a, 0⟩ : I ⋊⁅ψ⁆ H) 1) :
        adoUEA K I ⧸ qK) = 0 at ha1
    rw [hrep] at ha1
    rw [Submodule.Quotient.mk_eq_zero] at ha1
    exact ha1
  have hzero := hQker hiota
  rw [LinearMap.mem_ker] at hzero
  have hι : UniversalEnvelopingAlgebra.lift K ρ
      (UniversalEnvelopingAlgebra.ι K a) = ρ a :=
    UniversalEnvelopingAlgebra.lift_ι_apply K ρ a
  change UniversalEnvelopingAlgebra.lift K ρ
    (UniversalEnvelopingAlgebra.ι K a) = 0 at hzero
  rw [hι] at hzero
  exact hρ (hzero.trans (map_zero ρ).symm)

private theorem adoQuotient_end_isNilpotent_of_pow_mem
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (d : Module.End K M) (P : Submodule K M) (hP : P ≤ P.comap d)
    (k : ℕ) (hk : ∀ x, (d ^ k) x ∈ P) :
    IsNilpotent (P.mapQ P d hP) := by
  refine ⟨k, ?_⟩
  ext x
  rw [← P.mapQ_pow]
  change (Submodule.Quotient.mk ((d ^ k) x) : M ⧸ P) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact hk x

private theorem adoSemidirectQuotient_left_isNilpotent
    {K I H : Type*} [Field K] [LieRing I] [LieAlgebra K I]
    [LieRing H] [LieAlgebra K H] (ψ : H →ₗ⁅K⁆ LieDerivation K I I)
    (Q : Ideal (adoUEA K I)) [Q.IsTwoSided]
    (hQ : ∀ h u, u ∈ Q → adoExtendDerivation (ψ h) u ∈ Q)
    (a : I) (k : ℕ) (hpow : (UniversalEnvelopingAlgebra.ι K a) ^ k ∈ Q) :
    IsNilpotent
      (adoQuotientRepresentation (adoSemidirectRepresentation ψ)
        ((Q : Submodule (adoUEA K I) (adoUEA K I)).restrictScalars K)
        (adoSemidirectRepresentation_preserves_ideal ψ Q hQ) ⟨a, 0⟩) := by
  let qK := (Q : Submodule (adoUEA K I) (adoUEA K I)).restrictScalars K
  let d : Module.End K (adoUEA K I) :=
    Algebra.lmul K (adoUEA K I) (UniversalEnvelopingAlgebra.ι K a)
  have hdQ : qK ≤ qK.comap d := by
    intro u hu
    exact Q.mul_mem_left _ hu
  have hdk : ∀ u, (d ^ k) u ∈ qK := by
    intro u
    change ((Algebra.lmul K (adoUEA K I)
      (UniversalEnvelopingAlgebra.ι K a)) ^ k) u ∈ Q
    rw [← map_pow]
    exact Q.mul_mem_right u hpow
  have hnil := adoQuotient_end_isNilpotent_of_pow_mem d qK hdQ k hdk
  have hDz : adoExtendDerivation (ψ (0 : H)) = 0 := by
    change adoExtendDerivationHom (ψ 0) = 0
    rw [map_zero, map_zero]
  have hrep : adoSemidirectRepresentation ψ (⟨a, 0⟩ : I ⋊⁅ψ⁆ H) = d := by
    ext u
    change UniversalEnvelopingAlgebra.ι K a * u +
      adoExtendDerivation (ψ 0) u = UniversalEnvelopingAlgebra.ι K a * u
    rw [hDz]
    simp
  have hmap : qK.mapQ qK
      (adoSemidirectRepresentation ψ (⟨a, 0⟩ : I ⋊⁅ψ⁆ H))
      (adoSemidirectRepresentation_preserves_ideal ψ Q hQ ⟨a, 0⟩) =
      qK.mapQ qK d hdQ := by
    ext u
    change (Submodule.Quotient.mk
      (adoSemidirectRepresentation ψ (⟨a, 0⟩ : I ⋊⁅ψ⁆ H) u) :
        adoUEA K I ⧸ qK) = Submodule.Quotient.mk (d u)
    rw [hrep]
  change IsNilpotent (qK.mapQ qK
    (adoSemidirectRepresentation ψ (⟨a, 0⟩ : I ⋊⁅ψ⁆ H))
    (adoSemidirectRepresentation_preserves_ideal ψ Q hQ ⟨a, 0⟩))
  rw [hmap]
  exact hnil

private theorem adoSemidirectQuotient_right_isNilpotent
    {K I H : Type*} [Field K] [LieRing I] [LieAlgebra K I]
    [LieRing H] [LieAlgebra K H] (ψ : H →ₗ⁅K⁆ LieDerivation K I I)
    (Q : Ideal (adoUEA K I)) [Q.IsTwoSided]
    (hQ : ∀ h u, u ∈ Q → adoExtendDerivation (ψ h) u ∈ Q)
    [Module.Finite K (adoUEA K I ⧸
      (Q : Submodule (adoUEA K I) (adoUEA K I)).restrictScalars K)]
    (h : H) (hD : IsNilpotent (ψ h).toLinearMap) :
    IsNilpotent
      (adoQuotientRepresentation (adoSemidirectRepresentation ψ)
        ((Q : Submodule (adoUEA K I) (adoUEA K I)).restrictScalars K)
        (adoSemidirectRepresentation_preserves_ideal ψ Q hQ) ⟨0, h⟩) := by
  let qK := (Q : Submodule (adoUEA K I) (adoUEA K I)).restrictScalars K
  let d : Module.End K (adoUEA K I) := adoExtendDerivation (ψ h)
  have hdQ : qK ≤ qK.comap d := hQ h
  have hlocal : ∀ u, ∃ n, (d ^ n) u = 0 := by
    exact adoUEA_derivation_locallyNilpotent (ψ h).toLinearMap d
      (adoExtendDerivation_mul (ψ h)) (adoExtendDerivation_ι (ψ h)) hD
  have hnil := adoQuotient_end_isNilpotent d qK hdQ hlocal
  have hrep : adoSemidirectRepresentation ψ (⟨0, h⟩ : I ⋊⁅ψ⁆ H) = d := by
    ext u
    change UniversalEnvelopingAlgebra.ι K 0 * u +
      adoExtendDerivation (ψ h) u = adoExtendDerivation (ψ h) u
    simp
  have hmap : qK.mapQ qK
      (adoSemidirectRepresentation ψ (⟨0, h⟩ : I ⋊⁅ψ⁆ H))
      (adoSemidirectRepresentation_preserves_ideal ψ Q hQ ⟨0, h⟩) =
      qK.mapQ qK d hdQ := by
    ext u
    change (Submodule.Quotient.mk
      (adoSemidirectRepresentation ψ (⟨0, h⟩ : I ⋊⁅ψ⁆ H) u) :
        adoUEA K I ⧸ qK) = Submodule.Quotient.mk (d u)
    rw [hrep]
  change IsNilpotent (qK.mapQ qK
    (adoSemidirectRepresentation ψ (⟨0, h⟩ : I ⋊⁅ψ⁆ H))
    (adoSemidirectRepresentation_preserves_ideal ψ Q hQ ⟨0, h⟩))
  rw [hmap]
  exact hnil

private theorem adoNilpotent_exists_coatom
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [LieRing.IsNilpotent L]
    (hab : ¬ IsLieAbelian L) :
    ∃ (A : LieIdeal K L), IsCoatom A.toSubmodule ∧
      (LieAlgebra.derivedSeries K L 1 : Submodule K L) ≤ A.toSubmodule ∧
      ∃ h : L, h ∉ A := by
  have hnsub : ¬ Subsingleton L := by
    intro hsub
    apply hab
    let _ : Subsingleton L := hsub
    infer_instance
  let _ : Nontrivial L := not_subsingleton_iff_nontrivial.mp hnsub
  have hder := LieAlgebra.derivedSeries_lt_top_of_solvable K L
  obtain htop | ⟨A, hA, hAL⟩ :=
    eq_top_or_exists_le_coatom (LieAlgebra.derivedSeries K L 1).toSubmodule
  · apply (hder.ne ?_).elim
    rw [← LieSubmodule.toSubmodule_inj]
    exact htop
  lift A to LieIdeal K L
  · intro x y hy
    exact hAL (LieSubmodule.lie_mem_lie
      (LieSubmodule.mem_top x) (LieSubmodule.mem_top y))
  obtain ⟨h, -, hh⟩ := SetLike.exists_of_lt hA.lt_top
  exact ⟨A, hA, hAL, h, hh⟩

private theorem adoCoatom_nontrivial
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (A : LieIdeal K L)
    (hder : (LieAlgebra.derivedSeries K L 1 : Submodule K L) ≤ A.toSubmodule)
    (hab : ¬ IsLieAbelian L) : Nontrivial A := by
  have hxy : ∃ x y : L, ⁅x, y⁆ ≠ 0 := by
    by_contra h
    apply hab
    constructor
    intro x y
    by_contra hxy
    exact h ⟨x, y, hxy⟩
  obtain ⟨x, y, hxy⟩ := hxy
  let a : A := ⟨⁅x, y⁆, hder (LieSubmodule.lie_mem_lie
    (LieSubmodule.mem_top x) (LieSubmodule.mem_top y))⟩
  exact ⟨⟨a, 0, fun ha => hxy (congrArg Subtype.val ha)⟩⟩

private theorem adoAeval_monic_mem_modWords
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {d : ℕ} (Q : Ideal (adoUEA K L)) [Q.IsTwoSided]
    (b : Module.Basis (Fin d) K L) (i : Fin d) (p : Polynomial K) (hp : p.Monic)
    (hrel : Polynomial.aeval (UniversalEnvelopingAlgebra.ι K (b i)) p ∈ Q) :
    (UniversalEnvelopingAlgebra.ι K (b i)) ^ p.natDegree ∈
      adoModWords Q b p.natDegree := by
  let x := UniversalEnvelopingAlgebra.ι K (b i)
  let n := p.natDegree
  change x ^ n ∈ adoModWords Q b n
  let r := ∑ j ∈ Finset.range n,
    Polynomial.C (p.coeff j) * Polynomial.X ^ j
  have hlow : Polynomial.aeval x r ∈
      Submodule.span K (adoWordsLt b n) := by
    dsimp [r]
    rw [map_sum]
    apply Submodule.sum_mem
    intro j hj
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    change p.coeff j • x ^ j ∈ Submodule.span K (adoWordsLt b n)
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨List.replicate j i, by simpa using (Finset.mem_range.mp hj), ?_⟩
    simp [x, adoWord]
  have hpas : p = Polynomial.X ^ n + r := by
    simpa [n, r] using hp.as_sum
  have heval : Polynomial.aeval x p =
      x ^ n + Polynomial.aeval x r := by
    rw [hpas, map_add, map_pow, Polynomial.aeval_X]
  have hx : x ^ n = Polynomial.aeval x p - Polynomial.aeval x r := by
    rw [heval]
    abel
  rw [hx]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left hrel)
    (Submodule.mem_sup_right hlow)

private theorem adoIdeal_exists_coatom
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (N : LieIdeal K L)
    (hderived : (LieAlgebra.derivedSeries K L 1 : Submodule K L) ≤ N.toSubmodule)
    (hN : N ≠ ⊤) :
    ∃ (A : LieIdeal K L), IsCoatom A.toSubmodule ∧ N ≤ A ∧
      ∃ h : L, h ∉ A := by
  have hN' : N.toSubmodule ≠ ⊤ := by
    intro h
    apply hN
    rw [← LieSubmodule.toSubmodule_inj]
    exact h
  obtain htop | ⟨A, hA, hNA⟩ := eq_top_or_exists_le_coatom N.toSubmodule
  · exact (hN' htop).elim
  lift A to LieIdeal K L
  · intro x y hy
    exact hNA (hderived (LieSubmodule.lie_mem_lie
      (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)))
  obtain ⟨h, -, hh⟩ := SetLike.exists_of_lt hA.lt_top
  exact ⟨A, hA, hNA, h, hh⟩

private theorem adoNilpotent_representation
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [LieRing.IsNilpotent L] :
    ∃ (n : ℕ) (ρ : L →ₗ⁅K⁆ Module.End K (Fin n → K)),
      Function.Injective ρ ∧ ∀ x, IsNilpotent (ρ x) := by
  classical
  by_cases hab : IsLieAbelian L
  · let _ : IsLieAbelian L := hab
    apply ado_transport_fin_nilpotent (adoAbelianShear (K := K) (L := L))
      adoAbelianShear_injective
    intro x
    refine ⟨2, ?_⟩
    rw [pow_two, adoAbelianShear_mul_eq_zero]
  · obtain ⟨A, hA, hder, h, hh⟩ :=
      adoNilpotent_exists_coatom (K := K) (L := L) hab
    let _ : Nontrivial A := adoCoatom_nontrivial (K := K) A hder hab
    have hfin : Module.finrank K A < Module.finrank K L := by
      rw [← finrank_top K L]
      exact Submodule.finrank_lt_finrank_of_lt hA.lt_top
    have hAincl : Function.Injective A.incl := fun x y hxy => Subtype.ext hxy
    let _ : LieRing.IsNilpotent A := hAincl.lieAlgebra_isNilpotent
    obtain ⟨n, ρ₀, hρ₀, hnil₀⟩ :=
      adoNilpotent_representation (K := K) (L := A)
    let V := Fin n → K
    let _ : LieRingModule A V := LieRingModule.compLieHom V ρ₀
    let _ : LieModule K A V := LieModule.compLieHom V ρ₀
    have hVnil : LieModule.IsNilpotent A V := by
      rw [LieModule.isNilpotent_iff_forall' (R := K)]
      intro a
      change IsNilpotent (ρ₀ a)
      exact hnil₀ a
    obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff K A V).mp hVnil
    let S : Set (adoUEA K A) := Set.range (UniversalEnvelopingAlgebra.ι K)
    let T : Ideal (adoUEA K A) := (TwoSidedIdeal.span S).asIdeal
    let Q : Ideal (adoUEA K A) := T ^ k
    have hgen (a : A) : UniversalEnvelopingAlgebra.ι K a ∈ T := by
      exact TwoSidedIdeal.mem_asIdeal.mpr
        (TwoSidedIdeal.subset_span ⟨a, rfl⟩)
    have hS : ∀ s ∈ S, ∀ j v, v ∈ (⊤ : LieIdeal K A).lcs V j →
        UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K A V) s v ∈
          (⊤ : LieIdeal K A).lcs V (j + 1) := by
      rintro _ ⟨a, rfl⟩ j v hv
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      change ⁅a, v⁆ ∈ (⊤ : LieIdeal K A).lcs V (j + 1)
      rw [LieIdeal.lcs_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) hv
    have hk' : (⊤ : LieIdeal K A).lcs V k = ⊥ := by
      rw [LieIdeal.lcs_top]
      exact hk
    have hQker :
        (Q : Submodule (adoUEA K A) (adoUEA K A)).restrictScalars K ≤
          LinearMap.ker (UniversalEnvelopingAlgebra.lift K ρ₀).toLinearMap := by
      have htoEnd : LieModule.toEnd K A V = ρ₀ := by rfl
      simpa only [Q, T, S, htoEnd] using
        (adoIdealPower_le_ker_lift (I := (⊤ : LieIdeal K A)) S hS k hk')
    let H : LieSubalgebra K L := adoLineSubalgebra (K := K) h
    have hc : IsCompl A.toSubmodule H.toSubmodule := by
      change IsCompl A.toSubmodule (K ∙ h)
      exact Submodule.isCompl_span_singleton_of_isCoatom_of_notMem hA hh
    let ψ : H →ₗ⁅K⁆ LieDerivation K A A := (adoIdealAd A).comp H.incl
    have hT (z : H) : ∀ u, adoExtendDerivation (ψ z) u ∈ T := by
      apply adoUEA_derivation_mem_ideal (adoExtendDerivation (ψ z))
        (adoExtendDerivation_mul (ψ z)) T
      intro a
      rw [adoExtendDerivation_ι]
      exact hgen ((ψ z) a)
    have hQ : ∀ z u, u ∈ Q → adoExtendDerivation (ψ z) u ∈ Q := by
      intro z u hu
      change adoExtendDerivation (ψ z) u ∈ T ^ k
      exact adoUEA_derivation_preserves_idealPower
        (adoExtendDerivation (ψ z)) (adoExtendDerivation_mul (ψ z))
        T (hT z) k hu
    let b := Module.finBasis K A
    let _ : NeZero (Module.finrank K A) := NeZero.of_pos Module.finrank_pos
    have hpow (i : Fin (Module.finrank K A)) :
        (UniversalEnvelopingAlgebra.ι K (b i)) ^ k ∈ adoModWords Q b k := by
      apply Submodule.mem_sup_left
      change (UniversalEnvelopingAlgebra.ι K (b i)) ^ k ∈ T ^ k
      exact Ideal.pow_mem_pow (hgen (b i)) k
    let qK := (Q : Submodule (adoUEA K A) (adoUEA K A)).restrictScalars K
    let _ : Module.Finite K (adoUEA K A ⧸ qK) :=
      adoQuotient_finite_of_power_relations Q b hpow
    let ρQ : (A ⋊⁅ψ⁆ H) →ₗ⁅K⁆ Module.End K (adoUEA K A ⧸ qK) :=
      adoQuotientRepresentation (adoSemidirectRepresentation ψ) qK
        (adoSemidirectRepresentation_preserves_ideal ψ Q hQ)
    let e : (A ⋊⁅ψ⁆ H) ≃ₗ⁅K⁆ L := adoSemidirectEquivOfIsCompl A H hc
    let ρL : L →ₗ⁅K⁆ Module.End K (adoUEA K A ⧸ qK) := ρQ.comp e.symm
    let hH : H := ⟨h, Submodule.mem_span_singleton_self h⟩
    have heA (a : A) : e.symm a.1 = (⟨a, 0⟩ : A ⋊⁅ψ⁆ H) := by
      apply e.toLinearEquiv.injective
      calc
        e.toLinearEquiv (e.symm.toLinearEquiv a.1) = a.1 :=
          e.apply_symm_apply a.1
        _ = e.toLinearEquiv (⟨a, 0⟩ : A ⋊⁅ψ⁆ H) := by
          change a.1 = a.1 + 0
          simp
    have heh : e.symm h = (⟨0, hH⟩ : A ⋊⁅ψ⁆ H) := by
      apply e.toLinearEquiv.injective
      calc
        e.toLinearEquiv (e.symm.toLinearEquiv h) = h :=
          e.apply_symm_apply h
        _ = e.toLinearEquiv (⟨0, hH⟩ : A ⋊⁅ψ⁆ H) := by
          change h = 0 + h
          simp
    let _ : LieRingModule L (adoUEA K A ⧸ qK) :=
      LieRingModule.compLieHom (adoUEA K A ⧸ qK) ρL
    let _ : LieModule K L (adoUEA K A ⧸ qK) :=
      LieModule.compLieHom (adoUEA K A ⧸ qK) ρL
    have hAnil : LieModule.IsNilpotent A (adoUEA K A ⧸ qK) := by
      rw [LieModule.isNilpotent_iff_forall' (R := K)]
      intro a
      change IsNilpotent (ρL a.1)
      have haQ := adoSemidirectQuotient_left_isNilpotent ψ Q hQ a k
        (show (UniversalEnvelopingAlgebra.ι K a) ^ k ∈ Q from
          Ideal.pow_mem_pow (hgen a) k)
      change IsNilpotent (ρQ (e.symm a.1))
      rw [heA]
      exact haQ
    have had : IsNilpotent (LieModule.toEnd K L L h) :=
      (LieModule.isNilpotent_iff_forall' (R := K)).mp
        (inferInstanceAs (LieRing.IsNilpotent L)) h
    have hD : IsNilpotent (ψ hH).toLinearMap := by
      change IsNilpotent (LieModule.toEnd K L A h)
      exact Module.End.isNilpotent.restrict (fun _ ha => A.lie_mem ha) had
    have hhnil : IsNilpotent (LieModule.toEnd K L (adoUEA K A ⧸ qK) h) := by
      change IsNilpotent (ρL h)
      have hhQ := adoSemidirectQuotient_right_isNilpotent ψ Q hQ hH hD
      change IsNilpotent (ρQ (e.symm h))
      rw [heh]
      exact hhQ
    have hLnil : LieModule.IsNilpotent L (adoUEA K A ⧸ qK) :=
      adoNilpotent_of_codim_one_extension A h
        (adoCoatom_decomp A hA h hh) hAnil hhnil
    let _ : IsLieAbelian H := adoLine_isLieAbelian h
    let σQ : (A ⋊⁅ψ⁆ H) →ₗ⁅K⁆ Module.End K (H × K) :=
      (adoAbelianShear (K := K) (L := H)).comp
        (LieAlgebra.SemiDirectSum.projr ψ)
    let σL : L →ₗ⁅K⁆ Module.End K (H × K) := σQ.comp e.symm
    let ρ := adoDirectSum ρL σL
    have hρ : Function.Injective ρ := by
      intro x y hxy
      have hzero : ρ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      obtain ⟨hleft, hright⟩ :=
        (adoDirectSum_eq_zero_iff ρL σL (x - y)).mp hzero
      let z := e.symm (x - y)
      have hzright : z.right = 0 := by
        apply adoAbelianShear_injective (K := K) (L := H)
        simpa [σL, σQ, z] using hright
      have hzleft : z.left = 0 := by
        apply adoSemidirectQuotient_faithful_left ψ ρ₀ hρ₀ Q hQker hQ
        change ρQ ⟨z.left, 0⟩ = 0
        have hz : z = (⟨z.left, 0⟩ : A ⋊⁅ψ⁆ H) := by
          ext <;> simp [hzright]
        change ρQ (e.symm (x - y)) = 0 at hleft
        change ρQ z = 0 at hleft
        rw [hz] at hleft
        exact hleft
      have hz : z = 0 := by ext <;> simp [hzleft, hzright]
      apply sub_eq_zero.mp
      have hez : e z = x - y := by
        dsimp [z]
        exact e.apply_symm_apply (x - y)
      calc
        x - y = e z := hez.symm
        _ = 0 := by rw [hz, map_zero]
    have hρnil : ∀ x, IsNilpotent (ρ x) := by
      intro x
      apply adoDirectSum_isNilpotent ρL σL
      · change IsNilpotent (LieModule.toEnd K L (adoUEA K A ⧸ qK) x)
        exact (LieModule.isNilpotent_iff_forall' (R := K)).mp hLnil x
      · refine ⟨2, ?_⟩
        rw [pow_two]
        change adoAbelianShear (K := K) (e.symm x).right *
          adoAbelianShear (K := K) (e.symm x).right = 0
        exact adoAbelianShear_mul_eq_zero _ _
    exact ado_transport_fin_nilpotent ρ hρ hρnil
termination_by Module.finrank K L
decreasing_by exact hfin

private theorem adoSolvable_representation
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [LieAlgebra.IsSolvable L]
    (N : LieIdeal K L) [LieRing.IsNilpotent N]
    (hderived : (LieAlgebra.derivedSeries K L 1 : Submodule K L) ≤ N.toSubmodule) :
    ∃ (n : ℕ) (ρ : L →ₗ⁅K⁆ Module.End K (Fin n → K)),
      Function.Injective ρ ∧ ∀ x : N, IsNilpotent (ρ x.1) := by
  classical
  by_cases hab : IsLieAbelian L
  · let _ : IsLieAbelian L := hab
    obtain ⟨n, ρ, hρ, hnil⟩ :=
      ado_transport_fin_nilpotent (adoAbelianShear (K := K) (L := L))
        adoAbelianShear_injective (fun x => ⟨2, by
          rw [pow_two, adoAbelianShear_mul_eq_zero]⟩)
    exact ⟨n, ρ, hρ, fun x => hnil x.1⟩
  · by_cases hN : N = ⊤
    · have hsurj : Function.Surjective N.incl := by
        intro x
        refine ⟨⟨x, ?_⟩, rfl⟩
        rw [hN]
        exact LieSubmodule.mem_top x
      let _ : LieRing.IsNilpotent L := hsurj.lieAlgebra_isNilpotent
      obtain ⟨n, ρ, hρ, hnil⟩ := adoNilpotent_representation (K := K) (L := L)
      exact ⟨n, ρ, hρ, fun x => hnil x.1⟩
    · obtain ⟨A, hA, hNA, h, hh⟩ :=
        adoIdeal_exists_coatom N hderived hN
      let _ : Nontrivial A := adoCoatom_nontrivial A
        (fun _ hx => hNA (hderived hx)) hab
      have hfin : Module.finrank K A < Module.finrank K L := by
        rw [← finrank_top K L]
        exact Submodule.finrank_lt_finrank_of_lt hA.lt_top
      let NA : LieIdeal K A := N.comap A.incl
      let fNA : NA →ₗ⁅K⁆ N :=
        { toLinearMap :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              map_add' := by intros; rfl
              map_smul' := by intros; rfl }
          map_lie' := by intros; rfl }
      have hfNA : Function.Injective fNA := by
        intro x y hxy
        exact Subtype.ext (Subtype.ext
          (congrArg (fun z : N => (z.1 : L)) hxy))
      let _ : LieRing.IsNilpotent NA := hfNA.lieAlgebra_isNilpotent
      have hderivedA :
          (LieAlgebra.derivedSeries K A 1 : Submodule K A) ≤ NA.toSubmodule := by
        intro x hx
        change x.1 ∈ N
        apply hderived
        apply LieIdeal.derivedSeries_map_le (f := A.incl) 1
        exact LieIdeal.mem_map hx
      obtain ⟨n, ρ₀, hρ₀, hnil₀⟩ :=
        adoSolvable_representation NA hderivedA
      let V := Fin n → K
      let _ : LieRingModule A V := LieRingModule.compLieHom V ρ₀
      let _ : LieModule K A V := LieModule.compLieHom V ρ₀
      have hVnil : LieModule.IsNilpotent NA V := by
        rw [LieModule.isNilpotent_iff_forall' (R := K)]
        intro x
        change IsNilpotent (ρ₀ x.1)
        exact hnil₀ x
      obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff K NA V).mp hVnil
      let b := Module.finBasis K A
      let p (i : Fin (Module.finrank K A)) : Polynomial K :=
        Polynomial.X * (ρ₀ (b i)).charpoly
      let rel (i : Fin (Module.finrank K A)) : adoUEA K A :=
        Polynomial.aeval (UniversalEnvelopingAlgebra.ι K (b i)) (p i)
      let S : Set (adoUEA K A) :=
        Set.range (fun x : NA => UniversalEnvelopingAlgebra.ι K x.1) ∪
          Set.range rel
      let T : Ideal (adoUEA K A) := (TwoSidedIdeal.span S).asIdeal
      let Q : Ideal (adoUEA K A) := T ^ k
      have hgenN (x : NA) : UniversalEnvelopingAlgebra.ι K x.1 ∈ T := by
        exact TwoSidedIdeal.mem_asIdeal.mpr
          (TwoSidedIdeal.subset_span (Set.mem_union_left _ ⟨x, rfl⟩))
      have hgenRel (i : Fin (Module.finrank K A)) : rel i ∈ T := by
        exact TwoSidedIdeal.mem_asIdeal.mpr
          (TwoSidedIdeal.subset_span (Set.mem_union_right _ ⟨i, rfl⟩))
      have hS : ∀ s ∈ S, ∀ j v, v ∈ NA.lcs V j →
          UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K A V) s v ∈
            NA.lcs V (j + 1) := by
        intro s hs
        rcases hs with hs | hs
        · obtain ⟨x, rfl⟩ := hs
          intro j v hv
          rw [UniversalEnvelopingAlgebra.lift_ι_apply]
          change ⁅x.1, v⁆ ∈ NA.lcs V (j + 1)
          rw [LieIdeal.lcs_succ]
          exact LieSubmodule.lie_mem_lie x.2 hv
        · obtain ⟨i, rfl⟩ := hs
          intro j v hv
          have hzero : UniversalEnvelopingAlgebra.lift K
              (LieModule.toEnd K A V) (rel i) = 0 := by
            dsimp [rel]
            rw [← Polynomial.aeval_algHom_apply,
              UniversalEnvelopingAlgebra.lift_ι_apply]
            change Polynomial.aeval (ρ₀ (b i)) (p i) = 0
            simp [p, LinearMap.aeval_self_charpoly]
          rw [hzero, LinearMap.zero_apply]
          exact (NA.lcs V (j + 1)).zero_mem
      have hk' : NA.lcs V k = ⊥ := by
        rw [← LieSubmodule.toSubmodule_inj, LieIdeal.coe_lcs_eq]
        exact congrArg LieSubmodule.toSubmodule hk
      have hQker :
          (Q : Submodule (adoUEA K A) (adoUEA K A)).restrictScalars K ≤
            LinearMap.ker (UniversalEnvelopingAlgebra.lift K ρ₀).toLinearMap := by
        have htoEnd : LieModule.toEnd K A V = ρ₀ := by rfl
        simpa only [Q, T, htoEnd] using
          (adoIdealPower_le_ker_lift NA S hS k hk')
      let H : LieSubalgebra K L := adoLineSubalgebra (K := K) h
      have hc : IsCompl A.toSubmodule H.toSubmodule := by
        change IsCompl A.toSubmodule (K ∙ h)
        exact Submodule.isCompl_span_singleton_of_isCoatom_of_notMem hA hh
      let ψ : H →ₗ⁅K⁆ LieDerivation K A A := (adoIdealAd A).comp H.incl
      have hT (z : H) : ∀ u, adoExtendDerivation (ψ z) u ∈ T := by
        apply adoUEA_derivation_mem_ideal (adoExtendDerivation (ψ z))
          (adoExtendDerivation_mul (ψ z)) T
        intro a
        rw [adoExtendDerivation_ι]
        have hza : (ψ z a).1 ∈ N := by
          apply hderived
          exact LieSubmodule.lie_mem_lie
            (LieSubmodule.mem_top z.1) (LieSubmodule.mem_top a.1)
        exact hgenN ⟨ψ z a, hza⟩
      have hQ : ∀ z u, u ∈ Q → adoExtendDerivation (ψ z) u ∈ Q := by
        intro z u hu
        change adoExtendDerivation (ψ z) u ∈ T ^ k
        exact adoUEA_derivation_preserves_idealPower
          (adoExtendDerivation (ψ z)) (adoExtendDerivation_mul (ψ z))
          T (hT z) k hu
      let B := k * (Module.finrank K V + 1)
      let _ : NeZero (Module.finrank K A) := NeZero.of_pos Module.finrank_pos
      have hp (i : Fin (Module.finrank K A)) : (p i).Monic := by
        exact Polynomial.monic_X.mul (LinearMap.charpoly_monic (ρ₀ (b i)))
      have hdegree (i : Fin (Module.finrank K A)) : (p i ^ k).natDegree = B := by
        rw [(hp i).natDegree_pow]
        simp [p, B, V, LinearMap.charpoly_natDegree,
          (LinearMap.charpoly_monic (ρ₀ (b i))).ne_zero]
      have hpow (i : Fin (Module.finrank K A)) :
          (UniversalEnvelopingAlgebra.ι K (b i)) ^ B ∈ adoModWords Q b B := by
        have hrelpow : Polynomial.aeval
            (UniversalEnvelopingAlgebra.ι K (b i)) (p i ^ k) ∈ Q := by
          rw [map_pow]
          exact Ideal.pow_mem_pow (hgenRel i) k
        have hm := adoAeval_monic_mem_modWords Q b i (p i ^ k)
          ((hp i).pow k) hrelpow
        rwa [hdegree i] at hm
      let qK := (Q : Submodule (adoUEA K A) (adoUEA K A)).restrictScalars K
      let _ : Module.Finite K (adoUEA K A ⧸ qK) :=
        adoQuotient_finite_of_power_relations Q b hpow
      let ρQ : (A ⋊⁅ψ⁆ H) →ₗ⁅K⁆ Module.End K (adoUEA K A ⧸ qK) :=
        adoQuotientRepresentation (adoSemidirectRepresentation ψ) qK
          (adoSemidirectRepresentation_preserves_ideal ψ Q hQ)
      let e : (A ⋊⁅ψ⁆ H) ≃ₗ⁅K⁆ L := adoSemidirectEquivOfIsCompl A H hc
      let ρL : L →ₗ⁅K⁆ Module.End K (adoUEA K A ⧸ qK) := ρQ.comp e.symm
      let _ : IsLieAbelian H := adoLine_isLieAbelian h
      let σQ : (A ⋊⁅ψ⁆ H) →ₗ⁅K⁆ Module.End K (H × K) :=
        (adoAbelianShear (K := K) (L := H)).comp
          (LieAlgebra.SemiDirectSum.projr ψ)
      let σL : L →ₗ⁅K⁆ Module.End K (H × K) := σQ.comp e.symm
      let ρ := adoDirectSum ρL σL
      have hρ : Function.Injective ρ := by
        intro x y hxy
        have hzero : ρ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
        obtain ⟨hleft, hright⟩ :=
          (adoDirectSum_eq_zero_iff ρL σL (x - y)).mp hzero
        let z := e.symm (x - y)
        have hzright : z.right = 0 := by
          apply adoAbelianShear_injective (K := K) (L := H)
          simpa [σL, σQ, z] using hright
        have hzleft : z.left = 0 := by
          apply adoSemidirectQuotient_faithful_left ψ ρ₀ hρ₀ Q hQker hQ
          change ρQ ⟨z.left, 0⟩ = 0
          have hz : z = (⟨z.left, 0⟩ : A ⋊⁅ψ⁆ H) := by
            ext <;> simp [hzright]
          change ρQ (e.symm (x - y)) = 0 at hleft
          change ρQ z = 0 at hleft
          rw [hz] at hleft
          exact hleft
        have hz : z = 0 := by ext <;> simp [hzleft, hzright]
        apply sub_eq_zero.mp
        have hez : e z = x - y := by
          dsimp [z]
          exact e.apply_symm_apply (x - y)
        calc
          x - y = e z := hez.symm
          _ = 0 := by rw [hz, map_zero]
      have hρnil : ∀ x : N, IsNilpotent (ρ x.1) := by
        intro x
        let a : A := ⟨x.1, hNA x.2⟩
        let xA : NA := ⟨a, x.2⟩
        have hea : e.symm x.1 = (⟨a, 0⟩ : A ⋊⁅ψ⁆ H) := by
          apply e.toLinearEquiv.injective
          calc
            e.toLinearEquiv (e.symm.toLinearEquiv x.1) = x.1 :=
              e.apply_symm_apply x.1
            _ = e.toLinearEquiv (⟨a, 0⟩ : A ⋊⁅ψ⁆ H) := by
              change x.1 = a.1 + 0
              simp [a]
        apply adoDirectSum_isNilpotent ρL σL
        · change IsNilpotent (ρQ (e.symm x.1))
          rw [hea]
          apply adoSemidirectQuotient_left_isNilpotent ψ Q hQ a k
          exact Ideal.pow_mem_pow (hgenN xA) k
        · refine ⟨2, ?_⟩
          rw [pow_two]
          change adoAbelianShear (K := K) (e.symm x.1).right *
            adoAbelianShear (K := K) (e.symm x.1).right = 0
          exact adoAbelianShear_mul_eq_zero _ _
      exact ado_transport_fin_nilpotent_on N ρ hρ hρnil
termination_by Module.finrank K L
decreasing_by exact hfin

/--
**Ado's theorem.** Every finite-dimensional Lie algebra $L$ over a field $K$ of
characteristic zero has a faithful finite-dimensional representation: there are a natural
number $n$ and an injective homomorphism of Lie algebras over $K$ from $L$ into the Lie algebra
of $K$-linear endomorphisms of $K^n$ with the commutator bracket.

Proves `Wanted` entry `ado`.

Proof: Following Tao's 2011 route, the nilpotent and solvable cases are proved by induction using
finite-dimensional quotients of universal enveloping algebras. The general case uses the Levi
decomposition and combines the resulting radical representation with the adjoint representation.

Source: I. D. Ado, Bull. Soc. Phys.-Math. Kazan 7 (1935) and 1947 char-zero theorem; Bourbaki, Lie
Groups and Lie Algebras; Lean states char-zero finite-dimensional version while modern theorem
extends to arbitrary fields.
-/
theorem ado
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] :
    ∃ (n : ℕ) (ρ : L →ₗ⁅K⁆ Module.End K (Fin n → K)),
      Function.Injective ρ := by
  classical
  let R : LieIdeal K L := LieAlgebra.radical K L
  let J : LieIdeal K L := adoCommutatorIdeal R
  let _ : LieRing.IsNilpotent J := adoCommutator_isNilpotent R
  let N : LieIdeal K L := J + LieAlgebra.center K L
  let _ : LieRing.IsNilpotent N := adoAdd_center_isNilpotent J
  let NR : LieIdeal K R := N.comap R.incl
  let fNR : NR →ₗ⁅K⁆ N :=
    { toLinearMap :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      map_lie' := by intros; rfl }
  have hfNR : Function.Injective fNR := by
    intro x y hxy
    exact Subtype.ext (Subtype.ext
      (congrArg (fun z : N => (z.1 : L)) hxy))
  let _ : LieRing.IsNilpotent NR := hfNR.lieAlgebra_isNilpotent
  have hderivedR :
      (LieAlgebra.derivedSeries K R 1 : Submodule K R) ≤ NR.toSubmodule := by
    intro x hx
    change x.1 ∈ N
    have hxmap : R.incl x ∈ (LieAlgebra.derivedSeries K R 1).map R.incl :=
      LieIdeal.mem_map hx
    rw [R.derivedSeries_eq_derivedSeriesOfIdeal_map,
      LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero] at hxmap
    exact Submodule.mem_sup_left (LieSubmodule.mono_lie le_top le_rfl hxmap)
  obtain ⟨m, ρ₀, hρ₀, hnil₀⟩ :=
    adoSolvable_representation NR hderivedR
  let V := Fin m → K
  let _ : LieRingModule R V := LieRingModule.compLieHom V ρ₀
  let _ : LieModule K R V := LieModule.compLieHom V ρ₀
  have hVnil : LieModule.IsNilpotent NR V := by
    rw [LieModule.isNilpotent_iff_forall' (R := K)]
    intro x
    change IsNilpotent (ρ₀ x.1)
    exact hnil₀ x
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff K NR V).mp hVnil
  let b := Module.finBasis K R
  let p (i : Fin (Module.finrank K R)) : Polynomial K :=
    Polynomial.X * (ρ₀ (b i)).charpoly
  let rel (i : Fin (Module.finrank K R)) : adoUEA K R :=
    Polynomial.aeval (UniversalEnvelopingAlgebra.ι K (b i)) (p i)
  let G : Set (adoUEA K R) :=
    Set.range (fun x : NR => UniversalEnvelopingAlgebra.ι K x.1) ∪
      Set.range rel
  let T : Ideal (adoUEA K R) := (TwoSidedIdeal.span G).asIdeal
  let Q : Ideal (adoUEA K R) := T ^ k
  have hgenN (x : NR) : UniversalEnvelopingAlgebra.ι K x.1 ∈ T := by
    exact TwoSidedIdeal.mem_asIdeal.mpr
      (TwoSidedIdeal.subset_span (Set.mem_union_left _ ⟨x, rfl⟩))
  have hgenRel (i : Fin (Module.finrank K R)) : rel i ∈ T := by
    exact TwoSidedIdeal.mem_asIdeal.mpr
      (TwoSidedIdeal.subset_span (Set.mem_union_right _ ⟨i, rfl⟩))
  have hG : ∀ s ∈ G, ∀ j v, v ∈ NR.lcs V j →
      UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K R V) s v ∈
        NR.lcs V (j + 1) := by
    intro s hs
    rcases hs with hs | hs
    · obtain ⟨x, rfl⟩ := hs
      intro j v hv
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      change ⁅x.1, v⁆ ∈ NR.lcs V (j + 1)
      rw [LieIdeal.lcs_succ]
      exact LieSubmodule.lie_mem_lie x.2 hv
    · obtain ⟨i, rfl⟩ := hs
      intro j v hv
      have hzero : UniversalEnvelopingAlgebra.lift K
          (LieModule.toEnd K R V) (rel i) = 0 := by
        dsimp [rel]
        rw [← Polynomial.aeval_algHom_apply,
          UniversalEnvelopingAlgebra.lift_ι_apply]
        change Polynomial.aeval (ρ₀ (b i)) (p i) = 0
        simp [p, LinearMap.aeval_self_charpoly]
      rw [hzero, LinearMap.zero_apply]
      exact (NR.lcs V (j + 1)).zero_mem
  have hk' : NR.lcs V k = ⊥ := by
    rw [← LieSubmodule.toSubmodule_inj, LieIdeal.coe_lcs_eq]
    exact congrArg LieSubmodule.toSubmodule hk
  have hQker :
      (Q : Submodule (adoUEA K R) (adoUEA K R)).restrictScalars K ≤
        LinearMap.ker (UniversalEnvelopingAlgebra.lift K ρ₀).toLinearMap := by
    have htoEnd : LieModule.toEnd K R V = ρ₀ := by rfl
    simpa only [Q, T, htoEnd] using
      (adoIdealPower_le_ker_lift NR G hG k hk')
  obtain ⟨C, -, hsum, hinter⟩ :=
    MathlibExt.Algebra.Lie.LandmarkWanted.levi_decomposition (K := K) (L := L)
  have hc : IsCompl R.toSubmodule C.toSubmodule := by
    constructor
    · rw [disjoint_iff]
      exact hinter
    · rw [codisjoint_iff]
      change (LieAlgebra.radical K L).toSubmodule ⊔ C.toSubmodule = ⊤
      simpa only [Submodule.add_eq_sup,
        LieIdeal.toLieSubalgebra_toSubmodule] using hsum
  let ψ : C →ₗ⁅K⁆ LieDerivation K R R := (adoIdealAd R).comp C.incl
  have hT (z : C) : ∀ u, adoExtendDerivation (ψ z) u ∈ T := by
    apply adoUEA_derivation_mem_ideal (adoExtendDerivation (ψ z))
      (adoExtendDerivation_mul (ψ z)) T
    intro a
    rw [adoExtendDerivation_ι]
    have hza : (ψ z a).1 ∈ N := by
      apply Submodule.mem_sup_left
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top z.1) a.2
    exact hgenN ⟨ψ z a, hza⟩
  have hQ : ∀ z u, u ∈ Q → adoExtendDerivation (ψ z) u ∈ Q := by
    intro z u hu
    change adoExtendDerivation (ψ z) u ∈ T ^ k
    exact adoUEA_derivation_preserves_idealPower
      (adoExtendDerivation (ψ z)) (adoExtendDerivation_mul (ψ z))
      T (hT z) k hu
  let B := k * (Module.finrank K V + 1)
  have hp (i : Fin (Module.finrank K R)) : (p i).Monic := by
    exact Polynomial.monic_X.mul (LinearMap.charpoly_monic (ρ₀ (b i)))
  have hdegree (i : Fin (Module.finrank K R)) : (p i ^ k).natDegree = B := by
    rw [(hp i).natDegree_pow]
    simp [p, B, V, LinearMap.charpoly_natDegree,
      (LinearMap.charpoly_monic (ρ₀ (b i))).ne_zero]
  have hpow (i : Fin (Module.finrank K R)) :
      (UniversalEnvelopingAlgebra.ι K (b i)) ^ B ∈ adoModWords Q b B := by
    have hrelpow : Polynomial.aeval
        (UniversalEnvelopingAlgebra.ι K (b i)) (p i ^ k) ∈ Q := by
      rw [map_pow]
      exact Ideal.pow_mem_pow (hgenRel i) k
    have hm := adoAeval_monic_mem_modWords Q b i (p i ^ k)
      ((hp i).pow k) hrelpow
    rwa [hdegree i] at hm
  let qK := (Q : Submodule (adoUEA K R) (adoUEA K R)).restrictScalars K
  let _ : Module.Finite K (adoUEA K R ⧸ qK) :=
    adoQuotient_finite_of_power_relations Q b hpow
  let ρQ : (R ⋊⁅ψ⁆ C) →ₗ⁅K⁆ Module.End K (adoUEA K R ⧸ qK) :=
    adoQuotientRepresentation (adoSemidirectRepresentation ψ) qK
      (adoSemidirectRepresentation_preserves_ideal ψ Q hQ)
  let e : (R ⋊⁅ψ⁆ C) ≃ₗ⁅K⁆ L := adoSemidirectEquivOfIsCompl R C hc
  let ρL : L →ₗ⁅K⁆ Module.End K (adoUEA K R ⧸ qK) := ρQ.comp e.symm
  have hcenter : ∀ x : L, x ∈ LieAlgebra.center K L → ρL x = 0 → x = 0 := by
    intro x hx hxzero
    let r : R := ⟨x, LieAlgebra.center_le_radical K L hx⟩
    have her : e.symm x = (⟨r, 0⟩ : R ⋊⁅ψ⁆ C) := by
      apply e.toLinearEquiv.injective
      calc
        e.toLinearEquiv (e.symm.toLinearEquiv x) = x := e.apply_symm_apply x
        _ = e.toLinearEquiv (⟨r, 0⟩ : R ⋊⁅ψ⁆ C) := by
          change x = r.1 + 0
          simp [r]
    have hr : r = 0 := by
      apply adoSemidirectQuotient_faithful_left ψ ρ₀ hρ₀ Q hQker hQ
      change ρQ ⟨r, 0⟩ = 0
      change ρQ (e.symm x) = 0 at hxzero
      rwa [her] at hxzero
    exact congrArg Subtype.val hr
  exact ado_transport_fin
    (adoDirectSum ρL (LieModule.toEnd K L L))
    (ado_faithful_of_faithful_on_center ρL hcenter)

end MathlibExt.Algebra.Lie.LandmarkWanted

/-! ## Step H2 tail: the Lie algebra of structure constants, then Ado's theorem.

H2 asks for a matrix representation of the Lie algebra with structure constants `c` in which the
nonzero vector `x` acts nontrivially. We put on the coordinate space `Fin n → K` the bracket
`⁅u, v⁆ₖ = ∑ᵢ ∑ⱼ uᵢ vⱼ cᵢⱼᵏ`, check the Lie ring axioms from the hypotheses of H2, and apply
the vendored Ado theorem `MathlibExt.Algebra.Lie.LandmarkWanted.ado` (faithful representation
`ρ`), then take `LinearMap.toMatrix'` of `ρ` on the basis vectors. -/

open scoped BigOperators

namespace OMA.Mo514728H2

/-- The structure-constant hypotheses of step H2, bundled. -/
class ScHyp (K : Type) [Field K] (n : ℕ) (c : Fin n → Fin n → Fin n → K) : Prop where
  ii : ∀ i k, c i i k = 0
  sk : ∀ i j k, -(c j i k) = c i j k
  jc : ∀ i j k l, (∑ t, c j k t * c i t l) = (∑ t, c i j t * c t k l) + ∑ t, c i k t * c j t l

/-- The coordinate space `Fin n → K`, regarded as a Lie algebra with bracket given by `c`.
It is a type synonym, so that the root's local `Ring → LieRing` instance does not apply to it. -/
def ScVec (K : Type) [Field K] (n : ℕ) (c : Fin n → Fin n → Fin n → K) : Type := Fin n → K

/-- The bilinear bracket on coordinates: `⁅u, v⁆ₖ = ∑ᵢ ∑ⱼ uᵢ vⱼ cᵢⱼᵏ`. -/
def scBr {K : Type} [Field K] {n : ℕ} (c : Fin n → Fin n → Fin n → K) (u v : Fin n → K) :
    Fin n → K :=
  fun k => ∑ i, ∑ j, u i * v j * c i j k

/-- The basis vector `eᵢ` of the coordinate space. -/
def scE (K : Type) [Field K] (n : ℕ) (c : Fin n → Fin n → Fin n → K) (i : Fin n) :
    ScVec K n c :=
  (Pi.single i 1 : Fin n → K)

instance scAddCommGroup {K : Type} [Field K] {n : ℕ} (c : Fin n → Fin n → Fin n → K) :
    AddCommGroup (ScVec K n c) :=
  inferInstanceAs (AddCommGroup (Fin n → K))

instance scModule {K : Type} [Field K] {n : ℕ} (c : Fin n → Fin n → Fin n → K) :
    Module K (ScVec K n c) :=
  inferInstanceAs (Module K (Fin n → K))

instance scFinite {K : Type} [Field K] {n : ℕ} (c : Fin n → Fin n → Fin n → K) :
    Module.Finite K (ScVec K n c) :=
  inferInstanceAs (Module.Finite K (Fin n → K))

theorem scBr_add_left {K : Type} [Field K] {n : ℕ} (c : Fin n → Fin n → Fin n → K)
    (u v w : Fin n → K) : scBr c (u + v) w = scBr c u w + scBr c v w := by
  funext k
  simp only [scBr, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem scBr_add_right {K : Type} [Field K] {n : ℕ} (c : Fin n → Fin n → Fin n → K)
    (u v w : Fin n → K) : scBr c u (v + w) = scBr c u v + scBr c u w := by
  funext k
  simp only [scBr, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem scBr_smul_right {K : Type} [Field K] {n : ℕ} (c : Fin n → Fin n → Fin n → K)
    (u v : Fin n → K) (t : K) : scBr c u (t • v) = t • scBr c u v := by
  funext k
  simp only [scBr, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Alternating property: `⁅u, u⁆ = 0`, from the skew hypothesis (the sum equals its negative). -/
theorem scBr_self {K : Type} [Field K] [CharZero K] {n : ℕ} {c : Fin n → Fin n → Fin n → K}
    (h : ScHyp K n c) (u : Fin n → K) : scBr c u u = 0 := by
  funext k
  have hS : (∑ i, ∑ j, u i * u j * c i j k) = -(∑ i, ∑ j, u i * u j * c i j k) := by
    calc (∑ i, ∑ j, u i * u j * c i j k)
        = ∑ j, ∑ i, u i * u j * c i j k := Finset.sum_comm
      _ = ∑ i, ∑ j, u j * u i * c j i k := rfl
      _ = ∑ i, ∑ j, -(u i * u j * c i j k) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            linear_combination (-(u i * u j)) * h.sk i j k
      _ = -(∑ i, ∑ j, u i * u j * c i j k) := by
          simp only [Finset.sum_neg_distrib]
  have h2 : (2 : K) * (∑ i, ∑ j, u i * u j * c i j k) = 0 := by
    linear_combination hS
  have hS0 : (∑ i, ∑ j, u i * u j * c i j k) = 0 :=
    (mul_eq_zero.mp h2).resolve_left (by norm_num)
  simpa [scBr] using hS0

/-- Reordering four nested sums: `(i, j, a, b) ↦ (i, a, b, j)`. -/
theorem sum4_swap {K : Type} [AddCommMonoid K] {n : ℕ}
    (F : Fin n → Fin n → Fin n → Fin n → K) :
    (∑ i, ∑ j, ∑ a, ∑ b, F i j a b) = ∑ i, ∑ a, ∑ b, ∑ j, F i j a b := by
  refine Finset.sum_congr rfl fun i _ => ?_
  calc (∑ j, ∑ a, ∑ b, F i j a b) = ∑ a, ∑ j, ∑ b, F i j a b := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ j, F i j a b := Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- Reordering four nested sums: `(p, q, r, s) ↦ (r, s, q, p)`. -/
theorem sum4_rev {K : Type} [AddCommMonoid K] {n : ℕ}
    (F : Fin n → Fin n → Fin n → Fin n → K) :
    (∑ p, ∑ q, ∑ r, ∑ s, F p q r s) = ∑ r, ∑ s, ∑ q, ∑ p, F p q r s := by
  calc (∑ p, ∑ q, ∑ r, ∑ s, F p q r s)
      = ∑ p, ∑ r, ∑ q, ∑ s, F p q r s := Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ r, ∑ p, ∑ q, ∑ s, F p q r s := Finset.sum_comm
    _ = ∑ r, ∑ p, ∑ s, ∑ q, F p q r s :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ r, ∑ s, ∑ p, ∑ q, F p q r s := Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ r, ∑ s, ∑ q, ∑ p, F p q r s :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => Finset.sum_comm

/-- Reordering four nested sums: `(a, b, i, j) ↦ (i, a, j, b)`. -/
theorem sum4_iaj {K : Type} [AddCommMonoid K] {n : ℕ}
    (F : Fin n → Fin n → Fin n → Fin n → K) :
    (∑ a, ∑ b, ∑ i, ∑ j, F a b i j) = ∑ i, ∑ a, ∑ j, ∑ b, F a b i j := by
  calc (∑ a, ∑ b, ∑ i, ∑ j, F a b i j)
      = ∑ a, ∑ i, ∑ b, ∑ j, F a b i j := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, ∑ j, F a b i j := Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, F a b i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem canonL {K : Type} [Field K] {n : ℕ} (c : Fin n → Fin n → Fin n → K)
    (u v w : Fin n → K) (l : Fin n) :
    scBr c u (scBr c v w) l = ∑ x, ∑ y, ∑ z, ∑ t, u x * v y * w z * (c y z t * c x t l) := by
  simp only [scBr, Finset.mul_sum, Finset.sum_mul]
  refine (sum4_swap _).trans ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
  ring

theorem canon1 {K : Type} [Field K] {n : ℕ} (c : Fin n → Fin n → Fin n → K)
    (u v w : Fin n → K) (l : Fin n) :
    scBr c (scBr c u v) w l = ∑ x, ∑ y, ∑ z, ∑ t, u x * v y * w z * (c x y t * c t z l) := by
  simp only [scBr, Finset.mul_sum, Finset.sum_mul]
  refine (sum4_rev _).trans ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
  ring

theorem canon2 {K : Type} [Field K] {n : ℕ} (c : Fin n → Fin n → Fin n → K)
    (u v w : Fin n → K) (l : Fin n) :
    scBr c v (scBr c u w) l = ∑ x, ∑ y, ∑ z, ∑ t, u x * v y * w z * (c x z t * c y t l) := by
  simp only [scBr, Finset.mul_sum, Finset.sum_mul]
  refine (sum4_iaj _).trans ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
  ring

/-- The Jacobi identity, pointwise in the free indices `x y z` (the coordinate form of H2's
Jacobi hypothesis, multiplied by the common scalar `P`). -/
theorem jac_pointwise {K : Type} [Field K] {n : ℕ} {c : Fin n → Fin n → Fin n → K}
    (h : ScHyp K n c) (P : K) (x y z l : Fin n) :
    (∑ t, P * (c y z t * c x t l)) =
      (∑ t, P * (c x y t * c t z l)) + ∑ t, P * (c x z t * c y t l) := by
  simp only [← Finset.mul_sum]
  rw [h.jc x y z l, mul_add]

/-- Leibniz (Jacobi) identity for the bracket of structure constants. -/
theorem scBr_leibniz {K : Type} [Field K] {n : ℕ} {c : Fin n → Fin n → Fin n → K}
    (h : ScHyp K n c) (u v w : Fin n → K) :
    scBr c u (scBr c v w) = scBr c (scBr c u v) w + scBr c v (scBr c u w) := by
  funext l
  rw [Pi.add_apply, canonL c u v w l, canon1 c u v w l, canon2 c u v w l]
  calc (∑ x, ∑ y, ∑ z, ∑ t, u x * v y * w z * (c y z t * c x t l))
      = ∑ x, ∑ y, ∑ z, ((∑ t, u x * v y * w z * (c x y t * c t z l))
          + ∑ t, u x * v y * w z * (c x z t * c y t l)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun z _ => jac_pointwise h (u x * v y * w z) x y z l
    _ = (∑ x, ∑ y, ∑ z, ∑ t, u x * v y * w z * (c x y t * c t z l))
          + ∑ x, ∑ y, ∑ z, ∑ t, u x * v y * w z * (c x z t * c y t l) := by
        simp only [Finset.sum_add_distrib]

/-- The Lie ring structure of the coordinate space with structure constants `c`. -/
instance scLieRing {K : Type} [Field K] [CharZero K] {n : ℕ}
    (c : Fin n → Fin n → Fin n → K) [h : ScHyp K n c] : LieRing (ScVec K n c) where
  toAddCommGroup := scAddCommGroup c
  toBracket := ⟨fun u v => (scBr c u v : ScVec K n c)⟩
  add_lie := fun x y z => scBr_add_left c x y z
  lie_add := fun x y z => scBr_add_right c x y z
  lie_self := fun x => scBr_self h x
  leibniz_lie := fun x y z => scBr_leibniz h x y z

/-- The Lie algebra structure over `K`. -/
instance scLieAlgebra {K : Type} [Field K] [CharZero K] {n : ℕ}
    (c : Fin n → Fin n → Fin n → K) [ScHyp K n c] : LieAlgebra K (ScVec K n c) where
  toModule := scModule c
  lie_smul := fun t x y => scBr_smul_right c x y t

theorem scE_sum {K : Type} [Field K] {n : ℕ} (x : Fin n → K) :
    (∑ i, x i • (Pi.single i 1 : Fin n → K)) = x := by
  funext l
  simp [Finset.sum_apply, Pi.single_apply]

theorem scBr_single {K : Type} [Field K] {n : ℕ} (c : Fin n → Fin n → Fin n → K)
    (i j : Fin n) : scBr c (Pi.single i 1) (Pi.single j 1) = fun k => c i j k := by
  funext k
  simp [scBr, Pi.single_apply]

end OMA.Mo514728H2

theorem OMA.solution : OMA.R_mo_514728_R1.H2 := by
  unfold OMA.R_mo_514728_R1.H2
  intro K _ _ n c x hii hsk hjc hx _hsp
  have hH : OMA.Mo514728H2.ScHyp K n c := ⟨hii, hsk, hjc⟩
  obtain ⟨m, ρ, hρ⟩ := MathlibExt.Algebra.Lie.LandmarkWanted.ado (K := K)
    (L := OMA.Mo514728H2.ScVec K n c)
  have hxs : (∑ i, x i • OMA.Mo514728H2.scE K n c i) = (x : OMA.Mo514728H2.ScVec K n c) :=
    OMA.Mo514728H2.scE_sum x
  refine ⟨m, fun i => LinearMap.toMatrix' (ρ (OMA.Mo514728H2.scE K n c i)), ?_, ?_⟩
  · try dsimp only
    intro h0
    have h1 : LinearMap.toMatrix' (ρ (x : OMA.Mo514728H2.ScVec K n c)) = 0 := by
      rw [← hxs]
      simp only [map_sum, map_smul]
      exact h0
    have h2 : ρ (x : OMA.Mo514728H2.ScVec K n c) = 0 :=
      LinearMap.toMatrix'.injective (by rw [h1, map_zero])
    exact hx (hρ (show ρ (x : OMA.Mo514728H2.ScVec K n c) = ρ 0 by rw [h2, map_zero]))
  · try dsimp only
    intro i j
    have hbr : (∑ k, c i j k • OMA.Mo514728H2.scE K n c k) =
        ⁅OMA.Mo514728H2.scE K n c i, OMA.Mo514728H2.scE K n c j⁆ := by
      show (∑ k, c i j k • (Pi.single k 1 : Fin n → K)) =
        OMA.Mo514728H2.scBr c (Pi.single i 1) (Pi.single j 1)
      rw [OMA.Mo514728H2.scBr_single]
      funext l
      simp [Finset.sum_apply, Pi.single_apply]
    calc (∑ k, c i j k • LinearMap.toMatrix' (ρ (OMA.Mo514728H2.scE K n c k)))
        = LinearMap.toMatrix' (ρ (∑ k, c i j k • OMA.Mo514728H2.scE K n c k)) := by
          simp only [map_sum, map_smul]
      _ = LinearMap.toMatrix' (ρ ⁅OMA.Mo514728H2.scE K n c i, OMA.Mo514728H2.scE K n c j⁆) := by
          rw [hbr]
      _ = LinearMap.toMatrix' ⁅ρ (OMA.Mo514728H2.scE K n c i),
            ρ (OMA.Mo514728H2.scE K n c j)⁆ := by
          rw [LieHom.map_lie]
      _ = LinearMap.toMatrix'
            (ρ (OMA.Mo514728H2.scE K n c i) * ρ (OMA.Mo514728H2.scE K n c j)
              - ρ (OMA.Mo514728H2.scE K n c j) * ρ (OMA.Mo514728H2.scE K n c i)) := by
          rw [LieRing.of_associative_ring_bracket]
      _ = LinearMap.toMatrix' (ρ (OMA.Mo514728H2.scE K n c i))
            * LinearMap.toMatrix' (ρ (OMA.Mo514728H2.scE K n c j))
            - LinearMap.toMatrix' (ρ (OMA.Mo514728H2.scE K n c j))
            * LinearMap.toMatrix' (ρ (OMA.Mo514728H2.scE K n c i)) := by
          simp only [map_sub, LinearMap.toMatrix'_mul]
