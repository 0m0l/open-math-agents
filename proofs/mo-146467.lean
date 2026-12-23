import OMAStatements.S_mo_146467
import Mathlib

namespace OMA.P_mo_146467

open Filter Topology Set
open scoped RightActions

noncomputable section

private abbrev Row := ℝ →₀ ℤ
private abbrev Rows := ℝ → Row
private abbrev Source := TrivSqZeroExt ℤ Rows
private abbrev MatrixValues := ℝ → ℝ → ℤ
private abbrev Target := TrivSqZeroExt ℤ MatrixValues

local instance : UniformSpace Row := ⊥
local instance : DiscreteUniformity Row := inferInstanceAs (@DiscreteUniformity Row ⊥)
local instance : ContinuousSMul ℤ Row := ⟨continuous_of_discreteTopology⟩
local instance : ContinuousSMul ℤᵐᵒᵖ Row := ⟨continuous_of_discreteTopology⟩

private theorem continuous_scalar : Continuous (fun x : Source => x.fst) :=
  continuous_fst

private theorem continuous_row (i : ℝ) : Continuous (fun x : Source => x.snd i) :=
  (continuous_apply i).comp continuous_snd

private theorem source_complete :
    @CompleteSpace Source (IsTopologicalAddGroup.rightUniformSpace Source) := by
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  infer_instance

private theorem source_t2 : T2Space Source :=
  inferInstanceAs (T2Space (ℤ × Rows))

/-- Fixing the scalar and any finitely many rows to zero defines an ideal. -/
private def zeroRows (s : Set ℝ) : Ideal Source where
  carrier := {x | x.fst = 0 ∧ ∀ i ∈ s, x.snd i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hxs⟩ ⟨hy, hys⟩
    exact ⟨by simp [hx, hy], fun i hi => by simp [hxs i hi, hys i hi]⟩
  smul_mem' := by
    rintro x y ⟨hy, hys⟩
    change (x * y).fst = 0 ∧ ∀ i ∈ s, (x * y).snd i = 0
    exact ⟨by simp [hy], fun i hi => by
      simp [TrivSqZeroExt.snd_mul, Pi.smul_apply, hys i hi, hy]⟩

private theorem source_basis :
    (𝓝 (0 : Source)).HasBasis Set.Finite (fun s : Set ℝ => (zeroRows s : Set Source)) := by
  have hRows : (𝓝 (0 : Rows)).HasBasis Set.Finite
      (fun s : Set ℝ => {a : Rows | ∀ i ∈ s, a i = 0}) := by
    rw [nhds_pi]
    simpa only [nhds_discrete, Pi.zero_apply] using (Filter.hasBasis_pi_pure (0 : Rows))
  rw [TrivSqZeroExt.nhds_def, TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero,
    nhds_discrete, ← principal_singleton]
  exact hRows.principal_prod {0}

private theorem source_linear : IsLinearTopology Source Source :=
  IsLinearTopology.mk_of_hasBasis Source source_basis

/-- The edge value sees only the two rows at its endpoints. -/
private def edge : Rows →ₗ[ℤ] MatrixValues where
  toFun a i j := a i j - a j i
  map_add' a b := by
    ext i j
    simp only [Pi.add_apply, Finsupp.add_apply]
    ring
  map_smul' c a := by
    ext i j
    simp [Pi.smul_apply, Finsupp.smul_apply, mul_sub]

private def edgeHom : Source →+* Target :=
  (TrivSqZeroExt.map edge).toRingHom

private def edgeIdeal : Ideal Source := RingHom.ker edgeHom

private theorem edge_hom_eq (x y : Source) :
    edgeHom x = edgeHom y ↔ x.fst = y.fst ∧ edge x.snd = edge y.snd := by
  constructor
  · intro h
    exact ⟨by simpa [edgeHom] using congrArg TrivSqZeroExt.fst h,
      by simpa [edgeHom] using congrArg TrivSqZeroExt.snd h⟩
  · rintro ⟨h₁, h₂⟩
    exact TrivSqZeroExt.ext (by simpa [edgeHom] using h₁) (by simpa [edgeHom] using h₂)

private theorem edge_eval (a : Rows) (i j : ℝ) :
    edge a i j = a i j - a j i := rfl

private theorem edge_continuous (i j : ℝ) :
    Continuous (fun x : Source => edge x.snd i j) := by
  rw [show (fun x : Source => edge x.snd i j) =
    (fun x : Source => x.snd i j - x.snd j i) from rfl]
  exact Continuous.sub
    ((continuous_of_discreteTopology (f := fun a : Row => a j)).comp (continuous_row i))
    ((continuous_of_discreteTopology (f := fun a : Row => a i)).comp (continuous_row j))

private theorem edgeIdeal_closed : IsClosed (edgeIdeal : Set Source) := by
  have h : (edgeIdeal : Set Source) =
      {x | x.fst = 0} ∩ ⋂ i : ℝ, ⋂ j : ℝ, {x | edge x.snd i j = 0} := by
    ext x
    have hx : edgeHom x = 0 ↔ x.fst = 0 ∧ ∀ i j, edge x.snd i j = 0 := by
      rw [← map_zero edgeHom, edge_hom_eq]
      simp [funext_iff]
    simp [edgeIdeal, hx]
  rw [h]
  exact (isClosed_eq continuous_scalar continuous_const).inter
    (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (edge_continuous i j) continuous_const)

private noncomputable def quotientEdge : Source ⧸ edgeIdeal →+* Target :=
  Ideal.Quotient.lift edgeIdeal edgeHom (fun _ hx => RingHom.mem_ker.mp hx)

private theorem quotientEdge_mk (x : Source) :
    quotientEdge (Ideal.Quotient.mk edgeIdeal x) = edgeHom x :=
  Ideal.Quotient.lift_mk edgeIdeal edgeHom _

private theorem quotient_eval_continuous (i j : ℝ) :
    Continuous (fun x : Source ⧸ edgeIdeal => (quotientEdge x).snd i j) := by
  apply (QuotientRing.isOpenQuotientMap_mk edgeIdeal).isQuotientMap.continuous_iff.mpr
  simpa [Function.comp_def, quotientEdge_mk, edgeHom] using edge_continuous i j

/-- Move every edge contribution from a row in s to the other endpoint. -/
private noncomputable def moveRows (s : Finset ℝ) (a : Rows) : Rows := by
  classical
  exact fun i => if i ∈ s then 0 else a i - ∑ j ∈ s, Finsupp.single j (a j i)

private theorem moveRows_eval (s : Finset ℝ) (a : Rows) (i j : ℝ) :
    moveRows s a i j = if i ∈ s then 0 else if j ∈ s then a i j - a j i else a i j := by
  classical
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [moveRows, hi, hj, Finsupp.single_apply]

private theorem moveRows_preserves (s : Finset ℝ) (a : Rows)
    (h : ∀ i ∈ s, ∀ j ∈ s, edge a i j = 0) :
    edge (moveRows s a) = edge a := by
  classical
  ext i j
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [edge_eval, moveRows_eval, hi, hj, h i]

/-- Each finite stage realizes all edges with both endpoints in its finite index set. -/
private noncomputable def stage (s : Finset ℝ) : Rows := by
  classical
  exact fun i => if i ∈ s then ∑ j ∈ s, Finsupp.single j (if i < j then 1 else 0) else 0

private theorem stage_eval (s : Finset ℝ) {i j : ℝ} (hi : i ∈ s) (hj : j ∈ s) :
    stage s i j = if i < j then 1 else 0 := by
  classical
  rw [stage]
  simp [hi, hj, Finset.sum_apply', Finsupp.single_apply]

private theorem stage_edge (s : Finset ℝ) {i j : ℝ} (hi : i ∈ s) (hj : j ∈ s) :
    edge (stage s) i j = (if i < j then 1 else 0) - (if j < i then 1 else 0) := by
  rw [edge_eval, stage_eval s hi hj, stage_eval s hj hi]

private noncomputable def approximation (s : Finset ℝ) : Source ⧸ edgeIdeal :=
  Ideal.Quotient.mk edgeIdeal (TrivSqZeroExt.inr (stage s))

private theorem approximations_close (s t u : Finset ℝ) (ht : s ⊆ t) (hu : s ⊆ u) :
    approximation t - approximation u ∈ Ideal.Quotient.mk edgeIdeal '' (zeroRows ↑s : Set Source) := by
  classical
  let a := stage t - stage u
  have ha : ∀ i ∈ s, ∀ j ∈ s, edge a i j = 0 := by
    intro i hi j hj
    change edge (stage t - stage u) i j = 0
    rw [map_sub, Pi.sub_apply, Pi.sub_apply,
      stage_edge t (ht hi) (ht hj), stage_edge u (hu hi) (hu hj), sub_self]
  let b : Source := TrivSqZeroExt.inr (moveRows s a)
  refine ⟨b, ?_, ?_⟩
  · change (0 : ℤ) = 0 ∧ ∀ i ∈ s, moveRows s a i = 0
    exact ⟨rfl, fun i hi => by simp [moveRows, hi]⟩
  · rw [← sub_eq_zero, approximation, approximation, ← map_sub, ← map_sub]
    apply (Ideal.Quotient.eq_zero_iff_mem).mpr
    rw [edgeIdeal, RingHom.mem_ker, map_sub, sub_eq_zero, edge_hom_eq]
    exact ⟨rfl, moveRows_preserves s a ha⟩

private theorem no_all_edges (a : Rows) :
    ¬ ∀ i j : ℝ, i < j → edge a i j = 1 := by
  intro h
  let used : Set ℝ := Set.range (fun n : ℕ => (n : ℝ)) ∪
    ⋃ n : ℕ, ((a (n : ℝ)).support : Set ℝ)
  have hcount : used.Countable := (Set.countable_range _).union
    (Set.countable_iUnion fun n => (a (n : ℝ)).support.finite_toSet.countable)
  have hproper : used ≠ Set.univ := by
    intro heq
    exact Set.not_countable_univ (heq ▸ hcount)
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem used).mp hproper
  have hsupport (n : ℕ) : (n : ℝ) ∈ (a x).support := by
    have hn : (n : ℝ) ≠ x := fun heq => hx (Or.inl ⟨n, heq⟩)
    have hz : a (n : ℝ) x = 0 := by
      apply Finsupp.notMem_support_iff.mp
      exact fun hm => hx (Or.inr (Set.mem_iUnion.mpr ⟨n, hm⟩))
    rw [Finsupp.mem_support_iff]
    intro hzero
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · simpa [edge_eval, hz, hzero] using h (n : ℝ) x hlt
    · simpa [edge_eval, hz, hzero] using h x (n : ℝ) hgt
  exact (Set.infinite_of_injective_forall_mem
    (Nat.cast_injective (R := ℝ)) hsupport) (a x).support.finite_toSet

private theorem quotient_incomplete :
    ¬ @CompleteSpace (Source ⧸ edgeIdeal)
        (IsTopologicalAddGroup.rightUniformSpace (Source ⧸ edgeIdeal)) := by
  classical
  let : UniformSpace (Source ⧸ edgeIdeal) :=
    IsTopologicalAddGroup.rightUniformSpace (Source ⧸ edgeIdeal)
  let : IsUniformAddGroup (Source ⧸ edgeIdeal) := isUniformAddGroup_of_addCommGroup
  intro hComplete
  let : CompleteSpace (Source ⧸ edgeIdeal) := hComplete
  have hc : Cauchy (Filter.map approximation atTop) := by
    rw [IsUniformAddGroup.cauchy_map_iff_tendsto]
    refine ⟨inferInstance, ?_⟩
    intro V hV
    have hV' : Ideal.Quotient.mk edgeIdeal ⁻¹' V ∈ 𝓝 (0 : Source) := by
      apply (QuotientRing.isOpenQuotientMap_mk edgeIdeal).continuous.continuousAt
      simpa only [map_zero] using hV
    obtain ⟨s, hs, hsub⟩ := source_basis.mem_iff.mp hV'
    have hevent : ∀ᶠ t : Finset ℝ in atTop, hs.toFinset ≤ t := eventually_ge_atTop _
    apply Filter.mem_map.mpr
    filter_upwards [hevent.prod_mk hevent] with p hp
    have hm := approximations_close hs.toFinset p.1 p.2 hp.1 hp.2
    obtain ⟨x, hx, hq⟩ := hm
    change approximation p.1 - approximation p.2 ∈ V
    rw [← hq]
    exact hsub (by simpa only [Set.Finite.coe_toFinset] using hx)
  obtain ⟨q, hq⟩ := CompleteSpace.complete hc
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  apply no_all_edges r.snd
  intro i j hij
  have h₁ : Tendsto (fun s : Finset ℝ => (quotientEdge (approximation s)).snd i j)
      atTop (𝓝 (edge r.snd i j)) := by
    simpa [Function.comp_def, quotientEdge_mk, edgeHom] using
      ((quotient_eval_continuous i j).continuousAt.tendsto.comp hq)
  have h₂ : Tendsto (fun s : Finset ℝ => (quotientEdge (approximation s)).snd i j)
      atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i, j} : Finset ℝ)] with s hs
    have hi : i ∈ s := hs (by simp)
    have hj : j ∈ s := hs (by simp)
    simp [approximation, quotientEdge_mk, edgeHom, stage_edge s hi hj, hij, not_lt_of_ge hij.le]
  exact tendsto_nhds_unique h₁ h₂

theorem counterexample : ∃ (R : Type) (_ : CommRing R) (_ : TopologicalSpace R)
      (_ : IsTopologicalRing R) (_ : IsLinearTopology R R) (_ : T2Space R)
      (I : Ideal R),
      @CompleteSpace R (IsTopologicalAddGroup.rightUniformSpace R) ∧
      IsClosed (I : Set R) ∧
      ¬ @CompleteSpace (R ⧸ I) (IsTopologicalAddGroup.rightUniformSpace (R ⧸ I)) :=
  ⟨Source, inferInstance, inferInstance, inferInstance, source_linear, source_t2,
    edgeIdeal, source_complete, edgeIdeal_closed, quotient_incomplete⟩

end

end OMA.P_mo_146467

theorem OMA.solution : type_of% @OMA.S_mo_146467.main := by
  exact OMA.P_mo_146467.counterexample
