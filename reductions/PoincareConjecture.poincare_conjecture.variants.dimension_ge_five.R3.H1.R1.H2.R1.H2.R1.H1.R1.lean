import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H2_R1

/-!
A compact topological manifold embeds by finite weighted chart coordinates.
The Euclidean neighborhood retraction restricts to any of its open subsets.
The remaining inputs are the Euclidean neighborhood retract theorem and
CW homotopy type for retracts of open Euclidean subsets.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H2_R1_H1_R1

open Set Topology
open scoped ContinuousMap

/-- A finite collection of weighted chart coordinates embeds a compact manifold
in a finite product of copies of the real line. -/
theorem exists_euclidean_embedding (n : ℕ) (M : Type) [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    ∃ d : ℕ, ∃ f : M → (Fin d → ℝ), IsEmbedding f := by
  classical
  let c (x : M) := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hcover : (univ : Set M) ⊆ ⋃ x, (c x).source :=
    fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source _ x⟩
  obtain ⟨s, hs⟩ :=
    isCompact_univ.elim_finite_subcover (fun x => (c x).source) (fun x => (c x).open_source) hcover
  have hfinite : (univ : Set M) ⊆ ⋃ i : s, (c i).source := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨his, hix⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,his⟩, hix⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : s => (c i).source) (fun i => (c i).open_source) hfinite
  let J := s × Option (Fin n)
  let index : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let coord (i : J) (x : M) : ℝ :=
    match i.2 with
    | none => ρ i.1 x
    | some k => ρ i.1 x * (c i.1 x) k
  have continuous_coord (i : J) : Continuous (coord i) := by
    rcases i with ⟨i, _ | k⟩
    · exact (ρ i).continuous
    · have scaled : Continuous (fun x => ρ i x • c i x) :=
        ρ.continuous_smul fun x hx =>
          (c i).continuousOn.continuousAt ((c i).open_source.mem_nhds (hρ i hx))
      have proj : Continuous (fun z : EuclideanSpace ℝ (Fin n) => z k) :=
        PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) k
      simpa only [coord, Function.comp_def, PiLp.smul_apply, smul_eq_mul] using proj.comp scaled
  let F (x : M) (j : Fin (Fintype.card J)) := coord (index.symm j) x
  refine ⟨Fintype.card J, F, (Continuous.isClosedEmbedding
    (continuous_pi fun j => continuous_coord (index.symm j)) ?_).isEmbedding⟩
  intro x y h
  obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ x)
  have eq_coord (j : J) : coord j x = coord j y := by
    simpa only [F, index.symm_apply_apply] using congrFun h (index j)
  have weight : ρ i x = ρ i y := eq_coord (i, none)
  have hj : 0 < ρ i y := weight ▸ hi
  have hx : x ∈ (c i).source := hρ i (subset_tsupport _ (ne_of_gt hi))
  have hy : y ∈ (c i).source := hρ i (subset_tsupport _ (ne_of_gt hj))
  apply (c i).injOn hx hy
  ext k
  have e : ρ i x * (c i x) k = ρ i y * (c i y) k := eq_coord (i, some k)
  rw [← weight] at e
  exact mul_left_cancel₀ (ne_of_gt hi) e

/-- Restrict a retraction over an open subset by taking its inverse image
in the open ambient domain. -/
theorem restrict_open_retraction {E M : Type} [TopologicalSpace E] [TopologicalSpace M]
    {V : Set E} (hV : IsOpen V) (i : C(M, V)) (r : C(V, M))
    (hr : Function.LeftInverse r i) {U : Set M} (hU : IsOpen U) :
    ∃ W : Set E, IsOpen W ∧
      ∃ j : C(U, W), ∃ s : C(W, U), Function.LeftInverse s j := by
  let T : Set V := r ⁻¹' U
  let W : Set E := Subtype.val '' T
  have openW : IsOpen W := hV.isOpenMap_subtype_val _ (hU.preimage r.continuous)
  have subsetV : W ⊆ V := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  let toV : C(W, V) :=
    ⟨fun x => ⟨x.val, subsetV x.property⟩, continuous_subtype_val.subtype_mk _⟩
  have inT (x : W) : r (toV x) ∈ U := by
    obtain ⟨y, hy, e⟩ := x.property
    have eq : toV x = y := Subtype.ext e.symm
    rw [eq]
    exact hy
  have image_in_W (x : U) : (i x.val).val ∈ W :=
    ⟨i x.val, by change r (i x.val) ∈ U; rw [hr]; exact x.property, rfl⟩
  let j : C(U, W) :=
    ⟨fun x => ⟨(i x.val).val, image_in_W x⟩,
      (continuous_subtype_val.comp (i.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  let s : C(W, U) :=
    ⟨fun x => ⟨r (toV x), inT x⟩, (r.continuous.comp toV.continuous).subtype_mk _⟩
  refine ⟨W, openW, j, s, ?_⟩
  intro x
  apply Subtype.ext
  change r (toV (j x)) = x.val
  rw [show toV (j x) = i x.val by rfl]
  exact hr x.val

/-- An embedded compact topological manifold is a retract of some open
neighborhood in the Euclidean ambient space. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (K : Set (Fin d → ℝ)), IsCompact K →
    ∀ [ChartedSpace (EuclideanSpace ℝ (Fin n)) ↥K],
    ∃ (V : Set (Fin d → ℝ)) (_ : IsOpen V) (h : K ⊆ V) (r : C(V, K)),
      Function.LeftInverse r (ContinuousMap.inclusion h)

/-- A retract of an open Euclidean subset has the homotopy type of a CW complex. -/
def H2 : Prop :=
  ∀ (d : ℕ) (V : Set (Fin d → ℝ)), IsOpen V →
    ∀ (Y : Type) [TopologicalSpace Y] (i : C(Y, V)) (r : C(V, Y)),
      Function.LeftInverse r i →
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (C : Set X) (_ : Topology.CWComplex C),
        Nonempty (ContinuousMap.HomotopyEquiv Y ↥C)

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n M _ _ _ _ U hU
  obtain ⟨d, f, hf⟩ := exists_euclidean_embedding n M
  let e : M ≃ₜ range f := hf.toHomeomorph
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) ↥(range f) := e.chartedSpace
  have compactImage : IsCompact (range f) := isCompact_range hf.continuous
  obtain ⟨V, openV, sub, r, hr⟩ := h1 n d (range f) compactImage
  let iM : C(M, V) := (ContinuousMap.inclusion sub).comp ⟨e,e.continuous⟩
  let rM : C(V, M) := (⟨e.symm,e.symm.continuous⟩ : C(↥(range f), M)).comp r
  have left : Function.LeftInverse rM iM := by
    intro x
    change e.symm (r (ContinuousMap.inclusion sub (e x))) = x
    rw [hr (e x), e.symm_apply_apply]
  obtain ⟨W, openW, j, s, hs⟩ := restrict_open_retraction openV iM rM left hU
  exact h2 d W openW ↥U j s hs

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H2_R1_H1_R1
