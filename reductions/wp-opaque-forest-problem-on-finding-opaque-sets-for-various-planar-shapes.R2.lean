import OMAStatements.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes

-- Reduction wp-opaque-forest-problem-on-finding-opaque-sets-for-various-planar-shapes.R2
-- Credit: @Gigrise
-- Lean lemmas drafted with Claude Opus 5.5 and integrated with Codex.
-- Compactness removes the countable family. No disjointness or common
-- modulus of continuity of the arcs is required.

namespace OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R2

open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes
open scoped ENNReal
open Set Metric

/-- Single-arc approximation. The finite fence must also catch nearby lines.
A possible construction is a sufficiently fine polygonal path with short
transverse end pieces on each long, nearly straight subarc. -/
def H1 : Prop :=
  ∀ c : Arc, Continuous c → eVariationOn c Set.univ < ⊤ →
    ∀ δ : ℝ≥0∞, 0 < δ →
    ∃ (s : Finset (Plane × Plane)) (U : Set (Plane × Plane)), IsOpen U ∧
      (∀ x v : Plane, ‖v‖ = 1 → (∃ t : ℝ, x + t • v ∈ Set.range c) → (x,v) ∈ U) ∧
      (∀ x v : Plane, (x,v) ∈ U →
        ∃ t : ℝ, ∃ p ∈ s, x + t • v ∈ segment ℝ p.1 p.2) ∧
      (∑ p ∈ s, edist p.1 p.2) ≤ eVariationOn c Set.univ + δ

/-- The remaining length bound involves only a finite set of straight segments. -/
def H2 : Prop :=
  ∀ s : Finset (Plane × Plane),
    Opaque {y | ∃ p ∈ s, y ∈ segment ℝ p.1 p.2} →
    ENNReal.ofReal (Real.sqrt 2 + Real.sqrt 6 / 2) ≤ ∑ p ∈ s, edist p.1 p.2

lemma budget (curves : ℕ → Arc) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ δ : ℕ → ℝ≥0∞, (∀ i, 0 < δ i) ∧ ∀ I : Finset ℕ,
    (∑ i ∈ I, (eVariationOn (curves i) Set.univ + δ i)) ≤ totalLength curves + ε := by
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  refine ⟨δ, hδ, fun I => ?_⟩
  unfold totalLength
  rw [Finset.sum_add_distrib]
  exact add_le_add (ENNReal.sum_le_tsum I) (le_trans (ENNReal.sum_le_tsum I) hsum.le)

lemma finite_lines (curves : ℕ → Arc) (hop : Opaque (⋃ i, Set.range (curves i)))
    (U : ℕ → Set (Plane × Plane)) (ho : ∀ i, IsOpen (U i))
    (hu : ∀ i, ∀ x v : Plane, ‖v‖ = 1 → (∃ t : ℝ, x + t • v ∈ Set.range (curves i)) → (x,v) ∈ U i) :
    ∃ I : Finset ℕ, ∀ x ∈ square, ∀ v : Plane, ‖v‖ = 1 → ∃ i ∈ I, (x,v) ∈ U i := by
  -- the square is the image of a compact box under the coordinate equivalence
  have hs : IsCompact square := by
    have h : IsCompact (Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have h2 := h.image (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
    convert h2 using 1
    ext p
    constructor
    · intro hp
      exact ⟨EuclideanSpace.equiv (Fin 2) ℝ p, fun i _ => hp i,
        (EuclideanSpace.equiv (Fin 2) ℝ).symm_apply_apply p⟩
    · rintro ⟨f, hf, rfl⟩
      intro i
      exact hf i (Set.mem_univ i)
  have hK := hs.prod (isCompact_sphere (0 : Plane) 1)
  have hcover : square ×ˢ Metric.sphere (0 : Plane) 1 ⊆ ⋃ i, U i := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    have hx1 : x ∈ square := hx
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    have hv0 : v ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hv1
      exact zero_ne_one hv1
    have hx0 : x + (0 : ℝ) • v ∈ square := by
      rw [zero_smul, add_zero]
      exact hx1
    obtain ⟨t, ht⟩ := hop x v hv0 ⟨0, hx0⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
    exact Set.mem_iUnion.mpr ⟨i, hu i x v hv1 ⟨t, hi⟩⟩
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover U ho hcover
  refine ⟨I, fun x hx v hv => ?_⟩
  have hmem : (x, v) ∈ square ×ˢ Metric.sphere (0 : Plane) 1 :=
    Set.mk_mem_prod hx (mem_sphere_zero_iff_norm.mpr hv)
  obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.mp (hI hmem)
  exact ⟨i, hi, h⟩

lemma finite_opaque (s : Finset (Plane × Plane))
    (h : ∀ x ∈ square, ∀ v : Plane, ‖v‖ = 1 →
      ∃ t : ℝ, ∃ p ∈ s, x + t • v ∈ segment ℝ p.1 p.2) :
    Opaque {y | ∃ p ∈ s, y ∈ segment ℝ p.1 p.2} := by
  intro base direction hd hsq
  obtain ⟨t₀, ht₀⟩ := hsq
  have hn : ‖direction‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have hv : ‖(‖direction‖⁻¹ : ℝ) • direction‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hn
  obtain ⟨t, p, hp, hmem⟩ := h _ ht₀ _ hv
  refine ⟨t₀ + t * ‖direction‖⁻¹, p, hp, ?_⟩
  have e : base + (t₀ + t * ‖direction‖⁻¹) • direction
      = base + t₀ • direction + t • ((‖direction‖⁻¹ : ℝ) • direction) := by
    rw [add_smul, mul_smul, add_assoc]
  rw [e]
  exact hmem

lemma union_cost (s : ℕ → Finset (Plane × Plane)) (I : Finset ℕ) :
    (∑ p ∈ I.biUnion s, edist p.1 p.2) ≤ ∑ i ∈ I, ∑ p ∈ s i, edist p.1 p.2 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl ih)
    have h := Finset.sum_union_inter (s₁ := s i) (s₂ := I.biUnion s) (f := fun p => edist p.1 p.2)
    exact le_trans (le_add_of_nonneg_right (by positivity)) h.le

theorem main : H1 → H2 → type_of% @OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes.main := by
  classical
  intro approx finite curves hc hfin hop
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨δ, hδ, hcost⟩ := budget curves ε (ENNReal.coe_pos.mpr hε)
  have hi (i : ℕ) : eVariationOn (curves i) Set.univ < ⊤ :=
    lt_of_le_of_lt (ENNReal.le_tsum (f := fun j => eVariationOn (curves j) Set.univ) i) hfin
  choose s U ho hu hit cost using fun i => approx (curves i) (hc i) (hi i) (δ i) (hδ i)
  obtain ⟨I, hI⟩ := finite_lines curves hop U ho hu
  have opaque_fence : Opaque {y | ∃ p ∈ I.biUnion s, y ∈ segment ℝ p.1 p.2} := by
    apply finite_opaque
    intro x hx v hv
    obtain ⟨i, hiI, hU⟩ := hI x hx v hv
    obtain ⟨t, p, hp, hmem⟩ := hit i x v hU
    exact ⟨t, p, Finset.mem_biUnion.mpr ⟨i, hiI, hp⟩, hmem⟩
  exact (finite _ opaque_fence).trans ((union_cost s I).trans
    ((Finset.sum_le_sum (fun i _ => cost i)).trans (hcost I)))

end OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R2

