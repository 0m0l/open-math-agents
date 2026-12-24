import OMAStatements.S_mo_104379
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210W1.P104379

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The complex whose faces are the singletons of points of `s`. -/
noncomputable def pointComplex (s : Set E) : Geometry.SimplicialComplex ℝ E where
  faces := {t | ∃ x ∈ s, t = {x}}
  isRelLowerSet_faces := by
    rintro a ⟨x, hx, rfl⟩
    refine ⟨Finset.singleton_nonempty x, ?_⟩
    intro b hb hbne
    refine ⟨x, hx, ?_⟩
    exact (Finset.Nonempty.subset_singleton_iff hbne).mp hb
  indep := by
    rintro t ⟨x, hx, rfl⟩
    exact affineIndependent_of_subsingleton ℝ _
  inter_subset_convexHull := by
    rintro t u ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    intro z hz
    simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_inter_iff,
      Set.mem_singleton_iff] at hz
    obtain ⟨rfl, rfl⟩ := hz
    simp

theorem pointComplex_space (s : Set E) : (pointComplex s).space = s := by
  ext z
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨t, ⟨x, hx, rfl⟩, hz⟩
    simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hz
    rw [hz]; exact hx
  · intro hz
    exact ⟨{z}, ⟨z, hz, rfl⟩, by simp⟩

theorem pointComplex_pa (s : Set E) (f : E → E) :
    OMA.S_mo_104379.PiecewiseAffineOn (pointComplex s) f := by
  rintro t ⟨x, hx, rfl⟩
  refine ⟨AffineMap.const ℝ E (f x), ?_⟩
  intro z hz
  simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hz
  subst hz
  simp

theorem homeo (s : Set E) (ho : IsOpen s) (hc : Convex ℝ s) (hne : s.Nonempty) :
    ∃ f g : E → E, ContinuousOn f s ∧ Continuous g ∧
      (∀ x ∈ s, g (f x) = x) ∧ (∀ y, g y ∈ s ∧ f (g y) = y) := by
  obtain ⟨a, ha⟩ := hne
  set t : Set E := (fun z => a + z) ⁻¹' s with ht
  have hto : IsOpen t := ho.preimage (continuous_const.add continuous_id)
  have htc : Convex ℝ t := hc.translate_preimage_right a
  have ht0 : (0 : E) ∈ t := by simp [ht, ha]
  set p : E → ℝ := gauge t with hp
  have hpc : Continuous p := continuous_gauge htc (hto.mem_nhds ht0)
  have hp0 : ∀ z, 0 ≤ p z := fun z => gauge_nonneg z
  have hmem : ∀ z, z ∈ t ↔ p z < 1 := by
    intro z
    have := setOfPred_gauge_lt_one_eq_self_of_isOpen htc ht0 hto
    constructor
    · intro hz; rw [← this] at hz; exact hz
    · intro hz; rw [← this]; exact hz
  have hsm : ∀ (c : ℝ) (z : E), 0 ≤ c → p (c • z) = c * p z := by
    intro c z hc'
    rw [hp, gauge_smul_of_nonneg hc', smul_eq_mul]
  refine ⟨fun x => (1 - p (x - a))⁻¹ • (x - a), fun y => a + (1 + p y)⁻¹ • y, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    have hxt : x - a ∈ t := by simp [ht, hx]
    have hlt := (hmem _).mp hxt
    have hne : 1 - p (x - a) ≠ 0 := by linarith
    apply ContinuousAt.smul
    · exact ((continuous_const.sub (hpc.comp (continuous_id.sub continuous_const))).continuousAt).inv₀ hne
    · exact (continuous_id.sub continuous_const).continuousAt
  · apply continuous_const.add
    apply Continuous.smul
    · apply Continuous.inv₀ (continuous_const.add hpc)
      intro y; have := hp0 y; simp only [Pi.add_apply]; linarith
    · exact continuous_id
  · intro x hx
    have hxt : x - a ∈ t := by simp [ht, hx]
    have hlt := (hmem _).mp hxt
    have hpos : 0 < 1 - p (x - a) := by linarith
    simp only
    rw [hsm _ _ (inv_nonneg.mpr hpos.le), smul_smul]
    have : (1 + (1 - p (x - a))⁻¹ * p (x - a))⁻¹ * (1 - p (x - a))⁻¹ = 1 := by
      field_simp
      ring
    rw [this, one_smul]; abel
  · intro y
    have hpos : 0 < 1 + p y := by have := hp0 y; linarith
    have hw : p ((1 + p y)⁻¹ • y) = (1 + p y)⁻¹ * p y := hsm _ _ (inv_nonneg.mpr hpos.le)
    constructor
    · have : (1 + p y)⁻¹ • y ∈ t := by
        rw [hmem, hw]
        rw [inv_mul_lt_iff₀ hpos]; linarith
      exact this
    · simp only [add_sub_cancel_left]
      rw [hw, smul_smul]
      have : (1 - (1 + p y)⁻¹ * p y)⁻¹ * (1 + p y)⁻¹ = 1 := by
        field_simp
        ring
      rw [this, one_smul]

end OMA.X210W1.P104379

open OMA.X210W1.P104379 in
theorem OMA.solution : type_of% @OMA.S_mo_104379.main := by
  intro n s ho hc hne _
  obtain ⟨f, g, hf, hg, h1, h2⟩ := homeo s ho hc hne
  exact ⟨f, g, hf, hg, h1, h2, pointComplex s, pointComplex Set.univ, pointComplex_space s,
    pointComplex_space _, pointComplex_pa s f, pointComplex_pa _ g⟩
