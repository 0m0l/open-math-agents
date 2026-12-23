import OMAReductions.R_mo_141131_R1

-- Step mo-141131.R1.H1: hypothesis H1 of reduction mo-141131.R1
-- Credit: @Stewasev
-- Countable group, a.e. finite orbits, ergodic ⇒ a single orbit has full measure.
-- Embed X measurably into ℝ; the saturations S q = {x | ∃ g, f (g • x) < q} are invariant,
-- hence a.e. constant, and the minimum of f over a finite orbit is then a.e. the same value,
-- which pins down the orbit by injectivity of f.

open MeasureTheory

theorem OMA.solution : OMA.R_mo_141131_R1.H1 := by
  intro G _ _ X _ _ ν _ _ _ hfin herg
  obtain ⟨f, hf⟩ := exists_measurableEmbedding_real (α := X)
  let S : ℚ → Set X := fun q => ⋃ g : G, (fun x => g • x) ⁻¹' (f ⁻¹' Set.Iio (q : ℝ))
  have hSm : ∀ q, MeasurableSet (S q) := fun q =>
    MeasurableSet.iUnion fun g => (measurable_const_smul g) (hf.measurable measurableSet_Iio)
  have hSinv : ∀ q (g : G), (fun x => g • x) ⁻¹' S q = S q := by
    intro q g; ext x; simp only [S, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨h, hh⟩; exact ⟨h * g, by rwa [mul_smul]⟩
    · rintro ⟨h, hh⟩; exact ⟨h * g⁻¹, by rwa [mul_smul, inv_smul_smul]⟩
  have hconst : ∀ q, (∀ᵐ x ∂ν, x ∈ S q) ∨ (∀ᵐ x ∂ν, x ∉ S q) := by
    intro q
    have := aeconst_of_forall_preimage_smul_ae_eq G (μ := ν) (hSm q).nullMeasurableSet
      (fun g => by rw [hSinv q g]; exact Filter.EventuallyEq.rfl)
    exact Filter.eventuallyConst_set.1 this
  have hall : ∀ᵐ x ∂ν, (MulAction.orbit G x).Finite ∧
      ∀ q, (x ∈ S q ↔ ∀ᵐ y ∂ν, y ∈ S q) := by
    have : ∀ q, ∀ᵐ x ∂ν, (x ∈ S q ↔ ∀ᵐ y ∂ν, y ∈ S q) := by
      intro q
      rcases hconst q with h | h
      · filter_upwards [h] with x hx; exact ⟨fun _ => h, fun _ => hx⟩
      · by_cases hP : ∀ᵐ y ∂ν, y ∈ S q
        · filter_upwards [h, hP] with x hx hx'; exact absurd hx' hx
        · filter_upwards [h] with x hx; exact ⟨fun h' => absurd h' hx, fun h' => absurd h' hP⟩
    filter_upwards [hfin, ae_all_iff.2 this] with x h1 h2 using ⟨h1, h2⟩
  obtain ⟨x0, hx0fin, hx0⟩ := hall.exists
  refine ⟨x0, ?_⟩
  filter_upwards [hall] with y hyall
  obtain ⟨hyfin, hy⟩ := hyall
  have key : ∀ x : X, (MulAction.orbit G x).Finite → ∃ g : G, ∀ h : G, f (g • x) ≤ f (h • x) := by
    intro x hx
    obtain ⟨a, ha, hmin⟩ := Set.exists_min_image _ f hx ⟨x, MulAction.mem_orbit_self x⟩
    obtain ⟨g, rfl⟩ := ha
    exact ⟨g, fun h => hmin _ ⟨h, rfl⟩⟩
  obtain ⟨g0, hg0⟩ := key x0 hx0fin
  obtain ⟨g1, hg1⟩ := key y hyfin
  have hiff : ∀ q : ℚ, x0 ∈ S q ↔ y ∈ S q := fun q => (hx0 q).trans (hy q).symm
  have memS : ∀ (x : X) (g : G), (∀ h : G, f (g • x) ≤ f (h • x)) →
      ∀ q : ℚ, (x ∈ S q ↔ f (g • x) < q) := by
    intro x g hg q
    simp only [S, Set.mem_iUnion, Set.mem_preimage, Set.mem_Iio]
    exact ⟨fun ⟨h, hh⟩ => lt_of_le_of_lt (hg h) hh, fun hh => ⟨g, hh⟩⟩
  have heq : f (g0 • x0) = f (g1 • y) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have h1 := (memS y g1 hg1 q).1 ((hiff q).1 ((memS x0 g0 hg0 q).2 hq1))
      linarith
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have h1 := (memS x0 g0 hg0 q).1 ((hiff q).2 ((memS y g1 hg1 q).2 hq1))
      linarith
  have hxy := hf.injective heq
  refine ⟨g1⁻¹ * g0, ?_⟩
  show (g1⁻¹ * g0) • x0 = y
  rw [mul_smul, hxy, inv_smul_smul]
