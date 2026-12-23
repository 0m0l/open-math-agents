import OMAReductions.R_mo_472913_R1

/-! Credit: @bigdegenenergy. -/

open MeasureTheory
open OMA.S_mo_472913 (E3 planeSection IsCentrallySymmetric)

theorem OMA.solution : OMA.R_mo_472913_R1.H1 := by
  intro K B u a b hu hab hB hK hsym
  let m : ℝ := (a + b) / 2
  have hm : m ∈ Set.Icc a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hn : inner ℝ u u ≠ 0 := (real_inner_self_pos.mpr hu).ne'
  have height (y : E3) (hy : y ∈ B) (r : ℝ) :
      inner ℝ (y + r • u) u = r * inner ℝ u u := by
    rw [inner_add_left, real_inner_smul_left, hB y hy, zero_add]
  have slice (s : ℝ) (x : E3) : x ∈ planeSection K u s ↔
      ∃ y ∈ B, ∃ r ∈ Set.Icc a b, y + r • u = x ∧ r * inner ℝ u u = s := by
    change x ∈ K ∧ inner ℝ x u = s ↔ _
    rw [hK]
    constructor
    · rintro ⟨⟨y, hy, r, hr, rfl⟩, hs⟩
      exact ⟨y, hy, r, hr, rfl, (height y hy r).symm.trans hs⟩
    · rintro ⟨y, hy, r, hr, rfl, hs⟩
      exact ⟨⟨y, hy, r, hr, rfl⟩, (height y hy r).trans hs⟩
  have hmax (s : ℝ) : μH[2] (planeSection K u s) ≤
      μH[2] (planeSection K u (m * inner ℝ u u)) := by
    let d : E3 := (m - s / inner ℝ u u) • u
    let f : E3 → E3 := fun x => d + x
    have hf : Isometry f := isometry_vadd E3 d
    rw [← hf.hausdorffMeasure_image (Or.inl (by norm_num : (0 : ℝ) ≤ 2))]
    apply measure_mono
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, r, _, rfl, hr⟩ := (slice s x).mp hx
    have he : s / inner ℝ u u = r := (div_eq_iff hn).2 hr.symm
    refine (slice _ _).mpr ⟨y, hy, m, hm, ?_, rfl⟩
    change y + m • u = (m - s / inner ℝ u u) • u + (y + r • u)
    rw [he]
    module
  obtain ⟨c, hc⟩ := hsym _ hmax
  refine ⟨c, ?_⟩
  intro x hx
  rw [hK] at hx ⊢
  obtain ⟨y, hy, r, hr, rfl⟩ := hx
  have hy' : y + m • u ∈ planeSection K u (m * inner ℝ u u) :=
    (slice _ _).mpr ⟨y, hy, m, hm, rfl, rfl⟩
  obtain ⟨z, hz, q, _, hq, hqm⟩ := (slice _ _).mp (hc _ hy')
  have hq' : q = m := mul_right_cancel₀ hn hqm
  rw [hq'] at hq
  refine ⟨z, hz, a + b - r, ⟨?_, ?_⟩, ?_⟩
  · linarith [hr.2]
  · linarith [hr.1]
  · calc
      z + (a + b - r) • u = (z + m • u) + (m - r) • u := by
        dsimp [m]
        module
      _ = (2 : ℝ) • c - (y + r • u) := by
        rw [hq]
        module
