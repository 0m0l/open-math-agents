import OMAStatements.S_mo_472913

/-! Credit: @bigdegenenergy.

For a right cylinder, every slice perpendicular to the axis within the height
interval is a translate of the base. In particular the middle slice is maximal.
Reflection about its center of symmetry reflects the base coordinates and
reverses height, preserving the cylinder. The non-cylinder case is left open.
-/

namespace OMA.R_mo_472913_R1

open MeasureTheory
open OMA.S_mo_472913 (E3 planeSection IsCentrallySymmetric)

/-- Right cylinders: it suffices to assume the section condition in the axial direction. -/
def H1 : Prop :=
  ∀ (K B : Set E3) (u : E3) (a b : ℝ),
    u ≠ 0 → a < b → (∀ y ∈ B, inner ℝ y u = 0) →
    K = {x | ∃ y ∈ B, ∃ r ∈ Set.Icc a b, y + r • u = x} →
    (∀ t : ℝ,
      (∀ s : ℝ, μH[2] (planeSection K u s) ≤ μH[2] (planeSection K u t)) →
      IsCentrallySymmetric (planeSection K u t)) →
    IsCentrallySymmetric K

/-- Complementary case: convex bodies with no right-cylinder representation. -/
def H2 : Prop :=
  ∀ K : Set E3, Convex ℝ K → IsCompact K → (interior K).Nonempty →
    (¬ ∃ (B : Set E3) (u : E3) (a b : ℝ),
      u ≠ 0 ∧ a < b ∧ (∀ y ∈ B, inner ℝ y u = 0) ∧
      K = {x | ∃ y ∈ B, ∃ r ∈ Set.Icc a b, y + r • u = x}) →
    (∀ u : E3, u ≠ 0 → ∀ t : ℝ,
      (∀ s : ℝ, μH[2] (planeSection K u s) ≤ μH[2] (planeSection K u t)) →
      IsCentrallySymmetric (planeSection K u t)) →
    IsCentrallySymmetric K

theorem rightCylinder : H1 := by
  intro K B u a b hu hab hB hK hsym
  let d : ℝ := inner ℝ u u
  have hd : 0 < d := real_inner_self_pos.mpr hu
  have hheight (y : E3) (hy : y ∈ B) (r : ℝ) : inner ℝ (y + r • u) u = r * d := by
    rw [inner_add_left, real_inner_smul_left, hB y hy, zero_add]
  have hslices (r : ℝ) (hr : r ∈ Set.Icc a b) :
      planeSection K u (r * d) = (fun y : E3 => y + r • u) '' B := by
    ext x
    constructor
    · rintro ⟨hx, ht⟩
      change inner ℝ x u = r * d at ht
      rw [hK] at hx
      obtain ⟨y, hy, q, _, rfl⟩ := hx
      rw [hheight y hy q] at ht
      have hqr : q = r := (mul_left_inj' hd.ne').mp ht
      subst q
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, hheight y hy r⟩
      rw [hK]
      exact ⟨y, hy, r, hr, rfl⟩
  have harea (r : ℝ) (hr : r ∈ Set.Icc a b) :
      μH[2] (planeSection K u (r * d)) = μH[2] B := by
    rw [hslices r hr]
    have hi : Isometry (fun y : E3 => y + r • u) :=
      Isometry.of_dist_eq (fun x y => dist_add_right x y (r • u))
    exact hi.hausdorffMeasure_image (Or.inl (by norm_num)) B
  let m : ℝ := (a + b) / 2
  have hm : m ∈ Set.Icc a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hmax (s : ℝ) : μH[2] (planeSection K u s) ≤ μH[2] (planeSection K u (m * d)) := by
    have hsd : s / d * d = s := div_mul_cancel₀ _ hd.ne'
    rw [harea m hm, ← hsd]
    by_cases hs : s / d ∈ Set.Icc a b
    · rw [harea _ hs]
    · have hempty : planeSection K u (s / d * d) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hx, ht⟩ := hx
        change inner ℝ x u = s / d * d at ht
        rw [hK] at hx
        obtain ⟨y, hy, q, hq, rfl⟩ := hx
        rw [hheight y hy q] at ht
        exact hs ((mul_left_inj' hd.ne').mp ht ▸ hq)
      rw [hempty, measure_empty]
      exact zero_le
  obtain ⟨c, hc⟩ := hsym (m * d) hmax
  refine ⟨c, ?_⟩
  intro x hx
  rw [hK] at hx ⊢
  obtain ⟨y, hy, r, hr, rfl⟩ := hx
  have hyMid : y + m • u ∈ planeSection K u (m * d) := by
    rw [hslices m hm]
    exact ⟨y, hy, rfl⟩
  have hreflect := hc _ hyMid
  rw [hslices m hm] at hreflect
  obtain ⟨z, hz, hzEq⟩ := hreflect
  change z + m • u = (2 : ℝ) • c - (y + m • u) at hzEq
  refine ⟨z, hz, a + b - r, ⟨?_, ?_⟩, ?_⟩
  · linarith [hr.2]
  · linarith [hr.1]
  · have hmEq : a + b = m + m := by dsimp [m]; ring
    rw [hmEq]
    calc
      z + (m + m - r) • u = (z + m • u) + (m - r) • u := by module
      _ = (2 : ℝ) • c - (y + r • u) := by rw [hzEq]; module

theorem main : H1 → H2 → type_of% @OMA.S_mo_472913.main := by
  classical
  intro h1 h2 K hconv hcomp hint hsym
  by_cases hcyl : ∃ (B : Set E3) (u : E3) (a b : ℝ),
      u ≠ 0 ∧ a < b ∧ (∀ y ∈ B, inner ℝ y u = 0) ∧
      K = {x | ∃ y ∈ B, ∃ r ∈ Set.Icc a b, y + r • u = x}
  · obtain ⟨B, u, a, b, hu, hab, hB, hK⟩ := hcyl
    exact h1 K B u a b hu hab hB hK (hsym u hu)
  · exact h2 K hconv hcomp hint hcyl hsym

end OMA.R_mo_472913_R1
