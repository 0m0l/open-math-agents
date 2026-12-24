import OMAReductions.R_mo_180003_R1

-- Credit: @bigdegenenergy.

open OMA.S_mo_180003
open scoped BigOperators

namespace OMA.TriangularCap

private abbrev Plane := ℝ × ℝ

private noncomputable def bary (i : Fin 3) : Plane →ᵃ[ℝ] ℝ :=
  ![AffineMap.const ℝ Plane 1 - AffineMap.fst - AffineMap.snd,
    (AffineMap.fst : Plane →ᵃ[ℝ] ℝ), (AffineMap.snd : Plane →ᵃ[ℝ] ℝ)] i

private noncomputable def peak : Plane := (1 / 3, 1 / 3)

private noncomputable def corner (i : Fin 3) : Plane :=
  ![(0, 0), (1, 0), (0, 1)] i

private theorem bary_zero (x : Plane) : bary 0 x = 1 - x.1 - x.2 := rfl
private theorem bary_one (x : Plane) : bary 1 x = x.1 := rfl
private theorem bary_two (x : Plane) : bary 2 x = x.2 := rfl

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  revert i
  decide

private theorem bary_peak (i : Fin 3) : bary i peak = 1 / 3 := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    norm_num [bary_zero, bary_one, bary_two, peak]

private theorem corner_zero : corner 0 = (0, 0) := rfl
private theorem corner_one : corner 1 = (1, 0) := rfl
private theorem corner_two : corner 2 = (0, 1) := rfl

private theorem bary_corner (i j : Fin 3) : bary i (corner j) = if i = j then 1 else 0 := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    norm_num [bary_zero, bary_one, bary_two, corner_zero, corner_one, corner_two, Fin.ext_iff]

private theorem mem_disk_bary (x : Plane) : x ∈ disk ↔ ∀ i, 0 ≤ bary i x := by
  change (0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1) ↔ _
  constructor
  · rintro ⟨hx, hy, hxy⟩ i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [bary_zero, bary_one, bary_two] <;> linarith
  · intro h
    have h0 := h 0
    rw [bary_zero] at h0
    exact ⟨h 1, h 2, by linarith⟩

private noncomputable def height (x : Plane) : ℝ :=
  min (bary 0 x) (min (bary 1 x) (bary 2 x))

private theorem height_le (x : Plane) (i : Fin 3) : height x ≤ bary i x := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

private theorem height_attained (x : Plane) : ∃ i : Fin 3, height x = bary i x := by
  rcases min_choice (bary 0 x) (min (bary 1 x) (bary 2 x)) with h | h
  · exact ⟨0, h⟩
  · rcases min_choice (bary 1 x) (bary 2 x) with h' | h'
    · exact ⟨1, h.trans h'⟩
    · exact ⟨2, h.trans h'⟩

private theorem height_eq_zero_on_boundary {x : Plane} (hx : x ∈ diskBoundary) :
    height x = 0 := by
  have hs := (mem_disk_bary x).mp hx.1
  have hn : 0 ≤ height x := le_min (hs 0) (le_min (hs 1) (hs 2))
  apply le_antisymm _ hn
  rcases hx.2 with h | h | h
  · simpa [bary_one, h] using height_le x 1
  · simpa [bary_two, h] using height_le x 2
  · have h' : bary 0 x = 0 := by rw [bary_zero]; linarith
    simpa [h'] using height_le x 0

private theorem height_pos_interior {x : Plane} (hx : x ∈ disk \ diskBoundary) :
    0 < height x := by
  have hd := (mem_disk_bary x).mp hx.1
  have h1 : 0 < bary 1 x := by
    by_contra! h
    exact hx.2 ⟨hx.1, Or.inl (le_antisymm h (hd 1))⟩
  have h2 : 0 < bary 2 x := by
    by_contra! h
    exact hx.2 ⟨hx.1, Or.inr (Or.inl (le_antisymm h (hd 2)))⟩
  have h0 : 0 < bary 0 x := by
    by_contra! h
    have he := le_antisymm h (hd 0)
    rw [bary_zero] at he
    exact hx.2 ⟨hx.1, Or.inr (Or.inr (by linarith))⟩
  exact lt_min h0 (lt_min h1 h2)

-- Each piece has the barycenter in place of one of the original vertices.
private noncomputable def piecePoint (i j : Fin 3) : Plane :=
  if j = i then peak else corner j

private noncomputable def piece (i : Fin 3) : Finset Plane := by
  classical
  exact Finset.univ.image (piecePoint i)

private def region (i : Fin 3) : Set Plane :=
  {x | (∀ j, 0 ≤ bary j x) ∧ (∀ j, bary i x ≤ bary j x)}

private theorem region_convex (i : Fin 3) : Convex ℝ (region i) := by
  have he : region i = (⋂ j : Fin 3, (bary j) ⁻¹' Set.Ici 0) ∩
      (⋂ j : Fin 3, (bary j - bary i) ⁻¹' Set.Ici 0) := by
    ext x
    simp [region, AffineMap.coe_sub, sub_nonneg]
  rw [he]
  exact (convex_iInter (fun j => (convex_Ici (𝕜 := ℝ) (0 : ℝ)).affine_preimage (bary j))).inter
    (convex_iInter (fun j => (convex_Ici (𝕜 := ℝ) (0 : ℝ)).affine_preimage (bary j - bary i)))

private theorem hull_subset_region (i : Fin 3) :
    convexHull ℝ (piece i : Set Plane) ⊆ region i := by
  classical
  apply convexHull_min _ (region_convex i)
  intro x hx
  have hm : x ∈ Finset.univ.image (piecePoint i) := hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
  by_cases h : j = i
  · change (∀ k, 0 ≤ bary k (piecePoint i j)) ∧
        (∀ k, bary i (piecePoint i j) ≤ bary k (piecePoint i j))
    simp [piecePoint, h, bary_peak]
  · have hij : i ≠ j := Ne.symm h
    change (∀ k, 0 ≤ bary k (piecePoint i j)) ∧
        (∀ k, bary i (piecePoint i j) ≤ bary k (piecePoint i j))
    simp only [piecePoint, if_neg h, bary_corner, if_neg hij]
    constructor <;> intro k <;> split <;> norm_num

private theorem region_subset_hull (i : Fin 3) :
    region i ⊆ convexHull ℝ (piece i : Set Plane) := by
  classical
  intro x hx
  let w : Fin 3 → ℝ := fun j => if j = i then 3 * bary i x else bary j x - bary i x
  refine mem_convexHull_of_exists_fintype w (piecePoint i) ?_ ?_ ?_ ?_
  · intro j
    dsimp only [w]
    by_cases h : j = i
    · rw [if_pos h]
      exact mul_nonneg (by norm_num) (hx.1 i)
    · rw [if_neg h]
      exact sub_nonneg.mpr (hx.2 j)
  · rw [Fin.sum_univ_three]
    dsimp only [w]
    rcases fin3_cases i with rfl | rfl | rfl <;>
      norm_num [bary_zero, bary_one, bary_two, Fin.ext_iff] <;> ring
  · intro j
    change piecePoint i j ∈ Finset.univ.image (piecePoint i)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  · rw [Fin.sum_univ_three]
    dsimp only [w]
    rcases fin3_cases i with rfl | rfl | rfl <;> apply Prod.ext <;>
      norm_num [piecePoint, peak, corner_zero, corner_one, corner_two,
        bary_zero, bary_one, bary_two, Fin.ext_iff, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private theorem height_eq_of_mem_region {i : Fin 3} {x : Plane} (hx : x ∈ region i) :
    height x = bary i x :=
  le_antisymm (height_le x i) (le_min (hx.2 0) (le_min (hx.2 1) (hx.2 2)))

private theorem cap (graph : Set Space) (a : (Plane × ℝ) ≃ᵃ[ℝ] Space)
    (hg : graph ⊆ a '' {q : Plane × ℝ | q.2 = 0}) :
    ∃ d : Plane → Space,
      IsSpanningDisk graph ((fun x : Plane => a (x, 0)) '' diskBoundary) d ∧
      IsPiecewiseAffineOn disk d := by
  classical
  let d : Plane → Space := fun x => a (x, height x)
  refine ⟨d, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have hc : Continuous height :=
      (bary 0).continuous_of_finiteDimensional.min
        ((bary 1).continuous_of_finiteDimensional.min (bary 2).continuous_of_finiteDimensional)
    exact (a.continuous_of_finiteDimensional.comp (continuous_id.prodMk hc)).continuousOn
  · intro x _ y _ h
    exact congrArg Prod.fst (a.injective h)
  · exact Set.image_congr (fun x hx => by simp [d, height_eq_zero_on_boundary hx])
  · refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ h
    obtain ⟨q, hq, hq'⟩ := hg h
    have he : q = (x, height x) := a.injective hq'
    change q.2 = 0 at hq
    rw [he] at hq
    exact (ne_of_gt (height_pos_interior hx)) hq
  · refine ⟨Finset.univ.image piece, ?_, ?_⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := height_attained x
        have hr : x ∈ region i := ⟨(mem_disk_bary x).mp hx, fun j => hi ▸ height_le x j⟩
        exact ⟨piece i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
          region_subset_hull i hr⟩
      · rintro ⟨t, ht, hx⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
        exact (mem_disk_bary x).mpr (hull_subset_region i hx).1
    · intro t ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      refine ⟨a.toAffineMap.comp ((AffineMap.id ℝ Plane).prod (bary i)), ?_⟩
      intro x hx
      change a (x, height x) = a (x, bary i x)
      rw [height_eq_of_mem_region (hull_subset_region i hx)]

end OMA.TriangularCap

theorem OMA.solution : OMA.R_mo_180003_R1.H1 :=
  OMA.TriangularCap.cap
