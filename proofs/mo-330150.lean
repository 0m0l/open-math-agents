import OMAStatements.S_mo_330150

-- Forward: write L as a matrix and read sigma off the extreme points of the image hull.
-- Backward: the hull of the images of the r i is squeezed between hull q on both sides.
open OMA.S_mo_330150 Set

theorem OMA.solution : type_of% @OMA.S_mo_330150.main :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hext hspan hf => ⟨fun ⟨L, _, hL⟩ => by
    obtain ⟨M, rfl⟩ := Matrix.toLin'.surjective L
    rw [← hL, hull, LinearMap.image_convexHull, ← range_comp] at hext
    choose σ hσ using fun j => extremePoints_convexHull_subset (hext j)
    exact ⟨σ, M, fun i => (hf _).1 (hL ▸ ⟨_, subset_convexHull ℝ _ ⟨i, rfl⟩, rfl⟩), hσ⟩,
  fun ⟨σ, M, hm, hσ⟩ => ⟨M.mulVecLin, LinearMap.range_eq_top.1 (eq_top_mono (Submodule.span_le.2 (range_subset_iff.2 fun j => ⟨_, hσ j⟩)) hspan), by
    rw [hull, LinearMap.image_convexHull, ← range_comp]
    exact (convexHull_min (range_subset_iff.2 fun i => (hf _).2 (hm i)) (convex_convexHull ℝ _)).antisymm (convexHull_mono (range_subset_iff.2 fun j => ⟨σ j, hσ j⟩))⟩⟩
