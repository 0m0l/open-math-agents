import OMAStatements.S_mo_495247
import Mathlib
open scoped BigOperators
open OMA.S_mo_495247

theorem OMA.solution : type_of% @OMA.S_mo_495247.main := by
  rintro n hn H _ _ _ _ θ _ ⟨V, hb, hc⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  obtain ⟨x,hx⟩ := exists_ne (0 : H)
  let y := V i (V j x)
  have adj (k : Fin n) (z : H) : (ContinuousLinearMap.adjoint (V k).toContinuousLinearMap) (V k z) = z := by
    apply ext_inner_right ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (V k).inner_map_map z w
  let c := Complex.exp (2 * Real.pi * Complex.I * θ i j)
  have hy : y = V j (c • V i x) := by rw [map_smul]; exact hc i j x
  let f := fun k : Fin n => ‖(ContinuousLinearMap.adjoint (V k).toContinuousLinearMap) y‖ ^ 2
  have hi : f i = ‖y‖ ^ 2 := by simp [f,y,adj]
  have hj : f j = ‖y‖ ^ 2 := by simp only [f,hy,adj,LinearIsometry.norm_map]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (s := {i,j}) (t := Finset.univ) (f := f) (Finset.subset_univ _) (by intros; positivity)
  have hh := hb y
  change ∑ k, f k ≤ ‖y‖ ^ 2 at hh
  simp [hij,hi,hj] at h
  have hp : 0 < ‖y‖ := by simpa [y] using norm_pos_iff.mpr hx
  nlinarith
