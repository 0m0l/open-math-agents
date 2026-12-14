import OMAStatements.S_mo_512531
import Mathlib
open OMA.S_mo_512531
theorem OMA.solution : type_of% @OMA.S_mo_512531.main := by
  intro d hd V hV he n m hn hnm h v hv x hx
  apply AddSubmonoid.closure_mono _ (h v hv x hx)
  rintro y ⟨p,hp,hy⟩
  have hm : (0:ℝ) < m := by exact_mod_cast (lt_of_lt_of_le hn hnm)
  have hle : (n:ℝ) ≤ m := by exact_mod_cast hnm
  let t : ℝ := n / m
  have ht : 0 ≤ t := div_nonneg (by positivity) hm.le
  have ht' : t ≤ 1 := (div_le_one hm).mpr hle
  have hv' : realPt v ∈ poly V := subset_convexHull ℝ _ ⟨v,hv,rfl⟩
  refine ⟨t • p + (1-t) • realPt v, convex_convexHull ℝ _ hp hv' ht (sub_nonneg.mpr ht') (by ring), ?_⟩
  rw [hy]
  funext i
  change (n:ℝ) * (p i - realPt v i) = m * (t * p i + (1-t) * realPt v i - realPt v i)
  dsimp [t]
  field_simp
  <;> ring
