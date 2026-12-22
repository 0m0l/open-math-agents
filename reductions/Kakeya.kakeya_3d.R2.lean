import FormalConjectures.Wikipedia.Kakeya
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
Reduction `Kakeya.kakeya_3d.R2` of the three-dimensional Kakeya set conjecture
(Wang and Zahl [WaZa25], arXiv:2502.17655).

Idea: orthogonal projection `π : ℝ³ → ℝ²` onto the first two coordinates is `1`-Lipschitz and maps
a unit segment with direction `(v, 0)` onto a unit segment with direction `v`. So `π '' S` is a
planar Kakeya set for every Kakeya set `S ⊆ ℝ³`, and Davies' planar theorem (`kakeya_2d`,
`H1`, already formalized in OMA) gives `2 ≤ dimH S`. This regime is proved here
(`lower_two`). The remaining open content `H2` is only the dimension window `2 < s < 3`.

- `H1`: Davies' planar theorem `KakeyaSetConjectureDim 2` (closed by `Kakeya.kakeya_2d`).
- `H2`: for each Kakeya set `S ⊆ ℝ³` and each `s` with `2 < s < 3`, `s ≤ dimH S`.
- `lower_two`: `H1 → ∀ Kakeya S ⊆ ℝ³, 2 ≤ dimH S` (proved by projection).
- `main`: `H1 → H2 → kakeya_3d`.
-/

namespace OMA.R_Kakeya_kakeya_3d_R2

open MeasureTheory Metric

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Davies' planar theorem. -/
def H1 : Prop := Kakeya.KakeyaSetConjectureDim 2

/-- Open window: Kakeya sets in `ℝ³` have dimension at least every `s ∈ (2, 3)`. -/
def H2 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 3)), Kakeya.IsKakeya S → ∀ s : ENNReal, 2 < s → s < 3 → s ≤ dimH S

/-- Projection onto the first two coordinates. -/
private noncomputable def proj (x : E3) : E2 := !₂[x 0, x 1]

private lemma proj_lip : LipschitzWith 1 proj := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp [Fin.sum_univ_two, Fin.sum_univ_three, proj]
  have := sq_nonneg (u 2 - v 2)
  nlinarith [sq_abs (u 0 - v 0), sq_abs (u 1 - v 1), sq_abs (u 2 - v 2)]

/-- Lift of a planar vector to `ℝ³`. -/
private noncomputable def lift (v : E2) : E3 := !₂[v 0, v 1, 0]

private lemma norm_lift (v : E2) : ‖lift v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Fin.sum_univ_three, lift]

private lemma proj_lift (v : E2) : proj (lift v) = v := by
  ext i; fin_cases i <;> simp [proj, lift]

private lemma proj_add (x y : E3) : proj (x + y) = proj x + proj y := by
  ext i; fin_cases i <;> simp [proj]

private lemma isKakeya_proj {S : Set E3} (hS : Kakeya.IsKakeya S) : Kakeya.IsKakeya (proj '' S) := by
  intro v hv
  obtain ⟨a, ha⟩ := hS (lift v) (by rw [norm_lift]; exact hv)
  refine ⟨proj a, ?_⟩
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hmem := ha ⟨t, ⟨ht0, ht1⟩, rfl⟩
  refine ⟨_, hmem, ?_⟩
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, proj_add]
  ext i; fin_cases i <;> simp [proj, lift]

/-- The proved regime: dimension at least `2`, from Davies' planar theorem by projection. -/
theorem lower_two : H1 → ∀ S : Set E3, Kakeya.IsKakeya S → (2 : ENNReal) ≤ dimH S := by
  intro h1 S hS
  have h2 := h1 (proj '' S) (isKakeya_proj hS)
  have := proj_lip.dimH_image_le S
  rw [h2] at this
  simpa using this

theorem main : H1 → H2 → type_of% @Kakeya.kakeya_3d := by
  intro h1 h2 S hS
  have hle : dimH S ≤ (3 : ENNReal) := by
    calc dimH S
        ≤ dimH (Set.univ : Set E3) := dimH_mono (Set.subset_univ S)
      _ = (Module.finrank ℝ E3 : ENNReal) := Real.dimH_univ_eq_finrank E3
      _ = (3 : ENNReal) := by simp
  refine le_antisymm hle ?_
  refine le_of_forall_lt_imp_le_of_dense fun s hs => ?_
  rcases le_or_gt s 2 with h | h
  · exact h.trans (lower_two h1 S hS)
  · exact h2 S hS s h hs

end OMA.R_Kakeya_kakeya_3d_R2
