import OMAStatements.S_mo_172409
import Mathlib

theorem Y172409_hull {V : Type*} (loc : V → EuclideanSpace ℝ (Fin 2)) (hinj : Function.Injective loc)
    (S : Set V) (hS : S.Finite) (T : Set V) :
    convexHull ℝ (loc '' T) = convexHull ℝ (loc '' S) ↔
      ∀ i, (loc i ∈ (convexHull ℝ (loc '' S)).extremePoints ℝ → i ∈ T) ∧
        (loc i ∉ convexHull ℝ (loc '' S) → i ∉ T) := by
  set H := convexHull ℝ (loc '' S) with hH
  constructor
  · intro h i
    constructor
    · intro hi
      rw [← h] at hi
      obtain ⟨j, hj, hji⟩ := extremePoints_convexHull_subset hi
      rw [← hinj hji]; exact hj
    · intro hi hT
      apply hi
      rw [← h]
      exact subset_convexHull ℝ _ ⟨i, hT, rfl⟩
  · intro h
    apply le_antisymm
    · apply convexHull_min _ (convex_convexHull ℝ _)
      rintro _ ⟨j, hj, rfl⟩
      by_contra hc
      exact (h j).2 hc hj
    · have hfin : (H.extremePoints ℝ).Finite := by
        apply ((hS.image loc).subset _)
        exact extremePoints_convexHull_subset (𝕜 := ℝ)
      have hcomp : IsCompact H := (hS.image loc).isCompact_convexHull ℝ
      have hK := closure_convexHull_extremePoints hcomp (convex_convexHull ℝ _)
      rw [(hfin.isCompact_convexHull ℝ).isClosed.closure_eq] at hK
      rw [← hK]
      apply convexHull_mono
      intro x hx
      obtain ⟨j, -, rfl⟩ := (extremePoints_convexHull_subset hx : x ∈ loc '' S)
      exact ⟨j, (h j).1 hx, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_172409.main := by
  intro V Ω _ _ loc hinj μ _ draw p hmeas hind hp S
  dsimp only
  classical
  set H := convexHull ℝ (loc '' (S : Set V)) with hH
  let A : V → Set Bool := fun i =>
    if loc i ∈ H.extremePoints ℝ then {true} else if loc i ∉ H then {false} else Set.univ
  have hev : {ω | OMA.S_mo_172409.sampleHull loc draw ω = H} = ⋂ i ∈ (Finset.univ : Finset V),
      draw i ⁻¹' A i := by
    ext ω
    simp only [Set.mem_setOf_eq, OMA.S_mo_172409.sampleHull, Finset.mem_univ, Set.iInter_true,
      Set.mem_iInter, Set.mem_preimage]
    rw [hH, Y172409_hull loc hinj _ S.finite_toSet]
    apply forall_congr'
    intro i
    simp only [A, ← hH]
    split_ifs with h1 h2
    · simp [h1, h1.1]
    all_goals simp [h1, h2]
  have hA : ∀ i, MeasurableSet (A i) := fun i => by
    simp only [A]; split_ifs <;> exact MeasurableSet.of_discrete
  rw [MeasureTheory.measureReal_def, hev, hind.measure_inter_preimage_eq_mul Finset.univ (fun i _ => hA i),
    ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [← MeasureTheory.measureReal_def]
  simp only [A]
  split_ifs with h1 h2
  · exact hp i
  all_goals first
    | (rw [Set.preimage_univ]; exact MeasureTheory.probReal_univ)
    | (have : draw i ⁻¹' {false} = (draw i ⁻¹' {true})ᶜ := by
          ext ω; simp
       rw [this, MeasureTheory.probReal_compl_eq_one_sub (hmeas i (MeasurableSet.of_discrete)), hp i])
