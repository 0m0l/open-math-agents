import OMAStatements.S_mo_124854

/-!
A counterexample to the grid claim in MathOverflow 124854.
One row takes ten steps east and ten north. Translate that row by
(-3/5, 4/5) to obtain the other row. The first row alone already
forces a 5 by 5 square inside the convex hull.
-/

open Set MeasureTheory OMA.S_mo_124854

namespace GridHullCounterexample

private abbrev Vertex := Fin 2 × Fin 21

-- Store five times each coordinate, so edge lengths can be checked over the integers.
private def x5 (p : Vertex) : ℤ := 5 * ((min p.2.val 10 : ℕ) : ℤ) - 3 * (p.1.val : ℤ)
private def y5 (p : Vertex) : ℤ := 5 * ((p.2.val - 10 : ℕ) : ℤ) + 4 * (p.1.val : ℤ)

private noncomputable def bent (p : Vertex) : ℝ × ℝ :=
  ((x5 p : ℝ) / 5, (y5 p : ℝ) / 5)

private theorem bent_unit : IsUnitEmbedding bent := by
  have edges : ∀ p q : Vertex, gridAdj p q →
      (x5 p - x5 q)^2 + (y5 p - y5 q)^2 = 25 := by
    unfold gridAdj
    decide
  intro p q hp
  have h : ((x5 p : ℝ) - (x5 q : ℝ))^2 + ((y5 p : ℝ) - (y5 q : ℝ))^2 = 25 := by
    exact_mod_cast edges p q hp
  change ((x5 p : ℝ) / 5 - (x5 q : ℝ) / 5)^2 + ((y5 p : ℝ) / 5 - (y5 q : ℝ) / 5)^2 = 1
  nlinarith only [h]

private theorem square_in_bent :
    Icc (5 : ℝ) 10 ×ˢ Icc (0 : ℝ) 5 ⊆ convexHull ℝ (range bent) := by
  let H := convexHull ℝ (range bent)
  have hconv : Convex ℝ H := convex_convexHull _ _
  have ha : ((0, 0) : ℝ × ℝ) ∈ H :=
    subset_convexHull ℝ _ ⟨((0 : Fin 2), (0 : Fin 21)), by norm_num [bent, x5, y5]⟩
  have hb : ((10, 0) : ℝ × ℝ) ∈ H :=
    subset_convexHull ℝ _ ⟨((0 : Fin 2), (10 : Fin 21)), by norm_num [bent, x5, y5]⟩
  have hc : ((10, 10) : ℝ × ℝ) ∈ H :=
    subset_convexHull ℝ _ ⟨((0 : Fin 2), (20 : Fin 21)), by norm_num [bent, x5, y5]⟩
  have hx : convexHull ℝ ({5, 10} : Set ℝ) = Icc 5 10 := by
    rw [convexHull_pair, segment_eq_Icc (by norm_num)]
  have hy : convexHull ℝ ({0, 5} : Set ℝ) = Icc 0 5 := by
    rw [convexHull_pair, segment_eq_Icc (by norm_num)]
  rw [← hx, ← hy, ← convexHull_prod]
  apply convexHull_min _ hconv
  rintro ⟨x, y⟩ ⟨hx', hy'⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hx' hy'
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
  · convert hconv.midpoint_mem ha hb using 1
    norm_num [midpoint_eq_smul_add, Prod.smul_mk]
  · convert hconv.midpoint_mem ha hc using 1
    norm_num [midpoint_eq_smul_add, Prod.smul_mk]
  · exact hb
  · convert hconv.midpoint_mem hb hc using 1
    norm_num [midpoint_eq_smul_add, Prod.smul_mk]

private theorem canonical_in_rectangle :
    convexHull ℝ (range (canonical 2 21)) ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 20 := by
  apply convexHull_min _ ((convex_Icc (𝕜 := ℝ) _ _).prod (convex_Icc (𝕜 := ℝ) _ _))
  rintro _ ⟨⟨i, j⟩, rfl⟩
  change (0 ≤ (i.val : ℝ) ∧ (i.val : ℝ) ≤ 1) ∧ (0 ≤ (j.val : ℝ) ∧ (j.val : ℝ) ≤ 20)
  have hi := i.isLt
  have hj := j.isLt
  exact ⟨⟨by positivity, by exact_mod_cast (show i.val ≤ 1 by omega)⟩,
    ⟨by positivity, by exact_mod_cast (show j.val ≤ 20 by omega)⟩⟩

end GridHullCounterexample

open GridHullCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124854.main) := by
  intro claim
  have h := (measure_mono (μ := volume) square_in_bent).trans
    ((claim 2 21 (by decide) (by decide) bent bent_unit).trans (measure_mono canonical_in_rectangle))
  simp only [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc] at h
  norm_num [ENNReal.ofReal_ofNat] at h