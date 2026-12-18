import OMAStatements.S_mo_314397

open Filter MeasureTheory Set
open scoped Asymptotics BigOperators ENNReal

namespace OMA.S_mo_314397

private theorem tube_measurable (m : ℕ) : MeasurableSet (finiteTube m) := by
  let V : Set FiniteAdeles :=
    {a | ∀ v : IsDedekindDomain.HeightOneSpectrum ℤ, a v ∈ v.adicCompletionIntegers ℚ}
  have hV : IsOpen V :=
    RestrictedProduct.isOpen_forall_mem (fun _ ↦ Valued.isOpen_valuationSubring _)
  have h : finiteTube m = Set.pi Set.univ (fun _ ↦ V) := by
    ext a
    simp [finiteTube, V]
  rw [h]
  exact MeasurableSet.univ_pi fun _ ↦ hV.measurableSet

private theorem cell_measurable {m : ℕ} (z : Lattice m) : MeasurableSet (cell z) :=
  (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).prod (tube_measurable m)

private theorem cell_measure {m : ℕ} (ν : Measure (Fin m → FiniteAdeles)) [SFinite ν]
    (hν : ν (finiteTube m) = 1) (z : Lattice m) :
    adelicMeasure ν (cell z) = 1 := by
  rw [adelicMeasure, cell, Measure.prod_prod, hν, mul_one, volume_pi_pi]
  simp [Real.volume_Ico]

private theorem cell_index_unique {m : ℕ} {x : Point m} {z w : Lattice m}
    (hz : x ∈ cell z) (hw : x ∈ cell w) : z = w := by
  funext i
  exact (Int.floor_eq_iff.mpr (hz.1 i (mem_univ i))).symm.trans
    (Int.floor_eq_iff.mpr (hw.1 i (mem_univ i)))

private theorem lattice_mem_cell {m : ℕ} (z : Lattice m) : latticePoint z ∈ cell z := by
  refine ⟨fun i _ ↦ ⟨le_rfl, lt_add_one _⟩, ?_⟩
  intro i v
  change (algebraMap ℤ FiniteAdeles (z i)) v ∈ _
  rw [IsScalarTower.algebraMap_apply ℤ ℚ FiniteAdeles]
  exact IsDedekindDomain.HeightOneSpectrum.coe_algebraMap_mem ℤ ℚ v (z i)

private theorem exists_cell {m : ℕ} {x : Point m} (hx : x.2 ∈ finiteTube m) :
    ∃ z : Lattice m, x ∈ cell z :=
  ⟨fun i ↦ ⌊x.1 i⌋, fun _i _ ↦ ⟨Int.floor_le _, Int.lt_floor_add_one _⟩, hx⟩

private theorem hit_finite {m : ℕ} (E : Set (Point m)) (B : ℝ) :
    (hits (window E B)).Finite := by
  let N : ℤ := ⌈B⌉
  let box : Set ℤ := Icc (-N - 1) N
  have hbox : box.Finite := Set.finite_Icc _ _
  let : Fintype box := hbox.fintype
  let vectors := Set.pi Set.univ (fun _ : Fin m ↦ box)
  have hvectors : vectors.Finite := by
    let embed (z : vectors) (i : Fin m) : box := ⟨z.val i, z.property i (mem_univ i)⟩
    let : Finite vectors := Finite.of_injective embed (by
      intro z w heq
      exact Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun heq i)))
    exact Set.toFinite vectors
  refine hvectors.subset ?_
  rintro z ⟨x, hc, hx⟩ i hi
  have hz := hc.1 i hi
  have hB := abs_le.mp (hx.2 i)
  have hN : B ≤ (N : ℝ) := Int.le_ceil B
  have hlo : ((-N - 1 : ℤ) : ℝ) ≤ (z i : ℝ) := by
    push_cast
    linarith [hz.2, hB.1]
  have hhi : (z i : ℝ) ≤ (N : ℝ) := hz.1.trans (hB.2.trans hN)
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private theorem mem_cell_union {m : ℕ} {A : Set (Lattice m)} {x : Point m} :
    x ∈ cellUnion A ↔ ∃ z ∈ A, x ∈ cell z := by
  simp [cellUnion]

private theorem cell_union_measure {m : ℕ} (ν : Measure (Fin m → FiniteAdeles)) [SFinite ν]
    (hν : ν (finiteTube m) = 1) {A : Set (Lattice m)} (hA : A.Finite) :
    adelicMeasure ν (cellUnion A) = (A.ncard : ℝ≥0∞) := by
  classical
  calc
    adelicMeasure ν (cellUnion A) =
        adelicMeasure ν (⋃ z ∈ hA.toFinset, cell z) := by
      simp only [cellUnion, hA.mem_toFinset]
    _ = ∑ z ∈ hA.toFinset, adelicMeasure ν (cell z) := by
      apply measure_biUnion_finset
      · intro z _ w _ hzw
        exact Set.disjoint_left.mpr fun _ hz hw ↦ hzw (cell_index_unique hz hw)
      · exact fun z _ ↦ cell_measurable z
    _ = (A.ncard : ℝ≥0∞) := by simp [cell_measure ν hν, Set.ncard_eq_toFinset_card A hA]

private theorem counting_error {m : ℕ} (ν : Measure (Fin m → FiniteAdeles)) [SFinite ν]
    (hν : ν (finiteTube m) = 1) (E : Set (Point m))
    (hE : E ⊆ (Set.univ ×ˢ finiteTube m)) (B : ℝ) :
    |((latticePoint ⁻¹' window E B).ncard : ℝ) - (adelicMeasure ν).real (window E B)| ≤
      (adelicMeasure ν).real (boundary (window E B)) := by
  let S := window E B
  let A : Set (Lattice m) := latticePoint ⁻¹' S
  let μ := adelicMeasure ν
  have hH := hit_finite E B
  have hAH : A ⊆ hits S := fun z hz ↦ ⟨latticePoint z, lattice_mem_cell z, hz⟩
  have hA : A.Finite := hH.subset hAH
  have hB : ({z ∈ hits S | ¬ cell z ⊆ S} : Set (Lattice m)).Finite :=
    hH.subset fun _ hz ↦ hz.1
  have hSH : S ⊆ cellUnion (hits S) := by
    intro x hx
    obtain ⟨z, hz⟩ := exists_cell (hE hx.1).2
    exact mem_cell_union.mpr ⟨z, ⟨x, hz, hx⟩, hz⟩
  have hμA : μ (cellUnion A) ≠ ∞ := by
    rw [cell_union_measure ν hν hA]
    simp
  have hμS : μ S ≠ ∞ := measure_ne_top_of_subset hSH (by
    rw [cell_union_measure ν hν hH]
    simp)
  have hμB : μ (boundary S) ≠ ∞ := by
    rw [boundary, cell_union_measure ν hν hB]
    simp
  have hleft : cellUnion A \ S ⊆ boundary S := by
    intro x hx
    obtain ⟨z, hz, hxc⟩ := mem_cell_union.mp hx.1
    exact mem_cell_union.mpr ⟨z, ⟨hAH hz, fun h ↦ hx.2 (h hxc)⟩, hxc⟩
  have hright : S \ cellUnion A ⊆ boundary S := by
    intro x hx
    obtain ⟨z, hz, hxc⟩ := mem_cell_union.mp (hSH hx.1)
    refine mem_cell_union.mpr ⟨z, ⟨hz, ?_⟩, hxc⟩
    intro h
    exact hx.2 (mem_cell_union.mpr ⟨z, h (lattice_mem_cell z), hxc⟩)
  have hcount : μ.real (cellUnion A) = (A.ncard : ℝ) := by
    change (adelicMeasure ν (cellUnion A)).toReal = (A.ncard : ℝ)
    rw [cell_union_measure ν hν hA, ENNReal.toReal_natCast]
  change |(A.ncard : ℝ) - μ.real S| ≤ μ.real (boundary S)
  rw [← hcount, abs_sub_le_iff]
  exact ⟨(le_measureReal_sdiff hμS).trans (measureReal_mono hleft hμB),
    (le_measureReal_sdiff hμA).trans (measureReal_mono hright hμB)⟩

end OMA.S_mo_314397

open OMA.S_mo_314397

theorem OMA.solution : type_of% @OMA.S_mo_314397.main := by
  intro m _ ν _ hν E _ hE h
  rw [Asymptotics.isLittleO_iff] at h ⊢
  intro ε hε
  filter_upwards [h hε] with B hB
  rw [Real.norm_eq_abs]
  exact (counting_error ν hν E hE B).trans
    ((le_abs_self _).trans hB)
