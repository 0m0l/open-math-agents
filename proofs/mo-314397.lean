import OMAStatements.S_mo_314397

open OMA.S_mo_314397
open Set MeasureTheory Filter
open scoped Asymptotics ENNReal

namespace OMA.P_mo_314397

def cube {m : ℕ} (z : Lattice m) : Set (Fin m → ℝ) :=
  Set.pi univ fun i ↦ Ico (z i : ℝ) ((z i : ℝ) + 1)

lemma cube_floor {m : ℕ} {z : Lattice m} {x : Fin m → ℝ} (h : x ∈ cube z) :
    (fun i ↦ ⌊x i⌋) = z := by
  funext i
  exact Int.floor_eq_iff.mpr (h i (mem_univ i))

lemma union_measure {m : ℕ} (ν : Measure (Fin m → FiniteAdeles)) [SFinite ν]
    (hν : ν (finiteTube m) = 1) (A : Set (Lattice m)) (hA : A.Finite) :
    adelicMeasure ν (cellUnion A) = (A.ncard : ℝ≥0∞) := by
  classical
  have he : cellUnion A = (⋃ z ∈ A, cube z) ×ˢ finiteTube m := by
    ext x
    simp only [cellUnion, mem_iUnion, cell, mem_prod, cube]
    aesop
  rw [he, adelicMeasure, Measure.prod_prod, hν, mul_one]
  have hset : (⋃ z ∈ A, cube z) = ⋃ z ∈ hA.toFinset, cube z := by
    ext x
    simp
  rw [hset, ncard_eq_toFinset_card A hA, measure_biUnion_finset]
  · have hc (z : Lattice m) : volume (cube z) = 1 := by
      rw [cube, Real.volume_pi_Ico]
      simp
    simp [hc]
  · intro z hz w hw hzw
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hzw ((cube_floor hx).symm.trans (cube_floor hy))
  · intro z hz
    exact measurableSet_pi countable_univ |>.mpr (Or.inl fun i hi ↦ measurableSet_Ico)

lemma point_mem {m : ℕ} (z : Lattice m) : latticePoint z ∈ cell z := by
  constructor
  · intro i hi
    exact ⟨le_rfl, by dsimp [latticePoint]; linarith⟩
  · intro i v
    change (algebraMap ℤ FiniteAdeles (z i)) v ∈ v.adicCompletionIntegers ℚ
    rw [IsScalarTower.algebraMap_apply ℤ ℚ FiniteAdeles, IsDedekindDomain.FiniteAdeleRing.algebraMap_apply]
    exact v.coe_algebraMap_mem ℤ ℚ (z i)

lemma finite_hits {m : ℕ} (E : Set (Point m)) (B : ℝ) :
    (hits (window E B)).Finite := by
  apply (Set.Finite.pi (fun i : Fin m ↦ Set.finite_Icc (⌊-B⌋ : ℤ) ⌊B⌋)).subset
  intro z hz
  obtain ⟨x, hx, hw⟩ := hz
  have hf : (fun i ↦ ⌊x.1 i⌋) = z := cube_floor hx.1
  intro i hi
  have hb := abs_le.mp (hw.2 i)
  rw [← hf]
  exact ⟨Int.floor_mono hb.1, Int.floor_mono hb.2⟩

end OMA.P_mo_314397

open OMA.P_mo_314397

theorem OMA.solution : type_of% @OMA.S_mo_314397.main := by
  classical
  intro m hm ν inst hν E hE hEt hsmall
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  filter_upwards [Asymptotics.isLittleO_iff.mp hsmall hc] with B hB
  let S := window E B
  let H := hits S
  let D := {z ∈ H | ¬ cell z ⊆ S}
  let F := H \ D
  let L := latticePoint ⁻¹' S
  have hH : H.Finite := finite_hits E B
  have hDH : D ⊆ H := fun z hz ↦ hz.1
  have hD : D.Finite := hH.subset hDH
  have hF : F.Finite := hH.sdiff
  have hFL : F ⊆ L := by
    intro z hz
    have hsub : cell z ⊆ S := by
      by_contra hn
      exact hz.2 ⟨hz.1, hn⟩
    exact hsub (point_mem z)
  have hLH : L ⊆ H := by
    intro z hz
    exact ⟨latticePoint z, point_mem z, hz⟩
  have hFS : cellUnion F ⊆ S := by
    intro x hx
    obtain ⟨z, hz⟩ := mem_iUnion.mp hx
    obtain ⟨hzF, hxz⟩ := mem_iUnion.mp hz
    by_contra hn
    exact hzF.2 ⟨hzF.1, fun hs ↦ hn (hs hxz)⟩
  have hSH : S ⊆ cellUnion H := by
    intro x hx
    let z : Lattice m := fun i ↦ ⌊x.1 i⌋
    have hxz : x ∈ cell z := by
      refine ⟨?_, (hEt hx.1).2⟩
      intro i hi
      exact Int.floor_eq_iff.mp rfl
    exact mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨⟨x, hxz, hx⟩, hxz⟩⟩
  have hvH := union_measure ν hν H hH
  have hvD := union_measure ν hν D hD
  have hvF := union_measure ν hν F hF
  have hnt : adelicMeasure ν (cellUnion H) ≠ ⊤ := by simp [hvH]
  have hnS : adelicMeasure ν S ≠ ⊤ :=
    ne_top_of_le_ne_top hnt (measure_mono hSH)
  have hvlo := measureReal_mono (μ := adelicMeasure ν) hFS hnS
  have hvhi := measureReal_mono (μ := adelicMeasure ν) hSH hnt
  rw [measureReal_def, hvF, ENNReal.toReal_natCast] at hvlo
  rw [show (adelicMeasure ν).real (cellUnion H) = (H.ncard : ℝ) by
    rw [measureReal_def, hvH, ENNReal.toReal_natCast]] at hvhi
  have hcl : (F.ncard : ℝ) ≤ L.ncard := by
    exact_mod_cast Set.ncard_le_ncard hFL (hH.subset hLH)
  have hch : (L.ncard : ℝ) ≤ H.ncard := by
    exact_mod_cast Set.ncard_le_ncard hLH hH
  have hcard : (F.ncard : ℝ) + D.ncard = H.ncard := by
    exact_mod_cast Set.ncard_sdiff_add_ncard_of_subset hDH hH
  have hbd : (adelicMeasure ν).real (boundary S) = (D.ncard : ℝ) := by
    change (adelicMeasure ν).real (cellUnion D) = _
    rw [measureReal_def, hvD, ENNReal.toReal_natCast]
  have herr : |(L.ncard : ℝ) - (adelicMeasure ν).real S| ≤ (D.ncard : ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith
  change ‖(L.ncard : ℝ) - (adelicMeasure ν).real S‖ ≤ c * ‖(adelicMeasure ν).real S‖
  rw [Real.norm_eq_abs]
  apply herr.trans
  change ‖(adelicMeasure ν).real (boundary S)‖ ≤ c * ‖(adelicMeasure ν).real S‖ at hB
  rw [hbd, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)] at hB
  exact hB
