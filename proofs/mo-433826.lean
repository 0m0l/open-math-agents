import OMAStatements.S_mo_433826

open Set Filter MeasureTheory OMA.S_mo_433826
open scoped ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433826.main) := by
  rintro ⟨D, _, μ, extend, nulls⟩
  let L : Set ℝ := {x | Liouville x}
  have hL : volume L = 0 := volume_setOfPred_liouville
  obtain ⟨a, b, t, cover, disj, packed, into⟩ :=
    (nulls L).mpr ((extend L (.of_null hL)).imp_right (·.trans hL)) 1 one_pos
  let J (i : ℕ) := Ico (a i - t i) (b i - t i)
  have pick (i j : ℕ) {u v : ℝ} (huv : u < v) :
      ∃ x ∈ Ioo u v, x + t i ∈ L ∧ x + t j ∈ L := by
    have res (k : ℕ) : ∀ᶠ x in residual ℝ, x + t k ∈ L :=
      (tendsto_residual_of_isOpenMap (Homeomorph.addRight (t k)).continuous
        (Homeomorph.addRight (t k)).isOpenMap).eventually eventually_residual_liouville
    exact (dense_of_mem_residual ((res i).and (res j))).inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 huv)
  have pair : Pairwise (fun i j => Disjoint (J i) (J j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x ⟨hil, hiu⟩ ⟨hjl, hju⟩ => ?_
    obtain ⟨z, ⟨hl, hu⟩, hzi, hzj⟩ := pick i j (lt_min hiu hju)
    rw [lt_min_iff] at hu
    exact (Set.disjoint_left.mp (packed hij)) ⟨⟨hil.trans hl.le, hu.1⟩, hzi⟩ ⟨⟨hjl.trans hl.le, hu.2⟩, hzj⟩
  have bounded : (⋃ i, J i) ⊆ Icc (-1 : ℝ) 1 := by
    intro x hx
    obtain ⟨i, hl, hu⟩ := mem_iUnion.mp hx
    obtain ⟨z, ⟨hz, hzu⟩, hzL, _⟩ := pick i i (lt_min hu (lt_add_one x))
    have hz' := lt_min_iff.mp hzu
    obtain ⟨h0, h1⟩ := into (mem_iUnion.mpr ⟨i, ⟨⟨hl.trans hz.le, hz'.1⟩, hzL⟩⟩)
    constructor <;> linarith [hz'.2]
  have hbound : volume (univ : Set ℝ) ≤ volume (Icc (-1 : ℝ) 1) := calc
    _ = volume (⋃ i, Ico (a i) (b i)) := congrArg volume cover.symm
    _ = ∑' i, volume (Ico (a i) (b i)) := measure_iUnion disj fun _ => measurableSet_Ico
    _ = ∑' i, volume (J i) := tsum_congr fun i => by simp [J]
    _ = volume (⋃ i, J i) := (measure_iUnion pair fun _ => measurableSet_Ico).symm
    _ ≤ _ := measure_mono bounded
  simpa [Real.volume_Icc] using hbound
