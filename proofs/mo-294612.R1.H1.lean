import OMAReductions.R_mo_294612_R1

-- Credit: @vavo
open OMA.S_mo_294612 MeasureTheory Set Filter Topology

private theorem ends294 : Subanalytic {y : Euclidean 1 | y 0 ∈ ({-1,1} : Set ℝ)} ∧
    dimH {y : Euclidean 1 | y 0 ∈ ({-1,1} : Set ℝ)} < 1 := by
  let B := {y : Euclidean 1 | y 0 ∈ ({-1,1} : Set ℝ)}
  have inj : Function.Injective (fun y : Euclidean 1 => y 0) := by
    intro x y h
    ext i
    fin_cases i
    exact h
  have fin : B.Finite := (Set.finite_singleton (1 : ℝ) |>.insert (-1)).preimage inj.injOn
  refine ⟨?_, by rw [fin.dimH_zero]; exact zero_lt_one⟩
  intro x
  let A : Set (Euclidean 1 × Euclidean 0) := B ×ˢ univ
  have fa : A.Finite := fin.prod (Set.finite_univ)
  refine ⟨univ,0,A,isOpen_univ,mem_univ x,fa.isCompact.closure,?_,?_⟩
  · intro u
    let L : Euclidean 1 × Euclidean 0 →L[ℝ] ℝ :=
      (EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)
    refine ⟨univ,isOpen_univ,mem_univ u,1,fun _ => 1,fun _ => 0,
      fun _ _ y => L y ^ 2 - 1, fun _ _ _ => 0, ?_, ?_, ?_⟩
    · intro i j y _
      exact ((L.analyticAt y).pow 2).sub analyticAt_const
    · intro i j
      exact Fin.elim0 j
    · intro y _
      change (y.1 ∈ B ∧ y.2 ∈ (univ : Set (Euclidean 0))) ↔ _
      simp [B, L, sq_eq_one_iff, sub_eq_zero, or_comm]
  · rw [inter_univ]
    exact Set.ext fun y => ⟨fun hy => ⟨(y,0),⟨hy,mem_univ _⟩,rfl⟩,
      by rintro ⟨⟨z,w⟩,⟨hz,_⟩,rfl⟩; exact hz⟩

theorem OMA.solution : OMA.R_mo_294612_R1.H1 := by
  intro n K H G _ _ hg I B f
  let C := ∫ x in K, H x
  have formula (y : Euclidean 1) : f y = I.indicator (fun z => C * G z) y := by
    by_cases hy : y ∈ I
    · simp [f, hy, C, integral_mul_const]
    · simp [f, hy]
  refine ⟨formula, ends294.1, ends294.2, ?_⟩
  intro y hy
  have cont : Continuous (fun z : Euclidean 1 => z 0) := (EuclideanSpace.proj 0).continuous
  by_cases hin : y ∈ I
  · have hmid : y 0 ∈ Ioo (-1 : ℝ) 1 := by
      simp [B] at hy
      exact ⟨lt_of_le_of_ne hin.1 (Ne.symm hy.1),lt_of_le_of_ne hin.2 hy.2⟩
    apply (analyticAt_const (v := C) |>.mul (hg y (mem_univ y))).congr
    filter_upwards [cont.continuousAt (isOpen_Ioo.mem_nhds hmid)] with z hz
    exact ((formula z).trans (indicator_of_mem (show z ∈ I from Ioo_subset_Icc_self hz) _)).symm
  · have closed : IsClosed I := isClosed_Icc.preimage cont
    apply (analyticAt_const (v := (0 : ℝ))).congr
    filter_upwards [closed.isOpen_compl.mem_nhds hin] with z hz
    exact ((formula z).trans (indicator_of_notMem hz _)).symm

