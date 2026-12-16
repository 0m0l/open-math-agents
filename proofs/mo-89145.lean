import OMAStatements.S_mo_89145
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Instances.Rat

namespace OMA.P_mo_89145

open MeasureTheory Set

private lemma dense_Q2 :
    Dense (Set.range (fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ)))) := by
  have h : Set.range (fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ))) =
      Set.range (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) := rfl
  rw [h]
  exact Rat.denseRange_cast.prodMap Rat.denseRange_cast

private lemma one_le_dimH_Icc_zero_one : (1 : ENNReal) ≤ dimH (Icc (0 : ℝ) 1) := by
  have huniv : (univ : Set ℝ) = ⋃ k : ℤ, (fun x : ℝ => x + (k : ℝ)) '' Icc (0 : ℝ) 1 := by
    ext x
    simp only [mem_univ, mem_iUnion, mem_image, mem_Icc, true_iff]
    refine ⟨⌊x⌋, x - ⌊x⌋, ⟨?_, ?_⟩, ?_⟩
    · linarith [Int.floor_le x]
    · linarith [Int.lt_floor_add_one x]
    · ring
  have h1 : dimH (univ : Set ℝ) = 1 := Real.dimH_univ
  rw [← h1, huniv, dimH_iUnion]
  refine iSup_le fun k => ?_
  have hlip : LipschitzWith 1 (fun x : ℝ => x + (k : ℝ)) :=
    LipschitzWith.of_dist_le_mul fun x y => by simp [Real.dist_eq]
  exact hlip.dimH_image_le (Icc (0 : ℝ) 1)

private noncomputable def seqQ2 : ℕ → ℝ × ℝ :=
  let e : ℕ → ℚ × ℚ := Classical.choose (exists_surjective_nat (ℚ × ℚ))
  fun n =>
    match n with
    | 0 => (0, 0)
    | 1 => (1, 0)
    | k + 2 => ((e k).1, (e k).2)

private lemma seqQ2_surj_Q2 (p : ℚ × ℚ) : ∃ n : ℕ, seqQ2 n = ((p.1 : ℝ), (p.2 : ℝ)) := by
  have hsurj : Function.Surjective (Classical.choose (exists_surjective_nat (ℚ × ℚ))) :=
    Classical.choose_spec (exists_surjective_nat (ℚ × ℚ))
  rcases hsurj p with ⟨k, hk⟩
  refine ⟨k + 2, ?_⟩
  simp [seqQ2, hk]

private noncomputable def seg (k : ℕ) (t : ℝ) : ℝ × ℝ :=
  (1 - (t - (k : ℝ))) • seqQ2 k + (t - (k : ℝ)) • seqQ2 (k + 1)

private noncomputable def curve (t : ℝ) : ℝ × ℝ :=
  let s := max t 0
  let k := ⌊s⌋₊
  seg k s

private lemma curve_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : curve t = (0, 0) := by
  simp [curve, max_eq_right ht, seg, seqQ2]

private lemma curve_eq_seg_of_mem_Icc {k : ℕ} {t : ℝ} (ht : t ∈ Icc (k : ℝ) (k + 1 : ℝ)) :
    curve t = seg k t := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hnn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have hfl : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by
      rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    simp [curve, max_eq_left hnn, hfl, seg]
  · have hnn : (0 : ℝ) ≤ t := le_trans (Nat.cast_nonneg k) ht.1
    have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff hnn).2 ⟨ht.1, hlt⟩
    simp [curve, max_eq_left hnn, hfl]

private lemma continuous_seg (k : ℕ) : Continuous (seg k) := by
  unfold seg
  fun_prop

private lemma lipschitz_seg (k : ℕ) : ∃ K : NNReal, LipschitzWith K (seg k) := by
  let v := seqQ2 (k + 1) - seqQ2 k
  refine ⟨‖v‖₊, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have hsub : seg k x - seg k y = (x - y) • v := by
    ext <;> simp [seg, v] <;> ring
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
  simp [mul_comm]

private lemma continuous_curve : Continuous curve := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht0 : t < 0
  · have hev : curve =ᶠ[nhds t] fun _ => (0, 0) := by
      filter_upwards [Iio_mem_nhds ht0] with x hx
      exact curve_eq_zero_of_nonpos (le_of_lt hx)
    exact (continuousAt_const.congr hev.symm)
  · push Not at ht0
    by_cases ht_eq : t = 0
    · subst ht_eq
      have h1 : ContinuousWithinAt curve (Iic (0 : ℝ)) 0 :=
        continuousWithinAt_const.congr (fun x hx => curve_eq_zero_of_nonpos hx)
          (curve_eq_zero_of_nonpos le_rfl)
      have h2 : ContinuousWithinAt curve (Ici (0 : ℝ)) 0 := by
        have hIcc : ContinuousWithinAt curve (Icc (0 : ℝ) 1) 0 :=
          (continuous_seg 0).continuousWithinAt.congr
            (fun x hx => curve_eq_seg_of_mem_Icc (by simpa using hx))
            (curve_eq_seg_of_mem_Icc (by simp))
        have hnhds : Icc (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Ici (0 : ℝ)) := by
          rw [mem_nhdsWithin]
          exact ⟨Iio 1, isOpen_Iio, by norm_num, fun x ⟨hx1, hx2⟩ => ⟨hx2, le_of_lt hx1⟩⟩
        exact hIcc.mono_of_mem_nhdsWithin hnhds
      have hU : Iic (0 : ℝ) ∪ Ici (0 : ℝ) = univ := Iic_union_Ici
      have h3 := h1.union h2
      rw [hU, continuousWithinAt_univ] at h3
      exact h3
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
      let k := ⌊t⌋₊
      have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht0
      have hk_lt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
      by_cases htk : t = (k : ℝ)
      · have hk_pos : 0 < k := by
          by_contra h
          have hk0 : k = 0 := Nat.eq_zero_of_not_pos h
          rw [hk0, Nat.cast_zero] at htk
          exact ht_eq htk
        let m := k - 1
        have hm : m + 1 = k := Nat.sub_add_cancel hk_pos
        have h1 : ContinuousWithinAt curve (Iic (k : ℝ)) t := by
          have hIcc : ContinuousWithinAt curve (Icc (m : ℝ) (k : ℝ)) t :=
            (continuous_seg m).continuousWithinAt.congr
              (fun x hx => curve_eq_seg_of_mem_Icc (by
                rw [show (m : ℝ) + 1 = (k : ℝ) by exact_mod_cast hm]; exact hx))
              (curve_eq_seg_of_mem_Icc (by
                rw [show (m : ℝ) + 1 = (k : ℝ) by exact_mod_cast hm, htk]
                exact ⟨by exact_mod_cast Nat.sub_le k 1, le_rfl⟩))
          have hnhds : Icc (m : ℝ) (k : ℝ) ∈ nhdsWithin t (Iic (k : ℝ)) := by
            rw [mem_nhdsWithin]
            refine ⟨Ioi (m : ℝ), isOpen_Ioi, ?_, fun x ⟨hx1, hx2⟩ => ⟨le_of_lt hx1, hx2⟩⟩
            rw [mem_Ioi, htk]
            exact_mod_cast Nat.sub_lt hk_pos Nat.zero_lt_one
          exact hIcc.mono_of_mem_nhdsWithin hnhds
        have h2 : ContinuousWithinAt curve (Ici (k : ℝ)) t := by
          have hIcc : ContinuousWithinAt curve (Icc (k : ℝ) (k + 1 : ℝ)) t :=
            (continuous_seg k).continuousWithinAt.congr
              (fun x hx => curve_eq_seg_of_mem_Icc hx)
              (curve_eq_seg_of_mem_Icc (by rw [htk]; exact ⟨le_rfl, by linarith⟩))
          have hnhds : Icc (k : ℝ) (k + 1 : ℝ) ∈ nhdsWithin t (Ici (k : ℝ)) := by
            rw [mem_nhdsWithin]
            refine ⟨Iio (k + 1 : ℝ), isOpen_Iio, ?_, fun x ⟨hx1, hx2⟩ => ⟨hx2, le_of_lt hx1⟩⟩
            rw [mem_Iio, htk]; linarith
          exact hIcc.mono_of_mem_nhdsWithin hnhds
        have h3 := h1.union h2
        rw [Iic_union_Ici, continuousWithinAt_univ] at h3
        exact h3
      · have hlt : (k : ℝ) < t := lt_of_le_of_ne hk_le (Ne.symm htk)
        have hev : curve =ᶠ[nhds t] seg k := by
          filter_upwards [Ioo_mem_nhds hlt hk_lt] with x hx
          exact curve_eq_seg_of_mem_Icc ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        exact (continuous_seg k).continuousAt.congr hev.symm

end OMA.P_mo_89145

theorem OMA.solution : type_of% @OMA.S_mo_89145.main := by
  open MeasureTheory Set in
  refine ⟨?_, ?_⟩
  · have hQ2_count : (Set.range (fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ)))).Countable :=
      Set.countable_range _
    have hdim0 : dimH (Set.range (fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ)))) = 0 :=
      hQ2_count.dimH_zero
    refine ⟨OMA.P_mo_89145.dense_Q2, hdim0, ?_⟩
    intro s hs
    exact hausdorffMeasure_of_dimH_lt (by rw [hdim0]; exact_mod_cast hs)
  · refine ⟨OMA.P_mo_89145.curve, OMA.P_mo_89145.continuous_curve, ?_, ?_⟩
    · refine OMA.P_mo_89145.dense_Q2.mono ?_
      rintro _ ⟨p, rfl⟩
      rcases OMA.P_mo_89145.seqQ2_surj_Q2 p with ⟨n, hn⟩
      refine ⟨(n : ℝ), ?_⟩
      rw [OMA.P_mo_89145.curve_eq_seg_of_mem_Icc (k := n) ⟨le_rfl, by linarith⟩]
      simp [OMA.P_mo_89145.seg, hn]
    · apply le_antisymm
      · have hsub : Set.range OMA.P_mo_89145.curve ⊆
            ({(0, 0)} : Set (ℝ × ℝ)) ∪
              ⋃ k : ℕ, OMA.P_mo_89145.seg k '' Icc (k : ℝ) (k + 1 : ℝ) := by
          rintro _ ⟨t, rfl⟩
          by_cases ht : t ≤ 0
          · left
            simp [OMA.P_mo_89145.curve_eq_zero_of_nonpos ht]
          · right
            push Not at ht
            rw [mem_iUnion]
            refine ⟨⌊t⌋₊, t, ⟨Nat.floor_le (le_of_lt ht), le_of_lt (Nat.lt_floor_add_one t)⟩, ?_⟩
            exact (OMA.P_mo_89145.curve_eq_seg_of_mem_Icc
              ⟨Nat.floor_le (le_of_lt ht), le_of_lt (Nat.lt_floor_add_one t)⟩).symm
        calc dimH (Set.range OMA.P_mo_89145.curve)
            ≤ dimH (({(0, 0)} : Set (ℝ × ℝ)) ∪
                ⋃ k : ℕ, OMA.P_mo_89145.seg k '' Icc (k : ℝ) (k + 1 : ℝ)) := dimH_mono hsub
          _ = max (dimH ({(0, 0)} : Set (ℝ × ℝ)))
                (dimH (⋃ k : ℕ, OMA.P_mo_89145.seg k '' Icc (k : ℝ) (k + 1 : ℝ))) := dimH_union _ _
          _ ≤ 1 := by
            refine max_le (by simp) ?_
            rw [dimH_iUnion]
            refine iSup_le fun k => ?_
            rcases OMA.P_mo_89145.lipschitz_seg k with ⟨K, hK⟩
            calc dimH (OMA.P_mo_89145.seg k '' Icc (k : ℝ) (k + 1 : ℝ))
                ≤ dimH (Icc (k : ℝ) (k + 1 : ℝ)) := hK.dimH_image_le _
              _ ≤ dimH (univ : Set ℝ) := dimH_mono (subset_univ _)
              _ = 1 := Real.dimH_univ
      · have hsub : Icc (0 : ℝ) 1 ⊆ Prod.fst '' Set.range OMA.P_mo_89145.curve := by
          intro t ht
          refine ⟨OMA.P_mo_89145.curve t, ⟨t, rfl⟩, ?_⟩
          rw [OMA.P_mo_89145.curve_eq_seg_of_mem_Icc (k := 0) (by simpa using ht)]
          simp [OMA.P_mo_89145.seg, OMA.P_mo_89145.seqQ2]
        have hlip : LipschitzWith 1 (Prod.fst : ℝ × ℝ → ℝ) :=
          LipschitzWith.of_dist_le_mul fun x y => by
            simp only [NNReal.coe_one, one_mul]
            exact le_max_left _ _
        calc (1 : ENNReal) ≤ dimH (Icc (0 : ℝ) 1) := OMA.P_mo_89145.one_le_dimH_Icc_zero_one
          _ ≤ dimH (Prod.fst '' Set.range OMA.P_mo_89145.curve) := dimH_mono hsub
          _ ≤ dimH (Set.range OMA.P_mo_89145.curve) := hlip.dimH_image_le _
