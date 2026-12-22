import OMAStatements.S_mo_299216

open OMA.S_mo_299216 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_299216.main := by
  constructor
  · intro ι _ _ v p hv hp
    classical
    obtain ⟨A, hA, hm⟩ := (Finset.univ.filter Finset.Nonempty).exists_min_image
      (momentScore v p) ⟨{Classical.arbitrary ι}, by simp⟩
    have hAn := (Finset.mem_filter.1 hA).2
    have hl B hB := hm B (Finset.mem_filter.2 ⟨Finset.mem_univ _, hB⟩)
    set V := ∑ i ∈ A, v i
    set P := ∑ i ∈ A, p i
    have hV : 0 < V := Finset.sum_pos (fun i _ => hv i) hAn
    have hP : 0 < P := Finset.sum_pos (fun i _ => hp i) hAn
    have hs (B : Finset ι) (hB : B.Nonempty)
        (hc : 2 * (∑ j ∈ B, p j) * V ≤ P * (3 * (∑ j ∈ B, v j) - V))
        (hne : ∑ j ∈ B, v j ≠ V) : False := by
      set VB := ∑ j ∈ B, v j
      set PB := ∑ j ∈ B, p j
      have hVB : 0 < VB := Finset.sum_pos (fun j _ => hv j) hB
      have hPB : 0 < PB := Finset.sum_pos (fun j _ => hp j) hB
      have h : P ^ 2 / V ^ 3 ≤ PB ^ 2 / VB ^ 3 := hl B hB
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
      have h1 := pow_le_pow_left₀ (by positivity) hc 2
      have h2 : 0 < (VB - V) ^ 2 * (4 * VB - V) :=
        mul_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hne)) (by nlinarith)
      nlinarith [mul_le_mul_of_nonneg_right h1 hV.le, mul_lt_mul_of_pos_left h2 (sq_pos_of_pos hP)]
    refine ⟨A, hAn, hl, fun i => ?_⟩
    rw [div_lt_div_iff₀ (hv i) (by positivity)]
    constructor
    · intro hi
      by_cases he : (A.erase i).Nonempty
      · by_contra! h
        have := Finset.sum_erase_add A p hi
        have := Finset.sum_erase_add A v hi
        exact hs _ he (by nlinarith) (by linarith [hv i])
      · have : A = {i} := Finset.eq_singleton_iff_unique_mem.2
          ⟨hi, fun j hj => not_ne_iff.1 fun h => he ⟨j, Finset.mem_erase.2 ⟨h, hj⟩⟩⟩
        simp only [this, Finset.sum_singleton]
        nlinarith [hv i, hp i]
    · intro h
      by_contra hi
      exact hs (insert i A) (Finset.insert_nonempty _ _)
        (by rw [Finset.sum_insert hi, Finset.sum_insert hi]; nlinarith)
        (by rw [Finset.sum_insert hi]; linarith [hv i])
  · intro μ _ F G ε hF hG hε z
    rw [← integral_sub (hF z) (hG z)]
    exact abs_integral_le_integral_abs.trans <|
      (integral_mono ((hF z).sub (hG z)).abs (integrable_const _) fun y => hε (z - y)).trans_eq (by simp)
