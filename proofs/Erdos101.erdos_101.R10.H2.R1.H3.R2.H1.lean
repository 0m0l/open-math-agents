import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R2

open scoped Classical

private noncomputable def proj (u : Fin 3 → ℝ) : ℝ × ℝ :=
  (u 0 / (1 - u 2), u 1 / (1 - u 2))

private noncomputable def shear (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + t * p.2, p.2)

private noncomputable def fMap (t : ℝ) (u : Fin 3 → ℝ) : ℝ × ℝ :=
  shear t (proj u)

private noncomputable def lineMap (t : ℝ) (n : Fin 3 → ℝ) : ℝ × ℝ :=
  (-n 0 / (n 1 - t * n 0), -n 2 / (n 1 - t * n 0))

private lemma proj_injOn :
    Set.InjOn proj {u : Fin 3 → ℝ | u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1} := by
  rintro u ⟨hu1, hu2⟩ v ⟨hv1, hv2⟩ huv
  have hu_pos : 0 < 1 - u 2 := sub_pos.mpr hu2
  have hv_pos : 0 < 1 - v 2 := sub_pos.mpr hv2
  have hx : u 0 / (1 - u 2) = v 0 / (1 - v 2) := congrArg Prod.fst huv
  have hy : u 1 / (1 - u 2) = v 1 / (1 - v 2) := congrArg Prod.snd huv
  have hsq : (u 0 / (1 - u 2)) ^ 2 + (u 1 / (1 - u 2)) ^ 2 =
      (v 0 / (1 - v 2)) ^ 2 + (v 1 / (1 - v 2)) ^ 2 := by rw [hx, hy]
  have hu_id : (u 0 / (1 - u 2)) ^ 2 + (u 1 / (1 - u 2)) ^ 2 = (1 + u 2) / (1 - u 2) := by
    field_simp [hu_pos.ne']
    nlinarith [hu1]
  have hv_id : (v 0 / (1 - v 2)) ^ 2 + (v 1 / (1 - v 2)) ^ 2 = (1 + v 2) / (1 - v 2) := by
    field_simp [hv_pos.ne']
    nlinarith [hv1]
  rw [hu_id, hv_id] at hsq
  have h2 : u 2 = v 2 := by
    have hcross : (1 + u 2) * (1 - v 2) = (1 + v 2) * (1 - u 2) := by
      field_simp [hu_pos.ne', hv_pos.ne'] at hsq
      linarith
    linarith
  have h0 : u 0 = v 0 := by
    rw [h2] at hx
    exact (div_left_inj' hv_pos.ne').mp hx
  have h1 : u 1 = v 1 := by
    rw [h2] at hy
    exact (div_left_inj' hv_pos.ne').mp hy
  ext i
  fin_cases i <;> assumption

private lemma shear_inj (t : ℝ) : Function.Injective (shear t) := by
  intro p q hpq
  have h2 : (shear t p).2 = (shear t q).2 := congrArg Prod.snd hpq
  dsimp [shear] at h2
  have h1 : (shear t p).1 = (shear t q).1 := congrArg Prod.fst hpq
  dsimp [shear] at h1
  rw [h2] at h1
  exact Prod.ext (add_right_cancel h1) h2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R2.H1 := by
  intro U C hU_sphere hU_cap hC
  let badU : Finset ℝ :=
    (U.product U).image (fun uv =>
      ((proj uv.2).1 - (proj uv.1).1) / ((proj uv.1).2 - (proj uv.2).2))
  let badC : Finset ℝ := C.image (fun n => n 1 / n 0)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (badU ∪ badC)
  have htU : t ∉ badU := fun h => ht (Finset.mem_union_left _ h)
  have htC : t ∉ badC := fun h => ht (Finset.mem_union_right _ h)
  have hf_inj : Set.InjOn (fMap t) (U : Set (Fin 3 → ℝ)) := by
    intro u hu v hv huv
    exact proj_injOn (hU_sphere u hu) (hU_sphere v hv) (shear_inj t huv)
  have hC_den : ∀ n ∈ C, n 1 - t * n 0 ≠ 0 := by
    intro n hn hzero
    obtain ⟨⟨hn_unit, _⟩, _⟩ := hC n hn
    by_cases hn0 : n 0 = 0
    · rw [hn0, mul_zero, sub_zero] at hzero
      rw [hn0, hzero] at hn_unit
      norm_num at hn_unit
    · apply htC
      refine Finset.mem_image.mpr ⟨n, hn, ?_⟩
      field_simp [hn0]
      linarith
  have hl_inj : Set.InjOn (lineMap t) (C : Set (Fin 3 → ℝ)) := by
    intro n hn m hm hnm
    have hdn : n 1 - t * n 0 ≠ 0 := hC_den n hn
    have hdm : m 1 - t * m 0 ≠ 0 := hC_den m hm
    have h1 : -n 0 / (n 1 - t * n 0) = -m 0 / (m 1 - t * m 0) := congrArg Prod.fst hnm
    have h2 : -n 2 / (n 1 - t * n 0) = -m 2 / (m 1 - t * m 0) := congrArg Prod.snd hnm
    let k : ℝ := (m 1 - t * m 0) / (n 1 - t * n 0)
    have hm0 : m 0 = k * n 0 := by
      dsimp [k]
      field_simp [hdn, hdm] at h1 ⊢
      linarith
    have hm2 : m 2 = k * n 2 := by
      dsimp [k]
      field_simp [hdn, hdm] at h2 ⊢
      linarith
    have hm1 : m 1 = k * n 1 := by
      have hmul : m 1 - t * m 0 = k * (n 1 - t * n 0) := by
        dsimp [k]
        field_simp [hdn]
      rw [hm0] at hmul
      linarith
    obtain ⟨⟨hn_unit, hn_pos⟩, _⟩ := hC n hn
    obtain ⟨⟨hm_unit, hm_pos⟩, _⟩ := hC m hm
    have hk2 : k ^ 2 = 1 := by
      have hsq : (k * n 0) ^ 2 + (k * n 1) ^ 2 = 1 := by rw [← hm0, ← hm1]; exact hm_unit
      nlinarith [hn_unit]
    have hk1 : k = 1 := by
      rcases sq_eq_one_iff.mp hk2 with hk | hk
      · exact hk
      · exfalso
        rw [hk] at hm0 hm1
        rcases hn_pos with hn0 | ⟨hn0, hn1⟩ <;> rcases hm_pos with hm0' | ⟨hm0', hm1'⟩
        · linarith
        · linarith
        · linarith
        · linarith
    ext i
    fin_cases i <;> simp [hm0, hm1, hm2, hk1]
  refine ⟨U.image (fMap t), C.image (lineMap t), ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.card_image_of_injOn hf_inj
  · exact Finset.card_image_of_injOn hl_inj
  · intro p hp q hq hfst
    simp only [Finset.mem_coe, Finset.mem_image] at hp hq
    rcases hp with ⟨u, hu, rfl⟩
    rcases hq with ⟨v, hv, rfl⟩
    dsimp [fMap, shear] at hfst
    by_cases hy : (proj u).2 = (proj v).2
    · have h1 : (proj u).1 = (proj v).1 := by
        rw [hy] at hfst
        exact add_right_cancel hfst
      have hp : proj u = proj v := Prod.ext h1 hy
      rw [fMap, fMap, hp]
    · exfalso
      apply htU
      refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, ?_⟩
      have hsub : (proj u).2 - (proj v).2 ≠ 0 := sub_ne_zero.mpr hy
      field_simp [hsub]
      linarith
  · intro a b
    let v : Fin 3 → ℝ := ![-a, 1 - a * t, -b]
    have hv_ne : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
      intro h0
      have hv0 : v 0 = 0 := by nlinarith
      have hv1 : v 1 = 0 := by nlinarith
      dsimp [v] at hv0 hv1
      have ha : a = 0 := by linarith
      rw [ha, zero_mul, sub_zero] at hv1
      norm_num at hv1
    let r : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hv_ne.symm)
    let σ : ℝ := if 0 < v 0 ∨ (v 0 = 0 ∧ 0 < v 1) then 1 / r else -1 / r
    let n : Fin 3 → ℝ := fun i => σ * v i
    have hσ_ne : σ ≠ 0 := by
      dsimp [σ]
      split_ifs
      · positivity
      · exact div_ne_zero (by norm_num) hr_pos.ne'
    have hn_unit : n 0 ^ 2 + n 1 ^ 2 = 1 := by
      dsimp [n]
      have hr2 : r ^ 2 = v 0 ^ 2 + v 1 ^ 2 := Real.sq_sqrt (by positivity)
      have hσ2 : σ ^ 2 = 1 / (v 0 ^ 2 + v 1 ^ 2) := by
        dsimp [σ]
        split_ifs <;> field_simp [hr_pos.ne'] <;> rw [hr2]
      calc (σ * v 0) ^ 2 + (σ * v 1) ^ 2 = σ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by ring
        _ = 1 := by rw [hσ2]; field_simp [hv_ne]
    have hn_pos : 0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1) := by
      dsimp [n, σ]
      split_ifs with h
      · rcases h with hv0 | ⟨hv0, hv1⟩
        · left; positivity
        · right; exact ⟨by simp [hv0], by positivity⟩
      · push_neg at h
        have hneg : -1 / r < 0 := div_neg_of_neg_of_pos (by norm_num) hr_pos
        rcases lt_trichotomy (v 0) 0 with hv0 | hv0 | hv0
        · left; exact mul_pos_of_neg_of_neg hneg hv0
        · right
          refine ⟨by simp [hv0], ?_⟩
          have hv1_ne : v 1 ≠ 0 := by
            intro hv1_0
            apply hv_ne
            simp [hv0, hv1_0]
          have hv1_neg : v 1 < 0 := lt_of_le_of_ne (h.2 hv0) hv1_ne
          exact mul_pos_of_neg_of_neg hneg hv1_neg
        · exact absurd hv0 (not_lt.mpr h.1)
    have hpred : (U.filter (fun u => (fMap t u).2 = a * (fMap t u).1 + b)) =
        U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) := by
      ext u
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro hu
      have hu_pos : 0 < 1 - u 2 := sub_pos.mpr (hU_sphere u hu).2
      dsimp [fMap, shear, proj, n, v]
      constructor
      · intro h
        have h1 : u 1 / (1 - u 2) = a * (u 0 / (1 - u 2) + t * (u 1 / (1 - u 2))) + b := h
        have h2 : (-a) * u 0 + (1 - a * t) * u 1 + (-b) * (1 - u 2) = 0 := by
          field_simp [hu_pos.ne'] at h1
          linarith
        calc σ * (-a) * u 0 + σ * (1 - a * t) * u 1 + σ * (-b) * (1 - u 2)
            = σ * ((-a) * u 0 + (1 - a * t) * u 1 + (-b) * (1 - u 2)) := by ring
          _ = 0 := by rw [h2, mul_zero]
      · intro h
        have h2 : (-a) * u 0 + (1 - a * t) * u 1 + (-b) * (1 - u 2) = 0 := by
          have hmul : σ * ((-a) * u 0 + (1 - a * t) * u 1 + (-b) * (1 - u 2)) = 0 := by
            linarith
          exact (mul_eq_zero.mp hmul).resolve_left hσ_ne
        field_simp [hu_pos.ne']
        linarith
    rw [Finset.filter_image, Finset.card_image_of_injOn (fun u hu v_u hv_u huv =>
      hf_inj (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv_u).1 huv)]
    rw [hpred]
    exact hU_cap n ⟨hn_unit, hn_pos⟩
  · rintro l hl
    rcases Finset.mem_image.mp hl with ⟨n, hn, rfl⟩
    have hdn : n 1 - n 0 * t ≠ 0 := by rw [mul_comm]; exact hC_den n hn
    have hpred : U.filter (fun u => (fMap t u).2 = (lineMap t n).1 * (fMap t u).1 + (lineMap t n).2) =
        U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) := by
      ext u
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro hu
      have hu_pos : 0 < 1 - u 2 := sub_pos.mpr (hU_sphere u hu).2
      dsimp [fMap, shear, proj, lineMap]
      constructor
      · intro h
        have hdn' : n 1 - t * n 0 ≠ 0 := hC_den n hn
        field_simp [hu_pos.ne', hdn, hdn'] at h
        linarith
      · intro h
        have hdn' : n 1 - t * n 0 ≠ 0 := hC_den n hn
        field_simp [hu_pos.ne', hdn, hdn']
        linarith
    rw [Finset.filter_image, Finset.card_image_of_injOn (fun u hu v_u hv_u huv =>
      hf_inj (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv_u).1 huv)]
    rw [hpred]
    exact (hC n hn).2
