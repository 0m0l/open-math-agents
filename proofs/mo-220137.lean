import OMAStatements.S_mo_220137

open MeasureTheory Set OMA.S_mo_220137

namespace OMADisproof220137

/-- The distortion: identity up to `1/2`, then `3/4` below `1`, then `1`. -/
noncomputable def F (v : ℝ) : ℝ := if v ≤ 1/2 then v else if v < 1 then 3/4 else 1

lemma F_mono : Monotone F := by
  intro x y h
  unfold F
  split_ifs <;> linarith

lemma F_eq_zero {v : ℝ} (h : F v = 0) : v = 0 := by
  unfold F at h
  split_ifs at h <;> linarith

lemma F_eq_one {v : ℝ} (hv : v ≤ 1) (h : F v = 1) : v = 1 := by
  unfold F at h
  split_ifs at h <;> linarith

lemma F_inj {a b : ℝ} (hab : a + b ≤ 1) (h : F a = F b) :
    a = b := by
  unfold F at h
  split_ifs at h <;> linarith

lemma vol_unit : volume (Icc (0:ℝ) 1) = 1 := by
  simp [Real.volume_Icc]

lemma adm_fin {A : Set ℝ} (hA : Adm A) : volume A ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [vol_unit]; exact ENNReal.one_ne_top) (measure_mono hA.2)

lemma adm_le_one {A : Set ℝ} (hA : Adm A) : (volume A).toReal ≤ 1 := by
  have := ENNReal.toReal_mono (by rw [vol_unit]; exact ENNReal.one_ne_top) (measure_mono hA.2)
  rwa [vol_unit, ENNReal.toReal_one] at this

lemma vol_union {A B : Set ℝ} (hA : Adm A) (hB : Adm B) (hd : Disjoint A B) :
    (volume (A ∪ B)).toReal = (volume A).toReal + (volume B).toReal := by
  rw [measure_union hd hB.1, ENNReal.toReal_add (adm_fin hA) (adm_fin hB)]

lemma adm_diff {A B : Set ℝ} (hA : Adm A) (hB : Adm B) : Adm (B \ A) :=
  ⟨hB.1.diff hA.1, sdiff_subset.trans hB.2⟩

lemma adm_union {A B : Set ℝ} (hA : Adm A) (hB : Adm B) : Adm (A ∪ B) :=
  ⟨hA.1.union hB.1, union_subset hA.2 hB.2⟩

lemma hyp_null : ∀ A, Adm A → volume A = 0 → F (volume A).toReal = 0 := by
  intro A _ h
  simp [h, F]

lemma hyp_mono : ∀ A B, Adm A → Adm B → A ⊆ B → F (volume A).toReal ≤ F (volume B).toReal := by
  intro A B _ hB hAB
  exact F_mono (ENNReal.toReal_mono (adm_fin hB) (measure_mono hAB))

lemma hyp_whole : F (volume (Icc (0:ℝ) 1)).toReal = 1 := by
  rw [vol_unit, ENNReal.toReal_one]
  norm_num [F]

lemma g_add : Additive (fun A => (volume A).toReal) := by
  intro A B hA hB hd
  exact vol_union hA hB hd

lemma g_none : ∀ A, Adm A → F (volume A).toReal = 0 → (volume A).toReal = 0 := by
  intro A _ h
  exact F_eq_zero h

lemma g_whole : ∀ A, Adm A → F (volume A).toReal = 1 → (volume A).toReal = 1 := by
  intro A hA h
  exact F_eq_one (adm_le_one hA) h

lemma g_middle : ∀ A B C, Adm A → Adm B → Adm C → A ⊆ B → B ⊆ C →
    F (volume (C \ B)).toReal = F (volume (B \ A)).toReal →
    (volume B).toReal = ((volume C).toReal + (volume A).toReal) / 2 := by
  intro A B C hA hB hC hAB hBC hf
  have hCB : Adm (C \ B) := adm_diff hB hC
  have hBA : Adm (B \ A) := adm_diff hA hB
  have hd : Disjoint (C \ B) (B \ A) := Disjoint.mono_right sdiff_subset disjoint_sdiff_left
  have hab : (volume (C \ B)).toReal + (volume (B \ A)).toReal ≤ 1 := by
    rw [← vol_union hCB hBA hd]
    exact adm_le_one (adm_union hCB hBA)
  have heq := F_inj hab hf
  have hB' : (volume B).toReal = (volume A).toReal + (volume (B \ A)).toReal := by
    rw [← vol_union hA hBA disjoint_sdiff_right, union_sdiff_cancel hAB]
  have hC' : (volume C).toReal = (volume B).toReal + (volume (C \ B)).toReal := by
    rw [← vol_union hB hCB disjoint_sdiff_right, union_sdiff_cancel hBC]
  linarith

end OMADisproof220137

open OMADisproof220137 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220137.main) := by
  intro h
  obtain ⟨ν, hν, φ, hφ, hf⟩ := h (fun A => F (volume A).toReal) hyp_null hyp_mono hyp_whole
    ⟨fun A => (volume A).toReal, g_add, g_none, g_whole, g_middle⟩
  have hf' : ∀ A, Adm A → F (volume A).toReal = φ (ν A) := hf
  have hA : Adm (Icc (0:ℝ) (6/10)) :=
    ⟨measurableSet_Icc, Icc_subset_Icc le_rfl (by norm_num)⟩
  have hD : Adm (Ioc (6/10:ℝ) (7/10)) :=
    ⟨measurableSet_Ioc, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have hE : Adm (∅ : Set ℝ) := ⟨MeasurableSet.empty, empty_subset _⟩
  have hAD := adm_union hA hD
  have disj : Disjoint (Icc (0:ℝ) (6/10)) (Ioc (6/10:ℝ) (7/10)) :=
    Set.disjoint_left.2 fun x h1 h2 => by linarith [h1.2, h2.1]
  have v1 : F (volume (Icc (0:ℝ) (6/10))).toReal = 3/4 := by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num [F]
  have v2 : F (volume (Icc (0:ℝ) (6/10) ∪ Ioc (6/10) (7/10))).toReal = 3/4 := by
    rw [Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num), Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num [F]
  have v3 : F (volume (Ioc (6/10:ℝ) (7/10))).toReal = 1/10 := by
    rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num [F]
  have v4 : F (volume (∅ : Set ℝ)).toReal = 0 := by
    simp [F]
  have hAD' := hν _ _ hA hD disj
  have hE' : ν ∅ = ν ∅ + ν ∅ := by
    have := hν ∅ ∅ hE hE (disjoint_empty _)
    rwa [union_self] at this
  have e1 : φ (ν (Icc (0:ℝ) (6/10))) = φ (ν (Icc (0:ℝ) (6/10)) + ν (Ioc (6/10:ℝ) (7/10))) := by
    rw [← hAD', ← hf' _ hA, ← hf' _ hAD, v1, v2]
  have e2 : ν (Ioc (6/10:ℝ) (7/10)) = 0 := by
    have := hφ.injective e1
    linarith
  have e3 : ν ∅ = 0 := by linarith
  have : (1/10 : ℝ) = 0 := by
    rw [← v3, ← v4, hf' _ hD, hf' _ hE, e2, e3]
  norm_num at this
