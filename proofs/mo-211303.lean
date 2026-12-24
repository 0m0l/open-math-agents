import OMAStatements.S_mo_211303

open OMA.S_mo_211303
open Matrix

private theorem minors (z : Fin 6 → ℂ) (h : ∀ i, veroneseQ i z = 0) :
    ∃ v : Fin 3 → ℂ, z = veronese2 v := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  simp only [veroneseQ, sub_eq_zero] at h0 h1 h2 h3 h4 h5
  by_cases A : z 0 = 0
  · by_cases B : z 1 = 0
    · have D : z 3 = 0 := by simpa [A] using h2.symm
      have E : z 4 = 0 := by simpa [A] using h1.symm
      have F : z 5 = 0 := by simpa [B] using h0.symm
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (z 2) (n := 2) (by decide)
      refine ⟨![0, 0, r], ?_⟩
      funext i
      fin_cases i <;> simp [veronese2, A, B, D, E, F, hr]
    · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (z 1) (n := 2) (by decide)
      have R : r ≠ 0 := by intro e; apply B; simpa [e] using hr.symm
      refine ⟨![z 3 / r, r, z 5 / r], ?_⟩
      funext i
      fin_cases i <;> simp [veronese2, hr] <;>
        field_simp <;> rw [hr] <;> first | linear_combination h2 | linear_combination h0 | linear_combination -h4
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (z 0) (n := 2) (by decide)
    have R : r ≠ 0 := by intro e; apply A; simpa [e] using hr.symm
    refine ⟨![r, z 3 / r, z 4 / r], ?_⟩
    funext i
    fin_cases i <;> simp [veronese2, hr] <;>
      field_simp <;> rw [hr] <;> first | linear_combination h2 | linear_combination h1 | linear_combination -h3

private theorem planeKernel (a b c : ℂ) (v : Fin 6 → ℂ) :
    v ∈ LinearMap.ker (Matrix.toLin' (veronesePlaneMat a b c)) ↔
      b * v 2 = 0 ∧ a * v 2 = 0 ∧
      b * v 0 + a * v 1 + (-2 * c) * v 3 = 0 ∧ (-2 * c) * v 2 = 0 ∧
      (-2 * b) * v 4 + (2 * c) * v 5 = 0 ∧
      (2 * c) * v 4 + (-2 * a) * v 5 = 0 := by
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, funext_iff]
  simp [Fin.forall_fin_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    veronesePlaneMat, add_assoc]

private theorem planeDim (a b c : ℂ) :
    2 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (veronesePlaneMat a b c))) := by
  let K := LinearMap.ker (Matrix.toLin' (veronesePlaneMat a b c))
  suffices H : ∃ f : (Fin 2 → ℂ) →ₗ[ℂ] K, Function.Injective f by
    obtain ⟨f, hf⟩ := H
    simpa using LinearMap.finrank_le_finrank_of_injective hf
  let E : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) :=
    { toFun := fun v => if b ≠ 0 then ![-(a * v 0 + (-2 * c) * v 1) / b, v 0, 0, v 1, 0, 0]
        else if a ≠ 0 then ![v 0, -((-2 * c) * v 1) / a, 0, v 1, 0, 0]
        else ![v 0, v 1, 0, 0, 0, 0]
      map_add' := by
        intro x y
        split_ifs <;> funext k <;> fin_cases k <;> simp <;> ring
      map_smul' := by
        intro t x
        split_ifs <;> funext k <;> fin_cases k <;> simp <;> ring }
  have hE : ∀ v, E v ∈ K := by
    intro v
    change E v ∈ LinearMap.ker _ 
    rw [planeKernel]
    by_cases hb : b = 0
    · by_cases ha : a = 0
      · simp [E, hb, ha]
      · simp [E, hb, ha]
        field_simp [ha] <;> ring
    · simp [E, hb]
      field_simp [hb] <;> ring
  refine ⟨E.codRestrict K hE, ?_⟩
  intro x y h
  have hh : E x = E y := congrArg Subtype.val h
  funext k
  by_cases hb : b = 0
  · by_cases ha : a = 0
    · fin_cases k
      · simpa [E, hb, ha] using congrFun hh 0
      · simpa [E, hb, ha] using congrFun hh 1
    · fin_cases k
      · simpa [E, hb, ha] using congrFun hh 0
      · simpa [E, hb, ha] using congrFun hh 3
  · fin_cases k
    · simpa [E, hb] using congrFun hh 1
    · simpa [E, hb] using congrFun hh 3

theorem OMA.solution : type_of% @OMA.S_mo_211303.main := by
  refine ⟨by decide, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro c h
    funext i
    have H (j k : Fin 6) := h (fun l => if l = j ∨ l = k then 1 else 0)
    have h0 : c 0 = 0 := by simpa [Fin.sum_univ_succ, veroneseQ] using H 1 2
    have h1 : c 1 = 0 := by simpa [Fin.sum_univ_succ, veroneseQ] using H 0 2
    have h2 : c 2 = 0 := by simpa [Fin.sum_univ_succ, veroneseQ] using H 0 1
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · simpa [Fin.sum_univ_succ, veroneseQ, h0, h1, h2] using H 3 4
    · simpa [Fin.sum_univ_succ, veroneseQ, h0, h1, h2] using H 3 5
    · simpa [Fin.sum_univ_succ, veroneseQ, h0, h1, h2] using H 4 5
  · intro z
    refine ⟨minors z, ?_⟩
    rintro ⟨v, rfl⟩ i
    fin_cases i <;> simp [veroneseQ, veronese2] <;> ring
  · intro a b c z
    simp [Fin.sum_univ_succ, veronesePlaneMat, veroneseQ]
    ring
  · intro a b c
    refine ⟨?_, ?_, planeDim a b c⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · rw [← LinearMap.det_toLin', LinearMap.det_eq_zero_iff_ker_ne_bot]
      intro h
      have hd := planeDim a b c
      rw [h, finrank_bot] at hd
      exact (by decide : ¬ (2 ≤ 0)) hd
  · let K := LinearMap.ker (Matrix.toLin' (veronesePlaneMat 1 1 0))
    apply le_antisymm _ (planeDim 1 1 0)
    let f : K →ₗ[ℂ] (Fin 2 → ℂ) :=
      LinearMap.pi (fun i => (LinearMap.proj (if i = 0 then 0 else 3)).comp K.subtype)
    have hf : Function.Injective f := by
      intro x y h
      have hx := (planeKernel 1 1 0 x.val).mp x.property
      have hy := (planeKernel 1 1 0 y.val).mp y.property
      have h0 : x.val 0 = y.val 0 := congrFun h 0
      have h3 : x.val 3 = y.val 3 := congrFun h 1
      simp at hx hy
      apply Subtype.ext
      funext i
      fin_cases i
      · exact h0
      · change x.val 1 = y.val 1
        linear_combination hx.2.1 - hy.2.1 - h0
      · exact hx.1.trans hy.1.symm
      · exact h3
      · exact hx.2.2.1.trans hy.2.2.1.symm
      · exact hx.2.2.2.trans hy.2.2.2.symm
    simpa using LinearMap.finrank_le_finrank_of_injective hf
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [ne_eq, ← LinearMap.det_toLin', LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff]
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, funext_iff] at hv
    simp [Fin.forall_fin_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      veroneseSumMat] at hv
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hv
    funext i
    fin_cases i
    · change v 0 = 0
      linear_combination (h1 + h2 - h0) / 2
    · change v 1 = 0
      linear_combination (h0 + h2 - h1) / 2
    · change v 2 = 0
      linear_combination (h0 + h1 - h2) / 2
    · exact h3
    · exact h4
    · exact h5
