import OMAStatements.S_mo_275059

open Matrix

namespace OMA_mo_275059_Proof

private lemma su2_entries {K : Type} [Field K] (σ : K ≃+* K) (g : Matrix (Fin 2) (Fin 2) K)
    (hg : OMA.S_mo_275059.isSU2 σ g) :
    σ (g 0 0) = g 0 0 ∧ σ (g 0 1) = -g 0 1 ∧ σ (g 1 0) = -g 1 0 ∧ σ (g 1 1) = g 1 1 := by
  rcases hg with ⟨hdet, hJ⟩
  have hdet' : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have hinv : g * !![g 1 1, -g 0 1; -g 1 0, g 0 0] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hdet'
    · ring
    · ring
    · linear_combination hdet'
  have hmul : (g.map σ).transpose * OMA.S_mo_275059.J K =
      OMA.S_mo_275059.J K * !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
    calc (g.map σ).transpose * OMA.S_mo_275059.J K
        = (g.map σ).transpose * OMA.S_mo_275059.J K * (g * !![g 1 1, -g 0 1; -g 1 0, g 0 0]) := by
          rw [hinv, Matrix.mul_one]
      _ = ((g.map σ).transpose * OMA.S_mo_275059.J K * g) * !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
          simp [Matrix.mul_assoc]
      _ = OMA.S_mo_275059.J K * !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
          rw [hJ]
  have h00 := congr_fun (congr_fun hmul 0) 0
  have h01 := congr_fun (congr_fun hmul 0) 1
  have h10 := congr_fun (congr_fun hmul 1) 0
  have h11 := congr_fun (congr_fun hmul 1) 1
  simp [OMA.S_mo_275059.J, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  exact ⟨h01, h11, h00, h10⟩

private lemma mem_closure_of_ne_zero {K : Type} [Field K] (σ : K ≃+* K)
    (a b c d : K) (hdet : a * d - b * c = 1)
    (ha : σ a = a) (hc : σ c = -c) (hd : σ d = d) (hc0 : c ≠ 0) :
    !![a, b; c, d] ∈ Submonoid.closure (OMA.S_mo_275059.unipotentGen σ) := by
  let x := (a - 1) / c
  let y := (d - 1) / c
  have hx : σ x = -x := by
    simp [x, map_div₀, map_sub, ha, hc, div_neg]
  have hy : σ y = -y := by
    simp [y, map_div₀, map_sub, hd, hc, div_neg]
  have h1 : !![1, x; 0, 1] ∈ Submonoid.closure (OMA.S_mo_275059.unipotentGen σ) :=
    Submonoid.subset_closure (Or.inl ⟨x, hx, rfl⟩)
  have h2 : !![1, 0; c, 1] ∈ Submonoid.closure (OMA.S_mo_275059.unipotentGen σ) :=
    Submonoid.subset_closure (Or.inr ⟨c, hc, rfl⟩)
  have h3 : !![1, y; 0, 1] ∈ Submonoid.closure (OMA.S_mo_275059.unipotentGen σ) :=
    Submonoid.subset_closure (Or.inl ⟨y, hy, rfl⟩)
  have heq : !![1, x; 0, 1] * !![1, 0; c, 1] * !![1, y; 0, 1] = !![a, b; c, d] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, x, y]
    · field_simp [hc0]; ring
    · field_simp [hc0]; linear_combination hdet
    · field_simp [hc0]; ring
  rw [← heq]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ h1 h2) h3

end OMA_mo_275059_Proof

theorem OMA.solution : type_of% @OMA.S_mo_275059.main := by
  intro K _ σ hinv hne g hg
  have ⟨ha, hb, hc, hd⟩ := OMA_mo_275059_Proof.su2_entries σ g hg
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hg.1
  have hgeq : g = !![g 0 0, g 0 1; g 1 0, g 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hgeq]
  by_cases hc0 : g 1 0 ≠ 0
  · exact OMA_mo_275059_Proof.mem_closure_of_ne_zero σ (g 0 0) (g 0 1) (g 1 0) (g 1 1)
      hdet ha hc hd hc0
  · push Not at hc0
    rcases hne with ⟨z, hz⟩
    let u := z - σ z
    have hu0 : u ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    have hu : σ u = -u := by
      simp [u, map_sub, hinv]
    have ha0 : g 0 0 ≠ 0 := by
      intro h0
      rw [h0, hc0] at hdet
      norm_num at hdet
    have hneg_u : σ (-u) = -(-u) := by simp [hu]
    have hL : !![1, 0; -u, 1] ∈ Submonoid.closure (OMA.S_mo_275059.unipotentGen σ) :=
      Submonoid.subset_closure (Or.inr ⟨-u, hneg_u, rfl⟩)
    have hR : !![g 0 0, g 0 1; u * g 0 0, u * g 0 1 + g 1 1] ∈
        Submonoid.closure (OMA.S_mo_275059.unipotentGen σ) := by
      apply OMA_mo_275059_Proof.mem_closure_of_ne_zero σ (g 0 0) (g 0 1) (u * g 0 0)
        (u * g 0 1 + g 1 1)
      · rw [hc0] at hdet; linear_combination hdet
      · exact ha
      · simp [map_mul, hu, ha]
      · simp [map_add, map_mul, hu, hb, hd]
      · exact mul_ne_zero hu0 ha0
    have heq : !![1, 0; -u, 1] * !![g 0 0, g 0 1; u * g 0 0, u * g 0 1 + g 1 1] =
        !![g 0 0, g 0 1; g 1 0, g 1 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hc0]
    rw [← heq]
    exact Submonoid.mul_mem _ hL hR
