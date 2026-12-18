import OMAStatements.S_mo_453589

namespace OMA.P_mo_453589

open Matrix Polynomial Finset Filter Topology
open OMA.S_mo_453589

/-! ### Section 1: Basic `Hurwitz`, `charpoly`, and sufficiency -/

private noncomputable def ofRealM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  A.map (fun r => (r : ℂ))

private lemma ofRealM_one {n : ℕ} :
    ofRealM (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [ofRealM, Matrix.one_apply, h]

private lemma ofRealM_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    ofRealM (A + B) = ofRealM A + ofRealM B := by
  ext i j; simp [ofRealM]

private lemma ofRealM_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    ofRealM (A - B) = ofRealM A - ofRealM B := by
  ext i j; simp [ofRealM]

private lemma ofRealM_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ofRealM (-A) = -ofRealM A := by
  ext i j; simp [ofRealM]

private lemma ofRealM_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ofRealM (c • A) = (c : ℂ) • ofRealM A := by
  ext i j; simp [ofRealM]

private lemma ofRealM_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    ofRealM (A * B) = ofRealM A * ofRealM B := by
  ext i j
  simp [ofRealM, Matrix.mul_apply]

private lemma ofRealM_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ofRealM Aᵀ = (ofRealM A)ᵀ := by
  ext i j; simp [ofRealM]

private lemma ofRealM_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (ofRealM A).det = (A.det : ℂ) := by
  change (Complex.ofRealHom.mapMatrix A).det = Complex.ofRealHom A.det
  exact (Complex.ofRealHom.map_det A).symm

private lemma ofRealM_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    ofRealM A⁻¹ = (ofRealM A)⁻¹ := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  symm
  apply Matrix.inv_eq_left_inv
  rw [← ofRealM_mul, Matrix.nonsing_inv_mul A hu, ofRealM_one]

private lemma charpoly_eval_eq_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    M.charpoly.eval z = (z • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det := by
  rw [Matrix.charpoly, Matrix.charmatrix]
  have h : (Polynomial.evalRingHom z).mapMatrix (Matrix.scalar (Fin n) X - C.mapMatrix M) =
      z • (1 : Matrix (Fin n) (Fin n) ℂ) - M := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, Matrix.one_apply, hij]
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, h]

private lemma charpoly_isRoot_iff_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    M.charpoly.IsRoot z ↔ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det = 0 := by
  rw [Polynomial.IsRoot, charpoly_eval_eq_det]

private lemma hurwitz_iff_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Hurwitz A ↔ ∀ z : ℂ, (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM A).det = 0 → z.re < 0 := by
  constructor <;> intro h z hz
  · exact h z ((charpoly_isRoot_iff_det (ofRealM A) z).mpr hz)
  · exact h z ((charpoly_isRoot_iff_det (ofRealM A) z).mp hz)

private lemma hurwitz_conj {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    Hurwitz (A⁻¹ * B * A) ↔ Hurwitz B := by
  have hAC : (ofRealM A).det ≠ 0 := by
    rw [ofRealM_det]; exact Complex.ofReal_ne_zero.mpr hA
  have huC : IsUnit (ofRealM A).det := isUnit_iff_ne_zero.mpr hAC
  have hdet : ∀ z : ℂ,
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (A⁻¹ * B * A)).det =
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM B).det := by
    intro z
    have hmat : z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (A⁻¹ * B * A) =
        (ofRealM A)⁻¹ * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM B) * ofRealM A := by
      rw [ofRealM_mul, ofRealM_mul, ofRealM_inv A hA]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      rw [Matrix.nonsing_inv_mul _ huC]
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    have : (ofRealM A).det⁻¹ * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM B).det * (ofRealM A).det =
        ((ofRealM A).det⁻¹ * (ofRealM A).det) * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM B).det := by ring
    rw [this, inv_mul_cancel₀ hAC, one_mul]
  simp only [hurwitz_iff_det, hdet]

private lemma hurwitz_transpose {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    Hurwitz Bᵀ ↔ Hurwitz B := by
  have hdet : ∀ z : ℂ,
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM Bᵀ).det =
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM B).det := by
    intro z
    rw [ofRealM_transpose, ← Matrix.det_transpose]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm]
  simp only [hurwitz_iff_det, hdet]

private lemma hurwitz_smul {n : ℕ} {c : ℝ} (hc : 0 < c) (B : Matrix (Fin n) (Fin n) ℝ) :
    Hurwitz (c • B) ↔ Hurwitz B := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  have hdet : ∀ z : ℂ,
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (c • B)).det = 0 ↔
      (((c⁻¹ : ℝ) * z) • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM B).det = 0 := by
    intro z
    have hmat : z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (c • B) =
        (c : ℂ) • (((c⁻¹ : ℝ) * z) • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM B) := by
      rw [ofRealM_smul, smul_sub, smul_smul]
      congr 2
      push_cast
      field_simp [hcC]
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
    simp [pow_ne_zero n hcC]
  rw [hurwitz_iff_det, hurwitz_iff_det]
  constructor
  · intro h z hz
    have hz' : (((c : ℂ) * z) • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (c • B)).det = 0 := by
      rw [hdet]
      have hcz : ((c⁻¹ : ℝ) : ℂ) * ((c : ℂ) * z) = z := by
        push_cast; field_simp [hcC]
      rw [hcz]; exact hz
    have hre := h ((c : ℂ) * z) hz'
    have : ((c : ℂ) * z).re = c * z.re := by simp
    rw [this] at hre
    nlinarith
  · intro h z hz
    have hz' := (hdet z).mp hz
    have hre := h ((c⁻¹ : ℝ) * z) hz'
    have : (((c⁻¹ : ℝ) : ℂ) * z).re = c⁻¹ * z.re := by simp
    rw [this] at hre
    have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
    nlinarith

private lemma sufficiency {n : ℕ}
    (f : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hc : 0 < c) (hA : A.det ≠ 0)
    (hf : (∀ B, f B = c • (A⁻¹ * B * A)) ∨ (∀ B, f B = c • (A⁻¹ * Bᵀ * A))) :
    ∀ B, Hurwitz (f B) ↔ Hurwitz B := by
  intro B
  rcases hf with h | h
  · rw [h B, hurwitz_smul hc, hurwitz_conj A B hA]
  · rw [h B, hurwitz_smul hc, hurwitz_conj A Bᵀ hA, hurwitz_transpose]

/-! ### Section 2: `n = 1` case, Hurwitz determinant sign, and Recession Cone -/

private lemma hurwitz_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) :
    Hurwitz A ↔ A 0 0 < 0 := by
  rw [hurwitz_iff_det]
  have hdet : ∀ z : ℂ, (z • (1 : Matrix (Fin 1) (Fin 1) ℂ) - ofRealM A).det = z - (A 0 0 : ℂ) := by
    intro z
    rw [Matrix.det_unique]
    simp [ofRealM]
  simp only [hdet, sub_eq_zero]
  constructor
  · intro h
    have := h (A 0 0 : ℂ) rfl
    simpa using this
  · intro h z hz
    rw [hz]; simpa using h

private lemma main_n_eq_one
    (f : Matrix (Fin 1) (Fin 1) ℝ ≃ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℝ)
    (hf : ∀ B, Hurwitz (f B) ↔ Hurwitz B) :
    ∃ (c : ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ),
      0 < c ∧ A.det ≠ 0 ∧
        ((∀ B, f B = c • (A⁻¹ * B * A)) ∨ (∀ B, f B = c • (A⁻¹ * Bᵀ * A))) := by
  let c : ℝ := f 1 0 0
  have h1 : Hurwitz (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hurwitz_fin_one]; norm_num
  have hf1 : Hurwitz (f (-1)) := (hf (-1)).mpr h1
  rw [map_neg, hurwitz_fin_one] at hf1
  have hc : 0 < c := by
    change 0 < f 1 0 0
    have : (-f 1) 0 0 = -(f 1 0 0) := rfl
    linarith
  refine ⟨c, 1, hc, by simp, Or.inl ?_⟩
  intro B
  have hB : B = (B 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp
  conv_lhs => rw [hB, map_smul]
  ext i j
  fin_cases i; fin_cases j
  simp [c, mul_comm]

private lemma real_charpoly_eval_eq_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    A.charpoly.eval t = (t • (1 : Matrix (Fin n) (Fin n) ℝ) - A).det := by
  rw [Matrix.charpoly, Matrix.charmatrix]
  have h : (Polynomial.evalRingHom t).mapMatrix (Matrix.scalar (Fin n) X - C.mapMatrix A) =
      t • (1 : Matrix (Fin n) (Fin n) ℝ) - A := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, Matrix.one_apply, hij]
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, h]

private lemma hurwitz_det_neg_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Hurwitz A) :
    0 < (-A).det := by
  have hp0 : A.charpoly.eval 0 = (-A).det := by
    rw [real_charpoly_eval_eq_det]; simp
  have hno : ∀ t : ℝ, 0 ≤ t → A.charpoly.eval t ≠ 0 := by
    intro t ht hev
    have hdet : ((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM A).det = 0 := by
      have : (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM A =
          ofRealM (t • (1 : Matrix (Fin n) (Fin n) ℝ) - A) := by
        rw [ofRealM_sub, ofRealM_smul, ofRealM_one]
      rw [this, ofRealM_det]
      rw [real_charpoly_eval_eq_det] at hev
      simp [hev]
    have hre := (hurwitz_iff_det A).mp hA (t : ℂ) hdet
    simp at hre
    linarith
  by_cases hn : n = 0
  · subst hn; simp
  have hdeg : 0 < A.charpoly.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega
  have hlead : 0 < A.charpoly.leadingCoeff := by
    rw [(Matrix.charpoly_monic A).leadingCoeff]; norm_num
  have htend : Tendsto (fun t : ℝ => A.charpoly.eval t) atTop atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg A.charpoly
      (by rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic A).ne_zero]; exact_mod_cast hdeg)
      (le_of_lt hlead)
  obtain ⟨T, hT0, hTp⟩ : ∃ T : ℝ, 0 ≤ T ∧ 0 < A.charpoly.eval T := by
    have h1 := tendsto_atTop.mp htend 1
    rw [Filter.eventually_atTop] at h1
    obtain ⟨M, hM⟩ := h1
    refine ⟨max 0 M, le_max_left _ _, by linarith [hM (max 0 M) (le_max_right _ _)]⟩
  rw [← hp0]
  by_contra hle
  push Not at hle
  have hlt : A.charpoly.eval 0 < 0 := lt_of_le_of_ne hle (hno 0 le_rfl)
  have hmem : (0 : ℝ) ∈ Set.Icc (A.charpoly.eval 0) (A.charpoly.eval T) := ⟨le_of_lt hlt, le_of_lt hTp⟩
  have hcont : ContinuousOn (fun t : ℝ => A.charpoly.eval t) (Set.Icc 0 T) :=
    A.charpoly.continuous.continuousOn
  obtain ⟨t, ht, htz⟩ := intermediate_value_Icc hT0 hcont hmem
  exact hno t ht.1 htz

private lemma exists_non_eigenvector_of_not_scalar {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℝ) (hns : ∀ c : ℝ, D ≠ c • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ∃ v : Fin n → ℝ, ∀ c : ℝ, D *ᵥ v ≠ c • v := by
  by_contra hall
  push Not at hall
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact hns 0 (by ext i; exact Fin.elim0 i)
  choose lam hlam using hall
  have hdiag : ∀ i j : Fin n, i ≠ j → D j i = 0 := by
    intro i j hij
    have h := congr_fun (hlam (Pi.single i 1)) j
    simp [Matrix.mulVec_single, Pi.single_apply, hij] at h
    exact h
  have heq : ∀ i j : Fin n, lam (Pi.single i 1) = lam (Pi.single j 1) := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    have hsum := hlam (Pi.single i 1 + Pi.single j 1)
    rw [Matrix.mulVec_add, hlam (Pi.single i 1), hlam (Pi.single j 1)] at hsum
    have hi := congr_fun hsum i
    have hj := congr_fun hsum j
    simp [Pi.single_apply, hij, Ne.symm hij] at hi hj
    linarith
  let c0 : ℝ := lam (Pi.single ⟨0, hn⟩ 1)
  apply hns c0
  ext j i
  by_cases hij : i = j
  · subst hij
    have h := congr_fun (hlam (Pi.single i 1)) i
    simp [Matrix.mulVec_single] at h
    rw [h, heq i ⟨0, hn⟩]
    simp [c0]
  · rw [hdiag i j hij]
    simp [Ne.symm hij]

private lemma exists_conj_first_col_e1 {n : ℕ} (hn : 2 ≤ n)
    (D : Matrix (Fin n) (Fin n) ℝ) (hns : ∀ c : ℝ, D ≠ c • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.det ≠ 0 ∧
      ∀ i : Fin n, (P⁻¹ * D * P) i ⟨0, by omega⟩ = if i = ⟨1, by omega⟩ then 1 else 0 := by
  obtain ⟨v, hv⟩ := exists_non_eigenvector_of_not_scalar D hns
  have hv0 : v ≠ 0 := fun h => hv 0 (by simp [h])
  let f2 : Fin 2 → (Fin n → ℝ) := ![v, D *ᵥ v]
  have hli2 : LinearIndependent ℝ f2 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h01 : g 0 • v + g 1 • (D *ᵥ v) = 0 := by
      simpa [Fin.sum_univ_two, f2] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      apply hv (-(g 0 / g 1))
      ext i
      have hi := congr_fun h01 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      field_simp [h1]
      linarith
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at h01
      exact (smul_eq_zero.mp h01).resolve_right hv0
    intro i; fin_cases i <;> assumption
  let S : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range f2)
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let bS : Module.Basis (Fin 2) ℝ S := Module.Basis.span hli2
  let bT := Module.finBasis ℝ T
  have hdimS : Module.finrank ℝ S = 2 := by
    rw [Module.finrank_eq_card_basis bS, Fintype.card_fin]
  have hdimT : Module.finrank ℝ T = n - 2 := by
    have htot := Submodule.finrank_add_eq_of_isCompl hST
    rw [Module.finrank_pi, Fintype.card_fin, hdimS] at htot
    omega
  let eT : Fin (n - 2) ≃ Fin (Module.finrank ℝ T) := finCongr hdimT.symm
  let eFin : Fin 2 ⊕ Fin (n - 2) ≃ Fin n :=
    (finSumFinEquiv).trans (finCongr (by omega))
  let bProd : Module.Basis (Fin 2 ⊕ Fin (n - 2)) ℝ (Fin n → ℝ) :=
    (bS.prod (bT.reindex eT.symm)).map (Submodule.prodEquivOfIsCompl S T hST)
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := bProd.reindex eFin
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => b j i
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (b.repr (Pi.single j 1)) i
  have hPQ : P * Q = 1 := by
    ext i j
    simp only [Matrix.mul_apply, P, Q, Matrix.of_apply, Matrix.one_apply]
    have hsum := congr_fun (b.sum_repr (Pi.single j (1 : ℝ))) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hPdet : P.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hPQ
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have huP : IsUnit P.det := isUnit_iff_ne_zero.mpr hPdet
  have hPe : ∀ j : Fin n, P *ᵥ Pi.single j 1 = b j := by
    intro j; ext i; simp [P, Matrix.mulVec_single]
  have he0 : eFin.symm ⟨0, by omega⟩ = Sum.inl 0 := by
    apply eFin.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [eFin]
  have he1 : eFin.symm ⟨1, by omega⟩ = Sum.inl 1 := by
    apply eFin.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [eFin]
  have hb0 : b ⟨0, by omega⟩ = v := by
    have h1 : b ⟨0, by omega⟩ = bProd (Sum.inl 0) := by
      dsimp only [b]; rw [Module.Basis.reindex_apply, he0]
    rw [h1]
    dsimp only [bProd]
    rw [Module.Basis.map_apply, Module.Basis.prod_apply]
    simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
    change (bS 0 : Fin n → ℝ) + (0 : T) = v
    rw [Submodule.coe_zero, add_zero]
    exact congrArg Subtype.val (Module.Basis.span_apply hli2 0)
  have hb1 : b ⟨1, by omega⟩ = D *ᵥ v := by
    have h1 : b ⟨1, by omega⟩ = bProd (Sum.inl 1) := by
      dsimp only [b]; rw [Module.Basis.reindex_apply, he1]
    rw [h1]
    dsimp only [bProd]
    rw [Module.Basis.map_apply, Module.Basis.prod_apply]
    simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
    change (bS 1 : Fin n → ℝ) + (0 : T) = D *ᵥ v
    rw [Submodule.coe_zero, add_zero]
    exact congrArg Subtype.val (Module.Basis.span_apply hli2 1)
  refine ⟨P, hPdet, ?_⟩
  have hcol : (P⁻¹ * D * P) *ᵥ Pi.single ⟨0, by omega⟩ 1 = Pi.single ⟨1, by omega⟩ 1 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hPe ⟨0, by omega⟩, hb0, ← hb1, ← hPe ⟨1, by omega⟩,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P huP, Matrix.one_mulVec]
  intro i
  have hi := congr_fun hcol i
  simpa [Matrix.mulVec_single, Pi.single_apply] using hi

private noncomputable def testB {n : ℕ} (hn : 2 ≤ n) (M R : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 0 then -1
    else if i.val = 0 ∧ j.val = 1 then M
    else if i.val = 1 ∧ j.val = 0 then -M⁻¹
    else if i.val = 1 ∧ j.val = 1 then -1
    else if i = j ∧ 2 ≤ i.val then -R
    else 0

private lemma perm_fix_ge_two_eq {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (hfix : ∀ i : Fin n, 2 ≤ i.val → σ i = i) :
    σ = 1 ∨ σ = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h0 : σ i0 = i0 ∨ σ i0 = i1 := by
    by_contra h
    push Not at h
    have hge : 2 ≤ (σ i0).val := by
      have h0' : (σ i0).val ≠ 0 := fun hv => h.1 (Fin.ext hv)
      have h1' : (σ i0).val ≠ 1 := fun hv => h.2 (Fin.ext hv)
      omega
    exact h.1 (σ.injective (hfix (σ i0) hge))
  have h1 : σ i1 = i0 ∨ σ i1 = i1 := by
    by_contra h
    push Not at h
    have hge : 2 ≤ (σ i1).val := by
      have h0' : (σ i1).val ≠ 0 := fun hv => h.1 (Fin.ext hv)
      have h1' : (σ i1).val ≠ 1 := fun hv => h.2 (Fin.ext hv)
      omega
    exact h.2 (σ.injective (hfix (σ i1) hge))
  rcases h0 with h0 | h0
  · left; ext i
    change (σ i).val = i.val
    by_cases hi : 2 ≤ i.val
    · rw [hfix i hi]
    · have : i = i0 ∨ i = i1 := by
        by_cases hiz : i.val = 0
        · left; exact Fin.ext hiz
        · right; apply Fin.ext; change i.val = 1; omega
      rcases this with rfl | rfl
      · rw [h0]
      · rcases h1 with h1 | h1
        · exfalso; exact hi01 (σ.injective (h0.trans h1.symm))
        · rw [h1]
  · right; ext i
    change (σ i).val = (Equiv.swap i0 i1 i).val
    by_cases hi : 2 ≤ i.val
    · rw [hfix i hi, Equiv.swap_apply_of_ne_of_ne
        (fun h => by subst h; simp [i0] at hi)
        (fun h => by subst h; simp [i1] at hi)]
    · have : i = i0 ∨ i = i1 := by
        by_cases hiz : i.val = 0
        · left; exact Fin.ext hiz
        · right; apply Fin.ext; change i.val = 1; omega
      rcases this with rfl | rfl
      · simp [h0]
      · rcases h1 with h1 | h1
        · simp [h1]
        · exfalso; exact hi01 (σ.injective (h0.trans h1.symm))

private lemma hurwitz_testB {n : ℕ} (hn : 2 ≤ n) {M R : ℝ} (hM : 0 < M) (hR : 0 < R) :
    Hurwitz (testB hn M R) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  rw [hurwitz_iff_det]
  intro z hz
  let A : Matrix (Fin n) (Fin n) ℂ := z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (testB hn M R)
  have hA_off : ∀ i j : Fin n, 2 ≤ i.val → i ≠ j → A i j = 0 := by
    intro i j hi hij
    have hi0' : i.val ≠ 0 := by omega
    have hi1' : i.val ≠ 1 := by omega
    simp [A, ofRealM, testB, hi0', hi1', hij]
  have hA_diag : ∀ i : Fin n, 2 ≤ i.val → A i i = z + (R : ℂ) := by
    intro i hi
    have hi0' : i.val ≠ 0 := by omega
    have hi1' : i.val ≠ 1 := by omega
    simp [A, ofRealM, testB, hi0', hi1', hi, sub_neg_eq_add]
  have hterm0 : ∀ σ : Equiv.Perm (Fin n),
      σ ≠ 1 → σ ≠ Equiv.swap i0 i1 → ∏ i : Fin n, A (σ i) i = 0 := by
    intro σ h1 hsw
    have hnotfix : ¬ ∀ i : Fin n, 2 ≤ i.val → σ i = i := fun hfix => by
      rcases perm_fix_ge_two_eq hn σ hfix with rfl | rfl
      · exact h1 rfl
      · exact hsw rfl
    push Not at hnotfix
    obtain ⟨j, hj2, hne⟩ := hnotfix
    have h2 : 2 ≤ (σ (σ.symm j)).val ∧ σ (σ.symm j) ≠ σ.symm j := by
      refine ⟨by simpa using hj2, fun h => hne ?_⟩
      have h' : j = σ.symm j := by simpa using h
      have h'' : σ j = j := by simpa using congrArg σ h'
      exact h''
    exact Finset.prod_eq_zero (Finset.mem_univ (σ.symm j)) (hA_off _ _ h2.1 h2.2)
  have hne_sw : (1 : Equiv.Perm (Fin n)) ≠ Equiv.swap i0 i1 := by
    intro h
    have := congrArg (fun p : Equiv.Perm (Fin n) => p i0) h
    simp [hi01] at this
  let rest : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 2 ≤ i.val)
  have hcard_rest : rest.card = n - 2 := by
    have hcomp : Finset.univ \ ({i0, i1} : Finset (Fin n)) = rest := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or, rest, Finset.mem_filter]
      constructor
      · rintro ⟨h0, h1⟩
        have h0' : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
        have h1' : i.val ≠ 1 := fun hv => h1 (Fin.ext hv)
        omega
      · intro hi
        exact ⟨fun h => by subst h; simp [i0] at hi, fun h => by subst h; simp [i1] at hi⟩
    rw [← hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hi01]
  have hpart : (Finset.univ : Finset (Fin n)) = insert i0 (insert i1 rest) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, rest, Finset.mem_filter, true_and, true_iff]
    by_cases h0 : i.val = 0
    · left; exact Fin.ext h0
    · by_cases h1 : i.val = 1
      · right; left; exact Fin.ext h1
      · right; right; omega
  have hi0_notin : i0 ∉ insert i1 rest := by simp [hi01, rest, i0]
  have hi1_notin : i1 ∉ rest := by simp [rest, i1]
  have hdetA : A.det = ((z + 1) ^ 2 + 1) * (z + (R : ℂ)) ^ (n - 2) := by
    rw [Matrix.det_apply]
    have hsum : ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i =
        Equiv.Perm.sign (1 : Equiv.Perm (Fin n)) • ∏ i : Fin n, A ((1 : Equiv.Perm (Fin n)) i) i +
        Equiv.Perm.sign (Equiv.swap i0 i1) • ∏ i : Fin n, A ((Equiv.swap i0 i1) i) i := by
      rw [← Finset.sum_subset (Finset.subset_univ ({1, Equiv.swap i0 i1} : Finset (Equiv.Perm (Fin n))))]
      · rw [Finset.sum_pair hne_sw]
      · intro σ _ hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        rw [hterm0 σ hmem.1 hmem.2, smul_zero]
    rw [hsum, map_one, one_smul, Equiv.Perm.sign_swap hi01, Units.smul_def, Units.val_neg,
      Units.val_one, neg_one_zsmul]
    have hprod1 : ∏ i : Fin n, A i i = (z + 1) * (z + 1) * (z + (R : ℂ)) ^ (n - 2) := by
      rw [hpart, Finset.prod_insert hi0_notin, Finset.prod_insert hi1_notin]
      have ha0 : A i0 i0 = z + 1 := by simp [A, ofRealM, testB, i0, sub_neg_eq_add]
      have ha1 : A i1 i1 = z + 1 := by simp [A, ofRealM, testB, i1, sub_neg_eq_add]
      have hpr : ∏ i ∈ rest, A i i = (z + (R : ℂ)) ^ (n - 2) := by
        rw [Finset.prod_congr rfl (fun i hi => hA_diag i (Finset.mem_filter.mp hi).2),
          Finset.prod_const, hcard_rest]
      rw [ha0, ha1, hpr]; ring
    have hprod2 : ∏ i : Fin n, A (Equiv.swap i0 i1 i) i = (-1) * (z + (R : ℂ)) ^ (n - 2) := by
      rw [hpart, Finset.prod_insert hi0_notin, Finset.prod_insert hi1_notin]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      have ha10 : A i1 i0 = (M⁻¹ : ℂ) := by
        simp [A, ofRealM, testB, i0, i1, hi01.symm]
      have ha01 : A i0 i1 = -(M : ℂ) := by
        simp [A, ofRealM, testB, i0, i1, hi01]
      have hpr : ∏ i ∈ rest, A (Equiv.swap i0 i1 i) i = (z + (R : ℂ)) ^ (n - 2) := by
        have hcongr : ∀ i ∈ rest, A (Equiv.swap i0 i1 i) i = z + (R : ℂ) := by
          intro i hi
          have hi2 := (Finset.mem_filter.mp hi).2
          rw [Equiv.swap_apply_of_ne_of_ne
            (fun h => by subst h; simp [i0] at hi2)
            (fun h => by subst h; simp [i1] at hi2)]
          exact hA_diag i hi2
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hcard_rest]
      rw [ha10, ha01, hpr]
      have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hM)
      field_simp [hMC]
    change (∏ i : Fin n, A i i) + -(∏ i : Fin n, A (Equiv.swap i0 i1 i) i) = _
    rw [hprod1, hprod2]
    ring
  rw [hdetA] at hz
  rcases mul_eq_zero.mp hz with hq | hr
  · have hsq : (z + 1) ^ 2 = -1 := by linear_combination hq
    have hre : ((z + 1) ^ 2).re = -1 := by rw [hsq]; simp
    have him : ((z + 1) ^ 2).im = 0 := by rw [hsq]; simp
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, add_zero] at hre him
    have hzr : z.re + 1 = 0 := by
      rcases mul_eq_zero.mp (show (z.re + 1) * z.im = 0 by linarith) with h | h
      · exact h
      · exfalso; rw [h] at hre; nlinarith [sq_nonneg (z.re + 1)]
    linarith
  · have hzr : z + (R : ℂ) = 0 := eq_zero_of_pow_eq_zero hr
    have : z.re + R = 0 := by
      have := congrArg Complex.re hzr
      simpa using this
    linarith

private lemma prod_sub_bound {n : ℕ} (a : Fin n → ℝ) (s : Finset (Fin n)) (R K : ℝ)
    (hR : 1 ≤ R) (hK : 0 ≤ K) (ha : ∀ i ∈ s, |a i| ≤ K) :
    |(∏ i ∈ s, (R - a i)) - R ^ s.card| ≤ (s.card : ℝ) * K * (R + K) ^ (s.card - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have hxa : |a x| ≤ K := ha x (Finset.mem_insert_self x t)
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hsplit : (R - a x) * (∏ i ∈ t, (R - a i)) - R ^ (t.card + 1) =
        (R - a x) * ((∏ i ∈ t, (R - a i)) - R ^ t.card) - a x * R ^ t.card := by
      rw [pow_succ']; ring
    rw [hsplit]
    have hRx : |R - a x| ≤ R + K := by
      calc |R - a x| ≤ |R| + |a x| := abs_sub _ _
        _ = R + |a x| := by rw [abs_of_pos (by linarith)]
        _ ≤ R + K := by linarith
    calc |(R - a x) * ((∏ i ∈ t, (R - a i)) - R ^ t.card) - a x * R ^ t.card|
        ≤ |(R - a x) * ((∏ i ∈ t, (R - a i)) - R ^ t.card)| + |a x * R ^ t.card| := abs_sub _ _
      _ = |R - a x| * |(∏ i ∈ t, (R - a i)) - R ^ t.card| + |a x| * |R ^ t.card| := by
          rw [abs_mul, abs_mul]
      _ ≤ (R + K) * ((t.card : ℝ) * K * (R + K) ^ (t.card - 1)) + K * (R + K) ^ t.card := by
          have h1 := mul_le_mul hRx ih' (abs_nonneg _) (by linarith)
          have h2 : |a x| * |R ^ t.card| ≤ K * (R + K) ^ t.card := by
            have hR0 : (0 : ℝ) ≤ R := by linarith
            rw [abs_of_nonneg (pow_nonneg hR0 t.card)]
            exact mul_le_mul hxa (pow_le_pow_left₀ hR0 (by linarith) t.card)
              (pow_nonneg hR0 t.card) hK
          linarith
      _ ≤ ((t.card + 1 : ℕ) : ℝ) * K * (R + K) ^ ((t.card + 1) - 1) := by
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          cases ht : t.card with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel]
            have hpow : (R + K) * (((m + 1 : ℕ) : ℝ) * K * (R + K) ^ m) + K * (R + K) ^ (m + 1) =
                (((m + 1 : ℕ) : ℝ) + 1) * K * (R + K) ^ (m + 1) := by
              rw [pow_succ']; ring
            exact le_of_eq hpow

private lemma exists_testB_add_det_neg {n : ℕ} (hn : 2 ≤ n)
    (D' : Matrix (Fin n) (Fin n) ℝ)
    (hD'00 : D' ⟨0, by omega⟩ ⟨0, by omega⟩ = 0)
    (hD'10 : D' ⟨1, by omega⟩ ⟨0, by omega⟩ = 1) :
    ∃ M R : ℝ, 0 < M ∧ 0 < R ∧ (-(testB hn M R + D')).det < 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let M : ℝ := max 2 (4 + |D' i1 i1| + 2 * |D' i0 i1|)
  have hM1 : 1 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hM0 : 0 < M := by linarith
  let L : ℝ := (1 - D' i1 i1) - (M + D' i0 i1) * (1 - M⁻¹)
  have hL : L ≤ -1 := by
    have hMinv : M⁻¹ ≤ 1 := (inv_le_one₀ hM0).mpr (le_of_lt hM1)
    have hMinv0 : 0 ≤ M⁻¹ := inv_nonneg.mpr (le_of_lt hM0)
    have hMbound : 4 + |D' i1 i1| + 2 * |D' i0 i1| ≤ M := le_max_right _ _
    have h1 : (M + D' i0 i1) * (1 - M⁻¹) = M - 1 + D' i0 i1 - D' i0 i1 * M⁻¹ := by
      field_simp [ne_of_gt hM0]; ring
    have h2 : |D' i0 i1 * M⁻¹| ≤ |D' i0 i1| := by
      rw [abs_mul, abs_of_nonneg hMinv0]
      exact mul_le_of_le_one_right (abs_nonneg _) hMinv
    have h3 := neg_abs_le (D' i1 i1)
    have h4 := neg_abs_le (D' i0 i1)
    have h5 := le_abs_self (D' i1 i1)
    have h6 := le_abs_self (D' i0 i1)
    have h7 := le_abs_self (D' i0 i1 * M⁻¹)
    dsimp only [L]; linarith
  by_cases hn2 : n = 2
  · subst hn2
    refine ⟨M, 1, hM0, one_pos, ?_⟩
    have hdet2 : (-(testB hn M 1 + D')).det = L := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.neg_apply, Matrix.add_apply, testB, Matrix.of_apply, i0, i1, L]
      have h00 : D' 0 0 = 0 := hD'00
      have h10 : D' 1 0 = 1 := hD'10
      simp [h00, h10]
      ring
    linarith
  have hn3 : 3 ≤ n := by omega
  let K : ℝ := 1 + M + ∑ i : Fin n, ∑ j : Fin n, |D' i j|
  have hK1 : 1 ≤ K := by
    have hsum : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |D' i j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  have hDij_le : ∀ i j : Fin n, |D' i j| ≤ ∑ a : Fin n, ∑ b : Fin n, |D' a b| := by
    intro i j
    have h1 : |D' i j| ≤ ∑ b : Fin n, |D' i b| :=
      Finset.single_le_sum (f := fun b => |D' i b|) (fun b _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ b : Fin n, |D' i b|) ≤ ∑ a : Fin n, ∑ b : Fin n, |D' a b| :=
      Finset.single_le_sum (f := fun a => ∑ b : Fin n, |D' a b|)
        (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ i)
    exact le_trans h1 h2
  have hEntryBound : ∀ (R : ℝ), 1 ≤ R → ∀ i j : Fin n,
      |(-(testB hn M R + D')) i j| ≤ if i = j ∧ 2 ≤ i.val then R + K else K := by
    intro R hR i j
    have hDij := hDij_le i j
    have hMinv : M⁻¹ ≤ 1 := (inv_le_one₀ hM0).mpr (le_of_lt hM1)
    by_cases hdiag2 : i = j ∧ 2 ≤ i.val
    · rw [if_pos hdiag2]
      rcases hdiag2 with ⟨rfl, hi2⟩
      have hni0 : i.val ≠ 0 := by omega
      have hni1 : i.val ≠ 1 := by omega
      have heq : (-(testB hn M R + D')) i i = R - D' i i := by
        simp [testB, hni0, hni1, hi2]; ring
      rw [heq]
      calc |R - D' i i| ≤ |R| + |D' i i| := abs_sub _ _
        _ = R + |D' i i| := by rw [abs_of_pos (by linarith)]
        _ ≤ R + K := by linarith
    · rw [if_neg hdiag2]
      have hBbound : |(testB hn M R) i j| ≤ 1 + M := by
        simp only [testB, Matrix.of_apply]
        rw [if_neg hdiag2]
        split_ifs
        · norm_num; linarith
        · rw [abs_of_pos hM0]; linarith
        · rw [abs_neg, abs_of_pos (inv_pos.mpr hM0)]; linarith
        · norm_num; linarith
        · norm_num; linarith
      have habs : |(-(testB hn M R + D')) i j| = |(testB hn M R) i j + D' i j| := by
        change |-(testB hn M R i j + D' i j)| = _
        exact abs_neg _
      calc |(-(testB hn M R + D')) i j| = |(testB hn M R) i j + D' i j| := habs
        _ ≤ |(testB hn M R) i j| + |D' i j| := abs_add_le _ _
        _ ≤ K := by linarith
  let rest : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 2 ≤ i.val)
  have hcard_rest : rest.card = n - 2 := by
    have hcomp : Finset.univ \ ({i0, i1} : Finset (Fin n)) = rest := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or, rest, Finset.mem_filter]
      constructor
      · rintro ⟨h0, h1⟩
        have h0' : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
        have h1' : i.val ≠ 1 := fun hv => h1 (Fin.ext hv)
        omega
      · intro hi
        exact ⟨fun h => by subst h; simp [i0] at hi, fun h => by subst h; simp [i1] at hi⟩
    rw [← hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hi01]
  have hpart : (Finset.univ : Finset (Fin n)) = insert i0 (insert i1 rest) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, rest, Finset.mem_filter, true_and, true_iff]
    by_cases h0 : i.val = 0
    · left; exact Fin.ext h0
    · by_cases h1 : i.val = 1
      · right; left; exact Fin.ext h1
      · right; right; omega
  have hi0_notin : i0 ∉ insert i1 rest := by simp [hi01, rest, i0]
  have hi1_notin : i1 ∉ rest := by simp [rest, i1]
  let C1 : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (2 : ℝ) ^ (n - 3) * K ^ 3
  let C2 : ℝ := (|L| + 1) * (n : ℝ) * K * (2 : ℝ) ^ (n - 3)
  let R : ℝ := max K (max 1 (4 * (C1 + C2) + 1))
  have hRK : K ≤ R := le_max_left _ _
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR0 : 0 < R := by linarith
  have hRbig : 4 * (C1 + C2) + 1 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  have hRK2 : R + K ≤ 2 * R := by linarith
  refine ⟨M, R, hM0, hR0, ?_⟩
  let X : Matrix (Fin n) (Fin n) ℝ := -(testB hn M R + D')
  have hne_sw : (1 : Equiv.Perm (Fin n)) ≠ Equiv.swap i0 i1 := by
    intro h
    have := congrArg (fun p : Equiv.Perm (Fin n) => p i0) h
    simp [hi01] at this
  rw [Matrix.det_apply]
  let S2 : Finset (Equiv.Perm (Fin n)) := {1, Equiv.swap i0 i1}
  have hsplit : ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, X (σ i) i =
      (∑ σ ∈ S2, Equiv.Perm.sign σ • ∏ i : Fin n, X (σ i) i) +
      (∑ σ ∈ Finset.univ \ S2, Equiv.Perm.sign σ • ∏ i : Fin n, X (σ i) i) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ S2)]
  rw [hsplit]
  have hmain : ∑ σ ∈ S2, Equiv.Perm.sign σ • ∏ i : Fin n, X (σ i) i =
      L * ∏ i ∈ rest, (R - D' i i) := by
    rw [Finset.sum_pair hne_sw, map_one, one_smul, Equiv.Perm.sign_swap hi01, Units.smul_def,
      Units.val_neg, Units.val_one, neg_one_zsmul]
    have hXdiag : ∀ i ∈ rest, X i i = R - D' i i := by
      intro i hi
      have hi2 := (Finset.mem_filter.mp hi).2
      have hni0 : i.val ≠ 0 := by omega
      have hni1 : i.val ≠ 1 := by omega
      simp [X, testB, hni0, hni1, hi2]; ring
    have hX00 : X i0 i0 = 1 := by simp [X, testB, i0, hD'00]
    have hX11 : X i1 i1 = 1 - D' i1 i1 := by simp [X, testB, i1]; ring
    have hX10 : X i1 i0 = -(1 - M⁻¹) := by simp [X, testB, i0, i1, hD'10]; ring
    have hX01 : X i0 i1 = -(M + D' i0 i1) := by simp [X, testB, i0, i1]
    have hp1 : ∏ i : Fin n, X ((1 : Equiv.Perm (Fin n)) i) i =
        (1 - D' i1 i1) * ∏ i ∈ rest, (R - D' i i) := by
      rw [hpart, Finset.prod_insert hi0_notin, Finset.prod_insert hi1_notin]
      simp only [Equiv.Perm.coe_one, id_eq, hX00, hX11, one_mul]
      rw [Finset.prod_congr rfl hXdiag]
    have hp2 : ∏ i : Fin n, X (Equiv.swap i0 i1 i) i =
        ((M + D' i0 i1) * (1 - M⁻¹)) * ∏ i ∈ rest, (R - D' i i) := by
      rw [hpart, Finset.prod_insert hi0_notin, Finset.prod_insert hi1_notin]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, hX10, hX01]
      have hcongr : ∀ i ∈ rest, X (Equiv.swap i0 i1 i) i = R - D' i i := by
        intro i hi
        have hi2 := (Finset.mem_filter.mp hi).2
        rw [Equiv.swap_apply_of_ne_of_ne
          (fun h => by subst h; simp [i0] at hi2)
          (fun h => by subst h; simp [i1] at hi2)]
        exact hXdiag i hi
      rw [Finset.prod_congr rfl hcongr]; ring
    rw [hp1, hp2]; dsimp only [L]; ring
  have hmain_err : |L * (∏ i ∈ rest, (R - D' i i)) - L * R ^ (n - 2)| ≤ C2 * R ^ (n - 3) := by
    rw [← mul_sub, abs_mul]
    have hDK : ∀ i ∈ rest, |D' i i| ≤ K := fun i _ => by linarith [hDij_le i i]
    have hpd := prod_sub_bound (fun i => D' i i) rest R K hR1 (by linarith) hDK
    rw [hcard_rest] at hpd
    have hpow : (R + K) ^ (n - 2 - 1) ≤ (2 * R) ^ (n - 3) := by
      have : n - 2 - 1 = n - 3 := by omega
      rw [this]
      exact pow_le_pow_left₀ (by linarith) hRK2 _
    rw [mul_pow] at hpow
    have hle1 : |(∏ i ∈ rest, (R - D' i i)) - R ^ (n - 2)| ≤
        (n : ℝ) * K * ((2 : ℝ) ^ (n - 3) * R ^ (n - 3)) := by
      calc |(∏ i ∈ rest, (R - D' i i)) - R ^ (n - 2)|
          ≤ ((n - 2 : ℕ) : ℝ) * K * (R + K) ^ (n - 2 - 1) := hpd
        _ ≤ (n : ℝ) * K * ((2 : ℝ) ^ (n - 3) * R ^ (n - 3)) := by
            have hcast : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 2)
            have hK0 : 0 ≤ K := by linarith
            exact mul_le_mul (mul_le_mul_of_nonneg_right hcast hK0) hpow
              (pow_nonneg (by linarith) _) (mul_nonneg (Nat.cast_nonneg n) hK0)
    calc |L| * |(∏ i ∈ rest, (R - D' i i)) - R ^ (n - 2)|
        ≤ (|L| + 1) * ((n : ℝ) * K * ((2 : ℝ) ^ (n - 3) * R ^ (n - 3))) :=
          mul_le_mul (by linarith) hle1 (abs_nonneg _) (by linarith [abs_nonneg L])
      _ = C2 * R ^ (n - 3) := by dsimp only [C2]; ring
  have htail_err : |∑ σ ∈ Finset.univ \ S2, Equiv.Perm.sign σ • ∏ i : Fin n, X (σ i) i| ≤
      C1 * R ^ (n - 3) := by
    calc |∑ σ ∈ Finset.univ \ S2, Equiv.Perm.sign σ • ∏ i : Fin n, X (σ i) i|
        ≤ ∑ σ ∈ Finset.univ \ S2, |Equiv.Perm.sign σ • ∏ i : Fin n, X (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ σ ∈ Finset.univ \ S2, (2 : ℝ) ^ (n - 3) * K ^ 3 * R ^ (n - 3) := by
          apply Finset.sum_le_sum
          intro σ hσ
          have hnot : σ ∉ S2 := (Finset.mem_sdiff.mp hσ).2
          simp only [S2, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hnotfix : ¬ ∀ i : Fin n, 2 ≤ i.val → σ i = i := fun hfix => by
            rcases perm_fix_ge_two_eq hn σ hfix with rfl | rfl
            · exact hnot.1 rfl
            · exact hnot.2 rfl
          let F : Finset (Fin n) := rest.filter (fun i => σ i = i)
          have hFlt : F.card < rest.card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
            push Not at hnotfix
            obtain ⟨j, hj2, hne⟩ := hnotfix
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2⟩, by simp [F, hne]⟩
          have hFle : F.card ≤ n - 3 := by omega
          have habs_smul : |Equiv.Perm.sign σ • ∏ i : Fin n, X (σ i) i| = ∏ i : Fin n, |X (σ i) i| := by
            rw [← Finset.abs_prod]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
            · rw [h, one_smul]
            · rw [h, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul, abs_neg]
          rw [habs_smul]
          have hprod_split : ∏ i : Fin n, |X (σ i) i| =
              (∏ i ∈ F, |X (σ i) i|) * (∏ i ∈ Finset.univ \ F, |X (σ i) i|) := by
            rw [← Finset.prod_union Finset.disjoint_sdiff,
              Finset.union_sdiff_of_subset (Finset.subset_univ F)]
          have hbound_prod : ∏ i : Fin n, |X (σ i) i| ≤
              (∏ _i ∈ F, (2 * R)) * (∏ _i ∈ Finset.univ \ F, K) := by
            rw [hprod_split]
            apply mul_le_mul
            · apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
              intro i hi
              have hif := Finset.mem_filter.mp hi
              have hi2 := (Finset.mem_filter.mp hif.1).2
              rw [hif.2]
              have hb := hEntryBound R hR1 i i
              rw [if_pos ⟨rfl, hi2⟩] at hb
              exact le_trans hb hRK2
            · apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
              intro i hi
              have hni : i ∉ F := (Finset.mem_sdiff.mp hi).2
              have hcond : ¬ (σ i = i ∧ 2 ≤ (σ i).val) := by
                rintro ⟨hfix, hge⟩
                rw [hfix] at hge
                exact hni (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩, hfix⟩)
              have hb := hEntryBound R hR1 (σ i) i
              rw [if_neg hcond] at hb
              exact hb
            · exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)
            · exact Finset.prod_nonneg (fun _ _ => by linarith)
          rw [Finset.prod_const, Finset.prod_const,
            Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin] at hbound_prod
          have hK2R : K ≤ 2 * R := by linarith
          calc ∏ i : Fin n, |X (σ i) i|
              ≤ (2 * R) ^ F.card * K ^ (n - F.card) := hbound_prod
            _ = (2 * R) ^ F.card * K ^ (n - 3 - F.card) * K ^ 3 := by
                rw [mul_assoc, ← pow_add]; congr 2; omega
            _ ≤ (2 * R) ^ F.card * (2 * R) ^ (n - 3 - F.card) * K ^ 3 := by
                apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) 3)
                apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
                exact pow_le_pow_left₀ (by linarith) hK2R _
            _ = (2 : ℝ) ^ (n - 3) * K ^ 3 * R ^ (n - 3) := by
                rw [← pow_add, show F.card + (n - 3 - F.card) = n - 3 by omega, mul_pow]
                ring
      _ ≤ C1 * R ^ (n - 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.univ \ S2).card : ℝ) ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
            exact_mod_cast Finset.card_le_univ (Finset.univ \ S2)
          have hnn : 0 ≤ (2 : ℝ) ^ (n - 3) * K ^ 3 * R ^ (n - 3) :=
            mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by linarith) _))
              (pow_nonneg (by linarith) _)
          calc ((Finset.univ \ S2).card : ℝ) * ((2 : ℝ) ^ (n - 3) * K ^ 3 * R ^ (n - 3))
              ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ((2 : ℝ) ^ (n - 3) * K ^ 3 * R ^ (n - 3)) :=
                mul_le_mul_of_nonneg_right hcard hnn
            _ = C1 * R ^ (n - 3) := by dsimp only [C1]; ring
  rw [hmain]
  have h1 := (abs_le.mp hmain_err).2
  have h2 := (abs_le.mp htail_err).2
  have hRpow : R ^ (n - 2) = R * R ^ (n - 3) := by
    rw [← pow_succ']; congr 1; omega
  have hRpos3 : 0 < R ^ (n - 3) := pow_pos hR0 _
  have hC1 : 0 ≤ C1 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) (pow_nonneg (by linarith) _)
  have hC2 : 0 ≤ C2 := mul_nonneg (mul_nonneg (mul_nonneg (by linarith [abs_nonneg L]) (Nat.cast_nonneg _)) (by linarith)) (pow_nonneg (by norm_num) _)
  have hC_lt : (C1 + C2) * R ^ (n - 3) < R ^ (n - 2) := by
    rw [hRpow]
    exact mul_lt_mul_of_pos_right (by linarith) hRpos3
  have hLR : L * R ^ (n - 2) ≤ -R ^ (n - 2) := by
    have := mul_le_mul_of_nonneg_right hL (pow_nonneg (le_of_lt hR0) (n - 2))
    linarith
  linarith

private lemma recession_scalar {n : ℕ} (hn : 2 ≤ n)
    (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : ∀ B : Matrix (Fin n) (Fin n) ℝ, Hurwitz B → Hurwitz (B + D)) :
    ∃ c : ℝ, 0 ≤ c ∧ D = (-c) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hscalar : ∃ lam : ℝ, D = lam • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    by_contra hns
    push Not at hns
    obtain ⟨P, hPdet, hD'col⟩ := exists_conj_first_col_e1 hn D hns
    have huP : IsUnit P.det := isUnit_iff_ne_zero.mpr hPdet
    let D' : Matrix (Fin n) (Fin n) ℝ := P⁻¹ * D * P
    have h00 : D' ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
      have := hD'col ⟨0, by omega⟩
      simpa [D', Fin.ext_iff] using this
    have h10 : D' ⟨1, by omega⟩ ⟨0, by omega⟩ = 1 := by
      have := hD'col ⟨1, by omega⟩
      simpa [D'] using this
    obtain ⟨M, R, hM0, hR0, hneg⟩ := exists_testB_add_det_neg hn D' h00 h10
    have hPinv_det : P⁻¹.det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hPdet
    have hH : Hurwitz (P * testB hn M R * P⁻¹ + D) := by
      apply hD
      have := (hurwitz_conj P⁻¹ (testB hn M R) hPinv_det).mpr (hurwitz_testB hn hM0 hR0)
      rwa [Matrix.nonsing_inv_nonsing_inv P huP] at this
    have hH' : Hurwitz (testB hn M R + D') := by
      have heq : testB hn M R + D' = P⁻¹ * (P * testB hn M R * P⁻¹ + D) * P := by
        calc testB hn M R + D'
            = 1 * testB hn M R * 1 + P⁻¹ * D * P := by simp [D']
          _ = (P⁻¹ * P) * testB hn M R * (P⁻¹ * P) + P⁻¹ * D * P := by
              rw [Matrix.nonsing_inv_mul P huP]
          _ = P⁻¹ * (P * testB hn M R * P⁻¹ + D) * P := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      rw [heq]
      exact (hurwitz_conj P _ hPdet).mpr hH
    have hpos := hurwitz_det_neg_pos (testB hn M R + D') hH'
    linarith
  obtain ⟨lam, rfl⟩ := hscalar
  refine ⟨-lam, ?_, by simp⟩
  by_contra hlt
  push Not at hlt
  have hlam : 0 < lam := by linarith
  have hB : Hurwitz ((-(lam / 2)) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [hurwitz_iff_det]
    intro z hz
    have hmat : z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM ((-(lam / 2)) • 1) =
        (z + ((lam / 2 : ℝ) : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [ofRealM_smul, ofRealM_one]
      ext i j; by_cases h : i = j <;> simp [h, sub_neg_eq_add]
    rw [hmat, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hz
    have hz0 : z + ((lam / 2 : ℝ) : ℂ) = 0 := eq_zero_of_pow_eq_zero hz
    have : z.re + lam / 2 = 0 := by
      have := congrArg Complex.re hz0; simpa using this
    linarith
  have hBD := hD _ hB
  have hroot : Hurwitz ((lam / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    have : (-(lam / 2)) • (1 : Matrix (Fin n) (Fin n) ℝ) + lam • 1 = (lam / 2) • 1 := by
      rw [← add_smul]; congr 1; ring
    rwa [this] at hBD
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hre := (hurwitz_iff_det _).mp hroot ((lam / 2 : ℝ) : ℂ) (by
    have : (((lam / 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM ((lam / 2) • 1)) = 0 := by
      rw [ofRealM_smul, ofRealM_one]; simp [sub_self]
    rw [this, Matrix.det_zero])
  simp at hre
  linarith

private lemma map_one_eq_smul {n : ℕ} (hn : 2 ≤ n)
    (f : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hf : ∀ B, Hurwitz (f B) ↔ Hurwitz B) :
    ∃ c : ℝ, 0 < c ∧ f 1 = c • 1 := by
  have hrec : ∀ B, Hurwitz B → Hurwitz (B + f (-1)) := by
    intro B hB
    have hpre : Hurwitz (f.symm B) := by
      rw [← hf (f.symm B), f.apply_symm_apply]; exact hB
    have hshift : Hurwitz (f.symm B + (-1)) := by
      rw [hurwitz_iff_det] at hpre ⊢
      intro z hz
      have hmat : z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (f.symm B + (-1)) =
          (z + 1) • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (f.symm B) := by
        rw [ofRealM_add, ofRealM_neg, ofRealM_one]
        ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]; ring
      rw [hmat] at hz
      have := hpre (z + 1) hz
      simp at this
      linarith
    have := (hf _).mpr hshift
    rwa [map_add, f.apply_symm_apply] at this
  obtain ⟨c, hc0, hfc⟩ := recession_scalar hn (f (-1)) hrec
  have hne : c ≠ 0 := by
    intro h0
    rw [h0, neg_zero, zero_smul] at hfc
    have : (-1 : Matrix (Fin n) (Fin n) ℝ) = 0 := f.injective (by simpa using hfc)
    have h00 := congr_fun (congr_fun this ⟨0, by omega⟩) ⟨0, by omega⟩
    simp at h00
  refine ⟨c, lt_of_le_of_ne hc0 (Ne.symm hne), ?_⟩
  have : f (-1) = -f 1 := map_neg f 1
  rw [this] at hfc
  have : f 1 = -((-c) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [← hfc, neg_neg]
  simpa using this


private noncomputable def specAbsc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {t : ℝ | Hurwitz (A - t • (1 : Matrix (Fin n) (Fin n) ℝ))}

private lemma hurwitz_sub_smul_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Hurwitz (A - t • (1 : Matrix (Fin n) (Fin n) ℝ)) ↔
    ∀ z : ℂ, (ofRealM A).charpoly.IsRoot z → z.re < t := by
  rw [hurwitz_iff_det]
  have hshift : ∀ z : ℂ,
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (A - t • (1 : Matrix (Fin n) (Fin n) ℝ))).det =
      ((z + (t : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM A).det := by
    intro z
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [ofRealM, Matrix.one_apply, hij]; ring
  constructor
  · intro h z hz
    have hdet : (((z - (t : ℂ)) + (t : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM A).det = 0 := by
      simpa [sub_add_cancel] using (charpoly_isRoot_iff_det (ofRealM A) z).mp hz
    rw [← hshift (z - (t : ℂ))] at hdet
    have hre := h (z - (t : ℂ)) hdet
    simp at hre
    linarith
  · intro h z hz
    rw [hshift z] at hz
    have hre := h (z + (t : ℂ)) ((charpoly_isRoot_iff_det (ofRealM A) (z + (t : ℂ))).mpr hz)
    simp at hre
    linarith

private lemma charpoly_roots_card {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M.charpoly.roots.card = n := by
  have hsp : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
  rw [← hsp.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

private lemma specAbsc_eq_max_re {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    (∀ z : ℂ, (ofRealM A).charpoly.IsRoot z → z.re ≤ specAbsc A) ∧
    (∃ z : ℂ, (ofRealM A).charpoly.IsRoot z ∧ z.re = specAbsc A) := by
  let R := (ofRealM A).charpoly.roots
  have hcard : R.card = n := charpoly_roots_card (ofRealM A)
  have hne : R ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at hcard; omega
  let S : Finset ℝ := R.toFinset.image Complex.re
  have hSne : S.Nonempty := by
    obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hne
    exact ⟨z.re, Finset.mem_image.mpr ⟨z, Multiset.mem_toFinset.mpr hz, rfl⟩⟩
  let m : ℝ := S.max' hSne
  have hset : {t : ℝ | Hurwitz (A - t • (1 : Matrix (Fin n) (Fin n) ℝ))} = Set.Ioi m := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, hurwitz_sub_smul_iff]
    constructor
    · intro h
      have hmS : m ∈ S := Finset.max'_mem S hSne
      obtain ⟨z, hz, hzm⟩ := Finset.mem_image.mp hmS
      have hroot : (ofRealM A).charpoly.IsRoot z :=
        Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz)
      rw [← hzm]
      exact h z hroot
    · intro hmt z hz
      have hne0 : (ofRealM A).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
      have hzR : z ∈ R := (Polynomial.mem_roots hne0).mpr hz
      have hreS : z.re ∈ S := Finset.mem_image.mpr ⟨z, Multiset.mem_toFinset.mpr hzR, rfl⟩
      exact lt_of_le_of_lt (Finset.le_max' S z.re hreS) hmt
  have hspec : specAbsc A = m := by
    rw [specAbsc, hset, csInf_Ioi]
  rw [hspec]
  constructor
  · intro z hz
    have hne0 : (ofRealM A).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    have hzR : z ∈ R := (Polynomial.mem_roots hne0).mpr hz
    exact Finset.le_max' S z.re (Finset.mem_image.mpr ⟨z, Multiset.mem_toFinset.mpr hzR, rfl⟩)
  · obtain ⟨z, hz, hzm⟩ := Finset.mem_image.mp (Finset.max'_mem S hSne)
    exact ⟨z, Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz), hzm⟩

private lemma specAbsc_le_iff {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    specAbsc A ≤ r ↔ ∀ z : ℂ, (ofRealM A).charpoly.IsRoot z → z.re ≤ r := by
  obtain ⟨hle, ⟨z₀, hz₀, hre₀⟩⟩ := specAbsc_eq_max_re hn A
  constructor
  · intro h z hz; exact le_trans (hle z hz) h
  · intro h; rw [← hre₀]; exact h z₀ hz₀

private lemma specAbsc_preserve {n : ℕ}
    (g : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hg1 : g 1 = 1) (hg : ∀ B, Hurwitz (g B) ↔ Hurwitz B) :
    ∀ B, specAbsc (g B) = specAbsc B := by
  intro B
  simp only [specAbsc]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  have h1 : g B - t • (1 : Matrix (Fin n) (Fin n) ℝ) = g (B - t • 1) := by
    rw [map_sub, map_smul, hg1]
  rw [h1, hg]

private lemma specAbsc_neg_eq_zero_iff {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    (specAbsc A = 0 ∧ specAbsc (-A) = 0) ↔
    ∀ z : ℂ, (ofRealM A).charpoly.IsRoot z → z.re = 0 := by
  have hneg : ∀ z : ℂ, (ofRealM (-A)).charpoly.IsRoot z ↔ (ofRealM A).charpoly.IsRoot (-z) := by
    intro z
    rw [charpoly_isRoot_iff_det, charpoly_isRoot_iff_det]
    have hmat : z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (-A) =
        -((-z) • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM A) := by
      ext i j; by_cases hij : i = j <;> simp [ofRealM, Matrix.one_apply, hij]; ring
    rw [hmat, Matrix.det_neg, Fintype.card_fin]
    simp [pow_ne_zero n (show (-1 : ℂ) ≠ 0 by norm_num)]
  obtain ⟨hleA, ⟨zA, hzA, hreA⟩⟩ := specAbsc_eq_max_re hn A
  obtain ⟨hleN, ⟨zN, hzN, hreN⟩⟩ := specAbsc_eq_max_re hn (-A)
  constructor
  · rintro ⟨h1, h2⟩ z hz
    have hle0 : z.re ≤ 0 := by rw [← h1]; exact hleA z hz
    have hge0 : (-z).re ≤ 0 := by rw [← h2]; exact hleN (-z) ((hneg (-z)).mpr (by simpa using hz))
    simp at hge0
    linarith
  · intro hall
    constructor
    · rw [← hreA]; exact hall zA hzA
    · rw [← hreN]
      have := hall (-zN) ((hneg zN).mp hzN)
      simp at this
      linarith

/-! ### Gershgorin bound -/

private lemma gershgorin_re_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (hz : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det = 0) :
    ∃ i : Fin n, z.re ≤ (A i i).re + ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
  obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hvne
    ext i
    exact absurd (Finset.mem_univ i) (by rw [h]; simp)
  obtain ⟨i, _, himax⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n => ‖v j‖) hne_univ
  have hvi_pos : 0 < ‖v i‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖v i‖ = 0 := le_antisymm hle (norm_nonneg _)
    apply hvne
    ext j
    have hj : ‖v j‖ ≤ 0 := h0 ▸ himax j (Finset.mem_univ j)
    exact norm_eq_zero.mp (le_antisymm hj (norm_nonneg _))
  have hrow : (z - A i i) * v i = ∑ j ∈ Finset.univ.erase i, A i j * v j := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv0
    have hv1 : z • v = A *ᵥ v := sub_eq_zero.mp hv0
    have hi := congr_fun hv1 i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hi
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hi
    linear_combination hi
  have hnorm : ‖z - A i i‖ * ‖v i‖ ≤ (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖v i‖ := by
    calc ‖z - A i i‖ * ‖v i‖
        = ‖(z - A i i) * v i‖ := (norm_mul _ _).symm
      _ = ‖∑ j ∈ Finset.univ.erase i, A i j * v j‖ := by rw [hrow]
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j * v j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ := by
          refine Finset.sum_congr rfl fun j _ => norm_mul _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v i‖ := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (himax j (Finset.mem_univ j)) (norm_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * ‖v i‖ := (Finset.sum_mul _ _ _).symm
  have hrad : ‖z - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ :=
    le_of_mul_le_mul_right hnorm hvi_pos
  have hre : z.re - (A i i).re ≤ ‖z - A i i‖ := by
    have := Complex.re_le_norm (z - A i i)
    simpa using this
  exact ⟨i, by linarith⟩

/-! ### Schur upper-triangular basis on any finite-dimensional ℂ-module -/

private lemma exists_upper_tri_basis :
    ∀ (d : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (T : Module.End ℂ W), Module.finrank ℂ W = d →
      ∃ b : Module.Basis (Fin d) ℂ W,
        ∀ i j : Fin d, j.val < i.val → (b.repr (T (b j))) i = 0 := by
  intro d
  induction d with
  | zero =>
    intro W _ _ _ T hd
    exact ⟨Module.finBasisOfFinrankEq ℂ W hd, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro W _ _ _ T hd
    have hnt : Nontrivial W := by
      have : 0 < Module.finrank ℂ W := by omega
      exact Module.nontrivial_of_finrank_pos this
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp hμ)
    have hTw₀ : T w₀ = μ • w₀ := Module.End.mem_eigenspace_iff.mp hw₀_mem
    let L : Submodule ℂ W := Submodule.span ℂ {w₀}
    have hLinv : ∀ x ∈ L, T x ∈ L := by
      intro x hx
      rw [Submodule.mem_span_singleton] at hx ⊢
      obtain ⟨c, rfl⟩ := hx
      exact ⟨c * μ, by rw [map_smul, hTw₀, smul_smul]⟩
    let Q := W ⧸ L
    let Tbar : Module.End ℂ Q := Submodule.mapQ L L T (by
      intro x hx; exact hLinv x hx)
    have hdimL : Module.finrank ℂ L = 1 := finrank_span_singleton hw₀_ne
    have hdimQ : Module.finrank ℂ Q = k := by
      dsimp only [Q]
      have hsum := Submodule.finrank_quotient_add_finrank L
      rw [hd, hdimL] at hsum
      omega
    obtain ⟨bQ, hbQ⟩ := ih Q Tbar hdimQ
    have hlift : ∀ j : Fin k, ∃ v : W, Submodule.Quotient.mk v = bQ j :=
      fun j => Submodule.Quotient.mk_surjective L (bQ j)
    choose v hv using hlift
    let f : Fin (k + 1) → W := Fin.cons w₀ v
    have hli : LinearIndependent ℂ f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hq : ∑ j : Fin k, c j.succ • bQ j = 0 := by
        have := congrArg (Submodule.mkQ L) hc
        rw [map_sum, map_zero, Fin.sum_univ_succ] at this
        simp only [f, Fin.cons_zero, Fin.cons_succ, map_smul] at this
        have hmk0 : Submodule.mkQ L w₀ = 0 :=
          (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span (Set.mem_singleton w₀))
        rw [hmk0, smul_zero, zero_add] at this
        simpa only [Submodule.mkQ_apply, hv] using this
      have hcsucc : ∀ j : Fin k, c j.succ = 0 := Fintype.linearIndependent_iff.mp bQ.linearIndependent _ hq
      have hc0 : c 0 = 0 := by
        rw [Fin.sum_univ_succ] at hc
        simp only [f, Fin.cons_zero, Fin.cons_succ, hcsucc, zero_smul, Finset.sum_const_zero, add_zero] at hc
        exact (smul_eq_zero.mp hc).resolve_right hw₀_ne
      intro i
      refine Fin.cases hc0 hcsucc i
    let b : Module.Basis (Fin (k + 1)) ℂ W :=
      basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hd])
    have hb_apply : ∀ i : Fin (k + 1), b i = f i := fun i => by
      simp [b]
    refine ⟨b, fun i j hij => ?_⟩
    -- Express T (b j) as linear combination of b m with m ≤ j
    have hmem_span : T (b j) ∈ Submodule.span ℂ (Set.range fun m : {m : Fin (k + 1) // m.val ≤ j.val} => b m.1) := by
      refine Fin.cases ?_ ?_ j
      · -- j = 0: T w₀ = μ • w₀
        rw [hb_apply 0]
        change T w₀ ∈ _
        rw [hTw₀]
        apply Submodule.smul_mem
        apply Submodule.subset_span
        exact ⟨⟨0, le_rfl⟩, by simp [hb_apply, f]⟩
      · intro j'
        rw [hb_apply j'.succ]
        change T (v j') ∈ _
        have hTbar : Submodule.mkQ L (T (v j')) = Tbar (bQ j') := by
          rw [← hv j']
          rfl
        have hrepr : Tbar (bQ j') = ∑ m' : Fin k, (bQ.repr (Tbar (bQ j'))) m' • bQ m' :=
          (bQ.sum_repr (Tbar (bQ j'))).symm
        let u : W := ∑ m' ∈ Finset.univ.filter (fun m' : Fin k => m'.val ≤ j'.val),
          (bQ.repr (Tbar (bQ j'))) m' • v m'
        have hqu : Submodule.mkQ L u = Tbar (bQ j') := by
          rw [hrepr, map_sum]
          symm
          rw [← Finset.sum_subset (Finset.filter_subset (fun m' : Fin k => m'.val ≤ j'.val) Finset.univ)]
          · refine Finset.sum_congr rfl fun m' _ => ?_
            rw [map_smul, Submodule.mkQ_apply, hv m']
          · intro m' _ hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
            rw [hbQ m' j' hnot, zero_smul]
        have hdiff : T (v j') - u ∈ L := by
          rw [← Submodule.Quotient.mk_eq_zero L]
          change Submodule.mkQ L (T (v j') - u) = 0
          rw [map_sub, hTbar, hqu, sub_self]
        rw [Submodule.mem_span_singleton] at hdiff
        obtain ⟨α, hα⟩ := hdiff
        have hTv : T (v j') = α • w₀ + u := by
          have := hα.symm
          exact eq_add_of_sub_eq this
        rw [hTv]
        apply Submodule.add_mem
        · apply Submodule.smul_mem
          apply Submodule.subset_span
          exact ⟨⟨0, Nat.zero_le _⟩, by simp [hb_apply, f]⟩
        · apply Submodule.sum_mem
          intro m' hm'
          have hmle : m'.val ≤ j'.val := (Finset.mem_filter.mp hm').2
          apply Submodule.smul_mem
          apply Submodule.subset_span
          refine ⟨⟨m'.succ, by simp; omega⟩, ?_⟩
          simp [hb_apply, f]
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span
    obtain ⟨c, hc⟩ := hmem_span
    rw [← hc, map_sum]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hne : m.1 ≠ i := fun h => by subst h; have := m.2; omega
    simp [Finsupp.single_apply, hne]

/-! ### Coprime splitting when `C` has ≥ 2 distinct eigenvalues -/

private lemma exists_block_tri_of_two_evals {n : ℕ} (hn : 2 ≤ n)
    (C : Matrix (Fin n) (Fin n) ℂ)
    (hre0 : ∀ z : ℂ, C.charpoly.IsRoot z → z.re = 0)
    (lam₁ lam₂ : ℂ) (hlam₁ : C.charpoly.IsRoot lam₁) (hlam₂ : C.charpoly.IsRoot lam₂) (hne : lam₁ ≠ lam₂) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℂ) (lvl : Fin n → ℕ),
      Q.det ≠ 0 ∧ (∀ i, lvl i ≤ n - 2) ∧
      (∀ i, ((Q⁻¹ * C * Q) i i).re = 0) ∧
      (∀ i j, (Q⁻¹ * C * Q) i j ≠ 0 → i = j ∨ lvl i < lvl j) := by
  let R := C.charpoly.roots
  have hsp : C.charpoly.Splits := IsAlgClosed.splits C.charpoly
  have hmon : C.charpoly.Monic := Matrix.charpoly_monic C
  have hprod_all : (R.map (fun a => X - Polynomial.C a)).prod = C.charpoly := by
    have h := hsp.eq_prod_roots
    rw [hmon.leadingCoeff, Polynomial.C_1, one_mul] at h
    exact h.symm
  let r₁ := R.filter (fun a => a = lam₁)
  let r₂ := R.filter (fun a => a ≠ lam₁)
  let p₁ : Polynomial ℂ := (r₁.map (fun a => X - Polynomial.C a)).prod
  let p₂ : Polynomial ℂ := (r₂.map (fun a => X - Polynomial.C a)).prod
  have hp12 : p₁ * p₂ = C.charpoly := by
    rw [← hprod_all]
    dsimp only [p₁, p₂, r₁, r₂]
    rw [← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
  have hcop : IsCoprime p₁ p₂ := by
    let g := EuclideanDomain.gcd p₁ p₂
    have hg_unit : IsUnit g := by
      by_contra hnu
      have hgne0 : g ≠ 0 := by
        intro hz
        have hp10 : p₁ = 0 := by
          have := EuclideanDomain.gcd_dvd_left p₁ p₂
          rw [show EuclideanDomain.gcd p₁ p₂ = 0 from hz, zero_dvd_iff] at this
          exact this
        rw [hp10, zero_mul] at hp12
        exact hmon.ne_zero hp12.symm
      have hdeg : 0 < g.natDegree := by
        by_contra h0
        have hdeg0 : g.natDegree = 0 := by omega
        apply hnu
        rw [Polynomial.isUnit_iff]
        refine ⟨g.coeff 0, ?_, (Polynomial.eq_C_of_natDegree_eq_zero hdeg0).symm⟩
        apply isUnit_iff_ne_zero.mpr
        intro hc0; apply hgne0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc0, map_zero]
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g (by
        rw [Polynomial.degree_eq_natDegree hgne0]
        exact_mod_cast (ne_of_gt hdeg))
      have hz1 : p₁.IsRoot z := by
        obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left p₁ p₂
        change p₁ = g * q at hq
        simp [Polynomial.IsRoot, hq, hz.eq_zero]
      have hz2 : p₂.IsRoot z := by
        obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right p₁ p₂
        change p₂ = g * q at hq
        simp [Polynomial.IsRoot, hq, hz.eq_zero]
      have hmem1 : z ∈ r₁ := by
        have h1 : Polynomial.eval z p₁ = (r₁.map (fun a => z - a)).prod := by
          dsimp only [p₁]
          rw [Polynomial.eval_multiset_prod, Multiset.map_map]
          congr 1; apply Multiset.map_congr rfl; intro a _; simp
        rw [Polynomial.IsRoot, h1, Multiset.prod_eq_zero_iff] at hz1
        obtain ⟨a, ha, haz⟩ := Multiset.mem_map.mp hz1
        rwa [sub_eq_zero.mp haz]
      have hmem2 : z ∈ r₂ := by
        have h2 : Polynomial.eval z p₂ = (r₂.map (fun a => z - a)).prod := by
          dsimp only [p₂]
          rw [Polynomial.eval_multiset_prod, Multiset.map_map]
          congr 1; apply Multiset.map_congr rfl; intro a _; simp
        rw [Polynomial.IsRoot, h2, Multiset.prod_eq_zero_iff] at hz2
        obtain ⟨a, ha, haz⟩ := Multiset.mem_map.mp hz2
        rwa [sub_eq_zero.mp haz]
      exact (Multiset.mem_filter.mp hmem2).2 (Multiset.mem_filter.mp hmem1).2
    obtain ⟨u, hu⟩ := hg_unit
    let uinv : Polynomial ℂ := ↑(u⁻¹ : (Polynomial ℂ)ˣ)
    refine ⟨uinv * EuclideanDomain.gcdA p₁ p₂,
      uinv * EuclideanDomain.gcdB p₁ p₂, ?_⟩
    have hbez : (u : Polynomial ℂ) = p₁ * EuclideanDomain.gcdA p₁ p₂ + p₂ * EuclideanDomain.gcdB p₁ p₂ := by
      rw [hu]; exact EuclideanDomain.gcd_eq_gcd_ab p₁ p₂
    have h1 := congrArg (fun q => uinv * q) hbez
    have huinv : uinv * (u : Polynomial ℂ) = 1 := by
      dsimp only [uinv]; exact_mod_cast Units.inv_mul u
    rw [huinv, mul_add] at h1
    linear_combination -h1
  -- Define C-invariant subspaces V₁ = ker(p₁(C)), V₂ = ker(p₂(C))
  let T : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' C
  let V₁ : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (Polynomial.aeval T p₁)
  let V₂ : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (Polynomial.aeval T p₂)
  have haeval_toLin' : ∀ p : Polynomial ℂ,
      Polynomial.aeval T p = Matrix.toLin' (Polynomial.aeval C p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | monomial k a =>
      simp only [Polynomial.aeval_monomial]
      have hpow : ∀ m : ℕ, T ^ m = Matrix.toLin' (C ^ m) := by
        intro m; induction m with
        | zero => ext x i; simp [T]
        | succ m ihm =>
          rw [pow_succ, pow_succ, ihm, Matrix.toLin'_mul]; rfl
      rw [hpow k]
      ext x i
      simp [Algebra.algebraMap_eq_smul_one, Matrix.toLin'_apply]
  have hCH : Polynomial.aeval T C.charpoly = 0 := by
    rw [haeval_toLin', Matrix.aeval_self_charpoly C, map_zero]
  have hcompl : IsCompl V₁ V₂ := by
    obtain ⟨u, v, huv⟩ := hcop
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x ⟨hx1, hx2⟩
      have h1 : (Polynomial.aeval T (u * p₁ + v * p₂)) x = x := by
        rw [huv, map_one]; rfl
      rw [map_add, map_mul, map_mul] at h1
      simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.mem_ker.mp hx1,
        LinearMap.mem_ker.mp hx2, map_zero, add_zero] at h1
      exact h1.symm
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro x
      rw [Submodule.mem_sup]
      refine ⟨(Polynomial.aeval T (v * p₂)) x, ?_, (Polynomial.aeval T (u * p₁)) x, ?_, ?_⟩
      · rw [LinearMap.mem_ker]
        have h1 : Polynomial.aeval T p₁ ((Polynomial.aeval T (v * p₂)) x) =
            (Polynomial.aeval T (v * (p₁ * p₂))) x := by
          rw [← Module.End.mul_apply, ← map_mul]
          congr 2; ring
        rw [h1, hp12, map_mul, hCH, mul_zero, LinearMap.zero_apply]
      · rw [LinearMap.mem_ker]
        have h1 : Polynomial.aeval T p₂ ((Polynomial.aeval T (u * p₁)) x) =
            (Polynomial.aeval T (u * (p₁ * p₂))) x := by
          rw [← Module.End.mul_apply, ← map_mul]
          congr 2; ring
        rw [h1, hp12, map_mul, hCH, mul_zero, LinearMap.zero_apply]
      · have h1 : (Polynomial.aeval T (v * p₂ + u * p₁)) x = x := by
          rw [add_comm, huv, map_one]; rfl
        simpa [map_add] using h1
  -- Both V₁ and V₂ are nonzero (contain eigenvectors for lam₁, lam₂)
  have hV1_pos : 0 < Module.finrank ℂ V₁ := by
    obtain ⟨x₁, hx₁_ne, hx₁⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ((charpoly_isRoot_iff_det C lam₁).mp hlam₁)
    have hTx₁ : T x₁ = lam₁ • x₁ := by
      have : lam₁ • x₁ - C *ᵥ x₁ = 0 := by simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hx₁
      exact (sub_eq_zero.mp this).symm
    have hpoly_eig : ∀ p : Polynomial ℂ, (Polynomial.aeval T p) x₁ = (p.eval lam₁) • x₁ := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q ihp ihq => simp [map_add, ihp, ihq, add_smul]
      | monomial k a =>
        simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial]
        have hpow : ∀ m : ℕ, (T ^ m) x₁ = (lam₁ ^ m) • x₁ := by
          intro m; induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ', Module.End.mul_apply, ihm, map_smul, hTx₁, smul_smul, pow_succ]
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply, hpow k, smul_smul]
    have hx1_mem : x₁ ∈ V₁ := by
      rw [LinearMap.mem_ker, hpoly_eig p₁]
      have hlam1_r1 : lam₁ ∈ r₁ := Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots hmon.ne_zero).mpr hlam₁, rfl⟩
      have hev : p₁.eval lam₁ = 0 := by
        dsimp only [p₁]
        rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
        exact Multiset.mem_map.mpr ⟨X - Polynomial.C lam₁, Multiset.mem_map.mpr ⟨lam₁, hlam1_r1, rfl⟩, by simp⟩
      rw [hev, zero_smul]
    have : Nontrivial V₁ := ⟨⟨⟨x₁, hx1_mem⟩, 0, fun h => hx₁_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hV2_pos : 0 < Module.finrank ℂ V₂ := by
    obtain ⟨x₂, hx₂_ne, hx₂⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ((charpoly_isRoot_iff_det C lam₂).mp hlam₂)
    have hTx₂ : T x₂ = lam₂ • x₂ := by
      have : lam₂ • x₂ - C *ᵥ x₂ = 0 := by simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hx₂
      exact (sub_eq_zero.mp this).symm
    have hpoly_eig : ∀ p : Polynomial ℂ, (Polynomial.aeval T p) x₂ = (p.eval lam₂) • x₂ := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q ihp ihq => simp [map_add, ihp, ihq, add_smul]
      | monomial k a =>
        simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial]
        have hpow : ∀ m : ℕ, (T ^ m) x₂ = (lam₂ ^ m) • x₂ := by
          intro m; induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ', Module.End.mul_apply, ihm, map_smul, hTx₂, smul_smul, pow_succ]
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply, hpow k, smul_smul]
    have hx2_mem : x₂ ∈ V₂ := by
      rw [LinearMap.mem_ker, hpoly_eig p₂]
      have hlam2_r2 : lam₂ ∈ r₂ := Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots hmon.ne_zero).mpr hlam₂, hne.symm⟩
      have hev : p₂.eval lam₂ = 0 := by
        dsimp only [p₂]
        rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
        exact Multiset.mem_map.mpr ⟨X - Polynomial.C lam₂, Multiset.mem_map.mpr ⟨lam₂, hlam2_r2, rfl⟩, by simp⟩
      rw [hev, zero_smul]
    have : Nontrivial V₂ := ⟨⟨⟨x₂, hx2_mem⟩, 0, fun h => hx₂_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hdim_sum : Module.finrank ℂ V₁ + Module.finrank ℂ V₂ = n := by
    have h := Submodule.finrank_add_eq_of_isCompl hcompl
    rwa [Module.finrank_pi, Fintype.card_fin] at h
  -- Restrict T to V₁ and V₂
  let d₁ := Module.finrank ℂ V₁
  let d₂ := Module.finrank ℂ V₂
  have hd₁_le : d₁ ≤ n - 1 := by omega
  have hd₂_le : d₂ ≤ n - 1 := by omega
  have hV1_inv : ∀ x ∈ V₁, T x ∈ V₁ := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have hcomm : Polynomial.aeval T p₁ (T x) = T (Polynomial.aeval T p₁ x) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply]
      have h1 : Polynomial.aeval T p₁ * T = Polynomial.aeval T (p₁ * X) := by simp
      have h2 : T * Polynomial.aeval T p₁ = Polynomial.aeval T (X * p₁) := by simp
      rw [h1, h2, mul_comm]
    rw [hcomm, hx, map_zero]
  have hV2_inv : ∀ x ∈ V₂, T x ∈ V₂ := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have hcomm : Polynomial.aeval T p₂ (T x) = T (Polynomial.aeval T p₂ x) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply]
      have h1 : Polynomial.aeval T p₂ * T = Polynomial.aeval T (p₂ * X) := by simp
      have h2 : T * Polynomial.aeval T p₂ = Polynomial.aeval T (X * p₂) := by simp
      rw [h1, h2, mul_comm]
    rw [hcomm, hx, map_zero]
  let T₁ : Module.End ℂ V₁ := LinearMap.restrict T hV1_inv
  let T₂ : Module.End ℂ V₂ := LinearMap.restrict T hV2_inv
  obtain ⟨b₁, hb₁⟩ := exists_upper_tri_basis d₁ V₁ T₁ rfl
  obtain ⟨b₂, hb₂⟩ := exists_upper_tri_basis d₂ V₂ T₂ rfl
  let eFin : Fin d₁ ⊕ Fin d₂ ≃ Fin n := (finSumFinEquiv).trans (finCongr hdim_sum)
  let bProd : Module.Basis (Fin d₁ ⊕ Fin d₂) ℂ (Fin n → ℂ) :=
    (b₁.prod b₂).map (Submodule.prodEquivOfIsCompl V₁ V₂ hcompl)
  let b : Module.Basis (Fin n) ℂ (Fin n → ℂ) := bProd.reindex eFin
  let Q : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => b j i
  let Qinv : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (b.repr (Pi.single j 1)) i
  have hQQinv : Q * Qinv = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Q, Qinv, Matrix.of_apply, Matrix.one_apply]
    have hsum := congr_fun (b.sum_repr (Pi.single j (1 : ℂ))) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hQdet : Q.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hQQinv
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have huQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQdet
  have hQinv_eq : Q⁻¹ = Qinv := Matrix.inv_eq_right_inv hQQinv
  -- Entry (i, j) of Q⁻¹ * C * Q is (b.repr (T (b j))) i
  have hM_entry : ∀ i j : Fin n, (Q⁻¹ * C * Q) i j = (b.repr (T (b j))) i := by
    intro i j
    have hcol : (Q⁻¹ * C * Q) *ᵥ Pi.single j 1 = b.repr (T (b j)) := by
      have hQe : ∀ k : Fin n, Q *ᵥ Pi.single k 1 = b k := fun k => by ext a; simp [Q, Matrix.mulVec_single]
      have hQinv_b : ∀ x : Fin n → ℂ, Q⁻¹ *ᵥ x = b.repr x := by
        intro x
        have hx := (b.sum_repr x).symm
        conv_lhs => rw [hx]
        rw [Matrix.mulVec_sum]
        ext a
        simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        have hQk : ∀ k : Fin n, (Q⁻¹ *ᵥ b k) a = if a = k then 1 else 0 := by
          intro k
          rw [← hQe k, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q huQ, Matrix.one_mulVec]
          simp [Pi.single_apply]
        simp [hQk]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQe j]
      exact hQinv_b (T (b j))
    have hi := congr_fun hcol i
    simpa [Matrix.mulVec_single] using hi
  let lvl : Fin n → ℕ := fun i =>
    match eFin.symm i with
    | Sum.inl i₁ => i₁.val
    | Sum.inr i₂ => i₂.val
  have hlvl_le : ∀ i : Fin n, lvl i ≤ n - 2 := by
    intro i
    dsimp only [lvl]
    cases eFin.symm i with
    | inl i₁ => dsimp only; have hlt := i₁.isLt; dsimp only [d₁] at hlt hd₁_le; omega
    | inr i₂ => dsimp only; have hlt := i₂.isLt; dsimp only [d₂] at hlt hd₂_le; omega
  have hb_inl : ∀ a₁ : Fin d₁, b (eFin (Sum.inl a₁)) = (b₁ a₁ : Fin n → ℂ) := by
    intro a₁
    dsimp only [b, bProd]
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
      Module.Basis.prod_apply]
    simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
    change (b₁ a₁ : Fin n → ℂ) + (0 : V₂) = _
    rw [Submodule.coe_zero, add_zero]
  have hb_inr : ∀ a₂ : Fin d₂, b (eFin (Sum.inr a₂)) = (b₂ a₂ : Fin n → ℂ) := by
    intro a₂
    dsimp only [b, bProd]
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
      Module.Basis.prod_apply]
    simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
    change (0 : V₁) + (b₂ a₂ : Fin n → ℂ) = _
    rw [Submodule.coe_zero, zero_add]
  have htri : ∀ i j : Fin n, (Q⁻¹ * C * Q) i j ≠ 0 →
      (eFin.symm i = eFin.symm j) ∨
      (∃ i₁ j₁ : Fin d₁, eFin.symm i = Sum.inl i₁ ∧ eFin.symm j = Sum.inl j₁ ∧ i₁.val < j₁.val) ∨
      (∃ i₂ j₂ : Fin d₂, eFin.symm i = Sum.inr i₂ ∧ eFin.symm j = Sum.inr j₂ ∧ i₂.val < j₂.val) := by
    intro i j hne0
    rw [hM_entry i j] at hne0
    cases hj : eFin.symm j with
    | inl j₁ =>
      have hj_eq : j = eFin (Sum.inl j₁) := (Equiv.symm_apply_eq eFin).mp hj
      have hbj : b j = (b₁ j₁ : Fin n → ℂ) := by rw [hj_eq, hb_inl]
      have hTbj : T (b j) = ((T₁ (b₁ j₁) : V₁) : Fin n → ℂ) := by
        rw [hbj]; rfl
      have hrepr_eq : ∀ a : Fin n, (b.repr (T (b j))) a =
          match eFin.symm a with
          | Sum.inl a₁ => (b₁.repr (T₁ (b₁ j₁))) a₁
          | Sum.inr _ => 0 := by
        intro a
        have hdecomp : T (b j) = ∑ a₁ : Fin d₁, (b₁.repr (T₁ (b₁ j₁))) a₁ • b (eFin (Sum.inl a₁)) := by
          rw [hTbj]
          have h1 := congrArg Subtype.val (b₁.sum_repr (T₁ (b₁ j₁))).symm
          rw [AddSubmonoidClass.coe_finsetSum] at h1
          rw [h1]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [hb_inl a₁]; rfl
        rw [hdecomp, map_sum]
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
        cases ha : eFin.symm a with
        | inl a₁ =>
          have ha_eq : a = eFin (Sum.inl a₁) := (Equiv.symm_apply_eq eFin).mp ha
          rw [Finset.sum_eq_single a₁]
          · simp [ha_eq]
          · intro k _ hkne
            have : eFin (Sum.inl k) ≠ a := by
              rw [ha_eq]; intro heq; exact hkne (Sum.inl.inj (eFin.injective heq))
            simp [this]
          · intro h; exact absurd (Finset.mem_univ a₁) h
        | inr a₂ =>
          refine Finset.sum_eq_zero fun k _ => ?_
          have : eFin (Sum.inl k) ≠ a := by
            intro heq
            have h' := congrArg eFin.symm heq
            rw [Equiv.symm_apply_apply, ha] at h'
            simp at h'
          simp [this]
      rw [hrepr_eq i] at hne0
      cases hi : eFin.symm i with
      | inl i₁ =>
        rw [hi] at hne0
        have hle : i₁.val ≤ j₁.val := by
          by_contra hlt; push Not at hlt; exact hne0 (hb₁ i₁ j₁ hlt)
        rcases eq_or_lt_of_le hle with heq | hlt
        · left; exact congrArg Sum.inl (Fin.ext heq)
        · right; left; exact ⟨i₁, j₁, rfl, rfl, hlt⟩
      | inr i₂ => rw [hi] at hne0; exact absurd rfl hne0
    | inr j₂ =>
      have hj_eq : j = eFin (Sum.inr j₂) := (Equiv.symm_apply_eq eFin).mp hj
      have hbj : b j = (b₂ j₂ : Fin n → ℂ) := by rw [hj_eq, hb_inr]
      have hTbj : T (b j) = ((T₂ (b₂ j₂) : V₂) : Fin n → ℂ) := by
        rw [hbj]; rfl
      have hrepr_eq : ∀ a : Fin n, (b.repr (T (b j))) a =
          match eFin.symm a with
          | Sum.inl _ => 0
          | Sum.inr a₂ => (b₂.repr (T₂ (b₂ j₂))) a₂ := by
        intro a
        have hdecomp : T (b j) = ∑ a₂ : Fin d₂, (b₂.repr (T₂ (b₂ j₂))) a₂ • b (eFin (Sum.inr a₂)) := by
          rw [hTbj]
          have h2 := congrArg Subtype.val (b₂.sum_repr (T₂ (b₂ j₂))).symm
          rw [AddSubmonoidClass.coe_finsetSum] at h2
          rw [h2]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [hb_inr a₂]; rfl
        rw [hdecomp, map_sum]
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
        cases ha : eFin.symm a with
        | inl a₁ =>
          refine Finset.sum_eq_zero fun k _ => ?_
          have : eFin (Sum.inr k) ≠ a := by
            intro heq
            have h' := congrArg eFin.symm heq
            rw [Equiv.symm_apply_apply, ha] at h'
            simp at h'
          simp [this]
        | inr a₂ =>
          have ha_eq : a = eFin (Sum.inr a₂) := (Equiv.symm_apply_eq eFin).mp ha
          rw [Finset.sum_eq_single a₂]
          · simp [ha_eq]
          · intro k _ hkne
            have : eFin (Sum.inr k) ≠ a := by
              rw [ha_eq]; intro heq; exact hkne (Sum.inr.inj (eFin.injective heq))
            simp [this]
          · intro h; exact absurd (Finset.mem_univ a₂) h
      rw [hrepr_eq i] at hne0
      cases hi : eFin.symm i with
      | inl i₁ => rw [hi] at hne0; exact absurd rfl hne0
      | inr i₂ =>
        rw [hi] at hne0
        have hle : i₂.val ≤ j₂.val := by
          by_contra hlt; push Not at hlt; exact hne0 (hb₂ i₂ j₂ hlt)
        rcases eq_or_lt_of_le hle with heq | hlt
        · left; exact congrArg Sum.inr (Fin.ext heq)
        · right; right; exact ⟨i₂, j₂, rfl, rfl, hlt⟩
  have hupper : ∀ i j : Fin n, j.val < i.val → (Q⁻¹ * C * Q) i j = 0 := by
    intro i j hij
    by_contra hne0
    rcases htri i j hne0 with heq | ⟨i₁, j₁, hi, hj, hlt⟩ | ⟨i₂, j₂, hi, hj, hlt⟩
    · have : i = j := eFin.symm.injective heq; subst this; omega
    · have hi' : i.val = i₁.val := by
        have := (Equiv.symm_apply_eq eFin).mp hi
        simpa [eFin, finSumFinEquiv] using congrArg Fin.val this
      have hj' : j.val = j₁.val := by
        have := (Equiv.symm_apply_eq eFin).mp hj
        simpa [eFin, finSumFinEquiv] using congrArg Fin.val this
      omega
    · have hi' : i.val = d₁ + i₂.val := by
        have := (Equiv.symm_apply_eq eFin).mp hi
        simpa [eFin, finSumFinEquiv] using congrArg Fin.val this
      have hj' : j.val = d₁ + j₂.val := by
        have := (Equiv.symm_apply_eq eFin).mp hj
        simpa [eFin, finSumFinEquiv] using congrArg Fin.val this
      omega
  have hdiag_re : ∀ i : Fin n, ((Q⁻¹ * C * Q) i i).re = 0 := by
    intro i
    apply hre0
    rw [charpoly_isRoot_iff_det]
    let z := (Q⁻¹ * C * Q) i i
    have hdet_conj : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Q⁻¹ * C * Q).det =
        (z • (1 : Matrix (Fin n) (Fin n) ℂ) - C).det := by
      have hmat : z • (1 : Matrix (Fin n) (Fin n) ℂ) - Q⁻¹ * C * Q =
          Q⁻¹ * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - C) * Q := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        rw [Matrix.nonsing_inv_mul Q huQ]
      rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      have : Q.det⁻¹ * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - C).det * Q.det =
          (Q.det⁻¹ * Q.det) * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - C).det := by ring
      rw [this, inv_mul_cancel₀ hQdet, one_mul]
    rw [← hdet_conj]
    have hbt : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Q⁻¹ * C * Q).BlockTriangular id := by
      intro a b hab
      have hneab : a ≠ b := ne_of_gt hab
      simp [hneab, hupper a b hab]
    rw [Matrix.det_of_isUpperTriangular hbt]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [z])
  refine ⟨Q, lvl, hQdet, hlvl_le, hdiag_re, ?_⟩
  intro i j hne0
  rcases htri i j hne0 with heq | ⟨i₁, j₁, hi, hj, hlt⟩ | ⟨i₂, j₂, hi, hj, hlt⟩
  · left; exact eFin.symm.injective heq
  · right; simp [lvl, hi, hj, hlt]
  · right; simp [lvl, hi, hj, hlt]

/-! ### Gershgorin growth bound, Jordan lower bound, and trace preservation -/

private lemma specAbsc_bound_of_block_tri {n : ℕ} (hn : 2 ≤ n)
    (C Y : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℂ) (lvl : Fin n → ℕ)
    (hQdet : Q.det ≠ 0) (hlvl : ∀ i, lvl i ≤ n - 2)
    (hdiag : ∀ i, ((Q⁻¹ * ofRealM C * Q) i i).re = 0)
    (htri : ∀ i j, (Q⁻¹ * ofRealM C * Q) i j ≠ 0 → i = j ∨ lvl i < lvl j) :
    ∃ K : ℝ, ∀ t : ℝ, 1 ≤ t →
      specAbsc (t • C + Y) ≤ K * t ^ (1 - 1 / ((n - 1 : ℕ) : ℝ)) := by
  let T : Matrix (Fin n) (Fin n) ℂ := Q⁻¹ * ofRealM C * Q
  let Z : Matrix (Fin n) (Fin n) ℂ := Q⁻¹ * ofRealM Y * Q
  let K : ℝ := ∑ i : Fin n, ∑ j : Fin n, (‖T i j‖ + ‖Z i j‖)
  refine ⟨K, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  let α : ℝ := 1 - 1 / ((n - 1 : ℕ) : ℝ)
  have hα0 : 0 ≤ α := by
    have h1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
    have : 1 / ((n - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hn1_pos).mpr h1
    dsimp only [α]; linarith
  have htα1 : 1 ≤ t ^ α := Real.one_le_rpow ht hα0
  let ρ : ℝ := t ^ (-(1 : ℝ) / ((n - 1 : ℕ) : ℝ))
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos ht0 _
  have hρle1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hn1_pos))
  have htρ : t * ρ = t ^ α := by
    calc t * ρ = t ^ (1 : ℝ) * t ^ (-(1 : ℝ) / ((n - 1 : ℕ) : ℝ)) := by rw [Real.rpow_one]
      _ = t ^ (1 + -(1 : ℝ) / ((n - 1 : ℕ) : ℝ)) := (Real.rpow_add ht0 _ _).symm
      _ = t ^ α := by dsimp only [α]; congr 1; ring
  have hρinv : (ρ⁻¹) ^ (n - 2) = t ^ α := by
    dsimp only [ρ, α]
    rw [← Real.rpow_neg (le_of_lt ht0), ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht0)]
    congr 1
    have hcast : ((n - 2 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - 1 := by
      have : n - 2 + 1 = n - 1 := by omega
      have h' : ((n - 2 : ℕ) : ℝ) + 1 = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    rw [hcast]
    field_simp [ne_of_gt hn1_pos]
  let d : Fin n → ℂ := fun i => ((ρ ^ lvl i : ℝ) : ℂ)
  have hd_ne : ∀ i : Fin n, d i ≠ 0 := fun i =>
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (ne_of_gt hρpos))
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal d
  let Dinv : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (d i)⁻¹)
  have hDDinv : Dinv * D = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D, Dinv, Matrix.diagonal_mul_diagonal, inv_mul_cancel₀ (hd_ne i)]
    · simp [D, Dinv, Matrix.diagonal_mul_diagonal, h]
  have hDdet : D.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hDDinv
    rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
    exact zero_ne_one h1
  have huQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQdet
  have hDinv_eq : D⁻¹ = Dinv := Matrix.inv_eq_left_inv hDDinv
  let A : Matrix (Fin n) (Fin n) ℂ := Dinv * ((t : ℂ) • T + Z) * D
  rw [specAbsc_le_iff (by omega)]
  intro z hz
  rw [charpoly_isRoot_iff_det] at hz
  have hdetA : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det = 0 := by
    have h1 : z • (1 : Matrix (Fin n) (Fin n) ℂ) - A =
        Dinv * (Q⁻¹ * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (t • C + Y)) * Q) * D := by
      have hof : ofRealM (t • C + Y) = (t : ℂ) • ofRealM C + ofRealM Y := by
        ext a b; simp [ofRealM]
      rw [hof]
      dsimp only [A, T, Z]
      calc z • (1 : Matrix (Fin n) (Fin n) ℂ) - Dinv * ((t : ℂ) • (Q⁻¹ * ofRealM C * Q) + Q⁻¹ * ofRealM Y * Q) * D
          = Dinv * (Q⁻¹ * (z • (1 : Matrix (Fin n) (Fin n) ℂ)) * Q) * D -
            Dinv * ((t : ℂ) • (Q⁻¹ * ofRealM C * Q) + Q⁻¹ * ofRealM Y * Q) * D := by
              congr 1
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_one, Matrix.nonsing_inv_mul Q huQ, Matrix.mul_one, hDDinv]
        _ = Dinv * (Q⁻¹ * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ((t : ℂ) • ofRealM C + ofRealM Y)) * Q) * D := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
                Matrix.mul_smul, Matrix.smul_mul]
    rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hz]
    simp
  obtain ⟨i, hi⟩ := gershgorin_re_le A z hdetA
  have hAentry : ∀ a b : Fin n, A a b = (d a)⁻¹ * ((t : ℂ) * T a b + Z a b) * d b := by
    intro a b
    simp [A, D, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hAii : (A i i).re ≤ ‖Z i i‖ := by
    rw [hAentry i i]
    have hcancel : (d i)⁻¹ * ((t : ℂ) * T i i + Z i i) * d i = (t : ℂ) * T i i + Z i i := by
      have := hd_ne i; field_simp [this]
    rw [hcancel]
    have hre : ((t : ℂ) * T i i + Z i i).re = t * (T i i).re + (Z i i).re := by simp
    rw [hre, hdiag i, mul_zero, zero_add]
    exact Complex.re_le_norm (Z i i)
  have hAij : ∀ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ (‖T i j‖ + ‖Z i j‖) * t ^ α := by
    intro j hj
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [hAentry i j]
    have hsplit : (d i)⁻¹ * ((t : ℂ) * T i j + Z i j) * d j =
        (d i)⁻¹ * (t : ℂ) * T i j * d j + (d i)⁻¹ * Z i j * d j := by ring
    rw [hsplit]
    have hnorm_d : ∀ k : Fin n, ‖d k‖ = ρ ^ lvl k := fun k => by
      dsimp only [d]; rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (le_of_lt hρpos) _)]
    have hTterm : ‖(d i)⁻¹ * (t : ℂ) * T i j * d j‖ ≤ ‖T i j‖ * t ^ α := by
      by_cases hT0 : T i j = 0
      · simp [hT0]
      · have hlt : lvl i < lvl j := (htri i j hT0).resolve_left hij
        rw [norm_mul, norm_mul, norm_mul, norm_inv, hnorm_d i, hnorm_d j,
          Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
        have hratio : (ρ ^ lvl i)⁻¹ * ρ ^ lvl j ≤ ρ := by
          have heq : (ρ ^ lvl i)⁻¹ * ρ ^ lvl j = ρ ^ (lvl j - lvl i) := by
            have h1 : lvl j = lvl i + (lvl j - lvl i) := by omega
            conv_lhs => rw [h1, pow_add]
            field_simp [pow_ne_zero (lvl i) (ne_of_gt hρpos)]
          rw [heq]
          calc ρ ^ (lvl j - lvl i) ≤ ρ ^ 1 :=
                pow_le_pow_of_le_one (le_of_lt hρpos) hρle1 (by omega)
            _ = ρ := pow_one ρ
        calc (ρ ^ lvl i)⁻¹ * t * ‖T i j‖ * ρ ^ lvl j
            = ‖T i j‖ * (t * ((ρ ^ lvl i)⁻¹ * ρ ^ lvl j)) := by ring
          _ ≤ ‖T i j‖ * (t * ρ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio (le_of_lt ht0)) (norm_nonneg _)
          _ = ‖T i j‖ * t ^ α := by rw [htρ]
    have hZterm : ‖(d i)⁻¹ * Z i j * d j‖ ≤ ‖Z i j‖ * t ^ α := by
      rw [norm_mul, norm_mul, norm_inv, hnorm_d i, hnorm_d j]
      have h1 : ρ ^ lvl j ≤ 1 := pow_le_one₀ (le_of_lt hρpos) hρle1
      have h2 : (ρ ^ lvl i)⁻¹ ≤ (ρ⁻¹) ^ (n - 2) := by
        rw [← inv_pow]
        have hρinv1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρpos).mpr hρle1
        exact pow_le_pow_right₀ hρinv1 (hlvl i)
      have hratio : (ρ ^ lvl i)⁻¹ * ρ ^ lvl j ≤ t ^ α := by
        calc (ρ ^ lvl i)⁻¹ * ρ ^ lvl j ≤ (ρ ^ lvl i)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (pow_nonneg (le_of_lt hρpos) _))
          _ = (ρ ^ lvl i)⁻¹ := mul_one _
          _ ≤ (ρ⁻¹) ^ (n - 2) := h2
          _ = t ^ α := hρinv
      calc (ρ ^ lvl i)⁻¹ * ‖Z i j‖ * ρ ^ lvl j
          = ‖Z i j‖ * ((ρ ^ lvl i)⁻¹ * ρ ^ lvl j) := by ring
        _ ≤ ‖Z i j‖ * t ^ α := mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
    calc ‖(d i)⁻¹ * (t : ℂ) * T i j * d j + (d i)⁻¹ * Z i j * d j‖
        ≤ ‖(d i)⁻¹ * (t : ℂ) * T i j * d j‖ + ‖(d i)⁻¹ * Z i j * d j‖ := norm_add_le _ _
      _ ≤ ‖T i j‖ * t ^ α + ‖Z i j‖ * t ^ α := add_le_add hTterm hZterm
      _ = (‖T i j‖ + ‖Z i j‖) * t ^ α := by ring
  have hsum_le : (A i i).re + ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ K * t ^ α := by
    have hdiag_le : (A i i).re ≤ (‖T i i‖ + ‖Z i i‖) * t ^ α := by
      calc (A i i).re ≤ ‖Z i i‖ := hAii
        _ ≤ ‖T i i‖ + ‖Z i i‖ := le_add_of_nonneg_left (norm_nonneg _)
        _ = (‖T i i‖ + ‖Z i i‖) * 1 := (mul_one _).symm
        _ ≤ (‖T i i‖ + ‖Z i i‖) * t ^ α :=
            mul_le_mul_of_nonneg_left htα1 (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hrow_sum : (A i i).re + ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤
        (∑ j : Fin n, (‖T i j‖ + ‖Z i j‖)) * t ^ α := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_mul, Finset.sum_mul]
      exact add_le_add hdiag_le (Finset.sum_le_sum hAij)
    have hrow_le_K : ∑ j : Fin n, (‖T i j‖ + ‖Z i j‖) ≤ K :=
      Finset.single_le_sum (f := fun a => ∑ j : Fin n, (‖T a j‖ + ‖Z a j‖))
        (fun a _ => Finset.sum_nonneg fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_univ i)
    exact le_trans hrow_sum (mul_le_mul_of_nonneg_right hrow_le_K (le_of_lt (Real.rpow_pos_of_pos ht0 _)))
  exact le_trans hi hsum_le

private def jordanNilp (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i.val + 1 = j.val then 1 else 0

private def bottomLeft (n : ℕ) (hn : 0 < n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.single ⟨n - 1, by omega⟩ ⟨0, hn⟩ 1

private lemma specAbsc_jordan_lower {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    t ^ (1 - 1 / (n : ℝ)) ≤ specAbsc (t • jordanNilp n + bottomLeft n (by omega)) := by
  let r : ℝ := t ^ (1 - 1 / (n : ℝ))
  have hrpos : 0 < r := Real.rpow_pos_of_pos ht _
  have hrn : r ^ n = t ^ (n - 1) := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht), ← Real.rpow_natCast]
    congr 1
    have hnR : (n : ℝ) ≠ 0 := by positivity
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hcast]; field_simp [hnR]
  let v : Fin n → ℂ := fun i => (((r / t) ^ i.val : ℝ) : ℂ)
  have hvne : v ≠ 0 := by
    intro h0
    have := congr_fun h0 ⟨0, by omega⟩
    simp [v] at this
  let M : Matrix (Fin n) (Fin n) ℝ := t • jordanNilp n + bottomLeft n (by omega)
  have heig : ((r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM M) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mulVec, dotProduct]
    apply sub_eq_zero.mpr
    by_cases hlast : i.val + 1 = n
    · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hsum : ∑ j : Fin n, ofRealM M i j * v j = 1 := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · have hne_succ0 : n - 1 + 1 ≠ 0 := by omega
          simp [ofRealM, M, jordanNilp, bottomLeft, hi_eq, hne_succ0, v]
        · intro j _ hj0
          have hne_succ : n - 1 + 1 ≠ j.val := by omega
          have hne_j0 : ⟨0, by omega⟩ ≠ j := hj0.symm
          simp [ofRealM, M, jordanNilp, bottomLeft, hi_eq, hne_succ, hne_j0]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      simp only [v, hi_eq]
      norm_cast
      rw [div_pow, ← mul_div_assoc, ← pow_succ', show n - 1 + 1 = n by omega, hrn]
      exact div_self (pow_ne_zero _ (ne_of_gt ht))
    · have hlt : i.val + 1 < n := by omega
      let i' : Fin n := ⟨i.val + 1, hlt⟩
      have hne_last : ⟨n - 1, by omega⟩ ≠ i := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hsum : ∑ j : Fin n, ofRealM M i j * v j = (t : ℂ) * v i' := by
        rw [Finset.sum_eq_single i']
        · simp [ofRealM, M, jordanNilp, bottomLeft, i', Matrix.single_apply, hne_last]
        · intro j _ hji'
          have hne_succ : i.val + 1 ≠ j.val := fun h => hji' (Fin.ext h.symm)
          simp [ofRealM, M, jordanNilp, bottomLeft, hne_succ, Matrix.single_apply, hne_last]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      simp only [v, i']
      norm_cast
      rw [pow_succ']
      field_simp [ne_of_gt ht]
  have hroot : (ofRealM M).charpoly.IsRoot (r : ℂ) := by
    rw [charpoly_isRoot_iff_det]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hvne, heig⟩
  have hle := (specAbsc_eq_max_re (by omega) M).1 (r : ℂ) hroot
  simpa [r] using hle

private lemma charpoly_roots_sum_eq_trace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M.charpoly.roots.sum = M.trace := by
  have hsp : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
  have hmon : M.charpoly.Monic := Matrix.charpoly_monic M
  have hprod : M.charpoly = (M.charpoly.roots.map (fun a => X - Polynomial.C a)).prod := by
    have h := hsp.eq_prod_roots
    rw [hmon.leadingCoeff, Polynomial.C_1, one_mul] at h
    exact h
  have hnext : M.charpoly.nextCoeff = -M.charpoly.roots.sum := by
    have hmul_next : ∀ (a : ℂ) (q : Polynomial ℂ), q.Monic →
        ((X - Polynomial.C a) * q).nextCoeff = q.nextCoeff - a := by
      intro a q hqm
      have hm1 : (X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
      have hdeg_mul : ((X - Polynomial.C a) * q).natDegree = q.natDegree + 1 := by
        rw [hm1.natDegree_mul hqm, Polynomial.natDegree_X_sub_C]; omega
      rw [Polynomial.nextCoeff, hdeg_mul]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hqm.coeff_natDegree, mul_one]
      by_cases hd0 : q.natDegree = 0
      · rw [Polynomial.nextCoeff, hd0]
        simp [Polynomial.coeff_X_mul_zero]
      · have hsucc : q.natDegree = (q.natDegree - 1) + 1 := by omega
        have hX : (X * q).coeff q.natDegree = q.coeff (q.natDegree - 1) := by
          conv_lhs => rw [hsucc]
          exact Polynomial.coeff_X_mul q (q.natDegree - 1)
        rw [hX, Polynomial.nextCoeff]; simp [hd0]
    have hind : ∀ s : Multiset ℂ, ((s.map (fun a => X - Polynomial.C a)).prod).nextCoeff = -s.sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp [Polynomial.nextCoeff]
      | cons a t ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
        have hm2 : (t.map (fun b => X - Polynomial.C b)).prod.Monic :=
          Polynomial.monic_multiset_prod_of_monic t (fun b => X - Polynomial.C b)
            (fun b _ => Polynomial.monic_X_sub_C b)
        rw [hmul_next a _ hm2, ih]
        ring
    conv_lhs => rw [hprod]
    exact hind M.charpoly.roots
  by_cases hn : n = 0
  · subst hn
    have hcard := charpoly_roots_card M
    have h0 : M.charpoly.roots = 0 := Multiset.card_eq_zero.mp hcard
    simp
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have htr : M.charpoly.coeff (n - 1) = -M.trace := by
    have h := Matrix.trace_eq_neg_charpoly_coeff M
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    rw [hcard] at h
    rw [h, neg_neg]
  have hdeg : M.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hnext2 : M.charpoly.nextCoeff = M.charpoly.coeff (n - 1) := by
    rw [Polynomial.nextCoeff, hdeg]
    simp [hn]
  rw [hnext2, htr] at hnext
  exact (neg_inj.mp hnext).symm

private lemma trace_g_conj_jordan_eq_zero {n : ℕ} (hn : 2 ≤ n)
    (g : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hspec : ∀ B, specAbsc (g B) = specAbsc B)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.det ≠ 0) :
    (g (P⁻¹ * jordanNilp n * P)).trace = 0 := by
  let N : Matrix (Fin n) (Fin n) ℝ := P⁻¹ * jordanNilp n * P
  let C : Matrix (Fin n) (Fin n) ℝ := g N
  have hN_roots : ∀ z : ℂ, (ofRealM N).charpoly.IsRoot z → z = 0 := by
    intro z hz
    rw [charpoly_isRoot_iff_det] at hz
    have hAC : (ofRealM P).det ≠ 0 := by
      change (Complex.ofRealHom.mapMatrix P).det ≠ 0
      rw [← Complex.ofRealHom.map_det]; exact Complex.ofReal_ne_zero.mpr hP
    have huC : IsUnit (ofRealM P).det := isUnit_iff_ne_zero.mpr hAC
    have hPinv : ofRealM P⁻¹ = (ofRealM P)⁻¹ := by
      symm; apply Matrix.inv_eq_left_inv
      have hmul : ofRealM P⁻¹ * ofRealM P = ofRealM (P⁻¹ * P) := by
        ext a b; simp [ofRealM, Matrix.mul_apply]
      rw [hmul, Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP)]
      ext a b; by_cases h : a = b <;> simp [ofRealM, Matrix.one_apply, h]
    have hconj : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM N).det =
        (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (jordanNilp n)).det := by
      have hofN : ofRealM N = (ofRealM P)⁻¹ * ofRealM (jordanNilp n) * ofRealM P := by
        dsimp only [N]
        have h1 : ofRealM (P⁻¹ * jordanNilp n * P) = ofRealM P⁻¹ * ofRealM (jordanNilp n) * ofRealM P := by
          ext a b; simp [ofRealM, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [h1, hPinv]
      have hmat : z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM N =
          (ofRealM P)⁻¹ * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (jordanNilp n)) * ofRealM P := by
        rw [hofN]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        rw [Matrix.nonsing_inv_mul _ huC]
      rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      have : (ofRealM P).det⁻¹ * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (jordanNilp n)).det * (ofRealM P).det =
          ((ofRealM P).det⁻¹ * (ofRealM P).det) * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (jordanNilp n)).det := by ring
      rw [this, inv_mul_cancel₀ hAC, one_mul]
    rw [hconj] at hz
    have hbt : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (jordanNilp n)).BlockTriangular id := by
      intro a b hab
      have hlt : b.val < a.val := hab
      have hne : a ≠ b := ne_of_gt hab
      have hns : a.val + 1 ≠ b.val := by omega
      simp [ofRealM, jordanNilp, hne, hns]
    rw [Matrix.det_of_isUpperTriangular hbt] at hz
    have hprod : ∏ i : Fin n, (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (jordanNilp n)) i i = z ^ n := by
      have : ∀ i : Fin n, (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (jordanNilp n)) i i = z := by
        intro i; simp [ofRealM, jordanNilp]
      simp [this]
    rw [hprod] at hz
    exact eq_zero_of_pow_eq_zero hz
  have hCre0 : ∀ z : ℂ, (ofRealM C).charpoly.IsRoot z → z.re = 0 := by
    rw [← specAbsc_neg_eq_zero_iff (by omega) C]
    have hN0 : specAbsc N = 0 ∧ specAbsc (-N) = 0 := by
      rw [specAbsc_neg_eq_zero_iff (by omega) N]
      intro z hz; rw [hN_roots z hz]; simp
    rw [show C = g N from rfl, ← map_neg, hspec N, hspec (-N)]
    exact hN0
  -- All eigenvalues of C are equal!
  have hall_eq : ∀ lam₁ lam₂ : ℂ,
      (ofRealM C).charpoly.IsRoot lam₁ → (ofRealM C).charpoly.IsRoot lam₂ → lam₁ = lam₂ := by
    intro lam₁ lam₂ h1 h2
    by_contra hne
    obtain ⟨Q, lvl, hQdet, hlvl, hdiag, htri⟩ :=
      exists_block_tri_of_two_evals hn (ofRealM C) hCre0 lam₁ lam₂ h1 h2 hne
    let Y : Matrix (Fin n) (Fin n) ℝ := g (P⁻¹ * bottomLeft n (by omega) * P)
    obtain ⟨K, hK⟩ := specAbsc_bound_of_block_tri hn C Y Q lvl hQdet hlvl hdiag htri
    -- Lower bound for all t ≥ 1: t^(1 - 1/n) ≤ specAbsc(t • C + Y) ≤ K * t^(1 - 1/(n-1))
    have hlow : ∀ t : ℝ, 1 ≤ t →
        t ^ (1 - 1 / (n : ℝ)) ≤ K * t ^ (1 - 1 / ((n - 1 : ℕ) : ℝ)) := by
      intro t ht
      have heq : t • C + Y = g (P⁻¹ * (t • jordanNilp n + bottomLeft n (by omega)) * P) := by
        dsimp only [C, N, Y]
        rw [← map_smul, ← map_add]
        congr 1
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      have hconj_spec : specAbsc (P⁻¹ * (t • jordanNilp n + bottomLeft n (by omega)) * P) =
          specAbsc (t • jordanNilp n + bottomLeft n (by omega)) := by
        -- Same Hurwitz shifts since P.det ≠ 0
        simp only [specAbsc]
        congr 1; ext s
        simp only [Set.mem_ofPred_eq]
        have huP : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
        have hmat : P⁻¹ * (t • jordanNilp n + bottomLeft n (by omega)) * P - s • 1 =
            P⁻¹ * ((t • jordanNilp n + bottomLeft n (by omega)) - s • 1) * P := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
          rw [Matrix.nonsing_inv_mul P huP]
        rw [hmat]
        -- Use hurwitz_conj inline via det
        have hAC : (ofRealM P).det ≠ 0 := by
          change (Complex.ofRealHom.mapMatrix P).det ≠ 0
          rw [← Complex.ofRealHom.map_det]; exact Complex.ofReal_ne_zero.mpr hP
        have huC : IsUnit (ofRealM P).det := isUnit_iff_ne_zero.mpr hAC
        have hPinv : ofRealM P⁻¹ = (ofRealM P)⁻¹ := by
          symm; apply Matrix.inv_eq_left_inv
          have hmul : ofRealM P⁻¹ * ofRealM P = ofRealM (P⁻¹ * P) := by
            ext a b; simp [ofRealM, Matrix.mul_apply]
          rw [hmul, Matrix.nonsing_inv_mul P huP]
          ext a b; by_cases h : a = b <;> simp [ofRealM, Matrix.one_apply, h]
        have hdet : ∀ z : ℂ,
            (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (P⁻¹ * ((t • jordanNilp n + bottomLeft n (by omega)) - s • 1) * P)).det =
            (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM ((t • jordanNilp n + bottomLeft n (by omega)) - s • 1)).det := by
          intro z
          have hof : ofRealM (P⁻¹ * ((t • jordanNilp n + bottomLeft n (by omega)) - s • 1) * P) =
              (ofRealM P)⁻¹ * ofRealM ((t • jordanNilp n + bottomLeft n (by omega)) - s • 1) * ofRealM P := by
            rw [← hPinv]
            ext a b; simp [ofRealM, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          have hmat' : z • (1 : Matrix (Fin n) (Fin n) ℂ) -
              ofRealM (P⁻¹ * ((t • jordanNilp n + bottomLeft n (by omega)) - s • 1) * P) =
              (ofRealM P)⁻¹ * (z • (1 : Matrix (Fin n) (Fin n) ℂ) -
                ofRealM ((t • jordanNilp n + bottomLeft n (by omega)) - s • 1)) * ofRealM P := by
            rw [hof]
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
            rw [Matrix.nonsing_inv_mul _ huC]
          rw [hmat', Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
          have : (ofRealM P).det⁻¹ * (z • (1 : Matrix (Fin n) (Fin n) ℂ) -
              ofRealM ((t • jordanNilp n + bottomLeft n (by omega)) - s • 1)).det * (ofRealM P).det =
              ((ofRealM P).det⁻¹ * (ofRealM P).det) * (z • (1 : Matrix (Fin n) (Fin n) ℂ) -
                ofRealM ((t • jordanNilp n + bottomLeft n (by omega)) - s • 1)).det := by ring
          rw [this, inv_mul_cancel₀ hAC, one_mul]
        simp only [hurwitz_iff_det, hdet]
      calc t ^ (1 - 1 / (n : ℝ))
          ≤ specAbsc (t • jordanNilp n + bottomLeft n (by omega)) := specAbsc_jordan_lower hn (by linarith)
        _ = specAbsc (P⁻¹ * (t • jordanNilp n + bottomLeft n (by omega)) * P) := hconj_spec.symm
        _ = specAbsc (t • C + Y) := by rw [heq, hspec]
        _ ≤ K * t ^ (1 - 1 / ((n - 1 : ℕ) : ℝ)) := hK t ht
    let δ : ℝ := (1 - 1 / (n : ℝ)) - (1 - 1 / ((n - 1 : ℕ) : ℝ))
    have hδpos : 0 < δ := by
      have h1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
      have h2 : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show n - 1 < n by omega)
      have h3 : 1 / (n : ℝ) < 1 / ((n - 1 : ℕ) : ℝ) := one_div_lt_one_div_of_lt h1 h2
      dsimp only [δ]; linarith
    let B : ℝ := max 1 (K + 1)
    have hB1 : 1 ≤ B := le_max_left _ _
    have hBpos : 0 < B := by linarith
    let t : ℝ := B ^ δ⁻¹
    have ht1 : 1 ≤ t := Real.one_le_rpow hB1 (inv_nonneg.mpr (le_of_lt hδpos))
    have ht0 : 0 < t := by linarith
    have hpow_le := hlow t ht1
    have htd : t ^ δ = B := by
      dsimp only [t]
      rw [← Real.rpow_mul (le_of_lt hBpos), inv_mul_cancel₀ (ne_of_gt hδpos), Real.rpow_one]
    have hdiv : t ^ δ ≤ K := by
      have hpos2 : 0 < t ^ (1 - 1 / ((n - 1 : ℕ) : ℝ)) := Real.rpow_pos_of_pos ht0 _
      have hmul : t ^ δ * t ^ (1 - 1 / ((n - 1 : ℕ) : ℝ)) = t ^ (1 - 1 / (n : ℝ)) := by
        rw [← Real.rpow_add ht0]; congr 1; dsimp only [δ]; ring
      rw [← hmul] at hpow_le
      exact le_of_mul_le_mul_right hpow_le hpos2
    rw [htd] at hdiv
    have : K + 1 ≤ B := le_max_right _ _
    linarith
  -- Now all roots of (ofRealM C).charpoly equal a single root lam₀ with lam₀.re = 0
  obtain ⟨lam₀, hlam₀, _⟩ := (specAbsc_eq_max_re (by omega) C).2
  have hsum_roots : (ofRealM C).charpoly.roots.sum = (n : ℂ) * lam₀ := by
    have hmap : (ofRealM C).charpoly.roots = Multiset.replicate n lam₀ := by
      apply Multiset.eq_replicate.mpr
      refine ⟨charpoly_roots_card (ofRealM C), fun z hz => ?_⟩
      exact hall_eq z lam₀ (Polynomial.isRoot_of_mem_roots hz) hlam₀
    rw [hmap, Multiset.sum_replicate, nsmul_eq_mul]
  have htrC : ((C.trace : ℝ) : ℂ) = (ofRealM C).trace := by
    simp [Matrix.trace, Matrix.diag, ofRealM]
  have heq_tr : ((C.trace : ℝ) : ℂ) = (n : ℂ) * lam₀ := by
    rw [htrC, ← charpoly_roots_sum_eq_trace (ofRealM C), hsum_roots]
  have hre_tr := congrArg Complex.re heq_tr
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] at hre_tr
  rw [hCre0 lam₀ hlam₀, mul_zero] at hre_tr
  exact hre_tr

private lemma single_add_jordan_similar {n : ℕ} (hn : 2 ≤ n) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.det ≠ 0 ∧
      Q⁻¹ * (Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ (1 : ℝ) + jordanNilp n) * Q = jordanNilp n := by
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ (1 : ℝ) + jordanNilp n
  have hM_entry : ∀ i j : Fin n, M i j =
      if i.val + 1 = j.val then (if i.val = 0 then 2 else 1) else 0 := by
    intro i j
    simp only [M, Matrix.add_apply, Matrix.single_apply, jordanNilp, Matrix.of_apply]
    by_cases h1 : i.val + 1 = j.val
    · by_cases h0 : i.val = 0
      · have hi0 : (⟨0, by omega⟩ : Fin n) = i := Fin.ext h0.symm
        have hj1 : (⟨1, by omega⟩ : Fin n) = j := Fin.ext (by change 1 = j.val; omega)
        have hj1v : j.val = 1 := by omega
        simp [h0, hi0, hj1, hj1v]; norm_num
      · have hi0 : (⟨0, by omega⟩ : Fin n) ≠ i := fun h => h0 (congrArg Fin.val h).symm
        simp [h1, h0, hi0]
    · have hnot : ¬ ((⟨0, by omega⟩ : Fin n) = i ∧ (⟨1, by omega⟩ : Fin n) = j) := by
        rintro ⟨hi, hj⟩
        have h0v : i.val = 0 := (congrArg Fin.val hi).symm
        have h1v : j.val = 1 := (congrArg Fin.val hj).symm
        omega
      simp [h1, hnot]
  let d : Fin n → ℝ := fun i => if i.val = 0 then 2 else 1
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  have hd_ne : ∀ i : Fin n, d i ≠ 0 := fun i => by dsimp only [d]; split_ifs <;> norm_num
  have hQdet : Q.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd_ne i
  have hQinv : Q⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    ext i j
    by_cases h : i = j
    · subst h; simp [Q, inv_mul_cancel₀ (hd_ne i)]
    · simp [Q, h]
  refine ⟨Q, hQdet, ?_⟩
  change Q⁻¹ * M * Q = jordanNilp n
  rw [hQinv]
  ext i j
  dsimp only [Q]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hM_entry]
  simp only [jordanNilp, Matrix.of_apply, d]
  by_cases h1 : i.val + 1 = j.val
  · by_cases hi0 : i.val = 0
    · have hj0 : j.val ≠ 0 := by omega
      simp [hi0, hj0]
    · have hj0 : j.val ≠ 0 := by omega
      simp [h1, hi0, hj0]
  · simp [h1]

private lemma trace_g_eq_trace {n : ℕ} (hn : 2 ≤ n)
    (g : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hg1 : g 1 = 1)
    (hspec : ∀ B, specAbsc (g B) = specAbsc B) :
    ∀ B : Matrix (Fin n) (Fin n) ℝ, (g B).trace = B.trace := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  -- Step 1: For any invertible P, (g (P⁻¹ * single i0 i1 1 * P)).trace = 0
  have hconj_e01 : ∀ P : Matrix (Fin n) (Fin n) ℝ, P.det ≠ 0 →
      (g (P⁻¹ * Matrix.single i0 i1 (1 : ℝ) * P)).trace = 0 := by
    intro P hP
    obtain ⟨Q, hQdet, hQ⟩ := single_add_jordan_similar hn
    have huQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQdet
    have huP : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
    have hPQdet : (Q * P).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hQdet hP
    have hPQinv : (Q * P)⁻¹ = P⁻¹ * Q⁻¹ := Matrix.mul_inv_rev Q P
    have hM : P⁻¹ * (Matrix.single i0 i1 (1 : ℝ) + jordanNilp n) * P =
        (Q⁻¹ * P)⁻¹ * jordanNilp n * (Q⁻¹ * P) := by
      have hQinv_det : Q⁻¹.det ≠ 0 := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hQdet
      have h1 : Matrix.single i0 i1 (1 : ℝ) + jordanNilp n = Q * jordanNilp n * Q⁻¹ := by
        calc Matrix.single i0 i1 (1 : ℝ) + jordanNilp n
            = Q * (Q⁻¹ * (Matrix.single i0 i1 (1 : ℝ) + jordanNilp n) * Q) * Q⁻¹ := by
              simp only [Matrix.mul_assoc]
              rw [Matrix.mul_nonsing_inv Q huQ, Matrix.mul_one, ← Matrix.mul_assoc Q Q⁻¹,
                Matrix.mul_nonsing_inv Q huQ, Matrix.one_mul]
          _ = Q * jordanNilp n * Q⁻¹ := by rw [hQ]
      rw [h1, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv Q huQ]
      simp only [Matrix.mul_assoc]
    have hQP_det : (Q⁻¹ * P).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact mul_ne_zero (inv_ne_zero hQdet) hP
    have htr1 : (g (P⁻¹ * (Matrix.single i0 i1 (1 : ℝ) + jordanNilp n) * P)).trace = 0 := by
      rw [hM]; exact trace_g_conj_jordan_eq_zero hn g hspec (Q⁻¹ * P) hQP_det
    have htr2 : (g (P⁻¹ * jordanNilp n * P)).trace = 0 :=
      trace_g_conj_jordan_eq_zero hn g hspec P hP
    rw [Matrix.mul_add, Matrix.add_mul, map_add, Matrix.trace_add, htr2, add_zero] at htr1
    exact htr1
  -- Step 2: Every off-diagonal single i j 1 (i ≠ j) is conjugate to single i0 i1 1
  have hoff : ∀ i j : Fin n, i ≠ j → (g (Matrix.single i j (1 : ℝ))).trace = 0 := by
    intro i j hij
    -- Build permutation σ with σ i0 = i and σ i1 = j
    let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i0 i
    let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ i1) j
    let σ : Equiv.Perm (Fin n) := σ₁.trans σ₂
    have hσ0 : σ i0 = i := by
      have h1 : σ₁ i0 = i := Equiv.swap_apply_left i0 i
      have hne1 : i ≠ σ₁ i1 := by
        rw [← h1]; intro h; exact hi01 (σ₁.injective h)
      simp only [σ, Equiv.trans_apply, h1, σ₂]
      exact Equiv.swap_apply_of_ne_of_ne hne1 hij
    have hσ1 : σ i1 = j := by
      simp [σ, σ₂]
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => if σ a = b then 1 else 0
    let Pinv : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => if a = σ b then 1 else 0
    have hPPinv : Pinv * P = 1 := by
      ext a b
      simp only [Matrix.mul_apply, P, Pinv, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ.symm a)]
      · by_cases h : a = b <;> simp [h]
      · intro k _ hk
        have hne : a ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hPdet : P.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hPPinv
      rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
      exact zero_ne_one h1
    have hPinv_eq : P⁻¹ = Pinv := Matrix.inv_eq_left_inv hPPinv
    have hconj : P⁻¹ * Matrix.single i0 i1 (1 : ℝ) * P = Matrix.single i j (1 : ℝ) := by
      rw [hPinv_eq]
      ext a b
      simp only [Matrix.mul_apply, P, Pinv, Matrix.of_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i1]
      · rw [Finset.sum_eq_single i0]
        · by_cases ha : i = a
          · subst ha; by_cases hb : j = b
            · subst hb; simp [hσ0, hσ1]
            · simp [hσ0, hσ1, hb, Ne.symm hb]
          · simp [hσ0, hσ1, ha, Ne.symm ha]
        · intro k _ hk; simp [hk.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk
        simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hconj]
    exact hconj_e01 P hPdet
  have hdiag_diff : ∀ i : Fin n, i ≠ i0 →
      (g (Matrix.single i i (1 : ℝ) - Matrix.single i0 i0 (1 : ℝ))).trace = 0 := by
    intro i hi
    let E : Matrix (Fin n) (Fin n) ℝ := 1 + Matrix.single i i0 (1 : ℝ)
    let Einv : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.single i i0 (1 : ℝ)
    have hsq : Matrix.single i i0 (1 : ℝ) * Matrix.single i i0 (1 : ℝ) = 0 := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = i0
      · subst hk; simp [hi]
      · simp [Ne.symm hk]
    have hEEinv : Einv * E = 1 := by
      dsimp only [E, Einv]
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, hsq, add_zero, add_sub_cancel_right]
    have hEdet : E.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hEEinv
      rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
      exact zero_ne_one h1
    have hEinv_eq : E⁻¹ = Einv := Matrix.inv_eq_left_inv hEEinv
    have hEinv_det : Einv.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hEEinv
      rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
      exact zero_ne_one h1
    have hmul_id : E * Matrix.single i0 i (1 : ℝ) * Einv =
        (Matrix.single i i (1 : ℝ) - Matrix.single i0 i0 (1 : ℝ)) +
        Matrix.single i0 i (1 : ℝ) - Matrix.single i i0 (1 : ℝ) := by
      ext a b
      simp only [E, Einv, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
        Matrix.single_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i0]
        · by_cases ha0 : a = i0
          · subst a
            by_cases hb0 : b = i0
            · subst b; simp [hi]
            · by_cases hbi : b = i
              · subst b; simp [hi, hi.symm]
              · simp [hi, Ne.symm hb0, Ne.symm hbi]
          · by_cases hai : a = i
            · subst a
              by_cases hb0 : b = i0
              · subst b; simp [hi, hi.symm]
              · by_cases hbi : b = i
                · subst b; simp [hi, hi.symm]
                · simp [hi, hi.symm, Ne.symm hb0, Ne.symm hbi]
            · by_cases hb0 : b = i0
              · subst b; simp [hi, ha0, Ne.symm ha0, Ne.symm hai]
              · by_cases hbi : b = i
                · subst b; simp [hi.symm, ha0, Ne.symm ha0, Ne.symm hai]
                · simp [ha0, Ne.symm ha0, Ne.symm hai, Ne.symm hb0, Ne.symm hbi]
        · intro k _ hk; simp [hk.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk
        have hzero : ∑ x : Fin n, ((if a = x then (1 : ℝ) else 0) + (if i = a ∧ i0 = x then 1 else 0)) *
            (if i0 = x ∧ i = k then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          simp [hk.symm]
        rw [hzero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    let σ : Equiv.Perm (Fin n) := Equiv.swap i1 i
    have hσ0 : σ i0 = i0 := Equiv.swap_apply_of_ne_of_ne hi01 hi.symm
    have hσ1 : σ i1 = i := Equiv.swap_apply_left i1 i
    let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => if σ a = b then 1 else 0
    let Sinv : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => if a = σ b then 1 else 0
    have hSSinv : Sinv * S = 1 := by
      ext a b
      simp only [Matrix.mul_apply, S, Sinv, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ.symm a)]
      · by_cases h : a = b <;> simp [h]
      · intro k _ hk
        have hne : a ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hSdet : S.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hSSinv
      rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
      exact zero_ne_one h1
    have hSinv_eq : S⁻¹ = Sinv := Matrix.inv_eq_left_inv hSSinv
    have hSconj : S⁻¹ * Matrix.single i0 i1 (1 : ℝ) * S = Matrix.single i0 i (1 : ℝ) := by
      rw [hSinv_eq]
      ext a b
      simp only [Matrix.mul_apply, S, Sinv, Matrix.of_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i1]
      · rw [Finset.sum_eq_single i0]
        · by_cases ha : a = i0 <;> by_cases hb : b = i <;> simp [hσ0, hσ1, ha, hb, eq_comm]
        · intro k _ hk; simp [hk.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hSEdet : (S * Einv).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hSdet hEinv_det
    have hSEinv : (S * Einv)⁻¹ = E * S⁻¹ := by
      rw [Matrix.mul_inv_rev, ← hEinv_eq, Matrix.nonsing_inv_nonsing_inv E (isUnit_iff_ne_zero.mpr hEdet)]
    have htot : (S * Einv)⁻¹ * Matrix.single i0 i1 (1 : ℝ) * (S * Einv) =
        (Matrix.single i i (1 : ℝ) - Matrix.single i0 i0 (1 : ℝ)) +
        Matrix.single i0 i (1 : ℝ) - Matrix.single i i0 (1 : ℝ) := by
      rw [hSEinv, ← hmul_id, ← hSconj]
      simp only [Matrix.mul_assoc]
    have htr0 := hconj_e01 (S * Einv) hSEdet
    rw [htot, map_sub, map_add, Matrix.trace_sub, Matrix.trace_add,
      hoff i0 i hi.symm, hoff i i0 hi, add_zero, sub_zero] at htr0
    exact htr0
  -- Step 4: Decompose any B and take trace ∘ g!
  intro B
  let avg : ℝ := B.trace / (n : ℝ)
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hdecomp : B = avg • (1 : Matrix (Fin n) (Fin n) ℝ) +
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, B i j • Matrix.single i j (1 : ℝ)) +
      (∑ i ∈ Finset.univ.erase i0, (B i i - avg) • (Matrix.single i i (1 : ℝ) - Matrix.single i0 i0 (1 : ℝ))) := by
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply,
      Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      have hoff0 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          B i j * (if i = a ∧ j = a then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
        have hij : j ≠ i := (Finset.mem_erase.mp hj).1
        have hnot : ¬ (i = a ∧ j = a) := fun ⟨h1, h2⟩ => hij (h2.trans h1.symm)
        simp [hnot]
      rw [hoff0, add_zero, if_pos rfl, mul_one]
      by_cases ha0 : a = i0
      · subst ha0
        have hsum_er : ∑ i ∈ Finset.univ.erase i0,
            (B i i - avg) * ((if i = i0 ∧ i = i0 then (1 : ℝ) else 0) - (if i0 = i0 ∧ i0 = i0 then 1 else 0)) =
            -(∑ i ∈ Finset.univ.erase i0, (B i i - avg)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
          simp [hne]
        rw [hsum_er]
        have hsum_all : ∑ i ∈ Finset.univ.erase i0, (B i i - avg) =
            (B.trace - B i0 i0) - ((n - 1 : ℕ) : ℝ) * avg := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have htr_split : B.trace = B i0 i0 + ∑ i ∈ Finset.univ.erase i0, B i i := by
            simp only [Matrix.trace, Matrix.diag]
            exact (Finset.add_sum_erase _ (fun i => B i i) (Finset.mem_univ i0)).symm
          linarith
        rw [hsum_all]
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        rw [hcast]
        dsimp only [avg]
        field_simp [hnR]
        ring
      · rw [Finset.sum_eq_single a]
        · simp [Ne.symm ha0]
        · intro i _ hia
          have hne0 : i0 ≠ a := Ne.symm ha0
          simp [hia, hne0]
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩) h
    · have hdiag0 : ∑ i ∈ Finset.univ.erase i0,
          (B i i - avg) * ((if i = a ∧ i = b then (1 : ℝ) else 0) - (if i0 = a ∧ i0 = b then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : ¬ (i = a ∧ i = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
        have h2 : ¬ (i0 = a ∧ i0 = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
        simp [h1, h2]
      rw [hdiag0, add_zero, if_neg hab, mul_zero, zero_add]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hjb; simp [hjb]
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩) h
      · intro i _ hia
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hia]
      · intro h; exact absurd (Finset.mem_univ a) h
  conv_lhs => rw [hdecomp]
  simp only [map_add, map_smul, map_sum, hg1, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_sum, smul_eq_mul]
  have htr_off : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, B i j * (g (Matrix.single i j 1)).trace = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
    rw [hoff i j (Finset.mem_erase.mp hj).1.symm, mul_zero]
  have htr_diag : ∑ i ∈ Finset.univ.erase i0,
      (B i i - avg) * (g (Matrix.single i i 1 - Matrix.single i0 i0 1)).trace = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hdiag_diff i (Finset.mem_erase.mp hi).1, mul_zero]
  rw [htr_off, htr_diag, add_zero, add_zero, Matrix.trace_one, Fintype.card_fin]
  dsimp only [avg]
  field_simp [hnR]


private lemma specAbsc_conj {n : ℕ} (P B : Matrix (Fin n) (Fin n) ℝ) (hP : P.det ≠ 0) :
    specAbsc (P⁻¹ * B * P) = specAbsc B := by
  have huP : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hAC : (ofRealM P).det ≠ 0 := by rw [ofRealM_det]; exact Complex.ofReal_ne_zero.mpr hP
  have huC : IsUnit (ofRealM P).det := isUnit_iff_ne_zero.mpr hAC
  have hroot : ∀ z : ℂ, (ofRealM (P⁻¹ * B * P)).charpoly.IsRoot z ↔ (ofRealM B).charpoly.IsRoot z := by
    intro z
    rw [charpoly_isRoot_iff_det, charpoly_isRoot_iff_det]
    have hmat : z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (P⁻¹ * B * P) =
        (ofRealM P)⁻¹ * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM B) * ofRealM P := by
      rw [ofRealM_mul, ofRealM_mul, ofRealM_inv P hP]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      rw [Matrix.nonsing_inv_mul _ huC]
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    have : (ofRealM P).det⁻¹ * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM B).det * (ofRealM P).det =
        ((ofRealM P).det⁻¹ * (ofRealM P).det) * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM B).det := by ring
    rw [this, inv_mul_cancel₀ hAC, one_mul]
  simp only [specAbsc]
  congr 1; ext t
  simp only [Set.mem_ofPred_eq, hurwitz_sub_smul_iff, hroot]

private lemma charpoly_conj_eq {n : ℕ} (P B : Matrix (Fin n) (Fin n) ℂ) (hP : P.det ≠ 0) :
    (P⁻¹ * B * P).charpoly = B.charpoly := by
  have huP : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P huP, Matrix.one_mul]

private def IsRankLeOne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i₁ i₂ j₁ j₂ : Fin n, A i₁ j₁ * A i₂ j₂ = A i₁ j₂ * A i₂ j₁

/-! ### Section 4A: Conjugation of rank-1 idempotents & simple real eigenvalue 1 block decomposition -/

private lemma exists_rank1_idemp_conj {n : ℕ} (hn : 2 ≤ n) (u v : Fin n → ℝ) (hvu : v ⬝ᵥ u = 1) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.det ≠ 0 ∧
      Q⁻¹ * Matrix.vecMulVec u v * Q = Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 := by
  have hu0 : u ≠ 0 := by intro h; rw [h, dotProduct_zero] at hvu; exact zero_ne_one hvu
  let S : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range (fun _ : Fin 1 => u))
  have hS_eq : S = Submodule.span ℝ {u} := by
    dsimp only [S]; congr 1; ext x; simp
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => v ⬝ᵥ x
      map_add' := fun x y => dotProduct_add v x y
      map_smul' := fun c x => by simp [dotProduct_smul] }
  let K : Submodule ℝ (Fin n → ℝ) := LinearMap.ker L
  have hSK : IsCompl S K := by
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x ⟨hxS, hxK⟩
      have hxS' : x ∈ Submodule.span ℝ {u} := by rwa [← hS_eq]
      rw [Submodule.mem_span_singleton] at hxS'
      obtain ⟨c, rfl⟩ := hxS'
      change c • u ∈ LinearMap.ker L at hxK
      rw [LinearMap.mem_ker] at hxK
      change v ⬝ᵥ (c • u) = 0 at hxK
      rw [dotProduct_smul, smul_eq_mul, hvu, mul_one] at hxK
      rw [hxK, zero_smul]
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro x
      rw [Submodule.mem_sup]
      refine ⟨(v ⬝ᵥ x) • u, ?_, x - (v ⬝ᵥ x) • u, ?_, by abel⟩
      · rw [hS_eq]; exact Submodule.mem_span_singleton.mpr ⟨v ⬝ᵥ x, rfl⟩
      · rw [LinearMap.mem_ker]
        change v ⬝ᵥ (x - (v ⬝ᵥ x) • u) = 0
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hvu, mul_one, sub_self]
  have hli_u : LinearIndependent ℝ (fun _ : Fin 1 => u) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_one] at hc
    have h0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hu0
    rwa [Subsingleton.elim i 0]
  let bS : Module.Basis (Fin 1) ℝ S := Module.Basis.span hli_u
  let bK := Module.finBasis ℝ K
  have hdimS : Module.finrank ℝ S = 1 := by rw [Module.finrank_eq_card_basis bS, Fintype.card_fin]
  have hdimK : Module.finrank ℝ K = n - 1 := by
    have h := Submodule.finrank_add_eq_of_isCompl hSK
    rw [Module.finrank_pi, Fintype.card_fin, hdimS] at h; omega
  let eK : Fin (n - 1) ≃ Fin (Module.finrank ℝ K) := finCongr hdimK.symm
  let eFin : Fin 1 ⊕ Fin (n - 1) ≃ Fin n := (finSumFinEquiv).trans (finCongr (by omega))
  let bProd : Module.Basis (Fin 1 ⊕ Fin (n - 1)) ℝ (Fin n → ℝ) :=
    (bS.prod (bK.reindex eK.symm)).map (Submodule.prodEquivOfIsCompl S K hSK)
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := bProd.reindex eFin
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => b j i
  let Qinv : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (b.repr (Pi.single j 1)) i
  have hQQinv : Q * Qinv = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Q, Qinv, Matrix.of_apply, Matrix.one_apply]
    have hsum := congr_fun (b.sum_repr (Pi.single j (1 : ℝ))) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hsum
    rw [← hsum]; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hQdet : Q.det ≠ 0 := by
    intro h0; have h1 := congrArg Matrix.det hQQinv
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1; exact zero_ne_one h1
  have huQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQdet
  have hQe : ∀ j : Fin n, Q *ᵥ Pi.single j 1 = b j := fun j => by ext i; simp [Q, Matrix.mulVec_single]
  have he0 : eFin.symm ⟨0, by omega⟩ = Sum.inl 0 := by
    apply eFin.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [eFin]
  have hb0 : b ⟨0, by omega⟩ = u := by
    dsimp only [b, bProd]
    rw [Module.Basis.reindex_apply, he0, Module.Basis.map_apply, Module.Basis.prod_apply]
    simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
    change (bS 0 : Fin n → ℝ) + (0 : K) = u
    rw [Submodule.coe_zero, add_zero]
    exact congrArg Subtype.val (Module.Basis.span_apply hli_u 0)
  have hbK_mem : ∀ j : Fin n, j ≠ ⟨0, by omega⟩ → b j ∈ K := by
    intro j hj
    cases hje : eFin.symm j with
    | inl j0 =>
      exfalso; apply hj
      have hj0 : j0 = 0 := Subsingleton.elim j0 0
      subst hj0
      have := (Equiv.symm_apply_eq eFin).mp hje
      rw [this]; apply Fin.ext; simp [eFin]
    | inr j1 =>
      have hj_eq : j = eFin (Sum.inr j1) := (Equiv.symm_apply_eq eFin).mp hje
      have hbj : b j = ((bK (eK j1) : K) : Fin n → ℝ) := by
        dsimp only [b, bProd]
        rw [Module.Basis.reindex_apply, hje, Module.Basis.map_apply, Module.Basis.prod_apply]
        simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
        change (0 : S) + ((bK.reindex eK.symm) j1 : Fin n → ℝ) = _
        rw [Submodule.coe_zero, zero_add]
        simp [Module.Basis.reindex_apply]
      rw [hbj]; exact (bK (eK j1)).2
  let i0 : Fin n := ⟨0, by omega⟩
  refine ⟨Q, hQdet, ?_⟩
  have hmul : Matrix.vecMulVec u v * Q = Q * Matrix.single i0 i0 (1 : ℝ) := by
    apply Matrix.ext_col
    intro j
    have h1 : (Matrix.vecMulVec u v * Q) *ᵥ Pi.single j (1 : ℝ) = (v ⬝ᵥ b j) • u := by
      rw [← Matrix.mulVec_mulVec, hQe j]
      ext i
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [← Finset.mul_sum, mul_comm]
    have h2 : (Q * Matrix.single i0 i0 (1 : ℝ)) *ᵥ Pi.single j (1 : ℝ) =
        if j = i0 then u else 0 := by
      rw [← Matrix.mulVec_mulVec]
      by_cases hj : j = i0
      · subst hj
        have hs : Matrix.single i0 i0 (1 : ℝ) *ᵥ Pi.single i0 (1 : ℝ) = Pi.single i0 (1 : ℝ) := by
          ext i
          by_cases hi : i = i0
          · subst hi; simp [Matrix.mulVec_single, Matrix.single_apply, Pi.single_apply]
          · simp [Matrix.mulVec_single, Matrix.single_apply, Pi.single_apply, hi, Ne.symm hi]
        rw [hs, hQe, hb0, if_pos rfl]
      · have hs : Matrix.single i0 i0 (1 : ℝ) *ᵥ Pi.single j (1 : ℝ) = 0 := by
          ext i; simp [Matrix.mulVec_single, Matrix.single_apply, Ne.symm hj]
        rw [hs, Matrix.mulVec_zero, if_neg hj]
    ext i
    have hi1 := congr_fun h1 i
    have hi2 := congr_fun h2 i
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul] at hi1 hi2
    rw [hi1, hi2]
    by_cases hj : j = i0
    · subst hj; rw [hb0, hvu, one_smul, if_pos rfl]
    · have h0 : v ⬝ᵥ b j = 0 := LinearMap.mem_ker.mp (hbK_mem j hj)
      rw [h0, zero_smul, if_neg hj]
  calc Q⁻¹ * Matrix.vecMulVec u v * Q = Q⁻¹ * (Matrix.vecMulVec u v * Q) := Matrix.mul_assoc _ _ _
    _ = Q⁻¹ * (Q * Matrix.single i0 i0 (1 : ℝ)) := by rw [hmul]
    _ = (Q⁻¹ * Q) * Matrix.single i0 i0 (1 : ℝ) := (Matrix.mul_assoc _ _ _).symm
    _ = Matrix.single i0 i0 (1 : ℝ) := by rw [Matrix.nonsing_inv_mul Q huQ, Matrix.one_mul]

private lemma simple_one_block_decomp {n : ℕ} (hn : 2 ≤ n)
    (C : Matrix (Fin n) (Fin n) ℝ)
    (hmax : specAbsc C = 1) (hmin : specAbsc (-C) = 0) (htr : C.trace = 1) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.det ≠ 0 ∧
      (Q⁻¹ * C * Q) ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 ∧
      (∀ j : Fin n, j ≠ ⟨0, by omega⟩ → (Q⁻¹ * C * Q) ⟨0, by omega⟩ j = 0) ∧
      (∀ i : Fin n, i ≠ ⟨0, by omega⟩ → (Q⁻¹ * C * Q) i ⟨0, by omega⟩ = 0) ∧
      (∀ z : ℂ, (ofRealM (Matrix.of fun i j : Fin (n - 1) =>
        (Q⁻¹ * C * Q) ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩)).charpoly.IsRoot z → z.re ≤ 0) := by
  let R := (ofRealM C).charpoly.roots
  have hmon : (ofRealM C).charpoly.Monic := Matrix.charpoly_monic _
  have hre_nonneg : ∀ z : ℂ, (ofRealM C).charpoly.IsRoot z → 0 ≤ z.re := by
    intro z hz
    have hneg : (ofRealM (-C)).charpoly.IsRoot (-z) := by
      rw [charpoly_isRoot_iff_det] at hz ⊢
      have hmat : (-z) • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (-C) =
          -(z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM C) := by
        ext a b; by_cases h : a = b <;> simp [ofRealM, h]; ring
      rw [hmat, Matrix.det_neg, hz, mul_zero]
    have hle := (specAbsc_eq_max_re (by omega) (-C)).1 (-z) hneg
    rw [hmin] at hle; simp at hle; linarith
  -- Pick root z₀ with z₀.re = 1
  obtain ⟨z₀, hz₀_root, hz₀_re⟩ := (specAbsc_eq_max_re (by omega) C).2
  rw [hmax] at hz₀_re
  have hz₀_mem : z₀ ∈ R := (Polynomial.mem_roots hmon.ne_zero).mpr hz₀_root
  let R' := R.erase z₀
  have hR_eq : R = z₀ ::ₘ R' := (Multiset.cons_erase hz₀_mem).symm
  have hsum_re : (R.map Complex.re).sum = 1 := by
    have h1 : (R.map Complex.re).sum = (R.sum).re := by
      have : ∀ s : Multiset ℂ, (s.map Complex.re).sum = (s.sum).re := fun s => by
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a t ih => simp [ih]
      exact this R
    rw [h1, charpoly_roots_sum_eq_trace (ofRealM C)]
    have : ((ofRealM C).trace).re = C.trace := by
      have : (ofRealM C).trace = (C.trace : ℂ) := by simp [Matrix.trace, Matrix.diag, ofRealM]
      rw [this]; simp
    rw [this, htr]
  have hR'_sum0 : (R'.map Complex.re).sum = 0 := by
    rw [hR_eq, Multiset.map_cons, Multiset.sum_cons, hz₀_re] at hsum_re
    linarith
  have hR'_re0 : ∀ z ∈ R', z.re = 0 := by
    have hnonneg : ∀ x ∈ R'.map Complex.re, (0 : ℝ) ≤ x := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
      exact hre_nonneg z (Polynomial.isRoot_of_mem_roots (Multiset.mem_of_mem_erase hz))
    have hall0 : ∀ x ∈ R'.map Complex.re, x = 0 := by
      intro x hx
      by_contra hne0
      have hxpos : 0 < x := lt_of_le_of_ne (hnonneg x hx) (Ne.symm hne0)
      have hge : x ≤ (R'.map Complex.re).sum := by
        have hcons := (Multiset.cons_erase hx).symm
        rw [hcons, Multiset.sum_cons]
        have hrest : 0 ≤ ((R'.map Complex.re).erase x).sum :=
          Multiset.sum_nonneg fun y hy => hnonneg y (Multiset.mem_of_mem_erase hy)
        linarith
      linarith
    intro z hz
    exact hall0 z.re (Multiset.mem_map.mpr ⟨z, hz, rfl⟩)
  -- Conjugation shows z₀.im = 0, so z₀ = 1!
  have hconj_root : ∀ z : ℂ, (ofRealM C).charpoly.IsRoot z → (ofRealM C).charpoly.IsRoot (star z) := by
    intro z hz
    rw [charpoly_isRoot_iff_det] at hz ⊢
    have hmap : star z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM C =
        (starRingEnd ℂ).mapMatrix (z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM C) := by
      ext a b; by_cases h : a = b <;> simp [ofRealM, h]
    rw [hmap, ← RingHom.map_det, hz, map_zero]
  have hz₀_eq1 : z₀ = 1 := by
    apply Complex.ext
    · simpa using hz₀_re
    · simp only [Complex.one_im]
      by_contra him
      have hne_star : star z₀ ≠ z₀ := by
        intro h
        have h1 : (star z₀).im = z₀.im := congrArg Complex.im h
        simp only [RCLike.star_def, Complex.conj_im] at h1
        exact him (by linarith)
      have hstar_mem : star z₀ ∈ R' := by
        have hmem : star z₀ ∈ R := (Polynomial.mem_roots hmon.ne_zero).mpr (hconj_root z₀ hz₀_root)
        exact (Multiset.mem_erase_of_ne hne_star).mpr hmem
      have hre0 := hR'_re0 (star z₀) hstar_mem
      simp [hz₀_re] at hre0
  subst hz₀_eq1
  have hcount1 : R.count 1 = 1 := by
    rw [hR_eq, Multiset.count_cons_self]
    have hnot : (1 : ℂ) ∉ R' := fun h => by
      have := hR'_re0 1 h; simp at this
    rw [Multiset.count_eq_zero.mpr hnot]
  -- Now construct real decomposition ℝ^n = ker(C - 1) ⊕ range(C - 1)
  let T : Module.End ℝ (Fin n → ℝ) := Matrix.toLin' (C - 1)
  let V₁ : Submodule ℝ (Fin n → ℝ) := LinearMap.ker T
  let V₂ : Submodule ℝ (Fin n → ℝ) := LinearMap.range T
  -- Helper: if 2 linearly independent vectors span a C-invariant 2D subspace on which C has only eigenvalue 1,
  -- then R.count 1 ≥ 2, contradicting hcount1!
  have hno_2d_one : ∀ (v₁ v₂ : Fin n → ℝ) (a b : ℝ),
      LinearIndependent ℝ (![v₁, v₂] : Fin 2 → Fin n → ℝ) →
      C *ᵥ v₁ = v₁ → C *ᵥ v₂ = a • v₁ + v₂ → False := by
    intro v₁ v₂ a b hli hv₁ hv₂
    let f2 : Fin 2 → Fin n → ℝ := ![v₁, v₂]
    let S2 : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range f2)
    obtain ⟨U, hSU⟩ := Submodule.exists_isCompl S2
    let bS2 : Module.Basis (Fin 2) ℝ S2 := Module.Basis.span hli
    let bU := Module.finBasis ℝ U
    have hdimS2 : Module.finrank ℝ S2 = 2 := by rw [Module.finrank_eq_card_basis bS2, Fintype.card_fin]
    have hdimU : Module.finrank ℝ U = n - 2 := by
      have h := Submodule.finrank_add_eq_of_isCompl hSU
      rw [Module.finrank_pi, Fintype.card_fin, hdimS2] at h; omega
    let eU : Fin (n - 2) ≃ Fin (Module.finrank ℝ U) := finCongr hdimU.symm
    let eFin : Fin 2 ⊕ Fin (n - 2) ≃ Fin n := (finSumFinEquiv).trans (finCongr (by omega))
    let bProd : Module.Basis (Fin 2 ⊕ Fin (n - 2)) ℝ (Fin n → ℝ) :=
      (bS2.prod (bU.reindex eU.symm)).map (Submodule.prodEquivOfIsCompl S2 U hSU)
    let bas : Module.Basis (Fin n) ℝ (Fin n → ℝ) := bProd.reindex eFin
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => bas j i
    let Pinv : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (bas.repr (Pi.single j 1)) i
    have hPPinv : P * Pinv = 1 := by
      ext i j
      simp only [Matrix.mul_apply, P, Pinv, Matrix.of_apply, Matrix.one_apply]
      have hsum := congr_fun (bas.sum_repr (Pi.single j (1 : ℝ))) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hsum
      rw [← hsum]; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hPdet : P.det ≠ 0 := by
      intro h0; have h1 := congrArg Matrix.det hPPinv
      rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1; exact zero_ne_one h1
    have huP : IsUnit P.det := isUnit_iff_ne_zero.mpr hPdet
    have hPe : ∀ j : Fin n, P *ᵥ Pi.single j 1 = bas j := fun j => by ext i; simp [P, Matrix.mulVec_single]
    have he0 : eFin.symm ⟨0, by omega⟩ = Sum.inl 0 := by
      apply eFin.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [eFin]
    have he1 : eFin.symm ⟨1, by omega⟩ = Sum.inl 1 := by
      apply eFin.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [eFin]
    have hb0 : bas ⟨0, by omega⟩ = v₁ := by
      dsimp only [bas, bProd]
      rw [Module.Basis.reindex_apply, he0, Module.Basis.map_apply, Module.Basis.prod_apply]
      simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
      change (bS2 0 : Fin n → ℝ) + (0 : U) = v₁
      rw [Submodule.coe_zero, add_zero]
      exact congrArg Subtype.val (Module.Basis.span_apply hli 0)
    have hb1 : bas ⟨1, by omega⟩ = v₂ := by
      dsimp only [bas, bProd]
      rw [Module.Basis.reindex_apply, he1, Module.Basis.map_apply, Module.Basis.prod_apply]
      simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
      change (bS2 1 : Fin n → ℝ) + (0 : U) = v₂
      rw [Submodule.coe_zero, add_zero]
      exact congrArg Subtype.val (Module.Basis.span_apply hli 1)
    let M : Matrix (Fin n) (Fin n) ℝ := P⁻¹ * C * P
    have hMcol0 : ∀ i : Fin n, M i ⟨0, by omega⟩ = if i = ⟨0, by omega⟩ then 1 else 0 := by
      have hcol : M *ᵥ Pi.single ⟨0, by omega⟩ 1 = Pi.single ⟨0, by omega⟩ 1 := by
        rw [show M = P⁻¹ * C * P from rfl, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hPe ⟨0, by omega⟩, hb0, hv₁, ← hb0, ← hPe ⟨0, by omega⟩, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul P huP, Matrix.one_mulVec]
      intro i; have := congr_fun hcol i; simpa [Matrix.mulVec_single, Pi.single_apply] using this
    have hMcol1 : ∀ i : Fin n, M i ⟨1, by omega⟩ =
        (if i = ⟨0, by omega⟩ then a else 0) + (if i = ⟨1, by omega⟩ then 1 else 0) := by
      have hcol : M *ᵥ Pi.single ⟨1, by omega⟩ 1 =
          a • Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1 := by
        rw [show M = P⁻¹ * C * P from rfl, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hPe ⟨1, by omega⟩, hb1, hv₂, ← hb0, ← hb1, ← hPe ⟨0, by omega⟩, ← hPe ⟨1, by omega⟩,
          Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        simp only [Matrix.nonsing_inv_mul P huP, Matrix.one_mulVec]
      intro i; have := congr_fun hcol i; simpa [Matrix.mulVec_single, Pi.single_apply] using this
    -- Show (X - 1)^2 ∣ (ofRealM M).charpoly = (ofRealM C).charpoly!
    let MC : Matrix (Fin n) (Fin n) ℂ := ofRealM M
    have hchar_eq : MC.charpoly = (ofRealM C).charpoly := by
      have hof : MC = (ofRealM P)⁻¹ * ofRealM C * ofRealM P := by
        dsimp only [MC, M]; rw [ofRealM_mul, ofRealM_mul, ofRealM_inv P hPdet]
      rw [hof]
      exact charpoly_conj_eq (ofRealM P) (ofRealM C) (by rw [ofRealM_det]; exact Complex.ofReal_ne_zero.mpr hPdet)
    -- Compute MC.charpoly = det(X•1 - MC): block upper-triangular with block function bfn i = if i.val < 2 then 0 else 1!
    -- Even easier: MC.charmatrix has col 0 = (X - 1)•e_0 and col 1 = (-a)•e_0 + (X - 1)•e_1!
    -- Using Leibniz formula, every perm σ with nonzero product must fix 0 (Wait: if σ i = 0, then in col 0 row σ 0 is 0 unless σ 0 = 0!
    -- Wait: Leibniz is ∏ i, A (σ i) i, so col 0 gives A (σ 0) 0! That's 0 unless σ 0 = 0!
    -- Once σ 0 = 0, col 1 gives A (σ 1) 1! Since σ 1 ≠ σ 0 = 0, σ 1 ≠ 0, so A (σ 1) 1 = 0 unless σ 1 = 1!!
    -- OMG!! SO EVERY NONZERO TERM IN LEIBNIZ HAS σ 0 = 0 AND σ 1 = 1, CONTRIBUTING A 0 0 * A 1 1 = (X - 1)^2!!
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hdvd : (X - (1 : Polynomial ℂ)) ^ 2 ∣ MC.charpoly := by
      rw [Matrix.charpoly, Matrix.det_apply]
      apply Finset.dvd_sum
      intro σ _
      rw [Units.smul_def, zsmul_eq_mul]
      apply dvd_mul_of_dvd_right
      by_cases hσ0 : σ i0 = i0
      · by_cases hσ1 : σ i1 = i1
        · have hsub : ({i0, i1} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.prod_sdiff hsub]
          apply dvd_mul_of_dvd_right
          rw [Finset.prod_pair hi01, hσ0, hσ1]
          have h00 : MC.charmatrix i0 i0 = X - 1 := by
            simp [Matrix.charmatrix, Matrix.scalar_apply, RingHom.mapMatrix_apply, MC, ofRealM, hMcol0 i0, i0]
          have h11 : MC.charmatrix i1 i1 = X - 1 := by
            simp [Matrix.charmatrix, Matrix.scalar_apply, RingHom.mapMatrix_apply, MC, ofRealM, hMcol1 i1, i0, i1, hi01.symm]
          rw [h00, h11, sq]
        · have hzero : MC.charmatrix (σ i1) i1 = 0 := by
            have hne0 : σ i1 ≠ i0 := fun h => hi01.symm (σ.injective (h.trans hσ0.symm))
            simp [Matrix.charmatrix, Matrix.scalar_apply, RingHom.mapMatrix_apply, MC, ofRealM, hMcol1 (σ i1), i0, i1, hne0, hσ1]
          rw [Finset.prod_eq_zero (f := fun k => MC.charmatrix (σ k) k) (Finset.mem_univ i1) hzero]
          exact dvd_zero _
      · have hzero : MC.charmatrix (σ i0) i0 = 0 := by
          simp [Matrix.charmatrix, Matrix.scalar_apply, RingHom.mapMatrix_apply, MC, ofRealM, hMcol0 (σ i0), i0, hσ0]
        rw [Finset.prod_eq_zero (f := fun k => MC.charmatrix (σ k) k) (Finset.mem_univ i0) hzero]
        exact dvd_zero _
    rw [hchar_eq] at hdvd
    have hcnt2 : 2 ≤ R.count 1 := by
      dsimp only [R]
      rw [Polynomial.count_roots]
      exact (Polynomial.le_rootMultiplicity_iff hmon.ne_zero).mpr (by simpa using hdvd)
    omega
  -- Now deduce V₁ ⊓ V₂ = ⊥ and finrank V₁ = 1!
  have hdisj : Disjoint V₁ V₂ := by
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    by_contra hx0
    rw [LinearMap.mem_ker] at hx1
    obtain ⟨y, hy⟩ := hx2
    have hCx : C *ᵥ x = x := by
      have : C *ᵥ x - x = 0 := by simpa [T, Matrix.sub_mulVec] using hx1
      exact sub_eq_zero.mp this
    have hCy : C *ᵥ y = (1 : ℝ) • x + y := by
      have : C *ᵥ y - y = x := by simpa [T, Matrix.sub_mulVec] using hy
      rw [one_smul]; exact eq_add_of_sub_eq this
    have hli : LinearIndependent ℝ (![x, y] : Fin 2 → Fin n → ℝ) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h01 : c 0 • x + c 1 • y = 0 := by simpa [Fin.sum_univ_two] using hc
      have hc1 : c 1 = 0 := by
        have hT := congrArg T h01
        rw [map_add, map_smul, map_smul, map_zero, hx1, smul_zero, zero_add, hy] at hT
        exact (smul_eq_zero.mp hT).resolve_right hx0
      have hc0 : c 0 = 0 := by
        rw [hc1, zero_smul, add_zero] at h01
        exact (smul_eq_zero.mp h01).resolve_right hx0
      intro k; fin_cases k <;> assumption
    exact hno_2d_one x y 1 0 hli hCx hCy
  have hV1_pos : 0 < Module.finrank ℝ V₁ := by
    have hdet0 : (C - 1).det = 0 := by
      have h1 : ((1 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM C).det = 0 :=
        (charpoly_isRoot_iff_det (ofRealM C) 1).mp hz₀_root
      have h2 : ofRealM (C - 1) = -((1 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM C) := by
        ext a b; by_cases h : a = b <;> simp [ofRealM, h]
      have h3 : ((C - 1).det : ℂ) = 0 := by
        rw [← ofRealM_det, h2, Matrix.det_neg, h1, mul_zero]
      exact Complex.ofReal_eq_zero.mp h3
    obtain ⟨u', hu'ne, hu'0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have : Nontrivial V₁ := ⟨⟨⟨u', hu'0⟩, 0, fun h => hu'ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hV1_le1 : Module.finrank ℝ V₁ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    let b1 := Module.finBasis ℝ V₁
    let v₁ : Fin n → ℝ := (b1 ⟨0, by omega⟩ : Fin n → ℝ)
    let v₂ : Fin n → ℝ := (b1 ⟨1, by omega⟩ : Fin n → ℝ)
    have hli : LinearIndependent ℝ (![v₁, v₂] : Fin 2 → Fin n → ℝ) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : c 0 • b1 ⟨0, by omega⟩ + c 1 • b1 ⟨1, by omega⟩ = 0 := by
        apply Subtype.ext
        simpa [Fin.sum_univ_two, v₁, v₂] using hc
      let g : Fin (Module.finrank ℝ V₁) → ℝ :=
        fun k => if k = ⟨0, by omega⟩ then c 0 else if k = ⟨1, by omega⟩ then c 1 else 0
      have hzero : ∑ k, g k • b1 k = 0 := by
        have hne : (⟨0, by omega⟩ : Fin (Module.finrank ℝ V₁)) ≠ ⟨1, by omega⟩ := by
          simp [Fin.ext_iff]
        rw [← Finset.sum_subset (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset _))]
        · rw [Finset.sum_pair hne]
          simpa [g, hne, hne.symm] using hsum
        · intro k _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          simp [g, hnot.1, hnot.2]
      have hg0 := Fintype.linearIndependent_iff.mp b1.linearIndependent g hzero
      intro k; fin_cases k
      · simpa [g] using hg0 ⟨0, by omega⟩
      · have hne : (⟨1, by omega⟩ : Fin (Module.finrank ℝ V₁)) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
        simpa [g, hne] using hg0 ⟨1, by omega⟩
    have hv₁ : C *ᵥ v₁ = v₁ := by
      have h := LinearMap.mem_ker.mp (b1 ⟨0, by omega⟩).2
      have : C *ᵥ v₁ - v₁ = 0 := by simpa [T, Matrix.sub_mulVec, v₁] using h
      exact sub_eq_zero.mp this
    have hv₂ : C *ᵥ v₂ = (0 : ℝ) • v₁ + v₂ := by
      have h := LinearMap.mem_ker.mp (b1 ⟨1, by omega⟩).2
      have : C *ᵥ v₂ - v₂ = 0 := by simpa [T, Matrix.sub_mulVec, v₂] using h
      rw [zero_smul, zero_add]; exact sub_eq_zero.mp this
    exact hno_2d_one v₁ v₂ 0 0 hli hv₁ hv₂
  have hdimV1 : Module.finrank ℝ V₁ = 1 := by omega
  have hdimV2 : Module.finrank ℝ V₂ = n - 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker T
    rw [Module.finrank_pi, Fintype.card_fin] at h
    change Module.finrank ℝ V₂ + Module.finrank ℝ V₁ = n at h
    omega
  have hcompl : IsCompl V₁ V₂ := by
    refine ⟨hdisj, ?_⟩
    rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hdimV1, hdimV2] at h
    rw [Module.finrank_pi, Fintype.card_fin]
    omega
  -- Build basis b = (bV₁, bV₂)
  let bV₁ := Module.finBasis ℝ V₁
  let bV₂ := Module.finBasis ℝ V₂
  let e1 : Fin 1 ≃ Fin (Module.finrank ℝ V₁) := finCongr hdimV1.symm
  let e2 : Fin (n - 1) ≃ Fin (Module.finrank ℝ V₂) := finCongr hdimV2.symm
  let eFin : Fin 1 ⊕ Fin (n - 1) ≃ Fin n := (finSumFinEquiv).trans (finCongr (by omega))
  let bProd : Module.Basis (Fin 1 ⊕ Fin (n - 1)) ℝ (Fin n → ℝ) :=
    ((bV₁.reindex e1.symm).prod (bV₂.reindex e2.symm)).map (Submodule.prodEquivOfIsCompl V₁ V₂ hcompl)
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := bProd.reindex eFin
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => b j i
  let Qinv : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (b.repr (Pi.single j 1)) i
  have hQQinv : Q * Qinv = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Q, Qinv, Matrix.of_apply, Matrix.one_apply]
    have hsum := congr_fun (b.sum_repr (Pi.single j (1 : ℝ))) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hsum
    rw [← hsum]; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hQdet : Q.det ≠ 0 := by
    intro h0; have h1 := congrArg Matrix.det hQQinv
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1; exact zero_ne_one h1
  have huQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQdet
  have hQe : ∀ j : Fin n, Q *ᵥ Pi.single j 1 = b j := fun j => by ext i; simp [Q, Matrix.mulVec_single]
  have hQinv_b : ∀ x : Fin n → ℝ, Q⁻¹ *ᵥ x = b.repr x := by
    intro x
    have hx := (b.sum_repr x).symm
    conv_lhs => rw [hx]
    rw [Matrix.mulVec_sum]
    ext a
    simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hQk : ∀ k : Fin n, (Q⁻¹ *ᵥ b k) a = if a = k then 1 else 0 := by
      intro k
      rw [← hQe k, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q huQ, Matrix.one_mulVec]
      simp [Pi.single_apply]
    simp [hQk]
  have hM_entry : ∀ i j : Fin n, (Q⁻¹ * C * Q) i j = (b.repr (C *ᵥ b j)) i := by
    intro i j
    have hcol : (Q⁻¹ * C * Q) *ᵥ Pi.single j 1 = b.repr (C *ᵥ b j) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQe j]
      exact hQinv_b (C *ᵥ b j)
    have := congr_fun hcol i; simpa [Matrix.mulVec_single] using this
  have he0 : eFin.symm ⟨0, by omega⟩ = Sum.inl 0 := by
    apply eFin.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [eFin]
  have hb0_mem : b ⟨0, by omega⟩ ∈ V₁ := by
    dsimp only [b, bProd]
    rw [Module.Basis.reindex_apply, he0, Module.Basis.map_apply, Module.Basis.prod_apply]
    simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
    change (((bV₁.reindex e1.symm) 0 : V₁) : Fin n → ℝ) + (0 : V₂) ∈ V₁
    rw [Submodule.coe_zero, add_zero]; exact ((bV₁.reindex e1.symm) 0).2
  have hb_succ_mem : ∀ j : Fin (n - 1), b ⟨j.val + 1, by omega⟩ ∈ V₂ := by
    intro j
    have hej : eFin.symm ⟨j.val + 1, by omega⟩ = Sum.inr j := by
      apply eFin.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
      simp [eFin, finSumFinEquiv]; omega
    dsimp only [b, bProd]
    rw [Module.Basis.reindex_apply, hej, Module.Basis.map_apply, Module.Basis.prod_apply]
    simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
    change (0 : V₁) + (((bV₂.reindex e2.symm) j : V₂) : Fin n → ℝ) ∈ V₂
    rw [Submodule.coe_zero, zero_add]; exact ((bV₂.reindex e2.symm) j).2
  have hcol0 : ∀ i : Fin n, (Q⁻¹ * C * Q) i ⟨0, by omega⟩ = if i = ⟨0, by omega⟩ then 1 else 0 := by
    intro i
    rw [hM_entry i ⟨0, by omega⟩]
    have hCb0 : C *ᵥ b ⟨0, by omega⟩ = b ⟨0, by omega⟩ := by
      have h := LinearMap.mem_ker.mp hb0_mem
      have : C *ᵥ b ⟨0, by omega⟩ - b ⟨0, by omega⟩ = 0 := by simpa [T, Matrix.sub_mulVec] using h
      exact sub_eq_zero.mp this
    rw [hCb0, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : i = ⟨0, by omega⟩ <;> simp [h, eq_comm]
  have hrow0 : ∀ j : Fin n, j ≠ ⟨0, by omega⟩ → (Q⁻¹ * C * Q) ⟨0, by omega⟩ j = 0 := by
    intro j hj
    rw [hM_entry ⟨0, by omega⟩ j]
    have hj_pos : 0 < j.val := by
      by_contra h0; apply hj; apply Fin.ext; simp; omega
    have hbjV2 : b j ∈ V₂ := by
      have : j = ⟨(j.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this]; exact hb_succ_mem ⟨j.val - 1, by omega⟩
    have hCbjV2 : C *ᵥ b j ∈ V₂ := by
      obtain ⟨y, hy⟩ := hbjV2
      refine ⟨C *ᵥ y, ?_⟩
      change (C - 1) *ᵥ (C *ᵥ y) = C *ᵥ b j
      rw [← hy]
      change (C - 1) *ᵥ (C *ᵥ y) = C *ᵥ ((C - 1) *ᵥ y)
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]
    -- Any element of V₂ has 0-th coordinate 0 in basis b!
    have hdecomp : C *ᵥ b j = ∑ k : Fin (n - 1), ((bV₂.reindex e2.symm).repr ⟨C *ᵥ b j, hCbjV2⟩ k) • b ⟨k.val + 1, by omega⟩ := by
      have h1 : C *ᵥ b j = ∑ k : Fin (n - 1),
          ((bV₂.reindex e2.symm).repr ⟨C *ᵥ b j, hCbjV2⟩ k) • (((bV₂.reindex e2.symm) k : V₂) : Fin n → ℝ) := by
        have hsum := congrArg Subtype.val ((bV₂.reindex e2.symm).sum_repr ⟨C *ᵥ b j, hCbjV2⟩).symm
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hsum
      conv_lhs => rw [h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hek : eFin.symm ⟨k.val + 1, by omega⟩ = Sum.inr k := by
        apply eFin.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
        simp [eFin, finSumFinEquiv]; omega
      have hbk : b ⟨k.val + 1, by omega⟩ = (((bV₂.reindex e2.symm) k : V₂) : Fin n → ℝ) := by
        dsimp only [b, bProd]
        rw [Module.Basis.reindex_apply, hek, Module.Basis.map_apply, Module.Basis.prod_apply]
        simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
        change (0 : V₁) + (((bV₂.reindex e2.symm) k : V₂) : Fin n → ℝ) = _
        rw [Submodule.coe_zero, zero_add]
      rw [hbk]
    rw [hdecomp, map_sum]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : (⟨k.val + 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    simp [hne]
  -- Eigenvalues of C₂ are roots of (ofRealM C).charpoly / (X - 1), hence in R' => re = 0 ≤ 0!
  let M := Q⁻¹ * C * Q
  let C₂ : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
    Matrix.of fun i j => M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
  have hchar_factor : (ofRealM M).charpoly = (X - 1) * (ofRealM C₂).charpoly := by
    apply Polynomial.funext
    intro z
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      charpoly_eval_eq_det, charpoly_eval_eq_det]
    -- Expand det(z•1 - ofRealM M) along column 0 (only entry (0,0) = z - 1 is nonzero!)
    let A : Matrix (Fin n) (Fin n) ℂ := z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM M
    let A₂ : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ := z • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ) - ofRealM C₂
    have hcol0A : ∀ i : Fin n, A i ⟨0, by omega⟩ = if i = ⟨0, by omega⟩ then z - 1 else 0 := by
      intro i
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi; simp [A, ofRealM, M, hcol0 ⟨0, by omega⟩]
      · simp [A, ofRealM, M, hcol0 i, hi]
    -- Use Matrix.det_succ_column_zero via finCongr (n = (n - 1) + 1)
    let eS : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
    have hreidx : A.det = (A.submatrix eS eS).det := (Matrix.det_submatrix_equiv_self eS A).symm
    rw [hreidx, Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (0 : Fin ((n - 1) + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply]
      have heS0 : eS 0 = ⟨0, by omega⟩ := Fin.ext (by simp [eS])
      rw [heS0, hcol0A ⟨0, by omega⟩, if_pos rfl]
      congr 1
      apply congrArg Matrix.det
      ext i j
      have hsucc : ∀ k : Fin (n - 1), eS k.succ = ⟨k.val + 1, by omega⟩ := fun k => Fin.ext (by simp [eS])
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hsucc, A, C₂, ofRealM, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.map_apply]
      by_cases hij : i = j
      · subst hij; simp [smul_eq_mul]
      · have hne : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
          intro h; apply hij; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
        simp [hij, hne, smul_eq_mul]
    · intro k _ hk
      have heSk : eS k ≠ ⟨0, by omega⟩ := by
        intro h; apply hk; exact Fin.ext (by have := congrArg Fin.val h; simpa [eS] using this)
      have heS0 : eS 0 = ⟨0, by omega⟩ := Fin.ext (by simp [eS])
      simp [heS0, hcol0A (eS k), heSk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hC2_re : ∀ z : ℂ, (ofRealM C₂).charpoly.IsRoot z → z.re ≤ 0 := by
    intro z hz
    have hcharM : (ofRealM M).charpoly = (ofRealM C).charpoly := by
      have hof : ofRealM M = (ofRealM Q)⁻¹ * ofRealM C * ofRealM Q := by
        dsimp only [M]; rw [ofRealM_mul, ofRealM_mul, ofRealM_inv Q hQdet]
      rw [hof]
      apply Polynomial.funext; intro w
      rw [charpoly_eval_eq_det, charpoly_eval_eq_det]
      have hdetne : (ofRealM Q).det ≠ 0 := by
        rw [ofRealM_det]; exact Complex.ofReal_ne_zero.mpr hQdet
      have huQC : IsUnit (ofRealM Q).det := isUnit_iff_ne_zero.mpr hdetne
      have hmat : w • (1 : Matrix (Fin n) (Fin n) ℂ) - (ofRealM Q)⁻¹ * ofRealM C * ofRealM Q =
          (ofRealM Q)⁻¹ * (w • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM C) * ofRealM Q := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.nonsing_inv_mul (ofRealM Q) huQC]
      rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      field_simp [hdetne]
    have hcharC : (ofRealM C).charpoly = (X - Polynomial.C (1 : ℂ)) * (ofRealM C₂).charpoly := by
      rw [← hcharM, hchar_factor, map_one]
    have hroots : R = (1 : ℂ) ::ₘ (ofRealM C₂).charpoly.roots := by
      dsimp only [R]
      rw [hcharC, Polynomial.roots_mul
        (mul_ne_zero (Polynomial.monic_X_sub_C (1 : ℂ)).ne_zero (Matrix.charpoly_monic _).ne_zero),
        Polynomial.roots_X_sub_C]
      simp
    have hR2 : (ofRealM C₂).charpoly.roots = R' :=
      (Multiset.cons_inj_right (1 : ℂ)).mp (hroots.symm.trans hR_eq)
    have hzR' : z ∈ R' := by
      rw [← hR2]
      exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hz
    linarith [hR'_re0 z hzR']
  refine ⟨Q, hQdet, ?_, hrow0, ?_, hC2_re⟩
  · exact hcol0 ⟨0, by omega⟩
  · intro i hi; rw [hcol0 i, if_neg hi]

/-! ### Step 4c: Right derivative of spectral abscissa at a simple-eigenvalue-1 block matrix -/

private lemma specAbsc_right_deriv_lower {n : ℕ} (hn : 2 ≤ n)
    (M Y : Matrix (Fin n) (Fin n) ℝ)
    (hM00 : M ⟨0, by omega⟩ ⟨0, by omega⟩ = 1)
    (hMrow0 : ∀ j : Fin n, j ≠ ⟨0, by omega⟩ → M ⟨0, by omega⟩ j = 0)
    (hMcol0 : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ → M i ⟨0, by omega⟩ = 0)
    (hd0_ne : (1 - Matrix.of (fun i j : Fin (n - 1) => M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩)).det ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁ > 0, ∀ t : ℝ, 0 < t → t < δ₁ →
      Y ⟨0, by omega⟩ ⟨0, by omega⟩ - ε / 2 ≤ (specAbsc (M + t • Y) - 1) / t := by
  let i0 : Fin n := ⟨0, by omega⟩
  have hM00 : M i0 i0 = 1 := hM00
  have hMrow0 : ∀ j : Fin n, j ≠ i0 → M i0 j = 0 := hMrow0
  have hMcol0 : ∀ i : Fin n, i ≠ i0 → M i i0 = 0 := hMcol0
  let C₂ : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
    Matrix.of fun i j => M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
  let α : ℝ := Y i0 i0
  let M₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.single i0 i0 (1 : ℝ) + (1 - M)
  have hM0_det : M₀.det = (1 - C₂).det := by
    let eS : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
    have hreidx : M₀.det = (M₀.submatrix eS eS).det := (Matrix.det_submatrix_equiv_self eS M₀).symm
    rw [hreidx, Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (0 : Fin ((n - 1) + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply]
      have heS0 : eS 0 = i0 := Fin.ext (by simp [eS, i0])
      have h00M : M₀ i0 i0 = 1 := by simp [M₀, i0, hM00]
      rw [heS0, h00M, one_mul]
      apply congrArg Matrix.det
      ext i j
      have hsucc : ∀ k : Fin (n - 1), eS k.succ = ⟨k.val + 1, by omega⟩ := fun k => Fin.ext (by simp [eS])
      have hne0 : (⟨i.val + 1, by omega⟩ : Fin n) ≠ i0 := by simp [i0, Fin.ext_iff]
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hsucc, M₀, C₂, Matrix.add_apply, Matrix.sub_apply,
        Matrix.single_apply, Matrix.one_apply, Matrix.of_apply, hne0.symm, false_and, ↓reduceIte, zero_add]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
          intro h; apply hij; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
        simp [hij, hne]
    · intro k _ hk
      have heSk : eS k ≠ i0 := by
        intro h; apply hk; exact Fin.ext (by have := congrArg Fin.val h; simpa [eS, i0] using this)
      have heS0 : eS 0 = i0 := Fin.ext (by simp [eS, i0])
      have hzero : M₀ (eS k) i0 = 0 := by
        simp [M₀, heSk, heSk.symm, hMcol0 (eS k) heSk]
      simp [heS0, hzero]
    · intro h; exact absurd (Finset.mem_univ _) h
  change ∃ δ₁ > 0, ∀ t : ℝ, 0 < t → t < δ₁ → α - ε / 2 ≤ (specAbsc (M + t • Y) - 1) / t
  have hlower : ∃ δ₁ > 0, ∀ t : ℝ, 0 < t → t < δ₁ →
      α - ε / 2 ≤ (specAbsc (M + t • Y) - 1) / t := by
    -- Helper: det ((1 + t*s)•1 - (M + t•Y)) = t * ((s - α) * f₁ s t + t * f₂ s t)
    let A : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ := fun s t => (1 + t * s) • (1 : Matrix (Fin n) (Fin n) ℝ) - (M + t • Y)
    let f₁ : ℝ → ℝ → ℝ := fun s t =>
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i0 = i0),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k ∈ Finset.univ.erase i0, A s t (σ k) k
    let f₂ : ℝ → ℝ → ℝ := fun s t =>
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i0 ≠ i0),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((-Y (σ i0) i0) * (-Y i0 (σ.symm i0)) *
          ∏ k ∈ (Finset.univ.erase i0).erase (σ.symm i0), A s t (σ k) k)
    have hdet_factor : ∀ s t : ℝ, (A s t).det = t * ((s - α) * f₁ s t + t * f₂ s t) := by
      intro s t
      rw [Matrix.det_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm (Fin n) => σ i0 = i0)]
      have hpart1 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i0 = i0),
          Equiv.Perm.sign σ • ∏ k : Fin n, A s t (σ k) k = t * ((s - α) * f₁ s t) := by
        dsimp only [f₁]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ hσ => ?_
        have hσ0 : σ i0 = i0 := (Finset.mem_filter.mp hσ).2
        rw [← Finset.mul_prod_erase Finset.univ (fun k => A s t (σ k) k) (Finset.mem_univ i0), hσ0]
        have hA00 : A s t i0 i0 = t * (s - α) := by
          simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
            ↓reduceIte, smul_eq_mul, mul_one, hM00, α]
          ring
        rw [hA00, Units.smul_def, zsmul_eq_mul]
        ring
      have hpart2 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ¬ σ i0 = i0),
          Equiv.Perm.sign σ • ∏ k : Fin n, A s t (σ k) k = t * (t * f₂ s t) := by
        dsimp only [f₂]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ hσ => ?_
        have hσ0 : σ i0 ≠ i0 := (Finset.mem_filter.mp hσ).2
        have hsymm_ne : σ.symm i0 ≠ i0 := fun h => hσ0 (by
          calc σ i0 = σ (σ.symm i0) := congrArg σ h.symm
            _ = i0 := Equiv.apply_symm_apply σ i0)
        have hmem_symm : σ.symm i0 ∈ Finset.univ.erase i0 :=
          Finset.mem_erase.mpr ⟨hsymm_ne, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase Finset.univ (fun k => A s t (σ k) k) (Finset.mem_univ i0)]
        rw [← Finset.mul_prod_erase (Finset.univ.erase i0) (fun k => A s t (σ k) k) hmem_symm]
        rw [Equiv.apply_symm_apply]
        have hAi0 : A s t (σ i0) i0 = t * (-Y (σ i0) i0) := by
          simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
            hσ0, ↓reduceIte, smul_eq_mul, mul_zero, hMcol0 (σ i0) hσ0, zero_add]
          ring
        have hA0j : A s t i0 (σ.symm i0) = t * (-Y i0 (σ.symm i0)) := by
          simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
            hsymm_ne.symm, ↓reduceIte, smul_eq_mul, mul_zero, hMrow0 (σ.symm i0) hsymm_ne, zero_add]
          ring
        rw [hAi0, hA0j, Units.smul_def, zsmul_eq_mul]
        ring
      rw [hpart1, hpart2]; ring
    have hf1_0 : ∀ s : ℝ, f₁ s 0 = (1 - C₂).det := by
      intro s
      rw [← hM0_det, Matrix.det_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm (Fin n) => σ i0 = i0)]
      have hzero2 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ¬ σ i0 = i0),
          Equiv.Perm.sign σ • ∏ k : Fin n, M₀ (σ k) k = 0 := by
        refine Finset.sum_eq_zero fun σ hσ => ?_
        have hσ0 : σ i0 ≠ i0 := (Finset.mem_filter.mp hσ).2
        have hM0_zero : M₀ (σ i0) i0 = 0 := by
          simp [M₀, hσ0, hσ0.symm, hMcol0 (σ i0) hσ0]
        rw [Finset.prod_eq_zero (f := fun k => M₀ (σ k) k) (Finset.mem_univ i0) hM0_zero, smul_zero]
      rw [hzero2, add_zero]
      dsimp only [f₁]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hσ0 : σ i0 = i0 := (Finset.mem_filter.mp hσ).2
      rw [← Finset.mul_prod_erase Finset.univ (fun k => M₀ (σ k) k) (Finset.mem_univ i0), hσ0]
      have hM0_00 : M₀ i0 i0 = 1 := by simp [M₀, hM00]
      rw [hM0_00, one_mul, Units.smul_def, zsmul_eq_mul]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkne : k ≠ i0 := (Finset.mem_erase.mp hk).1
      have hσkne : σ k ≠ i0 := fun h => hkne (σ.injective (h.trans hσ0.symm))
      simp [A, M₀, hσkne.symm]
    have hcontA : ∀ (s : ℝ) (a b : Fin n), Continuous (fun t : ℝ => A s t a b) := by
      intro s a b
      simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      fun_prop
    have hcont_g : ∀ s : ℝ, Continuous (fun t : ℝ => (s - α) * f₁ s t + t * f₂ s t) := by
      intro s
      have hc1 : Continuous (f₁ s) :=
        continuous_finsetSum _ fun σ _ =>
          (continuous_finsetProd _ fun k _ => hcontA s (σ k) k).const_mul _
      have hc2 : Continuous (f₂ s) :=
        continuous_finsetSum _ fun σ _ =>
          ((continuous_finsetProd _ fun k _ => hcontA s (σ k) k).const_mul _).const_mul _
      fun_prop
    let s₁ : ℝ := α - ε / 2
    let s₂ : ℝ := α + ε / 2
    let d₀ : ℝ := (1 - C₂).det
    have hd0_abs : 0 < |d₀| := abs_pos.mpr hd0_ne
    have h1_lim : Tendsto (fun t : ℝ => (s₁ - α) * f₁ s₁ t + t * f₂ s₁ t) (nhds 0) (nhds (-(ε / 2) * d₀)) := by
      have h := ((hcont_g s₁).continuousAt (x := (0 : ℝ))).tendsto
      simpa [s₁, hf1_0 s₁, d₀] using h
    have h2_lim : Tendsto (fun t : ℝ => (s₂ - α) * f₁ s₂ t + t * f₂ s₂ t) (nhds 0) (nhds ((ε / 2) * d₀)) := by
      have h := ((hcont_g s₂).continuousAt (x := (0 : ℝ))).tendsto
      simpa [s₂, hf1_0 s₂, d₀] using h
    have hgap : 0 < (ε / 4) * |d₀| := mul_pos (by linarith) hd0_abs
    rw [Metric.tendsto_nhds_nhds] at h1_lim h2_lim
    obtain ⟨δa, hδa, ha⟩ := h1_lim ((ε / 4) * |d₀|) hgap
    obtain ⟨δb, hδb, hb⟩ := h2_lim ((ε / 4) * |d₀|) hgap
    refine ⟨min δa δb, lt_min hδa hδb, fun t ht0 htlt => ?_⟩
    have hta : dist t 0 < δa := by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact lt_of_lt_of_le htlt (min_le_left _ _)
    have htb : dist t 0 < δb := by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact lt_of_lt_of_le htlt (min_le_right _ _)
    have hda := ha hta
    have hdb := hb htb
    rw [Real.dist_eq] at hda hdb
    -- Signs of det(A s₁ t) and det(A s₂ t) are opposite!
    let p : ℝ → ℝ := fun x => (x • (1 : Matrix (Fin n) (Fin n) ℝ) - (M + t • Y)).det
    have hp_cont : Continuous p := by
      have hpeq : p = fun x => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin n, (x • (1 : Matrix (Fin n) (Fin n) ℝ) - (M + t • Y)) (σ k) k := by
        ext x; dsimp only [p]; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def, zsmul_eq_mul]
      rw [hpeq]
      refine continuous_finsetSum _ fun σ _ => Continuous.const_mul ?_ _
      refine continuous_finsetProd _ fun k _ => ?_
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
    have hxle : 1 + t * s₁ ≤ 1 + t * s₂ := by dsimp only [s₁, s₂]; nlinarith
    have hp1 : p (1 + t * s₁) = t * ((s₁ - α) * f₁ s₁ t + t * f₂ s₁ t) := hdet_factor s₁ t
    have hp2 : p (1 + t * s₂) = t * ((s₂ - α) * f₁ s₂ t + t * f₂ s₂ t) := hdet_factor s₂ t
    have hroot_exists : ∃ x ∈ Set.Icc (1 + t * s₁) (1 + t * s₂), p x = 0 := by
      by_cases hdpos : 0 < d₀
      · have habs : |d₀| = d₀ := abs_of_pos hdpos
        rw [habs] at hda hdb
        have hneg1 : (s₁ - α) * f₁ s₁ t + t * f₂ s₁ t < 0 := by nlinarith [(abs_lt.mp hda).2]
        have hpos2 : 0 < (s₂ - α) * f₁ s₂ t + t * f₂ s₂ t := by nlinarith [(abs_lt.mp hdb).1]
        have hp1_lt : p (1 + t * s₁) < 0 := by rw [hp1]; exact mul_neg_of_pos_of_neg ht0 hneg1
        have hp2_gt : 0 < p (1 + t * s₂) := by rw [hp2]; exact mul_pos ht0 hpos2
        exact intermediate_value_Icc hxle hp_cont.continuousOn ⟨le_of_lt hp1_lt, le_of_lt hp2_gt⟩
      · have hdneg : d₀ < 0 := lt_of_le_of_ne (not_lt.mp hdpos) hd0_ne
        have habs : |d₀| = -d₀ := abs_of_neg hdneg
        rw [habs] at hda hdb
        have hpos1 : 0 < (s₁ - α) * f₁ s₁ t + t * f₂ s₁ t := by nlinarith [(abs_lt.mp hda).1]
        have hneg2 : (s₂ - α) * f₁ s₂ t + t * f₂ s₂ t < 0 := by nlinarith [(abs_lt.mp hdb).2]
        have hp1_gt : 0 < p (1 + t * s₁) := by rw [hp1]; exact mul_pos ht0 hpos1
        have hp2_lt : p (1 + t * s₂) < 0 := by rw [hp2]; exact mul_neg_of_pos_of_neg ht0 hneg2
        exact intermediate_value_Icc' hxle hp_cont.continuousOn ⟨le_of_lt hp2_lt, le_of_lt hp1_gt⟩
    obtain ⟨x, hxmem, hpx⟩ := hroot_exists
    change (x • (1 : Matrix (Fin n) (Fin n) ℝ) - (M + t • Y)).det = 0 at hpx
    have hrootC : (ofRealM (M + t • Y)).charpoly.IsRoot (x : ℂ) := by
      rw [charpoly_isRoot_iff_det]
      have hof : (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (M + t • Y) =
          ofRealM (x • (1 : Matrix (Fin n) (Fin n) ℝ) - (M + t • Y)) := by
        ext a b; by_cases h : a = b <;> simp [ofRealM, h]
      rw [hof, ofRealM_det, hpx, Complex.ofReal_zero]
    have hspec_ge : x ≤ specAbsc (M + t • Y) := by
      have h := (specAbsc_eq_max_re (by omega) (M + t • Y)).1 (x : ℂ) hrootC
      simpa using h
    have hxge : 1 + t * (α - ε / 2) ≤ x := hxmem.1
    rw [le_div_iff₀ ht0]
    linarith
  exact hlower

private lemma specAbsc_right_deriv_upper {n : ℕ} (hn : 2 ≤ n)
    (M Y : Matrix (Fin n) (Fin n) ℝ)
    (hM00 : M ⟨0, by omega⟩ ⟨0, by omega⟩ = 1)
    (hMrow0 : ∀ j : Fin n, j ≠ ⟨0, by omega⟩ → M ⟨0, by omega⟩ j = 0)
    (hMcol0 : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ → M i ⟨0, by omega⟩ = 0)
    (hC2_det_ne : ∀ z : ℂ, 0 < z.re →
      (z • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ) -
        ofRealM (Matrix.of fun i j : Fin (n - 1) => M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩)).det ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₂ > 0, ∀ t : ℝ, 0 < t → t < δ₂ →
      (specAbsc (M + t • Y) - 1) / t ≤ Y ⟨0, by omega⟩ ⟨0, by omega⟩ + ε / 2 := by
  let i0 : Fin n := ⟨0, by omega⟩
  have hM00 : M i0 i0 = 1 := hM00
  have hMrow0 : ∀ j : Fin n, j ≠ i0 → M i0 j = 0 := hMrow0
  have hMcol0 : ∀ i : Fin n, i ≠ i0 → M i i0 = 0 := hMcol0
  let C₂ : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
    Matrix.of fun i j => M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
  let α : ℝ := Y i0 i0
  change ∃ δ₂ > 0, ∀ t : ℝ, 0 < t → t < δ₂ → (specAbsc (M + t • Y) - 1) / t ≤ α + ε / 2
  have hupper : ∃ δ₂ > 0, ∀ t : ℝ, 0 < t → t < δ₂ →
      (specAbsc (M + t • Y) - 1) / t ≤ α + ε / 2 := by
    let R₀ : ℝ := ∑ a : Fin n, ∑ b : Fin n, (|M a b| + |Y a b|)
    let L : ℝ := ∑ a : Fin n, ∑ b : Fin n, |Y a b|
    have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
    -- Compact set K_half = {z : ℂ | 1/2 ≤ z.re ∧ ‖z‖ ≤ R₀}
    let K_half : Set ℂ := {z : ℂ | (1 : ℝ) / 2 ≤ z.re ∧ ‖z‖ ≤ R₀}
    have hK_compact : IsCompact K_half := by
      refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
      · refine IsClosed.inter ?_ ?_
        · exact isClosed_le continuous_const Complex.continuous_re
        · exact isClosed_le continuous_norm continuous_const
      · rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
        exact ⟨R₀, fun z hz => by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2⟩
    -- Continuous resolvent norm bound on K_half
    let resNorm : ℂ → ℝ := fun z =>
      ∑ a : Fin (n - 1), ∑ b : Fin (n - 1),
        ‖((z • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ) - ofRealM C₂)⁻¹) a b‖
    have hres_cont : ContinuousOn resNorm K_half := by
      have hdet_cont : Continuous (fun z : ℂ => (z • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ) - ofRealM C₂).det) := by
        have h : (fun z : ℂ => (z • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ) - ofRealM C₂).det) =
            fun z => (ofRealM C₂).charpoly.eval z := by ext z; exact (charpoly_eval_eq_det _ z).symm
        rw [h]; exact Polynomial.continuous _
      have hadj_cont : ∀ a b : Fin (n - 1), Continuous (fun z : ℂ =>
          ((z • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ) - ofRealM C₂).adjugate) a b) := by
        intro a b
        have h : (fun z : ℂ => ((z • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ) - ofRealM C₂).adjugate) a b) =
            fun z => ∑ σ : Equiv.Perm (Fin (n - 1)), Equiv.Perm.sign σ •
              ∏ k : Fin (n - 1), ((z • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ) - ofRealM C₂).updateRow b (Pi.single a 1)) (σ k) k := by
          ext z; rw [Matrix.adjugate_apply, Matrix.det_apply]
        rw [h]
        refine continuous_finsetSum _ fun σ _ => Continuous.const_smul ?_ _
        refine continuous_finsetProd _ fun k _ => ?_
        by_cases hrow : σ k = b
        · simp [Matrix.updateRow_apply, hrow]; exact continuous_const
        · simp only [Matrix.updateRow_apply, hrow, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          fun_prop
      refine continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ => ?_
      have heq : Set.EqOn
          (fun z : ℂ => ‖((z • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ) - ofRealM C₂)⁻¹) a b‖)
          (fun z : ℂ => ‖((z • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ) - ofRealM C₂).det)⁻¹ *
            ((z • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ) - ofRealM C₂).adjugate) a b‖) K_half := by
        intro z _
        dsimp only
        rw [Matrix.inv_def, Ring.inverse_eq_inv]
        simp
      refine ContinuousOn.congr ?_ heq
      refine ContinuousOn.norm ?_
      refine ContinuousOn.mul ?_ (hadj_cont a b).continuousOn
      refine ContinuousOn.inv₀ hdet_cont.continuousOn fun z hz => ?_
      exact hC2_det_ne z (by linarith [hz.1])
    obtain ⟨B₀, hB₀⟩ := hK_compact.exists_bound_of_continuousOn hres_cont
    let B : ℝ := max B₀ 0
    have hB_nonneg : 0 ≤ B := le_max_right _ _
    have hB_bound : ∀ z ∈ K_half, resNorm z ≤ B := fun z hz =>
      le_trans (le_trans (le_abs_self _) (hB₀ z hz)) (le_max_left _ _)
    have hpos1 : 0 < 2 * B * L + 1 := by nlinarith [hB_nonneg, hL_nonneg]
    have hpos2 : 0 < 4 * B * L ^ 2 + 1 := by nlinarith [hB_nonneg, sq_nonneg L]
    have hpos3 : 0 < 2 * (|α| + ε / 2 + 1) := by linarith [abs_nonneg α, hε]
    -- Pick δ₂ > 0 satisfying all 4 smallness conditions
    let δ₂ : ℝ := min (1 : ℝ) (min (1 / (2 * B * L + 1)) (min (ε / (4 * B * L ^ 2 + 1)) (1 / (2 * (|α| + ε / 2 + 1)))))
    have hδ₂_pos : 0 < δ₂ :=
      lt_min zero_lt_one (lt_min (div_pos zero_lt_one hpos1) (lt_min (div_pos hε hpos2) (div_pos zero_lt_one hpos3)))
    refine ⟨δ₂, hδ₂_pos, fun t ht0 htlt => ?_⟩
    have ht1 : t ≤ 1 := le_of_lt (lt_of_lt_of_le htlt (min_le_left _ _))
    have htBL : t * B * L ≤ 1 / 2 := by
      have h1 : t < 1 / (2 * B * L + 1) :=
        lt_of_lt_of_le htlt (le_trans (min_le_right _ _) (min_le_left _ _))
      have h2 : t * (2 * B * L + 1) < 1 := (lt_div_iff₀ hpos1).mp h1
      nlinarith
    have htBL2 : 2 * B * L ^ 2 * t ≤ ε / 2 := by
      have h1 : t < ε / (4 * B * L ^ 2 + 1) :=
        lt_of_lt_of_le htlt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have h2 : t * (4 * B * L ^ 2 + 1) < ε := (lt_div_iff₀ hpos2).mp h1
      nlinarith
    have ht_half : (1 : ℝ) / 2 ≤ 1 + t * (α + ε / 2) := by
      have h1 : t < 1 / (2 * (|α| + ε / 2 + 1)) :=
        lt_of_lt_of_le htlt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      have h2 : t * (2 * (|α| + ε / 2 + 1)) < 1 := (lt_div_iff₀ hpos3).mp h1
      have h3 : -|α| ≤ α := neg_abs_le α
      nlinarith
    obtain ⟨z, hz_root, hzr⟩ := (specAbsc_eq_max_re (by omega) (M + t • Y)).2
    rw [← hzr, div_le_iff₀ ht0]
    by_cases hz_half : (1 : ℝ) / 2 ≤ z.re
    · -- Get nonzero eigenvector v for (M + t • Y, z)
      obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ((charpoly_isRoot_iff_det _ z).mp hz_root)
      have heig : ofRealM (M + t • Y) *ᵥ v = z • v := by
        have h : z • v - ofRealM (M + t • Y) *ᵥ v = 0 := by
          simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hv0
        exact (sub_eq_zero.mp h).symm
      -- Show ‖z‖ ≤ R₀
      have hz_norm : ‖z‖ ≤ R₀ := by
        have hne_u : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i0, Finset.mem_univ _⟩
        obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) hne_u
        have hvk_pos : 0 < ‖v k‖ := by
          by_contra hle; push Not at hle
          apply hvne; ext i
          have h0 : ‖v i‖ ≤ 0 := le_trans (hkmax i (Finset.mem_univ i)) hle
          exact norm_le_zero_iff.mp h0
        have hrow := congr_fun heig k
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
        have hnorm : ‖z‖ * ‖v k‖ ≤ R₀ * ‖v k‖ := by
          calc ‖z‖ * ‖v k‖ = ‖z * v k‖ := (norm_mul _ _).symm
            _ = ‖∑ j : Fin n, ofRealM (M + t • Y) k j * v j‖ := by rw [← hrow]
            _ ≤ ∑ j : Fin n, ‖ofRealM (M + t • Y) k j * v j‖ := norm_sum_le _ _
            _ ≤ ∑ j : Fin n, (|M k j| + |Y k j|) * ‖v k‖ := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [norm_mul]
                have hent : ‖ofRealM (M + t • Y) k j‖ ≤ |M k j| + |Y k j| := by
                  simp only [ofRealM, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
                    smul_eq_mul, Complex.norm_real, Real.norm_eq_abs]
                  calc |M k j + t * Y k j| ≤ |M k j| + |t * Y k j| := abs_add_le _ _
                    _ = |M k j| + t * |Y k j| := by rw [abs_mul, abs_of_pos ht0]
                    _ ≤ |M k j| + 1 * |Y k j| := by nlinarith [abs_nonneg (Y k j)]
                    _ = |M k j| + |Y k j| := by ring
                exact mul_le_mul hent (hkmax j (Finset.mem_univ j)) (norm_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
            _ = (∑ j : Fin n, (|M k j| + |Y k j|)) * ‖v k‖ := (Finset.sum_mul _ _ _).symm
            _ ≤ R₀ * ‖v k‖ := by
                apply mul_le_mul_of_nonneg_right _ (le_of_lt hvk_pos)
                exact Finset.single_le_sum (f := fun a => ∑ j : Fin n, (|M a j| + |Y a j|))
                  (fun a _ => Finset.sum_nonneg fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)
        exact le_of_mul_le_mul_right hnorm hvk_pos
      have hzK : z ∈ K_half := ⟨hz_half, hz_norm⟩
      -- Decompose v = (v₀, w)
      let v₀ : ℂ := v i0
      let w : Fin (n - 1) → ℂ := fun i => v ⟨i.val + 1, by omega⟩
      let W : ℝ := ∑ i : Fin (n - 1), ‖w i‖
      have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun i _ => norm_nonneg _
      let u : Fin (n - 1) → ℂ := fun i =>
        (Y ⟨i.val + 1, by omega⟩ i0 : ℂ) * v₀ +
        ∑ j : Fin (n - 1), (Y ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ : ℂ) * w j
      -- Block equation (2): (z•1 - ofRealM C₂) *ᵥ w = t • u
      have hblock2 : (z • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ) - ofRealM C₂) *ᵥ w = (t : ℂ) • u := by
        ext i
        have hi_ne : (⟨i.val + 1, by omega⟩ : Fin n) ≠ i0 := by simp [i0, Fin.ext_iff]
        have hrow := congr_fun heig ⟨i.val + 1, by omega⟩
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ofRealM, Matrix.map_apply,
          Matrix.add_apply] at hrow ⊢
        -- Split Fin n sum into i0 and Fin (n - 1)
        let eS : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
        have hsplit : ∀ f : Fin n → ℂ, ∑ j : Fin n, f j = f i0 + ∑ j : Fin (n - 1), f ⟨j.val + 1, by omega⟩ := by
          intro f
          rw [← Equiv.sum_comp eS, Fin.sum_univ_succ]
          have h0 : eS 0 = i0 := Fin.ext (by simp [eS, i0])
          rw [h0]
          exact congrArg (f i0 + ·) (Finset.sum_congr rfl fun j _ => congrArg f (Fin.ext (by simp [eS])))
        rw [hsplit] at hrow
        simp only [hMcol0 ⟨i.val + 1, by omega⟩ hi_ne, zero_add] at hrow
        have hC2_sum : ∑ j : Fin (n - 1), ((if i = j then z else 0) - (C₂ i j : ℂ)) * w j =
            z * w i - ∑ j : Fin (n - 1), (M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ : ℂ) * w j := by
          simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte, C₂, Matrix.of_apply]
        have hrow' : z * w i - ∑ j : Fin (n - 1), (M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ : ℂ) * w j =
            (t : ℂ) * u i := by
          have h1 : ∑ j : Fin (n - 1), ((M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ +
              t * Y ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ : ℝ) : ℂ) * v ⟨j.val + 1, by omega⟩ =
              (∑ j : Fin (n - 1), (M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ : ℂ) * w j) +
              (t : ℂ) * ∑ j : Fin (n - 1), (Y ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ : ℂ) * w j := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            push_cast; dsimp only [w]; ring
          rw [h1] at hrow
          dsimp only [u, v₀, w] at hrow ⊢
          push_cast at hrow
          linear_combination -hrow
        simpa [Matrix.mulVec, dotProduct] using hC2_sum.trans hrow'
      -- Solve for w using inverse of (z•1 - ofRealM C₂)
      let A₂ := z • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ) - ofRealM C₂
      have huA₂ : IsUnit A₂.det := isUnit_iff_ne_zero.mpr (hC2_det_ne z (by linarith))
      have hw_eq : w = (t : ℂ) • (A₂⁻¹ *ᵥ u) := by
        have h := congrArg (A₂⁻¹ *ᵥ ·) hblock2
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A₂ huA₂, Matrix.one_mulVec,
          Matrix.mulVec_smul] at h
        exact h
      -- Bound ‖u i‖ ≤ L * (‖v₀‖ + W)
      have hu_bound : ∀ i : Fin (n - 1), ‖u i‖ ≤ L * (‖v₀‖ + W) := by
        intro i
        have hrow_le_L : ∀ a b : Fin n, |Y a b| ≤ L := fun a b => by
          have h1 : |Y a b| ≤ ∑ j : Fin n, |Y a j| :=
            Finset.single_le_sum (f := fun j => |Y a j|) (fun j _ => abs_nonneg _) (Finset.mem_univ b)
          have h2 : ∑ j : Fin n, |Y a j| ≤ L :=
            Finset.single_le_sum (f := fun r => ∑ j : Fin n, |Y r j|)
              (fun r _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ a)
          exact le_trans h1 h2
        dsimp only [u]
        calc ‖(Y ⟨i.val + 1, by omega⟩ i0 : ℂ) * v₀ +
              ∑ j : Fin (n - 1), (Y ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ : ℂ) * w j‖
            ≤ ‖(Y ⟨i.val + 1, by omega⟩ i0 : ℂ) * v₀‖ +
              ‖∑ j : Fin (n - 1), (Y ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ : ℂ) * w j‖ := norm_add_le _ _
          _ ≤ |Y ⟨i.val + 1, by omega⟩ i0| * ‖v₀‖ +
              ∑ j : Fin (n - 1), |Y ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩| * ‖w j‖ := by
              apply add_le_add
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              · refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ L * ‖v₀‖ + ∑ j : Fin (n - 1), L * ‖w j‖ := by
              apply add_le_add
              · exact mul_le_mul_of_nonneg_right (hrow_le_L _ _) (norm_nonneg _)
              · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hrow_le_L _ _) (norm_nonneg _)
          _ = L * (‖v₀‖ + W) := by rw [← Finset.mul_sum]; ring
      -- Bound W ≤ t * B * L * (‖v₀‖ + W) => W ≤ 2 * t * B * L * ‖v₀‖
      have hW_le : W ≤ t * B * L * (‖v₀‖ + W) := by
        calc W = ∑ i : Fin (n - 1), ‖((t : ℂ) • (A₂⁻¹ *ᵥ u)) i‖ := by rw [← hw_eq]
          _ = t * ∑ i : Fin (n - 1), ‖∑ j : Fin (n - 1), A₂⁻¹ i j * u j‖ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (le_of_lt ht0), Matrix.mulVec, dotProduct]
          _ ≤ t * ∑ i : Fin (n - 1), ∑ j : Fin (n - 1), ‖A₂⁻¹ i j‖ * (L * (‖v₀‖ + W)) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt ht0)
              refine Finset.sum_le_sum fun i _ => le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hu_bound j) (norm_nonneg _)
          _ = t * (resNorm z) * (L * (‖v₀‖ + W)) := by
              dsimp only [resNorm, A₂]
              simp_rw [← Finset.sum_mul]
              ring
          _ ≤ t * B * (L * (‖v₀‖ + W)) := by
              apply mul_le_mul_of_nonneg_right _ (mul_nonneg hL_nonneg (add_nonneg (norm_nonneg _) hW_nonneg))
              exact mul_le_mul_of_nonneg_left (hB_bound z hzK) (le_of_lt ht0)
          _ = t * B * L * (‖v₀‖ + W) := by ring
      have hW_v0 : W ≤ 2 * t * B * L * ‖v₀‖ := by
        have h1 : t * B * L * W ≤ (1 / 2) * W := mul_le_mul_of_nonneg_right htBL hW_nonneg
        have h2 : t * B * L * (‖v₀‖ + W) = t * B * L * ‖v₀‖ + t * B * L * W := mul_add _ _ _
        linarith
      have hv0_pos : 0 < ‖v₀‖ := by
        by_contra hle; push Not at hle
        have hv0_0 : v₀ = 0 := norm_le_zero_iff.mp hle
        have hW0 : W ≤ 0 := by rw [hv0_0, norm_zero, mul_zero] at hW_v0; exact hW_v0
        apply hvne; ext k
        by_cases hk0 : k = i0
        · rw [hk0]; exact hv0_0
        · have hkpos : 0 < k.val := by by_contra h0; apply hk0; apply Fin.ext; simp [i0]; omega
          let k' : Fin (n - 1) := ⟨k.val - 1, by omega⟩
          have hk_eq : k = ⟨k'.val + 1, by omega⟩ := Fin.ext (by dsimp [k']; omega)
          have hnorm0 : ‖w k'‖ ≤ W :=
            Finset.single_le_sum (f := fun j => ‖w j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ k')
          have hwk0 : w k' = 0 := norm_le_zero_iff.mp (le_trans hnorm0 hW0)
          rw [hk_eq]; exact hwk0
      -- Block equation (1): (z - 1 - t * α) * v₀ = t * ∑ j, Y i0 (j+1) * w j
      have hblock1 : (z - 1 - (t : ℂ) * (α : ℂ)) * v₀ =
          (t : ℂ) * ∑ j : Fin (n - 1), (Y i0 ⟨j.val + 1, by omega⟩ : ℂ) * w j := by
        have hrow := congr_fun heig i0
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ofRealM,
          Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply] at hrow
        let eS : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
        have hsplit : ∀ f : Fin n → ℂ, ∑ j : Fin n, f j = f i0 + ∑ j : Fin (n - 1), f ⟨j.val + 1, by omega⟩ := by
          intro f
          rw [← Equiv.sum_comp eS, Fin.sum_univ_succ]
          have h0 : eS 0 = i0 := Fin.ext (by simp [eS, i0])
          rw [h0]
          exact congrArg (f i0 + ·) (Finset.sum_congr rfl fun j _ => congrArg f (Fin.ext (by simp [eS])))
        rw [hsplit] at hrow
        have hrest : ∑ j : Fin (n - 1), ((M i0 ⟨j.val + 1, by omega⟩ + t * Y i0 ⟨j.val + 1, by omega⟩ : ℝ) : ℂ) *
            v ⟨j.val + 1, by omega⟩ =
            (t : ℂ) * ∑ j : Fin (n - 1), (Y i0 ⟨j.val + 1, by omega⟩ : ℂ) * w j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hne : (⟨j.val + 1, by omega⟩ : Fin n) ≠ i0 := by simp [i0, Fin.ext_iff]
          rw [hMrow0 _ hne, zero_add]
          push_cast; dsimp only [w]; ring
        rw [hrest, hM00] at hrow
        dsimp only [v₀, α] at hrow ⊢
        push_cast at hrow
        linear_combination -hrow
      -- Take norms and divide by ‖v₀‖ > 0
      have hnorm_diff : ‖z - 1 - (t : ℂ) * (α : ℂ)‖ * ‖v₀‖ ≤ 2 * B * L ^ 2 * t ^ 2 * ‖v₀‖ := by
        have hrow_le_L : ∀ j : Fin (n - 1), |Y i0 ⟨j.val + 1, by omega⟩| ≤ L := fun j => by
          have h1 : |Y i0 ⟨j.val + 1, by omega⟩| ≤ ∑ b : Fin n, |Y i0 b| :=
            Finset.single_le_sum (f := fun b => |Y i0 b|) (fun b _ => abs_nonneg _) (Finset.mem_univ _)
          have h2 : ∑ b : Fin n, |Y i0 b| ≤ L :=
            Finset.single_le_sum (f := fun a => ∑ b : Fin n, |Y a b|)
              (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ i0)
          exact le_trans h1 h2
        calc ‖z - 1 - (t : ℂ) * (α : ℂ)‖ * ‖v₀‖
            = ‖(z - 1 - (t : ℂ) * (α : ℂ)) * v₀‖ := (norm_mul _ _).symm
          _ = ‖(t : ℂ) * ∑ j : Fin (n - 1), (Y i0 ⟨j.val + 1, by omega⟩ : ℂ) * w j‖ := by rw [hblock1]
          _ = t * ‖∑ j : Fin (n - 1), (Y i0 ⟨j.val + 1, by omega⟩ : ℂ) * w j‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
          _ ≤ t * ∑ j : Fin (n - 1), |Y i0 ⟨j.val + 1, by omega⟩| * ‖w j‖ := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt ht0)
              refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ t * ∑ j : Fin (n - 1), L * ‖w j‖ := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt ht0)
              exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hrow_le_L j) (norm_nonneg _)
          _ = t * L * W := by rw [← Finset.mul_sum]; ring
          _ ≤ t * L * (2 * t * B * L * ‖v₀‖) :=
              mul_le_mul_of_nonneg_left hW_v0 (mul_nonneg (le_of_lt ht0) hL_nonneg)
          _ = 2 * B * L ^ 2 * t ^ 2 * ‖v₀‖ := by ring
      have hdiff_le : ‖z - 1 - (t : ℂ) * (α : ℂ)‖ ≤ 2 * B * L ^ 2 * t ^ 2 :=
        le_of_mul_le_mul_right hnorm_diff hv0_pos
      have hre_diff : z.re - 1 - t * α ≤ 2 * B * L ^ 2 * t ^ 2 := by
        have h := Complex.re_le_norm (z - 1 - (t : ℂ) * (α : ℂ))
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero] at h
        exact le_trans h hdiff_le
      have hsq : 2 * B * L ^ 2 * t ^ 2 ≤ (ε / 2) * t := by
        calc 2 * B * L ^ 2 * t ^ 2 = (2 * B * L ^ 2 * t) * t := by ring
          _ ≤ (ε / 2) * t := mul_le_mul_of_nonneg_right htBL2 (le_of_lt ht0)
      linarith
    · -- z.re < 1/2 ≤ 1 + t * (α + ε / 2)
      linarith
  exact hupper

private lemma specAbsc_right_deriv_block {n : ℕ} (hn : 2 ≤ n)
    (C X Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.det ≠ 0)
    (h00 : (Q⁻¹ * C * Q) ⟨0, by omega⟩ ⟨0, by omega⟩ = 1)
    (hrow0 : ∀ j : Fin n, j ≠ ⟨0, by omega⟩ → (Q⁻¹ * C * Q) ⟨0, by omega⟩ j = 0)
    (hcol0 : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ → (Q⁻¹ * C * Q) i ⟨0, by omega⟩ = 0)
    (hC2_re : ∀ z : ℂ,
      (ofRealM (Matrix.of fun i j : Fin (n - 1) =>
        (Q⁻¹ * C * Q) ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩)).charpoly.IsRoot z → z.re ≤ 0) :
    Tendsto (fun t : ℝ => (specAbsc (C + t • X) - 1) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((Q * Matrix.single (⟨0, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin n) (1 : ℝ) * Q⁻¹ * X).trace)) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let M : Matrix (Fin n) (Fin n) ℝ := Q⁻¹ * C * Q
  let Y : Matrix (Fin n) (Fin n) ℝ := Q⁻¹ * X * Q
  let C₂ : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
    Matrix.of fun i j => M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
  have htr_eq : (Q * Matrix.single i0 i0 (1 : ℝ) * Q⁻¹ * X).trace = Y i0 i0 := by
    calc (Q * Matrix.single i0 i0 (1 : ℝ) * Q⁻¹ * X).trace
        = (Q * (Matrix.single i0 i0 (1 : ℝ) * Q⁻¹ * X)).trace := by simp only [Matrix.mul_assoc]
      _ = (Matrix.single i0 i0 (1 : ℝ) * Q⁻¹ * X * Q).trace := by rw [Matrix.trace_mul_comm]
      _ = (Matrix.single i0 i0 (1 : ℝ) * Y).trace := by dsimp only [Y]; simp only [Matrix.mul_assoc]
      _ = Y i0 i0 := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
          rw [Finset.sum_eq_single i0]
          · rw [Finset.sum_eq_single i0]
            · simp
            · intro k _ hk; simp [hk.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro k _ hk
            refine Finset.sum_eq_zero fun j _ => ?_
            simp [hk.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
  rw [htr_eq]
  have hspec_eq : ∀ t : ℝ, specAbsc (C + t • X) = specAbsc (M + t • Y) := by
    intro t
    have hconj : Q⁻¹ * (C + t • X) * Q = M + t • Y := by
      dsimp only [M, Y]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [← hconj, specAbsc_conj Q (C + t • X) hQ]
  simp_rw [hspec_eq]
  have hC2_det_ne : ∀ z : ℂ, 0 < z.re →
      (z • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ) - ofRealM C₂).det ≠ 0 := by
    intro z hz h0
    have hle := hC2_re z ((charpoly_isRoot_iff_det (ofRealM C₂) z).mpr h0)
    linarith
  have hd0_ne : (1 - C₂).det ≠ 0 := by
    intro h0
    apply hC2_det_ne 1 (by simp)
    have hof : (1 : ℂ) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ) - ofRealM C₂ =
        ofRealM (1 - C₂) := by
      ext a b; by_cases h : a = b <;> simp [ofRealM, h]
    rw [hof, ofRealM_det, h0, Complex.ofReal_zero]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hlo⟩ := specAbsc_right_deriv_lower hn M Y h00 hrow0 hcol0 hd0_ne hε
  obtain ⟨δ₂, hδ₂, hup⟩ := specAbsc_right_deriv_upper hn M Y h00 hrow0 hcol0 hC2_det_ne hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t htmem htdist => ?_⟩
  have ht0 : 0 < t := htmem
  have htlt : t < min δ₁ δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at htdist; exact htdist
  have h1 := hlo t ht0 (lt_of_lt_of_le htlt (min_le_left _ _))
  have h2 := hup t ht0 (lt_of_lt_of_le htlt (min_le_right _ _))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Step 4d: Adjoint map preserves rank ≤ 1 matrices -/

private lemma isRankLeOne_iff_vecMulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsRankLeOne M ↔ ∃ u v : Fin n → ℝ, M = Matrix.vecMulVec u v := by
  constructor
  · intro hmin
    by_cases h0 : ∀ i j : Fin n, M i j = 0
    · refine ⟨0, 0, ?_⟩; ext i j; simp [h0 i j, Matrix.vecMulVec_apply]
    · push Not at h0
      obtain ⟨i₀, j₀, hne⟩ := h0
      refine ⟨fun i => M i j₀, fun j => (M i₀ j₀)⁻¹ * M i₀ j, ?_⟩
      ext i j
      simp only [Matrix.vecMulVec_apply]
      have h1 : M i j * M i₀ j₀ = M i j₀ * M i₀ j := hmin i i₀ j j₀
      calc M i j = (M i j * M i₀ j₀) * (M i₀ j₀)⁻¹ := by field_simp [hne]
        _ = (M i j₀ * M i₀ j) * (M i₀ j₀)⁻¹ := by rw [h1]
        _ = M i j₀ * ((M i₀ j₀)⁻¹ * M i₀ j) := by ring
  · rintro ⟨u, v, rfl⟩ i₁ i₂ j₁ j₂
    simp only [Matrix.vecMulVec_apply]; ring

private lemma rank1_preserver_of_specAbsc_trace_fwd {n : ℕ} (hn : 2 ≤ n)
    (g : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hspec : ∀ B, specAbsc (g B) = specAbsc B)
    (htrace : ∀ B, (g B).trace = B.trace) :
    ∃ h : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ,
      (∀ X B, (X * B).trace = (h X * g B).trace) ∧
      (∀ A, IsRankLeOne A → IsRankLeOne (h A)) := by
  -- Define adjoint linear map gAdj : M_n(ℝ) →ₗ[ℝ] M_n(ℝ) satisfying (gAdj Y * X).trace = (Y * g X).trace
  let gAdj : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun Y => Matrix.of fun i j => (Y * g (Matrix.single j i (1 : ℝ))).trace
      map_add' := fun Y₁ Y₂ => by
        ext i j; simp [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c Y => by
        ext i j; simp [Matrix.trace_smul] }
  have hgAdj_trace : ∀ Y X : Matrix (Fin n) (Fin n) ℝ, (gAdj Y * X).trace = (Y * g X).trace := by
    intro Y X
    have hX : X = ∑ i : Fin n, ∑ j : Fin n, X j i • Matrix.single j i (1 : ℝ) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro j _ hja; simp [hja]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hib
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hib]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_rhs => rw [hX]
    simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, gAdj, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hgAdj_inj : Function.Injective gAdj := by
    rw [injective_iff_map_eq_zero]
    intro Y hY
    ext i j
    have h1 := hgAdj_trace Y (g.symm (Matrix.single j i (1 : ℝ)))
    rw [hY, Matrix.zero_mul, Matrix.trace_zero, g.apply_symm_apply] at h1
    have htr : (Y * Matrix.single j i (1 : ℝ)).trace = Y i j := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hki
        refine Finset.sum_eq_zero fun l _ => ?_
        simp [hki.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [htr] at h1
    exact h1.symm
  have hgAdj_bij : Function.Bijective gAdj :=
    ⟨hgAdj_inj, LinearMap.injective_iff_surjective.mp hgAdj_inj⟩
  let hAdj : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearEquiv.ofBijective gAdj hgAdj_bij
  let h : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ := hAdj.symm
  have hh_trace : ∀ X B : Matrix (Fin n) (Fin n) ℝ, (X * B).trace = (h X * g B).trace := by
    intro X B
    have h1 := hgAdj_trace (h X) B
    have h2 : gAdj (h X) = X := hAdj.apply_symm_apply X
    rw [h2] at h1
    exact h1
  -- Step 1: h maps every rank-1 idempotent E = vecMulVec u v (v · u = 1) to a rank-1 matrix
  have hh_idemp : ∀ u v : Fin n → ℝ, (∑ k : Fin n, v k * u k = 1) →
      IsRankLeOne (h (Matrix.vecMulVec u v)) := by
    intro u v hvu
    let E : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec u v
    obtain ⟨QE, hQEdet, hQE⟩ := exists_rank1_idemp_conj hn u v hvu
    have hQE' : QE⁻¹ * E * QE = Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ (1 : ℝ) := hQE
    have hE_tr : E.trace = 1 := by
      simp only [E, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply]
      calc ∑ i : Fin n, u i * v i = ∑ i : Fin n, v i * u i := Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = 1 := hvu
    let i0 : Fin n := ⟨0, by omega⟩
    have hE_char : (ofRealM (Matrix.single i0 i0 (1 : ℝ))).charpoly =
        (X - Polynomial.C (1 : ℂ)) * X ^ (n - 1) := by
      apply Polynomial.funext; intro z
      rw [charpoly_eval_eq_det, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hdiag : z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (Matrix.single i0 i0 (1 : ℝ)) =
          Matrix.diagonal (fun i : Fin n => if i = i0 then z - 1 else z) := by
        ext a b
        by_cases hab : a = b
        · subst hab; by_cases ha0 : a = i0 <;> simp [ofRealM, ha0, Ne.symm]
        · have hnot : ¬ (i0 = a ∧ i0 = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
          simp [ofRealM, hab, hnot]
      rw [hdiag, Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
      simp only [↓reduceIte]
      congr 1
      have hprod : ∏ i ∈ Finset.univ.erase i0, (if i = i0 then z - 1 else z) =
          ∏ _i ∈ Finset.univ.erase i0, z := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp [(Finset.mem_erase.mp hi).1]
      rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin]
    have hE_spec : specAbsc E = 1 := by
      rw [← specAbsc_conj QE E hQEdet, hQE']
      have h := specAbsc_eq_max_re (by omega) (Matrix.single i0 i0 (1 : ℝ))
      apply le_antisymm
      · obtain ⟨z, hz, hzr⟩ := h.2
        rw [hE_char, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          mul_eq_zero] at hz
        rcases hz with h1 | h2
        · have : z = 1 := sub_eq_zero.mp h1; rw [← hzr, this]; simp
        · have : z = 0 := eq_zero_of_pow_eq_zero h2; rw [← hzr, this]; norm_num
      · have h1 : (ofRealM (Matrix.single i0 i0 (1 : ℝ))).charpoly.IsRoot 1 := by
          rw [hE_char]; simp [Polynomial.IsRoot]
        simpa using h.1 1 h1
    have hnegE_spec : specAbsc (-E) = 0 := by
      have hconj_neg : QE⁻¹ * (-E) * QE = -(Matrix.single i0 i0 (1 : ℝ)) := by
        rw [Matrix.mul_neg, Matrix.neg_mul, hQE']
      rw [← specAbsc_conj QE (-E) hQEdet, hconj_neg]
      have hneg_char : (ofRealM (-(Matrix.single i0 i0 (1 : ℝ)))).charpoly =
          (X + Polynomial.C (1 : ℂ)) * X ^ (n - 1) := by
        apply Polynomial.funext; intro z
        rw [charpoly_eval_eq_det, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have hdiag : z • (1 : Matrix (Fin n) (Fin n) ℂ) - ofRealM (-(Matrix.single i0 i0 (1 : ℝ))) =
            Matrix.diagonal (fun i : Fin n => if i = i0 then z + 1 else z) := by
          ext a b
          by_cases hab : a = b
          · subst hab; by_cases ha0 : a = i0 <;> simp [ofRealM, ha0, Ne.symm]
          · have hnot : ¬ (i0 = a ∧ i0 = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
            simp [ofRealM, hab, hnot]
        rw [hdiag, Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
        simp only [↓reduceIte]
        congr 1
        have hprod : ∏ i ∈ Finset.univ.erase i0, (if i = i0 then z + 1 else z) =
            ∏ _i ∈ Finset.univ.erase i0, z := by
          refine Finset.prod_congr rfl fun i hi => ?_
          simp [(Finset.mem_erase.mp hi).1]
        rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Fintype.card_fin]
      have h := specAbsc_eq_max_re (by omega) (-(Matrix.single i0 i0 (1 : ℝ)))
      apply le_antisymm
      · obtain ⟨z, hz, hzr⟩ := h.2
        rw [hneg_char, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          mul_eq_zero] at hz
        rcases hz with h1 | h2
        · have : z = -1 := eq_neg_of_add_eq_zero_left h1; rw [← hzr, this]; norm_num
        · have : z = 0 := eq_zero_of_pow_eq_zero h2; rw [← hzr, this]; norm_num
      · have h0 : (ofRealM (-(Matrix.single i0 i0 (1 : ℝ)))).charpoly.IsRoot 0 := by
          rw [hneg_char, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, zero_pow (by omega), mul_zero]
        simpa using h.1 0 h0
    -- Apply simple_one_block_decomp to C = g E
    have hC_spec : specAbsc (g E) = 1 := by rw [hspec, hE_spec]
    have hC_min : specAbsc (-(g E)) = 0 := by rw [← map_neg, hspec, hnegE_spec]
    have hC_tr : (g E).trace = 1 := by rw [htrace, hE_tr]
    obtain ⟨Q, hQdet, hQ00, hQrow0, hQcol0, hQC2⟩ :=
      simple_one_block_decomp hn (g E) hC_spec hC_min hC_tr
    -- Compare right derivatives of specAbsc(E + t X) and specAbsc(g E + t g X)
    let P : Matrix (Fin n) (Fin n) ℝ := Q * Matrix.single i0 i0 (1 : ℝ) * Q⁻¹
    have hPE : ∀ X : Matrix (Fin n) (Fin n) ℝ, (E * X).trace = (P * g X).trace := by
      intro X
      have hlimE : Tendsto (fun t : ℝ => (specAbsc (E + t • X) - 1) / t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (E * X).trace) := by
        have h1 := specAbsc_right_deriv_block hn E X QE hQEdet
          (by rw [hQE']; simp [i0])
          (fun j hj => by rw [hQE']; simp [i0, hj.symm])
          (fun i hi => by rw [hQE']; simp [i0, hi.symm])
          (fun z hz => by
            have hzero : Matrix.of (fun i j : Fin (n - 1) =>
                (QE⁻¹ * E * QE) ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) = 0 := by
              ext a b
              have hne : (⟨a.val + 1, by omega⟩ : Fin n) ≠ i0 := by simp [i0, Fin.ext_iff]
              rw [hQE']; simp [i0, hne.symm]
            rw [hzero] at hz
            have hof0 : ofRealM (0 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) = 0 := by ext a b; simp [ofRealM]
            rw [hof0, charpoly_isRoot_iff_det, sub_zero] at hz
            have hdet : (z • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ)).det = z ^ (n - 1) := by
              rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
            rw [hdet] at hz
            have hz0 : z = 0 := eq_zero_of_pow_eq_zero hz
            rw [hz0]; simp)
        have hQEQ : QE * Matrix.single (⟨0, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin n) (1 : ℝ) * QE⁻¹ = E := by
          have huQE : IsUnit QE.det := isUnit_iff_ne_zero.mpr hQEdet
          rw [← hQE']
          simp only [Matrix.mul_assoc]
          rw [Matrix.mul_nonsing_inv QE huQE, Matrix.mul_one, ← Matrix.mul_assoc QE QE⁻¹,
            Matrix.mul_nonsing_inv QE huQE, Matrix.one_mul]
        rw [hQEQ] at h1
        exact h1
      have hlimC : Tendsto (fun t : ℝ => (specAbsc (E + t • X) - 1) / t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (P * g X).trace) := by
        have h1 := specAbsc_right_deriv_block hn (g E) (g X) Q hQdet hQ00 hQrow0 hQcol0 hQC2
        have heq_fn : (fun t : ℝ => (specAbsc (g E + t • g X) - 1) / t) =
            fun t : ℝ => (specAbsc (E + t • X) - 1) / t := by
          ext t; rw [← map_smul, ← map_add, hspec]
        rw [heq_fn] at h1
        exact h1
      have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot (le_refl 0)
      exact tendsto_nhds_unique hlimE hlimC
    -- Deduce gAdj P = E, hence h E = P
    have hgAdj_P : gAdj P = E := by
      ext i j
      have h1 := hPE (Matrix.single j i (1 : ℝ))
      rw [← hgAdj_trace P (Matrix.single j i (1 : ℝ))] at h1
      have htr : ∀ A : Matrix (Fin n) (Fin n) ℝ, (A * Matrix.single j i (1 : ℝ)).trace = A i j := fun A => by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [hkj.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hki
          refine Finset.sum_eq_zero fun l _ => ?_
          simp [hki.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [htr E, htr (gAdj P)] at h1
      exact h1.symm
    have hhE : h E = P := by
      dsimp only [h]
      rw [← hgAdj_P]
      exact hAdj.symm_apply_apply P
    rw [hhE]
    have hP_entry : ∀ a b : Fin n, P a b = Q a i0 * Q⁻¹ i0 b := by
      intro a b
      simp only [P, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i0]
      · rw [Finset.sum_eq_single i0]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk
        have hzero : ∑ x : Fin n, Q a x * (if i0 = x ∧ i0 = k then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          simp [hk.symm]
        rw [hzero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    intro i₁ i₂ j₁ j₂
    rw [hP_entry, hP_entry, hP_entry, hP_entry]; ring
  -- Step 2: Extend to all rank-1 matrices with v · u ≠ 0 by scaling
  have hh_ne0 : ∀ u v : Fin n → ℝ, (∑ k : Fin n, v k * u k ≠ 0) →
      IsRankLeOne (h (Matrix.vecMulVec u v)) := by
    intro u v hvu
    let s : ℝ := ∑ k : Fin n, v k * u k
    have hs : s ≠ 0 := hvu
    have h1 := hh_idemp (fun i => s⁻¹ * u i) v (by
      calc ∑ k : Fin n, v k * (s⁻¹ * u k) = s⁻¹ * ∑ k : Fin n, v k * u k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = s⁻¹ * s := rfl
        _ = 1 := inv_mul_cancel₀ hs)
    have hscale : Matrix.vecMulVec u v = s • Matrix.vecMulVec (fun i => s⁻¹ * u i) v := by
      ext i j; simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]; field_simp [hs]
    rw [hscale, map_smul]
    intro i₁ i₂ j₁ j₂
    simp only [Matrix.smul_apply, smul_eq_mul]
    linear_combination s * s * h1 i₁ i₂ j₁ j₂
  -- Step 3: Extend to all rank ≤ 1 matrices (including v · u = 0 via t = 1, 2, 3)
  refine ⟨h, hh_trace, ?_⟩
  intro A hA
  obtain ⟨u, v, rfl⟩ := (isRankLeOne_iff_vecMulVec A).mp hA
  by_cases hu0 : u = 0
  · subst hu0
    have hA0 : Matrix.vecMulVec (0 : Fin n → ℝ) v = 0 := by ext i j; simp [Matrix.vecMulVec_apply]
    rw [hA0, map_zero]
    intro i₁ i₂ j₁ j₂; simp
  by_cases hvu : ∑ k : Fin n, v k * u k = 0
  · have hu_ex : ∃ k₀ : Fin n, u k₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hu0 (funext hall)
    obtain ⟨k₀, hk₀⟩ := hu_ex
    let w : Fin n → ℝ := Pi.single k₀ (1 : ℝ)
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec u v
    let B : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec u w
    have hAt : ∀ t : ℝ, t ≠ 0 → IsRankLeOne (h A + t • h B) := by
      intro t ht
      have hcomb : h A + t • h B = h (Matrix.vecMulVec u (fun j => v j + t * w j)) := by
        rw [← map_smul, ← map_add]
        congr 1; ext i j; simp [A, B, Matrix.vecMulVec_apply]; ring
      rw [hcomb]
      apply hh_ne0 u (fun j => v j + t * w j)
      have hsum : ∑ k : Fin n, (v k + t * w k) * u k = t * u k₀ := by
        have h1 : ∑ k : Fin n, (v k + t * w k) * u k =
            (∑ k : Fin n, v k * u k) + t * ∑ k : Fin n, w k * u k := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1, hvu, zero_add]
        congr 1
        rw [Finset.sum_eq_single k₀]
        · simp [w]
        · intro k _ hk; simp [w, Pi.single_apply, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      exact mul_ne_zero ht hk₀
    intro i₁ i₂ j₁ j₂
    have hm : ∀ t : ℝ, t ≠ 0 →
        (h A + t • h B) i₁ j₁ * (h A + t • h B) i₂ j₂ =
        (h A + t • h B) i₁ j₂ * (h A + t • h B) i₂ j₁ := fun t ht =>
      hAt t ht i₁ i₂ j₁ j₂
    have h1 := hm 1 (by norm_num)
    have h2 := hm 2 (by norm_num)
    have h3 := hm 3 (by norm_num)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 h3
    linarith
  · exact hh_ne0 u v hvu

private lemma rank1_preserver_of_specAbsc_trace {n : ℕ} (hn : 2 ≤ n)
    (g : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hspec : ∀ B, specAbsc (g B) = specAbsc B)
    (htrace : ∀ B, (g B).trace = B.trace) :
    ∃ h : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ,
      (∀ X B, (X * B).trace = (h X * g B).trace) ∧
      (∀ A, IsRankLeOne (h A) ↔ IsRankLeOne A) := by
  obtain ⟨h, hh_tr, hh_fwd⟩ := rank1_preserver_of_specAbsc_trace_fwd hn g hspec htrace
  have hspec_symm : ∀ B, specAbsc (g.symm B) = specAbsc B := fun B => by
    have h1 := hspec (g.symm B); rw [g.apply_symm_apply] at h1; exact h1.symm
  have htrace_symm : ∀ B, (g.symm B).trace = B.trace := fun B => by
    have h1 := htrace (g.symm B); rw [g.apply_symm_apply] at h1; exact h1.symm
  obtain ⟨h', hh'_tr, hh'_fwd⟩ := rank1_preserver_of_specAbsc_trace_fwd hn g.symm hspec_symm htrace_symm
  have hh'_eq : ∀ Y : Matrix (Fin n) (Fin n) ℝ, h' Y = h.symm Y := by
    intro Y
    ext i j
    have h1 := hh'_tr Y (g (Matrix.single j i (1 : ℝ)))
    rw [g.symm_apply_apply] at h1
    have h2 := hh_tr (h.symm Y) (Matrix.single j i (1 : ℝ))
    rw [h.apply_symm_apply] at h2
    have h3 : (h' Y * Matrix.single j i (1 : ℝ)).trace = (h.symm Y * Matrix.single j i (1 : ℝ)).trace :=
      h1.symm.trans h2.symm
    have htr : ∀ A : Matrix (Fin n) (Fin n) ℝ, (A * Matrix.single j i (1 : ℝ)).trace = A i j := fun A => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hki
        refine Finset.sum_eq_zero fun l _ => ?_
        simp [hki.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [htr (h' Y), htr (h.symm Y)] at h3
  refine ⟨h, hh_tr, fun A => ⟨?_, hh_fwd A⟩⟩
  intro hA
  have h1 := hh'_fwd (h A) hA
  rwa [hh'_eq (h A), h.symm_apply_apply] at h1


private def PropVec {n : ℕ} (u w : Fin n → ℝ) : Prop :=
  ∀ i₁ i₂ : Fin n, u i₁ * w i₂ = u i₂ * w i₁

private lemma propVec_symm {n : ℕ} {u w : Fin n → ℝ} (h : PropVec u w) : PropVec w u := by
  intro i₁ i₂; linarith [h i₂ i₁]

private lemma propVec_exists_smul {n : ℕ} {u w : Fin n → ℝ} (hu : u ≠ 0) (h : PropVec u w) :
    ∃ c : ℝ, w = c • u := by
  have hex : ∃ i₀ : Fin n, u i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨w i₀ / u i₀, ?_⟩
  ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 := h i₀ i
  field_simp [hi₀]
  linarith

private lemma propVec_trans_of_ne_zero {n : ℕ} {u v w : Fin n → ℝ} (hv : v ≠ 0)
    (h1 : PropVec u v) (h2 : PropVec v w) : PropVec u w := by
  obtain ⟨c, rfl⟩ := propVec_exists_smul hv (propVec_symm h1)
  obtain ⟨d, rfl⟩ := propVec_exists_smul hv h2
  intro i₁ i₂
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma isRankLeOne_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsRankLeOne A ↔ ∃ u v : Fin n → ℝ, A = Matrix.vecMulVec u v := by
  constructor
  · intro h
    by_cases hA : A = 0
    · exact ⟨0, 0, by ext i j; simp [hA, Matrix.vecMulVec_apply]⟩
    · have hex : ∃ i₀ j₀ : Fin n, A i₀ j₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hA (Matrix.ext hall)
      obtain ⟨i₀, j₀, hne⟩ := hex
      refine ⟨fun i => A i j₀ / A i₀ j₀, fun j => A i₀ j, ?_⟩
      ext i j
      simp only [Matrix.vecMulVec_apply]
      have h1 := h i i₀ j j₀
      field_simp [hne]
      linarith
  · rintro ⟨u, v, rfl⟩ i₁ i₂ j₁ j₂
    simp only [Matrix.vecMulVec_apply]
    ring

private lemma rank1_add_propVec {n : ℕ} (u₁ u₂ v₁ v₂ : Fin n → ℝ)
    (h : IsRankLeOne (Matrix.vecMulVec u₁ v₁ + Matrix.vecMulVec u₂ v₂)) :
    PropVec u₁ u₂ ∨ PropVec v₁ v₂ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hnu, hnv⟩ := hnot
  simp only [PropVec, not_forall] at hnu hnv
  obtain ⟨i₁, i₂, hi⟩ := hnu
  obtain ⟨j₁, j₂, hj⟩ := hnv
  have hdet := h i₁ i₂ j₁ j₂
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply] at hdet
  have hprod : (u₁ i₁ * u₂ i₂ - u₁ i₂ * u₂ i₁) * (v₁ j₁ * v₂ j₂ - v₁ j₂ * v₂ j₁) = 0 := by
    linarith
  rcases mul_eq_zero.mp hprod with hu | hv
  · exact hi (sub_eq_zero.mp hu)
  · exact hj (sub_eq_zero.mp hv)

private lemma rank1_subspace_dichotomy {n : ℕ} (hn : 2 ≤ n)
    (W : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hli : LinearIndependent ℝ W)
    (hr1 : ∀ c : Fin n → ℝ, IsRankLeOne (∑ j : Fin n, c j • W j)) :
    (∃ p : Fin n → ℝ, p ≠ 0 ∧ ∀ j : Fin n, ∃ q : Fin n → ℝ, W j = Matrix.vecMulVec p q) ∨
    (∃ q : Fin n → ℝ, q ≠ 0 ∧ ∀ j : Fin n, ∃ p : Fin n → ℝ, W j = Matrix.vecMulVec p q) := by
  have hW1 : ∀ j : Fin n, ∃ u v : Fin n → ℝ, W j = Matrix.vecMulVec u v := by
    intro j
    rw [← isRankLeOne_iff]
    have := hr1 (Pi.single j 1)
    simpa [Pi.single_apply] using this
  choose u v huv using hW1
  have hWne : ∀ j : Fin n, W j ≠ 0 := fun j => hli.ne_zero j
  have hune : ∀ j : Fin n, u j ≠ 0 := by
    intro j h; apply hWne j; rw [huv j, h]; ext a b; simp [Matrix.vecMulVec_apply]
  have hvne : ∀ j : Fin n, v j ≠ 0 := by
    intro j h; apply hWne j; rw [huv j, h]; ext a b; simp [Matrix.vecMulVec_apply]
  have hsum2 : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ →
      PropVec (u j₁) (u j₂) ∨ PropVec (v j₁) (v j₂) := by
    intro j₁ j₂ hne
    apply rank1_add_propVec
    rw [← huv j₁, ← huv j₂]
    let f : Fin n → ℝ := Pi.single j₁ 1 + Pi.single j₂ 1
    have := hr1 f
    have heq : ∑ j : Fin n, f j • W j = W j₁ + W j₂ := by
      simp [f, Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply]
    rwa [heq] at this
  have hnotboth : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → ¬ (PropVec (u j₁) (u j₂) ∧ PropVec (v j₁) (v j₂)) := by
    rintro j₁ j₂ hne ⟨hu, hv⟩
    obtain ⟨c, hc⟩ := propVec_exists_smul (hune j₁) hu
    obtain ⟨d, hd⟩ := propVec_exists_smul (hvne j₁) hv
    have hdep : W j₂ = (c * d) • W j₁ := by
      rw [huv j₂, huv j₁, hc, hd]
      ext a b; simp [Matrix.vecMulVec_apply]; ring
    let f : Fin n → ℝ := Pi.single j₂ 1 - (c * d) • Pi.single j₁ 1
    have hlin := Fintype.linearIndependent_iff.mp hli f
    have hzero : ∑ j : Fin n, f j • W j = 0 := by
      simp [f, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, smul_smul, hdep]
    have h1 := hlin hzero j₂
    simp [f, Pi.single_apply, hne.symm] at h1
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  rcases hsum2 i0 i1 hi01 with hu01 | hv01
  · left
    have hnv01 : ¬ PropVec (v i0) (v i1) := fun h => hnotboth i0 i1 hi01 ⟨hu01, h⟩
    refine ⟨u i0, hune i0, fun j => ?_⟩
    have huj : PropVec (u i0) (u j) := by
      by_cases hj0 : j = i0
      · subst hj0; intro a b; ring
      by_cases hj1 : j = i1
      · subst hj1; exact hu01
      by_contra hnu
      have hnu1 : ¬ PropVec (u i1) (u j) := fun h =>
        hnu (propVec_trans_of_ne_zero (hune i1) hu01 h)
      have hv0j : PropVec (v i0) (v j) := (hsum2 i0 j (Ne.symm hj0)).resolve_left hnu
      have hv1j : PropVec (v i1) (v j) := (hsum2 i1 j (Ne.symm hj1)).resolve_left hnu1
      exact hnv01 (propVec_trans_of_ne_zero (hvne j) hv0j (propVec_symm hv1j))
    obtain ⟨c, hc⟩ := propVec_exists_smul (hune i0) huj
    refine ⟨c • v j, ?_⟩
    rw [huv j, hc]; ext a b; simp [Matrix.vecMulVec_apply]; ring
  · right
    have hnu01 : ¬ PropVec (u i0) (u i1) := fun h => hnotboth i0 i1 hi01 ⟨h, hv01⟩
    refine ⟨v i0, hvne i0, fun j => ?_⟩
    have hvj : PropVec (v i0) (v j) := by
      by_cases hj0 : j = i0
      · subst hj0; intro a b; ring
      by_cases hj1 : j = i1
      · subst hj1; exact hv01
      by_contra hnv
      have hnv1 : ¬ PropVec (v i1) (v j) := fun h =>
        hnv (propVec_trans_of_ne_zero (hvne i1) hv01 h)
      have hu0j : PropVec (u i0) (u j) := (hsum2 i0 j (Ne.symm hj0)).resolve_right hnv
      have hu1j : PropVec (u i1) (u j) := (hsum2 i1 j (Ne.symm hj1)).resolve_right hnv1
      exact hnu01 (propVec_trans_of_ne_zero (hune j) hu0j (propVec_symm hu1j))
    obtain ⟨c, hc⟩ := propVec_exists_smul (hvne i0) hvj
    refine ⟨c • u j, ?_⟩
    rw [huv j, hc]; ext a b; simp [Matrix.vecMulVec_apply]; ring

private lemma row_span_eq_vecMulVec {n : ℕ} {p : Fin n → ℝ} (hp : p ≠ 0)
    (W : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hli : LinearIndependent ℝ W)
    (hW : ∀ j : Fin n, ∃ q : Fin n → ℝ, W j = Matrix.vecMulVec p q) :
    ∀ q : Fin n → ℝ, Matrix.vecMulVec p q ∈ Submodule.span ℝ (Set.range W) := by
  let L : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun q => Matrix.vecMulVec p q
      map_add' := fun q₁ q₂ => by ext a b; simp [Matrix.vecMulVec_apply, mul_add]
      map_smul' := fun c q => by ext a b; simp [Matrix.vecMulVec_apply]; ring }
  have hLinj : Function.Injective L := by
    have hex : ∃ i₀ : Fin n, p i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hp (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    intro q₁ q₂ hq
    ext j
    have hij := congr_fun (congr_fun hq i₀) j
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMulVec_apply] at hij
    exact mul_left_cancel₀ hi₀ hij
  have hle : Submodule.span ℝ (Set.range W) ≤ LinearMap.range L := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨q, hq⟩ := hW j
    exact ⟨q, hq.symm⟩
  have hdim1 : Module.finrank ℝ (Submodule.span ℝ (Set.range W)) = n := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hdim2 : Module.finrank ℝ (LinearMap.range L) = n := by
    rw [LinearMap.finrank_range_of_inj hLinj, Module.finrank_pi, Fintype.card_fin]
  have heq : Submodule.span ℝ (Set.range W) = LinearMap.range L :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim1, hdim2])
  intro q
  rw [heq]
  exact ⟨q, rfl⟩

private lemma col_span_eq_vecMulVec {n : ℕ} {q : Fin n → ℝ} (hq : q ≠ 0)
    (W : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hli : LinearIndependent ℝ W)
    (hW : ∀ j : Fin n, ∃ p : Fin n → ℝ, W j = Matrix.vecMulVec p q) :
    ∀ p : Fin n → ℝ, Matrix.vecMulVec p q ∈ Submodule.span ℝ (Set.range W) := by
  let L : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun p => Matrix.vecMulVec p q
      map_add' := fun p₁ p₂ => by ext a b; simp [Matrix.vecMulVec_apply, add_mul]
      map_smul' := fun c p => by ext a b; simp [Matrix.vecMulVec_apply]; ring }
  have hLinj : Function.Injective L := by
    have hex : ∃ j₀ : Fin n, q j₀ ≠ 0 := by
      by_contra h; push Not at h; exact hq (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    intro p₁ p₂ hp'
    ext i
    have hij := congr_fun (congr_fun hp' i) j₀
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMulVec_apply] at hij
    exact mul_right_cancel₀ hj₀ hij
  have hle : Submodule.span ℝ (Set.range W) ≤ LinearMap.range L := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨p, hp'⟩ := hW j
    exact ⟨p, hp'.symm⟩
  have hdim1 : Module.finrank ℝ (Submodule.span ℝ (Set.range W)) = n := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hdim2 : Module.finrank ℝ (LinearMap.range L) = n := by
    rw [LinearMap.finrank_range_of_inj hLinj, Module.finrank_pi, Fintype.card_fin]
  have heq : Submodule.span ℝ (Set.range W) = LinearMap.range L :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim1, hdim2])
  intro p
  rw [heq]
  exact ⟨p, rfl⟩

private lemma rank1_preserver_row_type {n : ℕ} (hn : 2 ≤ n)
    (h : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hr1 : ∀ A, IsRankLeOne A → IsRankLeOne (h A))
    (hrow : ∀ i : Fin n, ∃ p : Fin n → ℝ, p ≠ 0 ∧ ∀ j : Fin n, ∃ q : Fin n → ℝ,
      h (Matrix.single i j (1 : ℝ)) = Matrix.vecMulVec p q) :
    ∃ P Q : Matrix (Fin n) (Fin n) ℝ, P.det ≠ 0 ∧ Q.det ≠ 0 ∧
      ∀ X : Matrix (Fin n) (Fin n) ℝ, h X = P * X * Q := by
  choose p hp hq_ex using hrow
  choose q hq using hq_ex
  -- Distinct rows have non-proportional p's
  have hli_row : ∀ i : Fin n, LinearIndependent ℝ (fun j : Fin n => h (Matrix.single i j 1)) := by
    intro i
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : ∑ j : Fin n, c j • Matrix.single i j (1 : ℝ) = 0 := by
      apply h.injective
      rw [map_sum, map_zero]
      simp only [map_smul]
      exact hc
    intro j
    have hij := congr_fun (congr_fun h0 i) j
    simp [Matrix.sum_apply, Matrix.single_apply] at hij
    exact hij
  have hdisj_row : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ →
      ∀ M, M ∈ Submodule.span ℝ (Set.range (fun j => h (Matrix.single i₁ j 1))) →
           M ∈ Submodule.span ℝ (Set.range (fun j => h (Matrix.single i₂ j 1))) → M = 0 := by
    intro i₁ i₂ hne M hM1 hM2
    rw [Submodule.mem_span_range_iff_exists_fun] at hM1 hM2
    obtain ⟨c₁, hc₁⟩ := hM1
    obtain ⟨c₂, hc₂⟩ := hM2
    have hpre : ∑ j : Fin n, c₁ j • Matrix.single i₁ j (1 : ℝ) =
        ∑ j : Fin n, c₂ j • Matrix.single i₂ j (1 : ℝ) := by
      apply h.injective
      rw [map_sum, map_sum]
      simp only [map_smul]
      exact hc₁.trans hc₂.symm
    have hc10 : ∀ j : Fin n, c₁ j = 0 := by
      intro j
      have hij := congr_fun (congr_fun hpre i₁) j
      simp [Matrix.sum_apply, Matrix.single_apply, hne.symm] at hij
      exact hij
    rw [← hc₁]
    simp [hc10]
  have hp_not_prop : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → ¬ PropVec (p i₁) (p i₂) := by
    intro i₁ i₂ hne hprop
    obtain ⟨α, hα⟩ := propVec_exists_smul (hp i₁) hprop
    have hmem1 : Matrix.vecMulVec (p i₁) (p i₁) ∈
        Submodule.span ℝ (Set.range (fun j => h (Matrix.single i₁ j 1))) :=
      row_span_eq_vecMulVec (hp i₁) _ (hli_row i₁) (fun j => ⟨q i₁ j, hq i₁ j⟩) (p i₁)
    have hα0 : α ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hα; exact hp i₂ hα
    have hmem2 : Matrix.vecMulVec (p i₁) (p i₁) ∈
        Submodule.span ℝ (Set.range (fun j => h (Matrix.single i₂ j 1))) := by
      have heq : Matrix.vecMulVec (p i₁) (p i₁) = Matrix.vecMulVec (p i₂) (α⁻¹ • p i₁) := by
        rw [hα]; ext a b; simp [Matrix.vecMulVec_apply]
        field_simp [hα0]
      rw [heq]
      exact row_span_eq_vecMulVec (hp i₂) _ (hli_row i₂) (fun j => ⟨q i₂ j, hq i₂ j⟩) (α⁻¹ • p i₁)
    have hz := hdisj_row i₁ i₂ hne _ hmem1 hmem2
    have hex : ∃ a : Fin n, p i₁ a ≠ 0 := by
      by_contra hall; push Not at hall; exact hp i₁ (funext hall)
    obtain ⟨a, ha⟩ := hex
    have haa := congr_fun (congr_fun hz a) a
    simp [Matrix.vecMulVec_apply] at haa
    exact ha haa
  -- Each column is Col-type!
  have hcol : ∀ j : Fin n, ∃ r : Fin n → ℝ, r ≠ 0 ∧ ∀ i : Fin n, ∃ c : ℝ, q i j = c • r := by
    intro j
    have hli_col : LinearIndependent ℝ (fun i : Fin n => h (Matrix.single i j 1)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : ∑ i : Fin n, c i • Matrix.single i j (1 : ℝ) = 0 := by
        apply h.injective
        rw [map_sum, map_zero]
        simp only [map_smul]
        exact hc
      intro i
      have hij := congr_fun (congr_fun h0 i) j
      simp [Matrix.sum_apply, Matrix.single_apply] at hij
      exact hij
    have hr1_col : ∀ c : Fin n → ℝ, IsRankLeOne (∑ i : Fin n, c i • h (Matrix.single i j 1)) := by
      intro c
      have heq : ∑ i : Fin n, c i • h (Matrix.single i j 1) =
          h (Matrix.vecMulVec c (Pi.single j 1)) := by
        have hsum : ∑ i : Fin n, c i • h (Matrix.single i j 1) =
            h (∑ i : Fin n, c i • Matrix.single i j 1) := by
          rw [map_sum]; simp only [map_smul]
        rw [hsum]
        congr 1
        ext a b
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.vecMulVec_apply,
          Pi.single_apply, smul_eq_mul]
        by_cases hbj : b = j
        · subst hbj
          rw [Finset.sum_eq_single a]
          · simp
          · intro k _ hka; simp [hka]
          · intro h; exact absurd (Finset.mem_univ a) h
        · rw [if_neg hbj, mul_zero]
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [Ne.symm hbj]
      rw [heq]
      exact hr1 _ ((isRankLeOne_iff _).mpr ⟨c, Pi.single j 1, rfl⟩)
    rcases rank1_subspace_dichotomy hn (fun i => h (Matrix.single i j 1)) hli_col hr1_col with
      ⟨p', hp', hrow'⟩ | ⟨r, hr, hcol'⟩
    · exfalso
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      obtain ⟨q0', hq0'⟩ := hrow' i0
      obtain ⟨q1', hq1'⟩ := hrow' i1
      have hne0 : h (Matrix.single i0 j 1) ≠ 0 := hli_col.ne_zero i0
      have hne1 : h (Matrix.single i1 j 1) ≠ 0 := hli_col.ne_zero i1
      have hq0_ne : q i0 j ≠ 0 := fun hz => hne0 (by rw [hq i0 j, hz]; ext a b; simp [Matrix.vecMulVec_apply])
      have hq1_ne : q i1 j ≠ 0 := fun hz => hne1 (by rw [hq i1 j, hz]; ext a b; simp [Matrix.vecMulVec_apply])
      have hprop0 : PropVec (p i0) p' := by
        have heq0 : Matrix.vecMulVec (p i0) (q i0 j) = Matrix.vecMulVec p' q0' := (hq i0 j).symm.trans hq0'
        have hex : ∃ b : Fin n, q i0 j b ≠ 0 := by
          by_contra hall; push Not at hall; exact hq0_ne (funext hall)
        obtain ⟨b, hb⟩ := hex
        intro a₁ a₂
        have h1 := congr_fun (congr_fun heq0 a₁) b
        have h2 := congr_fun (congr_fun heq0 a₂) b
        simp only [Matrix.vecMulVec_apply] at h1 h2
        have : (p i0 a₁ * p' a₂ - p i0 a₂ * p' a₁) * q i0 j b = 0 := by
          calc (p i0 a₁ * p' a₂ - p i0 a₂ * p' a₁) * q i0 j b
              = (p i0 a₁ * q i0 j b) * p' a₂ - (p i0 a₂ * q i0 j b) * p' a₁ := by ring
            _ = (p' a₁ * q0' b) * p' a₂ - (p' a₂ * q0' b) * p' a₁ := by rw [h1, h2]
            _ = 0 := by ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hb)
      have hprop1 : PropVec p' (p i1) := by
        have heq1 : Matrix.vecMulVec (p i1) (q i1 j) = Matrix.vecMulVec p' q1' := (hq i1 j).symm.trans hq1'
        have hex : ∃ b : Fin n, q i1 j b ≠ 0 := by
          by_contra hall; push Not at hall; exact hq1_ne (funext hall)
        obtain ⟨b, hb⟩ := hex
        intro a₁ a₂
        have h1 := congr_fun (congr_fun heq1 a₁) b
        have h2 := congr_fun (congr_fun heq1 a₂) b
        simp only [Matrix.vecMulVec_apply] at h1 h2
        have : (p' a₁ * p i1 a₂ - p' a₂ * p i1 a₁) * q i1 j b = 0 := by
          calc (p' a₁ * p i1 a₂ - p' a₂ * p i1 a₁) * q i1 j b
              = p' a₁ * (p i1 a₂ * q i1 j b) - p' a₂ * (p i1 a₁ * q i1 j b) := by ring
            _ = p' a₁ * (p' a₂ * q1' b) - p' a₂ * (p' a₁ * q1' b) := by rw [h1, h2]
            _ = 0 := by ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hb)
      exact hp_not_prop i0 i1 hi01 (propVec_trans_of_ne_zero hp' hprop0 hprop1)
    · refine ⟨r, hr, fun i => ?_⟩
      obtain ⟨p', hp'⟩ := hcol' i
      have heq : Matrix.vecMulVec (p i) (q i j) = Matrix.vecMulVec p' r := (hq i j).symm.trans hp'
      have hex : ∃ a : Fin n, p i a ≠ 0 := by
        by_contra hall; push Not at hall; exact hp i (funext hall)
      obtain ⟨a, ha⟩ := hex
      have hprop : PropVec r (q i j) := by
        intro b₁ b₂
        have h1 := congr_fun (congr_fun heq a) b₁
        have h2 := congr_fun (congr_fun heq a) b₂
        simp only [Matrix.vecMulVec_apply] at h1 h2
        have : (r b₁ * q i j b₂ - r b₂ * q i j b₁) * p i a = 0 := by
          calc (r b₁ * q i j b₂ - r b₂ * q i j b₁) * p i a
              = r b₁ * (p i a * q i j b₂) - r b₂ * (p i a * q i j b₁) := by ring
            _ = r b₁ * (p' a * r b₂) - r b₂ * (p' a * r b₁) := by rw [h1, h2]
            _ = 0 := by ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right ha)
      exact propVec_exists_smul hr hprop
  choose r hr hlam_ex using hcol
  choose lam' hlam' using hlam_ex
  let lam : Fin n → Fin n → ℝ := fun i j => lam' j i
  have hsingle : ∀ i j : Fin n, h (Matrix.single i j 1) = lam i j • Matrix.vecMulVec (p i) (r j) := by
    intro i j
    rw [hq i j, hlam' j i]
    ext a b; simp [lam, Matrix.vecMulVec_apply]; ring
  have hlam_ne : ∀ i j : Fin n, lam i j ≠ 0 := by
    intro i j hz
    have h0 : h (Matrix.single i j 1) = 0 := by rw [hsingle i j, hz, zero_smul]
    have hpre : Matrix.single i j (1 : ℝ) = 0 := h.injective (by simpa using h0)
    have := congr_fun (congr_fun hpre i) j
    simp at this
  -- Distinct columns have non-proportional r's
  have hr_not_prop : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → ¬ PropVec (r j₁) (r j₂) := by
    intro j₁ j₂ hne hprop
    obtain ⟨α, hα⟩ := propVec_exists_smul (hr j₁) hprop
    let i0 : Fin n := ⟨0, by omega⟩
    have hdep : h (Matrix.single i0 j₂ 1) = (lam i0 j₂ * α / lam i0 j₁) • h (Matrix.single i0 j₁ 1) := by
      rw [hsingle i0 j₂, hsingle i0 j₁, hα]
      ext a b
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hlam_ne i0 j₁]
    have hpre : Matrix.single i0 j₂ (1 : ℝ) =
        (lam i0 j₂ * α / lam i0 j₁) • Matrix.single i0 j₁ (1 : ℝ) := by
      apply h.injective
      rw [map_smul]
      exact hdep
    have := congr_fun (congr_fun hpre i0) j₂
    simp [Matrix.single_apply, hne] at this
  -- Rescale p' and r' so μ i0 j = 1 and μ i i0 = 1
  let i0 : Fin n := ⟨0, by omega⟩
  let p' : Fin n → (Fin n → ℝ) := fun i => (lam i i0 / lam i0 i0) • p i
  let r' : Fin n → (Fin n → ℝ) := fun j => lam i0 j • r j
  let μ : Fin n → Fin n → ℝ := fun i j => lam i j * lam i0 i0 / (lam i i0 * lam i0 j)
  have hsingle' : ∀ i j : Fin n, h (Matrix.single i j 1) = μ i j • Matrix.vecMulVec (p' i) (r' j) := by
    intro i j
    rw [hsingle i j]
    ext a b
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, p', r', μ, Pi.smul_apply, smul_eq_mul]
    field_simp [hlam_ne i0 i0, hlam_ne i i0, hlam_ne i0 j]
  have hμ1 : ∀ i j : Fin n, μ i j = 1 := by
    intro i j
    by_cases hi : i = i0
    · subst hi; dsimp only [μ]; field_simp [hlam_ne i0 i0, hlam_ne i0 j]
    by_cases hj : j = i0
    · subst hj; dsimp only [μ]; field_simp [hlam_ne i0 i0, hlam_ne i i0]
    let A : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.vecMulVec (Pi.single i0 1 + Pi.single i 1) (Pi.single i0 1 + Pi.single j 1)
    have hA_eq : A = Matrix.single i0 i0 1 + Matrix.single i0 j 1 +
        Matrix.single i i0 1 + Matrix.single i j 1 := by
      ext a b
      simp only [A, Matrix.vecMulVec_apply, Pi.add_apply, Pi.single_apply,
        Matrix.add_apply, Matrix.single_apply]
      by_cases ha0 : a = i0 <;> by_cases hai : a = i <;> by_cases hb0 : b = i0 <;> by_cases hbj : b = j
      all_goals
        try (exfalso; exact hi (ha0.symm.trans hai))
        try (exfalso; exact hj (hb0.symm.trans hbj))
        simp [ha0, hai, hb0, hbj, Ne.symm, hi, hj]
    have hμ00 : μ i0 i0 = 1 := by dsimp only [μ]; field_simp [hlam_ne i0 i0]
    have hμ0j : μ i0 j = 1 := by dsimp only [μ]; field_simp [hlam_ne i0 i0, hlam_ne i0 j]
    have hμi0 : μ i i0 = 1 := by dsimp only [μ]; field_simp [hlam_ne i0 i0, hlam_ne i i0]
    have hhA : h A = Matrix.vecMulVec (p' i0) (r' i0 + r' j) +
        Matrix.vecMulVec (p' i) (r' i0 + μ i j • r' j) := by
      rw [hA_eq, map_add, map_add, map_add, hsingle' i0 i0, hsingle' i0 j, hsingle' i i0, hsingle' i j,
        hμ00, hμ0j, hμi0, one_smul, one_smul, one_smul]
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    have hr1A : IsRankLeOne (Matrix.vecMulVec (p' i0) (r' i0 + r' j) +
        Matrix.vecMulVec (p' i) (r' i0 + μ i j • r' j)) := by
      rw [← hhA]
      exact hr1 A ((isRankLeOne_iff A).mpr ⟨_, _, rfl⟩)
    have hnp' : ¬ PropVec (p' i0) (p' i) := by
      intro hprop
      apply hp_not_prop i0 i (Ne.symm hi)
      intro a₁ a₂
      have h1 := hprop a₁ a₂
      simp only [p', Pi.smul_apply, smul_eq_mul] at h1
      have hfac : (lam i0 i0 / lam i0 i0) * (lam i i0 / lam i0 i0) ≠ 0 := by
        apply mul_ne_zero <;> exact div_ne_zero (hlam_ne _ _) (hlam_ne _ _)
      have h2 : ((lam i0 i0 / lam i0 i0) * (lam i i0 / lam i0 i0)) *
          (p i0 a₁ * p i a₂ - p i0 a₂ * p i a₁) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hfac)
    have hprop_r : PropVec (r' i0 + r' j) (r' i0 + μ i j • r' j) :=
      (rank1_add_propVec _ _ _ _ hr1A).resolve_left hnp'
    have hnr' : ¬ PropVec (r' i0) (r' j) := by
      intro hprop
      apply hr_not_prop i0 j (Ne.symm hj)
      intro b₁ b₂
      have h1 := hprop b₁ b₂
      simp only [r', Pi.smul_apply, smul_eq_mul] at h1
      have hfac : lam i0 i0 * lam i0 j ≠ 0 := mul_ne_zero (hlam_ne _ _) (hlam_ne _ _)
      have h2 : (lam i0 i0 * lam i0 j) * (r i0 b₁ * r j b₂ - r i0 b₂ * r j b₁) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hfac)
    simp only [PropVec, not_forall] at hnr'
    obtain ⟨b₁, b₂, hb⟩ := hnr'
    have h1 := hprop_r b₁ b₂
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    have hprod : (μ i j - 1) * (r' i0 b₁ * r' j b₂ - r' i0 b₂ * r' j b₁) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hb))
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => p' b a
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => r' a b
  have hsingle_PQ : ∀ i j : Fin n, h (Matrix.single i j 1) = P * Matrix.single i j 1 * Q := by
    intro i j
    rw [hsingle' i j, hμ1 i j, one_smul]
    ext a b
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.vecMulVec_apply, P, Q, Matrix.of_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro k _ hkj
      have : ∀ x : Fin n, P a x * (if i = x ∧ j = k then (1 : ℝ) else 0) = 0 := fun x => by
        simp [hkj.symm]
      simp [P, hkj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hX_PQ : ∀ X : Matrix (Fin n) (Fin n) ℝ, h X = P * X * Q := by
    intro X
    have hdecomp : X = ∑ i : Fin n, ∑ j : Fin n, X i j • Matrix.single i j (1 : ℝ) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro k _ hkb; simp [hkb]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro k _ hka
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hka]
      · intro h; exact absurd (Finset.mem_univ a) h
    conv_lhs => rw [hdecomp]
    conv_rhs => rw [hdecomp]
    simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsingle_PQ i j]
  have hPQdet : P.det ≠ 0 ∧ Q.det ≠ 0 := by
    have h1 := hX_PQ (h.symm 1)
    rw [h.apply_symm_apply] at h1
    have hdet := congrArg Matrix.det h1
    rw [Matrix.det_one, Matrix.det_mul, Matrix.det_mul] at hdet
    constructor
    · intro h0; rw [h0, zero_mul, zero_mul] at hdet; exact one_ne_zero hdet
    · intro h0; rw [h0, mul_zero] at hdet; exact one_ne_zero hdet
  exact ⟨P, Q, hPQdet.1, hPQdet.2, hX_PQ⟩

private lemma rank1_preserver_classification {n : ℕ} (hn : 2 ≤ n)
    (h : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hr1 : ∀ A, IsRankLeOne A → IsRankLeOne (h A)) :
    ∃ P Q : Matrix (Fin n) (Fin n) ℝ, P.det ≠ 0 ∧ Q.det ≠ 0 ∧
      ((∀ X, h X = P * X * Q) ∨ (∀ X, h X = P * Xᵀ * Q)) := by
  have hli_row : ∀ i : Fin n, LinearIndependent ℝ (fun j : Fin n => h (Matrix.single i j 1)) := by
    intro i
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : ∑ j : Fin n, c j • Matrix.single i j (1 : ℝ) = 0 := by
      apply h.injective
      rw [map_sum, map_zero]
      simp only [map_smul]
      exact hc
    intro j
    have hij := congr_fun (congr_fun h0 i) j
    simp [Matrix.sum_apply, Matrix.single_apply] at hij
    exact hij
  have hr1_row : ∀ i : Fin n, ∀ c : Fin n → ℝ,
      IsRankLeOne (∑ j : Fin n, c j • h (Matrix.single i j 1)) := by
    intro i c
    have heq : ∑ j : Fin n, c j • h (Matrix.single i j 1) =
        h (Matrix.vecMulVec (Pi.single i 1) c) := by
      have hsum : ∑ j : Fin n, c j • h (Matrix.single i j 1) =
          h (∑ j : Fin n, c j • Matrix.single i j 1) := by
        rw [map_sum]; simp only [map_smul]
      rw [hsum]
      congr 1; ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.vecMulVec_apply,
        Pi.single_apply, smul_eq_mul]
      by_cases hai : a = i
      · subst hai
        rw [Finset.sum_eq_single b]
        · simp
        · intro k _ hkb; simp [hkb]
        · intro h; exact absurd (Finset.mem_univ b) h
      · rw [if_neg hai, zero_mul]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [Ne.symm hai]
    rw [heq]
    exact hr1 _ ((isRankLeOne_iff _).mpr ⟨Pi.single i 1, c, rfl⟩)
  have hdisj_row : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ →
      ∀ M, M ∈ Submodule.span ℝ (Set.range (fun j => h (Matrix.single i₁ j 1))) →
           M ∈ Submodule.span ℝ (Set.range (fun j => h (Matrix.single i₂ j 1))) → M = 0 := by
    intro i₁ i₂ hne M hM1 hM2
    rw [Submodule.mem_span_range_iff_exists_fun] at hM1 hM2
    obtain ⟨c₁, hc₁⟩ := hM1
    obtain ⟨c₂, hc₂⟩ := hM2
    have hpre : ∑ j : Fin n, c₁ j • Matrix.single i₁ j (1 : ℝ) =
        ∑ j : Fin n, c₂ j • Matrix.single i₂ j (1 : ℝ) := by
      apply h.injective
      rw [map_sum, map_sum]
      simp only [map_smul]
      exact hc₁.trans hc₂.symm
    have hc10 : ∀ j : Fin n, c₁ j = 0 := by
      intro j
      have hij := congr_fun (congr_fun hpre i₁) j
      simp [Matrix.sum_apply, Matrix.single_apply, hne.symm] at hij
      exact hij
    rw [← hc₁]; simp [hc10]
  have hdich : ∀ i : Fin n,
      (∃ p : Fin n → ℝ, p ≠ 0 ∧ ∀ j : Fin n, ∃ q : Fin n → ℝ,
        h (Matrix.single i j 1) = Matrix.vecMulVec p q) ∨
      (∃ q : Fin n → ℝ, q ≠ 0 ∧ ∀ j : Fin n, ∃ p : Fin n → ℝ,
        h (Matrix.single i j 1) = Matrix.vecMulVec p q) :=
    fun i => rank1_subspace_dichotomy hn _ (hli_row i) (hr1_row i)
  let i0 : Fin n := ⟨0, by omega⟩
  rcases hdich i0 with ⟨p0, hp0, hrow0⟩ | ⟨q0, hq0, hcol0⟩
  · have hall : ∀ i : Fin n, ∃ p : Fin n → ℝ, p ≠ 0 ∧ ∀ j : Fin n, ∃ q : Fin n → ℝ,
        h (Matrix.single i j 1) = Matrix.vecMulVec p q := by
      intro i
      by_cases hi : i = i0
      · subst hi; exact ⟨p0, hp0, hrow0⟩
      rcases hdich i with h1 | ⟨qi, hqi, hcoli⟩
      · exact h1
      · exfalso
        have hmem1 : Matrix.vecMulVec p0 qi ∈
            Submodule.span ℝ (Set.range (fun j => h (Matrix.single i0 j 1))) :=
          row_span_eq_vecMulVec hp0 _ (hli_row i0) hrow0 qi
        have hmem2 : Matrix.vecMulVec p0 qi ∈
            Submodule.span ℝ (Set.range (fun j => h (Matrix.single i j 1))) :=
          col_span_eq_vecMulVec hqi _ (hli_row i) hcoli p0
        have hz := hdisj_row i0 i (Ne.symm hi) _ hmem1 hmem2
        have hexp : ∃ a, p0 a ≠ 0 := by by_contra h'; push Not at h'; exact hp0 (funext h')
        have hexq : ∃ b, qi b ≠ 0 := by by_contra h'; push Not at h'; exact hqi (funext h')
        obtain ⟨a, ha⟩ := hexp; obtain ⟨b, hb⟩ := hexq
        have hab := congr_fun (congr_fun hz a) b
        simp only [Matrix.vecMulVec_apply, Matrix.zero_apply] at hab
        exact mul_ne_zero ha hb hab
    obtain ⟨P, Q, hP, hQ, hPQ⟩ := rank1_preserver_row_type hn h hr1 hall
    exact ⟨P, Q, hP, hQ, Or.inl hPQ⟩
  · -- All rows are Col-type! Compose h with transpose on the left: h' X = (h X)ᵀ
    let transEquiv : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      { toFun := Matrix.transpose
        invFun := Matrix.transpose
        left_inv := Matrix.transpose_transpose
        right_inv := Matrix.transpose_transpose
        map_add' := Matrix.transpose_add
        map_smul' := fun c X => Matrix.transpose_smul c X }
    let h' : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ := h.trans transEquiv
    have hr1' : ∀ A, IsRankLeOne A → IsRankLeOne (h' A) := by
      intro A hA i₁ i₂ j₁ j₂
      have := hr1 A hA j₁ j₂ i₁ i₂
      change (h A) j₁ i₁ * (h A) j₂ i₂ = (h A) j₂ i₁ * (h A) j₁ i₂
      linarith
    have hall' : ∀ i : Fin n, ∃ p : Fin n → ℝ, p ≠ 0 ∧ ∀ j : Fin n, ∃ q : Fin n → ℝ,
        h' (Matrix.single i j 1) = Matrix.vecMulVec p q := by
      intro i
      have hci : ∃ q : Fin n → ℝ, q ≠ 0 ∧ ∀ j : Fin n, ∃ p : Fin n → ℝ,
          h (Matrix.single i j 1) = Matrix.vecMulVec p q := by
        by_cases hi : i = i0
        · subst hi; exact ⟨q0, hq0, hcol0⟩
        rcases hdich i with ⟨pi, hpi, hrowi⟩ | h2
        · exfalso
          have hmem1 : Matrix.vecMulVec pi q0 ∈
              Submodule.span ℝ (Set.range (fun j => h (Matrix.single i0 j 1))) :=
            col_span_eq_vecMulVec hq0 _ (hli_row i0) hcol0 pi
          have hmem2 : Matrix.vecMulVec pi q0 ∈
              Submodule.span ℝ (Set.range (fun j => h (Matrix.single i j 1))) :=
            row_span_eq_vecMulVec hpi _ (hli_row i) hrowi q0
          have hz := hdisj_row i0 i (Ne.symm hi) _ hmem1 hmem2
          have hexp : ∃ a, pi a ≠ 0 := by by_contra h'; push Not at h'; exact hpi (funext h')
          have hexq : ∃ b, q0 b ≠ 0 := by by_contra h'; push Not at h'; exact hq0 (funext h')
          obtain ⟨a, ha⟩ := hexp; obtain ⟨b, hb⟩ := hexq
          have hab := congr_fun (congr_fun hz a) b
          simp only [Matrix.vecMulVec_apply, Matrix.zero_apply] at hab
          exact mul_ne_zero ha hb hab
        · exact h2
      obtain ⟨qi, hqi, hqi_col⟩ := hci
      refine ⟨qi, hqi, fun j => ?_⟩
      obtain ⟨pij, hpij⟩ := hqi_col j
      refine ⟨pij, ?_⟩
      change (h (Matrix.single i j 1))ᵀ = Matrix.vecMulVec qi pij
      rw [hpij]; ext a b; simp [Matrix.vecMulVec_apply, mul_comm]
    obtain ⟨P, Q, hP, hQ, hPQ⟩ := rank1_preserver_row_type hn h' hr1' hall'
    refine ⟨Qᵀ, Pᵀ, by rwa [Matrix.det_transpose], by rwa [Matrix.det_transpose], Or.inr ?_⟩
    intro X
    have h1 := congrArg Matrix.transpose (hPQ X)
    change (h X)ᵀᵀ = (P * X * Q)ᵀ at h1
    rw [Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mul_assoc] at h1
    exact h1



/-! ### Final assembly: dualization and necessity for n ≥ 2 -/

private lemma necessity_ge_two {n : ℕ} (hn : 2 ≤ n)
    (f : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hf : ∀ B : Matrix (Fin n) (Fin n) ℝ, Hurwitz (f B) ↔ Hurwitz B) :
    ∃ (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
      0 < c ∧ A.det ≠ 0 ∧
        ((∀ B : Matrix (Fin n) (Fin n) ℝ, f B = c • (A⁻¹ * B * A)) ∨
         (∀ B : Matrix (Fin n) (Fin n) ℝ, f B = c • (A⁻¹ * B.transpose * A))) := by
  obtain ⟨c, hc, hf1⟩ := map_one_eq_smul hn f hf
  have hcne : c ≠ 0 := ne_of_gt hc
  let g : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun B => c⁻¹ • f B
      invFun := fun B => f.symm (c • B)
      left_inv := fun B => by simp [smul_smul, mul_inv_cancel₀ hcne]
      right_inv := fun B => by simp [smul_smul, inv_mul_cancel₀ hcne]
      map_add' := fun B₁ B₂ => by simp [map_add, smul_add]
      map_smul' := fun r B => by simp only [map_smul]; exact smul_comm c⁻¹ r (f B) }
  have hg1 : g 1 = 1 := by
    change c⁻¹ • f 1 = 1
    rw [hf1, smul_smul, inv_mul_cancel₀ hcne, one_smul]
  have hg_hurw : ∀ B : Matrix (Fin n) (Fin n) ℝ, Hurwitz (g B) ↔ Hurwitz B := fun B => by
    change Hurwitz (c⁻¹ • f B) ↔ Hurwitz B
    rw [hurwitz_smul (inv_pos.mpr hc), hf B]
  have hspec : ∀ B : Matrix (Fin n) (Fin n) ℝ, specAbsc (g B) = specAbsc B :=
    specAbsc_preserve g hg1 hg_hurw
  have htrace : ∀ B : Matrix (Fin n) (Fin n) ℝ, (g B).trace = B.trace :=
    trace_g_eq_trace hn g hg1 hspec
  obtain ⟨h, hh_tr, hh_r1⟩ := rank1_preserver_of_specAbsc_trace hn g hspec htrace
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := rank1_preserver_classification hn h (fun A hA => (hh_r1 A).mpr hA)
  have huP : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have huQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
  have htr_single : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n),
      (Matrix.single j i (1 : ℝ) * M).trace = M i j := fun M i j => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hkj
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [hkj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hA_det : (P⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hP
  have hA_inv : (P⁻¹)⁻¹ = P := Matrix.nonsing_inv_nonsing_inv P huP
  have hf_of_g : ∀ B : Matrix (Fin n) (Fin n) ℝ, f B = c • g B := fun B => by
    change f B = c • (c⁻¹ • f B)
    rw [smul_smul, mul_inv_cancel₀ hcne, one_smul]
  refine ⟨c, P⁻¹, hc, hA_det, ?_⟩
  rcases hPQ with hform | hform
  · left
    have hQgP : ∀ B : Matrix (Fin n) (Fin n) ℝ, Q * g B * P = B := by
      intro B
      ext i j
      have h1 := hh_tr (Matrix.single j i (1 : ℝ)) B
      rw [hform] at h1
      have hcyc : (P * Matrix.single j i (1 : ℝ) * Q * g B).trace =
          (Matrix.single j i (1 : ℝ) * (Q * g B * P)).trace := by
        calc (P * Matrix.single j i (1 : ℝ) * Q * g B).trace
            = (P * (Matrix.single j i (1 : ℝ) * (Q * g B))).trace := by simp only [Matrix.mul_assoc]
          _ = (Matrix.single j i (1 : ℝ) * (Q * g B) * P).trace := Matrix.trace_mul_comm _ _
          _ = (Matrix.single j i (1 : ℝ) * (Q * g B * P)).trace := by simp only [Matrix.mul_assoc]
      rw [hcyc, htr_single, htr_single] at h1
      exact h1.symm
    have hQP1 : Q * P = 1 := by
      have h1 := hQgP 1
      rwa [hg1, Matrix.mul_one] at h1
    have hQinv : Q⁻¹ = P := Matrix.inv_eq_right_inv hQP1
    intro B
    rw [hf_of_g B, hA_inv]
    congr 1
    calc g B = (Q⁻¹ * Q) * g B * (P * P⁻¹) := by
          rw [Matrix.nonsing_inv_mul Q huQ, Matrix.mul_nonsing_inv P huP, Matrix.one_mul, Matrix.mul_one]
      _ = Q⁻¹ * (Q * g B * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Q⁻¹ * B * P⁻¹ := by rw [hQgP B]
      _ = P * B * P⁻¹ := by rw [hQinv]
  · right
    have hQgP : ∀ B : Matrix (Fin n) (Fin n) ℝ, Q * g B * P = Bᵀ := by
      intro B
      have hT : (Q * g B * P)ᵀ = B := by
        ext i j
        have h1 := hh_tr (Matrix.single j i (1 : ℝ)) B
        rw [hform] at h1
        have hcyc : (P * (Matrix.single j i (1 : ℝ))ᵀ * Q * g B).trace =
            (Matrix.single j i (1 : ℝ) * (Q * g B * P)ᵀ).trace := by
          have h2 : (P * (Matrix.single j i (1 : ℝ))ᵀ * Q * g B).trace =
              ((Matrix.single j i (1 : ℝ))ᵀ * (Q * g B * P)).trace := by
            calc (P * (Matrix.single j i (1 : ℝ))ᵀ * Q * g B).trace
                = (P * ((Matrix.single j i (1 : ℝ))ᵀ * (Q * g B))).trace := by simp only [Matrix.mul_assoc]
              _ = ((Matrix.single j i (1 : ℝ))ᵀ * (Q * g B) * P).trace := Matrix.trace_mul_comm _ _
              _ = ((Matrix.single j i (1 : ℝ))ᵀ * (Q * g B * P)).trace := by simp only [Matrix.mul_assoc]
          rw [h2]
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
          rw [Finset.sum_comm]
        rw [hcyc, htr_single, htr_single] at h1
        exact h1.symm
      simpa [Matrix.transpose_transpose] using congrArg Matrix.transpose hT
    have hQP1 : Q * P = 1 := by
      have h1 := hQgP 1
      rwa [hg1, Matrix.mul_one, Matrix.transpose_one] at h1
    have hQinv : Q⁻¹ = P := Matrix.inv_eq_right_inv hQP1
    intro B
    rw [hf_of_g B, hA_inv]
    congr 1
    calc g B = (Q⁻¹ * Q) * g B * (P * P⁻¹) := by
          rw [Matrix.nonsing_inv_mul Q huQ, Matrix.mul_nonsing_inv P huP, Matrix.one_mul, Matrix.mul_one]
      _ = Q⁻¹ * (Q * g B * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Q⁻¹ * Bᵀ * P⁻¹ := by rw [hQgP B]
      _ = P * Bᵀ * P⁻¹ := by rw [hQinv]

end OMA.P_mo_453589

theorem OMA.solution : type_of% @OMA.S_mo_453589.main := by
  intro n hn f
  constructor
  · intro hf
    by_cases hn1 : n = 1
    · subst hn1; exact OMA.P_mo_453589.main_n_eq_one f hf
    · exact OMA.P_mo_453589.necessity_ge_two (by omega) f hf
  · rintro ⟨c, A, hc, hA, hform⟩
    exact OMA.P_mo_453589.sufficiency f c A hc hA hform

