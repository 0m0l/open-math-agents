import OMAStatements.S_mo_303432

open OMA.S_mo_303432
open Matrix

namespace OMA.P_mo_303432

/-! ### Part 1: SL₄(ℂ) has no nontrivial normal unipotent subgroup -/

lemma trace_eq_zero_of_isNilpotent {M : Mat4} (hM : IsNilpotent M) : M.trace = 0 :=
  (Matrix.isNilpotent_trace_of_isNilpotent hM).eq_zero

lemma exists_vec_mulVec_ne_zero {M : Mat4} (hM : M ≠ 0) : ∃ v : Fin 4 → ℂ, M *ᵥ v ≠ 0 := by
  by_contra h
  push_neg at h
  apply hM
  ext i j
  have hv := congr_fun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hv

lemma exists_v_w_of_isNilpotent_ne_zero {N : Mat4} (hN0 : N ≠ 0) (hNil : IsNilpotent N) :
    ∃ v w : Fin 4 → ℂ, w ≠ 0 ∧ N *ᵥ v = w ∧ N *ᵥ w = 0 := by
  obtain ⟨v₀, hv₀⟩ := exists_vec_mulVec_ne_zero hN0
  obtain ⟨r, hr⟩ := hNil
  have hex : ∃ m : ℕ, (N ^ (m + 1)) *ᵥ v₀ = 0 := ⟨r, by simp [pow_succ, hr]⟩
  let m := Nat.find hex
  have hm_zero : (N ^ (m + 1)) *ᵥ v₀ = 0 := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm_eq, zero_add, pow_one] at hm_zero
    exact hv₀ hm_zero
  have hm_prev : (N ^ m) *ᵥ v₀ ≠ 0 := by
    have hlt : m - 1 < m := Nat.sub_lt hm_pos zero_lt_one
    have := Nat.find_min hex hlt
    rwa [Nat.sub_add_cancel hm_pos] at this
  refine ⟨(N ^ (m - 1)) *ᵥ v₀, (N ^ m) *ᵥ v₀, hm_prev, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, ← pow_succ', Nat.sub_add_cancel hm_pos]
  · rw [Matrix.mulVec_mulVec, ← pow_succ']
    exact hm_zero

lemma linearIndependent_two_of_nil {N : Mat4} {v w : Fin 4 → ℂ}
    (hw : w ≠ 0) (hNv : N *ᵥ v = w) (hNw : N *ᵥ w = 0) :
    LinearIndependent ℂ ![v, w] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : g 0 • v + g 1 • w = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have h1 : N *ᵥ (g 0 • v + g 1 • w) = 0 := by rw [h0, Matrix.mulVec_zero]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hNv, hNw, smul_zero, add_zero] at h1
  have hg0 : g 0 = 0 := by
    rcases smul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h hw
  have hg1 : g 1 = 0 := by
    rw [hg0, zero_smul, zero_add] at h0
    rcases smul_eq_zero.mp h0 with h | h
    · exact h
    · exact absurd h hw
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

lemma exists_conj_N_standard {N : Mat4} (hN0 : N ≠ 0) (hNil : IsNilpotent N) :
    ∃ P : GL (Fin 4) ℂ,
      let N' : Mat4 := ((P⁻¹ : GL (Fin 4) ℂ) : Mat4) * N * (P : Mat4)
      (∀ i : Fin 4, N' i 0 = if i = 1 then 1 else 0) ∧
      (∀ i : Fin 4, N' i 1 = 0) := by
  obtain ⟨v, w, hw, hNv, hNw⟩ := exists_v_w_of_isNilpotent_ne_zero hN0 hNil
  have hli := linearIndependent_two_of_nil hw hNv hNw
  let S : Submodule ℂ (Fin 4 → ℂ) := Submodule.span ℂ (Set.range ![v, w])
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let bS : Module.Basis (Fin 2) ℂ S :=
    Module.Basis.span hli
  have hdimS : Module.finrank ℂ S = 2 := by
    rw [Module.finrank_eq_card_basis bS, Fintype.card_fin]
  have hdimT : Module.finrank ℂ T = 2 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hST
    rw [Module.finrank_fin_fun, hdimS] at hsum
    omega
  let bT0 := Module.finBasisOfFinrankEq ℂ T hdimT
  let bSum : Module.Basis (Fin 2 ⊕ Fin 2) ℂ (Fin 4 → ℂ) :=
    (Module.Basis.prod bS bT0).map (Submodule.prodEquivOfIsCompl S T hST)
  let eFin : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let b : Module.Basis (Fin 4) ℂ (Fin 4 → ℂ) := bSum.reindex eFin
  have hb0 : b 0 = v := by
    dsimp only [b]
    rw [Module.Basis.reindex_apply]
    have h0 : eFin.symm (0 : Fin 4) = Sum.inl 0 := by decide
    rw [h0]
    simp [bSum, bS]
    rw [Module.Basis.span_apply]
    rfl
  have hb1 : b 1 = w := by
    dsimp only [b]
    rw [Module.Basis.reindex_apply]
    have h1 : eFin.symm (1 : Fin 4) = Sum.inl 1 := by decide
    rw [h1]
    simp [bSum, bS]
    rw [Module.Basis.span_apply]
    rfl
  let Pmat : Mat4 := (Pi.basisFun ℂ (Fin 4)).toMatrix b
  have hPunit : IsUnit Pmat.det := by
    have hinv : Pmat * b.toMatrix (Pi.basisFun ℂ (Fin 4)) = 1 :=
      Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ (Fin 4)) b
    have hdet : Pmat.det * (b.toMatrix (Pi.basisFun ℂ (Fin 4))).det = 1 := by
      rw [← Matrix.det_mul, hinv, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, zero_mul] at hdet; exact zero_ne_one hdet)
  let P : GL (Fin 4) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero Pmat (isUnit_iff_ne_zero.mp hPunit)
  refine ⟨P, ?_, ?_⟩
  · intro i
    have hcol0 : Pmat *ᵥ (Pi.single 0 1) = v := by
      ext k
      simp [Pmat, Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply, Pi.single_apply, hb0]
    have hcol1 : Pmat *ᵥ (Pi.single 1 1) = w := by
      ext k
      simp [Pmat, Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply, Pi.single_apply, hb1]
    have hPinv : ((P⁻¹ : GL (Fin 4) ℂ) : Mat4) * Pmat = 1 := by
      change ((P⁻¹ : GL (Fin 4) ℂ) : Mat4) * (P : Mat4) = 1
      rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]
      rfl
    have hmul : (((P⁻¹ : GL (Fin 4) ℂ) : Mat4) * N * Pmat) *ᵥ (Pi.single 0 1) = Pi.single 1 1 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcol0, hNv, ← hcol1,
        Matrix.mulVec_mulVec, hPinv, Matrix.one_mulVec]
    have hi := congr_fun hmul i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm, P] using hi
  · intro i
    have hcol1 : Pmat *ᵥ (Pi.single 1 1) = w := by
      ext k
      simp [Pmat, Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply, Pi.single_apply, hb1]
    have hmul : (((P⁻¹ : GL (Fin 4) ℂ) : Mat4) * N * Pmat) *ᵥ (Pi.single 1 1) = 0 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcol1, hNw, Matrix.mulVec_zero]
    have hi := congr_fun hmul i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, P] using hi

noncomputable def Qmat (t : ℂ) (ht : t ≠ 0) : SL4 :=
  ⟨!![0, -t, 0, 0; t⁻¹, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.det_fin_two,
      Fin.succAbove, ht]⟩

noncomputable def QmatInv (t : ℂ) : Mat4 :=
  !![0, t, 0, 0; -t⁻¹, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

lemma Qmat_mul_QmatInv (t : ℂ) (ht : t ≠ 0) :
    ((Qmat t ht : SL4) : Mat4) * QmatInv t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Qmat, QmatInv, Matrix.mul_apply, Fin.sum_univ_four, ht]

lemma Qmat_inv_eq (t : ℂ) (ht : t ≠ 0) :
    ((Qmat t ht)⁻¹ : SL4) = (QmatInv t : Mat4) := by
  have h1 : ((Qmat t ht : SL4) : Mat4) * ((Qmat t ht)⁻¹ : SL4) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
    rfl
  have h2 : ((Qmat t ht : SL4) : Mat4) * QmatInv t = 1 := Qmat_mul_QmatInv t ht
  have h3 : (((Qmat t ht)⁻¹ : SL4) : Mat4) * ((Qmat t ht : SL4) : Mat4) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
    rfl
  calc (((Qmat t ht)⁻¹ : SL4) : Mat4)
      = (((Qmat t ht)⁻¹ : SL4) : Mat4) * (((Qmat t ht : SL4) : Mat4) * QmatInv t) := by rw [h2, Matrix.mul_one]
    _ = ((((Qmat t ht)⁻¹ : SL4) : Mat4) * ((Qmat t ht : SL4) : Mat4)) * QmatInv t := by rw [Matrix.mul_assoc]
    _ = QmatInv t := by rw [h3, Matrix.one_mul]

lemma trace_Qmat_poly (N' : Mat4)
    (hc0 : ∀ i : Fin 4, N' i 0 = if i = 1 then 1 else 0)
    (hc1 : ∀ i : Fin 4, N' i 1 = 0)
    (t : ℂ) (ht : t ≠ 0) :
    t ^ 2 * (N' * ((Qmat t ht : SL4) : Mat4) * N' * QmatInv t).trace =
      -t ^ 4 +
      (N' 0 2 * N' 2 0 + N' 0 3 * N' 3 0) * t ^ 3 +
      (N' 2 2 * N' 2 2 + N' 2 3 * N' 3 2 + N' 3 2 * N' 2 3 + N' 3 3 * N' 3 3) * t ^ 2 +
      (-N' 1 2 * N' 2 1 - N' 1 3 * N' 3 1 + N' 0 2 * N' 2 1 + N' 0 3 * N' 3 1) * t +
      (N' 0 0 * N' 1 1) := by
  have h00 : N' 0 0 = 0 := by simpa using hc0 0
  have h10 : N' 1 0 = 1 := by simpa using hc0 1
  have h20 : N' 2 0 = 0 := by simpa using hc0 2
  have h30 : N' 3 0 = 0 := by simpa using hc0 3
  have h01 : N' 0 1 = 0 := hc1 0
  have h11 : N' 1 1 = 0 := hc1 1
  have h21 : N' 2 1 = 0 := hc1 2
  have h31 : N' 3 1 = 0 := hc1 3
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Qmat, QmatInv, Fin.sum_univ_four,
    h00, h10, h20, h30, h01, h11, h21, h31]
  field_simp [ht]
  ring

lemma part1_no_normal_unipotent :
    ∀ H : Subgroup SL4, H.Normal →
      (∀ g ∈ H, IsNilpotent ((g : Mat4) - 1)) → H = ⊥ := by
  intro H hNorm hNil
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  by_contra hg1
  let N : Mat4 := (g : Mat4) - 1
  have hN0 : N ≠ 0 := by
    intro h
    apply hg1
    apply Subtype.ext
    exact sub_eq_zero.mp h
  have hNnil : IsNilpotent N := hNil g hg
  obtain ⟨P, hN'0, hN'1⟩ := exists_conj_N_standard hN0 hNnil
  set N' : Mat4 := ((P⁻¹ : GL (Fin 4) ℂ) : Mat4) * N * (P : Mat4)
  have htrace_zero : ∀ (t : ℂ) (ht : t ≠ 0),
      (N' * ((Qmat t ht : SL4) : Mat4) * N' * QmatInv t).trace = 0 := by
    intro t ht
    let kmat : Mat4 := (P : Mat4) * ((Qmat t ht : SL4) : Mat4) * ((P⁻¹ : GL (Fin 4) ℂ) : Mat4)
    have hkdet : kmat.det = 1 := by
      have hPmul : (P : Mat4) * ((P⁻¹ : GL (Fin 4) ℂ) : Mat4) = 1 := by
        rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel]; rfl
      have hPdet : (P : Mat4).det * ((P⁻¹ : GL (Fin 4) ℂ) : Mat4).det = 1 := by
        rw [← Matrix.det_mul, hPmul, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_mul, (Qmat t ht).2, mul_one, hPdet]
    let k : SL4 := ⟨kmat, hkdet⟩
    have hkinv : ((k⁻¹ : SL4) : Mat4) =
        (P : Mat4) * QmatInv t * ((P⁻¹ : GL (Fin 4) ℂ) : Mat4) := by
      have hprod : kmat * ((P : Mat4) * QmatInv t * ((P⁻¹ : GL (Fin 4) ℂ) : Mat4)) = 1 := by
        have hPinv : ((P⁻¹ : GL (Fin 4) ℂ) : Mat4) * (P : Mat4) = 1 := by
          rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]; rfl
        have hPmul : (P : Mat4) * ((P⁻¹ : GL (Fin 4) ℂ) : Mat4) = 1 := by
          rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel]; rfl
        calc kmat * ((P : Mat4) * QmatInv t * ((P⁻¹ : GL (Fin 4) ℂ) : Mat4))
            = (P : Mat4) * ((Qmat t ht : SL4) : Mat4) * (((P⁻¹ : GL (Fin 4) ℂ) : Mat4) * (P : Mat4)) *
                QmatInv t * ((P⁻¹ : GL (Fin 4) ℂ) : Mat4) := by simp only [kmat, Matrix.mul_assoc]
          _ = (P : Mat4) * (((Qmat t ht : SL4) : Mat4) * QmatInv t) * ((P⁻¹ : GL (Fin 4) ℂ) : Mat4) := by
                rw [hPinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [Qmat_mul_QmatInv t ht, Matrix.mul_one, hPmul]
      have hkleft : ((k⁻¹ : SL4) : Mat4) * kmat = 1 := by
        change ((k⁻¹ : SL4) : Mat4) * (k : Mat4) = 1
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
      calc ((k⁻¹ : SL4) : Mat4)
          = ((k⁻¹ : SL4) : Mat4) * (kmat * ((P : Mat4) * QmatInv t * ((P⁻¹ : GL (Fin 4) ℂ) : Mat4))) := by
              rw [hprod, Matrix.mul_one]
        _ = (((k⁻¹ : SL4) : Mat4) * kmat) * ((P : Mat4) * QmatInv t * ((P⁻¹ : GL (Fin 4) ℂ) : Mat4)) := by
              simp only [kmat, Matrix.mul_assoc]
        _ = (P : Mat4) * QmatInv t * ((P⁻¹ : GL (Fin 4) ℂ) : Mat4) := by rw [hkleft, Matrix.one_mul]
    have hkg : k * g * k⁻¹ ∈ H := hNorm.conj_mem g hg k
    have hprodH : g * (k * g * k⁻¹) ∈ H := H.mul_mem hg hkg
    have htr0 : (((g * (k * g * k⁻¹) : SL4) : Mat4) - 1).trace = 0 :=
      trace_eq_zero_of_isNilpotent (hNil _ hprodH)
    have htrN : N.trace = 0 := trace_eq_zero_of_isNilpotent hNnil
    have htrK : (kmat * N * ((k⁻¹ : SL4) : Mat4)).trace = 0 := by
      have hk1 : ((k⁻¹ : SL4) : Mat4) * kmat = 1 := by
        change ((k⁻¹ : SL4) : Mat4) * (k : Mat4) = 1
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
      rw [Matrix.trace_mul_cycle, hk1, Matrix.one_mul, htrN]
    have hexpand : ((g * (k * g * k⁻¹) : SL4) : Mat4) - 1 =
        N + kmat * N * ((k⁻¹ : SL4) : Mat4) + N * (kmat * N * ((k⁻¹ : SL4) : Mat4)) := by
      have hgN : (g : Mat4) = 1 + N := by simp [N]
      have hk1 : kmat * ((k⁻¹ : SL4) : Mat4) = 1 := by
        change (k : Mat4) * ((k⁻¹ : SL4) : Mat4) = 1
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
      have hmid : kmat * (1 + N) * ((k⁻¹ : SL4) : Mat4) = 1 + kmat * N * ((k⁻¹ : SL4) : Mat4) := by
        rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hk1]
      simp only [Matrix.SpecialLinearGroup.coe_mul, hgN]
      change (1 + N) * (kmat * (1 + N) * ((k⁻¹ : SL4) : Mat4)) - 1 = _
      rw [hmid]
      noncomm_ring
    have htrNkN : (N * (kmat * N * ((k⁻¹ : SL4) : Mat4))).trace = 0 := by
      rw [hexpand, Matrix.trace_add, Matrix.trace_add, htrN, htrK, zero_add, zero_add] at htr0
      exact htr0
    have hconj : (N' * ((Qmat t ht : SL4) : Mat4) * N' * QmatInv t).trace =
        (N * (kmat * N * ((k⁻¹ : SL4) : Mat4))).trace := by
      have hPinv : ((P⁻¹ : GL (Fin 4) ℂ) : Mat4) * (P : Mat4) = 1 := by
        rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]; rfl
      have hPmul : (P : Mat4) * ((P⁻¹ : GL (Fin 4) ℂ) : Mat4) = 1 := by
        rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel]; rfl
      have h1 : N' * ((Qmat t ht : SL4) : Mat4) * N' * QmatInv t =
          ((P⁻¹ : GL (Fin 4) ℂ) : Mat4) * (N * (kmat * N * ((k⁻¹ : SL4) : Mat4))) * (P : Mat4) := by
        simp only [N', kmat, hkinv, Matrix.mul_assoc]
        simp only [← Matrix.mul_assoc ((P⁻¹ : GL (Fin 4) ℂ) : Mat4) (P : Mat4), hPinv,
          Matrix.one_mul, Matrix.mul_one]
      rw [h1, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hPmul, Matrix.one_mul]
    rw [hconj, htrNkN]
  have heq : ∀ (t : ℂ) (ht : t ≠ 0),
      -t ^ 4 +
      (N' 0 2 * N' 2 0 + N' 0 3 * N' 3 0) * t ^ 3 +
      (N' 2 2 * N' 2 2 + N' 2 3 * N' 3 2 + N' 3 2 * N' 2 3 + N' 3 3 * N' 3 3) * t ^ 2 +
      (-N' 1 2 * N' 2 1 - N' 1 3 * N' 3 1 + N' 0 2 * N' 2 1 + N' 0 3 * N' 3 1) * t +
      (N' 0 0 * N' 1 1) = 0 := by
    intro t ht
    rw [← trace_Qmat_poly N' hN'0 hN'1 t ht, htrace_zero t ht, mul_zero]
  have e1 := heq 1 (by norm_num)
  have e2 := heq 2 (by norm_num)
  have e3 := heq 3 (by norm_num)
  have e4 := heq 4 (by norm_num)
  have e5 := heq 5 (by norm_num)
  have h24 : (-24 : ℂ) = 0 := by
    linear_combination e5 - 4 * e4 + 6 * e3 - 4 * e2 + e1
  norm_num at h24

/-! ### Parts 2, 3, 4, 5: Symplectic form and moment map -/

lemma part2_omega_self : ∀ v : V, omega v v = 0 := by
  intro v
  simp [omega, skForm]

lemma part3_omega_nondeg : ∀ v : V, (∀ w, omega v w = 0) → v = 0 := by
  intro v hv
  ext i j
  · have h := hv (0, Matrix.of fun r c => if r = j ∧ c = i then (1 : ℂ) else 0)
    simp only [omega, skForm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.zero_mul, sub_zero,
      Matrix.trace, Matrix.diag] at h
    rw [Finset.sum_eq_single i] at h
    · simpa [Matrix.mul_apply, Matrix.of_apply, Finset.sum_ite_eq'] using h
    · intro b _ hbi
      simp [Matrix.mul_apply, Matrix.of_apply, hbi]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · have h := hv (Matrix.of fun r c => if r = j ∧ c = i then (1 : ℂ) else 0, 0)
    simp only [omega, skForm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_zero, zero_sub,
      Matrix.trace_neg, neg_eq_zero, Matrix.trace, Matrix.diag] at h
    rw [Finset.sum_eq_single j] at h
    · simpa [Matrix.mul_apply, Matrix.of_apply, Finset.sum_ite_eq'] using h
    · intro b _ hbj
      simp [Matrix.mul_apply, Matrix.of_apply, hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj

lemma part4_omega_invariant :
    ∀ (g : SL4) (v w : V),
      omega (cotangentRepresentation g v) (cotangentRepresentation g w) = omega v w := by
  intro g v w
  have hg : ((g⁻¹ : SL4) : Mat4) * (g : Mat4) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
  simp only [omega, skForm, cotangentRepresentation, cotangentAction, LinearMap.coe_mk,
    AddHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have h1 : (g : Mat4) * v.1 * (w.2 * ((g⁻¹ : SL4) : Mat4)) -
      (g : Mat4) * w.1 * (v.2 * ((g⁻¹ : SL4) : Mat4)) =
      (g : Mat4) * (v.1 * w.2 - w.1 * v.2) * ((g⁻¹ : SL4) : Mat4) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_cycle, hg, Matrix.one_mul]

lemma part5_moment_map :
    ∀ (A B : Mat4),
      (∀ X : Mat4, X.trace = 0 →
        (1 / 2 : ℂ) * omega (X * A, -(B * X)) (A, B) = 0) ↔
        ∃ lam : ℂ, A * B = lam • (1 : Mat4) := by
  intro A B
  have hsimp : ∀ X : Mat4, (1 / 2 : ℂ) * omega (X * A, -(B * X)) (A, B) = (X * (A * B)).trace := by
    intro X
    simp only [omega, skForm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_neg, sub_neg_eq_add,
      Matrix.trace_add]
    have hcyc : (A * (B * X)).trace = (X * (A * B)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [Matrix.mul_assoc, hcyc]
    ring
  simp_rw [hsimp]
  constructor
  · intro h
    have htr_single : ∀ (r c : Fin 4) (M : Mat4),
        (Matrix.single r c (1 : ℂ) * M).trace = M c r := by
      intro r c M
      rw [Matrix.trace, Finset.sum_eq_single r]
      · simp [Matrix.diag, Matrix.mul_apply, Matrix.single, Finset.sum_ite_eq']
      · intro b _ hbr
        simp [Matrix.diag, Matrix.mul_apply, Matrix.single, hbr.symm]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    refine ⟨(A * B) 0 0, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : i = 0
      · subst hi0; simp
      · have htr : (Matrix.single i i (1 : ℂ) - Matrix.single 0 0 (1 : ℂ)).trace = 0 := by
          simp [Matrix.trace, Matrix.diag, Matrix.single]
        have h0 := h _ htr
        rw [Matrix.sub_mul, Matrix.trace_sub, htr_single, htr_single, sub_eq_zero] at h0
        simpa using h0
    · have htr : (Matrix.single j i (1 : ℂ)).trace = 0 := by
        simp [Matrix.trace, Matrix.diag, Matrix.single, hij]
      have h0 := h _ htr
      rw [htr_single] at h0
      simpa [hij] using h0
  · rintro ⟨lam, hAB⟩ X hX
    rw [hAB, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hX, smul_zero]

/-! ### Part 6 Helpers: Smoothness and height of maximal ideals on localized polynomial rings -/

lemma height_ker_aeval : ∀ (n : ℕ) (a : Fin n → ℂ),
    (RingHom.ker (MvPolynomial.aeval a : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).toRingHom).height =
      (n : ℕ∞) := by
  intro n
  induction n with
  | zero =>
    intro a
    let e : MvPolynomial (Fin 0) ℂ ≃+* ℂ := (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).toRingEquiv
    have hker : RingHom.ker (MvPolynomial.aeval a : MvPolynomial (Fin 0) ℂ →ₐ[ℂ] ℂ).toRingHom = ⊥ := by
      rw [RingHom.ker_eq_bot_iff_eq_zero]
      intro p hp
      have hcomp : (MvPolynomial.aeval a : MvPolynomial (Fin 0) ℂ →ₐ[ℂ] ℂ) =
          (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).toAlgHom := by
        apply MvPolynomial.algHom_ext
        intro i
        exact Fin.elim0 i
      have hp' : (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)) p = 0 := by
        simpa [hcomp] using hp
      exact (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).injective (by simpa using hp')
    rw [hker, Ideal.height_bot]
    rfl
  | succ n ih =>
    intro a
    let eFin : Option (Fin n) ≃ Fin (n + 1) :=
      { toFun := fun o => Option.elim o (Fin.last n) Fin.castSucc
        invFun := fun i => Fin.lastCases none some i
        left_inv := fun o => by cases o <;> simp
        right_inv := fun i => by refine Fin.lastCases ?_ ?_ i <;> simp }
    let e : MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin n) ℂ) :=
      (MvPolynomial.renameEquiv ℂ eFin.symm).trans (MvPolynomial.optionEquivLeft ℂ (Fin n))
    let a' : Fin n → ℂ := fun i => a i.castSucc
    let ev : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval a
    let ev' : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval a'
    let P : Ideal (Polynomial (MvPolynomial (Fin n) ℂ)) :=
      (RingHom.ker ev.toRingHom).map e.toRingEquiv
    let p : Ideal (MvPolynomial (Fin n) ℂ) := RingHom.ker ev'.toRingHom
    have hsurj : Function.Surjective ev.toRingHom := fun c => ⟨MvPolynomial.C c, by simp [ev]⟩
    have hMaxEv : (RingHom.ker ev.toRingHom).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective ev.toRingHom hsurj
    have hMaxP : P.IsMaximal := Ideal.map_isMaximal_of_equiv e.toRingEquiv
    have hsurj' : Function.Surjective ev'.toRingHom := fun c => ⟨MvPolynomial.C c, by simp [ev']⟩
    have hMaxp : p.IsMaximal := RingHom.ker_isMaximal_of_surjective ev'.toRingHom hsurj'
    have hP_lies : P.LiesOver p := by
      constructor
      have hevC : ∀ q : MvPolynomial (Fin n) ℂ, ev (e.symm (Polynomial.C q)) = ev' q := by
        intro q
        have hcomp : ev.comp (e.symm.toAlgHom.comp (Polynomial.CAlgHom)) = ev' := by
          apply MvPolynomial.algHom_ext
          intro i
          simp [ev, ev', e, eFin, a', MvPolynomial.optionEquivLeft_symm_C_X]
        exact AlgHom.congr_fun hcomp q
      ext q
      simp only [Ideal.mem_comap, Polynomial.algebraMap_eq, P, p, RingHom.mem_ker]
      rw [Ideal.mem_map_iff_of_surjective e.toRingEquiv e.toRingEquiv.surjective]
      constructor
      · intro hq
        refine ⟨e.symm (Polynomial.C q), ?_, by simp⟩
        change ev (e.symm (Polynomial.C q)) = 0
        rw [hevC]
        exact hq
      · rintro ⟨x, hx, hxe⟩
        have hx' : x = e.symm (Polynomial.C q) := by
          apply e.injective
          simpa using hxe
        rw [hx'] at hx
        change ev (e.symm (Polynomial.C q)) = 0 at hx
        rwa [hevC] at hx
    have hht : P.height = p.height + 1 := Polynomial.height_eq_height_add_one p P
    have hmap : P.height = (RingHom.ker ev.toRingHom).height :=
      e.toRingEquiv.height_map (RingHom.ker ev.toRingHom)
    rw [← hmap, hht, ih a']
    simp

lemma chartPoint_of_algEquiv (s : invariants) (n : ℕ) (f : MvPolynomial (Fin n) ℂ)
    (a : Fin n → ℂ) (ha : MvPolynomial.eval a f ≠ 0)
    (iso : Localization.Away s ≃ₐ[ℂ] Localization.Away f) :
    ChartPointOfDimension s n := by
  let evPoly : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval a
  have hunit : IsUnit (evPoly f) := isUnit_iff_ne_zero.mpr (by simpa [evPoly] using ha)
  let evLoc : Localization.Away f →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom f hunit
  let e : Localization.Away s →ₐ[ℂ] ℂ := evLoc.comp iso.toAlgHom
  refine ⟨e, ?_, ?_, ?_⟩
  · have hSmPoly : Algebra.Smooth ℂ (MvPolynomial (Fin n) ℂ) := {}
    have hSmLoc : Algebra.Smooth (MvPolynomial (Fin n) ℂ) (Localization.Away f) :=
      Algebra.Smooth.of_isLocalization_Away f
    have hSmComp : Algebra.Smooth ℂ (Localization.Away f) := Algebra.Smooth.comp ℂ (MvPolynomial (Fin n) ℂ) _
    exact Algebra.Smooth.of_equiv iso.symm
  · have hsurj : Function.Surjective (e.toRingHom.comp (algebraMap invariants (Localization.Away s))) := by
      intro c
      refine ⟨algebraMap ℂ invariants c, ?_⟩
      change e (algebraMap invariants (Localization.Away s) (algebraMap ℂ invariants c)) = c
      rw [← IsScalarTower.algebraMap_apply ℂ invariants (Localization.Away s), AlgHom.commutes]
      rfl
    exact RingHom.ker_isMaximal_of_surjective _ hsurj
  · let kerE : Ideal (Localization.Away s) := RingHom.ker e.toRingHom
    let kerEvLoc : Ideal (Localization.Away f) := RingHom.ker evLoc.toRingHom
    have h1 : RingHom.ker (e.toRingHom.comp (algebraMap invariants (Localization.Away s))) =
        kerE.under invariants := by
      ext x; rfl
    rw [h1, IsLocalization.height_under (Submonoid.powers s) kerE]
    have h2 : kerE = kerEvLoc.comap iso.toRingEquiv := by
      ext x; rfl
    rw [h2, iso.toRingEquiv.height_comap kerEvLoc]
    rw [← IsLocalization.height_under (Submonoid.powers f) kerEvLoc]
    have h3 : kerEvLoc.under (MvPolynomial (Fin n) ℂ) = RingHom.ker evPoly.toRingHom := by
      ext x
      simp [kerEvLoc, Ideal.mem_comap, evLoc]
    rw [h3]
    exact height_ker_aeval n a

noncomputable def locAwaySubalgebraMap (x : invariants) :
    Localization.Away x →ₐ[ℂ] Localization.Away (x : MomentRing) :=
  IsLocalization.Away.liftAlgHom x
    (f := (IsScalarTower.toAlgHom ℂ MomentRing (Localization.Away (x : MomentRing))).comp invariants.val)
    (show IsUnit (((IsScalarTower.toAlgHom ℂ MomentRing (Localization.Away (x : MomentRing))).comp invariants.val) x)
      from IsLocalization.Away.algebraMap_isUnit (x : MomentRing))

@[simp]
lemma locAwaySubalgebraMap_algebraMap (x y : invariants) :
    locAwaySubalgebraMap x (algebraMap invariants (Localization.Away x) y) =
      algebraMap MomentRing (Localization.Away (x : MomentRing)) (y : MomentRing) := by
  unfold locAwaySubalgebraMap
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

lemma locAwaySubalgebraMap_injective (x : invariants) :
    Function.Injective (locAwaySubalgebraMap x) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨a, ⟨y, ⟨k, rfl⟩⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers x) z
  dsimp only at hz ⊢
  let xk : Submonoid.powers x := ⟨x ^ k, ⟨k, rfl⟩⟩
  let xkM : Submonoid.powers (x : MomentRing) := ⟨(x : MomentRing) ^ k, ⟨k, rfl⟩⟩
  have hmk : locAwaySubalgebraMap x (IsLocalization.mk' (Localization.Away x) a xk) =
      IsLocalization.mk' (Localization.Away (x : MomentRing)) (a : MomentRing) xkM := by
    rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul]
    have hpow : algebraMap MomentRing (Localization.Away (x : MomentRing)) (xkM : MomentRing) =
        locAwaySubalgebraMap x (algebraMap invariants (Localization.Away x) (xk : invariants)) := by
      rw [locAwaySubalgebraMap_algebraMap]
      rfl
    rw [hpow, ← map_mul, IsLocalization.mk'_spec, locAwaySubalgebraMap_algebraMap]
  change locAwaySubalgebraMap x (IsLocalization.mk' (Localization.Away x) a xk) = 0 at hz
  change IsLocalization.mk' (Localization.Away x) a xk = 0
  rw [hmk] at hz
  rw [IsLocalization.mk'_eq_zero_iff] at hz ⊢
  obtain ⟨⟨c, ⟨m, hm⟩⟩, hcm⟩ := hz
  refine ⟨⟨x ^ m, ⟨m, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  simpa [← hm] using hcm

lemma moment_eq_in_ring :
    genericA.map takeClass * genericB.map takeClass =
      takeClass (MvPolynomial.X .scalar) • (1 : Matrix (Fin 4) (Fin 4) MomentRing) := by
  ext i j
  have hmem : momentEquation i j ∈ momentIdeal :=
    Ideal.subset_span ⟨(i, j), rfl⟩
  have hzero : takeClass (momentEquation i j) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  have hmap : (momentEquation.map takeClass) i j = 0 := hzero
  rw [momentEquation, Matrix.map_sub takeClass (map_sub takeClass), Matrix.map_mul] at hmap
  have hsc : ((MvPolynomial.X Coordinate.scalar : Polynomials) • (1 : Matrix (Fin 4) (Fin 4) Polynomials)).map takeClass =
      takeClass (MvPolynomial.X .scalar) • (1 : Matrix (Fin 4) (Fin 4) MomentRing) := by
    ext r c
    by_cases hrc : r = c <;> simp [hrc]
  rw [hsc] at hmap
  exact sub_eq_zero.mp hmap

lemma evaluate_genericA {S : Type*} [CommRing S] [Algebra ℂ S] (p : MomentPoint S) (i j : Fin 4) :
    evaluate p (takeClass (genericA i j)) = p.A i j := by
  change Ideal.Quotient.lift momentIdeal (MvPolynomial.aeval (val p)).toRingHom _
    (Ideal.Quotient.mk momentIdeal (genericA i j)) = p.A i j
  rw [Ideal.Quotient.lift_mk]
  simp [genericA, val]

lemma evaluate_genericB {S : Type*} [CommRing S] [Algebra ℂ S] (p : MomentPoint S) (i j : Fin 4) :
    evaluate p (takeClass (genericB i j)) = p.B i j := by
  change Ideal.Quotient.lift momentIdeal (MvPolynomial.aeval (val p)).toRingHom _
    (Ideal.Quotient.mk momentIdeal (genericB i j)) = p.B i j
  rw [Ideal.Quotient.lift_mk]
  simp [genericB, val]

lemma evaluate_scalar {S : Type*} [CommRing S] [Algebra ℂ S] (p : MomentPoint S) :
    evaluate p (takeClass (MvPolynomial.X .scalar)) = p.lam0 := by
  change Ideal.Quotient.lift momentIdeal (MvPolynomial.aeval (val p)).toRingHom _
    (Ideal.Quotient.mk momentIdeal (MvPolynomial.X .scalar)) = p.lam0
  rw [Ideal.Quotient.lift_mk]
  simp [val]

lemma momentRing_algHom_ext {S : Type*} [CommRing S] [Algebra ℂ S]
    (f g : MomentRing →ₐ[ℂ] S)
    (hA : ∀ i j, f (takeClass (genericA i j)) = g (takeClass (genericA i j)))
    (hB : ∀ i j, f (takeClass (genericB i j)) = g (takeClass (genericB i j)))
    (hS : f (takeClass (MvPolynomial.X .scalar)) = g (takeClass (MvPolynomial.X .scalar))) :
    f = g := by
  apply Ideal.Quotient.algHom_ext ℂ
  apply MvPolynomial.algHom_ext
  intro c
  cases c with
  | a i j => exact hA i j
  | b i j => exact hB i j
  | scalar => exact hS

/-! ### Part 6a: Dimension 2 chart (inverting λ) -/

noncomputable def scalarInv : invariants :=
  ⟨takeClass (MvPolynomial.X .scalar), fun S _ _ p g => by
    rw [evaluate_scalar, evaluate_scalar]; rfl⟩

noncomputable def detAInv : invariants :=
  ⟨(genericA.map takeClass).det, fun S _ _ p g => by
    have hmap : ∀ q : MomentPoint S,
        evaluate q (genericA.map takeClass).det = q.A.det := by
      intro q
      change (evaluate q).toRingHom (genericA.map takeClass).det = q.A.det
      rw [RingHom.map_det (evaluate q).toRingHom]
      congr 1
      ext i j
      exact evaluate_genericA q i j
    rw [hmap, hmap]
    simp [MomentPoint.act, Matrix.det_mul, g.2]⟩

noncomputable def detBInv : invariants :=
  ⟨(genericB.map takeClass).det, fun S _ _ p g => by
    have hmap : ∀ q : MomentPoint S,
        evaluate q (genericB.map takeClass).det = q.B.det := by
      intro q
      change (evaluate q).toRingHom (genericB.map takeClass).det = q.B.det
      rw [RingHom.map_det (evaluate q).toRingHom]
      congr 1
      ext i j
      exact evaluate_genericB q i j
    rw [hmap, hmap]
    change (p.B * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 4) S) : Matrix (Fin 4) (Fin 4) S)).det = p.B.det
    rw [Matrix.det_mul, g⁻¹.2, mul_one]⟩

lemma detA_mul_detB_eq_scalar_pow4 : detAInv * detBInv = scalarInv ^ 4 := by
  apply Subtype.ext
  change (genericA.map takeClass).det * (genericB.map takeClass).det =
    (takeClass (MvPolynomial.X .scalar)) ^ 4
  rw [← Matrix.det_mul, moment_eq_in_ring, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin]

/-! ### Part 6b: Dimension 8 chart (inverting det C₂₁) -/

noncomputable def genericC : Matrix (Fin 4) (Fin 4) MomentRing :=
  genericB.map takeClass * genericA.map takeClass

lemma genericC_mem_invariants (i j : Fin 4) : genericC i j ∈ invariants := by
  intro S _ _ p g
  have hmap : ∀ q : MomentPoint S, evaluate q (genericC i j) = (q.B * q.A) i j := by
    intro q
    simp only [genericC, Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [evaluate_genericB, evaluate_genericA]
  rw [hmap, hmap]
  simp only [MomentPoint.act]
  have hg : ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 4) S) : Matrix (Fin 4) (Fin 4) S) *
      (g : Matrix (Fin 4) (Fin 4) S) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
  have hBA : (p.B * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 4) S) : Matrix (Fin 4) (Fin 4) S)) *
      ((g : Matrix (Fin 4) (Fin 4) S) * p.A) = p.B * p.A := by
    calc (p.B * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 4) S) : Matrix (Fin 4) (Fin 4) S)) *
          ((g : Matrix (Fin 4) (Fin 4) S) * p.A)
        = p.B * (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 4) S) : Matrix (Fin 4) (Fin 4) S) *
            (g : Matrix (Fin 4) (Fin 4) S)) * p.A := by simp only [Matrix.mul_assoc]
      _ = p.B * p.A := by rw [hg, Matrix.mul_one]
  exact congrFun (congrFun hBA i) j

noncomputable def CInv (i j : Fin 4) : invariants :=
  ⟨genericC i j, genericC_mem_invariants i j⟩

noncomputable def C11Inv : Matrix (Fin 2) (Fin 2) invariants :=
  fun i j => CInv (i.castAdd 2) (j.castAdd 2)

noncomputable def C21Inv : Matrix (Fin 2) (Fin 2) invariants :=
  fun i j => CInv (i.natAdd 2) (j.castAdd 2)

noncomputable def tInv : invariants := C21Inv.det

lemma eval_CInv {S : Type*} [CommRing S] [Algebra ℂ S] (p : MomentPoint S) (i j : Fin 4) :
    evaluate p (CInv i j : MomentRing) = (p.B * p.A) i j := by
  simp only [CInv, genericC, Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [evaluate_genericB, evaluate_genericA]

def blk11 {R : Type*} (M : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 2) (Fin 2) R :=
  fun i j => M (i.castAdd 2) (j.castAdd 2)

def blk12 {R : Type*} (M : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 2) (Fin 2) R :=
  fun i j => M (i.castAdd 2) (j.natAdd 2)

def blk21 {R : Type*} (M : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 2) (Fin 2) R :=
  fun i j => M (i.natAdd 2) (j.castAdd 2)

def blk22 {R : Type*} (M : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 2) (Fin 2) R :=
  fun i j => M (i.natAdd 2) (j.natAdd 2)

abbrev e22 : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv

def from2x2 {R : Type*} (M11 M12 M21 M22 : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  (Matrix.fromBlocks M11 M12 M21 M22).submatrix e22.symm e22.symm

@[simp]
lemma blk11_zero {R : Type*} [Zero R] : blk11 (0 : Matrix (Fin 4) (Fin 4) R) = 0 := rfl

@[simp]
lemma blk12_zero {R : Type*} [Zero R] : blk12 (0 : Matrix (Fin 4) (Fin 4) R) = 0 := rfl

@[simp]
lemma blk21_zero {R : Type*} [Zero R] : blk21 (0 : Matrix (Fin 4) (Fin 4) R) = 0 := rfl

@[simp]
lemma e22_symm_castAdd (k : Fin 2) : e22.symm (k.castAdd 2) = Sum.inl k :=
  e22.symm_apply_eq.mpr rfl

@[simp]
lemma e22_symm_natAdd (k : Fin 2) : e22.symm (k.natAdd 2) = Sum.inr k :=
  e22.symm_apply_eq.mpr rfl

@[simp]
lemma blk11_from2x2 {R : Type*} (M11 M12 M21 M22 : Matrix (Fin 2) (Fin 2) R) :
    blk11 (from2x2 M11 M12 M21 M22) = M11 := by
  ext i j
  simp only [blk11, from2x2, Matrix.submatrix_apply, e22_symm_castAdd, Matrix.fromBlocks_apply₁₁]

@[simp]
lemma blk12_from2x2 {R : Type*} (M11 M12 M21 M22 : Matrix (Fin 2) (Fin 2) R) :
    blk12 (from2x2 M11 M12 M21 M22) = M12 := by
  ext i j
  simp only [blk12, from2x2, Matrix.submatrix_apply, e22_symm_castAdd, e22_symm_natAdd,
    Matrix.fromBlocks_apply₁₂]

@[simp]
lemma blk21_from2x2 {R : Type*} (M11 M12 M21 M22 : Matrix (Fin 2) (Fin 2) R) :
    blk21 (from2x2 M11 M12 M21 M22) = M21 := by
  ext i j
  simp only [blk21, from2x2, Matrix.submatrix_apply, e22_symm_castAdd, e22_symm_natAdd,
    Matrix.fromBlocks_apply₂₁]

@[simp]
lemma blk22_from2x2 {R : Type*} (M11 M12 M21 M22 : Matrix (Fin 2) (Fin 2) R) :
    blk22 (from2x2 M11 M12 M21 M22) = M22 := by
  ext i j
  simp only [blk22, from2x2, Matrix.submatrix_apply, e22_symm_natAdd, Matrix.fromBlocks_apply₂₂]

lemma from2x2_map {R S : Type*} (f : R → S) (M11 M12 M21 M22 : Matrix (Fin 2) (Fin 2) R) :
    (from2x2 M11 M12 M21 M22).map f =
      from2x2 (M11.map f) (M12.map f) (M21.map f) (M22.map f) := by
  ext i j
  simp only [Matrix.map_apply, from2x2, Matrix.submatrix_apply]
  cases h1 : e22.symm i <;> cases h2 : e22.symm j <;> rfl

lemma from2x2_zero {R : Type*} [Zero R] :
    from2x2 (0 : Matrix (Fin 2) (Fin 2) R) 0 0 0 = 0 := by
  ext i j
  simp only [from2x2, Matrix.submatrix_apply, Matrix.zero_apply]
  cases e22.symm i <;> cases e22.symm j <;> rfl

lemma from2x2_mul {R : Type*} [CommRing R]
    (A11 A12 A21 A22 B11 B12 B21 B22 : Matrix (Fin 2) (Fin 2) R) :
    from2x2 A11 A12 A21 A22 * from2x2 B11 B12 B21 B22 =
      from2x2 (A11 * B11 + A12 * B21) (A11 * B12 + A12 * B22)
              (A21 * B11 + A22 * B21) (A21 * B12 + A22 * B22) := by
  unfold from2x2
  rw [← Matrix.fromBlocks_multiply, Matrix.submatrix_mul_equiv _ _ _ e22.symm]

lemma from2x2_det_upper {R : Type*} [CommRing R] (A11 A12 A22 : Matrix (Fin 2) (Fin 2) R) :
    (from2x2 A11 A12 0 A22).det = A11.det * A22.det := by
  unfold from2x2
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]

lemma from2x2_det_lower {R : Type*} [CommRing R] (A11 A21 A22 : Matrix (Fin 2) (Fin 2) R) :
    (from2x2 A11 0 A21 A22).det = A11.det * A22.det := by
  unfold from2x2
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂]

lemma eq_from2x2 {R : Type*} (M : Matrix (Fin 4) (Fin 4) R) :
    M = from2x2 (blk11 M) (blk12 M) (blk21 M) (blk22 M) := by
  ext i j
  simp only [from2x2, Matrix.submatrix_apply]
  cases h1 : e22.symm i with
  | inl a =>
    have hi : i = a.castAdd 2 := by rw [← e22.apply_symm_apply i, h1]; rfl
    cases h2 : e22.symm j with
    | inl b =>
      have hj : j = b.castAdd 2 := by rw [← e22.apply_symm_apply j, h2]; rfl
      simp [hi, hj, blk11]
    | inr b =>
      have hj : j = b.natAdd 2 := by rw [← e22.apply_symm_apply j, h2]; rfl
      simp [hi, hj, blk12]
  | inr a =>
    have hi : i = a.natAdd 2 := by rw [← e22.apply_symm_apply i, h1]; rfl
    cases h2 : e22.symm j with
    | inl b =>
      have hj : j = b.castAdd 2 := by rw [← e22.apply_symm_apply j, h2]; rfl
      simp [hi, hj, blk21]
    | inr b =>
      have hj : j = b.natAdd 2 := by rw [← e22.apply_symm_apply j, h2]; rfl
      simp [hi, hj, blk22]

lemma blk21_mul {R : Type*} [CommRing R] (M N : Matrix (Fin 4) (Fin 4) R) :
    blk21 (M * N) = blk21 M * blk11 N + blk22 M * blk21 N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blk21, blk11, blk22, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

lemma blk22_mul {R : Type*} [CommRing R] (M N : Matrix (Fin 4) (Fin 4) R) :
    blk22 (M * N) = blk21 M * blk12 N + blk22 M * blk22 N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blk21, blk12, blk22, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

lemma trace_eq_blk11_add_blk22 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.trace = (blk11 M).trace + (blk22 M).trace := by
  simp [Matrix.trace, Matrix.diag, blk11, blk22, Fin.sum_univ_four, Fin.sum_univ_two]
  ring

lemma lam0_eq_zero_of_isUnit_C21 {S : Type*} [CommRing S] [Algebra ℂ S]
    (p : MomentPoint S) (hU : IsUnit (blk21 (p.B * p.A)).det) :
    p.lam0 = 0 := by
  let C := p.B * p.A
  have hCsq : C * C = p.lam0 • C := by
    calc C * C = p.B * (p.A * p.B) * p.A := by simp only [C, Matrix.mul_assoc]
      _ = p.B * (p.lam0 • 1) * p.A := by rw [p.equation]
      _ = p.lam0 • (p.B * p.A) := by simp [Matrix.mul_smul, Matrix.smul_mul]
  have h21 : blk21 C * blk11 C + blk22 C * blk21 C = p.lam0 • blk21 C := by
    rw [← blk21_mul, hCsq]
    rfl
  let C21inv : Matrix (Fin 2) (Fin 2) S := (hU.unit⁻¹ : Sˣ) • (blk21 C).adjugate
  have hC21_mul_inv : blk21 C * C21inv = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, Units.smul_def, smul_smul, hU.val_inv_mul, one_smul]
  have hC21_inv_mul : C21inv * blk21 C = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, Units.smul_def, smul_smul, hU.val_inv_mul, one_smul]
  have hconj : blk21 C * blk11 C * C21inv + blk22 C = p.lam0 • 1 := by
    have h := congrArg (· * C21inv) h21
    simp only [Matrix.add_mul, Matrix.mul_assoc, hC21_mul_inv, Matrix.mul_one,
      Matrix.smul_mul] at h
    simpa [Matrix.mul_assoc] using h
  have htr2 : (blk11 C).trace + (blk22 C).trace = 2 * p.lam0 := by
    have h := congrArg Matrix.trace hconj
    rw [Matrix.trace_add, Matrix.trace_mul_cycle, hC21_inv_mul, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at h
    simpa [nsmul_eq_mul, smul_eq_mul, mul_comm] using h
  have htr4 : C.trace = 4 * p.lam0 := by
    rw [Matrix.trace_mul_comm, p.equation, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp [nsmul_eq_mul, smul_eq_mul, mul_comm]
  rw [trace_eq_blk11_add_blk22, htr2] at htr4
  have h2lam : (2 : S) * p.lam0 = 0 := by
    have : (4 : S) * p.lam0 - (2 : S) * p.lam0 = 0 := by rw [← htr4, sub_self]
    convert this using 1
    ring
  have h2unit : IsUnit (2 : S) := by
    have h2C : IsUnit (2 : ℂ) := by norm_num
    simpa [map_ofNat] using h2C.map (algebraMap ℂ S)
  exact h2unit.mul_left_cancel (by rw [h2lam, mul_zero])

lemma cauchy_binet_2x4 {R : Type*} [CommRing R]
    (U : Matrix (Fin 2) (Fin 4) R) (V : Matrix (Fin 4) (Fin 2) R) :
    (U * V).det =
      (U 0 0 * U 1 1 - U 0 1 * U 1 0) * (V 0 0 * V 1 1 - V 0 1 * V 1 0) +
      (U 0 0 * U 1 2 - U 0 2 * U 1 0) * (V 0 0 * V 2 1 - V 0 1 * V 2 0) +
      (U 0 0 * U 1 3 - U 0 3 * U 1 0) * (V 0 0 * V 3 1 - V 0 1 * V 3 0) +
      (U 0 1 * U 1 2 - U 0 2 * U 1 1) * (V 1 0 * V 2 1 - V 1 1 * V 2 0) +
      (U 0 1 * U 1 3 - U 0 3 * U 1 1) * (V 1 0 * V 3 1 - V 1 1 * V 3 0) +
      (U 0 2 * U 1 3 - U 0 3 * U 1 2) * (V 2 0 * V 3 1 - V 2 1 * V 3 0) := by
  simp only [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_four]
  ring

def rowPair : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

def permMat6 {R : Type*} [CommRing R] : Fin 6 → Matrix (Fin 4) (Fin 4) R
  | 0 => !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  | 1 => !![1, 0, 0, 0; 0, 0, 1, 0; 0, -1, 0, 0; 0, 0, 0, 1]
  | 2 => !![1, 0, 0, 0; 0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0]
  | 3 => !![0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0; 0, 0, 0, 1]
  | 4 => !![0, 1, 0, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, 0, 1, 0]
  | 5 => !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

lemma permMat6_det {R : Type*} [CommRing R] (k : Fin 6) : (permMat6 (R := R) k).det = 1 := by
  fin_cases k <;> simp [permMat6, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Matrix.det_fin_two, Fin.succAbove]

lemma permMat6_blk11_det {R : Type*} [CommRing R] (k : Fin 6) (A : Matrix (Fin 4) (Fin 4) R) :
    (blk11 (permMat6 k * A)).det =
      A (rowPair k).1 0 * A (rowPair k).2 1 - A (rowPair k).1 1 * A (rowPair k).2 0 := by
  fin_cases k <;>
    simp [permMat6, rowPair, blk11, Matrix.det_fin_two, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_four]

noncomputable def canonPoint {S : Type*} [CommRing S] (X11 X21 : Matrix (Fin 2) (Fin 2) S)
    (hU : IsUnit X21.det) : MomentPoint S :=
  let X21inv : Matrix (Fin 2) (Fin 2) S := (hU.unit⁻¹ : Sˣ) • X21.adjugate
  { A := from2x2 1 (-(X11 * X21inv)) 0 0
    B := from2x2 X11 0 X21 0
    lam0 := 0
    equation := by
      rw [from2x2_mul, zero_smul]
      have hX : X21inv * X21 = 1 := by
        rw [Matrix.smul_mul, Matrix.adjugate_mul, Units.smul_def, smul_smul, hU.val_inv_mul, one_smul]
      have h11 : (1 : Matrix (Fin 2) (Fin 2) S) * X11 + -(X11 * X21inv) * X21 = 0 := by
        rw [Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc, hX, Matrix.mul_one, add_neg_cancel]
      simp only [h11, Matrix.mul_zero, Matrix.zero_mul, add_zero, neg_zero]
      exact from2x2_zero }

lemma exists_sl4_canon_of_minor {S : Type*} [CommRing S] [Algebra ℂ S]
    (p : MomentPoint S) (k : Fin 6)
    (hU : IsUnit (blk21 (p.B * p.A)).det)
    (hM : IsUnit (p.A (rowPair k).1 0 * p.A (rowPair k).2 1 -
                  p.A (rowPair k).1 1 * p.A (rowPair k).2 0)) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 4) S,
      p.act g = canonPoint (blk11 (p.B * p.A)) (blk21 (p.B * p.A)) hU := by
  have hlam : p.lam0 = 0 := lam0_eq_zero_of_isUnit_C21 p hU
  have hAB0 : p.A * p.B = 0 := by rw [p.equation, hlam, zero_smul]
  let P : Matrix.SpecialLinearGroup (Fin 4) S := ⟨permMat6 k, permMat6_det k⟩
  let q := p.act P
  have hqA : q.A = (P : Matrix (Fin 4) (Fin 4) S) * p.A := rfl
  have hqB : q.B = p.B * ((P⁻¹ : Matrix.SpecialLinearGroup (Fin 4) S) : Matrix (Fin 4) (Fin 4) S) := rfl
  have hqC : q.B * q.A = p.B * p.A := by
    have hPinv : ((P⁻¹ : Matrix.SpecialLinearGroup (Fin 4) S) : Matrix (Fin 4) (Fin 4) S) *
        (P : Matrix (Fin 4) (Fin 4) S) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
    calc q.B * q.A
        = p.B * (((P⁻¹ : Matrix.SpecialLinearGroup (Fin 4) S) : Matrix (Fin 4) (Fin 4) S) *
            (P : Matrix (Fin 4) (Fin 4) S)) * p.A := by
            simp only [hqB, hqA, Matrix.mul_assoc]
      _ = p.B * p.A := by rw [hPinv, Matrix.mul_one]
  have hqAB0 : q.A * q.B = 0 := by rw [q.equation, show q.lam0 = 0 from hlam, zero_smul]
  let C11 := blk11 (p.B * p.A)
  let C21 := blk21 (p.B * p.A)
  let C21inv : Matrix (Fin 2) (Fin 2) S := (hU.unit⁻¹ : Sˣ) • C21.adjugate
  have hC21_inv_mul : C21inv * C21 = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, Units.smul_def, smul_smul, hU.val_inv_mul, one_smul]
  have hC21_mul_inv : C21 * C21inv = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, Units.smul_def, smul_smul, hU.val_inv_mul, one_smul]
  have hA11_unit : IsUnit (blk11 q.A).det := by
    rw [hqA]
    simpa [P, permMat6_blk11_det] using hM
  let A11inv : Matrix (Fin 2) (Fin 2) S := (hA11_unit.unit⁻¹ : Sˣ) • (blk11 q.A).adjugate
  have hA11_inv_mul : A11inv * blk11 q.A = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, Units.smul_def, smul_smul, hA11_unit.val_inv_mul, one_smul]
  let L1 : Matrix (Fin 2) (Fin 2) S := C21inv * blk21 q.B
  let L2 : Matrix (Fin 2) (Fin 2) S := C21inv * blk22 q.B
  have hLA : L1 * blk11 q.A + L2 * blk21 q.A = 1 := by
    have h21 : blk21 q.B * blk11 q.A + blk22 q.B * blk21 q.A = C21 := by
      rw [← blk21_mul, hqC]
    calc L1 * blk11 q.A + L2 * blk21 q.A
        = C21inv * (blk21 q.B * blk11 q.A + blk22 q.B * blk21 q.A) := by
            simp only [L1, L2, Matrix.mul_add, Matrix.mul_assoc]
      _ = C21inv * C21 := by rw [h21]
      _ = 1 := hC21_inv_mul
  let H : Matrix (Fin 4) (Fin 4) S := from2x2 L1 L2 (-(blk21 q.A * A11inv)) 1
  let K : Matrix (Fin 4) (Fin 4) S := from2x2 (blk11 q.A) 0 (blk21 q.A) 1
  have hHK : H * K = from2x2 1 L2 0 1 := by
    rw [from2x2_mul, hLA]
    have h21 : -(blk21 q.A * A11inv) * blk11 q.A + 1 * blk21 q.A = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_assoc, hA11_inv_mul, Matrix.mul_one, Matrix.one_mul,
        neg_add_cancel]
    rw [h21]
    simp
  have hHdet : H.det * (blk11 q.A).det = 1 := by
    have h1 : (H * K).det = 1 := by
      rw [hHK, from2x2_det_upper, Matrix.det_one, mul_one]
    rw [Matrix.det_mul, from2x2_det_lower, Matrix.det_one, mul_one] at h1
    exact h1
  let Dmat : Matrix (Fin 2) (Fin 2) S := !![(blk11 q.A).det, 0; 0, 1]
  let D : Matrix (Fin 4) (Fin 4) S := from2x2 1 0 0 Dmat
  have hDHdet : (D * H).det = 1 := by
    have hDdet : D.det = (blk11 q.A).det := by
      rw [from2x2_det_upper, Matrix.det_one, one_mul, Matrix.det_fin_two]
      simp [Dmat]
    rw [Matrix.det_mul, hDdet, mul_comm, hHdet]
  let g1 : Matrix.SpecialLinearGroup (Fin 4) S := ⟨D * H, hDHdet⟩
  refine ⟨g1 * P, ?_⟩
  have hact_mul : p.act (g1 * P) = q.act g1 := by
    cases p
    simp only [MomentPoint.act, q, Matrix.SpecialLinearGroup.coe_mul, _root_.mul_inv_rev,
      Matrix.mul_assoc]
  rw [hact_mul]
  -- Now prove q.act g1 = canonPoint C11 C21 hU
  have hCsq : (q.B * q.A) * (q.B * q.A) = 0 := by
    calc (q.B * q.A) * (q.B * q.A) = q.B * (q.A * q.B) * q.A := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hqAB0, Matrix.mul_zero, Matrix.zero_mul]
  have hC22 : blk22 (q.B * q.A) = -(C21 * C11 * C21inv) := by
    have h21 : blk21 (q.B * q.A) * blk11 (q.B * q.A) + blk22 (q.B * q.A) * blk21 (q.B * q.A) = 0 := by
      rw [← blk21_mul, hCsq]; rfl
    have h21' : C21 * C11 + blk22 (q.B * q.A) * C21 = 0 := by
      simpa [C11, C21, hqC] using h21
    have hm := congrArg (· * C21inv) h21'
    simp only [Matrix.add_mul, Matrix.mul_assoc, hC21_mul_inv, Matrix.mul_one, Matrix.zero_mul] at hm
    exact by simpa [Matrix.mul_assoc] using eq_neg_of_add_eq_zero_right hm
  have hBtop : blk11 q.B = C11 * L1 ∧ blk12 q.B = C11 * L2 := by
    have hL_qA : from2x2 L1 L2 0 0 * q.A = from2x2 1 (-(C11 * C21inv)) 0 0 := by
      rw [eq_from2x2 q.A, from2x2_mul, hLA]
      have h12 : L1 * blk12 q.A + L2 * blk22 q.A = -(C11 * C21inv) := by
        have h22 : blk21 q.B * blk12 q.A + blk22 q.B * blk22 q.A = blk22 (q.B * q.A) := by
          rw [← blk22_mul]
        calc L1 * blk12 q.A + L2 * blk22 q.A
            = C21inv * (blk21 q.B * blk12 q.A + blk22 q.B * blk22 q.A) := by
                simp only [L1, L2, Matrix.mul_add, Matrix.mul_assoc]
          _ = C21inv * (-(C21 * C11 * C21inv)) := by rw [h22, hC22]
          _ = -(C21inv * C21 * C11 * C21inv) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
          _ = -(C11 * C21inv) := by rw [hC21_inv_mul, Matrix.one_mul]
      simp [h12]
    have hprod0 : from2x2 1 (-(C11 * C21inv)) 0 0 * q.B = 0 := by
      rw [← hL_qA, Matrix.mul_assoc, hqAB0, Matrix.mul_zero]
    rw [eq_from2x2 q.B, from2x2_mul] at hprod0
    have h11 : blk11 q.B + -(C11 * C21inv) * blk21 q.B = 0 := by
      have h := congrArg blk11 hprod0
      simpa [blk11_from2x2] using h
    have h12 : blk12 q.B + -(C11 * C21inv) * blk22 q.B = 0 := by
      have h := congrArg blk12 hprod0
      simpa [blk12_from2x2] using h
    constructor
    · have := eq_neg_of_add_eq_zero_left h11
      simpa [L1, Matrix.mul_assoc] using this
    · have := eq_neg_of_add_eq_zero_left h12
      simpa [L2, Matrix.mul_assoc] using this
  have hDH_eq : D * H = from2x2 L1 L2 (Dmat * -(blk21 q.A * A11inv)) Dmat := by
    rw [from2x2_mul]
    simp
  have hg1_A : (D * H) * q.A = from2x2 1 (-(C11 * C21inv)) 0 0 := by
    -- First show q.A_right = -q.A_left * C11 * C21inv
    have hAright : blk12 q.A = -(blk11 q.A * C11 * C21inv) ∧
                   blk22 q.A = -(blk21 q.A * C11 * C21inv) := by
      have hB_eq : q.B = from2x2 (C11 * L1) (C11 * L2) (blk21 q.B) (blk22 q.B) := by
        rw [eq_from2x2 q.B, hBtop.1, hBtop.2]
        simp [blk21_from2x2, blk22_from2x2]
      have h0 : q.A * q.B * from2x2 (blk11 q.A * C21inv) 0 (blk21 q.A * C21inv) 0 = 0 := by
        rw [hqAB0, Matrix.zero_mul]
      have hBA_r : q.B * from2x2 (blk11 q.A * C21inv) 0 (blk21 q.A * C21inv) 0 =
          from2x2 (C11 * C21inv) 0 1 0 := by
        rw [hB_eq, from2x2_mul]
        have htop : C11 * L1 * (blk11 q.A * C21inv) + C11 * L2 * (blk21 q.A * C21inv) = C11 * C21inv := by
          calc C11 * L1 * (blk11 q.A * C21inv) + C11 * L2 * (blk21 q.A * C21inv)
              = C11 * (L1 * blk11 q.A + L2 * blk21 q.A) * C21inv := by
                  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
            _ = C11 * C21inv := by rw [hLA, Matrix.mul_one]
        have hbot : blk21 q.B * (blk11 q.A * C21inv) + blk22 q.B * (blk21 q.A * C21inv) = 1 := by
          have h21 : blk21 q.B * blk11 q.A + blk22 q.B * blk21 q.A = C21 := by
            rw [← blk21_mul, hqC]
          calc blk21 q.B * (blk11 q.A * C21inv) + blk22 q.B * (blk21 q.A * C21inv)
              = (blk21 q.B * blk11 q.A + blk22 q.B * blk21 q.A) * C21inv := by
                  simp only [Matrix.add_mul, Matrix.mul_assoc]
            _ = C21 * C21inv := by rw [h21]
            _ = 1 := hC21_mul_inv
        simp [htop, hbot]
      rw [Matrix.mul_assoc, hBA_r, eq_from2x2 q.A, from2x2_mul] at h0
      have h11 : blk11 q.A * (C11 * C21inv) + blk12 q.A * 1 = 0 := by
        have h := congrArg blk11 h0
        simpa [blk11_from2x2] using h
      have h21 : blk21 q.A * (C11 * C21inv) + blk22 q.A * 1 = 0 := by
        have h := congrArg blk21 h0
        simpa [blk21_from2x2] using h
      rw [Matrix.mul_one] at h11 h21
      exact ⟨by simpa [Matrix.mul_assoc] using eq_neg_of_add_eq_zero_right h11,
             by simpa [Matrix.mul_assoc] using eq_neg_of_add_eq_zero_right h21⟩
    rw [hDH_eq, eq_from2x2 q.A, from2x2_mul, hLA, hAright.1, hAright.2]
    have h12 : L1 * -(blk11 q.A * C11 * C21inv) + L2 * -(blk21 q.A * C11 * C21inv) = -(C11 * C21inv) := by
      calc L1 * -(blk11 q.A * C11 * C21inv) + L2 * -(blk21 q.A * C11 * C21inv)
          = -((L1 * blk11 q.A + L2 * blk21 q.A) * (C11 * C21inv)) := by
              simp only [Matrix.mul_neg, Matrix.add_mul, Matrix.mul_assoc, neg_add]
        _ = -(C11 * C21inv) := by rw [hLA, Matrix.one_mul]
    have h21 : Dmat * -(blk21 q.A * A11inv) * blk11 q.A + Dmat * blk21 q.A = 0 := by
      calc Dmat * -(blk21 q.A * A11inv) * blk11 q.A + Dmat * blk21 q.A
          = Dmat * (-(blk21 q.A * (A11inv * blk11 q.A)) + blk21 q.A) := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_assoc]
        _ = 0 := by rw [hA11_inv_mul, Matrix.mul_one, neg_add_cancel, Matrix.mul_zero]
    have h22 : Dmat * -(blk21 q.A * A11inv) * -(blk11 q.A * C11 * C21inv) +
        Dmat * -(blk21 q.A * C11 * C21inv) = 0 := by
      calc Dmat * -(blk21 q.A * A11inv) * -(blk11 q.A * C11 * C21inv) +
            Dmat * -(blk21 q.A * C11 * C21inv)
          = Dmat * (blk21 q.A * (A11inv * blk11 q.A) * (C11 * C21inv) + -(blk21 q.A * (C11 * C21inv))) := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_add, Matrix.mul_assoc]
        _ = 0 := by rw [hA11_inv_mul, Matrix.mul_one, add_neg_cancel, Matrix.mul_zero]
    rw [blk21_from2x2, h12, h21, h22]
  have hqB_eq : q.B = from2x2 C11 0 C21 0 * (D * H) := by
    rw [hDH_eq, from2x2_mul]
    have hC21L1 : C21 * L1 = blk21 q.B := by
      simp only [L1, ← Matrix.mul_assoc, hC21_mul_inv, Matrix.one_mul]
    have hC21L2 : C21 * L2 = blk22 q.B := by
      simp only [L2, ← Matrix.mul_assoc, hC21_mul_inv, Matrix.one_mul]
    simp only [Matrix.zero_mul, add_zero, hC21L1, hC21L2]
    rw [eq_from2x2 q.B, hBtop.1, hBtop.2]
    simp [blk21_from2x2, blk22_from2x2]
  have hg1_B : q.B * ((g1⁻¹ : Matrix.SpecialLinearGroup (Fin 4) S) : Matrix (Fin 4) (Fin 4) S) =
      from2x2 C11 0 C21 0 := by
    have hgg : (D * H) * ((g1⁻¹ : Matrix.SpecialLinearGroup (Fin 4) S) : Matrix (Fin 4) (Fin 4) S) = 1 := by
      change (g1 : Matrix (Fin 4) (Fin 4) S) * ((g1⁻¹ : Matrix.SpecialLinearGroup (Fin 4) S) : Matrix (Fin 4) (Fin 4) S) = 1
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
    rw [hqB_eq, Matrix.mul_assoc, hgg, Matrix.mul_one]
  have hmk : ∀ {p1 p2 : MomentPoint S}, p1.A = p2.A → p1.B = p2.B → p1.lam0 = p2.lam0 → p1 = p2 := by
    rintro ⟨A1, B1, l1, e1⟩ ⟨A2, B2, l2, e2⟩ rfl rfl rfl
    rfl
  exact hmk hg1_A hg1_B hlam

set_option maxHeartbeats 800000 in
lemma part6b_dim8 : ∃ t : invariants, ChartPointOfDimension t 8 := by
  refine ⟨tInv, ?_⟩
  let X11 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 8) ℂ) :=
    !![MvPolynomial.X 0, MvPolynomial.X 1; MvPolynomial.X 2, MvPolynomial.X 3]
  let X21 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 8) ℂ) :=
    !![MvPolynomial.X 4, MvPolynomial.X 5; MvPolynomial.X 6, MvPolynomial.X 7]
  let f8 : MvPolynomial (Fin 8) ℂ := X21.det
  let T8 := Localization.Away f8
  let vals : Fin 8 → Localization.Away tInv :=
    ![algebraMap invariants _ (C11Inv 0 0), algebraMap invariants _ (C11Inv 0 1),
      algebraMap invariants _ (C11Inv 1 0), algebraMap invariants _ (C11Inv 1 1),
      algebraMap invariants _ (C21Inv 0 0), algebraMap invariants _ (C21Inv 0 1),
      algebraMap invariants _ (C21Inv 1 0), algebraMap invariants _ (C21Inv 1 1)]
  let phiPoly : MvPolynomial (Fin 8) ℂ →ₐ[ℂ] Localization.Away tInv := MvPolynomial.aeval vals
  have hphiUnit : IsUnit (phiPoly f8) := by
    have hf8 : phiPoly f8 = algebraMap invariants (Localization.Away tInv) tInv := by
      have ht : tInv = C21Inv 0 0 * C21Inv 1 1 - C21Inv 0 1 * C21Inv 1 0 := by
        simp [tInv, Matrix.det_fin_two]
      have hf : f8 = MvPolynomial.X 4 * MvPolynomial.X 7 - MvPolynomial.X 5 * MvPolynomial.X 6 := by
        simp [f8, X21, Matrix.det_fin_two]
      rw [hf, congrArg (algebraMap invariants (Localization.Away tInv)) ht]
      simp [phiPoly, vals]
    rw [hf8]
    exact IsLocalization.Away.algebraMap_isUnit tInv
  let phi : T8 →ₐ[ℂ] Localization.Away tInv := IsLocalization.Away.liftAlgHom f8 hphiUnit
  let X11_T : Matrix (Fin 2) (Fin 2) T8 := X11.map (algebraMap (MvPolynomial (Fin 8) ℂ) T8)
  let X21_T : Matrix (Fin 2) (Fin 2) T8 := X21.map (algebraMap (MvPolynomial (Fin 8) ℂ) T8)
  have hX21Unit : IsUnit X21_T.det := by
    change IsUnit ((algebraMap (MvPolynomial (Fin 8) ℂ) T8).mapMatrix X21).det
    rw [← RingHom.map_det (algebraMap (MvPolynomial (Fin 8) ℂ) T8)]
    exact IsLocalization.Away.algebraMap_isUnit f8
  let p8 : MomentPoint T8 := canonPoint X11_T X21_T hX21Unit
  have hp8_BA : p8.B * p8.A = from2x2 X11_T (-(X11_T * X11_T * ((hX21Unit.unit⁻¹ : T8ˣ) • X21_T.adjugate)))
      X21_T (-(X21_T * X11_T * ((hX21Unit.unit⁻¹ : T8ˣ) • X21_T.adjugate))) := by
    simp only [p8, canonPoint, from2x2_mul, Matrix.mul_one, Matrix.mul_zero,
      add_zero, Matrix.mul_neg, Matrix.mul_assoc]
  have hp8_C11 : blk11 (p8.B * p8.A) = X11_T := by
    rw [hp8_BA, blk11_from2x2]
  have hp8_C21 : blk21 (p8.B * p8.A) = X21_T := by
    rw [hp8_BA, blk21_from2x2]
  let ev8 : invariants →ₐ[ℂ] T8 := (evaluate p8).comp invariants.val
  have hev8Unit : IsUnit (ev8 tInv) := by
    have ht : ev8 tInv = X21_T.det := by
      change ev8.toRingHom C21Inv.det = X21_T.det
      rw [RingHom.map_det ev8.toRingHom]
      congr 1
      ext i j
      change evaluate p8 (C21Inv i j : MomentRing) = X21_T i j
      rw [← hp8_C21]
      exact eval_CInv p8 (i.natAdd 2) (j.castAdd 2)
    rw [ht]
    exact hX21Unit
  let psi : Localization.Away tInv →ₐ[ℂ] T8 := IsLocalization.Away.liftAlgHom tInv hev8Unit
  have hpsi_phi : psi.comp phi = AlgHom.id ℂ T8 := by
    apply IsLocalization.algHom_ext (Submonoid.powers f8)
    apply MvPolynomial.algHom_ext
    have hstep : ∀ idx : Fin 8,
        psi (phi (algebraMap (MvPolynomial (Fin 8) ℂ) T8 (MvPolynomial.X idx))) =
          psi (vals idx) := by
      intro idx
      congr 1
      simp [phi, phiPoly, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    have hpsi_c : ∀ r c : Fin 4,
        psi (algebraMap invariants (Localization.Away tInv) (CInv r c)) = (p8.B * p8.A) r c := by
      intro r c
      have h1 : psi (algebraMap invariants (Localization.Away tInv) (CInv r c)) = ev8 (CInv r c) := by
        simp [psi, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      rw [h1]
      exact eval_CInv p8 r c
    intro i
    change psi (phi (algebraMap (MvPolynomial (Fin 8) ℂ) T8 (MvPolynomial.X i))) =
      algebraMap (MvPolynomial (Fin 8) ℂ) T8 (MvPolynomial.X i)
    rw [hstep i]
    fin_cases i
    · simp [vals, C11Inv, hpsi_c]; exact congrFun (congrFun hp8_C11 0) 0
    · simp [vals, C11Inv, hpsi_c]; exact congrFun (congrFun hp8_C11 0) 1
    · simp [vals, C11Inv, hpsi_c]; exact congrFun (congrFun hp8_C11 1) 0
    · simp [vals, C11Inv, hpsi_c]; exact congrFun (congrFun hp8_C11 1) 1
    · simp [vals, C21Inv, hpsi_c]; exact congrFun (congrFun hp8_C21 0) 0
    · simp [vals, C21Inv, hpsi_c]; exact congrFun (congrFun hp8_C21 0) 1
    · simp [vals, C21Inv, hpsi_c]; exact congrFun (congrFun hp8_C21 1) 0
    · simp [vals, C21Inv, hpsi_c]; exact congrFun (congrFun hp8_C21 1) 1
  have hphi_psi : phi.comp psi = AlgHom.id ℂ (Localization.Away tInv) := by
    apply IsLocalization.algHom_ext (Submonoid.powers tInv)
    apply AlgHom.ext
    intro f
    apply locAwaySubalgebraMap_injective tInv
    let Rloc := Localization.Away (tInv : MomentRing)
    let toRloc : MomentRing →ₐ[ℂ] Rloc := IsScalarTower.toAlgHom ℂ MomentRing Rloc
    let z : Rloc :=
      locAwaySubalgebraMap tInv (phi (psi (algebraMap invariants _ f))) -
      locAwaySubalgebraMap tInv (algebraMap invariants _ f)
    suffices hz : z = 0 from sub_eq_zero.mp hz
    let A_R : Matrix (Fin 4) (Fin 4) Rloc := (genericA.map takeClass).map toRloc
    let B_R : Matrix (Fin 4) (Fin 4) Rloc := (genericB.map takeClass).map toRloc
    let d : Fin 6 → Rloc := fun k =>
      A_R (rowPair k).1 0 * A_R (rowPair k).2 1 - A_R (rowPair k).1 1 * A_R (rowPair k).2 0
    have hspan_top : Ideal.span (Set.range d) = ⊤ := by
      let U : Matrix (Fin 2) (Fin 4) Rloc := fun i j => B_R (i.natAdd 2) j
      let V : Matrix (Fin 4) (Fin 2) Rloc := fun i j => A_R i (j.castAdd 2)
      have hUV : U * V = blk21 (B_R * A_R) := by
        ext i j; rw [Matrix.mul_apply]; rfl
      have hdet_eq : (U * V).det = toRloc (tInv : MomentRing) := by
        rw [hUV]
        change (blk21 (B_R * A_R)).det = (toRloc.comp invariants.val).toRingHom C21Inv.det
        rw [RingHom.map_det (toRloc.comp invariants.val).toRingHom]
        congr 1
        ext i j
        simp [blk21, C21Inv, CInv, genericC, B_R, A_R, Matrix.mul_apply, map_sum, map_mul]
      have hdet_unit : IsUnit (U * V).det := by
        rw [hdet_eq]
        exact IsLocalization.Away.algebraMap_isUnit (tInv : MomentRing)
      rw [Ideal.eq_top_iff_one]
      have hmem : (U * V).det ∈ Ideal.span (Set.range d) := by
        rw [cauchy_binet_2x4 U V]
        refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨2, rfl⟩)
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨3, rfl⟩)
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨4, rfl⟩)
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨5, rfl⟩)
      have h1 := Ideal.mul_mem_left (Ideal.span (Set.range d)) (hdet_unit.unit⁻¹ : Rlocˣ) hmem
      rwa [hdet_unit.val_inv_mul] at h1
    have hkill : ∀ k : Fin 6, ∃ n : ℕ, d k ^ n * z = 0 := by
      intro k
      let Sk := Localization.Away (d k)
      let toSk : Rloc →ₐ[ℂ] Sk := IsScalarTower.toAlgHom ℂ Rloc Sk
      suffices hzero : toSk z = 0 by
        obtain ⟨⟨c, ⟨n, hn⟩⟩, hcn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (d k)) Sk z).mp hzero
        exact ⟨n, by simpa [← hn] using hcn⟩
      let toSkM : MomentRing →ₐ[ℂ] Sk := toSk.comp toRloc
      let A_k : Matrix (Fin 4) (Fin 4) Sk := (genericA.map takeClass).map toSkM
      let B_k : Matrix (Fin 4) (Fin 4) Sk := (genericB.map takeClass).map toSkM
      let lam_k : Sk := toSkM (takeClass (MvPolynomial.X .scalar))
      have hAB_k : A_k * B_k = lam_k • 1 := by
        have h := congrArg (Matrix.map · toSkM) moment_eq_in_ring
        rw [Matrix.map_mul] at h
        convert h using 1
        ext r c
        by_cases hrc : r = c <;> simp [hrc, lam_k]
      let pk : MomentPoint Sk := ⟨A_k, B_k, lam_k, hAB_k⟩
      have hUk : IsUnit (blk21 (pk.B * pk.A)).det := by
        have hdet : (blk21 (pk.B * pk.A)).det = toSk (toRloc (tInv : MomentRing)) := by
          change (blk21 (B_k * A_k)).det = (toSkM.comp invariants.val).toRingHom C21Inv.det
          rw [RingHom.map_det (toSkM.comp invariants.val).toRingHom]
          congr 1
          ext i j
          simp [blk21, C21Inv, CInv, genericC, B_k, A_k, Matrix.mul_apply, map_sum, map_mul]
        rw [hdet]
        exact (IsLocalization.Away.algebraMap_isUnit (tInv : MomentRing)).map toSk
      have hMk : IsUnit (pk.A (rowPair k).1 0 * pk.A (rowPair k).2 1 -
          pk.A (rowPair k).1 1 * pk.A (rowPair k).2 0) := by
        have hm : pk.A (rowPair k).1 0 * pk.A (rowPair k).2 1 -
            pk.A (rowPair k).1 1 * pk.A (rowPair k).2 0 = toSk (d k) := by
          simp [pk, A_k, d, A_R, toSkM]
        rw [hm]
        exact IsLocalization.Away.algebraMap_isUnit (d k)
      obtain ⟨g, hg⟩ := exists_sl4_canon_of_minor pk k hUk hMk
      let hmap : T8 →ₐ[ℂ] Sk := toSk.comp ((locAwaySubalgebraMap tInv).comp phi)
      have hcomp_eq : hmap.comp (evaluate p8) = evaluate (pk.act g) := by
        rw [hg]
        have hmap_val : ∀ idx : Fin 8,
            hmap (algebraMap (MvPolynomial (Fin 8) ℂ) T8 (MvPolynomial.X idx)) =
              toSk (locAwaySubalgebraMap tInv (vals idx)) := by
          intro idx
          change toSk (locAwaySubalgebraMap tInv
            (phi (algebraMap (MvPolynomial (Fin 8) ℂ) T8 (MvPolynomial.X idx)))) = _
          have h1 : phi (algebraMap (MvPolynomial (Fin 8) ℂ) T8 (MvPolynomial.X idx)) = vals idx := by
            simp [phi, phiPoly, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
          rw [h1]
        have hval_eval : ∀ r c : Fin 4,
            toSk (algebraMap MomentRing (Localization.Away (tInv : MomentRing)) (CInv r c : MomentRing)) =
              (pk.B * pk.A) r c := by
          intro r c
          change toSkM (genericC r c) = (B_k * A_k) r c
          simp [genericC, B_k, A_k, Matrix.mul_apply, map_sum, map_mul]
        have hX11_map : X11_T.map hmap = blk11 (pk.B * pk.A) := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [X11_T, X11, blk11, C11Inv, vals, hmap_val, hval_eval]
        have hX21_map : X21_T.map hmap = blk21 (pk.B * pk.A) := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [X21_T, X21, blk21, C21Inv, vals, hmap_val, hval_eval]
        have hdet_inv : hmap (hX21Unit.unit⁻¹ : T8ˣ) = (hUk.unit⁻¹ : Skˣ) := by
          apply hUk.mul_left_cancel
          have h1 : (blk21 (pk.B * pk.A)).det * hmap (hX21Unit.unit⁻¹ : T8ˣ) = 1 := by
            have hX21_map' : hmap.toRingHom.mapMatrix X21_T = blk21 (pk.B * pk.A) := hX21_map
            rw [← hX21_map', ← RingHom.map_det hmap.toRingHom]
            change hmap X21_T.det * hmap (hX21Unit.unit⁻¹ : T8ˣ) = 1
            rw [← map_mul, hX21Unit.mul_val_inv, map_one]
          rw [h1, hUk.mul_val_inv]
        have hX21inv_map : ((hX21Unit.unit⁻¹ : T8ˣ) • X21_T.adjugate).map hmap =
            (hUk.unit⁻¹ : Skˣ) • (blk21 (pk.B * pk.A)).adjugate := by
          ext i j
          simp only [Matrix.map_apply, Matrix.smul_apply, Units.smul_def, smul_eq_mul, map_mul,
            hdet_inv]
          congr 1
          have hadj : hmap.toRingHom.mapMatrix X21_T.adjugate = (hmap.toRingHom.mapMatrix X21_T).adjugate :=
            RingHom.map_adjugate hmap.toRingHom X21_T
          rw [← hX21_map]
          exact congrFun (congrFun hadj i) j
        apply momentRing_algHom_ext
        · intro i j
          simp only [AlgHom.comp_apply, evaluate_genericA, p8, canonPoint]
          have hAmap : (from2x2 1 (-(X11_T * ((hX21Unit.unit⁻¹ : T8ˣ) • X21_T.adjugate))) 0 0).map hmap =
              from2x2 1 (-(blk11 (pk.B * pk.A) * ((hUk.unit⁻¹ : Skˣ) • (blk21 (pk.B * pk.A)).adjugate))) 0 0 := by
            rw [from2x2_map, Matrix.map_one hmap (map_zero hmap) (map_one hmap),
              Matrix.map_zero hmap (map_zero hmap), Matrix.map_neg hmap (map_neg hmap),
              Matrix.map_mul, hX11_map, hX21inv_map]
          exact congrFun (congrFun hAmap i) j
        · intro i j
          simp only [AlgHom.comp_apply, evaluate_genericB, p8, canonPoint]
          have hBmap : (from2x2 X11_T 0 X21_T 0).map hmap =
              from2x2 (blk11 (pk.B * pk.A)) 0 (blk21 (pk.B * pk.A)) 0 := by
            rw [from2x2_map, Matrix.map_zero hmap (map_zero hmap), hX11_map, hX21_map]
          exact congrFun (congrFun hBmap i) j
        · simp only [AlgHom.comp_apply, evaluate_scalar]
          simp [p8, canonPoint]
      have hev_pk : evaluate pk (f : MomentRing) =
          toSk (locAwaySubalgebraMap tInv (algebraMap invariants _ f)) := by
        have htoSkM : evaluate pk = toSkM := by
          apply momentRing_algHom_ext
          · intro i j; rw [evaluate_genericA]; rfl
          · intro i j; rw [evaluate_genericB]; rfl
          · rw [evaluate_scalar]
        rw [htoSkM]
        simp [toSkM, toRloc]
        rfl
      have hact_eq := f.2 Sk pk g
      have hstep := AlgHom.congr_fun hcomp_eq (f : MomentRing)
      simp only [AlgHom.comp_apply, hmap] at hstep
      have hpsi_val : psi (algebraMap invariants _ f) = evaluate p8 (f : MomentRing) := by
        simp [psi, ev8, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      simp only [z, map_sub, hpsi_val, hstep, hact_eq, hev_pk, sub_self]
    choose n hn using hkill
    let I : Ideal Rloc := Ideal.span (Set.range (fun k : Fin 6 => d k ^ n k))
    have hrad : I.radical = ⊤ := by
      rw [eq_top_iff, ← hspan_top, Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      exact ⟨n k, Ideal.subset_span ⟨k, rfl⟩⟩
    have hItop : I = ⊤ := Ideal.radical_eq_top.mp hrad
    let Ann : Ideal Rloc :=
      { carrier := {x | x * z = 0}
        add_mem' := fun {a b} ha hb => by
          change (a + b) * z = 0
          rw [add_mul, show a * z = 0 from ha, show b * z = 0 from hb, add_zero]
        zero_mem' := by simp
        smul_mem' := fun c {x} hx => by
          change c * x * z = 0
          rw [mul_assoc, show x * z = 0 from hx, mul_zero] }
    have hIann : I ≤ Ann := by
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      exact hn k
    have h1 : (1 : Rloc) ∈ Ann := hIann (hItop ▸ Submodule.mem_top)
    simpa [Ann] using h1
  let iso : Localization.Away tInv ≃ₐ[ℂ] T8 :=
    AlgEquiv.ofAlgHom psi phi hpsi_phi hphi_psi
  let a8 : Fin 8 → ℂ := ![0, 0, 0, 0, 1, 0, 0, 1]
  have ha8 : MvPolynomial.eval a8 f8 ≠ 0 := by
    simp [f8, X21, a8, Matrix.det_fin_two]
  exact chartPoint_of_algEquiv tInv 8 f8 a8 ha8 iso

set_option maxHeartbeats 800000 in
lemma part6a_dim2 : ∃ s : invariants, ChartPointOfDimension s 2 := by
  refine ⟨scalarInv, ?_⟩
  let f2 : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 * MvPolynomial.X 1
  let T2 := Localization.Away f2
  have hUnitS : IsUnit (algebraMap invariants (Localization.Away scalarInv) scalarInv) :=
    IsLocalization.Away.algebraMap_isUnit scalarInv
  have hUnitDetA : IsUnit (algebraMap invariants (Localization.Away scalarInv) detAInv) := by
    have hpow : IsUnit (algebraMap invariants (Localization.Away scalarInv) (scalarInv ^ 4)) := by
      rw [map_pow]; exact hUnitS.pow 4
    rw [← detA_mul_detB_eq_scalar_pow4, map_mul] at hpow
    exact isUnit_of_mul_isUnit_left hpow
  let phiPoly : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Localization.Away scalarInv :=
    MvPolynomial.aeval ![algebraMap invariants _ scalarInv, algebraMap invariants _ detAInv]
  have hphiUnit : IsUnit (phiPoly f2) := by
    simp only [phiPoly, f2, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hUnitS.mul hUnitDetA
  let phi : T2 →ₐ[ℂ] Localization.Away scalarInv :=
    IsLocalization.Away.liftAlgHom f2 hphiUnit
  let x0 : T2 := algebraMap (MvPolynomial (Fin 2) ℂ) T2 (MvPolynomial.X 0)
  let x1 : T2 := algebraMap (MvPolynomial (Fin 2) ℂ) T2 (MvPolynomial.X 1)
  have hx0Unit : IsUnit x0 :=
    IsLocalization.Away.isUnit_of_dvd f2 (dvd_mul_right _ _)
  have hx1Unit : IsUnit x1 :=
    IsLocalization.Away.isUnit_of_dvd f2 (dvd_mul_left _ _)
  let x1Inv : T2 := (hx1Unit.unit⁻¹ : T2ˣ)
  have hx1_mul_inv : x1 * x1Inv = 1 := hx1Unit.mul_val_inv
  let p2 : MomentPoint T2 :=
    { A := Matrix.diagonal ![x1, 1, 1, 1]
      B := Matrix.diagonal ![x0 * x1Inv, x0, x0, x0]
      lam0 := x0
      equation := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
        calc x1 * (x0 * x1Inv) = x0 * (x1 * x1Inv) := by ring
          _ = x0 := by rw [hx1_mul_inv, mul_one] }
  let ev2 : invariants →ₐ[ℂ] T2 := (evaluate p2).comp invariants.val
  have hev2Unit : IsUnit (ev2 scalarInv) := by
    change IsUnit (evaluate p2 (takeClass (MvPolynomial.X .scalar)))
    rw [evaluate_scalar]
    exact hx0Unit
  let psi : Localization.Away scalarInv →ₐ[ℂ] T2 :=
    IsLocalization.Away.liftAlgHom scalarInv hev2Unit
  have hpsi_phi : psi.comp phi = AlgHom.id ℂ T2 := by
    apply IsLocalization.algHom_ext (Submonoid.powers f2)
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change psi (phi (algebraMap _ _ (MvPolynomial.X 0))) = x0
      have h0 : phi (algebraMap (MvPolynomial (Fin 2) ℂ) T2 (MvPolynomial.X 0)) =
          algebraMap invariants (Localization.Away scalarInv) scalarInv := by
        simp [phi, phiPoly, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      have h0' : psi (algebraMap invariants (Localization.Away scalarInv) scalarInv) =
          ev2 scalarInv := by
        simp [psi, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      rw [h0, h0']
      change evaluate p2 (takeClass (MvPolynomial.X .scalar)) = x0
      rw [evaluate_scalar]
    · change psi (phi (algebraMap _ _ (MvPolynomial.X 1))) = x1
      have h1 : phi (algebraMap (MvPolynomial (Fin 2) ℂ) T2 (MvPolynomial.X 1)) =
          algebraMap invariants (Localization.Away scalarInv) detAInv := by
        simp [phi, phiPoly, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      rw [h1]
      have h2 : psi (algebraMap invariants (Localization.Away scalarInv) detAInv) =
          evaluate p2 (detAInv : MomentRing) := by
        simp [psi, ev2, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      rw [h2]
      change (evaluate p2).toRingHom (genericA.map takeClass).det = x1
      rw [RingHom.map_det (evaluate p2).toRingHom]
      have hA : (evaluate p2).toRingHom.mapMatrix (genericA.map takeClass) = p2.A := by
        ext r c; exact evaluate_genericA p2 r c
      rw [hA]
      simp [p2, Matrix.det_diagonal, Fin.prod_univ_four]
  have hphi_psi : phi.comp psi = AlgHom.id ℂ (Localization.Away scalarInv) := by
    apply IsLocalization.algHom_ext (Submonoid.powers scalarInv)
    apply AlgHom.ext
    intro f
    apply locAwaySubalgebraMap_injective scalarInv
    let S := Localization.Away (scalarInv : MomentRing)
    let toS : MomentRing →ₐ[ℂ] S := IsScalarTower.toAlgHom ℂ MomentRing S
    let A_S : Matrix (Fin 4) (Fin 4) S := (genericA.map takeClass).map toS
    let B_S : Matrix (Fin 4) (Fin 4) S := (genericB.map takeClass).map toS
    let lam_S : S := toS (takeClass (MvPolynomial.X .scalar))
    have hAB_S : A_S * B_S = lam_S • 1 := by
      have h := congrArg (Matrix.map · toS) moment_eq_in_ring
      rw [Matrix.map_mul] at h
      convert h using 1
      ext r c
      by_cases hrc : r = c <;> simp [hrc, lam_S]
    let p_univ : MomentPoint S := ⟨A_S, B_S, lam_S, hAB_S⟩
    have hlamUnit : IsUnit lam_S := IsLocalization.Away.algebraMap_isUnit (scalarInv : MomentRing)
    let lamInv : S := (hlamUnit.unit⁻¹ : Sˣ)
    have hlam_inv : lam_S * lamInv = 1 := hlamUnit.mul_val_inv
    have hinv_lam : lamInv * lam_S = 1 := hlamUnit.val_inv_mul
    let d_S : S := A_S.det
    have hdUnit : IsUnit d_S := by
      have hdet : A_S.det * B_S.det = lam_S ^ 4 := by
        rw [← Matrix.det_mul, hAB_S, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
      have hpow : IsUnit (lam_S ^ 4) := hlamUnit.pow 4
      rw [← hdet] at hpow
      exact isUnit_of_mul_isUnit_left hpow
    let dInv : S := (hdUnit.unit⁻¹ : Sˣ)
    have hd_inv : d_S * dInv = 1 := hdUnit.mul_val_inv
    let gmat : Matrix (Fin 4) (Fin 4) S := Matrix.diagonal ![d_S, 1, 1, 1] * (lamInv • B_S)
    have hBA_S : (lamInv • B_S) * A_S = 1 := by
      have hAB1 : A_S * (lamInv • B_S) = 1 := by
        rw [Matrix.mul_smul, hAB_S, smul_smul, hinv_lam, one_smul]
      have hAdjA : (dInv • A_S.adjugate) * A_S = 1 := by
        rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hdUnit.val_inv_mul, one_smul]
      have heq : lamInv • B_S = dInv • A_S.adjugate := by
        calc lamInv • B_S = ((dInv • A_S.adjugate) * A_S) * (lamInv • B_S) := by
              rw [hAdjA, Matrix.one_mul]
          _ = (dInv • A_S.adjugate) * (A_S * (lamInv • B_S)) := by rw [Matrix.mul_assoc]
          _ = dInv • A_S.adjugate := by rw [hAB1, Matrix.mul_one]
      rw [heq, hAdjA]
    have hgdet : gmat.det = 1 := by
      have hdet_mul : (lamInv • B_S).det * A_S.det = 1 := by
        rw [← Matrix.det_mul, hBA_S, Matrix.det_one]
      have hdiag_det : (Matrix.diagonal ![d_S, 1, 1, 1]).det = d_S := by
        simp [Matrix.det_diagonal, Fin.prod_univ_four]
      rw [Matrix.det_mul, hdiag_det]
      dsimp only [d_S]
      rw [mul_comm]
      exact hdet_mul
    let g : Matrix.SpecialLinearGroup (Fin 4) S := ⟨gmat, hgdet⟩
    have hg_A : gmat * A_S = Matrix.diagonal ![d_S, 1, 1, 1] := by
      simp only [gmat, Matrix.mul_assoc, hBA_S, Matrix.mul_one]
    have hB_g : B_S = Matrix.diagonal ![lam_S * dInv, lam_S, lam_S, lam_S] * gmat := by
      have hdiag : Matrix.diagonal ![lam_S * dInv, lam_S, lam_S, lam_S] *
          Matrix.diagonal ![d_S, 1, 1, 1] = lam_S • 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext r c
        fin_cases r <;> fin_cases c <;> simp
        calc lam_S * dInv * d_S = lam_S * (d_S * dInv) := by ring
          _ = lam_S := by rw [hd_inv, mul_one]
      dsimp only [gmat]
      rw [← Matrix.mul_assoc, hdiag, Matrix.smul_mul, Matrix.one_mul, smul_smul, hlam_inv, one_smul]
    have hB_ginv : B_S * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 4) S) : Matrix (Fin 4) (Fin 4) S) =
        Matrix.diagonal ![lam_S * dInv, lam_S, lam_S, lam_S] := by
      have hgg : gmat * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 4) S) : Matrix (Fin 4) (Fin 4) S) = 1 := by
        change (g : Matrix (Fin 4) (Fin 4) S) * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 4) S) : Matrix (Fin 4) (Fin 4) S) = 1
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
      rw [hB_g, Matrix.mul_assoc, hgg, Matrix.mul_one]
    have hcomp_eq : ((locAwaySubalgebraMap scalarInv).comp phi).comp (evaluate p2) =
        evaluate (p_univ.act g) := by
      have hmap_x0 : (locAwaySubalgebraMap scalarInv) (phi x0) = lam_S := by
        have h0 : phi x0 = algebraMap invariants (Localization.Away scalarInv) scalarInv := by
          simp [x0, phi, phiPoly, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
        rw [h0, locAwaySubalgebraMap_algebraMap]
        rfl
      have hmap_x1 : (locAwaySubalgebraMap scalarInv) (phi x1) = d_S := by
        have h1 : phi x1 = algebraMap invariants (Localization.Away scalarInv) detAInv := by
          simp [x1, phi, phiPoly, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
        rw [h1]
        have h2 : locAwaySubalgebraMap scalarInv
            (algebraMap invariants (Localization.Away scalarInv) detAInv) =
            toS.toRingHom (genericA.map takeClass).det := by
          rw [locAwaySubalgebraMap_algebraMap]
          rfl
        rw [h2, RingHom.map_det toS.toRingHom]
        rfl
      have hmap_x1Inv : (locAwaySubalgebraMap scalarInv) (phi x1Inv) = dInv := by
        have hmul : d_S * (locAwaySubalgebraMap scalarInv) (phi x1Inv) = 1 := by
          rw [← hmap_x1, ← map_mul, ← map_mul, hx1_mul_inv, map_one, map_one]
        have h1 : d_S * (locAwaySubalgebraMap scalarInv) (phi x1Inv) = d_S * dInv := by
          rw [hmul, hd_inv]
        exact hdUnit.mul_left_cancel h1
      apply momentRing_algHom_ext
      · intro i j
        simp only [AlgHom.comp_apply, evaluate_genericA]
        change (locAwaySubalgebraMap scalarInv) (phi (p2.A i j)) = (gmat * A_S) i j
        rw [hg_A]
        dsimp only [p2]
        fin_cases i <;> fin_cases j <;> simp [hmap_x1]
      · intro i j
        simp only [AlgHom.comp_apply, evaluate_genericB]
        change (locAwaySubalgebraMap scalarInv) (phi (p2.B i j)) =
          (B_S * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 4) S) : Matrix (Fin 4) (Fin 4) S)) i j
        rw [hB_ginv]
        dsimp only [p2]
        fin_cases i <;> fin_cases j <;> simp [hmap_x0, hmap_x1Inv]
      · simp only [AlgHom.comp_apply, evaluate_scalar]
        exact hmap_x0
    have hev_univ : evaluate p_univ (f : MomentRing) =
        locAwaySubalgebraMap scalarInv (algebraMap invariants (Localization.Away scalarInv) f) := by
      have htoS : evaluate p_univ = toS := by
        apply momentRing_algHom_ext
        · intro i j; rw [evaluate_genericA]; rfl
        · intro i j; rw [evaluate_genericB]; rfl
        · rw [evaluate_scalar]
      rw [htoS]
      simp [toS]
      rfl
    have hact_eq := f.2 S p_univ g
    have hstep := AlgHom.congr_fun hcomp_eq (f : MomentRing)
    simp only [AlgHom.comp_apply] at hstep
    change locAwaySubalgebraMap scalarInv (phi (psi (algebraMap invariants _ f))) =
      locAwaySubalgebraMap scalarInv (algebraMap invariants _ f)
    have hpsi_val : psi (algebraMap invariants _ f) = evaluate p2 (f : MomentRing) := by
      simp [psi, ev2, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rw [hpsi_val, hstep, hact_eq, hev_univ]
  let iso : Localization.Away scalarInv ≃ₐ[ℂ] T2 :=
    AlgEquiv.ofAlgHom psi phi hpsi_phi hphi_psi
  exact chartPoint_of_algEquiv scalarInv 2 f2 ![1, 1] (by simp [f2]) iso

end OMA.P_mo_303432

theorem OMA.solution : type_of% @OMA.S_mo_303432.main :=
  ⟨OMA.P_mo_303432.part1_no_normal_unipotent,
   OMA.P_mo_303432.part2_omega_self,
   OMA.P_mo_303432.part3_omega_nondeg,
   OMA.P_mo_303432.part4_omega_invariant,
   OMA.P_mo_303432.part5_moment_map,
   let ⟨s, hs⟩ := OMA.P_mo_303432.part6a_dim2
   let ⟨t, ht⟩ := OMA.P_mo_303432.part6b_dim8
   ⟨s, t, hs, ht⟩⟩
