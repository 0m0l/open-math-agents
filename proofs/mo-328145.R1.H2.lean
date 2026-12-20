import OMAReductions.R_mo_328145_R1

-- Step mo-328145.R1.H2: hypothesis H2 of reduction mo-328145.R1
-- Credit: @Stewasev

namespace OMA.P_mo_328145_R1_H2

open Matrix
open OMA.S_mo_328145 (upperB SpringerFiber IsUnipotent)

private lemma nilpotent_sq_zero (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsNilpotent A) :
    A * A = 0 := by
  have hch : A * A = (A 0 0 + A 1 1) • A - (A 0 0 * A 1 1 - A 0 1 * A 1 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  obtain ⟨k, hk⟩ := hA
  have hdet_pow : A.det ^ k = 0 := by
    rw [← Matrix.det_pow, hk, Matrix.det_zero]
  have hdet : A.det = 0 := eq_zero_of_pow_eq_zero hdet_pow
  have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by
    simpa [Matrix.det_fin_two] using hdet
  have hsq : A * A = (A 0 0 + A 1 1) • A := by
    rw [hch, hdet', zero_smul, sub_zero]
  have hpow : ∀ m : ℕ, A ^ (m + 1) = (A 0 0 + A 1 1) ^ m • A := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, Matrix.smul_mul, hsq, smul_smul, ← pow_succ]
  cases k with
  | zero =>
    have h10 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
      simpa using congrArg (fun M => M 0 0) hk
    simp at h10
  | succ m =>
    rw [hpow m] at hk
    by_cases hAz : A = 0
    · simp [hAz]
    · have hex : ∃ i j : Fin 2, A i j ≠ 0 := by
        by_contra h
        push_neg at h
        apply hAz
        ext i j
        exact h i j
      obtain ⟨i, j, hij⟩ := hex
      have hmul : (A 0 0 + A 1 1) ^ m * A i j = 0 := by
        simpa using congrArg (fun M => M i j) hk
      have htr : A 0 0 + A 1 1 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hmul).resolve_right hij)
      rw [hsq, htr, zero_smul]

private def matJ : GeneralLinearGroup (Fin 2) ℂ :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

private def matSwap : GeneralLinearGroup (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma unipotent_conj_J (u : GeneralLinearGroup (Fin 2) ℂ)
    (hu : IsUnipotent u) (hne : u ≠ 1) : IsConj u matJ := by
  set N : Matrix (Fin 2) (Fin 2) ℂ := (u : Matrix (Fin 2) (Fin 2) ℂ) - 1
  have hN2 : N * N = 0 := nilpotent_sq_zero N hu
  have hNne : N ≠ 0 := by
    intro h
    apply hne
    apply Units.ext
    exact sub_eq_zero.mp h
  have hv_ex : ∃ v : Fin 2 → ℂ, N.mulVec v ≠ 0 := by
    by_contra h
    push_neg at h
    apply hNne
    ext i j
    fin_cases j
    · have := congrFun (h ![1, 0]) i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    · have := congrFun (h ![0, 1]) i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  obtain ⟨v, hv⟩ := hv_ex
  set w : Fin 2 → ℂ := N.mulVec v
  have hNw : N.mulVec w = 0 := by
    change N.mulVec (N.mulVec v) = 0; rw [Matrix.mulVec_mulVec, hN2, Matrix.zero_mulVec]
  set Δ : ℂ := w 0 * v 1 - v 0 * w 1
  have hΔ : Δ ≠ 0 := by
    intro h0
    have hcross : w 0 * v 1 = v 0 * w 1 := sub_eq_zero.mp h0
    by_cases hw0 : w 0 ≠ 0
    · have hv_eq : v = (v 0 / w 0) • w := by
        ext i
        fin_cases i
        · simp [div_mul_cancel₀ _ hw0]
        · change v 1 = (v 0 / w 0) * w 1
          field_simp [hw0]
          linear_combination hcross
      apply hv
      change w = 0
      calc w = N.mulVec v := rfl
        _ = N.mulVec ((v 0 / w 0) • w) := congrArg N.mulVec hv_eq
        _ = (v 0 / w 0) • N.mulVec w := Matrix.mulVec_smul N _ _
        _ = 0 := by rw [hNw, smul_zero]
    · push_neg at hw0
      have hw1 : w 1 ≠ 0 := by
        intro hw1
        apply hv
        ext i
        fin_cases i
        · exact hw0
        · exact hw1
      have hv_eq : v = (v 1 / w 1) • w := by
        ext i
        fin_cases i
        · change v 0 = (v 1 / w 1) * w 0
          rw [hw0, mul_zero]
          have : v 0 * w 1 = 0 := by rw [← hcross, hw0, zero_mul]
          exact (mul_eq_zero.mp this).resolve_right hw1
        · simp [div_mul_cancel₀ _ hw1]
      apply hv
      change w = 0
      calc w = N.mulVec v := rfl
        _ = N.mulVec ((v 1 / w 1) • w) := congrArg N.mulVec hv_eq
        _ = (v 1 / w 1) • N.mulVec w := Matrix.mulVec_smul N _ _
        _ = 0 := by rw [hNw, smul_zero]
  set P : Matrix (Fin 2) (Fin 2) ℂ := !![w 0, v 0; w 1, v 1]
  set Pinv : Matrix (Fin 2) (Fin 2) ℂ := !![v 1 / Δ, -v 0 / Δ; -w 1 / Δ, w 0 / Δ]
  have hPPinv : P * Pinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hΔ] <;> simp [Δ] <;> ring
  have hPinvP : Pinv * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hΔ] <;> simp [Δ] <;> ring
  let Pg : GeneralLinearGroup (Fin 2) ℂ := ⟨P, Pinv, hPPinv, hPinvP⟩
  have hNP : N * P = P * !![0, 1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j
    · have := congrFun hNw 0
      simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    · have : w 0 = (N.mulVec v) 0 := rfl
      simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this.symm
    · have := congrFun hNw 1
      simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    · have : w 1 = (N.mulVec v) 1 := rfl
      simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this.symm
  have huP : (u : Matrix (Fin 2) (Fin 2) ℂ) * P = P * (matJ : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hu_eq : (u : Matrix (Fin 2) (Fin 2) ℂ) = N + 1 := by simp [N]
    have hJ_eq : (matJ : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 0, 0] + 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [matJ]
    rw [hu_eq, hJ_eq, add_mul, mul_add, one_mul, mul_one, hNP]
  rw [isConj_iff]
  refine ⟨Pg⁻¹, ?_⟩
  apply Units.ext
  have h1 : Pinv * ((u : Matrix (Fin 2) (Fin 2) ℂ) * P) = Pinv * (P * (matJ : Matrix (Fin 2) (Fin 2) ℂ)) :=
    congrArg (Pinv * ·) huP
  have h2 : Pinv * (u : Matrix (Fin 2) (Fin 2) ℂ) * P = (matJ : Matrix (Fin 2) (Fin 2) ℂ) := by
    calc Pinv * (u : Matrix (Fin 2) (Fin 2) ℂ) * P
        = Pinv * ((u : Matrix (Fin 2) (Fin 2) ℂ) * P) := Matrix.mul_assoc _ _ _
      _ = Pinv * (P * (matJ : Matrix (Fin 2) (Fin 2) ℂ)) := h1
      _ = (Pinv * P) * (matJ : Matrix (Fin 2) (Fin 2) ℂ) := (Matrix.mul_assoc _ _ _).symm
      _ = (matJ : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hPinvP, Matrix.one_mul]
  simpa [Pg] using h2

private lemma springerFiber_conj_equiv {u v : GeneralLinearGroup (Fin 2) ℂ}
    (h : IsConj u v) : Nonempty (SpringerFiber 2 u ≃ SpringerFiber 2 v) := by
  obtain ⟨c, hcuc⟩ := isConj_iff.mp h
  have hcvc : c⁻¹ * v * c = u := by
    rw [← hcuc]; group
  let f : (GeneralLinearGroup (Fin 2) ℂ ⧸ upperB 2) → (GeneralLinearGroup (Fin 2) ℂ ⧸ upperB 2) :=
    Quotient.lift (fun x => QuotientGroup.mk (c * x)) (by
      intro x y hxy
      apply QuotientGroup.eq.mpr
      have h' : x⁻¹ * y ∈ upperB 2 := QuotientGroup.eq.mp (Quotient.sound hxy)
      simpa [mul_assoc] using h')
  let g : (GeneralLinearGroup (Fin 2) ℂ ⧸ upperB 2) → (GeneralLinearGroup (Fin 2) ℂ ⧸ upperB 2) :=
    Quotient.lift (fun x => QuotientGroup.mk (c⁻¹ * x)) (by
      intro x y hxy
      apply QuotientGroup.eq.mpr
      have h' : x⁻¹ * y ∈ upperB 2 := QuotientGroup.eq.mp (Quotient.sound hxy)
      simpa [mul_assoc] using h')
  have hfg : ∀ p, f (g p) = p := fun p => Quotient.inductionOn' p fun x => by
    change QuotientGroup.mk (c * (c⁻¹ * x)) = QuotientGroup.mk x
    simp
  have hgf : ∀ p, g (f p) = p := fun p => Quotient.inductionOn' p fun x => by
    change QuotientGroup.mk (c⁻¹ * (c * x)) = QuotientGroup.mk x
    simp
  have hf_mem : ∀ {p}, p ∈ SpringerFiber 2 u → f p ∈ SpringerFiber 2 v := by
    intro p hp
    refine Quotient.inductionOn' p (fun x hx => ?_) hp
    intro y hy
    have hcx : (c⁻¹ * y : GeneralLinearGroup (Fin 2) ℂ ⧸ upperB 2) = QuotientGroup.mk x := by
      have := congrArg g hy
      simpa [g, f, hgf] using this
    have hmem := hx (c⁻¹ * y) hcx
    have heq : (c⁻¹ * y)⁻¹ * u * (c⁻¹ * y) = y⁻¹ * v * y := by
      calc (c⁻¹ * y)⁻¹ * u * (c⁻¹ * y)
          = y⁻¹ * (c * u * c⁻¹) * y := by group
        _ = y⁻¹ * v * y := by rw [hcuc]
    rwa [heq] at hmem
  have hg_mem : ∀ {p}, p ∈ SpringerFiber 2 v → g p ∈ SpringerFiber 2 u := by
    intro p hp
    refine Quotient.inductionOn' p (fun x hx => ?_) hp
    intro y hy
    have hcx : (c * y : GeneralLinearGroup (Fin 2) ℂ ⧸ upperB 2) = QuotientGroup.mk x := by
      have := congrArg f hy
      simpa [g, f, hfg] using this
    have hmem := hx (c * y) hcx
    have heq : (c * y)⁻¹ * v * (c * y) = y⁻¹ * u * y := by
      calc (c * y)⁻¹ * v * (c * y)
          = y⁻¹ * (c⁻¹ * v * c) * y := by group
        _ = y⁻¹ * u * y := by rw [hcvc]
    rwa [heq] at hmem
  exact ⟨{
    toFun := fun p => ⟨f p.1, hf_mem p.2⟩
    invFun := fun p => ⟨g p.1, hg_mem p.2⟩
    left_inv := fun p => Subtype.ext (hgf p.1)
    right_inv := fun p => Subtype.ext (hfg p.1)
  }⟩

private lemma springerFiber_J_subsingleton : Subsingleton (SpringerFiber 2 matJ) := by
  refine ⟨fun ⟨p, hp⟩ ⟨q, hq⟩ => Subtype.ext ?_⟩
  have heq1 : ∀ (r : GeneralLinearGroup (Fin 2) ℂ ⧸ upperB 2),
      r ∈ SpringerFiber 2 matJ → r = QuotientGroup.mk 1 := by
    intro r hr
    refine Quotient.inductionOn' r (fun x hx => ?_) hr
    have hB : x⁻¹ * matJ * x ∈ upperB 2 := hx x rfl
    have hB10 : ((x⁻¹ * matJ * x : GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
      hB (show (0 : Fin 2) < 1 by decide)
    set B : Matrix (Fin 2) (Fin 2) ℂ := ((x⁻¹ * matJ * x : GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
    have hJx : (matJ : Matrix (Fin 2) (Fin 2) ℂ) * (x : Matrix (Fin 2) (Fin 2) ℂ) =
        (x : Matrix (Fin 2) (Fin 2) ℂ) * B := by
      have hgrp : matJ * x = x * (x⁻¹ * matJ * x) := by group
      simpa [B] using congrArg (fun g : GeneralLinearGroup (Fin 2) ℂ => (g : Matrix (Fin 2) (Fin 2) ℂ)) hgrp
    have h10 : (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * B 0 0 := by
      have := congrArg (fun M => M 1 0) hJx
      simpa [matJ, Matrix.mul_apply, Fin.sum_univ_two, hB10] using this
    have h00 : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
        (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * B 0 0 := by
      have := congrArg (fun M => M 0 0) hJx
      simpa [matJ, Matrix.mul_apply, Fin.sum_univ_two, hB10] using this
    have hx10 : (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      by_contra hc
      have hB00 : B 0 0 = 1 := by
        have : (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (B 0 0 - 1) = 0 := by linear_combination -h10
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc)
      rw [hB00, mul_one] at h00
      exact hc (by linear_combination h00)
    apply QuotientGroup.eq.mpr
    have hx_mem : x ∈ upperB 2 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      exact hx10
    simpa using (upperB 2).inv_mem hx_mem
  dsimp only; rw [heq1 p hp, heq1 q hq]

private lemma springerFiber_one_not_subsingleton : ¬ Subsingleton (SpringerFiber 2 1) := by
  intro hsub
  have h1 : (QuotientGroup.mk 1 : GeneralLinearGroup (Fin 2) ℂ ⧸ upperB 2) ∈ SpringerFiber 2 1 := by
    intro x _
    simp [(upperB 2).one_mem]
  have hs : (QuotientGroup.mk matSwap : GeneralLinearGroup (Fin 2) ℂ ⧸ upperB 2) ∈ SpringerFiber 2 1 := by
    intro x _
    simp [(upperB 2).one_mem]
  have heq : (⟨QuotientGroup.mk 1, h1⟩ : SpringerFiber 2 1) = ⟨QuotientGroup.mk matSwap, hs⟩ :=
    Subsingleton.elim _ _
  have hq : (QuotientGroup.mk 1 : GeneralLinearGroup (Fin 2) ℂ ⧸ upperB 2) = QuotientGroup.mk matSwap :=
    congrArg Subtype.val heq
  have hmem : (1 : GeneralLinearGroup (Fin 2) ℂ)⁻¹ * matSwap ∈ upperB 2 := QuotientGroup.eq.mp hq
  have h10 : (matSwap : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    have := hmem (show (0 : Fin 2) < 1 by decide)
    simpa using this
  simp [matSwap] at h10

end OMA.P_mo_328145_R1_H2

open OMA.P_mo_328145_R1_H2
open OMA.S_mo_328145 (SpringerFiber)

theorem OMA.solution : OMA.R_mo_328145_R1.H2 := by
  intro g h hg hh _ ⟨e⟩
  haveI : Subsingleton (SpringerFiber 2 matJ) := springerFiber_J_subsingleton
  by_cases hg1 : g = 1
  · by_cases hh1 : h = 1
    · rw [hg1, hh1]
    · exfalso
      obtain ⟨ehJ⟩ := springerFiber_conj_equiv (unipotent_conj_J h hh hh1)
      haveI : Subsingleton (SpringerFiber 2 h) := ehJ.subsingleton
      have hsub_g : Subsingleton (SpringerFiber 2 g) := e.toEquiv.symm.subsingleton
      rw [hg1] at hsub_g
      exact springerFiber_one_not_subsingleton hsub_g
  · by_cases hh1 : h = 1
    · exfalso
      obtain ⟨egJ⟩ := springerFiber_conj_equiv (unipotent_conj_J g hg hg1)
      haveI : Subsingleton (SpringerFiber 2 g) := egJ.subsingleton
      have hsub_h : Subsingleton (SpringerFiber 2 h) := e.toEquiv.subsingleton
      rw [hh1] at hsub_h
      exact springerFiber_one_not_subsingleton hsub_h
    · exact (unipotent_conj_J h hh hh1).trans (unipotent_conj_J g hg hg1).symm
