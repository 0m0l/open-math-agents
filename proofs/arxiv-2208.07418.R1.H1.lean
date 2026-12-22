-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2208_07418_R1

/-!
# Proof of H1 for Identities with Coefficients in PSO(2r) (arXiv:2208.07418)

Proves `OMA.R_arxiv_2208_07418_R1.H1`, establishing non-constancy of `wordMap w` on `PSO(2r)`
for all `r ≥ 4` and all `d : ℕ` across three infinite families of non-constant words:
1. Pure (coefficient-free) words of arbitrary length, via a Hausdorff-Swierczkowski free group
   embedding `FreeGroup (Fin d) ↪ SO(3) ↪ PSO(2r)` verified by a mod-5 ping-pong invariant;
2. Arbitrary-coefficient 1-letter words;
3. Arbitrary-coefficient 2-letter words, using triviality of the center of `PSO(2r)` and the
   existence of an element of order greater than 2 in `PSO(2r)`.
-/

namespace OMA.P_arxiv_2208_07418_R1_H1

open OMA.S_arxiv_2208_07418 (PSO wordMap)
open scoped Matrix

/-! ### Section 1: Center of SO(n) and trivial center of PSO(2r) -/

private def signFlip {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun k => if k = i ∨ k = j then (-1 : ℝ) else 1)

private lemma signFlip_mem_SO {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    signFlip i j ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · unfold signFlip
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      split_ifs <;> norm_num
    · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
  · unfold signFlip
    rw [Matrix.det_diagonal]
    have hfilt : (Finset.univ.filter (fun k : Fin n => k = i ∨ k = j)) = {i, j} := by
      ext k
      simp
    rw [Finset.prod_ite, hfilt, Finset.prod_const_one, mul_one,
      Finset.prod_pair hij]
    norm_num

private lemma trace_signFlip {n : ℕ} {i j : Fin n} (hij : i ≠ j) (hn : 5 ≤ n) :
    Matrix.trace (signFlip i j) ≠ 0 := by
  have hterm : ∀ k : Fin n,
      (if k = i ∨ k = j then (-1 : ℝ) else 1) =
        1 - (if k = i then (2 : ℝ) else 0) - (if k = j then (2 : ℝ) else 0) := by
    intro k
    by_cases hki : k = i
    · subst hki
      simp [hij]
      norm_num
    · by_cases hkj : k = j
      · subst hkj
        simp [hki]
        norm_num
      · simp [hki, hkj]
  have htr : Matrix.trace (signFlip i j) = (n : ℝ) - 4 := by
    simp only [Matrix.trace, Matrix.diag_apply, signFlip, Matrix.diagonal_apply_eq, hterm,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [htr]
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private def rot90 {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun k => if k = i then (-1 : ℝ) else 1) * (Equiv.swap i j).permMatrix ℝ

private lemma permMatrix_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    (σ.permMatrix ℝ) a b = if σ a = b then (1 : ℝ) else 0 := by
  change (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ) a b = _
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma rot90_apply {n : ℕ} (i j a b : Fin n) :
    rot90 i j a b =
      (if a = i then (-1 : ℝ) else 1) * (if Equiv.swap i j a = b then (1 : ℝ) else 0) := by
  rw [rot90, Matrix.diagonal_mul, permMatrix_apply]

private lemma rot90_mem_SO {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    rot90 i j ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · let D : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal (fun k => if k = i then (-1 : ℝ) else 1)
    let P : Matrix (Fin n) (Fin n) ℝ := (Equiv.swap i j).permMatrix ℝ
    have hP : P * Pᵀ = 1 := by
      dsimp [P]
      rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
        Matrix.permMatrix_one]
    have hD : D * Dᵀ = 1 := by
      dsimp [D]
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        split_ifs <;> norm_num
      · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
    change (D * P) * (D * P)ᵀ = 1
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P Pᵀ Dᵀ, hP, Matrix.one_mul, hD]
  · rw [rot90, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permutation,
      Equiv.Perm.sign_swap hij]
    have hprod : (∏ k : Fin n, if k = i then (-1 : ℝ) else 1) = -1 := by
      simp [Finset.prod_ite_eq']
    rw [hprod]
    norm_num

private lemma trace_rot90 {n : ℕ} {i j : Fin n} (hij : i ≠ j) (hn : 5 ≤ n) :
    Matrix.trace (rot90 i j) ≠ 0 := by
  have hterm : ∀ k : Fin n,
      rot90 i j k k = 1 - (if k = i then (1 : ℝ) else 0) - (if k = j then (1 : ℝ) else 0) := by
    intro k
    rw [rot90_apply]
    by_cases hki : k = i
    · subst hki
      simp [Equiv.swap_apply_left, hij, hij.symm]
    · by_cases hkj : k = j
      · subst hkj
        simp [Equiv.swap_apply_right, hij, hki]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
  have htr : Matrix.trace (rot90 i j) = (n : ℝ) - 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, hterm, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  rw [htr]
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma exists_third_index {n : ℕ} (hn : 5 ≤ n) (p q : Fin n) :
    ∃ k : Fin n, k ≠ p ∧ k ≠ q := by
  let S : Finset (Fin n) := Finset.univ \ {p, q}
  have hcard : 0 < S.card := by
    have h1 : ({p, q} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have h2 : Finset.univ.card - ({p, q} : Finset (Fin n)).card ≤ S.card :=
      Finset.le_card_sdiff {p, q} Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard
  simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hk
  exact ⟨k, hk.1, hk.2⟩

private lemma eq_one_or_neg_one_of_comm {n : ℕ} (hn : 5 ≤ n)
    (A : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hD : ∀ i j : Fin n, i ≠ j → A.1 * signFlip i j = signFlip i j * A.1)
    (hR : ∀ i j : Fin n, i ≠ j → A.1 * rot90 i j = rot90 i j * A.1) :
    A.1 = 1 ∨ A.1 = -1 := by
  have hdiag : ∀ p q : Fin n, p ≠ q → A.1 p q = 0 := by
    intro p q hpq
    obtain ⟨k, hkp, hkq⟩ := exists_third_index hn p q
    have hcomm := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M p q) (hD p k hkp.symm)
    simp only [signFlip, Matrix.mul_diagonal, Matrix.diagonal_mul] at hcomm
    have hq : ¬ (q = p ∨ q = k) := by
      push Not
      exact ⟨hpq.symm, hkq.symm⟩
    simp only [hq, ↓reduceIte, mul_one, true_or, neg_mul, one_mul] at hcomm
    linarith
  have hconst : ∀ i j : Fin n, A.1 i i = A.1 j j := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hcomm := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) (hR i j hij)
      have hlhs : (A.1 * rot90 i j) i j = A.1 i i * rot90 i j i j := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_single i (fun k _ hki => ?_) (fun hi => absurd (Finset.mem_univ i) hi)
        rw [hdiag i k hki.symm, zero_mul]
      have hrhs : (rot90 i j * A.1) i j = rot90 i j i j * A.1 j j := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_single j (fun k _ hkj => ?_) (fun hj => absurd (Finset.mem_univ j) hj)
        rw [hdiag k j hkj, mul_zero]
      have hrij : rot90 i j i j = -1 := by
        rw [rot90_apply]
        simp [Equiv.swap_apply_left]
      rw [hlhs, hrhs, hrij] at hcomm
      linarith
  let i0 : Fin n := ⟨0, by omega⟩
  have horth : A.1 * A.1ᵀ = 1 := by simpa [Matrix.mem_orthogonalGroup_iff] using A.2.1
  have hsq : A.1 i0 i0 * A.1 i0 i0 = 1 := by
    have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i0 i0) horth
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h00
    have hsum : (∑ k : Fin n, A.1 i0 k * A.1ᵀ k i0) = A.1 i0 i0 * A.1 i0 i0 := by
      refine Finset.sum_eq_single i0 (fun k _ hki => ?_) (fun hi => absurd (Finset.mem_univ i0) hi)
      rw [hdiag i0 k hki.symm, zero_mul]
    rw [hsum] at h00
    exact h00
  have hc : A.1 i0 i0 = 1 ∨ A.1 i0 i0 = -1 := mul_self_eq_one_iff.mp hsq
  rcases hc with hc | hc
  · left
    ext p q
    by_cases hpq : p = q
    · subst hpq
      rw [hconst p i0, hc, Matrix.one_apply_eq]
    · rw [hdiag p q hpq, Matrix.one_apply_ne hpq]
  · right
    ext p q
    by_cases hpq : p = q
    · subst hpq
      rw [hconst p i0, hc, Matrix.neg_apply, Matrix.one_apply_eq]
    · rw [hdiag p q hpq, Matrix.neg_apply, Matrix.one_apply_ne hpq, neg_zero]

private lemma center_SO_eq_one_or_neg_one {n : ℕ} (hn : 5 ≤ n)
    {A : Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hA : A ∈ Subgroup.center (Matrix.specialOrthogonalGroup (Fin n) ℝ)) :
    A.1 = 1 ∨ A.1 = -1 := by
  refine eq_one_or_neg_one_of_comm hn A ?_ ?_
  · intro i j hij
    let D : Matrix.specialOrthogonalGroup (Fin n) ℝ := ⟨signFlip i j, signFlip_mem_SO hij⟩
    have h := (Subgroup.mem_center_iff.mp hA D).symm
    exact congrArg Subtype.val h
  · intro i j hij
    let R : Matrix.specialOrthogonalGroup (Fin n) ℝ := ⟨rot90 i j, rot90_mem_SO hij⟩
    have h := (Subgroup.mem_center_iff.mp hA R).symm
    exact congrArg Subtype.val h

private lemma center_PSO_eq_bot {r : ℕ} (hr : 4 ≤ r) :
    Subgroup.center (PSO r) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro q hq
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective q
  have hcomm_of_tr :
      ∀ B : Matrix.specialOrthogonalGroup (Fin (2 * r)) ℝ,
        Matrix.trace B.1 ≠ 0 → A.1 * B.1 = B.1 * A.1 := by
    intro B htr
    have hqB : (QuotientGroup.mk A : PSO r) * QuotientGroup.mk B =
        QuotientGroup.mk B * QuotientGroup.mk A :=
      (Subgroup.mem_center_iff.mp hq (QuotientGroup.mk B)).symm
    have hcomm_q : (QuotientGroup.mk (A * B * A⁻¹ * B⁻¹) : PSO r) = 1 := by
      have h1 : (QuotientGroup.mk (A * B * A⁻¹ * B⁻¹) : PSO r) =
          QuotientGroup.mk A * QuotientGroup.mk B *
            (QuotientGroup.mk A)⁻¹ * (QuotientGroup.mk B)⁻¹ := by
        simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [h1, hqB]
      group
    have hmem : A * B * A⁻¹ * B⁻¹ ∈
        Subgroup.center (Matrix.specialOrthogonalGroup (Fin (2 * r)) ℝ) :=
      (QuotientGroup.eq_one_iff _).mp hcomm_q
    have hpm := center_SO_eq_one_or_neg_one (by omega : 5 ≤ 2 * r) hmem
    have hmul : (A * B * A⁻¹ * B⁻¹).1 * (B.1 * A.1) = A.1 * B.1 := by
      have hgrp : (A * B * A⁻¹ * B⁻¹) * (B * A) = A * B := by group
      exact congrArg Subtype.val hgrp
    rcases hpm with h1 | hm1
    · rw [h1, Matrix.one_mul] at hmul
      exact hmul.symm
    · exfalso
      rw [hm1, Matrix.neg_mul, Matrix.one_mul] at hmul
      have hconj : A.1 * B.1 * A⁻¹.1 = -B.1 := by
        have hAA : A.1 * A⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
        calc
          A.1 * B.1 * A⁻¹.1 = (-(B.1 * A.1)) * A⁻¹.1 := by rw [← hmul]
          _ = -(B.1 * (A.1 * A⁻¹.1)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
          _ = -B.1 := by rw [hAA, Matrix.mul_one]
      have htr_eq : Matrix.trace (A.1 * B.1 * A⁻¹.1) = Matrix.trace B.1 := by
        have hAA' : A⁻¹.1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
        calc
          Matrix.trace (A.1 * B.1 * A⁻¹.1) = Matrix.trace (A⁻¹.1 * (A.1 * B.1)) :=
            Matrix.trace_mul_comm (A.1 * B.1) A⁻¹.1
          _ = Matrix.trace ((A⁻¹.1 * A.1) * B.1) := by rw [Matrix.mul_assoc]
          _ = Matrix.trace B.1 := by rw [hAA', Matrix.one_mul]
      have htr_neg : Matrix.trace (-B.1) = -Matrix.trace B.1 := Matrix.trace_neg B.1
      have h0 : Matrix.trace B.1 = -Matrix.trace B.1 :=
        htr_eq.symm.trans (by rw [hconj, htr_neg])
      exact htr (by linarith)
  have hApm : A.1 = 1 ∨ A.1 = -1 := by
    refine eq_one_or_neg_one_of_comm (by omega : 5 ≤ 2 * r) A ?_ ?_
    · intro i j hij
      exact hcomm_of_tr ⟨signFlip i j, signFlip_mem_SO hij⟩
        (trace_signFlip hij (by omega : 5 ≤ 2 * r))
    · intro i j hij
      exact hcomm_of_tr ⟨rot90 i j, rot90_mem_SO hij⟩
        (trace_rot90 hij (by omega : 5 ≤ 2 * r))
  have hAcent : A ∈ Subgroup.center (Matrix.specialOrthogonalGroup (Fin (2 * r)) ℝ) := by
    rw [Subgroup.mem_center_iff]
    intro X
    apply Subtype.ext
    rcases hApm with h1 | hm1
    · simp [h1]
    · simp [hm1]
  exact (QuotientGroup.eq_one_iff A).mpr hAcent

/-! ### Section 2: Block embedding SO(3) ↪ PSO(2r) and an element of order > 2 -/

private def blockEquiv (r : ℕ) (hr : 4 ≤ r) : Fin 3 ⊕ Fin (2 * r - 3) ≃ Fin (2 * r) :=
  finSumFinEquiv.trans (finCongr (by omega))

private def embedMat (r : ℕ) (hr : 4 ≤ r) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ :=
  Matrix.reindexRingEquiv ℝ (blockEquiv r hr) (Matrix.fromBlocks A 0 0 1)

private lemma embedMat_one (r : ℕ) (hr : 4 ≤ r) : embedMat r hr 1 = 1 := by
  simp [embedMat, Matrix.fromBlocks_one]

private lemma embedMat_mul (r : ℕ) (hr : 4 ≤ r) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    embedMat r hr (A * B) = embedMat r hr A * embedMat r hr B := by
  rw [embedMat, embedMat, embedMat, ← map_mul, Matrix.fromBlocks_multiply]
  simp

private lemma embedMat_transpose (r : ℕ) (hr : 4 ≤ r) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (embedMat r hr A)ᵀ = embedMat r hr Aᵀ := by
  change (Matrix.reindex (blockEquiv r hr) (blockEquiv r hr) (Matrix.fromBlocks A 0 0 1))ᵀ =
    Matrix.reindex (blockEquiv r hr) (blockEquiv r hr) (Matrix.fromBlocks Aᵀ 0 0 1)
  simp only [Matrix.transpose_reindex, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_one]

private lemma embedMat_det (r : ℕ) (hr : 4 ≤ r) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (embedMat r hr A).det = A.det := by
  change (Matrix.reindex (blockEquiv r hr) (blockEquiv r hr) (Matrix.fromBlocks A 0 0 1)).det =
    A.det
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

private lemma embedMat_mem_SO (r : ℕ) (hr : 4 ≤ r) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    embedMat r hr A ∈ Matrix.specialOrthogonalGroup (Fin (2 * r)) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hA ⊢
  exact ⟨by rw [embedMat_transpose, ← embedMat_mul, hA.1, embedMat_one],
    by rw [embedMat_det, hA.2]⟩

private def embedSO3Hom (r : ℕ) (hr : 4 ≤ r) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ →*
      Matrix.specialOrthogonalGroup (Fin (2 * r)) ℝ where
  toFun A := ⟨embedMat r hr A.1, embedMat_mem_SO r hr A.2⟩
  map_one' := Subtype.ext (embedMat_one r hr)
  map_mul' A B := Subtype.ext (embedMat_mul r hr A.1 B.1)

private def embedPSOHom (r : ℕ) (hr : 4 ≤ r) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ →* PSO r :=
  (QuotientGroup.mk'
    (Subgroup.center (Matrix.specialOrthogonalGroup (Fin (2 * r)) ℝ))).comp
    (embedSO3Hom r hr)

private lemma embedPSOHom_injective (r : ℕ) (hr : 4 ≤ r) :
    Function.Injective (embedPSOHom r hr) := by
  rw [injective_iff_map_eq_one]
  intro A hA
  have hcent : embedSO3Hom r hr A ∈
      Subgroup.center (Matrix.specialOrthogonalGroup (Fin (2 * r)) ℝ) :=
    (QuotientGroup.eq_one_iff _).mp hA
  have hpm := center_SO_eq_one_or_neg_one (by omega : 5 ≤ 2 * r) hcent
  rcases hpm with h1 | hm1
  · apply Subtype.ext
    have hfb : Matrix.fromBlocks A.1 (0 : Matrix (Fin 3) (Fin (2 * r - 3)) ℝ) 0
        (1 : Matrix (Fin (2 * r - 3)) (Fin (2 * r - 3)) ℝ) =
        Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0
        (1 : Matrix (Fin (2 * r - 3)) (Fin (2 * r - 3)) ℝ) := by
      apply (Matrix.reindexRingEquiv ℝ (blockEquiv r hr)).injective
      change embedMat r hr A.1 = embedMat r hr 1
      rw [embedMat_one]
      exact h1
    ext i j
    have hij := congrArg
      (fun M : Matrix (Fin 3 ⊕ Fin (2 * r - 3)) (Fin 3 ⊕ Fin (2 * r - 3)) ℝ =>
        M (Sum.inl i) (Sum.inl j)) hfb
    simpa [Matrix.fromBlocks_apply₁₁] using hij
  · exfalso
    let idx : Fin (2 * r - 3) := ⟨0, by omega⟩
    let k : Fin (2 * r) := blockEquiv r hr (Sum.inr idx)
    have hkk := congrArg (fun M : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ => M k k) hm1
    have hlhs : embedMat r hr A.1 k k = 1 := by
      change Matrix.reindex (blockEquiv r hr) (blockEquiv r hr)
        (Matrix.fromBlocks A.1 0 0 1) (blockEquiv r hr (Sum.inr idx))
        (blockEquiv r hr (Sum.inr idx)) = 1
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂]
    have hrhs : (-1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ) k k = -1 := by
      simp [Matrix.neg_apply, Matrix.one_apply_eq]
    have hcontra : (1 : ℝ) = -1 := hlhs.symm.trans (hkk.trans hrhs)
    norm_num at hcontra

private def cyc3Mat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; 1, 0, 0; 0, 1, 0]

private lemma cyc3Mat_mem_SO : cyc3Mat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [cyc3Mat, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [Matrix.det_fin_three]
    simp [cyc3Mat]

private def cyc3SO3 : Matrix.specialOrthogonalGroup (Fin 3) ℝ := ⟨cyc3Mat, cyc3Mat_mem_SO⟩

private lemma cyc3SO3_sq_ne_one : cyc3SO3 * cyc3SO3 ≠ 1 := by
  intro h
  have h00 := congrArg (fun M : Matrix.specialOrthogonalGroup (Fin 3) ℝ => M.1 0 0) h
  have hlhs : (cyc3SO3 * cyc3SO3).1 0 0 = 0 := by
    simp [cyc3SO3, cyc3Mat]
  have hrhs : (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 0 0 = 1 := by
    simp
  rw [hlhs, hrhs] at h00
  norm_num at h00

private lemma exists_sq_ne_one (r : ℕ) (hr : 4 ≤ r) : ∃ c : PSO r, c * c ≠ 1 := by
  refine ⟨embedPSOHom r hr cyc3SO3, fun h => cyc3SO3_sq_ne_one ?_⟩
  apply embedPSOHom_injective r hr
  rw [map_mul, map_one]
  exact h

/-! ### Section 3: Hausdorff-Swierczkowski F_2 ↪ SO(3) via mod-5 ping-pong -/

private noncomputable def rotA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3 / 5, -4 / 5, 0; 4 / 5, 3 / 5, 0; 0, 0, 1]

private noncomputable def rotB : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 3 / 5, -4 / 5; 0, 4 / 5, 3 / 5]

private lemma rotA_mem_SO : rotA ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotA, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · rw [Matrix.det_fin_three]
    simp [rotA]
    norm_num

private lemma rotB_mem_SO : rotB ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotB, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · rw [Matrix.det_fin_three]
    simp [rotB]
    norm_num

private noncomputable def rotASO3 : Matrix.specialOrthogonalGroup (Fin 3) ℝ := ⟨rotA, rotA_mem_SO⟩
private noncomputable def rotBSO3 : Matrix.specialOrthogonalGroup (Fin 3) ℝ := ⟨rotB, rotB_mem_SO⟩

private noncomputable def genSO3 (g : Fin 2 × Bool) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  if g.1 = 0 then cond g.2 rotASO3 rotASO3⁻¹
  else cond g.2 rotBSO3 rotBSO3⁻¹

private def genInt (g : Fin 2 × Bool) : Matrix (Fin 3) (Fin 3) ℤ :=
  if g.1 = 0 then
    cond g.2 !![3, -4, 0; 4, 3, 0; 0, 0, 5] !![3, 4, 0; -4, 3, 0; 0, 0, 5]
  else
    cond g.2 !![5, 0, 0; 0, 3, -4; 0, 4, 3] !![5, 0, 0; 0, 3, 4; 0, -4, 3]

private lemma inv_val_eq_transpose (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (U⁻¹).1 = U.1ᵀ := by
  change (star U).1 = U.1ᵀ
  rw [Matrix.specialUnitaryGroup.coe_star]
  rfl

private lemma genInt_cast (g : Fin 2 × Bool) (i j : Fin 3) :
    (genInt g i j : ℝ) = (5 : ℝ) * (genSO3 g).1 i j := by
  rcases g with ⟨a, b⟩
  fin_cases a <;> cases b <;> fin_cases i <;> fin_cases j <;>
    simp [genInt, genSO3, inv_val_eq_transpose, rotASO3, rotBSO3, rotA, rotB] <;> norm_num

private def e2Int : Fin 3 → ℤ := ![0, 1, 0]
private def e2Real : Fin 3 → ℝ := ![0, 1, 0]

private def evalVecInt : List (Fin 2 × Bool) → (Fin 3 → ℤ)
  | [] => e2Int
  | g :: t => (genInt g).mulVec (evalVecInt t)

private noncomputable def evalWordSO3 :
    List (Fin 2 × Bool) → Matrix.specialOrthogonalGroup (Fin 3) ℝ
  | [] => 1
  | g :: t => genSO3 g * evalWordSO3 t

private lemma evalVecInt_cast (W : List (Fin 2 × Bool)) (i : Fin 3) :
    (evalVecInt W i : ℝ) =
      (5 : ℝ) ^ W.length * (evalWordSO3 W).1.mulVec e2Real i := by
  induction W generalizing i with
  | nil =>
    fin_cases i <;> simp [evalVecInt, evalWordSO3, e2Int, e2Real]
  | cons g t ih =>
    have hstep : evalVecInt (g :: t) i = ∑ j : Fin 3, genInt g i j * evalVecInt t j := rfl
    have hmul : ((genSO3 g * evalWordSO3 t).1.mulVec e2Real) i =
        ∑ j : Fin 3, (genSO3 g).1 i j * ((evalWordSO3 t).1.mulVec e2Real j) := by
      change ((genSO3 g).1 * (evalWordSO3 t).1).mulVec e2Real i = _
      rw [← Matrix.mulVec_mulVec]
      rfl
    rw [hstep, evalWordSO3, List.length_cons, hmul, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul, genInt_cast, ih j, pow_succ']
    ring

private def mod5Vec (v : Fin 3 → ℤ) : Fin 3 → ZMod 5 := fun i => (v i : ZMod 5)

private def PingPongInv (g : Fin 2 × Bool) (v : Fin 3 → ZMod 5) : Prop :=
  if g.1 = 0 then
    v 0 ≠ 0 ∧ v 1 = (cond g.2 (3 : ZMod 5) 2) * v 0 ∧ v 2 = 0
  else
    v 0 = 0 ∧ v 1 ≠ 0 ∧ v 2 = (cond g.2 (3 : ZMod 5) 2) * v 1

private lemma pingPong_base (g : Fin 2 × Bool) :
    PingPongInv g (mod5Vec ((genInt g).mulVec e2Int)) := by
  rcases g with ⟨a, b⟩
  fin_cases a <;> cases b <;>
    simp [PingPongInv, mod5Vec, genInt, e2Int, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    decide

private lemma zmod5_mul_ne_zero {c t : ZMod 5} (hc : c ≠ 0) (ht : t ≠ 0) : c * t ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact mul_ne_zero hc ht

private def genMod5 (g : Fin 2 × Bool) (u : Fin 3 → ZMod 5) : Fin 3 → ZMod 5 :=
  if g.1 = 0 then
    cond g.2
      ![3 * u 0 + u 1, 4 * u 0 + 3 * u 1, 0]
      ![3 * u 0 + 4 * u 1, u 0 + 3 * u 1, 0]
  else
    cond g.2
      ![0, 3 * u 1 + u 2, 4 * u 1 + 3 * u 2]
      ![0, 3 * u 1 + 4 * u 2, u 1 + 3 * u 2]

private lemma genInt_mulVec_mod5 (g : Fin 2 × Bool) (u : Fin 3 → ZMod 5) :
    (fun i : Fin 3 => ∑ j : Fin 3, (genInt g i j : ZMod 5) * u j) = genMod5 g u := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  have hm4 : (-4 : ZMod 5) = 1 := by decide
  ext i
  rcases g with ⟨a, b⟩
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  rcases ha with rfl | rfl <;> cases b <;> fin_cases i <;>
    simp [genInt, genMod5, Fin.sum_univ_three, h5, hm4]

private lemma pingPong_step_zmod (g h : Fin 2 × Bool) (hred : g.1 ≠ h.1 ∨ g.2 = h.2)
    (u : Fin 3 → ZMod 5) (hu : PingPongInv h u) :
    PingPongInv g (fun i => ∑ j : Fin 3, (genInt g i j : ZMod 5) * u j) := by
  rw [genInt_mulVec_mod5]
  have h33 : (3 : ZMod 5) * 3 = 4 := by decide
  have h23 : (2 : ZMod 5) * 3 = 1 := by decide
  have h24 : (2 : ZMod 5) * 4 = 3 := by decide
  have h6 : (3 : ZMod 5) + 3 = 1 := by decide
  have h11 : (3 : ZMod 5) + 4 * 2 = 1 := by decide
  have h4ne : (4 : ZMod 5) ≠ 0 := by decide
  have hlin2 : ∀ x y : ZMod 5, x + 3 * y = 2 * (3 * x + 4 * y) := by
    intro x y
    calc
      x + 3 * y = (2 * 3) * x + (2 * 4) * y := by rw [h23, h24, one_mul]
      _ = 2 * (3 * x + 4 * y) := by ring
  have hlin3 : ∀ x y : ZMod 5, 4 * x + 3 * y = 3 * (3 * x + y) := by
    intro x y
    calc
      4 * x + 3 * y = (3 * 3) * x + 3 * y := by rw [h33]
      _ = 3 * (3 * x + y) := by ring
  rcases g with ⟨a, b⟩
  rcases h with ⟨c, d⟩
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> cases b <;> cases d
  · simp [PingPongInv, genMod5] at hu ⊢
    refine ⟨?_, hlin2 _ _⟩
    rw [hu.2.1]
    have : (3 : ZMod 5) * u 0 + 4 * (2 * u 0) = (3 + 4 * 2) * u 0 := by ring
    rw [this, h11, one_mul]; exact hu.1
  · exfalso; simp at hred
  · exfalso; simp at hred
  · simp [PingPongInv, genMod5] at hu ⊢
    refine ⟨?_, hlin3 _ _⟩
    rw [hu.2.1]
    have : (3 : ZMod 5) * u 0 + 3 * u 0 = (3 + 3) * u 0 := by ring
    rw [this, h6, one_mul]; exact hu.1
  · simp [PingPongInv, genMod5] at hu ⊢
    refine ⟨?_, hlin2 _ _⟩
    rw [hu.1, mul_zero, zero_add]; exact zmod5_mul_ne_zero h4ne hu.2.1
  · simp [PingPongInv, genMod5] at hu ⊢
    refine ⟨?_, hlin2 _ _⟩
    rw [hu.1, mul_zero, zero_add]; exact zmod5_mul_ne_zero h4ne hu.2.1
  · simp [PingPongInv, genMod5] at hu ⊢
    refine ⟨?_, hlin3 _ _⟩
    rw [hu.1, mul_zero, zero_add]; exact hu.2.1
  · simp [PingPongInv, genMod5] at hu ⊢
    refine ⟨?_, hlin3 _ _⟩
    rw [hu.1, mul_zero, zero_add]; exact hu.2.1
  · simp [PingPongInv, genMod5] at hu ⊢
    refine ⟨?_, hlin2 _ _⟩
    rw [hu.2.1, hu.2.2, mul_zero, add_zero]
    have : (3 : ZMod 5) * (2 * u 0) = (2 * 3) * u 0 := by ring
    rw [this, h23, one_mul]; exact hu.1
  · simp [PingPongInv, genMod5] at hu ⊢
    refine ⟨?_, hlin2 _ _⟩
    rw [hu.2.1, hu.2.2, mul_zero, add_zero, ← mul_assoc, h33]
    exact zmod5_mul_ne_zero h4ne hu.1
  · simp [PingPongInv, genMod5] at hu ⊢
    refine ⟨?_, hlin3 _ _⟩
    rw [hu.2.1, hu.2.2, add_zero]
    have : (3 : ZMod 5) * (2 * u 0) = (2 * 3) * u 0 := by ring
    rw [this, h23, one_mul]; exact hu.1
  · simp [PingPongInv, genMod5] at hu ⊢
    refine ⟨?_, hlin3 _ _⟩
    rw [hu.2.1, hu.2.2, add_zero, ← mul_assoc, h33]
    exact zmod5_mul_ne_zero h4ne hu.1
  · simp [PingPongInv, genMod5] at hu ⊢
    refine ⟨?_, hlin2 _ _⟩
    rw [hu.2.2]
    have : (3 : ZMod 5) * u 1 + 4 * (2 * u 1) = (3 + 4 * 2) * u 1 := by ring
    rw [this, h11, one_mul]; exact hu.2.1
  · exfalso; simp at hred
  · exfalso; simp at hred
  · simp [PingPongInv, genMod5] at hu ⊢
    refine ⟨?_, hlin3 _ _⟩
    rw [hu.2.2]
    have : (3 : ZMod 5) * u 1 + 3 * u 1 = (3 + 3) * u 1 := by ring
    rw [this, h6, one_mul]; exact hu.2.1

private def IsReduced {α : Type*} : List (α × Bool) → Prop
  | [] => True
  | [_] => True
  | (a, b) :: (c, d) :: t => (a ≠ c ∨ b = d) ∧ IsReduced ((c, d) :: t)

private lemma pingPong_evalVecInt :
    ∀ (W : List (Fin 2 × Bool)) (g : Fin 2 × Bool) (t : List (Fin 2 × Bool)),
      W = g :: t → IsReduced W → PingPongInv g (mod5Vec (evalVecInt W))
  | _, g, [], rfl, _ => pingPong_base g
  | _, g, h :: t, rfl, hred => by
    have ih : PingPongInv h (mod5Vec (evalVecInt (h :: t))) :=
      pingPong_evalVecInt (h :: t) h t rfl hred.2
    have hmod : mod5Vec (evalVecInt (g :: h :: t)) =
        fun i => ∑ j : Fin 3, (genInt g i j : ZMod 5) * mod5Vec (evalVecInt (h :: t)) j := by
      ext i
      simp [mod5Vec, evalVecInt, Matrix.mulVec, dotProduct]
    rw [hmod]
    exact pingPong_step_zmod g h hred.1 _ ih

private lemma evalWordSO3_ne_one {W : List (Fin 2 × Bool)} (hne : W ≠ []) (hred : IsReduced W) :
    evalWordSO3 W ≠ 1 := by
  cases W with
  | nil => exact absurd rfl hne
  | cons g t =>
    intro heq
    have hpp := pingPong_evalVecInt (g :: t) g t rfl hred
    have hzero : ∀ i : Fin 3, mod5Vec (evalVecInt (g :: t)) i = 0 := by
      intro i
      have hR := evalVecInt_cast (g :: t) i
      rw [heq] at hR
      have h1 : (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1.mulVec e2Real i = (e2Int i : ℝ) := by
        fin_cases i <;> simp [e2Real, e2Int]
      rw [h1] at hR
      have hZ : evalVecInt (g :: t) i = (5 : ℤ) ^ (g :: t).length * e2Int i := by
        exact_mod_cast hR
      simp only [mod5Vec, hZ, List.length_cons, Int.cast_mul, Int.cast_pow]
      have h5 : ((5 : ℤ) : ZMod 5) = 0 := by decide
      rw [h5, zero_pow (Nat.succ_ne_zero t.length), zero_mul]
    unfold PingPongInv at hpp
    split_ifs at hpp
    · exact hpp.1 (hzero 0)
    · exact hpp.2.1 (hzero 1)

/-! ### Section 4: Embedding FreeGroup (Fin d) ↪ SO(3) ↪ PSO(2r) -/

private lemma evalWordSO3_append (W₁ W₂ : List (Fin 2 × Bool)) :
    evalWordSO3 (W₁ ++ W₂) = evalWordSO3 W₁ * evalWordSO3 W₂ := by
  induction W₁ with
  | nil => simp [evalWordSO3]
  | cons g t ih => simp [evalWordSO3, ih, mul_assoc]

private lemma evalWordSO3_replicate_true (n : ℕ) :
    evalWordSO3 (List.replicate n (0, true)) = rotASO3 ^ n := by
  induction n with
  | zero => simp [evalWordSO3]
  | succ n ih =>
    rw [List.replicate_succ, evalWordSO3, ih, pow_succ']
    rfl

private lemma evalWordSO3_replicate_false (n : ℕ) :
    evalWordSO3 (List.replicate n (0, false)) = rotASO3⁻¹ ^ n := by
  induction n with
  | zero => simp [evalWordSO3]
  | succ n ih =>
    rw [List.replicate_succ, evalWordSO3, ih, pow_succ']
    rfl

private def aPow (z : ℤ) : List (Fin 2 × Bool) :=
  if 0 ≤ z then List.replicate z.toNat (0, true)
  else List.replicate (-z).toNat (0, false)

private lemma evalWordSO3_aPow (z : ℤ) : evalWordSO3 (aPow z) = rotASO3 ^ z := by
  unfold aPow
  split_ifs with hz
  · rw [evalWordSO3_replicate_true, ← zpow_natCast, Int.toNat_of_nonneg hz]
  · have hneg : 0 ≤ -z := by omega
    rw [evalWordSO3_replicate_false, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg hneg,
      zpow_neg, inv_inv]

private lemma isReduced_replicate {α : Type*} (n : ℕ) (x : α × Bool) :
    IsReduced (List.replicate n x) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    cases n with
    | zero => trivial
    | succ m => exact ⟨Or.inr rfl, ih⟩

private lemma isReduced_aPow (z : ℤ) : IsReduced (aPow z) := by
  unfold aPow
  split_ifs <;> exact isReduced_replicate _ _

private lemma isReduced_append {α : Type*} {L₁ L₂ : List (α × Bool)}
    (h₁ : IsReduced L₁) (h₂ : IsReduced L₂)
    (hjoin : ∀ x y, L₁.getLast? = some x → L₂.head? = some y → x.1 ≠ y.1 ∨ x.2 = y.2) :
    IsReduced (L₁ ++ L₂) := by
  induction L₁ with
  | nil => simpa using h₂
  | cons a t ih =>
    cases t with
    | nil =>
      cases L₂ with
      | nil => trivial
      | cons b s =>
        exact ⟨hjoin a b rfl rfl, h₂⟩
    | cons b s =>
      refine ⟨h₁.1, ih h₁.2 ?_⟩
      intro x y hx hy
      exact hjoin x y (by simpa using hx) hy

private lemma aPow_mem_fst {z : ℤ} {x : Fin 2 × Bool} (hx : x ∈ aPow z) : x.1 = 0 := by
  unfold aPow at hx
  split_ifs at hx
  · rw [List.mem_replicate] at hx
    rw [hx.2]
  · rw [List.mem_replicate] at hx
    rw [hx.2]

private lemma aPow_ne_nil {z : ℤ} (hz : z ≠ 0) : aPow z ≠ [] := by
  unfold aPow
  split_ifs with h0
  · rw [ne_eq, List.replicate_eq_nil_iff]
    omega
  · rw [ne_eq, List.replicate_eq_nil_iff]
    omega

private lemma aPow_zero : aPow 0 = [] := by
  simp [aPow]

private def encodeAux {d : ℕ} (last : ℕ) : List (Fin d × Bool) → List (Fin 2 × Bool)
  | [] => aPow (-(last : ℤ))
  | (i, b) :: rest =>
      aPow ((i.val + 1 : ℤ) - (last : ℤ)) ++ [(1, b)] ++ encodeAux (i.val + 1) rest

private noncomputable def genD {d : ℕ} (i : Fin d) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rotASO3 ^ (i.val + 1 : ℤ) * rotBSO3 * rotASO3 ^ (-(i.val + 1 : ℤ))

private lemma evalWordSO3_encodeAux {d : ℕ} (last : ℕ) (L : List (Fin d × Bool)) :
    evalWordSO3 (encodeAux last L) =
      rotASO3 ^ (-(last : ℤ)) * FreeGroup.lift genD (FreeGroup.mk L) := by
  induction L generalizing last with
  | nil =>
    simp [encodeAux, evalWordSO3_aPow, FreeGroup.lift_mk]
  | cons p rest ih =>
    rcases p with ⟨i, b⟩
    simp only [encodeAux, List.append_assoc, evalWordSO3_append, evalWordSO3_aPow, ih]
    have hsingle : evalWordSO3 [(1, b)] = cond b rotBSO3 rotBSO3⁻¹ := by
      simp [evalWordSO3, genSO3]
    rw [hsingle]
    have hsplit : rotASO3 ^ ((i.val + 1 : ℤ) - (last : ℤ)) =
        rotASO3 ^ (-(last : ℤ)) * rotASO3 ^ (i.val + 1 : ℤ) := by
      rw [← zpow_add]
      congr 1
      omega
    have hgen : cond b (genD i) (genD i)⁻¹ =
        rotASO3 ^ (i.val + 1 : ℤ) * cond b rotBSO3 rotBSO3⁻¹ * rotASO3 ^ (-(i.val + 1 : ℤ)) := by
      cases b
      · simp only [cond_false, genD, mul_inv_rev, ← zpow_neg, neg_neg, mul_assoc]
      · simp only [cond_true, genD]
    have hmk : FreeGroup.lift genD (FreeGroup.mk ((i, b) :: rest)) =
        cond b (genD i) (genD i)⁻¹ * FreeGroup.lift genD (FreeGroup.mk rest) := by
      simp [FreeGroup.lift_mk]
    have hcast : (-((i.val + 1 : ℕ) : ℤ)) = -((i.val : ℤ) + 1) := by
      push_cast
      ring
    rw [hsplit, hmk, hgen, hcast]
    simp only [mul_assoc]

private lemma encodeAux_ne_nil {d : ℕ} (last : ℕ) {L : List (Fin d × Bool)} (hL : L ≠ []) :
    encodeAux last L ≠ [] := by
  cases L with
  | nil => exact absurd rfl hL
  | cons p rest =>
    rcases p with ⟨i, b⟩
    intro h
    have hmem : (1, b) ∈ encodeAux last ((i, b) :: rest) := by
      simp [encodeAux]
    rw [h] at hmem
    simp at hmem

private lemma encodeAux_head_spec {d : ℕ} (last : ℕ) (L : List (Fin d × Bool))
    (y : Fin 2 × Bool) (hy : (encodeAux last L).head? = some y) :
    y.1 = 0 ∨ ∃ (j : Fin d) (c : Bool) (rest : List (Fin d × Bool)),
      L = (j, c) :: rest ∧ j.val + 1 = last ∧ y = (1, c) := by
  cases L with
  | nil =>
    left
    exact aPow_mem_fst (List.mem_of_head? hy)
  | cons p rest =>
    rcases p with ⟨j, c⟩
    by_cases hj : j.val + 1 = last
    · right
      refine ⟨j, c, rest, rfl, hj, ?_⟩
      have h0 : (j.val + 1 : ℤ) - (last : ℤ) = 0 := by omega
      simp only [encodeAux, h0, aPow_zero, List.nil_append, List.cons_append,
        List.head?_cons, Option.some.injEq] at hy
      exact hy.symm
    · left
      have hne : (j.val + 1 : ℤ) - (last : ℤ) ≠ 0 := by omega
      have ha : aPow ((j.val + 1 : ℤ) - (last : ℤ)) ≠ [] := aPow_ne_nil hne
      simp only [encodeAux, List.append_assoc] at hy
      rw [List.head?_append_of_ne_nil _ ha] at hy
      exact aPow_mem_fst (List.mem_of_head? hy)

private lemma isReduced_tail {α : Type*} {x : α × Bool} {t : List (α × Bool)}
    (h : IsReduced (x :: t)) : IsReduced t := by
  cases t with
  | nil => trivial
  | cons y s => exact h.2

private lemma isReduced_encodeAux {d : ℕ} (last : ℕ) (L : List (Fin d × Bool))
    (hL : IsReduced L) : IsReduced (encodeAux last L) := by
  induction L generalizing last with
  | nil => exact isReduced_aPow _
  | cons p rest ih =>
    rcases p with ⟨i, b⟩
    simp only [encodeAux, List.append_assoc]
    refine isReduced_append (isReduced_aPow _) ?_ ?_
    · refine isReduced_append trivial (ih (i.val + 1) (isReduced_tail hL)) ?_
      intro x y hx hy
      simp only [List.getLast?_singleton, Option.some.injEq] at hx
      subst hx
      rcases encodeAux_head_spec (i.val + 1) rest y hy with hy0 | ⟨j, c, rest', hrest, hji, hy1⟩
      · left
        rw [hy0]
        simp
      · right
        subst hrest
        have heq : i = j := Fin.ext (by omega)
        have hstep : i ≠ j ∨ b = c := hL.1
        have hbc : b = c := hstep.resolve_left (not_not.mpr heq)
        rw [hy1]
        exact hbc
    · intro x y hx hy
      left
      have hx0 : x.1 = 0 := aPow_mem_fst (List.mem_of_getLast? hx)
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hy
      rw [hx0, ← hy]
      simp

private lemma isReduced_of_no_cancel {α : Type*} :
    ∀ L : List (α × Bool),
      (∀ L₁ L₂ x b, L ≠ L₁ ++ (x, b) :: (x, !b) :: L₂) → IsReduced L
  | [], _ => trivial
  | [_], _ => trivial
  | (a, b) :: (c, d) :: t, h => by
    refine ⟨?_, isReduced_of_no_cancel ((c, d) :: t) fun L₁ L₂ x b' heq =>
      h ((a, b) :: L₁) L₂ x b' (by simp [heq])⟩
    by_cases hac : a = c
    · right
      by_contra hbd
      have hd : d = !b := by
        cases b <;> cases d <;> simp_all
      exact h [] t a b (by simp [hac, hd])
    · exact Or.inl hac

private lemma isReduced_toWord {d : ℕ} (u : FreeGroup (Fin d)) :
    IsReduced (FreeGroup.toWord u) := by
  refine isReduced_of_no_cancel (FreeGroup.toWord u) fun L₁ L₂ x b heq => ?_
  have hred : FreeGroup.reduce (FreeGroup.toWord u) = L₁ ++ (x, b) :: (x, !b) :: L₂ := by
    rw [FreeGroup.reduce_toWord, heq]
  exact FreeGroup.reduce.not hred

private noncomputable def freeGroupEmbedSO3 (d : ℕ) :
    FreeGroup (Fin d) →* Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  FreeGroup.lift genD

private lemma freeGroupEmbedSO3_injective (d : ℕ) :
    Function.Injective (freeGroupEmbedSO3 d) := by
  rw [injective_iff_map_eq_one]
  intro u hu
  by_contra hne
  have hLne : FreeGroup.toWord u ≠ [] := by
    intro hnil
    exact hne (FreeGroup.toWord_eq_nil_iff.mp hnil)
  have hLred : IsReduced (FreeGroup.toWord u) := isReduced_toWord u
  have hWne : encodeAux 0 (FreeGroup.toWord u) ≠ [] := encodeAux_ne_nil 0 hLne
  have hWred : IsReduced (encodeAux 0 (FreeGroup.toWord u)) := isReduced_encodeAux 0 _ hLred
  have heval : evalWordSO3 (encodeAux 0 (FreeGroup.toWord u)) = 1 := by
    rw [evalWordSO3_encodeAux, FreeGroup.mk_toWord]
    simpa [freeGroupEmbedSO3] using hu
  exact evalWordSO3_ne_one hWne hWred heval

private noncomputable def freeGroupEmbedPSO (r d : ℕ) (hr : 4 ≤ r) : FreeGroup (Fin d) →* PSO r :=
  (embedPSOHom r hr).comp (freeGroupEmbedSO3 d)

private lemma freeGroupEmbedPSO_injective (r d : ℕ) (hr : 4 ≤ r) :
    Function.Injective (freeGroupEmbedPSO r d hr) :=
  (embedPSOHom_injective r hr).comp (freeGroupEmbedSO3_injective d)

/-! ### Section 5: Non-constancy across pure, 1-letter, and 2-letter words -/

private lemma freeGroup_lift_one {G : Type} [Group G] {d : ℕ} (u : FreeGroup (Fin d)) :
    FreeGroup.lift (fun _ : Fin d => (1 : G)) u = 1 := by
  have h : FreeGroup.lift (fun _ : Fin d => (1 : G)) = (1 : FreeGroup (Fin d) →* G) := by
    apply FreeGroup.ext_hom
    intro i
    simp
  rw [h]
  rfl

private lemma wordMap_pure_nonconst {r d : ℕ} (hr : 4 ≤ r)
    {w : Monoid.Coprod (PSO r) (FreeGroup (Fin d))}
    (hw : w ∉ Set.range
      (Monoid.Coprod.inl : PSO r →* Monoid.Coprod (PSO r) (FreeGroup (Fin d))))
    (hpure : w ∈ Set.range
      (Monoid.Coprod.inr : FreeGroup (Fin d) →* Monoid.Coprod (PSO r) (FreeGroup (Fin d)))) :
    ∃ x y : Fin d → PSO r, wordMap w x ≠ wordMap w y := by
  obtain ⟨u, rfl⟩ := hpure
  have hu : u ≠ 1 := by
    intro h1
    apply hw
    refine ⟨1, ?_⟩
    rw [h1, map_one, map_one]
  let ψ : FreeGroup (Fin d) →* PSO r := freeGroupEmbedPSO r d hr
  refine ⟨fun i => ψ (FreeGroup.of i), fun _ => 1, ?_⟩
  have hlift : FreeGroup.lift (fun i => ψ (FreeGroup.of i)) = ψ := by
    apply FreeGroup.ext_hom
    intro i
    simp
  simp only [wordMap, Monoid.Coprod.lift_apply_inr, hlift, freeGroup_lift_one]
  intro heq
  apply hu
  apply freeGroupEmbedPSO_injective r d hr
  rw [map_one]
  exact heq

private lemma wordMap_one_letter_nonconst {r d : ℕ} (hr : 4 ≤ r)
    (g₀ g₁ : PSO r) (i : Fin d) (b : Bool) :
    ∃ x y : Fin d → PSO r,
      wordMap (Monoid.Coprod.inl g₀ * Monoid.Coprod.inr (FreeGroup.mk [(i, b)]) *
        Monoid.Coprod.inl g₁) x ≠
      wordMap (Monoid.Coprod.inl g₀ * Monoid.Coprod.inr (FreeGroup.mk [(i, b)]) *
        Monoid.Coprod.inl g₁) y := by
  obtain ⟨c, hc2⟩ := exists_sq_ne_one r hr
  have hc : c ≠ 1 := by
    intro h1
    apply hc2
    rw [h1, mul_one]
  refine ⟨fun _ => 1, Function.update (fun _ => 1) i c, ?_⟩
  simp only [wordMap, map_mul, Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inr,
    MonoidHom.id_apply, FreeGroup.lift_mk, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Function.update_self]
  intro heq
  have hmid : cond b (1 : PSO r) 1⁻¹ = cond b c c⁻¹ :=
    mul_left_cancel (mul_right_cancel heq)
  cases b
  · simp only [cond_false, inv_one] at hmid
    exact hc (inv_eq_one.mp hmid.symm)
  · simp only [cond_true] at hmid
    exact hc hmid.symm

private lemma mk_singleton_cancel_tf {d : ℕ} (i : Fin d) :
    FreeGroup.mk [(i, true)] * FreeGroup.mk [(i, false)] = 1 := by
  rw [FreeGroup.mul_mk, FreeGroup.one_eq_mk]
  change FreeGroup.mk [(i, true), (i, false)] = FreeGroup.mk []
  exact Quot.sound FreeGroup.Red.Step.cons_not

private lemma mk_singleton_cancel_ft {d : ℕ} (i : Fin d) :
    FreeGroup.mk [(i, false)] * FreeGroup.mk [(i, true)] = 1 := by
  rw [FreeGroup.mul_mk, FreeGroup.one_eq_mk]
  change FreeGroup.mk [(i, false), (i, true)] = FreeGroup.mk []
  exact Quot.sound (@FreeGroup.Red.Step.cons_not_rev _ [] i true)

private lemma coprod_cancel_middle {r d : ℕ} (g₀ g₂ : PSO r) (u v : FreeGroup (Fin d))
    (huv : u * v = 1) :
    Monoid.Coprod.inl g₀ * Monoid.Coprod.inr u * Monoid.Coprod.inl (1 : PSO r) *
      Monoid.Coprod.inr v * Monoid.Coprod.inl g₂ = Monoid.Coprod.inl (g₀ * g₂) := by
  calc
    Monoid.Coprod.inl g₀ * Monoid.Coprod.inr u * Monoid.Coprod.inl (1 : PSO r) *
        Monoid.Coprod.inr v * Monoid.Coprod.inl g₂
      = Monoid.Coprod.inl g₀ * (Monoid.Coprod.inr u * Monoid.Coprod.inr v) *
          Monoid.Coprod.inl g₂ := by
        rw [map_one, mul_one, mul_assoc (Monoid.Coprod.inl g₀)]
    _ = Monoid.Coprod.inl g₀ * Monoid.Coprod.inr (u * v) * Monoid.Coprod.inl g₂ := by
        rw [← map_mul]
    _ = Monoid.Coprod.inl g₀ * Monoid.Coprod.inl g₂ := by
        rw [huv, map_one, mul_one]
    _ = Monoid.Coprod.inl (g₀ * g₂) := (map_mul _ _ _).symm

private lemma wordMap_two_letter_nonconst {r d : ℕ} (hr : 4 ≤ r)
    {w : Monoid.Coprod (PSO r) (FreeGroup (Fin d))}
    (hw : w ∉ Set.range
      (Monoid.Coprod.inl : PSO r →* Monoid.Coprod (PSO r) (FreeGroup (Fin d))))
    (g₀ g₁ g₂ : PSO r) (i j : Fin d) (b₁ b₂ : Bool)
    (heq_w : w = Monoid.Coprod.inl g₀ * Monoid.Coprod.inr (FreeGroup.mk [(i, b₁)]) *
      Monoid.Coprod.inl g₁ * Monoid.Coprod.inr (FreeGroup.mk [(j, b₂)]) *
      Monoid.Coprod.inl g₂) :
    ∃ x y : Fin d → PSO r, wordMap w x ≠ wordMap w y := by
  obtain ⟨c, hc2⟩ := exists_sq_ne_one r hr
  have hc : c ≠ 1 := by
    intro h1
    apply hc2
    rw [h1, mul_one]
  by_cases hij : i = j
  · subst hij
    by_contra hconst
    push Not at hconst
    have hrel : ∀ u : PSO r, cond b₁ u u⁻¹ * g₁ * cond b₂ u u⁻¹ = g₁ := by
      intro u
      have hxy := hconst (Function.update (fun _ => 1) i u) (fun _ => 1)
      rw [heq_w] at hxy
      simp only [wordMap, map_mul, Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inr,
        MonoidHom.id_apply, FreeGroup.lift_mk, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, Function.update_self] at hxy
      have h1b : cond b₁ (1 : PSO r) 1⁻¹ = 1 := by cases b₁ <;> simp
      have h2b : cond b₂ (1 : PSO r) 1⁻¹ = 1 := by cases b₂ <;> simp
      rw [h1b, h2b, mul_one] at hxy
      have hright : g₀ * (cond b₁ u u⁻¹ * g₁ * cond b₂ u u⁻¹) = g₀ * g₁ := by
        have h' := mul_right_cancel hxy
        simpa [mul_assoc] using h'
      exact mul_left_cancel hright
    cases b₁ <;> cases b₂
    · have hsq : ∀ u : PSO r, u * g₁ * u = g₁ := by
        intro u
        simpa using hrel u⁻¹
      have hginv : g₁⁻¹ = g₁ := by
        have h1 := hsq g₁⁻¹
        simpa [mul_assoc] using h1
      have hgg : g₁ * g₁ = 1 := by
        calc
          g₁ * g₁ = g₁⁻¹ * g₁ := by rw [hginv]
          _ = 1 := inv_mul_cancel g₁
      have htest := hsq (g₁ * c)
      have hcalc : g₁ * (c * c) = g₁ * 1 := by
        calc
          g₁ * (c * c) = g₁ * c * (g₁ * g₁) * c := by rw [hgg]; simp [mul_assoc]
          _ = (g₁ * c) * g₁ * (g₁ * c) := by simp [mul_assoc]
          _ = g₁ := htest
          _ = g₁ * 1 := (mul_one g₁).symm
      exact hc2 (mul_left_cancel hcalc)
    · have hcent : g₁ ∈ Subgroup.center (PSO r) := by
        rw [Subgroup.mem_center_iff]
        intro u
        have hu := hrel u
        simp only [cond_false, cond_true] at hu
        have hmul := congrArg (fun z : PSO r => u * z) hu
        simpa [mul_assoc] using hmul.symm
      rw [center_PSO_eq_bot hr, Subgroup.mem_bot] at hcent
      apply hw
      refine ⟨g₀ * g₂, ?_⟩
      rw [heq_w, hcent]
      exact (coprod_cancel_middle g₀ g₂ _ _ (mk_singleton_cancel_ft i)).symm
    · have hcent : g₁ ∈ Subgroup.center (PSO r) := by
        rw [Subgroup.mem_center_iff]
        intro u
        have hu := hrel u
        simp only [cond_true, cond_false] at hu
        have hmul := congrArg (fun z : PSO r => z * u) hu
        simpa [mul_assoc] using hmul
      rw [center_PSO_eq_bot hr, Subgroup.mem_bot] at hcent
      apply hw
      refine ⟨g₀ * g₂, ?_⟩
      rw [heq_w, hcent]
      exact (coprod_cancel_middle g₀ g₂ _ _ (mk_singleton_cancel_tf i)).symm
    · have hsq : ∀ u : PSO r, u * g₁ * u = g₁ := by
        intro u
        simpa using hrel u
      have hginv : g₁⁻¹ = g₁ := by
        have h1 := hsq g₁⁻¹
        simpa [mul_assoc] using h1
      have hgg : g₁ * g₁ = 1 := by
        calc
          g₁ * g₁ = g₁⁻¹ * g₁ := by rw [hginv]
          _ = 1 := inv_mul_cancel g₁
      have htest := hsq (g₁ * c)
      have hcalc : g₁ * (c * c) = g₁ * 1 := by
        calc
          g₁ * (c * c) = g₁ * c * (g₁ * g₁) * c := by rw [hgg]; simp [mul_assoc]
          _ = (g₁ * c) * g₁ * (g₁ * c) := by simp [mul_assoc]
          _ = g₁ := htest
          _ = g₁ * 1 := (mul_one g₁).symm
      exact hc2 (mul_left_cancel hcalc)
  · refine ⟨fun _ => 1, Function.update (fun _ => 1) i c, ?_⟩
    rw [heq_w]
    simp only [wordMap, map_mul, Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inr,
      MonoidHom.id_apply, FreeGroup.lift_mk, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Function.update_self, Function.update_of_ne (Ne.symm hij)]
    have h1b : cond b₁ (1 : PSO r) 1⁻¹ = 1 := by cases b₁ <;> simp
    have h2b : cond b₂ (1 : PSO r) 1⁻¹ = 1 := by cases b₂ <;> simp
    rw [h1b, h2b]
    intro heq
    have heq' : g₀ * 1 * (g₁ * 1 * g₂) = g₀ * cond b₁ c c⁻¹ * (g₁ * 1 * g₂) := by
      simpa [mul_assoc] using heq
    have hmid : (1 : PSO r) = cond b₁ c c⁻¹ :=
      mul_left_cancel (mul_right_cancel heq')
    cases b₁
    · simp only [cond_false] at hmid
      exact hc (inv_eq_one.mp hmid.symm)
    · simp only [cond_true] at hmid
      exact hc hmid.symm

end OMA.P_arxiv_2208_07418_R1_H1

theorem OMA.solution : OMA.R_arxiv_2208_07418_R1.H1 := by
  intro r d hr w hw hcls
  rcases hcls with hpure | ⟨g₀, g₁, i, b, rfl⟩ | ⟨g₀, g₁, g₂, i, j, b₁, b₂, heq⟩
  · exact OMA.P_arxiv_2208_07418_R1_H1.wordMap_pure_nonconst hr hw hpure
  · exact OMA.P_arxiv_2208_07418_R1_H1.wordMap_one_letter_nonconst hr g₀ g₁ i b
  · exact OMA.P_arxiv_2208_07418_R1_H1.wordMap_two_letter_nonconst hr hw g₀ g₁ g₂ i j b₁ b₂ heq
