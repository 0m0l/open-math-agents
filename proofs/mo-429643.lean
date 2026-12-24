import OMAStatements.S_mo_429643
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Block

open OMA.S_mo_429643

private lemma upperUnitri_det {F : Type} [CommRing F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (hA : IsUpperUnitriangular A) : A.det = 1 := by
  have htri : A.BlockTriangular id := fun i j hij => hA.1 i j hij
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [hA.2]

private lemma upperUnitri_one {F : Type} [CommRing F] (n : ℕ) :
    IsUpperUnitriangular (1 : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i j hij => ?_, fun i => by simp⟩
  simp [hij.ne']

private lemma upperUnitri_mul {F : Type} [CommRing F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F)
    (hA : IsUpperUnitriangular A) (hB : IsUpperUnitriangular B) :
    IsUpperUnitriangular (A * B) := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k < i
    · rw [hA.1 i k hki, zero_mul]
    · have hjk : j < k := lt_of_lt_of_le hij (not_lt.mp hki)
      rw [hB.1 k j hjk, mul_zero]
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA.2 i, hB.2 i, mul_one]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hA.1 i k hlt, zero_mul]
      · rw [hB.1 k i hgt, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

private lemma strictlyUpper_pow_eq_zero {F : Type} [CommRing F] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) F) (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) :
    ∀ k : ℕ, ∀ i j : Fin n, j.1 < i.1 + k → (N ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    simp only [pow_zero, Matrix.one_apply]
    have hne : i ≠ j := fun h => by subst h; omega
    exact if_neg hne
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m.1 < i.1 + k
    · rw [ih i m hm, zero_mul]
    · have hjm : j ≤ m := by
        change j.1 ≤ m.1
        omega
      rw [hN m j hjm, mul_zero]

private lemma upperUnitri_inv {F : Type} [CommRing F] {n : ℕ}
    (A : Matrix.SpecialLinearGroup (Fin n) F) (hA : IsUpperUnitriangular A.1) :
    IsUpperUnitriangular (A⁻¹).1 := by
  let N : Matrix (Fin n) (Fin n) F := A.1 - 1
  have hN : ∀ i j : Fin n, j ≤ i → N i j = 0 := by
    intro i j hji
    simp only [N, Matrix.sub_apply, Matrix.one_apply]
    rcases lt_or_eq_of_le hji with hlt | rfl
    · rw [hA.1 i j hlt, if_neg hlt.ne', sub_zero]
    · rw [hA.2 j, if_pos rfl, sub_self]
  have hNn : N ^ n = 0 := by
    ext i j
    exact strictlyUpper_pow_eq_zero N hN n i j (by omega)
  let B : Matrix (Fin n) (Fin n) F := ∑ k ∈ Finset.range n, ((-1 : F) ^ k) • N ^ k
  have hAB : A.1 * B = 1 := by
    have hAeq : A.1 = 1 + N := by simp [N]
    rw [hAeq, add_mul, one_mul, Finset.mul_sum]
    have hshift : ∑ k ∈ Finset.range n, N * (((-1 : F) ^ k) • N ^ k) =
        ∑ k ∈ Finset.range n, ((-1 : F) ^ k) • N ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, pow_succ']
    rw [hshift]
    have htele : ∀ m : ℕ,
        (∑ k ∈ Finset.range m, ((-1 : F) ^ k) • N ^ k) +
        (∑ k ∈ Finset.range m, ((-1 : F) ^ k) • N ^ (k + 1)) =
        1 - ((-1 : F) ^ m) • N ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hstep :
            (∑ k ∈ Finset.range m, ((-1 : F) ^ k) • N ^ k) + ((-1 : F) ^ m) • N ^ m +
              ((∑ k ∈ Finset.range m, ((-1 : F) ^ k) • N ^ (k + 1)) +
                ((-1 : F) ^ m) • N ^ (m + 1)) =
            ((∑ k ∈ Finset.range m, ((-1 : F) ^ k) • N ^ k) +
              ∑ k ∈ Finset.range m, ((-1 : F) ^ k) • N ^ (k + 1)) +
              (((-1 : F) ^ m) • N ^ m + ((-1 : F) ^ m) • N ^ (m + 1)) := by
          abel
        rw [hstep, ih]
        have hsign : ((-1 : F) ^ (m + 1)) • N ^ (m + 1) = -(((-1 : F) ^ m) • N ^ (m + 1)) := by
          rw [pow_succ, mul_neg_one, neg_smul]
        rw [hsign]
        abel
    rw [htele n, hNn, smul_zero, sub_zero]
  have hBeq : (A⁻¹).1 = B := by
    have h1 : (A⁻¹).1 * A.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc (A⁻¹).1 = (A⁻¹).1 * (A.1 * B) := by rw [hAB, Matrix.mul_one]
      _ = ((A⁻¹).1 * A.1) * B := by rw [Matrix.mul_assoc]
      _ = B := by rw [h1, Matrix.one_mul]
  rw [hBeq]
  constructor
  · intro i j hij
    simp only [B, Matrix.sum_apply, Matrix.smul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [strictlyUpper_pow_eq_zero N hN k i j (by omega), smul_zero]
  · intro i
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      simp only [B, Finset.sum_range_succ', Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, pow_zero, one_smul, Matrix.one_apply_eq]
      have h0 : ∑ k ∈ Finset.range m, ((-1 : F) ^ (k + 1)) • (N ^ (k + 1)) i i = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [strictlyUpper_pow_eq_zero N hN (k + 1) i i (by omega), smul_zero]
      rw [h0, zero_add]

private lemma superdiagSum_one {F : Type} [CommRing F] (n : ℕ) :
    superdiagSum (1 : Matrix (Fin n) (Fin n) F) = 0 := by
  unfold superdiagSum
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Matrix.one_apply]
  have hne : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨i.1 + 1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  exact if_neg hne

private lemma superdiagSum_mul {F : Type} [CommRing F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F)
    (hA : IsUpperUnitriangular A) (hB : IsUpperUnitriangular B) :
    superdiagSum (A * B) = superdiagSum A + superdiagSum B := by
  unfold superdiagSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let i0 : Fin n := ⟨i.1, by omega⟩
  let i1 : Fin n := ⟨i.1 + 1, by omega⟩
  change (A * B) i0 i1 = A i0 i1 + B i0 i1
  rw [Matrix.mul_apply]
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have hsub : ∑ k : Fin n, A i0 k * B k i1 =
      ∑ k ∈ ({i0, i1} : Finset (Fin n)), A i0 k * B k i1 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    by_cases hlt : k < i0
    · rw [hA.1 i0 k hlt, zero_mul]
    · have hgt : i1 < k := by
        change i1.1 < k.1
        have h1 : k.1 ≠ i0.1 := fun h => hk.1 (Fin.ext h)
        have h2 : k.1 ≠ i1.1 := fun h => hk.2 (Fin.ext h)
        have h3 : ¬ k.1 < i0.1 := hlt
        simp only [i0, i1] at h1 h2 h3 ⊢
        omega
      rw [hB.1 k i1 hgt, mul_zero]
  rw [hsub, Finset.sum_pair hne, hA.2 i0, hB.2 i1, one_mul, mul_one, add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_429643.main := by
  intro F _ n
  refine ⟨upperUnitri_det, upperUnitri_one n, upperUnitri_mul, upperUnitri_inv,
    superdiagSum_one n, superdiagSum_mul, fun ψ h0 hadd => ?_⟩
  refine ⟨by rw [superdiagSum_one, h0], fun A B hA hB => ?_⟩
  rw [superdiagSum_mul A B hA hB, hadd]
