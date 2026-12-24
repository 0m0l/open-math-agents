import OMAStatements.S_mo_133615
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.RingTheory.Ideal.Lattice

open OMA.S_mo_133615

theorem OMA.solution : type_of% @OMA.S_mo_133615.main := by
  intro R _ I m Γ P
  let M := Matrix (Fin (m + 1)) (Fin (m + 1)) R
  have row_iff (A : Mˣ) : A ∈ Γ ↔ ∀ j, (A.val - 1) (Fin.last m) j ∈ I := by
    constructor
    · intro h j
      by_cases hj : j = Fin.last m
      · subst j
        change A.val (Fin.last m) (Fin.last m) - (1 : M) (Fin.last m) (Fin.last m) ∈ I
        rw [Matrix.one_apply_eq]
        exact h.2
      · change A.val (Fin.last m) j - (1 : M) (Fin.last m) j ∈ I
        rw [Matrix.one_apply_ne' hj, sub_zero]
        exact h.1 j hj
    · intro h
      constructor
      · intro j hj
        have hj' : A.val (Fin.last m) j - (1 : M) (Fin.last m) j ∈ I := h j
        rwa [Matrix.one_apply_ne' hj, sub_zero] at hj'
      · have hl : A.val (Fin.last m) (Fin.last m) - (1 : M) (Fin.last m) (Fin.last m) ∈ I :=
          h (Fin.last m)
        rwa [Matrix.one_apply_eq] at hl
  have row_mul (X Y : M) (h : ∀ j, X (Fin.last m) j ∈ I) (j : Fin (m + 1)) :
      (X * Y) (Fin.last m) j ∈ I := by
    rw [Matrix.mul_apply]
    exact I.sum_mem fun k _ => I.mul_mem_right (Y k j) (h k)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · apply (row_iff 1).2
    intro j
    change ((1 : M) - 1) (Fin.last m) j ∈ I
    rw [sub_self, Matrix.zero_apply]
    exact I.zero_mem
  · intro A hA B hB
    apply (row_iff (A * B)).2
    intro j
    change (A.val * B.val - 1) (Fin.last m) j ∈ I
    have h : A.val * B.val - 1 = (A.val - 1) * B.val + (B.val - 1) := by
      rw [sub_mul, one_mul]
      abel
    rw [h, Matrix.add_apply]
    exact I.add_mem (row_mul _ _ ((row_iff A).1 hA) j) ((row_iff B).1 hB j)
  · intro A hA
    apply (row_iff A⁻¹).2
    intro j
    have h : A⁻¹.val - 1 = -((A.val - 1) * A⁻¹.val) := by
      rw [sub_mul, A.mul_inv, one_mul, neg_sub]
    rw [h, Matrix.neg_apply]
    exact I.neg_mem (row_mul _ _ ((row_iff A).1 hA) j)
  · rintro ⟨u, hu⟩ h
    let A := Matrix.GeneralLinearGroup.scalar (Fin (m + 1)) u
    have hP : A ∈ P := by
      intro i j hij
      change Matrix.scalar (Fin (m + 1)) (u : R) i j ∈ I
      rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (ne_of_gt hij)]
      exact I.zero_mem
    apply hu
    have hA := (row_iff A).1 (h hP) (Fin.last m)
    change (Matrix.scalar (Fin (m + 1)) (u : R) - 1) (Fin.last m) (Fin.last m) ∈ I at hA
    simpa only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq] using hA
  · intro hm A hA i j hij
    have hi := i.isLt
    have hji : j.val < i.val := hij
    have hil : i = Fin.last m := Fin.ext (by
      change i.val = m
      omega)
    subst i
    exact hA.1 j (ne_of_lt hij)
  · intro hm hI h
    let i : Fin (m + 1) := ⟨1, by omega⟩
    let j : Fin (m + 1) := ⟨0, by omega⟩
    have hji : j < i := by
      change 0 < (1 : ℕ)
      exact Nat.zero_lt_one
    have hil : i ≠ Fin.last m := by
      intro he
      have hval : (1 : ℕ) = m := congrArg Fin.val he
      omega
    let S : M := Matrix.single i j 1
    have hS : S * S = 0 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro k _
      change Matrix.single i j (1 : R) a k * Matrix.single i j (1 : R) k b = 0
      by_cases hk : j = k
      · subst k
        rw [Matrix.single_apply_of_row_ne (ne_of_gt hji), mul_zero]
      · rw [Matrix.single_apply_of_col_ne _ _ hk, zero_mul]
    let A : Mˣ :=
      ⟨1 + S, 1 - S,
        by simp [add_mul, mul_sub, hS],
        by simp [sub_mul, mul_add, hS]⟩
    have hA : A ∈ Γ := by
      apply (row_iff A).2
      intro k
      change ((1 + S) - 1) (Fin.last m) k ∈ I
      rw [add_sub_cancel_left]
      rw [show S (Fin.last m) k = 0 from Matrix.single_apply_of_row_ne hil j k 1]
      exact I.zero_mem
    have hP : A ∈ P := h hA
    have hEntry : A.val i j ∈ I := hP i j hji
    change ((1 : M) + S) i j ∈ I at hEntry
    rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hji), zero_add] at hEntry
    exact hI (I.eq_top_iff_one.mpr (by simpa only [S, Matrix.single_apply_same] using hEntry))
