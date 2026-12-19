import OMAReductions.R_OeisA228591_conjecture_R2
import Mathlib

/-! Step OeisA228591.conjecture.R2.H1: hypothesis H1 of reduction OeisA228591.conjecture.R2
Credit: @nunukim

Sun's square structure. Entries with `i + j` even vanish except the `(0,0)` entry.
* `n = 2m`: order the rows as (even, odd) and the columns as (odd, even). The matrix becomes
  block upper triangular `[[B, *], [0, Bᵀ]]`, with `B a b = [2a + 2b + 3 composite]`.
* `n = 2m + 1`: order the rows as (0, even ≥ 2, odd) and the columns as (0, odd, even ≥ 2).
  The matrix becomes `[[P, 0], [*, B'ᵀ]]` with `P = [[1, *], [0, B']]`,
  `B' a b = [2a + 2b + 5 composite]`.
Reordering the columns changes the determinant by a sign only. -/

namespace OMA.A228591H1

open Matrix

/-- The matrix of A228591. -/
abbrev M (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  if (i.val + j.val + 2 = 2 ∨ ((i.val + j.val + 2) % 2 = 1 ∧ ¬ (i.val + j.val + 2).Prime))
    then 1 else 0

lemma a_eq (n : ℕ) : OeisA228591.a n = (M n).det := rfl

/-- Reindexing rows by `e` and columns by `e ∘ τ` changes the determinant by a sign. -/
lemma det_cols {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (N : Matrix (Fin n) (Fin n) ℤ)
    (e : α ≃ Fin n) (τ : Equiv.Perm α) :
    N.det = (N.submatrix e (e ∘ τ)).det ∨ N.det = -(N.submatrix e (e ∘ τ)).det := by
  have h1 : N.submatrix e (e ∘ τ) = (N.submatrix e e).submatrix id τ := rfl
  rw [h1, det_permute', det_submatrix_equiv_self]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h] <;> simp

/-- Even rows first, then odd rows. -/
def eE (m : ℕ) : Fin m ⊕ Fin m → Fin (2 * m) :=
  Sum.elim (fun a => ⟨2 * a.val, by omega⟩) (fun b => ⟨2 * b.val + 1, by omega⟩)

lemma eE_bij (m : ℕ) : Function.Bijective (eE m) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [two_mul]⟩
  rintro (a | a) (b | b) h <;>
    simp only [eE, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h <;>
    first | exact congrArg _ (Fin.ext (by omega)) | (exfalso; omega)

/-- `0`, then even rows `≥ 2`, then odd rows. -/
def eO (m : ℕ) : (Unit ⊕ Fin m) ⊕ Fin m → Fin (2 * m + 1) :=
  Sum.elim (Sum.elim (fun _ => ⟨0, by omega⟩) (fun a => ⟨2 * a.val + 2, by omega⟩))
    (fun b => ⟨2 * b.val + 1, by omega⟩)

lemma eO_bij (m : ℕ) : Function.Bijective (eO m) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp; omega⟩
  rintro ((a | a) | a) ((b | b) | b) h <;>
    simp only [eO, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h <;>
    first | rfl | exact congrArg _ (congrArg _ (Fin.ext (by omega))) |
      exact congrArg _ (Fin.ext (by omega)) | (exfalso; omega)

lemma entry (x y c : ℕ) (h : x + y + 2 = c) (hc : c % 2 = 1) :
    (if (x + y + 2 = 2 ∨ ((x + y + 2) % 2 = 1 ∧ ¬ (x + y + 2).Prime)) then (1 : ℤ) else 0) =
      if c.Prime then 0 else 1 := by
  rw [h]
  by_cases hp : c.Prime
  · rw [if_pos hp, if_neg]
    rintro (h2 | ⟨-, h2⟩)
    · omega
    · exact h2 hp
  · rw [if_neg hp, if_pos (Or.inr ⟨hc, hp⟩)]

lemma entry0 (x y : ℕ) (h : (x + y) % 2 = 0) (h0 : 0 < x + y) :
    (if (x + y + 2 = 2 ∨ ((x + y + 2) % 2 = 1 ∧ ¬ (x + y + 2).Prime)) then (1 : ℤ) else 0) = 0 := by
  rw [if_neg]
  rintro (h2 | ⟨h2, -⟩) <;> omega

lemma even_case (m : ℕ) :
    OeisA228591.a (2 * m) =
        (det (Matrix.of (fun i j : Fin m =>
          if (2 * i.val + 2 * j.val + 3).Prime then (0 : ℤ) else 1))) ^ 2 ∨
      OeisA228591.a (2 * m) =
        -((det (Matrix.of (fun i j : Fin m =>
          if (2 * i.val + 2 * j.val + 3).Prime then (0 : ℤ) else 1))) ^ 2) := by
  set B : Matrix (Fin m) (Fin m) ℤ :=
    Matrix.of (fun i j : Fin m => if (2 * i.val + 2 * j.val + 3).Prime then (0 : ℤ) else 1) with hB
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) := Equiv.ofBijective (eE m) (eE_bij m)
  let N := (M (2 * m)).submatrix e (e ∘ Equiv.sumComm (Fin m) (Fin m))
  have hdet : N.det = B.det ^ 2 := by
    have h21 : N.toBlocks₂₁ = 0 := by
      ext b b'
      exact entry0 (2 * b.val + 1) (2 * b'.val + 1) (by omega) (by omega)
    have h11 : N.toBlocks₁₁ = B := by
      ext a b
      exact entry (2 * a.val) (2 * b.val + 1) (2 * a.val + 2 * b.val + 3) (by omega) (by omega)
    have h22 : N.toBlocks₂₂ = Bᵀ := by
      ext b a
      exact entry (2 * b.val + 1) (2 * a.val) (2 * a.val + 2 * b.val + 3) (by omega) (by omega)
    rw [← fromBlocks_toBlocks N, h21, det_fromBlocks_zero₂₁, h11, h22, det_transpose]
    ring
  rw [a_eq, ← hdet]
  exact det_cols (M (2 * m)) e (Equiv.sumComm (Fin m) (Fin m))

lemma odd_case (m : ℕ) :
    OeisA228591.a (2 * m + 1) =
        (det (Matrix.of (fun i j : Fin m =>
          if (2 * i.val + 2 * j.val + 5).Prime then (0 : ℤ) else 1))) ^ 2 ∨
      OeisA228591.a (2 * m + 1) =
        -((det (Matrix.of (fun i j : Fin m =>
          if (2 * i.val + 2 * j.val + 5).Prime then (0 : ℤ) else 1))) ^ 2) := by
  set B : Matrix (Fin m) (Fin m) ℤ :=
    Matrix.of (fun i j : Fin m => if (2 * i.val + 2 * j.val + 5).Prime then (0 : ℤ) else 1) with hB
  let e : (Unit ⊕ Fin m) ⊕ Fin m ≃ Fin (2 * m + 1) := Equiv.ofBijective (eO m) (eO_bij m)
  let τ : Equiv.Perm ((Unit ⊕ Fin m) ⊕ Fin m) :=
    (Equiv.sumAssoc Unit (Fin m) (Fin m)).trans
      ((Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumComm (Fin m) (Fin m))).trans
        (Equiv.sumAssoc Unit (Fin m) (Fin m)).symm)
  let N := (M (2 * m + 1)).submatrix e (e ∘ τ)
  have hdet : N.det = B.det ^ 2 := by
    have h12 : N.toBlocks₁₂ = 0 := by
      ext x a'
      rcases x with u | a
      · exact entry0 0 (2 * a'.val + 2) (by omega) (by omega)
      · exact entry0 (2 * a.val + 2) (2 * a'.val + 2) (by omega) (by omega)
    have h22 : N.toBlocks₂₂ = Bᵀ := by
      ext b a
      exact entry (2 * b.val + 1) (2 * a.val + 2) (2 * a.val + 2 * b.val + 5) (by omega) (by omega)
    have hP : N.toBlocks₁₁.det = B.det := by
      have p21 : N.toBlocks₁₁.toBlocks₂₁ = 0 := by
        ext a u
        exact entry0 (2 * a.val + 2) 0 (by omega) (by omega)
      have p11 : N.toBlocks₁₁.toBlocks₁₁ = 1 := by
        ext u u'
        rfl
      have p22 : N.toBlocks₁₁.toBlocks₂₂ = B := by
        ext a b
        exact entry (2 * a.val + 2) (2 * b.val + 1) (2 * a.val + 2 * b.val + 5) (by omega) (by omega)
      rw [← fromBlocks_toBlocks N.toBlocks₁₁, p21, det_fromBlocks_zero₂₁, p11, p22, det_one, one_mul]
    rw [← fromBlocks_toBlocks N, h12, det_fromBlocks_zero₁₂, hP, h22, det_transpose]
    ring
  rw [a_eq, ← hdet]
  exact det_cols (M (2 * m + 1)) e τ

theorem main : OMA.R_OeisA228591_conjecture_R2.H1 := by
  intro n hn
  dsimp only
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have h2 : 2 * m / 2 = m := by omega
    rw [h2]
    exact even_case m
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    have h2 : (2 * m + 1 - 1) / 2 = m := by omega
    rw [h2]
    exact odd_case m

end OMA.A228591H1

theorem OMA.solution : OMA.R_OeisA228591_conjecture_R2.H1 := OMA.A228591H1.main
