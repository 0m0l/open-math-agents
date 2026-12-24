import OMAStatements.S_mo_54823
import Mathlib

open OMA.S_mo_54823

namespace OMAMo54823Proof

set_option maxHeartbeats 800000 in
private lemma part1 (k : Type) [Field k] [CharZero k] :
    (∀ x y : ExtPSL22 k, InExtPSL22 x → InExtPSL22 y → InExtPSL22 (superBr x y)) ∧
    (∀ x y : ExtPSL22 k,
      superBr (evenPart x) (evenPart y) = -superBr (evenPart y) (evenPart x)) ∧
    (∀ x y : ExtPSL22 k,
      superBr (evenPart x) (oddPart y) = -superBr (oddPart y) (evenPart x)) ∧
    (∀ x y : ExtPSL22 k,
      superBr (oddPart x) (oddPart y) = superBr (oddPart y) (oddPart x)) ∧
    (∀ x y z : ExtPSL22 k, InExtPSL22 x → InExtPSL22 y → InExtPSL22 z →
      superBr (superBr (evenPart x) (evenPart y)) (evenPart z) +
      superBr (superBr (evenPart y) (evenPart z)) (evenPart x) +
      superBr (superBr (evenPart z) (evenPart x)) (evenPart y) = 0) ∧
    (∀ x y z : ExtPSL22 k, InExtPSL22 x → InExtPSL22 y → InExtPSL22 z →
      superBr (superBr (evenPart x) (evenPart y)) (oddPart z) +
      superBr (superBr (evenPart y) (oddPart z)) (evenPart x) +
      superBr (superBr (oddPart z) (evenPart x)) (evenPart y) = 0) ∧
    (∀ x y z : ExtPSL22 k, InExtPSL22 x → InExtPSL22 y → InExtPSL22 z →
      superBr (evenPart x) (superBr (oddPart y) (oddPart z)) =
      superBr (superBr (evenPart x) (oddPart y)) (oddPart z) +
      superBr (oddPart y) (superBr (evenPart x) (oddPart z))) ∧
    (∀ x y z : ExtPSL22 k, InExtPSL22 x → InExtPSL22 y → InExtPSL22 z →
      superBr (superBr (oddPart x) (oddPart y)) (oddPart z) +
      superBr (superBr (oddPart y) (oddPart z)) (oddPart x) +
      superBr (superBr (oddPart z) (oddPart x)) (oddPart y) = 0) ∧
    (∀ (c p q : k) (y : ExtPSL22 k), superBr ((0, 0), (0, 0), (c, p, q)) y = 0) ∧
    (∃ x y : ExtPSL22 k, InExtPSL22 x ∧ InExtPSL22 y ∧ (superBr x y).2.2 = (1, 0, 0)) ∧
    (∃ x y : ExtPSL22 k, InExtPSL22 x ∧ InExtPSL22 y ∧ (superBr x y).2.2 = (0, 1, 0)) ∧
    (∃ x y : ExtPSL22 k, InExtPSL22 x ∧ InExtPSL22 y ∧ (superBr x y).2.2 = (0, 0, 1)) := by
  have h2ne : (2 : k) ≠ 0 := by norm_num
  have hadj0 : adj2 (0 : Matrix (Fin 2) (Fin 2) k) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [adj2]
  have htl0 : traceless2 (0 : Matrix (Fin 2) (Fin 2) k) = 0 := by
    ext i j; simp [traceless2]
  have htr_tl : ∀ M : Matrix (Fin 2) (Fin 2) k, (traceless2 M).trace = 0 := fun M => by
    simp only [traceless2, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_one, Fintype.card_fin]
    field_simp [h2ne]; ring
  have htr_comm : ∀ A B : Matrix (Fin 2) (Fin 2) k, (A * B - B * A).trace = 0 := fun A B => by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- InExtPSL22 closed
    rintro ⟨⟨A₁, D₁⟩, ⟨B₁, C₁⟩, z₁⟩ ⟨⟨A₂, D₂⟩, ⟨B₂, C₂⟩, z₂⟩ _ _
    simp only [InExtPSL22, superBr, Matrix.trace_add, htr_comm, htr_tl, add_zero, and_self]
  · -- even-even skew
    rintro ⟨⟨A₁, D₁⟩, ⟨B₁, C₁⟩, z₁⟩ ⟨⟨A₂, D₂⟩, ⟨B₂, C₂⟩, z₂⟩
    ext i j <;> simp [superBr, evenPart, htl0, hadj0, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · -- even-odd skew
    rintro ⟨⟨A₁, D₁⟩, ⟨B₁, C₁⟩, z₁⟩ ⟨⟨A₂, D₂⟩, ⟨B₂, C₂⟩, z₂⟩
    ext i j <;> simp [superBr, evenPart, oddPart, htl0, hadj0, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · -- odd-odd symmetric
    rintro ⟨⟨A₁, D₁⟩, ⟨B₁, C₁⟩, z₁⟩ ⟨⟨A₂, D₂⟩, ⟨B₂, C₂⟩, z₂⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [superBr, oddPart, traceless2, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [superBr, oddPart, traceless2, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · ext i j; simp [superBr, oddPart]
    · ext i j; simp [superBr, oddPart]
    · simp [superBr, oddPart, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [superBr, oddPart, adj2, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [superBr, oddPart, adj2, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · -- even-even-even Jacobi
    rintro ⟨⟨A₁, D₁⟩, _, _⟩ ⟨⟨A₂, D₂⟩, _, _⟩ ⟨⟨A₃, D₃⟩, _, _⟩ _ _ _
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · ext i j; simp [superBr, evenPart, htl0, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · ext i j; simp [superBr, evenPart, htl0, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · ext i j; simp [superBr, evenPart]
    · ext i j; simp [superBr, evenPart]
    · simp [superBr, evenPart, Matrix.trace]
    · simp [superBr, evenPart, hadj0, Matrix.trace]
    · simp [superBr, evenPart, hadj0, Matrix.trace]
  · -- even-even-odd Jacobi
    rintro ⟨⟨A₁, D₁⟩, _, _⟩ ⟨⟨A₂, D₂⟩, _, _⟩ ⟨_, ⟨B₃, C₃⟩, _⟩ _ _ _
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · ext i j; simp [superBr, evenPart, oddPart, htl0]
    · ext i j; simp [superBr, evenPart, oddPart, htl0]
    · ext i j; simp [superBr, evenPart, oddPart, htl0, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · ext i j; simp [superBr, evenPart, oddPart, htl0, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [superBr, evenPart, oddPart, Matrix.trace]
    · simp [superBr, evenPart, oddPart, hadj0, Matrix.trace]
    · simp [superBr, evenPart, oddPart, hadj0, Matrix.trace]
  · -- even-odd-odd Jacobi
    rintro ⟨⟨A₁, D₁⟩, _, _⟩ ⟨_, ⟨B₂, C₂⟩, _⟩ ⟨_, ⟨B₃, C₃⟩, _⟩ ⟨hA₁, hD₁⟩ _ _
    have htl_add : ∀ X Y : Matrix (Fin 2) (Fin 2) k, traceless2 (X + Y) = traceless2 X + traceless2 Y :=
      fun X Y => by simp only [traceless2, Matrix.trace_add, mul_add, add_smul]; abel
    have htl_sub : ∀ X Y : Matrix (Fin 2) (Fin 2) k, traceless2 (X - Y) = traceless2 X - traceless2 Y :=
      fun X Y => by simp only [traceless2, Matrix.trace_sub, mul_sub, sub_smul]; abel
    have htl_comm : ∀ A M : Matrix (Fin 2) (Fin 2) k,
        A * traceless2 M - traceless2 M * A = traceless2 (A * M - M * A) := fun A M => by
      simp only [traceless2, htr_comm, mul_zero, zero_smul, sub_zero, mul_sub, sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]; abel
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hA₁ hD₁
    have hA11 : A₁ 1 1 = -A₁ 0 0 := eq_neg_of_add_eq_zero_right hA₁
    have hD11 : D₁ 1 1 = -D₁ 0 0 := eq_neg_of_add_eq_zero_right hD₁
    have hadj_lin : ∀ (X Y : Matrix (Fin 2) (Fin 2) k), adj2 (X - Y) = adj2 X - adj2 Y := fun X Y => by
      ext i j; fin_cases i <;> fin_cases j <;> simp [adj2] <;> ring
    have hadj_mul : ∀ (X Y : Matrix (Fin 2) (Fin 2) k), adj2 (X * Y) = adj2 Y * adj2 X := fun X Y => by
      ext i j; fin_cases i <;> fin_cases j <;> simp [adj2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hadj_A₁ : adj2 A₁ = -A₁ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [adj2, hA11]
    have hadj_D₁ : adj2 D₁ = -D₁ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [adj2, hD11]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · simp only [superBr, evenPart, oddPart, add_zero, zero_add, sub_zero,
        mul_zero, zero_mul, htl0, htl_comm, Prod.fst_add, ← htl_add]
      congr 1; noncomm_ring
    · simp only [superBr, evenPart, oddPart, add_zero, zero_add, sub_zero,
        mul_zero, zero_mul, htl0, htl_comm, Prod.fst_add, Prod.snd_add, ← htl_add]
      congr 1; noncomm_ring
    · ext i j; simp [superBr, evenPart, oddPart, htl0]
    · ext i j; simp [superBr, evenPart, oddPart, htl0]
    · simp only [superBr, evenPart, oddPart, add_zero, zero_add, sub_zero, zero_sub,
        mul_zero, zero_mul, Matrix.trace_zero, hadj0, Matrix.trace_add, Matrix.trace_sub,
        mul_add, mul_sub, sub_mul, Prod.snd_add]
      rw [← mul_assoc B₂ D₁ C₃, ← mul_assoc B₃ D₁ C₂,
          Matrix.trace_mul_comm B₂ (C₃ * A₁), mul_assoc C₃ A₁ B₂, Matrix.trace_mul_comm C₃ (A₁ * B₂),
          Matrix.trace_mul_comm B₃ (C₂ * A₁), mul_assoc C₂ A₁ B₃, Matrix.trace_mul_comm C₂ (A₁ * B₃)]
      rw [Prod.fst_add]; ring
    · simp only [superBr, evenPart, oddPart, add_zero, zero_add, sub_zero, zero_sub,
        mul_zero, zero_mul, Matrix.trace_zero, hadj0, hadj_lin, hadj_mul, hadj_A₁, hadj_D₁,
        Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, Matrix.trace_add, Matrix.trace_sub,
        mul_add, mul_sub, sub_mul, Prod.snd_add, Prod.fst_add, Matrix.trace_neg]
      rw [← mul_assoc B₂ D₁ (adj2 B₃), ← mul_assoc B₂ (adj2 B₃) A₁,
          Matrix.trace_mul_comm (B₂ * adj2 B₃) A₁, mul_assoc]
      ring
    · simp only [superBr, evenPart, oddPart, add_zero, zero_add, sub_zero, zero_sub,
        mul_zero, zero_mul, Matrix.trace_zero, hadj0, hadj_lin, hadj_mul, hadj_A₁, hadj_D₁,
        Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, Matrix.trace_add, Matrix.trace_sub,
        mul_add, mul_sub, sub_mul, Prod.snd_add, Matrix.trace_neg]
      rw [← mul_assoc C₂ A₁ (adj2 C₃), ← mul_assoc C₂ (adj2 C₃) D₁,
          Matrix.trace_mul_comm (C₂ * adj2 C₃) D₁, mul_assoc]
      ring
  · -- odd-odd-odd Jacobi
    rintro ⟨_, ⟨B₁, C₁⟩, _⟩ ⟨_, ⟨B₂, C₂⟩, _⟩ ⟨_, ⟨B₃, C₃⟩, _⟩ _ _ _
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · ext i j; simp [superBr, oddPart, htl0]
    · ext i j; simp [superBr, oddPart, htl0]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [superBr, oddPart, traceless2, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [superBr, oddPart, traceless2, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · simp [superBr, oddPart, Matrix.trace]
    · simp [superBr, oddPart, hadj0, Matrix.trace]
    · simp [superBr, oddPart, hadj0, Matrix.trace]
  · -- centrality
    rintro c p q ⟨⟨A, D⟩, ⟨B, C⟩, z⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)))
    all_goals try (ext i j; simp [superBr, htl0])
    all_goals simp [superBr, hadj0]
  · -- C nontrivial
    refine ⟨((0, 0), (1, 0), (0, 0, 0)), ((0, 0), (0, 1), (0, 0, 0)), ?_, ?_, ?_⟩
    · simp [InExtPSL22]
    · simp [InExtPSL22]
    · simp only [superBr, Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul,
        add_zero, zero_add, Matrix.trace_one, Fintype.card_fin, Matrix.trace_zero, mul_zero,
        hadj0]
      ext <;> field_simp [h2ne] <;> norm_num
  · -- P nontrivial
    refine ⟨((0, 0), (Matrix.of ![![1, 0], ![0, 0]], 0), (0, 0, 0)),
            ((0, 0), (Matrix.of ![![0, 0], ![0, 1]], 0), (0, 0, 0)), ?_, ?_, ?_⟩
    · simp [InExtPSL22]
    · simp [InExtPSL22]
    · simp [superBr, adj2, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  · -- K nontrivial
    refine ⟨((0, 0), (0, Matrix.of ![![1, 0], ![0, 0]]), (0, 0, 0)),
            ((0, 0), (0, Matrix.of ![![0, 0], ![0, 1]]), (0, 0, 0)), ?_, ?_, ?_⟩
    · simp [InExtPSL22]
    · simp [InExtPSL22]
    · simp [superBr, adj2, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

set_option maxHeartbeats 800000 in
private lemma part2 (k : Type) [Field k] [CharZero k] (g h : Matrix (Fin 2) (Fin 2) k)
    (hg : g.det = 1) (hh : h.det = 1) :
    (∀ x : ExtPSL22 k, outerAut 1 x = x) ∧
    (∀ x : ExtPSL22 k, outerAut (g * h) x = outerAut g (outerAut h x)) ∧
    (∀ x : ExtPSL22 k, InExtPSL22 x → InExtPSL22 (outerAut g x)) ∧
    (∀ x y : ExtPSL22 k, InExtPSL22 x → InExtPSL22 y →
      outerAut g (superBr x y) = superBr (outerAut g x) (outerAut g y)) ∧
    (∀ z : k × k × k,
      centralMat (outerAut g ((0, 0), (0, 0), z)).2.2 =
        g * centralMat z * adj2 g) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hg
  have h2ne : (2 : k) ≠ 0 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨A, D⟩, ⟨B, C⟩, ⟨c, p, q⟩⟩
    refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) ?_)
    · ext i j; simp [outerAut]
    · ext i j; simp [outerAut]
    · simp [outerAut]
  · rintro ⟨⟨A, D⟩, ⟨B, C⟩, ⟨c, p, q⟩⟩
    refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · ext i j; fin_cases i <;> fin_cases j <;> simp [outerAut, adj2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;> simp [outerAut, adj2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · simp [outerAut, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [outerAut, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [outerAut, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · intro x hx; exact hx
  · rintro ⟨⟨A₁, D₁⟩, ⟨B₁, C₁⟩, ⟨c₁, p₁, q₁⟩⟩ ⟨⟨A₂, D₂⟩, ⟨B₂, C₂⟩, ⟨c₂, p₂, q₂⟩⟩ ⟨hA₁, hD₁⟩ ⟨hA₂, hD₂⟩
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hA₁ hD₁ hA₂ hD₂
    have hA₁1 : A₁ 1 1 = -A₁ 0 0 := eq_neg_of_add_eq_zero_right hA₁
    have hD₁1 : D₁ 1 1 = -D₁ 0 0 := eq_neg_of_add_eq_zero_right hD₁
    have hA₂1 : A₂ 1 1 = -A₂ 0 0 := eq_neg_of_add_eq_zero_right hA₂
    have hD₂1 : D₂ 1 1 = -D₂ 0 0 := eq_neg_of_add_eq_zero_right hD₂
    have hadj_adj : ∀ X : Matrix (Fin 2) (Fin 2) k, adj2 (adj2 X) = X := fun X => by
      ext i j; fin_cases i <;> fin_cases j <;> simp [adj2]
    have hadj_add : ∀ X Y : Matrix (Fin 2) (Fin 2) k, adj2 (X + Y) = adj2 X + adj2 Y := fun X Y => by
      ext i j; fin_cases i <;> fin_cases j <;> simp [adj2] <;> ring
    have hadj_smul : ∀ (a : k) (X : Matrix (Fin 2) (Fin 2) k), adj2 (a • X) = a • adj2 X := fun a X => by
      ext i j; fin_cases i <;> fin_cases j <;> simp [adj2]
    have htr_adj_adj : ∀ X Y : Matrix (Fin 2) (Fin 2) k, (adj2 X * adj2 Y).trace = (X * Y).trace := fun X Y => by
      simp [adj2, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have htr_adj_sym : ∀ X Y : Matrix (Fin 2) (Fin 2) k, (adj2 X * Y).trace = (X * adj2 Y).trace := fun X Y => by
      simp [adj2, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
    have htr_adj_comm : ∀ X Y : Matrix (Fin 2) (Fin 2) k, (X * adj2 Y).trace = (Y * adj2 X).trace := fun X Y => by
      simp [adj2, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
    have hadj_mul : ∀ X Y : Matrix (Fin 2) (Fin 2) k, adj2 X * adj2 Y = adj2 (Y * X) := fun X Y => by
      ext i j; fin_cases i <;> fin_cases j <;> simp [adj2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have htl_adj_neg : ∀ M : Matrix (Fin 2) (Fin 2) k, traceless2 (adj2 M) = -traceless2 M := fun M => by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [traceless2, adj2, Matrix.trace] <;> ring
    have htl_sym : ∀ X Y : Matrix (Fin 2) (Fin 2) k,
        traceless2 (X * adj2 Y + Y * adj2 X) = 0 := fun X Y => by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [traceless2, adj2, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
    have htl_sym' : ∀ X Y : Matrix (Fin 2) (Fin 2) k,
        traceless2 (adj2 X * Y + adj2 Y * X) = 0 := fun X Y => by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [traceless2, adj2, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
    have htl_add : ∀ X Y : Matrix (Fin 2) (Fin 2) k,
        traceless2 (X + Y) = traceless2 X + traceless2 Y := fun X Y => by
      simp only [traceless2, Matrix.trace_add, mul_add, add_smul]; abel
    have htl_smul : ∀ (a : k) (X : Matrix (Fin 2) (Fin 2) k),
        traceless2 (a • X) = a • traceless2 X := fun a X => by
      simp only [traceless2, Matrix.trace_smul, smul_eq_mul, smul_sub, smul_smul]; ring_nf
    have hdet' : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := hdet
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · simp only [outerAut, superBr]
      rw [show (g 0 0 • B₁ + g 0 1 • adj2 C₁) * (g 1 0 • adj2 B₂ + g 1 1 • C₂) +
            (g 0 0 • B₂ + g 0 1 • adj2 C₂) * (g 1 0 • adj2 B₁ + g 1 1 • C₁) =
            (g 0 0 * g 1 0) • (B₁ * adj2 B₂ + B₂ * adj2 B₁) +
            (g 0 0 * g 1 1) • (B₁ * C₂ + B₂ * C₁) +
            (g 0 1 * g 1 0) • (adj2 C₁ * adj2 B₂ + adj2 C₂ * adj2 B₁) +
            (g 0 1 * g 1 1) • (adj2 C₁ * C₂ + adj2 C₂ * C₁) by
              simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_add,
                mul_comm (g 1 0), mul_comm (g 1 1)]
              abel]
      rw [hadj_mul, hadj_mul, ← hadj_add, add_comm (B₂ * C₁) (B₁ * C₂)]
      have htl_sym2 : ∀ X Y : Matrix (Fin 2) (Fin 2) k,
          traceless2 (X * adj2 Y) + traceless2 (Y * adj2 X) = 0 := fun X Y => by
        rw [← htl_add, htl_sym]
      have htl_sym2' : ∀ X Y : Matrix (Fin 2) (Fin 2) k,
          traceless2 (adj2 X * Y) + traceless2 (adj2 Y * X) = 0 := fun X Y => by
        rw [← htl_add, htl_sym']
      simp only [htl_add, htl_smul, htl_sym2, htl_sym2', htl_adj_neg, smul_zero, zero_add, add_zero,
        smul_neg, ← sub_eq_add_neg, ← sub_smul, hdet', one_smul]
    · simp only [outerAut, superBr]
      rw [show (g 1 0 • adj2 B₁ + g 1 1 • C₁) * (g 0 0 • B₂ + g 0 1 • adj2 C₂) +
            (g 1 0 • adj2 B₂ + g 1 1 • C₂) * (g 0 0 • B₁ + g 0 1 • adj2 C₁) =
            (g 1 0 * g 0 0) • (adj2 B₁ * B₂ + adj2 B₂ * B₁) +
            (g 1 0 * g 0 1) • (adj2 B₁ * adj2 C₂ + adj2 B₂ * adj2 C₁) +
            (g 1 1 * g 0 0) • (C₁ * B₂ + C₂ * B₁) +
            (g 1 1 * g 0 1) • (C₁ * adj2 C₂ + C₂ * adj2 C₁) by
              simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_add,
                mul_comm (g 0 0), mul_comm (g 0 1)]
              abel]
      rw [hadj_mul, hadj_mul, ← hadj_add, add_comm (C₂ * B₁) (C₁ * B₂)]
      have htl_sym2 : ∀ X Y : Matrix (Fin 2) (Fin 2) k,
          traceless2 (X * adj2 Y) + traceless2 (Y * adj2 X) = 0 := fun X Y => by
        rw [← htl_add, htl_sym]
      have htl_sym2' : ∀ X Y : Matrix (Fin 2) (Fin 2) k,
          traceless2 (adj2 X * Y) + traceless2 (adj2 Y * X) = 0 := fun X Y => by
        rw [← htl_add, htl_sym']
      simp only [htl_add, htl_smul, htl_sym2', htl_sym2, htl_adj_neg, smul_zero, zero_add, add_zero,
        smul_neg]
      congr 1
      rw [← neg_smul, ← add_smul,
        show -(g 1 0 * g 0 1) + g 1 1 * g 0 0 = 1 by linear_combination hdet', one_smul]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [outerAut, superBr, adj2, Matrix.mul_apply, Fin.sum_univ_two, hA₁1, hD₁1, hA₂1, hD₂1] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [outerAut, superBr, adj2, Matrix.mul_apply, Fin.sum_univ_two, hA₁1, hD₁1, hA₂1, hD₂1] <;> ring
    · simp only [outerAut, superBr, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        htr_adj_adj, htr_adj_sym]
      rw [Matrix.trace_mul_comm C₁ B₂, Matrix.trace_mul_comm C₂ B₁,
          htr_adj_comm B₂ B₁, htr_adj_comm C₂ C₁]
      ring
    · simp only [outerAut, superBr, hadj_add, hadj_smul, mul_add, add_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, hadj_adj, htr_adj_adj, htr_adj_sym]
      rw [Matrix.trace_mul_comm C₁ B₂]
      field_simp [h2ne]; ring
    · simp only [outerAut, superBr, hadj_add, hadj_smul, mul_add, add_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, hadj_adj, htr_adj_adj, htr_adj_sym]
      rw [Matrix.trace_mul_comm C₁ B₂]
      field_simp [h2ne]; ring
  · rintro ⟨c, p, q⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [outerAut, centralMat, adj2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma part3 (c : ℝ) (p : ℂ) :
    ∃ g : Matrix (Fin 2) (Fin 2) ℂ,
      g.det = 1 ∧ g.conjTranspose * g = 1 ∧
      (outerAut g ((0, 0), (0, 0), ((c : ℂ), p, -starRingEnd ℂ p))).2.2 =
        (((Real.sqrt (c ^ 2 + ‖p‖ ^ 2) : ℝ) : ℂ), 0, 0) := by
  set r : ℝ := Real.sqrt (c ^ 2 + ‖p‖ ^ 2)
  have hsq : r ^ 2 = c ^ 2 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hrnn : 0 ≤ r := Real.sqrt_nonneg _
  have hnorm_sq : p * starRingEnd ℂ p = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm_sq' : starRingEnd ℂ p * p = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, hnorm_sq]
  by_cases hp : p = 0
  · subst hp
    have hr : r = |c| := by simp [r, Real.sqrt_sq_eq_abs]
    by_cases hc : 0 ≤ c
    · refine ⟨1, by simp, by simp, ?_⟩
      simp [outerAut, hr, abs_of_nonneg hc]
    · refine ⟨Matrix.of ![![0, 1], ![-1, 0]], ?_, ?_, ?_⟩
      · simp [Matrix.det_fin_two]
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      · simp [outerAut, hr, abs_of_neg (lt_of_not_ge hc)]
  · have hpos : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hrc_pos : 0 < r - c := by
      have : c ^ 2 < r ^ 2 := by linarith
      have : |c| < r := by
        nlinarith [sq_abs c, abs_nonneg c]
      linarith [le_abs_self c]
    set s : ℝ := Real.sqrt (2 * r * (r - c))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : s ^ 2 = 2 * r * (r - c) := Real.sq_sqrt (by positivity)
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    let α : ℂ := -p / (s : ℂ)
    let β : ℂ := ((r - c : ℝ) : ℂ) / (s : ℂ)
    let g : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![starRingEnd ℂ α, starRingEnd ℂ β], ![-β, α]]
    have hunit : starRingEnd ℂ α * α + starRingEnd ℂ β * β = 1 := by
      simp only [α, β, map_div₀, map_neg, Complex.conj_ofReal]
      have hnum : (-starRingEnd ℂ p) * (-p) + ((r - c : ℝ) : ℂ) * ((r - c : ℝ) : ℂ) =
          ((s ^ 2 : ℝ) : ℂ) := by
        rw [neg_mul_neg, hnorm_sq']
        have : ‖p‖ ^ 2 + (r - c) * (r - c) = s ^ 2 := by nlinarith
        exact_mod_cast this
      calc (-starRingEnd ℂ p / (s : ℂ)) * (-p / (s : ℂ)) +
            (((r - c : ℝ) : ℂ) / (s : ℂ)) * (((r - c : ℝ) : ℂ) / (s : ℂ))
          = ((-starRingEnd ℂ p) * (-p) + ((r - c : ℝ) : ℂ) * ((r - c : ℝ) : ℂ)) /
              ((s : ℂ) * (s : ℂ)) := by ring
        _ = ((s ^ 2 : ℝ) : ℂ) / ((s ^ 2 : ℝ) : ℂ) := by rw [hnum]; push_cast; ring
        _ = 1 := div_self (by exact_mod_cast (pow_ne_zero 2 hs_pos.ne'))
    have hunit' : α * starRingEnd ℂ α + β * starRingEnd ℂ β = 1 := by
      linear_combination hunit
    refine ⟨g, ?_, ?_, ?_⟩
    · simp only [g, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
      linear_combination hunit
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp only [g, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.one_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
          show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
          Complex.star_def, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]
      · linear_combination hunit'
      · ring
      · ring
      · linear_combination hunit
    · have hreal_s : (s : ℂ) ^ 2 = ((2 * r * (r - c) : ℝ) : ℂ) := by exact_mod_cast hs_sq
      have hreal_r : (r : ℂ) ^ 2 = (c : ℂ) ^ 2 + (‖p‖ : ℂ) ^ 2 := by exact_mod_cast hsq
      have hnsq1 : p * starRingEnd ℂ p = (‖p‖ : ℂ) ^ 2 := by rw [hnorm_sq]; push_cast; rfl
      have hnsq2 : starRingEnd ℂ p * p = (‖p‖ : ℂ) ^ 2 := by rw [hnorm_sq']; push_cast; rfl
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [outerAut, g, α, β, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, map_div₀, map_neg, Complex.conj_ofReal]
        field_simp [hs_ne]
        rw [hreal_s, hnsq2]
        push_cast
        rw [show (‖p‖ : ℂ) ^ 2 = (r : ℂ) ^ 2 - (c : ℂ) ^ 2 by linear_combination -hreal_r]; ring
      · simp only [outerAut, g, α, β, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, map_div₀, map_neg, Complex.conj_ofReal]
        field_simp [hs_ne]
        rw [hnsq2]
        push_cast
        linear_combination -(starRingEnd ℂ p) * hreal_r
      · simp only [outerAut, g, α, β, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, map_div₀, map_neg, Complex.conj_ofReal]
        field_simp [hs_ne]
        rw [hnsq1]
        push_cast
        linear_combination p * hreal_r

private lemma part4 (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (c p q : k)
    (hne : c ^ 2 - p * q ≠ 0) :
    ∃ (g : Matrix (Fin 2) (Fin 2) k) (c' : k),
      g.det = 1 ∧ c' ^ 2 = c ^ 2 - p * q ∧
      (outerAut g ((0, 0), (0, 0), (c, p, q))).2.2 = (c', 0, 0) := by
  have h2ne : (2 : k) ≠ 0 := by norm_num
  by_cases hq : q = 0
  · subst hq
    have hc : c ≠ 0 := by intro h; simp [h] at hne
    refine ⟨Matrix.of ![![1, -p / (2 * c)], ![0, 1]], c, ?_, by ring, ?_⟩
    · simp [Matrix.det_fin_two]
    · simp only [outerAut, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
      refine Prod.ext (by ring) (Prod.ext ?_ (by ring))
      field_simp [h2ne, hc]; ring
  · obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 2 - p * q) (by norm_num : 0 < 2)
    have hc'_ne : c' ≠ 0 := fun h => hne (by rw [← hc', h]; ring)
    have hd_ne : 2 * c' * q ≠ 0 := mul_ne_zero (mul_ne_zero h2ne hc'_ne) hq
    let g : Matrix (Fin 2) (Fin 2) k :=
      Matrix.of ![![q, -(c - c')], ![-q / (2 * c' * q), (c + c') / (2 * c' * q)]]
    refine ⟨g, c', ?_, hc', ?_⟩
    · simp only [g, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
      field_simp [hd_ne]; ring
    · simp only [outerAut, g, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · field_simp [hd_ne]; linear_combination -hc'
      · field_simp [hd_ne]; linear_combination q * hc'
      · field_simp [hd_ne]; linear_combination hc'

private lemma part5 (n : ℕ) (k : Type) [Field k] [CharZero k] (hn : 3 ≤ n)
    (ω : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k →ₗ[k] k)
    (hsymm : ∀ B₁ B₂, ω B₁ B₂ = ω B₂ B₁)
    (hinv : ∀ A B₁ B₂, A.trace = 0 → ω (A * B₁) B₂ + ω B₁ (A * B₂) = 0) :
    ω = 0 := by
  have hE : ∀ (i j l m : Fin n), ω (Matrix.single i j 1) (Matrix.single l m 1) = 0 := by
    intro i j l m
    have hex : ∃ r : Fin n, r ≠ i ∧ r ≠ l := by
      have hcard : ({i, l} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      have hlt : ({i, l} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨r, by simpa [not_or] using hr⟩
    obtain ⟨r, hri, hrl⟩ := hex
    let d : Fin n → k := fun t =>
      (if t = i then 1 else 0) + (if t = l then 1 else 0) - (if t = r then 2 else 0)
    have htr : (Matrix.diagonal d).trace = 0 := by
      simp only [Matrix.trace_diagonal, d, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hmul_diag : ∀ (a b : Fin n),
        Matrix.diagonal d * Matrix.single a b (1 : k) = d a • Matrix.single a b 1 := by
      intro a b; ext x y
      simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      split_ifs with h
      · rw [h.1]
      · simp
    have h := hinv (Matrix.diagonal d) (Matrix.single i j 1) (Matrix.single l m 1) htr
    rw [hmul_diag, hmul_diag, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul,
      smul_eq_mul, ← add_mul] at h
    have hd_pos : d i + d l ≠ 0 := by
      simp only [d, ↓reduceIte, hri.symm, hrl.symm]
      by_cases hil : i = l
      · subst hil; simp
      · simp [hil, Ne.symm hil]
    exact (mul_eq_zero.mp h).resolve_left hd_pos
  ext B₁ B₂
  have hrep : ∀ B : Matrix (Fin n) (Fin n) k,
      B = ∑ i : Fin n, ∑ j : Fin n, B i j • Matrix.single i j (1 : k) := by
    intro B; ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro j _ hj; simp only [ite_and]; simp [hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  conv_lhs => rw [hrep B₁, hrep B₂]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hE, mul_zero, Finset.sum_const_zero]
  rfl

end OMAMo54823Proof

theorem OMA.solution : type_of% @OMA.S_mo_54823.main :=
  ⟨OMAMo54823Proof.part1,
   OMAMo54823Proof.part2,
   OMAMo54823Proof.part3,
   OMAMo54823Proof.part4,
   OMAMo54823Proof.part5⟩
