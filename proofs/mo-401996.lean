import OMAStatements.S_mo_401996
import Mathlib

namespace OMA.P_mo_401996

open Matrix

variable {n p : ℕ}

def G (n p : ℕ) : Submonoid (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod p)) :=
  Submonoid.closure (OMA.S_mo_401996.rootElements n p)

def up (X : Matrix (Fin n) (Fin n) (ZMod p)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod p) := fromBlocks 1 X 0 1

def lo (X : Matrix (Fin n) (Fin n) (ZMod p)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod p) := fromBlocks 1 0 X 1

lemma up_mul (X Y : Matrix (Fin n) (Fin n) (ZMod p)) : up X * up Y = up (X + Y) := by
  simp [up, fromBlocks_multiply, add_comm]

lemma lo_mul (X Y : Matrix (Fin n) (Fin n) (ZMod p)) : lo X * lo Y = lo (X + Y) := by
  simp [lo, fromBlocks_multiply]

lemma up_zero : up (0 : Matrix (Fin n) (Fin n) (ZMod p)) = 1 := by
  simp [up, fromBlocks_one]

lemma lo_zero : lo (0 : Matrix (Fin n) (Fin n) (ZMod p)) = 1 := by
  simp [lo, fromBlocks_one]

def Bm (i j : Fin n) (t : ZMod p) : Matrix (Fin n) (Fin n) (ZMod p) :=
  if i = j then single i i t else single i j t + single j i t

lemma up_Bm (i j : Fin n) (t : ZMod p) : up (Bm i j t) ∈ G n p :=
  Submonoid.subset_closure ⟨i, j, t, Or.inr (Or.inl rfl)⟩

lemma lo_Bm (i j : Fin n) (t : ZMod p) : lo (Bm i j t) ∈ G n p :=
  Submonoid.subset_closure ⟨i, j, t, Or.inr (Or.inr rfl)⟩

lemma sym_decomp (S : Matrix (Fin n) (Fin n) (ZMod p)) (hS : S.IsSymm) :
    S = ∑ i, ∑ j, (if i ≤ j then Bm i j (S i j) else 0) := by
  ext a b
  simp only [Matrix.sum_apply]
  rw [← Finset.sum_product' (f := fun i j => (if i ≤ j then Bm i j (S i j) else 0) a b)]
  rw [Finset.sum_eq_single (min a b, max a b)]
  · rcases lt_trichotomy a b with h | rfl | h
    · simp [Bm, h.le, h.ne, single_apply, min_eq_left h.le, max_eq_right h.le]
    · simp [Bm, single_apply]
    · simp [Bm, h.le, h.ne, h.ne', single_apply, min_eq_right h.le, max_eq_left h.le]
      exact hS.apply b a
  · rintro ⟨i, j⟩ _ hne
    by_cases hij : i ≤ j
    · simp only [hij, if_true, Bm]
      split_ifs with h1
      · subst h1
        simp only [single_apply]
        split_ifs with h2
        · exfalso; apply hne; obtain ⟨rfl, rfl⟩ := h2; simp
        · rfl
      · simp only [Matrix.add_apply, single_apply]
        split_ifs with h2 h3 h3
        · exfalso; obtain ⟨rfl, rfl⟩ := h2; obtain ⟨h4, h5⟩ := h3; exact h1 h4.symm
        · exfalso; apply hne; obtain ⟨rfl, rfl⟩ := h2; simp [min_eq_left hij, max_eq_right hij]
        · exfalso; apply hne; obtain ⟨rfl, rfl⟩ := h3; simp [min_eq_right hij, max_eq_left hij]
        · simp
    · simp [hij]
  · simp

lemma up_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) (ZMod p))
    (h : ∀ i ∈ s, up (f i) ∈ G n p) : up (∑ i ∈ s, f i) ∈ G n p := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, up_zero]; exact one_mem _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← up_mul]
    exact mul_mem (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma lo_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) (ZMod p))
    (h : ∀ i ∈ s, lo (f i) ∈ G n p) : lo (∑ i ∈ s, f i) ∈ G n p := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, lo_zero]; exact one_mem _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← lo_mul]
    exact mul_mem (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma up_sym (S : Matrix (Fin n) (Fin n) (ZMod p)) (hS : S.IsSymm) : up S ∈ G n p := by
  rw [sym_decomp S hS]
  refine up_sum _ _ fun i _ => up_sum _ _ fun j _ => ?_
  split_ifs
  · exact up_Bm i j _
  · rw [up_zero]; exact one_mem _

lemma lo_sym (S : Matrix (Fin n) (Fin n) (ZMod p)) (hS : S.IsSymm) : lo S ∈ G n p := by
  rw [sym_decomp S hS]
  refine lo_sum _ _ fun i _ => lo_sum _ _ fun j _ => ?_
  split_ifs
  · exact lo_Bm i j _
  · rw [lo_zero]; exact one_mem _

lemma Bm_symm (i j : Fin n) (t : ZMod p) : (Bm i j t).IsSymm := by
  unfold Bm IsSymm
  split_ifs
  · simp [transpose_single]
  · simp [transpose_single, add_comm]

lemma root_sub :
    OMA.S_mo_401996.rootElements n p ⊆ symplecticGroup (Fin n) (ZMod p) := by
  rintro M ⟨i, j, t, h⟩
  change (i ≠ j ∧ M = fromBlocks (1 + single i j t) 0 0 (1 - single j i t)) ∨
    M = fromBlocks 1 (Bm i j t) 0 1 ∨ M = fromBlocks 1 0 (Bm i j t) 1 at h
  rcases h with ⟨hij, rfl⟩ | rfl | rfl
  · rw [SetLike.mem_coe, SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨by simp, by simp, ?_⟩
    simp only [transpose_single, add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
      single_mul_single_of_ne (h := hij), Matrix.transpose_add, transpose_one, Matrix.transpose_zero,
      Matrix.zero_mul, sub_zero]
    rw [single_mul_single_of_ne (h := hij)]
    abel
  · rw [SetLike.mem_coe, SymplecticGroup.fromBlocks_mem_iff]
    exact ⟨by simp, by simp [(Bm_symm i j t).eq], by simp⟩
  · rw [SetLike.mem_coe, SymplecticGroup.fromBlocks_mem_iff]
    exact ⟨by simp [(Bm_symm i j t).eq], by simp, by simp⟩

lemma up_mem_sp (X : Matrix (Fin n) (Fin n) (ZMod p)) (hX : X.IsSymm) :
    up X ∈ symplecticGroup (Fin n) (ZMod p) := by
  rw [up, SymplecticGroup.fromBlocks_mem_iff]
  exact ⟨by simp, by simp [hX.eq], by simp⟩

/-- the torus: diagonal elements, via the rank one identity of the answer -/
lemma torus [Fact p.Prime] (d : Fin n → ZMod p) (hd : ∀ i, d i ≠ 0) :
    fromBlocks (diagonal fun i => (d i)⁻¹) 0 0 (diagonal d) =
      lo (diagonal fun i => d i - d i ^ 2) * up (diagonal fun i => -(d i)⁻¹) *
        lo (diagonal fun i => d i - 1) * up (diagonal fun _ => 1) := by
  simp only [up, lo, ← diagonal_one, fromBlocks_multiply, diagonal_mul_diagonal,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, diagonal_add]
  rw [fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (try rw [← diagonal_zero]) <;> congr 1 <;> funext i <;>
    have := hd i <;> field_simp <;> ring

lemma diag_mem [Fact p.Prime] (d : Fin n → ZMod p) (hd : ∀ i, d i ≠ 0) :
    fromBlocks (diagonal fun i => (d i)⁻¹) 0 0 (diagonal d) ∈ G n p := by
  rw [torus d hd]
  refine mul_mem (mul_mem (mul_mem (lo_sym _ ?_) (up_sym _ ?_)) (lo_sym _ ?_)) (up_sym _ ?_)
  all_goals simp [IsSymm]

lemma gl_mem [Fact p.Prime] (A : Matrix (Fin n) (Fin n) (ZMod p)) (hA : A.det ≠ 0) :
    fromBlocks A 0 0 A⁻¹ᵀ ∈ G n p := by
  refine diagonal_transvection_induction_of_det_ne_zero
    (fun A => fromBlocks A 0 0 A⁻¹ᵀ ∈ G n p) A hA ?_ ?_ ?_
  · intro D hD
    have hD' : ∀ i, D i ≠ 0 := by
      intro i
      rw [det_diagonal] at hD
      exact Finset.prod_ne_zero_iff.1 hD i (Finset.mem_univ _)
    have h1 : (diagonal D)⁻¹ᵀ = diagonal fun i => (D i)⁻¹ := by
      rw [inv_eq_left_inv (B := diagonal fun i => (D i)⁻¹)]
      · simp
      · rw [diagonal_mul_diagonal, ← diagonal_one]
        congr 1
        funext i
        exact inv_mul_cancel₀ (hD' i)
    have := diag_mem (fun i => (D i)⁻¹) (fun i => inv_ne_zero (hD' i))
    simp only [inv_inv] at this
    show fromBlocks (diagonal D) 0 0 (diagonal D)⁻¹ᵀ ∈ G n p
    rw [h1]
    exact this
  · intro t
    have h1 : (t.toMatrix)⁻¹ᵀ = 1 - single t.j t.i t.c := by
      rw [inv_eq_left_inv (B := transvection t.i t.j (-t.c))]
      · simp [transvection, transpose_single, sub_eq_add_neg, single_neg]
      · rw [TransvectionStruct.toMatrix, transvection_mul_transvection_same (h := t.hij)]
        simp
    show fromBlocks t.toMatrix 0 0 (t.toMatrix)⁻¹ᵀ ∈ G n p
    rw [h1]
    exact Submonoid.subset_closure ⟨t.i, t.j, t.c, Or.inl ⟨t.hij, rfl⟩⟩
  · intro A B _ _ hPA hPB
    have : fromBlocks (A * B) 0 0 (A * B)⁻¹ᵀ =
        fromBlocks A 0 0 A⁻¹ᵀ * fromBlocks B 0 0 B⁻¹ᵀ := by
      rw [fromBlocks_multiply, Matrix.mul_inv_rev, transpose_mul]
      simp
    show fromBlocks (A * B) 0 0 (A * B)⁻¹ᵀ ∈ G n p
    rw [this]
    exact mul_mem hPA hPB

lemma caseC [Fact p.Prime] (A B C D : Matrix (Fin n) (Fin n) (ZMod p))
    (hM : fromBlocks A B C D ∈ symplecticGroup (Fin n) (ZMod p)) (hA : IsUnit A) :
    fromBlocks A B C D ∈ G n p := by
  have hd : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hA
  obtain ⟨h1, _, h3⟩ := SymplecticGroup.fromBlocks_mem_iff.1 hM
  have hT := SymplecticGroup.transpose_mem hM
  rw [fromBlocks_transpose, SymplecticGroup.fromBlocks_mem_iff] at hT
  obtain ⟨k1, _, _⟩ := hT
  simp only [transpose_transpose] at k1
  have hdT : IsUnit Aᵀ.det := by rwa [det_transpose]
  have eS : (C * A⁻¹)ᵀ = C * A⁻¹ := by
    rw [transpose_mul, transpose_nonsing_inv]
    calc Aᵀ⁻¹ * Cᵀ = Aᵀ⁻¹ * (Cᵀ * A) * A⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.mul_one]
      _ = Aᵀ⁻¹ * (Aᵀ * C) * A⁻¹ := by rw [h1]
      _ = C * A⁻¹ := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hdT, Matrix.one_mul]
  have eT : (A⁻¹ * B)ᵀ = A⁻¹ * B := by
    rw [transpose_mul, transpose_nonsing_inv]
    calc Bᵀ * Aᵀ⁻¹ = A⁻¹ * (A * Bᵀ) * Aᵀ⁻¹ := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.one_mul]
      _ = A⁻¹ * (B * Aᵀ) * Aᵀ⁻¹ := by rw [k1]
      _ = A⁻¹ * B := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hdT, Matrix.mul_one]
  have eD : D = C * A⁻¹ * B + A⁻¹ᵀ := by
    have : Aᵀ * D = 1 + Cᵀ * B := by rw [← h3]; abel
    calc D = Aᵀ⁻¹ * (Aᵀ * D) := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hdT, Matrix.one_mul]
      _ = Aᵀ⁻¹ * Cᵀ * B + Aᵀ⁻¹ := by
          rw [this, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc, add_comm]
      _ = C * A⁻¹ * B + A⁻¹ᵀ := by rw [← transpose_nonsing_inv, ← transpose_mul, eS]
  have key : fromBlocks A B C D = lo (C * A⁻¹) * fromBlocks A 0 0 A⁻¹ᵀ * up (A⁻¹ * B) := by
    rw [eD]
    simp only [lo, up, fromBlocks_multiply]
    simp [Matrix.mul_assoc, mul_nonsing_inv _ hd, nonsing_inv_mul _ hd,
      mul_nonsing_inv_cancel_left _ _ hd]
  rw [key]
  exact mul_mem (mul_mem (lo_sym _ eS) (gl_mem A hd.ne_zero)) (up_sym _ eT)

/-- copied from the private Mathlib lemma
SymplecticGroup.exists_symmetric_X_invertible_add_mul_of_ker_inter_eq_bot -/
lemma exists_X {l R : Type*} [Fintype l] [DecidableEq l] [Field R]
    {A C : Matrix l l R} (hker : ∀ (x : l → R), (A • x = 0) → (C • x = 0) → x = 0)
    (hsymm : Aᵀ * C = Cᵀ * A) :
    ∃ (X : Matrix l l R), X.IsSymm ∧ IsUnit (A + X * C) := by
  rcases exists_rank_normal_form C with ⟨V, U, s, hV, hU, heq⟩
  set P := V * C * U with P_def; set Q := Vᵀ⁻¹ * A * U with Q_def
  set f := fun (x : Matrix l l R) ↦ x.submatrix s.symm s.symm
  have hf (x) : f x = x.submatrix s.symm s.symm := rfl
  have f_unit {x} : IsUnit x → IsUnit (f x) := (isUnit_submatrix_equiv ..).2
  have f_mul (x y) : f (x * y) = f x * f y := submatrix_mul _ _ _ _ _ s.symm.bijective
  have _ : Invertible V := hV.invertible
  have _ : Invertible U := hU.invertible
  have _ : Invertible (f Vᵀ) := (f_unit (V.isUnit_transpose.2 hV)).invertible
  have con1 (x : Fin C.rank ⊕ Fin (Fintype.card l - C.rank) → R)
      (heq1 : (f Q) • x = 0) (heq2 : (f P) • x = 0) : x = 0 := by
    refine (f_unit hU).smul_left_cancel.1 ?_
    rw [f_mul, f_mul, mul_assoc, mul_smul, IsUnit.smul_eq_zero, mul_smul, hf,
      smul_eq_mulVec, submatrix_mulVec_equiv, Equiv.symm_symm] at heq1 heq2
    · rw [Equiv.comp_symm_eq, Pi.zero_comp] at heq1 heq2
      exact s.surjective.injective_comp_right <| by simpa using hker _ heq1 heq2
    · exact f_unit hV
    · exact f_unit <| isUnit_nonsing_inv_iff.2 <| V.isUnit_transpose.2 hV
  have con2 : Qᵀ * P = Pᵀ * Q := by
    simp only [P_def, mul_assoc, transpose_mul, transpose_nonsing_inv, transpose_transpose, Q_def,
      inv_mul_cancel_left_of_invertible, mul_inv_cancel_left_of_invertible]
    rw [← mul_assoc Aᵀ, hsymm, mul_assoc]
  replace con2 : (f Q).toBlocks₁₁ᵀ = (f Q).toBlocks₁₁ ∧ (f Q).toBlocks₁₂ = 0 := by
    apply_fun reindex s s at con2
    rw [reindex_apply, reindex_apply, ← hf, ← hf, f_mul, f_mul Pᵀ, heq, hf,
      ← transpose_submatrix, ← hf Q, ← (f Q).fromBlocks_toBlocks, hf (_)ᵀ, hf
      ((fromBlocks 1 0 0 0).submatrix _ _)] at con2
    simp [fromBlocks_transpose, fromBlocks_multiply] at con2; tauto
  have con3 : IsUnit (f Q).toBlocks₂₂ := by
    refine mulVec_injective_iff_isUnit.1 ?_
    rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot]
    refine ker_mulVecLin_eq_bot_iff.2 fun x hx ↦ Sum.elim_injective' <|
      (con1 _ ?_ ?_).trans Sum.elim_zero_zero.symm
    · rw [← (f Q).fromBlocks_toBlocks]; simp [hx, con2.2, fromBlocks_mulVec]
    · simp [hf, heq, fromBlocks_mulVec]
  set Y : Matrix (Fin C.rank ⊕ Fin (Fintype.card l - C.rank)) (Fin C.rank ⊕
    Fin (Fintype.card l - C.rank)) R := fromBlocks (1 - (f Q).toBlocks₁₁) 0 0 0 with Y_def
  have hY_symm : Y.IsSymm := by
    rw [Y_def, isSymm_fromBlocks_iff]
    exact ⟨IsSymm.sub isSymm_one con2.1, by simp⟩
  set X := (f Vᵀ) * Y * (f V) with X_def
  refine ⟨X.submatrix s s, IsSymm.submatrix ?_ s, (isUnit_submatrix_equiv s.symm s.symm).1 ?_⟩
  · simp_rw [X_def, Matrix.IsSymm, transpose_mul, hY_symm.eq, hf, transpose_submatrix,
      transpose_transpose, mul_assoc]
  · have heq' : f (A + X.submatrix s s * C) = (f Vᵀ) * (f Q + Y * (f P)) * f (U⁻¹) := by
      simp_rw [hf, submatrix_add, Pi.add_apply, Q_def, P_def, ← hf, f_mul, hf, mul_add, ← mul_assoc,
        ← inv_submatrix_equiv, add_mul, mul_assoc _ (U.submatrix _ _), mul_inv_of_invertible]
      simp [X_def]; rfl
    rw [← hf, heq', IsUnit.mul_iff, IsUnit.mul_iff]
    refine ⟨⟨isUnit_of_invertible _, ?_⟩, ?_⟩
    · nth_rw 1 [Y_def, heq, ← (f Q).fromBlocks_toBlocks, con2.2]
      simpa [hf, fromBlocks_multiply, fromBlocks_add]
    · exact f_unit <| isUnit_nonsing_inv_iff.2 hU

lemma main_le [Fact p.Prime] : symplecticGroup (Fin n) (ZMod p) ≤ G n p := by
  intro M hM
  rw [← M.fromBlocks_toBlocks] at hM ⊢
  set A := M.toBlocks₁₁
  set B := M.toBlocks₁₂
  set C := M.toBlocks₂₁
  set D := M.toBlocks₂₂
  have hF : IsUnit (fromBlocks A B C D) :=
    (isUnit_iff_isUnit_det _).2 (SymplecticGroup.symplectic_det hM)
  have hker (x : Fin n → ZMod p) (hx1 : A • x = 0) (hx2 : C • x = 0) : x = 0 := by
    rw [smul_eq_mulVec] at hx1 hx2
    have hv0 : (fromBlocks A B C D) *ᵥ (Sum.elim x 0) =
        (fromBlocks A B C D) *ᵥ (Sum.elim 0 0) := by
      simp [fromBlocks_mulVec, hx1, hx2]
    exact (Sum.elim_eq_iff.1 (mulVec_injective_iff_isUnit.2 hF hv0)).1
  obtain ⟨X, hXs, hXu⟩ := exists_X hker (SymplecticGroup.fromBlocks_mem_iff.1 hM).1
  have h1 : up X * fromBlocks A B C D = fromBlocks (A + X * C) (B + X * D) C D := by
    simp [up, fromBlocks_multiply]
  have h2 : fromBlocks (A + X * C) (B + X * D) C D ∈ symplecticGroup (Fin n) (ZMod p) := by
    rw [← h1]
    exact mul_mem (up_mem_sp X hXs) hM
  have h3 := caseC _ _ _ _ h2 hXu
  have h4 : fromBlocks A B C D = up (-X) * fromBlocks (A + X * C) (B + X * D) C D := by
    rw [← h1, ← Matrix.mul_assoc, up_mul, neg_add_cancel, up_zero, Matrix.one_mul]
  rw [h4]
  exact mul_mem (up_sym _ hXs.neg) h3

end OMA.P_mo_401996

theorem OMA.solution : type_of% @OMA.S_mo_401996.main := by
  intro n p hp
  have := Fact.mk hp
  exact le_antisymm OMA.P_mo_401996.main_le
    (Submonoid.closure_le.2 OMA.P_mo_401996.root_sub)
