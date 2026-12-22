import OMAStatements.S_mo_401996
import Mathlib

namespace OMA.MO401996

open Matrix

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

abbrev G (n p : ℕ) : Submonoid (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod p)) :=
  Submonoid.closure (OMA.S_mo_401996.rootElements n p)

def Bm (i j : Fin n) (t : ZMod p) : Matrix (Fin n) (Fin n) (ZMod p) :=
  if i = j then single i i t else single i j t + single j i t

def gq (X : Matrix (Fin n) (Fin n) (ZMod p)) (q : Fin n × Fin n) : Matrix (Fin n) (Fin n) (ZMod p) :=
  if q.1 < q.2 then Bm q.1 q.2 (X q.1 q.2) else if q.1 = q.2 then Bm q.1 q.1 (X q.1 q.1) else 0

lemma sym_decomp (X : Matrix (Fin n) (Fin n) (ZMod p)) (hX : X.IsSymm) :
    X = ∑ q : Fin n × Fin n, gq X q := by
  ext a b
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [gq, Bm]
  rcases lt_trichotomy a b with h | h | h
  · rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp [h, h.ne, single_apply]
    · intro j _ hj
      split_ifs <;> (try simp only [Matrix.single_apply, Matrix.add_apply, Matrix.zero_apply]) <;> (try split_ifs) <;> simp_all <;> omega
    · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      split_ifs <;> (try simp only [Matrix.single_apply, Matrix.add_apply, Matrix.zero_apply]) <;> (try split_ifs) <;> simp_all <;> omega
    · simp
  · subst h
    rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
    · simp [single_apply]
    · intro j _ hj
      split_ifs <;> (try simp only [Matrix.single_apply, Matrix.add_apply, Matrix.zero_apply]) <;> (try split_ifs) <;> simp_all <;> omega
    · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      split_ifs <;> (try simp only [Matrix.single_apply, Matrix.add_apply, Matrix.zero_apply]) <;> (try split_ifs) <;> simp_all <;> omega
    · simp
  · rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
    · simp only [h, if_true, if_neg h.ne', Matrix.add_apply, Matrix.single_apply]
      simp [h.ne, h.ne']
      exact (hX.apply a b).symm
    · intro j _ hj
      split_ifs <;> (try simp only [Matrix.single_apply, Matrix.add_apply, Matrix.zero_apply]) <;> (try split_ifs) <;> simp_all <;> omega
    · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      split_ifs <;> (try simp only [Matrix.single_apply, Matrix.add_apply, Matrix.zero_apply]) <;> (try split_ifs) <;> simp_all <;> omega
    · simp

lemma F_mem (F : Matrix (Fin n) (Fin n) (ZMod p) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod p))
    (hF : ∀ X Y, F (X + Y) = F X * F Y) (h0 : F 0 = 1) (hB : ∀ i j t, F (Bm i j t) ∈ G n p)
    (X : Matrix (Fin n) (Fin n) (ZMod p)) (hX : X.IsSymm) : F X ∈ G n p := by
  rw [sym_decomp X hX]
  have key : ∀ s : Finset (Fin n × Fin n), F (∑ q ∈ s, gq X q) ∈ G n p := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, h0]; exact Submonoid.one_mem _
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, hF]
      refine Submonoid.mul_mem _ ?_ ih
      unfold gq
      split_ifs
      · exact hB _ _ _
      · exact hB _ _ _
      · rw [h0]; exact Submonoid.one_mem _
  exact key _

lemma U_mem (X : Matrix (Fin n) (Fin n) (ZMod p)) (hX : X.IsSymm) :
    fromBlocks 1 X 0 1 ∈ G n p := by
  apply F_mem (fun X => fromBlocks 1 X 0 1) _ _ _ X hX
  · intro X Y; simp [fromBlocks_multiply, add_comm]
  · simp
  · intro i j t
    exact Submonoid.subset_closure ⟨i, j, t, Or.inr (Or.inl rfl)⟩

lemma L_mem (X : Matrix (Fin n) (Fin n) (ZMod p)) (hX : X.IsSymm) :
    fromBlocks 1 0 X 1 ∈ G n p := by
  apply F_mem (fun X => fromBlocks 1 0 X 1) _ _ _ X hX
  · intro X Y; simp [fromBlocks_multiply]
  · simp
  · intro i j t
    exact Submonoid.subset_closure ⟨i, j, t, Or.inr (Or.inr rfl)⟩

lemma W_mem (D D' : Matrix (Fin n) (Fin n) (ZMod p)) (hD : D.IsSymm) (hD' : D'.IsSymm)
    (h1 : D * D' = 1) (h2 : D' * D = 1) : fromBlocks D 0 0 D' ∈ G n p := by
  have e : fromBlocks D 0 0 D' = fromBlocks 1 D 0 1 * fromBlocks 1 0 (-D') 1 * fromBlocks 1 D 0 1 *
      (fromBlocks 1 (-1) 0 1 * fromBlocks 1 0 1 1 * fromBlocks 1 (-1) 0 1) := by
    simp only [fromBlocks_multiply]
    simp [h1, h2]
  rw [e]
  have s1 : (1 : Matrix (Fin n) (Fin n) (ZMod p)).IsSymm := isSymm_one
  refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (U_mem _ hD) (L_mem _ hD'.neg))
    (U_mem _ hD)) (Submonoid.mul_mem _ (Submonoid.mul_mem _ (U_mem _ s1.neg) (L_mem _ s1)) (U_mem _ s1.neg))

lemma diag_mem (P : Matrix (Fin n) (Fin n) (ZMod p)) (hP : P.det ≠ 0) :
    ∀ Q, Pᵀ * Q = 1 → fromBlocks P 0 0 Q ∈ G n p := by
  apply diagonal_transvection_induction_of_det_ne_zero (fun P => ∀ Q, Pᵀ * Q = 1 → fromBlocks P 0 0 Q ∈ G n p) P hP
  · intro d hd Q hQ
    rw [det_diagonal, Finset.prod_ne_zero_iff] at hd
    have hinv : diagonal (fun i => (d i)⁻¹) * diagonal d = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; exact inv_mul_cancel₀ (hd i (Finset.mem_univ i))
    have hinv' : diagonal d * diagonal (fun i => (d i)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; exact mul_inv_cancel₀ (hd i (Finset.mem_univ i))
    have hQ' : Q = diagonal (fun i => (d i)⁻¹) := by
      rw [diagonal_transpose] at hQ
      calc Q = diagonal (fun i => (d i)⁻¹) * (diagonal d * Q) := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
        _ = _ := by rw [hQ, Matrix.mul_one]
    rw [hQ']
    exact W_mem _ _ (isSymm_diagonal _) (isSymm_diagonal _) hinv' hinv
  · intro t Q hQ
    have hs : single t.j t.i t.c * single t.j t.i t.c = 0 := by
      simp [t.hij]
    have hT : (t.toMatrix)ᵀ = 1 + single t.j t.i t.c := by
      simp [TransvectionStruct.toMatrix, transvection, transpose_single]
    rw [hT] at hQ
    have hQ' : Q = 1 - single t.j t.i t.c := by
      calc Q = (1 - single t.j t.i t.c) * ((1 + single t.j t.i t.c) * Q) := by
            rw [← Matrix.mul_assoc]; simp [sub_mul, mul_add, hs]
        _ = _ := by rw [hQ, Matrix.mul_one]
    rw [hQ']
    exact Submonoid.subset_closure ⟨t.i, t.j, t.c, Or.inl ⟨t.hij, rfl⟩⟩
  · intro A B hA hB IA IB Q hQ
    have hAt : IsUnit (Aᵀ).det := by rw [det_transpose]; exact Ne.isUnit hA
    have e1 : Aᵀ * (Aᵀ)⁻¹ = 1 := mul_nonsing_inv _ hAt
    have e2 : (Aᵀ)⁻¹ * Aᵀ = 1 := nonsing_inv_mul _ hAt
    have m1 := IA (Aᵀ)⁻¹ e1
    have m2 := IB (Aᵀ * Q) (by rw [← Matrix.mul_assoc, ← transpose_mul]; exact hQ)
    have e : fromBlocks (A * B) 0 0 Q = fromBlocks A 0 0 (Aᵀ)⁻¹ * fromBlocks B 0 0 (Aᵀ * Q) := by
      simp [fromBlocks_multiply, ← Matrix.mul_assoc, e2]
    rw [e]; exact Submonoid.mul_mem _ m1 m2

lemma root_symp : G n p ≤ Matrix.symplecticGroup (Fin n) (ZMod p) := by
  rw [Submonoid.closure_le]
  rintro M ⟨i, j, t, h | h | h⟩
  · obtain ⟨hij, rfl⟩ := h
    rw [SetLike.mem_coe, SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨by simp, by simp, ?_⟩
    have hs : single j i t * single j i t = 0 := by simp [hij]
    simp [transpose_single, add_mul, mul_sub, hs]
  · rw [h, SetLike.mem_coe, SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨by simp, ?_, by simp⟩
    split_ifs <;> simp [transpose_single, add_comm]
  · rw [h, SetLike.mem_coe, SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨?_, by simp, by simp⟩
    split_ifs <;> simp [transpose_single, add_comm]

lemma exX {l : Type*} [Fintype l] [DecidableEq l] {R : Type*} [Field R]
    {A C : Matrix l l R} (hker : ∀ (x : l → R), (A • x = 0) → (C • x = 0) → x = 0)
    (hsymm : Aᵀ * C = Cᵀ * A) :
    ∃ (X : Matrix l l R), X.IsSymm ∧ IsUnit (A + X * C) := by
  -- `C` is transformed into `P = fromBlocks 1 0 0 0` by invertible matrices `V` and `U`.
  rcases exists_rank_normal_form C with ⟨V, U, s, hV, hU, heq⟩
  set P := V * C * U with P_def; set Q := Vᵀ⁻¹ * A * U with Q_def
  set f := fun (x : Matrix l l R) ↦ x.submatrix s.symm s.symm
  have hf (x) : f x = x.submatrix s.symm s.symm := rfl
  have f_unit {x} : IsUnit x → IsUnit (f x) := (isUnit_submatrix_equiv ..).2
  have f_mul (x y) : f (x * y) = f x * f y := submatrix_mul _ _ _ _ _ s.symm.bijective
  have _ : Invertible V := hV.invertible
  have _ : Invertible U := hU.invertible
  have _ : Invertible (f Vᵀ) := (f_unit (V.isUnit_transpose.2 hV)).invertible
  -- The hypothesis that the only vector annihilated by both matrices is 0, holds for `P` and `Q`.
  have con1 (x : Fin C.rank ⊕ Fin (Fintype.card l - C.rank) → R)
      (heq1 : (f Q) • x = 0) (heq2 : (f P) • x = 0) : x = 0 := by
    refine (f_unit hU).smul_left_cancel.1 ?_
    rw [f_mul, f_mul, mul_assoc, mul_smul, IsUnit.smul_eq_zero, mul_smul, hf,
      smul_eq_mulVec, submatrix_mulVec_equiv, Equiv.symm_symm] at heq1 heq2
    · rw [Equiv.comp_symm_eq, Pi.zero_comp] at heq1 heq2
      exact s.surjective.injective_comp_right <| by simpa using hker _ heq1 heq2
    · exact f_unit hV
    · exact f_unit <| isUnit_nonsing_inv_iff.2 <| V.isUnit_transpose.2 hV
  -- The symmetry relation also holds for `P` and `Q`.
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
  -- The lower-right block of `Q` is invertible.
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
  -- We now take `X = Vᵀ * Y * V` and this gives the desired matrix `X.submatrix s s`.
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

set_option maxHeartbeats 1000000 in
lemma main_sub (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod p))
    (hM : M ∈ Matrix.symplecticGroup (Fin n) (ZMod p)) : M ∈ G n p := by
  set A := M.toBlocks₁₁; set B := M.toBlocks₁₂
  set C := M.toBlocks₂₁; set D := M.toBlocks₂₂
  have hM' : fromBlocks A B C D ∈ Matrix.symplecticGroup (Fin n) (ZMod p) := M.fromBlocks_toBlocks ▸ hM
  have hMu : IsUnit (fromBlocks A B C D) :=
    (fromBlocks A B C D).isUnit_iff_isUnit_det.2 (SymplecticGroup.symplectic_det hM')
  have hker (x : Fin n → ZMod p) (hx1 : A *ᵥ x = 0) (hx2 : C *ᵥ x = 0) : x = 0 := by
    have hv0 : (fromBlocks A B C D) *ᵥ (Sum.elim x 0) = (fromBlocks A B C D) *ᵥ (Sum.elim 0 0) := by
      simp [fromBlocks_mulVec, hx1, hx2]
    exact (Sum.elim_eq_iff.1 (mulVec_injective_iff_isUnit.2 hMu hv0)).1
  obtain ⟨X, hXs, hXu⟩ := exX hker (SymplecticGroup.fromBlocks_mem_iff.1 hM').1
  set A' := A + X * C with hA'
  set B' := B + X * D with hB'
  have hNe : fromBlocks 1 X 0 1 * fromBlocks A B C D = fromBlocks A' B' C D := by
    simp [fromBlocks_multiply]
    exact ⟨rfl, rfl⟩
  have hN : fromBlocks A' B' C D ∈ Matrix.symplecticGroup (Fin n) (ZMod p) := by
    rw [← hNe]; exact Submonoid.mul_mem _ (root_symp (U_mem X hXs)) hM'
  have hb := SymplecticGroup.fromBlocks_mem_iff.1 hN
  have hT := SymplecticGroup.transpose_mem hN
  rw [fromBlocks_transpose] at hT
  have hb2 := SymplecticGroup.fromBlocks_mem_iff.1 hT
  simp only [transpose_transpose] at hb2
  have hdu : IsUnit A'.det := (isUnit_iff_isUnit_det _).1 hXu
  have hdtu : IsUnit A'ᵀ.det := by rw [det_transpose]; exact hdu
  set Y := C * A'⁻¹ with hY
  set Z := A'⁻¹ * B' with hZ
  have i1 : A' * A'⁻¹ = 1 := mul_nonsing_inv _ hdu
  have i2 : A'⁻¹ * A' = 1 := nonsing_inv_mul _ hdu
  have i3 : (A'ᵀ)⁻¹ * A'ᵀ = 1 := nonsing_inv_mul _ hdtu
  have i4 : A'ᵀ * (A'ᵀ)⁻¹ = 1 := mul_nonsing_inv _ hdtu
  have hYs : Y.IsSymm := by
    show (C * A'⁻¹)ᵀ = C * A'⁻¹
    rw [transpose_mul, transpose_nonsing_inv]
    calc (A'ᵀ)⁻¹ * Cᵀ = (A'ᵀ)⁻¹ * (Cᵀ * A') * A'⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, i1, Matrix.mul_one]
      _ = (A'ᵀ)⁻¹ * (A'ᵀ * C) * A'⁻¹ := by rw [hb.1]
      _ = C * A'⁻¹ := by rw [← Matrix.mul_assoc, i3, Matrix.one_mul]
  have hZs : Z.IsSymm := by
    show (A'⁻¹ * B')ᵀ = A'⁻¹ * B'
    rw [transpose_mul, transpose_nonsing_inv]
    calc B'ᵀ * (A'ᵀ)⁻¹ = A'⁻¹ * (A' * B'ᵀ) * (A'ᵀ)⁻¹ := by rw [← Matrix.mul_assoc, i2, Matrix.one_mul]
      _ = A'⁻¹ * (B' * A'ᵀ) * (A'ᵀ)⁻¹ := by rw [hb2.1]
      _ = A'⁻¹ * B' := by rw [Matrix.mul_assoc, Matrix.mul_assoc, i4, Matrix.mul_one]
  have hYA : Y * A' = C := by rw [hY, Matrix.mul_assoc, i2, Matrix.mul_one]
  have hAZ : A' * Z = B' := by rw [hZ, ← Matrix.mul_assoc, i1, Matrix.one_mul]
  have key : fromBlocks 1 0 (-Y) 1 * fromBlocks A' B' C D * fromBlocks 1 (-Z) 0 1 =
      fromBlocks A' 0 0 (D - Y * B') := by
    simp only [fromBlocks_multiply]
    simp [Matrix.neg_mul, Matrix.mul_neg, hYA, hAZ, Matrix.add_mul, Matrix.mul_assoc, sub_eq_add_neg]
    exact add_comm _ _
  have hdiag : fromBlocks A' 0 0 (D - Y * B') ∈ Matrix.symplecticGroup (Fin n) (ZMod p) := by
    rw [← key]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (root_symp (L_mem _ hYs.neg)) hN)
      (root_symp (U_mem _ hZs.neg))
  have hE := (SymplecticGroup.fromBlocks_mem_iff.1 hdiag).2.2
  simp only [transpose_zero, Matrix.zero_mul, sub_zero] at hE
  have hdm := diag_mem A' hdu.ne_zero _ hE
  have UU : ∀ W : Matrix (Fin n) (Fin n) (ZMod p),
      fromBlocks 1 (-W) 0 1 * fromBlocks 1 W 0 1 = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod p)) := by
    intro W; simp [fromBlocks_multiply]
  have LL : fromBlocks 1 0 Y 1 * fromBlocks 1 0 (-Y) 1 = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod p)) := by
    simp [fromBlocks_multiply]
  have UZ : fromBlocks 1 (-Z) 0 1 * fromBlocks 1 Z 0 1 = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod p)) := by
    simp [fromBlocks_multiply]
  have hMeq : M = fromBlocks 1 (-X) 0 1 * (fromBlocks 1 0 Y 1 *
      (fromBlocks 1 0 (-Y) 1 * fromBlocks A' B' C D * fromBlocks 1 (-Z) 0 1) * fromBlocks 1 Z 0 1) := by
    calc M = fromBlocks A B C D := M.fromBlocks_toBlocks.symm
      _ = (fromBlocks 1 (-X) 0 1 * fromBlocks 1 X 0 1) * fromBlocks A B C D := by rw [UU, Matrix.one_mul]
      _ = fromBlocks 1 (-X) 0 1 * fromBlocks A' B' C D := by rw [Matrix.mul_assoc, hNe]
      _ = fromBlocks 1 (-X) 0 1 * ((fromBlocks 1 0 Y 1 * fromBlocks 1 0 (-Y) 1) * fromBlocks A' B' C D *
          (fromBlocks 1 (-Z) 0 1 * fromBlocks 1 Z 0 1)) := by rw [LL, UZ, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hMeq, key]
  exact Submonoid.mul_mem _ (U_mem _ hXs.neg) (Submonoid.mul_mem _
    (Submonoid.mul_mem _ (L_mem _ hYs) hdm) (U_mem _ hZs))

end OMA.MO401996

theorem OMA.solution : type_of% @OMA.S_mo_401996.main := by
  intro n p hp
  have := Fact.mk hp
  exact le_antisymm (fun M hM => OMA.MO401996.main_sub M hM) OMA.MO401996.root_symp
