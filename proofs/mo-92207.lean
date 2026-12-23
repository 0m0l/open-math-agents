import OMAStatements.S_mo_92207

open OMA.S_mo_92207

namespace OMA.P_mo_92207

open Matrix

section GLpart
variable {m : ℕ} {F : Type} [Field F]

lemma c_mul (g h : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    contragredientGL m F (g * h) = contragredientGL m F g * contragredientGL m F h := by
  apply Units.ext
  show ((g * h)⁻¹).val.transpose = (g⁻¹).val.transpose * (h⁻¹).val.transpose
  rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

lemma c_one : contragredientGL m F 1 = 1 := by
  apply Units.ext
  show ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F))ᵀ = 1
  exact Matrix.transpose_one

noncomputable def cHom (m : ℕ) (F : Type) [Field F] :
    Matrix.GeneralLinearGroup (Fin (m + 1)) F →* Matrix.GeneralLinearGroup (Fin (m + 1)) F where
  toFun := contragredientGL m F
  map_one' := c_one
  map_mul' := c_mul

lemma c_inv (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    contragredientGL m F g⁻¹ = (contragredientGL m F g)⁻¹ :=
  map_inv (cHom m F) g

lemma c_c (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    contragredientGL m F (contragredientGL m F g) = g := by
  apply Units.ext
  show (g.val.transpose).transpose = g.val
  exact Matrix.transpose_transpose _

lemma c_D (N : ℕ) (hN : (N : F) ≠ 0) :
    contragredientGL m F (atkinLehnerDiagGL m N F hN) = (atkinLehnerDiagGL m N F hN)⁻¹ := by
  apply Units.ext
  show (atkinLehnerDiagInv m N F)ᵀ = atkinLehnerDiagInv m N F
  simp [atkinLehnerDiagInv]

lemma c_orth (k : Matrix.GeneralLinearGroup (Fin (m + 1)) F) (hk : k.val.transpose * k.val = 1) :
    contragredientGL m F k = k := by
  have h1 : k.inv = k.val.transpose := by
    calc k.inv = (k.val.transpose * k.val) * k.inv := by rw [hk, Matrix.one_mul]
      _ = k.val.transpose * (k.val * k.inv) := by rw [Matrix.mul_assoc]
      _ = k.val.transpose := by rw [k.val_inv, Matrix.mul_one]
  apply Units.ext
  show k.inv.transpose = k.val
  rw [h1, Matrix.transpose_transpose]

lemma c_scalar (c : Fˣ) : contragredientGL m F (scalarGL m F c) = scalarGL m F c⁻¹ := by
  apply Units.ext
  show (Matrix.scalar (Fin (m + 1)) ((c⁻¹ : Fˣ) : F))ᵀ = Matrix.scalar (Fin (m + 1)) ((c⁻¹ : Fˣ) : F)
  simp [Matrix.scalar_apply]

lemma D_scalar (N : ℕ) (hN : (N : F) ≠ 0) (c : Fˣ) :
    atkinLehnerDiagGL m N F hN * scalarGL m F c = scalarGL m F c * atkinLehnerDiagGL m N F hN := by
  apply Units.ext
  show atkinLehnerDiag m N F * Matrix.scalar (Fin (m + 1)) (c : F) =
    Matrix.scalar (Fin (m + 1)) (c : F) * atkinLehnerDiag m N F
  simp [Matrix.scalar_apply, atkinLehnerDiag, Matrix.diagonal_mul_diagonal, mul_comm]

lemma conj_mul (N : ℕ) (hN : (N : F) ≠ 0) (g h : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    atkinLehnerConj m N F hN (g * h) = atkinLehnerConj m N F hN g * atkinLehnerConj m N F hN h := by
  simp only [atkinLehnerConj, c_mul]
  group

lemma conj_conj (N : ℕ) (hN : (N : F) ≠ 0) (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    atkinLehnerConj m N F hN (atkinLehnerConj m N F hN g) = g := by
  simp only [atkinLehnerConj, c_mul, c_inv, c_c, c_D]
  group

lemma op_op (N : ℕ) (hN : (N : F) ≠ 0) (V : Type)
    (f : Matrix.GeneralLinearGroup (Fin (m + 1)) F → V) :
    atkinLehnerOp m N F hN V (atkinLehnerOp m N F hN V f) = f := by
  funext g
  simp only [atkinLehnerOp, c_mul, c_c, c_D]
  congr 1
  group

lemma trace_conj (N : ℕ) (hN : (N : F) ≠ 0) (g : Matrix.GeneralLinearGroup (Fin (m + 1)) F) :
    (atkinLehnerConj m N F hN g).val.trace = g.inv.trace := by
  have hDD : atkinLehnerDiagInv m N F * atkinLehnerDiag m N F = 1 :=
    (atkinLehnerDiagGL m N F hN).inv_val
  show (atkinLehnerDiag m N F * g.inv.transpose * atkinLehnerDiagInv m N F).trace = g.inv.trace
  rw [Matrix.trace_mul_cycle, hDD, Matrix.one_mul, Matrix.trace_transpose]

end GLpart


section Zpart

lemma det_dvd_of_row {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (i : Fin (m + 1)) (N : ℤ)
    (h : ∀ k, N ∣ M i k) : N ∣ M.det := by
  rw [Matrix.det_succ_row M i]
  exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_right (Dvd.dvd.mul_left (h j) _) _

lemma g0_one (m N : ℕ) : gamma0Mem m N 1 := by
  intro j hj
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_ne (Ne.symm hj)]
  exact dvd_zero _

lemma g0_mul (m N : ℕ) (A B : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ)
    (hA : gamma0Mem m N A) (hB : gamma0Mem m N B) : gamma0Mem m N (A * B) := by
  intro j hj
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
  refine Finset.dvd_sum fun k _ => ?_
  by_cases hk : k = Fin.last m
  · subst hk; exact Dvd.dvd.mul_left (hB j hj) _
  · exact Dvd.dvd.mul_right (hA k hk) _

lemma g0_inv (m N : ℕ) (A : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ)
    (hA : gamma0Mem m N A) : gamma0Mem m N A⁻¹ := by
  intro j hj
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_apply]
  rw [← Matrix.det_updateRow_add_smul_self (A.1.updateRow j (Pi.single (Fin.last m) 1))
    (Ne.symm hj) (-(A.1 (Fin.last m) (Fin.last m)))]
  apply det_dvd_of_row _ (Fin.last m)
  intro k
  rw [Matrix.updateRow_self, Matrix.updateRow_ne (Ne.symm hj), Matrix.updateRow_self]
  by_cases hk : k = Fin.last m
  · subst hk; simp
  · simp [hk]
    exact hA k hk

lemma slInt_inj {m : ℕ} {F : Type} [Field F] [CharZero F]
    (B B' : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ) (h : slIntToGL m F B = slIntToGL m F B') :
    B = B' := by
  apply Subtype.ext
  ext i j
  have := congrArg (fun g : Matrix.GeneralLinearGroup (Fin (m + 1)) F => g.val i j) h
  simp only [slIntToGL, Matrix.map_apply] at this
  exact_mod_cast this

lemma conj_exists (m N : ℕ) (F : Type) [Field F] [CharZero F] (hN : (N : F) ≠ 0)
    (A : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ) (hA : gamma0Mem m N A) :
    ∃ B : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ,
      gamma0Mem m N B ∧ slIntToGL m F B = atkinLehnerConj m N F hN (slIntToGL m F A) := by
  have hAi := g0_inv m N A hA
  set Ai : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := (A⁻¹).1 with hAidef
  have hAi' : ∀ i, i ≠ Fin.last m → (N : ℤ) ∣ Ai (Fin.last m) i := by rw [hAidef]; exact hAi
  clear_value Ai
  let Bm : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of fun i j =>
    if i = Fin.last m then (if j = Fin.last m then Ai j i else (N : ℤ) * Ai j i)
    else (if j = Fin.last m then Ai j i / (N : ℤ) else Ai j i)
  have hcast : Bm.map (Int.cast : ℤ → F) =
      atkinLehnerDiag m N F * (Ai.map (Int.cast : ℤ → F))ᵀ * atkinLehnerDiagInv m N F := by
    ext i j
    simp only [atkinLehnerDiag, atkinLehnerDiagInv, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.map_apply, Matrix.transpose_apply, Bm, Matrix.of_apply]
    by_cases hi : i = Fin.last m <;> by_cases hj : j = Fin.last m
    · simp [hi, hj]; field_simp
    · simp [hi, hj]
    · subst hj
      simp only [hi, if_true, if_false]
      rw [Int.cast_div (hAi' i hi) (by exact_mod_cast hN)]
      simp [div_eq_mul_inv]
    · simp [hi, hj]
  have hdetF : ((Bm.det : ℤ) : F) = 1 := by
    have e1 : ((Bm.det : ℤ) : F) = (Bm.map (Int.cast : ℤ → F)).det := by
      rw [show (Bm.map (Int.cast : ℤ → F)) = (Int.castRingHom F).mapMatrix Bm from rfl,
        ← RingHom.map_det]; rfl
    have e2 : (Ai.map (Int.cast : ℤ → F)).det = 1 := by
      rw [show (Ai.map (Int.cast : ℤ → F)) = (Int.castRingHom F).mapMatrix Ai from rfl,
        ← RingHom.map_det, hAidef, (A⁻¹).2]; simp
    have hDD : atkinLehnerDiag m N F * atkinLehnerDiagInv m N F = 1 :=
      (atkinLehnerDiagGL m N F hN).val_inv
    rw [e1, hcast, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, e2, mul_one,
      ← Matrix.det_mul, hDD, Matrix.det_one]
  have hdet : Bm.det = 1 := by exact_mod_cast hdetF
  refine ⟨⟨Bm, hdet⟩, ?_, ?_⟩
  · intro j hj
    show (N : ℤ) ∣ Bm (Fin.last m) j
    simp only [Bm, Matrix.of_apply, if_true, hj, if_false]
    exact Dvd.intro _ rfl
  · apply Units.ext
    subst hAidef
    exact hcast

lemma conj_existsUnique (m N : ℕ) (F : Type) [Field F] [CharZero F] (hN : (N : F) ≠ 0)
    (A : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ) (hA : gamma0Mem m N A) :
    ∃! B : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ,
      gamma0Mem m N B ∧ slIntToGL m F B = atkinLehnerConj m N F hN (slIntToGL m F A) := by
  obtain ⟨B, hB1, hB2⟩ := conj_exists m N F hN A hA
  exact ⟨B, ⟨hB1, hB2⟩, fun B' hB' => slInt_inj (F := F) B' B (hB'.2.trans hB2.symm)⟩

end Zpart


lemma trace_cast {n : ℕ} {F : Type} [Field F] (M : Matrix (Fin n) (Fin n) ℤ) :
    (M.map (Int.cast : ℤ → F)).trace = ((M.trace : ℤ) : F) := by
  simp [Matrix.trace]

end OMA.P_mo_92207

open OMA.P_mo_92207
theorem OMA.solution : type_of% @OMA.S_mo_92207.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m N hN_pos
    refine ⟨g0_one m N, g0_mul m N, g0_inv m N, ?_⟩
    intro F _ _ hN
    exact ⟨fun g h => conj_mul N hN g h, fun g => conj_conj N hN g,
      fun A hA => conj_existsUnique m N F hN A hA⟩
  · intro m N hN_pos F _ _ V _ _ hN
    have hWL : ∀ f, IsLeftGamma0Inv m N F V f →
        IsLeftGamma0Inv m N F V (atkinLehnerOp m N F hN V f) := by
      intro f hf γ hγ g
      obtain ⟨B, hB, hBeq⟩ := conj_exists m N F hN γ hγ
      show f (atkinLehnerDiagGL m N F hN * contragredientGL m F (slIntToGL m F γ * g)) =
        f (atkinLehnerDiagGL m N F hN * contragredientGL m F g)
      rw [← hf B hB (atkinLehnerDiagGL m N F hN * contragredientGL m F g), hBeq, c_mul]
      congr 1
      simp only [atkinLehnerConj]
      group
    have hWR : ∀ f, IsRightOrthInv m F V f →
        IsRightOrthInv m F V (atkinLehnerOp m N F hN V f) := by
      intro f hf g k hk
      show f (atkinLehnerDiagGL m N F hN * contragredientGL m F (g * k)) =
        f (atkinLehnerDiagGL m N F hN * contragredientGL m F g)
      rw [c_mul, c_orth k hk, ← mul_assoc]
      exact hf _ k hk
    refine ⟨op_op N hN V, hWL, hWR, ?_, ?_⟩
    · intro f χ hf c g
      show f (atkinLehnerDiagGL m N F hN * contragredientGL m F (scalarGL m F c * g)) =
        χ c⁻¹ • f (atkinLehnerDiagGL m N F hN * contragredientGL m F g)
      rw [c_mul, c_scalar, ← mul_assoc, D_scalar, mul_assoc]
      exact hf _ _
    · intro f hfL hfR
      refine ⟨fun g => (2⁻¹ : ℚ) • (f g + atkinLehnerOp m N F hN V f g),
        fun g => (2⁻¹ : ℚ) • (f g - atkinLehnerOp m N F hN V f g), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro γ hγ g
        simp only
        rw [hfL γ hγ g, hWL f hfL γ hγ g]
      · intro g k hk
        simp only
        rw [hfR g k hk, hWR f hfR g k hk]
      · intro γ hγ g
        simp only
        rw [hfL γ hγ g, hWL f hfL γ hγ g]
      · intro g k hk
        simp only
        rw [hfR g k hk, hWR f hfR g k hk]
      · funext g
        have h := congrFun (op_op N hN V f) g
        simp only [atkinLehnerOp] at h ⊢
        rw [h, add_comm]
      · funext g
        have h := congrFun (op_op N hN V f) g
        simp only [atkinLehnerOp, Pi.neg_apply] at h ⊢
        rw [h, ← smul_neg, neg_sub]
      · funext g
        simp only [Pi.add_apply]
        rw [← smul_add, add_add_sub_cancel, ← two_smul ℚ, smul_smul]
        norm_num
  · intro N hN_pos F _ _ V hN
    have h3 : ∀ g : Matrix.GeneralLinearGroup (Fin 2) F, g.val.det = 1 →
        atkinLehnerConj 1 N F hN g = frickeGL2 N F hN * g * (frickeGL2 N F hN)⁻¹ := by
      intro g hg
      have hinv : g.inv = Matrix.adjugate g.val := by
        have h1 := Matrix.adjugate_mul g.val
        rw [hg, one_smul] at h1
        calc g.inv = (Matrix.adjugate g.val * g.val) * g.inv := by rw [h1, Matrix.one_mul]
          _ = Matrix.adjugate g.val := by rw [Matrix.mul_assoc, g.val_inv, Matrix.mul_one]
      apply Units.ext
      show atkinLehnerDiag 1 N F * g.inv.transpose * atkinLehnerDiagInv 1 N F =
        (frickeGL2 N F hN).val * g.val * (frickeGL2 N F hN).inv
      rw [hinv, Matrix.adjugate_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [frickeGL2, atkinLehnerDiag, atkinLehnerDiagInv, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.vecMul, dotProduct, Matrix.diagonal_apply] <;>
        field_simp <;> ring
    refine ⟨h3, ?_⟩
    intro f hf g hg
    have horth : (((frickeGL2 N F hN)⁻¹ * atkinLehnerDiagGL 1 N F hN).val).transpose *
        ((frickeGL2 N F hN)⁻¹ * atkinLehnerDiagGL 1 N F hN).val = 1 := by
      show ((frickeGL2 N F hN).inv * atkinLehnerDiag 1 N F).transpose *
        ((frickeGL2 N F hN).inv * atkinLehnerDiag 1 N F) = 1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [frickeGL2, atkinLehnerDiag, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.vecMul, dotProduct, Matrix.diagonal_apply] <;> field_simp
    have h1 : atkinLehnerDiagGL 1 N F hN * contragredientGL 1 F g =
        (frickeGL2 N F hN * g) * ((frickeGL2 N F hN)⁻¹ * atkinLehnerDiagGL 1 N F hN) := by
      have e : atkinLehnerDiagGL 1 N F hN * contragredientGL 1 F g =
          atkinLehnerConj 1 N F hN g * atkinLehnerDiagGL 1 N F hN := by
        simp only [atkinLehnerConj]
        group
      rw [e, h3 g hg]
      group
    show f (atkinLehnerDiagGL 1 N F hN * contragredientGL 1 F g) = f (frickeGL2 N F hN * g)
    rw [h1]
    exact hf _ _ horth
  · intro m N hm hN_pos F _ _ hN
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have h01 : (0 : Fin (k + 2 + 1)) ≠ 1 := by
      intro h; have := congrArg Fin.val h; simp at this
    have h0l : (0 : Fin (k + 2 + 1)) ≠ Fin.last (k + 2) := by
      intro h; have := congrArg Fin.val h; simp at this
    have h1l : (1 : Fin (k + 2 + 1)) ≠ Fin.last (k + 2) := by
      intro h; have := congrArg Fin.val h; simp at this
    let T : (i j : Fin (k + 2 + 1)) → i ≠ j → ℤ → Matrix.SpecialLinearGroup (Fin (k + 2 + 1)) ℤ :=
      fun i j h c => ⟨Matrix.transvection i j c, Matrix.det_transvection_of_ne i j h c⟩
    have hTinv : ∀ i j (h : i ≠ j) c, (T i j h c)⁻¹ = T i j h (-c) := by
      intro i j h c
      refine inv_eq_of_mul_eq_one_right ?_
      apply Subtype.ext
      show Matrix.transvection i j c * Matrix.transvection i j (-c) = 1
      rw [Matrix.transvection_mul_transvection_same i j h, add_neg_cancel, Matrix.transvection_zero]
    let A := T 0 1 h01 1 * T (Fin.last (k + 2)) 0 h0l.symm (N : ℤ) * T 1 (Fin.last (k + 2)) h1l 1
    have hAv : A.1 = Matrix.transvection 0 1 1 * Matrix.transvection (Fin.last (k + 2)) 0 (N : ℤ) *
        Matrix.transvection 1 (Fin.last (k + 2)) 1 := rfl
    have hAiv : (A⁻¹).1 = Matrix.transvection 1 (Fin.last (k + 2)) (-1) *
        Matrix.transvection (Fin.last (k + 2)) 0 (-(N : ℤ)) * Matrix.transvection 0 1 (-1) := by
      simp only [A, _root_.mul_inv_rev, hTinv]; rw [← _root_.mul_assoc]; rfl
    have htrA : A.1.trace = (k + 2 + 1 : ℕ) := by
      rw [hAv]
      simp [Matrix.transvection, add_mul, mul_add, h01, h0l, h1l, h01.symm, h0l.symm, h1l.symm,
        Matrix.trace_add, Matrix.trace_single_eq_of_ne]
    have htrAi : (A⁻¹).1.trace = (k + 2 + 1 : ℕ) - (N : ℤ) := by
      rw [hAiv]
      simp [Matrix.transvection, add_mul, mul_add, h01, h0l, h1l, h01.symm, h0l.symm, h1l.symm,
        Matrix.trace_add, Matrix.trace_single_eq_of_ne, Matrix.trace_single_eq_same]
      ring
    have hmem : gamma0Mem (k + 2) N A := by
      intro j hj
      rw [hAv]
      simp [Matrix.transvection, add_mul, mul_add, h01, h0l, h1l, h01.symm, h0l.symm, h1l.symm,
        Matrix.single_apply, Matrix.one_apply, hj.symm]
      split_ifs <;> simp
    have htrF : (slIntToGL (k + 2) F A).val.trace = ((k + 2 + 1 : ℕ) : F) := by
      show (A.1.map (Int.cast : ℤ → F)).trace = _
      rw [trace_cast, htrA]
      push_cast; ring
    have htrC : (atkinLehnerConj (k + 2) N F hN (slIntToGL (k + 2) F A)).val.trace =
        ((k + 2 + 1 : ℕ) : F) - (N : F) := by
      rw [trace_conj]
      show ((A⁻¹).1.map (Int.cast : ℤ → F)).trace = _
      rw [trace_cast, htrAi]
      push_cast; ring
    have hne : (atkinLehnerConj (k + 2) N F hN (slIntToGL (k + 2) F A)).val.trace ≠
        (slIntToGL (k + 2) F A).val.trace := by
      rw [htrC, htrF]
      intro h
      exact hN (sub_eq_self.mp h)
    refine ⟨⟨A, hmem, htrF, htrC, hne⟩, ?_⟩
    rintro ⟨W, hW⟩
    apply hne
    rw [← hW A hmem, Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, Units.inv_mul,
      Matrix.one_mul]
