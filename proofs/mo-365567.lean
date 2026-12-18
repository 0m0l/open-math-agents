import OMAStatements.S_mo_365567

open Matrix MvPolynomial OMA.S_mo_365567

private def rows : Fin 5 → Fin 3 → ℂ := ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1], ![0, 1, 1], ![0, 1, -1]]
private def cols : Fin 5 → Fin 3 → ℂ := ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1], ![0, 1, 1], ![0, 1, -1]]
private def fam (i : Fin 5) : Matrix (Fin 3) (Fin 3) ℂ := vecMulVec (rows i) (cols i)

private lemma sum5 {α : Type*} [AddCommMonoid α] (f : Fin 5 → α) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl

private abbrev P := MvPolynomial (Fin 5) ℂ
private abbrev D := TrivSqZeroExt ℂ ℂ

private lemma pen_eq : pencil fam =
    (!![X 0, X 1, 0; 0, X 1 + X 3 + X 4, X 3 - X 4;
      X 2, X 3 - X 4, X 2 + X 3 + X 4] : PolyMatrix ℂ 5 3) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [pencil, fam, rows, cols, vecMulVec, sum5, sub_eq_add_neg,
      cons_val_two, cons_val_three, cons_val_four, vecHead, vecTail, Function.comp_apply] <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365567.main) := by
  intro h
  have hind : LinearIndependent ℂ fam := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h (r c : Fin 3) := congrFun (congrFun hg r) c
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, sum5] at h
    have h00 := h 0 0; have h01 := h 0 1; have h20 := h 2 0; have h11 := h 1 1; have h12 := h 1 2
    norm_num [fam, rows, cols, vecMulVec, cons_val_two, cons_val_three, cons_val_four,
      vecHead, vecTail, Function.comp_apply] at h00 h01 h20 h11 h12
    fin_cases i
    · exact h00
    · exact h01
    · exact h20
    · change g 3 = 0; linear_combination (1 / 2 : ℂ) * (h11 + h12 - h01)
    · change g 4 = 0; linear_combination (1 / 2 : ℂ) * (h11 - h12 - h01)
  have heq := h ℂ 5 3 2 (by decide) (by decide) fam hind fun i =>
    ⟨rows i, cols i,
      fun he => by fin_cases i <;> first | simpa [rows] using congrFun he 0 | simpa [rows] using congrFun he 1 | simpa [rows] using congrFun he 2,
      fun he => by fin_cases i <;> first | simpa [cols] using congrFun he 0 | simpa [cols] using congrFun he 1, rfl⟩
  let I := minorIdeal 2 (pencil fam)
  have mm (u v : Fin 2 ↪ Fin 3) : ((pencil fam).submatrix u v).det ∈ I := Ideal.subset_span ⟨(u, v), rfl⟩
  have hmem : (X 0 * X 1 : P) ^ 2 ∈ I := by
    let e01 := (2 : Fin 3).succAboveEmb; let e02 := (1 : Fin 3).succAboveEmb
    have h1 := mm e01 e01; have h2 := mm e02 e02; have h3 := mm e01 e02; have h4 := mm e02 e01
    rw [pen_eq] at h1 h2 h3 h4
    simp only [det_fin_two, submatrix_apply, show e01 0 = 0 from rfl, show e01 1 = 1 from rfl,
      show e02 0 = 0 from rfl, show e02 1 = 2 from rfl, cons_val_zero, cons_val_one, cons_val_two,
      vecHead, vecTail, Function.comp_apply, cons_val_succ, of_apply, zero_mul, mul_zero, sub_zero] at h1 h2 h3 h4
    change (X 0 * (X 1 + X 3 + X 4) : P) ∈ I at h1
    change (X 0 * (X 2 + X 3 + X 4) : P) ∈ I at h2
    change (X 0 * (X 3 - X 4) : P) ∈ I at h3
    change (X 0 * (X 3 - X 4) - X 1 * X 2 : P) ∈ I at h4
    have h12 : (X 0 * X 1 - X 0 * X 2 : P) ∈ I := by convert I.sub_mem h1 h2 using 1; ring
    have hbc : (X 1 * X 2 : P) ∈ I := by convert I.sub_mem h3 h4 using 1; ring
    convert I.add_mem (I.mul_mem_left (X 0 * X 1) h12) (I.mul_mem_left (X 0 ^ 2) hbc) using 1; ring
  let e : D := TrivSqZeroExt.inr (2 : ℂ)
  let t : D := TrivSqZeroExt.inr (1 : ℂ)
  let sp : P →+* D := eval₂Hom (TrivSqZeroExt.inlHom ℂ ℂ) ![1, e, e, -t, -t]
  have hmap : sp.mapMatrix (pencil fam) = vecMulVec (![1, 0, e] : Fin 3 → D) (![1, e, 0] : Fin 3 → D) := by
    rw [pen_eq]; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [sp, e, t, RingHom.mapMatrix_apply, vecMulVec_apply,
        cons_val_two, cons_val_three, cons_val_four, vecHead, vecTail, Function.comp_apply] <;>
      ext <;> norm_num [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg]
  have hker : I ≤ RingHom.ker sp := Ideal.span_le.2 <| by
    rintro _ ⟨⟨u, v⟩, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.map_det]
    change ((sp.mapMatrix (pencil fam)).submatrix u v).det = 0
    rw [hmap, det_fin_two]; simp only [submatrix_apply, vecMulVec_apply]; ring
  change I.radical = I at heq
  have hp : (X 0 * X 1 : P) ∈ I := heq ▸ (Ideal.mem_radical_iff.2 ⟨2, hmem⟩ : (X 0 * X 1 : P) ∈ I.radical)
  have hs := congrArg TrivSqZeroExt.snd (RingHom.mem_ker.1 (hker hp))
  norm_num [sp, e] at hs
