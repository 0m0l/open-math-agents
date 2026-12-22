import OMAStatements.S_mo_480700

open OMA.S_mo_480700
open Matrix LieAlgebra.SpecialLinear
namespace OMA.P_mo_480700

noncomputable def d (a b : ℂ) : G :=
  ⟨Matrix.diagonal ![a,b,-a-b], by change Matrix.trace (Matrix.diagonal (![a,b,-a-b] : Index → ℂ)) = 0; rw [trace_diagonal, Fin.sum_univ_three]; simp <;> ring⟩

lemma dd (a b : ℂ) : OMA.S_mo_480700.diagonal (d a b) := by
  intro i j h
  exact Matrix.diagonal_apply_ne _ h

lemma diag_eq (H : G) (h : OMA.S_mo_480700.diagonal H) :
    H.val = Matrix.diagonal (fun i => H.val i i) := by
  ext i j
  by_cases e : i = j
  · subst j; simp
  · simp [Matrix.diagonal_apply_ne _ e, h i j e]

lemma entry (H A : G) (h : OMA.S_mo_480700.diagonal H) (i j : Index) :
    (⁅H,A⁆ : G).val i j = (H.val i i - H.val j j) * A.val i j := by
  rw [sl_bracket, Matrix.sub_apply, diag_eq H h, diagonal_mul, mul_diagonal]
  simp
  ring

abbrev E (i j : Index) (h : i ≠ j) := matrixUnit i j h

lemma unit_ne (i j : Index) (h : i ≠ j) : E i j h ≠ 0 := by
  intro e
  have q := congrArg (fun x : G => x.val i j) e
  simpa [matrixUnit] using q

lemma unit_weight (H : G) (h : OMA.S_mo_480700.diagonal H) (i j : Index) (hne : i ≠ j) :
    ⁅H,E i j hne⁆ = (H.val i i - H.val j j) • E i j hne := by
  apply Subtype.ext
  ext p q
  rw [entry H _ h]
  change _ = _ * (Matrix.single i j (1 : ℂ) p q)
  simp only [matrixUnit, val_single, Matrix.single_apply]
  split <;> rename_i hc
  · obtain ⟨rfl,rfl⟩ := hc; rfl
  · simp

lemma scalar_mem (I : LieIdeal ℂ G) {a : ℂ} {X : G} (ha : a ≠ 0)
    (h : a • X ∈ I) : X ∈ I := by
  simpa [smul_smul, inv_mul_cancel₀ ha] using I.smul_mem a⁻¹ h

lemma dbl_matrix (M : Matrix Index Index ℂ) (i j : Index) (h : i ≠ j) :
    let U := Matrix.single j i (1 : ℂ)
    U * (U * M - M * U) - (U * M - M * U) * U = (-2 * M i j) • U := by
  dsimp only
  let U := Matrix.single j i (1 : ℂ)
  change U * (U * M - M * U) - (U * M - M * U) * U = (-2 * M i j) • U
  have hz : U * U = 0 := Matrix.single_mul_single_of_ne (1 : ℂ) j i j h 1
  have hm : U * M * U = Matrix.single j i (M i j) := by simp [U]
  calc
    _ = (U * U) * M - U * M * U - U * M * U + M * (U * U) := by noncomm_ring
    _ = _ := by
      rw [hz,hm]
      ext p q
      simp [U, Matrix.single_apply, Matrix.sub_apply]
      split <;> ring

lemma dbl (A : G) (i j : Index) (h : i ≠ j) :
    ⁅E j i h.symm, ⁅E j i h.symm,A⁆⁆ = (-2 * A.val i j) • E j i h.symm := by
  apply Subtype.ext
  exact dbl_matrix A.val i j h

lemma all_units (I : LieIdeal ℂ G) (i j : Index) (h : i ≠ j) (hm : E i j h ∈ I) :
    ∀ p q : Index, ∀ hpq : p ≠ q, E p q hpq ∈ I := by
  let D := ⁅E j i h.symm,E i j h⁆
  have hD : D ∈ I := I.lie_mem hm
  have hd : D.val = Matrix.single j j (1 : ℂ) - Matrix.single i i 1 := by
    change Matrix.single j i (1 : ℂ) * Matrix.single i j 1 - Matrix.single i j 1 * Matrix.single j i 1 = _
    simp
  have hdg : OMA.S_mo_480700.diagonal D := by
    intro p q hn
    rw [hd]
    simp [Matrix.single_apply, Matrix.sub_apply, show ¬(j = p ∧ j = q) from by aesop, show ¬(i = p ∧ i = q) from by aesop]
  intro p q hpq
  have hn : D.val p p - D.val q q ≠ 0 := by
    rw [hd]
    fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
      first | exact (h rfl).elim | exact (hpq rfl).elim | norm_num [Matrix.sub_apply, Matrix.single_apply]
  apply scalar_mem I (neg_ne_zero.mpr hn)
  have hh : ⁅E p q hpq,D⁆ ∈ I := I.lie_mem hD
  rw [← lie_skew, unit_weight D hdg, ← neg_smul] at hh
  exact hh

lemma simpleG : LieAlgebra.IsSimple ℂ G := by
  constructor
  · intro I
    by_cases hb : I = ⊥
    · exact Or.inl hb
    right
    have ex : ∃ A : G, A ∈ I ∧ A ≠ 0 := by
      by_contra! h
      exact hb ((LieSubmodule.eq_bot_iff I).mpr h)
    obtain ⟨A,hA,hnA⟩ := ex
    have hE : ∀ p q : Index, ∀ h : p ≠ q, E p q h ∈ I := by
      by_cases hf : ∃ i j : Index, ∃ h : i ≠ j, A.val i j ≠ 0
      · obtain ⟨i,j,h,ha⟩ := hf
        exact all_units I j i h.symm (scalar_mem I (mul_ne_zero (by norm_num) ha)
          (dbl A i j h ▸ I.lie_mem (I.lie_mem hA)))
      · push_neg at hf
        have ht : A.val 0 0 + A.val 1 1 + A.val 2 2 = 0 := by
          rw [← trace_fin_three]; exact A.property
        have hn : ∃ i j : Index, ∃ h : i ≠ j, A.val i i - A.val j j ≠ 0 := by
          by_contra! hh
          have h01 := hh 0 1 (by decide)
          have h02 := hh 0 2 (by decide)
          apply hnA
          apply Subtype.ext
          ext i j
          by_cases e : i = j
          · subst j
            have hz : A.val 0 0 = 0 := by linear_combination ht / 3 + h01 / 3 + h02 / 3
            have hz1 : A.val 1 1 = 0 := by linear_combination hz - h01
            have hz2 : A.val 2 2 = 0 := by linear_combination hz - h02
            fin_cases i <;> first | exact hz | exact hz1 | exact hz2
          · exact hf i j e
        obtain ⟨i,j,h,ha⟩ := hn
        have hh : ⁅E i j h,A⁆ ∈ I := I.lie_mem hA
        rw [← lie_skew, unit_weight A (fun i j h => hf i j h), ← neg_smul] at hh
        exact all_units I i j h (scalar_mem I (neg_ne_zero.mpr ha) hh)
    have hD (i j : Index) (h : i ≠ j) : singleSubSingle i j (1 : ℂ) ∈ I := by
      have hh : ⁅E i j h,E j i h.symm⁆ ∈ I := I.lie_mem (hE j i h.symm)
      have he : ⁅E i j h,E j i h.symm⁆ = singleSubSingle i j (1 : ℂ) := by
        apply Subtype.ext
        change Matrix.single i j (1 : ℂ) * Matrix.single j i 1 - Matrix.single j i 1 * Matrix.single i j 1 = Matrix.single i i 1 - Matrix.single j j 1
        simp
      exact he ▸ hh
    apply top_unique
    intro B _
    have ht : B.val 0 0 + B.val 1 1 + B.val 2 2 = 0 := by rw [← trace_fin_three]; exact B.property
    have he : B = B.val 0 0 • singleSubSingle 0 2 1 + B.val 1 1 • singleSubSingle 1 2 1 +
      B.val 0 1 • E 0 1 (by decide) + B.val 0 2 • E 0 2 (by decide) +
      B.val 1 0 • E 1 0 (by decide) + B.val 1 2 • E 1 2 (by decide) +
      B.val 2 0 • E 2 0 (by decide) + B.val 2 1 • E 2 1 (by decide) := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matrixUnit, Matrix.single_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply] <;> linear_combination ht
    rw [he]
    repeat apply I.add_mem
    all_goals apply I.smul_mem
    all_goals first | apply hD; decide | apply hE
  · exact sl_non_abelian Index ℂ (by decide)

lemma cartan : diagonalCartan.IsCartanSubalgebra := by
  constructor
  · letI : IsLieAbelian diagonalCartan := ⟨fun A B => by
      apply Subtype.ext; apply Subtype.ext; ext i j
      change (⁅A.val,B.val⁆ : G).val i j = 0
      rw [entry _ _ A.property]
      by_cases e : i = j
      · subst j; simp
      · rw [B.property i j e, mul_zero]⟩
    infer_instance
  · apply le_antisymm _ diagonalCartan.le_normalizer
    intro A hA i j hij
    have hh := (diagonalCartan.mem_normalizer_iff' A).mp hA (d 1 3) (dd _ _)
    have he := (show OMA.S_mo_480700.diagonal _ from hh) i j hij
    rw [entry _ _ (dd _ _)] at he
    have hn : (d 1 3).val i i - (d 1 3).val j j ≠ 0 := by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | norm_num [d]
    exact (mul_eq_zero.mp he).resolve_left hn

lemma norm_formula (V : G) : squaredNorm V = ∑ i : Index, ∑ j : Index, Complex.normSq (V.val i j) := by
  simp [squaredNorm, hermitian, Matrix.trace, Matrix.mul_apply, Complex.mul_conj, Complex.ofReal_re]

lemma pos_norm (V : G) (h : V ≠ 0) : 0 < squaredNorm V := by
  rw [norm_formula]
  have he : ∃ i j, V.val i j ≠ 0 := by
    by_contra! hh
    exact h (Subtype.ext (Matrix.ext hh))
  obtain ⟨i,j,hij⟩ := he
  exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) ⟨i,Finset.mem_univ _,Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨j,Finset.mem_univ _,Complex.normSq_pos.mpr hij⟩⟩

lemma norm_scale (a : ℂ) (V : G) : squaredNorm (a • V) = Complex.normSq a * squaredNorm V := by
  rw [norm_formula,norm_formula]
  simp [Complex.normSq_mul, Finset.mul_sum]

lemma norm_unit (i j : Index) (h : i ≠ j) : squaredNorm (E i j h) = 1 := by
  change (trace (Matrix.single i j (1 : ℂ) * (Matrix.single i j 1)ᴴ)).re = 1
  have hs : (Matrix.single i j (1 : ℂ))ᴴ = Matrix.single j i 1 := by
    ext a b
    simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
  rw [hs, Matrix.single_mul_single_same, one_mul, trace_single_eq_same]
  norm_num

lemma root (i j : Index) (h : i < j) : rootVector ⟨(i,j),h⟩ (E i j h.ne) :=
  ⟨unit_ne _ _ _, fun H hd => unit_weight H hd _ _ _⟩

abbrev α : PositiveRoot := ⟨(0,1),by decide⟩
abbrev β : PositiveRoot := ⟨(0,2),by decide⟩
abbrev γ : PositiveRoot := ⟨(1,2),by decide⟩

lemma action (X : G) {r : PositiveRoot} (hr : rootVector r X) (a b : ℂ) :
    ⁅X,d a b⁆ = -(rootValue r (d a b)) • X := by
  rw [← lie_skew, hr.2 _ (dd _ _), neg_smul]

lemma highest : highestWeight (E 0 2 (by decide)) := by
  refine ⟨unit_ne _ _ _, ?_, ?_, fun H hh => unit_weight H hh _ _ _⟩
  · rcases simpleG.eq_bot_or_eq_top (LieSubmodule.lieSpan ℂ G {E 0 2 (by decide)}) with h|h
    · exact False.elim (unit_ne 0 2 (by decide) (((LieSubmodule.lieSpan_eq_bot_iff ℂ G G).mp h) _ (by simp)))
    · exact h
  · intro i j h
    apply Subtype.ext
    change Matrix.single i j (1 : ℂ) * Matrix.single 0 2 1 - Matrix.single 0 2 1 * Matrix.single i j 1 = 0
    fin_cases i <;> fin_cases j <;> norm_num at h <;>
      simp [Matrix.single_mul_single_of_ne]

lemma reversal (X Y : G) (hx : rootVector α X) (hy : rootVector β Y) :
    ∃ v : G, reversesOrder X Y v := by
  let t := Real.sqrt (squaredNorm X / (4 * squaredNorm Y))
  have hX := pos_norm X hx.1
  have hY := pos_norm Y hy.1
  have ht : 0 < t := Real.sqrt_pos.2 (div_pos hX (by positivity))
  have hts : t ^ 2 = squaredNorm X / (4 * squaredNorm Y) := Real.sq_sqrt (by positivity)
  let a : ℂ := (1 + (t : ℂ)) / 3
  let b : ℂ := a - 1
  refine ⟨d a b, dd _ _, ?_, ?_⟩ <;> rw [action Y hy, norm_scale]
  all_goals have hb : rootValue β (d a b) = (t : ℂ) := by simp [rootValue, β, d, a, b]; ring
  all_goals rw [hb]; simp [Complex.normSq_ofReal, Complex.normSq_neg]
  · positivity
  · rw [action X hx, norm_scale]
    have ha : rootValue α (d a b) = 1 := by simp [rootValue, α, d, b]
    rw [ha]
    simp [Complex.normSq_neg]
    rw [← pow_two, hts]
    field_simp
    linarith

end OMA.P_mo_480700

open OMA.P_mo_480700

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_480700.main := by
  refine ⟨simpleG, cartan, ?_, ?_, ?_, ?_, ?_, ?_, pos_norm, ?_, ?_, ⟨_,highest⟩, ?_⟩
  · intro X
    apply Subtype.ext
    change (-(-X.valᴴ)ᴴ) = X.val
    simp
  · intro X Y
    apply Subtype.ext
    change -(X.val + Y.val)ᴴ = -X.valᴴ + -Y.valᴴ
    simp [add_comm]
  · intro a X
    apply Subtype.ext
    change -(a • X.val)ᴴ = star a • -X.valᴴ
    simp
  · intro X Y
    apply Subtype.ext
    change -(X.val * Y.val - Y.val * X.val)ᴴ = (-X.valᴴ) * (-Y.valᴴ) - (-Y.valᴴ) * (-X.valᴴ)
    simp [conjTranspose_sub, conjTranspose_mul, neg_sub]
  · intro a U V W
    change trace ((a • U.val + V.val) * W.valᴴ) = _
    simp [hermitian, add_mul, smul_mul_assoc, trace_add, trace_smul, smul_eq_mul]
  · intro V W
    rw [hermitian, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, hermitian]
  · intro X V W
    change trace ((X.val * V.val - V.val * X.val) * W.valᴴ) =
      trace (V.val * (X.valᴴ * W.val - W.val * X.valᴴ)ᴴ)
    simp only [sub_mul, mul_sub, trace_sub, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, trace_mul_comm X.val, ← Matrix.mul_assoc, Matrix.mul_assoc (V.val)]
    simp [Matrix.mul_assoc]
  · intro X V W h
    have he : compactAdjoint X = -X := by simpa [compactConjugation, neg_eq_iff_eq_neg] using h
    change trace ((X.val * V.val - V.val * X.val) * W.valᴴ) = _
    have hs : X.valᴴ = -X.val := congrArg Subtype.val he
    simp only [hermitian, sl_bracket, conjTranspose_sub, conjTranspose_mul, hs, sub_mul, trace_sub, neg_mul, mul_neg]
    rw [Matrix.mul_assoc, trace_mul_comm X.val]
    simp [Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_neg, trace_add, trace_neg, sub_neg_eq_add, neg_sub]
    abel
  · refine ⟨α,β,E 0 1 (by decide),E 0 2 (by decide),d 2 (-3),?_,?_,root 0 1 (by decide),root 0 2 (by decide),⟨γ,E 1 2 (by decide),root 1 2 (by decide),?_⟩,norm_unit _ _ _,norm_unit _ _ _,?_,?_⟩
    · unfold rootLe; decide
    · unfold rootLe; decide
    · intro H; simp [rootValue,α,β,γ]
    · refine ⟨dd _ _,?_,?_⟩
      all_goals rw [action _ (root 0 2 (by decide)),norm_scale,norm_unit]
      all_goals have hb : rootValue β (d 2 (-3)) = 1 := by change (2 : ℂ) - (-2 - -3) = 1; norm_num
      all_goals rw [hb]
      · norm_num [Complex.normSq_neg]
      · rw [action _ (root 0 1 (by decide)),norm_scale,norm_unit]
        have ha : rootValue α (d 2 (-3)) = 5 := by change (2 : ℂ) - (-3) = 5; norm_num
        rw [ha]
        norm_num [Complex.normSq_apply]
    · exact fun X Y hx hy => reversal X Y hx hy
