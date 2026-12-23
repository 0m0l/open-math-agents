import OMAStatements.S_mo_325476

namespace OMA.S_mo_325476.Helpers

variable {K : Type*} [Field K] {v w : ℕ}

private lemma finrank_coords (n : ℕ) : Module.finrank K (Fin n → K) = n := by
  simp

private lemma square_zero_iff (X : Matrix (Fin w) (Fin w) K) :
    X * X = 0 ↔ LinearMap.range X.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
  constructor
  · intro h
    rintro y ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change (X.mulVecLin.comp X.mulVecLin) x = 0
    rw [← Matrix.mulVecLin_mul, h, Matrix.mulVecLin_zero, LinearMap.zero_apply]
  · intro h
    apply Matrix.toLin'.injective
    simp only [Matrix.toLin'_apply', Matrix.mulVecLin_mul, Matrix.mulVecLin_zero]
    apply LinearMap.ext
    intro x
    exact LinearMap.mem_ker.mp (h ⟨x, rfl⟩)

private lemma rank_add_ker {m n : ℕ} (X : Matrix (Fin m) (Fin n) K) :
    X.rank + Module.finrank K (LinearMap.ker X.mulVecLin) = n := by
  simpa only [Matrix.rank, finrank_coords] using
    LinearMap.finrank_range_add_finrank_ker X.mulVecLin

private lemma intermediate {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] {A B : Submodule K V} (hAB : A ≤ B)
    (hA : Module.finrank K A ≤ v) (hB : v ≤ Module.finrank K B) :
    ∃ W : Submodule K V, Module.finrank K W = v ∧ A ≤ W ∧ W ≤ B := by
  let A' := A.comap B.subtype
  have hd : Module.finrank K A' = Module.finrank K A := by
    have hm : A'.map B.subtype = A := by
      rw [Submodule.map_comap_subtype, inf_of_le_right hAB]
    rw [← hm]
    exact (Submodule.equivMapOfInjective B.subtype Subtype.val_injective A').finrank_eq
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl A'
  have hs : Module.finrank K A' + Module.finrank K C = Module.finrank K B :=
    Submodule.finrank_add_eq_of_isCompl hC
  have hn : v - Module.finrank K A ≤ Module.finrank K C := by omega
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hn
  let D := Submodule.span K (Set.range f)
  let g : C →ₗ[K] V := B.subtype.comp C.subtype
  let E := D.map g
  have hE : Module.finrank K E = v - Module.finrank K A := by
    have hg : Function.Injective g := Subtype.val_injective.comp Subtype.val_injective
    rw [← (Submodule.equivMapOfInjective g hg D).finrank_eq]
    rw [finrank_span_eq_card hf, Fintype.card_fin]
  have hEB : E ≤ B := by
    rintro x ⟨⟨⟨y, hyB⟩, _⟩, _, rfl⟩
    exact hyB
  have hAE : Disjoint A E := by
    rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    constructor
    · rintro ⟨hx, ⟨⟨y, hy⟩, _, rfl⟩⟩
      have hy' : y ∈ A' ⊓ C := ⟨hx, hy⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot] at hy'
      exact congrArg Subtype.val hy'
    · rintro rfl
      exact ⟨A.zero_mem, E.zero_mem⟩
  refine ⟨A ⊔ E, ?_, le_sup_left, sup_le hAB hEB⟩
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A E
  rw [hAE.eq_bot, finrank_bot, add_zero, hE] at hsum
  omega

private lemma matrix_factors {X : Matrix (Fin w) (Fin w) K}
    (i : (Fin w → K) →ₗ[K] (Fin v → K)) (j : (Fin v → K) →ₗ[K] (Fin w → K))
    (hij : i.comp j = 0) (hji : j.comp i = X.mulVecLin) :
    LinearMap.toMatrix' i * LinearMap.toMatrix' j = 0 ∧
    LinearMap.toMatrix' j * LinearMap.toMatrix' i = X := by
  constructor
  · rw [← LinearMap.toMatrix'_comp, hij, map_zero]
  · rw [← LinearMap.toMatrix'_comp, hji, ← Matrix.toLin'_apply',
      LinearMap.toMatrix'_toLin']

private lemma split_factors {X : Matrix (Fin w) (Fin w) K}
    {W : Submodule K (Fin w → K)}
    (hr : LinearMap.range X.mulVecLin ≤ W) (hk : W ≤ LinearMap.ker X.mulVecLin)
    (e : W →ₗ[K] (Fin v → K)) (p : (Fin v → K) →ₗ[K] W)
    (hp : Function.LeftInverse p e) :
    ∃ (i : Matrix (Fin v) (Fin w) K) (j : Matrix (Fin w) (Fin v) K),
      i * j = 0 ∧ j * i = X ∧ j.mulVec = fun x => (p x : Fin w → K) := by
  let a := X.mulVecLin.codRestrict W fun x => hr ⟨x, rfl⟩
  let i := e.comp a
  let j := W.subtype.comp p
  have hij : i.comp j = 0 := by
    apply LinearMap.ext
    intro x
    have hz : a (j x) = 0 := Subtype.ext (LinearMap.mem_ker.mp (hk (p x).property))
    change e (a (j x)) = 0
    rw [hz, map_zero]
  have hji : j.comp i = X.mulVecLin := by
    apply LinearMap.ext
    intro x
    change (p (e (a x)) : Fin w → K) = X.mulVecLin x
    rw [hp]
    rfl
  obtain ⟨h₁, h₂⟩ := matrix_factors i j hij hji
  refine ⟨LinearMap.toMatrix' i, LinearMap.toMatrix' j, h₁, h₂, ?_⟩
  change ⇑(Matrix.toLin' (LinearMap.toMatrix' j)) = _
  rw [Matrix.toLin'_toMatrix']
  rfl

private lemma springer (X : Matrix (Fin w) (Fin w) K) :
    InM1Pos v w X ↔
      ∃ W : Submodule K (Fin w → K),
        Module.finrank K W = v ∧ LinearMap.range X.mulVecLin ≤ W ∧
          W ≤ LinearMap.ker X.mulVecLin := by
  constructor
  · rintro ⟨i, j, hij, hji, hinj⟩
    refine ⟨LinearMap.range j.mulVecLin, ?_, ?_, ?_⟩
    · rw [LinearMap.finrank_range_of_inj hinj, finrank_coords]
    · rintro y ⟨x, rfl⟩
      rw [← hji, Matrix.mulVecLin_mul, LinearMap.comp_apply]
      exact ⟨i.mulVecLin x, rfl⟩
    · rintro y ⟨z, rfl⟩
      rw [LinearMap.mem_ker, ← hji, Matrix.mulVecLin_mul, LinearMap.comp_apply,
        ← LinearMap.comp_apply (f := i.mulVecLin) (g := j.mulVecLin),
        ← Matrix.mulVecLin_mul, hij, Matrix.mulVecLin_zero, LinearMap.zero_apply, map_zero]
  · rintro ⟨W, hW, hr, hk⟩
    let e : W ≃ₗ[K] (Fin v → K) :=
      LinearEquiv.ofFinrankEq W (Fin v → K) (by rw [hW, finrank_coords])
    obtain ⟨i, j, hij, hji, hj⟩ := split_factors hr hk e.toLinearMap e.symm.toLinearMap
      e.left_inv
    refine ⟨i, j, hij, hji, ?_⟩
    rw [hj]
    exact Subtype.val_injective.comp e.symm.injective

private lemma pos_empty (h : w < v) (X : Matrix (Fin w) (Fin w) K) : ¬ InM1Pos v w X := by
  rw [springer]
  rintro ⟨W, hW, _, _⟩
  have hd := Submodule.finrank_le W
  rw [hW, finrank_coords] at hd
  omega

private lemma pos_nilp (hvw : v ≤ w) (X : Matrix (Fin w) (Fin w) K) :
    InM1Pos v w X ↔ InNilpOrbitClosure w (min v (w - v)) X := by
  rw [springer]
  have hs := rank_add_ker X
  constructor
  · rintro ⟨W, hW, hr, hk⟩
    have h₁ : X.rank ≤ v := by
      simpa only [Matrix.rank, hW] using Submodule.finrank_mono hr
    have h₂ : v ≤ Module.finrank K (LinearMap.ker X.mulVecLin) := by
      simpa only [hW] using Submodule.finrank_mono hk
    exact ⟨(square_zero_iff X).mpr (hr.trans hk), le_min h₁ (by omega)⟩
  · rintro ⟨hXX, hrank⟩
    have h₁ : Module.finrank K (LinearMap.range X.mulVecLin) ≤ v :=
      hrank.trans (min_le_left _ _)
    have h₂ := hrank.trans (min_le_right v (w - v))
    exact intermediate ((square_zero_iff X).mp hXX) h₁ (by omega)

private lemma affine_nilp (X : Matrix (Fin w) (Fin w) K) :
    InM0 v w X ↔ InNilpOrbitClosure w (min v (w / 2)) X := by
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    have hz : (j * i) * (j * i) = 0 := by
      calc
        (j * i) * (j * i) = j * (i * j) * i := by simp [Matrix.mul_assoc]
        _ = 0 := by simp [hij]
    have h₁ : (j * i).rank ≤ v := (Matrix.rank_mul_le_left j i).trans (Matrix.rank_le_width j)
    have h₂ : (j * i).rank ≤ Module.finrank K (LinearMap.ker (j * i).mulVecLin) :=
      Submodule.finrank_mono ((square_zero_iff (j * i)).mp hz)
    have hs := rank_add_ker (j * i)
    exact ⟨hz, le_min h₁ (by omega)⟩
  · rintro ⟨hz, hr⟩
    let W := LinearMap.range X.mulVecLin
    have hd : Module.finrank K W ≤ Module.finrank K (Fin v → K) := by
      rw [finrank_coords]
      exact hr.trans (min_le_left _ _)
    obtain ⟨e, he⟩ := finrank_le_iff_exists_linearMap.mp hd
    have hk := LinearMap.ker_eq_bot.mpr he
    obtain ⟨i, j, hij, hji, _⟩ :=
      split_factors (W := W) le_rfl ((square_zero_iff X).mp hz) e e.leftInverse
        (LinearMap.leftInverse_apply_of_inj hk)
    exact ⟨i, j, hij, hji⟩

private lemma surj_iff_transpose_inj (i : Matrix (Fin v) (Fin w) K) :
    Function.Surjective i.mulVec ↔ Function.Injective i.transpose.mulVec := by
  change Function.Surjective i.mulVecLin ↔ Function.Injective i.transpose.mulVecLin
  rw [← LinearMap.range_eq_top, ← LinearMap.ker_eq_bot]
  have hs := rank_add_ker i.transpose
  rw [Matrix.rank_transpose] at hs
  constructor
  · intro ht
    have hr : i.rank = v := by rw [Matrix.rank, ht, finrank_top, finrank_coords]
    exact Submodule.finrank_eq_zero.mp (by omega)
  · intro hb
    rw [hb, finrank_bot, add_zero] at hs
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_coords]
    exact hs

private lemma neg_transpose (X : Matrix (Fin w) (Fin w) K) :
    InM1Neg v w X ↔ InM1Pos v w X.transpose := by
  constructor
  · rintro ⟨i, j, hij, hji, hi⟩
    refine ⟨j.transpose, i.transpose, ?_, ?_, (surj_iff_transpose_inj i).mp hi⟩
    · rw [← Matrix.transpose_mul, hij, Matrix.transpose_zero]
    · rw [← Matrix.transpose_mul, hji]
  · rintro ⟨i, j, hij, hji, hj⟩
    refine ⟨j.transpose, i.transpose, ?_, ?_, ?_⟩
    · rw [← Matrix.transpose_mul, hij, Matrix.transpose_zero]
    · rw [← Matrix.transpose_mul, hji, Matrix.transpose_transpose]
    · rw [surj_iff_transpose_inj, Matrix.transpose_transpose]
      exact hj

private lemma neg_nilp (hvw : v ≤ w) (X : Matrix (Fin w) (Fin w) K) :
    InM1Neg v w X ↔ InNilpOrbitClosure w (min v (w - v)) X := by
  rw [neg_transpose, pos_nilp hvw]
  unfold InNilpOrbitClosure
  rw [← Matrix.transpose_mul, Matrix.transpose_eq_zero, Matrix.rank_transpose]

private lemma neg_empty (h : w < v) (X : Matrix (Fin w) (Fin w) K) : ¬ InM1Neg v w X :=
  fun hx => pos_empty h X.transpose ((neg_transpose X).mp hx)

private lemma std_square_zero (w r : ℕ) : stdNilp K w r * stdNilp K w r = 0 := by
  ext a c
  simp only [Matrix.mul_apply, Matrix.zero_apply, stdNilp, Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro b _
  by_cases h : a.val < r ∧ b.val = a.val + r
  · have hn : ¬ (b.val < r ∧ c.val = b.val + r) := by omega
    simp [hn]
  · simp [h]

private lemma std_rank (w r : ℕ) (hr : 2 * r ≤ w) : (stdNilp K w r).rank = r := by
  let e : Fin r ↪ Fin w := Fin.castLEEmb (by omega)
  let s : Fin r → Fin w := fun a => ⟨a.val + r, by have := a.isLt; omega⟩
  apply le_antisymm
  · let S := Finset.univ.map e
    have hS : S.card = r := by simp [S]
    refine (Matrix.rank_le_card_of_support_subset (stdNilp K w r) S ?_).trans hS.le
    intro a ha
    change (stdNilp K w r).row a ≠ 0 at ha
    change a ∈ S
    by_cases h : a.val < r
    · exact Finset.mem_map.mpr ⟨⟨a.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · exfalso
      apply ha
      funext b
      change (if a.val < r ∧ b.val = a.val + r then (1 : K) else 0) = 0
      simp [h]
  · have hsub : (stdNilp K w r).submatrix e s = 1 := by
      ext a b
      rw [Matrix.submatrix_apply, Matrix.one_apply]
      change (if a.val < r ∧ b.val + r = a.val + r then (1 : K) else 0) = _
      have hab : (b.val + r = a.val + r) ↔ a = b := by
        constructor
        · intro h
          apply Fin.ext
          omega
        · rintro rfl
          rfl
      simp only [a.isLt, true_and, hab]
    have h := Matrix.rank_submatrix_le (stdNilp K w r) e s
    simpa only [hsub, Matrix.rank_one, Fintype.card_fin] using h

end OMA.S_mo_325476.Helpers

open OMA.S_mo_325476 OMA.S_mo_325476.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_325476.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ v w X
    refine ⟨affine_nilp X, fun h => pos_nilp h X, fun h => pos_empty h X,
      fun h => neg_nilp h X, fun h => neg_empty h X, ?_, ?_⟩
    · intro h
      exact (pos_nilp h X).trans (neg_nilp h X).symm
    · intro h
      rw [pos_nilp h X, affine_nilp X]
      have hm : min (min v (w - v)) (w / 2) = min v (w - v) := by omega
      rw [hm]
  · intro K _ v w
    refine ⟨?_, fun r hr => ⟨std_square_zero w r, std_rank w r hr⟩⟩
    constructor
    · intro h
      by_contra hb
      let r := w / 2
      have hr : 2 * r ≤ w := by omega
      let X := stdNilp K w r
      have hXr : X.rank = r := std_rank w r hr
      have hX0 : InM0 v w X :=
        (affine_nilp X).mpr ⟨std_square_zero w r, by rw [hXr]; omega⟩
      have hX1 := (h X).mpr hX0
      by_cases hvw : v ≤ w
      · have hle := ((pos_nilp hvw X).mp hX1).2
        rw [hXr] at hle
        omega
      · exact pos_empty (by omega) X hX1
    · intro h X
      have hvw : v ≤ w := by omega
      rw [pos_nilp hvw X, affine_nilp X]
      have hm : min v (w - v) = min v (w / 2) := by omega
      rw [hm]
  · intro K _ v w X hvw
    have hvw' : w - v ≤ w := Nat.sub_le w v
    refine ⟨?_, ?_, springer X⟩
    · rw [pos_nilp hvw X, neg_nilp hvw' X]
      have hm : min v (w - v) = min (w - v) (w - (w - v)) := by omega
      rw [hm]
    · intro h
      constructor
      · rw [pos_nilp hvw X, affine_nilp X]
        have hm : min v (w - v) = min (w - v) (w / 2) := by omega
        rw [hm]
      · rw [pos_nilp hvw' X, affine_nilp X]
        have hm : min (w - v) (w - (w - v)) = min (w - v) (w / 2) := by omega
        rw [hm]
  · intro K _
    have ha (X : Matrix (Fin 6) (Fin 6) K) :
        InM0 4 6 X ↔ InNilpOrbitClosure 6 3 X := affine_nilp X
    have hp (X : Matrix (Fin 6) (Fin 6) K) :
        InM1Pos 4 6 X ↔ InNilpOrbitClosure 6 2 X := pos_nilp (by decide : 4 ≤ 6) X
    refine ⟨ha, hp, ⟨?_, ?_⟩, ?_⟩
    · exact (ha _).mpr ⟨std_square_zero 6 3, (std_rank 6 3 (by decide)).le⟩
    · intro h
      have hle := ((hp _).mp h).2
      rw [std_rank 6 3 (by decide)] at hle
      omega
    · intro X
      have hn : InM1Neg 2 6 X ↔ InNilpOrbitClosure 6 2 X :=
        neg_nilp (by decide : 2 ≤ 6) X
      have h₂ : InM0 2 6 X ↔ InNilpOrbitClosure 6 2 X := affine_nilp X
      exact ⟨(hp X).trans hn.symm, hn.trans h₂.symm⟩
