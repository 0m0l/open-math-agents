import OMAStatements.S_mo_279118

open OMA.S_mo_279118 Module Set Matrix MeasureTheory
open scoped BigOperators

namespace OMAAux

lemma pivot {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    (hi : Function.Injective A.mulVec) :
    ∃ p : Fin r → Fin m, (A.submatrix p id).det ≠ 0 := by
  classical
  have hc : A.rank = r := by
    change finrank ℝ ↥(LinearMap.range A.mulVecLin) = r
    rw [LinearMap.finrank_range_of_inj hi]
    simp
  have hs : Submodule.span ℝ (Set.range A.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, hc]
    simp
  obtain ⟨κ, p, hp, hsp, hli⟩ := exists_linearIndependent' ℝ A.row
  letI : Fintype κ := Fintype.ofInjective p hp
  let b := Basis.mk hli (by rw [hsp, hs])
  let e := (Pi.basisFun ℝ (Fin r)).indexEquiv b
  refine ⟨p ∘ e, ?_⟩
  let M := A.submatrix (p ∘ e) id
  have hb : M.row = b ∘ e := by
    funext j i
    change A (p (e j)) i = b (e j) i
    rw [Basis.mk_apply]
    rfl
  have hM : LinearIndependent ℝ M.row := hb ▸ (b.linearIndependent.comp e e.injective)
  rw [← Matrix.det_transpose M]
  intro h0
  obtain ⟨x, hx, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hx
  funext i
  apply (Fintype.linearIndependent_iff.mp hM) x _ i
  ext j
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Matrix.mulVec, dotProduct, Matrix.row_apply, Matrix.transpose_apply, mul_comm] using congrFun hx0 j

lemma absDetBound {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) {K : ℝ}
    (h : ∀ i j, |A i j| ≤ K) :
    |A.det| ≤ (r.factorial : ℝ) * K ^ r := by
  rw [Matrix.det_apply]
  calc
    _ ≤ ∑ p : Equiv.Perm (Fin r), |Equiv.Perm.sign p • ∏ i, A (p i) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Equiv.Perm (Fin r), K ^ r := by
      apply Finset.sum_le_sum
      intro p hp
      have hsgn : |((Equiv.Perm.sign p : ℤˣ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h1 | h1 <;> simp [h1]
      simp only [Units.smul_def, zsmul_eq_mul, abs_mul, hsgn, one_mul, Finset.abs_prod]
      simpa using Finset.prod_le_prod (s := Finset.univ) (fun i _ => abs_nonneg (A (p i) i)) (fun i _ => h (p i) i)
    _ = _ := by simp [Fintype.card_perm]

lemma geomFrame {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Submodule ℝ E} {m r : ℕ} (v : Basis (Fin r) ℝ ↥V) (k : Fin r ≃ Fin (finrank ℝ ↥V))
    (l : Fin m → E →L[ℝ] ℝ) {K : ℝ} (hK : ∀ i, ‖l i‖ ≤ K) (p : Fin r → Fin m) :
    |(Matrix.of (fun i j => l (p i) (v j : E)) : Matrix (Fin r) (Fin r) ℝ).det| ≤
      ((r.factorial : ℝ) * K ^ r) * |(((stdOrthonormalBasis ℝ ↥V).toBasis.toMatrix v).submatrix k id).det| := by
  let o := (stdOrthonormalBasis ℝ ↥V).reindex k.symm
  let U : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => l (p i) (o j : E)
  let D := ((stdOrthonormalBasis ℝ ↥V).toBasis.toMatrix v).submatrix k id
  have hD (i j) : D i j = o.toBasis.repr (v j) i := by
    simp [D, o, Basis.toMatrix_apply, Basis.repr_reindex]
  have hprod : (Matrix.of (fun i j => l (p i) (v j : E)) : Matrix (Fin r) (Fin r) ℝ) = U * D := by
    ext i j
    simp only [Matrix.mul_apply, U, Matrix.of_apply, hD]
    conv_lhs => rw [← o.toBasis.sum_repr (v j)]
    simp [map_sum, mul_comm]
  rw [hprod, Matrix.det_mul, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply absDetBound
  intro i j
  change ‖l (p i) (o j : E)‖ ≤ K
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  change ‖l (p i)‖ * ‖o j‖ ≤ K
  simpa [o.orthonormal.norm_eq_one j] using hK (p i)

lemma discMap {E : Type*} [NormedAddCommGroup E] (Λ : Submodule ℤ E) [DiscreteTopology ↥Λ] (S : Submodule ℤ ↥Λ) :
    DiscreteTopology ↥(S.map Λ.subtype) := by
  let f : ↥(S.map Λ.subtype) → ↥Λ := fun x => ⟨x.val, by
    obtain ⟨y, hy, e⟩ := x.property
    exact e ▸ y.property⟩
  exact DiscreteTopology.of_continuous_injective
    (f := f) (continuous_subtype_val.subtype_mk _) (fun x y h => Subtype.ext (congrArg (fun z : Λ => (z : E)) h))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma coordFrame (Λ : Submodule ℤ E) [DiscreteTopology ↥Λ] (S : Submodule ℤ ↥Λ)
    {r : ℕ} (b : Basis (Fin r) ℤ ↥S) :
    let L := S.map Λ.subtype
    let V := Submodule.span ℝ (L : Set E)
    ∃ (v : Basis (Fin r) ℝ ↥V) (k : Fin r ≃ Fin (finrank ℝ ↥V)),
      (∀ j, (v j : E) = ((b j : Λ) : E)) ∧
      intrinsicCovolume L = |(((stdOrthonormalBasis ℝ ↥V).toBasis.toMatrix v).submatrix k id).det| := by
  classical
  dsimp only
  let L := S.map Λ.subtype
  let V := Submodule.span ℝ (L : Set E)
  let o := (stdOrthonormalBasis ℝ ↥V).toBasis
  let e := o.equivFun
  let f : (Fin (finrank ℝ ↥V) → ℝ) →ₗ[ℝ] E := V.subtype.comp e.symm.toLinearMap
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have hr : (L : Set E) ⊆ LinearMap.range f := by
    intro x hx
    exact ⟨e ⟨x, Submodule.subset_span hx⟩, by simp [f]⟩
  let Q := ZLattice.comap ℝ L f
  letI : DiscreteTopology ↥L := discMap Λ S
  letI : DiscreteTopology ↥Q := ZLattice.comap_discreteTopology ℝ L f.continuous_of_finiteDimensional hf
  have hQ : Q = (L.comap (V.subtype.restrictScalars ℤ)).map (e.toLinearMap.restrictScalars ℤ) := by
    ext x
    constructor
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change (y : E) ∈ L at hy
      change (e.symm (e y) : E) ∈ L
      simpa only [e.symm_apply_apply] using hy
  letI : IsZLattice ℝ Q := ⟨by
    apply Submodule.map_injective_of_injective hf
    rw [Submodule.map_span, Submodule.map_top]
    have h1 : f '' (Q : Set _) = (L : Set E) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        obtain ⟨y, hy⟩ := hr hx
        exact ⟨y, show f y ∈ L from hy.symm ▸ hx, hy⟩
    rw [h1]
    exact le_antisymm (Submodule.span_le.mpr hr) (by
      rintro x ⟨y, rfl⟩
      exact (e.symm y).property)
    ⟩
  let g : ↥S →ₗ[ℤ] (Fin (finrank ℝ ↥V) → ℝ) :=
    (e.toLinearMap.restrictScalars ℤ).comp (LinearMap.codRestrict (V.restrictScalars ℤ)
      (Λ.subtype.comp S.subtype) (fun x => Submodule.subset_span (show ((x : Λ) : E) ∈ L from ⟨x, x.property, rfl⟩)))
  have hg : Function.Injective g := by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : V => (z : E)) (e.injective h)))
  have hgr : LinearMap.range g = Q := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change (e.symm (e _) : E) ∈ L
      rw [e.symm_apply_apply]
      exact ⟨y, y.property, rfl⟩
    · intro hx
      obtain ⟨y, hy, h⟩ := (show (e.symm x : E) ∈ L from hx)
      refine ⟨⟨y, hy⟩, ?_⟩
      apply e.symm.injective
      change e.symm (e _) = _
      rw [e.symm_apply_apply]
      exact Subtype.ext h
  let q : Basis (Fin r) ℤ ↥Q := b.map ((LinearEquiv.ofInjective g hg).trans (LinearEquiv.ofEq _ _ hgr))
  let v : Basis (Fin r) ℝ ↥V := (q.ofZLatticeBasis ℝ Q).map e.symm
  let k := v.indexEquiv o
  refine ⟨v, k, ?_, ?_⟩
  · intro j
    change ((e.symm ((q.ofZLatticeBasis ℝ Q) j)) : E) = _
    rw [Basis.ofZLatticeBasis_apply]
    change ((e.symm (e _)) : E) = _
    rw [e.symm_apply_apply]
    rfl
  · change ZLattice.covolume _ _ = _
    rw [← hQ, ZLattice.covolume_eq_det Q (q.reindex k)]
    rw [← Matrix.det_submatrix_equiv_self k, ← Matrix.det_transpose]
    congr 2
    ext i j
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply, Basis.reindex_apply,
      Equiv.symm_apply_apply, Basis.toMatrix_apply, id_eq]
    change (q j).val (k i) = (o.repr (e.symm ((q.ofZLatticeBasis ℝ Q) j))) (k i)
    rw [Basis.ofZLatticeBasis_apply]
    change (q j).val (k i) = (e (e.symm (q j).val)) (k i)
    rw [e.apply_symm_apply]

lemma coordsBound (Λ : Submodule ℤ E) [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (r : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (S : Submodule ℤ ↥Λ), finrank ℤ ↥S = r →
      ∃ B : Matrix (Fin (finrank ℤ ↥Λ)) (Fin r) ℤ,
        Submodule.span ℤ (Set.range B.col) = S.map (Module.finBasis ℤ ↥Λ).equivFun.toLinearMap ∧
        (∃ p : Fin r → Fin (finrank ℤ ↥Λ), (B.submatrix p id).det ≠ 0) ∧
        ∀ p : Fin r → Fin (finrank ℤ ↥Λ), |((B.submatrix p id).det : ℝ)| ≤ K * intrinsicCovolume (S.map Λ.subtype) := by
  classical
  let m := finrank ℤ ↥Λ
  let z := Module.finBasis ℤ ↥Λ
  let u := z.ofZLatticeBasis ℝ Λ
  let l (i : Fin m) : E →L[ℝ] ℝ := (u.coord i).toContinuousLinearMap
  let H := 1 + ∑ i, ‖l i‖
  have hH : 0 < H := by dsimp [H]; positivity
  have hl : ∀ i, ‖l i‖ ≤ H := by
    intro i
    have hh := Finset.single_le_sum (f := fun j => ‖l j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    dsimp [H]
    linarith
  refine ⟨(r.factorial : ℝ) * H ^ r, by positivity, ?_⟩
  intro S hS
  let b := Module.finBasisOfFinrankEq ℤ ↥S hS
  obtain ⟨v, k, hv, hd⟩ := coordFrame Λ S b
  let V := Submodule.span ℝ ((S.map Λ.subtype : Submodule ℤ E) : Set E)
  let B : Matrix (Fin m) (Fin r) ℤ := Matrix.of fun i j => z.equivFun (b j : Λ) i
  let A : Matrix (Fin m) (Fin r) ℝ := B.map (Int.castRingHom ℝ)
  have hc (i j) : A i j = l i (v j : E) := by
    change (z.repr (b j : Λ) i : ℝ) = u.repr (v j : E) i
    rw [hv]
    exact (Basis.ofZLatticeBasis_repr_apply ℝ Λ z (b j : Λ) i).symm
  have hA : Function.Injective A.mulVec := by
    let F := u.equivFun.toLinearMap.comp V.subtype
    have hEq (x : Fin r → ℝ) : A *ᵥ x = F (v.equivFun.symm x) := by
      rw [Basis.equivFun_symm_apply, map_sum]
      ext i
      simp only [Matrix.mulVec, dotProduct, hc, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      change l i (v j : E) * x j = x j * l i (v j : E)
      exact mul_comm _ _
    intro x y hxy
    rw [hEq, hEq] at hxy
    exact v.equivFun.symm.injective (Subtype.ext (u.equivFun.injective hxy))
  have hdet (p : Fin r → Fin m) : ((B.submatrix p id).det : ℝ) = (A.submatrix p id).det := by
    exact (Int.castRingHom ℝ).map_det (B.submatrix p id)
  refine ⟨B, ?_, ?_, ?_⟩
  · have hcols : B.col = z.equivFun.toLinearMap ∘ (S.subtype ∘ b) := rfl
    rw [hcols, Set.range_comp, ← Submodule.map_span z.equivFun.toLinearMap, Set.range_comp,
      ← Submodule.map_span S.subtype, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  · obtain ⟨p, hp⟩ := pivot A hA
    exact ⟨p, fun h => hp (by rw [← hdet, h]; simp)⟩
  · intro p
    rw [hdet, hd]
    have hmat : A.submatrix p id = Matrix.of (fun i j => l (p i) (v j : E)) := by
      ext i j
      exact hc (p i) j
    rw [hmat]
    exact geomFrame v k l hl p

lemma replaceRow {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ) (p : Fin r → Fin m)
    (i : Fin m) (j : Fin r) :
    (B * (B.submatrix p id).adjugate) i j = (B.submatrix (Function.update p j i) id).det := by
  let P := B.submatrix p id
  have ht : P.transpose.adjugate = P.adjugate.transpose := (Matrix.adjugate_transpose P).symm
  have h := congrFun (congrArg (fun M => M *ᵥ B i) ht) j
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_transpose_apply] at h
  rw [show (B * P.adjugate) i j = (P.adjugate.transpose *ᵥ B i) j by
    simp only [Matrix.mul_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.transpose_apply, mul_comm]]
  rw [← h]
  congr 1
  ext k l
  by_cases he : k = j
  · subst k
    simp [P, Matrix.updateRow_apply]
  · simp [P, Matrix.updateRow_apply, he]

lemma reduceMatrix {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℤ) (p : Fin r → Fin m)
    (hp : (B.submatrix p id).det ≠ 0) {D : ℝ} (hD : 0 ≤ D)
    (hB : ∀ i j, |(((B * (B.submatrix p id).adjugate) i j : ℤ) : ℝ)| ≤ D) :
    ∃ w : Sum (Fin r) (Fin r) → (Fin m → ℤ),
      Submodule.span ℤ (Set.range w) = Submodule.span ℤ (Set.range B.col) ∧
      ∀ k i, |(w k i : ℝ)| ≤ (r + 1 : ℝ) * D := by
  classical
  let P := B.submatrix p id
  let C := B * P.adjugate
  let t (j k : Fin r) : ℝ := (P k j : ℝ) / (P.det : ℝ)
  let f (j k : Fin r) : ℤ := ⌊t j k⌋
  let w : Sum (Fin r) (Fin r) → (Fin m → ℤ) :=
    Sum.elim C.col (fun j => B.col j - C *ᵥ f j)
  have hc (i : Fin m) (j : Fin r) : ∑ k, (C i k : ℝ) * t j k = (B i j : ℝ) := by
    have ha : C * P = P.det • B := by
      change (B * P.adjugate) * P = _
      rw [Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
    have hb := congrArg (fun M : Matrix (Fin m) (Fin r) ℤ => (M i j : ℝ)) ha
    change ((∑ k, C i k * P k j : ℤ) : ℝ) = ((P.det * B i j : ℤ) : ℝ) at hb
    push_cast only [Int.cast_sum, Int.cast_mul] at hb
    simp only [t, ← mul_div_assoc, ← Finset.sum_div, hb]
    have hh : (P.det : ℝ) ≠ 0 := by exact_mod_cast hp
    field_simp
  have hsum (j : Fin r) : C *ᵥ f j = ∑ k, f j k • C.col k := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have hcol (j : Fin r) : C.col j = ∑ k, P.adjugate k j • B.col k := by
    ext i
    simp [C, Matrix.mul_apply, mul_comm]
  refine ⟨w, le_antisymm ?_ ?_, ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have H (j : Fin r) : C.col j ∈ Submodule.span ℤ (Set.range B.col) := by
      rw [hcol]
      exact Submodule.sum_mem _ (fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k)))
    cases j with
    | inl j => exact H j
    | inr j =>
      change B.col j - C *ᵥ f j ∈ _
      rw [hsum]
      exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self j))
        (Submodule.sum_mem _ (fun k hk => Submodule.smul_mem _ _ (H k)))
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have h1 : w (Sum.inr j) ∈ Submodule.span ℤ (Set.range w) := Submodule.subset_span (Set.mem_range_self _)
    have h2 : C *ᵥ f j ∈ Submodule.span ℤ (Set.range w) := by
      rw [hsum]
      exact Submodule.sum_mem _ (fun k hk => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self (f := w) (Sum.inl k))))
    have h3 : w (Sum.inr j) + C *ᵥ f j = B.col j := sub_add_cancel _ _
    exact h3 ▸ Submodule.add_mem _ h1 h2
  · intro k i
    cases k with
    | inl j =>
      refine (hB i j).trans ?_
      nlinarith [show 0 ≤ (r : ℝ) by positivity]
    | inr j =>
      have h1 : (w (Sum.inr j) i : ℝ) = ∑ k, (C i k : ℝ) * (t j k - (f j k : ℝ)) := by
        change (((B i j - (C *ᵥ f j) i : ℤ) : ℝ)) = _
        simp only [Matrix.mulVec, dotProduct, Int.cast_sub, Int.cast_sum, Int.cast_mul, mul_sub, Finset.sum_sub_distrib, hc]
      rw [h1]
      calc
        _ ≤ ∑ k, |(C i k : ℝ) * (t j k - (f j k : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin r, D := by
          apply Finset.sum_le_sum
          intro k hk
          rw [abs_mul]
          have hfrac : |t j k - (f j k : ℝ)| ≤ 1 := by
            change |Int.fract (t j k)| ≤ 1
            rw [abs_of_nonneg (Int.fract_nonneg _)]
            exact (Int.fract_lt_one _).le
          exact (mul_le_mul (hB i k) hfrac (abs_nonneg _) hD).trans_eq (mul_one _)
        _ ≤ _ := by simp; linarith

def intCode : ℤ → ℕ
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

lemma intCode_inj : Function.Injective intCode := by
  intro x y h
  cases x <;> cases y <;> simp only [intCode] at h <;> congr 1 <;> omega

lemma intCode_le (z : ℤ) : (intCode z : ℝ) ≤ 2 * |(z : ℝ)| + 1 := by
  cases z with
  | ofNat n => simp [intCode]
  | negSucc n =>
    have he : ((Int.negSucc n : ℤ) : ℝ) = -((n : ℝ) + 1) := by simp [← Int.neg_ofNat_succ]
    rw [he, abs_neg, abs_of_nonneg (by positivity)]
    simp [intCode]

lemma tupleSum (q : ENNReal) (n : ℕ) :
    (∑' x : Fin n → ℕ, ∏ i, q ^ x i) = (∑' j : ℕ, q ^ j) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).tsum_eq,
      ENNReal.tsum_prod']
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, ih]
    rw [ENNReal.tsum_mul_right, pow_succ']

lemma fromCode {ι : Type*} {n : ℕ} (d : ι → ℝ) (g : ι → Fin n → ℕ)
    (hg : Function.Injective g) {C H : ℝ} (hC : 0 < C) (hH : 0 ≤ H)
    (hd : ∀ i, C ≤ d i) (hb : ∀ i j, (g i j : ℝ) ≤ H * d i + 1) :
    HasExponentialDecay (fun τ => ∑' i, ENNReal.ofReal (Real.exp (-τ * Real.pi * d i ^ 2))) := by
  let q := ENNReal.ofReal (Real.exp (-1))
  let Q := (∑' j : ℕ, q ^ j) ^ n
  have hq : q < 1 := by
    dsimp [q]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_nonneg _) |>.mpr
      (Real.exp_lt_one_iff.mpr (by norm_num))
  have hbase : (∑' j : ℕ, q ^ j) < ⊤ := by
    rw [ENNReal.tsum_geometric q]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq)
  have hQ : Q ≠ ⊤ := ne_of_lt (ENNReal.pow_lt_top hbase)
  let a := Real.pi * C ^ 2 / 2
  let X := (n : ℝ) * (H / C + 1 / C ^ 2)
  let T := 1 + 2 * X / Real.pi
  have hT : 0 < T := by dsimp [T, X]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨Q.toReal + 1, a, T, by positivity, ha, hT, ?_⟩
  intro τ hτ
  have ht : 0 ≤ τ := hT.le.trans hτ
  have hτ' : X ≤ τ * Real.pi / 2 := by
    have hh := mul_le_mul_of_nonneg_right hτ Real.pi_pos.le
    change (1 + 2 * X / Real.pi) * Real.pi ≤ _ at hh
    rw [add_mul, div_mul_cancel₀ _ Real.pi_ne_zero, one_mul] at hh
    linarith [Real.pi_pos]
  have hterm (i : ι) : ENNReal.ofReal (Real.exp (-τ * Real.pi * d i ^ 2)) ≤
      ENNReal.ofReal (Real.exp (-a * τ)) * ∏ j, q ^ g i j := by
    have hi := hd i
    have hi0 : 0 ≤ d i := hC.le.trans hi
    have hi2 : C ^ 2 ≤ d i ^ 2 := by gcongr
    have h₁ : H * d i ≤ H / C * d i ^ 2 := by
      have hh := mul_le_mul_of_nonneg_left hi (mul_nonneg hH hi0)
      apply (le_div_iff₀ hC).2 at hh
      calc
        H * d i ≤ (H * d i * d i) / C := hh
        _ = _ := by ring
    have h₂ : 1 ≤ 1 / C ^ 2 * d i ^ 2 := by
      calc
        1 ≤ d i ^ 2 / C ^ 2 := (le_div_iff₀ (by positivity)).2 (by simpa using hi2)
        _ = _ := by ring
    have hsum : (∑ j, (g i j : ℝ)) ≤ (τ * Real.pi / 2) * d i ^ 2 := calc
      _ ≤ ∑ _j : Fin n, (H * d i + 1) := Finset.sum_le_sum fun j _ => hb i j
      _ = (n : ℝ) * (H * d i + 1) := by simp [mul_add]
      _ ≤ (n : ℝ) * (H / C * d i ^ 2 + 1 / C ^ 2 * d i ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
      _ = X * d i ^ 2 := by dsimp [X]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hτ' (sq_nonneg _)
    have hhalf : a * τ ≤ (τ * Real.pi / 2) * d i ^ 2 := by
      calc
        a * τ = (τ * Real.pi / 2) * C ^ 2 := by dsimp [a]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hi2 (by positivity)
    have hprod : (∏ j, q ^ g i j) = ENNReal.ofReal (Real.exp (-(∑ j, (g i j : ℝ)))) := by
      rw [Finset.prod_pow_eq_pow_sum]
      dsimp only [q]
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
      simp [Nat.cast_sum]
    rw [hprod, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  calc
    _ ≤ ∑' i, ENNReal.ofReal (Real.exp (-a * τ)) * ∏ j, q ^ g i j := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (Real.exp (-a * τ)) * ∑' i, ∏ j, q ^ g i j := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (Real.exp (-a * τ)) * Q := by
      gcongr
      dsimp only [Q]
      rw [← tupleSum]
      exact ENNReal.tsum_comp_le_tsum_of_injective hg _
    _ ≤ ENNReal.ofReal (Real.exp (-a * τ)) * ENNReal.ofReal (Q.toReal + 1) := by
      gcongr
      calc
        Q = ENNReal.ofReal Q.toReal := (ENNReal.ofReal_toReal hQ).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]

end OMAAux

open OMAAux

theorem OMA.solution : type_of% @OMA.S_mo_279118.main := by
  classical
  intro E _ _ _ Λ _ _ r hr hr' prim
  right
  intro C hC
  let I := {S : Submodule ℤ ↥Λ // finrank ℤ ↥S = r ∧
    (prim = true → IsTorsionFree ℤ (↥Λ ⧸ S)) ∧ C < intrinsicCovolume (S.map Λ.subtype)}
  let d (i : I) := intrinsicCovolume (i.val.map Λ.subtype)
  let m := finrank ℤ ↥Λ
  let z := (Module.finBasis ℤ ↥Λ).equivFun
  obtain ⟨K, hK, hmat⟩ := coordsBound Λ r
  have hw (i : I) : ∃ w : Sum (Fin r) (Fin r) → (Fin m → ℤ),
      Submodule.span ℤ (Set.range w) = i.val.map z.toLinearMap ∧
      ∀ j k, |(w j k : ℝ)| ≤ (r + 1 : ℝ) * (K * d i) := by
    obtain ⟨B, hB, ⟨p, hp⟩, hminor⟩ := hmat i.val i.property.1
    obtain ⟨w, hw, hbound⟩ := reduceMatrix B p hp (D := K * d i)
      (mul_nonneg hK.le (hC.le.trans i.property.2.2.le)) (fun j k => by rw [replaceRow]; exact hminor _)
    exact ⟨w, hw.trans hB, hbound⟩
  choose w hw₁ hw₂ using hw
  let J := Sum (Fin r) (Fin r) × Fin m
  let e := Fintype.equivFin J
  let g (i : I) (j : Fin (Fintype.card J)) := intCode (w i (e.symm j).1 (e.symm j).2)
  have hg : Function.Injective g := by
    intro i j hij
    have he : w i = w j := by
      funext a b
      apply intCode_inj
      have hh := congrFun hij (e (a, b))
      simpa only [g, Equiv.symm_apply_apply] using hh
    apply Subtype.ext
    apply Submodule.map_injective_of_injective z.injective
    rw [← hw₁ i, ← hw₁ j, he]
  change HasExponentialDecay (fun τ => ∑' i : I, ENNReal.ofReal (Real.exp (-τ * Real.pi * d i ^ 2)))
  apply fromCode d g hg hC (H := 2 * (r + 1 : ℝ) * K) (by positivity) (fun i => i.property.2.2.le)
  intro i j
  change (intCode (w i (e.symm j).1 (e.symm j).2) : ℝ) ≤ _
  have hh := intCode_le (w i (e.symm j).1 (e.symm j).2)
  have hh' := hw₂ i (e.symm j).1 (e.symm j).2
  linarith only [hh, hh']
