import OMAStatements.S_mo_368169

namespace OMA.S_mo_368169
open scoped Topology Matrix

/-- A continuous map with continuous local sections induces the quotient topology. -/
theorem coinduced_eq_of_local_sections {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    (charts : ∀ y : Y, ∃ U : Set Y, y ∈ U ∧ IsOpen U ∧
      ∃ s : U → X, Continuous s ∧ ∀ u : U, f (s u) = u.val) :
    TopologicalSpace.coinduced f (inferInstance : TopologicalSpace X) =
      (inferInstance : TopologicalSpace Y) := by
  apply le_antisymm (continuous_iff_coinduced_le.mp hf)
  apply TopologicalSpace.le_def.mpr
  intro V hV
  have hopen : IsOpen (f ⁻¹' V) := isOpen_coinduced.mp hV
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨U, hyU, hU, s, hs, hright⟩ := charts y
  let W : Set Y := Subtype.val '' (s ⁻¹' (f ⁻¹' V))
  have hW : IsOpen W := hU.isOpenMap_subtype_val _ (hopen.preimage hs)
  have hyW : y ∈ W := ⟨⟨y, hyU⟩, by simpa only [Set.mem_preimage, hright] using hy, rfl⟩
  apply Filter.mem_of_superset (hW.mem_nhds hyW)
  rintro _ ⟨u, hu, rfl⟩
  simpa only [Set.mem_preimage, hright] using hu

/-- An ordered basis of a plane supplies a frame mapping to that plane. -/
theorem columnSpace_surjective (F : Type*) [Field F] (n k : ℕ) :
    Function.Surjective (columnSpace (F := F) (n := n) (k := k)) := by
  intro W
  let b := Module.finBasisOfFinrankEq F W.val W.property
  let A : Matrix (Fin n) (Fin k) F := fun i j => (b j : Fin n → F) i
  have hcols : Set.range A.col = W.val.subtype '' Set.range b := by
    change Set.range (W.val.subtype ∘ b) = _
    exact Set.range_comp _ _
  have hspan : Submodule.span F (Set.range A.col) = W.val := by
    rw [hcols, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hrank : A.rank = k := by
    rw [A.rank_eq_finrank_span_cols, hspan]
    exact W.property
  exact ⟨⟨A, hrank⟩, Subtype.ext hspan⟩

/-- Each standard wedge coordinate of a frame is its corresponding row minor. -/
theorem wedgeCoordinates_columns {F : Type*} [Field F] {n k : ℕ}
    (A : Matrix (Fin n) (Fin k) F) (s : Set.powersetCard (Fin n) k) :
    wedgeCoordinates (exteriorPower.ιMulti F k A.col) s =
      (A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det := by
  change (Module.Basis.coord ((Pi.basisFun F (Fin n)).exteriorPower k) s) _ = _
  rw [exteriorPower.basis_coord, exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
  congr 1

theorem frameWedge_ne_zero {F : Type*} [Field F] {n k : ℕ} (A : Frames F n k) :
    exteriorPower.ιMulti F k A.val.col ≠ 0 := by
  have hcols : LinearIndependent F A.val.col := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Fin k) = Module.finrank F (Submodule.span F (Set.range A.val.col))
    rw [Fintype.card_fin, ← A.val.rank_eq_finrank_span_cols, A.property]
  let e : Fin k ↪o Fin k := (OrderIso.refl (Fin k)).toOrderEmbedding
  let s := Set.powersetCard.ofFinEmbEquiv e
  have h := (exteriorPower.ιMulti_family_linearIndependent_field (n := k) hcols).ne_zero s
  simpa [exteriorPower.ιMulti_family, s, e, Function.comp_def] using h

/-- The nonzero wedge of the columns represents the Plücker point of their span. -/
theorem plucker_columnSpace {F : Type*} [Field F] {n k : ℕ} (A : Frames F n k) :
    plucker (columnSpace A) =
      Projectivization.mk F (exteriorPower.ιMulti F k A.val.col) (frameWedge_ne_zero A) := by
  apply Projectivization.submodule_injective
  let W := (columnSpace A).val
  let v := exteriorPower.ιMulti F k A.val.col
  have hmem : v ∈ (plucker (columnSpace A)).submodule := by
    unfold plucker
    rw [Projectivization.submodule_mk'']
    let c : Fin k → W := fun j => ⟨A.val.col j, Submodule.subset_span ⟨j, rfl⟩⟩
    exact ⟨exteriorPower.ιMulti F k c, exteriorPower.map_apply_ιMulti W.subtype c⟩
  rw [Projectivization.submodule_mk]
  symm
  apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)
  rw [Projectivization.finrank_submodule, finrank_span_singleton (frameWedge_ne_zero A)]

/-- The row minor polynomial evaluates to the corresponding wedge coordinate. -/
noncomputable def minorPolynomial (F : Type*) [Field F] {n k : ℕ}
    (s : Set.powersetCard (Fin n) k) : MvPolynomial (Fin n × Fin k) F :=
  (Matrix.of fun i j : Fin k =>
    MvPolynomial.X (Set.powersetCard.ofFinEmbEquiv.symm s i, j)).det

theorem eval_minorPolynomial {F : Type*} [Field F] {n k : ℕ}
    (A : Matrix (Fin n) (Fin k) F) (s : Set.powersetCard (Fin n) k) :
    MvPolynomial.eval (fun i => A i.1 i.2) (minorPolynomial F s) =
      wedgeCoordinates (exteriorPower.ιMulti F k A.col) s := by
  rw [minorPolynomial, RingHom.map_det, wedgeCoordinates_columns]
  congr 1
  ext i j
  simp [Matrix.map_apply]

/-- Scaling all inputs multiplies a homogeneous evaluation by a single power. -/
theorem eval_scaled {F σ : Type*} [Field F] {p : MvPolynomial σ F} {d : ℕ}
    (hp : p.IsHomogeneous d) (a : F) (x : σ → F) :
    MvPolynomial.eval (fun i => a * x i) p = a ^ d * MvPolynomial.eval x p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [MvPolynomial.eval_sum, MvPolynomial.eval_monomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hm]
  ac_rfl

/-- Pulling a projective basic open back along the frame map gives a frame basic open. -/
theorem continuous_columnSpace {F : Type*} [Field F] {n k : ℕ} :
    Continuous[framesZariski F n k, TopologicalSpace.induced plucker (projectiveZariski F n k)]
      columnSpace := by
  rw [continuous_induced_rng]
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨p, d, hp, rfl⟩
  let q := MvPolynomial.aeval (minorPolynomial F (n := n) (k := k)) p
  let U : Set (Matrix (Fin n) (Fin k) F) := { A | MvPolynomial.eval (fun i => A i.1 i.2) q ≠ 0 }
  have hopen : IsOpen[matrixZariski F n k] U := TopologicalSpace.isOpen_generateFrom_of_mem ⟨q, rfl⟩
  convert hopen.preimage continuous_induced_dom using 1
  ext A
  change MvPolynomial.eval (wedgeCoordinates (plucker (columnSpace A)).rep) p ≠ 0 ↔
    MvPolynomial.eval (fun i => A.val i.1 i.2) q ≠ 0
  rw [plucker_columnSpace]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F _ (frameWedge_ne_zero A)
  rw [← ha]
  have hscale : wedgeCoordinates (a • exteriorPower.ιMulti F k A.val.col) =
      fun i => (a : F) * wedgeCoordinates (exteriorPower.ιMulti F k A.val.col) i := by
    change ((Pi.basisFun F (Fin n)).exteriorPower k).equivFun
      ((a : F) • exteriorPower.ιMulti F k A.val.col) = _
    rw [map_smul]
    rfl
  rw [hscale, eval_scaled hp, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ a.ne_zero)]
  change _ ↔ MvPolynomial.aeval (fun i => A.val i.1 i.2) q ≠ 0
  dsimp only [q]
  rw [MvPolynomial.comp_aeval_apply]
  simp only [MvPolynomial.aeval_eq_eval, eval_minorPolynomial]

/-- Normalize a frame by making the selected rows the identity matrix. -/
noncomputable def normalizedMatrix {F : Type*} [Field F] {n k : ℕ}
    (A : Matrix (Fin n) (Fin k) F) (e : Fin k → Fin n) : Matrix (Fin n) (Fin k) F :=
  A * (A.submatrix e id)⁻¹

theorem normalizedMatrix_submatrix {F : Type*} [Field F] {n k : ℕ}
    (A : Matrix (Fin n) (Fin k) F) (e : Fin k → Fin n)
    (h : (A.submatrix e id).det ≠ 0) : (normalizedMatrix A e).submatrix e id = 1 := by
  rw [normalizedMatrix, Matrix.submatrix_mul _ _ e id id Function.bijective_id]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)

theorem normalizedMatrix_span {F : Type*} [Field F] {n k : ℕ}
    (A : Matrix (Fin n) (Fin k) F) (e : Fin k → Fin n)
    (h : (A.submatrix e id).det ≠ 0) :
    Submodule.span F (Set.range (normalizedMatrix A e).col) =
      Submodule.span F (Set.range A.col) := by
  rw [← Matrix.range_mulVecLin, ← Matrix.range_mulVecLin, normalizedMatrix, Matrix.mulVecLin_mul]
  apply LinearMap.range_comp_of_range_eq_top
  apply LinearMap.range_eq_top.mpr
  intro x
  refine ⟨(A.submatrix e id).mulVec x, ?_⟩
  change (A.submatrix e id)⁻¹ *ᵥ ((A.submatrix e id) *ᵥ x) = x
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec]

/-- Row replacement computes the numerator of an entry of the normalized frame. -/
theorem normalizedMatrix_apply {F : Type*} [Field F] {n k : ℕ}
    (A : Matrix (Fin n) (Fin k) F) (e : Fin k → Fin n)
    (h : (A.submatrix e id).det ≠ 0) (i : Fin n) (j : Fin k) :
    normalizedMatrix A e i j =
      ((A.submatrix e id).updateRow j (A i)).det / (A.submatrix e id).det := by
  let B := A.submatrix e id
  have hh := congrFun (Matrix.det_smul_inv_vecMul_eq_cramer_transpose B (A i)
    (isUnit_iff_ne_zero.mpr h)) j
  change B.det * (A i ᵥ* B⁻¹) j = B.transpose.cramer (A i) j at hh
  rw [Matrix.cramer_transpose_apply] at hh
  apply (eq_div_iff h).mpr
  change (A i ᵥ* B⁻¹) j * B.det = _
  rwa [mul_comm]

/-- The determinant of any ordered list of rows, as a linear form on wedges. -/
noncomputable def rowDetForm (F : Type*) [Field F] {n k : ℕ} (e : Fin k → Fin n) :
    Module.Dual F (⋀[F]^k (Fin n → F)) :=
  exteriorPower.pairingDual F (Fin n → F) k
    (exteriorPower.ιMulti F k (fun j => (Pi.basisFun F (Fin n)).coord (e j)))

theorem rowDetForm_columns {F : Type*} [Field F] {n k : ℕ}
    (A : Matrix (Fin n) (Fin k) F) (e : Fin k → Fin n) :
    rowDetForm F e (exteriorPower.ιMulti F k A.col) = (A.submatrix e id).det := by
  rw [rowDetForm, exteriorPower.pairingDual_ιMulti_ιMulti, ← Matrix.det_transpose]
  congr 1

theorem rowDetForm_update_columns {F : Type*} [Field F] {n k : ℕ}
    (A : Matrix (Fin n) (Fin k) F) (e : Fin k → Fin n) (i : Fin n) (j : Fin k) :
    rowDetForm F (Function.update e j i) (exteriorPower.ιMulti F k A.col) =
      ((A.submatrix e id).updateRow j (A i)).det := by
  rw [rowDetForm_columns]
  congr 1
  ext u v
  by_cases hu : u = j
  · subst u
    simp [Matrix.updateRow_apply]
  · simp [Matrix.updateRow_apply, hu]

/-- The nonzero minor of a projective representative supplies a frame of the same plane. -/
theorem exists_normalized_frame {F : Type*} [Field F] {n k : ℕ}
    (W : Grassmannian F n k) (e : Fin k → Fin n)
    (h : rowDetForm F e (plucker W).rep ≠ 0) :
    ∃ B : Frames F n k, columnSpace B = W ∧
      ∀ i j, B.val i j = rowDetForm F (Function.update e j i) (plucker W).rep /
        rowDetForm F e (plucker W).rep := by
  obtain ⟨A, rfl⟩ := columnSpace_surjective F n k W
  rw [plucker_columnSpace] at h ⊢
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F _ (frameWedge_ne_zero A)
  rw [← ha] at h ⊢
  have hminor : (A.val.submatrix e id).det ≠ 0 := by
    change rowDetForm F e ((a : F) • _) ≠ 0 at h
    rw [map_smul, rowDetForm_columns] at h
    exact (mul_ne_zero_iff.mp h).2
  have hrank : (normalizedMatrix A.val e).rank = k := by
    rw [Matrix.rank_eq_finrank_span_cols, normalizedMatrix_span _ _ hminor,
      ← Matrix.rank_eq_finrank_span_cols]
    exact A.property
  refine ⟨⟨normalizedMatrix A.val e, hrank⟩, Subtype.ext (normalizedMatrix_span _ _ hminor), ?_⟩
  intro i j
  change normalizedMatrix A.val e i j =
    rowDetForm F (Function.update e j i) ((a : F) • exteriorPower.ιMulti F k A.val.col) /
      rowDetForm F e ((a : F) • exteriorPower.ιMulti F k A.val.col)
  rw [normalizedMatrix_apply _ _ hminor, map_smul, map_smul,
    rowDetForm_update_columns, rowDetForm_columns]
  simp only [smul_eq_mul]
  rw [mul_div_mul_left _ _ a.ne_zero]

/-- Express an exterior linear form as a degree-one polynomial in Plücker coordinates. -/
theorem exists_linear_polynomial {F : Type*} [Field F] {n k : ℕ}
    (L : Module.Dual F (⋀[F]^k (Fin n → F))) :
    ∃ p : MvPolynomial (Set.powersetCard (Fin n) k) F, p.IsHomogeneous 1 ∧
      ∀ v, MvPolynomial.eval (wedgeCoordinates v) p = L v := by
  let b := (Pi.basisFun F (Fin n)).exteriorPower k
  refine ⟨∑ s, MvPolynomial.C (L (b s)) * MvPolynomial.X s, ?_, ?_⟩
  · apply MvPolynomial.IsHomogeneous.sum
    intro s _
    simpa using (MvPolynomial.isHomogeneous_C _ (L (b s))).mul (MvPolynomial.isHomogeneous_X F s)
  · intro v
    rw [MvPolynomial.eval_sum]
    simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    change (∑ s, L (b s) * b.repr v s) = L v
    calc
      _ = ∑ s, L (b.repr v s • b s) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [map_smul, smul_eq_mul, mul_comm]
      _ = L v := by rw [← map_sum, b.sum_repr]

/-- Each row chart is open in the topology pulled back from projective space. -/
theorem isOpen_rowChart {F : Type*} [Field F] {n k : ℕ} (e : Fin k → Fin n) :
    IsOpen[TopologicalSpace.induced plucker (projectiveZariski F n k)]
      {W : Grassmannian F n k | rowDetForm F e (plucker W).rep ≠ 0} := by
  obtain ⟨p, hp, heval⟩ := exists_linear_polynomial (rowDetForm F e)
  let U : Set (Projectivization F (⋀[F]^k (Fin n → F))) :=
    {v | MvPolynomial.eval (wedgeCoordinates v.rep) p ≠ 0}
  have hU : IsOpen[projectiveZariski F n k] U :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨p, 1, hp, rfl⟩
  have heq : {W : Grassmannian F n k | rowDetForm F e (plucker W).rep ≠ 0} =
      plucker ⁻¹' U := by
    ext W
    exact Iff.of_eq (congrArg (· ≠ 0) (heval (plucker W).rep)).symm
  rw [heq]
  exact @IsOpen.preimage _ _ (TopologicalSpace.induced plucker (projectiveZariski F n k))
    (projectiveZariski F n k) plucker continuous_induced_dom U hU

theorem exists_rowChart {F : Type*} [Field F] {n k : ℕ} (W : Grassmannian F n k) :
    ∃ e : Fin k → Fin n, rowDetForm F e (plucker W).rep ≠ 0 := by
  obtain ⟨A, rfl⟩ := columnSpace_surjective F n k W
  rw [plucker_columnSpace]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F _ (frameWedge_ne_zero A)
  rw [← ha]
  let b := (Pi.basisFun F (Fin n)).exteriorPower k
  have hnonzero : b.equivFun (exteriorPower.ιMulti F k A.val.col) ≠ 0 :=
    (map_ne_zero_iff b.equivFun b.equivFun.injective).mpr (frameWedge_ne_zero A)
  obtain ⟨s, hs⟩ : ∃ s, wedgeCoordinates (exteriorPower.ιMulti F k A.val.col) s ≠ 0 := by
    by_contra! h
    exact hnonzero (funext h)
  let e := Set.powersetCard.ofFinEmbEquiv.symm s
  refine ⟨e, ?_⟩
  change rowDetForm F e ((a : F) • _) ≠ 0
  rw [map_smul, rowDetForm_columns, ← wedgeCoordinates_columns A.val s]
  exact mul_ne_zero a.ne_zero hs

/-- Substitute ratios of linear polynomials and clear a common denominator. -/
theorem exists_homogeneous_pullback {F σ τ : Type*} [Field F]
    (p : MvPolynomial σ F) (D : MvPolynomial τ F) (N : σ → MvPolynomial τ F)
    (hD : D.IsHomogeneous 1) (hN : ∀ i, (N i).IsHomogeneous 1) :
    ∃ q : MvPolynomial τ F, ∃ d : ℕ, q.IsHomogeneous d ∧
      ∀ x : τ → F, MvPolynomial.eval x D ≠ 0 →
        MvPolynomial.eval x q = MvPolynomial.eval x D ^ d *
          MvPolynomial.eval (fun i => MvPolynomial.eval x (N i) / MvPolynomial.eval x D) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      exact ⟨MvPolynomial.C a, 0, MvPolynomial.isHomogeneous_C _ _, fun x hx => by simp⟩
  | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨q₁, d₁, h₁, he₁⟩ := ih₁
      obtain ⟨q₂, d₂, h₂, he₂⟩ := ih₂
      refine ⟨q₁ * D ^ d₂ + q₂ * D ^ d₁, d₁ + d₂, ?_, ?_⟩
      · apply MvPolynomial.IsHomogeneous.add
        · simpa only [one_mul] using h₁.mul (hD.pow d₂)
        · simpa only [one_mul, Nat.add_comm d₂ d₁] using h₂.mul (hD.pow d₁)
      · intro x hx
        rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, he₁ x hx, he₂ x hx, pow_add]
        ring
  | mul_X p i ih =>
      obtain ⟨q, d, hq, he⟩ := ih
      refine ⟨q * N i, d + 1, hq.mul (hN i), ?_⟩
      intro x hx
      rw [map_mul, map_mul, MvPolynomial.eval_X, he x hx, pow_succ]
      field_simp

/-- Clearing denominators identifies the basic open pullback for any parametrized chart. -/
theorem continuous_of_polynomial_ratios {F X ι : Type*} [Field F] [TopologicalSpace X]
    {n k : ℕ} (x : X → ι → F) (A : X → Matrix (Fin n) (Fin k) F)
    (D : MvPolynomial ι F) (N : Fin n × Fin k → MvPolynomial ι F)
    (hD : D.IsHomogeneous 1) (hN : ∀ i, (N i).IsHomogeneous 1)
    (hne : ∀ u, MvPolynomial.eval (x u) D ≠ 0)
    (hA : ∀ u i, A u i.1 i.2 = MvPolynomial.eval (x u) (N i) / MvPolynomial.eval (x u) D)
    (hop : ∀ q d, q.IsHomogeneous d → IsOpen {u | MvPolynomial.eval (x u) q ≠ 0}) :
    Continuous[inferInstance, matrixZariski F n k] A := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨p, rfl⟩
  obtain ⟨q, d, hq, heq⟩ := exists_homogeneous_pullback p D N hD hN
  have hpre :
      A ⁻¹' {B | MvPolynomial.eval (fun i => B i.1 i.2) p ≠ 0} =
        {u | MvPolynomial.eval (x u) q ≠ 0} := by
    ext u
    change MvPolynomial.eval (fun i => A u i.1 i.2) p ≠ 0 ↔
      MvPolynomial.eval (x u) q ≠ 0
    rw [funext (hA u), heq (x u) (hne u), mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (hne u))]
  rw [hpre]
  exact hop q d hq

/-- The projective ratios make a normalized chart section continuous. -/
theorem continuous_of_row_ratios {F : Type*} [Field F] {n k : ℕ} (e : Fin k → Fin n) :
    let U : Set (Grassmannian F n k) := {v | rowDetForm F e (plucker v).rep ≠ 0}
    letI : TopologicalSpace (Grassmannian F n k) :=
      TopologicalSpace.induced plucker (projectiveZariski F n k)
    ∀ s : U → Frames F n k,
      (∀ u : U, ∀ i j, (s u).val i j = rowDetForm F (Function.update e j i) (plucker u.val).rep /
        rowDetForm F e (plucker u.val).rep) →
      Continuous[inferInstance, framesZariski F n k] s := by
  intro U s hs
  let : TopologicalSpace (Grassmannian F n k) :=
    TopologicalSpace.induced plucker (projectiveZariski F n k)
  let : TopologicalSpace (Projectivization F (⋀[F]^k (Fin n → F))) := projectiveZariski F n k
  rw [continuous_induced_rng]
  obtain ⟨D, hD, hDeval⟩ := exists_linear_polynomial (rowDetForm F e)
  have hnum (i : Fin n × Fin k) :=
    exists_linear_polynomial (rowDetForm F (Function.update e i.2 i.1))
  let N := fun i => (hnum i).choose
  let x := fun u : U => wedgeCoordinates (plucker u.val).rep
  apply continuous_of_polynomial_ratios x _ D N hD (fun i => (hnum i).choose_spec.1)
  · intro u
    exact fun h => u.property ((hDeval _).symm.trans h)
  · intro u i
    exact (hs u i.1 i.2).trans
      (congrArg₂ (· / ·) ((hnum i).choose_spec.2 _).symm (hDeval _).symm)
  · intro q d hq
    let V : Set (Projectivization F (⋀[F]^k (Fin n → F))) :=
      {v | MvPolynomial.eval (wedgeCoordinates v.rep) q ≠ 0}
    have hV : IsOpen V := TopologicalSpace.isOpen_generateFrom_of_mem ⟨q, d, hq, rfl⟩
    let π : U → Projectivization F (⋀[F]^k (Fin n → F)) := plucker ∘ Subtype.val
    have hc : Continuous π :=
      (@continuous_induced_dom _ _ plucker (projectiveZariski F n k)).comp
        (continuous_subtype_val : Continuous (Subtype.val : U → Grassmannian F n k))
    change IsOpen (π ⁻¹' V)
    exact IsOpen.preimage hc hV

/-- The projective nonvanishing charts carry continuous sections of the frame map. -/
theorem continuous_row_sections {F : Type*} [Field F] {n k : ℕ} :
    letI : TopologicalSpace (Grassmannian F n k) :=
      TopologicalSpace.induced plucker (projectiveZariski F n k)
    letI : TopologicalSpace (Frames F n k) := framesZariski F n k
    ∀ W : Grassmannian F n k, ∃ U : Set (Grassmannian F n k), W ∈ U ∧ IsOpen U ∧
      ∃ s : U → Frames F n k, Continuous s ∧ ∀ u : U, columnSpace (s u) = u.val := by
  classical
  intro W
  obtain ⟨e, he⟩ := exists_rowChart W
  let U : Set (Grassmannian F n k) := {v | rowDetForm F e (plucker v).rep ≠ 0}
  have hframe (u : U) := exists_normalized_frame u.val e u.property
  let s : U → Frames F n k := fun u => (hframe u).choose
  have hs (u : U) := (hframe u).choose_spec
  exact ⟨U, he, isOpen_rowChart e, s, continuous_of_row_ratios e s (fun u => (hs u).2),
    fun u => (hs u).1⟩

theorem charts_main {F : Type*} [Field F] (n k : ℕ) :
    TopologicalSpace.coinduced columnSpace (framesZariski F n k) =
      TopologicalSpace.induced plucker (projectiveZariski F n k) := by
  exact @coinduced_eq_of_local_sections _ _ (framesZariski F n k)
    (TopologicalSpace.induced plucker (projectiveZariski F n k)) _
    continuous_columnSpace continuous_row_sections

end OMA.S_mo_368169

theorem OMA.solution : type_of% @OMA.S_mo_368169.main := by
  intro F _ _ _ n k _ _
  exact OMA.S_mo_368169.charts_main n k
