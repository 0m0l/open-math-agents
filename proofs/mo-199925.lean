import OMAStatements.S_mo_199925

open Matrix OMA.S_mo_199925

noncomputable section

private def selected {R : Type*} {r n : ℕ}
    (G : Matrix (Fin n) (Generators r n) R) (I : Rows r n) : Matrix (Fin n) (Fin r) R :=
  G.submatrix id (fun j => (I, j))

private def cramerBlock {R : Type*} [CommRing R] {r n : ℕ}
    (X : Matrix (Fin n) (Fin r) R) (t : R) (I : Rows r n) : Matrix (Fin n) (Fin r) R :=
  X * (t • (X.submatrix I id).adjugate)

private theorem block_minor {K : Type*} [Field K] {r n : ℕ} (I : Rows r n) :
    (selected (generators K r n) I).map (PluckerRing K r n).val =
      cramerBlock (genericMatrix K r n) (MvPolynomial.X none) I := by
  apply Matrix.ext
  intro a j
  let X := genericMatrix K r n
  let T := X.submatrix I id
  have hrow : T.updateRow j (X a) = X.submatrix (Function.update I j a) id := by
    ext i k
    by_cases hi : i = j
    · subst i
      simp [T]
    · simp [T, Matrix.updateRow_ne hi, Function.update_of_ne hi]
  change MvPolynomial.X none * (X.submatrix (Function.update I j a) id).det = _
  rw [← hrow, ← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  simp [cramerBlock, X, T, Matrix.mul_apply, Matrix.vecMul, dotProduct, Finset.mul_sum,
    mul_left_comm]

private theorem block_rows {R : Type*} [CommRing R] {r n : ℕ}
    (X : Matrix (Fin n) (Fin r) R) (t : R) (I : Rows r n) :
    (cramerBlock X t I).submatrix I id = (t * (X.submatrix I id).det) • 1 := by
  unfold cramerBlock
  rw [Matrix.submatrix_mul _ _ I id id Function.bijective_id]
  change X.submatrix I id * (t • (X.submatrix I id).adjugate) = _
  rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]

private theorem block_product {R : Type*} [CommRing R] {r n : ℕ}
    (X : Matrix (Fin n) (Fin r) R) (t : R) (I J : Rows r n) :
    cramerBlock X t I * (cramerBlock X t J).submatrix I id =
      (t * (X.submatrix I id).det) • cramerBlock X t J := by
  unfold cramerBlock
  rw [Matrix.submatrix_mul _ _ I id id Function.bijective_id]
  change (X * (t • (X.submatrix I id).adjugate)) *
    (X.submatrix I id * (t • (X.submatrix J id).adjugate)) = _
  rw [← Matrix.mul_assoc, Matrix.mul_assoc X]
  simp only [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, Matrix.mul_one, Matrix.mul_smul]
  rw [mul_comm t]

private theorem block_det {R : Type*} [CommRing R] {r n : ℕ}
    (X : Matrix (Fin n) (Fin r) R) (t : R) (I J : Rows r n) :
    (t * (X.submatrix I id).det) * ((cramerBlock X t I).submatrix J id).det =
      (t * (X.submatrix J id).det) * ((cramerBlock X t I).submatrix I id).det := by
  unfold cramerBlock
  rw [Matrix.submatrix_mul _ _ J id id Function.bijective_id,
    Matrix.submatrix_mul _ _ I id id Function.bijective_id]
  change (t * (X.submatrix I id).det) *
    (X.submatrix J id * (t • (X.submatrix I id).adjugate)).det =
      (t * (X.submatrix J id).det) *
        (X.submatrix I id * (t • (X.submatrix I id).adjugate)).det
  rw [Matrix.det_mul, Matrix.det_mul]
  ring

private theorem selected_rows {K : Type*} [Field K] {r n : ℕ} (I : Rows r n) :
    (selected (generators K r n) I).submatrix I id = p K I • 1 := by
  apply Matrix.ext
  intro i j
  have h := congrArg (fun M : Matrix (Fin r) (Fin r) (MvPolynomial (Variables r n) K) => M i j)
    (block_rows (genericMatrix K r n) (MvPolynomial.X none) I)
  rw [← block_minor] at h
  apply Subtype.ext
  by_cases hij : i = j <;> simpa [Matrix.one_apply, hij, p, genericMinor, genericMatrix] using h

private theorem selected_product {K : Type*} [Field K] {r n : ℕ} (I : Rows r n) :
    selected (generators K r n) I * (generators K r n).submatrix I id =
      p K I • generators K r n := by
  apply Matrix.ext
  intro a g
  obtain ⟨J, j⟩ := g
  have h := congrArg (fun M : Matrix (Fin n) (Fin r) (MvPolynomial (Variables r n) K) => M a j)
    (block_product (genericMatrix K r n) (MvPolynomial.X none) I J)
  rw [← block_minor, ← block_minor] at h
  apply Subtype.ext
  simpa [Matrix.mul_apply, Matrix.map_apply, selected, p, genericMinor, genericMatrix] using h

private theorem selected_det {K : Type*} [Field K] {r n : ℕ} (I J : Rows r n) :
    p K I * ((selected (generators K r n) I).submatrix J id).det =
      p K J * ((selected (generators K r n) I).submatrix I id).det := by
  apply Subtype.ext
  have h := block_det (genericMatrix K r n) (MvPolynomial.X none) I J
  rw [← block_minor] at h
  change (PluckerRing K r n).val (p K I * _) = (PluckerRing K r n).val (p K J * _)
  simpa only [map_mul, AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.submatrix_map,
    Subalgebra.val_apply, p, genericMinor] using h

private theorem relations_apply {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    {r n : ℕ} (f : PluckerRing K r n →ₐ[K] B) (I : Rows r n) (g : Generators r n) :
    ((relations K r n).map f).col (I, g) =
      f (p K I) • Pi.single g 1 -
        ∑ j : Fin r, ((generators K r n).map f) (I j) g • Pi.single (I, j) 1 := by
  ext h
  simp only [Matrix.col_apply, Matrix.map_apply, relations, Matrix.of_apply, map_sub, map_mul,
    map_sum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  congr 1
  · simp [Pi.single_apply]
  · apply Finset.sum_congr rfl
    intro j _
    simp [Pi.single_apply]

private theorem normalized_evaluation {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    {r n : ℕ} (I : Rows r n) (A : Matrix (Fin n) (Fin r) B)
    (hI : A.submatrix I id = 1) :
    ∃! f : PluckerRing K r n →ₐ[K] B,
      (∀ J : Rows r n, f (p K J) = (A.submatrix J id).det) ∧
      selected ((generators K r n).map f) I = A := by
  let e : MvPolynomial (Variables r n) K →ₐ[K] B :=
    MvPolynomial.aeval (Option.elim · 1 (fun a => A a.1 a.2))
  let f := e.comp (PluckerRing K r n).val
  have heval (J : Rows r n) : f (p K J) = (A.submatrix J id).det := by
    change e (genericMinor K J) = _
    rw [genericMinor, map_mul, AlgHom.map_det]
    simp only [e, MvPolynomial.aeval_X, Option.elim_none, one_mul]
    congr 1
    ext i j
    simp [genericMatrix, MvPolynomial.aeval_X]
  refine ⟨f, ⟨heval, ?_⟩, ?_⟩
  · apply Matrix.ext
    intro a j
    change f (p K (Function.update I j a)) = A a j
    rw [heval]
    have hrow : A.submatrix (Function.update I j a) id =
        (A.submatrix I id).updateRow j (A a) := by
      apply Matrix.ext
      intro i k
      by_cases hi : i = j
      · subst i
        simp
      · simp [Matrix.updateRow_ne hi, Function.update_of_ne hi]
    rw [hrow, hI, ← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]
    rfl
  intro g hg
  apply AlgHom.adjoin_ext
  rintro _ ⟨J, rfl⟩
  exact (hg.1 J).trans (heval J).symm

private theorem mul_relation_column {R : Type*} [CommRing R] {r n : ℕ}
    (G : Matrix (Fin n) (Generators r n) R) (I : Rows r n) (g : Generators r n) (s : R) :
    G.mulVecLin (s • Pi.single g 1 - ∑ j : Fin r, G (I j) g • Pi.single (I, j) 1) =
      s • G.col g - (selected G I * G.submatrix I id).col g := by
  rw [map_sub, map_smul, map_sum]
  simp only [map_smul, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  congr 1
  funext a
  simp [Matrix.mul_apply, selected, smul_eq_mul, mul_comm]

private theorem global_complex (K : Type*) [Field K] (r n : ℕ) :
    generators K r n * relations K r n = 0 := by
  apply Matrix.ext
  intro a c
  obtain ⟨I, g⟩ := c
  have hD := relations_apply (AlgHom.id K (PluckerRing K r n)) I g
  change (relations K r n).col (I, g) = p K I • Pi.single g 1 -
    ∑ j : Fin r, generators K r n (I j) g • Pi.single (I, j) 1 at hD
  have h := mul_relation_column (generators K r n) I g (p K I)
  rw [← hD, selected_product] at h
  simpa [Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using
    congrFun h a

private theorem range_selected {R : Type*} [CommRing R] {r n : ℕ}
    (G : Matrix (Fin n) (Generators r n) R) (I : Rows r n)
    (hG : selected G I * G.submatrix I id = G) :
    LinearMap.range G.mulVecLin = LinearMap.range (selected G I).mulVecLin := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(G.submatrix I id) *ᵥ x, ?_⟩
    change selected G I *ᵥ ((G.submatrix I id) *ᵥ x) = G *ᵥ x
    rw [Matrix.mulVec_mulVec, hG]
  · rintro ⟨x, rfl⟩
    refine ⟨∑ j : Fin r, x j • Pi.single (I, j) 1, ?_⟩
    rw [map_sum]
    simp only [map_smul, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    funext a
    simp [Matrix.mulVec, dotProduct, selected, smul_eq_mul, mul_comm]

private theorem kernel_relations {R : Type*} [CommRing R] {r n : ℕ}
    (G : Matrix (Fin n) (Generators r n) R)
    (D : Matrix (Generators r n) (Rows r n × Generators r n) R) (I : Rows r n)
    (hGD : G * D = 0)
    (hD : ∀ g : Generators r n, D.col (I, g) = Pi.single g 1 -
      ∑ j : Fin r, G (I j) g • Pi.single (I, j) 1) :
    LinearMap.ker G.mulVecLin = LinearMap.range D.mulVecLin := by
  ext x
  constructor
  · intro hx
    change G *ᵥ x = 0 at hx
    refine ⟨∑ g : Generators r n, x g • Pi.single (I, g) 1, ?_⟩
    rw [map_sum]
    simp only [map_smul, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, hD, smul_sub,
      Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    have hfirst : ∑ g : Generators r n, x g • (Pi.single g 1 : Generators r n → R) = x := by
      funext g
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hfirst]
    have hsecond : (∑ g : Generators r n, ∑ j : Fin r,
        (x g * G (I j) g) • (Pi.single (I, j) 1 : Generators r n → R)) = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      rw [← Finset.sum_smul]
      have hj : ∑ g : Generators r n, x g * G (I j) g = 0 := by
        simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hx (I j)
      rw [hj, zero_smul]
    rw [hsecond, sub_zero]
  · rintro ⟨y, rfl⟩
    change G *ᵥ (D *ᵥ y) = 0
    rw [Matrix.mulVec_mulVec, hGD, Matrix.zero_mulVec]

theorem OMA.solution : type_of% @OMA.S_mo_199925.main := by
  intro K _ r n _
  refine ⟨global_complex K r n, ?_⟩
  intro B _ _ I
  refine ⟨normalized_evaluation I, ?_⟩
  intro f hp
  let G := (generators K r n).map f
  let D := (relations K r n).map f
  let A := selected G I
  have hGD : G * D = 0 := by
    change (generators K r n).map f.toRingHom * (relations K r n).map f.toRingHom = 0
    rw [← Matrix.map_mul (f := f.toRingHom), global_complex, Matrix.map_zero _ (map_zero _)]
  have hrows : A.submatrix I id = 1 := by
    apply Matrix.ext
    intro i j
    have h := congrArg (fun M : Matrix (Fin r) (Fin r) (PluckerRing K r n) => f (M i j))
      (selected_rows (K := K) I)
    by_cases hij : i = j <;> simpa [A, G, selected, Matrix.one_apply, hij, hp] using h
  have hmul : selected G I * G.submatrix I id = G := by
    have h := congrArg (fun M : Matrix (Fin n) (Generators r n) (PluckerRing K r n) =>
      M.map f.toRingHom) (selected_product (K := K) I)
    rw [Matrix.map_mul (f := f.toRingHom)] at h
    apply Matrix.ext
    intro a g
    have h' := congrArg (fun M : Matrix (Fin n) (Generators r n) B => M a g) h
    simpa [G, selected, Matrix.submatrix_map, hp] using h'
  refine ⟨hrows, ?_, kernel_relations G D I hGD ?_, range_selected G I hmul⟩
  · intro J
    have h := congrArg f (selected_det (K := K) I J)
    simp only [map_mul, AlgHom.map_det, AlgHom.mapMatrix_apply, hp, one_mul] at h
    change (A.submatrix J id).det = f (p K J) * (A.submatrix I id).det at h
    change (A.submatrix J id).det = f (p K J)
    simpa [hrows] using h
  · intro g
    simpa [G, D, hp] using relations_apply f I g

end
