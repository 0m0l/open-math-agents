import OMAStatements.S_mo_116563
namespace MO116563
abbrev U0 := ENNReal
abbrev M0 (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
section
open scoped Matrix BigOperators ENNReal NNReal
open MeasureTheory Filter Topology Set
def A6 {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) : ℝ := ∑ i, ∑ j, (A i j) ^ 2
noncomputable def A3 {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) : ℝ := Real.sqrt (A6 A)
lemma L4 {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) : 0 <= A6 A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma I8 {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) : 0 <= A3 A := Real.sqrt_nonneg _
lemma V5 {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) : (A3 A) ^ 2 = A6 A := Real.sq_sqrt (L4 A)
lemma N1 {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ} {r : ℝ} (hr : 0 <= r) :
  A3 A <= r ↔ A6 A <= r ^ 2 := by
 rw [A3, Real.sqrt_le_left hr]
lemma E4 {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
  A6 A = (A * Aᵀ).trace := by
 simp only [A6, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
lemma N2 {n k : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin k) ℝ) :
  A6 (c • A) = c ^ 2 * A6 A := by
 simp only [A6, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
lemma T6 {n k : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin k) ℝ) :
  A3 (c • A) = |c| * A3 A := by
 rw [A3, A3, N2, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
lemma Q7 {n k l : ℕ} {U : M0 n}
  {A : Matrix (Fin n) (Fin k) ℝ} {B : Matrix (Fin n) (Fin l) ℝ}
  (h : A * Aᵀ = B * Bᵀ) :
  A6 (U * A) = A6 (U * B) := by
 rw [E4, E4, Matrix.transpose_mul, Matrix.transpose_mul]
 have h1 : U * A * (Aᵀ * Uᵀ) = U * (A * Aᵀ) * Uᵀ := by simp only [Matrix.mul_assoc]
 have h2 : U * B * (Bᵀ * Uᵀ) = U * (B * Bᵀ) * Uᵀ := by simp only [Matrix.mul_assoc]
 rw [h1, h2, h]
lemma R3 {n k l : ℕ} {U : M0 n}
  {A : Matrix (Fin n) (Fin k) ℝ} {B : Matrix (Fin n) (Fin l) ℝ}
  (h : A * Aᵀ = B * Bᵀ) :
  A3 (U * A) = A3 (U * B) := by
 rw [A3, A3, Q7 h]
lemma K6 {n m k : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin m) (Fin k) ℝ) :
  A3 (A * B) <= A3 A * A3 B := by
 rw [A3, A3, A3, <- Real.sqrt_mul (L4 A)];apply Real.sqrt_le_sqrt;unfold A6
 calc
  ∑ i, ∑ j, ((A * B) i j) ^ 2
   = ∑ i, ∑ j, (∑ l, A i l * B l j) ^ 2 := by simp [Matrix.mul_apply]
  _ <= ∑ i, ∑ j, (∑ l, (A i l) ^ 2) * (∑ l, (B l j) ^ 2) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => A i l) (fun l => B l j)
  _ = (∑ i, ∑ l, (A i l) ^ 2) * (∑ j, ∑ l, (B l j) ^ 2) := by simp_rw [<- Finset.mul_sum, <- Finset.sum_mul]
  _ = (∑ i, ∑ l, (A i l) ^ 2) * (∑ l, ∑ j, (B l j) ^ 2) := by congr 1;exact Finset.sum_comm
lemma I9 {n k : ℕ} (A B : Matrix (Fin n) (Fin k) ℝ) :
  A3 (A + B) <= A3 A + A3 B := by
 have h1 : 0 <= A3 A + A3 B := add_nonneg (I8 A) (I8 B);rw [N1 h1]
 have a5 : (∑ i : Fin n, ∑ j : Fin k, A i j * B i j) <= A3 A * A3 B := by
  have a2 : (∑ p : Fin n × Fin k, A p.1 p.2 * B p.1 p.2) ^ 2 <= (∑ p : Fin n × Fin k, (A p.1 p.2) ^ 2) * (∑ p : Fin n × Fin k, (B p.1 p.2) ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin k)) (fun p : Fin n × Fin k => A p.1 p.2) (fun p : Fin n × Fin k => B p.1 p.2)
  have a0 : (∑ p : Fin n × Fin k, (A p.1 p.2) ^ 2) = A6 A := by rw [Fintype.sum_prod_type]; rfl
  have a1 : (∑ p : Fin n × Fin k, (B p.1 p.2) ^ 2) = A6 B := by rw [Fintype.sum_prod_type]; rfl
  have a3 : (∑ p : Fin n × Fin k, A p.1 p.2 * B p.1 p.2) = ∑ i : Fin n, ∑ j : Fin k, A i j * B i j := Fintype.sum_prod_type _;rw [a3, a0, a1] at a2
  calc
   ∑ i : Fin n, ∑ j : Fin k, A i j * B i j
    <= |∑ i : Fin n, ∑ j : Fin k, A i j * B i j| := le_abs_self _
   _ = Real.sqrt ((∑ i : Fin n, ∑ j : Fin k, A i j * B i j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
   _ <= Real.sqrt (A6 A * A6 B) := Real.sqrt_le_sqrt a2
   _ = A3 A * A3 B := by rw [Real.sqrt_mul (L4 A), A3, A3]
 have a4 : A6 (A + B) = A6 A + 2 * (∑ i : Fin n, ∑ j : Fin k, A i j * B i j) + A6 B := by
  simp only [A6, Matrix.add_apply, add_sq, Finset.sum_add_distrib]
  have h2 : ∑ i : Fin n, ∑ j : Fin k, 2 * A i j * B i j = 2 * ∑ i : Fin n, ∑ j : Fin k, A i j * B i j := by simp_rw [mul_assoc, <- Finset.mul_sum]
  linarith
 rw [a4, add_sq, V5, V5];linarith
lemma F0 {n k : ℕ} : Continuous (A6 (n := n) (k := k)) := by unfold A6;fun_prop
lemma E1 {n k : ℕ} : Continuous (A3 (n := n) (k := k)) := F0.sqrt
lemma J5 {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) (j : Fin k) :
  |A i j| <= A3 A := by
 rw [<- Real.sqrt_sq_eq_abs, A3];apply Real.sqrt_le_sqrt;unfold A6;have hj : (A i j) ^ 2 <= ∑ j' : Fin k, (A i j') ^ 2 := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j);exact hj.trans (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
abbrev SLR (n : ℕ) := Matrix.SpecialLinearGroup (Fin n) ℝ
abbrev SLZ (n : ℕ) := Matrix.SpecialLinearGroup (Fin n) ℤ
def A1 {n : ℕ} : SLZ n →* SLR n := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)
lemma U3 {n : ℕ} : Function.Injective (A1 (n := n)) := by
 intro A B h;ext i j
 have a0 : ((A.1 i j : ℤ) : ℝ) = ((B.1 i j : ℤ) : ℝ) := by have := congrArg (fun M : SLR n => M.1 i j) h;simpa [A1] using this
 exact Int.cast_injective a0
def D1 {n : ℕ} (R : ℝ) : Set (SLR n) :=
 {X : SLR n | A3 X.1 <= R}
noncomputable def I7 {n : ℕ} (H : SLR n) (R : ℝ) : ℕ :=
 {U : SLZ n | A3 ((A1 U).1 * H.1) <= R}.ncard
lemma K7 {n k : ℕ} (R : ℝ) :
  IsCompact {A : Matrix (Fin n) (Fin k) ℝ | A3 A <= R} := by
 have a0 : IsClosed {A : Matrix (Fin n) (Fin k) ℝ | A3 A <= R} := isClosed_le E1 continuous_const
 have a2 : {A : Matrix (Fin n) (Fin k) ℝ | A3 A <= R} ⊆
   Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-|R|) |R| := by
  intro A hA i _ j _
  have a3 : |A i j| <= |R| := (J5 A i j).trans (hA.trans (le_abs_self R))
  exact abs_le.mp a3
 have a1 : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin k => Set.Icc (-|R|) |R|) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
 exact a1.of_isClosed_subset a0 a2
lemma E0 {n : ℕ} (R : ℝ) : IsCompact (D1 (n := n) R) := by
 have a0 : IsClosed {A : M0 n | A.det = 1} := isClosed_eq continuous_id.matrix_det continuous_const
 have a1 : IsCompact ({A : M0 n | A3 A <= R} ∩
    {A : M0 n | A.det = 1}) :=
   (K7 R).inter_right a0
 have a2 : Topology.IsInducing (fun X : SLR n => X.1) := ⟨rfl⟩;rw [a2.isCompact_iff]
 convert a1 using 1
 ext A;simp only [Set.mem_image, D1, Set.mem_inter_iff];change (∃ X : SLR n, A3 X.1 <= R /\ X.1 = A) ↔ A3 A <= R /\ A.det = 1;constructor
 · rintro ⟨X, hX, rfl⟩;exact ⟨hX, X.2⟩
 · rintro ⟨hR, hdet⟩;exact ⟨⟨A, hdet⟩, hR, rfl⟩
lemma P2 {n : ℕ} (H : SLR n) (R : ℝ) :
  {U : SLZ n | A3 ((A1 U).1 * H.1) <= R}.Finite := by
 let M : ℝ := R * A3 H⁻¹.1
 have a3 : {U : SLZ n | A3 ((A1 U).1 * H.1) <= R} ⊆
   {U : SLZ n | ∀ i j, |(U.1 i j : ℤ)| <= Int.ceil (max M 0)} := by
  intro U hU i j
  have a1 : A3 (A1 U).1 <= M := by
   have a4 : (A1 U).1 = ((A1 U).1 * H.1) * H⁻¹.1 := by rw [Matrix.mul_assoc, <- Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
   rw [a4];exact (K6 _ _).trans (mul_le_mul_of_nonneg_right hU (I8 _))
  have a5 : |((U.1 i j : ℤ) : ℝ)| <= max M 0 := by have := J5 (A1 U).1 i j;simpa [A1] using this.trans (a1.trans (le_max_left M 0))
  have a2 : ((|(U.1 i j : ℤ)| : ℤ) : ℝ) <= (Int.ceil (max M 0) : ℝ) := by rw [Int.cast_abs];exact a5.trans (Int.le_ceil _)
  exact_mod_cast a2
 have a0 : {A : Matrix (Fin n) (Fin n) ℤ |
   ∀ i j, |A i j| <= Int.ceil (max M 0)}.Finite := by
  let B := Int.ceil (max M 0);have a6 : (Set.Icc (-B) B).Finite := Set.finite_Icc (-B) B;have a7 : (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n => Set.Icc (-B) B).Finite := Set.Finite.pi fun _ => Set.Finite.pi fun _ => a6
  refine a7.subset ?_
  intro A hA i _ j _;exact abs_le.mp (hA i j)
 refine (a0.preimage (Subtype.val_injective.injOn)).subset ?_
 intro U hU;exact a3 hU
noncomputable instance instMeasurableSpaceMatrix {m n : ℕ} :
  MeasurableSpace (Matrix (Fin m) (Fin n) ℝ) :=
 borel (Matrix (Fin m) (Fin n) ℝ)
instance instBorelSpaceMatrix {m n : ℕ} :
  BorelSpace (Matrix (Fin m) (Fin n) ℝ) :=
 ⟨rfl⟩
noncomputable instance instMeasurableSpaceSLR {n : ℕ} :
  MeasurableSpace (SLR n) :=
 borel (SLR n)
instance instBorelSpaceSLR {n : ℕ} :
  BorelSpace (SLR n) :=
 ⟨rfl⟩
def B5 (m n : ℕ) : (Fin m × Fin n -> ℝ) ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ where
 toFun f := Matrix.of fun i j => f (i, j)
 invFun M p := M p.1 p.2
 left_inv _ := rfl
 right_inv _ := rfl
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
lemma C7 (m n : ℕ) :
  Continuous (B5 m n) :=
 (B5 m n).toLinearMap.continuous_of_finiteDimensional
lemma H3 (m n : ℕ) :
  Continuous (B5 m n).symm :=
 (B5 m n).symm.toLinearMap.continuous_of_finiteDimensional
noncomputable def A7 (m n : ℕ) : Measure (Matrix (Fin m) (Fin n) ℝ) := (volume : Measure (Fin m × Fin n -> ℝ)).map (B5 m n)
lemma G2 (m n : ℕ) :
  MeasurePreserving (B5 m n) volume (A7 m n) :=
 ⟨(C7 m n).measurable, rfl⟩
instance instIsAddHaarMeasureMatVolume (m n : ℕ) : (A7 m n).IsAddHaarMeasure := by
 let e : (Fin m × Fin n -> ℝ) ≃ₜ+ Matrix (Fin m) (Fin n) ℝ :=
  { toEquiv := (B5 m n).toEquiv
    map_add' := (B5 m n).map_add
    continuous_toFun := C7 m n
    continuous_invFun := H3 m n }
 exact e.isAddHaarMeasure_map volume
def C8 (n : ℕ) : Set (M0 n) :=
 {M | 0 < M.det /\ M.det <= 1}
lemma D6 (n : ℕ) : MeasurableSet (C8 n) := by have hcont : Continuous (Matrix.det : M0 n -> ℝ) := continuous_id.matrix_det;exact (measurableSet_lt measurable_const hcont.measurable).inter (measurableSet_le hcont.measurable measurable_const)
noncomputable def B8 {n : ℕ} (M : M0 n) : SLR n := by
 classical
 by_cases h : 0 < n /\ 0 < M.det
 · refine ⟨(M.det ^ (-(1 : ℝ) / n)) • M, ?_⟩
   rw [Matrix.det_smul, Fintype.card_fin];have a0 : 0 < M.det := h.2;have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.1);rw [<- Real.rpow_natCast, <- Real.rpow_mul a0.le]
   have a1 : -(1 : ℝ) / (n : ℝ) * (n : ℝ) = -1 := by field_simp [hn]
   rw [a1, Real.rpow_neg_one, inv_mul_cancel₀ a0.ne']
 · exact 1
lemma C4 {n : ℕ} (hn : 0 < n) {M : M0 n} (hM : 0 < M.det) : (B8 M).1 = (M.det ^ (-(1 : ℝ) / n)) • M := by simp [B8, hn, hM]
lemma C9 {n : ℕ} : Measurable (B8 (n := n)) := by
 classical
 have a0 : Measurable (Matrix.det : M0 n -> ℝ) := continuous_id.matrix_det.measurable
 have a2 : MeasurableSet {M : M0 n | 0 < n /\ 0 < M.det} := (MeasurableSet.const (0 < n)).inter (measurableSet_lt measurable_const a0)
 have h1 : Measurable (fun M : M0 n => (M.det ^ (-(1 : ℝ) / n)) • M) := (a0.pow_const _).smul measurable_id
 have a3 : Measurable (fun M : M0 n => (B8 M).1) := by
  have a5 : Measurable (Set.piecewise {M : M0 n | 0 < n /\ 0 < M.det} (fun M => (M.det ^ (-(1 : ℝ) / n)) • M) (fun _ => (1 : M0 n))) := h1.piecewise a2 measurable_const
  have a6 : (fun M : M0 n => (B8 M).1) = Set.piecewise {M : M0 n | 0 < n /\ 0 < M.det} (fun M => (M.det ^ (-(1 : ℝ) / n)) • M) (fun _ => (1 : M0 n)) := by
   ext M i j
   by_cases h : 0 < n /\ 0 < M.det <;> simp [Set.piecewise, B8, h]
  rw [a6];exact a5
 have a4 : Topology.IsInducing (fun X : SLR n => X.1) := ⟨rfl⟩
 have a1 : instMeasurableSpaceSLR = MeasurableSpace.comap (fun X : SLR n => X.1) instMeasurableSpaceMatrix := by rw [instMeasurableSpaceSLR, instMeasurableSpaceMatrix, a4.eq_induced, borel_comap]
 rw [measurable_iff_comap_le, a1, MeasurableSpace.comap_comp];exact measurable_iff_comap_le.mp a3
noncomputable def A0 (n : ℕ) : Measure (SLR n) := (n : U0) • ((A7 n n).restrict (C8 n)).map B8
lemma G4 {n : ℕ} {E : Set (SLR n)} (hE : MeasurableSet E) :
  A0 n E = (n : U0) * (A7 n n) (B8 ⁻¹' E ∩ C8 n) := by
 rw [A0, Measure.smul_apply, smul_eq_mul, Measure.map_apply C9 hE, Measure.restrict_apply (C9 hE)]
lemma H9 {n : ℕ} (hn : 0 < n) {E : Set (SLR n)} :
   B8 ⁻¹' E ∩ C8 n =
     {M : M0 n |
       ∃ t ∈ Set.Ioc (0 : ℝ) 1, ∃ X ∈ E, M = t • X.1} := by
 ext M
 change (B8 M ∈ E /\ 0 < M.det /\ M.det <= 1) ↔
     ∃ t ∈ Set.Ioc (0 : ℝ) 1, ∃ X ∈ E, M = t • X.1
 constructor
 · rintro ⟨hproj, a0, a3⟩
   refine ⟨M.det ^ ((1 : ℝ) / n), ?_, B8 M, hproj, ?_⟩
   · constructor
     · exact Real.rpow_pos_of_pos a0 _
     · exact Real.rpow_le_one a0.le a3 (by positivity)
   · rw [C4 hn a0, smul_smul, <- Real.rpow_add a0]
     have : (1 : ℝ) / (n : ℝ) + -(1 : ℝ) / (n : ℝ) = 0 := by ring
     rw [this, Real.rpow_zero, one_smul]
 · rintro ⟨t, ⟨ht0, ht1⟩, X, hX, rfl⟩
   have a1 : (t • X.1).det = t ^ n := by rw [Matrix.det_smul, Fintype.card_fin, X.2, mul_one]
   have a0 : 0 < (t • X.1).det := by rw [a1]; positivity
   have a3 : (t • X.1).det <= 1 := by rw [a1]; exact pow_le_one₀ ht0.le ht1
   refine ⟨?_, a0, a3⟩
   have a2 : B8 (t • X.1) = X := by
     ext i j;rw [C4 hn a0, a1];have a5 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn);rw [<- Real.rpow_natCast, <- Real.rpow_mul ht0.le]
     have a4 : (n : ℝ) * (-(1 : ℝ) / (n : ℝ)) = -1 := by field_simp [a5]
     rw [a4, Real.rpow_neg_one, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, <- mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul]
   rw [a2];exact hX
private lemma S9 {n : ℕ} (g : SLR n) :
  LinearMap.det (LinearMap.mulLeft ℝ g.1 : M0 n →ₗ[ℝ] M0 n) = 1 := by
 let e := B5 n n;let F : (Fin n × Fin n -> ℝ) →ₗ[ℝ] (Fin n × Fin n -> ℝ) := (e.symm.toLinearMap.comp (LinearMap.mulLeft ℝ g.1)).comp e.toLinearMap
 have a0 : LinearMap.det (LinearMap.mulLeft ℝ g.1 : M0 n →ₗ[ℝ] M0 n) = LinearMap.det F := by have h := LinearMap.det_conj (LinearMap.mulLeft ℝ g.1) e.symm;exact h.symm
 rw [a0, <- LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n × Fin n))]
 have a1 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin n × Fin n)) (Pi.basisFun ℝ (Fin n × Fin n)) F = Matrix.kroneckerMap (· * ·) g.1 (1 : M0 n) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  change (g.1 * Matrix.of (fun i' j' => (Pi.single (M := fun _ : Fin n × Fin n => ℝ) (k, l) 1) (i', j'))) i j = g.1 i k * (1 : M0 n) j l
  simp only [Matrix.mul_apply, Matrix.of_apply, Pi.single_apply, Prod.mk.injEq, Matrix.one_apply]
  by_cases hjl : j = l
  · subst hjl;simp [Finset.sum_ite_eq']
  · simp [hjl]
 rw [a1, Matrix.det_kronecker, Matrix.det_one, g.2, one_pow, mul_one]
private lemma S3 {n : ℕ} (g : SLR n) :
  LinearMap.det (LinearMap.mulRight ℝ g.1 : M0 n →ₗ[ℝ] M0 n) = 1 := by
 let e := B5 n n;let F : (Fin n × Fin n -> ℝ) →ₗ[ℝ] (Fin n × Fin n -> ℝ) := (e.symm.toLinearMap.comp (LinearMap.mulRight ℝ g.1)).comp e.toLinearMap
 have a0 : LinearMap.det (LinearMap.mulRight ℝ g.1 : M0 n →ₗ[ℝ] M0 n) = LinearMap.det F := by have h := LinearMap.det_conj (LinearMap.mulRight ℝ g.1) e.symm;exact h.symm
 rw [a0, <- LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n × Fin n))]
 have a1 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin n × Fin n)) (Pi.basisFun ℝ (Fin n × Fin n)) F = Matrix.kroneckerMap (· * ·) (1 : M0 n) g.1ᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  change (Matrix.of (fun i' j' => (Pi.single (M := fun _ : Fin n × Fin n => ℝ) (k, l) 1) (i', j')) * g.1) i j = (1 : M0 n) i k * g.1ᵀ j l
  simp only [Matrix.mul_apply, Matrix.of_apply, Pi.single_apply, Prod.mk.injEq, Matrix.one_apply, Matrix.transpose_apply]
  by_cases hik : i = k
  · subst hik;simp [Finset.sum_ite_eq']
  · simp [hik]
 rw [a1, Matrix.det_kronecker, Matrix.det_one, Matrix.det_transpose, g.2, one_pow, mul_one]
private lemma F9 {n : ℕ} (L : M0 n →ₗ[ℝ] M0 n) (hdet : |LinearMap.det L| = 1) :
  MeasurePreserving L (A7 n n) (A7 n n) := by
 let e := B5 n n;let F : (Fin n × Fin n -> ℝ) →ₗ[ℝ] (Fin n × Fin n -> ℝ) := (e.symm.toLinearMap.comp L).comp e.toLinearMap;have a0 : LinearMap.det F = LinearMap.det L := LinearMap.det_conj L e.symm
 have a3 : LinearMap.det F ≠ 0 := by rw [a0];intro h0;rw [h0, abs_zero] at hdet;norm_num at hdet
 have a1 : MeasurePreserving F volume volume := by
  have h1 := MeasureTheory.Measure.addHaar_preimage_linearMap (μ := (volume : Measure (Fin n × Fin n -> ℝ))) (f := F) a3
  refine ⟨F.continuous_of_finiteDimensional.measurable, ?_⟩
  ext s hs;rw [Measure.map_apply F.continuous_of_finiteDimensional.measurable hs, h1 s, a0, abs_inv, hdet];simp
 have a2 : (L : M0 n -> M0 n) ∘ e = e ∘ F := by ext f i j;simp [F]
 refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
 rw [A7, Measure.map_map L.continuous_of_finiteDimensional.measurable (C7 n n).measurable, a2, <- Measure.map_map (C7 n n).measurable F.continuous_of_finiteDimensional.measurable, a1.map_eq]
lemma R8 {n : ℕ} (g : SLR n) :
   Measure.map (g * ·) (A0 n) = A0 n := by
 by_cases hn : n = 0
 · subst hn; simp [A0]
 have a0 : 0 < n := Nat.pos_of_ne_zero hn;let L : M0 n →ₗ[ℝ] M0 n := LinearMap.mulLeft ℝ g.1
 have a1 : MeasurePreserving L (A7 n n) (A7 n n) := F9 L (by rw [S9 g, abs_one])
 have a3 : Measure.map L ((A7 n n).restrict (C8 n)) = (A7 n n).restrict (C8 n) := by
   have a4 : L ⁻¹' C8 n = C8 n := by ext M;simp [L, C8, Matrix.det_mul, g.2]
   ext s hs;rw [Measure.map_apply L.continuous_of_finiteDimensional.measurable hs, Measure.restrict_apply (L.continuous_of_finiteDimensional.measurable hs), Measure.restrict_apply hs]
   conv_lhs => rw [<- a4]
   rw [<- Set.preimage_inter, a1.measure_preimage (hs.inter (D6 n)).nullMeasurableSet]
 have a2 : ∀ M ∈ C8 n, B8 (L M) = g * B8 M := by
   intro M hM;ext i j
   have a5 : 0 < (L M).det := by simpa [L, Matrix.det_mul, g.2] using hM.1
   rw [C4 a0 a5, Matrix.SpecialLinearGroup.coe_mul, C4 a0 hM.1];simp [L, Matrix.det_mul, g.2]
 rw [A0, Measure.map_smul];congr 1;rw [Measure.map_map (continuous_const_mul g).measurable C9]
 conv_rhs => rw [<- a3]
 rw [Measure.map_map C9 L.continuous_of_finiteDimensional.measurable];apply Measure.map_congr
 filter_upwards [ae_restrict_mem (D6 n)] with M hM
 exact (a2 M hM).symm
lemma D0 {n : ℕ} (g : SLR n) :
   Measure.map (· * g) (A0 n) = A0 n := by
 by_cases hn : n = 0
 · subst hn; simp [A0]
 have a0 : 0 < n := Nat.pos_of_ne_zero hn;let R : M0 n →ₗ[ℝ] M0 n := LinearMap.mulRight ℝ g.1
 have a1 : MeasurePreserving R (A7 n n) (A7 n n) := F9 R (by rw [S3 g, abs_one])
 have a3 : Measure.map R ((A7 n n).restrict (C8 n)) = (A7 n n).restrict (C8 n) := by
   have a4 : R ⁻¹' C8 n = C8 n := by ext M;simp [R, C8, Matrix.det_mul, g.2]
   ext s hs;rw [Measure.map_apply R.continuous_of_finiteDimensional.measurable hs, Measure.restrict_apply (R.continuous_of_finiteDimensional.measurable hs), Measure.restrict_apply hs]
   conv_lhs => rw [<- a4]
   rw [<- Set.preimage_inter, a1.measure_preimage (hs.inter (D6 n)).nullMeasurableSet]
 have a2 : ∀ M ∈ C8 n, B8 (R M) = B8 M * g := by
   intro M hM;ext i j
   have a5 : 0 < (R M).det := by simpa [R, Matrix.det_mul, g.2] using hM.1
   rw [C4 a0 a5, Matrix.SpecialLinearGroup.coe_mul, C4 a0 hM.1];simp [R, Matrix.det_mul, g.2]
 rw [A0, Measure.map_smul];congr 1;rw [Measure.map_map (continuous_mul_const g).measurable C9]
 conv_rhs => rw [<- a3]
 rw [Measure.map_map C9 R.continuous_of_finiteDimensional.measurable];apply Measure.map_congr
 filter_upwards [ae_restrict_mem (D6 n)] with M hM
 exact (a2 M hM).symm
lemma O6 {n : ℕ} (g : SLR n) (E : Set (SLR n)) :
  A0 n ((· * g) ⁻¹' E) = A0 n E := by
 have a0 : MeasurePreserving (MeasurableEquiv.mulRight g) (A0 n) (A0 n) := ⟨(continuous_mul_const g).measurable, D0 g⟩;exact a0.measure_preimage_equiv E
instance slMeasure_isMulLeftInvariant (n : ℕ) : (A0 n).IsMulLeftInvariant := ⟨fun g => R8 g⟩
instance slMeasure_isMulRightInvariant (n : ℕ) : (A0 n).IsMulRightInvariant := ⟨fun g => D0 g⟩
lemma I4 {n : ℕ} (R : ℝ) : A0 n (D1 R) < ∞ := by
 by_cases hn : n = 0
 · subst hn; simp [A0]
 have a0 : 0 < n := Nat.pos_of_ne_zero hn;have a1 : MeasurableSet (D1 (n := n) R) := (E0 R).isClosed.measurableSet;rw [G4 a1, H9 a0];apply ENNReal.mul_lt_top (ENNReal.natCast_ne_top n).lt_top
 have a2 : {M : M0 n |
    ∃ t ∈ Set.Ioc (0 : ℝ) 1, ∃ X ∈ D1 R, M = t • X.1} ⊆
    {M : M0 n | A3 M <= max R 0} := by
   rintro M ⟨t, ⟨ht0, ht1⟩, X, hX, rfl⟩;change A3 (t • X.1) <= max R 0;rw [T6, abs_of_pos ht0];have hR : A3 X.1 <= max R 0 := hX.trans (le_max_left R 0)
   calc
    t * A3 X.1 <= 1 * max R 0 := mul_le_mul ht1 hR (I8 _) zero_le_one
    _ = max R 0 := one_mul _
 exact (measure_mono a2).trans_lt (K7 (max R 0)).measure_lt_top
instance slMeasure_isFiniteMeasureOnCompacts (n : ℕ) :
  IsFiniteMeasureOnCompacts (A0 n) where
 lt_top_of_isCompact K hK := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have a0 : Continuous (fun X : SLR n => A3 X.1) := by have a1 : Topology.IsInducing (fun X : SLR n => X.1) := ⟨rfl⟩;exact E1.comp a1.continuous
  obtain ⟨a3, -, a4⟩ := hK.exists_isMaxOn hne a0.continuousOn;have a2 : K ⊆ D1 (A3 a3.1) := fun X hX => a4 hX;exact (measure_mono a2).trans_lt (I4 _)
lemma P9 (n : ℕ) (hn : 0 < n) : (A0 n).IsOpenPosMeasure := by
 refine ⟨fun U hU hne => ?_⟩
 obtain ⟨a0, b2⟩ := hne
 have a2 : ContinuousOn (B8 (n := n)) {M : M0 n | 0 < M.det} := by
  have b3 : Topology.IsInducing (fun X : SLR n => X.1) := ⟨rfl⟩;rw [b3.continuousOn_iff];have a1 : Continuous (Matrix.det : M0 n -> ℝ) := continuous_id.matrix_det
  have h1 : ContinuousOn (fun M : M0 n => (M.det ^ (-(1 : ℝ) / n)) • M) {M | 0 < M.det} := by
   refine ContinuousOn.smul (f := fun M : M0 n => M.det ^ (-(1 : ℝ) / n)) ?_ continuousOn_id
   exact a1.continuousOn.rpow_const fun M hM => Or.inl (ne_of_gt hM)
  refine h1.congr fun M hM => ?_
  exact C4 hn hM
 have a3 : IsOpen {M : M0 n | 0 < M.det} := isOpen_lt continuous_const continuous_id.matrix_det
 have a4 : IsOpen {M : M0 n | M.det < 1} := isOpen_lt continuous_id.matrix_det continuous_const
 let V : Set (M0 n) :=
  {M | 0 < M.det} ∩ (B8 ⁻¹' U) ∩ {M | M.det < 1}
 have a5 : IsOpen V := by
  have h1 : IsOpen ({M | 0 < M.det} ∩ B8 ⁻¹' U) := a2.isOpen_inter_preimage a3 hU
  exact h1.inter a4
 have a8 : V.Nonempty := by
  refine ⟨((1 / 2 : ℝ) • a0.1), ?_⟩
  have a1 : (((1 / 2 : ℝ) • a0.1).det) = (1 / 2 : ℝ) ^ n := by rw [Matrix.det_smul, Fintype.card_fin, a0.2, mul_one]
  have a6 : 0 < (((1 / 2 : ℝ) • a0.1).det) := by rw [a1]; positivity
  have b4 : (((1 / 2 : ℝ) • a0.1).det) < 1 := by
   rw [a1]
   exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hn)
  have a9 : B8 ((1 / 2 : ℝ) • a0.1) = a0 := by
   ext i j;rw [C4 hn a6, a1];have b6 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
   rw [<- Real.rpow_natCast, <- Real.rpow_mul (by norm_num : (0 : ℝ) <= 1 / 2)]
   have b5 : (n : ℝ) * (-(1 : ℝ) / (n : ℝ)) = -1 := by field_simp [b6]
   rw [b5, Real.rpow_neg_one];simp [Matrix.smul_apply]
  refine ⟨⟨a6, ?_⟩, b4⟩
  rw [Set.mem_preimage, a9];exact b2
 have a7 : V ⊆ B8 ⁻¹' U ∩ C8 n := by rintro M ⟨⟨h2, h1⟩, h3⟩;exact ⟨h1, h2, h3.le⟩
 rw [G4 hU.measurableSet];have b0 : 0 < A7 n n V := a5.measure_pos (A7 n n) a8;have b1 : 0 < A7 n n (B8 ⁻¹' U ∩ C8 n) := b0.trans_le (measure_mono a7);exact (ENNReal.mul_pos (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)) b1.ne').ne'
instance slMeasure_isHaarMeasure (n : ℕ) [NeZero n] : (A0 n).IsHaarMeasure where
 lt_top_of_isCompact := (slMeasure_isFiniteMeasureOnCompacts n).lt_top_of_isCompact
 open_pos := (P9 n (NeZero.pos n)).open_pos
def E5 {n : ℕ} (X : SLR n) : SLR n := ⟨X.1ᵀ, by rw [Matrix.det_transpose]; exact X.2⟩
lemma O7 {n : ℕ} (E : Set (SLR n)) :
   A0 n (E5 ⁻¹' E) = A0 n E := by
 by_cases hn : n = 0
 · subst hn; simp [A0]
 have a1 : 0 < n := Nat.pos_of_ne_zero hn;let T : M0 n ≃ₗ[ℝ] M0 n := Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ
 have a5 : T.toLinearMap.comp T.toLinearMap = LinearMap.id := by ext M i j; simp [T]
 have a3 : (LinearMap.det T.toLinearMap) ^ 2 = 1 := by rw [sq, <- LinearMap.det_comp, a5, LinearMap.det_id]
 have a2 : |LinearMap.det T.toLinearMap| = 1 := by
   rcases sq_eq_one_iff.mp a3 with h | h <;> simp [h]
 let TL : M0 n →ₗ[ℝ] M0 n := T.toLinearMap;have a4 : MeasurePreserving TL (A7 n n) (A7 n n) := F9 TL a2
 have a9 : Measure.map TL ((A7 n n).restrict (C8 n)) = (A7 n n).restrict (C8 n) := by
   have b0 : TL ⁻¹' C8 n = C8 n := by ext M;simp [TL, T, C8, Matrix.det_transpose]
   ext s hs;rw [Measure.map_apply TL.continuous_of_finiteDimensional.measurable hs, Measure.restrict_apply (TL.continuous_of_finiteDimensional.measurable hs), Measure.restrict_apply hs]
   conv_lhs => rw [<- b0]
   rw [<- Set.preimage_inter, a4.measure_preimage (hs.inter (D6 n)).nullMeasurableSet]
 have a7 : ∀ M ∈ C8 n, B8 (TL M) = E5 (B8 M) := by
   intro M hM;ext i j
   have b1 : 0 < (TL M).det := by simpa [TL, T, Matrix.det_transpose] using hM.1
   change (B8 (TL M)).1 i j = (B8 M).1ᵀ i j;rw [C4 a1 b1, C4 a1 hM.1];simp [TL, T, Matrix.det_transpose]
 have a0 : Continuous (E5 (n := n)) := by have a6 : Topology.IsInducing (fun X : SLR n => X.1) := ⟨rfl⟩;rw [a6.continuous_iff];exact (Topology.IsInducing.continuous a6).matrix_transpose
 have a8 : Measure.map E5 (A0 n) = A0 n := by
   rw [A0, Measure.map_smul];congr 1;rw [Measure.map_map a0.measurable C9]
   conv_rhs => rw [<- a9]
   rw [Measure.map_map C9 TL.continuous_of_finiteDimensional.measurable];apply Measure.map_congr
   filter_upwards [ae_restrict_mem (D6 n)] with M hM
   exact (a7 M hM).symm
 let eT : SLR n ≃ᵐ SLR n :=
   { toFun := E5
     invFun := E5
     left_inv := fun X => by ext i j; simp [E5]
     right_inv := fun X => by ext i j; simp [E5]
     measurable_toFun := a0.measurable
     measurable_invFun := a0.measurable }
 have b2 : MeasurePreserving eT (A0 n) (A0 n) := ⟨a0.measurable, a8⟩;exact b2.measure_preimage_equiv E
end
section
open scoped Matrix BigOperators MatrixOrder
open Filter Topology Set OMA.S_mo_116563 Function
lemma T7 (g : ℕ) : sublatticeCount 1 g = 1 := by
 unfold sublatticeCount
 have a0 : (Finset.univ : Finset (Fin 1 -> Fin (g + 1))).filter (fun d => (∏ i : Fin 1, (d i).val) = g) =
    {fun _ : Fin 1 => ⟨g, Nat.lt_succ_self g⟩} := by
  ext d;simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.prod_univ_one];constructor
  · intro h;ext i;fin_cases i;exact h
  · rintro rfl;rfl
 rw [a0, Finset.sum_singleton, Fin.prod_univ_one];simp
lemma T8 {m : ℕ} (p : MinorIndex 1 m -> ℤ) :
  leadingConstant p = 1 := by
 unfold leadingConstant;simp only [Nat.sub_self, mul_zero, pow_zero, Nat.cast_one, Nat.cast_zero, one_pow, T7, zero_div, zero_add, Real.Gamma_one, one_mul, mul_one]
 have a0 : Finset.Icc (2 : ℕ) 1 = ∅ := by decide
 rw [a0, Finset.prod_empty, mul_one, Real.Gamma_one_half_eq, <- Real.sqrt_eq_rpow];have a1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne';exact div_self a1
lemma T0 {m : ℕ} (p : MinorIndex 1 m -> ℤ)
  {A B : IntMatrix 1 m} (hA : HasMinors p A) (hB : HasMinors p B) : A = B := by
 ext i j;fin_cases i
 let a0 : MinorIndex 1 m :=
  { toFun := fun _ => j
    inj' := fun a b _ => Subsingleton.elim a b
    map_rel_iff' := by intro a b; fin_cases a; fin_cases b; simp }
 have h1 := hA a0;have h2 := hB a0;simp only [Matrix.det_fin_one, Matrix.submatrix_apply, id_eq] at h1 h2;change A 0 j = p a0 at h1;change B 0 j = p a0 at h2;exact h1.trans h2.symm
theorem W1 {m : ℕ} (p : MinorIndex 1 m -> ℤ) (_hp : ∃ i, p i ≠ 0) (hA : ∃ A, HasMinors p A) :
  Tendsto (fun r : ℝ => (count p r : ℝ) / r ^ (1 * (1 - 1)))
    atTop (𝓝 (leadingConstant p)) := by
 rw [T8];obtain ⟨a0, a1⟩ := hA;let a2 : ℝ := Real.sqrt (∑ i : Fin 1, ∑ j : Fin (1 + m), (a0 i j : ℝ) ^ 2)
 refine tendsto_const_nhds.congr' ?_
 filter_upwards [Filter.eventually_ge_atTop a2] with r hr
 have a3 : {A : IntMatrix 1 m | HasMinors p A ∧
    Real.sqrt (∑ i, ∑ j, (A i j : ℝ) ^ 2) <= r} = {a0} := by
  ext A;simp only [Set.mem_singleton_iff];change (HasMinors p A /\ Real.sqrt (∑ i, ∑ j, (A i j : ℝ) ^ 2) <= r) ↔ A = a0;constructor
  · rintro ⟨hAm, -⟩;exact T0 p hAm a1
  · rintro rfl;exact ⟨a1, hr⟩
 unfold count;rw [a3];simp
lemma G5 {R : Type*} [CommRing R] {n k : ℕ} (M : Matrix (Fin n) (Fin k) R) (f : Fin n -> Fin k) (hf : Function.Injective f) :
  ∃ (i : Fin n ↪o Fin k) (σ : Equiv.Perm (Fin n)), f = i ∘ σ /\ (M.submatrix id f).det = (Equiv.Perm.sign σ : R) * (M.submatrix id i).det := by
 classical
 let S : Finset (Fin k) := Finset.univ.image f
 have a3 : S.card = n := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
 let i : Fin n ↪o Fin k := S.orderEmbOfFin a3;have a2 : ∀ r : Fin n, f r ∈ S := fun r => Finset.mem_image_of_mem f (Finset.mem_univ r)
 have a0 : Set.range i = (S : Set (Fin k)) := by ext x;simp [i, Finset.range_orderEmbOfFin]
 let e1 : Fin n ≃ S := Equiv.ofBijective (fun r => ⟨f r, a2 r⟩) ⟨fun a b h => hf (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
    rcases Finset.mem_image.mp hx with ⟨r, -, rfl⟩
    exact ⟨r, rfl⟩⟩
 let e2 : Fin n ≃ S := Equiv.ofBijective (fun r => ⟨i r, by
   have : i r ∈ Set.range i := ⟨r, rfl⟩;rw [a0] at this
   exact this⟩)
  ⟨fun a b h => i.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
    have a5 : x ∈ Set.range i := by rw [a0]; exact hx
    rcases a5 with ⟨r, rfl⟩
    exact ⟨r, rfl⟩⟩
 let σ : Equiv.Perm (Fin n) := e1.trans e2.symm
 have a1 : f = i ∘ σ := by ext r;have h := e2.apply_symm_apply (e1 r);exact congrArg Fin.val (congrArg (fun x : S => x.1) h).symm
 refine ⟨i, σ, a1, ?_⟩
 have a4 : M.submatrix id f = (M.submatrix id i).submatrix id σ := by ext a b;simp [a1]
 rw [a4, Matrix.det_permute']
lemma V9 {n m : ℕ} {p : MinorIndex n m -> ℤ}
   {i₀ : MinorIndex n m} (hi₀ : p i₀ ≠ 0)
   {A B : IntMatrix n m} (hA : HasMinors p A) (hB : HasMinors p B) :
   ∃ Q : Matrix (Fin n) (Fin n) ℚ, Q.det = 1 /\ Q * A.map (Int.cast : ℤ -> ℚ) = B.map (Int.cast : ℤ -> ℚ) := by
 let AQ : Matrix (Fin n) (Fin (n + m)) ℚ := A.map Int.cast;let BQ : Matrix (Fin n) (Fin (n + m)) ℚ := B.map Int.cast;let a2 : Matrix (Fin n) (Fin n) ℚ := AQ.submatrix id i₀;let a0 : Matrix (Fin n) (Fin n) ℚ := BQ.submatrix id i₀
 have a3 : a2.det = (p i₀ : ℚ) := by
   have h := hA i₀
   have b1 : a2 = (Int.castRingHom ℚ).mapMatrix (A.submatrix id i₀) := by ext r c; rfl
   rw [b1, <- RingHom.map_det, h];rfl
 have a4 : a0.det = (p i₀ : ℚ) := by
   have h := hB i₀
   have b1 : a0 = (Int.castRingHom ℚ).mapMatrix (B.submatrix id i₀) := by ext r c; rfl
   rw [b1, <- RingHom.map_det, h];rfl
 have a1 : (p i₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hi₀
 have a7 : IsUnit a2.det := isUnit_iff_ne_zero.mpr (by rw [a3]; exact a1)
 let Q : Matrix (Fin n) (Fin n) ℚ := a0 * a2⁻¹
 have a8 : Q.det = 1 := by rw [Matrix.det_mul, Matrix.det_nonsing_inv, a4, a3, Ring.inverse_eq_inv];exact mul_inv_cancel₀ a1
 refine ⟨Q, a8, ?_⟩
 let C : Matrix (Fin n) (Fin (n + m)) ℚ := Q * AQ
 have a9 : C.submatrix id i₀ = a0 := by
   have b2 : (Q * AQ).submatrix id i₀ = Q * (AQ.submatrix id i₀) := by ext r c; simp [Matrix.mul_apply]
   change (Q * AQ).submatrix id i₀ = a0;rw [b2];change a0 * a2⁻¹ * a2 = a0;rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ a7, Matrix.mul_one]
 have b3 : ∀ i : MinorIndex n m, (C.submatrix id i).det = (BQ.submatrix id i).det := by
   intro i
   have b2 : (Q * AQ).submatrix id i = Q * (AQ.submatrix id i) := by ext r c; simp [Matrix.mul_apply]
   change ((Q * AQ).submatrix id i).det = (BQ.submatrix id i).det;rw [b2, Matrix.det_mul, a8, one_mul]
   have h1 : (AQ.submatrix id i).det = (p i : ℚ) := by
    have hm : AQ.submatrix id i = (Int.castRingHom ℚ).mapMatrix (A.submatrix id i) := by ext r c; rfl
    rw [hm, <- RingHom.map_det, hA i]; rfl
   have h2 : (BQ.submatrix id i).det = (p i : ℚ) := by
    have hm : BQ.submatrix id i = (Int.castRingHom ℚ).mapMatrix (B.submatrix id i) := by ext r c; rfl
    rw [hm, <- RingHom.map_det, hB i]; rfl
   rw [h1, h2]
 ext r j;change C r j = BQ r j
 by_cases hj : ∃ l : Fin n, i₀ l = j
 · rcases hj with ⟨l, rfl⟩
   have h := congrFun (congrFun a9 r) l;exact h
 · push Not at hj
   let a5 : Fin n -> ℚ := fun a => C a j;let a6 : Fin n -> ℚ := fun a => BQ a j
   have b4 : a0.cramer a5 = a0.cramer a6 := by
    ext k;rw [Matrix.cramer_apply, Matrix.cramer_apply];let f : Fin n -> Fin (n + m) := Function.update i₀ k j
    have b0 : Function.Injective f := by
     intro a b hab
     by_cases ha : a = k <;> by_cases hb : b = k
     · exact ha.trans hb.symm
     · exfalso
       simp only [f, ha, Function.update_self, Function.update_of_ne hb] at hab;exact hj b hab.symm
     · exfalso
       simp only [f, hb, Function.update_self, Function.update_of_ne ha] at hab;exact hj a hab
     · simp only [f, Function.update_of_ne ha, Function.update_of_ne hb] at hab;exact i₀.injective hab
    have b9 : a0.updateCol k a5 = C.submatrix id f := by
     ext a b
     by_cases hb : b = k
     · subst hb;simp [f, a5]
     · simp only [Matrix.updateCol_ne hb, Matrix.submatrix_apply, id_eq, f, Function.update_of_ne hb];exact (congrFun (congrFun a9 a) b).symm
    have c0 : a0.updateCol k a6 = BQ.submatrix id f := by
     ext a b
     by_cases hb : b = k
     · subst hb;simp [f, a6]
     · simp [Matrix.updateCol_ne hb, f, Function.update_of_ne hb, a0]
    rw [b9, c0];obtain ⟨i', σ, -, c5⟩ := G5 C f b0;obtain ⟨b7, c3, b8, c2⟩ := G5 BQ f b0
    have b5 : (C.submatrix id f).det = (Equiv.Perm.sign c3 : ℚ) * (C.submatrix id b7).det := by
     have c4 : C.submatrix id f = (C.submatrix id b7).submatrix id c3 := by ext a b; simp [b8]
     rw [c4, Matrix.det_permute']
    rw [b5, c2, b3 b7]
   have c1 : a0.det • a5 = a0.det • a6 := by rw [<- Matrix.mulVec_cramer, <- Matrix.mulVec_cramer, b4]
   have b6 : a5 = a6 := smul_right_injective (Fin n -> ℚ) (by rw [a4]; exact a1) c1
   exact congrFun b6 r
lemma Q8 {n m : ℕ} (W : Matrix (Fin (n + m)) (Fin (n + m)) ℤ) :
  ∃ coeff : MinorIndex n m -> ℤ, W.det = ∑ i ∈ minorIndices n m, coeff i * (W.submatrix (Fin.castAdd m) i).det := by
 classical
 have c2 : ∀ σ : Equiv.Perm (Fin (n + m)),
    ∃ (i : MinorIndex n m) (τ : Equiv.Perm (Fin n)), (fun r : Fin n => σ (Fin.castAdd m r)) = i ∘ τ := by
  intro σ;have a9 : Function.Injective (fun r : Fin n => σ (Fin.castAdd m r)) := σ.injective.comp (Fin.castAdd_injective n m);obtain ⟨i, τ, c6, -⟩ := G5 (0 : Matrix (Fin n) (Fin (n + m)) ℤ) (fun r => σ (Fin.castAdd m r)) a9;exact ⟨i, τ, c6⟩
 let a2 : MinorIndex n m -> (Fin m ↪o Fin (n + m)) := fun i =>
  let S : Finset (Fin (n + m)) := Finset.univ \ (Finset.univ.image i)
  have c3 : S.card = m := by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injective _ i.injective, Finset.card_fin];omega
  S.orderEmbOfFin c3
 let a6 : MinorIndex n m -> Equiv.Perm (Fin (n + m)) := fun i => Equiv.ofBijective (Fin.addCases (fun r => i r) (fun s => a2 i s)) (by
      have b3 : ∀ (r : Fin n) (s : Fin m), i r ≠ a2 i s := by intro r s h;have b7 : a2 i s ∈ Finset.univ \ Finset.univ.image i := Finset.orderEmbOfFin_mem _ _ s;rw [<- h, Finset.mem_sdiff] at b7;exact b7.2 (Finset.mem_image_of_mem i (Finset.mem_univ r))
      let g : Fin (n + m) -> Fin (n + m) := Fin.addCases (fun r => i r) (fun s => a2 i s)
      have a9 : Function.Injective g := by
        intro x y hxy
        refine Fin.addCases (motive := fun x => g x = g y -> x = y) (fun r₁ hxy => ?_) (fun s₁ hxy => ?_) x hxy
        · refine Fin.addCases (motive := fun y => g (Fin.castAdd m r₁) = g y -> Fin.castAdd m r₁ = y) (fun r₂ hxy => ?_) (fun s₂ hxy => ?_) y hxy
          · simp only [g, Fin.addCases_left] at hxy;exact congrArg (Fin.castAdd m) (i.injective hxy)
          · simp only [g, Fin.addCases_left, Fin.addCases_right] at hxy;exact absurd hxy (b3 r₁ s₂)
        · refine Fin.addCases (motive := fun y => g (Fin.natAdd n s₁) = g y -> Fin.natAdd n s₁ = y) (fun r₂ hxy => ?_) (fun s₂ hxy => ?_) y hxy
          · simp only [g, Fin.addCases_right, Fin.addCases_left] at hxy;exact absurd hxy.symm (b3 r₂ s₁)
          · simp only [g, Fin.addCases_right] at hxy;exact congrArg (Fin.natAdd n) ((a2 i).injective hxy)
      exact ⟨a9, Finite.injective_iff_surjective.mp a9⟩)
 refine ⟨fun i => (Equiv.Perm.sign (a6 i) : ℤ) * (W.submatrix (Fin.natAdd n) (a2 i)).det, ?_⟩
 let a4 : Equiv.Perm (Fin n) -> Equiv.Perm (Fin m) -> Equiv.Perm (Fin (n + m)) := fun a0 a1 => (finSumFinEquiv.symm.trans ((Equiv.sumCongr a0 a1).trans finSumFinEquiv));let Φ : (i : MinorIndex n m) × (Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) -> Equiv.Perm (Fin (n + m)) := fun ⟨i, a0, a1⟩ => (a4 a0 a1).trans (a6 i)
 have a3 : ∀ i a0 a1 r, Φ ⟨i, a0, a1⟩ (Fin.castAdd m r) = i (a0 r) := by
  intro i a0 a1 r;change a6 i (a4 a0 a1 (Fin.castAdd m r)) = i (a0 r)
  have hb : a4 a0 a1 (Fin.castAdd m r) = Fin.castAdd m (a0 r) := by simp [a4, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_left]
  rw [hb];change Fin.addCases (fun r' => i r') (fun s' => a2 i s') (Fin.castAdd m (a0 r)) = i (a0 r);exact Fin.addCases_left _
 have a5 : ∀ i a0 a1 s, Φ ⟨i, a0, a1⟩ (Fin.natAdd n s) = a2 i (a1 s) := by
  intro i a0 a1 s;change a6 i (a4 a0 a1 (Fin.natAdd n s)) = a2 i (a1 s)
  have hb : a4 a0 a1 (Fin.natAdd n s) = Fin.natAdd n (a1 s) := by simp [a4, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_right]
  rw [hb];change Fin.addCases (fun r' => i r') (fun s' => a2 i s') (Fin.natAdd n (a1 s)) = a2 i (a1 s);exact Fin.addCases_right _
 have b4 : Function.Bijective Φ := by
  constructor
  · rintro ⟨i₁, a0, a1⟩ ⟨i₂, σ₁, σ₂⟩ h
    have c7 : Finset.univ.image i₁ = Finset.univ.image i₂ := by
      ext x;simp only [Finset.mem_image, Finset.mem_univ, true_and];constructor
      · rintro ⟨r, rfl⟩;have h1 := congrArg (fun π : Equiv.Perm (Fin (n + m)) => π (Fin.castAdd m (a0.symm r))) h;rw [a3, a3, Equiv.apply_symm_apply] at h1;exact ⟨σ₁ (a0.symm r), h1.symm⟩
      · rintro ⟨r, rfl⟩;have h1 := congrArg (fun π : Equiv.Perm (Fin (n + m)) => π (Fin.castAdd m (σ₁.symm r))) h;rw [a3, a3, Equiv.apply_symm_apply] at h1;exact ⟨a0 (σ₁.symm r), h1⟩
    have c4 : i₁ = i₂ := by
      have a7 : (Finset.univ.image i₁).card = n := by rw [Finset.card_image_of_injective _ i₁.injective, Finset.card_fin]
      have d0 : (i₁ : Fin n -> Fin (n + m)) = (Finset.univ.image i₁).orderEmbOfFin a7 := Finset.orderEmbOfFin_unique a7 (fun k => Finset.mem_image_of_mem i₁ (Finset.mem_univ k)) i₁.strictMono
      have d1 : (i₂ : Fin n -> Fin (n + m)) = (Finset.univ.image i₁).orderEmbOfFin a7 := Finset.orderEmbOfFin_unique a7 (fun k => by rw [c7]; exact Finset.mem_image_of_mem i₂ (Finset.mem_univ k))
          i₂.strictMono
      ext r;exact congrArg Fin.val (congrFun (d0.trans d1.symm) r)
    subst c4
    have b8 : a0 = σ₁ := by ext r;have h1 := congrArg (fun π : Equiv.Perm (Fin (n + m)) => π (Fin.castAdd m r)) h;rw [a3, a3] at h1;exact congrArg Fin.val (i₁.injective h1)
    have b9 : a1 = σ₂ := by ext s;have h1 := congrArg (fun π : Equiv.Perm (Fin (n + m)) => π (Fin.natAdd n s)) h;rw [a5, a5] at h1;exact congrArg Fin.val ((a2 i₁).injective h1)
    subst b8; subst b9; rfl
  · intro σ
    obtain ⟨i, a0, b1⟩ := c2 σ
    have a8 : ∀ s : Fin m, σ (Fin.natAdd n s) ∈ Finset.univ \ Finset.univ.image i := by
      intro s;rw [Finset.mem_sdiff, Finset.mem_image]
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨r, -, hr⟩
      have h1 : σ (Fin.castAdd m (a0.symm r)) = i r := by have := congrFun b1 (a0.symm r);simpa using this
      have h2 := σ.injective (h1.trans hr);have c8 := congrArg Fin.val h2;simp only [Fin.val_castAdd, Fin.val_natAdd] at c8;omega
    have b0 : Function.Injective (fun s : Fin m => σ (Fin.natAdd n s)) := σ.injective.comp (Fin.natAdd_injective m n);let S := Finset.univ \ Finset.univ.image i
    let eR : Fin m ≃ S := Equiv.ofBijective (fun s => ⟨σ (Fin.natAdd n s), a8 s⟩) ⟨fun a b h => b0 (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
         have c0 : ∃ y, σ y = x := ⟨σ.symm x, σ.apply_symm_apply x⟩
         rcases c0 with ⟨y, hy⟩
         refine Fin.addCases (motive := fun y => σ y = x -> ∃ s, (⟨σ (Fin.natAdd n s), a8 s⟩ : S) = ⟨x, hx⟩) (fun r hr => ?_) (fun s hs => ?_) y hy
         · exfalso
           have h1 : σ (Fin.castAdd m r) = i (a0 r) := congrFun b1 r;rw [Finset.mem_sdiff] at hx
           exact hx.2 (by rw [<- hr, h1]; exact Finset.mem_image_of_mem i (Finset.mem_univ _))
         · exact ⟨s, Subtype.ext hs⟩⟩
    let eC : Fin m ≃ S := Equiv.ofBijective (fun s => ⟨a2 i s, Finset.orderEmbOfFin_mem _ _ s⟩) ⟨fun a b h => (a2 i).injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
         have c1 : Set.range (a2 i) = (S : Set (Fin (n + m))) := by simp [a2, S, Finset.range_orderEmbOfFin]
         have c0 : x ∈ Set.range (a2 i) := by rw [c1]; exact hx
         rcases c0 with ⟨s, hs⟩
         exact ⟨s, Subtype.ext hs⟩⟩
    let a1 : Equiv.Perm (Fin m) := eR.trans eC.symm
    refine ⟨⟨i, a0, a1⟩, ?_⟩
    ext x
    refine congrArg Fin.val ?_
    refine Fin.addCases (motive := fun x => Φ ⟨i, a0, a1⟩ x = σ x) (fun r => ?_) (fun s => ?_) x
    · rw [a3];exact (congrFun b1 r).symm
    · rw [a5];have h := eC.apply_symm_apply (eR s);exact congrArg Subtype.val h
 have b2 : ∀ i a0 a1, (Equiv.Perm.sign (Φ ⟨i, a0, a1⟩) : ℤ) = (Equiv.Perm.sign (a6 i) : ℤ) * (Equiv.Perm.sign a0 : ℤ) * (Equiv.Perm.sign a1 : ℤ) := by
  intro i a0 a1;have c9 : Φ ⟨i, a0, a1⟩ = a6 i * a4 a0 a1 := rfl;rw [c9, map_mul]
  have d2 : Equiv.Perm.sign (a4 a0 a1) = Equiv.Perm.sign a0 * Equiv.Perm.sign a1 := by
    have : a4 a0 a1 = Equiv.permCongr finSumFinEquiv (Equiv.sumCongr a0 a1) := by ext x; rfl
    rw [this, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  rw [d2]
  push_cast
  ring
 have : Finite (MinorIndex n m) := Finite.of_injective (fun i : MinorIndex n m => (i : Fin n -> Fin (n + m)))
    DFunLike.coe_injective
 let _instF : Fintype (MinorIndex n m) := Fintype.ofFinite (MinorIndex n m);rw [<- Matrix.det_transpose, Matrix.det_apply];have b5 := Fintype.sum_bijective Φ b4 (fun x => Equiv.Perm.sign (Φ x) • ∏ k : Fin (n + m), Wᵀ (Φ x k) k) (fun σ => Equiv.Perm.sign σ • ∏ k : Fin (n + m), Wᵀ (σ k) k) (fun _ => rfl);rw [<- b5, Fintype.sum_sigma]
 have b6 : minorIndices n m = Finset.univ := by ext i; simp [minorIndices]
 rw [b6]
 refine Finset.sum_congr rfl fun i _ => ?_
 dsimp only;rw [Fintype.sum_prod_type];rw [<- Matrix.det_transpose (W.submatrix (Fin.castAdd m) i), <- Matrix.det_transpose (W.submatrix (Fin.natAdd n) (a2 i))];simp only [Matrix.det_apply, Finset.mul_sum, Finset.sum_mul]
 refine Finset.sum_congr rfl fun a0 _ => ?_
 refine Finset.sum_congr rfl fun a1 _ => ?_
 have c5 : ∏ x : Fin (n + m), Wᵀ (Φ ⟨i, a0, a1⟩ x) x = (∏ r : Fin n, (W.submatrix (Fin.castAdd m) i)ᵀ (a0 r) r) * (∏ s : Fin m, (W.submatrix (Fin.natAdd n) (a2 i))ᵀ (a1 s) s) := by
  rw [Fin.prod_univ_add];congr 1
  · refine Finset.prod_congr rfl fun r _ => by
      simp [Matrix.transpose_apply, a3]
  · refine Finset.prod_congr rfl fun s _ => by
      simp [Matrix.transpose_apply, a5]
 rw [c5];simp only [Units.smul_def, zsmul_eq_mul, Int.cast_id];rw [b2];ring
lemma R9 {n m : ℕ} {p : MinorIndex n m -> ℤ} (hp : ∃ i, p i ≠ 0) (hA : ∃ A, HasMinors p A) :
   let g := (minorIndices n m).gcd (fun i => (p i).natAbs)
   0 < g /\ ∃ S : IntMatrix n m, (∀ A : IntMatrix n m, HasMinors p A ↔
         ∃ M : Matrix (Fin n) (Fin n) ℤ, M.det = (g : ℤ) /\ A = M * S) ∧
     Function.Injective (fun M : Matrix (Fin n) (Fin n) ℤ => M * S) := by
 classical
 obtain ⟨b0, c8⟩ := hp;obtain ⟨a9, e1⟩ := hA;set g := (minorIndices n m).gcd (fun i => (p i).natAbs)
 have f3 : 0 < g := by
   refine Nat.pos_of_ne_zero fun h0 => ?_
   have d8 : g ∣ (p b0).natAbs := Finset.gcd_dvd (by simp [minorIndices])
   rw [h0, zero_dvd_iff] at d8;exact c8 (Int.natAbs_eq_zero.mp d8)
 let a5 : Submodule ℚ (Fin (n + m) -> ℚ) := Submodule.span ℚ (Set.range (fun r : Fin n => fun j : Fin (n + m) => (a9 r j : ℚ)))
 let a4 : (Fin (n + m) -> ℤ) →ₗ[ℤ] (Fin (n + m) -> ℚ) :=
   { toFun := fun v j => (v j : ℚ)
     map_add' := fun u v => by ext j; simp
     map_smul' := fun k v => by ext j; simp }
 let Λ : Submodule ℤ (Fin (n + m) -> ℤ) := (a5.restrictScalars ℤ).comap a4;obtain ⟨r, o, b4, a3, a6, a, c3⟩ := Submodule.exists_smith_normal_form_of_le (Pi.basisFun ℤ (Fin (n + m))) Λ ⊤ le_top
 have a2 : o = n + m := by
   have h1 := Module.finrank_eq_card_basis a3
   have h2 : Module.finrank ℤ (⊤ : Submodule ℤ (Fin (n + m) -> ℤ)) = n + m := by rw [finrank_top, Module.finrank_pi, Fintype.card_fin]
   rw [Fintype.card_fin] at h1;omega
 have d7 : ∀ (k : ℤ) (v : Fin (n + m) -> ℤ), k ≠ 0 -> k • v ∈ Λ -> v ∈ Λ := by
   intro k v hk hkv;change a4 v ∈ a5
   have h1 : (k : ℚ) • a4 v ∈ a5 := by
     have : (k : ℚ) • a4 v = a4 (k • v) := by ext j; simp [a4]
     rw [this];exact hkv
   have h2 := a5.smul_mem ((k : ℚ)⁻¹) h1
   rwa [smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hk), one_smul] at h2
 have f1 : ∀ k : Fin r, IsUnit (a k) := by
   intro k
   have d9 : a k ≠ 0 := by
     intro h0
     have i2 : (a6 k : Fin (n + m) -> ℤ) = 0 := by rw [c3 k, h0, zero_smul]
     have e2 := a6.ne_zero k;exact e2 (Subtype.ext i2)
   have f4 : (a3 (Fin.castLE b4 k) : Fin (n + m) -> ℤ) ∈ Λ := by apply d7 (a k) _ d9;rw [<- c3 k];exact (a6 k).2
   let c := a6.repr ⟨(a3 (Fin.castLE b4 k) : Fin (n + m) -> ℤ), f4⟩
   have h5 : (a3 (Fin.castLE b4 k) : Fin (n + m) -> ℤ) = ∑ l : Fin r, c l • (a6 l : Fin (n + m) -> ℤ) := by have h1 := a6.sum_repr ⟨(a3 (Fin.castLE b4 k) : Fin (n + m) -> ℤ), f4⟩;have h2 := congrArg Subtype.val h1;simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h2.symm
   have g4 : a3 (Fin.castLE b4 k) = ∑ l : Fin r, (c l * a l) • a3 (Fin.castLE b4 l) := by ext j;have h1 := congrFun h5 j;simp only [c3, smul_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢;exact h1
   have b1 := congrArg (fun x => a3.repr x (Fin.castLE b4 k)) g4;simp only [Module.Basis.repr_self, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at b1
   have d3 : ∑ l : Fin r, c l * a l * (Finsupp.single (Fin.castLE b4 l) (1 : ℤ)) (Fin.castLE b4 k) = c k * a k := by
     rw [Finset.sum_eq_single k]
     · simp
     · intro l _ hlk
       have e2 : Fin.castLE b4 l ≠ Fin.castLE b4 k := fun h => hlk (Fin.ext (by simpa using congrArg Fin.val h))
       rw [Finsupp.single_eq_of_ne e2.symm, mul_zero]
     · intro hk'; exact absurd (Finset.mem_univ k) hk'
   rw [d3, Finsupp.single_eq_same] at b1
   exact isUnit_iff_exists_inv.mpr ⟨c k, by rw [mul_comm]; exact b1.symm⟩
 have b9 : LinearIndependent ℚ (fun k : Fin n => fun j : Fin (n + m) => (a9 k j : ℚ)) := by
   rw [Fintype.linearIndependent_iff];intro c hc
   have b2 : ((a9.map (Int.cast : ℤ -> ℚ)).submatrix id b0)ᵀ *ᵥ c = 0 := by ext l;have hl := congrFun hc (b0 l);simpa [Matrix.mulVec, dotProduct, mul_comm] using hl
   have h6 : ((a9.map (Int.cast : ℤ -> ℚ)).submatrix id b0)ᵀ.det ≠ 0 := by
     rw [Matrix.det_transpose]
     have hm : (a9.map (Int.cast : ℤ -> ℚ)).submatrix id b0 = (Int.castRingHom ℚ).mapMatrix (a9.submatrix id b0) := by ext a b; rfl
     rw [hm, <- RingHom.map_det, e1 b0];exact Int.cast_ne_zero.mpr c8
   have i3 := Matrix.eq_zero_of_mulVec_eq_zero h6 b2;exact fun k => congrFun i3 k
 have c1 : Module.finrank ℚ a5 = n := by rw [finrank_span_eq_card b9, Fintype.card_fin]
 have d0 : LinearIndependent ℚ (fun k : Fin r => a4 (a6 k).1) := by
   rw [Fintype.linearIndependent_iff];intro c hc;let D : ℕ := ∏ k : Fin r, (c k).den;have f5 : 0 < D := Finset.prod_pos fun k _ => (c k).pos;have g5 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr f5.ne'
   have h7 : ∀ k : Fin r, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * c k := by
     intro k;have d8 : (c k).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
     rcases d8 with ⟨q, hq⟩
     refine ⟨(c k).num * (q : ℤ), ?_⟩
     push_cast
     rw [hq, Nat.cast_mul];have f6 := Rat.mul_den_eq_num (c k)
     calc
       ((c k).num : ℚ) * (q : ℚ) = (c k * ((c k).den : ℚ)) * (q : ℚ) := by rw [f6]
       _ = ((c k).den : ℚ) * (q : ℚ) * c k := by ring
   choose z hz using h7
   have f7 : ∑ k : Fin r, z k • (a6 k : Fin (n + m) -> ℤ) = 0 := by
     ext j
     apply Int.cast_injective (α := ℚ)
     simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Int.cast_sum, Int.cast_mul, Int.cast_zero];have h1 := congrFun hc j;simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, a4, LinearMap.coe_mk, AddHom.coe_mk] at h1
     calc
       ∑ k : Fin r, (z k : ℚ) * (a6 k).1 j
           = ∑ k : Fin r, (D : ℚ) * c k * (a6 k).1 j := by
            refine Finset.sum_congr rfl fun k _ => by rw [hz k]
       _ = (D : ℚ) * ∑ k : Fin r, c k * (a6 k).1 j := by simp_rw [mul_assoc, <- Finset.mul_sum]
       _ = (D : ℚ) * 0 := by rw [h1]
       _ = 0 := mul_zero _
   have i4 : ∀ k : Fin r, z k = 0 := by
     have h1 : ∑ k : Fin r, z k • a6 k = 0 := Subtype.ext (by
       simpa [Submodule.coe_sum] using f7)
     exact Fintype.linearIndependent_iff.mp a6.linearIndependent z h1
   intro k
   have i5 : (D : ℚ) * c k = 0 := by rw [<- hz k, i4 k, Int.cast_zero]
   exact (mul_eq_zero.mp i5).resolve_left g5
 have d4 : Submodule.span ℚ (Set.range (fun k : Fin r => a4 (a6 k).1)) = a5 := by
   apply le_antisymm
   · rw [Submodule.span_le];rintro _ ⟨k, rfl⟩;exact (a6 k).2
   · rw [Submodule.span_le]
     rintro _ ⟨l, rfl⟩;have b7 : (fun j : Fin (n + m) => a9 l j) ∈ Λ := Submodule.subset_span ⟨l, rfl⟩;have g6 := a6.sum_repr ⟨fun j => a9 l j, b7⟩
     have h8 : (fun j : Fin (n + m) => (a9 l j : ℚ)) = ∑ k : Fin r, ((a6.repr ⟨fun j => a9 l j, b7⟩ k : ℤ) : ℚ) • a4 (a6 k).1 := by ext j;have h1 := congrFun (congrArg Subtype.val g6) j;simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1;rw [<- h1];simp [a4, Int.cast_sum, Int.cast_mul]
     change (fun j : Fin (n + m) => (a9 l j : ℚ)) ∈ Submodule.span ℚ _;rw [h8];exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
 have a8 : r = n := by have h1 := finrank_span_eq_card d0;rw [d4, c1, Fintype.card_fin] at h1;exact h1.symm
 let W : Matrix (Fin (n + m)) (Fin (n + m)) ℤ := Matrix.of fun k j => (a3 (Fin.cast a2.symm k) : Fin (n + m) -> ℤ) j
 have d5 : IsUnit W.det := by
   let eB : (Fin (n + m) -> ℤ) ≃ₗ[ℤ] (Fin (n + m) -> ℤ) := (a3.equivFun.trans (LinearEquiv.funCongrLeft ℤ ℤ (finCongr a2.symm))).symm.trans (Submodule.topEquiv (R := ℤ) (M := Fin (n + m) -> ℤ))
   have g7 : LinearMap.toMatrix (Pi.basisFun ℤ (Fin (n + m))) (Pi.basisFun ℤ (Fin (n + m)))
       eB.toLinearMap = Wᵀ := by
     ext j k;simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, Matrix.transpose_apply, W, Matrix.of_apply, LinearEquiv.coe_toLinearMap, eB, LinearEquiv.trans_apply, Submodule.topEquiv_apply]
     have h1 : (a3.equivFun.trans (LinearEquiv.funCongrLeft ℤ ℤ (finCongr a2.symm))).symm (Pi.single (M := fun _ => ℤ) k 1) = a3 (Fin.cast a2.symm k) := by
       apply a3.equivFun.injective;ext l;simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, Module.Basis.equivFun_self]
       change Pi.single (M := fun _ => ℤ) k 1 ((finCongr a2.symm).symm l) =
         if Fin.cast a2.symm k = l then 1 else 0
       rw [Pi.single_apply]
       by_cases h : l = Fin.cast a2.symm k
       · subst h
         have : (finCongr a2.symm).symm (Fin.cast a2.symm k) = k := by ext; simp
         simp
       · have h' : (finCongr a2.symm).symm l ≠ k := by
           intro heq;apply h;have := congrArg (finCongr a2.symm) heq;simpa using this
         have h9 : Fin.cast a2 l ≠ k := h';have i0 : Fin.cast a2.symm k ≠ l := Ne.symm h;simp [h9, i0]
     rw [h1]
   have e7 : IsUnit (LinearMap.det eB.toLinearMap) := by
     refine isUnit_iff_exists_inv.mpr ⟨LinearMap.det eB.symm.toLinearMap, ?_⟩
     rw [<- LinearMap.det_comp]
     have g8 : eB.toLinearMap.comp eB.symm.toLinearMap = LinearMap.id := by ext x; simp
     rw [g8, LinearMap.det_id]
   rw [<- LinearMap.det_toMatrix (Pi.basisFun ℤ (Fin (n + m))), g7, Matrix.det_transpose] at e7;exact e7
 let a1 : IntMatrix n m := W.submatrix (Fin.castAdd m) id
 have b6 : ∀ k : Fin n, (fun j => a1 k j) ∈ Λ := by
   intro k
   have i6 : k.val < r := by omega
   let k' : Fin r := ⟨k.val, i6⟩
   have c0 : Fin.cast a2.symm (Fin.castAdd m k) = Fin.castLE b4 k' := by ext; simp [k']
   have b8 : (fun j => a1 k j) = (a3 (Fin.castLE b4 k') : Fin (n + m) -> ℤ) := by ext j;simp [a1, W, c0]
   rw [b8];have d9 : a k' ≠ 0 := (f1 k').ne_zero;apply d7 (a k') _ d9;rw [<- c3 k'];exact (a6 k').2
 have c4 : (minorIndices n m).gcd (fun i => ((a1.submatrix id i).det).natAbs) = 1 := by
   obtain ⟨j4, h4⟩ := Q8 W;set d := (minorIndices n m).gcd (fun i => ((a1.submatrix id i).det).natAbs)
   have e4 : (d : ℤ) ∣ W.det := by
     rw [h4]
     refine Finset.dvd_sum fun i hi => ?_
     have i7 : d ∣ ((a1.submatrix id i).det).natAbs := Finset.gcd_dvd hi;have i8 : (d : ℤ) ∣ (a1.submatrix id i).det := Int.natCast_dvd.mpr i7
     have b2 : W.submatrix (Fin.castAdd m) i = a1.submatrix id i := by ext a b; rfl
     rw [b2];exact dvd_mul_of_dvd_right i8 _
   have f8 : W.det.natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp d5
   have e5 : d ∣ 1 := by rw [<- f8];exact Int.natCast_dvd.mp e4
   exact Nat.dvd_one.mp e5
 have b5 : ∀ v : Fin (n + m) -> ℤ, v ∈ Λ →
     ∃! c : Fin n -> ℤ, v = fun j => ∑ k : Fin n, c k * a1 k j := by
   intro v hv;let d := a6.repr ⟨v, hv⟩
   refine ⟨fun k => d (Fin.cast a8.symm k) * a (Fin.cast a8.symm k), ?_, ?_⟩
   · ext j
     have h1 := congrFun (congrArg Subtype.val (a6.sum_repr ⟨v, hv⟩)) j;simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1;rw [<- h1];rw [<- Equiv.sum_comp (finCongr a8.symm)]
     refine Finset.sum_congr rfl fun k _ => ?_
     simp only [finCongr_apply]
     have c0 : Fin.cast a2.symm (Fin.castAdd m k) = Fin.castLE b4 (Fin.cast a8.symm k) := by ext; simp
     have b8 : (a6 (Fin.cast a8.symm k)).1 j = a (Fin.cast a8.symm k) * a1 k j := by have h2 := congrFun (c3 (Fin.cast a8.symm k)) j;simp only [Pi.smul_apply, smul_eq_mul] at h2;rw [h2, <- c0];rfl
     rw [b8];ring
   · intro c hc
     ext k
     have f2 : ∑ l : Fin n, c l • a3 (Fin.cast a2.symm (Fin.castAdd m l)) = ∑ l : Fin n, (d (Fin.cast a8.symm l) * a (Fin.cast a8.symm l)) • a3 (Fin.cast a2.symm (Fin.castAdd m l)) := by
       ext j;have h1 := congrFun hc j;have h2 := congrFun (congrArg Subtype.val (a6.sum_repr ⟨v, hv⟩)) j;simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢;have c5 : ∀ l : Fin n, a1 l j = (a3 (Fin.cast a2.symm (Fin.castAdd m l)) : Fin (n + m) -> ℤ) j := fun _ => rfl;simp_rw [<- c5]
       rw [<- h1, <- h2, <- Equiv.sum_comp (finCongr a8.symm)]
       refine Finset.sum_congr rfl fun l _ => ?_
       simp only [finCongr_apply]
       have c0 : Fin.cast a2.symm (Fin.castAdd m l) = Fin.castLE b4 (Fin.cast a8.symm l) := by ext; simp
       have b8 := congrFun (c3 (Fin.cast a8.symm l)) j;simp only [Pi.smul_apply, smul_eq_mul] at b8;rw [b8, c5, <- c0];ring
     have b1 := congrArg (fun x => a3.repr x (Fin.cast a2.symm (Fin.castAdd m k))) f2;simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at b1
     have e8 : ∀ f : Fin n -> ℤ, ∑ l : Fin n, f l * (Finsupp.single (Fin.cast a2.symm (Fin.castAdd m l)) (1 : ℤ)) (Fin.cast a2.symm (Fin.castAdd m k)) = f k := by
       intro f;rw [Finset.sum_eq_single k]
       · simp
       · intro l _ hlk
         have e2 : Fin.cast a2.symm (Fin.castAdd m l) ≠
            Fin.cast a2.symm (Fin.castAdd m k) := fun h =>
           hlk (Fin.ext (by simpa using congrArg Fin.val h))
         rw [Finsupp.single_eq_of_ne e2.symm, mul_zero]
       · intro hk'; exact absurd (Finset.mem_univ k) hk'
     rw [e8, e8] at b1;exact b1
 have c2 : ∀ r : Fin n, (fun j => a9 r j) ∈ Λ := fun r => Submodule.subset_span ⟨r, rfl⟩
 choose cA₀ hcA₀ _ using fun r => b5 (fun j => a9 r j) (c2 r)
 let a7 : Matrix (Fin n) (Fin n) ℤ := Matrix.of cA₀
 have e6 : a9 = a7 * a1 := by ext r j;simpa [a7, Matrix.mul_apply] using congrFun (hcA₀ r) j
 have e0 : ∀ i : MinorIndex n m, p i = a7.det * (a1.submatrix id i).det := by
   intro i;rw [<- e1 i, e6]
   have b2 : (a7 * a1).submatrix id i = a7 * a1.submatrix id i := by ext a b; simp [Matrix.mul_apply]
   rw [b2, Matrix.det_mul]
 have e9 : g = a7.det.natAbs := by
   have h1 : g = (minorIndices n m).gcd (fun i => a7.det.natAbs * ((a1.submatrix id i).det).natAbs) := by
     refine Finset.gcd_congr rfl fun i _ => ?_
     rw [e0 i, Int.natAbs_mul]
   rw [h1];apply Nat.dvd_antisymm
   · have hd : (minorIndices n m).gcd (fun i => a7.det.natAbs * ((a1.submatrix id i).det).natAbs) ∣
         a7.det.natAbs * (minorIndices n m).gcd (fun i => ((a1.submatrix id i).det).natAbs) := by
       have f6 : ∀ i ∈ minorIndices n m, (minorIndices n m).gcd (fun j => a7.det.natAbs * ((a1.submatrix id j).det).natAbs) ∣
            a7.det.natAbs * ((a1.submatrix id i).det).natAbs := fun i hi => Finset.gcd_dvd hi
       have g9 : ∀ s : Finset (MinorIndex n m), s.gcd (fun i => a7.det.natAbs * ((a1.submatrix id i).det).natAbs) = a7.det.natAbs * s.gcd (fun i => ((a1.submatrix id i).det).natAbs) := by
         intro s
         refine Finset.induction_on s ?_ ?_
         · simp
         · intro a s' _ ih;rw [Finset.gcd_insert, Finset.gcd_insert, ih];exact Nat.gcd_mul_left _ _ _
       rw [g9, c4, mul_one]
     rwa [c4, mul_one] at hd
   · exact Finset.dvd_gcd fun i _ => dvd_mul_right _ _
 have e3 : ∃ S : IntMatrix n m, (∀ i : MinorIndex n m, p i = (g : ℤ) * (S.submatrix id i).det) /\ (∀ v : Fin (n + m) -> ℤ, v ∈ Λ →
       ∃! c : Fin n -> ℤ, v = fun j => ∑ k : Fin n, c k * S k j) ∧
     (∀ k : Fin n, (fun j => S k j) ∈ Λ) := by
   by_cases hsign : 0 <= a7.det
   · refine ⟨a1, fun i => ?_, b5, b6⟩
     rw [e0 i, e9, Int.natAbs_of_nonneg hsign]
   · push Not at hsign
     have b3 : 0 < n := by
       by_contra h0
       have i9 : n = 0 := Nat.eq_zero_of_not_pos h0;subst i9
       simp at hsign
     let J : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal (fun k : Fin n => if k = ⟨0, b3⟩ then (-1 : ℤ) else 1)
     have f9 : J.det = -1 := by
       rw [Matrix.det_diagonal, Finset.prod_eq_single ⟨0, b3⟩]
       · simp
       · intro k _ hk; simp [hk]
       · intro h; exact absurd (Finset.mem_univ _) h
     have j3 : J * J = 1 := by
       rw [Matrix.diagonal_mul_diagonal];ext a b
       by_cases hab : a = b
       · subst hab
         by_cases ha : a = ⟨0, b3⟩ <;> simp [ha]
       · simp [Matrix.diagonal, hab]
     let S : IntMatrix n m := J * a1
     refine ⟨S, fun i => ?_, ?_, ?_⟩
     · have b2 : S.submatrix id i = J * a1.submatrix id i := by
         ext a b; simp [S, Matrix.mul_apply]
       rw [b2, Matrix.det_mul, f9, e0 i, e9]
       have i1 : (a7.det.natAbs : ℤ) = -a7.det := by have := Int.ofNat_natAbs_of_nonpos hsign.le;exact this
       rw [i1];ring
     · intro v hv
       obtain ⟨c, hc, c9⟩ := b5 v hv;let a0 : Fin n -> ℤ := fun k => if k = ⟨0, b3⟩ then -1 else 1
       refine ⟨fun k => c k * a0 k, ?_, ?_⟩
       · ext j
         rw [hc]
         refine Finset.sum_congr rfl fun k _ => ?_
         have g0 : S k j = a0 k * a1 k j := by simp [S, J, a0, Matrix.diagonal_mul]
         rw [g0]
         have g1 : a0 k * a0 k = 1 := by
           by_cases hk : k = ⟨0, b3⟩ <;> simp [a0, hk]
         calc
           c k * a1 k j = c k * (a0 k * a0 k) * a1 k j := by rw [g1, mul_one]
           _ = c k * a0 k * (a0 k * a1 k j) := by ring
       · intro c' hc'
         have g2 : ∀ k, c' k * a0 k = c k := fun k =>
           congrFun (c9 (fun l => c' l * a0 l) (by
            ext j;rw [hc']
            refine Finset.sum_congr rfl fun l _ => ?_
            have j0 : S l j = a0 l * a1 l j := by simp [S, J, a0, Matrix.diagonal_mul]
            rw [j0]
            ring)) k
         ext k
         have g1 : a0 k * a0 k = 1 := by
           by_cases hk : k = ⟨0, b3⟩ <;> simp [a0, hk]
         calc
           c' k = c' k * (a0 k * a0 k) := by rw [g1, mul_one]
           _ = (c' k * a0 k) * a0 k := by ring
           _ = c k * a0 k := by rw [g2 k]
     · intro k
       have g0 : (fun j => S k j) = (if k = ⟨0, b3⟩ then (-1 : ℤ) else 1) • (fun j => a1 k j) := by ext j;simp [S, J, Matrix.diagonal_mul]
       rw [g0];exact Λ.smul_mem _ (b6 k)
 obtain ⟨S, c6, d2, g3⟩ := e3
 refine ⟨f3, S, ?_, ?_⟩
 · intro A
   constructor
   · intro c7
     obtain ⟨Q, j1, j2⟩ := V9 c8 e1 c7
     have d6 : ∀ k : Fin n, (fun j => A k j) ∈ Λ := by
       intro k;change a4 (fun j => A k j) ∈ a5
       have b8 : a4 (fun j => A k j) = ∑ l : Fin n, Q k l • (fun j => (a9 l j : ℚ)) := by ext j;have h1 := congrFun (congrFun j2 k) j;simp only [Matrix.mul_apply, Matrix.map_apply] at h1;simpa [a4, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1.symm
       rw [b8];exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
     choose cA hcA _ using fun k => d2 (fun j => A k j) (d6 k)
     let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of cA
     have f0 : A = M * S := by ext k j;simpa [M, Matrix.mul_apply] using congrFun (hcA k) j
     have d1 : M.det = (g : ℤ) := by
       have h1 : p b0 = M.det * (S.submatrix id b0).det := by
         rw [<- c7 b0, f0]
         have b2 : (M * S).submatrix id b0 = M * S.submatrix id b0 := by ext a b; simp [Matrix.mul_apply]
         rw [b2, Matrix.det_mul]
       have h2 := c6 b0
       have h3 : (S.submatrix id b0).det ≠ 0 := by intro h0;rw [h0, mul_zero] at h2;exact c8 h2
       exact mul_right_cancel₀ h3 (h1.symm.trans h2)
     exact ⟨M, d1, f0⟩
   · rintro ⟨M, d1, rfl⟩ i
     have b2 : (M * S).submatrix id i = M * S.submatrix id i := by ext a b; simp [Matrix.mul_apply]
     rw [b2, Matrix.det_mul, d1, <- c6 i]
 ·
   intro M₁ M₂ hM;ext k l
   have b7 : (fun j => (M₁ * S) k j) ∈ Λ := by
     have h1 : (fun j => (M₁ * S) k j) = ∑ r : Fin n, M₁ k r • (fun j => S r j) := by ext j; simp [Matrix.mul_apply, Finset.sum_apply]
     rw [h1];exact Submodule.sum_mem _ fun r _ => Λ.smul_mem _ (g3 r)
   obtain ⟨c, -, c9⟩ := d2 (fun j => (M₁ * S) k j) b7
   have h1 : (fun r => M₁ k r) = c := c9 (fun r => M₁ k r) (by
     ext j; simp [Matrix.mul_apply])
   have h2 : (fun r => M₂ k r) = c := c9 (fun r => M₂ k r) (by
     ext j;have hj := congrFun (congrFun hM k) j
     simpa [Matrix.mul_apply] using hj)
   exact congrFun (h1.trans h2.symm) l
def IsHNF {n : ℕ} (g : ℕ) (H : Matrix (Fin n) (Fin n) ℤ) : Prop := H.det = (g : ℤ) /\ (∀ i : Fin n, 0 < H i i) /\ (∀ i j : Fin n, j < i -> H i j = 0) /\ (∀ i j : Fin n, i < j -> 0 <= H i j /\ H i j < H j j)
lemma I3 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (h : ∀ i j : Fin n, j < i -> M i j = 0) :
  M.det = ∏ i : Fin n, M i i := by
 exact Matrix.det_of_isUpperTriangular (fun i j hij => h i j hij)
def V6 {n : ℕ} (i j : Fin n) (hij : i ≠ j) (q : ℤ) : SLZ n := ⟨Matrix.transvection i j q, Matrix.det_transvection_of_ne i j hij q⟩
def H4 {n : ℕ} (a b c d : ℤ) (hdet : a * d - b * c = 1) : SLZ (n + 2) :=
 let e : Fin (n + 2) ≃ Fin 2 ⊕ Fin n := (finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm;let B : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℤ := Matrix.fromBlocks !![a, b; c, d] 0 0 1
 ⟨B.submatrix e e, by
  rw [Matrix.det_submatrix_equiv_self]
  simp [B, Matrix.det_fin_two, hdet]⟩
lemma J7 {n : ℕ} (a b c d : ℤ) (hdet : a * d - b * c = 1) : (H4 (n := n) a b c d hdet).1 0 0 = a := by
 have h0 : ((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) (0 : Fin (n + 2)) = Sum.inl 0 := by have : (finCongr (Nat.add_comm n 2)) (0 : Fin (n + 2)) = Fin.castAdd n 0 := rfl;change finSumFinEquiv.symm ((finCongr (Nat.add_comm n 2)) (0 : Fin (n + 2))) = Sum.inl 0;rw [this, finSumFinEquiv_symm_apply_castAdd]
 change (Matrix.fromBlocks !![a, b; c, d] (0 : Matrix (Fin 2) (Fin n) ℤ) 0 1) (((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) 0) (((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) 0) = a
 rw [h0];simp
lemma N3 {n : ℕ} (a b c d : ℤ) (hdet : a * d - b * c = 1) : (H4 (n := n) a b c d hdet).1 0 (Fin.succ 0) = b := by
 have h0 : ((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) (0 : Fin (n + 2)) = Sum.inl 0 := by have : (finCongr (Nat.add_comm n 2)) (0 : Fin (n + 2)) = Fin.castAdd n 0 := rfl;change finSumFinEquiv.symm ((finCongr (Nat.add_comm n 2)) (0 : Fin (n + 2))) = Sum.inl 0;rw [this, finSumFinEquiv_symm_apply_castAdd]
 have h1 : ((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) (Fin.succ (0 : Fin (n + 1))) = Sum.inl 1 := by have : (finCongr (Nat.add_comm n 2)) (Fin.succ (0 : Fin (n + 1))) = Fin.castAdd n 1 := rfl;change finSumFinEquiv.symm ((finCongr (Nat.add_comm n 2)) (Fin.succ (0 : Fin (n + 1)))) = Sum.inl 1;rw [this, finSumFinEquiv_symm_apply_castAdd]
 change (Matrix.fromBlocks !![a, b; c, d] (0 : Matrix (Fin 2) (Fin n) ℤ) 0 1) (((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) 0) (((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) (Fin.succ 0)) = b
 rw [h0, h1];simp
lemma J8 {n : ℕ} (a b c d : ℤ) (hdet : a * d - b * c = 1) : (H4 (n := n) a b c d hdet).1 (Fin.succ 0) 0 = c := by
 have h0 : ((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) (0 : Fin (n + 2)) = Sum.inl 0 := by have : (finCongr (Nat.add_comm n 2)) (0 : Fin (n + 2)) = Fin.castAdd n 0 := rfl;change finSumFinEquiv.symm ((finCongr (Nat.add_comm n 2)) (0 : Fin (n + 2))) = Sum.inl 0;rw [this, finSumFinEquiv_symm_apply_castAdd]
 have h1 : ((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) (Fin.succ (0 : Fin (n + 1))) = Sum.inl 1 := by have : (finCongr (Nat.add_comm n 2)) (Fin.succ (0 : Fin (n + 1))) = Fin.castAdd n 1 := rfl;change finSumFinEquiv.symm ((finCongr (Nat.add_comm n 2)) (Fin.succ (0 : Fin (n + 1)))) = Sum.inl 1;rw [this, finSumFinEquiv_symm_apply_castAdd]
 change (Matrix.fromBlocks !![a, b; c, d] (0 : Matrix (Fin 2) (Fin n) ℤ) 0 1) (((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) (Fin.succ 0)) (((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) 0) = c
 rw [h0, h1];simp
lemma N4 {n : ℕ} (a b c d : ℤ) (hdet : a * d - b * c = 1) : (H4 (n := n) a b c d hdet).1 (Fin.succ 0) (Fin.succ 0) = d := by
 have h1 : ((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) (Fin.succ (0 : Fin (n + 1))) = Sum.inl 1 := by have : (finCongr (Nat.add_comm n 2)) (Fin.succ (0 : Fin (n + 1))) = Fin.castAdd n 1 := rfl;change finSumFinEquiv.symm ((finCongr (Nat.add_comm n 2)) (Fin.succ (0 : Fin (n + 1)))) = Sum.inl 1;rw [this, finSumFinEquiv_symm_apply_castAdd]
 change (Matrix.fromBlocks !![a, b; c, d] (0 : Matrix (Fin 2) (Fin n) ℤ) 0 1) (((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) (Fin.succ 0)) (((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) (Fin.succ 0)) = d
 rw [h1];simp
lemma J4 {n : ℕ} (a b c d : ℤ) (hdet : a * d - b * c = 1) (j : Fin n) : (H4 (n := n) a b c d hdet).1 j.succ.succ 0 = 0 := by
 have h0 : ((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) (0 : Fin (n + 2)) = Sum.inl 0 := by have : (finCongr (Nat.add_comm n 2)) (0 : Fin (n + 2)) = Fin.castAdd n 0 := rfl;change finSumFinEquiv.symm ((finCongr (Nat.add_comm n 2)) (0 : Fin (n + 2))) = Sum.inl 0;rw [this, finSumFinEquiv_symm_apply_castAdd]
 have hj : ((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) j.succ.succ = Sum.inr j := by
  have : (finCongr (Nat.add_comm n 2)) j.succ.succ = Fin.natAdd 2 j := by ext; simp; omega
  change finSumFinEquiv.symm ((finCongr (Nat.add_comm n 2)) j.succ.succ) = Sum.inr j;rw [this, finSumFinEquiv_symm_apply_natAdd]
 change (Matrix.fromBlocks !![a, b; c, d] (0 : Matrix (Fin 2) (Fin n) ℤ) 0 1) (((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) j.succ.succ) (((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) 0) = 0
 rw [h0, hj];simp
lemma O4 {n : ℕ} (a b c d : ℤ) (hdet : a * d - b * c = 1) (j : Fin n) : (H4 (n := n) a b c d hdet).1 j.succ.succ (Fin.succ 0) = 0 := by
 have h1 : ((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) (Fin.succ (0 : Fin (n + 1))) = Sum.inl 1 := by have : (finCongr (Nat.add_comm n 2)) (Fin.succ (0 : Fin (n + 1))) = Fin.castAdd n 1 := rfl;change finSumFinEquiv.symm ((finCongr (Nat.add_comm n 2)) (Fin.succ (0 : Fin (n + 1)))) = Sum.inl 1;rw [this, finSumFinEquiv_symm_apply_castAdd]
 have hj : ((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) j.succ.succ = Sum.inr j := by
  have : (finCongr (Nat.add_comm n 2)) j.succ.succ = Fin.natAdd 2 j := by ext; simp; omega
  change finSumFinEquiv.symm ((finCongr (Nat.add_comm n 2)) j.succ.succ) = Sum.inr j;rw [this, finSumFinEquiv_symm_apply_natAdd]
 change (Matrix.fromBlocks !![a, b; c, d] (0 : Matrix (Fin 2) (Fin n) ℤ) 0 1) (((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) j.succ.succ) (((finCongr (Nat.add_comm n 2)).trans finSumFinEquiv.symm) (Fin.succ 0)) = 0
 rw [h1, hj];simp
def L7 {n : ℕ} (U : SLZ (n + 1)) : SLZ (n + 2) := ⟨Matrix.of fun i j => Fin.cases (Fin.cases (1 : ℤ) (fun _ => 0) j) (fun i' => Fin.cases (0 : ℤ) (fun j' => U.1 i' j') j) i, by
 rw [Matrix.det_succ_row_zero];rw [Finset.sum_eq_single (0 : Fin (n + 2))]
 · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, Fin.cases_zero]
   have a0 : (Matrix.of fun i j : Fin (n + 2) => Fin.cases (Fin.cases (1 : ℤ) (fun _ => 0) j) (fun i' => Fin.cases (0 : ℤ) (fun j' => U.1 i' j') j) i).submatrix
     Fin.succ (Fin.succAbove 0) = U.1 := by
    ext a b; simp
   rw [a0, U.2]
 · intro j _ hj;obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj;simp
 · intro h; exact absurd (Finset.mem_univ _) h⟩
lemma N5 : ∀ (n : ℕ) (v : Fin (n + 2) -> ℤ), v ≠ 0 →
   ∃ U : SLZ (n + 2), 0 < (U.1 *ᵥ v) 0 /\ ∀ i : Fin (n + 1), (U.1 *ᵥ v) i.succ = 0
 | 0, v, hv => by
    have b5 : v 0 ≠ 0 \/ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv;ext i; fin_cases i
      · exact h.1
      · exact h.2
    let d : ℤ := (Int.gcd (v 0) (v 1) : ℤ)
    have a2 : 0 < d := by
      have hg : 0 < Int.gcd (v 0) (v 1) := by
        rcases b5 with h0 | h1
        · exact Nat.pos_of_ne_zero (fun hg0 => h0 (Int.gcd_eq_zero_iff.mp hg0).1)
        · exact Nat.pos_of_ne_zero (fun hg0 => h1 (Int.gcd_eq_zero_iff.mp hg0).2)
      exact Int.natCast_pos.mpr hg
    have b6 : d ∣ v 0 := Int.gcd_dvd_left (a := v 0) (b := v 1);have b7 : d ∣ v 1 := Int.gcd_dvd_right (a := v 0) (b := v 1)
    rcases b6 with ⟨a', ha'⟩
    rcases b7 with ⟨c', hc'⟩
    let x : ℤ := Int.gcdA (v 0) (v 1);let y : ℤ := Int.gcdB (v 0) (v 1);have a5 : d = v 0 * x + v 1 * y := Int.gcd_eq_gcd_ab (v 0) (v 1)
    have a8 : x * a' - y * (-c') = 1 := by
      have h1 : d * (x * a' - y * (-c')) = d * 1 := by
        calc
          d * (x * a' - y * (-c')) = (d * a') * x + (d * c') * y := by ring
          _ = v 0 * x + v 1 * y := by rw [<- ha', <- hc']
          _ = d := a5.symm
          _ = d * 1 := (mul_one d).symm
      exact mul_left_cancel₀ a2.ne' h1
    let U : SLZ 2 := H4 (n := 0) x y (-c') a' a8
    refine ⟨U, ?_, ?_⟩
    · have h0 : (U.1 *ᵥ v) 0 = d := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two];change U.1 0 0 * v 0 + U.1 0 (Fin.succ 0) * v 1 = d;rw [J7, N3];linarith [a5]
      rw [h0];exact a2
    · intro i;fin_cases i;rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two];change U.1 (Fin.succ 0) 0 * v 0 + U.1 (Fin.succ 0) (Fin.succ 0) * v 1 = 0;rw [J8, N4, ha', hc'];ring
 | n + 1, v, hv => by
    let v' : Fin (n + 2) -> ℤ := fun i => v i.succ
    by_cases hv' : v' = 0
    · have b2 : v 0 ≠ 0 := by
        intro h0;apply hv;ext i
        refine Fin.cases h0 (fun j => congrFun hv' j) i
      by_cases hv0_pos : 0 < v 0
      · refine ⟨1, ?_, ?_⟩
        · simpa using hv0_pos
        · intro i; simpa using congrFun hv' i
      · have b4 : v 0 < 0 := lt_of_le_of_ne (not_lt.mp hv0_pos) b2
        let U : SLZ (n + 3) := H4 (n := n + 1) (-1) 0 0 (-1) (by ring)
        refine ⟨U, ?_, ?_⟩
        · have h0 : (U.1 *ᵥ v) 0 = -v 0 := by
            rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
            have a0 : ∑ j : Fin (n + 2), U.1 0 j.succ * v j.succ = 0 := Finset.sum_eq_zero fun j _ => by
              have b3 : v j.succ = 0 := congrFun hv' j;rw [b3, mul_zero]
            rw [a0, add_zero, J7];ring
          rw [h0]; omega
        · intro i
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
          have a0 : ∑ j : Fin (n + 2), U.1 i.succ j.succ * v j.succ = 0 := Finset.sum_eq_zero fun j _ => by
             have b3 : v j.succ = 0 := congrFun hv' j;rw [b3, mul_zero]
          rw [a0, add_zero]
          refine Fin.cases ?_ ?_ i
          · rw [J8, zero_mul]
          · intro j; rw [J4, zero_mul]
    · obtain ⟨b0, a7, a6⟩ := N5 n v' hv'
      let a3 : SLZ (n + 3) := L7 b0;let w : Fin (n + 3) -> ℤ := a3.1 *ᵥ v
      have b1 : 0 < w 1 := by
        have h1 : w (Fin.succ 0) = (b0.1 *ᵥ v') 0 := by simp only [w, a3, L7, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add];rfl
        change 0 < w (Fin.succ 0);rw [h1];exact a7
      have a4 : ∀ j : Fin (n + 1), w j.succ.succ = 0 := by
        intro j
        have hj : w j.succ.succ = (b0.1 *ᵥ v') j.succ := by simp only [w, a3, L7, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add];rfl
        rw [hj];exact a6 j
      let d : ℤ := (Int.gcd (w 0) (w 1) : ℤ)
      have a2 : 0 < d := by have hg : 0 < Int.gcd (w 0) (w 1) := Nat.pos_of_ne_zero fun hg0 => b1.ne' (Int.gcd_eq_zero_iff.mp hg0).2;exact Int.natCast_pos.mpr hg
      rcases (Int.gcd_dvd_left (a := w 0) (b := w 1)) with ⟨a', ha'⟩
      rcases (Int.gcd_dvd_right (a := w 0) (b := w 1)) with ⟨c', hc'⟩
      let x : ℤ := Int.gcdA (w 0) (w 1);let y : ℤ := Int.gcdB (w 0) (w 1);have a5 : d = w 0 * x + w 1 * y := Int.gcd_eq_gcd_ab (w 0) (w 1)
      have a8 : x * a' - y * (-c') = 1 := by
        have h1 : d * (x * a' - y * (-c')) = d * 1 := by
          calc
            d * (x * a' - y * (-c')) = (d * a') * x + (d * c') * y := by ring
            _ = w 0 * x + w 1 * y := by rw [<- ha', <- hc']
            _ = d := a5.symm
            _ = d * 1 := (mul_one d).symm
        exact mul_left_cancel₀ a2.ne' h1
      let a1 : SLZ (n + 3) := H4 (n := n + 1) x y (-c') a' a8
      refine ⟨a1 * a3, ?_, ?_⟩
      · have a9 : ((a1 * a3).1 *ᵥ v) = a1.1 *ᵥ w := by
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]
        rw [a9]
        have h0 : (a1.1 *ᵥ w) 0 = d := by
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
          have a0 : ∑ j : Fin (n + 1), a1.1 0 j.succ.succ * w j.succ.succ = 0 := Finset.sum_eq_zero fun j _ => by rw [a4 j, mul_zero]
          rw [a0, add_zero, J7, N3];change x * w 0 + y * w 1 = d;linarith [a5]
        rw [h0];exact a2
      · intro i
        have a9 : ((a1 * a3).1 *ᵥ v) = a1.1 *ᵥ w := by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]
        rw [a9]
        refine Fin.cases ?_ ?_ i
        · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
          have a0 : ∑ j : Fin (n + 1), a1.1 (Fin.succ 0) j.succ.succ * w j.succ.succ = 0 := Finset.sum_eq_zero fun j _ => by rw [a4 j, mul_zero]
          rw [a0, add_zero, J8, N4];change (-c') * w 0 + a' * w 1 = 0
          have h1 : (-c') * w 0 = -(d * a' * c') := by rw [ha']; ring
          have h2 : a' * w 1 = d * a' * c' := by rw [hc']; ring
          linarith
        · intro j
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
          have a0 : ∑ k : Fin (n + 1), a1.1 j.succ.succ k.succ.succ * w k.succ.succ = 0 := Finset.sum_eq_zero fun k _ => by rw [a4 k, mul_zero]
          rw [a0, add_zero, J4, O4, zero_mul, zero_mul, add_zero]
lemma P3 {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ) (hdiag : ∀ i : Fin (n + 2), 0 < M i i) (hupper : ∀ i j : Fin (n + 2), j < i -> M i j = 0) (hsub : ∀ i j : Fin (n + 1), i < j -> 0 <= M i.succ j.succ /\ M i.succ j.succ < M j.succ j.succ) :
   ∀ k : ℕ, k <= n + 1 →
    ∃ U : SLZ (n + 2),
      let N := U.1 * M
      (∀ i : Fin (n + 2), N i i = M i i) ∧
      (∀ i j : Fin (n + 2), j < i -> N i j = 0) ∧
      (∀ i : Fin (n + 1), ∀ j : Fin (n + 2), N i.succ j = M i.succ j) ∧
      (∀ j : Fin (n + 1), j.val < k -> 0 <= N 0 j.succ /\ N 0 j.succ < N j.succ j.succ)
 | 0, _ => by
    refine ⟨1, ?_, ?_, ?_, ?_⟩
    · intro i; simp
    · intro i j hij; simpa using hupper i j hij
    · intro i j; simp
    · intro j hj; omega
 | k + 1, hk => by
    obtain ⟨a3, a6, a4, a9, b0⟩ := P3 M hdiag hupper hsub k (Nat.le_of_succ_le hk);let a1 := a3.1 * M;let a0 : Fin (n + 1) := ⟨k, hk⟩
    have a8 : 0 < a1 a0.succ a0.succ := by change 0 < (a3.1 * M) a0.succ a0.succ;rw [a6 a0.succ]; exact hdiag a0.succ
    let q : ℤ := -(a1 0 a0.succ / a1 a0.succ a0.succ);let T : SLZ (n + 2) := V6 0 a0.succ (Fin.succ_ne_zero a0).symm q
    have a7 : ∀ j : Fin (n + 2), (T.1 * a1) 0 j = a1 0 j + q * a1 a0.succ j := by
      intro j;change (Matrix.transvection 0 a0.succ q * a1) 0 j = a1 0 j + q * a1 a0.succ j;rw [Matrix.mul_apply]
      have b1 : ∑ r : Fin (n + 2), Matrix.transvection (0 : Fin (n + 2)) a0.succ q 0 r * a1 r j = ∑ r ∈ ({(0 : Fin (n + 2)), a0.succ} : Finset (Fin (n + 2))), Matrix.transvection (0 : Fin (n + 2)) a0.succ q 0 r * a1 r j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have h0 : Matrix.transvection (0 : Fin (n + 2)) a0.succ q 0 r = 0 := by simp [Matrix.transvection, Matrix.single, Ne.symm hr.1, Ne.symm hr.2]
        rw [h0, zero_mul]
      rw [b1, Finset.sum_pair (Fin.succ_ne_zero a0).symm]
      have b4 : Matrix.transvection (0 : Fin (n + 2)) a0.succ q 0 0 = 1 := by simp [Matrix.transvection, Matrix.single, Fin.succ_ne_zero a0]
      have b5 : Matrix.transvection (0 : Fin (n + 2)) a0.succ q 0 a0.succ = q := by simp [Matrix.transvection, Matrix.single, (Fin.succ_ne_zero a0).symm]
      rw [b4, b5, one_mul]
    have a5 : ∀ i j : Fin (n + 2), i ≠ 0 -> (T.1 * a1) i j = a1 i j := by
      intro i j hi;change (Matrix.transvection 0 a0.succ q * a1) i j = a1 i j;rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · have b6 : Matrix.transvection (0 : Fin (n + 2)) a0.succ q i i = 1 := by
         simp [Matrix.transvection, Matrix.single, hi.symm]
        rw [b6, one_mul]
      · intro r _ hri
        have b7 : Matrix.transvection (0 : Fin (n + 2)) a0.succ q i r = 0 := by simp [Matrix.transvection, Matrix.single, hi.symm, hri.symm]
        rw [b7, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    refine ⟨T * a3, ?_, ?_, ?_, ?_⟩
    · intro i
      have a2 : ((T * a3).1 * M) = T.1 * a1 := by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
      rw [a2]
      by_cases hi : i = 0
      · subst hi;have hu : a1 a0.succ 0 = 0 := a4 a0.succ 0 (Fin.succ_pos a0);rw [a7 0, hu, mul_zero, add_zero];exact a6 0
      · rw [a5 i i hi];exact a6 i
    · intro i j hij
      have a2 : ((T * a3).1 * M) = T.1 * a1 := by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
      rw [a2]
      have b8 : i ≠ 0 := by intro h0; subst h0; exact absurd hij (Fin.not_lt_zero j)
      rw [a5 i j b8];exact a4 i j hij
    · intro i j
      have a2 : ((T * a3).1 * M) = T.1 * a1 := by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
      rw [a2, a5 i.succ j (Fin.succ_ne_zero i)];exact a9 i j
    · intro j hj
      have a2 : ((T * a3).1 * M) = T.1 * a1 := by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
      rw [a2, a5 j.succ j.succ (Fin.succ_ne_zero j), a7 j.succ]
      by_cases hjk : j.val < k
      · have b9 : j.succ < a0.succ := by
         show j.val + 1 < k + 1; omega
        have hu : a1 a0.succ j.succ = 0 := a4 a0.succ j.succ b9;rw [hu, mul_zero, add_zero];exact b0 j hjk
      · have b2 : j = a0 := by ext; simp [a0]; omega
        subst b2
        have b3 : a1 0 a0.succ + q * a1 a0.succ a0.succ = a1 0 a0.succ % a1 a0.succ a0.succ := by simp only [q];have c0 := Int.mul_ediv_add_emod (a1 0 a0.succ) (a1 a0.succ a0.succ);linarith
        rw [b3];exact ⟨Int.emod_nonneg _ a8.ne', Int.emod_lt_of_pos _ a8⟩
lemma V7 : ∀ (n : ℕ) {g : ℕ} (_hg : 0 < g) (M : Matrix (Fin n) (Fin n) ℤ) (_hdet : M.det = (g : ℤ)),
   ∃ (U : SLZ n) (H : Matrix (Fin n) (Fin n) ℤ), IsHNF g H /\ M = U.1 * H
 | 0, g, hg, M, hdet => by
    refine ⟨1, M, ⟨hdet, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, by simp⟩
 | 1, g, hg, M, hdet => by
    refine ⟨1, M, ⟨hdet, ?_, ?_, ?_⟩, by simp⟩
    · intro i; fin_cases i
      have h0 : M 0 0 = (g : ℤ) := by simpa [Matrix.det_fin_one] using hdet
      change 0 < M 0 0;rw [h0]; exact_mod_cast hg
    · intro i j hij; fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
    · intro i j hij; fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
 | n + 2, g, hg, M, hdet => by
    have c1 : (fun i => M i 0) ≠ 0 := by intro h0;have c7 : M.det = 0 := Matrix.det_eq_zero_of_column_eq_zero (0 : Fin (n + 2)) (fun i => congrFun h0 i);rw [c7] at hdet;exact (Nat.cast_ne_zero.mpr hg.ne') hdet.symm
    obtain ⟨b6, b9, b7⟩ := N5 n (fun i => M i 0) c1;let a1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ := b6.1 * M
    have b0 : a1.det = (g : ℤ) := by rw [Matrix.det_mul, b6.2, one_mul, hdet]
    have a5 : 0 < a1 0 0 := by simpa [a1, Matrix.mulVec, dotProduct, Matrix.mul_apply] using b9
    have a2 : ∀ i : Fin (n + 1), a1 i.succ 0 = 0 := fun i => by
      simpa [a1, Matrix.mulVec, dotProduct, Matrix.mul_apply] using b7 i
    let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := a1.submatrix Fin.succ Fin.succ
    have b8 : a1.det = a1 0 0 * M'.det := by
      rw [Matrix.det_succ_column_zero];rw [Finset.sum_eq_single (0 : Fin (n + 2))]
      · simp [M']
      · intro i _ hi;obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi;rw [a2 i', mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have b2 : 0 < M'.det := by
      have b1 : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg
      rw [<- b0, b8] at b1;exact pos_of_mul_pos_right b1 a5.le
    let g' : ℕ := M'.det.toNat
    have c2 : 0 < g' := by omega
    have c4 : (g' : ℤ) = M'.det := Int.toNat_of_nonneg b2.le;obtain ⟨U', H', a9, c5⟩ := V7 (n + 1) c2 M' c4.symm;let a4 : SLZ (n + 2) := L7 U'⁻¹;let a0 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ := a4.1 * a1
    have b4 : ∀ j : Fin (n + 2), a0 0 j = a1 0 j := by intro j;change (a4.1 * a1) 0 j = a1 0 j;rw [Matrix.mul_apply, Fin.sum_univ_succ];have d0 : a4.1 0 0 = 1 := rfl;have d1 : ∀ k : Fin (n + 1), a4.1 0 k.succ = 0 := fun _ => rfl;simp [d0, d1]
    have b5 : ∀ i : Fin (n + 1), a0 i.succ 0 = 0 := by
      intro i;change (a4.1 * a1) i.succ 0 = 0;rw [Matrix.mul_apply, Fin.sum_univ_succ];have d2 : a4.1 i.succ 0 = 0 := rfl;rw [d2, zero_mul, zero_add]
      exact Finset.sum_eq_zero fun k _ => by rw [a2 k, mul_zero]
    have a3 : a0.submatrix Fin.succ Fin.succ = H' := by
      have h1 : a0.submatrix Fin.succ Fin.succ = U'⁻¹.1 * M' := by ext i j;simp only [Matrix.submatrix_apply, a0, a4, L7, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add, M']
      rw [h1, c5, <- Matrix.mul_assoc, <- Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
    have a8 : ∀ i : Fin (n + 2), 0 < a0 i i := by
      intro i
      refine Fin.cases ?_ ?_ i
      · rw [b4 0]; exact a5
      · intro i';have h := congrFun (congrFun a3 i') i';simp only [Matrix.submatrix_apply] at h;rw [h]; exact a9.2.1 i'
    have b3 : ∀ i j : Fin (n + 2), j < i -> a0 i j = 0 := by
      intro i j hij
      refine Fin.cases (fun hij => absurd hij (Fin.not_lt_zero j)) (fun i' hij => ?_) i hij
      refine Fin.cases (fun _ => b5 i') (fun j' hij => ?_) j hij
      have h := congrFun (congrFun a3 i') j';simp only [Matrix.submatrix_apply] at h;rw [h];exact a9.2.2.1 i' j' (Fin.succ_lt_succ_iff.mp hij)
    have a6 : ∀ i j : Fin (n + 1), i < j -> 0 <= a0 i.succ j.succ /\ a0 i.succ j.succ < a0 j.succ j.succ := by intro i j hij;have h1 := congrFun (congrFun a3 i) j;have h2 := congrFun (congrFun a3 j) j;simp only [Matrix.submatrix_apply] at h1 h2;rw [h1, h2];exact a9.2.2.2 i j hij
    obtain ⟨a7, c6, c3, c0, c9⟩ := P3 a0 a8 b3 a6 (n + 1) le_rfl;let H : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ := a7.1 * a0;let U : SLZ (n + 2) := (a7 * (a4 * b6))⁻¹
    refine ⟨U, H, ⟨?_, ?_, c3, ?_⟩, ?_⟩
    · rw [Matrix.det_mul, a7.2, one_mul, Matrix.det_mul, a4.2, one_mul, b0]
    · intro i; change (a7.1 * a0) i i > 0; rw [c6 i]; exact a8 i
    · intro i j hij
      refine Fin.cases (fun hij => ?_) (fun i' hij => ?_) i hij
      · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hij);exact c9 j' j'.isLt
      · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (lt_trans (Fin.succ_pos i') hij));change 0 <= (a7.1 * a0) i'.succ j'.succ /\ (a7.1 * a0) i'.succ j'.succ < (a7.1 * a0) j'.succ j'.succ;rw [c0 i' j'.succ, c0 j' j'.succ];exact a6 i' j' (Fin.succ_lt_succ_iff.mp hij)
    · have c8 : H = (a7 * (a4 * b6)).1 * M := by
        simp only [H, a0, a1, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
      rw [c8, <- Matrix.mul_assoc, <- Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
lemma W5 {n g : ℕ} {U₁ U₂ : SLZ n} {H₁ H₂ : Matrix (Fin n) (Fin n) ℤ} (h₁ : IsHNF g H₁) (h₂ : IsHNF g H₂) (heq : U₁.1 * H₁ = U₂.1 * H₂) :
  U₁ = U₂ /\ H₁ = H₂ := by
 let V : SLZ n := U₂⁻¹ * U₁
 have a7 : V.1 * H₁ = H₂ := by
  calc
    V.1 * H₁ = U₂⁻¹.1 * (U₁.1 * H₁) := by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    _ = U₂⁻¹.1 * (U₂.1 * H₂) := by rw [heq]
    _ = H₂ := by rw [<- Matrix.mul_assoc, <- Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
 have a5 : ∀ m : ℕ, ∀ j i : Fin n, j.val = m -> j < i -> V.1 i j = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro j i hjm hij
    have h0 : (V.1 * H₁) i j = 0 := by rw [a7]; exact h₂.2.2.1 i j hij
    rw [Matrix.mul_apply] at h0
    have a2 : ∑ k : Fin n, V.1 i k * H₁ k j = V.1 i j * H₁ j j := by
      rw [Finset.sum_eq_single j]
      · intro k _ b2
        rcases lt_or_gt_of_ne b2 with hlt | hgt
        · have c2 : k.val < m := hjm ▸ hlt;rw [ih k.val c2 k i rfl (lt_trans hlt hij), zero_mul]
        · rw [h₁.2.2.1 k j hgt, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [a2] at h0;exact (mul_eq_zero.mp h0).resolve_right (h₁.2.1 j).ne'
 have a1 : ∀ j : Fin n, ∀ i : Fin n, j < i -> V.1 i j = 0 := fun j i hij => a5 j.val j i rfl hij
 have a3 : ∀ i : Fin n, V.1 i i * H₁ i i = H₂ i i := by
  intro i;have h0 : (V.1 * H₁) i i = H₂ i i := congrFun (congrFun a7 i) i;rw [Matrix.mul_apply] at h0
  have a2 : ∑ k : Fin n, V.1 i k * H₁ k i = V.1 i i * H₁ i i := by
    rw [Finset.sum_eq_single i]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [a1 k i hlt, zero_mul]
      · rw [h₁.2.2.1 k i hgt, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rwa [a2] at h0
 have a4 : ∀ i : Fin n, 0 < V.1 i i := fun i => pos_of_mul_pos_left (by rw [a3 i]; exact h₂.2.1 i) (h₁.2.1 i).le
 have a6 : ∏ i : Fin n, V.1 i i = 1 := by rw [<- I3 V.1 (fun i j hij => a1 j i hij), V.2]
 have a0 : ∀ i : Fin n, V.1 i i = 1 := by
  intro i;have c3 : ∀ k : Fin n, 1 <= V.1 k k := fun k => a4 k;have a8 : 0 < ∏ k ∈ Finset.univ.erase i, V.1 k k := Finset.prod_pos fun k _ => a4 k
  have b9 : V.1 i i * ∏ k ∈ Finset.univ.erase i, V.1 k k = 1 := by rw [Finset.mul_prod_erase Finset.univ (fun k => V.1 k k) (Finset.mem_univ i), a6]
  have c0 : 1 <= ∏ k ∈ Finset.univ.erase i, V.1 k k := a8;nlinarith [c3 i]
 have b1 : ∀ i : Fin n, H₁ i i = H₂ i i := by intro i;have := a3 i;rw [a0 i, one_mul] at this;exact this
 have a9 : ∀ d : ℕ, ∀ i j : Fin n, i < j -> j.val - i.val = d -> V.1 i j = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i j hij hd;have h0 : (V.1 * H₁) i j = H₂ i j := congrFun (congrFun a7 i) j;rw [Matrix.mul_apply] at h0
    have a2 : ∑ k : Fin n, V.1 i k * H₁ k j = H₁ i j + V.1 i j * H₁ j j := by
      have b4 : ∑ k : Fin n, V.1 i k * H₁ k j = ∑ k ∈ ({i, j} : Finset (Fin n)), V.1 i k * H₁ k j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        by_cases hki : k < i
        · rw [a1 k i hki, zero_mul]
        · by_cases hjk : j < k
          · rw [h₁.2.2.1 k j hjk, mul_zero]
          · have b8 : i < k := lt_of_le_of_ne (not_lt.mp hki) (Ne.symm hk.1)
            have b2 : k < j := lt_of_le_of_ne (not_lt.mp hjk) hk.2
            have b5 : k.val - i.val < d := by have : i.val < k.val := b8;have : k.val < j.val := b2;omega
            rw [ih (k.val - i.val) b5 i k b8 rfl, zero_mul]
      rw [b4, Finset.sum_pair (ne_of_lt hij), a0 i, one_mul]
    rw [a2] at h0;have c6 := h₁.2.2.2 i j hij;have c4 := h₂.2.2.2 i j hij;rw [<- b1 j] at c4
    have b6 : V.1 i j * H₁ j j = H₂ i j - H₁ i j := by linarith
    have c1 : |V.1 i j * H₁ j j| < H₁ j j := by
      rw [b6, abs_lt];constructor <;> linarith
    by_contra hne
    have c5 : 1 <= |V.1 i j| := Int.one_le_abs hne
    have b3 : 0 < H₁ j j := h₁.2.1 j;rw [abs_mul, abs_of_pos b3] at c1;nlinarith
 have b0 : V = 1 := by
  ext i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [a9 (j.val - i.val) i j hlt rfl];simp [ne_of_lt hlt]
  · rw [a0 i];simp
  · rw [a1 j i hgt];simp [ne_of_gt hgt]
 have b7 : U₁ = U₂ := by
  have : U₂⁻¹ * U₁ = 1 := b0
  calc
    U₁ = U₂ * (U₂⁻¹ * U₁) := by rw [<- mul_assoc, mul_inv_cancel, one_mul]
    _ = U₂ * 1 := by rw [this]
    _ = U₂ := mul_one U₂
 refine ⟨b7, ?_⟩
 rw [b0, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul] at a7;exact a7
noncomputable def T1 {n g : ℕ} (hg : 0 < g) :
  {H : Matrix (Fin n) (Fin n) ℤ // IsHNF g H} ≃ (d : {d : Fin n -> Fin (g + 1) // (∏ i : Fin n, (d i).val) = g}) × (∀ j : Fin n, Fin j.val -> Fin (d.1 j).val) where
 toFun H :=
  let d : Fin n -> Fin (g + 1) := fun i => ⟨(H.1 i i).toNat, by
     have a4 : ∏ k : Fin n, (H.1 k k).toNat = g := by
      have h1 : ((∏ k : Fin n, (H.1 k k).toNat : ℕ) : ℤ) = (g : ℤ) := by
       rw [Nat.cast_prod, <- H.2.1, I3 H.1 H.2.2.2.1]
       refine Finset.prod_congr rfl fun k _ => Int.toNat_of_nonneg (H.2.2.1 k).le
      exact_mod_cast h1
     have a2 : (H.1 i i).toNat ∣ ∏ k : Fin n, (H.1 k k).toNat := Finset.dvd_prod_of_mem (fun k : Fin n => (H.1 k k).toNat) (Finset.mem_univ i);rw [a4] at a2
     exact Nat.lt_succ_of_le (Nat.le_of_dvd hg a2)⟩
  have a1 : (∏ i : Fin n, (d i).val) = g := by
    have h1 : ((∏ k : Fin n, (H.1 k k).toNat : ℕ) : ℤ) = (g : ℤ) := by
     rw [Nat.cast_prod, <- H.2.1, I3 H.1 H.2.2.2.1]
     refine Finset.prod_congr rfl fun k _ => Int.toNat_of_nonneg (H.2.2.1 k).le
    exact_mod_cast h1
  ⟨⟨d, a1⟩, fun j i => ⟨(H.1 ⟨i.val, lt_trans i.isLt j.isLt⟩ j).toNat, by
     have a0 : (⟨i.val, lt_trans i.isLt j.isLt⟩ : Fin n) < j := i.isLt;have hb := H.2.2.2.2 _ j a0;have a3 := H.2.2.1 j;dsimp [d]
     omega⟩⟩
 invFun p :=
  let H : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    if h : i < j then ((p.2 j ⟨i.val, h⟩).val : ℤ)
    else if i = j then ((p.1.1 i).val : ℤ)
    else 0
  have a3 : ∀ i : Fin n, 0 < (p.1.1 i).val := by
    intro i
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have a6 : (∏ k : Fin n, (p.1.1 k).val) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0;rw [p.1.2] at a6;exact hg.ne' a6
  ⟨H, ⟨by
     rw [I3 H (fun i j hij => by
      have h1 : ¬ i < j := not_lt.mpr hij.le;have h2 : i ≠ j := ne_of_gt hij
      simp [H, h1, h2])]
     have a5 : ∀ i : Fin n, H i i = ((p.1.1 i).val : ℤ) := fun i => by
      simp [H]
     simp_rw [a5, <- Nat.cast_prod, p.1.2],
    fun i => by simp [H]; exact_mod_cast a3 i,
    fun i j hij => by
     have h1 : ¬ i < j := not_lt.mpr hij.le;have h2 : i ≠ j := ne_of_gt hij;simp [H, h1, h2],
    fun i j hij => by
     have a7 : ¬ j < j := lt_irrefl j;simp only [H, Matrix.of_apply, dif_pos hij, dif_neg a7, ite_true]
     exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (p.2 j ⟨i.val, hij⟩).isLt⟩⟩⟩
 left_inv H := by
  ext i j;simp only [Matrix.of_apply]
  rcases lt_trichotomy i j with a0 | rfl | hgt
  · rw [dif_pos a0];exact Int.toNat_of_nonneg (H.2.2.2.2 i j a0).1
  · rw [dif_neg (lt_irrefl i), if_pos rfl];exact Int.toNat_of_nonneg (H.2.2.1 i).le
  · rw [dif_neg (not_lt.mpr hgt.le), if_neg (ne_of_gt hgt)];exact (H.2.2.2.1 i j hgt).symm
 right_inv p := by
  rcases p with ⟨⟨d, hd⟩, f⟩
  dsimp only
  refine Sigma.ext (by ext i; simp) ?_
  refine Function.hfunext rfl fun j₁ j₂ hj => ?_
  subst hj
  refine Function.hfunext rfl fun i₁ i₂ hi => ?_
  subst hi;have a0 : (⟨i₁.val, lt_trans i₁.isLt j₁.isLt⟩ : Fin n) < j₁ := i₁.isLt
  refine (Fin.heq_ext_iff (by simp)).mpr ?_
  simp [a0]
lemma W8 (n g : ℕ) (hg : 0 < g) :
  letI : Fintype {H : Matrix (Fin n) (Fin n) ℤ // IsHNF g H} := Fintype.ofEquiv _ (T1 hg).symm
  Fintype.card {H : Matrix (Fin n) (Fin n) ℤ // IsHNF g H} = sublatticeCount n g := by
 let _inst : Fintype {H : Matrix (Fin n) (Fin n) ℤ // IsHNF g H} := Fintype.ofEquiv _ (T1 hg).symm;rw [Fintype.card_congr (T1 hg), Fintype.card_sigma];unfold sublatticeCount
 conv_rhs => rw [<- Finset.sum_coe_sort]
 have a0 : ∀ d : {d : Fin n -> Fin (g + 1) // (∏ i : Fin n, (d i).val) = g}, Fintype.card (∀ j : Fin n, Fin j.val -> Fin (d.1 j).val) = ∏ j : Fin n, (d.1 j).val ^ j.val := by
  intro d;rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
 simp_rw [a0]
 let e : {d : Fin n -> Fin (g + 1) // (∏ i : Fin n, (d i).val) = g} ≃
    ↥((Finset.univ : Finset (Fin n -> Fin (g + 1))).filter (fun d => (∏ i : Fin n, (d i).val) = g)) :=
  { toFun := fun d => ⟨d.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.2⟩⟩
    invFun := fun d => ⟨d.1, (Finset.mem_filter.mp d.2).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
 exact Fintype.sum_equiv e (fun d => ∏ j : Fin n, (d.1 j).val ^ j.val) (fun d => ∏ j : Fin n, (d.1 j).val ^ j.val) (fun _ => rfl)
lemma L5 {n m : ℕ} (B : Matrix (Fin n) (Fin (n + m)) ℝ) : (B * Bᵀ).det = ∑ i ∈ minorIndices n m, ((B.submatrix id i).det) ^ 2 := by
 classical
 have b6 : (B * Bᵀ).det = ∑ f : Fin n -> Fin (n + m), (B.submatrix id f).det * ∏ r : Fin n, B r (f r) := by
  rw [Matrix.det_apply];simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Fintype.prod_sum]
  have a8 : ∀ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∑ f : Fin n -> Fin (n + m), ∏ r : Fin n, B (σ r) (f r) * B r (f r) = ∑ f : Fin n -> Fin (n + m), ((Equiv.Perm.sign σ : ℝ) * ∏ r : Fin n, B (σ r) (f r)) * ∏ r : Fin n, B r (f r) := by
    intro σ;rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib, Units.smul_def, zsmul_eq_mul, mul_assoc]
  simp_rw [a8];rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [<- Finset.sum_mul, Matrix.det_apply];congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul]
 rw [b6]
 have a3 : ∀ f : Fin n -> Fin (n + m), ¬ Function.Injective f -> (B.submatrix id f).det * ∏ r : Fin n, B r (f r) = 0 := by
  intro f hf;unfold Function.Injective at hf
  push Not at hf
  obtain ⟨a, b, c1, c2⟩ := hf
  have a9 : (B.submatrix id f).det = 0 := Matrix.det_zero_of_column_eq c2 (fun r => by simp [c1])
  rw [a9, zero_mul]
 have b0 : ∑ f : Fin n -> Fin (n + m), (B.submatrix id f).det * ∏ r : Fin n, B r (f r) = ∑ f ∈ Finset.univ.filter (fun f : Fin n -> Fin (n + m) => Function.Injective f), (B.submatrix id f).det * ∏ r : Fin n, B r (f r) := by
  symm
  exact Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => a3 f (by simpa using hf)
 rw [b0]
 have : Finite (MinorIndex n m) := Finite.of_injective (fun i : MinorIndex n m => (i : Fin n -> Fin (n + m)))
    DFunLike.coe_injective
 let _instF : Fintype (MinorIndex n m) := Fintype.ofFinite (MinorIndex n m)
 have a4 : minorIndices n m = Finset.univ := by ext i; simp [minorIndices]
 rw [a4]
 let Ψ : MinorIndex n m × Equiv.Perm (Fin n) →
    {f : Fin n -> Fin (n + m) // Function.Injective f} :=
  fun ⟨i, σ⟩ => ⟨i ∘ σ, i.injective.comp σ.injective⟩
 have a5 : Function.Bijective Ψ := by
  constructor
  · rintro ⟨i₁, σ₁⟩ ⟨i₂, σ₂⟩ h
    have a1 : (i₁ : Fin n -> Fin (n + m)) ∘ σ₁ = i₂ ∘ σ₂ := congrArg Subtype.val h
    have b7 : Finset.univ.image i₁ = Finset.univ.image i₂ := by
      ext x;simp only [Finset.mem_image, Finset.mem_univ, true_and];constructor
      · rintro ⟨r, rfl⟩;have := congrFun a1 (σ₁.symm r);simp only [Function.comp_apply, Equiv.apply_symm_apply] at this;exact ⟨σ₂ (σ₁.symm r), this.symm⟩
      · rintro ⟨r, rfl⟩;have := congrFun a1 (σ₂.symm r);simp only [Function.comp_apply, Equiv.apply_symm_apply] at this;exact ⟨σ₁ (σ₂.symm r), this⟩
    have b1 : i₁ = i₂ := by
      have a0 : (Finset.univ.image i₁).card = n := by rw [Finset.card_image_of_injective _ i₁.injective, Finset.card_fin]
      have b9 := Finset.orderEmbOfFin_unique a0 (fun k => Finset.mem_image_of_mem i₁ (Finset.mem_univ k)) i₁.strictMono
      have c0 := Finset.orderEmbOfFin_unique a0 (fun k => by rw [b7]; exact Finset.mem_image_of_mem i₂ (Finset.mem_univ k)) i₂.strictMono
      ext r;exact congrArg Fin.val (congrFun (b9.trans c0.symm) r)
    subst b1
    have a7 : σ₁ = σ₂ := by ext r;exact congrArg Fin.val (i₁.injective (congrFun a1 r))
    subst a7;rfl
  · rintro ⟨f, hf⟩;obtain ⟨i, σ, b5, -⟩ := G5 B f hf;exact ⟨⟨i, σ⟩, Subtype.ext b5.symm⟩
 rw [<- Finset.sum_coe_sort]
 have a2 :
    ∑ f : {f : Fin n -> Fin (n + m) // Function.Injective f}, (B.submatrix id f.1).det * ∏ r : Fin n, B r (f.1 r) =
    ∑ f : (Finset.univ.filter (fun f : Fin n -> Fin (n + m) => Function.Injective f)), (B.submatrix id f.1).det * ∏ r : Fin n, B r (f.1 r) :=
  Fintype.sum_equiv
    { toFun := fun f => ⟨f.1, by simp [f.2]⟩
      invFun := fun f => ⟨f.1, (Finset.mem_filter.mp f.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun _ => rfl)
 rw [<- a2];have a6 := Fintype.sum_bijective Ψ a5 (fun p => (B.submatrix id (Ψ p).1).det * ∏ r : Fin n, B r ((Ψ p).1 r)) (fun f => (B.submatrix id f.1).det * ∏ r : Fin n, B r (f.1 r)) (fun _ => rfl);rw [<- a6, Fintype.sum_prod_type]
 refine Finset.sum_congr rfl fun i _ => ?_
 have b2 : ∀ σ : Equiv.Perm (Fin n), (B.submatrix id (i ∘ σ)).det * ∏ r : Fin n, B r (i (σ r)) = (B.submatrix id i).det * ((Equiv.Perm.sign σ : ℝ) * ∏ r : Fin n, (B.submatrix id i)ᵀ (σ r) r) := by
  intro σ
  have b8 : B.submatrix id (i ∘ σ) = (B.submatrix id i).submatrix id σ := by ext a b; rfl
  rw [b8, Matrix.det_permute']
  have b3 : ∏ r : Fin n, B r (i (σ r)) = ∏ r : Fin n, (B.submatrix id i)ᵀ (σ r) r := by
    refine Finset.prod_congr rfl fun r _ => rfl
  rw [b3];ring
 change ∑ σ : Equiv.Perm (Fin n), (B.submatrix id (i ∘ σ)).det * ∏ r : Fin n, B r (i (σ r)) = (B.submatrix id i).det ^ 2;simp_rw [b2, <- Finset.mul_sum]
 have b4 : ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin n, (B.submatrix id i)ᵀ (σ r) r = (B.submatrix id i).det := by
  rw [<- Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
 rw [b4, sq]
lemma W0 {n m : ℕ} (hn : 0 < n) (B : Matrix (Fin n) (Fin (n + m)) ℝ)
  {c : ℝ} (hc : 0 < c) (hdet : (B * Bᵀ).det = c ^ 2) :
  ∃ H : SLR n, ∀ U : M0 n, A3 (U * B) = c ^ ((1 : ℝ) / n) * A3 (U * H.1) := by
 let G : M0 n := B * Bᵀ
 have a1 : G.PosSemidef := by
  have h1 : G = B * (1 : Matrix (Fin (n + m)) (Fin (n + m)) ℝ) * Bᴴ := by simp [G, Matrix.mul_one]
  rw [h1]
  exact (Matrix.PosSemidef.one (R := ℝ)).mul_mul_conjTranspose_same B
 let K : M0 n := CFC.sqrt G;have a4 : K.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
 have a2 : Kᵀ = K := by ext i j;have h := congrFun (congrFun a4.isHermitian i) j;simpa [Matrix.conjTranspose] using h
 have a8 : 0 <= G := a1.nonneg
 have a3 : K * Kᵀ = G := by rw [a2];exact CFC.sqrt_mul_sqrt_self G
 have a5 : K.det = c := by
  have h1 : K.det = Real.sqrt G.det := by simpa [K] using a1.det_sqrt
  rw [h1, hdet, Real.sqrt_sq hc.le]
 let a0 : M0 n := (c ^ (-(1 : ℝ) / n)) • K
 have a6 : a0.det = 1 := by
  rw [Matrix.det_smul, Fintype.card_fin, a5];have b0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne';rw [<- Real.rpow_natCast, <- Real.rpow_mul hc.le]
  have a9 : -(1 : ℝ) / (n : ℝ) * (n : ℝ) = -1 := by field_simp [b0]
  rw [a9, Real.rpow_neg_one, inv_mul_cancel₀ hc.ne']
 refine ⟨⟨a0, a6⟩, fun U => ?_⟩
 have h1 : A3 (U * B) = A3 (U * K) := R3 a3.symm
 have a7 : K = c ^ ((1 : ℝ) / n) • a0 := by
  simp only [a0, smul_smul, <- Real.rpow_add hc]
  have : (1 : ℝ) / (n : ℝ) + -(1 : ℝ) / (n : ℝ) = 0 := by ring
  rw [this, Real.rpow_zero, one_smul]
 rw [h1, a7, Matrix.mul_smul, T6, abs_of_pos (Real.rpow_pos_of_pos hc _)]
theorem T2 {n m : ℕ} (hn : 0 < n) (p : MinorIndex n m -> ℤ) (hp : ∃ i, p i ≠ 0) (hA : ∃ A, HasMinors p A) :
  let g := (minorIndices n m).gcd (fun i => (p i).natAbs);let c := Real.sqrt (∑ i ∈ minorIndices n m, (p i : ℝ) ^ 2)
  0 < c ∧
  ∃ H : Fin (sublatticeCount n g) -> SLR n, ∀ r : ℝ, count p r = ∑ k : Fin (sublatticeCount n g), I7 (H k) (r / c ^ ((1 : ℝ) / n)) := by
 classical
 set g := (minorIndices n m).gcd (fun i => (p i).natAbs);set c := Real.sqrt (∑ i ∈ minorIndices n m, (p i : ℝ) ^ 2);obtain ⟨b8, c0⟩ := hp
 have a4 : 0 < ∑ i ∈ minorIndices n m, (p i : ℝ) ^ 2 := by
  have c9 : b8 ∈ minorIndices n m := by simp [minorIndices]
  have d0 : 0 < (p b8 : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr c0)
  exact lt_of_lt_of_le d0 (Finset.single_le_sum (f := fun i => (p i : ℝ) ^ 2) (fun _ _ => sq_nonneg _) c9)
 have a5 : 0 < c := Real.sqrt_pos.mpr a4;have a2 : 0 < c ^ ((1 : ℝ) / n) := Real.rpow_pos_of_pos a5 _;obtain ⟨a6, S, a3, c3⟩ := R9 ⟨b8, c0⟩ hA;let _instHNF : Fintype {H : Matrix (Fin n) (Fin n) ℤ // IsHNF g H} := Fintype.ofEquiv _ (T1 a6).symm
 have b2 : Fintype.card {H : Matrix (Fin n) (Fin n) ℤ // IsHNF g H} = sublatticeCount n g := W8 n g a6;let a0 : Fin (sublatticeCount n g) ≃ {H : Matrix (Fin n) (Fin n) ℤ // IsHNF g H} := (finCongr b2.symm).trans (Fintype.equivFin _).symm
 have b3 : ∀ k : Fin (sublatticeCount n g),
    ∃ Hk : SLR n, ∀ U : SLZ n, A3 (((U.1 * (a0 k).1 * S).map (Int.cast : ℤ -> ℝ))) = c ^ ((1 : ℝ) / n) * A3 ((A1 U).1 * Hk.1) := by
  intro k;let b4 : IntMatrix n m := (a0 k).1 * S;let a7 : Matrix (Fin n) (Fin (n + m)) ℝ := b4.map Int.cast;have a9 : HasMinors p b4 := (a3 b4).mpr ⟨(a0 k).1, (a0 k).2.1, rfl⟩
  have c1 : (a7 * a7ᵀ).det = c ^ 2 := by
    rw [L5, Real.sq_sqrt a4.le]
    refine Finset.sum_congr rfl fun i _ => ?_
    have d2 : a7.submatrix id i = (Int.castRingHom ℝ).mapMatrix (b4.submatrix id i) := by ext a b; rfl
    rw [d2, <- RingHom.map_det, a9 i];rfl
  obtain ⟨Hk, d3⟩ := W0 hn a7 a5 c1
  refine ⟨Hk, fun U => ?_⟩
  have c5 : (U.1 * (a0 k).1 * S).map (Int.cast : ℤ -> ℝ) = (A1 U).1 * a7 := by ext a b;simp only [Matrix.mul_assoc, b4, a7, A1, Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul];rfl
  rw [c5, d3 (A1 U).1]
 choose H hH using b3
 refine ⟨a5, H, fun r => ?_⟩
 let b5 : Set (IntMatrix n m) :=
  {A : IntMatrix n m | HasMinors p A /\ Real.sqrt (∑ i, ∑ j, (A i j : ℝ) ^ 2) <= r}
 let a1 : Fin (sublatticeCount n g) -> Set (SLZ n) := fun k =>
  {U : SLZ n | A3 ((A1 U).1 * (H k).1) <= r / c ^ ((1 : ℝ) / n)}
 let Φ : Fin (sublatticeCount n g) -> SLZ n -> IntMatrix n m := fun k U => U.1 * (a0 k).1 * S
 have a8 : ∀ k₁ k₂ U₁ U₂, Φ k₁ U₁ = Φ k₂ U₂ -> k₁ = k₂ /\ U₁ = U₂ := by intro k₁ k₂ U₁ U₂ heq;have hM : U₁.1 * (a0 k₁).1 = U₂.1 * (a0 k₂).1 := c3 heq;obtain ⟨hU, c8⟩ := W5 (a0 k₁).2 (a0 k₂).2 hM;exact ⟨a0.injective (Subtype.ext c8), hU⟩
 have b0 : b5 = ⋃ k : Fin (sublatticeCount n g), (Φ k) '' a1 k := by
  ext A;simp only [Set.mem_iUnion, Set.mem_image];constructor
  · intro b7
    obtain ⟨M, c4, rfl⟩ := (a3 A).mp b7.1;obtain ⟨U, b1, b6, rfl⟩ := V7 n a6 M c4;let k := a0.symm ⟨b1, b6⟩;have b9 : (a0 k).1 = b1 := congrArg Subtype.val (a0.apply_symm_apply ⟨b1, b6⟩)
    refine ⟨k, U, ?_, by simp [Φ, b9]⟩
    change A3 ((A1 U).1 * (H k).1) <= r / c ^ ((1 : ℝ) / n);rw [le_div_iff₀ a2, mul_comm, <- hH k U]
    have c6 : A3 ((U.1 * (a0 k).1 * S).map (Int.cast : ℤ -> ℝ)) = Real.sqrt (∑ i, ∑ j, ((U.1 * b1 * S) i j : ℝ) ^ 2) := by rw [b9]; rfl
    rw [c6];exact b7.2
  · rintro ⟨k, U, hU, rfl⟩
    refine ⟨(a3 _).mpr ⟨U.1 * (a0 k).1, by rw [Matrix.det_mul, U.2, one_mul, (a0 k).2.1], rfl⟩, ?_⟩
    change A3 ((U.1 * (a0 k).1 * S).map (Int.cast : ℤ -> ℝ)) <= r;rw [hH k U, <- le_div_iff₀' a2];exact hU
 have c7 : Pairwise (Disjoint on fun k : Fin (sublatticeCount n g) => (Φ k) '' a1 k) := by intro k₁ k₂ hne;change Disjoint ((Φ k₁) '' a1 k₁) ((Φ k₂) '' a1 k₂);rw [Set.disjoint_left];rintro A ⟨U₁, -, h1⟩ ⟨U₂, -, h2⟩;exact hne (a8 k₁ k₂ U₁ U₂ (h1.trans h2.symm)).1
 have d1 : ∀ k : Fin (sublatticeCount n g), ((Φ k) '' a1 k).Finite := fun k => (P2 (H k) _).image _;unfold count;change b5.ncard = _;rw [b0, Set.ncard_iUnion_of_finite d1 c7, finsum_eq_sum_of_fintype]
 refine Finset.sum_congr rfl fun k _ => ?_
 have c2 : Function.Injective (Φ k) := fun U₁ U₂ h => (a8 k k U₁ U₂ h).2;rw [Set.ncard_image_of_injective _ c2];simp only [I7, a1]
end
section
open scoped Matrix BigOperators ENNReal NNReal
open MeasureTheory Filter Topology Set
noncomputable def C2 (k : ℕ) : ℝ := 2 * Real.pi ^ ((k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2)
lemma I0 {k : ℕ} (hk : 0 < k) : 0 < C2 k := by
 unfold C2
 have h1 : (0 : ℝ) < (k : ℝ) / 2 := by positivity
 have h2 : 0 < Real.Gamma ((k : ℝ) / 2) := Real.Gamma_pos_of_pos h1;have h3 : 0 < Real.pi ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _;positivity
lemma P4 {k : ℕ} (hk : 0 < k) :
  C2 k / (k : ℝ) = Real.sqrt Real.pi ^ k / Real.Gamma ((k : ℝ) / 2 + 1) := by
 unfold C2;have a1 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
 have a0 : (k : ℝ) / 2 ≠ 0 := by positivity
 have a2 : Real.Gamma ((k : ℝ) / 2 + 1) = ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2) := Real.Gamma_add_one a0
 have a3 : Real.sqrt Real.pi ^ k = Real.pi ^ ((k : ℝ) / 2) := by rw [Real.sqrt_eq_rpow, <- Real.rpow_natCast, <- Real.rpow_mul Real.pi_pos.le];congr 1;ring
 rw [a2, a3];field_simp [a1]
lemma K8 (k : ℕ) (hk : 0 < k) {R : ℝ} (hR : 0 <= R) : (volume : Measure (Fin k -> ℝ)) {x : Fin k -> ℝ | Real.sqrt (∑ i : Fin k, (x i) ^ 2) <= R} = ENNReal.ofReal (Real.sqrt Real.pi ^ k / Real.Gamma ((k : ℝ) / 2 + 1) * R ^ k) := by
 have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩;have a0 := PiLp.volume_preserving_toLp (Fin k)
 have a2 : (WithLp.toLp 2 : (Fin k -> ℝ) -> EuclideanSpace ℝ (Fin k)) ⁻¹'
   Metric.closedBall 0 R =
   {x : Fin k -> ℝ | Real.sqrt (∑ i : Fin k, (x i) ^ 2) <= R} := by
  ext x;simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right];change ‖WithLp.toLp 2 x‖ <= R ↔ Real.sqrt (∑ i : Fin k, (x i) ^ 2) <= R;rw [EuclideanSpace.norm_eq];simp [Real.norm_eq_abs, sq_abs]
 rw [<- a2, a0.measure_preimage Metric.isClosed_closedBall.measurableSet.nullMeasurableSet, EuclideanSpace.volume_closedBall, Fintype.card_fin]
 have a1 : 0 <= Real.sqrt Real.pi ^ k / Real.Gamma ((k : ℝ) / 2 + 1) := by
  have h1 : 0 < Real.Gamma ((k : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity
 rw [<- ENNReal.ofReal_pow hR, <- ENNReal.ofReal_mul (pow_nonneg hR k), mul_comm]
lemma N6 (k : ℕ) (hk : 0 < k) {g : ℝ -> U0} (hg : Measurable g) :
  ∫⁻ x : Fin k -> ℝ, g (Real.sqrt (∑ i : Fin k, (x i) ^ 2)) = ENNReal.ofReal (C2 k) * ∫⁻ r in Set.Ioi (0 : ℝ), g r * ENNReal.ofReal (r ^ (k - 1)) := by
 let a0 : (Fin k -> ℝ) -> ℝ := fun x => Real.sqrt (∑ i : Fin k, (x i) ^ 2)
 have a1 : Measurable a0 := by unfold a0; fun_prop
 let ν : Measure ℝ := (volume : Measure (Fin k -> ℝ)).map a0;let μ : Measure ℝ := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun r => ENNReal.ofReal (C2 k * r ^ (k - 1)))
 have b0 : ∀ R : ℝ, ν (Set.Iic R) = μ (Set.Iic R) := by
  intro R
  rw [Measure.map_apply a1 measurableSet_Iic,
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  by_cases hR : R < 0
  · have a6 : a0 ⁻¹' Set.Iic R = ∅ := by
     ext x;simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le];exact hR.trans_le (Real.sqrt_nonneg _)
    have a7 : Set.Iic R ∩ Set.Ioi (0 : ℝ) = ∅ := by ext r;simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false];rintro ⟨h1, h2⟩;linarith
    rw [a6, a7, measure_empty, setLIntegral_empty]
  · push Not at hR
    have b4 := K8 k hk hR
    have a8 : a0 ⁻¹' Set.Iic R =
       {x : Fin k -> ℝ | Real.sqrt (∑ i : Fin k, (x i) ^ 2) <= R} := rfl
    rw [a8, b4]
    have a2 : Set.Iic R ∩ Set.Ioi (0 : ℝ) = Set.Ioc 0 R := by ext r; simp [and_comm]
    rw [a2]
    have a9 : ∫⁻ r in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (C2 k * r ^ (k - 1)) = ENNReal.ofReal (∫ r in (0 : ℝ)..R, C2 k * r ^ (k - 1)) := by
     rw [intervalIntegral.integral_of_le hR, <- ofReal_integral_eq_lintegral_ofReal]
     · exact ((continuous_const.mul (continuous_pow (k - 1))).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
     · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
       exact mul_nonneg (I0 hk).le (pow_nonneg hr.1.le _)
    rw [a9, intervalIntegral.integral_const_mul, integral_pow];have b3 : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have b1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast b3
    rw [b3, b1, zero_pow hk.ne', sub_zero]
    have b5 : C2 k * (R ^ k / (k : ℝ)) = Real.sqrt Real.pi ^ k / Real.Gamma ((k : ℝ) / 2 + 1) * R ^ k := by rw [<- P4 hk];ring
    rw [b5]
 have a4 : ν = μ := by
  have b2 : ∀ m : ℕ, ν.restrict (Set.Iic (m : ℝ)) = μ.restrict (Set.Iic (m : ℝ)) := by
    intro m
    have : IsFiniteMeasure (ν.restrict (Set.Iic (m : ℝ))) := by
     refine ⟨?_⟩
     rw [Measure.restrict_apply_univ, b0 (m : ℝ)];rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
     have a2 : Set.Iic (m : ℝ) ∩ Set.Ioi (0 : ℝ) = Set.Ioc 0 (m : ℝ) := by ext r; simp [and_comm]
     rw [a2]
     refine setLIntegral_lt_top_of_bddAbove (by simp) ⟨(Real.toNNReal (C2 k * (m : ℝ) ^ (k - 1))), ?_⟩
     rintro _ ⟨r, hr, rfl⟩;exact Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2 _) (I0 hk).le)
    refine Measure.ext_of_Iic _ _ fun a => ?_
    rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Iic, b0 (min a m)]
  ext s hs
  have b6 : (⋃ m : ℕ, s ∩ Set.Iic (m : ℝ)) = s := by ext r;simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iic];exact ⟨fun ⟨_, hr, _⟩ => hr, fun hr => ⟨Nat.ceil r, hr, Nat.le_ceil r⟩⟩
  have a5 : Monotone (fun m : ℕ => s ∩ Set.Iic (m : ℝ)) := fun a b hab => Set.inter_subset_inter_right s (Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hab));rw [<- b6, a5.measure_iUnion, a5.measure_iUnion];congr 1; ext m;have h := congrArg (fun ρ : Measure ℝ => ρ s) (b2 m);simpa [Measure.restrict_apply hs] using h
 have h1 : ∫⁻ x : Fin k -> ℝ, g (a0 x) = ∫⁻ r, g r ∂ν := (lintegral_map hg a1).symm
 rw [h1, a4, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]
 have a3 : Measurable (fun r : ℝ => g r * ENNReal.ofReal (r ^ (k - 1))) := hg.mul (by fun_prop)
 rw [<- lintegral_const_mul _ a3]
 refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
 change ENNReal.ofReal (C2 k * r ^ (k - 1)) * g r = ENNReal.ofReal (C2 k) * (g r * ENNReal.ofReal (r ^ (k - 1)));rw [ENNReal.ofReal_mul (I0 hk).le];ring
lemma N7 {n : ℕ} (c : Fin (n + 1) -> ℝ) (hc : c ≠ 0) :
   ∃ Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, Qᵀ * Q = 1 /\ Q * Qᵀ = 1 /\ |Q.det| = 1 /\ Q *ᵥ c = fun i => if i = 0 then Real.sqrt (∑ j, (c j) ^ 2) else 0 := by
 let r : ℝ := Real.sqrt (∑ j : Fin (n + 1), (c j) ^ 2)
 have a1 : 0 < ∑ j : Fin (n + 1), (c j) ^ 2 := by
   have b2 : ∃ j : Fin (n + 1), c j ≠ 0 := by
     by_contra h
     push Not at h
     exact hc (funext h)
   obtain ⟨b7, b5⟩ := b2
   exact lt_of_lt_of_le (sq_pos_of_ne_zero b5) (Finset.single_le_sum (f := fun j => (c j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b7))
 have a2 : 0 < r := Real.sqrt_pos.mpr a1;let v : Fin (n + 1) -> ℝ := fun i => c i / r;let a0 : Fin (n + 1) -> ℝ := fun i => if i = 0 then 1 else 0
 have a4 : ∑ i : Fin (n + 1), (v i) ^ 2 = 1 := by simp only [v, div_pow, <- Finset.sum_div];rw [show r ^ 2 = ∑ j : Fin (n + 1), (c j) ^ 2 from Real.sq_sqrt a1.le];exact div_self a1.ne'
 by_cases hve : v = a0
 · refine ⟨1, by simp, by simp, by simp, ?_⟩
   ext i;simp only [Matrix.one_mulVec];have hi : c i / r = if i = 0 then 1 else 0 := congrFun hve i
   by_cases hi0 : i = 0
   · simp only [hi0, ite_true] at hi ⊢;exact (div_eq_one_iff_eq a2.ne').mp hi
   · simp only [hi0, ite_false] at hi ⊢;exact (div_eq_zero_iff.mp hi).resolve_right a2.ne'
 · let w : Fin (n + 1) -> ℝ := fun i => v i - a0 i
   have a7 : 0 < ∑ i : Fin (n + 1), (w i) ^ 2 := by
     have b2 : ∃ i, w i ≠ 0 := by
       by_contra h; push Not at h
       exact hve (funext fun i => sub_eq_zero.mp (h i))
     obtain ⟨b8, b6⟩ := b2
     exact lt_of_lt_of_le (sq_pos_of_ne_zero b6) (Finset.single_le_sum (f := fun i => (w i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b8))
   let α : ℝ := 2 / ∑ i : Fin (n + 1), (w i) ^ 2;let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => (if i = j then 1 else 0) - α * w i * w j
   have a5 : Qᵀ = Q := by
     ext i j;simp only [Matrix.transpose_apply, Q, Matrix.of_apply]
     by_cases hij : i = j
     · subst hij; simp
     · simp [hij, Ne.symm hij]; ring
   have a6 : Q * Q = 1 := by
     ext i j;rw [Matrix.mul_apply]
     have a8 : ∀ k : Fin (n + 1), Q i k * Q k j = (if i = k then (if k = j then 1 else 0) else 0)
           - (if i = k then α * w k * w j else 0)
           - (if k = j then α * w i * w k else 0)
           + α ^ 2 * w i * w j * (w k) ^ 2 := by
       intro k;simp only [Q, Matrix.of_apply]
       by_cases hik : i = k
       · subst hik
         by_cases hkj : i = j <;> simp [hkj] <;> ring
       · by_cases hkj : k = j
         · subst hkj; simp [hik]; ring
         · simp [hik, hkj]; ring
     simp_rw [a8, Finset.sum_add_distrib, Finset.sum_sub_distrib, <- Finset.mul_sum]
     have h1 : ∑ k : Fin (n + 1), (if i = k then (if k = j then (1 : ℝ) else 0) else 0) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j := by
       rw [Finset.sum_eq_single i]
       · simp [Matrix.one_apply]
       · intro k _ hki; simp [hki.symm]
       · intro h; exact absurd (Finset.mem_univ i) h
     have h2 : ∑ k : Fin (n + 1), (if i = k then α * w k * w j else 0) = α * w i * w j := by
       rw [Finset.sum_eq_single i]
       · simp
       · intro k _ hki; simp [hki.symm]
       · intro h; exact absurd (Finset.mem_univ i) h
     have h3 : ∑ k : Fin (n + 1), (if k = j then α * w i * w k else 0) = α * w i * w j := by
       rw [Finset.sum_eq_single j]
       · simp
       · intro k _ hkj; simp [hkj]
       · intro h; exact absurd (Finset.mem_univ j) h
     rw [h1, h2, h3]
     have b9 : α ^ 2 * (∑ k : Fin (n + 1), (w k) ^ 2) = 2 * α := by simp only [α];field_simp [a7.ne']
     have h4 : α ^ 2 * w i * w j * ∑ k : Fin (n + 1), (w k) ^ 2 = 2 * (α * w i * w j) := by
       calc
         α ^ 2 * w i * w j * ∑ k : Fin (n + 1), (w k) ^ 2
            = (α ^ 2 * ∑ k : Fin (n + 1), (w k) ^ 2) * (w i * w j) := by ring
         _ = (2 * α) * (w i * w j) := by rw [b9]
         _ = 2 * (α * w i * w j) := by ring
     rw [h4];ring
   have b0 : Qᵀ * Q = 1 := by rw [a5, a6]
   have b3 : |Q.det| = 1 := by
     have c0 : Q.det ^ 2 = 1 := by rw [sq, <- Matrix.det_mul, a6, Matrix.det_one]
     rcases sq_eq_one_iff.mp c0 with h | h <;> simp [h]
   have a9 : ∑ j : Fin (n + 1), w j * v j = 1 - v 0 := by
     have h1 : ∀ j : Fin (n + 1), w j * v j = (v j) ^ 2 - (if j = 0 then v 0 else 0) := by
       intro j
       by_cases hj : j = 0
       · subst hj; simp [w, a0, sq]; ring
       · simp [w, a0, hj, sq]
     simp_rw [h1, Finset.sum_sub_distrib, a4]
     have h2 : ∑ j : Fin (n + 1), (if j = 0 then v 0 else 0) = v 0 := by
       rw [Finset.sum_eq_single 0]
       · simp
       · intro j _ hj; simp [hj]
       · intro h; exact absurd (Finset.mem_univ 0) h
     rw [h2]
   have a3 : ∑ j : Fin (n + 1), (w j) ^ 2 = 2 * (1 - v 0) := by
     have h1 : ∀ j : Fin (n + 1), (w j) ^ 2 = (v j) ^ 2 - 2 * (if j = 0 then v 0 else 0) + (if j = 0 then 1 else 0) := by
       intro j
       by_cases hj : j = 0
       · subst hj; simp [w, a0]; ring
       · simp [w, a0, hj]
     simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, a4, <- Finset.mul_sum]
     have h2 : ∑ j : Fin (n + 1), (if j = 0 then v 0 else 0) = v 0 := by
       rw [Finset.sum_eq_single 0]
       · simp
       · intro j _ hj; simp [hj]
       · intro h; exact absurd (Finset.mem_univ 0) h
     have h3 : ∑ j : Fin (n + 1), (if j = 0 then (1 : ℝ) else 0) = 1 := by
       rw [Finset.sum_eq_single 0]
       · simp
       · intro j _ hj; simp [hj]
       · intro h; exact absurd (Finset.mem_univ 0) h
     rw [h2, h3]; ring
   have c1 : Q *ᵥ v = a0 := by
     ext i;rw [Matrix.mulVec, dotProduct]
     have a8 : ∀ j : Fin (n + 1), Q i j * v j = (if i = j then v j else 0) - α * w i * (w j * v j) := by
       intro j;simp only [Q, Matrix.of_apply]
       by_cases hij : i = j <;> simp [hij] <;> ring
     simp_rw [a8, Finset.sum_sub_distrib, <- Finset.mul_sum]
     have h1 : ∑ j : Fin (n + 1), (if i = j then v j else 0) = v i := by
       rw [Finset.sum_eq_single i]
       · simp
       · intro j _ hji; simp [hji.symm]
       · intro h; exact absurd (Finset.mem_univ i) h
     rw [h1, a9]
     have b1 : α * (1 - v 0) = 1 := by
       simp only [α, a3]
       have c2 : 1 - v 0 ≠ 0 := by intro h0; rw [h0, mul_zero] at a3; linarith
       field_simp [c2]
     calc
       v i - α * w i * (1 - v 0) = v i - (α * (1 - v 0)) * w i := by ring
       _ = v i - 1 * w i := by rw [b1]
       _ = a0 i := by simp [w]
   refine ⟨Q, b0, by rw [a5, a6], b3, ?_⟩
   have b4 : c = r • v := by ext i; simp [v, mul_div_cancel₀ _ a2.ne']
   conv_lhs => rw [b4]
   rw [Matrix.mulVec_smul, c1];ext i
   by_cases hi : i = 0 <;> simp [a0, hi, r]
def D3 (n : ℕ) :
  Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ≃ₗ[ℝ] (Fin (n + 1) -> ℝ) × ((Fin n -> ℝ) × M0 n) where
 toFun M := (fun i => M i 0, (fun j => M 0 j.succ, M.submatrix Fin.succ Fin.succ))
 invFun p := Matrix.of fun i j => Fin.cases (p.1 i) (fun j' => Fin.cases (p.2.1 j') (fun i' => p.2.2 i' j') i) j
 left_inv M := by
  ext i j
  refine Fin.cases ?_ ?_ j
  · simp
  · intro j'
    refine Fin.cases ?_ ?_ i <;> simp
 right_inv p := by
  rcases p with ⟨c, y, M'⟩
  ext <;> simp
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
lemma Q1 (n : ℕ) :
  MeasurePreserving (D3 n) (A7 (n + 1) (n + 1)) ((volume : Measure (Fin (n + 1) -> ℝ)).prod ((volume : Measure (Fin n -> ℝ)).prod (A7 n n))) := by
 let a0 : (Fin (n + 1) × Fin (n + 1)) ≃ (Fin (n + 1) ⊕ (Fin n ⊕ (Fin n × Fin n))) :=
  { toFun := fun ⟨i, j⟩ => Fin.cases (Sum.inl i)
       (fun j' => Fin.cases (Sum.inr (Sum.inl j')) (fun i' => Sum.inr (Sum.inr (i', j'))) i) j
    invFun := fun s =>
     match s with
     | Sum.inl i => (i, 0)
     | Sum.inr (Sum.inl j') => (0, j'.succ)
     | Sum.inr (Sum.inr (i', j')) => (i'.succ, j'.succ)
    left_inv := fun ⟨i, j⟩ => by
     refine Fin.cases ?_ ?_ j
     · simp
     · intro j'
       refine Fin.cases ?_ ?_ i <;> simp
    right_inv := fun s => by
     rcases s with i | j' | ⟨i', j'⟩ <;> simp }
 let e1 : (Fin (n + 1) × Fin (n + 1) -> ℝ) ≃ᵐ (Fin (n + 1) ⊕ (Fin n ⊕ (Fin n × Fin n)) -> ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) a0;let e2 : (Fin (n + 1) ⊕ (Fin n ⊕ (Fin n × Fin n)) -> ℝ) ≃ᵐ (Fin (n + 1) -> ℝ) × (Fin n ⊕ (Fin n × Fin n) -> ℝ) := MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)
 let e3 : (Fin n ⊕ (Fin n × Fin n) -> ℝ) ≃ᵐ (Fin n -> ℝ) × (Fin n × Fin n -> ℝ) := MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ);have a6 : MeasurePreserving e1 volume volume := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) a0;have a7 : MeasurePreserving e2 volume volume := MeasureTheory.volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ)
 have a8 : MeasurePreserving e3 volume volume := MeasureTheory.volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ)
 have a2 : MeasurePreserving (Prod.map id e3) ((volume : Measure (Fin (n + 1) -> ℝ)).prod (volume : Measure (Fin n ⊕ (Fin n × Fin n) -> ℝ))) ((volume : Measure (Fin (n + 1) -> ℝ)).prod ((volume : Measure (Fin n -> ℝ)).prod (volume : Measure (Fin n × Fin n -> ℝ)))) := (MeasurePreserving.id volume).prod a8
 have a5 : MeasurePreserving (Prod.map id (Prod.map id (B5 n n))) ((volume : Measure (Fin (n + 1) -> ℝ)).prod ((volume : Measure (Fin n -> ℝ)).prod (volume : Measure (Fin n × Fin n -> ℝ)))) ((volume : Measure (Fin (n + 1) -> ℝ)).prod ((volume : Measure (Fin n -> ℝ)).prod (A7 n n))) := (MeasurePreserving.id volume).prod ((MeasurePreserving.id volume).prod (G2 n n))
 have a3 : (D3 n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ -> _) ∘ (B5 (n + 1) (n + 1)) = (Prod.map id (Prod.map id (B5 n n))) ∘ (Prod.map id e3) ∘ e2 ∘ e1 := by
  ext f
  · rfl
  · rfl
  · rfl
 have a1 : MeasurePreserving ((Prod.map id (Prod.map id (B5 n n))) ∘ (Prod.map id e3) ∘ e2 ∘ e1) (volume : Measure (Fin (n + 1) × Fin (n + 1) -> ℝ)) ((volume : Measure (Fin (n + 1) -> ℝ)).prod ((volume : Measure (Fin n -> ℝ)).prod (A7 n n))) := a5.comp (a2.comp (a7.comp a6));rw [<- a3] at a1
 have a4 : Measurable (D3 n) := (D3 n).toLinearMap.continuous_of_finiteDimensional.measurable
 refine ⟨a4, ?_⟩
 rw [A7, Measure.map_map a4 (C7 (n + 1) (n + 1)).measurable];exact a1.map_eq
instance instSigmaFiniteMatVolume (m n : ℕ) : SigmaFinite (A7 m n) := by
 let me : (Fin m × Fin n -> ℝ) ≃ᵐ Matrix (Fin m) (Fin n) ℝ :=
  { toEquiv := (B5 m n).toEquiv
    measurable_toFun := (C7 m n).measurable
    measurable_invFun := (H3 m n).measurable }
 change SigmaFinite ((volume : Measure (Fin m × Fin n -> ℝ)).map me);exact me.sigmaFinite_map
lemma L8 : ∀ (n : ℕ) (_hn : 0 < n) (Φ : ℝ -> ℝ -> U0) (_hΦ : Measurable (Function.uncurry Φ)), ∫⁻ M : M0 n, Φ (A6 M) |M.det| ∂(A7 n n) = ENNReal.ofReal (∏ k ∈ Finset.Icc 1 n, C2 k) * ∫⁻ u : Fin n -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), ENNReal.ofReal (∏ i : Fin n, (u i) ^ (n - 1 - i.val)) * ∫⁻ y : Fin (n * (n - 1) / 2) -> ℝ, Φ (∑ i : Fin n, (u i) ^ 2 + ∑ p : Fin (n * (n - 1) / 2), (y p) ^ 2) (∏ i : Fin n, u i)
 | 0, hn, _, _ => absurd hn (lt_irrefl 0)
 | 1, _, Φ, hΦ => by
    have g2 : Finset.Icc 1 1 = {1} := by decide
    rw [g2, Finset.prod_singleton]
    have d3 : C2 1 = 2 := by unfold C2;rw [Nat.cast_one, Real.Gamma_one_half_eq, <- Real.sqrt_eq_rpow];have h4 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne';field_simp [h4]
    rw [d3]
    have h5 : MeasurePreserving (fun x : Fin 1 -> ℝ => Matrix.of fun _ _ : Fin 1 => x 0)
        volume (A7 1 1) := by
      let d4 : Fin 1 ≃ (Fin 1 × Fin 1) :=
        { toFun := fun i => (i, 0)
          invFun := fun p => p.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨a, b⟩ => by fin_cases a; fin_cases b; rfl }
      let e : (Fin 1 -> ℝ) ≃ᵐ (Fin 1 × Fin 1 -> ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) d4;have h1 : MeasurePreserving e volume volume := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) d4
      have e5 : (fun x : Fin 1 -> ℝ => Matrix.of fun _ _ : Fin 1 => x 0) = (B5 1 1) ∘ e := by ext x i j; fin_cases i; fin_cases j; rfl
      rw [e5];exact (G2 1 1).comp h1
    have b5 : Measurable (fun M : Matrix (Fin 1) (Fin 1) ℝ => Φ (A6 M) |M.det|) := hΦ.comp (F0.measurable.prodMk continuous_id.matrix_det.abs.measurable)
    rw [<- h5.lintegral_comp b5]
    have g3 := N6 1 (by omega) (g := fun r => Φ (r ^ 2) r) (hΦ.comp ((measurable_id.pow_const 2).prodMk measurable_id))
    have c6 : (fun x : Fin 1 -> ℝ => Φ (A6 (Matrix.of fun _ _ : Fin 1 => x 0))
          |(Matrix.of fun _ _ : Fin 1 => x 0).det|) =
        (fun x : Fin 1 -> ℝ => Φ ((Real.sqrt (∑ i : Fin 1, (x i) ^ 2)) ^ 2) (Real.sqrt (∑ i : Fin 1, (x i) ^ 2))) := by
      ext x
      have h6 : Real.sqrt (∑ i : Fin 1, (x i) ^ 2) = |x 0| := by rw [Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
      have hf : A6 (Matrix.of fun _ _ : Fin 1 => x 0) = (x 0) ^ 2 := by simp [A6]
      have hd : |(Matrix.of fun _ _ : Fin 1 => x 0).det| = |x 0| := by simp
      rw [h6, hf, hd, sq_abs]
    rw [c6, g3, d3];congr 1
    have e6 : ∀ c : U0, (∫⁻ _ : Fin 0 -> ℝ, c) = c := fun c => by
      rw [lintegral_const]
      have e7 : (volume : Measure (Fin 0 -> ℝ)) Set.univ = 1 := by
        have h1 : (Set.univ : Set (Fin 0 -> ℝ)) = Set.pi Set.univ (fun _ => Set.univ) := by ext; simp
        rw [h1, MeasureTheory.volume_pi_pi];simp
      rw [e7, mul_one]
    have g4 : (Set.pi Set.univ (fun _ : Fin 1 => Set.Ioi (0 : ℝ))) = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioi (0 : ℝ) := by ext u; simp [MeasurableEquiv.funUnique]
    have e8 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ;rw [<- e8.setLIntegral_comp_preimage_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding (fun r => Φ (r ^ 2) r * ENNReal.ofReal (r ^ (1 - 1))) (Set.Ioi 0)];rw [<- g4]
    refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi) fun u _ => ?_
    change Φ ((u 0) ^ 2) (u 0) * ENNReal.ofReal ((u 0) ^ 0) = ENNReal.ofReal (∏ i : Fin 1, (u i) ^ (1 - 1 - i.val)) * ∫⁻ y : Fin 0 -> ℝ, Φ (∑ i : Fin 1, (u i) ^ 2 + ∑ p : Fin 0, (y p) ^ 2) (∏ i : Fin 1, u i);simp only [pow_zero, ENNReal.ofReal_one, mul_one, Fin.prod_univ_one, Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero, e6];simp
 | n + 2, _, Φ, hΦ => by
    have h7 := L8 (n + 1) (Nat.succ_pos n)
    have a6 : Measurable (fun M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ => Φ (A6 M) |M.det|) := hΦ.comp (F0.measurable.prodMk continuous_id.matrix_det.abs.measurable)
    let a0 := D3 (n + 1)
    let a8 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ ≃ᵐ (Fin (n + 2) -> ℝ) × ((Fin (n + 1) -> ℝ) × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
      { toEquiv := a0.toEquiv
        measurable_toFun := a0.toLinearMap.continuous_of_finiteDimensional.measurable
        measurable_invFun := a0.symm.toLinearMap.continuous_of_finiteDimensional.measurable }
    have b6 : MeasurePreserving a8 (A7 (n + 2) (n + 2)) ((volume : Measure (Fin (n + 2) -> ℝ)).prod ((volume : Measure (Fin (n + 1) -> ℝ)).prod (A7 (n + 1) (n + 1)))) := Q1 (n + 1)
    have b9 : MeasurePreserving a0.symm ((volume : Measure (Fin (n + 2) -> ℝ)).prod ((volume : Measure (Fin (n + 1) -> ℝ)).prod (A7 (n + 1) (n + 1)))) (A7 (n + 2) (n + 2)) := b6.symm a8
    have d5 :
        ∫⁻ M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ, Φ (A6 M) |M.det| ∂(A7 (n + 2) (n + 2)) =
        ∫⁻ c : Fin (n + 2) -> ℝ, ∫⁻ q : (Fin (n + 1) -> ℝ) × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, Φ (A6 (a0.symm (c, q))) |(a0.symm (c, q)).det| ∂((volume : Measure (Fin (n + 1) -> ℝ)).prod (A7 (n + 1) (n + 1))) := by
      rw [<- b9.lintegral_comp a6];exact lintegral_prod _ (a6.comp a0.symm.toLinearMap.continuous_of_finiteDimensional.measurable).aemeasurable
    rw [d5]
    have b7 : ∀ c : Fin (n + 2) -> ℝ, c ≠ 0 -> (∫⁻ q : (Fin (n + 1) -> ℝ) × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, Φ (A6 (a0.symm (c, q))) |(a0.symm (c, q)).det| ∂((volume : Measure (Fin (n + 1) -> ℝ)).prod (A7 (n + 1) (n + 1)))) = ∫⁻ y₀ : Fin (n + 1) -> ℝ, ∫⁻ M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, Φ (∑ i, (c i) ^ 2 + ∑ j, (y₀ j) ^ 2 + A6 M') (Real.sqrt (∑ i, (c i) ^ 2) * |M'.det|) ∂(A7 (n + 1) (n + 1)) := by
      intro c hc;obtain ⟨Q, b1, g1, b8, i0⟩ := N7 c hc
      let a1 : ((Fin (n + 1) -> ℝ) × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ≃ₗ[ℝ]
          Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ :=
        { toFun := fun p => Matrix.of fun i j => Fin.cases (p.1 j) (fun i' => p.2 i' j) i
          invFun := fun R => (fun j => R 0 j, R.submatrix Fin.succ id)
          left_inv := fun ⟨y₀, M'⟩ => by ext <;> simp
          right_inv := fun R => by ext i j; refine Fin.cases ?_ ?_ i <;> simp
          map_add' := fun _ _ => by ext i j; refine Fin.cases ?_ ?_ i <;> simp
          map_smul' := fun _ _ => by ext i j; refine Fin.cases ?_ ?_ i <;> simp }
      let c5 : Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ ≃ₗ[ℝ]
          Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ :=
        { toFun := fun R => Qᵀ * R
          invFun := fun R => Q * R
          left_inv := fun R => by dsimp only; rw [<- Matrix.mul_assoc, g1, Matrix.one_mul]
          right_inv := fun R => by dsimp only; rw [<- Matrix.mul_assoc, b1, Matrix.one_mul]
          map_add' := fun A B => Matrix.mul_add Qᵀ A B
          map_smul' := fun s A => Matrix.mul_smul Qᵀ s A }
      let L : ((Fin (n + 1) -> ℝ) × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ≃ₗ[ℝ] ((Fin (n + 1) -> ℝ) × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := a1.trans (c5.trans a1.symm)
      have e9 : MeasurePreserving L ((volume : Measure (Fin (n + 1) -> ℝ)).prod (A7 (n + 1) (n + 1))) ((volume : Measure (Fin (n + 1) -> ℝ)).prod (A7 (n + 1) (n + 1))) := by
        let a2 : (Fin (n + 2) × Fin (n + 1) -> ℝ) ≃ₗ[ℝ] ((Fin (n + 1) -> ℝ) × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := (B5 (n + 2) (n + 1)).trans a1.symm
        have c0 : MeasurePreserving a2 volume ((volume : Measure (Fin (n + 1) -> ℝ)).prod (A7 (n + 1) (n + 1))) := by
          let d6 : (Fin (n + 2) × Fin (n + 1)) ≃ (Fin (n + 1) ⊕ (Fin (n + 1) × Fin (n + 1))) :=
            { toFun := fun ⟨i, j⟩ => Fin.cases (Sum.inl j) (fun i' => Sum.inr (i', j)) i
              invFun := fun s => match s with
               | Sum.inl j => (0, j)
               | Sum.inr (i', j) => (i'.succ, j)
              left_inv := fun ⟨i, j⟩ => by refine Fin.cases ?_ ?_ i <;> simp
              right_inv := fun s => by rcases s with j | ⟨i', j⟩ <;> simp }
          let m1 := MeasurableEquiv.piCongrLeft (fun _ => ℝ) d6;let m2 := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (n + 1) ⊕ (Fin (n + 1) × Fin (n + 1)) => ℝ);have h1 := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) d6;have h2 := MeasureTheory.volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin (n + 1) ⊕ (Fin (n + 1) × Fin (n + 1)) => ℝ)
          have h3 := (MeasurePreserving.id (volume : Measure (Fin (n + 1) -> ℝ))).prod (G2 (n + 1) (n + 1))
          have g5 : (a2 : _ -> _) = (Prod.map id (B5 (n + 1) (n + 1))) ∘ m2 ∘ m1 := by
            ext f <;> rfl
          rw [g5];exact h3.comp (h2.comp h1)
        let F : (Fin (n + 2) × Fin (n + 1) -> ℝ) →ₗ[ℝ] (Fin (n + 2) × Fin (n + 1) -> ℝ) := (a2.symm.toLinearMap.comp L.toLinearMap).comp a2.toLinearMap
        have b2 : |LinearMap.det F| = 1 := by
          rw [<- LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin (n + 2) × Fin (n + 1)))]
          have g6 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin (n + 2) × Fin (n + 1))) (Pi.basisFun ℝ (Fin (n + 2) × Fin (n + 1))) F = Matrix.kroneckerMap (· * ·) Qᵀ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
            ext ⟨i, j⟩ ⟨k, l⟩
            have c1 : ∀ f : Fin (n + 2) × Fin (n + 1) -> ℝ, F f (i, j) = (Qᵀ * B5 (n + 2) (n + 1) f) i j := by intro f;simp [F, L, a2, c5];rfl
            rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, c1]
            change (Qᵀ * Matrix.of (fun i' j' => (Pi.single (M := fun _ : Fin (n + 2) × Fin (n + 1) => ℝ) (k, l) 1) (i', j'))) i j = Qᵀ i k * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) j l
            simp only [Matrix.mul_apply, Matrix.of_apply, Pi.single_apply, Prod.mk.injEq, Matrix.one_apply]
            by_cases hjl : j = l
            · subst hjl; simp [Finset.sum_ite_eq']
            · simp [hjl]
          rw [g6, Matrix.det_kronecker, Matrix.det_one, Matrix.det_transpose, one_pow, mul_one, abs_pow, b8, one_pow]
        have h8 : LinearMap.det F ≠ 0 := by intro h0; rw [h0, abs_zero] at b2; norm_num at b2
        have f0 : MeasurePreserving F volume volume := by
          have h1 := MeasureTheory.Measure.addHaar_preimage_linearMap (μ := (volume : Measure (Fin (n + 2) × Fin (n + 1) -> ℝ))) (f := F) h8
          refine ⟨F.continuous_of_finiteDimensional.measurable, ?_⟩
          ext s hs;rw [Measure.map_apply F.continuous_of_finiteDimensional.measurable hs, h1 s, abs_inv, b2];simp
        have f1 : (L : _ -> _) ∘ a2 = a2 ∘ F := by ext f <;> simp [F]
        have a9 : Measurable (L : _ -> _) := L.toLinearMap.continuous_of_finiteDimensional.measurable;have a4 : Measurable (a2 : _ -> _) := a2.toLinearMap.continuous_of_finiteDimensional.measurable
        refine ⟨a9, ?_⟩
        rw [<- c0.map_eq, Measure.map_map a9 a4, f1, <- Measure.map_map a4 F.continuous_of_finiteDimensional.measurable, f0.map_eq]
      have b0 : Measurable (fun q : (Fin (n + 1) -> ℝ) × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => Φ (A6 (a0.symm (c, q))) |(a0.symm (c, q)).det|) := a6.comp (a0.symm.toLinearMap.continuous_of_finiteDimensional.measurable.comp (measurable_const.prodMk measurable_id))
      rw [<- e9.lintegral_comp b0]
      rw [lintegral_prod (f := fun q : (Fin (n + 1) -> ℝ) × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => Φ (A6 (a0.symm (c, L q))) |(a0.symm (c, L q)).det|) (b0.comp L.toLinearMap.continuous_of_finiteDimensional.measurable).aemeasurable]
      refine lintegral_congr fun y₀ => lintegral_congr fun M' => ?_
      let M1 := a0.symm (c, L (y₀, M'));let M2 := a0.symm (fun i => if i = 0 then Real.sqrt (∑ j, (c j) ^ 2) else 0, (y₀, M'))
      have d7 : Q * M1 = M2 := by
        ext i j
        refine Fin.cases ?_ ?_ j
        · have c2 : (Q * M1) i 0 = (Q *ᵥ c) i := by
            simp [M1, a0, D3, Matrix.mul_apply, Matrix.mulVec, dotProduct]
          rw [c2, i0];simp [M2, a0, D3]
        · intro j'
          have c2 : (Q * M1) i j'.succ = (Q * (Qᵀ * a1 (y₀, M'))) i j' := by
            rw [Matrix.mul_apply, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 1;change a0.symm (c, L (y₀, M')) k j'.succ = (Qᵀ * a1 (y₀, M')) k j';have f2 : L (y₀, M') = a1.symm (Qᵀ * a1 (y₀, M')) := rfl;rw [f2]
            refine Fin.cases ?_ ?_ k <;> simp [a0, D3, a1]
          rw [c2, <- Matrix.mul_assoc, g1, Matrix.one_mul];simp [M2, a0, D3, a1]
      have c3 : A6 M1 = ∑ i, (c i) ^ 2 + ∑ j, (y₀ j) ^ 2 + A6 M' := by
        have h1 : A6 M1 = A6 (Q * M1) := by
          rw [E4, E4, Matrix.transpose_mul]
          calc
            (M1 * M1ᵀ).trace = ((Qᵀ * Q) * M1 * M1ᵀ).trace := by rw [b1, Matrix.one_mul]
            _ = (Qᵀ * (Q * M1 * M1ᵀ)).trace := by simp only [Matrix.mul_assoc]
            _ = (Q * M1 * M1ᵀ * Qᵀ).trace := Matrix.trace_mul_comm _ _
            _ = (Q * M1 * (M1ᵀ * Qᵀ)).trace := by simp only [Matrix.mul_assoc]
        rw [h1, d7];unfold A6
        have d8 : ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), (M2 i j) ^ 2 = (M2 0 0) ^ 2 + (∑ j : Fin (n + 1), (M2 0 j.succ) ^ 2) + ((∑ i : Fin (n + 1), (M2 i.succ 0) ^ 2) + ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (M2 i.succ j.succ) ^ 2) := by
          rw [Fin.sum_univ_succ];congr 1
          · exact Fin.sum_univ_succ _
          · rw [<- Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => Fin.sum_univ_succ _
        rw [d8]
        have d9 : (M2 0 0) ^ 2 = ∑ i, (c i) ^ 2 := by
          have a7 : M2 0 0 = Real.sqrt (∑ i, (c i) ^ 2) := by simp [M2, a0, D3]
          rw [a7, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        have f3 : ∑ i : Fin (n + 1), (M2 i.succ 0) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by
            simp [M2, a0, D3, Fin.succ_ne_zero i]
        have f4 : ∑ j : Fin (n + 1), (M2 0 j.succ) ^ 2 = ∑ j : Fin (n + 1), (y₀ j) ^ 2 := Finset.sum_congr rfl fun j _ => by simp [M2, a0, D3]
        have f5 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (M2 i.succ j.succ) ^ 2 = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (M' i j) ^ 2 := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            simp [M2, a0, D3]
        rw [d9, f4, f3, f5];ring
      have c7 : |M1.det| = Real.sqrt (∑ i, (c i) ^ 2) * |M'.det| := by
        have h1 : |M2.det| = |Q.det| * |M1.det| := by rw [<- d7, Matrix.det_mul, abs_mul]
        rw [b8, one_mul] at h1;rw [<- h1, Matrix.det_succ_column_zero];rw [Finset.sum_eq_single (0 : Fin (n + 2))]
        · have g7 : M2.submatrix Fin.succ Fin.succ = M' := by
            ext a b; simp [M2, a0, D3]
          have d9 : M2 0 0 = Real.sqrt (∑ i, (c i) ^ 2) := by simp [M2, a0, D3]
          rw [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, g7, d9, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        · intro i _ hi;obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi;simp [M2, a0, D3, Fin.succ_ne_zero i']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [c3, c7]
    have e0 : ∀ᵐ c : Fin (n + 2) -> ℝ, c ≠ 0 := by
      rw [ae_iff]
      have g8 : {c : Fin (n + 2) -> ℝ | ¬ c ≠ 0} = {0} := by ext c; simp
      rw [g8];exact measure_singleton 0
    rw [lintegral_congr_ae (e0.mono fun c hc => b7 c hc)]
    let G : ℝ -> U0 := fun r => ∫⁻ y₀ : Fin (n + 1) -> ℝ, ∫⁻ M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, Φ (r ^ 2 + ∑ j, (y₀ j) ^ 2 + A6 M') (r * |M'.det|) ∂(A7 (n + 1) (n + 1))
    have c8 : Measurable G := by
      change Measurable (fun r : ℝ => ∫⁻ y₀ : Fin (n + 1) -> ℝ, ∫⁻ M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, Φ (r ^ 2 + ∑ j, (y₀ j) ^ 2 + A6 M') (r * |M'.det|) ∂(A7 (n + 1) (n + 1)))
      refine Measurable.lintegral_prod_right' (f := fun p : ℝ × (Fin (n + 1) -> ℝ) => ∫⁻ M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, Φ (p.1 ^ 2 + ∑ j, (p.2 j) ^ 2 + A6 M') (p.1 * |M'.det|) ∂(A7 (n + 1) (n + 1))) ?_
      exact Measurable.lintegral_prod_right' (f := fun p : (ℝ × (Fin (n + 1) -> ℝ)) × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => Φ (p.1.1 ^ 2 + ∑ j, (p.1.2 j) ^ 2 + A6 p.2) (p.1.1 * |p.2.det|)) (hΦ.comp ((((measurable_fst.fst.pow_const 2).add (Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp measurable_fst.snd).pow_const 2)).add (F0.measurable.comp measurable_snd)).prodMk (measurable_fst.fst.mul (continuous_id.matrix_det.abs.measurable.comp measurable_snd))))
    have f6 : ∀ c : Fin (n + 2) -> ℝ, (∫⁻ y₀ : Fin (n + 1) -> ℝ, ∫⁻ M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, Φ (∑ i, (c i) ^ 2 + ∑ j, (y₀ j) ^ 2 + A6 M') (Real.sqrt (∑ i, (c i) ^ 2) * |M'.det|) ∂(A7 (n + 1) (n + 1))) = G (Real.sqrt (∑ i, (c i) ^ 2)) := by intro c;simp only [G, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp_rw [f6]
    rw [N6 (n + 2) (by omega) c8]
    have f7 : ∀ r : ℝ, 0 < r -> G r = ENNReal.ofReal (∏ k ∈ Finset.Icc 1 (n + 1), C2 k) * ∫⁻ y₀ : Fin (n + 1) -> ℝ, ∫⁻ u' : Fin (n + 1) -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), ENNReal.ofReal (∏ i : Fin (n + 1), (u' i) ^ (n - i.val)) * ∫⁻ y' : Fin ((n + 1) * n / 2) -> ℝ, Φ (r ^ 2 + ∑ j, (y₀ j) ^ 2 + (∑ i, (u' i) ^ 2 + ∑ p, (y' p) ^ 2)) (r * ∏ i : Fin (n + 1), u' i) := by
      intro r _;unfold G
      have f8 : ∀ y₀ : Fin (n + 1) -> ℝ, (∫⁻ M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, Φ (r ^ 2 + ∑ j, (y₀ j) ^ 2 + A6 M') (r * |M'.det|) ∂(A7 (n + 1) (n + 1))) = ENNReal.ofReal (∏ k ∈ Finset.Icc 1 (n + 1), C2 k) * ∫⁻ u' : Fin (n + 1) -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), ENNReal.ofReal (∏ i : Fin (n + 1), (u' i) ^ (n - i.val)) * ∫⁻ y' : Fin ((n + 1) * n / 2) -> ℝ, Φ (r ^ 2 + ∑ j, (y₀ j) ^ 2 + (∑ i, (u' i) ^ 2 + ∑ p, (y' p) ^ 2)) (r * ∏ i : Fin (n + 1), u' i) := by intro y₀;let Ψ : ℝ -> ℝ -> U0 := fun s d => Φ (r ^ 2 + ∑ j, (y₀ j) ^ 2 + s) (r * d);have h9 : Measurable (Function.uncurry Ψ) := hΦ.comp ((measurable_const.add measurable_fst).prodMk (measurable_const.mul measurable_snd));simpa [Ψ, Nat.add_sub_cancel] using h7 Ψ h9
      simp_rw [f8];rw [lintegral_const_mul]
      refine Measurable.lintegral_prod_right' (ν := volume.restrict (Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Ioi (0 : ℝ)))) (f := fun p : (Fin (n + 1) -> ℝ) × (Fin (n + 1) -> ℝ) => ENNReal.ofReal (∏ i : Fin (n + 1), (p.2 i) ^ (n - i.val)) * ∫⁻ y' : Fin ((n + 1) * n / 2) -> ℝ, Φ (r ^ 2 + ∑ j, (p.1 j) ^ 2 + (∑ i, (p.2 i) ^ 2 + ∑ q, (y' q) ^ 2)) (r * ∏ i : Fin (n + 1), p.2 i)) ?_
      refine (Measurable.ennreal_ofReal (Finset.measurable_prod _ fun i _ => ((measurable_pi_apply i).comp measurable_snd).pow_const _)).mul ?_
      exact Measurable.lintegral_prod_right' (f := fun p : ((Fin (n + 1) -> ℝ) × (Fin (n + 1) -> ℝ)) × (Fin ((n + 1) * n / 2) -> ℝ) => Φ (r ^ 2 + ∑ j, (p.1.1 j) ^ 2 + (∑ i, (p.1.2 i) ^ 2 + ∑ q, (p.2 q) ^ 2)) (r * ∏ i : Fin (n + 1), p.1.2 i)) (hΦ.comp ((((measurable_const.add (Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp measurable_fst.fst).pow_const 2)).add ((Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_fst.snd).pow_const 2).add (Finset.measurable_sum _ fun p _ => ((measurable_pi_apply p).comp measurable_snd).pow_const 2))).prodMk (measurable_const.mul (Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).comp measurable_fst.snd)))))
    have b3 : ∏ k ∈ Finset.Icc 1 (n + 2), C2 k = C2 (n + 2) * ∏ k ∈ Finset.Icc 1 (n + 1), C2 k := by
      rw [Finset.prod_Icc_succ_top (by omega), mul_comm]
    rw [b3, ENNReal.ofReal_mul (I0 (by omega)).le, mul_assoc]
    congr 1
    have c4 :
        ∫⁻ r in Set.Ioi (0 : ℝ), G r * ENNReal.ofReal (r ^ (n + 2 - 1)) =
        ENNReal.ofReal (∏ k ∈ Finset.Icc 1 (n + 1), C2 k) * ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n + 1)) * ∫⁻ u' : Fin (n + 1) -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), ENNReal.ofReal (∏ i : Fin (n + 1), (u' i) ^ (n - i.val)) * ∫⁻ y₀ : Fin (n + 1) -> ℝ, ∫⁻ y' : Fin ((n + 1) * n / 2) -> ℝ, Φ (r ^ 2 + ∑ i, (u' i) ^ 2 + (∑ j, (y₀ j) ^ 2 + ∑ p, (y' p) ^ 2)) (r * ∏ i : Fin (n + 1), u' i) := by
      rw [<- lintegral_const_mul]
      · refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        rw [f7 r hr]
        have f9 : (∫⁻ y₀ : Fin (n + 1) -> ℝ, ∫⁻ u' : Fin (n + 1) -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), ENNReal.ofReal (∏ i : Fin (n + 1), (u' i) ^ (n - i.val)) * ∫⁻ y' : Fin ((n + 1) * n / 2) -> ℝ, Φ (r ^ 2 + ∑ j, (y₀ j) ^ 2 + (∑ i, (u' i) ^ 2 + ∑ p, (y' p) ^ 2)) (r * ∏ i : Fin (n + 1), u' i)) = ∫⁻ u' : Fin (n + 1) -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), ENNReal.ofReal (∏ i : Fin (n + 1), (u' i) ^ (n - i.val)) * ∫⁻ y₀ : Fin (n + 1) -> ℝ, ∫⁻ y' : Fin ((n + 1) * n / 2) -> ℝ, Φ (r ^ 2 + ∑ i, (u' i) ^ 2 + (∑ j, (y₀ j) ^ 2 + ∑ p, (y' p) ^ 2)) (r * ∏ i : Fin (n + 1), u' i) := by
          rw [lintegral_lintegral_swap]
          · refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi) fun u' _ => ?_
            rw [lintegral_const_mul]
            · congr 1
              refine lintegral_congr fun y₀ => lintegral_congr fun y' => ?_
              congr 1; ring
            · exact Measurable.lintegral_prod_right' (f := fun p : (Fin (n + 1) -> ℝ) × (Fin ((n + 1) * n / 2) -> ℝ) => Φ (r ^ 2 + ∑ j, (p.1 j) ^ 2 + (∑ i, (u' i) ^ 2 + ∑ q, (p.2 q) ^ 2)) (r * ∏ i : Fin (n + 1), u' i)) (hΦ.comp (((measurable_const.add (Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp measurable_fst).pow_const 2)).add (measurable_const.add (Finset.measurable_sum _ fun p _ => ((measurable_pi_apply p).comp measurable_snd).pow_const 2))).prodMk measurable_const))
          · exact ((Measurable.ennreal_ofReal (Finset.measurable_prod _ fun i _ => ((measurable_pi_apply i).comp measurable_snd).pow_const _)).mul (Measurable.lintegral_prod_right' (f := fun p : ((Fin (n + 1) -> ℝ) × (Fin (n + 1) -> ℝ)) × (Fin ((n + 1) * n / 2) -> ℝ) => Φ (r ^ 2 + ∑ j, (p.1.1 j) ^ 2 + (∑ i, (p.1.2 i) ^ 2 + ∑ q, (p.2 q) ^ 2)) (r * ∏ i : Fin (n + 1), p.1.2 i)) (hΦ.comp ((((measurable_const.add (Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp measurable_fst.fst).pow_const 2)).add ((Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_fst.snd).pow_const 2).add (Finset.measurable_sum _ fun p _ => ((measurable_pi_apply p).comp measurable_snd).pow_const 2))).prodMk (measurable_const.mul (Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).comp measurable_fst.snd))))))).aemeasurable
        rw [f9];change _ * ENNReal.ofReal (r ^ (n + 1)) = _;ring
      · refine (Measurable.ennreal_ofReal (measurable_id.pow_const _)).mul ?_
        refine Measurable.lintegral_prod_right' (ν := volume.restrict (Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Ioi (0 : ℝ)))) (f := fun p : ℝ × (Fin (n + 1) -> ℝ) => ENNReal.ofReal (∏ i : Fin (n + 1), (p.2 i) ^ (n - i.val)) * ∫⁻ y₀ : Fin (n + 1) -> ℝ, ∫⁻ y' : Fin ((n + 1) * n / 2) -> ℝ, Φ (p.1 ^ 2 + ∑ i, (p.2 i) ^ 2 + (∑ j, (y₀ j) ^ 2 + ∑ q, (y' q) ^ 2)) (p.1 * ∏ i : Fin (n + 1), p.2 i)) ?_
        refine (Measurable.ennreal_ofReal (Finset.measurable_prod _ fun i _ => ((measurable_pi_apply i).comp measurable_snd).pow_const _)).mul ?_
        refine Measurable.lintegral_prod_right' (f := fun p : (ℝ × (Fin (n + 1) -> ℝ)) × (Fin (n + 1) -> ℝ) => ∫⁻ y' : Fin ((n + 1) * n / 2) -> ℝ, Φ (p.1.1 ^ 2 + ∑ i, (p.1.2 i) ^ 2 + (∑ j, (p.2 j) ^ 2 + ∑ q, (y' q) ^ 2)) (p.1.1 * ∏ i : Fin (n + 1), p.1.2 i)) ?_
        exact Measurable.lintegral_prod_right' (f := fun p : ((ℝ × (Fin (n + 1) -> ℝ)) × (Fin (n + 1) -> ℝ)) × (Fin ((n + 1) * n / 2) -> ℝ) => Φ (p.1.1.1 ^ 2 + ∑ i, (p.1.1.2 i) ^ 2 + (∑ j, (p.1.2 j) ^ 2 + ∑ q, (p.2 q) ^ 2)) (p.1.1.1 * ∏ i : Fin (n + 1), p.1.1.2 i)) (hΦ.comp ((((((measurable_fst.fst.fst.pow_const 2).add (Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_fst.fst.snd).pow_const 2)).add ((Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp measurable_fst.snd).pow_const 2).add (Finset.measurable_sum _ fun p _ => ((measurable_pi_apply p).comp measurable_snd).pow_const 2)))).prodMk (measurable_fst.fst.fst.mul (Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).comp measurable_fst.fst.snd)))))
    rw [c4];congr 1
    have a5 : (n + 1) + (n + 1) * n / 2 = (n + 2) * (n + 1) / 2 := by
      have h1 : (n + 2) * (n + 1) = 2 * (n + 1) + (n + 1) * n := by ring
      rw [h1, Nat.mul_add_div (by omega)]
    let ey : (Fin (n + 1) -> ℝ) × (Fin ((n + 1) * n / 2) -> ℝ) ≃ᵐ (Fin ((n + 2) * (n + 1) / 2) -> ℝ) := ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (n + 1) ⊕ Fin ((n + 1) * n / 2) => ℝ)).symm).trans (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finSumFinEquiv.trans (finCongr a5)))
    have e1 : MeasurePreserving ey volume volume := (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) _).comp (MeasureTheory.volume_measurePreserving_sumPiEquivProdPi _).symm
    have g0 : ∀ (r : ℝ) (u' : Fin (n + 1) -> ℝ), (∫⁻ y₀ : Fin (n + 1) -> ℝ, ∫⁻ y' : Fin ((n + 1) * n / 2) -> ℝ, Φ (r ^ 2 + ∑ i, (u' i) ^ 2 + (∑ j, (y₀ j) ^ 2 + ∑ p, (y' p) ^ 2)) (r * ∏ i : Fin (n + 1), u' i)) = ∫⁻ y : Fin ((n + 2) * (n + 1) / 2) -> ℝ, Φ (r ^ 2 + ∑ i, (u' i) ^ 2 + ∑ p, (y p) ^ 2) (r * ∏ i : Fin (n + 1), u' i) := by
      intro r u'
      rw [<- lintegral_prod (f := fun p : (Fin (n + 1) -> ℝ) × (Fin ((n + 1) * n / 2) -> ℝ) => Φ (r ^ 2 + ∑ i, (u' i) ^ 2 + (∑ j, (p.1 j) ^ 2 + ∑ q, (p.2 q) ^ 2)) (r * ∏ i : Fin (n + 1), u' i))]
      · rw [<- Measure.volume_eq_prod]
        have c9 : Measurable (fun y : Fin ((n + 2) * (n + 1) / 2) -> ℝ => Φ (r ^ 2 + ∑ i, (u' i) ^ 2 + ∑ p, (y p) ^ 2) (r * ∏ i : Fin (n + 1), u' i)) := hΦ.comp ((measurable_const.add (Finset.measurable_sum Finset.univ fun p _ => (measurable_pi_apply p).pow_const 2)).prodMk measurable_const);rw [<- e1.lintegral_comp c9]
        refine lintegral_congr fun ⟨y₀, y'⟩ => ?_
        congr 1
        have e2 : ∑ p : Fin ((n + 2) * (n + 1) / 2), (ey (y₀, y') p) ^ 2 = ∑ j : Fin (n + 1), (y₀ j) ^ 2 + ∑ p : Fin ((n + 1) * n / 2), (y' p) ^ 2 := by
          rw [<- Equiv.sum_comp (finSumFinEquiv.trans (finCongr a5)), Fintype.sum_sum_type];congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            have a7 : ey (y₀, y') ((finSumFinEquiv.trans (finCongr a5)) (Sum.inl j)) = y₀ j := by simp only [ey, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply];rfl
            rw [a7]
          · refine Finset.sum_congr rfl fun p _ => ?_
            have a7 : ey (y₀, y') ((finSumFinEquiv.trans (finCongr a5)) (Sum.inr p)) = y' p := by simp only [ey, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply];rfl
            rw [a7]
        rw [e2]
      · exact (hΦ.comp ((measurable_const.add ((Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp measurable_fst).pow_const 2).add (Finset.measurable_sum _ fun p _ => ((measurable_pi_apply p).comp measurable_snd).pow_const 2))).prodMk measurable_const)).aemeasurable
    simp_rw [g0];let eu : (Fin (n + 2) -> ℝ) ≃ᵐ ℝ × (Fin (n + 1) -> ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0;have e3 : MeasurePreserving eu volume volume := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
    have d0 : eu ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Ioi (0 : ℝ))) = Set.pi Set.univ (fun _ : Fin (n + 2) => Set.Ioi (0 : ℝ)) := by ext u;simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const, eu, MeasurableEquiv.piFinSuccAbove_apply];exact ⟨fun ⟨h0, hs⟩ i => Fin.cases h0 hs i, fun h => ⟨h 0, fun i => h i.succ⟩⟩
    let a3 : (Fin (n + 2) -> ℝ) -> U0 := fun u => ENNReal.ofReal (∏ i : Fin (n + 2), (u i) ^ (n + 2 - 1 - i.val)) * ∫⁻ y : Fin ((n + 2) * (n + 1) / 2) -> ℝ, Φ (∑ i : Fin (n + 2), (u i) ^ 2 + ∑ p : Fin ((n + 2) * (n + 1) / 2), (y p) ^ 2) (∏ i : Fin (n + 2), u i)
    have d1 : (∫⁻ u : Fin (n + 2) -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), a3 u) = ∫⁻ p : ℝ × (Fin (n + 1) -> ℝ) in Set.Ioi (0 : ℝ) ×ˢ Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), a3 (eu.symm p) := by rw [<- d0];have h1 := e3.setLIntegral_comp_preimage_emb eu.measurableEmbedding (fun p => a3 (eu.symm p)) (Set.Ioi (0 : ℝ) ×ˢ Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)));simp only [MeasurableEquiv.symm_apply_apply] at h1;exact h1
    change _ = ∫⁻ u : Fin (n + 2) -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), a3 u;rw [d1];change _ = ∫⁻ p : ℝ × (Fin (n + 1) -> ℝ), a3 (eu.symm p) ∂(((volume : Measure ℝ).prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ))));rw [<- Measure.prod_restrict, lintegral_prod]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [<- lintegral_const_mul]
      · refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi) fun u' _ => ?_
        have b4 : eu.symm (r, u') = Fin.cons r u' := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp [eu]
        have g9 : ENNReal.ofReal (r ^ (n + 1)) * ENNReal.ofReal (∏ i : Fin (n + 1), (u' i) ^ (n - i.val)) = ENNReal.ofReal (∏ i : Fin (n + 2), (eu.symm (r, u') i) ^ (n + 2 - 1 - i.val)) := by
          rw [<- ENNReal.ofReal_mul (pow_nonneg hr.le _)];congr 1
          conv_rhs => rw [b4, Fin.prod_univ_succ]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          simp
        have e4 : r ^ 2 + ∑ i : Fin (n + 1), (u' i) ^ 2 = ∑ i : Fin (n + 2), (eu.symm (r, u') i) ^ 2 := by
          conv_rhs => rw [b4, Fin.sum_univ_succ]
          simp
        have d2 : r * ∏ i : Fin (n + 1), u' i = ∏ i : Fin (n + 2), eu.symm (r, u') i := by
          conv_rhs => rw [b4, Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
        change ENNReal.ofReal (r ^ (n + 1)) * (ENNReal.ofReal (∏ i : Fin (n + 1), (u' i) ^ (n - i.val)) * _) = a3 (eu.symm (r, u'));simp only [a3];rw [<- mul_assoc, g9, e4, d2]
      · exact (Measurable.ennreal_ofReal (Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _)).mul (Measurable.lintegral_prod_right' (f := fun p : (Fin (n + 1) -> ℝ) × (Fin ((n + 2) * (n + 1) / 2) -> ℝ) => Φ (r ^ 2 + ∑ i, (p.1 i) ^ 2 + ∑ q, (p.2 q) ^ 2) (r * ∏ i : Fin (n + 1), p.1 i)) (hΦ.comp (((measurable_const.add (Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_fst).pow_const 2)).add (Finset.measurable_sum _ fun p _ => ((measurable_pi_apply p).comp measurable_snd).pow_const 2)).prodMk (measurable_const.mul (Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).comp measurable_fst)))))
    · exact ((Measurable.ennreal_ofReal (Finset.measurable_prod Finset.univ fun i _ => ((measurable_pi_apply i).comp eu.symm.measurable).pow_const _)).mul (Measurable.lintegral_prod_right' (f := fun p : (ℝ × (Fin (n + 1) -> ℝ)) × (Fin ((n + 2) * (n + 1) / 2) -> ℝ) => Φ (∑ i, (eu.symm p.1 i) ^ 2 + ∑ q, (p.2 q) ^ 2) (∏ i : Fin (n + 2), eu.symm p.1 i)) (hΦ.comp (((Finset.measurable_sum Finset.univ fun i _ => ((measurable_pi_apply i).comp (eu.symm.measurable.comp measurable_fst)).pow_const 2).add (Finset.measurable_sum Finset.univ fun q _ => ((measurable_pi_apply q).comp measurable_snd).pow_const 2)).prodMk (Finset.measurable_prod Finset.univ fun i _ => (measurable_pi_apply i).comp (eu.symm.measurable.comp measurable_fst)))))).aemeasurable
lemma Q9 {n : ℕ} (hn : 0 < n) (P : ℝ -> ℝ -> Prop) (hP : MeasurableSet {p : ℝ × ℝ | P p.1 p.2}) : (2 : U0) * A7 n n {M : M0 n |
      0 < M.det /\ P (A6 M) M.det} =
    A7 n n {M : M0 n |
      0 < |M.det| /\ P (A6 M) |M.det|} := by
 let a2 : Set (M0 n) :=
  {M | 0 < M.det /\ P (A6 M) M.det}
 let a3 : Set (M0 n) :=
  {M | M.det < 0 /\ P (A6 M) (-M.det)}
 let a6 : Set (M0 n) :=
  {M | 0 < |M.det| /\ P (A6 M) |M.det|}
 have b3 : Disjoint a2 a3 := by rw [Set.disjoint_left];intro M h1 h2;linarith [h1.1, h2.1]
 have b0 : a6 = a2 ∪ a3 := by
  ext M;simp only [a6, a2, a3, Set.mem_union]
  change (0 < |M.det| /\ P (A6 M) |M.det|) ↔ (0 < M.det /\ P (A6 M) M.det) \/ (M.det < 0 /\ P (A6 M) (-M.det))
  rcases lt_trichotomy M.det 0 with hlt | h0 | hgt
  · rw [abs_of_neg hlt]
    constructor
    · rintro ⟨_, h⟩; exact Or.inr ⟨hlt, h⟩
    · rintro (⟨h1, _⟩ | ⟨_, h⟩)
      · linarith
      · exact ⟨by linarith, h⟩
  · simp [h0]
  · rw [abs_of_pos hgt]
    constructor
    · rintro ⟨_, h⟩; exact Or.inl ⟨hgt, h⟩
    · rintro (⟨_, h⟩ | ⟨h1, _⟩)
      · exact ⟨hgt, h⟩
      · linarith
 have a4 : MeasurableSet a3 := by
  have h1 : MeasurableSet {M : M0 n | M.det < 0} := measurableSet_lt continuous_id.matrix_det.measurable measurable_const
  have h2 : MeasurableSet {M : M0 n | P (A6 M) (-M.det)} := hP.preimage (F0.measurable.prodMk continuous_id.matrix_det.neg.measurable)
  exact h1.inter h2
 let a0 : Fin n := ⟨0, hn⟩
 let R : M0 n ≃ₗ[ℝ] M0 n :=
  { toFun := fun M => Matrix.of fun i j => if i = a0 then -M i j else M i j
    invFun := fun M => Matrix.of fun i j => if i = a0 then -M i j else M i j
    left_inv := fun M => by ext i j; by_cases h : i = a0 <;> simp [h]
    right_inv := fun M => by ext i j; by_cases h : i = a0 <;> simp [h]
    map_add' := fun A B => by ext i j; by_cases h : i = a0 <;> simp [h]; ring
    map_smul' := fun c A => by ext i j; by_cases h : i = a0 <;> simp [h] }
 have b1 : R.toLinearMap.comp R.toLinearMap = LinearMap.id := by
  ext M i j; by_cases h : i = a0 <;> simp [R, h]
 have a1 : |LinearMap.det R.toLinearMap| = 1 := by
  have b9 : (LinearMap.det R.toLinearMap) ^ 2 = 1 := by rw [sq, <- LinearMap.det_comp, b1, LinearMap.det_id]
  rcases sq_eq_one_iff.mp b9 with h | h <;> simp [h]
 have b4 : MeasurePreserving R (A7 n n) (A7 n n) := by
  let e := B5 n n;let F : (Fin n × Fin n -> ℝ) →ₗ[ℝ] (Fin n × Fin n -> ℝ) := (e.symm.toLinearMap.comp R.toLinearMap).comp e.toLinearMap;have a7 : LinearMap.det F = LinearMap.det R.toLinearMap := LinearMap.det_conj R.toLinearMap e.symm
  have c0 : LinearMap.det F ≠ 0 := by rw [a7]; intro h0; rw [h0, abs_zero] at a1; norm_num at a1
  have b5 : MeasurePreserving F volume volume := by
    have h1 := MeasureTheory.Measure.addHaar_preimage_linearMap (μ := (volume : Measure (Fin n × Fin n -> ℝ))) (f := F) c0
    refine ⟨F.continuous_of_finiteDimensional.measurable, ?_⟩
    ext s hs;rw [Measure.map_apply F.continuous_of_finiteDimensional.measurable hs, h1 s, a7, abs_inv, a1];simp
  have b6 : (R : _ -> _) ∘ e = e ∘ F := by ext f i j; simp [F]
  have a5 : Measurable (R : _ -> _) := R.toLinearMap.continuous_of_finiteDimensional.measurable
  refine ⟨a5, ?_⟩
  rw [A7, Measure.map_map a5 (C7 n n).measurable, b6, <- Measure.map_map (C7 n n).measurable F.continuous_of_finiteDimensional.measurable, b5.map_eq]
 have b2 : ∀ M : M0 n, (R M).det = -M.det := by
  intro M
  have b7 : R M = M.updateRow a0 ((-1 : ℝ) • M a0) := by
    ext i j
    by_cases h : i = a0
    · subst h; simp [R]
    · simp [R, h]
  rw [b7, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, neg_one_mul]
 have a8 : ∀ M : M0 n, A6 (R M) = A6 M := by
  intro M;unfold A6
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = a0 <;> simp [R, h]
 have b8 : R ⁻¹' a3 = a2 := by ext M;simp only [Set.mem_preimage, a3, a2];change ((R M).det < 0 /\ P (A6 (R M)) (-(R M).det)) ↔ (0 < M.det /\ P (A6 M) M.det);rw [b2, a8, neg_neg, neg_lt_zero]
 have a9 : A7 n n a2 = A7 n n a3 := by rw [<- b8, b4.measure_preimage a4.nullMeasurableSet]
 change (2 : U0) * A7 n n a2 = A7 n n a6;rw [b0, measure_union b3 a4, <- a9, two_mul]
lemma Q2 {n : ℕ} (hn : 0 < n) {P : ℝ} (hP : 0 < P) (f : ℝ -> U0) :
  ∫⁻ t in Set.Ioi (0 : ℝ), f t = ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((n : ℝ) * s ^ (n - 1) / P) * f (s ^ n / P) := by
 let g : ℝ -> ℝ := fun s => s ^ n / P;let g' : ℝ -> ℝ := fun s => (n : ℝ) * s ^ (n - 1) / P
 have a2 : g '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext t;simp only [Set.mem_image, Set.mem_Ioi, g];constructor
  · rintro ⟨s, hs, rfl⟩; positivity
  · intro ht
    refine ⟨(P * t) ^ ((1 : ℝ) / n), Real.rpow_pos_of_pos (mul_pos hP ht) _, ?_⟩
    have a3 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne';rw [<- Real.rpow_natCast, <- Real.rpow_mul (mul_pos hP ht).le]
    have a0 : (1 : ℝ) / (n : ℝ) * (n : ℝ) = 1 := by field_simp [a3]
    rw [a0, Real.rpow_one, mul_div_cancel_left₀ _ hP.ne']
 have a4 : Set.InjOn g (Set.Ioi (0 : ℝ)) := by
  intro a ha b hb hab;simp only [Set.mem_Ioi, g] at ha hb hab;have a6 : a ^ n = b ^ n := (div_left_inj' hP.ne').mp hab
  have h1 : (a ^ n) ^ ((1 : ℝ) / n) = (b ^ n) ^ ((1 : ℝ) / n) := by rw [a6]
  have a3 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have a0 : (n : ℝ) * ((1 : ℝ) / (n : ℝ)) = 1 := by field_simp [a3]
  rw [<- Real.rpow_natCast, <- Real.rpow_mul ha.le, a0, Real.rpow_one, <- Real.rpow_natCast, <- Real.rpow_mul hb.le, a0, Real.rpow_one] at h1;exact h1
 have a1 : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt g (g' s) (Set.Ioi (0 : ℝ)) s := by intro s _;exact ((hasDerivAt_pow n s).div_const P).hasDerivWithinAt
 have a5 : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
 conv_lhs => rw [<- a2]
 rw [lintegral_image_eq_lintegral_abs_deriv_mul a5 a1 a4 f]
 refine setLIntegral_congr_fun a5 fun s hs => ?_
 have a8 : 0 < s := hs
 have a7 : 0 <= g' s := by simp only [g']; positivity
 rw [abs_of_nonneg a7]
lemma K0 {k : ℕ} {a : ℝ} (ha : 0 < a)
  {f : (Fin k -> ℝ) -> U0} (hf : Measurable f) :
  ∫⁻ u : Fin k -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), f u = ENNReal.ofReal (a ^ k) * ∫⁻ v : Fin k -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), f (a • v) := by
 let L : (Fin k -> ℝ) →ₗ[ℝ] (Fin k -> ℝ) := a • LinearMap.id
 have a0 : LinearMap.det L = a ^ k := by rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_pi, Fintype.card_fin]
 have a7 : LinearMap.det L ≠ 0 := by rw [a0]; exact pow_ne_zero k ha.ne'
 have a2 : L ⁻¹' Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)) = Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)) := by ext v;simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioi, L, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul];exact forall_congr' fun i => ⟨fun h => pos_of_mul_pos_right h ha.le, fun h => mul_pos ha h⟩
 have a5 : Measure.map L (volume : Measure (Fin k -> ℝ)) = ENNReal.ofReal (a ^ k)⁻¹ • (volume : Measure (Fin k -> ℝ)) := by have h1 := MeasureTheory.Measure.addHaar_preimage_linearMap (μ := (volume : Measure (Fin k -> ℝ))) (f := L) a7;ext s hs;rw [Measure.map_apply L.continuous_of_finiteDimensional.measurable hs, Measure.smul_apply, smul_eq_mul, h1 s, a0, abs_inv, abs_of_pos (pow_pos ha k)]
 have a1 : Measurable (L : (Fin k -> ℝ) -> (Fin k -> ℝ)) := L.continuous_of_finiteDimensional.measurable;have h1 : ∫⁻ u : Fin k -> ℝ, Set.indicator (Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ))) f u ∂(Measure.map L volume) = ∫⁻ v : Fin k -> ℝ, Set.indicator (Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ))) f (L v) := lintegral_map (hf.indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)) a1
 rw [a5, lintegral_smul_measure, smul_eq_mul, lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] at h1
 have a6 : ∀ v : Fin k -> ℝ, Set.indicator (Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ))) f (L v) = Set.indicator (Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ))) (fun v => f (a • v)) v := by
  intro v
  by_cases hv : v ∈ Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ))
  · have a3 : L v ∈ Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)) := by rwa [<- a2] at hv
    rw [Set.indicator_of_mem hv, Set.indicator_of_mem a3]; rfl
  · have a3 : L v ∉ Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)) := by rwa [<- a2] at hv
    rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem a3]
 simp_rw [a6, lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] at h1;have a4 := congrArg (fun x => ENNReal.ofReal (a ^ k) * x) h1;rw [<- mul_assoc, <- ENNReal.ofReal_mul (pow_nonneg ha.le k), mul_inv_cancel₀ (pow_ne_zero k ha.ne'), ENNReal.ofReal_one, one_mul] at a4;exact a4
lemma S0 {n : ℕ} (hn : 2 <= n) {R : ℝ} (hR : 0 < R) :
  let a0 := n * (n - 1) / 2;let a2 := Real.sqrt Real.pi ^ a0 / Real.Gamma ((a0 : ℝ) / 2 + 1)
  A0 n (D1 R) = ENNReal.ofReal (R ^ (n * (n - 1))) * ENNReal.ofReal ((1 / 2 : ℝ) * (∏ k ∈ Finset.Icc 1 n, C2 k) * a2) * ∫⁻ v : Fin (n - 1) -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), ENNReal.ofReal ((∏ i : Fin (n - 1), (v i) ^ (n - 2 - i.val)) * (max (0 : ℝ) (1 - ∑ i : Fin (n - 1), (v i) ^ 2 - 1 / (R ^ (2 * n) * (∏ i : Fin (n - 1), v i) ^ 2))) ^ ((a0 : ℝ) / 2)) := by
 dsimp only
 have a4 : 0 < n := by omega
 set a0 := n * (n - 1) / 2
 have e5 : 0 < a0 := by
  have h1 : 2 <= n * (n - 1) := by
    have : 1 <= n - 1 := by omega
    nlinarith
  omega
 have j0 : 2 * a0 = n * (n - 1) := by
  have c5 : Even (n * (n - 1)) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by simp; ring⟩
  rcases c5 with ⟨k, hk⟩
  have : a0 = k := by simp [a0, hk]; omega
  omega
 set a2 := Real.sqrt Real.pi ^ a0 / Real.Gamma ((a0 : ℝ) / 2 + 1)
 have j9 : 0 < a2 := by
  have h1 : 0 < Real.Gamma ((a0 : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity
 have c6 : MeasurableSet (D1 (n := n) R) := (E0 R).isClosed.measurableSet;rw [G4 c6, H9 a4];let P : ℝ -> ℝ -> Prop := fun s d => d <= 1 /\ s <= R ^ 2 * d ^ ((2 : ℝ) / n)
 have b1 : MeasurableSet {p : ℝ × ℝ | P p.1 p.2} := (measurableSet_le measurable_snd measurable_const).inter (measurableSet_le measurable_fst (measurable_const.mul (measurable_snd.pow_const _)))
 have e6 : {M : M0 n |
    ∃ t ∈ Set.Ioc (0 : ℝ) 1, ∃ X ∈ D1 R, M = t • X.1} =
    {M : M0 n | 0 < M.det /\ P (A6 M) M.det} := by
  ext M;change (∃ t ∈ Set.Ioc (0 : ℝ) 1, ∃ X ∈ D1 R, M = t • X.1) ↔ (0 < M.det /\ M.det <= 1 /\ A6 M <= R ^ 2 * M.det ^ ((2 : ℝ) / n));constructor
  · rintro ⟨t, ⟨g0, h4⟩, X, hX, rfl⟩
    have e7 : (t • X.1).det = t ^ n := by rw [Matrix.det_smul, Fintype.card_fin, X.2, mul_one]
    have j1 : (t ^ n) ^ ((2 : ℝ) / n) = t ^ 2 := by
      have h3 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a4.ne';rw [<- Real.rpow_natCast, <- Real.rpow_mul g0.le]
      have b6 : (n : ℝ) * ((2 : ℝ) / (n : ℝ)) = 2 := by field_simp [h3]
      rw [b6, Real.rpow_two]
    refine ⟨by rw [e7]; positivity, by rw [e7]; exact pow_le_one₀ g0.le h4, ?_⟩
    rw [e7, j1, N2];have f9 : A6 X.1 <= R ^ 2 := (N1 hR.le).mp hX;nlinarith [sq_nonneg t]
  · rintro ⟨hpos, hle, hsq⟩
    let t : ℝ := M.det ^ ((1 : ℝ) / n);have g0 : 0 < t := Real.rpow_pos_of_pos hpos _
    have h4 : t <= 1 := Real.rpow_le_one hpos.le hle (by positivity)
    let X : SLR n := B8 M
    have g1 : M = t • X.1 := by
      ext i j;rw [C4 a4 hpos, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, <- mul_assoc];simp only [t, <- Real.rpow_add hpos]
      have : (1 : ℝ) / (n : ℝ) + -(1 : ℝ) / (n : ℝ) = 0 := by ring
      rw [this, Real.rpow_zero, one_mul]
    refine ⟨t, ⟨g0, h4⟩, X, ?_, g1⟩
    change A3 X.1 <= R;rw [N1 hR.le]
    have f9 : A6 M = t ^ 2 * A6 X.1 := by
      conv_lhs => rw [g1]
      exact N2 t X.1
    have k1 : t ^ 2 = M.det ^ ((2 : ℝ) / n) := by simp only [t, <- Real.rpow_two, <- Real.rpow_mul hpos.le];congr 1; ring
    rw [f9, k1] at hsq;have k0 : 0 < M.det ^ ((2 : ℝ) / n) := Real.rpow_pos_of_pos hpos _;nlinarith
 rw [e6];have i3 := Q9 a4 P b1
 have d5 : A7 n n {M | 0 < M.det /\ P (A6 M) M.det} = ENNReal.ofReal (1 / 2 : ℝ) * A7 n n {M | 0 < |M.det| /\ P (A6 M) |M.det|} := by
  rw [<- i3, <- mul_assoc]
  have h2 : ENNReal.ofReal (1 / 2 : ℝ) * (2 : U0) = 1 := by
    rw [show (2 : U0) = ENNReal.ofReal 2 by norm_num, <- ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [h2, one_mul]
 rw [d5]
 let Φ : ℝ -> ℝ -> U0 := fun s d => Set.indicator {p : ℝ × ℝ | 0 < p.2 /\ P p.1 p.2} (fun _ => (1 : U0)) (s, d)
 have e8 : Measurable (Function.uncurry Φ) := measurable_const.indicator ((measurableSet_lt measurable_const measurable_snd).inter b1)
 have d6 : A7 n n {M | 0 < |M.det| /\ P (A6 M) |M.det|} = ∫⁻ M : M0 n, Φ (A6 M) |M.det| ∂(A7 n n) := by
  have d7 : MeasurableSet {M : M0 n | 0 < |M.det| /\ P (A6 M) |M.det|} := ((measurableSet_lt measurable_const measurable_snd).inter b1).preimage (F0.measurable.prodMk continuous_id.matrix_det.abs.measurable)
  rw [<- lintegral_indicator_one d7]
  refine lintegral_congr fun M => ?_
  by_cases hM : 0 < |M.det| /\ P (A6 M) |M.det|
  · rw [Set.indicator_of_mem (show M ∈ {M : M0 n | 0 < |M.det| /\ P (A6 M) |M.det|} from hM)]
    exact (Set.indicator_of_mem (show (A6 M, |M.det|) ∈ {p : ℝ × ℝ | 0 < p.2 /\ P p.1 p.2} from hM) (fun _ => (1 : U0))).symm
  · rw [Set.indicator_of_notMem (show M ∉ {M : M0 n | 0 < |M.det| /\ P (A6 M) |M.det|} from hM)]
    exact (Set.indicator_of_notMem (show (A6 M, |M.det|) ∉ {p : ℝ × ℝ | 0 < p.2 /\ P p.1 p.2} from hM) (fun _ => (1 : U0))).symm
 rw [d6, L8 n a4 Φ e8]
 have g2 : ∀ u : Fin n -> ℝ, u ∈ Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)) -> (∫⁻ y : Fin a0 -> ℝ, Φ (∑ i : Fin n, (u i) ^ 2 + ∑ p : Fin a0, (y p) ^ 2) (∏ i : Fin n, u i)) = Set.indicator {u : Fin n -> ℝ | ∏ i : Fin n, u i <= 1} (fun u => ENNReal.ofReal (a2 * (max (0 : ℝ) (R ^ 2 * (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) - ∑ i : Fin n, (u i) ^ 2)) ^ ((a0 : ℝ) / 2))) u := by
  intro u hu;have h5 : ∀ i : Fin n, 0 < u i := fun i => hu i (Set.mem_univ i);have d8 : 0 < ∏ i : Fin n, u i := Finset.prod_pos fun i _ => h5 i
  by_cases hle : ∏ i : Fin n, u i <= 1
  · rw [Set.indicator_of_mem (show u ∈ {u : Fin n -> ℝ | ∏ i : Fin n, u i <= 1} from hle)]
    set a : ℝ := R ^ 2 * (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) - ∑ i : Fin n, (u i) ^ 2
    by_cases ha : 0 <= a
    · have g3 : (fun y : Fin a0 -> ℝ => Φ (∑ i : Fin n, (u i) ^ 2 + ∑ p : Fin a0, (y p) ^ 2) (∏ i : Fin n, u i)) = Set.indicator {y : Fin a0 -> ℝ | Real.sqrt (∑ p : Fin a0, (y p) ^ 2) <= Real.sqrt a} 1 := by
        ext y
        have h6 : (0 < ∏ i : Fin n, u i /\ ∏ i : Fin n, u i <= 1 /\ ∑ i : Fin n, (u i) ^ 2 + ∑ p : Fin a0, (y p) ^ 2 <= R ^ 2 * (∏ i : Fin n, u i) ^ ((2 : ℝ) / n)) ↔ Real.sqrt (∑ p : Fin a0, (y p) ^ 2) <= Real.sqrt a := by
          rw [Real.sqrt_le_sqrt_iff ha];simp only [a, d8, hle, true_and];constructor <;> intro h <;> linarith
        by_cases hy : Real.sqrt (∑ p : Fin a0, (y p) ^ 2) <= Real.sqrt a
        · have h1 : (∑ i : Fin n, (u i) ^ 2 + ∑ p : Fin a0, (y p) ^ 2, ∏ i : Fin n, u i) ∈
            {p : ℝ × ℝ | 0 < p.2 /\ P p.1 p.2} := h6.mpr hy
          rw [Set.indicator_of_mem (show y ∈ {y : Fin a0 -> ℝ | Real.sqrt (∑ p : Fin a0, (y p) ^ 2) <= Real.sqrt a} from hy)]
          exact Set.indicator_of_mem h1 _
        · have h1 : (∑ i : Fin n, (u i) ^ 2 + ∑ p : Fin a0, (y p) ^ 2, ∏ i : Fin n, u i) ∉
            {p : ℝ × ℝ | 0 < p.2 /\ P p.1 p.2} := fun h => hy (h6.mp h)
          rw [Set.indicator_of_notMem (show y ∉ {y : Fin a0 -> ℝ | Real.sqrt (∑ p : Fin a0, (y p) ^ 2) <= Real.sqrt a} from hy)]
          exact Set.indicator_of_notMem h1 _
      have b7 : MeasurableSet {y : Fin a0 -> ℝ | Real.sqrt (∑ p : Fin a0, (y p) ^ 2) <= Real.sqrt a} := measurableSet_le ((Finset.measurable_sum Finset.univ fun p _ => (measurable_pi_apply p).pow_const 2).sqrt)
          measurable_const
      rw [g3, lintegral_indicator_one b7, K8 a0 e5 (Real.sqrt_nonneg a)];rw [max_eq_right ha];congr 1
      have d9 : Real.sqrt a ^ a0 = a ^ ((a0 : ℝ) / 2) := by rw [Real.sqrt_eq_rpow, <- Real.rpow_natCast, <- Real.rpow_mul ha];congr 1; ring
      rw [d9]
    · push Not at ha
      have c7 : ∀ y : Fin a0 -> ℝ, Φ (∑ i : Fin n, (u i) ^ 2 + ∑ p : Fin a0, (y p) ^ 2) (∏ i : Fin n, u i) = 0 := by
        intro y
        have e9 : (∑ i : Fin n, (u i) ^ 2 + ∑ p : Fin a0, (y p) ^ 2, ∏ i : Fin n, u i) ∉
           {p : ℝ × ℝ | 0 < p.2 /\ P p.1 p.2} := by
          rintro ⟨_, _, hle_y⟩;have k4 : 0 <= ∑ p : Fin a0, (y p) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _;linarith
        simp [Φ, Set.indicator_of_notMem e9]
      simp_rw [c7, lintegral_zero]
      rw [max_eq_left ha.le, Real.zero_rpow (by positivity), mul_zero, ENNReal.ofReal_zero]
  · rw [Set.indicator_of_notMem (show u ∉ {u : Fin n -> ℝ | ∏ i : Fin n, u i <= 1} from hle)]
    have c7 : ∀ y : Fin a0 -> ℝ, Φ (∑ i : Fin n, (u i) ^ 2 + ∑ p : Fin a0, (y p) ^ 2) (∏ i : Fin n, u i) = 0 := by
      intro y
      have e9 : (∑ i : Fin n, (u i) ^ 2 + ∑ p : Fin a0, (y p) ^ 2, ∏ i : Fin n, u i) ∉
          {p : ℝ × ℝ | 0 < p.2 /\ P p.1 p.2} := fun h => hle h.2.1
      simp [Φ, Set.indicator_of_notMem e9]
    simp_rw [c7, lintegral_zero]
 have a7 : n - 1 + 1 = n := Nat.sub_add_cancel a4;let a3 : (Fin n -> ℝ) ≃ᵐ ℝ × (Fin (n - 1) -> ℝ) := (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr a7)).symm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last (n - 1)))
 have f0 : MeasurePreserving a3 volume volume := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last (n - 1))).comp (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) (finCongr a7)).symm
 have e0 : a3 ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ Set.pi Set.univ (fun _ : Fin (n - 1) => Set.Ioi (0 : ℝ))) = Set.pi Set.univ (fun _ : Fin n => Set.Ioi (0 : ℝ)) := by
  ext u;simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioi, a3, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_apply];constructor
  · rintro ⟨d1, hinit⟩ i
    by_cases hi : i.val < n - 1
    · have := hinit ⟨i.val, hi⟩;simpa [MeasurableEquiv.piCongrLeft, Fin.init_def] using this
    · have j2 : i = Fin.cast a7 (Fin.last (n - 1)) := by ext; simp; omega
      rw [j2];simpa [MeasurableEquiv.piCongrLeft] using d1
  · intro h
    refine ⟨?_, fun j => ?_⟩
    · simpa [MeasurableEquiv.piCongrLeft] using h _
    · simpa [MeasurableEquiv.piCongrLeft, Fin.init_def] using h (Fin.cast a7 j.castSucc)
 let a1 : (Fin n -> ℝ) -> U0 := fun u => ENNReal.ofReal (∏ i : Fin n, (u i) ^ (n - 1 - i.val)) * Set.indicator {u : Fin n -> ℝ | ∏ i : Fin n, u i <= 1} (fun u => ENNReal.ofReal (a2 * (max (0 : ℝ) (R ^ 2 * (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) - ∑ i : Fin n, (u i) ^ 2)) ^ ((a0 : ℝ) / 2))) u
 have f1 : (∫⁻ u : Fin n -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), ENNReal.ofReal (∏ i : Fin n, (u i) ^ (n - 1 - i.val)) * ∫⁻ y : Fin a0 -> ℝ, Φ (∑ i : Fin n, (u i) ^ 2 + ∑ p : Fin a0, (y p) ^ 2) (∏ i : Fin n, u i)) = ∫⁻ u : Fin n -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), a1 u := setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi) fun u hu => by
    simp only [a1, g2 u hu]
 have c8 : Measurable a1 := by
  refine (Measurable.ennreal_ofReal (Finset.measurable_prod Finset.univ fun i _ => (measurable_pi_apply i).pow_const _)).mul ?_
  refine (Measurable.ennreal_ofReal (measurable_const.mul ((measurable_const.max ((measurable_const.mul ((Finset.measurable_prod Finset.univ fun i _ => measurable_pi_apply i).pow_const _)).sub (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).pow_const 2))).pow_const _))).indicator ?_
  exact measurableSet_le (Finset.measurable_prod Finset.univ fun i _ => measurable_pi_apply i) measurable_const
 have f2 : (∫⁻ u : Fin n -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), a1 u) = ∫⁻ u' : Fin (n - 1) -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), ∫⁻ t in Set.Ioi (0 : ℝ), a1 (a3.symm (t, u')) := by
  rw [<- e0];have h1 := f0.setLIntegral_comp_preimage_emb a3.measurableEmbedding (fun p => a1 (a3.symm p)) (Set.Ioi (0 : ℝ) ×ˢ Set.pi Set.univ (fun _ : Fin (n - 1) => Set.Ioi (0 : ℝ)));simp only [MeasurableEquiv.symm_apply_apply] at h1;rw [h1]
  change ∫⁻ p : ℝ × (Fin (n - 1) -> ℝ), a1 (a3.symm p) ∂(((volume : Measure ℝ).prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)))) = _;rw [<- Measure.prod_restrict, lintegral_prod_symm];exact (c8.comp a3.symm.measurable).aemeasurable
 change (n : U0) * (ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (∏ k ∈ Finset.Icc 1 n, C2 k) * ∫⁻ u : Fin n -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), ENNReal.ofReal (∏ i : Fin n, (u i) ^ (n - 1 - i.val)) * ∫⁻ y : Fin a0 -> ℝ, Φ (∑ i : Fin n, (u i) ^ 2 + ∑ p : Fin a0, (y p) ^ 2) (∏ i : Fin n, u i))) = _;rw [f1, f2]
 have a5 : ∀ (t : ℝ) (u' : Fin (n - 1) -> ℝ) (i : Fin (n - 1)), a3.symm (t, u') ((finCongr a7) i.castSucc) = u' i := by intro t u' i;simp [a3, MeasurableEquiv.piCongrLeft, Fin.snocEquiv, -finCongr_apply, Equiv.piCongrLeft_apply_apply]
 have a8 : ∀ (t : ℝ) (u' : Fin (n - 1) -> ℝ), a3.symm (t, u') ((finCongr a7) (Fin.last (n - 1))) = t := by intro t u';simp [a3, MeasurableEquiv.piCongrLeft, Fin.snocEquiv, -finCongr_apply, Equiv.piCongrLeft_apply_apply]
 have a9 : ∀ (t : ℝ) (u' : Fin (n - 1) -> ℝ), ∏ i : Fin n, a3.symm (t, u') i = (∏ i : Fin (n - 1), u' i) * t := by
  intro t u';rw [<- Equiv.prod_comp (finCongr a7), Fin.prod_univ_castSucc];congr 1
  · refine Finset.prod_congr rfl fun i _ => a5 t u' i
  · exact a8 t u'
 have c9 : ∀ (t : ℝ) (u' : Fin (n - 1) -> ℝ), ∑ i : Fin n, (a3.symm (t, u') i) ^ 2 = (∑ i : Fin (n - 1), (u' i) ^ 2) + t ^ 2 := by
  intro t u';rw [<- Equiv.sum_comp (finCongr a7), Fin.sum_univ_castSucc];congr 1
  · refine Finset.sum_congr rfl fun i _ => by rw [a5]
  · rw [a8]
 have d0 : ∀ (t : ℝ) (u' : Fin (n - 1) -> ℝ), ∏ i : Fin n, (a3.symm (t, u') i) ^ (n - 1 - i.val) = ∏ i : Fin (n - 1), (u' i) ^ (n - 1 - i.val) := by
  intro t u';rw [<- Equiv.prod_comp (finCongr a7), Fin.prod_univ_castSucc]
  have d1 : n - 1 - ((finCongr a7) (Fin.last (n - 1))).val = 0 := by simp
  rw [d1, pow_zero, mul_one]
  refine Finset.prod_congr rfl fun i _ => by
    rw [a5];simp
 have f3 : ∀ u' : Fin (n - 1) -> ℝ, u' ∈ Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)) -> (∫⁻ t in Set.Ioi (0 : ℝ), a1 (a3.symm (t, u'))) = ENNReal.ofReal ((n : ℝ) * a2) * ∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (n - 1) * (∏ i : Fin (n - 1), (u' i) ^ (n - 2 - i.val)) * (max (0 : ℝ) (R ^ 2 * s ^ 2 - ∑ i : Fin (n - 1), (u' i) ^ 2 - s ^ (2 * n) / (∏ i : Fin (n - 1), u' i) ^ 2)) ^ ((a0 : ℝ) / 2)) := by
  intro u' hu';have b2 : ∀ i : Fin (n - 1), 0 < u' i := fun i => hu' i (Set.mem_univ i);set P : ℝ := ∏ i : Fin (n - 1), u' i;have b8 : 0 < P := Finset.prod_pos fun i _ => b2 i;rw [Q2 a4 b8]
  have f4 : (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((n : ℝ) * s ^ (n - 1) / P) * a1 (a3.symm (s ^ n / P, u'))) = ∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((n : ℝ) * s ^ (n - 1) / P) * a1 (a3.symm (s ^ n / P, u')) := by
    have h7 : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun s hs => hs.1
    symm
    rw [<- lintegral_indicator measurableSet_Ioc, <- lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun s => ?_
    by_cases e1 : 0 < s
    · by_cases hs1 : s <= 1
      · simp [Set.indicator_of_mem, e1, hs1]
      · push Not at hs1
        have j3 : ¬ ∏ i : Fin n, a3.symm (s ^ n / P, u') i <= 1 := by rw [a9, mul_div_cancel₀ _ b8.ne', not_le];exact one_lt_pow₀ hs1 a4.ne'
        rw [Set.indicator_of_notMem (show s ∉ Set.Ioc (0 : ℝ) 1 from fun h => hs1.not_ge h.2), Set.indicator_of_mem (show s ∈ Set.Ioi (0 : ℝ) from e1)]
        simp only [a1, Set.indicator_of_notMem (show a3.symm (s ^ n / P, u') ∉ {u : Fin n -> ℝ | ∏ i : Fin n, u i <= 1} from j3), mul_zero]
    · simp [Set.indicator_of_notMem (show s ∉ Set.Ioi (0 : ℝ) from e1), Set.indicator_of_notMem (show s ∉ Set.Ioc (0 : ℝ) 1 from fun h => e1 h.1)]
  rw [f4]
  have g4 : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ (n - 1) * (∏ i : Fin (n - 1), (u' i) ^ (n - 2 - i.val)) * (max (0 : ℝ) (R ^ 2 * s ^ 2 - ∑ i : Fin (n - 1), (u' i) ^ 2 - s ^ (2 * n) / P ^ 2)) ^ ((a0 : ℝ) / 2))) := by fun_prop
  rw [<- lintegral_const_mul _ g4]
  refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  have c2 : ∏ i : Fin n, a3.symm (s ^ n / P, u') i = s ^ n := by rw [a9, mul_div_cancel₀ _ b8.ne']
  have j4 : ∏ i : Fin n, a3.symm (s ^ n / P, u') i <= 1 := by rw [c2]; exact pow_le_one₀ hs.1.le hs.2
  simp only [a1, Set.indicator_of_mem (show a3.symm (s ^ n / P, u') ∈ {u : Fin n -> ℝ | ∏ i : Fin n, u i <= 1} from j4), c2, d0, c9]
  have h8 : (s ^ n) ^ ((2 : ℝ) / n) = s ^ 2 := by
    have h3 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a4.ne';rw [<- Real.rpow_natCast, <- Real.rpow_mul hs.1.le]
    have b6 : (n : ℝ) * ((2 : ℝ) / (n : ℝ)) = 2 := by field_simp [h3]
    rw [b6, Real.rpow_two]
  rw [h8]
  have f5 : (∏ i : Fin (n - 1), (u' i) ^ (n - 1 - i.val)) / P = ∏ i : Fin (n - 1), (u' i) ^ (n - 2 - i.val) := by
    simp only [P, <- Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : n - 1 - i.val = (n - 2 - i.val) + 1 := by omega
    rw [hi, pow_succ, mul_div_cancel_right₀ _ (b2 i).ne']
  have e1 : 0 < s := hs.1
  have h9 : 0 <= (n : ℝ) * s ^ (n - 1) / P := by positivity
  have j5 : 0 <= ∏ i : Fin (n - 1), (u' i) ^ (n - 1 - i.val) := Finset.prod_nonneg fun i _ => pow_nonneg (b2 i).le _
  have j6 : 0 <= (n : ℝ) * a2 := by positivity
  rw [<- mul_assoc, <- ENNReal.ofReal_mul h9, <- ENNReal.ofReal_mul (mul_nonneg h9 j5), <- ENNReal.ofReal_mul j6];congr 1
  have g5 : (s ^ n / P) ^ 2 = s ^ (2 * n) / P ^ 2 := by rw [div_pow, <- pow_mul, mul_comm n 2]
  have g6 : R ^ 2 * s ^ 2 - ((∑ i : Fin (n - 1), (u' i) ^ 2) + (s ^ n / P) ^ 2) = R ^ 2 * s ^ 2 - ∑ i : Fin (n - 1), (u' i) ^ 2 - s ^ (2 * n) / P ^ 2 := by rw [g5]; ring
  rw [g6]
  have g7 : ((n : ℝ) * s ^ (n - 1) / P * (∏ i : Fin (n - 1), (u' i) ^ (n - 1 - i.val))) * a2 = (n : ℝ) * a2 * (s ^ (n - 1) * ∏ i : Fin (n - 1), (u' i) ^ (n - 2 - i.val)) := by rw [<- f5];ring
  calc
    ((n : ℝ) * s ^ (n - 1) / P * ∏ i : Fin (n - 1), (u' i) ^ (n - 1 - i.val)) * (a2 * (max 0 (R ^ 2 * s ^ 2 - ∑ i : Fin (n - 1), (u' i) ^ 2 - s ^ (2 * n) / P ^ 2)) ^ ((a0 : ℝ) / 2))
        = (((n : ℝ) * s ^ (n - 1) / P * ∏ i : Fin (n - 1), (u' i) ^ (n - 1 - i.val)) * a2) * (max 0 (R ^ 2 * s ^ 2 - ∑ i : Fin (n - 1), (u' i) ^ 2 - s ^ (2 * n) / P ^ 2)) ^ ((a0 : ℝ) / 2) := by ring
    _ = ((n : ℝ) * a2 * (s ^ (n - 1) * ∏ i : Fin (n - 1), (u' i) ^ (n - 2 - i.val))) * (max 0 (R ^ 2 * s ^ 2 - ∑ i : Fin (n - 1), (u' i) ^ 2 - s ^ (2 * n) / P ^ 2)) ^ ((a0 : ℝ) / 2) := by rw [g7]
    _ = (n : ℝ) * a2 * (s ^ (n - 1) * (∏ i : Fin (n - 1), (u' i) ^ (n - 2 - i.val)) * (max 0 (R ^ 2 * s ^ 2 - ∑ i : Fin (n - 1), (u' i) ^ 2 - s ^ (2 * n) / P ^ 2)) ^ ((a0 : ℝ) / 2)) := by ring
 rw [setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi) f3]
 have b0 : Measurable (fun p : (Fin (n - 1) -> ℝ) × ℝ => ENNReal.ofReal (p.2 ^ (n - 1) * (∏ i : Fin (n - 1), (p.1 i) ^ (n - 2 - i.val)) * (max (0 : ℝ) (R ^ 2 * p.2 ^ 2 - ∑ i : Fin (n - 1), (p.1 i) ^ 2 - p.2 ^ (2 * n) / (∏ i : Fin (n - 1), p.1 i) ^ 2)) ^ ((a0 : ℝ) / 2))) := by
  refine Measurable.ennreal_ofReal ?_
  refine ((measurable_snd.pow_const _).mul (Finset.measurable_prod Finset.univ fun i _ => ((measurable_pi_apply i).comp measurable_fst).pow_const _)).mul ?_
  refine (measurable_const.max (((measurable_const.mul (measurable_snd.pow_const 2)).sub (Finset.measurable_sum Finset.univ fun i _ => ((measurable_pi_apply i).comp measurable_fst).pow_const 2)).sub ((measurable_snd.pow_const _).div ((Finset.measurable_prod Finset.univ fun i _ => (measurable_pi_apply i).comp measurable_fst).pow_const 2)))).pow_const _
 rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' b0)];rw [lintegral_lintegral_swap b0.aemeasurable];let a6 : U0 := ∫⁻ v : Fin (n - 1) -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), ENNReal.ofReal ((∏ i : Fin (n - 1), (v i) ^ (n - 2 - i.val)) * (max (0 : ℝ) (1 - ∑ i : Fin (n - 1), (v i) ^ 2 - 1 / (R ^ (2 * n) * (∏ i : Fin (n - 1), v i) ^ 2))) ^ ((a0 : ℝ) / 2))
 have f6 : ∑ i : Fin (n - 1), (n - 2 - i.val) = (n - 1) * (n - 2) / 2 := by
  have h1 : 2 * ∑ i : Fin (n - 1), (n - 2 - i.val) = (n - 1) * (n - 2) := by
    have j7 : ∑ i : Fin (n - 1), (n - 2 - i.val) = ∑ i : Fin (n - 1), i.val := by
      refine Fintype.sum_equiv (Fin.revPerm) _ _ fun i => ?_
      simp only [Fin.revPerm_apply, Fin.val_rev];omega
    rw [j7, Fin.sum_univ_eq_sum_range (fun x => x)];have k2 := Finset.sum_range_id_mul_two (n - 1)
    have h7 : n - 1 - 1 = n - 2 := by omega
    rw [h7] at k2;linarith
  omega
 have d2 : (n - 1) + (n - 1) * (n - 2) / 2 + a0 = n * (n - 1) := by
  have h2 : 2 * ((n - 1) * (n - 2) / 2) = (n - 1) * (n - 2) := by
    have c5 : Even ((n - 1) * (n - 2)) := by
      rcases Nat.even_or_odd (n - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (n - 2), by rw [hk]; ring⟩
      · have : n - 2 = 2 * k := by omega
        exact ⟨(n - 1) * k, by rw [this]; ring⟩
    rcases c5 with ⟨k, hk⟩
    have : (n - 1) * (n - 2) / 2 = k := by rw [hk]; omega
    omega
  have k5 : 2 * (n - 1) + (n - 1) * (n - 2) + n * (n - 1) = 2 * (n * (n - 1)) := by
    zify [hn]
    ring
  omega
 have f7 : ∀ s : ℝ, s ∈ Set.Ioc (0 : ℝ) 1 -> (∫⁻ u' : Fin (n - 1) -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), ENNReal.ofReal (s ^ (n - 1) * (∏ i : Fin (n - 1), (u' i) ^ (n - 2 - i.val)) * (max (0 : ℝ) (R ^ 2 * s ^ 2 - ∑ i : Fin (n - 1), (u' i) ^ 2 - s ^ (2 * n) / (∏ i : Fin (n - 1), u' i) ^ 2)) ^ ((a0 : ℝ) / 2))) = ENNReal.ofReal (R ^ (n * (n - 1)) * s ^ (n * n - 1)) * a6 := by
  intro s hs;have b9 : 0 < s := hs.1;have b3 : 0 < R * s := mul_pos hR b9
  have c0 : Measurable (fun u' : Fin (n - 1) -> ℝ => ENNReal.ofReal (s ^ (n - 1) * (∏ i : Fin (n - 1), (u' i) ^ (n - 2 - i.val)) * (max (0 : ℝ) (R ^ 2 * s ^ 2 - ∑ i : Fin (n - 1), (u' i) ^ 2 - s ^ (2 * n) / (∏ i : Fin (n - 1), u' i) ^ 2)) ^ ((a0 : ℝ) / 2))) := b0.comp (measurable_id.prodMk measurable_const);rw [K0 b3 c0]
  have g8 : Measurable (fun v : Fin (n - 1) -> ℝ => ENNReal.ofReal ((∏ i : Fin (n - 1), (v i) ^ (n - 2 - i.val)) * (max (0 : ℝ) (1 - ∑ i : Fin (n - 1), (v i) ^ 2 - 1 / (R ^ (2 * n) * (∏ i : Fin (n - 1), v i) ^ 2))) ^ ((a0 : ℝ) / 2))) := by
    refine Measurable.ennreal_ofReal ?_
    refine (Finset.measurable_prod Finset.univ fun i _ => (measurable_pi_apply i).pow_const _).mul ?_
    refine (measurable_const.max ((measurable_const.sub (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).pow_const 2)).sub (measurable_const.div (measurable_const.mul ((Finset.measurable_prod Finset.univ fun i _ => measurable_pi_apply i).pow_const 2))))).pow_const _
  have b5 : Measurable (fun v : Fin (n - 1) -> ℝ => ENNReal.ofReal (s ^ (n - 1) * (∏ i : Fin (n - 1), (((R * s) • v) i) ^ (n - 2 - i.val)) * (max (0 : ℝ) (R ^ 2 * s ^ 2 - ∑ i : Fin (n - 1), (((R * s) • v) i) ^ 2 - s ^ (2 * n) / (∏ i : Fin (n - 1), ((R * s) • v) i) ^ 2)) ^ ((a0 : ℝ) / 2))) := c0.comp (measurable_const_smul (R * s));rw [<- lintegral_const_mul _ b5]
  rw [<- lintegral_const_mul _ g8]
  refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi) fun v hv => ?_
  have i0 : ∀ i : Fin (n - 1), 0 < v i := fun i => hv i (Set.mem_univ i);have g9 : 0 < ∏ i : Fin (n - 1), v i := Finset.prod_pos fun i _ => i0 i
  have d3 : ∏ i : Fin (n - 1), ((R * s) • v) i = (R * s) ^ (n - 1) * ∏ i : Fin (n - 1), v i := by simp [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  have b4 : ∏ i : Fin (n - 1), (((R * s) • v) i) ^ (n - 2 - i.val) = (R * s) ^ ((n - 1) * (n - 2) / 2) * ∏ i : Fin (n - 1), (v i) ^ (n - 2 - i.val) := by simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, f6]
  have e2 : ∑ i : Fin (n - 1), (((R * s) • v) i) ^ 2 = (R * s) ^ 2 * ∑ i : Fin (n - 1), (v i) ^ 2 := by simp [Pi.smul_apply, smul_eq_mul, mul_pow, <- Finset.mul_sum]
  have d4 : s ^ (2 * n) / ((R * s) ^ (n - 1) * ∏ i : Fin (n - 1), v i) ^ 2 = (R * s) ^ 2 * (1 / (R ^ (2 * n) * (∏ i : Fin (n - 1), v i) ^ 2)) := by
    have k3 : 2 * (n - 1) + 2 = 2 * n := by omega
    have i4 : R ≠ 0 := hR.ne';have i5 : s ≠ 0 := b9.ne';have i6 : ∏ i : Fin (n - 1), v i ≠ 0 := g9.ne';rw [mul_pow, mul_pow, mul_pow, <- pow_mul, <- pow_mul, mul_comm (n - 1) 2];field_simp [i4, i5, i6]
    calc
      s ^ (2 * n) * R ^ (2 * n) = R ^ (2 * (n - 1) + 2) * s ^ (2 * (n - 1) + 2) := by rw [k3, mul_comm]
      _ = (R ^ (2 * (n - 1)) * R ^ 2) * (s ^ (2 * (n - 1)) * s ^ 2) := by rw [pow_add, pow_add]
      _ = R ^ (2 * (n - 1)) * s ^ (2 * (n - 1)) * R ^ 2 * s ^ 2 := by ring
  have e3 : (max (0 : ℝ) (R ^ 2 * s ^ 2 - ∑ i : Fin (n - 1), (((R * s) • v) i) ^ 2 - s ^ (2 * n) / (∏ i : Fin (n - 1), ((R * s) • v) i) ^ 2)) ^ ((a0 : ℝ) / 2) = (R * s) ^ a0 * (max (0 : ℝ) (1 - ∑ i : Fin (n - 1), (v i) ^ 2 - 1 / (R ^ (2 * n) * (∏ i : Fin (n - 1), v i) ^ 2))) ^ ((a0 : ℝ) / 2) := by
    rw [e2, d3, d4]
    have i7 : R ^ 2 * s ^ 2 - (R * s) ^ 2 * ∑ i : Fin (n - 1), (v i) ^ 2 - (R * s) ^ 2 * (1 / (R ^ (2 * n) * (∏ i : Fin (n - 1), v i) ^ 2)) = (R * s) ^ 2 * (1 - ∑ i : Fin (n - 1), (v i) ^ 2 - 1 / (R ^ (2 * n) * (∏ i : Fin (n - 1), v i) ^ 2)) := by ring
    rw [i7]
    have e4 : max (0 : ℝ) ((R * s) ^ 2 * (1 - ∑ i : Fin (n - 1), (v i) ^ 2 - 1 / (R ^ (2 * n) * (∏ i : Fin (n - 1), v i) ^ 2))) = (R * s) ^ 2 * max (0 : ℝ) (1 - ∑ i : Fin (n - 1), (v i) ^ 2 - 1 / (R ^ (2 * n) * (∏ i : Fin (n - 1), v i) ^ 2)) := by rw [mul_max_of_nonneg _ _ (sq_nonneg (R * s)), mul_zero]
    rw [e4, Real.mul_rpow (sq_nonneg (R * s)) (le_max_left _ _)];congr 1;rw [<- Real.rpow_two, <- Real.rpow_mul b3.le]
    have b6 : (2 : ℝ) * ((a0 : ℝ) / 2) = (a0 : ℝ) := by ring
    rw [b6, Real.rpow_natCast]
  rw [<- ENNReal.ofReal_mul (pow_nonneg b3.le _), <- ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hR.le _) (pow_nonneg b9.le _))];congr 1;rw [b4, e3]
  have h0 : (R * s) ^ (n - 1) * (R * s) ^ ((n - 1) * (n - 2) / 2) * (R * s) ^ a0 = (R * s) ^ (n * (n - 1)) := by rw [<- pow_add, <- pow_add, d2]
  have f8 : s ^ (n * (n - 1)) * s ^ (n - 1) = s ^ (n * n - 1) := by
    rw [<- pow_add];congr 1
    have h1 : 1 <= n := by omega
    have h2 : 1 <= n * n := by nlinarith
    zify [h1, h2]
    ring
  set c1 : ℝ := (∏ i : Fin (n - 1), (v i) ^ (n - 2 - i.val)) * (max (0 : ℝ) (1 - ∑ i : Fin (n - 1), (v i) ^ 2 - 1 / (R ^ (2 * n) * (∏ i : Fin (n - 1), v i) ^ 2))) ^ ((a0 : ℝ) / 2)
  calc
    (R * s) ^ (n - 1) * (s ^ (n - 1) * ((R * s) ^ ((n - 1) * (n - 2) / 2) * ∏ i : Fin (n - 1), (v i) ^ (n - 2 - i.val)) * ((R * s) ^ a0 * (max 0 (1 - ∑ i : Fin (n - 1), (v i) ^ 2 - 1 / (R ^ (2 * n) * (∏ i : Fin (n - 1), v i) ^ 2))) ^ ((a0 : ℝ) / 2)))
        = ((R * s) ^ (n - 1) * (R * s) ^ ((n - 1) * (n - 2) / 2) * (R * s) ^ a0) * s ^ (n - 1) * c1 := by simp only [c1]; ring
    _ = (R * s) ^ (n * (n - 1)) * s ^ (n - 1) * c1 := by rw [h0]
    _ = R ^ (n * (n - 1)) * (s ^ (n * (n - 1)) * s ^ (n - 1)) * c1 := by rw [mul_pow]; ring
    _ = R ^ (n * (n - 1)) * s ^ (n * n - 1) * c1 := by rw [f8]
 rw [setLIntegral_congr_fun measurableSet_Ioc f7]
 have i1 : (∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (R ^ (n * (n - 1)) * s ^ (n * n - 1)) * a6) = ENNReal.ofReal (R ^ (n * (n - 1)) / ((n * n : ℕ) : ℝ)) * a6 := by
  rw [lintegral_mul_const _ (by fun_prop)]
  congr 1
  have h1 : ∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (R ^ (n * (n - 1)) * s ^ (n * n - 1)) = ENNReal.ofReal (∫ s in (0 : ℝ)..1, R ^ (n * (n - 1)) * s ^ (n * n - 1)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, <- ofReal_integral_eq_lintegral_ofReal]
    · exact ((continuous_const.mul (continuous_pow _)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact mul_nonneg (pow_nonneg hR.le _) (pow_nonneg hs.1.le _)
  rw [h1, intervalIntegral.integral_const_mul, integral_pow];have c3 : 0 < n * n := Nat.mul_pos a4 a4;have c4 : n * n - 1 + 1 = n * n := Nat.sub_add_cancel c3
  have i8 : ((n * n - 1 : ℕ) : ℝ) + 1 = ((n * n : ℕ) : ℝ) := by exact_mod_cast c4
  rw [c4, i8, one_pow, zero_pow c3.ne', sub_zero];ring_nf
 rw [i1];have j8 : 0 <= ∏ k ∈ Finset.Icc 1 n, C2 k := Finset.prod_nonneg fun k hk => (I0 (Finset.mem_Icc.mp hk).1).le;have i2 : (n : U0) = ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_natCast n).symm;rw [i2];simp only [<- mul_assoc];congr 1
 rw [<- ENNReal.ofReal_mul (Nat.cast_nonneg n), <- ENNReal.ofReal_mul (by positivity), <- ENNReal.ofReal_mul (by positivity), <- ENNReal.ofReal_mul (by positivity), <- ENNReal.ofReal_mul (pow_nonneg hR.le _)]
 congr 1;have i9 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a4.ne'
 push_cast
 field_simp [i9]
lemma U4 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
   ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (b - 1)) = ENNReal.ofReal (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
 have b0 := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (a : ℂ)) (t := (b : ℂ)) (by simpa using ha) (by simpa using hb)
 have a2 := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ)) (by simpa using ha) (by simpa using hb)
 have b1 : Real.Gamma a * Real.Gamma b = Real.Gamma (a + b) * ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
   have h1 := congrArg Complex.re b0;simp only [Complex.mul_re, Complex.Gamma_ofReal, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, <- Complex.ofReal_add] at h1;rw [h1];congr 1;unfold Complex.betaIntegral;rw [<- Complex.reCLM_apply, <- Complex.reCLM.intervalIntegral_comp_comm a2]
   refine intervalIntegral.integral_congr_ae ?_
   have a1 : ∀ᵐ t : ℝ, t ≠ (1 : ℝ) := by rw [ae_iff];simp [measure_singleton]
   filter_upwards [a1] with t hne ht
   rw [Set.uIoc_of_le zero_le_one] at ht;have a4 : t < 1 := lt_of_le_of_ne ht.2 hne;have h0 : 0 < t := ht.1;have a5 : 0 < 1 - t := sub_pos.mpr a4
   have a6 : (t : ℂ) ^ ((a : ℂ) - 1) = ((t ^ (a - 1) : ℝ) : ℂ) := by rw [<- Complex.ofReal_one, <- Complex.ofReal_sub, Complex.ofReal_cpow h0.le]
   have a7 : (1 - (t : ℂ)) ^ ((b : ℂ) - 1) = (((1 - t) ^ (b - 1) : ℝ) : ℂ) := by rw [<- Complex.ofReal_one, <- Complex.ofReal_sub, <- Complex.ofReal_sub, Complex.ofReal_cpow a5.le]
   simp [a6, a7, <- Complex.ofReal_mul]
 have a0 : IntegrableOn (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) (Set.Ioc 0 1) := by
   have a8 : IntegrableOn (fun t : ℝ => ((t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1)).re) (Set.Ioc 0 1) := Complex.reCLM.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp a2)
   refine a8.congr_fun_ae ?_
   have a1 : ∀ᵐ t : ℝ, t ≠ (1 : ℝ) := by rw [ae_iff]; simp [measure_singleton]
   filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae a1] with t ht hne
   have a4 : t < 1 := lt_of_le_of_ne ht.2 hne;have h0 : 0 < t := ht.1;have a5 : 0 < 1 - t := sub_pos.mpr a4
   have a6 : (t : ℂ) ^ ((a : ℂ) - 1) = ((t ^ (a - 1) : ℝ) : ℂ) := by rw [<- Complex.ofReal_one, <- Complex.ofReal_sub, Complex.ofReal_cpow h0.le]
   have a7 : (1 - (t : ℂ)) ^ ((b : ℂ) - 1) = (((1 - t) ^ (b - 1) : ℝ) : ℂ) := by rw [<- Complex.ofReal_one, <- Complex.ofReal_sub, <- Complex.ofReal_sub, Complex.ofReal_cpow a5.le]
   simp [a6, a7, <- Complex.ofReal_mul]
 have a3 : (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (b - 1))) = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (b - 1)) := by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
 rw [a3, <- ofReal_integral_eq_lintegral_ofReal a0, <- intervalIntegral.integral_of_le zero_le_one]
 · congr 1
   have a9 : 0 < Real.Gamma (a + b) := Real.Gamma_pos_of_pos (add_pos ha hb)
   exact (eq_div_iff a9.ne').mpr (by linarith)
 · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
   exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
lemma M4 {k : ℕ} {β : ℝ} (hβ : 0 < β + 1) :
  ∫⁻ v in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (v ^ k * (1 - v ^ 2) ^ β) = ENNReal.ofReal (Real.Gamma (((k : ℝ) + 1) / 2) * Real.Gamma (β + 1) / (2 * Real.Gamma (β + 1 + ((k : ℝ) + 1) / 2))) := by
 let g : ℝ -> ℝ := fun v => v ^ 2;let g' : ℝ -> ℝ := fun v => 2 * v
 have a4 : g '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
  ext t;simp only [Set.mem_image, Set.mem_Ioo, g];constructor
  · rintro ⟨v, ⟨a3, hv1⟩, rfl⟩
    exact ⟨sq_pos_of_pos a3, by nlinarith⟩
  · rintro ⟨ht0, ht1⟩
    refine ⟨Real.sqrt t, ⟨Real.sqrt_pos.mpr ht0, ?_⟩, Real.sq_sqrt ht0.le⟩
    rw [Real.sqrt_lt' zero_lt_one];simpa using ht1
 have a5 : Set.InjOn g (Set.Ioo (0 : ℝ) 1) := by intro a ha b hb hab;simp only [Set.mem_Ioo, g] at ha hb hab;nlinarith
 have a1 : ∀ v ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt g (g' v) (Set.Ioo (0 : ℝ) 1) v := by intro v _;simpa [g, g'] using (hasDerivAt_pow 2 v).hasDerivWithinAt
 have a6 : (0 : ℝ) < ((k : ℝ) + 1) / 2 := by positivity
 have a0 := U4 a6 hβ;rw [<- a4, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo a1 a5] at a0
 have a7 : (∫⁻ v in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal |g' v| * ENNReal.ofReal ((g v) ^ ((((k : ℝ) + 1) / 2) - 1) * (1 - g v) ^ ((β + 1) - 1))) = ENNReal.ofReal 2 * ∫⁻ v in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (v ^ k * (1 - v ^ 2) ^ β) := by
  rw [<- lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have a3 : 0 < v := hv.1
  rw [abs_of_pos (show 0 < g' v by simp [g']; positivity)]
  rw [<- ENNReal.ofReal_mul (by simp [g']; positivity), <- ENNReal.ofReal_mul (by norm_num)]
  congr 1;simp only [g, g', add_sub_cancel_right]
  have a9 : (v ^ 2) ^ (((k : ℝ) + 1) / 2 - 1) = v ^ ((k : ℝ) - 1) := by rw [<- Real.rpow_two, <- Real.rpow_mul a3.le];congr 1; ring
  rw [a9]
  have a8 : v * v ^ ((k : ℝ) - 1) = v ^ k := by
    conv_lhs => arg 1; rw [<- Real.rpow_one v]
    rw [<- Real.rpow_add a3]
    have : (1 : ℝ) + ((k : ℝ) - 1) = (k : ℝ) := by ring
    rw [this, Real.rpow_natCast]
  calc
    2 * v * (v ^ ((k : ℝ) - 1) * (1 - v ^ 2) ^ β)
     = 2 * ((v * v ^ ((k : ℝ) - 1)) * (1 - v ^ 2) ^ β) := by ring
    _ = 2 * (v ^ k * (1 - v ^ 2) ^ β) := by rw [a8]
 rw [a7] at a0;have a2 := congrArg (fun x => ENNReal.ofReal (1 / 2 : ℝ) * x) a0
 rw [<- mul_assoc, <- ENNReal.ofReal_mul (by norm_num)] at a2
 have b0 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
 rw [b0, ENNReal.ofReal_one, one_mul, <- ENNReal.ofReal_mul (by norm_num)] at a2
 rw [a2];congr 1;rw [add_comm (((k : ℝ) + 1) / 2) (β + 1)];ring
lemma L1 : ∀ (k : ℕ) {α : ℝ}, 0 < α -> ∫⁻ v : Fin k -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), ENNReal.ofReal ((∏ i : Fin k, (v i) ^ (k - 1 - i.val)) * (max (0 : ℝ) (1 - ∑ i : Fin k, (v i) ^ 2)) ^ α) = ENNReal.ofReal (Real.Gamma (α + 1) * (∏ j ∈ Finset.Icc 1 k, Real.Gamma ((j : ℝ) / 2)) / ((2 : ℝ) ^ k * Real.Gamma (α + 1 + (k : ℝ) * ((k : ℝ) + 1) / 4)))
 | 0, α, hα => by
   have c7 : Set.pi (Set.univ : Set (Fin 0)) (fun _ => Set.Ioi (0 : ℝ)) = Set.univ := by ext v; simp
   rw [c7];simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, sub_zero, max_eq_right zero_le_one, Real.one_rpow, mul_one, ENNReal.ofReal_one, Measure.restrict_univ, lintegral_const, one_mul, Nat.cast_zero, zero_mul, zero_div, add_zero, pow_zero]
   have c8 : Finset.Icc 1 0 = ∅ := by decide
   rw [c8, Finset.prod_empty, mul_one, div_self (Real.Gamma_pos_of_pos (by linarith)).ne', ENNReal.ofReal_one]
   change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))) Set.univ = 1
   rw [show (Set.univ : Set (Fin 0 -> ℝ)) = Set.univ.pi (fun _ => Set.univ) by ext x; simp, Measure.pi_pi]
   simp
 | k + 1, α, hα => by
   let e0 : (Fin (k + 1) -> ℝ) ≃ᵐ ℝ × (Fin k -> ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0;have c9 : MeasurePreserving e0 volume volume := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
   have b9 : e0 ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ Set.pi Set.univ (fun _ : Fin k => Set.Ioi (0 : ℝ))) = Set.pi Set.univ (fun _ : Fin (k + 1) => Set.Ioi (0 : ℝ)) := by
    ext v;simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioi, e0, MeasurableEquiv.piFinSuccAbove_apply];constructor
    · rintro ⟨h0, hs⟩ i
      cases i using Fin.cases with
      | zero => exact h0
      | succ j => simpa [Fin.tail] using hs j
    · intro h;exact ⟨h 0, fun j => h j.succ⟩
   let F : (Fin (k + 1) -> ℝ) -> U0 := fun v => ENNReal.ofReal ((∏ i : Fin (k + 1), (v i) ^ (k - i.val)) * (max (0 : ℝ) (1 - ∑ i : Fin (k + 1), (v i) ^ 2)) ^ α)
   have a1 : Measurable F := by
    refine Measurable.ennreal_ofReal ?_
    refine (Finset.measurable_prod Finset.univ fun i _ => (measurable_pi_apply i).pow_const _).mul ?_
    exact (measurable_const.max (measurable_const.sub (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).pow_const 2))).pow_const _
   have b4 : (∫⁻ v : Fin (k + 1) -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), F v) = ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ u : Fin k -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), F (e0.symm (t, u)) := by
    rw [<- b9];have h1 := c9.setLIntegral_comp_preimage_emb e0.measurableEmbedding (fun p => F (e0.symm p)) (Set.Ioi (0 : ℝ) ×ˢ Set.pi Set.univ (fun _ : Fin k => Set.Ioi (0 : ℝ)));simp only [MeasurableEquiv.symm_apply_apply] at h1;rw [h1]
    change ∫⁻ p : ℝ × (Fin k -> ℝ), F (e0.symm p) ∂(((volume : Measure ℝ).prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.pi Set.univ (fun _ : Fin k => Set.Ioi (0 : ℝ)))) = _;rw [<- Measure.prod_restrict, lintegral_prod];exact (a1.comp e0.symm.measurable).aemeasurable
   change (∫⁻ v : Fin (k + 1) -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), F v) = _;rw [b4]
   have d0 : (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ u : Fin k -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), F (e0.symm (t, u))) = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ u : Fin k -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), F (e0.symm (t, u)) := by
    symm
    rw [<- lintegral_indicator measurableSet_Ioo, <- lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t => ?_
    by_cases a2 : 0 < t
    · by_cases ht1 : t < 1
      · simp [Set.indicator_of_mem, a2, ht1]
      · push Not at ht1
        rw [Set.indicator_of_notMem (show t ∉ Set.Ioo (0 : ℝ) 1 from fun h => ht1.not_gt h.2), Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from a2)]
        symm
        have c0 : ∀ u : Fin k -> ℝ, F (e0.symm (t, u)) = 0 := by
         intro u;simp only [F]
         have d1 : ∑ i : Fin (k + 1), (e0.symm (t, u) i) ^ 2 = t ^ 2 + ∑ j : Fin k, (u j) ^ 2 := by
          have h0 : e0.symm (t, u) 0 = t := by simp [e0]
          have hs : ∀ j : Fin k, e0.symm (t, u) j.succ = u j := fun j => by simp [e0]
          rw [Fin.sum_univ_succ, h0];simp_rw [hs]
         have d2 : 1 - ∑ i : Fin (k + 1), (e0.symm (t, u) i) ^ 2 <= 0 := by rw [d1];have d6 : 0 <= ∑ j : Fin k, (u j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _;nlinarith
         rw [max_eq_left d2, Real.zero_rpow hα.ne', mul_zero, ENNReal.ofReal_zero]
        simp_rw [c0, lintegral_zero]
    · simp [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from a2), Set.indicator_of_notMem (show t ∉ Set.Ioo (0 : ℝ) 1 from fun h => a2 h.1)]
   rw [d0]
   have a6 : ∑ j : Fin k, (k - 1 - j.val) = k * (k - 1) / 2 := by
    have h1 : 2 * ∑ j : Fin k, (k - 1 - j.val) = k * (k - 1) := by
      have d3 : ∑ j : Fin k, (k - 1 - j.val) = ∑ j : Fin k, j.val := by
        refine Fintype.sum_equiv (Fin.revPerm) _ _ fun j => ?_
        simp only [Fin.revPerm_apply, Fin.val_rev];omega
      rw [d3, Fin.sum_univ_eq_sum_range (fun x => x)];have := Finset.sum_range_id_mul_two k;linarith
    omega
   have a9 : ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have c1 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have : (m + m) * (m + m - 1) = 2 * (m * (m + m - 1)) := by ring
        rw [this]; omega
      · have : (2 * m + 1) * (2 * m + 1 - 1) = 2 * ((2 * m + 1) * m) := by
         simp; ring
        rw [this]; omega
    cases k with
    | zero => simp
    | succ m =>
      have h1 : (2 : ℝ) * (( (m + 1) * m / 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
        exact_mod_cast (show 2 * ((m + 1) * m / 2) = (m + 1) * m by simpa using c1)
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h1 ⊢;linarith
   let Jk : U0 := ∫⁻ w : Fin k -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), ENNReal.ofReal ((∏ j : Fin k, (w j) ^ (k - 1 - j.val)) * (max (0 : ℝ) (1 - ∑ j : Fin k, (w j) ^ 2)) ^ α)
   have b5 : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 -> (∫⁻ u : Fin k -> ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), F (e0.symm (t, u))) = ENNReal.ofReal (t ^ k * (1 - t ^ 2) ^ (α + (k : ℝ) * ((k : ℝ) + 1) / 4)) * Jk := by
    intro t ht;have a2 : 0 < t := ht.1
    have a0 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    set r : ℝ := Real.sqrt (1 - t ^ 2);have hr : 0 < r := Real.sqrt_pos.mpr a0;have d4 : r ^ 2 = 1 - t ^ 2 := Real.sq_sqrt a0.le;have a3 : Measurable (fun u : Fin k -> ℝ => F (e0.symm (t, u))) := a1.comp (e0.symm.measurable.comp (measurable_const.prodMk measurable_id));rw [K0 hr a3]
    have b0 : Measurable (fun w : Fin k -> ℝ => ENNReal.ofReal ((∏ j : Fin k, (w j) ^ (k - 1 - j.val)) * (max (0 : ℝ) (1 - ∑ j : Fin k, (w j) ^ 2)) ^ α)) := by
      refine Measurable.ennreal_ofReal ?_
      refine (Finset.measurable_prod Finset.univ fun j _ => (measurable_pi_apply j).pow_const _).mul ?_
      exact (measurable_const.max (measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply j).pow_const 2))).pow_const _
    have a7 : Measurable (fun v : Fin k -> ℝ => F (e0.symm (t, r • v))) := a3.comp (measurable_const_smul r);rw [<- lintegral_const_mul _ a7, <- lintegral_const_mul _ b0]
    refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi) fun w _ => ?_
    simp only [F];rw [<- ENNReal.ofReal_mul (pow_nonneg hr.le k), <- ENNReal.ofReal_mul (mul_nonneg (pow_nonneg a2.le k) (Real.rpow_nonneg a0.le _))];congr 1
    have a8 : ∏ i : Fin (k + 1), (e0.symm (t, r • w) i) ^ (k - i.val) = t ^ k * (r ^ (k * (k - 1) / 2) * ∏ j : Fin k, (w j) ^ (k - 1 - j.val)) := by
      rw [Fin.prod_univ_succ];simp only [e0, Fin.val_zero, Nat.sub_zero, Fin.val_succ]
      have h0 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm (t, r • w) 0 = t := by simp
      have hs : ∀ j : Fin k, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm (t, r • w) j.succ = r * w j := by intro j; simp
      simp_rw [h0, hs, mul_pow, Finset.prod_mul_distrib];congr 1
      have b1 : ∀ j : Fin k, k - (j.val + 1) = k - 1 - j.val := fun j => by omega
      simp_rw [b1, Finset.prod_pow_eq_pow_sum, a6]
    have b2 : ∑ i : Fin (k + 1), (e0.symm (t, r • w) i) ^ 2 = t ^ 2 + r ^ 2 * ∑ j : Fin k, (w j) ^ 2 := by rw [Fin.sum_univ_succ];simp [e0, Pi.smul_apply, smul_eq_mul, mul_pow, <- Finset.mul_sum]
    rw [a8, b2]
    have c2 : 1 - (t ^ 2 + r ^ 2 * ∑ j : Fin k, (w j) ^ 2) = r ^ 2 * (1 - ∑ j : Fin k, (w j) ^ 2) := by rw [d4]; ring
    rw [c2]
    have a4 : max (0 : ℝ) (r ^ 2 * (1 - ∑ j : Fin k, (w j) ^ 2)) = r ^ 2 * max (0 : ℝ) (1 - ∑ j : Fin k, (w j) ^ 2) := by rw [mul_max_of_nonneg _ _ (sq_nonneg r), mul_zero]
    rw [a4, Real.mul_rpow (sq_nonneg r) (le_max_left _ _)]
    have b6 : r ^ k * r ^ (k * (k - 1) / 2) * (r ^ 2) ^ α = (1 - t ^ 2) ^ (α + (k : ℝ) * ((k : ℝ) + 1) / 4) := by rw [<- Real.rpow_natCast r k, <- Real.rpow_natCast r (k * (k - 1) / 2), <- Real.rpow_two r, <- Real.rpow_mul hr.le, <- Real.rpow_add hr, <- Real.rpow_add hr, a9];have b7 : r = (1 - t ^ 2) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (1 - t ^ 2);rw [b7, <- Real.rpow_mul a0.le];congr 1; ring
    calc
      r ^ k * (t ^ k * (r ^ (k * (k - 1) / 2) * ∏ j : Fin k, (w j) ^ (k - 1 - j.val)) * ((r ^ 2) ^ α * (max 0 (1 - ∑ j : Fin k, (w j) ^ 2)) ^ α))
         = t ^ k * (r ^ k * r ^ (k * (k - 1) / 2) * (r ^ 2) ^ α) * ((∏ j : Fin k, (w j) ^ (k - 1 - j.val)) * (max 0 (1 - ∑ j : Fin k, (w j) ^ 2)) ^ α) := by ring
      _ = t ^ k * (1 - t ^ 2) ^ (α + (k : ℝ) * ((k : ℝ) + 1) / 4) * ((∏ j : Fin k, (w j) ^ (k - 1 - j.val)) * (max 0 (1 - ∑ j : Fin k, (w j) ^ 2)) ^ α) := by rw [b6]
   rw [setLIntegral_congr_fun measurableSet_Ioo b5]
   rw [lintegral_mul_const _ (by fun_prop)]
   have b3 : 0 < α + (k : ℝ) * ((k : ℝ) + 1) / 4 + 1 := by positivity
   rw [M4 (k := k) (β := α + (k : ℝ) * ((k : ℝ) + 1) / 4) b3]
   have d5 := L1 k hα;change _ * Jk = _;rw [show Jk = ENNReal.ofReal (Real.Gamma (α + 1) * (∏ j ∈ Finset.Icc 1 k, Real.Gamma ((j : ℝ) / 2)) / ((2 : ℝ) ^ k * Real.Gamma (α + 1 + (k : ℝ) * ((k : ℝ) + 1) / 4))) from d5]
   have c3 : 0 <= Real.Gamma (((k : ℝ) + 1) / 2) * Real.Gamma (α + (k : ℝ) * ((k : ℝ) + 1) / 4 + 1) / (2 * Real.Gamma (α + (k : ℝ) * ((k : ℝ) + 1) / 4 + 1 + ((k : ℝ) + 1) / 2)) := by
    have h1 : 0 < Real.Gamma (((k : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have h2 : 0 < Real.Gamma (α + (k : ℝ) * ((k : ℝ) + 1) / 4 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have h3 : 0 < Real.Gamma (α + (k : ℝ) * ((k : ℝ) + 1) / 4 + 1 + ((k : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity
   rw [<- ENNReal.ofReal_mul c3];congr 1
   have a5 : ∏ j ∈ Finset.Icc 1 (k + 1), Real.Gamma ((j : ℝ) / 2) = (∏ j ∈ Finset.Icc 1 k, Real.Gamma ((j : ℝ) / 2)) * Real.Gamma (((k : ℝ) + 1) / 2) := by
    rw [Finset.prod_Icc_succ_top (by omega)]
    simp
   have c4 : α + (k : ℝ) * ((k : ℝ) + 1) / 4 + 1 = α + 1 + (k : ℝ) * ((k : ℝ) + 1) / 4 := by ring
   have c5 : α + 1 + (k : ℝ) * ((k : ℝ) + 1) / 4 + ((k : ℝ) + 1) / 2 = α + 1 + ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / 4 := by
    push_cast; ring
   have c6 : Real.Gamma (α + 1 + (k : ℝ) * ((k : ℝ) + 1) / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
   have b8 : Real.Gamma (α + 1 + ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
   rw [c4, c5, a5, pow_succ];field_simp [c6, b8]
lemma T9 (n : ℕ) :
   ∏ k ∈ Finset.Icc 1 n, C2 k = (2 : ℝ) ^ n * Real.pi ^ ((n : ℝ) * ((n : ℝ) + 1) / 4) / ∏ k ∈ Finset.Icc 1 n, Real.Gamma ((k : ℝ) / 2) := by
 induction n with
 | zero =>
   simp
 | succ m ih =>
   rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega), ih]
   unfold C2
   have a1 : Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
   have a0 : (∏ k ∈ Finset.Icc 1 m, Real.Gamma ((k : ℝ) / 2)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k hk => (Real.Gamma_pos_of_pos (by
     have a3 : 1 <= k := (Finset.mem_Icc.mp hk).1
     have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
     linarith)).ne'
   have a2 : Real.pi ^ ((m : ℝ) * ((m : ℝ) + 1) / 4) * Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2) = Real.pi ^ (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) / 4) := by
    rw [<- Real.rpow_add Real.pi_pos];congr 1; push_cast; ring
   rw [pow_succ];field_simp [a1, a0];rw [<- a2]
theorem P5 {n : ℕ} (hn : 2 <= n) :
  Filter.Tendsto (fun R : ℝ => (A0 n (D1 R)).toReal / R ^ (n * (n - 1)))
   Filter.atTop
   (nhds (Real.pi ^ ((n : ℝ) ^ 2 / 2) / (Real.Gamma ((n : ℝ) / 2) * Real.Gamma (((n * (n - 1) : ℕ) : ℝ) / 2 + 1)))) := by
 have e1 : 0 < n := by omega
 set a0 := n * (n - 1) / 2
 have f1 : 0 < a0 := by
  have h1 : 2 <= n * (n - 1) := by
   have : 1 <= n - 1 := by omega
   nlinarith
  omega
 have c5 : 2 * a0 = n * (n - 1) := by
  have e8 : Even (n * (n - 1)) := by
   rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
   · exact ⟨k * (2 * k - 1), by ring⟩
   · exact ⟨(2 * k + 1) * k, by simp; ring⟩
  rcases e8 with ⟨k, hk⟩
  have : a0 = k := by simp [a0, hk]; omega
  omega
 have b1 : (a0 : ℝ) = ((n * (n - 1) : ℕ) : ℝ) / 2 := by
  have h2 : (2 : ℝ) * (a0 : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast c5
  linarith
 set a5 := Real.sqrt Real.pi ^ a0 / Real.Gamma ((a0 : ℝ) / 2 + 1);set b3 : ℝ := (1 / 2 : ℝ) * (∏ k ∈ Finset.Icc 1 n, C2 k) * a5
 have d2 : 0 < b3 := by
  have h1 : 0 < ∏ k ∈ Finset.Icc 1 n, C2 k := Finset.prod_pos fun k hk => I0 (Finset.mem_Icc.mp hk).1
  have h2 : 0 < Real.Gamma ((a0 : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < a5 := by positivity
  positivity
 let a9 : Set (Fin (n - 1) -> ℝ) := Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ));let fR : ℝ -> (Fin (n - 1) -> ℝ) -> U0 := fun R v => ENNReal.ofReal ((∏ i : Fin (n - 1), (v i) ^ (n - 2 - i.val)) * (max (0 : ℝ) (1 - ∑ i : Fin (n - 1), (v i) ^ 2 - 1 / (R ^ (2 * n) * (∏ i : Fin (n - 1), v i) ^ 2))) ^ ((a0 : ℝ) / 2))
 let b7 : (Fin (n - 1) -> ℝ) -> U0 := fun v => ENNReal.ofReal ((∏ i : Fin (n - 1), (v i) ^ (n - 2 - i.val)) * (max (0 : ℝ) (1 - ∑ i : Fin (n - 1), (v i) ^ 2)) ^ ((a0 : ℝ) / 2));let IR : ℝ -> U0 := fun R => ∫⁻ v in a9, fR R v;let a2 : U0 := ∫⁻ v in a9, b7 v
 have b2 : a2 = ENNReal.ofReal (Real.Gamma ((a0 : ℝ) / 2 + 1) * (∏ j ∈ Finset.Icc 1 (n - 1), Real.Gamma ((j : ℝ) / 2)) / ((2 : ℝ) ^ (n - 1) * Real.Gamma ((a0 : ℝ) / 2 + 1 + ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) + 1) / 4))) := by
  have h := L1 (n - 1) (α := (a0 : ℝ) / 2) (by positivity)
  have f2 : ∀ i : Fin (n - 1), n - 1 - 1 - i.val = n - 2 - i.val := fun i => by omega
  simpa [a2, a9, b7, f2] using h
 set L : ℝ := Real.pi ^ ((n : ℝ) ^ 2 / 2) / (Real.Gamma ((n : ℝ) / 2) * Real.Gamma (((n * (n - 1) : ℕ) : ℝ) / 2 + 1))
 have f5 : b3 * (Real.Gamma ((a0 : ℝ) / 2 + 1) * (∏ j ∈ Finset.Icc 1 (n - 1), Real.Gamma ((j : ℝ) / 2)) / ((2 : ℝ) ^ (n - 1) * Real.Gamma ((a0 : ℝ) / 2 + 1 + ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) + 1) / 4))) = L := by
  have b4 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
   simpa using Nat.cast_sub (by omega : 1 <= n)
  have d3 : (a0 : ℝ) / 2 + 1 + ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) + 1) / 4 = ((n * (n - 1) : ℕ) : ℝ) / 2 + 1 := by rw [b1, Nat.cast_mul, b4];ring
  have c6 : Real.sqrt Real.pi ^ a0 = Real.pi ^ ((a0 : ℝ) / 2) := by rw [Real.sqrt_eq_rpow, <- Real.rpow_natCast, <- Real.rpow_mul Real.pi_pos.le];congr 1; ring
  have c7 : Real.pi ^ ((n : ℝ) * ((n : ℝ) + 1) / 4) * Real.pi ^ ((a0 : ℝ) / 2) = Real.pi ^ ((n : ℝ) ^ 2 / 2) := by rw [<- Real.rpow_add Real.pi_pos];congr 1;rw [b1, Nat.cast_mul, b4];ring
  have b8 : ∏ k ∈ Finset.Icc 1 n, Real.Gamma ((k : ℝ) / 2) = (∏ j ∈ Finset.Icc 1 (n - 1), Real.Gamma ((j : ℝ) / 2)) * Real.Gamma ((n : ℝ) / 2) := by
   have d1 : n = (n - 1) + 1 := (Nat.sub_add_cancel e1).symm
   conv_lhs => rw [d1]
   rw [Finset.prod_Icc_succ_top (by omega), <- d1]
  have e2 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
   conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have e3 : Real.Gamma ((a0 : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have e4 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have e5 : Real.Gamma (((n * (n - 1) : ℕ) : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have c8 : (∏ j ∈ Finset.Icc 1 (n - 1), Real.Gamma ((j : ℝ) / 2)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k hk => (Real.Gamma_pos_of_pos (by
      have f6 : 1 <= k := (Finset.mem_Icc.mp hk).1
      have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      linarith)).ne'
  have d4 : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ two_ne_zero;simp only [b3, a5, L, T9, d3, c6, b8, e2];field_simp [e3, e4, e5, c8, d4];rw [<- c7]
 have a1 : a2 ≠ ⊤ := by rw [b2]; exact ENNReal.ofReal_ne_top
 have a6 : ∀ {R₁ R₂ : ℝ}, 0 < R₁ -> R₁ <= R₂ -> ∀ v ∈ a9, fR R₁ v <= fR R₂ v := by
  intro R₁ R₂ c0 h12 v hv;have a3 : ∀ i : Fin (n - 1), 0 < v i := fun i => hv i (Set.mem_univ i);have b0 : 0 < ∏ i : Fin (n - 1), v i := Finset.prod_pos fun i _ => a3 i;have a7 : 0 <= ∏ i : Fin (n - 1), (v i) ^ (n - 2 - i.val) := Finset.prod_nonneg fun i _ => pow_nonneg (a3 i).le _
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ a7)
  refine Real.rpow_le_rpow (le_max_left _ _) ?_ (by positivity)
  refine max_le_max_left 0 ?_
  have c9 : R₁ ^ (2 * n) <= R₂ ^ (2 * n) := pow_le_pow_left₀ c0.le h12 (2 * n)
  have e9 : 0 < R₁ ^ (2 * n) * (∏ i : Fin (n - 1), v i) ^ 2 := by positivity
  have d5 : R₁ ^ (2 * n) * (∏ i : Fin (n - 1), v i) ^ 2 <= R₂ ^ (2 * n) * (∏ i : Fin (n - 1), v i) ^ 2 := mul_le_mul_of_nonneg_right c9 (sq_nonneg _);have f8 : 1 / (R₂ ^ (2 * n) * (∏ i : Fin (n - 1), v i) ^ 2) <= 1 / (R₁ ^ (2 * n) * (∏ i : Fin (n - 1), v i) ^ 2) := one_div_le_one_div_of_le e9 d5;linarith
 have b9 : ∀ {R : ℝ}, 0 < R -> ∀ v ∈ a9, fR R v <= b7 v := by
  intro R hR v hv;have a3 : ∀ i : Fin (n - 1), 0 < v i := fun i => hv i (Set.mem_univ i);have b0 : 0 < ∏ i : Fin (n - 1), v i := Finset.prod_pos fun i _ => a3 i;have a7 : 0 <= ∏ i : Fin (n - 1), (v i) ^ (n - 2 - i.val) := Finset.prod_nonneg fun i _ => pow_nonneg (a3 i).le _
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ a7)
  refine Real.rpow_le_rpow (le_max_left _ _) (max_le_max_left 0 ?_) (by positivity)
  have f9 : 0 <= 1 / (R ^ (2 * n) * (∏ i : Fin (n - 1), v i) ^ 2) := by positivity
  linarith
 have b5 : ∀ {R₁ R₂ : ℝ}, 0 < R₁ -> R₁ <= R₂ -> IR R₁ <= IR R₂ := by intro R₁ R₂ c0 h12;exact setLIntegral_mono_ae' (MeasurableSet.univ_pi fun _ => measurableSet_Ioi) (Filter.Eventually.of_forall fun v hv => a6 c0 h12 v hv)
 have a4 : ∀ {R : ℝ}, 0 < R -> IR R <= a2 := by intro R hR;exact setLIntegral_mono_ae' (MeasurableSet.univ_pi fun _ => measurableSet_Ioi) (Filter.Eventually.of_forall fun v hv => b9 hR v hv)
 have d0 : Filter.Tendsto (fun k : ℕ => IR ((k : ℝ) + 1)) Filter.atTop (nhds a2) := by
  have f3 : Monotone (fun k : ℕ => IR ((k : ℝ) + 1)) := by
   intro a b hab
   exact b5 (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  have d6 : (⨆ k : ℕ, IR ((k : ℝ) + 1)) = a2 := by
   have d7 : ∀ k : ℕ, Measurable (fR ((k : ℝ) + 1)) := by
     intro k
     refine Measurable.ennreal_ofReal ?_
     refine (Finset.measurable_prod Finset.univ fun i _ => (measurable_pi_apply i).pow_const _).mul ?_
     refine (measurable_const.max ((measurable_const.sub (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).pow_const 2)).sub (measurable_const.div (measurable_const.mul ((Finset.measurable_prod Finset.univ fun i _ => measurable_pi_apply i).pow_const 2))))).pow_const _
   have d8 : ∀ᵐ v ∂((volume : Measure (Fin (n - 1) -> ℝ)).restrict a9), Monotone (fun k : ℕ => fR ((k : ℝ) + 1) v) := by
     filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] with v hv a b hab
     exact a6 (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1) v hv
   rw [<- lintegral_iSup' (fun k => (d7 k).aemeasurable) d8]
   refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi) fun v hv => ?_
   have a3 : ∀ i : Fin (n - 1), 0 < v i := fun i => hv i (Set.mem_univ i);have b0 : 0 < ∏ i : Fin (n - 1), v i := Finset.prod_pos fun i _ => a3 i
   have d9 : Filter.Tendsto (fun k : ℕ => fR ((k : ℝ) + 1) v) Filter.atTop (nhds (b7 v)) := by
     have h1 : Filter.Tendsto (fun k : ℕ => 1 / (((k : ℝ) + 1) ^ (2 * n) * (∏ i : Fin (n - 1), v i) ^ 2))
       Filter.atTop (nhds 0) := by
      refine Filter.Tendsto.const_div_atTop ?_ 1
      have c9 : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ (2 * n)) Filter.atTop Filter.atTop := (Filter.tendsto_pow_atTop (by omega : 2 * n ≠ 0)).comp (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      exact c9.atTop_mul_const (sq_pos_of_pos b0)
     have h2 : Filter.Tendsto (fun k : ℕ => 1 - ∑ i : Fin (n - 1), (v i) ^ 2 - 1 / (((k : ℝ) + 1) ^ (2 * n) * (∏ i : Fin (n - 1), v i) ^ 2))
       Filter.atTop (nhds (1 - ∑ i : Fin (n - 1), (v i) ^ 2)) := by
      simpa using tendsto_const_nhds.sub h1
     have h3 : Filter.Tendsto (fun k : ℕ => (max (0 : ℝ) (1 - ∑ i : Fin (n - 1), (v i) ^ 2 - 1 / (((k : ℝ) + 1) ^ (2 * n) * (∏ i : Fin (n - 1), v i) ^ 2))) ^ ((a0 : ℝ) / 2))
       Filter.atTop (nhds ((max (0 : ℝ) (1 - ∑ i : Fin (n - 1), (v i) ^ 2)) ^ ((a0 : ℝ) / 2))) :=
      ((Real.continuous_rpow_const (by positivity)).tendsto _).comp ((continuous_const.max continuous_id).tendsto _ |>.comp h2)
     exact (ENNReal.continuous_ofReal.tendsto _).comp (h3.const_mul _)
   have e6 : Monotone (fun k : ℕ => fR ((k : ℝ) + 1) v) := fun a b hab => a6 (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1) v hv
   exact tendsto_nhds_unique (tendsto_atTop_iSup e6) d9
  rw [<- d6];exact tendsto_atTop_iSup f3
 have a8 : Filter.Tendsto (fun R : ℝ => (IR R).toReal) Filter.atTop (nhds a2.toReal) := by
  have c1 : Filter.Tendsto (fun k : ℕ => (IR ((k : ℝ) + 1)).toReal) Filter.atTop (nhds a2.toReal) := (ENNReal.continuousAt_toReal a1).tendsto.comp d0
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp c1 ε hε
  refine ⟨(N : ℝ) + 1, fun R hR => ?_⟩
  have b6 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have c2 : 0 < R := lt_of_lt_of_le b6 hR;have g0 : (IR ((N : ℝ) + 1)).toReal <= (IR R).toReal := ENNReal.toReal_mono (ne_top_of_le_ne_top a1 (a4 c2)) (b5 b6 hR);have f7 : (IR R).toReal <= a2.toReal := ENNReal.toReal_mono a1 (a4 c2);have c3 : dist (IR ((N : ℝ) + 1)).toReal a2.toReal < ε := hN N le_rfl
  rw [Real.dist_eq] at c3 ⊢;rw [abs_of_nonpos (sub_nonpos.mpr f7)];have f4 : (IR ((N : ℝ) + 1)).toReal <= a2.toReal := ENNReal.toReal_mono a1 (a4 b6);rw [abs_of_nonpos (sub_nonpos.mpr f4)] at c3;linarith
 have e7 : Filter.Tendsto (fun R : ℝ => b3 * (IR R).toReal) Filter.atTop (nhds L) := by
  have h1 := a8.const_mul b3
  have e0 : a2.toReal = Real.Gamma ((a0 : ℝ) / 2 + 1) * (∏ j ∈ Finset.Icc 1 (n - 1), Real.Gamma ((j : ℝ) / 2)) / ((2 : ℝ) ^ (n - 1) * Real.Gamma ((a0 : ℝ) / 2 + 1 + ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) + 1) / 4)) := by
   rw [b2, ENNReal.toReal_ofReal]
   have h1 : 0 < Real.Gamma ((a0 : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
   have h2 : 0 <= ∏ j ∈ Finset.Icc 1 (n - 1), Real.Gamma ((j : ℝ) / 2) := Finset.prod_nonneg fun k hk => (Real.Gamma_pos_of_pos (by
      have f6 : 1 <= k := (Finset.mem_Icc.mp hk).1
      have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      linarith)).le
   have h3 : 0 < Real.Gamma ((a0 : ℝ) / 2 + 1 + ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) + 1) / 4) := Real.Gamma_pos_of_pos (by positivity)
   positivity
  rwa [e0, f5] at h1
 refine e7.congr' ?_
 filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
 have c4 := S0 hn hR;dsimp only at c4;rw [c4];change b3 * (IR R).toReal = (ENNReal.ofReal (R ^ (n * (n - 1))) * ENNReal.ofReal b3 * IR R).toReal / R ^ (n * (n - 1));rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _), ENNReal.toReal_ofReal d2.le];have f0 : R ^ (n * (n - 1)) ≠ 0 := pow_ne_zero _ hR.ne';field_simp [f0]
end
section
open scoped BigOperators ENNReal Matrix Pointwise
open MeasureTheory
def D2 (m n : ℕ) : (Fin m × Fin n -> ℝ) ≃ₜ Matrix (Fin m) (Fin n) ℝ where
 toEquiv := (B5 m n).toEquiv
 continuous_toFun := C7 m n
 continuous_invFun := H3 m n
instance instSecondCountableMatrix (m n : ℕ) :
  SecondCountableTopology (Matrix (Fin m) (Fin n) ℝ) :=
 (D2 m n).symm.isInducing.secondCountableTopology
instance instLocallyCompactMatrix (m n : ℕ) :
  LocallyCompactSpace (Matrix (Fin m) (Fin n) ℝ) :=
 (D2 m n).symm.isClosedEmbedding.locallyCompactSpace
instance instT2Matrix (m n : ℕ) : T2Space (Matrix (Fin m) (Fin n) ℝ) := (D2 m n).symm.isEmbedding.t2Space
instance instPseudoMetrizableMatrix (m n : ℕ) :
  TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin m) (Fin n) ℝ) :=
 (D2 m n).symm.isInducing.pseudoMetrizableSpace
lemma B6 {m n : ℕ} (i : Fin m) (j : Fin n) :
  Continuous (fun M : Matrix (Fin m) (Fin n) ℝ => M i j) :=
 (continuous_apply (i, j)).comp (H3 m n)
lemma G7 {m n : ℕ} (i : Fin m) (j : Fin n) :
  Measurable (fun M : Matrix (Fin m) (Fin n) ℝ => M i j) :=
 (B6 i j).measurable
lemma P6 {m n : ℕ} {c : ℝ} (hc : 0 < c) (S : Set (Matrix (Fin m) (Fin n) ℝ)) :
  A7 m n (c • S) = ENNReal.ofReal (c ^ (m * n)) * A7 m n S := by
 let e : (Fin m × Fin n -> ℝ) ≃ᵐ Matrix (Fin m) (Fin n) ℝ := (D2 m n).toMeasurableEquiv;have a0 : MeasurePreserving e volume (A7 m n) := G2 m n
 have a1 : e ⁻¹' (c • S) = c • (e ⁻¹' S) := by
  ext f;simp only [Set.mem_preimage, Set.mem_smul_set];constructor
  · rintro ⟨M, hM, hEq⟩
    refine ⟨e.symm M, by simpa using hM, ?_⟩
    apply e.injective;change (B5 m n) (c • (B5 m n).symm M) = e f;rw [map_smul, LinearEquiv.apply_symm_apply];exact hEq
  · rintro ⟨g, hg, rfl⟩
    refine ⟨e g, hg, ?_⟩
    change c • (B5 m n) g = (B5 m n) (c • g);rw [map_smul]
 rw [<- a0.measure_preimage_equiv (c • S), <- a0.measure_preimage_equiv S, a1, Measure.addHaar_smul_of_nonneg volume hc.le]
 have a2 : Module.finrank ℝ (Fin m × Fin n -> ℝ) = m * n := by rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
 rw [a2, ENNReal.ofReal_pow hc.le]
lemma H1 {n : ℕ} (A : SLZ n) (i j : Fin n) : (A1 A).1 i j = (A.1 i j : ℝ) := rfl
instance instCountableSLZ (n : ℕ) : Countable (SLZ n) := Function.Injective.countable (fun A B (h : (fun i j => A.1 i j) = (fun i j => B.1 i j)) => by
 ext i j; exact congrFun (congrFun h i) j)
lemma B1 (n : ℕ) :
  Topology.IsClosedEmbedding (fun X : SLR n => X.1) := by
 refine ⟨⟨⟨rfl⟩, fun X Y h => Subtype.ext h⟩, ?_⟩
 have a0 : Set.range (fun X : SLR n => X.1) = {M : M0 n | M.det = 1} := by ext M;simp only [Set.mem_range, Set.mem_ofPred_eq];exact ⟨fun ⟨X, hX⟩ => hX ▸ X.2, fun h => ⟨⟨M, h⟩, rfl⟩⟩
 rw [a0];exact isClosed_eq continuous_id.matrix_det continuous_const
instance instSecondCountableSLR (n : ℕ) : SecondCountableTopology (SLR n) := (B1 n).isInducing.secondCountableTopology
instance instLocallyCompactSLR (n : ℕ) : LocallyCompactSpace (SLR n) := (B1 n).locallyCompactSpace
instance instSigmaCompactSLR (n : ℕ) : SigmaCompactSpace (SLR n) := by
 refine ⟨⟨fun k => D1 (k : ℝ), fun k => E0 (k : ℝ), ?_⟩⟩
 ext X;simp only [Set.mem_iUnion, Set.mem_univ, iff_true];obtain ⟨k, hk⟩ := exists_nat_ge (A3 X.1);exact ⟨k, hk⟩
instance instT2SLR (n : ℕ) : T2Space (SLR n) := (B1 n).isEmbedding.t2Space
instance instPseudoMetrizableSLR (n : ℕ) : TopologicalSpace.PseudoMetrizableSpace (SLR n) := (B1 n).isInducing.pseudoMetrizableSpace
instance instRegularSlMeasure (n : ℕ) [NeZero n] : (A0 n).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (A0 n)
lemma L3 (n : ℕ) [NeZero n] :
  Measure.map Inv.inv (A0 n) = A0 n := by
 let μ := A0 n;let ν : Measure (SLR n) := Measure.map Inv.inv μ;have a0 : Measurable (Inv.inv : SLR n -> SLR n) := continuous_inv.measurable
 have b2 : ν.IsMulLeftInvariant := by
  refine ⟨fun g => ?_⟩
  rw [Measure.map_map (continuous_const_mul g).measurable a0]
  have a9 : ((g * ·) ∘ Inv.inv : SLR n -> SLR n) = Inv.inv ∘ (· * g⁻¹) := by ext X; simp [mul_inv_rev]
  rw [a9, <- Measure.map_map a0 (continuous_mul_const g⁻¹).measurable, D0]
 have a2 : IsFiniteMeasureOnCompacts ν := by
  refine ⟨fun K hK => ?_⟩
  rw [Measure.map_apply a0 hK.isClosed.measurableSet]
  have a3 : (Inv.inv : SLR n -> SLR n) ⁻¹' K = Inv.inv '' K := by ext X; simp
  rw [a3];exact (hK.image continuous_inv).measure_lt_top
 have a1 : ν.IsOpenPosMeasure := by
  refine ⟨fun U hU hne => ?_⟩
  rw [Measure.map_apply a0 hU.measurableSet]
  have a4 : ((Inv.inv : SLR n -> SLR n) ⁻¹' U).Nonempty := by
   obtain ⟨x, hx⟩ := hne
   exact ⟨x⁻¹, by simpa using hx⟩
  exact (hU.preimage continuous_inv).measure_ne_zero μ a4
 have b3 : ν.IsHaarMeasure := { toIsFiniteMeasureOnCompacts := a2, toIsOpenPosMeasure := a1 };have b5 : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν;let c : U0 := Measure.haarScalarFactor ν μ;have hc : ν = c • μ := Measure.isMulLeftInvariant_eq_smul_of_regular ν μ
 have h2 : Measure.map Inv.inv (Measure.map Inv.inv μ) = c ^ 2 • μ := by change Measure.map Inv.inv ν = c ^ 2 • μ;rw [hc, Measure.map_smul];change c • ν = c ^ 2 • μ;rw [hc, smul_smul, pow_two]
 have a5 : μ = c ^ 2 • μ := by
  rw [Measure.map_map a0 a0] at h2
  have b6 : (Inv.inv ∘ Inv.inv : SLR n -> SLR n) = id := by ext X; simp
  rw [b6, Measure.map_id] at h2;exact h2
 have a6 : 0 < n := NeZero.pos n;let K : Set (SLR n) := D1 ((n : ℝ) + 1);have b0 : μ K < ⊤ := I4 ((n : ℝ) + 1)
 have a7 : 0 < μ K := by
  have hU : IsOpen {X : SLR n | A3 X.1 < (n : ℝ) + 1} := isOpen_lt (E1.comp (B1 n).continuous) continuous_const
  have a8 : (1 : SLR n) ∈ {X : SLR n | A3 X.1 < (n : ℝ) + 1} := by
   change A3 (1 : M0 n) < (n : ℝ) + 1
   have b7 : A6 (1 : M0 n) = (n : ℝ) := by unfold A6;simp [Matrix.one_apply]
   rw [A3, b7]
   have c0 : Real.sqrt (n : ℝ) <= (n : ℝ) := by
    have h1 : (1 : ℝ) <= (n : ℝ) := by exact_mod_cast a6
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
   linarith
  have b4 : {X : SLR n | A3 X.1 < (n : ℝ) + 1} ⊆ K := fun X hX => by
   change A3 X.1 <= (n : ℝ) + 1;exact le_of_lt hX
  exact lt_of_lt_of_le (hU.measure_pos μ ⟨1, a8⟩) (measure_mono b4)
 have b1 : c ^ 2 * μ K = 1 ^ 2 * μ K := by
  conv_rhs => rw [one_pow, one_mul, a5]
  simp
 have b8 : c ^ 2 = 1 ^ 2 := (ENNReal.mul_left_inj a7.ne' b0.ne).mp b1;have b9 : c = 1 := (ENNReal.pow_right_strictMono two_ne_zero).injective b8;change ν = μ;rw [hc, b9, one_smul]
def B2 {n : ℕ} (g : SLR n) : SLR n := E5 g⁻¹
lemma M5 {n : ℕ} (g h : SLR n) :
  B2 (g * h) = B2 g * B2 h := by
 ext i j;change (((g * h)⁻¹).1ᵀ) i j = ((g⁻¹).1ᵀ * (h⁻¹).1ᵀ) i j;rw [mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]
lemma G3 {n : ℕ} (g : SLR n) :
  B2 (B2 g) = g := by
 have h : (B2 g)⁻¹ = E5 g := by
  apply inv_eq_of_mul_eq_one_right;ext i j;change ((g⁻¹).1ᵀ * g.1ᵀ) i j = (1 : M0 n) i j;have h1 : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have h2 : (g⁻¹).1ᵀ * g.1ᵀ = 1 := by rw [<- Matrix.transpose_mul, h1, Matrix.transpose_one]
  exact congrFun (congrFun h2 i) j
 ext i j;change ((B2 g)⁻¹).1ᵀ i j = g.1 i j;rw [h];simp [E5]
lemma I5 (n : ℕ) : Continuous (B2 (n := n)) := by rw [(B1 n).isInducing.continuous_iff];change Continuous (fun g : SLR n => (g⁻¹).1ᵀ);exact ((B1 n).continuous.comp continuous_inv).matrix_transpose
lemma J0 (n : ℕ) [NeZero n] :
  MeasurePreserving (B2 (n := n)) (A0 n) (A0 n) := by
 refine ⟨(I5 n).measurable, ?_⟩
 have a0 : Continuous (E5 (n := n)) := by rw [(B1 n).isInducing.continuous_iff];exact (B1 n).continuous.matrix_transpose
 have a1 : Measure.map (E5 (n := n)) (A0 n) = A0 n := by ext s hs;rw [Measure.map_apply a0.measurable hs];exact O7 s
 have a2 : (B2 (n := n)) = E5 ∘ Inv.inv := rfl;rw [a2, <- Measure.map_map a0.measurable continuous_inv.measurable, L3 n, a1]
def E7 {n : ℕ} (γ : SLZ n) : SLZ n := ⟨(γ⁻¹).1ᵀ, by rw [Matrix.det_transpose, (γ⁻¹).2]⟩
lemma F4 {n : ℕ} (γ : SLZ n) :
  A1 (E7 γ) = B2 (A1 γ) := by
 have a0 : A1 γ⁻¹ = (A1 γ)⁻¹ := map_inv A1 γ;ext i j;change ((γ⁻¹).1 j i : ℝ) = ((A1 γ)⁻¹).1 j i;rw [<- a0];rfl
def D8 (n : ℕ) : Set (SLR n) :=
 let ε : ℝ := 1 / (4 * (Real.sqrt (n : ℝ) + 1))
 {X : SLR n | A3 (X.1 - 1) < ε /\ A3 ((X⁻¹).1 - 1) < ε}
lemma J1 (n : ℕ) : IsOpen (D8 n) := by
 unfold D8;have a0 : Continuous (fun X : SLR n => A3 (X.1 - 1)) := E1.comp ((B1 n).continuous.sub continuous_const);have a1 : Continuous (fun X : SLR n => A3 ((X⁻¹).1 - 1)) := E1.comp (((B1 n).continuous.comp continuous_inv).sub continuous_const)
 exact (isOpen_lt a0 continuous_const).inter (isOpen_lt a1 continuous_const)
lemma K3 (n : ℕ) : (1 : SLR n) ∈ D8 n := by
 unfold D8
 have a0 : 0 < 1 / (4 * (Real.sqrt (n : ℝ) + 1)) := by positivity
 have h0 : A3 ((1 : M0 n) - 1) = 0 := by rw [sub_self, A3, A6]; simp
 refine ⟨?_, ?_⟩
 · change A3 ((1 : M0 n) - 1) < _
   rwa [h0]
 · rw [inv_one]
   change A3 ((1 : M0 n) - 1) < _
   rwa [h0]
lemma I1 {n : ℕ} {X Y : SLR n} {γ : SLZ n} (hX : X ∈ D8 n) (hY : Y ∈ D8 n) (h : X * A1 γ = Y) :
  γ = 1 := by
 have a3 : (A1 γ).1 = (X⁻¹).1 * Y.1 := by
  have : A1 γ = X⁻¹ * Y := by rw [<- h, inv_mul_cancel_left]
  rw [this]; rfl
 have a4 : (A1 γ).1 - 1 = (X⁻¹).1 * (Y.1 - 1) + ((X⁻¹).1 - 1) := by rw [a3, Matrix.mul_sub, Matrix.mul_one, sub_add_sub_cancel]
 set ε : ℝ := 1 / (4 * (Real.sqrt (n : ℝ) + 1))
 have a1 : 0 < ε := by positivity
 have a2 : A3 (1 : M0 n) = Real.sqrt (n : ℝ) := by rw [A3];congr 1;unfold A6;simp [Matrix.one_apply]
 have a0 : A3 (X⁻¹).1 <= Real.sqrt (n : ℝ) + ε := by
  have a7 : (X⁻¹).1 = 1 + ((X⁻¹).1 - 1) := by abel
  calc
   A3 (X⁻¹).1 = A3 (1 + ((X⁻¹).1 - 1)) := by rw [<- a7]
   _ <= A3 (1 : M0 n) + A3 ((X⁻¹).1 - 1) := I9 _ _
   _ <= Real.sqrt (n : ℝ) + ε := by rw [a2]; linarith [hX.2]
 have a8 : A3 ((A1 γ).1 - 1) < 1 := by
  have b8 : A3 ((A1 γ).1 - 1) <= A3 ((X⁻¹).1 * (Y.1 - 1)) + A3 ((X⁻¹).1 - 1) := by rw [a4]; exact I9 _ _
  have b9 : A3 ((X⁻¹).1 * (Y.1 - 1)) <= A3 (X⁻¹).1 * A3 (Y.1 - 1) := K6 _ _
  have b7 : A3 (X⁻¹).1 * A3 (Y.1 - 1) <= (Real.sqrt (n : ℝ) + ε) * ε := by
   refine mul_le_mul a0 hY.1.le (I8 _) ?_
   positivity
  have b3 : ε <= 1 / 4 := by
   have a9 : (4 : ℝ) <= 4 * (Real.sqrt (n : ℝ) + 1) := by linarith [Real.sqrt_nonneg (n : ℝ)]
   exact one_div_le_one_div_of_le (by norm_num) a9
  have b0 : (Real.sqrt (n : ℝ) + ε) * ε <= 1 / 2 := by
   have b4 : Real.sqrt (n : ℝ) + ε <= Real.sqrt (n : ℝ) + 1 := by linarith
   have h1 : (Real.sqrt (n : ℝ) + ε) * ε <= (Real.sqrt (n : ℝ) + 1) * ε := mul_le_mul_of_nonneg_right b4 a1.le
   have h2 : (Real.sqrt (n : ℝ) + 1) * ε = 1 / 4 := by
    have b5 : Real.sqrt (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [ε]; field_simp [b5]
   linarith
  linarith [hX.2]
 ext i j
 have b6 : |((γ.1 i j : ℝ) - ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℝ))| < 1 := by
  have h1 := J5 ((A1 γ).1 - 1) i j
  have b1 : ((A1 γ).1 - 1) i j = (γ.1 i j : ℝ) - ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℝ) := by simp [H1, Matrix.one_apply]
  rw [b1] at h1;linarith
 have b2 : |(γ.1 i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j : ℤ)| < 1 := by
  have a5 : ((|γ.1 i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j| : ℤ) : ℝ) < (1 : ℝ) := by simpa [Int.cast_abs, Int.cast_sub] using b6
  exact_mod_cast a5
 have a6 : γ.1 i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j = 0 := Int.abs_lt_one_iff.mp b2;exact sub_eq_zero.mp a6
lemma E2 (n : ℕ) :
  ∃ g : ℕ -> SLR n, (⋃ k : ℕ, (fun X : SLR n => (g k)⁻¹ * X) ⁻¹' D8 n) = Set.univ := by
 let U : SLR n -> Set (SLR n) := fun a => (fun X : SLR n => a⁻¹ * X) ⁻¹' D8 n;have a4 : ∀ a : SLR n, IsOpen (U a) := fun a => (J1 n).preimage (continuous_const_mul a⁻¹)
 have a1 : (⋃ a : SLR n, U a) = Set.univ := by
  ext X;simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨X, by simp [U, K3]⟩
 obtain ⟨s, a2, a0⟩ := TopologicalSpace.isOpen_iUnion_countable U a4;rw [a1] at a0
 have a5 : s.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp;have : (1 : SLR n) ∈ (Set.univ : Set (SLR n)) := Set.mem_univ _;rw [<- a0, hemp] at this
  simp at this
 obtain ⟨g, a3⟩ := a2.exists_eq_range a5
 refine ⟨g, ?_⟩
 rw [<- a0, a3];ext X;simp [U]
noncomputable def A2 (n : ℕ) : Set (SLR n) :=
 let g := (E2 n).choose;let U : ℕ -> Set (SLR n) := fun k => (fun X : SLR n => (g k)⁻¹ * X) ⁻¹' D8 n
 ⋃ k : ℕ, U k \ ⋃ j ∈ Finset.range k, ⋃ γ : SLZ n, (fun X : SLR n => X * A1 γ) ⁻¹' U j
lemma B0 (n : ℕ) : MeasurableSet (A2 n) := by
 unfold A2;let g := (E2 n).choose;let U : ℕ -> Set (SLR n) := fun k => (fun X : SLR n => (g k)⁻¹ * X) ⁻¹' D8 n;have a0 : ∀ k : ℕ, MeasurableSet (U k) := fun k => ((J1 n).preimage (continuous_const_mul (g k)⁻¹)).measurableSet
 refine MeasurableSet.iUnion fun k => (a0 k).diff ?_
 refine MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ => ?_
 refine MeasurableSet.iUnion fun γ => (a0 j).preimage (continuous_mul_const _).measurable
lemma A9 (n : ℕ) (X : SLR n) :
   ∃! γ : SLZ n, X * A1 γ ∈ A2 n := by
 let g := (E2 n).choose;have b1 := (E2 n).choose_spec;let U : ℕ -> Set (SLR n) := fun k => (fun Y : SLR n => (g k)⁻¹ * Y) ⁻¹' D8 n
 have a9 : ∀ k : ℕ, ∀ Y : SLR n, ∀ δ : SLZ n, Y ∈ U k -> Y * A1 δ ∈ U k -> δ = 1 := by
   intro k Y δ h1 h2
   exact I1 h1 h2 (by group)
 have a6 : ∃ k : ℕ, ∃ γ : SLZ n, X * A1 γ ∈ U k := by
   have b2 : X ∈ ⋃ k : ℕ, U k := by rw [b1]; exact Set.mem_univ X
   obtain ⟨k, hk⟩ := Set.mem_iUnion.mp b2
   exact ⟨k, 1, by simpa using hk⟩
 classical
 let a1 : ℕ := Nat.find a6;have a3 : ∃ γ : SLZ n, X * A1 γ ∈ U a1 := Nat.find_spec a6
 have a4 : ∀ j < a1, ∀ γ : SLZ n, X * A1 γ ∉ U j := by intro j hj γ hγ;exact Nat.find_min a6 hj ⟨γ, hγ⟩
 obtain ⟨a0, a2⟩ := a3
 refine ⟨a0, ?_, ?_⟩
 · refine Set.mem_iUnion.mpr ⟨a1, a2, ?_⟩
   simp only [Set.mem_iUnion, not_exists];intro j hj δ a8;have a7 : j < a1 := Finset.mem_range.mp hj
   have b3 : (X * A1 a0) * A1 δ = X * A1 (a0 * δ) := by rw [map_mul, mul_assoc]
   rw [Set.mem_preimage, b3] at a8;exact a4 j a7 (a0 * δ) a8
 · intro γ hγ
   obtain ⟨k, a5, b0⟩ := Set.mem_iUnion.mp hγ;have b4 : a1 <= k := Nat.find_min' a6 ⟨γ, a5⟩
   have b5 : k <= a1 := by
    by_contra a7
    push Not at a7
    have b6 : X * A1 γ ∈ ⋃ j ∈ Finset.range k, ⋃ δ : SLZ n, (fun Y : SLR n => Y * A1 δ) ⁻¹' U j := by
     refine Set.mem_iUnion.mpr ⟨a1, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr a7, Set.mem_iUnion.mpr ⟨γ⁻¹ * a0, ?_⟩⟩⟩
     rw [Set.mem_preimage, map_mul, map_inv, <- mul_assoc, mul_assoc X, mul_inv_cancel, mul_one];exact a2
    exact b0 b6
   have b7 : k = a1 := le_antisymm b5 b4;subst b7
   have a8 : a0⁻¹ * γ = 1 := by
    refine a9 a1 (X * A1 a0) (a0⁻¹ * γ) a2 ?_
    rw [map_mul, map_inv, <- mul_assoc, mul_assoc X, mul_inv_cancel, mul_one];exact a5
   have : a0 * (a0⁻¹ * γ) = a0 * 1 := congrArg (a0 * ·) a8
   simpa [<- mul_assoc] using this
lemma D4 {n : ℕ} {F : SLR n -> U0} (hF : Measurable F) :
  ∫⁻ g : SLR n, F g ∂(A0 n) = ∫⁻ g in A2 n, (∑' γ : SLZ n, F (g * A1 γ)) ∂(A0 n) := by
 let S : SLZ n -> Set (SLR n) := fun γ => (fun g : SLR n => g * A1 γ) ⁻¹' A2 n;have a1 : ∀ γ : SLZ n, MeasurableSet (S γ) := fun γ => (B0 n).preimage (continuous_mul_const _).measurable
 have a2 : Pairwise (Function.onFun Disjoint S) := by intro γ₁ γ₂ hne;change Disjoint (S γ₁) (S γ₂);rw [Set.disjoint_left];intro g h1 h2;exact hne ((A9 n g).unique h1 h2)
 have a3 : (⋃ γ : SLZ n, S γ) = Set.univ := by ext g;simp only [Set.mem_iUnion, Set.mem_univ, iff_true];exact (A9 n g).exists
 have h1 : ∫⁻ g : SLR n, F g ∂(A0 n) = ∑' γ : SLZ n, ∫⁻ g in S γ, F g ∂(A0 n) := by rw [<- setLIntegral_univ, <- a3, lintegral_iUnion a1 a2]
 rw [h1]
 have h2 : ∀ γ : SLZ n, (∫⁻ g in S γ, F g ∂(A0 n)) = ∫⁻ h in A2 n, F (h * A1 γ⁻¹) ∂(A0 n) := by
  intro γ
  let φ : SLR n ≃ᵐ SLR n :=
   { toFun := fun g => g * A1 γ
     invFun := fun h => h * A1 γ⁻¹
     left_inv := fun g => by dsimp only; rw [mul_assoc, <- map_mul, mul_inv_cancel, map_one, mul_one]
     right_inv := fun h => by dsimp only; rw [mul_assoc, <- map_mul, inv_mul_cancel, map_one, mul_one]
     measurable_toFun := (continuous_mul_const _).measurable
     measurable_invFun := (continuous_mul_const _).measurable }
  have a5 : MeasurePreserving φ (A0 n) (A0 n) := ⟨φ.measurable, D0 (A1 γ)⟩;have h := a5.setLIntegral_comp_preimage_emb φ.measurableEmbedding (fun h => F (h * A1 γ⁻¹)) (A2 n)
  have a4 : (fun g : SLR n => F (φ g * A1 γ⁻¹)) = F := by ext g; simp [φ, mul_assoc]
  rw [a4] at h;exact h
 simp_rw [h2];have a0 : ∀ γ : SLZ n, Measurable (fun h : SLR n => F (h * A1 γ⁻¹)) := fun γ => hF.comp (continuous_mul_const _).measurable;rw [<- lintegral_tsum fun γ => (a0 γ).aemeasurable]
 refine setLIntegral_congr_fun (B0 n) fun g _ => ?_
 exact Equiv.tsum_eq (Equiv.inv (SLZ n)) (fun γ => F (g * A1 γ))
lemma H5 {n : ℕ}
  {D₁ D₂ : Set (SLR n)} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
  (h1 : ∀ g : SLR n, ∃! γ : SLZ n, g * A1 γ ∈ D₁)
  (h2 : ∀ g : SLR n, ∃! γ : SLZ n, g * A1 γ ∈ D₂)
  {H : SLR n -> U0} (hH : Measurable H)
  (hH_inv : ∀ (g : SLR n) (γ : SLZ n), H (g * A1 γ) = H g) :
  ∫⁻ g in D₁, H g ∂(A0 n) = ∫⁻ g in D₂, H g ∂(A0 n) := by
 have a5 : ∀ g : SLR n, (∑' γ : SLZ n, Set.indicator D₂ (fun _ => (1 : U0)) (g * A1 γ)) = 1 := by
  intro g;obtain ⟨a0, a1, a2⟩ := h2 g;rw [tsum_eq_single a0]
  · simp [Set.indicator_of_mem a1]
  · intro γ hne;have a3 : g * A1 γ ∉ D₂ := fun a4 => hne (a2 γ a4);simp [Set.indicator_of_notMem a3]
 have a6 : ∀ h : SLR n, (∑' γ : SLZ n, Set.indicator D₁ (fun _ => (1 : U0)) (h * A1 γ⁻¹)) = 1 := by
  intro h;obtain ⟨a0, a1, a2⟩ := h1 h;rw [tsum_eq_single a0⁻¹]
  · simp [Set.indicator_of_mem a1]
  · intro γ hne
    have a3 : h * A1 γ⁻¹ ∉ D₁ := by
     intro a4;have : γ⁻¹ = a0 := a2 γ⁻¹ a4
     exact hne (by rw [<- this, inv_inv])
    rw [Set.indicator_of_notMem a3]
 calc
  ∫⁻ g in D₁, H g ∂(A0 n)
     = ∫⁻ g in D₁, (∑' γ : SLZ n, Set.indicator D₂ (fun _ => (1 : U0)) (g * A1 γ) * H g) ∂(A0 n) := by
      refine setLIntegral_congr_fun hD₁ fun g _ => ?_
      rw [ENNReal.tsum_mul_right, a5 g, one_mul]
  _ = ∑' γ : SLZ n, ∫⁻ g in D₁, Set.indicator D₂ (fun _ => (1 : U0)) (g * A1 γ) * H g ∂(A0 n) := by rw [lintegral_tsum];intro γ;exact (((measurable_const.indicator hD₂).comp (continuous_mul_const _).measurable).mul hH).aemeasurable
  _ = ∑' γ : SLZ n, ∫⁻ h in D₂, Set.indicator D₁ (fun _ => (1 : U0)) (h * A1 γ⁻¹) * H h ∂(A0 n) := by
      refine tsum_congr fun γ => ?_
      let φ : SLR n ≃ᵐ SLR n :=
        { toFun := fun g => g * A1 γ
          invFun := fun h => h * A1 γ⁻¹
          left_inv := fun g => by dsimp only; rw [mul_assoc, <- map_mul, mul_inv_cancel, map_one, mul_one]
          right_inv := fun h => by dsimp only; rw [mul_assoc, <- map_mul, inv_mul_cancel, map_one, mul_one]
          measurable_toFun := (continuous_mul_const _).measurable
          measurable_invFun := (continuous_mul_const _).measurable }
      have a8 : MeasurePreserving φ (A0 n) (A0 n) := ⟨φ.measurable, D0 (A1 γ)⟩;rw [<- lintegral_indicator hD₁, <- lintegral_indicator hD₂]
      have a7 := a8.lintegral_comp (f := fun h => Set.indicator D₂ (fun h => Set.indicator D₁ (fun _ => (1 : U0)) (h * A1 γ⁻¹) * H h) h) (((measurable_const.indicator hD₁).comp (continuous_mul_const _).measurable |>.mul hH).indicator hD₂)
      rw [<- a7]
      refine lintegral_congr fun g => ?_
      by_cases hg1 : g ∈ D₁ <;> by_cases hg2 : g * A1 γ ∈ D₂
      · simp [φ, Set.indicator_of_mem hg1, Set.indicator_of_mem hg2, hH_inv g γ]
      · simp [φ, Set.indicator_of_mem hg1, Set.indicator_of_notMem hg2]
      · simp [φ, Set.indicator_of_notMem hg1, Set.indicator_of_mem hg2]
      · simp [φ, Set.indicator_of_notMem hg1, Set.indicator_of_notMem hg2]
  _ = ∫⁻ h in D₂, (∑' γ : SLZ n, Set.indicator D₁ (fun _ => (1 : U0)) (h * A1 γ⁻¹) * H h) ∂(A0 n) := by rw [<- lintegral_tsum];intro γ;exact (((measurable_const.indicator hD₁).comp (continuous_mul_const _).measurable).mul hH).aemeasurable
  _ = ∫⁻ h in D₂, H h ∂(A0 n) := by
      refine setLIntegral_congr_fun hD₂ fun h _ => ?_
      rw [ENNReal.tsum_mul_right, a6 h, one_mul]
lemma K4 {n : ℕ} [NeZero n]
  {H : SLR n -> U0} (hH : Measurable H)
  (hH_inv : ∀ (g : SLR n) (γ : SLZ n), H (g * A1 γ) = H g) :
  ∫⁻ g in A2 n, H (B2 g) ∂(A0 n) = ∫⁻ g in A2 n, H g ∂(A0 n) := by
 let e : SLR n ≃ᵐ SLR n :=
  { toFun := B2
    invFun := B2
    left_inv := G3
    right_inv := G3
    measurable_toFun := (I5 n).measurable
    measurable_invFun := (I5 n).measurable }
 have a7 : MeasurePreserving e (A0 n) (A0 n) := J0 n;let a3 : Set (SLR n) := e ⁻¹' A2 n;have a1 : MeasurableSet a3 := (B0 n).preimage e.measurable
 have a2 : ∀ g : SLR n, ∃! γ : SLZ n, g * A1 γ ∈ a3 := by
  intro g;obtain ⟨δ, a8, a6⟩ := A9 n (B2 g)
  refine ⟨E7 δ, ?_, ?_⟩
  · show B2 (g * A1 (E7 δ)) ∈ A2 n
    rw [M5, F4, G3];exact a8
  · intro γ hγ
    have h1 : B2 g * A1 (E7 γ) ∈ A2 n := by rw [F4, <- M5];exact hγ
    have h2 : E7 γ = δ := a6 _ h1;have h3 : E7 (E7 γ) = E7 δ := congrArg E7 h2
    have a4 : E7 (E7 γ) = γ := by apply U3;rw [F4, F4, G3]
    rwa [a4] at h3
 have a5 := a7.setLIntegral_comp_preimage_emb e.measurableEmbedding H (A2 n);rw [<- a5]
 have a0 : ∀ (g : SLR n) (γ : SLZ n), H (e (g * A1 γ)) = H (e g) := by
  intro g γ
  show H (B2 (g * A1 γ)) = H (B2 g)
  rw [M5, <- F4, hH_inv]
 exact H5 (B0 n) a1 (A9 n) a2 (hH.comp e.measurable) a0
lemma K1 : A0 1 (A2 1) = 1 := by
 have a1 : A2 1 = Set.univ := by
  ext X;simp only [Set.mem_univ, iff_true];obtain ⟨γ, a6, _⟩ := A9 1 X
  have a3 : γ = 1 := by
    ext i j; fin_cases i; fin_cases j;have hd := γ.2
    simp at hd
    exact hd
  simpa [a3] using a6
 rw [a1, G4 MeasurableSet.univ, H9 Nat.one_pos];simp only [Nat.cast_one, one_mul]
 have a2 : {M : Matrix (Fin 1) (Fin 1) ℝ |
    ∃ t ∈ Set.Ioc (0 : ℝ) 1, ∃ X ∈ (Set.univ : Set (SLR 1)), M = t • X.1} =
    {M : Matrix (Fin 1) (Fin 1) ℝ | M 0 0 ∈ Set.Ioc (0 : ℝ) 1} := by
  ext M;simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and];constructor
  · rintro ⟨t, ht, X, rfl⟩
    have a5 : X.1 0 0 = 1 := by simpa [Matrix.det_fin_one] using X.2
    simpa [a5] using ht
  · intro hM
    refine ⟨M 0 0, hM, 1, ?_⟩
    ext i j; fin_cases i; fin_cases j; simp
 have a0 : MeasurableSet {M : Matrix (Fin 1) (Fin 1) ℝ | M 0 0 ∈ Set.Ioc (0 : ℝ) 1} := measurableSet_Ioc.preimage (G7 0 0)
 rw [a2, A7, Measure.map_apply (C7 1 1).measurable a0]
 have a4 : (B5 1 1) ⁻¹' {M : Matrix (Fin 1) (Fin 1) ℝ | M 0 0 ∈ Set.Ioc (0 : ℝ) 1} = Set.pi Set.univ (fun _ : Fin 1 × Fin 1 => Set.Ioc (0 : ℝ) 1) := by
  ext f;simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const, B5];constructor
  · intro h p; rcases p with ⟨i, j⟩; fin_cases i; fin_cases j; exact h
  · intro h; exact h (0, 0)
 rw [a4, MeasureTheory.volume_pi_pi];simp
lemma R4 {m : ℕ} (hm : 0 < m) {E : Set (SLR m)} (hE : MeasurableSet E)
  {φ : ℝ -> U0} (hφ : Measurable φ) :
  ∫⁻ B in {B : Matrix (Fin m) (Fin m) ℝ | 0 < B.det /\ B8 B ∈ E}, φ (B.det ^ ((1 : ℝ) / m)) ∂(A7 m m) = A0 m E * ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((m : ℝ) * u ^ (m * m - 1)) * φ u := by
 have c0 : ∀ {F : Set (SLR m)}, MeasurableSet F -> A0 m F < ⊤ -> ∫⁻ B in {B : Matrix (Fin m) (Fin m) ℝ | 0 < B.det /\ B8 B ∈ F}, φ (B.det ^ ((1 : ℝ) / m)) ∂(A7 m m) = A0 m F * ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((m : ℝ) * u ^ (m * m - 1)) * φ u := by
  intro F hF d2
  let S : Set (Matrix (Fin m) (Fin m) ℝ) := {B | 0 < B.det /\ B8 B ∈ F}
  have f6 : MeasurableSet S := (measurableSet_lt measurable_const continuous_id.matrix_det.measurable).inter (hF.preimage C9);let b0 : Matrix (Fin m) (Fin m) ℝ -> ℝ := fun B => B.det ^ ((1 : ℝ) / m);have a0 : Measurable b0 := continuous_id.matrix_det.measurable.pow_const _;let a7 : Measure ℝ := ((A7 m m).restrict S).map b0
  let a3 : ℝ -> U0 := Set.indicator (Set.Ioi (0 : ℝ)) (fun u => A0 m F * ENNReal.ofReal ((m : ℝ) * u ^ (m * m - 1)))
  have b9 : Measurable a3 := (measurable_const.mul (Measurable.ennreal_ofReal (by fun_prop))).indicator measurableSet_Ioi
  let a1 : Measure ℝ := volume.withDensity a3
  have a9 : ∀ R : ℝ, a7 (Set.Iic R) = a1 (Set.Iic R) := by
    intro R;rw [Measure.map_apply a0 measurableSet_Iic, Measure.restrict_apply (measurableSet_Iic.preimage a0)];rw [withDensity_apply _ measurableSet_Iic]
    by_cases hR : 0 < R
    ·
      have e8 : b0 ⁻¹' Set.Iic R ∩ S =
          {B : Matrix (Fin m) (Fin m) ℝ | ∃ t ∈ Set.Ioc (0 : ℝ) R, ∃ X ∈ F, B = t • X.1} := by
        ext B;simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, S, Set.mem_ofPred_eq, b0];constructor
        · rintro ⟨hle, a4, hproj⟩
          refine ⟨B.det ^ ((1 : ℝ) / m), ⟨Real.rpow_pos_of_pos a4 _, hle⟩, B8 B, hproj, ?_⟩
          ext i j;rw [C4 hm a4, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, <- mul_assoc, <- Real.rpow_add a4]
          have : (1 : ℝ) / (m : ℝ) + -(1 : ℝ) / (m : ℝ) = 0 := by ring
          rw [this, Real.rpow_zero, one_mul]
        · rintro ⟨t, ⟨ht0, htR⟩, X, hX, rfl⟩
          have c5 : (t • X.1).det = t ^ m := by rw [Matrix.det_smul, Fintype.card_fin, X.2, mul_one]
          have c6 : (t ^ m) ^ ((1 : ℝ) / m) = t := by
            have a8 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne';rw [<- Real.rpow_natCast, <- Real.rpow_mul ht0.le]
            have : (m : ℝ) * ((1 : ℝ) / (m : ℝ)) = 1 := by field_simp [a8]
            rw [this, Real.rpow_one]
          have a2 : 0 < (t • X.1).det := by rw [c5]; positivity
          have a5 : B8 (t • X.1) = X := by
            ext i j;rw [C4 hm a2, c5, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, <- mul_assoc]
            have e9 : (t ^ m) ^ (-(1 : ℝ) / m) * t = 1 := by
             have a8 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne';rw [<- Real.rpow_natCast, <- Real.rpow_mul ht0.le]
             have : (m : ℝ) * (-(1 : ℝ) / (m : ℝ)) = -1 := by field_simp [a8]
             rw [this, Real.rpow_neg_one, inv_mul_cancel₀ ht0.ne']
            rw [e9, one_mul]
          exact ⟨by rw [c5, c6]; exact htR, a2, by rw [a5]; exact hX⟩
      rw [e8]
      have d7 : {B : Matrix (Fin m) (Fin m) ℝ | ∃ t ∈ Set.Ioc (0 : ℝ) R, ∃ X ∈ F, B = t • X.1} = R • {B : Matrix (Fin m) (Fin m) ℝ | ∃ s ∈ Set.Ioc (0 : ℝ) 1, ∃ X ∈ F, B = s • X.1} := by
        ext B;simp only [Set.mem_ofPred_eq, Set.mem_smul_set];constructor
        · rintro ⟨t, ⟨ht0, htR⟩, X, hX, rfl⟩
          refine ⟨(t / R) • X.1, ⟨t / R, ⟨div_pos ht0 hR, (div_le_one hR).mpr htR⟩, X, hX, rfl⟩, ?_⟩
          rw [smul_smul, mul_div_cancel₀ _ hR.ne']
        · rintro ⟨B₀, ⟨s, ⟨hs0, hs1⟩, X, hX, rfl⟩, rfl⟩
          refine ⟨R * s, ⟨mul_pos hR hs0, by nlinarith⟩, X, hX, ?_⟩
          rw [smul_smul]
      rw [d7, P6 hR, <- H9 hm]
      have c1 : A7 m m (B8 ⁻¹' F ∩ C8 m) = ENNReal.ofReal ((1 : ℝ) / m) * A0 m F := by
        rw [G4 hF, <- mul_assoc]
        have h1 : ENNReal.ofReal ((1 : ℝ) / m) * (m : U0) = 1 := by
          rw [<- ENNReal.ofReal_natCast m, <- ENNReal.ofReal_mul (by positivity)]
          have a8 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne';rw [one_div_mul_cancel a8, ENNReal.ofReal_one]
        rw [h1, one_mul]
      rw [c1]
      have f0 : (∫⁻ u in Set.Iic R, a3 u) = A0 m F * ENNReal.ofReal (R ^ (m * m) / m) := by
        have c7 : Set.Iic R ∩ Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) R := by ext u; simp [Set.mem_Ioc, Set.mem_Iic, Set.mem_Ioi, and_comm]
        rw [<- lintegral_indicator measurableSet_Iic]
        have d3 : Set.indicator (Set.Iic R) a3 = Set.indicator (Set.Ioc (0 : ℝ) R) (fun u => A0 m F * ENNReal.ofReal ((m : ℝ) * u ^ (m * m - 1))) := by ext u;simp only [a3, Set.indicator_indicator, c7]
        rw [d3, lintegral_indicator measurableSet_Ioc, lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop))]
        congr 1
        have f1 : ∫⁻ u in Set.Ioc (0 : ℝ) R, ENNReal.ofReal ((m : ℝ) * u ^ (m * m - 1)) = ENNReal.ofReal (∫ u in (0 : ℝ)..R, (m : ℝ) * u ^ (m * m - 1)) := by
          rw [intervalIntegral.integral_of_le hR.le, <- ofReal_integral_eq_lintegral_ofReal]
          · exact ((continuous_const.mul (continuous_pow _)).integrableOn_Icc).mono_set
             Set.Ioc_subset_Icc_self
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            exact mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hu.1.le _)
        rw [f1, intervalIntegral.integral_const_mul, integral_pow];have b6 : 0 < m * m := Nat.mul_pos hm hm;have b7 : m * m - 1 + 1 = m * m := Nat.sub_add_cancel b6
        have e3 : ((m * m - 1 : ℕ) : ℝ) + 1 = ((m * m : ℕ) : ℝ) := by exact_mod_cast b7
        rw [b7, e3, zero_pow b6.ne', sub_zero];congr 1;have e4 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        push_cast
        field_simp [e4]
      rw [f0, <- mul_assoc, <- ENNReal.ofReal_mul (pow_nonneg hR.le _), mul_comm _ (A0 m F)];congr 2; ring
    · push Not at hR
      have d8 : b0 ⁻¹' Set.Iic R ∩ S = ∅ := by ext B;simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, b0];intro hle a4;linarith [Real.rpow_pos_of_pos a4 ((1 : ℝ) / m)]
      rw [d8, measure_empty]
      symm
      rw [<- lintegral_indicator measurableSet_Iic]
      have e5 : ∀ u : ℝ, Set.indicator (Set.Iic R) a3 u = 0 := by
        intro u
        by_cases hu : u <= R
        · have c8 : u ∉ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi, not_lt]; linarith
          simp [Set.indicator_of_mem (show u ∈ Set.Iic R from hu), a3, Set.indicator_of_notMem c8]
        · simp [Set.indicator_of_notMem (show u ∉ Set.Iic R from hu)]
      simp_rw [e5, lintegral_zero]
  have d9 : ∀ R : ℝ, a1 (Set.Iic R) < ⊤ := by
    intro R;have b8 : 0 < max 1 R := lt_of_lt_of_le zero_lt_one (le_max_left 1 R);have b2 : a1 (Set.Iic R) <= a1 (Set.Iic (max 1 R)) := measure_mono (Set.Iic_subset_Iic.mpr (le_max_right 1 R))
    have d4 : a1 (Set.Iic (max 1 R)) < ⊤ := by
      rw [<- a9 (max 1 R), Measure.map_apply a0 measurableSet_Iic, Measure.restrict_apply (measurableSet_Iic.preimage a0)]
      have f2 : b0 ⁻¹' Set.Iic (max 1 R) ∩ S ⊆ (max 1 R) • (B8 ⁻¹' F ∩ C8 m) := by
        intro B ⟨hle, a4, hproj⟩
        refine ⟨(max 1 R)⁻¹ • B, ?_, smul_inv_smul₀ b8.ne' B⟩
        have b3 : ((max 1 R)⁻¹ • B).det = (max 1 R)⁻¹ ^ m * B.det := by rw [Matrix.det_smul, Fintype.card_fin]
        have a2 : 0 < ((max 1 R)⁻¹ • B).det := by rw [b3]; positivity
        have d5 : ((max 1 R)⁻¹ • B).det <= 1 := by
          rw [b3]
          have e6 : B.det <= (max 1 R) ^ m := by
            have h1 : (B.det ^ ((1 : ℝ) / m)) ^ m <= (max 1 R) ^ m := pow_le_pow_left₀ (Real.rpow_nonneg a4.le _) hle m;have a8 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne';rw [<- Real.rpow_natCast, <- Real.rpow_mul a4.le] at h1
            have f3 : (1 : ℝ) / (m : ℝ) * (m : ℝ) = 1 := by field_simp [a8]
            rwa [f3, Real.rpow_one] at h1
          rw [inv_pow]
          exact (inv_mul_le_iff₀ (pow_pos b8 m)).mpr (by simpa using e6)
        refine ⟨?_, ⟨a2, d5⟩⟩
        have a5 : B8 ((max 1 R)⁻¹ • B) = B8 B := by
          ext i j;rw [C4 hm a2, C4 hm a4, b3, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, <- mul_assoc]
          have c9 : ((max 1 R)⁻¹ ^ m * B.det) ^ (-(1 : ℝ) / m) * (max 1 R)⁻¹ = B.det ^ (-(1 : ℝ) / m) := by
            rw [Real.mul_rpow (pow_nonneg (inv_nonneg.mpr b8.le) m) a4.le]
            have h1 : ((max 1 R)⁻¹ ^ m) ^ (-(1 : ℝ) / m) = max 1 R := by
             have a8 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne';rw [<- Real.rpow_natCast, <- Real.rpow_mul (inv_nonneg.mpr b8.le)]
             have : (m : ℝ) * (-(1 : ℝ) / (m : ℝ)) = -1 := by field_simp [a8]
             rw [this, Real.rpow_neg_one, inv_inv]
            rw [h1, mul_right_comm, mul_inv_cancel₀ b8.ne', one_mul]
          rw [c9]
        rwa [Set.mem_preimage, a5]
      refine lt_of_le_of_lt (measure_mono f2) ?_
      rw [P6 b8]
      have c2 : A7 m m (B8 ⁻¹' F ∩ C8 m) < ⊤ := by
        have h1 := G4 (n := m) hF;rw [h1] at d2
        rcases ENNReal.mul_lt_top_iff.mp d2 with ⟨_, h⟩ | h | h
        · exact h
        · simp [hm.ne'] at h
        · rw [h]; exact ENNReal.zero_lt_top
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top c2
    exact lt_of_le_of_lt b2 d4
  have c3 : ∀ k : ℕ, a7.restrict (Set.Iic (k : ℝ)) = a1.restrict (Set.Iic (k : ℝ)) := by
    intro k
    have f7 : IsFiniteMeasure (a7.restrict (Set.Iic (k : ℝ))) := ⟨by rw [Measure.restrict_apply_univ, a9]; exact d9 k⟩
    have f8 : IsFiniteMeasure (a1.restrict (Set.Iic (k : ℝ))) := ⟨by rw [Measure.restrict_apply_univ]; exact d9 k⟩
    refine Measure.ext_of_Iic _ _ fun R => ?_
    rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Iic, a9]
  have e0 : a7 = a1 := by
    ext A hA
    have e1 : (⋃ k : ℕ, A ∩ Set.Iic (k : ℝ)) = A := by
      ext x;simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iic];constructor
      · rintro ⟨_, hx, _⟩; exact hx
      · intro hx;obtain ⟨k, hk⟩ := exists_nat_ge x;exact ⟨k, hx, hk⟩
    have b2 : Monotone (fun k : ℕ => A ∩ Set.Iic (k : ℝ)) := fun a b hab x hx => by
      refine ⟨hx.1, ?_⟩
      change x <= (b : ℝ)
      exact le_trans hx.2 (by exact_mod_cast hab)
    rw [<- e1, b2.measure_iUnion, b2.measure_iUnion]
    refine iSup_congr fun k => ?_
    have hk := congrArg (fun ν : Measure ℝ => ν A) (c3 k);simpa only [Measure.restrict_apply hA] using hk
  calc
    ∫⁻ B in S, φ (b0 B) ∂(A7 m m)
        = ∫⁻ u : ℝ, φ u ∂a7 := (lintegral_map hφ a0).symm
    _ = ∫⁻ u : ℝ, φ u ∂a1 := by rw [e0]
    _ = ∫⁻ u : ℝ, a3 u * φ u := lintegral_withDensity_eq_lintegral_mul volume b9 hφ
    _ = ∫⁻ u in Set.Ioi (0 : ℝ), (A0 m F * ENNReal.ofReal ((m : ℝ) * u ^ (m * m - 1))) * φ u := by
          rw [<- lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun u => ?_
          by_cases hu : u ∈ Set.Ioi (0 : ℝ)
          · simp [a3, Set.indicator_of_mem hu]
          · simp [a3, Set.indicator_of_notMem hu]
    _ = A0 m F * ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((m : ℝ) * u ^ (m * m - 1)) * φ u := by
          simp_rw [mul_assoc]
          have e2 : Measurable (fun u : ℝ => ENNReal.ofReal ((m : ℝ) * u ^ (m * m - 1)) * φ u) := (Measurable.ennreal_ofReal (by fun_prop)).mul hφ
          exact lintegral_const_mul (A0 m F) e2
 let Ek : ℕ -> Set (SLR m) := fun k => E ∩ D1 (k : ℝ);have b4 : ∀ k : ℕ, MeasurableSet (Ek k) := fun k => hE.inter (E0 (k : ℝ)).isClosed.measurableSet
 have b5 : Monotone Ek := fun a b hab X hX => by
  refine ⟨hX.1, ?_⟩
  change A3 X.1 <= (b : ℝ)
  exact le_trans hX.2 (by exact_mod_cast hab)
 have b1 : (⋃ k : ℕ, Ek k) = E := by
  ext X;simp only [Set.mem_iUnion, Ek, Set.mem_inter_iff];constructor
  · rintro ⟨_, h1, _⟩; exact h1
  · intro h1;obtain ⟨k, hk⟩ := exists_nat_ge (A3 X.1);exact ⟨k, h1, hk⟩
 have d6 : ∀ k : ℕ, A0 m (Ek k) < ⊤ := fun k => lt_of_le_of_lt (measure_mono Set.inter_subset_right) (I4 (k : ℝ))
 let Sk : ℕ -> Set (Matrix (Fin m) (Fin m) ℝ) := fun k =>
  {B | 0 < B.det /\ B8 B ∈ Ek k}
 have d0 : Monotone Sk := fun a b hab B hB => ⟨hB.1, b5 hab hB.2⟩
 have c4 : (⋃ k : ℕ, Sk k) = {B | 0 < B.det /\ B8 B ∈ E} := by ext B;simp only [Set.mem_iUnion, Sk, Set.mem_ofPred_eq];rw [<- b1];simp only [Set.mem_iUnion, exists_and_left]
 rw [<- c4, <- b1];have a6 : ∀ k : ℕ, MeasurableSet (Sk k) := fun k => (measurableSet_lt measurable_const continuous_id.matrix_det.measurable).inter ((b4 k).preimage C9)
 have d1 : (∫⁻ B in ⋃ k : ℕ, Sk k, φ (B.det ^ ((1 : ℝ) / m)) ∂(A7 m m)) = ⨆ k : ℕ, ∫⁻ B in Sk k, φ (B.det ^ ((1 : ℝ) / m)) ∂(A7 m m) := by
  rw [<- lintegral_indicator (MeasurableSet.iUnion a6)]
  have f4 : Set.indicator (⋃ k : ℕ, Sk k) (fun B => φ (B.det ^ ((1 : ℝ) / m))) = fun B => ⨆ k : ℕ, Set.indicator (Sk k) (fun B => φ (B.det ^ ((1 : ℝ) / m))) B := by
    ext B
    by_cases hB : B ∈ ⋃ k : ℕ, Sk k
    · rw [Set.indicator_of_mem hB]
      obtain ⟨f5, e7⟩ := Set.mem_iUnion.mp hB
      refine le_antisymm ?_ (iSup_le fun k => by
        by_cases hk : B ∈ Sk k
        · simp [Set.indicator_of_mem hk]
        · simp [Set.indicator_of_notMem hk])
      exact le_iSup_of_le f5 (by simp [Set.indicator_of_mem e7])
    · rw [Set.indicator_of_notMem hB]
      symm
      refine le_antisymm (iSup_le fun k => ?_) bot_le
      have c8 : B ∉ Sk k := fun hk => hB (Set.mem_iUnion.mpr ⟨k, hk⟩);simp [Set.indicator_of_notMem c8]
  rw [f4, lintegral_iSup]
  · exact iSup_congr fun k => lintegral_indicator (a6 k) _
  · intro k;exact (hφ.comp (continuous_id.matrix_det.measurable.pow_const _)).indicator (a6 k)
  · intro a b hab B
    dsimp only
    by_cases ha : B ∈ Sk a
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (d0 hab ha)]
    · rw [Set.indicator_of_notMem ha]; exact bot_le
 rw [d1, b5.measure_iUnion, ENNReal.iSup_mul];exact iSup_congr fun k => c0 (b4 k) (d6 k)
def D9 {n : ℕ} (v : Fin n -> ℤ) : Prop := (Finset.univ.gcd fun i => (v i).natAbs) = 1
lemma W3 {n : ℕ} (hn : 0 < n) : D9 (Pi.single (⟨0, hn⟩ : Fin n) (1 : ℤ) : Fin n -> ℤ) := by
 unfold D9
 refine Nat.eq_one_of_dvd_one ?_
 have h1 := Finset.gcd_dvd (s := (Finset.univ : Finset (Fin n))) (f := fun i => ((Pi.single (⟨0, hn⟩ : Fin n) (1 : ℤ) : Fin n -> ℤ) i).natAbs) (Finset.mem_univ ⟨0, hn⟩);simpa using h1
lemma Q5 {n : ℕ} {v : Fin n -> ℤ} (hv : D9 v) : v ≠ 0 := by
 intro h0;rw [h0] at hv;unfold D9 at hv
 have a0 : (Finset.univ.gcd fun i : Fin n => ((0 : Fin n -> ℤ) i).natAbs) = 0 := by rw [Finset.gcd_eq_zero_iff]; intro i _; simp
 rw [a0] at hv;exact Nat.zero_ne_one hv
lemma N8 {n : ℕ} (U : SLZ n) {v : Fin n -> ℤ} (hv : D9 v) :
  D9 (U.1 *ᵥ v) := by
 unfold D9 at hv ⊢;set d := Finset.univ.gcd fun i : Fin n => ((U.1 *ᵥ v) i).natAbs;have a1 : ∀ i : Fin n, (d : ℤ) ∣ (U.1 *ᵥ v) i := fun i => Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
 have a2 : ∀ j : Fin n, (d : ℤ) ∣ v j := by
  intro j
  have a3 : v = (U⁻¹).1 *ᵥ (U.1 *ᵥ v) := by rw [Matrix.mulVec_mulVec];have h1 : (U⁻¹).1 * U.1 = 1 := congrArg Subtype.val (inv_mul_cancel U);rw [h1, Matrix.one_mulVec]
  rw [a3, Matrix.mulVec, dotProduct];exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (a1 k) _
 have a0 : d ∣ Finset.univ.gcd fun j : Fin n => (v j).natAbs := Finset.dvd_gcd fun j _ => Int.natCast_dvd.mp (a2 j);rw [hv] at a0;exact Nat.eq_one_of_dvd_one a0
lemma N9 (m : ℕ) (hm : 1 <= m) {v : Fin (m + 1) -> ℤ} (hv : D9 v) :
  ∃ U : SLZ (m + 1), U.1 *ᵥ Pi.single (0 : Fin (m + 1)) (1 : ℤ) = v := by
 have b0 : m - 1 + 2 = m + 1 := by omega
 let e := finCongr b0;let v' : Fin (m - 1 + 2) -> ℤ := v ∘ e
 have a5 : v' ≠ 0 := by intro h0;apply Q5 hv;ext i;have := congrFun h0 (e.symm i);simpa [v'] using this
 obtain ⟨U', b3, a4⟩ := N5 (m - 1) v' a5
 let U : SLZ (m + 1) := ⟨Matrix.of fun i j => U'.1 (e.symm i) (e.symm j), by
    have h1 : (Matrix.of fun i j => U'.1 (e.symm i) (e.symm j)) = U'.1.submatrix e.symm e.symm := rfl
    rw [h1, Matrix.det_submatrix_equiv_self, U'.2]⟩
 have a2 : D9 (U.1 *ᵥ v) := N8 U hv
 have a1 : ∀ i : Fin (m + 1), (U.1 *ᵥ v) i = (U'.1 *ᵥ v') (e.symm i) := by intro i;simp only [Matrix.mulVec, dotProduct, U, Matrix.of_apply, v', Function.comp_apply];have h1 := Equiv.sum_comp e.symm (fun k => U'.1 (e.symm i) k * v (e k));simpa using h1
 have a0 : ∀ i : Fin (m + 1), i ≠ 0 -> (U.1 *ᵥ v) i = 0 := by
  intro i hi;rw [a1 i]
  have a7 : e.symm i ≠ 0 := by intro h0; apply hi; ext;have := congrArg Fin.val h0;simpa [e] using this
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr a7;rw [<- hj];exact a4 j
 have a8 : 0 < (U.1 *ᵥ v) 0 := by
  rw [a1 0]
  have b1 : e.symm 0 = 0 := by ext; simp [e]
  rwa [b1]
 have a3 : (U.1 *ᵥ v) 0 = 1 := by
  have a9 : (Finset.univ.gcd fun i : Fin (m + 1) => ((U.1 *ᵥ v) i).natAbs) = ((U.1 *ᵥ v) 0).natAbs := by
    refine Nat.dvd_antisymm (Finset.gcd_dvd (Finset.mem_univ 0)) (Finset.dvd_gcd fun i _ => ?_)
    by_cases hi : i = 0
    · subst hi; exact dvd_refl _
    · rw [a0 i hi]; simp
  have b2 : ((U.1 *ᵥ v) 0).natAbs = 1 := by rw [<- a9]; exact a2
  omega
 have a6 : U.1 *ᵥ v = Pi.single (0 : Fin (m + 1)) (1 : ℤ) := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp [a3]
  · simp [hi, a0 i hi]
 refine ⟨U⁻¹, ?_⟩
 rw [<- a6, Matrix.mulVec_mulVec];have h1 : (U⁻¹).1 * U.1 = 1 := congrArg Subtype.val (inv_mul_cancel U);rw [h1, Matrix.one_mulVec]
def D5 {m : ℕ} (k : Fin m -> ℤ) (γ' : SLZ m) : SLZ (m + 1) :=
 let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of fun (i j : Fin (m + 1)) => Fin.cases (Fin.cases (1 : ℤ) k j) (fun i' => Fin.cases (0 : ℤ) (fun j' => γ'.1 i' j') j) i
 ⟨M, by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have a0 : ∑ i : Fin m, (-1 : ℤ) ^ (i.succ : ℕ) * M i.succ 0 * (M.submatrix i.succ.succAbove Fin.succ).det = 0 := Finset.sum_eq_zero fun i _ => by simp [M]
  rw [a0, add_zero]
  have a2 : M 0 0 = 1 := by simp [M]
  have a1 : M.submatrix Fin.succ Fin.succ = γ'.1 := by ext i j; simp [M]
  simp [a2, a1, γ'.2]⟩
@[simp] lemma parabSLZ_apply_zero_zero {m : ℕ} (k : Fin m -> ℤ) (γ' : SLZ m) : (D5 k γ').1 0 0 = 1 := rfl
@[simp] lemma parabSLZ_apply_succ_zero {m : ℕ} (k : Fin m -> ℤ) (γ' : SLZ m) (i : Fin m) : (D5 k γ').1 i.succ 0 = 0 := rfl
@[simp] lemma parabSLZ_apply_zero_succ {m : ℕ} (k : Fin m -> ℤ) (γ' : SLZ m) (j : Fin m) : (D5 k γ').1 0 j.succ = k j := rfl
@[simp] lemma parabSLZ_apply_succ_succ {m : ℕ} (k : Fin m -> ℤ) (γ' : SLZ m) (i j : Fin m) : (D5 k γ').1 i.succ j.succ = γ'.1 i j := rfl
lemma U5 {m : ℕ} (k : Fin m -> ℤ) (γ' : SLZ m) : (D5 k γ').1 *ᵥ (Pi.single (0 : Fin (m + 1)) (1 : ℤ) : Fin (m + 1) -> ℤ) = Pi.single (0 : Fin (m + 1)) (1 : ℤ) := by
 ext i;rw [Matrix.mulVec_single]
 cases i using Fin.cases with
 | zero => simp [D5]
 | succ i' => simp [D5]
lemma U6 (m : ℕ) :
  Function.Injective (fun p : (Fin m -> ℤ) × SLZ m => D5 p.1 p.2) := by
 rintro ⟨k₁, γ₁⟩ ⟨k₂, γ₂⟩ h
 have hk : k₁ = k₂ := by ext j;have := congrFun (congrFun (congrArg Subtype.val h) 0) j.succ;simpa [D5] using this
 have a0 : γ₁ = γ₂ := by ext i j;have := congrFun (congrFun (congrArg Subtype.val h) i.succ) j.succ;simpa [D5] using this
 exact Prod.ext hk a0
lemma O8 {m : ℕ} {γ : SLZ (m + 1)} (hγ : γ.1 *ᵥ (Pi.single (0 : Fin (m + 1)) (1 : ℤ) : Fin (m + 1) -> ℤ) = Pi.single (0 : Fin (m + 1)) (1 : ℤ)) :
   ∃ (k : Fin m -> ℤ) (γ' : SLZ m), γ = D5 k γ' := by
 have a0 : ∀ i : Fin (m + 1), γ.1 i 0 = (Pi.single (0 : Fin (m + 1)) (1 : ℤ) : Fin (m + 1) -> ℤ) i := by intro i;have := congrFun hγ i;simpa [Matrix.mulVec_single] using this
 let k : Fin m -> ℤ := fun j => γ.1 0 j.succ;let B : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => γ.1 i.succ j.succ
 have a1 : B.det = 1 := by
   have hd := γ.2;rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ] at hd
   have a2 : ∑ i : Fin m, (-1 : ℤ) ^ (i.succ : ℕ) * γ.1 i.succ 0 * (γ.1.submatrix i.succ.succAbove Fin.succ).det = 0 := Finset.sum_eq_zero fun i _ => by
      have h0 : γ.1 i.succ 0 = 0 := by simpa using a0 i.succ
      simp [h0]
   rw [a2, add_zero] at hd
   have a4 : γ.1 0 0 = 1 := by simpa using a0 0
   have a3 : γ.1.submatrix Fin.succ Fin.succ = B := by ext i j; rfl
   simpa [a4, a3] using hd
 refine ⟨k, ⟨B, a1⟩, ?_⟩
 ext i j
 cases i using Fin.cases with
 | zero =>
   cases j using Fin.cases with
   | zero => simpa [D5] using a0 0
   | succ j' => simp [D5, k]
 | succ i' =>
   cases j using Fin.cases with
   | zero => simpa [D5] using a0 i'.succ
   | succ j' => simp [D5, B]
noncomputable def B3 {m : ℕ} (hm : 0 < m) (s : ℝ) (B : Matrix (Fin m) (Fin m) ℝ) :
  Matrix (Fin m) (Fin m) ℝ :=
 if 0 <= s then B else Matrix.of fun i j => if i = ⟨0, hm⟩ then -B i j else B i j
lemma R0 {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : s ≠ 0) (B : Matrix (Fin m) (Fin m) ℝ) : (B3 hm s B).det = if 0 < s then B.det else -B.det := by
 by_cases hpos : 0 < s
 · simp [B3, hpos.le, hpos]
 · have a1 : ¬ 0 <= s := by
    intro hle; exact hpos (lt_of_le_of_ne hle hs.symm)
   simp only [B3, a1, hpos, ↓reduceIte];let a0 : Fin m := ⟨0, hm⟩
   have a2 : (Matrix.of fun i j => if i = a0 then -B i j else B i j) = B.updateRow a0 ((-1 : ℝ) • B a0) := by
    ext i j
    by_cases h : i = a0
    · subst h; simp
    · simp [h]
   rw [a2, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, neg_one_mul]
lemma U7 {m : ℕ} (hm : 0 < m) (s : ℝ) (B C : Matrix (Fin m) (Fin m) ℝ) :
   B3 hm s (B * C) = B3 hm s B * C := by
 by_cases h : 0 <= s
 · simp [B3, h]
 · simp only [B3, h, ↓reduceIte]
   ext i j
   by_cases hi : i = ⟨0, hm⟩
   · simp [hi, Matrix.mul_apply, Finset.sum_neg_distrib]
   · simp [hi, Matrix.mul_apply]
lemma W2 {m : ℕ} (hm : 0 < m) (s c : ℝ) (B : Matrix (Fin m) (Fin m) ℝ) :
   B3 hm s (c • B) = c • B3 hm s B := by
 by_cases h : 0 <= s
 · simp [B3, h]
 · simp only [B3, h, ↓reduceIte]
   ext i j
   by_cases hi : i = ⟨0, hm⟩ <;> simp [hi]
lemma K5 {m : ℕ} (hm : 0 < m) (s : ℝ) (B : Matrix (Fin m) (Fin m) ℝ) :
   B3 hm s (B3 hm s B) = B := by
 by_cases h : 0 <= s
 · simp [B3, h]
 · simp only [B3, h, ↓reduceIte]
   ext i j
   by_cases hi : i = ⟨0, hm⟩ <;> simp [hi]
lemma H8 {m : ℕ} (hm : 0 < m) (s : ℝ) :
   MeasurePreserving (B3 hm s) (A7 m m) (A7 m m) := by
 by_cases h : 0 <= s
 · have a7 : B3 hm s = id := by ext B i j; simp [B3, h]
   rw [a7]; exact MeasurePreserving.id _
 · let a0 : Fin m := ⟨0, hm⟩
   let R : Matrix (Fin m) (Fin m) ℝ ≃ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    { toFun := fun B => Matrix.of fun i j => if i = a0 then -B i j else B i j
      invFun := fun B => Matrix.of fun i j => if i = a0 then -B i j else B i j
      left_inv := fun B => by ext i j; by_cases hi : i = a0 <;> simp [hi]
      right_inv := fun B => by ext i j; by_cases hi : i = a0 <;> simp [hi]
      map_add' := fun A B => by ext i j; by_cases hi : i = a0 <;> simp [hi]; ring
      map_smul' := fun c A => by ext i j; by_cases hi : i = a0 <;> simp [hi] }
   have a8 : B3 hm s = R := by ext B i j; simp [B3, h, R, a0]
   rw [a8]
   have a4 : R.toLinearMap.comp R.toLinearMap = LinearMap.id := by
    ext B i j; by_cases hi : i = a0 <;> simp [R, hi]
   have a1 : |LinearMap.det R.toLinearMap| = 1 := by
    have a9 : (LinearMap.det R.toLinearMap) ^ 2 = 1 := by rw [sq, <- LinearMap.det_comp, a4, LinearMap.det_id]
    rcases sq_eq_one_iff.mp a9 with h1 | h1 <;> simp [h1]
   let e := B5 m m;let F : (Fin m × Fin m -> ℝ) →ₗ[ℝ] (Fin m × Fin m -> ℝ) := (e.symm.toLinearMap.comp R.toLinearMap).comp e.toLinearMap;have a3 : LinearMap.det F = LinearMap.det R.toLinearMap := LinearMap.det_conj R.toLinearMap e.symm
   have b0 : LinearMap.det F ≠ 0 := by rw [a3]; intro h0; rw [h0, abs_zero] at a1; norm_num at a1
   have a5 : MeasurePreserving F volume volume := by
    have h1 := Measure.addHaar_preimage_linearMap (μ := (volume : Measure (Fin m × Fin m -> ℝ))) (f := F) b0
    refine ⟨F.continuous_of_finiteDimensional.measurable, ?_⟩
    ext A hA;rw [Measure.map_apply F.continuous_of_finiteDimensional.measurable hA, h1 A, a3, abs_inv, a1];simp
   have a6 : (R : _ -> _) ∘ e = e ∘ F := by ext f i j; simp [F]
   have a2 : Measurable (R : _ -> _) := R.toLinearMap.continuous_of_finiteDimensional.measurable
   refine ⟨a2, ?_⟩
   rw [A7, Measure.map_map a2 (C7 m m).measurable, a6, <- Measure.map_map (C7 m m).measurable F.continuous_of_finiteDimensional.measurable, a5.map_eq]
noncomputable def C6 (m : ℕ) :
  Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ ≃ᵐ (Fin (m + 1) -> ℝ) × (Fin m -> ℝ) × Matrix (Fin m) (Fin m) ℝ where
 toFun M := (fun i => M i 0, fun j => M 0 j.succ, Matrix.of fun i j => M i.succ j.succ)
 invFun p := Matrix.of fun i j => Fin.cases (p.1 i) (fun j' => Fin.cases (p.2.1 j') (fun i' => p.2.2 i' j') i) j
 left_inv M := by
  ext i j
  cases j using Fin.cases with
  | zero => simp
  | succ j' =>
    cases i using Fin.cases with
    | zero => simp
    | succ i' => simp
 right_inv p := by
  rcases p with ⟨x, r, C⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i; simp
  · ext j; simp
  · ext i j; simp
 measurable_toFun := by
  have a0 : Continuous (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ => ((fun i : Fin (m + 1) => M i 0), (fun j : Fin m => M 0 j.succ), Matrix.of fun (i j : Fin m) => M i.succ j.succ)) := by
    refine Continuous.prodMk (continuous_pi fun i => B6 i 0) (Continuous.prodMk (continuous_pi fun j => B6 0 j.succ) ?_)
    have h1 : (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ => Matrix.of fun (i j : Fin m) => M i.succ j.succ) = (D2 m m) ∘ (fun (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (p : Fin m × Fin m) => M p.1.succ p.2.succ) := by ext M i j; rfl
    rw [h1];exact (D2 m m).continuous.comp (continuous_pi fun (p : Fin m × Fin m) => B6 p.1.succ p.2.succ)
  exact a0.measurable
 measurable_invFun := by
  have a1 : ∀ (i j : Fin (m + 1)), Continuous (fun p : (Fin (m + 1) -> ℝ) × (Fin m -> ℝ) × Matrix (Fin m) (Fin m) ℝ => Fin.cases (motive := fun _ => ℝ) (p.1 i) (fun j' => Fin.cases (motive := fun _ => ℝ) (p.2.1 j') (fun i' => p.2.2 i' j') i) j) := by
    intro i j
    by_cases hj : j = 0
    · subst hj;simp only [Fin.cases_zero];exact (continuous_apply i).comp continuous_fst
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
      by_cases hi : i = 0
      · subst hi;simp only [Fin.cases_succ, Fin.cases_zero];exact (continuous_apply j').comp (continuous_fst.comp continuous_snd)
      · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi;simp only [Fin.cases_succ];exact (B6 i' j').comp (continuous_snd.comp continuous_snd)
  have a0 : Continuous (fun p : (Fin (m + 1) -> ℝ) × (Fin m -> ℝ) × Matrix (Fin m) (Fin m) ℝ => Matrix.of fun (i j : Fin (m + 1)) => Fin.cases (motive := fun _ => ℝ) (p.1 i) (fun j' => Fin.cases (motive := fun _ => ℝ) (p.2.1 j') (fun i' => p.2.2 i' j') i) j) := by
    have h1 : (fun p : (Fin (m + 1) -> ℝ) × (Fin m -> ℝ) × Matrix (Fin m) (Fin m) ℝ => Matrix.of fun (i j : Fin (m + 1)) => Fin.cases (motive := fun _ => ℝ) (p.1 i) (fun j' => Fin.cases (motive := fun _ => ℝ) (p.2.1 j') (fun i' => p.2.2 i' j') i) j) = (D2 (m + 1) (m + 1)) ∘ (fun (p : (Fin (m + 1) -> ℝ) × (Fin m -> ℝ) × Matrix (Fin m) (Fin m) ℝ) (q : Fin (m + 1) × Fin (m + 1)) => Fin.cases (motive := fun _ => ℝ) (p.1 q.1) (fun j' => Fin.cases (motive := fun _ => ℝ) (p.2.1 j') (fun i' => p.2.2 i' j') q.1) q.2) := by ext p i j; rfl
    rw [h1];exact (D2 (m + 1) (m + 1)).continuous.comp (continuous_pi fun q => a1 q.1 q.2)
  exact a0.measurable
lemma K2 (m : ℕ) :
  MeasurePreserving (C6 m) (A7 (m + 1) (m + 1)) ((volume : Measure (Fin (m + 1) -> ℝ)).prod ((volume : Measure (Fin m -> ℝ)).prod (A7 m m))) := by
 let a0 : Fin (m + 1) × Fin (m + 1) ≃ Fin (m + 1) ⊕ (Fin m ⊕ (Fin m × Fin m)) :=
  { toFun := fun p => Fin.cases (Sum.inl p.1)
       (fun j' => Fin.cases (Sum.inr (Sum.inl j')) (fun i' => Sum.inr (Sum.inr (i', j'))) p.1)
       p.2
    invFun := fun s => match s with
     | Sum.inl i => (i, 0)
     | Sum.inr (Sum.inl j') => (0, j'.succ)
     | Sum.inr (Sum.inr (i', j')) => (i'.succ, j'.succ)
    left_inv := fun ⟨i, j⟩ => by
     cases j using Fin.cases with
     | zero => simp
     | succ j' =>
       cases i using Fin.cases with
       | zero => simp
       | succ i' => simp
    right_inv := fun s => by
     rcases s with i | j' | ⟨i', j'⟩ <;> simp }
 let e1 : (Fin (m + 1) × Fin (m + 1) -> ℝ) ≃ᵐ (Fin (m + 1) ⊕ (Fin m ⊕ (Fin m × Fin m)) -> ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) a0;let e2 : (Fin (m + 1) ⊕ (Fin m ⊕ (Fin m × Fin m)) -> ℝ) ≃ᵐ (Fin (m + 1) -> ℝ) × (Fin m ⊕ (Fin m × Fin m) -> ℝ) := MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)
 let e3 : (Fin m ⊕ (Fin m × Fin m) -> ℝ) ≃ᵐ (Fin m -> ℝ) × (Fin m × Fin m -> ℝ) := MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ);have a6 : MeasurePreserving e1 volume volume := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) a0;have a7 : MeasurePreserving e2 volume volume := MeasureTheory.volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ)
 have a8 : MeasurePreserving e3 volume volume := MeasureTheory.volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ)
 have a2 : MeasurePreserving (Prod.map (id : (Fin (m + 1) -> ℝ) -> (Fin (m + 1) -> ℝ)) e3) volume volume := by rw [Measure.volume_eq_prod, Measure.volume_eq_prod];exact (MeasurePreserving.id volume).prod a8
 have a3 : MeasurePreserving (B5 m m) volume (A7 m m) := ⟨(C7 m m).measurable, rfl⟩
 have a1 : MeasurePreserving (Prod.map id (Prod.map id (B5 m m)))
    volume
    ((volume : Measure (Fin (m + 1) -> ℝ)).prod ((volume : Measure (Fin m -> ℝ)).prod (A7 m m))) := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod];exact (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod a3)
 have a5 : (C6 m : _ -> _) ∘ (B5 (m + 1) (m + 1)) = Prod.map id (Prod.map id (B5 m m)) ∘ (Prod.map id e3 ∘ (e2 ∘ e1)) := by
  funext f
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) ?_)
  · change f (i, 0) = f (a0.symm (Sum.inl i)); rfl
  · change f (0, j.succ) = f (a0.symm (Sum.inr (Sum.inl j))); rfl
  · ext i j;change f (i.succ, j.succ) = f (a0.symm (Sum.inr (Sum.inr (i, j)))); rfl
 refine ⟨(C6 m).measurable, ?_⟩
 rw [A7, Measure.map_map (C6 m).measurable (C7 (m + 1) (m + 1)).measurable, a5];have a4 := a1.comp (a2.comp (a7.comp a6));exact a4.map_eq
noncomputable def B4 {m : ℕ} (x : Fin (m + 1) -> ℝ) (y : Fin m -> ℝ) (B : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (C6 m).symm (x, (x 0) • y, B + Matrix.of fun i j => x i.succ * y j)
@[simp] lemma blockShear_col0 {m : ℕ} (x : Fin (m + 1) -> ℝ) (y : Fin m -> ℝ) (B : Matrix (Fin m) (Fin m) ℝ) (i : Fin (m + 1)) :
 B4 x y B i 0 = x i := rfl
@[simp] lemma blockShear_top {m : ℕ} (x : Fin (m + 1) -> ℝ) (y : Fin m -> ℝ) (B : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
 B4 x y B 0 j.succ = x 0 * y j := rfl
@[simp] lemma blockShear_bot {m : ℕ} (x : Fin (m + 1) -> ℝ) (y : Fin m -> ℝ) (B : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
 B4 x y B i.succ j.succ = B i j + x i.succ * y j := rfl
lemma O9 {m : ℕ} (x : Fin (m + 1) -> ℝ) (y : Fin m -> ℝ) (B : Matrix (Fin m) (Fin m) ℝ) : (B4 x y B).det = x 0 * B.det := by
 let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun (i j : Fin (m + 1)) => Fin.cases (x i) (fun j' => Fin.cases (0 : ℝ) (fun i' => (1 : Matrix (Fin m) (Fin m) ℝ) i' j') i) j;let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun (i j : Fin (m + 1)) => Fin.cases (Fin.cases (1 : ℝ) y j) (fun i' => Fin.cases (0 : ℝ) (fun j' => B i' j') j) i
 have a4 : B4 x y B = L * U := by
  ext i j;rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases j using Fin.cases with
  | zero =>
    have a0 : ∑ k : Fin m, L i k.succ * U k.succ 0 = 0 := Finset.sum_eq_zero fun k _ => by simp [U]
    rw [a0, add_zero];simp [B4, C6, L, U]
  | succ j' =>
    cases i using Fin.cases with
    | zero =>
      have a0 : ∑ k : Fin m, L 0 k.succ * U k.succ j'.succ = 0 := Finset.sum_eq_zero fun k _ => by simp [L]
      rw [a0, add_zero];simp [B4, C6, L, U]
    | succ i' =>
      have a0 : ∑ k : Fin m, L i'.succ k.succ * U k.succ j'.succ = B i' j' := by simp only [L, U, Matrix.of_apply, Fin.cases_succ, Matrix.one_apply];simp
      rw [a0];simp [B4, C6, L, U, add_comm]
 have a2 : L.det = x 0 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have a0 : ∑ j : Fin m, (-1 : ℝ) ^ (j.succ : ℕ) * L 0 j.succ * (L.submatrix Fin.succ j.succ.succAbove).det = 0 := Finset.sum_eq_zero fun j _ => by simp [L]
  rw [a0, add_zero]
  have a1 : L.submatrix Fin.succ Fin.succ = 1 := by ext i j; simp [L]
  simp [L, a1]
 have a3 : U.det = B.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have a0 : ∑ i : Fin m, (-1 : ℝ) ^ (i.succ : ℕ) * U i.succ 0 * (U.submatrix i.succ.succAbove Fin.succ).det = 0 := Finset.sum_eq_zero fun i _ => by simp [U]
  rw [a0, add_zero]
  have a1 : U.submatrix Fin.succ Fin.succ = B := by ext i j; simp [U]
  simp [U, a1]
 rw [a4, Matrix.det_mul, a2, a3]
lemma R5 {m : ℕ} (x : Fin (m + 1) -> ℝ) (y : Fin m -> ℝ) (B : Matrix (Fin m) (Fin m) ℝ) (k : Fin m -> ℤ) (γ' : SLZ m) :
   B4 x y B * (A1 (D5 k γ')).1 = B4 x (fun j => (k j : ℝ) + ∑ l : Fin m, y l * (γ'.1 l j : ℝ)) (B * (A1 γ').1) := by
 ext i j;rw [Matrix.mul_apply, Fin.sum_univ_succ]
 cases j using Fin.cases with
 | zero =>
   have a0 : ∑ l : Fin m, B4 x y B i l.succ * (A1 (D5 k γ')).1 l.succ 0 = 0 := Finset.sum_eq_zero fun l _ => by simp [H1]
   rw [a0, add_zero];simp [H1]
 | succ j' =>
   cases i using Fin.cases with
   | zero =>
     simp only [blockShear_col0, blockShear_top, H1, parabSLZ_apply_zero_succ, parabSLZ_apply_succ_succ];rw [mul_add, Finset.mul_sum];congr 1
     refine Finset.sum_congr rfl fun l _ => by ring
   | succ i' =>
     simp only [blockShear_col0, blockShear_bot, H1, parabSLZ_apply_zero_succ, parabSLZ_apply_succ_succ, Matrix.mul_apply]
     have a1 : ∑ l : Fin m, (B i' l + x i'.succ * y l) * (γ'.1 l j' : ℝ) = (∑ l : Fin m, B i' l * (γ'.1 l j' : ℝ)) + x i'.succ * (∑ l : Fin m, y l * (γ'.1 l j' : ℝ)) := by
      rw [Finset.mul_sum, <- Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
     rw [a1];ring
lemma T3 {m : ℕ} {F : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ -> U0} (hF : Measurable F) :
  ∫⁻ M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, F M ∂(A7 (m + 1) (m + 1)) = ∫⁻ x : Fin (m + 1) -> ℝ, ENNReal.ofReal (|x 0| ^ m) * ∫⁻ y : Fin m -> ℝ, ∫⁻ B : Matrix (Fin m) (Fin m) ℝ, F (B4 x y B) ∂(A7 m m) := by
 have h1 := (K2 m).lintegral_comp_emb (C6 m).measurableEmbedding (fun p => F ((C6 m).symm p));simp only [MeasurableEquiv.symm_apply_apply] at h1;rw [h1];have a1 : Measurable (fun p : (Fin (m + 1) -> ℝ) × (Fin m -> ℝ) × Matrix (Fin m) (Fin m) ℝ => F ((C6 m).symm p)) := hF.comp (C6 m).symm.measurable
 rw [lintegral_prod _ a1.aemeasurable]
 have b1 : ∀ᵐ x : Fin (m + 1) -> ℝ, x 0 ≠ 0 := by
  rw [ae_iff]
  push Not
  have a9 : {x : Fin (m + 1) -> ℝ | x 0 = 0} = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0) ⁻¹' ({(0 : ℝ)} ×ˢ (Set.univ : Set (Fin m -> ℝ))) := by ext x; simp
  rw [a9, (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).measure_preimage ((measurableSet_singleton 0).prod MeasurableSet.univ).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod];simp
 refine lintegral_congr_ae ?_
 filter_upwards [b1] with x hx0
 have a4 : Measurable (fun q : (Fin m -> ℝ) × Matrix (Fin m) (Fin m) ℝ => F ((C6 m).symm (x, q))) := a1.comp (measurable_const.prodMk measurable_id);rw [lintegral_prod _ a4.aemeasurable];let L : (Fin m -> ℝ) →ₗ[ℝ] (Fin m -> ℝ) := (x 0) • LinearMap.id
 have a2 : LinearMap.det L = (x 0) ^ m := by rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_pi, Fintype.card_fin]
 have b0 : LinearMap.det L ≠ 0 := by rw [a2]; exact pow_ne_zero m hx0
 have a7 : Measure.map L (volume : Measure (Fin m -> ℝ)) = ENNReal.ofReal (|x 0| ^ m)⁻¹ • (volume : Measure (Fin m -> ℝ)) := by have hL := Measure.addHaar_preimage_linearMap (μ := (volume : Measure (Fin m -> ℝ))) (f := L) b0;ext s hs;rw [Measure.map_apply L.continuous_of_finiteDimensional.measurable hs, Measure.smul_apply, smul_eq_mul, hL s, a2, abs_inv, abs_pow]
 let b2 : (Fin m -> ℝ) -> U0 := fun r => ∫⁻ C : Matrix (Fin m) (Fin m) ℝ, F ((C6 m).symm (x, r, C)) ∂(A7 m m);have a3 : Measurable b2 := Measurable.lintegral_prod_right' a4
 have a0 := lintegral_map (μ := (volume : Measure (Fin m -> ℝ))) a3
  L.continuous_of_finiteDimensional.measurable
 rw [a7, lintegral_smul_measure, smul_eq_mul] at a0
 have a5 := congrArg (fun z => ENNReal.ofReal (|x 0| ^ m) * z) a0
 rw [<- mul_assoc, <- ENNReal.ofReal_mul (pow_nonneg (abs_nonneg _) m), mul_inv_cancel₀ (pow_ne_zero m (abs_ne_zero.mpr hx0)), ENNReal.ofReal_one, one_mul] at a5;rw [a5];congr 1
 refine lintegral_congr fun y => ?_
 let a8 : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => x i.succ * y j;have a6 := lintegral_add_right_eq_self (fun B : Matrix (Fin m) (Fin m) ℝ => F ((C6 m).symm (x, (x 0) • y, B))) (μ := A7 m m) a8;exact a6.symm
theorem S4 {m : ℕ} (hm : 1 <= m)
  {f : (Fin (m + 1) -> ℝ) -> U0} (hf : Measurable f) :
  ∫⁻ g in A2 (m + 1), (∑' v : {v : Fin (m + 1) -> ℤ // D9 v}, f (g.1 *ᵥ fun i => (v.1 i : ℝ))) ∂(A0 (m + 1)) = A0 m (A2 m) * ∫⁻ x : Fin (m + 1) -> ℝ, f x := by
 have a0 : 0 < m := by omega
 let n := m + 1;have a4 : 0 < n := Nat.succ_pos m;let b3 : {v : Fin n -> ℤ // D9 v} -> SLZ n := fun v => (N9 m hm v.2).choose;have i2 : ∀ v : {v : Fin n -> ℤ // D9 v}, (b3 v).1 *ᵥ Pi.single (0 : Fin n) (1 : ℤ) = v.1 := fun v => (N9 m hm v.2).choose_spec;let b0 : M0 n -> Fin m -> ℝ := fun M j => M 0 j.succ / M 0 0
 let a3 : M0 n -> Matrix (Fin m) (Fin m) ℝ := fun M => Matrix.of fun i j => M i.succ j.succ - M i.succ 0 * (M 0 j.succ / M 0 0)
 have e6 : ∀ M : M0 n, M 0 0 ≠ 0 -> B4 (fun i => M i 0) (b0 M) (a3 M) = M := by
  intro M h0;ext i j
  cases j using Fin.cases with
  | zero => simp [B4, C6]
  | succ j' =>
    cases i using Fin.cases with
    | zero => simp [B4, C6, b0, mul_div_cancel₀ _ h0]
    | succ i' => simp [B4, C6, b0, a3]
 let DP : Set (SLR n) :=
  {g : SLR n | g.1 0 0 ≠ 0 ∧
    (∀ j : Fin m, b0 g.1 j ∈ Set.Ico (0 : ℝ) 1) ∧
    B8 (B3 a0 (g.1 0 0) (a3 g.1)) ∈ A2 m}
 have b1 : MeasurableSet DP := by
  have h0 : Measurable (fun g : SLR n => g.1 0 0) := ((B6 0 0).comp (B1 n).continuous).measurable;have hy : ∀ j : Fin m, Measurable (fun g : SLR n => b0 g.1 j) := fun j => (((B6 0 j.succ).comp (B1 n).continuous).measurable).div h0
  have hB : Measurable (fun g : SLR n => a3 g.1) := by
    have c1 : (fun g : SLR n => a3 g.1) = (D2 m m) ∘ (fun g (p : Fin m × Fin m) => g.1 p.1.succ p.2.succ - g.1 p.1.succ 0 * b0 g.1 p.2) := by ext g i j; rfl
    rw [c1]
    refine (D2 m m).continuous.measurable.comp (measurable_pi_lambda _ fun p => ?_)
    have h1 : Measurable (fun g : SLR n => g.1 p.1.succ p.2.succ) := ((B6 p.1.succ p.2.succ).comp (B1 n).continuous).measurable;have h2 : Measurable (fun g : SLR n => g.1 p.1.succ 0) := ((B6 p.1.succ 0).comp (B1 n).continuous).measurable;exact h1.sub (h2.mul (hy p.2))
  have l8 : Measurable (fun g : SLR n => B3 a0 (g.1 0 0) (a3 g.1)) := by
    refine Measurable.ite (measurableSet_le measurable_const h0) hB ?_
    have j0 : (fun g : SLR n => Matrix.of fun (i j : Fin m) => if i = ⟨0, a0⟩ then -(a3 g.1) i j else (a3 g.1) i j) = (D2 m m) ∘ (fun g (p : Fin m × Fin m) =>
          if p.1 = ⟨0, a0⟩ then -(a3 g.1) p.1 p.2 else (a3 g.1) p.1 p.2) := by
      ext g i j; rfl
    rw [j0]
    refine (D2 m m).continuous.measurable.comp (measurable_pi_lambda _ fun p => ?_)
    by_cases hi : p.1 = ⟨0, a0⟩
    · simp only [hi, ↓reduceIte];exact ((G7 ⟨0, a0⟩ p.2).comp hB).neg
    · simp only [hi, ↓reduceIte];exact (G7 p.1 p.2).comp hB
  have k4 : DP = ((fun g : SLR n => g.1 0 0) ⁻¹' {(0 : ℝ)})ᶜ ∩ ((⋂ j : Fin m, (fun g : SLR n => b0 g.1 j) ⁻¹' Set.Ico (0 : ℝ) 1) ∩ ((fun g : SLR n => B8 (B3 a0 (g.1 0 0) (a3 g.1))) ⁻¹' A2 m)) := by ext g; simp [DP]
  rw [k4];exact ((measurableSet_singleton (0 : ℝ)).preimage h0).compl.inter ((MeasurableSet.iInter fun j => measurableSet_Ico.preimage (hy j)).inter ((B0 m).preimage (C9.comp l8)))
 have g3 : ∀ g : SLR n, g.1 0 0 ≠ 0 →
    ∃! p : (Fin m -> ℤ) × SLZ m, g * A1 (D5 p.1 p.2) ∈ DP := by
  intro g hg0;have k5 := e6 g.1 hg0
  have o5 : g.1 0 0 * (a3 g.1).det = 1 := by have h1 := O9 (fun i => g.1 i 0) (b0 g.1) (a3 g.1);rw [k5, g.2] at h1;exact h1.symm
  have d1 : 0 < (B3 a0 (g.1 0 0) (a3 g.1)).det := by
    rw [R0 a0 hg0]
    by_cases hpos : 0 < g.1 0 0
    · rw [if_pos hpos]; nlinarith
    · rw [if_neg hpos];have e7 : g.1 0 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hg0;nlinarith
  obtain ⟨c3, k3, e0⟩ := A9 m (B8 (B3 a0 (g.1 0 0) (a3 g.1)));let g4 : Fin m -> ℝ := fun j => ∑ l : Fin m, b0 g.1 l * (c3.1 l j : ℝ);let d2 : Fin m -> ℤ := fun j => -⌊g4 j⌋
  have j1 : ∀ (k : Fin m -> ℤ) (a5 : SLZ m), (g * A1 (D5 k a5)).1 = B4 (fun i => g.1 i 0) (fun j => (k j : ℝ) + ∑ l : Fin m, b0 g.1 l * (a5.1 l j : ℝ)) (a3 g.1 * (A1 a5).1) := by
    intro k a5;rw [Matrix.SpecialLinearGroup.coe_mul]
    conv_lhs => rw [<- k5]
    exact R5 _ _ _ _ _
  have c2 : ∀ (k : Fin m -> ℤ) (a5 : SLZ m), (g * A1 (D5 k a5)).1 0 0 = g.1 0 0 /\ b0 (g * A1 (D5 k a5)).1 = (fun j => (k j : ℝ) + ∑ l : Fin m, b0 g.1 l * (a5.1 l j : ℝ)) /\ a3 (g * A1 (D5 k a5)).1 = a3 g.1 * (A1 a5).1 := by
    intro k a5;have e8 := j1 k a5
    refine ⟨?_, ?_, ?_⟩
    · rw [e8, blockShear_col0]
    · ext j;simp only [b0, e8, blockShear_col0, blockShear_top, mul_div_cancel_left₀ _ hg0]
    · ext i j;simp only [a3, e8, blockShear_col0, blockShear_top, blockShear_bot, Matrix.of_apply, mul_div_cancel_left₀ _ hg0, add_sub_cancel_right]
  have c7 : ∀ (a5 : SLZ m), B8 (B3 a0 (g.1 0 0) (a3 g.1 * (A1 a5).1)) = B8 (B3 a0 (g.1 0 0) (a3 g.1)) * A1 a5 := by
    intro a5;rw [U7]
    have d3 : (B3 a0 (g.1 0 0) (a3 g.1) * (A1 a5).1).det = (B3 a0 (g.1 0 0) (a3 g.1)).det := by rw [Matrix.det_mul, (A1 a5).2, mul_one]
    ext i j
    rw [C4 a0 (by rwa [d3]), Matrix.SpecialLinearGroup.coe_mul, C4 a0 d1, d3, Matrix.smul_mul]
  refine ⟨(d2, c3), ?_, ?_⟩
  · obtain ⟨i7, f2, c1⟩ := c2 d2 c3
    refine ⟨by rwa [i7], ?_, ?_⟩
    · intro j;rw [f2];simp only [d2, Int.cast_neg, neg_add_eq_sub, Set.mem_Ico, g4];exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    · rw [i7, c1, c7];exact k3
  · rintro ⟨k, a5⟩ ⟨_, hy_mem, hB_mem⟩
    obtain ⟨i7, f2, c1⟩ := c2 k a5;rw [i7, c1, c7] at hB_mem;have j2 : a5 = c3 := e0 a5 hB_mem;subst j2
    have l9 : k = d2 := by
      ext j;have hj := hy_mem j;rw [f2] at hj;simp only [Set.mem_Ico] at hj
      have o2 : ⌊g4 j⌋ = -k j := by
        rw [Int.floor_eq_iff];simp only [Int.cast_neg]
        exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
      simp only [d2, o2, neg_neg]
    exact Prod.ext l9 rfl
 have e9 : A0 n {g : SLR n | g.1 0 0 = 0} = 0 := by
  have k6 : MeasurableSet {g : SLR n | g.1 0 0 = 0} := (measurableSet_singleton (0 : ℝ)).preimage ((B6 0 0).comp (B1 n).continuous).measurable
  rw [G4 k6, H9 a4]
  have n1 : {M : M0 n |
      ∃ t ∈ Set.Ioc (0 : ℝ) 1, ∃ X ∈ {g : SLR n | g.1 0 0 = 0}, M = t • X.1} ⊆
      {M : M0 n | M 0 0 = 0} := by
    rintro M ⟨t, _, X, hX, rfl⟩;change t * X.1 0 0 = 0;have o3 : X.1 0 0 = 0 := hX;rw [o3, mul_zero]
  have m0 : A7 n n {M : M0 n | M 0 0 = 0} = 0 := by
    have k7 : {M : M0 n | M 0 0 = 0} = (C6 m) ⁻¹' ({x : Fin n -> ℝ | x 0 = 0} ×ˢ Set.univ) := by ext M; simp [C6]
    have g5 : MeasurableSet {x : Fin n -> ℝ | x 0 = 0} := (measurableSet_singleton (0 : ℝ)).preimage (measurable_pi_apply 0)
    have g6 : (volume : Measure (Fin n -> ℝ)) {x : Fin n -> ℝ | x 0 = 0} = 0 := by
      have d4 : {x : Fin n -> ℝ | x 0 = 0} = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin n => ℝ) 0) ⁻¹' ({(0 : ℝ)} ×ˢ (Set.univ : Set (Fin m -> ℝ))) := by ext x; simp
      rw [d4, (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin n => ℝ) 0).measure_preimage ((measurableSet_singleton 0).prod MeasurableSet.univ).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod];simp
    rw [k7, (K2 m).measure_preimage (g5.prod MeasurableSet.univ).nullMeasurableSet, Measure.prod_prod, g6, zero_mul]
  rw [measure_mono_null n1 m0, mul_zero]
 have f0 : (∫⁻ g in A2 n, (∑' v : {v : Fin n -> ℤ // D9 v}, f (g.1 *ᵥ fun i => (v.1 i : ℝ))) ∂(A0 n)) = ∫⁻ g in DP, f (fun i => g.1 i 0) ∂(A0 n) := by
  let F : SLR n -> U0 := Set.indicator DP (fun g => f (fun i => g.1 i 0));have j3 : Measurable F := (hf.comp (measurable_pi_lambda _ fun i => ((B6 i 0).comp (B1 n).continuous).measurable)).indicator b1;rw [<- lintegral_indicator b1];change _ = ∫⁻ g : SLR n, F g ∂(A0 n);rw [D4 j3]
  have j4 : ∀ᵐ g ∂(A0 n), ∀ γ : SLZ n, (g * A1 γ).1 0 0 ≠ 0 := by
    rw [ae_all_iff];intro γ;rw [ae_iff]
    push Not
    have d4 : {g : SLR n | (g * A1 γ).1 0 0 = 0} = (fun g : SLR n => g * A1 γ) ⁻¹' {h : SLR n | h.1 0 0 = 0} := rfl
    rw [d4, O6];exact e9
  rw [<- lintegral_indicator (B0 n), <- lintegral_indicator (B0 n)]
  refine lintegral_congr_ae ?_
  filter_upwards [j4] with g hg
  by_cases hgd : g ∈ A2 n
  swap
  · simp [Set.indicator_of_notMem hgd]
  rw [Set.indicator_of_mem hgd, Set.indicator_of_mem hgd];let b9 : {v : Fin n -> ℤ // D9 v} × ((Fin m -> ℤ) × SLZ m) -> SLZ n := fun q => b3 q.1 * D5 q.2.1 q.2.2
  have b4 : ∀ q, (b9 q).1 *ᵥ (Pi.single (0 : Fin n) (1 : ℤ) : Fin n -> ℤ) = q.1.1 := by rintro ⟨v, k, a5⟩;dsimp only [b9];rw [Matrix.SpecialLinearGroup.coe_mul, <- Matrix.mulVec_mulVec, U5, i2 v]
  have f5 : Function.Bijective b9 := by
    constructor
    · rintro ⟨v₁, k₁, γ₁⟩ ⟨v₂, k₂, γ₂⟩ h
      have hv : v₁ = v₂ := Subtype.ext <| by
        have h1 := b4 (v₁, k₁, γ₁);have h2 := b4 (v₂, k₂, γ₂);rw [h] at h1;exact h1.symm.trans h2
      subst hv;have hp : D5 k₁ γ₁ = D5 k₂ γ₂ := mul_left_cancel h;exact Prod.ext rfl (U6 m hp)
    · intro γ
      let v : {v : Fin n -> ℤ // D9 v} := ⟨γ.1 *ᵥ (Pi.single (0 : Fin n) (1 : ℤ) : Fin n -> ℤ), N8 γ (W3 a4)⟩
      have m1 : ((b3 v)⁻¹ * γ).1 *ᵥ (Pi.single (0 : Fin n) (1 : ℤ) : Fin n -> ℤ) = Pi.single (0 : Fin n) (1 : ℤ) := by rw [Matrix.SpecialLinearGroup.coe_mul, <- Matrix.mulVec_mulVec];change ((b3 v)⁻¹).1 *ᵥ v.1 = _;rw [<- i2 v, Matrix.mulVec_mulVec];have h1 : ((b3 v)⁻¹).1 * (b3 v).1 = 1 := congrArg Subtype.val (inv_mul_cancel (b3 v));rw [h1, Matrix.one_mulVec]
      obtain ⟨k, a5, o1⟩ := O8 m1
      refine ⟨(v, k, a5), ?_⟩
      dsimp only [b9];rw [<- o1, mul_inv_cancel_left]
  let c0 := Equiv.ofBijective b9 f5;rw [<- Equiv.tsum_eq c0 (fun γ => F (g * A1 γ)), ENNReal.tsum_prod']
  refine tsum_congr fun v => ?_
  obtain ⟨f3, m9, f4⟩ := g3 (g * A1 (b3 v)) (hg (b3 v));rw [tsum_eq_single f3]
  · have g7 : g * A1 (c0 (v, f3)) ∈ DP := by
      simpa [c0, b9, map_mul, mul_assoc] using m9
    simp only [F, Set.indicator_of_mem g7];congr 1;ext i
    have n2 : (g * A1 (c0 (v, f3))).1 *ᵥ (Pi.single (0 : Fin n) (1 : ℝ) : Fin n -> ℝ) = g.1 *ᵥ fun j => (v.1 j : ℝ) := by rw [Matrix.SpecialLinearGroup.coe_mul, <- Matrix.mulVec_mulVec];congr 1;have hZ := b4 (v, f3);ext j;have n0 := congrFun hZ j;simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] at n0 ⊢;simpa [c0, H1] using congrArg (Int.cast : ℤ -> ℝ) n0
    have hi := congrFun n2 i;simpa [Matrix.mulVec_single] using hi.symm
  · intro p hp
    have n3 : g * A1 (c0 (v, p)) ∉ DP := by
      intro g7;apply hp
      exact f4 p (by simpa [c0, b9, map_mul, mul_assoc] using g7)
    simp [F, Set.indicator_of_notMem n3]
 rw [f0];let a2 : Set (M0 n) := C8 n ∩ B8 ⁻¹' DP;have b5 : MeasurableSet a2 := (D6 n).inter (b1.preimage C9)
 have f1 : (∫⁻ g in DP, f (fun i => g.1 i 0) ∂(A0 n)) = (n : U0) * ∫⁻ M in a2, f (fun i => (M.det ^ (-(1 : ℝ) / n)) * M i 0) ∂(A7 n n) := by
  have g8 : Measurable (Set.indicator DP (fun g : SLR n => f (fun i => g.1 i 0))) := (hf.comp (measurable_pi_lambda _ fun i => ((B6 i 0).comp (B1 n).continuous).measurable)).indicator b1;rw [<- lintegral_indicator b1];unfold A0;rw [lintegral_smul_measure, smul_eq_mul, lintegral_map g8 C9];congr 1
  rw [<- lintegral_indicator (D6 n), <- lintegral_indicator b5]
  refine lintegral_congr fun M => ?_
  by_cases hM : M ∈ C8 n
  · by_cases hP : B8 M ∈ DP
    · have f6 : M ∈ a2 := ⟨hM, hP⟩;rw [Set.indicator_of_mem hM, Set.indicator_of_mem hP, Set.indicator_of_mem f6];congr 1;ext i;rw [C4 a4 hM.1, Matrix.smul_apply, smul_eq_mul]
    · have f6 : M ∉ a2 := fun h => hP h.2;rw [Set.indicator_of_mem hM, Set.indicator_of_notMem hP, Set.indicator_of_notMem f6]
  · have f6 : M ∉ a2 := fun h => hM h.1;rw [Set.indicator_of_notMem hM, Set.indicator_of_notMem f6]
 rw [f1];let a7 : M0 n -> U0 := Set.indicator a2 (fun M => f (fun i => (M.det ^ (-(1 : ℝ) / n)) * M i 0));have e1 : Measurable a7 := (hf.comp (measurable_pi_lambda _ fun i => (continuous_id.matrix_det.measurable.pow_const _).mul (G7 i 0))).indicator b5;rw [<- lintegral_indicator b5]
 change (n : U0) * ∫⁻ M, a7 M ∂(A7 n n) = _;rw [T3 e1]
 have m2 : ∀ᵐ x : Fin n -> ℝ, x 0 ≠ 0 := by
  rw [ae_iff]
  push Not
  have d4 : {x : Fin n -> ℝ | x 0 = 0} = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin n => ℝ) 0) ⁻¹' ({(0 : ℝ)} ×ˢ (Set.univ : Set (Fin m -> ℝ))) := by ext x; simp
  rw [d4, (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin n => ℝ) 0).measure_preimage ((measurableSet_singleton 0).prod MeasurableSet.univ).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod];simp
 have c8 : ∀ (x : Fin n -> ℝ), x 0 ≠ 0 -> ∀ (y : Fin m -> ℝ) (B : Matrix (Fin m) (Fin m) ℝ), B4 x y B ∈ a2 ↔ (0 < (B3 a0 (x 0) B).det /\ (B3 a0 (x 0) B).det <= |x 0|⁻¹ /\ (∀ j : Fin m, y j ∈ Set.Ico (0 : ℝ) 1) /\ B8 (B3 a0 (x 0) B) ∈ A2 m) := by
  intro x hx0 y B;have i3 : (B4 x y B).det = x 0 * B.det := O9 x y B;have f7 : (B3 a0 (x 0) B).det = if 0 < x 0 then B.det else -B.det := R0 a0 hx0 B
  have b7 : x 0 * B.det = |x 0| * (B3 a0 (x 0) B).det := by
    rw [f7]
    by_cases hpos : 0 < x 0
    · rw [if_pos hpos, abs_of_pos hpos]
    · have e7 : x 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx0;rw [if_neg hpos, abs_of_neg e7]; ring
  have d5 : (0 < (B4 x y B).det /\ (B4 x y B).det <= 1) ↔ (0 < (B3 a0 (x 0) B).det /\ (B3 a0 (x 0) B).det <= |x 0|⁻¹) := by
    rw [i3, b7]
    have a6 : 0 < |x 0| := abs_pos.mpr hx0
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨pos_of_mul_pos_right h1 a6.le, ?_⟩
      have h3 := (le_inv_mul_iff₀ a6).mpr h2;simpa using h3
    · rintro ⟨h1, h2⟩
      refine ⟨mul_pos a6 h1, ?_⟩
      have h3 : (B3 a0 (x 0) B).det <= |x 0|⁻¹ * 1 := by simpa using h2
      exact (le_inv_mul_iff₀ a6).mp h3
  have c9 : ∀ c4 : 0 < (B4 x y B).det, B8 (B4 x y B) ∈ DP ↔ ((∀ j : Fin m, y j ∈ Set.Ico (0 : ℝ) 1) /\ B8 (B3 a0 (x 0) B) ∈ A2 m) := by
    intro c4;set c : ℝ := (B4 x y B).det ^ (-(1 : ℝ) / n);have a8 : 0 < c := Real.rpow_pos_of_pos c4 _
    have c5 : (B8 (B4 x y B)).1 = c • B4 x y B := by ext i j; rw [C4 a4 c4]
    have n4 : (B8 (B4 x y B)).1 0 0 = c * x 0 := by rw [c5, Matrix.smul_apply, smul_eq_mul, blockShear_col0]
    have j5 : b0 (B8 (B4 x y B)).1 = y := by ext j;simp only [b0, c5, Matrix.smul_apply, smul_eq_mul, blockShear_col0, blockShear_top];field_simp [a8.ne', hx0]
    have j6 : a3 (B8 (B4 x y B)).1 = c • B := by ext i j;simp only [a3, c5, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, blockShear_col0, blockShear_top, blockShear_bot];field_simp [a8.ne', hx0];ring
    have m3 : (0 <= c * x 0) ↔ (0 <= x 0) := ⟨fun h => nonneg_of_mul_nonneg_right h a8, fun h => mul_nonneg a8.le h⟩
    have g9 : B3 a0 (c * x 0) (c • B) = c • B3 a0 (x 0) B := by rw [W2];simp only [B3, m3]
    have d0 : 0 < (B3 a0 (x 0) B).det := by rw [i3, b7] at c4;exact pos_of_mul_pos_right c4 (abs_nonneg _)
    have e2 : B8 (c • B3 a0 (x 0) B) = B8 (B3 a0 (x 0) B) := by
      have hd : (c • B3 a0 (x 0) B).det = c ^ m * (B3 a0 (x 0) B).det := by rw [Matrix.det_smul, Fintype.card_fin]
      have k8 : 0 < (c • B3 a0 (x 0) B).det := by rw [hd]; positivity
      ext i j;rw [C4 a0 k8, C4 a0 d0, hd, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, <- mul_assoc, Real.mul_rpow (pow_nonneg a8.le m) d0.le]
      have f8 : (c ^ m) ^ (-(1 : ℝ) / m) * c = 1 := by
        have b2 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a0.ne';rw [<- Real.rpow_natCast, <- Real.rpow_mul a8.le]
        have : (m : ℝ) * (-(1 : ℝ) / (m : ℝ)) = -1 := by field_simp [b2]
        rw [this, Real.rpow_neg_one, inv_mul_cancel₀ a8.ne']
      rw [show (c ^ m) ^ (-(1 : ℝ) / m) * (B3 a0 (x 0) B).det ^ (-(1 : ℝ) / m) * c = ((c ^ m) ^ (-(1 : ℝ) / m) * c) * (B3 a0 (x 0) B).det ^ (-(1 : ℝ) / m) by ring, f8, one_mul]
    change ((B8 (B4 x y B)).1 0 0 ≠ 0 /\ (∀ j : Fin m, b0 (B8 (B4 x y B)).1 j ∈ Set.Ico (0 : ℝ) 1) /\ B8 (B3 a0 ((B8 (B4 x y B)).1 0 0) (a3 (B8 (B4 x y B)).1)) ∈ A2 m) ↔ _;rw [n4, j5, j6, g9, e2];simp [a8.ne', hx0]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩;obtain ⟨ha, hb⟩ := d5.mp ⟨h1, h2⟩;obtain ⟨hc, hd⟩ := (c9 h1).mp h3;exact ⟨ha, hb, hc, hd⟩
  · rintro ⟨ha, hb, hc, hd⟩;obtain ⟨h1, h2⟩ := d5.mpr ⟨ha, hb⟩;exact ⟨⟨h1, h2⟩, (c9 h1).mpr ⟨hc, hd⟩⟩
 have h4 : ∀ x : Fin n -> ℝ, x 0 ≠ 0 -> ENNReal.ofReal (|x 0| ^ m) * (∫⁻ y : Fin m -> ℝ, ∫⁻ B : Matrix (Fin m) (Fin m) ℝ, a7 (B4 x y B) ∂(A7 m m)) = A0 m (A2 m) * ∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((n : ℝ) * s ^ (n * m - 1)) * f (s⁻¹ • x) := by
  intro x hx0
  have a6 : 0 < |x 0| := abs_pos.mpr hx0
  let i4 : U0 := ∫⁻ B' in {B' : Matrix (Fin m) (Fin m) ℝ | 0 < B'.det /\ B8 B' ∈ A2 m}, Set.indicator (Set.Ioc (0 : ℝ) (|x 0| ^ (-(1 : ℝ) / m))) (fun u => f (((|x 0| * u ^ m) ^ (-(1 : ℝ) / n)) • x)) (B'.det ^ ((1 : ℝ) / m)) ∂(A7 m m)
  have j7 : ∀ y : Fin m -> ℝ, (∫⁻ B : Matrix (Fin m) (Fin m) ℝ, a7 (B4 x y B) ∂(A7 m m)) = Set.indicator (Set.pi Set.univ (fun _ : Fin m => Set.Ico (0 : ℝ) 1)) (fun _ => i4) y := by
    intro y
    by_cases hy : y ∈ Set.pi Set.univ (fun _ : Fin m => Set.Ico (0 : ℝ) 1)
    · rw [Set.indicator_of_mem hy]
      have k9 : ∀ j : Fin m, y j ∈ Set.Ico (0 : ℝ) 1 := fun j => hy j (Set.mem_univ j)
      let eF : Matrix (Fin m) (Fin m) ℝ ≃ᵐ Matrix (Fin m) (Fin m) ℝ :=
        { toFun := B3 a0 (x 0)
          invFun := B3 a0 (x 0)
          left_inv := K5 a0 (x 0)
          right_inv := K5 a0 (x 0)
          measurable_toFun := (H8 a0 (x 0)).measurable
          measurable_invFun := (H8 a0 (x 0)).measurable }
      have n5 : MeasurePreserving eF (A7 m m) (A7 m m) := H8 a0 (x 0);have i5 := n5.lintegral_comp_emb eF.measurableEmbedding (fun B' => a7 (B4 x y (eF.symm B')));simp only [MeasurableEquiv.symm_apply_apply] at i5;rw [i5]
      have l0 : MeasurableSet {B' : Matrix (Fin m) (Fin m) ℝ | 0 < B'.det /\ B8 B' ∈ A2 m} := (measurableSet_lt measurable_const continuous_id.matrix_det.measurable).inter ((B0 m).preimage C9)
      change _ = ∫⁻ B' in {B' : Matrix (Fin m) (Fin m) ℝ | 0 < B'.det /\ B8 B' ∈ A2 m}, _ ∂(A7 m m)
      rw [<- lintegral_indicator l0]
      refine lintegral_congr fun B' => ?_
      have f9 : B3 a0 (x 0) (eF.symm B') = B' := K5 a0 (x 0) B';have b6 := c8 x hx0 y (eF.symm B');rw [f9] at b6
      by_cases hB1 : 0 < B'.det /\ B8 B' ∈ A2 m
      · rw [Set.indicator_of_mem (show B' ∈ {B' : Matrix (Fin m) (Fin m) ℝ | 0 < B'.det /\ B8 B' ∈ A2 m} from hB1)]
        have d6 : 0 < B'.det ^ ((1 : ℝ) / m) := Real.rpow_pos_of_pos hB1.1 _
        have d7 : (B'.det ^ ((1 : ℝ) / m)) ^ m = B'.det := by
          have b2 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a0.ne';rw [<- Real.rpow_natCast, <- Real.rpow_mul hB1.1.le]
          have : (1 : ℝ) / (m : ℝ) * (m : ℝ) = 1 := by field_simp [b2]
          rw [this, Real.rpow_one]
        have e3 : B'.det <= |x 0|⁻¹ ↔ B'.det ^ ((1 : ℝ) / m) <= |x 0| ^ (-(1 : ℝ) / m) := by
          have j8 : |x 0| ^ (-(1 : ℝ) / m) = (|x 0|⁻¹) ^ ((1 : ℝ) / m) := by rw [Real.inv_rpow a6.le, <- Real.rpow_neg a6.le]; congr 1; ring
          rw [j8]
          exact ⟨fun h => Real.rpow_le_rpow hB1.1.le h (by positivity), fun h => by
           have d8 := pow_le_pow_left₀ d6.le h m;rw [d7] at d8;have b2 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a0.ne';rw [<- Real.rpow_natCast, <- Real.rpow_mul (inv_nonneg.mpr a6.le)] at d8
           have : (1 : ℝ) / (m : ℝ) * (m : ℝ) = 1 := by field_simp [b2]
           rwa [this, Real.rpow_one] at d8⟩
        by_cases hB2 : B'.det <= |x 0|⁻¹
        · have hC : B4 x y (eF.symm B') ∈ a2 := b6.mpr ⟨hB1.1, hB2, k9, hB1.2⟩
          have h5 : B'.det ^ ((1 : ℝ) / m) ∈ Set.Ioc (0 : ℝ) (|x 0| ^ (-(1 : ℝ) / m)) := ⟨d6, e3.mp hB2⟩
          simp only [a7, Set.indicator_of_mem hC, Set.indicator_of_mem h5];congr 1
          have h6 : (B4 x y (eF.symm B')).det = |x 0| * B'.det := by
           rw [O9];have g0 := R0 a0 hx0 (eF.symm B');rw [f9] at g0
           by_cases hpos : 0 < x 0
           · rw [if_pos hpos] at g0; rw [abs_of_pos hpos, g0]
           · have e7 : x 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx0;rw [if_neg hpos] at g0; rw [abs_of_neg e7, g0]; ring
          ext i;simp only [h6, d7, Pi.smul_apply, smul_eq_mul, blockShear_col0]
        · have hC : B4 x y (eF.symm B') ∉ a2 := fun h => hB2 (b6.mp h).2.1
          have h5 : B'.det ^ ((1 : ℝ) / m) ∉ Set.Ioc (0 : ℝ) (|x 0| ^ (-(1 : ℝ) / m)) := fun h => hB2 (e3.mpr h.2)
          simp only [a7, Set.indicator_of_notMem hC, Set.indicator_of_notMem h5]
      · rw [Set.indicator_of_notMem (show B' ∉ {B' : Matrix (Fin m) (Fin m) ℝ | 0 < B'.det /\ B8 B' ∈ A2 m} from hB1)]
        have hC : B4 x y (eF.symm B') ∉ a2 := by intro h; obtain ⟨ha, _, _, hd⟩ := b6.mp h; exact hB1 ⟨ha, hd⟩
        simp only [a7, Set.indicator_of_notMem hC]
    · rw [Set.indicator_of_notMem hy]
      have m4 : ∀ B : Matrix (Fin m) (Fin m) ℝ, a7 (B4 x y B) = 0 := by
        intro B
        have hC : B4 x y B ∉ a2 := by intro h;apply hy;intro j _;exact ((c8 x hx0 y B).mp h).2.2.1 j
        simp only [a7, Set.indicator_of_notMem hC]
      simp_rw [m4, lintegral_zero]
  simp_rw [j7];rw [lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ico), lintegral_const, Measure.restrict_apply_univ, MeasureTheory.volume_pi_pi];simp only [Real.volume_Ico, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one, mul_one]
  have h7 : Measurable (Set.indicator (Set.Ioc (0 : ℝ) (|x 0| ^ (-(1 : ℝ) / m))) (fun u : ℝ => f (((|x 0| * u ^ m) ^ (-(1 : ℝ) / n)) • x))) := (hf.comp (((measurable_const.mul (measurable_id.pow_const m)).pow_const _).smul measurable_const)).indicator
      measurableSet_Ioc
  rw [show i4 = A0 m (A2 m) * ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((m : ℝ) * u ^ (m * m - 1)) * Set.indicator (Set.Ioc (0 : ℝ) (|x 0| ^ (-(1 : ℝ) / m))) (fun u => f (((|x 0| * u ^ m) ^ (-(1 : ℝ) / n)) • x)) u from R4 a0 (B0 m) h7]
  rw [<- mul_assoc, mul_comm (ENNReal.ofReal (|x 0| ^ m)), mul_assoc]
  congr 1
  set a1 : ℝ := |x 0| ^ (-(1 : ℝ) / m)
  have a9 : 0 < a1 := Real.rpow_pos_of_pos a6 _
  have g1 : (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((m : ℝ) * u ^ (m * m - 1)) * Set.indicator (Set.Ioc (0 : ℝ) a1) (fun u => f (((|x 0| * u ^ m) ^ (-(1 : ℝ) / n)) • x)) u) = ∫⁻ u in Set.Ioc (0 : ℝ) a1, ENNReal.ofReal ((m : ℝ) * u ^ (m * m - 1)) * f (((|x 0| * u ^ m) ^ (-(1 : ℝ) / n)) • x) := by
    rw [<- lintegral_indicator measurableSet_Ioi, <- lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ Set.Ioc (0 : ℝ) a1
    · simp [Set.indicator_of_mem hu, Set.indicator_of_mem (show u ∈ Set.Ioi (0 : ℝ) from hu.1)]
    · by_cases hu0 : 0 < u
      · simp [Set.indicator_of_notMem hu, Set.indicator_of_mem (show u ∈ Set.Ioi (0 : ℝ) from hu0)]
      · simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu0)]
  rw [g1];let g : ℝ -> ℝ := fun s => a1 * s ^ ((n : ℝ) / m);let g' : ℝ -> ℝ := fun s => a1 * ((n : ℝ) / m) * s ^ ((n : ℝ) / m - 1)
  have l1 : g '' Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) a1 := by
    ext u;simp only [Set.mem_image, Set.mem_Ioc, g];constructor
    · rintro ⟨s, ⟨b8, hs1⟩, rfl⟩
      refine ⟨mul_pos a9 (Real.rpow_pos_of_pos b8 _), ?_⟩
      have o6 : s ^ ((n : ℝ) / m) <= 1 := Real.rpow_le_one b8.le hs1 (by positivity)
      nlinarith
    · rintro ⟨hu0, huU⟩
      let s : ℝ := (u / a1) ^ ((m : ℝ) / n);have c6 : 0 < u / a1 := div_pos hu0 a9;have l2 : u / a1 <= 1 := (div_le_one a9).mpr huU
      refine ⟨s, ⟨Real.rpow_pos_of_pos c6 _, Real.rpow_le_one c6.le l2 (by positivity)⟩, ?_⟩
      simp only [s, <- Real.rpow_mul c6.le];have b2 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a0.ne';have g2 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a4.ne'
      have h8 : (m : ℝ) / (n : ℝ) * ((n : ℝ) / (m : ℝ)) = 1 := by field_simp [b2, g2]
      rw [h8, Real.rpow_one, mul_div_cancel₀ _ a9.ne']
  have l3 : Set.InjOn g (Set.Ioc (0 : ℝ) 1) := by
    intro s₁ i8 s₂ i9 h12;simp only [Set.mem_Ioc, g] at i8 i9 h12;have d8 : s₁ ^ ((n : ℝ) / m) = s₂ ^ ((n : ℝ) / m) := mul_left_cancel₀ a9.ne' h12;have b2 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a0.ne';have g2 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a4.ne'
    have h8 : (n : ℝ) / (m : ℝ) * ((m : ℝ) / (n : ℝ)) = 1 := by field_simp [b2, g2]
    have h1 := congrArg (fun z : ℝ => z ^ ((m : ℝ) / n)) d8;rw [<- Real.rpow_mul i8.1.le, <- Real.rpow_mul i9.1.le, h8, Real.rpow_one, Real.rpow_one] at h1;exact h1
  have h9 : ∀ s ∈ Set.Ioc (0 : ℝ) 1, HasDerivWithinAt g (g' s) (Set.Ioc (0 : ℝ) 1) s := by intro s hs;have hd := (Real.hasDerivAt_rpow_const (Or.inl hs.1.ne') (p := (n : ℝ) / m)).const_mul a1;simpa only [g, g', mul_assoc] using hd.hasDerivWithinAt
  rw [<- l1, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc h9 l3]
  have j9 : Measurable (fun s : ℝ => ENNReal.ofReal |g' s| * (ENNReal.ofReal ((m : ℝ) * (g s) ^ (m * m - 1)) * f (((|x 0| * (g s) ^ m) ^ (-(1 : ℝ) / n)) • x))) := (Measurable.ennreal_ofReal (by fun_prop)).mul ((Measurable.ennreal_ofReal (by fun_prop)).mul (hf.comp (((measurable_const.mul ((measurable_const.mul (measurable_id.pow_const _)).pow_const m)).pow_const _).smul measurable_const)))
  rw [<- lintegral_const_mul _ j9]
  refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  have b8 : 0 < s := hs.1;have b2 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a0.ne';have g2 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a4.ne'
  have k0 : 0 < g' s := by simp only [g']; positivity
  rw [abs_of_pos k0, <- mul_assoc, <- mul_assoc]
  have m5 : |x 0| * (g s) ^ m = s ^ n := by
    simp only [g, mul_pow]
    have n6 : a1 ^ m = |x 0|⁻¹ := by
      simp only [a1, <- Real.rpow_natCast, <- Real.rpow_mul a6.le]
      have : -(1 : ℝ) / (m : ℝ) * (m : ℝ) = -1 := by field_simp [b2]
      rw [this, Real.rpow_neg_one]
    have n7 : (s ^ ((n : ℝ) / m)) ^ m = s ^ n := by
      rw [<- Real.rpow_natCast, <- Real.rpow_mul b8.le]
      have : (n : ℝ) / (m : ℝ) * (m : ℝ) = (n : ℝ) := by field_simp [b2]
      rw [this, Real.rpow_natCast]
    rw [n6, n7, <- mul_assoc, mul_inv_cancel₀ a6.ne', one_mul]
  have i0 : (|x 0| * (g s) ^ m) ^ (-(1 : ℝ) / n) = s⁻¹ := by
    rw [m5, <- Real.rpow_natCast, <- Real.rpow_mul b8.le]
    have : (n : ℝ) * (-(1 : ℝ) / (n : ℝ)) = -1 := by field_simp [g2]
    rw [this, Real.rpow_neg_one]
  rw [i0];congr 1
  rw [<- ENNReal.ofReal_mul (pow_nonneg a6.le m), <- ENNReal.ofReal_mul (by positivity)]
  congr 1
  have l4 : a1 ^ (m * m) = |x 0| ^ (-(m : ℝ)) := by
    simp only [a1, <- Real.rpow_natCast, <- Real.rpow_mul a6.le];congr 1; push_cast; field_simp [b2]
  have k1 : |x 0| ^ m * (a1 * a1 ^ (m * m - 1)) = 1 := by
    have o7 : 1 + (m * m - 1) = m * m := by have : 1 <= m * m := Nat.mul_pos a0 a0;omega
    rw [<- pow_succ', show (m * m - 1) + 1 = m * m by omega, l4, <- Real.rpow_natCast |x 0| m, <- Real.rpow_add a6, add_neg_cancel, Real.rpow_zero]
  have k2 : s ^ ((n : ℝ) / m - 1) * (s ^ ((n : ℝ) / m)) ^ (m * m - 1) = s ^ (n * m - 1) := by
    rw [<- Real.rpow_natCast (s ^ ((n : ℝ) / m)), <- Real.rpow_mul b8.le, <- Real.rpow_add b8, <- Real.rpow_natCast s (n * m - 1)];congr 1;have h1 : 1 <= m * m := Nat.mul_pos a0 a0;have h2 : 1 <= n * m := Nat.mul_pos a4 a0
    have l5 : ((m * m - 1 : ℕ) : ℝ) = (m : ℝ) * (m : ℝ) - 1 := by rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_one]
    have l6 : ((n * m - 1 : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) - 1 := by rw [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_one]
    rw [l5, l6];field_simp [b2];ring
  simp only [g, g', mul_pow]
  calc
    |x 0| ^ m * (a1 * ((n : ℝ) / m) * s ^ ((n : ℝ) / m - 1)) * ((m : ℝ) * (a1 ^ (m * m - 1) * (s ^ ((n : ℝ) / m)) ^ (m * m - 1)))
        = (|x 0| ^ m * (a1 * a1 ^ (m * m - 1))) * (((n : ℝ) / m) * m) * (s ^ ((n : ℝ) / m - 1) * (s ^ ((n : ℝ) / m)) ^ (m * m - 1)) := by ring
    _ = 1 * (n : ℝ) * s ^ (n * m - 1) := by rw [k1, div_mul_cancel₀ _ b2, k2]
    _ = (n : ℝ) * s ^ (n * m - 1) := by ring
 rw [lintegral_congr_ae (by filter_upwards [m2] with x hx; exact h4 x hx)]
 have d9 : Measurable (fun p : (Fin n -> ℝ) × ℝ => ENNReal.ofReal ((n : ℝ) * p.2 ^ (n * m - 1)) * f (p.2⁻¹ • p.1)) := (Measurable.ennreal_ofReal (measurable_const.mul (measurable_snd.pow_const _))).mul (hf.comp ((measurable_snd.inv).smul measurable_fst));rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' d9)];rw [lintegral_lintegral_swap d9.aemeasurable]
 rw [<- mul_assoc, mul_comm (n : U0), mul_assoc];congr 1
 have i1 : ∀ s ∈ Set.Ioc (0 : ℝ) 1, (∫⁻ x : Fin n -> ℝ, ENNReal.ofReal ((n : ℝ) * s ^ (n * m - 1)) * f (s⁻¹ • x)) = ENNReal.ofReal ((n : ℝ) * s ^ (n * n - 1)) * ∫⁻ z : Fin n -> ℝ, f z := by
  intro s hs;have b8 : 0 < s := hs.1;have n8 : Measurable (fun x : Fin n -> ℝ => f (s⁻¹ • x)) := hf.comp (measurable_const_smul s⁻¹);rw [lintegral_const_mul _ n8];let L : (Fin n -> ℝ) →ₗ[ℝ] (Fin n -> ℝ) := s⁻¹ • LinearMap.id
  have i6 : LinearMap.det L = (s⁻¹) ^ n := by rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_pi, Fintype.card_fin]
  have n9 : LinearMap.det L ≠ 0 := by rw [i6]; exact pow_ne_zero n (inv_ne_zero b8.ne')
  have m6 : Measure.map L (volume : Measure (Fin n -> ℝ)) = ENNReal.ofReal (s ^ n) • (volume : Measure (Fin n -> ℝ)) := by have hL := Measure.addHaar_preimage_linearMap (μ := (volume : Measure (Fin n -> ℝ))) (f := L) n9;ext A hA;rw [Measure.map_apply L.continuous_of_finiteDimensional.measurable hA, Measure.smul_apply, smul_eq_mul, hL A, i6, inv_pow, inv_inv, abs_of_pos (pow_pos b8 n)]
  have h1 := lintegral_map (μ := (volume : Measure (Fin n -> ℝ))) hf
    L.continuous_of_finiteDimensional.measurable
  rw [m6, lintegral_smul_measure, smul_eq_mul] at h1;change ENNReal.ofReal ((n : ℝ) * s ^ (n * m - 1)) * (∫⁻ x, f (L x)) = _
  rw [<- h1, <- mul_assoc, <- ENNReal.ofReal_mul (by positivity)]
  congr 2
  have o4 : n * m - 1 + n = n * n - 1 := by
    have h1 : 1 <= n * m := Nat.mul_pos a4 a0
    have h2 : n * m + n = n * n := by simp only [n]; ring
    omega
  rw [mul_assoc, <- pow_add, o4]
 rw [setLIntegral_congr_fun measurableSet_Ioc i1, lintegral_mul_const _ (Measurable.ennreal_ofReal (by fun_prop)), <- mul_assoc]
 have l7 : (n : U0) * (∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((n : ℝ) * s ^ (n * n - 1))) = 1 := by
  have h1 : (∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((n : ℝ) * s ^ (n * n - 1))) = ENNReal.ofReal (∫ s in (0 : ℝ)..1, (n : ℝ) * s ^ (n * n - 1)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, <- ofReal_integral_eq_lintegral_ofReal]
    · exact ((continuous_const.mul (continuous_pow _)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hs.1.le _)
  rw [h1, intervalIntegral.integral_const_mul, integral_pow];have e4 : 0 < n * n := Nat.mul_pos a4 a4;have e5 : n * n - 1 + 1 = n * n := Nat.sub_add_cancel e4
  have m7 : ((n * n - 1 : ℕ) : ℝ) + 1 = ((n * n : ℕ) : ℝ) := by exact_mod_cast e5
  rw [e5, m7, one_pow, zero_pow e4.ne', sub_zero, <- ENNReal.ofReal_natCast n, <- ENNReal.ofReal_mul (Nat.cast_nonneg n)];have m8 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a4.ne'
  have o0 : (n : ℝ) * ((n : ℝ) * (1 / ((n * n : ℕ) : ℝ))) = 1 := by
    push_cast; field_simp [m8]
  rw [o0, ENNReal.ofReal_one]
 rw [l7, one_mul]
lemma L9 {n : ℕ} (hn : 2 <= n) : (riemannZeta (n : ℂ)).re = ∑' d : ℕ, ((d + 1 : ℕ) : ℝ) ^ (-(n : ℤ)) := by
 have h1 : (1 : ℝ) < (n : ℂ).re := by
  simp only [Complex.natCast_re]
  exact_mod_cast (by omega : 1 < n)
 have a0 := zeta_eq_tsum_one_div_nat_add_one_cpow h1
 have a4 : Summable (fun d : ℕ => (((d + 1 : ℕ) : ℝ) ^ (-(n : ℤ)) : ℂ)) := by
  have a1 : Summable (fun d : ℕ => ((d + 1 : ℕ) : ℝ) ^ (-(n : ℝ))) := by
   have hp : Summable (fun k : ℕ => (k : ℝ) ^ (-(n : ℝ))) := by
    have a3 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    simpa [Real.rpow_neg] using Real.summable_nat_rpow_inv.mpr a3
   exact (summable_nat_add_iff 1).mpr hp
  simpa [Real.rpow_intCast] using Complex.summable_ofReal.mpr a1
 have a2 : ∀ d : ℕ, 1 / ((d : ℂ) + 1) ^ (n : ℂ) = (((((d + 1 : ℕ) : ℝ) ^ (-(n : ℤ))) : ℝ) : ℂ) := by
  intro d;rw [Complex.cpow_natCast, one_div]
  push_cast
  rw [zpow_neg, zpow_natCast]
 simp_rw [a2] at a0;rw [a0, <- Complex.ofReal_tsum, Complex.ofReal_re]
theorem I2 {m : ℕ} (hm : 1 <= m)
   {f : (Fin (m + 1) -> ℝ) -> U0} (hf : Measurable f) :
   ∫⁻ g in A2 (m + 1), (∑' v : {v : Fin (m + 1) -> ℤ // v ≠ 0}, f (g.1 *ᵥ fun i => (v.1 i : ℝ))) ∂(A0 (m + 1)) = A0 m (A2 m) * ENNReal.ofReal (riemannZeta ((m + 1 : ℕ) : ℂ)).re * ∫⁻ x : Fin (m + 1) -> ℝ, f x := by
 have hn : 2 <= m + 1 := by omega
 let a4 : ℕ × {w : Fin (m + 1) -> ℤ // D9 w} -> {v : Fin (m + 1) -> ℤ // v ≠ 0} := fun q => ⟨((q.1 + 1 : ℕ) : ℤ) • q.2.1, by
     intro h0;apply Q5 q.2.2;ext i;have hi := congrFun h0 i;simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi
     exact hi.resolve_left (by omega)⟩
 have a2 : Function.Bijective a4 := by
   constructor
   · rintro ⟨k₁, ⟨w₁, hw₁⟩⟩ ⟨k₂, ⟨w₂, hw₂⟩⟩ h
     have a8 : ((k₁ + 1 : ℕ) : ℤ) • w₁ = ((k₂ + 1 : ℕ) : ℤ) • w₂ := congrArg Subtype.val h
     have a1 : ∀ (k : ℕ) (w : Fin (m + 1) -> ℤ), D9 w -> (Finset.univ.gcd fun i : Fin (m + 1) => ((((k + 1 : ℕ) : ℤ) • w) i).natAbs) = k + 1 := by
      intro k w hw
      have b3 : ∀ i : Fin (m + 1), ((((k + 1 : ℕ) : ℤ) • w) i).natAbs = (k + 1) * (w i).natAbs := fun i => by
       rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
      have b8 : (Finset.univ.gcd fun i : Fin (m + 1) => (w i).natAbs) = 1 := hw;simp_rw [b3, Finset.gcd_mul_left];rw [normalize_eq, b8, mul_one]
     have b4 : k₁ + 1 = k₂ + 1 := by rw [<- a1 k₁ w₁ hw₁, <- a1 k₂ w₂ hw₂, a8]
     have hk : k₁ = k₂ := Nat.succ.inj b4;subst hk
     have hw : w₁ = w₂ := by
      ext i;have hi := congrFun a8 i;simp only [Pi.smul_apply, smul_eq_mul] at hi
      exact mul_left_cancel₀ (by positivity : ((k₁ + 1 : ℕ) : ℤ) ≠ 0) hi
     exact Prod.ext rfl (Subtype.ext hw)
   · rintro ⟨v, hv⟩
     let d : ℕ := Finset.univ.gcd fun i : Fin (m + 1) => (v i).natAbs
     have a0 : 0 < d := by
      by_contra h0
      have b9 : d = 0 := by omega
      apply hv;ext i;have a3 : (v i).natAbs = 0 := Nat.eq_zero_of_zero_dvd (b9 ▸ Finset.gcd_dvd (Finset.mem_univ i));exact Int.natAbs_eq_zero.mp a3
     let w : Fin (m + 1) -> ℤ := fun i => v i / (d : ℤ)
     have a6 : D9 w := by
      unfold D9
      have b5 : ∀ i : Fin (m + 1), (v i).natAbs = d * (w i).natAbs := by intro i;have a3 : (d : ℤ) ∣ v i := Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i));have h1 : (d : ℤ) * w i = v i := Int.mul_ediv_cancel' a3;have h2 := congrArg Int.natAbs h1;simpa [Int.natAbs_mul] using h2.symm
      have b7 : d = d * Finset.univ.gcd fun i : Fin (m + 1) => (w i).natAbs := by change (Finset.univ.gcd fun i : Fin (m + 1) => (v i).natAbs) = _;simp_rw [b5, Finset.gcd_mul_left];simp
      exact (Nat.eq_of_mul_eq_mul_left a0 (by linarith)).symm
     refine ⟨(d - 1, ⟨w, a6⟩), Subtype.ext ?_⟩
     ext i;dsimp only [a4];simp only [Pi.smul_apply, smul_eq_mul, Nat.sub_add_cancel a0];exact Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i)))
 let b2 := Equiv.ofBijective a4 a2
 have a7 : ∀ g : SLR (m + 1), (∑' v : {v : Fin (m + 1) -> ℤ // v ≠ 0}, f (g.1 *ᵥ fun i => (v.1 i : ℝ))) = ∑' d : ℕ, ∑' w : {w : Fin (m + 1) -> ℤ // D9 w}, f (((d + 1 : ℕ) : ℝ) • (g.1 *ᵥ fun i => (w.1 i : ℝ))) := by
   intro g;rw [<- Equiv.tsum_eq b2 (fun v => f (g.1 *ᵥ fun i => (v.1 i : ℝ))), ENNReal.tsum_prod']
   refine tsum_congr fun d => tsum_congr fun w => ?_
   congr 1;ext i;simp only [b2, Equiv.ofBijective_apply, a4, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Matrix.mulVec, dotProduct, Finset.mul_sum]
   refine Finset.sum_congr rfl fun j _ => by ring
 simp_rw [a7];rw [lintegral_tsum]
 · have a9 : ∀ d : ℕ, (∫⁻ g in A2 (m + 1), (∑' w : {w : Fin (m + 1) -> ℤ // D9 w}, f (((d + 1 : ℕ) : ℝ) • (g.1 *ᵥ fun i => (w.1 i : ℝ)))) ∂(A0 (m + 1))) = A0 m (A2 m) * ENNReal.ofReal (((d + 1 : ℕ) : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) * ∫⁻ x : Fin (m + 1) -> ℝ, f x := by
     intro d;have c0 : Measurable (fun x : Fin (m + 1) -> ℝ => f (((d + 1 : ℕ) : ℝ) • x)) := hf.comp (measurable_const_smul ((d + 1 : ℕ) : ℝ));rw [S4 hm c0]
     have a0 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
     let L : (Fin (m + 1) -> ℝ) →ₗ[ℝ] (Fin (m + 1) -> ℝ) := ((d + 1 : ℕ) : ℝ) • LinearMap.id
     have a5 : LinearMap.det L = ((d + 1 : ℕ) : ℝ) ^ (m + 1) := by rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_pi, Fintype.card_fin]
     have b6 : LinearMap.det L ≠ 0 := by rw [a5]; exact pow_ne_zero (m + 1) a0.ne'
     have b0 : Measure.map L (volume : Measure (Fin (m + 1) -> ℝ)) = ENNReal.ofReal (((d + 1 : ℕ) : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) • (volume : Measure (Fin (m + 1) -> ℝ)) := by have hL := Measure.addHaar_preimage_linearMap (μ := (volume : Measure (Fin (m + 1) -> ℝ))) (f := L) b6;ext A hA;rw [Measure.map_apply L.continuous_of_finiteDimensional.measurable hA, Measure.smul_apply, smul_eq_mul, hL A, a5, zpow_neg, zpow_natCast, abs_inv, abs_of_pos (pow_pos a0 (m + 1))]
     have h1 := lintegral_map (μ := (volume : Measure (Fin (m + 1) -> ℝ))) hf
      L.continuous_of_finiteDimensional.measurable
     rw [b0, lintegral_smul_measure, smul_eq_mul] at h1;change A0 m (A2 m) * (∫⁻ x, f (L x)) = _;rw [<- h1, mul_assoc]
   simp_rw [a9];rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left];congr 2;rw [L9 hn]
   have b1 : Summable (fun d : ℕ => ((d + 1 : ℕ) : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) := by
     have c1 : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 1)
     have hp : Summable (fun k : ℕ => (k : ℝ) ^ (-((m + 1 : ℕ) : ℝ))) := by simpa [Real.rpow_neg] using Real.summable_nat_rpow_inv.mpr c1
     refine ((summable_nat_add_iff 1).mpr hp).congr fun d => ?_
     rw [<- Real.rpow_intCast]
     push_cast
     rfl
   rw [ENNReal.ofReal_tsum_of_nonneg (fun d => by positivity) b1]
 · intro d
   refine Measurable.aemeasurable ?_
   refine Measurable.tsum fun w => ?_
   exact hf.comp (measurable_const_smul _ |>.comp (measurable_pi_lambda _ fun i => Finset.measurable_sum Finset.univ fun j _ => (((B6 i j).comp (B1 (m + 1)).continuous).measurable).mul measurable_const))
lemma Q3 {n : ℕ} (hn : 1 <= n) (g : SLR n) :
   ∃ v : Fin n -> ℤ, v ≠ 0 /\ ∀ i : Fin n, |(g.1 *ᵥ fun j => (v j : ℝ)) i| <= 3 / 2 := by
 let a0 : (Fin n -> ℝ) ≃ₗ[ℝ] (Fin n -> ℝ) := LinearEquiv.ofLinearMap (Matrix.toLin' g.1) (Matrix.toLin' (g⁻¹).1) (LinearMap.ext fun v => funext fun i => by
       change (g.1 *ᵥ ((g⁻¹).1 *ᵥ v)) i = v i;rw [Matrix.mulVec_mulVec];have h1 : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
       rw [h1, Matrix.one_mulVec])
     (LinearMap.ext fun v => funext fun i => by
       change ((g⁻¹).1 *ᵥ (g.1 *ᵥ v)) i = v i;rw [Matrix.mulVec_mulVec];have h1 : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
       rw [h1, Matrix.one_mulVec])
 let a7 : AddSubgroup (Fin n -> ℝ) :=
   { carrier := {x | ∀ i, ∃ k : ℤ, x i = k}
     zero_mem' := fun i => ⟨0, by simp⟩
     add_mem' := fun hx hy i => by obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i; exact ⟨a + b, by simp [ha, hb]⟩
     neg_mem' := fun hx i => by obtain ⟨a, ha⟩ := hx i; exact ⟨-a, by simp [ha]⟩ }
 let L : AddSubgroup (Fin n -> ℝ) := a7.map a0.toAddMonoidHom
 have : Countable L := by
   have b1 : Function.Surjective (fun v : Fin n -> ℤ => (⟨a0 (fun j => (v j : ℝ)), ⟨fun j => (v j : ℝ), fun j => ⟨v j, rfl⟩, rfl⟩⟩ : L)) := by
     rintro ⟨x, ⟨y, hy, rfl⟩⟩
     refine ⟨fun j => (hy j).choose, Subtype.ext ?_⟩
     change a0 (fun j => ((hy j).choose : ℝ)) = a0 y;congr 1; ext j; exact (hy j).choose_spec.symm
   exact b1.countable
 let Q0 : Set (Fin n -> ℝ) := Set.pi Set.univ (fun _ : Fin n => Set.Ico (0 : ℝ) 1)
 have a4 : ∀ u : Fin n -> ℝ, ∃! z : a7, (z : Fin n -> ℝ) + u ∈ Q0 := by
   intro u
   refine ⟨⟨fun i => -(⌊u i⌋ : ℝ), fun i => ⟨-⌊u i⌋, by simp⟩⟩, ?_, ?_⟩
   · intro i _
     simp only [Set.mem_Ico, Pi.add_apply]
     exact ⟨by linarith [Int.floor_le (u i)], by linarith [Int.lt_floor_add_one (u i)]⟩
   · rintro ⟨z, hz⟩ hzu
     ext i;obtain ⟨k, hk⟩ := hz i;have hi := hzu i (Set.mem_univ i);simp only [Set.mem_Ico, Pi.add_apply, hk] at hi
     have b6 : ⌊u i⌋ = -k := by
       rw [Int.floor_eq_iff]; simp only [Int.cast_neg]; exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
     simp [hk, b6]
 have a8 : IsAddFundamentalDomain L (a0 '' Q0) volume := by
   refine IsAddFundamentalDomain.mk' ?_ ?_
   · have a2 : a0 '' Q0 = a0.symm.toLinearMap ⁻¹' Q0 := by
       ext x;simp only [Set.mem_image, Set.mem_preimage]
       exact ⟨fun ⟨y, hy, hyx⟩ => by subst hyx; simpa using hy, fun hx => ⟨a0.symm x, hx, by simp⟩⟩
     rw [a2];exact ((MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage a0.symm.toLinearMap.continuous_of_finiteDimensional.measurable).nullMeasurableSet
   · intro x
     obtain ⟨⟨z, hz⟩, hzx, huniq⟩ := a4 (a0.symm x)
     refine ⟨⟨a0 z, ⟨z, hz, rfl⟩⟩, ?_, ?_⟩
     · refine ⟨z + a0.symm x, hzx, ?_⟩
       simp [AddSubgroup.vadd_def, map_add]
     · rintro ⟨w, ⟨z', hz', rfl⟩⟩ hw
       obtain ⟨y, hy, b2⟩ := hw
       have h1 : z' + a0.symm x ∈ Q0 := by
        have : z' + a0.symm x = y := a0.injective (by simpa [map_add, AddSubgroup.vadd_def] using b2.symm)
        rwa [this]
       have b5 := congrArg Subtype.val (huniq ⟨z', hz'⟩ h1);exact Subtype.ext (congrArg a0 b5)
 let S : Set (Fin n -> ℝ) := Set.pi Set.univ (fun _ : Fin n => Set.Icc (-(3 / 2 : ℝ)) (3 / 2))
 have a5 : ∀ x ∈ S, -x ∈ S := fun x hx i _ => by
   have hi := hx i (Set.mem_univ i);simp only [Set.mem_Icc, Pi.neg_apply] at hi ⊢
   exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
 have a6 : Convex ℝ S := convex_pi fun _ _ => convex_Icc _ _
 have a9 : volume (a0 '' Q0) = 1 := by
   have a2 : a0 '' Q0 = a0.symm.toLinearMap ⁻¹' Q0 := by
     ext x;simp only [Set.mem_image, Set.mem_preimage]
     exact ⟨fun ⟨y, hy, hyx⟩ => by subst hyx; simpa using hy, fun hx => ⟨a0.symm x, hx, by simp⟩⟩
   have a1 : LinearMap.det a0.symm.toLinearMap = 1 := by change LinearMap.det (Matrix.toLin' (g⁻¹).1) = 1;rw [LinearMap.det_toLin', (g⁻¹).2]
   rw [a2, Measure.addHaar_preimage_linearMap volume (by rw [a1]; exact one_ne_zero), a1]
   simp [Q0, MeasureTheory.volume_pi_pi]
 have b0 : volume S = (3 : U0) ^ n := by
   simp only [S, MeasureTheory.volume_pi_pi, Real.volume_Icc]
   have h3 : (3 / 2 : ℝ) - -(3 / 2 : ℝ) = 3 := by norm_num
   simp [h3]
 have b7 : volume (a0 '' Q0) * 2 ^ Module.finrank ℝ (Fin n -> ℝ) < volume S := by
   rw [a9, one_mul, b0, Module.finrank_pi, Fintype.card_fin]
   have b8 : (2 : U0) < 3 := by norm_num
   rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
   exact ENNReal.pow_lt_pow_left (Nat.succ_ne_zero k) b8
 obtain ⟨⟨x, c1⟩, b3, hxS⟩ := MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
     a8 a5 a6 b7
 obtain ⟨y, b4, rfl⟩ := c1;let v : Fin n -> ℤ := fun j => (b4 j).choose
 have a3 : y = fun j => (v j : ℝ) := by ext j; exact (b4 j).choose_spec
 refine ⟨v, ?_, ?_⟩
 · intro hv0
   apply b3;apply Subtype.ext;change a0 y = 0
   have b9 : y = 0 := by rw [a3, hv0]; ext j; simp
   rw [b9, map_zero]
 · intro i
   have hi := hxS i (Set.mem_univ i);simp only [Set.mem_Icc] at hi
   have c0 : (g.1 *ᵥ fun j => (v j : ℝ)) i = a0 y i := by rw [a3]; rfl
   rw [c0, abs_le];exact hi
lemma C3 : ∀ n : ℕ, 1 <= n -> A0 n (A2 n) < ⊤
 | 0, h => by omega
 | 1, _ => by rw [K1]; exact ENNReal.one_lt_top
 | m + 2, _ => by
   have hm : 1 <= m + 1 := by omega
   have a7 := C3 (m + 1) hm;let S : Set (Fin (m + 2) -> ℝ) := Set.pi Set.univ (fun _ : Fin (m + 2) => Set.Icc (-(3 / 2 : ℝ)) (3 / 2));have a1 : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Icc
   have a3 : ∀ g : SLR (m + 2), (1 : U0) <= ∑' v : {v : Fin (m + 2) -> ℤ // v ≠ 0}, Set.indicator S (fun _ => (1 : U0)) (g.1 *ᵥ fun j => (v.1 j : ℝ)) := by
    intro g
    obtain ⟨v, a4, a5⟩ := Q3 (by omega) g
    have a6 : (g.1 *ᵥ fun j => (v j : ℝ)) ∈ S := fun i _ => abs_le.mp (a5 i)
    refine le_trans ?_ (ENNReal.le_tsum (⟨v, a4⟩ : {v : Fin (m + 2) -> ℤ // v ≠ 0}))
    simp [Set.indicator_of_mem a6]
   have a0 : A0 (m + 2) (A2 (m + 2)) <= ∫⁻ g in A2 (m + 2), (∑' v : {v : Fin (m + 2) -> ℤ // v ≠ 0}, Set.indicator S (fun _ => (1 : U0)) (g.1 *ᵥ fun j => (v.1 j : ℝ))) ∂(A0 (m + 2)) := by
    calc
     A0 (m + 2) (A2 (m + 2))
      = ∫⁻ _ in A2 (m + 2), (1 : U0) ∂(A0 (m + 2)) := by simp
     _ <= _ := setLIntegral_mono' (B0 (m + 2)) fun g _ => a3 g
   rw [I2 hm (measurable_const.indicator a1), lintegral_indicator a1, lintegral_const, one_mul, Measure.restrict_apply_univ] at a0
   have a2 : volume S = (3 : U0) ^ (m + 2) := by
    simp only [S, MeasureTheory.volume_pi_pi, Real.volume_Icc]
    have h3 : (3 / 2 : ℝ) - -(3 / 2 : ℝ) = 3 := by norm_num
    simp [h3]
   rw [a2] at a0
   refine lt_of_le_of_lt a0 ?_
   exact ENNReal.mul_lt_top (ENNReal.mul_lt_top a7 ENNReal.ofReal_lt_top) (ENNReal.pow_lt_top (by norm_num))
lemma E8 {n : ℕ} [NeZero n] : 0 < A0 n (A2 n) := by
 by_contra h0
 push Not at h0
 have a1 : A0 n (A2 n) = 0 := le_antisymm h0 bot_le
 have a0 : A0 n Set.univ = 0 := by have h1 := D4 (F := fun _ : SLR n => (1 : U0)) measurable_const;simp only [lintegral_const, one_mul] at h1;rw [h1, Measure.restrict_apply_univ, a1, mul_zero]
 have a2 : 0 < A0 n Set.univ := isOpen_univ.measure_pos (A0 n) ⟨1, Set.mem_univ 1⟩;exact a2.ne' a0
lemma J2 {c : ℝ} (hc : 0 < c) (d : ℝ) :
  Summable (fun m : ℤ => Real.exp (-c * (m : ℝ) ^ 2 + d * (m : ℝ))) := by
 have a1 : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
 have a0 : 0 <= Real.exp (-(c / 2)) := (Real.exp_pos _).le
 have a2 : Summable (fun m : ℤ => Real.exp (d ^ 2 / (2 * c)) * (Real.exp (-(c / 2))) ^ m.natAbs) := by
  refine Summable.mul_left _ ?_
  rw [summable_int_iff_summable_nat_and_neg];constructor
  · simpa using summable_geometric_of_lt_one a0 a1
  · simpa using summable_geometric_of_lt_one a0 a1
 refine Summable.of_nonneg_of_le (fun m => (Real.exp_pos _).le) (fun m => ?_) a2
 rw [<- Real.exp_nat_mul, <- Real.exp_add];apply Real.exp_le_exp.mpr
 have a8 : 0 <= (c / 2) * ((m : ℝ) - d / c) ^ 2 := by positivity
 have h1 : -c * (m : ℝ) ^ 2 + d * (m : ℝ) <= -(c / 2) * (m : ℝ) ^ 2 + d ^ 2 / (2 * c) := by
  have a5 : -(c / 2) * (m : ℝ) ^ 2 + d ^ 2 / (2 * c) - (-c * (m : ℝ) ^ 2 + d * (m : ℝ)) = (c / 2) * ((m : ℝ) - d / c) ^ 2 := by field_simp [hc.ne'];ring
  linarith
 have a6 : (m.natAbs : ℝ) <= (m : ℝ) ^ 2 := by
  have a3 : m.natAbs <= m.natAbs * m.natAbs := Nat.le_mul_self m.natAbs
  have a7 : (m.natAbs : ℝ) <= (m.natAbs : ℝ) * (m.natAbs : ℝ) := by exact_mod_cast a3
  have a4 : (m : ℝ) ^ 2 = (m.natAbs : ℝ) * (m.natAbs : ℝ) := by rw [sq, <- abs_mul_abs_self (m : ℝ), <- Int.cast_abs, Int.abs_eq_natAbs];simp
  linarith
 have h2 : -(c / 2) * (m : ℝ) ^ 2 <= (m.natAbs : ℝ) * -(c / 2) := by have a9 : 0 < c / 2 := half_pos hc;nlinarith
 linarith
def G6 (n : ℕ) : (ℤ × (Fin n -> ℤ)) ≃ (Fin (n + 1) -> ℤ) where
 toFun p i := Fin.cases (motive := fun _ => ℤ) p.1 p.2 i
 invFun v := (v 0, fun i => v i.succ)
 left_inv p := by
  ext
  · simp
  · simp
 right_inv v := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp
  · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi; simp
lemma S5 : ∀ (n : ℕ) (f : Fin n -> ℤ -> ℝ), (∀ i m, 0 <= f i m) -> (∀ i, Summable (f i)) -> Summable (fun v : Fin n -> ℤ => ∏ i : Fin n, f i (v i)) := by
 intro n
 induction n with
 | zero =>
   intro _ _ _;exact summable_of_hasFiniteSupport (Set.toFinite _)
 | succ n ih =>
   intro f a0 a1;have a3 := ih (fun i => f i.succ) (fun i m => a0 i.succ m) (fun i => a1 i.succ)
   have a2 : Summable (fun p : ℤ × (Fin n -> ℤ) => f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) := by
    rw [summable_prod_of_nonneg (fun p : ℤ × (Fin n -> ℤ) => mul_nonneg (a0 0 p.1) (Finset.prod_nonneg fun i _ => a0 i.succ (p.2 i)))]
    refine ⟨fun m => a3.mul_left (f 0 m), ?_⟩
    simp_rw [tsum_mul_left];exact (a1 0).mul_right _
   have a4 : (fun p : ℤ × (Fin n -> ℤ) => f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) = (fun v : Fin (n + 1) -> ℤ => ∏ i : Fin (n + 1), f i (v i)) ∘ G6 n := by
    funext p
    simp only [Function.comp_apply, Fin.prod_univ_succ, G6, Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ]
   rw [a4] at a2;exact (G6 n).summable_iff.mp a2
def IsSymPosDef {n : ℕ} (Q : M0 n) : Prop := Q.transpose = Q /\ ∀ x : Fin n -> ℝ, x ≠ 0 -> 0 < ∑ i, ∑ j, x i * Q i j * x j
lemma IsSymPosDef.coercive {n : ℕ} {Q : M0 n} (hQ : IsSymPosDef Q) :
   ∃ c : ℝ, 0 < c /\ ∀ x : Fin n -> ℝ, c * ∑ i, (x i) ^ 2 <= ∑ i, ∑ j, x i * Q i j * x j := by
 cases n with
 | zero =>
   refine ⟨1, one_pos, fun x => ?_⟩
   simp
 | succ m =>
   let q : (Fin (m + 1) -> ℝ) -> ℝ := fun x => ∑ i, ∑ j, x i * Q i j * x j
   let S : Set (Fin (m + 1) -> ℝ) := {x | ∑ i, (x i) ^ 2 = 1}
   have a2 : IsClosed S := isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const
   have a8 : Bornology.IsBounded S := by
     rw [Metric.isBounded_iff_subset_closedBall 0]
     refine ⟨1, fun x hx => ?_⟩
     rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one];intro i
     have b9 : (x i) ^ 2 <= 1 := by
       calc
        (x i) ^ 2 <= ∑ j : Fin (m + 1), (x j) ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
        _ = 1 := hx
     have b8 : |x i| ^ 2 <= 1 ^ 2 := by simpa [sq_abs] using b9
     simpa [Real.norm_eq_abs] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp b8
   have a9 : IsCompact S := Metric.isCompact_of_isClosed_isBounded a2 a8
   have b6 : S.Nonempty := by
     refine ⟨Pi.single (M := fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1)) (1 : ℝ), ?_⟩
     change ∑ i : Fin (m + 1), (Pi.single (M := fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1)) (1 : ℝ) i) ^ 2 = 1
     rw [Finset.sum_eq_single (0 : Fin (m + 1))]
     · simp
     · intro i _ hi; simp [Pi.single_eq_of_ne hi]
     · intro h; exact absurd (Finset.mem_univ _) h
   have a7 : Continuous q := by
     refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
     exact ((continuous_apply i).mul continuous_const).mul (continuous_apply j)
   obtain ⟨a1, b5, a3⟩ := a9.exists_isMinOn b6 a7.continuousOn
   have a4 : a1 ≠ 0 := by
     intro h0;have h1 : ∑ i : Fin (m + 1), (a1 i) ^ 2 = 1 := b5;rw [h0] at h1
     simp at h1
   have b0 : 0 < q a1 := hQ.2 a1 a4
   refine ⟨q a1, b0, fun x => ?_⟩
   by_cases hx : x = 0
   · subst hx; simp
   · have a0 : 0 < ∑ i : Fin (m + 1), (x i) ^ 2 := by
       obtain ⟨a5, b7⟩ : ∃ a5, x a5 ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx (funext hall)
       exact lt_of_lt_of_le (sq_pos_of_ne_zero b7) (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ a5))
     let r : ℝ := Real.sqrt (∑ i, (x i) ^ 2);have b1 : 0 < r := Real.sqrt_pos.mpr a0;have a6 : r ^ 2 = ∑ i, (x i) ^ 2 := Real.sq_sqrt a0.le
     have c0 : (r⁻¹ • x) ∈ S := by change ∑ i : Fin (m + 1), (r⁻¹ * x i) ^ 2 = 1;simp_rw [mul_pow, <- Finset.mul_sum, <- a6, inv_pow];exact inv_mul_cancel₀ (pow_ne_zero 2 b1.ne')
     have b2 : q a1 <= q (r⁻¹ • x) := a3 c0
     have b3 : q (r⁻¹ • x) = (r ^ 2)⁻¹ * q x := by
       simp only [q, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
       refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
       ring
     rw [b3, a6] at b2;have b4 := mul_le_mul_of_nonneg_right b2 a0.le;rw [mul_assoc, mul_comm (q x), <- mul_assoc, inv_mul_cancel₀ a0.ne', one_mul] at b4;exact b4
lemma I6 {n : ℕ} {Q : M0 n} (hQ : IsSymPosDef Q) (d : Fin n -> ℝ) :
  Summable (fun v : Fin n -> ℤ => Real.exp (-Real.pi * (∑ i, ∑ j, (v i : ℝ) * Q i j * (v j : ℝ)) + ∑ i, d i * (v i : ℝ))) := by
 obtain ⟨c, a0, a1⟩ := hQ.coercive;have a3 : 0 < Real.pi * c := mul_pos Real.pi_pos a0;have a2 : Summable (fun v : Fin n -> ℤ => ∏ i : Fin n, Real.exp (-(Real.pi * c) * (v i : ℝ) ^ 2 + d i * (v i : ℝ))) := S5 n (fun i m => Real.exp (-(Real.pi * c) * (m : ℝ) ^ 2 + d i * (m : ℝ))) (fun _ _ => (Real.exp_pos _).le) (fun i => J2 a3 (d i))
 refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun v => ?_) a2
 rw [<- Real.exp_sum];apply Real.exp_le_exp.mpr;have hv := a1 (fun i => (v i : ℝ))
 have h1 : -Real.pi * (∑ i, ∑ j, (v i : ℝ) * Q i j * (v j : ℝ)) <= -(Real.pi * c) * ∑ i, (v i : ℝ) ^ 2 := by have a4 : 0 < Real.pi := Real.pi_pos;nlinarith
 calc
  -Real.pi * (∑ i, ∑ j, (v i : ℝ) * Q i j * (v j : ℝ)) + ∑ i, d i * (v i : ℝ)
   <= -(Real.pi * c) * (∑ i, (v i : ℝ) ^ 2) + ∑ i, d i * (v i : ℝ) := by linarith
  _ = ∑ i, (-(Real.pi * c) * (v i : ℝ) ^ 2 + d i * (v i : ℝ)) := by rw [Finset.mul_sum, <- Finset.sum_add_distrib]
lemma K9 {n : ℕ} {Q : M0 n} (hQ : IsSymPosDef Q) (b : Fin n -> ℂ) :
  Summable (fun v : Fin n -> ℤ => Complex.exp (-Real.pi * (∑ i, ∑ j, (Q i j : ℂ) * (v i : ℂ) * (v j : ℂ)) + 2 * Real.pi * ∑ i, b i * (v i : ℂ))) := by
 refine Summable.of_norm ?_
 have a0 : ∀ v : Fin n -> ℤ, ‖Complex.exp (-Real.pi * (∑ i, ∑ j, (Q i j : ℂ) * (v i : ℂ) * (v j : ℂ)) + 2 * Real.pi * ∑ i, b i * (v i : ℂ))‖ = Real.exp (-Real.pi * (∑ i, ∑ j, (v i : ℝ) * Q i j * (v j : ℝ)) + ∑ i, (2 * Real.pi * (b i).re) * (v i : ℝ)) := by
  intro v;rw [Complex.norm_exp];congr 1;simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.re_sum, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im, zero_mul, mul_zero, sub_zero, neg_zero, add_zero, Finset.mul_sum];congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · refine Finset.sum_congr rfl fun i _ => by ring
 simp_rw [a0];exact I6 hQ (fun i => 2 * Real.pi * (b i).re)
lemma O5 {n : ℕ} {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hQ : IsSymPosDef Q) :
  let a : ℝ := Q 0 0;let u : Fin n -> ℝ := fun i => Q i.succ 0;let S : M0 n := Matrix.of fun i j => Q i.succ j.succ - a⁻¹ * u i * u j
  0 < a /\ IsSymPosDef S /\ Q.det = a * S.det /\ (∀ (_ : S.det ≠ 0) (y : Fin (n + 1) -> ℂ), ∑ i, ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * y i * y j = ((a⁻¹ : ℝ) : ℂ) * (y 0) ^ 2 + ∑ i, ∑ j, ((S⁻¹ i j : ℝ) : ℂ) * (y i.succ - ((a⁻¹ * u i : ℝ) : ℂ) * y 0) * (y j.succ - ((a⁻¹ * u j : ℝ) : ℂ) * y 0)) := by
 intro a u S
 have a2 : 0 < a := by
  let e0 : Fin (n + 1) -> ℝ := Pi.single (M := fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1)) (1 : ℝ)
  have d1 : e0 ≠ 0 := by intro h0;have := congr_fun h0 0;simp [e0] at this
  have b4 := hQ.2 e0 d1
  have c6 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), e0 i * Q i j * e0 j = a := by
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp [e0, a]
      · intro j _ hj; simp [e0, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [e0, Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rwa [c6] at b4
 have c5 : ∀ j : Fin n, Q 0 j.succ = u j := fun j => by
  have h := congr_fun (congr_fun hQ.1 0) j.succ;exact h.symm
 have b5 : IsSymPosDef S := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, S, Matrix.of_apply];have h := congr_fun (congr_fun hQ.1 j.succ) i.succ;simp only [Matrix.transpose_apply] at h;rw [h];ring
  · intro x hx
    let w : Fin (n + 1) -> ℝ := Fin.cons (-a⁻¹ * ∑ i : Fin n, u i * x i) x
    have c1 : w ≠ 0 := by intro h0;apply hx;ext i;have := congr_fun h0 i.succ;simpa [w] using this
    have b4 := hQ.2 w c1
    have d2 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), w i * Q i j * w j = ∑ i : Fin n, ∑ j : Fin n, x i * S i j * x j := by
      rw [Fin.sum_univ_succ];simp_rw [Fin.sum_univ_succ, w, Fin.cons_zero, Fin.cons_succ]
      have a5 : ∑ j : Fin n, (-a⁻¹ * ∑ k : Fin n, u k * x k) * Q 0 j.succ * x j = -a⁻¹ * (∑ k : Fin n, u k * x k) ^ 2 := by simp_rw [c5, mul_assoc, <- Finset.mul_sum];ring
      have a6 : ∑ i : Fin n, x i * Q i.succ 0 * (-a⁻¹ * ∑ k : Fin n, u k * x k) = -a⁻¹ * (∑ k : Fin n, u k * x k) ^ 2 := by
        have h1 : ∑ i : Fin n, x i * u i = ∑ k : Fin n, u k * x k := Finset.sum_congr rfl fun i _ => mul_comm _ _
        simp_rw [show ∀ i : Fin n, x i * Q i.succ 0 * (-a⁻¹ * ∑ k : Fin n, u k * x k) = (x i * u i) * (-a⁻¹ * ∑ k : Fin n, u k * x k) by intro i; rfl, <- Finset.sum_mul, h1]
        ring
      have b6 : ∑ i : Fin n, ∑ j : Fin n, x i * S i j * x j = (∑ i : Fin n, ∑ j : Fin n, x i * Q i.succ j.succ * x j) -
          a⁻¹ * (∑ k : Fin n, u k * x k) ^ 2 := by
        simp only [S, Matrix.of_apply, mul_sub, sub_mul, Finset.sum_sub_distrib];congr 1
        have h2 : ∑ i : Fin n, ∑ j : Fin n, x i * (a⁻¹ * u i * u j) * x j = a⁻¹ * (∑ i : Fin n, u i * x i) * (∑ j : Fin n, u j * x j) := by
          rw [Finset.mul_sum (a := a⁻¹), Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h2];ring
      rw [Finset.sum_add_distrib, a5, a6, b6];have c2 : a ≠ 0 := a2.ne'
      change (-a⁻¹ * ∑ k : Fin n, u k * x k) * a * (-a⁻¹ * ∑ k : Fin n, u k * x k) + (-a⁻¹ * (∑ k : Fin n, u k * x k) ^ 2) + (-a⁻¹ * (∑ k : Fin n, u k * x k) ^ 2 + ∑ i : Fin n, ∑ j : Fin n, x i * Q i.succ j.succ * x j) = (∑ i : Fin n, ∑ j : Fin n, x i * Q i.succ j.succ * x j) -
           a⁻¹ * (∑ k : Fin n, u k * x k) ^ 2
      field_simp [c2];ring
    rwa [<- d2]
 let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => if i = j then 1 else if j = 0 then a⁻¹ * Q i 0 else 0;let a0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => if i = j then 1 else if j = 0 then -(a⁻¹ * Q i 0) else 0
 let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => Fin.cases (motive := fun _ => ℝ) (Fin.cases (motive := fun _ => ℝ) a (fun _ => 0) j) (fun i' => Fin.cases (motive := fun _ => ℝ) 0 (fun j' => S i' j') j) i
 have b7 : L.IsLowerTriangular := by
  intro i j hij;simp only [L, Matrix.of_apply];have a3 : i ≠ j := ne_of_lt hij
  have d3 : j ≠ 0 := by intro h0;subst h0;exact not_lt_of_ge (Fin.zero_le i) hij
  simp [a3, d3]
 have a7 : L.det = 1 := by rw [Matrix.det_of_isLowerTriangular L b7];simp [L]
 have b8 : D.det = a * S.det := by
  have c7 : D.submatrix Fin.succ (Fin.succAbove 0) = S := by ext i j;simp [D, Fin.succAbove_zero]
  rw [Matrix.det_succ_row_zero];rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · rw [c7];simp [D]
  · intro j _ hj;obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj;simp [D]
  · intro h; exact absurd (Finset.mem_univ _) h
 have a8 : L * D * L.transpose = Q := by
  ext i j;simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have d4 : ∀ k l : Fin (n + 1), (L * D) k l = Fin.cases (motive := fun _ => ℝ) (Fin.cases (motive := fun _ => ℝ) a (fun _ => 0) l) (fun k' => Fin.cases (motive := fun _ => ℝ) (u k') (fun l' => S k' l') l) k := by
    intro k l;rw [Matrix.mul_apply, Fin.sum_univ_succ]
    by_cases hk : k = 0
    · subst hk
      by_cases hl : l = 0
      · subst hl;simp only [Fin.cases_zero, Fin.cases_succ, L, D, Matrix.of_apply, ↓reduceIte, one_mul, mul_zero, Finset.sum_const_zero, add_zero]
      · obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.mpr hl
        simp only [Fin.cases_zero, Fin.cases_succ, L, D, Matrix.of_apply, ↓reduceIte, mul_zero, zero_add]
        refine Finset.sum_eq_zero fun x _ => ?_
        simp [Fin.succ_ne_zero, (Fin.succ_ne_zero x).symm]
    · obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hk
      by_cases hl : l = 0
      · subst hl;simp only [Fin.cases_succ, Fin.cases_zero, L, D, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, u];rw [mul_assoc, mul_comm (Q k'.succ 0), inv_mul_cancel_left₀ a2.ne']
      · obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.mpr hl
        simp only [Fin.cases_succ, Fin.cases_zero, L, D, Matrix.of_apply, mul_zero, zero_add];rw [Finset.sum_eq_single k']
        · simp
        · intro x _ hxk;have a3 : k'.succ ≠ x.succ := fun h => hxk (Fin.succ_injective _ h).symm;simp [a3, Fin.succ_ne_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
  have b9 : ∀ l : Fin (n + 1), L j l = Fin.cases (motive := fun _ => ℝ) (Fin.cases (motive := fun _ => ℝ) 1 (fun _ => 0) l) (fun j' => Fin.cases (motive := fun _ => ℝ) (a⁻¹ * u j') (fun l' => if j' = l' then 1 else 0) l) j := by
    intro l
    by_cases hj : j = 0
    · subst hj
      by_cases hl : l = 0
      · subst hl; simp [L]
      · obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.mpr hl;simp [L, (Fin.succ_ne_zero l').symm, Fin.succ_ne_zero]
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
      by_cases hl : l = 0
      · subst hl; simp [L, Fin.succ_ne_zero, u]
      · obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.mpr hl;simp [L, Fin.succ_ne_zero]
  rw [Fin.sum_univ_succ];simp_rw [show ∀ x : Fin (n + 1), (∑ y : Fin (n + 1), L i y * D y x) = (L * D) i x from fun _ => rfl, d4, b9]
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj; simp [a]
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj;simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero];rw [c5 j', <- mul_assoc, mul_inv_cancel₀ a2.ne', one_mul]
  · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
    by_cases hj : j = 0
    · subst hj; simp [u]
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj;simp only [Fin.cases_zero, Fin.cases_succ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, S, Matrix.of_apply];ring
 have c0 : Q.det = a * S.det := by rw [<- a8, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, a7, b8];ring
 refine ⟨a2, b5, c0, fun hS_det y => ?_⟩
 have a4 : a0 * L = 1 := by
  ext i j;rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp only [a0, L, Matrix.of_apply, ↓reduceIte, one_mul]
      have h0 : ∑ x : Fin n, (if (0 : Fin (n + 1)) = x.succ then (1 : ℝ) else
           if x.succ = 0 then -(a⁻¹ * Q 0 0) else 0) *
          (if x.succ = 0 then 1 else a⁻¹ * Q x.succ 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        simp [(Fin.succ_ne_zero x).symm, Fin.succ_ne_zero]
      rw [h0, add_zero]
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
      simp only [a0, L, Matrix.of_apply, (Fin.succ_ne_zero j').symm, Fin.succ_ne_zero, ↓reduceIte, mul_zero, zero_add]
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [(Fin.succ_ne_zero x).symm]
  · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
    by_cases hj : j = 0
    · subst hj
      simp only [a0, L, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte, mul_one];rw [Finset.sum_eq_single i']
      · simp
      · intro x _ hxi;have a3 : i'.succ ≠ x.succ := fun h => hxi (Fin.succ_injective _ h).symm;simp [a3]
      · intro h; exact absurd (Finset.mem_univ _) h
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
      simp only [a0, L, Matrix.of_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero j').symm, ↓reduceIte, mul_zero, zero_add];rw [Finset.sum_eq_single i']
      · simp
      · intro x _ hxi;have a3 : i'.succ ≠ x.succ := fun h => hxi (Fin.succ_injective _ h).symm;simp [a3]
      · intro h; exact absurd (Finset.mem_univ _) h
 have a9 : L * a0 = 1 := by
  have b0 : IsUnit L.det := by rw [a7]; exact isUnit_one
  have c8 : L⁻¹ = a0 := Matrix.inv_eq_left_inv a4;rw [<- c8, Matrix.mul_nonsing_inv L b0]
 let a1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => Fin.cases (motive := fun _ => ℝ) (Fin.cases (motive := fun _ => ℝ) a⁻¹ (fun _ => 0) j) (fun i' => Fin.cases (motive := fun _ => ℝ) 0 (fun j' => S⁻¹ i' j') j) i
 have b1 : a1 * D = 1 := by
  have b2 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS_det);ext i j;rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj;simp [a1, D, inv_mul_cancel₀ a2.ne']
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj;simp [a1, D, (Fin.succ_ne_zero j').symm]
  · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
    by_cases hj : j = 0
    · subst hj;simp [a1, D, Fin.succ_ne_zero]
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
      simp only [a1, D, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add];have h := congr_fun (congr_fun b2 i') j';simpa [Matrix.mul_apply, Matrix.one_apply] using h
 have c3 : Q⁻¹ = a0.transpose * a1 * a0 := by
  have c9 : (a0.transpose * a1 * a0) * Q = 1 := by
    calc
      (a0.transpose * a1 * a0) * Q
          = (a0.transpose * a1 * a0) * (L * D * L.transpose) := by rw [a8]
      _ = a0.transpose * (a1 * ((a0 * L) * D)) * L.transpose := by simp only [Matrix.mul_assoc]
      _ = a0.transpose * (a1 * D) * L.transpose := by rw [a4, Matrix.one_mul]
      _ = a0.transpose * L.transpose := by rw [b1, Matrix.mul_one]
      _ = (L * a0).transpose := (Matrix.transpose_mul L a0).symm
      _ = 1 := by rw [a9, Matrix.transpose_one]
  exact Matrix.inv_eq_left_inv c9
 let z : Fin (n + 1) -> ℂ := fun k => ∑ i : Fin (n + 1), (a0 k i : ℂ) * y i
 have d5 : z 0 = y 0 := by
  simp only [z, Fin.sum_univ_succ, a0, Matrix.of_apply, ↓reduceIte, Complex.ofReal_one, one_mul]
  have h0 : ∑ x : Fin n, (((if (0 : Fin (n + 1)) = x.succ then (1 : ℝ) else
        if x.succ = 0 then -(a⁻¹ * Q 0 0) else 0) : ℝ) : ℂ) * y x.succ = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [(Fin.succ_ne_zero x).symm, Fin.succ_ne_zero]
  rw [h0, add_zero]
 have b3 : ∀ k' : Fin n, z k'.succ = y k'.succ - ((a⁻¹ * u k' : ℝ) : ℂ) * y 0 := by
  intro k';simp only [z, Fin.sum_univ_succ, a0, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte, u];rw [Finset.sum_eq_single k']
  · simp only [↓reduceIte, Complex.ofReal_one, one_mul, Complex.ofReal_neg];ring
  · intro x _ hxk;have a3 : k'.succ ≠ x.succ := fun h => hxk (Fin.succ_injective _ h).symm;simp [a3]
  · intro h; exact absurd (Finset.mem_univ _) h
 have c4 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ((Q⁻¹ i j : ℝ) : ℂ) * y i * y j = ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), ((a1 k l : ℝ) : ℂ) * z k * z l := by
  have d0 : ∀ i j : Fin (n + 1), ((Q⁻¹ i j : ℝ) : ℂ) = ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), (a0 k i : ℂ) * (a1 k l : ℂ) * (a0 l j : ℂ) := by
    intro i j;rw [c3];simp only [Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul];rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
  simp_rw [d0, Finset.sum_mul]
  calc
    ∑ i, ∑ j, ∑ k, ∑ l, (a0 k i : ℂ) * (a1 k l : ℂ) * (a0 l j : ℂ) * y i * y j
        = ∑ i, ∑ k, ∑ j, ∑ l, (a0 k i : ℂ) * (a1 k l : ℂ) * (a0 l j : ℂ) * y i * y j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ l, ∑ j, (a0 k i : ℂ) * (a1 k l : ℂ) * (a0 l j : ℂ) * y i * y j := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, (a0 k i : ℂ) * (a1 k l : ℂ) * (a0 l j : ℂ) * y i * y j := Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ j, (a0 k i : ℂ) * (a1 k l : ℂ) * (a0 l j : ℂ) * y i * y j := Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ l, ((a1 k l : ℝ) : ℂ) * z k * z l := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          simp only [z, Finset.mul_sum, Finset.sum_mul];rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
 rw [c4, Fin.sum_univ_succ];simp_rw [Fin.sum_univ_succ, a1, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, d5, b3];ring
lemma IsSymPosDef.det_pos {n : ℕ} {Q : M0 n} (hQ : IsSymPosDef Q) :
   0 < Q.det := by
 induction n with
 | zero => simp
 | succ m ih =>
   obtain ⟨a0, a1, a2, _⟩ := O5 hQ;rw [a2];exact mul_pos a0 (ih a1)
set_option maxHeartbeats 400000 in
theorem R6 : ∀ (n : ℕ) (Q : M0 n), IsSymPosDef Q -> ∀ (b : Fin n -> ℂ), (∑' v : Fin n -> ℤ, Complex.exp (-Real.pi * (∑ i, ∑ j, (Q i j : ℂ) * (v i : ℂ) * (v j : ℂ)) + 2 * Real.pi * ∑ i, b i * (v i : ℂ))) = (((Q.det : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∑' w : Fin n -> ℤ, Complex.exp (-Real.pi * ∑ i, ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * ((w i : ℂ) + Complex.I * b i) * ((w j : ℂ) + Complex.I * b j)) := by
 intro n
 induction n with
 | zero =>
   intro Q _ b
   have c3 : ∀ f : (Fin 0 -> ℤ) -> ℂ, (∑' v : Fin 0 -> ℤ, f v) = f 0 := fun f => by
    rw [tsum_fintype, Finset.sum_eq_single (0 : Fin 0 -> ℤ)]
    · intro x _ hx; exact absurd (Subsingleton.elim x 0) hx
    · intro h; exact absurd (Finset.mem_univ _) h
   rw [c3, c3];simp
 | succ n ih =>
   intro Q hQ b;let a : ℝ := Q 0 0;let u : Fin n -> ℝ := fun i => Q i.succ 0;let S : M0 n := Matrix.of fun i j => Q i.succ j.succ - a⁻¹ * u i * u j;obtain ⟨a2, a9, b8, b4⟩ := O5 hQ;have a4 : 0 < S.det := a9.det_pos
   have e8 : ∀ j : Fin n, Q 0 j.succ = u j := fun j => by
    have h := congr_fun (congr_fun hQ.1 0) j.succ;exact h.symm
   let e : (ℤ × (Fin n -> ℤ)) ≃ (Fin (n + 1) -> ℤ) := G6 n;have b9 := K9 hQ b;have a5 : Summable (fun p : ℤ × (Fin n -> ℤ) => Complex.exp (-Real.pi * (∑ i, ∑ j, (Q i j : ℂ) * (e p i : ℂ) * (e p j : ℂ)) + 2 * Real.pi * ∑ i, b i * (e p i : ℂ))) := e.summable_iff.mpr b9;rw [<- e.tsum_eq, a5.tsum_prod]
   have a7 : Summable (Function.uncurry fun (v₀ : ℤ) (v' : Fin n -> ℤ) => Complex.exp (-Real.pi * (∑ i, ∑ j, (Q i j : ℂ) * (e (v₀, v') i : ℂ) * (e (v₀, v') j : ℂ)) + 2 * Real.pi * ∑ i, b i * (e (v₀, v') i : ℂ))) := a5;rw [<- a7.tsum_comm]
   have d7 : 0 < (a : ℂ).re := by simpa using a2
   have c5 : (1 : ℂ) / (a : ℂ) ^ (1 / 2 : ℂ) = (((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) := by
    have e9 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    have h1 : (a : ℂ) ^ (1 / 2 : ℂ) = (((a ^ (1 / 2 : ℝ) : ℝ) : ℂ)) := by rw [e9, <- Complex.ofReal_cpow a2.le]
    rw [h1, <- Complex.ofReal_one, <- Complex.ofReal_div, one_div, <- Real.rpow_neg a2.le]
   let a3 : (Fin n -> ℤ) -> ℂ := fun v' => -Real.pi * (∑ i : Fin n, ∑ j : Fin n, (Q i.succ j.succ : ℂ) * (v' i : ℂ) * (v' j : ℂ)) + 2 * Real.pi * ∑ i : Fin n, b i.succ * (v' i : ℂ);let a0 : (Fin n -> ℤ) -> ℤ -> ℂ := fun v' m => Complex.exp (-Real.pi / (a : ℂ) * ((m : ℂ) + Complex.I * (b 0 - ∑ i : Fin n, (u i : ℂ) * (v' i : ℂ))) ^ 2 + a3 v')
   have c8 : ∀ v' : Fin n -> ℤ, (∑' v₀ : ℤ, Complex.exp (-Real.pi * (∑ i, ∑ j, (Q i j : ℂ) * (e (v₀, v') i : ℂ) * (e (v₀, v') j : ℂ)) + 2 * Real.pi * ∑ i, b i * (e (v₀, v') i : ℂ))) = (((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * ∑' m : ℤ, a0 v' m := by
    intro v'
    have c0 : ∀ v₀ : ℤ, Complex.exp (-Real.pi * (∑ i, ∑ j, (Q i j : ℂ) * (e (v₀, v') i : ℂ) * (e (v₀, v') j : ℂ)) + 2 * Real.pi * ∑ i, b i * (e (v₀, v') i : ℂ)) = Complex.exp (a3 v') * Complex.exp (-Real.pi * (a : ℂ) * (v₀ : ℂ) ^ 2 + 2 * Real.pi * (b 0 - ∑ i : Fin n, (u i : ℂ) * (v' i : ℂ)) * (v₀ : ℂ)) := by
      intro v₀;rw [<- Complex.exp_add];congr 1;simp only [e, G6, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, a3]
      have c6 : ∑ j : Fin n, (Q 0 j.succ : ℂ) * (v₀ : ℂ) * (v' j : ℂ) = (v₀ : ℂ) * ∑ j : Fin n, (u j : ℂ) * (v' j : ℂ) := by
       rw [Finset.mul_sum]
       refine Finset.sum_congr rfl fun j _ => ?_
       rw [e8 j]; ring
      have c7 : ∑ i : Fin n, (Q i.succ 0 : ℂ) * (v' i : ℂ) * (v₀ : ℂ) = (v₀ : ℂ) * ∑ i : Fin n, (u i : ℂ) * (v' i : ℂ) := by
       rw [Finset.mul_sum]
       refine Finset.sum_congr rfl fun i _ => ?_
       change (u i : ℂ) * (v' i : ℂ) * (v₀ : ℂ) = _;ring
      rw [Finset.sum_add_distrib, c6, c7];change _ = _ + (-Real.pi * (Q 0 0 : ℂ) * (v₀ : ℂ) ^ 2 + 2 * Real.pi * (b 0 - ∑ i : Fin n, (u i : ℂ) * (v' i : ℂ)) * (v₀ : ℂ));ring
    simp_rw [c0, tsum_mul_left, Complex.tsum_exp_neg_quadratic d7, c5];rw [mul_left_comm, <- tsum_mul_left];congr 1
    refine tsum_congr fun m => ?_
    simp only [a0, <- Complex.exp_add, add_comm]
   simp_rw [c8, tsum_mul_left]
   have b0 : Summable (Function.uncurry a0) := by
    refine Summable.of_norm ?_
    have d8 : ∀ p : (Fin n -> ℤ) × ℤ, ‖Function.uncurry a0 p‖ = Real.exp (Real.pi / a * ((b 0).re ^ 2 - (b 0).im ^ 2)) * Real.exp (-(Real.pi / a) * (p.2 : ℝ) ^ 2 + (2 * Real.pi / a * (b 0).im) * (p.2 : ℝ)) * Real.exp (-Real.pi * (∑ i, ∑ j, (p.1 i : ℝ) * S i j * (p.1 j : ℝ)) + ∑ i, (2 * Real.pi * ((b i.succ).re - a⁻¹ * (b 0).re * u i)) * (p.1 i : ℝ)) := by
      rintro ⟨v', m⟩;simp only [Function.uncurry, a0, Complex.norm_exp, <- Real.exp_add];congr 1;set U : ℝ := ∑ i : Fin n, u i * (v' i : ℝ)
      have d9 : (∑ i : Fin n, (u i : ℂ) * (v' i : ℂ)) = (U : ℂ) := by simp [U, Complex.ofReal_sum]
      rw [d9]
      have c9 : (((m : ℂ) + Complex.I * (b 0 - (U : ℂ))) ^ 2).re = ((m : ℝ) - (b 0).im) ^ 2 - ((b 0).re - U) ^ 2 := by rw [sq, Complex.mul_re];simp only [Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im];ring
      have b5 : (-Real.pi / (a : ℂ) * ((m : ℂ) + Complex.I * (b 0 - (U : ℂ))) ^ 2).re = -(Real.pi / a) * (((m : ℝ) - (b 0).im) ^ 2 - ((b 0).re - U) ^ 2) := by
       have h1 : (-Real.pi / (a : ℂ)) = ((-(Real.pi / a) : ℝ) : ℂ) := by push_cast; ring
       rw [h1, Complex.re_ofReal_mul, c9]
      have c1 : (a3 v').re = -Real.pi * (∑ i, ∑ j, (v' i : ℝ) * Q i.succ j.succ * (v' j : ℝ)) + ∑ i, (2 * Real.pi * (b i.succ).re) * (v' i : ℝ) := by
       simp only [a3, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.re_sum, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im, zero_mul, mul_zero, sub_zero, neg_zero, add_zero, Finset.mul_sum];congr 1
       · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
       · refine Finset.sum_congr rfl fun i _ => by ring
      have b6 : ∑ i, ∑ j, (v' i : ℝ) * S i j * (v' j : ℝ) = (∑ i, ∑ j, (v' i : ℝ) * Q i.succ j.succ * (v' j : ℝ)) - a⁻¹ * U ^ 2 := by
       simp only [S, Matrix.of_apply, mul_sub, sub_mul, Finset.sum_sub_distrib];congr 1
       have h2 : ∑ i : Fin n, ∑ j : Fin n, (v' i : ℝ) * (a⁻¹ * u i * u j) * (v' j : ℝ) = a⁻¹ * U * U := by
         simp only [U, Finset.mul_sum, Finset.sum_mul]
         refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
       rw [h2]; ring
      have b1 : ∑ i : Fin n, (2 * Real.pi * ((b i.succ).re - a⁻¹ * (b 0).re * u i)) * (v' i : ℝ) = (∑ i : Fin n, (2 * Real.pi * (b i.succ).re) * (v' i : ℝ)) -
          2 * Real.pi * a⁻¹ * (b 0).re * U := by
       have h1 : ∀ i : Fin n, (2 * Real.pi * ((b i.succ).re - a⁻¹ * (b 0).re * u i)) * (v' i : ℝ) = (2 * Real.pi * (b i.succ).re) * (v' i : ℝ) - (2 * Real.pi * a⁻¹ * (b 0).re) * (u i * (v' i : ℝ)) := fun i => by ring
       simp_rw [h1, Finset.sum_sub_distrib, <- Finset.mul_sum];rfl
      rw [Complex.add_re, b5, c1, b6, b1];field_simp [a2.ne'];ring
    simp_rw [d8];have d0 : Summable (fun m : ℤ => Real.exp (-(Real.pi / a) * (m : ℝ) ^ 2 + (2 * Real.pi / a * (b 0).im) * (m : ℝ))) := J2 (div_pos Real.pi_pos a2) _
    have d1 : Summable (fun v' : Fin n -> ℤ => Real.exp (-Real.pi * (∑ i, ∑ j, (v' i : ℝ) * S i j * (v' j : ℝ)) + ∑ i, (2 * Real.pi * ((b i.succ).re - a⁻¹ * (b 0).re * u i)) * (v' i : ℝ))) := I6 a9 _;have e0 := Summable.mul_of_nonneg d1 d0 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    refine (e0.mul_left (Real.exp (Real.pi / a * ((b 0).re ^ 2 - (b 0).im ^ 2)))).congr fun p => ?_
    ring
   rw [<- b0.tsum_comm]
   have d2 : ∀ m : ℤ, (∑' v' : Fin n -> ℤ, a0 v' m) = (((S.det : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∑' w' : Fin n -> ℤ, Complex.exp (-Real.pi * ∑ i, ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * ((e (m, w') i : ℂ) + Complex.I * b i) * ((e (m, w') j : ℂ) + Complex.I * b j)) := by
    intro m;let a1 : ℂ := (m : ℂ) + Complex.I * b 0;let b' : Fin n -> ℂ := fun i => b i.succ + Complex.I * ((a⁻¹ : ℝ) : ℂ) * a1 * (u i : ℂ)
    have c2 : ∀ v' : Fin n -> ℤ, a0 v' m = Complex.exp (-Real.pi * ((a⁻¹ : ℝ) : ℂ) * a1 ^ 2) * Complex.exp (-Real.pi * (∑ i, ∑ j, (S i j : ℂ) * (v' i : ℂ) * (v' j : ℂ)) + 2 * Real.pi * ∑ i, b' i * (v' i : ℂ)) := by
      intro v';rw [<- Complex.exp_add];simp only [a0, a3];congr 1;set U : ℂ := ∑ i : Fin n, (u i : ℂ) * (v' i : ℂ)
      have e3 : ∑ i : Fin n, ∑ j : Fin n, (S i j : ℂ) * (v' i : ℂ) * (v' j : ℂ) = (∑ i : Fin n, ∑ j : Fin n, (Q i.succ j.succ : ℂ) * (v' i : ℂ) * (v' j : ℂ)) - ((a⁻¹ : ℝ) : ℂ) * U ^ 2 := by
       simp only [S, Matrix.of_apply, Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, Finset.sum_sub_distrib];congr 1
       have h2 : ∑ i : Fin n, ∑ j : Fin n, ((a⁻¹ : ℝ) : ℂ) * (u i : ℂ) * (u j : ℂ) * (v' i : ℂ) * (v' j : ℂ) = ((a⁻¹ : ℝ) : ℂ) * U * U := by
         simp only [U, Finset.mul_sum, Finset.sum_mul]
         refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
       rw [h2]; ring
      have e1 : ∑ i : Fin n, b' i * (v' i : ℂ) = (∑ i : Fin n, b i.succ * (v' i : ℂ)) + Complex.I * ((a⁻¹ : ℝ) : ℂ) * a1 * U := by
       simp only [b', add_mul, Finset.sum_add_distrib, U, Finset.mul_sum];congr 1
       refine Finset.sum_congr rfl fun i _ => by ring
      rw [e3, e1];have e4 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a2.ne'
      have h1 : (m : ℂ) + Complex.I * (b 0 - U) = a1 - Complex.I * U := by simp only [a1]; ring
      have f0 : (a1 - Complex.I * U) ^ 2 = a1 ^ 2 - 2 * Complex.I * a1 * U - U ^ 2 := by
       linear_combination U ^ 2 * Complex.I_sq
      rw [h1, f0, Complex.ofReal_inv];field_simp [e4];ring
    simp_rw [c2, tsum_mul_left, ih S a9 b'];rw [mul_left_comm, <- tsum_mul_left];congr 1
    refine tsum_congr fun w' => ?_
    rw [<- Complex.exp_add];congr 1;let y : Fin (n + 1) -> ℂ := fun i => (e (m, w') i : ℂ) + Complex.I * b i
    have d3 : y 0 = a1 := by simp [y, e, G6, a1]
    have d4 : ∀ i : Fin n, (w' i : ℂ) + Complex.I * b' i = y i.succ - ((a⁻¹ * u i : ℝ) : ℂ) * y 0 := by
      intro i;rw [d3];simp only [y, e, G6, Equiv.coe_fn_mk, Fin.cases_succ, b', Complex.ofReal_mul]
      linear_combination (((a⁻¹ : ℝ) : ℂ) * a1 * (u i : ℂ)) * Complex.I_sq
    have c4 := b4 a4.ne' y;simp_rw [d4, d3];rw [d3] at c4;change -Real.pi * ((a⁻¹ : ℝ) : ℂ) * a1 ^ 2 + -Real.pi * ∑ i, ∑ j, ((S⁻¹ i j : ℝ) : ℂ) * (y i.succ - ((a⁻¹ * u i : ℝ) : ℂ) * a1) * (y j.succ - ((a⁻¹ * u j : ℝ) : ℂ) * a1) = -Real.pi * ∑ i, ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * y i * y j;rw [c4];ring
   simp_rw [d2, tsum_mul_left, <- mul_assoc]
   have b7 : (((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * (((S.det : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (((Q.det : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by rw [<- Complex.ofReal_mul, <- Real.mul_rpow a2.le a4.le, <- b8]
   rw [b7];congr 1
   have a6 : IsSymPosDef Q⁻¹ := by
    have b3 : IsUnit Q.det := isUnit_iff_ne_zero.mpr (by rw [b8]; exact (mul_pos a2 a4).ne')
    refine ⟨?_, ?_⟩
    · rw [Matrix.transpose_nonsing_inv, hQ.1]
    · intro x hx
      let z : Fin (n + 1) -> ℝ := Q⁻¹ *ᵥ x
      have e2 : z ≠ 0 := by
       intro hz0;apply hx
       have h1 : Q *ᵥ z = x := by simp only [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q b3, Matrix.one_mulVec]
       rw [hz0, Matrix.mulVec_zero] at h1;exact h1.symm
      have f3 := hQ.2 z e2
      have f1 : ∑ i, ∑ j, x i * Q⁻¹ i j * x j = ∑ i, ∑ j, z i * Q i j * z j := by
       have f2 : Q *ᵥ z = x := by simp only [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q b3, Matrix.one_mulVec]
       calc
         ∑ i, ∑ j, x i * Q⁻¹ i j * x j
           = ∑ i, x i * z i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [z, Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
         _ = ∑ i, (Q *ᵥ z) i * z i := by rw [f2]
         _ = ∑ i, ∑ j, z i * Q i j * z j := by
            simp only [Matrix.mulVec, dotProduct, Finset.sum_mul];rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            have a8 := congr_fun (congr_fun hQ.1 j) i;simp only [Matrix.transpose_apply] at a8;rw [a8]; ring
      rwa [f1]
   have d5 : Summable (fun w : Fin (n + 1) -> ℤ => Complex.exp (-Real.pi * ∑ i, ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * ((w i : ℂ) + Complex.I * b i) * ((w j : ℂ) + Complex.I * b j))) := by
    have e5 : ∀ w : Fin (n + 1) -> ℤ, Complex.exp (-Real.pi * ∑ i, ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * ((w i : ℂ) + Complex.I * b i) * ((w j : ℂ) + Complex.I * b j)) = Complex.exp (-Real.pi * ∑ i, ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * (Complex.I * b i) * (Complex.I * b j)) * Complex.exp (-Real.pi * (∑ i, ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * (w i : ℂ) * (w j : ℂ)) + 2 * Real.pi * ∑ i, (-(Complex.I * ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * b j)) * (w i : ℂ)) := by
      intro w;rw [<- Complex.exp_add];congr 1
      have d6 : ∑ i, ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * (w i : ℂ) * (Complex.I * b j) = ∑ i, ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * (Complex.I * b i) * (w j : ℂ) := by
       rw [Finset.sum_comm]
       refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
       have a8 := congr_fun (congr_fun a6.1 j) i;simp only [Matrix.transpose_apply] at a8;rw [a8]; ring
      have e6 : ∑ i, (-(Complex.I * ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * b j)) * (w i : ℂ) = -(∑ i, ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * (w i : ℂ) * (Complex.I * b j)) := by
       rw [<- Finset.sum_neg_distrib]
       refine Finset.sum_congr rfl fun i _ => ?_
       rw [neg_mul, Finset.mul_sum, Finset.sum_mul];congr 1
       refine Finset.sum_congr rfl fun j _ => by ring
      have e7 : ∑ i, ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * ((w i : ℂ) + Complex.I * b i) * ((w j : ℂ) + Complex.I * b j) = (∑ i, ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * (w i : ℂ) * (w j : ℂ)) + 2 * (∑ i, ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * (w i : ℂ) * (Complex.I * b j)) + (∑ i, ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * (Complex.I * b i) * (Complex.I * b j)) := by
       have h1 : ∀ i j, ((Q⁻¹ i j : ℝ) : ℂ) * ((w i : ℂ) + Complex.I * b i) * ((w j : ℂ) + Complex.I * b j) = ((Q⁻¹ i j : ℝ) : ℂ) * (w i : ℂ) * (w j : ℂ) + ((Q⁻¹ i j : ℝ) : ℂ) * (w i : ℂ) * (Complex.I * b j) + ((Q⁻¹ i j : ℝ) : ℂ) * (Complex.I * b i) * (w j : ℂ) + ((Q⁻¹ i j : ℝ) : ℂ) * (Complex.I * b i) * (Complex.I * b j) := fun i j => by ring
       simp_rw [h1, Finset.sum_add_distrib, <- d6];ring
      rw [e7, e6];ring
    simp_rw [e5];exact (K9 a6 _).mul_left _
   have b2 : Summable (fun p : ℤ × (Fin n -> ℤ) => Complex.exp (-Real.pi * ∑ i, ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * ((e p i : ℂ) + Complex.I * b i) * ((e p j : ℂ) + Complex.I * b j))) := e.summable_iff.mpr d5;rw [<- b2.tsum_prod]
   exact e.tsum_eq (fun w : Fin (n + 1) -> ℤ => Complex.exp (-Real.pi * ∑ i, ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * ((w i : ℂ) + Complex.I * b i) * ((w j : ℂ) + Complex.I * b j)))
lemma G8 {n : ℕ} (A : M0 n) (x : Fin n -> ℝ) :
  ∑ i, ∑ j, x i * (A.transpose * A) i j * x j = ∑ k, ((A *ᵥ x) k) ^ 2 := by
 simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, sq];simp_rw [Finset.mul_sum, Finset.sum_mul]
 calc
  ∑ i, ∑ j, ∑ k, x i * (A k i * A k j) * x j
   = ∑ i, ∑ k, ∑ j, x i * (A k i * A k j) * x j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
  _ = ∑ k, ∑ i, ∑ j, x i * (A k i * A k j) * x j := Finset.sum_comm
  _ = ∑ k, ∑ i, ∑ j, A k i * x i * (A k j * x j) := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  _ = ∑ k, ∑ j, ∑ i, A k i * x i * (A k j * x j) := Finset.sum_congr rfl fun k _ => Finset.sum_comm
theorem T4 {n : ℕ} (g : SLR n) : (∑' v : Fin n -> ℤ, Real.exp (-2 * Real.pi * ∑ i, ((g.1 *ᵥ fun j => (v j : ℝ)) i) ^ 2)) = (2 : ℝ) ^ (-(n : ℝ) / 2) * ∑' w : Fin n -> ℤ, Real.exp (-(Real.pi / 2) * ∑ i, (((B2 g).1 *ᵥ fun j => (w j : ℝ)) i) ^ 2) := by
 let Q : M0 n := (2 : ℝ) • (g.1.transpose * g.1)
 have a0 : ∀ x : Fin n -> ℝ, ∑ i, ∑ j, x i * Q i j * x j = 2 * ∑ k, ((g.1 *ᵥ x) k) ^ 2 := by
  intro x;rw [<- G8 g.1 x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Q, Matrix.smul_apply, smul_eq_mul];ring
 have a7 : IsSymPosDef Q := by
  refine ⟨?_, ?_⟩
  · simp [Q, Matrix.transpose_smul, Matrix.transpose_mul]
  · intro x hx
    rw [a0]
    have a8 : g.1 *ᵥ x ≠ 0 := by
     intro h0;apply hx
     have h1 : (g⁻¹).1 *ᵥ (g.1 *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec]
      have hm : (g⁻¹).1 * g.1 = 1 := by rw [<- Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
      rw [hm, Matrix.one_mulVec]
     rw [h0, Matrix.mulVec_zero] at h1;exact h1.symm
    obtain ⟨a4, b2⟩ : ∃ a4, (g.1 *ᵥ x) a4 ≠ 0 := by
     by_contra hall
     push Not at hall
     exact a8 (funext hall)
    have b5 : 0 < ∑ k, ((g.1 *ᵥ x) k) ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero b2) (Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ a4));linarith
 have a9 : Q.det = (2 : ℝ) ^ n := by simp only [Q, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose, g.2, mul_one]
 have b0 : Q⁻¹ = ((2 : ℝ)⁻¹) • ((B2 g).1.transpose * (B2 g).1) := by
  apply Matrix.inv_eq_left_inv;simp only [Q, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_inv_cancel₀ (two_ne_zero (α := ℝ)), one_smul]
  have b1 : (B2 g).1 = (g⁻¹).1.transpose := rfl;rw [b1, Matrix.transpose_transpose]
  calc
    (g⁻¹).1 * (g⁻¹).1.transpose * (g.1.transpose * g.1)
      = (g⁻¹).1 * ((g⁻¹).1.transpose * g.1.transpose) * g.1 := by simp only [Matrix.mul_assoc]
    _ = (g⁻¹).1 * (g.1 * (g⁻¹).1).transpose * g.1 := by rw [Matrix.transpose_mul]
    _ = (g⁻¹).1 * 1 * g.1 := by
      have hm : g.1 * (g⁻¹).1 = 1 := by rw [<- Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
      rw [hm, Matrix.transpose_one]
    _ = (g⁻¹).1 * g.1 := by rw [Matrix.mul_one]
    _ = 1 := by rw [<- Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
 have a1 : ∀ x : Fin n -> ℝ, ∑ i, ∑ j, x i * Q⁻¹ i j * x j = 2⁻¹ * ∑ k, (((B2 g).1 *ᵥ x) k) ^ 2 := by
  intro x;rw [<- G8 (B2 g).1 x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [b0];simp only [Matrix.smul_apply, smul_eq_mul];ring
 have a2 := R6 n Q a7 0
 have b3 : ∀ v : Fin n -> ℤ, Complex.exp (-Real.pi * (∑ i, ∑ j, (Q i j : ℂ) * (v i : ℂ) * (v j : ℂ)) + 2 * Real.pi * ∑ i, (0 : ℂ) * (v i : ℂ)) = ((Real.exp (-2 * Real.pi * ∑ i, ((g.1 *ᵥ fun j => (v j : ℝ)) i) ^ 2) : ℝ) : ℂ) := by
  intro v;rw [Complex.ofReal_exp];congr 1;simp only [zero_mul, Finset.sum_const_zero, mul_zero, add_zero];have h1 := a0 (fun j => (v j : ℝ))
  have h2 : ∑ i, ∑ j, (Q i j : ℂ) * (v i : ℂ) * (v j : ℂ) = ((∑ i, ∑ j, (v i : ℝ) * Q i j * (v j : ℝ) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h2, h1]
  push_cast
  ring
 have b4 : ∀ w : Fin n -> ℤ, Complex.exp (-Real.pi * ∑ i, ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * ((w i : ℂ) + Complex.I * (0 : ℂ)) * ((w j : ℂ) + Complex.I * (0 : ℂ))) = ((Real.exp (-(Real.pi / 2) * ∑ i, (((B2 g).1 *ᵥ fun j => (w j : ℝ)) i) ^ 2) : ℝ) : ℂ) := by
  intro w;rw [Complex.ofReal_exp];congr 1;simp only [mul_zero, add_zero];have h1 := a1 (fun j => (w j : ℝ))
  have h2 : ∑ i, ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * (w i : ℂ) * (w j : ℂ) = ((∑ i, ∑ j, (w i : ℝ) * Q⁻¹ i j * (w j : ℝ) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h2, h1]
  push_cast
  ring
 have a3 : ((Q.det : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) = (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  rw [a9, <- Real.rpow_natCast, <- Real.rpow_mul (by norm_num : (0 : ℝ) <= 2)]
  congr 1;ring
 have a5 : (∑' v : Fin n -> ℤ, Complex.exp (-Real.pi * (∑ i, ∑ j, (Q i j : ℂ) * (v i : ℂ) * (v j : ℂ)) + 2 * Real.pi * ∑ i, (0 : ℂ) * (v i : ℂ))) = ((∑' v : Fin n -> ℤ, Real.exp (-2 * Real.pi * ∑ i, ((g.1 *ᵥ fun j => (v j : ℝ)) i) ^ 2) : ℝ) : ℂ) := by rw [Complex.ofReal_tsum];exact tsum_congr b3
 have a6 : (∑' w : Fin n -> ℤ, Complex.exp (-Real.pi * ∑ i, ∑ j, ((Q⁻¹ i j : ℝ) : ℂ) * ((w i : ℂ) + Complex.I * (0 : ℂ)) * ((w j : ℂ) + Complex.I * (0 : ℂ)))) = ((∑' w : Fin n -> ℤ, Real.exp (-(Real.pi / 2) * ∑ i, (((B2 g).1 *ᵥ fun j => (w j : ℝ)) i) ^ 2) : ℝ) : ℂ) := by rw [Complex.ofReal_tsum];exact tsum_congr b4
 simp only [Pi.zero_apply] at a2;rw [a5, a6, a3, <- Complex.ofReal_mul] at a2;exact Complex.ofReal_injective a2
lemma O0 {n : ℕ} (g : SLR n) {a : ℝ} (ha : 0 < a) :
  Summable (fun v : Fin n -> ℤ => Real.exp (-a * Real.pi * ∑ i, ((g.1 *ᵥ fun j => (v j : ℝ)) i) ^ 2)) := by
 let Q : M0 n := a • (g.1.transpose * g.1)
 have a0 : ∀ x : Fin n -> ℝ, ∑ i, ∑ j, x i * Q i j * x j = a * ∑ k, ((g.1 *ᵥ x) k) ^ 2 := by
  intro x;rw [<- G8 g.1 x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Q, Matrix.smul_apply, smul_eq_mul];ring
 have a2 : IsSymPosDef Q := by
  refine ⟨by simp [Q, Matrix.transpose_smul, Matrix.transpose_mul], fun x hx => ?_⟩
  rw [a0]
  have a3 : g.1 *ᵥ x ≠ 0 := by
   intro h0;apply hx
   have h1 : (g⁻¹).1 *ᵥ (g.1 *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec]
    have hm : (g⁻¹).1 * g.1 = 1 := by rw [<- Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [hm, Matrix.one_mulVec]
   rw [h0, Matrix.mulVec_zero] at h1;exact h1.symm
  obtain ⟨a1, a4⟩ : ∃ a1, (g.1 *ᵥ x) a1 ≠ 0 := by
   by_contra hall; push Not at hall; exact a3 (funext hall)
  have a5 : 0 < ∑ k, ((g.1 *ᵥ x) k) ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero a4) (Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ a1));exact mul_pos ha a5
 refine (I6 a2 0).congr fun v => ?_
 simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, a0];congr 1; ring
lemma P0 {n : ℕ} (g : SLR n) : (1 : U0) + ∑' v : {v : Fin n -> ℤ // v ≠ 0}, ENNReal.ofReal (Real.exp (-2 * Real.pi * ∑ i, ((g.1 *ᵥ fun j => (v.1 j : ℝ)) i) ^ 2)) = ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) / 2)) * ((1 : U0) + ∑' w : {w : Fin n -> ℤ // w ≠ 0}, ENNReal.ofReal (Real.exp (-(Real.pi / 2) * ∑ i, (((B2 g).1 *ᵥ fun j => (w.1 j : ℝ)) i) ^ 2))) := by
 have a4 := T4 g
 have a0 : ∀ (f : (Fin n -> ℤ) -> ℝ), (∀ v, 0 <= f v) -> f 0 = 1 -> Summable f -> ENNReal.ofReal (∑' v : Fin n -> ℤ, f v) = (1 : U0) + ∑' v : {v : Fin n -> ℤ // v ≠ 0}, ENNReal.ofReal (f v.1) := by
  intro f a5 hf0 a3;rw [ENNReal.ofReal_tsum_of_nonneg a5 a3];rw [ENNReal.tsum_eq_add_tsum_ite (0 : Fin n -> ℤ), hf0, ENNReal.ofReal_one];congr 1
  rw [<- tsum_subtype_eq_of_support_subset (s := {v : Fin n -> ℤ | v ≠ 0})]
  · refine tsum_congr fun v => ?_
    have hv : v.1 ≠ 0 := v.2;simp [hv]
  · intro v hv;simp only [Function.mem_support, ne_eq] at hv;intro h0;apply hv;simp [h0]
 have a1 : Summable (fun v : Fin n -> ℤ => Real.exp (-2 * Real.pi * ∑ i, ((g.1 *ᵥ fun j => (v j : ℝ)) i) ^ 2)) := O0 g two_pos
 have a2 : Summable (fun w : Fin n -> ℤ => Real.exp (-(Real.pi / 2) * ∑ i, (((B2 g).1 *ᵥ fun j => (w j : ℝ)) i) ^ 2)) := by
  refine (O0 (B2 g) (by norm_num : (0 : ℝ) < 1 / 2)).congr fun w => ?_
  congr 1; ring
 have a6 : Real.exp (-2 * Real.pi * ∑ i, ((g.1 *ᵥ fun j => ((0 : Fin n -> ℤ) j : ℝ)) i) ^ 2) = 1 := by
  have h0 : (fun j : Fin n => ((0 : Fin n -> ℤ) j : ℝ)) = 0 := by ext; simp
  rw [h0, Matrix.mulVec_zero];simp
 have a7 : Real.exp (-(Real.pi / 2) * ∑ i, (((B2 g).1 *ᵥ fun j => ((0 : Fin n -> ℤ) j : ℝ)) i) ^ 2) = 1 := by
  have h0 : (fun j : Fin n => ((0 : Fin n -> ℤ) j : ℝ)) = 0 := by ext; simp
  rw [h0, Matrix.mulVec_zero];simp
 have h1 := congr_arg ENNReal.ofReal a4
 rw [ENNReal.ofReal_mul (by positivity), a0 (fun v => Real.exp (-2 * Real.pi * ∑ i, ((g.1 *ᵥ fun j => (v j : ℝ)) i) ^ 2)) (fun _ => (Real.exp_pos _).le) a6 a1, a0 (fun w => Real.exp (-(Real.pi / 2) * ∑ i, (((B2 g).1 *ᵥ fun j => (w j : ℝ)) i) ^ 2)) (fun _ => (Real.exp_pos _).le) a7 a2] at h1
 exact h1
lemma M8 : ∀ (n : ℕ) {a : ℝ}, 0 < a -> (∫⁻ x : Fin n -> ℝ, ENNReal.ofReal (Real.exp (-a * ∑ i, (x i) ^ 2))) = ENNReal.ofReal ((Real.pi / a) ^ ((n : ℝ) / 2)) := by
 intro n
 induction n with
 | zero =>
   intro a _;simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, one_mul, Nat.cast_zero, zero_div, Real.rpow_zero];rw [show (volume : Measure (Fin 0 -> ℝ)) = Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) from rfl, Measure.pi_univ];simp
 | succ n ih =>
   intro a ha;have a4 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0;let F : ℝ × (Fin n -> ℝ) -> U0 := fun p => ENNReal.ofReal (Real.exp (-a * p.1 ^ 2)) * ENNReal.ofReal (Real.exp (-a * ∑ i : Fin n, (p.2 i) ^ 2))
   have a0 : Measurable F := (Measurable.ennreal_ofReal (by fun_prop)).mul (Measurable.ennreal_ofReal (by fun_prop))
   have a3 : (∫⁻ x : Fin (n + 1) -> ℝ, ENNReal.ofReal (Real.exp (-a * ∑ i, (x i) ^ 2))) = ∫⁻ p : ℝ × (Fin n -> ℝ), F p := by
    rw [<- a4.lintegral_comp a0]
    refine lintegral_congr fun x => ?_
    change ENNReal.ofReal (Real.exp (-a * ∑ i, (x i) ^ 2)) = ENNReal.ofReal (Real.exp (-a * (x 0) ^ 2)) * ENNReal.ofReal (Real.exp (-a * ∑ i : Fin n, (x i.succ) ^ 2));rw [<- ENNReal.ofReal_mul (Real.exp_pos _).le, <- Real.exp_add];congr 2;rw [Fin.sum_univ_succ];ring
   have a1 : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-a * t ^ 2))) := Measurable.ennreal_ofReal (by fun_prop)
   have a2 : Measurable (fun x : Fin n -> ℝ => ENNReal.ofReal (Real.exp (-a * ∑ i : Fin n, (x i) ^ 2))) := Measurable.ennreal_ofReal (by fun_prop)
   rw [a3, show (volume : Measure (ℝ × (Fin n -> ℝ))) = volume.prod volume from rfl, lintegral_prod F a0.aemeasurable];dsimp only [F];simp_rw [lintegral_const_mul _ a2];rw [lintegral_mul_const _ a1, ih ha]
   have a5 : (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-a * t ^ 2))) = ENNReal.ofReal (Real.sqrt (Real.pi / a)) := by rw [<- ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq ha) (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_gaussian]
   rw [a5, <- ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, <- Real.rpow_add (div_pos Real.pi_pos ha)];congr 2
   push_cast
   ring
lemma P7 {m : ℕ} (hm : 1 <= m + 1) : (A0 (m + 2) (A2 (m + 2))).toReal = (A0 (m + 1) (A2 (m + 1))).toReal * (riemannZeta ((m + 2 : ℕ) : ℂ)).re := by
 set n : ℕ := m + 2
 have b6 : 2 <= n := by omega
 have a6 : A0 n (A2 n) ≠ ⊤ := (C3 n (by omega)).ne
 have a7 : A0 (m + 1) (A2 (m + 1)) ≠ ⊤ := (C3 (m + 1) hm).ne;let fL : (Fin n -> ℝ) -> U0 := fun x => ENNReal.ofReal (Real.exp (-2 * Real.pi * ∑ i, (x i) ^ 2));let fR : (Fin n -> ℝ) -> U0 := fun x => ENNReal.ofReal (Real.exp (-(Real.pi / 2) * ∑ i, (x i) ^ 2))
 have a1 : Measurable fL := Measurable.ennreal_ofReal (by fun_prop)
 have a2 : Measurable fR := Measurable.ennreal_ofReal (by fun_prop)
 have a0 : ∀ i j : Fin n, Measurable (fun g : SLR n => g.1 i j) := fun i j => by
  have b8 : Continuous (fun g : SLR n => g.1 i j) := (B6 i j).comp continuous_subtype_val;exact b8.measurable
 have b9 : Measurable (fun g : SLR n => ∑' v : {v : Fin n -> ℤ // v ≠ 0}, fL (g.1 *ᵥ fun j => (v.1 j : ℝ))) := by
  refine Measurable.tsum fun v => a1.comp ?_
  refine measurable_pi_lambda _ fun i => ?_
  simp only [Matrix.mulVec, dotProduct];exact Finset.measurable_sum _ fun j _ => (a0 i j).mul measurable_const
 have b1 : Measurable (fun g : SLR n => ∑' w : {w : Fin n -> ℤ // w ≠ 0}, fR (g.1 *ᵥ fun j => (w.1 j : ℝ))) := by
  refine Measurable.tsum fun w => a2.comp ?_
  refine measurable_pi_lambda _ fun i => ?_
  simp only [Matrix.mulVec, dotProduct];exact Finset.measurable_sum _ fun j _ => (a0 i j).mul measurable_const
 have a8 : (∫⁻ g in A2 n, ((1 : U0) + ∑' v : {v : Fin n -> ℤ // v ≠ 0}, fL (g.1 *ᵥ fun j => (v.1 j : ℝ))) ∂(A0 n)) = (∫⁻ g in A2 n, ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) / 2)) * ((1 : U0) + ∑' w : {w : Fin n -> ℤ // w ≠ 0}, fR ((B2 g).1 *ᵥ fun j => (w.1 j : ℝ))) ∂(A0 n)) := setLIntegral_congr_fun (B0 n) fun g _ => P0 g
 have c2 : (∫⁻ g in A2 n, ((1 : U0) + ∑' v : {v : Fin n -> ℤ // v ≠ 0}, fL (g.1 *ᵥ fun j => (v.1 j : ℝ))) ∂(A0 n)) = A0 n (A2 n) + A0 (m + 1) (A2 (m + 1)) * ENNReal.ofReal (riemannZeta (n : ℂ)).re * ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) / 2)) := by
  rw [lintegral_add_left measurable_const, lintegral_const, one_mul, Measure.restrict_apply_univ, I2 hm a1]
  have a3 : ∫⁻ x : Fin n -> ℝ, fL x = ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) / 2)) := by
   have h := M8 n (a := 2 * Real.pi) (by positivity)
   have b2 : Real.pi / (2 * Real.pi) = 2⁻¹ := by field_simp [Real.pi_ne_zero]
   rw [b2] at h
   have c3 : (2⁻¹ : ℝ) ^ ((n : ℝ) / 2) = (2 : ℝ) ^ (-(n : ℝ) / 2) := by
    rw [Real.inv_rpow (by norm_num : (0 : ℝ) <= 2), <- Real.rpow_neg (by norm_num : (0 : ℝ) <= 2)]
    congr 1; ring
   rw [c3] at h;simpa [fL, neg_mul] using h
  rw [a3]
 have c4 : (∫⁻ g in A2 n, ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) / 2)) * ((1 : U0) + ∑' w : {w : Fin n -> ℤ // w ≠ 0}, fR ((B2 g).1 *ᵥ fun j => (w.1 j : ℝ))) ∂(A0 n)) = ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) / 2)) * (A0 n (A2 n) + A0 (m + 1) (A2 (m + 1)) * ENNReal.ofReal (riemannZeta (n : ℂ)).re * ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2))) := by
  let G : SLR n -> U0 := fun g => (1 : U0) + ∑' w : {w : Fin n -> ℤ // w ≠ 0}, fR (g.1 *ᵥ fun j => (w.1 j : ℝ));have a9 : Measurable G := measurable_const.add b1;have a4 : Measurable (fun g : SLR n => G (B2 g)) := a9.comp (J0 n).measurable
  change (∫⁻ g in A2 n, ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) / 2)) * G (B2 g) ∂(A0 n)) = _;rw [lintegral_const_mul _ a4];congr 1
  have b4 : (∫⁻ g in A2 n, G (B2 g) ∂(A0 n)) = ∫⁻ g in A2 n, G g ∂(A0 n) := by
   refine K4 a9 fun g γ => ?_
   simp only [G];congr 1
   let b7 : {w : Fin n -> ℤ // w ≠ 0} ≃ {w : Fin n -> ℤ // w ≠ 0} :=
    { toFun := fun w => ⟨(γ⁻¹).1 *ᵥ w.1, fun h0 => w.2 (by
        have h1 : γ.1 *ᵥ ((γ⁻¹).1 *ᵥ w.1) = w.1 := by
         rw [Matrix.mulVec_mulVec]
         have a5 : γ.1 * (γ⁻¹).1 = 1 := by rw [<- Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
         rw [a5, Matrix.one_mulVec]
        rw [h0, Matrix.mulVec_zero] at h1
        exact h1.symm)⟩
      invFun := fun w => ⟨γ.1 *ᵥ w.1, fun h0 => w.2 (by
        have h1 : (γ⁻¹).1 *ᵥ (γ.1 *ᵥ w.1) = w.1 := by
         rw [Matrix.mulVec_mulVec]
         have a5 : (γ⁻¹).1 * γ.1 = 1 := by rw [<- Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
         rw [a5, Matrix.one_mulVec]
        rw [h0, Matrix.mulVec_zero] at h1
        exact h1.symm)⟩
      left_inv := fun w => Subtype.ext (by
       simp only [Matrix.mulVec_mulVec]
       have a5 : γ.1 * (γ⁻¹).1 = 1 := by rw [<- Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
       rw [a5, Matrix.one_mulVec])
      right_inv := fun w => Subtype.ext (by
       simp only [Matrix.mulVec_mulVec]
       have a5 : (γ⁻¹).1 * γ.1 = 1 := by rw [<- Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
       rw [a5, Matrix.one_mulVec]) }
   rw [<- b7.tsum_eq]
   refine tsum_congr fun w => ?_
   congr 1;ext i;rw [Matrix.SpecialLinearGroup.coe_mul, <- Matrix.mulVec_mulVec];congr 1
   have c0 : (fun j : Fin n => ((b7 w).1 j : ℝ)) = (A1 γ⁻¹).1 *ᵥ (fun j : Fin n => (w.1 j : ℝ)) := by ext k;simp only [b7, Equiv.coe_fn_mk, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, H1]
   rw [c0, Matrix.mulVec_mulVec, <- Matrix.SpecialLinearGroup.coe_mul, <- map_mul, mul_inv_cancel, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  rw [b4];simp only [G];rw [lintegral_add_left measurable_const, lintegral_const, one_mul, Measure.restrict_apply_univ, I2 hm a2]
  have a3 : ∫⁻ x : Fin n -> ℝ, fR x = ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) := by
   have h := M8 n (a := Real.pi / 2) (by positivity)
   have b2 : Real.pi / (Real.pi / 2) = 2 := by field_simp [Real.pi_ne_zero]
   rw [b2] at h;simpa [fR, neg_mul] using h
  rw [a3]
 rw [c2, c4] at a8
 have b3 : 0 <= (riemannZeta (n : ℂ)).re := by
  rw [L9 b6]
  exact tsum_nonneg fun _ => by positivity
 have b0 := congr_arg ENNReal.toReal a8
 rw [ENNReal.toReal_add a6 (ENNReal.mul_ne_top (ENNReal.mul_ne_top a7 ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add a6 (ENNReal.mul_ne_top (ENNReal.mul_ne_top a7 ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top), ENNReal.toReal_mul, ENNReal.toReal_mul] at b0
 simp_rw [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) <= (2 : ℝ) ^ (-(n : ℝ) / 2)), ENNReal.toReal_ofReal (by positivity : (0 : ℝ) <= (2 : ℝ) ^ ((n : ℝ) / 2)), ENNReal.toReal_ofReal b3] at b0
 have c1 : (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) = 1 := by
  rw [<- Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have h0 : -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 := by ring
  rw [h0, Real.rpow_zero]
 have c6 : (2 : ℝ) ^ (-(n : ℝ) / 2) < 1 := by
  refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
  have c5 : (0 : ℝ) < (n : ℝ) := by positivity
  linarith
 have b5 : (1 - (2 : ℝ) ^ (-(n : ℝ) / 2)) * (A0 n (A2 n)).toReal = (1 - (2 : ℝ) ^ (-(n : ℝ) / 2)) * ((A0 (m + 1) (A2 (m + 1))).toReal * (riemannZeta (n : ℂ)).re) := by
  have c7 : (2 : ℝ) ^ (-(n : ℝ) / 2) * ((A0 (m + 1) (A2 (m + 1))).toReal * (riemannZeta (n : ℂ)).re * (2 : ℝ) ^ ((n : ℝ) / 2)) = (A0 (m + 1) (A2 (m + 1))).toReal * (riemannZeta (n : ℂ)).re := by
   calc
    _ = (A0 (m + 1) (A2 (m + 1))).toReal * (riemannZeta (n : ℂ)).re * ((2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2)) := by ring
    _ = _ := by rw [c1, mul_one]
  linarith
 exact mul_left_cancel₀ (by linarith) b5
theorem M9 : ∀ n : ℕ, 1 <= n -> (A0 n (A2 n)).toReal = ∏ j ∈ Finset.Icc 2 n, (riemannZeta (j : ℂ)).re
 | 0, h => by omega
 | 1, _ => by
   rw [K1, ENNReal.toReal_one];simp
 | m + 2, _ => by
   have hm : 1 <= m + 1 := by omega
   rw [P7 hm, M9 (m + 1) hm]
   have a1 : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by ext j;simp only [Finset.mem_Icc, Finset.mem_insert];omega
   have a0 : m + 2 ∉ Finset.Icc 2 (m + 1) := by simp only [Finset.mem_Icc];omega
   rw [a1, Finset.prod_insert a0];ring
end
section
open scoped BigOperators ENNReal Matrix Pointwise InnerProductSpace Topology
open MeasureTheory Filter
noncomputable def A4 (n : ℕ) : Measure (SLR n) := (A0 n (A2 n))⁻¹ • (A0 n).restrict (A2 n)
lemma U8 {n : ℕ} (hn : 1 <= n) :
  A4 n Set.univ = 1 := by
 have : NeZero n := ⟨by omega⟩
 have a0 : A0 n (A2 n) ≠ 0 := (E8 (n := n)).ne';have a1 : A0 n (A2 n) ≠ ⊤ := (C3 n hn).ne;simp only [A4, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ];exact ENNReal.inv_mul_cancel a0 a1
instance instIsProbabilityMeasureSlProb {n : ℕ} [NeZero n] :
  IsProbabilityMeasure (A4 n) :=
 ⟨U8 (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))⟩
lemma M6 (n : ℕ) :
  A4 n (A2 n)ᶜ = 0 := by
 rw [A4, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (B0 n).compl, Set.compl_inter_self, measure_empty, mul_zero]
lemma G9 (n : ℕ) :
  ∀ᵐ x ∂(A4 n), x ∈ A2 n := by
 rw [ae_iff];exact M6 n
noncomputable def E9 (n : ℕ) (g : SLR n) : SLR n := g * A1 (A9 n g).choose
lemma W6 (n : ℕ) (g : SLR n) : E9 n g ∈ A2 n := (A9 n g).choose_spec.1
lemma G0 {n : ℕ} {x : SLR n} (hx : x ∈ A2 n) :
  E9 n x = x := by
 have h1 : x * A1 (1 : SLZ n) ∈ A2 n := by simpa using hx
 have a0 : (A9 n x).choose = 1 := (A9 n x).unique (A9 n x).choose_spec.1 h1;simp [E9, a0]
lemma H2 (n : ℕ) (g : SLR n) (γ : SLZ n) :
  E9 n (g * A1 γ) = E9 n g := by
 have a1 : g * A1 (γ * (A9 n (g * A1 γ)).choose) ∈ A2 n := by rw [map_mul, <- mul_assoc];exact (A9 n (g * A1 γ)).choose_spec.1
 have a0 := (A9 n g).unique a1 (A9 n g).choose_spec.1;unfold E9;rw [mul_assoc, <- map_mul, a0]
lemma V1 (n : ℕ) (g x : SLR n) :
  E9 n (g * E9 n x) = E9 n (g * x) := by
 unfold E9;rw [<- mul_assoc];exact H2 n (g * x) _
lemma F2 (n : ℕ) : Measurable (E9 n) := by
 intro A hA
 have a1 : E9 n ⁻¹' A = ⋃ γ : SLZ n, (fun g : SLR n => g * A1 γ) ⁻¹' (A ∩ A2 n) := by
  ext g;simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff];constructor
  · intro hg;exact ⟨(A9 n g).choose, hg, W6 n g⟩
  · rintro ⟨γ, hA', hD'⟩
    have a0 : γ = (A9 n g).choose := (A9 n g).unique hD' (A9 n g).choose_spec.1;change g * A1 (A9 n g).choose ∈ A
    rwa [<- a0]
 rw [a1];exact MeasurableSet.iUnion fun γ => (hA.inter (B0 n)).preimage (continuous_mul_const _).measurable
noncomputable def J3 (n : ℕ) (g x : SLR n) : SLR n := E9 n (g * x)
lemma M7 (n : ℕ) (g : SLR n) : Measurable (J3 n g) := (F2 n).comp (continuous_const_mul g).measurable
lemma W7 (n : ℕ) (g h x : SLR n) :
  J3 n g (J3 n h x) = J3 n (g * h) x := by
 simp only [J3, V1, mul_assoc]
lemma W4 (n : ℕ) :
  J3 n 1 =ᵐ[A4 n] id := by
 filter_upwards [G9 n] with x hx
 simp [J3, G0 hx]
lemma C0 (n : ℕ) (g : SLR n) :
   MeasurePreserving (J3 n g) (A4 n) (A4 n) := by
 refine ⟨M7 n g, ?_⟩
 ext A hA;rw [Measure.map_apply (M7 n g) hA];simp only [A4, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply ((M7 n g) hA), Measure.restrict_apply hA];congr 1;let F : SLR n -> U0 := Set.indicator (E9 n ⁻¹' A) (fun _ => (1 : U0));have a4 : Measurable F := measurable_const.indicator (F2 n hA)
 have a5 : ∀ (x : SLR n) (γ : SLZ n), F (x * A1 γ) = F x := by
   intro x γ
   by_cases hx : E9 n x ∈ A <;> simp [F, H2, hx]
 have b0 : A0 n (J3 n g ⁻¹' A ∩ A2 n) = ∫⁻ x in A2 n, F (g * x) ∂(A0 n) := by
   have b1 : J3 n g ⁻¹' A ∩ A2 n = A2 n ∩ (fun x => g * x) ⁻¹' (E9 n ⁻¹' A) := by ext x; simp [J3, and_comm]
   rw [b1]
   have b3 : (fun x : SLR n => F (g * x)) = Set.indicator ((fun x => g * x) ⁻¹' (E9 n ⁻¹' A)) (fun _ => (1 : U0)) := by
     ext x; by_cases hx : E9 n (g * x) ∈ A <;> simp [F, hx]
   rw [b3, lintegral_indicator (((F2 n) hA).preimage (continuous_const_mul g).measurable), lintegral_const, one_mul, Measure.restrict_apply_univ, Measure.restrict_apply (((F2 n) hA).preimage (continuous_const_mul g).measurable), Set.inter_comm]
 have b2 : A0 n (A ∩ A2 n) = ∫⁻ x in A2 n, F x ∂(A0 n) := by
   have a6 : Set.EqOn F (Set.indicator A (fun _ => (1 : U0))) (A2 n) := by
     intro x hx
     by_cases hA' : x ∈ A <;> simp [F, G0 hx, hA']
   rw [setLIntegral_congr_fun (B0 n) a6, lintegral_indicator hA, lintegral_const, one_mul, Measure.restrict_apply_univ, Measure.restrict_apply hA]
 rw [b0, b2]
 let φ : SLR n ≃ᵐ SLR n :=
   { toFun := fun x => g * x
     invFun := fun y => g⁻¹ * y
     left_inv := fun x => by simp
     right_inv := fun y => by simp
     measurable_toFun := (continuous_const_mul g).measurable
     measurable_invFun := (continuous_const_mul g⁻¹).measurable }
 have b4 : MeasurePreserving φ (A0 n) (A0 n) := MeasureTheory.measurePreserving_mul_left (A0 n) g;let a0 : Set (SLR n) := (fun y : SLR n => g⁻¹ * y) ⁻¹' A2 n;have a1 : MeasurableSet a0 := (B0 n).preimage (continuous_const_mul g⁻¹).measurable
 have a2 : φ ⁻¹' a0 = A2 n := by ext x; simp [φ, a0]
 have a3 := b4.setLIntegral_comp_preimage_emb φ.measurableEmbedding F a0;rw [a2] at a3
 refine a3.trans (H5 a1 (B0 n) ?_ (A9 n) a4 a5)
 intro y;obtain ⟨a8, a7, a9⟩ := A9 n (g⁻¹ * y)
 refine ⟨a8, ?_, ?_⟩
 · simpa [a0, mul_assoc] using a7
 · intro γ hγ
   exact a9 γ (by simpa [a0, mul_assoc] using hγ)
noncomputable def A5 (n : ℕ) (g : SLR n) :
  Lp ℝ 2 (A4 n) →ₗᵢ[ℝ] Lp ℝ 2 (A4 n) where
 toFun := Lp.compMeasurePreserving (J3 n g⁻¹) (C0 n g⁻¹)
 map_add' := map_add _
 map_smul' c f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (c • f) (C0 n g⁻¹), Lp.coeFn_smul c (Lp.compMeasurePreserving (J3 n g⁻¹) (C0 n g⁻¹) f), (C0 n g⁻¹).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f), Lp.coeFn_compMeasurePreserving f (C0 n g⁻¹)] with x h1 h2 h3 h4
  simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at h1 h2 h3 h4 ⊢;rw [h1, h3, h2, h4]
 norm_map' f := Lp.norm_compMeasurePreserving f (C0 n g⁻¹)
lemma F7 (n : ℕ) (g : SLR n) (f : Lp ℝ 2 (A4 n)) :
  A5 n g f =ᵐ[A4 n] fun x => f (J3 n g⁻¹ x) :=
 Lp.coeFn_compMeasurePreserving f (C0 n g⁻¹)
lemma S1 (n : ℕ) (f : Lp ℝ 2 (A4 n)) :
  A5 n 1 f = f := by
 apply Lp.ext
 filter_upwards [F7 n 1 f, W4 n] with x h1 h2
 rw [h1, inv_one, h2];rfl
lemma E6 (n : ℕ) (g h : SLR n) (f : Lp ℝ 2 (A4 n)) :
  A5 n (g * h) f = A5 n g (A5 n h f) := by
 apply Lp.ext
 filter_upwards [F7 n (g * h) f, F7 n g (A5 n h f), (C0 n g⁻¹).quasiMeasurePreserving.ae_eq_comp (F7 n h f)]
  with x h1 h2 h3
 simp only [Function.comp_apply] at h3;rw [h1, h2, h3, W7, mul_inv_rev]
lemma V2 (n : ℕ) (g : SLR n) (f₁ f₂ : Lp ℝ 2 (A4 n)) :
  ⟪A5 n g f₁, A5 n g f₂⟫_ℝ = ⟪f₁, f₂⟫_ℝ :=
 (A5 n g).inner_map_map f₁ f₂
lemma H6 (n : ℕ) (g : SLR n) (f₁ f₂ : Lp ℝ 2 (A4 n)) :
  ⟪A5 n g f₁, f₂⟫_ℝ = ⟪f₁, A5 n g⁻¹ f₂⟫_ℝ := by
 have h := V2 n g⁻¹ (A5 n g f₁) f₂;rw [<- E6, inv_mul_cancel, S1] at h;exact h.symm
noncomputable def F8 (n : ℕ) [NeZero n] : Lp ℝ 2 (A4 n) := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
lemma J9 (n : ℕ) [NeZero n] :
  F8 n =ᵐ[A4 n] fun _ => (1 : ℝ) :=
 MemLp.coeFn_toLp (memLp_const (1 : ℝ))
lemma P8 (n : ℕ) [NeZero n] (g : SLR n) :
  A5 n g (F8 n) = F8 n := by
 apply Lp.ext
 filter_upwards [F7 n g (F8 n), (C0 n g⁻¹).quasiMeasurePreserving.ae_eq_comp (J9 n), J9 n] with x h1 h2 h3
 simp only [Function.comp_apply] at h2;rw [h1, h2, h3]
lemma F1 (n : ℕ) [NeZero n] (f : Lp ℝ 2 (A4 n)) :
  ⟪f, F8 n⟫_ℝ = ∫ x, f x ∂(A4 n) := by
 rw [L2.inner_def]
 refine integral_congr_ae ?_
 filter_upwards [J9 n] with x hx
 simp [hx]
lemma R1 (n : ℕ) [NeZero n] (g : SLR n) (f : Lp ℝ 2 (A4 n)) :
  ∫ x, A5 n g f x ∂(A4 n) = ∫ x, f x ∂(A4 n) := by
 rw [<- F1, <- F1, H6, P8]
theorem J6 {n : ℕ} [NeZero n] (f : Lp ℝ 2 (A4 n)) (hinv : ∀ g : SLR n, A5 n g f = f) (hint : ∫ x, f x ∂(A4 n) = 0) : f = 0 := by
 have a5 : AEStronglyMeasurable f (A4 n) := Lp.aestronglyMeasurable f;let a6 : SLR n -> ℝ := a5.mk f;have a8 : Measurable a6 := a5.stronglyMeasurable_mk.measurable;have a4 : f =ᵐ[A4 n] a6 := a5.ae_eq_mk;let a0 : SLR n -> ℝ := fun z => a6 (E9 n z);have a3 : Measurable a0 := a8.comp (F2 n)
 have b4 : ∀ g : SLR n, ∀ᵐ y ∂(A4 n), a0 (g * y) = a0 y := by
  intro g;have h1 := F7 n g⁻¹ f;rw [hinv g⁻¹, inv_inv] at h1
  filter_upwards [h1, a4, (C0 n g).quasiMeasurePreserving.ae_eq_comp a4, G9 n] with y hy1 hy2 hy3 hyD
  simp only [Function.comp_apply, J3] at hy1 hy3
  have b5 : a0 (g * y) = f y := by change a6 (E9 n (g * y)) = f y;rw [<- hy3, <- hy1]
  have b0 : a0 y = f y := by change a6 (E9 n y) = f y;rw [G0 hyD, <- hy2]
  rw [b5, b0]
 let E : Set (SLR n × SLR n) := {p | a0 (p.1 * p.2) ≠ a0 p.2}
 have a2 : MeasurableSet E := by have h1 : Measurable (fun p : SLR n × SLR n => a0 (p.1 * p.2)) := a3.comp continuous_mul.measurable;have h2 : Measurable (fun p : SLR n × SLR n => a0 p.2) := a3.comp measurable_snd;exact (measurableSet_eq_fun h1 h2).compl
 have b8 : (∫⁻ y : SLR n, (∫⁻ g : SLR n, Set.indicator E (fun _ => (1 : U0)) (g, y) ∂(A0 n)) ∂(A4 n)) = 0 := by
  rw [<- lintegral_lintegral_swap (f := fun g y => Set.indicator E (fun _ => (1 : U0)) (g, y)) (measurable_const.indicator a2).aemeasurable]
  refine lintegral_eq_zero_iff (Measurable.lintegral_prod_right' (measurable_const.indicator a2)) |>.mpr ?_
  refine Filter.Eventually.of_forall fun g => ?_
  refine lintegral_eq_zero_iff ((measurable_const.indicator a2).comp (measurable_const.prodMk measurable_id)) |>.mpr ?_
  filter_upwards [b4 g] with y hy
  simp [E, hy]
 have b6 : ∀ᵐ y ∂(A4 n), (∫⁻ g : SLR n, Set.indicator E (fun _ => (1 : U0)) (g, y) ∂(A0 n)) = 0 := (lintegral_eq_zero_iff (Measurable.lintegral_prod_left' (measurable_const.indicator a2))).mp b8
 have b9 : A4 n ≠ 0 := by
  intro h0;have h1 : A4 n Set.univ = 1 := measure_univ;rw [h0] at h1
  simp at h1
 obtain ⟨a1, b7⟩ := (ae_iff.mp b6 |> fun h => by
  by_contra hall
  push Not at hall
  have b1 : {y : SLR n | (∫⁻ g : SLR n, Set.indicator E (fun _ => (1 : U0)) (g, y) ∂(A0 n)) ≠ 0} = Set.univ := by ext y; simp [hall y]
  rw [b1, measure_univ] at h
  exact one_ne_zero h : ∃ a1 : SLR n, (∫⁻ g : SLR n, Set.indicator E (fun _ => (1 : U0)) (g, a1) ∂(A0 n)) = 0)
 have b2 : ∀ᵐ g ∂(A0 n), a0 (g * a1) = a0 a1 := by
  have h0 := (lintegral_eq_zero_iff ((measurable_const.indicator a2).comp (measurable_id.prodMk measurable_const))).mp b7
  filter_upwards [h0] with g hg
  by_contra hne
  have c0 : (g, a1) ∈ E := hne;simp [Set.indicator_of_mem c0] at hg
 have a9 : ∀ᵐ z ∂(A0 n), a0 z = a0 a1 := by
  have b3 : MeasurePreserving (fun z : SLR n => z * a1⁻¹) (A0 n) (A0 n) := ⟨(continuous_mul_const a1⁻¹).measurable, D0 a1⁻¹⟩;have h1 := b3.quasiMeasurePreserving.ae_eq_comp b2
  filter_upwards [h1] with z hz
  simpa [Function.comp_apply, mul_assoc] using hz
 have a7 : ∀ᵐ z ∂(A4 n), f z = a0 a1 := by
  have c1 : A4 n ≪ A0 n := by intro s hs;simp only [A4, Measure.smul_apply, smul_eq_mul];have h0 : ((A0 n).restrict (A2 n)) s = 0 := nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hs.le);rw [h0, mul_zero]
  have h1 : ∀ᵐ z ∂(A4 n), a0 z = a0 a1 := c1 a9
  filter_upwards [h1, a4, G9 n] with z hz1 hz2 hzD
  rw [hz2, <- G0 hzD];exact hz1
 have c2 : a0 a1 = 0 := by
  have h1 : ∫ x, f x ∂(A4 n) = a0 a1 := by rw [integral_congr_ae a7, integral_const, probReal_univ, one_smul]
  linarith
 apply Lp.ext
 filter_upwards [a7, Lp.coeFn_zero ℝ 2 (A4 n)] with z hz1 hz2
 rw [hz1, c2, hz2];rfl
lemma F5 {n : ℕ} {K : Set (SLR n)} (hK : IsCompact K) :
   ∃ N : ℕ, ∀ x : SLR n, ({γ : SLZ n | x * A1 γ ∈ K}).Finite /\ ({γ : SLZ n | x * A1 γ ∈ K}).ncard <= N := by
 let C : Set (SLR n) := (fun p : SLR n × SLR n => p.1⁻¹ * p.2) '' (K ×ˢ K)
 have a3 : IsCompact C := (hK.prod hK).image (continuous_inv.comp continuous_fst |>.mul continuous_snd)
 have a1 : (A1 ⁻¹' C : Set (SLZ n)).Finite := by
   have b0 : C ⊆ ⋃ x ∈ C, (fun y : SLR n => x⁻¹ * y) ⁻¹' D8 n := by
    intro x hx
    refine Set.mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    simpa using K3 n
   have a9 : ∀ x ∈ C, IsOpen ((fun y : SLR n => x⁻¹ * y) ⁻¹' D8 n) := fun x _ => (J1 n).preimage (continuous_const_mul x⁻¹);obtain ⟨F, _, a6, a7⟩ := a3.elim_finite_subcover_image a9 b0
   have b1 : (A1 ⁻¹' C : Set (SLZ n)) ⊆
     ⋃ x ∈ F, {γ : SLZ n | x⁻¹ * A1 γ ∈ D8 n} := by
    intro γ hγ;have a4 := a7 hγ;simp only [Set.mem_iUnion, Set.mem_preimage] at a4 ⊢;exact a4
   refine (a6.biUnion fun x _ => ?_).subset b1
   refine Set.Subsingleton.finite ?_
   intro γ₁ h1 γ₂ h2;have b5 : x⁻¹ * A1 γ₁ ∈ D8 n := h1;have b6 : x⁻¹ * A1 γ₂ ∈ D8 n := h2
   have b2 : (x⁻¹ * A1 γ₁) * A1 (γ₁⁻¹ * γ₂) = x⁻¹ * A1 γ₂ := by rw [map_mul, map_inv, <- mul_assoc, mul_assoc x⁻¹, mul_inv_cancel, mul_one]
   have b7 : γ₁⁻¹ * γ₂ = 1 := I1 b5 b6 b2
   have := congrArg (γ₁ * ·) b7
   exact (by simpa [<- mul_assoc] using this : γ₂ = γ₁).symm
 refine ⟨(A1 ⁻¹' C : Set (SLZ n)).ncard, fun x => ?_⟩
 by_cases hex : ∃ a0 : SLZ n, x * A1 a0 ∈ K
 · obtain ⟨a0, a8⟩ := hex
   have a5 : Set.InjOn (fun γ : SLZ n => a0⁻¹ * γ) {γ : SLZ n | x * A1 γ ∈ K} := fun _ _ _ _ h => mul_left_cancel h
   have a2 : Set.MapsTo (fun γ : SLZ n => a0⁻¹ * γ)
     {γ : SLZ n | x * A1 γ ∈ K} (A1 ⁻¹' C) := by
    intro γ hγ
    refine ⟨(x * A1 a0, x * A1 γ), ⟨a8, hγ⟩, ?_⟩
    simp only [map_mul, map_inv, mul_inv_rev, mul_assoc];group
   have b3 : ({γ : SLZ n | x * A1 γ ∈ K}).Finite := Set.Finite.of_finite_image (a1.subset a2.image_subset) a5
   refine ⟨b3, ?_⟩
   have b8 := Set.ncard_le_ncard a2.image_subset a1
   rwa [a5.ncard_image] at b8
 · have b4 : {γ : SLZ n | x * A1 γ ∈ K} = ∅ := by
    ext γ;change x * A1 γ ∈ K ↔ False;exact ⟨fun h => hex ⟨γ, h⟩, False.elim⟩
   rw [b4]
   exact ⟨Set.finite_empty, by simp⟩
noncomputable def B9 {n : ℕ} (φ : SLR n -> ℝ) (x : SLR n) : ℝ := ∑' γ : SLZ n, φ (x * A1 γ)
lemma V3 {n : ℕ} (φ : SLR n -> ℝ) (x : SLR n) (δ : SLZ n) :
  B9 φ (x * A1 δ) = B9 φ x := by
 unfold B9
 have a0 : ∀ γ : SLZ n, φ (x * A1 δ * A1 γ) = φ (x * A1 (δ * γ)) := fun γ => by
  rw [map_mul, mul_assoc]
 simp_rw [a0];exact (Equiv.mulLeft δ).tsum_eq (fun γ => φ (x * A1 γ))
lemma S2 {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  {φ : G -> ℝ} (hφ_cont : Continuous φ) {K : Set G} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
  ∀ᶠ g : G in 𝓝 1, ∀ y ∈ K, |φ (g⁻¹ * y) - φ y| <= δ := by
 have b1 : ∀ y : G, ∃ (Ug : Set G) (Uy : Set G), IsOpen Ug /\ (1 : G) ∈ Ug /\ IsOpen Uy /\ y ∈ Uy ∧
   ∀ g ∈ Ug, ∀ z ∈ Uy, |φ (g⁻¹ * z) - φ z| < δ := by
  intro y
  have a6 : Continuous (fun p : G × G => |φ (p.1⁻¹ * p.2) - φ p.2|) := ((hφ_cont.comp ((continuous_inv.comp continuous_fst).mul continuous_snd)).sub (hφ_cont.comp continuous_snd)).abs
  have h0 : |φ ((1 : G)⁻¹ * y) - φ y| < δ := by simpa using hδ
  have a7 : IsOpen {p : G × G | |φ (p.1⁻¹ * p.2) - φ p.2| < δ} := isOpen_lt a6 continuous_const
  have a2 : {p : G × G | |φ (p.1⁻¹ * p.2) - φ p.2| < δ} ∈ 𝓝 ((1 : G), y) := a7.mem_nhds h0
  rw [mem_nhds_prod_iff'] at a2;obtain ⟨Ug, Uy, a0, a4, a1, a5, b3⟩ := a2;exact ⟨Ug, Uy, a0, a4, a1, a5, fun g hg z hz => b3 (Set.mk_mem_prod hg hz)⟩
 choose Ug Uy a0 a4 a1 a5 hbd using b1
 obtain ⟨F, _, a3, b0⟩ := hK.elim_finite_subcover_image (c := Uy) (fun y _ => a1 y) (fun y hy => Set.mem_iUnion₂.mpr ⟨y, hy, a5 y⟩);let W : Set G := ⋂ y ∈ a3.toFinset, Ug y;have a8 : IsOpen W := isOpen_biInter_finset fun y _ => a0 y;have b5 : (1 : G) ∈ W := Set.mem_iInter₂.mpr fun y _ => a4 y
 filter_upwards [a8.mem_nhds b5] with g hg z hz
 have a9 := b0 hz;simp only [Set.mem_iUnion] at a9;obtain ⟨y, b6, b4⟩ := a9;have b2 : g ∈ Ug y := Set.mem_iInter₂.mp hg y (a3.mem_toFinset.mpr b6);exact (hbd y g b2 z b4).le
lemma O1 {n : ℕ} {φ : SLR n -> ℝ} (hφ_cont : Continuous φ) (hφ_cpt : HasCompactSupport φ) :
  Continuous (B9 φ) ∧
  (∃ M : ℝ, ∀ x : SLR n, |B9 φ x| <= M) ∧
  (∀ ε : ℝ, 0 < ε -> ∀ᶠ g : SLR n in 𝓝 1,
    ∀ x : SLR n, |B9 φ (g⁻¹ * x) - B9 φ x| <= ε) := by
 let K : Set (SLR n) := tsupport φ;have hK : IsCompact K := hφ_cpt
 have b8 : Continuous (B9 φ) := by
  rw [continuous_iff_continuousAt];intro x₀;obtain ⟨U, b5, b0⟩ := exists_compact_mem_nhds x₀;let C : Set (SLR n) := (fun p : SLR n × SLR n => p.1⁻¹ * p.2) '' (U ×ˢ K)
  have b2 : IsCompact C := (b5.prod hK).image (continuous_inv.comp continuous_fst |>.mul continuous_snd)
  obtain ⟨_, b6⟩ := F5 b2
  have b3 : ({γ : SLZ n | A1 γ ∈ C}).Finite := by simpa using (b6 1).1
  let F : Finset (SLZ n) := b3.toFinset
  have b4 : B9 φ =ᶠ[𝓝 x₀] fun x => ∑ γ ∈ F, φ (x * A1 γ) := by
    filter_upwards [b0] with x hx
    unfold B9;rw [tsum_eq_sum];intro γ a2
    by_contra hne
    apply a2;rw [Set.Finite.mem_toFinset];have a6 : x * A1 γ ∈ K := subset_tsupport φ hne
    exact ⟨(x, x * A1 γ), ⟨hx, a6⟩, by simp⟩
  have a8 : Continuous (fun x : SLR n => ∑ γ ∈ F, φ (x * A1 γ)) := continuous_finsetSum F fun γ _ => hφ_cont.comp (continuous_mul_const _);exact a8.continuousAt.congr b4.symm
 obtain ⟨N, hN⟩ := F5 hK
 obtain ⟨a1, a9⟩ : ∃ a1 : ℝ, 0 <= a1 /\ ∀ y : SLR n, |φ y| <= a1 := by
  by_cases hne : K.Nonempty
  · obtain ⟨c6, _, c2⟩ := hK.exists_isMaxOn hne hφ_cont.abs.continuousOn
    refine ⟨|φ c6|, abs_nonneg _, fun y => ?_⟩
    by_cases hy : y ∈ K
    · exact c2 hy
    · have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy;rw [h0, abs_zero];exact abs_nonneg _
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, le_rfl, fun y => ?_⟩
    have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport (by simp [K, hne])
    simp [h0]
 have c3 : ∀ x : SLR n, |B9 φ x| <= (N : ℝ) * a1 := by
  intro x;obtain ⟨a0, a7⟩ := hN x;let F : Finset (SLZ n) := a0.toFinset
  have c4 : B9 φ x = ∑ γ ∈ F, φ (x * A1 γ) := by
    unfold B9;rw [tsum_eq_sum];intro γ a2
    by_contra hne
    exact a2 (a0.mem_toFinset.mpr (subset_tsupport φ hne))
  rw [c4]
  calc
    |∑ γ ∈ F, φ (x * A1 γ)|
       <= ∑ γ ∈ F, |φ (x * A1 γ)| := Finset.abs_sum_le_sum_abs _ _
    _ <= ∑ _γ ∈ F, a1 := Finset.sum_le_sum fun γ _ => a9.2 _
    _ = (F.card : ℝ) * a1 := by simp
    _ <= (N : ℝ) * a1 := by
       refine mul_le_mul_of_nonneg_right ?_ a9.1
       have a3 : F.card <= N := by simpa [F, Set.ncard_eq_toFinset_card _ a0] using a7
       exact_mod_cast a3
 have b9 : ∀ ε : ℝ, 0 < ε -> ∀ᶠ g : SLR n in 𝓝 1,
    ∀ x : SLR n, |B9 φ (g⁻¹ * x) - B9 φ x| <= ε := by
  intro ε hε;obtain ⟨V, b7, b1⟩ := exists_compact_mem_nhds (1 : SLR n);let K' : Set (SLR n) := K ∪ (fun p : SLR n × SLR n => p.1 * p.2) '' (V ×ˢ K);have a4 : IsCompact K' := hK.union ((b7.prod hK).image (continuous_fst.mul continuous_snd));obtain ⟨N', c7⟩ := F5 a4;let δ : ℝ := ε / ((N' : ℝ) + 1)
  have a5 : 0 < δ := by positivity
  have hW : ∀ᶠ g : SLR n in 𝓝 1, ∀ y ∈ K', |φ (g⁻¹ * y) - φ y| <= δ := S2 hφ_cont a4 a5
  filter_upwards [b1, hW] with g hgV hgW x
  obtain ⟨a0, a7⟩ := c7 x;let F : Finset (SLZ n) := a0.toFinset
  have c0 : B9 φ (g⁻¹ * x) = ∑ γ ∈ F, φ (g⁻¹ * (x * A1 γ)) := by
    unfold B9;have c5 : ∀ γ : SLZ n, g⁻¹ * x * A1 γ = g⁻¹ * (x * A1 γ) := fun γ => mul_assoc _ _ _;simp_rw [c5];rw [tsum_eq_sum];intro γ a2
    by_contra hne
    apply a2;rw [a0.mem_toFinset];have a6 : g⁻¹ * (x * A1 γ) ∈ K := subset_tsupport φ hne
    exact Or.inr ⟨(g, g⁻¹ * (x * A1 γ)), ⟨hgV, a6⟩, by simp⟩
  have c1 : B9 φ x = ∑ γ ∈ F, φ (x * A1 γ) := by
    unfold B9;rw [tsum_eq_sum];intro γ a2
    by_contra hne
    apply a2;rw [a0.mem_toFinset];exact Or.inl (subset_tsupport φ hne)
  rw [c0, c1, <- Finset.sum_sub_distrib]
  calc
    |∑ γ ∈ F, (φ (g⁻¹ * (x * A1 γ)) - φ (x * A1 γ))|
       <= ∑ γ ∈ F, |φ (g⁻¹ * (x * A1 γ)) - φ (x * A1 γ)| := Finset.abs_sum_le_sum_abs _ _
    _ <= ∑ _γ ∈ F, δ := Finset.sum_le_sum fun γ hγ => hgW _ (a0.mem_toFinset.mp hγ)
    _ = (F.card : ℝ) * δ := by simp
    _ <= (N' : ℝ) * δ := by
       refine mul_le_mul_of_nonneg_right ?_ a5.le
       have a3 : F.card <= N' := by simpa [F, Set.ncard_eq_toFinset_card _ a0] using a7
       exact_mod_cast a3
    _ <= ((N' : ℝ) + 1) * δ := by nlinarith
    _ = ε := by
       simp only [δ]
       field_simp [show (N' : ℝ) + 1 ≠ 0 by positivity]
 exact ⟨b8, ⟨(N : ℝ) * a1, c3⟩, b9⟩
lemma C5 {n : ℕ} [NeZero n] {φ : SLR n -> ℝ} (hφ_cont : Continuous φ) (hφ_cpt : HasCompactSupport φ) :
  MemLp (B9 φ) 2 (A4 n) := by
 obtain ⟨a0, ⟨M, a1⟩, _⟩ := O1 hφ_cont hφ_cpt
 exact MemLp.of_bound a0.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => by
  simpa [Real.norm_eq_abs] using a1 x)
lemma M3 {n : ℕ} [NeZero n] (h : Lp ℝ 2 (A4 n)) {φ : SLR n -> ℝ} (hφ_cont : Continuous φ) (hφ_cpt : HasCompactSupport φ) :
  let a3 : SLR n -> ℝ := (Lp.aestronglyMeasurable h).mk h;let a0 : SLR n -> ℝ := fun x => a3 (E9 n x)
  Integrable (fun x : SLR n => a0 x * φ x) (A0 n) ∧
  ∫ x : SLR n, a0 x * φ x ∂(A0 n) = (A0 n (A2 n)).toReal * ⟪h, (C5 hφ_cont hφ_cpt).toLp (B9 φ)⟫_ℝ := by
 intro a3 a0;have e2 : 1 <= n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n);have b0 : 0 < A0 n (A2 n) := E8;have a6 : A0 n (A2 n) < ⊤ := C3 n e2;have b2 : Measurable a3 := (Lp.aestronglyMeasurable h).stronglyMeasurable_mk.measurable
 have a7 : h =ᵐ[A4 n] a3 := (Lp.aestronglyMeasurable h).ae_eq_mk;have a1 : Measurable a0 := b2.comp (F2 n);have hK : IsCompact (tsupport φ) := hφ_cpt;obtain ⟨N, hN⟩ := F5 hK
 obtain ⟨a5, d1⟩ : ∃ a5 : ℝ, 0 <= a5 /\ ∀ y : SLR n, |φ y| <= a5 := by
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨e0, _, d2⟩ := hK.exists_isMaxOn hne hφ_cont.abs.continuousOn
    refine ⟨|φ e0|, abs_nonneg _, fun y => ?_⟩
    by_cases hy : y ∈ tsupport φ
    · exact d2 hy
    · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]; exact abs_nonneg _
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, le_rfl, fun y => ?_⟩
    have d5 : y ∉ tsupport φ := by rw [hne]; exact Set.notMem_empty y
    rw [image_eq_zero_of_notMem_tsupport d5, abs_zero]
 have a4 : (∫⁻ x : SLR n, ENNReal.ofReal |a0 x * φ x| ∂(A0 n)) < ⊤ := by
  have c1 : Measurable (fun x : SLR n => ENNReal.ofReal |a0 x * φ x|) := Measurable.ennreal_ofReal ((a1.mul hφ_cont.measurable).abs)
  rw [D4 c1]
  have e3 : ∀ x : SLR n, (∑' γ : SLZ n, ENNReal.ofReal |a0 (x * A1 γ) * φ (x * A1 γ)|) <= ENNReal.ofReal ((N : ℝ) * a5) * ENNReal.ofReal |a0 x| := by
    intro x;obtain ⟨c0, d3⟩ := hN x;let F : Finset (SLZ n) := c0.toFinset
    have d6 : (∑' γ : SLZ n, ENNReal.ofReal |a0 (x * A1 γ) * φ (x * A1 γ)|) = ∑ γ ∈ F, ENNReal.ofReal |a0 x * φ (x * A1 γ)| := by
      rw [tsum_eq_sum]
      · refine Finset.sum_congr rfl fun γ _ => ?_
        simp only [a0, H2]
      · intro γ e1;have h0 : φ (x * A1 γ) = 0 := image_eq_zero_of_notMem_tsupport fun hmem => e1 (c0.mem_toFinset.mpr hmem);simp [h0]
    rw [d6]
    calc
      ∑ γ ∈ F, ENNReal.ofReal |a0 x * φ (x * A1 γ)|
         <= ∑ _γ ∈ F, ENNReal.ofReal a5 * ENNReal.ofReal |a0 x| := by
          refine Finset.sum_le_sum fun γ _ => ?_
          rw [abs_mul, mul_comm |a0 x|, ENNReal.ofReal_mul (abs_nonneg _)]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (d1.2 _)) zero_le
      _ = (F.card : U0) * (ENNReal.ofReal a5 * ENNReal.ofReal |a0 x|) := by simp
      _ <= ENNReal.ofReal ((N : ℝ) * a5) * ENNReal.ofReal |a0 x| := by
          rw [<- mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          have c5 : F.card <= N := by simpa [F, Set.ncard_eq_toFinset_card _ c0] using d3
          exact_mod_cast c5
  have d4 := setLIntegral_mono' (μ := A0 n) (B0 n) fun x _ => e3 x;rw [lintegral_const_mul _ (Measurable.ennreal_ofReal a1.abs)] at d4
  refine lt_of_le_of_lt d4 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  have c6 : Integrable h (A4 n) := (Lp.memLp h).integrable one_le_two;have b3 : Integrable a3 (A4 n) := c6.congr a7
  have d7 : ∫⁻ x : SLR n, ENNReal.ofReal |a3 x| ∂(A4 n) < ⊤ := by have h := b3.2;simpa [HasFiniteIntegral, Real.enorm_eq_ofReal_abs] using h
  have a8 : (∫⁻ x in A2 n, ENNReal.ofReal |a0 x| ∂(A0 n)) = A0 n (A2 n) * ∫⁻ x : SLR n, ENNReal.ofReal |a3 x| ∂(A4 n) := by
    simp only [A4, lintegral_smul_measure, smul_eq_mul, <- mul_assoc, ENNReal.mul_inv_cancel b0.ne' a6.ne, one_mul]
    refine setLIntegral_congr_fun (B0 n) fun x hx => ?_
    simp [a0, G0 hx]
  rw [a8];exact ENNReal.mul_lt_top a6 d7
 have a2 : Integrable (fun x : SLR n => a0 x * φ x) (A0 n) := by
  refine ⟨(a1.mul hφ_cont.measurable).aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral, Real.enorm_eq_ofReal_abs] using a4
 refine ⟨a2, ?_⟩
 have d8 : (∫⁻ x : SLR n, ENNReal.ofReal (a0 x * φ x) ∂(A0 n)) < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (le_abs_self _)) a4
 have d9 : (∫⁻ x : SLR n, ENNReal.ofReal (-(a0 x * φ x)) ∂(A0 n)) < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (neg_le_abs _)) a4
 have b4 : (A0 n (A2 n)).toReal * ⟪h, (C5 hφ_cont hφ_cpt).toLp (B9 φ)⟫_ℝ = ∫ x in A2 n, a0 x * B9 φ x ∂(A0 n) := by
  rw [L2.inner_def]
  have c7 : (fun x : SLR n => ⟪h x, ((C5 hφ_cont hφ_cpt).toLp (B9 φ)) x⟫_ℝ) =ᵐ[A4 n] fun x => a0 x * B9 φ x := by
    filter_upwards [a7, MemLp.coeFn_toLp (C5 hφ_cont hφ_cpt), G9 n] with x hx1 hx2 hxD
    simp only [RCLike.inner_apply, conj_trivial, hx1, hx2, a0, G0 hxD, mul_comm]
  rw [integral_congr_ae c7];simp only [A4, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, <- mul_assoc];have a9 : (A0 n (A2 n)).toReal ≠ 0 := (ENNReal.toReal_pos b0.ne' a6.ne).ne';rw [mul_inv_cancel₀ a9, one_mul]
 rw [b4];let S : SLZ n -> Set (SLR n) := fun γ => (fun g : SLR n => g * A1 γ) ⁻¹' A2 n;have b1 : ∀ γ : SLZ n, MeasurableSet (S γ) := fun γ => (B0 n).preimage (continuous_mul_const _).measurable
 have c2 : Pairwise (Function.onFun Disjoint S) := by intro γ₁ γ₂ hne;change Disjoint (S γ₁) (S γ₂);rw [Set.disjoint_left];intro g h1 h2;exact hne ((A9 n g).unique h1 h2)
 have c3 : (⋃ γ : SLZ n, S γ) = Set.univ := by ext g; simp only [Set.mem_iUnion, Set.mem_univ, iff_true];exact (A9 n g).exists
 have c8 : ∫ x : SLR n, a0 x * φ x ∂(A0 n) = ∑' γ : SLZ n, ∫ x in S γ, a0 x * φ x ∂(A0 n) := by rw [<- setIntegral_univ, <- c3, integral_iUnion b1 c2 a2.integrableOn]
 have c9 : ∀ γ : SLZ n, (∫ x in S γ, a0 x * φ x ∂(A0 n)) = ∫ y in A2 n, a0 y * φ (y * A1 γ⁻¹) ∂(A0 n) := by
  intro γ
  let ψ : SLR n ≃ᵐ SLR n :=
    { toFun := fun g => g * A1 γ
      invFun := fun y => y * A1 γ⁻¹
      left_inv := fun g => by simp [mul_assoc]
      right_inv := fun y => by simp [mul_assoc]
      measurable_toFun := (continuous_mul_const _).measurable
      measurable_invFun := (continuous_mul_const _).measurable }
  have d0 : MeasurePreserving ψ (A0 n) (A0 n) := ⟨ψ.measurable, D0 (A1 γ)⟩;have h := d0.setIntegral_preimage_emb ψ.measurableEmbedding (fun y => a0 y * φ (y * A1 γ⁻¹)) (A2 n)
  have a8 : ∀ x : SLR n, a0 (ψ x) * φ (ψ x * A1 γ⁻¹) = a0 x * φ x := fun x => by
    simp only [ψ, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, a0, H2, mul_assoc, <- map_mul, mul_inv_cancel, map_one, mul_one]
  simp_rw [a8] at h;exact h
 rw [c8];simp_rw [c9]
 have b7 : Summable (fun γ : SLZ n => ∫ y in A2 n, ‖a0 y * φ (y * A1 γ⁻¹)‖ ∂(A0 n)) := by
  have c4 : (∑' γ : SLZ n, ∫⁻ y in A2 n, ENNReal.ofReal |a0 y * φ (y * A1 γ⁻¹)| ∂(A0 n)) < ⊤ := by
    rw [<- lintegral_tsum (f := fun (γ : SLZ n) (y : SLR n) => ENNReal.ofReal |a0 y * φ (y * A1 γ⁻¹)|) fun γ => (Measurable.ennreal_ofReal ((a1.mul (hφ_cont.measurable.comp (continuous_mul_const _).measurable)).abs)).aemeasurable]
    have e4 : (∫⁻ y in A2 n, (∑' γ : SLZ n, ENNReal.ofReal |a0 y * φ (y * A1 γ⁻¹)|) ∂(A0 n)) = ∫⁻ x : SLR n, ENNReal.ofReal |a0 x * φ x| ∂(A0 n) := by
      have b5 : Measurable (fun x : SLR n => ENNReal.ofReal |a0 x * φ x|) := Measurable.ennreal_ofReal ((a1.mul hφ_cont.measurable).abs)
      rw [D4 b5]
      refine setLIntegral_congr_fun (B0 n) fun y _ => ?_
      have h1 : ∀ γ : SLZ n, a0 (y * A1 γ) = a0 y := fun γ => by
        simp [a0, H2]
      simp_rw [h1]
      exact (Equiv.inv (SLZ n)).tsum_eq (fun γ => ENNReal.ofReal |a0 y * φ (y * A1 γ)|)
    rwa [e4]
  have b8 : ∀ γ : SLZ n, (∫ y in A2 n, ‖a0 y * φ (y * A1 γ⁻¹)‖ ∂(A0 n)) = (∫⁻ y in A2 n, ENNReal.ofReal |a0 y * φ (y * A1 γ⁻¹)| ∂(A0 n)).toReal := by
    intro γ
    have b9 : AEStronglyMeasurable (fun y : SLR n => |a0 y * φ (y * A1 γ⁻¹)|) ((A0 n).restrict (A2 n)) := ((a1.mul (hφ_cont.measurable.comp (continuous_mul_const _).measurable)).abs).aestronglyMeasurable
    simpa [Real.norm_eq_abs] using
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _) b9
  simp_rw [b8];exact ENNReal.summable_toReal c4.ne
 have b6 : ∀ γ : SLZ n, Integrable (fun y : SLR n => a0 y * φ (y * A1 γ⁻¹)) ((A0 n).restrict (A2 n)) := by
  intro γ
  let ψ : SLR n ≃ᵐ SLR n :=
    { toFun := fun g => g * A1 γ
      invFun := fun y => y * A1 γ⁻¹
      left_inv := fun g => by simp [mul_assoc]
      right_inv := fun y => by simp [mul_assoc]
      measurable_toFun := (continuous_mul_const _).measurable
      measurable_invFun := (continuous_mul_const _).measurable }
  have d0 : MeasurePreserving ψ (A0 n) (A0 n) := ⟨ψ.measurable, D0 (A1 γ)⟩;have h1 : IntegrableOn (fun x : SLR n => a0 x * φ x) (S γ) (A0 n) := a2.integrableOn;have h2 := (d0.integrableOn_comp_preimage ψ.measurableEmbedding (f := fun y => a0 y * φ (y * A1 γ⁻¹)) (s := A2 n)).mp
  refine h2 ?_
  refine h1.congr_fun (fun x _ => ?_) (b1 γ)
  simp only [Function.comp_apply, ψ, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, a0, H2, mul_assoc, <- map_mul, mul_inv_cancel, map_one, mul_one]
 rw [<- integral_tsum_of_summable_integral_norm b6 b7 |>.symm]
 refine setIntegral_congr_fun (B0 n) fun y _ => ?_
 rw [tsum_mul_left];congr 1;exact (Equiv.inv (SLZ n)).tsum_eq (fun γ => φ (y * A1 γ))
lemma S6 {n : ℕ} [NeZero n] : (Submodule.span ℝ {f : Lp ℝ 2 (A4 n) |
   ∃ (φ : SLR n -> ℝ) (h1 : Continuous φ) (h2 : HasCompactSupport φ), f = (C5 h1 h2).toLp (B9 φ)}).topologicalClosure = ⊤ := by
 rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff];intro h hh;have d4 : 1 <= n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n);have f5 : 0 < (A0 n (A2 n)).toReal := ENNReal.toReal_pos (E8 (n := n)).ne' (C3 n d4).ne
 have e6 : ∀ (φ : SLR n -> ℝ) (h1 : Continuous φ) (h2 : HasCompactSupport φ), ⟪h, (C5 h1 h2).toLp (B9 φ)⟫_ℝ = 0 := by
  intro φ h1 h2
  have c3 : (C5 h1 h2).toLp (B9 φ) ∈ Submodule.span ℝ {f : Lp ℝ 2 (A4 n) |
      ∃ (φ : SLR n -> ℝ) (h1 : Continuous φ) (h2 : HasCompactSupport φ), f = (C5 h1 h2).toLp (B9 φ)} :=
   Submodule.subset_span ⟨φ, h1, h2, rfl⟩
  rw [real_inner_comm];exact hh _ c3
 let b2 : SLR n -> ℝ := (Lp.aestronglyMeasurable h).mk h;let a0 : SLR n -> ℝ := fun x => b2 (E9 n x);have b7 : Measurable b2 := (Lp.aestronglyMeasurable h).stronglyMeasurable_mk.measurable;have b3 : h =ᵐ[A4 n] b2 := (Lp.aestronglyMeasurable h).ae_eq_mk;have a1 : Measurable a0 := b7.comp (F2 n)
 have b9 : ∀ (φ : SLR n -> ℝ), Continuous φ -> HasCompactSupport φ -> ∫ x : SLR n, a0 x * φ x ∂(A0 n) = 0 := by intro φ h1 h2;have a8 := (M3 h h1 h2).2;rw [e6 φ h1 h2, mul_zero] at a8;exact a8
 have a6 : ∀ K : Set (SLR n), IsCompact K -> MemLp (Set.indicator K a0) 2 (A0 n) := by
  intro K hK
  refine ⟨(a1.indicator hK.measurableSet).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
  obtain ⟨N, hN⟩ := F5 hK;have c4 : Measurable (fun x : SLR n => (‖Set.indicator K a0 x‖ₑ) ^ (2 : ℝ)) := ((a1.indicator hK.measurableSet).enorm).pow_const (2 : ℝ);rw [D4 c4]
  have f7 : ∀ x : SLR n, (∑' γ : SLZ n, (‖Set.indicator K a0 (x * A1 γ)‖ₑ) ^ (2 : ℝ)) <= (N : U0) * (‖a0 x‖ₑ) ^ (2 : ℝ) := by
   intro x;obtain ⟨b8, e8⟩ := hN x;let F : Finset (SLZ n) := b8.toFinset
   have f1 : (∑' γ : SLZ n, (‖Set.indicator K a0 (x * A1 γ)‖ₑ) ^ (2 : ℝ)) = ∑ γ ∈ F, (‖a0 x‖ₑ) ^ (2 : ℝ) := by
    rw [tsum_eq_sum]
    · refine Finset.sum_congr rfl fun γ hγ => ?_
      have c3 : x * A1 γ ∈ K := b8.mem_toFinset.mp hγ;rw [Set.indicator_of_mem c3];simp only [a0, H2]
    · intro γ hγ;have f2 : x * A1 γ ∉ K := fun hm => hγ (b8.mem_toFinset.mpr hm);rw [Set.indicator_of_notMem f2];simp
   rw [f1, Finset.sum_const, nsmul_eq_mul]
   refine mul_le_mul_of_nonneg_right ?_ zero_le
   have d5 : F.card <= N := by simpa [F, Set.ncard_eq_toFinset_card _ b8] using e8
   exact_mod_cast d5
  refine lt_of_le_of_lt (setLIntegral_mono' (B0 n) fun x _ => f7 x) ?_
  rw [lintegral_const_mul _ (a1.enorm.pow_const (2 : ℝ))]
  refine ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) ?_
  have c5 : MemLp b2 2 (A4 n) := (Lp.memLp h).ae_eq b3
  have f3 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) ENNReal.ofNat_ne_top).mp c5.2
  have f8 : (∫⁻ x in A2 n, (‖a0 x‖ₑ) ^ (2 : ℝ) ∂(A0 n)) = A0 n (A2 n) * ∫⁻ x : SLR n, (‖b2 x‖ₑ) ^ (2 : ℝ) ∂(A4 n) := by
   simp only [A4, lintegral_smul_measure, smul_eq_mul, <- mul_assoc, ENNReal.mul_inv_cancel (E8 (n := n)).ne' (C3 n d4).ne, one_mul]
   refine setLIntegral_congr_fun (B0 n) fun x hx => ?_
   simp [a0, G0 hx]
  rw [f8];exact ENNReal.mul_lt_top (C3 n d4) f3
 have c9 : ∀ K : Set (SLR n), IsCompact K →
   ∀ᵐ x ∂((A0 n).restrict K), a0 x = 0 := by
  intro K hK;obtain ⟨χ, b5, _, b6, d3⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K);let K' : Set (SLR n) := tsupport χ;have f9 : IsCompact K' := b6;have a3 : MemLp (Set.indicator K a0) 2 (A0 n) := a6 K hK;have a4 : MemLp (Set.indicator K' a0) 2 (A0 n) := a6 K' f9
  have c6 : ∫ x : SLR n, (Set.indicator K a0 x) ^ 2 ∂(A0 n) = 0 := by
   have d0 : 0 <= ∫ x : SLR n, (Set.indicator K a0 x) ^ 2 ∂(A0 n) := integral_nonneg fun _ => sq_nonneg _
   refine le_antisymm ?_ d0
   refine le_of_forall_pos_le_add fun ε hε => ?_
   rw [zero_add];let b1 : ℝ := (eLpNorm (Set.indicator K' a0) 2 (A0 n)).toReal + 1
   have a7 : 0 < b1 := by positivity
   let δ : ℝ := ε / b1;have a9 : 0 < δ := div_pos hε a7;obtain ⟨φ, f6, c2, c8, _⟩ := a3.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.mpr a9).ne';let ψ : SLR n -> ℝ := fun x => χ x * φ x;have a5 : Continuous ψ := χ.continuous.mul c8;have b0 : HasCompactSupport ψ := b6.mul_right
   have c7 : ∫ x : SLR n, a0 x * ψ x ∂(A0 n) = 0 := b9 ψ a5 b0;have a2 : MemLp ψ 2 (A0 n) := a5.memLp_of_hasCompactSupport b0
   have d6 : ∀ x : SLR n, (Set.indicator K a0 x) ^ 2 - a0 x * ψ x = Set.indicator K' a0 x * (Set.indicator K a0 x - ψ x) := by
    intro x
    by_cases hxK : x ∈ K
    · have b4 : x ∈ K' := subset_tsupport χ (show χ x ≠ 0 by rw [b5 hxK]; exact one_ne_zero)
      simp only [Set.indicator_of_mem hxK, Set.indicator_of_mem b4];ring
    · by_cases b4 : x ∈ K'
      · simp only [Set.indicator_of_notMem hxK, Set.indicator_of_mem b4];ring
      · have f4 : χ x = 0 := image_eq_zero_of_notMem_tsupport b4;simp [Set.indicator_of_notMem hxK, Set.indicator_of_notMem b4, ψ, f4]
   have e9 : Integrable (fun x : SLR n => Set.indicator K' a0 x * (Set.indicator K a0 x - ψ x)) (A0 n) := a4.integrable_mul (a3.sub a2)
   have d7 : ∫ x : SLR n, (Set.indicator K a0 x) ^ 2 ∂(A0 n) = ∫ x : SLR n, Set.indicator K' a0 x * (Set.indicator K a0 x - ψ x) ∂(A0 n) := by
    have h1 : Integrable (fun x : SLR n => (Set.indicator K a0 x) ^ 2) (A0 n) := by
      have a8 : Integrable (Set.indicator K a0 * Set.indicator K a0) (A0 n) := a3.integrable_mul a3
      exact a8.congr (Filter.Eventually.of_forall fun x => by simp [sq])
    have h2 : Integrable (fun x : SLR n => a0 x * ψ x) (A0 n) := (M3 h a5 b0).1;have d8 := integral_sub h1 h2;rw [c7, sub_zero] at d8;rw [<- d8];exact integral_congr_ae (Filter.Eventually.of_forall d6)
   rw [d7]
   have f0 : |∫ x : SLR n, Set.indicator K' a0 x * (Set.indicator K a0 x - ψ x) ∂(A0 n)| <= ‖a4.toLp (Set.indicator K' a0)‖ * ‖(a3.sub a2).toLp (Set.indicator K a0 - ψ)‖ := by
    have d9 := L2.inner_def (𝕜 := ℝ) (a4.toLp (Set.indicator K' a0)) ((a3.sub a2).toLp (Set.indicator K a0 - ψ))
    have d1 : (fun x : SLR n => ⟪a4.toLp (Set.indicator K' a0) x, (a3.sub a2).toLp (Set.indicator K a0 - ψ) x⟫_ℝ) =ᵐ[A0 n] fun x => Set.indicator K' a0 x * (Set.indicator K a0 x - ψ x) := by
      filter_upwards [MemLp.coeFn_toLp a4, MemLp.coeFn_toLp (a3.sub a2)] with x hx1 hx2
      simp [RCLike.inner_apply, hx1, hx2, Pi.sub_apply, mul_comm]
    rw [<- integral_congr_ae d1, <- d9];exact abs_real_inner_le_norm _ _
   have e0 : ‖a4.toLp (Set.indicator K' a0)‖ = (eLpNorm (Set.indicator K' a0) 2 (A0 n)).toReal := Lp.norm_toLp _ a4
   have e1 : ‖(a3.sub a2).toLp (Set.indicator K a0 - ψ)‖ <= δ := by
    rw [Lp.norm_toLp]
    have e2 : ∀ x : SLR n, ‖(Set.indicator K a0 - ψ) x‖ <= ‖(Set.indicator K a0 - φ) x‖ := by
      intro x;have c0 := d3 x
      by_cases hxK : x ∈ K
      · simp only [Pi.sub_apply, ψ, b5 hxK, Pi.one_apply, one_mul, le_refl]
      · simp only [Pi.sub_apply, Set.indicator_of_notMem hxK, zero_sub, norm_neg, ψ, Real.norm_eq_abs, abs_mul, abs_of_nonneg c0.1];exact mul_le_of_le_one_left (abs_nonneg _) c0.2
    have e7 := eLpNorm_mono (p := 2) (μ := A0 n) e2;have e3 : eLpNorm (Set.indicator K a0 - ψ) 2 (A0 n) <= ENNReal.ofReal δ := e7.trans c2
    calc
      (eLpNorm (Set.indicator K a0 - ψ) 2 (A0 n)).toReal
         <= (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top e3
      _ = δ := ENNReal.toReal_ofReal a9.le
   calc
    ∫ x : SLR n, Set.indicator K' a0 x * (Set.indicator K a0 x - ψ x) ∂(A0 n)
        <= |∫ x : SLR n, Set.indicator K' a0 x * (Set.indicator K a0 x - ψ x) ∂(A0 n)| := le_abs_self _
    _ <= (eLpNorm (Set.indicator K' a0) 2 (A0 n)).toReal * δ := by rw [e0] at f0;exact f0.trans (mul_le_mul_of_nonneg_left e1 ENNReal.toReal_nonneg)
    _ <= b1 * δ := by
         refine mul_le_mul_of_nonneg_right ?_ a9.le
         simp only [b1]; linarith
    _ = ε := mul_div_cancel₀ ε a7.ne'
  have d2 : Integrable (fun x : SLR n => (Set.indicator K a0 x) ^ 2) (A0 n) := by
   have a8 : Integrable (Set.indicator K a0 * Set.indicator K a0) (A0 n) := a3.integrable_mul a3
   exact a8.congr (Filter.Eventually.of_forall fun x => by simp [sq])
  have e4 : (fun x : SLR n => (Set.indicator K a0 x) ^ 2) =ᵐ[A0 n] 0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) d2).mp c6;rw [ae_restrict_iff' hK.measurableSet]
  filter_upwards [e4] with x hx hxK
  have h0 : (a0 x) ^ 2 = 0 := by simpa [Set.indicator_of_mem hxK] using hx
  exact sq_eq_zero_iff.mp h0
 let E := CompactExhaustion.choice (SLR n)
 have c1 : ∀ᵐ x ∂(A0 n), a0 x = 0 := by
  have e5 : ∀ᵐ x ∂(A0 n), ∀ k : ℕ, x ∈ E k -> a0 x = 0 := by rw [ae_all_iff];intro k;exact (ae_restrict_iff' (E.isCompact k).measurableSet).mp (c9 (E k) (E.isCompact k))
  filter_upwards [e5] with x hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (E.iUnion_eq ▸ Set.mem_univ x);exact hx k hk
 have g0 : A4 n ≪ A0 n := by intro s hs;simp only [A4, Measure.smul_apply, smul_eq_mul];have h0 : ((A0 n).restrict (A2 n)) s = 0 := nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hs.le);rw [h0, mul_zero]
 apply Lp.ext
 filter_upwards [g0 c1, b3, G9 n, Lp.coeFn_zero ℝ 2 (A4 n)] with x hx1 hx2 hxD hx0
 rw [hx2, hx0, <- G0 hxD];exact hx1
theorem H0 {n : ℕ} [NeZero n] (f : Lp ℝ 2 (A4 n)) :
  Tendsto (fun g : SLR n => A5 n g f) (𝓝 1) (𝓝 f) := by
 rw [Metric.tendsto_nhds];intro ε hε
 let S : Set (Lp ℝ 2 (A4 n)) :=
  {u | ∃ (φ : SLR n -> ℝ) (h1 : Continuous φ) (h2 : HasCompactSupport φ), u = (C5 h1 h2).toLp (B9 φ)}
 have a0 : f ∈ closure (Submodule.span ℝ S : Set (Lp ℝ 2 (A4 n))) := by change f ∈ (Submodule.span ℝ S).topologicalClosure;rw [S6]; trivial
 obtain ⟨u, a3, a4⟩ := Metric.mem_closure_iff.mp a0 (ε / 3) (by linarith)
 have a1 : ∀ v ∈ Submodule.span ℝ S, Tendsto (fun g : SLR n => A5 n g v) (𝓝 1) (𝓝 v) := by
  intro v hv
  refine Submodule.span_induction (p := fun v _ => Tendsto (fun g : SLR n => A5 n g v) (𝓝 1) (𝓝 v)) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨φ, h1, h2, rfl⟩
    rw [Metric.tendsto_nhds];intro η hη;obtain ⟨_, _, a7⟩ := O1 h1 h2
    filter_upwards [a7 (η / 2) (half_pos hη)] with g hg
    rw [dist_eq_norm]
    have a2 : (A5 n g ((C5 h1 h2).toLp (B9 φ)) - (C5 h1 h2).toLp (B9 φ)) =ᵐ[A4 n] fun x => B9 φ (g⁻¹ * x) - B9 φ x := by
     filter_upwards [Lp.coeFn_sub (A5 n g ((C5 h1 h2).toLp (B9 φ))) ((C5 h1 h2).toLp (B9 φ)), F7 n g ((C5 h1 h2).toLp (B9 φ)), (C0 n g⁻¹).quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp (C5 h1 h2)), MemLp.coeFn_toLp (C5 h1 h2)] with x hx1 hx2 hx3 hx4
     simp only [Pi.sub_apply, Function.comp_apply, J3] at hx1 hx2 hx3 ⊢;rw [hx1, hx2, hx3, hx4];congr 1;unfold E9;exact V3 φ (g⁻¹ * x) _
    have a8 : ‖A5 n g ((C5 h1 h2).toLp (B9 φ)) - (C5 h1 h2).toLp (B9 φ)‖ <= η / 2 := by
     have a5 := eLpNorm_le_of_ae_bound (μ := A4 n) (p := 2) (f := fun x => B9 φ (g⁻¹ * x) - B9 φ x) (C := η / 2) (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hg x)
     rw [Lp.norm_def, eLpNorm_congr_ae a2]
     calc
      (eLpNorm (fun x => B9 φ (g⁻¹ * x) - B9 φ x) 2 (A4 n)).toReal
       <= ((A4 n Set.univ) ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal (η / 2)).toReal := ENNReal.toReal_mono (by simp) a5
      _ = η / 2 := by simp [ENNReal.toReal_ofReal (half_pos hη).le]
    linarith
  · simp only [map_zero, tendsto_const_nhds]
  · intro x y _ _ hx hy;simp only [map_add];exact hx.add hy
  · intro c x _ hx;simp only [map_smul];exact hx.const_smul c
 have a9 := Metric.tendsto_nhds.mp (a1 u a3) (ε / 3) (by linarith)
 filter_upwards [a9] with g hg
 rw [dist_eq_norm] at a4 hg ⊢
 have h1 : ‖A5 n g f - A5 n g u‖ = ‖f - u‖ := by rw [<- map_sub, LinearIsometry.norm_map]
 have a6 : ‖A5 n g f - f‖ <= ‖A5 n g f - A5 n g u‖ + ‖A5 n g u - u‖ + ‖u - f‖ := by
  have b0 : A5 n g f - f = (A5 n g f - A5 n g u) + (A5 n g u - u) + (u - f) := by abel
  rw [b0];linarith [norm_add_le ((A5 n g f - A5 n g u) + (A5 n g u - u)) (u - f), norm_add_le (A5 n g f - A5 n g u) (A5 n g u - u)]
 rw [h1, norm_sub_rev u f] at a6;linarith
lemma E3 {n : ℕ} [NeZero n] (f : Lp ℝ 2 (A4 n)) :
  Continuous (fun g : SLR n => A5 n g f) := by
 rw [continuous_iff_continuousAt];intro g₀;rw [ContinuousAt]
 have h1 : Tendsto (fun g : SLR n => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by simpa using (continuous_const_mul g₀⁻¹).tendsto g₀
 have h2 := (H0 f).comp h1
 have h3 := (A5 n g₀).continuous.tendsto f |>.comp h2
 refine h3.congr fun g => ?_
 simp only [Function.comp_apply, <- E6, mul_inv_cancel_left]
def T5 (n : ℕ) : Set (SLR n) :=
 {k : SLR n | k.1.transpose * k.1 = 1}
lemma R7 (n : ℕ) : IsCompact (T5 n) := by
 have a0 : IsClosed (T5 n) := by
  have a2 : Continuous (fun k : SLR n => k.1.transpose * k.1) := by
   have h1 : Continuous (fun k : SLR n => k.1) := (B1 n).continuous
   have h2 : Continuous (fun M : M0 n => M.transpose) := by
    have a1 : (fun M : M0 n => M.transpose) = (D2 n n) ∘ (fun M (p : Fin n × Fin n) => M p.2 p.1) := by ext M i j; rfl
    rw [a1];exact (D2 n n).continuous.comp (continuous_pi fun p => B6 p.2 p.1)
   have h3 : Continuous (fun p : M0 n × M0 n => p.1 * p.2) := by
    have a1 : (fun p : M0 n × M0 n => p.1 * p.2) = (D2 n n) ∘ (fun p (q : Fin n × Fin n) => ∑ l : Fin n, p.1 q.1 l * p.2 l q.2) := by ext p i j; rfl
    rw [a1];exact (D2 n n).continuous.comp (continuous_pi fun q => continuous_finsetSum _ fun l _ => ((B6 q.1 l).comp continuous_fst).mul ((B6 l q.2).comp continuous_snd))
   exact h3.comp ((h2.comp h1).prodMk h1)
  exact isClosed_eq a2 continuous_const
 have a3 : T5 n ⊆ D1 (Real.sqrt (n : ℝ)) := by
  intro k hk;change A3 k.1 <= Real.sqrt (n : ℝ);rw [A3]
  refine Real.sqrt_le_sqrt ?_
  have a5 : A6 k.1 = (n : ℝ) := by
   unfold A6
   have a4 : ∀ j : Fin n, ∑ i : Fin n, (k.1 i j) ^ 2 = 1 := by intro j;have h := congr_fun (congr_fun hk j) j;simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] at h ⊢;exact h
   rw [Finset.sum_comm];simp [a4]
  linarith
 exact (E0 (n := n) (Real.sqrt (n : ℝ))).of_isClosed_subset a0 a3
lemma W9 {n : ℕ} (hn : 1 <= n) (g : SLR n) :
   ∃ (a9 b0 : SLR n) (a : Fin n -> ℝ), a9 ∈ T5 n /\ b0 ∈ T5 n /\ (∀ i, 0 < a i) /\ (∏ i, a i = 1) /\ g.1 = a9.1 * Matrix.diagonal a * b0.1 := by
 let M : M0 n := g.1.transpose * g.1
 have hM : M.IsHermitian := by ext i j;simp only [Matrix.conjTranspose_apply, star_trivial, M, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
 let V : M0 n := (hM.eigenvectorUnitary : M0 n)
 have a3 : V.transpose * V = 1 := by have h := Unitary.coe_star_mul_self hM.eigenvectorUnitary;simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
 have b1 : V * V.transpose = 1 := by have h := Unitary.coe_mul_star_self hM.eigenvectorUnitary;simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
 have b8 : V.transpose * M * V = Matrix.diagonal hM.eigenvalues := by have h := hM.conjStarAlgAut_star_eigenvectorUnitary;simpa [V, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
 have a6 : ∀ i : Fin n, 0 < hM.eigenvalues i := by
   intro i;let v : Fin n -> ℝ := fun j => V j i
   have c3 : v ≠ 0 := by
     intro h0;have h1 := congr_fun (congr_fun a3 i) i;simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
     have c7 : ∑ x : Fin n, V x i * V x i = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hx : V x i = 0 := congr_fun h0 x;simp [hx]
     linarith
   have c1 : g.1 *ᵥ v ≠ 0 := by
     intro h0;apply c3
     have h1 : (g⁻¹).1 *ᵥ (g.1 *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec]
      have hm : (g⁻¹).1 * g.1 = 1 := by rw [<- Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
      rw [hm, Matrix.one_mulVec]
     rw [h0, Matrix.mulVec_zero] at h1;exact h1.symm
   obtain ⟨b7, c4⟩ : ∃ b7, (g.1 *ᵥ v) b7 ≠ 0 := by
     by_contra hall; push Not at hall; exact c1 (funext hall)
   have c5 : hM.eigenvalues i = ∑ k : Fin n, ((g.1 *ᵥ v) k) ^ 2 := by have h1 := congr_fun (congr_fun b8 i) i;simp only [Matrix.diagonal_apply_eq] at h1;rw [<- h1, <- G8 g.1 v];simp only [Matrix.mul_apply, Matrix.transpose_apply, M, v];simp_rw [Finset.sum_mul, Finset.mul_sum];rw [Finset.sum_comm]
   rw [c5];exact lt_of_lt_of_le (sq_pos_of_ne_zero c4) (Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ b7))
 have b2 : V.det ^ 2 = 1 := by have h := congr_arg Matrix.det a3;rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h;linarith [sq V.det]
 let b3 : Fin n -> ℝ := fun j => if j = ⟨0, hn⟩ then (if V.det = 1 then 1 else -1) else 1;let a0 : M0 n := Matrix.diagonal b3
 have a4 : a0 * a0 = 1 := by
   ext i j
   by_cases hij : i = j
   · subst hij
     by_cases h0 : i = ⟨0, hn⟩ <;> by_cases hd : V.det = 1 <;>
      simp [a0, b3, h0, hd, Matrix.mul_diagonal]
   · simp [a0, hij, Matrix.mul_diagonal]
 have a7 : a0.transpose = a0 := Matrix.diagonal_transpose b3
 have b6 : a0.det = if V.det = 1 then 1 else -1 := by
   rw [Matrix.det_diagonal, Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
   · simp [b3]
   · intro j _ hj; simp [b3, hj]
   · intro h; exact absurd (Finset.mem_univ _) h
 let V' : M0 n := V * a0
 have a5 : V'.det = 1 := by
   rw [Matrix.det_mul, b6]
   rcases sq_eq_one_iff.mp b2 with h1 | h1 <;> simp [h1]
 have c6 : V'.transpose * V' = 1 := by
   calc
     V'.transpose * V' = a0.transpose * V.transpose * (V * a0) := by simp [V', Matrix.transpose_mul, Matrix.mul_assoc]
     _ = a0 * (V.transpose * V) * a0 := by rw [a7]; simp only [Matrix.mul_assoc]
     _ = a0 * a0 := by rw [a3, Matrix.mul_one]
     _ = 1 := a4
 have a1 : V' * V'.transpose = 1 := by
   calc
     V' * V'.transpose = V * (a0 * a0.transpose) * V.transpose := by simp [V', Matrix.transpose_mul, Matrix.mul_assoc]
     _ = V * V.transpose := by rw [a7, a4, Matrix.mul_one]
     _ = 1 := b1
 have b4 : V'.transpose * M * V' = Matrix.diagonal hM.eigenvalues := by
   calc
     V'.transpose * M * V' = a0 * (V.transpose * M * V) * a0 := by simp only [V', Matrix.transpose_mul, a7, Matrix.mul_assoc]
     _ = a0 * Matrix.diagonal hM.eigenvalues * a0 := by rw [b8]
     _ = Matrix.diagonal hM.eigenvalues * (a0 * a0) := by simp only [a0, Matrix.diagonal_mul_diagonal];congr 1; ext i; ring
     _ = Matrix.diagonal hM.eigenvalues := by rw [a4, Matrix.mul_one]
 let a : Fin n -> ℝ := fun i => Real.sqrt (hM.eigenvalues i);have a2 : ∀ i, 0 < a i := fun i => Real.sqrt_pos.mpr (a6 i);have b9 : ∀ i, (a i) ^ 2 = hM.eigenvalues i := fun i => Real.sq_sqrt (a6 i).le
 have a8 : ∏ i : Fin n, a i = 1 := by
   have c9 : (∏ i : Fin n, a i) ^ 2 = 1 := by rw [<- Finset.prod_pow];simp_rw [b9];rw [<- Matrix.det_diagonal, <- b4, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, a5, one_mul, mul_one];simp [M, Matrix.det_mul, Matrix.det_transpose, g.2]
   have c8 : 0 < ∏ i : Fin n, a i := Finset.prod_pos fun i _ => a2 i;nlinarith [sq_abs (∏ i : Fin n, a i)]
 let U : M0 n := g.1 * V' * Matrix.diagonal (fun i => (a i)⁻¹)
 have c0 : U.transpose * U = 1 := by
   calc
     U.transpose * U
       = Matrix.diagonal (fun i => (a i)⁻¹) * (V'.transpose * (g.1.transpose * g.1) * V') * Matrix.diagonal (fun i => (a i)⁻¹) := by simp only [U, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
     _ = Matrix.diagonal (fun i => (a i)⁻¹) * Matrix.diagonal hM.eigenvalues * Matrix.diagonal (fun i => (a i)⁻¹) := by rw [b4]
     _ = 1 := by rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal];rw [<- Matrix.diagonal_one];congr 1; ext i;rw [<- b9 i];field_simp [(a2 i).ne']
 have c2 : U.det = 1 := by simp only [U, Matrix.det_mul, g.2, a5, Matrix.det_diagonal, one_mul, Finset.prod_inv_distrib, a8, inv_one]
 let a9 : SLR n := ⟨U, c2⟩
 let b0 : SLR n := ⟨V'.transpose, by rw [Matrix.det_transpose]; exact a5⟩
 refine ⟨a9, b0, a, c0, ?_, a2, a8, ?_⟩
 · change (V'.transpose).transpose * V'.transpose = 1;rw [Matrix.transpose_transpose];exact a1
 · change g.1 = U * Matrix.diagonal a * V'.transpose
   have b5 : Matrix.diagonal (fun i => (a i)⁻¹) * Matrix.diagonal a = 1 := by rw [Matrix.diagonal_mul_diagonal, <- Matrix.diagonal_one];congr 1; ext i;exact inv_mul_cancel₀ (a2 i).ne'
   symm
   calc
     U * Matrix.diagonal a * V'.transpose
       = g.1 * V' * (Matrix.diagonal (fun i => (a i)⁻¹) * Matrix.diagonal a) * V'.transpose := by simp only [U, Matrix.mul_assoc]
     _ = g.1 * (V' * V'.transpose) := by rw [b5, Matrix.mul_one, Matrix.mul_assoc]
     _ = g.1 := by rw [a1, Matrix.mul_one]
lemma L6 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {R : ℝ} (u : ℕ -> E) (hu : ∀ m, ‖u m‖ <= R) :
  ∃ (v : E) (φ : ℕ -> ℕ), StrictMono φ /\ ‖v‖ <= R ∧
   ∀ w : E, Tendsto (fun m => ⟪u (φ m), w⟫_ℝ) atTop (𝓝 ⟪v, w⟫_ℝ) := by
 let V : Submodule ℝ E := (Submodule.span ℝ (Set.range u)).topologicalClosure;have a3 : IsClosed (V : Set E) := Submodule.isClosed_topologicalClosure _;have b8 : CompleteSpace V := a3.completeSpace_coe;have c3 : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
 have c4 : TopologicalSpace.SeparableSpace V := by
  let b3 : (ℕ →₀ ℚ) -> V := fun c => ⟨c.sum (fun m q => (q : ℝ) • u m), Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩))⟩
  refine ⟨⟨Set.range b3, Set.countable_range b3, ?_⟩⟩
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall];intro ⟨y, hy⟩;rw [Metric.mem_closure_iff];intro ε hε;have b9 : y ∈ closure (Submodule.span ℝ (Set.range u) : Set E) := hy;obtain ⟨z, b2, c7⟩ := Metric.mem_closure_iff.mp b9 (ε / 2) (half_pos hε);have a4 : z ∈ Submodule.span ℝ (Set.range u) := b2;rw [Finsupp.mem_span_range_iff_exists_finsupp] at a4
  obtain ⟨f, rfl⟩ := a4;let s : Finset ℕ := f.support
  have b4 : (0 : ℝ) < (s.card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) s.card]
  have a0 : (0 : ℝ) < 2 * ((s.card : ℝ) + 1) := by linarith
  have c0 : ∀ m : ℕ, ∃ q : ℚ, |(q : ℝ) - f m| < ε / (2 * ((s.card : ℝ) + 1) * (‖u m‖ + 1)) := by
   intro m
   have a1 : (0 : ℝ) < ‖u m‖ + 1 := by linarith [norm_nonneg (u m)]
   have c6 : 0 < ε / (2 * ((s.card : ℝ) + 1) * (‖u m‖ + 1)) := div_pos hε (mul_pos a0 a1)
   obtain ⟨q, hq⟩ := exists_rat_btwn (show f m - ε / (2 * ((s.card : ℝ) + 1) * (‖u m‖ + 1)) < f m by linarith)
   refine ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using c0
  let c : ℕ →₀ ℚ := Finsupp.onFinset s (fun m => if m ∈ s then q m else 0) (fun m hm => by
   by_contra hnot; simp [hnot] at hm)
  refine ⟨b3 c, ⟨c, rfl⟩, ?_⟩
  change dist y (c.sum fun m r => (r : ℝ) • u m) < ε
  have b5 : (c.sum fun m r => (r : ℝ) • u m) = ∑ m ∈ s, (q m : ℝ) • u m := by
   rw [Finsupp.sum_of_support_subset _ (Finsupp.support_onFinset_subset) _ (fun _ _ => by simp)]
   refine Finset.sum_congr rfl fun m hm => ?_
   simp [hm]
  have b6 : (f.sum fun m r => r • u m) = ∑ m ∈ s, f m • u m := rfl
  have c2 : dist (f.sum fun m r => r • u m) (c.sum fun m r => (r : ℝ) • u m) < ε / 2 := by
   rw [dist_eq_norm, b5, b6, <- Finset.sum_sub_distrib]
   calc
    ‖∑ m ∈ s, (f m • u m - (q m : ℝ) • u m)‖
     <= ∑ m ∈ s, ‖f m • u m - (q m : ℝ) • u m‖ := norm_sum_le _ _
    _ = ∑ m ∈ s, |(q m : ℝ) - f m| * ‖u m‖ := by
     refine Finset.sum_congr rfl fun m _ => ?_
     rw [<- sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    _ <= ∑ m ∈ s, (ε / (2 * ((s.card : ℝ) + 1) * (‖u m‖ + 1))) * (‖u m‖ + 1) := by
     refine Finset.sum_le_sum fun m _ => ?_
     have a1 : (0 : ℝ) < ‖u m‖ + 1 := by linarith [norm_nonneg (u m)]
     exact mul_le_mul (hq m).le (by linarith) (norm_nonneg _) (div_pos hε (mul_pos a0 a1)).le
    _ = (s.card : ℝ) * (ε / (2 * ((s.card : ℝ) + 1))) := by
     have c1 : ∀ m ∈ s, ε / (2 * ((s.card : ℝ) + 1) * (‖u m‖ + 1)) * (‖u m‖ + 1) = ε / (2 * ((s.card : ℝ) + 1)) := fun m _ => by
      have b7 : ‖u m‖ + 1 ≠ 0 := by linarith [norm_nonneg (u m)]
      rw [div_mul_eq_div_div, div_mul_cancel₀ _ b7]
     rw [Finset.sum_congr rfl c1, Finset.sum_const, nsmul_eq_mul]
    _ < ((s.card : ℝ) + 1) * (ε / (2 * ((s.card : ℝ) + 1))) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε a0)
    _ = ε / 2 := by have b7 : (s.card : ℝ) + 1 ≠ 0 := b4.ne';field_simp [b7]
  exact (dist_triangle y (f.sum fun m r => r • u m) _).trans_lt (by linarith)
 let e : V ≃ₗᵢ[ℝ] StrongDual ℝ V := InnerProductSpace.toDual ℝ V;let uV : ℕ -> V := fun m => ⟨u m, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨m, rfl⟩)⟩;let c5 : ℕ -> WeakDual ℝ V := fun m => WeakDual.toStrongDual.symm (e (uV m))
 have a5 : ∀ m, c5 m ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ V) R := by
  intro m;change dist (e (uV m)) (0 : StrongDual ℝ V) <= R
  have h0 : dist (e (uV m)) (0 : StrongDual ℝ V) = ‖e (uV m)‖ := by
   convert dist_zero_right (e (uV m))
  rw [h0, e.norm_map];exact hu m
 have a6 : IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ V) R) := WeakDual.isSeqCompact_closedBall ℝ V (0 : StrongDual ℝ V) R;obtain ⟨ℓ, hℓ_mem, φ, a7, a8⟩ := a6 a5;let vV : V := e.symm (WeakDual.toStrongDual ℓ)
 have b0 : ‖(vV : E)‖ <= R := by
  have h1 : ‖(vV : E)‖ = ‖WeakDual.toStrongDual ℓ‖ := by change ‖vV‖ = ‖WeakDual.toStrongDual ℓ‖;exact e.symm.norm_map _
  have h2 : ‖WeakDual.toStrongDual ℓ‖ <= R := by
   have h3 : dist (WeakDual.toStrongDual ℓ) (0 : StrongDual ℝ V) <= R := hℓ_mem
   have h0 : dist (WeakDual.toStrongDual ℓ) (0 : StrongDual ℝ V) = ‖WeakDual.toStrongDual ℓ‖ := by
    convert dist_zero_right (WeakDual.toStrongDual ℓ)
   rwa [h0] at h3
  rwa [h1]
 refine ⟨(vV : E), φ, a7, b0, fun w => ?_⟩
 let wV : V := V.orthogonalProjectionOnto w;have a2 : ∀ x : V, ⟪(x : E), w⟫_ℝ = ⟪x, wV⟫_ℝ := fun x => (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left x w).symm
 have a9 := (WeakDual.eval_continuous wV).tendsto ℓ |>.comp a8
 have b1 : ℓ wV = ⟪(vV : E), w⟫_ℝ := by
  have h1 : (e vV) wV = ℓ wV := by simp [vV]
  rw [<- h1, InnerProductSpace.toDual_apply_apply, a2 vV]
 rw [b1] at a9
 refine a9.congr fun m => ?_
 change (e (uV (φ m))) wV = ⟪u (φ m), w⟫_ℝ;rw [InnerProductSpace.toDual_apply_apply, a2 (uV (φ m))]
def A8 {n : ℕ} (i j : Fin n) (hij : i ≠ j) (t : ℝ) : SLR n := ⟨Matrix.transvection i j t, Matrix.det_transvection_of_ne i j hij t⟩
lemma H7 {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
  A8 i j hij 0 = 1 := by
 ext a b; simp [A8]
lemma U1 {n : ℕ} (i j : Fin n) (hij : i ≠ j) (s t : ℝ) :
  A8 i j hij s * A8 i j hij t = A8 i j hij (s + t) := by
 apply Subtype.ext;rw [Matrix.SpecialLinearGroup.coe_mul];exact Matrix.transvection_mul_transvection_same i j hij s t
lemma P1 {n : ℕ} (i j : Fin n) (hij : i ≠ j) (t : ℝ) : (A8 i j hij t)⁻¹ = A8 i j hij (-t) := by
 refine inv_eq_of_mul_eq_one_right ?_
 rw [U1, add_neg_cancel, H7]
lemma G1 {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
  Continuous (A8 i j hij) := by
 rw [(B1 n).continuous_iff];change Continuous (fun t : ℝ => (A8 i j hij t).1)
 have a0 : (fun t : ℝ => (A8 i j hij t).1) = (D2 n n) ∘ (fun t (p : Fin n × Fin n) => (1 : M0 n) p.1 p.2 + if i = p.1 /\ j = p.2 then t else 0) := by ext t a b;simp [A8, Matrix.transvection, Matrix.single_apply, D2, B5];rfl
 rw [a0]
 exact (D2 n n).continuous.comp (continuous_pi fun p => by
  by_cases hp : i = p.1 /\ j = p.2 <;> simp [hp] <;> fun_prop)
def F6 {n : ℕ} (d : Fin n -> ℝ) (hd : ∏ i, d i = 1) : SLR n := ⟨Matrix.diagonal d, by rw [Matrix.det_diagonal]; exact hd⟩
noncomputable def C1 {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a : ℝ) (ha : a ≠ 0) : SLR n := F6 (fun k => if k = i then a else if k = j then a⁻¹ else 1) (by
 have h1 : ∏ k : Fin n, (if k = i then a else if k = j then a⁻¹ else 1) = a * ∏ k ∈ Finset.univ.erase i, (if k = i then a else if k = j then a⁻¹ else 1) := by rw [<- Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)];simp
 rw [h1, Finset.prod_eq_single j]
 · simp [hij.symm, mul_inv_cancel₀ ha]
 · intro k hk hkj;have a1 : k ≠ i := (Finset.mem_erase.mp hk).1;simp [a1, hkj]
 · intro a0
   exact absurd (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) a0)
lemma R2 {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℝ) (hc : c ≠ 0) :
  C1 i j hij c hc = A8 i j hij c * A8 j i hij.symm (-c⁻¹) * A8 i j hij c * (A8 i j hij 1 * A8 j i hij.symm (-1) * A8 i j hij 1)⁻¹ := by
 have hW : ∀ (r : ℝ) (hr : r ≠ 0), (A8 i j hij r * A8 j i hij.symm (-r⁻¹) * A8 i j hij r).1 = 1 - Matrix.single i i 1 - Matrix.single j j 1 + Matrix.single i j r + Matrix.single j i (-r⁻¹) := by
  intro r hr;rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul];simp only [A8, Matrix.transvection]
  have a1 : (1 + Matrix.single i j r) * (1 + Matrix.single j i (-r⁻¹)) = 1 + Matrix.single i j r + Matrix.single j i (-r⁻¹) + Matrix.single i i (-1) := by simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.single_mul_single_same, mul_neg, mul_inv_cancel₀ hr, add_assoc]
  rw [a1];simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm];ext a b;simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply, Matrix.zero_apply]
  by_cases hai : i = a <;> by_cases haj : j = a <;> by_cases hbi : i = b <;>
   by_cases hbj : j = b
  all_goals
   try (exfalso; exact hij (hai.trans haj.symm))
   try (exfalso; exact hij (hbi.trans hbj.symm))
  all_goals
   simp [hai, haj, hbi, hbj]
   try (split_ifs <;> field_simp [hr] <;> ring)
 apply eq_mul_inv_of_mul_eq;apply Subtype.ext;have a0 := hW 1 one_ne_zero;rw [inv_one] at a0;rw [Matrix.SpecialLinearGroup.coe_mul, hW c hc, a0];ext a b;simp only [C1, F6, Matrix.diagonal_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply]
 by_cases hai : i = a <;> by_cases haj : j = a <;> by_cases hbi : i = b <;>
  by_cases hbj : j = b <;> by_cases hab : a = b
 all_goals
  try (exfalso; exact hij (hai.trans haj.symm))
  try (exfalso; exact hij (hbi.trans hbj.symm))
  try (exfalso; subst hab; exact hij (hai.trans hbj.symm))
  try (exfalso; subst hab; exact hij (hbi.trans haj.symm))
  try (exfalso; exact hab (hai.symm.trans hbi))
  try (exfalso; exact hab (haj.symm.trans hbj))
  try (exfalso; exact hai (hbi.trans hab.symm))
  try (exfalso; exact haj (hbj.trans hab.symm))
  try (exfalso; exact hbi (hai.trans hab))
  try (exfalso; exact hbj (haj.trans hab))
 all_goals
  simp [hai, haj, hbi, hbj, hab, eq_comm]
  try ring
lemma U2 {n : ℕ} (P : Subgroup (SLR n)) (ht : ∀ (i j : Fin n) (hij : i ≠ j) (t : ℝ), A8 i j hij t ∈ P) :
  ∀ g : SLR n, g ∈ P := by
 intro g
 have b6 : ∀ (i j : Fin n) (hij : i ≠ j) (c : ℝ) (hc : c ≠ 0), C1 i j hij c hc ∈ P := by intro i j hij c hc;rw [R2 i j hij c hc];exact P.mul_mem (P.mul_mem (P.mul_mem (ht _ _ _ _) (ht _ _ _ _)) (ht _ _ _ _)) (P.inv_mem (P.mul_mem (P.mul_mem (ht _ _ _ _) (ht _ _ _ _)) (ht _ _ _ _)))
 have a8 : ∀ (d : Fin n -> ℝ) (hd : ∏ i, d i = 1), F6 d hd ∈ P := by
  have c7 : ∀ (m : ℕ) (d : Fin n -> ℝ) (hd : ∏ i, d i = 1), (Finset.univ.filter fun k => d k ≠ 1).card <= m -> F6 d hd ∈ P := by
    intro m
    induction m with
    | zero =>
      intro d hd c5
      have h1 : F6 d hd = 1 := by
        apply Subtype.ext;ext i j
        by_cases hij : i = j
        · subst hij
          have d0 : d i = 1 := by
            by_contra hne
            have c8 : i ∈ Finset.univ.filter fun k => d k ≠ 1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩;have d1 : 0 < (Finset.univ.filter fun k => d k ≠ 1).card := Finset.card_pos.mpr ⟨i, c8⟩;omega
          simp [F6, d0]
        · simp [F6, hij]
      rw [h1]; exact P.one_mem
    | succ m ih =>
      intro d hd c5
      by_cases c1 : (Finset.univ.filter fun k => d k ≠ 1) = ∅
      · refine ih d hd (by simp [c1])
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr c1
        have b2 : d i ≠ 1 := (Finset.mem_filter.mp hi).2
        have a0 : d i ≠ 0 := by intro h0;have := Finset.prod_eq_zero (Finset.mem_univ i) h0;linarith
        obtain ⟨j, a2, b4⟩ : ∃ j : Fin n, j ≠ i /\ d j ≠ 1 := by
          by_contra hall
          push Not at hall
          have c2 : ∏ k : Fin n, d k = d i := by
            rw [Finset.prod_eq_single i]
            · intro k _ a1; exact hall k a1
            · intro h; exact absurd (Finset.mem_univ _) h
          exact b2 (c2.symm.trans hd)
        let d' : Fin n -> ℝ := fun k => if k = i then 1 else if k = j then d i * d j else d k
        have a4 : ∏ k : Fin n, d' k = 1 := by
          have a6 := (C1 i j a2.symm (d i) a0).2
          have a7 : ∀ k : Fin n, d k = (if k = i then d i else if k = j then (d i)⁻¹ else 1) * d' k := by
            intro k
            by_cases a1 : k = i
            · subst a1; simp [d']
            · by_cases hkj : k = j
              · subst hkj; simp [d', a2, inv_mul_cancel_left₀ a0]
              · simp [d', a1, hkj]
          have a5 : ∏ k : Fin n, d k = (∏ k : Fin n, if k = i then d i else if k = j then (d i)⁻¹ else 1) * ∏ k : Fin n, d' k := by rw [<- Finset.prod_mul_distrib];exact Finset.prod_congr rfl fun k _ => a7 k
          have h2 : (∏ k : Fin n, if k = i then d i else if k = j then (d i)⁻¹ else 1) = 1 := by simpa [C1, F6, Matrix.det_diagonal] using a6
          rw [h2, one_mul] at a5;exact a5.symm.trans hd
        have c9 : (Finset.univ.filter fun k => d' k ≠ 1) ⊆ (Finset.univ.filter fun k => d k ≠ 1).erase i := by
          intro k hk;have b7 : d' k ≠ 1 := (Finset.mem_filter.mp hk).2
          have a1 : k ≠ i := by intro h; subst h; simp [d'] at b7
          refine Finset.mem_erase.mpr ⟨a1, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩⟩
          by_cases hkj : k = j
          · subst hkj; exact b4
          · simpa [d', a1, hkj] using b7
        have b8 : (Finset.univ.filter fun k => d' k ≠ 1).card <= m := by have h1 := Finset.card_le_card c9;rw [Finset.card_erase_of_mem hi] at h1;omega
        have b3 : F6 d hd = C1 i j a2.symm (d i) a0 * F6 d' a4 := by
          apply Subtype.ext;rw [Matrix.SpecialLinearGroup.coe_mul];simp only [F6, C1, Matrix.diagonal_mul_diagonal];congr 1; ext k
          by_cases a1 : k = i
          · subst a1; simp [d']
          · by_cases hkj : k = j
            · subst hkj; simp [d', a2, inv_mul_cancel_left₀ a0]
            · simp [d', a1, hkj]
        rw [b3];exact P.mul_mem (b6 i j a2.symm (d i) a0) (ih d' a4 b8)
  exact fun d hd => c7 n d hd (Finset.card_le_univ _ |>.trans (by simp))
 obtain ⟨L, L', D, a7⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec g.1
 have a3 : ∀ (K : List (Matrix.TransvectionStruct (Fin n) ℝ)),
    ∃ hK : SLR n, hK.1 = (K.map Matrix.TransvectionStruct.toMatrix).prod /\ hK ∈ P := by
  intro K
  induction K with
  | nil => exact ⟨1, by simp, P.one_mem⟩
  | cons t K ih =>
    obtain ⟨hK, c4, b9⟩ := ih
    refine ⟨A8 t.i t.j t.hij t.c * hK, ?_, P.mul_mem (ht t.i t.j t.hij t.c) b9⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, c4];rfl
 obtain ⟨hL, b1, c0⟩ := a3 L;obtain ⟨c6, b0, b5⟩ := a3 L'
 have a9 : ∏ i : Fin n, D i = 1 := by have a6 := congr_arg Matrix.det a7;rw [g.2, Matrix.det_mul, Matrix.det_mul, <- b1, <- b0, hL.2, c6.2, one_mul, mul_one, Matrix.det_diagonal] at a6;exact a6.symm
 have c3 : g = hL * F6 D a9 * c6 := by apply Subtype.ext;rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, b1, b0];exact a7
 rw [c3];exact P.mul_mem (P.mul_mem c0 (a8 D a9)) b5
lemma F3 {n : ℕ} (d : Fin n -> ℝ) (hd : ∏ k, d k = 1) (i j : Fin n) (hij : i ≠ j) (t : ℝ) : (F6 d hd)⁻¹ * A8 i j hij t * F6 d hd = A8 i j hij ((d i)⁻¹ * t * d j) := by
 have a1 : ∀ k : Fin n, d k ≠ 0 := fun k h0 => by
   have := Finset.prod_eq_zero (Finset.mem_univ k) h0; linarith
 have a2 : ((F6 d hd)⁻¹).1 = Matrix.diagonal (fun k => (d k)⁻¹) := by
   let a0 : SLR n := ⟨Matrix.diagonal (fun k => (d k)⁻¹), by
     rw [Matrix.det_diagonal, Finset.prod_inv_distrib, hd, inv_one]⟩
   have hm : a0 * F6 d hd = 1 := by apply Subtype.ext;rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one];simp only [a0, F6, Matrix.diagonal_mul_diagonal, <- Matrix.diagonal_one];congr 1; ext k; exact inv_mul_cancel₀ (a1 k)
   have h1 : (F6 d hd)⁻¹ = a0 := inv_eq_of_mul_eq_one_left hm;rw [h1]
 apply Subtype.ext;rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, a2];ext a b;simp only [F6, A8, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
 by_cases hab : a = b
 · subst hab;have a3 : ¬ (i = a /\ j = a) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm);simp [a3, inv_mul_cancel₀ (a1 a)]
 · by_cases h : i = a /\ j = b
   · rcases h with ⟨rfl, rfl⟩
     simp [hab]
   · simp [hab, h]
lemma S7 {n : ℕ} {p r q : Fin n} (hpr : p ≠ r) (hrq : r ≠ q) (hpq : p ≠ q) (t : ℝ) :
  A8 p r hpr 1 * A8 r q hrq t * (A8 p r hpr 1)⁻¹ * (A8 r q hrq t)⁻¹ = A8 p q hpq t := by
 rw [P1, P1];apply Subtype.ext;rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul];simp only [A8, Matrix.transvection]
 have h1 : (1 + Matrix.single p r (1 : ℝ)) * (1 + Matrix.single r q t) = 1 + Matrix.single p r 1 + Matrix.single r q t + Matrix.single p q t := by simp [Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same, add_assoc]
 have h2 : (1 + Matrix.single p r (-1 : ℝ)) * (1 + Matrix.single r q (-t)) = 1 + Matrix.single p r (-1) + Matrix.single r q (-t) + Matrix.single p q t := by simp [Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same, add_assoc]
 have a0 : (1 + Matrix.single p r (1 : ℝ)) * (1 + Matrix.single r q t) * (1 + Matrix.single p r (-1 : ℝ)) * (1 + Matrix.single r q (-t)) = ((1 + Matrix.single p r (1 : ℝ)) * (1 + Matrix.single r q t)) * ((1 + Matrix.single p r (-1 : ℝ)) * (1 + Matrix.single r q (-t))) := by simp only [Matrix.mul_assoc]
 rw [a0, h1, h2];simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hpr.symm, Matrix.single_mul_single_of_ne _ _ _ _ hrq.symm, Matrix.single_mul_single_of_ne _ _ _ _ hpq.symm];ext a b;simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Matrix.zero_apply]
 split_ifs <;> ring
lemma U9 {n : ℕ} (i j : Fin n) (hij : i ≠ j) {a t : ℝ} (ha : a ≠ 0) (ht : t ≠ 0) :
  A8 i j hij ((a - 1) / t) * A8 j i hij.symm t * A8 i j hij ((a⁻¹ - 1) / t) = C1 i j hij a ha * A8 j i hij.symm (a * t) := by
 apply Subtype.ext;rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
 have a0 : (1 + Matrix.single i j ((a - 1) / t)) * (1 + Matrix.single j i t) * (1 + Matrix.single i j ((a⁻¹ - 1) / t)) = 1 + Matrix.single i i (a - 1) + Matrix.single j j (a⁻¹ - 1) + Matrix.single j i t := by
  have a2 : (1 + Matrix.single i j ((a - 1) / t)) * (1 + Matrix.single j i t) = 1 + Matrix.single i j ((a - 1) / t) + Matrix.single j i t + Matrix.single i i (a - 1) := by simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.single_mul_single_same, div_mul_cancel₀ _ ht, add_assoc]
  rw [a2];simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm];ext p q;simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Matrix.zero_apply]
  by_cases hpi : i = p <;> by_cases hpj : j = p <;> by_cases hqi : i = q <;>
   by_cases hqj : j = q
  all_goals
   try (exfalso; exact hij (hpi.trans hpj.symm))
   try (exfalso; exact hij (hqi.trans hqj.symm))
  all_goals
   simp [hpi, hpj, hqi, hqj]
   try (split_ifs <;> field_simp [ha, ht] <;> ring)
 have a1 : (C1 i j hij a ha).1 * (1 + Matrix.single j i (a * t)) = 1 + Matrix.single i i (a - 1) + Matrix.single j j (a⁻¹ - 1) + Matrix.single j i t := by
  ext p q;simp only [C1, F6, Matrix.diagonal_mul, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hpi : i = p <;> by_cases hpj : j = p <;> by_cases hqi : i = q <;>
   by_cases hqj : j = q <;> by_cases hpq : p = q
  all_goals
   try (exfalso; exact hij (hpi.trans hpj.symm))
   try (exfalso; exact hij (hqi.trans hqj.symm))
   try (exfalso; subst hpq; exact hij (hpi.trans hqj.symm))
   try (exfalso; subst hpq; exact hij (hqi.trans hpj.symm))
   try (exfalso; exact hpq (hpi.symm.trans hqi))
   try (exfalso; exact hpq (hpj.symm.trans hqj))
   try (exfalso; exact hpi (hqi.trans hpq.symm))
   try (exfalso; exact hpj (hqj.trans hpq.symm))
   try (exfalso; exact hqi (hpi.trans hpq))
   try (exfalso; exact hqj (hpj.trans hpq))
  all_goals
   simp [hpi, hpj, hqi, hqj, hpq, eq_comm, inv_mul_cancel_left₀ ha]
 exact a0.trans a1.symm
theorem V4 {n : ℕ} (hn : 2 <= n) (f₁ f₂ : Lp ℝ 2 (A4 n)) (hf₁ : ∫ x, f₁ x ∂(A4 n) = 0) :
  ∀ ε : ℝ, 0 < ε -> ∃ M : ℝ, ∀ g : SLR n, M <= A3 g.1 →
    |⟪A5 n g f₁, f₂⟫_ℝ| <= ε := by
 have i2 : 1 <= n := by omega
 have : NeZero n := ⟨by omega⟩
 by_contra hnot
 push Not at hnot
 obtain ⟨ε, i7, i1⟩ := hnot
 choose g hg_norm hg_eps using fun m : ℕ => i1 (m : ℝ)
 choose k₁ k₂ a hk₁ hk₂ ha_pos ha_prod hg_svd using fun m : ℕ => W9 i2 (g m)
 have f1 : ∀ m : ℕ, ∃ i : Fin n, ∀ l : Fin n, a m l <= a m i := fun m => Finset.exists_max_image Finset.univ (a m) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    |>.imp fun i hi => fun l => hi.2 l (Finset.mem_univ l)
 have f2 : ∀ m : ℕ, ∃ j : Fin n, ∀ l : Fin n, a m j <= a m l := fun m => Finset.exists_min_image Finset.univ (a m) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    |>.imp fun j hj => fun l => hj.2 l (Finset.mem_univ l)
 choose im him using f1
 choose jm hjm using f2
 have d4 : ∃ e9 : Fin n × Fin n, Set.Infinite {m : ℕ | (im m, jm m) = e9} := by obtain ⟨e9, h3⟩ := Finite.exists_infinite_fiber (fun m : ℕ => (im m, jm m));exact ⟨e9, Set.infinite_coe_iff.mp h3⟩
 obtain ⟨⟨a0, a2⟩, hinf⟩ := d4;let a5 : ℕ -> ℕ := Nat.nth (fun m => (im m, jm m) = (a0, a2));have c4 : StrictMono a5 := Nat.nth_strictMono hinf;have b4 : ∀ m, im (a5 m) = a0 /\ jm (a5 m) = a2 := fun m => Prod.ext_iff.mp (Nat.nth_mem_of_infinite hinf m);have e1 : IsSeqCompact (T5 n ×ˢ T5 n) := ((R7 n).prod (R7 n)).isSeqCompact
 obtain ⟨⟨b7, d2⟩, _, φ₂, hφ₂_mono, hφ₂_tend⟩ := e1 (x := fun m => (k₁ (a5 m), k₂ (a5 m))) (fun m => ⟨hk₁ (a5 m), hk₂ (a5 m)⟩);let ψ : ℕ -> ℕ := a5 ∘ φ₂;have e2 : StrictMono ψ := c4.comp hφ₂_mono;have c6 : Tendsto (fun m => k₁ (ψ m)) atTop (𝓝 b7) := (continuous_fst.tendsto _).comp hφ₂_tend
 have c7 : Tendsto (fun m => k₂ (ψ m)) atTop (𝓝 d2) := (continuous_snd.tendsto _).comp hφ₂_tend;let d : ℕ -> SLR n := fun m => F6 (a (ψ m)) (ha_prod (ψ m))
 have f9 : ∀ m, g (ψ m) = k₁ (ψ m) * d m * k₂ (ψ m) := fun m => by
  apply Subtype.ext;rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul];exact hg_svd (ψ m)
 have a9 : Tendsto (fun m => a (ψ m) a0) atTop atTop := by
  rw [tendsto_atTop];intro B;obtain ⟨d3, h4⟩ := exists_nat_gt (max B 0 * Real.sqrt (n : ℝ))
  filter_upwards [Filter.Ici_mem_atTop d3] with m hm
  have h6 : d3 <= ψ m := hm.trans (e2.id_le m)
  have e3 : A6 (g (ψ m)).1 = ∑ l : Fin n, (a (ψ m) l) ^ 2 := by
    have h1 : (g (ψ m)).1.transpose * (g (ψ m)).1 = (k₂ (ψ m)).1.transpose * Matrix.diagonal (fun l => (a (ψ m) l) ^ 2) * (k₂ (ψ m)).1 := by
      rw [hg_svd (ψ m)];have h7 : (k₁ (ψ m)).1.transpose * (k₁ (ψ m)).1 = 1 := hk₁ (ψ m)
      calc
       ((k₁ (ψ m)).1 * Matrix.diagonal (a (ψ m)) * (k₂ (ψ m)).1).transpose * ((k₁ (ψ m)).1 * Matrix.diagonal (a (ψ m)) * (k₂ (ψ m)).1)
          = (k₂ (ψ m)).1.transpose * Matrix.diagonal (a (ψ m)) * ((k₁ (ψ m)).1.transpose * (k₁ (ψ m)).1) * Matrix.diagonal (a (ψ m)) * (k₂ (ψ m)).1 := by simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
       _ = (k₂ (ψ m)).1.transpose * (Matrix.diagonal (a (ψ m)) * Matrix.diagonal (a (ψ m))) * (k₂ (ψ m)).1 := by rw [h7, Matrix.mul_one]; simp only [Matrix.mul_assoc]
       _ = _ := by rw [Matrix.diagonal_mul_diagonal];simp_rw [sq]
    have b1 : ∀ A : M0 n, A6 A = (A.transpose * A).trace := fun A => by
      unfold A6;simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq];exact Finset.sum_comm
    have e4 : IsUnit (k₂ (ψ m)).1.det := by rw [(k₂ (ψ m)).2]; exact isUnit_one
    have g7 : (k₂ (ψ m)).1 * (k₂ (ψ m)).1.transpose = 1 := by rw [<- Matrix.inv_eq_left_inv (hk₂ (ψ m)), Matrix.mul_nonsing_inv _ e4]
    rw [b1, h1, Matrix.trace_mul_cycle, g7, Matrix.one_mul, Matrix.trace_diagonal]
  have f3 : A6 (g (ψ m)).1 <= (n : ℝ) * (a (ψ m) a0) ^ 2 := by
    rw [e3]
    calc
      ∑ l : Fin n, (a (ψ m) l) ^ 2
         <= ∑ _l : Fin n, (a (ψ m) a0) ^ 2 := by
          refine Finset.sum_le_sum fun l _ => ?_
          have f0 := him (ψ m) l;have g0 : im (ψ m) = a0 := (b4 (φ₂ m)).1;rw [g0] at f0;exact pow_le_pow_left₀ (ha_pos (ψ m) l).le f0 2
      _ = (n : ℝ) * (a (ψ m) a0) ^ 2 := by simp
  have h8 : A3 (g (ψ m)).1 <= Real.sqrt (n : ℝ) * a (ψ m) a0 := by
    rw [A3]
    calc
      Real.sqrt (A6 (g (ψ m)).1)
         <= Real.sqrt ((n : ℝ) * (a (ψ m) a0) ^ 2) := Real.sqrt_le_sqrt f3
      _ = Real.sqrt (n : ℝ) * Real.sqrt ((a (ψ m) a0) ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
      _ = Real.sqrt (n : ℝ) * a (ψ m) a0 := by rw [Real.sqrt_sq (ha_pos (ψ m) a0).le]
  have i3 : (d3 : ℝ) <= Real.sqrt (n : ℝ) * a (ψ m) a0 := by
    have h1 : (d3 : ℝ) <= (ψ m : ℝ) := by exact_mod_cast h6
    linarith [hg_norm (ψ m)]
  have h5 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have i8 : max B 0 * Real.sqrt (n : ℝ) < Real.sqrt (n : ℝ) * a (ψ m) a0 := lt_of_lt_of_le h4 i3
  have : max B 0 < a (ψ m) a0 := by nlinarith
  exact (le_max_left B 0).trans this.le
 have b5 : ∀ m, a (ψ m) a2 <= 1 := by
  intro m
  by_contra hgt
  push Not at hgt
  have h1 : (1 : ℝ) < ∏ l : Fin n, a (ψ m) l := by
    calc
      (1 : ℝ) = ∏ _l : Fin n, (1 : ℝ) := by simp
      _ < ∏ l : Fin n, a (ψ m) l := by
       refine Finset.prod_lt_prod_of_nonempty (fun _ _ => zero_lt_one) (fun l _ => ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
       have f0 := hjm (ψ m) l;have g1 : jm (ψ m) = a2 := (b4 (φ₂ m)).2;rw [g1] at f0;linarith
  linarith [ha_prod (ψ m)]
 have a1 : a0 ≠ a2 := by intro g6;obtain ⟨m, hm⟩ := (tendsto_atTop.mp a9 2).exists;rw [g6] at hm;linarith [b5 m]
 have c5 : Tendsto (fun m => a (ψ m) a2 / a (ψ m) a0) atTop (𝓝 0) := by
  refine squeeze_zero (fun m => div_nonneg (ha_pos (ψ m) a2).le (ha_pos (ψ m) a0).le) (fun m => div_le_div_of_nonneg_right (b5 m) (ha_pos (ψ m) a0).le) ?_
  have h9 : Tendsto (fun m => (a (ψ m) a0)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp a9;simpa [one_div] using h9
 let a3 : Lp ℝ 2 (A4 n) := A5 n d2 f₁;let a4 : Lp ℝ 2 (A4 n) := A5 n b7⁻¹ f₂
 have d5 : ∫ x, a3 x ∂(A4 n) = 0 := by rw [R1, hf₁]
 have c8 : Tendsto (fun m => ⟪A5 n (g (ψ m)) f₁, f₂⟫_ℝ - ⟪A5 n (d m) a3, a4⟫_ℝ) atTop (𝓝 0) := by
  have e5 : ∀ m, ⟪A5 n (g (ψ m)) f₁, f₂⟫_ℝ - ⟪A5 n (d m) a3, a4⟫_ℝ = ⟪A5 n (d m) (A5 n (k₂ (ψ m)) f₁ - a3), A5 n (k₁ (ψ m))⁻¹ f₂⟫_ℝ + ⟪A5 n (d m) a3, A5 n (k₁ (ψ m))⁻¹ f₂ - a4⟫_ℝ := fun m => by
    rw [f9 m, E6, E6, H6, map_sub, inner_sub_left, inner_sub_right];ring
  simp_rw [e5]
  have i4 : Tendsto (fun m => ‖A5 n (k₂ (ψ m)) f₁ - a3‖) atTop (𝓝 0) := by have h := ((E3 f₁).tendsto d2).comp c7;simpa [tendsto_iff_norm_sub_tendsto_zero, a3] using h
  have i5 : Tendsto (fun m => ‖A5 n (k₁ (ψ m))⁻¹ f₂ - a4‖) atTop (𝓝 0) := by have h := ((E3 f₂).tendsto b7⁻¹).comp ((continuous_inv.tendsto b7).comp c6);simpa [tendsto_iff_norm_sub_tendsto_zero, a4] using h
  have g2 : Tendsto (fun m => ⟪A5 n (d m) (A5 n (k₂ (ψ m)) f₁ - a3), A5 n (k₁ (ψ m))⁻¹ f₂⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) (by simpa using i4.mul_const ‖f₂‖)
    calc
      ‖⟪A5 n (d m) (A5 n (k₂ (ψ m)) f₁ - a3), A5 n (k₁ (ψ m))⁻¹ f₂⟫_ℝ‖
         <= ‖A5 n (d m) (A5 n (k₂ (ψ m)) f₁ - a3)‖ * ‖A5 n (k₁ (ψ m))⁻¹ f₂‖ := abs_real_inner_le_norm _ _
      _ = ‖A5 n (k₂ (ψ m)) f₁ - a3‖ * ‖f₂‖ := by rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
  have g3 : Tendsto (fun m => ⟪A5 n (d m) a3, A5 n (k₁ (ψ m))⁻¹ f₂ - a4⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) (by simpa using i5.const_mul ‖a3‖)
    calc
      ‖⟪A5 n (d m) a3, A5 n (k₁ (ψ m))⁻¹ f₂ - a4⟫_ℝ‖
         <= ‖A5 n (d m) a3‖ * ‖A5 n (k₁ (ψ m))⁻¹ f₂ - a4‖ := abs_real_inner_le_norm _ _
      _ = ‖a3‖ * ‖A5 n (k₁ (ψ m))⁻¹ f₂ - a4‖ := by rw [LinearIsometry.norm_map]
  simpa using g2.add g3
 obtain ⟨u, χ, c3, _, a8⟩ := L6 (R := ‖a3‖) (fun m => A5 n (d m) a3) (fun m => by
    rw [LinearIsometry.norm_map])
 have g4 : ∫ x, u x ∂(A4 n) = 0 := by
  rw [<- F1]
  have h0 : ∀ m, ⟪A5 n (d (χ m)) a3, F8 n⟫_ℝ = 0 := fun m => by
    rw [F1, R1, d5]
  have ht := a8 (F8 n);simp_rw [h0] at ht;exact tendsto_nhds_unique ht tendsto_const_nhds
 have g8 : u ≠ 0 := by
  intro hu0
  have f4 : Tendsto (fun m => ⟪A5 n (d (χ m)) a3, a4⟫_ℝ) atTop (𝓝 0) := by simpa [hu0] using a8 a4
  have d6 := c8.comp c3.tendsto_atTop
  have g5 : Tendsto (fun m => ⟪A5 n (g (ψ (χ m))) f₁, f₂⟫_ℝ) atTop (𝓝 0) := by have i0 := d6.add f4;simpa using i0
  have i6 := (Metric.tendsto_nhds.mp g5 ε i7);obtain ⟨m, hm⟩ := i6.exists;rw [Real.dist_eq, sub_zero] at hm;exact (hg_eps (ψ (χ m))).not_ge hm.le
 have b0 : ∀ t : ℝ, A5 n (A8 a0 a2 a1 t) u = u := by
  intro t
  refine ext_inner_right ℝ fun w => ?_
  rw [H6];have g9 : Tendsto (fun m => ⟪A5 n (d (χ m)) a3, A5 n (A8 a0 a2 a1 t)⁻¹ w⟫_ℝ) atTop (𝓝 ⟪u, A5 n (A8 a0 a2 a1 t)⁻¹ w⟫_ℝ) := a8 _;have h2 : Tendsto (fun m => ⟪A5 n (d (χ m)) a3, w⟫_ℝ) atTop (𝓝 ⟪u, w⟫_ℝ) := a8 w
  have c9 : Tendsto (fun m => (d (χ m))⁻¹ * A8 a0 a2 a1 t * d (χ m))
      atTop (𝓝 1) := by
    have g6 : ∀ m, (d (χ m))⁻¹ * A8 a0 a2 a1 t * d (χ m) = A8 a0 a2 a1 (t * (a (ψ (χ m)) a2 / a (ψ (χ m)) a0)) := fun m => by
      rw [F3];congr 1; ring
    simp_rw [g6];rw [<- H7 a0 a2 a1]
    exact ((G1 a0 a2 a1).tendsto 0).comp (by simpa using (c5.comp c3.tendsto_atTop).const_mul t)
  have d7 : Tendsto (fun m => ⟪A5 n (d (χ m)) a3, A5 n (A8 a0 a2 a1 t)⁻¹ w⟫_ℝ - ⟪A5 n (d (χ m)) a3, w⟫_ℝ) atTop (𝓝 0) := by
    have e5 : ∀ m, ⟪A5 n (d (χ m)) a3, A5 n (A8 a0 a2 a1 t)⁻¹ w⟫_ℝ -
       ⟪A5 n (d (χ m)) a3, w⟫_ℝ =
       ⟪A5 n (d (χ m)) (A5 n ((d (χ m))⁻¹ * A8 a0 a2 a1 t * d (χ m)) a3 - a3), w⟫_ℝ := fun m => by
      rw [<- H6, <- E6, map_sub, inner_sub_left];congr 2;simp only [a3, <- E6];congr 1;group
    simp_rw [e5]
    have f5 : Tendsto (fun m => ‖A5 n ((d (χ m))⁻¹ * A8 a0 a2 a1 t * d (χ m)) a3 - a3‖) atTop (𝓝 0) := by simpa [tendsto_iff_norm_sub_tendsto_zero] using (H0 a3).comp c9
    refine squeeze_zero_norm (fun m => ?_) (by simpa using f5.mul_const ‖w‖)
    calc
      ‖⟪A5 n (d (χ m)) (A5 n ((d (χ m))⁻¹ * A8 a0 a2 a1 t * d (χ m)) a3 - a3), w⟫_ℝ‖
         <= ‖A5 n (d (χ m)) (A5 n ((d (χ m))⁻¹ * A8 a0 a2 a1 t * d (χ m)) a3 - a3)‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ = ‖A5 n ((d (χ m))⁻¹ * A8 a0 a2 a1 t * d (χ m)) a3 - a3‖ * ‖w‖ := by rw [LinearIsometry.norm_map]
  have h0 := tendsto_nhds_unique (g9.sub h2) d7;linarith
 have b8 : ∀ (r : ℝ) (hr : 0 < r), A5 n (C1 a0 a2 a1 r hr.ne') u = u := by
  intro r hr
  have f6 : ∀ m : ℕ, ⟪A5 n (C1 a0 a2 a1 r hr.ne' * A8 a2 a0 a1.symm (r * (1 / ((m : ℝ) + 1)))) u, u⟫_ℝ = ⟪A5 n (A8 a2 a0 a1.symm (1 / ((m : ℝ) + 1))) u, u⟫_ℝ := by
    intro m
    have ht : (1 : ℝ) / ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [<- U9 a0 a2 a1 hr.ne' ht, E6, E6, b0, H6, P1, b0]
  have b9 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have b6 : Tendsto (fun m : ℕ => ⟪A5 n (C1 a0 a2 a1 r hr.ne' * A8 a2 a0 a1.symm (r * (1 / ((m : ℝ) + 1)))) u, u⟫_ℝ)
      atTop (𝓝 ⟪A5 n (C1 a0 a2 a1 r hr.ne') u, u⟫_ℝ) := by
    have f7 : Tendsto (fun m : ℕ => C1 a0 a2 a1 r hr.ne' * A8 a2 a0 a1.symm (r * (1 / ((m : ℝ) + 1))))
       atTop (𝓝 (C1 a0 a2 a1 r hr.ne')) := by
      have b1 : Tendsto (fun m : ℕ => A8 a2 a0 a1.symm (r * (1 / ((m : ℝ) + 1))))
         atTop (𝓝 1) := by
       rw [<- H7 a2 a0 a1.symm]
       exact ((G1 a2 a0 a1.symm).tendsto 0).comp (by simpa using b9.const_mul r)
      have d8 := ((continuous_const_mul (C1 a0 a2 a1 r hr.ne')).tendsto 1).comp b1;simpa only [Function.comp_def, mul_one] using d8
    exact ((continuous_id.inner continuous_const).tendsto _).comp (((E3 u).tendsto _).comp f7)
  have d9 : Tendsto (fun m : ℕ => ⟪A5 n (A8 a2 a0 a1.symm (1 / ((m : ℝ) + 1))) u, u⟫_ℝ)
      atTop (𝓝 ⟪u, u⟫_ℝ) := by
    have b1 : Tendsto (fun m : ℕ => A8 a2 a0 a1.symm (1 / ((m : ℝ) + 1)))
       atTop (𝓝 1) := by
      rw [<- H7 a2 a0 a1.symm];exact ((G1 a2 a0 a1.symm).tendsto 0).comp b9
    have f8 := (H0 u).comp b1;exact ((continuous_id.inner continuous_const).tendsto u).comp f8
  have e0 : ⟪A5 n (C1 a0 a2 a1 r hr.ne') u, u⟫_ℝ = ⟪u, u⟫_ℝ := by simp_rw [f6] at b6;exact tendsto_nhds_unique b6 d9
  have e6 : ‖A5 n (C1 a0 a2 a1 r hr.ne') u - u‖ ^ 2 = 0 := by rw [norm_sub_sq_real, LinearIsometry.norm_map, e0, real_inner_self_eq_norm_sq];ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp e6))
 let P : Subgroup (SLR n) :=
  { carrier := {g | A5 n g u = u}
    one_mem' := S1 n u
    mul_mem' := fun {a b} ha hb => by change A5 n (a * b) u = u; rw [E6, hb, ha]
    inv_mem' := fun {a} ha => by
      change A5 n a⁻¹ u = u;have h := congrArg (A5 n a⁻¹) ha;rw [<- E6, inv_mul_cancel, S1] at h
      exact h.symm }
 have b2 : ∀ (q : Fin n) (hq : a0 ≠ q) (t : ℝ), A8 a0 q hq t ∈ P := by
  intro q hq t;change A5 n (A8 a0 q hq t) u = u
  have c0 : ‖A5 n (A8 a0 q hq t) u - u‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    have c1 : Tendsto (fun m : ℕ => ‖A5 n ((C1 a0 a2 a1 ((m : ℝ) + 1) (by positivity))⁻¹ * A8 a0 q hq t * C1 a0 a2 a1 ((m : ℝ) + 1) (by positivity)) u - u‖)
       atTop (𝓝 0) := by
      have d0 : ∀ m : ℕ, (C1 a0 a2 a1 ((m : ℝ) + 1) (by positivity))⁻¹ * A8 a0 q hq t * C1 a0 a2 a1 ((m : ℝ) + 1) (by positivity) = A8 a0 q hq (((m : ℝ) + 1)⁻¹ * t * (if q = a2 then ((m : ℝ) + 1)⁻¹ else 1)) := by intro m;unfold C1;rw [F3];simp [hq.symm]
      simp_rw [d0]
      have e7 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹ * t * (if q = a2 then ((m : ℝ) + 1)⁻¹ else 1)) atTop (𝓝 0) := by
       have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat;exact h0.congr fun m => one_div _
       by_cases hqj : q = a2
       · simp only [hqj, ↓reduceIte];simpa using (h1.mul_const t).mul h1
       · simp only [hqj, ↓reduceIte, mul_one];simpa using h1.mul_const t
      have b1 : Tendsto (fun m : ℕ => A8 a0 q hq (((m : ℝ) + 1)⁻¹ * t * (if q = a2 then ((m : ℝ) + 1)⁻¹ else 1)))
         atTop (𝓝 1) := by
       rw [<- H7 a0 q hq];exact ((G1 a0 q hq).tendsto 0).comp e7
      simpa [tendsto_iff_norm_sub_tendsto_zero] using (H0 u).comp b1
    have c2 : ∀ m : ℕ, ‖A5 n ((C1 a0 a2 a1 ((m : ℝ) + 1) (by positivity))⁻¹ * A8 a0 q hq t * C1 a0 a2 a1 ((m : ℝ) + 1) (by positivity)) u - u‖ = ‖A5 n (A8 a0 q hq t) u - u‖ := by
      intro m
      have a7 : A5 n (C1 a0 a2 a1 ((m : ℝ) + 1) (by positivity)) u = u := b8 _ (by positivity)
      have a6 : A5 n (C1 a0 a2 a1 ((m : ℝ) + 1) (by positivity))⁻¹ u = u := P.inv_mem a7
      calc
       ‖A5 n ((C1 a0 a2 a1 ((m : ℝ) + 1) (by positivity))⁻¹ * A8 a0 q hq t * C1 a0 a2 a1 ((m : ℝ) + 1) (by positivity)) u - u‖
          = ‖A5 n (C1 a0 a2 a1 ((m : ℝ) + 1) (by positivity))⁻¹ (A5 n (A8 a0 q hq t) u - u)‖ := by rw [map_sub, a6, E6, E6, a7]
       _ = ‖A5 n (A8 a0 q hq t) u - u‖ := LinearIsometry.norm_map _ _
    simp_rw [c2] at c1;exact le_of_eq (tendsto_nhds_unique tendsto_const_nhds c1)
  exact sub_eq_zero.mp (norm_eq_zero.mp c0)
 have b3 : ∀ (p : Fin n) (hp : p ≠ a0) (t : ℝ), A8 p a0 hp t ∈ P := by
  intro p hp t;change A5 n (A8 p a0 hp t) u = u
  have c0 : ‖A5 n (A8 p a0 hp t) u - u‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    have c1 : Tendsto (fun m : ℕ => ‖A5 n ((C1 a0 a2 a1 (((m : ℝ) + 1)⁻¹) (by positivity))⁻¹ * A8 p a0 hp t * C1 a0 a2 a1 (((m : ℝ) + 1)⁻¹) (by positivity)) u - u‖)
       atTop (𝓝 0) := by
      have d0 : ∀ m : ℕ, (C1 a0 a2 a1 (((m : ℝ) + 1)⁻¹) (by positivity))⁻¹ * A8 p a0 hp t * C1 a0 a2 a1 (((m : ℝ) + 1)⁻¹) (by positivity) = A8 p a0 hp ((if p = a2 then ((m : ℝ) + 1)⁻¹ else 1) * t * ((m : ℝ) + 1)⁻¹) := by
       intro m;unfold C1;rw [F3]
       by_cases hpj : p = a2 <;> simp [hp, hpj, a1.symm]
      simp_rw [d0]
      have e7 : Tendsto (fun m : ℕ => (if p = a2 then ((m : ℝ) + 1)⁻¹ else 1) * t * ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
       have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat;exact h0.congr fun m => one_div _
       by_cases hpj : p = a2
       · simp only [hpj, ↓reduceIte];simpa using (h1.mul_const t).mul h1
       · simp only [hpj, ↓reduceIte, one_mul];simpa using h1.const_mul t
      have b1 : Tendsto (fun m : ℕ => A8 p a0 hp ((if p = a2 then ((m : ℝ) + 1)⁻¹ else 1) * t * ((m : ℝ) + 1)⁻¹))
         atTop (𝓝 1) := by
       rw [<- H7 p a0 hp];exact ((G1 p a0 hp).tendsto 0).comp e7
      simpa [tendsto_iff_norm_sub_tendsto_zero] using (H0 u).comp b1
    have c2 : ∀ m : ℕ, ‖A5 n ((C1 a0 a2 a1 (((m : ℝ) + 1)⁻¹) (by positivity))⁻¹ * A8 p a0 hp t * C1 a0 a2 a1 (((m : ℝ) + 1)⁻¹) (by positivity)) u - u‖ = ‖A5 n (A8 p a0 hp t) u - u‖ := by
      intro m
      have a7 : A5 n (C1 a0 a2 a1 (((m : ℝ) + 1)⁻¹) (by positivity)) u = u := b8 _ (by positivity)
      have a6 : A5 n (C1 a0 a2 a1 (((m : ℝ) + 1)⁻¹) (by positivity))⁻¹ u = u := P.inv_mem a7
      calc
       ‖A5 n ((C1 a0 a2 a1 (((m : ℝ) + 1)⁻¹) (by positivity))⁻¹ * A8 p a0 hp t * C1 a0 a2 a1 (((m : ℝ) + 1)⁻¹) (by positivity)) u - u‖
          = ‖A5 n (C1 a0 a2 a1 (((m : ℝ) + 1)⁻¹) (by positivity))⁻¹ (A5 n (A8 p a0 hp t) u - u)‖ := by rw [map_sub, a6, E6, E6, a7]
       _ = ‖A5 n (A8 p a0 hp t) u - u‖ := LinearIsometry.norm_map _ _
    simp_rw [c2] at c1;exact le_of_eq (tendsto_nhds_unique tendsto_const_nhds c1)
  exact sub_eq_zero.mp (norm_eq_zero.mp c0)
 have d1 : ∀ (p q : Fin n) (hpq : p ≠ q) (t : ℝ), A8 p q hpq t ∈ P := by
  intro p q hpq t
  by_cases hpi : p = a0
  · subst hpi; exact b2 q hpq t
  · by_cases hqi : q = a0
    · subst hqi; exact b3 p hpq t
    · rw [<- S7 hpi (Ne.symm hqi) hpq t];exact P.mul_mem (P.mul_mem (P.mul_mem (b3 p hpi 1) (b2 q (Ne.symm hqi) t)) (P.inv_mem (b3 p hpi 1))) (P.inv_mem (b2 q (Ne.symm hqi) t))
 have e8 : ∀ g : SLR n, A5 n g u = u := U2 P d1;exact g8 (J6 u e8 g4)
lemma O2 {n : ℕ} (u X : M0 n) :
  A3 (u * X) <= (1 + A3 (u - 1)) * A3 X := by
 have a0 : u * X = X + (u - 1) * X := by rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
 calc
  A3 (u * X) = A3 (X + (u - 1) * X) := by rw [a0]
  _ <= A3 X + A3 ((u - 1) * X) := I9 _ _
  _ <= A3 X + A3 (u - 1) * A3 X := add_le_add_right (K6 _ _) _
  _ = (1 + A3 (u - 1)) * A3 X := by ring
lemma N0 {n : ℕ} (X v : M0 n) :
  A3 (X * v) <= (1 + A3 (v - 1)) * A3 X := by
 have a0 : X * v = X + X * (v - 1) := by rw [Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]
 calc
  A3 (X * v) = A3 (X + X * (v - 1)) := by rw [a0]
  _ <= A3 X + A3 (X * (v - 1)) := I9 _ _
  _ <= A3 X + A3 X * A3 (v - 1) := add_le_add_right (K6 _ _) _
  _ = (1 + A3 (v - 1)) * A3 X := by ring
def L0 {n : ℕ} (H : SLR n) (δ : ℝ) : Set (SLR n) := D8 n ∩
 {u : SLR n | A3 (u.1 - 1) < δ /\ A3 ((u⁻¹).1 - 1) < δ ∧
  A3 ((H⁻¹ * u * H).1 - 1) < δ /\ A3 ((H⁻¹ * u⁻¹ * H).1 - 1) < δ}
lemma S8 {n : ℕ} (H : SLR n) (δ : ℝ) : IsOpen (L0 H δ) := by
 unfold L0;have a0 : Continuous (fun u : SLR n => u.1) := (B1 n).continuous;have h1 : Continuous (fun u : SLR n => A3 (u.1 - 1)) := E1.comp (a0.sub continuous_const);have h2 : Continuous (fun u : SLR n => A3 ((u⁻¹).1 - 1)) := E1.comp ((a0.comp continuous_inv).sub continuous_const)
 have h3 : Continuous (fun u : SLR n => A3 ((H⁻¹ * u * H).1 - 1)) := E1.comp ((a0.comp ((continuous_mul_const H).comp (continuous_const_mul H⁻¹))).sub continuous_const)
 have h4 : Continuous (fun u : SLR n => A3 ((H⁻¹ * u⁻¹ * H).1 - 1)) := E1.comp ((a0.comp ((continuous_mul_const H).comp ((continuous_const_mul H⁻¹).comp continuous_inv))).sub continuous_const)
 exact (J1 n).inter ((isOpen_lt h1 continuous_const).inter ((isOpen_lt h2 continuous_const).inter ((isOpen_lt h3 continuous_const).inter (isOpen_lt h4 continuous_const))))
lemma V8 {n : ℕ} (H : SLR n) {δ : ℝ} (hδ : 0 < δ) : (1 : SLR n) ∈ L0 H δ := by
 have h0 : A3 ((1 : M0 n) - 1) = 0 := by rw [sub_self, A3, A6]; simp
 refine ⟨K3 n, ?_, ?_, ?_, ?_⟩
 · change A3 ((1 : M0 n) - 1) < δ; rwa [h0]
 · rw [inv_one]; change A3 ((1 : M0 n) - 1) < δ; rwa [h0]
 · simp only [mul_one, inv_mul_cancel];change A3 ((1 : M0 n) - 1) < δ; rwa [h0]
 · simp only [inv_one, mul_one, inv_mul_cancel];change A3 ((1 : M0 n) - 1) < δ; rwa [h0]
lemma Q4 {n : ℕ} [NeZero n] (H : SLR n) {δ : ℝ} (hδ : 0 < δ) :
  0 < A0 n (L0 H δ) /\ A0 n (L0 H δ) < ⊤ := by
 refine ⟨(S8 H δ).measure_pos (A0 n) ⟨1, V8 H hδ⟩, ?_⟩
 have a0 : L0 H δ ⊆ D1 (Real.sqrt (n : ℝ) + δ) := by
  intro u hu;change A3 u.1 <= Real.sqrt (n : ℝ) + δ
  have h1 : A3 (1 : M0 n) = Real.sqrt (n : ℝ) := by rw [A3]; congr 1; unfold A6; simp [Matrix.one_apply]
  have a1 : u.1 = 1 + (u.1 - 1) := by abel
  calc
   A3 u.1 = A3 (1 + (u.1 - 1)) := by rw [<- a1]
   _ <= A3 (1 : M0 n) + A3 (u.1 - 1) := I9 _ _
   _ <= Real.sqrt (n : ℝ) + δ := by rw [h1]; linarith [hu.2.1]
 exact lt_of_le_of_lt (measure_mono a0) (E0 _).measure_lt_top
lemma O3 {n : ℕ} {H : SLR n} {δ : ℝ} (hδ : 0 < δ)
   {y u g : SLR n} (hy : y ∈ L0 H δ) (hu : u ∈ L0 H δ) :
   A3 (y * g * u⁻¹ * H).1 <= (1 + δ) ^ 2 * A3 (g * H).1 ∧
   A3 (g * H).1 <= (1 + δ) ^ 2 * A3 (y * g * u⁻¹ * H).1 := by
 have a0 : 0 <= 1 + δ := by linarith
 have a3 : 0 <= A3 (g * H).1 := Real.sqrt_nonneg _;have a4 : 0 <= A3 (y * g * u⁻¹ * H).1 := Real.sqrt_nonneg _;constructor
 · have a1 : (y * g * u⁻¹ * H).1 = y.1 * ((g * H).1 * (H⁻¹ * u⁻¹ * H).1) := by
    have a2 : y * g * u⁻¹ * H = y * ((g * H) * (H⁻¹ * u⁻¹ * H)) := by group
    rw [a2, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
   rw [a1]
   calc
    A3 (y.1 * ((g * H).1 * (H⁻¹ * u⁻¹ * H).1))
     <= (1 + A3 (y.1 - 1)) * A3 ((g * H).1 * (H⁻¹ * u⁻¹ * H).1) := O2 _ _
    _ <= (1 + δ) * ((1 + A3 ((H⁻¹ * u⁻¹ * H).1 - 1)) * A3 (g * H).1) := mul_le_mul (by linarith [hy.2.1]) (N0 _ _) (Real.sqrt_nonneg _) a0
    _ <= (1 + δ) * ((1 + δ) * A3 (g * H).1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [hu.2.2.2.2]) a3) a0
    _ = (1 + δ) ^ 2 * A3 (g * H).1 := by ring
 · have a1 : (g * H).1 = (y⁻¹).1 * ((y * g * u⁻¹ * H).1 * (H⁻¹ * u * H).1) := by
    have a2 : g * H = y⁻¹ * ((y * g * u⁻¹ * H) * (H⁻¹ * u * H)) := by group
    rw [a2, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
   rw [a1]
   calc
    A3 ((y⁻¹).1 * ((y * g * u⁻¹ * H).1 * (H⁻¹ * u * H).1))
     <= (1 + A3 ((y⁻¹).1 - 1)) * A3 ((y * g * u⁻¹ * H).1 * (H⁻¹ * u * H).1) := O2 _ _
    _ <= (1 + δ) * ((1 + A3 ((H⁻¹ * u * H).1 - 1)) * A3 (y * g * u⁻¹ * H).1) := mul_le_mul (by linarith [hy.2.2.1]) (N0 _ _) (Real.sqrt_nonneg _) a0
    _ <= (1 + δ) * ((1 + δ) * A3 (y * g * u⁻¹ * H).1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [hu.2.2.2.1]) a4) a0
    _ = (1 + δ) ^ 2 * A3 (y * g * u⁻¹ * H).1 := by ring
def B7 {n : ℕ} (H : SLR n) (S : ℝ) : Set (SLR n) :=
 {g : SLR n | A3 (g * H).1 <= S}
lemma D7 {n : ℕ} (H : SLR n) (S : ℝ) : IsCompact (B7 H S) := by
 have a0 : B7 H S = (fun g : SLR n => g * H⁻¹) '' D1 S := by
  ext g;simp only [B7, D1, Set.mem_image]
  exact ⟨fun h => ⟨g * H, h, by simp⟩, fun ⟨x, hx, hxg⟩ => by subst hxg; change A3 ((x * H⁻¹) * H).1 <= S; rw [inv_mul_cancel_right]; exact hx⟩
 rw [a0];exact (E0 S).image (continuous_mul_const H⁻¹)
lemma Q6 {n : ℕ} (H : SLR n) (S : ℝ) :
  A0 n (B7 H S) = A0 n (D1 S) := by
 have a0 : B7 H S = (fun g : SLR n => g * H) ⁻¹' D1 S := rfl;rw [a0, <- Measure.map_apply (continuous_mul_const H).measurable (E0 S).measurableSet, D0 H]
set_option maxHeartbeats 600000 in
theorem V0 {n : ℕ} (hn : 2 <= n) (H : SLR n) :
  Tendsto (fun R : ℝ => (I7 H R : ℝ) / R ^ (n * (n - 1))) atTop (𝓝 (Real.pi ^ ((n : ℝ) ^ 2 / 2) / (Real.Gamma ((n : ℝ) / 2) * Real.Gamma (((n * (n - 1) : ℕ) : ℝ) / 2 + 1) * ∏ j ∈ Finset.Icc 2 n, (riemannZeta (j : ℂ)).re))) := by
 have l0 : 1 <= n := by omega
 have : NeZero n := ⟨by omega⟩
 set a4 : ℝ := Real.pi ^ ((n : ℝ) ^ 2 / 2) / (Real.Gamma ((n : ℝ) / 2) * Real.Gamma (((n * (n - 1) : ℕ) : ℝ) / 2 + 1));set Vn : ℝ := (A0 n (A2 n)).toReal;have c8 : 0 < A0 n (A2 n) := E8;have c1 : A0 n (A2 n) < ⊤ := C3 n l0
 have a6 : 0 < Vn := ENNReal.toReal_pos c8.ne' c1.ne;have i7 : Vn = ∏ j ∈ Finset.Icc 2 n, (riemannZeta (j : ℂ)).re := M9 n l0
 have e7 : Real.pi ^ ((n : ℝ) ^ 2 / 2) / (Real.Gamma ((n : ℝ) / 2) * Real.Gamma (((n * (n - 1) : ℕ) : ℝ) / 2 + 1) * ∏ j ∈ Finset.Icc 2 n, (riemannZeta (j : ℂ)).re) = a4 / Vn := by rw [<- i7]; simp only [a4]; ring
 rw [e7]
 have l1 : 0 <= a4 := by
  have h1 : 0 < Real.pi ^ ((n : ℝ) ^ 2 / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have h2 : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < Real.Gamma (((n * (n - 1) : ℕ) : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  exact (div_pos h1 (mul_pos h2 h3)).le
 have c2 : Tendsto (fun S : ℝ => (A0 n (D1 S)).toReal / S ^ (n * (n - 1)))
   atTop (𝓝 a4) := P5 hn
 have f2 : ∀ δ : ℝ, 0 < δ →
   ∃ (I : ℝ -> ℝ), (∀ R : ℝ, I (R / (1 + δ) ^ 2) <= (I7 H R : ℝ) /\ (I7 H R : ℝ) <= I ((1 + δ) ^ 2 * R)) /\ Tendsto (fun S : ℝ => I S / S ^ (n * (n - 1))) atTop (𝓝 (a4 / Vn)) := by
  intro δ hδ;let Ω : Set (SLR n) := L0 H δ;have g1 : IsOpen Ω := S8 H δ;have a2 : MeasurableSet Ω := g1.measurableSet;obtain ⟨a5, b6⟩ := Q4 H hδ;set e5 : ℝ := (A0 n Ω).toReal;have g2 : 0 < e5 := ENNReal.toReal_pos a5.ne' b6.ne
  let a1 : SLR n -> U0 := fun x => (A0 n Ω)⁻¹ * ∑' γ : SLZ n, Set.indicator Ω (fun _ => (1 : U0)) (x * A1 γ);have c0 : Measurable a1 := measurable_const.mul (Measurable.tsum fun γ => (measurable_const.indicator a2).comp (continuous_mul_const _).measurable)
  have c9 : ∀ x : SLR n, a1 x <= (A0 n Ω)⁻¹ := by
   intro x
   by_cases hex : ∃ b9 : SLZ n, x * A1 b9 ∈ Ω
   · obtain ⟨b9, f8⟩ := hex
     have c5 : (∑' γ : SLZ n, Set.indicator Ω (fun _ => (1 : U0)) (x * A1 γ)) = 1 := by
       rw [tsum_eq_single b9]
       · simp [Set.indicator_of_mem f8]
       · intro γ f7
         have d3 : x * A1 γ ∉ Ω := by
           intro b1
           have l2 : (x * A1 b9) * A1 (b9⁻¹ * γ) = x * A1 γ := by rw [map_mul, map_inv, <- mul_assoc, mul_assoc x, mul_inv_cancel, mul_one]
           have h1 := I1 f8.1 b1.1 l2
           have := congrArg (b9 * ·) h1
           exact f7 (by simpa [<- mul_assoc] using this)
         simp [Set.indicator_of_notMem d3]
     simp [a1, c5]
   · have c5 : (∑' γ : SLZ n, Set.indicator Ω (fun _ => (1 : U0)) (x * A1 γ)) = 0 := by
       rw [ENNReal.tsum_eq_zero];intro γ;have d3 : x * A1 γ ∉ Ω := fun hm => hex ⟨γ, hm⟩;simp [Set.indicator_of_notMem d3]
     simp [a1, c5]
  have c3 : ∀ (x : SLR n) (δz : SLZ n), a1 (x * A1 δz) = a1 x := by
   intro x δz;simp only [a1];congr 1
   have i8 : ∀ γ : SLZ n, x * A1 δz * A1 γ = x * A1 (δz * γ) := fun γ => by
     rw [map_mul, mul_assoc]
   simp_rw [i8];exact (Equiv.mulLeft δz).tsum_eq (fun γ => Set.indicator Ω (fun _ => (1 : U0)) (x * A1 γ))
  let b0 : SLR n -> ℝ := fun x => (a1 x).toReal;have b2 : Measurable b0 := c0.ennreal_toReal;have a7 : ∀ x : SLR n, 0 <= b0 x := fun _ => ENNReal.toReal_nonneg
  have c6 : ∀ x : SLR n, ‖b0 x‖ <= e5⁻¹ := fun x => by
   rw [Real.norm_eq_abs, abs_of_nonneg (a7 x)];have h6 : (A0 n Ω)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr a5.ne'
   calc
     (a1 x).toReal <= ((A0 n Ω)⁻¹).toReal := ENNReal.toReal_mono h6 (c9 x)
     _ = e5⁻¹ := ENNReal.toReal_inv _
  have b3 : ∀ x : SLR n, ENNReal.ofReal (b0 x) = a1 x := fun x => ENNReal.ofReal_toReal (lt_of_le_of_lt (c9 x) (ENNReal.inv_lt_top.mpr a5)).ne;have a9 : MemLp b0 2 (A4 n) := MemLp.of_bound b2.aestronglyMeasurable e5⁻¹ (Filter.Eventually.of_forall c6);let a3 : Lp ℝ 2 (A4 n) := a9.toLp b0
  have d4 : ∫ x : SLR n, a3 x ∂(A4 n) = Vn⁻¹ := by
   rw [integral_congr_ae (MemLp.coeFn_toLp a9)];rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall a7) b2.aestronglyMeasurable];simp_rw [b3]
   have k0 : ∫⁻ x : SLR n, a1 x ∂(A4 n) = (A0 n (A2 n))⁻¹ := by
     simp only [A4, lintegral_smul_measure, smul_eq_mul]
     have h7 : ∫⁻ x in A2 n, a1 x ∂(A0 n) = 1 := by
       have b7 : Measurable (fun x : SLR n => ∑' γ : SLZ n, Set.indicator Ω (fun _ => (1 : U0)) (x * A1 γ)) := Measurable.tsum fun γ => (measurable_const.indicator a2).comp (continuous_mul_const _).measurable;simp only [a1]
       rw [lintegral_const_mul _ b7, <- D4 (measurable_const.indicator a2), lintegral_indicator a2, lintegral_const, one_mul, Measure.restrict_apply_univ];exact ENNReal.inv_mul_cancel a5.ne' b6.ne
     rw [h7, mul_one]
   rw [k0, ENNReal.toReal_inv]
  let I : ℝ -> ℝ := fun S => Vn * ∫ g in B7 H S, ⟪A5 n g a3, a3⟫_ℝ ∂(A0 n)
  have d0 : ∀ g : SLR n, 0 <= ⟪A5 n g a3, a3⟫_ℝ := by
   intro g;rw [L2.inner_def]
   refine integral_nonneg_of_ae ?_
   filter_upwards [F7 n g a3, (C0 n g⁻¹).quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp a9), MemLp.coeFn_toLp a9] with x hx1 hx2 hx3
   simp only [Function.comp_apply, RCLike.inner_apply, conj_trivial] at hx1 hx2 hx3 ⊢;rw [hx1, hx2, hx3];exact mul_nonneg (a7 _) (a7 _)
  have d2 : ∀ g : SLR n, ENNReal.ofReal ⟪A5 n g a3, a3⟫_ℝ = (A0 n (A2 n))⁻¹ * (A0 n Ω)⁻¹ * (A0 n Ω)⁻¹ * ∑' γ : SLZ n, ∫⁻ y in Ω, Set.indicator Ω (fun _ => (1 : U0)) (g⁻¹ * y * A1 γ) ∂(A0 n) := by
   intro g
   have h1 : ⟪A5 n g a3, a3⟫_ℝ = ∫ x : SLR n, b0 (g⁻¹ * x) * b0 x ∂(A4 n) := by
     rw [L2.inner_def]
     refine integral_congr_ae ?_
     filter_upwards [F7 n g a3, (C0 n g⁻¹).quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp a9), MemLp.coeFn_toLp a9] with x hx1 hx2 hx3
     simp only [Function.comp_apply, RCLike.inner_apply, conj_trivial, J3] at hx1 hx2 hx3 ⊢;rw [hx1, hx2, hx3, mul_comm];congr 1;simp only [b0, E9, c3]
   have e8 : Measurable (fun x : SLR n => b0 (g⁻¹ * x) * b0 x) := (b2.comp (continuous_const_mul g⁻¹).measurable).mul b2
   have f3 : Integrable (fun x : SLR n => b0 (g⁻¹ * x) * b0 x) (A4 n) := by
     refine Integrable.of_bound e8.aestronglyMeasurable (e5⁻¹ * e5⁻¹) (Filter.Eventually.of_forall fun x => ?_)
     rw [norm_mul];exact mul_le_mul (c6 _) (c6 _) (norm_nonneg _) (inv_nonneg.mpr g2.le)
   rw [h1, ofReal_integral_eq_lintegral_ofReal f3 (Filter.Eventually.of_forall fun x => mul_nonneg (a7 _) (a7 _))]
   have d5 : ∀ x : SLR n, ENNReal.ofReal (b0 (g⁻¹ * x) * b0 x) = a1 (g⁻¹ * x) * a1 x := fun x => by
     rw [ENNReal.ofReal_mul (a7 _), b3, b3]
   simp_rw [d5];simp only [A4, lintegral_smul_measure, smul_eq_mul]
   have l3 : ∫⁻ x in A2 n, a1 (g⁻¹ * x) * a1 x ∂(A0 n) = (A0 n Ω)⁻¹ * ∫⁻ y in Ω, a1 (g⁻¹ * y) ∂(A0 n) := by
     have l4 : ∀ x : SLR n, a1 (g⁻¹ * x) * a1 x = (A0 n Ω)⁻¹ * ∑' γ : SLZ n, a1 (g⁻¹ * (x * A1 γ)) * Set.indicator Ω (fun _ => (1 : U0)) (x * A1 γ) := by
       intro x
       calc
         a1 (g⁻¹ * x) * a1 x
            = (A0 n Ω)⁻¹ * (a1 (g⁻¹ * x) * ∑' γ : SLZ n, Set.indicator Ω (fun _ => (1 : U0)) (x * A1 γ)) := by simp only [a1]; ring
         _ = (A0 n Ω)⁻¹ * ∑' γ : SLZ n, a1 (g⁻¹ * x) * Set.indicator Ω (fun _ => (1 : U0)) (x * A1 γ) := by rw [ENNReal.tsum_mul_left]
         _ = _ := by
             congr 1
             refine tsum_congr fun γ => ?_
             rw [<- mul_assoc, c3]
     simp_rw [l4];have e6 : Measurable (fun y : SLR n => a1 (g⁻¹ * y) * Set.indicator Ω (fun _ => (1 : U0)) y) := (c0.comp (continuous_const_mul g⁻¹).measurable).mul (measurable_const.indicator a2)
     have b7 : Measurable (fun x : SLR n => ∑' γ : SLZ n, a1 (g⁻¹ * (x * A1 γ)) * Set.indicator Ω (fun _ => (1 : U0)) (x * A1 γ)) := Measurable.tsum fun γ => e6.comp (continuous_mul_const _).measurable;rw [lintegral_const_mul _ b7, <- D4 e6];congr 1
     have l5 : (fun y : SLR n => a1 (g⁻¹ * y) * Set.indicator Ω (fun _ => (1 : U0)) y) = Set.indicator Ω (fun y => a1 (g⁻¹ * y)) := by
       ext y; by_cases hy : y ∈ Ω <;> simp [hy]
     rw [l5, lintegral_indicator a2]
   rw [l3];have e9 : Measurable (fun y : SLR n => ∑' γ : SLZ n, Set.indicator Ω (fun _ => (1 : U0)) (g⁻¹ * y * A1 γ)) := Measurable.tsum fun γ => (measurable_const.indicator a2).comp ((continuous_mul_const _).comp (continuous_const_mul g⁻¹)).measurable;simp only [a1]
   rw [lintegral_const_mul _ e9, lintegral_tsum (f := fun (γ : SLZ n) (y : SLR n) => Set.indicator Ω (fun _ => (1 : U0)) (g⁻¹ * y * A1 γ)) (fun γ => ((measurable_const.indicator a2).comp ((continuous_mul_const _).comp (continuous_const_mul g⁻¹)).measurable).aemeasurable)]
   ring
  have d1 : ∀ S : ℝ, ENNReal.ofReal (I S) = (A0 n Ω)⁻¹ * (A0 n Ω)⁻¹ * ∑' γ : SLZ n, ∫⁻ y in Ω, ∫⁻ u in Ω, Set.indicator (B7 H S) (fun _ => (1 : U0)) (y * A1 γ * u⁻¹) ∂(A0 n) ∂(A0 n) := by
   intro S;have g3 : Continuous (fun g : SLR n => ⟪A5 n g a3, a3⟫_ℝ) := (E3 a3).inner continuous_const;have h8 : IntegrableOn (fun g : SLR n => ⟪A5 n g a3, a3⟫_ℝ) (B7 H S) (A0 n) := g3.continuousOn.integrableOn_compact (D7 H S);simp only [I]
   rw [ENNReal.ofReal_mul a6.le, ENNReal.ofReal_toReal c1.ne, ofReal_integral_eq_lintegral_ofReal h8 (Filter.Eventually.of_forall d0)];simp_rw [d2]
   have f4 : Measurable (fun g : SLR n => ∑' γ : SLZ n, ∫⁻ y in Ω, Set.indicator Ω (fun _ => (1 : U0)) (g⁻¹ * y * A1 γ) ∂(A0 n)) := by
     refine Measurable.tsum fun γ => ?_
     have c4 : Measurable (fun p : SLR n × SLR n => Set.indicator Ω (fun _ => (1 : U0)) (p.1⁻¹ * p.2 * A1 γ)) := (measurable_const.indicator a2).comp (((continuous_inv.comp continuous_fst).mul continuous_snd).mul continuous_const).measurable;exact Measurable.lintegral_prod_right' c4
   rw [lintegral_const_mul _ f4, <- mul_assoc, <- mul_assoc, <- mul_assoc, ENNReal.mul_inv_cancel c8.ne' c1.ne, one_mul];congr 1
   rw [lintegral_tsum (f := fun (γ : SLZ n) (g : SLR n) => ∫⁻ y in Ω, Set.indicator Ω (fun _ => (1 : U0)) (g⁻¹ * y * A1 γ) ∂(A0 n))]
   · refine tsum_congr fun γ => ?_
     have c4 : Measurable (fun p : SLR n × SLR n => Set.indicator Ω (fun _ => (1 : U0)) (p.1⁻¹ * p.2 * A1 γ)) := (measurable_const.indicator a2).comp (((continuous_inv.comp continuous_fst).mul continuous_snd).mul continuous_const).measurable
     rw [lintegral_lintegral_swap (f := fun g y => Set.indicator Ω (fun _ => (1 : U0)) (g⁻¹ * y * A1 γ)) c4.aemeasurable]
     refine setLIntegral_congr_fun a2 fun y _ => ?_
     let c : SLR n := y * A1 γ
     let ψ : SLR n ≃ᵐ SLR n :=
       { toFun := fun g => g⁻¹ * c
         invFun := fun u => c * u⁻¹
         left_inv := fun g => by simp [c]; group
         right_inv := fun u => by simp [c]; group
         measurable_toFun := ((continuous_mul_const c).comp continuous_inv).measurable
         measurable_invFun := ((continuous_const_mul c).comp continuous_inv).measurable }
     have h9 : MeasurePreserving (fun g : SLR n => g⁻¹) (A0 n) (A0 n) := ⟨continuous_inv.measurable, L3 n⟩;have k1 : MeasurePreserving (fun g : SLR n => g * c) (A0 n) (A0 n) := ⟨(continuous_mul_const c).measurable, D0 c⟩;have i9 : MeasurePreserving ψ (A0 n) (A0 n) := k1.comp h9
     have i0 : (∫⁻ g in B7 H S, Set.indicator Ω (fun _ => (1 : U0)) (ψ g) ∂(A0 n)) = ∫⁻ u in Ω, Set.indicator (B7 H S) (fun _ => (1 : U0)) (ψ.symm u) ∂(A0 n) := by
       rw [<- lintegral_indicator (D7 H S).measurableSet, <- lintegral_indicator a2];have h1 := i9.lintegral_comp (f := fun u => Set.indicator Ω (fun _ => (1 : U0)) u * Set.indicator (B7 H S) (fun _ => (1 : U0)) (ψ.symm u)) ((measurable_const.indicator a2).mul ((measurable_const.indicator (D7 H S).measurableSet).comp ψ.symm.measurable))
       have hL : (fun g : SLR n => Set.indicator (B7 H S) (fun g => Set.indicator Ω (fun _ => (1 : U0)) (ψ g)) g) = fun g => Set.indicator Ω (fun _ => (1 : U0)) (ψ g) * Set.indicator (B7 H S) (fun _ => (1 : U0)) (ψ.symm (ψ g)) := by
         ext g; rw [ψ.symm_apply_apply]
         by_cases hg : g ∈ B7 H S <;> by_cases hψ : ψ g ∈ Ω <;> simp [hg, hψ]
       have hR : (fun u : SLR n => Set.indicator Ω (fun u => Set.indicator (B7 H S) (fun _ => (1 : U0)) (ψ.symm u)) u) = fun u => Set.indicator Ω (fun _ => (1 : U0)) u * Set.indicator (B7 H S) (fun _ => (1 : U0)) (ψ.symm u) := by
         ext u; by_cases hu : u ∈ Ω <;> by_cases hψ : ψ.symm u ∈ B7 H S <;> simp [hu, hψ]
       rw [hL, hR];exact h1
     simpa only [ψ, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, MeasurableEquiv.symm_mk, Equiv.coe_fn_symm_mk, c, mul_assoc] using i0
   · intro γ;have c4 : Measurable (fun p : SLR n × SLR n => Set.indicator Ω (fun _ => (1 : U0)) (p.1⁻¹ * p.2 * A1 γ)) := (measurable_const.indicator a2).comp (((continuous_inv.comp continuous_fst).mul continuous_snd).mul continuous_const).measurable;exact (Measurable.lintegral_prod_right' c4).aemeasurable
  have i1 : ∀ R : ℝ, I (R / (1 + δ) ^ 2) <= (I7 H R : ℝ) /\ (I7 H R : ℝ) <= I ((1 + δ) ^ 2 * R) := by
   intro R
   have d6 : (I7 H R : U0) = ∑' γ : SLZ n, Set.indicator (B7 H R) (fun _ => (1 : U0)) (A1 γ) := by
     have d7 := P2 H R;unfold I7;rw [Set.ncard_eq_toFinset_card _ d7]
     rw [tsum_eq_sum (s := d7.toFinset)]
     · have h1 : ∀ γ ∈ d7.toFinset, Set.indicator (B7 H R) (fun _ => (1 : U0)) (A1 γ) = 1 := fun γ hγ => by
         have b1 : A1 γ ∈ B7 H R := d7.mem_toFinset.mp hγ;simp [Set.indicator_of_mem b1]
       rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
     · intro γ hγ;have d3 : A1 γ ∉ B7 H R := fun hm => hγ (d7.mem_toFinset.mpr hm);simp [Set.indicator_of_notMem d3]
   have k2 : ∀ S : ℝ, 0 <= I S := fun S => mul_nonneg a6.le (setIntegral_nonneg (D7 H S).measurableSet fun g _ => d0 g);constructor
   ·
     rw [<- ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _), ENNReal.ofReal_natCast, d1 (R / (1 + δ) ^ 2), d6];rw [<- ENNReal.tsum_mul_left]
     refine ENNReal.tsum_le_tsum fun γ => ?_
     have j0 : ∀ y ∈ Ω, ∀ u ∈ Ω, Set.indicator (B7 H (R / (1 + δ) ^ 2)) (fun _ => (1 : U0)) (y * A1 γ * u⁻¹) <= Set.indicator (B7 H R) (fun _ => (1 : U0)) (A1 γ) := by
       intro y hy u hu
       by_cases b1 : y * A1 γ * u⁻¹ ∈ B7 H (R / (1 + δ) ^ 2)
       · have b4 : A1 γ ∈ B7 H R := by
           change A3 (A1 γ * H).1 <= R;have j1 := (O3 hδ hy hu (g := A1 γ)).2;have j2 : A3 (y * A1 γ * u⁻¹ * H).1 <= R / (1 + δ) ^ 2 := b1
           have h4 : (0 : ℝ) < (1 + δ) ^ 2 := by positivity
           calc
            A3 (A1 γ * H).1
              <= (1 + δ) ^ 2 * A3 (y * A1 γ * u⁻¹ * H).1 := j1
            _ <= (1 + δ) ^ 2 * (R / (1 + δ) ^ 2) := mul_le_mul_of_nonneg_left j2 h4.le
            _ = R := mul_div_cancel₀ R h4.ne'
         simp [Set.indicator_of_mem b1, Set.indicator_of_mem b4]
       · simp [Set.indicator_of_notMem b1]
     have c7 : (∫⁻ y in Ω, ∫⁻ u in Ω, Set.indicator (B7 H (R / (1 + δ) ^ 2)) (fun _ => (1 : U0)) (y * A1 γ * u⁻¹) ∂(A0 n) ∂(A0 n)) <= A0 n Ω * A0 n Ω * Set.indicator (B7 H R) (fun _ => (1 : U0)) (A1 γ) := by
       calc
         _ <= ∫⁻ _y in Ω, ∫⁻ _u in Ω, Set.indicator (B7 H R) (fun _ => (1 : U0)) (A1 γ) ∂(A0 n) ∂(A0 n) := setLIntegral_mono' a2 fun y hy => setLIntegral_mono' a2 fun u hu => j0 y hy u hu
         _ = _ := by simp only [lintegral_const, Measure.restrict_apply_univ];ring
     calc
       (A0 n Ω)⁻¹ * (A0 n Ω)⁻¹ * (∫⁻ y in Ω, ∫⁻ u in Ω, Set.indicator (B7 H (R / (1 + δ) ^ 2)) (fun _ => (1 : U0)) (y * A1 γ * u⁻¹) ∂(A0 n) ∂(A0 n))
           <= (A0 n Ω)⁻¹ * (A0 n Ω)⁻¹ * (A0 n Ω * A0 n Ω * Set.indicator (B7 H R) (fun _ => (1 : U0)) (A1 γ)) := mul_le_mul_of_nonneg_left c7 zero_le
       _ = Set.indicator (B7 H R) (fun _ => (1 : U0)) (A1 γ) := by
            have g4 : (A0 n Ω)⁻¹ * A0 n Ω = 1 := ENNReal.inv_mul_cancel a5.ne' b6.ne
            calc
             (A0 n Ω)⁻¹ * (A0 n Ω)⁻¹ * (A0 n Ω * A0 n Ω * Set.indicator (B7 H R) (fun _ => (1 : U0)) (A1 γ))
               = ((A0 n Ω)⁻¹ * A0 n Ω) * ((A0 n Ω)⁻¹ * A0 n Ω) * Set.indicator (B7 H R) (fun _ => (1 : U0)) (A1 γ) := by ring
             _ = _ := by rw [g4, one_mul, one_mul]
   ·
     rw [<- ENNReal.ofReal_le_ofReal_iff (k2 _), ENNReal.ofReal_natCast, d1 ((1 + δ) ^ 2 * R), d6];rw [<- ENNReal.tsum_mul_left]
     refine ENNReal.tsum_le_tsum fun γ => ?_
     have j0 : ∀ y ∈ Ω, ∀ u ∈ Ω, Set.indicator (B7 H R) (fun _ => (1 : U0)) (A1 γ) <= Set.indicator (B7 H ((1 + δ) ^ 2 * R)) (fun _ => (1 : U0)) (y * A1 γ * u⁻¹) := by
       intro y hy u hu
       by_cases b4 : A1 γ ∈ B7 H R
       · have b1 : y * A1 γ * u⁻¹ ∈ B7 H ((1 + δ) ^ 2 * R) := by
           change A3 (y * A1 γ * u⁻¹ * H).1 <= (1 + δ) ^ 2 * R;have j1 := (O3 hδ hy hu (g := A1 γ)).1;have j2 : A3 (A1 γ * H).1 <= R := b4
           exact j1.trans (mul_le_mul_of_nonneg_left j2 (by positivity))
         simp [Set.indicator_of_mem b4, Set.indicator_of_mem b1]
       · simp [Set.indicator_of_notMem b4]
     have c7 : A0 n Ω * A0 n Ω * Set.indicator (B7 H R) (fun _ => (1 : U0)) (A1 γ) <= ∫⁻ y in Ω, ∫⁻ u in Ω, Set.indicator (B7 H ((1 + δ) ^ 2 * R)) (fun _ => (1 : U0)) (y * A1 γ * u⁻¹) ∂(A0 n) ∂(A0 n) := by
       calc
         _ = ∫⁻ _y in Ω, ∫⁻ _u in Ω, Set.indicator (B7 H R) (fun _ => (1 : U0)) (A1 γ) ∂(A0 n) ∂(A0 n) := by simp only [lintegral_const, Measure.restrict_apply_univ]; ring
         _ <= _ := setLIntegral_mono' a2 fun y hy => setLIntegral_mono' a2 fun u hu => j0 y hy u hu
     have g4 : (A0 n Ω)⁻¹ * A0 n Ω = 1 := ENNReal.inv_mul_cancel a5.ne' b6.ne
     calc
       Set.indicator (B7 H R) (fun _ => (1 : U0)) (A1 γ)
           = (A0 n Ω)⁻¹ * (A0 n Ω)⁻¹ * (A0 n Ω * A0 n Ω * Set.indicator (B7 H R) (fun _ => (1 : U0)) (A1 γ)) := by
            calc
             _ = ((A0 n Ω)⁻¹ * A0 n Ω) * ((A0 n Ω)⁻¹ * A0 n Ω) * Set.indicator (B7 H R) (fun _ => (1 : U0)) (A1 γ) := by rw [g4, one_mul, one_mul]
             _ = _ := by ring
       _ <= _ := mul_le_mul_of_nonneg_left c7 zero_le
  have b8 : Tendsto (fun S : ℝ => I S / S ^ (n * (n - 1))) atTop (𝓝 (a4 / Vn)) := by
   let a0 : Lp ℝ 2 (A4 n) := a3 - Vn⁻¹ • F8 n
   have e3 : ∫ x : SLR n, a0 x ∂(A4 n) = 0 := by
     rw [<- F1];simp only [a0];rw [inner_sub_left, inner_smul_left, F1, d4]
     have m3 : ⟪F8 n, F8 n⟫_ℝ = 1 := by rw [F1, integral_congr_ae (J9 n), integral_const, probReal_univ, one_smul]
     rw [m3];simp
   have i2 : ∀ g : SLR n, ⟪A5 n g a3, a3⟫_ℝ = Vn⁻¹ * Vn⁻¹ + ⟪A5 n g a0, a3⟫_ℝ := by
     intro g
     have i3 : a3 = Vn⁻¹ • F8 n + a0 := by simp [a0]
     have k3 : A5 n g a3 = Vn⁻¹ • F8 n + A5 n g a0 := by
       conv_lhs => rw [i3]
       rw [map_add, map_smul, P8]
     rw [k3, inner_add_left, inner_smul_left, real_inner_comm, F1, d4];simp
   have g5 : ∀ S : ℝ, I S = Vn⁻¹ * (A0 n (D1 S)).toReal + Vn * ∫ g in B7 H S, ⟪A5 n g a0, a3⟫_ℝ ∂(A0 n) := by
     intro S;have j3 : Continuous (fun g : SLR n => ⟪A5 n g a0, a3⟫_ℝ) := (E3 a0).inner continuous_const;have k4 : IntegrableOn (fun g : SLR n => ⟪A5 n g a0, a3⟫_ℝ) (B7 H S) (A0 n) := j3.continuousOn.integrableOn_compact (D7 H S)
     have k5 : IntegrableOn (fun _ : SLR n => Vn⁻¹ * Vn⁻¹) (B7 H S) (A0 n) := integrableOn_const (C := Vn⁻¹ * Vn⁻¹) (hs := (D7 H S).measure_lt_top.ne);simp only [I];simp_rw [i2];rw [integral_add k5 k4, setIntegral_const, smul_eq_mul, Measure.real_def, Q6 H S, mul_add];congr 1;field_simp [a6.ne']
   have f5 : Tendsto (fun S : ℝ => (Vn * ∫ g in B7 H S, ⟪A5 n g a0, a3⟫_ℝ ∂(A0 n)) / S ^ (n * (n - 1)))
       atTop (𝓝 0) := by
     rw [Metric.tendsto_atTop];intro η hη;let a8 : ℝ := η / (2 * Vn * (a4 + 1))
     have d8 : 0 < a8 := by positivity
     obtain ⟨M, hM⟩ := V4 hn a0 a3 e3 a8 d8
     have f0 : Tendsto (fun S : ℝ => S ^ (n * (n - 1))) atTop atTop := tendsto_pow_atTop (Nat.mul_ne_zero (by omega) (by omega))
     have l6 : ∀ᶠ S : ℝ in atTop, (A0 n (D1 S)).toReal / S ^ (n * (n - 1)) < a4 + 1 := c2.eventually (Iio_mem_nhds (by linarith))
     have e4 : Tendsto (fun S : ℝ => Vn * (‖a0‖ * ‖a3‖) * (A0 n (D1 M)).toReal / S ^ (n * (n - 1)))
         atTop (𝓝 0) := by
       simpa using tendsto_const_nhds.div_atTop f0
     have l7 : ∀ᶠ S : ℝ in atTop, Vn * (‖a0‖ * ‖a3‖) * (A0 n (D1 M)).toReal / S ^ (n * (n - 1)) < η / 2 := e4.eventually (Iio_mem_nhds (half_pos hη));have l8 : ∀ᶠ S : ℝ in atTop, (0 : ℝ) < S := Ioi_mem_atTop 0;obtain ⟨m1, k8⟩ := (l6.and (l7.and l8)).exists_forall_of_atTop
     refine ⟨m1, fun S hS => ?_⟩
     obtain ⟨m8, n4, f9⟩ := k8 S hS;rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (pow_pos f9 _), abs_mul, abs_of_pos a6]
     have j4 : ∀ g : SLR n,
         |⟪A5 n g a0, a3⟫_ℝ| ≤
         a8 + Set.indicator (D1 M) (fun _ => ‖a0‖ * ‖a3‖) g := by
       intro g
       by_cases hg : g ∈ D1 M
       · rw [Set.indicator_of_mem hg]
         have n3 : |⟪A5 n g a0, a3⟫_ℝ| <= ‖a0‖ * ‖a3‖ := by
           have h1 := abs_real_inner_le_norm (A5 n g a0) a3
           rwa [LinearIsometry.norm_map] at h1
         linarith
       · rw [Set.indicator_of_notMem hg, add_zero]
         have m4 : M <= A3 g.1 := by change ¬ A3 g.1 <= M at hg; linarith
         exact hM g m4
     have g6 : IntegrableOn (fun g : SLR n => |⟪A5 n g a0, a3⟫_ℝ|) (B7 H S) (A0 n) := ((E3 a0).inner continuous_const).abs.continuousOn.integrableOn_compact (D7 H S)
     have d9 : IntegrableOn (Set.indicator (D1 M) (fun _ : SLR n => ‖a0‖ * ‖a3‖)) (B7 H S) (A0 n) := (integrableOn_const (C := ‖a0‖ * ‖a3‖) (hs := (D7 H S).measure_lt_top.ne)).indicator (E0 M).measurableSet
     have g7 : IntegrableOn (fun g : SLR n => a8 + Set.indicator (D1 M) (fun _ => ‖a0‖ * ‖a3‖) g) (B7 H S) (A0 n) := (integrableOn_const (C := a8) (hs := (D7 H S).measure_lt_top.ne)).add
         d9
     have i4 : |∫ g in B7 H S, ⟪A5 n g a0, a3⟫_ℝ ∂(A0 n)| <= a8 * (A0 n (D1 S)).toReal + (‖a0‖ * ‖a3‖) * (A0 n (D1 M)).toReal := by
       calc
         |∫ g in B7 H S, ⟪A5 n g a0, a3⟫_ℝ ∂(A0 n)|
            <= ∫ g in B7 H S, |⟪A5 n g a0, a3⟫_ℝ| ∂(A0 n) := abs_integral_le_integral_abs
         _ <= ∫ g in B7 H S, (a8 + Set.indicator (D1 M) (fun _ => ‖a0‖ * ‖a3‖) g) ∂(A0 n) := setIntegral_mono_on g6 g7 (D7 H S).measurableSet fun g _ => j4 g
         _ = (∫ _g in B7 H S, a8 ∂(A0 n)) + (∫ g in B7 H S, Set.indicator (D1 M) (fun _ => ‖a0‖ * ‖a3‖) g ∂(A0 n)) := integral_add (integrableOn_const (C := a8) (hs := (D7 H S).measure_lt_top.ne))
              d9
         _ <= a8 * (A0 n (D1 S)).toReal + (‖a0‖ * ‖a3‖) * (A0 n (D1 M)).toReal := by
             rw [setIntegral_const, smul_eq_mul, Measure.real_def, Q6 H S, mul_comm _ a8]
             refine add_le_add le_rfl ?_
             rw [setIntegral_indicator (E0 M).measurableSet, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm _ (‖a0‖ * ‖a3‖)]
             refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
             exact ENNReal.toReal_mono (E0 M).measure_lt_top.ne (measure_mono Set.inter_subset_right)
     have b5 : 0 < S ^ (n * (n - 1)) := pow_pos f9 _
     calc
       Vn * |∫ g in B7 H S, ⟪A5 n g a0, a3⟫_ℝ ∂(A0 n)| / S ^ (n * (n - 1))
           <= Vn * (a8 * (A0 n (D1 S)).toReal + (‖a0‖ * ‖a3‖) * (A0 n (D1 M)).toReal) / S ^ (n * (n - 1)) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left i4 a6.le) b5.le
       _ = Vn * a8 * ((A0 n (D1 S)).toReal / S ^ (n * (n - 1))) + Vn * (‖a0‖ * ‖a3‖) * (A0 n (D1 M)).toReal / S ^ (n * (n - 1)) := by ring
       _ < Vn * a8 * (a4 + 1) + η / 2 := by have m5 : Vn * a8 * ((A0 n (D1 S)).toReal / S ^ (n * (n - 1))) < Vn * a8 * (a4 + 1) := mul_lt_mul_of_pos_left m8 (mul_pos a6 d8);linarith
       _ = η := by
            simp only [a8];have l9 : Vn ≠ 0 := a6.ne'
            have m0 : a4 + 1 ≠ 0 := by linarith
            field_simp [l9, m0];ring
   have f1 : Tendsto (fun S : ℝ => (Vn⁻¹ * (A0 n (D1 S)).toReal) / S ^ (n * (n - 1))) atTop (𝓝 (a4 / Vn)) := by
     have h1 := c2.const_mul Vn⁻¹
     have i8 : Vn⁻¹ * a4 = a4 / Vn := by ring
     rw [i8] at h1
     refine h1.congr fun S => ?_
     ring
   have c5 := f1.add f5;rw [add_zero] at c5
   refine c5.congr fun S => ?_
   rw [g5 S, add_div]
  exact ⟨I, i1, b8⟩
 rw [Metric.tendsto_atTop];intro ε hε;set d : ℕ := n * (n - 1)
 have f6 : Continuous (fun δ : ℝ => (1 + δ) ^ (2 * d)) := by fun_prop
 have e0 : Tendsto (fun δ : ℝ => (1 + δ) ^ (2 * d)) (𝓝 0) (𝓝 1) := by simpa using f6.tendsto 0
 have g8 : Tendsto (fun δ : ℝ => ((1 + δ) ^ (2 * d))⁻¹) (𝓝 0) (𝓝 1) := by simpa using e0.inv₀ one_ne_zero
 have j5 : ∃ δ : ℝ, 0 < δ /\ (1 + δ) ^ (2 * d) * (a4 / Vn) < a4 / Vn + ε / 2 /\ a4 / Vn - ε / 2 < ((1 + δ) ^ (2 * d))⁻¹ * (a4 / Vn) := by
  have k6 : Tendsto (fun δ : ℝ => (1 + δ) ^ (2 * d) * (a4 / Vn)) (𝓝 0) (𝓝 (a4 / Vn)) := by simpa using e0.mul_const (a4 / Vn)
  have k7 : Tendsto (fun δ : ℝ => ((1 + δ) ^ (2 * d))⁻¹ * (a4 / Vn)) (𝓝 0) (𝓝 (a4 / Vn)) := by simpa using g8.mul_const (a4 / Vn)
  have h1 : ∀ᶠ δ : ℝ in 𝓝 0, (1 + δ) ^ (2 * d) * (a4 / Vn) < a4 / Vn + ε / 2 := k6.eventually (Iio_mem_nhds (by linarith))
  have h2 : ∀ᶠ δ : ℝ in 𝓝 0, a4 / Vn - ε / 2 < ((1 + δ) ^ (2 * d))⁻¹ * (a4 / Vn) := k7.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨r, g0, j8⟩ := Metric.mem_nhds_iff.mp (h1.and h2)
  refine ⟨r / 2, half_pos g0, ?_⟩
  have b1 : r / 2 ∈ Metric.ball (0 : ℝ) r := by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos g0)]; linarith
  exact j8 b1
 obtain ⟨δ, i6, m9, n0⟩ := j5;obtain ⟨I, h5, b8⟩ := f2 δ i6
 have e1 : (0 : ℝ) < (1 + δ) ^ 2 := by positivity
 have g9 : Tendsto (fun R : ℝ => I ((1 + δ) ^ 2 * R) / R ^ d) atTop (𝓝 ((1 + δ) ^ (2 * d) * (a4 / Vn))) := by
  have e2 : Tendsto (fun R : ℝ => (1 + δ) ^ 2 * R) atTop atTop := tendsto_id.const_mul_atTop e1;have h1 := (b8.comp e2).const_mul ((1 + δ) ^ (2 * d))
  refine h1.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
  simp only [Function.comp_apply, mul_pow, <- pow_mul]
  have f7 : ((1 + δ) ^ (2 * d)) ≠ 0 := by positivity
  field_simp [f7]
 have h0 : Tendsto (fun R : ℝ => I (R / (1 + δ) ^ 2) / R ^ d) atTop (𝓝 (((1 + δ) ^ (2 * d))⁻¹ * (a4 / Vn))) := by
  have e2 : Tendsto (fun R : ℝ => R / (1 + δ) ^ 2) atTop atTop := tendsto_id.atTop_div_const e1;have h1 := (b8.comp e2).const_mul (((1 + δ) ^ (2 * d))⁻¹)
  refine h1.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
  simp only [Function.comp_apply, div_pow, <- pow_mul]
  have f7 : ((1 + δ) ^ (2 * d)) ≠ 0 := by positivity
  field_simp [f7]
 have j6 : ∀ᶠ R : ℝ in atTop, I ((1 + δ) ^ 2 * R) / R ^ d < a4 / Vn + ε := g9.eventually (Iio_mem_nhds (by linarith))
 have j7 : ∀ᶠ R : ℝ in atTop, a4 / Vn - ε < I (R / (1 + δ) ^ 2) / R ^ d := h0.eventually (Ioi_mem_nhds (by linarith))
 have i5 : ∀ᶠ R : ℝ in atTop, (0 : ℝ) < R := Ioi_mem_atTop 0;obtain ⟨m2, k9⟩ := (j6.and (j7.and i5)).exists_forall_of_atTop
 refine ⟨m2, fun R hR => ?_⟩
 obtain ⟨n1, n2, j9⟩ := k9 R hR;have b5 : (0 : ℝ) < R ^ d := pow_pos j9 d;have m6 : (I7 H R : ℝ) / R ^ d <= I ((1 + δ) ^ 2 * R) / R ^ d := div_le_div_of_nonneg_right (h5 R).2 b5.le;have m7 : I (R / (1 + δ) ^ 2) / R ^ d <= (I7 H R : ℝ) / R ^ d := div_le_div_of_nonneg_right (h5 R).1 b5.le;rw [Real.dist_eq, abs_lt]
 exact ⟨by linarith, by linarith⟩
end
section
open Filter Topology OMA.S_mo_116563
theorem main_proof : ∀ (n m : ℕ), 0 < n -> 0 < m -> ∀ p : MinorIndex n m -> ℤ, (∃ i, p i ≠ 0) -> (∃ A, HasMinors p A) -> Tendsto (fun r : ℝ => (count p r : ℝ) / r ^ (n * (n - 1)))
     atTop (𝓝 (leadingConstant p)) := by
 intro n m hn _hm p hp hA
 by_cases hn1 : n = 1
 · subst hn1;exact W1 p hp hA
 · have b1 : 2 <= n := by omega
   set g : ℕ := (minorIndices n m).gcd (fun i => (p i).natAbs);set c : ℝ := Real.sqrt (∑ i ∈ minorIndices n m, (p i : ℝ) ^ 2);obtain ⟨a0, H, a6⟩ := T2 hn p hp hA;set α : ℝ := c ^ ((1 : ℝ) / n);have a1 : 0 < α := Real.rpow_pos_of_pos a0 _
   have a2 : α ^ (n * (n - 1)) = c ^ (n - 1) := by
    have a7 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [<- Real.rpow_natCast α, <- Real.rpow_mul a0.le]
    have b0 : ((1 : ℝ) / n) * ((n * (n - 1) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_mul];field_simp [a7]
    rw [b0, Real.rpow_natCast]
   set L : ℝ := Real.pi ^ ((n : ℝ) ^ 2 / 2) / (Real.Gamma ((n : ℝ) / 2) * Real.Gamma (((n * (n - 1) : ℕ) : ℝ) / 2 + 1) * ∏ j ∈ Finset.Icc 2 n, (riemannZeta (j : ℂ)).re)
   have a8 : ∀ k : Fin (sublatticeCount n g), Tendsto (fun r : ℝ => (I7 (H k) (r / α) : ℝ) / r ^ (n * (n - 1)))
      atTop (𝓝 (L / c ^ (n - 1))) := by
    intro k;have a4 : Tendsto (fun r : ℝ => r / α) atTop atTop := tendsto_id.atTop_div_const a1;have h1 := ((V0 b1 (H k)).comp a4).div_const (c ^ (n - 1))
    refine h1.congr fun r => ?_
    simp only [Function.comp_apply, div_pow, a2];have a9 : c ^ (n - 1) ≠ 0 := pow_ne_zero _ a0.ne';field_simp [a9]
   have a5 := tendsto_finsetSum (Finset.univ : Finset (Fin (sublatticeCount n g))) (fun k _ => a8 k)
   have a3 : (∑ _k : Fin (sublatticeCount n g), L / c ^ (n - 1)) = leadingConstant p := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul];unfold leadingConstant;simp only [L, g, c];ring
   rw [a3] at a5
   refine a5.congr fun r => ?_
   rw [a6 r, Nat.cast_sum, Finset.sum_div]
end
end MO116563
theorem OMA.solution : type_of% @OMA.S_mo_116563.main := MO116563.main_proof
