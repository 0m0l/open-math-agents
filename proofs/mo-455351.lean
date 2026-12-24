import OMAStatements.S_mo_455351

open Matrix BigOperators

namespace OMA.S_mo_455351

variable {n : ℕ} {R : Type*} [CommRing R]

private def inIdeal (I : Ideal R) (A : Mat n R) : Prop :=
  ∀ i j, A i j ∈ I

private theorem inIdeal_add {I : Ideal R} {A B : Mat n R} (hA : inIdeal I A)
    (hB : inIdeal I B) : inIdeal I (A + B) :=
  fun i j ↦ I.add_mem (hA i j) (hB i j)

private theorem inIdeal_smul {I : Ideal R} (a : R) {A : Mat n R} (hA : inIdeal I A) :
    inIdeal I (a • A) :=
  fun i j ↦ I.mul_mem_left a (hA i j)

private theorem inIdeal_mul_left {I : Ideal R} (A : Mat n R) {B : Mat n R}
    (hB : inIdeal I B) : inIdeal I (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact I.sum_mem fun a _ ↦ I.mul_mem_left _ (hB a j)

private theorem inIdeal_mul_right {I : Ideal R} (A : Mat n R) {B : Mat n R}
    (hB : inIdeal I B) : inIdeal I (B * A) := by
  intro i j
  rw [Matrix.mul_apply]
  exact I.sum_mem fun a _ ↦ I.mul_mem_right _ (hB i a)

private theorem inIdeal_sum {ι : Type*} {I : Ideal R} (s : Finset ι) (A : ι → Mat n R)
    (hA : ∀ a ∈ s, inIdeal I (A a)) : inIdeal I (∑ a ∈ s, A a) := by
  intro i j
  simp only [Matrix.sum_apply]
  exact I.sum_mem fun a ha ↦ hA a ha i j

private theorem mul_eq_zero_of_inIdeal {I : Ideal R} (hI : I ^ 2 = ⊥)
    {A B : Mat n R} (hA : inIdeal I A) (hB : inIdeal I B) : A * B = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  have h := Ideal.mul_mem_mul (hA i k) (hB k j)
  simpa [← pow_two, hI] using h

private theorem inIdeal_iff_map_zero (I : Ideal R) (A : Mat n R) :
    inIdeal I A ↔ (Ideal.Quotient.mk I).mapMatrix A = 0 := by
  constructor
  · intro h
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h i j)
  · intro h i j
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg (fun M : Mat n (R ⧸ I) ↦ M i j) h)

private def telescope (U M : Mat n R) : ℕ → Mat n R
  | 0 => 0
  | k + 1 => U * telescope U M k + M * U ^ k

private theorem telescope_inIdeal {I : Ideal R} (U : Mat n R) {M : Mat n R}
    (hM : inIdeal I M) (k : ℕ) : inIdeal I (telescope U M k) := by
  induction k with
  | zero => exact fun i j ↦ I.zero_mem
  | succ k ih =>
    exact inIdeal_add (inIdeal_mul_left U ih) (inIdeal_mul_right (U ^ k) hM)

-- A commutator with a power is a commutator with its base after telescoping.
private theorem bracket_pow (U M : Mat n R) (k : ℕ) :
    bracket (U ^ k) M = bracket U (telescope U M k) := by
  induction k with
  | zero => simp [bracket, telescope]
  | succ k ih =>
    rw [show U ^ (k + 1) = U * U ^ k from pow_succ' _ _]
    change bracket (U * U ^ k) M =
      bracket U (U * telescope U M k + M * U ^ k)
    calc
      bracket (U * U ^ k) M = U * bracket (U ^ k) M + bracket U M * U ^ k := by
        unfold bracket
        noncomm_ring
      _ = _ := by
        rw [ih]
        have hk := ((Commute.refl U).pow_right k).eq
        unfold bracket
        calc
          _ = U * (U * telescope U M k + M * U ^ k) -
              (U * telescope U M k + M * U ^ k) * U +
              (M * (U ^ k * U) - M * (U * U ^ k)) := by noncomm_ring
          _ = _ := by rw [hk, sub_self, add_zero]

private theorem bracket_pencil (X Y G : Mat n R) (a : R) :
    bracket (X + a • Y) G = bracket X G + bracket Y (a • G) := by
  simp only [bracket, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  abel

private theorem trace_bracket_move (T X D : Mat n R) :
    trace (T * bracket X D) = trace (bracket T X * D) := by
  simp only [bracket, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  rw [Matrix.mul_assoc T X D]
  congr 1
  rw [← Matrix.mul_assoc T D X, Matrix.trace_mul_comm (T * D) X,
    ← Matrix.mul_assoc X T D]

private theorem trace_pencil_bracket (X Y : Mat n R) (a : R) (k : ℕ) :
    trace ((X + a • Y) ^ k * bracket X Y) = 0 := by
  have h : bracket (X + a • Y) Y = bracket X Y := by
    simp only [bracket, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    abel
  rw [← h, trace_bracket_move]
  have hc := (Commute.refl (X + a • Y)).pow_left k
  simp [bracket, hc.eq]

variable [Algebra ℂ R]

private theorem frame_map {S : Type*} [CommRing S] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (s : Fin n → ℂ × ℕ) (X Y : Mat n R) (v : Fin n → R) :
    f.mapMatrix (frame s X Y v) =
      frame s (f.mapMatrix X) (f.mapMatrix Y) (f ∘ v) := by
  change f.toRingHom.mapMatrix (frame s X Y v) =
    frame s (f.toRingHom.mapMatrix X) (f.toRingHom.mapMatrix Y) (f ∘ v)
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, frame, Matrix.of_apply]
  rw [RingHom.map_mulVec]
  change (f.toRingHom.mapMatrix ((X + algebraMap ℂ R (s j).1 • Y) ^ (s j).2) *ᵥ
    (f ∘ v)) i = _
  congr 2
  rw [map_pow, map_add]
  congr 2
  ext x y
  change f (algebraMap ℂ R (s j).1 * Y x y) = algebraMap ℂ S (s j).1 * f (Y x y)
  rw [map_mul, f.commutes]

-- Expand the commutator in the cyclic frame and move every frame power to the right.
-- The trace identities then force the residual row vector to vanish.
private theorem solve_bracket (I : Ideal R) (hI : I ^ 2 = ⊥) (s : Fin n → ℂ × ℕ)
    (X Y : Mat n R) (v : Fin n → R) (hW : IsUnit (frame s X Y v))
    (hE : inIdeal I (bracket X Y)) :
    ∃ D F : Mat n R, inIdeal I D ∧ inIdeal I F ∧
      bracket X Y = bracket X D + bracket Y F := by
  classical
  let W := frame s X Y v
  let a (j : Fin n) := algebraMap ℂ R (s j).1
  let U (j : Fin n) := X + a j • Y
  let T (j : Fin n) := U j ^ (s j).2
  let E := bracket X Y
  let w (j : Fin n) : Fin n → R := (W⁻¹ * E) j
  let M (j : Fin n) := vecMulVec v (w j)
  let G (j : Fin n) := telescope (U j) (M j) (s j).2
  let D := ∑ j, G j
  let F := ∑ j, a j • G j
  let z : Fin n → R := ∑ j, w j ᵥ* T j
  have hM (j : Fin n) : inIdeal I (M j) := by
    intro i k
    exact I.mul_mem_left (v i) (inIdeal_mul_left W⁻¹ hE j k)
  have hG (j : Fin n) : inIdeal I (G j) := telescope_inIdeal _ (hM j) _
  have hD : inIdeal I D := inIdeal_sum _ _ fun j _ ↦ hG j
  have hF : inIdeal I F := inIdeal_sum _ _ fun j _ ↦ inIdeal_smul _ (hG j)
  have hdecomp : E = ∑ j, T j * M j := by
    calc
      E = W * (W⁻¹ * E) := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv W ((Matrix.isUnit_iff_isUnit_det W).mp hW), one_mul]
      _ = _ := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.sum_apply, M, Matrix.mul_vecMulVec,
          Matrix.vecMulVec_apply]
        rfl
  have hsplit : E = bracket X D + bracket Y F + vecMulVec v z := by
    rw [hdecomp]
    dsimp only [D, F, z]
    have hvec : vecMulVec v (∑ j, w j ᵥ* T j) =
        ∑ j, vecMulVec v (w j ᵥ* T j) := by
      ext i j
      simp [Matrix.vecMulVec_apply, Finset.mul_sum, Matrix.sum_apply]
    rw [hvec]
    simp only [bracket, Matrix.mul_sum, Matrix.sum_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change T j * M j = bracket X (G j) + bracket Y (a j • G j) +
      vecMulVec v (w j ᵥ* T j)
    rw [← bracket_pencil, ← bracket_pow, ← Matrix.vecMulVec_mul]
    exact (sub_add_cancel _ _).symm
  have hin (j : Fin n) : inIdeal I (bracket (T j) X) ∧ inIdeal I (bracket (T j) Y) := by
    let q : Mat n R →+* Mat n (R ⧸ I) := (Ideal.Quotient.mk I).mapMatrix
    have hc : Commute (q X) (q Y) := sub_eq_zero.mp <| by
      have hz := (inIdeal_iff_map_zero I E).mp hE
      simpa only [E, bracket, map_sub, map_mul] using hz
    have heq : q (U j) = q X + Ideal.Quotient.mk I (a j) • q Y := by
      ext i k
      simp [q, U, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply]
    have hcx : Commute (q X) (q (U j)) := by
      rw [heq]
      exact (Commute.refl _).add_right (hc.smul_right _)
    have hcy : Commute (q Y) (q (U j)) := by
      rw [heq]
      exact hc.symm.add_right ((Commute.refl _).smul_right _)
    constructor
    · apply (inIdeal_iff_map_zero I _).mpr
      simp only [bracket, map_sub, T, map_mul, map_pow]
      exact sub_eq_zero.mpr (hcx.pow_right _).symm.eq
    · apply (inIdeal_iff_map_zero I _).mpr
      simp only [bracket, map_sub, T, map_mul, map_pow]
      exact sub_eq_zero.mpr (hcy.pow_right _).symm.eq
  have hztest (j : Fin n) : (z ᵥ* W) j = 0 := by
    have htrace : trace (T j * E) = 0 := trace_pencil_bracket X Y (a j) (s j).2
    rw [hsplit, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
      trace_bracket_move, trace_bracket_move,
      mul_eq_zero_of_inIdeal hI (hin j).1 hD, mul_eq_zero_of_inIdeal hI (hin j).2 hF,
      Matrix.trace_zero, zero_add, zero_add, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec] at htrace
    simpa only [Matrix.vecMul, dotProduct_comm, W, frame, Matrix.of_apply, T, U, a] using htrace
  have hz : z = 0 := by
    have hzW : z ᵥ* W = 0 := funext hztest
    calc
      z = z ᵥ* (W * W⁻¹) := by rw [Matrix.mul_nonsing_inv W ((Matrix.isUnit_iff_isUnit_det W).mp hW), Matrix.vecMul_one]
      _ = 0 := by rw [← Matrix.vecMul_vecMul, hzW, Matrix.zero_vecMul]
  exact ⟨D, F, hD, hF, by simpa [hz, Matrix.vecMulVec_zero] using hsplit⟩


private theorem eval_relation (s : Fin n → ℂ × ℕ)
    (p : Indeterminate n → R) (k : Option (Fin n × Fin n)) :
    MvPolynomial.aeval p (relation s k) =
      match k with
      | some (i, j) => bracket (firstMatrix p) (secondMatrix p) i j
      | none => (frame s (firstMatrix p) (secondMatrix p) (vector p)).det * p inverseIndex - 1 := by
  let f : Ambient n →ₐ[ℂ] R := MvPolynomial.aeval p
  have hX : f.mapMatrix (firstMatrix MvPolynomial.X) = firstMatrix p := by
    ext i j
    change f (MvPolynomial.X _) = _
    simp [f, firstMatrix]
  have hY : f.mapMatrix (secondMatrix MvPolynomial.X) = secondMatrix p := by
    ext i j
    change f (MvPolynomial.X _) = _
    simp [f, secondMatrix]
  have hv : f ∘ vector MvPolynomial.X = vector p := by
    ext i
    simp [f, vector]
  cases k with
  | none =>
    change f ((frame s (firstMatrix MvPolynomial.X) (secondMatrix MvPolynomial.X)
      (vector MvPolynomial.X)).det * MvPolynomial.X inverseIndex - 1) = _
    rw [map_sub, map_mul, map_one, AlgHom.map_det, frame_map, hX, hY, hv]
    simp [f]
  | some ij =>
    obtain ⟨i, j⟩ := ij
    change f (bracket (firstMatrix MvPolynomial.X) (secondMatrix MvPolynomial.X) i j) = _
    change (f.mapMatrix (bracket (firstMatrix MvPolynomial.X)
      (secondMatrix MvPolynomial.X))) i j = _
    simp only [bracket, map_sub, map_mul, hX, hY]

private def coordinates (X Y : Mat n R) (v : Fin n → R) (t : R) :
    Indeterminate n → R
  | .inl (i, j) => X i j
  | .inr (.inl (i, j)) => Y i j
  | .inr (.inr (.inl i)) => v i
  | .inr (.inr (.inr _)) => t

-- Lift the coordinates through a square-zero ideal and correct the two matrices.
private theorem formallySmooth_chart (s : Fin n → ℂ × ℕ) :
    Algebra.FormallySmooth ℂ (Ambient n ⧸ chartIdeal s) := by
  classical
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ I hI f
  let q := Ideal.Quotient.mkₐ ℂ I
  let b := f.comp (Ideal.Quotient.mkₐ ℂ (chartIdeal s))
  let p : Indeterminate n → B ⧸ I := b ∘ MvPolynomial.X
  have hb : b = MvPolynomial.aeval p := MvPolynomial.aeval_unique _
  have hrels (k : Option (Fin n × Fin n)) : MvPolynomial.aeval p (relation s k) = 0 := by
    rw [← hb]
    change f (Ideal.Quotient.mk (chartIdeal s) (relation s k)) = 0
    have hm : relation s k ∈ chartIdeal s := Ideal.subset_span (Set.mem_range_self k)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm, map_zero]
  choose p' hp' using fun k : Indeterminate n ↦
    Ideal.Quotient.mk_surjective (I := I) (p k)
  let X : Mat n B := firstMatrix p'
  let Y : Mat n B := secondMatrix p'
  let v : Fin n → B := vector p'
  have hX : q.mapMatrix X = firstMatrix p := by
    ext i j
    exact hp' (.inl (i, j))
  have hY : q.mapMatrix Y = secondMatrix p := by
    ext i j
    exact hp' (.inr (.inl (i, j)))
  have hv : q ∘ v = vector p := funext fun i ↦ hp' (.inr (.inr (.inl i)))
  have hE : inIdeal I (bracket X Y) := by
    apply (inIdeal_iff_map_zero I _).mpr
    change q.mapMatrix (bracket X Y) = 0
    simp only [bracket, map_mul, map_sub, hX, hY]
    ext i j
    simpa only [eval_relation, Matrix.zero_apply, bracket] using hrels (some (i, j))
  have hdet : IsUnit ((frame s (firstMatrix p) (secondMatrix p) (vector p)).det) := by
    apply isUnit_iff_exists_inv.mpr
    exact ⟨p inverseIndex, sub_eq_zero.mp (by simpa only [eval_relation] using hrels none)⟩
  have hLiftDet (A C : Mat n B)
      (ha : q.mapMatrix A = firstMatrix p)
      (hc : q.mapMatrix C = secondMatrix p) :
      IsUnit (frame s A C v).det := by
    apply (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩).mp
    change IsUnit (q ((frame s A C v).det))
    rwa [AlgHom.map_det, frame_map, ha, hc, hv]
  obtain ⟨D, F, hD, hF, hsplit⟩ := solve_bracket I hI s X Y v
    ((Matrix.isUnit_iff_isUnit_det _).mpr (hLiftDet _ _ hX hY)) hE
  let A := X + F
  let C := Y - D
  have hF0 : q.mapMatrix F = 0 := (inIdeal_iff_map_zero I _).mp hF
  have hD0 : q.mapMatrix D = 0 := (inIdeal_iff_map_zero I _).mp hD
  have hA : q.mapMatrix A = firstMatrix p := by
    rw [show A = X + F from rfl, map_add, hX, hF0, add_zero]
  have hC : q.mapMatrix C = secondMatrix p := by
    rw [show C = Y - D from rfl, map_sub, hY, hD0, sub_zero]
  have hzero : bracket A C = 0 := by
    calc
      bracket A C = bracket X Y - (bracket X D + bracket Y F) - (F * D - D * F) := by
        dsimp [A, C, bracket]
        noncomm_ring
      _ = 0 := by
        rw [← hsplit, sub_self, mul_eq_zero_of_inIdeal hI hF hD,
          mul_eq_zero_of_inIdeal hI hD hF, sub_self, sub_self]
  obtain ⟨t, ht⟩ := isUnit_iff_exists_inv.mp (hLiftDet _ _ hA hC)
  let p'' := coordinates A C v t
  have heq (k : Indeterminate n) : q (p'' k) = p k := by
    rcases k with ⟨i, j⟩ | ⟨i, j⟩ | i | ⟨⟩
    · exact congrArg (fun M : Mat n (B ⧸ I) ↦ M i j) hA
    · exact congrArg (fun M : Mat n (B ⧸ I) ↦ M i j) hC
    · exact congrFun hv i
    · change q t = p inverseIndex
      have ht' := congrArg q ht
      rw [map_mul, map_one, AlgHom.map_det, frame_map, hA, hC, hv] at ht'
      have ht0 : (frame s (firstMatrix p) (secondMatrix p) (vector p)).det *
          p inverseIndex = 1 := sub_eq_zero.mp (by simpa only [eval_relation] using hrels none)
      exact hdet.mul_left_cancel (ht'.trans ht0.symm)
  have hcheck (k : Option (Fin n × Fin n)) : MvPolynomial.aeval p'' (relation s k) = 0 := by
    rw [eval_relation]
    rcases k with _ | ⟨i, j⟩
    · exact sub_eq_zero.mpr ht
    · exact congrArg (fun M : Mat n B ↦ M i j) hzero
  have hann : ∀ x ∈ chartIdeal s, MvPolynomial.aeval p'' x = 0 := by
    intro x hx
    have hle : chartIdeal s ≤ RingHom.ker (MvPolynomial.aeval p'').toRingHom :=
      Ideal.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hcheck k)
    exact hle hx
  let g := Ideal.Quotient.liftₐ (chartIdeal s) (MvPolynomial.aeval p'') hann
  refine ⟨g, Ideal.Quotient.algHom_ext ℂ (MvPolynomial.algHom_ext fun k ↦ ?_)⟩
  change q (MvPolynomial.aeval p'' (MvPolynomial.X k)) = p k
  rw [MvPolynomial.aeval_X, heq]


open scoped TensorProduct

-- Flatness embeds the algebra in its generic fibre, where unramifiedness gives reducedness.
private theorem isReduced_of_flat_unramified (P T : Type*) [CommRing P] [IsDomain P]
    [CommRing T] [Algebra P T] [Module.Flat P T] [Algebra.FormallyUnramified P T]
    [Algebra.EssFiniteType P T] : IsReduced T := by
  let K := FractionRing P
  let f : T →ₐ[P] K ⊗[P] T := Algebra.TensorProduct.includeRight
  have hfun : ⇑f = (LinearMap.rTensor T (Algebra.ofId P K).toLinearMap).comp
      (Algebra.TensorProduct.lid P T).symm.toLinearMap := by
    ext x
    simp [f]
  have hinj : Function.Injective f := by
    rw [hfun]
    exact (Module.Flat.rTensor_preserves_injective_linearMap _
      (IsFractionRing.injective P K)).comp (Algebra.TensorProduct.lid P T).symm.injective
  let : IsReduced (K ⊗[P] T) :=
    Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[P] T)
  exact ⟨fun x hx ↦ hinj (by simpa only [map_zero] using (hx.map f).eq_zero)⟩

-- Smooth algebras are locally standard étale over a polynomial algebra.
private theorem isReduced_of_smooth (K A : Type*) [Field K] [CommRing A] [Algebra K A]
    [Algebra.Smooth K A] : IsReduced A := by
  constructor
  intro x hx
  apply eq_zero_of_localization
  intro p hp
  let : p.IsMaximal := hp
  obtain ⟨g, hg, d, inst, _, het⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := K) (p := p)
  let T := Localization.Away g
  let P := MvPolynomial (Fin d) K
  let : Algebra P T := inst
  let : Algebra.IsStandardEtale P T := het
  let : IsReduced T := isReduced_of_flat_unramified P T
  have hzero : algebraMap A T x = 0 := (hx.map (algebraMap A T)).eq_zero
  have hunit : IsUnit (algebraMap A (Localization.AtPrime p) g) :=
    IsLocalization.map_units (M := p.primeCompl) _ ⟨g, hg⟩
  rw [← IsLocalization.Away.lift_eq (S := T) g hunit x, hzero, map_zero]

private theorem smooth_reduced_chart (s : Fin n → ℂ × ℕ) :
    Algebra.Smooth ℂ (Ambient n ⧸ (chartIdeal s).radical) := by
  let : Algebra.FormallySmooth ℂ (Ambient n ⧸ chartIdeal s) := formallySmooth_chart s
  let : Algebra.FinitePresentation ℂ (Ambient n ⧸ chartIdeal s) :=
    Algebra.FinitePresentation.quotient (IsNoetherian.noetherian _)
  let : Algebra.Smooth ℂ (Ambient n ⧸ chartIdeal s) := ⟨inferInstance, inferInstance⟩
  have hred := isReduced_of_smooth ℂ (Ambient n ⧸ chartIdeal s)
  have heq : (chartIdeal s).radical = chartIdeal s :=
    Ideal.radical_eq_iff.mpr ((Ideal.isRadical_iff_quotient_reduced _).mpr hred)
  rw [heq]
  infer_instance

end OMA.S_mo_455351

theorem OMA.solution : type_of% @OMA.S_mo_455351.main := by
  intro n s
  exact OMA.S_mo_455351.smooth_reduced_chart s
