import OMAReductions.R_mo_289073_R1

-- Source: https://mathoverflow.net/questions/289073
-- Credit: @magician-blue

/-! # Quasifree modality via the dimensions of incidence loci -/

namespace OMA.KacQuasifree.H3

private abbrev KacMatrixGroup (K : Type*) [Field K] (n : ℕ) :=
  Matrix.GeneralLinearGroup (Fin n) K

open S_mo_289073 in
/-- A presentation of an algebraic subgroup uses finitely many matrix equations. -/
theorem exists_finite_equations {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (KacMatrixGroup K n)} (hG : IsAlgebraicSubgroup K n G) :
    ∃ P : Finset (MvPolynomial (Fin n × Fin n) K), ∀ g : KacMatrixGroup K n,
      g ∈ G ↔ ∀ f ∈ P, MvPolynomial.eval
        (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2) f = 0 := by
  obtain ⟨S, hS⟩ := hG
  obtain ⟨P, hP⟩ := (Ideal.span S).fg_of_isNoetherianRing
  refine ⟨P, fun g => ?_⟩
  let evaluation := MvPolynomial.eval (fun p : Fin n × Fin n =>
    (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
  rw [hS g]
  change S ⊆ (↑(RingHom.ker evaluation) : Set (MvPolynomial (Fin n × Fin n) K)) ↔
    (↑P : Set _) ⊆ (↑(RingHom.ker evaluation) : Set (MvPolynomial (Fin n × Fin n) K))
  change Ideal.span (P : Set _) = Ideal.span S at hP
  rw [← Ideal.span_le, ← Ideal.span_le, hP]

/-- A coordinate equation for a fixed vector, with entries taken from a row or column. -/
noncomputable def fixedVectorEquation {K : Type} [Field K] {n : ℕ} (x : Fin n → K) (i : Fin n)
    (entry : Fin n → Fin n × Fin n) : MvPolynomial (Fin n × Fin n) K :=
  (∑ j, MvPolynomial.X (entry j) * MvPolynomial.C (x j)) - MvPolynomial.C (x i)

theorem fixedVectorEquation_totalDegree_le_one {K : Type} [Field K] {n : ℕ}
    (x : Fin n → K) (i : Fin n) (entry : Fin n → Fin n × Fin n) :
    (fixedVectorEquation x i entry).totalDegree ≤ 1 := by
  apply (MvPolynomial.totalDegree_sub_C_le _ _).trans
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  simpa [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C] using
    MvPolynomial.totalDegree_mul (MvPolynomial.X (entry j)) (MvPolynomial.C (x j))

open S_mo_289073 in
theorem stdAct_eq_self_iff_fixedVectorEquation {K : Type} [Field K] {n : ℕ}
    (g : KacMatrixGroup K n) (x : Fin n → K) :
    stdAct g x = x ↔ ∀ i, MvPolynomial.eval
      (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
      (fixedVectorEquation x i fun j => (i, j)) = 0 := by
  rw [funext_iff]
  simp [stdAct, fixedVectorEquation, Matrix.mulVec, dotProduct, sub_eq_zero]

open S_mo_289073 in
theorem dualAct_eq_self_iff_fixedVectorEquation {K : Type} [Field K] {n : ℕ}
    (g : KacMatrixGroup K n) (x : Fin n → K) :
    dualAct g x = x ↔ ∀ i, MvPolynomial.eval
      (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
      (fixedVectorEquation x i fun j => (j, i)) = 0 := by
  let a := Matrix.transpose (g : Matrix (Fin n) (Fin n) K)
  let b := Matrix.transpose ((g⁻¹ : KacMatrixGroup K n) : Matrix (Fin n) (Fin n) K)
  have hab : a * b = 1 := by
    dsimp [a, b]
    rw [← Matrix.transpose_mul, g.inv_mul, Matrix.transpose_one]
  have hba : b * a = 1 := by
    dsimp [a, b]
    rw [← Matrix.transpose_mul, g.mul_inv, Matrix.transpose_one]
  have hfixed : dualAct g x = x ↔ a.mulVec x = x := by
    change b.mulVec x = x ↔ a.mulVec x = x
    constructor
    · intro h
      calc
        a.mulVec x = a.mulVec (b.mulVec x) := congrArg a.mulVec h.symm
        _ = x := by rw [Matrix.mulVec_mulVec, hab, Matrix.one_mulVec]
    · intro h
      calc
        b.mulVec x = b.mulVec (a.mulVec x) := congrArg b.mulVec h.symm
        _ = x := by rw [Matrix.mulVec_mulVec, hba, Matrix.one_mulVec]
  rw [hfixed, funext_iff]
  simp [a, fixedVectorEquation, Matrix.mulVec, dotProduct, sub_eq_zero]

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/LinearAlgebra/Basis/DiagonalTorus/Basic.lean#L382
private theorem exists_zpow_ne_one (K : Type*) [Field K] [Infinite K] {d : ℤ} (hd : d ≠ 0) :
    ∃ u : Kˣ, u ^ d ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  have hsub : (Set.univ : Set K) ⊆ insert 0 ↑(Polynomial.nthRootsFinset d.natAbs (1 : K)) := by
    intro x _
    rcases eq_or_ne x 0 with rfl | hx
    · exact Set.mem_insert _ _
    · have hu : Units.mk0 x hx ^ d.natAbs = 1 := pow_natAbs_eq_one.mpr (hcon _)
      exact Set.mem_insert_of_mem _ (by
        simpa [Polynomial.mem_nthRootsFinset hpos] using congrArg Units.val hu)
  exact Set.infinite_univ
    (((Polynomial.nthRootsFinset d.natAbs (1 : K)).finite_toSet.insert 0).subset hsub)

private def unitPowerCharacter (K : Type*) [Field K] (m : ℤ) : Kˣ →* K where
  toFun t := ((t ^ m : Kˣ) : K)
  map_one' := by simp
  map_mul' u v := by rw [mul_zpow, Units.val_mul]

private theorem unitPowerCharacter_injective (K : Type*) [Field K] [Infinite K] :
    Function.Injective (unitPowerCharacter K) := by
  intro m n h
  by_contra hne
  obtain ⟨t, ht⟩ := exists_zpow_ne_one K (sub_ne_zero.mpr hne)
  have heq : t ^ m = t ^ n := Units.ext (DFunLike.congr_fun h t)
  exact ht (by rw [zpow_sub, heq, mul_inv_cancel])

private def monomialWeight {ι : Type*} [Fintype ι] (a : ι → ℤ) (d : ι →₀ ℕ) : ℤ :=
  ∑ i, a i * (d i : ℤ)

private theorem eval_cocharacter_eq_zero_iff {ι K : Type*} [Fintype ι] [Field K] [Infinite K]
    (a : ι → ℤ) (p : MvPolynomial ι K) :
    (∀ t : Kˣ, MvPolynomial.eval (fun i => ((t ^ a i : Kˣ) : K)) p = 0) ↔
      ∀ d ∈ p.support, ∑ e ∈ p.support with monomialWeight a e = monomialWeight a d,
        p.coeff e = 0 := by
  classical
  let w := monomialWeight a
  let c : ℤ → K := fun j => ∑ d ∈ p.support with w d = j, p.coeff d
  let s := p.support.image w
  have heval (t : Kˣ) :
      MvPolynomial.eval (fun i => ((t ^ a i : Kˣ) : K)) p =
        ∑ j ∈ s, c j * unitPowerCharacter K j t := by
    rw [MvPolynomial.eval_eq']
    have hprod (d : ι →₀ ℕ) (b : Finset ι) :
        (∏ i ∈ b, (((t ^ a i : Kˣ) : K) ^ d i)) =
          ((t ^ (∑ i ∈ b, a i * (d i : ℤ)) : Kˣ) : K) := by
      induction b using Finset.induction_on with
      | empty => simp
      | @insert i b hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add, Units.val_mul,
          zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
    calc
      _ = ∑ d ∈ p.support, p.coeff d * unitPowerCharacter K (w d) t :=
        Finset.sum_congr rfl fun d _ => congrArg (p.coeff d * ·) (hprod d Finset.univ)
      _ = ∑ j ∈ s, ∑ d ∈ p.support with w d = j, p.coeff d * unitPowerCharacter K (w d) t :=
        (Finset.sum_fiberwise_of_maps_to
          (fun d hd => Finset.mem_image_of_mem w hd) _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [show c j = ∑ d ∈ p.support with w d = j, p.coeff d from rfl, Finset.sum_mul]
        exact Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2]
  have hli : LinearIndependent K (fun j : ℤ => (unitPowerCharacter K j : Kˣ → K)) :=
    (linearIndependent_monoidHom Kˣ K).comp _ (unitPowerCharacter_injective K)
  constructor
  · intro h d hd
    have hs : ∑ j ∈ s, c j • (unitPowerCharacter K j : Kˣ → K) = 0 := by
      ext t
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← heval] using h t
    exact linearIndependent_iff'.mp hli s c hs (w d) (Finset.mem_image_of_mem w hd)
  · intro h t
    rw [heval]
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj
    rw [show c (w d) = 0 from h d hd, zero_mul]

private theorem exists_finite_cocharacter_patterns (ι : Type*) [Fintype ι] (D : ℕ) :
    ∃ A : Finset (ι → ℤ), (∀ a ∈ A, a ≠ 0) ∧
      ∀ a : ι → ℤ, a ≠ 0 → ∃ b ∈ A,
        ∀ d e : ι →₀ ℕ, (∀ i, d i ≤ D) → (∀ i, e i ≤ D) →
          (monomialWeight a d = monomialWeight a e ↔
            monomialWeight b d = monomialWeight b e) := by
  classical
  let B := {d : ι →₀ ℕ // ∀ i, d i ≤ D}
  have : Finite B := Finite.of_injective
    (fun (d : B) (i : ι) => (⟨d.1 i, Nat.lt_succ_of_le (d.2 i)⟩ : Fin (D + 1)))
    (fun _ _ h => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i)))
  let pattern : {a : ι → ℤ // a ≠ 0} → B → B → Bool :=
    fun a d e => decide (monomialWeight a.1 d.1 = monomialWeight a.1 e.1)
  have hex (p : Set.range pattern) : ∃ a, pattern a = p.1 := p.2
  choose representative hrepresentative using hex
  let := Fintype.ofFinite (Set.range pattern)
  refine ⟨Finset.univ.image (fun p => (representative p).1), ?_, ?_⟩
  · intro a ha
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
    exact (representative p).2
  · intro a ha
    let p : Set.range pattern := ⟨pattern ⟨a, ha⟩, Set.mem_range_self _⟩
    refine ⟨(representative p).1, Finset.mem_image_of_mem _ (Finset.mem_univ p), ?_⟩
    intro d e hd he
    have h := congrFun (congrFun (hrepresentative p) (⟨d, hd⟩ : B)) (⟨e, he⟩ : B)
    change decide (_ = _) = decide (_ = _) at h
    exact decide_eq_decide.mp h.symm

/-- Bounded-degree equations on a diagonal torus detect cocharacters in a finite list
depending only on the number of variables and the degree bound. -/
theorem exists_finite_cocharacters (ι : Type*) [Fintype ι] (D : ℕ) :
    ∃ A : Finset (ι → ℤ), (∀ a ∈ A, a ≠ 0) ∧
      ∀ a : ι → ℤ, a ≠ 0 → ∃ b ∈ A,
        ∀ (K : Type) [Field K] [Infinite K] (p : MvPolynomial ι K), p.totalDegree ≤ D →
          ((∀ t : Kˣ, MvPolynomial.eval (fun i => ((t ^ a i : Kˣ) : K)) p = 0) ↔
            ∀ t : Kˣ, MvPolynomial.eval (fun i => ((t ^ b i : Kˣ) : K)) p = 0) := by
  classical
  obtain ⟨A, hA, hpattern⟩ := exists_finite_cocharacter_patterns ι D
  refine ⟨A, hA, fun a ha => ?_⟩
  obtain ⟨b, hb, hweight⟩ := hpattern a ha
  refine ⟨b, hb, fun K _ _ p hp => ?_⟩
  have hbound (d : ι →₀ ℕ) (hd : d ∈ p.support) (i : ι) : d i ≤ D :=
    (MvPolynomial.monomial_le_degreeOf i hd).trans ((p.degreeOf_le_totalDegree i).trans hp)
  rw [eval_cocharacter_eq_zero_iff, eval_cocharacter_eq_zero_iff]
  have hf (d : ι →₀ ℕ) (hd : d ∈ p.support) :
      (p.support.filter fun e => monomialWeight a e = monomialWeight a d) =
        p.support.filter fun e => monomialWeight b e = monomialWeight b d := by
    ext e
    simp only [Finset.mem_filter]
    exact and_congr_right fun he => hweight e d (hbound e he) (hbound d hd)
  exact forall₂_congr fun d hd => by rw [hf d hd]

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Algebra/MvPolynomial/Degrees.lean#L91
private theorem totalDegree_substitute_le {ι κ K : Type*} [Field K]
    (p : MvPolynomial ι K) (f : ι → MvPolynomial κ K) {D : ℕ}
    (hf : ∀ i, (f i).totalDegree ≤ D) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree * D := by
  rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_eq]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  rw [← MvPolynomial.smul_eq_C_mul]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans
    ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
  calc
    ∑ i ∈ s.support, (f i ^ s i).totalDegree ≤ ∑ i ∈ s.support, s i * D :=
      Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ (hf i))
    _ = (s.sum fun _ e => e) * D := by
      simpa only [Finsupp.sum] using (Finsupp.sum_mul D s (f := fun _ e => e)).symm
    _ ≤ p.totalDegree * D := Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hs)

private noncomputable def diagonalConjugationForms {K : Type} [Field K] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) K) : Fin n × Fin n → MvPolynomial (Fin n) K :=
  fun p => ∑ i, MvPolynomial.C (P p.1 i * Q i p.2) * MvPolynomial.X i

private theorem diagonalConjugationForms_totalDegree_le_one {K : Type} [Field K] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) K) (p : Fin n × Fin n) :
    (diagonalConjugationForms P Q p).totalDegree ≤ 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  simpa only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add] using
    MvPolynomial.totalDegree_mul (MvPolynomial.C (P p.1 i * Q i p.2)) (MvPolynomial.X i)

private theorem eval_diagonalConjugationForms {K : Type} [Field K] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) K) (t : Fin n → K)
    (f : MvPolynomial (Fin n × Fin n) K) :
    MvPolynomial.eval t (MvPolynomial.aeval (diagonalConjugationForms P Q) f) =
      MvPolynomial.eval (fun p => (P * Matrix.diagonal t * Q) p.1 p.2) f := by
  rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_comp_left]
  have hc : (MvPolynomial.eval t).comp MvPolynomial.C = RingHom.id K := by ext x; simp
  have hf : (⇑(MvPolynomial.eval t) ∘ diagonalConjugationForms P Q) =
      fun p => (P * Matrix.diagonal t * Q) p.1 p.2 := by
    ext p
    change MvPolynomial.eval t (diagonalConjugationForms P Q p) =
      ∑ i, (P * Matrix.diagonal t) p.1 i * Q i p.2
    simp [diagonalConjugationForms, Matrix.mul_diagonal, mul_comm, mul_left_comm]
  rw [hc, hf]
  rfl

/-- The same finite list applies after an arbitrary change of basis in the matrix equations. -/
theorem exists_finite_conjugate_cocharacters (n D : ℕ) :
    ∃ A : Finset (Fin n → ℤ), (∀ a ∈ A, a ≠ 0) ∧
      ∀ a : Fin n → ℤ, a ≠ 0 → ∃ b ∈ A,
        ∀ (K : Type) [Field K] [Infinite K] (P Q : Matrix (Fin n) (Fin n) K)
          (p : MvPolynomial (Fin n × Fin n) K), p.totalDegree ≤ D →
          ((∀ t : Kˣ, MvPolynomial.eval
              (fun i => (P * Matrix.diagonal (fun j => ((t ^ a j : Kˣ) : K)) * Q) i.1 i.2)
              p = 0) ↔
            ∀ t : Kˣ, MvPolynomial.eval
              (fun i => (P * Matrix.diagonal (fun j => ((t ^ b j : Kˣ) : K)) * Q) i.1 i.2)
              p = 0) := by
  obtain ⟨A, hA, hreplace⟩ := exists_finite_cocharacters (Fin n) D
  refine ⟨A, hA, fun a ha => ?_⟩
  obtain ⟨b, hb, hweight⟩ := hreplace a ha
  refine ⟨b, hb, fun K _ _ P Q p hp => ?_⟩
  have hd : (MvPolynomial.aeval (diagonalConjugationForms P Q) p).totalDegree ≤ D := by
    simpa using (totalDegree_substitute_le p _ (diagonalConjugationForms_totalDegree_le_one P Q)).trans
      (Nat.mul_le_mul_right 1 hp)
  simpa only [eval_diagonalConjugationForms] using hweight K _ hd

private noncomputable def conjugateCocharacter {K : Type} [Field K] {n : ℕ}
    (P : KacMatrixGroup K n) (a : Fin n → ℤ) (t : Kˣ) :
    KacMatrixGroup K n :=
  P * Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal (fun i => ((t ^ a i : Kˣ) : K)))
    (by rw [Matrix.det_diagonal, IsUnit.prod_univ_iff]; exact fun i => (t ^ a i).isUnit) * P⁻¹

open S_mo_289073 in
/-- The quantified exponent vector in quasifreeness can be taken from a fixed finite list.
The equation hypothesis for the action is satisfied by both coordinate actions. -/
theorem exists_finite_quasifree_test (n D : ℕ) :
    ∃ A : Finset (Fin n → ℤ), (∀ a ∈ A, a ≠ 0) ∧
      ∀ (K : Type) [Field K] [Infinite K]
        (G : Subgroup (KacMatrixGroup K n))
        (S : Set (MvPolynomial (Fin n × Fin n) K))
        (act : KacMatrixGroup K n → (Fin n → K) → Fin n → K)
        (x : Fin n → K) (E : Fin n → (Fin n → Fin n × Fin n)),
        (∀ g : KacMatrixGroup K n, g ∈ G ↔
          ∀ f ∈ S, MvPolynomial.eval (fun i => (g : Matrix (Fin n) (Fin n) K) i.1 i.2) f = 0) →
        (∀ g : KacMatrixGroup K n, act g x = x ↔
          ∀ i, MvPolynomial.eval (fun j => (g : Matrix (Fin n) (Fin n) K) j.1 j.2)
            (fixedVectorEquation x i (E i)) = 0) →
        (∀ f ∈ S, f.totalDegree ≤ D) → 1 ≤ D →
        (IsQuasifree G act x ↔ ¬ ∃ (P : KacMatrixGroup K n) (a : Fin n → ℤ), a ∈ A ∧
          ∀ t : Kˣ, ∃ g ∈ G,
            (g : Matrix (Fin n) (Fin n) K) = (P : Matrix (Fin n) (Fin n) K) *
              Matrix.diagonal (fun i => ((t ^ a i : Kˣ) : K)) *
              ((P⁻¹ : KacMatrixGroup K n) : Matrix (Fin n) (Fin n) K) ∧
            act g x = x) := by
  obtain ⟨A, hA, hreplace⟩ := exists_finite_conjugate_cocharacters n D
  refine ⟨A, hA, fun K _ _ G S act x E hG hact hD h1 => ?_⟩
  have htest (P : KacMatrixGroup K n) (a : Fin n → ℤ) (t : Kˣ) :
      (∃ g ∈ G,
        (g : Matrix (Fin n) (Fin n) K) = (P : Matrix (Fin n) (Fin n) K) *
          Matrix.diagonal (fun i => ((t ^ a i : Kˣ) : K)) *
          ((P⁻¹ : KacMatrixGroup K n) : Matrix (Fin n) (Fin n) K) ∧
        act g x = x) ↔ conjugateCocharacter P a t ∈ G ∧ act (conjugateCocharacter P a t) x = x := by
    constructor
    · rintro ⟨g, hg, hmatrix, hfix⟩
      have heq : g = conjugateCocharacter P a t := Units.ext hmatrix
      exact heq ▸ ⟨hg, hfix⟩
    · rintro ⟨hg, hfix⟩
      exact ⟨_, hg, rfl, hfix⟩
  constructor
  · intro h ⟨P, a, ha, hP⟩
    exact h ⟨P, a, hA a ha, hP⟩
  · intro h ⟨P, a, ha, hP⟩
    obtain ⟨b, hb, heval⟩ := hreplace a ha
    let Pmat : Matrix (Fin n) (Fin n) K := P
    let Qmat : Matrix (Fin n) (Fin n) K := (P⁻¹ : KacMatrixGroup K n)
    have hpolynomial (f : MvPolynomial (Fin n × Fin n) K) (hf : f.totalDegree ≤ D) :
        (∀ t : Kˣ, MvPolynomial.eval
          (fun i => (conjugateCocharacter P a t : Matrix (Fin n) (Fin n) K) i.1 i.2) f = 0) ↔
        (∀ t : Kˣ, MvPolynomial.eval
          (fun i => (conjugateCocharacter P b t : Matrix (Fin n) (Fin n) K) i.1 i.2) f = 0) :=
      heval K Pmat Qmat f hf
    have hall (t : Kˣ) := (htest P a t).mp (hP t)
    refine h ⟨P, b, hb, fun t => (htest P b t).mpr ⟨(hG _).mpr ?_, (hact _).mpr ?_⟩⟩
    · intro f hf
      exact (hpolynomial f (hD f hf)).mp (fun u => (hG _).mp (hall u).1 f hf) t
    · intro i
      exact (hpolynomial _ ((fixedVectorEquation_totalDegree_le_one x i (E i)).trans h1)).mp
        (fun u => (hact _).mp (hall u).2 i) t

private theorem matrix_pow_dimension_eq_zero_of_nilpotent {K : Type} [Field K] {n : ℕ}
    {N : Matrix (Fin n) (Fin n) K} (hN : IsNilpotent N) : N ^ n = 0 := by
  let e := (Matrix.toLinAlgEquiv' :
    Matrix (Fin n) (Fin n) K ≃ₐ[K] Module.End K (Fin n → K))
  have hc := (hN.map e).charpoly_eq_X_pow_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hc
  have h := LinearMap.aeval_self_charpoly (e N)
  rw [hc, map_pow, Polynomial.aeval_X] at h
  exact e.injective (by simpa only [map_pow, map_zero] using h)

private noncomputable def binomialPolynomial (K : Type) [Field K] (j : ℕ) : Polynomial K :=
  Polynomial.C ((j.factorial : K)⁻¹) * descPochhammer K j

private theorem binomialPolynomial_eval_natCast {K : Type} [Field K] (m j : ℕ)
    (hj : (j.factorial : K) ≠ 0) : (binomialPolynomial K j).eval (m : K) = (m.choose j : K) := by
  simp only [binomialPolynomial, Polynomial.eval_mul, Polynomial.eval_C,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hj, one_mul]

private theorem binomialPolynomial_natDegree_le (K : Type) [Field K] (j : ℕ) :
    (binomialPolynomial K j).natDegree ≤ j := by
  simpa only [binomialPolynomial, Polynomial.natDegree_C, descPochhammer_natDegree, zero_add] using
    (Polynomial.natDegree_mul_le (p := Polynomial.C ((j.factorial : K)⁻¹))
      (q := descPochhammer K j))

private noncomputable def unipotentPathEntries {K : Type} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) (Polynomial K) :=
  fun i l => ∑ j ∈ Finset.range (n + 1), binomialPolynomial K j * Polynomial.C ((N ^ j) i l)

private theorem unipotentPathEntries_natDegree_le {K : Type} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (i l : Fin n) :
    (unipotentPathEntries N i l).natDegree ≤ n := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  have h := Polynomial.natDegree_mul_le (p := binomialPolynomial K j)
    (q := Polynomial.C ((N ^ j) i l))
  exact (h.trans (by simpa using binomialPolynomial_natDegree_le K j)).trans
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

private theorem eval_unipotentPathEntries {K : Type} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (t : K) :
    (unipotentPathEntries N).map (Polynomial.eval t) =
      ∑ j ∈ Finset.range (n + 1), (binomialPolynomial K j).eval t • N ^ j := by
  ext i l
  simp [unipotentPathEntries, Polynomial.eval_finsetSum, Matrix.sum_apply]

private theorem eval_unipotentPathEntries_natCast {K : Type} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (hN : N ^ n = 0)
    (hfac : ∀ j ≤ n, (j.factorial : K) ≠ 0) (m : ℕ) :
    (unipotentPathEntries N).map (Polynomial.eval (m : K)) = (N + 1) ^ m := by
  rw [eval_unipotentPathEntries, (Commute.one_right N).add_pow]
  let f (j : ℕ) : Matrix (Fin n) (Fin n) K := (m.choose j : K) • N ^ j
  have hleft : ∑ j ∈ Finset.range (n + 1), (binomialPolynomial K j).eval (m : K) • N ^ j =
      ∑ j ∈ Finset.range (n + 1), f j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [binomialPolynomial_eval_natCast m j (hfac j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))]
  have hright : ∑ j ∈ Finset.range (m + 1), N ^ j * (1 : Matrix (Fin n) (Fin n) K) ^ (m - j) *
        (m.choose j : Matrix (Fin n) (Fin n) K) = ∑ j ∈ Finset.range (m + 1), f j := by
    simp only [f, one_pow, mul_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul']
  rw [hleft, hright]
  let L := Finset.range (max m n + 1)
  have hn : ∑ j ∈ Finset.range (n + 1), f j = ∑ j ∈ L, f j := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right m n))) fun j _ hj => ?_
    have hn' : n < j := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj
    simp [f, pow_eq_zero_of_le hn'.le hN]
  have hm : ∑ j ∈ Finset.range (m + 1), f j = ∑ j ∈ L, f j := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left m n))) fun j _ hj => ?_
    have hm' : m < j := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj
    simp [f, Nat.choose_eq_zero_of_lt hm']
  exact hn.trans hm.symm

private theorem eval_unipotentPathEntries_sub_one_nilpotent {K : Type} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (hN : IsNilpotent N) (t : K) :
    IsNilpotent ((unipotentPathEntries N).map (Polynomial.eval t) - 1) := by
  rw [eval_unipotentPathEntries, Finset.sum_range_succ']
  have hzero : (binomialPolynomial K 0).eval t = 1 := by simp [binomialPolynomial]
  rw [hzero, pow_zero, one_smul, add_sub_cancel_right]
  let f (j : ℕ) : Matrix (Fin n) (Fin n) K := (binomialPolynomial K (j + 1)).eval t • N ^ j
  have hsum : ∑ j ∈ Finset.range n, (binomialPolynomial K (j + 1)).eval t • N ^ (j + 1) =
      (∑ j ∈ Finset.range n, f j) * N := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [f, smul_mul_assoc, pow_succ]
  rw [hsum]
  have hc : Commute N (∑ j ∈ Finset.range n, f j) := by
    apply Commute.sum_right
    intro j _
    simp only [f, Algebra.smul_def]
    have hc' : Commute (algebraMap K (Matrix (Fin n) (Fin n) K)
        ((binomialPolynomial K (j + 1)).eval t)) N :=
      Algebra.commutes _ _
    exact hc'.symm.mul_right ((Commute.refl N).pow_right j)
  obtain ⟨m, hm⟩ := hN
  exact ⟨m, by rw [hc.symm.mul_pow, hm, mul_zero]⟩

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Algebra/MvPolynomial/Degrees.lean#L91
theorem natDegree_eval₂_le {ι S K : Type*} [CommSemiring S] [CommSemiring K]
    (c : S →+* Polynomial K) (hc : ∀ a, (c a).natDegree = 0)
    (f : ι → Polynomial K) (p : MvPolynomial ι S) {D : ℕ}
    (hf : ∀ i, (f i).natDegree ≤ D) :
    (MvPolynomial.eval₂ c f p).natDegree ≤ p.totalDegree * D := by
  rw [MvPolynomial.eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [hc, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    ∑ i ∈ s.support, (f i ^ s i).natDegree ≤ ∑ i ∈ s.support, s i * D :=
      Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans
        (Nat.mul_le_mul_left _ (hf i))
    _ = (s.sum fun _ e => e) * D := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ p.totalDegree * D := Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hs)

private theorem eval_substitute_univariate {ι K : Type*} [Field K]
    (f : ι → Polynomial K) (p : MvPolynomial ι K) (t : K) :
    (MvPolynomial.eval₂ Polynomial.C f p).eval t =
      MvPolynomial.eval (fun i => (f i).eval t) p := by
  change Polynomial.evalRingHom t _ = _
  rw [MvPolynomial.eval₂_comp_left]
  have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext x; simp
  rw [hc]
  rfl

private theorem univariate_eq_zero_of_eval_range {K : Type} [Field K] {D : ℕ}
    (hcast : Set.InjOn (fun m : ℕ => (m : K)) (Set.Iic D))
    (p : Polynomial K) (hp : p.natDegree ≤ D)
    (h : ∀ m ≤ D, p.eval (m : K) = 0) : p = 0 := by
  classical
  by_contra hne
  let T := (Finset.range (D + 1)).image fun m : ℕ => (m : K)
  have hcard : T.card = D + 1 := by
    dsimp [T]
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact hcast.mono (fun m hm => Nat.le_of_lt_succ (Finset.mem_range.mp hm))
  have hroots : T.val ⊆ p.roots := by
    intro t ht
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr ht)
    exact (Polynomial.mem_roots hne).mpr (h m (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))
  have hd := Polynomial.card_le_degree_of_subset_roots hroots
  omega

/-- The powers of a unipotent element in a bounded-degree matrix group interpolate to a
polynomial path inside the group in characteristic zero or sufficiently large characteristic. -/
theorem exists_polynomial_path_of_unipotent {K : Type} [Field K] {p n D : ℕ} [CharP K p]
    (hp : p = 0 ∨ (D + 1) * n < p)
    {G : Subgroup (KacMatrixGroup K n)}
    (S : Set (MvPolynomial (Fin n × Fin n) K))
    (hG : ∀ g : KacMatrixGroup K n, g ∈ G ↔
      ∀ f ∈ S, MvPolynomial.eval (fun i => (g : Matrix (Fin n) (Fin n) K) i.1 i.2) f = 0)
    (hD : ∀ f ∈ S, f.totalDegree ≤ D)
    {g : KacMatrixGroup K n} (hg : g ∈ G)
    (hu : IsNilpotent ((g : Matrix (Fin n) (Fin n) K) - 1)) :
    ∃ (A : Matrix (Fin n) (Fin n) (Polynomial K)) (γ : K → G),
      γ 0 = 1 ∧ (γ 1 : KacMatrixGroup K n) = g ∧
      ∀ t, ((γ t : KacMatrixGroup K n) : Matrix (Fin n) (Fin n) K) =
        A.map (Polynomial.eval t) := by
  let N : Matrix (Fin n) (Fin n) K := (g : Matrix (Fin n) (Fin n) K) - 1
  let A := unipotentPathEntries N
  have hcast : Set.InjOn (fun m : ℕ => (m : K)) (Set.Iic ((D + 1) * n)) := by
    rcases hp with rfl | hp
    · let := CharP.charP_to_charZero K
      exact Nat.cast_injective.injOn
    · exact (CharP.natCast_injOn_Iio K p).mono fun _ hm => lt_of_le_of_lt hm hp
  have hn : n ≤ (D + 1) * n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hfac (j : ℕ) (hj : j ≤ n) : (j.factorial : K) ≠ 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.factorial_succ, Nat.cast_mul]
      refine mul_ne_zero ?_ (ih (Nat.le_of_succ_le hj))
      intro hz
      have h := hcast (hj.trans hn) (Nat.zero_le _) (by simpa using hz)
      omega
  have hpow (m : ℕ) : A.map (Polynomial.eval (m : K)) =
      ((g ^ m : KacMatrixGroup K n) : Matrix (Fin n) (Fin n) K) := by
    rw [eval_unipotentPathEntries_natCast N (matrix_pow_dimension_eq_zero_of_nilpotent hu) hfac,
      show N + 1 = (g : Matrix (Fin n) (Fin n) K) from sub_add_cancel _ _, Units.val_pow_eq_pow_val]
  let lift (t : K) : KacMatrixGroup K n :=
    (show IsUnit (A.map (Polynomial.eval t)) from by
      have h := (eval_unipotentPathEntries_sub_one_nilpotent N hu t).isUnit_add_one
      simpa only [sub_add_cancel] using h).unit
  have hval (t : K) : (lift t : Matrix (Fin n) (Fin n) K) = A.map (Polynomial.eval t) :=
    IsUnit.unit_spec _
  have hin (t : K) : lift t ∈ G := by
    apply (hG _).mpr
    intro f hf
    rw [hval]
    let q := MvPolynomial.eval₂ Polynomial.C (fun i => A i.1 i.2) f
    have hq_eval (u : K) : q.eval u =
        MvPolynomial.eval (fun i => (A.map (Polynomial.eval u)) i.1 i.2) f := by
      exact eval_substitute_univariate (fun i : Fin n × Fin n => A i.1 i.2) f u
    have hq : q.natDegree ≤ (D + 1) * n :=
      (natDegree_eval₂_le Polynomial.C Polynomial.natDegree_C (fun i : Fin n × Fin n => A i.1 i.2) f
        (fun i => unipotentPathEntries_natDegree_le N i.1 i.2)).trans
        (Nat.mul_le_mul_right n ((hD f hf).trans (Nat.le_succ D)))
    have hzero : q = 0 := by
      apply univariate_eq_zero_of_eval_range hcast q hq
      intro m _
      rw [hq_eval, hpow m]
      exact (hG _).mp (G.pow_mem hg m) f hf
    rw [← hq_eval, hzero, Polynomial.eval_zero]
  refine ⟨A, fun t => ⟨lift t, hin t⟩, ?_, ?_, hval⟩
  · apply Subtype.ext
    apply Units.ext
    rw [hval, ← Nat.cast_zero, hpow 0, pow_zero]
    rfl
  · apply Units.ext
    rw [hval, ← Nat.cast_one, hpow 1, pow_one]

/-- A polynomial curve over an infinite field has prime vanishing ideal. This gives the
irreducibility of the closure of the path through a unipotent element. -/
theorem isPrime_vanishingIdeal_polynomial_curve {ι K : Type*} [Field K] [Infinite K]
    (f : ι → Polynomial K) :
    (MvPolynomial.vanishingIdeal K (Set.range fun t : K => fun i => (f i).eval t)).IsPrime := by
  let φ := MvPolynomial.eval₂Hom Polynomial.C f
  suffices MvPolynomial.vanishingIdeal K (Set.range fun t : K => fun i => (f i).eval t) =
      RingHom.ker φ by rw [this]; exact RingHom.ker_isPrime φ
  ext p
  rw [MvPolynomial.mem_vanishingIdeal_iff, RingHom.mem_ker]
  constructor
  · intro h
    apply Polynomial.funext
    intro t
    change (MvPolynomial.eval₂ Polynomial.C f p).eval t = _
    rw [eval_substitute_univariate, Polynomial.eval_zero, ← MvPolynomial.aeval_eq_eval]
    exact h _ (Set.mem_range_self t)
  · intro h x ⟨t, ht⟩
    rw [← ht]
    rw [MvPolynomial.aeval_eq_eval, ← eval_substitute_univariate]
    change (φ p).eval t = 0
    rw [h, Polynomial.eval_zero]

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

private theorem formula_realize_iInf {L : Language} {α ι K : Type*} [Finite ι]
    [L.Structure K] (f : ι → L.Formula α) (v : α → K) :
    Formula.Realize (iInf f) v ↔ ∀ i, (f i).Realize v :=
  BoundedFormula.realize_iInf

private theorem formula_realize_iSup {L : Language} {α ι K : Type*} [Finite ι]
    [L.Structure K] (f : ι → L.Formula α) (v : α → K) :
    Formula.Realize (iSup f) v ↔ ∃ i, (f i).Realize v :=
  BoundedFormula.realize_iSup

/-- A list of (b) representatives is complete and has no repetitions modulo the orbit relation. -/
noncomputable def exactOrbitNumberFormula {L : Language} {α ι : Type*} [Finite ι]
    (good : L.Formula (α ⊕ ι)) (related : L.Formula ((α ⊕ ι) ⊕ ι)) (b : ℕ) :
    L.Formula α :=
  let point (i : Fin b) : α ⊕ ι → α ⊕ (Fin b × ι) := Sum.map id fun j => (i, j)
  let distinct (ij : {ij : Fin b × Fin b // ij.1 ≠ ij.2}) :
      ((α ⊕ ι) ⊕ ι) → α ⊕ (Fin b × ι) :=
    Sum.elim (point ij.1.1) (fun j => Sum.inr (ij.1.2, j))
  let covers (i : Fin b) : ((α ⊕ ι) ⊕ ι) → (α ⊕ (Fin b × ι)) ⊕ ι :=
    Sum.elim (fun w => Sum.inl (point i w)) Sum.inr
  Formula.iExs (Fin b × ι) <|
    (iInf fun i => good.relabel (point i)) ⊓
    ((iInf fun ij => (related.relabel (distinct ij)).not) ⊓
      Formula.iAlls ι ((good.relabel (Sum.map Sum.inl id)).imp
        (iSup fun i => related.relabel (covers i))))

open FirstOrder.Field FirstOrder.Ring in
/-- It suffices for a ring sentence to hold in the closures of prime fields of
unbounded characteristic. -/
theorem acf_zero_realize_of_large_prime_realize (φ : Language.ring.Sentence) (B : ℕ)
    (h : ∀ p : Nat.Primes, B < p.1 →
      letI : Fact p.1.Prime := ⟨p.2⟩
      letI := compatibleRingOfRing (AlgebraicClosure (ZMod p.1))
      φ.Realize (AlgebraicClosure (ZMod p.1))) :
    Theory.ACF 0 ⊨ᵇ φ := by
  apply ACF_zero_realize_iff_infinite_ACF_prime_realize.mpr
  have hfinite : {p : Nat.Primes | p.1 ≤ B}.Finite :=
    (Set.finite_le_nat B).preimage Subtype.val_injective.injOn
  apply (Set.infinite_univ.sdiff hfinite).mono
  intro p hp
  have hpB : B < p.1 := Nat.lt_of_not_ge hp.2
  let : Fact p.1.Prime := ⟨p.2⟩
  let := compatibleRingOfRing (AlgebraicClosure (ZMod p.1))
  exact (ACF_isComplete (.inl p.2)).realize_sentence_iff φ
    (AlgebraicClosure (ZMod p.1)) |>.mp (h p hpB)

section RingFormulas

open FirstOrder.Ring

private noncomputable def ringEqual {α : Type} (f g : FreeCommRing α) :
    Language.ring.Formula α :=
  (termOfFreeCommRing f).equal (termOfFreeCommRing g)

private theorem realize_ringEqual {α K : Type} [Field K] [CompatibleRing K]
    (f g : FreeCommRing α) (v : α → K) :
    (ringEqual f g).Realize v ↔ FreeCommRing.lift v f = FreeCommRing.lift v g := by
  simp only [ringEqual, Formula.realize_equal, realize_termOfFreeCommRing]

private noncomputable def entriesEqual {α ι : Type} [Finite ι]
    (f g : ι → FreeCommRing α) : Language.ring.Formula α :=
  iInf fun i => ringEqual (f i) (g i)

private theorem realize_entriesEqual {α ι K : Type} [Finite ι] [Field K] [CompatibleRing K]
    (f g : ι → FreeCommRing α) (v : α → K) :
    (entriesEqual f g).Realize v ↔ ∀ i, FreeCommRing.lift v (f i) = FreeCommRing.lift v (g i) := by
  simp only [entriesEqual, formula_realize_iInf, realize_ringEqual]

private abbrev MatrixIndices (n : ℕ) := Fin n × Fin n

private def matrixVariables {α : Type} {n : ℕ} (name : MatrixIndices n → α) :
    Matrix (Fin n) (Fin n) (FreeCommRing α) :=
  fun i j => FreeCommRing.of (name (i, j))

private theorem eval_matrixVariables {α K : Type} [Field K] {n : ℕ}
    (name : MatrixIndices n → α) (v : α → K) :
    (matrixVariables name).map (FreeCommRing.lift v) = fun i j => v (name (i, j)) := by
  ext i j
  exact FreeCommRing.lift_of v (name (i, j))

private noncomputable def inversePair {α : Type} {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (FreeCommRing α)) : Language.ring.Formula α :=
  (entriesEqual (fun p : MatrixIndices n => (A * B) p.1 p.2) (fun p => (1 : Matrix _ _ _) p.1 p.2)) ⊓
    (entriesEqual (fun p : MatrixIndices n => (B * A) p.1 p.2) (fun p => (1 : Matrix _ _ _) p.1 p.2))

private theorem realize_inversePair {α K : Type} [Field K] [CompatibleRing K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (FreeCommRing α)) (v : α → K) :
    (inversePair A B).Realize v ↔
      A.map (FreeCommRing.lift v) * B.map (FreeCommRing.lift v) = 1 ∧
        B.map (FreeCommRing.lift v) * A.map (FreeCommRing.lift v) = 1 := by
  simp only [inversePair, Formula.realize_inf, realize_entriesEqual, Prod.forall, ← Matrix.map_mul]
  have h (M : Matrix (Fin n) (Fin n) (FreeCommRing α)) :
      (∀ i j, FreeCommRing.lift v (M i j) = FreeCommRing.lift v ((1 : Matrix _ _ _) i j)) ↔
        M.map (FreeCommRing.lift v) = 1 := by
    rw [← Matrix.map_one (FreeCommRing.lift v) (map_zero _) (map_one _)]
    constructor
    · exact Matrix.ext
    · intro he i j
      exact congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) he
  rw [h, h]

/-- The positions of the coefficients in a family of polynomial supports. -/
abbrev CoefficientIndices {ι δ : Type} (mons : δ → Finset (ι →₀ ℕ)) :=
  Σ d, mons d

/-- Reconstruct a polynomial from its specified monomials and their coefficients. -/
noncomputable def polynomialWithCoefficients {ι δ K : Type} [Field K]
    (mons : δ → Finset (ι →₀ ℕ)) (c : CoefficientIndices mons → K) (d : δ) :
    MvPolynomial ι K :=
  ∑ e : mons d, MvPolynomial.monomial e.1 (c ⟨d, e⟩)

private noncomputable def equationsFormula {α ι δ : Type} [Fintype ι] [Finite δ]
    (mons : δ → Finset (ι →₀ ℕ)) (c : CoefficientIndices mons → α)
    (terms : ι → FreeCommRing α) : Language.ring.Formula α :=
  iInf fun d => ringEqual
    (∑ e : mons d, FreeCommRing.of (c ⟨d, e⟩) * ∏ i, terms i ^ e.1 i) 0

private theorem realize_equationsFormula {α ι δ K : Type} [Fintype ι] [Finite δ]
    [Field K] [CompatibleRing K] (mons : δ → Finset (ι →₀ ℕ))
    (c : CoefficientIndices mons → α) (terms : ι → FreeCommRing α) (v : α → K) :
    (equationsFormula mons c terms).Realize v ↔ ∀ d,
      MvPolynomial.eval (fun i => FreeCommRing.lift v (terms i))
        (polynomialWithCoefficients mons (v ∘ c) d) = 0 := by
  simp only [equationsFormula, formula_realize_iInf, realize_ringEqual, map_zero, map_sum,
    map_mul, map_prod, map_pow, FreeCommRing.lift_of, polynomialWithCoefficients,
    MvPolynomial.eval_monomial, Function.comp_apply]
  apply forall_congr'
  intro d
  have heq : ∀ e : mons d,
      (∏ i, FreeCommRing.lift v (terms i) ^ e.1 i) =
        e.1.prod fun i a => FreeCommRing.lift v (terms i) ^ a := by
    intro e
    exact (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
      have hz : e.1 i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [hz]).symm
  simp only [heq]

private theorem polynomialWithCoefficients_eq {ι δ K : Type} [Field K]
    (f : δ → MvPolynomial ι K) (d : δ) :
    polynomialWithCoefficients (fun d => (f d).support) (fun i => (f i.1).coeff i.2.1) d =
      f d := by
  change (∑ e : (f d).support, MvPolynomial.monomial e.1 ((f d).coeff e.1)) = f d
  exact (Finset.sum_coe_sort (f d).support (fun e => MvPolynomial.monomial e ((f d).coeff e))).trans
    (MvPolynomial.as_sum (f d)).symm

private noncomputable def signedPowerTerm {α : Type} (s t : FreeCommRing α) (a : ℤ) :
    FreeCommRing α :=
  if 0 ≤ a then s ^ a.natAbs else t ^ a.natAbs

private theorem eval_signedPowerTerm {α K : Type} [Field K] (s t : FreeCommRing α)
    (a : ℤ) (v : α → K) (u : Kˣ) (hs : FreeCommRing.lift v s = (u : K))
    (ht : FreeCommRing.lift v t = (↑(u⁻¹ : Kˣ) : K)) :
    FreeCommRing.lift v (signedPowerTerm s t a) = (↑(u ^ a : Kˣ) : K) := by
  cases a <;>
    simp [signedPowerTerm, hs, ht, zpow_negSucc, Units.val_pow_eq_pow_val, inv_pow]

/-- Use the dual coordinate action when `dual` is true and the standard action otherwise. -/
def coordinateAction {K : Type} [Field K] {n : ℕ} (dual : Bool) :
    KacMatrixGroup K n → (Fin n → K) → Fin n → K :=
  if dual then S_mo_289073.dualAct else S_mo_289073.stdAct

private noncomputable def fixedByMatrixFormula {α : Type} {n : ℕ} (dual : Bool)
    (A : Matrix (Fin n) (Fin n) (FreeCommRing α)) (x : Fin n → FreeCommRing α) :
    Language.ring.Formula α :=
  entriesEqual ((if dual then A.transpose else A).mulVec x) x

private theorem realize_fixedByMatrixFormula {α K : Type} [Field K] [CompatibleRing K] {n : ℕ}
    (dual : Bool) (A : Matrix (Fin n) (Fin n) (FreeCommRing α)) (x : Fin n → FreeCommRing α)
    (v : α → K) :
    (fixedByMatrixFormula dual A x).Realize v ↔
      ((if dual then A.transpose else A).map (FreeCommRing.lift v)).mulVec
        (fun i => FreeCommRing.lift v (x i)) = fun i => FreeCommRing.lift v (x i) := by
  simp only [fixedByMatrixFormula, realize_entriesEqual, funext_iff, Matrix.mulVec, dotProduct,
    Matrix.map_apply, map_sum, map_mul]

private noncomputable def matrixEquationsFormula {α δ : Type} [Finite δ] {n : ℕ}
    (mons : δ → Finset (MatrixIndices n →₀ ℕ)) (c : CoefficientIndices mons → α)
    (A : Matrix (Fin n) (Fin n) (FreeCommRing α)) : Language.ring.Formula α :=
  equationsFormula mons c fun p => A p.1 p.2

private theorem realize_matrixEquationsFormula {α δ K : Type} [Finite δ] [Field K]
    [CompatibleRing K] {n : ℕ} (mons : δ → Finset (MatrixIndices n →₀ ℕ))
    (c : CoefficientIndices mons → α) (A : Matrix (Fin n) (Fin n) (FreeCommRing α))
    (v : α → K) :
    (matrixEquationsFormula mons c A).Realize v ↔ ∀ d,
      MvPolynomial.eval (fun p => (A.map (FreeCommRing.lift v)) p.1 p.2)
        (polynomialWithCoefficients mons (v ∘ c) d) = 0 :=
  realize_equationsFormula mons c (fun p => A p.1 p.2) v

private abbrev BasisVariables (n : ℕ) := Bool × MatrixIndices n

private def basisVariableMatrix {α : Type} {n : ℕ} (b : Bool) :
    Matrix (Fin n) (Fin n) (FreeCommRing (α ⊕ BasisVariables n)) :=
  matrixVariables fun p => Sum.inr (b, p)

private theorem eval_basisVariableMatrix {α K : Type} [Field K] {n : ℕ}
    (b : Bool) (v : α → K) (w : BasisVariables n → K) :
    (basisVariableMatrix b).map (FreeCommRing.lift (Sum.elim v w)) =
      (fun i j => w (b, i, j) : Matrix (Fin n) (Fin n) K) :=
  eval_matrixVariables _ _

private def basisVariableMatrixWithScalar {α : Type} {n : ℕ} (b : Bool) :
    Matrix (Fin n) (Fin n) (FreeCommRing ((α ⊕ BasisVariables n) ⊕ Bool)) :=
  matrixVariables fun p => Sum.inl (Sum.inr (b, p))

private noncomputable def diagonalPowerTerms {α : Type} {n : ℕ} (a : Fin n → ℤ) :
    Matrix (Fin n) (Fin n) (FreeCommRing ((α ⊕ BasisVariables n) ⊕ Bool)) :=
  Matrix.diagonal fun i => signedPowerTerm
    (FreeCommRing.of (Sum.inr false)) (FreeCommRing.of (Sum.inr true)) (a i)

private noncomputable def cocharacterWitnessFormula {α δ : Type} [Finite δ] {n : ℕ}
    (mons : δ → Finset (MatrixIndices n →₀ ℕ)) (c : CoefficientIndices mons → α)
    (x : Fin n → α) (dual : Bool) (a : Fin n → ℤ) : Language.ring.Formula α :=
  Formula.iExs (BasisVariables n) <|
    inversePair (basisVariableMatrix false) (basisVariableMatrix true) ⊓
    (Formula.iAlls Bool <|
      let t := FreeCommRing.of (Sum.inr false)
      let tInv := FreeCommRing.of (Sum.inr true)
      let A := basisVariableMatrixWithScalar false * diagonalPowerTerms a *
        basisVariableMatrixWithScalar true
      (ringEqual (t * tInv) 1).imp
        (matrixEquationsFormula mons (fun i => Sum.inl (Sum.inl (c i))) A ⊓
          fixedByMatrixFormula dual A (fun i => FreeCommRing.of (Sum.inl (Sum.inl (x i))))))

private theorem eval_diagonalPowerTerms {α K : Type} [Field K] {n : ℕ} (a : Fin n → ℤ)
    (v : (α ⊕ BasisVariables n) ⊕ Bool → K) (t : Kˣ)
    (ht : v (Sum.inr false) = (t : K)) (htInv : v (Sum.inr true) = ((t⁻¹ : Kˣ) : K)) :
    (diagonalPowerTerms a).map (FreeCommRing.lift v) =
      Matrix.diagonal (fun i => ((t ^ a i : Kˣ) : K)) := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    simp only [diagonalPowerTerms, Matrix.map_apply, Matrix.diagonal_apply_eq]
    exact eval_signedPowerTerm _ _ _ v t (by simpa only [FreeCommRing.lift_of] using ht)
      (by simpa only [FreeCommRing.lift_of] using htInv)
  · simp [diagonalPowerTerms, Matrix.diagonal_apply_ne _ h]

open S_mo_289073 in
theorem fixedBy_coe_matrix_iff {K : Type} [Field K] {n : ℕ} (dual : Bool)
    (g : KacMatrixGroup K n) (x : Fin n → K) :
    (if dual then (g : Matrix (Fin n) (Fin n) K).transpose else
      (g : Matrix (Fin n) (Fin n) K)).mulVec x = x ↔ coordinateAction dual g x = x := by
  cases dual
  · rfl
  · change (g : Matrix (Fin n) (Fin n) K).transpose.mulVec x = x ↔ dualAct g x = x
    rw [dualAct_eq_self_iff_fixedVectorEquation, funext_iff]
    simp [fixedVectorEquation, Matrix.mulVec, dotProduct, sub_eq_zero]

open S_mo_289073 in
private theorem realize_cocharacterWitnessFormula {α δ K : Type} [Finite δ] [Field K]
    [CompatibleRing K] {n : ℕ} (mons : δ → Finset (MatrixIndices n →₀ ℕ))
    (c : CoefficientIndices mons → α) (x : Fin n → α) (dual : Bool)
    (a : Fin n → ℤ) (v : α → K) (G : Subgroup (KacMatrixGroup K n))
    (hG : ∀ g : KacMatrixGroup K n, g ∈ G ↔
      ∀ d, MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
        (polynomialWithCoefficients mons (v ∘ c) d) = 0) :
    (cocharacterWitnessFormula mons c x dual a).Realize v ↔
      ∃ P : KacMatrixGroup K n,
        ∀ t : Kˣ, ∃ g ∈ G,
          (g : Matrix (Fin n) (Fin n) K) = (P : Matrix (Fin n) (Fin n) K) *
            Matrix.diagonal (fun i => ((t ^ a i : Kˣ) : K)) *
            ((P⁻¹ : KacMatrixGroup K n) : Matrix (Fin n) (Fin n) K) ∧
          coordinateAction dual g (v ∘ x) = v ∘ x := by
  classical
  rw [cocharacterWitnessFormula, Formula.realize_iExs]
  simp only [Formula.realize_inf, realize_inversePair, basisVariableMatrix, eval_matrixVariables,
    Formula.realize_iAlls, Formula.realize_imp, realize_ringEqual, map_mul, map_one,
    FreeCommRing.lift_of, Sum.elim_inr]
  let left (w : BasisVariables n → K) : Matrix (Fin n) (Fin n) K := fun i j => w (false, i, j)
  let right (w : BasisVariables n → K) : Matrix (Fin n) (Fin n) K := fun i j => w (true, i, j)
  have evalBody (w : BasisVariables n → K) (s : Bool → K) (t : Kˣ)
      (hs : s false = (t : K)) (hsInv : s true = ((t⁻¹ : Kˣ) : K))
      (P : KacMatrixGroup K n)
      (hP : (P : Matrix (Fin n) (Fin n) K) = left w)
      (hPInv : ((P⁻¹ : KacMatrixGroup K n) : Matrix (Fin n) (Fin n) K) = right w) :
      let A := basisVariableMatrixWithScalar false * diagonalPowerTerms a *
        basisVariableMatrixWithScalar true
      (matrixEquationsFormula mons (fun i => Sum.inl (Sum.inl (c i))) A).Realize
          (Sum.elim (Sum.elim v w) s) ∧
        (fixedByMatrixFormula dual A (fun i => FreeCommRing.of (Sum.inl (Sum.inl (x i))))).Realize
          (Sum.elim (Sum.elim v w) s) ↔
        conjugateCocharacter P a t ∈ G ∧
          coordinateAction dual (conjugateCocharacter P a t) (v ∘ x) = v ∘ x := by
    dsimp only
    rw [realize_matrixEquationsFormula, realize_fixedByMatrixFormula]
    let V := Sum.elim (Sum.elim v w) s
    let B := basisVariableMatrixWithScalar (α := α) false * diagonalPowerTerms a *
      basisVariableMatrixWithScalar true
    have hB : B.map (FreeCommRing.lift V) =
        (conjugateCocharacter P a t : Matrix (Fin n) (Fin n) K) := by
      dsimp only [B, basisVariableMatrixWithScalar]
      rw [Matrix.map_mul, Matrix.map_mul, eval_diagonalPowerTerms a V t hs hsInv,
        eval_matrixVariables, eval_matrixVariables]
      change left w * _ * right w = _
      rw [← hP, ← hPInv]
      rfl
    have hdual : ((if dual then B.transpose else B).map (FreeCommRing.lift V)) =
        if dual then (B.map (FreeCommRing.lift V)).transpose else
          B.map (FreeCommRing.lift V) := by
      cases dual <;> rfl
    rw [hdual, hB]
    simp only [FreeCommRing.lift_of, Sum.elim_inl, ← Function.comp_def]
    exact and_congr (hG _).symm (fixedBy_coe_matrix_iff dual _ _)
  have hex (P : KacMatrixGroup K n) (t : Kˣ) :
      (∃ g ∈ G,
        (g : Matrix (Fin n) (Fin n) K) = (P : Matrix (Fin n) (Fin n) K) *
          Matrix.diagonal (fun i => ((t ^ a i : Kˣ) : K)) *
          ((P⁻¹ : KacMatrixGroup K n) : Matrix (Fin n) (Fin n) K) ∧
        coordinateAction dual g (v ∘ x) = v ∘ x) ↔
      conjugateCocharacter P a t ∈ G ∧
        coordinateAction dual (conjugateCocharacter P a t) (v ∘ x) = v ∘ x := by
    constructor
    · rintro ⟨g, hg, hm, hf⟩
      have heq : g = conjugateCocharacter P a t := Units.ext hm
      exact heq ▸ ⟨hg, hf⟩
    · rintro ⟨hg, hf⟩
      exact ⟨_, hg, rfl, hf⟩
  constructor
  · rintro ⟨w, ⟨hleft, hright⟩, hw⟩
    let P : KacMatrixGroup K n := ⟨left w, right w, hleft, hright⟩
    refine ⟨P, fun t => (hex P t).mpr ?_⟩
    let s : Bool → K := fun tag => if tag then ((t⁻¹ : Kˣ) : K) else (t : K)
    exact (evalBody w s t rfl rfl P rfl rfl).mp (hw s t.val_inv)
  · rintro ⟨P, hP⟩
    let w : BasisVariables n → K := fun p => if p.1 then
      ((P⁻¹ : KacMatrixGroup K n) : Matrix (Fin n) (Fin n) K) p.2.1 p.2.2
      else (P : Matrix (Fin n) (Fin n) K) p.2.1 p.2.2
    refine ⟨w, ⟨P.mul_inv, P.inv_mul⟩, fun s hs => ?_⟩
    let t : Kˣ := ⟨s false, s true, hs, by rwa [mul_comm]⟩
    exact (evalBody w s t rfl rfl P rfl rfl).mpr ((hex P t).mp (hP t))

private theorem polynomialWithCoefficients_totalDegree_le {ι δ K : Type} [Field K]
    (mons : δ → Finset (ι →₀ ℕ)) (c : CoefficientIndices mons → K) (d : δ) (D : ℕ)
    (hD : ∀ e ∈ mons d, (e.sum fun _ k => k) ≤ D) :
    (polynomialWithCoefficients mons c d).totalDegree ≤ D := by
  apply MvPolynomial.totalDegree_finsetSum_le
  exact fun e _ => (MvPolynomial.totalDegree_monomial_le _ _).trans (hD e.1 e.2)

open S_mo_289073 in
/-- For fixed supports of the group equations the quasifree locus is given by one formula
with the coefficients of those equations as free parameters. -/
theorem exists_quasifree_formula {δ : Type} [Finite δ] {n : ℕ}
    (mons : δ → Finset (MatrixIndices n →₀ ℕ)) (D : ℕ) (h1 : 1 ≤ D)
    (hD : ∀ d, ∀ e ∈ mons d, (e.sum fun _ k => k) ≤ D) :
    ∃ φ : Bool → Language.ring.Formula (CoefficientIndices mons ⊕ Fin n),
      ∀ (K : Type) [Field K] [Infinite K] [CompatibleRing K]
        (c : CoefficientIndices mons → K) (G : Subgroup (KacMatrixGroup K n)),
        (∀ g : KacMatrixGroup K n, g ∈ G ↔
          ∀ d, MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
            (polynomialWithCoefficients mons c d) = 0) →
        ∀ (dual : Bool) (x : Fin n → K),
          (φ dual).Realize (Sum.elim c x) ↔ IsQuasifree G (coordinateAction dual) x := by
  classical
  obtain ⟨A, _, hTest⟩ := exists_finite_quasifree_test n D
  refine ⟨fun dual => (show Language.ring.Formula _ from
    iSup fun a : A => cocharacterWitnessFormula mons Sum.inl Sum.inr dual a.1).not,
    fun K _ _ _ c G hG dual x => ?_⟩
  let S := Set.range (polynomialWithCoefficients mons c)
  let E (i j : Fin n) : MatrixIndices n := if dual then (j, i) else (i, j)
  have hs (g : KacMatrixGroup K n) : g ∈ G ↔
      ∀ f ∈ S, MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2) f = 0 := by
    rw [hG]
    constructor
    · rintro h _ ⟨d, rfl⟩
      exact h d
    · intro h d
      exact h _ (Set.mem_range_self d)
  have hd (f : MvPolynomial (MatrixIndices n) K) (hf : f ∈ S) : f.totalDegree ≤ D := by
    obtain ⟨d, rfl⟩ := hf
    exact polynomialWithCoefficients_totalDegree_le mons c d D (hD d)
  have hFixed (g : KacMatrixGroup K n) : coordinateAction dual g x = x ↔
      ∀ i, MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
        (fixedVectorEquation x i (E i)) = 0 := by
    cases dual
    · exact stdAct_eq_self_iff_fixedVectorEquation g x
    · exact dualAct_eq_self_iff_fixedVectorEquation g x
  have hCoefficients : (Sum.elim c x : CoefficientIndices mons ⊕ Fin n → K) ∘ Sum.inl = c := rfl
  have hRealize (a : A) :=
    realize_cocharacterWitnessFormula mons Sum.inl Sum.inr dual a.1 (Sum.elim c x) G
      (by rwa [hCoefficients])
  rw [hTest K G S (coordinateAction dual) x E hs hFixed hd h1, Formula.realize_not, formula_realize_iSup]
  apply not_congr
  simp only [hRealize]
  constructor
  · rintro ⟨a, P, hP⟩
    exact ⟨P, a.1, a.2, hP⟩
  · rintro ⟨P, a, ha, hP⟩
    exact ⟨⟨a, ha⟩, P, hP⟩

private noncomputable def vectorImageFormula {α : Type} {n : ℕ} (dual : Bool)
    (A B : Matrix (Fin n) (Fin n) (FreeCommRing α)) (x y : Fin n → FreeCommRing α) :
    Language.ring.Formula α :=
  entriesEqual ((if dual then B.transpose else A).mulVec x) y

private theorem realize_vectorImageFormula {α K : Type} [Field K] [CompatibleRing K] {n : ℕ}
    (dual : Bool) (A B : Matrix (Fin n) (Fin n) (FreeCommRing α)) (x y : Fin n → FreeCommRing α)
    (v : α → K) :
    (vectorImageFormula dual A B x y).Realize v ↔
      ((if dual then B.transpose else A).map (FreeCommRing.lift v)).mulVec
        (fun i => FreeCommRing.lift v (x i)) = fun i => FreeCommRing.lift v (y i) := by
  simp only [vectorImageFormula, realize_entriesEqual, funext_iff, Matrix.mulVec, dotProduct,
    Matrix.map_apply, map_sum, map_mul]

private noncomputable def orbitRelationFormula {δ : Type} [Finite δ] {n : ℕ}
    (mons : δ → Finset (MatrixIndices n →₀ ℕ)) (dual : Bool) :
    Language.ring.Formula ((CoefficientIndices mons ⊕ Fin n) ⊕ Fin n) :=
  Formula.iExs (BasisVariables n) <|
    let A := basisVariableMatrix false
    let B := basisVariableMatrix true
    (inversePair A B) ⊓
      ((matrixEquationsFormula mons (fun i => Sum.inl (Sum.inl (Sum.inl i))) A) ⊓
        vectorImageFormula dual A B
          (fun i => FreeCommRing.of (Sum.inl (Sum.inl (Sum.inr i))))
          (fun i => FreeCommRing.of (Sum.inl (Sum.inr i))))

open S_mo_289073 in
private theorem realize_orbitRelationFormula {δ K : Type} [Finite δ] [Field K]
    [CompatibleRing K] {n : ℕ} (mons : δ → Finset (MatrixIndices n →₀ ℕ)) (dual : Bool)
    (c : CoefficientIndices mons → K) (G : Subgroup (KacMatrixGroup K n))
    (hG : ∀ g : KacMatrixGroup K n, g ∈ G ↔
      ∀ d, MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
        (polynomialWithCoefficients mons c d) = 0)
    (x y : Fin n → K) :
    (orbitRelationFormula mons dual).Realize (Sum.elim (Sum.elim c x) y) ↔
      y ∈ orbitOf G (coordinateAction dual) x := by
  rw [orbitRelationFormula, Formula.realize_iExs]
  let A (w : BasisVariables n → K) : Matrix (Fin n) (Fin n) K := fun i j => w (false, i, j)
  let B (w : BasisVariables n → K) : Matrix (Fin n) (Fin n) K := fun i j => w (true, i, j)
  have hmap (w : BasisVariables n → K) :
      ((if dual then (basisVariableMatrix true).transpose else basisVariableMatrix false).map
          (FreeCommRing.lift (Sum.elim (Sum.elim (Sum.elim c x) y) w))) =
        if dual then (B w).transpose else A w := by
    ext i j
    cases dual
    · simp [A, basisVariableMatrix, matrixVariables, Matrix.map_apply]
    · simp [B, basisVariableMatrix, matrixVariables, Matrix.map_apply, Matrix.transpose_apply]
      rfl
  simp only [Formula.realize_inf, realize_inversePair, realize_matrixEquationsFormula,
    realize_vectorImageFormula, hmap, eval_basisVariableMatrix,
    FreeCommRing.lift_of, Sum.elim_inl, Function.comp_def]
  constructor
  · rintro ⟨w, ⟨hA, hB⟩, hw, hxy⟩
    let g : KacMatrixGroup K n := ⟨A w, B w, hA, hB⟩
    have hg : g ∈ G := (hG g).mpr hw
    exact ⟨g, hg, by cases dual <;> exact hxy⟩
  · rintro ⟨g, hg, hxy⟩
    let w : BasisVariables n → K := fun p => if p.1 then
      ((g⁻¹ : KacMatrixGroup K n) : Matrix (Fin n) (Fin n) K) p.2.1 p.2.2
      else (g : Matrix (Fin n) (Fin n) K) p.2.1 p.2.2
    exact ⟨w, ⟨g.mul_inv, g.inv_mul⟩, (hG g).mp hg, by cases dual <;> exact hxy⟩

open S_mo_289073 in
private theorem coordinateAction_one_mul {K : Type} [Field K] {n : ℕ} (dual : Bool) :
    (∀ x : Fin n → K, coordinateAction dual (1 : KacMatrixGroup K n) x = x) ∧
      ∀ (g h : KacMatrixGroup K n) (x : Fin n → K),
        coordinateAction dual (g * h) x = coordinateAction dual g (coordinateAction dual h x) := by
  cases dual
  · refine ⟨fun _ => Matrix.one_mulVec _, fun g h x => ?_⟩
    simpa only [coordinateAction, if_false, Bool.false_eq_true, stdAct, Units.val_mul] using
      (Matrix.mulVec_mulVec x (g : Matrix (Fin n) (Fin n) K) (h : Matrix (Fin n) (Fin n) K)).symm
  · constructor
    · intro x
      simp [coordinateAction, dualAct]
    · intro g h x
      simp only [coordinateAction, if_true, dualAct, mul_inv_rev, Units.val_mul,
        Matrix.transpose_mul, Matrix.mulVec_mulVec]

private def groupVariableMatrix {α : Type} {n : ℕ} (tag : Fin 4) :
    Matrix (Fin n) (Fin n) (FreeCommRing (α ⊕ (Fin 4 × MatrixIndices n))) :=
  matrixVariables fun p => Sum.inr (tag, p)

private noncomputable def subgroupFormula {δ : Type} [Finite δ] {n : ℕ}
    (mons : δ → Finset (MatrixIndices n →₀ ℕ)) : Language.ring.Formula (CoefficientIndices mons) :=
  (matrixEquationsFormula mons id (1 : Matrix (Fin n) (Fin n) _)) ⊓
    (Formula.iAlls (Fin 4 × MatrixIndices n) <|
      let A := groupVariableMatrix 0
      let AInv := groupVariableMatrix 1
      let B := groupVariableMatrix 2
      let BInv := groupVariableMatrix 3
      ((inversePair A AInv) ⊓ ((inversePair B BInv) ⊓
        ((matrixEquationsFormula mons Sum.inl A) ⊓ (matrixEquationsFormula mons Sum.inl B)))).imp
        (matrixEquationsFormula mons Sum.inl (A * BInv)))

private theorem realize_subgroupFormula {δ K : Type} [Finite δ] [Field K] [CompatibleRing K]
    {n : ℕ} (mons : δ → Finset (MatrixIndices n →₀ ℕ)) (c : CoefficientIndices mons → K) :
    (subgroupFormula mons).Realize c ↔
      ∃ G : Subgroup (KacMatrixGroup K n),
        ∀ g : KacMatrixGroup K n, g ∈ G ↔
          ∀ d, MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
            (polynomialWithCoefficients mons c d) = 0 := by
  let eqs (A : Matrix (Fin n) (Fin n) K) : Prop :=
    ∀ d, MvPolynomial.eval (fun p => A p.1 p.2) (polynomialWithCoefficients mons c d) = 0
  let lift := FreeCommRing.lift c
  have hone : (matrixEquationsFormula mons id (1 : Matrix (Fin n) (Fin n) _)).Realize c ↔
      eqs 1 := by
    rw [realize_matrixEquationsFormula, Matrix.map_one lift (map_zero _) (map_one _)]
    rfl
  rw [subgroupFormula, Formula.realize_inf, hone, Formula.realize_iAlls]
  let eval (w : Fin 4 × MatrixIndices n → K) (tag : Fin 4) : Matrix (Fin n) (Fin n) K :=
    fun i j => w (tag, i, j)
  have heval (w : Fin 4 × MatrixIndices n → K) (tag : Fin 4) :
      (groupVariableMatrix tag).map (FreeCommRing.lift (Sum.elim c w)) = eval w tag :=
    eval_matrixVariables _ _
  simp only [Formula.realize_imp, Formula.realize_inf, realize_inversePair,
    realize_matrixEquationsFormula, Matrix.map_mul, heval]
  constructor
  · rintro ⟨h1, hmul⟩
    have hdiv (g h : KacMatrixGroup K n) (hg : eqs g) (hh : eqs h) :
        eqs (g / h : KacMatrixGroup K n) := by
      let matrices : Fin 4 → Matrix (Fin n) (Fin n) K :=
        ![g, ↑(g⁻¹ : KacMatrixGroup K n), h,
          ↑(h⁻¹ : KacMatrixGroup K n)]
      let w : Fin 4 × MatrixIndices n → K := fun p => matrices p.1 p.2.1 p.2.2
      have h0 : eval w 0 = (g : Matrix (Fin n) (Fin n) K) := by
        ext i j
        rfl
      have h1' : eval w 1 = ((g⁻¹ : KacMatrixGroup K n) : Matrix (Fin n) (Fin n) K) := by
        ext i j
        rfl
      have h2 : eval w 2 = (h : Matrix (Fin n) (Fin n) K) := by
        ext i j
        rfl
      have h3 : eval w 3 = ((h⁻¹ : KacMatrixGroup K n) : Matrix (Fin n) (Fin n) K) := by
        ext i j
        rfl
      have hspec := hmul w
      have hcoe : (fun a => Sum.elim c w a) ∘ Sum.inl = c := rfl
      rw [h0, h1', h2, h3, hcoe] at hspec
      simpa only [div_eq_mul_inv, Units.val_mul] using
        hspec ⟨⟨g.mul_inv, g.inv_mul⟩, ⟨h.mul_inv, h.inv_mul⟩, hg, hh⟩
    have hinv (g : KacMatrixGroup K n) (hg : eqs g) :
        eqs (↑(g⁻¹ : KacMatrixGroup K n)) := by
      simpa only [one_div] using hdiv 1 g h1 hg
    let G : Subgroup (KacMatrixGroup K n) :=
      { carrier := {g | eqs g}
        one_mem' := h1
        mul_mem' := fun {g h} hg hh => by
          change eqs (↑(g * h : KacMatrixGroup K n))
          simpa only [div_inv_eq_mul] using hdiv g h⁻¹ hg (hinv h hh)
        inv_mem' := fun {g} hg => hinv g hg }
    exact ⟨G, fun g => by change eqs g ↔ _; rfl⟩
  · rintro ⟨G, hG⟩
    refine ⟨(hG 1).mp G.one_mem, ?_⟩
    rintro w ⟨⟨hA, hAInv⟩, ⟨hB, hBInv⟩, hEqA, hEqB⟩
    let g : KacMatrixGroup K n := ⟨eval w 0, eval w 1, hA, hAInv⟩
    let h : KacMatrixGroup K n := ⟨eval w 2, eval w 3, hB, hBInv⟩
    exact (hG (g * h⁻¹)).mp (G.mul_mem ((hG g).mpr hEqA) (G.inv_mem ((hG h).mpr hEqB)))

/-- A matrix subgroup defined by finitely many equations of total degree at most (D). -/
def HasEquationsOfDegree {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) (D : ℕ) : Prop :=
  ∃ S : Finset (MvPolynomial (MatrixIndices n) K), (∀ f ∈ S, f.totalDegree ≤ D) ∧
    ∀ g : KacMatrixGroup K n, g ∈ G ↔
      ∀ f ∈ S, MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2) f = 0

open S_mo_289073 in
private theorem realize_matrix_coefficients {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n))
    (P : Finset (MvPolynomial (MatrixIndices n) K))
    (hP : ∀ g : KacMatrixGroup K n, g ∈ G ↔
      ∀ f ∈ P, MvPolynomial.eval (fun p => g.val p.1 p.2) f = 0) :
    let mons (i : ↥P) := i.val.support
    let c : CoefficientIndices mons → K := fun i => i.1.val.coeff i.2.val
    ∀ g : KacMatrixGroup K n, g ∈ G ↔
      ∀ i, MvPolynomial.eval (fun p => g.val p.1 p.2) (polynomialWithCoefficients mons c i) = 0 := by
  intro mons c g
  simpa only [show ∀ i : ↥P, polynomialWithCoefficients mons c i = i.val from
    polynomialWithCoefficients_eq Subtype.val, Subtype.forall] using hP g

private theorem support_degree_bound {K : Type} [Field K] {ι : Type}
    {P : Finset (MvPolynomial ι K)} {D : ℕ} (hP : ∀ f ∈ P, f.totalDegree ≤ D)
    (i : ↥P) (e : ι →₀ ℕ) (he : e ∈ i.val.support) : e.sum (fun _ k => k) ≤ D :=
  (MvPolynomial.le_totalDegree he).trans (hP i.val i.property)

open S_mo_289073 FirstOrder.Field in
private theorem characteristicZero_of_ringFormulas {n : ℕ}
    (R : ∀ (K : Type) [Field K], Subgroup (KacMatrixGroup K n) → Bool → Prop)
    (hFormula : ∀ {δ : Type} [Finite δ] (mons : δ → Finset (MatrixIndices n →₀ ℕ)) (D : ℕ),
      1 ≤ D → (∀ i, ∀ e ∈ mons i, e.sum (fun _ k => k) ≤ D) →
      ∃ φ : Bool → Language.ring.Formula (CoefficientIndices mons),
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CompatibleRing K]
        (c : CoefficientIndices mons → K) (G : Subgroup (KacMatrixGroup K n)),
        (∀ g : KacMatrixGroup K n, g ∈ G ↔
          ∀ i, MvPolynomial.eval (fun p => g.val p.1 p.2) (polynomialWithCoefficients mons c i) = 0) →
        ∀ dual, (φ dual).Realize c ↔ R K G dual)
    (hPrime : ∀ D, ∃ B, ∀ p : Nat.Primes, B < p.1 →
      letI : Fact p.1.Prime := ⟨p.2⟩
      let K := AlgebraicClosure (ZMod p.1)
      ∀ G : Subgroup (KacMatrixGroup K n), HasEquationsOfDegree G D →
        (R K G false ↔ R K G true))
    (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (G : Subgroup (KacMatrixGroup K n)) (hG : IsAlgebraicSubgroup K n G) :
    R K G false ↔ R K G true := by
  classical
  let := compatibleRingOfRing K
  obtain ⟨P, hP⟩ := exists_finite_equations hG
  let δ := ↥P
  let mons (i : δ) := i.val.support
  let D := max 1 (P.sup MvPolynomial.totalDegree)
  have hD (f : MvPolynomial (MatrixIndices n) K) (hf : f ∈ P) : f.totalDegree ≤ D :=
    (Finset.le_sup (f := MvPolynomial.totalDegree) hf).trans (le_max_right _ _)
  obtain ⟨F, hF⟩ := hFormula mons D (le_max_left _ _) (support_degree_bound hD)
  let body := (subgroupFormula mons).imp ((F false).iff (F true))
  let sentence : Language.ring.Sentence := Formula.iAlls (CoefficientIndices mons) (body.relabel Sum.inr)
  have hSentence (L : Type) [Field L] [CompatibleRing L] :
      sentence.Realize L ↔ ∀ c : CoefficientIndices mons → L, (subgroupFormula mons).Realize c →
        ((F false).Realize c ↔ (F true).Realize c) := by
    simp only [sentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
      Function.comp_def, Sum.elim_inr, body, Formula.realize_imp, Formula.realize_iff]
  obtain ⟨B, hB⟩ := hPrime D
  have htrue : Theory.ACF 0 ⊨ᵇ sentence := by
    apply acf_zero_realize_of_large_prime_realize sentence B
    intro p hp
    let : Fact p.1.Prime := ⟨p.2⟩
    let L := AlgebraicClosure (ZMod p.1)
    let := compatibleRingOfRing L
    apply (hSentence L).mpr
    intro c hc
    obtain ⟨H, hH⟩ := (realize_subgroupFormula mons c).mp hc
    have hbounded : HasEquationsOfDegree H D := by
      let := Fintype.ofFinite δ
      refine ⟨Finset.univ.image (polynomialWithCoefficients mons c), ?_, ?_⟩
      · intro f hf
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hf
        exact polynomialWithCoefficients_totalDegree_le mons c d D (support_degree_bound hD d)
      · intro g
        rw [hH]
        constructor
        · intro h f hf
          obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hf
          exact h d
        · intro h d
          exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ d))
    rw [hF L c H hH false, hF L c H hH true]
    exact hB p hp H hbounded
  have hK := (ACF_isComplete (.inr rfl)).realize_sentence_iff sentence K |>.mpr htrue
  let c : CoefficientIndices mons → K := fun i => i.1.1.coeff i.2.1
  have hgroup := realize_matrix_coefficients G P hP
  have hc := (hSentence K).mp hK c ((realize_subgroupFormula mons c).mpr ⟨G, hgroup⟩)
  rwa [hF K c G hgroup false, hF K c G hgroup true] at hc

end RingFormulas

open scoped Cardinal

open S_mo_289073 in
/-- The dimension of a nonempty subset of affine (n)-space is a natural number at most (n). -/
theorem exists_zariskiDim_eq_nat {K : Type} [Field K] {n : ℕ}
    {X : Set (Fin n → K)} (hX : X.Nonempty) :
    ∃ d ≤ n, zariskiDim X = ((d : ℕ∞) : WithBot ℕ∞) := by
  let I := MvPolynomial.vanishingIdeal K X
  obtain ⟨x, hx⟩ := hX
  have : Nontrivial (MvPolynomial (Fin n) K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr fun h => by
    have hone : (1 : MvPolynomial (Fin n) K) ∈ I := h.symm ▸ Submodule.mem_top
    exact (one_ne_zero : (1 : K) ≠ 0)
      (by simpa using MvPolynomial.mem_vanishingIdeal_iff.mp hone x hx)
  have hge : 0 ≤ zariskiDim X := ringKrullDim_nonneg_of_nontrivial
  have hle : zariskiDim X ≤ ((n : ℕ∞) : WithBot ℕ∞) := by
    apply (ringKrullDim_quotient_le I).trans
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
    simp
  cases h : zariskiDim X with
  | bot => simp [h] at hge
  | coe d =>
    cases d with
    | top =>
      rw [h, WithBot.coe_le_coe] at hle
      exact (not_le_of_gt (ENat.natCast_lt_top n) hle).elim
    | coe d => exact ⟨d, by simpa [h] using hle, rfl⟩

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicGeometry/ProjectiveEmbeddings/AffineJoin.lean
private theorem ringKrullDim_quotient_inf {R : Type*} [CommRing R] (I J : Ideal R) :
    ringKrullDim (R ⧸ (I ⊓ J)) = max (ringKrullDim (R ⧸ I)) (ringKrullDim (R ⧸ J)) := by
  refine le_antisymm ?_ (max_le
    (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective inf_le_left))
    (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective inf_le_right)))
  rw [ringKrullDim_quotient]; refine iSup_le fun l => ?_
  rcases (l 0).1.isPrime.inf_le.mp (l 0).2 with hI | hJ
  · rw [ringKrullDim_quotient I]
    let l' : LTSeries {p : PrimeSpectrum R | I ≤ p.asIdeal} :=
      ⟨l.length, fun k => ⟨(l k).1, hI.trans (l.monotone (Fin.zero_le k))⟩, fun k => l.step k⟩
    exact le_trans (Order.LTSeries.length_le_krullDim l') (le_max_left _ _)
  · rw [ringKrullDim_quotient J]
    let l' : LTSeries {p : PrimeSpectrum R | J ≤ p.asIdeal} :=
      ⟨l.length, fun k => ⟨(l k).1, hJ.trans (l.monotone (Fin.zero_le k))⟩, fun k => l.step k⟩
    exact le_trans (Order.LTSeries.length_le_krullDim l') (le_max_right _ _)

open MvPolynomial in
/-- The affine coordinate ring, defined using the polynomials vanishing
on the given set of points. -/
abbrev AffineCoordinateRing {K ι : Type} [Field K] (S : Set (ι → K)) :=
  MvPolynomial ι K ⧸ vanishingIdeal K S

open MvPolynomial in
private theorem affineCoordinateRing_dim_union {K ι : Type} [Field K] (S T : Set (ι → K)) :
    ringKrullDim (AffineCoordinateRing (S ∪ T)) =
      max (ringKrullDim (AffineCoordinateRing S)) (ringKrullDim (AffineCoordinateRing T)) := by
  have h : vanishingIdeal K (S ∪ T) = vanishingIdeal K S ⊓ vanishingIdeal K T := by
    ext f
    simp only [mem_vanishingIdeal_iff, Ideal.mem_inf, Set.mem_union]
    grind
  unfold AffineCoordinateRing
  rw [h, ringKrullDim_quotient_inf]

open MvPolynomial in
private theorem affineCoordinateRing_dim_empty {K ι : Type} [Field K] :
    ringKrullDim (AffineCoordinateRing (∅ : Set (ι → K))) = ⊥ := by
  unfold AffineCoordinateRing
  rw [vanishingIdeal_empty]
  let : Subsingleton (MvPolynomial ι K ⧸ (⊤ : Ideal (MvPolynomial ι K))) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  exact ringKrullDim_eq_bot_of_subsingleton

open S_mo_289073 in
theorem zariskiDim_empty {K : Type} [Field K] {n : ℕ} :
    zariskiDim (∅ : Set (Fin n → K)) = ⊥ := affineCoordinateRing_dim_empty

private theorem affineCoordinateRing_dim_le_of_finset_cover {K ι J : Type} [Field K]
    (I : Finset J) (S : J → Set (ι → K)) (d : WithBot ℕ∞)
    (h : ∀ i ∈ I, ringKrullDim (AffineCoordinateRing (S i)) ≤ d) :
    ringKrullDim (AffineCoordinateRing (⋃ i ∈ I, S i)) ≤ d := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [show (⋃ i ∈ (∅ : Finset J), S i) = ∅ by ext; simp, affineCoordinateRing_dim_empty]
    exact bot_le
  | @insert i I hi ih =>
    rw [Finset.set_biUnion_insert, affineCoordinateRing_dim_union]
    exact max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem isNilpotent_sub_one_iff_pow_prime_pow_eq_one {K : Type} [Field K] {p n : ℕ}
    [CharP K p] [hp : Fact p.Prime] (g : KacMatrixGroup K n) :
    IsNilpotent ((g : Matrix (Fin n) (Fin n) K) - 1) ↔ ∃ j : ℕ, g ^ (p ^ j) = 1 := by
  cases n with
  | zero =>
    have hg : g = 1 := Units.ext (Subsingleton.elim _ _)
    subst g
    exact ⟨fun _ => ⟨0, one_pow _⟩, fun _ => ⟨1, by simp⟩⟩
  | succ n =>
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) K := g
    have hpow (j : ℕ) : (A - 1) ^ (p ^ j) = A ^ (p ^ j) - 1 := by
      rw [sub_pow_char_pow_of_commute p j (Commute.one_right A), one_pow]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, Units.ext ?_⟩
      have hz : (A - 1) ^ (p ^ m) = 0 := pow_eq_zero_of_le (Nat.lt_pow_self hp.out.one_lt).le hm
      rw [hpow, sub_eq_zero] at hz
      rw [Units.val_pow_eq_pow_val]
      exact hz
    · rintro ⟨j, hj⟩
      refine ⟨p ^ j, ?_⟩
      rw [hpow]
      exact sub_eq_zero.mpr (congrArg Units.val hj)

/-- An invertible matrix over an algebraic extension of a finite field has finite order. -/
theorem matrix_isOfFinOrder_of_finite_base {F K : Type} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] {n : ℕ}
    (g : KacMatrixGroup K n) : IsOfFinOrder g := by
  classical
  let entry (h : KacMatrixGroup K n) (p : Fin n × Fin n) : K :=
    (h : Matrix (Fin n) (Fin n) K) p.1 p.2
  let S := Finset.univ.image (entry g) ∪ Finset.univ.image (entry g⁻¹)
  let B := Algebra.adjoin F (S : Set K)
  have : IsNoetherian F B := isNoetherian_adjoin_finset S fun x _ =>
    isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic x)
  have : Finite B := Module.finite_of_finite F
  let A : Matrix (Fin n) (Fin n) B := fun i j =>
    ⟨entry g (i, j), Algebra.subset_adjoin (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))⟩
  let C : Matrix (Fin n) (Fin n) B := fun i j =>
    ⟨entry g⁻¹ (i, j), Algebra.subset_adjoin (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))⟩
  let val := B.val.toRingHom
  have hmap : Function.Injective (fun M : Matrix (Fin n) (Fin n) B => M.map val) := by
    intro M N h
    apply Matrix.ext
    intro i j
    exact Subtype.ext (congrArg (fun Z : Matrix (Fin n) (Fin n) K => Z i j) h)
  have hOne : (1 : Matrix (Fin n) (Fin n) B).map val = 1 :=
    Matrix.map_one val (map_zero _) (map_one _)
  have hAC : A * C = 1 := hmap (by
    change (A * C).map val = (1 : Matrix (Fin n) (Fin n) B).map val
    rw [Matrix.map_mul, hOne]
    exact g.mul_inv)
  have hCA : C * A = 1 := hmap (by
    change (C * A).map val = (1 : Matrix (Fin n) (Fin n) B).map val
    rw [Matrix.map_mul, hOne]
    exact g.inv_mul)
  let g' : Matrix.GeneralLinearGroup (Fin n) B := ⟨A, C, hAC, hCA⟩
  let φ := Matrix.GeneralLinearGroup.map (n := Fin n) val
  have hφ : φ g' = g := Units.ext rfl
  obtain ⟨m, hm, hpow⟩ := (isOfFinOrder_of_finite g').exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
  simpa only [map_pow, hφ, map_one] using congrArg φ hpow

/-- The stabilizer of a vector or covector as a subgroup of the ambient matrix group. -/
def coordinateStabilizer {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) (dual : Bool) (x : Fin n → K) :
    Subgroup (KacMatrixGroup K n) where
  carrier := {g | g ∈ G ∧ coordinateAction dual g x = x}
  one_mem' := ⟨G.one_mem, (coordinateAction_one_mul dual).1 x⟩
  mul_mem' {g h} hg hh := ⟨G.mul_mem hg.1 hh.1, by
    rw [(coordinateAction_one_mul dual).2, hh.2, hg.2]⟩
  inv_mem' {g} hg := ⟨G.inv_mem hg.1, by
    have h := (coordinateAction_one_mul dual).2 g⁻¹ g x
    rw [inv_mul_cancel, (coordinateAction_one_mul dual).1, hg.2] at h
    exact h.symm⟩

/-- Adding the stabilizer equations preserves a degree bound of at least one. -/
theorem hasEquationsOfDegree_coordinateStabilizer {K : Type} [Field K] {n D : ℕ}
    {G : Subgroup (KacMatrixGroup K n)} (hG : HasEquationsOfDegree G D)
    (hD : 1 ≤ D) (dual : Bool) (x : Fin n → K) :
    HasEquationsOfDegree (coordinateStabilizer G dual x) D := by
  classical
  obtain ⟨S, hS, hG⟩ := hG
  let eqn (i : Fin n) := fixedVectorEquation x i fun j => if dual then (j, i) else (i, j)
  refine ⟨S ∪ Finset.univ.image eqn, ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_union.mp hf with hf | hf
    · exact hS f hf
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
      exact (fixedVectorEquation_totalDegree_le_one _ _ _).trans hD
  · intro g
    have hfix : coordinateAction dual g x = x ↔ ∀ i, MvPolynomial.eval
        (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2) (eqn i) = 0 := by
      cases dual
      · exact stdAct_eq_self_iff_fixedVectorEquation g x
      · exact dualAct_eq_self_iff_fixedVectorEquation g x
    change (g ∈ G ∧ coordinateAction dual g x = x) ↔ _
    rw [hG, hfix]
    constructor
    · rintro ⟨hS', hfix'⟩ f hf
      rcases Finset.mem_union.mp hf with hf | hf
      · exact hS' f hf
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
        exact hfix' i
    · intro h
      exact ⟨fun f hf => h f (Finset.mem_union_left _ hf),
        fun i => h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial S_mo_289073
open scoped Cardinal

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-391091.lean#L109
private theorem integral_dimension {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] [FaithfulSMul R S] : ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    intro a b h
    exact Ideal.IsIntegral.comap_lt_comap (R := R) (I := a.asIdeal) (J := b.asIdeal) h
  · apply iSup_le
    intro l
    let Q := Classical.choice (Ideal.nonempty_primesOver (S := S) l.head.asIdeal)
    obtain ⟨L, hl, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q.val
    exact le_sSup ⟨L, congrArg (fun k : ℕ => (k : WithBot ℕ∞)) hl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-391091.lean#L121
private theorem exists_dimension_eq_trdeg {K A : Type} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] :
    ∃ d : ℕ, ringKrullDim A = (d : WithBot ℕ∞) ∧ Algebra.trdeg K A = (d : Cardinal) := by
  obtain ⟨d, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let P := MvPolynomial (Fin d) K
  algebraize [g.toRingHom]
  let : Algebra.IsIntegral P A := ⟨hint⟩
  let : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hinj
  have hb := (IsTranscendenceBasis.mvPolynomial (Fin d) K).algebraMap_comp (A := A)
  refine ⟨d, ?_, ?_⟩
  · rw [integral_dimension (R := P), MvPolynomial.ringKrullDim_of_isNoetherianRing]
    simp [ringKrullDim_eq_zero_of_field]
  · simpa using hb.cardinalMk_eq_trdeg.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos978.erdos_978.variants.sub_two.R1.H2.R1.H2.R1.H2.lean#L2232
private theorem coordinate_transcendence_basis {ι K : Type} [Finite ι] [Field K]
    (I : Ideal (MvPolynomial ι K)) [I.IsPrime] :
    ∃ d : ℕ, ∃ j : Fin d → ι,
      AlgebraicIndependent K (fun a => Ideal.Quotient.mk I (MvPolynomial.X (j a))) ∧
      Algebra.trdeg K (MvPolynomial ι K ⧸ I) = (d : Cardinal) := by
  classical
  let A := MvPolynomial ι K ⧸ I
  let x : ι → A := fun i => Ideal.Quotient.mk I (MvPolynomial.X i)
  have hx : MvPolynomial.aeval x = Ideal.Quotient.mkₐ K I := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [MvPolynomial.aeval_X]
    rfl
  have hg : Algebra.adjoin K (Set.range x) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, hx]
    exact (AlgHom.range_eq_top _).mpr Ideal.Quotient.mk_surjective
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) A := by
    rw [hg]
    constructor
    intro a
    exact isAlgebraic_algebraMap (R := (⊤ : Subalgebra K A)) ⟨a, trivial⟩
  obtain ⟨t, ht, htb⟩ := exists_isTranscendenceBasis_subset (R := K) (A := A) (Set.range x)
  have htfin : t.Finite := (Set.finite_range x).subset ht
  let : Fintype t := htfin.fintype
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  choose j hj using fun a : Fin (Fintype.card t) => ht (e a).property
  refine ⟨Fintype.card t, j, ?_, ?_⟩
  · have hi := htb.1.comp e e.injective
    simpa only [Function.comp_def, ← hj] using hi
  · rw [← htb.cardinalMk_eq_trdeg, Cardinal.mk_fintype]

private theorem ringKrullDim_quotient_ge_iff_minimalPrime {R : Type} [CommRing R]
    (I : Ideal R) (d : ℕ) :
    (d : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) ↔
      ∃ P ∈ I.minimalPrimes, (d : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) := by
  constructor
  · rw [ringKrullDim_quotient, Order.le_krullDim_iff]
    rintro ⟨l, hl⟩
    have := (l 0).1.isPrime
    obtain ⟨P, hP, hP0⟩ := Ideal.exists_minimalPrimes_le (l 0).2
    refine ⟨P, hP, ?_⟩
    rw [ringKrullDim_quotient, Order.le_krullDim_iff]
    exact ⟨⟨l.length,
      fun i => ⟨(l i).1, hP0.trans (l.monotone (Fin.zero_le i))⟩, l.step⟩, hl⟩
  · rintro ⟨P, hP, hd⟩
    exact hd.trans (ringKrullDim_le_of_surjective _
      (Ideal.Quotient.factor_surjective hP.1.2))

private theorem isRadical_vanishingIdeal {K ι : Type} [Field K]
    (S : Set (ι → K)) : (vanishingIdeal K S).IsRadical := by
  intro f hf
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hf
  apply mem_vanishingIdeal_iff.mpr
  intro x hx
  have h := mem_vanishingIdeal_iff.mp hm x hx
  rw [map_pow] at h
  exact eq_zero_of_pow_eq_zero h

private theorem quotient_rename_eq_aeval {K ι : Type} [Field K] {d : ℕ}
    (P : Ideal (MvPolynomial ι K)) (j : Fin d → ι) :
    (Ideal.Quotient.mkₐ K P).comp (rename j) =
      aeval (fun i => Ideal.Quotient.mk P (X (j i))) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]

/-- A subset of affine space has dimension at least `d` if and only if some
projection to `d` coordinates has zero vanishing ideal. -/
theorem affineCoordinateRing_dim_ge_iff_dense_coordinate_projection
    {K ι : Type} [Field K] [Finite ι] {d : ℕ}
    (S : Set (ι → K)) :
    (d : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial ι K ⧸ vanishingIdeal K S) ↔
      ∃ j : Fin d → ι,
        vanishingIdeal K ((fun x : ι → K => x ∘ j) '' S) = ⊥ := by
  classical
  let I := vanishingIdeal K S
  have hdense (j : Fin d → ι) :
      vanishingIdeal K ((fun x : ι → K => x ∘ j) '' S) =
        Ideal.comap (rename j).toRingHom I := by
    ext f
    change f ∈ vanishingIdeal K _ ↔ rename j f ∈ vanishingIdeal K S
    simp [mem_vanishingIdeal_iff, eval_rename]
  change (d : WithBot ℕ∞) ≤ ringKrullDim (_ ⧸ I) ↔ _
  simp only [hdense]
  rw [ringKrullDim_quotient_ge_iff_minimalPrime]
  constructor
  · rintro ⟨P, hP, hdim⟩
    let : P.IsPrime := hP.1.1
    obtain ⟨e, j, hj, ht⟩ := coordinate_transcendence_basis P
    obtain ⟨f, hf, hftr⟩ := exists_dimension_eq_trdeg (K := K)
      (A := MvPolynomial ι K ⧸ P)
    have hef : e = f := by exact_mod_cast ht.symm.trans hftr
    subst f
    have hde : d ≤ e := by rw [hf] at hdim; exact_mod_cast hdim
    let j' := j ∘ Fin.castLE hde
    have hj' := hj.comp (Fin.castLE hde) (Fin.castLE_injective hde)
    refine ⟨j', eq_bot_iff.mpr fun p hp => ?_⟩
    change rename j' p ∈ I at hp
    have hz : aeval (fun i => Ideal.Quotient.mk P (X (j' i))) p = 0 := by
      rw [← quotient_rename_eq_aeval]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hP.1.2 hp)
    exact Ideal.mem_bot.mpr (hj' (hz.trans (map_zero _).symm))
  · rintro ⟨j, hj⟩
    have hP : ∃ P ∈ I.minimalPrimes, Ideal.comap (rename j).toRingHom P = ⊥ := by
      by_contra! h
      let t := I.minimalPrimes
      let : Fintype t := I.finite_minimalPrimes_of_isNoetherianRing.fintype
      have hex (P : t) : ∃ p : MvPolynomial (Fin d) K,
          p ≠ 0 ∧ rename j p ∈ P.val := by
        have h' := h P.val P.property
        obtain ⟨p, hmem, hn⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr h')
        exact ⟨p, fun hz => hn (hz ▸ Ideal.zero_mem _), hmem⟩
      choose p hp using hex
      let f := ∏ P : t, p P
      have hmem : rename j f ∈ I := by
        have hr : sInf I.minimalPrimes = I :=
          I.sInf_minimalPrimes.trans (isRadical_vanishingIdeal S).radical
        rw [← hr, Submodule.mem_sInf]
        intro P hP
        let Q : Ideal (MvPolynomial ι K) := P
        have hQ : Q ∈ I.minimalPrimes := hP
        change rename j f ∈ Q
        rw [map_prod]
        let : Q.IsPrime := hQ.1.1
        exact Ideal.IsPrime.prod_mem_iff.mpr
          ⟨⟨Q, hQ⟩, Finset.mem_univ _, (hp ⟨Q, hQ⟩).2⟩
      have hzero : f ∈ Ideal.comap (rename j).toRingHom I := hmem
      rw [hj, Ideal.mem_bot] at hzero
      exact (Finset.prod_ne_zero_iff.mpr fun P _ => (hp P).1) hzero
    obtain ⟨P, hP, hPj⟩ := hP
    let : P.IsPrime := hP.1.1
    refine ⟨P, hP, ?_⟩
    have hAI : AlgebraicIndependent K (fun i => Ideal.Quotient.mk P (X (j i))) := by
      rw [algebraicIndependent_iff, ← quotient_rename_eq_aeval]
      intro p hp
      have hmem : rename j p ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp hp
      change p ∈ Ideal.comap (rename j).toRingHom P at hmem
      rwa [hPj, Ideal.mem_bot] at hmem
    obtain ⟨e, he, ht⟩ := exists_dimension_eq_trdeg (K := K)
      (A := MvPolynomial ι K ⧸ P)
    have hde := hAI.cardinalMk_le_trdeg
    rw [Cardinal.mk_fin, ht] at hde
    rw [he]
    exact_mod_cast hde

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open FirstOrder FirstOrder.Language FirstOrder.Ring MvPolynomial
open AlgebraicGeometry CategoryTheory Limits

universe u

noncomputable section

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/AlgebraicGeometry/RationalPoint/Image.lean#L71
private theorem exists_scheme_lift_of_mem_range {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] (p : Spec (.of K) ⟶ Y)
    {S : Set X} (hS : IsLocallyClosed S) (hp : p (IsLocalRing.closedPoint K) ∈ f '' S) :
    ∃ q : Spec (.of K) ⟶ X, q ≫ f = p ∧ q (IsLocalRing.closedPoint K) ∈ S := by
  obtain ⟨x, hx, hxp⟩ := hp
  obtain ⟨z, hzx, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := p) x
    (IsLocalRing.closedPoint K) hxp
  let a := pullback.fst f p
  let b := pullback.snd f p
  let : JacobsonSpace ↥(pullback f p : Scheme) := LocallyOfFiniteType.jacobsonSpace b
  obtain ⟨y, hyS, hy⟩ := nonempty_inter_closedPoints (Z := a ⁻¹' S)
    ⟨z, Set.mem_preimage.mpr (hzx.symm ▸ hx)⟩ (hS.preimage a.continuous)
  have hyc : IsClosed {y} := mem_closedPoints_iff.mp hy
  refine ⟨pointOfClosedPoint b y hyc ≫ a, ?_, ?_⟩
  · dsimp only [a]
    rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp,
      Category.id_comp]
  · let t : ↥(Spec (.of K)) := IsLocalRing.closedPoint K
    exact ((pointOfClosedPoint b y hyc).comp_apply a t).symm ▸
      (pointOfClosedPoint_apply b y hyc t).symm ▸ hyS

private theorem exists_ring_lift_of_comap_eq {R S K : Type} [CommRing R] [CommRing S]
    [Field K] [IsAlgClosed K] (f : R →+* S) (hf : f.FiniteType) (e : R →+* K)
    {T : Set (PrimeSpectrum S)} (hT : Topology.IsConstructible T)
    (he : PrimeSpectrum.comap e (IsLocalRing.closedPoint K) ∈ PrimeSpectrum.comap f '' T) :
    ∃ g : S →+* K, g.comp f = e ∧ PrimeSpectrum.comap g (IsLocalRing.closedPoint K) ∈ T := by
  let F := Spec.map (CommRingCat.ofHom f)
  let E := Spec.map (CommRingCat.ofHom e)
  let : LocallyOfFiniteType F := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr hf
  obtain ⟨D, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hT
  obtain ⟨P, hP, hPeq⟩ := he
  obtain ⟨C, hC, hPC⟩ := Set.mem_iUnion₂.mp hP
  have hCclosed : IsLocallyClosed C.toSet :=
    (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed.inter
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl.isLocallyClosed
  obtain ⟨q, hq, hqC⟩ := exists_scheme_lift_of_mem_range F E hCclosed ⟨P, hPC, hPeq⟩
  let g := Spec.preimage q
  have hq' : Spec.map g = q := Spec.map_preimage q
  refine ⟨g.hom, ?_, Set.mem_iUnion₂.mpr ⟨C, hC, ?_⟩⟩
  · change (CommRingCat.ofHom f ≫ g).hom = (CommRingCat.ofHom e).hom
    congr 1
    apply Spec.map_inj.mp
    rw [Spec.map_comp, hq']
    exact hq
  · change (Spec.map g) (IsLocalRing.closedPoint K) ∈ C.toSet
    rwa [hq']

private def integralEvaluation {α K : Type} [Field K] (v : α → K) :
    MvPolynomial α ℤ →+* K := eval₂Hom (Int.castRingHom K) v

private def evaluationPoint {α K : Type} [Field K] (v : α → K) :
    PrimeSpectrum (MvPolynomial α ℤ) :=
  PrimeSpectrum.comap (integralEvaluation v) (IsLocalRing.closedPoint K)

private theorem closedPoint_field_asIdeal (K : Type) [Field K] :
    (IsLocalRing.closedPoint K : PrimeSpectrum K).asIdeal = ⊥ := by
  have h := (IsLocalRing.closedPoint K : PrimeSpectrum K).isPrime.ne_top
  rcases Ideal.eq_bot_or_top (IsLocalRing.closedPoint K : PrimeSpectrum K).asIdeal with he | he
  · exact he
  · exact (h he).elim

private theorem mem_evaluationPoint {α K : Type} [Field K] (v : α → K) (p : MvPolynomial α ℤ) :
    p ∈ (evaluationPoint v).asIdeal ↔ integralEvaluation v p = 0 := by
  change integralEvaluation v p ∈ (IsLocalRing.closedPoint K : PrimeSpectrum K).asIdeal ↔ _
  rw [closedPoint_field_asIdeal, Ideal.mem_bot]

private theorem comap_rename_evaluationPoint {α β K : Type} [Field K]
    (f : α → β) (v : β → K) : PrimeSpectrum.comap (rename f).toRingHom (evaluationPoint v) =
      evaluationPoint (v ∘ f) := by
  apply PrimeSpectrum.ext
  ext p
  change rename f p ∈ (evaluationPoint v).asIdeal ↔ p ∈ (evaluationPoint (v ∘ f)).asIdeal
  rw [mem_evaluationPoint, mem_evaluationPoint]
  change (rename f p).eval₂ (Int.castRingHom K) v = 0 ↔ _
  rw [eval₂_rename]
  rfl

private theorem finiteType_rename {α β : Type} [Finite β] (f : α → β) :
    (rename (R := ℤ) f).toRingHom.FiniteType := by
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (MvPolynomial α ℤ))
  rw [show (rename (R := ℤ) f).toRingHom.comp (algebraMap ℤ (MvPolynomial α ℤ)) =
    algebraMap ℤ (MvPolynomial β ℤ) from (rename (R := ℤ) f).comp_algebraMap,
    RingHom.finiteType_algebraMap]
  infer_instance

private theorem evaluationPoint_mem_comap_rename_image {α β K : Type} [Finite β]
    [Field K] [IsAlgClosed K] (f : α → β) (v : α → K)
    {S : Set (PrimeSpectrum (MvPolynomial β ℤ))} (hS : Topology.IsConstructible S) :
    evaluationPoint v ∈ PrimeSpectrum.comap (rename f).toRingHom '' S ↔
      ∃ w : β → K, w ∘ f = v ∧ evaluationPoint w ∈ S := by
  constructor
  · intro hv
    obtain ⟨g, hg, hgS⟩ := exists_ring_lift_of_comap_eq (rename f).toRingHom
      (finiteType_rename f) (integralEvaluation v) hS hv
    let w : β → K := fun j => g (X j)
    have hw : integralEvaluation w = g := by
      apply MvPolynomial.ringHom_ext
      · intro r
        rw [integralEvaluation, eval₂Hom_C]
        simp
      · intro j
        exact eval₂Hom_X' _ _ _
    refine ⟨w, ?_, ?_⟩
    · funext i
      have hi := RingHom.congr_fun hg (X i)
      simpa only [w, Function.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, rename_X, integralEvaluation, eval₂Hom_X'] using hi
    · rwa [evaluationPoint, hw]
  · rintro ⟨w, hw, hwS⟩
    refine ⟨_, hwS, ?_⟩
    rw [comap_rename_evaluationPoint, hw]

private def polynomialOfTerm {α : Type} (t : Language.ring.Term α) : MvPolynomial α ℤ :=
  let := compatibleRingOfRing (MvPolynomial α ℤ)
  t.realize X

private theorem realize_polynomialOfTerm {α K : Type} [Field K] [CompatibleRing K]
    (t : Language.ring.Term α) (v : α → K) :
    integralEvaluation v (polynomialOfTerm t) = t.realize v := by
  let := compatibleRingOfRing (MvPolynomial α ℤ)
  change integralEvaluation v (t.realize X) = t.realize v
  induction t with
  | var i => exact eval₂Hom_X' _ _ _
  | func f ts ih =>
    change ringFunc _ at f
    cases f
    · change integralEvaluation v ((Term.func addFunc ts).realize X) =
        (Term.func addFunc ts).realize v
      simp only [Term.realize_func, CompatibleRing.funMap_add, map_add, ih]
    · change integralEvaluation v ((Term.func mulFunc ts).realize X) =
        (Term.func mulFunc ts).realize v
      simp only [Term.realize_func, CompatibleRing.funMap_mul, map_mul, ih]
    · change integralEvaluation v ((Term.func negFunc ts).realize X) =
        (Term.func negFunc ts).realize v
      simp only [Term.realize_func, CompatibleRing.funMap_neg, map_neg, ih]
    · change integralEvaluation v ((Term.func zeroFunc ts).realize X) =
        (Term.func zeroFunc ts).realize v
      simp only [Term.realize_func, CompatibleRing.funMap_zero, map_zero]
    · change integralEvaluation v ((Term.func oneFunc ts).realize X) =
        (Term.func oneFunc ts).realize v
      simp only [Term.realize_func, CompatibleRing.funMap_one, map_one]

private def formulaEvaluationPoint {α K : Type} [Field K] {n : ℕ}
    (v : α → K) (x : Fin n → K) : PrimeSpectrum (MvPolynomial (α ⊕ Fin n) ℤ) :=
  evaluationPoint (Sum.elim v x)

private def addBoundVariable {α : Type} (n : ℕ) : α ⊕ Fin n → α ⊕ Fin (n + 1) :=
  Sum.map id Fin.castSucc

private theorem restrict_snoc {α K : Type} {n : ℕ} (v : α → K) (x : Fin n → K) (a : K) :
    Sum.elim v (Fin.snoc x a) ∘ addBoundVariable n = Sum.elim v x := by
  funext i
  cases i <;> simp [addBoundVariable]

-- A constructible set whose integer equations define the formula in every algebraically closed field.
theorem exists_constructible_realization {α : Type} [Finite α] {n : ℕ}
    (φ : Language.ring.BoundedFormula α n) :
    ∃ S : Set (PrimeSpectrum (MvPolynomial (α ⊕ Fin n) ℤ)), Topology.IsConstructible S ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CompatibleRing K] (v : α → K) (x : Fin n → K),
        φ.Realize v x ↔ formulaEvaluationPoint v x ∈ S := by
  classical
  induction φ with
  | falsum => exact ⟨∅, Topology.IsConstructible.empty, fun _ _ _ _ _ _ => Iff.rfl⟩
  | @equal n a b =>
    let p := polynomialOfTerm a - polynomialOfTerm b
    refine ⟨(↑(PrimeSpectrum.basicOpen p) : Set _)ᶜ,
      PrimeSpectrum.isConstructible_basicOpen.compl, fun K _ _ _ v x => ?_⟩
    change (a.bdEqual b).Realize v x ↔ _
    rw [BoundedFormula.realize_bdEqual, PrimeSpectrum.basicOpen_eq_zeroLocus_compl, compl_compl]
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    change _ ↔ p ∈ (evaluationPoint (Sum.elim v x)).asIdeal
    rw [mem_evaluationPoint, map_sub, sub_eq_zero, realize_polynomialOfTerm,
      realize_polynomialOfTerm]
  | rel R _ => exact R.elim
  | @imp n a b ha hb =>
    obtain ⟨S, hS, hSreal⟩ := ha
    obtain ⟨T, hT, hTreal⟩ := hb
    refine ⟨Sᶜ ∪ T, hS.compl.union hT, fun K _ _ _ v x => ?_⟩
    rw [BoundedFormula.realize_imp, hSreal K, hTreal K]
    simp [imp_iff_not_or]
  | @all n a ha =>
    obtain ⟨S, hS, hSreal⟩ := ha
    let f := (rename (R := ℤ) (addBoundVariable (α := α) n)).toRingHom
    have hf := finiteType_rename (α := α ⊕ Fin n) (addBoundVariable (α := α) n)
    refine ⟨(PrimeSpectrum.comap f '' Sᶜ)ᶜ,
      (PrimeSpectrum.isConstructible_comap_image
        (RingHom.FinitePresentation.of_finiteType.mp hf) hS.compl).compl,
      fun K _ _ _ v x => ?_⟩
    rw [BoundedFormula.realize_all, Set.mem_compl_iff, formulaEvaluationPoint,
      evaluationPoint_mem_comap_rename_image _ _ hS.compl]
    simp only [hSreal K, Set.mem_compl_iff]
    constructor
    · intro h
      rintro ⟨w, hw, hws⟩
      let t := w (Sum.inr (Fin.last n))
      have he : w = Sum.elim v (Fin.snoc x t) := by
        funext i
        rcases i with i | i
        · exact congrFun hw (Sum.inl i)
        · induction i using Fin.lastCases with
          | last => simp [t]
          | cast j => simpa [addBoundVariable] using congrFun hw (Sum.inr j)
      exact hws (he.symm ▸ h t)
    · intro h a
      by_contra hn
      apply h
      exact ⟨_, restrict_snoc v x a, hn⟩

end

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open FirstOrder FirstOrder.Language FirstOrder.Ring MvPolynomial S_mo_289073

noncomputable section

private theorem exists_constructible_formula_data {α : Type} [Finite α]
    (φ : Language.ring.Formula α) :
    ∃ D : PrimeSpectrum.ConstructibleSetData (MvPolynomial α ℤ),
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CompatibleRing K] (v : α → K),
        φ.Realize v ↔ evaluationPoint v ∈ D.toSet := by
  obtain ⟨S, hS, hφ⟩ := exists_constructible_realization φ
  obtain ⟨D, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hS
  let f : α ⊕ Fin 0 → α := Sum.elim id Fin.elim0
  refine ⟨D.map (rename f).toRingHom, fun K _ _ _ v => ?_⟩
  rw [PrimeSpectrum.ConstructibleSetData.toSet_map, Set.mem_preimage,
    comap_rename_evaluationPoint]
  have hv : v ∘ f = Sum.elim v (default : Fin 0 → K) := by
    funext a
    cases a with
    | inl a => rfl
    | inr a => exact a.elim0
  rw [hv]
  exact hφ K v default

private theorem evaluationPoint_mem_constructible_data {α K : Type} [Field K]
    (D : PrimeSpectrum.ConstructibleSetData (MvPolynomial α ℤ)) (v : α → K) :
    evaluationPoint v ∈ D.toSet ↔ ∃ b ∈ D,
      (∀ i, integralEvaluation v (b.g i) = 0) ∧ integralEvaluation v b.f ≠ 0 := by
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion,
    PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus,
    Set.range_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, mem_evaluationPoint]
  exact exists_congr fun _ => exists_prop

private def specializePolynomial {α β K : Type} [Field K] (v : α → K)
    (p : MvPolynomial (α ⊕ β) ℤ) : MvPolynomial β K :=
  MvPolynomial.map (integralEvaluation v)
    (sumAlgEquiv ℤ β α (rename (Equiv.sumComm α β) p))

private theorem eval_specializePolynomial {α β K : Type} [Field K] (v : α → K) (x : β → K)
    (p : MvPolynomial (α ⊕ β) ℤ) :
    eval x (specializePolynomial v p) = integralEvaluation (Sum.elim v x) p := by
  let f := ((eval x).comp (MvPolynomial.map (integralEvaluation v))).comp
    ((sumAlgEquiv ℤ β α).toAlgHom.toRingHom.comp (rename (Equiv.sumComm α β)).toRingHom)
  change f p = integralEvaluation (Sum.elim v x) p
  suffices h : f = integralEvaluation (Sum.elim v x) from RingHom.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [f, integralEvaluation]
  · intro i
    cases i <;>
      simp [f, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr, integralEvaluation]

private def integerPolynomialZeroFormula {α : Type} (p : MvPolynomial α ℤ) :
    Language.ring.Formula α :=
  (termOfFreeCommRing (eval₂Hom (Int.castRingHom _) FreeCommRing.of p)).equal 0

private theorem realize_integerPolynomialZeroFormula {α K : Type} [Field K] [CompatibleRing K]
    (p : MvPolynomial α ℤ) (v : α → K) :
    (integerPolynomialZeroFormula p).Realize v ↔ integralEvaluation v p = 0 := by
  rw [integerPolynomialZeroFormula, Formula.realize_equal, realize_zero,
    realize_termOfFreeCommRing, map_eval₂Hom]
  have h : (FreeCommRing.lift v).comp (Int.castRingHom (FreeCommRing α)) = Int.castRingHom K := by
    ext r
    simp
  simp only [h, FreeCommRing.lift_of, integralEvaluation]

private theorem vanishingIdeal_eq_bot_iff_exists_avoiding {β K : Type} [Field K] [Infinite K]
    (S : Set (β → K)) (T : Finset (MvPolynomial β K))
    (hST : ∀ y z : β → K, (∀ p ∈ T, eval y p = 0 ↔ eval z p = 0) → (y ∈ S ↔ z ∈ S)) :
    vanishingIdeal K S = ⊥ ↔ ∃ y ∈ S, ∀ p ∈ T, p = 0 ∨ eval y p ≠ 0 := by
  classical
  let Q := ∏ p ∈ T.filter (· ≠ 0), p
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (Finset.mem_filter.mp hp).2
  have hQeval (y : β → K) : eval y Q ≠ 0 ↔ ∀ p ∈ T, p = 0 ∨ eval y p ≠ 0 := by
    simp only [Q, map_prod, Finset.prod_ne_zero_iff, Finset.mem_filter, and_imp]
    exact forall_congr' fun p => forall_congr' fun _ => by tauto
  constructor
  · intro h
    by_contra! h'
    have he : Q ∈ vanishingIdeal K S := mem_vanishingIdeal_iff.mpr fun y hy => by
      by_contra hn
      obtain ⟨p, hp, hp0, hpz⟩ := h' y hy
      exact ((hQeval y).mp hn p hp).resolve_left hp0 hpz
    rw [h, Ideal.mem_bot] at he
    exact hQ he
  · rintro ⟨y, hy, hye⟩
    refine eq_bot_iff.mpr fun f hf => Ideal.mem_bot.mpr ?_
    by_contra hfn
    have hnf : Q * f ≠ 0 := mul_ne_zero hQ hfn
    obtain ⟨z, hz⟩ : ∃ z : β → K, eval z (Q * f) ≠ 0 := by
      by_contra! h
      exact hnf (MvPolynomial.funext h)
    rw [map_mul, mul_ne_zero_iff] at hz
    have hzS : z ∈ S := (hST y z (fun p hp => by
      rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · simp [(hye p hp).resolve_left hp0, ((hQeval z).mp hz.1 p hp).resolve_left hp0])).mp hy
    exact hz.2 (mem_vanishingIdeal_iff.mp hf z hzS)

/-- Density of the fibers of a fixed first-order formula is uniformly first-order over
algebraically closed fields, with the same formula in every characteristic. -/
theorem exists_density_formula {α β : Type} [Finite α] [Finite β]
    (φ : Language.ring.Formula (α ⊕ β)) :
    ∃ ψ : Language.ring.Formula α,
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CompatibleRing K] (v : α → K),
        ψ.Realize v ↔ vanishingIdeal K {x : β → K | φ.Realize (Sum.elim v x)} = ⊥ := by
  classical
  obtain ⟨D, hD⟩ := exists_constructible_formula_data φ
  let T := (D.image fun b => b.f) ∪ (D.biUnion fun b => Finset.univ.image b.g)
  let atom (p : T) := integerPolynomialZeroFormula p.val
  refine ⟨Formula.iExs β (φ ⊓ Formula.iInf (fun p : T =>
    (Formula.relabel Sum.inl (Formula.iAlls β (atom p))) ⊔ (atom p).not)),
    fun K _ _ _ v => ?_⟩
  let S : Set (β → K) := {x | φ.Realize (Sum.elim v x)}
  have hST (y z : β → K) (h : ∀ p ∈ T,
      integralEvaluation (Sum.elim v y) p = 0 ↔ integralEvaluation (Sum.elim v z) p = 0) :
      y ∈ S ↔ z ∈ S := by
    change φ.Realize (Sum.elim v y) ↔ φ.Realize (Sum.elim v z)
    rw [hD K, hD K, evaluationPoint_mem_constructible_data, evaluationPoint_mem_constructible_data]
    refine exists_congr (fun b => and_congr_right (fun hb => and_congr ?_ ?_))
    · exact forall_congr' fun i => h _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩))
    · exact not_congr (h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb)))
  let T' := T.image (specializePolynomial (β := β) v)
  have hST' (y z : β → K) (h : ∀ p ∈ T', eval y p = 0 ↔ eval z p = 0) :
      y ∈ S ↔ z ∈ S := by
    apply hST
    intro p hp
    simpa only [eval_specializePolynomial] using
      h (specializePolynomial v p) (Finset.mem_image_of_mem _ hp)
  rw [vanishingIdeal_eq_bot_iff_exists_avoiding S T' hST']
  simp only [Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf, Formula.realize_sup,
    Formula.realize_not, Formula.realize_relabel, Formula.realize_iAlls, atom,
    realize_integerPolynomialZeroFormula, Sum.elim_comp_inl]
  change (∃ y ∈ S, ∀ p : T,
    (∀ z : β → K, integralEvaluation (Sum.elim v z) p.val = 0) ∨
      integralEvaluation (Sum.elim v y) p.val ≠ 0) ↔ _
  simp only [T', Finset.forall_mem_image, ← eval_specializePolynomial, Subtype.forall]
  simp only [show ∀ p : MvPolynomial β K,
    (∀ z : β → K, eval z p = 0) ↔ p = 0 from
      fun p => ⟨fun hp => MvPolynomial.funext (fun z => (hp z).trans (map_zero _).symm),
        fun h z => h ▸ map_zero (eval z)⟩]

end

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open FirstOrder FirstOrder.Language FirstOrder.Ring MvPolynomial S_mo_289073

noncomputable section

private def coordinateProjectionFormula {α : Type} {n d : ℕ}
    (φ : Language.ring.Formula (α ⊕ Fin n)) (j : Fin d → Fin n) :
    Language.ring.Formula (α ⊕ Fin d) :=
  Formula.iExs (Fin n) <|
    (φ.relabel (Sum.map Sum.inl id)) ⊓
      Formula.iInf (fun i : Fin d => ringEqual
        (FreeCommRing.of (Sum.inr (j i))) (FreeCommRing.of (Sum.inl (Sum.inr i))))

private theorem realize_coordinateProjectionFormula {α K : Type} [Field K]
    [CompatibleRing K] {n d : ℕ}
    (φ : Language.ring.Formula (α ⊕ Fin n)) (j : Fin d → Fin n) (v : α → K) (y : Fin d → K) :
    (coordinateProjectionFormula φ j).Realize (Sum.elim v y) ↔
      y ∈ (fun x : Fin n → K => x ∘ j) '' {x | φ.Realize (Sum.elim v x)} := by
  rw [coordinateProjectionFormula, Formula.realize_iExs]
  apply exists_congr
  intro x
  have hcomp : Sum.elim (Sum.elim v y) x ∘ Sum.map Sum.inl id = Sum.elim v x := by
    funext a
    cases a <;> rfl
  simp only [Formula.realize_inf, Formula.realize_relabel, hcomp, Formula.realize_iInf,
    realize_ringEqual, FreeCommRing.lift_of, Sum.elim_inl, Sum.elim_inr, Set.mem_ofPred_eq,
    funext_iff, Function.comp_apply]

/-- Each fixed dimension threshold of a ring-definable set is uniformly ring-definable. -/
theorem exists_zariskiDim_ge_formula {α : Type} [Finite α] {n : ℕ}
    (φ : Language.ring.Formula (α ⊕ Fin n)) (d : ℕ) :
    ∃ ψ : Language.ring.Formula α,
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CompatibleRing K] (v : α → K),
        ψ.Realize v ↔ (d : WithBot ℕ∞) ≤ zariskiDim {x | φ.Realize (Sum.elim v x)} := by
  classical
  choose ψ hψ using fun j : Fin d → Fin n => exists_density_formula (coordinateProjectionFormula φ j)
  refine ⟨Formula.iSup ψ, fun K _ _ _ v => ?_⟩
  change _ ↔ (d : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial _ K ⧸ vanishingIdeal K _)
  rw [Formula.realize_iSup, affineCoordinateRing_dim_ge_iff_dense_coordinate_projection]
  apply exists_congr
  intro j
  rw [hψ j K]
  rw [show {y | (coordinateProjectionFormula φ j).Realize (Sum.elim v y)} =
    (fun x : Fin n → K => x ∘ j) '' {x | φ.Realize (Sum.elim v x)} from
      Set.ext (realize_coordinateProjectionFormula φ j v)]

private def dimensionEqFormula {α : Type} (lower upper : Language.ring.Formula α) :
    Language.ring.Formula α := lower ⊓ upper.not

private theorem realize_dimensionEqFormula {α K : Type} [Field K] [CompatibleRing K]
    (lower upper : Language.ring.Formula α) (v : α → K) (s : ℕ) (dim : WithBot ℕ∞)
    (hl : lower.Realize v ↔ (s : WithBot ℕ∞) ≤ dim)
    (hu : upper.Realize v ↔ ((s + 1 : ℕ) : WithBot ℕ∞) ≤ dim) :
    (dimensionEqFormula lower upper).Realize v ↔ dim = (s : WithBot ℕ∞) := by
  rw [dimensionEqFormula, Formula.realize_inf, Formula.realize_not, hl, hu]
  constructor
  · rintro ⟨h1, h2⟩
    cases dim with
    | bot => exact (not_le_of_gt (WithBot.bot_lt_coe _) h1).elim
    | coe dim =>
      cases dim with
      | top => exact (h2 (by simp)).elim
      | coe dim =>
        have hlo : s ≤ dim := by exact_mod_cast h1
        have hhi : ¬s + 1 ≤ dim := fun h => h2 (by exact_mod_cast h)
        have h : dim = s := by omega
        simp [h]
  · rintro rfl
    refine ⟨le_rfl, ?_⟩
    intro h
    have h' : s + 1 ≤ s := by exact_mod_cast h
    omega

/-- Modality on quasifree points is uniformly first-order for a fixed support of group equations. -/
theorem exists_quasifree_modality_formula {δ : Type} [Finite δ] {n : ℕ}
    (mons : δ → Finset (MatrixIndices n →₀ ℕ)) (D m : ℕ) (h1 : 1 ≤ D)
    (hD : ∀ i, ∀ e ∈ mons i, (e.sum fun _ k => k) ≤ D) :
    ∃ ψ : Bool → Language.ring.Formula (CoefficientIndices mons),
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CompatibleRing K]
        (c : CoefficientIndices mons → K) (G : Subgroup (KacMatrixGroup K n)),
        (∀ g : KacMatrixGroup K n, g ∈ G ↔
          ∀ i, eval (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2)
            (polynomialWithCoefficients mons c i) = 0) →
        ∀ dual, (ψ dual).Realize c ↔ ModalityAtLeast G (coordinateAction dual) m := by
  classical
  obtain ⟨φ, hφ⟩ := exists_quasifree_formula mons D h1 hD
  choose od hod using fun (dual : Bool) (s : ℕ) =>
    exists_zariskiDim_ge_formula (orbitRelationFormula mons dual) s
  let stratum (dual : Bool) (s : ℕ) :=
    φ dual ⊓ dimensionEqFormula (od dual s) (od dual (s + 1))
  choose sd hsd using fun (dual : Bool) (s : ℕ) => exists_zariskiDim_ge_formula (stratum dual s) (s + m)
  refine ⟨fun dual => Formula.iSup (fun s : Fin (n + 1) => sd dual s), ?_⟩
  intro K _ _ _ c G hG dual
  have horbit (s : ℕ) (x : Fin n → K) :
      (od dual s).Realize (Sum.elim c x) ↔
        (s : WithBot ℕ∞) ≤ zariskiDim (orbitOf G (coordinateAction dual) x) := by
    rw [hod]
    rw [show {y | (orbitRelationFormula mons dual).Realize (Sum.elim (Sum.elim c x) y)} =
      orbitOf G (coordinateAction dual) x from
        Set.ext (realize_orbitRelationFormula mons dual c G hG x)]
  have hStratum (s : ℕ) (x : Fin n → K) :
      (stratum dual s).Realize (Sum.elim c x) ↔ x ∈ quasifreeStratum G (coordinateAction dual) s := by
    dsimp only [stratum]
    rw [Formula.realize_inf, hφ K c G hG,
      realize_dimensionEqFormula _ _ _ s _ (horbit s x) (horbit (s + 1) x)]
    rfl
  have hsd' (s : ℕ) : (sd dual s).Realize c ↔
      ((s + m : ℕ) : WithBot ℕ∞) ≤ zariskiDim (quasifreeStratum G (coordinateAction dual) s) := by
    rw [hsd]
    rw [show {x | (stratum dual s).Realize (Sum.elim c x)} =
      quasifreeStratum G (coordinateAction dual) s from Set.ext (hStratum s)]
  rw [Formula.realize_iSup, ModalityAtLeast]
  simp only [hsd']
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    have hne : (quasifreeStratum G (coordinateAction dual) s).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, zariskiDim_empty] at hs
      exact (not_le_of_gt (WithBot.bot_lt_coe _) hs)
    obtain ⟨d, hd, he⟩ := exists_zariskiDim_eq_nat hne
    rw [he] at hs
    have hsm : s + m ≤ d := by exact_mod_cast hs
    exact ⟨⟨s, by omega⟩, hs.trans_eq he.symm⟩

end

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.Field S_mo_289073

/-- The comparison at a fixed modality threshold transfers from sufficiently large prime
characteristics for bounded-degree algebraic subgroups. -/
theorem characteristicZero_quasifree_modality_comparison (n m : ℕ)
    (hPrime : ∀ D, ∃ B, ∀ p : Nat.Primes, B < p.1 →
      letI : Fact p.1.Prime := ⟨p.2⟩
      let K := AlgebraicClosure (ZMod p.1)
      ∀ G : Subgroup (KacMatrixGroup K n), HasEquationsOfDegree G D →
        (ModalityAtLeast G stdAct m ↔ ModalityAtLeast G dualAct m))
    (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (G : Subgroup (KacMatrixGroup K n)) (hG : IsAlgebraicSubgroup K n G) :
    (ModalityAtLeast G stdAct m ↔ ModalityAtLeast G dualAct m) := by
  exact characteristicZero_of_ringFormulas (fun L _ H dual => ModalityAtLeast H (coordinateAction dual) m)
    (fun mons D h1 hD => exists_quasifree_modality_formula mons D m h1 hD) hPrime K G hG

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open FirstOrder FirstOrder.Language FirstOrder.Ring MvPolynomial S_mo_289073
open scoped Cardinal

/-- After specializing its parameters, a ring formula over an algebraically closed
field gives a finite union of principal opens of affine algebraic sets. -/
theorem exists_finite_presentation_of_formula {α ι K : Type} [Finite α] [Finite ι]
    [Field K] [IsAlgClosed K] [CompatibleRing K]
    (φ : Language.ring.Formula (α ⊕ ι)) (v : α → K) :
    ∃ (J : Type) (_ : Finite J) (I : J → Ideal (MvPolynomial ι K)) (r : J → MvPolynomial ι K),
      {z | φ.Realize (Sum.elim v z)} = ⋃ j, {z ∈ zeroLocus K (I j) | eval z (r j) ≠ 0} := by
  obtain ⟨D, hD⟩ := exists_constructible_formula_data φ
  let J := ↥D
  let I (b : J) : Ideal (MvPolynomial ι K) :=
    Ideal.span (Set.range fun i => specializePolynomial v (b.val.g i))
  let r (b : J) : MvPolynomial ι K := specializePolynomial v b.val.f
  refine ⟨J, inferInstance, I, r, ?_⟩
  ext z
  rw [Set.mem_ofPred_eq, hD K, evaluationPoint_mem_constructible_data, Set.mem_iUnion]
  simp only [Set.mem_ofPred_eq, zeroLocus_span, Set.forall_mem_range, I, r]
  change _ ↔ ∃ b : ↥D, (∀ i, eval z (specializePolynomial v (b.val.g i)) = 0) ∧
    eval z (specializePolynomial v b.val.f) ≠ 0
  simp only [eval_specializePolynomial]
  exact ⟨fun ⟨b, hb, h⟩ => ⟨⟨b, hb⟩, h⟩, fun ⟨b, h⟩ => ⟨b.val, b.property, h⟩⟩

private theorem exists_prime_open_in_piece {K ι : Type} [Field K]
    (I : Ideal (MvPolynomial ι K)) (f : MvPolynomial ι K) (d : ℕ)
    (h : (d : WithBot ℕ∞) ≤ ringKrullDim (AffineCoordinateRing {x ∈ zeroLocus K I | eval x f ≠ 0})) :
    ∃ P : Ideal (MvPolynomial ι K), P.IsPrime ∧ f ∉ P ∧ I ≤ P ∧
      (d : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial ι K ⧸ P) := by
  let S := {x ∈ zeroLocus K I | eval x f ≠ 0}
  let J := vanishingIdeal K S
  obtain ⟨P, hP, hd⟩ := (ringKrullDim_quotient_ge_iff_minimalPrime J d).mp h
  have hIJ : I ≤ J := fun p hp x (hx : x ∈ S) => hx.1 p hp
  refine ⟨P, hP.1.1, ?_, hIJ.trans hP.1.2, hd⟩
  intro hf
  rw [Ideal.minimalPrimes_eq_comap] at hP
  obtain ⟨Q, hQ, rfl⟩ := hP
  have hfQ : Ideal.Quotient.mk J f ∈ Q := hf
  apply notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hfQ hQ
  apply mem_nonZeroDivisors_iff_left.mpr
  intro y hy
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) y
  change Ideal.Quotient.mk J f * Ideal.Quotient.mk J g = 0 at hy
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hy
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  intro x hx
  exact (mul_eq_zero.mp (by simpa only [aeval_eq_eval, map_mul] using hy x hx)).resolve_left hx.2

private theorem exists_quasifreeStratum_formula {K : Type} [Field K] [IsAlgClosed K]
    [CompatibleRing K] {n : ℕ} (G : Subgroup (KacMatrixGroup K n))
    (hG : IsAlgebraicSubgroup K n G) (dual : Bool) (s : ℕ) :
    ∃ (α : Type) (_ : Finite α) (φ : Language.ring.Formula (α ⊕ Fin n)) (v : α → K),
      ∀ x : Fin n → K, φ.Realize (Sum.elim v x) ↔
        x ∈ quasifreeStratum G (coordinateAction dual) s := by
  classical
  obtain ⟨P, hP⟩ := exists_finite_equations hG
  let δ := {f // f ∈ P}
  let mons (i : δ) := i.1.support
  let D := max 1 (P.sup MvPolynomial.totalDegree)
  have hD (i : δ) (e : MatrixIndices n →₀ ℕ) (he : e ∈ mons i) :
      (e.sum fun _ k => k) ≤ D :=
    (MvPolynomial.le_totalDegree he).trans
      ((Finset.le_sup (f := MvPolynomial.totalDegree) i.2).trans (le_max_right _ _))
  let c : CoefficientIndices mons → K := fun i => i.1.1.coeff i.2.1
  have hg := realize_matrix_coefficients G P hP
  obtain ⟨φ, hφ⟩ := exists_quasifree_formula mons D (le_max_left _ _) hD
  obtain ⟨lo, hlo⟩ := exists_zariskiDim_ge_formula (orbitRelationFormula mons dual) s
  obtain ⟨hi, hhi⟩ := exists_zariskiDim_ge_formula (orbitRelationFormula mons dual) (s + 1)
  refine ⟨CoefficientIndices mons, inferInstance, φ dual ⊓ dimensionEqFormula lo hi, c, fun x => ?_⟩
  have hOrbit : {y | (orbitRelationFormula mons dual).Realize (Sum.elim (Sum.elim c x) y)} =
      orbitOf G (coordinateAction dual) x := Set.ext (realize_orbitRelationFormula mons dual c G hg x)
  have hlo' := hlo K (Sum.elim c x)
  have hhi' := hhi K (Sum.elim c x)
  rw [hOrbit] at hlo' hhi'
  rw [Formula.realize_inf, hφ K c G hg, realize_dimensionEqFormula _ _ _ s _ hlo' hhi']
  rfl

private theorem exists_prime_open_subset_definable {α K : Type} [Finite α] [Field K]
    [IsAlgClosed K] [CompatibleRing K] {n d : ℕ}
    (φ : Language.ring.Formula (α ⊕ Fin n)) (v : α → K)
    (hd : (d : WithBot ℕ∞) ≤ zariskiDim {x | φ.Realize (Sum.elim v x)}) :
    ∃ (P : Ideal (MvPolynomial (Fin n) K)) (f : MvPolynomial (Fin n) K),
      P.IsPrime ∧ f ∉ P ∧ (d : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) K ⧸ P) ∧
      ∀ x ∈ zeroLocus K P, eval x f ≠ 0 → φ.Realize (Sum.elim v x) := by
  classical
  obtain ⟨J, hJ, I, f, hS⟩ := exists_finite_presentation_of_formula φ v
  let : Fintype J := Fintype.ofFinite J
  let U (j : J) := {x ∈ zeroLocus K (I j) | eval x (f j) ≠ 0}
  have hU : {x | φ.Realize (Sum.elim v x)} = ⋃ j ∈ (Finset.univ : Finset J), U j := by
    rw [hS]
    ext x
    simp [U]
  let dim (j : J) := ringKrullDim (AffineCoordinateRing (U j))
  have hd' : (d : WithBot ℕ∞) ≤ Finset.univ.sup dim :=
    hd.trans (hU.symm ▸ affineCoordinateRing_dim_le_of_finset_cover Finset.univ U _
      (fun j hj => Finset.le_sup (f := dim) hj))
  obtain ⟨j, _, hj⟩ : ∃ j ∈ (Finset.univ : Finset J), (d : WithBot ℕ∞) ≤ dim j := by
    by_contra! h
    exact (not_lt_of_ge hd') ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr h)
  obtain ⟨P, hP, hf, hIP, hPd⟩ := exists_prime_open_in_piece (I j) (f j) d hj
  refine ⟨P, f j, hP, hf, hPd, fun x hx hxf => ?_⟩
  change x ∈ {x | φ.Realize (Sum.elim v x)}
  rw [hS]
  exact Set.mem_iUnion.mpr ⟨j, fun p hp => hx p (hIP hp), hxf⟩

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3.Lang

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/FixedSubgroup/Orbit.lean#L358
/-- An orbit preserved by a compatible map contains a fixed point when the Lang map is surjective. -/
theorem exists_fixed_in_orbit {H X : Type*} [Group H] [MulAction H X]
    (F : H →* H) (σ : X → X) (hσ : ∀ h x, σ (h • x) = F h • σ x)
    (hLang : Function.Surjective fun h : H => h * (F h)⁻¹)
    (x : X) (hx : σ x ∈ MulAction.orbit H x) :
    ∃ y ∈ MulAction.orbit H x, σ y = y := by
  obtain ⟨g, hg⟩ := hx
  obtain ⟨a, ha⟩ := hLang g⁻¹
  have hg' := congrArg (fun x : H => x⁻¹) ha
  rw [mul_inv_rev, inv_inv, inv_inv] at hg'
  have ha' : F (a⁻¹) * g = a⁻¹ := by
    rw [← hg', map_inv, ← mul_assoc, inv_mul_cancel, one_mul]
  refine ⟨a⁻¹ • x, ⟨a⁻¹, rfl⟩, ?_⟩
  rw [hσ, ← hg, smul_smul, ha']

end OMA.KacQuasifree.H3.Lang

namespace OMA.KacQuasifree.H3.Lang

open scoped BigOperators

/-- The endomorphism induced by Frobenius on the coset space. -/
def frobCosets {H : Type*} [Group H] (S : Subgroup H)
    (F : H →* H) (hS : ∀ s ∈ S, F s ∈ S) : H ⧸ S → H ⧸ S :=
  Quotient.map' F (by
    intro g h hgh
    rw [QuotientGroup.leftRel_apply] at hgh ⊢
    rw [← map_inv, ← map_mul]
    exact hS _ hgh)

private theorem frobCosets_mk {H : Type*} [Group H] (S : Subgroup H)
    (F : H →* H) (hS : ∀ s ∈ S, F s ∈ S) (g : H) :
    frobCosets S F hS (QuotientGroup.mk g) = QuotientGroup.mk (F g) := rfl

private def frobDifference {H : Type*} [Group H] (F : H →* H) (g : H) : H :=
  g⁻¹ * F g

private theorem fixed_mul_inv_of_frobDifference_eq {H : Type*} [Group H]
    (F : H →* H) {g h : H} (he : frobDifference F g = frobDifference F h) :
    F (g * h⁻¹) = g * h⁻¹ := by
  have he' : F g = g * (h⁻¹ * F h) := by
    change F g = g * frobDifference F h
    rw [← he]
    simp [frobDifference]
  simp [map_mul, map_inv, he', mul_assoc]

private theorem frobDifference_fixed_mul {H : Type*} [Group H] (F : H →* H)
    {v : H} (hv : F v = v) (g : H) : frobDifference F (v * g) = frobDifference F g := by
  simp [frobDifference, mul_inv_rev, map_mul, hv, mul_assoc]

private def frobDifferenceFiberEquiv {H : Type*} [Group H] (F : H →* H) (g : H) :
    {h : H // frobDifference F h = frobDifference F g} ≃ {v : H // F v = v} where
  toFun h := ⟨h * g⁻¹, fixed_mul_inv_of_frobDifference_eq F h.property⟩
  invFun v := ⟨v * g, frobDifference_fixed_mul F v.property g⟩
  left_inv h := Subtype.ext (by simp)
  right_inv v := Subtype.ext (by simp)

private theorem frobDifference_mem_of_fixed_coset {H : Type*} [Group H]
    {S : Subgroup H} {F : H →* H} {hS : ∀ s ∈ S, F s ∈ S}
    {x : H ⧸ S} (hx : frobCosets S F hS x = x) {g : H}
    (hg : QuotientGroup.mk g = x) : frobDifference F g ∈ S := by
  have he : (QuotientGroup.mk (F g) : H ⧸ S) = QuotientGroup.mk g := by
    rw [← frobCosets_mk S F hS, hg, hx]
  exact QuotientGroup.eq.mp he.symm

private theorem eq_frobDifference_mul {H A : Type*} [Group H] [Group A]
    {S : Subgroup H} (π : S →* A) (F : H →* H)
    (hker : ∀ n : π.ker, ∃ t : π.ker, (t : H) = F (n : H))
    (g : H) (c : S) (hc : frobDifference F g = (c : H)) (n : π.ker) :
    ∃ c' : S, frobDifference F (g * (n : H)) = (c' : H) ∧ π c' = π c := by
  obtain ⟨fn, hfn⟩ := hker n
  have hn : π (n : S) = 1 := n.property
  have hfn' : π (fn : S) = 1 := fn.property
  refine ⟨(n : S)⁻¹ * c * (fn : S), ?_, by simp [hn, hfn']⟩
  simp only [frobDifference, mul_inv_rev, map_mul, Subgroup.coe_mul, Subgroup.coe_inv, hfn]
  rw [← hc]
  simp only [frobDifference, mul_assoc]

/-- Frobenius-fixed elements of the kernel conjugated by the representative `g`. -/
def fixedConjugateKernel {H A : Type*} [Group H] [Group A] {S : Subgroup H}
    (π : S →* A) (F : H →* H) (g : H) :=
  {u : π.ker // F (g * (u : H) * g⁻¹) = g * (u : H) * g⁻¹}

private noncomputable def frobDifferenceCosetFiberEquiv {H A : Type*} [Group H] [Group A]
    {S : Subgroup H} (π : S →* A) (F : H →* H)
    (hLangKer : ∀ (j : S) (a : π.ker), ∃ n : π.ker,
      (n : H) * (((j : H) * F (n : H) * (j : H)⁻¹))⁻¹ = (a : H))
    (g : H) (s c j : S) (hc : frobDifference F (g * (s : H)) = (c : H))
    (hj : π c = π j) :
    {n : π.ker // frobDifference F (g * (s : H) * (n : H)) = (j : H)} ≃
      fixedConjugateKernel π F g := by
  classical
  let a : π.ker := ⟨c * j⁻¹, by change π (c * j⁻¹) = 1; simp [hj]⟩
  let t := (hLangKer j a).choose
  have ht := (hLangKer j a).choose_spec
  change (t : H) * ((j : H) * F (t : H) * (j : H)⁻¹)⁻¹ = (c : H) * (j : H)⁻¹ at ht
  have htc : (t : H) * (j : H) * (F (t : H))⁻¹ = (c : H) := by
    calc
      _ = ((t : H) * ((j : H) * F (t : H) * (j : H)⁻¹)⁻¹) * (j : H) := by group
      _ = _ := by rw [ht]; group
  have htf : frobDifference F (g * (s : H) * (t : H)) = (j : H) := by
    calc
      _ = (t : H)⁻¹ * frobDifference F (g * (s : H)) * F (t : H) := by
        simp only [frobDifference, map_mul, mul_inv_rev]
        group
      _ = _ := by rw [hc, ← htc]; group
  have hπt : π (t : S) = 1 := t.property
  refine
    { toFun := fun n => ⟨⟨s * (n.1 : S) * (t : S)⁻¹ * s⁻¹, ?_⟩, ?_⟩
      invFun := fun u => ⟨⟨s⁻¹ * (u.1 : S) * s * (t : S), ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hn : π (n.1 : S) = 1 := n.1.property
    change π (s * (n.1 : S) * (t : S)⁻¹ * s⁻¹) = 1
    simp [hn, hπt]
  · have hef := fixed_mul_inv_of_frobDifference_eq F (n.property.trans htf.symm)
    change F (g * ↑(s * (n.1 : S) * (t : S)⁻¹ * s⁻¹) * g⁻¹) =
      g * ↑(s * (n.1 : S) * (t : S)⁻¹ * s⁻¹) * g⁻¹
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    have he : g * ((s : H) * (n.1 : H) * (t : H)⁻¹ * (s : H)⁻¹) * g⁻¹ =
        g * (s : H) * (n.1 : H) * (g * (s : H) * (t : H))⁻¹ := by group
    rw [he]
    exact hef
  · have hu : π (u.1 : S) = 1 := u.1.property
    change π (s⁻¹ * (u.1 : S) * s * (t : S)) = 1
    simp [hu, hπt]
  · have hef := (frobDifference_fixed_mul F u.property (g * (s : H) * (t : H))).trans htf
    change frobDifference F (g * (s : H) * ↑(s⁻¹ * (u.1 : S) * s * (t : S))) = (j : H)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    convert hef using 2
    group
  · intro n
    apply Subtype.ext
    apply Subtype.ext
    change s⁻¹ * (s * (n.1 : S) * (t : S)⁻¹ * s⁻¹) * s * (t : S) = (n.1 : S)
    group
  · intro u
    apply Subtype.ext
    apply Subtype.ext
    change s * (s⁻¹ * (u.1 : S) * s * (t : S)) * (t : S)⁻¹ * s⁻¹ = (u.1 : S)
    group

/-- For a homogeneous space with a Frobenius-fixed base point, the sum of the orders
of the conjugated fixed kernels is the order of the ambient fixed group. Lang
surjectivity is used on the ambient group and on the kernel of the component
quotient with each twisted Frobenius. -/
theorem finite_and_card_fixedConjugateKernel {H A : Type*} [Group H] [Group A] [Fintype A]
    (S : Subgroup H) (π : S →* A) (hπ : Function.Surjective π)
    (F : H →* H) (hS : ∀ s ∈ S, F s ∈ S)
    (hker : ∀ n : π.ker, ∃ t : π.ker, (t : H) = F (n : H))
    (hLang : Function.Surjective fun h : H => h * (F h)⁻¹)
    (hLangKer : ∀ (j : S) (a : π.ker), ∃ n : π.ker,
      (n : H) * ((j : H) * F (n : H) * (j : H)⁻¹)⁻¹ = (a : H))
    [Finite {h : H // F h = h}] :
    Finite {x : H ⧸ S // frobCosets S F hS x = x} ∧
      Nat.card (Σ x : {x : H ⧸ S // frobCosets S F hS x = x},
        fixedConjugateKernel π F x.1.out) = Nat.card {h : H // F h = h} := by
  classical
  let X := {x : H ⧸ S // frobCosets S F hS x = x}
  let U := {h : H // F h = h}
  let j : A → S := fun a => (hπ a).choose
  have hj (a : A) : π (j a) = a := (hπ a).choose_spec
  let R := {h : H // ∃ a : A, frobDifference F h = (j a : H)}
  let P (a : A) := {h : H // frobDifference F h = (j a : H)}
  have eA : (Σ a : A, P a) ≃ R := Equiv.ofBijective
    (fun p => ⟨p.2.1, p.1, p.2.2⟩) (by
      constructor
      · rintro ⟨a, h⟩ ⟨a', h'⟩ he
        have hh : (h : H) = (h' : H) := congrArg Subtype.val he
        have ha : j a = j a' := Subtype.ext (h.property.symm.trans (hh ▸ h'.property))
        have haa : a = a' := by simpa only [hj] using congrArg π ha
        subst a'
        exact congrArg (Sigma.mk a) (Subtype.ext hh)
      · rintro ⟨h, a, ha⟩
        exact ⟨⟨a, ⟨h, ha⟩⟩, rfl⟩)
  have eP (a : A) : P a ≃ U := by
    let h := (hLang (j a : H)).choose
    have hh := (hLang (j a : H)).choose_spec
    have hd : frobDifference F h⁻¹ = (j a : H) := by
      simpa only [frobDifference, inv_inv, map_inv] using hh
    change {g : H // frobDifference F g = (j a : H)} ≃ U
    rw [← hd]
    exact frobDifferenceFiberEquiv F h⁻¹
  let (a : A) : Finite (P a) := Finite.of_equiv U (eP a).symm
  have hA : Nat.card R = Nat.card A * Nat.card U := by
    rw [← Nat.card_congr eA, Nat.card_sigma]
    simp only [fun a => Nat.card_congr (eP a), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.cast_id, Nat.card_eq_fintype_card (α := A)]
  let g (x : X) := x.1.out
  have hg (x : X) : (QuotientGroup.mk (g x) : H ⧸ S) = x.1 := QuotientGroup.out_eq' x.1
  have hgj (x : X) (b : A) : (QuotientGroup.mk (g x * (j b : H)) : H ⧸ S) = x.1 :=
    (QuotientGroup.mk_mul_of_mem (g x) (j b).property).trans (hg x)
  let c (x : X) (b : A) : S := ⟨frobDifference F (g x * (j b : H)),
    frobDifference_mem_of_fixed_coset x.property (hgj x b)⟩
  let N (x : X) (b : A) := {n : π.ker //
    frobDifference F (g x * (j b : H) * (n : H)) = (j (π (c x b)) : H)}
  have hgn (x : X) (b : A) (n : π.ker) :
      (QuotientGroup.mk (g x * (j b : H) * (n : H)) : H ⧸ S) = x.1 :=
    (QuotientGroup.mk_mul_of_mem _ (n : S).property).trans (hgj x b)
  have eX : (Σ x : X, Σ b : A, N x b) ≃ R := Equiv.ofBijective
    (fun p => ⟨g p.1 * (j p.2.1 : H) * (p.2.2.1 : H), π (c p.1 p.2.1), p.2.2.property⟩) (by
      constructor
      · rintro ⟨x, b, n⟩ ⟨x', b', n'⟩ hh
        have he : g x * (j b : H) * (n.1 : H) = g x' * (j b' : H) * (n'.1 : H) :=
          congrArg Subtype.val hh
        have hx : x = x' := Subtype.ext ((hgn x b n.1).symm.trans
          ((congrArg (QuotientGroup.mk : H → H ⧸ S) he).trans (hgn x' b' n'.1)))
        subst x'
        have he' : j b * (n.1 : S) = j b' * (n'.1 : S) := by
          apply Subtype.ext
          simpa only [Subgroup.coe_mul, mul_assoc] using
            mul_left_cancel (by simpa only [mul_assoc] using he)
        have hn : π (n.1 : S) = 1 := n.1.property
        have hn' : π (n'.1 : S) = 1 := n'.1.property
        have hb : b = b' := by simpa only [map_mul, hj, hn, hn', mul_one] using congrArg π he'
        subst b'
        have hh' : n = n' := Subtype.ext (Subtype.ext (mul_left_cancel he'))
        exact congrArg (fun n => (⟨x, b, n⟩ : Σ x : X, Σ b : A, N x b)) hh'
      · rintro ⟨h, a, ha⟩
        have hf : frobCosets S F hS (QuotientGroup.mk h) = QuotientGroup.mk h := by
          rw [frobCosets_mk, eq_comm, QuotientGroup.eq]
          change frobDifference F h ∈ S
          rw [ha]
          exact (j a).property
        let x : X := ⟨QuotientGroup.mk h, hf⟩
        let s : S := ⟨(g x)⁻¹ * h, QuotientGroup.eq.mp (hg x)⟩
        let b := π s
        let n : π.ker := ⟨(j b)⁻¹ * s, by change π ((j b)⁻¹ * s) = 1; simp [hj, b]⟩
        have hprod : g x * (j b : H) * (n : H) = h := by
          change g x * (j b : H) * ((j b : H)⁻¹ * ((g x)⁻¹ * h)) = h
          group
        obtain ⟨d, hd, hpd⟩ := eq_frobDifference_mul π F hker (g x * (j b : H)) (c x b) rfl n
        rw [hprod] at hd
        have hjd : j a = d := Subtype.ext (ha.symm.trans hd)
        have hab : a = π (c x b) := by simpa only [hj, hpd] using congrArg π hjd
        refine ⟨⟨x, b, ⟨n, ?_⟩⟩, Subtype.ext hprod⟩
        rw [hprod, ha, hab])
  have eN (x : X) : (Σ b : A, N x b) ≃ A × fixedConjugateKernel π F (g x) :=
    (Equiv.sigmaCongrRight fun b => frobDifferenceCosetFiberEquiv π F hLangKer
      (g x) (j b) (c x b) (j (π (c x b))) rfl (hj _).symm).trans (Equiv.sigmaEquivProd _ _)
  let (x : X) : Finite (fixedConjugateKernel π F (g x)) := Finite.of_injective
    (fun u => (⟨g x * (u.1 : H) * (g x)⁻¹, u.property⟩ : U)) (by
      intro u v he
      have hh := congrArg Subtype.val he
      apply Subtype.ext
      apply Subtype.ext
      exact Subtype.ext (mul_left_cancel (mul_right_cancel hh)))
  let (x : X) : Finite (Σ b : A, N x b) := Finite.of_equiv _ (eN x).symm
  let : Finite R := Finite.of_equiv _ eA
  let : Finite (Σ x : X, Σ b : A, N x b) := Finite.of_equiv R eX.symm
  have hfin : Finite X := Finite.of_surjective
    (fun s : Σ x : X, Σ b : A, N x b => s.1) (fun x =>
      ⟨⟨x, (eN x).symm (1, ⟨1, by simp⟩)⟩, rfl⟩)
  let : Fintype X := Fintype.ofFinite X
  have hX : Nat.card R = Nat.card A * ∑ x : X, Nat.card (fixedConjugateKernel π F (g x)) := by
    rw [← Nat.card_congr eX, Nat.card_sigma, Finset.mul_sum]
    simp only [fun x => Nat.card_congr (eN x), Nat.card_prod]
  refine ⟨hfin, ?_⟩
  rw [Nat.card_sigma]
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hX.symm.trans hA)

end OMA.KacQuasifree.H3.Lang

namespace OMA.KacQuasifree.H3

open scoped BigOperators

/-- An element annihilated by some power of `p`. -/
def IsPrimePowerOrder (p : ℕ) {G : Type*} [Group G] (g : G) : Prop :=
  ∃ k : ℕ, g ^ (p ^ k) = 1

private theorem eq_of_pow_eq_of_order_coprime {G : Type*} [Group G] {s t : G} {r : ℕ}
    (hs : (orderOf s).Coprime r) (ht : (orderOf t).Coprime r) (h : s ^ r = t ^ r) :
    s = t := by
  have he : orderOf s = orderOf t := by rw [← hs.orderOf_pow, h, ht.orderOf_pow]
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hs.symm
  have htm : (t ^ r) ^ m = t := by
    conv_rhs => rw [← pow_one t]
    rw [← pow_mul, pow_eq_pow_iff_modEq]
    rw [← he]
    exact pow_eq_pow_iff_modEq.mp (show s ^ (r * m) = s ^ 1 by simpa only [← pow_mul, pow_one] using hm)
  exact hm.symm.trans ((congrArg (fun x : G => x ^ m) h).trans htm)

private theorem eq_primeToOrder_parts_of_mul_eq {G : Type*} [Group G] {p : ℕ}
    {s t u v : G} (hs : p.Coprime (orderOf s)) (ht : p.Coprime (orderOf t))
    (hu : IsPrimePowerOrder p u) (hv : IsPrimePowerOrder p v)
    (hsu : Commute s u) (htv : Commute t v) (he : s * u = t * v) : s = t := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  have hau : u ^ (p ^ (i + j)) = 1 := by rw [pow_add, pow_mul, hi, one_pow]
  have hav : v ^ (p ^ (i + j)) = 1 := by
    rw [Nat.add_comm i j, pow_add, pow_mul, hj, one_pow]
  apply eq_of_pow_eq_of_order_coprime (hs.symm.pow_right _) (ht.symm.pow_right _)
  simpa only [hsu.mul_pow, htv.mul_pow, hau, hav, mul_one] using
    congrArg (fun x : G => x ^ (p ^ (i + j))) he

private theorem exists_primeToOrder_mul_primePowerOrder {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (g : G) (hg : IsOfFinOrder g) :
    ∃ s u : G, p.Coprime (orderOf s) ∧ IsPrimePowerOrder p u ∧ Commute s u ∧ s * u = g := by
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hg.orderOf_pos.ne' p hp.ne_one
  have hpow : (g ^ p ^ k) ^ m = 1 := by rw [← pow_mul, ← hkm, pow_orderOf_eq_one]
  have hco : p.Coprime (orderOf (g ^ p ^ k)) :=
    (hp.coprime_iff_not_dvd.mpr hm).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hpow)
  obtain ⟨r, hr⟩ := exists_pow_eq_self_of_coprime (hco.pow_left k)
  let s := (g ^ p ^ k) ^ r
  let u := s⁻¹ * g
  have hsg : Commute s g := ((Commute.refl g).pow_left (p ^ k)).pow_left r
  have hsr : s ^ (p ^ k) = g ^ (p ^ k) := by
    change ((g ^ (p ^ k)) ^ r) ^ (p ^ k) = _
    rw [pow_right_comm, hr]
  refine ⟨s, u, hco.coprime_dvd_right (orderOf_pow_dvd _), ⟨k, ?_⟩, ?_, ?_⟩
  · rw [show u = s⁻¹ * g from rfl, hsg.inv_left.mul_pow, inv_pow, hsr, inv_mul_cancel]
  · exact (Commute.refl s).inv_right.mul_right hsg
  · simp [u]

/-- Each element of finite order is a unique product of a commuting element
of order prime to `p` and an element of `p`-power order. -/
noncomputable def primePowerOrderDecomposition {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) :
    (Σ s : {s : G // p.Coprime (orderOf s)},
      {u : G // IsPrimePowerOrder p u ∧ Commute (s : G) u}) ≃ G :=
  Equiv.ofBijective (fun z => (z.1 : G) * (z.2 : G)) (by
    constructor
    · rintro ⟨s, u⟩ ⟨t, v⟩ he
      have hst : s = t := Subtype.ext (eq_primeToOrder_parts_of_mul_eq s.property t.property
        u.property.1 v.property.1 u.property.2 v.property.2 he)
      subst t
      exact congrArg (Sigma.mk s) (Subtype.ext (mul_left_cancel he))
    · intro g
      obtain ⟨s, u, hs, hu, hc, h⟩ :=
        exists_primeToOrder_mul_primePowerOrder hp g (isOfFinOrder_of_finite g)
      exact ⟨⟨⟨s, hs⟩, ⟨u, hu, hc⟩⟩, h⟩)

/-- Counting a finite group by the prime-to-`p` part of each element. -/
theorem sum_card_primePowerOrder_centralizers {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) [Fintype {s : G // p.Coprime (orderOf s)}] :
    (∑ s : {s : G // p.Coprime (orderOf s)},
      Nat.card {u : G // IsPrimePowerOrder p u ∧ Commute (s : G) u}) = Nat.card G := by
  rw [← Nat.card_sigma, Nat.card_congr (primePowerOrderDecomposition hp)]

/-- If the elements of order prime to `p` form a central subgroup, an element
of the group is determined by its primary parts in that subgroup and in the
set of elements of `p`-power order. -/
theorem card_eq_card_mul_card_primePowerOrder {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (T : Subgroup G)
    (hT : ∀ s : G, s ∈ T ↔ p.Coprime (orderOf s))
    (hcentral : ∀ s ∈ T, ∀ u : G, Commute s u) :
    Nat.card G = Nat.card T * Nat.card {u : G // IsPrimePowerOrder p u} := by
  let eT : {s : G // p.Coprime (orderOf s)} ≃ T := Equiv.subtypeEquivRight fun s => (hT s).symm
  let eU (s : {s : G // p.Coprime (orderOf s)}) :
      {u : G // IsPrimePowerOrder p u ∧ Commute (s : G) u} ≃
        {u : G // IsPrimePowerOrder p u} :=
    Equiv.subtypeEquivRight fun u => and_iff_left (hcentral s ((hT s).2 s.property) u)
  rw [← Nat.card_prod]
  exact Nat.card_congr ((primePowerOrderDecomposition hp).symm.trans
    ((Equiv.sigmaCongrRight eU).trans ((Equiv.sigmaEquivProd _ _).trans
      (Equiv.prodCongr eT (Equiv.refl _)))))

/-- The arithmetic in the maximal-torus count. Count group elements once by
the prime-to-`p` part and once by a maximal torus and an element of its
centralizer. If the count is known for the proper connected centralizers,
only the terms belonging to central elements remain. -/
theorem sum_torusWeights_eq_unipotentCount {S T : Type*} [Fintype S] [Fintype T]
    (central : Finset S) (hcentral : central.Nonempty)
    (contains : S → T → Prop) [DecidableRel contains]
    (u : S → ℕ) (w : T → ℕ) (U : ℕ)
    (hsums : ∑ s, u s = ∑ t, ∑ s, if contains s t then w t else 0)
    (hu : ∀ s ∈ central, u s = U)
    (ht : ∀ s ∈ central, ∀ t, contains s t)
    (hproper : ∀ s ∉ central, u s = ∑ t, if contains s t then w t else 0) :
    U = ∑ t, w t := by
  classical
  let v (s : S) := ∑ t, if contains s t then w t else 0
  have huv : ∑ s, u s = ∑ s, v s := by rw [hsums, Finset.sum_comm]
  have hu' : ∑ s ∈ central, u s = central.card * U := by
    simp [Finset.sum_congr rfl hu]
  have hv : ∀ s ∈ central, v s = ∑ t, w t := by
    intro s hs
    simp [v, ht s hs]
  have hv' : ∑ s ∈ central, v s = central.card * ∑ t, w t := by
    rw [Finset.sum_congr rfl hv]
    simp
  have hcompl : ∑ s ∈ centralᶜ, u s = ∑ s ∈ centralᶜ, v s :=
    Finset.sum_congr rfl (fun s hs => hproper s (Finset.mem_compl.mp hs))
  rw [← Finset.sum_add_sum_compl central u, ← Finset.sum_add_sum_compl central v,
    hcompl, hu', hv'] at huv
  exact Nat.eq_of_mul_eq_mul_left hcentral.card_pos (Nat.add_right_cancel huv)

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial
open scoped BigOperators

private noncomputable def affinePointEval {K ι : Type} [Field K] {S : Set (ι → K)} {x : ι → K}
    (hx : x ∈ S) : AffineCoordinateRing S →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (aeval x) (fun _ hp => hp x hx)

private theorem affinePointEval_surjective {K ι : Type} [Field K] {S : Set (ι → K)}
    {x : ι → K} (hx : x ∈ S) : Function.Surjective (affinePointEval hx) :=
  fun z => ⟨algebraMap K (AffineCoordinateRing S) z, (affinePointEval hx).commutes z⟩

/-- Recover a geometric point from a lift of a field-valued point to a coordinate ring. -/
private theorem exists_affinePoint_of_lift {K ι A : Type} [Field K] [CommRing A] [Algebra K A]
    {S : Set (ι → K)} (hS : ∃ J : Ideal (MvPolynomial ι K), S = zeroLocus K J)
    (φ : A →ₐ[K] AffineCoordinateRing S) (e : A →ₐ[K] K)
    (g : AffineCoordinateRing S →+* K) (hg : g.comp φ.toRingHom = e.toRingHom) :
    ∃ x ∈ S, ∀ f : MvPolynomial ι K, g (Ideal.Quotient.mkₐ K (vanishingIdeal K S) f) = eval x f := by
  let mk := Ideal.Quotient.mkₐ K (vanishingIdeal K S)
  let x (i : ι) := g (mk (X i))
  have he : g.comp mk.toRingHom = eval x := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hc := RingHom.congr_fun hg (algebraMap K A c)
      change g (φ (algebraMap K A c)) = e (algebraMap K A c) at hc
      rw [φ.commutes, e.commutes] at hc
      change g (algebraMap K (AffineCoordinateRing S) c) = c at hc
      change g (mk (C c)) = eval x (C c)
      rw [eval_C, show mk (C c) = algebraMap K (AffineCoordinateRing S) c from mk.commutes c, hc]
    · intro i
      change x i = eval x (X i)
      exact (eval_X _).symm
  have heval (f : MvPolynomial ι K) : g (mk f) = eval x f := RingHom.congr_fun he f
  refine ⟨x, ?_, heval⟩
  obtain ⟨I, hI⟩ := hS
  rw [hI]
  intro f hf
  have hv : f ∈ vanishingIdeal K S := fun z hz => (hI ▸ hz : z ∈ zeroLocus K I) f hf
  have h0 : mk f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hv
  change eval x f = 0
  rw [← heval, h0, map_zero]

/-- An algebra generated by finitely many elements whose `q)-th powers
are linear combinations of those generators is module finite. The spanning
monomials have each exponent less than `q`. -/
theorem finite_of_pow_eq_sum {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype ι] {q : ℕ} (hq : 1 < q) (x : ι → A)
    (hx : Function.Surjective (aeval x : MvPolynomial ι R → A))
    (hpow : ∀ i, ∃ c : ι → R, x i ^ q = ∑ j, c j • x j) : Module.Finite R A := by
  classical
  let m (a : ι → ℕ) := ∏ i, x i ^ a i
  let E : Submodule R A := Submodule.span R (Set.range fun a : ι → Fin q => m fun i => a i)
  have hadd (a b : ι → ℕ) : m (a + b) = m a * m b := by
    simp only [m, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  let d (a : ι → ℕ) := ∑ i, a i
  have hdadd (a b : ι → ℕ) : d (a + b) = d a + d b := by
    simp only [d, Pi.add_apply, Finset.sum_add_distrib]
  let single (i : ι) (k : ℕ) := fun j : ι => if j = i then k else 0
  have hsingle (i : ι) (k : ℕ) : m (single i k) = x i ^ k := by
    calc
      m (single i k) = x i ^ single i k i := by
        apply Finset.prod_eq_single i
        · intro j _ hj
          simp [single, hj]
        · simp
      _ = _ := by simp [single]
  have hdsingle (i : ι) (k : ℕ) : d (single i k) = k := by
    simp [d, single]
  have hmem : ∀ a : ι → ℕ, m a ∈ E := by
    have aux (n : ℕ) : ∀ a : ι → ℕ, d a = n → m a ∈ E := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro a ha
        by_cases h : ∀ i, a i < q
        · exact Submodule.subset_span ⟨fun i => ⟨a i, h i⟩, rfl⟩
        · push Not at h
          obtain ⟨i, hi⟩ := h
          let b := a - single i q
          have hab : b + single i q = a := by
            ext j
            by_cases hj : j = i
            · subst j
              simp [b, single, Nat.sub_add_cancel hi]
            · simp [b, single, hj]
          have hb : n = d b + q := by rw [← ha, ← hab, hdadd, hdsingle]
          obtain ⟨c, hc⟩ := hpow i
          have hrewrite : m a = ∑ j, c j • m (b + single j 1) := by
            rw [← hab, hadd, hsingle, hc, Finset.mul_sum]
            simp only [hadd, hsingle, pow_one, Algebra.mul_smul_comm]
          rw [hrewrite]
          apply Submodule.sum_mem
          intro j _
          apply E.smul_mem
          apply ih (d (b + single j 1)) _ _ rfl
          rw [hdadd, hdsingle, hb]
          omega
    exact fun a => aux (d a) a rfl
  have htop : E = ⊤ := by
    apply top_unique
    intro z hz
    clear hz
    obtain ⟨f, rfl⟩ := hx z
    induction f using MvPolynomial.induction_on' with
    | monomial a r =>
      rw [aeval_monomial, ← Algebra.smul_def]
      apply E.smul_mem
      rw [Finsupp.prod_fintype]
      · exact hmem a
      · intro i
        exact pow_zero (x i)
    | add f g hf hg => rw [map_add]; exact E.add_mem hf hg
  exact ⟨htop ▸ Submodule.fg_span (Set.finite_range _)⟩

private theorem injective_of_integral_endomorphism {A : Type} [CommRing A] [IsDomain A]
    (φ : A →+* A) (hφ : φ.IsIntegral) {d : ℕ} (hd : ringKrullDim A = (d : WithBot ℕ∞)) :
    Function.Injective φ := by
  let I := RingHom.ker φ
  let ψ := φ.kerLift
  let : Algebra (A ⧸ I) A := ψ.toAlgebra
  have : FaithfulSMul (A ⧸ I) A := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    φ.kerLift_injective
  have : Algebra.IsIntegral (A ⧸ I) A := ⟨hφ.kerLift⟩
  have hdim := integral_dimension (R := A ⧸ I) (S := A)
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  have hnz : a ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero hne
  have hq : Ideal.Quotient.mk I a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have ht := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective hnz hq
  have he : (d : WithBot ℕ∞) + 1 = ((d + 1 : ℕ) : WithBot ℕ∞) := by norm_cast
  rw [← hdim, hd, he] at ht
  have hd' : d + 1 ≤ d := by exact_mod_cast ht
  omega

/-- A polynomial self-map of an irreducible affine algebraic set is surjective
if the `q)-th powers of its input coordinates are linear combinations of
its input coordinates with polynomial coefficients in the output coordinates. -/
theorem surjective_of_polynomial_pow_linear {K ι : Type} [Field K] [IsAlgClosed K] [Fintype ι]
    (S : Set (ι → K)) (hS : ∃ J : Ideal (MvPolynomial ι K), S = zeroLocus K J)
    [(vanishingIdeal K S).IsPrime] {q : ℕ} (hq : 1 < q) (f : S → S)
    (P : ι → MvPolynomial ι K) (hP : ∀ (x : S) i, (f x).1 i = eval x.1 (P i))
    (B : ι → ι → MvPolynomial ι K)
    (hB : ∀ (x : S) i, x.1 i ^ q = ∑ j, eval (f x).1 (B i j) * x.1 j) :
    Function.Surjective f := by
  classical
  let I := vanishingIdeal K S
  let A := MvPolynomial ι K ⧸ I
  let mk := Ideal.Quotient.mkₐ K I
  let F : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := bind₁ P
  have hF (x : S) (p : MvPolynomial ι K) : eval x.1 (F p) = eval (f x).1 p := by
    have he : (aeval x.1).comp F = aeval (f x).1 := by
      ext i
      simp only [AlgHom.comp_apply, F, bind₁_X_right, aeval_X]
      exact (hP x i).symm
    exact DFunLike.congr_fun he p
  have hzero (p : MvPolynomial ι K) : mk p = 0 ↔ ∀ x : S, eval x.1 p = 0 := by
    change Ideal.Quotient.mk I p = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun h x => h x.1 x.property, fun h _ hx => h ⟨_, hx⟩⟩
  let φ : A →ₐ[K] A := Ideal.Quotient.liftₐ I (mk.comp F) (by
    intro p hp
    change mk (F p) = 0
    exact (hzero _).mpr fun x => (hF x _).trans (hp (f x).1 (f x).property))
  have hφ (p : MvPolynomial ι K) : φ (mk p) = mk (F p) := rfl
  let x (i : ι) := mk (X i)
  have hfinite : φ.toRingHom.Finite := by
    unfold RingHom.Finite
    let : Algebra A A := φ.toRingHom.toAlgebra
    change @Module.Finite A A _ _ (Algebra.toModule)
    apply finite_of_pow_eq_sum hq x
    · let ev := MvPolynomial.eval₂Hom (algebraMap A A) x
      change Function.Surjective ev
      have hcomp : ev.comp (MvPolynomial.map (algebraMap K A)) = mk.toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro k
          change MvPolynomial.eval₂Hom (algebraMap A A) x (MvPolynomial.map _ (C k)) = mk (C k)
          rw [map_C, eval₂Hom_C]
          change φ (algebraMap K A k) = mk (C k)
          rw [AlgHom.commutes]
          exact (mk.commutes k).symm
        · intro i
          change MvPolynomial.eval₂Hom (algebraMap A A) x (MvPolynomial.map _ (X i)) = mk (X i)
          rw [map_X, eval₂Hom_X']
      intro z
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := I) z
      exact ⟨MvPolynomial.map (algebraMap K A) p,
        (congrArg (fun g : MvPolynomial ι K →+* A => g p) hcomp).trans hp⟩
    · intro i
      refine ⟨fun j => mk (B i j), ?_⟩
      change mk (X i) ^ q = ∑ j, φ (mk (B i j)) * mk (X j)
      simp only [hφ, ← map_mul, ← map_sum, ← map_pow]
      rw [← sub_eq_zero, ← map_sub, hzero]
      intro t
      simpa only [map_sub, map_pow, map_sum, map_mul, eval_X, hF, sub_eq_zero] using hB t i
  have : IsDomain A := Ideal.Quotient.isDomain _
  have : Algebra.FiniteType K A := .of_surjective mk Ideal.Quotient.mk_surjective
  obtain ⟨d, hd, _⟩ := exists_dimension_eq_trdeg (K := K) (A := A)
  have hinj := injective_of_integral_endomorphism φ.toRingHom hfinite.to_isIntegral hd
  intro y
  let e : A →ₐ[K] K := Ideal.Quotient.liftₐ I (aeval y.1) (fun _ hp => hp y.1 y.property)
  obtain ⟨z, hz⟩ := hfinite.to_isIntegral.comap_surjective hinj
    (PrimeSpectrum.comap e.toRingHom (IsLocalRing.closedPoint K))
  obtain ⟨g, hg, _⟩ := exists_ring_lift_of_comap_eq φ.toRingHom hfinite.finiteType
    e.toRingHom (T := Set.univ) Topology.IsConstructible.univ ⟨z, Set.mem_univ _, hz⟩
  obtain ⟨a, ha, heval⟩ := exists_affinePoint_of_lift hS φ e g hg
  refine ⟨⟨a, ha⟩, Subtype.ext (funext fun i => ?_)⟩
  rw [hP, ← heval]
  change g (mk (P i)) = y.1 i
  have hi := RingHom.congr_fun hg (x i)
  change g (φ (mk (X i))) = aeval y.1 (X i) at hi
  rw [hφ] at hi
  change g (mk (bind₁ P (X i))) = aeval y.1 (X i) at hi
  rwa [bind₁_X_right, aeval_X] at hi

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial
open scoped BigOperators

/-- Coordinates for a matrix and its inverse. -/
abbrev MatrixPairIndices (n : ℕ) := Bool × (Fin n × Fin n)

def matrixPairEntries {K : Type} [Field K] {n : ℕ}
    (g : KacMatrixGroup K n) : MatrixPairIndices n → K
  | (false, i, j) => (g : Matrix (Fin n) (Fin n) K) i j
  | (true, i, j) => g.inv i j

def matrixPairLocus {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) : Set (MatrixPairIndices n → K) :=
  Set.range fun g : G => matrixPairEntries g.1

private def pairMatrix {R : Type} {n : ℕ}
    (a : MatrixPairIndices n → R) (b : Bool) : Matrix (Fin n) (Fin n) R :=
  fun i j => a (b, i, j)

private noncomputable def pairVariables (K : Type) [Field K] (n : ℕ) (b : Bool) :
    Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K) :=
  fun i j => X (b, i, j)

private theorem eval_pairVariables {K : Type} [Field K] {n : ℕ}
    (a : MatrixPairIndices n → K) (b : Bool) :
    (pairVariables K n b).map (eval a) = pairMatrix a b := by
  ext i j
  exact eval_X (b, i, j)

private theorem eval_matrix_C {K ι m n : Type} [Field K]
    (x : ι → K) (A : Matrix m n K) : (A.map C).map (eval x) = A :=
  Matrix.ext fun i j => eval_C _

private noncomputable def matrixPairVariablesAt {ι : Type} (K : Type) [Field K] (n : ℕ)
    (e : MatrixPairIndices n → ι) (b : Bool) :
    Matrix (Fin n) (Fin n) (MvPolynomial ι K) := fun i j => X (e (b, i, j))

private theorem eval_matrixPairVariablesAt {K ι : Type} [Field K] {n : ℕ}
    (e : MatrixPairIndices n → ι) (x : ι → K) (b : Bool) :
    (matrixPairVariablesAt K n e b).map (eval x) = pairMatrix (x ∘ e) b :=
  Matrix.ext fun i j => eval_X (e (b, i, j))

theorem matrixPairLocus_isAlgebraic {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (KacMatrixGroup K n)}
    (hG : OMA.S_mo_289073.IsAlgebraicSubgroup K n G) :
    ∃ J : Ideal (MvPolynomial (MatrixPairIndices n) K), matrixPairLocus G = zeroLocus K J := by
  classical
  obtain ⟨P, hP⟩ := hG
  let L := Set.range fun bi : MatrixPairIndices n =>
    (pairVariables K n bi.1 * pairVariables K n (!bi.1) - 1) bi.2.1 bi.2.2
  let J := MvPolynomial.rename (fun i : Fin n × Fin n => (false, i)) '' P ∪ L
  refine ⟨Ideal.span J, ?_⟩
  rw [zeroLocus_span]
  ext a
  change a ∈ matrixPairLocus G ↔ ∀ p ∈ J, eval a p = 0
  have he (bi : MatrixPairIndices n) :
      eval a ((pairVariables K n bi.1 * pairVariables K n (!bi.1) - 1) bi.2.1 bi.2.2) =
        (pairMatrix a bi.1 * pairMatrix a (!bi.1) - 1) bi.2.1 bi.2.2 := by
    change ((pairVariables K n bi.1 * pairVariables K n (!bi.1) - 1).map (eval a))
      bi.2.1 bi.2.2 = _
    rw [Matrix.map_sub, Matrix.map_mul, eval_pairVariables, eval_pairVariables,
      Matrix.map_one _ (map_zero _) (map_one _)]
    exact fun _ _ => map_sub (eval a) _ _
  constructor
  · rintro ⟨g, rfl⟩ p (hp | hp)
    · obtain ⟨r, hr, rfl⟩ := hp
      exact (eval_rename _ _ _).trans ((hP g.1).mp g.2 r hr)
    · obtain ⟨⟨b, i, j⟩, rfl⟩ := hp
      rw [he]
      cases b
      · change (g.1.val * g.1.inv - 1) i j = 0
        rw [g.1.val_inv, sub_self]
        rfl
      · change (g.1.inv * g.1.val - 1) i j = 0
        rw [g.1.inv_val, sub_self]
        rfl
  · intro h
    have hm (b : Bool) : pairMatrix a b * pairMatrix a (!b) = 1 := by
      apply sub_eq_zero.mp
      apply Matrix.ext
      intro i j
      refine (he (b, i, j)).symm.trans ?_
      exact h _ (Or.inr ⟨(b, i, j), rfl⟩)
    let g : KacMatrixGroup K n := ⟨pairMatrix a false, pairMatrix a true, hm false, hm true⟩
    have hg : g ∈ G := (hP g).mpr fun p hp => by
      have hh := h _ (Or.inl ⟨p, hp, rfl⟩)
      rwa [eval_rename] at hh
    refine ⟨⟨g, hg⟩, funext fun ⟨b, i, j⟩ => ?_⟩
    cases b <;> rfl

private theorem matrix_mul_mul_apply_sum {K : Type*} [CommRing K] {n : ℕ}
    (L M R : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (L * M * R) i j = ∑ a : Fin n × Fin n, L i a.1 * R a.2 j * M a.1 a.2 := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem linear_matrixPair_sum {K : Type} [Field K] {n : ℕ} (a : MatrixPairIndices n → K)
    (b : Bool) (L R : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (L * pairMatrix a b * R) i j =
      ∑ v : MatrixPairIndices n, (if v.1 = b then L i v.2.1 * R v.2.2 j else 0) * a v := by
  rw [Fintype.sum_prod_type]
  cases b <;> simp [Fintype.univ_bool, matrix_mul_mul_apply_sum, pairMatrix]

/-- Lang surjectivity for geometric matrix groups with a prime vanishing ideal.
The conjugating element can have arbitrary coordinates in the algebraic closure. -/
theorem lang_surjective_matrix_pair {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n))
    (hG : ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K),
      matrixPairLocus G = zeroLocus K I) [(vanishingIdeal K (matrixPairLocus G)).IsPrime]
    {q : ℕ} (hq : 1 < q) (F : K →+* K) (hF : ∀ a : K, F a = a ^ q)
    (j : KacMatrixGroup K n)
    (hJ : ∀ g ∈ G, j * Matrix.GeneralLinearGroup.map F g * j⁻¹ ∈ G) :
    Function.Surjective fun g : G => (⟨g.1 * (j * Matrix.GeneralLinearGroup.map F g.1 * j⁻¹)⁻¹,
      G.mul_mem g.2 (G.inv_mem (hJ g.1 g.2))⟩ : G) := by
  classical
  let E (g : G) := matrixPairEntries g.1
  have hE : Function.Injective E := by
    intro g h he
    apply Subtype.ext
    apply Units.ext
    exact Matrix.ext fun i j => congrFun he (false, i, j)
  let e : G ≃ matrixPairLocus G := Equiv.ofBijective
    (fun g => ⟨E g, ⟨g, rfl⟩⟩) ⟨fun _ _ h => hE (congrArg Subtype.val h),
      fun ⟨_, g, rfl⟩ => ⟨g, rfl⟩⟩
  let f (g : G) : G := ⟨g.1 * (j * Matrix.GeneralLinearGroup.map F g.1 * j⁻¹)⁻¹,
      G.mul_mem g.2 (G.inv_mem (hJ g.1 g.2))⟩
  let fk := e ∘ f ∘ e.symm
  let J := j.val.map (C : K →+* MvPolynomial (MatrixPairIndices n) K)
  let Jinv := j.inv.map (C : K →+* MvPolynomial (MatrixPairIndices n) K)
  let Q (b : Bool) := (pairVariables K n b).map fun z => z ^ q
  let P (bi : MatrixPairIndices n) :=
    (if bi.1 then J * Q false * Jinv * pairVariables K n true
      else pairVariables K n false * J * Q true * Jinv) bi.2.1 bi.2.2
  let B (bi t : MatrixPairIndices n) :=
    if t.1 = bi.1 then
      if bi.1 then Jinv bi.2.1 t.2.1 * (pairVariables K n false * J) t.2.2 bi.2.2
      else (Jinv * pairVariables K n true) bi.2.1 t.2.1 * J t.2.2 bi.2.2
    else 0
  suffices hh : Function.Surjective fk by
    intro g
    obtain ⟨a, ha⟩ := hh (e g)
    exact ⟨e.symm a, e.injective ha⟩
  refine surjective_of_polynomial_pow_linear _ hG hq fk P ?_ B ?_
  · intro a bi
    obtain ⟨g, rfl⟩ := e.surjective a
    rcases bi with ⟨b, i, l⟩
    have hQ (b : Bool) (h : KacMatrixGroup K n)
        (hh : pairMatrix (E g) b = (h : Matrix (Fin n) (Fin n) K)) :
        (Q b).map (eval (E g)) = (Matrix.GeneralLinearGroup.map F h : Matrix (Fin n) (Fin n) K) := by
      ext i' j'
      change eval (E g) (X (b, i', j') ^ q) = _
      rw [map_pow, eval_X, Matrix.GeneralLinearGroup.map_apply, hF]
      exact congrArg (fun M : Matrix (Fin n) (Fin n) K => (M i' j') ^ q) hh
    have hJ0 : J.map (eval (E g)) = (j : Matrix (Fin n) (Fin n) K) := by
      ext
      apply eval_C
    have hJ1 : Jinv.map (eval (E g)) = j.inv := by
      ext
      apply eval_C
    have hen : (fk (e g)).1 = E (f g) := by
      change (e (f (e.symm (e g)))).1 = _
      rw [e.symm_apply_apply]
      rfl
    rw [hen]
    cases b
    · change _ = ((pairVariables K n false * J * Q true * Jinv).map (eval (E g))) i l
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, eval_pairVariables, hJ0, hJ1,
        hQ true g.1⁻¹ rfl]
      have hf : (f g).1 = g.1 * j * Matrix.GeneralLinearGroup.map F g.1⁻¹ * j⁻¹ := by
        simp only [f, map_inv, mul_inv_rev, inv_inv]; group
      exact congrArg (fun h : KacMatrixGroup K n => h.val i l) hf
    · change _ = ((J * Q false * Jinv * pairVariables K n true).map (eval (E g))) i l
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, eval_pairVariables, hJ0, hJ1,
        hQ false g.1 rfl]
      have hf : (f g).1⁻¹ = j * Matrix.GeneralLinearGroup.map F g.1 * j⁻¹ * g.1⁻¹ := by
        simp only [f, mul_inv_rev, inv_inv]
      exact congrArg (fun h : KacMatrixGroup K n => h.val i l) hf
  · intro a bi
    obtain ⟨g, rfl⟩ := e.surjective a
    rcases bi with ⟨b, i, l⟩
    have hen : (fk (e g)).1 = E (f g) := by
      change (e (f (e.symm (e g)))).1 = _
      rw [e.symm_apply_apply]
      rfl
    rw [hen]
    change E g (b, i, l) ^ q = ∑ t, eval (E (f g)) (B (b, i, l) t) * E g t
    have hJ0 : J.map (eval (E (f g))) = (j : Matrix (Fin n) (Fin n) K) := by
      ext
      apply eval_C
    have hJ1 : Jinv.map (eval (E (f g))) = j.inv := by
      ext
      apply eval_C
    have hfb0 : (j⁻¹ * (f g).1⁻¹) * g.1 * j = Matrix.GeneralLinearGroup.map F g.1 := by
      simp only [f, mul_inv_rev, inv_inv]; group
    have hfb1 : j⁻¹ * g.1⁻¹ * ((f g).1 * j) = Matrix.GeneralLinearGroup.map F g.1⁻¹ := by
      simp only [f, mul_inv_rev, inv_inv, map_inv]; group
    cases b
    · have hL : (Jinv * pairVariables K n true).map (eval (E (f g))) =
          (↑(j⁻¹ * (f g).1⁻¹) : Matrix (Fin n) (Fin n) K) := by
        rw [Matrix.map_mul, hJ1, eval_pairVariables]
        rfl
      have heq : (E g (false, i, l)) ^ q =
          ((↑(j⁻¹ * (f g).1⁻¹) : Matrix (Fin n) (Fin n) K) * pairMatrix (E g) false * j.val) i l := by
        rw [← hF]
        exact (congrArg (fun h : KacMatrixGroup K n => h.val i l) hfb0).symm
      rw [heq, linear_matrixPair_sum (E g) false (j⁻¹ * (f g).1⁻¹).val j.val i l]
      apply Finset.sum_congr rfl
      rintro ⟨b, i', l'⟩ _
      cases b
      · simp only [B, if_pos rfl, Bool.false_eq_true, if_false, map_mul]
        exact congrArg₂ (fun x y : K => x * y * (E g (false, i', l')))
          (congrArg (fun M : Matrix (Fin n) (Fin n) K => M i i') hL.symm)
          (congrArg (fun M : Matrix (Fin n) (Fin n) K => M l' l) hJ0.symm)
      · simp [B]
    · have hR : (pairVariables K n false * J).map (eval (E (f g))) =
          (↑((f g).1 * j) : Matrix (Fin n) (Fin n) K) := by
        rw [Matrix.map_mul, hJ0, eval_pairVariables]
        rfl
      have heq : (E g (true, i, l)) ^ q =
          (j.inv * pairMatrix (E g) true * ((f g).1 * j).val) i l := by
        rw [← hF]
        exact (congrArg (fun h : KacMatrixGroup K n => h.val i l) hfb1).symm
      rw [heq, linear_matrixPair_sum (E g) true j.inv ((f g).1 * j).val i l]
      apply Finset.sum_congr rfl
      rintro ⟨b, i', l'⟩ _
      cases b
      · simp [B]
      · simp only [B, if_pos rfl, if_true, map_mul]
        exact congrArg₂ (fun x y : K => x * y * (E g (true, i', l')))
          (congrArg (fun M : Matrix (Fin n) (Fin n) K => M i i') hJ1.symm)
          (congrArg (fun M : Matrix (Fin n) (Fin n) K => M l' l) hR.symm)

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open TopologicalSpace

private theorem image_mem_irreducibleComponents_homeomorph {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ X) {C : Set X} (hC : C ∈ irreducibleComponents X) :
    e '' C ∈ irreducibleComponents X := by
  apply image_mem_irreducibleComponents_of_isPreirreducible_fiber
    (f := e) e.continuous e.isOpenMap _ e.surjective hC
  intro x
  have he : e ⁻¹' {x} = {e.symm x} := by
    ext z
    exact e.toEquiv.eq_symm_apply.symm
  rw [he]
  exact isPreirreducible_singleton

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Topology/NoetherianSpace/IrreducibleComponents.lean#L94
private theorem eq_irreducibleComponents_of_mem {G : Type*} [Group G] [TopologicalSpace G]
    [NoetherianSpace G] [SeparatelyContinuousMul G]
    {C D : Set G} (hC : C ∈ irreducibleComponents G) (hD : D ∈ irreducibleComponents G)
    {x : G} (hxC : x ∈ C) (hxD : x ∈ D) : C = D := by
  obtain ⟨U, hU, ⟨y, hy⟩, hUC⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C hC
  let e := Homeomorph.mulLeft (y * x⁻¹)
  have he : e x = y := by change (y * x⁻¹) * x = y; simp
  have haux {E : Set G} (hE : E ∈ irreducibleComponents G) (hxE : x ∈ E) : e '' E = C := by
    have him := image_mem_irreducibleComponents_homeomorph e hE
    have hn : (e '' E ∩ U).Nonempty := ⟨y, ⟨x, hxE, he⟩, hy⟩
    have hsub : e '' E ⊆ closure (e '' E ∩ U) :=
      (isPreirreducible_iff_subset_closure_inter_open _).mp him.1.2 U hU hn
    have hsub' : e '' E ⊆ C := hsub.trans
      (closure_minimal (fun _ hz => hUC hz.2) (isClosed_of_mem_irreducibleComponents _ hC))
    exact hsub'.antisymm (him.2 hC.1 hsub')
  exact Set.image_injective.mpr e.injective ((haux hC hxC).trans (haux hD hxD).symm)

/-- In a Noetherian group with separately continuous multiplication, the
identity component is a closed irreducible normal subgroup of finite index. -/
theorem exists_identityComponent_normal {G : Type*} [Group G] [TopologicalSpace G]
    [NoetherianSpace G] [SeparatelyContinuousMul G] :
    ∃ (N : Subgroup G), ∃ (_ : N.Normal), Finite (G ⧸ N) ∧ IsClosed (N : Set G) ∧
      IsIrreducible (N : Set G) ∧ (N : Set G) = connectedComponent (1 : G) := by
  classical
  let C := irreducibleComponent (1 : G)
  have hC : C ∈ irreducibleComponents G := irreducibleComponent_mem_irreducibleComponents 1
  have h1 : (1 : G) ∈ C := mem_irreducibleComponent
  have htranslate {g : G} (hg : g ∈ C) : (Homeomorph.mulLeft g) '' C = C :=
    eq_irreducibleComponents_of_mem (image_mem_irreducibleComponents_homeomorph _ hC) hC
      (show g ∈ (Homeomorph.mulLeft g) '' C from ⟨1, h1, mul_one g⟩) hg
  let N : Subgroup G :=
    { carrier := C
      one_mem' := h1
      mul_mem' := fun {g h} hg hh => htranslate hg ▸ ⟨h, hh, rfl⟩
      inv_mem' := by
        intro g hg
        have h : (1 : G) ∈ (Homeomorph.mulLeft g) '' C := (htranslate hg).symm ▸ h1
        obtain ⟨z, hz, he⟩ := h
        have hh : z = g⁻¹ := by
          change g * z = 1 at he
          calc
            z = g⁻¹ * (g * z) := by group
            _ = g⁻¹ := by rw [he, mul_one]
        exact hh ▸ hz }
  have hn : N.Normal := ⟨fun z hz g => by
    let e := (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
    have hci : e '' C = C := eq_irreducibleComponents_of_mem
      (image_mem_irreducibleComponents_homeomorph _ hC) hC
      (show (1 : G) ∈ e '' C from ⟨1, h1, by change g * 1 * g⁻¹ = 1; simp⟩) h1
    change g * z * g⁻¹ ∈ C
    rw [← hci]
    exact ⟨z, hz, rfl⟩⟩
  let repr (D : irreducibleComponents G) := (D.property.1.nonempty).choose
  have hrepr (D : irreducibleComponents G) : repr D ∈ D.1 :=
    (D.property.1.nonempty).choose_spec
  let : Finite (irreducibleComponents G) := NoetherianSpace.finite_irreducibleComponents
  have hfin : Finite (G ⧸ N) := Finite.of_surjective
    (fun D : irreducibleComponents G => QuotientGroup.mk (repr D)) (by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      let D : irreducibleComponents G :=
        ⟨irreducibleComponent g, irreducibleComponent_mem_irreducibleComponents g⟩
      let e := Homeomorph.mulLeft (repr D)⁻¹
      have hci : e '' D.1 = C := eq_irreducibleComponents_of_mem
        (image_mem_irreducibleComponents_homeomorph _ D.property) hC
        (show (1 : G) ∈ e '' D.1 from ⟨repr D, hrepr D, inv_mul_cancel _⟩) h1
      refine ⟨D, QuotientGroup.eq.mpr ?_⟩
      change ((repr D)⁻¹ * g) ∈ C
      rw [← hci]
      exact ⟨g, mem_irreducibleComponent, rfl⟩)
  have hclosed := isClosed_of_mem_irreducibleComponents _ hC
  have hcompl : Cᶜ = ⋃₀ (irreducibleComponents G \ {C}) := by
    ext x
    constructor
    · intro hx
      refine ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents x, ?_⟩,
        mem_irreducibleComponent⟩
      intro he
      exact hx (he ▸ mem_irreducibleComponent)
    · rintro ⟨D, ⟨hD, hne⟩, hxD⟩ hx
      exact hne (eq_irreducibleComponents_of_mem hD hC hxD hx)
  have hclopen : IsClopen C := ⟨hclosed, by
    apply isClosed_compl_iff.mp
    rw [hcompl, Set.sUnion_eq_biUnion]
    exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      fun D hD => isClosed_of_mem_irreducibleComponents D hD.1⟩
  refine ⟨N, hn, hfin, hclosed, hC.1, ?_⟩
  exact (hC.1.isConnected.subset_connectedComponent h1).antisymm (hclopen.connectedComponent_subset h1)

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial

private noncomputable def affineEvalPoint {K ι : Type} [Field K] (x : ι → K) :
    PrimeSpectrum (MvPolynomial ι K) :=
  ⟨RingHom.ker (eval x), RingHom.ker_isPrime _⟩

/-- The Zariski topology on a matrix subgroup, using the entries of a matrix
and its inverse as coordinates. -/
noncomputable abbrev matrixZariski {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) : TopologicalSpace G :=
  TopologicalSpace.induced (fun g : G => affineEvalPoint (matrixPairEntries g.1)) inferInstance

private theorem matrixZariski_noetherian {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) :
    @TopologicalSpace.NoetherianSpace G (matrixZariski G) := by
  let : TopologicalSpace G := matrixZariski G
  exact (show Topology.IsInducing (fun g : G => affineEvalPoint (matrixPairEntries g.1)) from
    ⟨rfl⟩).noetherianSpace

private theorem eval_bind₁_matrix {K ι : Type} [Field K] (a b : ι → K)
    (P : ι → MvPolynomial ι K) (hP : ∀ i, b i = eval a (P i)) (p : MvPolynomial ι K) :
    eval a (bind₁ P p) = eval b p := by
  have he : (aeval a).comp (bind₁ P) = aeval b := by
    ext i
    simp only [AlgHom.comp_apply, bind₁_X_right, aeval_X]
    exact (hP i).symm
  exact DFunLike.congr_fun he p

theorem continuous_matrixZariski_of_polynomials {K : Type} [Field K] {n : ℕ}
    {G H : Subgroup (KacMatrixGroup K n)} (f : G → H)
    (P : MatrixPairIndices n → MvPolynomial (MatrixPairIndices n) K)
    (hP : ∀ (g : G) i, matrixPairEntries (f g).1 i = eval (matrixPairEntries g.1) (P i)) :
    @Continuous G H (matrixZariski G) (matrixZariski H) f := by
  let a := fun g : G => affineEvalPoint (matrixPairEntries g.1)
  let b := fun h : H => affineEvalPoint (matrixPairEntries h.1)
  have he : b ∘ f = PrimeSpectrum.comap (bind₁ P).toRingHom ∘ a := by
    funext g
    apply PrimeSpectrum.ext
    ext p
    change eval (matrixPairEntries (f g).1) p = 0 ↔
      eval (matrixPairEntries g.1) (bind₁ P p) = 0
    rw [eval_bind₁_matrix _ _ P (hP g)]
  change @Continuous G H (TopologicalSpace.induced a _) (TopologicalSpace.induced b _) f
  rw [continuous_induced_rng, he]
  let : TopologicalSpace G := TopologicalSpace.induced a inferInstance
  have ha : Continuous a := continuous_induced_dom
  exact (PrimeSpectrum.continuous_comap _).comp ha

theorem matrixZariski_separatelyContinuousMul {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) :
    @SeparatelyContinuousMul G (matrixZariski G) _ := by
  let : TopologicalSpace G := matrixZariski G
  classical
  let constant (g : KacMatrixGroup K n) :=
    g.val.map (C : K →+* MvPolynomial (MatrixPairIndices n) K)
  have hconstant (g h : KacMatrixGroup K n) :
      (constant g).map (eval (matrixPairEntries h)) = g.val := by
    ext i j
    apply eval_C
  constructor
  · intro g
    refine continuous_matrixZariski_of_polynomials (fun h => g * h) (fun bi =>
      (if bi.1 then pairVariables K n true * constant g.1⁻¹
        else constant g.1 * pairVariables K n false) bi.2.1 bi.2.2) ?_
    rintro h ⟨b, i, j⟩
    cases b
    · change _ = ((constant g.1 * pairVariables K n false).map
        (eval (matrixPairEntries h.1))) i j
      rw [Matrix.map_mul, hconstant, eval_pairVariables]
      rfl
    · change _ = ((pairVariables K n true * constant g.1⁻¹).map
        (eval (matrixPairEntries h.1))) i j
      rw [Matrix.map_mul, hconstant, eval_pairVariables]
      rfl
  · intro g
    refine continuous_matrixZariski_of_polynomials (fun h => h * g) (fun bi =>
      (if bi.1 then constant g.1⁻¹ * pairVariables K n true
        else pairVariables K n false * constant g.1) bi.2.1 bi.2.2) ?_
    rintro h ⟨b, i, j⟩
    cases b
    · change _ = ((pairVariables K n false * constant g.1).map
        (eval (matrixPairEntries h.1))) i j
      rw [Matrix.map_mul, hconstant, eval_pairVariables]
      rfl
    · change _ = ((constant g.1⁻¹ * pairVariables K n true).map
        (eval (matrixPairEntries h.1))) i j
      rw [Matrix.map_mul, hconstant, eval_pairVariables]
      rfl

theorem matrixZariski_isClosed_iff {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (KacMatrixGroup K n)} {S : Set G} :
    @IsClosed G (matrixZariski G) S ↔
      ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K),
        S = {g | matrixPairEntries g.1 ∈ zeroLocus K I} := by
  let : TopologicalSpace G := matrixZariski G
  change @IsClosed G (TopologicalSpace.induced _ _) S ↔ _
  rw [isClosed_induced_iff]
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hZ
    exact ⟨I, rfl⟩
  · rintro ⟨I, rfl⟩
    exact ⟨PrimeSpectrum.zeroLocus (I : Set _), PrimeSpectrum.isClosed_zeroLocus _, rfl⟩

theorem matrixZariski_irreducible_iff {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (KacMatrixGroup K n)} {S : Set G} :
    @IsIrreducible G (matrixZariski G) S ↔
      (vanishingIdeal K ((fun g : G => matrixPairEntries g.1) '' S)).IsPrime := by
  let : TopologicalSpace G := matrixZariski G
  let I := vanishingIdeal K ((fun g : G => matrixPairEntries g.1) '' S)
  change IsIrreducible S ↔ I.IsPrime
  constructor
  · rintro ⟨hne, hirr⟩
    have hne' : I ≠ ⊤ := by
      obtain ⟨g, hg⟩ := hne
      intro he
      have hh : (1 : MvPolynomial (MatrixPairIndices n) K) ∈ I := he ▸ Submodule.mem_top
      exact one_ne_zero ((aeval (matrixPairEntries g.1)).map_one.symm.trans
        (hh _ ⟨g, hg, rfl⟩))
    refine ⟨hne', fun {p q} hpq => ?_⟩
    let A (p : MvPolynomial (MatrixPairIndices n) K) :=
      {g : G | aeval (matrixPairEntries g.1) p = 0}
    have hA (p : MvPolynomial (MatrixPairIndices n) K) : IsClosed (A p) :=
      matrixZariski_isClosed_iff.mpr ⟨Ideal.span {p}, by
        ext g
        simp [A, zeroLocus_span]⟩
    have hcover : S ⊆ A p ∪ A q := by
      intro g hg
      exact mul_eq_zero.mp (by simpa only [map_mul] using hpq _ ⟨g, hg, rfl⟩)
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hirr _ _ (hA p) (hA q) hcover with h | h
    · exact Or.inl (by rintro _ ⟨g, hg, rfl⟩; exact h hg)
    · exact Or.inr (by rintro _ ⟨g, hg, rfl⟩; exact h hg)
  · intro hI
    refine ⟨?_, isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
    · by_contra hn
      dsimp only [I] at hI
      rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.image_empty, vanishingIdeal_empty] at hI
      exact hI.ne_top rfl
    · rintro A B hA hB hcover
      by_contra! h
      obtain ⟨g, hg, hgn⟩ := Set.not_subset.mp h.1
      obtain ⟨h', hh, hhn⟩ := Set.not_subset.mp h.2
      obtain ⟨JA, rfl⟩ := matrixZariski_isClosed_iff.mp hA
      obtain ⟨JB, rfl⟩ := matrixZariski_isClosed_iff.mp hB
      obtain ⟨p, hp, hn⟩ : ∃ p ∈ JA, aeval (matrixPairEntries g.1) p ≠ 0 := by
        simpa only [Set.mem_ofPred_eq, mem_zeroLocus_iff, not_forall, exists_prop] using hgn
      obtain ⟨q, hq, hn'⟩ : ∃ q ∈ JB, aeval (matrixPairEntries h'.1) q ≠ 0 := by
        simpa only [Set.mem_ofPred_eq, mem_zeroLocus_iff, not_forall, exists_prop] using hhn
      have hpq : p * q ∈ I := by
        rintro _ ⟨z, hz, rfl⟩
        rcases hcover hz with hzA | hzB
        · rw [map_mul, show aeval (matrixPairEntries z.1) p = 0 from hzA p hp, zero_mul]
        · rw [map_mul, show aeval (matrixPairEntries z.1) q = 0 from hzB q hq, mul_zero]
      exact (hI.mem_or_mem hpq).elim (fun h => hn (h _ ⟨g, hg, rfl⟩))
        (fun h => hn' (h _ ⟨h', hh, rfl⟩))

set_option maxHeartbeats 600000 in
/-- The geometric identity component in matrix-pair coordinates. Its
coordinate ideal is prime, and the geometric component quotient is finite. -/
theorem exists_identityComponent_matrixPair {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n))
    (hG : ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K),
      matrixPairLocus G = zeroLocus K I) :
    ∃ (N : Subgroup G) (_ : N.Normal), Finite (G ⧸ N) ∧
      (N : Set G) = @connectedComponent G (matrixZariski G) 1 ∧
      (vanishingIdeal K (matrixPairLocus (N.map G.subtype))).IsPrime ∧
      ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K),
        matrixPairLocus (N.map G.subtype) = zeroLocus K I := by
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace.NoetherianSpace G := matrixZariski_noetherian G
  let : SeparatelyContinuousMul G := matrixZariski_separatelyContinuousMul G
  obtain ⟨N, hN, hf, hc, hi, he⟩ := exists_identityComponent_normal (G := G)
  have heq : matrixPairLocus (N.map G.subtype) =
      (fun g : G => matrixPairEntries g.1) '' (N : Set G) := by
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨g, hg, hgb⟩ := b.property
      exact ⟨g, hg, congrArg matrixPairEntries hgb⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g.1, ⟨g, hg, rfl⟩⟩, rfl⟩
  refine ⟨N, hN, hf, he, by rw [heq]; exact matrixZariski_irreducible_iff.mp hi, ?_⟩
  obtain ⟨I, hI⟩ := hG
  obtain ⟨J, hJ⟩ := matrixZariski_isClosed_iff.mp hc
  have hsup : zeroLocus K (I ⊔ J) = zeroLocus K I ∩ zeroLocus K J := by
    ext a
    simp only [mem_zeroLocus_iff, Set.mem_inter_iff]
    constructor
    · have hIle : I ≤ I ⊔ J := le_sup_left
      have hJle : J ≤ I ⊔ J := le_sup_right
      exact fun h => ⟨fun p hp => h p (hIle hp), fun p hp => h p (hJle hp)⟩
    · intro h p hp
      obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.mp hp
      rw [map_add, h.1 i hi, h.2 j hj, add_zero]
  refine ⟨I ⊔ J, ?_⟩
  rw [heq, hsup, ← hI]
  ext a
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨⟨g, rfl⟩, ?_⟩
    rw [hJ] at hg
    exact hg
  · rintro ⟨⟨g, rfl⟩, hg⟩
    refine ⟨g, ?_, rfl⟩
    rw [hJ]
    exact hg

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial

/-- A polynomial curve in a matrix group has polynomial inverse entries
over an algebraically closed field. Its determinant is constant because
it has no roots. -/
private theorem polynomial_curve_inverse_entries {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Polynomial K)) (g : K → KacMatrixGroup K n)
    (hg : ∀ t, (g t).val = A.map (Polynomial.eval t)) :
    ∃ B : Matrix (Fin n) (Fin n) (Polynomial K), ∀ t, (g t).inv = B.map (Polynomial.eval t) := by
  classical
  have he (t : K) : A.det.eval t = (g t).val.det := by
    change Polynomial.evalRingHom t A.det = _
    rw [RingHom.map_det, hg]
    rfl
  have hne (t : K) : A.det.eval t ≠ 0 := by
    rw [he]
    exact (Matrix.isUnit_iff_isUnit_det _ |>.mp (g t).isUnit).ne_zero
  have hdeg : A.det.degree = 0 := by
    by_contra hn
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root A.det hn
    exact hne t ht
  have hconst : A.det = Polynomial.C (A.det.eval 0) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact Polynomial.eq_C_of_degree_le_zero hdeg.le
  let U := (Matrix.isUnit_iff_isUnit_det A |>.mpr
    (hconst.symm ▸ (isUnit_iff_ne_zero.mpr (hne 0)).map Polynomial.C)).unit
  have hU : U.val = A := IsUnit.unit_spec _
  refine ⟨U.inv, fun t => ?_⟩
  have hm : Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom t) U = g t := by
    apply Units.ext
    change U.val.map (Polynomial.eval t) = _
    rw [hU, hg]
  exact congrArg (fun h : KacMatrixGroup K n => h.inv) hm.symm

/-- In sufficiently large characteristic, a unipotent element belongs to the
geometric identity component of a bounded-degree matrix group. -/
theorem unipotent_mem_matrixIdentityComponent {K : Type} [Field K] [IsAlgClosed K]
    {p n D : ℕ} [CharP K p] (hp : p = 0 ∨ (D + 1) * n < p)
    {G : Subgroup (KacMatrixGroup K n)} (hG : HasEquationsOfDegree G D)
    (g : G) (hg : IsNilpotent (g.1.val - 1)) :
    g ∈ @connectedComponent G (matrixZariski G) 1 := by
  let : TopologicalSpace G := matrixZariski G
  obtain ⟨P, hdeg, hP⟩ := hG
  obtain ⟨A, γ, h0, h1, hγ⟩ :=
    exists_polynomial_path_of_unipotent hp (P : Set _) hP hdeg g.2 hg
  obtain ⟨B, hB⟩ := polynomial_curve_inverse_entries A (fun t => (γ t).1) hγ
  let C : Set G := Set.range γ
  let path (v : MatrixPairIndices n) : Polynomial K :=
    if v.1 then B v.2.1 v.2.2 else A v.2.1 v.2.2
  have hpath (t : K) : matrixPairEntries (γ t).1 = fun i => (path i).eval t := by
    funext ⟨b, i, j⟩
    cases b
    · exact congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) (hγ t)
    · exact congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) (hB t)
  have heq : (fun g : G => matrixPairEntries g.1) '' C = Set.range (fun t : K =>
      fun i => (path i).eval t) := by
    rw [← Set.range_comp']
    exact congrArg Set.range (funext hpath)
  have hi : IsIrreducible C := matrixZariski_irreducible_iff.mpr (by
    rw [heq]
    exact isPrime_vanishingIdeal_polynomial_curve path)
  apply hi.isConnected.subset_connectedComponent (show (1 : G) ∈ C from ⟨0, h0⟩)
  exact ⟨1, Subtype.ext h1⟩

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

/-- Coordinate Frobenius is Zariski continuous on a Frobenius-stable matrix group. -/
theorem continuous_matrixZariski_frobenius {K : Type} [Field K] {n q : ℕ}
    (F : K →+* K) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n))
    (hG : ∀ g ∈ G, Matrix.GeneralLinearGroup.map F g ∈ G) :
    @Continuous G G (matrixZariski G) (matrixZariski G)
      (fun g => ⟨Matrix.GeneralLinearGroup.map F g.1, hG g.1 g.2⟩) := by
  refine continuous_matrixZariski_of_polynomials _ (fun i => MvPolynomial.X i ^ q) ?_
  rintro g ⟨b, i, j⟩
  rw [map_pow, MvPolynomial.eval_X]
  cases b
  · exact hF _
  · change ((Matrix.GeneralLinearGroup.map F g.1)⁻¹).val i j = _
    rw [← map_inv]
    exact hF _

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial
open scoped BigOperators

/-- The diagonal characters separate the elements of a simultaneously diagonal
subgroup. Its normalizer permutes these characters, so the centralizer has
finite index in the normalizer. -/
theorem finite_normalizer_quotient_centralizer_of_diagonal {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (KacMatrixGroup K n)} (T : Subgroup G)
    (P : KacMatrixGroup K n)
    (hT : ∀ t : T, ∀ i j : Fin n, i ≠ j → (P⁻¹ * t.1.1 * P).val i j = 0) :
    Finite (Subgroup.normalizer (T : Set G) ⧸
      (Subgroup.centralizer (T : Set G)).subgroupOf (Subgroup.normalizer (T : Set G))) := by
  classical
  let c := (MulAut.conj P⁻¹).toMonoidHom
  let χ (i : Fin n) (t : T) : K := (c t.1.1).val i i
  have hd (t : T) : (c t.1.1).val = Matrix.diagonal (fun i => χ i t) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [χ]
    · simpa [c, MulAut.conj_apply, Matrix.diagonal_apply_ne _ hij] using hT t i j hij
  let ρ := T.normalizerMonoidHom
  have hχ (a : Subgroup.normalizer (T : Set G)) (i : Fin n) : χ i ∘ ρ a ∈ Set.range χ := by
    let B := c a.1.1
    have hex : ∃ j : Fin n, B.val i j ≠ 0 := by
      by_contra! h
      have hh := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i i) B.mul_inv
      simp [Matrix.mul_apply, h] at hh
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, funext fun t => ?_⟩
    have he : c ((ρ a t : T).1.1) * B = B * c t.1.1 := by
      rw [← map_mul, ← map_mul]
      change (MulAut.conj P⁻¹) (a.1.1 * t.1.1 * a.1.1⁻¹ * a.1.1) =
        (MulAut.conj P⁻¹) (a.1.1 * t.1.1)
      simp [mul_assoc]
    have hentry := congrArg (fun U : KacMatrixGroup K n => U.val i j) he
    change ((c (ρ a t).1.1).val * B.val) i j = (B.val * (c t.1.1).val) i j at hentry
    rw [hd, hd, Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
    exact (mul_right_cancel₀ hj (hentry.trans (mul_comm _ _))).symm
  let f (φ : ρ.range) (i : Fin n) : Set.range χ :=
    ⟨χ i ∘ φ.1, by
      obtain ⟨a, ha⟩ := φ.2
      simpa only [ha] using hχ a i⟩
  have hf : Function.Injective f := by
    intro φ ψ he
    apply Subtype.ext
    apply MulEquiv.ext
    intro t
    apply Subtype.ext
    apply Subtype.ext
    apply (MulAut.conj P⁻¹).injective
    change c ((φ.1 t).1.1) = c ((ψ.1 t).1.1)
    apply Units.ext
    rw [hd, hd]
    congr 1
    funext i
    exact congrFun (congrArg Subtype.val (congrFun he i)) t
  let : Finite ρ.range := Finite.of_injective f hf
  have hker := T.normalizerMonoidHom_ker
  rw [← hker]
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρ).toEquiv.symm

private noncomputable def matrixCommutatorEquation {K : Type} [Field K] {n : ℕ}
    (a : Matrix (Fin n) (Fin n) K) (i j : Fin n) : MvPolynomial (Fin n × Fin n) K :=
  ∑ l, (X (i, l) * C (a l j) - C (a i l) * X (l, j))

private theorem totalDegree_matrixCommutatorEquation {K : Type} [Field K] {n : ℕ}
    (a : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (matrixCommutatorEquation a i j).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro l _
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
  · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])

private theorem eval_matrixCommutatorEquation {K : Type} [Field K] {n : ℕ}
    (a b : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    eval (fun p => b p.1 p.2) (matrixCommutatorEquation a i j) =
      (b * a) i j - (a * b) i j := by
  simp [matrixCommutatorEquation, Matrix.mul_apply, Finset.sum_sub_distrib]

/-- Intersecting with the centralizer of any set of matrices adds only linear
equations. A finite subfamily of the equations still suffices. -/
theorem hasEquationsOfDegree_inf_centralizer {K : Type} [Field K] {n D : ℕ}
    {G : Subgroup (KacMatrixGroup K n)} (hG : HasEquationsOfDegree G D)
    (hD : 1 ≤ D) (A : Set (KacMatrixGroup K n)) :
    HasEquationsOfDegree (G ⊓ Subgroup.centralizer A) D := by
  classical
  obtain ⟨S, hS, hG⟩ := hG
  let E := (S : Set _) ∪ Set.range
    (fun p : A × Fin n × Fin n => matrixCommutatorEquation p.1.1.val p.2.1 p.2.2)
  have heq (g : KacMatrixGroup K n) : g ∈ G ⊓ Subgroup.centralizer A ↔
      ∀ f ∈ E, eval (fun p => g.val p.1 p.2) f = 0 := by
    change (g ∈ G ∧ g ∈ Subgroup.centralizer A) ↔ _
    rw [hG, Subgroup.mem_centralizer_iff]
    constructor
    · rintro ⟨hg, hc⟩ f (hf | ⟨⟨a, i, j⟩, rfl⟩)
      · exact hg f hf
      · rw [eval_matrixCommutatorEquation, sub_eq_zero]
        exact congrArg (fun u : KacMatrixGroup K n => u.val i j) (hc a.1 a.2).symm
    · intro hg
      refine ⟨fun f hf => hg f (Or.inl hf), fun a ha => ?_⟩
      apply Units.ext
      ext i j
      symm
      simpa [eval_matrixCommutatorEquation, sub_eq_zero] using
        hg _ (Or.inr ⟨⟨⟨a, ha⟩, i, j⟩, rfl⟩)
  obtain ⟨F, hFE, hF⟩ := (Submodule.fg_span_iff_fg_span_finset_subset E).mp
    (Ideal.span E).fg_of_isNoetherianRing
  refine ⟨F, ?_, fun g => ?_⟩
  · intro f hf
    rcases hFE hf with hf | ⟨⟨a, i, j⟩, rfl⟩
    · exact hS f hf
    · exact (totalDegree_matrixCommutatorEquation a.1.val i j).trans hD
  · let ev := eval (fun p : Fin n × Fin n => g.val p.1 p.2)
    rw [heq]
    change E ⊆ (↑(RingHom.ker ev) : Set (MvPolynomial (Fin n × Fin n) K)) ↔
      (F : Set _) ⊆ (↑(RingHom.ker ev) : Set (MvPolynomial (Fin n × Fin n) K))
    rw [← Ideal.span_le, ← Ideal.span_le]
    exact iff_of_eq (congrArg (fun I : Ideal _ => I ≤ (RingHom.ker ev : Ideal _)) hF)

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

private noncomputable def matrixIdentityComponentSubgroup {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) : Subgroup G := by
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace.NoetherianSpace G := matrixZariski_noetherian G
  let : SeparatelyContinuousMul G := matrixZariski_separatelyContinuousMul G
  exact Classical.choose (exists_identityComponent_normal (G := G))

/-- The identity component as a subgroup of the ambient general linear group. -/
noncomputable def matrixIdentityComponent {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) :
    Subgroup (KacMatrixGroup K n) :=
  (matrixIdentityComponentSubgroup G).map G.subtype

private theorem coe_matrixIdentityComponentSubgroup {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) :
    (matrixIdentityComponentSubgroup G : Set G) = @connectedComponent G (matrixZariski G) 1 := by
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace.NoetherianSpace G := matrixZariski_noetherian G
  let : SeparatelyContinuousMul G := matrixZariski_separatelyContinuousMul G
  obtain ⟨_, _, _, _, hN⟩ := Classical.choose_spec (exists_identityComponent_normal (G := G))
  exact hN

theorem mem_matrixIdentityComponent_iff {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (KacMatrixGroup K n)}
    {g : KacMatrixGroup K n} :
    g ∈ matrixIdentityComponent G ↔
      ∃ x : G, x ∈ @connectedComponent G (matrixZariski G) 1 ∧ x.1 = g := by
  change (∃ x : G, x ∈ (matrixIdentityComponentSubgroup G : Set G) ∧ x.1 = g) ↔ _
  rw [coe_matrixIdentityComponentSubgroup]

theorem matrixIdentityComponent_le {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) : matrixIdentityComponent G ≤ G := by
  intro g hg
  obtain ⟨x, _, rfl⟩ := mem_matrixIdentityComponent_iff.mp hg
  exact x.2

theorem matrixZariski_isInducing_inclusion {K : Type} [Field K] {n : ℕ}
    {G H : Subgroup (KacMatrixGroup K n)} (h : G ≤ H) :
    @Topology.IsInducing G H (matrixZariski G) (matrixZariski H) (Subgroup.inclusion h) := by
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace H := matrixZariski H
  refine ⟨?_⟩
  change TopologicalSpace.induced (fun g : G => affineEvalPoint (matrixPairEntries g.1)) _ =
    TopologicalSpace.induced (Subgroup.inclusion h) (matrixZariski H)
  unfold matrixZariski
  exact (induced_compose (f := Subgroup.inclusion h)
    (g := fun g : H => affineEvalPoint (matrixPairEntries g.1))).symm

theorem matrixIdentityComponent_mono {K : Type} [Field K] {n : ℕ}
    {G H : Subgroup (KacMatrixGroup K n)} (h : G ≤ H) :
    matrixIdentityComponent G ≤ matrixIdentityComponent H := by
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace H := matrixZariski H
  intro g hg
  obtain ⟨x, hx, rfl⟩ := mem_matrixIdentityComponent_iff.mp hg
  refine mem_matrixIdentityComponent_iff.mpr ⟨Subgroup.inclusion h x, ?_, rfl⟩
  simpa only [map_one] using (matrixZariski_isInducing_inclusion h).continuous.mapsTo_connectedComponent 1 hx

theorem matrixIdentityComponent_eq_of_le_of_component_le {K : Type} [Field K] {n : ℕ}
    {G H : Subgroup (KacMatrixGroup K n)}
    (hGH : G ≤ H) (hHG : matrixIdentityComponent H ≤ G) :
    matrixIdentityComponent G = matrixIdentityComponent H := by
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace H := matrixZariski H
  refine le_antisymm (matrixIdentityComponent_mono hGH) ?_
  intro g hg
  obtain ⟨x, hx, rfl⟩ := mem_matrixIdentityComponent_iff.mp hg
  let f := Subgroup.inclusion hGH
  let C := connectedComponent (1 : H)
  have himage : f '' (f ⁻¹' C) = C := by
    apply Set.image_preimage_eq_of_subset
    intro y hy
    have hyG : y.1 ∈ G := hHG (mem_matrixIdentityComponent_iff.mpr ⟨y, hy, rfl⟩)
    exact ⟨⟨y.1, hyG⟩, Subtype.ext rfl⟩
  have hpre : IsPreconnected (f ⁻¹' C) :=
    (matrixZariski_isInducing_inclusion hGH).isPreconnected_image.mp
      (himage.symm ▸ isPreconnected_connectedComponent)
  have h1 : (1 : G) ∈ f ⁻¹' C := by
    change f 1 ∈ connectedComponent (1 : H)
    rw [map_one]
    exact mem_connectedComponent
  let y : G := ⟨x.1, hHG (mem_matrixIdentityComponent_iff.mpr ⟨x, hx, rfl⟩)⟩
  exact mem_matrixIdentityComponent_iff.mpr
    ⟨y, hpre.subset_connectedComponent h1 (show f y ∈ C from hx), rfl⟩

/-- In a connected centralizer calculation one can impose all subgroup
conditions before taking the identity component. -/
theorem matrixIdentityComponent_inf_eq {K : Type} [Field K] {n : ℕ}
    (G H : Subgroup (KacMatrixGroup K n)) :
    matrixIdentityComponent (matrixIdentityComponent G ⊓ H) =
      matrixIdentityComponent (G ⊓ H) := by
  apply matrixIdentityComponent_eq_of_le_of_component_le
  · exact inf_le_inf_right _ (matrixIdentityComponent_le G)
  · exact le_inf (matrixIdentityComponent_mono inf_le_left)
      ((matrixIdentityComponent_le _).trans inf_le_right)

/-- The unipotents of a bounded-degree matrix group all belong to its
identity component. -/
theorem mem_matrixIdentityComponent_of_unipotent {K : Type} [Field K] [IsAlgClosed K]
    {p n D : ℕ} [CharP K p] (hp : p = 0 ∨ (D + 1) * n < p)
    {G : Subgroup (KacMatrixGroup K n)} (hG : HasEquationsOfDegree G D)
    {g : KacMatrixGroup K n} (hg : g ∈ G)
    (hu : IsNilpotent (g.val - 1)) : g ∈ matrixIdentityComponent G :=
  mem_matrixIdentityComponent_iff.mpr
    ⟨⟨g, hg⟩, unipotent_mem_matrixIdentityComponent hp hG ⟨g, hg⟩ hu, rfl⟩

/-- If two algebraic subgroups differ only by taking the identity component
of the larger one before intersecting, their connected intersections have
the same unipotents in sufficiently large characteristic. -/
theorem unipotent_mem_matrixIdentityComponent_inf_centralizer {K : Type}
    [Field K] [IsAlgClosed K] {p n D : ℕ} [CharP K p]
    (hp : p = 0 ∨ (D + 1) * n < p)
    {G : Subgroup (KacMatrixGroup K n)} (hG : HasEquationsOfDegree G D)
    (hD : 1 ≤ D) (A : Set (KacMatrixGroup K n))
    {g : KacMatrixGroup K n} (hg : g ∈ matrixIdentityComponent G ⊓ Subgroup.centralizer A)
    (hu : IsNilpotent (g.val - 1)) :
    g ∈ matrixIdentityComponent (matrixIdentityComponent G ⊓ Subgroup.centralizer A) := by
  rw [matrixIdentityComponent_inf_eq]
  exact mem_matrixIdentityComponent_of_unipotent hp (hasEquationsOfDegree_inf_centralizer hG hD A)
    ⟨matrixIdentityComponent_le G hg.1, hg.2⟩ hu

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open scoped BigOperators

/-- A projection onto the common fixed space that kills all images of
the operators (a-1). The two universal properties use test matrices
with fixed columns and rows, respectively. -/
def IsFixedSpaceProjection {R : Type*} [Ring R] (A : Set R) (e : R) : Prop :=
  (∀ a ∈ A, a * e = e ∧ e * a = e) ∧
  (∀ b : R, (∀ a ∈ A, a * b = b) → e * b = b) ∧
  (∀ b : R, (∀ a ∈ A, b * a = b) → b * e = b)

theorem IsFixedSpaceProjection.unique {R : Type*} [Ring R] {A : Set R} {e f : R}
    (he : IsFixedSpaceProjection A e) (hf : IsFixedSpaceProjection A f) : e = f :=
  (hf.2.2 _ (fun a ha => (he.1 a ha).2)).symm.trans (he.2.1 _ (fun a ha => (hf.1 a ha).1))

theorem IsFixedSpaceProjection.map {R S : Type*} [Ring R] [Ring S] {A : Set R} {e : R}
    (he : IsFixedSpaceProjection A e) (φ : R ≃+* S) : IsFixedSpaceProjection (φ '' A) (φ e) := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨by rw [← map_mul, (he.1 a ha).1], by rw [← map_mul, (he.1 a ha).2]⟩
  · constructor
    · intro b hb
      obtain ⟨c, rfl⟩ := φ.surjective b
      rw [← map_mul, he.2.1 c]
      intro a ha
      apply φ.injective
      simpa only [map_mul] using hb (φ a) ⟨a, ha, rfl⟩
    · intro b hb
      obtain ⟨c, rfl⟩ := φ.surjective b
      rw [← map_mul, he.2.2 c]
      intro a ha
      apply φ.injective
      simpa only [map_mul] using hb (φ a) ⟨a, ha, rfl⟩

private theorem exists_fixedSpaceProjection_diagonal {K : Type*} [Field K] {n : ℕ}
    (A : Set (Matrix (Fin n) (Fin n) K))
    (hA : ∀ a ∈ A, ∀ i j : Fin n, i ≠ j → a i j = 0) : ∃ e, IsFixedSpaceProjection A e := by
  classical
  let d (i : Fin n) : K := if ∀ a ∈ A, a i i = 1 then 1 else 0
  have hd (a : Matrix (Fin n) (Fin n) K) (ha : a ∈ A) :
      a = Matrix.diagonal (fun i => a i i) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · rw [Matrix.diagonal_apply_ne _ h, hA a ha i j h]
  refine ⟨Matrix.diagonal d, ?_, ?_, ?_⟩
  · intro a ha
    rw [hd a ha, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have hi (i : Fin n) : a i i * d i = d i ∧ d i * a i i = d i := by
      by_cases h : ∀ a ∈ A, a i i = 1
      · simp only [show d i = 1 from if_pos h, h a ha, one_mul, and_self]
      · rw [show d i = 0 from if_neg h, mul_zero, zero_mul]
        exact ⟨rfl, rfl⟩
    exact ⟨congrArg Matrix.diagonal (funext fun i => (hi i).1),
      congrArg Matrix.diagonal (funext fun i => (hi i).2)⟩
  · intro b hb
    ext i j
    rw [Matrix.diagonal_mul]
    by_cases hi : ∀ a ∈ A, a i i = 1
    · rw [show d i = 1 from if_pos hi, one_mul]
    · obtain ⟨a, ha, hai⟩ := not_forall.mp hi
        |>.imp fun a h => Classical.not_imp.mp h
      have hh := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) (hb a ha)
      rw [hd a ha, Matrix.diagonal_mul, ← sub_eq_zero, ← sub_one_mul] at hh
      rw [show d i = 0 from if_neg hi, (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hai), mul_zero]
  · intro b hb
    ext i j
    rw [Matrix.mul_diagonal]
    by_cases hj : ∀ a ∈ A, a j j = 1
    · rw [show d j = 1 from if_pos hj, mul_one]
    · obtain ⟨a, ha, haj⟩ := not_forall.mp hj
        |>.imp fun a h => Classical.not_imp.mp h
      have hh := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) (hb a ha)
      rw [hd a ha, Matrix.mul_diagonal, ← sub_eq_zero, ← mul_sub_one] at hh
      rw [show d j = 0 from if_neg hj, (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr haj), zero_mul]

/-- Conjugation by a unit is a ring automorphism. -/
private def conjugationRingEquiv {R : Type*} [Ring R] (p : Rˣ) : R ≃+* R where
  toFun a := p.val * a * p.inv
  invFun a := p.inv * a * p.val
  left_inv a := by
    change p.inv * (p.val * a * p.inv) * p.val = a
    have h : p.inv * p.val = 1 := p.inv_mul
    calc
      _ = (p.inv * p.val) * a * (p.inv * p.val) := by noncomm_ring
      _ = a := by rw [h, one_mul, mul_one]
  right_inv a := by
    change p.val * (p.inv * a * p.val) * p.inv = a
    have h : p.val * p.inv = 1 := p.mul_inv
    calc
      _ = (p.val * p.inv) * a * (p.val * p.inv) := by noncomm_ring
      _ = a := by rw [h, one_mul, mul_one]
  map_mul' a b := by
    have h : p.inv * p.val = 1 := p.inv_mul
    calc
      _ = p.val * a * 1 * b * p.inv := by noncomm_ring
      _ = _ := by rw [← h]; noncomm_ring
  map_add' a b := by
    rw [mul_add, add_mul]

theorem exists_fixedSpaceProjection_of_simultaneousDiagonal {K : Type*} [Field K] {n : ℕ}
    (A : Set (Matrix (Fin n) (Fin n) K)) (P : KacMatrixGroup K n)
    (hA : ∀ a ∈ A, ∀ i j : Fin n, i ≠ j → (P.inv * a * P.val) i j = 0) :
    ∃ e, IsFixedSpaceProjection A e := by
  let φ := conjugationRingEquiv P⁻¹
  obtain ⟨e, he⟩ := exists_fixedSpaceProjection_diagonal (φ '' A)
    (by rintro _ ⟨a, ha, rfl⟩; exact hA a ha)
  exact ⟨φ.symm e, by simpa [Set.image_image] using he.map φ.symm⟩

theorem IsFixedSpaceProjection.commute {R : Type*} [Ring R]
    {A : Set R} {e b : R} (he : IsFixedSpaceProjection A e)
    (hb : ∀ a ∈ A, Commute a b) : Commute e b := by
  have hleft : e * (b * e) = b * e := he.2.1 _ (fun a ha => by
    rw [← mul_assoc, (hb a ha).eq, mul_assoc, (he.1 a ha).1])
  have hright : (e * b) * e = e * b := he.2.2 _ (fun a ha => by
    rw [mul_assoc, ← (hb a ha).eq, ← mul_assoc, (he.1 a ha).2])
  exact hright.symm.trans ((mul_assoc e b e).trans hleft)

theorem IsFixedSpaceProjection.mulVec_eq_iff {K : Type*} [Field K] {n : ℕ}
    {A : Set (Matrix (Fin n) (Fin n) K)} {e : Matrix (Fin n) (Fin n) K}
    (he : IsFixedSpaceProjection A e) (v : Fin n → K) :
    e.mulVec v = v ↔ ∀ a ∈ A, a.mulVec v = v := by
  constructor
  · intro hv a ha
    rw [← hv, Matrix.mulVec_mulVec, (he.1 a ha).1]
  · intro hv
    let B : Matrix (Fin n) (Fin n) K := fun i _ => v i
    have hB (a : Matrix (Fin n) (Fin n) K) (ha : a ∈ A) : a * B = B :=
      Matrix.ext fun i _ => congrFun (hv a ha) i
    exact funext fun i => congrArg (fun c : Matrix (Fin n) (Fin n) K => c i i) (he.2.1 B hB)

theorem IsFixedSpaceProjection.transpose {K : Type*} [Field K] {n : ℕ}
    {A : Set (Matrix (Fin n) (Fin n) K)} {e : Matrix (Fin n) (Fin n) K}
    (he : IsFixedSpaceProjection A e) :
    IsFixedSpaceProjection (Matrix.transpose '' A) e.transpose := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨by rw [← Matrix.transpose_mul, (he.1 a ha).2],
      by rw [← Matrix.transpose_mul, (he.1 a ha).1]⟩
  · constructor
    · intro b hb
      rw [← Matrix.transpose_transpose b, ← Matrix.transpose_mul, he.2.2]
      intro a ha
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
        congrArg Matrix.transpose (hb a.transpose ⟨a, ha, rfl⟩)
    · intro b hb
      rw [← Matrix.transpose_transpose b, ← Matrix.transpose_mul, he.2.1]
      intro a ha
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
        congrArg Matrix.transpose (hb a.transpose ⟨a, ha, rfl⟩)

/-- Equality of sums over a finite set of larger tori determines the
summands, by descending induction on the dimension of a torus. -/
theorem eq_of_sum_eq_over_larger_tori {T : Type*} [DecidableEq T]
    (remaining : T → ℕ) (upper : T → Finset T) (a b : T → ℕ)
    (hmem : ∀ t, t ∈ upper t)
    (hlt : ∀ t u, u ∈ upper t → u ≠ t → remaining u < remaining t)
    (hs : ∀ t, ∑ u ∈ upper t, a u = ∑ u ∈ upper t, b u) : a = b := by
  funext t
  induction t using (measure remaining).wf.induction with
  | h t ih =>
    have h := hs t
    rw [← Finset.sum_erase_add _ _ (hmem t), ← Finset.sum_erase_add _ _ (hmem t)] at h
    have he : ∑ u ∈ (upper t).erase t, a u = ∑ u ∈ (upper t).erase t, b u :=
      Finset.sum_congr rfl fun u hu => ih u
        (hlt t u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu))
    rw [he] at h
    exact Nat.add_left_cancel h

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

private theorem fixed_mulVec_mul_of_projection_iff {k : Type*} [Field k] {n : ℕ}
    (e b : Matrix (Fin n) (Fin n) k) (hee : e * e = e) (heb : Commute e b)
    (v : Fin n → k) : (b * e).mulVec v = v ↔ e.mulVec v = v ∧ b.mulVec v = v := by
  constructor
  · intro h
    have h' : e.mulVec v = v := by
      conv_lhs => rw [← h]
      rw [Matrix.mulVec_mulVec, ← mul_assoc, heb.eq, mul_assoc, hee, h]
    exact ⟨h', by rwa [← Matrix.mulVec_mulVec, h'] at h⟩
  · rintro ⟨he, hb⟩
    rw [← Matrix.mulVec_mulVec, he, hb]

private theorem card_fixed_mulVec_eq_transpose {k : Type*} [Field k] [Finite k] {n : ℕ}
    (a : Matrix (Fin n) (Fin n) k) :
    Nat.card {v : Fin n → k // a.mulVec v = v} =
      Nat.card {v : Fin n → k // a.transpose.mulVec v = v} := by
  let b := a - 1
  have hb (v : Fin n → k) : a.mulVec v = v ↔ v ∈ b.mulVecLin.ker := by
    change _ ↔ (a - 1).mulVec v = 0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  have hbt (v : Fin n → k) :
      a.transpose.mulVec v = v ↔ v ∈ b.transpose.mulVecLin.ker := by
    change _ ↔ (a - 1).transpose.mulVec v = 0
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  have hd : Module.finrank k b.mulVecLin.ker = Module.finrank k b.transpose.mulVecLin.ker := by
    have h₁ := b.mulVecLin.finrank_range_add_finrank_ker
    have h₂ := b.transpose.mulVecLin.finrank_range_add_finrank_ker
    change b.rank + _ = _ at h₁
    change b.transpose.rank + _ = _ at h₂
    rw [Matrix.rank_transpose] at h₂
    exact Nat.add_left_cancel (h₁.trans h₂.symm)
  rw [Nat.card_congr (Equiv.subtypeEquivRight hb), Nat.card_congr (Equiv.subtypeEquivRight hbt),
    Module.natCard_eq_pow_finrank (K := k) (V := b.mulVecLin.ker),
    Module.natCard_eq_pow_finrank (K := k) (V := b.transpose.mulVecLin.ker), hd]

/-- Over the fixed field, common fixed vectors of a simultaneously diagonal
Frobenius-stable family and one commuting matrix have the same count as
those of the transposed family and the transposed commuting matrix. -/
theorem card_fixedSpaces_eq_transpose_of_simultaneousDiagonal
    {k K : Type*} [Field k] [Finite k] [Field K] {n : ℕ}
    (ι : k →+* K) (F : K ≃+* K) (hι : ∀ a, F a = a ↔ a ∈ Set.range ι)
    (A : Set (Matrix (Fin n) (Fin n) K)) (P : KacMatrixGroup K n)
    (hA : ∀ a ∈ A, ∀ i j : Fin n, i ≠ j → (P.inv * a * P.val) i j = 0)
    (hF : F.mapMatrix '' A = A)
    (b : Matrix (Fin n) (Fin n) k) (hb : ∀ a ∈ A, Commute a (ι.mapMatrix b)) :
    Nat.card {v : Fin n → k // (∀ a ∈ A, a.mulVec (ι ∘ v) = ι ∘ v) ∧ b.mulVec v = v} =
      Nat.card {v : Fin n → k // (∀ a ∈ A, a.transpose.mulVec (ι ∘ v) = ι ∘ v) ∧
        b.transpose.mulVec v = v} := by
  classical
  obtain ⟨E, hE⟩ := exists_fixedSpaceProjection_of_simultaneousDiagonal A P hA
  have hFE : F.mapMatrix E = E := ((hF ▸ hE.map F.mapMatrix) :
      IsFixedSpaceProjection A (F.mapMatrix E)).unique hE
  have hentry (i j : Fin n) : F (E i j) = E i j := congrArg (fun M => M i j) hFE
  let e : Matrix (Fin n) (Fin n) k := fun i j => ((hι _).mp (hentry i j)).choose
  have he : ι.mapMatrix e = E := Matrix.ext fun i j => ((hι _).mp (hentry i j)).choose_spec
  have hone : Function.Injective (ι.mapMatrix : Matrix (Fin n) (Fin n) k →+* _) :=
    fun a b heq => Matrix.ext fun i j => ι.injective (congrArg (fun M => M i j) heq)
  have hee : e * e = e := hone (by
    rw [map_mul, he]
    exact hE.2.1 E fun a ha => (hE.1 a ha).1)
  have heb : Commute e b := hone (by simp only [map_mul, he, (hE.commute hb).eq])
  have liftFixed (m : Matrix (Fin n) (Fin n) k) (v : Fin n → k) :
      m.mulVec v = v ↔ (ι.mapMatrix m).mulVec (ι ∘ v) = ι ∘ v := by
    rw [funext_iff, funext_iff]
    refine forall_congr' fun i => ?_
    change _ ↔ (ι.mapMatrix m).mulVec (ι ∘ v) i = ι (v i)
    rw [show (ι.mapMatrix m).mulVec (ι ∘ v) i = ι (m.mulVec v i) from
      (ι.map_mulVec m v i).symm, ι.injective.eq_iff]
  have hf (v : Fin n → k) : ((∀ a ∈ A, a.mulVec (ι ∘ v) = ι ∘ v) ∧ b.mulVec v = v) ↔
      (b * e).mulVec v = v := by
    rw [← hE.mulVec_eq_iff, ← he, ← liftFixed, fixed_mulVec_mul_of_projection_iff e b hee heb]
  have hft (v : Fin n → k) :
      ((∀ a ∈ A, a.transpose.mulVec (ι ∘ v) = ι ∘ v) ∧ b.transpose.mulVec v = v) ↔
        (b * e).transpose.mulVec v = v := by
    have hT : (∀ a ∈ A, a.transpose.mulVec (ι ∘ v) = ι ∘ v) ↔
        (∀ a ∈ Matrix.transpose '' A, a.mulVec (ι ∘ v) = ι ∘ v) := by
      constructor
      · rintro h _ ⟨a, ha, rfl⟩
        exact h a ha
      · intro h a ha
        exact h _ ⟨a, ha, rfl⟩
    have hmap : ι.mapMatrix e.transpose = E.transpose :=
      congrArg Matrix.transpose he
    have hee' : e.transpose * e.transpose = e.transpose := by
      rw [← Matrix.transpose_mul, hee]
    have heb' : Commute e.transpose b.transpose := by
      change e.transpose * b.transpose = b.transpose * e.transpose
      rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, heb.eq]
    rw [hT, ← hE.transpose.mulVec_eq_iff, ← hmap, ← liftFixed, Matrix.transpose_mul, heb'.eq,
      fixed_mulVec_mul_of_projection_iff e.transpose b.transpose hee' heb']
  rw [Nat.card_congr (Equiv.subtypeEquivRight hf), Nat.card_congr (Equiv.subtypeEquivRight hft)]
  exact card_fixed_mulVec_eq_transpose (b * e)

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open Function MulAction
open scoped BigOperators

/-- A finite family of periodic points has a common positive period. -/
theorem exists_pos_common_period {X I : Type*} [Finite I] (f : X → X) (x : I → X)
    (hx : ∀ i, x i ∈ periodicPts f) : ∃ m > 0, ∀ i, IsPeriodicPt f m (x i) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let p i := minimalPeriod f (x i)
  refine ⟨∏ i, p i, Finset.prod_pos (fun i _ => minimalPeriod_pos_of_mem_periodicPts (hx i)), ?_⟩
  intro i
  exact (isPeriodicPt_minimalPeriod f (x i)).trans_dvd (Finset.dvd_prod_of_mem p (Finset.mem_univ i))

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open Function MvPolynomial
open scoped IntermediateField

/-- Each element of an algebraic extension of the prime field has a
positive Frobenius period, computed in its finite simple extension. -/
theorem mem_periodicPts_frobenius_of_algebraic {K : Type*} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K]
    (x : K) : x ∈ periodicPts (frobenius K p) := by
  let L := (ZMod p)⟮x⟯
  let : FiniteDimensional (ZMod p) L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ZMod p) x)
  let : Finite L := Module.finite_of_finite (ZMod p)
  let : Fintype L := Fintype.ofFinite L
  let m := Module.finrank (ZMod p) L
  have hm : 0 < m := Module.finrank_pos
  have hcard : Fintype.card L = p ^ m := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  let a : L := ⟨x, IntermediateField.mem_adjoin_simple_self (ZMod p) x⟩
  refine mem_periodicPts.mpr ⟨m, hm, ?_⟩
  change (frobenius K p)^[m] x = x
  rw [← coe_iterateFrobenius, iterateFrobenius_def]
  have ha := FiniteField.pow_card a
  rw [hcard] at ha
  exact congrArg (fun y : L => (y : K)) ha

/-- A common power of Frobenius fixes all coefficients in any finite family
of polynomials over an algebraic extension of the prime field. -/
theorem exists_iterateFrobenius_fixes_polynomial_finset {K ι : Type*} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K]
    (S : Finset (MvPolynomial ι K)) :
    ∃ m > 0, ∀ P ∈ S, map (iterateFrobenius K p m) P = P := by
  classical
  let I := Σ P : S, P.1.support
  let a (i : I) := i.1.1.coeff i.2.1
  obtain ⟨m, hm, ha⟩ := exists_pos_common_period (frobenius K p) a
    (fun i => mem_periodicPts_frobenius_of_algebraic p (a i))
  refine ⟨m, hm, fun P hP => ?_⟩
  ext d
  rw [coeff_map]
  by_cases hd : d ∈ P.support
  · rw [coe_iterateFrobenius]
    exact ha ⟨⟨P, hP⟩, ⟨d, hd⟩⟩
  · rw [notMem_support_iff.mp hd, map_zero]

/-- Every bounded-degree group over the algebraic closure of a prime field
is preserved by a positive power of Frobenius. -/
theorem exists_iterateFrobenius_preserves_matrix_group {K : Type} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K]
    {n D : ℕ} {G : Subgroup (KacMatrixGroup K n)} (hG : HasEquationsOfDegree G D) :
    ∃ m > 0, ∀ g : KacMatrixGroup K n,
      Matrix.GeneralLinearGroup.map (iterateFrobenius K p m) g ∈ G ↔ g ∈ G := by
  obtain ⟨S, _, hS⟩ := hG
  obtain ⟨m, hm, hSm⟩ := exists_iterateFrobenius_fixes_polynomial_finset p S
  let F := iterateFrobenius K p m
  refine ⟨m, hm, fun g => ?_⟩
  rw [hS, hS]
  have heval (a : MvPolynomial (Fin n × Fin n) K) (ha : a ∈ S) :
      eval (fun i => (Matrix.GeneralLinearGroup.map F g).val i.1 i.2) a =
        F (eval (fun i => g.val i.1 i.2) a) := by
    conv_lhs => rw [← hSm a ha]
    rw [eval_map, eval₂_comp]
    rfl
  constructor
  · intro h a ha
    apply F.injective
    rw [← heval a ha, map_zero, h a ha]
  · intro h a ha
    rw [heval a ha, h a ha, map_zero]

/-- The fixed field of a power map with exponent greater than one is finite,
since its elements are roots of a nonzero polynomial. -/
theorem finite_frobeniusFixedField {K : Type*} [Field K] {q : ℕ}
    (F : K →+* K) (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q) :
    Finite (F.eqLocusField (RingHom.id K)) := by
  let P : Polynomial K := Polynomial.X ^ q - Polynomial.X
  have hp : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hq
  let : Finite {a : K // P.IsRoot a} := (Polynomial.finite_setOfPred_isRoot hp).to_subtype
  exact Finite.of_injective
    (fun a : F.eqLocusField (RingHom.id K) =>
      (⟨a.1, by
        have ha : F (a : K) = a := a.2
        rw [Polynomial.IsRoot.def, show P = Polynomial.X ^ q - Polynomial.X from rfl,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero, ← hF]
        exact ha⟩ : {a : K // P.IsRoot a}))
    (fun _ _ h => Subtype.ext (congrArg (fun a : {a : K // P.IsRoot a} => a.1) h))

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial

/-- The ambient identity component is algebraic and has a prime
vanishing ideal whenever the original matrix group is algebraic. -/
theorem matrixIdentityComponent_matrixPair {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n))
    (hG : ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K),
      matrixPairLocus G = zeroLocus K I) :
    (vanishingIdeal K (matrixPairLocus (matrixIdentityComponent G))).IsPrime ∧
      ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K),
        matrixPairLocus (matrixIdentityComponent G) = zeroLocus K I := by
  obtain ⟨N, _, _, hN, hp, he⟩ := exists_identityComponent_matrixPair G hG
  have heq : matrixIdentityComponent G = N.map G.subtype := by
    ext g
    simp only [mem_matrixIdentityComponent_iff, Subgroup.mem_map, Subgroup.coe_subtype, ← hN]
    rfl
  rw [heq]
  exact ⟨hp, he⟩

theorem matrixIdentityComponent_normal_finite {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) :
    ((matrixIdentityComponent G).subgroupOf G).Normal ∧
      Finite (G ⧸ (matrixIdentityComponent G).subgroupOf G) := by
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace.NoetherianSpace G := matrixZariski_noetherian G
  let : SeparatelyContinuousMul G := matrixZariski_separatelyContinuousMul G
  have he : (matrixIdentityComponent G).subgroupOf G = matrixIdentityComponentSubgroup G := by
    exact Subgroup.comap_map_eq_self_of_injective G.subtype_injective _
  rw [he]
  obtain ⟨hn, hf, _, _, _⟩ := Classical.choose_spec (exists_identityComponent_normal (G := G))
  exact ⟨hn, hf⟩

/-- Frobenius followed by conjugation is continuous in the Zariski topology. -/
theorem continuous_matrixZariski_twisted_frobenius {K : Type} [Field K] {n q : ℕ}
    (F : K →+* K) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n))
    (j : KacMatrixGroup K n)
    (hG : ∀ g ∈ G, j * Matrix.GeneralLinearGroup.map F g * j⁻¹ ∈ G) :
    @Continuous G G (matrixZariski G) (matrixZariski G)
      (fun g => ⟨j * Matrix.GeneralLinearGroup.map F g.1 * j⁻¹, hG g.1 g.2⟩) := by
  let B : Subgroup (KacMatrixGroup K n) := ⊤
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace B := matrixZariski B
  let inh := matrixZariski_isInducing_inclusion (show G ≤ B from le_top)
  apply inh.continuous_iff.mpr
  let : SeparatelyContinuousMul B := matrixZariski_separatelyContinuousMul B
  let J : B := ⟨j, Subgroup.mem_top _⟩
  let F' : B → B := fun g => ⟨Matrix.GeneralLinearGroup.map F g.1, Subgroup.mem_top _⟩
  have hF' : Continuous F' := continuous_matrixZariski_frobenius F hF B
    (fun _ _ => Subgroup.mem_top _)
  exact (continuous_mul_const J⁻¹).comp ((continuous_const_mul J).comp (hF'.comp inh.continuous))

/-- The identity component inherits stability under a twisted Frobenius. -/
theorem matrixTwistedFrobenius_mem_identityComponent {K : Type} [Field K] {n q : ℕ}
    (F : K →+* K) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n))
    (j : KacMatrixGroup K n)
    (hG : ∀ g ∈ G, j * Matrix.GeneralLinearGroup.map F g * j⁻¹ ∈ G)
    {g : KacMatrixGroup K n} (hg : g ∈ matrixIdentityComponent G) :
    j * Matrix.GeneralLinearGroup.map F g * j⁻¹ ∈ matrixIdentityComponent G := by
  let : TopologicalSpace G := matrixZariski G
  obtain ⟨g, hgc, rfl⟩ := mem_matrixIdentityComponent_iff.mp hg
  let f : G → G := fun g => ⟨j * Matrix.GeneralLinearGroup.map F g.1 * j⁻¹, hG g.1 g.2⟩
  have hf : Continuous f := continuous_matrixZariski_twisted_frobenius F hF G j hG
  have h1 : f 1 = 1 := Subtype.ext (by simp [f])
  refine mem_matrixIdentityComponent_iff.mpr ⟨f g, ?_, rfl⟩
  rw [← h1]
  exact hf.mapsTo_connectedComponent 1 hgc

/-- Twisted Lang surjectivity on the identity component of an algebraic
matrix group preserved by the same twisted Frobenius. -/
theorem lang_surjective_matrixIdentityComponent {K : Type} [Field K] [IsAlgClosed K] {n q : ℕ}
    (G : Subgroup (KacMatrixGroup K n))
    (hG : ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K),
      matrixPairLocus G = zeroLocus K I)
    (hq : 1 < q) (F : K →+* K) (hF : ∀ a : K, F a = a ^ q)
    (j : KacMatrixGroup K n)
    (hJ : ∀ g ∈ G, j * Matrix.GeneralLinearGroup.map F g * j⁻¹ ∈ G)
    (a : matrixIdentityComponent G) :
    ∃ b : matrixIdentityComponent G,
      b.1 * (j * Matrix.GeneralLinearGroup.map F b.1 * j⁻¹)⁻¹ = a.1 := by
  obtain ⟨hp, he⟩ := matrixIdentityComponent_matrixPair G hG
  let : (vanishingIdeal K (matrixPairLocus (matrixIdentityComponent G))).IsPrime := hp
  obtain ⟨b, hb⟩ := lang_surjective_matrix_pair (matrixIdentityComponent G) he hq F hF j
    (fun _ hg => matrixTwistedFrobenius_mem_identityComponent F hF G j hJ hg) a
  exact ⟨b, congrArg Subtype.val hb⟩

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

/-- A Frobenius-fixed vector is a vector over the fixed field. -/
def frobeniusFixedVectorEquiv {K : Type*} [Field K] (F : K →+* K) (n : ℕ) :
    {v : Fin n → K // F ∘ v = v} ≃ (Fin n → F.eqLocusField (RingHom.id K)) where
  toFun v i := ⟨v.1 i, congrFun v.2 i⟩
  invFun v := ⟨fun i => (v i : K), funext fun i => (v i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A matrix fixed by Frobenius lifts to a unique invertible matrix over
the fixed field. The inverse has fixed entries as well. -/
def frobeniusFixedGeneralLinearEquiv {K : Type*} [Field K] (F : K →+* K) (n : ℕ) :
    {g : KacMatrixGroup K n // Matrix.GeneralLinearGroup.map F g = g} ≃
      Matrix.GeneralLinearGroup (Fin n) (F.eqLocusField (RingHom.id K)) := by
  let E := F.eqLocusField (RingHom.id K)
  let ι : E →+* K := E.subtype
  have hm : Function.Injective (ι.mapMatrix :
      Matrix (Fin n) (Fin n) E →+* Matrix (Fin n) (Fin n) K) := by
    intro a b h
    exact Matrix.ext fun i j => ι.injective (congrArg (fun M => M i j) h)
  let V := {g : KacMatrixGroup K n // Matrix.GeneralLinearGroup.map F g = g}
  let a (g : V) : Matrix (Fin n) (Fin n) E := fun i j => ⟨g.1.val i j,
    congrArg (fun v : KacMatrixGroup K n => v.val i j) g.2⟩
  let b (g : V) : Matrix (Fin n) (Fin n) E := fun i j => ⟨g.1.inv i j,
    congrArg (fun v : KacMatrixGroup K n => v.inv i j) g.2⟩
  have ha (g : V) : ι.mapMatrix (a g) = g.1.val := rfl
  have hb (g : V) : ι.mapMatrix (b g) = g.1.inv := rfl
  let lift (g : V) : Matrix.GeneralLinearGroup (Fin n) E :=
    ⟨a g, b g,
      hm (by rw [map_mul, ha, hb, map_one]; exact g.1.mul_inv),
      hm (by rw [map_mul, ha, hb, map_one]; exact g.1.inv_mul)⟩
  let lower (g : Matrix.GeneralLinearGroup (Fin n) E) :
      {g : KacMatrixGroup K n // Matrix.GeneralLinearGroup.map F g = g} :=
    ⟨Matrix.GeneralLinearGroup.map ι g, Units.ext (Matrix.ext fun i j => (g.val i j).2)⟩
  exact ⟨lift, lower, fun _ => Subtype.ext (Units.ext rfl), fun _ => Units.ext rfl⟩

/-- Frobenius-fixed matrices in any subgroup form a finite type. -/
theorem finite_matrixGroup_fixedBy_frobenius {K : Type*} [Field K] {n q : ℕ}
    (F : K →+* K) (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) :
    Finite {g : G // Matrix.GeneralLinearGroup.map F g.1 = g.1} := by
  let E := F.eqLocusField (RingHom.id K)
  let : Finite E := finite_frobeniusFixedField F hq hF
  let : Finite (Matrix.GeneralLinearGroup (Fin n) E) :=
    Finite.of_injective Units.val Units.val_injective
  let : Finite {g : KacMatrixGroup K n // Matrix.GeneralLinearGroup.map F g = g} :=
    Finite.of_equiv _ (frobeniusFixedGeneralLinearEquiv F n).symm
  exact Finite.of_injective
    (fun g => (⟨g.1.1, g.2⟩ :
      {g : KacMatrixGroup K n // Matrix.GeneralLinearGroup.map F g = g}))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg
      (fun g : {g : KacMatrixGroup K n // Matrix.GeneralLinearGroup.map F g = g} =>
        g.1) h)))

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial

private def diagonalCocharacter {K : Type} [Field K] {n : ℕ} (a : Fin n → ℤ) :
    Kˣ →* KacMatrixGroup K n where
  toFun t :=
    ⟨Matrix.diagonal (fun i => (t ^ a i : Kˣ).val),
      Matrix.diagonal (fun i => ((t ^ a i : Kˣ)⁻¹).val),
      by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
        exact funext fun i => (t ^ a i : Kˣ).mul_inv,
      by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
        exact funext fun i => (t ^ a i : Kˣ).inv_mul⟩
  map_one' := Units.ext (by
    change Matrix.diagonal (fun i => ((1 : Kˣ) ^ a i).val) = 1
    simp)
  map_mul' t u := Units.ext (by
    change Matrix.diagonal (fun i => ((t * u) ^ a i).val) = _ * _
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => by rw [mul_zpow, Units.val_mul]))

/-- The cocharacters in the quasifree test as group homomorphisms. -/
def matrixCocharacter {K : Type} [Field K] {n : ℕ}
    (P : KacMatrixGroup K n) (a : Fin n → ℤ) :
    Kˣ →* KacMatrixGroup K n :=
  (MulAut.conj P).toMonoidHom.comp (diagonalCocharacter a)

theorem matrixCocharacter_val {K : Type} [Field K] {n : ℕ}
    (P : KacMatrixGroup K n) (a : Fin n → ℤ) (t : Kˣ) :
    (matrixCocharacter P a t).val =
      P.val * Matrix.diagonal (fun i => (t ^ a i : Kˣ).val) * P.inv := rfl

private theorem laurent_eq_zero_of_eval_eq_zero {K : Type} [Field K] [Infinite K]
    (f : LaurentPolynomial K) (h : ∀ t : Kˣ, LaurentPolynomial.eval₂ (RingHom.id K) t f = 0) :
    f = 0 := by
  obtain ⟨m, g, hg⟩ := LaurentPolynomial.exists_T_pow f
  have he (x : K) (hx : x ≠ 0) : g.eval x = 0 := by
    let t := Units.mk0 x hx
    have hh := congrArg (LaurentPolynomial.eval₂ (RingHom.id K) t) hg
    simpa [map_mul, h t, LaurentPolynomial.eval₂_toLaurent, t, Polynomial.eval₂_id] using hh
  have hg0 : Polynomial.X * g = 0 := by
    apply Polynomial.funext
    intro x
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_zero]
    by_cases hx : x = 0
    · rw [hx, zero_mul]
    · rw [he x hx, mul_zero]
  have hzero : g = 0 := (mul_eq_zero.mp hg0).resolve_left Polynomial.X_ne_zero
  rw [hzero, map_zero] at hg
  obtain ⟨u, hu⟩ := LaurentPolynomial.isUnit_T (R := K) (m : ℤ)
  have hh := congrArg (fun x : LaurentPolynomial K => x * u.inv) hg.symm
  change (f * LaurentPolynomial.T (m : ℤ)) * u.inv = 0 * u.inv at hh
  have hui : u.val * u.inv = 1 := u.mul_inv
  rw [← hu, mul_assoc, hui, mul_one, zero_mul] at hh
  exact hh

/-- A curve with Laurent-polynomial coordinates has prime vanishing ideal. -/
theorem isPrime_vanishingIdeal_laurent_curve {K ι : Type} [Field K] [Infinite K]
    (p : ι → LaurentPolynomial K) :
    (vanishingIdeal K (Set.range fun t : Kˣ =>
      fun i => LaurentPolynomial.eval₂ (RingHom.id K) t (p i))).IsPrime := by
  let R := LaurentPolynomial K
  let : IsDomain R :=
    IsLocalization.Away.isDomain R (Polynomial.X_ne_zero (R := K))
  let φ := MvPolynomial.eval₂Hom LaurentPolynomial.C p
  have he (t : Kˣ) : (LaurentPolynomial.eval₂ (RingHom.id K) t).comp φ =
      eval (fun i => LaurentPolynomial.eval₂ (RingHom.id K) t (p i)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φ, eval₂Hom_C]
    · intro i
      simp [φ, eval₂Hom_X']
  suffices hh : vanishingIdeal K (Set.range fun t : Kˣ =>
      fun i => LaurentPolynomial.eval₂ (RingHom.id K) t (p i)) = RingHom.ker φ by
    rw [hh]
    exact RingHom.ker_isPrime _
  ext f
  change (∀ x ∈ Set.range _, eval x f = 0) ↔ φ f = 0
  constructor
  · intro hf
    apply laurent_eq_zero_of_eval_eq_zero
    intro t
    rw [show LaurentPolynomial.eval₂ (RingHom.id K) t (φ f) = _ from
      DFunLike.congr_fun (he t) f]
    exact hf _ ⟨t, rfl⟩
  · rintro hf _ ⟨t, rfl⟩
    rw [← he t]
    change LaurentPolynomial.eval₂ (RingHom.id K) t (φ f) = 0
    rw [hf, map_zero]

/-- The image of a matrix cocharacter is geometrically irreducible. -/
theorem isIrreducible_matrixCocharacter_range {K : Type} [Field K] [Infinite K] {n : ℕ}
    {G : Subgroup (KacMatrixGroup K n)}
    (P : KacMatrixGroup K n) (a : Fin n → ℤ)
    (hG : ∀ t : Kˣ, matrixCocharacter P a t ∈ G) :
    @IsIrreducible G (matrixZariski G) (Set.range fun t : Kˣ =>
      (⟨matrixCocharacter P a t, hG t⟩ : G)) := by
  let : TopologicalSpace G := matrixZariski G
  let γ (t : Kˣ) : G := ⟨matrixCocharacter P a t, hG t⟩
  let M := P.val.map (LaurentPolynomial.C (R := K))
  let Minv := P.inv.map (LaurentPolynomial.C (R := K))
  let A (b : Bool) := M * Matrix.diagonal (fun i => LaurentPolynomial.T
    (if b then -a i else a i)) * Minv
  let f (i : MatrixPairIndices n) := A i.1 i.2.1 i.2.2
  have he (s : Kˣ) : matrixPairEntries (γ s).1 =
      fun i => LaurentPolynomial.eval₂ (RingHom.id K) s (f i) := by
    let ev := LaurentPolynomial.eval₂ (RingHom.id K) s
    have hA (b : Bool) : (A b).map ev = P.val *
        Matrix.diagonal (fun i => (s ^ (if b then -a i else a i) : Kˣ).val) * P.inv := by
      have hM : M.map ev = P.val := Matrix.ext fun i j => LaurentPolynomial.eval₂_C _ _ _
      have hMi : Minv.map ev = P.inv := Matrix.ext fun i j => LaurentPolynomial.eval₂_C _ _ _
      dsimp only [A]
      rw [Matrix.map_mul, Matrix.map_mul, hM, hMi, Matrix.diagonal_map (map_zero ev)]
      have hdiag : (fun i => ev (LaurentPolynomial.T (if b then -a i else a i))) =
          (fun i => (s ^ (if b then -a i else a i) : Kˣ).val) :=
        funext fun i => LaurentPolynomial.eval₂_T (RingHom.id K) s (if b then -a i else a i)
      rw [hdiag]
    funext ⟨b, i, j⟩
    cases b
    · exact congrArg (fun B : Matrix (Fin n) (Fin n) K => B i j) (hA false).symm
    · change ((matrixCocharacter P a s)⁻¹).val i j = ev (A true i j)
      rw [← map_inv, matrixCocharacter_val]
      have hh := congrArg (fun B : Matrix (Fin n) (Fin n) K => B i j) (hA true).symm
      simpa only [if_true, inv_zpow, zpow_neg, Matrix.map_apply] using hh
  change IsIrreducible (Set.range γ)
  exact matrixZariski_irreducible_iff.mpr (by
    rw [← Set.range_comp']
    exact (congrArg Set.range (funext he)).symm ▸ isPrime_vanishingIdeal_laurent_curve f)

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

/-- The identity component of the centralizer, viewed as a subgroup of
the normalizer. -/
noncomputable def connectedCentralizerInNormalizer {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (KacMatrixGroup K n)} (T : Subgroup G) :
    Subgroup (Subgroup.normalizer (T : Set G)) :=
  let C := (Subgroup.centralizer (T : Set G)).map G.subtype
  ((matrixIdentityComponent C).subgroupOf G).subgroupOf (Subgroup.normalizer (T : Set G))

theorem connectedCentralizerInNormalizer_normal {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (KacMatrixGroup K n)} (T : Subgroup G) :
    (connectedCentralizerInNormalizer T).Normal := by
  let C := Subgroup.centralizer (T : Set G)
  let N := Subgroup.normalizer (T : Set G)
  let H := C.map G.subtype
  have hc : C ≤ N := Subgroup.centralizer_le_normalizer _
  let hn : (C.subgroupOf N).Normal := inferInstance
  refine ⟨fun z hz j => ?_⟩
  have hj : ∀ g ∈ H,
      j.1.1 * Matrix.GeneralLinearGroup.map (RingHom.id K) g * j.1.1⁻¹ ∈ H := by
    rintro _ ⟨g, hg, rfl⟩
    let x : N := ⟨g, hc hg⟩
    have hh := hn.conj_mem x (show x ∈ C.subgroupOf N from hg) j
    refine ⟨(j * x * j⁻¹).1, hh, ?_⟩
    simp only [Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply, map_mul, map_inv,
      Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv, x]
  change ((j * z * j⁻¹ : N).1.1) ∈ matrixIdentityComponent H
  have hz' : z.1.1 ∈ matrixIdentityComponent H := hz
  have hh := matrixTwistedFrobenius_mem_identityComponent (q := 1) (RingHom.id K)
    (fun a => by simp) H j.1.1 hj hz'
  simpa only [Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply, Subgroup.coe_mul,
    Subgroup.coe_inv] using hh

/-- The connected centralizer has finite index in the normalizer of a
simultaneously diagonal subgroup. -/
theorem finite_normalizer_quotient_connectedCentralizer_of_diagonal {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (KacMatrixGroup K n)} (T : Subgroup G)
    (P : KacMatrixGroup K n)
    (hT : ∀ t : T, ∀ i j : Fin n, i ≠ j → (P⁻¹ * t.1.1 * P).val i j = 0) :
    Finite (Subgroup.normalizer (T : Set G) ⧸ connectedCentralizerInNormalizer T) := by
  let C := Subgroup.centralizer (T : Set G)
  let N := Subgroup.normalizer (T : Set G)
  let H := C.map G.subtype
  let H₀ := matrixIdentityComponent H
  let D := H₀.subgroupOf G
  have hc : C ≤ N := Subgroup.centralizer_le_normalizer _
  have hd : D ≤ C := by
    intro g hg
    have hh : g.1 ∈ H := matrixIdentityComponent_le H hg
    obtain ⟨x, hx, hxg⟩ := hh
    exact (G.subtype_injective hxg) ▸ hx
  let e := C.equivMapOfInjective G.subtype G.subtype_injective
  let K₀ := H₀.subgroupOf H
  have hk : K₀.FiniteIndex :=
    Subgroup.finiteIndex_iff_finite_quotient.mpr (matrixIdentityComponent_normal_finite H).2
  have he : D.subgroupOf C = K₀.comap e.toMonoidHom := by
    ext x
    change x.1.1 ∈ H₀ ↔ (e x).1 ∈ H₀
    rw [Subgroup.coe_equivMapOfInjective_apply]
    rfl
  have hD : D.relIndex C ≠ 0 := by
    change (D.subgroupOf C).index ≠ 0
    rw [he, Subgroup.index_comap_of_surjective _ e.surjective]
    exact hk.index_ne_zero
  have hC : C.relIndex N ≠ 0 := (Subgroup.finiteIndex_iff_finite_quotient.mpr
    (finite_normalizer_quotient_centralizer_of_diagonal T P hT)).index_ne_zero
  apply Subgroup.finiteIndex_iff_finite_quotient.mp
  apply Subgroup.finiteIndex_iff.mpr
  change D.relIndex N ≠ 0
  rw [← Subgroup.relIndex_mul_relIndex D C N hd hc]
  exact mul_ne_zero hD hC

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial
open scoped BigOperators

/-- A tuple of units as a diagonal invertible matrix. -/
def diagonalMatrixUnits {K : Type} [Field K] {n : ℕ} :
    (Fin n → Kˣ) →* KacMatrixGroup K n where
  toFun d :=
    ⟨Matrix.diagonal (fun i => (d i).val), Matrix.diagonal (fun i => (d i).inv),
      by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
        exact funext fun i => (d i).mul_inv,
      by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
        exact funext fun i => (d i).inv_mul⟩
  map_one' := Units.ext (by
    change Matrix.diagonal (fun _ => (1 : K)) = 1
    exact Matrix.diagonal_one)
  map_mul' d e := Units.ext (by
    change Matrix.diagonal (fun i => (d i * e i).val) =
      Matrix.diagonal (fun i => (d i).val) * Matrix.diagonal (fun i => (e i).val)
    rw [Matrix.diagonal_mul_diagonal]
    rfl)

/-- The diagonal group in the basis given by the columns of `P`. -/
def matrixDiagonalEmbedding {K : Type} [Field K] {n : ℕ}
    (P : KacMatrixGroup K n) : (Fin n → Kˣ) →*
    KacMatrixGroup K n :=
  (MulAut.conj P).toMonoidHom.comp diagonalMatrixUnits

theorem matrixDiagonalEmbedding_val {K : Type} [Field K] {n : ℕ}
    (P : KacMatrixGroup K n) (d : Fin n → Kˣ) :
    (matrixDiagonalEmbedding P d).val =
      P.val * Matrix.diagonal (fun i => (d i).val) * P.inv := rfl

theorem matrixDiagonalEmbedding_injective {K : Type} [Field K] {n : ℕ}
    (P : KacMatrixGroup K n) : Function.Injective (matrixDiagonalEmbedding P) := by
  intro d e h
  have he : diagonalMatrixUnits d = diagonalMatrixUnits e := (MulAut.conj P).injective h
  funext i
  have hi := congrArg (fun g : KacMatrixGroup K n => g.val i i) he
  exact Units.ext (by simpa [diagonalMatrixUnits] using hi)

theorem mem_matrixDiagonalEmbedding_range_iff {K : Type} [Field K] {n : ℕ}
    (P g : KacMatrixGroup K n) :
    g ∈ (matrixDiagonalEmbedding P).range ↔
      ∀ i j : Fin n, i ≠ j → (P⁻¹ * g * P).val i j = 0 := by
  constructor
  · rintro ⟨d, rfl⟩
    have hh : P⁻¹ * matrixDiagonalEmbedding P d * P = diagonalMatrixUnits d := by
      change P⁻¹ * (P * diagonalMatrixUnits d * P⁻¹) * P = diagonalMatrixUnits d
      simp only [mul_assoc, inv_mul_cancel, mul_one]
      rw [← mul_assoc, inv_mul_cancel, one_mul]
    intro i j hij
    rw [hh]
    exact Matrix.diagonal_apply_ne _ hij
  · intro h
    let B := P⁻¹ * g * P
    have hB : B.val = Matrix.diagonal (fun i => B.val i i) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · rw [Matrix.diagonal_apply_ne _ hij, h i j hij]
    have hu : IsUnit (fun i => B.val i i) :=
      Matrix.isUnit_diagonal.mp (hB ▸ B.isUnit)
    let d (i : Fin n) : Kˣ := ((Pi.isUnit_iff.mp hu) i).unit
    have hd : diagonalMatrixUnits d = B := Units.ext (by
      change Matrix.diagonal (fun i => (d i).val) = B.val
      rw [hB]
      exact congrArg Matrix.diagonal (funext fun i => IsUnit.unit_spec ((Pi.isUnit_iff.mp hu) i)))
    refine ⟨d, ?_⟩
    change P * diagonalMatrixUnits d * P⁻¹ = g
    rw [hd]
    simp [B, mul_assoc]

def diagonalCharacter {K : Type} [Field K] {n : ℕ} (a : Fin n → ℤ) :
    (Fin n → Kˣ) →* Kˣ where
  toFun d := ∏ i, d i ^ a i
  map_one' := by simp
  map_mul' d e := by
    change ∏ i, (d i * e i) ^ a i = (∏ i, d i ^ a i) * ∏ i, e i ^ a i
    simp only [mul_zpow, Finset.prod_mul_distrib]

private def diagonalCharacterMap {K : Type} [Field K] {n : ℕ}
    (S : Subgroup (Fin n → Kˣ)) : (Fin n → ℤ) →ₗ[ℤ] Additive (S → Kˣ) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun a => Additive.ofMul (fun d : S => diagonalCharacter a d.1)
      map_zero' := by
        change (fun d : S => diagonalCharacter 0 d.1) = 1
        ext d
        simp [diagonalCharacter]
      map_add' := by
        intro a b
        change (fun d : S => diagonalCharacter (a + b) d.1) =
          (fun d : S => diagonalCharacter a d.1) * (fun d : S => diagonalCharacter b d.1)
        ext d
        simp [diagonalCharacter, zpow_add, Finset.prod_mul_distrib] }

def diagonalRelations {K : Type} [Field K] {n : ℕ}
    (S : Subgroup (Fin n → Kˣ)) : Submodule ℤ (Fin n → ℤ) :=
  LinearMap.ker (diagonalCharacterMap S)

theorem mem_diagonalRelations_iff {K : Type} [Field K] {n : ℕ}
    {S : Subgroup (Fin n → Kˣ)} (a : Fin n → ℤ) :
    a ∈ diagonalRelations S ↔ ∀ d ∈ S, diagonalCharacter a d = 1 := by
  rw [diagonalRelations, LinearMap.mem_ker]
  change (fun d : S => diagonalCharacter a d.1) = 1 ↔ _
  constructor
  · intro h d hd
    exact congrFun h ⟨d, hd⟩
  · intro h
    funext d
    exact h d.1 d.2

private theorem diagonalCharacter_single {K : Type} [Field K] {n : ℕ}
    (i : Fin n) (a : ℤ) (d : Fin n → Kˣ) : diagonalCharacter (Pi.single i a) d = d i ^ a := by
  change (∏ j, d j ^ ((Pi.single i a : Fin n → ℤ) j)) = d i ^ a
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private def diagonalCharacterAt {K : Type} [Field K] {n : ℕ} (d : Fin n → Kˣ) :
    (Fin n → ℤ) →ₗ[ℤ] Additive Kˣ :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun a => Additive.ofMul (diagonalCharacter a d)
      map_zero' := by
        change diagonalCharacter 0 d = 1
        simp [diagonalCharacter]
      map_add' := fun a b => by
        change diagonalCharacter (a + b) d = diagonalCharacter a d * diagonalCharacter b d
        simp [diagonalCharacter, zpow_add, Finset.prod_mul_distrib] }

private theorem injective_monoidAlgebra_lift_of_injective_characters
    {K M X : Type*} [Field K] [Monoid M] [Monoid X]
    (χ : M →* (X → K))
    (hχ : ∀ a, ∃ f : X →* K, χ a = f)
    (hi : Function.Injective χ) :
    Function.Injective (MonoidAlgebra.lift K (X → K) M χ) := by
  classical
  choose f hf using hχ
  have hfi : Function.Injective f := by
    intro a b he
    apply hi
    rw [hf a, hf b, he]
  have hlin := (linearIndependent_monoidHom X K).comp f hfi
  have hb (a : M) : (MonoidAlgebra.lift K (X → K) M χ)
      (MonoidAlgebra.basis M K a) = (f a : X → K) := by
    change (MonoidAlgebra.lift K (X → K) M χ) (MonoidAlgebra.single a 1) = _
    rw [MonoidAlgebra.lift_single, one_smul, hf a]
  let b := MonoidAlgebra.basis M K
  have he : (MonoidAlgebra.lift K (X → K) M χ).toLinearMap =
      b.constr K (fun a => (f a : X → K)) := by
    apply b.ext
    intro a
    rw [Module.Basis.constr_basis, AlgHom.toLinearMap_apply]
    exact hb a
  change Function.Injective (MonoidAlgebra.lift K (X → K) M χ).toLinearMap
  rw [he]
  exact b.injective_constr_of_linearIndependent hlin

/-- Closedness in the ambient invertible-matrix locus. -/
def MatrixZariskiClosed {K : Type} [Field K] {n : ℕ}
    (T : Subgroup (KacMatrixGroup K n)) : Prop :=
  @IsClosed _ (matrixZariski (⊤ : Subgroup (KacMatrixGroup K n)))
    (T.subgroupOf ⊤ : Set (⊤ : Subgroup (KacMatrixGroup K n)))

/-- A closed subgroup in diagonal coordinates is determined by the monomial
characters that are trivial on it. -/
theorem mem_matrixDiagonalEmbedding_comap_iff_relations {K : Type} [Field K] {n : ℕ}
    (P : KacMatrixGroup K n)
    (T : Subgroup (KacMatrixGroup K n))
    (hT : MatrixZariskiClosed T)
    (d : Fin n → Kˣ) :
    matrixDiagonalEmbedding P d ∈ T ↔
      ∀ a ∈ diagonalRelations (T.comap (matrixDiagonalEmbedding P)), diagonalCharacter a d = 1 := by
  let S := T.comap (matrixDiagonalEmbedding P)
  constructor
  · intro hd a ha
    exact (mem_diagonalRelations_iff a).mp ha d hd
  · intro hd
    classical
    let L := diagonalRelations S
    let Q := Multiplicative ((Fin n → ℤ) ⧸ L)
    let q (a : Fin n → ℤ) : Q := Multiplicative.ofAdd (L.mkQ a)
    have hq : Function.Surjective q := Submodule.Quotient.mk_surjective L
    let u : Q →* (S → Kˣ) :=
      (L.liftQ (diagonalCharacterMap S) le_rfl).toAddMonoidHom.toMultiplicative
    have hu : Function.Injective u :=
      LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' L _ rfl)
    let χ : Q →* (S → K) :=
      { toFun := fun a t => (u a t).val
        map_one' := funext fun t => by simp [map_one]
        map_mul' := fun a b => funext fun t => by simp [map_mul] }
    have hinj : Function.Injective χ := fun a b h => hu (funext fun t =>
      Units.ext (congrFun h t))
    have hchars (a : Q) : ∃ f : S →* K, χ a = f := by
      obtain ⟨a, rfl⟩ := hq a
      exact ⟨(Units.coeHom K).comp ((diagonalCharacter a).comp S.subtype), rfl⟩
    let R := MonoidAlgebra K Q
    let ψ : R →ₐ[K] (S → K) := MonoidAlgebra.lift K (S → K) Q χ
    have hψ : Function.Injective ψ := injective_monoidAlgebra_lift_of_injective_characters χ hchars hinj
    have hd' : L ≤ LinearMap.ker (diagonalCharacterAt d) := fun a ha => hd a ha
    let θ : Q →* Kˣ := (L.liftQ (diagonalCharacterAt d) hd').toAddMonoidHom.toMultiplicative
    let ψd : R →ₐ[K] K := MonoidAlgebra.lift K K Q ((Units.coeHom K).comp θ)
    let coord (bi : MatrixPairIndices n) : R :=
      ∑ i, algebraMap K R (P.val bi.2.1 i * P.inv i bi.2.2) *
        MonoidAlgebra.of K Q (q (Pi.single i (if bi.1 then -1 else 1)))
    let φ : MvPolynomial (MatrixPairIndices n) K →ₐ[K] R := aeval coord
    have eval_phi {e : Fin n → Kˣ} (v : R →ₐ[K] K)
        (hv : ∀ a, v (MonoidAlgebra.of K Q (q a)) = (diagonalCharacter a e).val)
        (p : MvPolynomial (MatrixPairIndices n) K) :
        v (φ p) = eval (matrixPairEntries (matrixDiagonalEmbedding P e)) p := by
      have hh : v.comp φ = aeval (matrixPairEntries (matrixDiagonalEmbedding P e)) := by
        apply MvPolynomial.algHom_ext
        rintro ⟨b, i, j⟩
        simp only [AlgHom.comp_apply, φ, aeval_X, coord, map_sum, map_mul, AlgHom.commutes,
          hv, diagonalCharacter_single]
        have hInv : (matrixDiagonalEmbedding P e).inv =
            (matrixDiagonalEmbedding P (e⁻¹)).val := by rw [map_inv]; rfl
        cases b
        · simp only [Bool.false_eq_true, if_false, zpow_one, matrixPairEntries,
            matrixDiagonalEmbedding_val]
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.mul_diagonal]; simp; ring
        · simp only [if_true, zpow_neg_one, matrixPairEntries, hInv,
            matrixDiagonalEmbedding_val, Pi.inv_apply]
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.mul_diagonal]; simp; ring
      exact DFunLike.congr_fun hh p
    have hψd (a : Fin n → ℤ) :
        ψd (MonoidAlgebra.of K Q (q a)) = (diagonalCharacter a d).val := by
      rw [MonoidAlgebra.lift_of]
      rfl
    have hψt (t : S) (a : Fin n → ℤ) :
        (Pi.evalAlgHom K (fun _ : S => K) t).comp ψ (MonoidAlgebra.of K Q (q a)) =
          (diagonalCharacter a t.1).val := by
      change ψ (MonoidAlgebra.of K Q (q a)) t = _
      rw [MonoidAlgebra.lift_of]
      rfl
    obtain ⟨J, hJ⟩ := matrixZariski_isClosed_iff.mp hT
    let D : (⊤ : Subgroup (KacMatrixGroup K n)) :=
      ⟨matrixDiagonalEmbedding P d, Subgroup.mem_top _⟩
    have hD : D ∈ T.subgroupOf ⊤ := by
      change D ∈ (T.subgroupOf ⊤ : Set (⊤ : Subgroup (KacMatrixGroup K n)))
      rw [hJ]
      intro p hp
      change eval (matrixPairEntries (matrixDiagonalEmbedding P d)) p = 0
      have hz : ψ (φ p) = 0 := by
        funext t
        let A : (⊤ : Subgroup (KacMatrixGroup K n)) :=
          ⟨matrixDiagonalEmbedding P t.1, Subgroup.mem_top _⟩
        have hA : A ∈ T.subgroupOf ⊤ := t.2
        have hz' : matrixPairEntries A.1 ∈ zeroLocus K J := (Set.ext_iff.mp hJ A).mp hA
        exact (eval_phi _ (hψt t) p).trans (hz' p hp)
      rw [← eval_phi _ hψd p, hψ (hz.trans (map_zero ψ).symm), map_zero]
    exact hD

/-- A torus in matrix coordinates is a closed irreducible subgroup that
becomes diagonal after a change of basis. -/
structure IsMatrixTorus {K : Type} [Field K] {n : ℕ}
    (T : Subgroup (KacMatrixGroup K n)) : Prop where
  closed : MatrixZariskiClosed T
  irreducible : @IsIrreducible T (matrixZariski T) Set.univ
  diagonal : ∃ P, T ≤ (matrixDiagonalEmbedding P).range

theorem matrixZariskiClosed_of_isAlgebraic {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (KacMatrixGroup K n)}
    (hG : S_mo_289073.IsAlgebraicSubgroup K n G) : MatrixZariskiClosed G := by
  obtain ⟨E, hE⟩ := hG
  let f (i : Fin n × Fin n) : MatrixPairIndices n := (false, i)
  apply matrixZariski_isClosed_iff.mpr
  refine ⟨Ideal.span (rename f '' E), ?_⟩
  ext g
  rw [zeroLocus_span]
  change g.1 ∈ G ↔ ∀ p ∈ rename f '' E, eval (matrixPairEntries g.1) p = 0
  rw [hE]
  simp only [Set.forall_mem_image, eval_rename]
  rfl

private noncomputable def matrixConjEntryPolynomial {K : Type} [Field K] {n : ℕ}
    (P : KacMatrixGroup K n) (b : Bool) (i j : Fin n) :
    MvPolynomial (MatrixPairIndices n) K :=
  let Xb : Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K) :=
    fun r s => X (b, r, s)
  let B : Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K) :=
    P.val.map C * Xb * P.inv.map C
  B i j

private theorem eval_matrixConjEntryPolynomial {K : Type} [Field K] {n : ℕ}
    (P g : KacMatrixGroup K n) (b : Bool) (i j : Fin n) :
    eval (matrixPairEntries g) (matrixConjEntryPolynomial P b i j) =
      (P.val * (if b then g.inv else g.val) * P.inv) i j := by
  change ((P.val.map C * pairVariables K n b * P.inv.map C).map (eval (matrixPairEntries g))) i j = _
  rw [Matrix.map_mul, Matrix.map_mul, eval_pairVariables, eval_matrix_C, eval_matrix_C]
  cases b <;> rfl

theorem matrixZariskiClosed_matrixDiagonalEmbedding_range {K : Type} [Field K] {n : ℕ}
    (P : KacMatrixGroup K n) :
    MatrixZariskiClosed (matrixDiagonalEmbedding P).range := by
  apply matrixZariski_isClosed_iff.mpr
  refine ⟨Ideal.span {p | ∃ i j : Fin n, i ≠ j ∧ p = matrixConjEntryPolynomial P⁻¹ false i j}, ?_⟩
  ext g
  rw [zeroLocus_span]
  change g.1 ∈ (matrixDiagonalEmbedding P).range ↔ _
  rw [mem_matrixDiagonalEmbedding_range_iff]
  constructor
  · intro h p hp
    obtain ⟨i, j, hij, rfl⟩ := hp
    exact (eval_matrixConjEntryPolynomial P⁻¹ g.1 false i j).trans (h i j hij)
  · intro h i j hij
    exact (eval_matrixConjEntryPolynomial P⁻¹ g.1 false i j).symm.trans
      (h _ ⟨i, j, hij, rfl⟩)

private theorem matrixDiagonalEmbedding_cancel_conj {K : Type} [Field K] {n : ℕ}
    (P : KacMatrixGroup K n) (d : Fin n → Kˣ) :
    P⁻¹ * matrixDiagonalEmbedding P d * P = diagonalMatrixUnits d := by
  change P⁻¹ * (P * diagonalMatrixUnits d * P⁻¹) * P = diagonalMatrixUnits d
  simp [mul_assoc]

private noncomputable def diagonalCharacterPolynomial {K : Type} [Field K] {n : ℕ}
    (P : KacMatrixGroup K n) (a : Fin n → ℤ) :
    MvPolynomial (MatrixPairIndices n) K :=
  ∏ i, match a i with
    | .ofNat m => matrixConjEntryPolynomial P⁻¹ false i i ^ m
    | .negSucc m => matrixConjEntryPolynomial P⁻¹ true i i ^ (m + 1)

private theorem eval_diagonalCharacterPolynomial {K : Type} [Field K] {n : ℕ}
    (P : KacMatrixGroup K n) (a : Fin n → ℤ) (d : Fin n → Kˣ) :
    eval (matrixPairEntries (matrixDiagonalEmbedding P d)) (diagonalCharacterPolynomial P a) =
      (diagonalCharacter a d).val := by
  have hf (i : Fin n) : eval (matrixPairEntries (matrixDiagonalEmbedding P d))
      (matrixConjEntryPolynomial P⁻¹ false i i) = (d i).val := by
    rw [eval_matrixConjEntryPolynomial]
    change (P⁻¹ * matrixDiagonalEmbedding P d * P).val i i = _
    rw [matrixDiagonalEmbedding_cancel_conj]
    exact Matrix.diagonal_apply_eq _ _
  have ht (i : Fin n) : eval (matrixPairEntries (matrixDiagonalEmbedding P d))
      (matrixConjEntryPolynomial P⁻¹ true i i) = (d i).inv := by
    rw [eval_matrixConjEntryPolynomial]
    change (P⁻¹ * (matrixDiagonalEmbedding P d)⁻¹ * P).val i i = _
    rw [← map_inv, matrixDiagonalEmbedding_cancel_conj]
    exact Matrix.diagonal_apply_eq _ _
  simp only [diagonalCharacterPolynomial, map_prod]
  change (∏ i, eval _ _) = Units.coeHom K (∏ i, d i ^ a i)
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases a i with
  | ofNat m => simp only [map_pow, hf, Units.coeHom_apply]
               rfl
  | negSucc m => simp only [map_pow, ht, zpow_negSucc, ← inv_pow, Units.coeHom_apply]
                 rfl

/-- Finite-range regular functions on an irreducible matrix group are constant. -/
private theorem eq_constant_of_finite_polynomial_image {K : Type} [Field K] {n : ℕ}
    {T : Subgroup (KacMatrixGroup K n)}
    (hT : @IsIrreducible T (matrixZariski T) Set.univ)
    (p : MvPolynomial (MatrixPairIndices n) K) (s : Finset K)
    (hs : ∀ t : T, eval (matrixPairEntries t.1) p ∈ s) :
    ∀ t : T, eval (matrixPairEntries t.1) p = eval (matrixPairEntries (1 : T).1) p := by
  classical
  let I := vanishingIdeal K (matrixPairLocus T)
  have hprime : I.IsPrime := by
    have hh := matrixZariski_irreducible_iff.mp hT
    rwa [Set.image_univ] at hh
  let : I.IsPrime := hprime
  have hprod : ∏ c ∈ s, (p - C c) ∈ I := by
    rintro _ ⟨t, rfl⟩
    rw [map_prod]
    exact Finset.prod_eq_zero (hs t) (by simp)
  obtain ⟨c, _, hc⟩ := (Ideal.IsPrime.prod_mem_iff (p := I)).mp hprod
  have he (t : T) : eval (matrixPairEntries t.1) p = c := by
    have hh := hc (matrixPairEntries t.1) ⟨t, rfl⟩
    simpa [map_sub, sub_eq_zero] using hh
  exact fun t => (he t).trans (he 1).symm

/-- The diagonal character lattice of a torus has torsion-free quotient. -/
theorem diagonalRelations_saturated_of_isMatrixTorus {K : Type} [Field K] {n : ℕ}
    {T : Subgroup (KacMatrixGroup K n)}
    (hT : IsMatrixTorus T) (P : KacMatrixGroup K n)
    (hP : T ≤ (matrixDiagonalEmbedding P).range) (m : ℤ) (hm : m ≠ 0) (a : Fin n → ℤ)
    (ha : m • a ∈ diagonalRelations (T.comap (matrixDiagonalEmbedding P))) :
    a ∈ diagonalRelations (T.comap (matrixDiagonalEmbedding P)) := by
  have hp (d : Fin n → Kˣ) (hd : matrixDiagonalEmbedding P d ∈ T) :
      diagonalCharacter a d ^ m.natAbs = 1 := by
    apply pow_natAbs_eq_one.mpr
    have he := (mem_diagonalRelations_iff _).mp ha d hd
    have hh := (diagonalCharacterAt d).map_smul m a
    change diagonalCharacter (m • a) d = _ at he
    change diagonalCharacter (m • a) d = diagonalCharacter a d ^ m at hh
    exact hh.symm.trans he
  let p := diagonalCharacterPolynomial P a
  let s := Polynomial.nthRootsFinset m.natAbs (1 : K)
  have hs (t : T) : eval (matrixPairEntries t.1) p ∈ s := by
    obtain ⟨d, hd⟩ := hP t.2
    rw [← hd, eval_diagonalCharacterPolynomial]
    exact (Polynomial.mem_nthRootsFinset (Int.natAbs_pos.mpr hm) (1 : K)).mpr
      (by simpa using congrArg Units.val (hp d (hd.symm ▸ t.2)))
  apply (mem_diagonalRelations_iff a).mpr
  intro d hd
  have h := eq_constant_of_finite_polynomial_image hT.irreducible p s hs
    (⟨matrixDiagonalEmbedding P d, hd⟩ : T)
  change eval (matrixPairEntries (matrixDiagonalEmbedding P d)) p =
    eval (matrixPairEntries (1 : KacMatrixGroup K n)) p at h
  rw [← (matrixDiagonalEmbedding P).map_one, eval_diagonalCharacterPolynomial,
    eval_diagonalCharacterPolynomial, map_one] at h
  exact Units.ext h

theorem matrixCocharacter_eq_matrixDiagonalEmbedding {K : Type} [Field K] {n : ℕ}
    (P : KacMatrixGroup K n) (a : Fin n → ℤ) (t : Kˣ) :
    matrixCocharacter P a t = matrixDiagonalEmbedding P (fun i => t ^ a i) :=
  Units.ext (matrixCocharacter_val P a t)

/-- A nontrivial matrix torus contains a nontrivial cocharacter. -/
theorem exists_nontrivial_matrixCocharacter_of_isMatrixTorus {K : Type} [Field K] {n : ℕ}
    {T : Subgroup (KacMatrixGroup K n)}
    (hT : IsMatrixTorus T) (hne : T ≠ ⊥) :
    ∃ (P : KacMatrixGroup K n) (a : Fin n → ℤ),
      a ≠ 0 ∧ ∀ t, matrixCocharacter P a t ∈ T := by
  classical
  obtain ⟨P, hP⟩ := hT.diagonal
  let S := T.comap (matrixDiagonalEmbedding P)
  let L := diagonalRelations S
  let Q := (Fin n → ℤ) ⧸ L
  let : Module.IsTorsionFree ℤ Q := Module.IsTorsionFree.of_smul_eq_zero (by
    intro m x hx
    by_cases hm : m = 0
    · exact Or.inl hm
    · right
      obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective L x
      have hh : L.mkQ (m • e) = 0 := (map_smul L.mkQ m e).trans hx
      exact (Submodule.Quotient.mk_eq_zero L).mpr
        (diagonalRelations_saturated_of_isMatrixTorus hT P hP m hm e
          ((Submodule.Quotient.mk_eq_zero L).mp hh)))
  obtain ⟨r, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Q)
  have hex : ∃ (j : Fin r) (i : Fin n), b.repr (L.mkQ (Pi.single i 1)) j ≠ 0 := by
    by_contra! h
    apply hne
    apply eq_bot_iff.mpr
    intro g hg
    obtain ⟨d, rfl⟩ := hP hg
    have hd : L ≤ LinearMap.ker (diagonalCharacterAt d) := fun e he =>
      (mem_diagonalRelations_iff e).mp he d hg
    let l := L.liftQ (diagonalCharacterAt d) hd
    have hq (i : Fin n) : L.mkQ (Pi.single i 1) = 0 := by
      apply b.repr.injective
      ext j
      simpa only [map_zero, Finsupp.zero_apply] using h j i
    have he (i : Fin n) : d i = 1 := by
      have hi := congrArg l (hq i)
      rw [map_zero] at hi
      change Additive.ofMul (diagonalCharacter (Pi.single i 1) d) = 0 at hi
      rw [diagonalCharacter_single, zpow_one] at hi
      exact hi
    rw [show d = 1 from funext he, map_one]
    exact Subgroup.one_mem _
  obtain ⟨j, i, hij⟩ := hex
  let a (i : Fin n) : ℤ := b.repr (L.mkQ (Pi.single i 1)) j
  refine ⟨P, a, fun h => hij (congrFun h i), fun t => ?_⟩
  rw [matrixCocharacter_eq_matrixDiagonalEmbedding]
  apply (mem_matrixDiagonalEmbedding_comap_iff_relations P T hT.closed _).mpr
  let l : (Fin n → ℤ) →ₗ[ℤ] Additive Kˣ :=
    (LinearMap.toSpanSingleton ℤ _ (Additive.ofMul t)).comp ((b.coord j).comp L.mkQ)
  have hl : diagonalCharacterAt (fun i => t ^ a i) = l := by
    apply (Pi.basisFun ℤ (Fin n)).ext
    intro i
    rw [Pi.basisFun_apply]
    change Additive.ofMul (diagonalCharacter (Pi.single i 1) (fun i => t ^ a i)) =
      Additive.ofMul (t ^ a i)
    rw [diagonalCharacter_single, zpow_one]
  intro e he
  change diagonalCharacterAt (fun i => t ^ a i) e = 0
  rw [hl]
  have he' : L.mkQ e = 0 := (Submodule.Quotient.mk_eq_zero L).mpr he
  simp [l, he']

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial

/-- The irreducibility condition in the torus definition can be checked in
the ambient matrix group. -/
theorem matrixZariski_irreducible_subgroupOf_top_iff {K : Type} [Field K] {n : ℕ}
    (T : Subgroup (KacMatrixGroup K n)) :
    @IsIrreducible _ (matrixZariski (⊤ : Subgroup (KacMatrixGroup K n)))
      (T.subgroupOf ⊤ : Set (⊤ : Subgroup (KacMatrixGroup K n))) ↔
      @IsIrreducible T (matrixZariski T) Set.univ := by
  rw [matrixZariski_irreducible_iff, matrixZariski_irreducible_iff, Set.image_univ]
  have he : (fun g : (⊤ : Subgroup (KacMatrixGroup K n)) => matrixPairEntries g.1) ''
      (T.subgroupOf ⊤ : Set (⊤ : Subgroup (KacMatrixGroup K n))) =
      matrixPairLocus T := by
    ext x
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g.1, hg⟩, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨⟨g.1, Subgroup.mem_top _⟩, g.2, rfl⟩
  rw [he]
  rfl

theorem matrixZariski_irreducible_univ_iff {K : Type} [Field K] {n : ℕ}
    (T : Subgroup (KacMatrixGroup K n)) :
    @IsIrreducible T (matrixZariski T) Set.univ ↔
      (vanishingIdeal K (matrixPairLocus T)).IsPrime := by
  rw [matrixZariski_irreducible_iff, Set.image_univ]
  rfl

theorem matrixZariski_continuous_inv {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) :
    @Continuous G G (matrixZariski G) (matrixZariski G) Inv.inv := by
  refine continuous_matrixZariski_of_polynomials Inv.inv (fun p => X (!p.1, p.2)) ?_
  rintro g ⟨b, i, j⟩
  rw [eval_X]
  cases b <;> rfl

private noncomputable def matrixSubgroupClosureInTop {K : Type} [Field K] {n : ℕ}
    (S : Subgroup (KacMatrixGroup K n)) :
    Subgroup (⊤ : Subgroup (KacMatrixGroup K n)) := by
  let G : Subgroup (KacMatrixGroup K n) := ⊤
  let : TopologicalSpace G := matrixZariski G
  let : SeparatelyContinuousMul G := matrixZariski_separatelyContinuousMul G
  let A := S.subgroupOf G
  refine { (A.toSubmonoid.topologicalClosure) with inv_mem' := ?_ }
  intro g hg
  exact map_mem_closure (matrixZariski_continuous_inv G) hg (fun _ hx => A.inv_mem hx)

/-- The matrix Zariski closure of a subgroup, viewed as an ambient subgroup. -/
noncomputable def matrixSubgroupClosure {K : Type} [Field K] {n : ℕ}
    (S : Subgroup (KacMatrixGroup K n)) :
    Subgroup (KacMatrixGroup K n) :=
  (matrixSubgroupClosureInTop S).map (⊤ : Subgroup (KacMatrixGroup K n)).subtype

theorem matrixSubgroupClosure_subgroupOf_top {K : Type} [Field K] {n : ℕ}
    (S : Subgroup (KacMatrixGroup K n)) :
    let G : Subgroup (KacMatrixGroup K n) := ⊤
    let : TopologicalSpace G := matrixZariski G
    (matrixSubgroupClosure S).subgroupOf G =
      (@closure G (matrixZariski G) (S.subgroupOf G : Set G)) := by
  intro G _
  change (((matrixSubgroupClosureInTop S).map G.subtype).comap G.subtype : Set G) = _
  rw [Subgroup.comap_map_eq_self_of_injective G.subtype_injective]
  rfl

theorem matrixZariskiClosed_matrixSubgroupClosure {K : Type} [Field K] {n : ℕ}
    (S : Subgroup (KacMatrixGroup K n)) :
    MatrixZariskiClosed (matrixSubgroupClosure S) := by
  dsimp only [MatrixZariskiClosed]
  rw [matrixSubgroupClosure_subgroupOf_top]
  exact @isClosed_closure _ (matrixZariski (⊤ : Subgroup (KacMatrixGroup K n))) _

theorem le_matrixSubgroupClosure {K : Type} [Field K] {n : ℕ}
    (S : Subgroup (KacMatrixGroup K n)) : S ≤ matrixSubgroupClosure S := by
  let G : Subgroup (KacMatrixGroup K n) := ⊤
  let : TopologicalSpace G := matrixZariski G
  intro g hg
  let a : G := ⟨g, Subgroup.mem_top _⟩
  change a ∈ ((matrixSubgroupClosure S).subgroupOf G : Set G)
  rw [matrixSubgroupClosure_subgroupOf_top]
  exact subset_closure (show a ∈ (S.subgroupOf G : Set G) from hg)

theorem matrixSubgroupClosure_le {K : Type} [Field K] {n : ℕ}
    {S T : Subgroup (KacMatrixGroup K n)} (h : S ≤ T)
    (hT : MatrixZariskiClosed T) : matrixSubgroupClosure S ≤ T := by
  let G : Subgroup (KacMatrixGroup K n) := ⊤
  let : TopologicalSpace G := matrixZariski G
  intro g hg
  let a : G := ⟨g, Subgroup.mem_top _⟩
  change a ∈ (T.subgroupOf G : Set G)
  change a ∈ ((matrixSubgroupClosure S).subgroupOf G : Set G) at hg
  rw [matrixSubgroupClosure_subgroupOf_top] at hg
  have hST : (S.subgroupOf G : Set G) ⊆ (T.subgroupOf G : Set G) := fun _ hb => h hb
  exact closure_minimal hST hT hg

/-- The Zariski closure of the image of a matrix cocharacter is a torus. -/
theorem isMatrixTorus_matrixSubgroupClosure_cocharacter_range
    {K : Type} [Field K] [Infinite K] {n : ℕ}
    (P : KacMatrixGroup K n) (a : Fin n → ℤ) :
    IsMatrixTorus (matrixSubgroupClosure (matrixCocharacter P a).range) := by
  let G : Subgroup (KacMatrixGroup K n) := ⊤
  let : TopologicalSpace G := matrixZariski G
  let S := (matrixCocharacter P a).range
  let γ (t : Kˣ) : G := ⟨matrixCocharacter P a t, Subgroup.mem_top _⟩
  refine ⟨matrixZariskiClosed_matrixSubgroupClosure S, ?_, ⟨P, ?_⟩⟩
  · apply (matrixZariski_irreducible_subgroupOf_top_iff _).mp
    rw [matrixSubgroupClosure_subgroupOf_top]
    have he : (S.subgroupOf G : Set G) = Set.range γ := by
      ext g
      constructor
      · rintro ⟨t, ht⟩
        exact ⟨t, Subtype.ext ht⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, rfl⟩
    rw [he]
    exact (isIrreducible_matrixCocharacter_range P a (fun _ => Subgroup.mem_top _)).closure
  · apply matrixSubgroupClosure_le _ (matrixZariskiClosed_matrixDiagonalEmbedding_range P)
    rintro - ⟨t, rfl⟩
    exact ⟨fun i => t ^ a i, (matrixCocharacter_eq_matrixDiagonalEmbedding P a t).symm⟩

theorem matrixCocharacter_range_ne_bot {K : Type} [Field K] [Infinite K] {n : ℕ}
    (P : KacMatrixGroup K n) (a : Fin n → ℤ) (ha : a ≠ 0) :
    (matrixCocharacter P a).range ≠ ⊥ := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  obtain ⟨t, ht⟩ := exists_zpow_ne_one K hi
  intro h
  have he : matrixCocharacter P a t = 1 := by
    have hm : matrixCocharacter P a t ∈ (matrixCocharacter P a).range := ⟨t, rfl⟩
    exact Subgroup.mem_bot.mp (h ▸ hm)
  rw [matrixCocharacter_eq_matrixDiagonalEmbedding, ← (matrixDiagonalEmbedding P).map_one] at he
  exact ht (congrFun (matrixDiagonalEmbedding_injective P he) i)

/-- The formal quasifree predicate is equivalent to triviality of every torus
in the stabilizer. -/
theorem isQuasifree_iff_all_matrixTori_trivial {K : Type} [Field K] [Infinite K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) (dual : Bool) (x : Fin n → K)
    (hG : MatrixZariskiClosed (coordinateStabilizer G dual x)) :
    S_mo_289073.IsQuasifree G (coordinateAction dual) x ↔
      ∀ T ≤ coordinateStabilizer G dual x, IsMatrixTorus T → T = ⊥ := by
  constructor
  · intro h T hT htor
    by_contra hne
    obtain ⟨P, a, ha, hc⟩ := exists_nontrivial_matrixCocharacter_of_isMatrixTorus htor hne
    refine h ⟨P, a, ha, fun t => ?_⟩
    have ht := hT (hc t)
    exact ⟨matrixCocharacter P a t, ht.1, matrixCocharacter_val P a t, ht.2⟩
  · rintro h ⟨P, a, ha, hc⟩
    let S := (matrixCocharacter P a).range
    have hS : S ≤ coordinateStabilizer G dual x := by
      rintro - ⟨t, rfl⟩
      obtain ⟨g, hg, he, hf⟩ := hc t
      have hh : g = matrixCocharacter P a t :=
        Units.ext (he.trans (matrixCocharacter_val P a t).symm)
      exact hh ▸ And.intro hg hf
    have he := h (matrixSubgroupClosure S) (matrixSubgroupClosure_le hS hG)
      (isMatrixTorus_matrixSubgroupClosure_cocharacter_range P a)
    exact matrixCocharacter_range_ne_bot P a ha
      (eq_bot_iff.mpr (he ▸ le_matrixSubgroupClosure S))

/-- A strictly larger matrix subgroup has a strictly smaller vanishing ideal
when the smaller subgroup is closed. -/
theorem matrixPairLocus_vanishingIdeal_lt_of_lt {K : Type} [Field K] {n : ℕ}
    {H J : Subgroup (KacMatrixGroup K n)} (hH : MatrixZariskiClosed H)
    (hlt : H < J) :
    vanishingIdeal K (matrixPairLocus J) < vanishingIdeal K (matrixPairLocus H) := by
  apply lt_of_le_not_ge
  · apply vanishingIdeal_anti_mono
    rintro - ⟨g, rfl⟩
    exact ⟨⟨g.1, hlt.le g.2⟩, rfl⟩
  · intro hn
    obtain ⟨I, hI⟩ := matrixZariski_isClosed_iff.mp hH
    apply hlt.not_ge
    intro g hg
    let a : (⊤ : Subgroup (KacMatrixGroup K n)) :=
      ⟨g, Subgroup.mem_top _⟩
    change a ∈ (H.subgroupOf ⊤ : Set (⊤ : Subgroup (KacMatrixGroup K n)))
    rw [hI]
    intro f hf
    have hh : f ∈ vanishingIdeal K (matrixPairLocus H) := by
      rintro - ⟨b, rfl⟩
      let c : (⊤ : Subgroup (KacMatrixGroup K n)) :=
        ⟨b.1, Subgroup.mem_top _⟩
      have hb : c ∈ (H.subgroupOf ⊤ : Set (⊤ : Subgroup (KacMatrixGroup K n))) := b.2
      rw [hI] at hb
      exact hb f hf
    exact (hn hh) _ ⟨⟨g, hg⟩, rfl⟩

private def matrixSubgroupPrime {K : Type} [Field K] {n : ℕ}
    (T : Subgroup (KacMatrixGroup K n))
    (hT : @IsIrreducible T (matrixZariski T) Set.univ) :
    PrimeSpectrum (MvPolynomial (MatrixPairIndices n) K) :=
  ⟨vanishingIdeal K (matrixPairLocus T), (matrixZariski_irreducible_univ_iff T).mp hT⟩

/-- A natural-valued dimension measure for an irreducible matrix subgroup. -/
noncomputable def matrixSubgroupCoheight {K : Type} [Field K] {n : ℕ}
    (T : Subgroup (KacMatrixGroup K n))
    (hT : @IsIrreducible T (matrixZariski T) Set.univ) : ℕ :=
  (Order.coheight (matrixSubgroupPrime T hT)).toNat

private theorem matrixSubgroupPrime_coheight_bound {K : Type} [Field K] {n : ℕ}
    (p : PrimeSpectrum (MvPolynomial (MatrixPairIndices n) K)) :
    Order.coheight p ≤ (Nat.card (MatrixPairIndices n) : ℕ∞) := by
  have hh := Order.coheight_le_krullDim p
  change ((Order.coheight p : ℕ∞) : WithBot ℕ∞) ≤
    ringKrullDim (MvPolynomial (MatrixPairIndices n) K) at hh
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add] at hh
  exact WithBot.coe_le_coe.mp hh

theorem matrixSubgroupCoheight_le {K : Type} [Field K] {n : ℕ}
    (T : Subgroup (KacMatrixGroup K n))
    (hT : @IsIrreducible T (matrixZariski T) Set.univ) :
    matrixSubgroupCoheight T hT ≤ Nat.card (MatrixPairIndices n) :=
  (ENat.toNat_le_toNat (matrixSubgroupPrime_coheight_bound (matrixSubgroupPrime T hT))
    (ENat.natCast_lt_top _).ne).trans_eq (ENat.toNat_natCast _)

theorem matrixSubgroupCoheight_lt_of_lt {K : Type} [Field K] {n : ℕ}
    {H J : Subgroup (KacMatrixGroup K n)} (hH : MatrixZariskiClosed H)
    (hH' : @IsIrreducible H (matrixZariski H) Set.univ)
    (hJ' : @IsIrreducible J (matrixZariski J) Set.univ) (hlt : H < J) :
    matrixSubgroupCoheight H hH' < matrixSubgroupCoheight J hJ' := by
  let p := matrixSubgroupPrime H hH'
  let q := matrixSubgroupPrime J hJ'
  have hp : Order.coheight p ≠ ⊤ := ne_of_lt
    ((matrixSubgroupPrime_coheight_bound p).trans_lt (ENat.natCast_lt_top _))
  have hq : Order.coheight q ≠ ⊤ := ne_of_lt
    ((matrixSubgroupPrime_coheight_bound q).trans_lt (ENat.natCast_lt_top _))
  have he : Order.coheight p < Order.coheight q :=
    Order.coheight_strictAnti (show q < p from matrixPairLocus_vanishingIdeal_lt_of_lt hH hlt) hp.lt_top
  change (Order.coheight p).toNat < (Order.coheight q).toNat
  rw [← ENat.natCast_lt_natCast, ENat.natCast_toNat hp, ENat.natCast_toNat hq]
  exact he

/-- Maximality among matrix tori contained in a given subgroup. -/
def IsMatrixMaximalTorus {K : Type} [Field K] {n : ℕ}
    (G T : Subgroup (KacMatrixGroup K n)) : Prop :=
  T ≤ G ∧ IsMatrixTorus T ∧ ∀ U ≤ G, IsMatrixTorus U → T ≤ U → U = T

/-- Any torus in a matrix subgroup is contained in a maximal torus. -/
theorem exists_matrixMaximalTorus_containing {K : Type} [Field K] {n : ℕ}
    {G S : Subgroup (KacMatrixGroup K n)}
    (hS : IsMatrixTorus S) (hle : S ≤ G) :
    ∃ T, IsMatrixMaximalTorus G T ∧ S ≤ T := by
  let X := {T : Subgroup (KacMatrixGroup K n) // S ≤ T ∧ T ≤ G ∧ IsMatrixTorus T}
  let d (T : X) := matrixSubgroupCoheight T.1 T.2.2.2.irreducible
  have hfinite : (d '' Set.univ).Finite := (Set.finite_Iic (Nat.card (MatrixPairIndices n))).subset (by
    rintro _ ⟨T, _, rfl⟩
    exact matrixSubgroupCoheight_le T.1 T.2.2.2.irreducible)
  obtain ⟨T, _, hT⟩ := Set.Finite.exists_maximalFor' d Set.univ hfinite
    ⟨⟨S, le_rfl, hle, hS⟩, Set.mem_univ _⟩
  refine ⟨T.1, ⟨T.2.2.1, T.2.2.2, ?_⟩, T.2.1⟩
  intro U hU hUt hTU
  by_contra hne
  let U' : X := ⟨U, T.2.1.trans hTU, hU, hUt⟩
  have hlt : d T < d U' := matrixSubgroupCoheight_lt_of_lt T.2.2.2.closed
    T.2.2.2.irreducible hUt.irreducible (lt_of_le_of_ne hTU (Ne.symm hne))
  exact (not_le_of_gt hlt) (hT (Set.mem_univ U') hlt.le)

theorem isMatrixTorus_bot {K : Type} [Field K] {n : ℕ} :
    IsMatrixTorus (⊥ : Subgroup (KacMatrixGroup K n)) := by
  refine ⟨?_, ?_, ⟨1, bot_le⟩⟩
  · apply matrixZariskiClosed_of_isAlgebraic
    refine ⟨Set.range (fun p : Fin n × Fin n => X p - C ((1 : Matrix (Fin n) (Fin n) K) p.1 p.2)), ?_⟩
    intro g
    simp only [Subgroup.mem_bot, Set.forall_mem_range, map_sub, eval_X, eval_C, sub_eq_zero]
    exact ⟨fun h p => by simp [h], fun h => Units.ext (Matrix.ext fun i j => h (i,j))⟩
  · let T := (⊥ : Subgroup (KacMatrixGroup K n))
    let : TopologicalSpace T := matrixZariski T
    have he : (Set.univ : Set T) = {1} := by
      ext g
      simp only [Set.mem_univ, Set.mem_singleton_iff, true_iff]
      exact Subtype.ext (Subgroup.mem_bot.mp g.2)
    rw [he]
    exact isIrreducible_singleton

theorem exists_matrixMaximalTorus {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) :
    ∃ T, IsMatrixMaximalTorus G T := by
  obtain ⟨T, hT, _⟩ := exists_matrixMaximalTorus_containing isMatrixTorus_bot (bot_le (a := G))
  exact ⟨T, hT⟩

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial
open scoped Pointwise

/-- A finite-order matrix of order prime to the characteristic is semisimple. -/
theorem isSemisimple_mulVecLin_of_primeToOrder {K : Type} [Field K] {p n : ℕ} [CharP K p]
    (g : KacMatrixGroup K n) (h : p.Coprime (orderOf g)) (hp : p.Prime) :
    Module.End.IsSemisimple (g.val.mulVecLin : Module.End K (Fin n → K)) := by
  have hd : ¬ p ∣ orderOf g := (hp.coprime_iff_not_dvd).mp h
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C' p (orderOf g) (1 : K) hd one_ne_zero).squarefree
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
  have he := congrArg (fun g : KacMatrixGroup K n => g.val) (pow_orderOf_eq_one g)
  have hm : (g.val : Matrix (Fin n) (Fin n) K) ^ orderOf g = 1 := he
  let e := Matrix.toLinAlgEquiv' (n := Fin n) (R := K)
  change e g.val ^ orderOf g - 1 = 0
  rw [← map_pow e, hm, map_one, sub_self]

/-- A pairwise commuting family of semisimple matrices can be diagonalized
in one basis over an algebraically closed field. -/
theorem exists_matrixDiagonalEmbedding_of_isSemisimple_of_commute
    {K I : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (g : I → KacMatrixGroup K n)
    (hss : ∀ i, Module.End.IsSemisimple ((g i).val.mulVecLin : Module.End K (Fin n → K)))
    (hc : ∀ i j, Commute (g i) (g j)) :
    ∃ P, ∀ i, g i ∈ (matrixDiagonalEmbedding P).range := by
  classical
  let f (i : I) : Module.End K (Fin n → K) := (g i).val.mulVecLin
  have hcomm : Pairwise fun i j => Commute (f i) (f j) := by
    intro i j _
    show (g i).val.mulVecLin ∘ₗ (g j).val.mulVecLin =
      (g j).val.mulVecLin ∘ₗ (g i).val.mulVecLin
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul]
    exact congrArg Matrix.mulVecLin (congrArg Units.val (hc i j).eq)
  have heq (i : I) (a : K) : (f i).maxGenEigenspace a = (f i).eigenspace a :=
    (hss i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace a
  have htop : (⨆ a : I → K, ⨅ i, (f i).eigenspace (a i)) = ⊤ := by
    have hh := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      f hcomm (fun i => Module.End.iSup_maxGenEigenspace_eq_top (f i))
    have hfun (a : I → K) : (fun i => (f i).maxGenEigenspace (a i)) =
      (fun i => (f i).eigenspace (a i)) := funext fun i => heq i (a i)
    simp_rw [hfun] at hh
    exact hh
  let S : Set (Fin n → K) := ⋃ a : I → K, ((⨅ i, (f i).eigenspace (a i)) : Submodule K (Fin n → K))
  have hS : Submodule.span K S = ⊤ := by
    rw [Submodule.span_iUnion]
    simpa only [Submodule.span_eq] using htop
  -- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/Diagonalizable/SimultaneousSimilarity.lean#L480
  obtain ⟨t, htS, htCard, htSpan, htLin⟩ := Submodule.exists_finset_span_eq_linearIndepOn K S
  rw [hS] at htCard htSpan
  have hcard : Fintype.card t = Fintype.card (Fin n) := by
    rw [Fintype.card_coe, htCard, finrank_top, Module.finrank_pi]
  let e : Fin n ≃ t := (Fintype.equivOfCardEq hcard).symm
  let v (j : Fin n) : Fin n → K := e j
  have hv : LinearIndependent K v := htLin.comp e e.injective
  have hvS : Set.range v = (t : Set (Fin n → K)) := by
    ext x
    exact ⟨fun ⟨j, hj⟩ => hj ▸ (e j).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp [v]⟩⟩
  let b := Module.Basis.mk hv (by rw [hvS, htSpan])
  let b₀ := Pi.basisFun K (Fin n)
  let P : KacMatrixGroup K n :=
    ⟨b₀.toMatrix b, b.toMatrix b₀, b₀.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip b₀⟩
  refine ⟨P, fun i => (mem_matrixDiagonalEmbedding_range_iff P (g i)).mpr ?_⟩
  intro j k hjk
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (htS (e k).2)
  have hek : (f i) (b k) = a i • b k := by
    simpa [b, v] using Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp ha i)
  have hcol : ∀ (u : Fin n), P.val.mulVec (Pi.single u 1) = b u := by
    intro u
    ext l
    rw [Matrix.mulVec_single_one]
    simp [P, b₀, Module.Basis.toMatrix_apply]
  have htest : (P⁻¹ * g i * P).val.mulVec (Pi.single k 1) = a i • Pi.single k 1 := by
    change (P.inv * (g i).val * P.val).mulVec _ = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcol]
    change P.inv.mulVec (f i (b k)) = _
    rw [hek, Matrix.mulVec_smul, ← hcol, Matrix.mulVec_mulVec, P.inv_val, Matrix.one_mulVec]
  have hh := congrFun htest j
  rw [Matrix.mulVec_single_one] at hh
  simpa [Pi.single_eq_of_ne hjk] using hh

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/LinearAlgebra/Eigenspace/Semisimple.lean#L58
open Module Polynomial in
private theorem isSemisimple_of_iSup_eigenspace_eq_top {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] {f : End K V}
    (hf : ⨆ μ : K, f.eigenspace μ = ⊤) : f.IsSemisimple := by
  have hinv (μ : K) : f.eigenspace μ ∈ (Algebra.lsmul K K V f).invtSubmodule :=
    f.eigenspace_mem_invtSubmodule μ
  set e := AEval.mapSubmodule K V f
  have hss (μ : K) : IsSemisimpleModule K[X] (e ⟨f.eigenspace μ, hinv μ⟩) := by
    refine (AEval.restrict_equiv_mapSubmodule f _ (hinv μ)).isSemisimpleModule_iff.mp ?_
    have : End.IsSemisimple (f.restrict (f.mem_invtSubmodule_iff_forall_mem_of_mem.mp
        (f.eigenspace_mem_invtSubmodule μ))) := by
      rw [End.restrict_eigenspace, ← Module.algebraMap_end_eq_smul_id,
        ← End.isSemisimple_sub_algebraMap_iff (μ := μ), sub_self]
      exact End.isSemisimple_zero
    exact this
  refine isSemisimpleModule_of_isSemisimpleModule_submodule' hss ?_
  rw [eq_top_iff, ← e.map_top, ← e.le_symm_apply, ← Subtype.coe_le_coe]
  exact hf.ge.trans <| iSup_le fun μ => Subtype.coe_le_coe.2 <| e.le_symm_apply.2 <|
    le_iSup (fun μ => e ⟨_, hinv μ⟩) μ

/-- A matrix which is diagonal in some basis acts semisimply. -/
theorem isSemisimple_of_mem_matrixDiagonalEmbedding {K : Type} [Field K] {n : ℕ}
    (P g : KacMatrixGroup K n) (hg : g ∈ (matrixDiagonalEmbedding P).range) :
    Module.End.IsSemisimple (g.val.mulVecLin : Module.End K (Fin n → K)) := by
  obtain ⟨d, rfl⟩ := hg
  apply isSemisimple_of_iSup_eigenspace_eq_top
  let f : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofLinearMap P.val.mulVecLin P.inv.mulVecLin
      (by rw [← Matrix.mulVecLin_mul, P.val_inv, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, P.inv_val, Matrix.mulVecLin_one])
  let b := (Pi.basisFun K (Fin n)).map f
  apply (Submodule.eq_top_iff_forall_basis_mem b).mpr
  intro i
  apply Submodule.mem_iSup_of_mem (d i).val
  apply Module.End.mem_eigenspace_iff.mpr
  rw [matrixDiagonalEmbedding_val]
  have hb : b i = P.val.mulVec (Pi.single i 1) := by
    simp [b, f, Pi.basisFun_apply]
  rw [hb]
  change (P.val * Matrix.diagonal (fun j => (d j).val) * P.inv).mulVec
    (P.val.mulVec (Pi.single i 1)) = (d i).val • P.val.mulVec (Pi.single i 1)
  have hp : P.inv.mulVec (P.val.mulVec (Pi.single i 1)) = Pi.single i 1 := by
    rw [Matrix.mulVec_mulVec, P.inv_val, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, hp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  congr 1
  ext j
  by_cases h : j = i
  · subst j
    simp [Matrix.mulVec_diagonal]
  · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne h]

private theorem isIrreducible_set_mul {M : Type*} [TopologicalSpace M] [Monoid M]
    [SeparatelyContinuousMul M] {A B : Set M} (hA : IsIrreducible A) (hB : IsIrreducible B) :
    IsIrreducible (A * B) := by
  obtain ⟨a, ha⟩ := hA.nonempty
  obtain ⟨b, hb⟩ := hB.nonempty
  refine ⟨⟨a * b, ⟨a, ha, b, hb, rfl⟩⟩, isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
  intro C D hC hD hcov
  let E (Z : Set M) := ⋂ b ∈ B, (fun a : M => a * b) ⁻¹' Z
  have hE (Z : Set M) (hZ : IsClosed Z) : IsClosed (E Z) := by
    exact isClosed_iInter fun b => isClosed_iInter fun _ => hZ.preimage (continuous_mul_const b)
  have hc : A ⊆ E C ∪ E D := by
    intro x hx
    have hu : B ⊆ (fun b => x * b) ⁻¹' C ∪ (fun b => x * b) ⁻¹' D := by
      intro y hy
      exact hcov (show x * y ∈ A * B from ⟨x, hx, y, hy, rfl⟩)
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hB.isPreirreducible
      _ _ (hC.preimage (continuous_const_mul x)) (hD.preimage (continuous_const_mul x)) hu with h | h
    · exact Or.inl (Set.mem_iInter₂.mpr h)
    · exact Or.inr (Set.mem_iInter₂.mpr h)
  have he (Z : Set M) (hZ : A ⊆ E Z) : A * B ⊆ Z := by
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact Set.mem_iInter₂.mp (hZ hx) y hy
  exact (isPreirreducible_iff_isClosed_union_isClosed.mp hA.isPreirreducible
      _ _ (hE C hC) (hE D hD) hc).imp (he C) (he D)

private theorem commute_of_same_matrixDiagonalEmbedding {K : Type} [Field K] {n : ℕ}
    {P g h : KacMatrixGroup K n}
    (hg : g ∈ (matrixDiagonalEmbedding P).range) (hh : h ∈ (matrixDiagonalEmbedding P).range) :
    Commute g h := by
  obtain ⟨d, rfl⟩ := hg
  obtain ⟨e, rfl⟩ := hh
  exact (Commute.all d e).map (matrixDiagonalEmbedding P)

/-- The closure of the product of two commuting tori is a torus. -/
theorem isMatrixTorus_matrixSubgroupClosure_sup {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    {S T : Subgroup (KacMatrixGroup K n)}
    (hS : IsMatrixTorus S) (hT : IsMatrixTorus T) (hST : ∀ s ∈ S, ∀ t ∈ T, Commute s t) :
    IsMatrixTorus (matrixSubgroupClosure (S ⊔ T)) := by
  let G : Subgroup (KacMatrixGroup K n) := ⊤
  let : TopologicalSpace G := matrixZariski G
  let : SeparatelyContinuousMul G := matrixZariski_separatelyContinuousMul G
  refine ⟨matrixZariskiClosed_matrixSubgroupClosure _, ?_, ?_⟩
  · apply (matrixZariski_irreducible_subgroupOf_top_iff _).mp
    rw [matrixSubgroupClosure_subgroupOf_top]
    have hn : S ≤ Subgroup.normalizer (T : Set (KacMatrixGroup K n)) := by
      apply Subgroup.le_normalizer_iff.mpr
      intro s hs t ht
      rwa [(hST s hs t ht).eq, mul_assoc, mul_inv_cancel, mul_one]
    have he : (((S ⊔ T).subgroupOf G) : Set G) =
        (S.subgroupOf G : Set G) * (T.subgroupOf G : Set G) := by
      ext g
      change g.1 ∈ ((S ⊔ T : Subgroup (KacMatrixGroup K n)) : Set _) ↔ _
      rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ hn]
      constructor
      · rintro ⟨s, hs, t, ht, hg⟩
        exact ⟨⟨s, Subgroup.mem_top _⟩, hs, ⟨t, Subgroup.mem_top _⟩, ht, Subtype.ext hg⟩
      · rintro ⟨s, hs, t, ht, hg⟩
        exact ⟨s.1, hs, t.1, ht, congrArg Subtype.val hg⟩
    rw [he]
    exact (isIrreducible_set_mul ((matrixZariski_irreducible_subgroupOf_top_iff S).mpr hS.irreducible)
      ((matrixZariski_irreducible_subgroupOf_top_iff T).mpr hT.irreducible)).closure
  · obtain ⟨P, hP⟩ := hS.diagonal
    obtain ⟨Q, hQ⟩ := hT.diagonal
    let g : S ⊕ T → KacMatrixGroup K n := Sum.elim Subtype.val Subtype.val
    have hss (i : S ⊕ T) : Module.End.IsSemisimple ((g i).val.mulVecLin :
        Module.End K (Fin n → K)) := by
      cases i with
      | inl s => exact isSemisimple_of_mem_matrixDiagonalEmbedding P s.1 (hP s.2)
      | inr t => exact isSemisimple_of_mem_matrixDiagonalEmbedding Q t.1 (hQ t.2)
    have hc (i j : S ⊕ T) : Commute (g i) (g j) := by
      rcases i with s | t <;> rcases j with s' | t'
      · exact commute_of_same_matrixDiagonalEmbedding (hP s.2) (hP s'.2)
      · exact hST s.1 s.2 t'.1 t'.2
      · exact (hST s'.1 s'.2 t.1 t.2).symm
      · exact commute_of_same_matrixDiagonalEmbedding (hQ t.2) (hQ t'.2)
    obtain ⟨R, hR⟩ := exists_matrixDiagonalEmbedding_of_isSemisimple_of_commute g hss hc
    exact ⟨R, matrixSubgroupClosure_le
      (sup_le (fun s hs => hR (Sum.inl ⟨s, hs⟩)) (fun t ht => hR (Sum.inr ⟨t, ht⟩)))
      (matrixZariskiClosed_matrixDiagonalEmbedding_range R)⟩

/-- Every central torus in a closed group is contained in every maximal torus. -/
theorem le_matrixMaximalTorus_of_central {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    {G S T : Subgroup (KacMatrixGroup K n)}
    (hG : MatrixZariskiClosed G) (hS : IsMatrixTorus S) (hSG : S ≤ G)
    (hT : IsMatrixMaximalTorus G T) (hcent : ∀ s ∈ S, ∀ g ∈ G, Commute s g) : S ≤ T := by
  have hcl := matrixSubgroupClosure_le (sup_le hSG hT.1) hG
  have htor := isMatrixTorus_matrixSubgroupClosure_sup hS hT.2.1
    (fun s hs t ht => hcent s hs t (hT.1 ht))
  have hs : S ≤ matrixSubgroupClosure (S ⊔ T) := le_sup_left.trans (le_matrixSubgroupClosure _)
  have ht : T ≤ matrixSubgroupClosure (S ⊔ T) := le_sup_right.trans (le_matrixSubgroupClosure _)
  rw [hT.2.2 _ hcl htor ht] at hs
  exact hs

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial

theorem matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) :
    MatrixZariskiClosed G ↔
      ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K), matrixPairLocus G = zeroLocus K I := by
  let A : Subgroup (KacMatrixGroup K n) := ⊤
  change @IsClosed A (matrixZariski A) (G.subgroupOf A : Set A) ↔ _
  rw [matrixZariski_isClosed_iff]
  obtain ⟨J, hJ⟩ := matrixPairLocus_isAlgebraic
    (show S_mo_289073.IsAlgebraicSubgroup K n A from ⟨∅, fun g => by simp [A]⟩)
  constructor
  · rintro ⟨I, hI⟩
    refine ⟨I ⊔ J, ?_⟩
    ext x
    have hz : x ∈ zeroLocus K (I ⊔ J) ↔ x ∈ zeroLocus K I ∧ x ∈ zeroLocus K J := by
      constructor
      · intro hx
        have hIle : I ≤ I ⊔ J := le_sup_left
        have hJle : J ≤ I ⊔ J := le_sup_right
        exact ⟨fun f hf => hx f (hIle hf), fun f hf => hx f (hJle hf)⟩
      · rintro ⟨hi, hj⟩ f hf
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
        rw [map_add, hi a ha, hj b hb, add_zero]
    rw [hz, ← hJ]
    constructor
    · rintro ⟨g, rfl⟩
      let a : A := ⟨g.1, Subgroup.mem_top _⟩
      have ha : a ∈ (G.subgroupOf A : Set A) := g.2
      rw [hI] at ha
      exact ⟨ha, ⟨a, rfl⟩⟩
    · rintro ⟨ha, a, rfl⟩
      have hA : a ∈ (G.subgroupOf A : Set A) := (Set.ext_iff.mp hI a).mpr ha
      exact ⟨⟨a.1, hA⟩, rfl⟩
  · rintro ⟨I, hI⟩
    refine ⟨I, ?_⟩
    ext a
    rw [← hI]
    constructor
    · intro ha
      exact ⟨⟨a.1, ha⟩, rfl⟩
    · rintro ⟨g, hg⟩
      have he : g.1 = a.1 := Units.ext (Matrix.ext fun i j => congrFun hg (false, i, j))
      change a.1 ∈ G
      rw [← he]
      exact g.2

theorem matrixZariskiClosed_inf {K : Type} [Field K] {n : ℕ}
    {G H : Subgroup (KacMatrixGroup K n)}
    (hG : MatrixZariskiClosed G) (hH : MatrixZariskiClosed H) :
    MatrixZariskiClosed (G ⊓ H) := by
  let A : Subgroup (KacMatrixGroup K n) := ⊤
  let : TopologicalSpace A := matrixZariski A
  exact IsClosed.inter hG hH

theorem matrixZariskiClosed_centralizer {K : Type} [Field K] {n : ℕ}
    (A : Set (KacMatrixGroup K n)) :
    MatrixZariskiClosed (Subgroup.centralizer A) := by
  have hd : HasEquationsOfDegree (⊤ : Subgroup (KacMatrixGroup K n)) 1 :=
    ⟨∅, by simp, by simp⟩
  obtain ⟨S, _, hS⟩ := hasEquationsOfDegree_inf_centralizer hd le_rfl A
  apply matrixZariskiClosed_of_isAlgebraic
  refine ⟨(S : Set _), fun g => ?_⟩
  rw [← top_inf_eq (Subgroup.centralizer A), hS]
  rfl

theorem matrixZariskiClosed_irreducible_matrixIdentityComponent {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (KacMatrixGroup K n)} (hG : MatrixZariskiClosed G) :
    MatrixZariskiClosed (matrixIdentityComponent G) ∧
      @IsIrreducible _ (matrixZariski (matrixIdentityComponent G)) Set.univ := by
  obtain ⟨hp, hc⟩ := matrixIdentityComponent_matrixPair G
    ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic G).mp hG)
  exact ⟨(matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic _).mpr hc,
    (matrixZariski_irreducible_univ_iff _).mpr hp⟩

theorem le_matrixIdentityComponent_of_irreducible {K : Type} [Field K] {n : ℕ}
    {G T : Subgroup (KacMatrixGroup K n)} (hT : T ≤ G)
    (hi : @IsIrreducible T (matrixZariski T) Set.univ) : T ≤ matrixIdentityComponent G := by
  let : TopologicalSpace T := matrixZariski T
  let : TopologicalSpace G := matrixZariski G
  let f := Subgroup.inclusion hT
  have hf : Continuous f := (matrixZariski_isInducing_inclusion hT).continuous
  have hr : IsIrreducible (Set.range f) := by
    rw [← Set.image_univ]
    exact hi.image f hf.continuousOn
  intro g hg
  refine mem_matrixIdentityComponent_iff.mpr ⟨f ⟨g, hg⟩, ?_, rfl⟩
  exact hr.isConnected.subset_connectedComponent ⟨1, map_one f⟩ ⟨⟨g, hg⟩, rfl⟩

theorem eq_matrixIdentityComponent_of_irreducible {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (KacMatrixGroup K n)}
    (hG : @IsIrreducible G (matrixZariski G) Set.univ) :
    matrixIdentityComponent G = G :=
  (matrixIdentityComponent_le G).antisymm (le_matrixIdentityComponent_of_irreducible le_rfl hG)

theorem isMatrixTorus_commute {K : Type} [Field K] {n : ℕ}
    {T : Subgroup (KacMatrixGroup K n)} (hT : IsMatrixTorus T)
    {g h : KacMatrixGroup K n} (hg : g ∈ T) (hh : h ∈ T) : Commute g h := by
  obtain ⟨P, hP⟩ := hT.diagonal
  obtain ⟨a, rfl⟩ := hP hg
  obtain ⟨b, rfl⟩ := hP hh
  exact (Commute.all a b).map (matrixDiagonalEmbedding P)

/-- A maximal torus is the unique maximal torus of its connected centralizer. -/
theorem isMatrixMaximalTorus_connectedCentralizer_iff {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    {G T U : Subgroup (KacMatrixGroup K n)} (hG : MatrixZariskiClosed G)
    (hT : IsMatrixMaximalTorus G T) :
    IsMatrixMaximalTorus (matrixIdentityComponent (G ⊓ Subgroup.centralizer (T : Set _))) U
      ↔ U = T := by
  let A := KacMatrixGroup K n
  let C : Subgroup A := G ⊓ Subgroup.centralizer (T : Set A)
  let D : Subgroup A := matrixIdentityComponent C
  change IsMatrixMaximalTorus D U ↔ U = T
  have hDC : D ≤ C := matrixIdentityComponent_le C
  have hCG : C ≤ G := inf_le_left
  have hCC : C ≤ Subgroup.centralizer (T : Set A) := inf_le_right
  have hTC : T ≤ C := le_inf hT.1 (fun _t ht =>
    Subgroup.mem_centralizer_iff.mpr fun _s hs => (isMatrixTorus_commute hT.2.1 hs ht).eq)
  have hTD : T ≤ D := le_matrixIdentityComponent_of_irreducible hTC hT.2.1.irreducible
  have hC : MatrixZariskiClosed C := matrixZariskiClosed_inf hG (matrixZariskiClosed_centralizer _)
  have hD : MatrixZariskiClosed D := (matrixZariskiClosed_irreducible_matrixIdentityComponent hC).1
  constructor
  · intro hU
    have hcent : ∀ s ∈ T, ∀ g ∈ D, Commute s g := fun s hs g hg =>
      Subgroup.mem_centralizer_iff.mp (hCC (hDC hg)) s hs
    have hTU : T ≤ U := le_matrixMaximalTorus_of_central hD hT.2.1 hTD hU hcent
    exact hT.2.2 U (hU.1.trans (hDC.trans hCG)) hU.2.1 hTU
  · rintro rfl
    exact ⟨hTD, hT.2.1, fun V hV hV' hTV =>
      hT.2.2 V (hV.trans (hDC.trans hCG)) hV' hTV⟩

private theorem torus_le_connectedCentralizer_of_mem {K : Type} [Field K] {n : ℕ}
    {G T : Subgroup (KacMatrixGroup K n)}
    (hT : IsMatrixTorus T) (hTG : T ≤ G)
    {g : KacMatrixGroup K n} (hg : g ∈ T) :
    T ≤ matrixIdentityComponent (G ⊓ Subgroup.centralizer ({g} : Set _)) := by
  apply le_matrixIdentityComponent_of_irreducible _ hT.irreducible
  refine le_inf hTG fun t ht => Subgroup.mem_centralizer_iff.mpr ?_
  rintro a (rfl : a = g)
  exact (isMatrixTorus_commute hT hg ht).eq

/-- Assuming conjugacy in the connected centralizer, the maximal tori there
are exactly the maximal tori of the original group that contain the element. -/
theorem isMatrixMaximalTorus_connectedCentralizer_singleton_iff
    {K : Type} [Field K] {n : ℕ} {G T : Subgroup (KacMatrixGroup K n)}
    (g : KacMatrixGroup K n)
    (hcover : ∃ U ≤ G, IsMatrixTorus U ∧ g ∈ U)
    (hconj : ∀ U V : Subgroup (KacMatrixGroup K n),
      IsMatrixMaximalTorus (matrixIdentityComponent (G ⊓ Subgroup.centralizer ({g} : Set _))) U →
      IsMatrixMaximalTorus (matrixIdentityComponent (G ⊓ Subgroup.centralizer ({g} : Set _))) V →
      ∃ c ∈ matrixIdentityComponent (G ⊓ Subgroup.centralizer ({g} : Set _)),
        U.map (MulAut.conj c).toMonoidHom = V) :
    IsMatrixMaximalTorus (matrixIdentityComponent (G ⊓ Subgroup.centralizer ({g} : Set _))) T ↔
      IsMatrixMaximalTorus G T ∧ g ∈ T := by
  let C := G ⊓ Subgroup.centralizer ({g} : Set (KacMatrixGroup K n))
  let D := matrixIdentityComponent C
  have hDC : D ≤ C := matrixIdentityComponent_le C
  have hDG : D ≤ G := hDC.trans inf_le_left
  have hmax (U : Subgroup (KacMatrixGroup K n))
      (hU : IsMatrixMaximalTorus G U) (hg : g ∈ U) : IsMatrixMaximalTorus D U := by
    refine ⟨torus_le_connectedCentralizer_of_mem hU.2.1 hU.1 hg, hU.2.1, ?_⟩
    exact fun V hV hVt hUV => hU.2.2 V (hV.trans hDG) hVt hUV
  constructor
  · intro hT
    obtain ⟨U, hU, hUt, hg⟩ := hcover
    obtain ⟨V, hV, hUV⟩ := exists_matrixMaximalTorus_containing hUt hU
    obtain ⟨c, hc, he⟩ := hconj V T (hmax V hV (hUV hg)) hT
    have hgT : g ∈ T := by
      rw [← he]
      refine ⟨g, hUV hg, ?_⟩
      change c * g * c⁻¹ = g
      have hh := Subgroup.mem_centralizer_iff.mp (hDC hc).2 g (Set.mem_singleton g)
      rw [← hh, mul_assoc, mul_inv_cancel, mul_one]
    refine ⟨⟨hT.1.trans hDG, hT.2.1, ?_⟩, hgT⟩
    intro W hW hWt hTW
    exact hT.2.2 W (torus_le_connectedCentralizer_of_mem hWt hW (hTW hgT)) hWt hTW
  · exact fun ⟨hT, hg⟩ => hmax T hT hg

/-- The connected centralizer of a larger torus absorbs a prior centralizer
condition for a contained torus. -/
theorem matrixIdentityComponent_centralizer_inf_of_le {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n))
    {S T : Subgroup (KacMatrixGroup K n)} (hST : S ≤ T) :
    matrixIdentityComponent
        (matrixIdentityComponent (G ⊓ Subgroup.centralizer (S : Set _)) ⊓
          Subgroup.centralizer (T : Set _)) =
      matrixIdentityComponent (G ⊓ Subgroup.centralizer (T : Set _)) := by
  have hC : Subgroup.centralizer (T : Set (KacMatrixGroup K n)) ≤
      Subgroup.centralizer (S : Set (KacMatrixGroup K n)) := by
    apply Subgroup.centralizer_le
    exact fun _ hs => hST hs
  rw [matrixIdentityComponent_inf_eq, inf_assoc, inf_eq_right.mpr hC]

theorem isMatrixMaximalTorus_iff_of_centralizer_intersection {K : Type} [Field K] {n : ℕ}
    {G S T : Subgroup (KacMatrixGroup K n)}
    (hT : IsMatrixTorus T) (hTG : T ≤ G) (hST : S ≤ T) :
    IsMatrixMaximalTorus (matrixIdentityComponent (G ⊓ Subgroup.centralizer (S : Set _))) T ↔
      IsMatrixMaximalTorus G T := by
  let C := G ⊓ Subgroup.centralizer (S : Set (KacMatrixGroup K n))
  let D := matrixIdentityComponent C
  have hDC : D ≤ C := matrixIdentityComponent_le C
  have hDG : D ≤ G := hDC.trans inf_le_left
  have aux {U : Subgroup (KacMatrixGroup K n)} (hU : IsMatrixTorus U)
      (hUG : U ≤ G) (hSU : S ≤ U) : U ≤ D := by
    apply le_matrixIdentityComponent_of_irreducible _ hU.irreducible
    refine le_inf hUG fun u hu => Subgroup.mem_centralizer_iff.mpr ?_
    exact fun s hs => (isMatrixTorus_commute hU (hSU hs) hu).eq
  constructor
  · intro h
    exact ⟨hTG, hT, fun U hUG hU hTU => h.2.2 U (aux hU hUG (hST.trans hTU)) hU hTU⟩
  · intro h
    exact ⟨aux hT hTG hST, hT, fun U hUD hU hTU => h.2.2 U (hUD.trans hDG) hU hTU⟩

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

theorem coprime_orderOf_of_mem_matrixDiagonalEmbedding {K : Type} [Field K] {p n : ℕ}
    [CharP K p] (hp : p.Prime) (P g : KacMatrixGroup K n)
    (hfin : IsOfFinOrder g) (hg : g ∈ (matrixDiagonalEmbedding P).range) :
    p.Coprime (orderOf g) := by
  let : Fact p.Prime := ⟨hp⟩
  apply hp.coprime_iff_not_dvd.mpr
  rintro ⟨m, hm⟩
  have hgpow : (g ^ m) ^ p = 1 := by
    rw [← pow_mul, mul_comm m, ← hm, pow_orderOf_eq_one]
  have hconj : g ^ m = 1 := by
    obtain ⟨a, rfl⟩ := hg
    rw [← map_pow, ← map_pow, ← (matrixDiagonalEmbedding P).map_one] at hgpow
    have ha := matrixDiagonalEmbedding_injective P hgpow
    have hb : a ^ m = 1 := by
      funext i
      apply Units.ext
      apply frobenius_inj K p
      change ((a i).val ^ m) ^ p = (1 : K) ^ p
      have hi := congrArg Units.val (congrFun ha i)
      change ((a i ^ m) ^ p).val = (1 : K) at hi
      simpa only [Units.val_pow_eq_pow_val, one_pow] using hi
    rw [← map_pow, hb, map_one]
  have hle := Nat.le_of_dvd (show 0 < m by
    have hpos := hfin.orderOf_pos
    rw [hm] at hpos
    exact Nat.pos_of_mul_pos_left hpos) (orderOf_dvd_of_pow_eq_one hconj)
  have hmpos : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hfin.orderOf_pos)
  rw [hm] at hle
  exact (not_lt_of_ge hle) (by
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hmpos)

theorem coprime_orderOf_of_mem_matrixTorus {K : Type} [Field K] {p n : ℕ}
    [CharP K p] (hp : p.Prime) {T : Subgroup (KacMatrixGroup K n)}
    (hT : IsMatrixTorus T) {g : KacMatrixGroup K n} (hfin : IsOfFinOrder g)
    (hg : g ∈ T) : p.Coprime (orderOf g) := by
  obtain ⟨P, hP⟩ := hT.diagonal
  exact coprime_orderOf_of_mem_matrixDiagonalEmbedding hp P g hfin (hP hg)

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3.Lang

open MulAction
open scoped BigOperators

/-- A transitive Frobenius-compatible action has a rational base point. With
a suitable kernel in its stabilizer, Lang's fixed-coset mass counts its
fixed points with their conjugated fixed-kernel weights. -/
theorem finite_and_card_fixed_conjugate_kernel_of_transitive
    {H X : Type*} [Group H] [MulAction H X] [Nonempty X]
    (F : H →* H) (σ : X → X) (hσ : ∀ h x, σ (h • x) = F h • σ x)
    (htrans : ∀ x y : X, y ∈ orbit H x)
    (hLang : Function.Surjective fun h : H => h * (F h)⁻¹)
    (U : X → Subgroup H)
    (hU : ∀ (g : H) (x : X), (U x).map (MulAut.conj g).toMonoidHom = U (g • x))
    (hN : ∀ x, U x ≤ stabilizer H x)
    (hnormal : ∀ x, ((U x).subgroupOf (stabilizer H x)).Normal)
    (hfinite : ∀ x, Finite (stabilizer H x ⧸ (U x).subgroupOf (stabilizer H x)))
    (hker : ∀ x, σ x = x → ∀ n ∈ U x, F n ∈ U x)
    (hLangKer : ∀ x, σ x = x → ∀ (j : stabilizer H x) (a : U x),
      ∃ n : U x, (n : H) * ((j : H) * F (n : H) * (j : H)⁻¹)⁻¹ = (a : H))
    [Finite {h : H // F h = h}] :
    Finite {x : X // σ x = x} ∧
      Nat.card (Σ x : {x : X // σ x = x}, {u : U x.1 // F (u : H) = (u : H)}) =
        Nat.card {h : H // F h = h} := by
  classical
  obtain ⟨x, _, hx⟩ := exists_fixed_in_orbit F σ hσ hLang (Classical.choice ‹Nonempty X›)
    (htrans _ _)
  let S := stabilizer H x
  let N := (U x).subgroupOf S
  let : N.Normal := hnormal x
  let A := S ⧸ N
  let : Finite A := hfinite x
  let : Fintype A := Fintype.ofFinite A
  let π : S →* A := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk_surjective
  have hπker (s : S) : s ∈ π.ker ↔ s.1 ∈ U x := by
    change (QuotientGroup.mk s : S ⧸ N) = 1 ↔ s.1 ∈ U x
    rw [QuotientGroup.eq_one_iff]
    rfl
  have hS : ∀ s ∈ S, F s ∈ S := by
    intro s hs
    change s • x = x at hs
    change F s • x = x
    simpa only [hσ, hx] using congrArg σ hs
  have hker' (n : π.ker) : ∃ t : π.ker, (t : H) = F (n : H) :=
    ⟨⟨⟨F (n : H), hS _ (n : S).2⟩,
      (hπker _).mpr (hker x hx _ ((hπker _).mp n.2))⟩, rfl⟩
  have hLangKer' (j : S) (a : π.ker) : ∃ n : π.ker,
      (n : H) * ((j : H) * F (n : H) * (j : H)⁻¹)⁻¹ = (a : H) := by
    obtain ⟨n, hn⟩ := hLangKer x hx j ⟨a, (hπker _).mp a.2⟩
    exact ⟨⟨⟨n, hN x n.2⟩, (hπker _).mpr n.2⟩, hn⟩
  obtain ⟨hfin, hmass⟩ :=
    finite_and_card_fixedConjugateKernel S π hπ F hS hker' hLang hLangKer'
  let Q := {q : H ⧸ S // frobCosets S F hS q = q}
  let E : (H ⧸ S) ≃ X := (orbitEquivQuotientStabilizer H x).symm.trans
    (Equiv.Set.univ X |>.symm.trans (Equiv.setCongr (Set.eq_univ_of_forall (htrans x))).symm).symm
  have he (q : H ⧸ S) : E q = q.out • x := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    exact orbitEquivQuotientStabilizer_symm_apply H x q.out
  have heF (q : H ⧸ S) : E (frobCosets S F hS q) = σ (E q) := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change F g • x = σ (g • x)
    rw [hσ, hx]
  let e : Q ≃ {x : X // σ x = x} := E.subtypeEquiv fun q => by
    rw [← heF]
    exact ⟨congrArg E, fun h => E.injective h⟩
  refine ⟨Finite.of_equiv Q e, ?_⟩
  have he' (q : Q) : (e q).1 = q.1.out • x := he q.1
  have ef (q : Q) : fixedConjugateKernel π F q.1.out ≃
      {u : U (e q).1 // F (u : H) = (u : H)} := by
    let g := q.1.out
    have hEq : (U x).map (MulAut.conj g).toMonoidHom = U (e q).1 := by
      rw [he']
      exact hU g x
    refine Equiv.ofBijective (fun u => ⟨⟨g * (u.1 : H) * g⁻¹, ?_⟩, u.2⟩) ⟨?_, ?_⟩
    · rw [← hEq]
      exact ⟨u.1, (hπker _).mp u.1.2, rfl⟩
    · intro u v huv
      have h := congrArg (fun w => ((w.1 : U (e q).1) : H)) huv
      exact Subtype.ext (Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel h))))
    · rintro ⟨⟨u, hu⟩, hFu⟩
      rw [← hEq] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      let k : π.ker := ⟨⟨v, hN x hv⟩, (hπker _).mpr hv⟩
      exact ⟨⟨k, hFu⟩, rfl⟩
  exact (Nat.card_congr (Equiv.sigmaCongr e ef)).symm.trans hmass

end OMA.KacQuasifree.H3.Lang

namespace OMA.KacQuasifree.H3

open MvPolynomial

/-- An irreducible matrix group has a point separating every pair in a
finite list of distinct regular functions. -/
theorem exists_separates_matrixRegularFunctions {K I : Type} [Field K] [Finite I] {n : ℕ}
    {T : Subgroup (KacMatrixGroup K n)}
    (hT : @IsIrreducible T (matrixZariski T) Set.univ)
    (p : I → MvPolynomial (MatrixPairIndices n) K) :
    ∃ g : T, ∀ i j : I, eval (matrixPairEntries g.1) (p i) =
      eval (matrixPairEntries g.1) (p j) →
      ∀ t : T, eval (matrixPairEntries t.1) (p i) = eval (matrixPairEntries t.1) (p j) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let f (i : I) (g : T) := eval (matrixPairEntries g.1) (p i)
  let A := Finset.univ.filter fun ij : I × I => f ij.1 ≠ f ij.2
  let J := vanishingIdeal K (matrixPairLocus T)
  let : J.IsPrime := (matrixZariski_irreducible_univ_iff T).mp hT
  have hd (ij : I × I) (hij : ij ∈ A) : p ij.1 - p ij.2 ∉ J := by
    intro h
    apply (Finset.mem_filter.mp hij).2
    funext t
    have ht := h (matrixPairEntries t.1) ⟨t, rfl⟩
    change (aeval (matrixPairEntries t.1)) (p ij.1 - p ij.2) = 0 at ht
    rw [map_sub, sub_eq_zero] at ht
    exact ht
  have hp : (∏ ij ∈ A, (p ij.1 - p ij.2)) ∉ J :=
    fun h => by
      obtain ⟨ij, hmem, hz⟩ := (Ideal.IsPrime.prod_mem_iff (p := J)).mp h
      exact hd ij hmem hz
  by_contra! h
  apply hp
  rintro _ ⟨g, rfl⟩
  obtain ⟨i, j, he, t, ht⟩ := h g
  have hij : (i, j) ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun hh => ht (congrFun hh t)⟩
  rw [map_prod]
  apply Finset.prod_eq_zero hij
  rw [map_sub, sub_eq_zero]
  exact he

private theorem matrixCentralizer_singleton_eq_of_separates {K : Type} [Field K] {n : ℕ}
    {T : Subgroup (KacMatrixGroup K n)} {P t : KacMatrixGroup K n}
    (hP : T ≤ (matrixDiagonalEmbedding P).range) (htmem : t ∈ T)
    (ht : ∀ i j : Fin n,
      ((P⁻¹).val * t.val * (P⁻¹).inv) i i = ((P⁻¹).val * t.val * (P⁻¹).inv) j j →
      ∀ a : T, ((P⁻¹).val * a.1.val * (P⁻¹).inv) i i =
        ((P⁻¹).val * a.1.val * (P⁻¹).inv) j j) :
    Subgroup.centralizer ({t} : Set (KacMatrixGroup K n)) =
      Subgroup.centralizer (T : Set (KacMatrixGroup K n)) := by
  refine le_antisymm ?_ (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr htmem))
  intro g hg
  have hgt := Subgroup.mem_centralizer_iff.mp hg t (Set.mem_singleton _)
  apply Subgroup.mem_centralizer_iff.mpr
  intro s hs
  let c := (MulAut.conj P⁻¹).toMonoidHom
  let B := (c g).val
  let d (v : KacMatrixGroup K n) (i : Fin n) := (c v).val i i
  have hd (v : KacMatrixGroup K n) (hv : v ∈ T) :
      (c v).val = Matrix.diagonal (d v) := by
    obtain ⟨a, rfl⟩ := hP hv
    have h : (c (matrixDiagonalEmbedding P a)).val =
        Matrix.diagonal (fun i => (a i).val) := by
      change ((MulAut.conj P⁻¹) (matrixDiagonalEmbedding P a)).val = _
      rw [MulAut.conj_apply, inv_inv]
      rw [matrixDiagonalEmbedding_cancel_conj]
      rfl
    have hh : d (matrixDiagonalEmbedding P a) = fun i => (a i).val := by
      funext i
      simpa only [d, Matrix.diagonal_apply_eq] using
        congrArg (fun M : Matrix (Fin n) (Fin n) K => M i i) h
    rw [hh]
    exact h
  have hb (i j : Fin n) : d t i * B i j = B i j * d t j := by
    have hh := congrArg (fun v : KacMatrixGroup K n => (c v).val i j) hgt
    change _ * _ = _
    change ((c (t * g)).val) i j = ((c (g * t)).val) i j at hh
    rw [map_mul, map_mul] at hh
    change ((c t).val * B) i j = (B * (c t).val) i j at hh
    rwa [hd t htmem, Matrix.diagonal_mul, Matrix.mul_diagonal] at hh
  apply (MulAut.conj P⁻¹).injective
  change c (s * g) = c (g * s)
  rw [map_mul, map_mul]
  apply Units.ext
  change (c s).val * B = B * (c s).val
  rw [hd s hs]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hB : B i j = 0
  · rw [hB, zero_mul, mul_zero]
  · have htij : d t i = d t j :=
      mul_right_cancel₀ hB ((hb i j).trans (mul_comm _ _))
    have hsij : d s i = d s j := ht i j htij ⟨s, hs⟩
    rw [hsij, mul_comm]

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

/-- In a torus-free group with semisimple containment, every finite-order
element has prime-power order. -/
theorem isPrimePowerOrder_of_torusFree_of_semisimple_containment {K : Type} [Field K]
    {p n : ℕ} (hp : p.Prime)
    (G : Subgroup (KacMatrixGroup K n))
    (hT : ∀ T ≤ G, IsMatrixTorus T → T = ⊥)
    (hcover : ∀ s : G, p.Coprime (orderOf s) → ∃ T ≤ G, IsMatrixTorus T ∧ s.1 ∈ T)
    (g : G) (hgFin : IsOfFinOrder g) : IsPrimePowerOrder p g := by
  let S := Subgroup.zpowers g
  let : Finite S := hgFin.finite_zpowers
  let a : S := ⟨g, Subgroup.mem_zpowers g⟩
  let z := (primePowerOrderDecomposition (G := S) hp).symm a
  have hz : z.1.1 * z.2.1 = a := (primePowerOrderDecomposition (G := S) hp).apply_symm_apply a
  have hc : p.Coprime (orderOf (z.1.1 : G)) := by
    change p.Coprime (orderOf (S.subtype z.1.1))
    rw [orderOf_injective S.subtype S.subtype_injective]
    exact z.1.2
  obtain ⟨T, hTG, hTor, hg⟩ := hcover z.1.1 hc
  rw [hT T hTG hTor, Subgroup.mem_bot] at hg
  have hone : (z.1.1 : S) = 1 := Subtype.ext (Subtype.ext hg)
  have hza : z.2.1 = a :=
    ((congrArg (fun s : S => s * z.2.1) hone).trans (one_mul _)).symm.trans hz
  obtain ⟨k, hk⟩ := z.2.2.1
  exact ⟨k, by
    change g ^ (p ^ k) = 1
    exact congrArg (fun x : S => (x : G)) (hza ▸ hk)⟩

/-- In a connected centralizer, semisimple containment puts every finite-order
prime-to-characteristic element into the maximal torus. -/
theorem mem_matrixMaximalTorus_iff_primeToOrder_in_connectedCentralizer
    {K : Type} [Field K] [IsAlgClosed K] {p n : ℕ} [CharP K p] (hp : p.Prime)
    {G T : Subgroup (KacMatrixGroup K n)} (hG : MatrixZariskiClosed G)
    (hT : IsMatrixMaximalTorus G T)
    (hcover : ∀ g ∈ matrixIdentityComponent (G ⊓ Subgroup.centralizer (T : Set _)),
      p.Coprime (orderOf g) → ∃ S ≤ matrixIdentityComponent (G ⊓ Subgroup.centralizer (T : Set _)),
        IsMatrixTorus S ∧ g ∈ S)
    {g : KacMatrixGroup K n}
    (hg : g ∈ matrixIdentityComponent (G ⊓ Subgroup.centralizer (T : Set _)))
    (hf : IsOfFinOrder g) : g ∈ T ↔ p.Coprime (orderOf g) := by
  constructor
  · exact coprime_orderOf_of_mem_matrixTorus hp hT.2.1 hf
  · intro h
    obtain ⟨S, hSD, hS, hgS⟩ := hcover g hg h
    obtain ⟨U, hU, hSU⟩ := exists_matrixMaximalTorus_containing hS hSD
    have he := (isMatrixMaximalTorus_connectedCentralizer_iff hG hT).mp hU
    exact he ▸ hSU hgS

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial

private abbrev KacMatrixAmbient (K : Type) [Field K] (n : ℕ) : Subgroup (KacMatrixGroup K n) := ⊤

section MatrixAutomorphisms

variable {K : Type} [Field K] {n : ℕ}

private def matrixEntryAut (F : K ≃+* K) : KacMatrixGroup K n ≃* KacMatrixGroup K n where
  toFun := Matrix.GeneralLinearGroup.map F.toRingHom
  invFun := Matrix.GeneralLinearGroup.map F.symm.toRingHom
  left_inv g := Units.ext (Matrix.ext fun i j => F.symm_apply_apply (g.val i j))
  right_inv g := Units.ext (Matrix.ext fun i j => F.apply_symm_apply (g.val i j))
  map_mul' := map_mul _

private theorem continuous_matrixEntryAut (F : K ≃+* K) :
    @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨matrixEntryAut F g.1, Subgroup.mem_top _⟩) := by
  let : TopologicalSpace (KacMatrixAmbient K n) := matrixZariski (KacMatrixAmbient K n)
  let e : KacMatrixAmbient K n → KacMatrixAmbient K n :=
    fun g => ⟨matrixEntryAut F g.1, Subgroup.mem_top _⟩
  apply continuous_iff_isClosed.mpr
  intro S hS
  obtain ⟨I, rfl⟩ := matrixZariski_isClosed_iff.mp hS
  apply matrixZariski_isClosed_iff.mpr
  refine ⟨I.map (MvPolynomial.map F.symm.toRingHom), ?_⟩
  rw [Ideal.map, zeroLocus_span]
  ext g
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.forall_mem_image]
  apply forall_congr' fun p => forall_congr' fun _ => ?_
  change eval (matrixPairEntries (e g).1) p = 0 ↔
    eval (matrixPairEntries g.1) (MvPolynomial.map F.symm.toRingHom p) = 0
  have he : F.symm.toRingHom ∘ matrixPairEntries (e g).1 = matrixPairEntries g.1 := by
    funext ⟨b, i, j⟩
    cases b <;> exact F.symm_apply_apply _
  have hh : F.symm (eval (matrixPairEntries (e g).1) p) =
      eval (matrixPairEntries g.1) (MvPolynomial.map F.symm.toRingHom p) := by
    rw [eval_map]
    change F.symm.toRingHom (eval₂ (RingHom.id K) (matrixPairEntries (e g).1) p) = _
    rw [eval₂_comp_left, RingHom.comp_id, he]
  rw [← hh]
  exact ⟨fun h => by rw [h, map_zero], fun h => F.symm.injective (h.trans (map_zero F.symm).symm)⟩

private theorem continuous_matrixConj (c : KacMatrixGroup K n) :
    @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨(MulAut.conj c) g.1, Subgroup.mem_top _⟩) := by
  simpa only [MulAut.conj_apply, Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply]
    using continuous_matrixZariski_twisted_frobenius (q := 1) (RingHom.id K)
      (fun a => (pow_one a).symm) (KacMatrixAmbient K n) c (fun _ _ => Subgroup.mem_top _)

private noncomputable def matrixSubgroupHomeomorph (e : KacMatrixGroup K n ≃* KacMatrixGroup K n)
    (h : @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨e g.1, Subgroup.mem_top _⟩))
    (hi : @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨e.symm g.1, Subgroup.mem_top _⟩))
    (G : Subgroup (KacMatrixGroup K n)) : @Homeomorph G (G.map e.toMonoidHom)
      (matrixZariski G) (matrixZariski (G.map e.toMonoidHom)) := by
  let H := G.map e.toMonoidHom
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace H := matrixZariski H
  let : TopologicalSpace (KacMatrixAmbient K n) := matrixZariski (KacMatrixAmbient K n)
  let f := G.equivMapOfInjective e.toMonoidHom e.injective
  let iG := matrixZariski_isInducing_inclusion (show G ≤ KacMatrixAmbient K n from le_top)
  let iH := matrixZariski_isInducing_inclusion (show H ≤ KacMatrixAmbient K n from le_top)
  have hf (g : G) : (f g).1 = e g.1 := rfl
  have hg (g : H) : (f.symm g).1 = e.symm g.1 := by
    apply e.injective
    rw [e.apply_symm_apply, ← hf, f.apply_symm_apply]
  refine ⟨f.toEquiv, iH.continuous_iff.mpr ?_, iG.continuous_iff.mpr ?_⟩
  · exact h.comp iG.continuous
  · have hh := hi.comp iH.continuous
    convert hh using 1
    funext x
    exact Subtype.ext (hg x)

private theorem matrixIdentityComponent_map (e : KacMatrixGroup K n ≃* KacMatrixGroup K n)
    (h : @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨e g.1, Subgroup.mem_top _⟩))
    (hi : @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨e.symm g.1, Subgroup.mem_top _⟩))
    (G : Subgroup (KacMatrixGroup K n)) :
    (matrixIdentityComponent G).map e.toMonoidHom =
      matrixIdentityComponent (G.map e.toMonoidHom) := by
  let H := G.map e.toMonoidHom
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace H := matrixZariski H
  let f := matrixSubgroupHomeomorph e h hi G
  have hf (g : G) : (f g).1 = e g.1 := rfl
  have hone : f (1 : G) = 1 := Subtype.ext (map_one e)
  ext a
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_matrixIdentityComponent_iff.mp hg
    refine mem_matrixIdentityComponent_iff.mpr ⟨f x, ?_, hf x⟩
    rw [← hone]
    exact f.continuous.mapsTo_connectedComponent 1 hx
  · intro ha
    obtain ⟨x, hx, rfl⟩ := mem_matrixIdentityComponent_iff.mp ha
    refine ⟨(f.symm x).1, mem_matrixIdentityComponent_iff.mpr ⟨f.symm x, ?_, rfl⟩, ?_⟩
    · rw [← f.symm_apply_apply 1, hone]
      exact f.symm.continuous.mapsTo_connectedComponent 1 hx
    · change e (f.symm x).1 = x.1
      rw [← hf, f.apply_symm_apply]

private theorem matrixZariskiClosed_map (e : KacMatrixGroup K n ≃* KacMatrixGroup K n)
    (hi : @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨e.symm g.1, Subgroup.mem_top _⟩))
    {G : Subgroup (KacMatrixGroup K n)} (hG : MatrixZariskiClosed G) :
    MatrixZariskiClosed (G.map e.toMonoidHom) := by
  let : TopologicalSpace (KacMatrixAmbient K n) := matrixZariski (KacMatrixAmbient K n)
  let f : KacMatrixAmbient K n → KacMatrixAmbient K n := fun g => ⟨e.symm g.1, Subgroup.mem_top _⟩
  have he : ((G.map e.toMonoidHom).subgroupOf (KacMatrixAmbient K n) : Set (KacMatrixAmbient K n)) =
      f ⁻¹' (G.subgroupOf (KacMatrixAmbient K n) : Set (KacMatrixAmbient K n)) := by
    ext g
    change (∃ x ∈ G, e x = g.1) ↔ e.symm g.1 ∈ G
    exact ⟨by rintro ⟨x, hx, hxg⟩; rwa [← hxg, e.symm_apply_apply],
      fun hg => ⟨e.symm g.1, hg, e.apply_symm_apply _⟩⟩
  change IsClosed ((G.map e.toMonoidHom).subgroupOf (KacMatrixAmbient K n) : Set (KacMatrixAmbient K n))
  rw [he]
  exact (show IsClosed (G.subgroupOf (KacMatrixAmbient K n) : Set (KacMatrixAmbient K n)) from hG).preimage hi

private theorem map_map_matrixAut_symm (e : KacMatrixGroup K n ≃* KacMatrixGroup K n) (G : Subgroup (KacMatrixGroup K n)) :
    (G.map e.toMonoidHom).map e.symm.toMonoidHom = G := by
  rw [Subgroup.map_map]
  have he : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id (KacMatrixGroup K n) := by
    apply MonoidHom.ext
    exact e.symm_apply_apply
  rw [he, Subgroup.map_id]

private theorem map_symm_map_matrixAut (e : KacMatrixGroup K n ≃* KacMatrixGroup K n) (G : Subgroup (KacMatrixGroup K n)) :
    (G.map e.symm.toMonoidHom).map e.toMonoidHom = G := by
  simpa only [MulEquiv.symm_symm] using map_map_matrixAut_symm e.symm G

private theorem map_matrixCentralizer (e : KacMatrixGroup K n ≃* KacMatrixGroup K n) (G T : Subgroup (KacMatrixGroup K n)) :
    (G ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n))).map e.toMonoidHom =
      G.map e.toMonoidHom ⊓ Subgroup.centralizer (T.map e.toMonoidHom : Set (KacMatrixGroup K n)) := by
  have h (f : KacMatrixGroup K n →* KacMatrixGroup K n) (G T : Subgroup (KacMatrixGroup K n)) :
      (G ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n))).map f ≤
        G.map f ⊓ Subgroup.centralizer (T.map f : Set (KacMatrixGroup K n)) :=
    le_inf (Subgroup.map_mono inf_le_left)
      ((Subgroup.map_mono inf_le_right).trans (Subgroup.map_centralizer_le_centralizer_image _ _))
  apply le_antisymm (h _ _ _)
  have hw := Subgroup.map_mono (f := e.toMonoidHom)
    (h e.symm.toMonoidHom (G.map e.toMonoidHom) (T.map e.toMonoidHom))
  simpa only [map_map_matrixAut_symm, map_symm_map_matrixAut] using hw

private theorem isMatrixTorus_map (e : KacMatrixGroup K n ≃* KacMatrixGroup K n)
    (h : @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨e g.1, Subgroup.mem_top _⟩))
    (hi : @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨e.symm g.1, Subgroup.mem_top _⟩))
    (hdiag : ∀ P : KacMatrixGroup K n, ∃ Q : KacMatrixGroup K n, (matrixDiagonalEmbedding P).range.map e.toMonoidHom ≤
      (matrixDiagonalEmbedding Q).range)
    {T : Subgroup (KacMatrixGroup K n)} (hT : IsMatrixTorus T) : IsMatrixTorus (T.map e.toMonoidHom) := by
  let : TopologicalSpace T := matrixZariski T
  let : TopologicalSpace (T.map e.toMonoidHom) := matrixZariski (T.map e.toMonoidHom)
  let f := matrixSubgroupHomeomorph e h hi T
  refine ⟨matrixZariskiClosed_map e hi hT.closed, ?_, ?_⟩
  · rw [← Set.image_univ_of_surjective f.surjective]
    exact hT.irreducible.image f f.continuous.continuousOn
  · obtain ⟨P, hP⟩ := hT.diagonal
    obtain ⟨Q, hQ⟩ := hdiag P
    exact ⟨Q, (Subgroup.map_mono hP).trans hQ⟩

private theorem isMatrixTorus_map_conj (g : KacMatrixGroup K n) {T : Subgroup (KacMatrixGroup K n)} (hT : IsMatrixTorus T) :
    IsMatrixTorus (T.map (MulAut.conj g).toMonoidHom) := by
  apply isMatrixTorus_map (MulAut.conj g) (continuous_matrixConj g) _ _ hT
  · exact continuous_matrixConj g⁻¹
  · intro P
    refine ⟨g * P, ?_⟩
    rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
    refine ⟨d, ?_⟩
    change MulAut.conj (g * P) _ = MulAut.conj g (MulAut.conj P _)
    simp only [MulAut.conj_apply, mul_inv_rev, mul_assoc]

private theorem isMatrixTorus_map_entries (F : K ≃+* K)
    {T : Subgroup (KacMatrixGroup K n)} (hT : IsMatrixTorus T) : IsMatrixTorus (T.map (matrixEntryAut F).toMonoidHom) := by
  apply isMatrixTorus_map _ (continuous_matrixEntryAut F) (continuous_matrixEntryAut F.symm) _ hT
  intro P
  refine ⟨matrixEntryAut F P, ?_⟩
  rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
  refine ⟨fun i => Units.map F.toRingHom.toMonoidHom (d i), ?_⟩
  apply Units.ext
  rw [matrixDiagonalEmbedding_val]
  change _ = (P.val * Matrix.diagonal (fun i => (d i).val) * P.inv).map F
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.diagonal_map (map_zero F)]
  rfl

private theorem isMatrixMaximalTorus_map (e : KacMatrixGroup K n ≃* KacMatrixGroup K n)
    (h : ∀ {T : Subgroup (KacMatrixGroup K n)}, IsMatrixTorus T → IsMatrixTorus (T.map e.toMonoidHom))
    (hi : ∀ {T : Subgroup (KacMatrixGroup K n)}, IsMatrixTorus T → IsMatrixTorus (T.map e.symm.toMonoidHom))
    {J T : Subgroup (KacMatrixGroup K n)} (hT : IsMatrixMaximalTorus J T) :
    IsMatrixMaximalTorus (J.map e.toMonoidHom) (T.map e.toMonoidHom) := by
  refine ⟨Subgroup.map_mono hT.1, h hT.2.1, ?_⟩
  intro U hU hUt hTU
  have hback := hT.2.2 (U.map e.symm.toMonoidHom)
    (by simpa only [map_map_matrixAut_symm] using Subgroup.map_mono (f := e.symm.toMonoidHom) hU)
    (hi hUt)
    (by simpa only [map_map_matrixAut_symm] using Subgroup.map_mono (f := e.symm.toMonoidHom) hTU)
  have hh := congrArg (Subgroup.map e.toMonoidHom) hback
  rwa [map_symm_map_matrixAut] at hh

end MatrixAutomorphisms

section RationalTori

variable {K : Type} [Field K] {n : ℕ}

/-- Maximal geometric tori which are preserved by Frobenius. -/
def RationalMatrixMaximalTori (F : K →+* K) (J : Subgroup (KacMatrixGroup K n)) :=
  {T : Subgroup (KacMatrixGroup K n) // IsMatrixMaximalTorus J T ∧ T.map (Matrix.GeneralLinearGroup.map F) = T}

/-- The geometric identity component of the centralizer of a subgroup in a matrix group. -/
noncomputable def matrixConnectedCentralizer (J T : Subgroup (KacMatrixGroup K n)) : Subgroup (KacMatrixGroup K n) :=
  matrixIdentityComponent (J ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n)))

private theorem map_conj_mul (g h : KacMatrixGroup K n) (T : Subgroup (KacMatrixGroup K n)) :
    (T.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom =
      T.map (MulAut.conj (g * h)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  apply MonoidHom.ext
  intro a
  change MulAut.conj g (MulAut.conj h a) = MulAut.conj (g * h) a
  simp only [MulAut.conj_apply, mul_inv_rev, mul_assoc]

private theorem map_conj_group {J : Subgroup (KacMatrixGroup K n)} (g : J) :
    J.map (MulAut.conj g.1).toMonoidHom = J :=
  Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer g.2)

private abbrev matrixMaximalTorusAction (J : Subgroup (KacMatrixGroup K n)) :
    MulAction J {T : Subgroup (KacMatrixGroup K n) // IsMatrixMaximalTorus J T} where
  smul g T := ⟨T.1.map (MulAut.conj g.1).toMonoidHom, by
    have hm := isMatrixMaximalTorus_map (MulAut.conj g.1)
      (isMatrixTorus_map_conj g.1) (isMatrixTorus_map_conj g.1⁻¹) T.2
    rwa [map_conj_group g] at hm⟩
  one_smul T := Subtype.ext (by
    change T.1.map (MulAut.conj (1 : KacMatrixGroup K n)).toMonoidHom = T.1
    have he : (MulAut.conj (1 : KacMatrixGroup K n)).toMonoidHom = MonoidHom.id (KacMatrixGroup K n) := by
      apply MonoidHom.ext
      intro g
      change MulAut.conj (1 : KacMatrixGroup K n) g = g
      simp
    rw [he, Subgroup.map_id])
  mul_smul g h T := Subtype.ext (map_conj_mul g.1 h.1 T.1).symm

private theorem subgroupOf_centralizer_map {J T : Subgroup (KacMatrixGroup K n)} (hT : T ≤ J) :
    (Subgroup.centralizer (T.subgroupOf J : Set J)).map J.subtype =
      J ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n)) := by
  ext a
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g.2, Subgroup.mem_centralizer_iff.mpr fun t ht => ?_⟩
    exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hg ⟨t, hT ht⟩ ht)
  · rintro ⟨ha, hC⟩
    refine ⟨⟨a, ha⟩, Subgroup.mem_centralizer_iff.mpr fun t ht => ?_, rfl⟩
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hC t.1 ht)

private theorem matrixConnectedCentralizer_map_conj {J T : Subgroup (KacMatrixGroup K n)} (g : J) :
    (matrixConnectedCentralizer J T).map (MulAut.conj g.1).toMonoidHom =
      matrixConnectedCentralizer J (T.map (MulAut.conj g.1).toMonoidHom) := by
  unfold matrixConnectedCentralizer
  rw [matrixIdentityComponent_map (MulAut.conj g.1) (continuous_matrixConj g.1)
    (continuous_matrixConj g.1⁻¹), map_matrixCentralizer, map_conj_group g]

private theorem matrixMaximalTorus_stabilizer (J : Subgroup (KacMatrixGroup K n))
    (T : {T : Subgroup (KacMatrixGroup K n) // IsMatrixMaximalTorus J T}) :
    letI := matrixMaximalTorusAction J
    MulAction.stabilizer J T = Subgroup.normalizer (T.1.subgroupOf J : Set J) := by
  let := matrixMaximalTorusAction J
  ext g
  change g • T = T ↔ g ∈ Subgroup.normalizer (T.1.subgroupOf J : Set J)
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subtype.ext_iff]
  change T.1.map (MulAut.conj g.1).toMonoidHom = T.1 ↔
    (T.1.subgroupOf J).map (MulAut.conj g).toMonoidHom = T.1.subgroupOf J
  have he : ((T.1.subgroupOf J).map (MulAut.conj g).toMonoidHom).map J.subtype =
      T.1.map (MulAut.conj g.1).toMonoidHom := by
    calc
      _ = ((T.1.subgroupOf J).map J.subtype).map (MulAut.conj g.1).toMonoidHom := by
        rw [Subgroup.map_map, Subgroup.map_map]
        rfl
      _ = _ := by rw [Subgroup.map_subgroupOf_eq_of_le T.2.1]
  constructor
  · intro h
    have hh := he.trans (h.trans (Subgroup.map_subgroupOf_eq_of_le T.2.1).symm)
    simpa only [Subgroup.comap_map_eq_self_of_injective J.subtype_injective] using
      congrArg (Subgroup.comap J.subtype) hh
  · rintro h
    rw [← he, h, Subgroup.map_subgroupOf_eq_of_le T.2.1]

/-- Assuming conjugacy of geometric maximal tori, the Frobenius-stable maximal
tori form a finite set. The sum of the rational connected centralizer sizes
equals the number of rational points in the group. -/
theorem finite_and_card_rationalMatrixMaximalTori {K : Type} [Field K] [IsAlgClosed K]
    {n q : ℕ} (F : K ≃+* K) (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (J : Subgroup (KacMatrixGroup K n)) (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ)
    (hJF : J.map (Matrix.GeneralLinearGroup.map F.toRingHom) = J)
    (hconj : ∀ T U, IsMatrixMaximalTorus J T → IsMatrixMaximalTorus J U →
      ∃ g ∈ J, T.map (MulAut.conj g).toMonoidHom = U) :
    Finite (RationalMatrixMaximalTori F.toRingHom J) ∧
      Nat.card (Σ T : RationalMatrixMaximalTori F.toRingHom J,
        {g : matrixConnectedCentralizer J T.1 // Matrix.GeneralLinearGroup.map F.toRingHom g.1 = g.1}) =
      Nat.card {g : J // Matrix.GeneralLinearGroup.map F.toRingHom g.1 = g.1} := by
  classical
  let f := matrixEntryAut (n := n) F
  let X := {T : Subgroup (KacMatrixGroup K n) // IsMatrixMaximalTorus J T}
  let : MulAction J X := matrixMaximalTorusAction J
  let : Nonempty X := by
    obtain ⟨T, hT⟩ := exists_matrixMaximalTorus J
    exact ⟨⟨T, hT⟩⟩
  let FJ : J →* J := (f.toMonoidHom.comp J.subtype).codRestrict J (fun g => by
    change Matrix.GeneralLinearGroup.map F.toRingHom g.1 ∈ J
    exact hJF.le ⟨g.1, g.2, rfl⟩)
  let σ (T : X) : X := ⟨T.1.map f.toMonoidHom, by
    have hm := isMatrixMaximalTorus_map f (isMatrixTorus_map_entries F)
      (isMatrixTorus_map_entries F.symm) T.2
    change J.map f.toMonoidHom = J at hJF
    rwa [hJF] at hm⟩
  let C (T : X) := J ⊓ Subgroup.centralizer (T.1 : Set (KacMatrixGroup K n))
  let U (T : X) := (matrixConnectedCentralizer J T.1).subgroupOf J
  have hUC (T : X) : U T ≤ Subgroup.centralizer (T.1.subgroupOf J : Set J) := by
    intro g hg
    apply Subgroup.mem_centralizer_iff.mpr
    intro t ht
    apply Subtype.ext
    exact Subgroup.mem_centralizer_iff.mp
      (show g.1 ∈ Subgroup.centralizer (T.1 : Set _) from (matrixIdentityComponent_le (C T) hg).2) t.1 ht
  have hLang : Function.Surjective fun g : J => g * (FJ g)⁻¹ := by
    let : (MvPolynomial.vanishingIdeal K (matrixPairLocus J)).IsPrime :=
      (matrixZariski_irreducible_univ_iff J).mp hJi
    intro a
    obtain ⟨g, hg⟩ := lang_surjective_matrix_pair J
      ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic J).mp hJ) hq F.toRingHom hF 1
      (fun g hg => by
        change 1 * f g * 1⁻¹ ∈ J
        simpa only [one_mul, inv_one, mul_one] using (show f g ∈ J from (FJ ⟨g, hg⟩).2)) a
    refine ⟨g, Subtype.ext ?_⟩
    change g.1 * (Matrix.GeneralLinearGroup.map F.toRingHom g.1)⁻¹ = a.1
    simpa only [one_mul, inv_one, mul_one] using congrArg Subtype.val hg
  have hσ (g : J) (T : X) : σ (g • T) = FJ g • σ T := by
    apply Subtype.ext
    change (T.1.map (MulAut.conj g.1).toMonoidHom).map f.toMonoidHom =
      (T.1.map f.toMonoidHom).map (MulAut.conj (f g.1)).toMonoidHom
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
    apply MonoidHom.ext
    intro a
    change f (g.1 * a * g.1⁻¹) = f g.1 * f a * (f g.1)⁻¹
    rw [map_mul, map_mul, map_inv]
  have hU (g : J) (T : X) : (U T).map (MulAut.conj g).toMonoidHom = U (g • T) := by
    have he := matrixConnectedCentralizer_map_conj (T := T.1) g
    change (matrixConnectedCentralizer J T.1).map (MulAut.conj g.1).toMonoidHom =
      matrixConnectedCentralizer J (g • T : X).1 at he
    ext a
    change (∃ b : J, b ∈ U T ∧ MulAut.conj g b = a) ↔
      a.1 ∈ matrixConnectedCentralizer J (g • T : X).1
    rw [← he]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b.1, hb, rfl⟩
    · rintro ⟨b, hb, hba⟩
      exact ⟨⟨b, (matrixIdentityComponent_le (C T) hb).1⟩, hb, Subtype.ext hba⟩
  have hN (T : X) : U T ≤ MulAction.stabilizer J T := by
    rw [matrixMaximalTorus_stabilizer J T]
    exact (hUC T).trans (Subgroup.centralizer_le_normalizer _)
  have he (T : X) : (U T).subgroupOf (Subgroup.normalizer (T.1.subgroupOf J : Set J)) =
      connectedCentralizerInNormalizer (T.1.subgroupOf J) := by
    unfold connectedCentralizerInNormalizer
    rw [subgroupOf_centralizer_map T.2.1]
    rfl
  have hn (T : X) : ((U T).subgroupOf (MulAction.stabilizer J T)).Normal := by
    rw [matrixMaximalTorus_stabilizer J T, he T]
    exact connectedCentralizerInNormalizer_normal (T.1.subgroupOf J)
  have hfinite (T : X) : Finite (MulAction.stabilizer J T ⧸
      (U T).subgroupOf (MulAction.stabilizer J T)) := by
    rw [matrixMaximalTorus_stabilizer J T, he T]
    obtain ⟨P, hP⟩ := T.2.2.1.diagonal
    exact finite_normalizer_quotient_connectedCentralizer_of_diagonal (T.1.subgroupOf J) P
      (fun t => (mem_matrixDiagonalEmbedding_range_iff P t.1.1).mp (hP t.2))
  have htrans (T V : X) : V ∈ MulAction.orbit J T := by
    obtain ⟨g, hg, he⟩ := hconj T.1 V.1 T.2 V.2
    exact ⟨⟨g, hg⟩, Subtype.ext he⟩
  have hCF (T : X) (hT : σ T = T) : (C T).map f.toMonoidHom = C T := by
    have he := congrArg Subtype.val hT
    change T.1.map f.toMonoidHom = T.1 at he
    change J.map f.toMonoidHom = J at hJF
    change (J ⊓ Subgroup.centralizer (T.1 : Set _)).map f.toMonoidHom = _
    rw [map_matrixCentralizer, hJF, he]
  have hker (T : X) (hT : σ T = T) (g : J) (hg : g ∈ U T) : FJ g ∈ U T := by
    have hm : (matrixIdentityComponent (C T)).map f.toMonoidHom =
        matrixIdentityComponent (C T) := by
      rw [matrixIdentityComponent_map f (continuous_matrixEntryAut F)
        (continuous_matrixEntryAut F.symm), hCF T hT]
    change f g.1 ∈ matrixIdentityComponent (C T)
    rw [← hm]
    exact ⟨g.1, hg, rfl⟩
  have hLangKer (T : X) (hT : σ T = T) (j : MulAction.stabilizer J T) (a : U T) :
      ∃ u : U T, (u : J) * ((j : J) * FJ (u : J) * (j : J)⁻¹)⁻¹ = (a : J) := by
    have hj : (j.1 : J) • T = T := j.2
    have hJ' := map_conj_group j.1
    have hT' := congrArg Subtype.val hj
    change T.1.map (MulAut.conj j.1.1).toMonoidHom = T.1 at hT'
    have hc : (C T).map (MulAut.conj j.1.1).toMonoidHom = C T := by
      change (J ⊓ Subgroup.centralizer (T.1 : Set _)).map _ = _
      rw [map_matrixCentralizer, hJ', hT']
    have hstab (g : _) (hg : g ∈ C T) :
        j.1.1 * Matrix.GeneralLinearGroup.map F.toRingHom g * j.1.1⁻¹ ∈ C T := by
      rw [← hc]
      refine ⟨f g, ?_, rfl⟩
      rw [← hCF T hT]
      exact ⟨g, hg, rfl⟩
    have hclosed := matrixZariskiClosed_inf hJ (matrixZariskiClosed_centralizer (T.1 : Set _))
    obtain ⟨u, hu⟩ := lang_surjective_matrixIdentityComponent (C T)
      ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic (C T)).mp hclosed)
      hq F.toRingHom hF j.1.1 hstab ⟨a.1.1, a.2⟩
    exact ⟨⟨⟨u.1, (matrixIdentityComponent_le (C T) u.2).1⟩, u.2⟩, Subtype.ext hu⟩
  let : Finite {g : J // Matrix.GeneralLinearGroup.map F.toRingHom g.1 = g.1} :=
    finite_matrixGroup_fixedBy_frobenius F.toRingHom hq hF J
  let eJ : {g : J // FJ g = g} ≃
      {g : J // Matrix.GeneralLinearGroup.map F.toRingHom g.1 = g.1} :=
    Equiv.subtypeEquivRight (fun _ => ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩)
  let : Finite {g : J // FJ g = g} := Finite.of_equiv _ eJ.symm
  obtain ⟨hfin, hcard⟩ := Lang.finite_and_card_fixed_conjugate_kernel_of_transitive
    FJ σ hσ htrans hLang U hU hN hn hfinite hker hLangKer
  let e : {T : X // σ T = T} ≃ RationalMatrixMaximalTori F.toRingHom J :=
    { toFun := fun T => ⟨T.1.1, T.1.2, congrArg Subtype.val T.2⟩
      invFun := fun T => ⟨⟨T.1, T.2.1⟩, Subtype.ext T.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eU (T : {T : X // σ T = T}) : {g : U T.1 // FJ (g : J) = (g : J)} ≃
      {g : matrixConnectedCentralizer J (e T).1 // Matrix.GeneralLinearGroup.map F.toRingHom g.1 = g.1} :=
    { toFun := fun g => ⟨⟨g.1.1.1, g.1.2⟩, congrArg Subtype.val g.2⟩
      invFun := fun g => ⟨⟨⟨g.1.1, (matrixIdentityComponent_le (C T.1) g.1.2).1⟩, g.1.2⟩,
        Subtype.ext g.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let := hfin
  exact ⟨Finite.of_equiv _ e, (Nat.card_congr (Equiv.sigmaCongr e eU)).symm.trans
    (hcard.trans (Nat.card_congr eJ))⟩

end RationalTori

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

/-- Applying a field automorphism to the entries preserves the geometric identity component. -/
theorem matrixIdentityComponent_map_entries {K : Type} [Field K] {n : ℕ}
    (F : K ≃+* K) (G : Subgroup (KacMatrixGroup K n)) :
    (matrixIdentityComponent G).map (Matrix.GeneralLinearGroup.map F.toRingHom) =
      matrixIdentityComponent (G.map (Matrix.GeneralLinearGroup.map F.toRingHom)) :=
  matrixIdentityComponent_map (matrixEntryAut F) (continuous_matrixEntryAut F)
    (continuous_matrixEntryAut F.symm) G

/-- A field automorphism transports the centralizer of a set together with the ambient group. -/
theorem matrixCentralizer_map_entries {K : Type} [Field K] {n : ℕ}
    (F : K ≃+* K) (J : Subgroup (KacMatrixGroup K n))
    (S : Set (KacMatrixGroup K n)) :
    (J ⊓ Subgroup.centralizer S).map (Matrix.GeneralLinearGroup.map F.toRingHom) =
      J.map (Matrix.GeneralLinearGroup.map F.toRingHom) ⊓
        Subgroup.centralizer (Matrix.GeneralLinearGroup.map F.toRingHom '' S) := by
  let f := (matrixEntryAut (n := n) F).toMonoidHom
  change (J ⊓ Subgroup.centralizer S).map f = J.map f ⊓ Subgroup.centralizer (f '' S)
  apply le_antisymm
  · exact le_inf (Subgroup.map_mono inf_le_left)
      ((Subgroup.map_mono inf_le_right).trans (Subgroup.map_centralizer_le_centralizer_image S f))
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := ha.1
    refine ⟨b, ⟨hb, Subgroup.mem_centralizer_iff.mpr fun s hs => ?_⟩, rfl⟩
    apply (matrixEntryAut (n := n) F).injective
    change f (s * b) = f (b * s)
    rw [map_mul, map_mul]
    exact Subgroup.mem_centralizer_iff.mp ha.2 (f s) ⟨s, hs, rfl⟩

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open scoped BigOperators

section WeightedTori

variable {K : Type} [Field K] {n : ℕ}

/-- The rational points of a matrix group, as a subgroup of the ambient group. -/
def matrixRationalSubgroup (F : K →+* K) (J : Subgroup (KacMatrixGroup K n)) : Subgroup (KacMatrixGroup K n) :=
  J ⊓ (Matrix.GeneralLinearGroup.map F).eqLocus (MonoidHom.id (KacMatrixGroup K n))

private def matrixRationalSubgroupEquiv (F : K →+* K) (J : Subgroup (KacMatrixGroup K n)) :
    matrixRationalSubgroup F J ≃ {g : J // Matrix.GeneralLinearGroup.map F g.1 = g.1} where
  toFun g := ⟨⟨g.1, g.2.1⟩, g.2.2⟩
  invFun g := ⟨g.1.1, g.1.2, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finite_matrixRationalSubgroup {q : ℕ} (F : K →+* K)
    (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q) (J : Subgroup (KacMatrixGroup K n)) :
    Finite (matrixRationalSubgroup F J) := by
  let := finite_matrixGroup_fixedBy_frobenius F hq hF J
  exact Finite.of_equiv _ (matrixRationalSubgroupEquiv F J).symm

private theorem isPrimePowerOrder_map_iff {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) (p : ℕ) (g : G) :
    IsPrimePowerOrder p (f g) ↔ IsPrimePowerOrder p g := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, hf (by simpa only [map_pow, map_one] using hk)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa only [map_pow, map_one] using congrArg f hk⟩

/-- The number of rational points of prime-power order. In characteristic
`p` for prime `p`, these are exactly the unipotent points. -/
noncomputable def matrixRationalUnipotentCount (p : ℕ) (F : K →+* K) (J : Subgroup (KacMatrixGroup K n)) : ℕ :=
  Nat.card {g : matrixRationalSubgroup F J // IsPrimePowerOrder p (g : KacMatrixGroup K n)}

private theorem matrixConnectedCentralizer_le (J T : Subgroup (KacMatrixGroup K n)) :
    matrixConnectedCentralizer J T ≤ J ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n)) :=
  matrixIdentityComponent_le _

private theorem matrixRationalSubgroup_mono (F : K →+* K) {J L : Subgroup (KacMatrixGroup K n)} (hJL : J ≤ L) :
    matrixRationalSubgroup F J ≤ matrixRationalSubgroup F L :=
  inf_le_inf_right _ hJL

private theorem matrixRationalSubgroup_eq_card_primePowerOrder {p : ℕ} (F : K →+* K)
    (J : Subgroup (KacMatrixGroup K n)) :
    Nat.card {g : matrixRationalSubgroup F J // IsPrimePowerOrder p g} =
      matrixRationalUnipotentCount p F J := by
  let L := matrixRationalSubgroup F J
  exact Nat.card_congr (Equiv.subtypeEquivRight fun g =>
    (isPrimePowerOrder_map_iff L.subtype L.subtype_injective p g).symm)

private theorem card_rationalConnectedCentralizer {p : ℕ} [CharP K p] [IsAlgClosed K]
    (hp : p.Prime) (F : K →+* K) {J T : Subgroup (KacMatrixGroup K n)} (hJ : MatrixZariskiClosed J)
    (hT : IsMatrixMaximalTorus J T) [Finite (matrixRationalSubgroup F (matrixConnectedCentralizer J T))]
    (hcover : ∀ g ∈ matrixConnectedCentralizer J T, p.Coprime (orderOf g) →
      ∃ S ≤ matrixConnectedCentralizer J T, IsMatrixTorus S ∧ g ∈ S) :
    Nat.card (matrixRationalSubgroup F (matrixConnectedCentralizer J T)) =
      Nat.card (matrixRationalSubgroup F T) *
        matrixRationalUnipotentCount p F (matrixConnectedCentralizer J T) := by
  let C := matrixConnectedCentralizer J T
  let L := matrixRationalSubgroup F C
  let D := matrixRationalSubgroup F T
  have hTC : T ≤ C := ((isMatrixMaximalTorus_connectedCentralizer_iff hJ hT).mpr rfl).1
  have hDL : D ≤ L := matrixRationalSubgroup_mono F hTC
  have ht (s : L) : s ∈ D.subgroupOf L ↔ p.Coprime (orderOf s) := by
    change s.1 ∈ D ↔ _
    rw [← orderOf_injective L.subtype L.subtype_injective s]
    exact (and_iff_left s.2.2).trans
      (mem_matrixMaximalTorus_iff_primeToOrder_in_connectedCentralizer hp hJ hT hcover s.2.1
        (L.subtype_injective.isOfFinOrder_iff.mpr (isOfFinOrder_of_finite s)))
  have hc (s : L) (hs : s ∈ D.subgroupOf L) (u : L) : Commute s u := by
    change s.1 ∈ D at hs
    apply L.subtype_injective
    exact Subgroup.mem_centralizer_iff.mp (matrixConnectedCentralizer_le J T u.2.1).2 s.1 hs.1
  rw [card_eq_card_mul_card_primePowerOrder hp (D.subgroupOf L) ht hc,
    matrixRationalSubgroup_eq_card_primePowerOrder]
  exact congrArg (· * matrixRationalUnipotentCount p F C)
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hDL).toEquiv)

private theorem matrixRationalSemisimple_mem_card {p : ℕ} [CharP K p]
    (hp : p.Prime) (F : K →+* K) {J T : Subgroup (KacMatrixGroup K n)}
    (hle : T ≤ J) (hT : IsMatrixTorus T)
    [Finite (matrixRationalSubgroup F J)] :
    Nat.card (matrixRationalSubgroup F T) =
      Nat.card {s : {g : matrixRationalSubgroup F J // p.Coprime (orderOf g)} // s.1.1 ∈ T} := by
  let L := matrixRationalSubgroup F J
  let D := matrixRationalSubgroup F T
  have hDL : D ≤ L := matrixRationalSubgroup_mono F hle
  let := Finite.of_injective (Subgroup.inclusion hDL) (Subgroup.inclusion_injective hDL)
  refine Nat.card_congr
    { toFun := fun s => ⟨⟨⟨s.1, hDL s.2⟩, ?_⟩, s.2.1⟩
      invFun := fun s => ⟨s.1.1.1, s.2, s.1.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← orderOf_injective L.subtype L.subtype_injective]
  exact coprime_orderOf_of_mem_matrixTorus hp hT
    (D.subtype_injective.isOfFinOrder_iff.mpr (isOfFinOrder_of_finite s)) s.2.1

private theorem card_rationalCentralizer_of_semisimple {p : ℕ}
    (F : K →+* K) {J : Subgroup (KacMatrixGroup K n)} (s : matrixRationalSubgroup F J)
    (hpath : ∀ u ∈ J ⊓ Subgroup.centralizer ({s.1} : Set (KacMatrixGroup K n)), IsPrimePowerOrder p u →
      u ∈ matrixIdentityComponent (J ⊓ Subgroup.centralizer ({s.1} : Set (KacMatrixGroup K n)))) :
    Nat.card {u : matrixRationalSubgroup F J // IsPrimePowerOrder p u ∧ Commute s u} =
      matrixRationalUnipotentCount p F
        (matrixIdentityComponent (J ⊓ Subgroup.centralizer ({s.1} : Set (KacMatrixGroup K n)))) := by
  let L := matrixRationalSubgroup F J
  let C := J ⊓ Subgroup.centralizer ({s.1} : Set (KacMatrixGroup K n))
  let D := matrixIdentityComponent C
  let M := matrixRationalSubgroup F D
  refine Nat.card_congr
    { toFun := fun u => ⟨⟨u.1.1, hpath u.1.1
        ⟨u.1.2.1, Subgroup.mem_centralizer_iff.mpr fun t ht => ?_⟩
        ((isPrimePowerOrder_map_iff L.subtype L.subtype_injective p u.1).mpr u.2.1),
        u.1.2.2⟩, (isPrimePowerOrder_map_iff L.subtype L.subtype_injective p u.1).mpr u.2.1⟩
      invFun := fun u => ⟨⟨u.1.1, (matrixIdentityComponent_le C u.1.2.1).1, u.1.2.2⟩,
        (isPrimePowerOrder_map_iff L.subtype L.subtype_injective p _).mp u.2, ?_⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  · rw [Set.mem_singleton_iff.mp ht]
    exact congrArg Subtype.val u.2.2.eq
  · apply Subtype.ext
    exact Subgroup.mem_centralizer_iff.mp
      (matrixIdentityComponent_le C u.1.2.1).2 s.1 (Set.mem_singleton s.1)

/-- Geometric semisimple containment for the closed irreducible subgroups of a matrix group. -/
def MatrixSemisimpleContainment (p : ℕ) (G : Subgroup (KacMatrixGroup K n)) : Prop :=
  ∀ J ≤ G, MatrixZariskiClosed J → @IsIrreducible J (matrixZariski J) Set.univ →
    ∀ s ∈ J, p.Coprime (orderOf s) → ∃ T ≤ J, IsMatrixTorus T ∧ s ∈ T

/-- Geometric maximal torus conjugacy for the closed irreducible subgroups of a matrix group. -/
def MatrixMaximalToriConjugate (G : Subgroup (KacMatrixGroup K n)) : Prop :=
  ∀ J ≤ G, MatrixZariskiClosed J → @IsIrreducible J (matrixZariski J) Set.univ →
    ∀ T U, IsMatrixMaximalTorus J T → IsMatrixMaximalTorus J U →
      ∃ g ∈ J, T.map (MulAut.conj g).toMonoidHom = U

/-- The sum of connected-centralizer unipotent counts over rational maximal tori. -/
noncomputable def matrixRationalTorusWeightSum (p : ℕ) (F : K →+* K) (J : Subgroup (KacMatrixGroup K n)) : ℕ :=
  Nat.card (Σ T : RationalMatrixMaximalTori F J,
    {g : matrixRationalSubgroup F (matrixConnectedCentralizer J T.1) // IsPrimePowerOrder p (g : KacMatrixGroup K n)})

set_option maxHeartbeats 800000 in
/-- The inductive step of the weighted maximal-torus identity. -/
theorem matrixRationalUnipotentCount_eq_torusWeightSum_of_centralizers
    {p q : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime) (F : K ≃+* K)
    (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (J : Subgroup (KacMatrixGroup K n)) (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ)
    (hJF : J.map (Matrix.GeneralLinearGroup.map F.toRingHom) = J)
    (hcover : MatrixSemisimpleContainment p J) (hconj : MatrixMaximalToriConjugate J)
    (hpath : ∀ s u : KacMatrixGroup K n, u ∈ J ⊓ Subgroup.centralizer ({s} : Set (KacMatrixGroup K n)) →
      IsPrimePowerOrder p u → u ∈ matrixIdentityComponent (J ⊓ Subgroup.centralizer ({s} : Set (KacMatrixGroup K n))))
    (hproper : ∀ s ∈ J, Matrix.GeneralLinearGroup.map F.toRingHom s = s →
      p.Coprime (orderOf s) → s ∉ Subgroup.centralizer (J : Set (KacMatrixGroup K n)) →
      let D := matrixIdentityComponent (J ⊓ Subgroup.centralizer ({s} : Set (KacMatrixGroup K n)))
      matrixRationalUnipotentCount p F.toRingHom D = matrixRationalTorusWeightSum p F.toRingHom D) :
    matrixRationalUnipotentCount p F.toRingHom J =
      matrixRationalTorusWeightSum p F.toRingHom J := by
  classical
  let R := RationalMatrixMaximalTori F.toRingHom J
  let L := matrixRationalSubgroup F.toRingHom J
  let S := {s : L // p.Coprime (orderOf s)}
  let c (s : S) := s.1.1 ∈ Subgroup.centralizer (J : Set (KacMatrixGroup K n))
  let u (s : S) := Nat.card {g : L // IsPrimePowerOrder p g ∧ Commute s.1 g}
  let w (T : R) := matrixRationalUnipotentCount p F.toRingHom (matrixConnectedCentralizer J T.1)
  let contains (s : S) (T : R) := s.1.1 ∈ T.1
  let : ∀ J' : Subgroup (KacMatrixGroup K n), Finite (matrixRationalSubgroup F.toRingHom J') :=
    finite_matrixRationalSubgroup F.toRingHom hq hF
  let : Finite L := finite_matrixRationalSubgroup F.toRingHom hq hF J
  let : Fintype S := Fintype.ofFinite S
  obtain ⟨hfin, hmass⟩ := finite_and_card_rationalMatrixMaximalTori F hq hF J hJ hJi hJF
    (hconj J le_rfl hJ hJi)
  let : Finite R := hfin
  let : Fintype R := Fintype.ofFinite R
  have hcoverJ (s : S) : ∃ T ≤ J, IsMatrixTorus T ∧ s.1.1 ∈ T := by
    apply hcover J le_rfl hJ hJi s.1.1 s.1.2.1
    change p.Coprime (orderOf (L.subtype s.1))
    rw [orderOf_injective L.subtype L.subtype_injective]
    exact s.2
  have hmass' : (∑ T : R, Nat.card (matrixRationalSubgroup F.toRingHom
      (matrixConnectedCentralizer J T.1))) = Nat.card L := by
    let eC : (Σ T : R, matrixRationalSubgroup F.toRingHom (matrixConnectedCentralizer J T.1)) ≃
        (Σ T : R, {g : matrixConnectedCentralizer J T.1 //
          Matrix.GeneralLinearGroup.map F.toRingHom g.1 = g.1}) :=
      Equiv.sigmaCongrRight fun T => matrixRationalSubgroupEquiv F.toRingHom (matrixConnectedCentralizer J T.1)
    exact (Nat.card_sigma (β := fun T : R => matrixRationalSubgroup F.toRingHom
      (matrixConnectedCentralizer J T.1))).symm.trans ((Nat.card_congr eC).trans
      (hmass.trans (Nat.card_congr (matrixRationalSubgroupEquiv F.toRingHom J)).symm))
  have hterm (T : R) :
      Nat.card (matrixRationalSubgroup F.toRingHom (matrixConnectedCentralizer J T.1)) =
        ∑ s : S, if contains s T then w T else 0 := by
    let D := matrixConnectedCentralizer J T.1
    let : Finite (matrixRationalSubgroup F.toRingHom D) :=
      finite_matrixRationalSubgroup F.toRingHom hq hF D
    have hDi := matrixZariskiClosed_irreducible_matrixIdentityComponent
      (matrixZariskiClosed_inf hJ (matrixZariskiClosed_centralizer (T.1 : Set (KacMatrixGroup K n))))
    have hD : D ≤ J := (matrixConnectedCentralizer_le J T.1).trans inf_le_left
    rw [card_rationalConnectedCentralizer hp F.toRingHom hJ T.2.1 (hcover D hD hDi.1 hDi.2),
      matrixRationalSemisimple_mem_card hp F.toRingHom T.2.1.1 T.2.1.2.1, ← Finset.sum_filter]
    change Nat.card {s : S // contains s T} * w T = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hsums : (∑ s : S, u s) = ∑ T : R, ∑ s : S, if contains s T then w T else 0 :=
    (sum_card_primePowerOrder_centralizers (G := L) hp).trans (hmass'.symm.trans
      (Finset.sum_congr rfl fun T _ => hterm T))
  let central := Finset.univ.filter c
  have hn : central.Nonempty := by
    refine ⟨⟨1, by simp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change (1 : KacMatrixGroup K n) ∈ Subgroup.centralizer (J : Set (KacMatrixGroup K n))
    exact (Subgroup.centralizer (J : Set (KacMatrixGroup K n))).one_mem
  have hu (s : S) (hs : s ∈ central) : u s = matrixRationalUnipotentCount p F.toRingHom J := by
    have hc : c s := (Finset.mem_filter.mp hs).2
    have he : J ⊓ Subgroup.centralizer ({s.1.1} : Set (KacMatrixGroup K n)) = J := by
      apply inf_eq_left.mpr
      intro g hg
      apply Subgroup.mem_centralizer_iff.mpr
      rintro a (rfl : a = s.1.1)
      exact (Subgroup.mem_centralizer_iff.mp hc g hg).symm
    refine (card_rationalCentralizer_of_semisimple F.toRingHom s.1 (hpath s.1.1)).trans ?_
    rw [he, eq_matrixIdentityComponent_of_irreducible hJi]
  have ht (s : S) (hs : s ∈ central) (T : R) : contains s T := by
    have hc : c s := (Finset.mem_filter.mp hs).2
    obtain ⟨U, hU, hUt, hsu⟩ := hcoverJ s
    obtain ⟨V, hV, hUV⟩ := exists_matrixMaximalTorus_containing hUt hU
    obtain ⟨g, hg, he⟩ := hconj J le_rfl hJ hJi V T.1 hV T.2.1
    change s.1.1 ∈ T.1
    rw [← he]
    refine ⟨s.1.1, hUV hsu, ?_⟩
    change g * s.1.1 * g⁻¹ = s.1.1
    rw [Subgroup.mem_centralizer_iff.mp hc g hg, mul_assoc, mul_inv_cancel, mul_one]
  have hproper' (s : S) (hs : s ∉ central) :
      u s = ∑ T : R, if contains s T then w T else 0 := by
    let D := matrixIdentityComponent (J ⊓ Subgroup.centralizer ({s.1.1} : Set (KacMatrixGroup K n)))
    have hD := matrixZariskiClosed_irreducible_matrixIdentityComponent
      (matrixZariskiClosed_inf hJ (matrixZariskiClosed_centralizer ({s.1.1} : Set (KacMatrixGroup K n))))
    have hle : D ≤ J := (matrixIdentityComponent_le _).trans inf_le_left
    have hCopr : p.Coprime (orderOf s.1.1) := by
      change p.Coprime (orderOf (L.subtype s.1))
      rw [orderOf_injective L.subtype L.subtype_injective]
      exact s.2
    have hnoncentral : ¬ c s := fun hc => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    refine (card_rationalCentralizer_of_semisimple F.toRingHom s.1 (hpath s.1.1)).trans
      ((hproper s.1.1 s.1.2.1 s.1.2.2 hCopr hnoncentral).trans ?_)
    change matrixRationalTorusWeightSum p F.toRingHom D = _
    have hab (T : Subgroup (KacMatrixGroup K n)) : IsMatrixMaximalTorus D T ↔
        IsMatrixMaximalTorus J T ∧ s.1.1 ∈ T :=
      isMatrixMaximalTorus_connectedCentralizer_singleton_iff s.1.1 (hcoverJ s)
        (hconj D hle hD.1 hD.2)
    let e : RationalMatrixMaximalTori F.toRingHom D ≃ {T : R // contains s T} :=
      { toFun := fun T => ⟨⟨T.1, (hab T.1).mp T.2.1 |>.1, T.2.2⟩, (hab T.1).mp T.2.1 |>.2⟩
        invFun := fun T => ⟨T.1.1, (hab T.1.1).mpr ⟨T.1.2.1, T.2⟩, T.1.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have he (T : RationalMatrixMaximalTori F.toRingHom D) :
        matrixConnectedCentralizer D T.1 = matrixConnectedCentralizer J T.1 := by
      have hsub : Subgroup.centralizer (T.1 : Set (KacMatrixGroup K n)) ≤ Subgroup.centralizer ({s.1.1} : Set (KacMatrixGroup K n)) :=
        Subgroup.centralizer_le (Set.singleton_subset_iff.mpr (e T).2)
      unfold matrixConnectedCentralizer
      change matrixIdentityComponent (matrixIdentityComponent
        (J ⊓ Subgroup.centralizer ({s.1.1} : Set (KacMatrixGroup K n))) ⊓ Subgroup.centralizer (T.1 : Set (KacMatrixGroup K n))) = _
      rw [matrixIdentityComponent_inf_eq, inf_assoc, inf_eq_right.mpr hsub]
    have hcard : matrixRationalTorusWeightSum p F.toRingHom D =
        Nat.card (Σ T : {T : R // contains s T},
          {g : matrixRationalSubgroup F.toRingHom (matrixConnectedCentralizer J T.1.1) //
            IsPrimePowerOrder p (g : KacMatrixGroup K n)}) := by
      apply Nat.card_congr (Equiv.sigmaCongr e ?_)
      intro T
      change _ ≃ {g : matrixRationalSubgroup F.toRingHom (matrixConnectedCentralizer J T.1) //
        IsPrimePowerOrder p (g : KacMatrixGroup K n)}
      exact Equiv.cast (by rw [he T])
    rw [hcard, Nat.card_sigma, ← Finset.sum_filter]
    change (∑ T : {T : R // contains s T}, w T.1) = _
    rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  have hw := sum_torusWeights_eq_unipotentCount central hn contains u w
    (matrixRationalUnipotentCount p F.toRingHom J) hsums hu ht hproper'
  rw [hw]
  exact Nat.card_sigma.symm

private theorem matrixCentralizer_insert (s : KacMatrixGroup K n) (S : Set (KacMatrixGroup K n)) :
    Subgroup.centralizer (insert s S) =
      Subgroup.centralizer S ⊓ Subgroup.centralizer ({s} : Set (KacMatrixGroup K n)) := by
  ext a
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_iff, Set.forall_mem_insert,
    Set.mem_singleton_iff, forall_eq]
  exact and_comm

/-- For bounded-degree groups in sufficiently large characteristic, the
weighted maximal-torus identity reduces to geometric semisimple containment
and maximal-torus conjugacy. -/
theorem matrixRationalUnipotentCount_eq_torusWeightSum
    {p q D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime) (F : K ≃+* K)
    (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D) (hD : 1 ≤ D) (hlarge : (D + 1) * n < p)
    (hcover : MatrixSemisimpleContainment p G) (hconj : MatrixMaximalToriConjugate G)
    (S : Set (KacMatrixGroup K n))
    (hSF : (matrixIdentityComponent (G ⊓ Subgroup.centralizer S)).map
      (Matrix.GeneralLinearGroup.map F.toRingHom) = matrixIdentityComponent (G ⊓ Subgroup.centralizer S)) :
    matrixRationalUnipotentCount p F.toRingHom (matrixIdentityComponent (G ⊓ Subgroup.centralizer S)) =
      matrixRationalTorusWeightSum p F.toRingHom (matrixIdentityComponent (G ⊓ Subgroup.centralizer S)) := by
  let : Fact p.Prime := ⟨hp⟩
  let H (S : Set (KacMatrixGroup K n)) := G ⊓ Subgroup.centralizer S
  let J (S : Set (KacMatrixGroup K n)) := matrixIdentityComponent (H S)
  have hH (S : Set (KacMatrixGroup K n)) : HasEquationsOfDegree (H S) D :=
    hasEquationsOfDegree_inf_centralizer hG hD S
  have hclosed (S : Set (KacMatrixGroup K n)) : MatrixZariskiClosed (H S) := by
    obtain ⟨P, _, hP⟩ := hH S
    exact matrixZariskiClosed_of_isAlgebraic ⟨P, hP⟩
  have hJ (S : Set (KacMatrixGroup K n)) : MatrixZariskiClosed (J S) ∧ @IsIrreducible _ (matrixZariski (J S)) Set.univ :=
    matrixZariskiClosed_irreducible_matrixIdentityComponent (hclosed S)
  have hle (S : Set (KacMatrixGroup K n)) : J S ≤ G := (matrixIdentityComponent_le (H S)).trans inf_le_left
  let d (S : Set (KacMatrixGroup K n)) := matrixSubgroupCoheight (J S) (hJ S).2
  let f : KacMatrixGroup K n →* KacMatrixGroup K n := Matrix.GeneralLinearGroup.map F.toRingHom
  have hind (m : ℕ) : ∀ S : Set (KacMatrixGroup K n), d S = m → (J S).map f = J S →
      matrixRationalUnipotentCount p F.toRingHom (J S) = matrixRationalTorusWeightSum p F.toRingHom (J S) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro S hm hstable
      apply matrixRationalUnipotentCount_eq_torusWeightSum_of_centralizers hp F hq hF
        (J S) (hJ S).1 (hJ S).2 hstable
      · exact fun L hL => hcover L (hL.trans (hle S))
      · exact fun L hL => hconj L (hL.trans (hle S))
      · intro s u hu hpu
        exact unipotent_mem_matrixIdentityComponent_inf_centralizer (Or.inr hlarge) (hH S)
          hD {s} hu ((isNilpotent_sub_one_iff_pow_prime_pow_eq_one (p := p) u).mpr hpu)
      · intro s hs hsF _ hnoncentral
        let M := J S ⊓ Subgroup.centralizer ({s} : Set (KacMatrixGroup K n))
        have he : J (insert s S) = matrixIdentityComponent M := by
          change matrixIdentityComponent (G ⊓ Subgroup.centralizer (insert s S)) =
            matrixIdentityComponent (matrixIdentityComponent (G ⊓ Subgroup.centralizer S) ⊓
              Subgroup.centralizer ({s} : Set (KacMatrixGroup K n)))
          rw [matrixIdentityComponent_inf_eq, inf_assoc, matrixCentralizer_insert]
        have hM : M.map f = M := by
          change ((J S) ⊓ Subgroup.centralizer ({s} : Set (KacMatrixGroup K n))).map
              (Matrix.GeneralLinearGroup.map F.toRingHom) = M
          rw [matrixCentralizer_map_entries, hstable, Set.image_singleton, hsF]
        have hstable' : (J (insert s S)).map f = J (insert s S) := by
          rw [he]
          exact (matrixIdentityComponent_map_entries F M).trans (congrArg matrixIdentityComponent hM)
        have hle' : J (insert s S) ≤ J S := by
          rw [he]
          exact (matrixIdentityComponent_le M).trans inf_le_left
        have hlt : J (insert s S) < J S := by
          apply lt_of_le_of_ne hle'
          intro heq
          apply hnoncentral
          refine Subgroup.mem_centralizer_iff.mpr fun g hg => ?_
          have hg' : g ∈ J (insert s S) := heq.symm ▸ hg
          have hgM := matrixIdentityComponent_le M (he ▸ hg')
          exact Subgroup.mem_centralizer_singleton_iff.mp hgM.2
        have hdim : d (insert s S) < m := by
          rw [← hm]
          exact matrixSubgroupCoheight_lt_of_lt (hJ _).1 (hJ _).2 (hJ _).2 hlt
        have hrec := ih _ hdim (insert s S) rfl hstable'
        rw [he] at hrec
        exact hrec
  exact hind (d S) S rfl hSF

end WeightedTori

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open scoped BigOperators

section RationalIncidence

variable {K : Type} [Field K] {n : ℕ}

/-- The rational vectors in the geometric coordinate space. -/
def MatrixRationalVectors (F : K →+* K) (n : ℕ) := {x : Fin n → K // F ∘ x = x}

theorem finite_matrixRationalVectors {q : ℕ} (F : K →+* K) (hq : 1 < q)
    (hF : ∀ a : K, F a = a ^ q) : Finite (MatrixRationalVectors F n) := by
  let := finite_frobeniusFixedField F hq hF
  exact Finite.of_equiv _ (frobeniusFixedVectorEquiv F n).symm

theorem coordinateAction_map_entries (F : K →+* K) (dual : Bool)
    (g : KacMatrixGroup K n) (x : Fin n → K) :
    F ∘ coordinateAction dual g x =
      coordinateAction dual (Matrix.GeneralLinearGroup.map F g) (F ∘ x) := by
  funext i
  cases dual
  · exact F.map_mulVec g.val x i
  · exact F.map_mulVec (g⁻¹).val.transpose x i

theorem coordinateStabilizer_map_entries_of_fixedVector (F : K ≃+* K)
    {G : Subgroup (KacMatrixGroup K n)} (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G)
    (dual : Bool) (x : MatrixRationalVectors F.toRingHom n) :
    (coordinateStabilizer G dual x.1).map (Matrix.GeneralLinearGroup.map F.toRingHom) =
      coordinateStabilizer G dual x.1 := by
  let f : KacMatrixGroup K n →* KacMatrixGroup K n := Matrix.GeneralLinearGroup.map F.toRingHom
  ext a
  have hf (g : KacMatrixGroup K n) : coordinateAction dual (f g) x.1 = x.1 ↔ coordinateAction dual g x.1 = x.1 := by
    calc
      _ ↔ F.toRingHom ∘ coordinateAction dual g x.1 = F.toRingHom ∘ x.1 := by
        rw [coordinateAction_map_entries, x.2]
      _ ↔ _ := ⟨fun h => funext fun i => F.injective (congrFun h i), congrArg (F.toRingHom ∘ ·)⟩
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨hGF.le ⟨g, hg.1, rfl⟩, (hf g).mpr hg.2⟩
  · intro ha
    have ha' : a ∈ G.map f := hGF.ge ha.1
    obtain ⟨g, hg, rfl⟩ := ha'
    exact ⟨g, ⟨hg, (hf g).mp ha.2⟩, rfl⟩

/-- Count pairs of a rational unipotent element centralizing the torus
and a rational vector fixed by both the torus and that element. -/
noncomputable def matrixTorusIncidenceCount (p : ℕ) (F : K →+* K)
    (G : Subgroup (KacMatrixGroup K n)) (dual : Bool) (T : Subgroup (KacMatrixGroup K n)) : ℕ :=
  Nat.card (Σ u : {u : matrixRationalSubgroup F (G ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n))) //
      IsPrimePowerOrder p (u : KacMatrixGroup K n)},
    {x : MatrixRationalVectors F n // T ≤ coordinateStabilizer G dual x.1 ∧
      coordinateAction dual u.1.1 x.1 = x.1})

set_option maxHeartbeats 500000 in
/-- For a Frobenius-stable geometric torus, the two rational incidence counts
agree by transposing the common fixed-space projection. -/
theorem matrixTorusIncidenceCount_eq_dual {p q : ℕ}
    (F : K ≃+* K) (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    {G T : Subgroup (KacMatrixGroup K n)} (hle : T ≤ G) (hT : IsMatrixTorus T)
    (hTF : T.map (Matrix.GeneralLinearGroup.map F.toRingHom) = T) :
    matrixTorusIncidenceCount p F.toRingHom G false T =
      matrixTorusIncidenceCount p F.toRingHom G true T := by
  classical
  let E := F.toRingHom.eqLocusField (RingHom.id K)
  let ι : E →+* K := E.subtype
  let : Finite E := finite_frobeniusFixedField F.toRingHom hq hF
  let B := Units.val '' (T : Set (KacMatrixGroup K n))
  let U := {u : matrixRationalSubgroup F.toRingHom (G ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n))) //
    IsPrimePowerOrder p (u : KacMatrixGroup K n)}
  let : Finite (matrixRationalSubgroup F.toRingHom (G ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n)))) :=
    finite_matrixRationalSubgroup F.toRingHom hq hF _
  let : Fintype U := Fintype.ofFinite U
  let : Finite (MatrixRationalVectors F.toRingHom n) := finite_matrixRationalVectors F.toRingHom hq hF
  have hι (a : K) : F a = a ↔ a ∈ Set.range ι :=
    ⟨fun h => ⟨⟨a, h⟩, rfl⟩, by rintro ⟨b, rfl⟩; exact b.2⟩
  have hB : F.mapMatrix '' B = B := by
    calc
      _ = Units.val '' (T.map (Matrix.GeneralLinearGroup.map F.toRingHom) : Set (KacMatrixGroup K n)) := by
        change F.mapMatrix '' (Units.val '' (T : Set (KacMatrixGroup K n))) =
          Units.val '' (Matrix.GeneralLinearGroup.map F.toRingHom '' (T : Set (KacMatrixGroup K n)))
        rw [Set.image_image, Set.image_image]
        rfl
      _ = _ := by rw [hTF]
  obtain ⟨P, hP⟩ := hT.diagonal
  have hp (b : Matrix (Fin n) (Fin n) K) (hb : b ∈ B) (i j : Fin n) (hij : i ≠ j) :
      (P.inv * b * P.val) i j = 0 := by
    obtain ⟨t, ht, rfl⟩ := hb
    exact (mem_matrixDiagonalEmbedding_range_iff P t).mp (hP ht) i j hij
  have hfixed (u : U) (dual : Bool) :
      Nat.card {x : MatrixRationalVectors F.toRingHom n //
        T ≤ coordinateStabilizer G dual x.1 ∧ coordinateAction dual u.1.1 x.1 = x.1} =
      let b := frobeniusFixedGeneralLinearEquiv F.toRingHom n ⟨u.1.1, u.1.2.2⟩
      Nat.card {v : Fin n → E // (∀ a ∈ B,
        (if dual then a.transpose else a).mulVec (ι ∘ v) = ι ∘ v) ∧
        (if dual then b.val.transpose else b.val).mulVec v = v} := by
    let b := frobeniusFixedGeneralLinearEquiv F.toRingHom n ⟨u.1.1, u.1.2.2⟩
    have hb : ι.mapMatrix (if dual then b.val.transpose else b.val) =
        if dual then u.1.1.val.transpose else u.1.1.val := by
      cases dual <;> rfl
    let e : MatrixRationalVectors F.toRingHom n ≃ (Fin n → E) :=
      frobeniusFixedVectorEquiv F.toRingHom n
    apply Nat.card_congr (e.subtypeEquiv fun x => ?_)
    change (T ≤ coordinateStabilizer G dual x.1 ∧ coordinateAction dual u.1.1 x.1 = x.1) ↔
      (∀ a ∈ B, (if dual then a.transpose else a).mulVec x.1 = x.1) ∧
      (if dual then b.val.transpose else b.val).mulVec (e x) = e x
    apply and_congr
    · constructor
      · rintro h a ⟨t, ht, rfl⟩
        exact (fixedBy_coe_matrix_iff dual t x.1).mpr (h ht).2
      · intro h t ht
        exact ⟨hle ht, (fixedBy_coe_matrix_iff dual t x.1).mp (h t.val ⟨t, ht, rfl⟩)⟩
    · rw [← fixedBy_coe_matrix_iff, ← hb, funext_iff, funext_iff]
      apply forall_congr' fun i => ?_
      change ((((if dual then b.val.transpose else b.val) : Matrix (Fin n) (Fin n) E).map ι).mulVec (ι ∘ e x)) i =
        ι (e x i) ↔ _
      rw [← ι.map_mulVec, ι.injective.eq_iff]
  unfold matrixTorusIncidenceCount
  change Nat.card (Σ u : U, _) = Nat.card (Σ u : U, _)
  rw [Nat.card_sigma, Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro u _
  rw [hfixed u false, hfixed u true]
  let b := frobeniusFixedGeneralLinearEquiv F.toRingHom n ⟨u.1.1, u.1.2.2⟩
  refine card_fixedSpaces_eq_transpose_of_simultaneousDiagonal ι F hι B P hp hB b.val ?_
  rintro _ ⟨t, ht, rfl⟩
  have hu := Subgroup.mem_centralizer_iff.mp u.1.2.1.2 t ht
  exact congrArg Units.val hu

/-- Count the torus incidence by its rational vectors. The polynomial paths
ensure that the unipotents in each stabilizer centralizer are connected. -/
theorem matrixTorusIncidenceCount_eq_sum_unipotents
    {p q D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime) (F : K →+* K)
    (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D) (hD : 1 ≤ D) (hlarge : (D + 1) * n < p)
    (dual : Bool) (T : Subgroup (KacMatrixGroup K n))
    [Fintype (MatrixRationalVectors F n)]
    [DecidablePred (fun x : MatrixRationalVectors F n => T ≤ coordinateStabilizer G dual x.1)] :
    matrixTorusIncidenceCount p F G dual T =
      ∑ x : MatrixRationalVectors F n,
        if T ≤ coordinateStabilizer G dual x.1 then
          matrixRationalUnipotentCount p F (matrixConnectedCentralizer (coordinateStabilizer G dual x.1) T)
        else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let X := MatrixRationalVectors F n
  let C := Subgroup.centralizer (T : Set (KacMatrixGroup K n))
  let U := {u : matrixRationalSubgroup F (G ⊓ C) // IsPrimePowerOrder p (u : KacMatrixGroup K n)}
  let : Finite (matrixRationalSubgroup F (G ⊓ C)) :=
    finite_matrixRationalSubgroup F hq hF _
  let P (x : X) (u : U) := T ≤ coordinateStabilizer G dual x.1 ∧
    coordinateAction dual u.1.1 x.1 = x.1
  let e : (Σ u : U, {x : X // P x u}) ≃ (Σ x : X, {u : U // P x u}) :=
    { toFun := fun y => ⟨y.2.1, ⟨y.1, y.2.2⟩⟩
      invFun := fun y => ⟨y.2.1, ⟨y.1, y.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (Nat.card_congr e).trans (Nat.card_sigma.trans ?_)
  apply Finset.sum_congr rfl
  intro x _
  by_cases hT : T ≤ coordinateStabilizer G dual x.1
  · rw [if_pos hT]
    let S := coordinateStabilizer G dual x.1
    let J := matrixIdentityComponent (S ⊓ C)
    have hs : HasEquationsOfDegree (S ⊓ C) D :=
      hasEquationsOfDegree_inf_centralizer
        (hasEquationsOfDegree_coordinateStabilizer hG hD dual x.1) hD T
    have hu (u : {u : U // P x u}) : u.1.1.1 ∈ J :=
      mem_matrixIdentityComponent_of_unipotent (Or.inr hlarge) hs
        ⟨⟨u.1.1.2.1.1, u.2.2⟩, u.1.1.2.1.2⟩
        ((isNilpotent_sub_one_iff_pow_prime_pow_eq_one (p := p) u.1.1.1).mpr u.1.2)
    have hj (u : J) : u.1 ∈ S ⊓ C := matrixIdentityComponent_le _ u.2
    exact Nat.card_congr
      { toFun := fun u => ⟨⟨u.1.1.1, hu u, u.1.1.2.2⟩, u.1.2⟩
        invFun := fun u =>
          let h := hj ⟨u.1.1, u.1.2.1⟩
          ⟨⟨⟨u.1.1, ⟨h.1.1, h.2⟩, u.1.2.2⟩, u.2⟩, ⟨hT, h.1.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · rw [if_neg hT]
    let : IsEmpty {u : U // P x u} := ⟨fun u => hT u.2.1⟩
    exact Nat.card_of_isEmpty

/-- Expand the torus incidence using the weighted count in the connected
centralizer of the torus in each vector stabilizer. -/
theorem matrixTorusIncidenceCount_eq_sum_torusWeights
    {p q D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime) (F : K ≃+* K)
    (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D) (hD : 1 ≤ D) (hlarge : (D + 1) * n < p)
    (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G)
    (hcover : MatrixSemisimpleContainment p G) (hconj : MatrixMaximalToriConjugate G)
    (dual : Bool) (T : Subgroup (KacMatrixGroup K n))
    (hTF : T.map (Matrix.GeneralLinearGroup.map F.toRingHom) = T)
    [Fintype (MatrixRationalVectors F.toRingHom n)]
    [DecidablePred (fun x : MatrixRationalVectors F.toRingHom n => T ≤ coordinateStabilizer G dual x.1)] :
    matrixTorusIncidenceCount p F.toRingHom G dual T =
      ∑ x : MatrixRationalVectors F.toRingHom n,
        if T ≤ coordinateStabilizer G dual x.1 then
          matrixRationalTorusWeightSum p F.toRingHom (matrixConnectedCentralizer (coordinateStabilizer G dual x.1) T)
        else 0 := by
  rw [matrixTorusIncidenceCount_eq_sum_unipotents hp F.toRingHom hq hF G hG hD hlarge dual T]
  apply Finset.sum_congr rfl
  intro x _
  by_cases ht : T ≤ coordinateStabilizer G dual x.1
  · rw [if_pos ht, if_pos ht]
    let S := coordinateStabilizer G dual x.1
    have hS : HasEquationsOfDegree S D := hasEquationsOfDegree_coordinateStabilizer hG hD dual x.1
    have hs : S ≤ G := fun _ ha => ha.1
    have hStable : (S ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n))).map (Matrix.GeneralLinearGroup.map F.toRingHom) =
        S ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n)) := by
      rw [matrixCentralizer_map_entries, coordinateStabilizer_map_entries_of_fixedVector F hGF dual x]
      change S ⊓ Subgroup.centralizer (T.map (Matrix.GeneralLinearGroup.map F.toRingHom) : Set (KacMatrixGroup K n)) = _
      rw [hTF]
    have hcStable := (matrixIdentityComponent_map_entries F (S ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n)))).trans
      (congrArg matrixIdentityComponent hStable)
    exact matrixRationalUnipotentCount_eq_torusWeightSum hp F hq hF S hS hD hlarge
      (fun J hJ => hcover J (hJ.trans hs)) (fun J hJ => hconj J (hJ.trans hs)) T hcStable
  · rw [if_neg ht, if_neg ht]

/-- A maximal torus of the connected centralizer of a torus is a maximal
torus of the original group containing that torus. -/
theorem isMatrixMaximalTorus_matrixConnectedCentralizer_iff
    [IsAlgClosed K] {S T U : Subgroup (KacMatrixGroup K n)} (hS : MatrixZariskiClosed S)
    (hT : IsMatrixTorus T) (hTS : T ≤ S) :
    IsMatrixMaximalTorus (matrixConnectedCentralizer S T) U ↔
      IsMatrixMaximalTorus S U ∧ T ≤ U := by
  let C := S ⊓ Subgroup.centralizer (T : Set (KacMatrixGroup K n))
  let J := matrixIdentityComponent C
  have hTC : T ≤ C := le_inf hTS (fun _t ht =>
    Subgroup.mem_centralizer_iff.mpr fun _s hs => (isMatrixTorus_commute hT hs ht).eq)
  have hTJ := le_matrixIdentityComponent_of_irreducible hTC hT.irreducible
  have hJ := (matrixZariskiClosed_irreducible_matrixIdentityComponent
    (matrixZariskiClosed_inf hS (matrixZariskiClosed_centralizer (T : Set (KacMatrixGroup K n))))).1
  constructor
  · intro hU
    have hcent : ∀ t ∈ T, ∀ g ∈ J, Commute t g := fun t ht g hg =>
      Subgroup.mem_centralizer_iff.mp (matrixIdentityComponent_le C hg).2 t ht
    have hTU := le_matrixMaximalTorus_of_central hJ hT hTJ hU hcent
    have hUS : U ≤ S := hU.1.trans ((matrixIdentityComponent_le C).trans inf_le_left)
    exact ⟨(isMatrixMaximalTorus_iff_of_centralizer_intersection hU.2.1 hUS hTU).mp hU, hTU⟩
  · rintro ⟨hU, hTU⟩
    exact (isMatrixMaximalTorus_iff_of_centralizer_intersection hU.2.1 hU.1 hTU).mpr hU

/-- Rational geometric tori can be compared by their underlying subgroups. -/
def MatrixRationalTori (F : K →+* K) (G : Subgroup (KacMatrixGroup K n)) :=
  {T : Subgroup (KacMatrixGroup K n) // T ≤ G ∧ IsMatrixTorus T ∧ T.map (Matrix.GeneralLinearGroup.map F) = T}

private theorem isMatrixMaximalTorus_matrixIdentityComponent_iff
    {S T : Subgroup (KacMatrixGroup K n)} :
    IsMatrixMaximalTorus (matrixIdentityComponent S) T ↔ IsMatrixMaximalTorus S T := by
  have hle (U : Subgroup (KacMatrixGroup K n)) (hU : U ≤ S) (ht : IsMatrixTorus U) :
      U ≤ matrixIdentityComponent S := le_matrixIdentityComponent_of_irreducible hU ht.irreducible
  constructor
  · intro hT
    exact ⟨hT.1.trans (matrixIdentityComponent_le S), hT.2.1,
      fun U hU hu hTU => hT.2.2 U (hle U hU hu) hu hTU⟩
  · intro hT
    exact ⟨hle T hT.1 hT.2.1, hT.2.1, fun U hU hu hTU =>
      hT.2.2 U (hU.trans (matrixIdentityComponent_le S)) hu hTU⟩

/-- Only finitely many rational tori occur as maximal tori of any of the
rational vector or covector stabilizers. -/
theorem finite_rationalTori_maximal_in_coordinateStabilizers
    [IsAlgClosed K] {q D : ℕ} (F : K ≃+* K) (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D) (hD : 1 ≤ D)
    (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G)
    (hconj : MatrixMaximalToriConjugate G) :
    {T : MatrixRationalTori F.toRingHom G | ∃ (dual : Bool) (x : MatrixRationalVectors F.toRingHom n),
      IsMatrixMaximalTorus (coordinateStabilizer G dual x.1) T.1}.Finite := by
  classical
  let X := Bool × MatrixRationalVectors F.toRingHom n
  let : Finite (MatrixRationalVectors F.toRingHom n) := finite_matrixRationalVectors F.toRingHom hq hF
  let P (x : X) := {T : MatrixRationalTori F.toRingHom G |
    IsMatrixMaximalTorus (coordinateStabilizer G x.1 x.2.1) T.1}
  have hf (x : X) : (P x).Finite := by
    let S := coordinateStabilizer G x.1 x.2.1
    let J := matrixIdentityComponent S
    have hs : MatrixZariskiClosed S := by
      obtain ⟨E, _, hE⟩ := hasEquationsOfDegree_coordinateStabilizer hG hD x.1 x.2.1
      exact matrixZariskiClosed_of_isAlgebraic ⟨E, hE⟩
    have hJi := matrixZariskiClosed_irreducible_matrixIdentityComponent hs
    have hJF := (matrixIdentityComponent_map_entries F S).trans
      (congrArg matrixIdentityComponent (coordinateStabilizer_map_entries_of_fixedVector F hGF x.1 x.2))
    have hle : J ≤ G := (matrixIdentityComponent_le S).trans (fun _ hg => hg.1)
    let : Finite (RationalMatrixMaximalTori F.toRingHom J) :=
      (finite_and_card_rationalMatrixMaximalTori F hq hF J hJi.1 hJi.2 hJF
        (hconj J hle hJi.1 hJi.2)).1
    let e (T : P x) : RationalMatrixMaximalTori F.toRingHom J :=
      ⟨T.1.1, isMatrixMaximalTorus_matrixIdentityComponent_iff.mpr T.2, T.1.2.2.2⟩
    let : Finite (P x) := Finite.of_injective e (fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun t : RationalMatrixMaximalTori F.toRingHom J => t.1) h)))
    exact Set.toFinite _
  have he : {T : MatrixRationalTori F.toRingHom G | ∃ (dual : Bool) (x : MatrixRationalVectors F.toRingHom n),
      IsMatrixMaximalTorus (coordinateStabilizer G dual x.1) T.1} = ⋃ x : X, P x := by
    ext T
    constructor
    · rintro ⟨dual, x, h⟩
      exact Set.mem_iUnion.mpr ⟨(dual, x), h⟩
    · intro h
      obtain ⟨⟨dual, x⟩, hx⟩ := Set.mem_iUnion.mp h
      exact ⟨dual, x, hx⟩
  rw [he]
  exact Set.finite_iUnion hf

/-- The contribution of one torus at the vectors whose stabilizer has it
as a maximal torus. -/
noncomputable def matrixMaximalTorusIncidenceWeight (p : ℕ) (F : K →+* K)
    (G : Subgroup (KacMatrixGroup K n)) (dual : Bool) (T : Subgroup (KacMatrixGroup K n)) [Fintype (MatrixRationalVectors F n)] : ℕ := by
  classical
  exact ∑ x : MatrixRationalVectors F n, if IsMatrixMaximalTorus (coordinateStabilizer G dual x.1) T then
    matrixRationalUnipotentCount p F (matrixConnectedCentralizer (coordinateStabilizer G dual x.1) T)
    else 0

set_option maxHeartbeats 600000 in
/-- Reindex the weighted stabilizer count over a finite list of containing tori. -/
theorem matrixTorusIncidenceCount_eq_sum_maximal
    {p q D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime) (F : K ≃+* K)
    (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D) (hD : 1 ≤ D) (hlarge : (D + 1) * n < p)
    (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G)
    (hcover : MatrixSemisimpleContainment p G) (hconj : MatrixMaximalToriConjugate G)
    (dual : Bool) (T : MatrixRationalTori F.toRingHom G)
    [Fintype (MatrixRationalVectors F.toRingHom n)]
    (upper : Finset (MatrixRationalTori F.toRingHom G))
    (hle : ∀ U ∈ upper, T.1 ≤ U.1)
    (hmem : ∀ (x : MatrixRationalVectors F.toRingHom n) (U : MatrixRationalTori F.toRingHom G),
      T.1 ≤ U.1 → IsMatrixMaximalTorus (coordinateStabilizer G dual x.1) U.1 → U ∈ upper) :
    matrixTorusIncidenceCount p F.toRingHom G dual T.1 =
      ∑ U ∈ upper, matrixMaximalTorusIncidenceWeight p F.toRingHom G dual U.1 := by
  classical
  rw [matrixTorusIncidenceCount_eq_sum_torusWeights hp F hq hF G hG hD hlarge hGF hcover hconj dual T.1 T.2.2.2]
  unfold matrixMaximalTorusIncidenceWeight
  rw [Finset.sum_comm (s := upper)]
  apply Finset.sum_congr rfl
  intro x _
  let S := coordinateStabilizer G dual x.1
  let R := MatrixRationalTori F.toRingHom G
  let w (U : R) := matrixRationalUnipotentCount p F.toRingHom (matrixConnectedCentralizer S U.1)
  change (if T.1 ≤ S then matrixRationalTorusWeightSum p F.toRingHom (matrixConnectedCentralizer S T.1) else 0) =
    ∑ U ∈ upper, if IsMatrixMaximalTorus S U.1 then w U else 0
  by_cases hTS : T.1 ≤ S
  · rw [if_pos hTS, ← Finset.sum_filter]
    have hS : MatrixZariskiClosed S := by
      obtain ⟨E, _, hE⟩ := hasEquationsOfDegree_coordinateStabilizer hG hD dual x.1
      exact matrixZariskiClosed_of_isAlgebraic ⟨E, hE⟩
    let J := matrixConnectedCentralizer S T.1
    let V := RationalMatrixMaximalTori F.toRingHom J
    have hmax (U : Subgroup (KacMatrixGroup K n)) : IsMatrixMaximalTorus J U ↔ IsMatrixMaximalTorus S U ∧ T.1 ≤ U :=
      isMatrixMaximalTorus_matrixConnectedCentralizer_iff hS T.2.2.1 hTS
    have hSG : S ≤ G := fun _ hg => hg.1
    let e : V ↪ R :=
      ⟨fun U => ⟨U.1, ((hmax U.1).mp U.2.1).1.1.trans hSG,
          U.2.1.2.1, U.2.2⟩,
        fun _ _ h => Subtype.ext (congrArg (fun t : R => t.1) h)⟩
    let f := upper.filter (fun U => IsMatrixMaximalTorus S U.1)
    have he (U : V) : e U ∈ f := by
      obtain ⟨hUS, hTU⟩ := (hmax U.1).mp U.2.1
      exact Finset.mem_filter.mpr ⟨hmem x (e U) hTU hUS, hUS⟩
    let : Finite V := Finite.of_injective (fun U => (⟨e U, he U⟩ : f))
      (fun _ _ h => e.injective (congrArg (fun t : f => t.1) h))
    let : Fintype V := Fintype.ofFinite V
    have hf : f = Finset.univ.map e := by
      ext U
      constructor
      · intro hU
        obtain ⟨hUp, hUmax⟩ := Finset.mem_filter.mp hU
        let U' : V := ⟨U.1, (hmax U.1).mpr ⟨hUmax, hle U hUp⟩, U.2.2.2⟩
        exact Finset.mem_map.mpr ⟨U', Finset.mem_univ U', Subtype.ext rfl⟩
      · rintro hU
        obtain ⟨U', _, rfl⟩ := Finset.mem_map.mp hU
        exact he U'
    change matrixRationalTorusWeightSum p F.toRingHom J = ∑ U ∈ f, w U
    rw [hf, Finset.sum_map]
    have hfinite (U : V) : Finite (matrixRationalSubgroup F.toRingHom
        (matrixConnectedCentralizer J U.1)) :=
      finite_matrixRationalSubgroup F.toRingHom hq hF _
    let : ∀ U : V, Finite {g : matrixRationalSubgroup F.toRingHom
        (matrixConnectedCentralizer J U.1) // IsPrimePowerOrder p (g : KacMatrixGroup K n)} :=
      fun U => by
        let := hfinite U
        infer_instance
    unfold matrixRationalTorusWeightSum
    rw [Nat.card_sigma]
    apply Finset.sum_congr rfl
    intro U _
    change matrixRationalUnipotentCount p F.toRingHom (matrixConnectedCentralizer J U.1) =
      matrixRationalUnipotentCount p F.toRingHom (matrixConnectedCentralizer S U.1)
    exact congrArg (matrixRationalUnipotentCount p F.toRingHom)
      (matrixIdentityComponent_centralizer_inf_of_le S ((hmax U.1).mp U.2.1).2)
  · rw [if_neg hTS]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro U hU
    exact if_neg (fun h => hTS ((hle U hU).trans h.1))

/-- Descend through the finite collection of rational stabilizer tori to
compare each maximal-torus contribution. -/
theorem matrixMaximalTorusIncidenceWeight_eq_dual
    {p q D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime) (F : K ≃+* K)
    (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D) (hD : 1 ≤ D) (hlarge : (D + 1) * n < p)
    (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G)
    (hcover : MatrixSemisimpleContainment p G) (hconj : MatrixMaximalToriConjugate G)
    [Fintype (MatrixRationalVectors F.toRingHom n)] (T : MatrixRationalTori F.toRingHom G) :
    matrixMaximalTorusIncidenceWeight p F.toRingHom G false T.1 =
      matrixMaximalTorusIncidenceWeight p F.toRingHom G true T.1 := by
  classical
  let R := MatrixRationalTori F.toRingHom G
  let support := (finite_rationalTori_maximal_in_coordinateStabilizers F hq hF G hG hD hGF hconj).toFinset
  let upper (T : R) := insert T (support.filter fun U => T.1 ≤ U.1)
  have hle (T U : R) (h : U ∈ upper T) : T.1 ≤ U.1 := by
    rcases Finset.mem_insert.mp h with rfl | hm
    · exact le_rfl
    · exact (Finset.mem_filter.mp hm).2
  let d (T : R) := matrixSubgroupCoheight T.1 T.2.2.1.irreducible
  let remaining (T : R) := Nat.card (MatrixPairIndices n) - d T
  let w (dual : Bool) (T : R) := matrixMaximalTorusIncidenceWeight p F.toRingHom G dual T.1
  have hs (dual : Bool) (T : R) : matrixTorusIncidenceCount p F.toRingHom G dual T.1 =
      ∑ U ∈ upper T, w dual U := by
    apply matrixTorusIncidenceCount_eq_sum_maximal hp F hq hF G hG hD hlarge hGF hcover hconj
      dual T (upper T) (hle T)
    intro x U hTU hU
    have hUmem : U ∈ support := by
      dsimp only [support]
      rw [Set.Finite.mem_toFinset]
      exact ⟨dual, x, hU⟩
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hUmem, hTU⟩))
  have hr (T U : R) (hm : U ∈ upper T) (hne : U ≠ T) : remaining U < remaining T := by
    have hlt : d T < d U := matrixSubgroupCoheight_lt_of_lt T.2.2.1.closed
      T.2.2.1.irreducible U.2.2.1.irreducible
      (lt_of_le_of_ne (hle T U hm) (fun e => hne (Subtype.ext e.symm)))
    have hb : d U ≤ Nat.card (MatrixPairIndices n) :=
      matrixSubgroupCoheight_le _ U.2.2.1.irreducible
    change Nat.card (MatrixPairIndices n) - d U < Nat.card (MatrixPairIndices n) - d T
    omega
  have heq := eq_of_sum_eq_over_larger_tori remaining upper (w false) (w true)
    (fun T => Finset.mem_insert_self _ _) hr
    (fun T => (hs false T).symm.trans
      ((matrixTorusIncidenceCount_eq_dual F hq hF T.2.1 T.2.2.1 T.2.2.2).trans (hs true T)))
  exact congrFun heq T

/-- Count rational quasifree vectors together with rational unipotents in
their stabilizers. -/
noncomputable def matrixQuasifreeIncidenceCount (p : ℕ) (F : K →+* K)
    (G : Subgroup (KacMatrixGroup K n)) (dual : Bool) [Fintype (MatrixRationalVectors F n)] : ℕ := by
  classical
  exact ∑ x : MatrixRationalVectors F n,
    if S_mo_289073.IsQuasifree G (coordinateAction dual) x.1 then
      matrixRationalUnipotentCount p F (matrixIdentityComponent (coordinateStabilizer G dual x.1))
    else 0

/-- The finite-field quasifree incidence comparison follows from
semisimple containment and geometric maximal-torus conjugacy. -/
theorem matrixQuasifreeIncidenceCount_eq_dual
    {p q D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime) (F : K ≃+* K)
    (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D) (hD : 1 ≤ D) (hlarge : (D + 1) * n < p)
    (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G)
    (hcover : MatrixSemisimpleContainment p G) (hconj : MatrixMaximalToriConjugate G)
    [Fintype (MatrixRationalVectors F.toRingHom n)] :
    matrixQuasifreeIncidenceCount p F.toRingHom G false =
      matrixQuasifreeIncidenceCount p F.toRingHom G true := by
  classical
  let T : MatrixRationalTori F.toRingHom G := ⟨⊥, bot_le, isMatrixTorus_bot, Subgroup.map_bot _⟩
  have he (dual : Bool) : matrixQuasifreeIncidenceCount p F.toRingHom G dual =
      matrixMaximalTorusIncidenceWeight p F.toRingHom G dual T.1 := by
    unfold matrixQuasifreeIncidenceCount matrixMaximalTorusIncidenceWeight
    apply Finset.sum_congr rfl
    intro x _
    let S := coordinateStabilizer G dual x.1
    have hS : MatrixZariskiClosed S := by
      obtain ⟨E, _, hE⟩ := hasEquationsOfDegree_coordinateStabilizer hG hD dual x.1
      exact matrixZariskiClosed_of_isAlgebraic ⟨E, hE⟩
    have ht : S_mo_289073.IsQuasifree G (coordinateAction dual) x.1 ↔ IsMatrixMaximalTorus S T.1 := by
      rw [isQuasifree_iff_all_matrixTori_trivial G dual x.1 hS]
      exact ⟨fun h => ⟨bot_le, isMatrixTorus_bot, fun U hU hUt _ => h U hU hUt⟩,
        fun h U hU hUt => h.2.2 U hU hUt bot_le⟩
    have hC : matrixConnectedCentralizer S T.1 = matrixIdentityComponent S := by
      change matrixIdentityComponent (S ⊓ Subgroup.centralizer ((⊥ : Subgroup (KacMatrixGroup K n)) : Set (KacMatrixGroup K n))) = _
      have hbot : Subgroup.centralizer ((⊥ : Subgroup (KacMatrixGroup K n)) : Set (KacMatrixGroup K n)) = ⊤ := by
        apply top_unique
        intro g _
        apply Subgroup.mem_centralizer_iff.mpr
        intro a ha
        change a ∈ (⊥ : Subgroup (KacMatrixGroup K n)) at ha
        rw [Subgroup.mem_bot.mp ha, one_mul, mul_one]
      rw [hbot, inf_top_eq]
    by_cases h : IsMatrixMaximalTorus S T.1
    · rw [if_pos (ht.mpr h), if_pos h, hC]
    · rw [if_neg (ht.not.mpr h), if_neg h]
  rw [he false, he true]
  exact matrixMaximalTorusIncidenceWeight_eq_dual hp F hq hF G hG hD hlarge hGF hcover hconj T

end RationalIncidence

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open scoped BigOperators

section QuasifreeStabilizers

variable {K : Type} [Field K] {n : ℕ}

/-- For a quasifree stabilizer in large characteristic, its identity
component consists exactly of the prime-power-order elements. -/
theorem mem_matrixIdentityComponent_coordinateStabilizer_iff_of_quasifree
    {p D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime) (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D)
    (hD : 1 ≤ D) (hlarge : (D + 1) * n < p) (hcover : MatrixSemisimpleContainment p G)
    (dual : Bool) {x : Fin n → K} (hx : S_mo_289073.IsQuasifree G (coordinateAction dual) x)
    {g : KacMatrixGroup K n} (hg : g ∈ coordinateStabilizer G dual x) (hfin : IsOfFinOrder g) :
    g ∈ matrixIdentityComponent (coordinateStabilizer G dual x) ↔ IsPrimePowerOrder p g := by
  let : Fact p.Prime := ⟨hp⟩
  let S := coordinateStabilizer G dual x
  let C := matrixIdentityComponent S
  have hd : HasEquationsOfDegree S D := hasEquationsOfDegree_coordinateStabilizer hG hD dual x
  have hs : MatrixZariskiClosed S := by
    obtain ⟨E, _, hE⟩ := hd
    exact matrixZariskiClosed_of_isAlgebraic ⟨E, hE⟩
  have hC := matrixZariskiClosed_irreducible_matrixIdentityComponent hs
  have hCG : C ≤ G := (matrixIdentityComponent_le S).trans (fun _ hs => hs.1)
  have ht : ∀ T ≤ C, IsMatrixTorus T → T = ⊥ := fun T hT hTor =>
    (isQuasifree_iff_all_matrixTori_trivial G dual x hs).mp hx T
      (hT.trans (matrixIdentityComponent_le S)) hTor
  constructor
  · intro h
    let v : C := ⟨g, h⟩
    have hv : IsOfFinOrder v := C.subtype_injective.isOfFinOrder_iff.mp hfin
    have hc (s : C) (hs : p.Coprime (orderOf s)) :
        ∃ T ≤ C, IsMatrixTorus T ∧ s.1 ∈ T := by
      apply hcover C hCG hC.1 hC.2 s.1 s.2
      change p.Coprime (orderOf (C.subtype s))
      rwa [orderOf_injective C.subtype C.subtype_injective]
    obtain ⟨k, hk⟩ := isPrimePowerOrder_of_torusFree_of_semisimple_containment hp C ht hc v hv
    exact ⟨k, congrArg Subtype.val hk⟩
  · intro hu
    exact mem_matrixIdentityComponent_of_unipotent (Or.inr hlarge) hd hg
      ((isNilpotent_sub_one_iff_pow_prime_pow_eq_one (p := p) g).mpr hu)

/-- Recover the rational quasifree incidence as a set of pairs for the
fixed-orbit form of Lang counting. -/
theorem matrixQuasifreeIncidenceCount_eq_card_pair
    {p q D : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime) (F : K →+* K)
    (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D) (hD : 1 ≤ D) (hlarge : (D + 1) * n < p)
    (dual : Bool) [Fintype (MatrixRationalVectors F n)] :
    matrixQuasifreeIncidenceCount p F G dual =
      Nat.card {z : (Fin n → K) × KacMatrixGroup K n //
        S_mo_289073.IsQuasifree G (coordinateAction dual) z.1 ∧
        F ∘ z.1 = z.1 ∧ Matrix.GeneralLinearGroup.map F z.2 = z.2 ∧
        IsPrimePowerOrder p z.2 ∧ z.2 ∈ coordinateStabilizer G dual z.1} := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let X := MatrixRationalVectors F n
  let P (x : X) := S_mo_289073.IsQuasifree G (coordinateAction dual) x.1
  let J (x : X) := matrixIdentityComponent (coordinateStabilizer G dual x.1)
  let U (x : X) := {g : matrixRationalSubgroup F (J x) // IsPrimePowerOrder p (g : KacMatrixGroup K n)}
  let : ∀ x : X, Finite (U x) := fun x => by
    let := finite_matrixRationalSubgroup F hq hF (J x)
    infer_instance
  have hsum : matrixQuasifreeIncidenceCount p F G dual = Nat.card (Σ x : {x : X // P x}, U x.1) := by
    unfold matrixQuasifreeIncidenceCount
    rw [Nat.card_sigma, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    rfl
  have hj (x : X) (g : KacMatrixGroup K n) (hg : g ∈ coordinateStabilizer G dual x.1)
      (hu : IsPrimePowerOrder p g) : g ∈ J x :=
    mem_matrixIdentityComponent_of_unipotent (Or.inr hlarge)
      (hasEquationsOfDegree_coordinateStabilizer hG hD dual x.1) hg
      ((isNilpotent_sub_one_iff_pow_prime_pow_eq_one (p := p) g).mpr hu)
  exact hsum.trans (Nat.card_congr
    { toFun := fun y => ⟨(y.1.1.1, y.2.1.1), y.1.2, y.1.1.2, y.2.1.2.2, y.2.2,
        matrixIdentityComponent_le _ y.2.1.2.1⟩
      invFun := fun z =>
        let x : X := ⟨z.1.1, z.2.2.1⟩
        ⟨⟨x, z.2.1⟩, ⟨⟨z.1.2, hj x z.1.2 z.2.2.2.2.2 z.2.2.2.2.1, z.2.2.2.1⟩, z.2.2.2.2.1⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

end QuasifreeStabilizers

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open Polynomial

section ConjugationFiber

variable {K : Type} [Field K] {n : ℕ}

/-- If a commuting perturbation of a matrix is conjugate to it, the order
of the perturbing element divides the order of the original element. -/
theorem pow_orderOf_eq_one_of_commute_mul_isConj (s c : KacMatrixGroup K n)
    (hcomm : Commute s c) (hconj : IsConj (s * c) s) : c ^ orderOf s = 1 := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  have he : (MulAut.conj g) (s * c) = s := hg
  have hpow : (s * c) ^ orderOf s = 1 := by
    apply (MulAut.conj g).injective
    rw [map_pow, he, pow_orderOf_eq_one, map_one]
  rwa [hcomm.mul_pow, pow_orderOf_eq_one, one_mul] at hpow

private noncomputable def matrixGeometricSumDet (K : Type) [Field K] (n m : ℕ) :
    MvPolynomial (MatrixPairIndices n) K :=
  (∑ j ∈ Finset.range m, pairVariables K n false ^ j).det

private theorem eval_matrixGeometricSumDet (m : ℕ) (g : KacMatrixGroup K n) :
    MvPolynomial.eval (matrixPairEntries g) (matrixGeometricSumDet K n m) =
      (∑ j ∈ Finset.range m, g.val ^ j).det := by
  rw [matrixGeometricSumDet, RingHom.map_det]
  congr 1
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_pow]
  exact congrArg (· ^ j) (eval_pairVariables (matrixPairEntries g) false)

private theorem eval_matrixGeometricSumDet_one (m : ℕ) (hm : (m : K) ≠ 0) :
    MvPolynomial.eval (matrixPairEntries (1 : KacMatrixGroup K n))
      (matrixGeometricSumDet K n m) ≠ 0 := by
  rw [eval_matrixGeometricSumDet]
  change (∑ j ∈ Finset.range m, (1 : Matrix (Fin n) (Fin n) K) ^ j).det ≠ 0
  simp only [one_pow, Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul K, Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_ne_zero _ hm

private theorem matrix_eq_one_of_power_of_geometricSumDet_ne_zero (m : ℕ)
    (g : KacMatrixGroup K n) (hpow : g ^ m = 1)
    (hdet : MvPolynomial.eval (matrixPairEntries g) (matrixGeometricSumDet K n m) ≠ 0) :
    g = 1 := by
  let S := ∑ j ∈ Finset.range m, g.val ^ j
  rw [eval_matrixGeometricSumDet] at hdet
  have hzero : S * (g.val - 1) = 0 := by
    rw [show S * (g.val - 1) = g.val ^ m - 1 from geom_sum_mul _ _,
      ← Units.val_pow_eq_pow_val, hpow, Units.val_one, sub_self]
  have h := congrArg (S⁻¹ * ·) hzero
  rw [← mul_assoc, Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hdet), one_mul, mul_zero] at h
  exact Units.ext (sub_eq_zero.mp h)

/-- The geometric sum is invertible at the identity. On this principal
open the special conjugation fiber is the centralizer times the identity. -/
theorem exists_polynomial_isolating_conjugation_fiber {p : ℕ} [CharP K p]
    (hp : p.Prime) (s : KacMatrixGroup K n) (hps : p.Coprime (orderOf s)) :
    ∃ f : MvPolynomial (MatrixPairIndices n) K,
      MvPolynomial.eval (matrixPairEntries (1 : KacMatrixGroup K n)) f ≠ 0 ∧
      ∀ c g : KacMatrixGroup K n, Commute s c →
        MvPolynomial.eval (matrixPairEntries c) f ≠ 0 →
        (MulAut.conj g (s * c) = s ↔ c = 1 ∧ Commute s g) := by
  have hm : (orderOf s : K) ≠ 0 := fun h =>
    (hp.coprime_iff_not_dvd.mp hps) ((CharP.cast_eq_zero_iff K p _).mp h)
  refine ⟨matrixGeometricSumDet K n (orderOf s), eval_matrixGeometricSumDet_one _ hm,
    fun c g hc hc' => ?_⟩
  constructor
  · intro h
    have hpow := pow_orderOf_eq_one_of_commute_mul_isConj s c hc (isConj_iff.mpr ⟨g, h⟩)
    have he := matrix_eq_one_of_power_of_geometricSumDet_ne_zero _ c hpow hc'
    refine ⟨he, ?_⟩
    rw [he, mul_one, MulAut.conj_apply] at h
    exact ((mul_inv_eq_iff_eq_mul.mp h)).symm
  · rintro ⟨rfl, h⟩
    rw [mul_one, MulAut.conj_apply, ← h.eq, mul_inv_cancel_right]

end ConjugationFiber

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

section AffineFiberDimension

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-361229.R1.H2.R1.H3.lean#L2988
private theorem height_under_integral_goingDown {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Algebra.HasGoingDown A B] (P : Ideal B) [P.IsPrime] :
    P.height = (P.under A).height := by
  let f := PrimeSpectrum.comap (algebraMap A B)
  have hf : StrictMono f := fun _ _ h => Ideal.IsIntegral.comap_lt_comap h
  have hlift : ∀ a : PrimeSpectrum B, ∀ b : PrimeSpectrum A,
      b < f a → ∃ a' : PrimeSpectrum B, a' < a ∧ f a' = b := by
    intro a b hb
    obtain ⟨Q, hQa, hQ, hlo⟩ := Ideal.exists_ideal_lt_liesOver_of_lt
      (p := b.asIdeal) (q := a.asIdeal.under A) a.asIdeal hb
    let : Q.LiesOver b.asIdeal := hlo
    exact ⟨⟨Q, hQ⟩, hQa, PrimeSpectrum.ext_iff.mpr (Q.over_def b.asIdeal).symm⟩
  let a : PrimeSpectrum B := ⟨P, inferInstance⟩
  exact a.height_eq_orderHeight.trans ((Order.height_eq_of_strictMono f hf hlift a).trans
    (f a).height_eq_orderHeight.symm)
private theorem maxHeight_of_equiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (n : ℕ) (h : ∀ P : Ideal B, P.IsMaximal → P.height = n)
    (P : Ideal A) (hP : P.IsMaximal) : P.height = n := by
  let : P.IsMaximal := hP
  exact (e.height_map P).symm.trans (h _ (Ideal.map_isMaximal_of_equiv e))
private theorem maxHeight_polynomial {A : Type*} [CommRing A] [IsNoetherianRing A] [IsJacobsonRing A]
    (n : ℕ) (h : ∀ P : Ideal A, P.IsMaximal → P.height = n)
    (P : Ideal (Polynomial A)) (hP : P.IsMaximal) : P.height = n+1 := by
  let : P.IsMaximal := hP
  let p := P.under A
  have hp : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
  rw [Polynomial.height_eq_height_add_one p P, h p hp]
private theorem height_maximal_mvPolynomial (K : Type*) [Field K] (n : ℕ)
    (P : Ideal (MvPolynomial (Fin n) K)) (hP : P.IsMaximal) : P.height = n := by
  induction n with
  | zero =>
    apply maxHeight_of_equiv (MvPolynomial.isEmptyRingEquiv K (Fin 0)) 0 _ P hP
    intro J hJ
    simp only [(IsSimpleOrder.eq_bot_or_eq_top J).resolve_right hJ.ne_top, Ideal.height_bot, Nat.cast_zero]
  | succ n ih =>
    apply maxHeight_of_equiv (MvPolynomial.finSuccEquiv K n).toRingEquiv (n+1) _ P hP
    intro J hJ
    exact_mod_cast maxHeight_polynomial n ih J hJ
private theorem exists_uniform_maxHeight_of_finiteType_field (K A : Type*) [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] [IsDomain A] :
    ∃ n : ℕ, ∀ P : Ideal A, P.IsMaximal → P.height = n := by
  obtain ⟨n, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let C := MvPolynomial (Fin n) K
  let : Algebra C A := g.toRingHom.toAlgebra
  let : FaithfulSMul C A := (faithfulSMul_iff_algebraMap_injective C A).mpr hg
  let : Algebra.IsIntegral C A := ⟨hint⟩
  refine ⟨n, fun P hP => ?_⟩
  let : P.IsMaximal := hP
  exact (height_under_integral_goingDown (A := C) P).trans
    (height_maximal_mvPolynomial K n (P.under C) (Ideal.IsMaximal.under C P))

/-- Every maximal ideal of an affine domain over a field has height equal
to the dimension of that domain. -/
theorem height_maximal_eq_ringKrullDim_of_finiteType {K A : Type} [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] [IsDomain A]
    (m : Ideal A) [m.IsMaximal] : (m.height : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨n, hn⟩ := exists_uniform_maxHeight_of_finiteType_field K A
  refine le_antisymm (Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top') ?_
  apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
  intro P hP
  rw [hn P hP, hn m inferInstance]

/-- A quotient retaining all primes of the closed fiber below a selected
maximal ideal gives a bound for the source dimension. -/
theorem ringKrullDim_le_add_fiber_of_isMaximal_of_primes_below {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B] [IsDomain B]
    (φ : A →ₐ[K] B) (P : Ideal B) [P.IsMaximal] (L : Ideal B)
    (hL : ∀ J : Ideal B, J.IsPrime → (P.comap φ.toRingHom).map φ.toRingHom ≤ J →
      J ≤ P → L ≤ J) :
    ringKrullDim B ≤ ringKrullDim A + ringKrullDim (B ⧸ L) := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  let : Algebra A B := φ.toRingHom.toAlgebra
  let p := P.under A
  let : p.IsPrime := Ideal.IsPrime.comap (algebraMap A B)
  let : P.LiesOver p := ⟨rfl⟩
  let I := p.map (algebraMap A B)
  have hp : I ≤ P := Ideal.map_comap_le
  let q := Ideal.Quotient.mk I
  let Q := P.map q
  let : Q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
    rwa [Ideal.mk_ker])
  have hq : Q.comap q = P := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr hp]
  let U : PrimeSpectrum (B ⧸ I) := ⟨Q, inferInstance⟩
  have hd : (Q.height : WithBot ℕ∞) ≤ ringKrullDim (B ⧸ L) := by
    rw [U.height_eq_orderHeight, Order.height_eq_krullDim_Iic, ringKrullDim_quotient]
    let f (t : Set.Iic U) : PrimeSpectrum.zeroLocus (L : Set B) :=
      ⟨PrimeSpectrum.comap q t.1, (PrimeSpectrum.mem_zeroLocus _ _).mpr (hL _
        (PrimeSpectrum.comap q t.1).isPrime
        (by intro a ha; change Ideal.Quotient.mk I a ∈ t.1.asIdeal
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show a ∈ I from ha)]; exact t.1.asIdeal.zero_mem)
        (by rw [← hq]; exact Ideal.comap_mono t.2))⟩
    apply Order.krullDim_le_of_strictMono f
    intro a b hab
    change a.1.asIdeal.comap q < b.1.asIdeal.comap q
    rw [lt_iff_le_not_ge, Ideal.comap_le_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.comap_le_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    exact lt_iff_le_not_ge.mp hab
  have h := Ideal.height_le_height_add_of_liesOver p P
  change P.height ≤ p.height + Q.height at h
  rw [← height_maximal_eq_ringKrullDim_of_finiteType (K := K) P]
  calc
    (P.height : WithBot ℕ∞) ≤ ((p.height + Q.height : ℕ∞) : WithBot ℕ∞) :=
      WithBot.coe_le_coe.mpr h
    _ ≤ _ := by
      rw [WithBot.coe_add]
      exact add_le_add (Ideal.height_le_ringKrullDim_of_ne_top ‹p.IsPrime›.ne_top) hd

open MvPolynomial

/-- An irreducible affine set has dimension bounded by the sum of the
dimensions of the image of a principal open and a nonempty fiber in that open. -/
theorem affineCoordinateRing_dim_le_add_image_open_fiber
    {K ι κ : Type} [Field K] [IsAlgClosed K] [Finite ι] [Finite κ]
    (S : Set (ι → K)) (hS : ∃ I : Ideal (MvPolynomial ι K), S = zeroLocus K I)
    [(vanishingIdeal K S).IsPrime] (P : κ → MvPolynomial ι K) {x : ι → K} (hx : x ∈ S)
    (r : MvPolynomial ι K) (hr : eval x r ≠ 0) :
    let F : (ι → K) → (κ → K) := fun y i => eval y (P i)
    ringKrullDim (AffineCoordinateRing S) ≤
      ringKrullDim (AffineCoordinateRing (F '' {y ∈ S | eval y r ≠ 0})) +
        ringKrullDim (AffineCoordinateRing {y ∈ S | F y = F x ∧ eval y r ≠ 0}) := by
  dsimp only
  let F : (ι → K) → (κ → K) := fun y i => eval y (P i)
  let T := F '' S
  let A := AffineCoordinateRing T
  let B := AffineCoordinateRing S
  let mA := Ideal.Quotient.mkₐ K (vanishingIdeal K T)
  let mB := Ideal.Quotient.mkₐ K (vanishingIdeal K S)
  have heval (y : ι → K) (f : MvPolynomial κ K) :
      aeval y (bind₁ P f) = aeval (F y) f := aeval_bind₁ y P f
  let φ : A →ₐ[K] B := Ideal.Quotient.liftₐ _ (mB.comp (bind₁ P)) (fun f hf => by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro y hy
    change aeval y (bind₁ P f) = 0
    rw [heval]
    exact hf _ ⟨y, hy, rfl⟩)
  have hφ (f : MvPolynomial κ K) : φ (mA f) = mB (bind₁ P f) := rfl
  let J := (RingHom.ker (affinePointEval hx).toRingHom).comap φ.toRingHom
  let L := J.map φ.toRingHom
  let Q := L.comap mB.toRingHom
  let U := {y ∈ S | F y = F x}
  have hQ : zeroLocus K Q = U := by
    ext y
    constructor
    · intro hy
      have hyS : y ∈ S := by
        obtain ⟨I, hI⟩ := hS
        rw [hI]
        intro f hf
        apply hy f
        have hf' : f ∈ vanishingIdeal K S := by
          intro a ha
          exact (hI ▸ ha : a ∈ zeroLocus K I) f hf
        change mB f ∈ L
        have hz : mB f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf'
        rw [hz]
        exact L.zero_mem
      refine ⟨hyS, funext fun i => ?_⟩
      let f := X i - C (F x i)
      have hf : mA f ∈ J := by
        change affinePointEval hx (φ (mA f)) = 0
        rw [hφ]
        change aeval x (bind₁ P f) = 0
        rw [heval]
        simp [f]
      have hf' : bind₁ P f ∈ Q := by
        change mB (bind₁ P f) ∈ L
        rw [← hφ]
        exact Ideal.mem_map_of_mem φ.toRingHom hf
      have he := hy (bind₁ P f) hf'
      change aeval y (bind₁ P f) = 0 at he
      rw [heval] at he
      simpa [f, sub_eq_zero] using he
    · rintro ⟨hy, hEq⟩
      have hcomm : (affinePointEval hy).comp φ = (affinePointEval hx).comp φ := by
        apply AlgHom.ext
        intro a
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := vanishingIdeal K T) a
        change affinePointEval hy (φ (mA f)) = affinePointEval hx (φ (mA f))
        rw [hφ]
        change aeval y (bind₁ P f) = aeval x (bind₁ P f)
        rw [heval, heval, hEq]
      have hL : L ≤ RingHom.ker (affinePointEval hy).toRingHom := by
        rw [Ideal.map_le_iff_le_comap]
        intro b hb
        change (affinePointEval hy).comp φ b = 0
        rw [hcomm]
        exact hb
      intro f hf
      exact hL hf
  let U' := {y ∈ S | F y = F x ∧ eval y r ≠ 0}
  let I := vanishingIdeal K U'
  let L' := I.map mB.toRingHom
  have hd : ringKrullDim (B ⧸ L') = ringKrullDim (AffineCoordinateRing U') := by
    have hi : vanishingIdeal K S ≤ I := vanishingIdeal_anti_mono (fun _ hy => hy.1)
    let ψ := Ideal.Quotient.factor hi
    have hker : RingHom.ker ψ = L' := Ideal.Quotient.factor_ker hi
    rw [← hker]
    exact (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.factor_surjective hi)).ringKrullDim
  let E := RingHom.ker (affinePointEval hx).toRingHom
  let : E.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (affinePointEval_surjective hx)
  have hL' (M : Ideal B) (hM : M.IsPrime) (hLM : L ≤ M) (hME : M ≤ E) : L' ≤ M := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    have hmul : r * f ∈ Q.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), hQ]
      rintro y ⟨hy, hFy⟩
      change eval y (r * f) = 0
      rw [map_mul, mul_eq_zero]
      exact or_iff_not_imp_left.mpr fun hr' => hf y ⟨hy, hFy, hr'⟩
    have hQle : Q ≤ M.comap mB.toRingHom := fun _ h => hLM h
    have hfM := (hM.comap mB.toRingHom).radical_le_iff.mpr hQle hmul
    change mB (r * f) ∈ M at hfM
    rw [map_mul] at hfM
    exact (hM.mem_or_mem hfM).resolve_left (fun h => hr (hME h))
  have h := ringKrullDim_le_add_fiber_of_isMaximal_of_primes_below φ E L' hL'
  rw [hd] at h
  have him : vanishingIdeal K (F '' {y ∈ S | eval y r ≠ 0}) = vanishingIdeal K (F '' S) := by
    apply le_antisymm _ (vanishingIdeal_anti_mono (Set.image_mono fun _ hp => hp.1))
    intro f hf
    have hmul : r * bind₁ P f ∈ vanishingIdeal K S := by
      intro y hy
      rw [map_mul, heval, mul_eq_zero]
      exact or_iff_not_imp_left.mpr fun hry => hf _ ⟨y, ⟨hy, hry⟩, rfl⟩
    have hf' := (Ideal.IsPrime.mem_or_mem (I := vanishingIdeal K S) inferInstance hmul).resolve_left
      (fun h => hr (h x hx))
    rintro _ ⟨y, hy, rfl⟩
    have hfy := hf' y hy
    change aeval y (bind₁ P f) = 0 at hfy
    rwa [heval] at hfy
  change ringKrullDim B ≤ ringKrullDim (MvPolynomial κ K ⧸
    vanishingIdeal K (F '' {y ∈ S | eval y r ≠ 0})) + _
  rw [him]
  exact h

/-- Restricting the chosen fiber to a principal open still bounds the source dimension. -/
theorem affineCoordinateRing_dim_le_add_image_fiber
    {K ι κ : Type} [Field K] [IsAlgClosed K] [Finite ι] [Finite κ]
    (S : Set (ι → K)) (hS : ∃ I : Ideal (MvPolynomial ι K), S = zeroLocus K I)
    [(vanishingIdeal K S).IsPrime] (P : κ → MvPolynomial ι K) {x : ι → K} (hx : x ∈ S)
    (r : MvPolynomial ι K) (hr : eval x r ≠ 0) :
    let F : (ι → K) → (κ → K) := fun y i => eval y (P i)
    ringKrullDim (AffineCoordinateRing S) ≤
      ringKrullDim (AffineCoordinateRing (F '' S)) +
        ringKrullDim (AffineCoordinateRing {y ∈ S | F y = F x ∧ eval y r ≠ 0}) := by
  let F : (ι → K) → (κ → K) := fun y i => eval y (P i)
  have hsub : F '' {y ∈ S | eval y r ≠ 0} ⊆ F '' S := Set.image_mono (fun _ hy => hy.1)
  have hdim : ringKrullDim (AffineCoordinateRing (F '' {y ∈ S | eval y r ≠ 0})) ≤
      ringKrullDim (AffineCoordinateRing (F '' S)) :=
    ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective (vanishingIdeal_anti_mono hsub))
  exact (affineCoordinateRing_dim_le_add_image_open_fiber S hS P hx r hr).trans
    (add_le_add hdim le_rfl)

end AffineFiberDimension

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial

section AffineProduct

variable {K ι κ : Type}

/-- Cartesian product of point sets expressed in disjoint affine coordinates. -/
def affineProduct (S : Set (ι → K)) (T : Set (κ → K)) : Set ((ι ⊕ κ) → K) :=
  {z | z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ T}

theorem sumElim_mem_affineProduct {S : Set (ι → K)} {T : Set (κ → K)} {x : ι → K} {y : κ → K}
    (hx : x ∈ S) (hy : y ∈ T) : Sum.elim x y ∈ affineProduct S T := ⟨hx, hy⟩

private theorem affineProduct_eq_sumElim (z : (ι ⊕ κ) → K) :
    Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
  funext i
  cases i <;> rfl

variable [Field K]

private theorem eval_affineProduct_left (x : ι → K) (y : κ → K) (f : MvPolynomial (ι ⊕ κ) K) :
    eval x (bind₁ (Sum.elim X (C ∘ y)) f) = eval (Sum.elim x y) f := by
  change aeval x (bind₁ (Sum.elim X (C ∘ y)) f) = aeval (Sum.elim x y) f
  rw [aeval_bind₁]
  congr 2
  funext i
  cases i <;> simp

private theorem eval_affineProduct_right (x : ι → K) (y : κ → K) (f : MvPolynomial (ι ⊕ κ) K) :
    eval y (bind₁ (Sum.elim (C ∘ x) X) f) = eval (Sum.elim x y) f := by
  change aeval y (bind₁ (Sum.elim (C ∘ x) X) f) = aeval (Sum.elim x y) f
  rw [aeval_bind₁]
  congr 2
  funext i
  cases i <;> simp

private theorem exists_eval_ne_zero_of_not_mem_vanishingIdeal {S : Set (ι → K)}
    {f : MvPolynomial ι K} (h : f ∉ vanishingIdeal K S) :
    ∃ x ∈ S, eval x f ≠ 0 := by
  by_contra! hn
  exact h hn

private theorem exists_eval_mul_ne_zero_of_not_mem_vanishingIdeal {S : Set (ι → K)}
    [(vanishingIdeal K S).IsPrime]
    {f g : MvPolynomial ι K} (hf : f ∉ vanishingIdeal K S) (hg : g ∉ vanishingIdeal K S) :
    ∃ x ∈ S, eval x f ≠ 0 ∧ eval x g ≠ 0 := by
  have hp : f * g ∉ vanishingIdeal K S := fun h =>
    (Ideal.IsPrime.mem_or_mem (I := vanishingIdeal K S) inferInstance h).elim hf hg
  obtain ⟨x, hx, h⟩ := exists_eval_ne_zero_of_not_mem_vanishingIdeal hp
  rw [map_mul, mul_ne_zero_iff] at h
  exact ⟨x, hx, h⟩

/-- Products of irreducible affine point sets are irreducible. -/
theorem vanishingIdeal_affineProduct_isPrime (S : Set (ι → K)) (T : Set (κ → K))
    [(vanishingIdeal K S).IsPrime] [(vanishingIdeal K T).IsPrime] :
    (vanishingIdeal K (affineProduct S T)).IsPrime := by
  have hS : (1 : MvPolynomial ι K) ∉ vanishingIdeal K S := fun h => Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
  have hT : (1 : MvPolynomial κ K) ∉ vanishingIdeal K T := fun h => Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
  obtain ⟨x₀, hx₀, _⟩ := exists_eval_ne_zero_of_not_mem_vanishingIdeal hS
  obtain ⟨y₀, hy₀, _⟩ := exists_eval_ne_zero_of_not_mem_vanishingIdeal hT
  refine ⟨fun h => ?_, fun {f g} h => ?_⟩
  · have h1 : (1 : MvPolynomial (ι ⊕ κ) K) ∈ vanishingIdeal K (affineProduct S T) :=
      h ▸ Submodule.mem_top
    have h0 := h1 _ (sumElim_mem_affineProduct hx₀ hy₀)
    simp at h0
  · by_contra! hn
    obtain ⟨z₁, hz₁, hf⟩ := exists_eval_ne_zero_of_not_mem_vanishingIdeal hn.1
    obtain ⟨z₂, hz₂, hg⟩ := exists_eval_ne_zero_of_not_mem_vanishingIdeal hn.2
    let f' := bind₁ (Sum.elim X (C ∘ (z₁ ∘ Sum.inr))) f
    let g' := bind₁ (Sum.elim X (C ∘ (z₂ ∘ Sum.inr))) g
    have hf' : f' ∉ vanishingIdeal K S := fun hh => hf (by
      have hz := hh _ hz₁.1
      change eval (z₁ ∘ Sum.inl) (bind₁ (Sum.elim X (C ∘ (z₁ ∘ Sum.inr))) f) = 0 at hz
      rwa [eval_affineProduct_left, affineProduct_eq_sumElim] at hz)
    have hg' : g' ∉ vanishingIdeal K S := fun hh => hg (by
      have hz := hh _ hz₂.1
      change eval (z₂ ∘ Sum.inl) (bind₁ (Sum.elim X (C ∘ (z₂ ∘ Sum.inr))) g) = 0 at hz
      rwa [eval_affineProduct_left, affineProduct_eq_sumElim] at hz)
    obtain ⟨x, hx, hfx, hgx⟩ := exists_eval_mul_ne_zero_of_not_mem_vanishingIdeal hf' hg'
    let f'' := bind₁ (Sum.elim (C ∘ x) X) f
    let g'' := bind₁ (Sum.elim (C ∘ x) X) g
    have hf'' : f'' ∉ vanishingIdeal K T := fun hh => hfx (by
      have hz := hh _ hz₁.2
      change eval (z₁ ∘ Sum.inr) (bind₁ (Sum.elim (C ∘ x) X) f) = 0 at hz
      rw [eval_affineProduct_right] at hz
      change eval x (bind₁ (Sum.elim X (C ∘ (z₁ ∘ Sum.inr))) f) = 0
      rwa [eval_affineProduct_left])
    have hg'' : g'' ∉ vanishingIdeal K T := fun hh => hgx (by
      have hz := hh _ hz₂.2
      change eval (z₂ ∘ Sum.inr) (bind₁ (Sum.elim (C ∘ x) X) g) = 0 at hz
      rw [eval_affineProduct_right] at hz
      change eval x (bind₁ (Sum.elim X (C ∘ (z₂ ∘ Sum.inr))) g) = 0
      rwa [eval_affineProduct_left])
    obtain ⟨y, hy, hfy, hgy⟩ := exists_eval_mul_ne_zero_of_not_mem_vanishingIdeal hf'' hg''
    change eval y (bind₁ (Sum.elim (C ∘ x) X) f) ≠ 0 at hfy
    change eval y (bind₁ (Sum.elim (C ∘ x) X) g) ≠ 0 at hgy
    rw [eval_affineProduct_right] at hfy hgy
    have hz := h (Sum.elim x y) (sumElim_mem_affineProduct hx hy)
    change eval (Sum.elim x y) (f * g) = 0 at hz
    rw [map_mul] at hz
    exact (mul_eq_zero.mp hz).elim hfy hgy

/-- Products of affine algebraic sets are affine algebraic in disjoint
coordinates. -/
theorem affineProduct_isAlgebraic {S : Set (ι → K)} {T : Set (κ → K)}
    (hS : ∃ I : Ideal (MvPolynomial ι K), S = zeroLocus K I)
    (hT : ∃ J : Ideal (MvPolynomial κ K), T = zeroLocus K J) :
    ∃ I : Ideal (MvPolynomial (ι ⊕ κ) K), affineProduct S T = zeroLocus K I := by
  obtain ⟨I, rfl⟩ := hS
  obtain ⟨J, rfl⟩ := hT
  let l : MvPolynomial ι K →ₐ[K] MvPolynomial (ι ⊕ κ) K := rename Sum.inl
  let r : MvPolynomial κ K →ₐ[K] MvPolynomial (ι ⊕ κ) K := rename Sum.inr
  refine ⟨I.map l.toRingHom ⊔ J.map r.toRingHom, ?_⟩
  ext z
  change (z ∘ Sum.inl ∈ zeroLocus K I ∧ z ∘ Sum.inr ∈ zeroLocus K J) ↔ _
  constructor
  · rintro ⟨hl, hr⟩
    have hl' : I ≤ (RingHom.ker (eval z)).comap l.toRingHom := by
      intro f hf
      change eval z (rename Sum.inl f) = 0
      rw [eval_rename]
      exact hl f hf
    have hr' : J ≤ (RingHom.ker (eval z)).comap r.toRingHom := by
      intro f hf
      change eval z (rename Sum.inr f) = 0
      rw [eval_rename]
      exact hr f hf
    exact sup_le (Ideal.map_le_iff_le_comap.mpr hl') (Ideal.map_le_iff_le_comap.mpr hr')
  · intro hz
    refine ⟨fun f hf => ?_, fun f hf => ?_⟩
    · change eval (z ∘ Sum.inl) f = 0
      rw [← eval_rename Sum.inl z]
      exact hz _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem l.toRingHom hf))
    · change eval (z ∘ Sum.inr) f = 0
      rw [← eval_rename Sum.inr z]
      exact hz _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem r.toRingHom hf))

private noncomputable def affinePolynomialsToCoordinateRing (S : Set (ι → K))
    (P : κ → MvPolynomial ι K) : MvPolynomial κ K →ₐ[K] AffineCoordinateRing S :=
  (Ideal.Quotient.mkₐ K (vanishingIdeal K S)).comp (bind₁ P)

private theorem affinePolynomialsToCoordinateRing_eq_zero_iff (S : Set (ι → K))
    (P : κ → MvPolynomial ι K) (f : MvPolynomial κ K) :
    affinePolynomialsToCoordinateRing S P f = 0 ↔
      f ∈ vanishingIdeal K ((fun y i => eval y (P i)) '' S) := by
  change Ideal.Quotient.mk _ (bind₁ P f) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    change aeval (fun i => aeval x (P i)) f = 0
    rw [← aeval_bind₁ x P]
    exact h x hx
  · intro h x hx
    rw [aeval_bind₁]
    exact h _ ⟨x, hx, rfl⟩

/-- Pullback identifies the image coordinate ring with a subalgebra of
the source coordinate ring. -/
noncomputable def affineCoordinateRingPullback (S : Set (ι → K))
    (P : κ → MvPolynomial ι K) :
    AffineCoordinateRing ((fun y i => eval y (P i)) '' S) →ₐ[K] AffineCoordinateRing S :=
  Ideal.Quotient.liftₐ _ (affinePolynomialsToCoordinateRing S P) (fun f =>
    (affinePolynomialsToCoordinateRing_eq_zero_iff S P f).mpr)

theorem affineCoordinateRingPullback_injective (S : Set (ι → K)) (P : κ → MvPolynomial ι K) :
    Function.Injective (affineCoordinateRingPullback S P) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    ((affinePolynomialsToCoordinateRing_eq_zero_iff S P f).mp ha)

private theorem ringKrullDim_le_of_injective_finiteType_domains {A B : Type}
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra K A] [Algebra K B]
    [Algebra.FiniteType K A] [Algebra.FiniteType K B] (φ : A →ₐ[K] B) (hφ : Function.Injective φ) :
    ringKrullDim A ≤ ringKrullDim B := by
  obtain ⟨d, hd, ht⟩ := exists_dimension_eq_trdeg (K := K) (A := A)
  obtain ⟨e, he, hu⟩ := exists_dimension_eq_trdeg (K := K) (A := B)
  rw [hd, he]
  have h := trdeg_le_of_injective φ hφ
  rw [ht, hu] at h
  exact_mod_cast h

/-- A polynomial image of an irreducible affine set has dimension at
most the dimension of that set. -/
theorem affineCoordinateRing_dim_image_le [Finite ι] [Finite κ]
    (S : Set (ι → K)) [(vanishingIdeal K S).IsPrime] (P : κ → MvPolynomial ι K) :
    ringKrullDim (AffineCoordinateRing ((fun y i => eval y (P i)) '' S)) ≤
      ringKrullDim (AffineCoordinateRing S) := by
  let pull := affineCoordinateRingPullback S P
  let : IsDomain (AffineCoordinateRing S) := Ideal.Quotient.isDomain _
  let : IsDomain (AffineCoordinateRing ((fun y i => eval y (P i)) '' S)) :=
    Function.Injective.isDomain pull (affineCoordinateRingPullback_injective S P)
  exact ringKrullDim_le_of_injective_finiteType_domains pull (affineCoordinateRingPullback_injective S P)

end AffineProduct

section AffineSetDimension

variable {K ι : Type} [Field K]

/-- Inclusion of affine point sets induces a quotient of coordinate rings. -/
theorem affineCoordinateRing_dim_mono {S T : Set (ι → K)} (h : S ⊆ T) :
    ringKrullDim (AffineCoordinateRing S) ≤ ringKrullDim (AffineCoordinateRing T) :=
  ringKrullDim_le_of_surjective _
    (Ideal.Quotient.factor_surjective (vanishingIdeal_anti_mono (k := K) h))

/-- A finite cover by sets of bounded dimension bounds the dimension of
the covered set. -/
theorem affineCoordinateRing_dim_le_of_finite_cover {J : Type} [Finite J]
    {S : Set (ι → K)} (T : J → Set (ι → K)) {d : WithBot ℕ∞}
    (hST : S ⊆ ⋃ j, T j) (hT : ∀ j, ringKrullDim (AffineCoordinateRing (T j)) ≤ d) :
    ringKrullDim (AffineCoordinateRing S) ≤ d := by
  classical
  let : Fintype J := Fintype.ofFinite J
  apply (affineCoordinateRing_dim_mono hST).trans
  rw [show (⋃ j, T j) = ⋃ j ∈ (Finset.univ : Finset J), T j by ext; simp]
  exact affineCoordinateRing_dim_le_of_finset_cover Finset.univ T d (fun j _ => hT j)

/-- An affine subset of the same dimension as an irreducible ambient
affine set is Zariski dense in it. -/
theorem vanishingIdeal_eq_of_affineCoordinateRing_dim_le [Finite ι]
    {S T : Set (ι → K)} [(vanishingIdeal K T).IsPrime] (h : S ⊆ T)
    (hd : ringKrullDim (AffineCoordinateRing T) ≤ ringKrullDim (AffineCoordinateRing S)) :
    vanishingIdeal K S = vanishingIdeal K T := by
  let I := vanishingIdeal K T
  let J := vanishingIdeal K S
  let hIJ : I ≤ J := vanishingIdeal_anti_mono h
  let A := AffineCoordinateRing T
  let : IsDomain A := Ideal.Quotient.isDomain _
  by_contra hne
  obtain ⟨f, hf, hf'⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hIJ (Ne.symm hne))
  let a : A := Ideal.Quotient.mk I f
  have ha : a ≠ 0 := fun h0 => hf' (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hb : Ideal.Quotient.factor hIJ a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
  have hs := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hIJ)
    (Ideal.Quotient.factor_surjective hIJ) (mem_nonZeroDivisors_of_ne_zero ha) hb
  obtain ⟨d, hdA, _⟩ := exists_dimension_eq_trdeg (K := K) (A := A)
  have hh : ringKrullDim A + 1 ≤ ringKrullDim A := (add_le_add hd le_rfl).trans hs
  rw [hdA, ← Nat.cast_one, ← Nat.cast_add] at hh
  exact (Nat.not_succ_le_self d) (by exact_mod_cast hh)

end AffineSetDimension

theorem affineCoordinateRing_add_le_dim_of_fibers
    {K ι κ : Type} [Field K] [Infinite K] [Finite ι] [Finite κ] {e d : ℕ}
    (S : Set ((ι ⊕ κ) → K))
    (T : Set (ι → K))
    (hT : (e : WithBot ℕ∞) ≤ ringKrullDim (AffineCoordinateRing T))
    (h : ∀ x ∈ T, (d : WithBot ℕ∞) ≤ ringKrullDim (AffineCoordinateRing {y | Sum.elim x y ∈ S})) :
    ((e + d : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (AffineCoordinateRing S) := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  let V (x : ι → K) := {y : κ → K | Sum.elim x y ∈ S}
  let T' (j : Fin d → κ) := {x ∈ T |
    vanishingIdeal K ((fun y : κ → K => y ∘ j) '' V x) = ⊥}
  have hcover : T ⊆ ⋃ j, T' j := by
    intro x hx
    obtain ⟨j, hj⟩ := (affineCoordinateRing_dim_ge_iff_dense_coordinate_projection (V x)).mp (h x hx)
    exact Set.mem_iUnion.mpr ⟨j, hx, hj⟩
  have hex : ∃ j, (e : WithBot ℕ∞) ≤ ringKrullDim (AffineCoordinateRing (T' j)) := by
    by_contra! hn
    let f (j : Fin d → κ) := ringKrullDim (AffineCoordinateRing (T' j))
    let D := Finset.univ.sup f
    have ht : ringKrullDim (AffineCoordinateRing T) ≤ D :=
      affineCoordinateRing_dim_le_of_finite_cover T' hcover
        (fun j => Finset.le_sup (f := f) (Finset.mem_univ j))
    have hD : D < (e : WithBot ℕ∞) :=
      (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr (fun j _ => hn j)
    exact (not_lt_of_ge hT) (ht.trans_lt hD)
  obtain ⟨j, hj⟩ := hex
  obtain ⟨i, hi⟩ := (affineCoordinateRing_dim_ge_iff_dense_coordinate_projection (T' j)).mp hj
  let p : Fin e ⊕ Fin d → ι ⊕ κ := Sum.map i j
  let F : ((ι ⊕ κ) → K) → (Fin e ⊕ Fin d → K) := fun z => z ∘ p
  have hF : vanishingIdeal K (F '' S) = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    apply Ideal.mem_bot.mpr
    apply MvPolynomial.funext
    intro z
    let v : Fin d → K := z ∘ Sum.inr
    let g := bind₁ (Sum.elim X (C ∘ v)) f
    have hg : g ∈ vanishingIdeal K ((fun x : ι → K => x ∘ i) '' T' j) := by
      rintro _ ⟨x, hx, rfl⟩
      change eval (x ∘ i) g = 0
      rw [eval_affineProduct_left]
      have hf' : bind₁ (Sum.elim (C ∘ (x ∘ i)) X) f ∈
          vanishingIdeal K ((fun y : κ → K => y ∘ j) '' V x) := by
        rintro _ ⟨y, hy, rfl⟩
        change eval (y ∘ j) (bind₁ _ f) = 0
        rw [eval_affineProduct_right]
        have he : Sum.elim (x ∘ i) (y ∘ j) = F (Sum.elim x y) := by
          funext t; cases t <;> rfl
        rw [he]
        exact hf _ ⟨_, hy, rfl⟩
      rw [hx.2, Ideal.mem_bot] at hf'
      rw [← eval_affineProduct_right, hf', map_zero]
    rw [hi, Ideal.mem_bot] at hg
    change eval z f = 0
    rw [← affineProduct_eq_sumElim z, ← eval_affineProduct_left]
    change eval (z ∘ Sum.inl) g = 0
    rw [hg, map_zero]
  let ed : Fin (e + d) ≃ Fin e ⊕ Fin d := finSumFinEquiv.symm
  apply (affineCoordinateRing_dim_ge_iff_dense_coordinate_projection S).mpr
  refine ⟨p ∘ ed, ?_⟩
  rw [show (fun x : (ι ⊕ κ) → K => x ∘ p ∘ ed) '' S =
      (fun y : (Fin e ⊕ Fin d) → K => y ∘ ed) '' (F '' S) by
    rw [Set.image_image]
    rfl]
  apply eq_bot_iff.mpr
  intro f hf
  apply Ideal.mem_bot.mpr
  have hf' : rename ed f ∈ vanishingIdeal K (F '' S) := by
    intro y hy
    change eval y (rename ed f) = 0
    rw [eval_rename]
    exact hf _ ⟨y, hy, rfl⟩
  rw [hF, Ideal.mem_bot] at hf'
  exact rename_injective _ ed.injective (hf'.trans (map_zero _).symm)

/-- The lower bound on fiber dimensions applies to Cartesian products. -/
theorem add_dim_le_affineProduct_dim {K ι κ : Type} [Field K] [Infinite K] [Finite ι] [Finite κ]
    (S : Set (ι → K)) (T : Set (κ → K))
    [(vanishingIdeal K S).IsPrime] [(vanishingIdeal K T).IsPrime] :
    ringKrullDim (AffineCoordinateRing S) + ringKrullDim (AffineCoordinateRing T) ≤
      ringKrullDim (AffineCoordinateRing (affineProduct S T)) := by
  let : IsDomain (AffineCoordinateRing S) := Ideal.Quotient.isDomain _
  let : IsDomain (AffineCoordinateRing T) := Ideal.Quotient.isDomain _
  obtain ⟨e, he, _⟩ := exists_dimension_eq_trdeg (K := K) (A := AffineCoordinateRing S)
  obtain ⟨d, hd, _⟩ := exists_dimension_eq_trdeg (K := K) (A := AffineCoordinateRing T)
  rw [he, hd, ← Nat.cast_add]
  refine affineCoordinateRing_add_le_dim_of_fibers (affineProduct S T) S he.ge fun x hx => ?_
  have hf : {y | Sum.elim x y ∈ affineProduct S T} = T := by
    ext y
    change ((fun i => x i) ∈ S ∧ (fun i => y i) ∈ T) ↔ y ∈ T
    exact and_iff_right hx
  rw [hf]
  exact hd.ge

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial

section MatrixConjugationDominance

variable {K : Type} [Field K] {n : ℕ}

private theorem matrixPairEntries_injective :
    Function.Injective (matrixPairEntries (K := K) (n := n)) := by
  intro g h he
  apply Units.ext
  ext i j
  exact congrFun he (false, i, j)

private noncomputable def matrixConjugationPairPolynomials (s : KacMatrixGroup K n) :
    MatrixPairIndices n → MvPolynomial (MatrixPairIndices n ⊕ MatrixPairIndices n) K
  | (false, i, j) =>
    (matrixPairVariablesAt K n Sum.inl false * s.val.map C *
      matrixPairVariablesAt K n Sum.inr false * matrixPairVariablesAt K n Sum.inl true :
        Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n ⊕ MatrixPairIndices n) K)) i j
  | (true, i, j) =>
    (matrixPairVariablesAt K n Sum.inl false * matrixPairVariablesAt K n Sum.inr true *
      s.inv.map C * matrixPairVariablesAt K n Sum.inl true :
        Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n ⊕ MatrixPairIndices n) K)) i j

private theorem eval_matrixConjugationPairPolynomials
    (s g c : KacMatrixGroup K n) (x : (MatrixPairIndices n ⊕ MatrixPairIndices n) → K)
    (hg : x ∘ Sum.inl = matrixPairEntries g) (hc : x ∘ Sum.inr = matrixPairEntries c) :
    (fun i => eval x (matrixConjugationPairPolynomials s i)) =
      matrixPairEntries (MulAut.conj g (s * c)) := by
  funext bi
  obtain ⟨b, i, j⟩ := bi
  cases b
  · change (((matrixPairVariablesAt K n Sum.inl false * s.val.map C *
        matrixPairVariablesAt K n Sum.inr false * matrixPairVariablesAt K n Sum.inl true).map (eval x)) i j) = _
    simp only [Matrix.map_mul, eval_matrixPairVariablesAt, eval_matrix_C, hg, hc,
      pairMatrix, matrixPairEntries, MulAut.conj_apply, Units.val_mul, mul_assoc]
    rfl
  · change (((matrixPairVariablesAt K n Sum.inl false * matrixPairVariablesAt K n Sum.inr true *
        s.inv.map C * matrixPairVariablesAt K n Sum.inl true).map (eval x)) i j) = _
    simp only [Matrix.map_mul, eval_matrixPairVariablesAt, eval_matrix_C, hg, hc, pairMatrix, matrixPairEntries]
    change _ = ((g * (s * c) * g⁻¹)⁻¹).val i j
    simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
    rfl

private theorem matrixConjugationPair_range (J C : Subgroup (KacMatrixGroup K n))
    (s : KacMatrixGroup K n) :
    (fun x i => eval x (matrixConjugationPairPolynomials s i)) ''
        affineProduct (matrixPairLocus J) (matrixPairLocus C) =
      Set.range (fun gc : J × C => matrixPairEntries (MulAut.conj gc.1.1 (s * gc.2.1))) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨g, hg⟩ := hz.1
    obtain ⟨c, hc⟩ := hz.2
    exact ⟨(g, c), (eval_matrixConjugationPairPolynomials s g.1 c.1 z hg.symm hc.symm).symm⟩
  · rintro ⟨⟨g, c⟩, rfl⟩
    exact ⟨_, sumElim_mem_affineProduct ⟨g, rfl⟩ ⟨c, rfl⟩,
      eval_matrixConjugationPairPolynomials s g.1 c.1 _ rfl rfl⟩

private noncomputable def matrixTranslateAndOnePolynomials (g : KacMatrixGroup K n) :
    MatrixPairIndices n ⊕ MatrixPairIndices n → MvPolynomial (MatrixPairIndices n) K
  | Sum.inl (false, i, j) =>
    (g.val.map C * matrixPairVariablesAt K n id false :
      Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K)) i j
  | Sum.inl (true, i, j) =>
    (matrixPairVariablesAt K n id true * g.inv.map C :
      Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K)) i j
  | Sum.inr i => C (matrixPairEntries (1 : KacMatrixGroup K n) i)

private theorem eval_matrixTranslateAndOnePolynomials
    (g h : KacMatrixGroup K n) :
    (fun i => eval (matrixPairEntries h) (matrixTranslateAndOnePolynomials g i)) =
      Sum.elim (matrixPairEntries (g * h)) (matrixPairEntries (1 : KacMatrixGroup K n)) := by
  funext i
  rcases i with ⟨b, i, j⟩ | i
  · cases b
    · change ((g.val.map C * matrixPairVariablesAt K n id false).map (eval (matrixPairEntries h))) i j = _
      rw [Matrix.map_mul, eval_matrix_C, eval_matrixPairVariablesAt]
      rfl
    · change ((matrixPairVariablesAt K n id true * g.inv.map C).map (eval (matrixPairEntries h))) i j = _
      rw [Matrix.map_mul, eval_matrix_C, eval_matrixPairVariablesAt]
      rfl
  · exact eval_C _

/-- The coordinate-pair locus of a closed matrix group with a second
matrix fixed to the identity has dimension at most that of the identity
component of the group. -/
private theorem dim_matrixPairLocus_times_one_le_identityComponent
    (G : Subgroup (KacMatrixGroup K n)) (hG : MatrixZariskiClosed G) :
    ringKrullDim (AffineCoordinateRing
      (Set.range fun g : G => Sum.elim (matrixPairEntries g.1)
        (matrixPairEntries (1 : KacMatrixGroup K n)))) ≤
      ringKrullDim (AffineCoordinateRing (matrixPairLocus (matrixIdentityComponent G))) := by
  classical
  let H := matrixIdentityComponent G
  let N := H.subgroupOf G
  let : N.Normal := (matrixIdentityComponent_normal_finite G).1
  let : Finite (G ⧸ N) := (matrixIdentityComponent_normal_finite G).2
  let repr (q : G ⧸ N) : G := Classical.choose (QuotientGroup.mk'_surjective N q)
  have hrepr (q : G ⧸ N) : QuotientGroup.mk' N (repr q) = q :=
    Classical.choose_spec (QuotientGroup.mk'_surjective N q)
  let T (q : G ⧸ N) := (fun x i => eval x (matrixTranslateAndOnePolynomials (repr q).1 i)) '' matrixPairLocus H
  let : (vanishingIdeal K (matrixPairLocus H)).IsPrime :=
    (matrixZariski_irreducible_univ_iff H).mp (matrixZariskiClosed_irreducible_matrixIdentityComponent hG).2
  apply affineCoordinateRing_dim_le_of_finite_cover T
  · rintro z ⟨g, rfl⟩
    let q := QuotientGroup.mk' N g
    let a : G := (repr q)⁻¹ * g
    have ha : a ∈ N := QuotientGroup.eq.mp (hrepr q)
    have he : repr q * a = g := by simp [a]
    refine Set.mem_iUnion.mpr ⟨q, _, ⟨⟨a.1, ha⟩, rfl⟩, ?_⟩
    change (fun i => eval (matrixPairEntries a.1) (matrixTranslateAndOnePolynomials (repr q).1 i)) =
      Sum.elim (matrixPairEntries g.1) (matrixPairEntries (1 : KacMatrixGroup K n))
    rw [eval_matrixTranslateAndOnePolynomials, show (repr q).1 * a.1 = g.1 from congrArg Subtype.val he]
  · intro q
    exact affineCoordinateRing_dim_image_le (matrixPairLocus H) (matrixTranslateAndOnePolynomials (repr q).1)

/-- For a finite-order prime-to-characteristic matrix in a closed irreducible
group, conjugates of its coset of the connected centralizer are Zariski dense. -/
theorem vanishingIdeal_matrixConjugation_connectedCentralizer_eq
    {p : ℕ} [CharP K p] [IsAlgClosed K] (hp : p.Prime)
    (J : Subgroup (KacMatrixGroup K n)) (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ)
    (s : J) (hps : p.Coprime (orderOf s.1)) :
    let C := matrixIdentityComponent (J ⊓ Subgroup.centralizer {s.1})
    vanishingIdeal K (Set.range fun gc : J × C =>
      matrixPairEntries (MulAut.conj gc.1.1 (s.1 * gc.2.1))) =
      vanishingIdeal K (matrixPairLocus J) := by
  classical
  let G := J ⊓ Subgroup.centralizer ({s.1} : Set (KacMatrixGroup K n))
  let C := matrixIdentityComponent G
  let A := matrixPairLocus J
  let B := matrixPairLocus C
  let S := affineProduct A B
  let P := matrixConjugationPairPolynomials s.1
  let F := fun x i => eval x (P i)
  let x := Sum.elim (matrixPairEntries (1 : KacMatrixGroup K n))
    (matrixPairEntries (1 : KacMatrixGroup K n))
  have hx : x ∈ S :=
    sumElim_mem_affineProduct (⟨1, rfl⟩ : matrixPairEntries _ ∈ A)
      (⟨1, rfl⟩ : matrixPairEntries _ ∈ B)
  have hG : MatrixZariskiClosed G := matrixZariskiClosed_inf hJ (matrixZariskiClosed_centralizer _)
  obtain ⟨hC, hCi⟩ := matrixZariskiClosed_irreducible_matrixIdentityComponent hG
  have hS := affineProduct_isAlgebraic
    ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic J).mp hJ)
    ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic C).mp hC)
  let : (vanishingIdeal K A).IsPrime := (matrixZariski_irreducible_univ_iff J).mp hJi
  let : (vanishingIdeal K B).IsPrime := (matrixZariski_irreducible_univ_iff C).mp hCi
  let : (vanishingIdeal K S).IsPrime := vanishingIdeal_affineProduct_isPrime A B
  obtain ⟨f, hf, hsep⟩ := exists_polynomial_isolating_conjugation_fiber hp s.1 hps
  let r : MvPolynomial (MatrixPairIndices n ⊕ MatrixPairIndices n) K := rename Sum.inr f
  have hr : eval x r ≠ 0 := by
    change eval x (rename Sum.inr f) ≠ 0
    rw [eval_rename]
    exact hf
  have hFs : F x = matrixPairEntries s.1 := by
    change (fun i => eval x (matrixConjugationPairPolynomials s.1 i)) = _
    rw [eval_matrixConjugationPairPolynomials s.1 1 1 x rfl rfl]
    simp
  have hfiber (y : _) (hy : y ∈ S) (hFy : F y = F x) (hyr : eval y r ≠ 0) :
      y ∈ Set.range fun g : G => Sum.elim (matrixPairEntries g.1)
        (matrixPairEntries (1 : KacMatrixGroup K n)) := by
    obtain ⟨g, hg⟩ := hy.1
    obtain ⟨c, hc⟩ := hy.2
    have hcG := matrixIdentityComponent_le G c.2
    have hcomm : Commute s.1 c.1 := (Subgroup.mem_centralizer_singleton_iff.mp hcG.2).symm
    have hce : eval (matrixPairEntries c.1) f ≠ 0 := by
      change eval y (rename Sum.inr f) ≠ 0 at hyr
      rwa [eval_rename, ← hc] at hyr
    have hconj := (eval_matrixConjugationPairPolynomials s.1 g.1 c.1 y hg.symm hc.symm).symm.trans (hFy.trans hFs)
    obtain ⟨hc1, hgG⟩ := (hsep c.1 g.1 hcomm hce).mp (matrixPairEntries_injective hconj)
    refine ⟨⟨g.1, g.2, Subgroup.mem_centralizer_singleton_iff.mpr hgG.symm.eq⟩, ?_⟩
    change Sum.elim (matrixPairEntries g.1) (matrixPairEntries (1 : KacMatrixGroup K n)) = y
    change matrixPairEntries g.1 = y ∘ Sum.inl at hg
    change matrixPairEntries c.1 = y ∘ Sum.inr at hc
    rw [hg, ← hc1, hc]
    exact affineProduct_eq_sumElim y
  have hle := affineCoordinateRing_dim_le_add_image_fiber S hS P hx r hr
  have hfd := (affineCoordinateRing_dim_mono (show {y ∈ S | F y = F x ∧ eval y r ≠ 0} ⊆ _ from
      fun y hy => hfiber y hy.1 hy.2.1 hy.2.2)).trans (dim_matrixPairLocus_times_one_le_identityComponent G hG)
  have hdim : ringKrullDim (AffineCoordinateRing A) + ringKrullDim (AffineCoordinateRing B) ≤
      ringKrullDim (AffineCoordinateRing (F '' S)) + ringKrullDim (AffineCoordinateRing B) :=
    (add_dim_le_affineProduct_dim A B).trans (hle.trans (add_le_add le_rfl hfd))
  let : IsDomain (AffineCoordinateRing B) := Ideal.Quotient.isDomain _
  obtain ⟨d, hd, _⟩ := exists_dimension_eq_trdeg (K := K) (A := AffineCoordinateRing B)
  let : IsDomain (AffineCoordinateRing A) := Ideal.Quotient.isDomain _
  let : IsDomain (AffineCoordinateRing S) := Ideal.Quotient.isDomain _
  let : IsDomain (AffineCoordinateRing (F '' S)) :=
    Function.Injective.isDomain (affineCoordinateRingPullback S P) (affineCoordinateRingPullback_injective S P)
  obtain ⟨a, ha, _⟩ := exists_dimension_eq_trdeg (K := K) (A := AffineCoordinateRing A)
  obtain ⟨b, hb, _⟩ := exists_dimension_eq_trdeg (K := K) (A := AffineCoordinateRing (F '' S))
  rw [hd, ha, hb, ← Nat.cast_add, ← Nat.cast_add] at hdim
  have hab : a + d ≤ b + d := by exact_mod_cast hdim
  have hdim' : ringKrullDim (AffineCoordinateRing A) ≤ ringKrullDim (AffineCoordinateRing (F '' S)) := by
    rw [ha, hb]
    exact_mod_cast (Nat.le_of_add_le_add_right hab)
  have hI : F '' S = _ := matrixConjugationPair_range J C s.1
  change vanishingIdeal K (Set.range _) = vanishingIdeal K A
  rw [← hI]
  apply vanishingIdeal_eq_of_affineCoordinateRing_dim_le _ hdim'
  rw [hI]
  rintro _ ⟨⟨g, c⟩, rfl⟩
  exact ⟨⟨_, J.mul_mem (J.mul_mem g.2 (J.mul_mem s.2 (matrixIdentityComponent_le G c.2).1)) (J.inv_mem g.2)⟩, rfl⟩

end MatrixConjugationDominance

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-497448.lean#L1322
private theorem exists_basicOpen_of_constructible {R : Type*} [CommRing R] [IsDomain R]
    (S : Set (PrimeSpectrum R)) (hS : Topology.IsConstructible S)
    (hgen : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ S) :
    ∃ r : R, r ≠ 0 ∧ ∀ x : PrimeSpectrum R, r ∉ x.asIdeal → x ∈ S := by
  obtain ⟨parts, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hS
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion,
    PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus] at hgen
  obtain ⟨part, hp, hV, hD⟩ := hgen
  have hzero (i : Fin part.n) : part.g i = 0 := Ideal.mem_bot.mp (hV (Set.mem_range_self i))
  have hnon : part.f ≠ 0 := by
    intro H
    exact hD (fun z hz => by rw [Set.mem_singleton_iff.mp hz, H]; exact Ideal.zero_mem _)
  refine ⟨part.f, hnon, fun x hx => ?_⟩
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion,
    PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus]
  refine ⟨part, hp, ?_, ?_⟩
  · rintro y ⟨i, rfl⟩
    rw [hzero]
    exact Ideal.zero_mem _
  · exact fun H => hx (H (Set.mem_singleton _))

/-- The image of a nonempty principal open of an irreducible affine set
contains a nonempty principal open of the image closure. -/
theorem polynomial_image_principalOpen_contains_principalOpen
    {K ι κ : Type} [Field K] [IsAlgClosed K] [Finite ι] [Finite κ]
    (S : Set (ι → K)) (hS : ∃ I : Ideal (MvPolynomial ι K), S = zeroLocus K I)
    (hprime : (vanishingIdeal K S).IsPrime)
    (P : κ → MvPolynomial ι K) (q : MvPolynomial ι K) (hq : q ∉ vanishingIdeal K S) :
    let F (x : ι → K) (i : κ) := eval x (P i)
    ∃ r : MvPolynomial κ K, r ∉ vanishingIdeal K (F '' S) ∧
      ∀ y ∈ zeroLocus K (vanishingIdeal K (F '' S)), eval y r ≠ 0 →
        ∃ x ∈ S, eval x q ≠ 0 ∧ F x = y := by
  let F (x : ι → K) (i : κ) := eval x (P i)
  let T := F '' S
  let A := AffineCoordinateRing T
  let B := AffineCoordinateRing S
  let mA := Ideal.Quotient.mkₐ K (vanishingIdeal K T)
  let mB := Ideal.Quotient.mkₐ K (vanishingIdeal K S)
  let φ : A →ₐ[K] B := affineCoordinateRingPullback S P
  let : (vanishingIdeal K S).IsPrime := hprime
  let : IsDomain B := Ideal.Quotient.isDomain _
  let : IsDomain A := Function.Injective.isDomain φ (affineCoordinateRingPullback_injective S P)
  have ht : φ.toRingHom.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K A)
    rw [show φ.toRingHom.comp (algebraMap K A) = algebraMap K B from RingHom.ext φ.commutes]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let U : Set (PrimeSpectrum B) := PrimeSpectrum.basicOpen (mB q)
  have hU : Topology.IsConstructible U := PrimeSpectrum.isConstructible_basicOpen
  have hgen : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.comap φ.toRingHom '' U := by
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_, ?_⟩
    · change mB q ∉ (⊥ : Ideal B)
      exact fun h => hq (Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp h))
    · apply PrimeSpectrum.ext
      change Ideal.comap φ.toRingHom ⊥ = ⊥
      rw [← RingHom.ker_eq_comap_bot]
      exact (RingHom.injective_iff_ker_eq_bot _).mp (affineCoordinateRingPullback_injective S P)
  obtain ⟨r', hr', hrOpen⟩ := exists_basicOpen_of_constructible _
    (PrimeSpectrum.isConstructible_comap_image (RingHom.FinitePresentation.of_finiteType.mp ht) hU) hgen
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := vanishingIdeal K T) r'
  change mA r = r' at hr
  refine ⟨r, fun h => hr' (hr.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h)), ?_⟩
  intro y hy hyr
  let e : A →ₐ[K] K := Ideal.Quotient.liftₐ _ (aeval y) (fun f hf => hy f hf)
  let z := PrimeSpectrum.comap e.toRingHom (IsLocalRing.closedPoint K)
  have hzr : r' ∉ z.asIdeal := by
    intro h
    change e r' ∈ (IsLocalRing.closedPoint K : PrimeSpectrum K).asIdeal at h
    rw [← hr, closedPoint_field_asIdeal, Ideal.mem_bot] at h
    exact hyr h
  obtain ⟨b, hb, hbU⟩ := exists_ring_lift_of_comap_eq φ.toRingHom ht e.toRingHom hU (hrOpen z hzr)
  obtain ⟨x, hx, hxe⟩ := exists_affinePoint_of_lift hS φ e b hb
  have heval (f : MvPolynomial ι K) : b (mB f) = eval x f := hxe f
  refine ⟨x, hx, ?_, funext fun i => ?_⟩
  · change b (mB q) ∉ (IsLocalRing.closedPoint K : PrimeSpectrum K).asIdeal at hbU
    rwa [closedPoint_field_asIdeal, Ideal.mem_bot, heval] at hbU
  · have hi := DFunLike.congr_fun hb (mA (X i))
    change b (mB (bind₁ P (X i))) = aeval y (X i) at hi
    rw [bind₁_X_right, aeval_X, heval] at hi
    exact hi

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial

section MatrixPrimaryPower

variable {K : Type} [Field K] {n p : ℕ}

private theorem matrix_primeToOrder_mul_primePowerOrder
    (hp : p.Prime) {C : Subgroup (KacMatrixGroup K n)} {c : KacMatrixGroup K n}
    (hc : c ∈ C) (hfinite : IsOfFinOrder c) :
    ∃ a ∈ C, ∃ u ∈ C, p.Coprime (orderOf a) ∧ IsPrimePowerOrder p u ∧
      Commute a u ∧ a * u = c := by
  let c' : C := ⟨c, hc⟩
  have hc' : IsOfFinOrder c' := C.subtype_injective.isOfFinOrder_iff.mp hfinite
  obtain ⟨a, u, ha, hu, hcomm, he⟩ := exists_primeToOrder_mul_primePowerOrder hp c' hc'
  refine ⟨a.1, a.2, u.1, u.2, ?_, ?_, hcomm.map C.subtype, congrArg Subtype.val he⟩
  · change p.Coprime (orderOf (C.subtype a))
    rwa [orderOf_injective C.subtype C.subtype_injective]
  · exact (isPrimePowerOrder_map_iff C.subtype C.subtype_injective p u).mpr hu

private theorem matrix_pow_eq_one_of_primePowerOrder [CharP K p]
    (hp : p.Prime) (hn : n ≤ p) {u : KacMatrixGroup K n}
    (hu : IsPrimePowerOrder p u) : u ^ p = 1 := by
  cases n with
  | zero => exact Units.ext (Subsingleton.elim _ _)
  | succ n =>
    let : Fact p.Prime := ⟨hp⟩
    let N := u.val - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    have hnil : IsNilpotent N := (isNilpotent_sub_one_iff_pow_prime_pow_eq_one (p := p) u).mpr hu
    have hchar := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil).eq_zero
    have hN := Matrix.aeval_self_charpoly N
    rw [hchar, map_pow, Polynomial.aeval_X, Fintype.card_fin] at hN
    have hz : N ^ p = 0 := pow_eq_zero_of_le hn hN
    apply Units.ext
    change u.val ^ p = 1
    rwa [show N = u.val - 1 from rfl, sub_pow_char_of_commute p (Commute.one_right u.val),
      one_pow, sub_eq_zero] at hz

private noncomputable def matrixPowerPairPolynomials (e : ℕ) :
    MatrixPairIndices n → MvPolynomial (MatrixPairIndices n) K :=
  fun i => (pairVariables K n i.1 ^ e) i.2.1 i.2.2

private theorem eval_matrixPowerPairPolynomials (e : ℕ) (g : KacMatrixGroup K n) :
    (fun i => eval (matrixPairEntries g) (matrixPowerPairPolynomials e i)) =
      matrixPairEntries (g ^ e) := by
  funext i
  obtain ⟨b, i, j⟩ := i
  change (((pairVariables K n b) ^ e).map (eval (matrixPairEntries g))) i j = _
  rw [Matrix.map_pow, eval_pairVariables]
  cases b
  · exact congrArg (fun A : Matrix (Fin n) (Fin n) K => A i j)
      (Units.val_pow_eq_pow_val g e).symm
  · change (g.inv ^ e) i j = ((g ^ e)⁻¹).val i j
    rw [← inv_pow, Units.val_pow_eq_pow_val]
    rfl

private theorem continuous_matrixZariski_pow (e : ℕ) (J : Subgroup (KacMatrixGroup K n)) :
    @Continuous J J (matrixZariski J) (matrixZariski J) (fun g : J => g ^ e) := by
  apply continuous_matrixZariski_of_polynomials _ (matrixPowerPairPolynomials e)
  intro g i
  exact (congrFun (eval_matrixPowerPairPolynomials e g.1) i).symm

/-- A power prime to the characteristic has dense image in a closed
irreducible matrix group. The identity is isolated in its own fiber. -/
private theorem vanishingIdeal_matrixPower_eq {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (J : Subgroup (KacMatrixGroup K n)) (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ) (m : ℕ) (hm : (m : K) ≠ 0) :
    let F (x : MatrixPairIndices n → K) (i : MatrixPairIndices n) :=
      eval x (matrixPowerPairPolynomials m i)
    vanishingIdeal K (F '' matrixPairLocus J) = vanishingIdeal K (matrixPairLocus J) := by
  let S := matrixPairLocus J
  let P := matrixPowerPairPolynomials (K := K) (n := n) m
  let F (x : MatrixPairIndices n → K) (i : MatrixPairIndices n) := eval x (P i)
  let x := matrixPairEntries (1 : KacMatrixGroup K n)
  let r := matrixGeometricSumDet K n m
  have hx : x ∈ S := ⟨1, rfl⟩
  have hr : eval x r ≠ 0 := eval_matrixGeometricSumDet_one m hm
  have hfx : F x = x := by
    change (fun i => eval (matrixPairEntries (1 : KacMatrixGroup K n)) (matrixPowerPairPolynomials m i)) = _
    rw [eval_matrixPowerPairPolynomials, one_pow]
  have hs {y : MatrixPairIndices n → K} (hy : y ∈ S) (he : F y = F x) (hf : eval y r ≠ 0) : y = x := by
    obtain ⟨g, rfl⟩ := hy
    change (fun i => eval (matrixPairEntries g.1) (matrixPowerPairPolynomials m i)) = _ at he
    rw [eval_matrixPowerPairPolynomials, hfx] at he
    have hg := matrix_eq_one_of_power_of_geometricSumDet_ne_zero m g.1
      (matrixPairEntries_injective he) hf
    exact congrArg matrixPairEntries hg
  have hsub : F '' S ⊆ S := by
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    refine ⟨g ^ m, ?_⟩
    exact (eval_matrixPowerPairPolynomials m g.1).symm
  have hd : ringKrullDim (AffineCoordinateRing {x}) = 0 := by
    have he : vanishingIdeal K {x} = RingHom.ker (eval x) := Ideal.ext fun f =>
      mem_vanishingIdeal_singleton_iff x f
    change ringKrullDim (MvPolynomial (MatrixPairIndices n) K ⧸ vanishingIdeal K {x}) = 0
    rw [he,
      (RingHom.quotientKerEquivOfSurjective (f := eval x) (fun a => ⟨C a, eval_C a⟩)).ringKrullDim,
      ringKrullDim_eq_zero_of_field]
  let : (vanishingIdeal K S).IsPrime := (matrixZariski_irreducible_univ_iff J).mp hJi
  have hle := affineCoordinateRing_dim_le_add_image_fiber S
    ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic J).mp hJ) P hx r hr
  have hfiber : {y ∈ S | F y = F x ∧ eval y r ≠ 0} ⊆ {x} :=
    fun y hy => Set.mem_singleton_iff.mpr (hs hy.1 hy.2.1 hy.2.2)
  refine vanishingIdeal_eq_of_affineCoordinateRing_dim_le hsub ?_
  have hb := hle.trans (add_le_add le_rfl ((affineCoordinateRing_dim_mono hfiber).trans_eq hd))
  simpa only [add_zero] using hb

private theorem matrix_conj_mem_identityComponent_of_power [CharP K p]
    (hp : p.Prime) (J : Subgroup (KacMatrixGroup K n))
    (s : J) (hps : p.Coprime (orderOf s.1)) :
    let G := J ⊓ Subgroup.centralizer ({s.1} : Set (KacMatrixGroup K n))
    let C := matrixIdentityComponent G
    ∃ m : ℕ, (m : K) ≠ 0 ∧ ∀ c ∈ C, ∀ z ∈ G, z ^ m = s.1 * c → s.1 ∈ C := by
  let G := J ⊓ Subgroup.centralizer ({s.1} : Set (KacMatrixGroup K n))
  let C := matrixIdentityComponent G
  let N := C.subgroupOf G
  let : N.Normal := (matrixIdentityComponent_normal_finite G).1
  let : Finite (G ⧸ N) := (matrixIdentityComponent_normal_finite G).2
  let q := QuotientGroup.mk' N
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := G ⧸ N)).ne' p hp.ne_one
  refine ⟨m, fun h => hm ((CharP.cast_eq_zero_iff K p m).mp h), ?_⟩
  intro c hc z hz h
  let s' : G := ⟨s.1, s.2, Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl _).eq⟩
  let c' : G := ⟨c, matrixIdentityComponent_le G hc⟩
  let z' : G := ⟨z, hz⟩
  have hc' : q c' = 1 := (QuotientGroup.eq_one_iff c').mpr hc
  have hz' : z' ^ m = s' * c' := Subtype.ext h
  have hqs : (q z') ^ m = q s' := by
    rw [← map_pow, hz', map_mul, hc', mul_one]
  have hqsp : (q s') ^ (p ^ k) = 1 := by
    rw [← hqs, ← pow_mul, mul_comm m, ← he]
    exact pow_card_eq_one'
  have hcop : p.Coprime (orderOf (q s')) := by
    refine hps.coprime_dvd_right ((orderOf_map_dvd q s').trans ?_)
    rw [← orderOf_injective G.subtype G.subtype_injective s']
    exact dvd_rfl
  obtain ⟨l, hl⟩ := exists_pow_eq_self_of_coprime (hcop.pow_left k)
  have hq : q s' = 1 := by rw [← hl, hqsp, one_pow]
  exact (QuotientGroup.eq_one_iff s').mp hq

end MatrixPrimaryPower

section RegularConjugates

variable {K : Type} [Field K] {n p : ℕ}

private theorem matrixZariski_isOpen_nonvanishing (J : Subgroup (KacMatrixGroup K n))
    (f : MvPolynomial (MatrixPairIndices n) K) :
    @IsOpen J (matrixZariski J) {g : J | eval (matrixPairEntries g.1) f ≠ 0} := by
  let : TopologicalSpace J := matrixZariski J
  apply isClosed_compl_iff.mp
  apply matrixZariski_isClosed_iff.mpr
  refine ⟨Ideal.span {f}, ?_⟩
  ext g
  simp [zeroLocus_span, aeval_eq_eval]

private def matrixAdjoint : KacMatrixGroup K n →* Module.End K (Matrix (Fin n) (Fin n) K) where
  toFun g := LinearMap.mulLeftRight K (g.val, g.inv)
  map_one' := by
    apply LinearMap.ext
    intro A
    change (1 : Matrix (Fin n) (Fin n) K) * A * 1 = A
    rw [one_mul, mul_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro A
    change g.val * h.val * A * (h.inv * g.inv) = g.val * (h.val * A * h.inv) * g.inv
    simp only [mul_assoc]

private theorem matrixAdjoint_fixed_iff (g z : KacMatrixGroup K n) :
    matrixAdjoint g z.val = z.val ↔ Commute g z := by
  change g.val * z.val * g.inv = z.val ↔ g * z = z * g
  constructor
  · intro h
    apply Units.ext
    rw [Units.val_mul, Units.val_mul]
    simpa only [mul_assoc, g.inv_val, mul_one] using congrArg (· * g.val) h
  · intro h
    have h' := congrArg Units.val h
    rw [Units.val_mul, Units.val_mul] at h'
    rw [h', mul_assoc, g.val_inv, mul_one]

/-- Around a prime-to-characteristic matrix s, a commuting matrix x has
centralizer contained in the centralizer of s on an explicit principal open. -/
private theorem exists_polynomial_centralizer_le (s : KacMatrixGroup K n)
    (hm : (orderOf s : K) ≠ 0) :
    ∃ f : MvPolynomial (MatrixPairIndices n) K,
      eval (matrixPairEntries s) f ≠ 0 ∧
      ∀ x z : KacMatrixGroup K n, Commute s x → Commute x z →
        eval (matrixPairEntries x) f ≠ 0 → Commute s z := by
  let D := matrixAdjoint s
  let Q := ∑ j ∈ Finset.range (orderOf s), D ^ j
  let F (x : KacMatrixGroup K n) := matrixAdjoint x - 1 + Q
  let b := Matrix.stdBasis K (Fin n) (Fin n)
  let M : Matrix (Fin n × Fin n) (Fin n × Fin n) (MvPolynomial (MatrixPairIndices n) K) :=
    fun i j => (pairVariables K n false * (b j).map C * pairVariables K n true :
      Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K)) i.1 i.2 +
      C ((Q (b j) - b j) i.1 i.2)
  have hM (x : KacMatrixGroup K n) : eval (matrixPairEntries x) M.det = (F x).det := by
    rw [RingHom.map_det, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]
    change eval (matrixPairEntries x) (M i j) = (F x (b j)) i.1 i.2
    simp only [M, map_add, eval_C]
    have H := congrArg (fun A : Matrix (Fin n) (Fin n) K => A i.1 i.2)
      (show (pairVariables K n false * (b j).map C * pairVariables K n true).map
        (eval (matrixPairEntries x)) = x.val * b j * x.inv by
          rw [Matrix.map_mul, Matrix.map_mul, eval_pairVariables, eval_pairVariables, eval_matrix_C]
          rfl)
    change eval (matrixPairEntries x)
      ((pairVariables K n false * (b j).map C * pairVariables K n true :
        Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K)) i.1 i.2) = _ at H
    rw [H]
    change (x.val * b j * x.inv) i.1 i.2 + ((Q (b j)) i.1 i.2 - (b j) i.1 i.2) =
      (x.val * b j * x.inv) i.1 i.2 - (b j) i.1 i.2 + (Q (b j)) i.1 i.2
    abel
  have hD : D ^ orderOf s = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hleft : (D - 1) * Q = 0 := by rw [show (D - 1) * Q = D ^ orderOf s - 1 from mul_geom_sum _ _, hD, sub_self]
  have hright : Q * (D - 1) = 0 := by rw [show Q * (D - 1) = D ^ orderOf s - 1 from geom_sum_mul _ _, hD, sub_self]
  have hfixed {A : Matrix (Fin n) (Fin n) K} (hA : D A = A) : Q A = (orderOf s : K) • A := by
    have hDj (j : ℕ) : (D ^ j) A = A := by
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, hA]
    simp only [Q, LinearMap.sum_apply, hDj, Finset.sum_const, Finset.card_range,
      Nat.cast_smul_eq_nsmul]
  refine ⟨M.det, ?_, ?_⟩
  · rw [hM]
    intro hn
    refine (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hn) (LinearMap.ker_eq_bot'.mpr ?_)
    intro A hA
    have hQA : Q A = 0 := by
      have hh : D (Q A) - Q A = 0 := congrArg (fun B => B A) hleft
      have hz := congrArg (fun B => Q B) hA
      have hq : Q ((D - 1) A) = 0 := congrArg (fun B => B A) hright
      change Q ((D - 1) A + Q A) = Q 0 at hz
      rw [map_add, hq, zero_add, map_zero, hfixed (sub_eq_zero.mp hh)] at hz
      exact (smul_eq_zero.mp hz).resolve_left hm
    have hDA : D A = A := by
      change D A - A + Q A = 0 at hA
      rwa [hQA, add_zero, sub_eq_zero] at hA
    have hz := hfixed hDA ▸ hQA
    exact (smul_eq_zero.mp hz).resolve_left hm
  · intro x z hs hx hn
    rw [hM] at hn
    have hker : (F x).ker = ⊥ := not_ne_iff.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)
    have hxz := (matrixAdjoint_fixed_iff x z).mpr hx
    have hcomm : Commute (matrixAdjoint x - 1) (D - 1) :=
      ((hs.symm.map matrixAdjoint).sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
    have hzero : F x ((D - 1) z.val) = 0 := by
      change ((matrixAdjoint x - 1 + Q) * (D - 1)) z.val = 0
      rw [add_mul, hright, add_zero, hcomm.eq, Module.End.mul_apply]
      change (D - 1) (matrixAdjoint x z.val - z.val) = 0
      rw [hxz, sub_self, map_zero]
    apply (matrixAdjoint_fixed_iff s z).mp
    exact sub_eq_zero.mp (LinearMap.ker_eq_bot'.mp hker _ hzero)

/-- A principal open of the centralizer coset containing its representative
has conjugates containing a nonempty principal open of the group. -/
private theorem matrix_conjugation_contains_open [IsAlgClosed K] [CharP K p]
    (hp : p.Prime) (J : Subgroup (KacMatrixGroup K n)) (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ) (s : J)
    (hps : p.Coprime (orderOf s.1)) (q : MvPolynomial (MatrixPairIndices n) K)
    (hq : eval (matrixPairEntries (1 : KacMatrixGroup K n)) q ≠ 0) :
    let C₀ := matrixIdentityComponent (J ⊓ Subgroup.centralizer {s.1})
    ∃ r : MvPolynomial (MatrixPairIndices n) K, r ∉ vanishingIdeal K (matrixPairLocus J) ∧
      ∀ x : J, eval (matrixPairEntries x.1) r ≠ 0 →
        ∃ (g : J) (c : C₀), eval (matrixPairEntries c.1) q ≠ 0 ∧
          MulAut.conj g.1 (s.1 * c.1) = x.1 := by
  let C₀ := matrixIdentityComponent (J ⊓ Subgroup.centralizer ({s.1} : Set (KacMatrixGroup K n)))
  let A := matrixPairLocus J
  let B := matrixPairLocus C₀
  let S := affineProduct A B
  let M := matrixConjugationPairPolynomials s.1
  let F (x : (MatrixPairIndices n ⊕ MatrixPairIndices n) → K) (i : MatrixPairIndices n) :=
    eval x (M i)
  let Q : MvPolynomial (MatrixPairIndices n ⊕ MatrixPairIndices n) K := rename Sum.inr q
  have hqS : Q ∉ vanishingIdeal K S := by
    intro hc
    have H := hc _ (sumElim_mem_affineProduct (S := A) (T := B) ⟨1, rfl⟩ ⟨1, rfl⟩)
    change eval _ (rename Sum.inr q) = 0 at H
    rw [eval_rename] at H
    exact hq H
  obtain ⟨hC, hCi⟩ := matrixZariskiClosed_irreducible_matrixIdentityComponent
    (matrixZariskiClosed_inf hJ (matrixZariskiClosed_centralizer {s.1}))
  have hS := affineProduct_isAlgebraic
    ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic J).mp hJ)
    ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic C₀).mp hC)
  let : (vanishingIdeal K A).IsPrime := (matrixZariski_irreducible_univ_iff J).mp hJi
  let : (vanishingIdeal K B).IsPrime := (matrixZariski_irreducible_univ_iff C₀).mp hCi
  have himage : F '' S = _ := matrixConjugationPair_range J C₀ s.1
  obtain ⟨r, hr, hlift⟩ := polynomial_image_principalOpen_contains_principalOpen S hS
    (vanishingIdeal_affineProduct_isPrime A B) M Q hqS
  change r ∉ vanishingIdeal K (F '' S) at hr
  change ∀ y ∈ zeroLocus K (vanishingIdeal K (F '' S)), eval y r ≠ 0 →
    ∃ x ∈ S, eval x Q ≠ 0 ∧ F x = y at hlift
  rw [himage, vanishingIdeal_matrixConjugation_connectedCentralizer_eq hp J hJ hJi s hps] at hr hlift
  refine ⟨r, hr, fun x hx => ?_⟩
  obtain ⟨y, hy, hyq, hyx⟩ := hlift _ (zeroLocus_vanishingIdeal_le _ ⟨x, rfl⟩) hx
  obtain ⟨g, hg⟩ := hy.1
  obtain ⟨c, hc⟩ := hy.2
  refine ⟨g, c, ?_, matrixPairEntries_injective
    ((eval_matrixConjugationPairPolynomials s.1 g.1 c.1 y hg.symm hc.symm).symm.trans hyx)⟩
  change eval y (rename Sum.inr q) ≠ 0 at hyq
  rwa [eval_rename, ← hc] at hyq

private theorem eval_matrixTranslatePolynomials (s c : KacMatrixGroup K n)
    (f : MvPolynomial (MatrixPairIndices n) K) :
    eval (matrixPairEntries c) (bind₁ (fun i => matrixTranslateAndOnePolynomials s (Sum.inl i)) f) =
      eval (matrixPairEntries (s * c)) f := by
  apply eval_bind₁_matrix
  intro i
  exact (congrFun (eval_matrixTranslateAndOnePolynomials s c) (Sum.inl i)).symm

/-- A finite-order prime-to-characteristic element of a connected closed
matrix group lies in its connected centralizer. A generic point in its
centralizer coset is a power of a matrix in the same full centralizer. -/
private theorem matrix_mem_connectedCentralizer_of_primeToOrder [IsAlgClosed K] [CharP K p]
    (hp : p.Prime) (J : Subgroup (KacMatrixGroup K n)) (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ) (s : J)
    (hps : p.Coprime (orderOf s.1)) :
    s.1 ∈ matrixIdentityComponent (J ⊓ Subgroup.centralizer {s.1}) := by
  classical
  let G := J ⊓ Subgroup.centralizer ({s.1} : Set (KacMatrixGroup K n))
  let A := matrixPairLocus J
  obtain ⟨m, hm, hcomponent⟩ := matrix_conj_mem_identityComponent_of_power hp J s hps
  have hsK : (orderOf s.1 : K) ≠ 0 := fun h =>
    (hp.coprime_iff_not_dvd.mp hps) ((CharP.cast_eq_zero_iff K p _).mp h)
  obtain ⟨f, hf, hcentral⟩ := exists_polynomial_centralizer_le s.1 hsK
  let q := bind₁ (fun i => matrixTranslateAndOnePolynomials s.1 (Sum.inl i)) f
  have hq (c : KacMatrixGroup K n) : eval (matrixPairEntries c) q =
      eval (matrixPairEntries (s.1 * c)) f := eval_matrixTranslatePolynomials s.1 c f
  have hq1 : eval (matrixPairEntries (1 : KacMatrixGroup K n)) q ≠ 0 := by
    rw [hq, mul_one]
    exact hf
  obtain ⟨r, hr, hlift⟩ := matrix_conjugation_contains_open hp J hJ hJi s hps q hq1
  let P (x : MatrixPairIndices n → K) (i : MatrixPairIndices n) :=
    eval x (matrixPowerPairPolynomials m i)
  have hpower : vanishingIdeal K (P '' A) = vanishingIdeal K A :=
    vanishingIdeal_matrixPower_eq J hJ hJi m hm
  change r ∉ vanishingIdeal K A at hr
  rw [← hpower, mem_vanishingIdeal_iff] at hr
  push Not at hr
  obtain ⟨_, ⟨_, ⟨z, rfl⟩, rfl⟩, hzr⟩ := hr
  change eval (fun i => eval (matrixPairEntries z.1) (matrixPowerPairPolynomials m i)) r ≠ 0 at hzr
  rw [eval_matrixPowerPairPolynomials] at hzr
  obtain ⟨g, c, hcq, hzconj⟩ := hlift (z ^ m) (by simpa only [Subgroup.coe_pow] using hzr)
  have hxc : Commute s.1 c.1 :=
    (Subgroup.mem_centralizer_singleton_iff.mp (matrixIdentityComponent_le G c.2).2).symm
  rw [hq] at hcq
  let v := MulAut.conj g.1⁻¹ z.1
  have hvJ : v ∈ J := J.mul_mem (J.mul_mem (J.inv_mem g.2) z.2) (by simpa using g.2)
  rw [Subgroup.coe_pow] at hzconj
  have hvpow : v ^ m = s.1 * c.1 := by
    change (MulAut.conj g.1⁻¹ z.1) ^ m = _
    rw [← map_pow, ← hzconj, MulAut.conj_apply, MulAut.conj_apply, inv_inv]
    simp [mul_assoc]
  have hsv : Commute s.1 v := hcentral _ _ ((Commute.refl _).mul_right hxc)
    (hvpow ▸ (Commute.refl v).pow_right m |>.symm) hcq
  exact hcomponent c.1 c.2 v ⟨hvJ, Subgroup.mem_centralizer_singleton_iff.mpr hsv.symm.eq⟩ hvpow

private theorem matrixCentralizer_conj_eq_of_centralizer_eq
    {T : Subgroup (KacMatrixGroup K n)} {a : KacMatrixGroup K n}
    (g : KacMatrixGroup K n)
    (h : Subgroup.centralizer ({a} : Set (KacMatrixGroup K n)) =
      Subgroup.centralizer (T : Set (KacMatrixGroup K n))) :
    Subgroup.centralizer ({MulAut.conj g a} : Set (KacMatrixGroup K n)) =
      Subgroup.centralizer (T.map (MulAut.conj g).toMonoidHom : Set (KacMatrixGroup K n)) := by
  let f := MulAut.conj g
  ext b
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_iff]
  have ha : Commute (f.symm b) a ↔ f.symm b ∈ Subgroup.centralizer (T : Set (KacMatrixGroup K n)) := by
    rw [← h, Subgroup.mem_centralizer_singleton_iff]
    rfl
  constructor
  · intro hb c hc
    obtain ⟨d, hd, rfl⟩ := hc
    have hb' : Commute (f.symm b) a := by
      apply f.injective
      simpa only [map_mul, MulEquiv.apply_symm_apply] using hb
    have hd' := Subgroup.mem_centralizer_iff.mp (ha.mp hb') d hd
    have hmap := congrArg f hd'
    change f d * b = b * f d
    simpa only [map_mul, MulEquiv.apply_symm_apply] using hmap
  · intro hb
    have hb' : f.symm b ∈ Subgroup.centralizer (T : Set (KacMatrixGroup K n)) := by
      apply Subgroup.mem_centralizer_iff.mpr
      intro d hd
      apply f.injective
      simpa only [map_mul, MulEquiv.apply_symm_apply] using hb (f d) ⟨d, hd, rfl⟩
    have he := congrArg f (ha.mpr hb').eq
    simpa only [map_mul, MulEquiv.apply_symm_apply] using he

set_option maxHeartbeats 1200000 in
private theorem exists_isOpen_nonempty_regular_conjugates [IsAlgClosed K] [CharP K p]
    (hp : p.Prime) (hn : n ≤ p) (hfinite : ∀ a : KacMatrixGroup K n, IsOfFinOrder a)
    (J : Subgroup (KacMatrixGroup K n)) (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ)
    {T : Subgroup (KacMatrixGroup K n)} (hT : IsMatrixMaximalTorus J T)
    (hcover : ∀ a ∈ matrixConnectedCentralizer J T, p.Coprime (orderOf a) →
      ∃ U ≤ matrixConnectedCentralizer J T, IsMatrixTorus U ∧ a ∈ U) :
    ∃ O : Set J, @IsOpen J (matrixZariski J) O ∧ O.Nonempty ∧
      ∀ x ∈ O, ∃ g : J,
        x.1 ^ p ∈ T.map (MulAut.conj g.1).toMonoidHom ∧
        Subgroup.centralizer ({x.1 ^ p} : Set (KacMatrixGroup K n)) =
          Subgroup.centralizer (T.map (MulAut.conj g.1).toMonoidHom : Set (KacMatrixGroup K n)) := by
  classical
  obtain ⟨P, hP⟩ := hT.2.1.diagonal
  let δ (i : Fin n) := matrixConjEntryPolynomial P⁻¹ false i i
  have hδ (a : KacMatrixGroup K n) (i : Fin n) :
      eval (matrixPairEntries a) (δ i) = ((P⁻¹).val * a.val * (P⁻¹).inv) i i :=
    eval_matrixConjEntryPolynomial P⁻¹ a false i i
  obtain ⟨t, ht⟩ := exists_separates_matrixRegularFunctions hT.2.1.irreducible δ
  have hcent : Subgroup.centralizer ({t.1} : Set (KacMatrixGroup K n)) =
      Subgroup.centralizer (T : Set (KacMatrixGroup K n)) := by
    apply matrixCentralizer_singleton_eq_of_separates hP t.2
    intro i j hij a
    rw [← hδ t.1 i, ← hδ t.1 j] at hij
    rw [← hδ a.1 i, ← hδ a.1 j]
    exact ht _ _ hij a
  let s : J := ⟨t.1, hT.1 t.2⟩
  have hCs : matrixIdentityComponent (J ⊓ Subgroup.centralizer {s.1}) = matrixConnectedCentralizer J T := by
    change matrixIdentityComponent (J ⊓ Subgroup.centralizer {t.1}) = _
    rw [hcent]
    rfl
  have hpt := coprime_orderOf_of_mem_matrixTorus hp hT.2.1 (hfinite t.1) t.2
  have hpt' := hpt.coprime_dvd_right (orderOf_pow_dvd (x := t.1) p)
  have hpK : (orderOf (t.1 ^ p) : K) ≠ 0 := fun h =>
    (hp.coprime_iff_not_dvd.mp hpt') ((CharP.cast_eq_zero_iff K p _).mp h)
  obtain ⟨f, hf, hcentral⟩ := exists_polynomial_centralizer_le (t.1 ^ p) hpK
  let q := bind₁ (fun i => matrixTranslateAndOnePolynomials s.1 (Sum.inl i))
    (bind₁ (matrixPowerPairPolynomials p) f)
  have hq (c : KacMatrixGroup K n) : eval (matrixPairEntries c) q =
      eval (matrixPairEntries ((s.1 * c) ^ p)) f := by
    rw [show q = bind₁ _ (bind₁ (matrixPowerPairPolynomials p) f) from rfl, eval_matrixTranslatePolynomials]
    exact eval_bind₁_matrix _ _ _ (fun i => (congrFun (eval_matrixPowerPairPolynomials p (s.1 * c)) i).symm) f
  have hq1 : eval (matrixPairEntries (1 : KacMatrixGroup K n)) q ≠ 0 := by
    rw [hq, mul_one]
    exact hf
  obtain ⟨r, hr, hlift⟩ := matrix_conjugation_contains_open hp J hJ hJi s hpt q hq1
  rw [hCs] at hlift
  refine ⟨_, matrixZariski_isOpen_nonvanishing J r, ?_, ?_⟩
  · by_contra h
    apply hr
    rintro _ ⟨g, rfl⟩
    by_contra hg
    exact h ⟨g, hg⟩
  · intro x hx
    obtain ⟨g, c, hcq, he⟩ := hlift x hx
    rw [hq] at hcq
    obtain ⟨b, hb, u, hu, hpb, hpu, hbu, hmul⟩ :=
      matrix_primeToOrder_mul_primePowerOrder hp c.2 (hfinite c.1)
    have hbT : b ∈ T := (mem_matrixMaximalTorus_iff_primeToOrder_in_connectedCentralizer
      hp hJ hT hcover hb (hfinite b)).mpr hpb
    have htcomm : Commute t.1 u := Subgroup.mem_centralizer_iff.mp (matrixConnectedCentralizer_le J T hu).2 t.1 t.2
    have hpow : (s.1 * c.1) ^ p = (t.1 * b) ^ p := by
      change (t.1 * c.1) ^ p = _
      rw [← hmul, ← mul_assoc, (htcomm.mul_left hbu).mul_pow,
        matrix_pow_eq_one_of_primePowerOrder hp hn hpu, mul_one]
    have hmem : (s.1 * c.1) ^ p ∈ T := hpow.symm ▸ T.pow_mem (T.mul_mem t.2 hbT) p
    have hcent' : Subgroup.centralizer ({(s.1 * c.1) ^ p} : Set (KacMatrixGroup K n)) =
        Subgroup.centralizer (T : Set (KacMatrixGroup K n)) := by
      apply le_antisymm ?_ (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hmem))
      intro v hv
      rw [← hcent, Subgroup.mem_centralizer_singleton_iff]
      have hv' : Commute ((s.1 * c.1) ^ p) v := (Subgroup.mem_centralizer_singleton_iff.mp hv).symm
      have htv := hcentral _ _ (isMatrixTorus_commute hT.2.1 (T.pow_mem t.2 p) hmem) hv' hcq
      obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hpt
      exact (hm ▸ htv.pow_left m).symm.eq
    have hxp : MulAut.conj g.1 ((s.1 * c.1) ^ p) = x.1 ^ p := by rw [map_pow, he]
    refine ⟨g, ⟨_, hmem, hxp⟩, ?_⟩
    rw [← hxp]
    exact matrixCentralizer_conj_eq_of_centralizer_eq g.1 hcent'

end RegularConjugates

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

section MatrixToriInduction

variable {K : Type} [Field K] {n p : ℕ}

private theorem matrixMaximalTori_eq_of_centralizer_eq [IsAlgClosed K]
    {J T U : Subgroup (KacMatrixGroup K n)} (hJ : MatrixZariskiClosed J)
    (hT : IsMatrixMaximalTorus J T) (hU : IsMatrixMaximalTorus J U)
    (h : Subgroup.centralizer (T : Set (KacMatrixGroup K n)) =
      Subgroup.centralizer (U : Set (KacMatrixGroup K n))) : T = U := by
  have hh := (isMatrixMaximalTorus_connectedCentralizer_iff hJ hU).mpr rfl
  rw [← h] at hh
  exact ((isMatrixMaximalTorus_connectedCentralizer_iff hJ hT).mp hh).symm

private theorem matrixCentralizer_mul_eq_of_central
    {J : Subgroup (KacMatrixGroup K n)} {s a : KacMatrixGroup K n}
    (h : s ∈ Subgroup.centralizer (J : Set (KacMatrixGroup K n))) :
    J ⊓ Subgroup.centralizer ({s * a} : Set (KacMatrixGroup K n)) =
      J ⊓ Subgroup.centralizer ({a} : Set (KacMatrixGroup K n)) := by
  ext g
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  apply and_congr_right
  intro hg
  have hgs := Subgroup.mem_centralizer_iff.mp h g hg
  rw [← mul_assoc, hgs, mul_assoc, mul_assoc, mul_right_inj]

private theorem isMatrixMaximalTorus_map_conj_mem {J T : Subgroup (KacMatrixGroup K n)}
    (hT : IsMatrixMaximalTorus J T) (g : J) :
    IsMatrixMaximalTorus J (T.map (MulAut.conj g.1).toMonoidHom) := by
  have hm := isMatrixMaximalTorus_map (MulAut.conj g.1)
    (isMatrixTorus_map_conj g.1) (isMatrixTorus_map_conj g.1⁻¹) hT
  rwa [map_conj_group g] at hm

private theorem matrixSemisimpleContainment_of_all_central [IsAlgClosed K] [CharP K p]
    (hp : p.Prime) (hn : n ≤ p) (hfinite : ∀ a : KacMatrixGroup K n, IsOfFinOrder a)
    {J : Subgroup (KacMatrixGroup K n)} (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ)
    (hcent : ∀ s ∈ J, p.Coprime (orderOf s) →
      s ∈ Subgroup.centralizer (J : Set (KacMatrixGroup K n))) :
    ∃ T ≤ J, IsMatrixTorus T ∧ ∀ s ∈ J, p.Coprime (orderOf s) → s ∈ T := by
  let S : Subgroup (KacMatrixGroup K n) :=
    { carrier := {g | g ∈ J ∧ p.Coprime (orderOf g)}
      one_mem' := ⟨J.one_mem, by simp⟩
      mul_mem' := fun {a b} ha hb => ⟨J.mul_mem ha.1 hb.1,
        (ha.2.mul_right hb.2).coprime_dvd_right
          (Commute.orderOf_mul_dvd_mul_orderOf
            (show Commute a b from (Subgroup.mem_centralizer_iff.mp (hcent a ha.1 ha.2) b hb.1).symm))⟩
      inv_mem' := fun {a} ha => ⟨J.inv_mem ha.1, (orderOf_inv a).symm ▸ ha.2⟩ }
  let A : Subgroup (KacMatrixGroup K n) := ⊤
  let : TopologicalSpace A := matrixZariski A
  let : TopologicalSpace J := matrixZariski J
  let f : J → A := fun g => ⟨g.1 ^ p, Subgroup.mem_top _⟩
  have hf : Continuous f :=
    (matrixZariski_isInducing_inclusion (show J ≤ A from le_top)).continuous.comp
      (continuous_matrixZariski_pow p J)
  have he : f '' (Set.univ : Set J) = (S.subgroupOf A : Set A) := by
    ext x
    constructor
    · rintro ⟨g, -, rfl⟩
      obtain ⟨a, _, u, _, ha, hu, hau, he⟩ :=
        matrix_primeToOrder_mul_primePowerOrder hp g.2 (hfinite g.1)
      refine ⟨J.pow_mem g.2 p, ?_⟩
      change p.Coprime (orderOf (g.1 ^ p))
      rw [← he, hau.mul_pow, matrix_pow_eq_one_of_primePowerOrder hp hn hu, mul_one]
      exact ha.coprime_dvd_right (orderOf_pow_dvd _)
    · intro hx
      have hx' : x.1 ∈ J ∧ p.Coprime (orderOf x.1) := hx
      obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hx'.2
      refine ⟨⟨x.1 ^ m, J.pow_mem hx'.1 m⟩, Set.mem_univ _, Subtype.ext ?_⟩
      change (x.1 ^ m) ^ p = x.1
      rwa [pow_right_comm]
  obtain ⟨P, hP⟩ := exists_matrixDiagonalEmbedding_of_isSemisimple_of_commute
    (fun s : S => s.1)
    (fun s => isSemisimple_mulVecLin_of_primeToOrder s.1 s.2.2 hp)
    (fun a b => (Subgroup.mem_centralizer_iff.mp (hcent a.1 a.2.1 a.2.2) b.1 b.2.1).symm)
  refine ⟨matrixSubgroupClosure S, matrixSubgroupClosure_le (fun _ hg => hg.1) hJ,
    ⟨matrixZariskiClosed_matrixSubgroupClosure S, ?_,
      ⟨P, matrixSubgroupClosure_le (fun g hg => hP ⟨g, hg⟩)
        (matrixZariskiClosed_matrixDiagonalEmbedding_range P)⟩⟩, ?_⟩
  · apply (matrixZariski_irreducible_subgroupOf_top_iff _).mp
    rw [matrixSubgroupClosure_subgroupOf_top, ← he]
    exact (hJi.image f hf.continuousOn).closure
  · exact fun s hs hps => le_matrixSubgroupClosure S (show s ∈ S from ⟨hs, hps⟩)

set_option maxHeartbeats 1000000 in
/-- In characteristic at least the matrix size, every connected closed
matrix group over an algebraic closure of a finite field contains each
semisimple element in a torus, and its maximal tori are conjugate. -/
theorem matrixSemisimpleContainment_and_maximalToriConjugate [IsAlgClosed K] [CharP K p]
    (hp : p.Prime) (hn : n ≤ p) (hfinite : ∀ a : KacMatrixGroup K n, IsOfFinOrder a)
    (G : Subgroup (KacMatrixGroup K n)) :
    MatrixSemisimpleContainment p G ∧ MatrixMaximalToriConjugate G := by
  let Cover (J : Subgroup (KacMatrixGroup K n)) :=
    ∀ s ∈ J, p.Coprime (orderOf s) → ∃ T ≤ J, IsMatrixTorus T ∧ s ∈ T
  let Conj (J : Subgroup (KacMatrixGroup K n)) :=
    ∀ T U, IsMatrixMaximalTorus J T → IsMatrixMaximalTorus J U →
      ∃ g ∈ J, T.map (MulAut.conj g).toMonoidHom = U
  have H (d : ℕ) : ∀ (J : Subgroup (KacMatrixGroup K n)), MatrixZariskiClosed J →
      ∀ hJi : @IsIrreducible J (matrixZariski J) Set.univ,
        matrixSubgroupCoheight J hJi = d → Cover J ∧ Conj J := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro J hJ hJi hd
      have hproper {D : Subgroup (KacMatrixGroup K n)} (hD : MatrixZariskiClosed D)
          (hDi : @IsIrreducible D (matrixZariski D) Set.univ) (hlt : D < J) :
          Cover D ∧ Conj D :=
        ih _ ((matrixSubgroupCoheight_lt_of_lt hD hDi hJi hlt).trans_eq hd) D hD hDi rfl
      let C (s : KacMatrixGroup K n) := matrixIdentityComponent (J ⊓ Subgroup.centralizer {s})
      have hCJ (s) : C s ≤ J := (matrixIdentityComponent_le _).trans inf_le_left
      have hcoverC {s : KacMatrixGroup K n} (hs : s ∉ Subgroup.centralizer (J : Set (KacMatrixGroup K n)))
          {a : KacMatrixGroup K n} (ha : a ∈ C s) (hpa : p.Coprime (orderOf a)) :
          ∃ T ≤ J, IsMatrixTorus T ∧ a ∈ T := by
        have hlt : C s < J := by
          refine lt_of_le_of_ne (hCJ s) (fun he => hs ?_)
          apply Subgroup.mem_centralizer_iff.mpr
          intro x hx
          have hx' : x ∈ C s := he.symm ▸ hx
          exact Subgroup.mem_centralizer_singleton_iff.mp (matrixIdentityComponent_le _ hx').2
        obtain ⟨hclosed, hirr⟩ := matrixZariskiClosed_irreducible_matrixIdentityComponent
          (matrixZariskiClosed_inf hJ (matrixZariskiClosed_centralizer {s}))
        obtain ⟨T, hTC, hT, haT⟩ := (hproper hclosed hirr hlt).1 a ha hpa
        exact ⟨T, hTC.trans (hCJ s), hT, haT⟩
      have hcoverJ : Cover J := by
        by_cases hall : ∀ s ∈ J, p.Coprime (orderOf s) →
            s ∈ Subgroup.centralizer (J : Set (KacMatrixGroup K n))
        · obtain ⟨T, hTJ, hT, hTall⟩ :=
            matrixSemisimpleContainment_of_all_central hp hn hfinite hJ hJi hall
          exact fun s hs hps => ⟨T, hTJ, hT, hTall s hs hps⟩
        · push Not at hall
          obtain ⟨t, ht, hpt, htnc⟩ := hall
          intro s hs hps
          by_cases hsc : s ∈ Subgroup.centralizer (J : Set (KacMatrixGroup K n))
          · have hst : Commute s t := (Subgroup.mem_centralizer_iff.mp hsc t ht).symm
            have hpst := (hps.mul_right hpt).coprime_dvd_right hst.orderOf_mul_dvd_mul_orderOf
            have htC : t ∈ C t := matrix_mem_connectedCentralizer_of_primeToOrder hp J hJ hJi
              ⟨t, ht⟩ hpt
            have hstC : s * t ∈ C (s * t) := matrix_mem_connectedCentralizer_of_primeToOrder hp J hJ hJi
              ⟨s * t, J.mul_mem hs ht⟩ hpst
            have he : C (s * t) = C t := congrArg matrixIdentityComponent
              (matrixCentralizer_mul_eq_of_central (a := t) hsc)
            rw [he] at hstC
            have hsC : s ∈ C t := ((C t).mul_mem_cancel_right htC).mp hstC
            exact hcoverC htnc hsC hps
          · exact hcoverC hsc (matrix_mem_connectedCentralizer_of_primeToOrder hp J hJ hJi
              ⟨s, hs⟩ hps) hps
      have hregular (U : Subgroup (KacMatrixGroup K n)) (hU : IsMatrixMaximalTorus J U) :
          ∃ O : Set J, @IsOpen J (matrixZariski J) O ∧ O.Nonempty ∧
            ∀ x ∈ O, ∃ g : J,
              x.1 ^ p ∈ U.map (MulAut.conj g.1).toMonoidHom ∧
              Subgroup.centralizer ({x.1 ^ p} : Set (KacMatrixGroup K n)) =
                Subgroup.centralizer (U.map (MulAut.conj g.1).toMonoidHom : Set (KacMatrixGroup K n)) := by
        apply exists_isOpen_nonempty_regular_conjugates hp hn hfinite J hJ hJi hU
        change Cover (matrixConnectedCentralizer J U)
        have hle := (matrixConnectedCentralizer_le J U).trans inf_le_left
        rcases eq_or_lt_of_le hle with he | hlt
        · rwa [he]
        · obtain ⟨hZ, hZi⟩ := matrixZariskiClosed_irreducible_matrixIdentityComponent
            (matrixZariskiClosed_inf hJ (matrixZariskiClosed_centralizer (U : Set (KacMatrixGroup K n))))
          exact (hproper hZ hZi hlt).1
      refine ⟨hcoverJ, fun U V hU hV => ?_⟩
      obtain ⟨Ou, hOu, hUne, hUreg⟩ := hregular U hU
      obtain ⟨Ov, hOv, hVne, hVreg⟩ := hregular V hV
      let : TopologicalSpace J := matrixZariski J
      let : PreirreducibleSpace J := ⟨hJi.2⟩
      obtain ⟨x, hxu, hxv⟩ := nonempty_preirreducible_inter hOu hOv hUne hVne
      obtain ⟨g, -, hgc⟩ := hUreg x hxu
      obtain ⟨j, -, hjc⟩ := hVreg x hxv
      have he := matrixMaximalTori_eq_of_centralizer_eq hJ (isMatrixMaximalTorus_map_conj_mem hU g)
        (isMatrixMaximalTorus_map_conj_mem hV j) (hgc.symm.trans hjc)
      refine ⟨j.1⁻¹ * g.1, J.mul_mem (J.inv_mem j.2) g.2, ?_⟩
      rw [← map_conj_mul, he, map_conj_mul, inv_mul_cancel]
      exact map_conj_group (⟨1, V.one_mem⟩ : V)
  exact ⟨fun J _ hJ hJi => (H _ J hJ hJi rfl).1, fun J _ hJ hJi => (H _ J hJ hJi rfl).2⟩

end MatrixToriInduction

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open S_mo_289073 MulAction Function

section ComponentsAndPeriods

variable {K : Type} [Field K] {n : ℕ}

private theorem matrixGroup_preserves_frobenius_pow (F : K ≃+* K)
    (G : Subgroup (KacMatrixGroup K n))
    (hG : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G) (m : ℕ) :
    G.map (Matrix.GeneralLinearGroup.map (F ^ m).toRingHom) = G := by
  induction m with
  | zero =>
    rw [pow_zero]
    change G.map (Matrix.GeneralLinearGroup.map (RingHom.id K)) = G
    rw [Matrix.GeneralLinearGroup.map_id, Subgroup.map_id]
  | succ k ih =>
    rw [pow_succ]
    have he : (F ^ k * F).toRingHom = (F ^ k).toRingHom.comp F.toRingHom := rfl
    rw [he, Matrix.GeneralLinearGroup.map_comp, ← Subgroup.map_map, hG, ih]

private theorem ringAut_pow_eq_power {q : ℕ} (F : K ≃+* K) (hF : ∀ a : K, F a = a ^ q)
    (m : ℕ) (a : K) : (F ^ m) a = a ^ (q ^ m) := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ', RingAut.mul_apply, hF, ih, ← pow_mul, pow_succ]

end ComponentsAndPeriods

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial S_mo_289073

theorem affineCoordinateRing_dim_reindex {K ι κ : Type} [Field K]
    (S : Set (ι → K)) (e : κ ≃ ι) :
    ringKrullDim (AffineCoordinateRing ((fun x : ι → K => x ∘ e) '' S)) =
      ringKrullDim (AffineCoordinateRing S) := by
  let R := renameEquiv (R := K) e
  have he : vanishingIdeal K S =
      (vanishingIdeal K ((fun x : ι → K => x ∘ e) '' S)).map R.toRingHom := by
    change _ = Ideal.map (R.toRingEquiv : MvPolynomial κ K →+* MvPolynomial ι K) _
    rw [Ideal.map_comap_of_equiv]
    ext f
    constructor
    · intro hf
      rintro _ ⟨x, hx, rfl⟩
      change eval (x ∘ e) (rename e.symm f) = 0
      rw [eval_rename]
      simpa [Function.comp_assoc] using hf x hx
    · intro hf x hx
      have hz := hf (x ∘ e) ⟨x, hx, rfl⟩
      change eval (x ∘ e) (rename e.symm f) = 0 at hz
      rw [eval_rename] at hz
      simpa [Function.comp_assoc] using hz
  exact (Ideal.quotientEquiv _ _ R.toRingEquiv he).ringKrullDim

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial

/-- A finite cover by locally closed affine sets lets us bound the dimension
of a family's projection and fibers using the dimension estimate on each open piece. -/
theorem affineCoordinateRing_dim_le_add_image_fibers_of_finite_presentation
    {K ι κ J : Type} [Field K] [IsAlgClosed K] [Finite ι] [Finite κ] [Finite J]
    (S : Set (ι → K)) (I : J → Ideal (MvPolynomial ι K)) (r : J → MvPolynomial ι K)
    (hS : S = ⋃ j, {z ∈ zeroLocus K (I j) | eval z (r j) ≠ 0})
    (P : κ → MvPolynomial ι K) (e d : WithBot ℕ∞)
    (hbase : ringKrullDim (AffineCoordinateRing ((fun z i => eval z (P i)) '' S)) ≤ e)
    (hfiber : ∀ y, ringKrullDim (AffineCoordinateRing {z ∈ S | (fun i => eval z (P i)) = y}) ≤ d) :
    ringKrullDim (AffineCoordinateRing S) ≤ e + d := by
  let F : (ι → K) → (κ → K) := fun z i => eval z (P i)
  let T (j : J) := {z ∈ zeroLocus K (I j) | eval z (r j) ≠ 0}
  apply affineCoordinateRing_dim_le_of_finite_cover T hS.le
  intro j
  let A := (I j).minimalPrimes
  let : Finite A := (I j).finite_minimalPrimes_of_isNoetherianRing
  let C (q : A) := zeroLocus K q.val
  let U (q : A) := {z ∈ C q | eval z (r j) ≠ 0}
  have hcover : T j ⊆ ⋃ q, U q := by
    rintro z ⟨hz, hrz⟩
    let Q := RingHom.ker (eval z : MvPolynomial ι K →+* K)
    let : Q.IsPrime := RingHom.ker_isPrime _
    have hIQ : I j ≤ Q := fun f hf => hz f hf
    obtain ⟨q, hq, hqQ⟩ := Ideal.exists_minimalPrimes_le hIQ
    exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, fun f hf => hqQ hf, hrz⟩
  apply affineCoordinateRing_dim_le_of_finite_cover U hcover
  intro q
  have hUS : U q ⊆ S := by
    rintro z ⟨hz, hrz⟩
    rw [hS]
    exact Set.mem_iUnion.mpr ⟨j, fun f hf => hz f (q.2.1.2 hf), hrz⟩
  by_cases h : (U q).Nonempty
  · obtain ⟨z, hz, hrz⟩ := h
    let : q.val.IsPrime := q.2.1.1
    let : (vanishingIdeal K (C q)).IsPrime := by
      change (vanishingIdeal K (zeroLocus K q.val)).IsPrime
      rw [vanishingIdeal_zeroLocus_eq_radical, q.2.1.1.radical]
      exact q.2.1.1
    apply (affineCoordinateRing_dim_mono (show U q ⊆ C q from fun _ hv => hv.1)).trans
    apply (affineCoordinateRing_dim_le_add_image_open_fiber (C q) ⟨q.val, rfl⟩ P hz (r j) hrz).trans
    apply add_le_add
    · exact (affineCoordinateRing_dim_mono (Set.image_mono hUS)).trans hbase
    · apply (affineCoordinateRing_dim_mono (T := {w ∈ S | F w = F z}) ?_).trans (hfiber (F z))
      exact fun w hw => ⟨hUS ⟨hw.1, hw.2.2⟩, hw.2.1⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    unfold AffineCoordinateRing
    rw [vanishingIdeal_empty]
    let : Subsingleton (MvPolynomial ι K ⧸ (⊤ : Ideal (MvPolynomial ι K))) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le

/-- A polynomial map with a polynomial left inverse on the source preserves dimension. -/
theorem affineCoordinateRing_dim_of_polynomial_leftInverse
    {K ι κ : Type} [Field K] (S : Set (ι → K)) (P : κ → MvPolynomial ι K)
    (Q : ι → MvPolynomial κ K)
    (hQ : ∀ y ∈ S, ∀ i, eval (fun j => eval y (P j)) (Q i) = y i) :
    ringKrullDim (AffineCoordinateRing ((fun y i => eval y (P i)) '' S)) =
      ringKrullDim (AffineCoordinateRing S) := by
  let F : (ι → K) → (κ → K) := fun y i => eval y (P i)
  let f := affineCoordinateRingPullback S P
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨Ideal.Quotient.mk (vanishingIdeal K (F '' S)) (bind₁ Q g), ?_⟩
    change Ideal.Quotient.mk (vanishingIdeal K S) (bind₁ P (bind₁ Q g)) =
      Ideal.Quotient.mk (vanishingIdeal K S) g
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    intro y hy
    have hPa : (aeval y : MvPolynomial ι K →ₐ[K] K) ∘ P = F y := rfl
    have hQa : (aeval (F y) : MvPolynomial κ K →ₐ[K] K) ∘ Q = y :=
      funext (hQ y hy)
    change aeval y (bind₁ P (bind₁ Q g) - g) = 0
    rw [map_sub, aeval_bind₁]
    change aeval ((aeval y : MvPolynomial ι K →ₐ[K] K) ∘ P) (bind₁ Q g) - aeval y g = 0
    rw [hPa, aeval_bind₁]
    change aeval ((aeval (F y) : MvPolynomial κ K →ₐ[K] K) ∘ Q) g - aeval y g = 0
    rw [hQa, sub_self]
  exact (RingEquiv.ofBijective f.toRingHom ⟨affineCoordinateRingPullback_injective S P, hf⟩).ringKrullDim

theorem affineCoordinateRing_dim_fiber_fst
    {K ι κ : Type} [Field K] (S : Set ((ι ⊕ κ) → K)) (x : ι → K) :
    ringKrullDim (AffineCoordinateRing {z ∈ S | z ∘ Sum.inl = x}) =
      ringKrullDim (AffineCoordinateRing {y | Sum.elim x y ∈ S}) := by
  let T := {y | Sum.elim x y ∈ S}
  let P : ι ⊕ κ → MvPolynomial κ K := Sum.elim (C ∘ x) X
  let Q : κ → MvPolynomial (ι ⊕ κ) K := X ∘ Sum.inr
  have hp (y : κ → K) : (fun i => eval y (P i)) = Sum.elim x y := by
    funext i
    cases i <;> simp [P]
  have hdim := affineCoordinateRing_dim_of_polynomial_leftInverse T P Q (fun y _ i => by
    rw [hp]
    simp [Q])
  rw [show (fun (y : κ → K) i => eval y (P i)) = Sum.elim x from funext hp] at hdim
  have heq : {z ∈ S | z ∘ Sum.inl = x} = (Sum.elim x) '' T := by
    ext z
    constructor
    · rintro ⟨hz, hx⟩
      have he : Sum.elim x (z ∘ Sum.inr) = z := by
        funext i
        cases i with
        | inl i => exact (congrFun hx i).symm
        | inr i => rfl
      exact ⟨z ∘ Sum.inr, he.symm ▸ hz, he⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, rfl⟩
  rw [heq]
  exact hdim

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open FirstOrder FirstOrder.Language FirstOrder.Ring MvPolynomial

/-- A definable family with nonempty fibers of dimension d over a base of
dimension e has dimension e + d. -/
theorem affineCoordinateRing_dim_of_definable_uniform_fibers
    {α ι κ K : Type} [Finite α] [Finite ι] [Finite κ]
    [Field K] [IsAlgClosed K] [CompatibleRing K]
    (φ : Language.ring.Formula (α ⊕ (ι ⊕ κ))) (v : α → K)
    (T : Set (ι → K)) (e d : ℕ)
    (hT : ringKrullDim (AffineCoordinateRing T) = (e : WithBot ℕ∞))
    (hsub : ∀ z, φ.Realize (Sum.elim v z) → z ∘ Sum.inl ∈ T)
    (hf : ∀ x ∈ T, ringKrullDim (AffineCoordinateRing {y : κ → K |
      φ.Realize (Sum.elim v (Sum.elim x y))}) = (d : WithBot ℕ∞)) :
    ringKrullDim (AffineCoordinateRing {z | φ.Realize (Sum.elim v z)}) =
      ((e + d : ℕ) : WithBot ℕ∞) := by
  let S := {z | φ.Realize (Sum.elim v z)}
  refine le_antisymm ?_ (affineCoordinateRing_add_le_dim_of_fibers S T hT.ge
    (fun x hx => (hf x hx).ge))
  obtain ⟨J, hJ, I, r, hp⟩ := exists_finite_presentation_of_formula φ v
  let : Finite J := hJ
  let P := fun i : ι => (X (Sum.inl i) : MvPolynomial (ι ⊕ κ) K)
  have hP : (fun z i => eval z (P i)) = (fun z : (ι ⊕ κ) → K => z ∘ Sum.inl) := by
    funext z i
    simp [P]
  have hbase : ringKrullDim (AffineCoordinateRing ((fun z i => eval z (P i)) '' S)) ≤
      (e : WithBot ℕ∞) := by
    rw [hP, ← hT]
    exact affineCoordinateRing_dim_mono (Set.image_subset_iff.mpr hsub)
  have hfiber (x : ι → K) : ringKrullDim (AffineCoordinateRing {z ∈ S |
      (fun i => eval z (P i)) = x}) ≤ (d : WithBot ℕ∞) := by
    change ringKrullDim (AffineCoordinateRing {z ∈ S | (fun z i => eval z (P i)) z = x}) ≤ _
    rw [hP, affineCoordinateRing_dim_fiber_fst]
    by_cases hx : x ∈ T
    · exact (hf x hx).le
    · have he : {y | Sum.elim x y ∈ S} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun _ hy => hx (hsub _ hy)
      rw [he, affineCoordinateRing_dim_empty]
      exact bot_le
  simpa only [Nat.cast_add] using
    affineCoordinateRing_dim_le_add_image_fibers_of_finite_presentation S I r hp P e d hbase hfiber

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial S_mo_289073

theorem exists_affineCoordinateRing_dim_eq_nat {K ι : Type} [Field K] [Finite ι]
    {S : Set (ι → K)} (hS : S.Nonempty) :
    ∃ d : ℕ, ringKrullDim (AffineCoordinateRing S) = (d : WithBot ℕ∞) := by
  let : Fintype ι := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  obtain ⟨d, _, hd⟩ := exists_zariskiDim_eq_nat (hS.image fun x : ι → K => x ∘ e)
  exact ⟨d, (affineCoordinateRing_dim_reindex S e).symm.trans hd⟩

/-- Dimension additivity for a polynomial map on a closed affine set with
constant fiber dimension. -/
theorem affineCoordinateRing_dim_of_uniform_polynomial_fibers
    {K ι κ : Type} [Field K] [IsAlgClosed K] [Finite ι] [Finite κ]
    (S : Set (ι → K)) (I : Ideal (MvPolynomial ι K)) (hS : S = zeroLocus K I)
    (P : κ → MvPolynomial ι K) (e d : ℕ)
    (hbase : ringKrullDim (AffineCoordinateRing ((fun z i => eval z (P i)) '' S)) = (e : WithBot ℕ∞))
    (hfiber : ∀ y ∈ (fun z i => eval z (P i)) '' S,
      ringKrullDim (AffineCoordinateRing {z ∈ S | (fun i => eval z (P i)) = y}) = (d : WithBot ℕ∞)) :
    ringKrullDim (AffineCoordinateRing S) = ((e + d : ℕ) : WithBot ℕ∞) := by
  let F : (ι → K) → (κ → K) := fun z i => eval z (P i)
  apply le_antisymm
  · have hcover : S = ⋃ _ : Unit, {z ∈ zeroLocus K I | eval z (1 : MvPolynomial ι K) ≠ 0} := by
      rw [hS]
      ext z
      rw [Set.mem_iUnion]
      exact ⟨fun hz => ⟨(), hz, by simp⟩, fun ⟨_, hz, _⟩ => hz⟩
    have hf (y : κ → K) : ringKrullDim (AffineCoordinateRing {z ∈ S | F z = y}) ≤
        (d : WithBot ℕ∞) := by
      by_cases h : y ∈ F '' S
      · exact (hfiber y h).le
      · have he : {z ∈ S | F z = y} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro z ⟨hz, hFz⟩
          exact h ⟨z, hz, hFz⟩
        rw [he, affineCoordinateRing_dim_empty]
        exact bot_le
    have h := affineCoordinateRing_dim_le_add_image_fibers_of_finite_presentation S
      (fun _ : Unit => I) (fun _ => 1) hcover P e d hbase.le hf
    simpa only [Nat.cast_add] using h
  · let R : κ ⊕ ι → MvPolynomial ι K := Sum.elim P X
    let Q : ι → MvPolynomial (κ ⊕ ι) K := X ∘ Sum.inr
    let graph := (fun z => Sum.elim (F z) z) '' S
    have hR (z : ι → K) : (fun i => eval z (R i)) = Sum.elim (F z) z := by
      funext i
      cases i <;> simp [F, R]
    have hd := affineCoordinateRing_dim_of_polynomial_leftInverse S R Q (fun z _ i => by
      rw [hR]
      simp [Q])
    rw [show (fun (z : ι → K) i => eval z (R i)) = (fun z => Sum.elim (F z) z) from funext hR] at hd
    apply (affineCoordinateRing_add_le_dim_of_fibers graph (F '' S) hbase.ge ?_).trans_eq hd
    intro y hy
    have he : {z | Sum.elim y z ∈ graph} = {z ∈ S | F z = y} := by
      ext z
      constructor
      · rintro ⟨z', hz', he⟩
        have hz : z' = z := funext fun i => congrFun he (Sum.inr i)
        subst z'
        exact ⟨hz', funext fun i => congrFun he (Sum.inl i)⟩
      · rintro ⟨hz, rfl⟩
        exact ⟨z, hz, rfl⟩
    rw [he]
    exact (hfiber y hy).ge

private noncomputable def matrixOrbitPolynomials {K : Type} [Field K] {n : ℕ}
    (dual : Bool) (x : Fin n → K) (i : Fin n) : MvPolynomial (MatrixPairIndices n) K :=
  ∑ j : Fin n, X (if dual then (true, j, i) else (false, i, j)) * C (x j)

private theorem eval_matrixOrbitPolynomials {K : Type} [Field K] {n : ℕ}
    (dual : Bool) (x : Fin n → K) (g : KacMatrixGroup K n) :
    (fun i => eval (matrixPairEntries g) (matrixOrbitPolynomials dual x i)) =
      coordinateAction dual g x := by
  funext i
  cases dual <;> simp [matrixOrbitPolynomials, matrixPairEntries, coordinateAction,
    stdAct, dualAct, Matrix.mulVec, dotProduct]

private noncomputable def matrixLeftTranslatePolynomials {K : Type} [Field K] {n : ℕ}
    (g : KacMatrixGroup K n) (i : MatrixPairIndices n) : MvPolynomial (MatrixPairIndices n) K :=
  matrixTranslateAndOnePolynomials g (Sum.inl i)

private theorem eval_matrixLeftTranslatePolynomials {K : Type} [Field K] {n : ℕ}
    (g h : KacMatrixGroup K n) :
    (fun i => eval (matrixPairEntries h) (matrixLeftTranslatePolynomials g i)) =
      matrixPairEntries (g * h) := by
  funext i
  exact congrFun (eval_matrixTranslateAndOnePolynomials g h) (Sum.inl i)

theorem dim_matrixPairLocus_eq_dim_identityComponent
    {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) (hG : MatrixZariskiClosed G) :
    ringKrullDim (AffineCoordinateRing (matrixPairLocus G)) =
      ringKrullDim (AffineCoordinateRing (matrixPairLocus (matrixIdentityComponent G))) := by
  let z := matrixPairEntries (1 : KacMatrixGroup K n)
  let P : MatrixPairIndices n ⊕ MatrixPairIndices n → MvPolynomial (MatrixPairIndices n) K :=
    Sum.elim X (C ∘ z)
  have hp (a : MatrixPairIndices n → K) : (fun i => eval a (P i)) = Sum.elim a z := by
    funext i
    cases i <;> simp [P]
  have hd := affineCoordinateRing_dim_of_polynomial_leftInverse (matrixPairLocus G) P (X ∘ Sum.inl)
    (fun a _ i => by rw [hp]; simp)
  have he : (fun a i => eval a (P i)) '' matrixPairLocus G =
      Set.range fun g : G => Sum.elim (matrixPairEntries g.1) z := by
    ext a
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, (hp _).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨_, ⟨g, rfl⟩, hp _⟩
  rw [he] at hd
  exact le_antisymm (hd.symm.le.trans (dim_matrixPairLocus_times_one_le_identityComponent G hG))
    (affineCoordinateRing_dim_mono fun _ ⟨g, hg⟩ =>
      ⟨⟨g.1, matrixIdentityComponent_le G g.2⟩, hg⟩)

theorem dim_matrixPairLocus_eq_add_orbit_stabilizer
    {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) (hG : MatrixZariskiClosed G)
    (dual : Bool) (x : Fin n → K) (s t : ℕ)
    (hs : zariskiDim (orbitOf G (coordinateAction dual) x) = (s : WithBot ℕ∞))
    (ht : ringKrullDim (AffineCoordinateRing (matrixPairLocus (coordinateStabilizer G dual x))) =
      (t : WithBot ℕ∞)) :
    ringKrullDim (AffineCoordinateRing (matrixPairLocus G)) = ((s + t : ℕ) : WithBot ℕ∞) := by
  obtain ⟨h1, hmul⟩ := coordinateAction_one_mul (K := K) (n := n) dual
  let S := matrixPairLocus G
  let T := matrixPairLocus (coordinateStabilizer G dual x)
  let P := matrixOrbitPolynomials dual x
  let F : (MatrixPairIndices n → K) → (Fin n → K) := fun a i => eval a (P i)
  have hbase : F '' S = orbitOf G (coordinateAction dual) x := by
    ext y
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g.1, g.2, (eval_matrixOrbitPolynomials dual x g.1).symm⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨matrixPairEntries g, ⟨⟨g, hg⟩, rfl⟩, eval_matrixOrbitPolynomials dual x g⟩
  obtain ⟨I, hI⟩ := (matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic G).mp hG
  apply affineCoordinateRing_dim_of_uniform_polynomial_fibers S I hI P s t
  · rw [show (fun a i => eval a (P i)) '' S = F '' S from rfl, hbase]
    exact hs
  · intro y hy
    obtain ⟨g, hg, he⟩ := hbase ▸ hy
    let L := matrixLeftTranslatePolynomials g
    let M := matrixLeftTranslatePolynomials g⁻¹
    have hd := affineCoordinateRing_dim_of_polynomial_leftInverse T L M (by
      rintro _ ⟨h, rfl⟩ i
      change eval (fun j => eval (matrixPairEntries h.1) (matrixLeftTranslatePolynomials g j))
        (matrixLeftTranslatePolynomials g⁻¹ i) = _
      rw [eval_matrixLeftTranslatePolynomials]
      have H := congrFun (eval_matrixLeftTranslatePolynomials g⁻¹ (g * h.1)) i
      simpa only [inv_mul_cancel_left] using H)
    have hset : (fun a i => eval a (L i)) '' T = {a ∈ S | F a = y} := by
      ext a
      constructor
      · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
        change (fun i => eval (matrixPairEntries h.1) (matrixLeftTranslatePolynomials g i)) ∈ S ∧
          F (fun i => eval (matrixPairEntries h.1) (matrixLeftTranslatePolynomials g i)) = y
        rw [eval_matrixLeftTranslatePolynomials]
        exact ⟨⟨⟨g * h.1, G.mul_mem hg h.2.1⟩, rfl⟩, by
            rw [show F (matrixPairEntries (g * h.1)) = coordinateAction dual (g * h.1) x
              from eval_matrixOrbitPolynomials _ _ _, hmul, h.2.2, he]⟩
      · rintro ⟨⟨h, rfl⟩, hhy⟩
        have hEq : coordinateAction dual h.1 x = coordinateAction dual g x :=
          (eval_matrixOrbitPolynomials dual x h.1).symm.trans (hhy.trans he.symm)
        have hx : coordinateAction dual (g⁻¹ * h.1) x = x := by
          rw [hmul, hEq, ← hmul, inv_mul_cancel, h1]
        let u : coordinateStabilizer G dual x := ⟨g⁻¹ * h.1, G.mul_mem (G.inv_mem hg) h.2, hx⟩
        refine ⟨matrixPairEntries u.1, ⟨u, rfl⟩, ?_⟩
        change (fun i => eval (matrixPairEntries u.1) (matrixLeftTranslatePolynomials g i)) =
          matrixPairEntries h.1
        rw [eval_matrixLeftTranslatePolynomials]
        simp [u]
    rw [hset] at hd
    exact hd.trans ht

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial S_mo_289073 FirstOrder FirstOrder.Language FirstOrder.Ring

/-- The affine locus of quasifree vectors together with unipotents in their stabilizer. -/
def matrixQuasifreeIncidenceLocus {K : Type} [Field K] {n : ℕ}
    (p : ℕ) (G : Subgroup (KacMatrixGroup K n)) (dual : Bool) :
    Set ((Fin n ⊕ MatrixPairIndices n) → K) :=
  {z | IsQuasifree G (coordinateAction dual) (z ∘ Sum.inl) ∧
    ∃ g ∈ coordinateStabilizer G dual (z ∘ Sum.inl),
      IsPrimePowerOrder p g ∧ matrixPairEntries g = z ∘ Sum.inr}

theorem matrixQuasifreeIncidence_fiber_eq_component
    {K : Type} [Field K] [IsAlgClosed K] {n p D : ℕ} [CharP K p] (hp : p.Prime)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D)
    (hD : 1 ≤ D) (hlarge : (D + 1) * n < p) (hcover : MatrixSemisimpleContainment p G)
    (hfinite : ∀ g : KacMatrixGroup K n, IsOfFinOrder g)
    (dual : Bool) {x : Fin n → K} (hx : IsQuasifree G (coordinateAction dual) x) :
    {u | Sum.elim x u ∈ matrixQuasifreeIncidenceLocus p G dual} =
      matrixPairLocus (matrixIdentityComponent (coordinateStabilizer G dual x)) := by
  ext u
  change (IsQuasifree G (coordinateAction dual) x ∧
    ∃ g ∈ coordinateStabilizer G dual x, IsPrimePowerOrder p g ∧ matrixPairEntries g = u) ↔ _
  constructor
  · rintro ⟨_, g, hg, hgp, rfl⟩
    exact ⟨⟨g, (mem_matrixIdentityComponent_coordinateStabilizer_iff_of_quasifree
      hp G hG hD hlarge hcover dual hx hg (hfinite g)).mpr hgp⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    have hg := matrixIdentityComponent_le _ g.2
    exact ⟨hx, g.1, hg, (mem_matrixIdentityComponent_coordinateStabilizer_iff_of_quasifree
      hp G hG hD hlarge hcover dual hx hg (hfinite g.1)).mp g.2, rfl⟩

private noncomputable def nilpotentMatrixFormula {α : Type} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (FreeCommRing α)) : Language.ring.Formula α :=
  entriesEqual (fun p : MatrixIndices n => ((A - 1) ^ n) p.1 p.2) fun _ => 0

private theorem realize_nilpotentMatrixFormula {α K : Type} [Field K] [CompatibleRing K]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) (FreeCommRing α)) (v : α → K) :
    (nilpotentMatrixFormula A).Realize v ↔ IsNilpotent (A.map (FreeCommRing.lift v) - 1) := by
  rw [nilpotentMatrixFormula, realize_entriesEqual]
  have he : (((A - 1) ^ n).map (FreeCommRing.lift v)) =
      (A.map (FreeCommRing.lift v) - 1) ^ n := by
    rw [Matrix.map_pow, Matrix.map_sub _ (map_sub (FreeCommRing.lift v)),
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hz : (∀ p : MatrixIndices n, FreeCommRing.lift v (((A - 1) ^ n) p.1 p.2) =
      FreeCommRing.lift v 0) ↔ (A.map (FreeCommRing.lift v) - 1) ^ n = 0 := by
    simp only [map_zero]
    rw [← he]
    exact ⟨fun h => Matrix.ext fun i j => h (i, j),
      fun h p => congrFun (congrFun h p.1) p.2⟩
  exact hz.trans ⟨fun h => ⟨n, h⟩, matrix_pow_dimension_eq_zero_of_nilpotent⟩

private noncomputable def matrixQuasifreeIncidenceFormula {δ : Type} [Finite δ] {n : ℕ}
    (mons : δ → Finset (MatrixIndices n →₀ ℕ)) (dual : Bool)
    (φ : Language.ring.Formula (CoefficientIndices mons ⊕ Fin n)) :
    Language.ring.Formula (CoefficientIndices mons ⊕ (Fin n ⊕ MatrixPairIndices n)) :=
  let A := matrixVariables fun p => Sum.inr (Sum.inr (false, p))
  let B := matrixVariables fun p => Sum.inr (Sum.inr (true, p))
  let x := fun i => FreeCommRing.of (Sum.inr (Sum.inl i))
  φ.relabel (Sum.map id Sum.inl) ⊓
    (inversePair A B ⊓ (matrixEquationsFormula mons Sum.inl A ⊓
      (vectorImageFormula dual A B x x ⊓ nilpotentMatrixFormula A)))

set_option maxHeartbeats 1200000 in
private theorem realize_matrixQuasifreeIncidenceFormula {δ K : Type} [Finite δ] [Field K]
    [CompatibleRing K] {n p : ℕ} [CharP K p] [Fact p.Prime]
    (mons : δ → Finset (MatrixIndices n →₀ ℕ)) (dual : Bool)
    (φ : Language.ring.Formula (CoefficientIndices mons ⊕ Fin n))
    (c : CoefficientIndices mons → K) (G : Subgroup (KacMatrixGroup K n))
    (hG : ∀ g : KacMatrixGroup K n, g ∈ G ↔
      ∀ i, eval (fun q => g.val q.1 q.2) (polynomialWithCoefficients mons c i) = 0)
    (hφ : ∀ x, φ.Realize (Sum.elim c x) ↔ IsQuasifree G (coordinateAction dual) x)
    (z : (Fin n ⊕ MatrixPairIndices n) → K) :
    (matrixQuasifreeIncidenceFormula mons dual φ).Realize (Sum.elim c z) ↔
      z ∈ matrixQuasifreeIncidenceLocus p G dual := by
  let A : Matrix (Fin n) (Fin n) K := fun i j => z (Sum.inr (false, i, j))
  let B : Matrix (Fin n) (Fin n) K := fun i j => z (Sum.inr (true, i, j))
  let x := z ∘ Sum.inl
  have hv : Sum.elim c z ∘ Sum.map id Sum.inl = Sum.elim c x := by
    funext i
    cases i <;> rfl
  let V := CoefficientIndices mons ⊕ (Fin n ⊕ MatrixPairIndices n)
  let var (b : Bool) : MatrixIndices n → V := fun q => Sum.inr (Sum.inr (b, q))
  let lift := FreeCommRing.lift (Sum.elim c z)
  have hA : (matrixVariables (var false)).map lift = A :=
    eval_matrixVariables (var false) (Sum.elim c z)
  have hB : (matrixVariables (var true)).map lift = B :=
    eval_matrixVariables (var true) (Sum.elim c z)
  have hmap : ((if dual then (matrixVariables (var true)).transpose
      else matrixVariables (var false)).map lift) = if dual then B.transpose else A := by
    cases dual
    · simpa only [Bool.false_eq_true, ↓reduceIte] using hA
    · simpa only [↓reduceIte, Matrix.transpose_map] using congrArg Matrix.transpose hB
  simp only [matrixQuasifreeIncidenceFormula, Formula.realize_inf, Formula.realize_relabel,
    hv, hφ, realize_inversePair, realize_matrixEquationsFormula, realize_vectorImageFormula,
    realize_nilpotentMatrixFormula, show ∀ (b : Bool), (fun q : MatrixIndices n =>
      (Sum.inr (Sum.inr (b, q)) : V)) = var b from fun _ => rfl,
    show FreeCommRing.lift (Sum.elim c z) = lift from rfl, hmap, hA, hB, Sum.elim_comp_inl]
  have hxvar : (fun i : Fin n => lift (FreeCommRing.of (Sum.inr (Sum.inl i)))) = x := by
    funext i
    exact FreeCommRing.lift_of (Sum.elim c z) (Sum.inr (Sum.inl i))
  rw [hxvar]
  change (IsQuasifree G (coordinateAction dual) x ∧
    (A * B = 1 ∧ B * A = 1) ∧
    (∀ i, eval (fun q => A q.1 q.2) (polynomialWithCoefficients mons c i) = 0) ∧
    (if dual then B.transpose else A).mulVec x = x ∧ IsNilpotent (A - 1)) ↔ _
  constructor
  · rintro ⟨hx, ⟨hAB, hBA⟩, he, hfix, hnil⟩
    let g : KacMatrixGroup K n := ⟨A, B, hAB, hBA⟩
    refine ⟨hx, g, ⟨(hG g).mpr he, ?_⟩,
      (isNilpotent_sub_one_iff_pow_prime_pow_eq_one (p := p) g).mp hnil, ?_⟩
    · cases dual <;> exact hfix
    · funext i
      rcases i with ⟨b, i, j⟩
      cases b <;> rfl
  · rintro ⟨hx, g, ⟨hg, hfix⟩, hunip, he⟩
    have hA : A = g.val := Matrix.ext fun i j => (congrFun he (false, i, j)).symm
    have hB : B = g.inv := Matrix.ext fun i j => (congrFun he (true, i, j)).symm
    rw [hA, hB]
    exact ⟨hx, ⟨g.val_inv, g.inv_val⟩, (hG g).mp hg, by cases dual <;> exact hfix,
      (isNilpotent_sub_one_iff_pow_prime_pow_eq_one (p := p) g).mpr hunip⟩

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial S_mo_289073 FirstOrder FirstOrder.Language FirstOrder.Ring

private theorem exists_quasifree_incidence_formula
    {K : Type} [Field K] [IsAlgClosed K] [CompatibleRing K]
    {n p D : ℕ} [CharP K p] [Fact p.Prime]
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D)
    (hD : 1 ≤ D) (dual : Bool) :
    ∃ (α : Type) (_ : Finite α) (φ : Language.ring.Formula (α ⊕ (Fin n ⊕ MatrixPairIndices n)))
      (c : α → K), ∀ z, φ.Realize (Sum.elim c z) ↔ z ∈ matrixQuasifreeIncidenceLocus p G dual := by
  classical
  obtain ⟨E, hEd, hE⟩ := hG
  let δ := ↥E
  let mons (i : δ) := i.val.support
  let c : CoefficientIndices mons → K := fun i => i.1.val.coeff i.2.val
  have hd (i : δ) (e : MatrixIndices n →₀ ℕ) (he : e ∈ mons i) :
      (e.sum fun _ k => k) ≤ D := (MvPolynomial.le_totalDegree he).trans (hEd i.val i.property)
  have hg := realize_matrix_coefficients G E hE
  obtain ⟨φ, hφ⟩ := exists_quasifree_formula mons D hD hd
  exact ⟨CoefficientIndices mons, inferInstance, matrixQuasifreeIncidenceFormula mons dual (φ dual), c,
    realize_matrixQuasifreeIncidenceFormula mons dual (φ dual) c G hg (hφ K c G hg dual)⟩

set_option maxHeartbeats 1200000 in
/-- Modality is the dimension of the total quasifree incidence minus the group dimension. -/
theorem modalityAtLeast_iff_dim_quasifree_incidence
    {K : Type} [Field K] [IsAlgClosed K] {n p D : ℕ} [CharP K p] (hp : p.Prime)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D)
    (hD : 1 ≤ D) (hlarge : (D + 1) * n < p) (hcover : MatrixSemisimpleContainment p G)
    (hfinite : ∀ g : KacMatrixGroup K n, IsOfFinOrder g)
    (dual : Bool) (g m : ℕ)
    (hg : ringKrullDim (AffineCoordinateRing (matrixPairLocus G)) = (g : WithBot ℕ∞)) :
    ModalityAtLeast G (coordinateAction dual) m ↔ ((g + m : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (AffineCoordinateRing (matrixQuasifreeIncidenceLocus p G dual)) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let := compatibleRingOfRing K
  have hEqns := hG
  obtain ⟨E, _, hE⟩ := hEqns
  have hGa : IsAlgebraicSubgroup K n G := ⟨E, hE⟩
  have hGc : MatrixZariskiClosed G := matrixZariskiClosed_of_isAlgebraic hGa
  let I := matrixQuasifreeIncidenceLocus p G dual
  let T (s : ℕ) := quasifreeStratum G (coordinateAction dual) s
  let J (s : ℕ) := {z ∈ I | z ∘ Sum.inl ∈ T s}
  have hstab (x : Fin n → K) : MatrixZariskiClosed (coordinateStabilizer G dual x) := by
    obtain ⟨E', _, hE'⟩ := hasEquationsOfDegree_coordinateStabilizer hG hD dual x
    exact matrixZariskiClosed_of_isAlgebraic ⟨E', hE'⟩
  have hd (s : ℕ) (x : Fin n → K) (hx : x ∈ T s) : ∃ t : ℕ, s + t = g ∧
      ringKrullDim (AffineCoordinateRing (matrixPairLocus (coordinateStabilizer G dual x))) =
        (t : WithBot ℕ∞) := by
    obtain ⟨t, ht⟩ := exists_affineCoordinateRing_dim_eq_nat
      (show (matrixPairLocus (coordinateStabilizer G dual x)).Nonempty from ⟨_, 1, rfl⟩)
    have hs := (dim_matrixPairLocus_eq_add_orbit_stabilizer G hGc dual x s t hx.2 ht).symm.trans hg
    exact ⟨t, by exact_mod_cast hs, ht⟩
  obtain ⟨α, hα, φ, c, hφ⟩ := exists_quasifree_incidence_formula (p := p) G hG hD dual
  let : Finite α := hα
  have hjdim (s e : ℕ) (he : zariskiDim (T s) = (e : WithBot ℕ∞)) (hT : (T s).Nonempty) :
      ∃ t : ℕ, s + t = g ∧ ringKrullDim (AffineCoordinateRing (J s)) =
        ((e + t : ℕ) : WithBot ℕ∞) := by
    obtain ⟨x₀, hx₀⟩ := hT
    obtain ⟨t, hst, _⟩ := hd s x₀ hx₀
    refine ⟨t, hst, ?_⟩
    obtain ⟨β, hβ, ψ, v, hψ⟩ := exists_quasifreeStratum_formula G hGa dual s
    let : Finite β := hβ
    let χ : Language.ring.Formula ((α ⊕ β) ⊕ (Fin n ⊕ MatrixPairIndices n)) :=
      φ.relabel (Sum.map Sum.inl id) ⊓ ψ.relabel (Sum.map Sum.inr Sum.inl)
    let w := Sum.elim c v
    have hχ (z : (Fin n ⊕ MatrixPairIndices n) → K) :
        χ.Realize (Sum.elim w z) ↔ z ∈ J s := by
      have hA : Sum.elim w z ∘ Sum.map Sum.inl id = Sum.elim c z := by
        funext i
        cases i <;> rfl
      have hB : Sum.elim w z ∘ Sum.map Sum.inr Sum.inl = Sum.elim v (z ∘ Sum.inl) := by
        funext i
        cases i <;> rfl
      simp only [χ, Formula.realize_inf, Formula.realize_relabel, hA, hB, hφ, hψ]
      rfl
    have hJ : {z | χ.Realize (Sum.elim w z)} = J s := Set.ext hχ
    rw [← hJ]
    refine affineCoordinateRing_dim_of_definable_uniform_fibers χ w (T s) e t he
      (fun z hz => ((hχ z).mp hz).2) fun x hx => ?_
    have hf : {y | χ.Realize (Sum.elim w (Sum.elim x y))} =
        {y | Sum.elim x y ∈ I} := by
      ext y
      rw [Set.mem_ofPred_eq, hχ]
      change (_ ∧ x ∈ T s) ↔ _
      exact and_iff_left hx
    rw [hf, matrixQuasifreeIncidence_fiber_eq_component hp G hG hD hlarge hcover hfinite dual hx.1,
      ← dim_matrixPairLocus_eq_dim_identityComponent _ (hstab x)]
    obtain ⟨t', hst', ht'⟩ := hd s x hx
    have h : t' = t := by omega
    rwa [h] at ht'
  constructor
  · rintro ⟨s, hs⟩
    have hT : (T s).Nonempty := by
      by_contra h
      have h' := Set.not_nonempty_iff_eq_empty.mp h
      change _ ≤ zariskiDim (T s) at hs
      rw [h', zariskiDim_empty] at hs
      exact (not_le_of_gt (WithBot.bot_lt_coe _) hs)
    obtain ⟨e, _, he⟩ := exists_zariskiDim_eq_nat hT
    obtain ⟨t, hst, hJ⟩ := hjdim s e he hT
    have hsem : s + m ≤ e := by
      change _ ≤ zariskiDim (T s) at hs
      rw [he] at hs
      exact_mod_cast hs
    have hlem : g + m ≤ e + t := by omega
    apply le_trans _ (affineCoordinateRing_dim_mono (show J s ⊆ I from fun _ hz => hz.1))
    rw [hJ]
    exact_mod_cast hlem
  · intro hI
    have hcover' : I ⊆ ⋃ s : Fin (n + 1), J s := by
      intro z hz
      let x := z ∘ Sum.inl
      obtain ⟨h1, _⟩ := coordinateAction_one_mul (K := K) (n := n) dual
      obtain ⟨s, hs, hs'⟩ := exists_zariskiDim_eq_nat
        (show (orbitOf G (coordinateAction dual) x).Nonempty from ⟨x, 1, G.one_mem, h1 x⟩)
      exact Set.mem_iUnion.mpr ⟨⟨s, by omega⟩, hz, hz.1, hs'⟩
    have hex : ∃ s : Fin (n + 1), ((g + m : ℕ) : WithBot ℕ∞) ≤
        ringKrullDim (AffineCoordinateRing (J s)) := by
      by_contra! h
      let f (s : Fin (n + 1)) := ringKrullDim (AffineCoordinateRing (J s))
      have hsup : Finset.univ.sup f < ((g + m : ℕ) : WithBot ℕ∞) :=
        (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr (fun s _ => h s)
      have hbound : ringKrullDim (AffineCoordinateRing I) ≤ Finset.univ.sup f := by
        apply affineCoordinateRing_dim_le_of_finite_cover (fun s : Fin (n + 1) => J s) hcover'
        intro s
        exact Finset.le_sup (f := f) (Finset.mem_univ s)
      change ((g + m : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (AffineCoordinateRing I) at hI
      exact (not_lt_of_ge hI) (hbound.trans_lt hsup)
    obtain ⟨s, hs⟩ := hex
    have hJs : (J s).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, affineCoordinateRing_dim_empty] at hs
      exact (not_le_of_gt (WithBot.bot_lt_coe _) hs)
    have hT : (T s).Nonempty := by
      obtain ⟨z, hz⟩ := hJs
      exact ⟨z ∘ Sum.inl, hz.2⟩
    obtain ⟨e, _, he⟩ := exists_zariskiDim_eq_nat hT
    obtain ⟨t, hst, hJ⟩ := hjdim s e he hT
    rw [hJ] at hs
    have hgem : g + m ≤ e + t := by exact_mod_cast hs
    have hm : s.val + m ≤ e := by omega
    refine ⟨s.val, ?_⟩
    change _ ≤ zariskiDim (T s)
    rw [he]
    exact_mod_cast hm

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open S_mo_289073

/-- Fixed affine points of the incidence locus are the rational vector–matrix pairs. -/
noncomputable def matrixQuasifreeIncidenceFixedEquiv
    {K : Type} [Field K] {n : ℕ} (p : ℕ) (F : K →+* K)
    (G : Subgroup (KacMatrixGroup K n)) (dual : Bool) :
    {z : (Fin n ⊕ MatrixPairIndices n) → K //
      z ∈ matrixQuasifreeIncidenceLocus p G dual ∧ F ∘ z = z} ≃
    {z : (Fin n → K) × KacMatrixGroup K n //
      IsQuasifree G (coordinateAction dual) z.1 ∧ F ∘ z.1 = z.1 ∧
      Matrix.GeneralLinearGroup.map F z.2 = z.2 ∧ IsPrimePowerOrder p z.2 ∧
      z.2 ∈ coordinateStabilizer G dual z.1} := by
  have hmap (g : KacMatrixGroup K n) :
      matrixPairEntries (Matrix.GeneralLinearGroup.map F g) = F ∘ matrixPairEntries g := by
    funext ⟨b, i, j⟩
    cases b <;> rfl
  let e (z : (Fin n → K) × KacMatrixGroup K n) :=
    Sum.elim z.1 (matrixPairEntries z.2)
  have he : Function.Injective e := by
    intro x y h
    exact Prod.ext (congrArg (fun z => z ∘ Sum.inl) h)
      (matrixPairEntries_injective (congrArg (fun z => z ∘ Sum.inr) h))
  apply Equiv.symm
  refine Equiv.ofBijective (fun z => ⟨e z.1, ⟨z.2.1, z.1.2, z.2.2.2.2.2, z.2.2.2.2.1, rfl⟩, ?_⟩)
    ⟨fun x y h => Subtype.ext (he (congrArg Subtype.val h)), ?_⟩
  · funext i
    cases i with
    | inl i => exact congrFun z.2.2.1 i
    | inr i => exact congrFun ((hmap z.1.2).symm.trans (congrArg matrixPairEntries z.2.2.2.1)) i
  · rintro ⟨z, ⟨hx, g, hg, hp, he⟩, hF⟩
    have hv : F ∘ (z ∘ Sum.inl) = z ∘ Sum.inl :=
      congrArg (fun x => x ∘ Sum.inl) hF
    have hgF : Matrix.GeneralLinearGroup.map F g = g := by
      apply matrixPairEntries_injective
      rw [hmap, he]
      exact congrArg (fun x => x ∘ Sum.inr) hF
    refine ⟨⟨(z ∘ Sum.inl, g), hx, hv, hgF, hp, hg⟩, Subtype.ext ?_⟩
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun he i

/-- The two affine incidence loci have equal point counts over every extension of a rational form. -/
theorem natCard_matrixQuasifreeIncidenceLocus_fixed_pow_eq_dual
    {K : Type} [Field K] [IsAlgClosed K] {n p q D : ℕ} [CharP K p] (hp : p.Prime)
    (F : K ≃+* K) (hq : 1 < q) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n)) (hG : HasEquationsOfDegree G D)
    (hD : 1 ≤ D) (hlarge : (D + 1) * n < p)
    (hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G)
    (hcover : MatrixSemisimpleContainment p G) (hconj : MatrixMaximalToriConjugate G)
    (m : ℕ) (hm : 0 < m) :
    Nat.card {z : (Fin n ⊕ MatrixPairIndices n) → K //
      z ∈ matrixQuasifreeIncidenceLocus p G false ∧ (F ^ m).toRingHom ∘ z = z} =
    Nat.card {z : (Fin n ⊕ MatrixPairIndices n) → K //
      z ∈ matrixQuasifreeIncidenceLocus p G true ∧ (F ^ m).toRingHom ∘ z = z} := by
  let E := F ^ m
  have hq' := one_lt_pow₀ hq hm.ne'
  have hF' := ringAut_pow_eq_power F hF m
  have hG' := matrixGroup_preserves_frobenius_pow F G hGF m
  let : Finite (MatrixRationalVectors E.toRingHom n) :=
    finite_matrixRationalVectors E.toRingHom hq' hF'
  let : Fintype (MatrixRationalVectors E.toRingHom n) := Fintype.ofFinite _
  have hcount (dual : Bool) :=
    (matrixQuasifreeIncidenceCount_eq_card_pair hp E.toRingHom hq' hF' G hG hD hlarge dual).trans
      (Nat.card_congr (matrixQuasifreeIncidenceFixedEquiv p E.toRingHom G dual)).symm
  exact (hcount false).symm.trans
    ((matrixQuasifreeIncidenceCount_eq_dual hp E hq' hF' G hG hD hlarge hG' hcover hconj).trans
      (hcount true))

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial

/-- Polynomial evaluation preserves rational coordinates when its coefficients are fixed. -/
private theorem fixed_eval_of_fixed_coefficients {K ι : Type} [Field K]
    (F : K →+* K) {x : ι → K} (hx : F ∘ x = x) {P : MvPolynomial ι K}
    (hP : map F P = P) : F (eval x P) = eval x P := by
  have h := hom_eval₂ P (RingHom.id K) F x
  rw [RingHom.comp_id, ← Function.comp_def, hx] at h
  change F (eval x P) = eval₂ F x P at h
  rw [← eval_map, hP] at h
  exact h

/-- Each positive power of Frobenius fixes a field of the expected size. -/
theorem natCard_iterateFrobenius_fixedField {K : Type} [Field K] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] [CharP K p] {j : ℕ} (hj : 0 < j) :
    Nat.card ((iterateFrobenius K p j).eqLocusField (RingHom.id K)) = p ^ j := by
  let P : Polynomial K := Polynomial.X ^ p ^ j - Polynomial.X
  have hp := (Fact.out : p.Prime)
  have hdeg : P.natDegree = p ^ j :=
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq K hj.ne' hp.one_lt
  have hsep : P.Separable := galois_poly_separable p _ (dvd_pow (dvd_refl p) hj.ne')
  have he : ((iterateFrobenius K p j).eqLocusField (RingHom.id K) : Set K) = P.rootSet K := by
    ext x
    rw [Polynomial.mem_rootSet_of_ne (FiniteField.X_pow_card_pow_sub_X_ne_zero K hj.ne' hp.one_lt)]
    change (iterateFrobenius K p j) x = x ↔ P.eval x = 0
    rw [show P = Polynomial.X ^ p ^ j - Polynomial.X from rfl, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero]
    exact Iff.rfl
  change Nat.card (↥((iterateFrobenius K p j).eqLocusField (RingHom.id K) : Set K)) = _
  rw [he, Nat.card_eq_fintype_card, Polynomial.card_rootSet_eq_natDegree hsep ?_, hdeg]
  exact IsAlgClosed.splits _

/-- Noether normalization bounds the rational-point growth of an affine set from above. -/
theorem exists_natCard_affine_fixed_iterateFrobenius_le
    {K ι : Type} [Field K] [IsAlgClosed K] [Fintype ι]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    [Algebra.IsAlgebraic (ZMod p) K] {S : Set (ι → K)} (hS : S.Nonempty)
    {d : ℕ} (hd : ringKrullDim (AffineCoordinateRing S) = (d : WithBot ℕ∞)) :
    ∃ B a : ℕ, 0 < a ∧ ∀ j : ℕ, 0 < j → a ∣ j →
      Nat.card {x : ι → K // x ∈ S ∧ iterateFrobenius K p j ∘ x = x} ≤
        B * (p ^ j) ^ d := by
  classical
  let I := vanishingIdeal K S
  let A := AffineCoordinateRing S
  let mk := Ideal.Quotient.mkₐ K I
  let : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr fun h => by
    obtain ⟨x, hx⟩ := hS
    have h1 : (1 : MvPolynomial ι K) ∈ vanishingIdeal K S := by rw [h]; trivial
    exact one_ne_zero ((map_one (eval x)).symm.trans (h1 x hx))
  obtain ⟨e, g, hg, hgi⟩ := exists_integral_inj_algHom_of_fg K A
  let R := MvPolynomial (Fin e) K
  let : Algebra R A := g.toRingHom.toAlgebra
  let : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  let : Algebra.IsIntegral R A := ⟨hgi⟩
  have he : ringKrullDim A = (e : WithBot ℕ∞) := by
    rw [integral_dimension (R := R), MvPolynomial.ringKrullDim_of_isNoetherianRing]
    simp [ringKrullDim_eq_zero_of_field]
  have hed : e = d := by exact_mod_cast he.symm.trans hd
  have hpre (i : Fin e) : ∃ t, mk t = g (X i) :=
    Ideal.Quotient.mk_surjective _
  choose P hP using hpre
  have hmk : mk.comp (bind₁ P) = g := by
    ext i
    simpa only [AlgHom.comp_apply, bind₁_X_right] using hP i
  have hint (i : ι) : ∃ f : Polynomial R, f.Monic ∧ Polynomial.aeval (mk (X i)) f = 0 :=
    Algebra.IsIntegral.isIntegral (R := R) (mk (X i))
  choose Q hQ hQeval using hint
  have hroot (x : ι → K) (hx : x ∈ S) (i : ι) :
      (Q i).eval₂ (eval (fun k => eval x (P k))) (x i) = 0 := by
    let act : A →ₐ[K] K := Ideal.Quotient.liftₐ I (aeval x) (fun f hf => hf x hx)
    have hcomp' : act.comp g = aeval (fun k => eval x (P k)) := by
      rw [← hmk]
      apply MvPolynomial.algHom_ext
      intro k
      simp only [AlgHom.comp_apply, bind₁_X_right, aeval_X]
      rfl
    have hcomp : act.toRingHom.comp g.toRingHom = eval (fun k => eval x (P k)) :=
      congrArg AlgHom.toRingHom hcomp'
    have hf := congrArg act.toRingHom (hQeval i)
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at hf
    have hs : algebraMap R (MvPolynomial ι K ⧸ I) = g.toRingHom := rfl
    have hi : act.toRingHom (mk (X i)) = x i := by
      change aeval x (X i) = x i
      exact aeval_X _ _
    rwa [hs, hi, hcomp] at hf
  obtain ⟨a, ha, haP⟩ := exists_iterateFrobenius_fixes_polynomial_finset p (Finset.univ.image P)
  refine ⟨∏ i, (Q i).natDegree, a, ha, fun j hj haj => ?_⟩
  let F := iterateFrobenius K p j
  let E := F.eqLocusField (RingHom.id K)
  let : Finite E := finite_frobeniusFixedField F (one_lt_pow₀ (Fact.out : p.Prime).one_lt hj.ne')
    (fun x => show iterateFrobenius K p j x = x ^ (p ^ j) from iterateFrobenius_def p j x)
  let : Fintype E := Fintype.ofFinite E
  have hfix (k : Fin e) : map F (P k) = P k := by
    have h := haP (P k) (Finset.mem_image_of_mem P (Finset.mem_univ k))
    have hper (s : ι →₀ ℕ) : Function.IsPeriodicPt (frobenius K p) a ((P k).coeff s) := by
      change (frobenius K p)^[a] ((P k).coeff s) = (P k).coeff s
      rw [← coe_iterateFrobenius, ← coeff_map, h]
    ext s
    rw [coeff_map]
    change iterateFrobenius K p j ((P k).coeff s) = (P k).coeff s
    rw [coe_iterateFrobenius]
    obtain ⟨r, hr⟩ := haj
    rw [hr]
    exact (hper s).mul_const r
  let Roots (y : Fin e → E) (i : ι) :=
    ((Q i).map (eval (fun k => (y k : K)))).rootSet K
  let f (z : {x : ι → K // x ∈ S ∧ F ∘ x = x}) : Σ y : Fin e → E, ∀ i, Roots y i := by
    let y : Fin e → E := fun k => ⟨eval z.1 (P k), fixed_eval_of_fixed_coefficients F z.2.2 (hfix k)⟩
    refine ⟨y, fun i => ⟨z.1 i, ?_⟩⟩
    rw [Polynomial.mem_rootSet_of_ne ((hQ i).map _).ne_zero]
    change ((Q i).map (eval (fun k => (y k : K)))).eval (z.1 i) = 0
    rw [Polynomial.eval_map]
    exact hroot z.1 z.2.1 i
  have hf : Function.Injective f := by
    intro x y h
    have h' := congrArg (fun z : Σ a : Fin e → E, ∀ i, Roots a i => fun i => (z.2 i : K)) h
    exact Subtype.ext (funext fun i => congrFun h' i)
  have hroots (y : Fin e → E) (i : ι) : Nat.card (Roots y i) ≤ (Q i).natDegree := by
    exact (Polynomial.ncard_rootSet_le _ _).trans Polynomial.natDegree_map_le
  calc
    _ ≤ Nat.card (Σ y : Fin e → E, ∀ i, Roots y i) := Nat.card_le_card_of_injective f hf
    _ = ∑ y : Fin e → E, Nat.card (∀ i, Roots y i) := Nat.card_sigma
    _ ≤ ∑ _y : Fin e → E, ∏ i, (Q i).natDegree := Finset.sum_le_sum fun y _ => by
      rw [Nat.card_pi]
      exact Finset.prod_le_prod' fun i _ => hroots y i
    _ = _ := by
      have hEc : Fintype.card E = p ^ j :=
        Nat.card_eq_fintype_card.symm.trans (natCard_iterateFrobenius_fixedField p hj)
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, hEc, hed, Nat.mul_comm]

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open MvPolynomial FirstOrder FirstOrder.Language FirstOrder.Ring S_mo_289073

private theorem exists_pos_period_affine_point {K ι : Type} [Field K] [Finite ι]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    [Algebra.IsAlgebraic (ZMod p) K] (x : ι → K) :
    ∃ a : ℕ, 0 < a ∧ ∀ j : ℕ, a ∣ j → iterateFrobenius K p j ∘ x = x := by
  obtain ⟨a, ha, hax⟩ := exists_pos_common_period (frobenius K p) x
    (fun i => mem_periodicPts_frobenius_of_algebraic p (x i))
  refine ⟨a, ha, fun j hj => ?_⟩
  obtain ⟨r, rfl⟩ := hj
  funext i
  change iterateFrobenius K p (a * r) (x i) = x i
  rw [coe_iterateFrobenius]
  exact (hax i).mul_const r

private theorem finite_fixed_affine_points {K ι : Type} [Field K] [Finite ι]
    (p : ℕ) [Fact p.Prime] [CharP K p] (S : Set (ι → K)) {j : ℕ} (hj : 0 < j) :
    Finite {x : ι → K // x ∈ S ∧ iterateFrobenius K p j ∘ x = x} := by
  let F := iterateFrobenius K p j
  let E := F.eqLocusField (RingHom.id K)
  let : Finite E := finite_frobeniusFixedField F (one_lt_pow₀ (Fact.out : p.Prime).one_lt hj.ne')
    (iterateFrobenius_def p j)
  exact Finite.of_injective (fun x i => (⟨x.1 i, congrFun x.2.2 i⟩ : E))
    (fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i)))

/-- The lower estimate needed for a positive-dimensional principal open of an
irreducible affine variety over the algebraic closure of the prime field. -/
def PrimeOpenPointLowerBound (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] : Prop :=
  ∀ {n d : ℕ} (P : Ideal (MvPolynomial (Fin n) K)) (f : MvPolynomial (Fin n) K),
    P.IsPrime → f ∉ P → 0 < d → (d : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) K ⧸ P) →
    ∃ C a b : ℕ, 0 < C ∧ 0 < a ∧ ∀ j : ℕ, b ≤ j → 0 < j → a ∣ j →
      (p ^ j) ^ d ≤ C * Nat.card {x : Fin n → K //
        (x ∈ zeroLocus K P ∧ eval x f ≠ 0) ∧ iterateFrobenius K p j ∘ x = x}

private theorem exists_natCard_affine_fixed_iterateFrobenius_ge_of_primeOpen
    {K α ι : Type} [Field K] [IsAlgClosed K] [CompatibleRing K] [Finite α] [Fintype ι]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    [Algebra.IsAlgebraic (ZMod p) K] (hLower : PrimeOpenPointLowerBound K p)
    (φ : Language.ring.Formula (α ⊕ ι)) (v : α → K) {S : Set (ι → K)}
    (hS : ∀ x, φ.Realize (Sum.elim v x) ↔ x ∈ S)
    {d : ℕ} (hd : (d : WithBot ℕ∞) ≤ ringKrullDim (AffineCoordinateRing S)) :
    ∃ C a b : ℕ, 0 < C ∧ 0 < a ∧ ∀ j : ℕ, b ≤ j → 0 < j → a ∣ j →
      (p ^ j) ^ d ≤ C * Nat.card {x : ι → K // x ∈ S ∧ iterateFrobenius K p j ∘ x = x} := by
  classical
  by_cases h0 : d = 0
  · subst d
    have hn : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, affineCoordinateRing_dim_empty] at hd
      exact (not_le_of_gt (WithBot.bot_lt_coe _) hd)
    obtain ⟨x, hx⟩ := hn
    obtain ⟨a, ha, hax⟩ := exists_pos_period_affine_point p x
    refine ⟨1, a, 0, by decide, ha, fun j _ hj haj => ?_⟩
    let : Finite {y : ι → K // y ∈ S ∧ iterateFrobenius K p j ∘ y = y} :=
      finite_fixed_affine_points p S hj
    let : Nonempty {y : ι → K // y ∈ S ∧ iterateFrobenius K p j ∘ y = y} :=
      ⟨⟨x, hx, hax j haj⟩⟩
    have hpos := Nat.card_pos (α := {y : ι → K // y ∈ S ∧ iterateFrobenius K p j ∘ y = y})
    rw [pow_zero, one_mul]
    omega
  let e := Fintype.equivFin ι
  let T := (fun x : ι → K => x ∘ e.symm) '' S
  let ψ := φ.relabel (Sum.map id e)
  have hψ (y : Fin (Fintype.card ι) → K) : ψ.Realize (Sum.elim v y) ↔ y ∈ T := by
    have he : Sum.elim v y ∘ Sum.map id e = Sum.elim v (y ∘ e) := by
      funext i
      cases i <;> rfl
    rw [Formula.realize_relabel, he, hS]
    constructor
    · intro hy
      exact ⟨y ∘ e, hy, funext fun i => congrArg y (e.apply_symm_apply i)⟩
    · rintro ⟨x, hx, rfl⟩
      have h : (x ∘ e.symm) ∘ e = x := funext fun i => congrArg x (e.symm_apply_apply i)
      rwa [h]
  have hT : {y | ψ.Realize (Sum.elim v y)} = T := Set.ext hψ
  have hdT : (d : WithBot ℕ∞) ≤ zariskiDim {y | ψ.Realize (Sum.elim v y)} := by
    rw [hT]
    change _ ≤ ringKrullDim (AffineCoordinateRing T)
    rwa [affineCoordinateRing_dim_reindex S e.symm]
  obtain ⟨P, f, hP, hf, hdP, hsub⟩ := exists_prime_open_subset_definable ψ v hdT
  obtain ⟨C, a, b, hC, ha, hbound⟩ := hLower P f hP hf (Nat.pos_of_ne_zero h0) hdP
  refine ⟨C, a, b, hC, ha, fun j hbj hj haj => (hbound j hbj hj haj).trans ?_⟩
  let F := iterateFrobenius K p j
  let J := {x : Fin (Fintype.card ι) → K // (x ∈ zeroLocus K P ∧ eval x f ≠ 0) ∧ F ∘ x = x}
  let L := {x : ι → K // x ∈ S ∧ F ∘ x = x}
  let : Finite L := finite_fixed_affine_points p S hj
  let g (x : J) : L := ⟨x.1 ∘ e, (hS _).mp (by
    have h := hsub x.1 x.2.1.1 x.2.1.2
    have he : Sum.elim v x.1 ∘ Sum.map id e = Sum.elim v (x.1 ∘ e) := by
      funext i
      cases i <;> rfl
    rwa [Formula.realize_relabel, he] at h), congrArg (· ∘ e) x.2.2⟩
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    funext i
    have hxy := congrFun (congrArg Subtype.val h) (e.symm i)
    change x.1 (e (e.symm i)) = y.1 (e (e.symm i)) at hxy
    rwa [e.apply_symm_apply] at hxy
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective g hg)

/-- Equal rational point counts determine the dimensions of two ring-definable
sets once the point lower bound for irreducible principal opens is available. -/
theorem affineCoordinateRing_dim_eq_of_fixed_iterateFrobenius_eq
    {K ι : Type} [Field K] [IsAlgClosed K] [CompatibleRing K] [Fintype ι]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    [Algebra.IsAlgebraic (ZMod p) K] (hLower : PrimeOpenPointLowerBound K p)
    (S : Bool → Set (ι → K))
    (hS : ∀ u, ∃ (α : Type) (_ : Finite α) (φ : Language.ring.Formula (α ⊕ ι)) (v : α → K),
      ∀ x, φ.Realize (Sum.elim v x) ↔ x ∈ S u)
    {m : ℕ} (hm : 0 < m)
    (hcount : ∀ j : ℕ, 0 < j → m ∣ j →
      Nat.card {x : ι → K // x ∈ S false ∧ iterateFrobenius K p j ∘ x = x} =
      Nat.card {x : ι → K // x ∈ S true ∧ iterateFrobenius K p j ∘ x = x}) :
    ringKrullDim (AffineCoordinateRing (S false)) = ringKrullDim (AffineCoordinateRing (S true)) := by
  have hle (u : Bool) :
      ringKrullDim (AffineCoordinateRing (S u)) ≤ ringKrullDim (AffineCoordinateRing (S (!u))) := by
    have heq (j : ℕ) (hj : 0 < j) (hmj : m ∣ j) :
        Nat.card {x : ι → K // x ∈ S u ∧ iterateFrobenius K p j ∘ x = x} =
        Nat.card {x : ι → K // x ∈ S (!u) ∧ iterateFrobenius K p j ∘ x = x} := by
      cases u
      · exact hcount j hj hmj
      · exact (hcount j hj hmj).symm
    rcases (S u).eq_empty_or_nonempty with hE | hN
    · rw [hE, affineCoordinateRing_dim_empty]
      exact bot_le
    obtain ⟨x, hx⟩ := hN
    have hN : (S u).Nonempty := ⟨x, hx⟩
    obtain ⟨r, hr, hrx⟩ := exists_pos_period_affine_point p x
    have hN' : (S (!u)).Nonempty := by
      let j := m * r
      have hj : 0 < j := Nat.mul_pos hm hr
      let A := {x : ι → K // x ∈ S u ∧ iterateFrobenius K p j ∘ x = x}
      let : Finite A := finite_fixed_affine_points p (S u) hj
      let : Nonempty A := ⟨⟨x, hx, hrx j (dvd_mul_left r m)⟩⟩
      have hpos := Nat.card_pos (α := A)
      change 0 < Nat.card {x : ι → K // x ∈ S u ∧ iterateFrobenius K p j ∘ x = x} at hpos
      rw [heq j hj (dvd_mul_right m r)] at hpos
      obtain ⟨⟨y, hy, _⟩⟩ := (Nat.card_pos_iff.mp hpos).1
      exact ⟨y, hy⟩
    obtain ⟨d, hd⟩ := exists_affineCoordinateRing_dim_eq_nat hN
    obtain ⟨e, he⟩ := exists_affineCoordinateRing_dim_eq_nat hN'
    rw [hd, he]
    by_contra! h
    have hde : e + 1 ≤ d := by
      have h' : e < d := by exact_mod_cast h
      exact h'
    obtain ⟨α, hα, φ, v, hφ⟩ := hS u
    let : Finite α := hα
    obtain ⟨C, a, b, _, ha, hlo⟩ := exists_natCard_affine_fixed_iterateFrobenius_ge_of_primeOpen
      p hLower φ v hφ (d := e + 1) (hd ▸ (by exact_mod_cast hde))
    obtain ⟨B, a', ha', hup⟩ := exists_natCard_affine_fixed_iterateFrobenius_le p hN' he
    let j := m * a * a' * (b + C * B + 1)
    have hj : 0 < j := by dsimp only [j]; positivity
    have hlarge : b + C * B + 1 ≤ j := Nat.le_mul_of_pos_left _ (by positivity)
    have hmj : m ∣ j := (dvd_mul_right m a).trans ((dvd_mul_right _ a').trans (dvd_mul_right _ _))
    have haj : a ∣ j := (dvd_mul_left a m).trans ((dvd_mul_right _ a').trans (dvd_mul_right _ _))
    have haj' : a' ∣ j := (dvd_mul_left a' (m * a)).trans (dvd_mul_right _ _)
    have hh := hlo j (by omega) hj haj
    rw [heq j hj hmj] at hh
    have hineq := hh.trans (Nat.mul_le_mul_left C (hup j hj haj'))
    have hc : p ^ j ≤ C * B := by
      rw [pow_succ, ← mul_assoc, mul_comm ((p ^ j) ^ e)] at hineq
      exact Nat.le_of_mul_le_mul_right hineq (pow_pos (pow_pos (Fact.out : p.Prime).pos j) e)
    have hp : j < p ^ j := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
    omega
  exact le_antisymm (hle false) (hle true)

end OMA.KacQuasifree.H3

namespace OMA.KacQuasifree.H3

open S_mo_289073 FirstOrder FirstOrder.Language FirstOrder.Ring

/-- The positive-characteristic modality comparison follows from the lower
point estimate for irreducible affine principal opens. -/
theorem largePrime_modality_of_primeOpenPointLowerBound
    (hLower : ∀ p : Nat.Primes, letI : Fact p.1.Prime := ⟨p.2⟩
      PrimeOpenPointLowerBound (AlgebraicClosure (ZMod p.1)) p.1)
    (n m D : ℕ) :
    ∃ B, ∀ p : Nat.Primes, B < p.1 →
      letI : Fact p.1.Prime := ⟨p.2⟩
      let K := AlgebraicClosure (ZMod p.1)
      ∀ G : Subgroup (KacMatrixGroup K n), HasEquationsOfDegree G D →
        (ModalityAtLeast G stdAct m ↔ ModalityAtLeast G dualAct m) := by
  let E := max D 1
  refine ⟨(E + 1) * n, fun p hp => ?_⟩
  let : Fact p.1.Prime := ⟨p.2⟩
  let K := AlgebraicClosure (ZMod p.1)
  dsimp only
  intro G hG
  let := compatibleRingOfRing K
  have hE : HasEquationsOfDegree G E := by
    obtain ⟨P, hP, hG⟩ := hG
    exact ⟨P, fun f hf => (hP f hf).trans (le_max_left _ _), hG⟩
  have hE1 : 1 ≤ E := le_max_right _ _
  have hnp : n ≤ p.1 := (Nat.le_mul_of_pos_left _ (by positivity : 0 < E + 1)).trans hp.le
  have hfin (g : KacMatrixGroup K n) : IsOfFinOrder g :=
    matrix_isOfFinOrder_of_finite_base (F := ZMod p.1) g
  obtain ⟨hcover, hconj⟩ := matrixSemisimpleContainment_and_maximalToriConjugate p.2 hnp hfin G
  obtain ⟨r, hr, hM⟩ := exists_iterateFrobenius_preserves_matrix_group p.1 hE
  let F := iterateFrobeniusEquiv K p.1 r
  let M := matrixEntryAut F (n := n)
  have hMF (g : KacMatrixGroup K n) : M g ∈ G ↔ g ∈ G := hM g
  have hGF : G.map (Matrix.GeneralLinearGroup.map F.toRingHom) = G := by
    apply le_antisymm
    · rintro _ ⟨g, hg, rfl⟩
      exact (hMF g).mpr hg
    · intro g hg
      exact ⟨M.symm g, (hMF (M.symm g)).mp (by rwa [M.apply_symm_apply]), M.apply_symm_apply g⟩
  let S := matrixQuasifreeIncidenceLocus p.1 G
  have hdim : ringKrullDim (AffineCoordinateRing (S false)) = ringKrullDim (AffineCoordinateRing (S true)) := by
    apply affineCoordinateRing_dim_eq_of_fixed_iterateFrobenius_eq p.1 (hLower p) S
      (exists_quasifree_incidence_formula G hE hE1) hr
    intro j hj hjr
    obtain ⟨a, rfl⟩ := hjr
    have ha : 0 < a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hj
    have hF : (F ^ a).toRingHom = iterateFrobenius K p.1 (r * a) := by
      change ((iterateFrobeniusEquiv K p.1 r) ^ a).toRingHom = _
      rw [iterateFrobeniusEquiv_eq_pow, ← pow_mul, ← iterateFrobeniusEquiv_eq_pow]
      rfl
    have hc := natCard_matrixQuasifreeIncidenceLocus_fixed_pow_eq_dual p.2 F
      (one_lt_pow₀ p.2.one_lt hr.ne') (iterateFrobeniusEquiv_def K p.1 r)
      G hE hE1 hp hGF hcover hconj a ha
    rwa [hF] at hc
  obtain ⟨g, hg⟩ := exists_affineCoordinateRing_dim_eq_nat
    (show (matrixPairLocus G).Nonempty from ⟨_, 1, rfl⟩)
  change ModalityAtLeast G (coordinateAction false) m ↔ ModalityAtLeast G (coordinateAction true) m
  rw [modalityAtLeast_iff_dim_quasifree_incidence p.2 G hE hE1 hp hcover hfin false g m hg,
    modalityAtLeast_iff_dim_quasifree_incidence p.2 G hE hE1 hp hcover hfin true g m hg]
  rw [hdim]

end OMA.KacQuasifree.H3

theorem OMA.solution : OMA.R_mo_289073_R1.H3 := by
  intro hpoints K _ _ _ n m G hG
  have hLower : ∀ p : Nat.Primes, letI : Fact p.1.Prime := ⟨p.2⟩
      OMA.KacQuasifree.H3.PrimeOpenPointLowerBound (AlgebraicClosure (ZMod p.1)) p.1 := by
    intro p
    exact fun {n d} => hpoints p (n := n) (d := d)
  exact OMA.KacQuasifree.H3.characteristicZero_quasifree_modality_comparison n m
    (OMA.KacQuasifree.H3.largePrime_modality_of_primeOpenPointLowerBound hLower n m) K G hG
