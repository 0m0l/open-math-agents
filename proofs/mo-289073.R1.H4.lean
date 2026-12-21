import OMAReductions.R_mo_289073_R1

-- Source: https://mathoverflow.net/questions/289073
-- Credit: @magician-blue

/-! # Quasifree orbit cardinalities from the dimension of orbit strata -/

namespace OMA.KacQuasifree.H4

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

-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Algebra/MvPolynomial/Degrees.lean#L91

end OMA.KacQuasifree.H4

namespace OMA.KacQuasifree.H4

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

open S_mo_289073 in
private theorem orbitOf_eq_iff_mem {K : Type} [Field K] {n : ℕ} (dual : Bool)
    (G : Subgroup (KacMatrixGroup K n)) (x y : Fin n → K) :
    orbitOf G (coordinateAction dual) x = orbitOf G (coordinateAction dual) y ↔
      y ∈ orbitOf G (coordinateAction dual) x := by
  obtain ⟨h1, hmul⟩ := coordinateAction_one_mul (K := K) (n := n) dual
  constructor
  · intro h
    rw [h]
    exact ⟨1, G.one_mem, h1 y⟩
  · rintro ⟨g, hg, rfl⟩
    ext z
    constructor
    · rintro ⟨h, hh, rfl⟩
      refine ⟨h * g⁻¹, G.mul_mem hh (G.inv_mem hg), ?_⟩
      rw [← hmul, mul_assoc, inv_mul_cancel, mul_one]
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h * g, G.mul_mem hh hg, hmul h g x⟩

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

end RingFormulas

open scoped Cardinal

private theorem exists_avoid_finite_subsets {K I : Type} [Infinite K]
    (hI : Cardinal.mk I < Cardinal.mk K) (S : I → Set K) (hS : ∀ i, (S i).Finite) :
    ∃ t : K, ∀ i, t ∉ S i := by
  classical
  have hcard : Cardinal.mk (⋃ i, S i) < Cardinal.mk K := by
    rcases lt_or_ge Cardinal.aleph0 (Cardinal.mk K) with hK | hK
    · refine Cardinal.mk_iUnion_le_sum_mk.trans_lt ((Cardinal.sum_le_mk_mul_iSup _).trans_lt ?_)
      have hsup : (⨆ i, Cardinal.mk (S i)) ≤ Cardinal.aleph0 :=
        ciSup_le' fun i => by
          let := (hS i).to_subtype
          exact (Cardinal.lt_aleph0_of_finite (S i)).le
      exact (mul_le_mul_right hsup _).trans_lt
        (Cardinal.mul_lt_of_lt hK.le hI hK)
    · have hfin : Finite I := Cardinal.lt_aleph0_iff_finite.mp (hI.trans_le hK)
      have hfin' : (⋃ i, S i).Finite := Set.finite_iUnion hS
      let := hfin'.to_subtype
      exact (Cardinal.lt_aleph0_of_finite (⋃ i, S i)).trans_le (Cardinal.aleph0_le_mk K)
  by_contra! h
  have hu : (⋃ i, S i) = Set.univ := Set.eq_univ_of_forall fun t => Set.mem_iUnion.mpr (h t)
  rw [hu, Cardinal.mk_univ] at hcard
  exact (lt_irrefl _ hcard)

/-- Fewer than (|K|) nonzero polynomials in finitely many variables have a common
point at which every polynomial is nonzero. -/
theorem exists_eval_all_ne_zero {K I : Type} [Field K] [Infinite K]
    (hI : Cardinal.mk I < Cardinal.mk K) {n : ℕ} (f : I → MvPolynomial (Fin n) K)
    (hf : ∀ i, f i ≠ 0) : ∃ x : Fin n → K, ∀ i, MvPolynomial.eval x (f i) ≠ 0 := by
  classical
  induction n with
  | zero =>
    let x : Fin 0 → K := Fin.elim0
    refine ⟨x, fun i h => hf i ?_⟩
    apply MvPolynomial.funext
    intro y
    have hy : y = x := Subsingleton.elim _ _
    simpa [hy] using h
  | succ n ih =>
    let F (i : I) := MvPolynomial.finSuccEquiv K n (f i)
    have hF (i : I) : F i ≠ 0 := fun h =>
      hf i ((MvPolynomial.finSuccEquiv K n).injective (h.trans (map_zero _).symm))
    obtain ⟨a, ha⟩ := ih (fun i => (F i).leadingCoeff)
      (fun i => Polynomial.leadingCoeff_ne_zero.mpr (hF i))
    let g (i : I) := (F i).map (MvPolynomial.eval a)
    have hg (i : I) : g i ≠ 0 := by
      intro hz
      have h := congrArg (fun p : Polynomial K => p.coeff (F i).natDegree) hz
      exact ha i (by simpa only [g, Polynomial.coeff_map, Polynomial.coeff_zero,
        Polynomial.leadingCoeff] using h)
    obtain ⟨t, ht⟩ := exists_avoid_finite_subsets hI
      (fun i => {t | (g i).IsRoot t}) (fun i => Polynomial.finite_setOfPred_isRoot (hg i))
    refine ⟨Fin.cases t a, fun i hi => ht i ?_⟩
    change (g i).eval t = 0
    have h := MvPolynomial.eval_polynomial_eval_finSuccEquiv (x := a)
      (q := MvPolynomial.C t) (f := f i)
    rw [MvPolynomial.eval_C, hi, ← Polynomial.eval_map_apply, MvPolynomial.eval_C] at h
    exact h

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

open S_mo_289073 in
private theorem isQuasifree_coordinateAction {K : Type} [Field K] {n : ℕ} (dual : Bool)
    {G : Subgroup (KacMatrixGroup K n)}
    {g : KacMatrixGroup K n} (hg : g ∈ G) {x : Fin n → K}
    (hx : IsQuasifree G (coordinateAction dual) x) :
    IsQuasifree G (coordinateAction dual) (coordinateAction dual g x) := by
  obtain ⟨h1, hmul⟩ := coordinateAction_one_mul (K := K) (n := n) dual
  rintro ⟨P, a, ha, hP⟩
  apply hx
  refine ⟨g⁻¹ * P, a, ha, fun t => ?_⟩
  obtain ⟨h, hh, hmat, hfix⟩ := hP t
  refine ⟨g⁻¹ * h * g, G.mul_mem (G.mul_mem (G.inv_mem hg) hh) hg, ?_, ?_⟩
  · simp only [Units.val_mul, mul_inv_rev, inv_inv]
    rw [hmat]
    simp only [mul_assoc]
  · rw [hmul, hmul, hfix, ← hmul, inv_mul_cancel, h1]

open S_mo_289073 in
/-- The orbit type is bounded by the cardinality of the ground field in every finite dimension. -/
theorem mk_quasifreeOrbits_le {K : Type} [Field K] [Infinite K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n))
    (act : KacMatrixGroup K n → (Fin n → K) → Fin n → K) :
    Cardinal.mk (quasifreeOrbits G act) ≤ Cardinal.mk K := by
  let orbit (x : {x // IsQuasifree G act x}) : quasifreeOrbits G act :=
    ⟨orbitOf G act x.1, x.1, x.2, rfl⟩
  have hs : Function.Surjective orbit := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  calc
    _ ≤ Cardinal.mk {x // IsQuasifree G act x} := Cardinal.mk_le_of_surjective hs
    _ ≤ Cardinal.mk (Fin n → K) := Cardinal.mk_le_of_injective Subtype.val_injective
    _ ≤ _ := by
      rw [Cardinal.mk_arrow, Cardinal.mk_fin, Cardinal.lift_id, Cardinal.lift_id]
      exact (Cardinal.power_nat_le_max (c := Cardinal.mk K) (n := n)).trans_eq
        (max_eq_left (Cardinal.aleph0_le_mk K))

end OMA.KacQuasifree.H4

namespace OMA.KacQuasifree.H4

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

end OMA.KacQuasifree.H4

namespace OMA.KacQuasifree.H4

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

end OMA.KacQuasifree.H4

namespace OMA.KacQuasifree.H4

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

end OMA.KacQuasifree.H4

namespace OMA.KacQuasifree.H4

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

end

end OMA.KacQuasifree.H4

namespace OMA.KacQuasifree.H4

open FirstOrder FirstOrder.Language FirstOrder.Ring MvPolynomial S_mo_289073
open scoped Cardinal

private theorem exists_point_avoiding_on_prime_zeroLocus {K I : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (hI : Cardinal.mk I < Cardinal.mk K)
    (P : Ideal (MvPolynomial (Fin n) K)) [P.IsPrime]
    (f : I → MvPolynomial (Fin n) K) (hf : ∀ i, f i ∉ P) :
    ∃ x ∈ zeroLocus K P, ∀ i, eval x (f i) ≠ 0 := by
  let A := MvPolynomial (Fin n) K ⧸ P
  obtain ⟨d, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let B := MvPolynomial (Fin d) K
  let : Algebra B A := g.toRingHom.toAlgebra
  let : Algebra.IsIntegral B A := ⟨hint⟩
  let : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hg
  let J (i : I) := Ideal.span {Ideal.Quotient.mk P (f i)}
  have hJ (i : I) : J i ≠ ⊥ := by
    intro h
    have := Ideal.subset_span (s := {Ideal.Quotient.mk P (f i)}) (Set.mem_singleton _)
    change Ideal.Quotient.mk P (f i) ∈ J i at this
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact hf i this
  have hex (i : I) : ∃ q : B, q ≠ 0 ∧ g q ∈ J i := by
    have h := Ideal.IsIntegral.comap_ne_bot B (hJ i)
    obtain ⟨q, hq⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr h)
    exact ⟨q, fun h => hq (Subtype.ext h), q.property⟩
  choose q hq using hex
  obtain ⟨y, hy⟩ := exists_eval_all_ne_zero hI q fun i => (hq i).1
  let M := vanishingIdeal K {y}
  let Q := Classical.choice (Ideal.nonempty_primesOver (S := A) M)
  let : Q.val.IsPrime := Q.property.1
  have hQM : Q.val.comap (algebraMap B A) = M := Q.property.2.over.symm
  have hQmax : Q.val.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _
    (hQM.symm ▸ (inferInstance : M.IsMaximal))
  let L := Q.val.comap (Ideal.Quotient.mk P)
  let : L.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K (inferInstance : L.IsMaximal)
  have hPL : P ≤ L := fun p hp => by
    change Ideal.Quotient.mk P p ∈ Q.val
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
    exact Ideal.zero_mem _
  refine ⟨x, fun p hp => (mem_vanishingIdeal_singleton_iff x p).mp (hx ▸ hPL hp), ?_⟩
  intro i hi
  have hfL : f i ∈ L := hx.symm ▸ ((mem_vanishingIdeal_singleton_iff x (f i)).mpr hi)
  have hspan : J i ≤ Q.val := (Ideal.span_singleton_le_iff_mem _).mpr hfL
  have hqM : q i ∈ M := hQM ▸ (show q i ∈ Q.val.comap (algebraMap B A) from hspan (hq i).2)
  exact hy i ((mem_vanishingIdeal_singleton_iff y (q i)).mp hqM)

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

/-- A ring-definable subset of dimension at least `d` cannot be covered by fewer than `|K|`
sets of dimension less than `d`. -/
theorem not_cover_definable_by_lower_dimension {α K I : Type} [Finite α] [Field K]
    [IsAlgClosed K] [CompatibleRing K] {n d : ℕ}
    (φ : Language.ring.Formula (α ⊕ Fin n)) (v : α → K)
    (hd : (d : WithBot ℕ∞) ≤ zariskiDim {x | φ.Realize (Sum.elim v x)})
    (hI : Cardinal.mk I < Cardinal.mk K) (T : I → Set (Fin n → K))
    (hT : ∀ i, zariskiDim (T i) < (d : WithBot ℕ∞)) :
    ¬ {x | φ.Realize (Sum.elim v x)} ⊆ ⋃ i, T i := by
  classical
  obtain ⟨P, f, hP, hfP, hPd, hPu⟩ := exists_prime_open_subset_definable φ v hd
  let : P.IsPrime := hP
  have hsep (i : I) : ∃ f : MvPolynomial (Fin n) K, f ∈ vanishingIdeal K (T i) ∧ f ∉ P := by
    by_contra! hn
    have hle : vanishingIdeal K (T i) ≤ P := fun f hf => hn f hf
    exact (not_le_of_gt (hT i)) (hPd.trans (ringKrullDim_le_of_surjective _
      (Ideal.Quotient.factor_surjective hle)))
  choose g hg using hsep
  let a : Option I → MvPolynomial (Fin n) K := fun i => i.elim f g
  have ha (i : Option I) : a i ∉ P := by cases i; exacts [hfP, (hg _).2]
  have hIt : Cardinal.mk (Option I) < Cardinal.mk K := by
    rw [Cardinal.mk_option]
    exact Cardinal.add_one_lt_of_lt (Cardinal.aleph0_le_mk K) hI
  obtain ⟨x, hx, hxa⟩ := exists_point_avoiding_on_prime_zeroLocus hIt P a ha
  intro hcover
  have hxS := hPu x hx (hxa none)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hxS)
  exact hxa (some i) (mem_vanishingIdeal_iff.mp (hg i).1 x hi)

/-- Positive modality forces as many quasifree orbits as elements of the ground field. -/
theorem mk_quasifreeOrbits_eq_of_positive_modality {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (G : Subgroup (KacMatrixGroup K n))
    (hG : IsAlgebraicSubgroup K n G) (dual : Bool)
    (hpos : ModalityAtLeast G (coordinateAction dual) 1) :
    Cardinal.mk (quasifreeOrbits G (coordinateAction dual)) = Cardinal.mk K := by
  classical
  let := compatibleRingOfRing K
  apply (mk_quasifreeOrbits_le G (coordinateAction dual)).antisymm
  by_contra! hsmall
  obtain ⟨s, hs⟩ := hpos
  let O := quasifreeOrbits G (coordinateAction dual)
  let T (o : O) := if zariskiDim o.1 = (s : WithBot ℕ∞) then o.1 else ∅
  have hT (o : O) : zariskiDim (T o) < ((s + 1 : ℕ) : WithBot ℕ∞) := by
    by_cases ho : zariskiDim o.1 = (s : WithBot ℕ∞)
    · simp only [T, ho, if_true]
      exact_mod_cast (Nat.lt_succ_self s)
    · simp only [T, ho, if_false, zariskiDim_empty]
      exact WithBot.bot_lt_coe _
  obtain ⟨α, _, φ, v, hφ⟩ := exists_quasifreeStratum_formula G hG dual s
  have hS : {x | φ.Realize (Sum.elim v x)} = quasifreeStratum G (coordinateAction dual) s :=
    Set.ext hφ
  have hd : ((s + 1 : ℕ) : WithBot ℕ∞) ≤ zariskiDim {x | φ.Realize (Sum.elim v x)} := by
    rwa [hS]
  apply not_cover_definable_by_lower_dimension φ v hd hsmall T hT
  rw [hS]
  intro x hx
  let o : O := ⟨orbitOf G (coordinateAction dual) x, x, hx.1, rfl⟩
  refine Set.mem_iUnion.mpr ⟨o, ?_⟩
  have ho : zariskiDim o.1 = (s : WithBot ℕ∞) := hx.2
  simpa only [T, ho, if_true] using
    (show x ∈ o.1 from ⟨1, G.one_mem, (coordinateAction_one_mul dual).1 x⟩)

end OMA.KacQuasifree.H4

namespace OMA.KacQuasifree.H4

open FirstOrder FirstOrder.Language FirstOrder.Ring MvPolynomial S_mo_289073
open scoped Cardinal

private theorem ltSeries_over_prime_of_not_minimal {R : Type} [CommRing R]
    {I P : Ideal R} [P.IsPrime] (hIP : I ≤ P) (hP : P ∉ I.minimalPrimes) {s : ℕ}
    (hs : (s : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P)) :
    ((s + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) := by
  rw [ringKrullDim_quotient, Order.le_krullDim_iff] at hs ⊢
  obtain ⟨l, hl⟩ := hs
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hIP
  let lifted : LTSeries (PrimeSpectrum.zeroLocus (R := R) I) :=
    ⟨l.length, fun i => ⟨(l i).1, hIP.trans (l i).2⟩, l.step⟩
  let q : PrimeSpectrum.zeroLocus (R := R) I := ⟨⟨Q, hQ.1.1⟩, hQ.1.2⟩
  have hlt : Q < P := lt_of_le_of_ne hQP (fun h => hP (h ▸ hQ))
  have hq : q < lifted.head := by
    change Q < l.head.val.asIdeal
    exact hlt.trans_le l.head.2
  exact ⟨lifted.cons q hq, by simp [lifted, hl]⟩

private theorem exists_orbit_formula {K : Type} [Field K] [CompatibleRing K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) (hG : IsAlgebraicSubgroup K n G)
    (dual : Bool) : ∃ (α : Type) (_ : Finite α) (φ : Language.ring.Formula (α ⊕ Fin n))
      (parameter : (Fin n → K) → (α → K)), ∀ x y : Fin n → K,
        φ.Realize (Sum.elim (parameter x) y) ↔ y ∈ orbitOf G (coordinateAction dual) x := by
  classical
  obtain ⟨P, hP⟩ := exists_finite_equations hG
  let δ := {f // f ∈ P}
  let mons (i : δ) := i.1.support
  let c : CoefficientIndices mons → K := fun i => i.1.1.coeff i.2.1
  have hg := realize_matrix_coefficients G P hP
  exact ⟨CoefficientIndices mons ⊕ Fin n, inferInstance, orbitRelationFormula mons dual,
    Sum.elim c, realize_orbitRelationFormula mons dual c G hg⟩

/-- If positive modality fails, each orbit of dimension `s` contains a nonempty open piece of
one of the finitely many components of the closure of the dimension-`s` stratum. -/
theorem finite_quasifreeOrbits_of_not_positive_modality {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (G : Subgroup (KacMatrixGroup K n))
    (hG : IsAlgebraicSubgroup K n G) (dual : Bool)
    (hpos : ¬ ModalityAtLeast G (coordinateAction dual) 1) :
    Finite (quasifreeOrbits G (coordinateAction dual)) := by
  classical
  let := compatibleRingOfRing K
  let O := quasifreeOrbits G (coordinateAction dual)
  let I (s : Fin (n + 1)) := vanishingIdeal K (quasifreeStratum G (coordinateAction dual) s)
  have hI (s : Fin (n + 1)) : Finite (I s).minimalPrimes :=
    (I s).finite_minimalPrimes_of_isNoetherianRing.to_subtype
  obtain ⟨α, _, φ, parameter, hφ⟩ := exists_orbit_formula G hG dual
  have hex (o : O) : ∃ (s : Fin (n + 1)) (P : (I s).minimalPrimes)
      (f : MvPolynomial (Fin n) K), f ∉ P.val ∧
      ∀ x ∈ zeroLocus K P.val, eval x f ≠ 0 → x ∈ o.val := by
    obtain ⟨o, x, hx, rfl⟩ := o
    have hrefl : x ∈ orbitOf G (coordinateAction dual) x :=
      ⟨1, G.one_mem, (coordinateAction_one_mul dual).1 x⟩
    obtain ⟨s, hs, hd⟩ := exists_zariskiDim_eq_nat ⟨x, hrefl⟩
    have ho : {y | φ.Realize (Sum.elim (parameter x) y)} = orbitOf G (coordinateAction dual) x :=
      Set.ext (hφ x)
    have hsd : (s : WithBot ℕ∞) ≤ zariskiDim {y | φ.Realize (Sum.elim (parameter x) y)} := by
      rw [ho, hd]
      exact le_rfl
    obtain ⟨P, f, hP, hfp, hPd, hsub⟩ := exists_prime_open_subset_definable φ (parameter x) hsd
    let : P.IsPrime := hP
    let j : Fin (n + 1) := ⟨s, Nat.lt_succ_of_le hs⟩
    have hstr : orbitOf G (coordinateAction dual) x ⊆
        quasifreeStratum G (coordinateAction dual) s := by
      intro y hy
      have he := (orbitOf_eq_iff_mem dual G x y).mpr hy
      obtain ⟨g, hg, rfl⟩ := hy
      exact ⟨isQuasifree_coordinateAction dual hg hx, he ▸ hd⟩
    have hIP : I j ≤ P := by
      intro p hp
      by_contra hnp
      have hprod : f * p ∉ P := fun h => (hP.mem_or_mem h).elim hfp hnp
      have hzero : f * p ∈ vanishingIdeal K (zeroLocus K P) := by
        refine mem_vanishingIdeal_iff.mpr fun y hy => ?_
        rw [aeval_eq_eval, map_mul]
        by_cases hfy : eval y f = 0
        · rw [hfy, zero_mul]
        · rw [show eval y p = 0 from mem_vanishingIdeal_iff.mp hp y
            (hstr ((hφ x y).mp (hsub y hy hfy))), mul_zero]
      rw [IsPrime.vanishingIdeal_zeroLocus] at hzero
      exact hprod hzero
    have hPm : P ∈ (I j).minimalPrimes := by
      by_contra h
      exact hpos ⟨s, ltSeries_over_prime_of_not_minimal hIP h hPd⟩
    exact ⟨j, ⟨P, hPm⟩, f, hfp, fun y hy hyf => (hφ x y).mp (hsub y hy hyf)⟩
  choose s P f hf using hex
  let index (o : O) : Σ s : Fin (n + 1), (I s).minimalPrimes := ⟨s o, P o⟩
  apply Finite.of_injective index
  intro a b h
  have hP : (P a).val = (P b).val := congrArg
    (fun q : Σ s : Fin (n + 1), (I s).minimalPrimes => q.2.val) h
  let : (P a).val.IsPrime := (P a).property.1.1
  have hprod : f a * f b ∉ (P a).val := fun hp =>
    (Ideal.IsPrime.mem_or_mem ‹(P a).val.IsPrime› hp).elim (hf a).1 (hP.symm ▸ (hf b).1)
  have hnonempty : ∃ x ∈ zeroLocus K (P a).val, eval x (f a * f b) ≠ 0 := by
    by_contra! hzero
    apply hprod
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := K) (P a).val]
    exact mem_vanishingIdeal_iff.mpr (fun y hy => hzero y hy)
  obtain ⟨x, hx, hxne⟩ := hnonempty
  rw [map_mul, mul_ne_zero_iff] at hxne
  have hxa := (hf a).2 x hx hxne.1
  have hxb := (hf b).2 x (hP ▸ hx) hxne.2
  obtain ⟨a, y, _, rfl⟩ := a
  obtain ⟨b, z, _, rfl⟩ := b
  exact Subtype.ext (((orbitOf_eq_iff_mem dual G y x).mpr hxa).trans
    ((orbitOf_eq_iff_mem dual G z x).mpr hxb).symm)

end OMA.KacQuasifree.H4

theorem OMA.solution : OMA.R_mo_289073_R1.H4 := by
  intro K _ _ n G hG dual
  exact ⟨OMA.KacQuasifree.H4.finite_quasifreeOrbits_of_not_positive_modality G hG dual,
    OMA.KacQuasifree.H4.mk_quasifreeOrbits_eq_of_positive_modality G hG dual⟩
