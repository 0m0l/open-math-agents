import OMAStatements.S_mo_435761
import Mathlib

namespace Mo435761Proof

open OMA.S_mo_435761
open Matrix

/-- The multiplicative group `G_m = GL_1` over `ℚ`, defined by the empty set of equations. -/
abbrev Gm : AffineAlgebraicGroup where
  dim := 1
  eqns := ∅
  one_mem := fun _ _ _ _ hp => False.elim hp
  mul_mem := fun _ _ _ _ _ _ _ _ hp => False.elim hp
  inv_mem := fun _ _ _ _ _ _ hp => False.elim hp

/-- The `ℚ`-point of `G_m = GL_1` corresponding to a nonzero rational `t : ℚˣ`. -/
def gmUnit (t : ℚˣ) : Gm.points ℚ :=
  ⟨⟨Matrix.of (fun _ _ : Fin 1 => (t : ℚ)),
    Matrix.of (fun _ _ : Fin 1 => (t⁻¹ : ℚ)),
    by
      ext i j
      fin_cases i
      fin_cases j
      simp [Matrix.mul_apply, Matrix.of_apply],
    by
      ext i j
      fin_cases i
      fin_cases j
      simp [Matrix.mul_apply, Matrix.of_apply]⟩,
   fun _ hp => False.elim hp⟩

lemma gmUnit_mul (s t : ℚˣ) : gmUnit (s * t) = gmUnit s * gmUnit t := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  fin_cases i
  fin_cases j
  simp [gmUnit, Matrix.mul_apply, Matrix.of_apply]

lemma gmUnit_one : gmUnit 1 = 1 := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  fin_cases i
  fin_cases j
  simp [gmUnit, Matrix.of_apply]

lemma glCoord_gmUnit_some (t : ℚˣ) (i j : Fin 1) :
    glCoord (gmUnit t).1 (some (i, j)) = (t : ℚ) := rfl

lemma glCoord_gmUnit_none (t : ℚˣ) :
    glCoord (gmUnit t).1 none = (t⁻¹ : ℚ) := by
  have hdet : ((Matrix.GeneralLinearGroup.det (gmUnit t).1 : ℚˣ) : ℚ) = (t : ℚ) := by
    change (Matrix.of (fun _ _ : Fin 1 => (t : ℚ))).det = (t : ℚ)
    rw [Matrix.det_fin_one]
    rfl
  have hdet' : Matrix.GeneralLinearGroup.det (gmUnit t).1 = t := Units.ext hdet
  simp [glCoord, hdet']

/-- Net exponent of `t` when evaluating a monomial in `X_{0,0}` and `(det X)⁻¹` at `gmUnit t`. -/
def expOf (d : Option (Fin 1 × Fin 1) →₀ ℕ) : ℤ :=
  (d (some (0, 0)) : ℤ) - (d none : ℤ)

/-- Coefficient of `t^k` in the Laurent expansion of `p` evaluated at `gmUnit t`. -/
noncomputable def laurentCoeff (p : MvPolynomial (Option (Fin 1 × Fin 1)) ℚ) (k : ℤ) : ℚ :=
  ∑ d ∈ p.support.filter (fun d => expOf d = k), p.coeff d

/-- Upper bound on `|k|` for exponents appearing in `p`. -/
noncomputable def laurentBound (p : MvPolynomial (Option (Fin 1 × Fin 1)) ℚ) : ℕ :=
  p.support.sup (fun d => (expOf d).natAbs)

lemma prod_glCoord_gmUnit (d : Option (Fin 1 × Fin 1) →₀ ℕ) (t : ℚˣ) :
    d.prod (fun v k => (glCoord (gmUnit t).1 v) ^ k) = (t : ℚ) ^ (expOf d) := by
  have hfin : d.prod (fun v k => (glCoord (gmUnit t).1 v) ^ k) =
      ∏ v : Option (Fin 1 × Fin 1), (glCoord (gmUnit t).1 v) ^ (d v) := by
    rw [Finsupp.prod_fintype]
    intro v
    simp
  rw [hfin]
  have huniv : (Finset.univ : Finset (Option (Fin 1 × Fin 1))) = {none, some (0, 0)} := by
    ext x
    cases x with
    | none => simp
    | some p =>
      rcases p with ⟨i, j⟩
      fin_cases i
      fin_cases j
      simp
  rw [huniv, Finset.prod_pair (by simp), glCoord_gmUnit_none, glCoord_gmUnit_some]
  have ht : (t : ℚ) ≠ 0 := t.ne_zero
  rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg,
    ← zpow_add₀ ht, expOf, neg_add_eq_sub]

lemma aeval_gmUnit_eq_laurent (p : MvPolynomial (Option (Fin 1 × Fin 1)) ℚ)
    {M : ℕ} (hM : laurentBound p ≤ M) (t : ℚˣ) :
    MvPolynomial.aeval (glCoord (gmUnit t).1) p =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M, laurentCoeff p k * (t : ℚ) ^ k := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  have hmaps : ∀ d ∈ p.support, expOf d ∈ Finset.Icc (-(M : ℤ)) M := by
    intro d hd
    have hle : (expOf d).natAbs ≤ M :=
      le_trans (Finset.le_sup (f := fun d => (expOf d).natAbs) hd) hM
    rw [Finset.mem_Icc]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro k _
  rw [laurentCoeff, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mem_filter] at hd
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
    prod_glCoord_gmUnit, hd.2]

/-- If a Laurent polynomial over `ℚ` vanishes on all of `ℚˣ`, all its coefficients vanish. -/
lemma laurent_sum_eq_zero {M : ℕ} {c : ℤ → ℚ}
    (h : ∀ t : ℚˣ, ∑ k ∈ Finset.Icc (-(M : ℤ)) M, c k * (t : ℚ) ^ k = 0) :
    ∀ k ∈ Finset.Icc (-(M : ℤ)) M, c k = 0 := by
  let P : Polynomial ℚ :=
    ∑ n ∈ Finset.range (2 * M + 1), Polynomial.C (c ((n : ℤ) - M)) * Polynomial.X ^ n
  have hP_eval : ∀ q : ℚ, q ≠ 0 → Polynomial.eval q P = 0 := by
    intro q hq
    have hsum : ∑ k ∈ Finset.Icc (-(M : ℤ)) M, c k * q ^ k = 0 := h (Units.mk0 q hq)
    have hmul : (∑ k ∈ Finset.Icc (-(M : ℤ)) M, c k * q ^ k) * q ^ M = 0 := by
      rw [hsum, zero_mul]
    rw [Finset.sum_mul] at hmul
    have hreidx : Polynomial.eval q P =
        ∑ k ∈ Finset.Icc (-(M : ℤ)) M, c k * q ^ k * q ^ M := by
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_bij (fun n _ => (n : ℤ) - M) ?_ ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_range] at hn
        rw [Finset.mem_Icc]
        omega
      · intro n₁ _ n₂ _ heq
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        refine ⟨(k + M).toNat, ?_, ?_⟩
        · rw [Finset.mem_range]
          omega
        · omega
      · intro n hn
        rw [Finset.mem_range] at hn
        rw [mul_assoc]
        congr 1
        rw [← zpow_natCast q M, ← zpow_add₀ hq, sub_add_cancel, zpow_natCast]
    rw [hreidx, hmul]
  have hP_zero : P = 0 := by
    by_contra hne
    obtain ⟨q, hq_not⟩ := Infinite.exists_notMem_finset (insert (0 : ℚ) P.roots.toFinset)
    have hq0 : q ≠ 0 := fun h0 => hq_not (by simp [h0])
    have hq_root : q ∈ P.roots := (Polynomial.mem_roots hne).2 (hP_eval q hq0)
    exact hq_not (Finset.mem_insert_of_mem (Multiset.mem_toFinset.2 hq_root))
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hn : (k + M).toNat ∈ Finset.range (2 * M + 1) := by
    rw [Finset.mem_range]
    omega
  have hcoeff : P.coeff (k + M).toNat = 0 := by rw [hP_zero]; simp
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
  rw [Finset.sum_eq_single (k + M).toNat] at hcoeff
  · simp only [↓reduceIte, mul_one] at hcoeff
    have hk' : (((k + M).toNat : ℤ) - M) = k := by omega
    rwa [hk'] at hcoeff
  · intro b _ hne'
    simp [hne'.symm]
  · intro hnot
    exact absurd hn hnot

/-- The 2-adic valuation on `G_m(ℚ)` lifts to `G_m(ℚ)^ab ⊗_ℤ ℚ`, showing `abRatMap (gmUnit 2) ≠ 0`. -/
lemma abRatMap_gmUnit_two_ne_zero :
    abRatMap (gmUnit (Units.mk0 (2 : ℚ) (by norm_num))) ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let v2Hom : Gm.points ℚ →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd (padicValRat 2 (g.1.1 0 0))
      map_one' := by
        change Multiplicative.ofAdd (padicValRat 2 (1 : ℚ)) = Multiplicative.ofAdd (0 : ℤ)
        simp
      map_mul' := fun g h => by
        have hg : g.1.1 0 0 ≠ 0 := by
          have hd : g.1.1.det ≠ 0 := (Matrix.GeneralLinearGroup.det g.1).ne_zero
          simpa [Matrix.det_fin_one] using hd
        have hh : h.1.1 0 0 ≠ 0 := by
          have hd : h.1.1.det ≠ 0 := (Matrix.GeneralLinearGroup.det h.1).ne_zero
          simpa [Matrix.det_fin_one] using hd
        have hmul : (g * h).1.1 0 0 = g.1.1 0 0 * h.1.1 0 0 := by
          simp [Matrix.mul_apply]
        change Multiplicative.ofAdd (padicValRat 2 ((g * h).1.1 0 0)) =
          Multiplicative.ofAdd (padicValRat 2 (g.1.1 0 0) + padicValRat 2 (h.1.1 0 0))
        rw [hmul, padicValRat.mul hg hh] }
  let abToInt : Abelianization (Gm.points ℚ) →* Multiplicative ℤ := Abelianization.lift v2Hom
  let L : Additive (Abelianization (Gm.points ℚ)) →ₗ[ℤ] ℚ :=
    { toFun := fun x => ((Multiplicative.toAdd (abToInt (Additive.toMul x)) : ℤ) : ℚ)
      map_add' := fun x y => by
        change ((Multiplicative.toAdd (abToInt (Additive.toMul x * Additive.toMul y)) : ℤ) : ℚ) = _
        rw [map_mul]
        simp [Int.cast_add]
      map_smul' := fun n x => by
        change ((Multiplicative.toAdd (abToInt (Additive.toMul x ^ n)) : ℤ) : ℚ) =
          n • ((Multiplicative.toAdd (abToInt (Additive.toMul x)) : ℤ) : ℚ)
        rw [map_zpow]
        simp [zsmul_eq_mul] }
  let B : Additive (Abelianization (Gm.points ℚ)) →ₗ[ℤ] ℚ →ₗ[ℤ] ℚ :=
    { toFun := fun x =>
        { toFun := fun q => L x * q
          map_add' := fun q₁ q₂ => mul_add _ _ _
          map_smul' := fun n q => by
            simp only [zsmul_eq_mul, RingHom.id_apply]
            ring }
      map_add' := fun x y => by
        ext q
        simp [map_add, add_mul]
      map_smul' := fun n x => by
        ext q
        change L (n • x) * q = (n • (L x * q))
        rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
        ring }
  intro hzero
  have hval := congrArg (TensorProduct.lift B) hzero
  rw [map_zero] at hval
  have heval : TensorProduct.lift B (abRatMap (gmUnit (Units.mk0 (2 : ℚ) (by norm_num)))) =
      (padicValRat 2 (2 : ℚ) : ℚ) := by
    change L (Additive.ofMul (Abelianization.of (gmUnit (Units.mk0 (2 : ℚ) (by norm_num))))) * 1 = _
    rw [mul_one]
    change ((Multiplicative.toAdd (abToInt (Abelianization.of (gmUnit (Units.mk0 (2 : ℚ) (by norm_num))))) : ℤ) : ℚ) = _
    have hlift : abToInt (Abelianization.of (gmUnit (Units.mk0 (2 : ℚ) (by norm_num)))) =
        v2Hom (gmUnit (Units.mk0 (2 : ℚ) (by norm_num))) := by
      have hsymm := Abelianization.lift.symm_apply_apply v2Hom
      exact congrArg (fun φ : Gm.points ℚ →* Multiplicative ℤ =>
        φ (gmUnit (Units.mk0 (2 : ℚ) (by norm_num)))) hsymm
    rw [hlift]
    rfl
  rw [heval] at hval
  have hp2 : padicValRat 2 (2 : ℚ) = 1 := by
    have := padicValRat.self (p := 2) (by norm_num : 1 < 2)
    simpa using this
  rw [hp2] at hval
  norm_num at hval

lemma add_hom_pow {G A : Type*} [Group G] [AddCommGroup A]
    (e : G → A) (hmul : ∀ x y, e (x * y) = e x + e y) :
    ∀ (x : G) (n : ℕ), e (x ^ n) = n • e x := by
  have hone : e 1 = 0 := by
    have h := hmul 1 1
    rw [one_mul] at h
    have h2 : e 1 + e 1 - e 1 = e 1 - e 1 := congrArg (fun a => a - e 1) h.symm
    simpa using h2
  intro x n
  induction n with
  | zero => simp [hone]
  | succ n ih =>
    rw [pow_succ, hmul, ih, succ_nsmul]

lemma disproof_main : ¬ (type_of% @OMA.S_mo_435761.main) := by
  intro hall
  rcases hall Gm with ⟨H, f, e, he_mul, he_comp⟩
  let N : ℕ := H.dim
  let M : ℕ := Finset.univ.sup (fun ij : Fin N × Fin N => laurentBound (f.poly ij.1 ij.2))
  let A : ℤ → Matrix (Fin N) (Fin N) ℚ :=
    fun k => Matrix.of (fun i j => laurentCoeff (f.poly i j) k)
  let F : ℚˣ → Matrix (Fin N) (Fin N) ℚ :=
    fun t => (f.toFun ℚ (gmUnit t)).1.1
  have hF_laurent : ∀ t : ℚˣ,
      F t = ∑ k ∈ Finset.Icc (-(M : ℤ)) M, (t : ℚ) ^ k • A k := by
    intro t
    ext i j
    have hMij : laurentBound (f.poly i j) ≤ M :=
      Finset.le_sup (f := fun ij : Fin N × Fin N => laurentBound (f.poly ij.1 ij.2))
        (Finset.mem_univ (i, j))
    have hent := f.map_entry ℚ (gmUnit t) i j
    rw [aeval_gmUnit_eq_laurent (f.poly i j) hMij t] at hent
    change (f.toFun ℚ (gmUnit t)).1.1 i j = _
    rw [hent, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp [A, mul_comm]
  have hF_mul : ∀ s t : ℚˣ, F (s * t) = F s * F t := by
    intro s t
    simp only [F, gmUnit_mul, map_mul]
    rfl
  have hF_one : F 1 = 1 := by
    simp only [F, gmUnit_one, map_one]
    rfl
  -- Orthogonality of Laurent coefficients: A j * A k = δ_{jk} A k
  have hA_orth : ∀ j ∈ Finset.Icc (-(M : ℤ)) M, ∀ k ∈ Finset.Icc (-(M : ℤ)) M,
      A j * A k = if j = k then A k else 0 := by
    intro j hj k hk
    ext r c
    have hcoeff_t : ∀ s : ℚˣ,
        (∑ j' ∈ Finset.Icc (-(M : ℤ)) M, (s : ℚ) ^ j' * (A j' * A k) r c) -
          (s : ℚ) ^ k * A k r c = 0 := by
      intro s
      have hvanish : ∀ t : ℚˣ,
          ∑ k' ∈ Finset.Icc (-(M : ℤ)) M,
            ((∑ j' ∈ Finset.Icc (-(M : ℤ)) M, (s : ℚ) ^ j' * (A j' * A k') r c) -
              (s : ℚ) ^ k' * A k' r c) * (t : ℚ) ^ k' = 0 := by
        intro t
        have heq := congrFun (congrFun (hF_mul s t) r) c
        rw [hF_laurent (s * t), hF_laurent s, hF_laurent t] at heq
        have hLHS : (∑ k' ∈ Finset.Icc (-(M : ℤ)) M,
            ((s * t : ℚˣ) : ℚ) ^ k' • A k') r c =
            ∑ k' ∈ Finset.Icc (-(M : ℤ)) M, ((s : ℚ) ^ k' * A k' r c) * (t : ℚ) ^ k' := by
          rw [Matrix.sum_apply]
          apply Finset.sum_congr rfl
          intro k' _
          simp only [Matrix.smul_apply, smul_eq_mul, Units.val_mul, mul_zpow]
          ring
        have hRHS : ((∑ j' ∈ Finset.Icc (-(M : ℤ)) M, (s : ℚ) ^ j' • A j') *
            (∑ k' ∈ Finset.Icc (-(M : ℤ)) M, (t : ℚ) ^ k' • A k')) r c =
            ∑ k' ∈ Finset.Icc (-(M : ℤ)) M,
              (∑ j' ∈ Finset.Icc (-(M : ℤ)) M, (s : ℚ) ^ j' * (A j' * A k') r c) * (t : ℚ) ^ k' := by
          have hprod : (∑ j' ∈ Finset.Icc (-(M : ℤ)) M, (s : ℚ) ^ j' • A j') *
              (∑ k' ∈ Finset.Icc (-(M : ℤ)) M, (t : ℚ) ^ k' • A k') =
              ∑ j' ∈ Finset.Icc (-(M : ℤ)) M, ∑ k' ∈ Finset.Icc (-(M : ℤ)) M,
                ((s : ℚ) ^ j' • A j') * ((t : ℚ) ^ k' • A k') := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j' _
            rw [Finset.mul_sum]
          rw [hprod, Finset.sum_comm]
          rw [Matrix.sum_apply]
          apply Finset.sum_congr rfl
          intro k' _
          rw [Matrix.sum_apply, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j' _
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
          ring
        rw [hLHS, hRHS] at heq
        have hsub : ∀ a b : ℚ, a = b → b - a = 0 := fun a b h => by linarith
        have := hsub _ _ heq
        rw [← Finset.sum_sub_distrib] at this
        convert this using 2 with k' _
        ring
      exact laurent_sum_eq_zero hvanish k hk
    have hvanish_s : ∀ s : ℚˣ,
        ∑ j' ∈ Finset.Icc (-(M : ℤ)) M,
          ((A j' * A k) r c - (if j' = k then A k r c else 0)) * (s : ℚ) ^ j' = 0 := by
      intro s
      have hs := hcoeff_t s
      have hite : ∑ j' ∈ Finset.Icc (-(M : ℤ)) M,
          (if j' = k then A k r c else 0) * (s : ℚ) ^ j' = (s : ℚ) ^ k * A k r c := by
        rw [Finset.sum_eq_single k]
        · simp [mul_comm]
        · intro b _ hne; simp [hne]
        · intro hnot; exact absurd hk hnot
      rw [← hite] at hs
      rw [← Finset.sum_sub_distrib] at hs
      convert hs using 2 with j' _
      ring
    have hres := laurent_sum_eq_zero hvanish_s j hj
    have heq' : (A j * A k) r c = if j = k then A k r c else 0 := sub_eq_zero.mp hres
    split_ifs with hjk
    · simpa [hjk] using heq'
    · simpa [hjk] using heq'
  -- Show F(2) ≠ 1
  let twoU : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  have hF2_ne_one : F twoU ≠ 1 := by
    intro hF2
    have hf2_one : f.toFun ℚ (gmUnit twoU) = 1 := by
      apply Subtype.ext
      apply Units.ext
      exact hF2
    have he0 : e 1 = 0 := by
      have h := he_mul 1 1
      rw [one_mul] at h
      have h2 : e 1 + e 1 - e 1 = e 1 - e 1 := congrArg (fun a => a - e 1) h.symm
      simpa using h2
    have hab : abRatMap (gmUnit twoU) = 0 := by
      rw [← he_comp (gmUnit twoU), hf2_one, he0]
    exact abRatMap_gmUnit_two_ne_zero hab
  -- Therefore some k ≠ 0 in [-M, M] has A k ≠ 0
  have hex_k : ∃ k ∈ Finset.Icc (-(M : ℤ)) M, k ≠ 0 ∧ A k ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) M := by
      rw [Finset.mem_Icc]; omega
    have hA0 : A 0 = 1 := by
      have h1 := hF_one
      rw [hF_laurent 1] at h1
      rw [Finset.sum_eq_single (0 : ℤ)] at h1
      · simpa using h1
      · intro k hk hne
        simp [hnone k hk hne]
      · intro hnot; exact absurd h0mem hnot
    have hF2 : F twoU = 1 := by
      rw [hF_laurent twoU, Finset.sum_eq_single (0 : ℤ)]
      · simpa using hA0
      · intro k hk hne
        simp [hnone k hk hne]
      · intro hnot; exact absurd h0mem hnot
    exact hF2_ne_one hF2
  rcases hex_k with ⟨k, hk_mem, hk_ne, hAk_ne⟩
  -- Extract a nonzero column vector w of A k, which is an eigenvector of F(2) with eigenvalue 2^k
  have hex_entry : ∃ i j : Fin N, A k i j ≠ 0 := by
    by_contra hall0
    push Not at hall0
    apply hAk_ne
    ext i j
    exact hall0 i j
  rcases hex_entry with ⟨i₀, j₀, hAk_ij⟩
  let w : Fin N → ℚ := fun r => A k r j₀
  have hw_ne : w ≠ 0 := fun hw0 => hAk_ij (congrFun hw0 i₀)
  have hF2_Ak : F twoU * A k = (2 : ℚ) ^ k • A k := by
    rw [hF_laurent twoU, Finset.sum_mul]
    rw [Finset.sum_eq_single k]
    · rw [Matrix.smul_mul, hA_orth k hk_mem k hk_mem, if_pos rfl]
      rfl
    · intro j hj hne
      rw [Matrix.smul_mul, hA_orth j hj k hk_mem, if_neg hne, smul_zero]
    · intro hnot; exact absurd hk_mem hnot
  have hw_eig : F twoU *ᵥ w = (2 : ℚ) ^ k • w := by
    have hw_col : w = A k *ᵥ Pi.single j₀ (1 : ℚ) := by
      ext r
      simp [w, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hw_col, Matrix.mulVec_mulVec, hF2_Ak, Matrix.smul_mulVec]
  -- Choose a prime ℓ > max N |k|
  obtain ⟨ℓ, hℓ_ge, hℓ_prime⟩ := Nat.exists_infinite_primes (max N k.natAbs + 1)
  have hN_lt_ℓ : N < ℓ := by omega
  have hk_lt_ℓ : k.natAbs < ℓ := by omega
  have hℓ_ne_zero : ℓ ≠ 0 := hℓ_prime.ne_zero
  -- In G_m(ℚ)^ab ⊗_ℤ ℚ, abRatMap(gmUnit 2) is ℓ-divisible; pull back via e to get h^ℓ = f(gmUnit 2)
  let x_ab : Additive (Abelianization (Gm.points ℚ)) :=
    Additive.ofMul (Abelianization.of (gmUnit twoU))
  let y_div : TensorProduct ℤ (Additive (Abelianization (Gm.points ℚ))) ℚ :=
    TensorProduct.tmul ℤ x_ab ((ℓ : ℚ)⁻¹)
  have hy_smul : ℓ • y_div = abRatMap (gmUnit twoU) := by
    have hℓq : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ_ne_zero
    calc
      ℓ • y_div = (ℓ : ℤ) • TensorProduct.tmul ℤ x_ab ((ℓ : ℚ)⁻¹) := by
        rw [natCast_zsmul]
      _ = TensorProduct.tmul ℤ x_ab ((ℓ : ℤ) • (ℓ : ℚ)⁻¹) := by
        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul]
      _ = TensorProduct.tmul ℤ x_ab (1 : ℚ) := by
        congr 1
        rw [zsmul_eq_mul, Int.cast_natCast, mul_inv_cancel₀ hℓq]
      _ = abRatMap (gmUnit twoU) := rfl
  let h : H.points ℚ := e.symm y_div
  have hh_pow : h ^ ℓ = f.toFun ℚ (gmUnit twoU) := by
    apply e.injective
    rw [add_hom_pow e he_mul h ℓ, Equiv.apply_symm_apply, hy_smul, he_comp]
  let B : Matrix (Fin N) (Fin N) ℚ := h.1.1
  have hB_pow : B ^ ℓ = F twoU := by
    have h1 := congrArg (fun g : H.points ℚ => g.1.1) hh_pow
    have hpow_coe : ∀ n : ℕ, (h ^ n).1.1 = B ^ n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ, pow_succ]
        change (h ^ n).1.1 * h.1.1 = B ^ n * B
        rw [ih]
    rw [hpow_coe ℓ] at h1
    exact h1
  -- Restrict T_B := toLin' B to the nonzero eigenspace E = ker(T_F - 2^k · id)
  let TB : Module.End ℚ (Fin N → ℚ) := Matrix.toLin' B
  let TF : Module.End ℚ (Fin N → ℚ) := Matrix.toLin' (F twoU)
  have hTB_pow : TB ^ ℓ = TF := by
    have hlin : ∀ n : ℕ, Matrix.toLin' (B ^ n) = (Matrix.toLin' B) ^ n := by
      intro n
      induction n with
      | zero => rw [pow_zero, pow_zero, Matrix.toLin'_one]; rfl
      | succ n ih => rw [pow_succ, pow_succ, Matrix.toLin'_mul, ih]; rfl
    rw [← hlin ℓ, hB_pow]
  let E : Submodule ℚ (Fin N → ℚ) :=
    LinearMap.ker (TF - ((2 : ℚ) ^ k) • LinearMap.id)
  have hw_mem : w ∈ E := by
    simp only [E, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, TF, Matrix.toLin'_apply]
    rw [hw_eig, sub_self]
  have hE_inv : ∀ v ∈ E, TB v ∈ E := by
    intro v hv
    simp only [E, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply] at hv ⊢
    have hTFv : TF v = (2 : ℚ) ^ k • v := sub_eq_zero.mp hv
    have hcomm : TF (TB v) = TB (TF v) := by
      rw [← hTB_pow]
      change (TB ^ ℓ * TB) v = (TB * TB ^ ℓ) v
      rw [← pow_succ, ← pow_succ']
    rw [hcomm, hTFv, map_smul, sub_self]
  let R : Module.End ℚ E := TB.restrict hE_inv
  have hR_pow : R ^ ℓ = ((2 : ℚ) ^ k) • (LinearMap.id : Module.End ℚ E) := by
    apply LinearMap.ext
    rintro ⟨v, hv⟩
    apply Subtype.ext
    have hpow_val : ∀ n : ℕ, ((R ^ n) ⟨v, hv⟩ : Fin N → ℚ) = (TB ^ n) v := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ']
        change TB ((R ^ n) ⟨v, hv⟩ : Fin N → ℚ) = TB ((TB ^ n) v)
        rw [ih]
    change ((R ^ ℓ) ⟨v, hv⟩ : Fin N → ℚ) = ((2 : ℚ) ^ k) • v
    rw [hpow_val ℓ, hTB_pow]
    simp only [E, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply] at hv
    exact sub_eq_zero.mp hv
  -- Take determinant of R^ℓ = 2^k · id_E
  let d : ℕ := Module.finrank ℚ E
  have hd_pos : 0 < d :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨w, hw_mem⟩, fun h0 => hw_ne (congrArg Subtype.val h0)⟩
  have hd_le_N : d ≤ N := by
    have hle := Submodule.finrank_le E
    simpa [Module.finrank_pi] using hle
  have hdet_eq : (LinearMap.det R) ^ ℓ = (2 : ℚ) ^ (k * (d : ℤ)) := by
    have h1 := congrArg LinearMap.det hR_pow
    rw [map_pow, LinearMap.det_smul, LinearMap.det_id, mul_one] at h1
    rw [h1, ← zpow_natCast ((2 : ℚ) ^ k) d, ← _root_.zpow_mul]
  -- Apply 2-adic valuation: ℓ * v_2(det R) = k * d, contradicting prime ℓ > max(N, |k|)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdet_ne : LinearMap.det R ≠ 0 := by
    intro h0
    rw [h0, zero_pow hℓ_ne_zero] at hdet_eq
    have h2ne : (2 : ℚ) ^ (k * (d : ℤ)) ≠ 0 := zpow_ne_zero _ (by norm_num)
    exact h2ne hdet_eq.symm
  have hval_pow : ∀ (q : ℚ) (hq : q ≠ 0) (n : ℕ),
      padicValRat 2 (q ^ n) = (n : ℤ) * padicValRat 2 q := by
    intro q hq n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, padicValRat.mul (pow_ne_zero n hq) hq, ih]
      push_cast
      ring
  have hval_zpow : ∀ (q : ℚ) (hq : q ≠ 0) (z : ℤ),
      padicValRat 2 (q ^ z) = z * padicValRat 2 q := by
    intro q hq z
    cases z with
    | ofNat n => simp [hval_pow q hq n]
    | negSucc n =>
      rw [zpow_negSucc, padicValRat.inv, hval_pow q hq (n + 1), Int.negSucc_eq]
      push_cast
      ring
  have hval := congrArg (padicValRat 2) hdet_eq
  rw [hval_pow (LinearMap.det R) hdet_ne ℓ, hval_zpow (2 : ℚ) (by norm_num) (k * (d : ℤ))] at hval
  have hp2 : padicValRat 2 (2 : ℚ) = 1 := by
    have := padicValRat.self (p := 2) (by norm_num : 1 < 2)
    simpa using this
  rw [hp2, mul_one] at hval
  have hdivZ : (ℓ : ℤ) ∣ k * (d : ℤ) := ⟨padicValRat 2 (LinearMap.det R), hval.symm⟩
  have hdivN : ℓ ∣ k.natAbs * d := by
    have hnat := Int.natAbs_dvd_natAbs.mpr hdivZ
    simpa [Int.natAbs_mul] using hnat
  rcases hℓ_prime.dvd_mul.mp hdivN with hdk | hdd
  · have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hk_ne) hdk
    omega
  · have hle := Nat.le_of_dvd hd_pos hdd
    omega

end Mo435761Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435761.main) :=
  Mo435761Proof.disproof_main
