import OMAReductions.R_arxiv_2603_18802_R1

-- Reduction arxiv-2603.18802.R1.H3.R1 of step arxiv-2603.18802.R1.H3
-- Credit: @Genovia35
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e936894f04645cb6ba1bbc4488e87550aa92df5a/proofs/arxiv-2603.18802.R1.H1.lean (via LTS Wiki)

namespace OMA.R_arxiv_2603_18802_R1_H3_R1

open OMA.S_arxiv_2603_18802 Polynomial NumberField Module
open scoped NumberField

def H1 : Prop := ∀ m : ℤ, ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
  (p : ℤ) ∣ discr (L m) → (q : ℤ) ∣ discr (L m) →
  1 < classNumber (L m)

def H2 : Prop := ∀ m : ℤ, 10000000 < m →
  ∀ p k d : ℕ, p.Prime → 0 < k →
  d ∈ ({1, 3, 27} : Finset ℕ) →
  discr (L m) = ((p ^ k : ℕ) : ℤ) ^ 2 →
  m ^ 2 + 3 * m + 9 = (d : ℤ) * ((p ^ k : ℕ) : ℤ) →
  1 < classNumber (L m)

def H3 : Prop := ∀ m : ℤ, 10000000 < m →
  ∀ p k d : ℕ, p.Prime → 0 < k →
  d ∉ ({0, 1, 3, 27} : Finset ℕ) →
  discr (L m) = ((p ^ k : ℕ) : ℤ) ^ 2 →
  m ^ 2 + 3 * m + 9 = (d : ℤ) * ((p ^ k : ℕ) : ℤ) →
  1 < classNumber (L m)

section Helpers

private theorem irr (m : ℤ) : Irreducible (shanksPoly m) := by
  let pZ : ℤ[X] := (⟨1, -m, -(m + 3), -1⟩ : Cubic ℤ).toPoly
  have hm : pZ.Monic := Cubic.monic_of_a_eq_one' ..
  have heq : shanksPoly m = pZ.map (algebraMap ℤ ℚ) := by
    simp [pZ, Cubic.toPoly, shanksPoly, sub_eq_add_neg, map_ofNat]
    ring
  rw [heq]
  apply (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
  apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ hm
  let p2 : (ZMod 2)[X] :=
    (⟨1, -((Int.castRingHom (ZMod 2)) m), -((Int.castRingHom (ZMod 2)) m + 3), -1⟩ :
      Cubic (ZMod 2)).toPoly
  have hmap2 : pZ.map (Int.castRingHom (ZMod 2)) = p2 := by
    simp only [pZ, p2, Cubic.toPoly, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_neg, Polynomial.map_one, Polynomial.map_ofNat,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      map_add, map_neg, map_one, map_ofNat]
  rw [hmap2]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [show p2.natDegree = 3 from Cubic.natDegree_of_a_ne_zero' one_ne_zero]
    decide
  · dsimp only [p2]
    generalize (Int.castRingHom (ZMod 2)) m = t
    intro x
    simp only [Polynomial.IsRoot, Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    revert x t
    decide

private theorem mapped (parameter : ℤ) (field : Type*) [Field field] [Algebra ℚ field] :
    (shanksPoly parameter).map (algebraMap ℚ field) =
      X ^ 3 - C (parameter : field) * X ^ 2 - C ((parameter : field) + 3) * X - 1 := by
  simp [shanksPoly]

private theorem has_root (parameter : ℤ) : ∃ root : L parameter,
    root ^ 3 - (parameter : L parameter) * root ^ 2 - ((parameter : L parameter) + 3) * root - 1 = 0 := by
  have degreeThree : (shanksPoly parameter).natDegree = 3 := by
    have form : shanksPoly parameter = (⟨1, -(parameter : ℚ), -((parameter : ℚ) + 3), -1⟩ : Cubic ℚ).toPoly := by
      simp [Cubic.toPoly, shanksPoly, sub_eq_add_neg]; ring
    rw [form]
    exact Cubic.natDegree_of_a_ne_zero' (one_ne_zero : (1 : ℚ) ≠ 0)
  have nonconstant : ((shanksPoly parameter).map (algebraMap ℚ (L parameter))).natDegree ≠ 0 := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ (L parameter)).injective, degreeThree]
    decide
  obtain ⟨root, found⟩ := (SplittingField.splits (shanksPoly parameter)).exists_eval_eq_zero
    (degree_ne_of_natDegree_ne nonconstant)
  rw [mapped] at found
  exact ⟨root, by simpa only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] using found⟩

private theorem splits_from_root {field : Type*} [Field field] [Algebra ℚ field]
    (parameter : ℤ) (root : field)
    (relation : root ^ 3 - (parameter : field) * root ^ 2 - ((parameter : field) + 3) * root - 1 = 0) :
    ((shanksPoly parameter).map (algebraMap ℚ field)).Splits := by
  let next := -root ^ 2 + (parameter : field) * root + (parameter : field) + 2
  let last := root ^ 2 - ((parameter : field) + 1) * root - 2
  have trace : root + next + last = (parameter : field) := by dsimp [next, last]; ring
  have pairs : root * next + root * last + next * last = -((parameter : field) + 3) := by
    dsimp [next, last]; linear_combination ((parameter : field) + 1 - root) * relation
  have prod : root * next * last = 1 := by
    dsimp [next, last]; linear_combination (root * ((parameter : field) + 1 - root) + 1) * relation
  have factors : (shanksPoly parameter).map (algebraMap ℚ field) =
      (X - C root) * (X - C next) * (X - C last) := by
    calc
      _ = X ^ 3 - C (root + next + last) * X ^ 2 +
          C (root * next + root * last + next * last) * X - C (root * next * last) := by
            rw [trace, pairs, prod, mapped]; simp [sub_eq_add_neg]; ring
      _ = _ := by simp only [map_add, map_mul]; ring
  rw [factors]
  exact ((Splits.X_sub_C root).mul (Splits.X_sub_C next)).mul (Splits.X_sub_C last)

private theorem power_model (m : ℤ) : ∃ (x : L m) (b : Basis (Fin 3) ℚ (L m)),
    (∀ i : Fin 3, b i = x ^ (i : ℕ)) ∧
    x ^ 3 - (m : L m) * x ^ 2 - ((m : L m) + 3) * x - 1 = 0 := by
  let f := shanksPoly m
  have hi : Fact (Irreducible f) := ⟨irr m⟩
  have hd : f.natDegree = 3 := by
    have form : shanksPoly m = (⟨1, -(m : ℚ), -((m : ℚ) + 3), -1⟩ : Cubic ℚ).toPoly := by
      simp [Cubic.toPoly, shanksPoly, sub_eq_add_neg]; ring
    dsimp [f]
    rw [form]
    exact Cubic.natDegree_of_a_ne_zero' (one_ne_zero : (1 : ℚ) ≠ 0)
  obtain ⟨x, hx⟩ := has_root m
  have hx' : aeval x f = 0 := by simpa [f, shanksPoly] using hx
  let φ := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ (L m)) x (by simpa [aeval_def] using hx')
  let r := AdjoinRoot.root f
  have hr : aeval r f = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  have hr' : r ^ 3 - (m : AdjoinRoot f) * r ^ 2 - ((m : AdjoinRoot f) + 3) * r - 1 = 0 := by
    change aeval r (shanksPoly m) = 0 at hr
    simp only [shanksPoly, map_sub, map_mul, map_pow, aeval_X, map_one, map_add, map_intCast, map_ofNat] at hr
    exact hr
  let ψ := SplittingField.lift f (splits_from_root m r hr')
  have surj : Function.Surjective φ := by
    intro y
    obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective (f := (φ.comp ψ).toLinearMap)
      (φ.comp ψ).injective y
    exact ⟨ψ z, hz⟩
  let e := AlgEquiv.ofBijective φ ⟨φ.injective, surj⟩
  let pb := AdjoinRoot.powerBasis (irr m).ne_zero
  refine ⟨x, (pb.basis.map e.toLinearEquiv).reindex (finCongr hd), ?_, hx⟩
  intro i
  simp only [Basis.reindex_apply, Basis.map_apply, PowerBasis.basis_eq_pow, pb,
    AdjoinRoot.powerBasis_gen, AlgEquiv.toLinearEquiv_apply, map_pow]
  change φ (AdjoinRoot.root f) ^ (i : ℕ) = x ^ (i : ℕ)
  rw [show φ (AdjoinRoot.root f) = x from AdjoinRoot.liftAlgHom_root ..]

private theorem conductor_index (m : ℤ) :
    ∃ f d : ℕ, 1 < f ∧ 0 < d ∧ discr (L m) = (f : ℤ) ^ 2 ∧ m ^ 2 + 3 * m + 9 = (d : ℤ) * (f : ℤ) := by
  classical
  obtain ⟨x, b, hb, hx⟩ := power_model m
  have hrank : finrank ℚ (L m) = 3 := by simpa using finrank_eq_card_basis b
  let A : Matrix (Fin 3) (Fin 3) ℚ := ![![0, 0, 1], ![1, 0, (m : ℚ) + 3], ![0, 1, (m : ℚ)]]
  have hb0 : b 0 = 1 := by simpa using hb 0
  have hb1 : b 1 = x := by simpa using hb 1
  have hb2 : b 2 = x ^ 2 := by simpa using hb 2
  have hmat : Algebra.leftMulMatrix b x = A := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    fin_cases j
    · change b.repr (x * b 0) i = A i 0
      rw [hb0, mul_one, ← hb1, Basis.repr_self]
      fin_cases i <;> simp [A]
    · change b.repr (x * b 1) i = A i 1
      rw [hb1, ← sq, ← hb2, Basis.repr_self]
      fin_cases i <;> simp [A]
    · change b.repr (x * b 2) i = A i 2
      have h2 : x * b 2 = (1 : ℚ) • b 0 + ((m : ℚ) + 3) • b 1 + (m : ℚ) • b 2 := by
        rw [hb0, hb1, hb2]
        simp only [Algebra.smul_def, map_one, map_add, map_intCast, map_ofNat]
        linear_combination hx
      rw [h2, map_add, map_add, map_smul, map_smul, map_smul,
        Basis.repr_self, Basis.repr_self, Basis.repr_self]
      fin_cases i <;> simp [A]
  have hx_int : IsIntegral ℤ x := by
    refine ⟨(⟨1, -m, -(m + 3), -1⟩ : Cubic ℤ).toPoly, Cubic.monic_of_a_eq_one' .., ?_⟩
    change aeval x ((⟨1, -m, -(m + 3), -1⟩ : Cubic ℤ).toPoly) = 0
    simp only [Cubic.toPoly, map_add, map_mul, map_pow, aeval_X, map_intCast, map_neg, map_one,
      eq_intCast, one_mul]
    linear_combination hx
  let w : Fin 3 → 𝓞 (L m) := fun i => ⟨b i, hb i ▸ hx_int.pow (i : ℕ)⟩
  have hdiscrQ : (Algebra.discr ℤ w : ℚ) = ((m : ℚ) ^ 2 + 3 * (m : ℚ) + 9) ^ 2 := by
    let trQ := Algebra.trace ℚ (L m)
    have hs0 : trQ 1 = 3 := by
      dsimp [trQ]
      rw [Algebra.trace_eq_matrix_trace b, map_one]
      simp [Matrix.trace]
    have hs1 : trQ x = (m : ℚ) := by
      dsimp [trQ]
      rw [Algebra.trace_eq_matrix_trace b, hmat]
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
      simp [A]
    have hs2 : trQ (x ^ 2) = (m : ℚ) ^ 2 + 2 * (m : ℚ) + 6 := by
      dsimp [trQ]
      rw [Algebra.trace_eq_matrix_trace b, map_pow, hmat, sq]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
      simp [A]
      ring
    have hx3 : x ^ 3 = (m : ℚ) • x ^ 2 + ((m : ℚ) + 3) • x + (1 : ℚ) • (1 : L m) := by
      simp only [Algebra.smul_def, map_one, map_add, map_intCast, map_ofNat]
      linear_combination hx
    have hs3 : trQ (x ^ 3) = (m : ℚ) ^ 3 + 3 * (m : ℚ) ^ 2 + 9 * (m : ℚ) + 3 := by
      rw [hx3, map_add, map_add, map_smul, map_smul, map_smul, hs2, hs1, hs0]
      simp only [smul_eq_mul]
      ring
    have hx4 : x ^ 4 = (m : ℚ) • x ^ 3 + ((m : ℚ) + 3) • x ^ 2 + (1 : ℚ) • x := by
      simp only [Algebra.smul_def, map_one, map_add, map_intCast, map_ofNat]
      linear_combination x * hx
    have hs4 : trQ (x ^ 4) =
        (m : ℚ) ^ 4 + 4 * (m : ℚ) ^ 3 + 14 * (m : ℚ) ^ 2 + 16 * (m : ℚ) + 18 := by
      rw [hx4, map_add, map_add, map_smul, map_smul, map_smul, hs3, hs2, hs1]
      simp only [smul_eq_mul]
      ring
    let T : Matrix (Fin 3) (Fin 3) ℚ :=
      ![![3, (m : ℚ), (m : ℚ) ^ 2 + 2 * (m : ℚ) + 6],
        ![(m : ℚ), (m : ℚ) ^ 2 + 2 * (m : ℚ) + 6,
          (m : ℚ) ^ 3 + 3 * (m : ℚ) ^ 2 + 9 * (m : ℚ) + 3],
        ![(m : ℚ) ^ 2 + 2 * (m : ℚ) + 6,
          (m : ℚ) ^ 3 + 3 * (m : ℚ) ^ 2 + 9 * (m : ℚ) + 3,
          (m : ℚ) ^ 4 + 4 * (m : ℚ) ^ 3 + 14 * (m : ℚ) ^ 2 + 16 * (m : ℚ) + 18]]
    rw [Algebra.discr_def]
    change algebraMap ℤ ℚ (Algebra.traceMatrix ℤ w).det = _
    rw [RingHom.map_det]
    have hM : (algebraMap ℤ ℚ).mapMatrix (Algebra.traceMatrix ℤ w) = T := by
      ext i j
      change (Algebra.trace ℤ (𝓞 (L m)) (w i * w j) : ℚ) = T i j
      rw [Algebra.coe_trace_int]
      change trQ (b i * b j) = T i j
      rw [hb i, hb j, ← pow_add]
      fin_cases i <;> fin_cases j <;> simp [T, hs0, hs1, hs2, hs3, hs4]
    rw [hM, Matrix.det_fin_three]
    simp [T]
    ring
  have hrZ : finrank ℤ (𝓞 (L m)) = 3 := (RingOfIntegers.rank (K := L m)).trans hrank
  let bZ := (Module.Free.chooseBasis ℤ (𝓞 (L m))).reindex
    (Fintype.equivFinOfCardEq ((Module.finrank_eq_card_chooseBasisIndex ..).symm.trans hrZ))
  have hwZ : Algebra.discr ℤ w = (bZ.toMatrix w).det ^ 2 * discr (L m) := by
    conv_lhs => rw [← bZ.toMatrix_map_vecMul w, Algebra.discr_of_matrix_vecMul]
    rw [NumberField.discr_eq_discr]
  let d0 : ℤ := (bZ.toMatrix w).det
  have hsqZ : (m ^ 2 + 3 * m + 9) ^ 2 = d0 ^ 2 * discr (L m) := by
    have h1 : Algebra.discr ℤ w = (m ^ 2 + 3 * m + 9) ^ 2 := by exact_mod_cast hdiscrQ
    linarith [hwZ]
  have hNpos : 0 < m ^ 2 + 3 * m + 9 := by nlinarith [sq_nonneg (2 * m + 3)]
  have hsqpos : 0 < (m ^ 2 + 3 * m + 9) ^ 2 := sq_pos_of_pos hNpos
  have hd0 : d0 ≠ 0 := by
    intro h0
    rw [h0] at hsqZ
    norm_num at hsqZ
    omega
  have hDpos : 0 < discr (L m) :=
    pos_of_mul_pos_right (hsqZ ▸ hsqpos) (sq_nonneg d0)
  have hDgt2 : 2 < discr (L m) := by
    have habs : 2 < |discr (L m)| := NumberField.abs_discr_gt_two (by omega : 1 < finrank ℚ (L m))
    rwa [abs_of_pos hDpos] at habs
  let N : ℕ := (m ^ 2 + 3 * m + 9).natAbs
  let d : ℕ := d0.natAbs
  let D : ℕ := (discr (L m)).natAbs
  have hN_eq : (N : ℤ) = m ^ 2 + 3 * m + 9 := Int.natAbs_of_nonneg hNpos.le
  have hD_eq : (D : ℤ) = discr (L m) := Int.natAbs_of_nonneg hDpos.le
  have hd_sq : (d : ℤ) ^ 2 = d0 ^ 2 := Int.natAbs_sq d0
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hd0)
  have hD_gt2 : 2 < D := by omega
  have hND : N ^ 2 = d ^ 2 * D := by
    have hZ : (N : ℤ) ^ 2 = (d : ℤ) ^ 2 * (D : ℤ) := by
      rw [hN_eq, hd_sq, hD_eq]
      exact hsqZ
    exact_mod_cast hZ
  have hdvd : d ∣ N := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨D, hND⟩
  obtain ⟨f, hfN⟩ := hdvd
  have hDf : D = f ^ 2 := by
    apply Nat.mul_left_cancel (pow_pos hd_pos 2)
    rw [← hND, hfN]
    ring
  have hf_gt1 : 1 < f := by nlinarith
  refine ⟨f, d, hf_gt1, hd_pos, ?_, ?_⟩
  · rw [← hD_eq, hDf]
    push_cast
    rfl
  · rw [← hN_eq, hfN]
    push_cast
    rfl

private theorem prime_pow_or_two_primes :
    ∀ f : ℕ, 1 < f →
      (∃ p k : ℕ, p.Prime ∧ 0 < k ∧ p ^ k = f) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ f ∧ q ∣ f) := by
  intro f
  induction f using Nat.strong_induction_on with
  | h f ih =>
    intro hf
    let p : ℕ := f.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    obtain ⟨r, hfr⟩ := Nat.minFac_dvd f
    have hp2 : 2 ≤ p := hp.two_le
    have hr_pos : 0 < r := by
      by_contra hr0
      have h0 : r = 0 := by omega
      rw [h0, mul_zero] at hfr
      omega
    by_cases hr1 : r = 1
    · left
      exact ⟨p, 1, hp, by decide, by rw [pow_one, hfr, hr1, mul_one]⟩
    · have hr_gt1 : 1 < r := by omega
      have hr_lt : r < f := by nlinarith
      have hr_dvd : r ∣ f := ⟨p, by rw [hfr, mul_comm]⟩
      rcases ih r hr_lt hr_gt1 with ⟨q, k, hq, hk, hqk⟩ | ⟨q1, q2, hq1, hq2, hne, h1, h2⟩
      · by_cases hpq : p = q
        · left
          refine ⟨q, k + 1, hq, by omega, ?_⟩
          rw [pow_succ', hqk, ← hpq, ← hfr]
        · right
          have hq_dvd_r : q ∣ r := by
            rw [← hqk]
            exact dvd_pow_self q (by omega)
          exact ⟨p, q, hp, hq, hpq, ⟨r, hfr⟩, dvd_trans hq_dvd_r hr_dvd⟩
      · right
        exact ⟨q1, q2, hq1, hq2, hne, dvd_trans h1 hr_dvd, dvd_trans h2 hr_dvd⟩

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2603_18802_R1.H3 := by
  intro hGenus hSmallIdx hLargeIdx m hm
  obtain ⟨f, d, hf_gt1, hd_pos, hDiscr, hIndex⟩ := conductor_index m
  have hgt1 : 1 < classNumber (L m) := by
    rcases prime_pow_or_two_primes f hf_gt1 with ⟨p, k, hp, hk, hpk⟩ | ⟨p, q, hp, hq, hne, hpf, hqf⟩
    · subst hpk
      by_cases hd_small : d ∈ ({1, 3, 27} : Finset ℕ)
      · exact hSmallIdx m hm p k d hp hk hd_small hDiscr hIndex
      · have hd_not : d ∉ ({0, 1, 3, 27} : Finset ℕ) := by
          intro hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hd_small
          rcases hmem with rfl | rfl | rfl | rfl <;> omega
        exact hLargeIdx m hm p k d hp hk hd_not hDiscr hIndex
    · have hpD : (p : ℤ) ∣ discr (L m) := by
        rw [hDiscr]
        exact dvd_trans (Int.natCast_dvd_natCast.mpr hpf) ⟨(f : ℤ), sq (f : ℤ)⟩
      have hqD : (q : ℤ) ∣ discr (L m) := by
        rw [hDiscr]
        exact dvd_trans (Int.natCast_dvd_natCast.mpr hqf) ⟨(f : ℤ), sq (f : ℤ)⟩
      exact hGenus m p q hp hq hne hpD hqD
  have hne1 : classNumber (L m) ≠ 1 := by omega
  have hnotPID : ¬ IsPrincipalIdealRing (𝓞 (L m)) :=
    mt classNumber_eq_one_iff.mpr hne1
  by_contra! hall
  exact hnotPID ⟨hall⟩

end OMA.R_arxiv_2603_18802_R1_H3_R1
