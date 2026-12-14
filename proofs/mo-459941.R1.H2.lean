import OMAReductions.R_mo_459941_R1

/-!
# Generic determinant exponent and maximal-minor identity for the Schur map (`mo-459941.R1.H2`)

For a partition `lam : Fin s → ℕ` with `lam i = 0` for `i ≥ r` (`0 < r`), let `n = ∑ i, lam i`,
`R = (schurMap ℚ lam r).rank`, `X = Matrix.mvPolynomialX (Fin r) (Fin r) ℤ`, and
`Y = schurMap (MvPolynomial (Fin r × Fin r) ℤ) lam r`. We prove `r ∣ n * R` and
`((Y * tensor lam X).submatrix I J).det = X.det ^ (n * R / r) * (Y.submatrix I J).det`.

The proof proceeds in four self-contained steps:
1. **Row-symmetry intertwiner**: Because `tensor lam A` commutes with both column permutations and
   row permutations of `Box lam`, there is an explicit matrix `symAction lam A` (polynomial in
   the entries of `A`) satisfying `schurMap K lam r * tensor lam A = symAction lam A * schurMap K lam r`.
2. **Induced `R × R` representation over `ℚ`**: Choosing a basis of `range (schurMap ℚ lam r).mulVecLin`
   gives matrices `B, C, L` with `L * B = 1` and `Y_ℚ = B * C`. The `R × R` matrices
   `M A = L * symAction lam A * B` satisfy `M (A * B) = M A * M B`, `M 1 = 1`,
   `M (c • 1) = c ^ n • 1`, and `((Y_ℚ * tensor lam A).submatrix I J).det = (M A).det * (Y_ℚ.submatrix I J).det`.
3. **Classification of the polynomial character `A ↦ (M A).det` via transvections**: On any
   one-parameter transvection family `t ↦ transvection i j t`, the polynomial `f` satisfies
   `f(s + t) = f(s) * f(t)` and `f(0) = 1`, hence `f = 1`. On any single-coordinate diagonal
   `t ↦ singleDiag i t`, the polynomial `g_i` satisfies `g_i(s * t) = g_i(s) * g_i(t)` and `g_i(1) = 1`,
   hence `g_i = X ^ k_i`; conjugation by swap permutation matrices gives `k_i = k_0` for all `i`.
   By `Matrix.diagonal_transvection_induction`, `(M A).det = A.det ^ k_0` for all `A : Matrix (Fin r) (Fin r) ℚ`.
   Evaluating at `2 • 1` yields `2 ^ (n * R) = 2 ^ (r * k_0)`, proving `r ∣ n * R` and `k_0 = n * R / r`.
4. **Universal polynomial identity over `ℤ`**: Both sides of the maximal-minor identity agree at
   every `ℚ`-specialization, hence as polynomials in `MvPolynomial (Fin r × Fin r) ℚ` by
   `MvPolynomial.funext`, and hence over `ℤ` by injectivity of `ℤ →+* ℚ`.
-/

namespace OMA_mo_459941_R1_H2

open OMA.S_mo_459941

noncomputable section

private lemma card_box {s : ℕ} (lam : Fin s → ℕ) :
    Fintype.card (Box lam) = ∑ i : Fin s, lam i := by
  simp [Box]

private lemma map_schur {B C : Type*} [CommRing B] [CommRing C] (f : B →+* C)
    {s : ℕ} (lam : Fin s → ℕ) (r : ℕ) :
    (schurMap B lam r).map f = schurMap C lam r := by
  classical
  ext i j
  simp only [Matrix.map_apply, schurMap, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split <;> simp

private lemma map_tensor {B C : Type*} [CommRing B] [CommRing C] (f : B →+* C)
    {s r : ℕ} (lam : Fin s → ℕ) (A : Matrix (Fin r) (Fin r) B) :
    (tensor lam A).map f = tensor lam (A.map f) := by
  classical
  ext i j
  simp [tensor, Matrix.map_apply]

private lemma tensor_mul {K : Type*} [CommRing K] {s r : ℕ} (lam : Fin s → ℕ)
    (A B : Matrix (Fin r) (Fin r) K) :
    tensor lam (A * B) = tensor lam A * tensor lam B := by
  ext v w
  simp only [tensor, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.prod_mul_distrib]

private lemma tensor_one {K : Type*} [CommRing K] {s r : ℕ} (lam : Fin s → ℕ) :
    tensor lam (1 : Matrix (Fin r) (Fin r) K) = 1 := by
  ext v w
  simp only [tensor, Matrix.one_apply]
  by_cases hvw : v = w
  · subst hvw
    simp
  · rw [if_neg hvw]
    have hex : ∃ b : Box lam, v b ≠ w b := by
      by_contra hall
      push Not at hall
      exact hvw (funext hall)
    obtain ⟨b, hb⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ b) (if_neg hb)

private lemma tensor_smul_one {K : Type*} [CommRing K] {s r : ℕ} (lam : Fin s → ℕ) (c : K) :
    tensor lam (c • (1 : Matrix (Fin r) (Fin r) K)) = c ^ (∑ i : Fin s, lam i) • 1 := by
  ext v w
  simp only [tensor, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hvw : v = w
  · subst hvw
    simp
  · rw [if_neg hvw, mul_zero]
    have hex : ∃ b : Box lam, v b ≠ w b := by
      by_contra hall
      push Not at hall
      exact hvw (funext hall)
    obtain ⟨b, hb⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])

private lemma exists_row_perm_of_rowCount_eq {s r : ℕ} {lam : Fin s → ℕ}
    {w₁ w₂ : Word lam r} (h : rowCount w₁ = rowCount w₂) :
    ∃ σ : Equiv.Perm (Box lam), (∀ b : Box lam, (σ b).1 = b.1) ∧ w₂ = w₁ ∘ σ := by
  classical
  have hrow : ∀ i : Fin s, ∃ τ : Equiv.Perm (Fin (lam i)),
      ∀ j : Fin (lam i), w₂ ⟨i, j⟩ = w₁ ⟨i, τ j⟩ := by
    intro i
    have hcard : ∀ a : Fin r,
        Fintype.card {j : Fin (lam i) // w₂ ⟨i, j⟩ = a} =
          Fintype.card {j : Fin (lam i) // w₁ ⟨i, j⟩ = a} := by
      intro a
      have ha := congrArg Fin.val (congrFun (congrFun h i) a)
      simp only [rowCount] at ha
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact ha.symm
    have heq : ∀ a : Fin r,
        Nonempty ({j : Fin (lam i) // w₂ ⟨i, j⟩ = a} ≃ {j : Fin (lam i) // w₁ ⟨i, j⟩ = a}) :=
      fun a => Fintype.card_eq.mp (hcard a)
    let e : ∀ a : Fin r,
        {j : Fin (lam i) // w₂ ⟨i, j⟩ = a} ≃ {j : Fin (lam i) // w₁ ⟨i, j⟩ = a} :=
      fun a => Classical.choice (heq a)
    let τ : Equiv.Perm (Fin (lam i)) :=
      (Equiv.sigmaFiberEquiv (fun j : Fin (lam i) => w₂ ⟨i, j⟩)).symm.trans
        ((Equiv.sigmaCongrRight e).trans
          (Equiv.sigmaFiberEquiv (fun j : Fin (lam i) => w₁ ⟨i, j⟩)))
    refine ⟨τ, fun j => ?_⟩
    have hj : (τ j) = (e (w₂ ⟨i, j⟩) ⟨j, rfl⟩).1 := rfl
    rw [hj, (e (w₂ ⟨i, j⟩) ⟨j, rfl⟩).2]
  choose τ hτ using hrow
  let σ : Equiv.Perm (Box lam) := Equiv.sigmaCongrRight τ
  refine ⟨σ, fun _ => rfl, ?_⟩
  funext ⟨i, j⟩
  exact hτ i j

private lemma sigma_eq_of_fst_eq {s : ℕ} {lam : Fin s → ℕ} (x : Box lam) (i : Fin s) (h : x.1 = i) :
    x = ⟨i, h ▸ x.2⟩ := by
  rcases x with ⟨i', j'⟩
  dsimp only at h ⊢
  subst h
  rfl

private lemma rowCount_comp_row_perm {s r : ℕ} {lam : Fin s → ℕ}
    (v : Word lam r) (σ : Equiv.Perm (Box lam)) (hσ : ∀ b : Box lam, (σ b).1 = b.1) :
    rowCount (v ∘ σ) = rowCount v := by
  classical
  funext i a
  apply Fin.ext
  change (Finset.univ.filter (fun j : Fin (lam i) => v (σ ⟨i, j⟩) = a)).card =
    (Finset.univ.filter (fun j : Fin (lam i) => v ⟨i, j⟩ = a)).card
  have hcast : ∀ j : Fin (lam i), ∃ j' : Fin (lam i), σ ⟨i, j⟩ = ⟨i, j'⟩ := by
    intro j
    have h1 : (σ ⟨i, j⟩).1 = i := hσ ⟨i, j⟩
    exact ⟨h1 ▸ (σ ⟨i, j⟩).2, sigma_eq_of_fst_eq (σ ⟨i, j⟩) i h1⟩
  choose g hg using hcast
  refine Finset.card_bij (fun j _ => g j) ?_ ?_ ?_
  · intro j hj
    have hv := (Finset.mem_filter.mp hj).2
    rw [hg j] at hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  · intro j₁ _ j₂ _ hge
    have hσeq : σ ⟨i, j₁⟩ = σ ⟨i, j₂⟩ := by rw [hg j₁, hg j₂, hge]
    have hpair := σ.injective hσeq
    exact eq_of_heq (Sigma.mk.inj_iff.mp hpair).2
  · intro k hk
    have h1 : (σ.symm ⟨i, k⟩).1 = i := by
      have := hσ (σ.symm ⟨i, k⟩)
      simpa using this.symm
    let j : Fin (lam i) := h1 ▸ (σ.symm ⟨i, k⟩).2
    have hj_eq : (⟨i, j⟩ : Box lam) = σ.symm ⟨i, k⟩ :=
      (sigma_eq_of_fst_eq (σ.symm ⟨i, k⟩) i h1).symm
    have hσj : σ ⟨i, j⟩ = ⟨i, k⟩ := by rw [hj_eq, Equiv.apply_symm_apply]
    have hgj : g j = k := by
      have hpair : (⟨i, g j⟩ : Box lam) = ⟨i, k⟩ := (hg j).symm.trans hσj
      exact eq_of_heq (Sigma.mk.inj_iff.mp hpair).2
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hgj⟩
    rw [hσj]
    exact (Finset.mem_filter.mp hk).2

private def symTerm {K : Type*} [CommRing K] {s r : ℕ} (lam : Fin s → ℕ)
    (A : Matrix (Fin r) (Fin r) K) (u : RowCount lam r) (w : Word lam r) : K := by
  classical
  exact ∑ v : Word lam r, if rowCount v = u then ∏ b : Box lam, A (v b) (w b) else 0

private lemma symTerm_eq_of_rowCount_eq {K : Type*} [CommRing K] {s r : ℕ} (lam : Fin s → ℕ)
    (A : Matrix (Fin r) (Fin r) K) (u : RowCount lam r) {w₁ w₂ : Word lam r}
    (h : rowCount w₁ = rowCount w₂) :
    symTerm lam A u w₁ = symTerm lam A u w₂ := by
  classical
  obtain ⟨σ, hσ, rfl⟩ := exists_row_perm_of_rowCount_eq h
  symm
  dsimp only [symTerm]
  let eWord : Equiv.Perm (Word lam r) :=
    { toFun := fun v => v ∘ σ
      invFun := fun v => v ∘ σ.symm
      left_inv := fun v => by funext b; simp
      right_inv := fun v => by funext b; simp }
  rw [← Equiv.sum_comp eWord]
  refine Finset.sum_congr rfl fun v _ => ?_
  change (if rowCount (v ∘ σ) = u then ∏ b : Box lam, A (v (σ b)) (w₁ (σ b)) else 0) =
    if rowCount v = u then ∏ b : Box lam, A (v b) (w₁ b) else 0
  rw [rowCount_comp_row_perm v σ hσ, Equiv.prod_comp σ (fun b => A (v b) (w₁ b))]

private def symAction {K : Type*} [CommRing K] {s r : ℕ} (lam : Fin s → ℕ)
    (A : Matrix (Fin r) (Fin r) K) : Matrix (RowCount lam r) (RowCount lam r) K :=
  fun u u' => by
    classical
    exact if h : ∃ w : Word lam r, rowCount w = u' then symTerm lam A u h.choose else 0

private lemma symAction_rowCount {K : Type*} [CommRing K] {s r : ℕ} (lam : Fin s → ℕ)
    (A : Matrix (Fin r) (Fin r) K) (u : RowCount lam r) (w : Word lam r) :
    symAction lam A u (rowCount w) = symTerm lam A u w := by
  classical
  have hex : ∃ w' : Word lam r, rowCount w' = rowCount w := ⟨w, rfl⟩
  simp only [symAction, dif_pos hex]
  exact symTerm_eq_of_rowCount_eq lam A u hex.choose_spec

private lemma map_symAction {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (f : K₁ →+* K₂)
    {s r : ℕ} (lam : Fin s → ℕ) (A : Matrix (Fin r) (Fin r) K₁) :
    (symAction lam A).map f = symAction lam (A.map f) := by
  classical
  ext u u'
  simp only [Matrix.map_apply, symAction]
  split_ifs with h
  · simp only [symTerm, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp [Matrix.map_apply]
  · simp

private lemma schurMap_mul_tensor {K : Type*} [CommRing K] {s r : ℕ} (lam : Fin s → ℕ)
    (A : Matrix (Fin r) (Fin r) K) :
    schurMap K lam r * tensor lam A = symAction lam A * schurMap K lam r := by
  classical
  ext u w
  simp only [Matrix.mul_apply, schurMap, tensor]
  have hlhs :
      (∑ v : Word lam r,
        (∑ p : Equiv.Perm (Box lam),
          if (∀ b : Box lam, (p b).2.val = b.2.val) ∧ rowCount (v ∘ p) = u
          then ((Equiv.Perm.sign p : ℤ) : K) else 0) * ∏ b : Box lam, A (v b) (w b)) =
      ∑ p : Equiv.Perm (Box lam),
        if ∀ b : Box lam, (p b).2.val = b.2.val then
          ((Equiv.Perm.sign p : ℤ) : K) * symAction lam A u (rowCount (w ∘ p))
        else 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : ∀ b : Box lam, (p b).2.val = b.2.val
    · rw [if_pos hp]
      let eWord : Equiv.Perm (Word lam r) :=
        { toFun := fun v => v ∘ p.symm
          invFun := fun v => v ∘ p
          left_inv := fun v => by funext b; simp
          right_inv := fun v => by funext b; simp }
      rw [← Equiv.sum_comp eWord, symAction_rowCount, symTerm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hcomp : (eWord v) ∘ p = v := by funext b; simp [eWord]
      simp only [hp, implies_true, true_and, hcomp]
      split_ifs
      · congr 1
        rw [← Equiv.prod_comp p (fun b => A (eWord v b) (w b))]
        refine Finset.prod_congr rfl fun b _ => ?_
        simp [eWord]
      · simp
    · rw [if_neg hp]
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [hp]
  have hrhs :
      (∑ u' : RowCount lam r,
        symAction lam A u u' *
          ∑ p : Equiv.Perm (Box lam),
            if (∀ b : Box lam, (p b).2.val = b.2.val) ∧ rowCount (w ∘ p) = u'
            then ((Equiv.Perm.sign p : ℤ) : K) else 0) =
      ∑ p : Equiv.Perm (Box lam),
        if ∀ b : Box lam, (p b).2.val = b.2.val then
          ((Equiv.Perm.sign p : ℤ) : K) * symAction lam A u (rowCount (w ∘ p))
        else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : ∀ b : Box lam, (p b).2.val = b.2.val
    · rw [if_pos hp]
      simp only [hp, implies_true, true_and, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq Finset.univ (rowCount (w ∘ p))]
      simp only [Finset.mem_univ, ite_true]
      exact mul_comm _ _
    · rw [if_neg hp]
      refine Finset.sum_eq_zero fun u' _ => ?_
      simp [hp]
  exact hlhs.trans hrhs.symm

/-! ### Univariate polynomial character lemmas over `ℚ` -/

private lemma coeff_comp_C_mul_X (g : Polynomial ℚ) (a : ℚ) (m : ℕ) :
    (g.comp (Polynomial.C a * Polynomial.X)).coeff m = a ^ m * g.coeff m := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial n c =>
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hnm : n = m
    · subst hnm
      simp only [ite_true]
      ring
    · simp [hnm]

private lemma two_pow_injective : Function.Injective (fun m : ℕ => (2 : ℚ) ^ m) := by
  have hstrict : StrictMono (fun m : ℕ => (2 : ℚ) ^ m) := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    have hpos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [pow_succ]
    linarith
  exact hstrict.injective

private lemma poly_add_mul_eq_one (f : Polynomial ℚ)
    (h0 : f.eval 0 = 1) (hadd : ∀ s t : ℚ, f.eval (s + t) = f.eval s * f.eval t) :
    ∀ t : ℚ, f.eval t = 1 := by
  have hf_ne : f ≠ 0 := by
    intro h
    rw [h, Polynomial.eval_zero] at h0
    norm_num at h0
  have hcomp_eq : f.comp (Polynomial.C 2 * Polynomial.X) = f ^ 2 := by
    refine Polynomial.funext fun t => ?_
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, sq, two_mul, hadd t t]
  have hdeg_lin : (Polynomial.C (2 : ℚ) * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul (by norm_num : (2 : ℚ) ≠ 0), Polynomial.natDegree_X]
  have hdeg : f.natDegree = 2 * f.natDegree := by
    have h1 := congrArg Polynomial.natDegree hcomp_eq
    rw [Polynomial.natDegree_comp, hdeg_lin, mul_one, Polynomial.natDegree_pow] at h1
    exact h1
  have hdeg0 : f.natDegree = 0 := by omega
  have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hc : f.coeff 0 = 1 := by
    have := h0
    rw [hfC, Polynomial.eval_C] at this
    exact this
  intro t
  rw [hfC, hc, Polynomial.eval_C]

private lemma poly_mul_mul_eq_pow (g : Polynomial ℚ)
    (h1 : g.eval 1 = 1) (hmul : ∀ s t : ℚ, g.eval (s * t) = g.eval s * g.eval t) :
    ∃ k : ℕ, ∀ t : ℚ, g.eval t = t ^ k := by
  have hg_ne : g ≠ 0 := by
    intro h
    rw [h, Polynomial.eval_zero] at h1
    norm_num at h1
  have hcomp_eq : g.comp (Polynomial.C 2 * Polynomial.X) = Polynomial.C (g.eval 2) * g := by
    refine Polynomial.funext fun t => ?_
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C, hmul 2 t]
  have hcoeff : ∀ m : ℕ, (2 : ℚ) ^ m * g.coeff m = g.eval 2 * g.coeff m := by
    intro m
    have h := congrArg (fun p : Polynomial ℚ => p.coeff m) hcomp_eq
    rw [coeff_comp_C_mul_X, Polynomial.coeff_C_mul] at h
    exact h
  let k := g.natDegree
  have hlead : g.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  have hg2 : g.eval 2 = (2 : ℚ) ^ k := (mul_right_cancel₀ hlead (hcoeff k)).symm
  have hother : ∀ m : ℕ, m ≠ k → g.coeff m = 0 := by
    intro m hmk
    by_contra hm
    have heq : (2 : ℚ) ^ m = (2 : ℚ) ^ k := by
      rw [← hg2]
      exact mul_right_cancel₀ hm (hcoeff m)
    exact hmk (two_pow_injective heq)
  have hg_eq : g = Polynomial.C (g.coeff k) * Polynomial.X ^ k := by
    ext m
    rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    by_cases hmk : m = k
    · subst hmk
      simp
    · rw [if_neg (Ne.symm hmk)]
      exact hother m hmk
  have hc : g.coeff k = 1 := by
    have := h1
    rw [hg_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one] at this
    exact this
  refine ⟨k, fun t => ?_⟩
  rw [hg_eq, hc, map_one, one_mul, Polynomial.eval_pow, Polynomial.eval_X]

/-! ### Diagonal and transvection helpers -/

private def singleDiag {r : ℕ} (i : Fin r) (t : ℚ) : Matrix (Fin r) (Fin r) ℚ :=
  Matrix.diagonal (Function.update (fun _ => (1 : ℚ)) i t)

private lemma singleDiag_affine {r : ℕ} (i : Fin r) (t : ℚ) :
    singleDiag i t =
      Matrix.diagonal (Function.update (fun _ => (1 : ℚ)) i 0) +
        t • Matrix.single i i (1 : ℚ) := by
  ext a b
  by_cases hab : a = b
  · subst hab
    by_cases hai : a = i
    · subst hai
      simp [singleDiag, Matrix.single]
    · simp [singleDiag, Matrix.single, hai, Ne.symm hai]
  · simp [singleDiag, Matrix.single, hab]
    intro h1 h2
    exact False.elim (hab (h1.symm.trans h2))

private lemma singleDiag_one {r : ℕ} (i : Fin r) :
    singleDiag i 1 = (1 : Matrix (Fin r) (Fin r) ℚ) := by
  ext a b
  by_cases hab : a = b
  · subst hab
    by_cases hai : a = i <;> simp [singleDiag, hai]
  · simp [singleDiag, hab]

private lemma singleDiag_mul {r : ℕ} (i : Fin r) (s t : ℚ) :
    singleDiag i (s * t) = singleDiag i s * singleDiag i t := by
  simp only [singleDiag, Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji]

private def swapMat {r : ℕ} (i₀ i : Fin r) : Matrix (Fin r) (Fin r) ℚ :=
  fun a b => if Equiv.swap i₀ i a = b then 1 else 0

private lemma swapMat_mul_self {r : ℕ} (i₀ i : Fin r) :
    swapMat i₀ i * swapMat i₀ i = 1 := by
  ext a b
  simp only [swapMat, Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Equiv.swap i₀ i a)]
  · simp only [ite_true, one_mul, Equiv.swap_apply_self]
  · intro k _ hk
    simp [Ne.symm hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma swap_conj_singleDiag {r : ℕ} (i₀ i : Fin r) (t : ℚ) :
    swapMat i₀ i * singleDiag i₀ t * swapMat i₀ i = singleDiag i t := by
  ext a b
  simp only [Matrix.mul_apply, swapMat, singleDiag, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (Equiv.swap i₀ i b)]
  · simp only [Equiv.swap_apply_self, ite_true, mul_one]
    rw [Finset.sum_eq_single (Equiv.swap i₀ i b)]
    · simp only [ite_true]
      by_cases hab : a = b
      · subst hab
        simp only [ite_true, one_mul]
        by_cases hai : a = i
        · subst hai
          simp
        · by_cases hai0 : a = i₀
          · subst hai0
            simp [hai, Ne.symm hai]
          · simp [Equiv.swap_apply_of_ne_of_ne hai0 hai, hai0, hai]
      · have hne : Equiv.swap i₀ i a ≠ Equiv.swap i₀ i b := fun h => hab ((Equiv.swap i₀ i).injective h)
        simp [hab, hne]
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    have hne : Equiv.swap i₀ i k ≠ b := fun h => hk (by rw [← h, Equiv.swap_apply_self])
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma transvection_affine {r : ℕ} (i j : Fin r) (t : ℚ) :
    Matrix.transvection i j t = (1 : Matrix (Fin r) (Fin r) ℚ) + t • Matrix.single i j (1 : ℚ) := by
  ext a b
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.single, smul_eq_mul]
  by_cases h : i = a ∧ j = b
  · simp [h]
  · simp [h]

/-! ### Main proof for fixed `(r, s, lam)` -/

private lemma main_for_partition (r s : ℕ) (hr : 0 < r) (lam : Fin s → ℕ) :
    let R := (schurMap ℚ lam r).rank
    let n := ∑ i, lam i
    let X := Matrix.mvPolynomialX (Fin r) (Fin r) ℤ
    let Y := schurMap (MvPolynomial (Fin r × Fin r) ℤ) lam r
    r ∣ n * R ∧ ∀ (I : Fin R → RowCount lam r) (J : Fin R → Word lam r),
      ((Y * tensor lam X).submatrix I J).det =
        X.det ^ (n * R / r) * (Y.submatrix I J).det := by
  classical
  set YQ : Matrix (RowCount lam r) (Word lam r) ℚ := schurMap ℚ lam r
  set R : ℕ := YQ.rank
  set n : ℕ := ∑ i, lam i
  have hR_eq : Module.finrank ℚ (LinearMap.range YQ.mulVecLin) = R := rfl
  let b : Module.Basis (Fin R) ℚ (LinearMap.range YQ.mulVecLin) :=
    (Module.finBasis ℚ (LinearMap.range YQ.mulVecLin)).reindex (finCongr hR_eq)
  let B : Matrix (RowCount lam r) (Fin R) ℚ := fun u k => (b k : RowCount lam r → ℚ) u
  let C : Matrix (Fin R) (Word lam r) ℚ :=
    fun k w => b.repr ⟨YQ.mulVec (Pi.single w 1), ⟨Pi.single w 1, rfl⟩⟩ k
  have hBC : B * C = YQ := by
    ext u w
    have hsum : (∑ k : Fin R, C k w • b k) =
        (⟨YQ.mulVec (Pi.single w 1), ⟨Pi.single w 1, rfl⟩⟩ : LinearMap.range YQ.mulVecLin) :=
      b.sum_repr ⟨YQ.mulVec (Pi.single w 1), ⟨Pi.single w 1, rfl⟩⟩
    have hval := congrArg (fun z : LinearMap.range YQ.mulVecLin => (z : RowCount lam r → ℚ) u) hsum
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply] at hval
    calc
      (B * C) u w = ∑ k : Fin R, B u k * C k w := rfl
      _ = ∑ k : Fin R, C k w * (b k : RowCount lam r → ℚ) u := by
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ = YQ u w := hval
  have hB_mulVec : ∀ x : Fin R → ℚ, B.mulVec x = (∑ k : Fin R, x k • b k : LinearMap.range YQ.mulVecLin) := by
    intro x
    funext u
    simp only [Matrix.mulVec, dotProduct, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
      SetLike.val_smul, Pi.smul_apply, smul_eq_mul, B]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hB_inj : Function.Injective B.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hzero : B.mulVec x = 0 := hx
    rw [hB_mulVec] at hzero
    have hsub : (∑ k : Fin R, x k • b k : LinearMap.range YQ.mulVecLin) = 0 := Subtype.ext hzero
    exact funext fun k => by
      have := congrArg (fun z => b.repr z k) hsub
      simpa [Finsupp.single_apply] using this
  have hB_ker : LinearMap.ker B.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hB_inj
  obtain ⟨L_lin, hLB_lin⟩ := LinearMap.exists_leftInverse_of_injective B.mulVecLin hB_ker
  let L : Matrix (Fin R) (RowCount lam r) ℚ := LinearMap.toMatrix' L_lin
  have hLB : L * B = 1 := by
    have hL_lin : L.mulVecLin = L_lin := LinearMap.toMatrix'.symm_apply_apply L_lin
    ext i j
    have h1 : (L * B).mulVec (Pi.single j 1) = (1 : Matrix (Fin R) (Fin R) ℚ).mulVec (Pi.single j 1) := by
      rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
      change L.mulVecLin (B.mulVecLin (Pi.single j 1)) = _
      rw [hL_lin]
      exact LinearMap.congr_fun hLB_lin (Pi.single j 1)
    have h2 := congrFun h1 i
    simpa [Matrix.mulVec_single] using h2
  have hB_col : ∀ k : Fin R, ∃ v : Word lam r → ℚ, YQ.mulVec v = fun u => B u k := by
    intro k
    exact (b k).2
  let M : Matrix (Fin r) (Fin r) ℚ → Matrix (Fin R) (Fin R) ℚ :=
    fun A => L * symAction lam A * B
  have hsym_B : ∀ A : Matrix (Fin r) (Fin r) ℚ, symAction lam A * B = B * M A := by
    intro A
    have hcol : ∀ k : Fin R, (symAction lam A * B).mulVec (Pi.single k 1) ∈ LinearMap.range YQ.mulVecLin := by
      intro k
      obtain ⟨v, hv⟩ := hB_col k
      have hBk : B.mulVec (Pi.single k 1) = YQ.mulVec v := by
        funext u
        simpa [Matrix.mulVec_single] using (congrFun hv u).symm
      rw [← Matrix.mulVec_mulVec, hBk, Matrix.mulVec_mulVec, ← schurMap_mul_tensor,
        ← Matrix.mulVec_mulVec]
      exact ⟨(tensor lam A).mulVec v, rfl⟩
    let M' : Matrix (Fin R) (Fin R) ℚ :=
      fun j k => b.repr ⟨(symAction lam A * B).mulVec (Pi.single k 1), hcol k⟩ j
    have hBM' : B * M' = symAction lam A * B := by
      ext u k
      have hsum : (∑ j : Fin R, M' j k • b j) =
          (⟨(symAction lam A * B).mulVec (Pi.single k 1), hcol k⟩ : LinearMap.range YQ.mulVecLin) :=
        b.sum_repr ⟨(symAction lam A * B).mulVec (Pi.single k 1), hcol k⟩
      have hval := congrArg (fun z : LinearMap.range YQ.mulVecLin => (z : RowCount lam r → ℚ) u) hsum
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply] at hval
      calc
        (B * M') u k = ∑ j : Fin R, B u j * M' j k := rfl
        _ = ∑ j : Fin R, M' j k * (b j : RowCount lam r → ℚ) u := by
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        _ = (symAction lam A * B) u k := hval
    have hMM' : M A = M' := by
      calc
        M A = L * (symAction lam A * B) := by simp [M, Matrix.mul_assoc]
        _ = L * (B * M') := by rw [← hBM']
        _ = (L * B) * M' := by rw [Matrix.mul_assoc]
        _ = M' := by rw [hLB, Matrix.one_mul]
    rw [hMM', hBM']
  have hY_tensor : ∀ A : Matrix (Fin r) (Fin r) ℚ, YQ * tensor lam A = B * M A * C := by
    intro A
    calc
      YQ * tensor lam A = symAction lam A * YQ := schurMap_mul_tensor lam A
      _ = symAction lam A * (B * C) := by rw [← hBC]
      _ = (symAction lam A * B) * C := by rw [Matrix.mul_assoc]
      _ = (B * M A) * C := by rw [hsym_B A]
  have hminor : ∀ (A : Matrix (Fin r) (Fin r) ℚ)
      (I : Fin R → RowCount lam r) (J : Fin R → Word lam r),
      ((YQ * tensor lam A).submatrix I J).det = (M A).det * (YQ.submatrix I J).det := by
    intro A I J
    have hsub1 : (YQ * tensor lam A).submatrix I J =
        B.submatrix I id * M A * C.submatrix id J := by
      rw [hY_tensor A]
      ext a c
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
    have hsub2 : YQ.submatrix I J = B.submatrix I id * C.submatrix id J := by
      rw [← hBC]
      ext a c
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
    rw [hsub1, hsub2, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
    ring
  have hM_mul : ∀ A₁ A₂ : Matrix (Fin r) (Fin r) ℚ, M (A₁ * A₂) = M A₁ * M A₂ := by
    intro A₁ A₂
    have hsym_mul_B : symAction lam (A₁ * A₂) * B = symAction lam A₁ * (symAction lam A₂ * B) := by
      ext u k
      obtain ⟨v, hv⟩ := hB_col k
      have hBk : B.mulVec (Pi.single k 1) = YQ.mulVec v := by
        funext u'
        simpa [Matrix.mulVec_single] using (congrFun hv u').symm
      have hvec : (symAction lam (A₁ * A₂) * B).mulVec (Pi.single k 1) =
          (symAction lam A₁ * (symAction lam A₂ * B)).mulVec (Pi.single k 1) := by
        calc
          (symAction lam (A₁ * A₂) * B).mulVec (Pi.single k 1)
              = (symAction lam (A₁ * A₂)).mulVec (YQ.mulVec v) := by rw [← Matrix.mulVec_mulVec, hBk]
          _ = (symAction lam (A₁ * A₂) * YQ).mulVec v := by rw [Matrix.mulVec_mulVec]
          _ = (YQ * tensor lam (A₁ * A₂)).mulVec v := by rw [← schurMap_mul_tensor]
          _ = (YQ * (tensor lam A₁ * tensor lam A₂)).mulVec v := by rw [tensor_mul]
          _ = ((YQ * tensor lam A₁) * tensor lam A₂).mulVec v := by rw [Matrix.mul_assoc]
          _ = ((symAction lam A₁ * YQ) * tensor lam A₂).mulVec v := by rw [schurMap_mul_tensor]
          _ = (symAction lam A₁ * (YQ * tensor lam A₂)).mulVec v := by rw [Matrix.mul_assoc]
          _ = (symAction lam A₁ * (symAction lam A₂ * YQ)).mulVec v := by rw [schurMap_mul_tensor]
          _ = (symAction lam A₁).mulVec ((symAction lam A₂).mulVec (YQ.mulVec v)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = (symAction lam A₁ * (symAction lam A₂ * B)).mulVec (Pi.single k 1) := by
            rw [← hBk, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      simpa [Matrix.mulVec_single] using congrFun hvec u
    calc
      M (A₁ * A₂) = L * (symAction lam (A₁ * A₂) * B) := by simp [M, Matrix.mul_assoc]
      _ = L * (symAction lam A₁ * (symAction lam A₂ * B)) := by rw [hsym_mul_B]
      _ = L * (symAction lam A₁ * (B * M A₂)) := by rw [hsym_B A₂]
      _ = L * ((symAction lam A₁ * B) * M A₂) := by rw [Matrix.mul_assoc]
      _ = L * ((B * M A₁) * M A₂) := by rw [hsym_B A₁]
      _ = ((L * B) * M A₁) * M A₂ := by simp [Matrix.mul_assoc]
      _ = M A₁ * M A₂ := by rw [hLB, Matrix.one_mul]
  have hM_one : M 1 = 1 := by
    have hsym_one_B : symAction lam (1 : Matrix (Fin r) (Fin r) ℚ) * B = B := by
      ext u k
      obtain ⟨v, hv⟩ := hB_col k
      have hBk : B.mulVec (Pi.single k 1) = YQ.mulVec v := by
        funext u'
        simpa [Matrix.mulVec_single] using (congrFun hv u').symm
      have hvec : (symAction lam (1 : Matrix (Fin r) (Fin r) ℚ) * B).mulVec (Pi.single k 1) =
          B.mulVec (Pi.single k 1) := by
        rw [← Matrix.mulVec_mulVec, hBk, Matrix.mulVec_mulVec, ← schurMap_mul_tensor,
          tensor_one, Matrix.mul_one, ← hBk]
      simpa [Matrix.mulVec_single] using congrFun hvec u
    calc
      M 1 = L * (symAction lam (1 : Matrix (Fin r) (Fin r) ℚ) * B) := by simp [M, Matrix.mul_assoc]
      _ = L * B := by rw [hsym_one_B]
      _ = 1 := hLB
  have hM_smul_one : ∀ c : ℚ, M (c • (1 : Matrix (Fin r) (Fin r) ℚ)) = c ^ n • 1 := by
    intro c
    have hsym_smul_B : symAction lam (c • (1 : Matrix (Fin r) (Fin r) ℚ)) * B = c ^ n • B := by
      ext u k
      obtain ⟨v, hv⟩ := hB_col k
      have hBk : B.mulVec (Pi.single k 1) = YQ.mulVec v := by
        funext u'
        simpa [Matrix.mulVec_single] using (congrFun hv u').symm
      have hvec : (symAction lam (c • (1 : Matrix (Fin r) (Fin r) ℚ)) * B).mulVec (Pi.single k 1) =
          (c ^ n • B).mulVec (Pi.single k 1) := by
        rw [← Matrix.mulVec_mulVec, hBk, Matrix.mulVec_mulVec, ← schurMap_mul_tensor,
          tensor_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, ← hBk,
          Matrix.smul_mulVec]
      simpa [Matrix.mulVec_single] using congrFun hvec u
    calc
      M (c • 1) = L * (symAction lam (c • (1 : Matrix (Fin r) (Fin r) ℚ)) * B) := by
        simp [M, Matrix.mul_assoc]
      _ = L * (c ^ n • B) := by rw [hsym_smul_B]
      _ = c ^ n • (L * B) := by rw [Matrix.mul_smul]
      _ = c ^ n • 1 := by rw [hLB]
  let χ : Matrix (Fin r) (Fin r) ℚ → ℚ := fun A => (M A).det
  have hχ_mul : ∀ A₁ A₂, χ (A₁ * A₂) = χ A₁ * χ A₂ := by
    intro A₁ A₂
    simp only [χ, hM_mul, Matrix.det_mul]
  have hχ_one : χ 1 = 1 := by
    simp only [χ, hM_one, Matrix.det_one]
  have hχ_smul_one : ∀ c : ℚ, χ (c • 1) = c ^ (n * R) := by
    intro c
    simp only [χ, hM_smul_one, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one,
      ← pow_mul]
  have hχ_poly : ∀ (A₀ A₁ : Matrix (Fin r) (Fin r) ℚ),
      ∃ p : Polynomial ℚ, ∀ t : ℚ, p.eval t = χ (A₀ + t • A₁) := by
    intro A₀ A₁
    let Mpoly : Matrix (Fin R) (Fin R) (Polynomial ℚ) :=
      L.map Polynomial.C *
        symAction lam (A₀.map Polynomial.C + (Polynomial.X : Polynomial ℚ) • A₁.map Polynomial.C) *
        B.map Polynomial.C
    refine ⟨Mpoly.det, fun t => ?_⟩
    let ev : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom t
    have hmapL : (L.map Polynomial.C).map ev = L := by
      ext i j; simp [ev]
    have hmapB : (B.map Polynomial.C).map ev = B := by
      ext i j; simp [ev]
    have hmapA : (A₀.map Polynomial.C + (Polynomial.X : Polynomial ℚ) • A₁.map Polynomial.C).map ev =
        A₀ + t • A₁ := by
      ext i j; simp [ev]; ring
    calc
      Mpoly.det.eval t = ev Mpoly.det := rfl
      _ = (Mpoly.map ev).det := ev.map_det Mpoly
      _ = (L * symAction lam (A₀ + t • A₁) * B).det := by
        simp only [Mpoly, Matrix.map_mul, map_symAction, hmapL, hmapB, hmapA]
      _ = χ (A₀ + t • A₁) := rfl
  have hχ_transv : ∀ (t : Matrix.TransvectionStruct (Fin r) ℚ), χ t.toMatrix = 1 := by
    intro T
    obtain ⟨f, hf⟩ := hχ_poly 1 (Matrix.single T.i T.j 1)
    have hf_trans : ∀ x : ℚ, f.eval x = χ (Matrix.transvection T.i T.j x) := by
      intro x
      rw [hf x, ← transvection_affine]
    have hf0 : f.eval 0 = 1 := by
      rw [hf_trans 0, Matrix.transvection_zero, hχ_one]
    have hfadd : ∀ s₁ s₂ : ℚ, f.eval (s₁ + s₂) = f.eval s₁ * f.eval s₂ := by
      intro s₁ s₂
      rw [hf_trans (s₁ + s₂), hf_trans s₁, hf_trans s₂, ← hχ_mul,
        Matrix.transvection_mul_transvection_same (h := T.hij)]
    have h1 := poly_add_mul_eq_one f hf0 hfadd T.c
    rw [hf_trans T.c] at h1
    exact h1
  let i₀ : Fin r := ⟨0, hr⟩
  obtain ⟨g₀, hg₀⟩ := hχ_poly
    (Matrix.diagonal (Function.update (fun _ => (1 : ℚ)) i₀ 0))
    (Matrix.single i₀ i₀ 1)
  have hg₀_diag : ∀ t : ℚ, g₀.eval t = χ (singleDiag i₀ t) := by
    intro t
    rw [hg₀ t, ← singleDiag_affine]
  have hg₀_one : g₀.eval 1 = 1 := by
    rw [hg₀_diag 1, singleDiag_one, hχ_one]
  have hg₀_mul : ∀ s₁ s₂ : ℚ, g₀.eval (s₁ * s₂) = g₀.eval s₁ * g₀.eval s₂ := by
    intro s₁ s₂
    rw [hg₀_diag (s₁ * s₂), hg₀_diag s₁, hg₀_diag s₂, ← hχ_mul, singleDiag_mul]
  obtain ⟨k₀, hk₀⟩ := poly_mul_mul_eq_pow g₀ hg₀_one hg₀_mul
  have hχ_singleDiag : ∀ (i : Fin r) (t : ℚ), χ (singleDiag i t) = t ^ k₀ := by
    intro i t
    let P := swapMat i₀ i
    have hPP : P * P = 1 := swapMat_mul_self i₀ i
    have hχPP : χ P * χ P = 1 := by
      rw [← hχ_mul, hPP, hχ_one]
    have hconj := swap_conj_singleDiag i₀ i t
    calc
      χ (singleDiag i t) = χ (P * singleDiag i₀ t * P) := by rw [hconj]
      _ = χ P * χ (singleDiag i₀ t) * χ P := by rw [hχ_mul, hχ_mul]
      _ = (χ P * χ P) * χ (singleDiag i₀ t) := by ring
      _ = χ (singleDiag i₀ t) := by rw [hχPP, one_mul]
      _ = g₀.eval t := (hg₀_diag t).symm
      _ = t ^ k₀ := hk₀ t
  have hχ_diag : ∀ D : Fin r → ℚ, χ (Matrix.diagonal D) = (Matrix.diagonal D).det ^ k₀ := by
    intro D
    have hfin : ∀ s : Finset (Fin r),
        χ (Matrix.diagonal (fun j => if j ∈ s then D j else 1)) = (∏ j ∈ s, D j) ^ k₀ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h1 : Matrix.diagonal (fun _ : Fin r => (1 : ℚ)) = 1 := Matrix.diagonal_one
        simp [h1, hχ_one]
      | insert a s ha ih =>
        have hsplit : Matrix.diagonal (fun j => if j ∈ insert a s then D j else 1) =
            singleDiag a (D a) * Matrix.diagonal (fun j => if j ∈ s then D j else 1) := by
          simp only [singleDiag, Matrix.diagonal_mul_diagonal]
          congr 1
          funext j
          by_cases hja : j = a
          · subst hja
            simp [ha]
          · simp [hja]
        rw [hsplit, hχ_mul, hχ_singleDiag, ih, Finset.prod_insert ha, mul_pow]
    have huniv := hfin Finset.univ
    simpa [Matrix.det_diagonal] using huniv
  have hχ_all : ∀ A : Matrix (Fin r) (Fin r) ℚ, χ A = A.det ^ k₀ := by
    intro A
    refine Matrix.diagonal_transvection_induction (fun M => χ M = M.det ^ k₀) A
      (fun D _ => hχ_diag D)
      (fun T => by rw [hχ_transv T, T.det, one_pow])
      (fun A₁ A₂ h₁ h₂ => by rw [hχ_mul, h₁, h₂, Matrix.det_mul, mul_pow])
  have hpow2 : (2 : ℚ) ^ (n * R) = (2 : ℚ) ^ (r * k₀) := by
    have h := hχ_all ((2 : ℚ) • 1)
    rw [hχ_smul_one, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, ← pow_mul] at h
    exact h
  have hnr : n * R = r * k₀ := two_pow_injective hpow2
  have hdiv : r ∣ n * R := ⟨k₀, hnr⟩
  have hk₀_eq : n * R / r = k₀ := by
    rw [hnr, Nat.mul_div_cancel_left k₀ hr]
  refine ⟨hdiv, fun I J => ?_⟩
  let X := Matrix.mvPolynomialX (Fin r) (Fin r) ℤ
  let Y := schurMap (MvPolynomial (Fin r × Fin r) ℤ) lam r
  let ι : MvPolynomial (Fin r × Fin r) ℤ →+* MvPolynomial (Fin r × Fin r) ℚ :=
    MvPolynomial.map (Int.castRingHom ℚ)
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  refine MvPolynomial.funext fun x => ?_
  let f : MvPolynomial (Fin r × Fin r) ℤ →+* ℚ :=
    MvPolynomial.eval₂Hom (Int.castRingHom ℚ) x
  have heval_map : ∀ p : MvPolynomial (Fin r × Fin r) ℤ,
      MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℚ) p) = f p := by
    intro p
    simp [f, MvPolynomial.eval_map]
  rw [heval_map, heval_map]
  let A : Matrix (Fin r) (Fin r) ℚ := fun i j => x (i, j)
  have hX : X.map f = A := Matrix.mvPolynomialX_map_eval₂ (Int.castRingHom ℚ) A
  have hY : Y.map f = YQ := map_schur f lam r
  have hdetX : f X.det = A.det := by
    rw [f.map_det]
    exact congrArg Matrix.det hX
  have hlhs : f ((Y * tensor lam X).submatrix I J).det = ((YQ * tensor lam A).submatrix I J).det := by
    rw [f.map_det]
    congr 1
    ext a c
    simp only [Matrix.submatrix_apply]
    have hmul : (Y * tensor lam X).map f = YQ * tensor lam A := by
      rw [Matrix.map_mul, hY, map_tensor, hX]
    exact congrFun (congrFun hmul (I a)) (J c)
  have hrhs : f (X.det ^ (n * R / r) * (Y.submatrix I J).det) =
      A.det ^ k₀ * (YQ.submatrix I J).det := by
    rw [map_mul, map_pow, hdetX, hk₀_eq, f.map_det]
    congr 2
    ext a c
    have := congrFun (congrFun hY (I a)) (J c)
    simpa [Matrix.submatrix_apply] using this
  rw [hlhs, hrhs, hminor A I J]
  exact congrArg (· * (YQ.submatrix I J).det) (hχ_all A)

end

end OMA_mo_459941_R1_H2

theorem OMA.solution : OMA.R_mo_459941_R1.H2 := by
  intro r s hr lam _ _
  exact OMA_mo_459941_R1_H2.main_for_partition r s hr lam
