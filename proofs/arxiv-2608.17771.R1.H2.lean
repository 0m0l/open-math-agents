import OMAReductions.R_arxiv_2608_17771_R1

-- Step arxiv-2608.17771.R1.H2
-- Credit: @lastguru-net

namespace OMA.AffinePointCount

open OMA.S_arxiv_2608_17771 MvPolynomial

private theorem support_linear {K : Type} [Field K] {m : ℕ}
    (p : MvPolynomial (Fin m) K) (hp : p.totalDegree ≤ 1) {d : Fin m →₀ ℕ}
    (hd : d ∈ p.support) : d = 0 ∨ ∃ j, d = Finsupp.single j 1 := by
  have h := (le_totalDegree hd).trans hp
  rcases Nat.eq_zero_or_pos (d.sum fun _ n => n) with h0 | h1
  · left
    apply Finsupp.ext
    intro j
    by_contra hn
    have hj : j ∈ d.support := Finsupp.mem_support_iff.mpr (by simpa using hn)
    have hle : d j ≤ d.sum (fun _ n => n) :=
      Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) hj
    have : d j = 0 := by omega
    exact hn this
  · right
    exact (Finsupp.sum_eq_one_iff d).mp (by omega)

private theorem affine_expansion {K : Type} [Field K] {m : ℕ}
    (p : MvPolynomial (Fin m) K) (hp : p.totalDegree ≤ 1) :
    p = C (p.coeff 0) + ∑ j : Fin m, C (p.coeff (Finsupp.single j 1)) * X j := by
  classical
  ext d
  simp only [coeff_add, coeff_sum, coeff_C_mul]
  have hne (j : Fin m) : Finsupp.single j (1 : ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  by_cases hz : d = 0
  · subst d
    simp [coeff_X, hne]
  by_cases hs : ∃ j, d = Finsupp.single j 1
  · obtain ⟨j, rfl⟩ := hs
    rw [Finset.sum_eq_single j]
    · simp [coeff_C, Ne.symm (hne j)]
    · intro i _ h
      have h' : Finsupp.single i (1 : ℕ) ≠ Finsupp.single j 1 := by
        intro e
        have := DFunLike.congr_fun e i
        simp [h] at this
      simp [coeff_X, h']
    · simp
  · have hnot : d ∉ p.support := fun h => (support_linear p hp h).elim hz hs
    have hz' : p.coeff d = 0 := notMem_support_iff.mp hnot
    have hn (j : Fin m) : Finsupp.single j 1 ≠ d := fun h => hs ⟨j, h.symm⟩
    simp [hz', Ne.symm hz, coeff_X, hn]

private theorem eval_affine {K : Type} [Field K] {m : ℕ}
    (p : MvPolynomial (Fin m) K) (hp : p.totalDegree ≤ 1) (x : Fin m → K) :
    eval x p = p.coeff 0 + ∑ j, p.coeff (Finsupp.single j 1) * x j := by
  conv_lhs => rw [affine_expansion p hp]
  simp

-- At a common zero, any relation among the rows also cancels the constant terms.
private theorem row_independent {K : Type} [Field K] {m r : ℕ}
    (f : Fin r → MvPolynomial (Fin m) K)
    (hi : LinearIndependent K f) (hd : ∀ i, (f i).totalDegree ≤ 1)
    (x : Fin m → K) (hx : ∀ i, eval x (f i) = 0) :
    LinearIndependent K (fun i j => (f i).coeff (Finsupp.single j 1)) := by
  classical
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro c hc i
  have hrow (j : Fin m) : ∑ i, c i * (f i).coeff (Finsupp.single j 1) = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc j
  have hconst : ∑ i, c i * (f i).coeff 0 = 0 := by
    have he (i : Fin r) : (f i).coeff 0 = -∑ j, (f i).coeff (Finsupp.single j 1) * x j := by
      have hz := hx i
      rw [eval_affine _ (hd i)] at hz
      exact eq_neg_of_add_eq_zero_left hz
    simp_rw [he, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hrow, zero_mul, Finset.sum_const_zero, neg_zero]
  apply hi c _ i
  ext d
  simp only [coeff_sum, coeff_smul, smul_eq_mul, coeff_zero]
  by_cases h0 : d = 0
  · simpa only [h0] using hconst
  by_cases hs : ∃ j, d = Finsupp.single j 1
  · obtain ⟨j, rfl⟩ := hs
    exact hrow j
  · have hz (i : Fin r) : (f i).coeff d = 0 :=
      notMem_support_iff.mp (fun h => (support_linear _ (hd i) h).elim h0 hs)
    simp [hz]

-- Translation by a common zero identifies the solutions with the kernel.
private theorem point_count {K : Type} [Field K] [Fintype K] {m r : ℕ}
    (f : Fin r → MvPolynomial (Fin m) K)
    (hi : LinearIndependent K f) (hd : ∀ i, (f i).totalDegree ≤ 1)
    (x : Fin m → K) (hx : ∀ i, eval x (f i) = 0) :
    r ≤ m ∧ rationalPointCount f = Fintype.card K ^ (m - r) := by
  classical
  let A : Matrix (Fin r) (Fin m) K := fun i j => (f i).coeff (Finsupp.single j 1)
  have hrank : A.rank = r := by
    simpa using (row_independent f hi hd x hx).rank_matrix (M := A)
  have hdim := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank K A.mulVecLin.ker = _ at hdim
  rw [hrank] at hdim
  simp at hdim
  let S := (Finset.univ.filter fun y : Fin m → K => ∀ i, eval y (f i) = 0)
  have hshift (y : Fin m → K) (i : Fin r) :
      eval (y + x) (f i) = A.mulVecLin y i := by
    rw [eval_affine _ (hd i)]
    have hz := hx i
    rw [eval_affine _ (hd i)] at hz
    change (f i).coeff 0 + ∑ j, (f i).coeff (Finsupp.single j 1) * (y j + x j) =
      ∑ j, (f i).coeff (Finsupp.single j 1) * y j
    simp only [mul_add, Finset.sum_add_distrib]
    linear_combination hz
  let e : A.mulVecLin.ker ≃ S :=
    { toFun := fun y => ⟨y.val + x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
        rw [hshift, LinearMap.mem_ker.mp y.property]
        rfl⟩⟩
      invFun := fun y => ⟨y.val - x, LinearMap.mem_ker.mpr (funext fun i => by
        rw [← hshift, sub_add_cancel]
        exact (Finset.mem_filter.mp y.property).2 i)⟩
      left_inv := fun y => Subtype.ext (add_sub_cancel_right y.val x)
      right_inv := fun y => Subtype.ext (sub_add_cancel y.val x) }
  refine ⟨by omega, ?_⟩
  change S.card = _
  rw [← Fintype.card_coe, ← Fintype.card_congr e, Module.card_eq_pow_finrank (K := K)]
  congr 1
  omega
private theorem count_empty {K : Type} [Field K] [Fintype K] {m r : ℕ}
    (f : Fin r → MvPolynomial (Fin m) K)
    (he : ¬ ∃ x : Fin m → K, ∀ i, eval x (f i) = 0) :
    rationalPointCount f = 0 := by
  classical
  unfold rationalPointCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact he ⟨x, (Finset.mem_filter.mp hx).2⟩

private noncomputable def expChoice (m : ℕ) {r : ℕ} (i : Fin r) : Fin m →₀ ℕ :=
  if h : i.val < m then Finsupp.single ⟨i.val, h⟩ 1 else 0

private noncomputable def equations (K : Type) [Field K] (m r : ℕ) : Fin r → MvPolynomial (Fin m) K :=
  fun i => monomial (expChoice m i) 1

private theorem eq_variable {K : Type} [Field K] {m r : ℕ} (i : Fin r) (h : i.val < m) :
    equations K m r i = X ⟨i.val, h⟩ := by
  simp [equations, expChoice, h, X]

private theorem eq_one {K : Type} [Field K] {m r : ℕ} (i : Fin r) (h : ¬ i.val < m) :
    equations K m r i = 1 := by
  simp [equations, expChoice, h]

private theorem expChoice_injective {m r : ℕ} (hr : r ≤ m + 1) :
    Function.Injective (expChoice m : Fin r → _) := by
  classical
  intro i j he
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · simp only [expChoice, dif_pos hi, dif_pos hj] at he
    have := Finsupp.single_left_injective (b := (1 : ℕ)) one_ne_zero he
    exact Fin.ext (congrArg (fun x : Fin m => x.val) this)
  · simp [expChoice, hi, hj] at he
  · have hn := Finsupp.single_ne_zero (a := (⟨j.val, hj⟩ : Fin m)) (b := (1 : ℕ))
    exact False.elim (hn.mpr one_ne_zero (by simpa [expChoice, hi, hj] using he.symm))
  · apply Fin.ext
    have := i.isLt
    have := j.isLt
    omega

private theorem equations_admissible (K : Type) [Field K] (m k r : ℕ)
    (hr : r ≤ m + 1) (hk : m - k ≤ r) : IsAdmissible 1 k (equations K m r) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · exact (basisMonomials (Fin m) K).linearIndependent.comp (expChoice m)
      (expChoice_injective hr)
  · intro i
    by_cases h : i.val < m
    · simp [eq_variable i h]
    · simp [eq_one i h]
  · let I := Ideal.span (Set.range (equations K m r))
    let g : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K ⧸ I :=
      Ideal.Quotient.mkₐ K I
    -- The quotient is generated by the variables not set to zero.
    let extra : Fin (m-r) → Fin m := fun j => ⟨r + j.val, by have := j.isLt; omega⟩
    let φ : MvPolynomial (Fin (m-r)) K →ₐ[K] MvPolynomial (Fin m) K ⧸ I :=
      aeval (fun j => g (X (extra j)))
    have hvar (j : Fin m) : g (X j) ∈ φ.range := by
      by_cases hj : j.val < r
      · have hz : X j ∈ I := Ideal.subset_span
          ⟨⟨j.val, hj⟩, eq_variable ⟨j.val, hj⟩ j.isLt⟩
        have hg : g (X j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
        rw [hg]
        exact φ.range.zero_mem
      · let j' : Fin (m-r) := ⟨j.val-r, by have := j.isLt; omega⟩
        refine ⟨X j', ?_⟩
        have he : extra j' = j := Fin.ext (by dsimp [extra, j']; omega)
        simp [φ, he]
    have htop : (⊤ : Subalgebra K (MvPolynomial (Fin m) K)) ≤ φ.range.comap g := by
      rw [← adjoin_range_X]
      exact Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hvar j)
    have hsurj : Function.Surjective φ := by
      intro q
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I q
      exact htop (show p ∈ (⊤ : Subalgebra K (MvPolynomial (Fin m) K)) by simp)
    change ringKrullDim (MvPolynomial (Fin m) K ⧸ I) ≤ _
    apply (ringKrullDim_le_of_surjective φ.toRingHom hsurj).trans
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
    simpa using (show m - r ≤ k by omega)

theorem sharp_bound (K : Type) [Field K] [Fintype K] (m k r : ℕ) (_ : k < m)
    (hk : m - k ≤ r) (hr : r ≤ m + 1) :
    (∀ f : Fin r → MvPolynomial (Fin m) K, IsAdmissible 1 k f →
      rationalPointCount f ≤ if r ≤ m then Fintype.card K ^ (m-r) else 0) ∧
    (∃ f : Fin r → MvPolynomial (Fin m) K, IsAdmissible 1 k f ∧
      rationalPointCount f = if r ≤ m then Fintype.card K ^ (m-r) else 0) := by
  refine ⟨?_, ?_⟩
  · intro f hf
    by_cases he : ∃ x : Fin m → K, ∀ i, eval x (f i) = 0
    · obtain ⟨x, hx⟩ := he
      obtain ⟨hr', hcount⟩ := point_count f hf.1 hf.2.1 x hx
      simp [hr', hcount]
    · simp [count_empty f he]
  · let f := equations K m r
    have hf := equations_admissible K m k r hr hk
    refine ⟨f, hf, ?_⟩
    by_cases h : r ≤ m
    · have hzero (i : Fin r) : eval (0 : Fin m → K) (f i) = 0 := by
        have hlt : i.val < m := i.isLt.trans_le h
        simp [f, eq_variable i hlt]
      simpa only [if_pos h] using (point_count f hf.1 hf.2.1 0 hzero).2
    · rw [if_neg h]
      apply count_empty
      rintro ⟨x, hx⟩
      exact h (point_count f hf.1 hf.2.1 x hx).1

end OMA.AffinePointCount

theorem OMA.solution : OMA.R_arxiv_2608_17771_R1.H2 := OMA.AffinePointCount.sharp_bound
